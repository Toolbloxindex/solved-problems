"""Run residue shards under one process cap, memory guard and shared-meter cutoff."""

import argparse
import datetime as dt
import json
import os
import signal
import subprocess
import time
from pathlib import Path

METER = Path('/var/lib/conjecture-bridge-send/meter.json')
MIN_AVAILABLE_KIB = 6 * 1024**2


def utc():
    return dt.datetime.now(dt.timezone.utc)


def read_meter():
    return json.loads(METER.read_text())


def available():
    with open('/proc/meminfo', encoding='ascii') as info:
        return next(int(line.split()[1]) for line in info if line.startswith('MemAvailable:'))


class Budget:
    def __init__(self, path, meter_drop=2):
        self.path = path
        self.stop_file = path.with_suffix('.stop')
        self.start = json.loads(path.read_text())
        self.deadline = dt.datetime.fromisoformat(self.start['started']) + dt.timedelta(hours=3)
        self.initial = self.remaining(self.start['meter'])
        self.last = self.initial
        self.meter_drop = meter_drop

    @staticmethod
    def remaining(snapshot):
        return next(w['remaining'] for w in snapshot['windows'] if w['minutes'] == 10080)

    def stop(self, reason):
        if not self.stop_file.exists():
            self.stop_file.write_text(f'{utc().isoformat()}\t{reason}\n')
        return reason

    def check(self):
        if self.stop_file.exists():
            return self.stop_file.read_text().strip()
        if not Path('/mnt/e').is_mount():
            return self.stop('WSL E: mount unavailable')
        if utc() >= self.deadline:
            return self.stop('stage deadline')
        try:
            self.last = self.remaining(read_meter())
        except (OSError, ValueError, KeyError, StopIteration):
            return self.stop('weekly meter unavailable')
        if self.last <= self.initial - self.meter_drop:
            return self.stop(f'{self.meter_drop}-point shared-meter cutoff '
                             f'({self.initial:g} to {self.last:g})')
        return None


class Shard:
    def __init__(self, folder, name, command):
        self.base = folder / name
        self.stdout = self.base.with_suffix('.tsv')
        self.stderr = self.base.with_suffix('.time')
        self.started = time.monotonic()
        with self.stdout.open('wb') as out, self.stderr.open('wb') as err:
            self.proc = subprocess.Popen(['stdbuf', '-oL', *command],
                                         stdout=out, stderr=err)
        self.offset = 0
        self.partial = b''

    def find_witness(self):
        with self.stdout.open('rb') as handle:
            handle.seek(self.offset)
            rows = (self.partial + handle.read()).split(b'\n')
            self.offset = handle.tell()
        self.partial = rows.pop()
        return next((row.decode('ascii') for row in rows if row.startswith(b'graph\t3\t')), None)

    def finish(self, budget, reason=None):
        if reason:
            os.kill(self.proc.pid, signal.SIGKILL)
        pid, status, usage = os.wait4(self.proc.pid, 0 if reason else os.WNOHANG)
        if pid == 0:
            return None
        self.proc.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic() - self.started
        with self.stderr.open('a', encoding='utf-8') as err:
            err.write(f'guard\t{self.proc.returncode}\t{usage.ru_utime + usage.ru_stime:.6f}'
                      f'\t{wall:.6f}\t{usage.ru_maxrss}\t{budget.last:g}\t{reason or "exit"}\n')
        return self.proc.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--budget', type=Path, default=Path('.scratch/budget.json'))
    parser.add_argument('--binary', default='.scratch/search')
    parser.add_argument('--diameter', type=int, default=3)
    parser.add_argument('--mode', default='centered-fast-audit')
    parser.add_argument('--shards', type=int, default=32)
    parser.add_argument('--workers', type=int, choices=range(1, 6), default=4)
    parser.add_argument('--first-shard', type=int, default=0)
    parser.add_argument('--meter-drop', type=int, choices=(2, 3), default=2)
    args = parser.parse_args()
    if not 0 <= args.first_shard < args.shards:
        parser.error('--first-shard must identify a shard in the configured range')
    priority = os.nice(0)
    if priority < 10:
        os.nice(10 - priority)
    budget = Budget(args.budget, args.meter_drop)
    args.folder.mkdir(parents=True, exist_ok=True)
    pending = iter(range(args.first_shard, args.shards))
    active = {}
    exhausted = False
    paused = False
    reason = None
    args_base = [str(args.order), str(args.diameter), '3', str(args.order - 1), '0']
    print(f'{utc().isoformat()} {args.binary} {" ".join(args_base)} '
          f'SHARD {args.shards} {args.mode} workers={args.workers}', flush=True)
    try:
        while active or not exhausted:
            for i, shard in list(active.items()):
                witness = shard.find_witness() if args.diameter == 3 else None
                if witness:
                    print(f'witness\t{i}\t{witness}', flush=True)
                    reason = budget.stop(f'diameter-three witness in {shard.stdout}: {witness}')
                    return 2
                status = shard.finish(budget)
                if status is not None:
                    del active[i]
                    # Check again: a worker can write the final rows between read and wait.
                    witness = shard.find_witness() if args.diameter == 3 else None
                    if witness:
                        print(f'witness\t{i}\t{witness}', flush=True)
                        reason = budget.stop(f'diameter-three witness in {shard.stdout}: {witness}')
                        return 2
                    print(f'{utc().isoformat()}\t{i}\t{status}', flush=True)
                    if status:
                        reason = f'shard {i} exited {status}'
                        return 1
            reason = budget.check()
            if reason:
                print(reason, flush=True)
                return 125
            memory_low = available() < MIN_AVAILABLE_KIB
            if paused != memory_low:
                paused = memory_low
                for shard in active.values():
                    os.kill(shard.proc.pid, signal.SIGSTOP if paused else signal.SIGCONT)
                print(f'{utc().isoformat()} {"pause" if paused else "resume"} memory guard', flush=True)
            if not paused:
                while len(active) < args.workers and not exhausted:
                    i = next(pending, None)
                    if i is None:
                        exhausted = True
                    else:
                        command = [args.binary, *args_base, str(i), str(args.shards), args.mode]
                        active[i] = Shard(args.folder, f'n{args.order}-{i:04d}', command)
            if active or not exhausted:
                time.sleep(0.25)
    finally:
        for shard in active.values():
            shard.finish(budget, reason or 'supervisor interrupted')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
