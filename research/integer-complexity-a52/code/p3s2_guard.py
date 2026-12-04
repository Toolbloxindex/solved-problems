"""Run a campaign command under the P3S2 wall, meter, disk and RAM limits."""

import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import time

METER = Path('/var/lib/conjecture-bridge-send/meter.json')
DRIVE = Path('/mnt/e/WSL/Ubuntu')


def sample():
    data = json.loads(METER.read_text())
    window = next(w for w in data['windows'] if w['minutes'] == 10080)
    return {'at': data['at'], 'remaining': window['remaining'], 'refills_at': window['refills_at']}


def low_ram():
    with open('/proc/meminfo') as file:
        available = next(int(line.split()[1]) for line in file if line.startswith('MemAvailable:'))
    return available < 6 * 1024**2


def run(budget, command):
    previous = None

    def check():
        nonlocal previous
        if not DRIVE.is_dir():
            raise SystemExit('WSL E: path is unavailable')
        reading = sample()
        if reading != previous:
            print(json.dumps(reading, sort_keys=True), flush=True)
            previous = reading
        if time.time() >= budget['start'] + 10800 or budget['baseline'] - reading['remaining'] >= 2:
            raise SystemExit('P3S2 budget exhausted')

    check()
    while low_ram():
        time.sleep(1)
        check()
    with subprocess.Popen(command, start_new_session=True, stdout=2) as job:
        paused = False
        try:
            while job.poll() is None:
                check()
                pause = low_ram()
                if pause != paused:
                    os.killpg(job.pid, signal.SIGSTOP if pause else signal.SIGCONT)
                    paused = pause
                time.sleep(1)
            check()
        finally:
            if job.poll() is None:
                os.killpg(job.pid, signal.SIGKILL)
        return job.returncode


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('budget', type=Path)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command:
        parser.error('supply a command after the budget file')
    raise SystemExit(run(json.loads(args.budget.read_text()), command))
