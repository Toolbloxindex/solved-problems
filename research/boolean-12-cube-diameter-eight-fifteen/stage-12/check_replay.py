"""Check regeneration and positive/negative controls in a temporary directory."""
from copy import deepcopy
import io
from contextlib import redirect_stdout
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from verify import check_example, verify_cover


def run_python(*args):
    return subprocess.check_output([sys.executable, '-I', '-B', *map(str, args)])


def main():
    text = run_python(ROOT / 'make_examples.py')
    assert text == (ROOT / 'examples.json').read_bytes()
    print('Example regeneration: byte-identical')
    with redirect_stdout(io.StringIO()):
        centers, hole_center = verify_cover()
    examples = json.loads(text)
    changed = deepcopy(examples['star-2'])
    changed['colors'] = [0] * len(changed['colors'])
    try:
        check_example(changed, centers, hole_center)
    except AssertionError:
        print('Negative control: rejected the monochromatic diameter-eight coloring')
    else:
        raise AssertionError('The corrupted coloring passed verification')
    with TemporaryDirectory(dir=ROOT) as temp:
        out = Path(temp)
        run_python(ROOT / 'matching_cnf.py', out, '--generate')
        for generated in out.iterdir():
            assert generated.read_bytes() == (ROOT / 'certificates' / generated.name).read_bytes()
        print('CNF and proof regeneration: all six files byte-identical')


if __name__ == '__main__':
    main()
