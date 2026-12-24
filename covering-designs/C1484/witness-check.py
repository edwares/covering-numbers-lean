"""Cross-check the Lean transcription against the decimal block list."""
from itertools import combinations
from pathlib import Path
import re
if not __debug__:
    raise SystemExit("Run without python -O")
root = Path(__file__).resolve().parent
src = (root / 'C1484/Upper.lean').read_text().split('def blocks :', 1)[1].split('theorem blockCount', 1)[0]
blocks = [tuple(int(i)+1 for i in row.split(',')) for row in re.findall(r'\{([0-9, ]+)\}',src)]
expected = [tuple(map(int,l.split())) for l in (root/'upper.txt').read_text().splitlines()]
assert blocks == expected and len(set(blocks))==len(blocks)==24
assert all(len(b)==8 and tuple(sorted(set(b)))==b for b in blocks)
assert {t for b in blocks for t in combinations(b,4)} == set(combinations(range(1,15),4))
print("24 blocks, 1,001 quadruples, exact transcription with labels shifted by one.")
