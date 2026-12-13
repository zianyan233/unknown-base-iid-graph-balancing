#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 - <<'PY'
from pathlib import Path
from subprocess import check_output
import json
import re
import sys
if not __debug__:
    raise RuntimeError('assertions must be enabled')
for name in ('exact', 'conditioning', 'comparator'):
    path = Path('verification', name + '.py')
    text = check_output([sys.executable, str(path)], text=True)
    if name == 'exact':
        assert text == path.with_name('exact-check.txt').read_text()
        print(text, end='')
    else:
        assert json.loads(text) == json.loads(path.with_suffix('.json').read_text())
        print(name, 'matches the recorded exact output')
for name in ('HiddenBase', 'Audit'):
    text = Path('lean', name + '.lean').read_text()
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|partial)\b', text):
        raise SystemExit('unexpected proof placeholder, trusted primitive or declaration')
PY
cd lean
lean --version | grep -F 'version 4.33.1'
lake build HiddenBase
lake env lean -DwarningAsError=true HiddenBase.lean
audit="$(lake env lean -DwarningAsError=true Audit.lean)"
printf '%s\n' "$audit"
python3 - "$audit" <<'PY'
from pathlib import Path
import sys
names = [l.split()[-1] for l in Path('Audit.lean').read_text().splitlines()
         if l.startswith('#print axioms ')]
actual = [l for l in sys.argv[1].splitlines() if 'depends on axioms:' in l]
expected = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if len(names) != 15 or actual != expected:
    raise SystemExit('unexpected axiom report')
print('15 axiom reports verified')
PY
