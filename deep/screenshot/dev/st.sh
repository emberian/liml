#!/bin/bash
# usage: dev/st.sh <dir under deep/screenshot/hol> <Script.sml> <theorem>
# Runs the theorem's proof one top-level tactic at a time in an interactive hol on the build box and prints
# the goal before the first step that raised, with the error. "ALL STEPS RAN" does not by itself mean the
# batch proof passes: a step that leaves subgoals is not an error here, so read the final state it prints.
: "${LIML_BOX:?set LIML_BOX to the build host}"
set -euo pipefail
dev=$(cd "$(dirname "$0")" && pwd); out=${TMPDIR:-/tmp}/liml-st-$$; mkdir -p "$out"
cd "$dev/.."
set -- $1 $2 $3 $(python3 "$dev/step.py" hol/$1/$2 $3 "$out")
TAIL=4000 TMO=${TMO:-400} "$dev/ihol.sh" $1 $2 $4 $5 > "$out/o.txt" 2>&1 || true
python3 - "$out/o.txt" <<'P'
import sys,re
t=open(sys.argv[1]).read()
steps=re.split(r'\n@@STEP (\d+)\n',t)
bad=None
for i in range(1,len(steps),2):
    if 'Exception' in steps[i+1] or 'HOL_ERR' in steps[i+1] or 'error' in steps[i+1]:
        bad=i;break
keep=lambda x:[l for l in x.split('\n') if l.strip()]
if bad is None:
    print("ALL STEPS RAN"); print('\n'.join(keep(t)[-40:]))
else:
    print("FAILED AT STEP",steps[bad]); print('\n'.join(keep(steps[bad-1] if bad>=2 else steps[0])[-60:]))
    print('--- failure:'); print('\n'.join(keep(steps[bad+1])[:12]))
P
rm -rf "$out"
