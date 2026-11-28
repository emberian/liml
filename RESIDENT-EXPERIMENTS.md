# Executable adaptive observers

A resident observer carries a program counter and four registers recording the last screen on which it completed a move. A receiver supplies a local reply archive, an input prefix, a table of ground facts and a row budget. On relocation the observer retains the saved registers. The next screen comes from the receiving archive. Its funded flight and current cut determine which sends it admits.

## A transfer you can run

The three-row program below sends 7, branches on whether the previous screen was a natural-number field, then branches on whether the last observed ground address had root 4.

```text
selector expected   yes  arg   no  arg
       0        0     0    7    0    7
       1        3     5    0    0   99
       2        4     2    0    1    0
```

At the first receiver the second row sees a field at (4,11) and donates (4,11,11). A budget of two pauses at PC 2 with bank (4,4,11,0). The second receiver opens at (8,15). The retained root selects the saved key, so the program sends 11. A failed send reports (8,15,11) and preserves the PC and registers. Supplying that fact at the destination returns 11 at Ground(8,15). Starting the complete program at the second receiver instead selects the current key and returns 15.

The HOL4 theorem `translated_rew_rehydration` covers the capture, migration and retry at the translated closure. `rew_feedback_play` relates every run whose selected operands exist to ordinary observation-dependent opcode-32 play. Missing typed sends end that play. For every status, including a register fault, `rew_machine_prefix` identifies the exact worker play for the prefix of completed rows. `reo_run_append` gives the same observations for two successful consecutive slices at a single world, with the common boundary screen counted once. `rew_capture_reopens` establishes that an emitted continuation decodes at every pause and refusal.

## The version-one wire format

All fields are natural words. Concatenated sections below occur in the listed order. Counts measure words except for fact counts (triples) and screen counts (typed records).

| Item | Header and sections |
| --- | --- |
| Capture | `1 pc tag root key value`, then the full six-word program rows |
| Request | `1 fuel captureWords fieldCount factCount`, then capture, local input fields, local facts, receiver archive |
| Response | `1 statusWords captureWords fieldCount factCount screenCount`, then status, capture, updated input fields, updated facts, screen records |
| Rejected request | `0 2` malformed envelope or capture, `0 6` malformed receiver archive, `0 8` failed flight, or `0 7 count` followed by missing flight-funding triples |

A row has the form `selector expected yesOp yesArg noOp noArg`. Selector 0 always matches. Selectors 1–4 test saved tag, root, key and result value. Selectors 5–8 test the corresponding live slot. An unavailable slot takes the false arm. Each completed action stores the live screen in the bank and advances the row PC.

| Action | Operation |
| --- | --- |
| 0 | Send the literal argument |
| 1, 2 | Send the live key or the saved key |
| 3 | Send the saved result value |
| 4, 5 | Donate at the live grounded field, using the argument or the live key as the value |
| 6 | Donate at the saved grounded field, using its saved key as the value |

Status 0 means the program finished and 1 means it paused. Status 3 identifies an unavailable operand. Status `4 root key value` identifies a locally unadmitted send. Status 5 means the screen cannot receive a field. Refusals retain the failing row for retry.

The initial empty bank is (0,0,0,0). Screen records have one of six forms. The bank uses the same tags and fills unused slots with zero. A needs screen retains its complete missing-fact table in the report and its tag in the bank.

```text
1                            invalid
2 number-of-facts triples…   needs
3                            Nat field
4 root key                   Ground field
5 value                      Nat result
6 root key value             Ground result
```

The v1 reader validates all rows, register shapes and PC bounds. `rew_restore_canonical` characterizes its accepted encodings. Transfer carries historical register values as data. Admission at the new receiver occurs through its local cut. A numerical capture can also be authored directly by a caller.

## Building and using the participant

With the project HOL4/CakeML environment configured, run these commands from the repository root. The export path is local to the build directory.

```sh
mkdir -p build/observer
"$HOLDIR/bin/Holmake" -C cake -j1 residentExperimentExampleTheory.uo residentExperimentCaptureTheory.uo
OBSERVER_SEXP="$PWD/build/observer/kernel.sexp" \
  "$HOLDIR/bin/hol" --holstate="$CAKEMLDIR/misc/cakeml-heap" < cake/residentExperimentExport.sml
sed -e 's/Some xs => vat_wire xs/Some xs => rew_wire xs/' -e 's/None => \[2\]/None => [0,2]/' \
  cake/harness.cml > build/observer/main.cml
cake/compile-native.sh build/observer/kernel.sexp build/observer/main.cml build/observer/worker
OBSERVER_WORKER="$PWD/build/observer/worker" python3 -m unittest discover -s tests -p test_resident_observer_port.py
```

`runtime.observer_port.ObserverPort(name).install(net)` creates a held word input at `name` and three word sources. Connect a provider to the input and advance the net to deliver the capture. Call `observer.pulse(net, run_words, fuel=…, frame=…, fields=…, facts=…)` with the receiving world's local state. A standalone native closure can supply `run_words = NativeKernel(executable).packet` from `runtime.language`.

The `.capture` source carries the resumable observer. A receiver funding or archive failure republishes the validated input capture for another attempt. The `.report` source carries all response words and preserves all screens and local state. The `.result` source carries the last grounded result triple of a successful slice and clears on refusal. Ordinary subscriptions transport these outputs on the following turn under receiver grants. A net snapshot can preserve a capture in transit. The native relocation test exercises snapshot, resume, retry, and final delivery to a second consumer.
