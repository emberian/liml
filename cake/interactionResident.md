# The compiled resident worker

`CheckedResidentMachine` runs a persistent CakeML process. A resident’s control table describes which reply tags and payload widths each control accepts. A stateful wire relabels those offers and replies and can change its own control on a delivery. Installation compiles the stack into one control table. The entry point also steps and replays that table under the receiving site’s policy.

```python
from cake.interactionResidentBackend import CheckedResidentMachine

# One event control, labelled 9, with a self-loop on tag 3 and one payload word.
source = [1, 9, 1, 1, 3, 1, 0]
with CheckedResidentMachine() as machine:
    assert machine.exchange([1, 0, *source, 0]) == [1, 0, *source]
    offered = machine.exchange([2, 0, *source])[1:]
    reply = [*offered, 3, 1, 42]
    assert machine.exchange([3, 0, *source, *reply]) == [1, 0, *offered]
    assert machine.exchange([6, 0, *source, 0, 1, *reply]) == [0, 0, 0, 2]
```

The last command replays the delivery with an empty receiver whitelist. The four reply words report a stop at transcript offset zero, source control zero, on the permission check. The whitelist is an input from the destination. The worker verifies the replay against it. The caller is responsible for choosing that policy from trusted local state.

| Opcode | Operation | Success |
| --- | --- | --- |
| 0 | Protocol handshake | `18 1` |
| 1 | Install entry point, source table, and wire stack | `1 joint-pc compiled-table` |
| 2 | Read the offered port at a control | `1 port` |
| 3 | Deliver a message containing the complete expected port, selected tag, and payload | `1 next-pc next-port` |
| 4 | Compose an inner and outer stack | `1 combined-stack` |
| 5 | Replay a transcript from a given control | `1 final-pc` |
| 6 | Replay under a whitelist of `(source-pc, message)` pairs | `1 final-pc` |

Collections are length-prefixed. Complete commands consume the entire packet. Malformed inputs return no words. For a well-formed replay that stops, `0 offset source-pc reason` distinguishes an invalid image or entry (`0`), a mismatched complete offer (`1`), denied permission (`2`), and an unavailable tag or wrong arity (`3`).

## What the resumed control means

A successful install gives the source process and each private wire its own coordinate in the compiled control. On a successful permission audit, HOL4 recovers precisely those coordinates by executing the accepted transcript in the independent source semantics. The approved rows contain the complete message at its issuing control, including the payload. From the recovered tuple, a caller may choose each further message after reading the bytes of every preceding response. For any finite such dialogue the source and the shipped closure agree on every response and the final packed control. This covers refusals and revisits to previously displayed offers. Branches in the compiled source language select on constructor tags. [Source coordinates](../hol/interactionResidentStackScript.sml) · [Native re-admission and future experiments](interactionResidentContinuationScript.sml)

## Verification and local replay

The shipped binaries include the standard CakeML FFI and use the shared worker launcher. On a supported Linux or macOS architecture, a C compiler suffices to link the native executable from its compressed assembly. Running `python3 -m unittest cake.interactionResidentChecks` exercises installation, stack composition, delivery, repeated controls, malformed messages, and both replay modes through that executable.

`interactionResidentTranslation.rrx_wire_returns` proves that the CakeML closure returns the HOL result on every word list. `rrx_lookup` identifies the closure exported in its declarations. `rrx_parse_roundtrip` identifies the compiler input obtained from those declarations. The codes for the opcode and output format above refer to the word-list layer. The upstream admission worker with handshake `17 1` decides epoch, grant, and cursor checks for live graph deliveries.

With the project HOL4 and CakeML environments available, verify the proof, export, and both machine-code archives from the repository root.

```sh
"$HOLDIR/bin/Holmake" -C cake -j1 interactionResidentTranslationTheory.uo
"$HOLDIR/bin/hol" --holstate="$CAKEMLDIR/misc/cakeml-heap" < cake/interactionResidentExport.sml
cake/interactionResidentWorker --check
```

For intentional semantics changes, regenerate the compiler input using `IRR_REGENERATE=1` on the export command and run `cake/interactionResidentWorker --regenerate` with the v3400 compiler in `CAKE_DIR`. The checks above compare the resulting input and assembly. `cake/interactionResidentWorker --build` prints the local executable path.
