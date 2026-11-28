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
| 7 | Check a proposed relation between private controls and public protocol worlds at the supplied pair | `1` |

Collections are length-prefixed. Complete commands consume the entire packet. Malformed inputs return no words. For a well-formed replay that stops, `0 offset source-pc reason` distinguishes an invalid image or entry (`0`), a mismatched complete offer (`1`), denied permission (`2`), and an unavailable tag or wrong arity (`3`).

## Which future replies a socket admits

Opcode 7 takes `7 pc world`, the compiled control table from opcode 1, a public protocol, and a proposed certificate. The protocol starts with version `1` and its world count. Each world gives an alternative count, then each complete offer followed by one destination world for each reply arm, in arm order. Offers in a world are strictly sorted by their encoded words. The certificate starts with a pair count followed by that many `private-pc public-world` pairs.

For the event loop above, the public contract permits its one offer and returns to world zero on tag 3. One pair covers every one-word payload, including `42`.

```python
with CheckedResidentMachine() as machine:
    offered = machine.exchange([2, 0, *source])[1:]
    public = [1, 1, 1, *offered, 0]
    assert machine.exchange([7, 0, 0, *source, *public, 1, 0, 0]) == [1]
    assert machine.exchange([7, 0, 0, *source, *public, 0]) == [0]
```

The result `[1]` means the supplied pair belongs to the certificate, every listed private control exposes an allowed offer at its paired world, and every reply arm leads to another listed pair. A well-framed false certificate returns `[0]`. An invalid table, a starting coordinate outside its table, or malformed framing returns `[]`. A receiver runs this check at the private control returned by replay and its current public world. After an accepted exchange the same list certifies the reached pair and the public journal records the full message at its issuing world. [Protocol and trace theorems](../hol/interactionResidentProtocolScript.sml) · [Certificate reuse](../attic/hol/interactionResidentProtocolContinuationScript.sml) · [Opcode decoding](interactionResidentReplayWireScript.sml)

An observer can also choose each message after inspecting the worker’s earlier reply bytes. For a successful installation, the worker and the donor’s independently executed source continuation return the same bytes and final packed address throughout such a dialogue. Replaying the observed offers, attempted messages and verdicts in the public protocol recovers a public world at which opcode 7 accepts the original certificate again. This covers retries after a refused message. [Installed dialogues and certificate resubmission](interactionResidentProtocolAdequacyScript.sml)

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
