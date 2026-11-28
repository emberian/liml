# Installing a running resident over a live socket

Run `python3 examples/installed_dispatch.py`. Two dispatch desks expose the same public controls. The donor desk has already accepted a departure and is showing the rail platform. Its private wire changes the return route. When the receiving station installs it, a passenger on the existing socket sees the sleeper arriving. The next arrival opens the night ferry, including for a passenger who subscribed after installation. An unfunded donor departure leaves the day desk serving. [Dispatch example](examples/installed_dispatch.py)

## What crosses the channel

A package contains a finite resident table, its private wire tables in inside-first order, its source entry, a complete public offer menu, the ordered journal of admitted messages, and the claimed residual control and offer. A message records the issuing offer, reply tag, arity and every payload word. The receiver recompiles the tables and replays the journal against its own approved pairs of issuing control and full message. It compares the reached control and offer with the claim. Two captures can have identical public offer histories and distinct private controls. In the native example, the same next reply then produces labels 160 and 161. [Package format](runtime/interaction_package.py) · [Private-control example](tests/test_interaction_package.py)

An installation request adds a target to the package. The target includes the receiving vat's name and incarnation, socket name, generation, current incumbent ticket, and public world for an indexed contract. The receiving subscription supplies a route and occurrence cursor. A lease is specific to that whole request and provides the replay grants separately. The application decides which package, sender and history to authorize. An always-allow callback deliberately trusts its sender. Names and fresh incarnation numbers distinguish instances inside a trusted cluster. They carry no proof of remote identity. [Installation protocol](runtime/interaction_install.py)

```python
from runtime.interaction_install import Registry, Lease

# incumbent and donor have been mounted in their respective graphs.
pkg = donor_graph.capture_resident("night")
approved_message = (70, 1, 2, 501, 1, 500, 0, 501, 1, 4)

def station(request):
    if request.target.socket == "desk" and request.package == pkg:
        return Lease.issue(request, [(0, approved_message)])
    return False

vat = Registry(receiver_graph, station)
vat.open("desk", "day", ingress="maintenance", signal="arrivals", event="buttons")
receiver_graph.publish("maintenance", vat.request("desk", pkg))
vat.advance()
```

The ingress carries word events. Each graph turn first consumes its FIFO batch and applies ordinary reactions. The registry then decides its admitted installation events in order, against the incumbent at that boundary. If a passenger advanced the incumbent in the same batch, a request addressed to the earlier ticket is stale. A successful preparation publishes through an ordinary signal hold, retires the old input bindings and connects the replacement. The public signal delivers the new ticket on a subsequent graph turn. The route and target are checked again before publication. This atomicity assumes the graph's synchronous single-owner turn and a local authority callback. [Turn implementation](runtime/interaction_net.py) · [Passenger observations](tests/test_installed_dispatch.py)

A callback can return `None` while waiting for permission or `False` to deny. `vat.retry("desk")` rechecks each deferred delivery at its original address. The day desk can continue serving in the meantime. A changed ticket or subscription invalidates the request. `vat.fork(..., machine_cut=...)` supplies fresh route and installation policy and fresh replay approvals for nonempty histories. The child mints a receiving incarnation even if siblings use the same textual name. An ordinary same-origin resume deliberately restores the identity of the saved continuation. Trusted snapshots retain committed package receipts and the queued or deferred envelopes, enabling the receiver to audit both installed history and subsequent operation.

## What compatibility buys the caller

With a flat `signature`, the socket accepts a subset of its menu of complete offer descriptors. It checks every compiled control, including unreachable ones. A descriptor contains label, event/signal mode and the ordered tags with their payload widths. An indexed `InteractionContract` gives each public world a choice of offers and each constructor of an offer a successor world. When supplied on its own, this contract checks exactly the reachable pairs of private control and public world from the installation cut. Both policies can also be requested together. [Finite contracts](runtime/interaction_contract.py)

An indexed candidate starts at its replayed private control paired with the receiver's *current* public world. Its donor journal has already established that control. Only later replies served through this socket advance the receiving world. Breadth-first search explores each reachable pair once and can return a shortest sequence of tags leading outside the contract. This covers arbitrary correctly sized natural payloads because tag and arity determine control flow in this resident language. In one actual dispatch pair the static menus coincide, but after replies 501, 502 and 501 one desk reaches platform 81 and the other reaches 80. [Indexed dispatch example](tests/test_install_contract.py)

An accepted witness is a finite relation between private controls and public worlds. `vat.certificate("desk")` checks that same relation at the current control/world pair after further replies. The relation travels in the saved socket. Restore and fork check it again against the resident recovered at the receiving cut. To ship it with a proposal, call `vat.request("desk", pkg, witness=proof)`. The receiving worker checks the supplied pairs against the candidate's recompiled program and its own contract. A successful transported witness skips the search. [Carried relation](runtime/interaction_contract.py)

A partial relation can cover the current pair while omitting the pair reached by one of its replies. The socket keeps serving and reports `needs-evidence`. Its `missing` field lists the root if absent and the directly required successors missing from the proposed rows. The receiving office can fund those pairs with `Lease.issue(request, allowed_rows, extra_pairs=pairs)`, then call `vat.retry("desk")` at the same cut. Newly supplied rows can expose another missing successor. A claimed row whose control cannot publish its offer in the stated world is a conflict. Adding further pairs cannot repair that row. On the dispatch desk the missing successor is precisely private control 1 at public world 2. Supplying that pair preserves even surplus valid rows from the incoming proof. [Carried dispatch witness](tests/test_install_witness.py) · [Exact obligations and obstruction](hol/interactionResidentCertificateGapsScript.sml)

## Adding a wire at an interior cut

`pkg.envelop(name, exchange, new_wires, allowed=old_rows)` opens fresh outer wires after recovering the inner residual. It returns a two-stage package and a live resident. `boundary.capture(live)` extends the outer journal. The outer entry must coincide with the replayed inner control and its source table must equal the compiled inner code. Old wire counters are retained and fresh outer counters start at zero. The two public languages can have different tags, meanings and control numbers.

The same installation channel accepts this package with `Lease.issue(request, ReplayStages(inner_rows, outer_rows))`. Reopening an installed resident takes the two current receiving cuts under its versioned resident name. Each journal is audited in the control space in which its replies were issued. In the two-period example, withdrawing the grant at control 0 or the grant at control 6 independently stops installation or fork. A successful fork can add its own passenger reply to the outer journal and recapture both periods. The version-2 format repeats the compiled inner table so the receiver can verify the boundary. [Two-period installation](tests/test_installed_envelope.py)

## Proof and implementation boundaries

- Cubical Agda gives a package a private protocol, private world, live process and active wire. `Receipt.reopen` identifies the residual public process. `Vat.ordinary` recovers its ordinary behavior, and `Restrict.move` shows how to move to a narrower grant. These statements quantify over dependent and potentially infinite interactions. The executable resident language has finite control tables and fixed-width natural payloads. [Typed registry](cubical/InteractionProtocolPass.agda)
- HOL4's `rri_noncommit_keeps_old` and `rri_publish_still_current` preserve the incumbent on failed preparation or a changed publishing cut. The CakeML bridge `irri_commit_native_exact` connects the decoded replacement decision to the actual load, audit and offer calls. `irri_commit_experiments` states the correspondence for subsequent conversations. `irri_two_cut_readmission` covers independently authorized journals on either side of an outer wire. [Install laws](hol/interactionResidentInstallScript.sml) · [Native correspondence](cake/interactionResidentInstallAdequacyScript.sml)
- `rrp_cert_sound` turns a finite relation closed under every offered constructor into one-step agreement. `rrp_installed_future` carries it from the approved donor residual through any attempted future tape, including refusals and the issuing public offers. `rrp_cert_after_tape` reroots the same relation. A reachable bad offer excludes every such certificate. The host finds candidate relations and diagnoses gaps. Publication requires a positive decision from the translated certificate checker, opcode 7. It returns distinct responses for a well-formed open relation and a malformed request. The graph routing integration, installation identity and snapshot handling run in Python. [Protocol certificate and tape theorems](hol/interactionResidentProtocolScript.sml) · [Native worker protocol](cake/interactionResident.md)
