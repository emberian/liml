# What a clock change can hide from an interactive observer

Two saved instruments return 88 at stamp 19 with the same checked Candle theorem. Each instrument offers a pair of one-shot ports, 11 and 22. In one instrument each port has its own clock fiber. In the other, either port settles both. Ask for 22 and inspect 11. The first instrument still accepts 11. The second has closed it. Changing the names used internally for the fibers gives identical reactions.

Run `python3 examples/clock_port_refoliation.py` with the Candle backend configured. Both mounted residents start with the same five port names. The example fires additional ports 32 and 43, and retries the already closed 31, before it asks for 22. The old Candle theorem establishes finite membership of 88 for the earlier reading. The two independent native residents decide their next offers from their own armed ports. [Execution](examples/clock_port_refoliation.py)

## Exactly which futures are visible

Choose the inputs a controller can try and the ports its display can inspect. They can be different sets. The display reports whether each inspected port is currently armed. A successful input closes every armed port in its clock fiber. An unavailable input leaves the state in place. For an initially armed visible port `v`, record which permitted, initially armed inputs lie in the same fiber as `v`. These are precisely the inputs that can turn its visible bit off.

Two programs give the same visible offers after **every finite input history** exactly when they agree on the initial visible bits and on that set of inputs for each initially armed visible port. A difference therefore has a shortest witness of length zero or one. The runtime routine `separating_probe` returns that history and the name to inspect. At full visibility the criterion recovers the induced equivalence relation on armed ports, allowing entirely different internal grade names. [HOL characterization and shortest separator](hol/interactionFoliationProbeScript.sml) · [Finite diagnosis](hol/interactionFoliationDecisionScript.sml) · [Port tables](runtime/clock_ports.py)

A hidden port can close a visible port if they share a fiber. Adding that hidden port is observable when its input is available to the controller. The theorem `ifp_hidden_growth_exact` also treats retirement of inputs. It decides exactly when erasing new input names from every fine history preserves the earlier view.

## Changing the running clock

A change program takes the current grade and armed set and proposes their replacements. An accepted edit must satisfy the observation criterion at the cut where it runs. `ifg_interleaved_futures` permits arbitrary alternation of input and accepted edits. Erasing those edits leaves a reference calculation with the same visible offers on every subsequent input history. Different change programs can run at the two custodians. The split/merge example continues to separate them even after both have executed any such changes interleaved with probes of initially unarmed ports. [Current-cut change and composition](hol/interactionFoliationRegradeScript.sml) · [Growth and report reconstruction](hol/interactionFoliationArchiveScript.sml)

The executable change is ordinary lexical source returning a pair `(Bool, Nat)` for each name in a finite receiving catalog. It reads whether this name was known, armed, permitted, or visible, along with its prior grade, name and total armed count. The Boolean decides whether that name is armed at the landing. The natural number proposes its new grade. The owner runs the source on the current cut and applies the observational gate. The example introduces port 99 with a new independent fiber, then uses the same coalescing program before and after port 22 fires. Its first proposal changes a reachable observation and its later proposal passes. [Resident regrade](runtime/clock_regrade.py)

A screenshot report can reconstruct these future offers exactly when every pair of possible states with the same report meets the criterion. This quantifies over the *contents* of the report. An earlier theorem can help if its statement distinguishes how current ports share a fiber. Merely carrying the same earlier result and its certificate leaves the example's distinguishing reaction unresolved.

## Carrying the projected resident

A portable view stores permanently visible names, followed by rows pairing a group of visible names with the permitted inputs that can settle them. Groups with no visible member need no row. A received probe removes its row locally. The exact equations prove that capturing after firing equals firing in the projected resident and that this remains true after any finite history. Conversely, a decoder that can answer every visible experiment reconstructs precisely this projection by asking which names are initially armed and which one-input probes close each name. [Canonical observer and readback](hol/interactionFoliationProjectionScript.sml) · [Portable view](runtime/clock_view.py)

For `k` independent fibers that can each be fired and inspected, every subset of those fibers is a reachable, distinguishable state. HOL proves that any finite table serving this lens needs at least `2^k` controls, even if its encoder can inspect the entire input history. This is a lower bound on distinguishable states. A compact implementation can store the active rows directly. [Independent-fiber capacity](hol/interactionFoliationCapacityScript.sml)

## Execution boundary

The finite compiler enumerates reachable lists of armed ports and generates a row per residual, with a zero-field event for each available name. HOL proves the lowered code implements the source after every accepted or refused message for any closed enumeration of residuals with correct indices. Theorems `ife_show`, `ife_run` and `ife_fire` identify the exact output words of the existing translated CakeML resident closure. The host builds the enumeration, attaches occurrence tickets, and runs the finite comparison. The HOL interleaving theorem treats the proposed change as a function of current state. [Compiled residuals](hol/interactionFoliationMachineScript.sml) · [Native closure refinement](cake/interactionFoliationExecutionScript.sml)

This observer reads availability after each prefix. An observer who also sees the acknowledgement of every hidden input, private counters, message fields, or clock paths can distinguish more programs. Reusing the criterion at such an interface requires modeling those observations.
