# Forking a running interface and choosing which branch happens

A running interface is a system of vats (`deep/screenshot/hol/sys/vatSys`). Here it is copied at a cut into
branches that run side by side, each one usable, while nothing a branch does reaches the outside world. One
branch is then enacted: what it held is released, the others are thrown away. The theory says what the world
then sees, for branches that ran on guessed inputs, wholly or partly wrong; what happens to a request that was
waiting for an answer when the fork was made; and when two branches can be merged instead of choosing.

## Run it

The interface is the living display (`../living`), with two more residents: the teller (vat 8, surface
` [ pay 5 ]  sent n`) and the gate (vat 9, surface ` held for the world: k  released: r`). A press on the teller
sends the gate an effect; the gate is the only vat that addresses the outside world (255), and it releases
what it holds only when the outside world sends it ENACT.

```sh
(cd ../living && ./build.sh)                 # bin/living (now with the teller and the gate), living_tool, board_tool
../living/living.sh fresh /tmp/fk            # nine vats, configured and running
python3 fork.py play /tmp/fk                 # a terminal at least 164 columns wide with mouse reporting
./demo.sh                                    # the scenario below without a person, with the control and the tooth
```

In `play`: left-click the teller to pay; its effect is held (the gate's count goes up, the world log below the
screens stays empty). `ctrl-F` forks: a capture by markers while the vats run (`living.sh cut`, vatMarker's
cut), restored twice as `/tmp/fk.a` and `/tmp/fk.b`, both started, shown side by side; each one takes its own
clicks and keys (the clock keeps ticking in both). `ctrl-E` enacts the copy you last clicked: its gate is sent
ENACT and releases what it held, the other copy is stopped by its PID files and deleted. `ctrl-X` empties the
starred copy's hold (DISCARD). `ctrl-Q` leaves (the vats keep running). Everything else (right-drag, `ctrl-R`,
typing in the field) is the living display's own.

`fork.py` is transport: it runs `living.sh` (cut, restore, start, stop), injects the outside world's messages
with `living_tool inject`, draws each copy's screen from its compositor's screen messages, and copies into the
world log every message addressed to 255 that appears in ANY running copy. It decides nothing about what
leaves; the gate, compiled CakeML in `living_prog`, does.

`demo.sh`, recorded 2026-11-30 on an arm64 laptop (the binary is `../living/living.arm8.S`, compiled in the
logic on hbox):

```
== strict gate
-- copy a shows:
   [ pay 5 ]  sent 3
   held for the world: 3  released: 0
-- copy b shows:
   [ pay 5 ]  sent 2
   held for the world: 2  released: 0
-- the world log, after ENACT to b (a stopped and deleted):
   pay 5  (press 1, from vat 8)
   pay 5  (press 2, from vat 8)
== control: never forked, given b's history (the press before the fork and b's press), then ENACT
   pay 5  (press 1, from vat 8)
   pay 5  (press 2, from vat 8)
SAME WORLD: the forked and enacted run released exactly what the unforked run releases
== tooth: the gate's lax twin (configured lax: it releases each effect on arrival)
-- the world log, after ENACT to b (a stopped and deleted):
   pay 5  (press 1, from vat 8)
   pay 5  (press 2, from vat 8)
   pay 5  (press 3, from vat 8)
   pay 5  (press 2, from vat 8)
tooth ok: the world got copy a's presses too; no unforked run on b's history releases that
```

The lax twin is the same binary with the gate configured lax (`LIVING_LAX=1 living.sh fresh`): it is a
setting of the demo, not a separately compiled program.

## The theorems

`deep/screenshot/hol/fork`, over `vatSys`/`vatCut`, built on bb2 against HOL4 `a9846ebe` / CakeML `ed31510b`,
no `cheat`. `ww` is the set of addresses that are the outside world (here 255).

**Runs that remember what they said** (`vatFork`). `hrun ww a h s`: a run of the system from `a` to `s` whose
world-addressed emits, in the order made, are `h`, each as (vat, turn number, message).

```
hrun_exact:   hrun ww a h s ⇒ ∀v. v ≠ usr ⇒
                FILTER (λe. FST e = v) h = wsel ww v (LENGTH (a.out v)) (DROP (LENGTH (a.out v)) (s.out v))
hrun_project: hrun ww a h s ⇒ minv roots a ⇒ ∀J G r.
                (∀v. a.hist v ≼ J v ∧ a.out v ≼ G v) ∧ sub J G s ∧ local roots J G ∧ consistent J G ∧
                is_restore roots J G r ⇒
                hrun ww a (FILTER (inK G) h) r ∧ hrun ww r (FILTER (outK G) h) s
respell:      hrun ww a h s ⇒ minv roots a ⇒ fits R s.hist s.out ⇒
                ∀t. agree R a t ⇒ ∃t2. agree R s t2 ∧ orun ww t (MAP ho h) t2
```

`hrun_project` is the order-preserving form of the Chandy-Lamport cut theorem (`vatCut.cut_reachable` gives
only reachability): the steps of a run inside a consistent cut are themselves a run, in the same order, and so
are the steps outside it. Releasing a branch's held outputs in any other order is wrong: releasing them per vat
can be an order no run produces, when one vat's output caused another's. `respell` is where guessing comes in:
`fits R J G` says every user input consumed inside the cut is, in the bytes its consumer reads (its
destination and its 60-byte record), the input `R` really has at that index; then the branch's run is a run
on the real inputs, with the same outputs and the injections of guesses gone.

**The fork machine** (`vatFork`, `fstep`): a trunk (what happened, on the real inputs), branches (each a base,
its held outputs, its state), and the world log. Steps: a real input arrives; the trunk runs (only while
nothing is forked); fork the trunk or a branch; a branch steps (an injection is a guess, an emit to the world
is held); drop a branch; enact a local consistent cut of a branch that contains its base and fits the real
inputs (its held outputs inside the cut are released in order, the trunk becomes the cut on the real inputs,
the branch keeps the rest of its speculation, the other branches are dropped).

```
fork_refines:     RTC (fstep ww roots) (finit roots) f ⇒ reach roots f.trunk ∧ orun ww (minit roots) f.world f.trunk
fork_exact:       RTC (fstep ww roots) (finit roots) f ⇒ ins f.world = f.trunk.out usr ∧
                    ∀v. v ≠ usr ⇒ FILTER (from v) f.world = MAP ho (wsel ww v 0 (f.trunk.out v))
fork_held_unseen: RTC (fstep ww roots) (finit roots) f ∧ f.brs n = SOME b ∧ MEM (v,k,x) b.held ⇒
                    ∀y. ¬MEM (WOut v k y) f.world
fork_enact_whole: RTC (fstep ww roots) (finit roots) f ∧ f.brs n = SOME b ∧ fits (f.trunk.out usr) b.now.hist b.now.out ⇒
                    fstep ww roots f <| trunk := respelt (f.trunk.out usr) b.now; ...; world := f.world ++ MAP ho b.held |>
```

Whatever was forked, guessed, dropped and enacted, the outside world has seen exactly what it would have seen
from one run of the system on the inputs that really arrived, interleaved as they arrived (`fork_refines`):
nothing from a dropped branch, nothing twice (`fork_exact`), and nothing a branch still holds
(`fork_held_unseen`).

**Guessing partly wrong** (`vatForkEnact`). `bad R roots s` is the least set of message identities containing
every guessed input a vat consumed that does not fit `R`, and every output a vat made after consuming a bad
message (an output no point of its run before that consumption makes).

```
enact_exact: minv roots s ∧ sub J G s ∧ local roots J G ∧ consistent J G ⇒
               (fits R J G ⇔ ∀v e. MEM e (J v) ⇒ ¬bad R roots s e)
enact_join:  two enactable cuts of one branch state join (per vat the longer point) into an enactable cut above both
```

So a branch that guessed wrong is not all lost: exactly the part of it that did not read a wrong guess,
transitively across vats, can be enacted, and those parts have a greatest one. The rest is redone from the new
trunk on the real inputs (fork again).

**A request pending across a fork** (`vatForkEnact`). A request is a world-addressed output; `rq m = SOME (v,k)`
says the input `m` answers request `k` of vat `v`; the world is `responsive` when it answers only requests it
has seen.

```
fork_reply_needs_release: RTC (fstep ww roots) (finit roots) f ∧ responsive rq f.world ∧ reads rq ∧
                          f.brs n = SOME b ∧ MEM (v,k,x) b.held ∧ MEM (usr,i) (J w) ∧ rq (EL i (G usr)) = SOME (v,k) ⇒
                          ¬fits (f.trunk.out usr) J G
```

The reply slot is one input index. Every branch forked after the reply arrived holds a copy of it and may
consume it; a branch that consumed a guess there instead made that slot bad, and nothing it did after reading
it can be enacted (`enact_exact`). Only the enacted branch's consumption enters history, once
(`vatSys.minv`: a message is consumed by its addressee only, once). A branch can never enact the answer to a
request it is still holding back, in any cut: it has to enact the request first (a cut that stops before the
reply), and the real answer is consumed after.

**Merging** (not proved yet; the draft is `deep/screenshot/hol/fork/vatForkMergeScript.sml`, untracked, not
built). What is claimed and what is drafted: there is no merge of two runs that moved the same vat differently
(a state whose logs extend both would need that vat's history to extend two lists that diverge, which is the
prefix order, not a theorem worth stating). For two branches of one state that moved disjoint sets of vats the
draft states

```
merge_disjoint: minv roots a ∧ hrun ww a h1 s1 ∧ hrun ww a h2 s2 ∧ (∀v. v ≠ usr ⇒ ¬(moved a s1 v ∧ moved a s2 v)) ∧
                fits R s1.hist s1.out ∧ fits R s2.hist s2.out ∧ fits R a.hist a.out ⇒
                orun ww (respelt R a) (MAP ho (h1 ++ h2)) (overlay R a s2 (respelt R s1)) ∧ ... (both orders, same state)
```

through `hrun_frame` (a run replayed on another state that agrees with its start on every vat the run moves ends
in the overlay, with the same outputs). Its guessed-input and emit cases go through interactively; the delivery
case does not yet. Note that no hypothesis says the branches consumed no message in common: that follows,
because a message is consumed only by its addressee and the addressee moved in at most one of them.

**The gate** (`deep/hol/livingfork`, on `lturn`, the turn function `living_prog` is translated from).

```
living_gate_world:  ∀rs st hl rl. st.lrole = 8 ∧ st.lrs.rb = RGate 0 hl rl ⇒
                      MAP uncol (to_world (lrun st rs)) = released hl (MAP gmsg rs)
living_gate_silent: st.lrole = 8 ∧ st.lrs.rb = RGate 0 h rl ∧ EVERY (λr. ¬(lnth 1 r = 255 ∧ lnth 5 r = 11)) rs ⇒
                      to_world (lrun st rs) = []
living_fork_refines: RTC (fstep (λd. d = 255w) living_roots) (finit living_roots) f ⇒
                      reach living_roots f.trunk ∧ orun (λd. d = 255w) (minit living_roots) f.world f.trunk ∧
                      ins f.world = f.trunk.out usr
```

With the names removed `living_gate_world` is a buffer flushed on a signal; it is routine. It matters because
it puts the hold in the branch, in the code that runs: a copy that is never sent ENACT says nothing to the world
(`living_gate_silent`). `living_fork_refines` is `fork_refines` at the vats of the running display; the cuts
the fork and the enactment need are the ones `living.sh cut` takes while the display runs
(`livingShot.living_capture` gives `sub`, `local` and `consistent`).

## How much is this

`hrun_project` and `respell` are the hard part: induction from the end of a run with the peel lemmas of
`vatCut`, the slide of a step to the front of a run, and the replay of a run against a different user spool.
`fork_refines` is the theorem O23 asks for: it is about the machine in which every CakeML vat with
`vat_tree` runs (the display, the board, the residents here), and it covers branches whose guesses were partly
wrong (`fits` on a cut, `enact_exact`). `fork_exact` and `fork_held_unseen` follow from it. `slot_once` and
`gate_world` are routine and say so.

## What was false as first stated

- "A branch can be enacted when its predicted inputs equal the real ones." The unit is not the branch but a
  consistent cut of it, and equality is too strong: a guess has to agree with the real input only in the bytes
  its consumer reads. A branch with a wrong guess still has a greatest enactable part (`enact_exact`,
  `enact_join`).
- "Release the chosen branch's held outputs." In what order matters: per vat is not enough, an order across
  vats is part of what the world sees, and only the branch's own emission order restricted to the cut is
  always an order some run produces (`hrun_project`).
- "Which branch may receive the answer to a pending request." Any branch may consume it; what is decided is
  whose consumption enters history. And the case that looks easiest is impossible: a branch cannot enact, in
  one step, both a request it held and the guessed answer to it.
- "Merge needs the two branches to have consumed disjoint messages." Not a separate condition: disjoint vats
  imply it.

## What is open

- The trunk does not run while branches exist (`fs_run` requires no branch). Speculating while the real system
  keeps running needs a branch to be rebased onto a moved trunk; `hrun_frame` covers the disjoint case only.
- The world log the front keeps is not a vat: the theorem says what the world sees if it receives exactly the
  messages addressed to 255; that the front forwards each such file once is trusted transport.
- `play` has not yet been driven by a person; `demo.sh` (the same steps through the same tools) is the checked run.
- Counted resources (O28): a branch could spend a permission the trunk also spends. Here the only effects are
  the gate's messages, which are released once; a permission used once across all branches needs a model of
  such permissions in the vats.
- Merge: `hrun_frame` / `merge_disjoint` are drafted, not proved (delivery case). A resident-supplied merge
  function with its proof obligation (merge = some interleaving of both branches' inputs) is prose only.
