# What survives a change of observer?

A survey offers route codes 7 and 88. At another cut the codes are 1 and 88. The old reader translates 7 to 1 and adds a calibration of 8 from the parked call's journal. The new reader adds its own recorded calibration. Both can report exactly 9 and 96. An assertion about *every reading* survives this change, including one whose author has never seen either survey. A client that branches on the raw route code can distinguish the two cuts.

The same survey has a second reader that charges the receiving epoch for the recalibrated route. Now the attainable readings are 10 and 96. To transport an assertion already established at both old readings, one check at 10 suffices. In the opposite direction the missing check is at 9. Run `python3 examples/scoped_observation.py` on a configured Candle host to obtain both certificates. The example carries the survey to another vat and verifies the publications after the issuer goes offline. [Survey source](examples/scoped_observation.py) · [Publication and verification](runtime/scoped_observation.py)

## The predicate and the reader

Write `A = f[X]` for the set of results that the earlier reader `f` can obtain from its fiber `X`, and `B = g[Y]` for the corresponding later set. The input types, cases and programs can all change. The two readers agree on the type of their outputs. For a predicate `P` on those outputs, universal truth means `A ⊆ P`. Existential truth means there is a member of both `A` and `P`.

| Evidence held at the old cut | Exact obligation at the new cut |
| --- | --- |
| Every old reading satisfies `P` | Check `P` on `B ∖ A`. |
| No old reading satisfies `P` | Search `B ∖ A` for a witness of `P`. |
| A specific reading `z` witnesses `P` | That same output can witness the new claim precisely when `z ∈ B`. Recovering a particular occurrence requires choosing an actual preimage under `g`. |

For every predicate at once, a universal proof goes forward without new checks exactly when `B ⊆ A`. An existential proof goes forward exactly when `A ⊆ B`. For a *particular* predicate, shared counterexamples can settle both universal readings and shared witnesses can settle both existential readings. Otherwise, compare what the predicate says about the gained and lost parts. Each member of `B ∖ A` is indispensable for an arbitrary predicate: the predicate true everywhere except that member witnesses the omission. [Exact predicate and adjunction laws](hol/observerRefoliationScript.sml)

The executable audit runs each authored reader at every original ordinal, using the matching parked journal, and retains the ordered pairs of candidates and readings. It stops if either reader cannot produce a valid word. Repeated readings need one predicate check in first-use order. An immutable publication records both occurrence tables. A receiving query can enumerate the readings or ask `lift(position, choice)` for the selected matching occurrence in the second table. `pull` searches in the opposite direction. Two positions that agree on a reading can have different candidate numbers and can both be reported. The certificate is a theorem about these two finite tables. An independent scoped seal identifies which publication the receiving vat is verifying. [Native correspondence](cake/scopedObservationExecutionScript.sml) · [Finite Candle laws](hol/scopedObservationCandleScript.sml) · [Methods on a verified publication](runtime/environment_observation.py)

## Keeping an archive across an intervening cut

Three admitted clocks select leaves of the same event catalog. Three resident field programs produce the observations below.

| Turn | Readings | Requests using only the preceding cut | Requests retaining earlier proofs |
| --- | --- | --- | --- |
| First | 3, 7 | Start with both checked | Start with both checked |
| Middle | 3, 11 | 11 | 11 |
| Last | 7, 13 | 7, 13 | 13 |

Eleven matters for a client that visits the middle cut. Seven matters for a client at the last cut whose available view is only the middle one. A client with the original archive can recover seven and asks only for thirteen. A direct first-to-last comparison also asks only for thirteen, but would omit the evidence needed at the middle. [Checked catalog, clocks and reader programs](hol/observerArchiveClockScript.sml)

For three supports `A, B, C`, the union of adjacent requests equals the direct request precisely when `B ⊆ A ∪ C` and `A ∩ C ⊆ B`. The first condition rules out a reading born and lost in the middle. The second rules out an old reading disappearing there and returning. Over any finite itinerary, a retained archive charges a reading only on its first unheld occurrence. The schedule using only the last cut agrees turn for turn exactly when no previously held reading returns after a gap. If the receiving cut changes its acceptance of archived evidence, previously seen readings with no currently admissible proof form a second, disjoint source of debt. [Archive composition, exact schedules and revalidation](hol/observerRefoliationArchiveScript.sml)

## When the reader makes decisions

A witness-bearing archive poses a stronger question than equality of observed values. Suppose it already contains a checked section over `A`, giving one witness at each reading. Restricting a compatible completed section to `B ∖ A` recovers exactly what a donor supplied. Conversely patching those fresh witnesses into the old section reconstructs the whole extension. When a new point shares an old reading but changes the evidence it accepts, that point must also accept the exact recorded witness. A witness chosen separately for each hidden point may fail this condition. [Restriction, patching, and changed acceptance](hol/observerSectionExtensionScript.sml)

A program can ask whether every hidden starting world has *some* successful continuation satisfying a postcondition. Two fibers can have the same pooled answers and disagree about this question. If `A(x)` is the old set of reachable readings from world `x` and `B(y)` is the new set from `y`, every such possibility transfers precisely when each `B(y)` contains a whole `A(x)`. To see necessity, pick an uncovered `y` and test “the reading is outside `B(y)`.” Every old world can pass and that new world cannot. The same condition handles the reverse question about one world guaranteeing a postcondition. Sequential composition uses the actual returned value, state and recorded trace inside the next program. [Dynamic modalities, separating postconditions and bind](hol/dynamicFiberSupportScript.sml)

For a resident that must choose its next move, the issue is which histories its reader merges. A fixed old policy can be replayed against every opponent on the same game exactly when it chooses the same action at every pair of its reachable decision histories that the new reader identifies. Applying this test to each old policy characterizes preservation of every winning payoff, including payoffs on traces and final worlds. Two images can have identical outcome sets while their available strategies differ. [Full-play and winning-policy criteria](hol/dynamicPolicyGameTransportScript.sml) · [Concrete collision](hol/dynamicPolicyCollisionScript.sml)

## Committing to an intermediate occurrence

Suppose the end cut offers two authorized occurrences of the same reading. The source can reach two intermediate occurrences. From the first, the next gate admits only end position 0. From the second, it admits only end position 1. If the caller says which endpoint it wants *before* the resident chooses a middle occurrence, either request can be satisfied. If the resident must commit to a middle occurrence first, neither choice can answer every possible request.

For any chosen intermediate occurrence, the exact assumption on an open caller is that it never asks for one of the authorized direct endpoints that this occurrence cannot cover. A consumer that reads only the value 96 has a weaker assumption than a consumer that needs the original endpoint position. More generally a committed middle preserves every predicate on a consumer's readout precisely when each directly authorized endpoint has an authorized routed substitute with the same readout. Direct, first-leg and second-leg permissions enter this calculation separately. [Exact open-caller and readout criteria](hol/observerFactorScript.sml)

## When several answers must come from one run

Consider two possible two-port images `00` and `11`, compared with `01` and `10`. Either environment can exhibit either bit at either port. Only the first can produce two equal bits in a joint interrogation of one seed. Choosing a new archive independently for each answer would manufacture transcripts. [Two-port histories](hol/foliationCorrelatedProbeScript.sml) · [Adaptive interrogation on successive residuals](hol/foliationAdaptiveProbeScript.sml)

For a finite roster of `N` target images, either one image agrees with a fixed source on *every* permitted probe history or a tape of at most `N` experiments excludes them all. In the one-shot port model each experiment needs at most one probe before its read. The HOL checker returns a matching archive or the excluding tape. An infinite roster can supply different matching images for every finite tape and still have no image that realizes the entire future. This checker is executable HOL. The deployed scoped observation endpoint verifies the paired finite reader tables described above. [Constructive finite checker](hol/foliationRosterDecisionScript.sml) · [Unbounded language and infinite-roster counterexample](hol/foliationHistoryLanguageScript.sml)
