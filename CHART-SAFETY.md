# Choosing one callback under changes of chart

A survey resident must choose a particular proof before it knows which question another vat will ask. Two proofs can both fund every question and still fail to supply a choice. If an allowed chart change leaves the resident’s information unchanged and exchanges those proofs, choosing either name would let a caller distinguish the chart. A commitment already stored in the screenshot creates a different game state. The receiver can check whether *that* proof survives each challenge under its current grants. [Runnable survey](examples/committed_survey.py) · [Survey criterion](hol/chartSafetySurveyScript.sml)

## Running the suspended survey

Run `python3 examples/committed_survey.py` on a configured Candle host. Two independently sealed surveys supply the original middle occurrences. The verifier checks the archived payments. The receiving owner supplies three current relations governing the initial commitment and later challenges. A resident program reads each physical route name and generates a change of chart. The vat checks that the resulting maps are permutations, preserve the published readings, and act on the complete game, including its permissions.

In the run, middle 0 is selected under the original chart. The next chart exchanges 0 and 1 and fixes the public starting state. Its checked refusal gives a word moving each possible fresh selection. The previously selected middle still covers both callbacks. Its continuation suspends on the question itself. Two children reopen that same sealed frame and choose different questions. Both succeed. Following the authored chart and its inverse visits 1 and returns to 0.

The owner then withdraws the first grant for 0. The earlier game cannot authorize a fresh evaluation. Under the replacement cut, both the saved commitment’s coverage and its first callback fail, and the resident can select 1. Withholding the historical proof suspends the caller at its request for the saved commitment. The published result describes the owner’s cut. Every reached game method checks the owner again under the transaction that records the consumer’s answer. A read-only historical result has its own explicitly granted query binding. [Resident and forks](examples/committed_survey.py) · [Game admission](runtime/observation_arena.py) · [Historical binding](runtime/environment_history.py)

## Declaring an arena

A state row has the form `[kind, safe, actions]`. The state’s ordinal names the receiving cut and all the admissible memory represented there. Each action `[consent, successors]` has a local ordinal. Different ordinals can name different proofs even when their successors agree. An action is available when the current cut grants it and its list of possible outcomes is nonempty. All legal outcomes are adversarial.

| Kind | Meaning |
| --- | --- |
| 0 | Explicit refusal. |
| 1 | Successful terminal outcome, provided the state is safe. |
| 2 | Opponent turn. At least one action must be available and every available outcome must be safe to enter. |
| 3 | Resident turn. The resident must choose one available, coherently named action whose every outcome is safe to enter. |

A false safety bit loses immediately. Terminal states have empty action lists. A generator is a list of `[s, t, permutation]` rows. Each row bijects the action slots of state `s` with those of `t`. A generator has unique source and destination states. The receiver checks role, safety, consent, and both inclusions of successor sets under that *same* generator. A partial chart must therefore contain the outcomes of the actions in its domain and range. Inverses and composite chart changes can then be followed without listing every group element. [HOL4 arena validation](hol/chartSafetyArenaScript.sml) · [Generator inverses and total action lifts](hol/chartSafetyGeneratorsScript.sml)

## Reading the result

`runtime.chart_game.solve(kernel, states, charts)` returns the complete winning state list, a table of `[state, action]` at winning resident states, and a rank and explanation for every losing state. The host computes the candidate by propagating failures through predecessor lists. The separate native checker validates its invariant, its equivariant choices and its decreasing loss ranks. A supplied `ChartSafetyWorker` can be kept open for repeated judgments. Actual consent and observations enter through the caller’s arena compiler. [Host and explanation verifier](runtime/chart_game.py) · [Native interface](runtime/chart_safety_native.py) · [Receiving survey compiler](runtime/observation_arena.py)

Starting with all states, remove every currently unsafe or stuck state in one round. On later rounds an opponent needs one outcome already removed to force loss. A resident loses once every available choice either moves under a loop or has an already removed outcome. At most one round per state is needed. A chain leading to refusal attains that bound. Conserving the first removal rank turns a negative verdict into a finite counterplay. Signed generator numbers in a `moved` reason give an actual path that returns to the same state with a different proof. Positive numbers count forward from generator 1. Their negatives follow its inverse. [Greatest fixed point](hol/chartSafetyFixpointScript.sml) · [Sharp round bound](hol/chartSafetyBoundScript.sml) · [Signed generator replay](hol/chartSafetyLoopReceiptScript.sml)

Within a connected chart component the solver chooses an action at its least numbered state and transports it to the other winning resident states. Independent tie-breaking at each state can fail this check. For example, when the chart from 0 to 1 exchanges two eligible proof names, selecting local slot 0 in both states violates equivariance. Selecting slot 0 at state 0 and slot 1 at state 1 can satisfy it. Reachability on pairs of state and action detects composite loops, including loops made of two different generators when neither generator is itself a loop. The orbit search pops at most one more work item than there are supplied flat edges. [Orbit computation](hol/chartSafetyOrbitScript.sml) · [Traversal bound](hol/chartSafetyOrbitCostScript.sml) · [Policy construction](hol/chartSafetyGameScript.sml)

The fixed point concerns safety for every finite interaction prefix, with successful termination represented explicitly. On this finite arena of represented information, history-dependent choices cannot enlarge the winning region. A promise that an answer eventually arrives under fair scheduling requires a further progress condition. If two private histories may change what a resident can choose, the information supplied to the arena has to account for that distinction. [History-sensitive strategies and positional sufficiency](hol/chartSafetyPlayScript.sml)

## Verifying a certificate

The compiled word worker offers three operations. Mode 1 synthesizes a canonical policy and least ranks. Mode 2 checks that exact canonical presentation. Mode 3 accepts other coherent winning tables and sufficient positive loss ranks. It checks each proposed winning choice, every possible successor, every generator row, and the local refusal obligation relative to smaller ranks. It can establish the same boundary without repeating fixed-point synthesis. [Local checker](hol/chartSafetyCertificateScript.sml) · [Exactness of the checked region](hol/chartSafetyRegionScript.sml) · [CakeML execution and wire framing](cake/chartSafetyTranslationScript.sml)

In a parked survey with a finite set of authorized middle proofs, defeat also admits a compact explanation. For each middle that survives consent and chart loops, exhibit one permitted final question it cannot serve. Different proofs can require different counterquestions. HOL4 gives a family where any diagnostic that preserves failure needs as many distinct questions as there are eligible middles. [Survey counterquestions](hol/chartSafetySurveyChallengeScript.sml)
