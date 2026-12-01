# The resident language

Design for [OPEN.md](../OPEN.md) O2 (one typed language with requests, compiled to the vat), and through it
O3, O11, O24 and O25. Nothing here is built. HOL text below is a draft and is marked so. The companion
[PROTOCOL.md](PROTOCOL.md) defines the messages; [FIXITIES.md](FIXITIES.md) lists what this replaces, and its
row numbers (A1, B4, D2, ...) are cited where a construct removes one.

Today a resident is a role number inside one HOL turn function (`lturn`, `deep/hol/living/livingScript.sml`),
its messages are byte lists matched on `kind = n ∧ snd = m`, its pending request is a field it keeps by hand
(`wait : (num # kont) option`, `deep/hol/upgrade/residentsScript.sml`), and each theorem about it is proved
for that role. The language below is called **Res**. A resident is a Res object; every Res program is a state
of one compiled program, so the theorems about that program hold of all of them.

Contents: 1 the decision that shapes everything; 2 syntax; 3 types; 4 what the checker guarantees;
5 dependent types; 6 semantics; 7 the turn function; 8 compilation; 9 the existing residents; 10 theorems;
11 cost and order of work; 12 what is unsolved.

## 1. The decision: the language machine is the turn function

`host_prog_host_tree` (`deep/hol/host/vatHostScript.sml`) turns any translated pure function
`turn : 's -> mlstring -> 's # mlstring list` into a journalling vat. Res uses it once. The Res machine is
one HOL function

    rturn : image -> mlstring -> image # mlstring list

where an `image` is a first-order value holding the objects of a vat: their code as syntax trees, their
state, their suspended computations, their facet table. `res_prog = host_prog res_decs «rturn» «rinit»
«rboot»` is one CakeML program, compiled in the logic for x64 and arm8 as `living_prog` is today. Every vat
in the system runs it. What differs between vats is the image, and the image is built from the messages the
vat has consumed, starting with an `Install` that carries code (today's `lconfig` does this with seven role
numbers).

Consequences, each used below:

- **Code is state.** Installing, inspecting, replacing and sending code are operations on data. They need
  no `Eval`, run on both instruction sets, and are recorded in the journal because the message that carried
  the code is a journal record (E1, E2, E3).
- **The disciplines are the runtime's.** Colour stamping, holding world-bound sends in a branch, typed
  decoding, reference confinement and time slices are done by `rturn`, so they hold of every program by one
  proof about `rturn` (D1, D3).
- **Spawn is not a new step of the specification machine.** Every vat id that has consumed nothing runs
  `res_prog` in state `rinit`; a spawn is the first message to a fresh id.
- **A suspended computation is data.** A strand waiting for a reply is a control term, an environment and a
  stack of frames, each naming a code id and a position in it. It can be listed, typed against new code,
  parked and carried in a snapshot (B4, D2, E4).
- **`Eval` becomes an accelerator.** On x64 a segment of code may be compiled by the in-image compiler and
  run natively, behind a theorem that the compiled segment computes what the interpreter computes (section
  8). The image is the same value in both tiers, so a capture taken where code ran compiled continues where
  it runs interpreted.

The interpreter does not make programs small. Res has higher-order functions, recursive data types,
polymorphism, general recursion, exceptions, mutable object state, requests, object creation, spawn and
reflection. What the interpreter buys is that the hard theorems are stated once about `rturn` and the type
system, and not once per resident.

## 2. Syntax

ML-family, so that the route to CakeML is short and the embedding in HOL is the usual one. A program is a
list of declarations.

```
decl   ::= datatype ('a ..) t = C1 of ty | ... | Cn of ty [ | .. ]   -- trailing `| ..`: open, may gain constructors
         | datatype t += C of ty                                    -- a constructor added to an open type
         | type ('a ..) t = ty
         | interface I [extends J] = { sig ; ... }
         | fun f p ... = e
         | object K (x : ty, ...) : I + ... [delegate e] = { member ... }

sig    ::= [query] m : ty -> ty [latest | any]     -- a selector: argument type, reply type, delivery mode
         | prop x : ty                             -- a property: get/set/exists are derived
         | part x : I list | part x : I            -- contained objects: specifiers resolve through these

member ::= state x : ty = e                        -- a field of the object's state record
         | fun f p ... = e
         | on m p [via x] = e                      -- handler for selector m; x is the tag of the facet used
         | on _ (s, a) = e                         -- handler for every selector with no other handler

e      ::= x | lit | C e | (e, ..., e) | {l = e, ...} | e.l | fn p => e | e e
         | let p = e in e | case e of p => e | ... | if e then e else e | e ; e
         | raise e | e handle p => e | ...
         | x := e                                  -- assign a state field of this object
         | ask e.m(e)                              -- request: suspend this strand until the reply
         | ask e.⟦e⟧(e)                            -- the same with a selector that is a value
         | tell e.m(e)                             -- send; no reply slot
         | e @ spec                                -- a reference narrowed to a part (PROTOCOL.md, specifiers)
         | new K(e, ...)                           -- an object in this vat: {it : ref I_K, meta : ref Meta}
         | spawn e (e, ...)                        -- a vat running one object of the given code
         | restrict e to J [tag e]                 -- attenuate: {it : ref J, revoke : ref Revoker}
         | self | defer                            -- own reference; take this request's reply slot as a value
         | <| member |>  |  ~e                     -- quotation of syntax, and antiquotation inside it
         | check e as K                            -- run the checker on an `ast`: (code K, diagnosis) result
         | ?h : ty                                 -- a typed hole
         | prim f (e, ...)                         -- a library function fixed in the image (section 8)
```

`tell e.m(a)` may be written `e ! m(a)`. There are no reference literals: no expression denotes a
reference from a number.

## 3. Types

```
ty  ::= int | bool | str | bytes | unit | 'a
      | ty * ... * ty | {l : ty, ...} | (ty, ...) t          -- data
      | ty -ε> ty                                            -- functions; ε ∈ {p, q, a}
      | ref I                                                -- a capability to something speaking I
      | sel I ty ty | key ty                                 -- a selector of I as a value; a property key
      | code K | ast                                         -- checked code of class K; raw syntax
      | iface | tag | receipt                                -- interface description; facet tag; who answered
```

**Effects** are three, ordered `p ⊑ q ⊑ a`. `p` (pure): no field access, no sends. `q` (query): may read
fields and `ask` selectors declared `query`. `a` (act): may assign, `tell`, `ask` anything, create,
spawn. A selector declared `query` must be handled at effect `q`. This is what makes "a program is a
composition of queries over environments" (AMBITION idea 4) a checked property instead of a way of
speaking: a strand of effect `q` changes nothing anywhere, so it may be re-asked after a fork, reordered
with other queries and cached against the receipts of its answers (O26, O29).

**Sendable types** are those without `-ε>`: data, references, selectors, code, syntax, interface
descriptions, tags, receipts. Only sendable values cross between objects. A closure is not sendable; code
is.

**Interfaces.** `interface I = { m_i : A_i -> R_i }` with `A_i`, `R_i` sendable. `ref I ≤ ref J` when
every selector of `J` is in `I` at the same type (width only). A declaration `prop x : τ` gives the key `I.x : key τ`. This subtyping is a view; it removes no
authority. Authority is removed by `restrict`, which makes a new facet (PROTOCOL.md). The reply type of a
request depends on the request through the selector's index: `I.m : sel I A_m R_m`.

The judgment is `Σ; Φ; Γ ⊢ e : τ ! ε`: `Σ` the declarations, `Φ` the fields of the enclosing object and
its own interface, `Γ` the variables. The rules that are not ML's:

```
Γ ⊢ r : ref I ! ε    (m : A -> R) ∈ I    Γ ⊢ a : A ! ε
-------------------------------------------------------- ASK      (! q if m is a query and ε ⊑ q)
Γ ⊢ ask r.m(a) : R ! a

Γ ⊢ r : ref I    Γ ⊢ s : sel I A R    Γ ⊢ a : A
------------------------------------------------- ASK-SEL
Γ ⊢ ask r.⟦s⟧(a) : R ! a

Γ ⊢ r : ref I    (m : A -> R) ∈ I    Γ ⊢ a : A
------------------------------------------------ TELL
Γ ⊢ tell r.m(a) : unit ! a

(x : τ) ∈ Φ                      (x : τ) ∈ Φ    Γ ⊢ e : τ
---------------- FIELD            ---------------------------- ASSIGN
Γ ⊢ x : τ ! q                     Γ ⊢ x := e : unit ! a

(m : A -> R) ∈ I_K    Φ_K; Γ, p : A, x : tag ⊢ e : R ! ε    ε ⊑ q if m is a query
----------------------------------------------------------------------------------- HANDLER
Φ_K ⊢ on m p via x = e   ok

Φ_K; Γ, s : sel I 'a 'b, a : 'a ⊢ e : 'b ! a       'a, 'b not free in Γ
------------------------------------------------------------------------ HANDLER-ANY
Φ_K ⊢ on _ (s, a) = e   ok

class K (x_i : τ_i) : I ∈ Σ    Γ ⊢ e_i : τ_i                  Γ ⊢ c : code K    K (x_i : τ_i) : I    Γ ⊢ e_i : τ_i
---------------------------------------------- NEW           ------------------------------------------------- SPAWN
Γ ⊢ new K(e_i) : {it : ref I, meta : ref Meta} ! a            Γ ⊢ spawn c (e_i) : {it : ref I, meta : ref Meta} ! a

Γ ⊢ r : ref I    J ⊆ I    Γ ⊢ t : tag
----------------------------------------------------------------- RESTRICT
Γ ⊢ restrict r to J tag t : {it : ref J, revoke : ref Revoker} ! a

Γ ⊢ e : ast                                                  the reply type of the handler in scope is R
------------------------------------------------- CHECK      --------------------------------------------- DEFER
Γ ⊢ check e as K : (code K, diagnosis) result ! p            Γ ⊢ defer : ref (Resolver R) ! a

------------------- HOLE
Γ ⊢ ?h : τ : τ ! a
```

HANDLER-ANY is what types a forwarder, a logger or a membrane: one handler for every selector, polymorphic
in the argument and reply types, which can only pass the request on (`ask target.⟦s⟧(a)`), since it knows
nothing about `'a`. `delegate e` on an object is HANDLER-ANY with body `ask e.⟦s⟧(a)` except that the
runtime passes the original reply slot on instead of making a second one, so the delegate answers the
original asker. The object's interface is its handlers' plus the delegate's (HyperCard's message path, as a
rule of the language).

`defer` hands the handler its own reply slot as a capability. The handler then returns without replying,
and whoever holds the slot resolves it once. A request can be answered later, by another strand or by
another vat.

**Code as data.** `ast` is a Res datatype (`exp`, `pat`, `member`, `decl`), declared in the image's basis
with one constructor per syntax form, a hole node included. A program can build, take apart and send it.
`<| on press p = n := n + 1 |>` is an `ast` literal; `~e` splices. `code K` has no constructor: the only
way to get one is `check`, which runs the type checker (itself part of `rturn`) on an `ast` against class
signature `K`. When a `code K` value arrives in a message it is checked again by the typed decoder
(PROTOCOL.md), so every `code K` in any image is well typed at `K`. Syntax has no node for a reference:
code carries no authority. A script recorded from a person's gestures is the term
`fn (r1, ..., rk) => (tell r1.m1(a1); ...; tell rk.mn(an))`, its arguments literal and each reference it
touched a parameter.

**Holes.** `?h : τ` has type `τ`. A program with holes checks and runs. A strand that evaluates a hole
parks there. Filling the hole is an upgrade of that member (section 6.5), after which the strand continues.

## 4. What the checker guarantees, and what it does not

The checker is a HOL function `check_members : sig -> members -> diagnosis + checked`, translated, in the
image, called by `check` and by the typed decoder. It is bidirectional with first-order unification for the
ML fragment. It is decidable: there is no term in a type (section 5) and no subtyping other than interface
width, which is a set inclusion.

It must guarantee:

1. **The machine does not go wrong.** A checked image never reaches the machine's `Wrong` state: no
   application of a non-function, no match with no arm on a closed type, no field of the wrong type, no
   selector the target's interface lacks at the type sent.
2. **Decoded is typed.** Every value a strand receives (a handler argument, a reply) has the type the code
   was checked against, whoever sent it: the decoder checks the bytes against the type and refuses or parks
   what does not fit. Safety of one vat therefore assumes nothing about any other vat.
3. **Among checked vats nothing is refused for its type.** If every image is checked and interfaces agree
   on what a digest names, no message is refused as `BadArg` or `NotUnderstood`. The only typed message a
   receiver cannot take at once is a reply whose constructor is newer than the waiting frame (section 6.5).
4. **References are not made from data.** There is no introduction form for `ref` other than `self`,
   `new`, `spawn`, `restrict`, `defer` and receipt in a message. Capability safety (T3) is a theorem about
   `rturn`; the type system's part is that a well-typed program cannot ask the machine to do otherwise.
5. **Queries do not act.** A handler of effect `q` leaves every object's state unchanged and sends only
   queries.
6. **Upgrades owe exactly the new cases.** The checker, run against a live image, computes for a proposed
   replacement of a member the set of (suspension point, constructor) pairs for which code is missing
   (section 6.5, T4).

It need not guarantee:

- **Termination.** A strand may loop. The runtime slices it (section 7), so the vat, the other objects of
  the vat and the capture protocol are unaffected, and the looping object's holder can kill it.
- **That a request is answered.** "Acted" and "never received" look the same to the asker (AMBITION); a
  strand may wait for ever. Time limits are requests to a clock resident.
- **Exhaustiveness on open variants** without a default arm: a `case` on a type declared `| ..` may list
  the constructors it knows. An unlisted constructor is the parked case.
- **Resource bounds.** Memory is CakeML's; O19 is untouched.
- **Agreement with a specification.** Types here do not carry proofs. A resident's functional correctness
  is proved in HOL about its meaning under `rturn`, or about its `prim`s (section 8).

## 5. Do dependent types earn a place?

Three things in this project ask for a type that mentions a term.

*(a) The reply type depends on the request.* This is O2's wording. Indexing does it: a selector is
`sel I A R`, a generic handler is polymorphic in `A` and `R`, and a property key is `key τ` with
`get : key 'a -> 'a`. No term occurs in a type, and checking stays ML's.

*(b) The type of a later question depends on an earlier answer.* When the earlier answer is a selector or a
key, (a) covers it. When it is an interface found at run time (`describe` returns an `iface` value), the
program uses `narrow r to I : (ref I) option`, a test against the description. That is a run-time check
with a static result type, not a dependent type.

*(c) An answer is the answer to this question.* The papers' release criterion: "substituting an authentic 1
from a different question must fail." Here a term in a type is the direct statement:
`receipt(r, q, v)`, the evidence that reference `r` answered request `q` with `v`. Without it the program
compares fields of an untyped `receipt` at run time.

The attic has a checker for precisely the shape (c) needs. `cubical/GenerativeTelescope.agda` is a de
Bruijn system whose types are `name | reply k | pi A B | sigma A B` over simply typed terms, in which the
only type former that mentions a term is `reply k` and the only conversion is at those keys;
`cubical/GenerativeNormalCheck.agda` decides typing with a refutation in the negative case. Its limits are
stated in the ledger: it is in Agda, it is about no program that runs, and it decides typing **of terms
already in normal form**; the normaliser (`cubical/PureLambda*`) is for the simply typed calculus and is a
separate development.

The decision:

- **Version 1 has no dependent types.** Guarantees 1 to 6 need none, every existing resident is typed
  without them, and the checker stays a first-order unifier that is cheap to prove sound and to run in the
  vat.
- **Stage 2 adds one dependent type former, `receipt(r, q, v)`, and telescopes over it**, with the index
  language restricted to *variables and constructors of sendable data*. Then every index term is a normal
  form by construction: there is no redex in a type, conversion is syntactic equality under substitution,
  and the attic's algorithm is complete for the system as it stands. Its restriction to normal forms stops
  being a restriction. The port is to HOL over raw de Bruijn syntax (O1 asks for HOL so the checker runs in
  the vat). At run time the indices are erased to an equality check in the decoder: a `receipt(r, q, v)`
  arriving in a message is accepted when its fields equal the indices.
- **Π over arbitrary terms, a universe, and conversion by normalisation are not adopted.** They need the
  normaliser inside the checker and a normalisation proof in HOL (O1), and no resident or protocol rule in
  this design is stated more weakly for their absence. If one appears, the place to add it is the index
  language, and the cost is O1.

## 6. Semantics

### 6.1 Values, objects, strands

Values are trees: integers, strings, constructor applications, tuples, records, closures (a code id, a
position, an environment), references, selectors, code ids, syntax. There are no ML reference cells and no
arrays, so no sharing and no cycles. Mutable state is the fields of objects and nothing else. The whole
image is therefore one first-order term, which is what makes a snapshot a derived encoder (T7) and a
suspended strand something the checker can type.

An **object** has a table of members (each a code id), a state record, a mailbox and an optional delegate.
A **strand** is one handler invocation in progress: a CEK configuration (control, environment, frame stack)
plus the object it belongs to, the reply slot it owes, the object's state as it was when the current
segment began, and the sends the current segment has made.

### 6.2 Segments are atomic

A **segment** is the run of a strand from its start, or from a reply, to its next `ask`, its end, or a
hole. The source semantics has one transition per segment:

- An object runs one segment at a time. A message for an object that is running waits in its mailbox.
- The sends of a segment are released when the segment ends. A segment that raises an exception no handler
  catches restores the object's state to the segment's start, releases nothing, and the request it was
  serving is refused with `Raised v`.
- At `ask`, the strand is stored under a fresh request number with the reply type it expects, the segment
  ends, and the object is free. Other messages to the object are handled while the strand waits. When the
  reply comes, the strand runs its next segment against the object's state as it is then: local variables
  are captured, fields are not.
- A segment that does not end is an object that stays busy. Nothing it did is visible, and killing the
  object (through its meta facet) leaves no trace of the segment.

This is E's turn discipline with the continuation stored as data and the transaction boundary at the
segment. It is also exactly what the hand-written counter of `deep/hol/upgrade` does: it keeps receiving
feed values while it waits for the keeper.

### 6.3 Source semantics, drafted

```
(* UNBUILT DRAFT.  The source machine: logical messages, whole segments. *)
Datatype:
  outcome = Done v                     (* handler finished: reply v to the slot *)
          | Asks rf sname v ty kont    (* suspended: target, selector, argument, expected reply type, rest *)
          | Holed num kont             (* reached hole h *)
          | Raised v
End

(* big-step evaluation of one segment; coinductively, a segment may also have no outcome *)
seg_eval : codes -> obj -> control -> (obj # msg list # outcome) -> bool

Datatype:
  slabel = SRecv msg                   (* a logical message is accepted into a mailbox or resolves a request *)
         | SCommit num (msg list)      (* object o ends a segment and releases its sends *)
End

sstep : simage -> slabel -> simage -> bool
```

The meaning of an object, for O2's "source semantics as an interaction tree over the request signature",
is the tree `obj_tree codes o : (slabel-event, unit) itree` obtained by unfolding `sstep` over the
signature whose questions are `Asks` and whose answers are the values of the expected reply type. T1(b)
relates it to the compiled program's tree.

### 6.4 Creation

`new K(args)` adds an object to the image, with a fresh facet for its full interface and a fresh meta
facet. `spawn c (args)` allocates the child vat id `self_vat ++ [n]`, `n` the image's allocation counter,
and sends the child `Install c args` followed by nothing else in that segment's order; it returns
references to the child's first two facets, which are fixed numbers. The child's image is `rinit` until its
`Install` arrives; a message that overtakes the `Install` (the spool reorders) is held and delivered after
it. All numbers an image allocates (objects, facets, requests, children) come from one counter that only
grows, so no number is used twice, and a replay allocates the same numbers.

### 6.5 Upgrade

An upgrade is a message to an object's meta facet: `install {decls : ast list, members : ast list, extend :
(field * ty * ast) list, arms : (point * ast * ast) list}` (new or extended declarations, replaced or added
members, new state fields with their initial values, and arms for suspension points). The runtime checks it **against the live
image** and applies it at a segment boundary of that object, or refuses with the diagnosis.

A waiting strand holds frames that name old code ids. Old code stays in the image while any frame or
closure names it. What the check requires depends on the kind of upgrade.

*Conservative* (the state record gains fields; open variants gain constructors; interfaces gain selectors;
handlers for existing selectors are unchanged): old frames run old code on the new state, which they can,
because old code names only old fields. For each strand of this object waiting at point `ℓ` for a reply of
type `R`, where the new declarations make the reply type `R'`, the upgrade owes an arm for each constructor
of `R'` not in `R`, written against the new state and the frame's captured variables. Nothing else is owed.
The set

    owed img o u = { (ℓ, C) | a strand of o waits at ℓ for R, C ∈ ctors R' \ ctors R, u has no arm for (ℓ, C) }

is computed by the checker and must be empty; it is what an authoring tool shows as "this is waiting and
has no case for `By`".

*Parking.* A reply that does not decode at the type its strand expects is not dropped and not given to a
default: the pending entry becomes `Parked` with the raw reply. After any upgrade of the object, parked
replies are tried again. So a `By 2` that reached version-1 code is delivered to the version-2 arm when it
is installed (`counter_reply_early` and the `keep` predicate of `vturn`, for every resident). A hole is the
same state: a strand parked on a case nobody has written.

*Non-conservative* (a field changes type or disappears, a handler for an existing selector is replaced, a
closed type changes): the upgrade carries a migration `mig : old_state -> new_state` as code. A replaced
handler affects only requests that arrive later. The check refuses the upgrade while any waiting strand or
stored closure of the object names a changed field or type, unless the upgrade supplies a replacement
continuation for that suspension point or severs the strand (its request is refused with `Severed`). The
position of such an upgrade in the journal is observable (`keeper_position_matters`); it is a journal
record, so replay puts it at the same point.

## 7. The turn function

```
(* UNBUILT DRAFT *)
Type vid = “:num list”                 (* a vat id: the spawn path; [] is the outside world *)

Datatype:
  rf = <| rvat : vid; rfacet : num; repoch : num |>
End

Datatype:
  facet = <| fobj : num; fallow : sname list option;   (* NONE: every selector of the object *)
             ftag : v; fepoch : num; flive : bool; fparent : num option; fonce : bool |>
End

Datatype:
  pending = Waiting strand ty | Parked strand ty bytes | AtHole strand num
End

Datatype:
  image = <| ivat : vid; iborn : bool; ihold : bytes list;     (* messages that overtook Install *)
             icol : num;                                        (* highest capture colour consumed *)
             icodes : (cid # member) list;
             iobjs : (num # obj) list; ifacets : (num # facet) list;
             irun : strand list; ipend : (num # pending) list;
             inext : num;                                       (* one allocation counter *)
             ilink : link;                                      (* reassembly and ordering buffers *)
             ispec : bool; iheld : bytes list;                  (* a branch: world-bound sends held *)
             ipoked : bool |>
End

Definition rturn_def:
  rturn img r =
    let img1 = img with icol := MAX img.icol (frame_col r) in
    let (img2, msgs) = link_in img1 r in            (* reassemble; release in per-reference order *)
    let img3 = FOLDL accept img2 msgs in            (* typed decode against the facet; mailbox, resolve,
                                                       kernel selector, or a refusal queued for the sender *)
    let (img4, outs) = run slice img3 in            (* at most `slice` machine steps over irun *)
    let (img5, wake) = if img4.irun ≠ [] ∧ ¬img4.ipoked
                       then (img4 with ipoked := T, [poke img4.ivat]) else (img4, []) in
    let (img6, rel) = hold_world img5 (outs ++ wake) in
      (img6, MAP (stamp img6.icol) (link_out img6 rel))
End
```

`run` is the small-step CEK machine iterated at most `slice` times, a total function. If strands remain
runnable the vat sends itself one `poke`, a kernel message, and continues when it is delivered. So a long
computation is many turns, other objects' messages are handled between slices, a capture can fall in the
middle of a computation, and a script that loops costs one journal record per slice until its holder kills
it. Under classic Mac OS one looping application stopped the machine.

`stamp` and the first line are the colour rule. `hold_world` is the fork rule: while `ispec` is set, frames
addressed to the outside world go to `iheld`; the kernel selectors `enact` and `drop` release or discard
them. `accept` is the only place bytes become values, and it is typed.

The refinement between `rturn` and the source machine of 6.3 is a weak simulation in which link frames of
an incomplete message, messages held for ordering, slices that end no segment, and pokes are silent
(T1(b)). It has the shape of `cluster_refines`, where crash and replay are silent.

## 8. Compilation to CakeML

**Tier 0, on both instruction sets.** `rturn` and everything it calls are HOL functions the CakeML
translator accepts (first-order, datatypes, association lists or balanced trees for the tables).
`res_prog` is compiled in the logic for x64 and arm8. Installing code is consuming a message.

**Library functions.** `prim f` names a pure total HOL function translated into `res_decs` when the image
is built, with a Res type. The display's `compose`, `pix`, `diff_rows` and `render`, the worker's
`ws_step`, a font rasteriser, a compressor are prims. Their HOL theorems (`compose_visible`,
`redraw_compose`, `wire_replaced_route_never_reappears`) are about the function the Res program calls, so
they carry over to residents that use them. A prim cannot be added at run time in tier 0. This is the
Toolbox in ROM, with proofs.

**Tier 1, x64, after O31.** The image holds the Res-to-CakeML compiler as a prim:
`cml_of : member -> dec list`. The tier-1 program is `res_prog` with one change: when a member is installed,
the host also hands `cml_of member` to `Eval`, which yields a CakeML closure
`seg_c : image_state_v -> control_v -> outcome_v` over the *interpreter's own value datatype* (declared once
in `res_decs`, so no fresh type stamps are created per install), and records it in a table from code id to
closure outside the image. `run` consults the table: a segment whose code has an entry is run by the
closure, otherwise by the interpreter. The journal records the source, because the install message is a
record. A restart replays the journal and compiles the same members again at the same points, as
`deep/living/eval` does today by hand. The table is a cache: it is not in the image, not in a capture and
not in a snapshot.

A compiled segment runs from a suspension point to the next and returns an `outcome` in the interpreter's
representation, so the strand stored at an `ask` is the same data in both tiers. Compiled code is not
sliced inside a segment. Either the compiler inserts a step budget at calls and loop heads that returns a
`Yield` outcome carrying the reified frames, or only members the checker can see terminate (structural
recursion) are compiled and the rest stay interpreted. Version 1 of tier 1 takes the second.

The theorem (T8) is ordinary compiler correctness for `cml_of` against CakeML's functional big-step
semantics, plus the statement that the tier-1 program's tree (the `Eval` tree of `deep/hol/evalc`) is the
same `host_tree rturn rinit []`. With it every other theorem transfers, and `resume_by_replay_eval` gives
resume for the compiled tier.

## 9. The existing residents

Interfaces first. Surfaces are facets of the compositor; the surface's number is the facet's tag. The
epoch, birth and cursor bytes that today's residents copy from every message into every update
(`rsid`, `rep`, `rbi`, `rseq`) are in the reference and the protocol header and do not appear.

```
datatype event = Press of {x : int, y : int, button : int} | Release of {x : int, y : int, button : int}
               | Motion of {x : int, y : int} | Key of int

interface View    = { attach : ref Surface -> unit;  event : event -> unit }
interface Surface = { update : picture -> unit latest;  rewire : ref View -> unit }
interface Sink    = { value : int -> unit }
interface Ticked  = { tick : {h : int, m : int, s : int} -> unit latest }

datatype action  = Add | Reset
datatype verdict = No | Yes | ..                       -- open: version 2 adds By
interface Keeper = { may : action -> verdict }

interface Gate    = { effect : bytes -> unit }
interface GateCtl = { enact : unit -> int;  drop : unit -> int }

interface Port    = { out : (tag * bytes) -> unit }    -- a device or the outside world (PROTOCOL.md section 7)
interface Input   = { input : bytes -> unit }
interface Wm      = { open : (geom * ref View) -> tag;  revoke_surface : tag -> unit }
```

**Counter** (`RCounter` of `lturn`, and the asking counter of `deep/hol/upgrade`). The request number, the
`wait` field and the frame codes `KAdd | KReset` are gone: the pending table is the machine's and the
"frame" is the captured variable `a`.

```
object counter (label : str, keeper : ref Keeper) : View + Sink = {
  state n : int = 0
  state note : str = ""
  state surf : (ref Surface) option = None
  fun show () = case surf of
      Some s => s ! update (prim text (label ^ "  n = " ^ Int.toString n ^ note))
    | None => ()
  on attach s = (surf := Some s; show ())
  on value v = (n := n + v; show ())
  on event ev = case ev of
      Press p =>
        if note = "  asking keeper" then () else
        let a = if p.x < 8 then Add else Reset in
          (note := "  asking keeper"; show ();
           (case ask keeper.may(a) of
              Yes => (n := (case a of Add => n + 1 | Reset => 0); note := "")
            | No  => note := "  refused");
           show ())
    | _ => ()
}
```

`show ()` before the `ask` is released when the first segment ends, so "asking keeper" is drawn while the
strand waits; a `value` from the feed is handled in between.

**Keeper**, version 1, and its upgrade.

```
object keeper () : Keeper = { on may a = Yes }
```

Version 2 is one upgrade record sent to the keeper's meta facet, and one sent to the counter's:

```
-- to the keeper: the open variant gains a constructor, and the handler is replaced (not conservative:
-- requests answered after this record get By 2)
install { decls   = [ <| datatype verdict += By of int |> ],
          members = [ <| on may a = case a of Add => By 2 | Reset => Yes |> ] }

-- to the counter: conservative.  One field, and the one arm the checker reports as owed.
install { extend = [ (step, int, <| 0 |>) ],
          arms   = [ (event.Press.ask#1, <| By m |>,
                      <| (n := (case a of Add => n + m | Reset => m); step := m;
                          note := "  by " ^ Int.toString m) |>) ] }
```

If the keeper is upgraded first and a `By 2` reaches the old counter, the counter's strand is parked with
it; installing the arm delivers it.

**Teller and gate** (`RTeller`, `RGate`). The gate identifies who sent an effect by the tag of the facet it
handed that teller, since there is no ambient sender.

```
object teller (amount : int, gate : ref Gate) : View = {
  state sent : int = 0
  state surf : (ref Surface) option = None
  fun show () = case surf of Some s => s ! update (prim text ("[ pay " ^ Int.toString amount ^ " ]  sent "
                                                              ^ Int.toString sent)) | None => ()
  on attach s = (surf := Some s; show ())
  on event ev = case ev of
      Press _ => (sent := sent + 1; gate ! effect (prim pay_bytes (amount, sent)); show ())
    | _ => ()
}

object gate (world : ref Port) : Gate + GateCtl = {
  state held : (tag * bytes) list = []
  state released : int = 0
  on effect e via who = held := held @ [(who, e)]
  on enact () = (List.app (fn (who, e) => world ! out (who, e)) held;
                 released := released + List.length held; held := []; released)
  on drop () = (held := []; released)
}
```

With `hold_world` in the runtime (section 7) a gate object is no longer needed for a forked branch to be
silent: every vat of a branch holds its own world-bound sends. The gate remains as a resident for policy
(batching, review before release).

**Compositor** (`cturn`, `lhandle`, `cupdate`, `crewire`). The geometry and composition functions are the
proved ones, as prims. The routing board is the facet table: surface `i` is the facet with tag `i`; rewiring
is making a new facet (a new epoch) for the new drawer and revoking the old; an update through a revoked or
replaced facet never reaches the handler, by the runtime.

```
object compositor (screen : ref Port, w : int, h : int) : Wm + Input + Surface = {
  state geoms  : geom list = []
  state pics   : (tag * picture) list = []
  state route  : (tag * ref View) list = []
  state grants : (tag * ref Revoker) list = []
  state frame  : frame = prim blank (w, h)
  state focus  : tag option = None
  state grab   : tag option = None

  fun scene () = prim scene_of (geoms, pics)
  fun reframe () =
    let f = prim compose (w, h, scene ()) in
      (screen ! out (prim render (prim diff_rows (frame, f))); frame := f)
  fun grant (sid, v) =
    let g = restrict self to Surface tag sid in
      (grants := put grants sid g.revoke; route := put route sid v; v ! attach g.it)

  on open (g, v) = let sid = prim fresh_tag geoms in
                     (geoms := g :: geoms; grant (sid, v); reframe (); sid)
  on update pic via sid = (pics := put pics sid pic; reframe ())
  on rewire v via sid = ((get grants sid) ! revoke (); grant (sid, v))
  on revoke_surface sid = ((get grants sid) ! revoke (); route := del route sid)
  on input bytes = List.app handle (prim tty_events bytes)

  fun handle ev = case ev of
      Press p => (case prim pix (frame, p.x, p.y) of
                    None => (focus := None; grab := None)
                  | Some sid => (focus := Some sid; grab := Some sid;
                                 deliver (sid, Press (prim relative (geoms, sid, p)))))
    | Release p => (case grab of Some sid => (grab := None; deliver (sid, Release p)) | None => ())
    | Key k => (case focus of Some sid => deliver (sid, Key k) | None => ())
    | Motion p => (case grab of Some sid => deliver (sid, Motion p) | None => ())
  fun deliver (sid, ev) = case find route sid of Some v => v ! event ev | None => ()
}
```

Window policy (drag, raise, the control keys) is omitted here; in the whole-computer design (`design/G3.md`)
it belongs to a window manager resident that holds the compositor's `Wm` facet. `living_press` becomes: `deliver` is reached with
`sid` exactly when `pix` names it, and `route` holds a view for `sid` exactly when a live facet for it was
granted. The first is a fact about the handler through `pix`'s theorem, the second is T3(c).

The clock, feed, text field and switch are shorter than the counter and follow the same pattern.

## 10. Theorems to aim for

All unbuilt. Each is stated, then what it replaces. `res_tree = itree_semantics res_prog`. The widened base
(PROTOCOL.md section 2) is assumed: `vatSys` indexed by `vid` with `roots = K res_tree`.

**T1. Every program is a vat with the colour rule.**

```
(* UNBUILT DRAFT *)
Theorem res_prog_host_tree:                  (* (a) an instance of host_prog_host_tree *)
  host_tree rturn rinit [] res_tree

Theorem res_painted:                         (* from host_painted with cs = λimg. img.icol *)
  ∀k. 0 < k ⇒ painted k res_tree

Theorem res_refines_source:                  (* (b) the content *)
  image_ok img ∧ EVERY rec_ok J ⇒
  ∃tr. ssteps (abs img) tr (abs (run_state rturn img J)) ∧
       logical (run_outs rturn img J) = FLAT (MAP commits tr) ∧
       MAP SOME (released img J) = FILTER IS_SOME (MAP recv_of tr)

Theorem res_capture:                         (* marker_copy_restore at roots = K res_tree *)
  reach (K res_tree) s ∧ msteps s s2 ∧ <the copy hypotheses of marker_copy> ∧
  is_restore (K res_tree) (ccJ k s2.out H) (ccG k Sp) r ⇒
  reach (K res_tree) r ∧ msteps r s2
```

`res_capture` has no hypothesis about programs. Likewise `fork_refines`, `cluster_refines`,
`resume_by_replay` and `vat_x64_arm8_resume` need only `vat_tree res_tree` and the compile theorems of
`res_prog`. Replaces: `living_prog_host_tree`, `living_painted`, `living_capture`, `living_fork_refines`,
`display_arm8_x64_resume` and their per-program siblings, each of which is proved for one compiled
program. (a) is an instantiation and by itself would fail the "is it definitional" test; the theorem with
content is (b), that the folded `rturn` is the segment-atomic source machine: slicing, chunking, ordering
buffers and pokes are invisible, and what a Res program means is what the compiled bytes do. With
`host_prog_mrun` it gives O2's statement: the compiled program's tree, on any journal, emits the sends of
the source tree.

**T2. Type safety, local and global.**

```
(* UNBUILT DRAFT *)
Theorem rturn_safe:                          (* local: assumes nothing about other vats *)
  image_ok img ∧ rec_ok r ∧ rturn img (rec_str r) = (img2, outs) ⇒ image_ok img2

Theorem sys_no_type_refusal:                 (* global *)
  sys_ok Ψ s ∧ msteps s s2 ⇒
  ∃Ψ2. Ψ ⊑ Ψ2 ∧ sys_ok Ψ2 s2 ∧
       ∀u i. i < LENGTH (s2.out u) ⇒ ¬is_refusal BadArg (EL i (s2.out u)) ∧
                                     ¬is_refusal NotUnderstood (EL i (s2.out u))
```

`image_ok` includes: every strand, pending entry and stored closure is typed in the code it names, and no
strand's control is `Wrong`. `rturn_safe` holds for *every* record `r`, well formed or not, because
`accept` checks. `Ψ` maps each (vat, facet) to an interface and each digest to a declaration. Replaces:
`infers_safe_itree` remains the statement about `res_prog` as a CakeML program; this is the statement about
the Res program inside it, which nothing has today (residents are untyped byte matchers, B2). It is O24:
the vat checks replies against a type, a rejected reply leaves the request pending, and the continuation is
safe for every admitted reply.

**T3. Capability safety.**

```
(* UNBUILT DRAFT *)
Definition holds_def:
  holds img = refs_of_objs img ∪ refs_of_strands img ∪ refs_of_pending img ∪ refs_of_link img
End

Theorem send_needs_hold:                     (* (a) *)
  image_ok img ∧ rturn img (rec_str r) = (img2, outs) ∧ MEM m (logical outs) ⇒
  {target m} ∪ refs_of_msg m ⊆ holds img ∪ arrived img r ∪ minted img img2

Theorem only_connectivity:                   (* (b) *)
  image_ok img ∧ rturn img (rec_str r) = (img2, outs) ∧ x ∈ holds img2 ∧ x ∉ holds img ⇒
  x ∈ arrived img r ∨ x ∈ minted img img2

(* arrived img r: the references in the messages link_in completes with frame r.
   minted img img2: own facets numbered in [img.inext, img2.inext), and the first facets of
   children img.ivat ++ [n] for n in that range. *)

Theorem unreachable_stays:                   (* (c) corollary over the system *)
  sys_ok Ψ s ∧ msteps s s2 ∧ x ∉ closure (access s) (holders A s) ∧ minted_before s x ⇒
  ∀v. v ∈ A ⇒ x ∉ holds (image_of s2 v) ∨ ∃u. u ∉ A ∧ gave s s2 u x

Theorem revoke_final:                        (* (d) *)
  image_ok img ∧ ¬facet_live img f ⇒
  ∀J. EVERY rec_ok J ⇒
    ¬facet_live (run_state rturn img J) f ∧
    ∀g. descends img g f ⇒ delivered_via img J g = []

Theorem code_holds_nothing:                  (* (e) *)
  refs_of_member c = ∅
```

(b) is "only connectivity begets connectivity": a vat comes to hold a reference only by receiving it,
making a facet of its own, or spawning. (d) uses that `inext` only grows, so a facet number is never
reissued, and that the live bit is only ever cleared. With (e), spawned or installed code starts with
exactly the references in its arguments. The same statements are made per object inside a vat. Replaces:
`living_revoked_refused`, `living_revoked_stays`, `living_rewired_refused_run`,
`rewired_route_never_reappears`, `revoked_stays_silent`, which are about surfaces of one compositor (A5).
"Granted again by ctrl-G" becomes a new facet: revocation is final and regranting is issuing.

**T4. The upgrade obligation, for every resident.**

```
(* UNBUILT DRAFT *)
Theorem upgrade_check_exact:                 (* (a) *)
  image_ok img ⇒
  (check_upgrade img o u = Accept ⇔ members_typed img o u ∧ owed img o u = ∅ ∧ no_stale img o u)

Theorem upgrade_conservative:                (* (b) generalises counter_conservative, counter_position_free *)
  image_ok img ∧ check_upgrade img o u = Accept ∧ conservative u ∧
  EVERY (λr. rec_ok r ∧ ¬new_case u r) J ⇒
  run_state rturn (apply u o img) J = apply u o (run_state rturn img J) ∧
  run_outs rturn (apply u o img) J = run_outs rturn img J

Theorem upgrade_obligation:                  (* (c) generalises counter_obligation *)
  image_ok img ∧ check_upgrade img o u = Accept ∧ conservative u ∧
  ALOOKUP img.ipend q = SOME (Waiting st R) ∧ st.sobj = o ⇒
  ∀rep. (resolve (apply u o img) q rep = (apply u o ## I) (resolve img q rep) ⇔
         decodes R rep ∨ arm_parks u st rep)

Theorem upgrade_parked:                      (* (d) generalises vturn_kept, counter_reply_early *)
  image_ok img ∧ conservative u ∧ EVERY (λr. ¬is_upgrade r ∧ ¬inspects o r) J1 ⇒
  run rturn img (J1 ++ up u :: J2) =
  run rturn img (FILTER (λr. ¬new_case u r) J1 ++ up u :: FILTER (new_case u) J1 ++ J2)

Theorem upgrade_preserves_ok:                (* (e) any accepted upgrade, conservative or not *)
  image_ok img ∧ check_upgrade img o u = Accept ⇒ image_ok (apply u o img)
```

(b) is a free theorem of the form of the old code: it is parametric in the fields it does not name (the
hand proof has this shape already, `cst` is polymorphic in `'e`). (c) says the pending continuation does
after the upgrade what it did before on exactly the replies old code could read, and (a) says the checker
asks for code for exactly the others. (e) is the `repl_types` statement of O11: stored values and waiting
continuations stay typed across a redefinition. Replaces: `counter_obligation`, `counter_conservative`,
`counter_position_free`, `counter_reply_early`, `c1_ignores_new` (D2), and the per-binary `vturn`
construction: there is no second binary.

**T5. Spawn preserves the cluster refinement.**

```
(* UNBUILT DRAFT *)
Theorem spawn_fresh:
  reach (K res_tree) s ∧ sys_ok Ψ s ∧ mstep (Emt v) s s2 ∧ is_install (LAST (s2.out v)) c ⇒
  (∃n. c = v ++ [n]) ∧ s.hist c = [] ∧ s.out c = [] ∧
  ∀u i. i < LENGTH (s.out u) ⇒ dest (EL i (s.out u)) ≠ c

Theorem born_is_program:
  mrun res_tree (recs out ids) g t ∧ install_among out ids c args ⇒
  ∃img. host_tree rturn img [] t ∧ abs img = after_held (init_image c args) (overtook out ids)

Theorem cluster_lazy_refines:
  RTC (lstep (K res_tree)) (linit root) c ⇒
  ∃m. reach (K res_tree) m ∧ m.out = c.spool ∧ ∀v. m.hist v = journal_ids c v
```

In the specification machine a vat that has consumed nothing already "exists" at `res_tree`, so spawn adds
no rule and `cluster_refines` is unchanged. What has to be proved is that the name is fresh (`spawn_fresh`,
which needs T3: nobody could address the child before its parent named it), that a vat born by `Install`
with messages overtaking it is the program installed (`born_is_program`), and that a cluster which creates
a node and its journal at the first delivery (`lstep`) has the runs of the cluster whose node map is total
(`cluster_lazy_refines`). Replaces: the fixed population of `living.sh` and the role table (A1, A2, A3).

**T6. Objects of a vat do not interfere** (O25, AMBITION idea 2).

```
(* UNBUILT DRAFT *)
Theorem obj_local:
  image_ok img ∧ image_ok img' ∧ obj_view img o = obj_view img' o ∧
  to_obj o tr = to_obj o tr' ∧ ssteps (abs img) tr s ∧ ssteps (abs img') tr' s' ∧ quiet o s ∧ quiet o s' ⇒
  obj_view s o = obj_view s' o ∧ from_obj o tr = from_obj o tr'
```

An object's states and sends are a function of the messages delivered to it. Installing or running other
objects in the vat changes neither. This is also what makes "the history of this object" (the vat's journal
filtered to it) meaningful to an authoring tool.

**T7. A snapshot is the image.**

```
(* UNBUILT DRAFT *)
Theorem image_codec:   decode_image (encode_image img) = SOME img
Theorem snapshot_run:
  EVERY rec_ok (J1 ++ J2) ⇒
  run rturn rinit (frames (Snapshot (encode_image (run_state rturn rinit J1))) ++ J2) =
  (run_state rturn rinit (J1 ++ J2), run_outs rturn (run_state rturn rinit J1) J2)
```

Routine once values are trees, and that is the point: for Res residents the state is first-order, so
restore, fork and capture need not replay whole journals (E4). O8 as written (a CakeML heap written to
bytes) stays open and stops mattering to residents.

**T8. Compiled segments (tier 1).**

```
(* UNBUILT DRAFT *)
Theorem cml_of_correct:
  member_ok Σ c ∧ terminating c ∧ env_has_runtime env ∧
  evaluate_decs st env (cml_of c) = (st2, Rval env2) ⇒
  ∃f. lookup_seg env2 c = SOME f ∧
      ∀os ctl r. seg_eval codes os ctl r ⇒ app_returns f [obj_v os; ctl_v ctl] (result_v r)

Theorem res_eval_prog_host_tree:
  <the three facts of O31 for res_eval_prog> ⇒
  host_tree rturn rinit [] (itree_semantics_eval ev res_eval_prog)
```

Replaces the open list at the end of `deep/living/eval/README.md` ("a link from source sent at run time to
a HOL function").

**Q. Queries.** `effect q` handler: `seg_eval` gives the same object state and only `query` asks. From it:
a strand of effect `q` may be dropped and re-asked (after a fork or a duplicate), and two such strands
commute. This is the base case O26 and O29 need, stated for programs instead of for vats.

**Names used in `design/G3.md`.** T-WIDE is the widened base (PROTOCOL.md section 2); T-PAINT is
`res_painted`; T-HOLD is the fork rule of `rturn` (`hold_world`, PROTOCOL.md section 7) under
`fork_refines`; T-FUEL is the slice half of `res_refines_source` (T1(b)) together with `rturn` being total;
T-TYPED and T-TYPECHECK are T2; T-CONFINE is T3; T-UPGRADE is T4; T-SPAWN is T5; T-OBJ is T6; T-SNAP is T7.

## 11. What it costs, and the order of work

Facts: CakeML supports `Eval` on x64 only; the pinned bootstrap (`x64BootstrapTheory`) has not finished and
needs about 70G to itself (O31); the build boxes are loaded.

**Runs and is provable before O31 is touched:** all of tier 0. The language, the checker in the vat,
install and upgrade of code at run time, spawn, capabilities, the protocol, snapshots, on x64 and arm8,
with T1 to T7 and Q. No application needs a build box: a new resident is a message.

**Does not run before O31:** tier 1 (native speed for installed code) under a theorem, and T8. It can run
the way `deep/living/eval` runs today, on release bytes that no theorem names, x64 only, and should not
before T1 to T4 exist. Arm8 never gets tier 1 unless upstream gains `Eval` there; because the image is
tier-independent this is a speed difference between machines of one cluster and not a compatibility one.
Candle in a vat (O10) waits on O31 as before.

**What tier 0 costs:**

- Speed. Installed code is interpreted by a CEK machine written in HOL and compiled by CakeML. No
  measurement exists. Work that is heavy per byte or per pixel belongs in prims, which run compiled.
- A journal record per slice of a long computation, and per poke.
- The base must be widened (PROTOCOL.md section 2): records of bounded length `N` instead of 64 bytes,
  vat ids `num list` instead of `word8`, indices and colours unbounded. This touches the statements of
  `vatNode`, `vatHost`, `vatSys`, `vatCut`, `vatMarker`, `vatCluster`, `vatFork` and the trusted C
  transport. The proofs do not depend on the width except through `rec_of` and `dest`, but every theory is
  rebuilt, which is box time.
- The in-logic compilation of `res_prog`, a program several times the size of `living_prog`, for two
  instruction sets.
- Proof effort, largest first: T2 and T4(e) (type soundness of a language with polymorphism, closures,
  suspended strands and upgrade against a live image); T1(b) (the simulation between sliced, chunked
  `rturn` and the segment machine); T3; T4(b)-(d); T5.

**Order.** (1) Widen the base with `lturn` still running on it. (2) Syntax, values, the CEK step and
`rturn` in HOL; translate; T1(a) and `res_painted`; the counter and keeper run as Res text with no checker.
That step alone removes A1, A2, B2 and E1 to E3. (3) The checker and T2. (4) Facets and T3; the compositor
as a Res object over the display prims. (5) Upgrade and T4. (6) Spawn and T5; T6, T7. (7) Tier 1 when O31
allows.

## 12. Unsolved

- **The hardest: a non-conservative upgrade with strands waiting.** For conservative upgrades the
  obligation is a free theorem and the checker computes it. When a field changes type, a waiting strand's
  frames and captured closures are typed in the old state, and no migration function on states reaches
  inside a closure. This design refuses such an upgrade until each affected strand is given a replacement
  continuation or severed. That is safe and it is exactly O11's question left open in general: which
  continuations survive, and what the least code is that carries the rest across. An answer would be a
  typed translation of frames along `mig` with a theorem like T4(c) for it.
- **Tier 1 and slices.** A compiled segment that must be able to stop anywhere and hand back its stack in
  the interpreter's representation is a compiler that reifies its continuation at every call. Version 1
  avoids it by compiling only code the checker sees terminate. The general case, and a proof over a
  semantics with `Eval` that has no small-step form upstream (O8's note), is open.
- **Waiting for one of several replies** (a reply or a clock tick). It needs a construct that resolves on
  the first and says what happens to the reply that loses; the slot being one-shot at its target settles
  the mechanics, the typing rule is not designed.
- **Counted authority.** A duplicated vat holds the references the original held. One-shot facets are safe
  (the target admits the first use), anything counted is O28.
- **Reclaiming.** Vats, objects, facets and old code are never freed in the model. By T3 an object nobody
  holds is inert once its mailbox drains; collecting it, across vats, is not designed.
- **Stage 2 receipts** (section 5) are specified only as far as the index language.

## 13. Reflection: the machine opened from inside (added 2026-12-01; this section is implemented)

Sections 1 to 12 are the design as first written. `res/` now implements it (`res/README.md` says exactly
what runs and where it departs from the text above). This section adds what the owner's correction asks
for: the running system is made of things a resident can hold, open and change, including the system's
own residents and the language machine's definition. Everything named here is a selector of a kernel
interface, implemented in `res/hol/resKernelScript.sml`, reached only through a reference.

### 13.1 Three references, three depths

| Reference | Who has it | What it opens |
|---|---|---|
| `ref I` (an ordinary facet) | whoever was given it | `describe`, `get`, `set` of declared properties, `exists` (PROTOCOL.md section 6) |
| `ref Meta` (one object) | its creator (`new`, `spawn` return it), and whoever holds the vat's `Ctl` | `source`, `state`, `set_state`, `pending`, `strand q` (a suspended continuation as data: each frame as code with `_` where the awaited value goes, and the captured variables), `resume (q, v)` (answer a waiting request by hand; `v` is typed as a reply would be), `holds`, `check`, `install`, `fill`, `sever`, `kill` |
| `ref Ctl` (one vat) | its spawner; the first vat is handed its own at boot | `objects` (every object of the vat **with its meta reference**: the system residents and the holder itself included), `facets` (the reference table: object, kind, tag, epoch, live, parent), `history`, `record i` (the journal as data), `held` (what a branch is holding), `speculate`, `enact`, `drop`, `snapshot`, `fork`, `fork_at n`, `same r`, `faults` |

The listener is an ordinary object of the first vat. With `machine : ref Ctl` it finds its own meta
reference in `objects ()` and installs a new `say` into itself while it is the thing running
(`res/programs/reflect.txt`). An inspector written in Res has no power the listener lacks.

### 13.2 Moments, forks, branches and held outputs are values

- **A history** is in the image: `ihist`, the records the vat has consumed since `ibase` (a snapshot, or
  nothing for a vat that started at `rinit`). `rturn` appends the record before it acts on it.
  `Ctl.history ()` is its length and `Ctl.record i` its i-th record.
- **A moment** is a pair (a `ref Ctl`, a number `n`): that vat after its first `n` records. It is a value
  because both parts are. A **snapshot** (`Ctl.snapshot () : str`) is the other form: the image as bytes
  (T7), which carries its own history.
- **Opening a moment** is `Ctl.fork_at n`. The vat allocates a fresh vat id as it would for a spawn, and
  sends it rebuild frames: the base snapshot if there is one, the first `n` records, and `go`. A vat that
  is not live consumes rebuild frames by running `turn` (the same function, non-recursively) on each
  record and discarding the output, then `go` renames it: it becomes a live vat under the new id, an
  alias for the old id in its own self-references, with a fresh link and a history that starts at that
  point. The reply to `fork_at` is the fork's `ref Ctl`. `fork ()` is `fork_at` at the present.
  The past is therefore not a picture: `objects ()` of the fork gives meta references into the vat as it
  was, which can be read, asked, changed and upgraded.
- **A fork is a branch.** It is born with `ispec` set: it answers whoever addresses it, and holds every
  other send it makes (to the world and to other vats) in order. `Ctl.held ()` is that list as a value;
  `enact ()` releases it, `drop ()` discards it. Editing a fork does not touch the vat it came from, and
  nothing it does reaches anyone until its holder enacts it. Undo is holding the fork of an earlier
  moment and choosing it; the choice is not made by this layer (the holder re-points its references:
  `Ctl.same r` gives the reference in the fork that corresponds to `r` in the original).
- **A revocation** is a value already: the `Revoker` reference `restrict` returns. So are a parked
  strand (`Meta.pending` gives its number, `strand` its contents) and an upgrade (a list of `ast`).

What this is over the existing theorems. A fork of one vat is `resume_by_replay` at a prefix of its
journal, placed at a new address of the specification machine: the statement is `fork_is_the_past`
(`res/hol/resProofScript.sml`). Its silence is `fork_is_silent`, an instance of the fork rule (T-HOLD).
A fork of **several** vats at one moment is a consistent cut (`cut_reachable`, `marker_cut`); the
kernel gives the per-vat operation and the colour, and a cut resident that asks each vat for the prefix
before colour `k` and forks them together, re-pointing their references at each other's forks, is to be
written in Res (it needs `same` and nothing else). Until it exists, a fork's references to other vats
are to the present vats, not to forks of them.

### 13.3 The machine's definition and its theorems are in the image

`res-derive --reflect` writes `res/hol/resReflectScript.sml`: the text of every `Definition` of
`res/hol` and of every `Theorem` statement with the state of its proof. That theory is derived into the
same binary by the same tool in the same run, and `make check` fails if the table and the source differ.
A program reads it: `prim definitions ()`, `prim definition ("rturn")`, `prim theorems ()`,
`prim theorem ("res_safe")`. The status is one of `stated; no proof` and `stated; proof written, never
run` today. At the box build the file is regenerated from the built theories and a theorem is `proved`
exactly when HOL accepted it. The table is tied to the running `rturn` as tightly as the binary is: by
the derivation, and after the box build by the translator's certificate for `res_defs` itself.

### 13.4 Where the tower stops

A resident holding every reference there is can change any resident's code, state, strands and
references, fork and rewrite any past as a branch, and replace the listener and the inspector. It
cannot change the following, and each is fixed for a reason that is a theorem's hypothesis.

1. **`rturn` and everything it calls** (the evaluator, `accept`, `send`, the checker, the codec, the
   prims). They are the compiled program. Every theorem here is about that one program, and a vat
   whose turn function could be assigned would be a vat about which `host_prog_host_tree` says nothing.
   Changing them is an upgrade of the substrate: new HOL, a new derivation or box build, and a restart
   of each vat from its journal or snapshot under the new binary, which is sound exactly when the new
   `rturn` agrees with the old on that journal. (Tier 1, section 8, would move *compiled user code*
   inside the image; it does not move `rturn`.)
2. **The kernel declarations** (`kernel_decls`: `bool`, `list`, `exn`, `Ctl`, `Meta`, ...). The checker
   and the kernel selectors agree on them by construction.
3. **The rules of the message layer**: the colour stamp, holding in a branch, typed delivery, facet
   checks, one segment at a time, the slice. There is no selector that turns one off; `res_painted`,
   T-HOLD, T2 and T3 would each need it as a hypothesis otherwise.
4. **The past.** `ihist` only grows (`history_only_grows`). A different past is a fork, which has its
   own name; it never replaces the original's journal. `resume_by_replay` and the capture theorems are
   about the journal the node wrote.
5. **A reference cannot be made.** Reflection gives references only along references: `objects` needs
   the vat's `Ctl`, `strand` and `holds` show references the object already has. `Ctl.objects` is the
   one place authority widens (from a vat to its objects), and it is stated in `only_connectivity`.
6. **Revocation.** Nothing sets a live bit again (`revoke_final`). A fork taken from before a revocation
   has the facet alive *in the fork*; the fork's sends are held, so the revoked authority is not
   exercised unless the fork's holder enacts it. That is a real consequence of making the past
   openable and is recorded as open: enactment should refuse a held send whose facet is dead in the
   present, and nothing checks that yet.
7. **Below the image**: the journal file, the spool, the devices and the launcher (Rust, `machine/`),
   the CakeML compiler and the hardware. A resident sees them only as records and ports.
