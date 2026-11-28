Theory openAuthorityProjection
Ancestors
  openAuthority pred_set

(* A parcel may publish a lossy projection of its witness to the other vat.
   A complete local run has at most one offered statement for a fixed tape.
   The obligation on this wire format is only over co-reachable offers. *)
Definition oa_disclose_def:
  oa_disclose f localCheck p tag <=> ?w. localCheck p w /\ f w = tag
End

Theorem oa_shared_disclosure:
  oa_joint (oa_disclose f lhs) (oa_disclose f rhs) p q <=>
  ?a b. lhs p a /\ rhs q b /\ f a = f b
Proof simp[oa_joint_def,oa_disclose_def] >> metis_tac[]
QED

Theorem oa_disclosure_composes:
  oa_disclose f (oa_disclose g admit) p tag <=> oa_disclose (f o g) admit p tag
Proof simp[oa_disclose_def] >> metis_tac[]
QED

Theorem oa_disclosure_exact:
  (!p a b. lhs p a /\ lhs p b ==> a = b) /\
  (!q a b. rhs q a /\ rhs q b ==> a = b) ==>
  ((!p q. possible p q ==>
    (oa_joint (oa_disclose f lhs) (oa_disclose f rhs) p q <=> oa_joint lhs rhs p q)) <=>
   (!p q a b. possible p q /\ lhs p a /\ rhs q b /\ f a = f b ==> a = b))
Proof
  simp[oa_shared_disclosure,oa_joint_def] >> metis_tac[]
QED

(* Even arbitrary nondeterministic proof-carrying local membranes cannot
   compress equality of live shared turns below this bound. Certificates
   can have many encodings; choose one jointly accepted name for each turn. *)
Definition oa_name_def:
  oa_name names lhs rhs turn = @tag. tag IN names /\ lhs turn tag /\ rhs turn tag
End

Theorem oa_separate_names:
  (!x y. x IN live /\ y IN live ==>
    ((?tag. tag IN names /\ lhs x tag /\ rhs y tag) <=> x = y)) ==>
  INJ (oa_name names lhs rhs) live names
Proof
  strip_tac >>
  `!t. t IN live ==> oa_name names lhs rhs t IN names /\
        lhs t (oa_name names lhs rhs t) /\ rhs t (oa_name names lhs rhs t)`
    by (rpt strip_tac >>
        `?tag. tag IN names /\ lhs t tag /\ rhs t tag` by metis_tac[] >>
        fs[oa_name_def] >> metis_tac[SELECT_AX]) >>
  simp[INJ_DEF] >> metis_tac[]
QED

Theorem oa_name_lower_bound:
  FINITE names /\
  (!x y. x IN live /\ y IN live ==>
    ((?tag. tag IN names /\ lhs x tag /\ rhs y tag) <=> x = y)) ==>
  CARD live <= CARD names
Proof
  metis_tac[oa_separate_names,INJ_CARD]
QED

(* The lower bound is attained, by using each actual turn as its own witness. *)
Theorem oa_name_bound_attained:
  !x y. x IN live /\ y IN live ==>
    ((?tag. tag IN live /\ x = tag /\ y = tag) <=> x = y)
Proof metis_tac[]
QED

(* A proof label may be proposed by a donor rather than predetermined by
   the history. Every usable label covers a local rectangle. Conversely,
   from any such cover we synthesize local validators by projecting its
   reachable histories. No validator is required to accept unreachable
   combinations of observations. *)
Definition oa_at_def:
  oa_at possible region view x <=> ?h. possible h /\ region h /\ view h = x
End

Definition oa_rect_def:
  oa_rect possible region left right <=>
  !h a b. possible h /\ possible a /\ possible b /\ region a /\ region b /\
          left a = left h /\ right b = right h ==> region h
End

Theorem oa_rect_projection:
  oa_rect possible region left right ==> !h. possible h ==>
  (region h <=> oa_at possible region left (left h) /\ oa_at possible region right (right h))
Proof simp[oa_rect_def,oa_at_def] >> metis_tac[]
QED

Theorem oa_certificate_cover:
  (?L R. !h. possible h ==>
     (accepts h <=> ?t. t IN names /\ L t (left h) /\ R t (right h))) <=>
  (?region. (!h. possible h ==> (accepts h <=> ?t. t IN names /\ region t h)) /\
            (!t. t IN names ==> oa_rect possible (region t) left right))
Proof
  eq_tac >> strip_tac
  >- (qexists_tac `λt h. L t (left h) /\ R t (right h)` >>
      simp[oa_rect_def] >> metis_tac[]) >>
  qexistsl_tac [`λt. oa_at possible (region t) left`,
                `λt. oa_at possible (region t) right`] >>
  simp[] >> metis_tac[oa_rect_projection]
QED

(* A relay can collect candidates from any number of vats. Composition
   before hiding keeps the same statement available to later participants. *)
Definition oa_candidates_def:
  oa_candidates guards = {w | EVERY (λguard. guard w) guards}
End

Theorem oa_batch:
  oa_candidates (as ++ bs) = oa_candidates as INTER oa_candidates bs
Proof simp[oa_candidates_def,EXTENSION]
QED

Theorem oa_append_succeeds:
  oa_candidates (as ++ bs) <> {} <=>
  ?w. w IN oa_candidates as /\ w IN oa_candidates bs
Proof simp[oa_batch,EXTENSION] >> metis_tac[]
QED

Triviality oa_two:
  (?w:num. (w = 0 \/ w = 1) /\ (w = 1 \/ w = 2)) /\
  (?w:num. (w = 1 \/ w = 2) /\ (w = 2 \/ w = 0)) /\
  (?w:num. (w = 2 \/ w = 0) /\ (w = 0 \/ w = 1))
Proof metis_tac[]
QED

Theorem oa_pairwise_cannot_aggregate:
  let a = λw:num. w = 0 \/ w = 1; b = λw:num. w = 1 \/ w = 2;
      c = λw:num. w = 2 \/ w = 0 in
    oa_candidates [a;b] <> {} /\ oa_candidates [b;c] <> {} /\
    oa_candidates [c;a] <> {} /\ oa_candidates [a;b;c] = {}
Proof
  simp[oa_candidates_def,EXTENSION] >> metis_tac[oa_two,DECIDE ``0n <> 1 /\ 1n <> 2 /\ 0n <> 2``]
QED
