Theory fiberEvidence
Ancestors
  list pred_set arithmetic residentExpr

(* A view selects demands of any type. Its acceptance relation decides which
   historical statements discharge each demand. Retain the statement itself
   when it is important which witness a later operation will cite. *)
Definition has_support_def:
  has_support accepts archive d <=> ?e. e IN archive /\ accepts d e
End

Definition residual_def:
  residual accepts archive view = {d | d IN view /\ ~has_support accepts archive d}
End

Definition witnessed_some_def:
  witnessed_some accepts archive view <=> ?d. d IN view /\ has_support accepts archive d
End

Definition live_witness_def:
  live_witness accepts archive view d e <=>
    d IN view /\ e IN archive /\ accepts d e
End

Theorem same_witness_survives:
  live_witness old_accept archive before_view d e ==>
  (live_witness new_accept (archive UNION learned) after_view d e <=>
   d IN after_view /\ new_accept d e)
Proof
  simp[live_witness_def] >> metis_tac[]
QED

(* New views can exclude every old member. Historical citations still refer
   to the original membership and acceptance relation, at their named cut. *)
Theorem historical_witness_persists:
  live_witness accepts archive pinned d e ==>
  live_witness accepts (archive UNION learned) pinned d e
Proof
  simp[live_witness_def]
QED

Theorem universal_residual_exact:
  (residual accepts archive view = {}) <=>
   !d. d IN view ==> ?e. live_witness accepts archive view d e
Proof
  simp[EXTENSION, residual_def, has_support_def, live_witness_def] >> metis_tac[]
QED

Theorem exists_witness_exact:
  witnessed_some accepts archive view <=> ?d e. live_witness accepts archive view d e
Proof
  simp[witnessed_some_def, has_support_def, live_witness_def] >> metis_tac[]
QED

Theorem existential_growth:
  witnessed_some accepts archive (old UNION added) <=>
  witnessed_some accepts archive old \/ witnessed_some accepts archive added
Proof
  simp[witnessed_some_def] >> metis_tac[]
QED

Theorem residual_growth:
  residual accepts archive (old UNION added) =
  residual accepts archive old UNION residual accepts archive added
Proof
  simp[EXTENSION, residual_def] >> metis_tac[]
QED

Theorem residual_added_evidence:
  residual accepts (archive UNION learned) view =
  residual accepts archive view INTER residual accepts learned view
Proof
  simp[EXTENSION, residual_def, has_support_def] >> metis_tac[]
QED

(* Update just the unresolved survivors, check previously unseen demands
   against the entire retained archive, then remove anything supplied by
   new facts. This allows a removed member to re-enter at a later cut. *)
Definition advance_residual_def:
  advance_residual accepts archive learned old view pending =
    {d | d IN view /\
         (if d IN old then d IN pending else ~has_support accepts archive d) /\
         ~has_support accepts learned d}
End

Theorem repair_equals_recompute:
  advance_residual accepts archive learned old view (residual accepts archive old) =
  residual accepts (archive UNION learned) view
Proof
  rw[EXTENSION, advance_residual_def, residual_def, has_support_def] >>
  Cases_on `x IN old` >> simp[] >> metis_tac[]
QED

Theorem repair_composes:
  advance_residual accepts (archive UNION learned) next mid dst
    (advance_residual accepts archive learned src mid (residual accepts archive src)) =
  advance_residual accepts archive (learned UNION next) src dst (residual accepts archive src)
Proof
  simp[repair_equals_recompute, UNION_ASSOC]
QED

(* This construction needs agreement of support on surviving demands only.
   Changing an acceptor can invalidate an old discharge even for an old ID. *)
Theorem repair_changed_acceptor:
  (!d. d IN old /\ d IN view ==>
    (has_support old_accept archive d <=> has_support new_accept archive d)) ==>
  advance_residual new_accept archive learned old view (residual old_accept archive old) =
  residual new_accept (archive UNION learned) view
Proof
  rw[EXTENSION, advance_residual_def, residual_def] >>
  Cases_on `x IN old` >> gvs[has_support_def] >> metis_tac[]
QED

(* Learning a new acceptable fact masks any disagreement in the old caches.
   Everywhere else a missed change of acceptance is exactly the obstruction
   to carrying the cached residual through a change of observer. *)
Theorem archive_support_union[local]:
  has_support accept (archive UNION learned) d <=>
  has_support accept archive d \/ has_support accept learned d
Proof
  simp[has_support_def] >> metis_tac[]
QED

Theorem cached_repair_exact:
  (advance_residual new_accept archive learned old view
     (residual old_accept archive old) = residual new_accept (archive UNION learned) view) <=>
  (!d. d IN old /\ d IN view /\ ~has_support new_accept learned d ==>
       (has_support old_accept archive d <=> has_support new_accept archive d))
Proof
  simp[EXTENSION, advance_residual_def, residual_def, archive_support_union] >>
  eq_tac
  >- (strip_tac >> gen_tac >> strip_tac >> first_x_assum (qspec_then `d` mp_tac) >> simp[])
  >> strip_tac >> gen_tac >> Cases_on `x IN view` >> simp[] >>
  Cases_on `x IN old` >> simp[] >>
  Cases_on `has_support new_accept learned x` >> simp[]
QED

(* A concrete demand pins custodian, immutable root, method, argument, and
   expected answer. Only the three local delivery fields vary across slots.
   Released facts have already passed origin custody and admission checks. *)
Definition matches_demand_def:
  matches_demand (d:num list) (fact:num list) =
    case fact of a::b::c::rest => LENGTH d = 5 /\ rest = d
               | _ => F
End

Definition demand_supported_def:
  demand_supported [] d = F /\
  demand_supported (e::es) d = (matches_demand d e \/ demand_supported es d)
End

Definition missing_demands_def:
  missing_demands ds facts = FILTER (\d. ~demand_supported facts d) ds
End

Definition supported_demands_def:
  supported_demands ds facts = FILTER (demand_supported facts) ds
End

Definition demand_mask_def:
  demand_mask ds facts = MAP (\d. if demand_supported facts d then 1n else 0) ds
End

Theorem matches_demand_iff:
  matches_demand d fact <=> LENGTH d = 5 /\ ?a b c. fact = a::b::c::d
Proof
  Cases_on `fact` >> simp[matches_demand_def] >>
  Cases_on `t` >> simp[matches_demand_def] >>
  Cases_on `t'` >> simp[matches_demand_def]
QED

Theorem admitted_fact_matches_demand:
  admit_row [caller;branch;slot;world;root;method;arg] fact ==>
  (matches_demand [w;r;m;a;v] fact <=>
     w = world /\ r = root /\ m = method /\ a = arg /\
     fact = [caller;branch;slot;world;root;method;arg;v])
Proof
  rw[admission_exact] >> simp[matches_demand_def] >> metis_tac[]
QED

Theorem same_answer_wrong_root:
  r <> r' ==>
  ~matches_demand [w;r;m;a;v] [caller;branch;slot;w;r';m;a;v]
Proof
  simp[matches_demand_def]
QED

Theorem support_lookup:
  !facts d. demand_supported facts d <=> has_support matches_demand (set facts) d
Proof
  Induct >> simp[demand_supported_def, has_support_def] >> metis_tac[]
QED

Theorem missing_demands_residual:
  set (missing_demands ds facts) = residual matches_demand (set facts) (set ds)
Proof
  simp[EXTENSION, missing_demands_def, MEM_FILTER, residual_def, support_lookup] >>
  metis_tac[]
QED

Theorem supported_demands_existential:
  supported_demands ds facts <> [] <=> witnessed_some matches_demand (set facts) (set ds)
Proof
  simp[supported_demands_def, witnessed_some_def, FILTER_NEQ_NIL, support_lookup] >>
  metis_tac[]
QED

Theorem mask_over_append:
  demand_mask (before_ds ++ extra) facts = demand_mask before_ds facts ++ demand_mask extra facts
Proof
  simp[demand_mask_def]
QED

Theorem mask_at_demand:
  i < LENGTH ds ==>
  (EL i (demand_mask ds facts) =
    (if has_support matches_demand (set facts) (EL i ds) then 1n else 0))
Proof
  simp[demand_mask_def, EL_MAP, support_lookup]
QED

Theorem mask_bit[local]:
  (((if b then 1n else 0) = 1) <=> b) /\ ((1 = (if b then 1n else 0)) <=> b)
Proof
  Cases_on `b` >> simp[]
QED

Theorem mask_decides_all:
  EVERY (\v. v = 1) (demand_mask ds facts) <=>
  residual matches_demand (set facts) (set ds) = {}
Proof
  simp_tac bool_ss [demand_mask_def, EVERY_MAP, combinTheory.o_DEF, mask_bit] >>
  simp[EVERY_MEM, EXTENSION, residual_def, support_lookup] >>
  metis_tac[]
QED

Theorem mask_decides_some:
  MEM 1 (demand_mask ds facts) <=> witnessed_some matches_demand (set facts) (set ds)
Proof
  simp[demand_mask_def, MEM_MAP, mask_bit, witnessed_some_def, support_lookup] >> metis_tac[]
QED

(* Old keeps can have a different point type and presentation from the new
   readings. Only the receiving observation and the witness type are shared.
   A section assigns one witness to each indistinguishability class. *)
Definition witness_at_def:
  witness_at pinned old_obs saved live new_obs accepts obs w <=>
    (!x. pinned x /\ old_obs x = obs ==> saved x = w) /\
    (!y. live y /\ new_obs y = obs ==> accepts y w)
End

Theorem local_witness_repair:
  (?w. witness_at pinned old_obs saved live new_obs accepts obs w) <=>
  (!a b. pinned a /\ pinned b /\ old_obs a = obs /\ old_obs b = obs ==>
     saved a = saved b) /\
  (!a y. pinned a /\ live y /\ old_obs a = obs /\ new_obs y = obs ==>
     accepts y (saved a)) /\
  ((~?a. pinned a /\ old_obs a = obs) ==>
     ?w. !y. live y /\ new_obs y = obs ==> accepts y w)
Proof
  rewrite_tac[witness_at_def] >> eq_tac
  >- (strip_tac >> rpt conj_tac
      >- metis_tac[] >- metis_tac[] >>
      strip_tac >> qexists_tac `w` >> metis_tac[])
  >> strip_tac >> Cases_on `?a. pinned a /\ old_obs a = obs`
  >- (fs[] >> qexists_tac `saved a` >> conj_tac >> metis_tac[])
  >> first_x_assum (fn th => assume_tac th) >>
     `?w. !y. live y /\ new_obs y = obs ==> accepts y w` by metis_tac[] >>
     qexists_tac `w` >> conj_tac >> metis_tac[]
QED

Theorem observer_section_repair:
  (?section. (!a. pinned a ==> section (old_obs a) = saved a) /\
             (!y. live y ==> accepts y (section (new_obs y)))) <=>
  (!obs. ?w. witness_at pinned old_obs saved live new_obs accepts obs w)
Proof
  PURE_REWRITE_TAC [SKOLEM_THM] >> eq_tac >> strip_tac
  >- (qexists_tac `section` >> rw[witness_at_def] >> metis_tac[])
  >> qexists_tac `f` >> fs[witness_at_def] >> metis_tac[]
QED

(* A pointwise certificate is insufficient for an undifferentiated class. *)
Theorem pointwise_without_uniform_example:
  (!y:bool. ?w:bool. y = w) /\ ~(?section:unit -> bool. !y. y = section ())
Proof
  simp[FORALL_BOOL] >> gen_tac >> qexists_tac `~section ()` >> Cases_on `section ()` >> simp[]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then ()
  else raise Fail ("unexpected hypotheses on " ^ name)) (DB.thms "fiberEvidence");
