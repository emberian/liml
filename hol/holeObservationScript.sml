Theory holeObservation
Ancestors
  holeResidual holeProtocol replyProtocolObservation replyProtocolCut
  residentCalculus requestTransport list option pair pred_set

(* A completion supplies an arbitrary word of n natural parameters. The
   caller's compatibility predicate can correlate the holes with each other
   and with the currently known evidence. An empty domain has no authority. *)
Definition hpo_possible_def:
  hpo_possible n admit w <=> LENGTH (w:num list) = n /\ admit w
End

Definition hpo_forces_def:
  hpo_forces possible observe result <=>
    (?w. possible w) /\ !w. possible w ==> observe w = result
End

Definition hpo_split_def:
  hpo_split possible observe w z <=> possible w /\ possible z /\ observe w <> observe z
End

Theorem hpo_trichotomy:
  !possible observe. (!w. ~possible w) \/ (?!v. hpo_forces possible observe v) \/
  ?w z. hpo_split possible observe w z
Proof
  rpt gen_tac >> simp[hpo_forces_def,hpo_split_def,EXISTS_UNIQUE_THM] >> metis_tac[]
QED

Theorem hpo_restrict:
  hpo_forces before see value /\ (?w. after w) /\ (!w. after w ==> before w) ==>
  hpo_forces after see value
Proof simp[hpo_forces_def] >> metis_tac[]
QED

Theorem hpo_map:
  hpo_forces possible detailed result ==> hpo_forces possible (coarse o detailed) (coarse result)
Proof simp[hpo_forces_def] >> metis_tac[]
QED

(* Explore the resident's source branches, not the numerical values in its
   holes. A signed equation is true exactly on the compatible completions
   taking that branch. Each leaf still holds its entire admission manifest. *)
Definition hpo_guards_def:
  hpo_guards e tests <=> EVERY (λ(sign,a,b). (rc_eval e a = rc_eval e b) <=> sign) tests
End

Definition hpo_mark_def:
  hpo_mark test paths = MAP (λ(g,h,ds). (test::g,h,ds)) paths
End

Definition hpo_leaves_def:
  hpo_leaves (HPLeaf h ds) = [([],h,ds)] /\
  hpo_leaves (HPTest a b y n) =
    hpo_mark (T,a,b) (hpo_leaves y) ++ hpo_mark (F,a,b) (hpo_leaves n)
End

Theorem hpo_mark_at:
  MEM (g,h,ds) (hpo_mark t paths) <=> ?rest. g = t::rest /\ MEM (rest,h,ds) paths
Proof simp[hpo_mark_def,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem hpo_leaf_exact:
  !t e out. hp_run e t = out <=>
    ?g h ds. MEM (g,h,ds) (hpo_leaves t) /\ hpo_guards e g /\ hp_expose e h ds = out
Proof
  Induct >> simp[hpo_leaves_def,hp_run_def,hpo_guards_def,hpo_mark_at] >> rpt gen_tac >>
  Cases_on `rc_eval e r0 = rc_eval e r` >> asm_rewrite_tac[] >> eq_tac >>
  rpt strip_tac >> gvs[hpo_guards_def]
  >- (map_every qexists_tac [`(T,r0,r)::g`,`h`,`ds`] >> simp[])
  >- metis_tac[]
  >- (map_every qexists_tac [`(F,r0,r)::g`,`h`,`ds`] >> simp[]) >>
  metis_tac[]
QED

(* Any chosen channel may hide part of the numerical observation or ask for
   an independently verified statement. The two probes in a refutation may
   reach different leaves, or different valuations on a single leaf. *)
Definition hpo_observe_def:
  hpo_observe channel t w = channel w (hp_pack (hp_run (rq_env w) t))
End

Theorem hpo_leaf_agreement:
  hpo_forces possible (hpo_observe channel t) result <=>
  (?w. possible w) /\ EVERY (λ(g,h,ds). !w. possible w /\ hpo_guards (rq_env w) g ==>
     channel w (hp_pack (hp_expose (rq_env w) h ds)) = result) (hpo_leaves t)
Proof
  simp[hpo_forces_def,hpo_observe_def,EVERY_MEM,FORALL_PROD] >>
  metis_tac[hpo_leaf_exact]
QED

Theorem hpo_ambiguity:
  hpo_split possible (hpo_observe channel t) w z <=> possible w /\ possible z /\
  ?a h ds b j es. MEM (a,h,ds) (hpo_leaves t) /\ hpo_guards (rq_env w) a /\
                  MEM (b,j,es) (hpo_leaves t) /\ hpo_guards (rq_env z) b /\
    channel w (hp_pack (hp_expose (rq_env w) h ds)) <>
    channel z (hp_pack (hp_expose (rq_env z) j es))
Proof
  simp[hpo_split_def,hpo_observe_def] >>
  metis_tac[hpo_leaf_exact]
QED

(* The next request's address, the result's address and payload, and which
   exact statements the recipient still needs are ordinary channels. A raw
   descriptor is a preview; using the admitted channel runs the current-cut
   evidence check. *)
Definition hpo_preview_def:
  hpo_preview w d = OPTION_MAP FST (d: (rpo_event # (num # num # num) list) option)
End

Definition hpo_admitted_def:
  hpo_admitted fs w d = rpo_at fs d
End

Theorem hpo_native_observe:
  hpo_observe (hpo_admitted fs) (hp_compile G env p slots) w =
    rpo_screen (REVERSE (MAP (rc_eval (rq_env w)) slots) ++ MAP (rc_eval (rq_env w)) env)
      (rp_inspect G (MAP (rc_eval (rq_env w)) env) p (MAP (rc_eval (rq_env w)) slots) fs)
Proof simp[hpo_observe_def,hpo_admitted_def,hp_filling_at_cut]
QED

Theorem hpo_preview_withheld:
  hp_pack (hp_run (rq_env w) t) = SOME (event,needs) ==>
  hpo_observe hpo_preview t w = SOME event /\
  hpo_observe (hpo_admitted fs) t w =
    if NULL (FILTER (λf. ~MEM f fs) needs) then RPOOpen event else RPONeeds (FILTER (λf. ~MEM f fs) needs)
Proof simp[hpo_preview_def,hpo_observe_def,hpo_admitted_def,rpo_at_def,LET_THM]
QED
