Theory replyAdaptive
Ancestors replyProtocolDecision replyProtocolDepth replyProtocolObservation
          replyProtocol residentCalculus residentChecker requestTransport holeDonation combin list pred_set option pair

(* A donation retries the same pinned prefix at a growing cut. A field can
   be sent only to an open input, with evidence for a ground address. *)
Datatype:
  rpa_move = RPADonate ((num # num # num) list) | RPASend num
End

Definition rpa_admits_def[simp]:
  rpa_admits fs NONE x = T /\
  rpa_admits fs (SOME (r,k)) x = MEM (r,k,x) fs
End

Theorem rpa_field_typed:
  rpa_admits fs (rpo_address env A) x <=> rc_sem_type (rc_admits fs) (rq_env env) A x
Proof Cases_on `A` >> simp[rc_admits_def]
QED

Definition rpa_next_def:
  rpa_next (xs:num list,fs) head (RPADonate gift) = SOME (xs,gift ++ fs) /\
  rpa_next (xs,fs) head (RPASend x) =
    (case head of RPOOpen (RPOField addr) =>
       if rpa_admits fs addr x then SOME (xs ++ [x],fs) else NONE
     | _ => NONE)
End

Definition rpa_trace_def:
  rpa_trace viewL st [] = [viewL st] /\
  rpa_trace viewL st (move::ms) = viewL st ::
    (case rpa_next st (viewL st) move of NONE => [] | SOME u => rpa_trace viewL u ms)
End

Definition rpa_same_def:
  rpa_same viewL viewR st <=> !ms. rpa_trace viewL st ms = rpa_trace viewR st ms
End

(* Each stage sees the complete most-recent-first history, including the
   current screen. A refused move ends the experiment. *)
Definition rpa_play_def:
  rpa_play viewL st hist [] = [viewL st] /\
  rpa_play viewL st hist (choose::plan) =
    let seen = viewL st :: hist in
      viewL st :: (case rpa_next st (viewL st) (choose seen) of
                   NONE => [] | SOME u => rpa_play viewL u seen plan)
End

Theorem rpa_unfold:
  rpa_same viewL viewR st <=>
  viewL st = viewR st /\ !move u. rpa_next st (viewL st) move = SOME u ==> rpa_same viewL viewR u
Proof
  eq_tac >> strip_tac
  >- (`viewL st = viewR st` by
        (fs[rpa_same_def] >> first_x_assum (qspec_then `[]` mp_tac) >> simp[rpa_trace_def]) >>
      simp[] >> rpt strip_tac >> rw[rpa_same_def] >>
      fs[rpa_same_def] >> first_x_assum (qspec_then `move::ms` mp_tac) >>
      fs[rpa_trace_def]) >>
  simp[rpa_same_def] >> Cases >> simp[rpa_trace_def] >>
  Cases_on `rpa_next st (viewR st) h` >> fs[rpa_same_def] >> metis_tac[]
QED

Theorem rpa_coinduction:
  (!st. R st ==> viewL st = viewR st /\
     !move u. rpa_next st (viewL st) move = SOME u ==> R u) ==>
  !st. R st ==> rpa_same viewL viewR st
Proof
  strip_tac >>
  `!ms st. R st ==> rpa_trace viewL st ms = rpa_trace viewR st ms` by
    (Induct >> rpt strip_tac >> res_tac >> simp[rpa_trace_def] >>
     Cases_on `rpa_next st (viewR st) h` >> simp[] >> metis_tac[]) >>
  metis_tac[rpa_same_def]
QED

Theorem rpa_strategies:
  !plan st hist. rpa_same viewL viewR st ==>
    rpa_play viewL st hist plan = rpa_play viewR st hist plan
Proof
  Induct >> rpt gen_tac >> disch_tac >> drule (iffLR rpa_unfold) >> strip_tac >>
  simp[rpa_play_def,LET_THM] >>
  Cases_on `rpa_next st (viewR st) (h (viewR st::hist))` >> simp[] >> metis_tac[]
QED

Triviality rpa_script:
  !ms st hist. rpa_play viewL st hist (MAP K ms) = rpa_trace viewL st ms
Proof
  Induct >> simp[rpa_trace_def,rpa_play_def,LET_THM] >>
  rpt gen_tac >> Cases_on `rpa_next st (viewL st) h` >> simp[]
QED

Theorem rpa_adaptive_exact:
  rpa_same viewL viewR st <=> !plan. rpa_play viewL st [] plan = rpa_play viewR st [] plan
Proof eq_tac >- metis_tac[rpa_strategies] >> metis_tac[rpa_script,rpa_same_def]
QED

Definition rpa_pin_def:
  rpa_pin G env p past (xs,fs) = rpo_at fs (rpo_describe G env p (past ++ xs))
End

(* The state invariant is exactly the set of larger cuts at the same pin. *)
Theorem rpa_growing_congruence:
  (!xs gift. viewL (xs,gift ++ base) = viewR (xs,gift ++ base)) ==>
  !xs gift. rpa_same viewL viewR (xs,gift ++ base)
Proof
  strip_tac >>
  `!st. (?xs gift. st = (xs,gift ++ base)) ==> rpa_same viewL viewR st`
    suffices_by metis_tac[] >>
  match_mp_tac (BETA_RULE (Q.INST [`R` |-> `λst. ?xs gift. st = (xs,gift ++ base)`] rpa_coinduction)) >> rpt strip_tac >> gvs[] >>
  Cases_on `move` >> gvs[rpa_next_def,AllCaseEqs()] >>
  metis_tac[APPEND_ASSOC]
QED

Theorem rpa_residue_certificate:
  (!xs. hd_residue base (rpo_describe G env p (past ++ xs)) =
        hd_residue base (rpo_describe H ws q (other ++ xs))) ==>
  rpa_same (rpa_pin G env p past) (rpa_pin H ws q other) ([],base)
Proof
  strip_tac >>
  `!xs gift. rpa_pin G env p past (xs,gift ++ base) = rpa_pin H ws q other (xs,gift ++ base)`
    by simp[rpa_pin_def,hd_donation] >>
  metis_tac[rpa_growing_congruence,APPEND]
QED

Theorem rpa_schema_comparer_sound:
  rpd_same G env p H ws q ==> rpa_same (rpa_pin G env p past) (rpa_pin H ws q past) ([],base)
Proof
  simp[rpd_same_def] >> strip_tac >> irule rpa_residue_certificate >>
  metis_tac[rpo_fully_abstract_at_prefix]
QED

Theorem rpa_head:
  rpa_same v w st ==> v st = w st
Proof metis_tac[rpa_unfold]
QED

Theorem rpa_child:
  rpa_same v w st /\ rpa_next st (v st) m = SOME u ==> rpa_same v w u
Proof metis_tac[rpa_unfold]
QED

Theorem rpa_donation:
  rpa_same v w (xs,fs) ==> rpa_same v w (xs,gift ++ fs)
Proof metis_tac[rpa_child,rpa_next_def]
QED

(* All consecutive donations can be combined. Quantifying over one gift
   at a field covers even policies choosing each gift after seeing a gap. *)
Definition rpa_round_def:
  rpa_round v w xs fs <=>
    !gift. v (xs,gift ++ fs) = w (xs,gift ++ fs) /\
      !x u. rpa_next (xs,gift ++ fs) (v (xs,gift ++ fs)) (RPASend x) = SOME u ==>
        rpa_same v w u
End

Triviality rpa_round_donate:
  rpa_round v w xs fs ==> rpa_round v w xs (gift ++ fs)
Proof simp[rpa_round_def] >> metis_tac[APPEND_ASSOC]
QED

Triviality rpa_round_here:
  rpa_round v w xs fs ==> v (xs,fs) = w (xs,fs) /\
    !x u. rpa_next (xs,fs) (v (xs,fs)) (RPASend x) = SOME u ==> rpa_same v w u
Proof simp[rpa_round_def] >> metis_tac[APPEND]
QED

Theorem rpa_compressed_round:
  rpa_same v w (xs,fs) <=> rpa_round v w xs fs
Proof
  eq_tac >- metis_tac[rpa_round_def,rpa_head,rpa_child,rpa_donation] >>
  strip_tac >> simp[rpa_same_def] >>
  `!ms xs fs. rpa_round v w xs fs ==> rpa_trace v (xs,fs) ms = rpa_trace w (xs,fs) ms`
    suffices_by metis_tac[] >>
  Induct >> rpt gen_tac >> disch_tac >> drule rpa_round_here >> strip_tac >>
  simp[rpa_trace_def] >> Cases_on `h`
  >- (simp[rpa_next_def] >> metis_tac[rpa_round_donate]) >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> metis_tac[rpa_same_def]
QED

Theorem rpa_head_residue_necessary:
  rpa_same (rpa_pin G env p past) (rpa_pin H ws q other) (xs,fs) ==>
    hd_residue fs (rpo_describe G env p (past ++ xs)) =
    hd_residue fs (rpo_describe H ws q (other ++ xs))
Proof
  rewrite_tac[rpa_compressed_round,rpa_round_def,GSYM hd_future_exact] >>
  simp[rpa_pin_def]
QED

(* Characteristic test at a pinned prefix. Residual debt is the only test
   needed for all donations which do not advance a field. Then take every
   paid field child at the cut in which it can actually be sent. *)
Theorem rpa_pinned_bisimulation:
  let v = rpa_pin G env p past; w = rpa_pin H ws q other in
    rpa_same v w (xs,fs) <=>
      hd_residue fs (rpo_describe G env p (past ++ xs)) =
      hd_residue fs (rpo_describe H ws q (other ++ xs)) /\
      !gift x addr. v (xs,gift ++ fs) = RPOOpen (RPOField addr) /\
          rpa_admits (gift ++ fs) addr x ==>
          rpa_same v w (xs ++ [x],gift ++ fs)
Proof
  simp[LET_THM,Once rpa_compressed_round,rpa_round_def,GSYM hd_future_exact,
       rpa_pin_def,rpa_next_def,AllCaseEqs()] >>
  metis_tac[]
QED

(* Any admitted field trace ending on a public field or result has a
   bounded field suffix. This bounds sends, even with arbitrarily many
   donations between them. The alphabet of naturals remains infinite. *)
Theorem rpa_open_prefix_bound:
  rpa_pin G env p past (xs,fs) = RPOOpen event ==>
  LENGTH past + LENGTH xs <= rpd_depth p
Proof
  Cases_on `LENGTH past + LENGTH xs <= rpd_depth p` >> simp[] >>
  `rpd_depth p < LENGTH (past ++ xs)` by simp[] >>
  simp[rpa_pin_def,rpd_overrun,rpo_at_def]
QED

Definition rpa_sends_def[simp]:
  rpa_sends [] = 0 /\
  rpa_sends (RPADonate gift::ms) = rpa_sends ms /\
  rpa_sends (RPASend x::ms) = SUC (rpa_sends ms)
End

Triviality rpa_short_experiments:
  (!xs fs. offset + LENGTH xs < n ==> v (xs,fs) = w (xs,fs)) ==>
  !ms xs fs. offset + LENGTH xs + rpa_sends ms < n ==>
             rpa_trace v (xs,fs) ms = rpa_trace w (xs,fs) ms
Proof
  strip_tac >> Induct >> simp[rpa_trace_def] >>
  Cases_on `h` >> rpt strip_tac >> fs[] >>
  `v (xs,fs) = w (xs,fs)` by (first_x_assum match_mp_tac >> decide_tac) >>
  simp[rpa_next_def] >> BasicProvers.every_case_tac >> gvs[] >>
  first_x_assum match_mp_tac >> simp[] >> decide_tac
QED

(* A shortest-word certificate from COMPARE supplies the `rpd_before`
   premise. Every shorter script agrees, including scripts with arbitrarily
   many donations between its sends. Its cut witness can require evidence
   withheld earlier, so a negative unfunded certificate is not by itself
   a reachable distinguishing experiment at this pin. *)
Theorem rpa_schema_shorter:
  rpd_before G env p H ws q n /\ LENGTH past + rpa_sends ms < n ==>
  rpa_trace (rpa_pin G env p past) ([],fs) ms = rpa_trace (rpa_pin H ws q past) ([],fs) ms
Proof
  strip_tac >>
  `!xs fs. LENGTH past + LENGTH xs < n ==>
     rpa_pin G env p past (xs,fs) = rpa_pin H ws q past (xs,fs)` by
    (fs[rpd_before_def,rpd_observe_def,rpa_pin_def,rpo_adequate] >>
     metis_tac[LENGTH_APPEND]) >>
  drule rpa_short_experiments >> disch_then (qspecl_then [`ms`,`[]`,`fs`] mp_tac) >> simp[]
QED

(* Record the actual choices of an adaptive experiment. Replaying this
   finite script on the second pin suffices to explain any disagreement,
   even if that observer would make different choices after diverging. *)
Definition rpa_choices_def:
  rpa_choices v st hist [] = [] /\
  rpa_choices v st hist (choose::plan) =
    let seen = v st :: hist; m = choose seen in
      m :: (case rpa_next st (v st) m of NONE => [] | SOME u => rpa_choices v u seen plan)
End

Theorem rpa_realized_path:
  !plan st hist. let ms = rpa_choices v st hist plan in
    rpa_trace v st ms = rpa_trace w st ms ==>
    rpa_play v st hist plan = rpa_play w st hist plan
Proof
  Induct >> simp[rpa_choices_def,rpa_trace_def,rpa_play_def,LET_THM] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  Cases_on `rpa_next st (w st) (h (w st::hist))` >> gvs[] >> metis_tac[]
QED

Theorem rpa_adaptive_shorter:
  let v = rpa_pin G env p past; w = rpa_pin H ws q past in
    rpd_before G env p H ws q n /\
    LENGTH past + rpa_sends (rpa_choices v ([],fs) hist plan) < n ==>
    rpa_play v ([],fs) hist plan = rpa_play w ([],fs) hist plan
Proof
  simp[LET_THM] >> metis_tac[SIMP_RULE (srw_ss()) [LET_THM] rpa_realized_path,rpa_schema_shorter]
QED
