Theory openMethodHistory
Ancestors
  openMethod openImage list alist option pair arithmetic

(* Each physical answer belongs to exactly one current host ask. A local
   method transition leaves that ask suspended. A return yields a logical
   answer even if the caller immediately asks the same name at the same PC. *)
Definition om_mark_def:
  om_mark host methods (site,slot) a =
    case oi_fetch host site of
      SOME (OIAsk name cs d) =>
        (case ALOOKUP methods name of
           NONE => SOME (name,a)
         | SOME body => case oi_fetch body slot of
             NONE => NONE
           | SOME (OMTail _) => SOME (name,a)
           | SOME (OMProbe k targets other) =>
             case oi_next targets other a of
               OMLocal _ => NONE | OMReply tag => SOME (name,tag))
    | _ => NONE
End

Definition om_caller_def:
  om_caller host site [] = SOME site /\
  om_caller host site ((name,tag)::t) =
    OPTION_BIND (oi_advance host site name tag) (λp. om_caller host p t)
End

Definition om_note_def:
  om_note NONE xs = xs /\ om_note (SOME event) xs = event::xs
End

Definition om_trace_def:
  om_trace host methods s [] = SOME (s,[]) /\
  om_trace host methods s ((q,a,b:bool)::t) =
    OPTION_BIND (om_advance host methods s q a)
      (λu. OPTION_MAP (λ(z,xs). (z,om_note (om_mark host methods s a) xs))
                       (om_trace host methods u t))
End

Theorem om_mark_correct:
  om_advance host methods s q a = SOME u ==>
  case om_mark host methods s a of
    NONE => FST u = FST s
  | SOME (k,v) => oi_advance host (FST s) k v = SOME (FST u) /\ SND u = 0
Proof
  PairCases_on `s` >> strip_tac >>
  Cases_on `oi_fetch host s0` >- fs[om_view_def,om_advance_def,om_ask_def] >>
  Cases_on `x` >> fs[om_advance_def,om_ask_def,om_view_def,om_mark_def,oi_advance_def] >>
  Cases_on `ALOOKUP methods n` >> gvs[om_forward_def,om_body_def]
  >- (gvs[om_targets_def,oi_next_def,ALOOKUP_MAP] >> Cases_on `ALOOKUP l a` >> gvs[]) >>
  Cases_on `oi_fetch x s1` >> gvs[] >> Cases_on `x'` >>
  gvs[om_body_def,om_forward_def,om_next_targets]
  >- (Cases_on `oi_next l' o' a` >> gvs[om_dest_def,om_leave_def]) >>
  gvs[om_targets_def,oi_next_def,ALOOKUP_MAP] >> Cases_on `ALOOKUP l a` >> gvs[]
QED

Theorem om_trace_caller:
  !raw s z logical. om_trace host methods s raw = SOME (z,logical) ==>
      om_caller host (FST s) logical = SOME (FST z)
Proof
  Induct >> simp[om_trace_def,om_caller_def] >>
  gen_tac >> PairCases_on `h` >> rw[om_trace_def] >>
  PairCases_on `z'` >> gvs[] >>
  first_x_assum (drule_then (assume_tac o SIMP_RULE (srw_ss()) [])) >>
  drule om_mark_correct >> Cases_on `om_mark host methods s h1` >> gvs[om_note_def]
  >- metis_tac[] >>
  PairCases_on `x` >> simp[om_caller_def] >> metis_tac[]
QED

Theorem om_trace_pc:
  om_wf width host methods entry ==>
  !raw s. om_bound width host s ==>
  oi_pc (om_compile width host methods) (om_frame width s) raw =
    OPTION_MAP (λ(z,xs). om_frame width z) (om_trace host methods s raw)
Proof
  strip_tac >> Induct >> simp[om_trace_def,oi_pc_def] >> gen_tac >> PairCases_on `h` >>
  rw[om_trace_def,oi_pc_def,om_advance_correct] >>
  Cases_on `om_advance host methods s h0 h1` >> gvs[] >>
  `om_bound width host x` by metis_tac[om_advance_bound] >>
  simp[] >> Cases_on `om_trace host methods x raw` >> simp[] >>
  PairCases_on `x'` >> simp[]
QED
