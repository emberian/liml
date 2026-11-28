Theory openMethodRelay
Ancestors
  openMethod openImage list option alist pair arithmetic

(* The inner frame belongs to the implementation of one of the outer
   handler's own requests. A returned tag is consumed by that frame's
   continuations. The archived event remains exactly the raw physical
   answer, including its bit; no logical reply is inserted into the tape. *)
Theorem om_nested_fetch:
  om_bound w host s /\ om_view host first s = OMRead name branches fallback /\
  om_bound v (om_compile w host first) (om_frame w s,slot) /\
  ALOOKUP second name = SOME body /\ oi_fetch body slot = SOME node ==>
  oi_fetch (om_compile v (om_compile w host first) second)
           (om_frame v (om_frame w s,slot)) =
  SOME (om_emit v (om_body (om_frame w s)
    (om_targets (om_frame w) branches) (om_frame w fallback) node))
Proof
  strip_tac >> simp[om_compile_fetch,om_view_def,om_emit_def]
QED

Theorem om_nested_control:
  om_bound w host s /\ om_view host first s = OMRead name branches fallback /\
  om_bound v (om_compile w host first) (om_frame w s,slot) /\
  ALOOKUP second name = SOME body /\ oi_fetch body slot = SOME (OMProbe remote cs d) ==>
  oi_advance (om_compile v (om_compile w host first) second)
             (om_frame v (om_frame w s,slot)) remote answer =
  SOME (case oi_next cs d answer of
    OMLocal k => om_frame v (om_frame w s,k)
  | OMReply tag => om_frame v (om_frame w (oi_next branches fallback tag),0))
Proof
  strip_tac >>
  `oi_fetch (om_compile v (om_compile w host first) second) (om_frame v (om_frame w s,slot)) =
   SOME (om_emit v (om_body (om_frame w s) (om_targets (om_frame w) branches)
              (om_frame w fallback) (OMProbe remote cs d)))` by metis_tac[om_nested_fetch] >>
  simp[oi_advance_def,om_body_def,om_emit_def,om_next_targets] >>
  Cases_on `oi_next cs d answer` >> simp[om_dest_def,om_leave_def,om_next_targets]
QED

Theorem om_nested_return:
  om_bound w host s /\ om_view host first s = OMRead name branches fallback /\
  om_bound v (om_compile w host first) (om_frame w s,slot) /\
  ALOOKUP second name = SOME body /\ oi_fetch body slot = SOME (OMProbe remote cs d) /\
  oi_next cs d answer = OMReply tag /\ ALOOKUP facts remote = SOME (answer,bit) ==>
  oi_drive (om_compile v (om_compile w host first) second) facts grants
           (SUC fuel) (om_frame v (om_frame w s,slot)) tape =
  oi_drive (om_compile v (om_compile w host first) second) facts grants
           fuel (om_frame v (om_frame w (oi_next branches fallback tag),0))
           (tape ++ [(remote,answer,bit)])
Proof
  strip_tac >>
  `oi_fetch (om_compile v (om_compile w host first) second) (om_frame v (om_frame w s,slot)) =
   SOME (om_emit v (om_body (om_frame w s) (om_targets (om_frame w) branches)
              (om_frame w fallback) (OMProbe remote cs d)))` by metis_tac[om_nested_fetch] >>
  simp[oi_drive_def,oi_step_def,om_body_def,om_emit_def,
       om_next_targets,om_dest_def,om_leave_def]
QED
