Theory openMethod
Ancestors
  openImage alist list option pair arithmetic

(* A method interprets a named caller request. Its finite graph may cycle.
   Returning a tag immediately selects a branch of the original call site.
   Tail asks forward the last concrete answer to the caller unchanged. *)
Datatype:
  om_dest = OMLocal num | OMReply num
End

Datatype:
  om_node = OMProbe num ((num # om_dest) list) om_dest | OMTail num
End

Datatype:
  om_cell = OMStop num num num | OMPut num num num num
          | OMRead num ((num # (num # num)) list) (num # num)
End

Definition om_targets_def:
  om_targets f xs = MAP (λ(k,v). (k,f v)) xs
End

Definition om_leave_def:
  om_leave cs fallback answer = (oi_next cs fallback answer,0:num)
End

Definition om_dest_def:
  om_dest site cs fallback (OMLocal i) = (site,i) /\
  om_dest site cs fallback (OMReply a) = om_leave cs fallback a
End

Definition om_forward_def:
  om_forward q cs fallback = OMRead q (om_targets (λp. (p,0)) cs) (fallback,0)
End

Definition om_body_def:
  om_body site cs fallback (OMTail q) = om_forward q cs fallback /\
  om_body site cs fallback (OMProbe q targets d) =
    OMRead q (om_targets (om_dest site cs fallback) targets)
             (om_dest site cs fallback d)
End

Definition om_view_def:
  om_view host methods (site,slot) =
    case oi_fetch host site of
      NONE => OMStop 0 0 0
    | SOME (OIStop b g c) => OMStop b g c
    | SOME (OIPut k b g c) => OMPut k b g c
    | SOME (OIAsk name cs fallback) =>
      case ALOOKUP methods name of
        NONE => om_forward name cs fallback
      | SOME body =>
        case oi_fetch body slot of NONE => OMStop 0 0 0
          | SOME node => om_body site cs fallback node
End

Definition om_ask_def:
  om_ask host methods frame =
    case om_view host methods frame of
      OMRead q cases fallback => SOME (q,oi_next cases fallback) | _ => NONE
End

Definition om_advance_def:
  om_advance host methods frame q a =
    case om_ask host methods frame of
      NONE => NONE
    | SOME (k,next) => if k = q then SOME (next a) else NONE
End

Definition om_frame_def:
  om_frame width (site,slot) = site * width + slot
End

Definition om_emit_def:
  om_emit width (OMStop b g c) = OIStop b g c /\
  om_emit width (OMPut k b g c) = OIPut k b g c /\
  om_emit width (OMRead key cs fallback) =
    OIAsk key (om_targets (om_frame width) cs) (om_frame width fallback)
End

Definition om_compile_def:
  om_compile width host methods =
    GENLIST (λpc. om_emit width (om_view host methods (pc DIV width,pc MOD width)))
            (LENGTH host * width)
End

Definition om_dest_ok_def:
  om_dest_ok size (OMLocal i) = (i < size) /\
  om_dest_ok size (OMReply a) = T
End

Definition om_node_ok_def:
  om_node_ok size (OMTail q) = T /\
  om_node_ok size (OMProbe q cs d) =
    (ALL_DISTINCT (MAP FST cs) /\ EVERY (λ(k,v). om_dest_ok size v) cs /\ om_dest_ok size d)
End

Definition om_wf_def:
  om_wf width host methods entry <=>
    oi_image_ok host entry /\ 0 < width /\ ALL_DISTINCT (MAP FST methods) /\
    EVERY (λ(name,body). body <> [] /\ LENGTH body <= width /\ EVERY (om_node_ok (LENGTH body)) body) methods
End

Definition om_bound_def:
  om_bound width host (site,slot) <=> site < LENGTH host /\ slot < width
End

Theorem om_fetch_at:
  !xs n. oi_fetch xs n = if n < LENGTH xs then SOME (EL n xs) else NONE
Proof
  Induct >> simp[oi_fetch_def] >> Cases_on `n` >> simp[oi_fetch_def]
QED

Theorem om_address_bound:
  om_bound width host s ==> om_frame width s < LENGTH host * width
Proof
  PairCases_on `s` >> simp[om_bound_def,om_frame_def] >> strip_tac >>
  `s0 * width + s1 < SUC s0 * width` by simp[MULT_CLAUSES] >>
  `SUC s0 <= LENGTH host` by decide_tac >>
  `SUC s0 * width <= LENGTH host * width` by simp[] >> decide_tac
QED

Theorem om_compile_fetch:
  om_bound width host s ==>
  oi_fetch (om_compile width host methods) (om_frame width s) =
    SOME (om_emit width (om_view host methods s))
Proof
  strip_tac >> drule om_address_bound >>
  PairCases_on `s` >> simp[om_compile_def,om_fetch_at,om_frame_def,om_bound_def] >>
  strip_tac >> fs[om_bound_def,DIV_MULT,MOD_MULT] >>
  metis_tac[ADD_COMM,DIV_MULT]
QED

Theorem om_next_targets:
  oi_next (om_targets f cs) (f fallback) a = f (oi_next cs fallback a)
Proof
  simp[oi_next_def,om_targets_def,ALOOKUP_MAP] >> Cases_on `ALOOKUP cs a` >> simp[]
QED

Theorem om_probe_dispatch:
  om_view host methods (site,slot) = om_body site cs fallback (OMProbe key targets d) ==>
  om_advance host methods (site,slot) key a =
    SOME (om_dest site cs fallback (oi_next targets d a))
Proof
  simp[om_advance_def,om_ask_def,om_body_def,om_next_targets]
QED

Theorem om_tail_dispatch:
  om_view host methods (site,slot) = om_body site cs fallback (OMTail key) ==>
  om_advance host methods (site,slot) key a = SOME (oi_next cs fallback a,0)
Proof
  strip_tac >> simp[om_advance_def,om_ask_def,om_body_def,om_forward_def,
                    om_targets_def,oi_next_def,ALOOKUP_MAP] >>
  Cases_on `ALOOKUP cs a` >> simp[]
QED

Theorem om_advance_correct:
  om_bound width host s ==>
  oi_advance (om_compile width host methods) (om_frame width s) q a =
    OPTION_MAP (om_frame width) (om_advance host methods s q a)
Proof
  strip_tac >> simp[om_compile_fetch,oi_advance_def,om_advance_def,om_ask_def] >>
  Cases_on `om_view host methods s` >> simp[om_emit_def,om_next_targets] >>
  rw[] >> simp[]
QED

Definition om_cell_ok_def:
  om_cell_ok width host (OMStop b g c) = T /\
  om_cell_ok width host (OMPut k b g c) = T /\
  om_cell_ok width host (OMRead k cs d) =
    (ALL_DISTINCT (MAP FST cs) /\ EVERY (λ(r,s). om_bound width host s) cs /\ om_bound width host d)
End

Triviality om_keys[simp]:
  !cs. MAP FST (om_targets f cs) = MAP FST cs
Proof
  simp[om_targets_def] >> Induct >> simp[] >> Cases_on `h` >> simp[]
QED

Triviality om_checks[simp]:
  !cs. EVERY (λ(k,v). P v) (om_targets f cs) = EVERY (λ(k,v). P (f v)) cs
Proof
  simp[om_targets_def] >> Induct >> simp[] >> Cases_on `h` >> simp[]
QED

Triviality om_forward_ok:
  0 < width /\ oi_node_ok (LENGTH host) (OIAsk key cs d) ==>
  om_cell_ok width host (om_forward q cs d)
Proof
  simp[om_forward_def,om_cell_ok_def,om_bound_def,oi_node_ok_def,EVERY_MEM,FORALL_PROD] >>
  rw[] >> fs[om_targets_def,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Triviality om_dest_bound:
  site < LENGTH host /\ size <= width /\ 0 < width /\
  oi_node_ok (LENGTH host) (OIAsk key cs d) /\ om_dest_ok size dest ==>
  om_bound width host (om_dest site cs d dest)
Proof
  Cases_on `dest` >> simp[om_dest_def,om_dest_ok_def,om_bound_def,om_leave_def] >>
  metis_tac[LESS_LESS_EQ_TRANS,oi_next_bound]
QED

Triviality om_body_ok:
  site < LENGTH host /\ size <= width /\ 0 < width /\
  oi_node_ok (LENGTH host) (OIAsk key cs d) /\ om_node_ok size node ==>
  om_cell_ok width host (om_body site cs d node)
Proof
  Cases_on `node` >> simp[om_body_def,om_node_ok_def,om_cell_ok_def] >>
  rw[] >> fs[EVERY_MEM,FORALL_PROD] >> metis_tac[om_forward_ok,om_dest_bound]
QED

Theorem om_view_ok:
  om_wf width host methods entry /\ om_bound width host s ==>
  om_cell_ok width host (om_view host methods s)
Proof
  PairCases_on `s` >>
  simp[om_wf_def,om_bound_def,oi_image_ok_def,EVERY_MEM,FORALL_PROD,om_view_def] >>
  strip_tac >> Cases_on `oi_fetch host s0` >> simp[om_cell_ok_def] >>
  `oi_node_ok (LENGTH host) x` by metis_tac[oi_fetch_member] >>
  Cases_on `x` >> simp[om_cell_ok_def] >>
  Cases_on `ALOOKUP methods n` >> simp[] >- metis_tac[om_forward_ok] >>
  Cases_on `oi_fetch x s1` >> simp[om_cell_ok_def] >>
  metis_tac[ALOOKUP_MEM,oi_fetch_member,om_body_ok]
QED

Theorem om_advance_bound:
  om_wf width host methods entry /\ om_bound width host s /\
  om_advance host methods s q a = SOME u ==> om_bound width host u
Proof
  strip_tac >>
  `om_cell_ok width host (om_view host methods s)` by metis_tac[om_view_ok] >>
  Cases_on `om_view host methods s` >> fs[om_advance_def,om_ask_def,om_cell_ok_def] >>
  Cases_on `ALOOKUP l a` >> gvs[oi_next_def,EVERY_MEM,FORALL_PROD] >>
  PairCases_on `u` >> metis_tac[ALOOKUP_MEM]
QED

Triviality om_emit_ok:
  om_cell_ok width host cell ==> oi_node_ok (LENGTH host * width) (om_emit width cell)
Proof
  Cases_on `cell` >> simp[om_cell_ok_def,om_emit_def,oi_node_ok_def] >>
  rw[] >> fs[EVERY_MEM,om_targets_def,MEM_MAP,FORALL_PROD,EXISTS_PROD] >>
  metis_tac[om_address_bound,MULT_COMM]
QED

Theorem om_compile_ok:
  om_wf width host methods entry ==>
  oi_image_ok (om_compile width host methods) (om_frame width (entry,0))
Proof
  strip_tac >>
  `0 < width /\ entry < LENGTH host` by fs[om_wf_def,oi_image_ok_def] >>
  simp[oi_image_ok_def,om_compile_def,EVERY_MEM,MEM_GENLIST] >> conj_tac
  >- (`om_bound width host (entry,0)` by simp[om_bound_def] >>
      metis_tac[om_address_bound,MULT_COMM]) >>
  rw[] >>
  `om_bound width host (pc DIV width,pc MOD width)` by simp[om_bound_def,DIV_LT_X] >>
  metis_tac[om_view_ok,om_emit_ok,MULT_COMM]
QED
