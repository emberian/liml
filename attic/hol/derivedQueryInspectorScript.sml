Theory derivedQueryInspector
Ancestors
  derivedQueryCitation derivedQueryHeight continuationProbe list rich_list option pair arithmetic

(* Residents may navigate by a premise reference while choosing to observe
   only its presence. A missing path, a known end, and the word zero differ. *)
Datatype:
  qi_probe = QIConclusion | QIOrigin num | QIEdge num
End
Datatype:
  qi_observation = QINoNode | QIStatement 'a | QIWord (num option) | QIHasEdge bool
End

Definition qi_follow_def:
  qi_follow [] t = SOME t /\
  qi_follow (i::p) (QCNode s origin kids) = OPTION_BIND (oEL i kids) (qi_follow p)
End
Definition qi_head_def:
  qi_head (QCNode s origin kids) QIConclusion = QIStatement s /\
  qi_head (QCNode s origin kids) (QIOrigin i) = QIWord (oEL i origin) /\
  qi_head (QCNode s origin kids) (QIEdge i) = QIHasEdge (i < LENGTH kids)
End
Definition qi_observe_def:
  qi_observe t path b =
    case qi_follow path t of NONE => QINoNode | SOME v => qi_head v b
End
Definition qi_observation_map_def:
  qi_observation_map f QINoNode = QINoNode /\
  qi_observation_map f (QIStatement s) = QIStatement (f s) /\
  qi_observation_map f (QIWord w) = QIWord w /\
  qi_observation_map f (QIHasEdge bit) = QIHasEdge bit
End
Definition qi_tagged_def:
  qi_tagged tag t p b = qi_observation_map (λs. tag (QCStatement s)) (qi_observe t p b)
End

Theorem qi_root[simp]:
  qi_observe t [] b = qi_head t b
Proof simp[qi_observe_def,qi_follow_def]
QED
Theorem qi_descend:
  qi_observe (QCNode s os cs) (i::p) b =
    if i < LENGTH cs then qi_observe (EL i cs) p b else QINoNode
Proof rw[qi_observe_def,qi_follow_def,oEL_THM]
QED

(* Check root conclusion, the first differing origin slot, and the first
   unequal child arity. All three tests correspond to queueable reads. *)
Definition qi_offset_def:
  qi_offset [] ys = 0 /\ qi_offset (x::xs) [] = 0 /\
  qi_offset (x::xs) (y::ys) = if x = y then SUC (qi_offset xs ys) else 0
End

Theorem qi_offset_sound:
  !xs ys. xs <> ys ==> oEL (qi_offset xs ys) xs <> oEL (qi_offset xs ys) ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[qi_offset_def,oEL_def] >>
  Cases_on `h = h'` >> simp[qi_offset_def,oEL_def]
QED

Definition qi_here_def:
  qi_here (QCNode s os cs) (QCNode s' os' cs') =
    if s <> s' then SOME QIConclusion
    else if os <> os' then SOME (QIOrigin (qi_offset os os'))
    else if LENGTH cs <> LENGTH cs' then SOME (QIEdge (MIN (LENGTH cs) (LENGTH cs')))
    else NONE
End
Theorem qi_here_none[simp]:
  qi_here (QCNode s os cs) (QCNode s' os' cs') = NONE <=>
    s = s' /\ os = os' /\ LENGTH cs = LENGTH cs'
Proof rw[qi_here_def] >> metis_tac[]
QED
Theorem qi_here_sound:
  qi_here t u = SOME b ==> qi_observe t [] b <> qi_observe u [] b
Proof
  Cases_on `t` >> Cases_on `u` >> rw[qi_here_def] >> gvs[qi_head_def] >>
  simp[MIN_DEF] >> rw[] >> FIRST [irule qi_offset_sound >> simp[], decide_tac]
QED

Definition qi_prepend_def:
  qi_prepend i (p,b) = (i::p,b)
End

(* Reuse the short-circuiting ordered search on each pair of child lists.
   Fuel bounds premise hops. Neither child reference is compared as data. *)
Definition qi_seek_def:
  qi_seek 0 t u = NONE /\
  qi_seek (SUC h) (QCNode s os cs) (QCNode k ps ds) =
    case qi_here (QCNode s os cs) (QCNode k ps ds) of
      SOME b => SOME ([],b)
    | NONE => cdp_search (λi. OPTION_MAP (qi_prepend i) (qi_seek h (EL i cs) (EL i ds)))
                        (GENLIST I (LENGTH cs))
End

Definition qi_agree_def:
  (qi_agree 0 t u <=> T) /\
  (qi_agree (SUC h) (QCNode s os cs) (QCNode k ps ds) <=>
    s = k /\ os = ps /\ LIST_REL (qi_agree h) cs ds)
End

Theorem qi_seek_none:
  !h t u. qi_seek h t u = NONE <=> qi_agree h t u
Proof
  Induct >- simp[qi_seek_def,qi_agree_def] >>
  Cases >> Cases >> simp[qi_seek_def,qi_agree_def] >>
  Cases_on `qi_here (QCNode a l0 l) (QCNode a' l0' l')` >>
  fs[cdp_search_none,LIST_REL_EL_EQN,MEM_GENLIST] >> metis_tac[qi_here_none,NOT_SOME_NONE]
QED

Theorem qi_seek_sound:
  !h t u p b. qi_seek h t u = SOME (p,b) ==>
    LENGTH p < h /\ qi_observe t p b <> qi_observe u p b
Proof
  Induct >- simp[qi_seek_def] >>
  Cases >> Cases >> simp[qi_seek_def] >>
  Cases_on `qi_here (QCNode a l0 l) (QCNode a' l0' l')` >> simp[]
  >- (rpt gen_tac >> strip_tac >> drule cdp_search_sound >> simp[MEM_GENLIST,OPTION_MAP_EQ_SOME] >>
      strip_tac >> PairCases_on `z` >> gvs[qi_prepend_def] >>
      fs[qi_here_none,qi_descend] >> metis_tac[]) >>
  metis_tac[qi_here_sound,qi_root]
QED

Theorem qi_agree_observes:
  !h t u. qi_agree h t u ==> !p b. LENGTH p < h ==>
            qi_observe t p b = qi_observe u p b
Proof
  Induct >- simp[] >>
  Cases >> Cases >> simp[qi_agree_def,LIST_REL_EL_EQN] >>
  rpt strip_tac >> gvs[] >> Cases_on `p` >> fs[qi_descend] >>
  Cases_on `b` >> simp[qi_head_def] >> rw[] >> metis_tac[]
QED

Triviality qi_children_bound:
  !cs. qh_maximum (λs. F) cs <= h <=> !v. MEM v cs ==> qh_height (λs. F) v <= h
Proof Induct >> simp[qh_height_def] >> metis_tac[]
QED

Theorem qi_height_complete:
  !h t u. qh_height (λs. F) t <= h /\ qi_agree h t u ==> t = u
Proof
  Induct >- (Cases >> simp[qh_height_def]) >>
  Cases >> Cases >> simp[qh_height_def,qi_agree_def,LIST_REL_EL_EQN,qi_children_bound] >>
  rpt strip_tac >> gvs[] >> irule LIST_EQ >> simp[] >> metis_tac[MEM_EL]
QED

Theorem qi_equal_iff:
  t = u <=> !p b. qi_observe t p b = qi_observe u p b
Proof
  eq_tac >- simp[] >> strip_tac >> irule qi_height_complete >>
  qexists_tac `qh_height (λs. F) t` >> simp[GSYM qi_seek_none] >>
  Cases_on `qi_seek (qh_height (λs. F) t) t u` >> simp[] >>
  PairCases_on `x` >> metis_tac[qi_seek_sound]
QED

Theorem qi_depth_exact:
  qi_agree h t u <=> !p b. LENGTH p < h ==> qi_observe t p b = qi_observe u p b
Proof
  eq_tac >- metis_tac[qi_agree_observes] >>
  strip_tac >> Cases_on `qi_seek h t u` >- metis_tac[qi_seek_none] >>
  PairCases_on `x` >> metis_tac[qi_seek_sound]
QED

(* Retain the witness found at the smallest successful navigation depth.
   Search starts at the root and compares children in premise order. *)
Definition qi_min_def:
  qi_min 0 t u = NONE /\
  qi_min (SUC n) t u =
    case qi_min n t u of NONE => qi_seek (SUC n) t u | SOME hit => SOME hit
End

Theorem qi_min_none:
  !n t u. qi_min n t u = NONE <=> qi_agree n t u
Proof
  Induct >- simp[qi_min_def,qi_agree_def] >>
  rpt gen_tac >> simp[qi_min_def] >> Cases_on `qi_min n t u` >>
  simp[qi_seek_none] >> fs[qi_depth_exact] >>
  metis_tac[NOT_SOME_NONE,DECIDE ``x < n ==> x < SUC n``]
QED

Theorem qi_min_shortest:
  !n t u p b. qi_min n t u = SOME (p,b) ==>
    LENGTH p < n /\ qi_observe t p b <> qi_observe u p b /\
    (!w c. LENGTH w < LENGTH p ==> qi_observe t w c = qi_observe u w c)
Proof
  Induct >- simp[qi_min_def] >> rpt gen_tac >> simp[qi_min_def] >>
  Cases_on `qi_min n t u` >> simp[]
  >- (strip_tac >> drule qi_seek_sound >> strip_tac >> simp[] >>
      `qi_agree n t u` by metis_tac[qi_min_none] >>
      fs[qi_depth_exact] >> metis_tac[DECIDE ``j < p /\ p < SUC n ==> j < n``]) >>
  strip_tac >> gvs[] >> metis_tac[DECIDE ``p < n ==> p < SUC n``]
QED

Definition qi_choose_def:
  qi_choose t u = qi_min (qh_height (λs. F) t) t u
End

Theorem qi_choose_none:
  qi_choose t u = NONE <=> t = u
Proof
  simp[qi_choose_def,qi_min_none] >> eq_tac
  >- metis_tac[qi_height_complete,LESS_EQ_REFL] >>
  simp[qi_depth_exact]
QED

Theorem qi_choose_shortest:
  t <> u ==>
  ?p b. qi_choose t u = SOME (p,b) /\ LENGTH p < qh_height (λs. F) t /\
        qi_observe t p b <> qi_observe u p b /\
        !w c. LENGTH w < LENGTH p ==> qi_observe t w c = qi_observe u w c
Proof
  strip_tac >> Cases_on `qi_choose t u` >- metis_tac[qi_choose_none] >>
  PairCases_on `x` >> gvs[] >> metis_tac[qi_choose_def,qi_min_shortest]
QED
