Theory presentedClockDeductions
Ancestors presentedClockObservation list pair option arithmetic

(* A suffix row refers to a previously checked pair by its zero-based
   chronological index. Both directions of a proved edge are available
   to a path, so the rows themselves need only one orientation. *)
Datatype:
  pcp_reason = PCPSeed num num | PCPSuffix num (bool # num)
End

Definition pcp_edge_def:
  pcp_edge ps ns f g rs done (PCPSeed i pivot) =
    pco_endpoints ps ns f g rs (PCOStep i pivot [] F) /\
  pcp_edge ps ns f g rs done (PCPSuffix i s) =
    if i < LENGTH done /\ MEM (SND s) ns then
      let (x,y) = EL i done in
        SOME (pco_letter f g s x,pco_letter f g s y)
    else NONE
End

Definition pcp_edges_def:
  pcp_edges ps ns f g rs done [] = SOME done /\
  pcp_edges ps ns f g rs done (r::more) =
    case pcp_edge ps ns f g rs done r of
      NONE => NONE
    | SOME edge => pcp_edges ps ns f g rs (done ++ [edge]) more
End

Theorem pcp_edges_append:
  !a done. pcp_edges ps ns f g rs done (a ++ b) =
    OPTION_BIND (pcp_edges ps ns f g rs done a)
                (λnext. pcp_edges ps ns f g rs next b)
Proof
  Induct >> simp[pcp_edges_def] >> rpt gen_tac >>
  Cases_on `pcp_edge ps ns f g rs done h` >> simp[]
QED

Theorem pcp_edges_extend:
  !cert done final. pcp_edges ps ns f g rs done cert = SOME final ==>
    ?extra. final = done ++ extra
Proof
  Induct >> simp[pcp_edges_def] >> rpt gen_tac >>
  Cases_on `pcp_edge ps ns f g rs done h` >> simp[] >> strip_tac >>
  qpat_x_assum `!d z. _` (qspecl_then [`done ++ [x]`,`final`] mp_tac) >>
  ASM_REWRITE_TAC [] >> strip_tac >> qexists_tac `x::extra` >>
  ASM_REWRITE_TAC [GSYM APPEND_ASSOC,APPEND]
QED

Theorem pcp_edge_sound:
  EVERY (UNCURRY (pco_related ps ns f g rs)) done /\
  pcp_edge ps ns f g rs done reason = SOME (x,y) ==>
  pco_related ps ns f g rs x y
Proof
  Cases_on `reason`
  >- (rw[pcp_edge_def] >> simp[pco_related_def] >>
      qexists_tac `[PCOStep n n0 [] F]` >> simp[pco_check_def]) >>
  rename1 `PCPSuffix i s` >> Cases_on `EL i done` >>
  simp[pcp_edge_def] >> rpt strip_tac >> gvs[] >>
  `pco_related ps ns f g rs q r` by
    (fs[EVERY_EL] >> first_x_assum drule >> simp[]) >>
  mp_tac (Q.INST [`w` |-> `[s]`,`x` |-> `q`,`y` |-> `r`] (INST_TYPE [alpha |-> numSyntax.num] pco_stable)) >>
  simp[pco_legal_def,pco_word_def] >> metis_tac[]
QED

Theorem pcp_edges_sound:
  !cert done final. EVERY (UNCURRY (pco_related ps ns f g rs)) done /\
    pcp_edges ps ns f g rs done cert = SOME final ==>
    EVERY (UNCURRY (pco_related ps ns f g rs)) final
Proof
  Induct >> simp[pcp_edges_def] >> rpt gen_tac >>
  Cases_on `pcp_edge ps ns f g rs done h` >> simp[] >>
  PairCases_on `x` >> strip_tac >>
  first_x_assum irule >> qexists_tac `done ++ [(x0,x1)]` >>
  simp[] >> metis_tac[pcp_edge_sound]
QED

Theorem pcp_edge_domain:
  pco_wf ps ns f g rs /\ EVERY (λ(a,b). MEM a ps /\ MEM b ps) done /\
  pcp_edge ps ns f g rs done reason = SOME (x,y) ==> MEM x ps /\ MEM y ps
Proof
  Cases_on `reason`
  >- (simp[pcp_edge_def,pco_endpoints_def,pco_legal_def,LET_THM,AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >> metis_tac[pco_word_member,pco_legal_def]) >>
  rename1 `PCPSuffix i s` >> Cases_on `EL i done` >>
  simp[pcp_edge_def] >> strip_tac >> gvs[] >>
  `MEM q ps /\ MEM r ps` by
    (fs[EVERY_EL] >> first_x_assum drule >> simp[]) >>
  metis_tac[pco_letter_member]
QED

Theorem pcp_edges_domain_acc:
  !cert done final. pco_wf ps ns f g rs /\
    EVERY (λ(a,b). MEM a ps /\ MEM b ps) done /\
    pcp_edges ps ns f g rs done cert = SOME final ==>
    EVERY (λ(a,b). MEM a ps /\ MEM b ps) final
Proof
  Induct >> simp[pcp_edges_def] >> rpt gen_tac >>
  Cases_on `pcp_edge ps ns f g rs done h` >> simp[] >>
  PairCases_on `x` >> strip_tac >>
  first_x_assum irule >> simp[] >> qexists_tac `done ++ [(x0,x1)]` >>
  simp[] >> metis_tac[pcp_edge_domain]
QED

Theorem pcp_edges_domain:
  pco_wf ps ns f g rs /\ pcp_edges ps ns f g rs [] reasons = SOME edges ==>
  EVERY (λ(a,b). MEM a ps /\ MEM b ps) edges
Proof metis_tac[pcp_edges_domain_acc,EVERY_DEF]
QED

(* Starting with the index of one edge, append one instruction per letter
   of a context. Every new row references the last edge that was inserted. *)
Definition pcp_suffix_def:
  pcp_suffix i k [] = [] /\
  pcp_suffix i k (s::ss) = PCPSuffix i s :: pcp_suffix k (SUC k) ss
End

Theorem pcp_suffix_realizes:
  !w done i x y. pco_legal ns w /\ i < LENGTH done /\ EL i done = (x,y) ==>
    ?extra. pcp_edges ps ns f g rs done (pcp_suffix i (LENGTH done) w) =
              SOME (done ++ extra) /\
            MEM (pco_word f g w x,pco_word f g w y) ((x,y)::extra)
Proof
  Induct
  >- (simp[pcp_suffix_def,pcp_edges_def,pco_word_def] >> metis_tac[MEM_EL,APPEND_NIL]) >>
  rpt gen_tac >> simp[pco_legal_def,pcp_suffix_def] >> strip_tac >>
  qabbrev_tac `edge = (pco_letter f g h x,pco_letter f g h y)` >>
  `EL (LENGTH done) (done ++ [edge]) = edge` by simp[EL_APPEND_EQN] >>
  qpat_x_assum `!done i x y. _`
    (qspecl_then [`done ++ [edge]`,`LENGTH done`,`FST edge`,`SND edge`] mp_tac) >>
  simp[pco_legal_def,ADD1] >> strip_tac >>
  qexists_tac `edge::extra` >>
  gvs[pcp_edges_def,pcp_edge_def,pco_word_def,Abbr`edge`,ADD1]
QED

Theorem pcp_replay_cell:
  pco_endpoints ps ns f g rs cell = SOME (x,y) ==>
  !done. ?cert extra. pcp_edges ps ns f g rs done cert = SOME (done ++ extra) /\
    (MEM (x,y) extra \/ MEM (y,x) extra)
Proof
  Cases_on `cell` >> rename1 `PCOStep i pivot w rev` >>
  simp[pco_endpoints_def,LET_THM,AllCaseEqs(),pco_word_append] >>
  rpt strip_tac >>
  qabbrev_tac `a = pco_word f g (FST (EL i rs)) pivot` >>
  qabbrev_tac `b = pco_word f g (SND (EL i rs)) pivot` >>
  qexists_tac `PCPSeed i pivot :: pcp_suffix (LENGTH (done:(num # num) list)) (SUC (LENGTH (done:(num # num) list))) w` >>
  mp_tac (Q.SPECL [`w`,`done ++ [(a,b)]`,`LENGTH (done:(num # num) list)`,`a`,`b`] pcp_suffix_realizes) >>
  simp[EL_APPEND_EQN,ADD1] >> strip_tac >>
  qexists_tac `(a,b)::extra` >>
  gvs[pcp_edges_def,pcp_edge_def,pco_endpoints_def,pco_legal_def,
      Abbr`a`,Abbr`b`,ADD1,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"] >> metis_tac[]
QED
