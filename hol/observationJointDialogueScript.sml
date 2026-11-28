Theory observationJointDialogue
Ancestors fiberSections carryAlgebra foliationHistoryLanguage list pair option arithmetic

(* A caller may return through the currently open dependent continuation
   after any reply. Both the available questions and the readout can change
   with the whole public history. Each play keeps a single physical origin. *)
Definition ojd_cons_def:
  ojd_cons e (log,z) = (e::log,z)
End

Definition ojd_play_def:
  ojd_play [] menu read finish past = ([],finish past) /\
  ojd_play (ask::rest) menu read finish past =
    case ask past of NONE => ([],finish past) | SOME q =>
      if MEM q (menu past) then
        let pair = (q,read past q) in
        ojd_cons pair (ojd_play rest menu read finish (past ++ [pair]))
      else ([],finish past)
End

(* This recursion is an executable check when the menu and depth are
   finite. In particular, it only demands readouts at reachable stops. *)
Definition ojd_same_def:
  ojd_same 0 menu read finish see close past = (finish past = close past) /\
  ojd_same (SUC n) menu read finish see close past =
    (finish past = close past /\
     EVERY (λq. read past q = see past q /\
                ojd_same n menu read finish see close (past ++ [(q,read past q)])) (menu past))
End

Triviality ojd_cons_11[simp]:
  ojd_cons x v = ojd_cons y w <=> x = y /\ v = w
Proof Cases_on `v` >> Cases_on `w` >> simp[ojd_cons_def,CONJ_ASSOC]
QED

Theorem ojd_all_continuations:
  !n past. ojd_same n menu read finish see close past <=>
   !asks. LENGTH asks <= n ==>
      ojd_play asks menu read finish past = ojd_play asks menu see close past
Proof
  Induct >- simp[ojd_same_def,ojd_play_def] >>
  gen_tac >> pure_rewrite_tac[ojd_same_def,EVERY_MEM] >> eq_tac
  >- (strip_tac >> Cases >> simp[ojd_play_def] >> Cases_on `h past` >> simp[] >>
      Cases_on `MEM x (menu past)` >> simp[LET_THM] >>
      first_x_assum (qspec_then `x` mp_tac) >> simp[] >> strip_tac >>
      gvs[] >> metis_tac[]) >>
  strip_tac >> conj_tac
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[ojd_play_def]) >>
  qx_gen_tac `q` >> strip_tac >> BETA_TAC >>
  qpat_x_assum `!asks. _` (fn th =>
    mp_tac (Q.SPEC `[K (SOME q)]` th) >>
    assume_tac th) >> simp[ojd_play_def,LET_THM] >> strip_tac >>
  simp[] >> rw[] >>
  qpat_x_assum `!asks. _` (qspec_then `K (SOME q)::asks` mp_tac) >>
  simp[ojd_play_def,LET_THM]
QED

(* A journal's existing replies constrain the hidden occurrence at the
   original prefixes where they were obtained. Menu or answer changes can
   close that branch before its continuation is even consulted. *)
Definition ojd_replays_def:
  ojd_replays menu read past [] = T /\
  ojd_replays menu read past ((q,r)::rest) =
   (MEM q (menu past) /\ read past q = r /\
    ojd_replays menu read (past ++ [(q,r)]) rest)
End

Definition ojd_origins_def:
  ojd_origins menu read pin key src tape =
    FILTER (λi. pin i = key /\ ojd_replays menu (read i) [] tape) src
End

(* Each row carries one physical destination. Every compatible source
   origin must retain its warrant at that same destination. *)
Definition ojd_lands_def:
  ojd_lands depth menu read finish see close allow origins dst tape =
    FILTER (λj. ojd_replays menu (see j) [] tape /\
      EVERY (λi. allow i j /\ ojd_same depth menu (read i) (finish i) (see j) (close j) tape)
            origins) dst
End

Theorem ojd_physical_landing:
  MEM j (ojd_lands n menu read finish see close allow origins dst tape) <=>
    MEM j dst /\ ojd_replays menu (see j) [] tape /\
    !i. MEM i origins ==> allow i j /\
        !asks. LENGTH asks <= n ==>
          ojd_play asks menu (read i) (finish i) tape = ojd_play asks menu (see j) (close j) tape
Proof simp[ojd_lands_def,MEM_FILTER,EVERY_MEM,ojd_all_continuations] >> metis_tac[]
QED

(* A decoder receives exactly the public key, the previous journal and the
   caller's future actions. It exists iff that key identifies the complete
   interaction at this cut. It can encode arbitrary proof or reply values. *)
Theorem ojd_decoder:
  (?decoder. !i asks. active i /\ LENGTH asks <= n ==>
      decoder (pin i) asks = ojd_play asks menu (read i) (finish i) tape) <=>
   !i j. active i /\ active j /\ pin i = pin j ==>
     ojd_same n menu (read i) (finish i) (read j) (finish j) tape
Proof
  simp[ojd_all_continuations] >> eq_tac >- metis_tac[] >>
  strip_tac >>
  qexists_tac `λk asks. ojd_play asks menu (read (@i. active i /\ pin i = k))
                                    (finish (@i. active i /\ pin i = k)) tape` >>
  rpt strip_tac >>
  `active (@j. active j /\ pin j = pin i) /\
     pin (@j. active j /\ pin j = pin i) = pin i` by
      (CONV_TAC SELECT_CONV >> metis_tac[]) >>
  metis_tac[]
QED
