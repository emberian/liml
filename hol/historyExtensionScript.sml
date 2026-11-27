Theory historyExtension
Ancestors list pair alist relation

(* IDs are stable names. The payload may include arbitrary annotations and
   a pinned evidence demand. Record order is immaterial to this checker. *)
Definition preserves_history_def:
  preserves_history old old_edges fresh fresh_edges <=>
    EVERY (\row. MEM row fresh) old /\
    EVERY (\edge. MEM edge fresh_edges) old_edges /\
    EVERY (\edge. MEM (SND edge) (MAP FST old) ==> MEM edge old_edges) fresh_edges
End

Definition endpoints_known_def:
  endpoints_known events edges <=>
    !u v. MEM (u,v) edges ==> MEM u (MAP FST events) /\ MEM v (MAP FST events)
End

Theorem extension_exact:
  preserves_history old oe fresh fe <=>
    (!row. MEM row old ==> MEM row fresh) /\
    (!edge. MEM edge oe ==> MEM edge fe) /\
    (!u v. MEM v (MAP FST old) /\ MEM (u,v) fe ==> MEM (u,v) oe)
Proof
  simp[preserves_history_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem extension_preserves_ids:
  preserves_history old oe fresh fe /\ MEM v (MAP FST old) ==> MEM v (MAP FST fresh)
Proof
  simp[extension_exact,MEM_MAP] >> metis_tac[]
QED

Theorem extension_preserves_payload:
  ALL_DISTINCT (MAP FST fresh) /\ preserves_history old oe fresh fe /\
  ALOOKUP old v = SOME data ==> ALOOKUP fresh v = SOME data
Proof
  rw[extension_exact] >> metis_tac[ALOOKUP_ALL_DISTINCT_MEM,ALOOKUP_MEM]
QED

Theorem extension_refl:
  preserves_history old oe old oe
Proof
  simp[extension_exact]
QED

Theorem extension_trans:
  preserves_history a ea b eb /\ preserves_history b eb c ec ==>
  preserves_history a ea c ec
Proof
  strip_tac >>
  `!v. MEM v (MAP FST a) ==> MEM v (MAP FST b)` by metis_tac[extension_preserves_ids] >>
  fs[extension_exact] >> metis_tac[]
QED

(* Every path ending in the old world lies wholly inside its original graph. *)
Theorem extension_reflects_path:
  preserves_history old oe fresh fe /\ endpoints_known old oe ==>
  !u v. TC (\x y. MEM (x,y) fe) u v ==>
    MEM v (MAP FST old) ==>
    MEM u (MAP FST old) /\ TC (\x y. MEM (x,y) oe) u v
Proof
  strip_tac >> ho_match_mp_tac TC_INDUCT >> simp[] >> conj_tac
  >- (fs[extension_exact,endpoints_known_def] >>
      metis_tac[BETA_RULE (Q.SPEC `\x y. MEM (x,y) oe` TC_SUBSET)])
  >> metis_tac[BETA_RULE (Q.SPEC `\x y. MEM (x,y) oe` TC_RULES)]
QED

Theorem extension_preserves_path:
  preserves_history old oe fresh fe ==>
  !u v. TC (\x y. MEM (x,y) oe) u v ==> TC (\x y. MEM (x,y) fe) u v
Proof
  strip_tac >> ho_match_mp_tac TC_INDUCT >> simp[] >>
  fs[extension_exact] >> metis_tac[BETA_RULE (Q.SPEC `\x y. MEM (x,y) fe` TC_RULES)]
QED

Theorem old_ancestry_exact:
  preserves_history old oe fresh fe /\ endpoints_known old oe /\ MEM v (MAP FST old) ==>
  (TC (\x y. MEM (x,y) fe) u v <=> TC (\x y. MEM (x,y) oe) u v)
Proof
  metis_tac[extension_preserves_path,extension_reflects_path]
QED

Theorem old_cut_remains_closed:
  preserves_history old oe fresh fe /\ endpoints_known old oe /\
  (!v. C v ==> MEM v (MAP FST old)) /\
  (!u v. C v /\ TC (\x y. MEM (x,y) oe) u v ==> C u) ==>
  !u v. C v /\ TC (\x y. MEM (x,y) fe) u v ==> C u
Proof
  metis_tac[old_ancestry_exact]
QED

Theorem irreversible_birth_example:
  preserves_history [(0n,20n)] [] [(0,20);(1,40)] [(0,1)] /\
  ~preserves_history [(0n,20n)] [] [(0,20);(1,40)] [(1,0)] /\
  ~preserves_history [(0n,20n)] [] [(0,25);(1,40)] [(0,1)]
Proof
  EVAL_TAC
QED
