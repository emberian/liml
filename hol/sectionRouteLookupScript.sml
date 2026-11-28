Theory sectionRouteLookup
Ancestors presentedClockMergeReadback presentedClockMergeReport presentedClockMergeSummary
          presentedClockMergeSupport presentedClockMerge presentedClockPartition
          list pair option pred_set arithmetic scopedOperationProgram numpair

(* The worker returns dictionary indices. An address can occur in several
   distinct triples. No injectivity of a digest function is assumed here. *)
Definition srl_decode_def:
  srl_decode dict (rows:pcmv_row list) =
    MAP (λ(x,b,i). (x,b,EL i dict)) rows
End
Definition srl_addresses_def:
  srl_addresses dict rows = MAP pcm_origin (srl_decode dict rows)
End
Definition srl_open_def:
  srl_open dict ((c,v,n,on,tag,rows):pcmv_record) =
    if on = 1 then SOME (srl_addresses dict rows) else NONE
End
Definition srl_seek_def:
  srl_seek dict token report = OPTION_MAP (INDEX_OF token) (srl_open dict report)
End
Definition srl_basis_def:
  srl_basis dict basis ordinal report =
    OPTION_MAP (λts. OPTION_MAP basis (oEL ordinal ts)) (srl_open dict report)
End
Definition srl_choices_def:
  srl_choices basis seed offset [] = [] /\
  srl_choices basis seed offset (t::ts) =
    (if basis t = seed then [(offset,t)] else []) ++
    srl_choices basis seed (SUC offset) ts
End
Definition srl_reroute_def:
  srl_reroute dict basis seed choice report =
    OPTION_MAP (λts. oEL choice (srl_choices basis seed 0 ts)) (srl_open dict report)
End

Theorem srl_open_record:
  srl_open dict (pcmv_record mode labels bits rows c) =
    if pcmv_selected mode labels bits c then SOME (srl_addresses dict (pcmv_local labels c rows))
    else NONE
Proof Cases_on ‘pcmv_selected mode labels bits c’ >>
  gvs[pcmv_selected_def,pcmv_record_def,srl_open_def,LET_THM]
QED

Theorem srl_address_member:
  MEM token (srl_addresses dict (pcmv_local labels c rows)) <=>
  ?x b. MEM (x,b,token) (srl_decode dict rows) /\ pcp_label labels x = c
Proof
  simp[srl_addresses_def,srl_decode_def,MEM_MAP,EXISTS_PROD,pcmv_local_mem,pcm_point_def,
       pcm_origin_def] >> metis_tac[]
QED

(* Outer NONE means the frustum did not grant this class. SOME NONE means
   the selected class answered, but contains no occurrence of this token. *)
Theorem srl_seek_hidden:
  srl_seek dict token (pcmv_record mode labels bits rows c) = NONE <=>
  ~pcmv_selected mode labels bits c
Proof simp[srl_seek_def,srl_open_record] >> rw[]
QED

Theorem srl_seek_survival:
  (?i. srl_seek dict token (pcmv_record mode labels bits rows c) = SOME (SOME i)) <=>
  pcmv_selected mode labels bits c /\
  ?x b. MEM (x,b,token) (srl_decode dict rows) /\ pcp_label labels x = c
Proof
  Cases_on ‘pcmv_selected mode labels bits c’ >> simp[srl_seek_def,srl_open_record] >>
  rewrite_tac[GSYM srl_address_member] >>
  metis_tac[INDEX_OF_eq_NONE,option_CASES,NOT_SOME_NONE]
QED

Theorem srl_seek_ordinal:
  let ts = srl_addresses dict (pcmv_local labels c rows)
  in srl_seek dict t (pcmv_record mode labels bits rows c) = SOME (SOME i) <=>
     pcmv_selected mode labels bits c /\ i < LENGTH ts /\ EL i ts = t /\
     (!j. j < i ==> EL j ts <> t)
Proof Cases_on ‘pcmv_selected mode labels bits c’ >>
  simp[srl_seek_def,srl_open_record,LET_THM,INDEX_OF_eq_SOME,Once EQ_SYM_EQ]
QED

(* Rank in the basis fiber counts every earlier admissible occurrence, even
   if two occurrences carry the same address. The ordinal indexes all rows. *)
Triviality srl_choice_lower:
  !ts offset k t. MEM (k,t) (srl_choices basis seed offset ts) ==> offset <= k
Proof Induct >> simp[srl_choices_def] >> rpt gen_tac >>
  Cases_on ‘basis h = seed’ >> simp[] >> strip_tac >> gvs[] >>
  res_tac >> decide_tac
QED
Triviality srl_choice_after:
  oEL j (srl_choices basis seed (SUC offset) ts) <> SOME (offset,t)
Proof
  strip_tac >>
  ‘MEM (offset,t) (srl_choices basis seed (SUC offset) ts)’
    by metis_tac[oEL_EQ_EL,MEM_EL] >>
  imp_res_tac srl_choice_lower >> decide_tac
QED

Theorem srl_choice_rank:
  !ts offset i j t. oEL j (srl_choices basis seed offset ts) = SOME (offset+i,t) <=>
    i < LENGTH ts /\ EL i ts = t /\ basis t = seed /\
    j = LENGTH (FILTER (λu. basis u = seed) (TAKE i ts))
Proof
  Induct >> simp[srl_choices_def,oEL_def] >> rpt gen_tac >>
  Cases_on ‘i’
  >- (Cases_on ‘j’ >> Cases_on ‘basis h = seed’ >>
      simp[srl_choices_def,oEL_def,srl_choice_after] >> metis_tac[]) >>
  first_x_assum (qspecl_then [‘SUC offset’,‘n’] mp_tac) >>
  Cases_on ‘j’ >> Cases_on ‘basis h = seed’ >>
  simp[srl_choices_def,oEL_def,ADD_CLAUSES] >> metis_tac[LENGTH_NIL]
QED

Theorem srl_reroute_ordinal:
  let ts = srl_addresses dict (pcmv_local labels c rows)
  in srl_reroute dict basis seed j (pcmv_record mode labels bits rows c) = SOME (SOME (i,t)) <=>
    pcmv_selected mode labels bits c /\ i < LENGTH ts /\ EL i ts = t /\ basis t = seed /\
    j = LENGTH (FILTER (λu. basis u = seed) (TAKE i ts))
Proof
  Cases_on ‘pcmv_selected mode labels bits c’ >> simp[srl_reroute_def,srl_open_record,LET_THM] >>
  mp_tac (Q.SPECL [‘srl_addresses dict (pcmv_local labels c rows)’,‘0’,‘i’,‘j’,‘t’] srl_choice_rank) >>
  simp[] >> metis_tac[]
QED

Theorem srl_basis_at:
  let ts = srl_addresses dict (pcmv_local labels c rows)
  in srl_basis dict basis i (pcmv_record mode labels bits rows c) = SOME (SOME seed) <=>
    pcmv_selected mode labels bits c /\ i < LENGTH ts /\ basis (EL i ts) = seed
Proof simp[srl_basis_def,srl_open_record,LET_THM] >> rw[oEL_THM] >> metis_tac[]
QED

(* A change of sort order or dictionary numbering is harmless for survival
   whenever it preserves these decoded rows. The returned ordinal may move. *)
Theorem srl_renumber_or_reorder:
  set (srl_decode d1 rs1) = set (srl_decode d2 rs2) ==>
  ((?i. srl_seek d1 t (pcmv_record m ls bs rs1 c) = SOME (SOME i)) <=>
   (?j. srl_seek d2 t (pcmv_record m ls bs rs2 c) = SOME (SOME j)))
Proof simp[srl_seek_survival] >> metis_tac[]
QED

(* A structural provenance model for a finite interning table: payloads
   distinguish paid observations, paths are ordered world/port addresses.
   Other newly supplied rows may independently contain the old token. *)
Definition srl_carry_def:
  srl_carry image hops (x,b,source,trail) = (image x,b,source,trail ++ hops)
End
Theorem srl_transport_exact:
  set (srl_decode dict rows) = set (extra ++ MAP (srl_carry image hops) prior) ==>
  ((?i. srl_seek dict (paid,path) (pcmv_record mode labels bits rows c) = SOME (SOME i)) <=>
   pcmv_selected mode labels bits c /\
    ((?x b. MEM (x,b,paid,path) extra /\ pcp_label labels x = c) \/
     (?x b earlier. MEM (x,b,paid,earlier) prior /\
                    pcp_label labels (image x) = c /\ earlier ++ hops = path)))
Proof
  simp[EXTENSION,srl_seek_survival,MEM_MAP,EXISTS_PROD,srl_carry_def] >> metis_tac[]
QED

Theorem srl_nonempty_itinerary:
  hops <> [] ==> srl_carry image hops (x,b,paid,trail) <> (y,b,paid,trail)
Proof simp[srl_carry_def]
QED

(* Recovering the same proof by digest is weaker than recovering a
   particular physical occurrence. These coincide at all ordinals exactly
   when the admitted token list has no repeats. *)
Theorem srl_occurrence_identity:
  ((!i. i < LENGTH ts ==> INDEX_OF (EL i ts) ts = SOME i) <=> ALL_DISTINCT ts) /\
  ((?recover. !i. i < LENGTH ts ==> recover (EL i ts) = SOME i) <=> ALL_DISTINCT ts)
Proof
  conj_tac >> eq_tac
  >- (simp[EL_ALL_DISTINCT_EL_EQ] >> metis_tac[SOME_11])
  >- metis_tac[ALL_DISTINCT_INDEX_OF_EL]
  >- (simp[EL_ALL_DISTINCT_EL_EQ] >> metis_tac[SOME_11]) >>
  strip_tac >> qexists_tac ‘λt. INDEX_OF t ts’ >> simp[ALL_DISTINCT_INDEX_OF_EL]
QED

Theorem srl_repeated_token:
  let rows = [(0,1,0);(1,1,0);(2,1,1)]; dict = [31n;47]; recd = pcmv_record 1 [0;0;0] [1;1;1] rows 0
  in pcmv_valid 1 2 [0;0;0] [1;1;1] rows /\
     srl_seek dict 31 recd = SOME (SOME 0) /\
     srl_reroute dict (λt. 5n) 5 0 recd = SOME (SOME (0,31)) /\
     srl_reroute dict (λt. 5n) 5 1 recd = SOME (SOME (1,31)) /\
     srl_reroute dict (λt. 5n) 5 2 recd = SOME (SOME (2,47)) /\
     srl_reroute dict (λt. 5n) 5 3 recd = SOME NONE
Proof EVAL_TAC
QED

(* The host interns tokens in a sorted vector, the worker grants indices.
   A valid table allows EL and the dictionary projection to commute. *)
Theorem srl_dictionary_map:
  !rows. EVERY (λ(x,b,i). i < LENGTH docs) rows ==>
    srl_addresses (MAP encode docs) rows = MAP encode (srl_addresses docs rows)
Proof
  gen_tac >> simp[srl_addresses_def,srl_decode_def,MAP_MAP_o,MAP_EQ_f,FORALL_PROD,
                  EVERY_MEM,EL_MAP,pcm_origin_def,combinTheory.o_DEF] >> metis_tac[EL_MAP]
QED

(* Full equality on the finite admitted addresses is enough. If the old
   document is missing, it must also be compared against the new addresses. *)
Theorem srl_address_intern:
  EVERY (λu. encode u = encode t <=> u = t) ts ==>
    INDEX_OF (encode t) (MAP encode ts) = INDEX_OF t ts
Proof
  strip_tac >> Cases_on ‘INDEX_OF t ts’
  >- (gvs[INDEX_OF_eq_NONE,MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
  fs[INDEX_OF_eq_SOME] >> simp[INDEX_OF_eq_SOME,EL_MAP] >>
  rpt strip_tac >> fs[EVERY_MEM] >>
  ‘EL j ts = t’ by metis_tac[MEM_EL,LESS_TRANS] >> metis_tac[]
QED

(* Enumeration commutes with interning when the host's token-to-basis
   dictionary agrees on the addresses actually read. Repeats are retained. *)
Theorem srl_basis_dictionary:
  !ts offset. (!t. MEM t ts ==> projected (encode t) = basis t) ==>
    srl_choices projected seed offset (MAP encode ts) =
    MAP (λ(i,t). (i,encode t)) (srl_choices basis seed offset ts)
Proof
  Induct >> simp[srl_choices_def] >> rpt strip_tac >>
  Cases_on ‘basis h = seed’ >> simp[] >> metis_tac[]
QED

Triviality srl_first_basis:
  !ts t. MEM t ts ==> ?u. FIND (λu. basis u = basis t) ts = SOME u /\
                         MEM u ts /\ basis u = basis t
Proof Induct >> simp[FIND_thm] >> rpt gen_tac >> Cases_on ‘basis h = basis t’ >>
  simp[] >> metis_tac[]
QED

(* A resident may silently choose the first available route precisely for
   continuations constant on each admitted basis fiber. The observation next
   can be the entire next suspended request, its argument or a public value. *)
Theorem srl_silent_choice_exact:
  (!t. MEM t ts ==> OPTION_MAP next (FIND (λu. basis u = basis t) ts) = SOME (next t)) <=>
  (!t u. MEM t ts /\ MEM u ts /\ basis t = basis u ==> next t = next u)
Proof
  eq_tac >- (rpt strip_tac >> qpat_x_assum ‘!t. MEM t ts ==> _’
              (fn th => mp_tac (Q.SPEC ‘t’ th) >> mp_tac (Q.SPEC ‘u’ th)) >>
             simp[] >> metis_tac[SOME_11]) >>
  strip_tac >> rpt strip_tac >>
  ‘?u. FIND (λu. basis u = basis t) ts = SOME u /\ MEM u ts /\ basis u = basis t’
    by metis_tac[srl_first_basis] >>
  simp[] >> metis_tac[]
QED

Definition srl_follow_def:
  srl_follow = SOPerform 5 (SOPair SONat SONat) SONat (SOExpr 0 [SOCell 0;SOCell 1])
                 (SOReturn SONat (SOExpr 0 [SOCell 2]))
End
Definition srl_resume_def:
  srl_resume (paid,trail) =
    case REVERSE trail of [] => NONE
    | (world,port)::rest => SOME (so_run [world;port] [] [] srl_follow)
End

Theorem srl_resume_endpoint:
  srl_resume (paid,trail ++ [(world,port)]) =
    SOME (SORequest 5 (SOPair SONat SONat) SONat (npair world port) [world;port] []
            (SOReturn SONat (SOExpr 0 [SOCell 2])))
Proof simp[srl_resume_def,srl_follow_def,REVERSE_APPEND] >> EVAL_TAC >> simp[]
QED

(* Two proof documents bind the same paid source to root 17 in different
   worlds. Both rows carry true. The second row's caller gets a different
   next request if it is replaced by the first compatible candidate. *)
Theorem srl_silent_route_changes_request:
  let a = (9n,[(3n,17n)]); b = (9n,[(4n,17n)]); dict = [a;b];
      recd = pcmv_record 1 [0;0] [1;1] [(0,1,0);(1,1,1)] 0
  in pcmv_valid 1 2 [0;0] [1;1] [(0,1,0);(1,1,1)] /\
     srl_seek dict b recd = SOME (SOME 1) /\
     srl_basis dict FST 1 recd = SOME (SOME 9) /\
     srl_reroute dict FST 9 0 recd = SOME (SOME (0,a)) /\
     srl_reroute dict FST 9 1 recd = SOME (SOME (1,b)) /\
     srl_resume a <> srl_resume b
Proof EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteLookup");
