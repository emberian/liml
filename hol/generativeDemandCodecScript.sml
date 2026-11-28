Theory generativeDemandCodec
Ancestors generativeDemandSyntax list option pair arithmetic

(* BranchWords uses label zero for read-bit. A variable occupies one word
   in a normal field: 7 (datum) + 14 (normal variable) + its slot. *)
Datatype:
  gd_op = GDBegin | GDEnd | GDNext | GDReadBit
End

Definition gd_label_def:
  gd_label GDBegin = [2n] /\ gd_label GDEnd = [3] /\
  gd_label GDNext = [1] /\ gd_label GDReadBit = [4;7;6]
End

Definition gd_head_def:
  gd_head op k p rest = gd_label op ++ 5::(21+k)::6::(21+p)::6::rest
End

Definition gd_write_def:
  gd_write (GDDemand k p r) rest = gd_head GDBegin k p (gd_write r rest) /\
  gd_write (GDFinish k p) rest = gd_head GDEnd k p rest /\
  gd_write (GDFollow k p b) rest = gd_head GDNext k p (gd_write b rest) /\
  gd_write (GDInspect k p l r) rest =
    gd_head GDReadBit k p (gd_write l (gd_write r rest))
End

Definition gd_put_tree_def:
  gd_put_tree t = gd_write t []
End

Theorem gd_write_suffix:
  !t xs ys. gd_write t (xs ++ ys) = gd_write t xs ++ ys
Proof
  Induct >> simp[gd_write_def,gd_head_def,gd_label_def]
QED

Theorem gd_write_append:
  !t rest. gd_write t rest = gd_put_tree t ++ rest
Proof
  rpt gen_tac >> simp[gd_put_tree_def] >>
  metis_tac[gd_write_suffix,APPEND]
QED

Definition gd_get_label_def:
  gd_get_label [] = NONE /\
  gd_get_label (n::words) =
    if n = 2n then SOME (GDBegin,words) else
    if n = 3 then SOME (GDEnd,words) else
    if n = 1 then SOME (GDNext,words) else
    if n = 4 then
      (case words of a::b::rest =>
         if a = 7 /\ b = 6 then SOME (GDReadBit,rest) else NONE
       | _ => NONE)
    else NONE
End

Theorem gd_get_label_exact:
  gd_get_label words = SOME (op,rest) <=> words = gd_label op ++ rest
Proof
  Cases_on `op` >> Cases_on `words` >> simp[gd_get_label_def,gd_label_def] >>
  Cases_on `t` >> simp[] >> TRY (Cases_on `t'`) >> simp[] >>
  rpt (IF_CASES_TAC >> gvs[]) >> simp[CONJ_ASSOC]
QED

Definition gd_get_operand_def:
  gd_get_operand (a::k::b::p::c::rest) =
    (if a = 5n /\ b = 6 /\ c = 6 /\ 21 <= k /\ 21 <= p then
       SOME (k - 21,p - 21,rest)
     else NONE) /\
  gd_get_operand _ = NONE
End

Theorem gd_get_operand_exact:
  !words k p rest. gd_get_operand words = SOME (k,p,rest) <=>
    words = 5::(21+k)::6::(21+p)::6::rest
Proof
  Cases >> simp[gd_get_operand_def] >>
  Cases_on `t` >> simp[gd_get_operand_def] >>
  Cases_on `t'` >> simp[gd_get_operand_def] >>
  Cases_on `t` >> simp[gd_get_operand_def] >>
  Cases_on `t'` >> simp[gd_get_operand_def] >>
  rw[] >> eq_tac >> rw[] >> gvs[] >> decide_tac
QED

Definition gd_get_head_def:
  gd_get_head words =
    case gd_get_label words of NONE => NONE | SOME (op,body) =>
      case gd_get_operand body of NONE => NONE | SOME (k,p,rest) =>
        SOME (op,k,p,rest)
End

Theorem gd_get_head_exact:
  gd_get_head words = SOME (op,k,p,rest) <=> words = gd_head op k p rest
Proof
  simp[gd_get_head_def,AllCaseEqs(),gd_get_label_exact,
       gd_get_operand_exact,gd_head_def] >> metis_tac[]
QED

Theorem gd_get_head_roundtrip:
  gd_get_head (gd_head op k p rest) = SOME (op,k,p,rest)
Proof simp[gd_get_head_exact]
QED

Definition gd_read_def:
  gd_read 0 block words = NONE /\
  gd_read (SUC fuel) block words =
    case gd_get_head words of NONE => NONE | SOME (op,k,p,body) =>
      case op of
        GDBegin =>
          if block then
            OPTION_MAP (λ(t,r). (GDDemand k p t,r)) (gd_read fuel F body)
          else NONE
      | GDEnd => if block then NONE else SOME (GDFinish k p,body)
      | GDNext =>
          if block then NONE else
            OPTION_MAP (λ(t,r). (GDFollow k p t,r)) (gd_read fuel T body)
      | GDReadBit =>
          if block then NONE else
            case gd_read fuel F body of NONE => NONE | SOME (l,tail) =>
              OPTION_MAP (λ(t,r). (GDInspect k p l t,r)) (gd_read fuel F tail)
End

Definition gd_depth_def:
  gd_depth (GDDemand k p r) = SUC (gd_depth r) /\
  gd_depth (GDFinish k p) = 1 /\
  gd_depth (GDFollow k p b) = SUC (gd_depth b) /\
  gd_depth (GDInspect k p l r) = SUC (MAX (gd_depth l) (gd_depth r))
End

Theorem gd_read_sound:
  !fuel block words t rest. gd_read fuel block words = SOME (t,rest) ==>
    gd_authored block t /\ words = gd_write t rest
Proof
  Induct >> simp[gd_read_def] >>
  rw[AllCaseEqs(),optionTheory.OPTION_MAP_EQ_SOME,EXISTS_PROD] >>
  gvs[gd_authored_def,gd_write_def,gd_get_head_exact] >> metis_tac[]
QED

Theorem gd_read_roundtrip:
  !t fuel block rest. gd_authored block t /\ gd_depth t <= fuel ==>
    gd_read fuel block (gd_write t rest) = SOME (t,rest)
Proof
  Induct >> rpt gen_tac >> Cases_on `fuel` >>
  simp[gd_authored_def,gd_depth_def,gd_write_def,gd_read_def,
       gd_get_head_roundtrip] >>
  rw[] >> simp[]
QED

Theorem gd_write_length:
  LENGTH (gd_write t rest) = LENGTH (gd_put_tree t) + LENGTH rest
Proof metis_tac[gd_write_append,LENGTH_APPEND]
QED

Theorem gd_depth_words:
  !t. gd_depth t <= LENGTH (gd_put_tree t)
Proof
  Induct >> PURE_ONCE_REWRITE_TAC [gd_put_tree_def] >>
  PURE_REWRITE_TAC [gd_write_def,gd_head_def,gd_label_def,APPEND] >>
  simp[gd_depth_def,gd_write_length,MAX_DEF] >>
  rw[] >> decide_tac
QED

Theorem gd_read_prefix_exact:
  gd_read (LENGTH words) block words = SOME (t,rest) <=>
    gd_authored block t /\ words = gd_put_tree t ++ rest
Proof
  eq_tac >> strip_tac
  >- (drule gd_read_sound >> simp[gd_write_append]) >>
  `gd_depth t <= LENGTH words` by
    (gvs[] >> mp_tac (Q.SPEC `t` gd_depth_words) >> decide_tac) >>
  drule_all gd_read_roundtrip >> simp[gd_write_append]
QED

Definition gd_get_tree_def:
  gd_get_tree words =
    case gd_read (LENGTH words) T words of
      SOME (t,[]) => SOME t
    | _ => NONE
End

Theorem gd_get_tree_exact:
  gd_get_tree words = SOME t <=> gd_authored_block t /\ words = gd_put_tree t
Proof
  simp[gd_get_tree_def,AllCaseEqs(),gd_authored_block_def,gd_read_prefix_exact]
QED

(* GenerativeBranchWordImage.written identifies this literal with the
   Cubical archival image of the two-turn read-bit router. *)
Theorem gd_branch_word_image:
  gd_get_tree
    [2;5;24;6;23;6;
     4;7;6;5;25;6;21;6;
     3;5;23;6;22;6;
     1;5;25;6;24;6;
     2;5;22;6;21;6;
     3;5;23;6;21;6] =
    SOME (GDDemand 3 2
      (GDInspect 4 0 (GDFinish 2 1)
        (GDFollow 4 3 (GDDemand 1 0 (GDFinish 2 0)))))
Proof
  simp[gd_get_tree_exact,gd_authored_block_def,gd_authored_def,
       gd_put_tree_def,gd_write_def,gd_head_def,gd_label_def]
QED
