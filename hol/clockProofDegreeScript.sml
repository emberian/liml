Theory clockProofDegree
Ancestors circleTransport integer arithmetic
Libs Cooper

(* The operand is an independently received signed winding. At an arbitrary
   based type these constructors act by identity, reflexivity, reversal
   and concatenation of loops, respectively. *)
Datatype:
  cpt_program = CPTIncoming | CPTStay | CPTReverse cpt_program
              | CPTThen cpt_program cpt_program
End

Definition cpt_degree_def:
  cpt_degree CPTIncoming = CPos 1 /\
  cpt_degree CPTStay = CPos 0 /\
  cpt_degree (CPTReverse p) = ct_neg (cpt_degree p) /\
  cpt_degree (CPTThen p q) = ct_add (cpt_degree p) (cpt_degree q)
End

Definition cpt_apply_def:
  cpt_apply CPTIncoming k = k /\
  cpt_apply CPTStay k = CPos 0 /\
  cpt_apply (CPTReverse p) k = ct_neg (cpt_apply p k) /\
  cpt_apply (CPTThen p q) k = ct_add (cpt_apply p k) (cpt_apply q k)
End

Definition cpt_feed_def:
  cpt_feed f CPTIncoming = f /\
  cpt_feed f CPTStay = CPTStay /\
  cpt_feed f (CPTReverse p) = CPTReverse (cpt_feed f p) /\
  cpt_feed f (CPTThen p q) = CPTThen (cpt_feed f p) (cpt_feed f q)
End

Theorem cpt_scale:
  !p k. ct_value (cpt_apply p k) = ct_value (cpt_degree p) * ct_value k
Proof
  Induct >> simp[cpt_degree_def,cpt_apply_def,ct_value_def,ct_neg_value,
                 ct_add_value,INT_RDISTRIB,INT_LDISTRIB,INT_NEG_LMUL]
QED

Theorem cpt_composition:
  !g f k. cpt_apply (cpt_feed f g) k = cpt_apply g (cpt_apply f k)
Proof Induct >> simp[cpt_feed_def,cpt_apply_def]
QED

Theorem cpt_unit_input:
  cpt_apply p (CPos 1) = cpt_degree p
Proof simp[GSYM ct_value_injective,cpt_scale,ct_value_def]
QED

Theorem cpt_composed_degree:
  ct_value (cpt_degree (cpt_feed f g)) = ct_value (cpt_degree g) * ct_value (cpt_degree f)
Proof metis_tac[cpt_unit_input,cpt_composition,cpt_scale]
QED

Theorem cpt_complete:
  (!k. cpt_apply p k = cpt_apply q k) <=> cpt_degree p = cpt_degree q
Proof metis_tac[cpt_scale,ct_value_injective,cpt_unit_input]
QED

(* Public integer fields occupy one natural word, with even positive and
   odd negative constructors, including the unique encoding 0 for zero. *)
Definition cpt_zig_def:
  cpt_zig (CPos n) = 2*n /\ cpt_zig (CNeg n) = 2*n+1
End

Definition cpt_unzig_def:
  cpt_unzig k = if k MOD 2 = 0 then CPos (k DIV 2) else CNeg (k DIV 2)
End

Theorem cpt_unzig_zig[simp]:
  cpt_unzig (cpt_zig k) = k
Proof Cases_on `k` >> simp[cpt_zig_def,cpt_unzig_def]
QED

Theorem cpt_zig_unzig[simp]:
  cpt_zig (cpt_unzig k) = k
Proof
  `k MOD 2 < 2` by simp[] >>
  mp_tac (Q.SPEC `k` (MATCH_MP DIVISION (DECIDE “0 < 2n”))) >>
  Cases_on `k MOD 2 = 0` >> simp[cpt_zig_def,cpt_unzig_def] >> decide_tac
QED

Definition cpt_parity_def:
  cpt_parity (CPos n) = n MOD 2 /\ cpt_parity (CNeg n) = SUC n MOD 2
End

Theorem cpt_parity_value:
  &(cpt_parity z) = (ct_value z % 2 : int)
Proof
  Cases_on `z` >> simp[cpt_parity_def,ct_value_def] >>
  `!x:int. -x % 2 = x % 2` by
    (gen_tac >> `x*2 + -x = x` by Cooper.COOPER_TAC >>
     `(2:int) <> 0` by simp[] >> metis_tac[INT_MOD_ADD_MULTIPLES]) >>
  simp[]
QED
