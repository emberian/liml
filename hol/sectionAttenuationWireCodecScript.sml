Theory sectionAttenuationWireCodec
Ancestors sectionAttenuation sectionViewInstallWire sectionViewWire interactionResidentParts
          list option pair arithmetic

(* The public child index precedes its parent selector. The two labels
   describe what the attenuation expects and what it may disclose. *)
Definition saw_get_hop_def:
  saw_get_hop ((fresh:num)::old::expected::label::rest) =
    SOME (SATAHop fresh old expected label,rest) /\
  saw_get_hop _ = NONE
End
Definition saw_put_hop_def:
  saw_put_hop (SATAHop fresh old expected label) = [fresh;old;expected;label]
End
Theorem saw_hop_exact:
  ird_exact saw_get_hop saw_put_hop
Proof
  simp[ird_exact_def] >> rpt gen_tac >> Cases_on `v` >> simp[saw_put_hop_def] >>
  Cases_on `xs` >> simp[saw_get_hop_def] >> Cases_on `t` >> simp[saw_get_hop_def] >>
  Cases_on `t'` >> simp[saw_get_hop_def] >> Cases_on `t` >> simp[saw_get_hop_def,CONJ_ASSOC]
QED

Definition saw_get_rule_def:
  saw_get_rule xs =
    case ird_pair ird_word (ird_pair ird_word
           (ird_pair svi_get_bit (ird_pair svi_get_origin (ird_list saw_get_hop)))) xs of
      NONE => NONE
    | SOME ((fresh,old,read,origin,hops),rest) =>
        SOME (SATARule fresh old read origin hops,rest)
End
Definition saw_put_rule_def:
  saw_put_rule (SATARule fresh old read origin hops) =
    iwr_pair iwr_word (iwr_pair iwr_word
      (iwr_pair svi_put_bit (iwr_pair svi_put_origin (iwr_list saw_put_hop))))
      (fresh,old,read,origin,hops)
End

val pairExact = fn l => fn r => MATCH_MP ird_pair_exact (CONJ l r);
val ruleParts = pairExact ird_word_exact (pairExact ird_word_exact
    (pairExact svi_bit_exact (pairExact svi_origin_exact (MATCH_MP ird_list_exact saw_hop_exact))));

Theorem saw_rule_exact:
  ird_exact saw_get_rule saw_put_rule
Proof
  simp[ird_exact_def] >> rpt gen_tac >> Cases_on `v` >>
  simp[saw_get_rule_def,saw_put_rule_def,AllCaseEqs(),EXISTS_PROD,
       REWRITE_RULE [ird_exact_def] ruleParts]
QED

(* Method IDs, parent rows, rules and each rule's hops keep their declared
   order. Authorization is applied to the decoded value by the service. *)
Definition saw_get_body_def:
  saw_get_body = ird_pair (ird_list ird_word) (ird_pair svw_get_rows (ird_list saw_get_rule))
End
Definition saw_put_body_def:
  saw_put_body = iwr_pair (iwr_list iwr_word) (iwr_pair svw_put_rows (iwr_list saw_put_rule))
End

Theorem saw_body_exact:
  ird_exact saw_get_body saw_put_body
Proof
  rewrite_tac[saw_get_body_def,saw_put_body_def] >>
  rpt (irule ird_pair_exact >> conj_tac ORELSE irule ird_list_exact) >>
  simp[ird_word_exact,svw_rows_exact,saw_rule_exact]
QED
