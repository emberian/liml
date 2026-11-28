Theory observationPlanNodeCodec
Ancestors
  observationPlanCheck interactionResidentParts list option pair arithmetic

(* A leaf carries a counted vector of local ranks. A question has three
   fixed-width fields, in column, false-successor, true-successor order. *)
Definition opp_put_node_def:
  opp_put_node (OPLeaf ranks) = 0 :: iwr_list iwr_word ranks /\
  opp_put_node (OPAsk col no yes) = [1; col; no; yes]
End

Definition opp_get_node_def:
  opp_get_node [] = NONE /\
  opp_get_node (tag::xs) =
    if tag = 0 then
      case ird_list ird_word xs of
        NONE => NONE | SOME (ranks,rest) => SOME (OPLeaf ranks,rest)
    else if tag = 1 then
      case xs of col::no::yes::rest => SOME (OPAsk col no yes,rest) | _ => NONE
    else NONE
End

Theorem opp_node_exact:
  ird_exact opp_get_node opp_put_node
Proof
  simp[ird_exact_def] >> Cases >> Cases >>
  simp[opp_get_node_def,opp_put_node_def,AllCaseEqs(),EXISTS_PROD,
       REWRITE_RULE [ird_exact_def] (MATCH_MP ird_list_exact ird_word_exact)] >>
  Cases_on `h = 1` >> gvs[]
QED

Definition opp_put_nodes_def:
  opp_put_nodes nodes = iwr_list opp_put_node nodes
End

Definition opp_get_nodes_def:
  opp_get_nodes ws = ird_list opp_get_node ws
End

Theorem opp_nodes_exact:
  ird_exact opp_get_nodes opp_put_nodes
Proof
  simp[ird_exact_def,opp_get_nodes_def,opp_put_nodes_def,
       REWRITE_RULE [ird_exact_def] (MATCH_MP ird_list_exact opp_node_exact)]
QED
