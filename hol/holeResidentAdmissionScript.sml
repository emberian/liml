Theory holeResidentAdmission
Ancestors holeDonation holeResident holeObservation holeResidual holeProtocol
  replyProtocolObservation replyProtocol residentCalculus

(* Slot one already contains a ground reply. Its statement must be admitted
   even though the branch guard depends exclusively on slot zero. *)
Definition hpr_held_def:
  hpr_held = hp_compile [] []
    (RPRead RNat (RPRead (RGround (RLit 4) (RLit 8))
      (RPIf (RVar 1) (RLit 0) (RPReturn RNat (RLit 3)) (RPReturn RNat (RLit 9)))))
    [RVar 0;RLit 11]
End

val args = {arity=1,permit=``λw:num list. T``,program=``hpr_held``};
fun examine channel = holeResidentLib.RUN
  {arity= #arity args,program= #program args,permit= #permit args,channel=channel};

val {stage,verdict=blocked,...} = examine ``hpo_admitted []``;
val _ = save_thm ("hpr_held_stage",stage);
val _ = case blocked of
    holeResidentLib.Uniform {observation,proof,...} =>
      if aconv observation ``RPONeeds [(4,8,11)]`` then ignore (save_thm ("hpr_held_block",proof))
      else raise Fail "expected the held field's outstanding evidence"
  | _ => raise Fail "empty cut must force the same demand";

val _ = case #verdict (examine ``hpo_admitted [(4,8,11)]``) of
    holeResidentLib.Ambiguous {proof,...} => ignore (save_thm ("hpr_held_donated",proof))
  | _ => raise Fail "releasing the held field must expose the branch difference";

val _ = case #verdict (holeResidentLib.RUN {arity=1,permit=``λw:num list. F``,
                 program= #program args,channel=``hpo_preview``}) of
    holeResidentLib.Inconsistent proof => ignore (save_thm ("hpr_held_impossible",proof))
  | _ => raise Fail "empty family of completions";

(* The cut-robust operation finds the latent difference without being told
   which statement to donate. *)
val _ = case #stability (holeResidentLib.FUTURE
  {arity=1,program= #program args,permit= #permit args,base=``[]:(num#num#num) list``}) of
    holeResidentLib.Distinguished {gift,proof,least,...} =>
      if aconv gift ``[(4n,8n,11n)]`` then
        (ignore (save_thm ("hpr_held_separating_donation",proof));
         ignore (save_thm ("hpr_held_least_donation",least)))
      else raise Fail "expected the unique missing statement"
  | _ => raise Fail "an evidence extension should separate 0 from 1";

val _ = case #stability (holeResidentLib.FUTURE
  {arity=1,program= #program args,permit=``λw:num list. HD w > 0``,base=``[]:(num#num#num) list``}) of
    holeResidentLib.Stable {proof,...} => ignore (save_thm ("hpr_held_stable_after_each_donation",proof))
  | _ => raise Fail "positive fillings all select the second branch";
