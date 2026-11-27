load "OpenTheoryReader";
open HolKernel OpenTheoryReader;

val reader : reader = {
  define_tyop = fn _ => raise Fail "article requested a type definition",
  define_const = fn _ => raise Fail "article requested a constant definition",
  axiom = fn _ => fn _ => raise Fail "article requested an axiom",
  const_name = fn ([], "=") => {Thy="min", Name="="}
                | _ => raise Fail "unexpected constant",
  tyop_name = fn ([], "->") => {Thy="min", Tyop="fun"}
               | ([], "bool") => {Thy="min", Tyop="bool"}
               | _ => raise Fail "unexpected type constructor"
};

val path = valOf (OS.Process.getEnv "REINDEX_ARTICLE");
val [th] = Net.listItems (read_article path reader);
val expected = ``(\(P :'a -> bool) (r :'b -> 'a) (s :'c -> 'b) x.
                     (\y. P (r y)) (s x)) = (\P r s x. P (r (s x)))``;

(* Matching in both directions allows renaming the type parameters. *)
val _ = if null (hyp th) andalso can (Term.match_term expected) (concl th)
           andalso can (Term.match_term (concl th)) expected then ()
        else raise Fail "unexpected exported sequent";
val _ = print ("HOL4 REPLAY " ^ Parse.thm_to_string th ^ "\n");
