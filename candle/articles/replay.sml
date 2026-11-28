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
fun same_statement x y = can (Term.match_term x) y andalso can (Term.match_term y) x;
val _ = case OS.Process.getEnv "ARTICLE_CLAIM" of
  SOME "residual" => let
    val whole = ``((u:'s) = v) = ((fresh:'s -> 'f) u = fresh v)``
    val carry = ``(old:'s -> 'o) u = old v``
    val cover = ``(\h:'s. (join:'o -> 'f -> 's) (old h) (fresh h)) = (\h. h)``
    fun pin premises = boolSyntax.list_mk_imp (premises,whole)
    val actual = boolSyntax.list_mk_imp (hyp th,concl th)
  in if List.exists (same_statement actual) [pin [carry,cover],pin [cover,carry]]
     then () else raise Fail "wrong residual conclusion or reconstruction premises" end
| _ => let val expected = ``(\(P :'a -> bool) (r :'b -> 'a) (s :'c -> 'b) x.
                     (\y. P (r y)) (s x)) = (\P r s x. P (r (s x)))``
       in if null (hyp th) andalso same_statement expected (concl th)
          then () else raise Fail "unexpected exported sequent" end;
val _ = print ("HOL4 REPLAY " ^ Parse.thm_to_string th ^ "\n");
