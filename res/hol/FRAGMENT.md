# The fragment of HOL that `res/derive` renders

`res/derive` reads `Datatype:`, `Type` and `Definition` blocks at column 0 and prints each as the CakeML
declaration with the same clauses in the same order. Theorems, proofs, `Termination` blocks and ML glue
are skipped. Anything outside the fragment is an error with file and line; it never guesses. The fragment
is chosen so that the CakeML translator also accepts it: first order or simply higher order, total, no
sets, no quantifiers, no `ARB`.

## What is accepted

| HOL | CakeML |
|---|---|
| `Datatype: t = C a b \| D ; u = ... End` (several types separated by `;` are mutually recursive) | `datatype t = C a b \| D and u = ...` (constructors take several arguments on both sides) |
| `Datatype: r = <\| f : ty ; g : ty \|> End` | `datatype r = Mk_r ty ty`, `r_f`, `r_f_set`, `r_g`, `r_g_set`. Field names must be unique across all records |
| `Type n = “:ty”` | `type n = ty` |
| `num`, `int` | `int` (a num is never negative: there is no infix minus) |
| `mlstring`, `«abc»` | `string`, `"abc"` |
| `char`, `#"a"`, `ORD`, `CHR` | `char`, `Char.ord`, `Char.chr (n mod 256)` |
| `a # b`, `(a, b)`; a triple is a nested pair on both sides | `(a * b)` |
| `'a list`, `[a; b]`, `::`, `++` | lists, `@` |
| `'a option`, `SOME`, `NONE`, `T`, `F` | `Some`, `None`, `True`, `False` |
| `if`, `let x = e in`, `let (a, b) = e in`, `case e of p => .. \| ..`, `λx. e`, `λ(a, b). e` | the same; a `let` with a pattern is a `case` |
| `∧ ∨ ¬ = ≠ < ≤ > ≥ + * DIV MOD` | `andalso orelse not = <> < <= > >= + * div mod` |
| `r.f`, `r with f := e`, `r with <\| f := e; g := e \|>`, `<\| f := e; ... \|>` (every field) | accessor and setter calls, `Mk_r` |
| `(e : ty)` | `e` |
| Several clauses: `(f [] = a) ∧ (f (x::xs) = b)`, patterns nested as deep as you like, tuple patterns in heads | `fun f a0 = case a0 of [] => a \| x :: xs => b` |
| Clauses on `0` and `SUC k` in an argument position (the other clauses must have `0`, `SUC _` or `_` there) | a case on `h_natcase`: this is how bounded recursion is written |
| Mutual recursion in one `Definition` | `fun .. and ..` |
| An upper-case constant that is not a constructor (`MAP`, `FILTER`, `FOLDL`, `FOLDR`, `LENGTH`, `REVERSE`, `FLAT`, `EXISTS`, `EVERY`, `MEM`, `ALOOKUP`, `TAKE`, `DROP`, `NULL`, `SNOC`, `FST`, `SND`, `SUC`, `MAX`, `MIN`, `OPTION_MAP`, `IS_SOME`) | `h_MAP` ...: defined in `res/derive/prelude.cml`. A constant not in the prelude is an unbound name when the release compiler runs |
| `strlen strsub substring concat strcat implode explode` (mlstring) | the prelude's |

Higher-order arguments and lambdas are fine (`MAP (λx. x + 1) l`).

## What is not, and what to write instead

- **Infix minus.** `nsub a b` on num (truncating), `isub a b` on int. Also `idiv imod ilt ile n2i i2n`
  and `band bor bxor shl shr` on num. These are HOL definitions in `resBaseScript.sml` whose bodies use
  operators outside the fragment (`-`, `/`, `%`, `&`, `Num`, word operations); the derived program takes
  them from the prelude. Use them; do not redefine them. Negative literal: `isub 0 5`.
- **A clause that is a single equation with a conjunction on the right** (`f x = a ∧ b`): HOL reads this
  as two conjuncts. Write `f x ⇔ a ∧ b`. The tool refuses the ambiguous form.
- **HOL `string` (char list).** Use `mlstring` for text and `char list` where you match on characters;
  `explode`/`implode` convert.
- **Numeral or string patterns** other than `0`/`SUC`: use `if x = 3 then ..`.
- **`¬a = b`**: write `a ≠ b`. Parenthesise a `case`, `if` or `let` that is not the last thing in its
  context, and every clause of a definition with several clauses.
- **Names**: variables and functions start with a lower-case letter; avoid SML keywords (`val`, `end`,
  `op`, `ref`, `type`, ...; the tool appends `_` to the ones it knows) and CakeML's top-level `print`.
- **Specification-only definitions** (quantifiers, sets, relations) go in a separate theory file that is
  not given to the tool (for Res: `res*ProofScript.sml`).

## Library functions for Res programs (`prim f (...)`)

A prim is a derived HOL function on Res values. The value type is `rv` (`resSyntaxScript.sml`):
`VInt int | VStr mlstring | VCon mlstring (rv list) | VTup (rv list) | VRec ((mlstring # rv) list) | ...`;
a Res list is `VCon «Cons» [VTup [h; t]]` / `VCon «Nil» []`, a bool `VCon «True» []`, unit `VTup []`.
A theory that adds prims defines one function

    ext_prim : mlstring -> rv list -> rv option        (NONE: not mine, or the arguments are not values I take)
    ext_prim_ty : mlstring -> mlstring option           (the Res type as text: «(int * int) -> str»)

and converts between `rv` and its own types by hand (there is no marshalling). The Makefile variable
`EXTSRC` lists the theory files; they are derived after `resCodecScript.sml` and before the machine.
