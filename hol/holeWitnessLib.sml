structure holeWitnessLib :> holeWitnessLib =
struct

open HolKernel Parse boolLib bossLib

datatype verdict =
    Empty of thm
  | Forced of {word : term, value : term, proof : thm}
  | Split of {left : term, right : term, proof : thm}

val nat = numSyntax.num
val wordTy = listSyntax.mk_list_type nat
fun word xs = listSyntax.mk_list (xs,nat)
fun numeral (i : IntInf.int) = numSyntax.mk_numeral (Arbnum.fromString (IntInf.toString i))

fun fail msg = raise mk_HOL_ERR "holeWitnessLib" "CLASSIFY" msg

(* Normalize object syntax and distribute conditionals before passing the
   remaining closed arithmetic sentence to the kernel-producing decision
   procedure. An inconclusive reduction propagates as an error. *)
fun decide tm =
  let
    val reduce = EVAL THENC SIMP_CONV (srw_ss() ++ boolSimps.LIFT_COND_ss ++
                    boolSimps.COND_elim_ss) []
    val th = REPEATC (CHANGED_CONV reduce) tm
    val residual = rhs (concl th)
  in
    if aconv residual T orelse aconv residual F then th
    else let val result = TRANS th (Cooper.COOPER_CONV residual)
             val answer = rhs (concl result)
         in if aconv answer T orelse aconv answer F then result
            else fail "residual formula is outside the supported arithmetic fragment"
         end
  end

fun yes tm = aconv (rhs (concl (decide tm))) T

(* Prove the finite ARITY expansion. Each coordinate is an unrestricted
   natural. The theorem is used only to close universal list certificates. *)
fun shape n =
  let
    val w = mk_var ("word",wordTy)
    fun make k coordinates =
      mk_forall (w,mk_eq (mk_eq (listSyntax.mk_length w,numeral (IntInf.fromInt k)),
                          list_mk_exists (coordinates,mk_eq (w,word coordinates))))
    fun extend 0 = ([],prove (make 0 [],simp[]))
      | extend k =
          let val (tail,ih) = extend (k-1)
              val xs = mk_var ("field" ^ Int.toString k,nat) :: tail
              val suc = numLib.num_CONV (numeral (IntInf.fromInt k))
              val result = prove (make k xs,
                PURE_REWRITE_TAC [suc,listTheory.LENGTH_CONS,ih] >>
                simp[PULL_EXISTS] >> metis_tac[])
          in (xs,result) end
  in extend n end

(* Pick the least feasible natural for each coordinate. All remaining
   fields stay existential during every query, including correlated ones.
   A prior satisfiability proof ensures exponential search reaches a bound. *)
fun model pred variables =
  let
    fun choose fixed [] = word (rev fixed)
      | choose fixed (remaining as x::rest) =
          let val complete = rev fixed @ remaining
              fun bounded k =
                yes (list_mk_exists (remaining,
                  mk_conj (numSyntax.mk_leq (x,numeral k),pred complete)))
              fun double k = if bounded k then k else double (2*k)
              fun bisect lo hi =
                if hi-lo <= 1 then hi
                else let val mid = (lo+hi) div 2
                     in if bounded mid then bisect lo mid else bisect mid hi end
              val least = if bounded 0 then 0 else bisect 0 (double 1)
          in choose (numeral least::fixed) rest end
  in choose [] variables end

fun CLASSIFY (n,allowed,observe) =
  let
    val _ = if n >= 0 then () else fail "negative arity"
    val _ = if null (free_vars allowed) andalso null (free_vars observe) then ()
            else fail "allowed and observation must be closed"
    val _ = if type_of allowed = (wordTy --> bool) andalso
               fst (dom_rng (type_of observe)) = wordTy then ()
            else fail "expected num list -> bool and num list -> observation"
    val (coords,shapeThm) = shape n
    val nt = numeral (IntInf.fromInt n)
    val w = mk_var ("word",wordTy)
    fun permit v = mk_comb (allowed,v)
    fun view v = mk_comb (observe,v)
    fun lengthOK v = mk_eq (listSyntax.mk_length v,nt)
    fun valid v = mk_conj (lengthOK v,permit v)
    fun universal condition =
      mk_forall (w,mk_imp (lengthOK w,condition w))
    fun allProof tm =
      prove (tm,GEN_TAC >> PURE_REWRITE_TAC [shapeThm] >>
             strip_tac >> gvs[] >> CONV_TAC decide)
    fun allowedWord xs = permit (word xs)
    fun exists pred = yes (list_mk_exists (coords,pred coords))
    fun ground tm = EQT_ELIM (decide tm)
  in
    if not (exists allowedWord) then
      Empty (allProof (universal (mk_neg o permit)))
    else
      let val left = model allowedWord coords
          val value = rhs (concl (EVAL (view left)))
          fun differs xs = mk_conj (allowedWord xs,mk_neg (mk_eq (view (word xs),value)))
      in
        if exists differs then
          let val right = model differs coords
              val cert = ground (list_mk_conj
                [valid left,valid right,mk_neg (mk_eq (view left,view right))])
          in Split {left=left,right=right,proof=cert} end
        else
          let val hit = ground (mk_conj (valid left,mk_eq (view left,value)))
              val same = allProof (universal (fn x => mk_imp (permit x,mk_eq (view x,value))))
          in Forced {word=left,value=value,proof=CONJ hit same} end
      end
  end

end
