#!/usr/bin/env python3
"""Hand transcription of vat_prog (deep/hol/vat/vatProgScript.sml) as CakeML
s-expression input.  Used only to cross-check the HOL export: vat.sexp is the
kernel-evaluated one, and `make check-sexp` requires the two to be equal."""
def L(*xs): return "(" + " ".join(xs) + ")" if xs else "nil"
def V(x): return L("Var", L("Short", f'"{x}"'))
def N(i): return L("Lit", str(i))
def W(w): return L("Lit", L("word8", str(w)))
def S(s): return L("Lit", f'"{s}"')
def App(op, *es): return L("App", op, L(*es))
def Let(n, a, b): return L("Let", "NONE" if n is None else L("SOME", f'"{n}"'), a, b)
def Seq(a, b): return Let(None, a, b)
def Call(f, x): return App("Opapp", f, x)
def If(a, b, c): return L("If", a, b, c)
def Fun(x, e): return L("Fun", f'"{x}"', e)
def FFI(n): return f'(FFI . "{n}")'
UNIT = L("Con", "NONE", "nil")
LOC = "(unk unk)"
def Dlet(x, e): return L("Dlet", LOC, f'"{x}"', e)
ADD8, XOR8 = "(Arith Add . Word8T)", "(Arith Xor . Word8T)"
ADDI, DIVI, I2W = "(Arith Add . IntT)", "(Arith Div . IntT)", "(FromTo IntT . Word8T)"

input_body = Seq(App(FFI("jget"), S(""), V("buf")),
  If(App("Equality", App("Aw8sub", V("buf"), N(0)), W(1)), UNIT,
     Seq(App(FFI("recv"), S(""), V("buf")),
     Seq(App("Aw8update", V("buf"), N(0), W(1)),
         App(FFI("jput"), App("CopyAw8Str", V("buf"), N(0), N(64)), V("nil"))))))
def upd(i, e): return App("Aw8update", V("out"), N(i), e)
show_body = Seq(upd(0, App(I2W, V("n"))),
  Seq(upd(1, App(I2W, App(DIVI, V("n"), N(256)))),
  Seq(upd(4, Call(V("st"), W(0))), Seq(upd(5, Call(V("st"), W(1))),
  Seq(upd(6, Call(V("st"), W(2))), Seq(upd(7, Call(V("st"), W(3))),
      App(FFI("emit"), App("CopyAw8Str", V("out"), N(0), N(8)), V("nil"))))))))
loop_body = Seq(Call(V("input"), UNIT),
  Let("opc", App("Aw8sub", V("buf"), N(1)),
  Let("arg", App("Aw8sub", V("buf"), N(2)),
  Let("st2",
    If(App("Equality", V("opc"), W(43)), Fun("x", App(ADD8, Call(V("st"), V("x")), V("arg"))),
    If(App("Equality", V("opc"), W(94)), Fun("x", App(XOR8, Call(V("st"), V("x")), V("arg"))),
    If(App("Equality", V("opc"), W(64)), Fun("x", Call(V("st"), Call(V("st"), V("x")))),
       V("st")))),
    Seq(Call(Call(V("show"), V("st2")), V("n")),
        Call(Call(V("loop"), V("st2")), App(ADDI, V("n"), N(1))))))))
decs = [
  Dlet("buf", App("Aw8alloc", N(64), W(0))),
  Dlet("nil", App("Aw8alloc", N(0), W(0))),
  Dlet("input", Fun("u", input_body)),
  Dlet("out", App("Aw8alloc", N(8), W(0))),
  Dlet("show", Fun("st", Fun("n", show_body))),
  L("Dletrec", LOC, L(L(f'"loop" "st" ' + Fun("n", loop_body)[1:-1]))),
  L("Dlet", LOC, L("Pcon", "NONE", "nil"), Call(Call(V("loop"), Fun("x", V("x"))), N(0))),
]
print(L(*decs), end="")
