// res-derive: render the HOL4 definitions of res/hol/*.sml as CakeML source.
//
// The HOL scripts are the single source of truth for the resident language
// machine.  This tool reads their `Datatype:`, `Type` and `Definition` blocks
// (nothing else: theorems, proofs and ML glue are skipped) and prints each
// one as the CakeML declaration with the same clauses, in the same order.
// It decides nothing: one HOL construct has one rendering (FRAGMENT.md lists
// them), and anything outside the fragment is an error, not a guess.
//
//   res-derive OUT.cml PRELUDE.cml FILE.sml...
//
// The correspondence it assumes for HOL constants (MAP, strlen, nsub, ...) is
// the prelude file, which plays the part of the translator's std_prelude.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Id(String),
    Num(String),
    Chr(String),
    Str(String),
    TyVar(String),
    Sym(&'static str),
    FieldDot,
    Eof,
}

const SYMS: &[(&str, &str)] = &[
    ("<=>", "<=>"), ("⇔", "<=>"), ("=>", "=>"), ("==>", "==>"), ("⇒", "==>"),
    ("<|", "<|"), ("|>", "|>"), (":=", ":="), ("::", "::"), ("++", "++"),
    ("->", "->"), ("≤", "<="), ("<=", "<="), ("≥", ">="), (">=", ">="),
    ("≠", "<>"), ("<>", "<>"), ("∧", "/\\"), ("/\\", "/\\"), ("∨", "\\/"),
    ("\\/", "\\/"), ("¬", "~"), ("~", "~"), ("λ", "\\"), ("\\", "\\"),
    ("(", "("), (")", ")"), ("[", "["), ("]", "]"), (";", ";"), (",", ","),
    ("|", "|"), ("=", "="), ("+", "+"), ("-", "-"), ("*", "*"), ("<", "<"),
    (">", ">"), (".", "."), (":", ":"), ("#", "#"), ("“", "“"), ("”", "”"),
];

fn lex(src: &str, file: &str, line0: usize) -> Vec<(Tok, usize)> {
    let cs: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut line = line0;
    let mut out = Vec::new();
    let die = |line: usize, m: &str| -> ! {
        eprintln!("{}:{}: lexical error: {}", file, line, m);
        std::process::exit(1)
    };
    let mut prev_tight = false; // previous token ended exactly at i
    while i < cs.len() {
        let c = cs[i];
        if c == '\n' { line += 1; i += 1; prev_tight = false; continue; }
        if c.is_whitespace() { i += 1; prev_tight = false; continue; }
        if c == '(' && i + 1 < cs.len() && cs[i + 1] == '*' {
            let mut depth = 1; i += 2;
            while i < cs.len() && depth > 0 {
                if cs[i] == '\n' { line += 1; }
                if cs[i] == '(' && i + 1 < cs.len() && cs[i + 1] == '*' { depth += 1; i += 2; continue; }
                if cs[i] == '*' && i + 1 < cs.len() && cs[i + 1] == ')' { depth -= 1; i += 2; continue; }
                i += 1;
            }
            prev_tight = false;
            continue;
        }
        if c == '«' {
            let mut s = String::new(); i += 1;
            while i < cs.len() && cs[i] != '»' { s.push(cs[i]); i += 1; }
            i += 1; out.push((Tok::Str(s), line)); prev_tight = true; continue;
        }
        if c == '"' {
            let mut s = String::new(); i += 1;
            while i < cs.len() && cs[i] != '"' {
                if cs[i] == '\\' { s.push(cs[i]); i += 1; }
                s.push(cs[i]); i += 1;
            }
            i += 1; out.push((Tok::Str(s), line)); prev_tight = true; continue;
        }
        if c == '#' && i + 1 < cs.len() && cs[i + 1] == '"' {
            let mut s = String::new(); i += 2;
            while i < cs.len() && cs[i] != '"' {
                if cs[i] == '\\' { s.push(cs[i]); i += 1; }
                s.push(cs[i]); i += 1;
            }
            i += 1; out.push((Tok::Chr(s), line)); prev_tight = true; continue;
        }
        if c == '\'' {
            let mut s = String::from("'"); i += 1;
            while i < cs.len() && (cs[i].is_alphanumeric() || cs[i] == '_') { s.push(cs[i]); i += 1; }
            out.push((Tok::TyVar(s), line)); prev_tight = true; continue;
        }
        if c.is_ascii_digit() {
            let mut s = String::new();
            while i < cs.len() && cs[i].is_ascii_digit() { s.push(cs[i]); i += 1; }
            out.push((Tok::Num(s), line)); prev_tight = true; continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let mut s = String::new();
            while i < cs.len() && (cs[i].is_ascii_alphanumeric() || cs[i] == '_' || cs[i] == '\'') { s.push(cs[i]); i += 1; }
            out.push((Tok::Id(s), line)); prev_tight = true; continue;
        }
        let mut found = false;
        for (text, canon) in SYMS {
            let tc: Vec<char> = text.chars().collect();
            if i + tc.len() <= cs.len() && cs[i..i + tc.len()] == tc[..] {
                if *canon == "." && prev_tight && i + 1 < cs.len() && (cs[i + 1].is_ascii_alphabetic()) {
                    out.push((Tok::FieldDot, line));
                } else {
                    out.push((Tok::Sym(canon), line));
                }
                i += tc.len(); found = true;
                prev_tight = *canon == ")";
                break;
            }
        }
        if !found { die(line, &format!("unexpected character {:?}", c)); }
    }
    out.push((Tok::Eof, line));
    out
}

#[derive(Clone, Debug)]
enum Ty { Var(String), App(String, Vec<Ty>), Prod(Box<Ty>, Box<Ty>), Fun(Box<Ty>, Box<Ty>) }

#[derive(Clone, Debug)]
enum Tm {
    Id(String), Num(String), Chr(String), Str(String),
    App(Box<Tm>, Box<Tm>),
    Bin(&'static str, Box<Tm>, Box<Tm>),
    Not(Box<Tm>),
    If(Box<Tm>, Box<Tm>, Box<Tm>),
    Let(Box<Tm>, Box<Tm>, Box<Tm>),
    Case(Box<Tm>, Vec<(Tm, Tm)>),
    Lam(Vec<Tm>, Box<Tm>),
    List(Vec<Tm>),
    RecLit(Vec<(String, Tm)>),
    With(Box<Tm>, Vec<(String, Tm)>),
    Field(Box<Tm>, String),
    Unit,
}

struct P<'a> { t: Vec<(Tok, usize)>, i: usize, file: &'a str }

impl<'a> P<'a> {
    fn peek(&self) -> &Tok { &self.t[self.i].0 }
    fn line(&self) -> usize { self.t[self.i].1 }
    fn next(&mut self) -> Tok { let t = self.t[self.i].0.clone(); if self.i + 1 < self.t.len() { self.i += 1; } t }
    fn die(&self, m: &str) -> ! {
        eprintln!("{}:{}: {} (at {:?})", self.file, self.line(), m, self.peek());
        std::process::exit(1)
    }
    fn is(&self, s: &str) -> bool { matches!(self.peek(), Tok::Sym(x) if *x == s) }
    fn is_id(&self, s: &str) -> bool { matches!(self.peek(), Tok::Id(x) if x == s) }
    fn eat(&mut self, s: &str) -> bool { if self.is(s) { self.next(); true } else { false } }
    fn eat_id(&mut self, s: &str) -> bool { if self.is_id(s) { self.next(); true } else { false } }
    fn expect(&mut self, s: &str) { if !self.eat(s) { self.die(&format!("expected `{}`", s)); } }
    fn expect_id(&mut self, s: &str) { if !self.eat_id(s) { self.die(&format!("expected `{}`", s)); } }
    fn ident(&mut self) -> String {
        match self.next() { Tok::Id(s) => s, _ => { self.i -= 1; self.die("expected an identifier") } }
    }

    // ---- types ----
    fn ty(&mut self) -> Ty {
        let l = self.ty_prod();
        if self.eat("->") { let r = self.ty(); Ty::Fun(Box::new(l), Box::new(r)) } else { l }
    }
    fn ty_prod(&mut self) -> Ty {
        let l = self.ty_app();
        if self.eat("#") { let r = self.ty_prod(); Ty::Prod(Box::new(l), Box::new(r)) } else { l }
    }
    fn ty_app(&mut self) -> Ty {
        let mut args: Vec<Ty> = match self.peek().clone() {
            Tok::TyVar(v) => { self.next(); vec![Ty::Var(v)] }
            Tok::Id(n) => { self.next(); vec![Ty::App(n, vec![])] }
            Tok::Sym("(") => {
                self.next();
                let mut v = vec![self.ty()];
                while self.eat(",") { v.push(self.ty()); }
                self.expect(")");
                v
            }
            _ => self.die("expected a type"),
        };
        loop {
            match self.peek().clone() {
                Tok::Id(n) if !["End", "Termination"].contains(&n.as_str()) => {
                    self.next(); args = vec![Ty::App(n, args)];
                }
                _ => break,
            }
        }
        if args.len() != 1 { self.die("a type tuple must be applied to a type operator"); }
        args.pop().unwrap()
    }
    // an argument of a constructor in a Datatype: an atomic type or a parenthesised one
    fn ty_atom(&mut self) -> Ty {
        match self.peek().clone() {
            Tok::TyVar(v) => { self.next(); Ty::Var(v) }
            Tok::Id(n) => { self.next(); Ty::App(n, vec![]) }
            Tok::Sym("(") => { self.next(); let t = self.ty(); self.expect(")"); t }
            _ => self.die("expected a constructor argument type"),
        }
    }

    // ---- terms ----
    fn term(&mut self, prec: u32) -> Tm {
        let mut l = self.prefix();
        loop {
            let (op, lp, rp): (&'static str, u32, u32) = match self.peek() {
                Tok::Sym(",") => (",", 50, 50),
                Tok::Sym("<=>") => ("<=>", 100, 101),
                Tok::Sym("\\/") => ("\\/", 300, 300),
                Tok::Sym("/\\") => ("/\\", 400, 400),
                Tok::Sym("=") => ("=", 450, 451),
                Tok::Sym("<>") => ("<>", 450, 451),
                Tok::Sym("<") => ("<", 450, 451),
                Tok::Sym("<=") => ("<=", 450, 451),
                Tok::Sym(">") => (">", 450, 451),
                Tok::Sym(">=") => (">=", 450, 451),
                Tok::Sym("++") => ("++", 480, 481),
                Tok::Sym("::") => ("::", 490, 490),
                Tok::Sym("+") => ("+", 500, 501),
                Tok::Sym("-") => self.die("infix minus is not in the fragment: use nsub (num) or isub (int)"),
                Tok::Sym("*") => ("*", 600, 601),
                Tok::Id(s) if s == "DIV" => ("DIV", 600, 601),
                Tok::Id(s) if s == "MOD" => ("MOD", 600, 601),
                _ => break,
            };
            if lp < prec { break; }
            self.next();
            let r = self.term(rp);
            l = Tm::Bin(op, Box::new(l), Box::new(r));
        }
        l
    }
    fn prefix(&mut self) -> Tm {
        if self.eat_id("if") {
            let c = self.term(51); self.expect_id("then");
            let a = self.term(51); self.expect_id("else");
            let b = self.term(51);
            return Tm::If(Box::new(c), Box::new(a), Box::new(b));
        }
        if self.eat_id("let") {
            let p = self.term(451);
            self.expect("=");
            let e = self.term(51);
            self.expect_id("in");
            let b = self.term(51);
            return Tm::Let(Box::new(p), Box::new(e), Box::new(b));
        }
        if self.eat_id("case") {
            let s = self.term(51); self.expect_id("of");
            self.eat("|");
            let mut arms = Vec::new();
            loop {
                let p = self.term(451); self.expect("=>");
                let b = self.term(51);
                arms.push((p, b));
                if !self.eat("|") { break; }
            }
            return Tm::Case(Box::new(s), arms);
        }
        if self.eat("\\") {
            let mut ps = Vec::new();
            while !self.is(".") { ps.push(self.atom()); }
            self.expect(".");
            let b = self.term(51);
            return Tm::Lam(ps, Box::new(b));
        }
        if self.eat("~") { let e = self.term(900); return Tm::Not(Box::new(e)); }
        self.app()
    }
    fn starts_atom(&self) -> bool {
        match self.peek() {
            Tok::Id(s) => !["then", "else", "in", "of", "with", "DIV", "MOD", "if", "let", "case", "End", "Termination"].contains(&s.as_str()),
            Tok::Num(_) | Tok::Chr(_) | Tok::Str(_) => true,
            Tok::Sym("(") | Tok::Sym("[") | Tok::Sym("<|") => true,
            _ => false,
        }
    }
    fn app(&mut self) -> Tm {
        let mut f = self.atom();
        while self.starts_atom() { let a = self.atom(); f = Tm::App(Box::new(f), Box::new(a)); }
        if self.eat_id("with") {
            let mut ups = Vec::new();
            if self.eat("<|") {
                loop {
                    let n = self.ident(); self.expect(":=");
                    let e = self.term(51); ups.push((n, e));
                    if !self.eat(";") { break; }
                }
                self.expect("|>");
            } else {
                let n = self.ident(); self.expect(":=");
                let e = self.term(51); ups.push((n, e));
            }
            f = Tm::With(Box::new(f), ups);
        }
        f
    }
    fn atom(&mut self) -> Tm {
        let mut a = match self.next() {
            Tok::Id(s) => Tm::Id(s),
            Tok::Num(s) => Tm::Num(s),
            Tok::Chr(s) => Tm::Chr(s),
            Tok::Str(s) => Tm::Str(s),
            Tok::Sym("(") => {
                if self.eat(")") { Tm::Unit } else {
                    let e = self.term(0);
                    if self.eat(":") { let _ = self.ty(); }
                    self.expect(")");
                    e
                }
            }
            Tok::Sym("[") => {
                let mut v = Vec::new();
                if !self.is("]") { loop { v.push(self.term(51)); if !self.eat(";") { break; } } }
                self.expect("]");
                Tm::List(v)
            }
            Tok::Sym("<|") => {
                let mut v = Vec::new();
                loop {
                    let n = self.ident(); self.expect(":=");
                    let e = self.term(51); v.push((n, e));
                    if !self.eat(";") { break; }
                }
                self.expect("|>");
                Tm::RecLit(v)
            }
            _ => { self.i -= 1; self.die("expected a term") }
        };
        while matches!(self.peek(), Tok::FieldDot) {
            self.next();
            let f = self.ident();
            a = Tm::Field(Box::new(a), f);
        }
        a
    }
}

struct Ctx {
    ctors: HashMap<String, usize>,          // constructor -> arity
    fields: HashMap<String, (String, usize)>, // field -> (record type, index)
    records: HashMap<String, Vec<String>>,  // record type -> fields in order
    prims: HashSet<String>,                 // definitions the prelude supplies
    out: String,
    fresh: usize,
}

fn cml_id(s: &str) -> String {
    const RESERVED: &[&str] = &["val", "fun", "end", "op", "type", "open", "ref", "sig", "struct", "do",
        "rec", "as", "and", "fn", "raise", "handle", "local", "exception", "datatype", "then", "else",
        "andalso", "orelse", "not", "div", "mod", "print", "o", "before", "structure", "while"];
    if RESERVED.contains(&s) { format!("{}_", s) } else { s.to_string() }
}

impl Ctx {
    fn ty(&self, t: &Ty) -> String {
        match t {
            Ty::Var(v) => v.clone(),
            Ty::Prod(a, b) => format!("({} * {})", self.ty(a), self.ty(b)),
            Ty::Fun(a, b) => format!("({} -> {})", self.ty(a), self.ty(b)),
            Ty::App(n, args) => {
                let n2 = match n.as_str() { "num" => "int", "mlstring" => "string", x => x };
                match args.len() {
                    0 => n2.to_string(),
                    1 => format!("({} {})", self.ty(&args[0]), n2),
                    _ => format!("(({}) {})", args.iter().map(|a| self.ty(a)).collect::<Vec<_>>().join(", "), n2),
                }
            }
        }
    }
    fn spine<'t>(&self, t: &'t Tm) -> (&'t Tm, Vec<&'t Tm>) {
        let mut args = Vec::new();
        let mut h = t;
        while let Tm::App(f, a) = h { args.push(a.as_ref()); h = f; }
        args.reverse();
        (h, args)
    }
    fn ctor_name(&self, s: &str) -> Option<(String, usize)> {
        match s {
            "T" => Some(("True".into(), 0)), "F" => Some(("False".into(), 0)),
            "SOME" => Some(("Some".into(), 1)), "NONE" => Some(("None".into(), 0)),
            _ => self.ctors.get(s).map(|n| (s.to_string(), *n)),
        }
    }
    fn var(&self, s: &str, where_: &str) -> String {
        let c = s.chars().next().unwrap();
        if c.is_ascii_uppercase() { format!("h_{}", s) }
        else if c == '_' && s.len() > 1 { format!("u{}", s) }
        else { let _ = where_; cml_id(s) }
    }
    fn is_nat_pat(&self, p: &Tm) -> bool {
        match p {
            Tm::Num(_) => true,
            Tm::App(f, _) => matches!(f.as_ref(), Tm::Id(s) if s == "SUC"),
            _ => false,
        }
    }
    // patterns; `nat` says this position is scrutinised through h_natcase
    fn pat(&self, p: &Tm, nat: bool) -> String {
        match p {
            Tm::Unit => "()".into(),
            Tm::Id(s) if s == "_" => "_".into(),
            Tm::Num(n) => if nat { if n == "0" { "Zero".into() } else { die(&format!("numeral pattern {} (only 0 and SUC)", n)) } }
                          else { die("a numeral pattern below the top of a pattern") },
            Tm::Chr(c) => format!("#\"{}\"", c),
            Tm::Id(s) => {
                if let Some((c, ar)) = self.ctor_name(s) {
                    if ar != 0 { die(&format!("constructor {} needs {} arguments in a pattern", s, ar)); }
                    c
                } else if s.chars().next().unwrap().is_ascii_uppercase() {
                    die(&format!("unknown constructor {} in a pattern", s))
                } else {
                    if nat { die(&format!("variable {} where other clauses match 0 / SUC: use _ or SUC", s)); }
                    cml_id(s)
                }
            }
            Tm::Bin(",", a, b) => format!("({}, {})", self.pat(a, false), self.pat(b, false)),
            Tm::Bin("::", a, b) => format!("({} :: {})", self.pat(a, false), self.pat(b, false)),
            Tm::List(v) => format!("[{}]", v.iter().map(|x| self.pat(x, false)).collect::<Vec<_>>().join(", ")),
            Tm::App(_, _) => {
                let (h, args) = self.spine(p);
                match h {
                    Tm::Id(s) if s == "SUC" && nat => format!("(Suc {})", self.pat(args[0], false)),
                    Tm::Id(s) => match self.ctor_name(s) {
                        Some((c, ar)) if ar == args.len() =>
                            format!("({} {})", c, args.iter().map(|x| self.pat(x, false)).collect::<Vec<_>>().join(" ")),
                        _ => die(&format!("bad constructor pattern headed by {}", s)),
                    },
                    _ => die("bad pattern"),
                }
            }
            _ => die(&format!("not a pattern: {:?}", p)),
        }
    }
    fn simple_var(&self, p: &Tm) -> bool {
        match p { Tm::Id(s) => self.ctor_name(s).is_none() && !s.chars().next().unwrap().is_ascii_uppercase(), _ => false }
    }
    fn exp(&mut self, e: &Tm) -> String {
        match e {
            Tm::Unit => "()".into(),
            Tm::Num(n) => n.clone(),
            Tm::Chr(c) => format!("#\"{}\"", c),
            Tm::Str(s) => format!("\"{}\"", s),
            Tm::Id(s) => {
                if let Some((c, ar)) = self.ctor_name(s) {
                    if ar == 0 { c } else {
                        let vs: Vec<String> = (0..ar).map(|i| format!("eta{}", i)).collect();
                        format!("({}{} {})", vs.iter().map(|v| format!("fn {} => ", v)).collect::<String>(), c, vs.join(" "))
                    }
                } else { self.var(s, "expression") }
            }
            Tm::Field(r, f) => {
                let (ty, _) = self.fields.get(f).unwrap_or_else(|| die(&format!("unknown record field {}", f))).clone();
                format!("({}_{} {})", ty, f, self.exp(r))
            }
            Tm::With(r, ups) => {
                let mut s = self.exp(r);
                for (f, v) in ups {
                    let (ty, _) = self.fields.get(f).unwrap_or_else(|| die(&format!("unknown record field {}", f))).clone();
                    s = format!("({}_{}_set {} {})", ty, f, self.exp(v), s);
                }
                s
            }
            Tm::RecLit(fs) => {
                let (ty, _) = self.fields.get(&fs[0].0).unwrap_or_else(|| die(&format!("unknown record field {}", fs[0].0))).clone();
                let order = self.records[&ty].clone();
                if order.len() != fs.len() { die(&format!("record literal of {} must give every field", ty)); }
                let mut parts = Vec::new();
                for f in &order {
                    let v = fs.iter().find(|(n, _)| n == f).unwrap_or_else(|| die(&format!("record literal of {} lacks {}", ty, f)));
                    parts.push(self.exp(&v.1));
                }
                format!("(Mk_{} {})", ty, parts.join(" "))
            }
            Tm::List(v) => format!("[{}]", v.iter().map(|x| self.exp(x)).collect::<Vec<_>>().join(", ")),
            Tm::Not(a) => format!("(not {})", self.exp(a)),
            Tm::If(c, a, b) => format!("(if {} then {} else {})", self.exp(c), self.exp(a), self.exp(b)),
            Tm::Let(p, v, b) => {
                if self.simple_var(p) {
                    format!("(let val {} = {} in {} end)", self.pat(p, false), self.exp(v), self.exp(b))
                } else {
                    format!("(case {} of {} => {})", self.exp(v), self.pat(p, false), self.exp(b))
                }
            }
            Tm::Case(s, arms) => {
                let nat = arms.iter().any(|(p, _)| self.is_nat_pat(p));
                let sc = if nat { format!("(h_natcase {})", self.exp(s)) } else { self.exp(s) };
                let mut parts = Vec::new();
                for (p, b) in arms { let ps = self.pat(p, nat); let bs = self.exp(b); parts.push(format!("{} => {}", ps, bs)); }
                format!("(case {} of {})", sc, parts.join("\n    | "))
            }
            Tm::Lam(ps, b) => {
                let mut s = self.exp(b);
                for p in ps.iter().rev() {
                    if self.simple_var(p) || matches!(p, Tm::Id(x) if x == "_") {
                        s = format!("(fn {} => {})", self.pat(p, false), s);
                    } else {
                        self.fresh += 1;
                        let v = format!("lam{}", self.fresh);
                        s = format!("(fn {} => case {} of {} => {})", v, v, self.pat(p, false), s);
                    }
                }
                s
            }
            Tm::Bin(op, a, b) => {
                let o = match *op {
                    "," => return format!("({}, {})", self.exp(a), self.exp(b)),
                    "<=>" | "=" => "=", "\\/" => "orelse", "/\\" => "andalso", "<>" => "<>",
                    "<" => "<", "<=" => "<=", ">" => ">", ">=" => ">=", "++" => "@", "::" => "::",
                    "+" => "+", "*" => "*", "DIV" => "div", "MOD" => "mod",
                    x => die(&format!("operator {}", x)),
                };
                format!("({} {} {})", self.exp(a), o, self.exp(b))
            }
            Tm::App(_, _) => {
                let (h, args) = self.spine(e);
                if let Tm::Id(s) = h {
                    if let Some((c, ar)) = self.ctor_name(s) {
                        if args.len() > ar { die(&format!("constructor {} applied to too many arguments", s)); }
                        let mut a: Vec<String> = args.iter().map(|x| self.exp(x)).collect();
                        if args.len() == ar { return format!("({} {})", c, a.join(" ")); }
                        let vs: Vec<String> = (args.len()..ar).map(|i| format!("eta{}", i)).collect();
                        a.extend(vs.iter().cloned());
                        return format!("({}{} {})", vs.iter().map(|v| format!("fn {} => ", v)).collect::<String>(), c, a.join(" "));
                    }
                }
                let hs = self.exp(h);
                let a: Vec<String> = args.iter().map(|x| self.exp(x)).collect();
                format!("({} {})", hs, a.join(" "))
            }
        }
    }
}

fn die(m: &str) -> ! { eprintln!("res-derive: {}", m); std::process::exit(1) }

struct Clause { name: String, args: Vec<Tm>, body: Tm }

fn parse_clause(p: &mut P) -> Clause {
    // f pat ... (= | <=>) body ; the body ends where HOL's parser would end it
    let name = p.ident();
    let mut args = Vec::new();
    while !p.is("=") && !p.is("<=>") { args.push(p.atom()); }
    let iff = p.is("<=>");
    p.next();
    let body = if iff { p.term(101) } else { p.term(451) };
    Clause { name, args, body }
}

fn definition(ctx: &mut Ctx, src: &str, file: &str, line: usize) {
    let mut p = P { t: lex(src, file, line), i: 0, file };
    let mut clauses = Vec::new();
    if p.is("(") {
        loop {
            p.expect("(");
            clauses.push(parse_clause(&mut p));
            if !p.is(")") { p.die("a clause must end at its closing parenthesis (HOL reads `f x = a /\\ b` as two conjuncts; use <=> or parentheses)"); }
            p.next();
            if !p.eat("/\\") { break; }
        }
    } else {
        clauses.push(parse_clause(&mut p));
    }
    if *p.peek() != Tok::Eof { p.die("text after the end of a definition (HOL reads `f x = a /\\ b` as two conjuncts; use <=> or parentheses)"); }
    // group by function, keeping first-appearance order
    let mut order: Vec<String> = Vec::new();
    for c in &clauses { if !order.contains(&c.name) { order.push(c.name.clone()); } }
    let mut first = true;
    for name in &order {
        let cs: Vec<&Clause> = clauses.iter().filter(|c| &c.name == name).collect();
        let n = cs[0].args.len();
        if cs.iter().any(|c| c.args.len() != n) { die(&format!("{}: clauses with different numbers of arguments", name)); }
        let fname = cml_id(name);
        if n == 0 {
            if order.len() != 1 || cs.len() != 1 { die(&format!("{}: a constant in a recursive definition", name)); }
            let b = ctx.exp(&cs[0].body);
            let _ = writeln!(ctx.out, "val {} = {};\n", fname, b);
            return;
        }
        let kw = if first { "fun" } else { "and" };
        first = false;
        let simple = cs.len() == 1 && cs[0].args.iter().all(|a| ctx.simple_var(a) || matches!(a, Tm::Unit) || matches!(a, Tm::Id(x) if x == "_"));
        if simple {
            let ps: Vec<String> = cs[0].args.iter().map(|a| ctx.pat(a, false)).collect();
            let b = ctx.exp(&cs[0].body);
            let _ = writeln!(ctx.out, "{} {} {} =\n  {}", kw, fname, ps.join(" "), b);
        } else {
            let nat: Vec<bool> = (0..n).map(|i| cs.iter().any(|c| ctx.is_nat_pat(&c.args[i]))).collect();
            let vs: Vec<String> = (0..n).map(|i| format!("a{}", i)).collect();
            let sc: Vec<String> = (0..n).map(|i| if nat[i] { format!("h_natcase {}", vs[i]) } else { vs[i].clone() }).collect();
            let scr = if n == 1 { sc[0].clone() } else { format!("({})", sc.join(", ")) };
            let mut arms = Vec::new();
            for c in &cs {
                let ps: Vec<String> = (0..n).map(|i| ctx.pat(&c.args[i], nat[i])).collect();
                let pt = if n == 1 { ps[0].clone() } else { format!("({})", ps.join(", ")) };
                let b = ctx.exp(&c.body);
                arms.push(format!("{} => {}", pt, b));
            }
            let _ = writeln!(ctx.out, "{} {} {} =\n  case {} of\n      {}", kw, fname, vs.join(" "), scr, arms.join("\n    | "));
        }
    }
    let _ = writeln!(ctx.out, ";\n");
}

fn datatype(ctx: &mut Ctx, src: &str, file: &str, line: usize) {
    let mut p = P { t: lex(src, file, line), i: 0, file };
    let mut decls: Vec<String> = Vec::new();
    let mut after: Vec<String> = Vec::new();
    loop {
        // optional type parameters are not written in HOL: collect them from the body
        let name = p.ident();
        p.expect("=");
        let mut tyvars: Vec<String> = Vec::new();
        fn collect(t: &Ty, acc: &mut Vec<String>) {
            match t {
                Ty::Var(v) => if !acc.contains(v) { acc.push(v.clone()) },
                Ty::App(_, a) => for x in a { collect(x, acc) },
                Ty::Prod(a, b) | Ty::Fun(a, b) => { collect(a, acc); collect(b, acc) }
            }
        }
        let body;
        if p.eat("<|") {
            let mut fs: Vec<(String, Ty)> = Vec::new();
            loop {
                let f = p.ident(); p.expect(":");
                let t = p.ty(); collect(&t, &mut tyvars);
                fs.push((f, t));
                if !p.eat(";") { break; }
            }
            p.expect("|>");
            let names: Vec<String> = fs.iter().map(|x| x.0.clone()).collect();
            for (i, (f, _)) in fs.iter().enumerate() {
                if ctx.fields.insert(f.clone(), (name.clone(), i)).is_some() { die(&format!("record field {} is declared twice", f)); }
                let vs: Vec<String> = (0..fs.len()).map(|j| format!("x{}", j)).collect();
                after.push(format!("fun {}_{} r = case r of Mk_{} {} => x{};", name, f, name, vs.join(" "), i));
                let mut vs2 = vs.clone(); vs2[i] = "v".into();
                after.push(format!("fun {}_{}_set v r = case r of Mk_{} {} => Mk_{} {};", name, f, name, vs.join(" "), name, vs2.join(" ")));
            }
            ctx.records.insert(name.clone(), names);
            ctx.ctors.insert(format!("Mk_{}", name), fs.len());
            body = format!("Mk_{} {}", name, fs.iter().map(|x| ctx.ty(&x.1)).collect::<Vec<_>>().join(" "));
        } else {
            let mut cs: Vec<String> = Vec::new();
            loop {
                let c = p.ident();
                let mut args = Vec::new();
                while !p.is("|") && !p.is(";") && *p.peek() != Tok::Eof { let t = p.ty_atom(); collect(&t, &mut tyvars); args.push(t); }
                ctx.ctors.insert(c.clone(), args.len());
                cs.push(format!("{}{}", c, args.iter().map(|t| format!(" {}", ctx.ty(t))).collect::<String>()));
                if !p.eat("|") { break; }
            }
            body = cs.join("\n  | ");
        }
        let tv = match tyvars.len() { 0 => String::new(), 1 => format!("{} ", tyvars[0]), _ => format!("({}) ", tyvars.join(", ")) };
        decls.push(format!("{}{} =\n    {}", tv, name, body));
        if !p.eat(";") { break; }
        if *p.peek() == Tok::Eof { break; }
    }
    if *p.peek() != Tok::Eof { p.die("text after a datatype"); }
    let _ = writeln!(ctx.out, "datatype {};\n", decls.join("\nand "));
    for a in after { let _ = writeln!(ctx.out, "{}", a); }
    let _ = writeln!(ctx.out);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 4 && args[1] == "--reflect" { reflect(&args[2], &args[3..]); return; }
    if args.len() < 4 { die("usage: res-derive OUT.cml PRELUDE.cml FILE.sml..."); }
    let prelude = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| die(&format!("{}: {}", args[2], e)));
    let mut ctx = Ctx { ctors: HashMap::new(), fields: HashMap::new(), records: HashMap::new(),
                        prims: HashSet::new(), out: String::new(), fresh: 0 };
    // the prelude names what it supplies: a line  (* supplies: a b c *)
    for l in prelude.lines() {
        if let Some(r) = l.trim().strip_prefix("(* supplies:") {
            for w in r.trim_end_matches("*)").split_whitespace() { ctx.prims.insert(w.to_string()); }
        }
        if let Some(r) = l.trim().strip_prefix("(* constructors:") {
            for w in r.trim_end_matches("*)").split_whitespace() {
                let mut it = w.split('/');
                let n = it.next().unwrap(); let a: usize = it.next().unwrap().parse().unwrap();
                ctx.ctors.insert(n.to_string(), a);
            }
        }
    }
    ctx.out.push_str("(* GENERATED by res/derive from res/hol/*.sml.  Do not edit: edit the HOL and run `make -C res derive`. *)\n\n");
    ctx.out.push_str(&prelude);
    ctx.out.push('\n');
    for file in &args[3..] {
        let src = std::fs::read_to_string(file).unwrap_or_else(|e| die(&format!("{}: {}", file, e)));
        let short = file.rsplit('/').next().unwrap();
        let _ = writeln!(ctx.out, "(* ---- {} ---- *)\n", short);
        let lines: Vec<&str> = src.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let l = lines[i];
            let is_def = l.starts_with("Definition ");
            let is_dt = l.trim_end() == "Datatype:";
            if l.starts_with("Type ") {
                // Type name = “:ty”
                let mut p = P { t: lex(&l[5..], file, i + 1), i: 0, file };
                let name = p.ident(); p.expect("="); p.expect("“"); p.expect(":");
                let t = p.ty();
                let _ = writeln!(ctx.out, "type {} = {};\n", name, ctx.ty(&t));
                i += 1; continue;
            }
            if !(is_def || is_dt) { i += 1; continue; }
            let start = i + 1;
            let mut j = start;
            let mut body_end = None;
            while j < lines.len() {
                let t = lines[j].trim_end();
                if t == "Termination" && body_end.is_none() { body_end = Some(j); }
                if t == "End" { break; }
                j += 1;
            }
            if j >= lines.len() { die(&format!("{}:{}: no End", file, i + 1)); }
            let be = body_end.unwrap_or(j);
            let body = lines[start..be].join("\n");
            if is_def {
                let header = l["Definition ".len()..].trim();
                let dname = header.split(|c| c == ':' || c == '[').next().unwrap().trim().trim_end_matches("_def").to_string();
                if ctx.prims.contains(&dname) {
                    let _ = writeln!(ctx.out, "(* {} {}: PRIMITIVE, supplied by the prelude *)\n", short, dname);
                } else {
                    let _ = writeln!(ctx.out, "(* {} {} *)", short, header.trim_end_matches(':'));
                    definition(&mut ctx, &body, file, start + 1);
                }
            } else {
                datatype(&mut ctx, &body, file, start + 1);
            }
            i = j + 1;
        }
    }
    std::fs::write(&args[1], &ctx.out).unwrap_or_else(|e| die(&format!("{}: {}", args[1], e)));
}

// ---- reflection: the HOL source as a table inside the machine it defines ----

fn ascii(s: &str) -> String {
    let mut o = String::new();
    for c in s.chars() {
        match c {
            '∧' => o.push_str("&&"), '∨' => o.push_str("||"), '¬' => o.push('~'),
            '⇔' => o.push_str("<=>"), '⇒' => o.push_str("==>"), 'λ' => o.push_str("fn "),
            '≠' => o.push_str("<>"), '≤' => o.push_str("<="), '≥' => o.push_str(">="),
            '∀' => o.push('!'), '∃' => o.push('?'), '«' => o.push_str("<<"), '»' => o.push_str(">>"),
            '“' | '”' | '"' | '‘' | '’' => o.push('\''), '\\' => o.push('/'),
            '∈' => o.push_str(" IN "), '∉' => o.push_str(" NOTIN "), '∪' => o.push_str(" UNION "),
            '⊆' => o.push_str(" SUBSET "), '∅' => o.push_str("{}"), '⊑' => o.push_str("<<="),
            '≼' => o.push_str("<<="), '꙳' => o.push('*'), '\t' => o.push(' '),
            c if c.is_ascii() => o.push(c),
            _ => o.push('?'),
        }
    }
    o
}

fn lines_lit(ls: &[&str]) -> String {
    format!("[{}]", ls.iter().map(|l| format!("«{}»", ascii(l))).collect::<Vec<_>>().join("; "))
}

// res-derive --reflect OUT.sml FILE.sml... : every Definition and Theorem of the files, as data
fn reflect(out: &str, files: &[String]) {
    let mut defs: Vec<String> = Vec::new();
    let mut thms: Vec<String> = Vec::new();
    for file in files {
        let src = std::fs::read_to_string(file).unwrap_or_else(|e| die(&format!("{}: {}", file, e)));
        let theory = file.rsplit('/').next().unwrap().trim_end_matches("Script.sml").to_string();
        let lines: Vec<&str> = src.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let l = lines[i];
            if l.starts_with("Definition ") || l.starts_with("Theorem ") {
                let is_def = l.starts_with("Definition ");
                let name = l.split_whitespace().nth(1).unwrap_or("").split(|c| c == ':' || c == '[').next().unwrap().trim_end_matches("_def").to_string();
                let stop = if is_def { "End" } else { "QED" };
                let mut j = i + 1;
                let mut body_end = None;
                while j < lines.len() && lines[j].trim_end() != stop {
                    let t = lines[j].trim_end();
                    if (t == "Termination" || t == "Proof") && body_end.is_none() { body_end = Some(j); }
                    j += 1;
                }
                let be = body_end.unwrap_or(j);
                if is_def {
                    defs.push(format!("(«{}», «{}», {})", theory, name, lines_lit(&lines[i + 1..be])));
                } else if l.trim_end().ends_with(':') {
                    let proof = lines[be.min(j)..j].join("\n");
                    let status = if proof.contains("cheat") { "stated; no proof" } else { "stated; proof written, never run" };
                    thms.push(format!("(«{}», «{}», «{}», {})", theory, name, status, lines_lit(&lines[i + 1..be])));
                }
                i = j + 1;
            } else { i += 1; }
        }
    }
    let mut o = String::new();
    o.push_str("(*\n  GENERATED by `res-derive --reflect` from the other theories of res/hol.  Do not edit.\n  UNBUILT.\n\n  Res: the machine's own definition and the state of its theorems, as data in\n  the image.  Each entry is the text of a Definition or of a Theorem statement\n  of res/hol, in ASCII (<< >> for the string quotes, && || ~ for the\n  connectives).  A program reads them with prim definitions / definition /\n  theorems / theorem.  The status of a theorem is what is true of its proof\n  script today; at the box build this file is regenerated from the built\n  theories and the status becomes `proved` exactly for the theorems HOL accepted.\n*)\nTheory resReflect\nAncestors\n  mlstring\nLibs\n  preamble\n\n");
    o.push_str("Definition res_defs_def:\n  res_defs = [\n    ");
    o.push_str(&defs.join(";\n    "));
    o.push_str("]\nEnd\n\nDefinition res_thms_def:\n  res_thms = [\n    ");
    o.push_str(&thms.join(";\n    "));
    o.push_str("]\nEnd\n");
    std::fs::write(out, o).unwrap_or_else(|e| die(&format!("{}: {}", out, e)));
}
