#!/usr/bin/env python3
"""Independent re-verification of Nitpick models (step 4).

Nitpick's printed model (with show_consts) is parsed and every principle of the
package, plus FACT and N1, is evaluated by a second implementation of the
semantics written here in Python, separately from the Isabelle definitions in
isabelle/Principles.thy. A model counts as verified only if every conjunct
evaluates to True. If the printed model leaves a few truth values of G or adm open, every way of filling
them in must verify. Entries of the formula layer (lam/den) are not implemented;
packages containing them are reported as "not checkable".

Records of class refuted-at-N1 may carry a Nitpick model of the package WITHOUT any
grounding fact (field n0_model). Those are verified the same way with "not N1" in
place of N1, and reported with level "N0".

Usage: verify_models.py [results/queries.jsonl]  -> writes results/models_verified.jsonl
"""
import itertools, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import driver


# ---------------------------------------------------------------- parser
class P:
    def __init__(self, s):
        self.s, self.i = s, 0

    def ws(self):
        while self.i < len(self.s) and self.s[self.i] in " \n\t": self.i += 1

    def peek(self, t):
        self.ws(); return self.s.startswith(t, self.i)

    def eat(self, t):
        self.ws()
        if not self.s.startswith(t, self.i):
            raise ValueError(f"expected {t!r} at {self.s[self.i:self.i+40]!r}")
        self.i += len(t)

    def term(self):
        self.ws()
        if self.peek("(λx. _)"):
            self.eat("(λx. _)")
            d = {}
            if self.peek("("):
                self.eat("(")
                while True:
                    k = self.term(); self.eat(":="); v = self.term(); d[k] = v
                    if self.peek(","): self.eat(","); continue
                    self.eat(")"); break
            return ("fun", tuple(sorted(d.items(), key=repr)))
        if self.peek("λx. _"):  # function left unspecified by Nitpick: no values known
            self.eat("λx. _"); return ("fun", ())
        if self.peek("{"):
            self.eat("{"); xs = []
            if not self.peek("}"):
                while True:
                    xs.append(self.term())
                    if self.peek(","): self.eat(","); continue
                    break
            self.eat("}"); return frozenset(xs)
        if self.peek("("):
            self.eat("("); t = self.term(); self.eat(")"); return t
        m = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*(?:⇩\d+)?").match(self.s, self.i)
        if not m: raise ValueError(f"cannot parse at {self.s[self.i:self.i+40]!r}")
        self.i = m.end(); w = m.group(0)
        if w == "True": return True
        if w == "False": return False
        return w


def as_fun(t):
    if isinstance(t, tuple) and t and t[0] == "fun":
        return {k: as_fun(v) for k, v in t[1]}
    return t


def parse_model(text):
    card = {}
    for m in re.finditer(r"card (\w+) = (\d+)", text.split("\n")[0]):
        card[m.group(1)] = int(m.group(2))
    consts = {}
    sec = text.split("Constants:", 1)
    if len(sec) == 2:
        # one "name = term" per logical line; continuation lines are indented deeper
        body = sec[1]
        for m in re.finditer(r"^\s{4}(\S+) =\s(.*?)(?=^\s{4}\S+ =\s|\Z)", body, re.S | re.M):
            txt = re.sub(r"\s+", " ", m.group(2)).replace("( ", "(").replace(" )", ")")
            consts[m.group(1).split(".")[-1]] = as_fun(P(txt).term())
    return card, consts


# ---------------------------------------------------------------- semantics
class Model:
    def __init__(self, card, c):
        k = card.get("prp", 1)
        self.D = [f"p⇩{i}" for i in range(1, k + 1)]
        self.c = c
        self.subsets = [frozenset(s) for r in range(len(self.D) + 1) for s in itertools.combinations(self.D, r)]
        pf = card.get("pfun", 1)
        self.F = [f"f⇩{i}" for i in range(1, pf + 1)]
        if "app" in c:
            self.F = sorted(c["app"].keys(), key=str)

    def f(self, name, *args):
        v = self.c[name]
        for a in args:
            v = v[a]
        return v

    def has(self, name): return name in self.c
    def T(self, p): return self.f("T", p)
    def G(self, S, p): return self.f("G", frozenset(S), p)
    def PG(self, p, q): return any(p in S and self.G(S, q) for S in self.subsets)
    def IG(self, S, q):
        return self.G(S, q) and all(not self.G(Dl, q) or all(any(self.G(Dp, p) for Dp in self.subsets if Dp <= Dl) for p in S - Dl) for Dl in self.subsets)
    def IPG(self, p, q): return any(p in S and self.IG(S, q) for S in self.subsets)
    def app(self, f, p): return self.f("app", f, p)
    def sat(self, f): return frozenset(p for p in self.D if self.T(self.app(f, p)))
    def PPG(self, S, q): return any(self.G(H | frozenset(S), q) for H in self.subsets)
    def grd(self, f, q): return self.f("grd", f, q)
    def pgd(self, f, q): return self.f("pgd", f, q)
    def inst(self, f): return frozenset(self.app(f, p) for p in self.D)
    def adm(self, f): return self.f("adm", f) if self.has("adm") else True


def ev(M, e):
    D, S, F = M.D, M.subsets, M.F
    A = lambda: [(p, q) for p in D for q in D]
    neg = lambda p: M.f("neg", p); conj = lambda p, q: M.f("conj", p, q)
    disj = lambda p, q: M.f("disj", p, q); tr = lambda p: M.f("tr", p)
    if e == "FACT": return all(not M.G(G, p) or (M.T(p) and all(M.T(q) for q in G)) for G in S for p in D)
    if e == "N1": return any(M.G(G, p) for G in S for p in D)
    if e == "IRR.F": return all(not M.G(G, c) or c not in G for G in S for c in D)
    if e == "IRR.MEM":
        vac = lambda G, a, c: a in G and all(not M.T(b) or M.G((G - {a}) | {b}, c) for b in D)
        return all(not (M.G(G, c) and c in G) or vac(G, c, c) for G in S for c in D)
    if e == "ASYM.ANTI": return all(not (M.PG(p, q) and M.PG(q, p)) or p == q for p, q in A())
    if e == "ASYM.P": return all(not M.PG(p, q) or not M.PG(q, p) for p, q in A())
    if e == "TRANS.P": return all(not (M.PG(p, q) and M.PG(q, r)) or M.PG(p, r) for p in D for q in D for r in D)
    if e == "TRANS.CUT":
        for G in S:
            for q in D:
                if not M.G(G, q): continue
                for Dl in S:
                    if not Dl <= G: continue
                    choices = [[H for H in S if M.G(H, p)] for p in sorted(Dl)]
                    for Hs in itertools.product(*choices):
                        U = (G - Dl).union(*Hs) if Hs else G - Dl
                        if not M.G(U, q): return False
        return True
    if e == "AMALG.FIN": return all(not (M.G(G, p) and M.G(H, p)) or M.G(G | H, p) for G in S for H in S for p in D)
    if e == "AMALG.INF":
        for p in D:
            Gs = [G for G in S if M.G(G, p)]
            for r in range(1, len(Gs) + 1):
                for fam in itertools.combinations(Gs, r):
                    if not M.G(frozenset().union(*fam), p): return False
        return True
    if e == "CL.PROP":
        return all((M.T(neg(p)) == (not M.T(p))) and (M.T(conj(p, q)) == (M.T(p) and M.T(q)))
                   and (M.T(disj(p, q)) == (M.T(p) or M.T(q))) for p, q in A())
    if e == "CL.QUANT":
        return all((M.T(M.f("exq", f)) == any(M.T(M.app(f, a)) for a in D))
                   and (M.T(M.f("allq", f)) == all(M.T(M.app(f, a)) for a in D))
                   and (M.T(M.f("bigconj", f)) == all(M.T(q) for q in M.sat(f))) for f in F)
    if e == "SK.PROP":   # isabelle/NonClassical.thy, SK_PROP (D5)
        T, n = M.T, neg
        return all(not (T(p) and T(n(p))) and T(n(n(p))) == T(p)
                   and T(conj(p, q)) == (T(p) and T(q)) and T(n(conj(p, q))) == (T(n(p)) or T(n(q)))
                   and T(disj(p, q)) == (T(p) or T(q)) and T(n(disj(p, q))) == (T(n(p)) and T(n(q)))
                   for p, q in A())
    if e == "SK.QUANT":  # SK_QUANT (D5)
        T, n = M.T, neg
        return all(T(M.f("exq", f)) == any(T(M.app(f, a)) for a in D)
                   and T(n(M.f("exq", f))) == all(T(n(M.app(f, a))) for a in D)
                   and T(M.f("allq", f)) == all(T(M.app(f, a)) for a in D)
                   and T(n(M.f("allq", f))) == any(T(n(M.app(f, a))) for a in D) for f in F)
    if e == "TS.KF": return all(M.T(tr(p)) == M.T(p) and M.T(neg(tr(p))) == M.T(neg(p)) for p in D)
    if e == "TS.FULL": return all(M.T(tr(p)) == M.T(p) for p in D)
    if e == "TS.ID": return all(tr(p) == p for p in D)
    if e == "ID.AC":
        return all(conj(p, q) == conj(q, p) and disj(p, q) == disj(q, p) and conj(p, conj(q, r)) == conj(conj(p, q), r)
                   and disj(p, disj(q, r)) == disj(disj(p, q), r) and conj(p, p) == p and disj(p, p) == p
                   for p in D for q in D for r in D)
    if e == "ID.DN": return all(neg(neg(p)) == p for p in D)
    if e == "CONJ.BIN": return all(not (M.T(p) and M.T(q)) or M.G({p, q}, conj(p, q)) for p, q in A())
    if e == "CONJ.INF":
        return all(not (M.adm(f) and M.sat(f) and all(M.T(q) for q in M.sat(f))) or M.G(M.sat(f), M.f("bigconj", f)) for f in F)
    if e == "CONJ.GRAIN":
        a = all(not (M.T(conj(p, q)) and conj(p, q) == conj(p2, q2)) or {p, q} == {p2, q2}
                for p in D for q in D for p2 in D for q2 in D)
        b = all(not (M.adm(f) and M.adm(g) and all(M.T(q) for q in M.sat(f)) and all(M.T(q) for q in M.sat(g))
                     and M.f("bigconj", f) == M.f("bigconj", g)) or M.sat(f) == M.sat(g) for f in F for g in F)
        return a and b
    if e == "DISJ.ONE": return all((not M.T(p) or M.G({p}, disj(p, q))) and (not M.T(q) or M.G({q}, disj(p, q))) for p, q in A())
    if e == "DISJ.BOTH": return all(not (M.T(p) and M.T(q)) or M.G({p, q}, disj(p, q)) for p, q in A())
    if e == "DISJ.WEAK": return all(not M.T(disj(p, q)) or M.PG(p, disj(p, q)) or M.PG(q, disj(p, q)) for p, q in A())
    if e == "DISJ.PART": return all((not M.T(p) or M.PG(p, disj(p, q))) and (not M.T(q) or M.PG(q, disj(p, q))) for p, q in A())
    if e == "EX.PART": return all(not (M.adm(f) and M.T(M.app(f, a))) or M.PG(M.app(f, a), M.f("exq", f)) for f in F for a in D)
    if e == "ALL.PART":
        return all(not (M.adm(f) and all(M.T(M.app(f, b)) for b in D)) or M.PG(M.app(f, a), M.f("allq", f)) for f in F for a in D)
    if e == "TR.PART": return all(not M.T(p) or M.PG(p, tr(p)) for p in D)
    if e == "NEG.DN": return all(not M.T(p) or M.G({p}, neg(neg(p))) for p in D)
    if e == "NEG.DM":
        return all((not M.T(neg(p)) or M.G({neg(p)}, neg(conj(p, q)))) and (not M.T(neg(q)) or M.G({neg(q)}, neg(conj(p, q))))
                   and (not (M.T(neg(p)) and M.T(neg(q))) or M.G({neg(p), neg(q)}, neg(disj(p, q)))) for p, q in A())
    if e == "EX.FULL": return all(not (M.adm(f) and M.T(M.app(f, a))) or M.G({M.app(f, a)}, M.f("exq", f)) for f in F for a in D)
    if e == "EX.WEAK": return all(not (M.adm(f) and M.T(M.f("exq", f))) or any(M.PG(M.app(f, a), M.f("exq", f)) for a in D) for f in F)
    if e == "ALL.INST": return all(not (M.adm(f) and all(M.T(M.app(f, a)) for a in D)) or M.G(M.inst(f), M.f("allq", f)) for f in F)
    if e == "ALL.TOT":
        return all(not (M.adm(f) and all(M.T(M.app(f, a)) for a in D))
                   or (M.T(M.f("tot", f)) and M.G(M.inst(f) | {M.f("tot", f)}, M.f("allq", f))) for f in F)
    if e == "TR.FULL": return all(not M.T(p) or M.G({p}, tr(p)) for p in D)
    if e == "TR.NEG": return all(not M.T(neg(p)) or M.G({neg(p)}, neg(tr(p))) for p in D)
    if e == "EMPTY.NONE": return all(not M.G(frozenset(), p) for p in D)
    if e == "EMPTY.SOME": return any(M.G(frozenset(), p) for p in D)
    if e == "FIN.FIN": return True  # every set over a finite domain is finite
    if e == "FIN.B3": return all(not M.G(G, p) or len(G) <= 3 for G in S for p in D)
    if e == "C3s":
        allfun = itertools.product(D, repeat=len(D))
        tables = {tuple(M.app(f, p) for p in D) for f in F}
        return all(M.adm(f) for f in F) and all(h in tables for h in allfun)
    if e == "IMM.CONJ":
        return all(not (M.adm(f) and all(M.T(r) for r in M.sat(f)))
                   or all(M.IPG(p, M.f("bigconj", f)) == (p in M.sat(f)) for p in D) for f in F)
    # Propositions about ground (family ITER, D32; isabelle/Principles.thy)
    FQ = [(f, q) for f in F for q in D] if e.startswith(("ITER.", "N_ITER")) else []
    obt = lambda f, q: M.G(M.sat(f), q)          # the satisfiers of f ground q
    if e == "ITER.T.IN": return all((not obt(f, q) or M.T(M.grd(f, q))) and (not M.PPG(M.sat(f), q) or M.T(M.pgd(f, q))) for f, q in FQ)
    if e == "ITER.T.OUT": return all((not M.T(M.grd(f, q)) or obt(f, q)) and (not M.T(M.pgd(f, q)) or M.PPG(M.sat(f), q)) for f, q in FQ)
    if e == "ITER.T": return all(M.T(M.grd(f, q)) == obt(f, q) and M.T(M.pgd(f, q)) == M.PPG(M.sat(f), q) for f, q in FQ)
    if e == "ITER.SS": return all(not (obt(f, q) and M.sat(g) <= M.sat(f)) or M.G({M.grd(f, q)}, M.pgd(g, q)) for f, q in FQ for g in F)
    if e == "ITER.GG": return all(not obt(f, q) or M.PPG(M.sat(f), M.grd(f, q)) for f, q in FQ)
    if e == "ITER.GGP": return all(not obt(f, q) or M.PPG(M.sat(f) | {q}, M.grd(f, q)) for f, q in FQ)
    if e == "ITER.EXT":
        return all(M.sat(f) != M.sat(g) or (M.grd(f, q) == M.grd(g, q) and M.pgd(f, q) == M.pgd(g, q)) for f, q in FQ for g in F)
    if e == "ITER.STRUCT":
        same = lambda f, g, q, r: M.sat(f) == M.sat(g) and q == r
        return all((M.grd(f, q) != M.grd(g, r) or same(f, g, q, r)) and (M.pgd(f, q) != M.pgd(g, r) or same(f, g, q, r))
                   for f, q in FQ for g, r in FQ)
    gen = lambda k, h: M.adm(h) and all(M.app(h, p) == M.grd(k, p) for p in D)   # h is p |-> grd k p
    if e == "ITER.EX":
        return all(not (gen(k, h) and M.T(M.app(h, a))) or M.G({M.app(h, a)}, M.f("exq", h)) for k in F for h in F for a in D)
    if e == "N_ITER": return any(obt(f, q) and M.T(M.grd(f, q)) for f, q in FQ)
    if e == "N_ITER_EX": return any(gen(k, h) and M.T(M.app(h, a)) for k in F for h in F for a in D)
    raise KeyError(e)


def verify(rec, n0=False):
    """n0=False: the model must satisfy the package, FACT and N1.
    n0=True: the model (field n0_model) must satisfy the package and FACT and falsify N1."""
    card, consts = parse_model(rec["n0_model"] if n0 else rec["model"])
    gaps = unprinted(card, consts)
    if not gaps:
        return verify_model(rec, card, consts, n0)
    if len(gaps) > MAX_GAPS:
        return {"key": rec["key"], "verified": None, "reason": f"not checkable: {len(gaps)} values of G or adm not printed"}
    # Nitpick leaves out a value that its search did not fix. Every way of filling the gaps
    # must verify; none is preferred.
    results = []
    for vals in itertools.product([False, True], repeat=len(gaps)):
        new = {**consts, "G": {S: dict(row) for S, row in consts["G"].items()}, "adm": dict(consts.get("adm", {}))}
        if "adm" not in consts: del new["adm"]
        for (S, p), v in zip(gaps, vals):
            (new["adm"] if S == "adm" else new["G"][S])[p] = v
        results.append(verify_model(rec, card, new, n0))
        if not results[-1]["verified"]: break
    res = results[-1]
    if res["verified"] and len({r.get("iter") for r in results}) > 1:
        res["iter"] = "vacuous"          # some completion is vacuous: do not count it as support
    return {**res, "completions": len(results)}


MAX_GAPS = 8


def unprinted(card, consts):
    """Truth values the printed model leaves open: pairs (set, proposition) of G for a set that is
    printed, and pairs ("adm", function)."""
    D = [f"p⇩{i}" for i in range(1, card.get("prp", 1) + 1)]
    G = consts.get("G")
    if not isinstance(G, dict) or not all(isinstance(r, dict) for r in G.values()):
        return []
    gaps = [(S, p) for S, row in G.items() for p in D if p not in row]
    if isinstance(consts.get("adm"), dict) and isinstance(consts.get("app"), dict):
        gaps += [("adm", f) for f in consts["app"] if f not in consts["adm"]]
    return gaps


def verify_model(rec, card, consts, n0=False):
    """One completely specified model."""
    pkg = rec["key"].split(",") if rec["key"] else []
    M = Model(card, consts)
    out = {}
    for e in ["FACT", "N1"] + pkg:
        try:
            out[e] = ev(M, e)
        except KeyError as ex:
            return {"key": rec["key"], "verified": None, "reason": f"not checkable: {ex} not implemented or constant not printed"}
    # A package with ITER entries: is the model vacuous for the family? Decided here, from the
    # model itself, and not taken from the driver's record.
    wit = None
    if not n0 and driver.witness(pkg):
        try:
            wit = all(ev(M, w) for w in driver.witness(pkg))
        except KeyError as ex:
            return {"key": rec["key"], "verified": None, "reason": f"not checkable: {ex} not implemented or constant not printed"}
        if rec["class"] == "finite-model":
            out["witness condition"] = wit
    if n0:
        out["not N1"] = not out.pop("N1")
    ok = all(out.values())
    res = {"key": rec["key"], "verified": ok, "failed": [e for e, v in out.items() if not v], "card": card}
    if n0:
        res["level"] = "N0"
    if wit is not None:
        res["iter"] = "witnessed" if wit else "vacuous"
    return res


if __name__ == "__main__":
    src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "results", "queries.jsonl")
    recs, recs0 = {}, {}
    for line in open(src):
        r = json.loads(line)
        if r["class"] in ("finite-model", "iter-vacuous") and r.get("model") and "Constants:" in r["model"]:
            recs[r["key"]] = r
        if r["class"] == "refuted-at-N1" and r.get("n0_model") and "Constants:" in r["n0_model"]:
            recs0[r["key"]] = r
    res = [verify(r) for r in recs.values()] + [verify(r, n0=True) for r in recs0.values()]
    with open(os.path.join(ROOT, "results", "models_verified.jsonl"), "w") as f:
        for v in res:
            f.write(json.dumps(v, ensure_ascii=False) + "\n")
    n = len(res); ok = sum(1 for v in res if v["verified"]); bad = [v for v in res if v["verified"] is False]
    print(f"{ok}/{n} models verified; {len(bad)} failed; {n - ok - len(bad)} not checkable")
    for v in bad + [v for v in res if v["verified"] is None]:
        print(" ", v)
