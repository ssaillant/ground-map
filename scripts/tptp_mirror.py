#!/usr/bin/env python3
"""First-order TPTP mirror of the Isabelle certificates (cross-check, not a source of results).

Every registry entry that has a first-order rendering is written once, below, in TPTP TFF0
(many-sorted first-order logic) over three sorts:

  prp   propositions                    (Isabelle typedecl prp)
  pfun  propositional functions         (Isabelle typedecl pfun)
  pset  sets of propositions            (Isabelle prp set)

Ground is a relation g(S, p) between a pset and a prp; membership is mem(p, S). The sort pset
is NOT the full power set: first-order logic cannot say that every set of propositions exists.
It has only the sets that the background axioms below name (empty set, singletons, pairs,
inst f, sat f, unions, insertions, removals) and is extensional. See docs/tptp-mirror.md for
what this costs and why each direction of the cross-check is still sound.

Each entry carries a fidelity tag:

  exact        the FO formula is equivalent to the Isabelle definition in every standard model,
               given the background axioms (which hold in every standard model);
  finite       exact on finite models only (FIN.FIN holds trivially, AMALG.INF follows from
               AMALG.FIN); in a refutation problem it is replaced by its weakening (or omitted);
  witness      exact as a statement about the four C1 witness constants, which are opaque here:
               the formula layer (fm, den, lam, LAM_CORE) is not translated;
  weakened     only instances of the Isabelle definition are translated (each instance is
               implied by it); sound for refutations, useless for models;
  none         not first-order without the formula layer or without quantifying over sets of
               sets or over all functions; omitted (a refutation without it refutes the
               package a fortiori; no model claim is made for a package containing it).

Directions:

  refutation  the FO problem consists of formulas each implied by the Isabelle package in every
              standard model. If a prover finds it unsatisfiable, the package is refuted again,
              independently of Isabelle's own translation (Sledgehammer) and of its kernel.
  model       for packages whose entries are all exact (or finite), a finite FO model of the
              problem plus N1 extends to a model of the Isabelle package: let G(Γ, p) hold iff Γ
              is the extension of some pset s with g(s, p). This is an INFERENCE, argued in
              docs/tptp-mirror.md (every set quantifier in the exact entries is guarded by g or
              ranges over constructor sets); it is not proved in Isabelle.

Usage:
  python3 scripts/tptp_mirror.py write            # regenerate tptp/problems/
  python3 scripts/tptp_mirror.py run [--only puzzles|replay|models] [--timeout 10]
Provers are the ones bundled with the pinned Isabelle2026 (TOOLS.md); set ISABELLE_HOME or
VAMPIRE / EPROVER to their paths.
"""
import json, os, re, subprocess, sys, time, hashlib, argparse

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROB = os.path.join(ROOT, "tptp", "problems")
OUT = os.path.join(ROOT, "results", "tptp_mirror.jsonl")
IH = os.environ.get("ISABELLE_HOME", "/opt/Isabelle2026")
VAMPIRE = os.environ.get("VAMPIRE", f"{IH}/contrib/vampire-4.8-2/x86_64-linux/vampire")
EPROVER = os.environ.get("EPROVER", f"{IH}/contrib/e-3.2/x86_64-linux/eprover")

# ---------------------------------------------------------------------------------------------
# Signature

TYPES = """\
tff(prp_type, type, prp: $tType).
tff(pfun_type, type, pfun: $tType).
tff(pset_type, type, pset: $tType).
tff(t_type, type, t: prp > $o).
tff(neg_type, type, neg: prp > prp).
tff(conj_type, type, conj: (prp * prp) > prp).
tff(disj_type, type, disj: (prp * prp) > prp).
tff(tr_type, type, tr: prp > prp).
tff(app_type, type, app: (pfun * prp) > prp).
tff(exq_type, type, exq: pfun > prp).
tff(allq_type, type, allq: pfun > prp).
tff(bigconj_type, type, bigconj: pfun > prp).
tff(tot_type, type, tot: pfun > prp).
tff(tt_type, type, tt: prp).
tff(adm_type, type, adm: pfun > $o).
tff(g_type, type, g: (pset * prp) > $o).
tff(mem_type, type, mem: (prp * pset) > $o).
tff(pg_type, type, pg: (prp * prp) > $o).
tff(sub_type, type, sub: (pset * pset) > $o).
tff(ig_type, type, ig: (pset * prp) > $o).
tff(ipg_type, type, ipg: (prp * prp) > $o).
tff(emp_type, type, emp: pset).
tff(s1_type, type, s1: prp > pset).
tff(s2_type, type, s2: (prp * prp) > pset).
tff(inst_type, type, inst: pfun > pset).
tff(sat_type, type, sat: pfun > pset).
tff(ins_type, type, ins: (prp * pset) > pset).
tff(rem_type, type, rem: (pset * prp) > pset).
tff(un_type, type, un: (pset * pset) > pset).
tff(f_id_type, type, f_id: pfun).
tff(f_tr_type, type, f_tr: pfun).
tff(f_em_type, type, f_em: pfun).
tff(f_tem_type, type, f_tem: pfun).
"""

# Background: set theory for the named sets (true in every standard model) and the definitions
# of the defined relations (PG, IG, IPG of Signature.thy). Key -> formula. Only the keys a
# problem uses are emitted.
BG = {
    "ext": "! [S1: pset, S2: pset] : ((! [X: prp] : (mem(X, S1) <=> mem(X, S2))) => S1 = S2)",
    "emp": "! [X: prp] : ~ mem(X, emp)",
    "s1": "! [X: prp, P: prp] : (mem(X, s1(P)) <=> X = P)",
    "s2": "! [X: prp, P: prp, Q: prp] : (mem(X, s2(P, Q)) <=> (X = P | X = Q))",
    "inst": "! [X: prp, F: pfun] : (mem(X, inst(F)) <=> ? [A: prp] : X = app(F, A))",
    "sat": "! [X: prp, F: pfun] : (mem(X, sat(F)) <=> t(app(F, X)))",
    "ins": "! [X: prp, P: prp, S: pset] : (mem(X, ins(P, S)) <=> (X = P | mem(X, S)))",
    "rem": "! [X: prp, S: pset, P: prp] : (mem(X, rem(S, P)) <=> (mem(X, S) & X != P))",
    "un": "! [X: prp, S1: pset, S2: pset] : (mem(X, un(S1, S2)) <=> (mem(X, S1) | mem(X, S2)))",
    "pg": "! [P: prp, Q: prp] : (pg(P, Q) <=> ? [S: pset] : (mem(P, S) & g(S, Q)))",
    "sub": "! [S1: pset, S2: pset] : (sub(S1, S2) <=> ! [X: prp] : (mem(X, S1) => mem(X, S2)))",
    # IG (decision D1): G Γ q and every member of Γ outside any other full ground Δ of q has a
    # full ground inside Δ.
    "ig": ("! [S: pset, Q: prp] : (ig(S, Q) <=> (g(S, Q) & ! [D: pset] : (g(D, Q) => "
           "! [P: prp] : ((mem(P, S) & ~ mem(P, D)) => ? [D2: pset] : (sub(D2, D) & g(D2, P))))))"),
    "ipg": "! [P: prp, Q: prp] : (ipg(P, Q) <=> ? [S: pset] : (mem(P, S) & ig(S, Q)))",
}
BG_DEPS = {"ig": ["sub"], "ipg": ["ig"]}

# ---------------------------------------------------------------------------------------------
# Entries. id -> (fidelity, [formulas], [background keys], note)

def E(fid, fs, bg=(), note=""):
    return {"fid": fid, "ax": list(fs), "bg": list(bg), "note": note}

BETA_BODY = {"f_id": "{P}", "f_tr": "tr({P})", "f_em": "disj({P}, neg({P}))",
             "f_tem": "disj(tr({P}), neg(tr({P})))"}

ENTRIES = {
    "FACT": E("exact", ["! [S: pset, P: prp] : (g(S, P) => (t(P) & ! [Q: prp] : (mem(Q, S) => t(Q))))"]),
    "N1": E("exact", ["? [S: pset, P: prp] : g(S, P)"]),
    "NOT.N1": E("exact", ["~ ? [S: pset, P: prp] : g(S, P)"], note="level N0: nothing grounds anything"),
    # IRR, ASYM, TRANS, AMALG
    "IRR.F": E("exact", ["! [S: pset, C: prp] : (g(S, C) => ~ mem(C, S))"]),
    "IRR.MEM": E("exact", ["! [S: pset, C: prp] : ((g(S, C) & mem(C, S)) => "
                           "! [B: prp] : (t(B) => g(ins(B, rem(S, C)), C)))"], ["ins", "rem", "ext"]),
    "IRR.W": E("none", [], note="vacW quantifies over formulas and environments (formula layer)"),
    "ASYM.ANTI": E("exact", ["! [P: prp, Q: prp] : ((pg(P, Q) & pg(Q, P)) => P = Q)"], ["pg"]),
    "ASYM.P": E("exact", ["! [P: prp, Q: prp] : (pg(P, Q) => ~ pg(Q, P))"], ["pg"]),
    "TRANS.P": E("exact", ["! [P: prp, Q: prp, R: prp] : ((pg(P, Q) & pg(Q, R)) => pg(P, R))"], ["pg"]),
    "TRANS.CUT": E("weakened", ["! [S: pset, Q: prp, P: prp, H: pset] : ((g(S, Q) & mem(P, S) & g(H, P)) "
                                "=> g(un(rem(S, P), H), Q))"], ["un", "rem", "ext"],
                   "only the cut of one member (Δ = {p}); the Isabelle entry quantifies over a function H from Δ to sets"),
    "AMALG.FIN": E("exact", ["! [S1: pset, S2: pset, P: prp] : ((g(S1, P) & g(S2, P)) => g(un(S1, S2), P))"],
                   ["un", "ext"]),
    "AMALG.INF": E("finite", ["! [S1: pset, S2: pset, P: prp] : ((g(S1, P) & g(S2, P)) => g(un(S1, S2), P))"],
                   ["un", "ext"], "two-membered families only (= AMALG.FIN); exact on finite models"),
    # classical truth, truth schema, identities
    "CL.PROP": E("exact", ["! [P: prp, Q: prp] : ((t(neg(P)) <=> ~ t(P)) & (t(conj(P, Q)) <=> (t(P) & t(Q))) "
                           "& (t(disj(P, Q)) <=> (t(P) | t(Q))))"]),
    "CL.QUANT": E("exact", ["! [F: pfun] : ((t(exq(F)) <=> ? [A: prp] : t(app(F, A))) "
                            "& (t(allq(F)) <=> ! [A: prp] : t(app(F, A))) "
                            "& (t(bigconj(F)) <=> ! [Q: prp] : (t(app(F, Q)) => t(Q))))"]),
    "SK.PROP": E("exact", ["! [P: prp, Q: prp] : (~ (t(P) & t(neg(P))) & (t(neg(neg(P))) <=> t(P)) "
                           "& (t(conj(P, Q)) <=> (t(P) & t(Q))) & (t(neg(conj(P, Q))) <=> (t(neg(P)) | t(neg(Q)))) "
                           "& (t(disj(P, Q)) <=> (t(P) | t(Q))) & (t(neg(disj(P, Q))) <=> (t(neg(P)) & t(neg(Q)))))"]),
    "SK.QUANT": E("exact", ["! [F: pfun] : ((t(exq(F)) <=> ? [A: prp] : t(app(F, A))) "
                            "& (t(neg(exq(F))) <=> ! [A: prp] : t(neg(app(F, A)))) "
                            "& (t(allq(F)) <=> ! [A: prp] : t(app(F, A))) "
                            "& (t(neg(allq(F))) <=> ? [A: prp] : t(neg(app(F, A)))))"]),
    "TS.KF": E("exact", ["! [P: prp] : ((t(tr(P)) <=> t(P)) & (t(neg(tr(P))) <=> t(neg(P))))"]),
    "TS.FULL": E("exact", ["! [P: prp] : (t(tr(P)) <=> t(P))"]),
    "TS.ID": E("exact", ["! [P: prp] : tr(P) = P"]),
    "TS.TYPED": E("none", [], note="restricted to closed truth-free formulas (formula layer)"),
    "TS.T3": E("none", [], note="restricted to closed formulas that mention truth (formula layer)"),
    "ID.AC": E("exact", ["! [P: prp, Q: prp, R: prp] : (conj(P, Q) = conj(Q, P) & disj(P, Q) = disj(Q, P) "
                         "& conj(P, conj(Q, R)) = conj(conj(P, Q), R) & disj(P, disj(Q, R)) = disj(disj(P, Q), R) "
                         "& conj(P, P) = P & disj(P, P) = P)"]),
    "ID.DN": E("exact", ["! [P: prp] : neg(neg(P)) = P"]),
    # introduction principles
    "CONJ.BIN": E("exact", ["! [P: prp, Q: prp] : ((t(P) & t(Q)) => g(s2(P, Q), conj(P, Q)))"], ["s2", "ext"]),
    "CONJ.INF": E("exact", ["! [F: pfun] : ((adm(F) & (? [X: prp] : mem(X, sat(F))) "
                            "& ! [Q: prp] : (mem(Q, sat(F)) => t(Q))) => g(sat(F), bigconj(F)))"], ["sat", "ext"]),
    "CONJ.GRAIN": E("exact", ["! [P: prp, Q: prp, P2: prp, Q2: prp] : ((t(conj(P, Q)) & conj(P, Q) = conj(P2, Q2)) "
                              "=> s2(P, Q) = s2(P2, Q2))",
                              "! [F: pfun, F2: pfun] : ((adm(F) & adm(F2) & (! [Q: prp] : (mem(Q, sat(F)) => t(Q))) "
                              "& (! [Q: prp] : (mem(Q, sat(F2)) => t(Q))) & bigconj(F) = bigconj(F2)) => sat(F) = sat(F2))"],
                    ["s2", "sat", "ext"]),
    "DISJ.ONE": E("exact", ["! [P: prp, Q: prp] : ((t(P) => g(s1(P), disj(P, Q))) & (t(Q) => g(s1(Q), disj(P, Q))))"],
                  ["s1", "ext"]),
    "DISJ.BOTH": E("exact", ["! [P: prp, Q: prp] : ((t(P) & t(Q)) => g(s2(P, Q), disj(P, Q)))"], ["s2", "ext"]),
    "DISJ.PART": E("exact", ["! [P: prp, Q: prp] : ((t(P) => pg(P, disj(P, Q))) & (t(Q) => pg(Q, disj(P, Q))))"],
                   ["pg"]),
    "DISJ.WEAK": E("exact", ["! [P: prp, Q: prp] : (t(disj(P, Q)) => (pg(P, disj(P, Q)) | pg(Q, disj(P, Q))))"],
                   ["pg"]),
    "NEG.DN": E("exact", ["! [P: prp] : (t(P) => g(s1(P), neg(neg(P))))"], ["s1", "ext"]),
    "NEG.DM": E("exact", ["! [P: prp, Q: prp] : ((t(neg(P)) => g(s1(neg(P)), neg(conj(P, Q)))) "
                          "& (t(neg(Q)) => g(s1(neg(Q)), neg(conj(P, Q)))) "
                          "& ((t(neg(P)) & t(neg(Q))) => g(s2(neg(P), neg(Q)), neg(disj(P, Q)))))"],
                ["s1", "s2", "ext"]),
    "NEG.ALL": E("exact", ["! [F: pfun, A: prp] : ((adm(F) & t(neg(app(F, A)))) => g(s1(neg(app(F, A))), neg(allq(F))))"],
                 ["s1", "ext"]),
    "EX.FULL": E("exact", ["! [F: pfun, A: prp] : ((adm(F) & t(app(F, A))) => g(s1(app(F, A)), exq(F)))"],
                 ["s1", "ext"]),
    "EX.PART": E("exact", ["! [F: pfun, A: prp] : ((adm(F) & t(app(F, A))) => pg(app(F, A), exq(F)))"], ["pg"]),
    "EX.WEAK": E("exact", ["! [F: pfun] : ((adm(F) & t(exq(F))) => ? [A: prp] : pg(app(F, A), exq(F)))"], ["pg"]),
    "EX.PRED": E("none", [], note="restricted to closed level-0 formulas (formula layer)"),
    "EX.LEV": E("none", [], note="restricted by quantifier level of formulas (formula layer)"),
    "ALL.PART": E("exact", ["! [F: pfun, A: prp] : ((adm(F) & ! [B: prp] : t(app(F, B))) => pg(app(F, A), allq(F)))"],
                  ["pg"]),
    "ALL.INST": E("exact", ["! [F: pfun] : ((adm(F) & ! [A: prp] : t(app(F, A))) => g(inst(F), allq(F)))"],
                  ["inst", "ext"]),
    "ALL.TOT": E("exact", ["! [F: pfun] : ((adm(F) & ! [A: prp] : t(app(F, A))) "
                           "=> (t(tot(F)) & g(ins(tot(F), inst(F)), allq(F))))"], ["ins", "inst", "ext"]),
    "TR.TYPED": E("none", [], note="restricted to closed truth-free formulas (formula layer)"),
    "TR.PART": E("exact", ["! [P: prp] : (t(P) => pg(P, tr(P)))"], ["pg"]),
    "TR.PART.A": E("exact", ["! [P: prp] : (t(tr(P)) => pg(P, tr(P)))"], ["pg"]),
    "TR.FULL": E("exact", ["! [P: prp] : (t(P) => g(s1(P), tr(P)))"], ["s1", "ext"]),
    "TR.NEG": E("exact", ["! [P: prp] : (t(neg(P)) => g(s1(neg(P)), neg(tr(P))))"], ["s1", "ext"]),
    "TR.STAR": E("exact", ["! [P: prp] : ~ pg(neg(tr(P)), P)"], ["pg"]),  # D15
    # empty and infinitary grounds
    "EMPTY.NONE": E("exact", ["! [P: prp] : ~ g(emp, P)"], ["emp", "ext"]),
    "EMPTY.SOME": E("exact", ["? [P: prp] : g(emp, P)"], ["emp", "ext"]),
    "FIN.FIN": E("finite", [], note="finiteness is not first-order; holds in every finite model, omitted from refutations"),
    "FIN.B3": E("exact", ["! [S: pset, P: prp] : (g(S, P) => ? [A: prp, B: prp, C: prp] : "
                          "! [X: prp] : (mem(X, S) => (X = A | X = B | X = C)))"]),
    # comprehension and witnesses (formula layer: the witnesses are opaque constants)
    "C1": E("witness", ["! [F: pfun] : (adm(F) <=> (F = f_id | F = f_tr | F = f_em | F = f_tem))"],
            note="the four witnesses are constants; that they are lam-terms is not translated"),
    "C2": E("weakened", ["adm(f_id) & adm(f_tr) & adm(f_em) & adm(f_tem)"],
            note="only that the four C1 witnesses are admissible (Order.thy, decision D9); the rest is the formula layer"),
    "C3d": E("weakened", ["adm(f_id) & adm(f_tr) & adm(f_em) & adm(f_tem)"],
             note="only that the four C1 witnesses are admissible (Order.thy, decision D9); the rest is the formula layer"),
    "C3s": E("weakened", ["! [F: pfun] : adm(F)",
                          "! [A: prp] : ? [F: pfun] : ! [X: prp] : app(F, X) = A",
                          "? [F: pfun] : ! [X: prp] : app(F, X) = X",
                          "! [S: pset, A: prp, B: prp] : ? [F: pfun] : ! [X: prp] : "
                          "((mem(X, S) => app(F, X) = A) & (~ mem(X, S) => app(F, X) = B))"],
             note="'every function is admissible', and 'every function prp => prp is some app f' only for constant "
                  "functions, the identity, and functions defined by cases on a set; further instances a proof needs "
                  "are added to its problem and named in its header"),
    "W.ID": E("witness", ["adm(f_id)"]), "W.TR": E("witness", ["adm(f_tr)"]),
    "W.EM": E("witness", ["adm(f_em)"]), "W.TEM": E("witness", ["adm(f_tem)"]),
    "BETA.ID": E("weakened", [f"! [P: prp] : app({f}, P) = {b.format(P='P')}" for f, b in BETA_BODY.items()],
                 note="the four instances at the C1 witnesses only"),
    "BETA.GROUND": E("weakened", [f"! [P: prp] : (t({b.format(P='P')}) => (app({f}, P) != {b.format(P='P')} "
                                  f"& g(s1({b.format(P='P')}), app({f}, P))))" for f, b in BETA_BODY.items()],
                     ["s1", "ext"], "the four instances at the C1 witnesses only"),
    # immediate ground (D1)
    "IMM.CONJ": E("exact", ["! [F: pfun] : ((adm(F) & ! [R: prp] : (mem(R, sat(F)) => t(R))) "
                            "=> ! [P: prp] : (ipg(P, bigconj(F)) <=> mem(P, sat(F))))"], ["ipg", "sat", "ext"]),
    "IMM.FRITZ7": E("exact", [
        "! [P: prp, Q: prp] : ((t(P) & t(Q)) => (ipg(P, conj(P, Q)) & ipg(Q, conj(P, Q))))",
        "! [R: prp, P: prp, Q: prp] : (ipg(R, conj(P, Q)) => (R = P | R = Q))",
        "! [P: prp, Q: prp] : (t(disj(P, Q)) => (ipg(P, disj(P, Q)) | ipg(Q, disj(P, Q))))",
        "! [R: prp, P: prp, Q: prp] : (ipg(R, disj(P, Q)) => (R = P | R = Q))",
        "! [F: pfun, X: prp] : ((adm(F) & t(allq(F))) => ipg(app(F, X), allq(F)))",
        "! [F: pfun, Q: prp] : ((adm(F) & ipg(Q, allq(F)) & ! [X: prp] : Q != app(F, X)) => Q = tt)",
        "~ (! [P: prp, Q: prp] : ((t(P) & t(Q)) => ipg(P, Q)))"], ["ipg"]),
}

FOR_MODELS = {"exact", "finite"}


def bg_closure(keys):
    out, todo = [], list(keys)
    while todo:
        k = todo.pop()
        if k in out:
            continue
        out.append(k)
        todo += BG_DEPS.get(k, [])
    return [k for k in BG if k in out]  # stable order


def uses_pg(fs):
    return any(re.search(r"\bpg\(", f) for f in fs)


def problem(name, entries, extra=(), comment="", status=None):
    """TFF problem text for FACT + entries + extra instance axioms. Returns (text, info)."""
    pk = ["FACT"] + [e for e in entries if e != "FACT"]
    ax, bg, used, omitted = [], [], [], []
    for e in pk:
        d = ENTRIES[e]
        if not d["ax"]:
            omitted.append(e)
            continue
        used.append(e)
        for i, f in enumerate(d["ax"]):
            ax.append((f"{e.lower().replace('.', '_')}_{i}", f))
        bg += d["bg"]
    for i, (lbl, f, b) in enumerate(extra):
        ax.append((lbl, f))
        bg += b
    allf = " ".join(f for _, f in ax)
    if re.search(r"\bpg\(", allf):
        bg.append("pg")
    if re.search(r"\bipg\(", allf):
        bg.append("ipg")
    if re.search(r"\bsub\(", allf):
        bg.append("sub")
    for k, pat in [("emp", r"\bemp\b"), ("s1", r"\bs1\("), ("s2", r"\bs2\("), ("inst", r"\binst\("),
                   ("sat", r"\bsat\("), ("ins", r"\bins\("), ("rem", r"\brem\("), ("un", r"\bun\(")]:
        if re.search(pat, allf):
            bg += [k, "ext"]
    bgk = bg_closure(bg)
    lines = [f"% Ground Map TPTP mirror: {name}", "% Generated by scripts/tptp_mirror.py. Do not edit by hand."]
    if comment:
        lines += ["% " + l for l in comment.splitlines()]
    lines.append(f"% Entries: {', '.join(pk)}")
    lines.append("% Fidelity: " + ", ".join(f"{e}={ENTRIES[e]['fid']}" for e in pk))
    if omitted:
        lines.append(f"% Omitted (no first-order rendering): {', '.join(omitted)}")
    if status:
        lines.append(f"% Status: {status}")
    lines.append(TYPES)
    for k in bgk:
        lines.append(f"tff(bg_{k}, axiom, {BG[k]}).")
    for lbl, f in ax:
        lines.append(f"tff({lbl}, axiom, {f}).")
    info = {"entries": pk, "used": used, "omitted": omitted, "bg": bgk,
            "fidelity": {e: ENTRIES[e]["fid"] for e in pk}, "extra": [l for l, _, _ in extra]}
    return "\n".join(lines) + "\n", info


# ---------------------------------------------------------------------------------------------
# Problems

# Comprehension instances used by Fritz's arguments. Each is implied, in every standard model,
# by C3s together with Isabelle's own set comprehension (every set of propositions exists).
CASES = ("c3s_cases", "! [S: pset, A: prp, B: prp] : ? [F: pfun] : ! [P: prp] : "
         "((mem(P, S) => app(F, P) = A) & (~ mem(P, S) => app(F, P) = B))", [])
DIAG = ("set_diag", "? [D: pset] : ! [P: prp] : (mem(P, D) <=> (t(P) & ? [X: pset, F: pfun] : "
        "((! [Y: prp] : (mem(Y, X) => t(Y))) & sat(F) = X & bigconj(F) = P & ~ mem(P, X))))", ["sat", "ext"])
RUSSELL_IPG = ("set_r315", "? [R: pset] : ! [P: prp] : (mem(P, R) <=> (t(P) & ~ ipg(P, P)))", [])
RUSSELL_IPG_FREE = ("set_r315", "? [R: pset] : ! [P: prp] : (mem(P, R) <=> (t(P) & ~ ipg(P, P)))", [])

# Fritz 2022 sect. 2.4. hc, hd and phi of isabelle/Fritz_Main.thy, written out for two
# propositions A and B (Fritz's two distinct truths, which the prover must find itself).
def _sq(x): return f"conj({x}, {x})"
def _hc(x, y): return f"conj(conj(conj(A, B), {_sq(x)}), conj({_sq('A')}, {_sq(y)}))"
def _hd(x, y): return f"disj(conj(conj(A, B), {_sq(x)}), conj({_sq('A')}, {_sq(y)}))"
def _phi(m, p): return _hd(_hc(p, _hd(f"app({m}, {p})", f"neg(app({m}, {p}))")), f"neg({p})")
PHI = ("c3s_phi", f"! [A: prp, B: prp, M: pfun] : ? [G: pfun] : ! [P: prp] : app(G, P) = {_phi('M', 'P')}", [])
DIAG_MAIN = ("set_diag_main", "! [A: prp, B: prp] : ? [D: pset] : ! [P: prp] : (mem(P, D) <=> (t(P) & "
             "? [X: pset, M: pfun, G: pfun] : ((! [Y: prp] : (mem(Y, X) => t(Y))) "
             "& (! [Y: prp] : ((mem(Y, X) => app(M, Y) = A) & (~ mem(Y, X) => app(M, Y) = neg(A)))) "
             f"& (! [Y: prp] : app(G, Y) = {_phi('M', 'Y')}) & allq(G) = P & ~ mem(P, X))))", [])


def puzzles(reg):
    """Registry targets expected refuted, and the other checked puzzle theorems."""
    out = []
    for t in reg["puzzles"]["targets"]:
        exp = str(t.get("expected", t.get("status", "")))
        pk = t["package"]
        if t["id"] in ("P.FRITZ.CANTOR", "P.FRITZ.MAIN"):
            continue
        if "refuted" not in str(t.get("status", "")) and "refuted" not in exp:
            continue
        out.append({"name": t["id"], "entries": pk, "extra": [], "expect": "unsat",
                    "isabelle": "isabelle/Puzzle_Packages.thy"})
    out.append({"name": "P.FRITZ.CANTOR", "entries": ["C3s", "CL.PROP", "CL.QUANT", "IMM.CONJ"],
                "extra": [DIAG], "expect": "unsat", "isabelle": "fritz_cantor_imm (isabelle/Signature.thy)",
                "comment": "Fritz 2022 pp. 306-307. C3s is second-order. Its translation includes the instance the Isabelle\n"
                           "proof uses (functions defined by cases on a set); the problem adds the diagonal set, an\n"
                           "instance of Isabelle's set comprehension. See docs/tptp-mirror.md."})
    out.append({"name": "P.FRITZ.CANTOR.GENERIC", "entries": ["C3s", "CL.PROP", "CL.QUANT", "IMM.CONJ"],
                "extra": [DIAG], "expect": "unsat", "generic_ipg": True,
                "isabelle": "fritz_cantor_imm (isabelle/Signature.thy)",
                "comment": "As P.FRITZ.CANTOR, with IPG left uninterpreted (no definition from g). A refutation here\n"
                           "holds for every relation in IPG's place, as in Fritz's own generic statement."})
    out.append({"name": "FRITZ.P315", "entries": ["C3s", "CL.PROP", "CL.QUANT", "IMM.CONJ"],
                "extra": [RUSSELL_IPG], "expect": "unsat", "isabelle": "fritz_p315_imm (isabelle/Signature.thy)",
                "comment": "Fritz 2022 p. 315, the predicative variant: the conjunction of the truths that are not\n"
                           "immediate partial grounds of themselves. Added instance: the set R (set comprehension)."})
    out.append({"name": "P.FRITZ.MAIN.NOINST", "entries": ["C3s", "CL.PROP", "CL.QUANT", "IMM.FRITZ7"],
                "extra": [], "expect": "unknown-or-sat", "isabelle": "fritz_main_imm (isabelle/Fritz_Main.thy)",
                "comment": "Fritz 2022 sect. 2.4 without the two added instances of P.FRITZ.MAIN. Not expected to be refuted.\n"
                           "Included to show that the instances carry the argument."})
    out.append({"name": "P.FRITZ.MAIN", "entries": ["C3s", "CL.PROP", "CL.QUANT", "IMM.FRITZ7"],
                "extra": [PHI, DIAG_MAIN], "expect": "unsat-or-unknown", "isabelle": "fritz_main_imm (isabelle/Fritz_Main.thy)",
                "comment": "Fritz 2022 sect. 2.4, pp. 308-310. Besides the cases instance of C3s's translation, two instances\n"
                           "read off the Isabelle proof: the function phi(m, -) of p. 309 for each m (C3s), and the\n"
                           "diagonal set of p. 308 (Isabelle's set comprehension)."})
    out.append({"name": "P.FRITZ2020.BETAG", "entries": ["ASYM.P", "BETA.GROUND", "C1", "CL.QUANT", "EX.FULL"],
                "extra": [], "expect": "unsat", "isabelle": "fritz2020_betaG_asym_package (isabelle/Fritz2020_Checks.thy)"})
    # Controls: each refuted puzzle with the entry that closes the circle dropped. A model (or no
    # refutation) shows that the rest of the problem, background axioms and comprehension
    # instances included, is not already inconsistent.
    drop = {"P.FRITZ.CANTOR": "IMM.CONJ", "P.FRITZ.CANTOR.GENERIC": "IMM.CONJ", "FRITZ.P315": "IMM.CONJ",
            "P.FRITZ.MAIN": "IMM.FRITZ7", "P.FRITZ2020.BETAG": "ASYM.P"}
    ctrl = []
    for pr in out:
        if pr["expect"] not in ("unsat", "unsat-or-unknown"):
            continue
        d = drop.get(pr["name"], "IRR.F")
        ctrl.append({**pr, "name": pr["name"] + ".CTRL-" + d, "entries": [e for e in pr["entries"] if e != d],
                     "expect": "not-unsat", "control_drops": d})
    return out + ctrl


# ---------------------------------------------------------------------------------------------
# Fritz's main result, step by step. The whole problem (P.FRITZ.MAIN) is beyond the provers'
# reach at the time limits used, so its Isabelle proof (isabelle/Fritz_Main.thy) is mirrored
# lemma by lemma: each step is a TPTP problem whose axioms are the locale fritz7 (for an
# uninterpreted factive relation ipg and two constants a0, b0) and the earlier steps, and whose
# conjecture is the next lemma. The decomposition is Isabelle's; each step is checked again by
# the first-order provers from this file's own translation.

def _lsq(x): return f"conj({x}, {x})"
def _lhc(x, y): return f"conj(conj(conj(a0, b0), {_lsq(x)}), conj({_lsq('a0')}, {_lsq(y)}))"
def _lhd(x, y): return f"disj(conj(conj(a0, b0), {_lsq(x)}), conj({_lsq('a0')}, {_lsq(y)}))"
def _lphi(m, p): return _lhd(_lhc(p, _lhd(f"app({m}, {p})", f"neg(app({m}, {p}))")), f"neg({p})")

FRITZ7_LOCALE = [
    ("fact_r", "! [P: prp, Q: prp] : (ipg(P, Q) => (t(P) & t(Q)))"),
    ("cl_neg", "! [P: prp] : (t(neg(P)) <=> ~ t(P))"),
    ("cl_conj", "! [P: prp, Q: prp] : (t(conj(P, Q)) <=> (t(P) & t(Q)))"),
    ("cl_disj", "! [P: prp, Q: prp] : (t(disj(P, Q)) <=> (t(P) | t(Q)))"),
    ("cl_all", "! [F: pfun] : (t(allq(F)) <=> ! [X: prp] : t(app(F, X)))"),
    ("a1", "! [P: prp, Q: prp] : ((t(P) & t(Q)) => (ipg(P, conj(P, Q)) & ipg(Q, conj(P, Q))))"),
    ("a2", "! [R: prp, P: prp, Q: prp] : (ipg(R, conj(P, Q)) => (R = P | R = Q))"),
    ("o1", "! [P: prp, Q: prp] : (t(disj(P, Q)) => (ipg(P, disj(P, Q)) | ipg(Q, disj(P, Q))))"),
    ("o2", "! [R: prp, P: prp, Q: prp] : (ipg(R, disj(P, Q)) => (R = P | R = Q))"),
    ("u1", "! [F: pfun, X: prp] : (t(allq(F)) => ipg(app(F, X), allq(F)))"),
    ("u2", "! [F: pfun, Q: prp] : ((ipg(Q, allq(F)) & ! [X: prp] : Q != app(F, X)) => Q = tt)"),
    ("ta", "t(a0)"), ("tb", "t(b0)"), ("ab", "a0 != b0"),
]
FRITZ7_STEPS = [
    ("sq_inj", f"! [X: prp, Y: prp] : ((t(X) & {_lsq('X')} = {_lsq('Y')}) => X = Y)"),
    ("ab_not_sq", f"! [C: prp] : conj(a0, b0) != {_lsq('C')}"),
    ("left_ne_right", f"! [X: prp, Y: prp] : ((t(X) | t(Y)) => conj(conj(a0, b0), {_lsq('X')}) != "
                      f"conj({_lsq('a0')}, {_lsq('Y')}))"),
    ("left_inj", f"! [X: prp, X2: prp] : ((t(X) & conj(conj(a0, b0), {_lsq('X')}) = conj(conj(a0, b0), {_lsq('X2')})) "
                 "=> X = X2)"),
    ("right_inj", f"! [Y: prp, Y2: prp] : ((t(Y) & conj({_lsq('a0')}, {_lsq('Y')}) = conj({_lsq('a0')}, {_lsq('Y2')})) "
                  "=> Y = Y2)"),
    ("hc_inj", f"! [X: prp, Y: prp, X2: prp, Y2: prp] : ((t(X) & t(Y) & {_lhc('X', 'Y')} = {_lhc('X2', 'Y2')}) "
               "=> (X = X2 & Y = Y2))"),
    ("hd_left", f"! [X: prp, Y: prp, X2: prp, Y2: prp] : ((t(X) & ~ t(Y) & {_lhd('X', 'Y')} = {_lhd('X2', 'Y2')}) "
                "=> X = X2)"),
    ("hd_right", f"! [X: prp, Y: prp, X2: prp, Y2: prp] : ((t(Y) & ~ t(X) & {_lhd('X', 'Y')} = {_lhd('X2', 'Y2')}) "
                 "=> Y = Y2)"),
    ("t_phi", f"! [M: pfun, P: prp] : t({_lphi('M', 'P')})"),
    ("l_phi", f"! [M: pfun, M2: pfun, P: prp, Q: prp] : ((t(P) & {_lphi('M', 'P')} = {_lphi('M2', 'Q')}) "
              "=> (t(app(M, P)) <=> t(app(M2, P))))"),
    ("s_psi", f"~ ? [G1: pfun, G2: pfun, M: pfun, M2: pfun, P: prp] : ((! [Y: prp] : app(G1, Y) = {_lphi('M', 'Y')}) "
              f"& (! [Y: prp] : app(G2, Y) = {_lphi('M2', 'Y')}) & allq(G1) = allq(G2) & t(P) & t(app(M, P)) "
              "& ~ t(app(M2, P)))"),
    ("psi_inj", "! [X: pset, Y: pset, M1: pfun, M2: pfun, G1: pfun, G2: pfun] : (("
                "(! [Z: prp] : (mem(Z, X) => t(Z))) & (! [Z: prp] : (mem(Z, Y) => t(Z))) "
                "& (! [Z: prp] : ((mem(Z, X) => app(M1, Z) = a0) & (~ mem(Z, X) => app(M1, Z) = neg(a0)))) "
                "& (! [Z: prp] : ((mem(Z, Y) => app(M2, Z) = a0) & (~ mem(Z, Y) => app(M2, Z) = neg(a0)))) "
                f"& (! [Z: prp] : app(G1, Z) = {_lphi('M1', 'Z')}) & (! [Z: prp] : app(G2, Z) = {_lphi('M2', 'Z')}) "
                "& allq(G1) = allq(G2)) => X = Y)"),
    ("cantor", "$false"),
]
FRITZ7_CANTOR_INST = [
    ("c3s_cases", "! [S: pset, A: prp, B: prp] : ? [F: pfun] : ! [P: prp] : "
                  "((mem(P, S) => app(F, P) = A) & (~ mem(P, S) => app(F, P) = B))"),
    ("c3s_phi", f"! [M: pfun] : ? [G: pfun] : ! [P: prp] : app(G, P) = {_lphi('M', 'P')}"),
    ("set_diag_main", "? [D: pset] : ! [P: prp] : (mem(P, D) <=> (t(P) & "
                      "? [X: pset, M: pfun, G: pfun] : ((! [Y: prp] : (mem(Y, X) => t(Y))) "
                      "& (! [Y: prp] : ((mem(Y, X) => app(M, Y) = a0) & (~ mem(Y, X) => app(M, Y) = neg(a0)))) "
                      f"& (! [Y: prp] : app(G, Y) = {_lphi('M', 'Y')}) & allq(G) = P & ~ mem(P, X))))"),
    ("bg_ext", BG["ext"]),
]
FRITZ7_GLUE = [
    ("two_truths", ["cl_neg", "cl_conj", "a1"], ["nt"],
     "? [A: prp, B: prp] : (t(A) & t(B) & A != B)"),
]


def fritz_main_steps():
    """[(file name, text, meta)]"""
    hdr = TYPES + "tff(a0_type, type, a0: prp).\ntff(b0_type, type, b0: prp).\n"
    loc = dict(FRITZ7_LOCALE)
    out = []
    # glue 1: two distinct truths (lemma two_truths), from CL_neg, CL_conj, A1 and (nt)
    body = [f"tff({k}, axiom, {loc[k]})." for k in ("fact_r", "cl_neg", "cl_conj", "a1")]
    body.append("tff(nt, axiom, ~ (! [P: prp, Q: prp] : ((t(P) & t(Q)) => ipg(P, Q)))).")
    body.append("tff(goal, conjecture, ? [A: prp, B: prp] : (t(A) & t(B) & A != B)).")
    out.append(("fritz_main__00_two_truths.p", body, "two_truths"))
    # glue 2: the defined IPG is factive (lemma IPG_fact)
    body = [f"tff(fact, axiom, {ENTRIES['FACT']['ax'][0]}).", f"tff(bg_sub, axiom, {BG['sub']}).",
            f"tff(bg_ig, axiom, {BG['ig']}).", f"tff(bg_ipg, axiom, {BG['ipg']}).",
            "tff(goal, conjecture, " + loc["fact_r"] + ")."]
    out.append(("fritz_main__01_ipg_fact.p", body, "IPG_fact"))
    done = []
    for i, (nm, st) in enumerate(FRITZ7_STEPS):
        body = [f"tff({k}, axiom, {f})." for k, f in FRITZ7_LOCALE]
        body += [f"tff(lemma_{k}, axiom, {f})." for k, f in done]
        if nm == "cantor":
            # premise selection: the Cantorian step of fritz_main_generic uses only these (a
            # refutation from a subset of the axioms is a refutation from all of them)
            body = [f"tff(cl_all, axiom, {loc['cl_all']})."]
            body += [f"tff(lemma_{k}, axiom, {f})." for k, f in done if k in ("t_phi", "psi_inj")]
        if nm == "psi_inj":
            body.append(f"tff(bg_ext, axiom, {BG['ext']}).")
        if nm == "cantor":
            body += [f"tff({k}, axiom, {f})." for k, f in FRITZ7_CANTOR_INST]
            body += [f"tff(bg_{k}, axiom, {BG[k]})." for k in ("sat",)] if False else []
        role = "conjecture" if st != "$false" else None
        if role:
            body.append(f"tff(goal, conjecture, {st}).")
        out.append((f"fritz_main__{i + 2:02d}_{nm}.p", body, nm))
        done.append((nm, st))
    res = []
    for fn, body, nm in out:
        text = ("% Ground Map TPTP mirror: Fritz 2022 sect. 2.4, step " + nm + " (isabelle/Fritz_Main.thy)\n"
                "% Generated by scripts/tptp_mirror.py. Do not edit by hand.\n" + hdr + "\n".join(body) + "\n")
        res.append((fn, text, {"name": "FRITZ.MAIN." + nm, "group": "fritz_main", "entries": [],
                               "expect": "unsat", "omitted": [], "fidelity": {}, "isabelle": "isabelle/Fritz_Main.thy"}))
    return res


def translated(key):
    """False for packages with an entry the mirror does not translate (family ITER, D32)."""
    return all(e in ENTRIES for e in key.split(",") if e)


def replay_problems():
    rows = [json.loads(l) for l in open(os.path.join(ROOT, "results", "replay.jsonl")) if l.strip()]
    out = []
    for r in rows:
        if not r.get("replayed") or not translated(r["checked_key"]):
            continue
        pk = [e for e in r["checked_key"].split(",") if e]
        if r["class"] == "refuted-at-N1":
            pk = pk + ["N1"]
        out.append({"name": "R." + hashlib.sha1(",".join(pk).encode()).hexdigest()[:10], "key": r["checked_key"],
                    "class": r["class"], "entries": pk, "extra": [], "expect": "unsat",
                    "isabelle": "isabelle/Results_Refutations.thy"})
    return out


def model_problems():
    rows = [json.loads(l) for l in open(os.path.join(ROOT, "results", "models_verified.jsonl")) if l.strip()]
    # a record of level N0 is a model in which nothing grounds anything (verify_models.py);
    # the others are models with N1
    keys = [(frozenset(e for e in r["key"].split(",") if e), "NOT.N1" if r.get("level") == "N0" else "N1")
            for r in rows if r.get("verified") and translated(r["key"])]
    ok = [(k, lv) for k, lv in keys if all(ENTRIES[e]["fid"] in FOR_MODELS for e in k)]
    maximal = [(k, lv) for k, lv in ok if not any(lv == lv2 and k < k2 for k2, lv2 in ok)]
    out = []
    for k, lv in sorted(set(maximal), key=lambda x: (x[1], -len(x[0]), sorted(x[0]))):
        pk = sorted(k) + [lv]
        out.append({"name": "M." + hashlib.sha1(",".join(pk).encode()).hexdigest()[:10], "key": ",".join(sorted(k)),
                    "entries": pk, "extra": [], "expect": "sat", "isabelle": "results/models_verified.jsonl"})
    return out, len(keys), len(ok)


# ---------------------------------------------------------------------------------------------
# Provers

SZS = re.compile(r"SZS status (\w+)")


CRASH_RETRIES = 5


def run(cmd, timeout):
    """One prover call. Vampire 4.8 now and then dies with a segmentation fault and no output when
    the machine is busy, on problems it otherwise solves at once. A prover killed by a signal has
    given no answer, so it is started again, at most CRASH_RETRIES times; a timeout is not."""
    for _ in range(1 + CRASH_RETRIES):
        t0 = time.time()
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 15)
            out, crashed = p.stdout + p.stderr, p.returncode < 0
        except subprocess.TimeoutExpired:
            out, crashed = "", False
        m = SZS.search(out)
        if m or not crashed:
            break
        time.sleep(1)  # crashes come in bursts
    st = m.group(1) if m else "Crashed" if crashed else (
        "Timeout" if time.time() - t0 >= timeout else "Unknown")
    return st, round(time.time() - t0, 2), out


def vampire_refute(path, t):
    return run([VAMPIRE, "--mode", "casc", "-t", str(t), "--proof", "off", path], t)


def eprover_refute(path, t):
    return run([EPROVER, "--auto", "-s", f"--cpu-limit={t}", path], t)


def vampire_model(path, t):
    return run([VAMPIRE, "--mode", "casc_sat", "-t", str(t), "--proof", "off", path], t)


def vampire_fmb(path, t, strategy=None):
    """Finite model building only: a Satisfiable answer comes with a finite model, which the
    model direction needs (FIN.FIN and AMALG.INF are exact on finite models only)."""
    s = ["--fmb_enumeration_strategy", strategy] if strategy else []
    return run([VAMPIRE, "--saturation_algorithm", "fmb"] + s + ["-t", str(t), "--proof", "off", path], t)


UNSAT = {"Unsatisfiable", "Theorem", "ContradictoryAxioms"}
SAT = {"Satisfiable", "CounterSatisfiable"}


def classify(sts):
    s = set(sts)
    if s & UNSAT and s & SAT:
        return "DISAGREE"
    if s & UNSAT:
        return "unsat"
    if s & SAT:
        return "sat"
    return "unknown"


def write_all(reg):
    os.makedirs(PROB, exist_ok=True)
    for f in os.listdir(PROB):
        if f.endswith(".p"):
            os.remove(os.path.join(PROB, f))
    groups = {"puzzles": puzzles(reg), "replay": replay_problems()}
    groups["models"], n_ver, n_ok = model_problems()
    meta = {}
    for gname, probs in groups.items():
        for pr in probs:
            text, info = problem(pr["name"], pr["entries"], pr["extra"], pr.get("comment", ""))
            if pr.get("generic_ipg"):
                text = re.sub(r"tff\(bg_ig,.*\n", "", text)
                text = re.sub(r"tff\(bg_ipg,.*\n", "", text)
                text = re.sub(r"tff\(bg_sub,.*\n", "", text)
                info["bg"] = [k for k in info["bg"] if k not in ("ig", "ipg", "sub")]
            fn = f"{gname}__{pr['name']}.p"
            open(os.path.join(PROB, fn), "w").write(text)
            meta[fn] = {**{k: v for k, v in pr.items() if k not in ("extra",)}, **info, "group": gname}
    for fn, text, m in fritz_main_steps():
        open(os.path.join(PROB, fn), "w").write(text)
        meta[fn] = m
    json.dump(meta, open(os.path.join(PROB, "index.json"), "w"), indent=1, sort_keys=True)
    return meta, n_ver, n_ok


def report(reg, meta):
    """docs/tptp-mirror-results.md, generated from results/tptp_mirror.jsonl and ENTRIES."""
    from collections import Counter
    recs = [json.loads(l) for l in open(OUT) if l.strip()] if os.path.exists(OUT) else []
    by = {r["problem"]: r for r in recs}
    L = ["# TPTP mirror: results (generated)", "",
         f"Generated by `scripts/tptp_mirror.py report` from `results/tptp_mirror.jsonl` and registry "
         f"{reg['registry_version']}. Do not edit by hand. Method and fidelity: [tptp-mirror.md](tptp-mirror.md).", "",
         "*unsat*: Vampire or E reports the problem unsatisfiable (or the conjecture a theorem). *sat*: Vampire's "
         "finite model builder (or, for controls, its satisfiability mode) reports a model. *unknown*: neither "
         "within the time limit; never read as consistent. *DISAGREE*: one prover reports unsat and another sat.", ""]

    def st(r):
        if not r:
            return "not run"
        ps = "; ".join(f"{k} {v[0]} ({v[1]} s)" for k, v in sorted(r["provers"].items()))
        return f"**{r['result']}** - {ps}"


    L += ["## 1. Entries", "", "| Entry | Fidelity | Note |", "|---|---|---|"]
    for e, d in ENTRIES.items():
        L.append(f"| `{e}` | {d['fid']} | {d['note']} |")
    L += ["", "## 2. Published puzzles", "", "| Problem | Isabelle | Expected | Mirror |", "|---|---|---|---|"]
    for fn in sorted(f for f in meta if meta[f]["group"] == "puzzles" and "CTRL" not in f):
        m = meta[fn]
        L.append(f"| `{m['name']}` ([{fn}](../tptp/problems/{fn})) | {m.get('isabelle', '')} | {m['expect']} | {st(by.get(fn))} |")
    L += ["", "Controls: the same problem without the entry that closes the circle. A model or no refutation shows "
          "that the rest of the problem (background axioms and comprehension instances included) is not already "
          "inconsistent.", "", "| Control | Mirror |", "|---|---|"]
    for fn in sorted(f for f in meta if meta[f]["group"] == "puzzles" and "CTRL" in f):
        L.append(f"| `{meta[fn]['name']}` | {st(by.get(fn))} |")
    L += ["", "## 3. Fritz 2022 sect. 2.4, lemma by lemma", "",
          "Each step's axioms are the locale `fritz7` of `isabelle/Fritz_Main.thy` for an uninterpreted factive "
          "relation in place of IPG, with two constants for Fritz's two distinct truths, and the earlier steps; the "
          "conjecture is the next lemma. Steps 00 and 01 connect the locale to the package: two distinct truths "
          "exist, and the defined IPG is factive.", "", "| Step | Mirror |", "|---|---|"]
    for fn in sorted(f for f in meta if meta[f]["group"] == "fritz_main"):
        L.append(f"| [{fn}](../tptp/problems/{fn}) | {st(by.get(fn))} |")
    rp = [by[f] for f in meta if meta[f]["group"] == "replay" and f in by]
    c = Counter(r["result"] for r in rp)
    L += ["", "## 4. Search refutations replayed in Isabelle", "",
          f"{len([f for f in meta if meta[f]['group'] == 'replay'])} refutations checked in "
          "`isabelle/Results_Refutations.thy` (records of `results/replay.jsonl`; for class refuted-at-N1, N1 is "
          "added). Entries without a first-order rendering are omitted, which can only make the problem harder.", "",
          "| Result | Count |", "|---|---|"] + [f"| {k} | {v} |" for k, v in sorted(c.items())]
    miss = sorted((r for r in rp if r["result"] != "unsat"), key=lambda r: r["key"])
    if miss:
        L += ["", "Not refuted by the mirror:", ""]
        for r in miss:
            om = f"; omitted: {', '.join(r['omitted'])}" if r["omitted"] else ""
            wk = [e for e in r["key"].split(",") if e and ENTRIES[e]["fid"] == "weakened"]
            wk = f"; weakened: {', '.join(wk)}" if wk else ""
            L.append(f"- `{r['key']}` - {r['result']}{om}{wk}")
    md = [by[f] for f in meta if meta[f]["group"] == "models" and f in by]
    c = Counter(r["result"] for r in md)
    L += ["", "## 5. Finite models", "",
          "Packages with a Nitpick model re-checked by `scripts/verify_models.py` whose entries are all exact (or "
          "exact on finite models), maximal under inclusion among those. Vampire's finite model builder is asked for a "
          "model of the package with FACT and N1. Such a model extends to a model of the Isabelle package (argument in "
          "tptp-mirror.md, section 4; an INFERENCE, not proved in Isabelle).", "",
          "| Result | Count |", "|---|---|"] + [f"| {k} | {v} |" for k, v in sorted(c.items())]
    bad = [r for r in md if r["result"] != "sat"]
    if bad:
        L += ["", "Without a mirror model:", ""] + [f"- `{r['key']}` - {r['result']}" for r in bad]
    dis = [r for r in recs if r["result"] == "DISAGREE" or (r["expect"] == "unsat" and r["result"] == "sat")
           or (r["expect"] == "sat" and r["result"] == "unsat") or (r["expect"] == "not-unsat" and r["result"] == "unsat")]
    L += ["", "## 6. Disagreements with Isabelle", ""]
    L += ([f"- `{r['problem']}`: expected {r['expect']}, mirror {r['result']}" for r in dis] or ["None."])
    open(os.path.join(ROOT, "docs", "tptp-mirror-results.md"), "w").write("\n".join(L) + "\n")
    return dis


def main():
    import yaml
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["write", "run", "report", "check"])
    ap.add_argument("--only", default=None)
    ap.add_argument("--timeout", type=int, default=10)
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    reg = yaml.safe_load(open(os.path.join(ROOT, "principles", "registry.yaml")))
    meta, n_ver, n_ok = write_all(reg)
    print(f"wrote {len(meta)} problems; models: {n_ver} verified, {n_ok} with exact entries only")
    if a.cmd == "write":
        return
    if a.cmd in ("report", "check"):
        dis = report(reg, meta)
        if a.cmd == "check":
            recs = [json.loads(l) for l in open(OUT) if l.strip()]
            bad = [r["problem"] for r in recs if r["group"] in ("puzzles", "fritz_main") and
                   ((r["expect"] == "unsat" and r["result"] != "unsat")
                    or (r["expect"] in ("not-unsat", "unknown-or-sat") and r["result"] == "unsat")
                    or (r["expect"] == "unsat-or-unknown" and r["result"] == "sat"))]
            if dis or bad:
                print("mirror check FAILED:", [r["problem"] for r in dis] + bad)
                for r in recs:
                    if r["problem"] in bad or r in dis:
                        print(" ", r["problem"], "expected", r["expect"], "got", r["result"], r["provers"])
                sys.exit(1)
            print("mirror check passed")
        return
    from concurrent.futures import ThreadPoolExecutor
    todo = [fn for fn in sorted(meta) if a.only is None or meta[fn]["group"] == a.only]

    def one(fn):
        m = meta[fn]
        path = os.path.join(PROB, fn)
        res = {}
        if m["group"] == "models":
            res["vampire_fmb"] = vampire_fmb(path, a.timeout)[:2]
            if res["vampire_fmb"][0] not in SAT:
                res["vampire_fmb_contour"] = vampire_fmb(path, a.timeout, "contour")[:2]
        elif m["expect"] in ("not-unsat", "unknown-or-sat"):
            # controls: a model settles them; the refutation provers run only if none is found
            res["vampire_sat"] = vampire_model(path, a.timeout)[:2]
            if res["vampire_sat"][0] not in SAT:
                res["vampire"] = vampire_refute(path, a.timeout)[:2]
                res["eprover"] = eprover_refute(path, a.timeout)[:2]
        else:
            res["vampire"] = vampire_refute(path, a.timeout)[:2]
            res["eprover"] = eprover_refute(path, a.timeout)[:2]
            if res["vampire"][0] not in UNSAT and res["eprover"][0] not in UNSAT:
                res["vampire_sat"] = vampire_model(path, a.timeout)[:2]
        cls = classify([v[0] for v in res.values()])
        return {"problem": fn, "group": m["group"], "name": m["name"], "key": m.get("key", ",".join(m["entries"])),
                "expect": m["expect"], "result": cls, "provers": res, "omitted": m["omitted"],
                "fidelity": sorted(set(m["fidelity"].values())), "timeout_s": a.timeout,
                "registry": reg["registry_version"], "date": time.strftime("%Y-%m-%d")}

    with ThreadPoolExecutor(a.jobs) as ex:
        recs = list(ex.map(one, todo))
    old = {}
    if os.path.exists(OUT):
        for l in open(OUT):
            if l.strip():
                r = json.loads(l)
                old[r["problem"]] = r
    for r in recs:
        old[r["problem"]] = r
    with open(OUT, "w") as f:
        for k in sorted(old):
            if k in meta:
                f.write(json.dumps(old[k], sort_keys=True) + "\n")
    from collections import Counter
    print(Counter((r["group"], r["expect"], r["result"]) for r in recs))


if __name__ == "__main__":
    main()
