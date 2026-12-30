#!/usr/bin/env python3
"""Step 4 driver: MARCO-style exploration of the principle lattice.

A package is a set of registry entries. Every query runs in Isabelle2026 against
the session Ground_Map_Checks (heap must be built: isabelle build -b -D isabelle).
For each package P the driver asks, in one batch theory:

  refute:   P ==> False                      (Sledgehammer)
  model:    not (P and N1)                   (Nitpick; a genuine counterexample is a model)
  refuteN1: P and N1 ==> False               (Sledgehammer)
  modelN0:  not (P and not N1)               (Nitpick; a model in which nothing grounds anything)

Classification of a single query:
  refuted        Sledgehammer proof of P ==> False (replayed later as a checked proof)
  finite-model   Nitpick reports a genuine model of P and N1
  refuted-at-N1  P and N1 ==> False proved, P ==> False not proved. This is NOT a
                 consistency claim. The record's field n0_model holds a Nitpick model of
                 P and not N1 if one was found; only then, and once verify_models.py has
                 re-checked it, is P known to be consistent, at level N0 (no grounding
                 fact). Without it, P on its own is unknown.
  iter-vacuous   only for packages with an ITER entry (propositions about ground, D32).
                 Nitpick has a model of P and N1, but none was found that also meets the
                 witness condition below. The package is consistent; the model is not
                 support for the family, because no true ground proposition occurs in it.
  unknown        anything else, including every timeout. Never "consistent".

Witness condition (ITER). For a package with an ITER entry the model query asks for
P and N1 and N_ITER, and also N_ITER_EX if ITER.EX is listed (isabelle/Principles.thy):
some grounding fact has its grounds presented by a propositional function and its ground
proposition is true, and ITER.EX has an instance with a true antecedent. Such a record
has class finite-model and the field iter = "witnessed". A second query, modelV, asks for
P and N1 alone. A package of ITER entries that a certificate in results/isabelle_models.jsonl
covers has the status infinite-model and is not queried, unless a target file asks whether
there is a finite model as well ("finite": true).

Until registry 0.3.0-draft the class refuted-at-N1 was called "trivial-only" and was
glossed as "consistent only in models where nothing grounds anything", without a model
(audit finding A3). Three of its five rows were in fact refuted outright.

Propagation uses only the unconditional implications proved in isabelle/Order.thy:
a refutation of P refutes every Q whose closure contains P's closure, and a model
of Q is a model of every P whose closure is contained in Q's.
"""
import itertools, json, os, random, re, subprocess, sys, time, hashlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ISABELLE = os.environ.get("ISABELLE", "/opt/Isabelle2026/bin/isabelle")
WORK = os.environ.get("GM_WORK", "/tmp/claude-0/gm-driver")
CACHE = os.path.join(ROOT, "results", "queries.jsonl")

# registry id -> Isabelle term (isabelle/Principles.thy, Signature.thy)
ENTRIES = {
    "IRR.W": "IRR_W", "IRR.F": "IRR_F", "IRR.MEM": "IRR_MEM",
    "ASYM.ANTI": "ASYM_ANTI", "ASYM.P": "ASYM_P",
    "TRANS.P": "TRANS_P", "TRANS.CUT": "TRANS_CUT",
    "AMALG.FIN": "AMALG_FIN", "AMALG.INF": "AMALG_INF",
    "CL.PROP": "CL_PROP", "CL.QUANT": "CL_QUANT",
    "TS.TYPED": "TS_TYPED", "TS.FULL": "TS_FULL", "TS.ID": "TS_ID",
    # D10 (2026-11-28): Korbmacher 2018b entries, defined in isabelle/Principles.thy
    "TS.T3": "TS_T3", "NEG.ALL": "NEG_ALL", "TR.PART.A": "TR_PART_A",  # D11
    "TR.STAR": "TR_STAR",  # D15
    "ID.AC": "ID_AC", "ID.DN": "ID_DN",
    "CONJ.BIN": "CONJ_BIN", "CONJ.INF": "CONJ_INF", "CONJ.GRAIN": "CONJ_GRAIN",
    "DISJ.ONE": "DISJ_ONE", "DISJ.BOTH": "DISJ_BOTH", "DISJ.WEAK": "DISJ_WEAK",
    "DISJ.PART": "DISJ_PART",
    "NEG.DN": "NEG_DN", "NEG.DM": "NEG_DM",
    "EX.PRED": "EX_PRED", "EX.LEV": "EX_LEV", "EX.FULL": "EX_FULL", "EX.WEAK": "EX_WEAK",
    "EX.PART": "EX_PART",
    "ALL.PART": "ALL_PART", "ALL.INST": "ALL_INST", "ALL.TOT": "ALL_TOT",
    "TR.TYPED": "TR_TYPED", "TR.FULL": "TR_FULL", "TR.NEG": "TR_NEG", "TR.PART": "TR_PART",
    "EMPTY.NONE": "EMPTY_NONE", "EMPTY.SOME": "EMPTY_SOME",
    "FIN.FIN": "FIN_FIN", "FIN.B3": "FIN_B3",
    "C1": "C1", "C2": "(C2 1)", "C3d": "C3d", "C3s": "C3s",
    "W.ID": "W_ID", "W.TR": "W_TR", "W.EM": "W_EM", "W.TEM": "W_TEM",
    "BETA.ID": "BETA_ID", "BETA.GROUND": "BETA_GROUND",
    "IMM.CONJ": "IMM_CONJ", "IMM.FRITZ7": "IMM_FRITZ7",
    # D6 (2026-11-27): strong Kleene entries, defined in isabelle/NonClassical.thy
    "SK.PROP": "SK_PROP", "SK.QUANT": "SK_QUANT", "TS.KF": "TS_KF",
    # D32 (2026-12-30): propositions about ground, defined in isabelle/Principles.thy
    "ITER.T": "ITER_T", "ITER.T.IN": "ITER_T_IN", "ITER.T.OUT": "ITER_T_OUT",
    "ITER.SS": "ITER_SS", "ITER.GG": "ITER_GG", "ITER.GGP": "ITER_GGP",
    "ITER.EX": "ITER_EX", "ITER.EXT": "ITER_EXT", "ITER.STRUCT": "ITER_STRUCT",
}
ITER = {e for e in ENTRIES if e.startswith("ITER.")}
# unconditional implications proved in Order.thy and NonClassical.thy (stronger, weaker)
PROVED = [("IRR.F", "IRR.W"), ("IRR.F", "IRR.MEM"), ("ASYM.P", "ASYM.ANTI"),
          ("TRANS.CUT", "TRANS.P"), ("AMALG.INF", "AMALG.FIN"),
          ("TS.ID", "TS.FULL"), ("TS.FULL", "TS.TYPED"), ("TR.FULL", "TR.TYPED"),
          ("EX.FULL", "EX.LEV"), ("EX.FULL", "EX.PRED"), ("FIN.B3", "FIN.FIN"),
          ("DISJ.ONE", "DISJ.PART"), ("EX.FULL", "EX.PART"), ("TR.FULL", "TR.PART"),
          ("ALL.INST", "ALL.PART"), ("ALL.TOT", "ALL.PART"),
          # D6: proved in NonClassical.thy (cl_sk, ts_kf_full, ts_id_kf)
          ("CL.PROP", "SK.PROP"), ("TS.KF", "TS.FULL"), ("TS.ID", "TS.KF"),
          # D32: proved in Order.thy (ITER_T_T_IN, ITER_T_T_OUT, ITER_GGP_GG, EX_FULL_ITER_EX)
          ("ITER.T", "ITER.T.IN"), ("ITER.T", "ITER.T.OUT"), ("ITER.GGP", "ITER.GG"),
          ("EX.FULL", "ITER.EX")]
# implications with several premises, proved in Order.thy (ITER_T_split)
JOINT = [(frozenset({"ITER.T.IN", "ITER.T.OUT"}), "ITER.T")]
# packages with these entries and N1 have no finite model (iter_infinite, Iterated_Ground.thy),
# so Nitpick is not asked for one
NO_FINITE = frozenset({"C3s", "CL.PROP", "ITER.SS", "ITER.GG", "TRANS.P", "IRR.F"})
# proved with a side premise (DISJ_PART_WEAK); used only to compare a package with a certificate
COND = [(frozenset({"DISJ.PART", "CL.PROP"}), "DISJ.WEAK")]
# decision D9: every comprehension level implies every witness entry (C1_W, C2_W, C3d_W,
# C3s_W). The witness entries mention lam, so IMPL below does not propagate along these.
PROVED += [(c, w) for c in ("C1", "C2", "C3d", "C3s") for w in ("W.ID", "W.TR", "W.EM", "W.TEM")]
# at most one entry from each group (exact characterisations of adm, or contradictory)
EXCL = [{"C1", "C2", "C3d", "C3s"}, {"EMPTY.NONE", "EMPTY.SOME"}, {"BETA.ID", "BETA.GROUND"}]
# entries that mention lam/den: the core clause LAM_CORE is added when one is present
LAMB = {"IRR.W", "TS.TYPED", "TS.T3", "TR.TYPED", "EX.PRED", "EX.LEV", "C1", "C2", "C3d",
        "BETA.ID", "BETA.GROUND", "W.ID", "W.TR", "W.EM", "W.TEM"}
# Propagation uses only implications whose weaker side is outside the formula layer.
# A package means: its entries + FACT, + LAM_CORE iff it explicitly contains a LAMB
# entry. An implication into a LAMB entry would silently add LAM_CORE, so it is not
# used (fixed 2026-11-27; earlier grow summaries used it and are superseded).
IMPL = [(a, b) for a, b in PROVED if b not in LAMB]

SH = 'sledgehammer [timeout = {t}, provers = "vampire e cvc5 z3 zipperposition", minimize = false, preplay_timeout = 5]'
CARD = 'card prp = 1-6, card pfun = 1-3'
NP = 'nitpick [timeout = {t}, ' + CARD + ', max_threads = 1, show_consts, format = 1]'


def closure(pkg):
    s = set(pkg)
    changed = True
    while changed:
        changed = False
        for a, b in IMPL:
            if a in s and b not in s:
                s.add(b); changed = True
        for prem, b in JOINT:
            if prem <= s and b not in s:
                s.add(b); changed = True
    return frozenset(s)


def admissible(pkg):
    return all(len(set(pkg) & g) <= 1 for g in EXCL)


def reduce(pkg):
    """Drop entries implied by others (canonical generator of the closure)."""
    c = closure(pkg)
    return frozenset(e for e in c if not any(a in c and b == e for a, b in IMPL))


def term(pkg):
    parts = ["FACT"] + (["LAM_CORE"] if set(pkg) & LAMB else []) + sorted(ENTRIES[e] for e in pkg)
    return " \\<and> ".join(parts)


def key(pkg):
    return ",".join(sorted(reduce(pkg)))


def split_key(k):
    return k.split(",") if k else []


def has_iter(pkg):
    """An ITER entry is part of the package itself, not only implied by EX.FULL."""
    return bool(reduce(pkg) & ITER)


def witness(pkg):
    """The witness condition for a package with ITER entries (see the module text)."""
    k = reduce(pkg)
    return (["N_ITER"] if k & ITER else []) + (["N_ITER_EX"] if "ITER.EX" in k else [])


def full_closure(pkg):
    """Closure under every proved implication, those into the formula layer included. For
    comparison with a certificate whose model satisfies LAM_CORE."""
    s = set(closure(pkg))
    while True:
        new = ({b for a, b in PROVED if a in s} | {b for a, b in COND if a <= s}) - s
        if not new: return frozenset(s)
        s |= new


_CERTS = None


def iter_certificate(pkg):
    """The record of a model built in Isabelle that satisfies pkg, for a package with ITER
    entries; None if there is none. Every entry of pkg must follow from the entries of the record."""
    global _CERTS
    if _CERTS is None:
        path = os.path.join(ROOT, "results", "isabelle_models.jsonl")
        recs = [json.loads(l) for l in open(path) if l.strip()] if os.path.exists(path) else []
        _CERTS = [(full_closure(split_key(r["key"])), r) for r in recs
                  if r.get("lam_core") and set(split_key(r["key"])) & ITER]
    pkg = set(pkg) - {"FACT", "LAM_CORE"}      # both hold in every record listed here
    if not has_iter(pkg): return None
    return next((r for h, r in _CERTS if pkg <= h), None)


class Store:
    def __init__(self):
        self.res = {}
        if os.path.exists(CACHE):
            for line in open(CACHE):
                r = json.loads(line); self.res[r["key"]] = r

    def add(self, r):
        self.res[r["key"]] = r
        os.makedirs(os.path.dirname(CACHE), exist_ok=True)
        with open(CACHE, "a") as f:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")

    def refuted(self):
        return [closure(r["key"].split(",") if r["key"] else []) for r in self.res.values()
                if r["class"] in ("refuted",)]

    def models(self, pkg=()):
        """Closures of the packages with a finite model that also counts for pkg. If pkg has
        ITER entries, the model must meet pkg's witness condition; if not, a model that is
        vacuous for ITER counts too."""
        need = set(witness(pkg))
        out = []
        for r in self.res.values():
            k = split_key(r["key"])
            if need:
                if r["class"] == "finite-model" and r.get("iter") == "witnessed" and need <= set(witness(k)):
                    out.append(closure(k))
            elif r["class"] in ("finite-model", "iter-vacuous"):
                out.append(closure(k))
        return out

    def known(self, pkg):
        c = closure(pkg)
        for r in self.refuted():
            if r <= c: return "refuted"
        for m in self.models(pkg):
            if c <= m: return "finite-model"
        if iter_certificate(pkg): return "infinite-model"
        k = key(pkg)
        if k in self.res: return self.res[k]["class"]
        return None


def run_batch(pkgs, t_sh=20, t_np=20, card=CARD):
    NP = globals()["NP"].replace(CARD, card)
    os.makedirs(WORK, exist_ok=True)
    name = "Q_" + hashlib.sha1("|".join(key(p) for p in pkgs).encode()).hexdigest()[:10]
    lines = [f"theory {name} imports Ground_Map_Checks.Order Ground_Map_Checks.NonClassical Ground_Map_Checks.Iterated_Ground begin"]
    where = {}
    for i, p in enumerate(pkgs):
        tm = term(p)
        lines.append(f'lemma r{i}: "{tm} \\<Longrightarrow> False"'); where[len(lines)] = (i, "refute")
        lines[-1] += ""; lines.append("  " + SH.format(t=t_sh)); where[len(lines)] = (i, "refute"); lines.append("  oops")
        nofin = NO_FINITE <= closure(p)
        wit = "".join(" \\<and> " + w for w in witness(p))
        if not nofin:
            lines.append(f'lemma m{i}: "\\<not> ({tm} \\<and> N1{wit})"')
            lines.append("  " + NP.format(t=t_np)); where[len(lines)] = (i, "model"); lines.append("  oops")
        if wit and not nofin:
            lines.append(f'lemma v{i}: "\\<not> ({tm} \\<and> N1)"')
            lines.append("  " + NP.format(t=t_np)); where[len(lines)] = (i, "modelV"); lines.append("  oops")
        lines.append(f'lemma n{i}: "{tm} \\<and> N1 \\<Longrightarrow> False"')
        lines.append("  " + SH.format(t=t_sh)); where[len(lines)] = (i, "refuteN1"); lines.append("  oops")
        lines.append(f'lemma z{i}: "\\<not> ({tm} \\<and> \\<not> N1)"')
        lines.append("  " + NP.format(t=t_np)); where[len(lines)] = (i, "modelN0"); lines.append("  oops")
    lines.append("end")
    path = os.path.join(WORK, name + ".thy")
    open(path, "w").write("\n".join(lines) + "\n")
    t0 = time.time()
    try:
        out = subprocess.run([ISABELLE, "process_theories", "-O", "-U", "-d", os.path.join(ROOT, "isabelle"),
                              "-l", "Ground_Map_Checks", "-f", path, name],
                             capture_output=True, text=True, timeout=120 + 4 * (t_sh + t_np) * max(1, len(pkgs) // 4)).stdout
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        subprocess.run(["pkill", "-f", "poly -q"], capture_output=True)  # only after a timeout
    elapsed = time.time() - t0
    # split messages by "Output (line N of"
    msgs = {}
    for m in re.finditer(r'Output \(line (\d+) of "[^"]*"\):\n(.*?)(?=\nOutput \(line |\nFinished |\Z)', out, re.S):
        msgs.setdefault(int(m.group(1)), []).append(m.group(2))
    results = []
    for i, p in enumerate(pkgs):
        info = {"refute": None, "model": None, "refuteN1": None, "model_text": None,
                "modelN0": None, "n0_text": None, "modelV": None, "v_text": None}
        for ln, (j, kind) in where.items():
            if j != i: continue
            for body in msgs.get(ln, []):
                if kind in ("refute", "refuteN1"):
                    m = re.search(r"Try this:\s*(by .*?)\s*\(\d+(?:\.\d+)? m?s\)", body, re.S)
                    if m and info[kind] is None:
                        info[kind] = " ".join(m.group(1).split())
                elif kind == "model":
                    if re.search(r"Nitpick found a counterexample", body) and "potentially spurious" not in body:
                        info["model"] = "genuine"; info["model_text"] = body.strip()
                    elif "potentially spurious" in body and info["model"] is None:
                        info["model"] = "spurious?"
                elif kind == "modelV":
                    if re.search(r"Nitpick found a counterexample", body) and "potentially spurious" not in body:
                        info["modelV"] = "genuine"; info["v_text"] = body.strip()
                elif kind == "modelN0":
                    if re.search(r"Nitpick found a counterexample", body) and "potentially spurious" not in body:
                        info["modelN0"] = "genuine"; info["n0_text"] = body.strip()
        if info["refute"]:
            cls = "refuted"
        elif info["model"] == "genuine":
            cls = "finite-model"
        elif info["refuteN1"]:
            cls = "refuted-at-N1"
        elif info["modelV"] == "genuine":
            cls = "iter-vacuous"
        else:
            cls = "unknown"
        rec = {"key": key(p), "semantics": "v3", "class": cls, "proof": info["refute"] or info["refuteN1"],
               "model": info["model_text"], "nitpick": info["model"], "batch": name,
               "t_sh": t_sh, "t_np": t_np, **({"card": card} if card != CARD else {}), "date": time.strftime("%Y-%m-%d")}
        if cls == "refuted-at-N1":
            rec["n0_model"] = info["n0_text"]
        if witness(p):
            if cls == "finite-model": rec["iter"] = "witnessed"
            if cls == "iter-vacuous":
                rec["model"] = info["v_text"]; rec["iter"] = "vacuous"
        results.append(rec)
    return results, elapsed


def evaluate(store, pkgs, batch=6, finite=(), **kw):
    """finite: keys to query even if a certificate covers them, to learn whether a finite
    model exists as well."""
    def open_(p):
        st = store.known(p)
        return st is None or (st == "infinite-model" and key(p) in finite and key(p) not in store.res)
    todo = []
    for p in pkgs:
        if admissible(p) and open_(p) and key(p) not in {key(q) for q in todo}:
            todo.append(p)
    while True:
        todo = [p for p in todo if open_(p)]      # a result of the last batch may settle more
        if not todo: break
        cur, todo = todo[:batch], todo[batch:]
        res, el = run_batch(cur, **kw)
        for r in res:
            store.add(r)
            print(f"  [{r['class']:12}] {r['key'] or '(core)'}", flush=True)
        print(f"  batch of {len(res)} in {el:.0f}s", flush=True)


def shrink(store, pkg):
    """Deletion-based shrink of a refuted package to a minimal refuted one."""
    cur = set(reduce(pkg))
    for e in sorted(cur):
        cand = cur - {e}
        evaluate(store, [cand])
        if store.known(cand) == "refuted":
            cur = cand
    return frozenset(cur)


def grow(store, order, width=6, **kw):
    """Greedy growth along `order`. Candidates cur+e are tested `width` at a time in
    one batch; the first one (in order) with a model is accepted. Refuted candidates
    are shrunk to minimal refuted packages; unknown candidates are skipped."""
    cur, rest = set(), list(order)
    while rest:
        cands = [e for e in rest if admissible(cur | {e})]
        if not cands: break
        evaluate(store, [cur | {e} for e in cands[:width]], batch=width, **kw)
        accepted = None
        for e in cands[:width]:
            st = store.known(cur | {e})
            if st in ("finite-model", "infinite-model") and accepted is None:
                accepted = e
            elif st == "refuted":
                shrink(store, cur | {e})
        done = cands[:width] if accepted is None else cands[:cands.index(accepted) + 1]
        rest = [e for e in rest if e not in done and e in cands]
        if accepted is not None:
            cur.add(accepted)
    return cur


if __name__ == "__main__":
    store = Store()
    mode = sys.argv[1] if len(sys.argv) > 1 else "singletons"
    if mode == "singletons":
        evaluate(store, [[]] + [[e] for e in ENTRIES])
    elif mode == "pairs":
        evaluate(store, [list(c) for c in itertools.combinations(ENTRIES, 2)])
    elif mode == "pkg":
        evaluate(store, [sys.argv[2].split(",")])
    elif mode == "targets":
        # A fixed list of packages (results/targets/<name>.json, written by a generator
        # script). Optional shard i of n, so that a matrix of jobs can split the list.
        spec = json.load(open(sys.argv[2]))
        i, n = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
        fin = {key(t["package"]) for t in spec["targets"] if t.get("finite")}
        # a target may set its own Nitpick limit and cardinalities; such targets run together
        opt = lambda t: (t.get("t_np", spec.get("t_np", 20)), t.get("card", CARD))
        shard = spec["targets"][i::n]
        for t_np, card in sorted({opt(t) for t in shard}):
            evaluate(store, [t["package"] for t in shard if opt(t) == (t_np, card)], batch=5, finite=fin,
                     t_sh=spec.get("t_sh", 20), t_np=t_np, card=card)
    elif mode == "grow":
        seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
        order = list(ENTRIES); random.Random(seed).shuffle(order)
        m = grow(store, order)
        print("maximal consistent (in this order):", ",".join(sorted(m)), flush=True)
        os.makedirs(os.path.join(ROOT, "results"), exist_ok=True)
        with open(os.path.join(ROOT, "results", "grow.jsonl"), "a") as f:
            f.write(json.dumps({"seed": seed, "order": order, "maximal": sorted(m),
                                "date": time.strftime("%Y-%m-%d")}) + "\n")
