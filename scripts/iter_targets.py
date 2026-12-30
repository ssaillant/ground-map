#!/usr/bin/env python3
"""Write results/targets/iter.json: the search set for propositions about ground (family
ITER, adopted in decision D32).

  single      each ITER entry alone
  pair        each pair of ITER entries (pairs that reduce to a single entry are dropped)
  target      the packages of the registry's targets, with N1 in the background
  no-comp     the core without comprehension: whether a finite model exists, and whether it
              contains a true ground proposition (the witness condition N_ITER); again with
              TRANS.P for TRANS.CUT and larger models
  kramer      Krämer's puzzle with C3s and nothing about ground propositions; the search does not
              find the refutation, isabelle/Iterated_Ground.thy proves it (EX_PART_C3s_refuted)
  core        the core of model MLI, which isabelle/Iterated_Ground_Model.thy certifies at N5
  extension   the core plus one entry MLI does not satisfy or has no certificate for

Two facts proved in Isabelle bound what this search can return. No finite model of the
core exists (iter_infinite in isabelle/Iterated_Ground.thy), so every package that contains
C3s, CL.PROP, ITER.SS, ITER.GG, TRANS.P, IRR.F is refuted, certified by an infinite model,
or unknown. A package that a certificate covers is not queried; the results page lists it
from the certificate. The kinds single, pair and no-comp are queried in any case ("finite":
true), to learn whether a small finite model exists too and whether it is vacuous.
"""
import itertools, json, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import driver as d
import yaml

ITER = ["ITER.T", "ITER.T.IN", "ITER.T.OUT", "ITER.SS", "ITER.GG", "ITER.GGP", "ITER.EX", "ITER.EXT", "ITER.STRUCT"]
NOCOMP = ["ITER.T", "ITER.SS", "ITER.GG", "TRANS.CUT", "IRR.F"]
COMP = {"C1", "C2", "C3d", "C3s"}
CORE = ["C3s", "CL.PROP"] + NOCOMP
EXT = [e for e in d.ENTRIES if e not in CORE and e not in COMP and not e.startswith("W.")]

targets, seen = [], set()
def add(tid, kind, pkg, added=None, **opts):
    pkg = set(pkg) - {"FACT"}
    k = d.key(pkg)
    if k in seen:
        return
    seen.add(k)
    targets.append({"id": tid, "kind": kind, "added": added, "package": sorted(pkg),
                    "finite": kind in ("single", "pair", "no-comp"), **opts,
                    "certificate": (d.iter_certificate(pkg) or {}).get("model")})

for e in ITER:
    add(e, "single", [e])
for a, b in itertools.combinations(ITER, 2):
    add(f"{a} + {b}", "pair", [a, b])
fam = next(f for f in yaml.safe_load(open(os.path.join(ROOT, "principles", "registry.yaml")))["families"] if f["id"] == "ITER")
for t in fam["targets"]:
    if set(t["package"]) - {"FACT"} <= set(d.ENTRIES):
        add(t["id"], "target", t["package"])
add("core without comprehension", "no-comp", NOCOMP)
add("core without comprehension, GG+", "no-comp", NOCOMP + ["ITER.GGP"])
add("core without comprehension, ITER.EX", "no-comp", NOCOMP + ["ITER.EX"])
add("core without comprehension, classical", "no-comp", NOCOMP + ["CL.PROP", "CL.QUANT"])
# With the default limits Nitpick finds only vacuous models of these. A model that meets the
# witness condition needs about five propositions, which Nitpick reaches for TRANS.P (for
# TRANS.CUT it found none with a limit of 120 s), so the packages are asked again with TRANS.P.
for name, more, card in [("", [], "card prp = 5, card pfun = 1"), (", GG+", ["ITER.GGP"], "card prp = 5-6, card pfun = 1"),
                         (", ITER.EX", ["ITER.EX"], "card prp = 5-6, card pfun = 2"),
                         (", classical", ["CL.PROP", "CL.QUANT"], "card prp = 5-6, card pfun = 1")]:
    add("core without comprehension, TRANS.P" + name, "no-comp",
        [e for e in NOCOMP if e != "TRANS.CUT"] + ["TRANS.P"] + more, t_np=60, card=card)
for extra in (["CL.PROP"], ["EMPTY.SOME"]):
    add("Krämer's puzzle at C3s" + "".join(" + " + e for e in extra), "kramer", ["C3s", "EX.PART", "IRR.F"] + extra)
add("core", "core", CORE)
for e in EXT:
    add("core + " + e, "extension", CORE + [e], e)

out = os.path.join(ROOT, "results", "targets", "iter.json")
json.dump({"name": "iter", "t_sh": 20, "t_np": 15, "targets": targets}, open(out, "w"), indent=1, ensure_ascii=False)
print(len(targets), "targets ->", out, "; covered by a certificate:", sum(bool(t["certificate"]) for t in targets))
