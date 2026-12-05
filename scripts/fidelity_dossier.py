#!/usr/bin/env python3
"""Generate docs/fidelity-review-dossier.md: for each candidate result, every registry
entry, target, decision and finding field it depends on, with the Isabelle text of the
definitions and of the main theorems. Read-only: it copies registry and theory text and
adds nothing. The hand-written review is docs/fidelity-review.md.

Usage: python3 scripts/fidelity_dossier.py [--check]
"""
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
REG = ROOT / "principles" / "registry.yaml"
THY = ROOT / "isabelle"
OUT = ROOT / "docs" / "fidelity-review-dossier.md"

# Candidate -> what it depends on. Entries: the package of the model or theorem, the
# entry it replaces, and the entries named in its falsifiers. Theorems: (theory, names).
CANDIDATES = [
    ("F5", "Model MG: Krämer's predicative restriction of existential grounding (D17)", {
        "findings": ["F5"],
        "entries": ["W.ID", "C1", "BETA.ID", "CL.PROP", "CL.QUANT", "TS.TYPED", "TR.TYPED",
                    "EX.PRED", "EX.LEV", "EX.PART", "EX.FULL", "IRR.F", "ASYM.P", "TRANS.P"],
        "targets": ["P.KRAMER"],
        "decisions": ["D5", "D9", "D17"],
        "theorems": [("Restricted_Models.thy", ["MG_package"])],
    }),
    ("F9", "Models MT and MU: typed grounding of truth blocks Fine's truth arguments", {
        "findings": ["F9", "F23"],
        "entries": ["W.ID", "W.TR", "W.TEM", "W.EM", "BETA.ID", "CL.PROP", "CL.QUANT", "TS.FULL",
                    "TS.TYPED", "TR.TYPED", "TR.PART", "TR.PART.A", "EX.FULL", "EX.PART",
                    "ALL.INST", "ALL.PART", "DISJ.ONE", "DISJ.PART", "TRANS.P", "IRR.F", "ASYM.P"],
        "targets": ["P.FINE.PARTICULAR", "P.FINE.UNIVERSAL", "P.FINE.PARTICULAR.PROPS",
                    "P.FINE.UNIVERSAL.SP"],
        "decisions": ["D9", "D10", "D14"],
        "theorems": [("Separation_Models.thy", ["MT_package", "MT_W", "MT_not_TR_PART",
                                                "MU_package", "MU_W", "MU_not_TR_PART"])],
    }),
    ("F15", "Model MV: Krämer and Fine targets with Woods's substantive irreflexivity", {
        "findings": ["F14", "F15"],
        "entries": ["C3s", "W.ID", "W.TR", "W.EM", "W.TEM", "BETA.ID", "CL.PROP", "CL.QUANT",
                    "TS.FULL", "EX.FULL", "ALL.INST", "CONJ.BIN", "CONJ.INF", "DISJ.ONE",
                    "DISJ.BOTH", "TR.FULL", "TR.NEG", "NEG.DN", "NEG.DM", "TRANS.P", "TRANS.CUT",
                    "AMALG.INF", "EMPTY.NONE", "IRR.W", "IRR.MEM", "IRR.F", "ASYM.P"],
        "targets": ["P.KRAMER", "P.FINE.PARTICULAR", "P.FINE.UNIVERSAL",
                    "P.FINE.PARTICULAR.PROPS", "P.FINE.UNIVERSAL.SP"],
        "decisions": ["D2"],
        "irr_w": True,
        "theorems": [("Woods_Models.thy", ["MV_package", "MV_top_universal"])],
    }),
    ("F22", "Model MK: Korbmacher's typed solution transcribed", {
        "findings": ["F22", "F23"],
        "entries": ["W.TR", "W.TEM", "BETA.ID", "CL.PROP", "CL.QUANT", "TS.TYPED", "TS.T3",
                    "TS.FULL", "TR.TYPED", "TR.PART.A", "TR.PART", "TR.STAR", "EX.FULL",
                    "ALL.INST", "DISJ.ONE", "NEG.DN", "CONJ.BIN", "TRANS.P", "IRR.F", "ASYM.P"],
        "targets": ["P.KORBMACHER.2018B.TYPED"],
        "decisions": ["D10", "D13", "D15"],
        "theorems": [("Korbmacher_Typed.thy", ["MK_package", "TS_T3_not_FULL", "TS_T3_grain",
                                               "MK_neg_tr_grounds"])],
    }),
    ("F25", "Korbmacher 2018b: Lemma 3 against APD_F and RP11", {
        "findings": ["F25"],
        "entries": ["TS.TYPED"],
        "targets": [],
        "decisions": [],
        "theorems": [("Korbmacher_Lemma3.thy", ["korbmacher_lemma3_APDF",
                                                "korbmacher_lemma3_RP11"])],
    }),
    ("F26", "Poggiolesi's repair under identity closed under negation", {
        "findings": ["F10", "F26"],
        "entries": [],
        "targets": [],
        "decisions": [],
        "proposed": ["WP"],
        "theorems": [("Poggiolesi_Checks.thy", ["W1", "W5", "W6", "P7", "P8", "EQUIV_Q",
                                                "NEGC_Q", "RESP_R", "LEIBNIZ",
                                                "poggiolesi_full_identity",
                                                "poggiolesi_conditions_consistent"])],
    }),
    ("F27", "Mutual partial ground of E and E ∧ q", {
        "findings": ["F16", "F27"],
        "entries": ["W.ID", "BETA.ID", "CONJ.BIN", "EX.PART", "EX.FULL", "ASYM.ANTI", "CL.PROP"],
        "targets": ["P.KRAMER"],
        "decisions": [],
        "theorems": [("Antisymmetry_Collapse.thy", ["mutual_ground", "mutual_ground_modal",
                                                    "not_antisymmetric", "anti_ex_conj",
                                                    "anti_necessitation",
                                                    "weak_first_mutual"])],
    }),
]

SYM = {
    r"\<forall>": "∀", r"\<exists>": "∃", r"\<longrightarrow>": "⟶", r"\<longleftrightarrow>": "⟷",
    r"\<and>": "∧", r"\<or>": "∨", r"\<not>": "¬", r"\<in>": "∈", r"\<notin>": "∉",
    r"\<Gamma>": "Γ", r"\<Delta>": "Δ", r"\<Phi>": "Φ", r"\<phi>": "φ", r"\<psi>": "ψ",
    r"\<subseteq>": "⊆", r"\<union>": "∪", r"\<Union>": "⋃", r"\<inter>": "∩", r"\<noteq>": "≠",
    r"\<Rightarrow>": "⇒", r"\<Longrightarrow>": "⟹", r"\<lambda>": "λ", r"\<le>": "≤",
    r"\<open>": "‹", r"\<close>": "›", r"\<And>": "⋀", r"\<lbrakk>": "⟦", r"\<rbrakk>": "⟧",
    r"\<times>": "×", r"\<omega>": "ω", r"\<equiv>": "≡", r"\<approx>": "≈", r"\<^sub>": "_",
    r"\<circ>": "∘", r"\<emptyset>": "∅",
}


def uni(s):
    for k, v in SYM.items():
        s = s.replace(k, v)
    return s


STOP = (r"^\s*(proof|by |apply|using|unfolding|qed|done|text|section|subsection|lemma|"
        r"theorem|definition|corollary|interpretation|end\b|context|primrec|fun |datatype|"
        r"consts|locale|declare|\(\*)")


def isa(thy, name):
    """Statement of a definition, lemma or theorem, without its proof."""
    src = (THY / thy).read_text()
    pat = (r"^\s*(theorem|lemma|corollary|definition)\s+(\"?)" + re.escape(name) +
           r"\b(.*?)(?=" + STOP + r")")
    m = re.search(pat, src, re.S | re.M)
    if not m:
        return None
    return uni((m.group(1) + " " + m.group(2) + name + m.group(3)).rstrip())


def entry_def(eid):
    name = {"LAM.T": "LAM_CORE", "LAM.ENV": "LAM_CORE", "C2": "C2"}.get(eid, eid.replace(".", "_"))
    for thy in ("Principles.thy", "Signature.thy"):
        s = isa(thy, name)
        if s:
            return thy, s
    return None, None


def y(obj):
    return yaml.safe_dump(obj, allow_unicode=True, width=100, sort_keys=False).rstrip()


def block(text):
    return "```\n" + text.rstrip() + "\n```\n"


def main():
    R = yaml.safe_load(REG.read_text())
    entries = {e["id"]: (fam["id"], e) for fam in R["families"] for e in fam["entries"]}
    targets = {t["id"]: t for t in R["puzzles"]["targets"]}
    decisions = {d["id"]: d for d in R["decisions"]}
    findings = {f["id"]: f for f in R["findings"]}
    proposed = {f["id"]: f for f in R["proposed"]["families"]}
    out = [
        "# Fidelity review: dependency dossier (generated)\n",
        f"Generated by `scripts/fidelity_dossier.py` from registry {R['registry_version']} and "
        "the Isabelle theories. Do not edit by hand. It copies, for each candidate result, "
        "every registry entry, target, decision and finding it depends on, with the Isabelle "
        "text of each definition and main theorem (proofs omitted; Isabelle symbols shown as "
        "Unicode). The review itself, with the source checks and the decisions asked, is "
        "[fidelity-review.md](fidelity-review.md).\n",
        "Entry definitions are quoted from `isabelle/Principles.thy` or `isabelle/Signature.thy`. "
        "The models restate them inside the locale `gsig`; the lemmas `K_faithful*` prove each "
        "restatement identical to the definition quoted here.\n",
    ]
    for cid, title, dep in CANDIDATES:
        out.append(f"\n## {cid}: {title}\n")
        out.append("### Main theorems\n")
        for thy, names in dep["theorems"]:
            for n in names:
                s = isa(thy, n)
                out.append(f"`isabelle/{thy}` - `{n}`\n")
                out.append(block(s) if s else "(statement not found by the extractor)\n")
        for fid in dep["findings"]:
            f = findings[fid]
            out.append(f"### Finding {fid} (registry text)\n")
            out.append(block(y({k: v for k, v in f.items() if k != "id"})))
        for did in dep["decisions"]:
            out.append(f"### Decision {did}\n")
            out.append(block(y(decisions[did])))
        for pid in dep.get("proposed", []):
            out.append(f"### Proposed family {pid} (not adopted)\n")
            out.append(block(y(proposed[pid])))
        if dep.get("irr_w"):
            iw = R["puzzles"]["irr_w_tests"]
            out.append("### puzzles.irr_w_tests (readings and packages)\n")
            out.append(block(y({"source_reading": iw.get("source_reading"),
                                "readings": iw.get("readings"),
                                "packages": iw.get("packages")})))
        for tid in dep["targets"]:
            out.append(f"### Target {tid}\n")
            out.append(block(y(targets[tid])))
        if dep["entries"]:
            out.append("### Entries\n")
        for eid in dep["entries"]:
            fam, e = entries[eid]
            thy, d = entry_def(eid)
            out.append(f"#### {eid} (family {fam})\n")
            if d:
                out.append(f"Isabelle (`isabelle/{thy}`):\n")
                out.append(block(d))
            out.append("Registry:\n")
            out.append(block(y({k: v for k, v in e.items() if k != "id"})))
    text = "\n".join(out)
    if "--check" in sys.argv:
        if OUT.read_text() != text:
            sys.exit("docs/fidelity-review-dossier.md is stale; rerun scripts/fidelity_dossier.py")
        return
    OUT.write_text(text)


if __name__ == "__main__":
    main()
