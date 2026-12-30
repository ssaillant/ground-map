# The first-order TPTP mirror

The project instructions ask for "a first-order TPTP mirror as a cross-check". This page says what the mirror is, what it checks, what it cannot check, and where the translation from Isabelle/HOL to first-order logic loses fidelity. Results are on a generated page: [tptp-mirror-results.md](tptp-mirror-results.md).

The mirror is a cross-check, not a source of results. Nothing is classified refuted or modelled on its evidence alone. A disagreement between the mirror and Isabelle is a finding to explain.

## 1. What is translated

`scripts/tptp_mirror.py` holds one first-order rendering of every registry entry that has one, written by hand from the definitions in `isabelle/Principles.thy` and `isabelle/NonClassical.thy`, in TPTP TFF0 (many-sorted first-order logic). It does not use Sledgehammer's translation. It writes the problems to `tptp/problems/` (committed, so each can be read and rerun) and the prover answers to `results/tptp_mirror.jsonl`.

There are three sorts. `prp` and `pfun` are Isabelle's base types. `pset` stands for `prp set`. Ground is a relation `g(S, p)` between a `pset` and a `prp`, and membership is `mem(p, S)`. Partial ground `pg`, immediate ground `ig` and immediate partial ground `ipg` are defined by axioms that transcribe `PG`, `IG` and `IPG` of `isabelle/Signature.thy`.

A first-order theory cannot say that every set of propositions exists. So `pset` has only the sets that the background axioms name: the empty set, singletons, pairs, `inst f`, `sat f`, binary unions, insertion and removal of one member. Extensionality holds. Each background axiom is true when `pset` is the full power set, as it is in Isabelle.

**Decision D12 (2026-12-02).** The brief of 2026-11-26 planned bounded-size ground predicates G1, G2, G3 (grounds of at most three members) for the mirror. The mirror uses a sort of sets instead, and the reviewer chose to keep it. With G1–G3 every first-order problem would in effect include FIN.B3, so a refutation would refute the package with FIN.B3 added, never the published puzzle itself, and ALL.INST, CONJ.INF and the immediate-ground entries (which speak of grounds with infinitely many members, or of every full ground) would have no exact rendering. With the sort of sets, a refutation transfers to the package as stated (section 3). The cost is that the sort contains only named sets (section 5, item 1).

Each entry has one of five fidelity tags (the table is section 1 of the results page):

- **exact**: equivalent to the Isabelle definition in every standard model, given the background axioms. 40 of the 59 registry entries, and the core clauses FACT and N1.
- **finite**: exact on finite models only. `FIN.FIN` holds in every finite model and has no first-order statement. `AMALG.INF` is rendered as `AMALG.FIN`, which yields it on finite models.
- **witness**: `C1` and `W.ID`, `W.TR`, `W.EM`, `W.TEM`. They are exact as statements about four constants `f_id`, `f_tr`, `f_em`, `f_tem`. That these constants are λ-terms is not translated.
- **weakened**: only instances of the Isabelle definition are translated, each implied by it. `BETA.ID` and `BETA.GROUND` at the four witnesses; `TRANS.CUT` for a cut of one member (Δ = {p}); `C2` and `C3d` as "the four C1 witnesses are admissible" (they imply it, `isabelle/Order.thy`, decision D9); `C3s` as "every function is admissible" together with three instances of "every function from propositions to propositions is `app f` for some `f`": the constant functions, the identity, and the functions defined by cases on a set (value a on S, b elsewhere).
- **none**: no first-order rendering. These are the entries that need the formula layer (`IRR.W`, `TS.TYPED`, `TS.T3`, `TR.TYPED`, `EX.PRED`, `EX.LEV`).

## 2. Provers

Vampire 4.8 and E 3.2.5 search for refutations; Vampire's finite model builder (`--saturation_algorithm fmb`) searches for models. Both binaries come from the contrib directory of the pinned Isabelle2026 tarball, so they are pinned by the tarball's sha256 (TOOLS.md also lists each binary's own sha256). cvc5 1.3.4, also bundled, no longer reads TPTP and is not used.

They are the binaries Sledgehammer calls. So the provers are not independent of the Isabelle pipeline. What is independent is the translation: the problems are written from the definitions, not by Sledgehammer, and nothing passes through Isabelle's kernel or its proof reconstruction.

## 3. Refutations: why a first-order refutation transfers

Every axiom of a refutation problem is true in every standard model of the Isabelle package: the background axioms because Isabelle's sets are the full power set, the exact entries because they are equivalent, the weakened entries and the comprehension instances because the Isabelle entry implies them. Entries tagged none are left out, and a refutation of fewer axioms is a refutation of more. So a first-order refutation shows that the package has no standard model. It does not depend on Isabelle's proof.

The converse fails. When the mirror does not refute a package that Isabelle refutes, the cause may be the prover's time limit, an entry the mirror weakens or omits, or a set the Isabelle proof forms by comprehension that the background axioms do not name. Such a package is listed on the results page with the entries it weakens or omits. It is not a disagreement.

Every refuted puzzle has a control: the same problem without the entry that closes the circle (IRR.F, ASYM.P, IMM.CONJ or IMM.FRITZ7). A model, or at least no refutation, shows that the rest of the problem is not already inconsistent, so a typo in a background axiom or an instance cannot be what refutes the puzzle.

## 4. Models: why a finite first-order model extends

Let M be a finite model of the first-order problem for a package whose entries are all exact or finite, with FACT and N1. Define an Isabelle interpretation with the same propositions, functions and connectives, and with G(Γ, p) true just when Γ is the extension of some `pset` element s of M with `g(s, p)`. Extensionality makes this well defined.

INFERENCE (argued here, not proved in Isabelle): this is a model of the Isabelle package. In every exact entry a quantifier over sets either is guarded by G (∀Γ. G Γ p ⟶ …, or ∃Γ. … ∧ G Γ p) or ranges over a set the background axioms name ({p}, {p, q}, inst f, sat f, Γ ∪ Δ, insert b (Γ − {c})). A set outside M's `pset` satisfies no G-guard, so both kinds of quantifier take the same value in M and in the interpretation. FIN.FIN holds because M is finite. AMALG.INF holds because a family of grounds of p in a finite model is finite and AMALG.FIN closes it under union. Entries tagged witness, weakened or none break the argument, so a package that contains one is not given to the model finder.

Only Vampire's finite model builder is used, so the models side has one first-order prover, not two. The models it prints are not re-checked by a further program. The Isabelle side of each sampled package already has a Nitpick model re-checked by `scripts/verify_models.py`; the mirror adds a model found from a second, independent encoding.

## 5. Where the translation loses fidelity

1. **Sets on the left of ground.** The first-order `pset` is not the power set. Refutations transfer (section 3), and models of exact entries extend (section 4). But a proof that needs a set the background axioms do not name, for instance a diagonal set, needs that set supplied as an explicit comprehension instance.
2. **The formula layer.** `fm`, `den`, `lam` and `LAM_CORE` are not translated. Everything that mentions them is weakened (BETA), reduced to constants (C1, W.*), reduced to the witnesses' admissibility (C2, C3d), or omitted (IRR.W and the restricted entries). So the mirror checks nothing about the targets P.WOODS.CHECK and P.KORBMACHER.2018B.TYPED, nor about IRR.W anywhere (the Woods tests of section 9 of [results.md](results.md)). For the Krämer and Fine targets the four BETA.ID instances at the witnesses are all the Isabelle proofs use (`isabelle/Puzzle_Packages.thy`, lemma `BETA_apps`).
3. **C3s.** "Every function is `app f` for some f" is second-order. The translation keeps three instances (constant functions, the identity, functions by cases on a set). Nine of the search refutations containing C3s were not found before these instances were added (in a test, the constant functions and the identity sufficed), so those Isabelle proofs use function comprehension. A problem that needs a further instance gets it in its own header, as Fritz's do.
4. **TRANS.CUT** is translated for one member only, and **AMALG.INF** as AMALG.FIN, so the mirror can miss a refutation that needs the general form.
5. **Partial ground** is defined from full ground exactly as in Isabelle (∃Γ. p ∈ Γ ∧ G Γ q). Nothing is lost.
6. **Propositions about ground** (family `ITER`, adopted in decision D32). The constants `grd` and `pgd` are not translated, so the mirror has no problem with an `ITER` entry and is no cross-check for section 10 of [results.md](results.md).

## 6. Fritz's results

Fritz's Cantor-style argument (P.FRITZ.CANTOR, Fritz 2022 pp. 306–307) has no first-order version that is faithful to C3s, because C3s quantifies over all functions from propositions to propositions and the argument also needs Isabelle's set comprehension. What the mirror checks is narrower. It uses two instances read off the Isabelle proof of `fritz_cantor_imm`: for every set S and propositions a, b, a function that takes the value a on S and b elsewhere (an instance of C3s, kept in C3s's translation), and the diagonal set {p true | some set X of truths and some f with sat f = X have bigconj f = p and p ∉ X} (an instance of set comprehension). From these, CL.PROP, CL.QUANT and IMM.CONJ, Vampire derives a contradiction. It does so also with IPG left uninterpreted (P.FRITZ.CANTOR.GENERIC), which matches Fritz's point that the argument works for any relation in IPG's place. Since the instances come from the Isabelle proof, this confirms that the derivation is sound in a second encoding. It does not show that a first-order prover would find Fritz's argument unaided.

The same holds for the predicative variant of p. 315 (FRITZ.P315), with the set of truths that are not immediate partial grounds of themselves as its instance.

Fritz's main result (P.FRITZ.MAIN, sect. 2.4, pp. 308–310) is beyond both provers as a single problem, with the three instances it needs (cases on a set, the function φ(m, ·) of p. 309 for each m, and the diagonal set). Without the instances (P.FRITZ.MAIN.NOINST) it is not refuted, as expected. It is therefore mirrored lemma by lemma, following `isabelle/Fritz_Main.thy`. Each of the thirteen steps inside the locale is a separate problem whose axioms are the locale `fritz7` and the earlier steps, and whose conjecture is the next lemma. The last step uses only the premises the Isabelle proof uses (premise selection; a refutation from fewer axioms is still a refutation). So the decomposition is Isabelle's, and the mirror checks each step independently. Two further steps connect the locale to the package: two distinct truths exist (lemma `two_truths`), and the defined IPG is factive (lemma `IPG_fact`).

## 7. What the mirror does not check

It checks the Isabelle encoding against a second encoding of the same definitions. It does not check that either encoding is faithful to the sources: the first-order formulas were written from `Principles.thy`, by the same AI system, so a misreading of a source shared by both would pass. Faithfulness to the sources remains the reviewer's judgment, as before.

It checks no infinite model. The packages of interest that have only infinite models (findings F1, F2) are outside a finite model finder's reach.

## 8. Running it

    ISABELLE_HOME=/path/to/Isabelle2026 python3 scripts/tptp_mirror.py run --only puzzles --timeout 60
    ISABELLE_HOME=/path/to/Isabelle2026 python3 scripts/tptp_mirror.py run --only fritz_main --timeout 60
    ISABELLE_HOME=/path/to/Isabelle2026 python3 scripts/tptp_mirror.py run --only replay --timeout 10
    ISABELLE_HOME=/path/to/Isabelle2026 python3 scripts/tptp_mirror.py run --only models --timeout 20
    python3 scripts/tptp_mirror.py report     # regenerates docs/tptp-mirror-results.md
    python3 scripts/tptp_mirror.py check      # fails if a puzzle or a Fritz step disagrees with Isabelle

CI (job `tptp-mirror` in `.github/workflows/check.yml`) runs the puzzles with a 150 s limit, since on a GitHub runner P.FRITZ.CANTOR once exceeded 60 s (16 s locally); it regenerates the problems and fails if they differ from the committed ones, reruns the puzzles and the Fritz steps, and runs `check`. The longer replay and model runs are run by hand and their records committed.
