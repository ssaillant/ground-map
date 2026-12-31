# Ground Map

**Which principles of metaphysical ground can be held together, and which cannot?**

The logic of ground has a family of paradoxes. Fine's puzzles (2010), Krämer's simpler puzzle (2013), Fritz's Cantor-style results (2020, 2022) and Korbmacher's diagonal puzzle (2015) all show that principles each of which looks compelling, such as "a true existential is grounded in its true instances" and "nothing grounds itself", cannot all be true. The usual responses each give up something different: irreflexivity (Correia, Woods), unrestricted existential grounding (Krämer), β-conversion (Fritz, Wilhelm), classical logic, or fine-grained propositional identity.

This project treats the debate as a map. Every principle in the literature is stated once, precisely, with its source and page. Every *package* (a combination of principles) is then classified by machine: either Isabelle/HOL checks a proof that the package is inconsistent, or a model shows that it is consistent, or the package is marked unknown. The goal is to see exactly what each puzzle needs, which responses really escape it, and whether consistent, non-trivial packages exist that nobody has yet defended.

Ground here is the relation the literature expresses with "in virtue of" or a non-causal "because": a true disjunction holds in virtue of a true disjunct, a true existential in virtue of a true instance. The primitive is strict, full, factive, mediate ground from a set of propositions to a proposition; partial ground is defined from it. This page is the entry point. It shows one package from start to finish, then says how to read every result, every identifier and every file.

**Current results: [docs/results.md](docs/results.md)** (generated from the data; provisional). **Every identifier: [docs/index.md](docs/index.md)** (generated from the registry).

## One package from start to finish

Krämer's puzzle uses five principles. In the registry's identifiers:

| Entry | Statement (informal) | Formal statement |
|---|---|---|
| `EX.PART` | a true instance of an existential proposition partially grounds it | `T (app f a) ⟶ PG (app f a) (ex f)` |
| `IRR.F` | nothing partially grounds itself | `G Γ c ⟶ c ∉ Γ` |
| `CL.QUANT` | truth is classical for the quantifiers, so ∃p p is true | `T (ex f) ⟷ (∃a. T (app f a))`, … |
| `W.ID` | the function p ↦ p is in the range of the propositional quantifiers | `adm f_id` |
| `BETA.ID` | applying a function to an argument gives the instance itself, so the instance of ∃p p at ∃p p *is* ∃p p | `app (lam x a v) p = den (v(x:=p)) a` |

∃p p is true and is a true instance of itself, so by `EX.PART` it partially grounds itself, against `IRR.F`. Isabelle checks this as the theorem `kramer_W` in [`isabelle/Puzzle_Packages.thy`](isabelle/Puzzle_Packages.thy). The package {`W.ID`, `BETA.ID`, `CL.QUANT`, `EX.PART`, `IRR.F`} is therefore **refuted** (registry target `P.KRAMER`; results section 1).

Now replace `IRR.F` by `IRR.W`, Woods's substantive irreflexivity, which allows a proposition among its own grounds when it occurs there only vacuously. The new package has a model, `MV`, built and checked in Isabelle ([`isabelle/Woods_Models.thy`](isabelle/Woods_Models.thy)). `MV` is infinite and reaches non-triviality level N5, so the package is **infinite-model at N5** (results section 9). The result carries a stated limit: vacuity is tested in one world (decision `D2`), which is easier to pass than Woods's modal test, so the model does not show that his own principle is satisfied.

Every result in the repository has this shape: a package, a class, a certificate (a checked theorem or a checked model), a non-triviality level for models, and any limit of the encoding written beside it.

## How to read a result

**Classes.** The project's three statuses are refuted, modelled and unknown. The results use six classes, which refine them:

- **refuted**: Isabelle has checked a proof that the package is inconsistent. Each search refutation is replayed in `isabelle/Results_Refutations.thy`, and the published puzzles are proved in their own theories.
- **refuted at N1**: Isabelle has checked a proof that the package is inconsistent with at least one grounding fact, and no refutation of the package itself was found. This is not a consistency claim. The package is consistent (only in models where nothing grounds anything) where the results page also reports a verified model at N0.
- **finite-model**: a finite model was found by Nitpick and re-checked by a second, independent implementation of the semantics (`scripts/verify_models.py`), or built and checked in Isabelle.
- **infinite-model**: an infinite model built and checked in Isabelle (decision `D4`). Many packages of interest have no finite model (findings `F1`, `F2`), so this class matters.
- **iter-vacuous** (only for packages with principles about ground propositions, results section 10): a finite model was found, but none in which any ground proposition is true. The package is consistent, and the model is not counted as support for those principles (decision `D32`).
- **unknown**: no proof and no model within the time limits. Unknown never means consistent.

Each model also records how it was certified (decision `D7`): *nitpick+python* or *isabelle-kernel*. The class does not depend on the kind.

**Non-triviality.** A model in which nothing grounds anything satisfies almost every principle, so a model counts only together with a level. The levels are cumulative:

- **N0**: nothing grounds anything.
- **N1**: at least one grounding fact. Every consistency test includes at least N1.
- **N2**: N1, and at least three distinct truths.
- **N3**: N2, and every introduction principle in the package (for conjunction, disjunction, negation, the quantifiers and truth) has an instance with distinct relata whose grounded proposition is not among its grounds.
- **N4**: N3, classical truth for the connectives (`CL.PROP`, decision `D8`), and some classically equivalent pair, such as p and ¬¬p, consists of distinct propositions with different full grounds.
- **N5**: N4, and a chain of three steps of partial ground among distinct propositions.

The exact statements are in the registry section `nontriviality` and in [docs/index.md](docs/index.md#non-triviality-levels).

**Packages.** Every package contains factivity (`FACT`), and `LAM_CORE` when it mentions the formula layer. Every registry entry is standalone: a package contains exactly the entries listed. A refutation of a package refutes every stronger package and a model of a package is a model of every weaker one, where "stronger" uses only the implications proved in `isabelle/Order.thy` (registry section `implications`). An entry's rank within its family is a label, not an inclusion.

## How to read the identifiers

The pages use short identifiers throughout. [docs/index.md](docs/index.md) lists every one with a gloss and a link to the line of the registry that defines it.

| Pattern | What it names | Examples |
|---|---|---|
| `FAMILY.VARIANT` | a principle (registry entry) in one strength or reading; 60 entries in 20 families | `IRR.F`, `EX.PART`, `TS.FULL` |
| `C1`–`C3s`, `W.*` | comprehension: which propositional functions the quantifiers range over; `W.*` admits one named function | `C3s`, `W.ID` |
| `N0`–`N5` | non-triviality level of a model | `N5` |
| `P.*` | puzzle target: a published argument as a package | `P.KRAMER`, `P.FRITZ.MAIN` |
| `M*` | a model built in Isabelle | `MV`, `MG`, `MK` |
| `D1`, `D2`, … | reviewer decision on an encoding question | `D2` |
| `F1`–`F27` | finding, with its status (checked, inference, pending review) | `F9`, `F27` |
| `A*`, `R*` | item of an audit report, local to that report | `A3` |
| `0.9.12-draft` | registry version (current one shown); every result is tied to one | |

The formal statements use a small signature (`isabelle/Signature.thy`): `T p` (p is true), `G Γ c` (the set Γ strictly and fully grounds c), `PG p c` (p is a strict partial ground of c), `tr p` (the proposition that p is true), `app f p`, `ex f`, `all f` (application and quantification of propositional functions) and `adm f` (f is in the range of the quantifiers). Propositions are a base type; a datatype of formulas with a denotation map lets the restricted principles, comprehension and β-conversion talk about how a proposition is presented (decision `D3`).

## Where the results are

[docs/results.md](docs/results.md), generated from `results/` and the registry, has ten sections:

1. the published puzzles, each machine-checked against its expected outcome;
2. the minimal refuted packages the search found;
3. the largest packages with verified finite models;
4. models built in Isabelle, with their carriers and levels;
5. what remains unknown;
6. the findings, in full;
7. candidate novel results (`F5`, `F9`, `F15`, `F22`, `F25`, `F26`, `F27`), each with the criterion it meets, its evidence, what would falsify it and the literature check;
8. separating models, for entries ranked in a family without a proved implication;
9. Woods's substantive irreflexivity in place of strict irreflexivity;
10. propositions about ground (family `ITER`), with the published arguments of Litland and Elgin.

The findings themselves are recorded in the registry (section `findings`), each with its claim, proof, readings and literature check. Findings `F10`–`F27` are pending the reviewer's assessment; each finding's status says which parts are machine-checked and which are by hand. The main groups:

- **Packages without finite models**: `F1`, `F2`.
- **Packages that escape a published puzzle, with a model**: typed grounding of truth ascriptions (`F9`, models `MT`, `MU`), Korbmacher's typed theory (`F22`, model `MK`), Woods's substantive irreflexivity (`F14`–`F19`, models `MV`, `MR`), restricted existential grounding (`F5`, model `MG`).
- **Puzzles and variants refuted from fewer or different premises**: `F20`, `F21`, `F24`.
- **Non-classical truth**: a model of Fine's strong Kleene compromise (`F11`), and refutations without bivalence (`F12`, `F13`).
- **Problems in published results**: `F10` and `F26` (Poggiolesi 2022), `F25` (Korbmacher 2018b).
- **Grounding cycles and contingency**: `F27`.

The remaining findings (`F3`, `F4`, `F6`–`F8`, `F23`) record checks of the encoding and comparisons; [docs/index.md](docs/index.md#findings) gives the opening of every claim.

## How the repository is organised

**The registry and the generated pages**

| Path | What it is |
|---|---|
| `principles/registry.yaml` | **The philosophical core and the single source of truth.** Each principle with a source quotation and page, a formal statement and every reading choice made; also the decisions, the puzzle targets, the proposed entries, the findings and the bibliography. |
| `docs/results.md` | The results, generated by `scripts/summarize.py`. Do not edit by hand. |
| `docs/index.md` | Every identifier with a gloss and a link to its definition, generated by `scripts/index.py`. Do not edit by hand. |

**Isabelle theories** (session `Ground_Map_Checks`, `isabelle/ROOT`)

| Path | What it is |
|---|---|
| `Signature.thy` | The formal language: propositions as a base type, truth, ground between a set of propositions and a proposition, propositional functions, and the formula layer. |
| `Principles.thy`, `NonClassical.thy` | Every registry entry as an Isabelle definition; `NonClassical.thy` holds the strong Kleene entries and the proposed non-classical ones. |
| `Order.thy` | The proved implications between entries, the only ones the search uses. |
| `Puzzle_Packages.thy` | Krämer's, Fine's, Korbmacher's and Donaldson's puzzles proved from the registry's own entries. |
| `Fritz_Main.thy`, `Fritz2020_Checks.thy`, `Korbmacher_Checks.thy`, `Russell_Checks.thy`, `Fine_Checks.thy` | Fritz's results, Korbmacher's 2015 puzzle, and the first (pre-`D3`) checks of Russell's and Fine's arguments. |
| `No_Finite_Models.thy` | Finding `F1`. |
| `Model_Certificates.thy`, `Restricted_Models.thy`, `Separation_Models.thy`, `Models.thy` | Models built in Isabelle for single principles and packages (`MA`–`MH`, `MS`, `MT`, `MU`, term model `M1`), with the proof (`K_faithful`, `fidelity`) that each model interprets the registry's own definitions. |
| `Woods_Models.thy`, `Rule_Generated.thy` | Woods's substantive irreflexivity: models `MV`, `MW`, `MX`, `MY`, `MZ`, `MQ` and their variants, and the rule-generated model `MR` (findings `F14`–`F19`). |
| `Korbmacher_Typed.thy`, `Korbmacher_Lemma3.thy` | Korbmacher 2018b: his typed theory (model `MK`, `F22`) and the inconsistency among printed results (`F25`). |
| `Poggiolesi_Checks.thy`, `Kripke_Model.thy` | Poggiolesi 2022 (`F10`, `F26`) and a strong Kleene term model after Fine 2010 sect. 8 (`F11`). |
| `Antisymmetry_Collapse.thy`, `Vacuity_Antisymmetry.thy`, `Vacuity_Uniform.thy` | Finding `F27`; the second file checks antisymmetry restricted by Woods's vacuity (lean models `LP`, `LQ`, `LR`, `LT`), the third repeats the check with his uniform substitution (lean models `LU`, `LW`). |
| `Results_Refutations.thy` | The refutations the search found, replayed and checked (generated). |
| `Iterated_Ground.thy`, `Iterated_Ground_Model.thy` | Propositions about ground (family `ITER`, decisions `D26`–`D32`): Litland's Props. 2.1–2.3 and his quantified case, Elgin's Cantor argument, and the infinite models `MLI` and `MLP`. |
| `Audit_Checks.thy`, `Audit_Reconstructions.thy` | Evidence for the two audits below. |

**The search and its data**

| Path | What it is |
|---|---|
| `scripts/driver.py` | The search: asks Sledgehammer for refutations and Nitpick for models, and propagates results along proved implications. Runs as a GitHub Actions workflow (`.github/workflows/search.yml`) on `search/...` branches. |
| `scripts/verify_models.py` | The independent re-check of every Nitpick model. |
| `scripts/replay.py` | Turns each search refutation into a checked Isabelle proof. |
| `scripts/separations.py` | Finds separating models for ranked entries without a proved implication. |
| `scripts/woods_targets.py`, `scripts/woods_report.py` | The search set and classification for results section 9. |
| `scripts/iter_targets.py` | The search set for results section 10, propositions about ground. |
| `scripts/merge_results.py`, `scripts/publish_results.sh` | Merge a search run's output and open a pull request with it (see `results/README.md`). |
| `results/` | Raw records: search queries, replays, model verifications, models built in Isabelle, separations. |

**The first-order mirror**

| Path | What it is |
|---|---|
| `scripts/tptp_mirror.py`, `tptp/problems/` | Each registry entry with a first-order rendering, the TPTP problems it generates, and the runs of Vampire and E on them. A cross-check of the Isabelle certificates, not a source of results. Method and fidelity: `docs/tptp-mirror.md`; results: `docs/tptp-mirror-results.md`. |

**Reports and records** (hand-written; each states its date, the registry version it read and what was decided afterwards)

| Path | What it is |
|---|---|
| `docs/audit-2026-11-27.md` | Independent audit of the registry against the sources, and the repairs of registry 0.3.0–0.3.2. |
| `docs/audit-reconstructions-2026-12-02.md` | Audit of every place where a published argument is put in premise–conclusion form and then into Isabelle. |
| `docs/korbmacher-2018b.md` | Korbmacher 2018b read against the registry (decision `D10`, findings `F20`–`F25`). |
| `docs/fidelity-review.md`, `docs/fidelity-review-dossier.md` | Review of whether each candidate result's formalization is faithful to its sources (2026-12-05), with a decision per candidate; the dossier, generated by `scripts/fidelity_dossier.py`, prints every entry, definition and theorem each candidate depends on. |
| `AI_USE_LOG.md` | Prompts, models and human review, for AI-use disclosure. |
| `TOOLS.md` | Pinned tool versions, including the first-order provers. |

## Status (2026-12-05)

Registry 0.12.2-draft, under review. Every published puzzle among the targets is reproduced. The search has queried 1452 packages (not the full lattice); the results page gives the current counts by class. Most findings are recorded as pending review. Seven findings are listed as candidate novel results (results section 7, decisions `D14`, `D17`); a candidate is not a claim of novelty. The reviewer has judged each candidate's formalization faithful to its sources, four of them with corrected wording (decision `D18`, [docs/fidelity-review.md](docs/fidelity-review.md)).

## Rules

Nothing reported as done contains `sorry`, `oops` or extra axioms. CI enforces this, builds every theory with the pinned Isabelle2026, and checks that `docs/results.md` and `docs/index.md` are what the data generate.

## Build locally

    isabelle build -v -D isabelle
    python3 scripts/summarize.py
    python3 scripts/index.py
