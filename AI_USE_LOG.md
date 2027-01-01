# AI-use log

Record of prompts and model versions used to produce this repository, for the
AI-use disclosure. One entry per working session.

## 2026-11-26 — Step 1: registry draft (principles/registry.yaml v0.1.0-draft)

- Tool: Claude Code (cloud session), project thread "Build the Ground Map registry".
- Model: claude-opus-5-5 (configured model id; the serving model was not independently confirmed).
  Source retrieval used web-fetch subagents running in the same session.
- Prompt: the user's build brief of 2026-11-26 (steps 1–6, rules, definition of
  done), with the decisions: v1 primitive is strict full factive mediate ground;
  sets in Isabelle, bounded-size ground predicates (≤ 3 grounds) in the
  first-order mirror; empty and infinitary grounds as registry entries; stop for
  review after step 1.
- What the model did: searched for open-access copies of the sources; extracted
  verbatim formulations by automated text extraction (Woods 2018 published PDF;
  Krämer 2013 accepted manuscript; Korbmacher 2018 I/II and Correia 2014
  repository copies); drafted families, formal statements and reading choices.
- What the model could not access: Fine 2010, Fine 2012a, Fine 2012b, Fritz 2022
  (abstract only), deRosset & Fine 2023. Entries citing them are marked
  `unverified` or `secondary`.
- Human review: pending (step 1 review stop).

## 2026-11-26 — Decision note, machine checks, source verification (registry v0.1.1-draft)

- Tool: Claude Code (cloud session), same project thread. Model: claude-opus-5-5
  (configured id; serving model not independently confirmed). Source retrieval
  for Kment, Goodman and Fritz 2023 used web-fetch subagents.
- Prompts: (1) the user's request for fuller context on registry decisions 1–3
  and for a proof check and literature check of X.RUSSELL.ALL; (2) "here are
  the requested PDFs", relayed with the instruction to verify quotations and
  page references in the registry and the decision note and update the
  verification tags.
- What the model did: wrote the decision note (Claude Doc "Ground Map: registry
  decisions, explained"); installed Isabelle2026 (tarball SHA-256
  858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d) after the
  user's environment allowed isabelle.in.tum.de and dists.isabelle.cit.tum.de;
  wrote and built isabelle/Russell_Checks.thy (session Ground_Map_Checks; no
  sorry, oops or axioms); extracted text from the user's PDFs (Fritz 2022
  published, with a hidden text layer from another article filtered out by font;
  Fine 2012b published; Fine 2012a author manuscript; deRosset & Fine 2023
  preprint; Fine & deRosset 2024 x2; deRosset 2015) and checked quotations and
  pages against them; revised registry to 0.1.1-draft and the decision note.
- Not available: Fine 2010; Lovett 2019; Krämer 2013 journal pages; CUP pages of
  Fine 2012a. deRosset & Fine 2023 not yet mined.
- Human review: pending (decisions 1–3 open).

## 2026-11-26 — Fine 2010 and Lovett verification (registry v0.1.2-draft)

- Tool and model as above (claude-opus-5-5 configured).
- Prompt: reviewer accepted manuscript pagination for Fine 2012a; then supplied
  Fine 2010 and Lovett 2020 with "Here you go", relayed with the instruction to
  verify the entries citing them and update their tags.
- What the model did: extracted text (Lovett's rule schemas read from a page
  image); re-tagged every fine2010 citation as published-page; corrected the
  DISJ.BOTH attribution; added DISJ.WEAK, EX.WEAK and witness f_tem; split the
  Fine universal target; wrote isabelle/Fine_Checks.thy (4 theorems, no
  sorry/oops/axioms, builds in Isabelle2026); updated the decision note.
- Not yet mined: Fine 2010 sect. 8; Lovett sects. 7–8 (weak ground, outside v1).

## 2026-11-26 — Reviewer decisions D1–D3 implemented (registry v0.2.0-draft)

- Tool and model as above (claude-opus-5-5 configured).
- Prompt: "Implement recommendations" (reviewer), relayed as approval of the
  decision-note recommendations for decisions 1–3, to be implemented and recorded
  with date and version.
- What the model did: designed the formula layer (datatype fm, den, lam, fv, subf,
  lvl, tfree), adm-based comprehension (C1, C2, C3d, C3s), BETA family, defined
  immediate ground IG/IPG (Fritz p. 322) with IMM.CONJ, and Woods vacuity vacW;
  wrote isabelle/Signature.thy (no sorry/oops/axioms) with kramer_v2,
  kramer_vacuous, grain_from_conj_imm, fritz_cantor_imm, fritz_p315_imm; restated
  the affected registry entries; recorded D1–D3 in registry section `decisions`.
- Reading choices made by the model, flagged in the registry: the clause
  "G Γ q" in IG; vacW's choice of presentation and its one-world test; C2 bound
  k = 1; BETA.GROUND with distinctness.
- Human review: decisions approved; the encodings themselves await review.

## 2026-11-27 — Fritz main result; step 3 validation (registry v0.2.1-draft)

- Tool and model as above (claude-opus-5-5 configured).
- Prompt: "Proceed" (reviewer), after the report proposing Fritz's seven
  principles and then step 3. The CUP volume of Correia & Schnieder (2012) was
  supplied in another thread and used for Fine 2012a page numbers.
- What the model did: wrote isabelle/Fritz_Main.thy (Fritz §2.4 for any factive
  relation and for IPG), isabelle/No_Finite_Models.thy (finding F1), added
  fine_universal_sp; added IMM.FRITZ7; recorded step 3 as passed; moved Guide
  citations to CUP pages. All theories build in Isabelle2026, no sorry/oops/axioms.
- Human review: step 3 review stop (per the brief).

## 2026-11-27 — Decision D4 (infinite-model class)

- Tool and model as above.
- Prompt: reviewer chose "Add an infinite-model class" on a decision card that
  presented finding F1 (no finite models for CL.PROP + TRANS.P + IRR.F with any of
  CONJ.BIN, DISJ.ONE, TR.FULL).
- What the model did: recorded D4 in principles/registry.yaml (classes refuted,
  finite-model, infinite-model, unknown; infinite-model certified by a model built
  in Isabelle, e.g. a term model) and marked F1 as decided. No proofs changed.
- Human review: decision made by the reviewer; certificate construction not yet done.

## 2026-11-27 — Repository scaffold

- Tool and model as above.
- Prompt: "Go ahead and create the GitHub repository" (reviewer).
- What the model did: wrote README.md, TOOLS.md (pinned Isabelle2026 + sha256),
  LICENSE (BSD-3-Clause, the model's choice, matching the AFP's licence; awaiting
  reviewer confirmation), scripts/check_no_sorry.sh, a GitHub Actions workflow that
  verifies the pinned tarball, checks for sorry/oops/axiomatization and builds the
  session, and empty results/ and docs/. The session could not create the GitHub
  repository itself (API refused), so the reviewer creates it and the model pushes.
- Human review: pending.

## 2026-11-27 — Push to GitHub; Korbmacher's puzzle

- Tool and model as above.
- Prompts: "Approve", "Let's go" (reviewer; read as go-ahead for step 4), plus
  Korbmacher's 2015 slides.
- What the model did: pushed the history to ssaillant/ground-map (repo created by
  the reviewer); wrote isabelle/Korbmacher_Checks.thy (diagonal witness as an
  explicit hypothesis; disjunction and double-negation versions; untyped
  response); registry entries for the new sources and candidate puzzles. Builds in
  Isabelle2026, no sorry/oops/axioms.
- Human review: pending.

## 2026-11-27 — Step 4 groundwork: encoding, order, driver, model verifier

- Tool and model as above.
- Prompt: "Let's go" (reviewer).
- What the model did: isabelle/Principles.thy (all registry entries as constants),
  isabelle/Order.thy (proved implications used for propagation), scripts/driver.py
  (Sledgehammer/Nitpick batches via process_theories; classes refuted, finite-model,
  trivial-only, unknown; cache results/queries.jsonl), scripts/verify_models.py
  (second, Python implementation of the semantics that re-checks each Nitpick
  model; tested to reject corrupted models). CI fixed to use the https mirror.
- Human review: pending.

## 2026-11-27 — Fritz 2020 checked; five new sources

- Tool and model as above.
- Prompt: reviewer upload of Goodman 2023, Genco–Poggiolesi–Rossi 2021, Krämer & Roski
  2015, Poggiolesi 2022, Fritz "On higher-order logical grounds".
- What the model did: read Fritz in full; wrote isabelle/Fritz2020_Checks.thy (the
  beta-grounding cases: against asymmetry, and with transitivity against
  irreflexivity); registry target P.FRITZ2020.BETAG and bibliography entries.
  Builds, no sorry/oops/axioms. The other four papers were only identified.
- Human review: pending.

## 2026-11-27 — Propagation fix; refutation replay; results page; README for philosophers

- Tool and model as above.
- Prompt: reviewer's questions about legibility and novelty (relayed by the coordinator).
- What the model did: found and fixed unsound propagation into formula-layer
  entries (records migrated conservatively: refutation keys widened, models kept);
  stopped the third cloud growth run; scripts/replay.py (20/20 refutations replay,
  isabelle/Results_Refutations.thy, built in CI); verifier parsing fixes (111/111
  models verified; corruption test fails as it should); scripts/summarize.py
  generating docs/results.md, checked in CI; README rewritten for philosophers.
- Human review: pending.

## 2026-11-27 — Isabelle model certificates for the 12 principles unknown on their own

- Tool and model as above (Claude Code, cloud session; Isabelle2026 pinned, hash checked).
- Prompt: "Maybe the one I can do now?" then "Proceed" and "Approve" (reviewer), relayed by
  the coordinator as: classify the registry principles that were unknown when tested alone.
- What the model did: found 12 (the 11 listed on the results page plus IRR.W, never
  queried alone); wrote isabelle/Model_Certificates.thy (locale gsig with the signature's
  constants as parameters, faithfulness lemmas K_* against Signature/Principles, five
  models MA-ME with N1-N5 evidence, theorem imm_fritz7_no_finite_model); records in
  results/isabelle_models.jsonl; summarize.py section 4; registry finding F2; README.
  Session builds, no sorry/oops/axioms.
- Reading choices made by the model and flagged for review: N3 counted as vacuous when a
  package selects no introduction entry; N4 stated with an explicit witness pair; Isabelle-
  built models with finite carriers classed as finite-model although scripts/verify_models.py
  cannot re-check them (it does not implement the formula layer).
- Human review: pending.

## 2026-11-27 — Infinite-model certificate M1 (decision D4)

- Tool and model as above (Claude Code, cloud session; Isabelle2026 pinned, hash checked).
- Prompt: "Looking good, now infinite models" (reviewer).
- What the model did: wrote isabelle/Models.thy. The principles are restated over a record
  of operations (gstr) and lemma `fidelity` proves that at the actual constants each
  restatement is the definition in Principles.thy. Term model M1: propositions are closed
  terms, application is a constructor of its own, ground is the least relation closed
  under the package's introduction principles, cut and amalgamation. Theorem M1_package
  certifies a 20-entry classical package with N1, N2, N5 (finding F3); M1 refutes BETA.ID
  and BETA.GROUND. Lemma neg_as_function_refutes mechanizes Goodman 2023's negation variant
  of Krämer's puzzle (finding F4). Record in results/isabelle_models.jsonl; summarize.py
  lists Isabelle-built packages and checked non-candidates. Literature check against
  Fritz 2020 (read in full earlier) and Goodman 2023 sections 1-2 (PDF pp. 4-10): the
  consistency result is not new (Goodman 2023 sec. 2, appendices A-B).
- Reading choices made by the model and flagged for review: dependence uses Fine-style
  polarity clauses (negated conjunctions depend on negated conjuncts); the metatheoretic
  step from the restated principles to the uninterpreted constants is stated in text,
  not checked; whether M1 is a sub-case of Goodman's appendix A models is an inference
  not yet checked (his section 2 negation yields mere truth conditions, so NEG.DN fails
  there).
- Human review: pending.

## 2026-11-27 — Independent faithfulness audit; second opinion on the certificate rules

- Tool: Claude Code (cloud session), project thread "Review formalizations against the
  sources"; Isabelle2026 pinned, hash checked. Source retrieval for works not in the
  project files (Krämer 2013, Woods 2018, Korbmacher 2018a/b, Correia 2014) used
  web-fetch subagents in the same session, which return verbatim fragments of at most
  125 characters.
- Model: a different model from the entries above, at the reviewer's request. Its
  identifier is recorded in the project thread and is to be entered here by the reviewer.
- Prompt: "let's open up a thread to read the sources again but with [the model named by
  the reviewer] and do/review 1 and 2" (reviewer), where 1 is the faithfulness of the
  formalizations and 2 the four certificate rules; with the coordinator's note asking for
  a per-entry verdict table that separates textual evidence, verification and inference,
  and for clear citation errors only to be fixed.
- What the model did: re-read every cited passage it could reach (page images for Fine
  2012b, Fritz 2022 and Lovett's rule display); compared each registry statement with
  Principles.thy and each puzzle proof with the published derivation; wrote
  docs/audit-2026-11-27.md and isabelle/Audit_Checks.thy; corrected five citation errors
  in the registry (listed in the report, section 7). No statement and no status label was
  changed.
- Main results, all for review: four restricted entries are provably equivalent to their
  unrestricted counterparts in the current encoding; the registry's chain convention is
  not what Principles.thy implements; "trivial-only" is assigned without a model; Fine's
  partial Universal Grounding has no entry; Fine's Cut was misquoted from an OCR layer.
- Human review: pending.

## 2026-11-27 — Repairs after the audit (registry 0.3.0-draft)

- Tool: Claude Code (cloud session), the same project thread as the audit; Isabelle2026
  pinned. Sources were read from the project files (page images where the text layer is
  unreliable); nothing was re-fetched for the repair.
- Model: the same model as the audit entry above; identifier to be entered by the
  reviewer.
- Prompt: "Please repair all" (reviewer), in reply to the audit report. Read as: carry
  out the repairs proposed under findings A1 to A4 and the report's list "Proposed and
  not done".
- What the model did: changed the four restricted entries to closed formulas in
  Principles.thy and in the certificate locale; built the model MG
  (isabelle/Restricted_Models.thy); added four partial-ground entries and proved the
  Krämer and Fine targets from the registry constants (isabelle/Puzzle_Packages.thy);
  renamed the search class trivial-only to refuted-at-N1 and recomputed 22 search rows;
  rewrote the registry's convention on chains, added its `implications` section,
  decision D5, findings F5 and F6, source additions and flagged readings; regenerated
  docs/results.md; added section 10 to the audit report.
- Decisions the model took itself, listed in the registry under D5
  (`choices_made_in_applying_it`) and in the report, section 10: C2 left unchanged;
  EX.LEV closes the instance only; three partial entries beyond the one the audit named;
  CL.PROP added to one puzzle target.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/replay.py (20 of 20
  refutations replayed); scripts/verify_models.py (113 of 113 models, two at level N0).
- Human review: pending.

## 2026-11-27 — Open questions of the repair (registry 0.3.1-draft)

- Tool: Claude Code (cloud session), the same project thread as the audit; Isabelle2026
  pinned. No source was read or re-fetched.
- Model: the same model as the audit entry above; identifier to be entered by the
  reviewer.
- Prompt: "What are we missing here? The choices you made, nice. You see that it doesn't
  change, it's bound still, does not. Makes sense to me. So let's try to establish what
  we haven't established, with the exception of the page numbers. If it's not already in
  the information, I don't think I have it." (reviewer). Read as: the choices made in
  applying D5 are accepted; settle the items the report lists as not established, page
  numbers excepted; say what is missing.
- What the model did: built the models MH, MS and MT (the last after reporting, to turn an
  inference in finding F8 into a checked model) and proved that the sentence-position
  package without CL.PROP has no finite model (isabelle/Separation_Models.thy); proved
  each puzzle from the admissibility of the one witness it uses, and Fine's universal
  package refuted with typed truth entries (isabelle/Puzzle_Packages.thy); proved two
  earlier inferences (isabelle/Order.thy); wrote scripts/separations.py and stored seven
  separating models; added findings F7 and F8, the `reviewed` field of D5 and the
  restructured `implications` section to the registry; added section 8 to the generated
  results page and section 11 to the audit report.
- Decisions the model took itself: none that changes a statement. The three COMP pairs
  were moved from the rank pairs to a list of their own. A change to comprehension (one
  entry per witness) is proposed to the reviewer and not made.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/verify_models.py (113 of
  113); the seven separating models re-checked by the independent evaluator.
- Human review: pending.

## 2026-11-28 — Witness entries (registry 0.3.2-draft, decision D9)

- Tool: Claude Code (cloud session), the same project thread as the audit; Isabelle2026
  pinned. No source was read or re-fetched.
- Model: the same model as the audit entry above; identifier to be entered by the
  reviewer.
- Prompt: the reviewer chose the option "Add four witness entries" on a decision card
  asking "Add comprehension entries weaker than C1, one per witness?". The card's text
  for that option: "Each asserts that one witness is admissible; C1 stays and implies
  them. I restate the puzzles with them and try to build the typed-truth model."
- What the model did: defined W_ID, W_TR, W_EM and W_TEM (isabelle/Principles.thy) and
  proved that C1, C2, C3d and C3s imply them (isabelle/Order.thy); proved each puzzle
  with its witness entry (isabelle/Puzzle_Packages.thy); built model MU and restated
  model MT with the entries (isabelle/Separation_Models.thy); added the family WIT,
  decision D9 and finding F9 to the registry and restated five puzzle targets; added the
  entries to the search tables (scripts/driver.py); added section 12 to the audit report.
- Decisions the model took itself, listed in the registry under D9
  (`choices_made_in_applying_it`): a family of its own for the entries; no entry denying
  admissibility; targets restated with the witness entries; the automatic search not
  rerun.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/verify_models.py (113 of
  113); scripts/summarize.py reproduces docs/results.md.

## 2026-11-27 — Non-classical families: strong Kleene, Korbmacher's untyped repair, Poggiolesi

- Tool and model as above (Claude Code, cloud session; Isabelle2026 pinned, hash checked).
- Prompt: "yes" (reviewer), to the coordinator's proposal to add the non-classical families -
  (a) Korbmacher-style grounding restricted to grounded truths, (b) a Kripke-style
  fixed-point truth predicate, (c) Poggiolesi's finer-negation repair of Wilhelm.
- What the model did: read korbmacher2015 (slides), fine2010 sect. 8 and notes 12-15,
  poggiolesi2022 in full, Goodman 2023 sect. 4; web checks of Litland 2022, Korbmacher
  2018b, Schindler 2014 and the PhilArchive citations of Wilhelm 2021 (via fetch, summary
  level). Wrote isabelle/Poggiolesi_Checks.thy (Wilhelm's inconsistency; Poggiolesi's
  published interpretation fails her condition (1); a normal-form model proves her
  theorem), isabelle/NonClassical.thy (strong Kleene definitions and order lemmas; liar
  results; Fine p. 109 reproduced; DISJ.ONE refuted under SK twice; Korbmacher's untyped
  repair plus foundation refuted) and isabelle/Kripke_Model.thy (strong Kleene term model
  K1 with Kripke stages and efficient ground; certifies Fine's compromise package with
  BETA.ID and C3d at N1, N2, N5). Registry section `proposed` (0.3.0-draft, pending
  review), candidates P.WILHELM.2021 and P.POGGIOLESI.2022, findings F5-F8 (renumbered F10-F13 and decision D6 when merged onto the audit, 2026-11-28). Session builds,
  no sorry/oops/axioms.
- Reading choices made by the model and flagged for review: T stays bivalent at the
  metalevel (gaps are propositions with neither T p nor T (neg p)); Fine's existence
  predicate and putative domain omitted; bigconj a gap in K1; strict efficiency, not
  fn. 13's broadened notion; SR.LIAR as identity; DIAG.K non-atomic; Fund read as atomic and
  Korbmacher's slide-3 formula taken as a principle he does not assert; Poggiolesi's ≅ read
  literally, ≐ as any relation containing it, Leibniz's law as a congruence reading.
- Not entered in the enumeration (driver.py) or results/ until the reviewer adopts the
  entries.
- Human review: pending.

## 2026-11-27 — Follow-ups on the model-certificate review questions

- Tool and model as above.
- Prompt: reviewer's questions on the four choices (re-checking, N3, N4, classicality) and
  "If you haven't checked whether [Fritz 2022] already states the finite case, then check."
- What the model did: read fritz2022 pp. 304-310 and 327-329 (page images) and, through a
  fetch subagent, Fritz "Operands and instances" (RSL 2023) pp. 188-201; added N4_pairs to
  Principles.thy and the locale (the registry's four shapes), proved for every model;
  built model MF (IMM.FRITZ7 with CL.PROP, CL.QUANT, TS.FULL); updated F2 with the
  literature check and MF. Session builds, no sorry/oops/axioms.
- Human review: pending.

## 2026-11-27 — Decisions D7 and D8 applied

- Tool and model as above.
- Prompt: reviewer, "Let's go with option A" (re-checking) and "then we should fix that" (N4 in
  all-true models); housekeeping and encoding gap noted (the latter is repaired in PR #4).
- What the model did: merged the audit branch (registry 0.3.0-draft) into this branch;
  registry 0.5.0-draft with decisions D7 (certificate kinds nitpick+python / isabelle-kernel)
  and D8 (N4 only where CL.PROP holds); model records relabelled (MA-ME at N3, MF and MG at
  N5); lemma MG_N4s; results page column "Certificate". Build passes, no sorry/oops/axioms.
- Human review: pending.

## 2026-11-27 — M1 non-triviality N3 and N4

- Tool and model as above (Claude Code, cloud session; Isabelle2026 pinned).
- Prompt: correction relayed by the coordinator from the certificates thread (M1's record
  claimed N5 with only N1, N2 and N5_chain proved; levels are cumulative).
- What the model did: proved N3 instances for all nine introduction entries of the M1
  package (M1_N3) and N4_pairs (M1_N4_pairs, pair at an atom and its double negation;
  CL.PROP holds, so N4 counts under D8), with a fidelity clause for N4_pairs; corrected the
  M1 record, finding F3 and the changelog.
- Human review: pending.

## 2026-11-28 — Merge of main (PR #4) into this branch; lemma MF_not_IMM_CONJ

- Tool and model as above.
- Prompt: none new from the reviewer; the audit thread noted that PR #4 had merged and
  suggested that model MF separates IMM.FRITZ7 from IMM.CONJ with classical truth.
- What the model did: merged main (registry 0.3.2-draft) into this branch, keeping both
  changelogs under 0.5.0-draft; proved MF_not_IMM_CONJ and MF_separates_IMM
  (isabelle/Separation_Models.thy); proved MG_N4s; relabelled the records M1, MS, MT, MU
  to N2 under the cumulative reading of the levels and D8, keeping the issued value in
  `nontriviality_as_issued`.
- Correction after the audit thread pointed out existing N3 lemmas: added MT_N4s, MU_N4s,
  MT_N3_disj and MS_N3_disj (DISJ.ONE instances with distinct disjuncts) and set MT and
  MU to N5, MS to N3 (N4 excluded by D8). M1 is left to PR #6, which proves its N3 and N4.
  Dated notes added to docs/audit-2026-11-27.md where it calls the classical IMM question
  open.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/verify_models.py;
  scripts/summarize.py regenerates docs/results.md.
- Human review: pending.

## 2026-11-28 — Woods's substantive irreflexivity against the Krämer and Fine targets (registry 0.7.0-draft)

- Tool and model as above (Claude Code, cloud session; Isabelle2026 pinned; the search ran on
  GitHub Actions, workflow search.yml, run 46125372163).
- Prompt: reviewer, 2026-11-28: "First, build that model in Isabelle with the existing method
  [...]. Then define the real test: Fine's packages with IRR.W in place of IRR.F (Woods's
  objections 3 and 5, disjunction and ∀p(p ∨ ¬p)). Run those as a search on GitHub, then
  hand-build models for whatever survives."
- Sources: Woods 2018 pp. 640-645 was read through a web extraction of the open-access PDF
  (page numbers given, only short fragments verbatim); the file is not in the project's
  sources. Paraphrases in the registry are marked as such.
- What the model did: wrote isabelle/Woods_Models.thy (theorems on what IRR.W demands under
  classical truth, Woods's Objection 3, controls with ASYM.P; models MW, MV, MV1-MV3, MY,
  MY2, MZ, MZ2, MQ, MQ2, MX, MX2; ALL.TOT in MV); chose the seven test packages and the
  search set of 229 packages (scripts/woods_targets.py); added a `targets` mode to
  scripts/driver.py and to the search workflow; ran the search and replayed its
  refutations; wrote scripts/woods_report.py and section 9 of the results page; registry
  0.7.0-draft with puzzles.irr_w_tests and findings F14-F17. No entry, statement or decision
  of the registry was changed.
- Reading choices made by the model and flagged for review: which packages count as the
  test (IRR.W for IRR.F and nothing else changed); C2 as the comprehension level for
  Objection 3; ALL.TOT read with tot as a constant function, which does not test Woods's
  reply to Objection 5; the one-world vacuity test (decision D2) throughout.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/replay.py (25 of 26
  recorded refutations replay; the one that does not is covered by woods_obj3_refuted);
  scripts/verify_models.py; scripts/summarize.py regenerates docs/results.md;
  scripts/woods_report.py finds no package both modelled and refuted.
- Not done: models for the packages with IMM.CONJ or IMM.FRITZ7 (14 packages, unknown);
  higher-level models for single identity entries; a literature check on novelty beyond the
  project's sources.
- Human review: pending.
- Addition the same day, after the reviewer supplied page images of Woods 2018 p. 645 with
  fnn. 36-38 and asked whether his comments change the options: the registry's reading
  of p. 645 was checked against the images and extended; Part 11 of
  isabelle/Woods_Models.thy (totality_substitution_false, totality_reply_vacuous,
  totality_one_world, totality_example) and finding F18 were added. The reading of the
  totality fact used there is the model's and is flagged for review; the reviewer's point
  that a list can be treated as a function corrected an earlier claim of the model's.
  Checks: full session build; scripts/check_no_sorry.sh. Human review: pending.

## 2026-11-28 — Woods's proposal without totality facts; level corrections (registry 0.7.0-draft, finding F19)

- Tool and model as in the entry above on Woods's substantive irreflexivity (Claude Code, cloud
  session; Isabelle2026 pinned).
- Prompt: reviewer, 2026-11-28: "do option 4 as well", option 4 being the model's own proposal
  to test Woods without totality facts under a constraint that only rule-generated grounds
  exist.
- AI contribution: the design of the model MR (structured propositions as a datatype with
  closures, classical truth by evaluation over truth values, ground as an inductive
  definition), every proof in isabelle/Rule_Generated.thy, finding F19, the proposed entry
  proposed.GEN.RULES and its flagged readings. The choice of rules, the reading of
  "rule-generated" and the comparison with Woods's reply are the model's and are pending
  review. The claim that a failure of the one-world test is a failure of Woods's modal test,
  and the claim that the test is trivial without its third clause, are inferences that
  Isabelle did not check.
- Correction made by the model to its own earlier work in this version: the records of MV, MY
  and MZ claimed N5 with N3 instances for only some of their introduction entries. Missing
  instances proved (MV_N3_more, MY_N3_more, MZ_N3_more); records of MV1-MV3 split, with
  CONJ.INF at N2. One package of the search set moved from N5 to N2.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/woods_report.py;
  scripts/verify_models.py; scripts/summarize.py regenerates docs/results.md.
- Human review: pending.

## 2026-11-28 — Search results open their own pull request

- Tool: Claude Code (cloud session), project thread "Automate search results PRs". Model:
  claude-opus-5-5 (configured id; serving model not independently confirmed).
- Prompt: the coordinator's brief, relaying that the reviewer created a fine-grained token
  saved as the Actions secret RESULTS_PR_TOKEN: when the search workflow finishes it should
  commit its results to a branch and open a pull request against main with that token, so
  that the required isabelle check runs; fail loudly if the secret is missing or expired;
  leave the run in progress (46120076428) alone.
- What the model did: added scripts/publish_results.sh (token check, choice of base, merge,
  re-verification, regeneration of docs/results.md, push, pull request), a token job that
  gates the search, a token_check_only input, and a local test against a stand-in remote and
  API (scripts/tests/). Ranked refuted-at-N1 above unknown in scripts/merge_results.py (the
  same one-line change as on the Woods branch).
- Checks: scripts/tests/publish_results_test.sh (six cases pass); token check run on GitHub
  (see the pull request).
- Human review: pending.

## 2026-11-28 — Korbmacher 2018b: registry 0.8.0-draft (decision D10)

- Tool: Claude Code (cloud session), project thread on Korbmacher 2018b. Model: to be
  filled in by the reviewer.
- Prompt: the coordinator relayed the reviewer's upload of Korbmacher 2018b (JPL 47) with
  the request to compare finding F9 with Korbmacher's results, check the registry's
  Korbmacher entries, and propose entries and targets; after the report, the reviewer's
  instruction "lets do 1-4 and revisit 5 afterwards".
- What the model did: read the paper in full from page images (the text layer drops ◁);
  wrote the report (docs/korbmacher-2018b.md); added entries TS.T3 and NEG.ALL
  (isabelle/Principles.thy); proved the three truth targets without TS.FULL and the
  falsity version P.KORBMACHER.APF (isabelle/Puzzle_Packages.thy); built model MK of the
  typed target and proved TS_T3_not_FULL and TS_T3_grain (isabelle/Korbmacher_Typed.thy);
  edited the registry (D10, targets, findings F20-F23, F9 and F11 text, sources with
  pages), driver.py ENTRIES and LAMB, and the MK, MT and MU model records.
- Not done: item 5 of the report (the apparent inconsistency of Korbmacher's Lemma 3 with
  APD_F), deferred by the reviewer; no search rerun with the new entries.
- Checks: full session build with the pinned Isabelle2026; scripts/check_no_sorry.sh;
  scripts/verify_models.py; scripts/summarize.py regenerates docs/results.md.
- Human review: pending.

## 2026-11-28 — Krämer 2013, Donaldson (draft), Litland 2015 against F9; merge of PR #9

- Tool: Claude Code (cloud session), same thread as the Korbmacher 2018b entry. Model: to be
  filled in by the reviewer.
- Prompt: the coordinator relayed the reviewer's upload of the three sources ("a few more")
  with the request to read them against F9/F23, update the novelty statement in PR #10,
  check P.KRAMER against Krämer 2013, and propose a target for Litland's argument if one is
  warranted.
- What the model did: merged main (PR #9) into the branch and resolved the conflicts;
  read the three sources (Litland's Figure 1 and Donaldson's appendix from page images);
  added TR_PART_A, TR_PART_TI, MK_TR_A and MK_truth_targets_source_form
  (isabelle/Korbmacher_Typed.thy), which qualify finding F20; edited F9, F11, F20, F22,
  F23, TR.PART, TR.FULL, P.KRAMER, P.LITLAND.INTERNALITY and the bibliography; wrote the
  addendum to docs/korbmacher-2018b.md. Proposals there are not implemented.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/verify_models.py;
  scripts/summarize.py; scripts/woods_report.py after the merge.
- Human review: pending.

## 2026-11-28 — Decision D11: TR.PART.A and P.DONALDSON.SP

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
- Prompt: the reviewer's reply accepting proposals 1 and 2 of the addendum ("I would add
  target P, Donaldson, SP. Add the sources form of the Aristotelian principle as an entry,
  yes.").
- What the model did: added TR_PART_A to isabelle/Principles.thy; proved donaldson_sp_W,
  TR_PART_A_TS_FULL and the *_A refutations (isabelle/Puzzle_Packages.thy); extended
  MK_package with TR.PART.A and the faithfulness lemma; edited the registry (D11, entry
  TR.PART.A, target P.DONALDSON.SP, source_form_variant on the truth targets, finding F24),
  driver.py ENTRIES and the MK record.
- Checks: full session build; scripts/check_no_sorry.sh; scripts/verify_models.py;
  scripts/summarize.py.
- Human review: pending.

## 2026-11-28 — Skiles attribution marked secondhand; Skiles chapter and SEP entry checked

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
- Prompt: the reviewer asked that the attribution to Skiles (Krämer fn. 6) be recorded as
  secondhand; the coordinator relayed two sources (Skiles, "Identity and the Epistemology of
  Grounding"; SEP "Metaphysical Explanation") to check for the manuscript and the puzzles.
- What the model did: edited F9's NOVELTY text and the bibliography; searched the Skiles
  chapter (PDF) and had a fetch subagent read the SEP entry (sects. 1-7.2 verbatim,
  bibliography only as a summary); added addendum A6 to docs/korbmacher-2018b.md.
- Checks: registry parses; scripts/verify_models.py; scripts/summarize.py. No Isabelle change.
- Human review: pending.

## 2026-11-28 — SEP "Metaphysical Explanation" read in full

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
- Prompt: the reviewer asked for the rest of the SEP article to be read.
- What the model did: had the fetch subagent read the remainder of the page (end of sect. 7.2,
  bibliography, Other Internet Resources, Related Entries) verbatim; updated the sep_metaexpl
  bibliography entry and addendum A6 of docs/korbmacher-2018b.md. No discussion of the puzzles
  of ground was found; five bibliography titles are recorded as leads, not read.
- Checks: registry parses; scripts/verify_models.py; scripts/summarize.py. No Isabelle change.
- Human review: pending.

## 2026-11-28 — SEP "Metaphysical Grounding" read

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
- Prompt: the reviewer asked for the SEP entry on grounding to be read next.
- What the model did: had the fetch subagent read the whole entry verbatim; added the
  bibliography entry sep_grounding, addendum A7 of docs/korbmacher-2018b.md, and the entry to
  F9's not-read note. No principle, target or finding changed.
- Checks: registry parses; scripts/verify_models.py; scripts/summarize.py. No Isabelle change.

## 2026-11-28 — Results of the strong Kleene search run (46120076428)

- Tool and model as in the non-classical families entry above (Claude Code, cloud session;
  Isabelle2026).
- Prompt: the coordinator's request to check run 46120076428 and, if finished, bring its
  results into main in a small pull request with a summary, without colliding with the
  numbering of open pull request #10.
- What the model did: merged the run's records (771 queries, 4 grow runs) from branch
  search/sk-d6; replayed every refutation that contains TS.KF with TS.FULL in its place
  (59 of 59 go through) and every refutation that contains SK.PROP or SK.QUANT with those
  entries dropped (57 of 58 go through; the remaining package contains CL.PROP and
  CL.QUANT, which imply SK.QUANT by cl_sk_quant, and its replay timed out, so no reduced
  record was added for it); recorded the 107 reduced packages in results/queries.jsonl
  (batch replay-sk-2026-11-28, proof scripts in the records); fixed scripts/summarize.py so
  that a package listed as minimal is dropped when an equal-size package with a strictly
  weaker closure appears later in the ordering; regenerated docs/results.md and
  results/models_verified.jsonl. No registry change, no new D/F identifier.
- Checks: replays in Isabelle2026 (process_theories against session Ground_Map_Checks);
  scripts/verify_models.py (497 of 498 models re-verified; one model uses an evaluator
  feature not yet implemented); CI isabelle check on the pull request.
- Human review: pending.

## 2026-11-28 — P.LITLAND.INTERNALITY checked against Litland 2015 and 2023

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
- Prompt: the coordinator asked for the entry's formulation, pages and status to be checked
  against the primary texts and any fix folded into PR #10.
- What the model did: read litland2023 sect. 2 and 4.4 and litland2015 sect. 3.1 and Figure 1,
  with page images for the ground symbols; rewrote the entry's source, claim_in_source and
  registry_mapping (correcting IRR.P and TR.FULL); added litland2023 p. 12 to F9's NOVELTY;
  added addendum A8 of docs/korbmacher-2018b.md. Status unchanged.
- Checks: registry parses; scripts/verify_models.py; scripts/summarize.py. No Isabelle change.
- Human review: pending.

## 2026-11-28 — Wilhelm 2021 read against the registry (registry 0.9.0-draft)

- Tool and model as in the non-classical families entry above (Claude Code, cloud session;
  Isabelle2026).
- Prompt: the reviewer supplied wilhelm2021; the coordinator asked for it to be read against
  the registry with a report before any change, then (after PR #10 merged) for the proposed
  edits to be made with the two readings of ≈ left to the reviewer.
- What the model did: read the two pages; compared Wilhelm's conditions (1)-(8) with
  Poggiolesi's restatement (same content); restated P.WILHELM.2021 from Wilhelm's text (two
  theorems); added wilhelm_thm1 (Wilhelm's route) and wilhelm_thm2 (Theorem 2, whose proof
  Wilhelm gives only as "analogous") to isabelle/Poggiolesi_Checks.thy with Leibniz's law in
  the grounded place only; added Wilhelm as a source of proposed.WP and two FLAGGED readings
  (what ≈ expresses, left open; the form of Leibniz's law).
- Checks: session Ground_Map_Checks builds in Isabelle2026; scripts/check_no_sorry.sh;
  docs/results.md regenerated (version line only).

## 2026-11-28 — Finding F25: inconsistency among Korbmacher 2018b's printed results

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
- Prompt: the reviewer asked for more on item 5 (Finding C) and chose "Finding plus Isabelle
  check" on the decision card.
- What the model did: re-read Lemma 3, T1, T3, G3a, APD_F, RP11-RP13, fn. 24 and the standard
  model (pp. 203-214) in the PDF; wrote isabelle/Korbmacher_Lemma3.thy (two inconsistency
  lemmas over an abstract code type, two toy repair models); added finding F25 and registry
  0.9.1-draft (renumbered from 0.8.1 after PR #12 merged); updated the TS.TYPED caveat and sect. 4 of docs/korbmacher-2018b.md.
- Checks: isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh; registry
  parses; scripts/verify_models.py; scripts/summarize.py.
- Human review: pending.
- Addendum (same day): at the reviewer's request ("run the test") tested Poggiolesi's
  repaired conditions with ≈ read as identity of propositions (congruence for single
  negation). Result: inconsistent - finding F26, theorem poggiolesi_full_identity and
  corollary poggiolesi_LEIBNIZ_not_negc in isabelle/Poggiolesi_Checks.thy; hand derivation
  first, then Isabelle2026 (session builds). Novelty not claimed.

## 2026-11-28 — Replay of every search refutation in Isabelle

- Tool and model as in the non-classical families entry above.
- Prompt: the reviewer asked why the minimal refuted packages on the results page were not
  all checked in Isabelle, and then said "go ahead" to replaying all of them and adding the
  replay to the results pipeline.
- What the model did: scripts/replay.py now imports NonClassical (needed for the strong
  Kleene entries), checks in batches of 25 that split on timeout, and is incremental by
  default (--all rechecks everything); isabelle/ROOT puts Results_Refutations after
  NonClassical and raises the session time limit from 600 to 1200 s; publish_results.sh
  replays new refutations when ISABELLE is set, and the merge job of search.yml installs
  Isabelle and builds the heap (job limit 120 min). Full replay run locally.
- Checks: 292 of the 293 refuted records replay (36 min, local, 4 threads); session builds
  in 2 min 19 s locally; incremental rerun reproduces the same files; the one record that
  does not replay stays marked not replayed. scripts/tests/publish_results_test.sh - cases
  inmain and open fail both with and without this change (not investigated).
- Human review: pending.


## 2026-11-28 — Finding F27: antisymmetry and contingent truths (registry 0.9.3-draft)

- Tool: Claude Code (cloud session), thread "Assess antisymmetry-necessitation short paper".
  Model: to be filled in by the reviewer. Isabelle2026.
- Prompt: the reviewer asked for an assessment of two candidate short papers - the argument of
  finding F16, and his own argument that antisymmetry, unrestricted existential grounding and
  conjunction grounding make every truth necessary - with the second to be machine-checked. The
  reviewer's messages included assessments he had obtained from another AI system; their claims
  were checked against the sources and the repository before use.
- What the model did: wrote isabelle/Antisymmetry_Collapse.thy (the identity from registry
  entries; a valuation over worlds as a theorem parameter; the necessity and collapse theorems;
  the premise about identity; routes through the universal and through β-grounding; the
  non-factive refutation; three lean two-world models); added finding F27 and registry
  0.9.3-draft; reworded finding F11 (K1's level is N2 with the chain condition, not N5). Read
  kramer2013, lovett2020, goodman2023, correia2026 and litland2015 sect. 6.8 from the project's
  files; read woods2018 and five further works through page fetches that return fragments.
- Checks: isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh; registry parses;
  scripts/verify_models.py (no change); scripts/summarize.py.
- Human review: pending. The readings flagged in F27 and the literature check are the reviewer's
  to judge; novelty is not claimed.

## 2026-11-28 — Finding F27, second pass: structural form first (registry 0.9.3-draft)

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
  Isabelle2026.
- Prompt: the reviewer agreed that the structural theorem should take precedence over the
  modal-collapse corollary, required that it name the existential grounding rule among its
  assumptions (self-grounding and the conjunction rule do not give the reverse direction), and
  listed papers for the priority check.
- What the model did: added to isabelle/Antisymmetry_Collapse.thy the theorems mutual_ground,
  mutual_ground_modal, mutual_ground_exists and not_antisymmetric (no order entry among the
  hypotheses), weak_first_mutual and weak_first_not_antisymmetric (an arbitrary weak partial
  ground with the weak rules as hypotheses), lean_mutual, and the model LD (the reviewer's
  qualification: self-grounding of E, the conjunction rule and antisymmetry hold, the direction
  from E ∧ q to E fails); anti_ex_conj is now a corollary of mutual_ground. Restated F27 with
  the structural form first; added a flagged reading (the registry's partial ground is Fine's
  partial strict ground, not his strict partial ground); corrected the literature note
  (Lovett 2020 sect. 7.2 had been under-reported). Read fine2012a p. 53, fine2012b p. 4,
  derosset_fine2023 p. 2 and lovett2020 pp. 2553-2560 from the project's files; searched
  fine_derosset2024a/b by keyword; read deRosset 2014 through a page fetch (fragments). The body
  of Correia 2017 and deRosset 2013 "What is weak ground?" could not be obtained.
- Checks: isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh; registry parses;
  scripts/summarize.py.
- Human review: pending. Novelty is not claimed.

## 2026-11-29 — Finding F27, third pass: Krämer 2020 and Correia 2017 (registry 0.9.4-draft)

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
  Isabelle2026.
- Prompt: the reviewer supplied Krämer 2020 "Puzzles" and the author manuscript of Correia
  2017, with a note (obtained from another AI system) stating that neither contains F27's
  cycle or the collapse, and proposing the status "checked; no exact antecedent found".
- What the model did: read Krämer 2020 in full and Correia 2017 in the relevant parts
  (introduction, sects. 1-2, Facts 7-20); checked each claim of the note against the texts;
  added theorems identity_or_strict_collapse and identity_or_strict_necessitation (the note's
  claim about extending Correia's logic, in the form in which it holds); recorded the result
  in F27 and added bibliography entries kramer2020 and correia2017.
- Checks: isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh; registry parses;
  scripts/summarize.py.
- Human review: pending. Novelty is not claimed; Rodriguez-Pereyra 2015, Correia 2014 from
  sect. 4 on and chapter 17 of the Routledge Handbook are not read.

## 2026-11-29 — Finding F27, fourth pass: Correia 2017 in full; correction (registry 0.9.5-draft)

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
  Isabelle2026.
- Prompt: the reviewer asked for the Correia 2017 manuscript to be read in full.
- What the model did: read sects. 3-4 (structures, Facts 3-20, system, soundness,
  completeness, the zero-grounding variant). While restating the bearing on F27 it found
  that the hypotheses of its own theorems identity_or_strict_collapse and
  identity_or_strict_necessitation (0.9.4-draft, pull request 16) are jointly inconsistent.
  Replaced them by identity_or_strict_inconsistent and by the weak-rule theorems
  identity_or_strict_weak_collapse, _weak_necessitation and _weak_structured; corrected the
  F27 claim, proof and literature note; recorded the correction in the changelog.
- Checks: isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh; registry parses;
  scripts/summarize.py.
- Human review: pending. The error was the model's, not in the reviewer's note. Novelty is
  not claimed.

## 2026-11-30 — Finding F27, fifth pass: four new sources (registry 0.9.6-draft)

- Tool: Claude Code (cloud session), project thread "Check new sources for F27 antecedents".
  Model: to be filled in by the reviewer. No Isabelle run (no theory changed).
- Prompt: the reviewer sent four PDFs (Rodriguez-Pereyra 2015; Thompson, "Metaphysical
  Interdependence", draft; Correia 2014 "Logical Grounds", copy of 2017-01-12; Correia 2024
  "The Logic of Grounding") and the link of an ontology.co grounding bibliography page.
- What the model did: copied the PDFs to the project's sources folder; read Rodriguez-Pereyra
  and Thompson in full, and at first Correia 2014 sects. 1, 4, 5 (rules) and 7.3-7.4 and
  Correia 2024 sects. 1, 2.1 and 4; at the reviewer's request (2026-11-30) read the rest of
  both Correia texts in full (second commit); all from pdftotext output (one page image checked for the page numbering of
  Correia 2014); recorded the result in F27 (literature, fifth pass) with two hand
  derivations flagged as such (the "something is true" circle in Correia 2014's system; that
  F27 is not an instance of Correia 2024's schema (II)); added three bibliography entries and
  updated correia2014. The bibliography page could not be fetched (the fetch tool could not
  read the site's robots.txt; the container's proxy refuses the host).
- Checks: registry parses; scripts/check_no_sorry.sh; scripts/summarize.py (docs/results.md
  regenerated); scripts/verify_models.py.
- Human review: pending. Novelty is not claimed.

## 2026-12-01 — Gap audit; first-order TPTP mirror

- Tool: Claude Code (cloud session), project thread "Audit gaps and build TPTP mirror".
  Model: claude-opus-5-5 (configured model id; the serving model was not independently
  confirmed). Provers: Vampire 4.8 and E 3.2.5 from the Isabelle2026 tarball (TOOLS.md).
- Prompt: the reviewer answered "Yes" to the coordinator's list of undelivered commitments,
  which proposed auditing the list against the repository and then building the TPTP mirror
  the project instructions require.
- What the model did: checked the list against the repository and pull-request history (no
  file change); wrote scripts/tptp_mirror.py, a hand translation of every registry entry that
  has a first-order rendering, into TPTP TFF0 with a sort for sets of propositions, each entry
  tagged exact / finite / witness / weakened / none; generated tptp/problems/ (the published
  puzzles with controls, Fritz 2022 sect. 2.4 lemma by lemma, the 292 search refutations
  replayed in Isabelle, and the maximal model packages whose entries are all exact); ran
  Vampire and E on them (results/tptp_mirror.jsonl); wrote docs/tptp-mirror.md (method,
  soundness of each direction, every loss of fidelity, Fritz) and the generated
  docs/tptp-mirror-results.md; added the CI job tptp-mirror.
- Reading choices made by the model: a sort of sets with named constructors instead of the
  bounded ground predicates G1-G3 the brief of 2026-11-26 names (put to the reviewer, who
  chose on 2026-12-02 to keep the set sort: decision D12, registry 0.9.7-draft); for
  Fritz's results, comprehension instances read off the Isabelle proofs; premise selection in
  the last step of Fritz's main result.
- Checks: every problem regenerates from the script; scripts/tptp_mirror.py check; registry
  parses (unchanged); no Isabelle theory changed.
- Human review: pending.

## 2026-12-02 — Audit of the argument reconstructions (no registry change)

- Tool: Claude Code (cloud session), project thread "Audit all argument reconstructions".
  Model: to be filled in by the reviewer. Isabelle2026. The session's argument-reconstruction
  skill set the report format.
- Prompt: the reviewer asked for "an audit of all the reconstructions using /argument stress
  test or reconstruction". The project coordinator read "reconstructions" as every place where
  the repository turns a published argument or principle into formal form, and asked that the
  report state that reading and its exclusions, change no registry content, and list proposed
  fixes.
- What the model did: re-read the passages behind each puzzle target and source package from
  the project's PDFs (text layer; Fritz 2022 pp. 304-310 from page images); compared each
  registry package and Isabelle statement with the source; checked that every theorem the
  registry cites exists; wrote docs/audit-reconstructions-2026-12-02.md (findings R1-R11,
  proposed fixes); added isabelle/Audit_Reconstructions.thy with Fine's (*) closing the source
  form of the universal and particular arguments for propositions, Korbmacher's Lemma 1 under
  a uniform reading of his truth predicate (two versions), the corollaries that model MK fails
  both principles, and a two-world certificate for the hypotheses of F27's
  mutual_ground_exists and not_antisymmetric. Woods 2018 is not in the project files and was
  audited only internally.
- Checks: isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh.
- Human review: pending. The proposed fixes need the reviewer's decision.

## 2026-12-02 — F27 with classical worlds (follow-up to the reconstruction audit; no registry change)

- Tool: Claude Code (cloud session), project thread "Audit all argument reconstructions".
  Model: to be filled in by the reviewer. Isabelle2026.
- Prompt: the reviewer asked for an explanation of the F27 witness model, in which one of two
  worlds makes only one proposition true, and asked for care; the coordinator asked to check in
  Isabelle whether the premises stay satisfiable with classical worlds.
- What the model did: added section (D) to isabelle/Audit_Reconstructions.thy - model MI
  (propositions as sets of two worlds, every world classical) satisfying F27's one-world
  package, its modal clauses and the classical clauses, with the conclusion computed in MI;
  and MV_no_classical_contingency (MV admits no classical world that falsifies an actual
  truth). Added an update to R3 of docs/audit-reconstructions-2026-12-02.md.
- Checks: isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh.
- Human review: pending.

## 2026-12-03 — Decision D13: Korbmacher's truth predicate read uniformly (registry 0.9.8-draft)

- Tool: Claude Code (cloud session), project thread "Audit all argument reconstructions".
  Model: to be filled in by the reviewer. Isabelle2026.
- Prompt: the reviewer asked for the options for reading Korbmacher's truth predicate (audit
  finding R1) and whether R1 bears on F27; after the explanation he chose option A on a
  decision card ("Tr as T(tr x) everywhere").
- What the model did: recorded D13 in the registry (0.9.8-draft) with its choices; qualified
  the notes of TR.PART.A (korbmacher2018b source), P.FINE.PARTICULAR, P.KORBMACHER.APF, F20 and
  F24; added korbmacher_lemma1_uniformA_registry to isabelle/Audit_Reconstructions.thy; added
  update notes to docs/audit-reconstructions-2026-12-02.md and docs/korbmacher-2018b.md;
  regenerated docs/results.md. No entry statement, target package or result changed.
- Checks: registry parses; isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh;
  scripts/summarize.py.
- Human review: pending.

## 2026-12-03 — Decision D15: Fine's (*) as the entry TR.STAR (registry 0.9.8-draft)

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
  Isabelle2026.
- Prompt: the reviewer asked to be told more about audit finding R2 and chose option A on a
  decision card ("add (*) as an entry"). The identifier D15 (not D14) was chosen because D14 is
  used by pull request 22.
- What the model did: defined TR_STAR in isabelle/Principles.thy; added K_faithful_star,
  fine_universal_TR_STAR and fine_particular_props_TR_STAR to isabelle/Audit_Reconstructions.thy;
  added the entry TR.STAR (TR family, standalone) and D15 to the registry; restated the two
  source-form variants, F20, F22 and F24(b); added TR.STAR to driver.py ENTRIES (search not
  rerun) and to the TPTP mirror's entry map (scripts/tptp_mirror.py; generated problems unchanged); noted the decision in docs/audit-reconstructions-2026-12-02.md.
- Checks: registry parses; isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh;
  scripts/summarize.py.
- Human review: pending.

## 2026-12-03 — Decision D16: audit findings R3-R10 (registry 0.9.10-draft)

- Tool: Claude Code (cloud session), same thread. Model: to be filled in by the reviewer.
  Isabelle2026.
- Prompt: the reviewer asked what findings R3-R11 are ("What are 3 through or 11? Tell me more
  about that.") and, after the explanation, chose "Notes plus the Isabelle checks" on a decision
  card. Version 0.9.10-draft and D16 because pull request 22 used 0.9.9-draft and D14.
- What the model did: new theory isabelle/Audit_Followups.thy - model MO for the hypotheses of
  identity_or_strict_weak_collapse; model MJ, a hyperintensional classical-world model of F27's
  package; Fritz 2020's refutations with EX.PART; four results restated without BETA.GROUND's
  distinctness conjunct; Wilhelm's symmetry from reflexivity and Leibniz's law. Registry notes
  changed for R3-R10 (no entry statement, target package or verdict); D16 recorded. Audit report
  updated, including a correction to R4 (the limit was already in the signature notes).
- Checks: registry parses; isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh;
  scripts/verify_models.py; scripts/summarize.py; scripts/index.py; tptp problems unchanged.

## 2026-12-03 — F27: the Donaldson and Zanetti reconstructions machine-checked

- Tool: Claude Code (cloud session), thread "Check new sources for F27 antecedents". Model: to
  be filled in by the reviewer. Isabelle2026.
- Prompt: the reviewer asked to "machine-check both reconstructions in Isabelle" (the two hand
  reconstructions of the external priority-check note of 2026-11-30, recorded in F27, seventh
  pass (c1), (c2)).
- What the model did: added isabelle/F27_Reconstructions.thy (two lean-signature locales,
  theorems donaldson_mixed_lam, donaldson_mixed_beta_id, zanetti_mixed, two-world model
  certificates and instances) and added it to the session; recorded the machine check and its
  limits in F27 (seventh pass). No entry, target, verdict or search result changed; registry
  version unchanged.
- Checks: registry parses; isabelle build (Ground_Map_Checks) passes; scripts/check_no_sorry.sh;
  scripts/summarize.py.
- Human review: pending.

## 2026-12-05 — Fidelity review packet for the candidate results

- Tool: Claude Code (cloud session), thread "Prepare fidelity review of candidate results".
  Model: to be filled in by the reviewer. No Isabelle run (no theory changed).
- Prompt: the reviewer asked to set up the review of "whether each formalization is faithful
  to its source" for the candidates of section 7 of docs/results.md (F5/MG, F9, F15, F22, F25,
  F26, F27), with every entry and formal statement each depends on, the verbatim source
  passage with page, each reading chosen with its alternatives, and what changes if a reading
  is rejected.
- What the model did: wrote docs/fidelity-review.md (a decision per candidate, with source
  passages read today on page images of Fine 2010, Fine 2012a, Korbmacher 2018b and in the
  text of Poggiolesi 2022, Wilhelm 2021, Krämer 2013 and Fine and deRosset 2024) and
  scripts/fidelity_dossier.py, which generates docs/fidelity-review-dossier.md from the
  registry and the theories. No entry, target, verdict, candidate listing or registry version
  changed.
- Checks: registry parses; the dossier regenerates identically (--check).
- Human review: pending (decisions F5-F27 in docs/fidelity-review.md section 10).
- Addendum (same day): the reviewer supplied Woods 2018 (published version); F15's source
  passages and issues and F27's item 4 were checked against it (text layer; pp. 641 and 644
  also on page images). The reviewer pointed to fn. 4 (p. 632), the thesis on p. 633 and
  Objection 3 (p. 643) for F27; these were verified and the modal contrast is recorded as an
  inference.
- Decisions applied (same day): the reviewer chose "F5 A, F9 B, F15 A, F22 B, F25 A, F26 B,
  F27 B". Recorded as decision D18, registry 0.9.12-draft: claims of F9, F22, F26 reworded,
  F15 limits quote Woods fn. 27, F27 readings and literature extended, three Woods quotes
  corrected, field `fidelity` on each candidate block (printed by scripts/summarize.py).
  No entry statement, target, theorem or verdict changed. Checks: registry parses;
  summarize.py, index.py and fidelity_dossier.py regenerated; check_no_sorry.

## 2026-12-05 - Routledge Handbook leads as proposals (registry 0.9.13-draft)

- Prompt (reviewer, in the project thread): the reviewer uploaded a text extraction of Raven
  (ed.) 2020, The Routledge Handbook of Metaphysical Grounding, and asked "anything of use
  here?"; after the triage he answered "yes" to turning two leads (Bolzano's ungrounded "there
  is something", reported by Roski; Fine's weak existential grounding as a way out of F27)
  into registry proposals on a branch.
- Model: to be filled in by the reviewer.
- Work: proposed entry EX.BOLZANO (not adopted, not enumerated); F27 ways out (4) and (5);
  F27 eighth literature pass; F26 literature note on Krämer's K_int; four bibliography
  entries; new theory isabelle/Handbook_Leads.thy (LB_EX_WEAK, LB_weak_way_out, LE_model).
  The handbook text is not committed.
- Checks: Isabelle2026 build of Ground_Map_Checks passes; check_no_sorry; registry parses;
  verify_models.py, summarize.py, index.py regenerated.
- Human review: pending.

## 2026-12-05 - Finding F27: antisymmetry restricted by Woods's vacuity (registry 0.9.14-draft)

- Tool: Claude Code (cloud session), thread "Assess the antisymmetry argument for Analysis".
  Model: to be filled in by the reviewer. Isabelle2026, session Ground_Map_Checks.
- Prompt (reviewer, 2026-12-05): "Yes, please check Judgment 2 in Isabelle. The first
  question is which restriction needs Cut. If antisymmetry applies only when both directions
  are non-vacuous, the vacuity of E∧q → E already exempts the circle. Cut matters for the
  stronger reading that exempts a circle only when both directions are vacuous. For that
  stronger reading, check whether Cut suffices to make the E → E∧q direction vacuous. Then
  look for a countermodel in which the remaining assumptions hold and that direction is
  non-vacuous." And: "Credit Woods's Objection 3 as a precedent for the two-member circle and
  its rule pattern. Keep the mixed modal status and collapse as the features for which no
  antecedent has yet been found."
- What the model did: read Woods 2018 in full from the published version in sources/; wrote
  isabelle/Vacuity_Antisymmetry.thy (Woods's vacuity read modally and by membership; the two
  restrictions ANTI_ONE and ANTI_BOTH, which are this project's constructions and not in
  Woods; theorems down_vac, down_pvac, up_vac_cut, up_pvac_cut; models LP with Cut and LQ
  without). Not asked for and added because the check turned it up: a second circle, between
  E ∧ q and E ∧ (E ∧ q), which the stronger restriction does not exempt (second_circle,
  both_identifies, both_psi_collapse, both_chain; models LR and LT). Extended F27 (proof,
  readings, consequence, literature - ninth pass) and the woods2018 bibliography entry.
- Readings chosen by the model, flagged in the F27 entry: substitution by membership instead
  of Woods's uniform substitution; his "for all" clause for partial ground; Cut as the
  single-premise transitivity of full ground; E true at every world.
- Checks: Isabelle2026 build of Ground_Map_Checks passes; check_no_sorry; registry parses;
  verify_models.py, summarize.py, index.py and fidelity_dossier.py regenerated.
- Not checked: the difference between membership and uniform substitution where E occurs
  inside q (stated as an inference); that down_pvac needs amalgamation (no countermodel).

## 2026-12-05 - Kment DOI and erratum (registry 0.9.15-draft)

- Prompt: the reviewer confirmed the Kment citation ("Russell-Myhill and grounding", Analysis
  82(1): 49-60, 2022, doi:10.1093/analys/anab028) and noted an erratum on section-number
  cross-references; the coordinator asked for the bibliography entry to match and to carry a
  note on the erratum.
- Model: to be filled in by the reviewer.
- Work: kment entry gets the DOI and an erratum field (Analysis 82(2): 298,
  doi:10.1093/analys/anab071, taken from the Princeton repository record through a web fetch,
  not from OUP). Checked that no registry reference to Kment uses a section number (only
  authors-file pp. 8, 9). Flagged, not resolved: the erratum record names the original as
  doi:10.1093/analys/anaa068; resolved later the same day: an error in OUP's erratum (that DOI is Hanna, "Why punitive intent matters").
- Checks: registry parses; summarize.py and index.py regenerated. No theory changed, so the
  Isabelle build was not rerun locally (CI runs it).
- Human review: pending.

## 2026-12-05 - Fritz 2021 and 2023 leads as proposals (registry 0.9.16-draft)

- Prompt: the reviewer uploaded Fritz, "Structure by Proxy" (accepted manuscript) and Fritz,
  "Operands and Instances" (RSL 2023) without text. After the triage
  (notes/fritz-2021-2023-triage.md in project files), he chose "All four" on the card "Turn
  the Fritz leads into registry proposals on a branch?".
- Model: to be filled in by the reviewer.
- Work: proposed entries ID.COMM, ID.ASSOC and ID.IDEM (not adopted, not enumerated); new
  theory isabelle/Fritz_Leads.thy (ID_AC_split, idem_grain, idem_grain_refutes,
  assoc_grain_refutes; after the reviewer's follow-up of 20:01Z, which gave a stronger
  associativity result with a two-step proof he had checked in Z3, the model certified it as
  assoc_idem_on_truths, assoc_grain_one_truth and idem_grain_one_truth, and
  assoc_grain_refutes now needs no truth premises); F27 way out (6), proxies (not encodable in v1); F27 ninth literature
  pass and existence-premise note; bibliography fritz2021proxy added, fritz2023 updated.
  Symbols lost in the manuscript's text extraction were checked on page images (ms pp. 11, 13).
- Checks: Isabelle2026 build of Ground_Map_Checks; check_no_sorry; registry parses;
  summarize.py and index.py regenerated.
- Human review: pending.

## 2026-12-05 - Finding F27: Woods's uniform substitution, decision D19, and Torza 2020 (registry 0.9.17-draft)

- Tool: Claude Code (cloud session). Model: to be filled in by the reviewer.
- Prompt (reviewer, 2026-12-05, on the two questions put to him with the check of 0.9.14):
  "Include the second circle as a short conditional result." "Keep the qualification 'with
  partial substantive irreflexivity' attached to 'only the weaker restriction survives.'"
  "Keep membership substitution for this paper and label its scope." "Also state explicitly
  that up_pvac_cut, the result for every total ground, assumes mINT." He gave a hand test
  for E embedded in q (q = □E → r, B = ¬r, two mutually accessible worlds) and noted that
  "Joint satisfiability of the full package under uniform substitution remains to be
  checked."
- What the model did: wrote isabelle/Vacuity_Uniform.thy - uniform substitution as a
  parameter of the lean signature, an agreement lemma with substitution by membership, the
  theorems that carry over (udown_vac, udown_pvac, uup_vac_cut, usecond_circle,
  uboth_identifies, uboth_psi_collapse), the reviewer's test as a theorem
  (embedded_defeats), and models LU (Cut) and LW (no Cut) for joint satisfiability. Recorded
  decision D19; restated the limits, the reading and way out (3) of F27; quoted the
  reviewer's proof of the second result beside the theorem names.
- Order of events, for the record: the model had recommended keeping substitution by
  membership, then, asked why, revised its recommendation to "check the uniform reading as
  well" and began the theory; the reviewer's decision to keep membership arrived while that
  work was under way. The theory adds a second definition and changes nothing in
  isabelle/Vacuity_Antisymmetry.thy.
- Checks: Isabelle2026 build of Ground_Map_Checks passes; check_no_sorry; registry parses;
  verify_models.py, summarize.py, index.py and fidelity_dossier.py regenerated.
- Also in this version, at the reviewer's request through the project chat (he supplied the
  article): Torza 2020, "Ground and modality", read in full and recorded as the eleventh (tenth until pull request 29 merged first)
  literature pass of F27. The whole text was read from a text extraction; page images were
  checked for the symbols on pp. 564-573 and 580-583; pp. 574-579 were read as text only.
  The modal classification of the cycle on p. 581 is the model's inference, not Torza's.
  The article is not open access and is not committed.
- Decision D20, same day. The model's first verdict on Torza was "not an antecedent; a
  near case for the mixed modal status". The reviewer, who had read the article in full
  himself, decided otherwise: p. 581 is an implicit antecedent, by reconstruction, of the
  mixed modal status, and F27's "no antecedent found" is narrowed to the direct two-rule
  derivation and the collapse under antisymmetry; he supplied the reconstruction and the
  replacement wording. The model compared his three lines with the page (they agree),
  machine-checked the reconstruction (isabelle/F27_Reconstructions.thy, Part 4:
  torza_lines, torza_mixed, torza_anti_necessitation, MT_certificate, MT_torza_instance,
  torza_lines_need_trans), recorded D20 and replaced the wording. Four readings of the
  model's own are recorded beside the reviewer's wording, flagged as its own (D20, choices).
  The rules behind two of Torza's lines are not stated by him; the check names the rules
  it assumes.
- Merge: pull request 29 merged first, so main (0.9.16-draft) was merged into this branch
  and the Torza pass renumbered from tenth to eleventh.
- Not checked: occurrences that are only embedded (Woods p. 640 counts them); simultaneous
  substitution (Woods fn. 29); whether up_pvac_cut has a general analogue on the uniform
  reading (it holds in LU for q without E inside); the models are of the lean signature.

## 2026-12-05 - Vogt's Conjunction Elimination, Correia and Skiles, precedent search (registry 0.9.18-draft)

- Prompt (reviewer, in the project thread): a precedent search of all uploaded anthologies
  and monographs for F27 ("do that for all the anthologies and monographs uploaded"; "read
  the finds that matter"), then: "Vogt's Conjunction Elimination belongs in the registry as a
  proposed principle. I'd narrow the F27 note to say that it blocks the singleton full-ground
  derivation of the reverse direction"; "Promote Correia and Skiles 2019 from 'lesser hit' to
  registry lead"; add Shumener 2017 as the closest mixed-modal precedent, with the modal
  reconstruction marked as ours.
- Model: Claude Opus 5.5 (claude-opus-5-5), Claude Code.
- Work: proposed entry CONJ.ELIM (not adopted, not enumerated); new theory
  isabelle/Conj_Elim.thy (vogt_step, vogt_F27_singleton, kramer_first, ns_refuted,
  ns_refuted_contingent, cut_refutes, trans_refutes; lean model LV); F27 proof, consequence
  and literature extended; bibliography vogt2026, correiaskiles2019, shumener2017. The book
  extractions and the search notes are not committed (copyright).
- Not asked for and added because the check turned it up: CONJ.ELIM adds a refutation of
  F27's package only where the existential rule spares the instance E and neither Cut nor
  transitivity of partial ground is present (kramer_first, cut_refutes, trans_refutes, LV).
- Readings chosen by the model, flagged in the entry: the singleton form of the rule as
  Vogt states it; L_EX_NS (singleton existential rule for instances other than E) is a
  construction of this project. Correia and Skiles's clause (ii) applied to E ∧ q by hand,
  not in Isabelle, and recorded as a lead, not an entry.
- Checks: Isabelle2026 build of Ground_Map_Checks passes; check_no_sorry; registry parses;
  verify_models.py, summarize.py, index.py and fidelity_dossier.py regenerated.
- Not checked: Shumener's published text (the draft on her website was read); page numbers
  of Correia and Skiles (section numbers used).
- Human review: pending.
- 2026-12-06 addendum: main (PR #31, D19, D20) merged into the branch. The precedent-search
  pass is numbered TWELFTH, and its verdict sentence is restated so that it does not
  contradict D20 (torza2020 p. 581 is the implicit antecedent of the mixed modal status).
  Shumener 2017 is recorded beside Torza, not as the closest precedent.

## 2026-12-06 - Decision D21: Shumener 2017 as an earlier conditional implicit antecedent (registry 0.9.19-draft)

- Prompt (reviewer, in the project thread): "Yes. Shumener (2017) qualifies under D20 as an
  earlier, conditional implicit antecedent of F27's mixed-modal circle." With the modal
  qualification ("that existence condition is our premise") and the attribution to French
  and Krause (2006) via Hawley (2009) p. 109 (published fn. 21).
- Model: Claude Opus 5.5 (claude-opus-5-5), Claude Code.
- Work: decision D21; F27 literature twelfth pass item (a) restated; shumener2017
  bibliography entry. No theory changed. Version and decision numbers agreed with the
  thread handling the reviewer's points 1 and 2 (it takes 0.9.20-draft and D22).
- Checks: the two grounding directions and the French and Krause quotation (draft fn. 20,
  via Hawley 2009 p. 109) compared with the author's draft; the published locators (sect.
  3.1.2, pp. 4-5, fn. 21) are the reviewer's and were not checked here. Registry parses;
  summarize.py, index.py, fidelity_dossier.py regenerated.
- Human review: decision by the reviewer; wording of D21 pending his check.

## 2026-12-06 - Finding F27: the reviewer's answers on the Torza readings, decision D22 (registry 0.9.20-draft)

- Model: to be filled in by the reviewer.
- Trigger: the reviewer answered two of the four readings the model had recorded beside
  his wording under D20, accepting both and correcting one.
- What the model did: recorded decision D22 with his words; restated the readings in F27
  (literature, eleventh pass); added the corollary torza_contingent_refutes_anti
  (isabelle/F27_Reconstructions.thy, Part 4), his "equivalently" form of the antisymmetry
  step.
- Error of the model's, corrected by the reviewer: the model had written in the assessment
  that F27's pair "conflicts with nothing but antisymmetry". The package with the
  unrestricted existential rule gives E ≺ E (E is a true instance of itself), so it is
  inconsistent with unrestricted irreflexivity. This was already machine-checked
  (kramer_first, isabelle/Conj_Elim.thy; the first step of Krämer's puzzle) and already
  noted in the header of isabelle/Antisymmetry_Collapse.thy; the model's sentence
  ignored it.
- Added by the model, not yet seen by the reviewer: the statement of what still separates
  the two cases (a rule sparing only the self-instance keeps F27's pair with irreflexivity
  where partial ground is not transitive: LV_model, trans_refutes). No new theorem.
- Checks: Isabelle2026 build of Ground_Map_Checks; check_no_sorry; registry parses;
  generated docs regenerated.
- Human review: pending.

## 2026-12-09 - Finding F27: the author's answers on the reconstruction of Torza 2020 p. 581, decision D23 (registry 0.9.21-draft)

- Model: to be filled in by the reviewer.
- Trigger: the reviewer asked the model (2026-12-06) to draft an email to Alessandro Torza
  setting out how p. 581 changed the record and checking the reconstruction; the model
  drafted it and rewrote it once at his request; the reviewer sent it from his own account.
  The author replied on 2026-12-07. The reviewer then chose, of three options the model put
  to him, to record the answers as personal communication in paraphrase.
- What the model did: read the reply in the reviewer's mailbox; recorded decision D23;
  restated readings (i) and (ii) in F27 (literature, eleventh pass) as accepted; marked the
  rules behind the second and third lines as confirmed by the author (registry and the
  header text of Part 4 of isabelle/F27_Reconstructions.thy); noted the communication in
  the bibliography. No theorem, definition or proof changed. No words of the
  correspondence are quoted.
- Error of the model's: the email as sent said, in its second question, that the author
  endorses none of the three displayed claims. Only the first line depends on the rule he
  rejects. The model did not catch this before the email was sent and reported it to
  the reviewer after the reply. The author's answer is recorded as acceptance of the label only.
- Limits stated in the record: the answers cover the rules, the label and the existence
  premise, not the return arrow, the modal evaluation or the antisymmetry consequence; the
  author was not separately asked whether his answers may be cited.
- Checks: Isabelle2026 build of Ground_Map_Checks; check_no_sorry; registry parses;
  generated docs regenerated.
- Human review: pending.

## 2026-12-16 - Finding F27: candidate summary brought up to date (registry 0.9.22-draft)

- Model: to be filled in by the reviewer.
- Trigger: the reviewer asked what remains to be done on the candidate results. Answering,
  the model found that F27's candidate summary, printed in docs/results.md section 7, was
  out of date with the finding (it said seven passes and omitted D21 and D23).
- What the model did: rewrote that one summary field from the finding's own literature
  record; regenerated the docs. No decision, entry, verdict or theory file changed.
- Checks: registry parses; generated docs regenerated; the Isabelle build runs in CI (no
  theory file changed).
- Human review: pending.

## 2026-12-19 - Finding F27: decision D24, four leans accepted (registry 0.9.23-draft)

- Model: to be filled in by the reviewer.
- Trigger: the reviewer handed over the open F27 choices. The model listed four (the
  separation of F27 from Torza's reconstruction recorded under D22, and judgments 1, 4 and
  5 of the assessment), each with options, evidence and a lean. The reviewer replied
  "Accept all four leans".
- What the model did: recorded decision D24; read jones2026 in full, as the accepted lean
  on reading "identity" required, and recorded what it does and does not say; added
  jones2026 to the bibliography; regenerated the docs. No entry, verdict or theory file
  changed. After the model reported that reading, the reviewer accepted reading
  "identity" ("Accept and update"), recorded in the same decision.
- Checks: registry parses; check_no_sorry; generated docs regenerated; models re-verified
  unchanged; the Isabelle build runs in CI (no theory file changed).
- Human review: pending.

## 2026-12-21 - Finding F28: ramified block of Fritz's predicative argument (registry 0.9.24-draft)

- Model: to be filled in by the reviewer.
- Trigger: the weekly literature scan set up 2026-12-16 listed Berneri 2026 (Theoria) as a
  candidate; the reviewer supplied the PDFs of Berneri 2026 and Ditter 2026 and asked to
  "process and machine check", then asked whether to merge.
- What the model did: read both papers in full and Fritz 2022 p. 315 from the page image;
  wrote isabelle/Berneri_Ramified.thy (a minimal form of Fritz's p. 315 argument and a
  ramified model in which it yields an order fact instead of a contradiction); recorded
  finding F28 with its readings and limits; added berneri2026 and ditter2026 to the
  bibliography; regenerated the docs. No adopted entry, target or verdict changed.
- Checks: theory builds in Isabelle2026 (standalone session, about 7 s); check_no_sorry;
  registry parses; generated docs regenerated; full build runs in CI.
- Human review: pending.

## 2026-12-22 - Decision D25: how EMPTY.SOME encodes zero-ground (registry 0.9.25-draft)

- Model: to be filled in by the reviewer.
- Trigger: after the weekly literature scan of 2026-12-21 the reviewer supplied Lo,
  Rodriguez-Pereyra and Skiles, "Against zero-grounding", and Elgin, "The Grounds of
  Nonground"; the model read both in full and recommended recording the registry's encoding
  of zero-ground as a flagged reading. The reviewer replied "yes, add it".
- What the model did: recorded decision D25; added the reading "how zero-ground is encoded"
  to EMPTY.SOME and lo_rp_skiles2025 as a source for EMPTY.NONE; added lo_rp_skiles2025 and
  elgin_nonground to the bibliography; regenerated the docs. No statement, theorem, target or
  verdict changed.
- Checks: registry parses; check_no_sorry; models re-verified unchanged; generated docs and
  TPTP problems regenerated; the Isabelle build runs in CI (no theory file changed).
- Human review: pending.

## 2026-12-27 - Decision D26: proposed family ITER, propositions about ground (registry 0.10.0-draft)

- Model: to be filled in by the reviewer.
- Trigger: after the weekly scan's follow-up of 2026-12-21 (Elgin, "The Grounds of Nonground")
  the model put to the reviewer whether to start a family for propositions about ground,
  recommending to wait; the reviewer replied "Yes. Let's start it".
- What the model did: designed the family (constants grd and pgd over propositional
  functions, plural partial ground as in Litland 2018, factive truth clauses, no formula
  constructor yet) and flagged the design choices; wrote isabelle/Iterated_Ground.thy with five
  entries and six checked targets (Litland 2018 Props. 2.1-2.3 and the SQ case; the SQ case
  with GG+, the model's own derivation; Elgin's Cantor argument against structural
  individuation); added the family to the registry's proposed section with decision D26;
  marked the candidate P.LITLAND.GROUNDING.GROUND as encoded; regenerated the docs. No adopted
  entry, target or verdict changed; the family is not in the search.
- Checks: full Ground_Map_Checks build in Isabelle2026 (3 min 22 s); check_no_sorry; registry
  parses; models re-verified unchanged; generated docs and TPTP problems regenerated.
- Human review: pending.

## 2026-12-29 - Decision D27: design of the proposed family ITER (registry 0.10.1-draft)

- Model: to be filled in by the reviewer.
- Trigger: the reviewer answered the three design readings flagged in D26 - "Confirm 1 for
  now. 2 for later. Not sure what to do about 3".
- What the model did: recorded D27 (pluralities through propositional functions confirmed for
  now; formula constructor deferred; truth clauses open). After the project coordinator
  proposed satisfiers (sat f) in place of instances, the model checked the variant in a scratch
  Isabelle session, put the choice to the reviewer, who chose "Switch to satisfiers in PR #41",
  and restated the family and its targets with sat f (Props. 2.1-2.3 gain CL.PROP); split ITER.T into ITER.T.IN and
  ITER.T.OUT in isabelle/Iterated_Ground.thy and the registry (lemmas ITER_T_split,
  ITER_T_OUT_factive) and restated four targets with the half each uses; put the options for
  the truth clauses to the reviewer with source passages (Litland 2018 p. 2; Elgin pp. 11-12, 22).
  The split was the model's recommendation; the reviewer chose it on the decision card
  ("Keep the split, decide later").
- Checks: Iterated_Ground built in Isabelle2026; check_no_sorry; registry parses; generated docs
  and TPTP problems regenerated.
- Human review: pending.

## 2026-12-29 - Decision D28: optional entry ITER.EXT (registry 0.10.2-draft)

- Model: to be filled in by the reviewer.
- Trigger: the project coordinator session relayed the reviewer's choice to record
  extensionality for ground propositions as an optional proposed entry, and two corrections he
  agreed to in the ITER plurality reading.
- What the model did: added ITER.EXT (sat f = sat g gives the same grd and pgd propositions)
  and the lemma ITER_EXT_STRUCT to isabelle/Iterated_Ground.thy; recorded the entry, D28 and
  the changelog; corrected the two errors in the reading, which the model had introduced in
  0.10.1-draft by replacing inst with sat throughout. No target assumes ITER.EXT.
- Checks: Iterated_Ground built in Isabelle2026; check_no_sorry; registry parses; generated docs
  and TPTP problems regenerated.
- Human review: pending.

## 2026-12-29 - Decision D29: proposed family TF, truth-functional grounding with a complement (registry 0.11.0-draft)

- Model: to be filled in by the reviewer.
- Trigger: the weekly scan of 2026-12-28 listed Bevan, "Logical Grounds Reconsidered" (Ratio
  2025); the reviewer supplied the author's draft; the model read it in full, checked it in
  Isabelle outside the repository, and put to the reviewer whether to enter the paper's
  principle (15) as a proposed entry or to record the paper in the bibliography only. He chose
  the entry ("new primitive").
- What the model did: designed the family (one constant, cmp; entries CMP.T, CMP.INV, TF.GRD)
  and flagged the design choices; wrote isabelle/Bevan_Complement.thy (what TF.GRD implies and
  excludes; Fine's disjunction-based puzzles with TF.GRD in place of DISJ.PART) and moved the
  standalone check of the puzzle and the model to isabelle/Bevan_Logical_Grounds.thy; recorded
  D29, the candidate P.BEVAN.2025 and the bibliography entry; regenerated the docs. The three
  puzzle derivations, the operator-collapse in Bevan's model, its repair by labels and the
  "repair_debt" theorem are the model's own, not Bevan's. No adopted entry, target or verdict
  changed; the family is not in the search.
- Checks: full Ground_Map_Checks build in Isabelle2026; check_no_sorry; registry parses; models
  re-verified; generated docs and TPTP problems regenerated.
- Human review: pending.

## 2026-12-30 - Two ITER targets corrected; first models with ITER entries (registry 0.11.1-draft)

- Model: to be filled in by the reviewer.
- Trigger: the project coordinator session relayed two requests, with the mathematics done by
  hand and marked as unchecked: correct P.LITLAND.2018.SQ.GGP, whose package Krämer's puzzle
  already refutes, and build an infinite model of the family with the SQ case. The candidate
  model (truth value with a rank) and the repair came with the request. The reviewer's own words
  were not attached to the relay, so no decision is recorded.
- What the model did: checked each hand step in Isabelle, and found no error in them
  (EX_FULL_C3s_refuted, SQ_GGP_refuted, iter_chain, MLI_package, MLP_package, MLP_not_EX);
  replaced EX.FULL by the new proposed entry ITER.EX in the two SQ targets; wrote
  isabelle/Iterated_Ground_Model.thy. Changed one thing in the candidate: as described, it makes
  every truth zero-grounded, so the certified version requires non-empty grounds (EMPTY.NONE);
  the results are proved for both versions. Added beyond the request: SQ_partial_AMALG_refuted
  and the observation that Amalgamation does not refute SQ as Litland writes it. No adopted
  entry, target or verdict changed; the family is not in the search.
- Checks: full Ground_Map_Checks build in Isabelle2026; check_no_sorry; registry parses; models
  re-verified; generated docs and TPTP problems regenerated.
- Human review: pending.

## 2026-12-30 - Decision D30: scope of ITER.EX (registry 0.11.2-draft)

- Model: to be filled in by the reviewer.
- Trigger: the model had asked the reviewer whether ITER.EX should cover every plurality (its
  recommendation) or only single grounds; he chose "for every plurality".
- What the model did: recorded D30. The entry was already stated in the general form, so no
  statement, theorem or verdict changed.
- Checks: registry parses; generated docs regenerated; no theory file touched.
- Human review: pending.

## 2026-12-30 - Finding F29: a cycle from existential grounding for p ↦ (a ≺ p) (registry 0.11.3-draft)

- Model: to be filled in by the reviewer.
- Trigger: the project coordinator session relayed a request to check a new argument, found by
  hand and marked as checked only at the instance level with Z3: prove or refute it, show that
  each premise is needed, check a reading of Litland 2018 and search for earlier versions. After
  the report the reviewer chose on a decision card to record it as a finding in a separate PR.
- What the model did: proved the argument as submitted, with no repair (cycle_as_submitted);
  isolated its core and found the variants and the shorter cycles (no_joint_ground,
  every_truth_absorbed, cycle_disj_both, cycle_truth_clauses, something_is_grounded_empty,
  something_is_grounded); built or reused one model per premise (Iterated_Cycle_Models.thy);
  compared the result with F27; searched the literature. The symbols < and ≺ were lost in the
  relay and were restored from the definitions. Recorded F29, D31 and the bibliography entries.
- Limits: the literature check is incomplete (F29 lists what was not read), so F29 is not listed
  as a candidate new result. Two sources were read only through a page-reading tool.
- Checks: full Ground_Map_Checks build in Isabelle2026; check_no_sorry; registry parses; models
  re-verified; generated docs and TPTP problems regenerated. An oracle check of the main theorems,
  run outside the repository, found none.
- Human review: pending.

## 2026-12-30 - Decision D32: ITER adopted into the search (registry 0.12.0-draft)

- Model: claude-opus-5-6 (configured id; serving model not independently confirmed).
- Prompt: the project's coordinator session (another Claude session) asked for the adoption in a
  pull request for the reviewer's review, with four suggestions to check: only proved
  implications in the driver, an extended model checker, a mark for models in which no ground
  proposition is true, and pointers to MLI and MLP. The reviewer's own words were not attached.
- What the model did: moved the ITER definitions to Principles.thy and the implications to
  Order.thy; added the entries, the witness conditions N_ITER and N_ITER_EX and the class
  iter-vacuous to scripts/driver.py; implemented the entries in scripts/verify_models.py; wrote
  scripts/iter_targets.py and ran its search set in the cloud session (Sledgehammer 20 s,
  Nitpick 15 s per query); added section 10 to docs/results.md.
- Added on the way: EX_PART_C3s_refuted (Krämer's puzzle at C3s), which the search missed; records of
  MLI and MLP with EMPTY.SOME; the checker now tries every value the printed model leaves open.
- Checks: full Isabelle build passed, no sorry; all 1380 earlier search records and 498 earlier
  model checks unchanged; the Python evaluator agreed with Nitpick on 22 models, one where each
  ITER entry or witness condition holds and one where it fails.
- Human review: pending. FLAGGED for the reviewer: the witness conditions (registry,
  nontriviality.readings).

## 2026-12-30 - Findings F30 and F31, after Bevan 2022 and Berker 2018 (registry 0.12.1-draft)

- Model: claude-opus-5-6 (configured id; serving model not independently confirmed).
- Trigger: the reviewer uploaded the two papers without comment; the project's coordinator session
  asked for a triage against F29 and the family ITER. After the report the reviewer chose on a
  decision card to record the results.
- What the model did: read both papers in full; found Generativity missing from the registry;
  derived and proved its conflict with unrestricted Amalgamation, built the model MGR for finite
  Amalgamation, and found that one direction of Bevan's Proposition 4.7(iv) fails for S = G;
  derived and proved the cycle from Berker's example and GG. Recorded F30, F31, D33 and the proposed
  entries; corrected F29's literature note and the bibliography.
- Limits: the literature check is narrow, and three sources were read only through a page-reading
  tool; neither finding is listed as a candidate new result.
- Checks: full Ground_Map_Checks build in Isabelle2026; check_no_sorry; registry parses; models
  re-verified; generated docs regenerated.
- Human review: pending. FLAGGED for the reviewer: the readings of Bevan's Definition 2.1 and
  grammar (F30), and the reading of Berker's example as existential grounding (F31).

## 2026-12-31 - F30 and F31 corrected and accepted (registry 0.12.2-draft)

- Model: claude-opus-5-6 (configured id; serving model not independently confirmed).
- Prompt: the project's coordinator session (another Claude session) relayed the reviewer's
  acceptance of F30 and F31 with three corrections, and asked for them in one pull request. The
  reviewer's own words were not attached.
- What the model did: proved in Isabelle that ITER.GG and FACT make ITER.T.IN redundant in F31 (b)
  and (c) (first checked by hand and in Z3 on instances, as reported in the relay), and that FACT
  can replace it in (a); restated the premise about "something grounds something" as a
  generalization of Berker's three facts, against p. 11; restated F30 on Bevan's Proposition
  4.7(iv) as conditional on Proposition 4.5(iv), against pp. 633-634. Recorded D34.
- Checks: full Ground_Map_Checks build in Isabelle2026; check_no_sorry; registry parses; models
  re-verified; generated docs regenerated.
- Human review: F30 and F31 accepted, as relayed; the reviewer's merge confirms it.

## 2027-01-01 - "Something grounds something" with antisymmetry (F32, registry 0.12.3-draft)

- Model: claude-opus-5-6 (configured id; serving model not independently confirmed).
- Prompt: the project's coordinator session (another Claude session) asked for an Isabelle check of
  a consequence stated in a draft paper by the reviewer, already checked by hand and with Z3 on
  instances according to the relay, and for one pull request. The reviewer's own words were not
  attached.
- What the model did: proved the four steps (isabelle/Something_Collapse.thy); added the variant
  without transitivity, the version that derives the presentation of the plurality and the truth of
  S, and the model ME, which shows that the hypotheses are consistent and that antisymmetry is
  needed; recorded F32.
- Checks: full Ground_Map_Checks build in Isabelle2026; check_no_sorry; registry parses; models
  re-verified; generated docs regenerated.
- Human review: pending. FLAGGED for the reviewer: the inner quantifier of S ranges over pluralities.

## 2027-01-01 - TPTP mirror: crashed provers are restarted (no registry change)

- Model: claude-opus-5-6 (configured id; serving model not independently confirmed).
- Prompt: none from the reviewer; the model followed up two failures of the tptp-mirror check on
  pull request 51.
- What the model did: found that Vampire 4.8 sometimes dies with a segmentation fault under load;
  made scripts/tptp_mirror.py start it again, and print prover statuses when the check fails. That
  this caused the failures on GitHub is an inference, since those logs do not show the status.
- Checks: stress test of one problem (51 crashes in 864 runs without restarts, none left in 1056
  with them); Fritz's main result step by step rerun, 15 of 15.
- Human review: pending.
