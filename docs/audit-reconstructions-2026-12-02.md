# Audit of the argument reconstructions, 2026-12-02

An audit of every place where the repository turns a published argument into premise–conclusion form and then into Isabelle, made against main at `794241c` (registry 0.9.6-draft). Main has since moved to registry 0.9.7-draft (pull request 19, decision D12, the TPTP mirror). That change touches no Isabelle theory and none of the entries audited here. It is a recommendation to the reviewer. No registry entry, target, status or result was changed. Section 4 lists the fixes I propose. The new checks are in `isabelle/Audit_Reconstructions.thy`, which defines two principles printed in sources (Fine's (*) and Korbmacher's G3 read with his truth predicate) and one variant reading of an axiom (EX_PART_A). None of the three is a registry entry. The file contains no `sorry`, `oops` or axioms.

## 1. Scope, method and evidence labels

**Reading of the request.** I read "all the reconstructions" as every place where the repository states a published argument or principle in formal form. That covers:

- the eleven puzzle targets with a source (`puzzles.targets`);
- the checked source packages under `puzzles.irr_w_tests.packages` (Korbmacher 2015/2018b Theorem 3, Fritz 2020, Wilhelm 2021, Poggiolesi 2022);
- the Isabelle proofs that carry them;
- the findings that interpret a source (F9, F10, F13, F18–F27).

**Excluded.** I did not re-audit the registry's principle entries one by one. The audit of 2026-11-27 (`docs/audit-2026-11-27.md`) did that, and I relied on its verdicts except where a reconstruction depends on an entry's reading. Findings F1–F8, F11, F12 and F14–F17 are results about registry packages, not reconstructions of a source. For those I checked only that every theorem they cite exists and that the session builds. Woods 2018 is not in the project files, so the Woods reconstructions (IRR.W, vacW, Objections 3 and 5, F14–F19) are audited only internally, as statements against the registry's own paraphrase. The candidate targets that are not encoded (Litland, Correia 2026, Melamedoff, Elgin) are out of scope.

**Method.** For each reconstruction I did the following:

- located the source's conclusion and premises, and quoted them with page numbers;
- wrote out the premise–conclusion form that the registry and the Isabelle proof use, marking each premise as stated in the source or supplied by the registry;
- checked the Isabelle statement against the prose claim, looking for missing hypotheses, extra hypotheses, vacuity and overstatement;
- graded each attribution as textual report, interpretation or reconstruction.

Every argument here is deductive. The operative logic is classical higher-order logic (Isabelle/HOL) over the signature in `Signature.thy`, so validity is relative to that formalisation. Its choices are listed once in section 3.0 and not repeated for each entry.

**Evidence labels.**

- **PAGE**: read from a page image of a PDF in the project files (Fritz 2022 pp. 304–310).
- **TEXT**: read from the text layer of a PDF in the project files (pdftotext), with the page taken from the printed page header. Krämer 2013 is the accepted manuscript and has no journal pagination, so it is cited by display number. Donaldson is cited by the draft's pagination.
- **ISABELLE-NEW**: proved in `isabelle/Audit_Reconstructions.thy`, in this pull request. The full session builds with Isabelle2026, and `scripts/check_no_sorry.sh` passes.
- **ISABELLE**: proved in an existing theory. I read the statement.
- **INFERENCE**: my reasoning. It is not machine-checked and no source states it.
- **JUDGMENT**: a philosophical judgment, which is for the reviewer.

## 2. Findings, most serious first

Identifiers R1–R11 avoid a collision with the A-numbers of the 2026-11-27 audit and with the registry's F-numbers.

**R1. Korbmacher's one truth predicate is translated two ways in one argument. Under either uniform translation, his Lemma 1 needs no truth introduction.** Severity: high. It affects the F20 caveat, F24(b), D11's rationale and the korbmacher2018b source of TR.PART.A.

*Decided 2026-12-03 (D13, registry 0.9.8-draft).* The reviewer chose translation A: every asserted Tr(x) is T (tr x). The registry records FACT_TR and EX_PART_A as readings of G3 and U6 (not entries), and qualifies the F20 caveat, F24(b), and the notes of TR.PART.A, P.FINE.PARTICULAR and P.KORBMACHER.APF. The registry-level theorem is `korbmacher_lemma1_uniformA_registry`. The text below is left as written.

*Source (TEXT).* Korbmacher 2018b, axioms of PG:

- p. 196: "G3 ∀x∀y(x ◁ y → Tr(x) ∧ Tr(y))", and the upward axioms U1–U5, each with an antecedent Tr.
- p. 197: "U6 ∀x∀t∀v(Tr(x(t/v)) → x(t/v) ◁ ∃.vx)".

P. 198:

- "(APT) ∀x(Tr(x) → x ◁ Tr.(ẋ))"
- Lemma 1, with the proof's steps 3–9 (pp. 198–199): "3. 0 = 0 ◁ Tr(0 = 0) (2., APT) / 4. Tr(Tr(0 = 0)) (3., G3) / 5. Tr(0 = 0) ◁ ∃xTr(x) (4., U6) / 6. Tr(∃xTr(x)) (5., G3) / 7. ∃xTr(x) ◁ Tr(∃xTr(x)) (6., APT) …".

The same predicate Tr occurs in G3, in U6's antecedent and in APT's antecedent. PG_T has a T-scheme only over L (T1, T2, p. 196) and none for sentences containing Tr (p. 198).

*What the registry does (TEXT, registry).*

- G3 is read as FACT. F20 says Lemma 1 "gets Tr(Tr(0=0)) from 0=0 ◁ Tr(0=0) by factivity (G3), not by a T-scheme".
- U6 has no explicit translation in the registry. The packages through which the registry reads Lemma 1 (P.FINE.PARTICULAR and its source-form variant) use EX.PART, whose antecedent is T of the instance.
- APT is read as TR.PART.A, whose antecedent is T (tr x). D11, the TR.PART.A sources, and the F20 caveat all cite "Korbmacher's APT (korbmacher2018b p. 198)" for "the truth of the truth ascription as antecedent".

So the asserted Tr(x) is in effect translated as T x in G3 and U6, and as T (tr x) in APT's antecedent. This is a translation choice between readings, made without a flag and applied to one predicate in one derivation.

*Consequence.* The registry's mixed form [W.TR, BETA.ID, EX.PART, TR.PART.A, FACT, TRANS.P, IRR.F] has a model without TS.FULL (model MK; ISABELLE: `MK_truth_targets_source_form`). The F20 caveat concludes that "with the sources' antecedent the three arguments need truth introduction and are blocked without it", and it lists Korbmacher among those sources. Neither uniform translation supports that conclusion.

- Uniform translation B: an asserted Tr(x) becomes T x, and the code Tr.(ẋ) becomes tr x. Then G3 is FACT, U6 is EX.PART and APT is TR.PART. Lemma 1 is then exactly the package of P.FINE.PARTICULAR, refuted without TS.FULL (ISABELLE: `something_true_trans_noTS`). On this reading Korbmacher's APT supports the registry's TR.PART, not TR.PART.A.
- Uniform translation A: every asserted Tr(x) becomes T (tr x). This is how the registry already reads Fine's and Krämer's operator languages, where an asserted sentence S becomes T of the proposition S expresses. Then:
  - G3 is FACT_TR: G Γ p ⟶ T (tr p) ∧ ∀q∈Γ. T (tr q).
  - U6 is EX_PART_A: T (tr (app f p)) ⟶ PG (app f p) (exq f).
  - APT is TR.PART.A.
  - Step 2 is one true truth ascription, T (tr a).

  Lemma 1's derivation then goes through step by step with no truth schema at all (ISABELLE-NEW: `korbmacher_lemma1_uniformA`). It also goes through with EX.PART in place of EX_PART_A (ISABELLE-NEW: `korbmacher_lemma1_uniform`). So reading G3 with Korbmacher's predicate is enough on its own, whichever way U6 is read.
- MK fails FACT_TR (ISABELLE-NEW: `MK_not_FACT_TR`, from `korbmacher_lemma1_uniform`, MK's package and MK's true ascription `trK (True, (0, 0))`). So MK does not model Lemma 1's premises under translation A either.

*What survives.* F22 and P.KORBMACHER.2018B.TYPED are not affected. In the typed transcription, TS.TYPED (Korbmacher's Lemma 3 at level 1, p. 210) makes T (tr x) and T x agree on truth-free x, so the two readings of Tr_1 coincide on L_0. The equivocation concerns the untyped Lemma 1 only.

*Judgment for the reviewer (JUDGMENT).* Which uniform translation is right is a question about transcribing a predicational theory into an operator signature. B treats Tr as the model's truth. A treats it like the registry's object-level tr, which the registry does for Fine and Krämer. I recommend A for consistency with the other sources, but either choice removes the equivocation.

**R2. Fine's own text closes the universal argument without Truth Introduction. Every model that escapes the source form of P.FINE.UNIVERSAL or P.FINE.PARTICULAR.PROPS without TS.FULL violates Fine's (*).** Severity: medium-high. It affects F20's "need truth introduction" and F24(b).

*Decided 2026-12-03 (D15, registry 0.9.8-draft).* The reviewer chose to add (*) as the entry TR.STAR. The two targets' source-form variants now read "refuted with TS.FULL or with TR.STAR" (`fine_universal_TR_STAR`, `fine_particular_props_TR_STAR`), and F20, F22 and F24(b) are restated. The text below is left as written.

*Source (TEXT).* Fine 2010, p. 104: "The rules of Truth Introduction have been challenged under certain approaches to the semantic paradoxes. But it is worth noting that if we are prepared to accept Factivity for ground and the rule of Disjunctive Elimination, then it is possible to get by with the weaker assumption that a statement A cannot be grounded by the non-truth of the proposition that A or, more formally, p = |A|, ¬T(p) ≺ A/⊥. (*)". The proof follows: from (4), "T(p0) ∨ ¬T(p0) ≺ P0", the case ¬T(p0) gives "¬T(p0) ≺ T(p0) ∨ ¬T(p0) by Disjunctive Ground and so, by Transitivity, we get ¬T(p0) ≺ P0 … from which a contradiction follows by (*)".

*Check.* FINE_STAR is ∀p. ¬ PG (neg (tr p)) p.

- ISABELLE-NEW `fine_universal_star` and `fine_universal_star_registry`: W.TEM, BETA.ID, CL.PROP, CL.QUANT, ALL.PART, DISJ.PART, TR.PART.A, FINE_STAR, TRANS.P and IRR.F are jointly inconsistent. This is P.FINE.UNIVERSAL's source-form variant with (*) in place of TS.FULL. The case split on T (tr s) is classical in the metalogic and stands in for Fine's Disjunctive Elimination. CL.PROP stands in for his Factivity at step (4), which the registry's core FACT would also give.
- ISABELLE-NEW `fine_particular_star` and `fine_particular_star_registry`: the same holds with EX.PART in place of ALL.PART and without CL.QUANT. That is the source form of P.FINE.PARTICULAR.PROPS. Fine applies (*) only to the universal argument, so this extension is a reconstruction.
- ISABELLE-NEW `MK_not_FINE_STAR`: so MK fails (*).

F22 already records MK's violation of (*) at one instance as a "COST" of MK (MK_neg_tr_grounds). The new theorem upgrades that observation: the violation is forced in every model of those packages without TS.FULL, not only in MK.

*Consequence.* For these two targets, "the sources' form needs truth introduction" is true only of packages that leave out a principle Fine himself offers as weaker. The accurate statement is that the source form needs truth introduction or (*). P.FINE.PARTICULAR ("something is true", f_tr) has no disjunction step, so (*) gives no route there, and F24(b) stands for it, subject to R1.

**R3. F27's modal premises are satisfiable together with its one-world package. The certificate also shows how weak those premises are.** Severity: medium. It concerns the scope of the claim, not its truth.

ISABELLE-NEW `MV_F27_premises`: model MV, with a two-world valuation VV, satisfies:

- W.ID, BETA.ID, FACT, CONJ.BIN and EX.PART;
- M_EX, M_SOME, M_CONJ and M_NEG;
- ACT at the actual world;
- a contingent truth.

These are exactly the hypotheses of `mutual_ground_exists` and `not_antisymmetric`, restated for MV's types as in every gsig certificate. Neither theorem is vacuous. Together with the existing MY certificate for `anti_necessitation`, the hypotheses of the structural and corollary forms are now all certified.

The second world makes exactly one proposition true, MV's quantified truth (True, Top 0), which is E. At that world neither p nor neg p is true for any other p. So the modal clauses do not require worlds to be classical, and the "modal difference" in F27's statement ("E is true at every world, so when q is contingent the two propositions differ in modal status") can be witnessed by a degenerate world (INFERENCE from the certificate).

Whether F27 keeps its intended force when worlds must be classical (exactly one of p and neg p true at each world) is not checked. The registry's corollary text already adds "with CL.PROP and consistency of truth at each world" for the collapse direction, so the gap concerns the non-antisymmetry direction only. JUDGMENT: for a paper titled "Grounding Cycles and Contingency", I would certify a classical-world version before relying on the modal reading.

*Update, same day, after the reviewer asked about this point.* A classical-world version is now certified (ISABELLE-NEW `MI_F27_premises_classical`). In model MI a proposition is a set of two worlds. Negation, conjunction, disjunction and both quantifiers are computed world by world, so every world is classical. Ground is total on truths. MI satisfies W.ID, BETA.ID, FACT, CONJ.BIN and EX.PART, the five modal clauses, and the classical clauses at every world, and it has a contingent truth. `MI_conclusion` computes the theorem's conclusion in MI: E is the necessary proposition, E ∧ q is q itself (propositions are intensions), and the two help ground each other. MV cannot be repaired in the same way (ISABELLE-NEW `MV_no_classical_contingency`). In MV every true quantified proposition is one proposition, E. So the universal closure of a constant function with a true value is E, and universal instantiation at a world makes every actual truth true there.

Two limits remain. First, MI's ground is total on truths, so it is reflexive. That is not a defect of MI: any model of F27's package has PG E E, by Krämer's argument from W.ID, BETA.ID and EX.PART. Second, MI is intensional, so it identifies necessarily equivalent propositions. Whether a hyperintensional model with classical worlds exists, one in which E ∧ q differs from q, is not checked.

Not certified:

- the hypotheses of `identity_or_strict_weak_collapse`, which the theory itself says are uncertified. INFERENCE: a two-element classical model with empty ground seems to satisfy them, because every truth is then identical with E.

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* Both open points of R3 are now settled in `isabelle/Audit_Followups.thy`. (i) Model MO (truth values, empty ground, every function admissible) satisfies the hypotheses of `identity_or_strict_weak_collapse` (`MO_weak_collapse_premises`), confirming the inference above; every truth is there the one proposition True. MO has one world, and no model of `identity_or_strict_weak_necessitation`'s hypotheses can have a contingent truth, since its conclusion is that every truth is necessary. (ii) Model MJ refines MI: a proposition is an intension paired with a structure tag recording its main connective. MJ satisfies the same package and clauses as MI (`MJ_F27_premises_classical`), and in it E ∧ q differs from q although the two have the same intension (`MJ_conclusion`). So F27's structural form does not depend on identifying necessarily equivalent propositions. MJ's ground is still total on truths, hence reflexive, as every model of the package must be.
- the hypothesis `wf` of `woods_classical_every_truth` (F14), which the theory says fails in the repository's models. The corollary is true but may be uninformative.

**R4. Propositional Existence over an impredicative domain is built into the signature, so Fine's Russellian response cannot be stated.** Severity: medium. It is a structural limit, not an error.

*Source (TEXT).* Fine 2010:

- p. 100: "Propositional Existence ∃p(p = |A|) (There is the proposition that A.)"
- p. 104: "The assumptions of Factual and Propositional Existence might also be questioned. They amount, in effect, to the supposition that one can have an impredicative domain … Russell wished to ban impredicative domains."

Krämer 2013, in the discussion of his assumption (ii), says that if sentential quantification merely abbreviates first-order quantification over propositions, "the argument will turn out to be a notational variant on its Finean counterpart, tacitly relying on the same premises".

*Registry.* `typedecl prp` is a single type, and exq, allq and tr apply to every proposition, including those built from exq and allq. Comprehension entries (C1–C3s, W.*) restrict which propositional functions exist, and EX.PRED/EX.LEV restrict the existential rule, but no entry restricts the range of the quantifiers. Every package therefore includes Propositional Existence for every proposition. A "blocked by banning impredicative domains" result cannot be stated.

Proposed: say so in the registry header's limits and in the notes of the Fine targets. A v1.1 family would need a ranked proposition type or a domain predicate.

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* CORRECTION to this finding. The registry's signature notes have said since 0.1 that Fine's Propositional Existence "holds trivially" and that "Fine's first option, predicativism, rejects exactly that principle (pp. 104, 109), so v1 cannot represent it". I missed that note, so R4 overstated the gap: the limit was recorded, though not under the name of impredicativity and not in the Fine targets. Applied: the signature note is extended with the impredicativity point, Fine's p. 104 sentence and Krämer's notational-variant remark, and the notes of P.FINE.UNIVERSAL and P.FINE.PARTICULAR.PROPS point to it. The ranked type is not built.

**R5. BETA.GROUND's distinctness conjunct does work in packages without IRR.F.** Severity: low.

*Source.*

- Fritz 2020, final draft p. 4: "(βG) φ[ψ/p] → (φ[ψ/p] ≺ (λpφ)ψ)" (registry quote, manuscript check).
- Fine 2012a p. 68: "λI. A(c) < λxA(x)(c)".
- Donaldson's λ rule, p. 25: "If ⟨λx: φ(x)⟩t, then [⟨λx: φ(x)⟩t]←[φ(t)]" (TEXT).

None of them states distinctness. The registry's statement adds "app (lam x a v) p ≠ den (v(x:=p)) a" and flags the choice ("keeps the family a set of alternatives"). What the flag does not record is that, in packages without IRR.F (the IRR.W tests, and F27's forms, which use no order entry), the conjunct is an extra identity premise beyond what the sources state.

I did not check which results use it (INFERENCE: `anti_ex_conj_beta_ground` is the place to look). Proposed: add a consequence line to the reading.

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* Checked for the hand-written results. With `BETA_GROUND_G`, the grounding conjunct alone, `fritz2020_betaG_asym_G`, `fritz2020_betaG_trans_irr_G`, `donaldson_sp_W_G` and `anti_ex_conj_beta_ground_G` all hold, so none of them uses distinctness, including `anti_ex_conj_beta_ground`, the place the inference above pointed to. Distinctness is used by `BETA_excl` (BETA.ID and BETA.GROUND exclude each other), which is therefore a consequence of the registry's reading, not of the sources. Not checked for the replayed search refutations in `Results_Refutations.thy`. The consequence line is added to BETA.GROUND's reading.

**R6. P.DONALDSON.SP permutes Donaldson's cycle. The flag says the λ step moves but not how.** Severity: low.

*Source (TEXT).* Donaldson, appendix, pp. 25–26: "Consider the fact [⟨λx : ∀X(Xx ∨ ¬Xx)⟩a]. The λ rule tells us that this fact is grounded by [∀X(Xa ∨ ¬Xa)]. The second ∀ rule tells us that this fact is grounded by the set of all facts of the form [Xa ∨ ¬Xa], and this includes: [⟨λx : ∀X (Xx ∨ ¬Xx)⟩a ∨ ¬⟨λx : ∀X (Xx ∨ ¬Xx)⟩a]. The ∨ rule tells us that this fact is grounded by [⟨λx : ∀X (Xx ∨ ¬Xx)⟩a]."

With F the λ-predication and U the universal, Donaldson's cycle runs F → F ∨ ¬F → U → F, with the ∨, ∀ and λ steps in that order. The λ step goes from the universal to the predication.

The registry's cycle is s → s ∨ ¬s → app f_em s → s, with the ∨, λ and ∀ steps in that order. Here the λ step goes from the disjunction to the instance, and the universal is its own disjunct. The two cycles have the same three kinds of step in a different cyclic order. The registry's version needs no individual and no self-application of a property. It has the structure of Fine's sentence-position argument with BETA.GROUND for BETA.ID, which the target's note says.

The verdict, refuted, is about the transcription and is right (ISABELLE: `donaldson_sp_W`). The flag should state the permutation, so that no one reads the target as Donaldson's derivation.

Two further points. Donaldson's ∀ rule gives a full ground by all instances, and the registry uses the weaker ALL.PART, which is harmless. Donaldson's first, existential cycle (p. 25), which he says can be avoided by weakening the second-order ∃ rule, has no target, which is acceptable.

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* Applied: P.DONALDSON.SP's note states the permutation and the ALL.PART point.

**R7. P.FINE.UNIVERSAL's primary package uses the registry's TR.PART, not Fine's Propositional Grounding.** Severity: low, and already flagged through `source_form_variant` and F20.

*Source (TEXT).* Fine 2010, p. 101: "Propositional Grounding T(p), p = |A|/A ≺ T(p)". The truth of p is the premise, which in the registry is TR.PART.A. Step (5) of the Universal Argument (p. 102) obtains "T(p0)" "by Truth Introduction".

The target's `source` line ("steps (1)–(9)") reads as if the listed package were Fine's. Proposed: say in the source line that the package is the registry form and that Fine's form is the source-form variant, refuted with TS.FULL or with (*) (R2).

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* Applied to P.FINE.UNIVERSAL's `source`.

**R8. Wilhelm 2021: the symmetry hypothesis follows from the standard form of Leibniz's law.** Severity: low.

*Source (TEXT).* Wilhelm 2021, p. 1: "‘≈’ obeys the usual principles of identity: in particular, ‘≈’ is reflexive and conforms to a version of Leibniz’s law". Theorem 1's proof, p. 2, ends "So, by (4), p ≈ ¬¬p … Therefore, by Leibniz’s law, p ! p."

`wilhelm_thm1` substitutes only in the grounded place (RESP_R), so it needs ¬¬p ≈ p and assumes symmetry. The registry note says "That symmetry is needed is not shown". INFERENCE: with Leibniz's law in its usual form (x ≈ y, φ(x) ⊢ φ(y)) applied to the context φ(z) = z ≈ x, reflexivity gives symmetry. So the encoding is faithful to the usual reading of "a version of Leibniz's law", and its extra hypothesis is a consequence of that reading.

Proposed: replace the sentence in the note.

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* Checked: `wilhelm_thm1_leibniz` derives `wilhelm_thm1`'s symmetry and substitution hypotheses from reflexivity and Leibniz's law in its usual form (`LEIBNIZ_Q`, substitution into any context), via `leibniz_reflsym` and `leibniz_resp_r`. The note is replaced. Whether symmetry is needed with Leibniz's law restricted to the grounded place remains open.

**R9. Fritz 2020's existential principle does not say partial or full ground.** Severity: low.

*Source (TEXT).* Fritz 2020, pp. 1–2, writes "≺" for ground, "explained by saying that one truth grounds another truth if the latter holds (partly) in virtue of the former", and states (∃S) "φ[ψ/p] → (φ[ψ/p] ≺ ∃pφ)".

The registry maps his non-schematic (EQ) to EX.FULL, the stronger reading. INFERENCE: the β-grounding refutations use only that T(ET) helps ground ET, so EX.PART should suffice. This is not checked. The truth premise as an artefact of CL.QUANT's bigconj clause is already flagged.

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* Checked: `fritz2020_betaG_asym_part` and `fritz2020_betaG_trans_irr_part` refute the two packages with EX.PART in place of EX.FULL. Since EX.FULL implies EX.PART, they strengthen the existing results. Noted in P.FRITZ2020.BETAG; the package is unchanged.

**R10. Fine's Universal Grounding carries an existence premise that the registry drops.** Severity: negligible.

*Source (TEXT).* Fine 2010, p. 100: "Universal Grounding ∀xA(x), E(y)/A(y) ≺ ∀xA(x)". The registry's quantifiers range over the whole type prp, so E(y) is trivially true. Fine notes that some accept the version without E(y) (p. 101). This needs no fix beyond a note on ALL.PART.

*Update 2026-12-03 (decision D16, registry 0.9.10-draft).* ALL.PART's source note already said that E(y) is trivial here; it now says why and records Fine's p. 101 remark.

**R11. Names in the changelog that no longer exist.** Severity: none. `identity_or_strict_collapse` and `identity_or_strict_necessitation` were replaced in 0.9.5-draft (pull request 17). Only the changelog still mentions them, as a record of the correction. Every theorem cited elsewhere in the registry exists (checked by script against `isabelle/*.thy`).

## 3. Reconstruction by reconstruction

Each entry follows the argument-reconstruction format, abridged where the 2026-11-27 audit already covered a point. Premises marked "stated" are the source's. Those marked "supplied" are the registry's, with the reason. "Valid" means machine-checked unless marked INFERENCE.

### 3.0 Common formal choices (they apply to every entry)

- **Granularity.** Propositions are a base type `prp` with operators neg, conj, disj, tr, exq, allq and bigconj and a truth predicate T. Ground is a relation G on sets of propositions and propositions, and PG is the partial ground it defines. Sentences, codes and facts all map to propositions.
- **Identity.** HOL equality on `prp`. How fine-grained propositions are is decided per model, not by the signature. BETA.ID identifies a redex with its reduct, and BETA.GROUND makes them distinct (R5).
- **Truth.** T is the model's truth and tr the object-level truth ascription. The two are linked only by TS entries. This is where R1 arises.
- **Core clause FACT** (every ground and everything grounded is true) is in every package.
- **Built in.** Propositional Existence over an impredicative domain (R4). Ground is an operator-like relation on propositions (Krämer's assumption (i)). Sentential quantification is non-substitutional (Krämer's (ii)).
- **Rules as conditionals.** The sources' rules (Fine's "A/B") become universally quantified material conditionals. Fine notes that his argument is meant to hold in logics without conditional proof (p. 99). The encoding is classical, so the non-classical reading of the puzzles is covered only by the proposed non-classical families.

### 3.1 Krämer 2013 (P.KRAMER)

- Conclusion: ⊥ (irreflexivity fails).
- P1 [stated, (1)]: "∃p p", "a theorem of any standard logic with sentential quantification".
- P2 [stated, (EG-S)]: "From φ(α), infer φ(α) ≺ ∃p φ(p)", with "the null context, i.e. nothing, for φ".
- P3 [stated]: irreflexivity.
- Registry: W.ID and BETA.ID give app f_id E = E, which is the null context. EX.PART is P2. IRR.F is P3. P1 comes from CL.QUANT [supplied], through its bigconj clause (ISABELLE `CL_QUANT_truth`, flagged on CL.QUANT), not from logic.
- Inference: an instance of EG-S and then reductio. Valid (ISABELLE `kramer_W`).
- Weakest premise: P2 in its null-context, impredicative instance. That is Krämer's own diagnosis: "blame the impredicativity exhibited by (X)", where (X) is the instance (TEXT, discussion of (X)).
- Flags: R4. Krämer's response (EG-S restricted to quantifier-free α) is EX.PRED over closed formulas, repaired in 0.3.0 (A1).
- Attribution: textual report, apart from the source of P1.

### 3.2 Fine 2010 p. 106, and Krämer/Lovett: "something is true" (P.FINE.PARTICULAR)

- Conclusion: ⊥.
- Premises in the registry's form: a truth (CL.QUANT); existential grounding at f_tr (EX.PART) [stated]; truth-grounding (TR.PART) [supplied form, see 3.3]; transitivity and irreflexivity, or Krämer's and Lovett's asymmetry [stated].
- Valid (ISABELLE `something_true_trans_noTS`, `something_true_asym_noTS`).
- Under R1's translation B this package is also Korbmacher's Lemma 1. Under translation A, Lemma 1 is `korbmacher_lemma1_uniformA`.
- Source form: with TR.PART.A, refuted with TS.FULL and modelled without it (MK). (*) gives no route here (R2).
- Attribution: interpretation. Fine gives the argument for facts read as true propositions (p. 106), and Krämer's (F1)–(F4) and Lovett pp. 2541, 2544 give the asymmetry version.

### 3.3 Fine 2010, Universal Argument for Propositions (P.FINE.UNIVERSAL)

- Conclusion: ⊥.
- Stated premises (TEXT, pp. 100–103): Universal Middle; Propositional Existence; Universal Grounding (with E(y), R10); Truth Introduction; Disjunctive Grounding; Propositional Grounding (premise T(p)); Transitivity; Irreflexivity. Factivity is used only in the (*) variant (p. 104).
- Registry package: W.TEM, BETA.ID, CL.PROP, CL.QUANT, ALL.PART, DISJ.PART, TR.PART, TRANS.P and IRR.F.
  - TR.PART [supplied, stronger than Propositional Grounding]: with FACT it yields truth introduction (ISABELLE `TR_PART_TI`), which is why TS.FULL is not listed (F20).
  - CL.PROP and CL.QUANT stand in for Universal Middle.
- Valid (ISABELLE `fine_universal_noTS`).
- Source form (TR.PART.A): refuted with TS.FULL (`fine_universal_A`), refuted with (*) (`fine_universal_star`, R2), and modelled by MK without either.
- Weakest premise (JUDGMENT): Fine's own candidates are Transitivity with Irreflexivity, the existence assumptions, and Truth Introduction (p. 104). The registry's map makes the last of these, now together with (*), the place where MK and F9 escape.
- Flags: R2, R4, R7.
- Attribution: textual report for the steps. The package is an interpretation (TR.PART for Propositional Grounding, CL for Universal Middle).

### 3.4 Fine 2010 p. 103, Particular Argument for Propositions (P.FINE.PARTICULAR.PROPS)

- Fine gives no steps: "There are similar versions of the particular argument for the case of propositions" (p. 103, TEXT).
- The registry's derivation is a reconstruction, and it is flagged as such. It is valid (ISABELLE `fine_particular_props_noTS`).
- With (*) in place of TS.FULL, the source form is refuted (ISABELLE-NEW `fine_particular_star`). That extension of (*) is mine (R2).
- Attribution: reconstruction.

### 3.5 Sentence-position universal argument (P.FINE.UNIVERSAL.SP)

- s = ∀p(p ∨ ¬p). Then PG s (s ∨ ¬s) by the disjunction rule and PG (s ∨ ¬s) s by the universal rule, so PG s s.
- The instance is Woods's, p. 645, and was not re-read here, since Woods is not in the files.
- Valid (ISABELLE `fine_universal_sp_W`).
- The premise needed of CL.PROP is excluded middle alone (`fine_universal_sp_em`), and the package without it is consistent (F7).
- Attribution: interpretation. A variant that Fine's text suggests but does not state.

### 3.6 Korbmacher 2018b, Lemma 1 (APT)

- Covered under R1. There is no separate target, and the registry routes Lemma 1 through P.FINE.PARTICULAR and TR.PART.A.
- Premises (TEXT, pp. 196–199): T-scheme over L (step 2); APT (p. 198); G3, G1, G2 (p. 196); U6 (p. 197).
- Validity: under translation B, `something_true_trans_noTS` (W.TR, BETA.ID, CL.QUANT, TR.PART, EX.PART, TRANS.P, IRR.F). Under translation A, `korbmacher_lemma1_uniformA` (ISABELLE-NEW).
- The registry's mixed reading is the only one with a model without truth introduction (MK).
- Attribution: textual report for the derivation, and interpretation for the translation. The translation is the issue.

### 3.7 Korbmacher 2018b, APF (P.KORBMACHER.APF)

- Source (TEXT, p. 199): "To show that APF ⊢ ⊥, we can perform an analogous derivation, which is left to the interested reader."
- The registry's derivation ("not everything is true", TS.FULL, TR.NEG, NEG.ALL) is a reconstruction and is flagged as one. It is valid (ISABELLE `korbmacher_apf_W`).
- R1 applies here too. TR.NEG reads APF's antecedent Tr(¬.x) as T (neg x), which is translation B, while APT is read with translation A. Under translation A it would become T (tr (neg x)). I did not check that variant.
- Attribution: reconstruction.

### 3.8 Korbmacher 2018b, typed theory (P.KORBMACHER.2018B.TYPED, F22, F23)

- The correspondence (T for the union of levels, tr for Tr_1, truth-free formulas for L_0) is flagged as a reading choice.
- MK is a model (ISABELLE `MK_package`, with `MK_N3` and `MK_N4s` for the levels). Korbmacher's consistency result (Cor. 3, p. 213) is for a first-order theory, so the registry's claim that MK extends it is accurate, and the expected status is stated with that caveat.
- R1 does not affect this target, because TS.TYPED reconciles the two readings on L_0.
- F22's INFERENCE, that Korbmacher's standard model also violates (*), is unchecked, as F22 says.
- F23 is labelled an inference, and that is right.
- Attribution: interpretation.

### 3.9 Korbmacher 2018b, Lemma 3 and the level-2 inconsistency (F25)

- I re-read Lemma 3 (p. 210, "0 < γ ≤ β < α"), T3 and T1 (p. 204), APD_F (p. 207) and G3a from the text layer.
- The instances used by `isabelle/Korbmacher_Lemma3.thy` match the printed statements.
- The derivation is a check at the level of instances, as F25's status says. Whether it shows an error in Korbmacher or an unintended reading of the index ranges is JUDGMENT, and F25 leaves that open.
- Attribution: textual report for the instances.

### 3.10 Korbmacher 2015 and 2018b Theorem 3 (P.KORBMACHER.2015)

- Korbmacher's diagonal sentence becomes the witness hypothesis DIAG.K. The registry_mapping says this is where "the philosophical weight sits".
- Theorem 3 (2018b p. 221) matches `korbmacher_dn`, and the variant on p. 222 matches `korbmacher_disj` (registry quote, not re-read here).
- `korbmacher_untyped_ungrounded` is correctly described as not a refutation. Its hypotheses are non-vacuous: Nitpick found a model with three propositions (INFERENCE from a Nitpick run in this audit, not a certificate).
- Attribution: interpretation.

### 3.11 Donaldson, puzzle of property grounding (P.DONALDSON.SP)

See R6. Valid as transcribed (ISABELLE `donaldson_sp_W`). Attribution: reconstruction.

### 3.12 Fritz 2022 (P.FRITZ.CANTOR, P.FRITZ.P315, P.FRITZ.MAIN, IMM.FRITZ7)

- PAGE, pp. 304–305, 308–310: IMM.FRITZ7's clauses match the seven principles.
- Two deviations were flagged by the 2026-11-27 audit and are still flagged: the strengthening for vacuous quantification, and the use of FACT, which Fritz does not list.
- Fritz, p. 310: "it does not matter that it was the same relation". That supports the generic theorem `fritz_main_generic`.
- The Cantor variant uses no order principle, as Fritz says (pp. 306–307).
- Valid (ISABELLE `fritz_main_imm`, `fritz_cantor_imm`, `fritz_p315_imm`).
- Attribution: textual report.

### 3.13 Fritz 2020 (P.FRITZ2020.BETAG)

- Source (TEXT, pp. 2 and 4): (∃S), (EQ), (βC), (βG), and "Since the antecedent of the conditional is true – there is surely some truth".
- Valid (ISABELLE `fritz2020_betaG_asym`, `fritz2020_betaG_trans_irr`, and the _package corollaries).
- Flags: R5 and R9. The truth premise is discharged by CL.QUANT's bigconj clause, and this is flagged.
- Attribution: textual report.

### 3.14 Wilhelm 2021 (P.WILHELM.2021)

- Conditions (1)–(8) (p. 1) are W1–W8 in `Poggiolesi_Checks.thy`. I compared them clause by clause, and they match.
- Valid (ISABELLE `wilhelm_thm1`, `wilhelm_thm2`).
- Flag: R8.
- Attribution: textual report for Theorem 1. Theorem 2, whose proof Wilhelm calls "analogous", is a reconstruction.

### 3.15 Poggiolesi 2022 (P.POGGIOLESI.2022, F10, F26)

- I checked the statements only: `poggiolesi_conditions_consistent`, `poggiolesi_interpretation_violates_1` and `poggiolesi_full_identity`. I did not re-read Poggiolesi's pages.
- The consistency theorem is relative to the theory's reading of her Leibniz's law: a congruence for ∧, ∨, double negation and star, but not for single negation. F26 shows that adding single negation gives inconsistency.
- The theorem holds for every valuation with e 0 true, so it is not vacuous.
- Attribution: interpretation. The reading of her Leibniz's law is the issue, and F26 states it.

### 3.16 Woods 2018 (V.WOODS.KRAMER, P.WOODS.CHECK, irr_w_tests, F14–F19)

- Not audited against the source.
- Internally, the statements match the registry's paraphrase. The one-world vacuity test (D2) is flagged throughout, and F18 and F19 are model-relative, as stated.
- F18's hypotheses are certified (`totality_example`). For F14's `wf`, see R3.

### 3.17 Finding F27 (Antisymmetry_Collapse.thy)

- Conclusion (structural form): E = ∃p p and E ∧ q help ground each other, for any truth q.
- P1 [registry]: CONJ.BIN gives E ≺ E ∧ q.
- P2 [registry]: EX.PART at f_id with BETA.ID, applied to the true instance E ∧ q, gives E ∧ q ≺ E.
- P3: q is true.
- Valid (ISABELLE `mutual_ground`). INFERENCE: it is short, and every truth helps ground E under P2, so any model of the hypotheses also has PG E E (Krämer's argument).
- Modal and corollary forms: valid. Their hypotheses are now certified (R3, ISABELLE-NEW `MV_F27_premises`).
- The identity-or-strict forms are valid. `identity_or_strict_inconsistent` needs no certificate, since it is a refutation. The hypotheses of `identity_or_strict_weak_collapse` are uncertified (R3).
- Attribution: the project's own result. The registry says that no exact antecedent has been found, and it makes no claim of novelty.

## 4. Proposed fixes (not applied; each needs the reviewer's decision)

1. **R1.** (Done 2026-12-03 as D13, translation A.) Choose one translation of Korbmacher's Tr and apply it to G3, U1–U6, APT and APF together.
   - With translation B: move korbmacher2018b from TR.PART.A's sources to TR.PART's, and remove Korbmacher from the F20 caveat's list.
   - With translation A (recommended): record FACT_TR and EX_PART_A as the readings of G3 and U6, cite `korbmacher_lemma1_uniformA`, and add to F24(b) that the source form of Lemma 1 is refuted without truth introduction.

   Either way, restate the F20 caveat's sentence "the three arguments need truth introduction and are blocked without it".
2. **R2.** (Done 2026-12-03 as D15, entry TR.STAR.) Add `fine_universal_star` and `fine_particular_star` to F24(b) and to the two targets' `source_form_variant`. The variant is then "refuted with TS.FULL or with Fine's (*) (p. 104); modelled without both (MK)". In F22, replace the COST sentence's "Fine 2010 p. 104 rejects that in his principle (*)" with the theorem.
3. **R3.** (Done 2026-12-03, D16; models MO and MJ.) In F27, cite `MV_F27_premises` as the certificate for `mutual_ground_exists` and `not_antisymmetric`, and `MI_F27_premises_classical` for the classical-world version, and state that the five modal clauses alone admit non-classical worlds (MV). Certify or drop the claim about `identity_or_strict_weak_collapse` (a two-element model is the candidate).
4. **R4.** (Done 2026-12-03, D16, as an extension of the existing signature note; see the correction under R4.) Add a limit to the registry header: Propositional Existence over an impredicative domain is built into the signature, so Fine's Russellian response (p. 104) has no entry.
5. **R5.** (Done 2026-12-03, D16.) Add a consequence line to BETA.GROUND's distinctness reading for packages without IRR.F.
6. **R6.** (Done 2026-12-03, D16.) In P.DONALDSON.SP's note, state the permutation (∨, ∀, λ in Donaldson's cycle; ∨, λ, ∀ in the registry's).
7. **R7.** (Done 2026-12-03, D16.) In P.FINE.UNIVERSAL's `source`, say that the package is the registry's form and that the source-form variant is Fine's.
8. **R8.** (Done 2026-12-03, D16.) In P.WILHELM.2021's note, replace "That symmetry is needed is not shown" with the derivation of symmetry from reflexivity and the usual Leibniz's law.
9. **R9, R10.** (Done 2026-12-03, D16.) Optional notes on EX.FULL for Fritz's (EQ) and on Fine's E(y).

## 5. What this audit did not establish

- Whether Korbmacher intended either translation. His text uses one predicate and does not address the question.
- ~~Whether F27's premises have a hyperintensional model with classical worlds. The classical-world model MI is intensional.~~ Settled 2026-12-03: model MJ (R3 update).
- Any claim about Woods 2018 against its text.
- The page-level wording of Poggiolesi 2022 and of the Korbmacher 2015 slides, which I did not re-read.
- That no other reconstruction contains an equivocation of R1's kind. I looked for one in each source where a single predicate or operator is translated by two registry symbols (Tr in Korbmacher; T in Fine, Krämer and Litland), and found it only in Korbmacher.
