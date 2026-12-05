theory Vacuity_Antisymmetry
  imports Main
begin

text \<open>
  Antisymmetry restricted by Woods's vacuity (finding F27, the reviewer's Judgment 2).

  The question. F27 gives mutual partial ground between E ("something is the case") and
  E \<and> q for every truth q. Woods 2018 fn. 4 (p. 632) weakens asymmetry to antisymmetry
  and does not write the principle out. If antisymmetry is restricted in the way Woods
  restricts irreflexivity - by his notion of a vacuous occurrence (p. 640) - is the circle
  exempt, and what does the exemption need?

  Woods's definitions, as read here.
    Vacuity (p. 640): "A proposition A occurs vacuously in a grounding fact \<gamma> when A occurs
    in the grounds of \<gamma> and, for any proposition B, \<gamma> A/B holds anywhere the (modified)
    grounds of \<gamma> A/B are true." The substitution is in the grounds only (p. 641).
    Partial ground (p. 644): A occurs vacuously "for all \<Delta>" such that A, \<Delta> is a total
    ground - vacuity in every total ground that extends the partial ground.

  Two restrictions of antisymmetry. Woods states neither; both are constructions of this
  project in the pattern of his PARTIAL SUBSTANTIVE IRREFLEXIVITY.
    ANTI_ONE   antisymmetry applies only when both directions are non-vacuous: two
               propositions that help ground each other are one, unless at least one of
               the two occurs vacuously in the other's grounds.
    ANTI_BOTH  a circle is exempt only when both directions are vacuous.
  ANTI_BOTH is the stronger principle (ANTI \<Longrightarrow> ANTI_BOTH \<Longrightarrow> ANTI_ONE).

  READINGS CHOSEN, each flagged in the registry entry of the finding.
  (i) Vacuity is modal, as in Woods: ground is indexed by a world, and the modified
      grounding claim has to hold at every world where the modified grounds are true.
  (ii) Substitution is by membership: B takes the place of A as a member of the grounds;
      occurrences of A inside other members are not replaced. For the grounding facts
      used in the theorems this agrees with Woods's uniform substitution whenever A is
      not a constituent of another member (E is not a constituent of an atomic q; E \<and> q
      is not a constituent of E). Where q has E as a constituent the two can differ.
  (iii) The partial-ground clause is Woods's "for all \<Delta>" (pvac). Theorems about one
      grounding fact are stated for that fact (vac) and do not depend on this reading.
  (iv) Cut is the single-premise form of the transitivity of full ground: a member of a
      full ground may be replaced by a full ground of it.
  (v) E is true at every world (Woods p. 634: \<exists>p p is a theorem).

  Nothing here is an axiom. The signature is lean (truth at a world, a conjunction, one
  proposition E, full ground at a world); the models are models of this signature, not
  of the registry's packages.
\<close>

section \<open>Part 1. Signature, vacuity, the two restrictions\<close>

locale vlean =
  fixes V :: "'w \<Rightarrow> 'p \<Rightarrow> bool" and a :: 'w
    and cj :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" and E :: 'p
    and Gr :: "'w \<Rightarrow> 'p set \<Rightarrow> 'p \<Rightarrow> bool"
begin

definition PGr :: "'p \<Rightarrow> 'p \<Rightarrow> bool" where "PGr p c \<longleftrightarrow> (\<exists>\<Gamma>. p \<in> \<Gamma> \<and> Gr a \<Gamma> c)"

text \<open>The rules, at every world.\<close>
definition mFACT :: bool where
  "mFACT \<longleftrightarrow> (\<forall>w \<Gamma> c. Gr w \<Gamma> c \<longrightarrow> V w c \<and> (\<forall>x\<in>\<Gamma>. V w x))"
definition mCONJ :: bool where
  "mCONJ \<longleftrightarrow> (\<forall>w p r. V w p \<and> V w r \<longrightarrow> Gr w {p, r} (cj p r))"
definition mEX :: bool where
  "mEX \<longleftrightarrow> (\<forall>w p. V w p \<longrightarrow> Gr w {p} E)"
definition mCUT :: bool where
  "mCUT \<longleftrightarrow> (\<forall>w \<Gamma> c x H. Gr w \<Gamma> c \<and> x \<in> \<Gamma> \<and> Gr w H x \<longrightarrow> Gr w ((\<Gamma> - {x}) \<union> H) c)"
definition mAMALG :: bool where
  "mAMALG \<longleftrightarrow> (\<forall>w F c. F \<noteq> {} \<and> (\<forall>\<Gamma>\<in>F. Gr w \<Gamma> c) \<longrightarrow> Gr w (\<Union>F) c)"
text \<open>mINT: a grounding fact of the actual world holds at every world where its grounds
  are true. Used only for the "for all \<Delta>" form of the Cut theorem.\<close>
definition mINT :: bool where
  "mINT \<longleftrightarrow> (\<forall>w \<Gamma> c. Gr a \<Gamma> c \<and> (\<forall>x\<in>\<Gamma>. V w x) \<longrightarrow> Gr w \<Gamma> c)"
definition mCL :: bool where
  "mCL \<longleftrightarrow> (\<forall>w p r. V w (cj p r) \<longleftrightarrow> V w p \<and> V w r) \<and> (\<forall>w. V w E)"
definition mTRANS :: bool where
  "mTRANS \<longleftrightarrow> (\<forall>p x c. PGr p x \<and> PGr x c \<longrightarrow> PGr p c)"
definition CONTINGENT :: bool where
  "CONTINGENT \<longleftrightarrow> (\<exists>p w. V a p \<and> \<not> V w p)"
definition mANTI :: bool where
  "mANTI \<longleftrightarrow> (\<forall>p c. PGr p c \<and> PGr c p \<longrightarrow> p = c)"

text \<open>Woods's vacuity (p. 640) for one grounding fact \<Gamma> < c, by membership: x is among
  the grounds, and for every b, wherever b and the other grounds are true, they ground c.\<close>
definition vac :: "'p set \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "vac \<Gamma> x c \<longleftrightarrow> x \<in> \<Gamma>
     \<and> (\<forall>b w. (\<forall>y\<in>insert b (\<Gamma> - {x}). V w y) \<longrightarrow> Gr w (insert b (\<Gamma> - {x})) c)"
text \<open>Woods's clause for partial ground (p. 644): vacuous in every total ground of c, at
  the actual world, that has x as a member.\<close>
definition pvac :: "'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "pvac x c \<longleftrightarrow> (\<forall>\<Gamma>. Gr a \<Gamma> c \<and> x \<in> \<Gamma> \<longrightarrow> vac \<Gamma> x c)"

text \<open>PARTIAL SUBSTANTIVE IRREFLEXIVITY (Woods p. 644).\<close>
definition PSI :: bool where "PSI \<longleftrightarrow> (\<forall>c. pvac c c)"

definition ANTI_ONE :: bool where
  "ANTI_ONE \<longleftrightarrow> (\<forall>p c. PGr p c \<and> PGr c p \<longrightarrow> p = c \<or> pvac p c \<or> pvac c p)"
definition ANTI_BOTH :: bool where
  "ANTI_BOTH \<longleftrightarrow> (\<forall>p c. PGr p c \<and> PGr c p \<longrightarrow> p = c \<or> (pvac p c \<and> pvac c p))"

lemma readings_order: "mANTI \<Longrightarrow> ANTI_BOTH" "ANTI_BOTH \<Longrightarrow> ANTI_ONE"
  unfolding mANTI_def ANTI_BOTH_def ANTI_ONE_def by blast+

lemma cutD:
  assumes "mCUT" "Gr w \<Gamma> c" "x \<in> \<Gamma>" "Gr w H x"
  shows "Gr w ((\<Gamma> - {x}) \<union> H) c"
  using assms unfolding mCUT_def by blast

lemma PGrI: "p \<in> \<Gamma> \<Longrightarrow> Gr a \<Gamma> c \<Longrightarrow> PGr p c"
  unfolding PGr_def by auto

lemma cut_trans: assumes "mCUT" shows "mTRANS"
proof -
  have "PGr p c" if px: "PGr p x" and xc: "PGr x c" for p x c
  proof -
    obtain H where H: "p \<in> H" "Gr a H x" using px unfolding PGr_def by auto
    obtain \<Gamma> where G: "x \<in> \<Gamma>" "Gr a \<Gamma> c" using xc unfolding PGr_def by auto
    have 1: "Gr a ((\<Gamma> - {x}) \<union> H) c" using cutD[OF assms G(2) G(1) H(2)] .
    have 2: "p \<in> (\<Gamma> - {x}) \<union> H" using H(1) by simp
    show ?thesis using PGrI[OF 2 1] .
  qed
  thus ?thesis unfolding mTRANS_def by blast
qed

text \<open>The circle of F27 in this signature.\<close>
lemma circle:
  assumes "mCONJ" "mEX" "mCL" and q: "V a q"
  shows "PGr E (cj E q)" "PGr (cj E q) E"
proof -
  have TE: "V a E" using assms(3) unfolding mCL_def by blast
  have "Gr a {E, q} (cj E q)" using assms(1) TE q unfolding mCONJ_def by blast
  thus "PGr E (cj E q)" unfolding PGr_def by blast
  have "V a (cj E q)" using assms(3) TE q unfolding mCL_def by blast
  hence "Gr a {cj E q} E" using assms(2) unfolding mEX_def by blast
  thus "PGr (cj E q) E" unfolding PGr_def by blast
qed

section \<open>Part 2. The direction from E \<and> q to E is vacuous without Cut\<close>

text \<open>For the grounding fact E \<and> q < E, from the existential rule alone.\<close>
theorem down_vac:
  assumes "mEX"
  shows "vac {cj E q} (cj E q) E"
  using assms unfolding vac_def mEX_def by simp

text \<open>For every total ground of E (Woods's "for all \<Delta>"), from the existential rule and
  amalgamation. No Cut. The singleton rule alone does not give this form: it says nothing
  about total grounds of E with more than one member.\<close>
theorem down_pvac:
  assumes "mEX" "mAMALG"
  shows "pvac x E"
proof -
  have core: "Gr w (insert b (\<Gamma> - {x})) E"
    if tr: "\<forall>y\<in>insert b (\<Gamma> - {x}). V w y" for \<Gamma> b w
  proof -
    define M where "M = insert b (\<Gamma> - {x})"
    define F where "F = (\<lambda>y. {y}) ` M"
    have ne: "F \<noteq> {}" unfolding F_def M_def by simp
    have ex: "Gr w S E" if sf: "S \<in> F" for S
    proof -
      obtain y where y: "y \<in> M" "S = {y}" using sf unfolding F_def by auto
      have "V w y" using tr y(1) unfolding M_def by blast
      thus ?thesis using assms(1) y(2) unfolding mEX_def by simp
    qed
    have am: "F \<noteq> {} \<and> (\<forall>\<Gamma>\<in>F. Gr w \<Gamma> E) \<longrightarrow> Gr w (\<Union>F) E"
      using assms(2) unfolding mAMALG_def by simp
    have "Gr w (\<Union>F) E" using am ne ex by simp
    moreover have "\<Union>F = M" unfolding F_def by auto
    ultimately show ?thesis unfolding M_def by simp
  qed
  show ?thesis unfolding pvac_def vac_def
  proof (intro allI impI conjI)
    fix \<Gamma> assume "Gr a \<Gamma> E \<and> x \<in> \<Gamma>" thus "x \<in> \<Gamma>" by simp
  next
    fix \<Gamma> b w assume "\<forall>y\<in>insert b (\<Gamma> - {x}). V w y"
    thus "Gr w (insert b (\<Gamma> - {x})) E" by (rule core)
  qed
qed

text \<open>So under ANTI_ONE the circle is exempt once the direction from E \<and> q to E is
  vacuous; nothing is asked of the other direction.\<close>
theorem one_exempt:
  assumes "pvac (cj E q) E"
  shows "cj E q = E \<or> pvac E (cj E q) \<or> pvac (cj E q) E"
  using assms by blast

text \<open>Under ANTI_BOTH the circle is exempt only if the direction from E to E \<and> q is
  vacuous too.\<close>
theorem both_requires_up:
  assumes "ANTI_BOTH" "mCONJ" "mEX" "mCL" and q: "V a q" and ne: "cj E q \<noteq> E"
  shows "pvac E (cj E q)"
  using assms(1) circle[OF assms(2-4) q] ne unfolding ANTI_BOTH_def by metis

section \<open>Part 3. With Cut the direction from E to E \<and> q is vacuous\<close>

text \<open>For the grounding fact E, q < E \<and> q: any truth b grounds E (existential rule), so
  by Cut b, q < E \<and> q wherever b and q are true.\<close>
theorem up_vac_cut:
  assumes "mEX" "mCONJ" "mCUT" "mCL"
  shows "vac {E, q} E (cj E q)"
proof -
  have core: "Gr w (insert b ({E, q} - {E})) (cj E q)"
    if tr: "\<forall>y\<in>insert b ({E, q} - {E}). V w y" for b w
  proof -
    have b: "V w b" using tr by simp
    have TE: "V w E" using assms(4) unfolding mCL_def by blast
    have Tq: "V w q"
    proof (cases "q = E")
      case True thus ?thesis using TE by simp
    next
      case False
      hence "q \<in> insert b ({E, q} - {E})" by simp
      thus ?thesis using tr by blast
    qed
    have 1: "Gr w {E, q} (cj E q)" using assms(2) TE Tq unfolding mCONJ_def by blast
    have 2: "Gr w {b} E" using assms(1) b unfolding mEX_def by blast
    have m: "E \<in> {E, q}" by simp
    have "Gr w (({E, q} - {E}) \<union> {b}) (cj E q)" using cutD[OF assms(3) 1 m 2] .
    moreover have "({E, q} - {E}) \<union> {b} = insert b ({E, q} - {E})" by auto
    ultimately show ?thesis by metis
  qed
  show ?thesis unfolding vac_def
  proof (intro allI impI conjI)
    show "E \<in> {E, q}" by simp
  next
    fix b w assume "\<forall>y\<in>insert b ({E, q} - {E}). V w y"
    thus "Gr w (insert b ({E, q} - {E})) (cj E q)" by (rule core)
  qed
qed

text \<open>For every total ground (Woods's "for all \<Delta>"), given that grounding facts hold
  wherever their grounds are true (mINT): with Cut and the existential rule, E is a
  vacuous ground wherever it is a ground at all.\<close>
theorem up_pvac_cut:
  assumes "mEX" "mCUT" "mINT" "mCL"
  shows "pvac E c"
proof -
  have core: "Gr w (insert b (\<Gamma> - {E})) c"
    if g: "Gr a \<Gamma> c" and m: "E \<in> \<Gamma>" and tr: "\<forall>y\<in>insert b (\<Gamma> - {E}). V w y" for \<Gamma> b w
  proof -
    have b: "V w b" using tr by simp
    have TE: "V w E" using assms(4) unfolding mCL_def by blast
    have "\<forall>y\<in>\<Gamma>. V w y" using tr TE by blast
    hence 1: "Gr w \<Gamma> c" using assms(3) g unfolding mINT_def by blast
    have 2: "Gr w {b} E" using assms(1) b unfolding mEX_def by blast
    have "Gr w ((\<Gamma> - {E}) \<union> {b}) c" using cutD[OF assms(2) 1 m 2] .
    moreover have "(\<Gamma> - {E}) \<union> {b} = insert b (\<Gamma> - {E})" by auto
    ultimately show ?thesis by metis
  qed
  show ?thesis unfolding pvac_def vac_def
  proof (intro allI impI conjI)
    fix \<Gamma> assume "Gr a \<Gamma> c \<and> E \<in> \<Gamma>" thus "E \<in> \<Gamma>" by simp
  next
    fix \<Gamma> b w assume "Gr a \<Gamma> c \<and> E \<in> \<Gamma>" "\<forall>y\<in>insert b (\<Gamma> - {E}). V w y"
    thus "Gr w (insert b (\<Gamma> - {E})) c" using core by blast
  qed
qed

section \<open>Part 4. What vacuity costs: a vacuous ground is modally idle\<close>

text \<open>If x occurs vacuously in \<Gamma> < c, then c is true wherever the other grounds and any
  one further truth are.\<close>
lemma vac_necessitates:
  assumes "mFACT" "vac \<Gamma> x c" "\<forall>y\<in>insert b (\<Gamma> - {x}). V w y"
  shows "V w c"
  using assms unfolding mFACT_def vac_def by blast

text \<open>So a conjunct occurs vacuously in the conjunction rule's grounding fact only if
  the other conjunct necessitates it. E qualifies because everything necessitates E.\<close>
lemma conj_vac_right:
  assumes "mFACT" "mCL" "vac {p, r} r (cj p r)"
  shows "\<forall>w. V w p \<longrightarrow> V w r"
proof (intro allI impI)
  fix w assume p: "V w p"
  have "\<forall>y\<in>insert p ({p, r} - {r}). V w y" using p by blast
  hence "V w (cj p r)" using vac_necessitates[OF assms(1,3)] by blast
  thus "V w r" using assms(2) unfolding mCL_def by blast
qed

lemma conj_vac_left:
  assumes "mFACT" "mCL" "vac {p, r} p (cj p r)"
  shows "\<forall>w. V w r \<longrightarrow> V w p"
proof (intro allI impI)
  fix w assume r: "V w r"
  have "\<forall>y\<in>insert r ({p, r} - {p}). V w y" using r by blast
  hence "V w (cj p r)" using vac_necessitates[OF assms(1,3)] by blast
  thus "V w p" using assms(2) unfolding mCL_def by blast
qed

section \<open>Part 5. A second circle, which ANTI_BOTH does not exempt\<close>

text \<open>
  Let A = E \<and> q and C = E \<and> A. Then A helps ground C (conjunction rule), and C helps
  ground A through E (existential rule, conjunction rule, transitivity of partial
  ground). In the grounding fact E, A < C the occurrence of A is vacuous only if q is
  true at every world. So for a contingent q this circle has a non-vacuous direction.
\<close>
theorem second_circle:
  assumes "mFACT" "mCONJ" "mEX" "mCL" "mTRANS" and q: "V a q"
  shows "PGr (cj E q) (cj E (cj E q))" "PGr (cj E (cj E q)) (cj E q)"
    and "(\<exists>w. \<not> V w q) \<Longrightarrow> \<not> vac {E, cj E q} (cj E q) (cj E (cj E q))"
proof -
  let ?A = "cj E q"
  let ?C = "cj E ?A"
  have TE: "V w E" for w using assms(4) unfolding mCL_def by blast
  have TA: "V a ?A" using assms(4) TE q unfolding mCL_def by blast
  have TC: "V a ?C" using assms(4) TE TA unfolding mCL_def by blast
  have "Gr a {E, ?A} ?C" using assms(2) TE TA unfolding mCONJ_def by blast
  thus "PGr ?A ?C" unfolding PGr_def by blast
  have "Gr a {?C} E" using assms(3) TC unfolding mEX_def by blast
  hence 1: "PGr ?C E" unfolding PGr_def by blast
  have "Gr a {E, q} ?A" using assms(2) TE q unfolding mCONJ_def by blast
  hence 2: "PGr E ?A" unfolding PGr_def by blast
  show "PGr ?C ?A" using assms(5) 1 2 unfolding mTRANS_def by blast
  assume ex: "\<exists>w. \<not> V w q"
  show "\<not> vac {E, ?A} ?A ?C"
  proof
    assume "vac {E, ?A} ?A ?C"
    hence "\<forall>w. V w E \<longrightarrow> V w ?A" using conj_vac_right[OF assms(1,4)] by blast
    hence "\<forall>w. V w q" using TE assms(4) unfolding mCL_def by blast
    thus False using ex by blast
  qed
qed

text \<open>ANTI_BOTH therefore identifies E \<and> q with E \<and> (E \<and> q) for every contingent truth
  q.\<close>
theorem both_identifies:
  assumes "mFACT" "mCONJ" "mEX" "mCL" "mTRANS" "ANTI_BOTH"
      and q: "V a q" and nq: "\<not> V w q"
  shows "cj E q = cj E (cj E q)"
proof -
  let ?A = "cj E q"
  let ?C = "cj E ?A"
  note sc = second_circle[OF assms(1-5) q]
  have TE: "V a E" using assms(4) unfolding mCL_def by blast
  have TA: "V a ?A" using assms(4) TE q unfolding mCL_def by blast
  have g: "Gr a {E, ?A} ?C" using assms(2) TE TA unfolding mCONJ_def by blast
  have "\<not> vac {E, ?A} ?A ?C" using sc(3) nq by blast
  hence "\<not> pvac ?A ?C" using g unfolding pvac_def by blast
  thus ?thesis using assms(6) sc(1,2) unfolding ANTI_BOTH_def by blast
qed

text \<open>With Woods's own PARTIAL SUBSTANTIVE IRREFLEXIVITY the identity is fatal: E \<and> q
  then helps ground itself through the grounding fact E, A < A, in which A does not
  occur vacuously. So ANTI_BOTH, PSI, the two rules and transitivity of partial ground
  leave no contingent truth. No Cut is used.\<close>
theorem both_psi_collapse:
  assumes "mFACT" "mCONJ" "mEX" "mCL" "mTRANS" "ANTI_BOTH" "PSI"
  shows "\<not> CONTINGENT"
proof
  assume "CONTINGENT"
  then obtain q w where q: "V a q" and nq: "\<not> V w q" unfolding CONTINGENT_def by blast
  let ?A = "cj E q"
  let ?C = "cj E ?A"
  note sc = second_circle[OF assms(1-5) q]
  have TE: "V a E" using assms(4) unfolding mCL_def by blast
  have TA: "V a ?A" using assms(4) TE q unfolding mCL_def by blast
  have g: "Gr a {E, ?A} ?C" using assms(2) TE TA unfolding mCONJ_def by blast
  have nv: "\<not> vac {E, ?A} ?A ?C" using sc(3) nq by blast
  have eq: "?A = ?C" using both_identifies[OF assms(1-6) q nq] .
  have "Gr a {E, ?A} ?A" using g eq by simp
  hence "vac {E, ?A} ?A ?A" using assms(7) unfolding PSI_def pvac_def by blast
  hence "vac {E, ?A} ?A ?C" using eq by simp
  thus False using nv by blast
qed

text \<open>Without PSI, and with Cut: ANTI_BOTH orders the truths by necessitation. Of any two
  truths one is true wherever the other is. The circle is between p = E \<and> q and
  c = E \<and> (p \<and> t); in the total ground E, p, t of c the occurrence of p is vacuous only
  if t necessitates q, and the identity p = c makes q necessitate t.\<close>
theorem both_chain:
  assumes "mFACT" "mCONJ" "mEX" "mCUT" "mCL" "ANTI_BOTH" and q: "V a q" and t: "V a t"
  shows "(\<forall>w. V w t \<longrightarrow> V w q) \<or> (\<forall>w. V w q \<longrightarrow> V w t)"
proof -
  let ?p = "cj E q"
  let ?m = "cj ?p t"
  let ?c = "cj E ?m"
  have TE: "V w E" for w using assms(5) unfolding mCL_def by blast
  have cl: "V w (cj x y) \<longleftrightarrow> V w x \<and> V w y" for w x y using assms(5) unfolding mCL_def by blast
  have Tp: "V a ?p" using cl TE q by blast
  have Tm: "V a ?m" using cl Tp t by blast
  have Tc: "V a ?c" using cl TE Tm by blast
  have g1: "Gr a {E, ?m} ?c" using assms(2) TE Tm unfolding mCONJ_def by blast
  have g2: "Gr a {?p, t} ?m" using assms(2) Tp t unfolding mCONJ_def by blast
  let ?\<Gamma> = "({E, ?m} - {?m}) \<union> {?p, t}"
  have m1: "?m \<in> {E, ?m}" by simp
  have g3: "Gr a ?\<Gamma> ?c" using cutD[OF assms(4) g1 m1 g2] .
  have pin: "?p \<in> ?\<Gamma>" by simp
  have pc: "PGr ?p ?c" using PGrI[OF pin g3] .
  have g4: "Gr a {?c} E" using assms(3) Tc unfolding mEX_def by blast
  have g5: "Gr a {E, q} ?p" using assms(2) TE q unfolding mCONJ_def by blast
  have m2: "E \<in> {E, q}" by simp
  have g6: "Gr a (({E, q} - {E}) \<union> {?c}) ?p" using cutD[OF assms(4) g5 m2 g4] .
  have cin: "?c \<in> ({E, q} - {E}) \<union> {?c}" by simp
  have cp: "PGr ?c ?p" using PGrI[OF cin g6] .
  have "?p = ?c \<or> (pvac ?p ?c \<and> pvac ?c ?p)"
    using assms(6) pc cp unfolding ANTI_BOTH_def by blast
  thus ?thesis
  proof
    assume eq: "?p = ?c"
    have "V w t" if "V w q" for w
    proof -
      have "V w ?p" using cl TE that by blast
      hence "V w ?c" using eq by simp
      thus ?thesis using cl by blast
    qed
    thus ?thesis by blast
  next
    assume "pvac ?p ?c \<and> pvac ?c ?p"
    hence v: "vac ?\<Gamma> ?p ?c" using g3 pin unfolding pvac_def by blast
    have "V w q" if tw: "V w t" for w
    proof -
      have "\<forall>y\<in>insert E (?\<Gamma> - {?p}). V w y" using TE tw by auto
      hence "V w ?c" using vac_necessitates[OF assms(1) v] by blast
      thus ?thesis using cl by blast
    qed
    thus ?thesis by blast
  qed
qed

end

section \<open>Part 6. Model LP: Cut, structured conjunction, PSI and ANTI_ONE with contingent truths\<close>

text \<open>
  Propositions are formulas built from atoms and E by a free conjunction. A world is a
  set of atoms; the actual world has them all. Full ground is given in closed form; it
  satisfies the two rules and is closed under Cut: the total grounds of E are the finite non-empty
  sets of truths; a total ground of a conjunction is a union of two sets, each of which
  is the conjunct itself or a total ground of it; atoms have no grounds.
\<close>

datatype vf = At nat | Ev | Cj vf vf

primrec Vw :: "nat set \<Rightarrow> vf \<Rightarrow> bool" where
  "Vw w (At n) = (n \<in> w)"
| "Vw w Ev = True"
| "Vw w (Cj x y) = (Vw w x \<and> Vw w y)"

text \<open>Proper constituents.\<close>
primrec psub :: "vf \<Rightarrow> vf set" where
  "psub (At n) = {}"
| "psub Ev = {}"
| "psub (Cj x y) = insert x (insert y (psub x \<union> psub y))"

lemma psub_size: "x \<in> psub c \<Longrightarrow> size x < size c"
  by (induction c) auto

primrec FG :: "nat set \<Rightarrow> vf \<Rightarrow> vf set set" where
  "FG w (At n) = {}"
| "FG w Ev = {\<Gamma>. finite \<Gamma> \<and> \<Gamma> \<noteq> {} \<and> (\<forall>y\<in>\<Gamma>. Vw w y)}"
| "FG w (Cj x y) = {\<Gamma>. Vw w x \<and> Vw w y
      \<and> (\<exists>\<Gamma>1 \<Gamma>2. \<Gamma> = \<Gamma>1 \<union> \<Gamma>2 \<and> (\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FG w x) \<and> (\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FG w y))}"

definition GP :: "nat set \<Rightarrow> vf set \<Rightarrow> vf \<Rightarrow> bool" where "GP w \<Gamma> c \<longleftrightarrow> \<Gamma> \<in> FG w c"

lemma Vw_UNIV: "Vw UNIV x" by (induction x) auto

lemma FG_fact: "\<Gamma> \<in> FG w c \<Longrightarrow> Vw w c \<and> (\<forall>y\<in>\<Gamma>. Vw w y) \<and> \<Gamma> \<noteq> {} \<and> finite \<Gamma>"
proof (induction c arbitrary: \<Gamma>)
  case (Cj x y)
  obtain \<Gamma>1 \<Gamma>2 where *: "Vw w x" "Vw w y" "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FG w x" "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FG w y"
    using Cj.prems by auto
  have 1: "(\<forall>z\<in>\<Gamma>1. Vw w z) \<and> \<Gamma>1 \<noteq> {} \<and> finite \<Gamma>1" using *(1,4) Cj.IH(1) by auto
  have 2: "(\<forall>z\<in>\<Gamma>2. Vw w z) \<and> \<Gamma>2 \<noteq> {} \<and> finite \<Gamma>2" using *(2,5) Cj.IH(2) by auto
  show ?case using * 1 2 by auto
qed auto

lemma FG_CjI:
  assumes "Vw w x" "Vw w y" "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FG w x" "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FG w y"
  shows "\<Gamma>1 \<union> \<Gamma>2 \<in> FG w (Cj x y)"
proof -
  have "\<exists>\<Delta>1 \<Delta>2. \<Gamma>1 \<union> \<Gamma>2 = \<Delta>1 \<union> \<Delta>2 \<and> (\<Delta>1 = {x} \<or> \<Delta>1 \<in> FG w x) \<and> (\<Delta>2 = {y} \<or> \<Delta>2 \<in> FG w y)"
  proof (rule exI[of _ \<Gamma>1], rule exI[of _ \<Gamma>2])
    show "\<Gamma>1 \<union> \<Gamma>2 = \<Gamma>1 \<union> \<Gamma>2 \<and> (\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FG w x) \<and> (\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FG w y)"
      using assms(3,4) by simp
  qed
  thus ?thesis using assms(1,2) by simp
qed

text \<open>Grounding facts hold wherever their grounds are true.\<close>
lemma FG_int: "\<Gamma> \<in> FG v c \<Longrightarrow> \<forall>y\<in>\<Gamma>. Vw w y \<Longrightarrow> \<Gamma> \<in> FG w c"
proof (induction c arbitrary: \<Gamma>)
  case (Cj x y)
  obtain \<Gamma>1 \<Gamma>2 where *: "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FG v x" "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FG v y"
    using Cj.prems(1) by auto
  have t1: "\<forall>z\<in>\<Gamma>1. Vw w z" and t2: "\<forall>z\<in>\<Gamma>2. Vw w z" using Cj.prems(2) *(1) by auto
  have 1: "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FG w x" using *(2) Cj.IH(1) t1 by blast
  have 2: "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FG w y" using *(3) Cj.IH(2) t2 by blast
  have vx: "Vw w x" using 1 t1 FG_fact by blast
  have vy: "Vw w y" using 2 t2 FG_fact by blast
  show ?case using *(1) 1 2 vx vy by auto
qed auto

lemma FG_cut: "\<Gamma> \<in> FG w c \<Longrightarrow> x \<in> \<Gamma> \<Longrightarrow> H \<in> FG w x \<Longrightarrow> (\<Gamma> - {x}) \<union> H \<in> FG w c"
proof (induction c arbitrary: \<Gamma>)
  case (At n) thus ?case by simp
next
  case Ev
  have "finite H \<and> H \<noteq> {} \<and> (\<forall>y\<in>H. Vw w y)" using FG_fact[OF Ev.prems(3)] by blast
  thus ?case using Ev.prems(1) by auto
next
  case (Cj c1 c2)
  obtain \<Gamma>1 \<Gamma>2 where *: "Vw w c1" "Vw w c2" "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {c1} \<or> \<Gamma>1 \<in> FG w c1" "\<Gamma>2 = {c2} \<or> \<Gamma>2 \<in> FG w c2"
    using Cj.prems(1) by auto
  define \<Delta>1 where "\<Delta>1 = (if x \<in> \<Gamma>1 then (\<Gamma>1 - {x}) \<union> H else \<Gamma>1)"
  define \<Delta>2 where "\<Delta>2 = (if x \<in> \<Gamma>2 then (\<Gamma>2 - {x}) \<union> H else \<Gamma>2)"
  have d1: "\<Delta>1 = {c1} \<or> \<Delta>1 \<in> FG w c1"
  proof (cases "x \<in> \<Gamma>1")
    case True
    show ?thesis
    proof (cases "\<Gamma>1 = {c1}")
      case True
      hence "x = c1" using \<open>x \<in> \<Gamma>1\<close> by simp
      hence "\<Delta>1 = H" using True by (simp add: \<Delta>1_def)
      thus ?thesis using Cj.prems(3) \<open>x = c1\<close> by simp
    next
      case False
      hence "\<Gamma>1 \<in> FG w c1" using *(4) by blast
      hence "(\<Gamma>1 - {x}) \<union> H \<in> FG w c1" using Cj.IH(1) True Cj.prems(3) by blast
      thus ?thesis using True by (simp add: \<Delta>1_def)
    qed
  next
    case False thus ?thesis using *(4) by (simp add: \<Delta>1_def)
  qed
  have d2: "\<Delta>2 = {c2} \<or> \<Delta>2 \<in> FG w c2"
  proof (cases "x \<in> \<Gamma>2")
    case True
    show ?thesis
    proof (cases "\<Gamma>2 = {c2}")
      case True
      hence "x = c2" using \<open>x \<in> \<Gamma>2\<close> by simp
      hence "\<Delta>2 = H" using True by (simp add: \<Delta>2_def)
      thus ?thesis using Cj.prems(3) \<open>x = c2\<close> by simp
    next
      case False
      hence "\<Gamma>2 \<in> FG w c2" using *(5) by blast
      hence "(\<Gamma>2 - {x}) \<union> H \<in> FG w c2" using Cj.IH(2) True Cj.prems(3) by blast
      thus ?thesis using True by (simp add: \<Delta>2_def)
    qed
  next
    case False thus ?thesis using *(5) by (simp add: \<Delta>2_def)
  qed
  have "(\<Gamma> - {x}) \<union> H = \<Delta>1 \<union> \<Delta>2" using Cj.prems(2) *(3) by (auto simp: \<Delta>1_def \<Delta>2_def)
  thus ?case using *(1,2) d1 d2 by auto
qed

text \<open>Replaceability: a ground of c that is not a proper constituent of c can be
  replaced by any truth, at any world where the modified grounds are true.\<close>
lemma FG_repl:
  "\<Gamma> \<in> FG v c \<Longrightarrow> x \<in> \<Gamma> \<Longrightarrow> x \<notin> psub c \<Longrightarrow> \<forall>y\<in>insert b (\<Gamma> - {x}). Vw w y
     \<Longrightarrow> insert b (\<Gamma> - {x}) \<in> FG w c"
proof (induction c arbitrary: \<Gamma>)
  case (At n) thus ?case by simp
next
  case Ev thus ?case by auto
next
  case (Cj c1 c2)
  obtain \<Gamma>1 \<Gamma>2 where *: "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {c1} \<or> \<Gamma>1 \<in> FG v c1" "\<Gamma>2 = {c2} \<or> \<Gamma>2 \<in> FG v c2"
    using Cj.prems(1) by auto
  have xn: "x \<noteq> c1" "x \<noteq> c2" "x \<notin> psub c1" "x \<notin> psub c2" using Cj.prems(3) by auto
  define \<Delta>1 where "\<Delta>1 = (if x \<in> \<Gamma>1 then insert b (\<Gamma>1 - {x}) else \<Gamma>1)"
  define \<Delta>2 where "\<Delta>2 = (if x \<in> \<Gamma>2 then insert b (\<Gamma>2 - {x}) else \<Gamma>2)"
  have s1: "\<Delta>1 \<subseteq> insert b (\<Gamma> - {x})" using *(1) by (auto simp: \<Delta>1_def)
  have s2: "\<Delta>2 \<subseteq> insert b (\<Gamma> - {x})" using *(1) by (auto simp: \<Delta>2_def)
  have t1: "\<forall>y\<in>\<Delta>1. Vw w y" using s1 Cj.prems(4) by blast
  have t2: "\<forall>y\<in>\<Delta>2. Vw w y" using s2 Cj.prems(4) by blast
  have d1: "\<Delta>1 = {c1} \<or> \<Delta>1 \<in> FG w c1"
  proof (cases "x \<in> \<Gamma>1")
    case True
    hence g: "\<Gamma>1 \<in> FG v c1" using *(2) xn(1) by auto
    have "\<forall>y\<in>insert b (\<Gamma>1 - {x}). Vw w y" using t1 True by (simp add: \<Delta>1_def)
    hence "insert b (\<Gamma>1 - {x}) \<in> FG w c1" using Cj.IH(1)[OF g True xn(3)] by blast
    thus ?thesis using True by (simp add: \<Delta>1_def)
  next
    case False
    hence "\<forall>y\<in>\<Gamma>1. Vw w y" using t1 by (simp add: \<Delta>1_def)
    thus ?thesis using *(2) FG_int False by (auto simp: \<Delta>1_def)
  qed
  have d2: "\<Delta>2 = {c2} \<or> \<Delta>2 \<in> FG w c2"
  proof (cases "x \<in> \<Gamma>2")
    case True
    hence g: "\<Gamma>2 \<in> FG v c2" using *(3) xn(2) by auto
    have "\<forall>y\<in>insert b (\<Gamma>2 - {x}). Vw w y" using t2 True by (simp add: \<Delta>2_def)
    hence "insert b (\<Gamma>2 - {x}) \<in> FG w c2" using Cj.IH(2)[OF g True xn(4)] by blast
    thus ?thesis using True by (simp add: \<Delta>2_def)
  next
    case False
    hence "\<forall>y\<in>\<Gamma>2. Vw w y" using t2 by (simp add: \<Delta>2_def)
    thus ?thesis using *(3) FG_int False by (auto simp: \<Delta>2_def)
  qed
  have v1: "Vw w c1" using d1 t1 FG_fact by blast
  have v2: "Vw w c2" using d2 t2 FG_fact by blast
  have "insert b (\<Gamma> - {x}) = \<Delta>1 \<union> \<Delta>2" using Cj.prems(2) *(1) by (auto simp: \<Delta>1_def \<Delta>2_def)
  thus ?case using d1 d2 v1 v2 by auto
qed

interpretation LP: vlean Vw UNIV Cj Ev GP .

lemma LP_FACT: "LP.mFACT" unfolding LP.mFACT_def GP_def using FG_fact by blast
lemma LP_CONJ: "LP.mCONJ"
proof -
  have "{p, r} \<in> FG w (Cj p r)" if "Vw w p" "Vw w r" for w p r
  proof -
    have "{p, r} = {p} \<union> {r}" by auto
    thus ?thesis using that by auto
  qed
  thus ?thesis unfolding LP.mCONJ_def GP_def by blast
qed
lemma LP_EX: "LP.mEX" unfolding LP.mEX_def GP_def by simp
lemma LP_CUT: "LP.mCUT" unfolding LP.mCUT_def GP_def using FG_cut by blast
lemma LP_INT: "LP.mINT" unfolding LP.mINT_def GP_def using FG_int by blast
lemma LP_CL: "LP.mCL" unfolding LP.mCL_def by simp
lemma LP_TRANS: "LP.mTRANS" using LP.cut_trans[OF LP_CUT] .
lemma LP_CONTINGENT: "LP.CONTINGENT"
  unfolding LP.CONTINGENT_def by (rule exI[of _ "At 0"], rule exI[of _ "{}"]) simp

lemma LP_repl:
  assumes "GP UNIV \<Gamma> c" "x \<in> \<Gamma>" "x \<notin> psub c"
  shows "LP.vac \<Gamma> x c"
proof -
  have g: "\<Gamma> \<in> FG UNIV c" using assms(1) unfolding GP_def .
  have "GP w (insert b (\<Gamma> - {x})) c" if tr: "\<forall>y\<in>insert b (\<Gamma> - {x}). Vw w y" for b w
    unfolding GP_def using FG_repl[OF g assms(2,3) tr] .
  thus ?thesis unfolding LP.vac_def using assms(2) by blast
qed

lemma LP_pvac: "x \<notin> psub c \<Longrightarrow> LP.pvac x c"
  unfolding LP.pvac_def using LP_repl by blast

lemma not_psub_self: "c \<notin> psub c" using psub_size by blast
lemma not_psub_both: "\<not> (p \<in> psub c \<and> c \<in> psub p)"
proof
  assume h: "p \<in> psub c \<and> c \<in> psub p"
  have "size p < size c" using h psub_size by blast
  moreover have "size c < size p" using h psub_size by blast
  ultimately show False by simp
qed

lemma LP_PSI: "LP.PSI" unfolding LP.PSI_def using LP_pvac not_psub_self by blast
lemma LP_ONE: "LP.ANTI_ONE"
  unfolding LP.ANTI_ONE_def using LP_pvac not_psub_both by blast

lemma LP_not_ANTI: "\<not> LP.mANTI"
proof -
  have "LP.PGr Ev (Cj Ev (At 0))" "LP.PGr (Cj Ev (At 0)) Ev"
    using LP.circle[OF LP_CONJ LP_EX LP_CL, of "At 0"] by simp_all
  thus ?thesis unfolding LP.mANTI_def by (metis vf.distinct(5))
qed

lemma LP_not_BOTH: "\<not> LP.ANTI_BOTH"
  using LP.both_psi_collapse[OF LP_FACT LP_CONJ LP_EX LP_CL LP_TRANS _ LP_PSI] LP_CONTINGENT
  by blast

lemma LP_up_vac: "LP.vac {Ev, q} Ev (Cj Ev q)"
  using LP.up_vac_cut[OF LP_EX LP_CONJ LP_CUT LP_CL] .

theorem LP_model:
  "LP.mFACT \<and> LP.mCONJ \<and> LP.mEX \<and> LP.mCUT \<and> LP.mINT \<and> LP.mCL \<and> LP.mTRANS \<and> LP.CONTINGENT
   \<and> LP.PSI \<and> LP.ANTI_ONE \<and> \<not> LP.ANTI_BOTH \<and> \<not> LP.mANTI
   \<and> LP.vac {Ev, At 0} Ev (Cj Ev (At 0))"
  using LP_FACT LP_CONJ LP_EX LP_CUT LP_INT LP_CL LP_TRANS LP_CONTINGENT LP_PSI LP_ONE
    LP_not_BOTH LP_not_ANTI LP_up_vac by blast

section \<open>Part 7. Model LQ: everything but Cut, and E does not occur vacuously in E, q < E \<and> q\<close>

text \<open>
  The model LP with one change: every total ground of the one conjunction E \<and> q0
  (q0 = At 0) has E among its members. The partial grounds are those of LP, so partial
  ground stays transitive; Cut fails, because E cannot be cut out of that conjunction's
  grounds. In every total ground of E \<and> q0 that has E as a member, E occurs
  non-vacuously.
\<close>

definition GQ :: "nat set \<Rightarrow> vf set \<Rightarrow> vf \<Rightarrow> bool" where
  "GQ w \<Gamma> c \<longleftrightarrow> \<Gamma> \<in> FG w c \<and> (c = Cj Ev (At 0) \<longrightarrow> Ev \<in> \<Gamma>)"

interpretation LQ: vlean Vw UNIV Cj Ev GQ .

lemma LQ_FACT: "LQ.mFACT" unfolding LQ.mFACT_def GQ_def using FG_fact by blast
lemma LQ_CONJ: "LQ.mCONJ"
proof -
  have "{p, r} \<in> FG w (Cj p r)" if "Vw w p" "Vw w r" for w p r
  proof -
    have "{p, r} = {p} \<union> {r}" by auto
    thus ?thesis using that by auto
  qed
  thus ?thesis unfolding LQ.mCONJ_def GQ_def by auto
qed
lemma LQ_EX: "LQ.mEX" unfolding LQ.mEX_def GQ_def by simp
lemma LQ_INT: "LQ.mINT" unfolding LQ.mINT_def GQ_def using FG_int by blast
lemma LQ_CL: "LQ.mCL" unfolding LQ.mCL_def by simp
lemma LQ_CONTINGENT: "LQ.CONTINGENT"
  unfolding LQ.CONTINGENT_def by (rule exI[of _ "At 0"], rule exI[of _ "{}"]) simp

lemma LQ_PG: "LQ.PGr p c \<longleftrightarrow> LP.PGr p c"
proof
  assume "LQ.PGr p c"
  then obtain \<Gamma> where "p \<in> \<Gamma>" "GQ UNIV \<Gamma> c" unfolding LQ.PGr_def by auto
  hence "p \<in> \<Gamma>" "GP UNIV \<Gamma> c" unfolding GQ_def GP_def by simp_all
  thus "LP.PGr p c" using LP.PGrI by blast
next
  assume "LP.PGr p c"
  then obtain \<Gamma> where G0: "p \<in> \<Gamma>" "GP UNIV \<Gamma> c" unfolding LP.PGr_def by auto
  have G: "p \<in> \<Gamma>" "\<Gamma> \<in> FG UNIV c" using G0 unfolding GP_def by simp_all
  show "LQ.PGr p c"
  proof (cases "c = Cj Ev (At 0)")
    case False
    hence "GQ UNIV \<Gamma> c" unfolding GQ_def using G(2) by simp
    thus ?thesis using LQ.PGrI[OF G(1)] by blast
  next
    case True
    obtain \<Gamma>1 \<Gamma>2 where *: "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2" "\<Gamma>1 = {Ev} \<or> \<Gamma>1 \<in> FG UNIV Ev" "\<Gamma>2 = {At 0}"
      using G(2) True by auto
    have f1: "finite \<Gamma>1" using *(2) by auto
    have a1: "insert Ev \<Gamma>1 \<in> FG UNIV Ev" using f1 Vw_UNIV by simp
    have a2: "insert Ev \<Gamma> = insert Ev \<Gamma>1 \<union> \<Gamma>2" using *(1) by auto
    have "insert Ev \<Gamma>1 \<union> \<Gamma>2 \<in> FG UNIV (Cj Ev (At 0))"
      using FG_CjI[of UNIV Ev "At 0" "insert Ev \<Gamma>1" \<Gamma>2] a1 *(3) by simp
    hence "insert Ev \<Gamma> \<in> FG UNIV (Cj Ev (At 0))" using a2 by simp
    hence "GQ UNIV (insert Ev \<Gamma>) c" unfolding GQ_def using True by simp
    moreover have "p \<in> insert Ev \<Gamma>" using G(1) by simp
    ultimately show ?thesis using LQ.PGrI by blast
  qed
qed

lemma LQ_TRANS: "LQ.mTRANS"
  unfolding LQ.mTRANS_def LQ_PG using LP_TRANS unfolding LP.mTRANS_def .

lemma LQ_repl:
  assumes "GQ UNIV \<Gamma> c" "x \<in> \<Gamma>" "x \<notin> psub c"
  shows "LQ.vac \<Gamma> x c"
proof -
  have g: "\<Gamma> \<in> FG UNIV c" using assms(1) unfolding GQ_def by blast
  have "GQ w (insert b (\<Gamma> - {x})) c" if tr: "\<forall>y\<in>insert b (\<Gamma> - {x}). Vw w y" for b w
  proof -
    have 1: "insert b (\<Gamma> - {x}) \<in> FG w c" using FG_repl[OF g assms(2,3) tr] .
    have "Ev \<in> insert b (\<Gamma> - {x})" if c: "c = Cj Ev (At 0)"
    proof -
      have "Ev \<in> \<Gamma>" using assms(1) c unfolding GQ_def by blast
      moreover have "x \<noteq> Ev" using assms(3) c by auto
      ultimately show ?thesis by blast
    qed
    thus ?thesis unfolding GQ_def using 1 by blast
  qed
  thus ?thesis unfolding LQ.vac_def using assms(2) by blast
qed

lemma LQ_pvac: "x \<notin> psub c \<Longrightarrow> LQ.pvac x c"
  unfolding LQ.pvac_def using LQ_repl by blast

lemma LQ_PSI: "LQ.PSI" unfolding LQ.PSI_def using LQ_pvac not_psub_self by blast
lemma LQ_ONE: "LQ.ANTI_ONE"
  unfolding LQ.ANTI_ONE_def using LQ_pvac not_psub_both by blast

lemma LQ_base: "GQ UNIV {Ev, At 0} (Cj Ev (At 0))"
  using LQ_CONJ Vw_UNIV unfolding LQ.mCONJ_def by blast

text \<open>E is non-vacuous in every total ground of E \<and> q0 of which it is a member: put the
  atom At 1 in its place at the actual world.\<close>
lemma LQ_up_nonvac:
  assumes "GQ UNIV \<Gamma> (Cj Ev (At 0))" "Ev \<in> \<Gamma>"
  shows "\<not> LQ.vac \<Gamma> Ev (Cj Ev (At 0))"
proof
  assume v: "LQ.vac \<Gamma> Ev (Cj Ev (At 0))"
  have "\<forall>y\<in>insert (At 1) (\<Gamma> - {Ev}). Vw UNIV y" using Vw_UNIV by blast
  hence "GQ UNIV (insert (At 1) (\<Gamma> - {Ev})) (Cj Ev (At 0))" using v unfolding LQ.vac_def by blast
  hence "Ev \<in> insert (At 1) (\<Gamma> - {Ev})" unfolding GQ_def by blast
  thus False by simp
qed

lemma LQ_not_CUT: "\<not> LQ.mCUT"
proof
  assume c: "LQ.mCUT"
  have "LQ.vac {Ev, At 0} Ev (Cj Ev (At 0))" using LQ.up_vac_cut[OF LQ_EX LQ_CONJ c LQ_CL] .
  thus False using LQ_up_nonvac[OF LQ_base] by simp
qed

lemma LQ_not_pvac: "\<not> LQ.pvac Ev (Cj Ev (At 0))"
  unfolding LQ.pvac_def using LQ_base LQ_up_nonvac by blast

lemma LQ_not_BOTH: "\<not> LQ.ANTI_BOTH"
proof
  assume b: "LQ.ANTI_BOTH"
  have "Vw UNIV (At 0)" by simp
  moreover have "Cj Ev (At 0) \<noteq> Ev" by simp
  ultimately have "LQ.pvac Ev (Cj Ev (At 0))"
    using LQ.both_requires_up[OF b LQ_CONJ LQ_EX LQ_CL] by blast
  thus False using LQ_not_pvac by blast
qed

lemma LQ_not_ANTI: "\<not> LQ.mANTI" using LQ_not_BOTH LQ.readings_order(1) by blast

theorem LQ_model:
  "LQ.mFACT \<and> LQ.mCONJ \<and> LQ.mEX \<and> LQ.mINT \<and> LQ.mCL \<and> LQ.mTRANS \<and> LQ.CONTINGENT
   \<and> LQ.PSI \<and> LQ.ANTI_ONE \<and> \<not> LQ.mCUT \<and> \<not> LQ.ANTI_BOTH \<and> \<not> LQ.mANTI
   \<and> \<not> LQ.vac {Ev, At 0} Ev (Cj Ev (At 0))
   \<and> (\<forall>\<Gamma>. GQ UNIV \<Gamma> (Cj Ev (At 0)) \<and> Ev \<in> \<Gamma> \<longrightarrow> \<not> LQ.vac \<Gamma> Ev (Cj Ev (At 0)))"
  using LQ_FACT LQ_CONJ LQ_EX LQ_INT LQ_CL LQ_TRANS LQ_CONTINGENT LQ_PSI LQ_ONE LQ_not_CUT
    LQ_not_BOTH LQ_not_ANTI LQ_up_nonvac LQ_base by blast

section \<open>Part 8. Model LR: ANTI_BOTH with Cut and a contingent truth, at the price of PSI\<close>

text \<open>
  Two worlds, four propositions (pairs of truth values), conjunction pointwise, E the
  pair (True, True). A non-empty set of truths grounds c when c is E or c is a member.
  Conjunction is not structured here: E \<and> q is q. The model shows that ANTI_BOTH with
  Cut does not by itself exclude contingent truths (both_chain leaves room for a chain
  of truths), and both_psi_collapse shows that PSI has to fail in any such model.
\<close>

definition VR :: "bool \<Rightarrow> bool \<times> bool \<Rightarrow> bool" where "VR w p = (if w then fst p else snd p)"
definition cjR :: "bool \<times> bool \<Rightarrow> bool \<times> bool \<Rightarrow> bool \<times> bool" where
  "cjR p r = (fst p \<and> fst r, snd p \<and> snd r)"
definition ER :: "bool \<times> bool" where "ER = (True, True)"
definition GR :: "bool \<Rightarrow> (bool \<times> bool) set \<Rightarrow> bool \<times> bool \<Rightarrow> bool" where
  "GR w \<Gamma> c \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> (\<forall>x\<in>\<Gamma>. VR w x) \<and> VR w c \<and> (c = ER \<or> c \<in> \<Gamma>)"

interpretation LR: vlean VR True cjR ER GR .

lemma LR_FACT: "LR.mFACT" unfolding LR.mFACT_def GR_def by blast
lemma LR_CONJ: "LR.mCONJ"
  unfolding LR.mCONJ_def unfolding GR_def VR_def cjR_def ER_def by (auto simp: prod_eq_iff)
lemma LR_EX: "LR.mEX" unfolding LR.mEX_def unfolding GR_def VR_def ER_def by simp
lemma LR_CUT: "LR.mCUT" unfolding LR.mCUT_def GR_def by blast
lemma LR_INT: "LR.mINT" unfolding LR.mINT_def unfolding GR_def VR_def ER_def by auto
lemma LR_CL: "LR.mCL" unfolding LR.mCL_def unfolding VR_def cjR_def ER_def by simp
lemma LR_TRANS: "LR.mTRANS" using LR.cut_trans[OF LR_CUT] .
lemma LR_AMALG: "LR.mAMALG"
proof -
  have "GR w (\<Union>F) c" if ne: "F \<noteq> {}" and al: "\<forall>\<Gamma>\<in>F. GR w \<Gamma> c" for w F c
  proof -
    obtain \<Gamma> where g: "\<Gamma> \<in> F" using ne by auto
    have 1: "\<Gamma> \<noteq> {}" "VR w c" "c = ER \<or> c \<in> \<Gamma>" using al g unfolding GR_def by simp_all
    have 2: "\<Union>F \<noteq> {}" using g 1(1) by auto
    have 3: "\<forall>x\<in>\<Union>F. VR w x" using al unfolding GR_def by auto
    have 4: "c = ER \<or> c \<in> \<Union>F" using g 1(3) by auto
    show ?thesis unfolding GR_def using 2 3 1(2) 4 by simp
  qed
  thus ?thesis unfolding LR.mAMALG_def by simp
qed
lemma LR_CONTINGENT: "LR.CONTINGENT"
  unfolding LR.CONTINGENT_def
  by (rule exI[of _ "(True, False)"], rule exI[of _ False]) (simp add: VR_def)

lemma LR_pvac: assumes "p \<noteq> c" shows "LR.pvac p c"
proof -
  have "GR w (insert b (\<Gamma> - {p})) c"
    if g: "GR True \<Gamma> c" and tr: "\<forall>y\<in>insert b (\<Gamma> - {p}). VR w y" for \<Gamma> b w
  proof (cases "c = ER")
    case True thus ?thesis using tr unfolding GR_def VR_def ER_def by simp
  next
    case False
    hence "c \<in> \<Gamma> - {p}" using g assms unfolding GR_def by blast
    thus ?thesis using tr unfolding GR_def by blast
  qed
  thus ?thesis unfolding LR.pvac_def LR.vac_def by blast
qed

lemma LR_BOTH: "LR.ANTI_BOTH" unfolding LR.ANTI_BOTH_def using LR_pvac by metis

lemma LR_not_ANTI: "\<not> LR.mANTI"
proof -
  have "VR True (True, False)" by (simp add: VR_def)
  hence "LR.PGr ER (cjR ER (True, False))" "LR.PGr (cjR ER (True, False)) ER"
    using LR.circle[OF LR_CONJ LR_EX LR_CL] by blast+
  moreover have "cjR ER (True, False) \<noteq> ER" by (simp add: cjR_def ER_def)
  ultimately show ?thesis unfolding LR.mANTI_def by metis
qed

lemma LR_not_PSI: "\<not> LR.PSI"
  using LR.both_psi_collapse[OF LR_FACT LR_CONJ LR_EX LR_CL LR_TRANS LR_BOTH] LR_CONTINGENT
  by blast

theorem LR_model:
  "LR.mFACT \<and> LR.mCONJ \<and> LR.mEX \<and> LR.mCUT \<and> LR.mAMALG \<and> LR.mINT \<and> LR.mCL \<and> LR.mTRANS
   \<and> LR.CONTINGENT \<and> LR.ANTI_BOTH \<and> \<not> LR.PSI \<and> \<not> LR.mANTI
   \<and> cjR ER (True, False) = (True, False)"
  using LR_FACT LR_CONJ LR_EX LR_CUT LR_AMALG LR_INT LR_CL LR_TRANS LR_CONTINGENT LR_BOTH
    LR_not_PSI LR_not_ANTI by (simp add: cjR_def ER_def)

section \<open>Part 9. Model LT: the premises of both_psi_collapse are jointly satisfiable\<close>

text \<open>
  One world and two propositions, the truth values; E is the one truth. Every premise of
  both_psi_collapse holds, unrestricted antisymmetry included, and there is no
  contingent truth. So that theorem is not true for the empty reason that its premises
  contradict one another.
\<close>

definition GT :: "unit \<Rightarrow> bool set \<Rightarrow> bool \<Rightarrow> bool" where
  "GT w \<Gamma> c \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> (\<forall>x\<in>\<Gamma>. x) \<and> c"

interpretation LT: vlean "\<lambda>(w::unit) (p::bool). p" "()" "(\<and>)" True GT .

lemma LT_single: assumes "GT w \<Gamma> c" shows "\<Gamma> = {True}" "c"
  using assms unfolding GT_def by auto

lemma LT_PG: "LT.PGr p c \<longleftrightarrow> p \<and> c"
proof
  assume "LT.PGr p c"
  then obtain \<Gamma> where "p \<in> \<Gamma>" "GT () \<Gamma> c" unfolding LT.PGr_def by auto
  thus "p \<and> c" using LT_single by blast
next
  assume "p \<and> c"
  hence "p \<in> {True}" "GT () {True} c" unfolding GT_def by simp_all
  thus "LT.PGr p c" using LT.PGrI by blast
qed

lemma LT_FACT: "LT.mFACT" unfolding LT.mFACT_def unfolding GT_def by blast
lemma LT_CONJ: "LT.mCONJ" unfolding LT.mCONJ_def unfolding GT_def by simp
lemma LT_EX: "LT.mEX" unfolding LT.mEX_def unfolding GT_def by simp
lemma LT_CL: "LT.mCL" unfolding LT.mCL_def by simp
lemma LT_TRANS: "LT.mTRANS" unfolding LT.mTRANS_def LT_PG by blast
lemma LT_ANTI: "LT.mANTI" unfolding LT.mANTI_def LT_PG by blast
lemma LT_BOTH: "LT.ANTI_BOTH" using LT.readings_order(1)[OF LT_ANTI] .
lemma LT_PSI: "LT.PSI"
proof -
  have "LT.vac \<Gamma> c c" if g: "GT () \<Gamma> c" for \<Gamma> c
  proof -
    have s: "\<Gamma> = {True}" "c" using LT_single[OF g] .
    have "GT w (insert b (\<Gamma> - {c})) c" if "\<forall>y\<in>insert b (\<Gamma> - {c}). y" for b w
      unfolding GT_def using that s by simp
    thus ?thesis unfolding LT.vac_def using s by simp
  qed
  thus ?thesis unfolding LT.PSI_def LT.pvac_def by blast
qed
lemma LT_not_CONTINGENT: "\<not> LT.CONTINGENT" unfolding LT.CONTINGENT_def by simp

theorem LT_model:
  "LT.mFACT \<and> LT.mCONJ \<and> LT.mEX \<and> LT.mCL \<and> LT.mTRANS \<and> LT.ANTI_BOTH \<and> LT.PSI
   \<and> LT.mANTI \<and> \<not> LT.CONTINGENT"
  using LT_FACT LT_CONJ LT_EX LT_CL LT_TRANS LT_BOTH LT_PSI LT_ANTI LT_not_CONTINGENT by blast

end
