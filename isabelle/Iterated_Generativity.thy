theory Iterated_Generativity
  imports Iterated_Cycle_Models "HOL.Rat"
begin

text \<open>
  After Bevan 2022 (JPL 52: 609-641) and Berker 2018 (Nous 53(4)): findings F30 and F31, registry
  0.12.1-draft, decision D33; F31 with fewer premises since 0.12.2-draft (D34). ITER_GEN and ITER_GENP are the proposed entries ITER.GEN and
  ITER.GEN.PART, not adopted; ITER_SUP and ITER_INT are used here only.
  Every principle is a hypothesis; there are no axioms. Pages of Berker 2018 are those of the
  author's version in the DASH repository.
\<close>

section \<open>Bevan's three rules, sect. 4.2, pp. 630-631\<close>

text \<open>Superinternality: \<Delta> < \<phi> / \<Delta> < (\<Delta> < \<phi>). Internality: \<Delta> < \<phi> / \<Delta>, \<phi> < (\<Delta> < \<phi>).
  Generativity: \<Delta> < \<phi> / \<Delta>, (\<Delta> < \<phi>) < \<phi>. GENP keeps only that \<Delta> < \<phi> partly grounds \<phi>.\<close>
definition ITER_SUP :: bool where
  "ITER_SUP \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> G (sat f) (grd f q))"
definition ITER_INT :: bool where
  "ITER_INT \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> G (insert q (sat f)) (grd f q))"
definition ITER_GEN :: bool where
  "ITER_GEN \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> G (insert (grd f q) (sat f)) q)"
definition ITER_GENP :: bool where
  "ITER_GENP \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> PG (grd f q) q)"

lemma bevan_order:
  "ITER_SUP \<Longrightarrow> ITER_GG" "ITER_INT \<Longrightarrow> ITER_GGP" "ITER_GEN \<Longrightarrow> ITER_GENP"
  unfolding ITER_SUP_def ITER_GG_def ITER_INT_def ITER_GGP_def ITER_GEN_def ITER_GENP_def PG_def
  using G_PPG by blast+

text \<open>p. 630: Internality and Cut give Superinternality.\<close>
lemma bevan_INT_SUP:
  assumes "ITER_INT" "TRANS_CUT" "IRR_F" shows "ITER_SUP"
  unfolding ITER_SUP_def
proof (intro allI impI)
  fix f q assume g: "G (sat f) q"
  have i: "G (insert q (sat f)) (grd f q)" using assms(1) g unfolding ITER_INT_def by blast
  have cut: "\<And>\<Gamma> \<Delta> H q. G \<Gamma> q \<Longrightarrow> \<Delta> \<subseteq> \<Gamma> \<Longrightarrow> (\<forall>p\<in>\<Delta>. G (H p) p)
      \<Longrightarrow> G ((\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p)) q"
    using assms(2) unfolding TRANS_CUT_def by blast
  have "G ((insert q (sat f) - {q}) \<union> (\<Union>p\<in>{q}. (\<lambda>_. sat f) p)) (grd f q)"
    using cut[OF i, of "{q}" "\<lambda>_. sat f"] g by simp
  moreover have "(insert q (sat f) - {q}) \<union> sat f = sat f" by auto
  ultimately show "G (sat f) (grd f q)" by simp
qed

text \<open>p. 631: Internality, Generativity and Irreflexivity are inconsistent once anything is
  grounded. Partial forms suffice.\<close>
theorem bevan_falsum:
  assumes "ITER_GGP" "ITER_GENP" "TRANS_P" "IRR_F" and g: "G (sat f) q"
  shows False
proof -
  have "PG q (grd f q)" using assms(1) g PPG_PG unfolding ITER_GGP_def by blast
  moreover have "PG (grd f q) q" using assms(2) g unfolding ITER_GENP_def by blast
  ultimately show False using assms(3) IRR_F_PG[OF assms(4)] unfolding TRANS_P_def by blast
qed

section \<open>Generativity and unrestricted Amalgamation\<close>

text \<open>For one q: if every ground proposition with groundee q partly grounds q, then q has no
  ground. The union U of all grounds of q grounds q; so U < q belongs to U; by GG U < q partly
  grounds itself. Transitivity, Strong Subsumption, FACT and ITER.T are not used.\<close>
theorem no_greatest_ground:
  assumes c3: "C3s" and cl: "CL_PROP" and gg: "ITER_GG" and am: "AMALG_INF" and irr: "IRR_F"
    and all: "\<And>f. G (sat f) q \<Longrightarrow> PG (grd f q) q"
  shows "\<not> G \<Gamma> q"
proof
  assume g: "G \<Gamma> q"
  let ?U = "\<Union>{\<Delta>. G \<Delta> q}"
  have ne: "{\<Delta>. G \<Delta> q} \<noteq> {}" using g by blast
  have u: "G ?U q"
    by (rule am[unfolded AMALG_INF_def, rule_format, of "{\<Delta>. G \<Delta> q}" q]) (use ne in simp)
  obtain f where f: "sat f = ?U" using C3s_sat[OF c3 cl] by blast
  have "PG (grd f q) q" by (rule all) (simp only: f u)
  then obtain \<Theta> where "grd f q \<in> \<Theta>" "G \<Theta> q" unfolding PG_def by blast
  hence m: "grd f q \<in> sat f" unfolding f by (intro UnionI[of \<Theta>]) simp_all
  have "G (sat f) q" by (simp only: f u)
  hence "PPG (sat f) (grd f q)" using gg unfolding ITER_GG_def by blast
  hence "PG (grd f q) (grd f q)" using m by (rule PPG_PG)
  thus False using IRR_F_PG[OF irr] by blast
qed

corollary generativity_AMALG_INF_refuted:
  assumes "C3s" "CL_PROP" "ITER_GG" "ITER_GENP" "AMALG_INF" "IRR_F" "N1"
  shows False
  using no_greatest_ground[OF assms(1-3,5,6)] assms(4,7) unfolding ITER_GENP_def N1_def by blast

section \<open>Berker's "something grounds something", p. 11\<close>

text \<open>GG gives the ground proposition of a grounding fact a ground, and grounds ground only truths,
  so with FACT it is true. This is the clause of ITER.T.IN for grd; its clause for pgd does not
  follow from GG and FACT here and is not used below.\<close>
lemma GG_FACT_true:
  assumes "ITER_GG" "FACT" "G (sat f) q" shows "T (grd f q)"
  using assms unfolding ITER_GG_def PPG_def FACT_def by blast

text \<open>e stands for [Something grounds something]. The premise, that every true [x grounds q] grounds
  e, generalizes three particular facts that Berker asserts (H1 to H3, p. 11): H2 and H3 are
  instances of it. He states no general rule. u x presents {x}. e grounds nothing on its own if
  GG holds. Full ground inside; no Strong Subsumption, no Amalgamation, no assumption on how the
  two quantifiers are nested.\<close>
lemma berker_core_truth:
  assumes gg: "ITER_GG" and tr: "TRANS_P" and irr: "IRR_F"
    and tg: "\<And>f q. G (sat f) q \<Longrightarrow> T (grd f q)"
    and u: "\<And>p. sat (u p) = {p}"
    and h: "\<And>x q. T (grd (u x) q) \<Longrightarrow> PG (grd (u x) q) e"
  shows "\<not> G {e} c"
proof
  assume g: "G {e} c"
  hence gs: "G (sat (u e)) c" using u by simp
  hence "PG (grd (u e) c) e" by (intro h tg)
  moreover have "PG e (grd (u e) c)" using gg gs u PPG_PG unfolding ITER_GG_def by blast
  ultimately show False using tr IRR_F_PG[OF irr] unfolding TRANS_P_def by blast
qed

theorem berker_core:
  assumes "ITER_GG" "ITER_T_IN" "TRANS_P" "IRR_F"
    and "\<And>p. sat (u p) = {p}"
    and "\<And>x q. T (grd (u x) q) \<Longrightarrow> PG (grd (u x) q) e"
  shows "\<not> G {e} c"
  by (rule berker_core_truth[OF assms(1,3,4) _ assms(5,6)])
    (use assms(2) in \<open>unfold ITER_T_IN_def, blast\<close>)

text \<open>Variant: FACT in place of ITER.T.IN.\<close>
theorem berker_core_FACT:
  assumes "ITER_GG" "FACT" "TRANS_P" "IRR_F"
    and "\<And>p. sat (u p) = {p}"
    and "\<And>x q. T (grd (u x) q) \<Longrightarrow> PG (grd (u x) q) e"
  shows "\<not> G {e} c"
  by (rule berker_core_truth[OF assms(1,3,4) GG_FACT_true[OF assms(1,2)] assms(5,6)])

text \<open>p. 6 accepts that a truth grounds its disjunction with anything. That gives a cycle.\<close>
theorem berker_disjunction:
  assumes "ITER_GG" "FACT" "TRANS_P" "IRR_F" "DISJ_ONE" "CL_PROP"
    and u: "\<And>p. sat (u p) = {p}"
    and h: "\<And>x q. T (grd (u x) q) \<Longrightarrow> G {grd (u x) q} e"
  shows False
proof -
  have hp: "T (grd (u x) q) \<Longrightarrow> PG (grd (u x) q) e" for x q using h unfolding PG_def by blast
  obtain a where a: "T a" using CL_two[OF assms(6)] by blast
  have "G (sat (u a)) (disj a a)" using assms(5) a u unfolding DISJ_ONE_def by simp
  hence "T (grd (u a) (disj a a))" by (rule GG_FACT_true[OF assms(1,2)])
  hence "T e" using h assms(2) unfolding FACT_def by blast
  hence "G {e} (disj e a)" using assms(5) unfolding DISJ_ONE_def by blast
  thus False using berker_core_FACT[OF assms(1-4) u hp] by blast
qed

text \<open>With the reading \<exists>q\<exists>x(x < q) no connective is needed. D q = exq (d q) is \<exists>x(x < q) and
  S = exq s is \<exists>q\<exists>x(x < q). Compare something_is_grounded (F29 (d)), which has the same
  principles and Strong Subsumption, and partial ground inside.\<close>
theorem berker_nested:
  assumes "ITER_GG" "FACT" "TRANS_P" "IRR_F"
    and u: "\<And>p. sat (u p) = {p}" and n: "G {a} r"
    and d: "\<And>q. app (d q) = (\<lambda>x. grd (u x) q)" and s: "app s = (\<lambda>q. exq (d q))"
    and exd: "\<And>q x. T (app (d q) x) \<Longrightarrow> G {app (d q) x} (exq (d q))"
    and exs: "\<And>q. T (app s q) \<Longrightarrow> G {app s q} (exq s)"
  shows False
proof -
  let ?S = "exq s"
  have up: "G {grd (u x) q} (exq (d q)) \<and> G {exq (d q)} ?S" if g: "G {x} q" for x q
  proof -
    have "G (sat (u x)) q" using g u by simp
    hence "T (grd (u x) q)" by (rule GG_FACT_true[OF assms(1,2)])
    hence "T (app (d q) x)" using d[of q] by simp
    hence 1: "G {app (d q) x} (exq (d q))" by (rule exd)
    hence "T (app s q)" using assms(2) s unfolding FACT_def by simp
    hence "G {app s q} ?S" by (rule exs)
    thus ?thesis using 1 d[of q] s by simp
  qed
  let ?i = "exq (d ?S)"
  have "G {exq (d r)} ?S" using up[OF n] by blast
  hence i: "G {?i} ?S" using up by blast
  hence "PG (grd (u ?i) ?S) ?i" using up unfolding PG_def by blast
  moreover have "G (sat (u ?i)) ?S" using i u by simp
  hence "PG ?i (grd (u ?i) ?S)" using assms(1) u PPG_PG unfolding ITER_GG_def by blast
  ultimately show False using assms(3) IRR_F_PG[OF assms(4)] unfolding TRANS_P_def by blast
qed

section \<open>GG is what does it: a model without it\<close>

text \<open>In MNG (drop_GG in Iterated_Cycle_Models) every ground proposition has rank 0. Berker's
  premise holds there, with DISJ.ONE, CONJ.BIN, Strong Subsumption and AMALG.INF. MLI has all
  the other premises and GG, so there no e does what [Something grounds something] should.\<close>
theorem berker_without_GG:
  "MNG.ITER_T \<and> MLI.C3s \<and> MLI.CL_PROP \<and> MLI.FACT False \<and> MLI.DISJ_ONE False \<and> MLI.TRANS_P False
   \<and> MLI.IRR_F False \<and> MNG.ITER_SS \<and> MLI.AMALG_INF False \<and> \<not> MNG.ITER_GG
   \<and> (\<exists>e. \<forall>f q. fst (grG f q) \<longrightarrow> GI False {grG f q} e)"
proof (intro conjI)
  show "\<exists>e. \<forall>f q. fst (grG f q) \<longrightarrow> GI False {grG f q} e"
    by (rule exI[of _ "(True, 1)"]) (simp add: GI_single grG_def)
qed (use drop_GG MLI_intro(2)[of False] in blast)+

section \<open>Generativity with finite Amalgamation: model MGR\<close>

text \<open>A proposition is a truth value with a rational rank. \<Gamma> grounds q iff \<Gamma> is finite,
  non-empty and true, q is true, and \<Gamma> ranks below q. A true f < q ranks strictly between
  the highest member of sat f and q, and less than 1 above that member.\<close>
type_synonym pr = "bool \<times> rat"

definition GR :: "pr set \<Rightarrow> pr \<Rightarrow> bool" where
  "GR \<Gamma> q \<longleftrightarrow> finite \<Gamma> \<and> \<Gamma> \<noteq> {} \<and> fst q \<and> (\<forall>p\<in>\<Gamma>. fst p \<and> snd p < snd q)"
definition PR :: "pr set \<Rightarrow> pr \<Rightarrow> bool" where "PR \<Delta> q \<longleftrightarrow> (\<exists>\<Gamma>. GR (\<Gamma> \<union> \<Delta>) q)"
definition satR :: "(pr \<Rightarrow> pr) \<Rightarrow> pr set" where "satR f = {p. fst (f p)}"
definition top :: "pr set \<Rightarrow> rat" where "top S = Max (snd ` S)"
definition grR :: "(pr \<Rightarrow> pr) \<Rightarrow> pr \<Rightarrow> pr" where
  "grR f q = (GR (satR f) q, top (satR f) + min 1 (snd q - top (satR f)) / 2)"
definition pgR :: "(pr \<Rightarrow> pr) \<Rightarrow> pr \<Rightarrow> pr" where "pgR f q = (PR (satR f) q, snd q)"
definition ngR :: "pr \<Rightarrow> pr" where "ngR p = (\<not> fst p, snd p + 1)"
definition cjR :: "pr \<Rightarrow> pr \<Rightarrow> pr" where "cjR p q = (fst p \<and> fst q, max (snd p) (snd q) + 1)"
definition djR :: "pr \<Rightarrow> pr \<Rightarrow> pr" where "djR p q = (fst p \<or> fst q, max (snd p) (snd q) + 1)"
definition trR :: "pr \<Rightarrow> pr" where "trR p = (fst p, snd p + 1)"
definition exR :: "(pr \<Rightarrow> pr) \<Rightarrow> pr" where
  "exR f = ((\<exists>p. fst (f p)), SOME b. \<forall>p. fst (f p) \<longrightarrow> snd (f p) < b)"

interpretation MGR: gsig_iter "fst :: pr \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngR cjR djR trR
  "\<lambda>(f :: pr \<Rightarrow> pr) p. f p" exR "\<lambda>_. (True, 0)" "\<lambda>_. (True, 0)" "\<lambda>_ _ _ p. p" "\<lambda>_. True" GR
  "\<lambda>_. (True, 0)" "(True, 0)" grR pgR .

lemma MGR_sat: "MGR.sat = satR" by (intro ext) (simp add: MGR.sat_def satR_def)
lemma MGR_PPG: "MGR.PPG = PR" by (intro ext) (simp add: MGR.PPG_def PR_def)
lemma GR_PR: "GR \<Delta> q \<Longrightarrow> \<Gamma> \<subseteq> \<Delta> \<Longrightarrow> PR \<Gamma> q"
  unfolding PR_def by (rule exI[of _ \<Delta>]) (simp add: Un_absorb2)
lemma GR_single: "GR {p} q \<longleftrightarrow> fst p \<and> fst q \<and> snd p < snd q" unfolding GR_def by auto

lemma top_bounds:
  assumes g: "GR S q" shows "top S < snd q" "p \<in> S \<Longrightarrow> snd p \<le> top S"
proof -
  have f: "finite (snd ` S)" "snd ` S \<noteq> {}" using g unfolding GR_def by auto
  have "top S \<in> snd ` S" unfolding top_def using f by (rule Max_in)
  thus "top S < snd q" using g unfolding GR_def by auto
  show "p \<in> S \<Longrightarrow> snd p \<le> top S" unfolding top_def using f(1) by (intro Max_ge) auto
qed

lemma grR_rank:
  assumes g: "GR (satR f) q"
  shows "fst (grR f q)" "snd (grR f q) < snd q" "top (satR f) < snd (grR f q)"
    "snd (grR f q) < top (satR f) + 1"
  using g top_bounds(1)[OF g] unfolding grR_def by (auto simp: min_def field_simps)

lemma MGR_PG: "MGR.PG p q \<longleftrightarrow> fst p \<and> fst q \<and> snd p < snd q"
proof
  assume "MGR.PG p q" thus "fst p \<and> fst q \<and> snd p < snd q"
    unfolding MGR.PG_def GR_def by blast
next
  assume "fst p \<and> fst q \<and> snd p < snd q"
  hence "p \<in> {p} \<and> GR {p} q" by (simp add: GR_single)
  thus "MGR.PG p q" unfolding MGR.PG_def by (rule exI)
qed

theorem MGR_package:
  "MGR.C3s \<and> MGR.CL_PROP \<and> MGR.FACT \<and> MGR.IRR_F \<and> MGR.ASYM_P \<and> MGR.TRANS_P \<and> MGR.AMALG_FIN
   \<and> MGR.ITER_T \<and> MGR.ITER_SS \<and> MGR.ITER_GG \<and> MGR.GG_full \<and> MGR.ITER_EXT \<and> MGR.ITER_EX
   \<and> (\<forall>f q. GR (MGR.sat f) q \<longrightarrow> GR (insert (grR f q) (MGR.sat f)) q)
   \<and> MGR.CONJ_BIN \<and> MGR.DISJ_ONE \<and> MGR.DISJ_BOTH \<and> MGR.TR_FULL \<and> MGR.EMPTY_NONE
   \<and> MGR.N1 \<and> MGR.N2 \<and> MGR.N5_chain \<and> \<not> MGR.AMALG_INF"
proof (intro conjI)
  show "MGR.C3s" unfolding MGR.C3s_def by auto
  show "MGR.CL_PROP" by (simp add: MGR.CL_PROP_def ngR_def cjR_def djR_def)
  show "MGR.FACT" unfolding MGR.FACT_def GR_def by blast
  show "MGR.IRR_F" unfolding MGR.IRR_F_def GR_def by blast
  show "MGR.ASYM_P" unfolding MGR.ASYM_P_def MGR_PG by auto
  show "MGR.TRANS_P" unfolding MGR.TRANS_P_def MGR_PG by auto
  show "MGR.AMALG_FIN" unfolding MGR.AMALG_FIN_def GR_def by blast
  show "MGR.ITER_T" unfolding MGR.ITER_T_def MGR_sat MGR_PPG by (simp add: grR_def pgR_def)
  show "MGR.ITER_SS" unfolding MGR.ITER_SS_def MGR_sat
  proof (intro allI impI, elim conjE)
    fix f g q assume a: "GR (satR f) q" "satR g \<subseteq> satR f"
    show "GR {grR f q} (pgR g q)"
      using grR_rank[OF a(1)] GR_PR[OF a] unfolding GR_single by (simp add: pgR_def)
  qed
  have full: "GR (satR f) (grR f q)" if g: "GR (satR f) q" for f q
  proof -
    have "fst p \<and> snd p < snd (grR f q)" if "p \<in> satR f" for p
      using top_bounds(2)[OF g that] grR_rank(3)[OF g] g that unfolding GR_def by fastforce
    thus ?thesis using g grR_rank(1)[OF g] unfolding GR_def by blast
  qed
  show "MGR.GG_full" unfolding MGR.GG_full_def MGR_sat using full by blast
  show "MGR.ITER_GG" unfolding MGR.ITER_GG_def MGR_sat MGR_PPG using full GR_PR by blast
  show "MGR.ITER_EXT" unfolding MGR.ITER_EXT_def MGR_sat by (simp add: grR_def pgR_def)
  show "MGR.ITER_EX" unfolding MGR.ITER_EX_def
  proof (intro allI impI, elim conjE)
    fix k h a assume h: "h = grR k" and t: "fst (h a)"
    have b: "\<forall>p. fst (h p) \<longrightarrow> snd (h p) < top (satR k) + 1"
      using grR_rank(4) unfolding h by (simp add: grR_def)
    have "\<forall>p. fst (h p) \<longrightarrow> snd (h p) < snd (exR h)"
      unfolding exR_def snd_conv by (rule someI[of _ "top (satR k) + 1"]) (rule b)
    hence "snd (h a) < snd (exR h)" using t by blast
    moreover have "fst (exR h)" unfolding exR_def fst_conv using t by (rule exI)
    ultimately show "GR {h a} (exR h)" using t unfolding GR_single by blast
  qed
  show "\<forall>f q. GR (MGR.sat f) q \<longrightarrow> GR (insert (grR f q) (MGR.sat f)) q"
    unfolding MGR_sat using grR_rank(1,2) unfolding GR_def by blast
  show "MGR.CONJ_BIN" by (auto simp: MGR.CONJ_BIN_def GR_def cjR_def)
  show "MGR.DISJ_ONE" by (auto simp: MGR.DISJ_ONE_def GR_def djR_def)
  show "MGR.DISJ_BOTH" by (auto simp: MGR.DISJ_BOTH_def GR_def djR_def)
  show "MGR.TR_FULL" by (auto simp: MGR.TR_FULL_def GR_def trR_def)
  show "MGR.EMPTY_NONE" by (auto simp: MGR.EMPTY_NONE_def GR_def)
  have g: "GR {(True, 0)} (True, 1)" by (simp add: GR_single)
  show n1: "MGR.N1" unfolding MGR.N1_def using g by blast
  show "MGR.N2" unfolding MGR.N2_def
    by (intro conjI n1 exI[of _ "(True, 0)"] exI[of _ "(True, 1)"] exI[of _ "(True, 2)"]) simp_all
  show "MGR.N5_chain" unfolding MGR.N5_chain_def
    by (intro exI[of _ "(True, 0)"] exI[of _ "(True, 1)"] exI[of _ "(True, 2)"]
          exI[of _ "(True, 3)"]) (simp add: MGR_PG)
  show "\<not> MGR.AMALG_INF"
  proof
    assume am: "MGR.AMALG_INF"
    let ?F = "range (\<lambda>n :: nat. {(True, - of_nat n) :: pr})"
    have "?F \<noteq> {} \<and> (\<forall>\<Gamma>\<in>?F. GR \<Gamma> (True, 1))"
      by (auto simp: GR_single intro: le_less_trans[of _ 0])
    hence "GR (\<Union>?F) (True, 1)" using am unfolding MGR.AMALG_INF_def by blast
    hence "finite (\<Union>?F)" unfolding GR_def by blast
    moreover have "\<Union>?F = range (\<lambda>n :: nat. (True, - of_nat n) :: pr)" by auto
    moreover have "inj (\<lambda>n :: nat. (True, - of_nat n) :: pr)" by (auto simp: inj_def)
    ultimately show False using finite_imageD by (metis infinite_UNIV_nat)
  qed
qed

end
