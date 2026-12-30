theory Bevan_Complement
  imports Puzzle_Packages
begin

text \<open>
  Proposed family TF (registry 0.11.0-draft, decision D29): truth-functional grounding with a
  complement, after principle (15) of Bevan 2025, "Logical Grounds Reconsidered" (author's
  draft, p. 11). Not adopted; not in scripts/driver.py.

  One new constant. cmp p is what Bevan calls the "compliment" of p, written p': true iff p is
  false, with p'' = p, and distinct from the negation of p (pp. 11-12). The formula layer has
  no constructor for it. Nothing here is an axiom.

  His puzzle and his model are in Bevan_Logical_Grounds.thy, outside the registry's signature.
\<close>

consts cmp :: "prp \<Rightarrow> prp"

text \<open>Bevan's (p)*, p. 11: p itself if p is true, otherwise its complement.\<close>
definition star :: "prp \<Rightarrow> prp" where "star p = (if T p then p else cmp p)"

section \<open>Entries\<close>

text \<open>CMP.T and CMP.INV: the two conditions Bevan puts on the complement (p. 11).\<close>
definition CMP_T :: bool where "CMP_T \<longleftrightarrow> (\<forall>p. T (cmp p) \<longleftrightarrow> \<not> T p)"
definition CMP_INV :: bool where "CMP_INV \<longleftrightarrow> (\<forall>p. cmp (cmp p) = p)"

text \<open>TF.GRD: (15) for the signature's three truth-functional operators.\<close>
definition TF_GRD :: bool where
  "TF_GRD \<longleftrightarrow> (\<forall>p q. G {star p} (star (neg p))
                  \<and> G {star p, star q} (star (conj p q))
                  \<and> G {star p, star q} (star (disj p q)))"

section \<open>What TF.GRD gives\<close>

lemma star_true: "T p \<Longrightarrow> star p = p" by (simp add: star_def)
lemma star_false: "\<not> T p \<Longrightarrow> star p = cmp p" by (simp add: star_def)

text \<open>With factivity, half of CMP.T: the complement of an untruth is true.\<close>
theorem TF_FACT_half: "TF_GRD \<Longrightarrow> FACT \<Longrightarrow> \<not> T p \<Longrightarrow> T (cmp p)"
  unfolding TF_GRD_def FACT_def by (metis star_false insertI1)

theorem TF_CONJ_BIN: "TF_GRD \<Longrightarrow> CL_PROP \<Longrightarrow> CONJ_BIN"
  unfolding TF_GRD_def CL_PROP_def CONJ_BIN_def by (metis star_true)
theorem TF_DISJ_BOTH: "TF_GRD \<Longrightarrow> CL_PROP \<Longrightarrow> DISJ_BOTH"
  unfolding TF_GRD_def CL_PROP_def DISJ_BOTH_def by (metis star_true)

theorem TF_DISJ_PART:
  assumes tf: "TF_GRD" and cl: "CL_PROP"
  shows "DISJ_PART"
proof -
  have g: "G {star p, star q} (disj p q)" if "T p \<or> T q" for p q
  proof -
    have "T (disj p q)" using cl that unfolding CL_PROP_def by blast
    thus ?thesis using tf star_true unfolding TF_GRD_def by metis
  qed
  show ?thesis unfolding DISJ_PART_def PG_def
  proof (intro allI conjI impI)
    fix p q
    show "\<exists>\<Gamma>. p \<in> \<Gamma> \<and> G \<Gamma> (disj p q)" if h: "T p"
      using g[of p q] star_true[OF h] h by (intro exI[of _ "{star p, star q}"]) simp
    show "\<exists>\<Gamma>. q \<in> \<Gamma> \<and> G \<Gamma> (disj p q)" if h: "T q"
      using g[of p q] star_true[OF h] h by (intro exI[of _ "{star p, star q}"]) simp
  qed
qed

text \<open>A true double negation is grounded in the complement of the negation, and that in p
  (Bevan p. 11). With Cut this is NEG.DN.\<close>
lemma TF_dn_steps:
  assumes "TF_GRD" "CL_PROP" "T p"
  shows "G {p} (cmp (neg p))" "G {cmp (neg p)} (neg (neg p))"
proof -
  have n: "\<not> T (neg p)" "T (neg (neg p))" using assms(2,3) unfolding CL_PROP_def by blast+
  show "G {p} (cmp (neg p))"
    using assms(1) star_true[OF assms(3)] star_false[OF n(1)] unfolding TF_GRD_def by metis
  show "G {cmp (neg p)} (neg (neg p))"
    using assms(1) star_true[OF n(2)] star_false[OF n(1)] unfolding TF_GRD_def by metis
qed

theorem TF_CUT_NEG_DN:
  assumes "TF_GRD" "CL_PROP" and cut: "TRANS_CUT"
  shows "NEG_DN"
  unfolding NEG_DN_def
proof (intro allI impI)
  fix p assume t: "T p"
  let ?c = "cmp (neg p)"
  have "G (({?c} - {?c}) \<union> (\<Union>r\<in>{?c}. {p})) (neg (neg p))"
    using cut[unfolded TRANS_CUT_def, rule_format, of "{?c}" "neg (neg p)" "{?c}" "\<lambda>_. {p}"]
      TF_dn_steps[OF assms(1,2) t] by blast
  thus "G {p} (neg (neg p))" by simp
qed

section \<open>What TF.GRD excludes\<close>

text \<open>Bevan p. 12: the complement of an untruth is not its negation, given irreflexivity.\<close>
theorem TF_cmp_not_neg:
  assumes "TF_GRD" "CL_PROP" "IRR_F" "\<not> T p"
  shows "cmp p \<noteq> neg p"
proof
  assume e: "cmp p = neg p"
  have "T (neg p)" using assms(2,4) unfolding CL_PROP_def by blast
  hence "G {neg p} (neg p)"
    using assms(1) star_true star_false[OF assms(4)] e unfolding TF_GRD_def by metis
  thus False using assms(3) unfolding IRR_F_def by blast
qed

theorem TF_ID_DN_refuted:
  assumes "TF_GRD" "CL_PROP" "ID_DN" "TRANS_P" "IRR_F"
  shows False
proof -
  obtain p where t: "T p" using assms(2) unfolding CL_PROP_def by blast
  have e: "neg (neg p) = p" using assms(3) unfolding ID_DN_def by blast
  have "PG p (cmp (neg p))" "PG (cmp (neg p)) p"
    using TF_dn_steps[OF assms(1,2) t] e unfolding PG_def by auto
  hence "PG p p" using assms(4) unfolding TRANS_P_def by blast
  thus False using assms(5) unfolding PG_def IRR_F_def by blast
qed

section \<open>Fine's disjunction-based puzzles with TF.GRD in place of DISJ.PART\<close>

theorem fine_universal_sp_TF:
  assumes "W_EM" "BETA_ID" "CL_PROP" "CL_QUANT" "ALL_PART" "TF_GRD" "TRANS_P" "IRR_F"
  shows False
  using fine_universal_sp_W[OF assms(1-5) TF_DISJ_PART[OF assms(6,3)] assms(7,8)] .

theorem fine_universal_TF:
  assumes "W_TEM" "BETA_ID" "CL_PROP" "CL_QUANT" "FACT" "ALL_PART" "TF_GRD" "TR_PART"
    "TRANS_P" "IRR_F"
  shows False
  using fine_universal_noTS[OF assms(1-6) TF_DISJ_PART[OF assms(7,3)] assms(8-10)] .

theorem fine_particular_props_TF:
  assumes "W_TEM" "BETA_ID" "CL_PROP" "CL_QUANT" "FACT" "EX_PART" "TF_GRD" "TR_PART"
    "TRANS_P" "IRR_F"
  shows False
  using fine_particular_props_noTS[OF assms(1-6) TF_DISJ_PART[OF assms(7,3)] assms(8-10)] .

end
