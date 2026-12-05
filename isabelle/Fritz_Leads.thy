theory Fritz_Leads
  imports Principles
begin

text \<open>Proposed split of ID.AC into ID.COMM, ID.ASSOC and ID.IDEM (registry 0.9.16-draft,
  section `proposed`; not adopted, not in scripts/driver.py). Source: Fritz, "Operands and
  Instances" (RSL 2023) - ordered operand recovery is inconsistent with commutativity (p. 193);
  unordered recovery is inconsistent with associativity and with idempotence (p. 207). The two
  theorems below transfer the last two to CONJ.GRAIN, whose binary clause is unordered recovery
  restricted to true conjunctions. Fritz's arguments use false conjuncts; these do not:
  recovery restricted to true conjunctions suffices for both conflicts.\<close>

definition ID_COMM :: bool where
  "ID_COMM \<longleftrightarrow> (\<forall>p q. conj p q = conj q p \<and> disj p q = disj q p)"
definition ID_ASSOC :: bool where
  "ID_ASSOC \<longleftrightarrow> (\<forall>p q r. conj p (conj q r) = conj (conj p q) r \<and> disj p (disj q r) = disj (disj p q) r)"
definition ID_IDEM :: bool where
  "ID_IDEM \<longleftrightarrow> (\<forall>p. conj p p = p \<and> disj p p = p)"

lemma ID_AC_split: "ID_AC \<longleftrightarrow> ID_COMM \<and> ID_ASSOC \<and> ID_IDEM"
  unfolding ID_AC_def ID_COMM_def ID_ASSOC_def ID_IDEM_def by blast

lemma idem_grain:
  assumes "CONJ_GRAIN" "ID_IDEM" "T (conj a b)" shows "a = b"
proof -
  have e: "conj (conj a b) (conj a b) = conj a b" using assms(2) unfolding ID_IDEM_def by blast
  have "{a, b} = {conj a b, conj a b}"
    using assms(1) assms(3) e unfolding CONJ_GRAIN_def by metis
  thus ?thesis by (metis doubleton_eq_iff)
qed

theorem idem_grain_refutes:
  assumes "CONJ_GRAIN" "ID_IDEM" "CL_PROP" "T a" "T b" "a \<noteq> b" shows False
  using idem_grain[OF assms(1,2)] assms(3-6) unfolding CL_PROP_def by blast

text \<open>The associativity results below are the reviewer's (2026-12-05, checked by him in Z3),
  replacing a weaker theorem that needed CONJ.BIN, IRR.F and three truths. CT is the half of
  CL.PROP's conjunction clause they use: conjunctions of truths are true. No ground entry is
  used until the corollary.\<close>

definition CT :: bool where
  "CT \<longleftrightarrow> (\<forall>p q. T p \<and> T q \<longrightarrow> T (conj p q))"

lemma CL_PROP_CT: "CL_PROP \<Longrightarrow> CT"
  unfolding CL_PROP_def CT_def by blast

lemma assoc_idem_on_truths:
  assumes g: "CONJ_GRAIN" and as: "ID_ASSOC" and ct: "CT" and tp: "T p"
  shows "conj p p = p"
proof -
  let ?s = "conj p p"
  have ts: "T ?s" using ct tp unfolding CT_def by blast
  have e: "conj p (conj p ?s) = conj (conj p p) ?s" using as unfolding ID_ASSOC_def by blast
  have tss: "T (conj ?s ?s)" using ct ts unfolding CT_def by blast
  have "{?s, ?s} = {p, conj p ?s}" using g tss e unfolding CONJ_GRAIN_def by metis
  thus ?thesis by (metis doubleton_eq_iff)
qed

theorem assoc_grain_one_truth:
  assumes g: "CONJ_GRAIN" and as: "ID_ASSOC" and ct: "CT" and tp: "T p" and tq: "T q"
  shows "p = q"
proof -
  let ?r = "conj p q"
  have tr: "T ?r" using ct tp tq unfolding CT_def by blast
  have rr: "conj ?r ?r = ?r" using assoc_idem_on_truths[OF g as ct tr] .
  have "T (conj ?r ?r)" using ct tr unfolding CT_def by blast
  hence "{?r, ?r} = {p, q}" using g rr unfolding CONJ_GRAIN_def by metis
  thus ?thesis by (metis doubleton_eq_iff)
qed

theorem idem_grain_one_truth:
  assumes "CONJ_GRAIN" "ID_IDEM" "CT" "T p" "T q" shows "p = q"
  using idem_grain[OF assms(1,2)] assms(3-5) unfolding CT_def by blast

theorem assoc_grain_refutes:
  assumes g: "CONJ_GRAIN" and as: "ID_ASSOC" and cb: "CONJ_BIN" and irr: "IRR_F"
      and cl: "CL_PROP"
  shows False
proof -
  obtain p where tp: "T p" using cl unfolding CL_PROP_def by blast
  have ct: "CT" using CL_PROP_CT[OF cl] .
  have "G {p, p} (conj p p)" using cb tp unfolding CONJ_BIN_def by blast
  hence "G {p} p" using assoc_idem_on_truths[OF g as ct tp] by simp
  thus False using irr unfolding IRR_F_def by blast
qed

end
