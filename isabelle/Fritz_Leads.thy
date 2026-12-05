theory Fritz_Leads
  imports Principles
begin

text \<open>Proposed split of ID.AC into ID.COMM, ID.ASSOC and ID.IDEM (registry 0.9.15-draft,
  section `proposed`; not adopted, not in scripts/driver.py). Source: Fritz, "Operands and
  Instances" (RSL 2023) - ordered operand recovery is inconsistent with commutativity (p. 193);
  unordered recovery is inconsistent with associativity and with idempotence (p. 207). The two
  theorems below transfer the last two to CONJ.GRAIN, whose binary clause is unordered recovery
  restricted to true conjunctions. Fritz's arguments use false conjuncts; these do not.\<close>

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

theorem assoc_grain_refutes:
  assumes g: "CONJ_GRAIN" and as: "ID_ASSOC" and cb: "CONJ_BIN" and irr: "IRR_F"
      and cl: "CL_PROP" and tp: "T p" and tq: "T q" and tr: "T r" and ne: "p \<noteq> r"
  shows False
proof -
  have e: "conj p (conj q r) = conj (conj p q) r" using as unfolding ID_ASSOC_def by blast
  have t: "T (conj p (conj q r))" using cl tp tq tr unfolding CL_PROP_def by blast
  have "{p, conj q r} = {conj p q, r}" using g t e unfolding CONJ_GRAIN_def by blast
  hence pq: "p = conj p q" using ne by (metis doubleton_eq_iff)
  have "G {p, q} (conj p q)" using cb tp tq unfolding CONJ_BIN_def by blast
  hence "G {p, q} p" using pq by simp
  thus False using irr unfolding IRR_F_def by blast
qed

end
