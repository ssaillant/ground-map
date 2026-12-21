theory Berneri_Ramified
  imports Main "HOL-Library.FSet"
begin

text \<open>Berneri, "Revenge Russell-Myhill and the Ramified Hierarchy" (Theoria 2026, e70119),
  read against Fritz, "Ground and Grain" (PPR 105(2), 2022), p. 315.

  Part 1. Fritz's predicative variant needs exactly one instance of each of three principles:
  (\<And>\<prec>) for one conjunction, (\<And>T) for it, and the quantifier-free plural comprehension
  instance "the non-self-grounding truths" (Fritz p. 315). No irreflexivity, no comprehension
  schema, no negation.\<close>

theorem p315_minimal:
  fixes T :: "'p \<Rightarrow> bool" and IPG :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and c :: 'p and rr :: "'p set"
  assumes conj_ground: "\<forall>p. IPG p c \<longleftrightarrow> p \<in> rr"
      and conj_true:   "T c"
      and comp:        "\<forall>p. p \<in> rr \<longleftrightarrow> T p \<and> \<not> IPG p p"
  shows False
  using assms by blast

text \<open>Part 2. A ramified model (orders in the manner of Berneri sect. 4, clause 1 for application
  and CompR, p. 7): a conjunction of a plurality drawn from propositions of order at most n has
  order n + 1. Propositions are built from two atoms by finite conjunction; each order is finite,
  so "every subset of the order-n propositions is a plurality" is full comprehension at each order.\<close>

datatype rp = A0 | A1 | BigC "rp fset"

primrec rank :: "rp \<Rightarrow> nat" where
  "rank A0 = 0"
| "rank A1 = 0"
| "rank (BigC X) = Suc (fMax (finsert 0 (fimage rank X)))"

primrec Tr :: "rp \<Rightarrow> bool" where
  "Tr A0 = True"
| "Tr A1 = False"
| "Tr (BigC X) = (False |\<notin>| fimage Tr X)"

definition IPG :: "rp \<Rightarrow> rp \<Rightarrow> bool" where
  "IPG p q \<longleftrightarrow> (\<exists>X. q = BigC X \<and> p |\<in>| X \<and> (\<forall>x. x |\<in>| X \<longrightarrow> Tr x))"

definition V :: "nat \<Rightarrow> rp set" where "V n = {p. rank p \<le> n}"

lemma Tr_BigC: "Tr (BigC X) \<longleftrightarrow> (\<forall>x. x |\<in>| X \<longrightarrow> Tr x)"
  by (auto simp: fimage_iff)

lemma rank_mem: "x |\<in>| X \<Longrightarrow> rank x < rank (BigC X)"
proof -
  assume "x |\<in>| X"
  hence "rank x |\<in>| finsert 0 (fimage rank X)" by simp
  hence "rank x \<le> fMax (finsert 0 (fimage rank X))" by (rule fMax_ge)
  thus ?thesis by simp
qed

lemma rank_BigC_le:
  assumes "rank (BigC X) \<le> Suc n" "x |\<in>| X" shows "rank x \<le> n"
proof -
  have "rank x < rank (BigC X)" using assms(2) by (rule rank_mem)
  thus ?thesis using assms(1) by linarith
qed

text \<open>(\<And>\<prec>) at every order, for pluralities of truths; (\<And>T); Structure; irreflexivity.\<close>

theorem conj_imm: "(\<forall>x. x |\<in>| X \<longrightarrow> Tr x) \<Longrightarrow> IPG p (BigC X) \<longleftrightarrow> p |\<in>| X"
  unfolding IPG_def by auto

theorem conj_T: "Tr (BigC X) \<longleftrightarrow> (\<forall>x. x |\<in>| X \<longrightarrow> Tr x)"
  by (rule Tr_BigC)

theorem structure_inj: "BigC X = BigC Y \<Longrightarrow> X = Y" by simp

theorem irreflexive: "\<not> IPG p p"
proof
  assume "IPG p p"
  then obtain X where X: "p = BigC X" "p |\<in>| X" unfolding IPG_def by blast
  have "rank p < rank (BigC X)" using X(2) by (rule rank_mem)
  thus False using X(1) by simp
qed

text \<open>Each order is finite, so every set of order-n propositions is a (finite) plurality.\<close>

lemma V_Suc_sub: "V (Suc n) \<subseteq> {A0, A1} \<union> BigC ` Abs_fset ` Pow (V n)"
proof
  fix p assume p: "p \<in> V (Suc n)"
  show "p \<in> {A0, A1} \<union> BigC ` Abs_fset ` Pow (V n)"
  proof (cases p)
    case (BigC X)
    have sub: "fset X \<subseteq> V n" using p rank_BigC_le unfolding BigC V_def by auto
    have "X = Abs_fset (fset X)" by (simp add: fset_inverse)
    thus ?thesis using sub BigC by blast
  qed simp_all
qed

lemma finite_V: "finite (V n)"
proof (induction n)
  case 0
  have "V 0 \<subseteq> {A0, A1}"
  proof
    fix p assume "p \<in> V 0" thus "p \<in> {A0, A1}" unfolding V_def by (cases p) auto
  qed
  thus ?case by (rule finite_subset) simp
next
  case (Suc n)
  show ?case by (rule finite_subset[OF V_Suc_sub]) (use Suc in simp)
qed

theorem comp_ramified:
  assumes "S \<subseteq> V n" shows "\<exists>X. fset X = S"
proof -
  have fin: "finite S" using finite_subset[OF assms finite_V] .
  show ?thesis by (rule exI[of _ "Abs_fset S"]) (simp add: Abs_fset_inverse fin)
qed

text \<open>Fritz's instance at order n: the non-self-grounding truths of order at most n form a
  plurality rr n; its conjunction is true. Run on the ramified instance, Fritz's argument proves
  that this conjunction is not of order n (it is outside the range of the comprehension
  condition), not a contradiction.\<close>

definition rr :: "nat \<Rightarrow> rp fset" where
  "rr n = Abs_fset {p \<in> V n. Tr p \<and> \<not> IPG p p}"

lemma fset_rr: "fset (rr n) = {p \<in> V n. Tr p \<and> \<not> IPG p p}"
  unfolding rr_def using finite_V by (simp add: Abs_fset_inverse)

theorem fritz_instance_ramified: "\<forall>p \<in> V n. p |\<in>| rr n \<longleftrightarrow> Tr p \<and> \<not> IPG p p"
  using fset_rr by auto

theorem conj_rr_true: "Tr (BigC (rr n))"
  using fset_rr Tr_BigC by auto

theorem conj_rr_order: "BigC (rr n) \<notin> V n"
proof
  assume inV: "BigC (rr n) \<in> V n"
  have allT: "\<forall>x. x |\<in>| rr n \<longrightarrow> Tr x" using fset_rr by auto
  have nself: "\<not> IPG (BigC (rr n)) (BigC (rr n))" by (rule irreflexive)
  have mem: "BigC (rr n) |\<in>| rr n"
    using fset_rr inV conj_rr_true nself by blast
  have "IPG (BigC (rr n)) (BigC (rr n))"
    using conj_imm[OF allT, where p = "BigC (rr n)"] mem by blast
  thus False using nself by blast
qed

text \<open>Non-triviality: a falsehood, and a grounding fact between truths.\<close>

theorem nontrivial: "\<not> Tr A1 \<and> Tr A0 \<and> IPG A0 (BigC {|A0|})"
  unfolding IPG_def by auto

text \<open>The unramified instance has no plurality: by Part 1, if the non-self-grounding truths of
  all orders formed a plurality, (\<And>\<prec>) and (\<And>T) for its conjunction would be inconsistent.\<close>

theorem no_unramified_plurality: "\<not> (\<exists>X. fset X = {p. Tr p \<and> \<not> IPG p p})"
proof
  assume "\<exists>X. fset X = {p. Tr p \<and> \<not> IPG p p}"
  then obtain X where X: "fset X = {p. Tr p \<and> \<not> IPG p p}" by blast
  have allT: "\<forall>x. x |\<in>| X \<longrightarrow> Tr x" using X by auto
  show False
  proof (rule p315_minimal[of IPG "BigC X" "fset X" Tr])
    show "\<forall>p. IPG p (BigC X) \<longleftrightarrow> p \<in> fset X" using conj_imm[OF allT] by simp
    show "Tr (BigC X)" using allT Tr_BigC by blast
    show "\<forall>p. p \<in> fset X \<longleftrightarrow> Tr p \<and> \<not> IPG p p" using X by simp
  qed
qed

end
