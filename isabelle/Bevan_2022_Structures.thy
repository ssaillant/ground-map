theory Bevan_2022_Structures
  imports Main "HOL.Rat" "HOL-Library.FSet"
begin

text \<open>
  Bevan 2022, "The Metalogic of Ground: Pure and Iterative Systems" (JPL 52: 609-641),
  sect. 4: iterated ground (finding F30). Standalone; does not use the ground-map signature.

  Checked here, for S = G (Cut, Amalgamation, Irreflexivity):
  1. add_sup_gen_empty - an irreflexive, additive, superinternal and generative iterative
     grounding structure has an empty grounding relation (Definitions 2.1, 4.1, 4.6).
  2. GSG_consistent - in the finitary language (\<kappa> = \<omega>, which he allows on p. 629) the calculus
     G_SG does not derive every sequent from p < q.
  Together: {p < q} entails every sequent over that class of structures, but does not derive
  every sequent, so G_SG is not complete for the class. Proposition 4.7 supposes that S' is sound
  and complete for its class. For S = G that is Propositions 4.3(iv) and 4.5(iv), which are not
  checked here. Given them, the right-to-left half of Proposition 4.7(iv) fails for S = G.
\<close>

section \<open>Structures (Definitions 1.2, 2.1, 4.1, 4.6)\<close>

text \<open>The domain is a type. The index set in Additive is taken non-empty, as for the rules
  (p. 612); with an empty index set every element would be zero-grounded. star X a is X * a.\<close>

definition irr :: "('a set \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "irr lt \<longleftrightarrow> (\<forall>X a. \<not> lt (insert a X) a)"
definition additive :: "('a set \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "additive lt \<longleftrightarrow> (\<forall>F a. F \<noteq> {} \<and> (\<forall>X\<in>F. lt X a) \<longrightarrow> lt (\<Union>F) a)"
definition internal :: "('a set \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a set \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> bool" where
  "internal lt star \<longleftrightarrow> (\<forall>X a. lt X a \<longrightarrow> lt (insert a X) (star X a))"
definition superinternal :: "('a set \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a set \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> bool" where
  "superinternal lt star \<longleftrightarrow> (\<forall>X a. lt X a \<longrightarrow> lt X (star X a))"
definition generative :: "('a set \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a set \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> bool" where
  "generative lt star \<longleftrightarrow> (\<forall>X a. lt X a \<longrightarrow> lt (insert (star X a) X) a)"

theorem add_sup_gen_empty:
  assumes "irr lt" "additive lt" "superinternal lt star" "generative lt star"
  shows "\<not> lt X a"
proof
  assume x: "lt X a"
  let ?U = "\<Union>{Y. lt Y a}"
  have u: "lt ?U a"
    by (rule assms(2)[unfolded additive_def, rule_format]) (use x in auto)
  have g: "lt (insert (star ?U a) ?U) a"
    by (rule assms(4)[unfolded generative_def, rule_format, OF u])
  have m: "star ?U a \<in> ?U"
    by (rule UnionI[of "insert (star ?U a) ?U"]) (simp only: mem_Collect_eq g, rule insertI1)
  have "lt ?U (star ?U a)" by (rule assms(3)[unfolded superinternal_def, rule_format, OF u])
  hence "lt (insert (star ?U a) ?U) (star ?U a)" by (simp only: insert_absorb[OF m])
  thus False using assms(1) unfolding irr_def by blast
qed

section \<open>The finitary calculus G_SG\<close>

text \<open>Operands and sequents of the finitary language: atoms, and \<Delta> < \<phi> with \<Delta> finite.\<close>
datatype sn = At nat | Gr "sn fset" sn

text \<open>The families (\<Delta>_i < \<phi>_i) of Cut and (\<Delta>_i < \<phi>) of Amalgamation are given as non-empty
  sets of pairs and of finite sets.\<close>
definition closed :: "sn set \<Rightarrow> bool" where
  "closed M \<longleftrightarrow>
    (\<forall>A B X P c. P \<noteq> {} \<and> Gr A c \<in> M \<and> fset A = X \<union> snd ` P \<and> (\<forall>(D, b)\<in>P. Gr D b \<in> M)
        \<and> fset B = X \<union> (\<Union>D\<in>fst ` P. fset D) \<longrightarrow> Gr B c \<in> M)
  \<and> (\<forall>F B c. F \<noteq> {} \<and> (\<forall>D\<in>F. Gr D c \<in> M) \<and> fset B = (\<Union>D\<in>F. fset D) \<longrightarrow> Gr B c \<in> M)
  \<and> (\<forall>A c B d. Gr A c \<in> M \<and> c |\<in>| A \<longrightarrow> Gr B d \<in> M)
  \<and> (\<forall>A B c. Gr A (Gr B c) \<in> M \<longrightarrow> Gr B c \<in> M)
  \<and> (\<forall>A B c d. Gr A d \<in> M \<and> Gr B c |\<in>| A \<longrightarrow> Gr B c \<in> M)
  \<and> (\<forall>A c. Gr A c \<in> M \<longrightarrow> Gr A (Gr A c) \<in> M)
  \<and> (\<forall>A c. Gr A c \<in> M \<longrightarrow> Gr (finsert (Gr A c) A) c \<in> M)"

definition derives :: "sn set \<Rightarrow> sn \<Rightarrow> bool" where
  "derives S s \<longleftrightarrow> (\<forall>M. closed M \<and> S \<subseteq> M \<longrightarrow> s \<in> M)"

text \<open>A dense rank: \<Delta> < \<phi> lies halfway between the highest member of \<Delta> and \<phi>.\<close>
primrec rk :: "sn \<Rightarrow> rat" where
  "rk (At n) = of_nat n"
| "rk (Gr A c) = (if A = {||} then 0 else (fMax (rk |`| A) + rk c) / 2)"

primrec ok :: "sn \<Rightarrow> bool" where
  "ok (At n) = True"
| "ok (Gr A c) = (A \<noteq> {||} \<and> fBall (ok |`| A) (\<lambda>b. b) \<and> (\<forall>x. x |\<in>| A \<longrightarrow> rk x < rk c) \<and> ok c)"

definition M0 :: "sn set" where "M0 = {s. (\<exists>A c. s = Gr A c) \<and> ok s}"

lemma M0_iff: "Gr A c \<in> M0 \<longleftrightarrow> A \<noteq> {||} \<and> (\<forall>x. x |\<in>| A \<longrightarrow> ok x \<and> rk x < rk c) \<and> ok c"
  unfolding M0_def by auto

lemma rk_Gr:
  assumes "Gr A c \<in> M0" shows "rk (Gr A c) < rk c" "x |\<in>| A \<Longrightarrow> rk x < rk (Gr A c)"
proof -
  have ne: "rk |`| A \<noteq> {||}" and lt: "\<And>x. x |\<in>| A \<Longrightarrow> rk x < rk c" using assms M0_iff by auto
  have "fMax (rk |`| A) |\<in>| rk |`| A" using ne by (rule fMax_in)
  hence m: "fMax (rk |`| A) < rk c" using lt by auto
  have a: "A \<noteq> {||}" using ne by auto
  show "rk (Gr A c) < rk c" using m a by simp
  show "rk x < rk (Gr A c)" if "x |\<in>| A"
  proof -
    have "rk x \<le> fMax (rk |`| A)" using that by (intro fMax_ge) auto
    thus ?thesis using m a by simp
  qed
qed

lemma ok_Gr: "Gr A c \<in> M0 \<Longrightarrow> ok (Gr A c)" unfolding M0_def by simp

lemma M0_I: "ok (Gr A c) \<Longrightarrow> Gr A c \<in> M0" unfolding M0_def by blast

lemma M0_closed: "closed M0"
  unfolding closed_def
proof (intro conjI allI impI; (elim conjE)?)
  fix A B X P c
  assume P: "P \<noteq> {}" and A: "Gr A c \<in> M0" and AX: "fset A = X \<union> snd ` P"
    and D: "\<forall>(D, b)\<in>P. Gr D b \<in> M0" and B: "fset B = X \<union> (\<Union>D\<in>fst ` P. fset D)"
  obtain D0 b0 where p0: "(D0, b0) \<in> P" using P by auto
  have "Gr D0 b0 \<in> M0" using D p0 by blast
  then obtain y where "y |\<in>| D0" using M0_iff by auto
  hence "y \<in> fset B" using B p0 by force
  hence ne: "B \<noteq> {||}" by auto
  have "ok x \<and> rk x < rk c" if x: "x |\<in>| B" for x
  proof (cases "x \<in> X")
    case True
    hence "x |\<in>| A" using AX by simp
    thus ?thesis using A M0_iff by blast
  next
    case False
    then obtain D1 b1 where p1: "(D1, b1) \<in> P" "x |\<in>| D1" using x B by force
    have "Gr D1 b1 \<in> M0" using D p1(1) by blast
    hence 1: "ok x" "rk x < rk b1" using p1(2) M0_iff by blast+
    have "b1 |\<in>| A" using AX p1(1) by force
    hence "rk b1 < rk c" using A M0_iff by blast
    thus ?thesis using 1 by simp
  qed
  moreover have "ok c" using A by (simp only: M0_iff)
  ultimately show "Gr B c \<in> M0" using ne unfolding M0_iff by blast
next
  fix F B c
  assume F: "F \<noteq> {}" "\<forall>D\<in>F. Gr D c \<in> M0" and B: "fset B = (\<Union>D\<in>F. fset D)"
  obtain D0 where d0: "D0 \<in> F" using F(1) by blast
  then obtain y where "y |\<in>| D0" using F(2) M0_iff by fastforce
  hence "y \<in> fset B" using B d0 by blast
  hence ne: "B \<noteq> {||}" by auto
  have "ok x \<and> rk x < rk c" if x: "x |\<in>| B" for x
  proof -
    obtain D1 where "D1 \<in> F" "x |\<in>| D1" using x B by blast
    thus ?thesis using F(2) M0_iff by blast
  qed
  moreover have "Gr D0 c \<in> M0" using F(2) d0 by blast
  hence "ok c" by (simp only: M0_iff)
  ultimately show "Gr B c \<in> M0" using ne unfolding M0_iff by blast
next
  fix A c B d assume a: "Gr A c \<in> M0" and b: "c |\<in>| A"
  have "rk c < rk c" using a b by (simp only: M0_iff)
  thus "Gr B d \<in> M0" by simp
next
  fix A B c assume "Gr A (Gr B c) \<in> M0"
  hence "ok (Gr B c)" by (simp only: M0_iff)
  thus "Gr B c \<in> M0" by (rule M0_I)
next
  fix A B c d assume a: "Gr A d \<in> M0" and b: "Gr B c |\<in>| A"
  have "ok (Gr B c)" using a b by (simp only: M0_iff)
  thus "Gr B c \<in> M0" by (rule M0_I)
next
  fix A c assume g: "Gr A c \<in> M0"
  thus "Gr A (Gr A c) \<in> M0"
    using rk_Gr(2)[OF g] ok_Gr[OF g] g[unfolded M0_iff] unfolding M0_iff[of A "Gr A c"] by blast
next
  fix A c assume g: "Gr A c \<in> M0"
  thus "Gr (finsert (Gr A c) A) c \<in> M0"
    using rk_Gr(1)[OF g] ok_Gr[OF g] g[unfolded M0_iff] unfolding M0_iff[of "finsert (Gr A c) A"]
    by blast
qed

theorem GSG_consistent:
  "\<not> derives {Gr {|At 0|} (At 1)} (Gr {|At 1|} (At 1))"
proof -
  have "Gr {|At 0|} (At 1) \<in> M0" "Gr {|At 1|} (At 1) \<notin> M0" by (simp_all add: M0_iff)
  thus ?thesis using M0_closed unfolding derives_def by blast
qed

end
