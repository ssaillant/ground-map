theory F27_Reconstructions
  imports Main
begin

text \<open>
  Two reconstructions of a mutual partial ground between a necessary and a contingent
  truth, from the reviewer's external priority-check note of 2026-11-30
  (notes/f27-priority/ in the project files). Neither is printed by the author it starts
  from. Recorded in the registry under finding F27, seventh pass (c1), (c2).

  (c1) Donaldson, "The (Metaphysical) Foundations of Arithmetic?" (draft), appendix
  pp. 25-27: the naive 2nd \<exists> rule and the \<lambda> rule. With D = \<exists>X X(1), a contingent truth q
  and P = \<lambda>x((\<exists>X X(x)) \<and> q):  D \<prec> D \<and> q (\<and> rule), D \<and> q \<prec> P(1) (\<lambda> rule), P(1) \<prec> D
  (2nd \<exists> rule), so D \<and> q \<prec> D by transitivity.
  (c2) Zanetti, "Grounding and Auto-abstraction" (submitted ms), sect. 2 pp. 4-6, with
  Donaldson's strengthened GHP as Zanetti states it (p. 4): with F(x) = (x = 1 \<and> q) and
  G(x) = (x = 1), [F \<approx> G] fully grounds [1 = 1], and Zanetti's identity-pairing steps
  give [1 = 1] \<prec> [F \<approx> G].

  ENCODING. The registry signature has no individuals, properties or relations, so each
  reconstruction gets its own lean signature, as a locale: every constant is a parameter
  and every rule is a named definition assumed as a hypothesis, never an axiom.
  Propositions are a type 'p with truth at a world, V w p; the actual world is a and T is
  truth there. PG is partial ground ("helps ground", Donaldson's and Zanetti's arrow),
  taken as a primitive relation; nothing is assumed about full ground. The bodies of
  quantifiers are HOL functions (higher-order abstract syntax), so an instance of a
  quantified proposition is literally the body applied to the witness.

  WHAT IS NOT ASSUMED. No order entry (irreflexivity, asymmetry, antisymmetry), no
  principle that grounds necessitate, no principle about ground at other worlds. Every
  rule is factive in its antecedent only (it fires on truths). Transitivity is assumed
  where the reconstruction needs it, and the theorems say where.

  CERTIFICATES. Each set of hypotheses is shown jointly satisfiable, with a contingent q,
  in a model with two worlds whose propositions are sets of worlds and whose partial
  ground holds between any two actual truths (Part 3). These models are coarse: they
  certify consistency of the hypotheses, not that the hypotheses are plausible.
\<close>

section \<open>Part 1. Donaldson's appendix with a contingent conjunct (c1)\<close>

locale don_sig =
  fixes V    :: "'w \<Rightarrow> 'p \<Rightarrow> bool"     \<comment> \<open>truth at a world\<close>
    and a    :: 'w                       \<comment> \<open>the actual world\<close>
    and pred :: "'X \<Rightarrow> 'i \<Rightarrow> 'p"      \<comment> \<open>predication X(t)\<close>
    and abs  :: "('i \<Rightarrow> 'p) \<Rightarrow> 'X"     \<comment> \<open>\<lambda>-abstraction \<langle>\<lambda>x: \<phi>(x)\<rangle>\<close>
    and exP  :: "('X \<Rightarrow> 'p) \<Rightarrow> 'p"     \<comment> \<open>second-order \<exists>X \<phi>(X)\<close>
    and conj :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and PG   :: "'p \<Rightarrow> 'p \<Rightarrow> bool"     \<comment> \<open>partial ground, p helps ground r\<close>
    and one  :: 'i                       \<comment> \<open>the number 1\<close>
begin

abbreviation T :: "'p \<Rightarrow> bool" where "T p \<equiv> V a p"
definition NEC :: "'p \<Rightarrow> bool" where "NEC p \<longleftrightarrow> (\<forall>w. V w p)"

text \<open>Grounding rules (Donaldson's arrow read as partial ground).\<close>
definition CONJ_R :: bool where
  "CONJ_R \<longleftrightarrow> (\<forall>p r. T p \<and> T r \<longrightarrow> PG p (conj p r) \<and> PG r (conj p r))"
text \<open>Donaldson p. 25: "If \<langle>\<lambda>x: \<phi>(x)\<rangle>t, then [\<langle>\<lambda>x : \<phi>(x)\<rangle>t]\<leftarrow>[\<phi>(t)]".\<close>
definition LAM_R :: bool where
  "LAM_R \<longleftrightarrow> (\<forall>\<phi> t. T (pred (abs \<phi>) t) \<longrightarrow> PG (\<phi> t) (pred (abs \<phi>) t))"
text \<open>Donaldson p. 25, naive 2nd \<exists> rule: "If \<exists>X \<phi>(X), then for any fact F of the form
  [\<phi>(X)], [\<exists>X \<phi>(X)] \<leftarrow> F".\<close>
definition EX2_R :: bool where
  "EX2_R \<longleftrightarrow> (\<forall>\<Phi> X. T (\<Phi> X) \<longrightarrow> PG (\<Phi> X) (exP \<Phi>))"
definition TRANS_R :: bool where
  "TRANS_R \<longleftrightarrow> (\<forall>p r s. PG p r \<and> PG r s \<longrightarrow> PG p s)"
text \<open>\<lambda>-conversion as identity, in place of the \<lambda> rule (the registry's BETA.ID reading).\<close>
definition BETA_ID_R :: bool where
  "BETA_ID_R \<longleftrightarrow> (\<forall>\<phi> t. pred (abs \<phi>) t = \<phi> t)"

text \<open>Truth conditions at every world (classical, for the three operators used).\<close>
definition M_LAM :: bool where
  "M_LAM \<longleftrightarrow> (\<forall>w \<phi> t. V w (pred (abs \<phi>) t) \<longleftrightarrow> V w (\<phi> t))"
definition M_EX2 :: bool where
  "M_EX2 \<longleftrightarrow> (\<forall>w \<Phi>. V w (exP \<Phi>) \<longleftrightarrow> (\<exists>X. V w (\<Phi> X)))"
definition M_CONJ :: bool where
  "M_CONJ \<longleftrightarrow> (\<forall>w p r. V w (conj p r) \<longleftrightarrow> V w p \<and> V w r)"
text \<open>The note's assumption: 1 necessarily exists and necessarily has some property.\<close>
definition M_SOME1 :: bool where
  "M_SOME1 \<longleftrightarrow> (\<forall>w. \<exists>X. V w (pred X one))"

lemma ex2I: "EX2_R \<Longrightarrow> T (\<Phi> X) \<Longrightarrow> PG (\<Phi> X) (exP \<Phi>)"
  unfolding EX2_R_def by blast
lemma lamI: "LAM_R \<Longrightarrow> T (pred (abs \<phi>) t) \<Longrightarrow> PG (\<phi> t) (pred (abs \<phi>) t)"
  unfolding LAM_R_def by blast

definition D :: 'p where "D = exP (\<lambda>X. pred X one)"
definition P :: "'p \<Rightarrow> 'X" where "P q = abs (\<lambda>x. conj (exP (\<lambda>X. pred X x)) q)"

lemma NEC_D: assumes "M_EX2" "M_SOME1" shows "NEC D"
  using assms unfolding NEC_def D_def M_EX2_def M_SOME1_def by blast

lemma not_NEC_conj:
  assumes "M_CONJ" "\<not> NEC q" shows "\<not> NEC (conj D q)"
  using assms unfolding NEC_def M_CONJ_def by blast

text \<open>(c1) as the note states it: the \<lambda> rule, the naive 2nd \<exists> rule, the \<and> rule and
  transitivity. The return arrow D \<and> q \<prec> D is the only use of TRANS_R.\<close>
theorem donaldson_mixed_lam:
  assumes cj: "CONJ_R" and lam: "LAM_R" and ex: "EX2_R" and tr: "TRANS_R"
      and ml: "M_LAM" and me: "M_EX2" and mc: "M_CONJ" and s1: "M_SOME1"
      and q: "T q" and nq: "\<not> NEC q"
  shows "PG D (conj D q) \<and> PG (conj D q) D \<and> NEC D \<and> \<not> NEC (conj D q)
         \<and> conj D q \<noteq> D"
proof -
  have nD: "NEC D" using NEC_D[OF me s1] .
  hence TD: "T D" unfolding NEC_def by blast
  have up: "PG D (conj D q)" using cj TD q unfolding CONJ_R_def by blast
  have Tc: "T (conj D q)" using mc TD q unfolding M_CONJ_def by blast
  have body: "(\<lambda>x. conj (exP (\<lambda>X. pred X x)) q) one = conj D q" unfolding D_def by simp
  have TP: "T (pred (P q) one)" using ml Tc body unfolding M_LAM_def P_def by simp
  have s2: "PG (conj D q) (pred (P q) one)"
    using lamI[OF lam, of "\<lambda>x. conj (exP (\<lambda>X. pred X x)) q" one] TP body
    unfolding P_def by simp
  have s3: "PG (pred (P q) one) D"
    using ex2I[OF ex, of "\<lambda>X. pred X one" "P q"] TP unfolding D_def by simp
  have down: "PG (conj D q) D" using tr[unfolded TRANS_R_def, rule_format, OF conjI[OF s2 s3]] .
  have nn: "\<not> NEC (conj D q)" using not_NEC_conj[OF mc nq] .
  hence "conj D q \<noteq> D" using nD by auto
  thus ?thesis using up down nD nn by blast
qed

text \<open>(c1) with \<lambda>-conversion as identity: P(1) is D \<and> q, so the return arrow is one
  application of the 2nd \<exists> rule, as in F27, and neither the \<lambda> rule nor transitivity is
  used.\<close>
theorem donaldson_mixed_beta_id:
  assumes cj: "CONJ_R" and ex: "EX2_R" and beta: "BETA_ID_R"
      and me: "M_EX2" and mc: "M_CONJ" and s1: "M_SOME1"
      and q: "T q" and nq: "\<not> NEC q"
  shows "PG D (conj D q) \<and> PG (conj D q) D \<and> NEC D \<and> \<not> NEC (conj D q)
         \<and> conj D q \<noteq> D"
proof -
  have nD: "NEC D" using NEC_D[OF me s1] .
  hence TD: "T D" unfolding NEC_def by blast
  have up: "PG D (conj D q)" using cj TD q unfolding CONJ_R_def by blast
  have Tc: "T (conj D q)" using mc TD q unfolding M_CONJ_def by blast
  have eq: "pred (P q) one = conj D q"
    using beta unfolding BETA_ID_R_def P_def D_def by simp
  have "PG (pred (P q) one) D"
    using ex2I[OF ex, of "\<lambda>X. pred X one" "P q"] Tc eq unfolding D_def by simp
  hence down: "PG (conj D q) D" using eq by simp
  have nn: "\<not> NEC (conj D q)" using not_NEC_conj[OF mc nq] .
  hence "conj D q \<noteq> D" using nD by auto
  thus ?thesis using up down nD nn by blast
qed

end

section \<open>Part 2. Zanetti's identity pairing with a contingent concept (c2)\<close>

text \<open>Concepts are functions from individuals to propositions; their extension can vary
  from world to world. Equinumerosity is Zanetti's definition (\<approx>), p. 5:
  \<exists>R (\<forall>x (F(x) \<rightarrow> \<exists>!y (G(y) \<and> R(x, y))) \<and> \<forall>x (G(x) \<rightarrow> \<exists>!y (F(y) \<and> R(y, x)))),
  with \<exists>!y \<phi>(y) defined as \<exists>y(\<phi>(y) \<and> \<forall>z(\<phi>(z) \<rightarrow> z = y)) (his fn. 11).\<close>

locale zan_sig =
  fixes V    :: "'w \<Rightarrow> 'p \<Rightarrow> bool"
    and a    :: 'w
    and eq   :: "'i \<Rightarrow> 'i \<Rightarrow> 'p"           \<comment> \<open>identity x = y\<close>
    and conj :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and imp  :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"           \<comment> \<open>material conditional\<close>
    and exi  :: "('i \<Rightarrow> 'p) \<Rightarrow> 'p"          \<comment> \<open>first-order \<exists>\<close>
    and alli :: "('i \<Rightarrow> 'p) \<Rightarrow> 'p"          \<comment> \<open>first-order \<forall>\<close>
    and rapp :: "'r \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'p"     \<comment> \<open>R(x, y)\<close>
    and exR  :: "('r \<Rightarrow> 'p) \<Rightarrow> 'p"          \<comment> \<open>\<exists>R over relations\<close>
    and num  :: "'w \<Rightarrow> ('i \<Rightarrow> 'p) \<Rightarrow> 'i"   \<comment> \<open>#F at a world\<close>
    and PG   :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one  :: 'i
begin

abbreviation T :: "'p \<Rightarrow> bool" where "T p \<equiv> V a p"
definition NEC :: "'p \<Rightarrow> bool" where "NEC p \<longleftrightarrow> (\<forall>w. V w p)"

definition exu :: "('i \<Rightarrow> 'p) \<Rightarrow> 'p" where
  "exu \<phi> = exi (\<lambda>y. conj (\<phi> y) (alli (\<lambda>z. imp (\<phi> z) (eq z y))))"
definition bij :: "('i \<Rightarrow> 'p) \<Rightarrow> ('i \<Rightarrow> 'p) \<Rightarrow> 'r \<Rightarrow> 'p" where
  "bij F G R = conj (alli (\<lambda>x. imp (F x) (exu (\<lambda>y. conj (G y) (rapp R x y)))))
                    (alli (\<lambda>x. imp (G x) (exu (\<lambda>y. conj (F y) (rapp R y x)))))"
definition equin :: "('i \<Rightarrow> 'p) \<Rightarrow> ('i \<Rightarrow> 'p) \<Rightarrow> 'p" where
  "equin F G = exR (bij F G)"

text \<open>Grounding rules, as Zanetti states them (pp. 5-6), partial-ground forms.\<close>
definition CONJ_R :: bool where
  "CONJ_R \<longleftrightarrow> (\<forall>p r. T p \<and> T r \<longrightarrow> PG p (conj p r) \<and> PG r (conj p r))"
text \<open>UNIVERSAL GROUNDING (p. 5): a universal is fully grounded by the set of its
  instances, so each instance helps ground it.\<close>
definition ALL_R :: bool where
  "ALL_R \<longleftrightarrow> (\<forall>\<Phi> x. T (alli \<Phi>) \<longrightarrow> PG (\<Phi> x) (alli \<Phi>))"
text \<open>"a (material) conditional A \<rightarrow> B is fully grounded either by \<not>A or by B" (p. 6);
  only the B half is used.\<close>
definition IMP_R :: bool where
  "IMP_R \<longleftrightarrow> (\<forall>p r. T r \<longrightarrow> PG r (imp p r))"
text \<open>"a first-order existential quantification is fully grounded by each one of its
  instances" (p. 6).\<close>
definition EXI_R :: bool where
  "EXI_R \<longleftrightarrow> (\<forall>\<Phi> x. T (\<Phi> x) \<longrightarrow> PG (\<Phi> x) (exi \<Phi>))"
text \<open>"The fact that there is a relation of one-to-one correspondence between two concept F
  and G is plausibly grounded, for each such relation R, by the fact that R(F, G)" (p. 5).\<close>
definition EXR_R :: bool where
  "EXR_R \<longleftrightarrow> (\<forall>\<Phi> R. T (\<Phi> R) \<longrightarrow> PG (\<Phi> R) (exR \<Phi>))"
text \<open>Donaldson's strengthened GHP as Zanetti states it (p. 4), the clause for [x = y]:
  if x = #F, y = #G and x = y, then [x = y] is fully grounded by [F \<approx> G]. Here x and y
  are the numbers at the actual world.\<close>
definition GHP_R :: bool where
  "GHP_R \<longleftrightarrow> (\<forall>F G. T (equin F G) \<and> num a F = num a G
                    \<longrightarrow> PG (equin F G) (eq (num a F) (num a G)))"
definition TRANS_R :: bool where
  "TRANS_R \<longleftrightarrow> (\<forall>p r s. PG p r \<and> PG r s \<longrightarrow> PG p s)"
text \<open>Identity is a relation: some relation applied to x, y is the proposition x = y
  ("Let's pick identity as a paradigmatic case", p. 5).\<close>
definition REL_ID :: bool where
  "REL_ID \<longleftrightarrow> (\<exists>I. \<forall>x y. rapp I x y = eq x y)"

text \<open>Classical truth conditions at every world.\<close>
definition M_CLASS :: bool where
  "M_CLASS \<longleftrightarrow> (\<forall>w x y. V w (eq x y) \<longleftrightarrow> x = y)
             \<and> (\<forall>w p r. V w (conj p r) \<longleftrightarrow> V w p \<and> V w r)
             \<and> (\<forall>w p r. V w (imp p r) \<longleftrightarrow> (V w p \<longrightarrow> V w r))
             \<and> (\<forall>w \<Phi>. V w (exi \<Phi>) \<longleftrightarrow> (\<exists>x. V w (\<Phi> x)))
             \<and> (\<forall>w \<Phi>. V w (alli \<Phi>) \<longleftrightarrow> (\<forall>x. V w (\<Phi> x)))
             \<and> (\<forall>w \<Phi>. V w (exR \<Phi>) \<longleftrightarrow> (\<exists>R. V w (\<Phi> R)))"

lemma allI_g: "ALL_R \<Longrightarrow> T (alli \<Phi>) \<Longrightarrow> PG (\<Phi> x) (alli \<Phi>)"
  unfolding ALL_R_def by blast
lemma exiI_g: "EXI_R \<Longrightarrow> T (\<Phi> x) \<Longrightarrow> PG (\<Phi> x) (exi \<Phi>)"
  unfolding EXI_R_def by blast
lemma exRI_g: "EXR_R \<Longrightarrow> T (\<Psi> R) \<Longrightarrow> PG (\<Psi> R) (exR \<Psi>)"
  unfolding EXR_R_def by blast
lemma conjI_g: "CONJ_R \<Longrightarrow> T p \<Longrightarrow> T r \<Longrightarrow> PG p (conj p r) \<and> PG r (conj p r)"
  unfolding CONJ_R_def by blast
lemma impI_g: "IMP_R \<Longrightarrow> T r \<Longrightarrow> PG r (imp p r)"
  unfolding IMP_R_def by blast

definition Fq :: "'p \<Rightarrow> 'i \<Rightarrow> 'p" where "Fq q x = conj (eq x one) q"
definition G1 :: "'i \<Rightarrow> 'p" where "G1 x = eq x one"

lemma tv:
  assumes "M_CLASS"
  shows "V w (eq x y) \<longleftrightarrow> x = y" "V w (conj p r) \<longleftrightarrow> V w p \<and> V w r"
    "V w (imp p r) \<longleftrightarrow> (V w p \<longrightarrow> V w r)" "V w (exi \<Phi>) \<longleftrightarrow> (\<exists>x. V w (\<Phi> x))"
    "V w (alli \<Phi>) \<longleftrightarrow> (\<forall>x. V w (\<Phi> x))" "V w (exR \<Psi>) \<longleftrightarrow> (\<exists>R. V w (\<Psi> R))"
  using assms unfolding M_CLASS_def by simp_all

lemma NEC_eq: assumes "M_CLASS" shows "NEC (eq x x)"
  using tv(1)[OF assms] unfolding NEC_def by blast

text \<open>Where q is false, F has no instances and G has one, so they are not equinumerous.\<close>
lemma equin_false:
  assumes mc: "M_CLASS" and nq: "\<not> V w q"
  shows "\<not> V w (equin (Fq q) G1)"
  using nq by (simp add: tv[OF mc] equin_def bij_def exu_def Fq_def G1_def)

text \<open>(c2). The forward arrow [1 = 1] \<prec> [F \<approx> G] is Zanetti's chain of seven rule
  applications (p. 5-6), joined by transitivity; the return arrow is the GHP rule.\<close>
theorem zanetti_mixed:
  assumes cj: "CONJ_R" and al: "ALL_R" and im: "IMP_R" and ei: "EXI_R" and er: "EXR_R"
      and ghp: "GHP_R" and tr: "TRANS_R" and ri: "REL_ID" and mc: "M_CLASS"
      and nF: "num a (Fq q) = one" and nG: "num a G1 = one"
      and q: "T q" and nq: "\<not> NEC q"
  shows "PG (eq one one) (equin (Fq q) G1) \<and> PG (equin (Fq q) G1) (eq one one)
         \<and> NEC (eq one one) \<and> \<not> NEC (equin (Fq q) G1) \<and> equin (Fq q) G1 \<noteq> eq one one"
proof -
  note t = tv[OF mc]
  obtain I where I: "\<And>x y. rapp I x y = eq x y" using ri unfolding REL_ID_def by blast
  let ?c0 = "eq one one"
  let ?\<phi> = "\<lambda>y. conj (G1 y) (rapp I one y)"
  let ?c1 = "?\<phi> one"
  let ?u = "\<lambda>y. alli (\<lambda>z. imp (?\<phi> z) (eq z y))"
  let ?c2 = "conj (?\<phi> one) (?u one)"
  let ?c3 = "exu ?\<phi>"
  let ?A = "\<lambda>x. imp (Fq q x) (exu (\<lambda>y. conj (G1 y) (rapp I x y)))"
  let ?B = "\<lambda>x. imp (G1 x) (exu (\<lambda>y. conj (Fq q y) (rapp I y x)))"
  let ?c4 = "?A one"
  let ?c5 = "alli ?A"
  let ?c6 = "bij (Fq q) G1 I"
  let ?c7 = "equin (Fq q) G1"
  have e: "V w (rapp I x y) \<longleftrightarrow> x = y" for w x y using I t(1) by simp
  have T0: "T ?c0" using t(1) by simp
  have Tphi: "T (?\<phi> y) \<longleftrightarrow> y = one" for y
    unfolding G1_def t(2) t(1) e by auto
  have T1: "T ?c1" using Tphi by simp
  have Timp: "T (imp (?\<phi> z) (eq z one))" for z
    unfolding t(3) t(1) Tphi by simp
  have Tu: "T (?u one)" using Timp unfolding t(5) by simp
  have T2: "T ?c2" using T1 Tu unfolding t(2) by simp
  have T3: "T ?c3" using T2 unfolding exu_def t(4) by blast
  have TF: "T (Fq q x) \<longleftrightarrow> x = one" for x
    using q unfolding Fq_def t(2) t(1) by simp
  have TA: "T (?A x)" for x
  proof (cases "x = one")
    case True
    thus ?thesis using T3 unfolding t(3) by simp
  next
    case False
    thus ?thesis unfolding t(3) TF by simp
  qed
  have T5: "T ?c5" using TA unfolding t(5) by simp
  have TFR: "T (conj (Fq q y) (rapp I y one)) \<longleftrightarrow> y = one" for y
    unfolding t(2) TF e by auto
  have TFU: "T (imp (conj (Fq q z) (rapp I z one)) (eq z one))" for z
    unfolding t(3) t(1) TFR by simp
  have TEU: "T (exu (\<lambda>y. conj (Fq q y) (rapp I y one)))"
  proof -
    have "T (conj (conj (Fq q one) (rapp I one one))
                   (alli (\<lambda>z. imp (conj (Fq q z) (rapp I z one)) (eq z one))))"
      using TFR TFU unfolding t(2) t(5) by simp
    thus ?thesis unfolding exu_def t(4) by blast
  qed
  have TB: "T (?B x)" for x
  proof (cases "x = one")
    case True
    thus ?thesis using TEU unfolding t(3) by simp
  next
    case False
    thus ?thesis unfolding t(3) G1_def t(1) by simp
  qed
  have TB': "T (alli ?B)" using TB unfolding t(5) by simp
  have T6: "T ?c6" using T5 TB' unfolding bij_def t(2) by simp
  have T7: "T ?c7" using T6 unfolding equin_def t(6) by blast
  text \<open>The seven grounding steps.\<close>
  have g1: "PG ?c0 ?c1"
    using conjI_g[OF cj T0 T0] unfolding G1_def I by simp
  have g2: "PG ?c1 ?c2" using conjI_g[OF cj T1 Tu] by blast
  have g3: "PG ?c2 ?c3"
    using exiI_g[OF ei, of "\<lambda>y. conj (?\<phi> y) (?u y)" one] T2 unfolding exu_def by simp
  have g4: "PG ?c3 ?c4" using impI_g[OF im T3, of "Fq q one"] by simp
  have g5: "PG ?c4 ?c5" using allI_g[OF al T5, of one] by simp
  have g6: "PG ?c5 ?c6"
    using conjI_g[OF cj T5 TB'] unfolding bij_def by blast
  have g7: "PG ?c6 ?c7" using exRI_g[OF er, of "bij (Fq q) G1" I] T6 unfolding equin_def by simp
  have trI: "PG x y \<Longrightarrow> PG y z \<Longrightarrow> PG x z" for x y z
    using tr unfolding TRANS_R_def by blast
  have up: "PG ?c0 ?c7" using trI[OF g1 trI[OF g2 trI[OF g3 trI[OF g4 trI[OF g5 trI[OF g6 g7]]]]]] .
  have down: "PG ?c7 ?c0"
    using ghp[unfolded GHP_R_def, rule_format, of "Fq q" G1] T7 nF nG by simp
  have nec0: "NEC ?c0" using NEC_eq[OF mc] .
  obtain w where "\<not> V w q" using nq unfolding NEC_def by blast
  hence nn: "\<not> NEC ?c7" using equin_false[OF mc] unfolding NEC_def by blast
  hence "?c7 \<noteq> ?c0" using nec0 by auto
  thus ?thesis using up down nec0 nn by blast
qed

end

section \<open>Part 3. Certificates: the hypotheses are jointly satisfiable\<close>

text \<open>Two worlds (True is actual), propositions are sets of worlds, partial ground holds
  between any two actual truths. q = {True} is true and contingent.\<close>

definition MDp :: "bool set \<Rightarrow> bool set \<Rightarrow> bool" where
  "MDp p r \<longleftrightarrow> True \<in> p \<and> True \<in> r"

lemma MD_certificate:
  "don_sig.CONJ_R (\<lambda>w p. w \<in> p) True (\<inter>) MDp
 \<and> don_sig.LAM_R (\<lambda>w p. w \<in> p) True (\<lambda>X t. X t) (\<lambda>\<phi>. \<phi>) MDp
 \<and> don_sig.EX2_R (\<lambda>w p. w \<in> p) True (\<lambda>\<Phi>. \<Union>X. \<Phi> X) MDp
 \<and> don_sig.TRANS_R MDp
 \<and> don_sig.BETA_ID_R (\<lambda>X t. X t) (\<lambda>\<phi>. \<phi> :: unit \<Rightarrow> bool set)
 \<and> don_sig.M_LAM (\<lambda>w p. w \<in> p) (\<lambda>X t. X t) (\<lambda>\<phi>. \<phi> :: unit \<Rightarrow> bool set)
 \<and> don_sig.M_EX2 (\<lambda>w p. w \<in> p) (\<lambda>\<Phi>. \<Union>X :: unit \<Rightarrow> bool set. \<Phi> X)
 \<and> don_sig.M_CONJ (\<lambda>w p. w \<in> p) (\<inter>)
 \<and> don_sig.M_SOME1 (\<lambda>w p. w \<in> p) (\<lambda>X t. X t) ()
 \<and> True \<in> {True} \<and> \<not> don_sig.NEC (\<lambda>w p. w \<in> p) {True}"
proof (intro conjI)
  show "don_sig.CONJ_R (\<lambda>w p. w \<in> p) True (\<inter>) MDp" unfolding don_sig.CONJ_R_def MDp_def by simp
  show "don_sig.LAM_R (\<lambda>w p. w \<in> p) True (\<lambda>X t. X t) (\<lambda>\<phi>. \<phi>) MDp"
    unfolding don_sig.LAM_R_def MDp_def by simp
  show "don_sig.EX2_R (\<lambda>w p. w \<in> p) True (\<lambda>\<Phi>. \<Union>X. \<Phi> X) MDp"
    unfolding don_sig.EX2_R_def MDp_def by auto
  show "don_sig.TRANS_R MDp" unfolding don_sig.TRANS_R_def MDp_def by simp
  show "don_sig.BETA_ID_R (\<lambda>X t. X t) (\<lambda>\<phi>. \<phi> :: unit \<Rightarrow> bool set)"
    unfolding don_sig.BETA_ID_R_def by simp
  show "don_sig.M_LAM (\<lambda>w p. w \<in> p) (\<lambda>X t. X t) (\<lambda>\<phi>. \<phi> :: unit \<Rightarrow> bool set)"
    unfolding don_sig.M_LAM_def by simp
  show "don_sig.M_EX2 (\<lambda>w p. w \<in> p) (\<lambda>\<Phi>. \<Union>X :: unit \<Rightarrow> bool set. \<Phi> X)"
    unfolding don_sig.M_EX2_def by simp
  show "don_sig.M_CONJ (\<lambda>w p. w \<in> p) (\<inter>)" unfolding don_sig.M_CONJ_def by simp
  show "don_sig.M_SOME1 (\<lambda>w p. w \<in> p) (\<lambda>X t. X t) ()"
    unfolding don_sig.M_SOME1_def by (intro allI exI[of _ "\<lambda>_. UNIV"]) simp
  show "True \<in> {True}" by simp
  show "\<not> don_sig.NEC (\<lambda>w p. w \<in> p) {True}" unfolding don_sig.NEC_def by blast
qed

text \<open>The same model with individuals, concepts and relations over unit; # is constant.
  The abbreviations name the model's constants.\<close>

abbreviation (input) "mV \<equiv> (\<lambda>w p. w \<in> p) :: bool \<Rightarrow> bool set \<Rightarrow> bool"
abbreviation (input) "mEq \<equiv> (\<lambda>x y :: unit. if x = y then UNIV else {}) :: unit \<Rightarrow> unit \<Rightarrow> bool set"
abbreviation (input) "mImp \<equiv> (\<lambda>p r. - p \<union> r) :: bool set \<Rightarrow> bool set \<Rightarrow> bool set"
abbreviation (input) "mEx \<equiv> (\<lambda>\<Phi>. \<Union>x. \<Phi> x) :: (unit \<Rightarrow> bool set) \<Rightarrow> bool set"
abbreviation (input) "mAll \<equiv> (\<lambda>\<Phi>. \<Inter>x. \<Phi> x) :: (unit \<Rightarrow> bool set) \<Rightarrow> bool set"
abbreviation (input) "mRapp \<equiv> (\<lambda>R x y. R x y) :: (unit \<Rightarrow> unit \<Rightarrow> bool set) \<Rightarrow> unit \<Rightarrow> unit \<Rightarrow> bool set"
abbreviation (input) "mExR \<equiv> (\<lambda>\<Psi>. \<Union>R. \<Psi> R) :: ((unit \<Rightarrow> unit \<Rightarrow> bool set) \<Rightarrow> bool set) \<Rightarrow> bool set"

lemma MZ_certificate:
  "zan_sig.CONJ_R mV True (\<inter>) MDp
 \<and> zan_sig.ALL_R mV True mAll MDp
 \<and> zan_sig.IMP_R mV True mImp MDp
 \<and> zan_sig.EXI_R mV True mEx MDp
 \<and> zan_sig.EXR_R mV True mExR MDp
 \<and> zan_sig.GHP_R mV True mEq (\<inter>) mImp mEx mAll mRapp mExR (\<lambda>w F. ()) MDp
 \<and> zan_sig.TRANS_R MDp
 \<and> zan_sig.REL_ID mEq mRapp
 \<and> zan_sig.M_CLASS mV mEq (\<inter>) mImp mEx mAll mExR
 \<and> mV True {True} \<and> \<not> zan_sig.NEC mV {True}"
proof (intro conjI)
  show "zan_sig.CONJ_R mV True (\<inter>) MDp" unfolding zan_sig.CONJ_R_def MDp_def by simp
  show "zan_sig.ALL_R mV True mAll MDp" unfolding zan_sig.ALL_R_def MDp_def by simp
  show "zan_sig.IMP_R mV True mImp MDp" unfolding zan_sig.IMP_R_def MDp_def by simp
  show "zan_sig.EXI_R mV True mEx MDp" unfolding zan_sig.EXI_R_def MDp_def by auto
  show "zan_sig.EXR_R mV True mExR MDp" unfolding zan_sig.EXR_R_def MDp_def by auto
  show "zan_sig.GHP_R mV True mEq (\<inter>) mImp mEx mAll mRapp mExR (\<lambda>w F. ()) MDp"
    unfolding zan_sig.GHP_R_def MDp_def by simp
  show "zan_sig.TRANS_R MDp" unfolding zan_sig.TRANS_R_def MDp_def by simp
  show "zan_sig.REL_ID mEq mRapp" unfolding zan_sig.REL_ID_def by (rule exI[of _ mEq]) simp
  show "zan_sig.M_CLASS mV mEq (\<inter>) mImp mEx mAll mExR" unfolding zan_sig.M_CLASS_def by simp
  show "mV True {True}" by simp
  show "\<not> zan_sig.NEC mV {True}" unfolding zan_sig.NEC_def by blast
qed

text \<open>With one = () and num = (\<lambda>w F. ()), the number premises of zanetti_mixed,
  num a (Fq q) = one and num a G1 = one, hold trivially, and q = {True} is true and not
  necessary; so every hypothesis of zanetti_mixed holds in this model.\<close>

text \<open>Non-vacuity: the two main theorems applied in the models.\<close>

interpretation MDi: don_sig "\<lambda>w p. w \<in> p" True "\<lambda>X t. X t" "\<lambda>\<phi>. \<phi> :: unit \<Rightarrow> bool set"
  "\<lambda>\<Phi>. \<Union>X. \<Phi> X" "(\<inter>)" MDp "()" .

corollary MD_donaldson_lam_instance:
  "MDp MDi.D (MDi.D \<inter> {True}) \<and> MDp (MDi.D \<inter> {True}) MDi.D
   \<and> MDi.NEC MDi.D \<and> \<not> MDi.NEC (MDi.D \<inter> {True})"
proof -
  have h: "MDi.CONJ_R" "MDi.LAM_R" "MDi.EX2_R" "MDi.TRANS_R" "MDi.M_LAM" "MDi.M_EX2"
    "MDi.M_CONJ" "MDi.M_SOME1" "True \<in> {True}" "\<not> MDi.NEC {True}"
    using MD_certificate by blast+
  show ?thesis using MDi.donaldson_mixed_lam[OF h] by blast
qed

corollary MD_donaldson_beta_instance:
  "MDp MDi.D (MDi.D \<inter> {True}) \<and> MDp (MDi.D \<inter> {True}) MDi.D
   \<and> MDi.NEC MDi.D \<and> \<not> MDi.NEC (MDi.D \<inter> {True})"
proof -
  have h: "MDi.CONJ_R" "MDi.EX2_R" "MDi.BETA_ID_R" "MDi.M_EX2"
    "MDi.M_CONJ" "MDi.M_SOME1" "True \<in> {True}" "\<not> MDi.NEC {True}"
    using MD_certificate by blast+
  show ?thesis using MDi.donaldson_mixed_beta_id[OF h] by blast
qed

interpretation MZi: zan_sig mV True mEq "(\<inter>)" mImp mEx mAll mRapp mExR "\<lambda>w F. ()" MDp "()" .

corollary MZ_zanetti_instance:
  "MDp (mEq () ()) (MZi.equin (MZi.Fq {True}) MZi.G1)
   \<and> MDp (MZi.equin (MZi.Fq {True}) MZi.G1) (mEq () ())
   \<and> MZi.NEC (mEq () ()) \<and> \<not> MZi.NEC (MZi.equin (MZi.Fq {True}) MZi.G1)"
proof -
  have h: "MZi.CONJ_R" "MZi.ALL_R" "MZi.IMP_R" "MZi.EXI_R" "MZi.EXR_R" "MZi.GHP_R"
    "MZi.TRANS_R" "MZi.REL_ID" "MZi.M_CLASS"
    using MZ_certificate by blast+
  have n: "(\<lambda>w F. ()) True (MZi.Fq {True}) = ()" "(\<lambda>w F. ()) True MZi.G1 = ()" by simp_all
  have q: "mV True {True}" "\<not> MZi.NEC {True}" using MZ_certificate by blast+
  show ?thesis using MZi.zanetti_mixed[OF h n q] by blast
qed

end
