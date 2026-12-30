theory Iterated_Cycle
  imports Iterated_Ground_Model
begin

text \<open>
  A cycle from a restricted generalization about ground (finding F29, registry 0.11.3-draft).
  It uses entries of the proposed family ITER; the existential premise for pgd is a hypothesis
  of the theorems, not a registry entry.

  Let a be a truth, sat k = {a}, app j = (p \<mapsto> pgd k p) and E = exq j, "for some p, a partly
  grounds p". Every principle is a hypothesis; there are no axioms.
\<close>

section \<open>The existential premise\<close>

text \<open>Three scopes of existential grounding for p \<mapsto> pgd k p. EXP1: k presents one truth.
  EXP_ne: k presents a non-empty plurality. EXP: every k, the scope at which ITER.EX is stated for grd.
  EXP1_part has partial ground in the conclusion.\<close>
definition ITER_EXP :: bool where
  "ITER_EXP \<longleftrightarrow> (\<forall>k j b. adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b) \<longrightarrow> G {app j b} (exq j))"
definition ITER_EXP_ne :: bool where
  "ITER_EXP_ne \<longleftrightarrow> (\<forall>k j b. sat k \<noteq> {} \<and> adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b)
      \<longrightarrow> G {app j b} (exq j))"
definition ITER_EXP1 :: bool where
  "ITER_EXP1 \<longleftrightarrow> (\<forall>k j a b. T a \<and> sat k = {a} \<and> adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b)
      \<longrightarrow> G {app j b} (exq j))"
definition ITER_EXP1_part :: bool where
  "ITER_EXP1_part \<longleftrightarrow> (\<forall>k j a b. T a \<and> sat k = {a} \<and> adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b)
      \<longrightarrow> PG (app j b) (exq j))"

lemma EXP_order:
  "EX_FULL \<Longrightarrow> ITER_EXP" "ITER_EXP \<Longrightarrow> ITER_EXP_ne" "ITER_EXP_ne \<Longrightarrow> ITER_EXP1"
  "ITER_EXP1 \<Longrightarrow> ITER_EXP1_part"
  unfolding EX_FULL_def ITER_EXP_def ITER_EXP_ne_def ITER_EXP1_def ITER_EXP1_part_def PG_def
  by blast+

section \<open>The argument as submitted, step by step\<close>

theorem cycle_as_submitted:
  assumes c3: "C3s" and cl: "CL_PROP" and fact: "FACT" and cb: "CONJ_BIN" and ss: "ITER_SS"
    and gg: "ITER_GG" and tr: "TRANS_P" and irr: "IRR_F" and ex: "ITER_EXP1"
  shows False
proof -
  obtain a where a: "T a" using CL_two[OF cl] by blast
  obtain k where k: "sat k = {a}" using C3s_sat[OF c3 cl] by blast
  obtain j where j: "app j = (\<lambda>p. pgd k p)" "adm j" using C3s_fun[OF c3] by blast
  let ?E = "exq j"
  have inst: "G {pgd k b} ?E" if "T (pgd k b)" for b
    using ex a k j that unfolding ITER_EXP1_def by metis
  \<comment> \<open>1. {a} grounds a \<and> a; SS and FACT make a \<prec> (a \<and> a) true; it grounds E.\<close>
  have "G {a, a} (conj a a)" using cb a unfolding CONJ_BIN_def by blast
  hence "G (sat k) (conj a a)" using k by simp
  hence "G {grd k (conj a a)} (pgd k (conj a a))" using ss unfolding ITER_SS_def by blast
  hence "T (pgd k (conj a a))" using fact unfolding FACT_def by blast
  hence "T ?E" using inst fact unfolding FACT_def by blast
  \<comment> \<open>2. {a, E} grounds c = a \<and> E.\<close>
  hence g2: "G {a, ?E} (conj a ?E)" using cb a unfolding CONJ_BIN_def by blast
  obtain f where f: "sat f = {a, ?E}" using C3s_sat[OF c3 cl] by blast
  \<comment> \<open>3. SS and GG.\<close>
  have g3: "G {grd f (conj a ?E)} (pgd k (conj a ?E))"
    using ss g2 f k unfolding ITER_SS_def by simp
  have "G (sat f) (conj a ?E)" using g2 f by simp
  hence "PPG (sat f) (grd f (conj a ?E))" using gg unfolding ITER_GG_def by blast
  hence p1: "PG ?E (grd f (conj a ?E))" using PPG_PG f by blast
  \<comment> \<open>4. a \<prec> c is true and an instance of E.\<close>
  have "T (pgd k (conj a ?E))" using g3 fact unfolding FACT_def by blast
  hence g4: "G {pgd k (conj a ?E)} ?E" by (rule inst)
  \<comment> \<open>5. The cycle.\<close>
  have "PG (grd f (conj a ?E)) (pgd k (conj a ?E))" "PG (pgd k (conj a ?E)) ?E"
    using g3 g4 unfolding PG_def by blast+
  hence "PG ?E ?E" using p1 tr unfolding TRANS_P_def by blast
  thus False using IRR_F_PG[OF irr] by blast
qed

section \<open>What the argument turns on\<close>

text \<open>The core, for one fixed E and with every premise used at an instance. Whatever helps a
  to ground anything partly grounds E. No comprehension, no truth of E, no conjunction, no
  FACT; the existential premise is partial and its truth condition is a hypothesis.\<close>
theorem cofactor_absorbed:
  assumes ss: "ITER_SS" and gg: "ITER_GG" and tr: "TRANS_P"
    and g: "G (sat f) c" and sub: "sat k \<subseteq> sat f" and x: "x \<in> sat f"
    and ex: "PG (pgd k c) e"
  shows "PG x e"
proof -
  have "PG x (grd f c)" using gg g x PPG_PG unfolding ITER_GG_def by blast
  moreover have "PG (grd f c) (pgd k c)" using ss g sub unfolding ITER_SS_def PG_def by blast
  ultimately show ?thesis using ex tr unfolding TRANS_P_def by blast
qed

text \<open>A strengthening of Litland's Prop. 2.1 to the generalization: a and E never together
  help to ground anything. Conjunction enters only as a case in which they do.\<close>
theorem no_joint_ground:
  assumes "C3s" "CL_PROP" "FACT" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F" "ITER_EXP1_part"
    and a: "T a" and k: "sat k = {a}" and j: "app j = (\<lambda>p. pgd k p)" "adm j"
  shows "\<not> PPG {a, exq j} c"
proof
  assume "PPG {a, exq j} c"
  then obtain \<Gamma> where g: "G (\<Gamma> \<union> {a, exq j}) c" unfolding PPG_def by blast
  obtain f where f: "sat f = \<Gamma> \<union> {a, exq j}" using C3s_sat[OF assms(1,2)] by blast
  have gf: "G (sat f) c" using g f by simp
  have sub: "sat k \<subseteq> sat f" using f k by simp
  have "G {grd f c} (pgd k c)" using assms(4) gf sub unfolding ITER_SS_def by blast
  hence "T (app j c)" using assms(3) j unfolding FACT_def by simp
  hence "PG (pgd k c) (exq j)" using assms(8) a k j unfolding ITER_EXP1_part_def by metis
  hence "PG (exq j) (exq j)"
    using cofactor_absorbed[OF assms(4,5,6) gf sub] f by blast
  thus False using IRR_F_PG[OF assms(7)] by blast
qed

text \<open>With conjunction, every truth partly grounds E. So E behaves as Kr\"amer's \<exists>p p does,
  although only propositions of the form a \<prec> p are its instances. IRR.F is not used.\<close>
theorem every_truth_absorbed:
  assumes "C3s" "CL_PROP" "FACT" "ITER_SS" "ITER_GG" "TRANS_P" "ITER_EXP1_part" "CONJ_BIN"
    and a: "T a" and k: "sat k = {a}" and j: "app j = (\<lambda>p. pgd k p)" "adm j" and x: "T x"
  shows "PG x (exq j)"
proof -
  have g: "G {a, x} (conj a x)" using assms(8) a x unfolding CONJ_BIN_def by blast
  obtain f where f: "sat f = {a, x}" using C3s_sat[OF assms(1,2)] by blast
  have gf: "G (sat f) (conj a x)" using g f by simp
  have sub: "sat k \<subseteq> sat f" using f k by simp
  have "G {grd f (conj a x)} (pgd k (conj a x))" using assms(4) gf sub unfolding ITER_SS_def by blast
  hence "T (app j (conj a x))" using assms(3) j unfolding FACT_def by simp
  hence "PG (pgd k (conj a x)) (exq j)" using assms(7) a k j unfolding ITER_EXP1_part_def by metis
  thus ?thesis using cofactor_absorbed[OF assms(4,5,6) gf sub] f by blast
qed

section \<open>Relation to F27\<close>

text \<open>Without irreflexivity: E \<prec> E \<and> q and E \<and> q \<prec> E for every truth q, the pair of F27 with
  E = \<exists>p(a \<prec> p) in place of \<exists>p p.\<close>
theorem f27_pair:
  assumes "C3s" "CL_PROP" "FACT" "ITER_SS" "ITER_GG" "TRANS_P" "ITER_EXP1_part" "CONJ_BIN"
    and a: "T a" and k: "sat k = {a}" and j: "app j = (\<lambda>p. pgd k p)" "adm j" and q: "T q"
  shows "PG (exq j) (conj (exq j) q) \<and> PG (conj (exq j) q) (exq j)"
proof -
  note ab = every_truth_absorbed[OF assms(1-8) a k j]
  have "PG a (exq j)" by (rule ab[OF a])
  hence E: "T (exq j)" using assms(3) unfolding PG_def FACT_def by blast
  hence "G {exq j, q} (conj (exq j) q)" using assms(8) q unfolding CONJ_BIN_def by blast
  hence 1: "PG (exq j) (conj (exq j) q)" and "T (conj (exq j) q)"
    using assms(3) unfolding PG_def FACT_def by blast+
  thus ?thesis using ab by blast
qed

text \<open>So antisymmetry in place of irreflexivity gives F27's collapse: conjoining any truth
  with E gives E back.\<close>
corollary f27_collapse:
  assumes "C3s" "CL_PROP" "FACT" "ITER_SS" "ITER_GG" "TRANS_P" "ITER_EXP1_part" "CONJ_BIN"
    "ASYM_ANTI"
    and a: "T a" and k: "sat k = {a}" and j: "app j = (\<lambda>p. pgd k p)" "adm j" and q: "T q"
  shows "conj (exq j) q = exq j"
  using f27_pair[OF assms(1-8) a k j q] assms(9) unfolding ASYM_ANTI_def by metis

section \<open>Variants\<close>

text \<open>Any rule that lets a and E ground something together serves in place of CONJ.BIN. With
  Fine's joint disjunction rule Litland's own sentence a \<or> \<exists>p(a \<prec> p) gives the cycle, without
  Amalgamation as a general principle.\<close>
theorem cycle_disj_both:
  assumes "C3s" "CL_PROP" "FACT" "DISJ_BOTH" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F" "ITER_EXP1"
  shows False
proof -
  obtain a where a: "T a" using CL_two[OF assms(2)] by blast
  obtain k where k: "sat k = {a}" using C3s_sat[OF assms(1,2)] by blast
  obtain j where j: "app j = (\<lambda>p. pgd k p)" "adm j" using C3s_fun[OF assms(1)] by blast
  have "G {a, a} (disj a a)" using assms(4) a unfolding DISJ_BOTH_def by blast
  hence "G (sat k) (disj a a)" using k by simp
  hence "G {grd k (disj a a)} (pgd k (disj a a))" using assms(5) unfolding ITER_SS_def by blast
  hence "T (app j (disj a a))" using assms(3) j unfolding FACT_def by simp
  hence "G {app j (disj a a)} (exq j)" using assms(9) a k j unfolding ITER_EXP1_def by metis
  hence "T (exq j)" using assms(3) unfolding FACT_def by blast
  hence "G {a, exq j} (disj a (exq j))" using assms(4) a unfolding DISJ_BOTH_def by blast
  hence "PPG {a, exq j} (disj a (exq j))" by (rule G_PPG)
  thus False
    using no_joint_ground[OF assms(1-3,5-8) EXP_order(4)[OF assms(9)] a k j] by blast
qed

text \<open>FACT can be exchanged for the introduction half of the truth clauses together with the
  truth clause of the quantifier.\<close>
theorem cycle_truth_clauses:
  assumes c3: "C3s" and cl: "CL_PROP" and tin: "ITER_T_IN" and cq: "CL_QUANT" and cb: "CONJ_BIN"
    and ss: "ITER_SS" and gg: "ITER_GG" and tr: "TRANS_P" and irr: "IRR_F" and ex: "ITER_EXP1_part"
  shows False
proof -
  obtain a where a: "T a" using CL_two[OF cl] by blast
  obtain k where k: "sat k = {a}" using C3s_sat[OF c3 cl] by blast
  obtain j where j: "app j = (\<lambda>p. pgd k p)" "adm j" using C3s_fun[OF c3] by blast
  have tp: "T (pgd k c)" if "G \<Gamma> c" "a \<in> \<Gamma>" for \<Gamma> c
  proof -
    have "\<Gamma> \<union> sat k = \<Gamma>" using that(2) k by auto
    hence "PPG (sat k) c" using that(1) unfolding PPG_def by metis
    thus ?thesis using tin unfolding ITER_T_IN_def by blast
  qed
  have "G {a, a} (conj a a)" using cb a unfolding CONJ_BIN_def by blast
  hence "T (app j (conj a a))" using tp j by simp
  hence E: "T (exq j)" using cq unfolding CL_QUANT_def by blast
  hence g: "G {a, exq j} (conj a (exq j))" using cb a unfolding CONJ_BIN_def by blast
  obtain f where f: "sat f = {a, exq j}" using C3s_sat[OF c3 cl] by blast
  have gf: "G (sat f) (conj a (exq j))" using g f by simp
  have sub: "sat k \<subseteq> sat f" using f k by simp
  have "T (app j (conj a (exq j)))" using tp g j by simp
  hence "PG (pgd k (conj a (exq j))) (exq j)" using ex a k j unfolding ITER_EXP1_part_def by metis
  hence "PG (exq j) (exq j)" using cofactor_absorbed[OF ss gg tr gf sub] f by blast
  thus False using IRR_F_PG[OF irr] by blast
qed

section \<open>Two shorter cycles, with no connective at all\<close>

text \<open>If the existential premise covers every plurality, the empty one included, CONJ.BIN is
  not needed and one grounding fact suffices. With sat k = {}, pgd k p says that p has a ground
  (PPG {} p). Let S = "something has a ground" and i = "S has a ground". Then i grounds S; so
  i \<prec> ({i} < S) \<prec> i.\<close>
theorem something_is_grounded_empty:
  assumes "C3s" "CL_PROP" "FACT" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F" "ITER_EXP" "N1"
  shows False
proof -
  obtain k where k: "sat k = {}" using C3s_sat[OF assms(1,2)] by blast
  obtain j where j: "app j = (\<lambda>p. pgd k p)" "adm j" using C3s_fun[OF assms(1)] by blast
  have up: "G {pgd k c} (exq j)" if g: "G \<Gamma> c" for \<Gamma> c
  proof -
    obtain f where f: "sat f = \<Gamma>" using C3s_sat[OF assms(1,2)] by blast
    have "G {grd f c} (pgd k c)" using assms(4) g f k unfolding ITER_SS_def by simp
    hence "T (app j c)" using assms(3) j unfolding FACT_def by simp
    hence "G {app j c} (exq j)" using assms(8) j unfolding ITER_EXP_def by blast
    thus ?thesis using j by simp
  qed
  obtain \<Gamma> r where "G \<Gamma> r" using assms(9) unfolding N1_def by blast
  hence g1: "G {pgd k r} (exq j)" by (rule up)
  hence g2: "G {pgd k (exq j)} (exq j)" by (rule up)
  obtain f where f: "sat f = {pgd k (exq j)}" using C3s_sat[OF assms(1,2)] by blast
  have gf: "G (sat f) (exq j)" using g2 f by simp
  have "PG (pgd k (exq j)) (grd f (exq j))"
    using assms(5) gf f PPG_PG unfolding ITER_GG_def by blast
  moreover have "G {grd f (exq j)} (pgd k (exq j))"
    using assms(4) gf k unfolding ITER_SS_def by simp
  hence "PG (grd f (exq j)) (pgd k (exq j))" unfolding PG_def by blast
  ultimately show False using assms(6) IRR_F_PG[OF assms(7)] unfolding TRANS_P_def by blast
qed

text \<open>The same cycle without the empty plurality, by quantifying into the position of the
  ground as well. u p presents {p}; D q = exq (d q) is \<exists>x(x \<prec> q), and S = exq s is
  \<exists>q\<exists>x(x \<prec> q), "something is partly grounded in something". The two existential premises are
  the instances for x \<mapsto> (x \<prec> q) and q \<mapsto> \<exists>x(x \<prec> q).\<close>
theorem something_is_grounded:
  assumes "C3s" "CL_PROP" "FACT" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F"
    and n: "\<exists>p r. PG p r"
    and u: "\<And>p. sat (u p) = {p}"
    and d: "\<And>q. app (d q) = (\<lambda>x. pgd (u x) q)" and s: "app s = (\<lambda>q. exq (d q))"
    and exd: "\<And>q x. T (app (d q) x) \<Longrightarrow> G {app (d q) x} (exq (d q))"
    and exs: "\<And>q. T (app s q) \<Longrightarrow> G {app s q} (exq s)"
  shows False
proof -
  let ?S = "exq s"
  have up: "G {pgd (u x) q} (exq (d q)) \<and> G {exq (d q)} ?S" if pg: "PG x q" for x q
  proof -
    obtain \<Gamma> where g: "x \<in> \<Gamma>" "G \<Gamma> q" using pg unfolding PG_def by blast
    obtain f where f: "sat f = \<Gamma>" using C3s_sat[OF assms(1,2)] by blast
    have "G {grd f q} (pgd (u x) q)" using assms(4) g f u[of x] unfolding ITER_SS_def by simp
    hence "T (app (d q) x)" using assms(3) d[of q] unfolding FACT_def by simp
    hence 1: "G {app (d q) x} (exq (d q))" by (rule exd)
    hence "T (app s q)" using assms(3) s unfolding FACT_def by simp
    hence "G {app s q} ?S" by (rule exs)
    thus ?thesis using 1 d[of q] s by simp
  qed
  let ?i = "exq (d ?S)"
  obtain p r where "PG p r" using n by blast
  hence "G {exq (d r)} ?S" using up by blast
  hence "PG (exq (d r)) ?S" unfolding PG_def by blast
  hence i: "G {?i} ?S" using up by blast
  hence "PG ?i ?S" unfolding PG_def by blast
  hence "G {pgd (u ?i) ?S} ?i" using up by blast
  hence p3: "PG (pgd (u ?i) ?S) ?i" unfolding PG_def by blast
  have gf: "G (sat (u ?i)) ?S" using i u[of ?i] by simp
  have p1: "PG ?i (grd (u ?i) ?S)"
    using assms(5) gf u[of ?i] PPG_PG unfolding ITER_GG_def by blast
  have p2: "PG (grd (u ?i) ?S) (pgd (u ?i) ?S)"
    using assms(4) gf unfolding ITER_SS_def PG_def by blast
  show False using p1 p2 p3 assms(6) IRR_F_PG[OF assms(7)] unfolding TRANS_P_def by blast
qed

text \<open>The functions u, d and s exist at C3s, so the theorem is not vacuous there.\<close>
lemma something_is_grounded_functions:
  assumes "C3s" "CL_PROP"
  shows "\<exists>u d s. (\<forall>p. sat (u p) = {p}) \<and> (\<forall>q. app (d q) = (\<lambda>x. pgd (u x) q) \<and> adm (d q))
    \<and> app s = (\<lambda>q. exq (d q)) \<and> adm s"
proof -
  have "\<forall>p. \<exists>f. sat f = {p}" using C3s_sat[OF assms] by blast
  then obtain u where u: "\<forall>p. sat (u p) = {p}" by metis
  have "\<forall>q. \<exists>g. app g = (\<lambda>x. pgd (u x) q) \<and> adm g" using C3s_fun[OF assms(1)] by blast
  then obtain d where d: "\<forall>q. app (d q) = (\<lambda>x. pgd (u x) q) \<and> adm (d q)" by metis
  obtain s where "app s = (\<lambda>q. exq (d q))" "adm s" using C3s_fun[OF assms(1)] by blast
  thus ?thesis using u d by blast
qed

end
