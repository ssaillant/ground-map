theory Iterated_Ground
  imports Principles
begin

text \<open>
  Proposed family ITER (registry 0.10.0-draft, decision D26; revised 0.10.1-draft, D27):
  propositions about ground.
  Not adopted; not in scripts/driver.py.

  Two new constants. grd f q is the proposition that the satisfiers of f fully ground q;
  pgd f q is the proposition that the satisfiers of f partially ground q, partial ground
  with many propositions on the left as in Litland 2018 (preprint p. 2 and fn. 2). As
  everywhere in the signature, a plurality is presented by a propositional function
  (its satisfiers, sat f = {p. T (app f p)}, as for bigconj in CONJ.INF; D27), never by a constant of type prp set => prp; so HOL's set
  comprehension alone yields no Cantor argument, and which pluralities have ground
  propositions is governed by COMP. The formula layer has no constructor for these
  constants yet: the functions used below exist at C3s, not at C2 or C3d.

  Validation: Litland 2018 Props. 2.1-2.3 (p. 4) and his SQ case (sect. 3, p. 5),
  and Elgin's Cantor argument (The Grounds of Nonground, sect. 8, pp. 19-22) against
  structural individuation of ground propositions. Nothing here is an axiom.
\<close>

consts
  grd :: "pfun \<Rightarrow> prp \<Rightarrow> prp"
  pgd :: "pfun \<Rightarrow> prp \<Rightarrow> prp"

text \<open>Plural partial ground (Litland p. 2): \<Delta> \<prec> q iff some \<Gamma> has \<Gamma>, \<Delta> < q.\<close>
definition PPG :: "prp set \<Rightarrow> prp \<Rightarrow> bool" where
  "PPG \<Delta> q \<longleftrightarrow> (\<exists>\<Gamma>. G (\<Gamma> \<union> \<Delta>) q)"

lemma PPG_PG: "PPG \<Delta> q \<Longrightarrow> p \<in> \<Delta> \<Longrightarrow> PG p q"
  unfolding PPG_def PG_def by blast

lemma G_PPG: "G \<Gamma> q \<Longrightarrow> PPG \<Gamma> q"
  unfolding PPG_def by (rule exI[of _ "{}"]) simp

lemma PG_PPG_single: "PPG {p} q \<longleftrightarrow> PG p q"
  unfolding PPG_def PG_def
proof
  assume "\<exists>\<Gamma>. G (\<Gamma> \<union> {p}) q"
  then obtain \<Gamma> where "G (\<Gamma> \<union> {p}) q" by blast
  thus "\<exists>\<Gamma>. p \<in> \<Gamma> \<and> G \<Gamma> q" by blast
next
  assume "\<exists>\<Gamma>. p \<in> \<Gamma> \<and> G \<Gamma> q"
  then obtain \<Gamma> where "p \<in> \<Gamma>" "G \<Gamma> q" by blast
  hence "G (\<Gamma> \<union> {p}) q" by (simp add: insert_absorb)
  thus "\<exists>\<Gamma>. G (\<Gamma> \<union> {p}) q" by blast
qed

section \<open>Entries\<close>

text \<open>ITER.T - truth clauses (the family's core; factive, since G is).\<close>
definition ITER_T :: bool where
  "ITER_T \<longleftrightarrow> (\<forall>f q. T (grd f q) \<longleftrightarrow> G (sat f) q) \<and> (\<forall>f q. T (pgd f q) \<longleftrightarrow> PPG (sat f) q)"

text \<open>ITER.T.IN and ITER.T.OUT - the two halves of ITER.T (D27). IN: a ground
  proposition is true if its ground obtains. OUT: it is true only if its ground obtains;
  with FACT, OUT is what makes ground propositions factive (their truth implies the truth
  of the grounds and of the groundee). IN alone leaves open that a ground proposition is
  true although its ground does not obtain.\<close>
definition ITER_T_IN :: bool where
  "ITER_T_IN \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> T (grd f q)) \<and> (\<forall>f q. PPG (sat f) q \<longrightarrow> T (pgd f q))"

definition ITER_T_OUT :: bool where
  "ITER_T_OUT \<longleftrightarrow> (\<forall>f q. T (grd f q) \<longrightarrow> G (sat f) q) \<and> (\<forall>f q. T (pgd f q) \<longrightarrow> PPG (sat f) q)"

lemma ITER_T_split: "ITER_T \<longleftrightarrow> ITER_T_IN \<and> ITER_T_OUT"
  unfolding ITER_T_def ITER_T_IN_def ITER_T_OUT_def by blast

lemma ITER_T_OUT_factive:
  assumes "FACT" "ITER_T_OUT" "T (grd f q)"
  shows "T q \<and> (\<forall>p\<in>sat f. T p)"
  using assms unfolding FACT_def ITER_T_OUT_def by blast

text \<open>ITER.SS - Strong Subsumption, (\<Gamma>, \<Delta> < \<psi>) < (\<Delta> \<prec> \<psi>) (Litland Figure 1, p. 3).\<close>
definition ITER_SS :: bool where
  "ITER_SS \<longleftrightarrow> (\<forall>f g q. G (sat f) q \<and> sat g \<subseteq> sat f \<longrightarrow> G {grd f q} (pgd g q))"

text \<open>ITER.GG - \<Gamma> < \<phi> / \<Gamma> \<prec> (\<Gamma> < \<phi>) (Litland Figure 1, p. 3; his fn. 6 names
  Bennett 2011, deRosset 2013, Litland 2017, Dasgupta 2014, Rosen 2010).\<close>
definition ITER_GG :: bool where
  "ITER_GG \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> PPG (sat f) (grd f q))"

text \<open>ITER.GGP - GG+, \<Gamma> < \<phi> / \<Gamma>, \<phi> \<prec> (\<Gamma> < \<phi>) (Litland Figure 1; fn. 8 credits Raven 2009).\<close>
definition ITER_GGP :: bool where
  "ITER_GGP \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> PPG (insert q (sat f)) (grd f q))"

text \<open>ITER.STRUCT - ground propositions are individuated by their plurality and
  their groundee (Elgin p. 19: "a different ... fact for every plurality").\<close>
definition ITER_STRUCT :: bool where
  "ITER_STRUCT \<longleftrightarrow> (\<forall>f g q r. (grd f q = grd g r \<longrightarrow> sat f = sat g \<and> q = r)
                           \<and> (pgd f q = pgd g r \<longrightarrow> sat f = sat g \<and> q = r))"

text \<open>ITER.EXT - extensionality: functions with the same satisfiers present the same
  ground proposition (D28). Optional: not part of the family's core, and no target assumes
  it. With ITER.STRUCT it makes a ground proposition a function of exactly its plurality and
  groundee (ITER_EXT_STRUCT).\<close>
definition ITER_EXT :: bool where
  "ITER_EXT \<longleftrightarrow> (\<forall>f g q. sat f = sat g \<longrightarrow> grd f q = grd g q \<and> pgd f q = pgd g q)"

lemma ITER_EXT_STRUCT:
  assumes "ITER_EXT" "ITER_STRUCT"
  shows "grd f q = grd g r \<longleftrightarrow> sat f = sat g \<and> q = r"
    and "pgd f q = pgd g r \<longleftrightarrow> sat f = sat g \<and> q = r"
  using assms unfolding ITER_EXT_def ITER_STRUCT_def by metis+

text \<open>ITER.EX - existential grounding for the functions p \<mapsto> grd k p only: a true ground
  proposition grounds the existential generalization over its groundee (0.11.1-draft).
  EX.FULL implies it. It is what the SQ case below needs of sentential \<exists>-grounding; EX.FULL
  itself is not available there, because Kr\"amer's puzzle refutes it at C3s
  (EX_FULL_C3s_refuted).\<close>
definition ITER_EX :: bool where
  "ITER_EX \<longleftrightarrow> (\<forall>k h a. adm h \<and> app h = (\<lambda>p. grd k p) \<and> T (app h a) \<longrightarrow> G {app h a} (exq h))"

lemma EX_FULL_ITER_EX: "EX_FULL \<Longrightarrow> ITER_EX"
  unfolding EX_FULL_def ITER_EX_def by blast

section \<open>Comprehension supplies every plurality\<close>

lemma CL_two: "CL_PROP \<Longrightarrow> \<exists>t u. T t \<and> \<not> T u"
proof -
  assume c: "CL_PROP"
  show ?thesis
  proof (cases "T (atom 0)")
    case True thus ?thesis using c unfolding CL_PROP_def by (metis)
  next
    case False thus ?thesis using c unfolding CL_PROP_def by (metis)
  qed
qed

text \<open>Presenting a given plurality X as sat f needs a function true exactly on X,
  hence one truth and one untruth; CL.PROP supplies them. This is why Props. 2.1-2.3
  below assume CL_PROP (D27).\<close>

lemma C3s_sat:
  assumes "C3s" "CL_PROP" shows "\<exists>f. sat f = X"
proof -
  obtain t u where tu: "T t" "\<not> T u" using CL_two[OF assms(2)] by blast
  define h where "h = (\<lambda>p. if p \<in> X then t else u)"
  obtain f where "app f = h" using assms(1) unfolding C3s_def by blast
  hence "sat f = X" unfolding sat_def h_def using tu by auto
  thus ?thesis by blast
qed

lemma C3s_fun: "C3s \<Longrightarrow> \<exists>f. app f = h \<and> adm f"
  unfolding C3s_def by blast

lemma IRR_F_PG: "IRR_F \<Longrightarrow> \<not> PG c c"
  unfolding IRR_F_def PG_def by blast

section \<open>Litland 2018, Propositions 2.1-2.3 (preprint p. 4)\<close>

text \<open>Prop. 2.1: with Strong Subsumption and GG, for no \<phi>, \<psi> do we have
  (\<phi>, (\<phi> \<prec> \<psi>)) \<prec> \<psi>. Here \<phi> \<prec> \<psi> is pgd g \<psi> with sat g = {\<phi>}. Litland's
  Transitivity, Subsumption and Non-circularity are TRANS.P, the definition of PG
  from PPG, and IRR.F.\<close>

theorem litland_prop21:
  assumes "C3s" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F" and cl: "CL_PROP" and g: "sat g = {\<phi>}"
  shows "\<not> PPG {\<phi>, pgd g \<psi>} \<psi>"
proof
  assume "PPG {\<phi>, pgd g \<psi>} \<psi>"
  then obtain \<Gamma> where G0: "G (\<Gamma> \<union> {\<phi>, pgd g \<psi>}) \<psi>" unfolding PPG_def by blast
  have ne: "\<Gamma> \<union> {\<phi>, pgd g \<psi>} \<noteq> {}" by simp
  obtain f where f: "sat f = \<Gamma> \<union> {\<phi>, pgd g \<psi>}" using C3s_sat[OF assms(1) cl] by blast
  have Gf: "G (sat f) \<psi>" using G0 f by simp
  have sub: "sat g \<subseteq> sat f" using f g by auto
  have "G {grd f \<psi>} (pgd g \<psi>)" using assms(2) Gf sub unfolding ITER_SS_def by blast
  hence p1: "PG (grd f \<psi>) (pgd g \<psi>)" unfolding PG_def by blast
  have "PPG (sat f) (grd f \<psi>)" using assms(3) Gf unfolding ITER_GG_def by blast
  hence p2: "PG (pgd g \<psi>) (grd f \<psi>)" using PPG_PG f by blast
  have "PG (pgd g \<psi>) (pgd g \<psi>)" using assms(4) p1 p2 unfolding TRANS_P_def by blast
  thus False using IRR_F_PG[OF assms(5)] by blast
qed

text \<open>Prop. 2.2: with Strong Subsumption, GG and Amalgamation, for no \<phi>, \<psi> do
  we have (\<phi> \<prec> \<psi>) \<prec> \<psi>. Amalgamation is used for two grounds only (AMALG.FIN).
  Factivity of the partial-ground proposition comes from FACT and ITER.T.OUT (only that half of ITER.T is used; D27).\<close>

theorem litland_prop22:
  assumes "C3s" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F" "AMALG_FIN" "FACT" "ITER_T_OUT"
    and cl: "CL_PROP" and g: "sat g = {\<phi>}"
  shows "\<not> PG (pgd g \<psi>) \<psi>"
proof
  assume "PG (pgd g \<psi>) \<psi>"
  then obtain \<Gamma> where in\<Gamma>: "pgd g \<psi> \<in> \<Gamma>" and G1: "G \<Gamma> \<psi>" unfolding PG_def by blast
  have "T (pgd g \<psi>)" using assms(7) G1 in\<Gamma> unfolding FACT_def by blast
  hence "PPG {\<phi>} \<psi>" using assms(8) g unfolding ITER_T_OUT_def by metis
  then obtain \<Delta> where G2: "G (\<Delta> \<union> {\<phi>}) \<psi>" unfolding PPG_def by blast
  have G3: "G (\<Gamma> \<union> (\<Delta> \<union> {\<phi>})) \<psi>" using assms(6) G1 G2 unfolding AMALG_FIN_def by blast
  have "\<Gamma> \<union> (\<Delta> \<union> {\<phi>}) = (\<Gamma> \<union> \<Delta>) \<union> {\<phi>, pgd g \<psi>}" using in\<Gamma> by auto
  hence "PPG {\<phi>, pgd g \<psi>} \<psi>" using G3 unfolding PPG_def by metis
  thus False using litland_prop21[OF assms(1-5) cl g] by blast
qed

text \<open>Prop. 2.3: with GG+ and Strong Subsumption, for no \<phi>, \<psi> do we have
  (\<phi> \<prec> \<psi>) \<prec> \<psi>.\<close>

theorem litland_prop23:
  assumes "C3s" "ITER_SS" "ITER_GGP" "TRANS_P" "IRR_F" "FACT" "ITER_T_OUT"
    and cl: "CL_PROP" and g: "sat g = {\<phi>}"
  shows "\<not> PG (pgd g \<psi>) \<psi>"
proof
  assume pg: "PG (pgd g \<psi>) \<psi>"
  then obtain \<Gamma>0 where in0: "pgd g \<psi> \<in> \<Gamma>0" and G0: "G \<Gamma>0 \<psi>" unfolding PG_def by blast
  have "T (pgd g \<psi>)" using assms(6) G0 in0 unfolding FACT_def by blast
  hence "PPG {\<phi>} \<psi>" using assms(7) g unfolding ITER_T_OUT_def by metis
  then obtain \<Gamma> where G1: "G (\<Gamma> \<union> {\<phi>}) \<psi>" unfolding PPG_def by blast
  have ne: "\<Gamma> \<union> {\<phi>} \<noteq> {}" by simp
  obtain f where f: "sat f = \<Gamma> \<union> {\<phi>}" using C3s_sat[OF assms(1) cl] by blast
  have Gf: "G (sat f) \<psi>" using G1 f by simp
  have "PPG (insert \<psi> (sat f)) (grd f \<psi>)" using assms(3) Gf unfolding ITER_GGP_def by blast
  hence p1: "PG \<psi> (grd f \<psi>)" using PPG_PG by blast
  have "G {grd f \<psi>} (pgd g \<psi>)" using assms(2) Gf f g unfolding ITER_SS_def by auto
  hence p2: "PG (grd f \<psi>) (pgd g \<psi>)" unfolding PG_def by blast
  have "PG \<psi> (pgd g \<psi>)" using assms(4) p1 p2 unfolding TRANS_P_def by blast
  hence "PG \<psi> \<psi>" using assms(4) pg unfolding TRANS_P_def by blast
  thus False using IRR_F_PG[OF assms(5)] by blast
qed

section \<open>Litland 2018, sect. 3 (preprint p. 5): the case SQ\<close>

text \<open>(SQ) = 0 = 0 \<or> \<exists>p(0 = 0 < p). Here a is any truth (Litland's 0 = 0), k a
  function whose only satisfier is a, h the function p \<mapsto> grd k p, and SQ is
  disj a (exq h). Litland's conclusion (0 = 0 < SQ) < SQ is litland_SQ. He uses
  \<or>-grounding, the sentential \<exists>-grounding and transitivity of full ground
  (DISJ.ONE, ITER.EX, TRANS.CUT here). Until 0.11.0-draft the \<exists>-premise was EX.FULL. With
  IRR.F and any truth those premises are inconsistent, by Kr\"amer's puzzle alone
  (EX_FULL_C3s_refuted): the theorem was then true but said nothing about an irreflexive
  ground. Only the instance of \<exists>-grounding for h is used, so ITER.EX suffices, and with it
  the premises have a model with IRR.F (Iterated_Ground_Model.thy).\<close>

text \<open>Kr\"amer's puzzle at C3s: take app f = id. A truth a makes \<exists>p p true, so \<exists>p p is a true
  instance of itself and grounds itself.\<close>
theorem EX_FULL_C3s_refuted:
  assumes "C3s" "FACT" "EX_FULL" "IRR_F" "CL_PROP"
  shows False
proof -
  obtain a where a: "T a" using CL_two[OF assms(5)] by blast
  obtain f where f: "app f = (\<lambda>p. p)" "adm f" using C3s_fun[OF assms(1)] by blast
  have ex: "T b \<Longrightarrow> G {b} (exq f)" for b
    using assms(3) f unfolding EX_FULL_def by (metis (no_types))
  have "T (exq f)" using ex[OF a] assms(2) unfolding FACT_def by blast
  hence "G {exq f} (exq f)" by (rule ex)
  thus False using assms(4) unfolding IRR_F_def by blast
qed

theorem litland_SQ:
  assumes "C3s" "FACT" "ITER_T_IN" "DISJ_ONE" "ITER_EX" "TRANS_CUT"
    and a: "T a" and k: "sat k = {a}" and h: "app h = (\<lambda>p. grd k p)" "adm h"
  shows "G {grd k (disj a (exq h))} (disj a (exq h))"
proof -
  let ?SQ = "disj a (exq h)"
  have G1: "G {a} ?SQ" using assms(4) a unfolding DISJ_ONE_def by blast
  hence "T (grd k ?SQ)" using assms(3) k unfolding ITER_T_IN_def by simp
  hence "T (app h ?SQ)" using h by simp
  hence G2: "G {app h ?SQ} (exq h)" using assms(5) h unfolding ITER_EX_def by blast
  hence G2': "G {grd k ?SQ} (exq h)" using h by simp
  have "T (exq h)" using assms(2) G2 unfolding FACT_def by blast
  hence G3: "G {exq h} ?SQ" using assms(4) unfolding DISJ_ONE_def by blast
  have cut: "\<And>\<Gamma> \<Delta> H q. G \<Gamma> q \<Longrightarrow> \<Delta> \<subseteq> \<Gamma> \<Longrightarrow> (\<forall>p\<in>\<Delta>. G (H p) p)
      \<Longrightarrow> G ((\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p)) q"
    using assms(6) unfolding TRANS_CUT_def by blast
  have "G (({exq h} - {exq h}) \<union> (\<Union>p\<in>{exq h}. (\<lambda>_. {grd k ?SQ}) p)) ?SQ"
    using cut[OF G3, of "{exq h}" "\<lambda>_. {grd k ?SQ}"] G2' by simp
  thus ?thesis by simp
qed

text \<open>With GG+ the SQ case is refuted (our derivation, not stated by Litland; his
  pp. 6-7 say the cycles in sect. 3 arise only with Amalgamation or GG+): GG+ gives
  SQ \<prec> (a < SQ), and litland_SQ gives (a < SQ) \<prec> SQ. CL.PROP supplies a truth. GG+ is
  essential: the other premises have a model (Iterated_Ground_Model.thy, MLI_package).
  Until 0.11.0-draft the package had EX.FULL in place of ITER.EX and was already refuted
  without GG+ (EX_FULL_C3s_refuted).\<close>

theorem SQ_GGP_refuted:
  assumes "C3s" "FACT" "ITER_T_IN" "DISJ_ONE" "ITER_EX" "TRANS_CUT" "ITER_GGP" "TRANS_P" "IRR_F" "CL_PROP"
  shows False
proof -
  obtain a where a: "T a"
  proof (cases "T (atom 0)")
    case True thus ?thesis using that by blast
  next
    case False
    hence "T (neg (atom 0))" using assms(10) unfolding CL_PROP_def by blast
    thus ?thesis using that by blast
  qed
  have ne: "{a} \<noteq> {}" by simp
  obtain k where k: "sat k = {a}" using C3s_sat[OF assms(1) assms(10)] by blast
  obtain h where h: "app h = (\<lambda>p. grd k p)" "adm h" using C3s_fun[OF assms(1)] by blast
  let ?SQ = "disj a (exq h)"
  have L: "G {grd k ?SQ} ?SQ" by (rule litland_SQ[OF assms(1-6) a k h])
  hence p1: "PG (grd k ?SQ) ?SQ" unfolding PG_def by blast
  have "G {a} ?SQ" using assms(4) a unfolding DISJ_ONE_def by blast
  hence "G (sat k) ?SQ" using k by simp
  hence "PPG (insert ?SQ (sat k)) (grd k ?SQ)" using assms(7) unfolding ITER_GGP_def by blast
  hence p2: "PG ?SQ (grd k ?SQ)" using PPG_PG by blast
  have "PG ?SQ ?SQ" using assms(8) p1 p2 unfolding TRANS_P_def by blast
  thus False using IRR_F_PG[OF assms(9)] by blast
qed

text \<open>Amalgamation. SQ as Litland writes it has full ground inside the quantifier, and with
  Amalgamation and GG it is consistent (Iterated_Ground_Model.thy, MLI_package). The
  variant with partial ground inside, SQ' = a \<or> \<exists>p(a \<prec> p), gives (a \<prec> SQ') \<prec> SQ', which
  Prop. 2.2 excludes. Our derivation; j is the function p \<mapsto> pgd k p.\<close>
theorem SQ_partial_AMALG_refuted:
  assumes "C3s" "FACT" "ITER_T" "DISJ_ONE" "TRANS_P" "ITER_SS" "ITER_GG" "AMALG_FIN" "IRR_F" "CL_PROP"
    and ex: "\<forall>k j b. adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b) \<longrightarrow> G {app j b} (exq j)"
  shows False
proof -
  obtain a where a: "T a" using CL_two[OF assms(10)] by blast
  obtain k where k: "sat k = {a}" using C3s_sat[OF assms(1) assms(10)] by blast
  obtain j where j: "app j = (\<lambda>p. pgd k p)" "adm j" using C3s_fun[OF assms(1)] by blast
  let ?SQ = "disj a (exq j)"
  have "G {a} ?SQ" using assms(4) a unfolding DISJ_ONE_def by blast
  hence "PPG (sat k) ?SQ" using G_PPG k by simp
  hence "T (app j ?SQ)" using assms(3) j(1) unfolding ITER_T_def by simp
  hence G2: "G {app j ?SQ} (exq j)" using ex j by blast
  hence p1: "PG (pgd k ?SQ) (exq j)" using j(1) unfolding PG_def by auto
  have "T (exq j)" using assms(2) G2 unfolding FACT_def by blast
  hence "PG (exq j) ?SQ" using assms(4) unfolding DISJ_ONE_def PG_def by blast
  hence "PG (pgd k ?SQ) ?SQ" using assms(5) p1 unfolding TRANS_P_def by blast
  moreover have "ITER_T_OUT" using assms(3) ITER_T_split by blast
  ultimately show False
    using litland_prop22[OF assms(1,6,7,5,9,8,2) _ assms(10) k] by blast
qed

section \<open>No finite model\<close>

text \<open>With Strong Subsumption and GG, any grounding fact starts an endless strict chain:
  if \<Gamma> < q then (\<Gamma> < q) < (\<Gamma> \<prec> q), and by GG the ground proposition for that fact has
  (\<Gamma> < q) as a partial ground; repeat. No truth clause for ground propositions is used.\<close>
theorem iter_chain:
  assumes "C3s" "CL_PROP" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F" "N1"
  shows "\<exists>x :: nat \<Rightarrow> prp. (\<forall>m n. m < n \<longrightarrow> PG (x m) (x n)) \<and> inj x"
proof -
  let ?P = "\<lambda>s :: pfun \<times> prp. G (sat (fst s)) (snd s)"
  let ?g = "\<lambda>s :: pfun \<times> prp. grd (fst s) (snd s)"
  have start: "\<exists>s. ?P s"
  proof -
    obtain \<Gamma> q where g: "G \<Gamma> q" using assms(7) unfolding N1_def by blast
    obtain f where "sat f = \<Gamma>" using C3s_sat[OF assms(1,2)] by blast
    hence "?P (f, q)" using g by simp
    thus ?thesis by blast
  qed
  have step: "\<exists>s'. ?P s' \<and> PG (?g s) (?g s')" if s: "?P s" for s
  proof -
    have g: "G {?g s} (pgd (fst s) (snd s))" using assms(3) s unfolding ITER_SS_def by blast
    obtain f where f: "sat f = {?g s}" using C3s_sat[OF assms(1,2)] by blast
    have g': "G (sat f) (pgd (fst s) (snd s))" using g f by simp
    hence "PPG (sat f) (grd f (pgd (fst s) (snd s)))" using assms(4) unfolding ITER_GG_def by blast
    hence "PG (?g s) (grd f (pgd (fst s) (snd s)))" using PPG_PG f by blast
    hence "?P (f, pgd (fst s) (snd s)) \<and> PG (?g s) (?g (f, pgd (fst s) (snd s)))" using g' by simp
    thus ?thesis by blast
  qed
  have "\<exists>s. \<forall>n. ?P (s n) \<and> PG (?g (s n)) (?g (s (Suc n)))"
    by (rule dependent_nat_choice) (use start step in blast)+
  then obtain s where s: "\<And>n. PG (?g (s n)) (?g (s (Suc n)))" by blast
  define x where "x n = ?g (s n)" for n
  have lt: "PG (x m) (x n)" if "m < n" for m n
    using that
  proof (induction n)
    case 0 thus ?case by simp
  next
    case (Suc n)
    have e: "PG (x n) (x (Suc n))" unfolding x_def by (rule s)
    show ?case
    proof (cases "m = n")
      case True thus ?thesis using e by simp
    next
      case False
      hence "PG (x m) (x n)" using Suc by simp
      thus ?thesis using e assms(5) unfolding TRANS_P_def by blast
    qed
  qed
  have "inj x"
  proof (rule injI)
    fix m n assume e: "x m = x n"
    show "m = n"
      using lt[of m n] lt[of n m] e IRR_F_PG[OF assms(6)] by (cases m n rule: linorder_cases) auto
  qed
  thus ?thesis using lt by blast
qed

corollary iter_infinite:
  assumes "C3s" "CL_PROP" "ITER_SS" "ITER_GG" "TRANS_P" "IRR_F" "N1"
  shows "infinite (UNIV :: prp set)"
proof
  assume f: "finite (UNIV :: prp set)"
  obtain x :: "nat \<Rightarrow> prp" where "inj x" using iter_chain[OF assms] by blast
  hence "finite (UNIV :: nat set)" by (rule finite_imageD[OF finite_subset[OF subset_UNIV f]])
  thus False by simp
qed

section \<open>Elgin, sect. 8: structural individuation of ground propositions\<close>

text \<open>An injection from the non-empty sets of a type with two distinct elements into
  the type is impossible (a variant of Cantor's theorem). With satisfiers every set,
  the empty one included, is a plurality; the non-empty ones suffice for the argument.\<close>

lemma no_inj_nonempty:
  fixes g :: "'a set \<Rightarrow> 'a" and a b :: 'a
  assumes inj: "inj_on g {X. X \<noteq> {}}" and ab: "a \<noteq> b"
  shows False
proof (cases "\<exists>X. X \<noteq> {} \<and> g X \<notin> X")
  case True
  define D where "D = {x. \<exists>X. X \<noteq> {} \<and> x = g X \<and> g X \<notin> X}"
  have Dne: "D \<noteq> {}" using True unfolding D_def by blast
  show False
  proof (cases "g D \<in> D")
    case True
    then obtain X where X: "X \<noteq> {}" "g D = g X" "g X \<notin> X" unfolding D_def by blast
    have "D = X" using inj_onD[OF inj X(2)] Dne X(1) by simp
    with X(3) True show False by simp
  next
    case False
    hence "\<exists>X. X \<noteq> {} \<and> g D = g X \<and> g X \<notin> X" using Dne by blast
    hence "g D \<in> D" unfolding D_def by simp
    with False show False by simp
  qed
next
  case False
  hence mem: "\<And>X. X \<noteq> {} \<Longrightarrow> g X \<in> X" by blast
  have ga: "g {a} = a" using mem[of "{a}"] by simp
  have gb: "g {b} = b" using mem[of "{b}"] by simp
  have "g {a, b} \<in> {a, b}" using mem[of "{a, b}"] by simp
  hence "g {a, b} = g {a} \<or> g {a, b} = g {b}" using ga gb by auto
  hence "{a, b} = {a} \<or> {a, b} = {b}" using inj_onD[OF inj] by blast
  thus False using ab by (auto simp: doubleton_eq_iff)
qed

text \<open>Structural individuation of full-ground propositions, full comprehension and
  classical negation are inconsistent: for a fixed groundee q, X \<mapsto> grd f_X q is
  injective on the non-empty pluralities (Elgin p. 21; his ng is neg (grd f q), whose
  individuation follows if neg is injective; here grd itself is used). No ground
  principle and no truth clause for grd is used, as Elgin says of truths (pp. 21-22).\<close>

theorem iter_struct_cantor:
  assumes "C3s" "CL_PROP" "ITER_STRUCT"
  shows False
proof -
  define pick where "pick X = (SOME f. sat f = X)" for X
  have pick: "X \<noteq> {} \<Longrightarrow> sat (pick X) = X" for X
  proof -
    assume "X \<noteq> {}"
    have "\<exists>f. sat f = X" by (rule C3s_sat[OF assms(1) assms(2)])
    thus "sat (pick X) = X" unfolding pick_def by (rule someI_ex)
  qed
  define g where "g X = grd (pick X) (atom 0)" for X
  have "inj_on g {X. X \<noteq> {}}"
  proof (rule inj_onI)
    fix X Y assume X: "X \<in> {X. X \<noteq> {}}" and Y: "Y \<in> {X. X \<noteq> {}}" and eq: "g X = g Y"
    hence "sat (pick X) = sat (pick Y)" using assms(3) unfolding g_def ITER_STRUCT_def by blast
    thus "X = Y" using pick X Y by simp
  qed
  moreover have "atom 0 \<noteq> neg (atom 0)" using assms(2) unfolding CL_PROP_def by metis
  ultimately show False by (rule no_inj_nonempty)
qed

end
