theory Principles
  imports Signature Fritz_Main
begin

text \<open>
  Step 4: every registry entry (v0.3.0-draft) as a closed boolean constant, so that a
  package is a conjunction of constants and the driver can ask for refutations and
  models. Statements follow principles/registry.yaml verbatim where possible. By D3,
  principles about quantifiers range over admissible functions (adm f); CL.QUANT is
  exempt. FACT and LAM_CORE are the core clauses, assumed in every package.
  Nothing here is an axiom.

  Every entry is standalone: no definition includes another entry of its family. The
  only order between entries is the set of implications proved in Order.thy.

  Restricted entries (D5, registry 0.3.0-draft). TS.TYPED, TR.TYPED, EX.PRED and EX.LEV
  restrict a principle to propositions presented by a CLOSED formula (fv a = {}) with
  the stated property. In 0.2.1-draft the formula could have free variables, and each
  restricted entry was then equivalent to its unrestricted counterpart, because Var 0
  denotes every proposition under some environment (Audit_Checks.thy keeps that proof
  for the old definitions).
\<close>

consts tot :: "pfun \<Rightarrow> prp"

definition FACT :: bool where
  "FACT \<longleftrightarrow> (\<forall>\<Gamma> p. G \<Gamma> p \<longrightarrow> T p \<and> (\<forall>q\<in>\<Gamma>. T q))"

section \<open>IRR, ASYM, TRANS, AMALG\<close>

definition IRR_W :: bool where
  "IRR_W \<longleftrightarrow> (\<forall>\<Gamma> c. G \<Gamma> c \<and> c \<in> \<Gamma> \<longrightarrow> vacW c \<Gamma> c)"
definition IRR_F :: bool where
  "IRR_F \<longleftrightarrow> (\<forall>\<Gamma> c. G \<Gamma> c \<longrightarrow> c \<notin> \<Gamma>)"
definition vacM :: "prp set \<Rightarrow> prp \<Rightarrow> prp \<Rightarrow> bool" where
  "vacM \<Gamma> a c \<longleftrightarrow> a \<in> \<Gamma> \<and> (\<forall>b. T b \<longrightarrow> G (insert b (\<Gamma> - {a})) c)"
definition IRR_MEM :: bool where
  "IRR_MEM \<longleftrightarrow> (\<forall>\<Gamma> c. G \<Gamma> c \<and> c \<in> \<Gamma> \<longrightarrow> vacM \<Gamma> c c)"

definition ASYM_ANTI :: bool where
  "ASYM_ANTI \<longleftrightarrow> (\<forall>p q. PG p q \<and> PG q p \<longrightarrow> p = q)"
definition ASYM_P :: bool where
  "ASYM_P \<longleftrightarrow> (\<forall>p q. PG p q \<longrightarrow> \<not> PG q p)"

definition TRANS_P :: bool where
  "TRANS_P \<longleftrightarrow> (\<forall>p q r. PG p q \<and> PG q r \<longrightarrow> PG p r)"
definition TRANS_CUT :: bool where
  "TRANS_CUT \<longleftrightarrow> (\<forall>\<Gamma> \<Delta> H q. G \<Gamma> q \<and> \<Delta> \<subseteq> \<Gamma> \<and> (\<forall>p\<in>\<Delta>. G (H p) p)
       \<longrightarrow> G ((\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p)) q)"

definition AMALG_FIN :: bool where
  "AMALG_FIN \<longleftrightarrow> (\<forall>\<Gamma> \<Delta> p. G \<Gamma> p \<and> G \<Delta> p \<longrightarrow> G (\<Gamma> \<union> \<Delta>) p)"
definition AMALG_INF :: bool where
  "AMALG_INF \<longleftrightarrow> (\<forall>F p. F \<noteq> {} \<and> (\<forall>\<Gamma>\<in>F. G \<Gamma> p) \<longrightarrow> G (\<Union>F) p)"

section \<open>Classical truth, truth schema, identities\<close>

definition CL_PROP :: bool where
  "CL_PROP \<longleftrightarrow> (\<forall>p q. (T (neg p) \<longleftrightarrow> \<not> T p) \<and> (T (conj p q) \<longleftrightarrow> T p \<and> T q)
                     \<and> (T (disj p q) \<longleftrightarrow> T p \<or> T q))"
definition CL_QUANT :: bool where
  "CL_QUANT \<longleftrightarrow> (\<forall>f. (T (exq f) \<longleftrightarrow> (\<exists>a. T (app f a))) \<and> (T (allq f) \<longleftrightarrow> (\<forall>a. T (app f a)))
                     \<and> (T (bigconj f) \<longleftrightarrow> (\<forall>q\<in>sat f. T q)))"

definition TS_TYPED :: bool where
  "TS_TYPED \<longleftrightarrow> (\<forall>a v. tfree a \<and> fv a = {} \<longrightarrow> (T (tr (den v a)) \<longleftrightarrow> T (den v a)))"
definition TS_FULL :: bool where
  "TS_FULL \<longleftrightarrow> (\<forall>p. T (tr p) \<longleftrightarrow> T p)"
text \<open>Korbmacher 2018b's T3 at two levels (registry 0.8.0-draft): the truth ascription to a
  proposition presented by a closed formula that mentions truth is untrue. Standalone; it
  contradicts TS.FULL (Korbmacher_Typed.thy, TS_T3_not_FULL).\<close>
definition TS_T3 :: bool where
  "TS_T3 \<longleftrightarrow> (\<forall>a v. \<not> tfree a \<and> fv a = {} \<longrightarrow> \<not> T (tr (den v a)))"
definition TS_ID :: bool where
  "TS_ID \<longleftrightarrow> (\<forall>p. tr p = p)"

definition ID_AC :: bool where
  "ID_AC \<longleftrightarrow> (\<forall>p q r. conj p q = conj q p \<and> disj p q = disj q p
     \<and> conj p (conj q r) = conj (conj p q) r \<and> disj p (disj q r) = disj (disj p q) r
     \<and> conj p p = p \<and> disj p p = p)"
definition ID_DN :: bool where
  "ID_DN \<longleftrightarrow> (\<forall>p. neg (neg p) = p)"

section \<open>Introduction principles\<close>

definition CONJ_BIN :: bool where
  "CONJ_BIN \<longleftrightarrow> (\<forall>p q. T p \<and> T q \<longrightarrow> G {p, q} (conj p q))"
definition CONJ_INF :: bool where
  "CONJ_INF \<longleftrightarrow> (\<forall>f. adm f \<and> sat f \<noteq> {} \<and> (\<forall>q\<in>sat f. T q) \<longrightarrow> G (sat f) (bigconj f))"
definition CONJ_GRAIN :: bool where
  "CONJ_GRAIN \<longleftrightarrow> (\<forall>p q p' q'. T (conj p q) \<and> conj p q = conj p' q' \<longrightarrow> {p, q} = {p', q'})
     \<and> (\<forall>f g. adm f \<and> adm g \<and> (\<forall>q\<in>sat f. T q) \<and> (\<forall>q\<in>sat g. T q) \<and> bigconj f = bigconj g
            \<longrightarrow> sat f = sat g)"

definition DISJ_ONE :: bool where
  "DISJ_ONE \<longleftrightarrow> (\<forall>p q. (T p \<longrightarrow> G {p} (disj p q)) \<and> (T q \<longrightarrow> G {q} (disj p q)))"
definition DISJ_BOTH :: bool where
  "DISJ_BOTH \<longleftrightarrow> (\<forall>p q. T p \<and> T q \<longrightarrow> G {p, q} (disj p q))"
definition DISJ_PART :: bool where
  "DISJ_PART \<longleftrightarrow> (\<forall>p q. (T p \<longrightarrow> PG p (disj p q)) \<and> (T q \<longrightarrow> PG q (disj p q)))"
definition DISJ_WEAK :: bool where
  "DISJ_WEAK \<longleftrightarrow> (\<forall>p q. T (disj p q) \<longrightarrow> PG p (disj p q) \<or> PG q (disj p q))"

definition NEG_DN :: bool where
  "NEG_DN \<longleftrightarrow> (\<forall>p. T p \<longrightarrow> G {p} (neg (neg p)))"
definition NEG_DM :: bool where
  "NEG_DM \<longleftrightarrow> (\<forall>p q. (T (neg p) \<longrightarrow> G {neg p} (neg (conj p q)))
     \<and> (T (neg q) \<longrightarrow> G {neg q} (neg (conj p q)))
     \<and> (T (neg p) \<and> T (neg q) \<longrightarrow> G {neg p, neg q} (neg (disj p q))))"

text \<open>Negated universal (registry 0.8.0-draft): Korbmacher's U9, Fine's \<not>\<forall>I without the
  existence premise.\<close>
definition NEG_ALL :: bool where
  "NEG_ALL \<longleftrightarrow> (\<forall>f a. adm f \<and> T (neg (app f a)) \<longrightarrow> G {neg (app f a)} (neg (allq f)))"

definition EX_PRED :: bool where
  "EX_PRED \<longleftrightarrow> (\<forall>f a w. adm f \<and> lvl a = 0 \<and> fv a = {} \<and> T (app f (den w a))
     \<longrightarrow> G {app f (den w a)} (exq f))"
definition EX_LEV :: bool where
  "EX_LEV \<longleftrightarrow> (\<forall>x b v a w. adm (lam x b v) \<and> lvl a < lvl (Ex x b) \<and> fv a = {}
     \<and> T (app (lam x b v) (den w a))
     \<longrightarrow> G {app (lam x b v) (den w a)} (exq (lam x b v)))"
definition EX_FULL :: bool where
  "EX_FULL \<longleftrightarrow> (\<forall>f a. adm f \<and> T (app f a) \<longrightarrow> G {app f a} (exq f))"
definition EX_PART :: bool where
  "EX_PART \<longleftrightarrow> (\<forall>f a. adm f \<and> T (app f a) \<longrightarrow> PG (app f a) (exq f))"
definition EX_WEAK :: bool where
  "EX_WEAK \<longleftrightarrow> (\<forall>f. adm f \<and> T (exq f) \<longrightarrow> (\<exists>a. PG (app f a) (exq f)))"

definition ALL_PART :: bool where
  "ALL_PART \<longleftrightarrow> (\<forall>f a. adm f \<and> (\<forall>b. T (app f b)) \<longrightarrow> PG (app f a) (allq f))"
definition ALL_INST :: bool where
  "ALL_INST \<longleftrightarrow> (\<forall>f. adm f \<and> (\<forall>a. T (app f a)) \<longrightarrow> G (inst f) (allq f))"
definition ALL_TOT :: bool where
  "ALL_TOT \<longleftrightarrow> (\<forall>f. adm f \<and> (\<forall>a. T (app f a)) \<longrightarrow> T (tot f) \<and> G (insert (tot f) (inst f)) (allq f))"

definition TR_TYPED :: bool where
  "TR_TYPED \<longleftrightarrow> (\<forall>a v. tfree a \<and> fv a = {} \<and> T (den v a) \<longrightarrow> G {den v a} (tr (den v a)))"
definition TR_PART :: bool where
  "TR_PART \<longleftrightarrow> (\<forall>p. T p \<longrightarrow> PG p (tr p))"
text \<open>TR.PART.A (decision D11): the Aristotelian principle with the antecedent of the
  sources - the truth of the truth ascription (fine2010 p. 101; Kr\"amer's (A); Korbmacher's
  APT, korbmacher2018b p. 198).\<close>
definition TR_PART_A :: bool where
  "TR_PART_A \<longleftrightarrow> (\<forall>p. T (tr p) \<longrightarrow> PG p (tr p))"
definition TR_FULL :: bool where
  "TR_FULL \<longleftrightarrow> (\<forall>p. T p \<longrightarrow> G {p} (tr p))"
definition TR_NEG :: bool where
  "TR_NEG \<longleftrightarrow> (\<forall>p. T (neg p) \<longrightarrow> G {neg p} (neg (tr p)))"
text \<open>TR.STAR (decision D15): Fine's principle (*), fine2010 p. 104 - a statement A is not
  helped to be grounded by the non-truth of the proposition that A.\<close>
definition TR_STAR :: bool where
  "TR_STAR \<longleftrightarrow> (\<forall>p. \<not> PG (neg (tr p)) p)"

section \<open>Empty and infinitary grounds\<close>

definition EMPTY_NONE :: bool where "EMPTY_NONE \<longleftrightarrow> (\<forall>p. \<not> G {} p)"
definition EMPTY_SOME :: bool where "EMPTY_SOME \<longleftrightarrow> (\<exists>p. G {} p)"
definition FIN_FIN :: bool where "FIN_FIN \<longleftrightarrow> (\<forall>\<Gamma> p. G \<Gamma> p \<longrightarrow> finite \<Gamma>)"
definition FIN_B3 :: bool where "FIN_B3 \<longleftrightarrow> (\<forall>\<Gamma> p. G \<Gamma> p \<longrightarrow> finite \<Gamma> \<and> card \<Gamma> \<le> 3)"

section \<open>Immediate ground (D1)\<close>

definition IMM_CONJ :: bool where
  "IMM_CONJ \<longleftrightarrow> (\<forall>f. adm f \<and> (\<forall>r\<in>sat f. T r) \<longrightarrow> (\<forall>p. IPG p (bigconj f) \<longleftrightarrow> p \<in> sat f))"
definition IMM_FRITZ7 :: bool where
  "IMM_FRITZ7 \<longleftrightarrow>
     (\<forall>p q. T p \<and> T q \<longrightarrow> IPG p (conj p q) \<and> IPG q (conj p q))
   \<and> (\<forall>r p q. IPG r (conj p q) \<longrightarrow> r = p \<or> r = q)
   \<and> (\<forall>p q. T (disj p q) \<longrightarrow> IPG p (disj p q) \<or> IPG q (disj p q))
   \<and> (\<forall>r p q. IPG r (disj p q) \<longrightarrow> r = p \<or> r = q)
   \<and> (\<forall>g x. adm g \<and> T (allq g) \<longrightarrow> IPG (app g x) (allq g))
   \<and> (\<forall>g q. adm g \<and> IPG q (allq g) \<and> (\<forall>x. q \<noteq> app g x) \<longrightarrow> q = tt)
   \<and> \<not> (\<forall>p q. T p \<and> T q \<longrightarrow> IPG p q)"

section \<open>Non-triviality (cumulative, k = 3, d = 3)\<close>

definition N1 :: bool where "N1 \<longleftrightarrow> (\<exists>\<Gamma> p. G \<Gamma> p)"
definition N2 :: bool where
  "N2 \<longleftrightarrow> N1 \<and> (\<exists>a b c. distinct [a, b, c] \<and> T a \<and> T b \<and> T c)"
text \<open>N4 without its cumulative part (N3 has no formal statement): one of the four pairs of
  classically equivalent shapes listed in the registry is distinct and has different sets of
  full grounds.\<close>
definition N4_pairs :: bool where
  "N4_pairs \<longleftrightarrow> (\<exists>x y. ((\<exists>p. x = p \<and> y = neg (neg p)) \<or> (\<exists>p q. x = conj p q \<and> y = conj q p)
       \<or> (\<exists>p. x = p \<and> y = conj p p) \<or> (\<exists>p q. x = disj p q \<and> y = disj q p))
     \<and> x \<noteq> y \<and> {\<Gamma>. G \<Gamma> x} \<noteq> {\<Gamma>. G \<Gamma> y})"
definition N5_chain :: bool where
  "N5_chain \<longleftrightarrow> (\<exists>x0 x1 x2 x3. distinct [x0, x1, x2, x3] \<and> PG x0 x1 \<and> PG x1 x2 \<and> PG x2 x3)"

section \<open>Propositions about ground (family ITER; decisions D26-D32)\<close>

text \<open>grd f q is the proposition that the satisfiers of f fully ground q; pgd f q is the
  proposition that the satisfiers of f partially ground q. A plurality is presented by a
  propositional function (D27); no constant has type prp set => prp. The formula layer has
  no constructor for either constant. Checks and models: Iterated_Ground.thy,
  Iterated_Ground_Model.thy.\<close>

consts
  grd :: "pfun \<Rightarrow> prp \<Rightarrow> prp"
  pgd :: "pfun \<Rightarrow> prp \<Rightarrow> prp"

text \<open>Plural partial ground (Litland p. 2): \<Delta> \<prec> q iff some \<Gamma> has \<Gamma>, \<Delta> < q.\<close>
definition PPG :: "prp set \<Rightarrow> prp \<Rightarrow> bool" where
  "PPG \<Delta> q \<longleftrightarrow> (\<exists>\<Gamma>. G (\<Gamma> \<union> \<Delta>) q)"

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

text \<open>ITER.EX - existential grounding for the functions p \<mapsto> grd k p only: a true ground
  proposition grounds the existential generalization over its groundee (0.11.1-draft).
  EX.FULL implies it. It is what the SQ case below needs of sentential \<exists>-grounding; EX.FULL
  itself is not available there, because Kr\"amer's puzzle refutes it at C3s
  (EX_FULL_C3s_refuted).\<close>
definition ITER_EX :: bool where
  "ITER_EX \<longleftrightarrow> (\<forall>k h a. adm h \<and> app h = (\<lambda>p. grd k p) \<and> T (app h a) \<longrightarrow> G {app h a} (exq h))"

text \<open>Witness conditions for ITER (0.12.0-draft). Without comprehension a model can satisfy the
  ITER entries because no propositional function presents the grounds of anything. N_ITER asks
  for a grounding fact whose grounds are presented by some f and whose ground proposition is
  true; then ITER.T (both halves), ITER.SS, ITER.GG and ITER.GGP each have an instance with a
  true antecedent. N_ITER_EX asks the same of ITER.EX. Not principles: a model that
  fails them is vacuous for the family.\<close>
definition N_ITER :: bool where
  "N_ITER \<longleftrightarrow> (\<exists>f q. G (sat f) q \<and> T (grd f q))"
definition N_ITER_EX :: bool where
  "N_ITER_EX \<longleftrightarrow> (\<exists>k h a. adm h \<and> app h = (\<lambda>p. grd k p) \<and> T (app h a))"

section \<open>Witness entries: lower bounds on comprehension (decision D9)\<close>

text \<open>Each entry says that one named propositional function is admissible and nothing
  about any other. They can be combined with one another, and each follows from every
  comprehension level C1 to C3s (Order.thy).\<close>
definition W_ID :: bool where "W_ID \<longleftrightarrow> adm f_id"
definition W_TR :: bool where "W_TR \<longleftrightarrow> adm f_tr"
definition W_EM :: bool where "W_EM \<longleftrightarrow> adm f_em"
definition W_TEM :: bool where "W_TEM \<longleftrightarrow> adm f_tem"

end
