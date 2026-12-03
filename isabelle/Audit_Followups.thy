theory Audit_Followups
  imports Audit_Reconstructions Fritz2020_Checks Poggiolesi_Checks
begin

text \<open>
  Follow-ups to the reconstruction audit of 2026-12-02 (decision D16, registry
  0.9.10-draft). Three checks that the audit left open.

  (A) R3: a model of the hypotheses of identity_or_strict_weak_collapse (model MO).
  (B) R3: a hyperintensional model of F27's package with classical worlds, in which
      E \<and> q differs from q (model MJ).
  (C) R9: Fritz 2020's beta-grounding refutations need only EX.PART, not EX.FULL.
  (D) R5: which hand-written results use the distinctness conjunct of BETA.GROUND.
  (E) R8: Wilhelm 2021's symmetry of \<approx> follows from reflexivity and Leibniz's law.

  As in every gsig certificate, the hypotheses are restated for the model's types.
\<close>

section \<open>(A) A model of the weak identity-or-strict rules\<close>

text \<open>Model MO: propositions are truth values, ground is empty, and every function is
  admissible. Every truth is the one proposition True, so both weak rules hold by
  identity. This is the only way they can hold together with IRR.F and TRANS.P, by
  identity_or_strict_weak_collapse: E \<and> q = E for every truth q. MO has one world, so
  it says nothing modal; with a necessary E and M.CONJ every truth is necessary
  (identity_or_strict_weak_necessitation), so no model of that corollary's hypotheses
  has a contingent truth.\<close>

primrec dO :: "(nat \<Rightarrow> bool) \<Rightarrow> fm \<Rightarrow> bool" where
  "dO v (Var n) = v n"
| "dO v (Cst n) = True"
| "dO v (Neg a) = (\<not> dO v a)"
| "dO v (Conj a b) = (dO v a \<and> dO v b)"
| "dO v (Disj a b) = (dO v a \<or> dO v b)"
| "dO v (Tr a) = dO v a"
| "dO v (Ex x a) = (\<exists>p. dO (v(x:=p)) a)"
| "dO v (All x a) = (\<forall>p. dO (v(x:=p)) a)"
| "dO v (BigC x a) = (\<forall>p. dO (v(x:=p)) a \<longrightarrow> p)"

definition exqO :: "(bool \<Rightarrow> bool) \<Rightarrow> bool" where "exqO f \<longleftrightarrow> (\<exists>p. f p)"
definition allqO :: "(bool \<Rightarrow> bool) \<Rightarrow> bool" where "allqO f \<longleftrightarrow> (\<forall>p. f p)"
definition bigO :: "(bool \<Rightarrow> bool) \<Rightarrow> bool" where "bigO f \<longleftrightarrow> (\<forall>p. f p \<longrightarrow> p)"
definition lamO :: "nat \<Rightarrow> fm \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> bool" where
  "lamO x a v = (\<lambda>p. dO (v(x:=p)) a)"

interpretation MO: gsig "\<lambda>p::bool. p" "\<lambda>_. True" Not "(\<and>)" "(\<or>)" "\<lambda>p. p"
  "\<lambda>(f :: bool \<Rightarrow> bool) p. f p" exqO allqO bigO lamO "\<lambda>_. True" "\<lambda>_ _. False" "\<lambda>_. True" True .

lemma MO_den: "MO.den v a = dO v a"
  by (induction a arbitrary: v) (simp_all add: lamO_def exqO_def allqO_def bigO_def)

theorem MO_weak_collapse_premises:
  "MO.W_ID" "MO.BETA_ID" "MO.CL_PROP" "MO.IRR_F" "MO.TRANS_P"
  "\<forall>p r. p \<longrightarrow> r \<longrightarrow> p = (p \<and> r) \<or> MO.PG p (p \<and> r)"                 (* weak conjunction rule *)
  "\<forall>f p. f p \<longrightarrow> f p = exqO f \<or> MO.PG (f p) (exqO f)"                  (* weak existential rule *)
  "exqO MO.f_id"                                                          (* T (exq f_id) *)
  "\<exists>q. q"                                                                 (* a truth q *)
proof -
  show "MO.W_ID" by (simp add: MO.W_ID_def)
  show "MO.BETA_ID" by (simp add: MO.BETA_ID_def MO_den lamO_def)
  show "MO.CL_PROP" by (simp add: MO.CL_PROP_def)
  show "MO.IRR_F" by (simp add: MO.IRR_F_def)
  show "MO.TRANS_P" by (simp add: MO.TRANS_P_def MO.PG_def)
  show "\<forall>p r. p \<longrightarrow> r \<longrightarrow> p = (p \<and> r) \<or> MO.PG p (p \<and> r)" by simp
  show "\<forall>f p. f p \<longrightarrow> f p = exqO f \<or> MO.PG (f p) (exqO f)" by (auto simp: exqO_def)
  show "exqO MO.f_id" by (auto simp: MO.f_id_def lamO_def exqO_def)
  show "\<exists>q. q" by blast
qed

text \<open>The conclusion of identity_or_strict_weak_collapse, computed in MO.\<close>
lemma MO_conclusion: "q \<Longrightarrow> (exqO MO.f_id \<and> q) = exqO MO.f_id"
  by (auto simp: MO.f_id_def lamO_def exqO_def)


section \<open>(B) F27 with classical worlds, hyperintensionally\<close>

text \<open>Model MJ refines MI. A proposition is a pair of an intension (as in MI) and a
  structure tag that records the main connective, so that propositions with the same
  intension can differ. Truth, the worlds and ground are those of MI, read off the
  intension. E \<and> q now differs from q although the two are necessarily equivalent.\<close>

datatype tg = TAt | TNg tg | TCj tg tg | TDj tg tg | TEx | TAl | TBig

type_synonym jp = "ip \<times> tg"

definition ngJ :: "jp \<Rightarrow> jp" where "ngJ p = (ngI (fst p), TNg (snd p))"
definition cjJ :: "jp \<Rightarrow> jp \<Rightarrow> jp" where "cjJ p q = (cjI (fst p) (fst q), TCj (snd p) (snd q))"
definition djJ :: "jp \<Rightarrow> jp \<Rightarrow> jp" where "djJ p q = (djI (fst p) (fst q), TDj (snd p) (snd q))"
definition exqJ :: "(jp \<Rightarrow> jp) \<Rightarrow> jp" where "exqJ f = ((\<lambda>w. \<exists>p. fst (f p) w), TEx)"
definition allqJ :: "(jp \<Rightarrow> jp) \<Rightarrow> jp" where "allqJ f = ((\<lambda>w. \<forall>p. fst (f p) w), TAl)"
definition bigJ :: "(jp \<Rightarrow> jp) \<Rightarrow> jp" where
  "bigJ f = ((\<lambda>w. \<forall>p. fst (f p) True \<longrightarrow> fst p w), TBig)"

primrec dJ :: "(nat \<Rightarrow> jp) \<Rightarrow> fm \<Rightarrow> jp" where
  "dJ v (Var n) = v n"
| "dJ v (Cst n) = ((\<lambda>w. w), TAt)"
| "dJ v (Neg a) = ngJ (dJ v a)"
| "dJ v (Conj a b) = cjJ (dJ v a) (dJ v b)"
| "dJ v (Disj a b) = djJ (dJ v a) (dJ v b)"
| "dJ v (Tr a) = dJ v a"
| "dJ v (Ex x a) = exqJ (\<lambda>p. dJ (v(x:=p)) a)"
| "dJ v (All x a) = allqJ (\<lambda>p. dJ (v(x:=p)) a)"
| "dJ v (BigC x a) = bigJ (\<lambda>p. dJ (v(x:=p)) a)"

definition lamJ :: "nat \<Rightarrow> fm \<Rightarrow> (nat \<Rightarrow> jp) \<Rightarrow> jp \<Rightarrow> jp" where
  "lamJ x a v = (\<lambda>p. dJ (v(x:=p)) a)"
definition GJ :: "jp set \<Rightarrow> jp \<Rightarrow> bool" where
  "GJ \<Gamma> q \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> fst q True \<and> (\<forall>p\<in>\<Gamma>. fst p True)"

interpretation MJ: gsig "\<lambda>p::jp. fst p True" "\<lambda>_. ((\<lambda>w. w), TAt)" ngJ cjJ djJ "\<lambda>p. p"
  "\<lambda>(f :: jp \<Rightarrow> jp) p. f p" exqJ allqJ bigJ lamJ "\<lambda>_. True" GJ "\<lambda>_. ((\<lambda>w. w), TAt)"
  "((\<lambda>_. True), TAt)" .

lemma quantJ:
  "exqJ (lamJ x a v) = exqJ (\<lambda>p. dJ (v(x:=p)) a)"
  "allqJ (lamJ x a v) = allqJ (\<lambda>p. dJ (v(x:=p)) a)"
  "bigJ (lamJ x a v) = bigJ (\<lambda>p. dJ (v(x:=p)) a)"
  by (simp_all add: lamJ_def)

lemma MJ_den: "MJ.den v a = dJ v a"
  by (induction a arbitrary: v) (simp_all add: quantJ)

text \<open>VJ w p: p is true at world w, read off its intension.\<close>
definition VJ :: "bool \<Rightarrow> jp \<Rightarrow> bool" where "VJ w p \<longleftrightarrow> fst p w"

theorem MJ_F27_premises_classical:
  "MJ.W_ID \<and> MJ.BETA_ID \<and> MJ.FACT \<and> MJ.CONJ_BIN \<and> MJ.EX_PART"
  "\<forall>w f p. VJ w (f p) \<longrightarrow> VJ w (exqJ f)"                    (* M_EX *)
  "\<forall>w. \<exists>p. VJ w p"                                         (* M_SOME *)
  "\<forall>w p q. VJ w (cjJ p q) \<longrightarrow> VJ w q"                     (* M_CONJ *)
  "\<forall>w p. VJ w (ngJ p) \<longrightarrow> \<not> VJ w p"                        (* M_NEG *)
  "\<forall>p. VJ True p \<longleftrightarrow> fst p True"                          (* ACT *)
  "\<exists>q w. VJ True q \<and> \<not> VJ w q"                             (* a contingent truth *)
  "\<forall>w p. VJ w (ngJ p) \<longleftrightarrow> \<not> VJ w p"                        (* classical negation *)
  "\<forall>w p q. VJ w (cjJ p q) \<longleftrightarrow> VJ w p \<and> VJ w q"           (* classical conjunction *)
  "\<forall>w p q. VJ w (djJ p q) \<longleftrightarrow> VJ w p \<or> VJ w q"           (* classical disjunction *)
  "\<forall>w f. VJ w (exqJ f) \<longleftrightarrow> (\<exists>p. VJ w (f p))"               (* classical existential *)
  "\<forall>w f. VJ w (allqJ f) \<longleftrightarrow> (\<forall>p. VJ w (f p))"               (* classical universal *)
proof -
  have "MJ.W_ID" by (simp add: MJ.W_ID_def)
  moreover have "MJ.BETA_ID" by (simp add: MJ.BETA_ID_def MJ_den lamJ_def)
  moreover have "MJ.FACT" unfolding MJ.FACT_def GJ_def by blast
  moreover have "MJ.CONJ_BIN" by (simp add: MJ.CONJ_BIN_def GJ_def cjJ_def cjI_def)
  moreover have "MJ.EX_PART"
    unfolding MJ.EX_PART_def MJ.PG_def GJ_def exqJ_def by (auto intro: exI[of _ "{_}"])
  ultimately show "MJ.W_ID \<and> MJ.BETA_ID \<and> MJ.FACT \<and> MJ.CONJ_BIN \<and> MJ.EX_PART" by blast
  show "\<forall>w f p. VJ w (f p) \<longrightarrow> VJ w (exqJ f)" by (auto simp: VJ_def exqJ_def)
  show "\<forall>w. \<exists>p. VJ w p" by (auto simp: VJ_def intro: exI[of _ "((\<lambda>_. True), TAt)"])
  show "\<forall>w p q. VJ w (cjJ p q) \<longrightarrow> VJ w q" by (simp add: VJ_def cjJ_def cjI_def)
  show "\<forall>w p. VJ w (ngJ p) \<longrightarrow> \<not> VJ w p" by (simp add: VJ_def ngJ_def ngI_def)
  show "\<forall>p. VJ True p \<longleftrightarrow> fst p True" by (simp add: VJ_def)
  show "\<exists>q w. VJ True q \<and> \<not> VJ w q"
    by (rule exI[of _ "((\<lambda>w. w), TAt)"], rule exI[of _ False]) (simp add: VJ_def)
  show "\<forall>w p. VJ w (ngJ p) \<longleftrightarrow> \<not> VJ w p" by (simp add: VJ_def ngJ_def ngI_def)
  show "\<forall>w p q. VJ w (cjJ p q) \<longleftrightarrow> VJ w p \<and> VJ w q" by (simp add: VJ_def cjJ_def cjI_def)
  show "\<forall>w p q. VJ w (djJ p q) \<longleftrightarrow> VJ w p \<or> VJ w q" by (simp add: VJ_def djJ_def djI_def)
  show "\<forall>w f. VJ w (exqJ f) \<longleftrightarrow> (\<exists>p. VJ w (f p))" by (simp add: VJ_def exqJ_def)
  show "\<forall>w f. VJ w (allqJ f) \<longleftrightarrow> (\<forall>p. VJ w (f p))" by (simp add: VJ_def allqJ_def)
qed

text \<open>The conclusion, computed in MJ. E and E \<and> q help ground each other and differ
  in modal status. Unlike in MI, E \<and> q is not q: the two have the same intension and
  are distinct propositions. Ground in MJ is still total on truths, so PG E E holds;
  by Krämer's argument (W.ID, BETA.ID, EX.PART) every model of the package has it.\<close>

lemma MJ_conclusion:
  defines "E \<equiv> exqJ MJ.f_id" and "q \<equiv> ((\<lambda>w::bool. w), TAt)"
  shows "MJ.PG E (cjJ E q)" "MJ.PG (cjJ E q) E" "\<forall>w. VJ w E" "\<not> (\<forall>w. VJ w (cjJ E q))"
        "cjJ E q \<noteq> E" "cjJ E q \<noteq> q" "fst (cjJ E q) = fst q" "MJ.PG E E"
proof -
  have E: "E = ((\<lambda>w. True), TEx)"
    unfolding E_def MJ.f_id_def exqJ_def lamJ_def by auto
  have pg: "\<And>a b. fst a True \<Longrightarrow> fst b True \<Longrightarrow> MJ.PG a b"
    unfolding MJ.PG_def GJ_def by blast
  show "MJ.PG E (cjJ E q)" "MJ.PG (cjJ E q) E" "MJ.PG E E"
    using pg by (simp_all add: E q_def cjJ_def cjI_def)
  show "\<forall>w. VJ w E" by (simp add: VJ_def E)
  show "\<not> (\<forall>w. VJ w (cjJ E q))" by (auto simp: VJ_def E q_def cjJ_def cjI_def)
  show "cjJ E q \<noteq> E" by (simp add: E q_def cjJ_def)
  show "cjJ E q \<noteq> q" by (simp add: E q_def cjJ_def)
  show "fst (cjJ E q) = fst q" by (simp add: E q_def cjJ_def cjI_def)
qed


section \<open>(C) Fritz 2020: EX.PART suffices\<close>

text \<open>Both beta-grounding refutations use the existential rule once, to get that the
  instance T(ET) helps ground ET. EX.PART gives that, so Fritz's (EQ) may be read as
  partial ground (R9). Since EX.FULL implies EX.PART (Order.EX_FULL_PART), these
  theorems strengthen fritz2020_betaG_asym_package and fritz2020_betaG_trans_irr_package.\<close>

theorem fritz2020_betaG_asym_part:
  assumes c1: "C1" and lc: "LAM_CORE" and bg: "BETA_GROUND"
      and ex: "EX_PART" and clq: "CL_QUANT" and asym: "ASYM_P"
  shows False
proof -
  let ?E = "exq f_id" and ?TE = "app f_id (exq f_id)"
  have ad: "adm f_id" using c1 unfolding C1_def by blast
  have den: "\<And>p. den (e0(0:=p)) (Var 0) = p" by simp
  have Tapp: "\<And>p. T (app f_id p) \<longleftrightarrow> T p"
    using lc unfolding LAM_CORE_def f_id_def by (metis den)
  obtain q where "T q" using fritz2020_CL_QUANT_truth[OF clq] by blast
  hence TE: "T ?E" using clq Tapp unfolding CL_QUANT_def by blast
  have td: "T (den (e0(0:=?E)) (Var 0))" using TE by simp
  have "G {den (e0(0:=?E)) (Var 0)} (app (lam 0 (Var 0) e0) ?E)"
    using bg td unfolding BETA_GROUND_def by blast
  hence g1: "G {?E} ?TE" unfolding f_id_def by simp
  have "T ?TE" using Tapp TE by blast
  hence p2: "PG ?TE ?E" using ex ad unfolding EX_PART_def by blast
  have "PG ?E ?TE" using g1 unfolding PG_def by blast
  thus False using p2 asym unfolding ASYM_P_def by blast
qed

theorem fritz2020_betaG_trans_irr_part:
  assumes c1: "C1" and lc: "LAM_CORE" and bg: "BETA_GROUND"
      and ex: "EX_PART" and clq: "CL_QUANT" and tr: "TRANS_P" and irr: "IRR_F"
  shows False
proof -
  let ?E = "exq f_id" and ?TE = "app f_id (exq f_id)"
  have ad: "adm f_id" using c1 unfolding C1_def by blast
  have den: "\<And>p. den (e0(0:=p)) (Var 0) = p" by simp
  have Tapp: "\<And>p. T (app f_id p) \<longleftrightarrow> T p"
    using lc unfolding LAM_CORE_def f_id_def by (metis den)
  obtain q where "T q" using fritz2020_CL_QUANT_truth[OF clq] by blast
  hence TE: "T ?E" using clq Tapp unfolding CL_QUANT_def by blast
  have td: "T (den (e0(0:=?E)) (Var 0))" using TE by simp
  have "G {den (e0(0:=?E)) (Var 0)} (app (lam 0 (Var 0) e0) ?E)"
    using bg td unfolding BETA_GROUND_def by blast
  hence g1: "G {?E} ?TE" unfolding f_id_def by simp
  have "T ?TE" using Tapp TE by blast
  hence p2: "PG ?TE ?E" using ex ad unfolding EX_PART_def by blast
  have "PG ?E ?TE" using g1 unfolding PG_def by blast
  hence "PG ?E ?E" using p2 tr unfolding TRANS_P_def by blast
  thus False using irr unfolding IRR_F_def PG_def by blast
qed


section \<open>(D) BETA.GROUND without its distinctness conjunct\<close>

text \<open>BETA_GROUND_G is BETA.GROUND's grounding conjunct alone: what Fritz's (betaG),
  Fine's lambda-rule and Donaldson's lambda rule state. The hand-written results below
  hold with it, so they do not use the distinctness conjunct the registry adds (R5).
  BETA_excl (Order.thy) does use it: that BETA.ID and BETA.GROUND exclude each other is
  a consequence of the registry's choice, not of the sources. The refutations replayed
  from the search (Results_Refutations.thy) are not checked here.\<close>

definition BETA_GROUND_G :: bool where
  "BETA_GROUND_G \<longleftrightarrow> (\<forall>x a v p. T (den (v(x:=p)) a) \<longrightarrow> G {den (v(x:=p)) a} (app (lam x a v) p))"

lemma BETA_GROUND_G: "BETA_GROUND \<Longrightarrow> BETA_GROUND_G"
  unfolding BETA_GROUND_def BETA_GROUND_G_def by blast

theorem fritz2020_betaG_asym_G:
  assumes "C1" "LAM_CORE" "BETA_GROUND_G" "EX_PART" "CL_QUANT" "ASYM_P"
  shows False
proof -
  let ?E = "exq f_id" and ?TE = "app f_id (exq f_id)"
  have ad: "adm f_id" using assms(1) unfolding C1_def by blast
  have den: "\<And>p. den (e0(0:=p)) (Var 0) = p" by simp
  have Tapp: "\<And>p. T (app f_id p) \<longleftrightarrow> T p"
    using assms(2) unfolding LAM_CORE_def f_id_def by (metis den)
  obtain q where "T q" using fritz2020_CL_QUANT_truth[OF assms(5)] by blast
  hence TE: "T ?E" using assms(5) Tapp unfolding CL_QUANT_def by blast
  have td: "T (den (e0(0:=?E)) (Var 0))" using TE by simp
  have "G {den (e0(0:=?E)) (Var 0)} (app (lam 0 (Var 0) e0) ?E)"
    using assms(3) td unfolding BETA_GROUND_G_def by blast
  hence g1: "G {?E} ?TE" unfolding f_id_def by simp
  have "T ?TE" using Tapp TE by blast
  hence "PG ?TE ?E" using assms(4) ad unfolding EX_PART_def by blast
  moreover have "PG ?E ?TE" using g1 unfolding PG_def by blast
  ultimately show False using assms(6) unfolding ASYM_P_def by blast
qed

theorem fritz2020_betaG_trans_irr_G:
  assumes "C1" "LAM_CORE" "BETA_GROUND_G" "EX_PART" "CL_QUANT" "TRANS_P" "IRR_F"
  shows False
proof -
  let ?E = "exq f_id" and ?TE = "app f_id (exq f_id)"
  have ad: "adm f_id" using assms(1) unfolding C1_def by blast
  have den: "\<And>p. den (e0(0:=p)) (Var 0) = p" by simp
  have Tapp: "\<And>p. T (app f_id p) \<longleftrightarrow> T p"
    using assms(2) unfolding LAM_CORE_def f_id_def by (metis den)
  obtain q where "T q" using fritz2020_CL_QUANT_truth[OF assms(5)] by blast
  hence TE: "T ?E" using assms(5) Tapp unfolding CL_QUANT_def by blast
  have td: "T (den (e0(0:=?E)) (Var 0))" using TE by simp
  have "G {den (e0(0:=?E)) (Var 0)} (app (lam 0 (Var 0) e0) ?E)"
    using assms(3) td unfolding BETA_GROUND_G_def by blast
  hence g1: "G {?E} ?TE" unfolding f_id_def by simp
  have "T ?TE" using Tapp TE by blast
  hence "PG ?TE ?E" using assms(4) ad unfolding EX_PART_def by blast
  moreover have "PG ?E ?TE" using g1 unfolding PG_def by blast
  ultimately have "PG ?E ?E" using assms(6) unfolding TRANS_P_def by blast
  thus False using assms(7) unfolding IRR_F_def PG_def by blast
qed

theorem donaldson_sp_W_G:
  assumes "FACT" "W_EM" "BETA_GROUND_G" "CL_PROP" "CL_QUANT" "ALL_PART" "DISJ_PART" "TRANS_P" "IRR_F"
  shows False
proof -
  define s where "s = allq f_em"
  have em: "\<And>x. T (disj x (neg x))" using assms(4) unfolding CL_PROP_def by blast
  have dn: "\<And>p. den (e0(0:=p)) (Disj (Var 0) (Neg (Var 0))) = disj p (neg p)" by simp
  have gb: "\<And>p. G {disj p (neg p)} (app f_em p)"
    using assms(3) em dn unfolding BETA_GROUND_G_def f_em_def by metis
  have ti: "\<And>p. T (app f_em p)" using assms(1) gb unfolding FACT_def by blast
  have ts: "T s" using assms(5) ti unfolding CL_QUANT_def s_def by blast
  have a: "PG (app f_em s) s"
    using assms(2,6) ti unfolding W_EM_def ALL_PART_def s_def by blast
  have b: "PG (disj s (neg s)) (app f_em s)" using gb unfolding PG_def by blast
  have c: "PG s (disj s (neg s))" using assms(7) ts unfolding DISJ_PART_def by blast
  have "PG s s" using assms(8) a b c unfolding TRANS_P_def by blast
  thus False using assms(9) unfolding IRR_F_def PG_def by blast
qed

theorem anti_ex_conj_beta_ground_G:
  assumes wid: "W_ID" and bg: "BETA_GROUND_G" and fact: "FACT"
      and cj: "CONJ_BIN" and ex: "EX_PART" and tra: "TRANS_P" and anti: "ASYM_ANTI"
      and q: "T q"
  shows "conj (exq f_id) q = exq f_id"
proof -
  let ?E = "exq f_id"
  have ad: "adm f_id" using wid unfolding W_ID_def .
  have step: "G {p} (app f_id p)" if "T p" for p
  proof -
    have "T (den (e0(0:=p)) (Var 0))" using that by simp
    hence "G {den (e0(0:=p)) (Var 0)} (app (lam 0 (Var 0) e0) p)"
      using bg unfolding BETA_GROUND_G_def by blast
    thus ?thesis unfolding f_id_def by simp
  qed
  have inst: "PG p ?E" if "T p" for p
  proof -
    have g: "G {p} (app f_id p)" using step[OF that] .
    hence a: "PG p (app f_id p)" unfolding PG_def by blast
    have "T (app f_id p)" using fact g unfolding FACT_def by blast
    hence "PG (app f_id p) ?E" using ex ad unfolding EX_PART_def by blast
    thus ?thesis using tra a unfolding TRANS_P_def by blast
  qed
  have TE: "T ?E" using PG_fact(2)[OF fact inst[OF q]] .
  have "G {?E, q} (conj ?E q)" using cj TE q unfolding CONJ_BIN_def by blast
  hence up: "PG ?E (conj ?E q)" unfolding PG_def by blast
  have "T (conj ?E q)" using PG_fact(2)[OF fact up] .
  hence down: "PG (conj ?E q) ?E" using inst by blast
  have "?E = conj ?E q" using anti up down unfolding ASYM_ANTI_def by blast
  thus ?thesis by simp
qed

section \<open>(E) Wilhelm 2021: symmetry from reflexivity and Leibniz's law\<close>

text \<open>Wilhelm 2021 p. 1: "'\<approx>' obeys the usual principles of identity: in particular,
  '\<approx>' is reflexive and conforms to a version of Leibniz's law". wilhelm_thm1 assumes
  reflexivity and symmetry (REFLSYM_Q) and substitution into the grounded place
  (RESP_R). With Leibniz's law in its usual form, substitution into any context, both
  follow from reflexivity: symmetry by substituting into the context z \<approx> a. So
  wilhelm_thm1's hypotheses are consequences of the usual reading of Wilhelm's premises.\<close>

definition "LEIBNIZ_Q Q \<longleftrightarrow> (\<forall>P a b. Q a b \<longrightarrow> P a \<longrightarrow> P b)"

lemma leibniz_reflsym: assumes "\<forall>a. Q a a" "LEIBNIZ_Q Q" shows "REFLSYM_Q Q"
proof -
  have "Q b a" if "Q a b" for a b
  proof -
    have "\<forall>P. Q a b \<longrightarrow> P a \<longrightarrow> P b" using assms(2) unfolding LEIBNIZ_Q_def by blast
    hence "Q a b \<longrightarrow> Q a a \<longrightarrow> Q b a" by (rule allE[where x = "\<lambda>z. Q z a"])
    thus ?thesis using that assms(1) by blast
  qed
  thus ?thesis using assms(1) unfolding REFLSYM_Q_def by blast
qed

lemma leibniz_resp_r: assumes "LEIBNIZ_Q Q" shows "RESP_R R Q"
  unfolding RESP_R_def
proof (intro allI impI)
  fix a b b' assume "Q b b'" "R a b"
  have "\<forall>P. Q b b' \<longrightarrow> P b \<longrightarrow> P b'" using assms unfolding LEIBNIZ_Q_def by blast
  hence "Q b b' \<longrightarrow> R a b \<longrightarrow> R a b'" by (rule allE[where x = "\<lambda>z. R a z"])
  thus "R a b'" using \<open>Q b b'\<close> \<open>R a b\<close> by blast
qed

corollary wilhelm_thm1_leibniz:
  assumes "W1 e R Q" "W4 e R Q" "W5 e R Q" "W6 e R" "W7 Q" "\<forall>a. Q a a" "LEIBNIZ_Q Q"
  shows False
  using wilhelm_thm1[OF assms(1-5) leibniz_resp_r[OF assms(7)] leibniz_reflsym[OF assms(6,7)]] .

end
