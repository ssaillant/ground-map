theory Audit_Reconstructions
  imports Antisymmetry_Collapse Korbmacher_Typed
begin

text \<open>
  Checks made for the audit of the argument reconstructions (docs/audit-reconstructions-2026-12-02.md),
  registry 0.9.6-draft. Nothing here changes a registry entry, target or result. The
  three definitions below (FINE_STAR, FACT_TR, EX_PART_A) are NOT registry entries: they transcribe
  a principle printed in a source, so that the audit can test what the source's own
  formulation of an argument needs. Nothing here is an axiom.

  (A) Fine 2010 p. 104, principle (*): "p = |A|, \<not>T(p) \<prec> A / \<bottom>" - a statement A is not
      helped to be grounded by the non-truth of the proposition that A. Fine says that with
      Factivity and Disjunctive Elimination (*) can replace Truth Introduction in the
      Universal Argument for Propositions. Checked: with the sources' Aristotelian
      principle TR.PART.A, the universal target is refuted with (*) in place of TS.FULL
      (fine_universal_star), and so is the particular argument for propositions
      (fine_particular_star; that extension is the audit's, not Fine's); so model MK, which
      satisfies every other entry of those packages, fails (*).
  (B) Korbmacher 2018b p. 198, Lemma 1, read with his one truth predicate Tr translated
      uniformly as "the truth ascription is true" (T (tr x)). Then his factivity axiom G3
      (p. 196, "\<forall>x\<forall>y(x \<lhd> y \<longrightarrow> Tr(x) \<and> Tr(y))") is FACT_TR below, his U6 (p. 197) is EX_PART_A
      and his APT is TR.PART.A. Checked: W.TR, BETA.ID, EX_PART_A, TR.PART.A, FACT_TR, TRANS.P,
      IRR.F and one true truth ascription (his step 2) are inconsistent, step by step as in
      his proof (korbmacher_lemma1_uniformA); with EX.PART in place of EX_PART_A as well
      (korbmacher_lemma1_uniform). No truth schema beyond that one instance is used, and MK,
      which satisfies the rest, fails FACT_TR.
  (C) Finding F27: the hypotheses of not_antisymmetric and mutual_ground_exists (the
      one-world entries W.ID, BETA.ID, FACT, CONJ.BIN, EX.PART, and the modal clauses
      M_EX, M_SOME, M_CONJ, M_NEG, ACT with a contingent truth) are jointly satisfiable:
      model MV with a two-world valuation in which only "something is the case" holds at
      the second world. The clauses are restated for MV's types, as in every gsig
      certificate; they are not registry entries.
\<close>

section \<open>(A) Fine's principle (*) closes the source form of the universal argument\<close>

context gsig
begin

text \<open>Fine 2010 p. 104, (*), with "\<not>T(p)" read as the proposition neg (tr p) and "\<prec>" as PG.\<close>
definition FINE_STAR :: bool where
  "FINE_STAR \<longleftrightarrow> (\<forall>p. \<not> PG (neg (tr p)) p)"

lemma app_f_tem: "BETA_ID \<Longrightarrow> app f_tem p = disj (tr p) (neg (tr p))"
  unfolding BETA_ID_def f_tem_def by simp

lemma app_f_tr: "BETA_ID \<Longrightarrow> app f_tr p = tr p"
  unfolding BETA_ID_def f_tr_def by simp

theorem fine_universal_star:
  assumes wt: "W_TEM" and beta: "BETA_ID" and cl: "CL_PROP'" and clq: "CL_QUANT'"
      and ug: "ALL_PART" and dg: "DISJ_PART" and pa: "TR_PART_A" and star: "FINE_STAR"
      and tra: "TRANS_P" and irr: "IRR_F"
  shows False
proof -
  have ad: "adm f_tem" using wt unfolding W_TEM_def .
  define s where "s = allq f_tem"
  define d where "d = disj (tr s) (neg (tr s))"
  have cd: "\<And>p q. T (disj p q) \<longleftrightarrow> T p \<or> T q" using cl unfolding CL_PROP'_def by blast
  have cn: "\<And>p. T (neg p) \<longleftrightarrow> \<not> T p" using cl unfolding CL_PROP'_def by blast
  have vals: "\<forall>b. T (app f_tem b)" using app_f_tem[OF beta] cd cn by simp
  hence Ts: "T s" using clq unfolding CL_QUANT'_def s_def by blast
  have "PG (app f_tem s) s" using ug ad vals unfolding ALL_PART_def s_def by blast
  hence d_s: "PG d s" using app_f_tem[OF beta] unfolding d_def by simp
  show False
  proof (cases "T (tr s)")
    case True
    have a: "PG s (tr s)" using pa True unfolding TR_PART_A_def by blast
    have b: "PG (tr s) d" using dg True unfolding DISJ_PART_def d_def by blast
    have "PG s s" using tra a b d_s unfolding TRANS_P_def by blast
    thus False using irr unfolding IRR_F_def PG_def by blast
  next
    case False
    hence "T (neg (tr s))" using cn by blast
    hence "PG (neg (tr s)) d" using dg unfolding DISJ_PART_def d_def by blast
    hence "PG (neg (tr s)) s" using tra d_s unfolding TRANS_P_def by blast
    thus False using star unfolding FINE_STAR_def by blast
  qed
qed

text \<open>The same with the existential rule (P.FINE.PARTICULAR.PROPS). Fine applies (*) only
  to the universal argument (p. 104); this extension is the audit's, not his.\<close>

theorem fine_particular_star:
  assumes wt: "W_TEM" and beta: "BETA_ID" and cl: "CL_PROP'"
      and eg: "EX_PART" and dg: "DISJ_PART" and pa: "TR_PART_A" and star: "FINE_STAR"
      and tra: "TRANS_P" and irr: "IRR_F"
  shows False
proof -
  have ad: "adm f_tem" using wt unfolding W_TEM_def .
  define e where "e = exq f_tem"
  define d where "d = disj (tr e) (neg (tr e))"
  have cd: "\<And>p q. T (disj p q) \<longleftrightarrow> T p \<or> T q" using cl unfolding CL_PROP'_def by blast
  have cn: "\<And>p. T (neg p) \<longleftrightarrow> \<not> T p" using cl unfolding CL_PROP'_def by blast
  have "T (app f_tem e)" using app_f_tem[OF beta] cd cn by simp
  hence "PG (app f_tem e) e" using eg ad unfolding EX_PART_def e_def by blast
  hence d_e: "PG d e" using app_f_tem[OF beta] unfolding d_def by simp
  show False
  proof (cases "T (tr e)")
    case True
    have a: "PG e (tr e)" using pa True unfolding TR_PART_A_def by blast
    have b: "PG (tr e) d" using dg True unfolding DISJ_PART_def d_def by blast
    have "PG e e" using tra a b d_e unfolding TRANS_P_def by blast
    thus False using irr unfolding IRR_F_def PG_def by blast
  next
    case False
    hence "T (neg (tr e))" using cn by blast
    hence "PG (neg (tr e)) d" using dg unfolding DISJ_PART_def d_def by blast
    hence "PG (neg (tr e)) e" using tra d_e unfolding TRANS_P_def by blast
    thus False using star unfolding FINE_STAR_def by blast
  qed
qed

section \<open>(B) Korbmacher's Lemma 1 with his truth predicate translated uniformly\<close>

text \<open>Korbmacher's G3 (korbmacher2018b p. 196) with Tr(x) read as T (tr x).\<close>
definition FACT_TR :: bool where
  "FACT_TR \<longleftrightarrow> (\<forall>\<Gamma> p. G \<Gamma> p \<longrightarrow> T (tr p) \<and> (\<forall>q\<in>\<Gamma>. T (tr q)))"

theorem korbmacher_lemma1_uniform:
  assumes wt: "W_TR" and beta: "BETA_ID" and ex: "EX_PART" and pa: "TR_PART_A"
      and g3: "FACT_TR" and tra: "TRANS_P" and irr: "IRR_F"
      and step2: "T (tr a)"
  shows False
proof -
  have ad: "adm f_tr" using wt unfolding W_TR_def .
  define E where "E = exq f_tr"
  have "T (app f_tr a)" using step2 app_f_tr[OF beta] by simp
  hence "PG (app f_tr a) E" using ex ad unfolding EX_PART_def E_def by blast
  then obtain \<Gamma> where "G \<Gamma> E" unfolding PG_def by blast
  hence TtrE: "T (tr E)" using g3 unfolding FACT_TR_def by blast
  have a: "PG E (tr E)" using pa TtrE unfolding TR_PART_A_def by blast
  have "T (app f_tr E)" using TtrE app_f_tr[OF beta] by simp
  hence "PG (app f_tr E) E" using ex ad unfolding EX_PART_def E_def by blast
  hence b: "PG (tr E) E" using app_f_tr[OF beta] by simp
  have "PG E E" using tra a b unfolding TRANS_P_def by blast
  thus False using irr unfolding IRR_F_def PG_def by blast
qed

text \<open>Fully uniform reading: every asserted "Tr(x)" of Korbmacher's, including the
  antecedent of his existential axiom U6 (p. 197, "\<forall>x\<forall>t\<forall>v(Tr(x(t/v)) \<longrightarrow> x(t/v) \<lhd> \<exists>.vx)"), read as T (tr x). The entry EX.PART reads
  U6's antecedent as T x; EX_PART_A is the uniform alternative. Not a registry entry.\<close>
definition EX_PART_A :: bool where
  "EX_PART_A \<longleftrightarrow> (\<forall>f p. adm f \<longrightarrow> T (tr (app f p)) \<longrightarrow> PG (app f p) (exq f))"

theorem korbmacher_lemma1_uniformA:
  assumes wt: "W_TR" and beta: "BETA_ID" and ex: "EX_PART_A" and pa: "TR_PART_A"
      and g3: "FACT_TR" and tra: "TRANS_P" and irr: "IRR_F"
      and step2: "T (tr a)"
  shows False
proof -
  have ad: "adm f_tr" using wt unfolding W_TR_def .
  define E where "E = exq f_tr"
  have "PG a (tr a)" using pa step2 unfolding TR_PART_A_def by blast           (* step 3 *)
  then obtain \<Gamma> where "G \<Gamma> (tr a)" unfolding PG_def by blast
  hence "T (tr (tr a))" using g3 unfolding FACT_TR_def by blast                (* step 4 *)
  hence "T (tr (app f_tr a))" using app_f_tr[OF beta] by simp
  hence "PG (app f_tr a) E" using ex ad unfolding EX_PART_A_def E_def by blast
  then obtain \<Delta> where "G \<Delta> E" unfolding PG_def by blast                   (* step 5 *)
  hence TtrE: "T (tr E)" using g3 unfolding FACT_TR_def by blast              (* step 6 *)
  have a: "PG E (tr E)" using pa TtrE unfolding TR_PART_A_def by blast         (* step 7 *)
  then obtain \<Theta> where "G \<Theta> (tr E)" unfolding PG_def by blast
  hence "T (tr (tr E))" using g3 unfolding FACT_TR_def by blast                (* step 8 *)
  hence "T (tr (app f_tr E))" using app_f_tr[OF beta] by simp
  hence "PG (app f_tr E) E" using ex ad unfolding EX_PART_A_def E_def by blast
  hence b: "PG (tr E) E" using app_f_tr[OF beta] by simp                       (* step 9 *)
  have "PG E E" using tra a b unfolding TRANS_P_def by blast                    (* step 10 *)
  thus False using irr unfolding IRR_F_def PG_def by blast                      (* step 11 *)
qed

end

text \<open>The same theorems for the registry's own constants.\<close>

lemma K_FINE_STAR: "K.FINE_STAR \<longleftrightarrow> (\<forall>p. \<not> PG (neg (tr p)) p)"
  unfolding K.FINE_STAR_def K_aux ..

lemma K_FACT_TR: "K.FACT_TR \<longleftrightarrow> (\<forall>\<Gamma> p. G \<Gamma> p \<longrightarrow> T (tr p) \<and> (\<forall>q\<in>\<Gamma>. T (tr q)))"
  unfolding K.FACT_TR_def ..

theorem fine_universal_star_registry:
  assumes "W_TEM" "BETA_ID" "CL_PROP" "CL_QUANT" "ALL_PART" "DISJ_PART" "TR_PART_A"
      and star: "\<forall>p. \<not> PG (neg (tr p)) p"
      and "TRANS_P" "IRR_F"
  shows False
  using K.fine_universal_star assms star
  unfolding K_FINE_STAR K_faithful K_faithful_more K_faithful_sep K_faithful_korb
  by blast

theorem korbmacher_lemma1_uniform_registry:
  assumes "W_TR" "BETA_ID" "EX_PART" "TR_PART_A"
      and g3: "\<forall>\<Gamma> p. G \<Gamma> p \<longrightarrow> T (tr p) \<and> (\<forall>q\<in>\<Gamma>. T (tr q))"
      and "TRANS_P" "IRR_F" "T (tr a)"
  shows False
  using K.korbmacher_lemma1_uniform assms g3
  unfolding K_FACT_TR K_faithful K_faithful_more K_faithful_sep K_faithful_korb
  by blast

text \<open>Model MK satisfies every other premise of the two theorems, so it fails (*) and the
  uniform reading of G3. These are the principles that MK's escape from the source form of
  the truth targets gives up (compare MK_neg_tr_grounds and MK_blocks).\<close>

theorem fine_particular_star_registry:
  assumes "W_TEM" "BETA_ID" "CL_PROP" "EX_PART" "DISJ_PART" "TR_PART_A"
      and star: "\<forall>p. \<not> PG (neg (tr p)) p"
      and "TRANS_P" "IRR_F"
  shows False
  using K.fine_particular_star assms star
  unfolding K_FINE_STAR K_faithful K_faithful_more K_faithful_sep K_faithful_korb
  by blast

corollary MK_not_FINE_STAR: "\<not> MK.FINE_STAR"
  using MK.fine_universal_star MK_truth_targets_source_form by blast

lemma MK_some_true_ascription: "fst (trK (True, (0, 0)))"
  by (simp add: trK_def)

corollary MK_not_FACT_TR: "\<not> MK.FACT_TR"
proof
  assume g3: "MK.FACT_TR"
  have "MK.W_TR" "MK.BETA_ID" "MK.TR_PART_A" "MK.TRANS_P" "MK.IRR_F"
    using MK_package by blast+
  moreover have "MK.EX_PART" using MK_quant(1) MK.EX_FULL_PART_K by blast
  ultimately show False
    using MK.korbmacher_lemma1_uniform[OF _ _ _ _ g3 _ _ MK_some_true_ascription] by blast
qed

section \<open>(C) F27: the modal premises are satisfiable together with the one-world package\<close>

text \<open>Two worlds. At the actual world (True) truth is MV's truth; at the other world only
  MV's one true quantified proposition (True, Top 0) holds. That proposition is
  exqV f for every f with a true value, in particular "something is the case".\<close>

definition VV :: "bool \<Rightarrow> pv \<Rightarrow> bool" where
  "VV w p \<longleftrightarrow> (if w then fst p else p = (True, Top 0))"

lemma upV_not_Top0: "upV x \<noteq> Top 0" by (cases x) simp_all

theorem MV_F27_premises:
  "MV.W_ID \<and> MV.BETA_ID \<and> MV.FACT \<and> MV.CONJ_BIN \<and> MV.EX_PART"
  "\<forall>w f p. VV w (f p) \<longrightarrow> VV w (exqV f)"                    (* M_EX, app f p = f p in MV *)
  "\<forall>w. \<exists>p. VV w p"                                         (* M_SOME *)
  "\<forall>w p q. VV w (cjV p q) \<longrightarrow> VV w q"                     (* M_CONJ *)
  "\<forall>w p. VV w (ngV p) \<longrightarrow> \<not> VV w p"                        (* M_NEG *)
  "\<forall>p. VV True p \<longleftrightarrow> fst p"                                (* ACT *)
  "\<exists>q w. VV True q \<and> \<not> VV w q"                             (* a contingent truth *)
proof -
  show "MV.W_ID \<and> MV.BETA_ID \<and> MV.FACT \<and> MV.CONJ_BIN \<and> MV.EX_PART"
  proof -
    have "MV.EX_PART" using MV_EX_FULL unfolding MV.EX_FULL_def MV.EX_PART_def MV.PG_def by blast
    thus ?thesis using MV_W MV_BETA_ID MV_core MV_CONJ_BIN by blast
  qed
  show "\<forall>w f p. VV w (f p) \<longrightarrow> VV w (exqV f)"
  proof (intro allI impI)
    fix w and f :: "pv \<Rightarrow> pv" and p assume h: "VV w (f p)"
    hence "fst (f p)" by (cases w) (auto simp: VV_def)
    hence "\<exists>p. fst (f p)" by blast
    thus "VV w (exqV f)" by (cases w) (simp_all add: VV_def exqV_def)
  qed
  show "\<forall>w. \<exists>p. VV w p"
    by (auto simp: VV_def intro: exI[of _ "(True, Top 0)"])
  show "\<forall>w p q. VV w (cjV p q) \<longrightarrow> VV w q"
    by (auto simp: VV_def cjV_def upV_not_Top0)
  show "\<forall>w p. VV w (ngV p) \<longrightarrow> \<not> VV w p"
    by (auto simp: VV_def ngV_def upV_not_Top0)
  show "\<forall>p. VV True p \<longleftrightarrow> fst p"
    by (simp add: VV_def)
  show "\<exists>q w. VV True q \<and> \<not> VV w q"
    by (rule exI[of _ "(True, L 0)"], rule exI[of _ False]) (simp add: VV_def)
qed

end
