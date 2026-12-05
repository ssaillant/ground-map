theory Conj_Elim
  imports Handbook_Leads
begin

text \<open>Vogt's Conjunction Elimination (vogt2026 p. 2826, proposed entry CONJ.ELIM) against
  the reverse direction of finding F27, in the lean signature of Antisymmetry_Collapse.thy.

  Vogt: "Conjunction Elimination: If p \<and> q < r, then p, q < r", used with "Irreflexivity:
  For no p, q1, q2, ...: p, q1, q2, ... < p" to prove that a fact is never grounded by a
  fact of which it is a factual part. Applied to F27: the singleton full ground
  E \<and> q < E becomes E, q < E, with E among its own grounds.

  What is checked here.
  (1) vogt_step: CONJ.ELIM and irreflexivity alone exclude E \<and> q < E as a singleton full
      ground. No contingency, antisymmetry, existential or conjunction rule is used.
  (2) kramer_first: the unrestricted singleton rule L_EX (EX.FULL at f_id) already
      contradicts irreflexivity through the instance E itself, so (1) adds a refutation
      only where the existential rule spares E. L_EX_NS is that restriction (our
      construction, not a published entry): each true instance other than E fully
      grounds E. ns_refuted: L_EX_NS, CONJ.ELIM and irreflexivity are inconsistent once
      some truth q makes E \<and> q differ from E (e.g. a contingent q).
  (3) F27's checked theorem uses EX.PART: E \<and> q belongs to some full ground of E,
      possibly with other members. CONJ.ELIM speaks of a conjunction standing alone.
      Model LV (no Cut): FACT, CONJ.BIN, the partial non-self rule L_EX_PART_NS, CONJ.ELIM,
      irreflexivity, classical truth and a contingent truth, with E and E \<and> q helping to
      ground each other. So the stated rule does not block the partial derivation.
  (4) cut_refutes: with Cut, CONJ.BIN does the elimination in context (E, q replace
      E \<and> q inside a larger ground), and L_EX_PART_NS, CONJ.BIN, Cut and irreflexivity are
      inconsistent with a contingent truth, without CONJ.ELIM. Transitivity of partial
      ground, which Cut implies, has the same effect; model LV must and does fail it.
  Upshot: CONJ.ELIM does independent work against F27's reverse step only in packages
  with irreflexivity, an existential rule that spares the self-instance, and neither Cut
  nor transitivity of partial ground.\<close>

context lean
begin
definition L_CONJ_ELIM :: bool where
  "L_CONJ_ELIM \<longleftrightarrow> (\<forall>p q c. Gr {cj p q} c \<longrightarrow> Gr {p, q} c)"
definition L_IRR :: bool where
  "L_IRR \<longleftrightarrow> (\<forall>\<Gamma> c. Gr \<Gamma> c \<longrightarrow> c \<notin> \<Gamma>)"
definition L_EX_NS :: bool where
  "L_EX_NS \<longleftrightarrow> (\<forall>p. V a p \<and> p \<noteq> E \<longrightarrow> Gr {p} E)"
definition L_EX_PART_NS :: bool where
  "L_EX_PART_NS \<longleftrightarrow> (\<forall>p. V a p \<and> p \<noteq> E \<longrightarrow> PGr p E)"
definition L_CUT :: bool where
  "L_CUT \<longleftrightarrow> (\<forall>\<Gamma> \<Delta> c d. Gr \<Gamma> c \<and> d \<in> \<Gamma> \<and> Gr \<Delta> d \<longrightarrow> Gr ((\<Gamma> - {d}) \<union> \<Delta>) c)"

theorem vogt_step:
  assumes "L_CONJ_ELIM" "L_IRR"
  shows "\<not> Gr {cj p q} p" "\<not> Gr {cj q p} p"
proof -
  show "\<not> Gr {cj p q} p"
  proof
    assume "Gr {cj p q} p"
    hence "Gr {p, q} p" using assms(1) unfolding L_CONJ_ELIM_def by blast
    thus False using assms(2) unfolding L_IRR_def by blast
  qed
  show "\<not> Gr {cj q p} p"
  proof
    assume "Gr {cj q p} p"
    hence "Gr {q, p} p" using assms(1) unfolding L_CONJ_ELIM_def by blast
    thus False using assms(2) unfolding L_IRR_def by blast
  qed
qed

corollary vogt_F27_singleton:
  assumes "L_CONJ_ELIM" "L_IRR"
  shows "\<not> Gr {cj E q} E"
  using vogt_step[OF assms] by blast

theorem kramer_first:
  assumes "L_EX" "L_IRR" "V a E"
  shows False
proof -
  have "Gr {E} E" using assms(1,3) unfolding L_EX_def by blast
  thus False using assms(2) unfolding L_IRR_def by blast
qed

theorem ns_refuted:
  assumes "L_FACT" "L_CONJ" "L_EX_NS" "L_CONJ_ELIM" "L_IRR" "L_CL"
      and q: "V a q" and d: "cj E q \<noteq> E"
  shows False
proof -
  have TE: "V a E" using assms(6) q unfolding L_CL_def by blast
  have "V a (cj E q)" using assms(6) TE q unfolding L_CL_def by blast
  hence "Gr {cj E q} E" using assms(3) d unfolding L_EX_NS_def by blast
  thus False using vogt_F27_singleton[OF assms(4,5)] by blast
qed

corollary ns_refuted_contingent:
  assumes "L_FACT" "L_CONJ" "L_EX_NS" "L_CONJ_ELIM" "L_IRR" "L_CL" "CONTINGENT"
  shows False
proof -
  obtain q w where q: "V a q" and nq: "\<not> V w q" using assms(7) unfolding CONTINGENT_def by blast
  have "V w E" using assms(6) q unfolding L_CL_def by blast
  moreover have "\<not> V w (cj E q)" using assms(6) nq unfolding L_CL_def by blast
  ultimately have "cj E q \<noteq> E" by auto
  thus False using ns_refuted[OF assms(1-6) q] by blast
qed

theorem cut_refutes:
  assumes "L_CONJ" "L_EX_PART_NS" "L_CUT" "L_IRR" "L_CL" and q: "V a q" and d: "cj E q \<noteq> E"
  shows False
proof -
  have TE: "V a E" using assms(5) q unfolding L_CL_def by blast
  have "V a (cj E q)" using assms(5) TE q unfolding L_CL_def by blast
  hence "PGr (cj E q) E" using assms(2) d unfolding L_EX_PART_NS_def by blast
  then obtain \<Gamma> where m: "cj E q \<in> \<Gamma>" and g: "Gr \<Gamma> E" unfolding PGr_def by blast
  have c: "Gr {E, q} (cj E q)" using assms(1) TE q unfolding L_CONJ_def by blast
  have "Gr ((\<Gamma> - {cj E q}) \<union> {E, q}) E"
    using assms(3) g m c unfolding L_CUT_def by blast
  moreover have "E \<in> (\<Gamma> - {cj E q}) \<union> {E, q}" by blast
  ultimately show False using assms(4) unfolding L_IRR_def by blast
qed

theorem trans_refutes:
  assumes "L_CONJ" "L_EX_PART_NS" "L_TRANS" "L_IRR" "L_CL" and q: "V a q" and d: "cj E q \<noteq> E"
  shows False
proof -
  have TE: "V a E" using assms(5) q unfolding L_CL_def by blast
  have "V a (cj E q)" using assms(5) TE q unfolding L_CL_def by blast
  hence down: "PGr (cj E q) E" using assms(2) d unfolding L_EX_PART_NS_def by blast
  have "Gr {E, q} (cj E q)" using assms(1) TE q unfolding L_CONJ_def by blast
  hence up: "PGr E (cj E q)" unfolding PGr_def by blast
  have "PGr E E" using assms(3) up down unfolding L_TRANS_def by blast
  thus False using assms(4) unfolding PGr_def L_IRR_def by blast
qed
end

subsection \<open>Model LV: Vogt's rule and irreflexivity without Cut, F27's partial cycle intact\<close>

text \<open>Propositions as in model LE (truth at the two worlds, a tier, a flag for E). A set
  of actual truths fully grounds an actual truth c other than E when every member has a
  lower tier; it fully grounds E when it has at least two members and E is not among
  them. No conjunction is a singleton full ground of E, so CONJ.ELIM holds at E
  vacuously; below E it holds because a conjunction's tier exceeds its conjuncts'.\<close>

definition GV :: "pe set \<Rightarrow> pe \<Rightarrow> bool" where
  "GV \<Gamma> c \<longleftrightarrow> (\<forall>p\<in>\<Gamma>. acte p) \<and> acte c \<and>
     (if c = EE then EE \<notin> \<Gamma> \<and> (\<exists>x\<in>\<Gamma>. \<exists>y\<in>\<Gamma>. x \<noteq> y)
      else \<Gamma> \<noteq> {} \<and> (\<forall>p\<in>\<Gamma>. leve p < leve c))"

interpretation LV: lean VE True cjE ngE EE GV .

lemma cjE_ne_EE: "cjE p q \<noteq> EE" unfolding cjE_def EE_def by simp

lemma cjE_ne_left: "cjE p q \<noteq> p"
proof
  assume "cjE p q = p"
  hence "leve (cjE p q) = leve p" by simp
  thus False unfolding cjE_def by simp
qed

lemma LV_FACT: "LV.L_FACT" unfolding LV.L_FACT_def unfolding GV_def VE_def by auto

lemma LV_CONJ: "LV.L_CONJ"
  unfolding LV.L_CONJ_def
proof (intro allI impI)
  fix p q assume "VE True p \<and> VE True q"
  hence "acte p" "acte q" unfolding VE_def by simp_all
  thus "GV {p, q} (cjE p q)" unfolding GV_def using cjE_ne_EE[of p q]
    by (simp add: cjE_def less_Suc_eq_le)
qed

lemma LV_CONJ_ELIM: "LV.L_CONJ_ELIM"
  unfolding LV.L_CONJ_ELIM_def
proof (intro allI impI)
  fix p q c assume g: "GV {cjE p q} c"
  have ne: "c \<noteq> EE"
  proof
    assume "c = EE"
    with g show False unfolding GV_def by auto
  qed
  have a: "acte (cjE p q)" "acte c" "leve (cjE p q) < leve c" using g ne unfolding GV_def by auto
  hence "acte p" "acte q" unfolding cjE_def by simp_all
  moreover have "leve p < leve c" "leve q < leve c" using a(3) unfolding cjE_def by auto
  ultimately show "GV {p, q} c" using a(2) ne unfolding GV_def by simp
qed

lemma LV_IRR: "LV.L_IRR"
  unfolding LV.L_IRR_def
proof (intro allI impI)
  fix \<Gamma> c assume g: "GV \<Gamma> c"
  show "c \<notin> \<Gamma>"
  proof (cases "c = EE")
    case True thus ?thesis using g unfolding GV_def by simp
  next
    case False thus ?thesis using g unfolding GV_def by auto
  qed
qed

lemma LV_EX_PART_NS: "LV.L_EX_PART_NS"
  unfolding LV.L_EX_PART_NS_def
proof (intro allI impI)
  fix p assume h: "VE True p \<and> p \<noteq> EE"
  hence ap: "acte p" unfolding VE_def by simp
  have "GV {p, cjE p p} EE"
    unfolding GV_def using ap h cjE_ne_EE[of p p] cjE_ne_left[of p p]
    by (auto simp add: cjE_def EE_def)
  thus "LV.PGr p EE" unfolding LV.PGr_def by blast
qed

lemma LV_CL: "LV.L_CL"
proof -
  have "\<exists>p. VE w p" for w by (rule exI[of _ EE]) (simp add: VE_def EE_def)
  thus ?thesis unfolding LV.L_CL_def unfolding VE_def cjE_def ngE_def EE_def by auto
qed

lemma LV_CONTINGENT: "LV.CONTINGENT"
  unfolding LV.CONTINGENT_def
  by (rule exI[of _ qE], rule exI[of _ False]) (simp add: VE_def qE_def)

theorem LV_model:
  "LV.L_FACT \<and> LV.L_CONJ \<and> LV.L_EX_PART_NS \<and> LV.L_CONJ_ELIM \<and> LV.L_IRR \<and> LV.L_CL
   \<and> LV.CONTINGENT
   \<and> LV.PGr EE (cjE EE qE) \<and> LV.PGr (cjE EE qE) EE \<and> \<not> VE False (cjE EE qE)
   \<and> \<not> LV.L_CUT \<and> \<not> LV.L_TRANS"
proof -
  have aq: "acte qE" "\<not> othe qE" by (simp_all add: qE_def)
  have up: "LV.PGr EE (cjE EE qE)"
  proof -
    have "GV {EE, qE} (cjE EE qE)" using LV_CONJ aq unfolding LV.L_CONJ_def VE_def
      by (simp add: EE_def)
    thus ?thesis unfolding LV.PGr_def by blast
  qed
  have dn: "LV.PGr (cjE EE qE) EE"
  proof -
    have "VE True (cjE EE qE)" using aq by (simp add: VE_def cjE_def EE_def)
    thus ?thesis using LV_EX_PART_NS cjE_ne_EE unfolding LV.L_EX_PART_NS_def by blast
  qed
  have nf: "\<not> VE False (cjE EE qE)" using aq by (simp add: VE_def cjE_def)
  have nt: "\<not> LV.L_TRANS"
  proof
    assume "LV.L_TRANS"
    hence "LV.PGr EE EE" using up dn unfolding LV.L_TRANS_def by blast
    thus False using LV_IRR unfolding LV.PGr_def LV.L_IRR_def by blast
  qed
  have nc: "\<not> LV.L_CUT"
  proof
    assume "LV.L_CUT"
    moreover have "VE True qE" using aq by (simp add: VE_def)
    ultimately show False
      using LV.cut_refutes[OF LV_CONJ LV_EX_PART_NS _ LV_IRR LV_CL] cjE_ne_EE by blast
  qed
  show ?thesis using LV_FACT LV_CONJ LV_EX_PART_NS LV_CONJ_ELIM LV_IRR LV_CL LV_CONTINGENT
    up dn nf nt nc by blast
qed

end
