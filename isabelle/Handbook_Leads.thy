theory Handbook_Leads
  imports Antisymmetry_Collapse
begin

text \<open>Two ways out of finding F27 suggested by the Routledge Handbook of Metaphysical
  Grounding (Raven ed. 2020), checked in the lean signature of Antisymmetry_Collapse.thy
  (worlds, conjunction, negation, one existential E = "something is the case", and ground).

  (1) Fine's weak existential grounding (fine2010 p. 108, EX.WEAK; restated in McSweeney,
  "Logic", Handbook p. 456): some true instance helps ground a true existential. In the
  lean signature every proposition is an instance of E (BETA.ID at f_id), so the rule says
  that some truth helps ground E. Model LB satisfies it, with ground asymmetric and a
  contingent truth; so EX.WEAK does not give the mutual ground of lean_mutual.

  (2) Bolzano's view as Roski reports it (Handbook pp. 82-83): the truth that there is
  something is ungrounded. Model LE: E grounds conjunctions but nothing grounds E. The
  existential rule of the lean signature is then false at every instance; since E is the
  only existential of that signature, the restriction "every existential other than E is
  grounded by each true instance" holds vacuously and is not tested here.\<close>

context lean
begin
definition L_EX_WEAK :: bool where
  "L_EX_WEAK \<longleftrightarrow> (V a E \<longrightarrow> (\<exists>p. V a p \<and> PGr p E))"
definition L_E_UNGROUNDED :: bool where
  "L_E_UNGROUNDED \<longleftrightarrow> (\<forall>\<Gamma>. \<not> Gr \<Gamma> E)"
end

subsection \<open>(1) LB satisfies the weak existential rule\<close>

theorem LB_EX_WEAK: "LB.L_EX_WEAK"
proof -
  have "VB True qB" by (simp add: VB_def qB_def)
  moreover have "LB.PGr qB EB" unfolding LB_PG by (simp add: qB_def EB_def)
  ultimately show ?thesis unfolding LB.L_EX_WEAK_def by blast
qed

theorem LB_weak_way_out:
  "LB.L_FACT \<and> LB.L_CONJ \<and> LB.L_EX_WEAK \<and> LB.L_ASYM \<and> LB.L_ANTI \<and> LB.L_TRANS
   \<and> LB.L_CL \<and> LB.CONTINGENT \<and> \<not> LB.L_EX
   \<and> \<not> (\<exists>p r. LB.PGr p r \<and> LB.PGr r p)"
proof -
  have "\<not> (\<exists>p r. LB.PGr p r \<and> LB.PGr r p)" unfolding LB_PG by auto
  thus ?thesis using LB_model LB_EX_WEAK by blast
qed

subsection \<open>(2) Model LE: "something is the case" is ungrounded\<close>

text \<open>Propositions carry a flag that marks E, so that no conjunction coincides with E
  (in LB the conjunction of two tier-0 truths true at both worlds is EB itself).\<close>

record pe =
  acte :: bool
  othe :: bool
  leve :: nat
  ise :: bool

definition VE :: "bool \<Rightarrow> pe \<Rightarrow> bool" where "VE w p = (if w then acte p else othe p)"
definition cjE :: "pe \<Rightarrow> pe \<Rightarrow> pe" where
  "cjE p q = \<lparr>acte = acte p \<and> acte q, othe = othe p \<and> othe q,
              leve = Suc (max (leve p) (leve q)), ise = False\<rparr>"
definition ngE :: "pe \<Rightarrow> pe" where
  "ngE p = \<lparr>acte = \<not> acte p, othe = \<not> othe p, leve = Suc (leve p), ise = False\<rparr>"
definition EE :: pe where "EE = \<lparr>acte = True, othe = True, leve = 1, ise = True\<rparr>"
definition GE :: "pe set \<Rightarrow> pe \<Rightarrow> bool" where
  "GE \<Gamma> c \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> (\<forall>p\<in>\<Gamma>. acte p) \<and> acte c \<and> (\<forall>p\<in>\<Gamma>. leve p < leve c)
     \<and> \<not> ise c"
definition qE :: pe where "qE = \<lparr>acte = True, othe = False, leve = 0, ise = False\<rparr>"

interpretation LE: lean VE True cjE ngE EE GE .

lemma LE_PG: "LE.PGr p q \<longleftrightarrow> acte p \<and> acte q \<and> leve p < leve q \<and> \<not> ise q"
proof
  assume "LE.PGr p q"
  then obtain \<Gamma> where "p \<in> \<Gamma>" "GE \<Gamma> q" unfolding LE.PGr_def by blast
  thus "acte p \<and> acte q \<and> leve p < leve q \<and> \<not> ise q" unfolding GE_def by auto
next
  assume "acte p \<and> acte q \<and> leve p < leve q \<and> \<not> ise q"
  hence "GE {p} q" unfolding GE_def by simp
  thus "LE.PGr p q" unfolding LE.PGr_def by blast
qed

theorem LE_model:
  "LE.L_FACT \<and> LE.L_CONJ \<and> LE.L_ASYM \<and> LE.L_ANTI \<and> LE.L_TRANS \<and> LE.L_CL \<and> LE.CONTINGENT
   \<and> LE.L_E_UNGROUNDED \<and> \<not> LE.L_EX \<and> \<not> LE.L_EX_WEAK
   \<and> LE.PGr EE (cjE EE qE) \<and> \<not> LE.PGr (cjE EE qE) EE
   \<and> \<not> (\<exists>p r. LE.PGr p r \<and> LE.PGr r p)"
proof -
  have f: "LE.L_FACT" unfolding LE.L_FACT_def unfolding GE_def VE_def by auto
  have c: "LE.L_CONJ" unfolding LE.L_CONJ_def unfolding GE_def VE_def cjE_def by auto
  have as: "LE.L_ASYM" unfolding LE.L_ASYM_def LE_PG by auto
  have an: "LE.L_ANTI" unfolding LE.L_ANTI_def LE_PG by auto
  have t: "LE.L_TRANS" unfolding LE.L_TRANS_def LE_PG by auto
  have "\<exists>p. VE w p" for w by (rule exI[of _ EE]) (simp add: VE_def EE_def)
  hence cl: "LE.L_CL" unfolding LE.L_CL_def unfolding VE_def cjE_def ngE_def EE_def by auto
  have ct: "LE.CONTINGENT" unfolding LE.CONTINGENT_def
    by (rule exI[of _ qE], rule exI[of _ False]) (simp add: VE_def qE_def)
  have u: "LE.L_E_UNGROUNDED" unfolding LE.L_E_UNGROUNDED_def unfolding GE_def EE_def by simp
  have "VE True EE" "\<not> GE {EE} EE" unfolding VE_def GE_def EE_def by simp_all
  hence nex: "\<not> LE.L_EX" unfolding LE.L_EX_def by blast
  have nw: "\<not> LE.L_EX_WEAK" unfolding LE.L_EX_WEAK_def unfolding LE_PG by (simp add: VE_def EE_def)
  have up: "LE.PGr EE (cjE EE qE)" unfolding LE_PG by (simp add: EE_def qE_def cjE_def)
  have down: "\<not> LE.PGr (cjE EE qE) EE" unfolding LE_PG by (simp add: EE_def)
  have nm: "\<not> (\<exists>p r. LE.PGr p r \<and> LE.PGr r p)" unfolding LE_PG by auto
  show ?thesis using f c as an t cl ct u nex nw up down nm by blast
qed

end
