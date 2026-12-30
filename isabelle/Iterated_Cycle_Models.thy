theory Iterated_Cycle_Models
  imports Iterated_Cycle
begin

text \<open>
  One model for each premise of cycle_as_submitted, satisfying all the others. Each is an
  interpretation of the locale gsig_iter, whose definitions K_faithful and K_faithful_iter
  prove identical to the registry's (finding F29, registry 0.11.3-draft).
\<close>

context gsig_iter
begin
definition ITER_T_IN :: bool where
  "ITER_T_IN \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> T (grd f q)) \<and> (\<forall>f q. PPG (sat f) q \<longrightarrow> T (pgd f q))"
definition ITER_EXP :: bool where
  "ITER_EXP \<longleftrightarrow> (\<forall>k j b. adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b) \<longrightarrow> G {app j b} (exq j))"
definition ITER_EXP_ne :: bool where
  "ITER_EXP_ne \<longleftrightarrow> (\<forall>k j b. sat k \<noteq> {} \<and> adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b)
      \<longrightarrow> G {app j b} (exq j))"
definition ITER_EXP1 :: bool where
  "ITER_EXP1 \<longleftrightarrow> (\<forall>k j a b. T a \<and> sat k = {a} \<and> adm j \<and> app j = (\<lambda>p. pgd k p) \<and> T (app j b)
      \<longrightarrow> G {app j b} (exq j))"
lemma EXP_imp: "ITER_EXP \<Longrightarrow> ITER_EXP1" "ITER_EXP_ne \<Longrightarrow> ITER_EXP1"
  unfolding ITER_EXP_def ITER_EXP_ne_def ITER_EXP1_def by blast+
end

lemma K_faithful_exp:
  "KI.ITER_T_IN = ITER_T_IN" "KI.ITER_EXP = ITER_EXP" "KI.ITER_EXP_ne = ITER_EXP_ne"
  "KI.ITER_EXP1 = ITER_EXP1"
  by (simp_all add: K_aux KI_PPG KI.ITER_T_IN_def ITER_T_IN_def KI.ITER_EXP_def ITER_EXP_def
        KI.ITER_EXP_ne_def ITER_EXP_ne_def KI.ITER_EXP1_def ITER_EXP1_def)

section \<open>Without the existential premise: MLI\<close>

text \<open>MLI has ITER.EX, that is existential grounding for p \<mapsto> (a < p), and every other premise.
  The rank of a \<prec> p grows with p, so no proposition lies above all its true instances.\<close>
lemma MLI_not_EXP1: "\<not> MLI.ITER_EXP1 z"
proof
  assume e: "MLI.ITER_EXP1 z"
  let ?a = "(True, 0) :: pi" and ?k = "\<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
  have s: "satI ?k = {?a}" unfolding satI_def by auto
  let ?j = "pgI z ?k" let ?b = "(True, Suc (snd (exqI ?j))) :: pi"
  have "GI z (satI ?k) ?b" unfolding s GI_single by simp
  hence t: "fst (?j ?b)" using GI_PI[of z "satI ?k" ?b "satI ?k"] unfolding pgI_def by simp
  have "GI z {?j ?b} (exqI ?j)"
    using e s t unfolding MLI.ITER_EXP1_def MLI_sat by (metis fst_conv)
  thus False unfolding GI_single pgI_def by simp
qed

theorem drop_EXP:
  "MLI.C3s \<and> MLI.CL_PROP \<and> MLI.FACT z \<and> MLI.CONJ_BIN z \<and> MLI.ITER_SS z \<and> MLI.ITER_GG z
   \<and> MLI.TRANS_P z \<and> MLI.IRR_F z \<and> MLI.ITER_T z \<and> MLI.ITER_EX z \<and> MLI.AMALG_INF z
   \<and> MLI.N5_chain z \<and> \<not> MLI.ITER_EXP1 z"
  by (intro conjI MLI_structural MLI_core MLI_iter MLI_intro MLI_levels MLI_not_EXP1)

section \<open>Without GG, and without SS: other ranks\<close>

text \<open>The ground relation, connectives and quantifiers of MLI. MNG: grd f q has rank 0 and
  pgd f q rank 1. MNS: grd f q as in MLI and pgd f q of rank 0.\<close>
definition grG :: "(pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where "grG f q = (GI False (satI f) q, 0)"
definition pgG :: "(pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where "pgG f q = (PI False (satI f) q, 1)"
definition pgS :: "(pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where "pgS f q = (PI False (satI f) q, 0)"

interpretation MNG: gsig_iter "fst :: pi \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngI cjI2 djI2 trI
  "\<lambda>(f :: pi \<Rightarrow> pi) p. f p" exqI allqI bigI lamI "\<lambda>_. True" "GI False" "\<lambda>_. (True, 0)" "(True, 0)"
  grG pgG .
interpretation MNS: gsig_iter "fst :: pi \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngI cjI2 djI2 trI
  "\<lambda>(f :: pi \<Rightarrow> pi) p. f p" exqI allqI bigI lamI "\<lambda>_. True" "GI False" "\<lambda>_. (True, 0)" "(True, 0)"
  "grI False" pgS .

lemma MNG_PPG: "MNG.PPG = PI False" by (intro ext) (simp add: MNG.PPG_def PI_def)
lemma MNS_PPG: "MNS.PPG = PI False" by (intro ext) (simp add: MNS.PPG_def PI_def)

theorem drop_GG:
  "MLI.C3s \<and> MLI.CL_PROP \<and> MLI.FACT False \<and> MLI.CONJ_BIN False \<and> MNG.ITER_SS
   \<and> MLI.TRANS_P False \<and> MLI.IRR_F False \<and> MNG.ITER_T \<and> MNG.ITER_EXP \<and> MLI.AMALG_INF False
   \<and> MLI.N5_chain False \<and> \<not> MNG.ITER_GG"
proof (intro conjI MLI_structural MLI_core MLI_intro MLI_levels)
  show "MNG.ITER_T" unfolding MNG.ITER_T_def MLI_sat MNG_PPG by (simp add: grG_def pgG_def)
  show "MNG.ITER_SS" unfolding MNG.ITER_SS_def MLI_sat
  proof (intro allI impI, elim conjE)
    fix f g q assume a: "GI False (satI f) q" "satI g \<subseteq> satI f"
    show "GI False {grG f q} (pgG g q)"
      using a(1) GI_PI[OF a] unfolding GI_single by (simp add: grG_def pgG_def)
  qed
  show "MNG.ITER_EXP" unfolding MNG.ITER_EXP_def
  proof (intro allI impI, elim conjE)
    fix k h b assume h: "h = pgG k" and t: "fst (h b)"
    show "GI False {h b} (exqI h)"
      by (rule exqI_bounded[of _ 2]) (use h t in \<open>simp_all add: pgG_def\<close>)
  qed
  show "\<not> MNG.ITER_GG"
  proof
    assume g: "MNG.ITER_GG"
    let ?k = "\<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
    have s: "satI ?k = {(True, 0)}" unfolding satI_def by auto
    have "GI False (satI ?k) (True, 1)" unfolding s GI_single by simp
    hence "PI False (satI ?k) (grG ?k (True, 1))"
      using g unfolding MNG.ITER_GG_def MLI_sat MNG_PPG by blast
    then obtain \<Gamma> where "GI False (\<Gamma> \<union> satI ?k) (grG ?k (True, 1))" unfolding PI_def by blast
    hence "snd (True, 0 :: nat) < snd (grG ?k (True, 1))" using GI_mem s by blast
    thus False unfolding grG_def by simp
  qed
qed

theorem drop_SS:
  "MLI.C3s \<and> MLI.CL_PROP \<and> MLI.FACT False \<and> MLI.CONJ_BIN False \<and> MNS.ITER_GG
   \<and> MLI.TRANS_P False \<and> MLI.IRR_F False \<and> MNS.ITER_T \<and> MNS.ITER_EXP \<and> MLI.AMALG_INF False
   \<and> MLI.N5_chain False \<and> \<not> MNS.ITER_SS"
proof (intro conjI MLI_structural MLI_core MLI_intro MLI_levels)
  show "MNS.ITER_T" unfolding MNS.ITER_T_def MLI_sat MNS_PPG by (simp add: grI_def pgS_def)
  show "MNS.ITER_GG" unfolding MNS.ITER_GG_def MLI_sat MNS_PPG using grI_ground GI_PI by blast
  show "MNS.ITER_EXP" unfolding MNS.ITER_EXP_def
  proof (intro allI impI, elim conjE)
    fix k h b assume h: "h = pgS k" and t: "fst (h b)"
    show "GI False {h b} (exqI h)"
      by (rule exqI_bounded[of _ 1]) (use h t in \<open>simp_all add: pgS_def\<close>)
  qed
  show "\<not> MNS.ITER_SS"
  proof
    assume g: "MNS.ITER_SS"
    let ?k = "\<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
    have s: "satI ?k = {(True, 0)}" unfolding satI_def by auto
    have "GI False (satI ?k) (True, 1)" unfolding s GI_single by simp
    hence "GI False {grI False ?k (True, 1)} (pgS ?k (True, 1))"
      using g unfolding MNS.ITER_SS_def MLI_sat by blast
    thus False unfolding GI_single pgS_def by simp
  qed
qed

section \<open>Without CONJ.BIN: single grounds\<close>

text \<open>MSG. \<Gamma> grounds q iff \<Gamma> has exactly one member, it and q are true, and it ranks below q.
  Two truths never ground anything jointly. pgd f q ranks two above the single satisfier of f,
  whatever q is, so \<exists>p(a \<prec> p) can lie above all its instances. If sat f is empty, pgd f q must
  rise with q; so EXP fails for the empty plurality, as something_is_grounded_empty requires.
  DISJ.ONE holds, and Litland's case with partial ground inside the quantifier holds
  irreflexively: (a \<prec> SQ') \<prec> SQ' for SQ' = a \<or> \<exists>p(a \<prec> p).\<close>
definition GS :: "pi set \<Rightarrow> pi \<Rightarrow> bool" where
  "GS \<Gamma> q \<longleftrightarrow> (\<exists>p. \<Gamma> = {p} \<and> fst p \<and> fst q \<and> snd p < snd q)"
definition PS :: "pi set \<Rightarrow> pi \<Rightarrow> bool" where "PS \<Delta> q \<longleftrightarrow> (\<exists>\<Gamma>. GS (\<Gamma> \<union> \<Delta>) q)"
definition grS :: "(pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where "grS f q = (GS (satI f) q, above (satI f))"
definition pgO :: "(pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where
  "pgO f q = (PS (satI f) q, if satI f = {} then Suc (snd q) else Suc (above (satI f)))"

interpretation MSG: gsig_iter "fst :: pi \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngI cjI2 djI2 trI
  "\<lambda>(f :: pi \<Rightarrow> pi) p. f p" exqI allqI bigI lamI "\<lambda>_. True" GS "\<lambda>_. (True, 0)" "(True, 0)"
  grS pgO .

lemma MSG_PPG: "MSG.PPG = PS" by (intro ext) (simp add: MSG.PPG_def PS_def)
lemma GS_single: "GS {p} q \<longleftrightarrow> fst p \<and> fst q \<and> snd p < snd q" unfolding GS_def by auto
lemma MSG_PG: "MSG.PG p q \<longleftrightarrow> fst p \<and> fst q \<and> snd p < snd q"
proof
  assume "MSG.PG p q" thus "fst p \<and> fst q \<and> snd p < snd q" unfolding MSG.PG_def GS_def by auto
next
  assume "fst p \<and> fst q \<and> snd p < snd q"
  hence "p \<in> {p} \<and> GS {p} q" by (simp add: GS_single)
  thus "MSG.PG p q" unfolding MSG.PG_def by (rule exI)
qed
lemma above_one: "above {p} = Suc (snd p)"
proof (rule antisym)
  show "above {p} \<le> Suc (snd p)" by (rule above_le) simp
  have "snd p < above {p}" by (rule above_gt[of _ "Suc (snd p)"]) simp_all
  thus "Suc (snd p) \<le> above {p}" by simp
qed
lemma GS_PS: "GS \<Gamma> q \<Longrightarrow> \<Delta> \<subseteq> \<Gamma> \<Longrightarrow> PS \<Delta> q"
  unfolding PS_def by (rule exI[of _ \<Gamma>]) (simp add: Un_absorb2)

lemma MSG_structural:
  "MSG.FACT" "MSG.IRR_F" "MSG.ASYM_P" "MSG.TRANS_P" "MSG.TRANS_CUT" "MSG.EMPTY_NONE"
  "MSG.DISJ_ONE" "MSG.NEG_DN" "MSG.TR_FULL" "MSG.TR_NEG"
proof -
  show "MSG.FACT" unfolding MSG.FACT_def GS_def by auto
  show "MSG.IRR_F" unfolding MSG.IRR_F_def GS_def by auto
  show "MSG.ASYM_P" unfolding MSG.ASYM_P_def MSG_PG by auto
  show "MSG.TRANS_P" unfolding MSG.TRANS_P_def MSG_PG by auto
  show "MSG.EMPTY_NONE" unfolding MSG.EMPTY_NONE_def GS_def by auto
  show "MSG.DISJ_ONE" by (auto simp: MSG.DISJ_ONE_def GS_single djI2_def)
  show "MSG.NEG_DN" by (auto simp: MSG.NEG_DN_def GS_single ngI_def)
  show "MSG.TR_FULL" by (auto simp: MSG.TR_FULL_def GS_single trI_def)
  show "MSG.TR_NEG" by (auto simp: MSG.TR_NEG_def GS_single trI_def ngI_def)
  show "MSG.TRANS_CUT" unfolding MSG.TRANS_CUT_def
  proof (intro allI impI, elim conjE)
    fix \<Gamma> \<Delta> :: "pi set" and H q
    assume g: "GS \<Gamma> q" and s: "\<Delta> \<subseteq> \<Gamma>" and h: "\<forall>p\<in>\<Delta>. GS (H p) p"
    obtain p where p: "\<Gamma> = {p}" "fst p" "fst q" "snd p < snd q" using g unfolding GS_def by blast
    show "GS ((\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p)) q"
    proof (cases "\<Delta> = {}")
      case True thus ?thesis using g by simp
    next
      case False
      hence d: "\<Delta> = {p}" using s p(1) by blast
      then obtain r where r: "H p = {r}" "fst r" "snd r < snd p" using h unfolding GS_def by blast
      have "(\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p) = {r}" using d p(1) r(1) by simp
      thus ?thesis using r p unfolding GS_def by auto
    qed
  qed
qed

lemma MSG_iter: "MSG.ITER_T" "MSG.ITER_SS" "MSG.ITER_GG" "MSG.ITER_EXP_ne" "MSG.ITER_EX"
proof -
  show "MSG.ITER_T" unfolding MSG.ITER_T_def MLI_sat MSG_PPG by (simp add: grS_def pgO_def)
  show "MSG.ITER_SS" unfolding MSG.ITER_SS_def MLI_sat
  proof (intro allI impI, elim conjE)
    fix f g q assume a: "GS (satI f) q" "satI g \<subseteq> satI f"
    obtain p where p: "satI f = {p}" "snd p < snd q" using a(1) unfolding GS_def by blast
    have r: "above (satI f) < snd (pgO g q)"
    proof (cases "satI g = {}")
      case True thus ?thesis using p by (simp add: pgO_def above_one)
    next
      case False
      hence "satI g = {p}" using a(2) unfolding p(1) by (simp add: subset_singleton_iff)
      thus ?thesis using p by (simp add: pgO_def)
    qed
    show "GS {grS f q} (pgO g q)"
      using a(1) GS_PS[OF a] r unfolding GS_single by (simp add: grS_def pgO_def)
  qed
  show "MSG.ITER_GG" unfolding MSG.ITER_GG_def MLI_sat MSG_PPG
  proof (intro allI impI)
    fix f q assume a: "GS (satI f) q"
    then obtain p where p: "satI f = {p}" "fst p" unfolding GS_def by blast
    have "GS (satI f) (grS f q)" using a unfolding p(1) GS_single grS_def by (simp add: p above_one GS_single)
    thus "PS (satI f) (grS f q)" by (rule GS_PS) simp
  qed
  have ub: "GS {h b} (exqI h)" if "\<And>p. fst (h p) \<Longrightarrow> snd (h p) < n" "fst (h b)" for h b n
    using exqI_bounded[of h n b False] that unfolding GS_single GI_single by blast
  show "MSG.ITER_EXP_ne" unfolding MSG.ITER_EXP_ne_def MLI_sat
  proof (intro allI impI, elim conjE)
    fix k h b assume k: "satI k \<noteq> {}" and h: "h = pgO k" and t: "fst (h b)"
    show "GS {h b} (exqI h)"
      by (rule ub[of _ "Suc (Suc (above (satI k)))"]) (use h t k in \<open>simp_all add: pgO_def\<close>)
  qed
  show "MSG.ITER_EX" unfolding MSG.ITER_EX_def
  proof (intro allI impI, elim conjE)
    fix k h b assume h: "h = grS k" and t: "fst (h b)"
    show "GS {h b} (exqI h)"
      by (rule ub[of _ "Suc (above (satI k))"]) (use h t in \<open>simp_all add: grS_def\<close>)
  qed
qed

lemma MSG_not_CONJ: "\<not> MSG.CONJ_BIN" "\<not> MSG.AMALG_FIN" "\<not> MSG.DISJ_BOTH"
proof -
  have n: "\<not> GS {(True, 0), (True, 1)} q" for q unfolding GS_def by (auto simp: doubleton_eq_iff)
  have t: "fst (True, 0 :: nat)" "fst (True, 1 :: nat)" by simp_all
  show "\<not> MSG.CONJ_BIN" unfolding MSG.CONJ_BIN_def using n t by metis
  show "\<not> MSG.DISJ_BOTH" unfolding MSG.DISJ_BOTH_def using n t by metis
  have "GS {(True, 0)} (True, 2)" "GS {(True, 1)} (True, 2)" by (simp_all add: GS_single)
  moreover have "{(True, 0)} \<union> {(True, 1)} = {(True, 0), (True, 1 :: nat)}" by blast
  ultimately show "\<not> MSG.AMALG_FIN" unfolding MSG.AMALG_FIN_def using n by metis
qed

lemma MSG_levels: "MSG.N1" "MSG.N2" "MSG.N5_chain"
proof -
  have g: "GS {(True, 0)} (True, 1)" by (simp add: GS_single)
  show n1: "MSG.N1" unfolding MSG.N1_def using g by blast
  show "MSG.N2" unfolding MSG.N2_def
    by (intro conjI n1 exI[of _ "(True, 0)"] exI[of _ "(True, 1)"] exI[of _ "(True, 2)"]) simp_all
  show "MSG.N5_chain" unfolding MSG.N5_chain_def
    by (intro exI[of _ "(True, 0)"] exI[of _ "(True, 1)"] exI[of _ "(True, 2)"]
          exI[of _ "(True, 3)"]) (simp add: MSG_PG)
qed

theorem drop_CONJ:
  "MLI.C3s \<and> MLI.CL_PROP \<and> MLI.CL_QUANT \<and> MSG.FACT \<and> MSG.ITER_SS \<and> MSG.ITER_GG \<and> MSG.TRANS_P
   \<and> MSG.TRANS_CUT \<and> MSG.IRR_F \<and> MSG.ITER_T \<and> MSG.ITER_EXP_ne \<and> MSG.ITER_EXP1 \<and> MSG.ITER_EX
   \<and> MSG.DISJ_ONE \<and> MSG.NEG_DN \<and> MSG.TR_FULL \<and> MSG.TR_NEG \<and> MSG.N1 \<and> MSG.N2 \<and> MSG.N5_chain
   \<and> \<not> MSG.CONJ_BIN \<and> \<not> MSG.AMALG_FIN \<and> \<not> MSG.DISJ_BOTH"
  by (intro conjI MLI_core MSG_structural MSG_iter MSG.EXP_imp(2)[OF MSG_iter(4)] MSG_levels
        MSG_not_CONJ)

text \<open>Litland's positive answer in MSG, with \<prec> inside the quantifier.\<close>
theorem MSG_litland:
  defines "k \<equiv> \<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
  defines "SQ' \<equiv> djI2 (True, 0) (exqI (pgO k))"
  shows "satI k = {(True, 0)} \<and> fst (pgO k SQ') \<and> GS {pgO k SQ'} (exqI (pgO k))
    \<and> MSG.PG (pgO k SQ') SQ' \<and> \<not> MSG.PG SQ' SQ'"
proof -
  have s: "satI k = {(True, 0)}" unfolding satI_def k_def by auto
  have g: "GS {(True, 0)} SQ'" unfolding SQ'_def GS_single djI2_def by simp
  have t: "fst (pgO k SQ')" using GS_PS[OF g] s unfolding pgO_def by simp
  have e: "GS {pgO k SQ'} (exqI (pgO k))"
    using MSG_iter(4) t s unfolding MSG.ITER_EXP_ne_def MLI_sat by (metis insert_not_empty)
  have "MSG.PG (pgO k SQ') SQ'" using e unfolding GS_single MSG_PG SQ'_def djI2_def by auto
  thus ?thesis using s t e unfolding MSG_PG by simp
qed

section \<open>Without IRR.F: two truth values\<close>

text \<open>MB. Propositions are truth values and everything true grounds everything true.\<close>
definition GB :: "bool set \<Rightarrow> bool \<Rightarrow> bool" where "GB \<Gamma> q \<longleftrightarrow> q \<and> (\<forall>p\<in>\<Gamma>. p)"
interpretation MB: gsig_iter "\<lambda>p :: bool. p" "\<lambda>_. True" Not "(\<and>)" "(\<or>)" "\<lambda>p. p"
  "\<lambda>(f :: bool \<Rightarrow> bool) p. f p" "\<lambda>f. \<exists>p. f p" "\<lambda>f. \<forall>p. f p" "\<lambda>f. \<forall>p. f p \<longrightarrow> p"
  "\<lambda>x a v p. True" "\<lambda>_. True" GB "\<lambda>_. True" True
  "\<lambda>f q. GB {p. f p} q" "\<lambda>f q. \<exists>\<Gamma>. GB (\<Gamma> \<union> {p. f p}) q" .

theorem drop_IRR:
  "MB.C3s \<and> MB.CL_PROP \<and> MB.CL_QUANT \<and> MB.FACT \<and> MB.CONJ_BIN \<and> MB.ITER_SS \<and> MB.ITER_GG
   \<and> MB.TRANS_P \<and> MB.ITER_T \<and> MB.ITER_EXP \<and> MB.N1 \<and> \<not> MB.IRR_F"
proof (intro conjI)
  have sat: "MB.sat f = {p. f p}" for f by (simp add: MB.sat_def)
  have w: "GB \<Gamma> q \<Longrightarrow> \<exists>\<Delta>. GB (\<Delta> \<union> \<Gamma>) q" for \<Gamma> q by (rule exI[of _ "{}"]) simp
  have mono: "GB \<Gamma> q \<Longrightarrow> \<Delta> \<subseteq> \<Gamma> \<Longrightarrow> \<exists>\<Theta>. GB (\<Theta> \<union> \<Delta>) q" for \<Gamma> \<Delta> q
    by (rule exI[of _ "{}"]) (auto simp: GB_def)
  show "MB.C3s" unfolding MB.C3s_def by auto
  show "MB.CL_PROP" unfolding MB.CL_PROP_def by simp
  show "MB.CL_QUANT" unfolding MB.CL_QUANT_def sat by simp
  show "MB.FACT" unfolding MB.FACT_def GB_def by blast
  show "MB.CONJ_BIN" unfolding MB.CONJ_BIN_def GB_def by simp
  show "MB.ITER_T" unfolding MB.ITER_T_def sat MB.PPG_def by simp
  show "MB.ITER_SS" unfolding MB.ITER_SS_def sat
  proof (intro allI impI, elim conjE)
    fix f g q assume a: "GB {p. f p} q" "{p. g p} \<subseteq> {p. f p}"
    show "GB {GB {p. f p} q} (\<exists>\<Gamma>. GB (\<Gamma> \<union> {p. g p}) q)"
      unfolding GB_def[of "{_}"] using a(1) mono[OF a] by blast
  qed
  show "MB.ITER_GG" unfolding MB.ITER_GG_def sat MB.PPG_def
  proof (intro allI impI)
    fix f q assume a: "GB {p. f p} q"
    hence "GB {p. f p} (GB {p. f p} q)" unfolding GB_def by blast
    thus "\<exists>\<Gamma>. GB (\<Gamma> \<union> {p. f p}) (GB {p. f p} q)" by (rule w)
  qed
  show "MB.TRANS_P" unfolding MB.TRANS_P_def MB.PG_def GB_def by blast
  show "MB.ITER_EXP" unfolding MB.ITER_EXP_def by (auto simp: GB_def)
  have t: "GB {True} True" unfolding GB_def by simp
  show "MB.N1" unfolding MB.N1_def using t by blast
  show "\<not> MB.IRR_F" unfolding MB.IRR_F_def using t by blast
qed

section \<open>Without TRANS.P: three truths\<close>

text \<open>MT3. Three truths A, B, C and an untruth U. A non-empty set of truths grounds every truth
  outside it. A conjunction is a truth other than its conjuncts; a < q is q itself; a \<prec> q is
  A or B, whichever is not q; and \<exists> is a truth that no true instance is, if there is one.
  Amalgamation holds. Ground is irreflexive and runs in circles.\<close>
datatype tv = U | A | B | C
lemma tv_ex: "(\<exists>p. P p) \<longleftrightarrow> P U \<or> P A \<or> P B \<or> P C" by (metis tv.exhaust)
lemma tv_all: "(\<forall>p. P p) \<longleftrightarrow> P U \<and> P A \<and> P B \<and> P C" by (metis tv.exhaust)

definition G3 :: "tv set \<Rightarrow> tv \<Rightarrow> bool" where
  "G3 \<Gamma> q \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> q \<noteq> U \<and> U \<notin> \<Gamma> \<and> q \<notin> \<Gamma>"
definition other :: "tv \<Rightarrow> tv \<Rightarrow> tv" where
  "other p q = (if A \<notin> {p, q} then A else if B \<notin> {p, q} then B else C)"
definition cj3 :: "tv \<Rightarrow> tv \<Rightarrow> tv" where "cj3 p q = (if p = U \<or> q = U then U else other p q)"
definition dj3 :: "tv \<Rightarrow> tv \<Rightarrow> tv" where "dj3 p q = (if p = U \<and> q = U then U else other p q)"
definition ng3 :: "tv \<Rightarrow> tv" where "ng3 p = (if p = U then A else U)"
definition S3 :: "(tv \<Rightarrow> tv) \<Rightarrow> tv set" where "S3 f = {p. f p \<noteq> U}"
definition ex3 :: "(tv \<Rightarrow> tv) \<Rightarrow> tv" where
  "ex3 f = (if S3 f = {} then U else if C \<notin> range f then C else if B \<notin> range f then B else A)"
definition gr3 :: "(tv \<Rightarrow> tv) \<Rightarrow> tv \<Rightarrow> tv" where "gr3 f q = (if G3 (S3 f) q then q else U)"
definition pg3 :: "(tv \<Rightarrow> tv) \<Rightarrow> tv \<Rightarrow> tv" where
  "pg3 f q = (if \<exists>\<Gamma>. G3 (\<Gamma> \<union> S3 f) q then (if q = A then B else A) else U)"

interpretation MT3: gsig_iter "\<lambda>p. p \<noteq> U" "\<lambda>_. A" ng3 cj3 dj3 "\<lambda>p. p"
  "\<lambda>(f :: tv \<Rightarrow> tv) p. f p" ex3 "\<lambda>f. if \<forall>p. f p \<noteq> U then A else U"
  "\<lambda>f. if \<forall>p\<in>S3 f. p \<noteq> U then A else U" "\<lambda>x a v p. A" "\<lambda>_. True" G3 "\<lambda>_. A" A gr3 pg3 .

lemma other_new: "other p q \<noteq> p" "other p q \<noteq> q" "other p q \<noteq> U"
  by (cases p; cases q; simp add: other_def)+

theorem drop_TRANS:
  "MT3.C3s \<and> MT3.CL_PROP \<and> MT3.CL_QUANT \<and> MT3.FACT \<and> MT3.CONJ_BIN \<and> MT3.DISJ_ONE
   \<and> MT3.ITER_SS \<and> MT3.ITER_GG \<and> MT3.IRR_F \<and> MT3.ITER_T \<and> MT3.ITER_EXP \<and> MT3.AMALG_FIN
   \<and> MT3.N1 \<and> MT3.N2 \<and> \<not> MT3.TRANS_P"
proof (intro conjI)
  have sat: "MT3.sat = S3" by (intro ext) (simp add: MT3.sat_def S3_def)
  have sub: "G3 \<Gamma> q \<Longrightarrow> \<Delta> \<subseteq> \<Gamma> \<Longrightarrow> \<exists>\<Theta>. G3 (\<Theta> \<union> \<Delta>) q" for \<Gamma> \<Delta> q
    by (rule exI[of _ \<Gamma>]) (simp add: Un_absorb2)
  have ex_T: "ex3 f \<noteq> U \<longleftrightarrow> (\<exists>p. f p \<noteq> U)" for f unfolding ex3_def S3_def by simp
  show "MT3.C3s" unfolding MT3.C3s_def by auto
  show "MT3.CL_PROP" unfolding MT3.CL_PROP_def by (simp add: ng3_def cj3_def dj3_def other_new)
  show "MT3.CL_QUANT" unfolding MT3.CL_QUANT_def sat ex_T by simp
  show "MT3.FACT" unfolding MT3.FACT_def G3_def by blast
  show "MT3.IRR_F" unfolding MT3.IRR_F_def G3_def by blast
  show "MT3.AMALG_FIN" unfolding MT3.AMALG_FIN_def G3_def by blast
  show "MT3.CONJ_BIN" unfolding MT3.CONJ_BIN_def G3_def cj3_def
    using other_new by (auto dest: sym)
  show "MT3.DISJ_ONE" unfolding MT3.DISJ_ONE_def G3_def dj3_def
    using other_new by (auto dest: sym)
  show "MT3.ITER_T" unfolding MT3.ITER_T_def sat MT3.PPG_def gr3_def pg3_def
    by (auto simp: G3_def)
  show "MT3.ITER_SS" unfolding MT3.ITER_SS_def sat
  proof (intro allI impI, elim conjE)
    fix f g q assume a: "G3 (S3 f) q" "S3 g \<subseteq> S3 f"
    have q: "q \<noteq> U" using a(1) unfolding G3_def by blast
    have "gr3 f q = q" using a(1) unfolding gr3_def by simp
    moreover have "pg3 g q = (if q = A then B else A)" using sub[OF a] unfolding pg3_def by simp
    ultimately show "G3 {gr3 f q} (pg3 g q)" using q unfolding G3_def by auto
  qed
  show "MT3.ITER_GG" unfolding MT3.ITER_GG_def sat MT3.PPG_def
  proof (intro allI impI)
    fix f q assume a: "G3 (S3 f) q"
    hence "G3 (S3 f) (gr3 f q)" unfolding gr3_def by simp
    thus "\<exists>\<Gamma>. G3 (\<Gamma> \<union> S3 f) (gr3 f q)" by (rule sub) simp
  qed
  show "MT3.ITER_EXP" unfolding MT3.ITER_EXP_def
  proof (intro allI impI, elim conjE)
    fix k h b assume h: "h = pg3 k" and t: "h b \<noteq> U"
    have "C \<notin> range h" unfolding h pg3_def by auto
    moreover have "S3 h \<noteq> {}" using t unfolding S3_def by blast
    ultimately have "ex3 h = C" unfolding ex3_def by simp
    moreover have "h b \<noteq> C" using \<open>C \<notin> range h\<close> by (metis rangeI)
    ultimately show "G3 {h b} (ex3 h)" using t unfolding G3_def by auto
  qed
  have g: "G3 {A} B" "G3 {B} A" unfolding G3_def by simp_all
  show n1: "MT3.N1" unfolding MT3.N1_def using g by blast
  show "MT3.N2" unfolding MT3.N2_def by (intro conjI n1 exI[of _ A] exI[of _ B] exI[of _ C]) simp_all
  show "\<not> MT3.TRANS_P"
  proof
    assume t: "MT3.TRANS_P"
    have "MT3.PG A B" "MT3.PG B A" unfolding MT3.PG_def using g by blast+
    hence "MT3.PG A A" using t unfolding MT3.TRANS_P_def by blast
    thus False unfolding MT3.PG_def G3_def by blast
  qed
qed

section \<open>Without FACT: ground without truth\<close>

text \<open>MNF. \<Gamma> grounds q iff \<Gamma> is non-empty and ranks below q, whatever is true. Every ground
  proposition is untrue, so the existential premise has no application.\<close>
definition GN :: "pi set \<Rightarrow> pi \<Rightarrow> bool" where
  "GN \<Gamma> q \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> (\<forall>p\<in>\<Gamma>. snd p < snd q)"
interpretation MNF: gsig_iter "fst :: pi \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngI cjI2 djI2 trI
  "\<lambda>(f :: pi \<Rightarrow> pi) p. f p" exqI allqI bigI lamI "\<lambda>_. True" GN "\<lambda>_. (True, 0)" "(True, 0)"
  "\<lambda>f q. (False, Suc (snd q))" "\<lambda>f q. (False, Suc (Suc (snd q)))" .

theorem drop_FACT:
  "MLI.C3s \<and> MLI.CL_PROP \<and> MLI.CL_QUANT \<and> MNF.CONJ_BIN \<and> MNF.ITER_SS \<and> MNF.ITER_GG
   \<and> MNF.TRANS_P \<and> MNF.IRR_F \<and> MNF.ITER_EXP \<and> MNF.N1 \<and> \<not> MNF.FACT \<and> \<not> MNF.ITER_T_IN"
proof (intro conjI MLI_core)
  have PG: "MNF.PG p q \<longleftrightarrow> snd p < snd q" for p q
  proof
    assume "MNF.PG p q" thus "snd p < snd q" unfolding MNF.PG_def GN_def by blast
  next
    assume "snd p < snd q"
    hence "p \<in> {p} \<and> GN {p} q" unfolding GN_def by simp
    thus "MNF.PG p q" unfolding MNF.PG_def by (rule exI)
  qed
  show "MNF.CONJ_BIN" by (auto simp: MNF.CONJ_BIN_def GN_def cjI2_def)
  show "MNF.ITER_SS" by (simp add: MNF.ITER_SS_def GN_def)
  show "MNF.ITER_GG" unfolding MNF.ITER_GG_def MNF.PPG_def
  proof (intro allI impI)
    fix f q assume "GN (MNF.sat f) q"
    hence "GN ({} \<union> MNF.sat f) (False, Suc (snd q))" unfolding GN_def by (auto intro: less_SucI)
    thus "\<exists>\<Gamma>. GN (\<Gamma> \<union> MNF.sat f) (False, Suc (snd q))" by (rule exI)
  qed
  show "MNF.TRANS_P" unfolding MNF.TRANS_P_def PG by auto
  show "MNF.IRR_F" unfolding MNF.IRR_F_def GN_def by blast
  show "MNF.ITER_EXP" unfolding MNF.ITER_EXP_def by simp
  have g: "GN {(False, 0)} (False, 1)" unfolding GN_def by simp
  show "MNF.N1" unfolding MNF.N1_def using g by blast
  show "\<not> MNF.FACT" unfolding MNF.FACT_def using g by (metis fst_conv)
  let ?f = "\<lambda>p :: pi. (p = (False, 0), 0 :: nat)"
  have s: "MNF.sat ?f = {(False, 0)}" unfolding MNF.sat_def by auto
  show "\<not> MNF.ITER_T_IN"
  proof
    assume "MNF.ITER_T_IN"
    hence "\<not> GN (MNF.sat ?f) (False, 1)" unfolding MNF.ITER_T_IN_def by simp
    thus False using g unfolding s by simp
  qed
qed

section \<open>Without C3s: pluralities only\<close>

text \<open>MPL. Propositional functions are conditions: app f p is (f p, 0). Every plurality is
  presented, but p \<mapsto> (a \<prec> p) is not, because a \<prec> p never has rank 0. So comprehension is used
  for that function and not only for presenting {a} and {a, E}.\<close>
definition ap0 :: "(pi \<Rightarrow> bool) \<Rightarrow> pi \<Rightarrow> pi" where "ap0 f p = (f p, 0)"
interpretation MPL: gsig_iter "fst :: pi \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngI cjI2 djI2 trI
  ap0 "\<lambda>f. exqI (ap0 f)" "\<lambda>f. allqI (ap0 f)" "\<lambda>f. bigI (ap0 f)"
  "\<lambda>x a v p. True" "\<lambda>_. True" "GI False" "\<lambda>_. (True, 0)" "(True, 0)"
  "\<lambda>f. grI False (ap0 f)" "\<lambda>f. pgI False (ap0 f)" .

theorem drop_C3s:
  "MLI.CL_PROP \<and> MPL.CL_QUANT \<and> MLI.FACT False \<and> MLI.CONJ_BIN False \<and> MPL.ITER_SS \<and> MPL.ITER_GG
   \<and> MLI.TRANS_P False \<and> MLI.IRR_F False \<and> MPL.ITER_T \<and> MPL.ITER_EXP \<and> MLI.N5_chain False
   \<and> (\<forall>X. \<exists>f. MPL.sat f = X) \<and> \<not> MPL.C3s"
proof (intro conjI MLI_core MLI_structural MLI_intro MLI_levels)
  have sat: "MPL.sat f = satI (ap0 f)" for f by (simp add: MPL.sat_def satI_def)
  have P: "MPL.PPG = PI False" by (intro ext) (simp add: MPL.PPG_def PI_def)
  have M: "MLI.ITER_SS False" "MLI.ITER_GG False" "MLI.ITER_T False" by (rule MLI_iter)+
  show "MPL.CL_QUANT" unfolding MPL.CL_QUANT_def sat by (simp add: exqI_def allqI_def bigI_def)
  show "MPL.ITER_SS" using M(1) unfolding MLI.ITER_SS_def MPL.ITER_SS_def sat MLI_sat by blast
  show "MPL.ITER_GG" using M(2) unfolding MLI.ITER_GG_def MPL.ITER_GG_def sat P MLI_sat MLI_PPG
    by blast
  show "MPL.ITER_T" using M(3) unfolding MLI.ITER_T_def MPL.ITER_T_def sat P MLI_sat MLI_PPG
    by blast
  have no: "ap0 j \<noteq> pgI False g" for j g
  proof
    assume "ap0 j = pgI False g"
    hence "snd (ap0 j (True, 0)) = snd (pgI False g (True, 0))" by simp
    thus False unfolding ap0_def pgI_def by simp
  qed
  show "MPL.ITER_EXP" unfolding MPL.ITER_EXP_def using no by (metis (no_types))
  show "\<forall>X. \<exists>f. MPL.sat f = X"
  proof
    fix X :: "pi set"
    show "\<exists>f. MPL.sat f = X"
      by (rule exI[of _ "\<lambda>p. p \<in> X"]) (simp add: MPL.sat_def ap0_def)
  qed
  show "\<not> MPL.C3s" unfolding MPL.C3s_def using no by metis
qed

section \<open>Without CL.PROP: nothing untrue\<close>

text \<open>MAT. Propositions are numbers and all are true, so the only plurality any function
  presents is the plurality of everything, which grounds nothing.\<close>
definition GM :: "nat set \<Rightarrow> nat \<Rightarrow> bool" where "GM \<Gamma> q \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> (\<forall>p\<in>\<Gamma>. p < q)"
interpretation MAT: gsig_iter "\<lambda>_ :: nat. True" "\<lambda>n. n" Suc "\<lambda>p q. Suc (max p q)"
  "\<lambda>p q. Suc (max p q)" Suc "\<lambda>(f :: nat \<Rightarrow> nat) p. f p" "\<lambda>_. 1" "\<lambda>_. 0" "\<lambda>_. 0"
  "\<lambda>x a v p. 0" "\<lambda>_. True" GM "\<lambda>_. 0" 0 "\<lambda>_ _. 0" "\<lambda>_ _. 0" .

theorem drop_CL:
  "MAT.C3s \<and> MAT.FACT \<and> MAT.CONJ_BIN \<and> MAT.ITER_SS \<and> MAT.ITER_GG \<and> MAT.TRANS_P \<and> MAT.IRR_F
   \<and> MAT.ITER_EXP \<and> MAT.N1 \<and> MAT.N2 \<and> \<not> MAT.CL_PROP"
proof (intro conjI)
  have sat: "MAT.sat f = UNIV" for f by (simp add: MAT.sat_def)
  have no: "\<not> GM UNIV q" for q unfolding GM_def by blast
  have PG: "MAT.PG p q \<longleftrightarrow> p < q" for p q
  proof
    assume "MAT.PG p q" thus "p < q" unfolding MAT.PG_def GM_def by blast
  next
    assume "p < q"
    hence "p \<in> {p} \<and> GM {p} q" unfolding GM_def by simp
    thus "MAT.PG p q" unfolding MAT.PG_def by (rule exI)
  qed
  show "MAT.C3s" unfolding MAT.C3s_def by auto
  show "MAT.FACT" unfolding MAT.FACT_def by simp
  show "MAT.CONJ_BIN" by (auto simp: MAT.CONJ_BIN_def GM_def)
  show "MAT.ITER_SS" unfolding MAT.ITER_SS_def sat using no by blast
  show "MAT.ITER_GG" unfolding MAT.ITER_GG_def sat using no by blast
  show "MAT.TRANS_P" unfolding MAT.TRANS_P_def PG by auto
  show "MAT.IRR_F" unfolding MAT.IRR_F_def GM_def by blast
  show "MAT.ITER_EXP" unfolding MAT.ITER_EXP_def GM_def by simp
  have g: "GM {0} 1" unfolding GM_def by simp
  show n1: "MAT.N1" unfolding MAT.N1_def using g by blast
  show "MAT.N2" unfolding MAT.N2_def
    by (intro conjI n1 exI[of _ 0] exI[of _ 1] exI[of _ 2]) simp_all
  show "\<not> MAT.CL_PROP" unfolding MAT.CL_PROP_def by simp
qed

end
