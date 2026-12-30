theory Iterated_Ground_Model
  imports Iterated_Ground Woods_Models
begin

text \<open>
  Model certificates for the family ITER (registry 0.11.1-draft; family adopted 0.12.0-draft).

  MLI  Litland's SQ case with irreflexive ground: C3s, classical truth, ITER.T, ITER.SS,
       ITER.GG, ITER.EXT, ITER.EX, TRANS.CUT, AMALG.INF, IRR.F and the full-strength
       introduction rules for the connectives and truth. GG+ fails, as it must
       (SQ_GGP_refuted).
  MLP  The same model with another rank for grd f q: GG+ holds and ITER.EX fails. It shows
       that the hypotheses of litland_prop23 are consistent.

  Construction. A proposition is a truth value with a natural number, its rank.
  Propositional functions are all functions on propositions. \<Gamma> grounds q iff q and all of \<Gamma>
  are true and every member of \<Gamma> has a rank below that of q. A compound has a rank above its
  arguments. grd f q is true iff the satisfiers of f ground q; its rank is the least number
  above the ranks of those satisfiers in MLI, and rank q + 1 in MLP. pgd f q has rank
  (rank q) + 2 in both.

  The point of MLI is that the rank of grd k p does not depend on p. So the true instances of
  \<exists>p(a < p) have bounded rank, and the quantified proposition can lie above all of them, SQ
  included. In MLP the ranks of the instances are unbounded.

  The parameter z says whether the empty plurality may ground: with z = True the relation is
  the one just described, and then every truth is zero-grounded; with z = False grounds are
  non-empty and EMPTY.NONE holds. Every other result below holds for both.

  Method as in Model_Certificates.thy. The locale gsig_iter adds grd and pgd to gsig, and
  K_faithful_iter proves its definitions identical to the registry's.
\<close>

section \<open>The family ITER restated in the locale\<close>

locale gsig_iter = gsig T atom neg conj disj tr app exq allq bigconj lam adm G e0 tt
  for T :: "'p \<Rightarrow> bool" and atom :: "nat \<Rightarrow> 'p" and neg :: "'p \<Rightarrow> 'p"
    and conj :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" and disj :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" and tr :: "'p \<Rightarrow> 'p"
    and app :: "'f \<Rightarrow> 'p \<Rightarrow> 'p" and exq :: "'f \<Rightarrow> 'p" and allq :: "'f \<Rightarrow> 'p"
    and bigconj :: "'f \<Rightarrow> 'p" and lam :: "nat \<Rightarrow> fm \<Rightarrow> (nat \<Rightarrow> 'p) \<Rightarrow> 'f"
    and adm :: "'f \<Rightarrow> bool" and G :: "'p set \<Rightarrow> 'p \<Rightarrow> bool" and e0 :: "nat \<Rightarrow> 'p" and tt :: "'p" +
  fixes grd :: "'f \<Rightarrow> 'p \<Rightarrow> 'p" and pgd :: "'f \<Rightarrow> 'p \<Rightarrow> 'p"
begin
definition PPG :: "'p set \<Rightarrow> 'p \<Rightarrow> bool" where
  "PPG \<Delta> q \<longleftrightarrow> (\<exists>\<Gamma>. G (\<Gamma> \<union> \<Delta>) q)"
definition ITER_T :: bool where
  "ITER_T \<longleftrightarrow> (\<forall>f q. T (grd f q) \<longleftrightarrow> G (sat f) q) \<and> (\<forall>f q. T (pgd f q) \<longleftrightarrow> PPG (sat f) q)"
definition ITER_SS :: bool where
  "ITER_SS \<longleftrightarrow> (\<forall>f g q. G (sat f) q \<and> sat g \<subseteq> sat f \<longrightarrow> G {grd f q} (pgd g q))"
definition ITER_GG :: bool where
  "ITER_GG \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> PPG (sat f) (grd f q))"
definition ITER_GGP :: bool where
  "ITER_GGP \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> PPG (insert q (sat f)) (grd f q))"
definition ITER_EXT :: bool where
  "ITER_EXT \<longleftrightarrow> (\<forall>f g q. sat f = sat g \<longrightarrow> grd f q = grd g q \<and> pgd f q = pgd g q)"
definition ITER_EX :: bool where
  "ITER_EX \<longleftrightarrow> (\<forall>k h a. adm h \<and> app h = (\<lambda>p. grd k p) \<and> T (app h a) \<longrightarrow> G {app h a} (exq h))"
definition N_ITER :: bool where
  "N_ITER \<longleftrightarrow> (\<exists>f q. G (sat f) q \<and> T (grd f q))"
definition N_ITER_EX :: bool where
  "N_ITER_EX \<longleftrightarrow> (\<exists>k h a. adm h \<and> app h = (\<lambda>p. grd k p) \<and> T (app h a))"
definition AMALG_FIN :: bool where
  "AMALG_FIN \<longleftrightarrow> (\<forall>\<Gamma> \<Delta> p. G \<Gamma> p \<and> G \<Delta> p \<longrightarrow> G (\<Gamma> \<union> \<Delta>) p)"
text \<open>Not a registry entry: the view fn. 6 of Litland 2018 ascribes to Bennett, deRosset and
  Litland, that the grounds are a full ground of the ground proposition.\<close>
definition GG_full :: bool where
  "GG_full \<longleftrightarrow> (\<forall>f q. G (sat f) q \<longrightarrow> G (sat f) (grd f q))"
end

interpretation KI: gsig_iter T atom neg conj disj tr app exq allq bigconj lam adm G e0 tt grd pgd .

lemma KI_PPG: "KI.PPG = PPG" by (intro ext) (simp add: KI.PPG_def PPG_def)

lemma K_faithful_iter:
  "KI.ITER_T = ITER_T" "KI.ITER_SS = ITER_SS" "KI.ITER_GG = ITER_GG" "KI.ITER_GGP = ITER_GGP"
  "KI.ITER_EXT = ITER_EXT" "KI.ITER_EX = ITER_EX" "KI.AMALG_FIN = AMALG_FIN"
  "KI.N_ITER = N_ITER" "KI.N_ITER_EX = N_ITER_EX"
  by (simp_all add: K_aux KI_PPG KI.ITER_T_def ITER_T_def KI.ITER_SS_def ITER_SS_def
        KI.ITER_GG_def ITER_GG_def KI.ITER_GGP_def ITER_GGP_def KI.ITER_EXT_def ITER_EXT_def
        KI.ITER_EX_def ITER_EX_def KI.AMALG_FIN_def AMALG_FIN_def
        KI.N_ITER_def N_ITER_def KI.N_ITER_EX_def N_ITER_EX_def)

section \<open>Truth values with a rank\<close>

type_synonym pi = "bool \<times> nat"

text \<open>The least number above the ranks of the members of S, if there is one.\<close>
definition above :: "pi set \<Rightarrow> nat" where "above S = (LEAST n. \<forall>p\<in>S. snd p < n)"

lemma above_gt: "\<forall>p\<in>S. snd p < b \<Longrightarrow> p \<in> S \<Longrightarrow> snd p < above S"
  unfolding above_def by (rule LeastI2[of _ b]) blast+
lemma above_le: "\<forall>p\<in>S. snd p < b \<Longrightarrow> above S \<le> b"
  unfolding above_def by (rule Least_le)

definition GI :: "bool \<Rightarrow> pi set \<Rightarrow> pi \<Rightarrow> bool" where
  "GI z \<Gamma> q \<longleftrightarrow> fst q \<and> (z \<or> \<Gamma> \<noteq> {}) \<and> (\<forall>p\<in>\<Gamma>. fst p \<and> snd p < snd q)"

definition ngI :: "pi \<Rightarrow> pi" where "ngI p = (\<not> fst p, Suc (snd p))"
definition cjI2 :: "pi \<Rightarrow> pi \<Rightarrow> pi" where "cjI2 p q = (fst p \<and> fst q, Suc (max (snd p) (snd q)))"
definition djI2 :: "pi \<Rightarrow> pi \<Rightarrow> pi" where "djI2 p q = (fst p \<or> fst q, Suc (max (snd p) (snd q)))"
definition trI :: "pi \<Rightarrow> pi" where "trI p = (fst p, Suc (snd p))"
definition satI :: "(pi \<Rightarrow> pi) \<Rightarrow> pi set" where "satI f = {p. fst (f p)}"
definition exqI :: "(pi \<Rightarrow> pi) \<Rightarrow> pi" where "exqI f = ((\<exists>p. fst (f p)), above (f ` satI f))"
definition allqI :: "(pi \<Rightarrow> pi) \<Rightarrow> pi" where "allqI f = ((\<forall>p. fst (f p)), above (range f))"
definition bigI :: "(pi \<Rightarrow> pi) \<Rightarrow> pi" where "bigI f = ((\<forall>p\<in>satI f. fst p), above (satI f))"

definition PI :: "bool \<Rightarrow> pi set \<Rightarrow> pi \<Rightarrow> bool" where "PI z \<Delta> q \<longleftrightarrow> (\<exists>\<Gamma>. GI z (\<Gamma> \<union> \<Delta>) q)"
definition grI :: "bool \<Rightarrow> (pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where
  "grI z f q = (GI z (satI f) q, above (satI f))"
definition grP :: "bool \<Rightarrow> (pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where
  "grP z f q = (GI z (satI f) q, Suc (snd q))"
definition pgI :: "bool \<Rightarrow> (pi \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where
  "pgI z f q = (PI z (satI f) q, Suc (Suc (snd q)))"

primrec dI :: "(nat \<Rightarrow> pi) \<Rightarrow> fm \<Rightarrow> pi" where
  "dI v (Var n) = v n"
| "dI v (Cst n) = (True, 0)"
| "dI v (Neg a) = ngI (dI v a)"
| "dI v (Conj a b) = cjI2 (dI v a) (dI v b)"
| "dI v (Disj a b) = djI2 (dI v a) (dI v b)"
| "dI v (Tr a) = trI (dI v a)"
| "dI v (Ex x a) = exqI (\<lambda>p. dI (v(x:=p)) a)"
| "dI v (All x a) = allqI (\<lambda>p. dI (v(x:=p)) a)"
| "dI v (BigC x a) = bigI (\<lambda>p. dI (v(x:=p)) a)"

definition lamI :: "nat \<Rightarrow> fm \<Rightarrow> (nat \<Rightarrow> pi) \<Rightarrow> pi \<Rightarrow> pi" where
  "lamI x a v = (\<lambda>p. dI (v(x:=p)) a)"

interpretation MLI: gsig_iter "fst :: pi \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngI cjI2 djI2 trI
  "\<lambda>(f :: pi \<Rightarrow> pi) p. f p" exqI allqI bigI lamI "\<lambda>_. True" "GI z" "\<lambda>_. (True, 0)" "(True, 0)"
  "grI z" "pgI z" for z .
interpretation MLP: gsig_iter "fst :: pi \<Rightarrow> bool" "\<lambda>_. (True, 0)" ngI cjI2 djI2 trI
  "\<lambda>(f :: pi \<Rightarrow> pi) p. f p" exqI allqI bigI lamI "\<lambda>_. True" "GI z" "\<lambda>_. (True, 0)" "(True, 0)"
  "grP z" "pgI z" for z .

section \<open>The formula layer\<close>

lemma dI_fv: "(\<forall>y\<in>fv a. v y = w y) \<Longrightarrow> dI v a = dI w a"
proof (induct a arbitrary: v w)
  case (Ex x a)
  have "\<And>p. dI (v(x:=p)) a = dI (w(x:=p)) a" by (rule Ex.hyps) (use Ex.prems in auto)
  then show ?case by simp
next
  case (All x a)
  have "\<And>p. dI (v(x:=p)) a = dI (w(x:=p)) a" by (rule All.hyps) (use All.prems in auto)
  then show ?case by simp
next
  case (BigC x a)
  have "\<And>p. dI (v(x:=p)) a = dI (w(x:=p)) a" by (rule BigC.hyps) (use BigC.prems in auto)
  then show ?case by simp
next
  case (Neg a)
  have "dI v a = dI w a" by (rule Neg.hyps) (use Neg.prems in auto)
  then show ?case by simp
next
  case (Tr a)
  have "dI v a = dI w a" by (rule Tr.hyps) (use Tr.prems in auto)
  then show ?case by simp
next
  case (Conj a b)
  have "dI v a = dI w a" by (rule Conj.hyps(1)) (use Conj.prems in auto)
  moreover have "dI v b = dI w b" by (rule Conj.hyps(2)) (use Conj.prems in auto)
  ultimately show ?case by simp
next
  case (Disj a b)
  have "dI v a = dI w a" by (rule Disj.hyps(1)) (use Disj.prems in auto)
  moreover have "dI v b = dI w b" by (rule Disj.hyps(2)) (use Disj.prems in auto)
  ultimately show ?case by simp
qed simp_all

lemma lamI_fv: "\<forall>y\<in>fv a - {x}. v y = w y \<Longrightarrow> lamI x a v = lamI x a w"
  unfolding lamI_def by (intro ext dI_fv) auto

lemma quantI:
  "exqI (lamI x a v) = exqI (\<lambda>p. dI (v(x:=p)) a)"
  "allqI (lamI x a v) = allqI (\<lambda>p. dI (v(x:=p)) a)"
  "bigI (lamI x a v) = bigI (\<lambda>p. dI (v(x:=p)) a)"
  by (simp_all add: lamI_def)

lemma MLI_den: "MLI.den = dI"
proof (intro ext)
  fix v a show "MLI.den v a = dI v a"
    by (induction a) (simp_all add: quantI)
qed
lemma MLI_sat: "MLI.sat = satI" by (intro ext) (simp add: MLI.sat_def satI_def)
lemma MLI_PPG: "MLI.PPG z = PI z" by (intro ext) (simp add: MLI.PPG_def PI_def)

section \<open>The ground relation\<close>

lemma GI_single: "GI z {p} q \<longleftrightarrow> fst p \<and> fst q \<and> snd p < snd q" unfolding GI_def by auto
lemma GI_mem: "GI z \<Gamma> q \<Longrightarrow> p \<in> \<Gamma> \<Longrightarrow> fst p \<and> snd p < snd q" unfolding GI_def by blast
lemma GI_true: "GI z \<Gamma> q \<Longrightarrow> fst q" unfolding GI_def by blast
lemma GI_PI: "GI z \<Delta> q \<Longrightarrow> \<Gamma> \<subseteq> \<Delta> \<Longrightarrow> PI z \<Gamma> q"
  unfolding PI_def by (rule exI[of _ \<Delta>]) (simp add: Un_absorb2)

lemma MLI_PG: "MLI.PG z p q \<longleftrightarrow> fst p \<and> fst q \<and> snd p < snd q"
proof
  assume "MLI.PG z p q"
  thus "fst p \<and> fst q \<and> snd p < snd q" unfolding MLI.PG_def using GI_mem GI_true by blast
next
  assume "fst p \<and> fst q \<and> snd p < snd q"
  hence "p \<in> {p} \<and> GI z {p} q" by (simp add: GI_single)
  thus "MLI.PG z p q" unfolding MLI.PG_def by (rule exI)
qed

lemma MLI_structural:
  "MLI.FACT z" "MLI.IRR_F z" "MLI.ASYM_P z" "MLI.TRANS_P z" "MLI.TRANS_CUT z"
  "MLI.AMALG_FIN z" "MLI.AMALG_INF z"
proof -
  show "MLI.FACT z" unfolding MLI.FACT_def using GI_mem GI_true by blast
  show "MLI.IRR_F z" unfolding MLI.IRR_F_def using GI_mem by blast
  show "MLI.ASYM_P z" unfolding MLI.ASYM_P_def MLI_PG by auto
  show "MLI.TRANS_P z" unfolding MLI.TRANS_P_def MLI_PG by auto
  show "MLI.AMALG_FIN z" unfolding MLI.AMALG_FIN_def GI_def by blast
  show "MLI.AMALG_INF z" unfolding MLI.AMALG_INF_def GI_def by blast
  show "MLI.TRANS_CUT z"
    unfolding MLI.TRANS_CUT_def
  proof (intro allI impI, elim conjE)
    fix \<Gamma> \<Delta> :: "pi set" and H q
    assume g: "GI z \<Gamma> q" and s: "\<Delta> \<subseteq> \<Gamma>" and h: "\<forall>p\<in>\<Delta>. GI z (H p) p"
    have ne: "z \<or> (\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p) \<noteq> {}"
    proof (cases "z \<or> \<Delta> = {}")
      case True thus ?thesis using g unfolding GI_def by auto
    next
      case False
      then obtain p where p: "p \<in> \<Delta>" and nz: "\<not> z" by blast
      hence "H p \<noteq> {}" using h unfolding GI_def by blast
      thus ?thesis using p by blast
    qed
    have "fst r \<and> snd r < snd q" if r: "r \<in> (\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p)" for r
    proof (cases "r \<in> \<Gamma>")
      case True thus ?thesis by (rule GI_mem[OF g])
    next
      case False
      then obtain p where p: "p \<in> \<Delta>" "r \<in> H p" using r by blast
      have "fst r \<and> snd r < snd p" using GI_mem h p by blast
      moreover have "snd p < snd q" using GI_mem[OF g] s p(1) by blast
      ultimately show ?thesis by simp
    qed
    thus "GI z ((\<Gamma> - \<Delta>) \<union> (\<Union>p\<in>\<Delta>. H p)) q" using ne GI_true[OF g] unfolding GI_def by blast
  qed
qed

lemma MLI_EMPTY: "MLI.EMPTY_NONE False" "MLI.EMPTY_NONE z \<longleftrightarrow> \<not> z" "fst p \<Longrightarrow> GI True {} p"
proof -
  have "GI z {} (True, 0) \<longleftrightarrow> z" for z unfolding GI_def by simp
  thus "MLI.EMPTY_NONE z \<longleftrightarrow> \<not> z" for z unfolding MLI.EMPTY_NONE_def GI_def by blast
  thus "MLI.EMPTY_NONE False" by simp
  show "fst p \<Longrightarrow> GI True {} p" unfolding GI_def by simp
qed

section \<open>Comprehension, truth, and the introduction rules\<close>

lemma MLI_core: "MLI.C3s" "MLI.LAM_CORE" "MLI.BETA_ID" "MLI.CL_PROP" "MLI.CL_QUANT" "MLI.TS_FULL"
proof -
  show "MLI.C3s" unfolding MLI.C3s_def by auto
  show "MLI.LAM_CORE" unfolding MLI.LAM_CORE_def MLI_den using lamI_fv by (simp add: lamI_def)
  show "MLI.BETA_ID" by (simp add: MLI.BETA_ID_def MLI_den lamI_def)
  show "MLI.CL_PROP" by (simp add: MLI.CL_PROP_def ngI_def cjI2_def djI2_def)
  show "MLI.CL_QUANT" by (simp add: MLI.CL_QUANT_def MLI_sat exqI_def allqI_def bigI_def)
  show "MLI.TS_FULL" by (simp add: MLI.TS_FULL_def trI_def)
qed

lemma MLI_intro:
  "MLI.CONJ_BIN z" "MLI.DISJ_ONE z" "MLI.DISJ_BOTH z" "MLI.NEG_DN z" "MLI.NEG_DM z"
  "MLI.TR_FULL z" "MLI.TR_NEG z"
  by (auto simp: MLI.CONJ_BIN_def MLI.DISJ_ONE_def MLI.DISJ_BOTH_def MLI.NEG_DN_def
        MLI.NEG_DM_def MLI.TR_FULL_def MLI.TR_NEG_def GI_def ngI_def cjI2_def djI2_def trI_def)

text \<open>Existential grounding holds in the model for every function whose true instances have
  bounded rank. It fails for the identity, as Kr\"amer's puzzle requires.\<close>
lemma exqI_bounded:
  assumes b: "\<And>p. fst (f p) \<Longrightarrow> snd (f p) < b" and a: "fst (f a)"
  shows "GI z {f a} (exqI f)"
proof -
  have "f a \<in> f ` satI f" using a unfolding satI_def by blast
  moreover have "\<forall>p\<in>f ` satI f. snd p < b" using b unfolding satI_def by blast
  ultimately have "snd (f a) < above (f ` satI f)" by (intro above_gt)
  moreover have "\<exists>p. fst (f p)" using a by (rule exI)
  ultimately show ?thesis unfolding GI_single exqI_def using a by simp
qed

lemma MLI_not_EX_FULL: "\<not> MLI.EX_FULL z"
proof
  assume "MLI.EX_FULL z"
  hence e: "GI z {p} (exqI (\<lambda>p. p))" if "fst p" for p
    using that unfolding MLI.EX_FULL_def by (metis (no_types))
  have "GI z {(True, snd (exqI (\<lambda>p. p)))} (exqI (\<lambda>p. p))" by (rule e) simp
  thus False unfolding GI_single by simp
qed

section \<open>The family ITER in MLI\<close>

lemma above_ground: "GI z S q \<Longrightarrow> above S \<le> snd q"
  by (rule above_le) (use GI_mem in blast)

lemma grI_ground: "GI z (satI f) q \<Longrightarrow> GI z (satI f) (grI z f q)"
proof -
  assume g: "GI z (satI f) q"
  have "fst p \<and> snd p < above (satI f)" if "p \<in> satI f" for p
    using GI_mem[OF g that] above_gt[OF _ that, of "snd q"] GI_mem[OF g] by blast
  thus ?thesis using g unfolding grI_def GI_def by simp
qed

lemma MLI_iter:
  "MLI.ITER_T z" "MLI.ITER_SS z" "MLI.ITER_GG z" "MLI.GG_full z" "MLI.ITER_EXT z" "MLI.ITER_EX z"
proof -
  show "MLI.ITER_T z" unfolding MLI.ITER_T_def MLI_sat MLI_PPG by (simp add: grI_def pgI_def)
  show "MLI.ITER_SS z" unfolding MLI.ITER_SS_def MLI_sat
  proof (intro allI impI, elim conjE)
    fix f g q assume a: "GI z (satI f) q" "satI g \<subseteq> satI f"
    have "above (satI f) \<le> snd q" by (rule above_ground[OF a(1)])
    thus "GI z {grI z f q} (pgI z g q)"
      using a GI_PI[OF a] unfolding GI_single by (simp add: grI_def pgI_def)
  qed
  show full: "MLI.GG_full z" unfolding MLI.GG_full_def MLI_sat using grI_ground by blast
  show "MLI.ITER_GG z" unfolding MLI.ITER_GG_def MLI_sat MLI_PPG
    using grI_ground GI_PI by blast
  show "MLI.ITER_EXT z" unfolding MLI.ITER_EXT_def MLI_sat by (simp add: grI_def pgI_def)
  show "MLI.ITER_EX z" unfolding MLI.ITER_EX_def
  proof (intro allI impI, elim conjE)
    fix k h a assume h: "h = grI z k" and t: "fst (h a)"
    show "GI z {h a} (exqI h)"
      by (rule exqI_bounded[of _ "Suc (above (satI k))"]) (use h t in \<open>simp_all add: grI_def\<close>)
  qed
qed

text \<open>GG+ fails, with an explicit instance: {(True,0)} grounds q = (True,5), but the ground
  proposition has rank 1.\<close>
lemma MLI_not_GGP: "\<not> MLI.ITER_GGP z"
proof
  assume a: "MLI.ITER_GGP z"
  let ?k = "\<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
  have s: "satI ?k = {(True, 0)}" unfolding satI_def by auto
  have ab: "above {(True, 0)} \<le> 1" by (rule above_le) simp
  have "GI z (satI ?k) (True, 5)" unfolding s GI_single by simp
  hence "PI z (insert (True, 5) (satI ?k)) (grI z ?k (True, 5))"
    using a unfolding MLI.ITER_GGP_def MLI_sat MLI_PPG by blast
  then obtain \<Gamma> where "GI z (\<Gamma> \<union> insert (True, 5) (satI ?k)) (grI z ?k (True, 5))"
    unfolding PI_def by blast
  hence "5 < snd (grI z ?k (True, 5))" using GI_mem by fastforce
  thus False using ab unfolding grI_def s by simp
qed

section \<open>Non-triviality\<close>

text \<open>N3: for each introduction entry of the package, an instance with pairwise distinct
  relata whose grounded proposition is not among its grounds.\<close>
lemma MLI_N3:
  fixes z defines "a \<equiv> (True, 0) :: pi" and "b \<equiv> (True, 1) :: pi" and "c \<equiv> (False, 0) :: pi"
    and "d \<equiv> (False, 1) :: pi"
  shows "GI z {a, b} (cjI2 a b) \<and> distinct [a, b, cjI2 a b]"
    "GI z {a} (djI2 a c) \<and> distinct [a, c, djI2 a c]"
    "GI z {a, b} (djI2 a b) \<and> distinct [a, b, djI2 a b]"
    "GI z {a} (ngI (ngI a)) \<and> distinct [a, ngI (ngI a)]"
    "GI z {ngI c} (ngI (cjI2 c a)) \<and> distinct [ngI c, ngI (cjI2 c a)]"
    "GI z {ngI c, ngI d} (ngI (djI2 c d)) \<and> distinct [ngI c, ngI d, ngI (djI2 c d)]"
    "GI z {a} (trI a) \<and> distinct [a, trI a]"
    "GI z {ngI c} (ngI (trI c)) \<and> distinct [ngI c, ngI (trI c)]"
  by (auto simp: a_def b_def c_def d_def GI_def ngI_def cjI2_def djI2_def trI_def)

text \<open>N3 for ITER.EX, on Litland's own case: a = (True, 0), k with the single satisfier a,
  h = (p \<mapsto> a < p), SQ = a \<or> \<exists>h. The ground proposition a < SQ is true, grounds \<exists>h and SQ,
  and is distinct from both.\<close>
lemma MLI_SQ:
  fixes z defines "k \<equiv> \<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
  defines "h \<equiv> grI z k" and "SQ \<equiv> djI2 (True, 0) (exqI (grI z k))"
  shows "satI k = {(True, 0)}" "GI z {(True, 0)} SQ" "fst (h SQ)"
    "GI z {h SQ} (exqI h) \<and> h SQ \<noteq> exqI h" "GI z {h SQ} SQ \<and> h SQ \<noteq> SQ"
proof -
  show s: "satI k = {(True, 0)}" unfolding satI_def k_def by auto
  show g: "GI z {(True, 0)} SQ" unfolding SQ_def GI_single djI2_def by simp
  show t: "fst (h SQ)" using g unfolding h_def grI_def s by simp
  have e: "GI z {h SQ} (exqI h)"
    by (rule exqI_bounded[of _ "Suc (above (satI k))"]) (use t in \<open>simp_all add: h_def grI_def\<close>)
  thus "GI z {h SQ} (exqI h) \<and> h SQ \<noteq> exqI h" unfolding GI_single by auto
  have "GI z {h SQ} SQ" using e unfolding GI_single SQ_def djI2_def h_def by auto
  thus "GI z {h SQ} SQ \<and> h SQ \<noteq> SQ" unfolding GI_single by auto
qed

lemma MLI_levels: "MLI.N1 z" "MLI.N2 z" "MLI.N4_pairs z" "MLI.N5_chain z"
proof -
  have g: "GI z {(True, 0)} (True, 1)" by (simp add: GI_single)
  show n1: "MLI.N1 z" unfolding MLI.N1_def using g by blast
  show "MLI.N2 z" unfolding MLI.N2_def
    by (intro conjI n1 exI[of _ "(True, 0)"] exI[of _ "(True, 1)"] exI[of _ "(True, 2)"]) simp_all
  show "MLI.N5_chain z" unfolding MLI.N5_chain_def
    by (intro exI[of _ "(True, 0)"] exI[of _ "(True, 1)"] exI[of _ "(True, 2)"]
          exI[of _ "(True, 3)"]) (simp add: MLI_PG)
  have nn: "ngI (ngI (True, 0)) = (True, 2)" unfolding ngI_def by simp
  have "GI z {(True, 1)} (True, 2)" "\<not> GI z {(True, 1)} (True, 0)" by (simp_all add: GI_single)
  hence "{\<Gamma>. GI z \<Gamma> (True, 0)} \<noteq> {\<Gamma>. GI z \<Gamma> (True, 2)}" by blast
  hence "MLI.N4_pair z (True, 0) (ngI (ngI (True, 0)))"
    unfolding MLI.N4_pair_def nn by simp
  thus "MLI.N4_pairs z" by (rule MLI.N4_dn)
qed

section \<open>The packages\<close>

text \<open>The package asked for, with everything else the model satisfies.\<close>
theorem MLI_package:
  "MLI.FACT z \<and> MLI.LAM_CORE \<and> MLI.C3s \<and> MLI.BETA_ID \<and> MLI.CL_PROP \<and> MLI.CL_QUANT \<and> MLI.TS_FULL
   \<and> MLI.ITER_T z \<and> MLI.ITER_SS z \<and> MLI.ITER_GG z \<and> MLI.ITER_EXT z \<and> MLI.ITER_EX z
   \<and> MLI.TRANS_CUT z \<and> MLI.TRANS_P z \<and> MLI.IRR_F z \<and> MLI.ASYM_P z \<and> MLI.AMALG_FIN z \<and> MLI.AMALG_INF z
   \<and> MLI.CONJ_BIN z \<and> MLI.DISJ_ONE z \<and> MLI.DISJ_BOTH z \<and> MLI.NEG_DN z \<and> MLI.NEG_DM z
   \<and> MLI.TR_FULL z \<and> MLI.TR_NEG z
   \<and> MLI.N1 z \<and> MLI.N2 z \<and> MLI.N4_pairs z \<and> MLI.N5_chain z
   \<and> \<not> MLI.ITER_GGP z \<and> \<not> MLI.EX_FULL z"
  by (intro conjI MLI_structural MLI_core MLI_iter MLI_intro MLI_levels MLI_not_GGP MLI_not_EX_FULL)

section \<open>The variant MLP: GG+ in place of ITER.EX\<close>

lemma MLP_iter:
  "MLP.ITER_T z" "MLP.ITER_SS z" "MLP.ITER_GG z" "MLP.ITER_GGP z" "MLP.ITER_EXT z"
proof -
  have P: "MLP.PPG z = PI z" by (intro ext) (simp add: MLP.PPG_def PI_def)
  have up: "GI z (insert q (satI f)) (grP z f q)" if g: "GI z (satI f) q" for f q
    using g unfolding GI_def grP_def by (auto intro: less_SucI)
  show "MLP.ITER_T z" unfolding MLP.ITER_T_def MLI_sat P by (simp add: grP_def pgI_def)
  show "MLP.ITER_SS z" unfolding MLP.ITER_SS_def MLI_sat
  proof (intro allI impI, elim conjE)
    fix f g q assume a: "GI z (satI f) q" "satI g \<subseteq> satI f"
    show "GI z {grP z f q} (pgI z g q)"
      using a(1) GI_PI[OF a] unfolding GI_single by (simp add: grP_def pgI_def)
  qed
  show "MLP.ITER_GGP z" unfolding MLP.ITER_GGP_def MLI_sat P using up GI_PI by blast
  show "MLP.ITER_GG z" unfolding MLP.ITER_GG_def MLI_sat P using up GI_PI by blast
  show "MLP.ITER_EXT z" unfolding MLP.ITER_EXT_def MLI_sat by (simp add: grP_def pgI_def)
qed

text \<open>With this rank no proposition at all is grounded by every true instance of
  p \<mapsto> (a < p), whatever the quantifier is taken to denote; so ITER.EX fails.\<close>
lemma MLP_no_sum:
  assumes s: "satI k = {(True, 0)}"
  shows "\<exists>p. fst (grP z k p) \<and> \<not> GI z {grP z k p} e"
proof -
  let ?p = "(True, Suc (snd e))"
  have "fst (grP z k ?p)" unfolding grP_def s by (simp add: GI_single)
  moreover have "\<not> GI z {grP z k ?p} e" unfolding GI_single grP_def by simp
  ultimately show ?thesis by blast
qed

lemma MLP_not_EX: "\<not> MLP.ITER_EX z"
proof
  assume a: "MLP.ITER_EX z"
  let ?k = "\<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
  have s: "satI ?k = {(True, 0)}" unfolding satI_def by auto
  obtain p where p: "fst (grP z ?k p)" "\<not> GI z {grP z ?k p} (exqI (grP z ?k))"
    using MLP_no_sum[OF s] by blast
  show False using a p unfolding MLP.ITER_EX_def by blast
qed

theorem MLP_package:
  "MLI.FACT z \<and> MLI.LAM_CORE \<and> MLI.C3s \<and> MLI.BETA_ID \<and> MLI.CL_PROP \<and> MLI.CL_QUANT \<and> MLI.TS_FULL
   \<and> MLP.ITER_T z \<and> MLP.ITER_SS z \<and> MLP.ITER_GG z \<and> MLP.ITER_GGP z \<and> MLP.ITER_EXT z
   \<and> MLI.TRANS_CUT z \<and> MLI.TRANS_P z \<and> MLI.IRR_F z \<and> MLI.ASYM_P z \<and> MLI.AMALG_FIN z \<and> MLI.AMALG_INF z
   \<and> MLI.CONJ_BIN z \<and> MLI.DISJ_ONE z \<and> MLI.DISJ_BOTH z \<and> MLI.NEG_DN z \<and> MLI.NEG_DM z
   \<and> MLI.TR_FULL z \<and> MLI.TR_NEG z
   \<and> MLI.N1 z \<and> MLI.N2 z \<and> MLI.N4_pairs z \<and> MLI.N5_chain z
   \<and> \<not> MLP.ITER_EX z"
  by (intro conjI MLI_structural MLI_core MLP_iter MLI_intro MLI_levels MLP_not_EX)

text \<open>Neither model is vacuous for the family (N_ITER, N_ITER_EX in Principles.thy).\<close>
lemma MLI_N_ITER: "MLI.N_ITER z" "MLI.N_ITER_EX z" "MLP.N_ITER z"
proof -
  let ?k = "\<lambda>p :: pi. (p = (True, 0), 0 :: nat)"
  have s: "satI ?k = {(True, 0)}" unfolding satI_def by auto
  have g: "GI z (satI ?k) (True, 1)" unfolding s by (simp add: GI_single)
  have t: "fst (grI z ?k (True, 1))" "fst (grP z ?k (True, 1))"
    using g by (simp_all add: grI_def grP_def)
  show "MLI.N_ITER z" unfolding MLI.N_ITER_def MLI_sat using g t(1) by blast
  show "MLP.N_ITER z" unfolding MLP.N_ITER_def MLI_sat using g t(2) by blast
  show "MLI.N_ITER_EX z" unfolding MLI.N_ITER_EX_def using t(1) by blast
qed

end
