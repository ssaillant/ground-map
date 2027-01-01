theory Something_Collapse
  imports Iterated_Generativity Antisymmetry_Collapse "HOL-Library.Extended_Nat"
begin

text \<open>
  "Something grounds something" with antisymmetry in place of irreflexivity: a consequence of
  F31 (registry 0.12.3-draft). Let S be [something grounds something], q a truth, C = S \<and> q and
  K = [S, q ground C]. S and K help ground each other. So if partial ground is antisymmetric,
  S = K, and if S is necessary q is necessary.

  Every principle is a hypothesis; there are no axioms. IRR.F, Strong Subsumption,
  Amalgamation and the disjunction rules are not used.

  READING, flagged. The grounds are pluralities: the inner quantifier of S, "something
  grounds y", ranges over the presentations f of pluralities, as in grd f y. The signature has
  no such quantifier (exq binds one proposition), so it is a parameter exP, and the only thing
  assumed about it is existential grounding for f \<mapsto> (f < y). With a quantifier over single
  grounds, as in berker_nested, K would not be an instance, since C has the two grounds S, q.
\<close>

section \<open>S and K help ground each other\<close>

text \<open>Core, neutral on how the two quantifiers of S are nested: S is any proposition that every
  true [\<Gamma> grounds y] helps to ground. No transitivity. k presents the plurality S, q.\<close>
theorem S_K_mutual_core:
  assumes gg: "ITER_GG" and fact: "FACT" and cj: "CONJ_BIN"
    and h: "\<And>f y. T (grd f y) \<Longrightarrow> PG (grd f y) S"
    and S: "T S" and q: "T q" and k: "sat k = {S, q}"
  shows "PG S (grd k (conj S q)) \<and> PG (grd k (conj S q)) S"
proof
  have g: "G (sat k) (conj S q)" using cj S q k unfolding CONJ_BIN_def by simp
  have "PPG (sat k) (grd k (conj S q))" using gg g unfolding ITER_GG_def by blast
  thus "PG S (grd k (conj S q))" using k by (blast intro: PPG_PG)
  show "PG (grd k (conj S q)) S" by (rule h[OF GG_FACT_true[OF gg fact g]])
qed

text \<open>The nested reading: [\<Gamma> grounds y] grounds [something grounds y], which grounds S. Here
  transitivity is used.\<close>
lemma nested_step:
  assumes fact: "FACT" and tr: "TRANS_P"
    and s: "app s = (\<lambda>y. exP (\<lambda>f. grd f y))"
    and exd: "\<And>f y. T (grd f y) \<Longrightarrow> G {grd f y} (exP (\<lambda>f. grd f y))"
    and exs: "\<And>y. T (app s y) \<Longrightarrow> G {app s y} (exq s)"
    and t: "T (grd f y)"
  shows "PG (grd f y) (exq s)"
proof -
  have 1: "G {grd f y} (app s y)" using exd[OF t] s by simp
  hence "T (app s y)" using fact unfolding FACT_def by blast
  hence "G {app s y} (exq s)" by (rule exs)
  hence "PG (grd f y) (app s y) \<and> PG (app s y) (exq s)" using 1 unfolding PG_def by blast
  thus ?thesis using tr unfolding TRANS_P_def by blast
qed

theorem S_K_mutual:
  assumes "ITER_GG" "FACT" "TRANS_P" "CONJ_BIN"
    and "app s = (\<lambda>y. exP (\<lambda>f. grd f y))"
    and "\<And>f y. T (grd f y) \<Longrightarrow> G {grd f y} (exP (\<lambda>f. grd f y))"
    and "\<And>y. T (app s y) \<Longrightarrow> G {app s y} (exq s)"
    and "T (exq s)" "T q" "sat k = {exq s, q}"
  shows "PG (exq s) (grd k (conj (exq s) q)) \<and> PG (grd k (conj (exq s) q)) (exq s)"
  by (rule S_K_mutual_core[OF assms(1,2,4) nested_step[OF assms(2,3,5-7)] assms(8-10)])

section \<open>Antisymmetry makes every truth necessary\<close>

text \<open>S = K.\<close>
theorem S_is_K:
  assumes "ITER_GG" "FACT" "TRANS_P" "CONJ_BIN" "ASYM_ANTI"
    and "app s = (\<lambda>y. exP (\<lambda>f. grd f y))"
    and "\<And>f y. T (grd f y) \<Longrightarrow> G {grd f y} (exP (\<lambda>f. grd f y))"
    and "\<And>y. T (app s y) \<Longrightarrow> G {app s y} (exq s)"
    and "T (exq s)" "T q" "sat k = {exq s, q}"
  shows "exq s = grd k (conj (exq s) q)"
  using S_K_mutual[OF assms(1-4,6-11)] assms(5) unfolding ASYM_ANTI_def by blast

text \<open>V w p: p is true at the world w (Antisymmetry_Collapse, Part 2). S is true at every world,
  and at every world K is true only if q is.\<close>
theorem S_necessitation:
  assumes "ITER_GG" "FACT" "TRANS_P" "CONJ_BIN" "ASYM_ANTI"
    and "app s = (\<lambda>y. exP (\<lambda>f. grd f y))"
    and "\<And>f y. T (grd f y) \<Longrightarrow> G {grd f y} (exP (\<lambda>f. grd f y))"
    and "\<And>y. T (app s y) \<Longrightarrow> G {app s y} (exq s)"
    and "T (exq s)" "T q" "sat k = {exq s, q}"
    and nec: "NEC V (exq s)" and kq: "\<And>w. V w (grd k (conj (exq s) q)) \<Longrightarrow> V w q"
  shows "NEC V q"
proof -
  have "NEC V (grd k (conj (exq s) q))" using nec S_is_K[OF assms(1-11)] by simp
  thus ?thesis using kq unfolding NEC_def by blast
qed

text \<open>That something grounds something need not be assumed, given CONJ.BIN and a truth.\<close>
lemma S_true:
  assumes "ITER_GG" "FACT" "TRANS_P" "CONJ_BIN"
    and "app s = (\<lambda>y. exP (\<lambda>f. grd f y))"
    and "\<And>f y. T (grd f y) \<Longrightarrow> G {grd f y} (exP (\<lambda>f. grd f y))"
    and "\<And>y. T (app s y) \<Longrightarrow> G {app s y} (exq s)"
    and q: "T q" and m: "sat m = {q}"
  shows "T (exq s)"
proof -
  have "G {q, q} (conj q q)" using assms(4) q unfolding CONJ_BIN_def by blast
  hence "G (sat m) (conj q q)" using m by simp
  hence t: "T (grd m (conj q q))" by (rule GG_FACT_true[OF assms(1,2)])
  have "PG (grd m (conj q q)) (exq s)"
    by (rule nested_step[OF assms(2,3,5)]) (erule assms(6), erule assms(7), rule t)
  thus ?thesis using assms(2) unfolding PG_def FACT_def by blast
qed

text \<open>The whole argument, for every truth. C3s and CL.PROP only supply the presentations of
  {S, q} and {q}. The premise on K is obtained from two clauses on worlds: a grounding fact is
  true at a world only if its groundee is (factivity at every world), and a conjunction only if
  its second conjunct is (M_CONJ).\<close>
theorem every_truth_necessary:
  assumes c: "C3s" "CL_PROP" and a: "ITER_GG" "FACT" "TRANS_P" "CONJ_BIN" "ASYM_ANTI"
    and s: "app s = (\<lambda>y. exP (\<lambda>f. grd f y))"
    and exd: "\<And>f y. T (grd f y) \<Longrightarrow> G {grd f y} (exP (\<lambda>f. grd f y))"
    and exs: "\<And>y. T (app s y) \<Longrightarrow> G {app s y} (exq s)"
    and nec: "NEC V (exq s)" and fw: "\<And>w f y. V w (grd f y) \<Longrightarrow> V w y" and mc: "M_CONJ V"
    and q: "T q"
  shows "NEC V q"
proof -
  obtain m where m: "sat m = {q}" using C3s_sat[OF c] by blast
  have S: "T (exq s)" by (rule S_true[OF a(1-4) s exd exs q m])
  obtain k where k: "sat k = {exq s, q}" using C3s_sat[OF c] by blast
  have kq: "V w q" if "V w (grd k (conj (exq s) q))" for w
    using fw[OF that] mc unfolding M_CONJ_def by blast
  show ?thesis by (rule S_necessitation[OF a s exd exs S q k nec kq])
qed

section \<open>The hypotheses are consistent, and antisymmetry is needed: model ME\<close>

text \<open>A proposition is a set of worlds with a rank in the natural numbers or \<infinity>. a is the actual
  world. \<Gamma> grounds q iff \<Gamma> is non-empty, \<Gamma> and q are true at a, and every member of \<Gamma>
  ranks below q or q has rank \<infinity>. Existential generalizations have rank \<infinity>. So there are
  infinite chains of ground below \<infinity>, and all truths of rank \<infinity> ground each other and themselves.
  With one world there is one such truth and ME is antisymmetric. With two worlds there are
  contingent truths and antisymmetry fails. Everything else in every_truth_necessary holds in
  both cases, with existential grounding for every function.\<close>
type_synonym 'w pw = "('w \<Rightarrow> bool) \<times> enat"

definition GE :: "'w \<Rightarrow> 'w pw set \<Rightarrow> 'w pw \<Rightarrow> bool" where
  "GE a \<Gamma> q \<longleftrightarrow> \<Gamma> \<noteq> {} \<and> fst q a \<and> (\<forall>p\<in>\<Gamma>. fst p a \<and> (snd p < snd q \<or> snd q = \<infinity>))"
definition satE :: "'w \<Rightarrow> ('w pw \<Rightarrow> 'w pw) \<Rightarrow> 'w pw set" where "satE a f = {p. fst (f p) a}"
definition ngE :: "'w pw \<Rightarrow> 'w pw" where "ngE p = (\<lambda>w. \<not> fst p w, eSuc (snd p))"
definition cjE :: "'w pw \<Rightarrow> 'w pw \<Rightarrow> 'w pw" where
  "cjE p q = (\<lambda>w. fst p w \<and> fst q w, eSuc (max (snd p) (snd q)))"
definition djE :: "'w pw \<Rightarrow> 'w pw \<Rightarrow> 'w pw" where
  "djE p q = (\<lambda>w. fst p w \<or> fst q w, eSuc (max (snd p) (snd q)))"
definition exE :: "('x \<Rightarrow> 'w pw) \<Rightarrow> 'w pw" where "exE h = (\<lambda>w. \<exists>x. fst (h x) w, \<infinity>)"
definition grE :: "'w \<Rightarrow> ('w pw \<Rightarrow> 'w pw) \<Rightarrow> 'w pw \<Rightarrow> 'w pw" where
  "grE a f q = (\<lambda>w. GE a (satE a f) q \<and> fst q w \<and> (\<forall>p\<in>satE a f. fst p w), snd q)"
definition ttE :: "'w pw" where "ttE = (\<lambda>_. True, 0)"
text \<open>S, with the inner quantifier over presentations of pluralities.\<close>
definition SE :: "'w \<Rightarrow> 'w pw" where "SE a = exE (\<lambda>y. exE (\<lambda>f. grE a f y))"

interpretation ME: gsig_iter "\<lambda>p :: 'w pw. fst p a" "\<lambda>_. ttE" ngE cjE djE "\<lambda>p. p"
  "\<lambda>(f :: 'w pw \<Rightarrow> 'w pw) p. f p" exE "\<lambda>_. ttE" "\<lambda>_. ttE" "\<lambda>_ _ _ p. p" "\<lambda>_. True" "GE a"
  "\<lambda>_. ttE" ttE "grE a" "\<lambda>_ _. ttE" for a :: 'w .

lemma ME_sat: "ME.sat a = satE a" by (intro ext) (simp add: ME.sat_def satE_def)
lemma GE_single: "GE a {p} q \<longleftrightarrow> fst p a \<and> fst q a \<and> (snd p < snd q \<or> snd q = \<infinity>)"
  unfolding GE_def by auto
lemma ME_PG: "ME.PG a p q \<longleftrightarrow> fst p a \<and> fst q a \<and> (snd p < snd q \<or> snd q = \<infinity>)"
proof -
  have "GE a \<Gamma> q \<Longrightarrow> p \<in> \<Gamma> \<Longrightarrow> GE a {p} q" for \<Gamma> unfolding GE_def by simp
  hence "ME.PG a p q \<longleftrightarrow> GE a {p} q" unfolding ME.PG_def by (metis singletonI)
  thus ?thesis by (simp only: GE_single)
qed

lemma below_eSuc: "x \<le> m \<Longrightarrow> x < eSuc m \<or> eSuc m = \<infinity>" for x m :: enat
  by (cases m; cases x) (simp_all add: eSuc_enat)
lemma below_max:
  "(x :: enat) < eSuc (max x y) \<or> eSuc (max x y) = \<infinity>"
  "(y :: enat) < eSuc (max x y) \<or> eSuc (max x y) = \<infinity>"
  by (rule below_eSuc, simp)+

lemma ME_exists: "fst (h x) a \<Longrightarrow> GE a {h x} (exE h)"
  unfolding GE_single exE_def by auto

theorem ME_package:
  fixes a :: 'w
  shows "ME.C3s TYPE('w) \<and> ME.CL_PROP TYPE('w) a \<and> ME.ITER_GG TYPE('w) a
   \<and> ME.FACT TYPE('w) a \<and> ME.TRANS_P TYPE('w) a \<and> ME.CONJ_BIN TYPE('w) a
   \<and> ME.DISJ_ONE TYPE('w) a \<and> ME.N5_chain TYPE('w) a \<and> \<not> ME.IRR_F TYPE('w) a
   \<and> (\<forall>(h :: 'w pw \<Rightarrow> 'w pw) x. fst (h x) a \<longrightarrow> GE a {h x} (exE h))
   \<and> (\<forall>(h :: ('w pw \<Rightarrow> 'w pw) \<Rightarrow> 'w pw) f. fst (h f) a \<longrightarrow> GE a {h f} (exE h))
   \<and> (\<forall>w. fst (SE a) w) \<and> (\<forall>w f y. fst (grE a f y) w \<longrightarrow> fst y w)
   \<and> (\<forall>w p q. fst (cjE p q :: 'w pw) w \<longrightarrow> fst q w)"
proof (intro conjI)
  show "ME.C3s TYPE('w)" unfolding ME.C3s_def by auto
  show "ME.CL_PROP TYPE('w) a" by (simp add: ME.CL_PROP_def ngE_def cjE_def djE_def)
  show "ME.ITER_GG TYPE('w) a" unfolding ME.ITER_GG_def ME_sat
  proof (intro allI impI)
    fix f q assume g: "GE a (satE a f) q"
    hence "GE a (satE a f \<union> satE a f) (grE a f q)" unfolding GE_def grE_def by auto
    thus "ME.PPG a (satE a f) (grE a f q)" unfolding ME.PPG_def by (rule exI)
  qed
  show "ME.FACT TYPE('w) a" unfolding ME.FACT_def GE_def by blast
  show "ME.TRANS_P TYPE('w) a" unfolding ME.TRANS_P_def ME_PG by auto
  show "ME.CONJ_BIN TYPE('w) a" unfolding ME.CONJ_BIN_def GE_def cjE_def
    by (simp add: below_max)
  show "ME.DISJ_ONE TYPE('w) a" unfolding ME.DISJ_ONE_def GE_def djE_def
    by (simp add: below_max)
  show "ME.N5_chain TYPE('w) a" unfolding ME.N5_chain_def
    by (intro exI[of _ "(\<lambda>_. True, 0)"] exI[of _ "(\<lambda>_. True, 1)"] exI[of _ "(\<lambda>_. True, enat 2)"]
          exI[of _ "(\<lambda>_. True, enat 3)"]) (simp add: ME_PG one_enat_def zero_enat_def)
  have "GE a {(\<lambda>_. True, \<infinity>)} (\<lambda>_. True, \<infinity>)" by (simp add: GE_single)
  thus "\<not> ME.IRR_F TYPE('w) a" unfolding ME.IRR_F_def by blast
  show "\<forall>(h :: 'w pw \<Rightarrow> 'w pw) x. fst (h x) a \<longrightarrow> GE a {h x} (exE h)" by (intro allI impI ME_exists)
  show "\<forall>(h :: ('w pw \<Rightarrow> 'w pw) \<Rightarrow> 'w pw) f. fst (h f) a \<longrightarrow> GE a {h f} (exE h)"
    by (intro allI impI ME_exists)
  show "\<forall>w. fst (SE a) w"
  proof
    fix w
    let ?f = "\<lambda>p :: 'w pw. (\<lambda>_ :: 'w. p = ttE, 0 :: enat)" and ?y = "(\<lambda>_. True, 1) :: 'w pw"
    have s: "satE a ?f = {ttE}" unfolding satE_def by simp
    have "fst (grE a ?f ?y) w" unfolding grE_def s by (simp add: GE_single ttE_def)
    hence "\<exists>y f. fst (grE a f y) w" by (intro exI[of _ ?y] exI[of _ ?f])
    thus "fst (SE a) w" by (simp add: SE_def exE_def)
  qed
  show "\<forall>w f y. fst (grE a f y) w \<longrightarrow> fst y w" unfolding grE_def by simp
  show "\<forall>w p q. fst (cjE p q :: 'w pw) w \<longrightarrow> fst q w" unfolding cjE_def by simp
qed

text \<open>One world: antisymmetry holds, so the hypotheses of every_truth_necessary are jointly
  consistent, at level N5. Some truths are still distinct from S.\<close>
theorem ME_one_world: "ME.ASYM_ANTI TYPE(unit) (a :: unit) \<and> (\<exists>q. fst q a \<and> q \<noteq> SE a)"
proof
  show "ME.ASYM_ANTI TYPE(unit) a" unfolding ME.ASYM_ANTI_def ME_PG
  proof (intro allI impI, elim conjE)
    fix p q :: "unit pw"
    assume t: "fst p a" "fst q a" and "snd p < snd q \<or> snd q = \<infinity>" "snd q < snd p \<or> snd p = \<infinity>"
    hence r: "snd p = snd q" by auto
    have "fst p = fst q" using t by (intro ext) (metis old.unit.exhaust)
    thus "p = q" using r by (rule prod_eqI)
  qed
  show "\<exists>q. fst q a \<and> q \<noteq> SE a"
    by (rule exI[of _ ttE]) (simp add: ttE_def SE_def exE_def)
qed

text \<open>Two worlds: a contingent truth, and every hypothesis except ASYM.ANTI (ME_package). So
  antisymmetry cannot be dropped.\<close>
theorem ME_two_worlds:
  "\<not> ME.ASYM_ANTI TYPE(bool) (a :: bool) \<and> (\<exists>q :: bool pw. fst q a \<and> (\<exists>w. \<not> fst q w))"
proof
  show "\<not> ME.ASYM_ANTI TYPE(bool) a"
  proof
    assume an: "ME.ASYM_ANTI TYPE(bool) a"
    let ?t = "(\<lambda>_. True, \<infinity>) :: bool pw" and ?c = "(\<lambda>w. w = a, \<infinity>) :: bool pw"
    have "ME.PG a ?t ?c \<and> ME.PG a ?c ?t" by (simp add: ME_PG)
    hence "?t = ?c" using an unfolding ME.ASYM_ANTI_def by (elim allE[of _ ?t] allE[of _ ?c] mp)
    hence "fst ?t (\<not> a) = fst ?c (\<not> a)" by (rule arg_cong)
    thus False by simp
  qed
  show "\<exists>q :: bool pw. fst q a \<and> (\<exists>w. \<not> fst q w)"
    by (intro exI[of _ "(\<lambda>w. w = a, 0)"] conjI exI[of _ "\<not> a"]) simp_all
qed

end
