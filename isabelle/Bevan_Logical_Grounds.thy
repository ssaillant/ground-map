theory Bevan_Logical_Grounds
  imports "HOL-Library.FSet"
begin

text \<open>
  Bevan 2025, "Logical Grounds Reconsidered" (Ratio; page numbers are the author's draft's,
  16 pp.): his puzzle about disjunction and fundamentality, and his model. Standalone, like
  Berneri_Ramified: it does not use the registry's constants, because the puzzle needs entities
  involved in propositions and relative fundamentality, which the signature does not have.
  The registry form of his principle (15) is the proposed family TF, in Bevan_Complement.thy.
  Ground is strict, full and factive, as in the registry. Nothing here is an axiom.

  Part 1: the puzzle (pp. 1-3) and what the repair still owes.
  Part 2: Bevan's model (pp. 12-15), with an extra label on generated entities.
          Label type unit gives his model; more labels give our variant.
\<close>

section \<open>Part 1: the puzzle\<close>

locale fund =
  fixes T :: "'p \<Rightarrow> bool"
    and G :: "'p set \<Rightarrow> 'p \<Rightarrow> bool"
    and AF :: "'p \<Rightarrow> bool"                \<comment> \<open>absolutely fundamental\<close>
    and MF :: "'p \<Rightarrow> 'p \<Rightarrow> bool"          \<comment> \<open>MF q p: q is more fundamental than p\<close>
    and inv :: "'e \<Rightarrow> 'p \<Rightarrow> bool"         \<comment> \<open>inv x p: p involves x\<close>
    and disj :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and cmp :: "'p \<Rightarrow> 'p"                 \<comment> \<open>Bevan's complement p'\<close>
begin

definition PG where "PG r p \<longleftrightarrow> (\<exists>\<Gamma>. r \<in> \<Gamma> \<and> G \<Gamma> p)"
definition ungr where "ungr p \<longleftrightarrow> \<not> (\<exists>\<Gamma>. G \<Gamma> p)"
definition low where "low p \<longleftrightarrow> T p \<and> (AF p \<or> (\<forall>q. T q \<and> MF q p \<longrightarrow> AF q))"

definition B0a where "B0a \<longleftrightarrow> (\<exists>p. T p \<and> ungr p)"
definition B0b where "B0b \<longleftrightarrow> (\<forall>x. \<exists>q. \<not> T q \<and> inv x q)"
definition B1 where "B1 \<longleftrightarrow> (\<forall>p q. T p \<and> ungr p \<and> \<not> T q \<longrightarrow> (\<forall>r. PG r (disj p q) \<longrightarrow> r = p))"
definition B2 where "B2 \<longleftrightarrow> (\<forall>p q x. inv x q \<longrightarrow> inv x (disj p q))"
definition B3 where "B3 \<longleftrightarrow> (\<forall>p. T p \<and> ungr p \<longrightarrow> AF p)"
definition B4 where "B4 \<longleftrightarrow> (\<forall>p q. T p \<and> T q \<and> (\<forall>r. PG r p \<longrightarrow> AF r) \<and> MF q p \<longrightarrow> AF q)"
definition B5 where "B5 \<longleftrightarrow> (\<exists>x. \<forall>p. T p \<and> AF p \<longrightarrow> \<not> inv x p)"
definition B6 where "B6 \<longleftrightarrow> (\<exists>x. \<forall>p. low p \<longrightarrow> \<not> inv x p)"
definition DT where "DT \<longleftrightarrow> (\<forall>p q. T (disj p q) \<longleftrightarrow> T p \<or> T q)"

text \<open>(1)-(4) and (6), with (0a), (0b) of fn. 1, are inconsistent (p. 3).\<close>
theorem bevan_puzzle:
  assumes B0a B0b B1 B2 B3 B4 B6 DT
  shows False
proof -
  obtain x where x: "\<forall>p. low p \<longrightarrow> \<not> inv x p" using \<open>B6\<close> unfolding B6_def by blast
  obtain p where p: "T p" "ungr p" using \<open>B0a\<close> unfolding B0a_def by blast
  obtain q where q: "\<not> T q" "inv x q" using \<open>B0b\<close> unfolding B0b_def by blast
  have td: "T (disj p q)" using \<open>DT\<close> p unfolding DT_def by blast
  have af: "AF p" using \<open>B3\<close> p unfolding B3_def by blast
  have "\<forall>r. PG r (disj p q) \<longrightarrow> AF r" using \<open>B1\<close> p q af unfolding B1_def by blast
  hence "low (disj p q)" using \<open>B4\<close> td unfolding B4_def low_def by blast
  moreover have "inv x (disj p q)" using \<open>B2\<close> q unfolding B2_def by blast
  ultimately show False using x by blast
qed

text \<open>The link (8), three levels of entities, and fn. 2's principle give (6) (p. 3).\<close>
theorem link_gives_6:
  assumes link: "\<forall>x y. EF x y \<longleftrightarrow> (\<exists>p. T p \<and> inv x p \<and> (\<forall>q. T q \<and> inv y q \<longrightarrow> MF p q))"
      and top: "\<forall>p q. T p \<and> T q \<and> AF q \<longrightarrow> \<not> MF p q"
      and three: "EF x y" "EF y z"
  shows B6
proof -
  obtain p where p: "T p" "\<forall>q. T q \<and> inv y q \<longrightarrow> MF p q" using link three(1) by blast
  obtain q where q: "T q" "inv y q" "\<forall>r. T r \<and> inv z r \<longrightarrow> MF q r" using link three(2) by blast
  have "\<not> inv z r" if r: "low r" for r
  proof
    assume z: "inv z r"
    have tr: "T r" using r unfolding low_def by blast
    have m: "MF q r" using q z tr by blast
    hence "\<not> AF r" using top q(1) tr by blast
    hence "AF q" using r m q(1) unfolding low_def by blast
    moreover have "MF p q" using p q by blast
    ultimately show False using top p(1) q(1) by blast
  qed
  thus ?thesis unfolding B6_def by blast
qed

text \<open>OURS. What the repair still owes. Replace (1) by the claim that, when p and the complement
  of q are both ungrounded, only those two help ground p \<or> q. Then (6) forces some entity all
  of whose falsehoods have grounded complements.\<close>
definition B1c where "B1c \<longleftrightarrow> (\<forall>p q. T p \<and> ungr p \<and> \<not> T q \<and> ungr (cmp q)
    \<longrightarrow> (\<forall>r. PG r (disj p q) \<longrightarrow> r = p \<or> r = cmp q))"

theorem repair_debt:
  assumes B0a B1c B2 B3 B4 B6 DT and ct: "\<forall>p. T (cmp p) \<longleftrightarrow> \<not> T p"
  shows "\<exists>x. \<forall>q. \<not> T q \<and> inv x q \<longrightarrow> \<not> ungr (cmp q)"
proof -
  obtain x where x: "\<forall>p. low p \<longrightarrow> \<not> inv x p" using \<open>B6\<close> unfolding B6_def by blast
  obtain p where p: "T p" "ungr p" using \<open>B0a\<close> unfolding B0a_def by blast
  have "\<not> ungr (cmp q)" if q: "\<not> T q" "inv x q" for q
  proof
    assume u: "ungr (cmp q)"
    have td: "T (disj p q)" using \<open>DT\<close> p unfolding DT_def by blast
    have af: "AF p" "AF (cmp q)" using \<open>B3\<close> p u ct q unfolding B3_def by blast+
    have "\<forall>r. PG r (disj p q) \<longrightarrow> r = p \<or> r = cmp q" using \<open>B1c\<close> p q u unfolding B1c_def by blast
    hence "\<forall>r. PG r (disj p q) \<longrightarrow> AF r" using af by blast
    hence "low (disj p q)" using \<open>B4\<close> td unfolding B4_def low_def by blast
    moreover have "inv x (disj p q)" using \<open>B2\<close> q unfolding B2_def by blast
    ultimately show False using x by blast
  qed
  thus ?thesis by blast
qed

end

section \<open>Part 2: Bevan's model\<close>

text \<open>Entities: ungenerated ones U n, and one generated entity S l F for each finite set F
  and label l. With 'l = unit, S () F is Bevan's [F], defined on exactly the finite sets;
  he requires at least those (p. 12). Generation is injective and the induction principle
  holds because this is a datatype.\<close>
datatype 'l ent = U nat | S 'l "'l ent fset"

primrec rk :: "'l ent \<Rightarrow> nat" where
  "rk (U n) = 0"
| "rk (S l F) = Suc (Sup (fset (fimage rk F)))"

lemma rk_mem: "y |\<in>| F \<Longrightarrow> rk y < rk (S l F)"
proof -
  assume "y |\<in>| F"
  hence "rk y \<in> fset (fimage rk F)" by simp
  hence "rk y \<le> Sup (fset (fimage rk F))"
    by (intro cSup_upper) (auto intro: bdd_above_finite)
  thus ?thesis by simp
qed

inductive_set up :: "'l ent set \<Rightarrow> 'l ent set" for X where
  up_in: "x \<in> X \<Longrightarrow> x \<in> up X"
| up_S: "(\<And>y. y |\<in>| F \<Longrightarrow> y \<in> up X) \<Longrightarrow> S l F \<in> up X"

inductive_set down :: "'l ent set \<Rightarrow> 'l ent set" for X where
  down_in: "x \<in> X \<Longrightarrow> x \<in> down X"
| down_S: "S l F \<in> down X \<Longrightarrow> y |\<in>| F \<Longrightarrow> y \<in> down X"

lemma up_S_dest: "S l F \<in> up X \<Longrightarrow> S l F \<notin> X \<Longrightarrow> y |\<in>| F \<Longrightarrow> y \<in> up X"
  by (erule up.cases) auto
lemma up_U_dest: "U n \<in> up X \<Longrightarrow> U n \<in> X"
  by (cases rule: up.cases) auto

lemma up_trans: "x \<in> up X \<Longrightarrow> X \<subseteq> up Y \<Longrightarrow> x \<in> up Y"
  by (induction rule: up.induct) (auto intro: up_S)
lemma down_trans: "x \<in> down X \<Longrightarrow> X \<subseteq> down Y \<Longrightarrow> x \<in> down Y"
proof (induction rule: down.induct)
  case (down_in x) thus ?case by blast
next
  case (down_S l F y)
  show ?case by (rule down.down_S[OF down_S.IH[OF down_S.prems] down_S.hyps(2)])
qed
lemma down_mem: "y |\<in>| F \<Longrightarrow> y \<in> down {S l F}"
  by (rule down_S[OF down_in]) auto

lemma down_rk: "x \<in> down {y} \<Longrightarrow> x = y \<or> rk x < rk y"
proof (induction rule: down.induct)
  case (down_S l F z)
  have "rk z < rk (S l F)" using down_S(2) by (rule rk_mem)
  thus ?case using down_S(3) by auto
qed simp

lemma down_U: "x \<in> down {U n} \<Longrightarrow> x = U n"
  using down_rk by fastforce
lemma down_Sm: "x \<in> down {S l F} \<Longrightarrow> x = S l F \<or> (\<exists>y. y |\<in>| F \<and> x \<in> down {y})"
proof (induction rule: down.induct)
  case (down_S m H z)
  show ?case
  proof (cases "S m H = S l F")
    case True
    hence "z |\<in>| F" using down_S(2) by simp
    thus ?thesis by (auto intro: down.down_in)
  next
    case False
    then obtain y where y: "y |\<in>| F" "S m H \<in> down {y}" using down_S(3) by blast
    have "z \<in> down {y}" by (rule down.down_S[OF y(2) down_S(2)])
    thus ?thesis using y(1) by blast
  qed
qed simp

text \<open>Entity ground, p. 13: determination plus dependence; partial; strict.\<close>
definition eg where "eg X x \<longleftrightarrow> x \<in> up X \<and> X \<subseteq> down {x}"
definition epg where "epg x y \<longleftrightarrow> (\<exists>X. eg (X \<union> {x}) y)"
definition esg where "esg X x \<longleftrightarrow> eg X x \<and> \<not> (\<exists>y\<in>X. epg x y)"

lemma epg_down: "epg x y \<longleftrightarrow> x \<in> down {y}"
proof
  assume "x \<in> down {y}"
  hence "eg ({y} \<union> {x}) y" unfolding eg_def by (auto intro: up_in down_in)
  thus "epg x y" unfolding epg_def by blast
qed (auto simp: epg_def eg_def)

lemma esg_iff: "esg X x \<longleftrightarrow> x \<in> up X \<and> X \<subseteq> down {x} \<and> x \<notin> X"
proof -
  have "y = x" if "y \<in> down {x}" "x \<in> down {y}" for y
    using down_rk[OF that(1)] down_rk[OF that(2)] by auto
  thus ?thesis unfolding esg_def eg_def epg_down by (auto intro: down_in)
qed

lemma esg_S: "esg (fset F) (S l F)"
  unfolding esg_iff
proof (intro conjI)
  show "S l F \<in> up (fset F)" by (rule up_S) (auto intro: up_in)
  show "fset F \<subseteq> down {S l F}" by (rule subsetI) (rule down_mem)
  show "S l F \<notin> fset F" using rk_mem[of "S l F" F l] by auto
qed

text \<open>Propositions: a correspondent and a truth value.\<close>
type_synonym 'l prp = "'l ent \<times> bool"
definition T :: "'l prp \<Rightarrow> bool" where "T p = snd p"
definition G :: "'l prp set \<Rightarrow> 'l prp \<Rightarrow> bool" where
  "G Q p \<longleftrightarrow> T p \<and> (\<forall>q\<in>Q. T q) \<and> esg (fst ` Q) (fst p)"
definition AF :: "'l prp \<Rightarrow> bool" where "AF p \<longleftrightarrow> T p \<and> rk (fst p) = 0"
definition MF :: "'l prp \<Rightarrow> 'l prp \<Rightarrow> bool" where
  "MF p q \<longleftrightarrow> T p \<and> T q \<and> rk (fst p) < rk (fst q)"
definition inv :: "'l ent \<Rightarrow> 'l prp \<Rightarrow> bool" where "inv x p \<longleftrightarrow> epg x (fst p)"
definition cmp :: "'l prp \<Rightarrow> 'l prp" where "cmp p = (fst p, \<not> snd p)"
definition star :: "'l prp \<Rightarrow> 'l prp" where "star p = (if T p then p else cmp p)"

definition opr :: "'l \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> 'l prp list \<Rightarrow> 'l prp" where
  "opr l f ps = (S l (fset_of_list (map fst ps)), f (map snd ps))"
definition conj where "conj l p q = opr l (\<lambda>v. v!0 \<and> v!1) [p, q]"
definition disj where "disj l p q = opr l (\<lambda>v. v!0 \<or> v!1) [p, q]"
definition cond where "cond l p q = opr l (\<lambda>v. v!0 \<longrightarrow> v!1) [p, q]"
definition neg where "neg l p = opr l (\<lambda>v. \<not> v!0) [p]"

lemmas ops = conj_def disj_def cond_def neg_def opr_def

lemma star_simps[simp]: "fst (star p) = fst p" "T (star p)"
  by (auto simp: star_def cmp_def T_def)

text \<open>(15), p. 11, for every elementary operator, whatever its arity and truth function.
  Arity 0 gives a zero-grounded truth.\<close>
theorem m15: "G (star ` set ps) (star (opr l f ps))"
proof -
  have "fst ` star ` set ps = fset (fset_of_list (map fst ps))"
    by (auto simp: fset_of_list.rep_eq image_image)
  thus ?thesis unfolding G_def using esg_S[of "fset_of_list (map fst ps)" l]
    by (auto simp: opr_def simp del: fset_of_list_map)
qed

text \<open>(15) for composed operators (p. 15), when the argument places are exactly the variables
  that occur. Terms are built from variables by elementary operators.\<close>
datatype 'l tm = V nat | Op 'l "bool list \<Rightarrow> bool" "'l tm list"
primrec ev :: "(nat \<Rightarrow> 'l prp) \<Rightarrow> 'l tm \<Rightarrow> 'l prp" where
  "ev e (V n) = e n"
| "ev e (Op l f ts) = opr l f (map (ev e) ts)"
primrec vars :: "'l tm \<Rightarrow> nat set" where
  "vars (V n) = {n}"
| "vars (Op l f ts) = \<Union> (set (map vars ts))"

lemma ev_up: "fst (ev e t) \<in> up (fst ` e ` vars t)"
proof (induction t)
  case (Op l f ts)
  have "fst (ev e s) \<in> up (fst ` e ` vars (Op l f ts))" if "s \<in> set ts" for s
    using Op[OF that] that by (elim up_trans) (auto intro: up_in)
  thus ?case by (auto simp: opr_def fset_of_list_elem intro!: up_S)
qed (auto intro: up_in)

lemma ev_down: "n \<in> vars t \<Longrightarrow> fst (e n) \<in> down {fst (ev e t)}"
proof (induction t)
  case (Op l f ts)
  then obtain s where s: "s \<in> set ts" "n \<in> vars s" by auto
  have "fst (ev e s) \<in> down {fst (ev e (Op l f ts))}"
    using s by (auto simp: opr_def fset_of_list_elem intro!: down_mem)
  thus ?case using Op(1)[OF s] by (elim down_trans) blast
qed (auto intro: down_in)

lemma ev_strict: "n \<in> vars (Op l f ts) \<Longrightarrow> rk (fst (e n)) < rk (fst (ev e (Op l f ts)))"
proof -
  assume "n \<in> vars (Op l f ts)"
  then obtain s where s: "s \<in> set ts" "n \<in> vars s" by auto
  have "rk (fst (ev e s)) < rk (fst (ev e (Op l f ts)))"
    unfolding ev.simps opr_def fst_conv using s by (intro rk_mem) (auto simp: fset_of_list_elem)
  thus ?thesis using down_rk[OF ev_down[OF s(2), of e]] by auto
qed

theorem m15_composed: "G (star ` e ` vars (Op l f ts)) (star (ev e (Op l f ts)))"
proof -
  have i: "fst ` star ` e ` vars (Op l f ts) = fst ` e ` vars (Op l f ts)"
    by (auto simp: image_image)
  have "fst (ev e (Op l f ts)) \<notin> fst ` e ` vars (Op l f ts)"
  proof
    assume "fst (ev e (Op l f ts)) \<in> fst ` e ` vars (Op l f ts)"
    then obtain n where n: "n \<in> vars (Op l f ts)" "fst (e n) = fst (ev e (Op l f ts))"
      by (auto simp del: ev.simps vars.simps)
    show False using ev_strict[OF n(1), of e] n(2) by (simp del: ev.simps)
  qed
  moreover have "fst ` e ` vars (Op l f ts) \<subseteq> down {fst (ev e (Op l f ts))}"
    using ev_down by blast
  ultimately have "esg (fst ` e ` vars (Op l f ts)) (fst (ev e (Op l f ts)))"
    unfolding esg_iff using ev_up[of e "Op l f ts"] by (intro conjI)
  thus ?thesis unfolding G_def i by (auto simp del: ev.simps vars.simps)
qed

text \<open>A composed operator with an idle argument place falsifies (15): (p, q) \<mapsto> \<not>\<not>p.\<close>
theorem m15_idle_argument:
  "\<exists>p q. \<not> G {star p, star q} (star (neg l (neg l p)))"
proof -
  let ?p = "(U 0, True)" and ?q = "(U 1, True)"
  have "U 1 \<notin> down {S l {|S l {|U 0|}|}}"
    by (auto dest!: down_Sm down_U)
  hence "\<not> G {star ?p, star ?q} (star (neg l (neg l ?p)))"
    unfolding G_def esg_iff by (simp add: ops)
  thus ?thesis by blast
qed

subsection \<open>(0a), (0b), (2)-(6), (8) hold; (1) fails\<close>

interpretation M: fund T G AF MF inv "disj l" cmp for l :: 'l .

lemma ungr_U: "M.ungr (U n :: 'l ent, v)"
proof -
  have "\<not> esg X (U n :: 'l ent)" for X
  proof
    assume "esg X (U n)"
    hence "U n \<in> up X" "U n \<notin> X" unfolding esg_iff by blast+
    thus False by (cases rule: up.cases) auto
  qed
  thus ?thesis unfolding M.ungr_def G_def by simp
qed

lemma PG_iff: "M.PG r p \<longleftrightarrow> T r \<and> T p \<and> fst r \<in> down {fst p} \<and> fst r \<noteq> fst p"
proof
  assume "M.PG r p"
  then obtain \<Gamma> where g: "r \<in> \<Gamma>" "G \<Gamma> p" unfolding M.PG_def by blast
  have f: "fst r \<in> fst ` \<Gamma>" using g(1) by (rule imageI)
  have "fst ` \<Gamma> \<subseteq> down {fst p}" "fst p \<notin> fst ` \<Gamma>" "T r" "T p"
    using g unfolding G_def esg_iff by blast+
  thus "T r \<and> T p \<and> fst r \<in> down {fst p} \<and> fst r \<noteq> fst p" using f by (metis subsetD)
next
  assume a: "T r \<and> T p \<and> fst r \<in> down {fst p} \<and> fst r \<noteq> fst p"
  obtain x where x: "fst p = x" by simp
  have "\<exists>l F. x = S l F"
  proof (cases x)
    case (U n)
    have "fst r \<in> down {U n}" "fst r \<noteq> U n" using a x U by simp_all
    thus ?thesis using down_U by blast
  qed blast
  then obtain l F where F: "x = S l F" by blast
  let ?Q = "(\<lambda>y. (y, True)) ` insert (fst r) (fset F)"
  have "x \<in> up (insert (fst r) (fset F))" unfolding F by (rule up_S) (auto intro: up_in)
  moreover have e: "fset F \<subseteq> down {x}" "x \<notin> fset F"
    using esg_S[of F l] unfolding F esg_iff by blast+
  have b: "fst r \<in> down {x}" "fst r \<noteq> x" using a x by simp_all
  have "insert (fst r) (fset F) \<subseteq> down {x}" using b(1) e(1) by (rule insert_subsetI)
  moreover have "x \<notin> insert (fst r) (fset F)" using b(2) e(2) by simp
  ultimately have "esg (insert (fst r) (fset F)) x" unfolding esg_iff by blast
  hence "G ?Q p" using a x unfolding G_def by (simp add: T_def image_image)
  moreover have "r \<in> ?Q" using a by (cases r) (auto simp: T_def)
  ultimately show "M.PG r p" unfolding M.PG_def by (intro exI[of _ ?Q] conjI)
qed

lemma ungr_rk: "T p \<Longrightarrow> M.ungr p \<Longrightarrow> rk (fst p) = 0"
proof (rule ccontr)
  assume t: "T p" and u: "M.ungr p" and n: "rk (fst p) \<noteq> 0"
  then obtain l F where F: "fst p = S l F" by (cases "fst p") auto
  have "G ((\<lambda>y. (y, True)) ` fset F) p"
    using t F esg_S[of F l] unfolding G_def by (simp add: T_def image_image)
  thus False using u unfolding M.ungr_def by blast
qed

theorem m0a: "M.B0a TYPE('l)" unfolding M.B0a_def using ungr_U[of 0 True] by (auto simp: T_def)
theorem m0b: "M.B0b TYPE('l)"
  unfolding M.B0b_def
proof
  fix x :: "'l ent"
  have "\<not> T (x, False) \<and> inv x (x, False)" by (auto simp: T_def inv_def epg_down intro: down_in)
  thus "\<exists>q. \<not> T q \<and> inv x q" by blast
qed
theorem m2: "M.B2 TYPE('l) l"
  unfolding M.B2_def
proof (intro allI impI)
  fix p q :: "'l prp" and x assume "inv x q"
  hence "x \<in> down {fst q}" by (simp add: inv_def epg_down)
  moreover have "fst q \<in> down {fst (disj l p q)}"
    by (auto simp: ops intro!: down_mem)
  ultimately show "inv x (disj l p q)" unfolding inv_def epg_down by (elim down_trans) blast
qed
theorem m3: "M.B3 TYPE('l)" unfolding M.B3_def AF_def using ungr_rk by blast

theorem m4: "M.B4 TYPE('l)"
  unfolding M.B4_def
proof (intro allI impI, elim conjE)
  fix p q :: "'l prp"
  assume tp: "T p" and tq: "T q" and h: "\<forall>r. M.PG r p \<longrightarrow> AF r" and m: "MF q p"
  have "rk (fst p) \<noteq> 0" using m unfolding MF_def by simp
  then obtain l F where F: "fst p = S l F" by (cases "fst p") auto
  have z: "rk y = 0" if y: "y |\<in>| F" for y
  proof -
    have "y \<in> down {S l F}" "y \<noteq> S l F" using esg_S[of F l] y unfolding esg_iff by blast+
    hence "M.PG (y, True) p" unfolding PG_iff using tp F by (simp add: T_def)
    thus ?thesis using h unfolding AF_def by auto
  qed
  have "Sup (fset (fimage rk F)) = 0"
  proof (cases "F = {||}")
    case False
    hence "fset (fimage rk F) = {0}" using z by (auto simp: image_iff)
    thus ?thesis by simp
  qed simp
  hence "rk (fst p) = 1" using F by simp
  thus "AF q" using m tq unfolding MF_def AF_def by simp
qed

definition e1 :: "'l \<Rightarrow> 'l ent" where "e1 l = S l {|U 0|}"
definition e2 :: "'l \<Rightarrow> 'l ent" where "e2 l = S l {|e1 l|}"
lemma rk_e: "rk (e1 l) = 1" "rk (e2 l) = 2" by (simp_all add: e1_def e2_def)

lemma inv_rk: "inv x p \<Longrightarrow> rk x \<le> rk (fst p)"
  unfolding inv_def epg_down using down_rk by fastforce

theorem m5: "M.B5 TYPE('l)" unfolding M.B5_def
  by (rule exI[of _ "e1 (undefined :: 'l)"]) (use inv_rk[of "e1 (undefined :: 'l)"] rk_e(1)[of "undefined :: 'l"] in \<open>force simp: AF_def\<close>)

lemma low_rk: "M.low (p :: 'l prp) \<Longrightarrow> rk (fst p) \<le> 1"
proof (rule ccontr)
  assume l: "M.low p" and "\<not> rk (fst p) \<le> 1"
  hence r: "rk (fst p) > 1" and t: "T p" unfolding M.low_def by auto
  let ?q = "(e1 (undefined :: 'l), True)"
  have "T ?q" "MF ?q p" "\<not> AF ?q" using r t by (simp_all add: MF_def AF_def T_def rk_e)
  moreover have "\<not> AF p" using r unfolding AF_def by simp
  ultimately show False using l unfolding M.low_def by blast
qed

theorem m6: "M.B6 TYPE('l)" unfolding M.B6_def
  by (rule exI[of _ "e2 (undefined :: 'l)"]) (use inv_rk[of "e2 (undefined :: 'l)"] low_rk rk_e(2)[of "undefined :: 'l"] in force)

theorem m8: "rk x < rk y \<longleftrightarrow> (\<exists>p. T p \<and> inv x p \<and> (\<forall>q. T q \<and> inv y q \<longrightarrow> MF p q))"
proof
  assume l: "rk x < rk y"
  have "T (x, True)" "inv x (x, True)" by (auto simp: T_def inv_def epg_down intro: down_in)
  moreover have "\<forall>q. T q \<and> inv y q \<longrightarrow> MF (x, True) q"
    using l inv_rk by (fastforce simp: MF_def T_def)
  ultimately show "\<exists>p. T p \<and> inv x p \<and> (\<forall>q. T q \<and> inv y q \<longrightarrow> MF p q)" by blast
next
  assume "\<exists>p. T p \<and> inv x p \<and> (\<forall>q. T q \<and> inv y q \<longrightarrow> MF p q)"
  then obtain p where p: "inv x p" "\<forall>q. T q \<and> inv y q \<longrightarrow> MF p q" by blast
  have "MF p (y, True)" using p(2) by (auto simp: T_def inv_def epg_down intro: down_in)
  thus "rk x < rk y" using inv_rk[OF p(1)] by (simp add: MF_def)
qed

theorem m1_fails: "\<not> M.B1 TYPE('l) l"
proof
  assume a: "M.B1 TYPE('l) l"
  let ?p = "(U 0, True)" and ?q = "(U 1, False)"
  have "M.PG (U 1, True) (disj l ?p ?q)"
    unfolding PG_iff by (auto simp: ops T_def intro!: down_mem)
  thus False using a ungr_U[of 0 True] unfolding M.B1_def by (fastforce simp: T_def)
qed

text \<open>The remaining hypotheses of bevan_puzzle, link_gives_6 and repair_debt also hold here, so
  link_gives_6 and repair_debt are not vacuous, and bevan_puzzle needs (1).\<close>
theorem mDT: "T (disj l p q) \<longleftrightarrow> T p \<or> T q" by (simp add: ops T_def)
theorem m_cmp: "T (cmp p) \<longleftrightarrow> \<not> T p" "cmp (cmp p) = p" by (simp_all add: cmp_def T_def)
theorem m_top: "AF q \<Longrightarrow> \<not> MF p q" by (simp add: AF_def MF_def)
theorem m1c: "M.B1c TYPE('l) l"
  unfolding M.B1c_def
proof (intro allI impI, elim conjE)
  fix p q r :: "'l prp"
  assume a: "T p" "M.ungr p" "\<not> T q" "M.ungr (cmp q)" and g: "M.PG r (disj l p q)"
  have z: "rk (fst p) = 0" "rk (fst q) = 0"
    using ungr_rk[OF a(1,2)] ungr_rk[of "cmp q"] a(3,4) m_cmp(1)[of q] by (simp_all add: cmp_def)
  have d: "T r" "fst r \<in> down {S l {|fst p, fst q|}}" "fst r \<noteq> S l {|fst p, fst q|}"
    using g unfolding PG_iff by (simp_all add: ops)
  then obtain y where y: "y |\<in>| {|fst p, fst q|}" "fst r \<in> down {y}"
    using down_Sm[OF d(2)] by blast
  have "rk y = 0" using y(1) z by auto
  hence "fst r = y" using down_rk[OF y(2)] by auto
  hence "fst r = fst p \<or> fst r = fst q" using y(1) by auto
  thus "r = p \<or> r = cmp q" using a(1,3) d(1) by (auto simp: T_def cmp_def prod_eq_iff)
qed

subsection \<open>Structural principles\<close>

theorem m_irr: "G \<Gamma> c \<Longrightarrow> c \<notin> \<Gamma>" unfolding G_def esg_iff by blast
theorem m_trans: "M.PG p q \<Longrightarrow> M.PG q r \<Longrightarrow> M.PG p r"
  unfolding PG_iff using down_trans[of "fst p" "{fst q}" "{fst r}"] down_rk[of "fst p" "fst q"]
    down_rk[of "fst q" "fst r"] by auto
theorem m_amalg: "F \<noteq> {} \<Longrightarrow> (\<And>\<Gamma>. \<Gamma> \<in> F \<Longrightarrow> G \<Gamma> p) \<Longrightarrow> G (\<Union>F) p"
proof -
  assume ne: "F \<noteq> {}" and g: "\<And>\<Gamma>. \<Gamma> \<in> F \<Longrightarrow> G \<Gamma> p"
  obtain D where D: "D \<in> F" using ne by blast
  have "fst p \<in> up (fst ` D)" using g[OF D] unfolding G_def esg_iff by blast
  hence "fst p \<in> up (fst ` \<Union>F)" by (rule up_trans) (use D in \<open>auto intro: up_in\<close>)
  thus ?thesis using g D unfolding G_def esg_iff by blast
qed

subsection \<open>Which logical rules the model keeps and loses\<close>

theorem m_conj: "T p \<Longrightarrow> T q \<Longrightarrow> G {p, q} (conj l p q)"
  using m15[of "[p, q]" l "\<lambda>v. v!0 \<and> v!1"] by (simp add: conj_def star_def opr_def T_def)
theorem m_disj_both: "T p \<Longrightarrow> T q \<Longrightarrow> G {p, q} (disj l p q)"
  using m15[of "[p, q]" l "\<lambda>v. v!0 \<or> v!1"] by (simp add: disj_def star_def opr_def T_def)
theorem m_disj_part: "T p \<Longrightarrow> M.PG p (disj l p q)" "T q \<Longrightarrow> M.PG q (disj l p q)"
proof -
  have s: "star x = x" if "T x" for x :: "'l prp" using that by (simp add: star_def)
  have g: "G {star p, star q} (star (disj l p q))"
    using m15[of "[p, q]" l "\<lambda>v. v!0 \<or> v!1"] by (simp add: disj_def)
  show "T p \<Longrightarrow> M.PG p (disj l p q)" "T q \<Longrightarrow> M.PG q (disj l p q)"
    using g s[of p] s[of q] s[of "disj l p q"] unfolding M.PG_def
    by (auto simp: ops T_def)
qed
theorem m_neg_dn: "T p \<Longrightarrow> G {p} (neg l (neg l p))"
  using m15_composed[of "\<lambda>_. p" l "\<lambda>v. \<not> v!0" "[Op l (\<lambda>v. \<not> v!0) [V 0]]"]
  by (simp add: neg_def star_def opr_def T_def)

text \<open>DISJ.ONE fails for two distinct ungenerated propositions, whether q is false or true:
  p alone does not fully ground p \<or> q.\<close>
theorem m_disj_one_fails: "\<not> G {(U 0, True)} (disj (l :: 'l) (U 0, True) (U 1, v))"
proof
  assume "G {(U 0, True)} (disj l (U 0, True) (U 1, v))"
  hence "S l {|U 0, U 1|} \<in> up {U 0}" unfolding G_def esg_iff by (simp add: ops)
  hence "U 1 \<in> up {U 0 :: 'l ent}" by (rule up_S_dest) simp_all
  hence "U 1 \<in> {U 0 :: 'l ent}" by (rule up_U_dest)
  thus False by simp
qed

text \<open>NEG.DM fails even in its partial form: \<not>p does not help ground \<not>(p \<and> q),
  and \<not>p does not help ground \<not>(p \<or> q).\<close>
theorem m_neg_dm_fails:
  fixes l n :: 'l
  shows "\<not> M.PG (neg n (U 0, False)) (neg n (conj l (U 0, False) (U 1, True)))"
  "\<not> M.PG (neg n (U 0, False)) (neg n (disj l (U 0, False) (U 1, False)))"
proof -
  have "S n {|U 0|} \<notin> down {S n {|S l {|U 0, U 1|}|}}"
  proof
    assume "S n {|U 0|} \<in> down {S n {|S l {|U 0, U 1|}|}}"
    hence "S n {|U 0|} = S l {|U 0, U 1 :: 'l ent|}" by (auto dest!: down_Sm down_U)
    hence "U 1 |\<in>| {|U 0 :: 'l ent|}" by auto
    thus False by simp
  qed
  thus "\<not> M.PG (neg n (U 0, False)) (neg n (conj l (U 0, False) (U 1, True)))"
    "\<not> M.PG (neg n (U 0, False)) (neg n (disj l (U 0, False) (U 1, False)))"
    unfolding PG_iff by (simp_all add: ops)
qed

subsection \<open>Identities in Bevan's own model (one label)\<close>

text \<open>Whenever p and q have the same truth value, their conjunction IS their disjunction.
  When both are true, it is also their material conditional.\<close>
theorem bevan_conj_is_disj:
  fixes p q :: "unit prp" shows "T p = T q \<Longrightarrow> conj () p q = disj () p q"
  by (simp add: ops T_def)
theorem bevan_cond_is_conj:
  fixes p q :: "unit prp" shows "T p \<Longrightarrow> T q \<Longrightarrow> cond () p q = conj () p q"
  by (simp add: ops T_def)

text \<open>OURS. With a separate label for each connective the identities go, and every theorem of
  Part 2 above still holds, since each was proved for an arbitrary label type.\<close>
theorem labelled_distinct:
  "l \<noteq> m \<Longrightarrow> conj l p q \<noteq> disj m p' q'" "l \<noteq> m \<Longrightarrow> cond l p q \<noteq> conj m p' q'"
  by (simp_all add: ops)

end
