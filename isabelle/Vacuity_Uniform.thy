theory Vacuity_Uniform
  imports Vacuity_Antisymmetry
begin

text \<open>
  Woods's vacuity with uniform substitution (finding F27, the reviewer's Judgment 2; a
  robustness check of Vacuity_Antisymmetry).

  Woods 2018 p. 640: "let \<gamma> A/B be the result of uniformly substituting the proposition B
  for A in the grounds of \<gamma>. Suppose \<gamma> is A, A \<or> C < G. \<gamma> A/B is then B, B \<or> C < G."
  Vacuity_Antisymmetry replaces A as a member of the grounds only (from A, A \<or> C it
  yields B, A \<or> C). The reviewer decided on 2026-12-05 to keep substitution by membership
  for the paper and to label its scope, and left open whether the package is jointly
  satisfiable under uniform substitution. This theory settles what can be settled in the
  lean signature.

  What is done.
  Part 1. A substitution operation sb is added to the signature as a parameter (sb x b y:
    the result of putting b for x in y), with the one assumption sb x b x = b. Uniform
    vacuity (uvac, upvac) and the principles UPSI, UANTI_ONE, UANTI_BOTH are the
    definitions of Vacuity_Antisymmetry with the image of the grounds under sb in the
    place of "insert b (\<Gamma> - {x})".
  Part 2. Agreement: the two definitions coincide on a grounding fact when no other member
    of the grounds is changed by the substitution.
  Part 3. What carries over: the direction from E \<and> q to E (also in the "for all \<Delta>"
    form, with embedded occurrences), the second circle and the collapse, given that
    substituting for E \<and> q leaves E alone. The Cut theorem carries over for the displayed
    grounds E, q when q is left alone by substitution for E.
  Part 4. The reviewer's test (2026-12-05) for E embedded in q, machine-checked: with a
    necessity operator and a conditional, q = (\<box>E \<rightarrow> r), and B true at a world w that sees a
    world where B is false, and r false at w: E does not occur vacuously in
    E, q < E \<and> q on the uniform reading, by factivity alone. Cut does not repair it.
  Part 5. Model LU (Cut): formulas with conjunction, negation and necessity; the rules,
    Cut, UPSI and UANTI_ONE with contingent truths. In LU the reviewer's instance is
    vacuous by membership and not vacuous uniformly, and for q without E inside, E is
    uniformly vacuous in every total ground of E \<and> q.
  Part 6. Model LW (no Cut): as LQ, under uniform substitution.
  Part 7. Where propositions have no constituents (models LR and LT) the only substitution
    is replacement of the proposition itself, and the uniform notions are the membership
    notions.

  READINGS CHOSEN, flagged.
  (i) Only occurrences that include an occurrence as a member are considered (x \<in> \<Gamma>).
      Woods also counts a proposition as occurring in the grounds when it is only embedded
      in a member (p. 640). The restricted antisymmetries only ask about partial grounds,
      which are members.
  (ii) Substitution is one pass: occurrences of x inside the substituted b are not
      replaced again. Woods's fn. 29 (p. 640) leaves simultaneous substitution open.
  (iii) In the models negations and necessity formulas have no grounds: the package has
      no rules for them.

  Nothing here is an axiom.
\<close>

section \<open>Part 1. Uniform substitution over the lean signature\<close>

locale vsub = vlean V a cj E Gr
  for V :: "'w \<Rightarrow> 'p \<Rightarrow> bool" and a :: 'w and cj :: "'p \<Rightarrow> 'p \<Rightarrow> 'p" and E :: 'p
    and Gr :: "'w \<Rightarrow> 'p set \<Rightarrow> 'p \<Rightarrow> bool" +
  fixes sb :: "'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'p"
  assumes sb_self: "sb x b x = b"
begin

text \<open>Woods's vacuity (p. 640) for one grounding fact \<Gamma> < c, with uniform substitution in
  the grounds; the conclusion is held fixed (p. 641).\<close>
definition uvac :: "'p set \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "uvac \<Gamma> x c \<longleftrightarrow> x \<in> \<Gamma>
     \<and> (\<forall>b w. (\<forall>y\<in>sb x b ` \<Gamma>. V w y) \<longrightarrow> Gr w (sb x b ` \<Gamma>) c)"
definition upvac :: "'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "upvac x c \<longleftrightarrow> (\<forall>\<Gamma>. Gr a \<Gamma> c \<and> x \<in> \<Gamma> \<longrightarrow> uvac \<Gamma> x c)"
definition UPSI :: bool where "UPSI \<longleftrightarrow> (\<forall>c. upvac c c)"
definition UANTI_ONE :: bool where
  "UANTI_ONE \<longleftrightarrow> (\<forall>p c. PGr p c \<and> PGr c p \<longrightarrow> p = c \<or> upvac p c \<or> upvac c p)"
definition UANTI_BOTH :: bool where
  "UANTI_BOTH \<longleftrightarrow> (\<forall>p c. PGr p c \<and> PGr c p \<longrightarrow> p = c \<or> (upvac p c \<and> upvac c p))"

text \<open>INERT: substituting for a conjunction E \<and> q other than E leaves E alone. It holds
  wherever E \<and> q is not a constituent of E.\<close>
definition INERT :: bool where
  "INERT \<longleftrightarrow> (\<forall>q b. cj E q \<noteq> E \<longrightarrow> sb (cj E q) b E = E)"

lemma ureadings_order: "mANTI \<Longrightarrow> UANTI_BOTH" "UANTI_BOTH \<Longrightarrow> UANTI_ONE"
  unfolding mANTI_def UANTI_BOTH_def UANTI_ONE_def by blast+

section \<open>Part 2. Agreement of the two definitions\<close>

lemma sb_image:
  assumes "x \<in> \<Gamma>" "\<forall>y\<in>\<Gamma> - {x}. sb x b y = y"
  shows "sb x b ` \<Gamma> = insert b (\<Gamma> - {x})"
proof (rule set_eqI)
  fix z
  show "z \<in> sb x b ` \<Gamma> \<longleftrightarrow> z \<in> insert b (\<Gamma> - {x})"
  proof
    assume "z \<in> sb x b ` \<Gamma>"
    then obtain y where y: "y \<in> \<Gamma>" "z = sb x b y" by blast
    show "z \<in> insert b (\<Gamma> - {x})"
    proof (cases "y = x")
      case True thus ?thesis using y(2) sb_self by simp
    next
      case False
      hence "sb x b y = y" using assms(2) y(1) by blast
      thus ?thesis using y False by simp
    qed
  next
    assume "z \<in> insert b (\<Gamma> - {x})"
    hence "z = b \<or> z \<in> \<Gamma> - {x}" by blast
    thus "z \<in> sb x b ` \<Gamma>"
    proof
      assume "z = b"
      hence "z = sb x b x" using sb_self by simp
      thus ?thesis using assms(1) by (rule image_eqI)
    next
      assume h: "z \<in> \<Gamma> - {x}"
      hence "sb x b z = z" using assms(2) by blast
      hence e: "z = sb x b z" by simp
      have "z \<in> \<Gamma>" using h by blast
      thus ?thesis using e by (rule image_eqI[rotated])
    qed
  qed
qed

text \<open>The two notions coincide on \<Gamma> < c when substitution for x changes no other member
  of \<Gamma>: in particular when x is not a constituent of another member.\<close>
lemma agree:
  assumes "x \<in> \<Gamma>" "\<forall>b. \<forall>y\<in>\<Gamma> - {x}. sb x b y = y"
  shows "uvac \<Gamma> x c \<longleftrightarrow> vac \<Gamma> x c"
proof -
  have "sb x b ` \<Gamma> = insert b (\<Gamma> - {x})" for b using sb_image[OF assms(1)] assms(2) by blast
  thus ?thesis unfolding uvac_def vac_def by simp
qed

text \<open>Where substitution only ever replaces the proposition itself (no constituents), the
  uniform notions are the membership notions.\<close>
lemma trivial_agree:
  assumes "\<forall>x b y. y \<noteq> x \<longrightarrow> sb x b y = y"
  shows "uvac \<Gamma> x c \<longleftrightarrow> vac \<Gamma> x c"
proof (cases "x \<in> \<Gamma>")
  case True
  have "\<forall>b. \<forall>y\<in>\<Gamma> - {x}. sb x b y = y" using assms by blast
  thus ?thesis using agree[OF True] by blast
next
  case False thus ?thesis unfolding uvac_def vac_def by blast
qed

lemma trivial_principles:
  assumes "\<forall>x b y. y \<noteq> x \<longrightarrow> sb x b y = y"
  shows "UPSI \<longleftrightarrow> PSI" "UANTI_ONE \<longleftrightarrow> ANTI_ONE" "UANTI_BOTH \<longleftrightarrow> ANTI_BOTH"
proof -
  have p: "upvac x c \<longleftrightarrow> pvac x c" for x c
    unfolding upvac_def pvac_def using trivial_agree[OF assms] by blast
  show "UPSI \<longleftrightarrow> PSI" unfolding UPSI_def PSI_def using p by blast
  show "UANTI_ONE \<longleftrightarrow> ANTI_ONE" unfolding UANTI_ONE_def ANTI_ONE_def using p by simp
  show "UANTI_BOTH \<longleftrightarrow> ANTI_BOTH" unfolding UANTI_BOTH_def ANTI_BOTH_def using p by simp
qed

section \<open>Part 3. What carries over to the uniform reading\<close>

text \<open>The direction from E \<and> q to E, for the grounding fact E \<and> q < E: the ground is a
  singleton, so nothing else can embed the substituted proposition.\<close>
theorem udown_vac:
  assumes "mEX"
  shows "uvac {cj E q} (cj E q) E"
  using assms unfolding uvac_def mEX_def by (simp add: sb_self)

text \<open>The same for every total ground of E, embedded occurrences included: whatever the
  substitution does to the other members, the modified grounds are a non-empty set of
  truths, and those ground E by the existential rule and amalgamation.\<close>
theorem udown_pvac:
  assumes "mEX" "mAMALG"
  shows "upvac x E"
proof -
  have core: "Gr w (sb x b ` \<Gamma>) E" if m: "x \<in> \<Gamma>" and tr: "\<forall>y\<in>sb x b ` \<Gamma>. V w y" for \<Gamma> b w
  proof -
    define M where "M = sb x b ` \<Gamma>"
    define F where "F = (\<lambda>y. {y}) ` M"
    have ne: "F \<noteq> {}" unfolding F_def M_def using m by blast
    have ex: "Gr w S E" if sf: "S \<in> F" for S
    proof -
      obtain y where y: "y \<in> M" "S = {y}" using sf unfolding F_def by auto
      have "V w y" using tr y(1) unfolding M_def by blast
      thus ?thesis using assms(1) y(2) unfolding mEX_def by simp
    qed
    have am: "F \<noteq> {} \<and> (\<forall>\<Gamma>\<in>F. Gr w \<Gamma> E) \<longrightarrow> Gr w (\<Union>F) E"
      using assms(2) unfolding mAMALG_def by simp
    have "Gr w (\<Union>F) E" using am ne ex by simp
    moreover have "\<Union>F = M" unfolding F_def by auto
    ultimately show ?thesis unfolding M_def by simp
  qed
  show ?thesis unfolding upvac_def uvac_def
  proof (intro allI impI conjI)
    fix \<Gamma> assume "Gr a \<Gamma> E \<and> x \<in> \<Gamma>" thus "x \<in> \<Gamma>" by simp
  next
    fix \<Gamma> b w assume "Gr a \<Gamma> E \<and> x \<in> \<Gamma>" "\<forall>y\<in>sb x b ` \<Gamma>. V w y"
    thus "Gr w (sb x b ` \<Gamma>) E" using core by blast
  qed
qed

text \<open>The Cut theorem for the displayed grounds E, q, when substitution for E leaves q
  alone. This is agreement on one grounding fact only: other total grounds of E \<and> q can
  have E inside another member (for instance E, E \<and> s, q), and for those nothing is
  claimed here.\<close>
theorem uup_vac_cut:
  assumes "mEX" "mCONJ" "mCUT" "mCL" and free: "\<forall>b. sb E b q = q"
  shows "uvac {E, q} E (cj E q)"
proof -
  have m: "E \<in> {E, q}" by simp
  have "\<forall>b. \<forall>y\<in>{E, q} - {E}. sb E b y = y" using free by blast
  thus ?thesis using agree[OF m] up_vac_cut[OF assms(1-4)] by blast
qed

text \<open>The second circle. In E, A < E \<and> A with A = E \<and> q, the substituted A is not inside
  the other ground E, so the decisive substitution is the same on both readings. One
  failed substitution in one total ground defeats the "for all \<Delta>" condition.\<close>
theorem usecond_circle:
  assumes "mFACT" "mCONJ" "mEX" "mCL" "mTRANS" and q: "V a q"
      and inert: "\<forall>b. sb (cj E q) b E = E" and ex: "\<exists>w. \<not> V w q"
  shows "\<not> uvac {E, cj E q} (cj E q) (cj E (cj E q))"
    and "\<not> upvac (cj E q) (cj E (cj E q))"
proof -
  let ?A = "cj E q"
  let ?C = "cj E ?A"
  have m: "?A \<in> {E, ?A}" by simp
  have "\<forall>b. \<forall>y\<in>{E, ?A} - {?A}. sb ?A b y = y" using inert by blast
  hence ag: "uvac {E, ?A} ?A ?C \<longleftrightarrow> vac {E, ?A} ?A ?C" using agree[OF m] by blast
  show nv: "\<not> uvac {E, ?A} ?A ?C" using ag second_circle(3)[OF assms(1-5) q ex] by blast
  have TE: "V a E" using assms(4) unfolding mCL_def by blast
  have TA: "V a ?A" using assms(4) TE q unfolding mCL_def by blast
  have g: "Gr a {E, ?A} ?C" using assms(2) TE TA unfolding mCONJ_def by blast
  show "\<not> upvac ?A ?C" using nv g m unfolding upvac_def by blast
qed

theorem uboth_identifies:
  assumes "mFACT" "mCONJ" "mEX" "mCL" "mTRANS" "UANTI_BOTH"
      and q: "V a q" and nq: "\<not> V w q" and inert: "\<forall>b. sb (cj E q) b E = E"
  shows "cj E q = cj E (cj E q)"
proof -
  have ex: "\<exists>w. \<not> V w q" using nq by blast
  note sc = second_circle(1,2)[OF assms(1-5) q]
  have "\<not> upvac (cj E q) (cj E (cj E q))" using usecond_circle(2)[OF assms(1-5) q inert ex] .
  thus ?thesis using assms(6) sc unfolding UANTI_BOTH_def by blast
qed

text \<open>The collapse on the uniform reading: UANTI_BOTH, UPSI, the two rules and
  transitivity of partial ground leave no contingent truth. No Cut.\<close>
theorem uboth_psi_collapse:
  assumes "mFACT" "mCONJ" "mEX" "mCL" "mTRANS" "UANTI_BOTH" "UPSI" "INERT"
  shows "\<not> CONTINGENT"
proof
  assume "CONTINGENT"
  then obtain q w where q: "V a q" and nq: "\<not> V w q" unfolding CONTINGENT_def by blast
  let ?A = "cj E q"
  let ?C = "cj E ?A"
  have "V w E" using assms(4) unfolding mCL_def by blast
  moreover have "\<not> V w ?A" using assms(4) nq unfolding mCL_def by blast
  ultimately have "?A \<noteq> E" by metis
  hence i: "\<forall>b. sb ?A b E = E" using assms(8) unfolding INERT_def by blast
  have ex: "\<exists>w. \<not> V w q" using nq by blast
  have nv: "\<not> uvac {E, ?A} ?A ?C" using usecond_circle(1)[OF assms(1-5) q i ex] .
  have TE: "V a E" using assms(4) unfolding mCL_def by blast
  have TA: "V a ?A" using assms(4) TE q unfolding mCL_def by blast
  have g: "Gr a {E, ?A} ?C" using assms(2) TE TA unfolding mCONJ_def by blast
  have eq: "?A = ?C" using uboth_identifies[OF assms(1-6) q nq i] .
  have g': "Gr a {E, ?A} ?A" using g eq by simp
  have m: "?A \<in> {E, ?A}" by simp
  have "uvac {E, ?A} ?A ?A" using assms(7) g' m unfolding UPSI_def upvac_def by blast
  hence "uvac {E, ?A} ?A ?C" using eq by simp
  thus False using nv by blast
qed

section \<open>Part 4. E embedded in q: uniform vacuity fails by factivity, whatever Cut does\<close>

text \<open>
  The reviewer's test (2026-12-05). Let the language have a necessity operator bx over an
  accessibility relation R and a conditional im. Let q be (bx E) \<rightarrow> r. Put b for E
  uniformly in the grounds E, q: the result is b, (bx b) \<rightarrow> r. At a world w where b is
  true, r is false, and from which a world is accessible where b is false, the modified
  grounds are true: bx b is false at w. But the conclusion E \<and> q is false at w: bx E is
  true (E is true everywhere) and r is false. By factivity the modified grounds do not
  ground the conclusion at w. The reviewer's instance has b = not-r and two mutually
  accessible worlds.
\<close>
theorem embedded_defeats:
  fixes R :: "'w \<Rightarrow> 'w \<Rightarrow> bool" and bx :: "'p \<Rightarrow> 'p" and im :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
  assumes "mFACT" "mCL"
    and box: "\<forall>w p. V w (bx p) \<longleftrightarrow> (\<forall>v. R w v \<longrightarrow> V v p)"
    and imp: "\<forall>w p r. V w (im p r) \<longleftrightarrow> (V w p \<longrightarrow> V w r)"
    and hom: "sb E b (im (bx E) r) = im (bx b) r"
    and bw: "V w b" and acc: "R w v" and bv: "\<not> V v b" and nr: "\<not> V w r"
  shows "\<not> uvac {E, im (bx E) r} E (cj E (im (bx E) r))"
proof
  let ?q = "im (bx E) r"
  assume u: "uvac {E, ?q} E (cj E ?q)"
  have img: "sb E b ` {E, ?q} = {b, im (bx b) r}" using sb_self hom by simp
  have "\<not> V w (bx b)" using box acc bv by blast
  hence "V w (im (bx b) r)" using imp by blast
  hence "\<forall>y\<in>sb E b ` {E, ?q}. V w y" using img bw by simp
  hence "Gr w (sb E b ` {E, ?q}) (cj E ?q)" using u unfolding uvac_def by blast
  hence "V w (cj E ?q)" using assms(1) unfolding mFACT_def by blast
  hence "V w ?q" using assms(2) unfolding mCL_def by blast
  moreover have "V w (bx E)" using box assms(2) unfolding mCL_def by blast
  ultimately have "V w r" using imp by blast
  thus False using nr by blast
qed

end

section \<open>Part 5. Model LU: Cut, uniform substitution, UPSI and UANTI_ONE with contingent truths\<close>

text \<open>
  Formulas from atoms and E by a free conjunction, negation and necessity. A world is a
  set of atoms, every world sees every world, the actual world has all atoms. Full ground
  as in model LP: the total grounds of E are the finite non-empty sets of truths; a
  total ground of a conjunction is a union of two sets, each the conjunct itself or a
  total ground of it; atoms, negations and necessity formulas have no grounds.
\<close>

datatype uf = UAt nat | UE | UCj uf uf | UNg uf | UBx uf

primrec Vu :: "nat set \<Rightarrow> uf \<Rightarrow> bool" where
  "Vu w (UAt n) = (n \<in> w)"
| "Vu w UE = True"
| "Vu w (UCj x y) = (Vu w x \<and> Vu w y)"
| "Vu w (UNg x) = (\<not> Vu w x)"
| "Vu w (UBx x) = (\<forall>v. Vu v x)"

text \<open>Proper constituents.\<close>
primrec upsub :: "uf \<Rightarrow> uf set" where
  "upsub (UAt n) = {}"
| "upsub UE = {}"
| "upsub (UCj x y) = insert x (insert y (upsub x \<union> upsub y))"
| "upsub (UNg x) = insert x (upsub x)"
| "upsub (UBx x) = insert x (upsub x)"

text \<open>Uniform substitution of b for x, one pass, at every depth.\<close>
primrec sbu :: "uf \<Rightarrow> uf \<Rightarrow> uf \<Rightarrow> uf" where
  "sbu x b (UAt n) = (if UAt n = x then b else UAt n)"
| "sbu x b UE = (if UE = x then b else UE)"
| "sbu x b (UCj y z) = (if UCj y z = x then b else UCj (sbu x b y) (sbu x b z))"
| "sbu x b (UNg y) = (if UNg y = x then b else UNg (sbu x b y))"
| "sbu x b (UBx y) = (if UBx y = x then b else UBx (sbu x b y))"

lemma sbu_self: "sbu x b x = b" by (cases x) simp_all

lemma upsub_size: "x \<in> upsub c \<Longrightarrow> size x < size c"
  by (induction c) auto

lemma sbu_id: "x \<notin> upsub y \<Longrightarrow> x \<noteq> y \<Longrightarrow> sbu x b y = y"
  by (induction y) auto

lemma not_upsub_self: "c \<notin> upsub c" using upsub_size by blast
lemma not_upsub_both: "\<not> (p \<in> upsub c \<and> c \<in> upsub p)"
proof
  assume h: "p \<in> upsub c \<and> c \<in> upsub p"
  have "size p < size c" using h upsub_size by blast
  moreover have "size c < size p" using h upsub_size by blast
  ultimately show False by simp
qed

primrec FU :: "nat set \<Rightarrow> uf \<Rightarrow> uf set set" where
  "FU w (UAt n) = {}"
| "FU w UE = {\<Gamma>. finite \<Gamma> \<and> \<Gamma> \<noteq> {} \<and> (\<forall>y\<in>\<Gamma>. Vu w y)}"
| "FU w (UCj x y) = {\<Gamma>. Vu w x \<and> Vu w y
      \<and> (\<exists>\<Gamma>1 \<Gamma>2. \<Gamma> = \<Gamma>1 \<union> \<Gamma>2 \<and> (\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FU w x) \<and> (\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FU w y))}"
| "FU w (UNg x) = {}"
| "FU w (UBx x) = {}"

definition GU :: "nat set \<Rightarrow> uf set \<Rightarrow> uf \<Rightarrow> bool" where "GU w \<Gamma> c \<longleftrightarrow> \<Gamma> \<in> FU w c"

lemma FU_fact: "\<Gamma> \<in> FU w c \<Longrightarrow> Vu w c \<and> (\<forall>y\<in>\<Gamma>. Vu w y) \<and> \<Gamma> \<noteq> {} \<and> finite \<Gamma>"
proof (induction c arbitrary: \<Gamma>)
  case (UCj x y)
  obtain \<Gamma>1 \<Gamma>2 where *: "Vu w x" "Vu w y" "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FU w x" "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FU w y"
    using UCj.prems by auto
  have 1: "(\<forall>z\<in>\<Gamma>1. Vu w z) \<and> \<Gamma>1 \<noteq> {} \<and> finite \<Gamma>1" using *(1,4) UCj.IH(1) by auto
  have 2: "(\<forall>z\<in>\<Gamma>2. Vu w z) \<and> \<Gamma>2 \<noteq> {} \<and> finite \<Gamma>2" using *(2,5) UCj.IH(2) by auto
  show ?case using * 1 2 by auto
qed auto

lemma FU_CjI:
  assumes "Vu w x" "Vu w y" "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FU w x" "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FU w y"
  shows "\<Gamma>1 \<union> \<Gamma>2 \<in> FU w (UCj x y)"
proof -
  have "\<exists>\<Delta>1 \<Delta>2. \<Gamma>1 \<union> \<Gamma>2 = \<Delta>1 \<union> \<Delta>2 \<and> (\<Delta>1 = {x} \<or> \<Delta>1 \<in> FU w x) \<and> (\<Delta>2 = {y} \<or> \<Delta>2 \<in> FU w y)"
  proof (rule exI[of _ \<Gamma>1], rule exI[of _ \<Gamma>2])
    show "\<Gamma>1 \<union> \<Gamma>2 = \<Gamma>1 \<union> \<Gamma>2 \<and> (\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FU w x) \<and> (\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FU w y)"
      using assms(3,4) by simp
  qed
  thus ?thesis using assms(1,2) by simp
qed

text \<open>Grounding facts hold wherever their grounds are true.\<close>
lemma FU_int: "\<Gamma> \<in> FU v c \<Longrightarrow> \<forall>y\<in>\<Gamma>. Vu w y \<Longrightarrow> \<Gamma> \<in> FU w c"
proof (induction c arbitrary: \<Gamma>)
  case (UCj x y)
  obtain \<Gamma>1 \<Gamma>2 where *: "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FU v x" "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FU v y"
    using UCj.prems(1) by auto
  have t1: "\<forall>z\<in>\<Gamma>1. Vu w z" and t2: "\<forall>z\<in>\<Gamma>2. Vu w z" using UCj.prems(2) *(1) by auto
  have 1: "\<Gamma>1 = {x} \<or> \<Gamma>1 \<in> FU w x" using *(2) UCj.IH(1) t1 by blast
  have 2: "\<Gamma>2 = {y} \<or> \<Gamma>2 \<in> FU w y" using *(3) UCj.IH(2) t2 by blast
  have vx: "Vu w x" using 1 t1 FU_fact by blast
  have vy: "Vu w y" using 2 t2 FU_fact by blast
  have "\<Gamma>1 \<union> \<Gamma>2 \<in> FU w (UCj x y)" using FU_CjI[OF vx vy 1 2] .
  thus ?case using *(1) by simp
qed auto

lemma FU_cut: "\<Gamma> \<in> FU w c \<Longrightarrow> x \<in> \<Gamma> \<Longrightarrow> H \<in> FU w x \<Longrightarrow> (\<Gamma> - {x}) \<union> H \<in> FU w c"
proof (induction c arbitrary: \<Gamma>)
  case (UAt n) thus ?case by simp
next
  case UE
  have "finite H \<and> H \<noteq> {} \<and> (\<forall>y\<in>H. Vu w y)" using FU_fact[OF UE.prems(3)] by blast
  thus ?case using UE.prems(1) by auto
next
  case (UCj c1 c2)
  obtain \<Gamma>1 \<Gamma>2 where *: "Vu w c1" "Vu w c2" "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {c1} \<or> \<Gamma>1 \<in> FU w c1" "\<Gamma>2 = {c2} \<or> \<Gamma>2 \<in> FU w c2"
    using UCj.prems(1) by auto
  define \<Delta>1 where "\<Delta>1 = (if x \<in> \<Gamma>1 then (\<Gamma>1 - {x}) \<union> H else \<Gamma>1)"
  define \<Delta>2 where "\<Delta>2 = (if x \<in> \<Gamma>2 then (\<Gamma>2 - {x}) \<union> H else \<Gamma>2)"
  have d1: "\<Delta>1 = {c1} \<or> \<Delta>1 \<in> FU w c1"
  proof (cases "x \<in> \<Gamma>1")
    case True
    show ?thesis
    proof (cases "\<Gamma>1 = {c1}")
      case True
      hence "x = c1" using \<open>x \<in> \<Gamma>1\<close> by simp
      hence "\<Delta>1 = H" using True by (simp add: \<Delta>1_def)
      thus ?thesis using UCj.prems(3) \<open>x = c1\<close> by simp
    next
      case False
      hence "\<Gamma>1 \<in> FU w c1" using *(4) by blast
      hence "(\<Gamma>1 - {x}) \<union> H \<in> FU w c1" using UCj.IH(1) True UCj.prems(3) by blast
      thus ?thesis using True by (simp add: \<Delta>1_def)
    qed
  next
    case False thus ?thesis using *(4) by (simp add: \<Delta>1_def)
  qed
  have d2: "\<Delta>2 = {c2} \<or> \<Delta>2 \<in> FU w c2"
  proof (cases "x \<in> \<Gamma>2")
    case True
    show ?thesis
    proof (cases "\<Gamma>2 = {c2}")
      case True
      hence "x = c2" using \<open>x \<in> \<Gamma>2\<close> by simp
      hence "\<Delta>2 = H" using True by (simp add: \<Delta>2_def)
      thus ?thesis using UCj.prems(3) \<open>x = c2\<close> by simp
    next
      case False
      hence "\<Gamma>2 \<in> FU w c2" using *(5) by blast
      hence "(\<Gamma>2 - {x}) \<union> H \<in> FU w c2" using UCj.IH(2) True UCj.prems(3) by blast
      thus ?thesis using True by (simp add: \<Delta>2_def)
    qed
  next
    case False thus ?thesis using *(5) by (simp add: \<Delta>2_def)
  qed
  have e: "(\<Gamma> - {x}) \<union> H = \<Delta>1 \<union> \<Delta>2" using UCj.prems(2) *(3) by (auto simp: \<Delta>1_def \<Delta>2_def)
  have "\<Delta>1 \<union> \<Delta>2 \<in> FU w (UCj c1 c2)" using FU_CjI[OF *(1,2) d1 d2] .
  thus ?case using e by simp
next
  case (UNg c) thus ?case by simp
next
  case (UBx c) thus ?case by simp
qed

text \<open>Uniform replaceability: if x is not a proper constituent of c, then the image of a
  total ground of c under substitution for x is a total ground of c wherever it is true.
  Members that the conjunction clause requires are constituents of c and are left alone;
  the other members sit in grounds of E, where any truths will do.\<close>
lemma FU_urepl:
  "\<Gamma> \<in> FU v c \<Longrightarrow> x \<notin> upsub c \<Longrightarrow> \<forall>y\<in>sbu x b ` \<Gamma>. Vu w y \<Longrightarrow> sbu x b ` \<Gamma> \<in> FU w c"
proof (induction c arbitrary: \<Gamma>)
  case (UAt n) thus ?case by simp
next
  case UE
  have "finite \<Gamma>" "\<Gamma> \<noteq> {}" using UE.prems(1) by simp_all
  hence "finite (sbu x b ` \<Gamma>)" "sbu x b ` \<Gamma> \<noteq> {}" by simp_all
  thus ?case using UE.prems(3) by simp
next
  case (UCj c1 c2)
  obtain \<Gamma>1 \<Gamma>2 where *: "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>1 = {c1} \<or> \<Gamma>1 \<in> FU v c1" "\<Gamma>2 = {c2} \<or> \<Gamma>2 \<in> FU v c2"
    using UCj.prems(1) by auto
  have xn: "x \<noteq> c1" "x \<noteq> c2" "x \<notin> upsub c1" "x \<notin> upsub c2" using UCj.prems(2) by auto
  define \<Delta>1 where "\<Delta>1 = sbu x b ` \<Gamma>1"
  define \<Delta>2 where "\<Delta>2 = sbu x b ` \<Gamma>2"
  have e: "sbu x b ` \<Gamma> = \<Delta>1 \<union> \<Delta>2" unfolding \<Delta>1_def \<Delta>2_def using *(1) by (simp add: image_Un)
  have t1: "\<forall>y\<in>\<Delta>1. Vu w y" and t2: "\<forall>y\<in>\<Delta>2. Vu w y" using UCj.prems(3) e by auto
  have d1: "\<Delta>1 = {c1} \<or> \<Delta>1 \<in> FU w c1"
  proof (cases "\<Gamma>1 = {c1}")
    case True
    have "sbu x b c1 = c1" using sbu_id[OF xn(3) xn(1)] .
    thus ?thesis unfolding \<Delta>1_def using True by simp
  next
    case False
    hence g: "\<Gamma>1 \<in> FU v c1" using *(2) by blast
    have "\<forall>y\<in>sbu x b ` \<Gamma>1. Vu w y" using t1 unfolding \<Delta>1_def .
    hence "sbu x b ` \<Gamma>1 \<in> FU w c1" using UCj.IH(1)[OF g xn(3)] by blast
    thus ?thesis unfolding \<Delta>1_def by simp
  qed
  have d2: "\<Delta>2 = {c2} \<or> \<Delta>2 \<in> FU w c2"
  proof (cases "\<Gamma>2 = {c2}")
    case True
    have "sbu x b c2 = c2" using sbu_id[OF xn(4) xn(2)] .
    thus ?thesis unfolding \<Delta>2_def using True by simp
  next
    case False
    hence g: "\<Gamma>2 \<in> FU v c2" using *(3) by blast
    have "\<forall>y\<in>sbu x b ` \<Gamma>2. Vu w y" using t2 unfolding \<Delta>2_def .
    hence "sbu x b ` \<Gamma>2 \<in> FU w c2" using UCj.IH(2)[OF g xn(4)] by blast
    thus ?thesis unfolding \<Delta>2_def by simp
  qed
  have v1: "Vu w c1" using d1 t1 FU_fact by blast
  have v2: "Vu w c2" using d2 t2 FU_fact by blast
  have "\<Delta>1 \<union> \<Delta>2 \<in> FU w (UCj c1 c2)" using FU_CjI[OF v1 v2 d1 d2] .
  thus ?case using e by simp
next
  case (UNg c) thus ?case by simp
next
  case (UBx c) thus ?case by simp
qed

interpretation LU: vsub Vu UNIV UCj UE GU sbu
  by unfold_locales (rule sbu_self)

lemma LU_FACT: "LU.mFACT" unfolding LU.mFACT_def GU_def using FU_fact by blast
lemma LU_CONJ: "LU.mCONJ"
proof -
  have "{p, r} \<in> FU w (UCj p r)" if "Vu w p" "Vu w r" for w p r
  proof -
    have "{p} \<union> {r} \<in> FU w (UCj p r)" using FU_CjI[OF that] by blast
    moreover have "{p, r} = {p} \<union> {r}" by auto
    ultimately show ?thesis by simp
  qed
  thus ?thesis unfolding LU.mCONJ_def GU_def by blast
qed
lemma LU_EX: "LU.mEX" unfolding LU.mEX_def GU_def by simp
lemma LU_CUT: "LU.mCUT" unfolding LU.mCUT_def GU_def using FU_cut by blast
lemma LU_INT: "LU.mINT" unfolding LU.mINT_def GU_def using FU_int by blast
lemma LU_CL: "LU.mCL" unfolding LU.mCL_def by simp
lemma LU_TRANS: "LU.mTRANS" using LU.cut_trans[OF LU_CUT] .
lemma LU_CONTINGENT: "LU.CONTINGENT"
  unfolding LU.CONTINGENT_def by (rule exI[of _ "UAt 0"], rule exI[of _ "{}"]) simp

lemma LU_urepl:
  assumes "GU UNIV \<Gamma> c" "x \<in> \<Gamma>" "x \<notin> upsub c"
  shows "LU.uvac \<Gamma> x c"
proof -
  have g: "\<Gamma> \<in> FU UNIV c" using assms(1) unfolding GU_def .
  have "GU w (sbu x b ` \<Gamma>) c" if tr: "\<forall>y\<in>sbu x b ` \<Gamma>. Vu w y" for b w
    unfolding GU_def using FU_urepl[OF g assms(3) tr] .
  thus ?thesis unfolding LU.uvac_def using assms(2) by blast
qed

lemma LU_upvac: "x \<notin> upsub c \<Longrightarrow> LU.upvac x c"
  unfolding LU.upvac_def using LU_urepl by blast

lemma LU_UPSI: "LU.UPSI" unfolding LU.UPSI_def using LU_upvac not_upsub_self by blast
lemma LU_UONE: "LU.UANTI_ONE"
  unfolding LU.UANTI_ONE_def using LU_upvac not_upsub_both by blast

lemma LU_not_ANTI: "\<not> LU.mANTI"
proof -
  have "Vu UNIV (UAt 0)" by simp
  hence "LU.PGr UE (UCj UE (UAt 0))" "LU.PGr (UCj UE (UAt 0)) UE"
    using LU.circle[OF LU_CONJ LU_EX LU_CL] by blast+
  moreover have "UCj UE (UAt 0) \<noteq> UE" by simp
  ultimately show ?thesis unfolding LU.mANTI_def by metis
qed

lemma LU_not_UBOTH: "\<not> LU.UANTI_BOTH"
proof -
  have "LU.INERT" unfolding LU.INERT_def by simp
  thus ?thesis
    using LU.uboth_psi_collapse[OF LU_FACT LU_CONJ LU_EX LU_CL LU_TRANS _ LU_UPSI] LU_CONTINGENT
    by blast
qed

text \<open>For q without E inside: E is uniformly vacuous in the displayed grounds (the general
  theorem) and, in this model, in every total ground of E \<and> q.\<close>
lemma LU_up_uvac:
  assumes "UE \<notin> upsub q" "q \<noteq> UE"
  shows "LU.uvac {UE, q} UE (UCj UE q)"
proof -
  have "UE \<noteq> q" using assms(2) by blast
  hence "\<forall>b. sbu UE b q = q" using sbu_id[OF assms(1)] by blast
  thus ?thesis using LU.uup_vac_cut[OF LU_EX LU_CONJ LU_CUT LU_CL] by blast
qed

lemma LU_up_upvac:
  assumes nq: "UE \<notin> upsub q"
  shows "LU.upvac UE (UCj UE q)"
proof -
  have core: "sbu UE b ` \<Gamma> \<in> FU w (UCj UE q)"
    if g: "\<Gamma> \<in> FU UNIV (UCj UE q)" and tr: "\<forall>y\<in>sbu UE b ` \<Gamma>. Vu w y" for \<Gamma> b w
  proof -
    obtain \<Gamma>1 \<Gamma>2 where *: "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2"
        "\<Gamma>1 = {UE} \<or> \<Gamma>1 \<in> FU UNIV UE" "\<Gamma>2 = {q} \<or> \<Gamma>2 \<in> FU UNIV q"
      using g by auto
    define \<Delta>1 where "\<Delta>1 = sbu UE b ` \<Gamma>1"
    define \<Delta>2 where "\<Delta>2 = sbu UE b ` \<Gamma>2"
    have e: "sbu UE b ` \<Gamma> = \<Delta>1 \<union> \<Delta>2" unfolding \<Delta>1_def \<Delta>2_def using *(1) by (simp add: image_Un)
    have t1: "\<forall>y\<in>\<Delta>1. Vu w y" and t2: "\<forall>y\<in>\<Delta>2. Vu w y" using tr e by auto
    have f1: "finite \<Gamma>1 \<and> \<Gamma>1 \<noteq> {}" using *(2) by auto
    hence "finite \<Delta>1 \<and> \<Delta>1 \<noteq> {}" unfolding \<Delta>1_def by simp
    hence d1: "\<Delta>1 = {UE} \<or> \<Delta>1 \<in> FU w UE" using t1 by simp
    have d2: "\<Delta>2 = {q} \<or> \<Delta>2 \<in> FU w q"
    proof (cases "\<Gamma>2 = {q}")
      case True
      show ?thesis
      proof (cases "q = UE")
        case True
        have "\<Delta>2 = {b}" unfolding \<Delta>2_def using \<open>\<Gamma>2 = {q}\<close> True by simp
        moreover have "Vu w b" using t2 calculation by simp
        ultimately show ?thesis using True by simp
      next
        case False
        have "UE \<noteq> q" using False by blast
        hence "sbu UE b q = q" using sbu_id[OF nq] by blast
        thus ?thesis unfolding \<Delta>2_def using True by simp
      qed
    next
      case False
      hence g2: "\<Gamma>2 \<in> FU UNIV q" using *(3) by blast
      have "\<forall>y\<in>sbu UE b ` \<Gamma>2. Vu w y" using t2 unfolding \<Delta>2_def .
      hence "sbu UE b ` \<Gamma>2 \<in> FU w q" using FU_urepl[OF g2 nq] by blast
      thus ?thesis unfolding \<Delta>2_def by simp
    qed
    have v1: "Vu w UE" by simp
    have v2: "Vu w q" using d2 t2 FU_fact by blast
    have "\<Delta>1 \<union> \<Delta>2 \<in> FU w (UCj UE q)" using FU_CjI[OF v1 v2 d1 d2] .
    thus ?thesis using e by simp
  qed
  show ?thesis unfolding LU.upvac_def LU.uvac_def GU_def
  proof (intro allI impI conjI)
    fix \<Gamma> assume "\<Gamma> \<in> FU UNIV (UCj UE q) \<and> UE \<in> \<Gamma>" thus "UE \<in> \<Gamma>" by simp
  next
    fix \<Gamma> b w assume "\<Gamma> \<in> FU UNIV (UCj UE q) \<and> UE \<in> \<Gamma>" "\<forall>y\<in>sbu UE b ` \<Gamma>. Vu w y"
    thus "sbu UE b ` \<Gamma> \<in> FU w (UCj UE q)" using core by blast
  qed
qed

text \<open>The reviewer's instance in LU: r = UAt 0, q0 = (\<box>E \<rightarrow> r) written with negation and
  conjunction, B = not-r, the other world has no atoms. q0 is true at the actual world.
  By membership E is vacuous in E, q0 < E \<and> q0 (Cut); uniformly it is not.\<close>
definition uim :: "uf \<Rightarrow> uf \<Rightarrow> uf" where "uim p r = UNg (UCj p (UNg r))"
definition q0 :: uf where "q0 = uim (UBx UE) (UAt 0)"

lemma LU_q0_true: "Vu UNIV q0" unfolding q0_def uim_def by simp

lemma LU_q0_circle: "LU.PGr UE (UCj UE q0)" "LU.PGr (UCj UE q0) UE"
  using LU.circle[OF LU_CONJ LU_EX LU_CL LU_q0_true] by blast+

lemma LU_q0_vac: "LU.vac {UE, q0} UE (UCj UE q0)"
  using LU.up_vac_cut[OF LU_EX LU_CONJ LU_CUT LU_CL] .

lemma LU_q0_not_uvac: "\<not> LU.uvac {UE, q0} UE (UCj UE q0)"
proof -
  have box: "\<forall>w p. Vu w (UBx p) \<longleftrightarrow> (\<forall>v. (\<lambda>_ _. True) w v \<longrightarrow> Vu v p)" by simp
  have imp: "\<forall>w p r. Vu w (uim p r) \<longleftrightarrow> (Vu w p \<longrightarrow> Vu w r)" unfolding uim_def by simp
  have hom: "sbu UE (UNg (UAt 0)) (uim (UBx UE) (UAt 0)) = uim (UBx (UNg (UAt 0))) (UAt 0)"
    unfolding uim_def by simp
  have bw: "Vu {} (UNg (UAt 0))" by simp
  have bv: "\<not> Vu UNIV (UNg (UAt 0))" by simp
  have nr: "\<not> Vu {} (UAt 0)" by simp
  show ?thesis unfolding q0_def
    using LU.embedded_defeats[OF LU_FACT LU_CL box imp hom bw _ bv nr] by blast
qed

lemma LU_q0_not_upvac: "\<not> LU.upvac UE (UCj UE q0)"
proof -
  have "GU UNIV {UE, q0} (UCj UE q0)" using LU_CONJ LU_q0_true unfolding LU.mCONJ_def by simp
  thus ?thesis unfolding LU.upvac_def using LU_q0_not_uvac by blast
qed

text \<open>Without modal vocabulary the two readings also come apart in this model, though
  not by factivity: for q = E \<and> r, putting an atom for E uniformly in E, E \<and> r gives
  B, B \<and> r, and that is not a total ground of E \<and> (E \<and> r) here, since r is not among its
  members. This is a fact about LU's ground relation, not a consequence of the rules.\<close>
lemma LU_conj_not_uvac: "\<not> LU.uvac {UE, UCj UE (UAt 0)} UE (UCj UE (UCj UE (UAt 0)))"
proof
  let ?M = "{UAt 1, UCj (UAt 1) (UAt 0)}"
  assume u: "LU.uvac {UE, UCj UE (UAt 0)} UE (UCj UE (UCj UE (UAt 0)))"
  have img: "sbu UE (UAt 1) ` {UE, UCj UE (UAt 0)} = ?M" by simp
  have tr: "\<forall>y\<in>?M. Vu UNIV y" by simp
  have "GU UNIV (sbu UE (UAt 1) ` {UE, UCj UE (UAt 0)}) (UCj UE (UCj UE (UAt 0)))"
    using u tr img unfolding LU.uvac_def by metis
  hence "?M \<in> FU UNIV (UCj UE (UCj UE (UAt 0)))" using img unfolding GU_def by simp
  then obtain \<Gamma>1 \<Gamma>2 where *: "?M = \<Gamma>1 \<union> \<Gamma>2"
      "\<Gamma>2 = {UCj UE (UAt 0)} \<or> \<Gamma>2 \<in> FU UNIV (UCj UE (UAt 0))" by auto
  have m: "UCj UE (UAt 0) \<in> \<Gamma>2 \<or> UAt 0 \<in> \<Gamma>2" using *(2) by auto
  have "\<Gamma>2 \<subseteq> \<Gamma>1 \<union> \<Gamma>2" by (rule Un_upper2)
  hence sub: "\<Gamma>2 \<subseteq> ?M" using *(1) by simp
  from m show False
  proof
    assume "UCj UE (UAt 0) \<in> \<Gamma>2"
    with sub have "UCj UE (UAt 0) \<in> ?M" by (rule subsetD)
    thus False by simp
  next
    assume "UAt 0 \<in> \<Gamma>2"
    with sub have "UAt 0 \<in> ?M" by (rule subsetD)
    thus False by simp
  qed
qed

theorem LU_model:
  "LU.mFACT \<and> LU.mCONJ \<and> LU.mEX \<and> LU.mCUT \<and> LU.mINT \<and> LU.mCL \<and> LU.mTRANS \<and> LU.CONTINGENT
   \<and> LU.UPSI \<and> LU.UANTI_ONE \<and> \<not> LU.UANTI_BOTH \<and> \<not> LU.mANTI
   \<and> LU.uvac {UE, UAt 0} UE (UCj UE (UAt 0)) \<and> LU.upvac UE (UCj UE (UAt 0))
   \<and> Vu UNIV q0 \<and> LU.vac {UE, q0} UE (UCj UE q0) \<and> \<not> LU.uvac {UE, q0} UE (UCj UE q0)"
proof -
  have 1: "LU.uvac {UE, UAt 0} UE (UCj UE (UAt 0))" using LU_up_uvac[of "UAt 0"] by simp
  have 2: "LU.upvac UE (UCj UE (UAt 0))" using LU_up_upvac[of "UAt 0"] by simp
  show ?thesis
    using LU_FACT LU_CONJ LU_EX LU_CUT LU_INT LU_CL LU_TRANS LU_CONTINGENT LU_UPSI LU_UONE
      LU_not_UBOTH LU_not_ANTI 1 2 LU_q0_true LU_q0_vac LU_q0_not_uvac by blast
qed

section \<open>Part 6. Model LW: no Cut, uniform substitution, E not vacuous in E, q < E \<and> q\<close>

text \<open>
  The model LU with the change that made LQ out of LP: every total ground of the one
  conjunction E \<and> p0 (p0 = UAt 0) has E among its members. To show non-vacuity, E is
  replaced by E \<and> E, which has the truth value of E at every world, so every modified
  ground keeps its truth value; and no formula in the image is E.
\<close>

definition GW :: "nat set \<Rightarrow> uf set \<Rightarrow> uf \<Rightarrow> bool" where
  "GW w \<Gamma> c \<longleftrightarrow> \<Gamma> \<in> FU w c \<and> (c = UCj UE (UAt 0) \<longrightarrow> UE \<in> \<Gamma>)"

interpretation LW: vsub Vu UNIV UCj UE GW sbu
  by unfold_locales (rule sbu_self)

lemma LW_FACT: "LW.mFACT" unfolding LW.mFACT_def GW_def using FU_fact by blast
lemma LW_CONJ: "LW.mCONJ"
proof -
  have "{p, r} \<in> FU w (UCj p r)" if "Vu w p" "Vu w r" for w p r
  proof -
    have "{p} \<union> {r} \<in> FU w (UCj p r)" using FU_CjI[OF that] by blast
    moreover have "{p, r} = {p} \<union> {r}" by auto
    ultimately show ?thesis by simp
  qed
  thus ?thesis unfolding LW.mCONJ_def GW_def by auto
qed
lemma LW_EX: "LW.mEX" unfolding LW.mEX_def GW_def by simp
lemma LW_INT: "LW.mINT" unfolding LW.mINT_def GW_def using FU_int by blast
lemma LW_CL: "LW.mCL" unfolding LW.mCL_def by simp
lemma LW_CONTINGENT: "LW.CONTINGENT"
  unfolding LW.CONTINGENT_def by (rule exI[of _ "UAt 0"], rule exI[of _ "{}"]) simp

lemma LW_PG: "LW.PGr p c \<longleftrightarrow> LU.PGr p c"
proof
  assume "LW.PGr p c"
  then obtain \<Gamma> where "p \<in> \<Gamma>" "GW UNIV \<Gamma> c" unfolding LW.PGr_def by auto
  hence "p \<in> \<Gamma>" "GU UNIV \<Gamma> c" unfolding GW_def GU_def by simp_all
  thus "LU.PGr p c" using LU.PGrI by blast
next
  assume "LU.PGr p c"
  then obtain \<Gamma> where G0: "p \<in> \<Gamma>" "GU UNIV \<Gamma> c" unfolding LU.PGr_def by auto
  have G: "p \<in> \<Gamma>" "\<Gamma> \<in> FU UNIV c" using G0 unfolding GU_def by simp_all
  show "LW.PGr p c"
  proof (cases "c = UCj UE (UAt 0)")
    case False
    hence "GW UNIV \<Gamma> c" unfolding GW_def using G(2) by simp
    thus ?thesis using LW.PGrI[OF G(1)] by blast
  next
    case True
    obtain \<Gamma>1 \<Gamma>2 where *: "\<Gamma> = \<Gamma>1 \<union> \<Gamma>2" "\<Gamma>1 = {UE} \<or> \<Gamma>1 \<in> FU UNIV UE" "\<Gamma>2 = {UAt 0}"
      using G(2) True by auto
    have f1: "finite \<Gamma>1 \<and> (\<forall>y\<in>\<Gamma>1. Vu UNIV y)" using *(2) by auto
    have a1: "insert UE \<Gamma>1 \<in> FU UNIV UE" using f1 by simp
    have a2: "insert UE \<Gamma> = insert UE \<Gamma>1 \<union> \<Gamma>2" using *(1) by auto
    have "insert UE \<Gamma>1 \<union> \<Gamma>2 \<in> FU UNIV (UCj UE (UAt 0))"
      using FU_CjI[of UNIV UE "UAt 0" "insert UE \<Gamma>1" \<Gamma>2] a1 *(3) by simp
    hence "insert UE \<Gamma> \<in> FU UNIV (UCj UE (UAt 0))" using a2 by simp
    hence "GW UNIV (insert UE \<Gamma>) c" unfolding GW_def using True by simp
    moreover have "p \<in> insert UE \<Gamma>" using G(1) by simp
    ultimately show ?thesis using LW.PGrI by blast
  qed
qed

lemma LW_TRANS: "LW.mTRANS"
  unfolding LW.mTRANS_def LW_PG using LU_TRANS unfolding LU.mTRANS_def .

lemma LW_urepl:
  assumes "GW UNIV \<Gamma> c" "x \<in> \<Gamma>" "x \<notin> upsub c"
  shows "LW.uvac \<Gamma> x c"
proof -
  have g: "\<Gamma> \<in> FU UNIV c" using assms(1) unfolding GW_def by blast
  have "GW w (sbu x b ` \<Gamma>) c" if tr: "\<forall>y\<in>sbu x b ` \<Gamma>. Vu w y" for b w
  proof -
    have 1: "sbu x b ` \<Gamma> \<in> FU w c" using FU_urepl[OF g assms(3) tr] .
    have "UE \<in> sbu x b ` \<Gamma>" if c: "c = UCj UE (UAt 0)"
    proof -
      have m: "UE \<in> \<Gamma>" using assms(1) c unfolding GW_def by blast
      have "x \<noteq> UE" using assms(3) c by auto
      hence "UE = sbu x b UE" by simp
      thus ?thesis using m by (rule image_eqI)
    qed
    thus ?thesis unfolding GW_def using 1 by blast
  qed
  thus ?thesis unfolding LW.uvac_def using assms(2) by blast
qed

lemma LW_upvac: "x \<notin> upsub c \<Longrightarrow> LW.upvac x c"
  unfolding LW.upvac_def using LW_urepl by blast

lemma LW_UPSI: "LW.UPSI" unfolding LW.UPSI_def using LW_upvac not_upsub_self by blast
lemma LW_UONE: "LW.UANTI_ONE"
  unfolding LW.UANTI_ONE_def using LW_upvac not_upsub_both by blast

lemma LW_base: "GW UNIV {UE, UAt 0} (UCj UE (UAt 0))"
  using LW_CONJ unfolding LW.mCONJ_def by simp

text \<open>Substituting a formula with the truth value of x at every world changes no truth
  value.\<close>
lemma sbu_equiv:
  assumes "\<forall>v. Vu v b = Vu v x"
  shows "Vu w (sbu x b y) = Vu w y"
proof (induction y arbitrary: w)
  case (UAt n)
  show ?case
  proof (cases "UAt n = x")
    case True
    have "Vu w b = Vu w x" using assms by blast
    thus ?thesis using True by auto
  next
    case False thus ?thesis by simp
  qed
next
  case UE
  show ?case
  proof (cases "UE = x")
    case True
    have "Vu w b = Vu w x" using assms by blast
    thus ?thesis using True by auto
  next
    case False thus ?thesis by simp
  qed
next
  case (UCj y z)
  show ?case
  proof (cases "UCj y z = x")
    case True
    have "Vu w b = Vu w x" using assms by blast
    thus ?thesis using True by auto
  next
    case False thus ?thesis using UCj.IH by simp
  qed
next
  case (UNg y)
  show ?case
  proof (cases "UNg y = x")
    case True
    have "Vu w b = Vu w x" using assms by blast
    thus ?thesis using True by auto
  next
    case False thus ?thesis using UNg.IH by simp
  qed
next
  case (UBx y)
  show ?case
  proof (cases "UBx y = x")
    case True
    have "Vu w b = Vu w x" using assms by blast
    thus ?thesis using True by auto
  next
    case False thus ?thesis using UBx.IH by simp
  qed
qed

lemma sbu_not_UE: "b \<noteq> UE \<Longrightarrow> sbu UE b y \<noteq> UE"
  by (cases y) auto

text \<open>E is uniformly non-vacuous in every total ground of E \<and> p0 of which it is a member.\<close>
lemma LW_up_nonuvac:
  assumes "GW UNIV \<Gamma> (UCj UE (UAt 0))" "UE \<in> \<Gamma>"
  shows "\<not> LW.uvac \<Gamma> UE (UCj UE (UAt 0))"
proof
  assume v: "LW.uvac \<Gamma> UE (UCj UE (UAt 0))"
  let ?b = "UCj UE UE"
  have tg: "\<forall>y\<in>\<Gamma>. Vu UNIV y" using assms(1) FU_fact unfolding GW_def by blast
  have eq: "\<forall>v. Vu v ?b = Vu v UE" by simp
  have "\<forall>y\<in>sbu UE ?b ` \<Gamma>. Vu UNIV y" using tg sbu_equiv[OF eq] by blast
  hence "GW UNIV (sbu UE ?b ` \<Gamma>) (UCj UE (UAt 0))" using v unfolding LW.uvac_def by blast
  hence "UE \<in> sbu UE ?b ` \<Gamma>" unfolding GW_def by blast
  then obtain y where "UE = sbu UE ?b y" by blast
  thus False using sbu_not_UE[of ?b y] by simp
qed

lemma LW_up_nonvac: "\<not> LW.vac {UE, UAt 0} UE (UCj UE (UAt 0))"
proof -
  have m: "UE \<in> {UE, UAt 0}" by simp
  have "\<forall>b. \<forall>y\<in>{UE, UAt 0} - {UE}. sbu UE b y = y" by simp
  hence "LW.uvac {UE, UAt 0} UE (UCj UE (UAt 0)) \<longleftrightarrow> LW.vac {UE, UAt 0} UE (UCj UE (UAt 0))"
    using LW.agree[OF m] by blast
  thus ?thesis using LW_up_nonuvac[OF LW_base] by simp
qed

lemma LW_not_CUT: "\<not> LW.mCUT"
proof
  assume c: "LW.mCUT"
  have "LW.vac {UE, UAt 0} UE (UCj UE (UAt 0))" using LW.up_vac_cut[OF LW_EX LW_CONJ c LW_CL] .
  thus False using LW_up_nonvac by simp
qed

lemma LW_not_upvac: "\<not> LW.upvac UE (UCj UE (UAt 0))"
  unfolding LW.upvac_def using LW_base LW_up_nonuvac by blast

lemma LW_not_UBOTH: "\<not> LW.UANTI_BOTH"
proof
  assume b: "LW.UANTI_BOTH"
  have "Vu UNIV (UAt 0)" by simp
  hence "LW.PGr UE (UCj UE (UAt 0))" "LW.PGr (UCj UE (UAt 0)) UE"
    using LW.circle[OF LW_CONJ LW_EX LW_CL] by blast+
  moreover have "UE \<noteq> UCj UE (UAt 0)" by simp
  ultimately have "LW.upvac UE (UCj UE (UAt 0))" using b unfolding LW.UANTI_BOTH_def by blast
  thus False using LW_not_upvac by blast
qed

lemma LW_not_ANTI: "\<not> LW.mANTI" using LW_not_UBOTH LW.ureadings_order(1) by blast

theorem LW_model:
  "LW.mFACT \<and> LW.mCONJ \<and> LW.mEX \<and> LW.mINT \<and> LW.mCL \<and> LW.mTRANS \<and> LW.CONTINGENT
   \<and> LW.UPSI \<and> LW.UANTI_ONE \<and> \<not> LW.mCUT \<and> \<not> LW.UANTI_BOTH \<and> \<not> LW.mANTI
   \<and> (\<forall>\<Gamma>. GW UNIV \<Gamma> (UCj UE (UAt 0)) \<and> UE \<in> \<Gamma> \<longrightarrow> \<not> LW.uvac \<Gamma> UE (UCj UE (UAt 0)))"
  using LW_FACT LW_CONJ LW_EX LW_INT LW_CL LW_TRANS LW_CONTINGENT LW_UPSI LW_UONE LW_not_CUT
    LW_not_UBOTH LW_not_ANTI LW_up_nonuvac by blast

section \<open>Part 7. Models LR and LT: no constituents, so nothing changes\<close>

text \<open>
  In LR and LT propositions are truth-value pairs or truth values; conjunction is not
  structured (in LR, E \<and> q is q). "Occurs inside" is not defined there, and the only
  substitution is the replacement of a proposition by another. With that substitution the
  uniform principles are the membership principles, so the two certificates stand as
  they are.
\<close>

interpretation LRu: vsub VR True cjR ER GR "\<lambda>x b y. if y = x then b else y"
  by unfold_locales simp

theorem LR_uniform: "LRu.UANTI_BOTH \<and> \<not> LRu.UPSI"
proof -
  have t: "\<forall>x b y. y \<noteq> x \<longrightarrow> (if y = x then b else y) = y" by simp
  show ?thesis using LRu.trivial_principles[OF t] LR_BOTH LR_not_PSI by blast
qed

interpretation LTu: vsub "\<lambda>(w::unit) (p::bool). p" "()" "(\<and>)" True GT "\<lambda>x b y. if y = x then b else y"
  by unfold_locales simp

text \<open>So the premises of uboth_psi_collapse are jointly satisfiable.\<close>
theorem LT_uniform:
  "LT.mFACT \<and> LT.mCONJ \<and> LT.mEX \<and> LT.mCL \<and> LT.mTRANS \<and> LTu.UANTI_BOTH \<and> LTu.UPSI
   \<and> LTu.INERT \<and> \<not> LT.CONTINGENT"
proof -
  have t: "\<forall>x b y. y \<noteq> x \<longrightarrow> (if y = x then b else y) = y" by simp
  have i: "LTu.INERT" unfolding LTu.INERT_def by simp
  show ?thesis
    using LTu.trivial_principles[OF t] LT_BOTH LT_PSI i LT_FACT LT_CONJ LT_EX LT_CL LT_TRANS
      LT_not_CONTINGENT by blast
qed

end
