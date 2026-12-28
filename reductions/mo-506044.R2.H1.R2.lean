import OMAReductions.R_mo_506044_R2

/-!
# McKay's four-set problem on ten vertices

Source https://mathoverflow.net/questions/506044
-- Credit: @Jianxiang21

The score of a four-set is the sum of its six pair weights. All moments
below are sums. No symmetry assumption is made in the definition of
admissibility.
-/

open Finset OMA.S_mo_506044
namespace OMA.R_mo_506044_R2_H1_R2

/-- Double-count a choice of i distinguished vertices in a block. -/
lemma intersection_binomial {v k m : ℕ} (A : Finset (Fin v)) (hm : A.card = m)
    (i : ℕ) (hi : i ≤ k) :
    (∑ T ∈ (univ : Finset (Fin v)).powersetCard k, (((A ∩ T).card.choose i) : ℝ)) =
      (m.choose i : ℝ) * (v-i).choose (k-i) := by
  classical
  have col (T : Finset (Fin v)) : (((A ∩ T).card.choose i) : ℝ) =
      ∑ U ∈ A.powersetCard i, if U ⊆ T then (1:ℝ) else 0 := by
    rw [sum_boole, show (A.powersetCard i).filter (· ⊆ T) = (A ∩ T).powersetCard i by
      ext U
      simp [subset_inter_iff]
      tauto, card_powersetCard]
  simp_rw [col]
  rw [sum_comm]
  have row (U : Finset (Fin v)) (hu : U ∈ A.powersetCard i) :
      (∑ T ∈ (univ : Finset (Fin v)).powersetCard k, if U ⊆ T then (1:ℝ) else 0) =
      ((v-i).choose (k-i) : ℝ) := by
    have e := (mem_powersetCard.mp hu).2
    rw [sum_boole, card_filter_powersetCard_subset _ _ _ (subset_univ _) (e ▸ hi), e]
    simp
  rw [sum_congr rfl row, sum_const, card_powersetCard, hm, nsmul_eq_mul]

/-- The hypergeometric distribution, evaluated on any five values. -/
lemma profile_sum (A : Finset (Fin 10)) (ha : A.card = 4) (f : ℕ → ℝ) :
    (∑ T ∈ (univ : Finset (Fin 10)).powersetCard 4, f (A ∩ T).card) =
    15*f 0 + 80*f 1 + 90*f 2 + 24*f 3 + f 4 := by
  let u := f 0
  let b := f 1 - u
  let d := f 2 - u - 2*b
  let e := f 3 - u - 3*b - 3*d
  let h := f 4 - u - 4*b - 6*d - 4*e
  have expand (T : Finset (Fin 10)) (ht : T ∈ (univ : Finset (Fin 10)).powersetCard 4) :
      f (A ∩ T).card =
        u * ((A ∩ T).card.choose 0 : ℝ) + b * ((A ∩ T).card.choose 1 : ℝ) +
        d * ((A ∩ T).card.choose 2 : ℝ) + e * ((A ∩ T).card.choose 3 : ℝ) +
        h * ((A ∩ T).card.choose 4 : ℝ) := by
    have bound := (card_le_card (inter_subset_left : A ∩ T ⊆ A)).trans ha.le
    interval_cases j : (A ∩ T).card <;> norm_num [Nat.choose, u, b, d, e, h] <;> ring
  rw [sum_congr rfl expand]
  simp only [sum_add_distrib, ← mul_sum]
  rw [intersection_binomial A ha 0 (by decide), intersection_binomial A ha 1 (by decide),
      intersection_binomial A ha 2 (by decide), intersection_binomial A ha 3 (by decide),
      intersection_binomial A ha 4 (by decide)]
  norm_num [u,b,d,e,h, Nat.choose]
  ring

/-- Count the three kinds of edges inside a block. -/
lemma score_by_intersection {v : ℕ} (A T : Finset (Fin v)) (ht : T.card = 4) (a b : ℝ) :
    (∑ e ∈ T.powersetCard 2, twoClass A a b e) =
      6*a + (1-a) * ((A ∩ T).card.choose 2 : ℝ) +
      (b-a) * ((4-(A ∩ T).card).choose 2 : ℝ) := by
  classical
  have count (S : Finset (Fin v)) :
      (∑ f ∈ T.powersetCard 2, if f ⊆ S then (1:ℝ) else 0) =
        ((S ∩ T).card.choose 2 : ℝ) := by
    rw [sum_boole, show ((T.powersetCard 2).filter (· ⊆ S)) = (S ∩ T).powersetCard 2 by
      ext f
      simp [subset_inter_iff]
      tauto, card_powersetCard]
  have one (e : Finset (Fin v)) (he : e ∈ T.powersetCard 2) :
      twoClass A a b e = a + (1-a)*(if e ⊆ A then (1:ℝ) else 0) +
        (b-a)*(if e ⊆ Aᶜ then (1:ℝ) else 0) := by
    unfold twoClass
    simp only [← subset_compl_iff_disjoint_right]
    by_cases h : e ⊆ A
    · have hn : ¬e ⊆ Aᶜ := by
        intro g
        have z := disjoint_self.mp ((subset_compl_iff_disjoint_right.mp g).mono_right h)
        have := (mem_powersetCard.mp he).2
        simp [z] at this
      simp [h,hn]
    · by_cases g : e ⊆ Aᶜ <;> simp [h,g]
  have card : (Aᶜ ∩ T).card = 4 - (A ∩ T).card := by
    rw [inter_comm, ← sdiff_eq_inter_compl, card_sdiff, ht, inter_comm]
  rw [sum_congr rfl one, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, count, count,
    card, sum_const, card_powersetCard, ht, nsmul_eq_mul]
  norm_num [Nat.choose]

lemma ten_moment (A : Finset (Fin 10)) (ha : A.card = 4) (a b : ℝ) (p : ℕ) :
    moment 4 p (twoClass A a b) =
      15*(6*b)^p + 80*(3*a+3*b)^p + 90*(1+4*a+b)^p + 24*(3+3*a)^p + 6^p := by
  let f (j : ℕ) := (6*a + (1-a)*(j.choose 2 : ℝ) + (b-a)*((4-j).choose 2 : ℝ))^p
  have h : moment 4 p (twoClass A a b) =
      ∑ T ∈ (univ : Finset (Fin 10)).powersetCard 4, f (A ∩ T).card := by
    refine sum_congr rfl fun T hT => ?_
    rw [score_by_intersection A T (mem_powersetCard.mp hT).2]
  rw [h, profile_sum A ha f]
  norm_num [f, Nat.choose]
  ring

/- A rational certificate on the plane of four-versus-six profiles.
The five coercive terms also localize every competitive profile. -/
set_option maxHeartbeats 4000000 in
lemma profile_deficit (a b : ℝ) :
    let x := a - (-29642173779049 / 100000000000000 : ℝ)
    let y := b - (17731917472061 / 100000000000000 : ℝ)
    5000 * (x^2 + y^2 + x^4 + (x*y)^2 + y^4) + 1/1000000000000000 ≤
    (61947916508116006 / 1000000000000000000 : ℝ) * (15*(6*b)^2 + 80*(3*a+3*b)^2 + 90*(1+4*a+b)^2 + 24*(3+3*a)^2 + 6^2)^2 - (15*(6*b)^4 + 80*(3*a+3*b)^4 + 90*(1+4*a+b)^4 + 24*(3+3*a)^4 + 6^4) := by
  intro x y
  have cert : (61947916508116006 / 1000000000000000000 : ℝ) * (15*(6*b)^2 + 80*(3*a+3*b)^2 + 90*(1+4*a+b)^2 + 24*(3+3*a)^2 + 6^2)^2 - (15*(6*b)^4 + 80*(3*a+3*b)^4 + 90*(1+4*a+b)^4 + 24*(3+3*a)^4 + 6^4) =
      5000 * (x^2 + y^2 + x^4 + (x*y)^2 + y^4) + 1/1000000000000000 +
      ((6210030249999124597755115404418280784255607318189 / 156250000000000000000000000000000000000000000) * ((1) * x + ((3493266265671825874270537254162340063565502100695 / 6210030249999124597755115404418280784255607318189)) * y + ((2736095145694621613142916025035864800000000000000 / 6210030249999124597755115404418280784255607318189)) * x^2 + ((-593750000000000000000000000000000000000000000000 / 6210030249999124597755115404418280784255607318189)) * (x*y) + ((-1578125000000000000000000000000000000000000000000 / 6210030249999124597755115404418280784255607318189)) * y^2 + ((79177083103092560316567964312268778809857726689 / 310501512499956229887755770220914039212780365909450000000000000)) * 1)^2 +
      (1037188401985856468063851029418479071827271788915362008225231149274203715466087079405481017470469 / 155250756249978114943877885110457019606390182954725000000000000000000000000000000000000000000) * ((1) * y + ((2839442203885730620977666679589594043479557561973110552075511829723366782641740167120000000000000 / 1037188401985856468063851029418479071827271788915362008225231149274203715466087079405481017470469)) * x^2 + ((4647039316544818624394795488130656076760652895384369473534524608740244320127943804800000000000000 / 1037188401985856468063851029418479071827271788915362008225231149274203715466087079405481017470469)) * (x*y) + ((291675700429393087052175450810901152574407966617896172845524015859831530530511193500000000000000 / 1037188401985856468063851029418479071827271788915362008225231149274203715466087079405481017470469)) * y^2 + ((47733842506824725637006770480923353123043679731648597557504027029408439103729561100282400022203 / 103718840198585646806385102941847907182727178891536200822523114927420371546608707940548101747046900000000000000)) * 1)^2 +
      (2070085352986227718334109959300207256213178096449314269784420942647517245270617113673729583206931999881607821320025093 / 8103034390514503656748836167331867748650560850901265689259618353704716527078805307855320448988039062500000000000) * ((1) * x^2 + ((1727378235629445197948701715722410788757164680446779995206849226339195583552181543626901678925274597371621089971800210 / 2070085352986227718334109959300207256213178096449314269784420942647517245270617113673729583206931999881607821320025093)) * (x*y) + ((457119518559739585589265451583252474380980662008860936087747384355476316596623192208415802100689916862994348379847825 / 4140170705972455436668219918600414512426356192898628539568841885295034490541234227347459166413863999763215642640050186)) * y^2 + ((-695913977093142690544885688859258365003505310787163274122871062125320986281031923440048448177340227746057647769148251956257335113 / 13800569019908184788894066395334715041421187309662095131896139617650114968470780757824863888046213332544052142133500620000000000000000000000000000)) * 1)^2 +
      (341246138671711328603363880466821615243260648770540075762792593186560859141309952145839500607304652433515751988249565586586015822855637469 / 1293803345616392323958818724562629535133236310280821418615263089154698278294135696046080989504332499926004888325015683125000000000000) * ((1) * (x*y) + ((173421269763211063688029784609902953841991864749172545895417832580978692871575473043673208922665146964497161451374756368779149431981240225 / 341246138671711328603363880466821615243260648770540075762792593186560859141309952145839500607304652433515751988249565586586015822855637469)) * y^2 + ((-66530197593482717726629879143520435007373213070149489633268266526672071842909031608473586752227816450926798256216829745083073056973479038604546164969 / 8531153466792783215084097011670540381081516219263501894069814829664021478532748803645987515182616310837893799706239139664650395571390936725000000000000000000000000000)) * 1)^2 +
      (516079273022079766757750276879742832431163795334161627353805323523048724562208698972186923810451001947405655137610980421359651263346343802418289026709094729 / 68249227734342265720672776093364323048652129754108015152558518637312171828261990429167900121460930486703150397649913117317203164571127493800000000000000) * ((1) * y^2 + ((35647491207476877506988601172865513918097375623996979043440983649493631824737576756112633859886023280203659643774426434127413109224325350572793930443894001144866296484533 / 64509909127759970844718784609967854053895474416770203419225665440381090570276087371523365476306375243425706892201372552669956407918292975302286128338636841125000000000000000000000000000)) * 1)^2 +
      (3701251356526457223341637136232833376848785571434958427056838236475353885627489580003094442266218118302284487852436711916148895535927264697911946249062991853551542657335460627721515725033657234160557544977448651453 / 1290198182555199416894375692199357081077909488335404068384513308807621811405521747430467309526127504868514137844027451053399128158365859506045722566772736822500000000000000000000000000000000000000000000000000000000000000000000000) * ((1) * 1)^2) := by
    dsimp [x,y]
    ring
  rw [cert]
  apply le_add_of_nonneg_right
  positivity

lemma ten_positive (A : Finset (Fin 10)) (ha : A.card = 4) (a b : ℝ) :
    0 < moment 4 2 (twoClass A a b) := by
  rw [ten_moment A ha]
  positivity

lemma profile_upper (A : Finset (Fin 10)) (ha : A.card = 4) (a b : ℝ) :
    moment 4 4 (twoClass A a b) / moment 4 2 (twoClass A a b)^2 < (61947916508116006 / 1000000000000000000 : ℝ) := by
  apply (div_lt_iff₀ (sq_pos_of_pos (ten_positive A ha a b))).2
  rw [ten_moment A ha, ten_moment A ha, ← sub_pos]
  exact lt_of_lt_of_le (by positivity) (profile_deficit a b)

/-- This lower bound applies to every admissible constant for unrestricted edge weights. -/
lemma ten_lower (c : ℝ) (hc : c ∈ admissible 10 4) :
    (61947916508116005 / 1000000000000000000 : ℝ) < c := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 10))) (n := 4) (by simp)
  let a := (-29642173779049 / 100000000000000 : ℝ)
  let b := (17731917472061 / 100000000000000 : ℝ)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (moment 4 2 (twoClass A a b)))
  refine lt_of_lt_of_le ?_ (hc (twoClass A a b))
  rw [ten_moment A ha, ten_moment A ha]
  norm_num [a,b]



/-- A rational trial point clearing the lower endpoint. -/
lemma trial (A : Finset (Fin 10)) (ha : A.card = 4) :
    (61947916508116005 / 1000000000000000000 : ℝ) < moment 4 4 (twoClass A (-29642173779049 / 100000000000000 : ℝ) (17731917472061 / 100000000000000 : ℝ)) /
      moment 4 2 (twoClass A (-29642173779049 / 100000000000000 : ℝ) (17731917472061 / 100000000000000 : ℝ))^2 := by
  apply (lt_div_iff₀ (sq_pos_of_pos (ten_positive A ha _ _))).2
  rw [ten_moment A ha, ten_moment A ha]
  norm_num

lemma energy_bound (a b : ℝ) :
    let x := a - (-29642173779049 / 100000000000000 : ℝ)
    let y := b - (17731917472061 / 100000000000000 : ℝ)
    (15*(6*b)^2 + 80*(3*a+3*b)^2 + 90*(1+4*a+b)^2 + 24*(3+3*a)^2 + 6^2) ≤ 600 + 10000*(x^2 + y^2) := by
  intro x y
  have e : (15*(6*b)^2 + 80*(3*a+3*b)^2 + 90*(1+4*a+b)^2 + 24*(3+3*a)^2 + 6^2) =
      15*(6*y + 6*(17731917472061 / 100000000000000 : ℝ))^2 +
      80*(3*x+3*y+(3*(-29642173779049 / 100000000000000 : ℝ)+3*(17731917472061 / 100000000000000 : ℝ)))^2 +
      90*(4*x+y+(1+4*(-29642173779049 / 100000000000000 : ℝ)+(17731917472061 / 100000000000000 : ℝ)))^2 +
      24*(3*x+(3+3*(-29642173779049 / 100000000000000 : ℝ)))^2 + 36 := by dsimp [x,y]; ring
  rw [e]
  nlinarith only [sq_nonneg (6*y-6*(17731917472061 / 100000000000000 : ℝ)),
    sq_nonneg (3*x+3*y-(3*(-29642173779049 / 100000000000000 : ℝ)+3*(17731917472061 / 100000000000000 : ℝ))),
    sq_nonneg (4*x+y-(1+4*(-29642173779049 / 100000000000000 : ℝ)+(17731917472061 / 100000000000000 : ℝ))),
    sq_nonneg (3*x-(3+3*(-29642173779049 / 100000000000000 : ℝ))), sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

/- All competitive profiles lie strictly inside a tiny explicit box. -/
set_option maxHeartbeats 1200000 in
lemma localize (A : Finset (Fin 10)) (ha : A.card = 4) (a b : ℝ)
    (ht : (61947916508116005 / 1000000000000000000 : ℝ) < moment 4 4 (twoClass A a b) / moment 4 2 (twoClass A a b)^2) :
    (a - (-29642173779049 / 100000000000000 : ℝ))^2 + (b - (17731917472061 / 100000000000000 : ℝ))^2 < 1/10000000000000000 := by
  let x := a - (-29642173779049 / 100000000000000 : ℝ)
  let y := b - (17731917472061 / 100000000000000 : ℝ)
  have e := (lt_div_iff₀ (sq_pos_of_pos (ten_positive A ha a b))).mp ht
  have e2 := (pow_le_pow_left₀ (ten_positive A ha a b).le
    (show moment 4 2 (twoClass A a b) ≤ 600 + 10000*(x^2+y^2) by
      rw [ten_moment A ha]; exact energy_bound a b) 2)
  have gap := profile_deficit a b
  rw [ten_moment A ha, ten_moment A ha] at e
  rw [ten_moment A ha] at e2
  change x^2 + y^2 < _
  have small : 5000 * (x^2 + y^2 + x^4 + (x*y)^2 + y^4) + 1/1000000000000000 <
      1/1000000000000000000 * (600 + 10000*(x^2+y^2))^2 := by
    refine lt_of_le_of_lt gap ?_
    linarith only [e, e2]
  linarith only [small, sq_nonneg (x*y), sq_nonneg (x^2), sq_nonneg (y^2),
    sq_nonneg x, sq_nonneg y]

/- A best profile exists even though the two free weights range over a noncompact plane. -/
set_option maxHeartbeats 1000000 in
lemma profile_maximum (A : Finset (Fin 10)) (ha : A.card = 4) :
    ∃ a b : ℝ, ∀ u v : ℝ,
      moment 4 4 (twoClass A u v) / moment 4 2 (twoClass A u v)^2 ≤
      moment 4 4 (twoClass A a b) / moment 4 2 (twoClass A a b)^2 := by
  let f : ℝ × ℝ → ℝ := fun p =>
    moment 4 4 (twoClass A p.1 p.2) / moment 4 2 (twoClass A p.1 p.2)^2
  have hc (j : ℕ) : Continuous (fun p : ℝ × ℝ => moment 4 j (twoClass A p.1 p.2)) := by
    simp_rw [ten_moment A ha]
    fun_prop
  have cf : Continuous f := (hc 4).div ((hc 2).pow 2)
    fun p => (sq_pos_of_pos (ten_positive A ha p.1 p.2)).ne'
  let K := Set.Icc ((-1,-1) : ℝ × ℝ) (1,1)
  have t : ((-29642173779049 / 100000000000000 : ℝ),(17731917472061 / 100000000000000 : ℝ)) ∈ K := by
    constructor <;> constructor <;> norm_num
  obtain ⟨p,_,best⟩ := (show IsCompact K from isCompact_Icc).exists_isMaxOn ⟨_,t⟩ cf.continuousOn
  refine ⟨p.1,p.2,fun u v => ?_⟩
  by_cases d : (61947916508116005 / 1000000000000000000 : ℝ) < f (u,v)
  · have h := localize A ha u v d
    change f (u,v) ≤ f p
    apply best
    constructor <;> constructor <;> dsimp <;> nlinarith only [h, sq_nonneg (u - (-29642173779049 / 100000000000000 : ℝ)), sq_nonneg (v - (17731917472061 / 100000000000000 : ℝ))]
  · change f (u,v) ≤ f p
    apply le_trans (le_of_not_gt d)
    have band : (61947916508116005 / 1000000000000000000 : ℝ) ≤ f ((-29642173779049 / 100000000000000 : ℝ),(17731917472061 / 100000000000000 : ℝ)) := (trial A ha).le
    apply le_trans band
    apply best
    exact t

lemma six_score {v : ℕ} (A T : Finset (Fin v)) (ht : T.card = 6) (a b : ℝ) :
    (∑ e ∈ T.powersetCard 2, twoClass A a b e) =
      15*a + (1-a) * ((A ∩ T).card.choose 2 : ℝ) +
      (b-a) * ((6-(A ∩ T).card).choose 2 : ℝ) := by
  classical
  have count (S : Finset (Fin v)) :
      (∑ f ∈ T.powersetCard 2, if f ⊆ S then (1:ℝ) else 0) =
        ((S ∩ T).card.choose 2 : ℝ) := by
    rw [sum_boole, show ((T.powersetCard 2).filter (· ⊆ S)) = (S ∩ T).powersetCard 2 by
      ext f
      simp [subset_inter_iff]
      tauto, card_powersetCard]
  have one (e : Finset (Fin v)) (he : e ∈ T.powersetCard 2) :
      twoClass A a b e = a + (1-a)*(if e ⊆ A then (1:ℝ) else 0) +
        (b-a)*(if e ⊆ Aᶜ then (1:ℝ) else 0) := by
    unfold twoClass
    simp only [← subset_compl_iff_disjoint_right]
    by_cases h : e ⊆ A
    · have hn : ¬e ⊆ Aᶜ := by
        intro g
        have z := disjoint_self.mp ((subset_compl_iff_disjoint_right.mp g).mono_right h)
        have := (mem_powersetCard.mp he).2
        simp [z] at this
      simp [h,hn]
    · by_cases g : e ⊆ Aᶜ <;> simp [h,g]
  have card : (Aᶜ ∩ T).card = 6 - (A ∩ T).card := by
    rw [inter_comm, ← sdiff_eq_inter_compl, card_sdiff, ht, inter_comm]
  rw [sum_congr rfl one, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, count, count,
    card, sum_const, card_powersetCard, ht, nsmul_eq_mul]
  norm_num [Nat.choose]


lemma paired_moment (A : Finset (Fin 10)) (ha : A.card = 4) (a b : ℝ) (j : ℕ) :
    moment 6 j (twoClass Aᶜ ((3*a-1)/2) ((1-4*a+5*b)/2)) =
    (5/2:ℝ)^j * moment 4 j (twoClass A a b) := by
  classical
  unfold moment
  rw [mul_sum]
  refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ (by simp) (by simp) ?_
  · intro t ht
    simp [card_compl, (mem_powersetCard.mp ht).2]
  · intro t ht
    simp [card_compl, (mem_powersetCard.mp ht).2]
  intro t ht
  have h := (mem_powersetCard.mp ht).2
  have hc : tᶜ.card = 4 := by simp [card_compl, h]
  have eq : (Aᶜ ∩ t).card = 2 + (A ∩ tᶜ).card := by
    rw [inter_comm Aᶜ, ← sdiff_eq_inter_compl, card_sdiff, ← sdiff_eq_inter_compl,
      card_sdiff, h, ha, inter_comm t A]
    have hle := (card_le_card (inter_subset_left : A ∩ t ⊆ A)).trans ha.le
    omega
  rw [six_score _ _ h, score_by_intersection _ _ hc, ← mul_pow, eq]
  congr 1
  have bound := (card_le_card (inter_subset_left : A ∩ tᶜ ⊆ A)).trans ha.le
  interval_cases z : (A ∩ tᶜ).card <;> norm_num [Nat.choose] <;> ring

lemma avoid_score {v k : ℕ} {A T : Finset (Fin v)} (ha : A.card ≤ 2) (ht : T.card = k)
    (hk : 2 ≤ k) :
    (∑ f ∈ T.powersetCard 2, twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f) =
      if A ⊆ Tᶜ then (k.choose 2:ℝ) else 0 := by
  classical
  have count (X : Finset (Fin v)) :
      (∑ f ∈ X.powersetCard 2, if f ⊆ A then (1:ℝ) else 0) =
        ((A ∩ X).card.choose 2 : ℝ) := by
    rw [sum_boole, show ((X.powersetCard 2).filter (· ⊆ A)) = (A ∩ X).powersetCard 2 by
      ext f; simp [subset_inter_iff]; tauto, card_powersetCard]
  have inc (f : Finset (Fin v)) :
      (∑ i ∈ A, if ({i} : Finset _) ⊆ f then (1:ℝ) else 0) = ((A ∩ f).card:ℝ) := by
    simp
  have lin : (∑ f ∈ T.powersetCard 2, ((A ∩ f).card:ℝ)) =
      ((A ∩ T).card:ℝ) * (k-1:ℝ) := by
    simp_rw [← inc]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : ({i} : Finset _) ⊆ T
    · rw [sum_boole, card_filter_powersetCard_subset _ _ _ hi (by simp), ht, if_pos hi]
      simp [Nat.cast_sub (by omega : 1 ≤ k)]
    · rw [if_neg hi, zero_mul]
      exact sum_eq_zero fun f hf => if_neg (fun h => hi (h.trans (mem_powersetCard.mp hf).1))
  have one (f : Finset (Fin v)) (hf : f ∈ T.powersetCard 2) :
      twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f =
      1 - (k:ℝ)/2 * ((A ∩ f).card:ℝ) + (k.choose 2:ℝ) * (if f ⊆ A then 1 else 0) := by
    have fc := (mem_powersetCard.mp hf).2
    have df : Disjoint f Aᶜ ↔ f ⊆ A := by rw [← subset_compl_iff_disjoint_right, compl_compl]
    have zf : f ⊆ Aᶜ ↔ (A ∩ f).card = 0 := by
      rw [subset_compl_iff_disjoint_left, disjoint_iff_inter_eq_empty, card_eq_zero]
    unfold twoClass
    simp only [zf, df]
    by_cases h : f ⊆ A
    · rw [inter_eq_right.mpr h, fc]; simp only [if_pos h]
      norm_num
    · have hl := card_le_card (inter_subset_right : A ∩ f ⊆ f)
      have ne : (A ∩ f).card ≠ 2 := fun he => h (by
        have eq := eq_of_subset_of_card_le (inter_subset_right : A ∩ f ⊆ f) (by omega)
        rw [← eq]; exact inter_subset_left)
      simp only [if_neg h]
      have : (A ∩ f).card = 0 ∨ (A ∩ f).card = 1 := by omega
      rcases this with h0|h1 <;> simp [*]
  rw [sum_congr rfl one, sum_add_distrib, sum_sub_distrib, ← mul_sum, lin, ← mul_sum, count,
    sum_const, card_powersetCard, ht, nsmul_eq_mul, mul_one]
  have hl := (card_le_card (inter_subset_left : A ∩ T ⊆ A)).trans ha
  simp only [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty, ← card_eq_zero]
  interval_cases h : (A ∩ T).card <;> norm_num [Nat.cast_choose_two] <;> ring

lemma complement_bound {v k : ℕ} {c : ℝ} (hk : 2 ≤ k) (hv : k ≤ v)
    (small : c ∈ admissible v k) : c ∈ admissible v (v-k) := by
  classical
  intro w
  let M : ℝ := k.choose 2
  have mp : 0 < M := by dsimp [M]; exact_mod_cast Nat.choose_pos hk
  let E := (univ : Finset (Fin v)).powersetCard 2
  let u := fun f => ∑ e ∈ E, w e * twoClass eᶜ (1-(k:ℝ)/2) (1-k+M) f
  have lift (j : ℕ) : moment k j u = M^j * moment (v-k) j w := by
    unfold moment
    rw [mul_sum]
    refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ (by simp) (by simp) ?_
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2]
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2, Nat.sub_sub_self hv]
    intro t ht
    rw [← mul_pow]
    congr 1
    dsimp [u]
    rw [sum_comm]
    have sub : (E.filter (· ⊆ tᶜ)) = tᶜ.powersetCard 2 := by
      ext e; simp [E, and_comm]
    calc
      _ = ∑ e ∈ E, if e ⊆ tᶜ then M * w e else 0 := by
        refine sum_congr rfl fun e he => ?_
        rw [← mul_sum, avoid_score (mem_powersetCard.mp he).2.le (mem_powersetCard.mp ht).2 hk]
        split <;> simp [M,mul_comm]
      _ = _ := by rw [← sum_filter, sub, mul_sum]
  have bound := small u
  rw [lift 2, lift 4] at bound
  apply le_of_mul_le_mul_left _ (show 0 < M^4 by positivity)
  exact bound.trans_eq (by ring)

lemma achieve {v k : ℕ} {c : ℝ} (hc : c ∈ admissible v k)
    {w : Finset (Fin v) → ℝ} (hp : 0 < moment k 2 w)
    (he : c * moment k 2 w ^ 2 ≤ moment k 4 w) :
    IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2) := by
  have hp' := sq_pos_of_pos hp
  have eq := (div_eq_iff hp'.ne').mpr (le_antisymm (hc w) he)
  refine ⟨eq.symm ▸ hc, fun d hd => ?_⟩
  exact (div_le_iff₀ hp').mpr (hd w)



/-- Transfer from the explicitly localized two-variable optimum to arbitrary edge weights.
All polynomials use sums over blocks. -/
def H1 : Prop := ∀ a b c : ℝ,
    (61947916508116005 / 1000000000000000000 : ℝ) < c →
    c < (61947916508116006 / 1000000000000000000 : ℝ) →
    (a - (-29642173779049 / 100000000000000 : ℝ))^2 + (b - (17731917472061 / 100000000000000 : ℝ))^2 < 1/10000000000000000 →
    (15*(6*b)^4 + 80*(3*a+3*b)^4 + 90*(1+4*a+b)^4 + 24*(3+3*a)^4 + 6^4) = c * (15*(6*b)^2 + 80*(3*a+3*b)^2 + 90*(1+4*a+b)^2 + 24*(3+3*a)^2 + 6^2)^2 →
    (∀ x y : ℝ, (15*(6*y)^4 + 80*(3*x+3*y)^4 + 90*(1+4*x+y)^4 + 24*(3+3*x)^4 + 6^4) ≤
      c * (15*(6*y)^2 + 80*(3*x+3*y)^2 + 90*(1+4*x+y)^2 + 24*(3+3*x)^2 + 6^2)^2) →
    ∀ w : Finset (Fin 10) → ℝ, moment 4 4 w ≤ c * moment 4 2 w ^ 2

/-- Other small cases in the parent range. -/
def H2 : Prop := ∀ v k : ℕ, 2 ≤ k → k ≤ v → v ≤ 12 →
    (v = 10 → k ≠ 4 ∧ k ≠ 6) →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2)

/-- The larger instances in the parent range. -/
def H3 : Prop := ∀ v k : ℕ, 2 ≤ k → k ≤ v → 13 ≤ v →
    (k < 3 ∨ v - 2 < 4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2) →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2)

/-- The explicit interval is unconditional for the profile maximum. -/
lemma sharp_profile (A : Finset (Fin 10)) (ha : A.card = 4) :
    ∃ a b c : ℝ, (61947916508116005 / 1000000000000000000 : ℝ) < c ∧ c < (61947916508116006 / 1000000000000000000 : ℝ) ∧
      (a - (-29642173779049 / 100000000000000 : ℝ))^2 + (b - (17731917472061 / 100000000000000 : ℝ))^2 < 1/10000000000000000 ∧
      moment 4 4 (twoClass A a b) = c * moment 4 2 (twoClass A a b)^2 ∧
      ∀ u v : ℝ, moment 4 4 (twoClass A u v) ≤ c * moment 4 2 (twoClass A u v)^2 := by
  obtain ⟨a,b,top⟩ := profile_maximum A ha
  have lower := lt_of_lt_of_le (trial A ha) (top _ _)
  refine ⟨a,b,_,lower,profile_upper A ha a b,localize A ha a b lower,?_,fun u v => ?_⟩
  · exact ((div_eq_iff (sq_pos_of_pos (ten_positive A ha a b)).ne').mp rfl)
  · exact (div_le_iff₀ (sq_pos_of_pos (ten_positive A ha u v))).mp (top u v)

lemma ten_and_six (lift : H1) (k : ℕ) (hk : k = 4 ∨ k = 6) :
    ∃ (A : Finset (Fin 10)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible 10 k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 10))) (n := 4) (by simp)
  obtain ⟨a,b,c,hl,hu,near,hit,best⟩ := sharp_profile A ha
  have hc : c ∈ admissible 10 4 := by
    apply lift a b c hl hu near
    · simpa only [ten_moment A ha] using hit
    · intro u v
      simpa only [ten_moment A ha] using best u v
  have hp := ten_positive A ha a b
  rcases hk with rfl | rfl
  · exact ⟨A,a,b,hp,achieve hc hp hit.ge⟩
  · have hc' : c ∈ admissible 10 6 := complement_bound (v := 10) (k := 4) (by decide) (by decide) hc
    refine ⟨Aᶜ,(3*a-1)/2,(1-4*a+5*b)/2,?_,?_⟩
    · rw [paired_moment A ha]
      positivity
    · apply achieve hc'
      · rw [paired_moment A ha]
        positivity
      · rw [paired_moment A ha, paired_moment A ha, hit]
        exact le_of_eq (by ring)

theorem main : H1 → H2 → H3 → OMA.R_mo_506044_R2.H1 := by
  intro lift small large v k hk hv region
  by_cases big : 13 ≤ v
  · exact large v k hk hv big region
  by_cases ten : v = 10 ∧ (k = 4 ∨ k = 6)
  · obtain ⟨rfl,which⟩ := ten
    exact ten_and_six lift k which
  exact small v k hk hv (by omega) (by omega)

end OMA.R_mo_506044_R2_H1_R2
