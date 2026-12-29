import OMAStatements.S_mo_289250

open Real Set Filter Topology OMA.S_mo_289250
noncomputable section
namespace CurveComparison

-- 换元 t = cot θ 后，原方程给出左导数。记 g = 1-y+t(1-x)，则 g′ = v = 1-x，v′ = -F/5。
def Jet (f v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧ ∀ t ∈ Ioc a b, HasDerivWithinAt f (v t) (Iic t) t

variable {f v g u F : ℝ → ℝ} {a b d e T q c : ℝ}

lemma Jet.cut (h : Jet f v a b) (l : a ≤ d) (r : e ≤ b) : Jet f v d e :=
  ⟨h.1.mono (Icc_subset_Icc l r), fun t ht => h.2 t ⟨l.trans_lt ht.1, ht.2.trans r⟩⟩

lemma Jet.sub (h : Jet f v a b) (k : Jet g u a b) :
    Jet (fun t => f t - g t) (fun t => v t - u t) a b :=
  ⟨h.1.sub k.1, fun t ht => (h.2 t ht).sub (k.2 t ht)⟩

lemma Jet.scale (h : Jet f v a b) (z : ℝ) :
    Jet (fun t => f t / z) (fun t => v t / z) a b :=
  ⟨h.1.div_const _, fun t ht => (h.2 t ht).div_const z⟩

lemma Jet.inc (h : Jet f v a b) (hab : a ≤ b) (hv : ∀ t ∈ Ioc a b, 0 ≤ v t) :
    f a ≤ f b := by
  have hm : MapsTo (fun x : ℝ => -x) (Icc (-b) (-a)) (Icc a b) := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd : ∀ x ∈ Ico (-b) (-a), HasDerivWithinAt (fun z => f (-z)) (v (-x) * (-1))
      (Ici x) x := by
    intro x hx
    exact (h.2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
      (h := fun z : ℝ => -z) (hasDerivAt_id' x).neg.hasDerivWithinAt
      (fun y hy => show -y ≤ -x from neg_le_neg (show x ≤ y from hy))
  have H := image_le_of_deriv_right_le_deriv_boundary
    (h.1.comp (continuous_neg.continuousOn) hm) hd
    (B := fun _ => f b) (B' := fun _ => 0) (by simp)
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
    (by
      intro x hx
      simp only [mul_neg, mul_one, neg_nonpos]
      exact hv _ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (x := -a) ⟨neg_le_neg hab, le_rfl⟩
  simpa using H

lemma Jet.bound (h : Jet f v a b) (hab : a ≤ b) (z : ℝ) (hv : ∀ t ∈ Ioc a b, z ≤ v t) :
    f a + z * (b-a) ≤ f b := by
  have j : Jet (fun t => z * t) (fun _ => z) a b := by
    refine ⟨by fun_prop, fun t _ => ?_⟩
    simpa using ((hasDerivAt_id' t).const_mul z).hasDerivWithinAt (s := Iic t)
  have H := (h.sub j).inc hab (fun t ht => sub_nonneg.mpr (hv t ht))
  linarith

lemma Jet.dec (h : Jet f v a b) (hab : a ≤ b) (hv : ∀ t ∈ Ioc a b, v t ≤ 0) :
    f b ≤ f a := by
  have j : Jet (fun t => -f t) (fun t => -v t) a b :=
    ⟨h.1.neg, fun t ht => (h.2 t ht).neg⟩
  exact neg_le_neg_iff.mp (j.inc hab (fun t ht => neg_nonneg.mpr (hv t ht)))

-- 连续函数首次到达非正半轴的位置。
lemma contact (h : ContinuousOn f (Icc a b)) (ha : 0 < f a) (hb : f b ≤ 0)
    (hab : a ≤ b) :
    ∃ s ∈ Ioc a b, f s = 0 ∧ ∀ t ∈ Icc a s, 0 ≤ f t := by
  have hc := h.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc.of_isClosed_subset hc inter_subset_left).exists_isLeast
    ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have he : f s ≤ 0 := hs.2
  have hs' : a < s := lt_of_le_of_ne hs.1.1 (by rintro rfl; linarith)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hs'.le
    (h.mono (Icc_subset_Icc_right hs.1.2)) (show (0 : ℝ) ∈ Icc (f s) (f a) from ⟨he, ha.le⟩)
  have hz' : s ≤ z := hmin ⟨⟨hz.1, hz.2.trans hs.1.2⟩, show f z ≤ 0 from hz0.le⟩
  have eq : f s = 0 := (hz.2.antisymm hz') ▸ hz0
  refine ⟨s, ⟨hs', hs.1.2⟩, eq, fun t ht => ?_⟩
  by_contra! hn
  have : s ≤ t := hmin ⟨⟨ht.1, ht.2.trans hs.1.2⟩, show f t ≤ 0 from hn.le⟩
  rw [ht.2.antisymm this, eq] at hn
  exact lt_irrefl _ hn

-- 正函数 F 是 dx/dt 的五倍。曲率公式中的最大值等价于两个上界，且至少一个取等。
def Rate (a b t g F : ℝ) : Prop :=
  0 < F ∧ F * g * t^2 ≤ a + b*t^2 ∧ F * (g+1-2*t) ≤ b ∧
    (F * g * t^2 = a + b*t^2 ∨ F * (g+1-2*t) = b)

structure Flow (a b T q : ℝ) (g v F : ℝ → ℝ) : Prop where
  gj : Jet g v 0 T
  vj : Jet v (fun t => -F t / 5) 0 T
  rate : ∀ t ∈ Ioc 0 T, Rate a b t (g t) (F t)
  ge : g T = q * (1+T)
  ve : v T = q

def angle (t : ℝ) := π/2 - arctan t

def gap (x y : ℝ → ℝ) (t : ℝ) := 1 - y (angle t) + t * (1 - x (angle t))
def vel (x : ℝ → ℝ) (t : ℝ) := 1 - x (angle t)

def curv (a b x y θ : ℝ) :=
  max (((1-x)*cos θ + (1-y)*sin θ) / (a/5/cos θ^2 + b/5/sin θ^2))
    ((-(1+x)*cos θ + (2-y)*sin θ) / (b/5/sin θ^2))

def speed (κ : ℝ → ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) :=
  5 * sin (angle t) / κ (x (angle t)) (y (angle t)) (angle t) / (1+t^2)

set_option maxHeartbeats 1200000 in
lemma rate_aux {t x y S K : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hp : 0 < S) (hu : S^2 * (1+t^2) = 1) (hk : 0 < K)
    (he : K = max (((1-x)*(t*S)+(1-y)*S)/(a/5/(t*S)^2 + b/5/S^2))
      ((-(1+x)*(t*S)+(2-y)*S)/(b/5/S^2))) :
    Rate a b t (1-y+t*(1-x)) (5*S/K/(1+t^2)) := by
  let G := 1-y+t*(1-x)
  have h' : K = max (5*S/(1+t^2) * G * t^2 / (a+b*t^2))
      (5*S/(1+t^2) * (G+1-2*t) / b) := by
    rw [he]
    congr 1
    · dsimp [G]
      field_simp
      linear_combination (1-x)*t*hu + (1-y)*hu
    · dsimp [G]
      field_simp
      linear_combination (2-y-t*(1+x))*hu
  have r : 5*S/K/(1+t^2) = (5*S/(1+t^2))/K := by ring
  rw [r]
  unfold Rate
  change 0 < _ ∧ _ * G * _ ≤ _ ∧ _ * (G+1-2*t) ≤ _ ∧
    (_ * G * _ = _ ∨ _ * (G+1-2*t) = _)
  generalize hL : 5*S/(1+t^2) = L at h' ⊢
  have hpL : 0 < L := hL ▸ (by positivity : 0 < 5*S/(1+t^2))
  simp only [div_mul_eq_mul_div, div_le_iff₀ hk, div_eq_iff hk.ne']
  have hab : 0 < a+b*t^2 := by positivity
  have hu₁ := (div_le_iff₀ hab).mp (h' ▸ le_max_left _ _ : _ ≤ K)
  have hu₂ := (div_le_iff₀ hb).mp (h' ▸ le_max_right _ _ : _ ≤ K)
  refine ⟨by positivity, by linarith, by linarith, ?_⟩
  rcases max_choice (L*G*t^2/(a+b*t^2)) (L*(G+1-2*t)/b) with m|m
  · left
    linarith [(div_eq_iff hab.ne').mp (h'.trans m).symm]
  · right
    linarith [(div_eq_iff hb.ne').mp (h'.trans m).symm]

lemma toFlow {x y : ℝ → ℝ} {w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsCurve (curv a b) (angle T) w x y) :
    Flow a b T (1-w) (gap x y) (vel x) (speed (curv a b) x y) := by
  obtain ⟨hx, hy, cx, cy, ode⟩ := h
  have ca : Continuous angle := by unfold angle; fun_prop
  have ma : Antitone angle := fun _ _ h => sub_le_sub_left (arctan_strictMono.monotone h) _
  have hm : MapsTo angle (Icc 0 T) (Icc (angle T) (π/2)) :=
    fun t ht => ⟨ma ht.2, sub_le_self _ (arctan_nonneg.mpr ht.1)⟩
  have Cx : ContinuousOn (fun t => x (angle t)) (Icc 0 T) := cx.comp ca.continuousOn hm
  have Cy : ContinuousOn (fun t => y (angle t)) (Icc 0 T) := cy.comp ca.continuousOn hm
  have he (t : ℝ) : cos (angle t) = t * sin (angle t) := by
    rw [angle, cos_pi_div_two_sub, sin_pi_div_two_sub]
    exact (div_eq_iff (cos_arctan_pos t).ne').mp (by rw [← tan_eq_sin_div_cos, tan_arctan])
  have hj (t : ℝ) (ht : t ∈ Ioc 0 T) := ode (angle t)
    ⟨ma ht.2, sub_lt_self _ (arctan_pos.mpr ht.1)⟩
  have hd (t : ℝ) : HasDerivWithinAt angle (-(1/(1+t^2))) (Iic t) t :=
    ((hasDerivAt_arctan t).const_sub _).hasDerivWithinAt
  have mm (t : ℝ) : MapsTo angle (Iic t) (Ici (angle t)) := fun _ hz => ma hz
  have hv : Jet (vel x) (fun t => -speed (curv a b) x y t / 5) 0 T := by
    refine ⟨continuousOn_const.sub Cx, fun t ht => ?_⟩
    apply ((((hj t ht).2.1.comp t (hd t) (mm t)).const_sub 1)).congr_deriv
    unfold speed
    ring
  refine ⟨⟨(continuousOn_const.sub Cy).add (continuousOn_id.mul hv.1), ?_⟩,
    hv, ?_, by simp [gap, hx, hy]; ring, by simp [vel, hx]⟩
  · intro t ht
    apply ((((hj t ht).2.2.comp t (hd t) (mm t)).const_sub 1).add
      ((hasDerivAt_id' t).hasDerivWithinAt.fun_mul (hv.2 t ht))).congr_deriv
    rw [he]
    unfold speed
    ring
  · intro t ht
    have hp : 0 < sin (angle t) := by rw [angle, sin_pi_div_two_sub]; exact cos_arctan_pos _
    apply rate_aux ha hb ht.1 hp _ (hj t ht).1
    · unfold curv
      rw [he]
    · have hs := sin_sq_add_cos_sq (angle t)
      rw [he] at hs
      linarith

lemma Flow.vanti (h : Flow a b T q g v F) : AntitoneOn v (Icc 0 T) :=
  fun _ hx _ hy hxy => (h.vj.cut hx.1 hy.2).dec hxy fun t ht => by
    linarith [(h.rate t ⟨hx.1.trans_lt ht.1, ht.2.trans hy.2⟩).1]

lemma Flow.vlower (h : Flow a b T q g v F) {t : ℝ} (ht : t ∈ Icc 0 T) : q ≤ v t := by
  rw [← h.ve]
  exact h.vanti ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2

lemma Flow.gmono (h : Flow a b T q g v F) (hq : 0 ≤ q) : MonotoneOn g (Icc 0 T) :=
  fun _ hx _ hy hxy => (h.gj.cut hx.1 hy.2).inc hxy fun _ ht =>
    hq.trans (h.vlower ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩)

lemma Rate.low {t z R : ℝ} (h : Rate a b t z R) (ha : 0 < a) (_hb : 0 < b)
    (ht : t ≤ 1/2) : R * (z+1-2*t) = b := by
  rcases h.2.2.2 with h'|h'
  · have : R*z ≤ b := by nlinarith [h.2.2.1, h.1]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  · exact h'

lemma Rate.high {t z R : ℝ} (h : Rate c 1 t z R) (hc : 0 < c) (ht : 1/2 ≤ t) :
    1 ≤ R*z := by
  rcases h.2.2.2 with h'|h'
  · by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg t)]
  · nlinarith [h.1]

lemma Flow.half (h : Flow c 1 T q g v F) (hT : 1 ≤ T) (hc : 0 < c) (hq : 0 ≤ q) :
    4/9 ≤ v (1/2) := by
  have low (t : ℝ) (ht : t ∈ Ioc (1/2) 1) : (1:ℝ) ≤ F t * (2*q) := by
    have ht' : t ∈ Ioc 0 T := ⟨by linarith [ht.1], ht.2.trans hT⟩
    have h1 := (h.gj.cut ht'.1.le (le_refl T)).bound ht'.2 q
      (fun _ hs => h.vlower ⟨ht'.1.le.trans hs.1.le,hs.2⟩)
    rw [h.ge] at h1
    have h2 : g t ≤ 2*q := by nlinarith [ht.2]
    exact ((h.rate t ht').high hc ht.1.le).trans
      (mul_le_mul_of_nonneg_left h2 (h.rate t ht').1.le)
  have hq' : 0 < q := lt_of_le_of_ne hq (by
    intro hz; have H := low 1 ⟨by norm_num,le_rfl⟩; rw [← hz] at H; norm_num at H)
  have j : Jet (fun t => v t * (2*q)) (fun t => -F t / 5 * (2*q)) (1/2) 1 :=
    ⟨(h.vj.1.mono (Icc_subset_Icc (by norm_num) hT)).mul continuousOn_const,
      fun t ht => ((h.vj.cut (by norm_num : (0:ℝ) ≤ 1/2) hT).2 t ht).mul_const _⟩
  have j' : Jet (fun t => -(v t * (2*q))) (fun t => -(-F t / 5 * (2*q))) (1/2) 1 :=
    ⟨j.1.neg, fun t ht => (j.2 t ht).neg⟩
  have H := j'.bound (by norm_num) (1/5) (fun t ht => by linarith [low t ht])
  by_contra! hn
  nlinarith [h.vlower (show (1:ℝ) ∈ Icc 0 T from ⟨by norm_num,hT⟩),
    sq_nonneg (q-2/9), mul_lt_mul_of_pos_right hn hq']

variable {D V U : ℝ → ℝ} {s G : ℝ}

-- 在两个子区间上分别用切线给出倒数的下界，再用权重 1 和 1/2-t 积分。
def lower (G H t : ℝ) := (2*H-G-14/9*(1/2-t))/(5*H^2)
def prim (G H t : ℝ) := ((G-2*H)*(1/2-t)+7/9*(1/2-t)^2)/(5*H^2)
def moment (G H t : ℝ) := ((G-2*H)*(1/2-t)^2/2+14/27*(1/2-t)^3)/(5*H^2)

lemma tangent {R H t : ℝ} (hH : 0 < H) (h : 0 < G+14/9*(1/2-t))
    (hr : 1 ≤ 5*R*(G+14/9*(1/2-t))) : lower G H t ≤ R := by
  apply (div_le_iff₀ (by positivity : 0 < 5*H^2)).mpr
  apply le_of_mul_le_mul_right _ h
  nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg H),
    sq_nonneg (H-(G+14/9*(1/2-t)))]

lemma estimate (j : Jet D V 0 (1/2)) (k : Jet V U 0 (1/2)) (hg : 0 < G)
    (hu : ∀ t ∈ Ioc (0:ℝ) (1/2), 1 ≤ 5*U t*(G+14/9*(1/2-t)))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) (hd : 0 < d) (he : 0 < e) :
    prim G d b - prim G d a ≤ V b - V a ∧
    moment G e b - moment G e a ≤
      D b + (1/2-b)*V b - (D a + (1/2-a)*V a) := by
  have low (t : ℝ) (ht : t ∈ Ioc a b) (H : ℝ) (hp : 0 < H) : lower G H t ≤ U t :=
    tangent hp (by linarith [ht.2]) (hu t ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)
  have P : Jet (prim G d) (lower G d) a b := by
    refine ⟨by unfold prim; fun_prop, fun t _ => ?_⟩
    have z := (hasDerivAt_id' t).const_sub (1/2)
    apply (((z.const_mul (G-2*d)).add ((z.fun_pow 2).const_mul (7/9))).div_const
      (5*d^2)).hasDerivWithinAt.congr_deriv
    unfold lower
    ring
  have M : Jet (moment G e) (fun t => (1/2-t)*lower G e t) a b := by
    refine ⟨by unfold moment; fun_prop, fun t _ => ?_⟩
    have z := (hasDerivAt_id' t).const_sub (1/2)
    apply (((((z.fun_pow 2).const_mul (G-2*e)).div_const 2).add
      ((z.fun_pow 3).const_mul (14/27))).div_const (5*e^2)).hasDerivWithinAt.congr_deriv
    unfold lower
    ring
  have N : Jet (fun t => D t + (1/2-t)*V t) (fun t => (1/2-t)*U t) a b := by
    refine ⟨(j.cut ha hb).1.add ((continuousOn_const.sub continuousOn_id).mul (k.cut ha hb).1),
      fun t ht => ?_⟩
    apply (((j.cut ha hb).2 t ht).add (((hasDerivAt_id' t).const_sub (1/2)).hasDerivWithinAt.fun_mul
      ((k.cut ha hb).2 t ht))).congr_deriv
    ring
  constructor
  · linarith [((k.cut ha hb).sub P).inc hab (fun t ht => sub_nonneg.mpr (low t ht d hd))]
  · linarith [(N.sub M).inc hab (fun t ht => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (low t ht e he) (by linarith [ht.2])))]

def baseV (G : ℝ) := 1/30/(G+7/54) + 1/15/(G+14/27)
def baseD (G : ℝ) := 1/360/(G+14/81) + 1/45/(G+91/162)

set_option maxHeartbeats 1200000 in
lemma half_bounds (j : Jet D V 0 (1/2)) (k : Jet V U 0 (1/2)) (hg : 0 < G)
    (hu : ∀ t ∈ Ioc (0:ℝ) (1/2), 1 ≤ 5*U t*(G+14/9*(1/2-t)))
    (hD : 0 ≤ D 0) (hV : V 0 = 0) :
    baseD G ≤ D (1/2) ∧ baseV G ≤ V (1/2) := by
  have h₁ := estimate j k hg hu (a := 0) (b := 1/3) (by norm_num) (by norm_num) (by norm_num)
    (d := G+14/27) (e := G+91/162) (by positivity) (by positivity)
  have h₂ := estimate j k hg hu (a := 1/3) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (d := G+7/54) (e := G+14/81) (by positivity) (by positivity)
  have ep : baseV G = (prim G (G+14/27) (1/3) - prim G (G+14/27) 0) +
      (prim G (G+7/54) (1/2) - prim G (G+7/54) (1/3)) := by
    unfold baseV prim
    field_simp
    ring
  have em : baseD G = (moment G (G+91/162) (1/3) - moment G (G+91/162) 0) +
      (moment G (G+14/81) (1/2) - moment G (G+14/81) (1/3)) := by
    unfold baseD moment
    field_simp
    ring
  constructor
  · linarith only [em,h₁.2,h₂.2,hD,hV]
  · linarith only [ep,h₁.1,h₂.1,hV]

def cost (t : ℝ) := 7/50*(1-t)^3/(t*(1+t))
def midV (s G : ℝ) := baseV G + (s-1/2)/(5*G)
def midD (s G : ℝ) := baseD G + (s-1/2)*baseV G + (s-1/2)^2/(10*G)

-- 代入 x = (2s-1)/(2-2s) 并清除分母后，所得多项式的系数均为正。
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma margin_aux (x : ℝ) (hx : 0 < x) :
    let W := 4*x*(1+x)/(3+4*x)
    let L := x/(2*(1+x))
    7/100/(1+x)/(1+2*x)/(3+4*x) <
      (baseD W + L * baseV W + L^2/(10*W)) * (baseV W + L/(5*W)) := by
  dsimp only [baseD, baseV]
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

lemma margin (hs : 1/2 < s) (hs' : s < 1) (he : (1-s^2)*G = 2*s-1) :
    cost s < midD s G * midV s G := by
  let x := (2*s-1)/(2-2*s)
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  have es : s = (1+2*x)/(2*(1+x)) := by
    apply (eq_div_iff (by positivity : (2:ℝ)*(1+x) ≠ 0)).mpr
    have h : 0 < 2-2*s := by linarith
    have heq : x*(2-2*s) = 2*s-1 := div_mul_cancel₀ _ h.ne'
    linarith only [heq]
  have eg : G = 4*x*(1+x)/(3+4*x) := by
    rw [es] at he
    field_simp at he
    field_simp
    linarith
  have el : s-1/2 = x/(2*(1+x)) := by rw [es]; field_simp; ring
  have ec : cost s = 7/100/(1+x)/(1+2*x)/(3+4*x) := by
    rw [es, cost]
    field_simp
    ring
  unfold midD midV
  rw [ec, el, eg]
  exact margin_aux x hx

lemma middle (j : Jet D V (1/2) s) (k : Jet V U (1/2) s) (_hg : 0 < G)
    (hs : 1/2 < s) (hu : ∀ t ∈ Ioc (1/2) s, 1/(5*G) ≤ U t)
    (hD : baseD G ≤ D (1/2)) (hV : baseV G ≤ V (1/2)) :
    midD s G ≤ D s ∧ midV s G ≤ V s := by
  have vb (t : ℝ) (ht : t ∈ Icc (1/2) s) :
      baseV G + 1/(5*G)*(t-1/2) ≤ V t :=
    (add_le_add_left hV _).trans ((k.cut le_rfl ht.2).bound ht.1 _ fun y hy =>
      hu y ⟨hy.1,hy.2.trans ht.2⟩)
  have p : Jet (fun t => (t-1/2)*baseV G + (t-1/2)^2/(10*G))
      (fun t => baseV G + 1/(5*G)*(t-1/2)) (1/2) s := by
    refine ⟨by fun_prop, fun t _ => ?_⟩
    have z := (hasDerivAt_id' t).sub_const (1/2)
    apply ((z.mul_const (baseV G)).add ((z.fun_pow 2).div_const (10*G))).hasDerivWithinAt.congr_deriv
    ring
  constructor
  · unfold midD
    have H := (j.sub p).inc hs.le (fun t ht => sub_nonneg.mpr (vb t ⟨ht.1.le,ht.2⟩))
    simp only [sub_self, zero_mul, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, add_zero, sub_zero] at H
    linarith only [H, hD]
  · unfold midV
    convert vb s ⟨hs.le,le_rfl⟩ using 1
    ring

-- 通过配方，给出与两条曲线无关的 D·V 下降量上界。
set_option maxHeartbeats 1000000 in
lemma rate_product {t A B R S : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (hc : 0 < c) (hc' : c < 1) (h : Rate 1 c t A R) (k : Rate c 1 t B S)
    (hAB : B ≤ A) :
    -((1-t)^2/(5*t^2)) ≤ (A-B)/(1-c)*((-R/5 - -S/5)/(1-c)) := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < 1-c := by linarith
  have hb : 0 < B := pos_of_mul_pos_right (by linarith [k.high hc ht] : 0 < S*B) k.1.le
  have ha := hb.trans_le hAB
  rcases k.2.2.2 with e|e
  · have sq : (A-B)*((1+c*t^2)*B-(c+t^2)*A) ≤ (1-c)^2*(1-t)^2*A*B := by
      have m : 0 ≤ c*(1-t^2)*(A-B)^2 := by
        have : 0 ≤ 1-t^2 := by nlinarith
        positivity
      have n : 0 ≤ c*(1-c)*(1-t)^2*(A-B)^2 := by positivity
      have p : 0 ≤ c*(1+t)^2*(A-B)^2 := by positivity
      have w := sq_nonneg ((1-c)*(1-t)*B - (t+c*(1-t)/2)*(A-B))
      nlinarith only [m,n,p,w, mul_nonneg hc.le (mul_nonneg (sq_nonneg (1-t)) (sq_nonneg (A-B))), mul_nonneg hc.le (sq_nonneg (A-B)),
        mul_nonneg hc.le (mul_nonneg (sq_nonneg t) (sq_nonneg (A-B)))]
    have h₁ := mul_le_mul_of_nonneg_right h.2.1 hb.le
    have h₂ := mul_le_mul_of_nonneg_left (show (R-S)*t^2*(A*B) ≤
        (1+c*t^2)*B-(c+t^2)*A by linarith only [h₁, congrArg (fun z => z*A) e])
        (sub_nonneg.mpr hAB)
    field_simp
    apply le_of_mul_le_mul_right _ (mul_pos ha hb)
    linarith only [sq,h₂]
  · have H : 0 < B+1-2*t := pos_of_mul_pos_right (by linarith : 0 < S*(B+1-2*t)) k.1.le
    have hr : R ≤ S := by
      apply le_of_mul_le_mul_right _ H
      nlinarith [h.2.2.1,h.1]
    exact le_trans (neg_nonpos.mpr (by positivity))
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hAB) hd.le) (div_nonneg (by linarith) hd.le))

def costD (t : ℝ) :=
  (7/50*(3*(1-t)^2*(-1))*(t*(1+t))-7/50*(1-t)^3*(1*(1+t)+t*1))/(t*(1+t))^2

lemma cost_jet (hs : 1/2 ≤ s) : Jet cost costD s T := by
  have hp (t : ℝ) (ht : s ≤ t) : 0 < t := by linarith
  constructor
  · unfold cost
    exact (by fun_prop : ContinuousOn (fun t : ℝ => 7/50*(1-t)^3) (Icc s T)).div
      (by fun_prop) fun t ht => by have := hp t ht.1; positivity
  · intro t ht
    have h := hp t ht.1.le
    have i := (hasDerivAt_id' t)
    apply ((((i.const_sub 1).fun_pow 3).const_mul (7/50)).fun_div
      (i.fun_mul (i.const_add 1)) (by dsimp; positivity)).hasDerivWithinAt.congr_deriv
    unfold costD
    ring

lemma cost_bound {t : ℝ} (h : 1/2 ≤ t) (h' : t ≤ 1) :
    costD t ≤ -((1-t)^2/(5*t^2)) := by
  have ht : 0 < t := by linarith
  have hq : 0 ≤ -3*t^2+8*t-3 := by nlinarith
  unfold costD
  field_simp
  nlinarith only [mul_nonneg hq (sq_nonneg (1-t))]

lemma finish_product (hs : 1/2 < s) (hst : s ≤ T) (ht : T ≤ 1)
    (j : Jet D V s T) (k : Jet V U s T)
    (hu : ∀ t ∈ Ioc s T, -((1-t)^2/(5*t^2)) ≤ D t * U t)
    (h : cost s < D s * V s) : 0 < D T * V T := by
  have p : Jet (fun t => D t * V t) (fun t => V t * V t + D t * U t) s T :=
    ⟨j.1.mul k.1, fun t h => (j.2 t h).fun_mul (k.2 t h)⟩
  have hh := (p.sub (cost_jet hs.le)).inc hst (fun t ht' => sub_nonneg.mpr
    ((cost_bound (hs.trans ht'.1).le (ht'.2.trans ht)).trans
      ((hu t ht').trans (le_add_of_nonneg_left (mul_self_nonneg _)))))
  have hf : 0 ≤ cost T := by
    have : 0 < T := by linarith
    have : 0 ≤ 1-T := by linarith
    unfold cost
    positivity
  linarith

-- 题设未要求 t = 0 处的曲率为正。若 g(0)+1 非正，考察 (v-v(0)+ε)(g+1-2t)
-- 的导数可知这个乘积在零点右侧为负，与两因子均为正矛盾。
lemma Flow.start (h : Flow c 1 T q g v F) (hT : 1 ≤ T) (hc : 0 < c) :
    0 < g 0 + 1 := by
  have hT' : 0 < T := by linarith
  let z := 1 / (10*(|v 0 - 2| + 1))
  have hz : 0 < z := by unfold z; positivity
  have hsmall : z*(v 0-2) < 1/5 := by
    unfold z
    have hp : 0 < |v 0-2|+1 := by positivity
    field_simp
    linarith [le_abs_self (v 0-2), abs_nonneg (v 0-2)]
  have cv : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
    have H := h.vj.1 0 ⟨le_rfl,hT'.le⟩
    exact H.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hT')
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < v t-v 0+z ∧
      (v t-v 0+z)*(v t-2) < 1/5 := by
    have p := (cv.sub_const (v 0)).add_const z
    exact (p.eventually (lt_mem_nhds (by simpa using hz : 0 < v 0-v 0+z))).and
      ((p.mul (cv.sub_const 2)).eventually
        (gt_mem_nhds (by simpa using hsmall : (v 0-v 0+z)*(v 0-2) < 1/5)))
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  let b := min r (1/2)
  have hb : 0 < b := lt_min hr (by norm_num)
  have hb' : b ≤ 1/2 := min_le_right _ _
  have hbt : b ≤ T := by linarith
  have j := h.gj.cut (le_refl 0) hbt
  have k := h.vj.cut (le_refl 0) hbt
  have E (t : ℝ) (ht : t ∈ Ioc 0 b) := (h.rate t ⟨ht.1, ht.2.trans hbt⟩).low hc
    (by norm_num) (ht.2.trans hb')
  have P : Jet (fun t => (v t-v 0+z)*(g t+1-2*t))
      (fun t => -1/5+(v t-v 0+z)*(v t-2)) 0 b := by
    refine ⟨((k.1.sub continuousOn_const).add continuousOn_const).mul
      ((j.1.add continuousOn_const).sub (by fun_prop)), fun t ht => ?_⟩
    apply ((((k.2 t ht).sub_const (v 0)).add_const z).fun_mul (((j.2 t ht).add_const 1).sub
      ((hasDerivAt_id' t).const_mul 2).hasDerivWithinAt)).congr_deriv
    simp only [Pi.sub_apply]
    linarith only [E t ht]
  have small (t : ℝ) (ht : t ∈ Ioc 0 b) : 0 < v t-v 0+z ∧ (v t-v 0+z)*(v t-2) < 1/5 :=
    hr' (show t ∈ Ioc 0 r from ⟨ht.1,ht.2.trans (min_le_left _ _)⟩)
  have H := P.dec hb.le fun t ht => by linarith [(small t ht).2]
  have hpb : 0 < g b+1-2*b := pos_of_mul_pos_right
    (by linarith [E b ⟨hb,le_rfl⟩] : 0 < F b*(g b+1-2*b)) (h.rate b ⟨hb,hbt⟩).1.le
  have H' := (mul_pos (small b ⟨hb,le_rfl⟩).1 hpb).trans_le H
  simp only [sub_self, zero_add, mul_zero, sub_zero] at H'
  exact pos_of_mul_pos_right H' hz.le

lemma low_sign (j : Jet D V 0 (1/2)) (k : Jet V U 0 (1/2))
    (cg : ContinuousOn g (Icc 0 (1/2))) (hg : ∀ t ∈ Icc (0:ℝ) (1/2), 0 < g t)
    (hU : ∀ t ∈ Ioc (0:ℝ) (1/2), 0 ≤ D t + g t → 0 ≤ U t)
    (hd : 0 ≤ D 0) (hv : V 0 = 0) : ∀ t ∈ Icc (0:ℝ) (1/2), 0 ≤ D t := by
  have claim (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2))
      (hp : ∀ x ∈ Icc 0 t, 0 ≤ D x + g x) : 0 ≤ D t := by
    refine hd.trans ((j.cut le_rfl ht.2).inc ht.1 fun x hx => ?_)
    rw [← hv]
    exact (k.cut le_rfl (hx.2.trans ht.2)).inc hx.1.le fun y hy =>
      hU y ⟨hy.1,hy.2.trans (hx.2.trans ht.2)⟩ (hp y ⟨hy.1.le,hy.2.trans hx.2⟩)
  intro t ht
  apply claim t ht
  intro y hy
  have hy' := hy.2.trans ht.2
  by_contra! hn
  obtain ⟨s,hs,he,hp⟩ := contact ((j.1.add cg).mono (Icc_subset_Icc_right hy'))
    (add_pos_of_nonneg_of_pos hd (hg 0 ⟨le_rfl,by norm_num⟩)) hn.le hy.1
  have hs' : s ∈ Icc (0:ℝ) (1/2) := ⟨hs.1.le,hs.2.trans hy'⟩
  exact (add_pos_of_nonneg_of_pos (claim s hs' hp) (hg s hs')).ne' he

lemma rate_middle {t A B R S : ℝ} (ht : 1/2 ≤ t) (hc : 0 < c) (hc' : c < 1)
    (h : Rate 1 c t A R) (k : Rate c 1 t B S)
    (hAB : B ≤ A) (hs : 2*t-1 ≤ (1-t^2)*B) :
    1/(5*B) ≤ (-R/5 - -S/5)/(1-c) := by
  have hk := k.high hc ht
  have hb : 0 < B := pos_of_mul_pos_right (by linarith : 0 < S*B) k.1.le
  have hm : R*(B+1-2*t) ≤ c := by nlinarith [h.1,h.2.2.1]
  have ht0 : 0 < t := by linarith
  have hn : 1-c ≤ (S-R)*B := by
    rcases k.2.2.2 with e|e
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht0)
      nlinarith only [e,hm,mul_le_mul_of_nonneg_left hs h.1.le,mul_pos hc (sq_pos_of_pos ht0)]
    · have H : 0 < B+1-2*t := pos_of_mul_pos_right (by linarith : 0 < S*(B+1-2*t)) k.1.le
      have hr : R ≤ S := le_of_mul_le_mul_right (by linarith) H
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2*t-1 by linarith)]
  have hd : 0 < 1-c := by linarith
  field_simp
  linarith

-- 在首次满足 (1-t²)g(t) = 2t-1 之前，V 递增。到达该点时 D·V 已大于
-- 余下区间的最大可能下降量，因此 V 不可能回到零。
lemma comparison (hT : 1/2 ≤ T) (hT' : T ≤ 1)
    (j : Jet D V 0 T) (k : Jet V U 0 T) (cg : ContinuousOn g (Icc 0 T))
    (mg : MonotoneOn g (Icc 0 T)) (pg : 0 < g (1/2))
    (hd : 0 ≤ D 0) (hv : V 0 = 0)
    (low : ∀ G, g (1/2) ≤ G → ∀ t ∈ Ioc (0:ℝ) (1/2),
      1 ≤ 5*U t*(G+14/9*(1/2-t)))
    (mid : ∀ t ∈ Ioc (1/2) T, 0 ≤ D t → 2*t-1 ≤ (1-t^2)*g t → 1/(5*g t) ≤ U t)
    (last : ∀ t ∈ Ioc (1/2) T, 0 ≤ D t → -((1-t)^2/(5*t^2)) ≤ D t * U t) :
    0 < V T := by
  have hh : (1/2 : ℝ) ∈ Icc 0 T := ⟨by norm_num,hT⟩
  have h₀ := half_bounds (j.cut le_rfl hT) (k.cut le_rfl hT) pg (low _ le_rfl) hd hv
  have hD : 0 < D (1/2) := lt_of_lt_of_le (by unfold baseD; positivity) h₀.1
  have hV : 0 < V (1/2) := lt_of_lt_of_le (by unfold baseV; positivity) h₀.2
  by_contra! hn
  obtain ⟨r,hr,he,hrv⟩ := contact (k.cut hh.1 le_rfl).1 hV hn hT
  have hrd (t : ℝ) (ht : t ∈ Icc (1/2) r) : 0 ≤ D t :=
    hD.le.trans ((j.cut hh.1 (ht.2.trans hr.2)).inc ht.1 fun y hy =>
      hrv y ⟨hy.1.le,hy.2.trans ht.2⟩)
  have hrg (t : ℝ) (ht : t ∈ Icc (1/2) r) : 0 < g t :=
    pg.trans_le (mg hh ⟨hh.1.trans ht.1,ht.2.trans hr.2⟩ ht.1)
  have ex : ∃ y ∈ Ioc (1/2) r, (1-y^2)*g y - (2*y-1) ≤ 0 := by
    by_contra! H
    have H' := (k.cut hh.1 hr.2).inc hr.1.le (fun t ht => by
      have hp := hrg t ⟨ht.1.le,ht.2⟩
      exact le_trans (by positivity) (mid t ⟨ht.1,ht.2.trans hr.2⟩
        (hrd t ⟨ht.1.le,ht.2⟩) (by linarith [H t ht])))
    linarith
  obtain ⟨y,hy,hyn⟩ := ex
  have cφ : ContinuousOn (fun t => (1-t^2)*g t - (2*t-1)) (Icc (1/2) y) :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
      (cg.mono (Icc_subset_Icc hh.1 (hy.2.trans hr.2)))).sub (by fun_prop)
  obtain ⟨s,hs,hse,hsm⟩ := contact cφ (by norm_num; linarith) hyn hy.1.le
  have hsr := hs.2.trans hy.2
  have hst := hsr.trans hr.2
  have hq := hrg s ⟨hs.1.le,hsr⟩
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne (hst.trans hT') ?_
    intro h
    rw [h] at hse
    norm_num at hse
  have hb := half_bounds (j.cut le_rfl hT) (k.cut le_rfl hT) hq
    (low _ (mg hh ⟨hh.1.trans hs.1.le,hst⟩ hs.1.le)) hd hv
  have hm := middle (j.cut hh.1 hst) (k.cut hh.1 hst) hq hs.1 (fun t ht => by
    have htr : t ∈ Icc (1/2) r := ⟨ht.1.le,ht.2.trans hsr⟩
    refine le_trans ?_ (mid t ⟨ht.1,ht.2.trans hst⟩ (hrd t htr) (by linarith [hsm t ⟨ht.1.le,ht.2⟩]))
    have hp := hrg t htr
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (mg ⟨hh.1.trans ht.1.le, ht.2.trans hst⟩
        ⟨hh.1.trans hs.1.le,hst⟩ ht.2) (by norm_num))) hb.1 hb.2
  have hsx : 0 < s-1/2 := sub_pos.mpr hs.1
  have hp : cost s < D s * V s := (margin hs.1 hs1 (sub_eq_zero.mp hse)).trans_le
    (mul_le_mul hm.1 hm.2 (by unfold midV baseV; positivity) (hrd _ ⟨hs.1.le,hsr⟩))
  have hf := finish_product hs.1 hsr (hr.2.trans hT')
    (j.cut (hh.1.trans hs.1.le) hr.2) (k.cut (hh.1.trans hs.1.le) hr.2)
    (fun t ht => last t ⟨hs.1.trans ht.1,ht.2.trans hr.2⟩
      (hrd _ ⟨hs.1.le.trans ht.1.le,ht.2⟩)) hp
  simp [he] at hf

variable {K : ℝ → ℝ} {L : ℝ}

set_option maxHeartbeats 1200000 in
lemma compareFlows (hT : 1/2 ≤ T) (hT' : T ≤ 1) (hL : 1 ≤ L)
    (hq : 0 ≤ q) (hc : 0 < c) (hc' : c < 1)
    (h : Flow 1 c T q f v F) (k : Flow c 1 L q g u K)
    (hv : v 0 = u 0) : f 0 < g 0 := by
  by_contra! hn
  have ht := hT'.trans hL
  have hδ : 0 < 1-c := by linarith
  -- D 为两条曲线的 g 之差除以 1-c，V 与 U 依次是它的一阶和二阶左导数。
  let D := fun t => (f t-g t)/(1-c)
  let V := fun t => (v t-u t)/(1-c)
  let U := fun t => (-F t/5 - -K t/5)/(1-c)
  have j : Jet D V 0 T := (h.gj.sub (k.gj.cut le_rfl ht)).scale _
  have l : Jet V U 0 T := (h.vj.sub (k.vj.cut le_rfl ht)).scale _
  have hd : 0 ≤ D 0 := div_nonneg (sub_nonneg.mpr hn) hδ.le
  have h0 : V 0 = 0 := by simp [V,hv]
  let H := fun t => g t+1-2*t
  have ha : (0:ℝ) ≤ 1/2 := by norm_num
  have hh := hT.trans ht
  have E (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/2)) : K t * H t = 1 :=
    (k.rate t ⟨ht.1,ht.2.trans hh⟩).low hc (by norm_num) ht.2
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : 0 < H t := by
    rcases ht.1.eq_or_lt with he|he
    · rw [← he]
      simpa [H] using k.start hL hc
    · exact pos_of_mul_pos_right (by rw [E t ⟨he,ht.2⟩]; norm_num : 0 < K t * H t)
        (k.rate t ⟨he,ht.2.trans hh⟩).1.le
  have ch : ContinuousOn H (Icc 0 (1/2)) :=
    ((k.gj.cut le_rfl hh).1.add continuousOn_const).sub (by fun_prop)
  have nn : ∀ t ∈ Icc (0:ℝ) (1/2), 0 ≤ D t := by
    apply low_sign (j.cut le_rfl hT) (l.cut le_rfl hT) ch hp _ hd h0
    intro t ht' hu
    have eh := h.rate t ⟨ht'.1,ht'.2.trans hT⟩
    have hu' := mul_nonneg hδ.le hu
    have heq : (1-c)*D t = f t-g t := mul_div_cancel₀ _ hδ.ne'
    have hs : c*H t ≤ f t+1-2*t := by
      unfold H at *
      linarith only [hu', heq]
    have hk : F t ≤ K t := by
      apply le_of_mul_le_mul_right _ (mul_pos hc (hp t ⟨ht'.1.le,ht'.2⟩))
      linarith only [mul_le_mul_of_nonneg_left hs eh.1.le, eh.2.2.1,
        congrArg (fun z => c*z) (E t ht')]
    exact div_nonneg (by linarith) hδ.le
  have AB (t : ℝ) (hd' : 0 ≤ D t) : g t ≤ f t :=
    sub_nonneg.mp (by simpa using (le_div_iff₀ hδ).mp hd')
  have pg : 0 < g (1/2) := by simpa [H] using hp (1/2) ⟨ha,le_rfl⟩
  have positive : 0 < V T := by
    apply comparison hT hT' j l (k.gj.cut le_rfl ht).1
      ((k.gmono hq).mono (Icc_subset_Icc_right ht)) pg hd h0
    · intro G hG t h'
      have h'' : t ∈ Icc (0:ℝ) (1/2) := ⟨h'.1.le,h'.2⟩
      have eh := h.rate t ⟨h'.1,h'.2.trans hT⟩
      have hF : F t * H t ≤ c := by
        unfold H
        nlinarith only [eh.2.2.1, mul_le_mul_of_nonneg_left (AB t (nn t h'')) eh.1.le]
      have h₁ : 1 ≤ 5 * U t * H t := by
        unfold U
        field_simp
        linarith only [hF,E t h']
      have h₂ : H t ≤ G + 14/9*(1/2-t) := by
        have H₀ := (k.gj.cut h'.1.le hh).bound h'.2 (4/9)
          (fun y hy => (k.half hL hc hq).trans
            (k.vanti ⟨h'.1.le.trans hy.1.le,hy.2.trans hh⟩ ⟨ha,hh⟩ hy.2))
        unfold H
        linarith only [H₀,hG]
      have h₃ : 0 ≤ 5*U t := nonneg_of_mul_nonneg_left (by linarith only [h₁]) (hp t h'')
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ h₃)
    · intro t h' hD hs
      exact rate_middle h'.1.le hc hc' (h.rate t ⟨ha.trans_lt h'.1,h'.2⟩)
        (k.rate t ⟨ha.trans_lt h'.1,h'.2.trans ht⟩) (AB t hD) hs
    · intro t h' hD
      exact rate_product h'.1.le (h'.2.trans hT') hc hc' (h.rate t ⟨ha.trans_lt h'.1,h'.2⟩)
        (k.rate t ⟨ha.trans_lt h'.1,h'.2.trans ht⟩) (AB t hD)
  have hneg : V T ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (h.ve.le.trans (k.vlower ⟨ha.trans hT,ht⟩))) hδ.le
  exact positive.not_ge hneg

end CurveComparison

open CurveComparison

theorem OMA.solution : type_of% @OMA.S_mo_289250.main := by
  intro μ hμ w hw Δ hΔ x₁ y₁ x₂ y₂ h₁ h₂ he
  let c := 1/μ^2
  have hμ' : 1 < μ^2 := by nlinarith
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := (div_lt_one (show (0:ℝ) < μ^2 by linarith)).mpr hμ'
  have e₁ : kappa₁ μ (1/5) = curv 1 c := by
    funext x y θ
    unfold kappa₁ curv c
    have e : (1:ℝ)/5/(μ^2*sin θ^2) = 1/μ^2/5/sin θ^2 := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [e]
  have e₂ : kappa₂ μ (1/5) = curv c 1 := by
    funext x y θ
    unfold kappa₂ curv c
    have e : (1:ℝ)/5/(μ^2*cos θ^2) = 1/μ^2/5/cos θ^2 := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [e]
  let T := tan (π/4-Δ)
  let L := tan (π/4+Δ)
  have hp := Real.pi_pos
  obtain ⟨hl,hu⟩ := hΔ
  have ha : π/4-Δ ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
  have hb : π/4+Δ ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
  have hm : π/4 ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
  have hT : 1/2 ≤ T := by
    have h : π/6 ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
    refine le_trans ?_ (strictMonoOn_tan.monotoneOn h ha (by linarith))
    rw [tan_pi_div_six]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  have hT' : T ≤ 1 := (strictMonoOn_tan.monotoneOn ha hm (by linarith)).trans tan_pi_div_four.le
  have hL : 1 ≤ L := tan_pi_div_four.ge.trans (strictMonoOn_tan.monotoneOn hm hb (by linarith))
  have ea : CurveComparison.angle T = π/4+Δ := by
    unfold CurveComparison.angle T
    rw [arctan_tan ha.1 ha.2]
    ring
  have eb : CurveComparison.angle L = π/4-Δ := by
    unfold CurveComparison.angle L
    rw [arctan_tan hb.1 hb.2]
    ring
  rw [e₁, ← ea] at h₁
  rw [e₂, ← eb] at h₂
  have H := compareFlows hT hT' hL (sub_nonneg.mpr hw.2) hc hc'
    (toFlow (by norm_num) hc h₁) (toFlow hc (by norm_num) h₂)
    (by simp [vel, CurveComparison.angle, he])
  simpa [gap, CurveComparison.angle] using H

end
