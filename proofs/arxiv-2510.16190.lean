import OMAStatements.S_arxiv_2510_16190

open Set

namespace FigureEight

-- 四个和为零的仿射系数中，任意两个的积至多为平方和的四分之一。
private theorem coeff_bound (a b c d : ℝ) (hz : a + b + c + d = 0) :
    4 * a * b ≤ a^2 + b^2 + c^2 + d^2 := by
  have he : (a + b)^2 = (c + d)^2 := by
    rw [show a + b = -(c + d) by linarith, neg_sq]
  linarith only [he, sq_nonneg (a - b), sq_nonneg (c - d)]

-- 将加权距离恒等式用于六条边的平方超额 x² - r²。
set_option maxHeartbeats 800000 in
private theorem square_bound (a b c d r x y z u v q : ℝ)
    (hz : a + b + c + d = 0) (hp : 0 < a^2 + b^2 + c^2 + d^2)
    (he : a*b*x^2 + a*c*y^2 + a*d*z^2 + b*c*u^2 + b*d*v^2 + c*d*q^2 = 0)
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y) (hw : r ≤ z)
    (hu : r ≤ u) (hv : r ≤ v) (hq : r ≤ q) :
    8 * r^2 ≤ x^2 + y^2 + z^2 + u^2 + v^2 + q^2 := by
  let S := a^2 + b^2 + c^2 + d^2
  have term (i j k l t : ℝ) (hs : i + j + k + l = 0)
      (hn : i^2 + j^2 + k^2 + l^2 = S) (ht : r ≤ t) :
      4 * i * j * (t^2 - r^2) ≤ S * (t^2 - r^2) := by
    apply mul_le_mul_of_nonneg_right ((coeff_bound i j k l hs).trans_eq hn)
    exact sub_nonneg.mpr (pow_le_pow_left₀ hr ht 2)
  have h1 := term a b c d x hz rfl hx
  have h2 := term a c b d y (by linarith only [hz]) (by dsimp [S]; ring) hy
  have h3 := term a d b c z (by linarith only [hz]) (by dsimp [S]; ring) hw
  have h4 := term b c a d u (by linarith only [hz]) (by dsimp [S]; ring) hu
  have h5 := term b d a c v (by linarith only [hz]) (by dsimp [S]; ring) hv
  have h6 := term c d a b q (by linarith only [hz]) (by dsimp [S]; ring) hq
  have h0 : (a + b + c + d)^2 * r^2 = 0 := by rw [hz]; ring
  dsimp [S] at h1 h2 h3 h4 h5 h6
  apply le_of_mul_le_mul_left _ hp
  linarith only [he, h0, h1, h2, h3, h4, h5, h6]

private theorem six_distances (r x y z u v q : ℝ)
    (hs : 8 * r^2 ≤ x^2 + y^2 + z^2 + u^2 + v^2 + q^2)
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y) (hz : r ≤ z)
    (hu : r ≤ u) (hv : r ≤ v) (hq : r ≤ q) :
    (5 + Real.sqrt 3) * r ≤ x + y + z + u + v + q := by
  -- 非负的六个超额 x - r 的平方和不超过其和的平方。
  have h : Real.sqrt 3 * r ≤ x + y + z + u + v + q - 5*r := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith only [hs, sub_nonneg.mpr hx, sub_nonneg.mpr hy, sub_nonneg.mpr hz,
      sub_nonneg.mpr hu, sub_nonneg.mpr hv, sub_nonneg.mpr hq]
  linarith only [h]

-- 在平面上四点必仿射相关。对非零的相关系数，向量和的模平方为零。
set_option maxHeartbeats 600000 in
private theorem planar_bound (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (h : ∀ i j : Fin 4, i ≠ j → r ≤ dist (p i) (p j)) :
    (5 + Real.sqrt 3) * r ≤ dist (p 0) (p 1) + dist (p 0) (p 2) +
      dist (p 0) (p 3) + dist (p 1) (p 2) + dist (p 1) (p 3) + dist (p 2) (p 3) := by
  have hd : ¬ AffineIndependent ℝ p := by
    intro hi
    have hh := hi.card_le_finrank_succ.trans
      (Nat.add_le_add_right (vectorSpan ℝ (Set.range p)).finrank_le 1)
    simp at hh
  rw [affineIndependent_iff_of_fintype] at hd
  push Not at hd
  obtain ⟨a, ha, hav, i, hi⟩ := hd
  have hp : 0 < ∑ j, (a j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have he := EuclideanGeometry.inner_weightedVSub p ha p ha
  rw [hav, inner_zero_left] at he
  simp only [Fin.sum_univ_four, dist_self, mul_zero, add_zero, zero_add] at he ha hp
  rw [dist_comm (p 1) (p 0), dist_comm (p 2) (p 0), dist_comm (p 3) (p 0),
      dist_comm (p 2) (p 1), dist_comm (p 3) (p 1), dist_comm (p 3) (p 2)] at he
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  refine six_distances r _ _ _ _ _ _ ?_ hr.le h01 h02 h03 h12 h13 h23
  refine square_bound (a 0) (a 1) (a 2) (a 3) r _ _ _ _ _ _ ha hp ?_ hr.le
    h01 h02 h03 h12 h13 h23
  linarith only [he]

private theorem chord_le {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hv : LocallyBoundedVariationOn γ s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≤ b) : dist (γ a) (γ b) ≤ variationOnFromTo γ s a b := by
  rw [variationOnFromTo.eq_of_le γ s hab, dist_edist]
  apply ENNReal.toReal_mono (hv a b ha hb)
  exact eVariationOn.edist_le γ ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩

-- 若弧长等于正的弦长，则弧的内部必须经过弦的中点。
private theorem midpoint_on_arc {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hc : ContinuousOn γ s) (hv : LocallyBoundedVariationOn γ s)
    {a b : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ s) (hd : 0 < dist (γ a) (γ b))
    (he : variationOnFromTo γ s a b = dist (γ a) (γ b)) :
    midpoint ℝ (γ a) (γ b) ∈ γ '' Ioo a b := by
  have hdcont : Continuous (fun y => dist (γ a) y) := continuous_const.dist continuous_id
  have hcont : ContinuousOn (fun x => dist (γ a) (γ x)) (Icc a b) :=
    hdcont.comp_continuousOn (hc.mono hs)
  have hmid : dist (γ a) (γ b) / 2 ∈ Icc (dist (γ a) (γ a)) (dist (γ a) (γ b)) := by
    rw [dist_self]
    constructor <;> linarith
  obtain ⟨x, hx, hdx⟩ := intermediate_value_Icc hab hcont hmid
  change dist (γ a) (γ x) = dist (γ a) (γ b) / 2 at hdx
  have ha := hs (left_mem_Icc.mpr hab)
  have hb := hs (right_mem_Icc.mpr hab)
  have hleft := chord_le hv ha (hs hx) hx.1
  have hright := chord_le hv (hs hx) hb hx.2
  have hadd := variationOnFromTo.add hv ha (hs hx) hb
  have hdy : dist (γ x) (γ b) = dist (γ a) (γ b) / 2 := by
    linarith only [hdx, hleft, hright, hadd, he, dist_triangle (γ a) (γ x) (γ b)]
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, eq_midpoint_of_dist_eq_half hdx hdy⟩
  · intro h
    rw [← h, dist_self] at hdx
    linarith
  · intro h
    rw [h, dist_self] at hdy
    linarith

-- Gauss 码中的八条弧覆盖六对交叉点，另有两对各重复一次。
-- 两条连接 3 和 2 的弧不可能同时等于各自的弦长。
set_option maxHeartbeats 600000 in
private theorem length_bound {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : Fin 9 → ℝ}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 2)} (ht : StrictMono t)
    (hc : ContinuousOn γ (Icc (t 0) (t 8))) (hb : BoundedVariationOn γ (Icc (t 0) (t 8)))
    (hγ : ∀ i : Fin 9, γ (t i) = p (![0, 3, 2, 0, 1, 2, 3, 1, 0] i))
    (hdis : Disjoint (γ '' Ioo (t 1) (t 2)) (γ '' Ioo (t 5) (t 6)))
    {r : ℝ} (hr : 0 < r) (h : ∀ i j : Fin 4, i ≠ j → r ≤ dist (p i) (p j)) :
    (7 + Real.sqrt 3) * r < (eVariationOn γ (Icc (t 0) (t 8))).toReal := by
  let s := Icc (t 0) (t 8)
  let F := variationOnFromTo γ s (t 0)
  have hv : LocallyBoundedVariationOn γ s := hb.locallyBoundedVariationOn
  have hm (i : Fin 9) : t i ∈ s :=
    ⟨ht.monotone (Fin.zero_le i), ht.monotone (show i ≤ 8 by omega)⟩
  have hdiff (i j : Fin 9) : F (t j) - F (t i) = variationOnFromTo γ s (t i) (t j) :=
    variationOnFromTo.sub_right hv (hm 0) (hm j) (hm i)
  have arc (i j : Fin 9) (hij : i ≤ j) :
      dist (γ (t i)) (γ (t j)) ≤ F (t j) - F (t i) := by
    rw [hdiff]
    exact chord_le hv (hm i) (hm j) (ht.monotone hij)
  have v0 : γ (t 0) = p 0 := hγ 0
  have v1 : γ (t 1) = p 3 := hγ 1
  have v2 : γ (t 2) = p 2 := hγ 2
  have v3 : γ (t 3) = p 0 := hγ 3
  have v4 : γ (t 4) = p 1 := hγ 4
  have v5 : γ (t 5) = p 2 := hγ 5
  have v6 : γ (t 6) = p 3 := hγ 6
  have v7 : γ (t 7) = p 1 := hγ 7
  have v8 : γ (t 8) = p 0 := hγ 8
  have a0 := arc 0 1 (by decide)
  rw [v0, v1] at a0
  have a1 := arc 1 2 (by decide)
  rw [v1, v2, dist_comm] at a1
  have a2 := arc 2 3 (by decide)
  rw [v2, v3, dist_comm] at a2
  have a3 := arc 3 4 (by decide)
  rw [v3, v4] at a3
  have a4 := arc 4 5 (by decide)
  rw [v4, v5] at a4
  have a5 := arc 5 6 (by decide)
  rw [v5, v6] at a5
  have a6 := arc 6 7 (by decide)
  rw [v6, v7, dist_comm] at a6
  have a7 := arc 7 8 (by decide)
  rw [v7, v8, dist_comm] at a7
  have h23 := h 2 3 (by decide)
  have bigon : 2 * dist (p 2) (p 3) < (F (t 2) - F (t 1)) + (F (t 6) - F (t 5)) := by
    by_contra! he
    have h12 := midpoint_on_arc hc hv (ht.monotone (show (1 : Fin 9) ≤ 2 by decide))
      (Icc_subset_Icc (hm 1).1 (hm 2).2)
      (by rw [v1, v2, dist_comm]; exact hr.trans_le h23)
      (by rw [← hdiff, v1, v2, dist_comm]; linarith only [a1, a5, he])
    have h56 := midpoint_on_arc hc hv (ht.monotone (show (5 : Fin 9) ≤ 6 by decide))
      (Icc_subset_Icc (hm 5).1 (hm 6).2)
      (by rw [v5, v6]; exact hr.trans_le h23)
      (by rw [← hdiff, v5, v6]; linarith only [a1, a5, he])
    rw [v1, v2, midpoint_comm] at h12
    rw [v5, v6] at h56
    exact Set.disjoint_left.mp hdis h12 h56
  have start : F (t 0) = 0 := variationOnFromTo.self γ s (t 0)
  have finish : F (t 8) = (eVariationOn γ (Icc (t 0) (t 8))).toReal := by
    dsimp only [F, s]
    rw [variationOnFromTo.eq_of_le γ _ (hm 8).1, inter_self]
  linarith only [planar_bound p hr h, h 0 1 (by decide), h23, start, finish,
    a0, a2, a3, a4, a6, a7, bigon]

end FigureEight

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_16190.main := by
  intro γ t p w hw ht hc hb hγ hdis
  dsimp only
  have hlen := @FigureEight.length_bound γ t p ht hc hb hγ hdis
  constructor
  · intro hballs
    apply (lt_div_iff₀ hw).mpr
    apply hlen hw
    intro i j hij
    have hhalf : 0 < w / 2 := by positivity
    have hd := (disjoint_ball_ball_iff hhalf hhalf).mp (hballs i j hij)
    rwa [add_halves] at hd
  · intro hrib
    by_contra! hsep
    have hk : 0 < 7 + Real.sqrt 3 := by positivity
    have h := hlen (div_pos (mul_pos (by norm_num) hw) hk) hsep
    rw [mul_div_cancel₀ _ hk.ne'] at h
    exact (not_lt_of_ge ((div_le_iff₀ hw).mp hrib)) h
