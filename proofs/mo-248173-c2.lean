import OMAStatements.S_mo_248173_c2
import Mathlib

open scoped InnerProductSpace

namespace OMA.P_mo_248173_c2


section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- symmetric idempotent -/
structure Pj (a : Module.End ℝ V) : Prop where
  idem : ∀ x, a (a x) = a x
  symm : ∀ x y, ⟪a x, y⟫_ℝ = ⟪x, a y⟫_ℝ

lemma Pj.sq {a : Module.End ℝ V} (h : Pj a) (x : V) : ⟪a x, x⟫_ℝ = ‖a x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← h.symm, h.idem]

lemma Pj.compl {a : Module.End ℝ V} (h : Pj a) : Pj (1 - a) where
  idem x := by simp [h.idem]
  symm x y := by simp [inner_sub_left, inner_sub_right, h.symm]

lemma scalar_ineq {κ Y T S : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) (hY : 0 ≤ Y) (hT : 0 ≤ T)
    (hS : S ≤ (1 + κ) * T) (hTS : T ^ 2 ≤ Y * S) (hS0 : 0 ≤ S) :
    (1 - κ) * (2 * Y - T) ≤ 4 * Y - 4 * T + S := by
  rcases hY.eq_or_lt with rfl | hY
  · have : T = 0 := by nlinarith
    subst this; simpa using hS0
  · have hT1 : T ≤ (1 + κ) * Y := by
      rcases hT.eq_or_lt with rfl | hT
      · positivity
      · have : T * T ≤ T * ((1 + κ) * Y) := by nlinarith
        exact le_of_mul_le_mul_left this hT
    have h2 : (1 - κ) * Y ≤ 2 * Y - T := by linarith
    have h3 : 0 ≤ 2 * Y - T := by nlinarith
    have h4 : (1 - κ) * Y * (2 * Y - T) ≤ (2 * Y - T) * (2 * Y - T) :=
      mul_le_mul_of_nonneg_right h2 h3
    have : Y * ((1 - κ) * (2 * Y - T)) ≤ Y * (4 * Y - 4 * T + S) := by nlinarith
    exact le_of_mul_le_mul_left this hY

lemma pair_ineq {a c w : Module.End ℝ V} (ha : Pj a) (hc : Pj c) (hw : Pj w)
    (hwa : ∀ x, w (a x) = a (w x)) (hwc : ∀ x, w (c x) = c (w x)) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1)
    (h : ∀ x, c (a (c x)) = a (w (c x)) + κ ^ 2 • (c x - w (c x))) (x : V) :
    (1 - κ) * ⟪(x - a x) + (x - c x), x⟫_ℝ ≤ ‖(x - a x) + (x - c x)‖ ^ 2 := by
  -- e = a w c
  have hce : ∀ x, c (a (w (c x))) = a (w (c x)) := by
    intro x
    have := h (w x)
    rw [← hwc, hw.idem, hwc, sub_self, smul_zero, add_zero] at this
    rw [hwc]; exact this
  obtain ⟨e, he⟩ : ∃ e, e = a (w (c x)) := ⟨_, rfl⟩
  have hae : a e = e := by rw [he, ha.idem]
  have hce' : c e = e := by rw [he, hce]
  obtain ⟨y, hy⟩ : ∃ y, y = x - e := ⟨_, rfl⟩
  have hey : a (w (c y)) = 0 := by
    rw [hy]; simp only [map_sub, hce']
    have h2 : a (w e) = e := by rw [← hwa, hae, he, hwa, hw.idem]
    rw [h2, ← he, sub_self]
  have hx : x = y + e := by rw [hy]; abel
  have e1 : (x - a x) + (x - c x) = (y - a y) + (y - c y) := by
    rw [hx]; simp only [map_add, hae, hce']; abel
  have e2 : ⟪(y - a y) + (y - c y), e⟫_ℝ = 0 := by
    simp only [inner_add_left, inner_sub_left, ha.symm, hc.symm, hae, hce']; ring
  rw [e1]
  have e3 : ⟪(y - a y) + (y - c y), x⟫_ℝ = ⟪(y - a y) + (y - c y), y⟫_ℝ := by
    conv_lhs => rw [hx, inner_add_right, e2, add_zero]
  rw [e3]
  have hac : ‖a (c y)‖ ^ 2 ≤ (κ * ‖c y‖) ^ 2 := by
    rw [← ha.sq, ← hc.idem y, ← hc.symm, hc.idem, h, hey, zero_add, inner_smul_left, inner_sub_left,
      mul_pow]
    have h3 := hw.sq (c y)
    have h4 := real_inner_self_eq_norm_sq (c y)
    simp only [conj_trivial]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg ‖w (c y)‖]
  have hac' : ‖a (c y)‖ ≤ κ * ‖c y‖ := abs_le_of_sq_le_sq' hac (by positivity) |>.2
  have hin : ⟪a y, c y⟫_ℝ ≤ κ * (‖a y‖ * ‖c y‖) := by
    rw [← ha.idem y, ha.symm (a y)]
    refine (real_inner_le_norm _ _).trans ?_
    rw [ha.idem]
    nlinarith [norm_nonneg (a y)]
  have hS : ‖a y + c y‖ ^ 2 ≤ (1 + κ) * (‖a y‖ ^ 2 + ‖c y‖ ^ 2) := by
    rw [norm_add_sq_real]
    nlinarith [mul_nonneg h0 (sq_nonneg (‖a y‖ - ‖c y‖))]
  have hT : ⟪a y + c y, y⟫_ℝ = ‖a y‖ ^ 2 + ‖c y‖ ^ 2 := by
    rw [inner_add_left, ha.sq, hc.sq]
  have hTS : (‖a y‖ ^ 2 + ‖c y‖ ^ 2) ^ 2 ≤ ‖y‖ ^ 2 * ‖a y + c y‖ ^ 2 := by
    rw [← hT, ← mul_pow, mul_comm ‖y‖]
    exact sq_le_sq' (by linarith [neg_le_of_abs_le (abs_real_inner_le_norm (a y + c y) y)])
      (real_inner_le_norm _ _)
  have key := scalar_ineq h0 h1 (sq_nonneg ‖y‖) (by positivity) hS hTS (sq_nonneg _)
  have e4 : (y - a y) + (y - c y) = (2 : ℝ) • y - (a y + c y) := by rw [two_smul]; abel
  have e5 : ⟪(y - a y) + (y - c y), y⟫_ℝ = 2 * ‖y‖ ^ 2 - (‖a y‖ ^ 2 + ‖c y‖ ^ 2) := by
    rw [e4, inner_sub_left, hT, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  have e6 : ‖(y - a y) + (y - c y)‖ ^ 2 =
      4 * ‖y‖ ^ 2 - 4 * (‖a y‖ ^ 2 + ‖c y‖ ^ 2) + ‖a y + c y‖ ^ 2 := by
    rw [e4, norm_sub_sq_real, inner_smul_left, real_inner_comm, hT, norm_smul]; simp; ring
  rw [e5, e6]; exact key

/-- the energy -/
noncomputable def En (a b c : Module.End ℝ V) (x : V) : ℝ :=
  ‖x - a x‖ ^ 2 + ‖x - b x‖ ^ 2 + ‖x - c x‖ ^ 2

/-- the Laplacian -/
def Dl (a b c : Module.End ℝ V) (x : V) : V := (x - a x) + (x - b x) + (x - c x)

lemma three_ineq {a b c : Module.End ℝ V} (ha : Pj a) (hb : Pj b) (hc : Pj c) {κ : ℝ}
    (hab : ∀ x, (1 - κ) * ⟪(x - a x) + (x - b x), x⟫_ℝ ≤ ‖(x - a x) + (x - b x)‖ ^ 2)
    (hac : ∀ x, (1 - κ) * ⟪(x - a x) + (x - c x), x⟫_ℝ ≤ ‖(x - a x) + (x - c x)‖ ^ 2)
    (hbc : ∀ x, (1 - κ) * ⟪(x - b x) + (x - c x), x⟫_ℝ ≤ ‖(x - b x) + (x - c x)‖ ^ 2)
    (x : V) : (1 - 2 * κ) * En a b c x ≤ ‖Dl a b c x‖ ^ 2 := by
  have h1 := hab x
  have h2 := hac x
  have h3 := hbc x
  have pa : ⟪x - a x, x⟫_ℝ = ‖x - a x‖ ^ 2 := by simpa using ha.compl.sq x
  have pb : ⟪x - b x, x⟫_ℝ = ‖x - b x‖ ^ 2 := by simpa using hb.compl.sq x
  have pc : ⟪x - c x, x⟫_ℝ = ‖x - c x‖ ^ 2 := by simpa using hc.compl.sq x
  unfold En Dl
  simp only [inner_add_left, pa, pb, pc, norm_add_sq_real] at h1 h2 h3 ⊢
  nlinarith

lemma En_step {a b c : Module.End ℝ V} (ha : Pj a) (hb : Pj b) (hc : Pj c) (x : V) :
    En a b c (x - (1 / 3 : ℝ) • Dl a b c x) ≤ En a b c x - (1 / 3) * ‖Dl a b c x‖ ^ 2 := by
  have key : ∀ (p : Module.End ℝ V), Pj p → ∀ x d : V, ‖(x - (1 / 3 : ℝ) • d) - p (x - (1 / 3 : ℝ) • d)‖ ^ 2
      ≤ ‖x - p x‖ ^ 2 - (2 / 3) * ⟪x - p x, d⟫_ℝ + (1 / 9) * ‖d‖ ^ 2 := by
    intro p hp x d
    have e1 : (x - (1 / 3 : ℝ) • d) - p (x - (1 / 3 : ℝ) • d) = (x - p x) - (1 / 3 : ℝ) • (d - p d) := by
      simp only [map_sub, map_smul, smul_sub]; abel
    have hq := hp.compl
    have e2 : ⟪x - p x, d - p d⟫_ℝ = ⟪x - p x, d⟫_ℝ := by
      have := hq.symm (x - p x) d
      have h2 := hq.idem x
      simp only [LinearMap.sub_apply, Module.End.one_apply] at this h2
      rw [← this, h2]
    have e3 : ‖d - p d‖ ^ 2 ≤ ‖d‖ ^ 2 := by
      have h1 : ‖d‖ ^ 2 = ‖(d - p d) + p d‖ ^ 2 := by congr 2; abel
      rw [h1, norm_add_sq_real]
      have : ⟪d - p d, p d⟫_ℝ = 0 := by
        rw [← hp.symm]; simp [hp.idem]
      rw [this]; nlinarith [sq_nonneg ‖p d‖]
    rw [e1, norm_sub_sq_real, inner_smul_right, e2, norm_smul, mul_pow]
    norm_num
    linarith
  have h1 := key a ha x (Dl a b c x)
  have h2 := key b hb x (Dl a b c x)
  have h3 := key c hc x (Dl a b c x)
  have h4 : ‖Dl a b c x‖ ^ 2 = ⟪x - a x, Dl a b c x⟫_ℝ + ⟪x - b x, Dl a b c x⟫_ℝ
      + ⟪x - c x, Dl a b c x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_left, ← inner_add_left]; rfl
  unfold En at *
  linarith

lemma Dl_le (a b c : Module.End ℝ V) (x : V) : ‖Dl a b c x‖ ^ 2 ≤ 3 * En a b c x := by
  have h : ‖Dl a b c x‖ ≤ ‖x - a x‖ + ‖x - b x‖ + ‖x - c x‖ := norm_add₃_le
  have h2 : ‖Dl a b c x‖ ^ 2 ≤ (‖x - a x‖ + ‖x - b x‖ + ‖x - c x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold En
  nlinarith [sq_nonneg (‖x - a x‖ - ‖x - b x‖), sq_nonneg (‖x - a x‖ - ‖x - c x‖),
    sq_nonneg (‖x - b x‖ - ‖x - c x‖)]

lemma Pj.norm_le {a : Module.End ℝ V} (h : Pj a) (x : V) : ‖a x‖ ≤ ‖x‖ := by
  have h1 := h.sq x
  have h2 := real_inner_le_norm (a x) x
  rcases (norm_nonneg (a x)).eq_or_lt with h3 | h3
  · rw [← h3]; exact norm_nonneg _
  · have : ‖a x‖ * ‖a x‖ ≤ ‖a x‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_left this h3

lemma Pj.cont {a : Module.End ℝ V} (h : Pj a) : Continuous a :=
  AddMonoidHomClass.continuous_of_bound a 1 (by simpa using h.norm_le)

lemma converge [CompleteSpace V] {a b c : Module.End ℝ V} (ha : Pj a) (hb : Pj b) (hc : Pj c)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (h : ∀ x, γ * En a b c x ≤ ‖Dl a b c x‖ ^ 2) (x : V) :
    ∃ y, a y = y ∧ b y = y ∧ c y = y ∧
      ‖x - y‖ ≤ √(En a b c x) / (1 - √(1 - γ / 3)) := by
  have En0 : ∀ x, 0 ≤ En a b c x := fun x => by unfold En; positivity
  set r := √(1 - γ / 3) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - γ / 3 := Real.sq_sqrt (by linarith)
  have hr1 : r < 1 := by nlinarith
  let f : V → V := fun x => x - (1 / 3 : ℝ) • Dl a b c x
  let s : ℕ → V := fun n => f^[n] x
  have hs : ∀ n, s (n + 1) = s n - (1 / 3 : ℝ) • Dl a b c (s n) := fun n =>
    Function.iterate_succ_apply' f n x
  have hE : ∀ n, √(En a b c (s n)) ≤ √(En a b c x) * r ^ n := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have h1 : En a b c (s (n + 1)) ≤ r ^ 2 * En a b c (s n) := by
        rw [hs, hr2]
        have := En_step ha hb hc (s n)
        have := h (s n)
        linarith
      calc √(En a b c (s (n + 1))) ≤ √(r ^ 2 * En a b c (s n)) := Real.sqrt_le_sqrt h1
        _ = r * √(En a b c (s n)) := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0]
        _ ≤ r * (√(En a b c x) * r ^ n) := mul_le_mul_of_nonneg_left ih hr0
        _ = _ := by ring
  have hd : ∀ n, dist (s n) (s (n + 1)) ≤ √(En a b c x) * r ^ n := by
    intro n
    refine le_trans ?_ (hE n)
    rw [hs, dist_eq_norm, sub_sub_cancel, norm_smul]
    apply Real.le_sqrt_of_sq_le
    have := Dl_le a b c (s n)
    have := En0 (s n)
    rw [mul_pow]; norm_num; linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 hd)
  have hEl : Filter.Tendsto (fun n => √(En a b c (s n))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => Real.sqrt_nonneg _) hE ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (√(En a b c x))
  have hcont : Continuous (fun x => √(En a b c x)) := by
    have := ha.cont; have := hb.cont; have := hc.cont
    unfold En; fun_prop
  have hz : √(En a b c y) = 0 := tendsto_nhds_unique ((hcont.tendsto y).comp hy) hEl
  rw [Real.sqrt_eq_zero (En0 y)] at hz
  unfold En at hz
  have e1 : ‖y - a y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y - a y‖, sq_nonneg ‖y - b y‖, sq_nonneg ‖y - c y‖]
  have e2 : ‖y - b y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y - a y‖, sq_nonneg ‖y - b y‖, sq_nonneg ‖y - c y‖]
  have e3 : ‖y - c y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y - a y‖, sq_nonneg ‖y - b y‖, sq_nonneg ‖y - c y‖]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, sub_eq_zero] at e1 e2 e3
  refine ⟨y, e1.symm, e2.symm, e3.symm, ?_⟩
  have := dist_le_of_le_geometric_of_tendsto₀ r _ hr1 hd hy
  rwa [dist_eq_norm] at this

end Hilbert
section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- orthogonal representation of an additive group -/
structure Rp {ι : Type*} [AddCommGroup ι] (T : ι → Module.End ℝ V) : Prop where
  zero : ∀ v, T 0 v = v
  add : ∀ x y v, T (x + y) v = T x (T y v)
  norm : ∀ x v, ‖T x v‖ = ‖v‖

/-- the average -/
noncomputable def av {ι : Type*} [Fintype ι] (T : ι → Module.End ℝ V) : Module.End ℝ V :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ x, T x

lemma av_apply {ι : Type*} [Fintype ι] (T : ι → Module.End ℝ V) (v : V) :
    av T v = (Fintype.card ι : ℝ)⁻¹ • ∑ x, T x v := by simp [av]

lemma av_const {ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → Module.End ℝ V) (v u : V)
    (h : ∀ x, T x v = u) : av T v = u := by
  rw [av_apply]; simp only [h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

section
variable {ι : Type*} [AddCommGroup ι] [Fintype ι] {T : ι → Module.End ℝ V}

lemma Rp.fix (h : Rp T) (y : ι) (v : V) : T y (av T v) = av T v := by
  simp only [av_apply, map_smul, map_sum, ← h.add]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun x => rfl)

lemma Rp.fix' (h : Rp T) (y : ι) (v : V) : av T (T y v) = av T v := by
  simp only [av_apply, ← h.add]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => rfl)

lemma Rp.pj (h : Rp T) : Pj (av T) where
  idem x := av_const T _ _ (fun y => h.fix y x)
  symm u v := by
    have h1 : ∀ x, ⟪T x u, v⟫_ℝ = ⟪u, T (-x) v⟫_ℝ := by
      intro x
      have h2 := (⟨T x, h.norm x⟩ : V →ₗᵢ[ℝ] V).inner_map_map u (T (-x) v)
      rw [← h2]
      change _ = ⟪T x u, T x (T (-x) v)⟫_ℝ
      rw [← h.add, add_neg_cancel, h.zero]
    simp only [av_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum, h1]
    simp only [conj_trivial]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg ι) _ _ (fun x => rfl)

lemma av_surj {μ : Type*} [AddCommGroup μ] [Fintype μ] {Z : μ → Module.End ℝ V} (h : Rp Z)
    (φ : ι → μ) (hφ : ∀ x y, φ (x + y) = φ x + φ y) (hs : Function.Surjective φ) (u : V) :
    (Fintype.card ι : ℝ)⁻¹ • ∑ x, Z (φ x) u = av Z u := by
  have h0 : φ 0 = 0 := by simpa using hφ 0 0
  have hR : Rp (fun x => Z (φ x)) :=
    ⟨fun v => by rw [h0, h.zero], fun x y v => by rw [hφ, h.add], fun x v => h.norm _ v⟩
  have h1 : av Z (av (fun x => Z (φ x)) u) = av (fun x => Z (φ x)) u := by
    apply av_const
    intro z
    obtain ⟨x, rfl⟩ := hs z
    exact hR.fix x u
  have h2 : av Z (av (fun x => Z (φ x)) u) = av Z u := by
    rw [av_apply (fun x => Z (φ x)), map_smul, map_sum]
    simp only [h.fix']
    exact (av_apply (fun _ : ι => (1 : Module.End ℝ V)) (av Z u)).symm.trans
      (av_const (fun _ : ι => (1 : Module.End ℝ V)) (av Z u) (av Z u) (fun _ => rfl))
  rw [← av_apply (fun x => Z (φ x)), ← h1, h2]
end

lemma rel_avg {ι κ μ : Type*} [AddCommGroup ι] [Fintype ι] [AddCommGroup κ] [Fintype κ]
    [AddCommGroup μ] [Fintype μ] {A : ι → Module.End ℝ V} {C : κ → Module.End ℝ V}
    {Z : μ → Module.End ℝ V} (hA : Rp A) (hC : Rp C) (hZ : Rp Z)
    (β : ι → κ → μ) (hβ : ∀ k x y, β k (x + y) = β k x + β k y)
    (hs : ∀ k, k ≠ 0 → Function.Surjective (β k))
    (hr : ∀ k c v, C c (A k v) = A k (Z (β k c) (C c v)))
    (x : V) : av C (av A (av C x)) = av A (av Z (av C x)) +
      (Fintype.card ι : ℝ)⁻¹ • (av C x - av Z (av C x)) := by
  classical
  have key : ∀ k, av C (A k (av C x)) =
      A k (av Z (av C x)) + if k = 0 then av C x - av Z (av C x) else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hA.zero, hC.pj.idem]
    · rw [if_neg hk, add_zero, av_apply C (A k _)]
      simp only [hr, hC.fix]
      rw [← map_sum, ← map_smul, av_surj hZ (β k) (hβ k) (hs k hk)]
  rw [av_apply A (av C x), map_smul, map_sum]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_add]
  rw [← av_apply A]

lemma av_comm {ι μ : Type*} [Fintype ι] [Fintype μ] {A : ι → Module.End ℝ V}
    {Z : μ → Module.End ℝ V} (h : ∀ i z v, Z z (A i v) = A i (Z z v)) (v : V) :
    av Z (av A v) = av A (av Z v) := by
  simp only [av_apply, map_smul, map_sum, h, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma av_near {ι : Type*} [Fintype ι] [Nonempty ι] {A : ι → Module.End ℝ V} {ε : ℝ} (v : V)
    (h : ∀ i, ‖A i v - v‖ ≤ ε) : ‖v - av A v‖ ≤ ε := by
  have h1 : v - av A v = (Fintype.card ι : ℝ)⁻¹ • ∑ i, (v - A i v) := by
    rw [Finset.sum_sub_distrib, smul_sub, ← av_apply]
    congr 1
    exact (av_const (fun _ : ι => (1 : Module.End ℝ V)) v v (fun _ => rfl)).symm.trans (by simp [av_apply])
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ε (fun i _ => by rw [norm_sub_rev]; exact h i)).trans ?_
  simp
end Hilbert
section Matrices
open Matrix Polynomial

noncomputable section
abbrev F := ZMod 5
abbrev Mt := Matrix (Fin 5) (Fin 5) F[X]

/-- unit `1 + N` for `N * N = 0` -/
def un (N : Mt) (h : N * N = 0) : Mtˣ where
  val := 1 + N
  inv := 1 - N
  val_inv := by rw [mul_sub, add_mul, add_mul, h]; simp
  inv_val := by rw [mul_add, sub_mul, sub_mul, h]; simp

@[simp] lemma un_val (N : Mt) (h : N * N = 0) : (un N h : Mt) = 1 + N := rfl

def nA (x : F) : Mt := single 1 2 (C x)
def nB (x : F) : Mt := single 2 3 (C x)
def nC (v : F × F × F) : Mt := single 3 1 (C v.1 * X) + single 0 1 (C v.2.1) + single 3 4 (C v.2.2)
def nAB (x : F) : Mt := single 1 3 (C x)
def nAC (v : F × F) : Mt := single 3 2 (C v.1 * X) + single 0 2 (C v.2)
def nBC (v : F × F) : Mt := single 2 1 (C v.1 * X) + single 2 4 (C v.2)

lemma un_add {ι : Type*} [Add ι] (n : ι → Mt) (h : ∀ x y, n x * n y = 0) (ha : ∀ x y, n (x + y) = n x + n y)
    (x y : ι) : un (n (x + y)) (h _ _) = un (n x) (h _ _) * un (n y) (h _ _) := by
  apply Units.ext
  simp only [un_val, Units.val_mul, mul_add, add_mul, h, ha]
  simp [add_assoc]

lemma un_comm (M N : Mt) (hM) (hN) (h1 : M * N = 0) (h2 : N * M = 0) :
    un M hM * un N hN = un N hN * un M hM := by
  apply Units.ext
  simp only [un_val, Units.val_mul, mul_add, add_mul, h1, h2]
  simp [add_comm, add_left_comm]

lemma ring_rel {R : Type*} [Ring R] (K N Z : R) (h1 : N * K = K * N + Z) (h2 : K * Z = 0)
    (h3 : Z * N = 0) : (1 + N) * (1 + K) = (1 + K) * (1 + Z) * (1 + N) := by
  simp only [mul_add, add_mul, h1, h2, h3, one_mul, mul_one, zero_mul, add_zero]
  abel

lemma un_rel (K N Z : Mt) (hK) (hN) (hZ) (h1 : N * K = K * N + Z) (h2 : K * Z = 0) (h3 : Z * N = 0) :
    un N hN * un K hK = un K hK * un Z hZ * un N hN :=
  Units.ext (ring_rel K N Z h1 h2 h3)

lemma hA (x y) : nA x * nA y = 0 := by simp [nA]
lemma hB (x y) : nB x * nB y = 0 := by simp [nB]
lemma hC (x y) : nC x * nC y = 0 := by simp [nC, mul_add, add_mul]
lemma hAB (x y) : nAB x * nAB y = 0 := by simp [nAB]
lemma hAC (x y) : nAC x * nAC y = 0 := by simp [nAC, mul_add, add_mul]
lemma hBC (x y) : nBC x * nBC y = 0 := by simp [nBC, mul_add, add_mul]
lemma aA (x y) : nA (x + y) = nA x + nA y := by simp [nA, single_add]
lemma aB (x y) : nB (x + y) = nB x + nB y := by simp [nB, single_add]
lemma aC (x y) : nC (x + y) = nC x + nC y := by simp [nC, single_add, add_mul]; abel
lemma aAB (x y) : nAB (x + y) = nAB x + nAB y := by simp [nAB, single_add]
lemma aAC (x y) : nAC (x + y) = nAC x + nAC y := by simp [nAC, single_add, add_mul]; abel
lemma aBC (x y) : nBC (x + y) = nBC x + nBC y := by simp [nBC, single_add, add_mul]; abel

lemma rAB (k c) : nB c * nA k = nA k * nB c + nAB (-(k * c)) := by simp [nA, nB, nAB, ← single_add]
lemma rAC (k) (v : F × F × F) : nC v * nA k = nA k * nC v + nAC (k * v.1, k * v.2.1) := by
  simp [nA, nC, nAC, mul_add, add_mul, mul_assoc]
  rw [mul_left_comm, mul_comm (C k) (C v.2.1)]
lemma rBC (k) (v : F × F × F) : nC v * nB k = nB k * nC v + nBC (-(k * v.1), -(k * v.2.2)) := by
  simp [nB, nC, nBC, mul_add, add_mul, mul_assoc]
  rw [add_add_add_comm, ← single_add, ← single_add]; simp

lemma z1 (x y) : nA x * nAB y = 0 := by simp [nA, nAB]
lemma z1' (x y) : nAB y * nA x = 0 := by simp [nA, nAB]
lemma z2 (x y) : nB x * nAB y = 0 := by simp [nB, nAB]
lemma z2' (x y) : nAB y * nB x = 0 := by simp [nB, nAB]
lemma z3 (x y) : nA x * nAC y = 0 := by simp [nA, nAC, mul_add, add_mul]
lemma z3' (x y) : nAC y * nA x = 0 := by simp [nA, nAC, mul_add, add_mul]
lemma z4 (x y) : nC x * nAC y = 0 := by simp [nC, nAC, mul_add, add_mul]
lemma z4' (x y) : nAC y * nC x = 0 := by simp [nC, nAC, mul_add, add_mul]
lemma z5 (x y) : nB x * nBC y = 0 := by simp [nB, nBC, mul_add, add_mul]
lemma z5' (x y) : nBC y * nB x = 0 := by simp [nB, nBC, mul_add, add_mul]
lemma z6 (x y) : nC x * nBC y = 0 := by simp [nC, nBC, mul_add, add_mul]
lemma z6' (x y) : nBC y * nC x = 0 := by simp [nC, nBC, mul_add, add_mul]

def gA (x : F) : Mtˣ := un (nA x) (hA _ _)
def gB (x : F) : Mtˣ := un (nB x) (hB _ _)
def gC (x : F × F × F) : Mtˣ := un (nC x) (hC _ _)

/-- the group -/
def Gp : Subgroup Mtˣ := Subgroup.closure (Set.range gA ∪ Set.range gB ∪ Set.range gC)

lemma relAB (k c : F) : gB c * gA k = gA k * un (nAB (-(k * c))) (hAB _ _) * gB c :=
  un_rel _ _ _ _ _ _ (rAB k c) (z1 _ _) (z2' _ _)
lemma relAC (k : F) (v : F × F × F) :
    gC v * gA k = gA k * un (nAC (k * v.1, k * v.2.1)) (hAC _ _) * gC v :=
  un_rel _ _ _ _ _ _ (rAC k v) (z3 _ _) (z4' _ _)
lemma relBC (k : F) (v : F × F × F) :
    gC v * gB k = gB k * un (nBC (-(k * v.1), -(k * v.2.2))) (hBC _ _) * gC v :=
  un_rel _ _ _ _ _ _ (rBC k v) (z5 _ _) (z6' _ _)

def el (i j : Fin 5) (h : i ≠ j) (f : F[X]) : Mtˣ := un (single i j f) (by simp [h.symm])

lemma el_inv (i j h f) : (el i j h f)⁻¹ = el i j h (-f) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  simp only [el, un_val, Units.val_mul, mul_add, add_mul, Units.val_one]
  simp [h.symm, add_assoc, ← single_add]

lemma el_comm (i j k : Fin 5) (hij hjk hik) (f g : F[X]) :
    el i j hij f * el j k hjk g * (el i j hij f)⁻¹ * (el j k hjk g)⁻¹ = el i k hik (f * g) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp only [el, un_val, Units.val_mul, mul_add, add_mul]
  simp [hij.symm, hjk.symm, hik.symm]
  abel

lemma el_mem_comm {i j k : Fin 5} {hij : i ≠ j} {hjk : j ≠ k} (hik : i ≠ k) {f g : F[X]}
    (h1 : el i j hij f ∈ Gp) (h2 : el j k hjk g ∈ Gp) : el i k hik (f * g) ∈ Gp := by
  rw [← el_comm i j k hij hjk hik]
  exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)

lemma m12 : el 1 2 (by decide) 1 ∈ Gp := Subgroup.subset_closure (Or.inl (Or.inl ⟨1, by
  apply Units.ext; simp [gA, el, nA]⟩))
lemma m23 : el 2 3 (by decide) 1 ∈ Gp := Subgroup.subset_closure (Or.inl (Or.inr ⟨1, by
  apply Units.ext; simp [gB, el, nB]⟩))
lemma m31 : el 3 1 (by decide) X ∈ Gp := Subgroup.subset_closure (Or.inr ⟨(1, 0, 0), by
  apply Units.ext; simp [gC, el, nC]⟩)
lemma m01 : el 0 1 (by decide) 1 ∈ Gp := Subgroup.subset_closure (Or.inr ⟨(0, 1, 0), by
  apply Units.ext; simp [gC, el, nC]⟩)
lemma m34 : el 3 4 (by decide) 1 ∈ Gp := Subgroup.subset_closure (Or.inr ⟨(0, 0, 1), by
  apply Units.ext; simp [gC, el, nC]⟩)

lemma m01n (n : ℕ) : el 0 1 (by decide) (X ^ n) ∈ Gp := by
  induction n with
  | zero => simpa using m01
  | succ n ih =>
    have h1 := el_mem_comm (k := 2) (by decide) ih m12
    have h2 := el_mem_comm (k := 3) (by decide) h1 m23
    have h3 := el_mem_comm (k := 1) (by decide) h2 m31
    simpa [pow_succ] using h3

lemma m04n (n : ℕ) : el 0 4 (by decide) (X ^ n) ∈ Gp := by
  have h1 := el_mem_comm (k := 2) (by decide) (m01n n) m12
  have h2 := el_mem_comm (k := 3) (by decide) h1 m23
  have h3 := el_mem_comm (k := 4) (by decide) h2 m34
  simpa using h3

lemma cen (n : ℕ) (g : Mtˣ) (hg : g ∈ Gp) :
    g * el 0 4 (by decide) (X ^ n) = el 0 4 (by decide) (X ^ n) * g := by
  have : Gp ≤ Subgroup.centralizer {el 0 4 (by decide) (X ^ n)} := by
    rw [Gp, Subgroup.closure_le]
    rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;>
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      apply un_comm <;> simp [nA, nB, nC, mul_add, add_mul]
  exact Subgroup.mem_centralizer_singleton_iff.1 (this hg)

def cz (n : ℕ) : Subgroup.center Gp :=
  ⟨⟨el 0 4 (by decide) (X ^ n), m04n n⟩, by
    rw [Subgroup.mem_center_iff]; intro g; apply Subtype.ext; exact cen n g g.2⟩

lemma cz_inj : Function.Injective cz := by
  haveI : Fact (1 < 5) := ⟨by norm_num⟩
  intro m n h
  have h1 : (el 0 4 (by decide) (X ^ m) : Mtˣ) = el 0 4 (by decide) (X ^ n) :=
    congrArg (fun z : Subgroup.center Gp => ((z : Gp) : Mtˣ)) h
  have h2 := congrArg (fun u : Mtˣ => (u : Mt) 0 4) h1
  simp [el] at h2
  have := congrArg natDegree h2
  rwa [natDegree_X_pow, natDegree_X_pow] at this

instance : Infinite (Subgroup.center Gp) := Infinite.of_injective _ cz_inj

end

end Matrices

section Final
open OMA.S_mo_248173_c2

/-! ### the generators as elements of the group -/

lemma gA_mem (x) : gA x ∈ Gp := Subgroup.subset_closure (Or.inl (Or.inl ⟨x, rfl⟩))
lemma gB_mem (x) : gB x ∈ Gp := Subgroup.subset_closure (Or.inl (Or.inr ⟨x, rfl⟩))
lemma gC_mem (x) : gC x ∈ Gp := Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)

lemma mem_of_rel {a z c : Mtˣ} (ha : a ∈ Gp) (hc : c ∈ Gp) (h : c * a = a * z * c) : z ∈ Gp := by
  have : z = a⁻¹ * (c * a) * c⁻¹ := by rw [h]; group
  rw [this]
  exact mul_mem (mul_mem (inv_mem ha) (mul_mem hc ha)) (inv_mem hc)

noncomputable def zAB (x : F) : Mtˣ := un (nAB x) (hAB _ _)
noncomputable def zAC (x : F × F) : Mtˣ := un (nAC x) (hAC _ _)
noncomputable def zBC (x : F × F) : Mtˣ := un (nBC x) (hBC _ _)

lemma zAB_mem (x) : zAB x ∈ Gp := by
  have := mem_of_rel (gA_mem 1) (gB_mem (-x)) (relAB 1 (-x))
  simpa [zAB] using this
lemma zAC_mem (x) : zAC x ∈ Gp := by
  have := mem_of_rel (gA_mem 1) (gC_mem (x.1, x.2, 0)) (relAC 1 _)
  simpa [zAC] using this
lemma zBC_mem (x) : zBC x ∈ Gp := by
  have := mem_of_rel (gB_mem 1) (gC_mem (-x.1, 0, -x.2)) (relBC 1 _)
  simpa [zBC] using this

lemma surj1 : ∀ k : F, k ≠ 0 → ∀ z : F, ∃ c : F, k * c = z := by decide

section Rep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma rp_of {ι : Type*} [AddCommGroup ι] (ρ : Gp →* Module.End ℝ V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (f : ι → Gp) (hf : ∀ x y, f (x + y) = f x * f y) : Rp (fun x => ρ (f x)) where
  zero v := by
    have h : f 0 = 1 := by simpa using hf 0 0
    rw [h, map_one]; rfl
  add x y v := by rw [hf, map_mul]; rfl
  norm x v := hρ _ v

lemma pair_group {ι κ μ : Type*} [AddCommGroup ι] [Fintype ι] [AddCommGroup κ] [Fintype κ]
    [AddCommGroup μ] [Fintype μ] (hι : Fintype.card ι = 5)
    (ρ : Gp →* Module.End ℝ V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (a : ι → Gp) (c : κ → Gp) (z : μ → Gp)
    (ha : ∀ x y, a (x + y) = a x * a y) (hc : ∀ x y, c (x + y) = c x * c y)
    (hz : ∀ x y, z (x + y) = z x * z y)
    (hza : ∀ x y, z x * a y = a y * z x) (hzc : ∀ x y, z x * c y = c y * z x)
    (β : ι → κ → μ) (hβ : ∀ k x y, β k (x + y) = β k x + β k y)
    (hs : ∀ k, k ≠ 0 → Function.Surjective (β k))
    (hr : ∀ k x, c x * a k = a k * z (β k x) * c x) (x : V) :
    (1 - √(1 / 5)) * ⟪(x - av (fun i => ρ (a i)) x) + (x - av (fun i => ρ (c i)) x), x⟫_ℝ ≤
      ‖(x - av (fun i => ρ (a i)) x) + (x - av (fun i => ρ (c i)) x)‖ ^ 2 := by
  have hA := rp_of ρ hρ a ha
  have hC := rp_of ρ hρ c hc
  have hZ := rp_of ρ hρ z hz
  refine pair_ineq hA.pj hC.pj hZ.pj (av_comm ?_) (av_comm ?_) (Real.sqrt_nonneg _) ?_ ?_ x
  · intro i j v
    rw [← Module.End.mul_apply, ← map_mul, hza, map_mul]; rfl
  · intro i j v
    rw [← Module.End.mul_apply, ← map_mul, hzc, map_mul]; rfl
  · rw [Real.sqrt_lt' one_pos]; norm_num
  · intro x
    have := rel_avg hA hC hZ β hβ hs (fun k i v => by
      rw [← Module.End.mul_apply, ← map_mul, hr, map_mul, map_mul]; rfl) x
    rw [this, Real.sq_sqrt (by norm_num), hι]
    norm_num

noncomputable def sA (x : F) : Gp := ⟨gA x, gA_mem x⟩
noncomputable def sB (x : F) : Gp := ⟨gB x, gB_mem x⟩
noncomputable def sC (x : F × F × F) : Gp := ⟨gC x, gC_mem x⟩

lemma sA_add (x y) : sA (x + y) = sA x * sA y := Subtype.ext (un_add nA hA aA x y)
lemma sB_add (x y) : sB (x + y) = sB x * sB y := Subtype.ext (un_add nB hB aB x y)
lemma sC_add (x y) : sC (x + y) = sC x * sC y := Subtype.ext (un_add nC hC aC x y)

/-- the gap constant -/
noncomputable def gc : ℝ := 1 - √(1 - (1 - 2 * √(1 / 5)) / 3)

lemma gam : 0 < 1 - 2 * √(1 / 5 : ℝ) := by
  have : √(1 / 5 : ℝ) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma gc_pos : 0 < gc := by
  have h : √(1 - (1 - 2 * √(1 / 5 : ℝ)) / 3) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [gam]
  unfold gc; linarith

lemma real_T [CompleteSpace V] (ρ : Gp →* Module.End ℝ V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (ξ : V)
    (hξ : ‖ξ‖ = 1) (h1 : ∀ x, ‖ρ (sA x) ξ - ξ‖ ≤ gc / 2) (h2 : ∀ x, ‖ρ (sB x) ξ - ξ‖ ≤ gc / 2)
    (h3 : ∀ x, ‖ρ (sC x) ξ - ξ‖ ≤ gc / 2) : ∃ η : V, η ≠ 0 ∧ ∀ g, ρ g η = η := by
  have kA := rp_of ρ hρ sA sA_add
  have kB := rp_of ρ hρ sB sB_add
  have kC := rp_of ρ hρ sC sC_add
  have pAB := pair_group (ZMod.card 5) ρ hρ sA sB (fun x => ⟨zAB x, zAB_mem x⟩) sA_add sB_add
    (fun x y => Subtype.ext (un_add nAB hAB aAB x y))
    (fun x y => Subtype.ext (un_comm _ _ (hAB x x) (hA y y) (z1' _ _) (z1 _ _)))
    (fun x y => Subtype.ext (un_comm _ _ (hAB x x) (hB y y) (z2' _ _) (z2 _ _)))
    (fun k c => -(k * c)) (fun k x y => by ring)
    (fun k hk z => by
      obtain ⟨c, hc⟩ := surj1 k hk (-z)
      exact ⟨c, by simp [hc]⟩)
    (fun k x => Subtype.ext (relAB k x))
  have pAC := pair_group (ZMod.card 5) ρ hρ sA sC (fun x => ⟨zAC x, zAC_mem x⟩) sA_add sC_add
    (fun x y => Subtype.ext (un_add nAC hAC aAC x y))
    (fun x y => Subtype.ext (un_comm _ _ (hAC x x) (hA y y) (z3' _ _) (z3 _ _)))
    (fun x y => Subtype.ext (un_comm _ _ (hAC x x) (hC y y) (z4' _ _) (z4 _ _)))
    (fun k v => (k * v.1, k * v.2.1)) (fun k x y => by simp [mul_add])
    (fun k hk z => by
      obtain ⟨c, hc⟩ := surj1 k hk z.1
      obtain ⟨d, hd⟩ := surj1 k hk z.2
      exact ⟨(c, d, 0), by simp [hc, hd]⟩)
    (fun k x => Subtype.ext (relAC k x))
  have pBC := pair_group (ZMod.card 5) ρ hρ sB sC (fun x => ⟨zBC x, zBC_mem x⟩) sB_add sC_add
    (fun x y => Subtype.ext (un_add nBC hBC aBC x y))
    (fun x y => Subtype.ext (un_comm _ _ (hBC x x) (hB y y) (z5' _ _) (z5 _ _)))
    (fun x y => Subtype.ext (un_comm _ _ (hBC x x) (hC y y) (z6' _ _) (z6 _ _)))
    (fun k v => (-(k * v.1), -(k * v.2.2))) (fun k x y => by simp [mul_add, add_comm])
    (fun k hk z => by
      obtain ⟨c, hc⟩ := surj1 k hk (-z.1)
      obtain ⟨d, hd⟩ := surj1 k hk (-z.2)
      exact ⟨(c, 0, d), by simp [hc, hd]⟩)
    (fun k x => Subtype.ext (relBC k x))
  obtain ⟨y, ya, yb, yc, hy⟩ := converge kA.pj kB.pj kC.pj gam
    (by linarith [Real.sqrt_nonneg (1 / 5 : ℝ)]) (three_ineq kA.pj kB.pj kC.pj pAB pAC pBC) ξ
  have gp := gc_pos
  have hE : √(En (av fun i => ρ (sA i)) (av fun i => ρ (sB i)) (av fun i => ρ (sC i)) ξ)
      < gc := by
    rw [Real.sqrt_lt' gp]
    have e1 := pow_le_pow_left₀ (norm_nonneg _) (av_near (A := fun i => ρ (sA i)) ξ h1) 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) (av_near (A := fun i => ρ (sB i)) ξ h2) 2
    have e3 := pow_le_pow_left₀ (norm_nonneg _) (av_near (A := fun i => ρ (sC i)) ξ h3) 2
    unfold En
    nlinarith [pow_pos gp 2]
  have hlt : ‖ξ - y‖ < 1 := lt_of_le_of_lt hy ((div_lt_one gp).2 hE)
  refine ⟨y, fun h0 => ?_, ?_⟩
  · rw [h0, sub_zero, hξ] at hlt; exact lt_irrefl _ hlt
  · have fA : ∀ x, ρ (sA x) y = y := fun x => by have := kA.fix x y; rwa [ya] at this
    have fB : ∀ x, ρ (sB x) y = y := fun x => by have := kB.fix x y; rwa [yb] at this
    have fC : ∀ x, ρ (sC x) y = y := fun x => by have := kC.fix x y; rwa [yc] at this
    rintro ⟨g, hg⟩
    refine Subgroup.closure_induction (p := fun g hg => ρ ⟨g, hg⟩ y = y) ?_ ?_ ?_ ?_ hg
    · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · exact fA x
      · exact fB x
      · exact fC x
    · exact congrArg (fun f : Module.End ℝ V => f y) (map_one ρ)
    · intro a b ha hb h1 h2
      have : ρ (⟨a, ha⟩ * ⟨b, hb⟩) y = y := by rw [map_mul, Module.End.mul_apply, h2, h1]
      exact this
    · intro a ha h1
      have : ρ (⟨a, ha⟩⁻¹ * ⟨a, ha⟩) y = y := by rw [inv_mul_cancel, map_one]; rfl
      rw [map_mul, Module.End.mul_apply, h1] at this
      exact this
end Rep

lemma propT : PropertyT Gp := by
  classical
  refine ⟨Finset.univ.image sA ∪ Finset.univ.image sB ∪ Finset.univ.image sC, gc / 2,
    half_pos gc_pos, ?_⟩
  intro H _ _ _ π ⟨ξ, hξ, hQ⟩
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let ρ : Gp →* Module.End ℝ H :=
    { toFun := fun g => ((π g : H →L[ℂ] H) : H →ₗ[ℂ] H).restrictScalars ℝ
      map_one' := by ext v; simp
      map_mul' := by intro g h; ext v; simp }
  obtain ⟨η, h0, h⟩ := real_T ρ (fun g v => ContinuousLinearMap.norm_map_of_mem_unitary (π g).2 v) ξ hξ
    (fun x => (hQ (sA x) (by simp)).le) (fun x => (hQ (sB x) (by simp)).le)
    (fun x => (hQ (sC x) (by simp)).le)
  exact ⟨η, h0, h⟩

lemma mean_of_center (G : Type) [Group G] [Infinite (Subgroup.center G)] :
    ∃ m : Set G → ℝ, IsConjInvariantMean G m ∧ ∀ x : G, m {x} = 0 := by
  classical
  let U : Ultrafilter (Subgroup.center G) := Filter.hyperfilter _
  refine ⟨fun S => if {z : Subgroup.center G | (z : G) ∈ S} ∈ U then 1 else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A; split_ifs <;> norm_num
  · exact if_pos Filter.univ_mem
  · intro A B hAB
    have h1 : {z : Subgroup.center G | (z : G) ∈ A ∪ B} =
      {z : Subgroup.center G | (z : G) ∈ A} ∪ {z : Subgroup.center G | (z : G) ∈ B} := rfl
    rw [h1]
    simp only [Ultrafilter.union_mem_iff]
    by_cases ha : {z : Subgroup.center G | (z : G) ∈ A} ∈ U <;>
      by_cases hb : {z : Subgroup.center G | (z : G) ∈ B} ∈ U
    · exfalso
      have h2 := Filter.inter_mem ha hb
      have h3 : {z : Subgroup.center G | (z : G) ∈ A} ∩ {z : Subgroup.center G | (z : G) ∈ B} = ∅ := by
        ext z; simpa using fun h h' => Set.disjoint_left.1 hAB h h'
      rw [h3] at h2
      exact U.empty_notMem h2
    all_goals simp [ha, hb]
  · intro g A
    have : {z : Subgroup.center G | (z : G) ∈ (fun x => g * x * g⁻¹) '' A} =
        {z : Subgroup.center G | (z : G) ∈ A} := by
      ext z
      have hz : ∀ g : G, g * z = z * g := Subgroup.mem_center_iff.1 z.2
      constructor
      · rintro ⟨x, hx, h⟩
        have : x = z := by
          have h' : g * x * g⁻¹ = z := h
          have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
          rw [this, h', hz, mul_assoc, inv_mul_cancel, mul_one]
        change (z : G) ∈ A
        rw [← this]; exact hx
      · intro h
        exact ⟨z, h, by simp [hz]⟩
    rw [this]
  · intro x
    have : {z : Subgroup.center G | (z : G) ∈ ({x} : Set G)}.Finite :=
      Set.Subsingleton.finite (fun a ha b hb => Subtype.ext (ha.trans hb.symm))
    exact if_neg (fun h => this.notMem_hyperfilter h)

end Final

end OMA.P_mo_248173_c2

theorem OMA.solution : type_of% @OMA.S_mo_248173_c2.main := by
  obtain ⟨m, hm, h0⟩ := OMA.P_mo_248173_c2.mean_of_center OMA.P_mo_248173_c2.Gp
  exact ⟨OMA.P_mo_248173_c2.Gp, inferInstance, OMA.P_mo_248173_c2.propT, ⟨m, hm, h0 1⟩, ⟨m, hm, h0⟩,
    Infinite.of_injective _ (Subtype.val_injective (p := (· ∈ Subgroup.center OMA.P_mo_248173_c2.Gp)))⟩
