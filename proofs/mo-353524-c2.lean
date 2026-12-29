import OMAStatements.S_mo_353524_c2
import Mathlib
open Filter Topology MeasureTheory
namespace OMA.P_mo_353524_c2
open OMA.S_mo_353524_c2

lemma mF_add {d : Type} [Fintype d] (k : d → ℤ) (x y : UnitAddTorus d) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [fourier_apply, smul_add, AddCircle.toCircle_add]

lemma mF_nsmul {d : Type} [Fintype d] (k : d → ℤ) (y : UnitAddTorus d) (t : ℕ) :
    UnitAddTorus.mFourier k (t • y) = UnitAddTorus.mFourier k y ^ t := by
  induction t with
  | zero => simp [UnitAddTorus.mFourier]
  | succ t ih => rw [succ_nsmul, mF_add, ih, pow_succ]

lemma mF_norm {d : Type} [Fintype d] (k : d → ℤ) (y : UnitAddTorus d) :
    ‖UnitAddTorus.mFourier k y‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply, norm_prod, Circle.norm_coe]

lemma vol1 {d : Type} [Fintype d] : (volume : Measure (UnitAddTorus d)).real Set.univ = 1 := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by simp⟩
  exact probReal_univ (μ := Measure.pi fun _ : d => (volume : Measure UnitAddCircle))

lemma mF_int {d : Type} [Fintype d] (k : d → ℤ) (v : UnitAddTorus d)
    (hv : UnitAddTorus.mFourier k v ≠ 1) : ∫ x, UnitAddTorus.mFourier k x = 0 := by
  have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus d)))
    (fun x => UnitAddTorus.mFourier k x) v
  simp only [mF_add] at h
  rw [integral_mul_const] at h
  have h2 : (∫ x, UnitAddTorus.mFourier k x) * (UnitAddTorus.mFourier k v - 1) = 0 := by
    rw [mul_sub, h]; ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact absurd (sub_eq_zero.1 h3) hv

lemma avg {d : Type} [Fintype d] (v x0 : UnitAddTorus d)
    (hv : ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k v ≠ 1) (P : C(UnitAddTorus d, ℂ))
    (hP : P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d)))) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ t ∈ Finset.range N, P (x0 + t • v)) atTop
      (𝓝 (∫ x, P x)) := by
  induction hP using Submodule.span_induction with
  | mem P h =>
    obtain ⟨k, rfl⟩ := h
    by_cases hk : k = 0
    · subst hk
      simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, integral_const, vol1, one_smul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
    · rw [mF_int k v (hv k hk)]
      have h1 := hv k hk
      set z := UnitAddTorus.mFourier k v with hz
      have hz1 : ‖z‖ = 1 := mF_norm k v
      refine Tendsto.zero_mul_isBoundedUnder_le ?_ ?_
      · exact tendsto_inv_atTop_nhds_zero_nat
      · refine isBoundedUnder_of ⟨2 / ‖z - 1‖, fun N => ?_⟩
        simp only [Function.comp, mF_add, mF_nsmul, ← hz, ← Finset.mul_sum]
        rw [norm_mul, mF_norm, one_mul, geom_sum_eq h1, norm_div]
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, hz1]; norm_num
  | zero => simp
  | add P Q _ _ h1 h2 =>
    have h3 := h1.add h2
    rw [← integral_add (P.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (Q.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))] at h3
    simpa [Finset.sum_add_distrib, mul_add] using h3
  | smul c P _ h1 =>
    have h3 := h1.const_mul c
    rw [← integral_const_mul] at h3
    simpa [← Finset.mul_sum, mul_left_comm] using h3

lemma dens {d : Type} [Fintype d] (v x0 : UnitAddTorus d)
    (hv : ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k v ≠ 1)
    (U : Set (UnitAddTorus d)) (hU : IsOpen U) (p : UnitAddTorus d) (hp : p ∈ U) :
    ∃ t : ℕ, x0 + t • v ∈ U := by
  by_contra! hno
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := p)) (by simpa using hp)
  have hf1 : f p = 1 := hf1 (by simp)
  have hpos : 0 < ∫ x, f x :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
      (fun x => (hf x).1) (x := p) (by rw [hf1]; exact one_ne_zero)
  set I := ∫ x, f x with hI
  let F : C(UnitAddTorus d, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
  have hFI : ∫ x, F x = (I : ℂ) := by
    simp only [F, hI, ContinuousMap.coe_mk]
    exact integral_ofReal
  have hF : F ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP, hPF⟩ := Metric.mem_closure_iff.1 hF (I / 4) (by positivity)
  have hpt : ∀ x, ‖P x - F x‖ ≤ I / 4 := fun x => by
    have := (P - F).norm_coe_le_norm x
    rw [dist_comm, dist_eq_norm] at hPF
    exact this.trans hPF.le
  have h1 : ‖∫ x, P x‖ ≤ I / 4 := by
    refine le_of_tendsto (avg v x0 hv P hP).norm (Eventually.of_forall fun N => ?_)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have : ‖∑ t ∈ Finset.range N, P (x0 + t • v)‖ ≤ N * (I / 4) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (I / 4) fun t _ => ?_).trans (by simp)
      have h2 := hpt (x0 + t • v)
      have h3 : F (x0 + t • v) = 0 := by
        have := hf0 (hno t)
        simpa [F] using this
      rwa [h3, sub_zero] at h2
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp; positivity
    · have hN : (0 : ℝ) < N := by exact_mod_cast h
      rw [inv_mul_le_iff₀ hN]; exact this
  have h2 : ‖(∫ x, P x) - ∫ x, F x‖ ≤ I / 4 := by
    rw [← integral_sub (P.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans ?_
    rw [vol1, mul_one]
  have h3 : ‖∫ x, F x‖ = I := by
    rw [hFI, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have h4 := norm_sub_norm_le (∫ x, F x) (∫ x, P x)
  rw [norm_sub_rev] at h4
  linarith

/-- Kronecker's theorem for natural multiples, in terms of real numbers. -/
lemma win {d : Type} [Fintype d] (v x0 l u : d → ℝ) (hlu : ∀ i, l i < u i)
    (hv : ∀ k : d → ℤ, k ≠ 0 → ∀ z : ℤ, ∑ i, (k i : ℝ) * v i ≠ z) :
    ∃ t : ℕ, ∃ K : d → ℤ, ∀ i, l i < x0 i + t * v i - K i ∧ x0 i + t * v i - K i < u i := by
  have hopen : IsOpen (Set.univ.pi fun i => ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (l i) (u i)) :=
    isOpen_set_pi Set.finite_univ fun i _ => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨t, ht⟩ := dens (fun i => ((v i : ℝ) : UnitAddCircle)) (fun i => ((x0 i : ℝ) : UnitAddCircle))
    (by
      intro k hk h
      have h1 : UnitAddTorus.mFourier k (fun i => ((v i : ℝ) : UnitAddCircle))
          = Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * v i : ℝ) : ℂ)) := by
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h1, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      rw [mul_comm] at hn
      have h3 := mul_right_cancel₀ h2 hn
      exact hv k hk n (by exact_mod_cast h3))
    _ hopen (fun i => (((l i + u i) / 2 : ℝ) : UnitAddCircle))
    (by
      intro i _
      exact ⟨_, ⟨by linarith [hlu i], by linarith [hlu i]⟩, rfl⟩)
  have h : ∀ i, ∃ K : ℤ, l i < x0 i + t * v i - K ∧ x0 i + t * v i - K < u i := by
    intro i
    obtain ⟨y, hy, hy2⟩ := ht i trivial
    have h2 : ((y : ℝ) : UnitAddCircle) = ((x0 i + t * v i : ℝ) : UnitAddCircle) := by
      rw [hy2]
      simp [← nsmul_eq_mul]
    have h3 : ((x0 i + t * v i - y : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h2, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h3
    refine ⟨n, ?_⟩
    have h4 : x0 i + t * v i - n = y := by
      simp at hn; linarith
    rw [h4]; exact hy
  choose K hK using h
  exact ⟨t, K, hK⟩

/-- The defining property of `L`, with integer floors described by inequalities. -/
def Good (α : ℝ) : Prop := ∀ (n : ℕ) (m j : ℤ), Odd (n : ℤ) → (m : ℝ) ≤ n * α → n * α < m + 1 → Odd m →
  (j : ℝ) ≤ m * α → m * α < j + 1 → Odd j

lemma good_iff {α : ℝ} (h0 : 0 < α) :
    (∀ n : ℕ, Odd n → Odd ⌊(n : ℝ) * α⌋₊ → Odd ⌊(⌊(n : ℝ) * α⌋₊ : ℝ) * α⌋₊) ↔ Good α := by
  constructor
  · intro h n m j hn h1 h2 hm h3 h4
    have hnn : (0 : ℝ) ≤ n * α := by positivity
    have hm0 : 0 ≤ m := by
      have : (-1 : ℝ) < m := by linarith
      have : (-1 : ℤ) < m := by exact_mod_cast this
      omega
    lift m to ℕ using hm0
    have e1 : ⌊(n : ℝ) * α⌋₊ = m := (Nat.floor_eq_iff hnn).2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hmn : (0 : ℝ) ≤ (m : ℕ) * α := by positivity
    have hj0 : 0 ≤ j := by
      have : (-1 : ℝ) < j := by push_cast at h4; linarith
      have : (-1 : ℤ) < j := by exact_mod_cast this
      omega
    lift j to ℕ using hj0
    have e2 : ⌊((m : ℕ) : ℝ) * α⌋₊ = j :=
      (Nat.floor_eq_iff hmn).2 ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    have := h n (by exact_mod_cast hn) (by rw [e1]; exact_mod_cast hm)
    rw [e1, e2] at this
    exact_mod_cast this
  · intro h n hn hm
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ n * α by positivity)
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * α)
    set m := ⌊(n : ℝ) * α⌋₊
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ m * α by positivity)
    have h4 := Nat.lt_floor_add_one ((m : ℝ) * α)
    have := h n m ⌊(m : ℝ) * α⌋₊ (by exact_mod_cast hn) (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast hm) (by exact_mod_cast h3) (by exact_mod_cast h4)
    exact_mod_cast this

lemma par {b c m n : ℤ} (hm : Odd m) (hn : Odd n) : Odd (b * m + c * n) ↔ Odd (b + c) := by
  simp only [Int.odd_add, Int.odd_mul, hm, hn, ← Int.not_odd_iff_even]
  tauto

lemma suff {b c : ℤ} {α : ℝ} (hα : α = ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * c)) / 2)
    (h : (0 < c ∧ c ≤ b ∧ Even (b + c)) ∨ (c < 0 ∧ 1 - c < b ∧ Odd (b + c))) :
    0 < α ∧ Irrational α ∧ Good α := by
  have hD : (0 : ℝ) ≤ (b : ℝ) ^ 2 + 4 * c := by
    have : 0 ≤ b ^ 2 + 4 * c := by rcases h with h | h <;> nlinarith
    exact_mod_cast this
  have hs0 := Real.sqrt_nonneg ((b : ℝ) ^ 2 + 4 * c)
  have hs2 := Real.sq_sqrt hD
  have hirr : ¬ IsSquare (b ^ 2 + 4 * c) → Irrational √((b : ℝ) ^ 2 + 4 * c) := by
    intro hh
    have := irrational_sqrt_intCast_iff.2 ⟨hh, by exact_mod_cast hD⟩
    push_cast at this
    exact this
  set s := √((b : ℝ) ^ 2 + 4 * c) with hs
  have hb : 0 < b := by rcases h with h | h <;> omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hpos : 0 < α := by rw [hα]; positivity
  have hquad : α ^ 2 = b * α + c := by rw [hα]; linarith
  have hbet : (0 < c ∧ Even (b + c) ∧ -1 < b - α ∧ b - α < 0) ∨
      (c < 0 ∧ Odd (b + c) ∧ 0 < b - α ∧ b - α < 1) := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      have h1' : (0 : ℝ) < c := by exact_mod_cast h1
      have h2' : (c : ℝ) ≤ b := by exact_mod_cast h2
      refine ⟨h1, h3, ?_, ?_⟩
      · have : s < b + 2 := by nlinarith
        linarith
      · have : b < s := by nlinarith
        linarith
    · right
      have h1' : (c : ℝ) < 0 := by exact_mod_cast h1
      have h2' : (1 : ℝ) - c < b := by exact_mod_cast h2
      refine ⟨h1, h3, ?_, ?_⟩
      · have : s < b := by nlinarith
        linarith
      · have : b - 2 < s := by nlinarith
        linarith
  have hsirr : Irrational s := by
    apply hirr
    rintro ⟨r, hr⟩
    have hr' : s = |(r : ℝ)| := by
      rw [hs, ← Real.sqrt_mul_self_eq_abs]
      congr 1
      exact_mod_cast hr
    have hr2 : s = ((|r| : ℤ) : ℝ) := by rw [hr']; push_cast; rfl
    have hr3 : |r| * |r| = b ^ 2 + 4 * c := by rw [abs_mul_abs_self, hr]
    generalize |r| = q at hr2 hr3
    rcases hbet with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
    · have a1 : (q : ℝ) < b + 2 := by linarith
      have a2 : (b : ℝ) < q := by linarith
      have a1' : q < b + 2 := by exact_mod_cast a1
      have a2' : b < q := by exact_mod_cast a2
      obtain rfl : q = b + 1 := by omega
      ring_nf at hr3
      omega
    · have a1 : (b : ℝ) - 2 < q := by linarith
      have a2 : (q : ℝ) < b := by linarith
      have a1' : b - 2 < q := by exact_mod_cast a1
      have a2' : q < b := by exact_mod_cast a2
      obtain rfl : q = b - 1 := by omega
      ring_nf at hr3
      omega
  have hαirr : Irrational α := by
    rw [hα]
    exact_mod_cast (hsirr.intCast_add b).div_natCast (m := 2) (by norm_num)
  refine ⟨hpos, hαirr, ?_⟩
  intro n m j hn h1 h2 hm h3 h4
  have hn0 : (n : ℤ) ≠ 0 := by rintro h; rw [h] at hn; exact absurd hn (by decide)
  have hne : (n : ℝ) * α ≠ m := by
    have := (hαirr.intCast_mul hn0).ne_int m
    exact_mod_cast this
  have h1 : (m : ℝ) < n * α := lt_of_le_of_ne h1 (Ne.symm hne)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = n * α - m := ⟨_, rfl⟩
  have t0 : 0 < θ := by linarith
  have t1 : θ < 1 := by linarith
  have key : m * α = ((b * m + c * n : ℤ) : ℝ) + θ * (b - α) := by
    push_cast
    rw [hθ]
    linear_combination (n : ℝ) * hquad
  have hp := par (b := b) (c := c) hm hn
  rcases hbet with ⟨_, he, b1, b2⟩ | ⟨_, he, b1, b2⟩
  · have a1 : -1 < θ * (b - α) := by nlinarith
    have a2 : θ * (b - α) < 0 := by nlinarith
    have a3 : (j : ℝ) < ((b * m + c * n : ℤ) : ℝ) := by linarith
    have a4 : ((b * m + c * n : ℤ) : ℝ) < j + 2 := by linarith
    have a3' : j < b * m + c * n := by exact_mod_cast a3
    have a4' : b * m + c * n < j + 2 := by exact_mod_cast a4
    rw [← Int.not_odd_iff_even, ← hp, Int.not_odd_iff_even] at he
    have : j = b * m + c * n - 1 := by omega
    rw [this]; exact he.sub_odd odd_one
  · have a1 : 0 < θ * (b - α) := by positivity
    have a2 : θ * (b - α) < 1 := by nlinarith
    have a3 : (j : ℝ) < ((b * m + c * n : ℤ) : ℝ) + 1 := by linarith
    have a4 : ((b * m + c * n : ℤ) : ℝ) < j + 1 := by linarith
    have a3' : j < b * m + c * n + 1 := by exact_mod_cast a3
    have a4' : b * m + c * n < j + 1 := by exact_mod_cast a4
    have : j = b * m + c * n := by omega
    rw [this]; exact hp.2 he

lemma win1 {α : ℝ} (hα : Irrational α) (N : ℕ) (hN : 0 < N) (m0 n0 : ℤ) {u w : ℝ} (huw : u < w) :
    ∃ (n : ℕ) (m : ℤ), (∃ k, (n : ℤ) = n0 + N * k) ∧ (∃ k, m = m0 + N * k) ∧
      u < n * α - m ∧ n * α - m < w := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = n0 % N := ⟨(n0 % N).toNat, by
    have := Int.emod_nonneg n0 hNZ.ne'; omega⟩
  obtain ⟨t, K, h⟩ := win (d := Unit) (fun _ => α) (fun _ => (r * α - m0) / N) (fun _ => u / N)
    (fun _ => w / N) (fun _ => by gcongr) (by
      intro k hk z hz
      have hk0 : k () ≠ 0 := fun h => hk (funext fun _ => h)
      rw [Fintype.sum_unique] at hz
      exact (hα.intCast_mul hk0).ne_int z hz)
  obtain ⟨h1, h2⟩ := h ()
  refine ⟨r + N * t, m0 + N * K (), ⟨t - n0 / N, ?_⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · push_cast
    rw [hr]
    have := Int.emod_add_mul_ediv n0 N
    linear_combination this
  · rw [div_lt_iff₀ hNR] at h1
    have e : ((r * α - m0) / N + t * α - K ()) * N = (r * α - m0) + N * t * α - N * K () := by
      field_simp
    push_cast
    linarith
  · rw [lt_div_iff₀ hNR] at h2
    have e : ((r * α - m0) / N + t * α - K ()) * N = (r * α - m0) + N * t * α - N * K () := by
      field_simp
    push_cast
    linarith

/-- Case 1: a number in `L` satisfies a quadratic equation over the integers. -/
lemma quad {α : ℝ} (h0 : 0 < α) (hα : Irrational α) (hg : Good α) :
    ∃ i j k : ℤ, 0 < i ∧ (i : ℝ) * α ^ 2 = j * α + k := by
  by_contra! hno
  have hE : 0 < 1 / (2 * (α + 1)) := by positivity
  have hE1 : 1 / (2 * (α + 1)) * (2 * (α + 1)) = 1 := by field_simp
  set ε := 1 / (2 * (α + 1))
  obtain ⟨t, K, h⟩ := win (d := Fin 2) ![α, α ^ 2] ![α / 2, α ^ 2 / 2] ![1 / 2, 1 / 4]
    ![1 / 2 + ε / 2, 1 / 2] (by
      intro i; fin_cases i
      · simpa using hE
      · norm_num) (by
      intro k hk z hz
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
      rcases lt_trichotomy (k 1) 0 with h1 | h1 | h1
      · refine hno (- k 1) (k 0) (- z) (by omega) ?_
        push_cast; linarith
      · rw [h1] at hz
        have hk0 : k 0 ≠ 0 := fun h => hk (by funext i; fin_cases i <;> simp [h, h1])
        refine (hα.intCast_mul hk0).ne_int z ?_
        simpa using hz
      · refine hno (k 1) (- k 0) z h1 ?_
        push_cast; linarith)
  obtain ⟨a1, a2⟩ := h 0
  obtain ⟨a3, a4⟩ := h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a1 a2 a3 a4
  have hb : ε * α < 1 / 2 := by nlinarith
  have hb2 : ε < 1 := by nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ((2 * t + 1 : ℕ) : ℝ) * α - (2 * K 0 + 1 : ℤ) := ⟨_, rfl⟩
  have t0 : 0 < θ := by rw [hθ]; push_cast; linarith
  have t1 : θ < ε := by rw [hθ]; push_cast; linarith
  have t2 : θ * α < 1 / 2 := by nlinarith
  have t3 : 0 < θ * α := by positivity
  have key : ((2 * K 0 + 1 : ℤ) : ℝ) * α = (2 * t + 1) * α ^ 2 - θ * α := by
    rw [hθ]; push_cast; ring
  have := hg (2 * t + 1) (2 * K 0 + 1) (2 * K 1) (by push_cast; exact odd_two_mul_add_one _)
    (by linarith) (by linarith) (odd_two_mul_add_one _)
    (by rw [key]; push_cast; linarith) (by rw [key]; push_cast; linarith)
  exact absurd this (by simp)

/-- The equation can be taken primitive, with a Bezout relation. -/
lemma prim {α : ℝ} (h : ∃ i j k : ℤ, 0 < i ∧ (i : ℝ) * α ^ 2 = j * α + k) :
    ∃ a b c x y z : ℤ, 0 < a ∧ (a : ℝ) * α ^ 2 = b * α + c ∧ a * x + b * y + c * z = 1 := by
  obtain ⟨i, j, k, hi, h⟩ := h
  have hg0 : 0 < Int.gcd i (Int.gcd j k) := Int.gcd_pos_of_ne_zero_left _ hi.ne'
  have e1 : ∃ x y z : ℤ, (Int.gcd i (Int.gcd j k) : ℤ) = i * x + j * y + k * z := by
    have e2 := Int.gcd_eq_gcd_ab i (Int.gcd j k)
    have e3 := Int.gcd_eq_gcd_ab j k
    refine ⟨Int.gcdA i (Int.gcd j k), Int.gcdA j k * Int.gcdB i (Int.gcd j k),
      Int.gcdB j k * Int.gcdB i (Int.gcd j k), ?_⟩
    linear_combination e2 + Int.gcdB i (Int.gcd j k) * e3
  have d1 : (Int.gcd i (Int.gcd j k) : ℤ) ∣ i := Int.gcd_dvd_left ..
  have d2 : (Int.gcd i (Int.gcd j k) : ℤ) ∣ Int.gcd j k := Int.gcd_dvd_right ..
  have d3 := d2.trans (Int.gcd_dvd_left ..)
  have d4 := d2.trans (Int.gcd_dvd_right ..)
  clear d2
  generalize (Int.gcd i (Int.gcd j k)) = g at *
  obtain ⟨a, rfl⟩ := d1
  obtain ⟨b, rfl⟩ := d3
  obtain ⟨c, rfl⟩ := d4
  obtain ⟨x, y, z, e1⟩ := e1
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg0
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  refine ⟨a, b, c, x, y, z, pos_of_mul_pos_right hi hgZ.le, ?_, ?_⟩
  · push_cast at h
    refine mul_left_cancel₀ hgR ?_
    linear_combination h
  · refine mul_left_cancel₀ hgZ.ne' ?_
    linear_combination -e1

/-- Case 2a: the leading coefficient is one. -/
lemma monic {α : ℝ} (hα : Irrational α) (hg : Good α) {a b c x y z : ℤ}
    (ha : 0 < a) (hq : (a : ℝ) * α ^ 2 = b * α + c) (hB : a * x + b * y + c * z = 1) : a = 1 := by
  by_contra hne
  have ha2 : 2 ≤ a := by omega
  have ha2R : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have haR : (0 : ℝ) < a := by linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b - a * α := ⟨_, rfl⟩
  have hβ0 : β ≠ 0 := by
    have := (hα.intCast_mul ha.ne').ne_int b
    intro h; apply this; linarith
  -- the residue
  obtain ⟨s, r, hs, hs2⟩ : ∃ s r : ℤ, s = b + c + 2 * r ∧
      ((0 < β ∧ 0 ≤ s ∧ s ≤ 1) ∨ (β < 0 ∧ 1 ≤ s ∧ s ≤ 2)) := by
    rcases lt_or_gt_of_ne hβ0 with h | h
    · exact ⟨2 - (b + c) % 2, 1 - (b + c) % 2 - (b + c) / 2, by omega, Or.inr ⟨h, by omega, by omega⟩⟩
    · exact ⟨(b + c) % 2, - ((b + c) / 2), by omega, Or.inl ⟨h, by omega, by omega⟩⟩
  have hE : 0 < 1 / (|β| + 1) := by positivity
  have hE1 : 1 / (|β| + 1) * (|β| + 1) = 1 := by field_simp
  set ε := 1 / (|β| + 1)
  have hab := abs_nonneg β
  have hE2 : ε ≤ 1 := by nlinarith
  obtain ⟨n, m, ⟨k1, hn⟩, ⟨k2, hm⟩, t0, t1⟩ := win1 hα (2 * a).toNat (by omega)
    (1 + 2 * r * y) (1 + 2 * r * z) hE
  have hN : (((2 * a).toNat : ℕ) : ℤ) = 2 * a := by omega
  rw [hN] at hn hm
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = n * α - m := ⟨_, rfl⟩
  rw [← hθ] at t0 t1
  have hlin : b * m + c * n = s + 2 * a * (b * k2 + c * k1 - r * x) := by
    rw [hn, hm, hs]; linear_combination (2 * r) * hB
  set J := b * k2 + c * k1 - r * x
  have hlinR : (b : ℝ) * m + c * n = s + 2 * a * J := by exact_mod_cast hlin
  have key : a * (m * α) = s + 2 * a * J + θ * β := by
    rw [← hlinR, hθ, hβ]; linear_combination (n : ℝ) * hq
  have hbd : θ * |β| < 1 := by nlinarith
  have hbounds : 0 ≤ s + θ * β ∧ s + θ * β < 2 := by
    rcases hs2 with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
    · rw [abs_of_pos h] at hbd
      have h1' : (0 : ℝ) ≤ s := by exact_mod_cast h1
      have h2' : (s : ℝ) ≤ 1 := by exact_mod_cast h2
      have : 0 < θ * β := by positivity
      constructor <;> linarith
    · rw [abs_of_neg h] at hbd
      have h1' : (1 : ℝ) ≤ s := by exact_mod_cast h1
      have h2' : (s : ℝ) ≤ 2 := by exact_mod_cast h2
      have : θ * β < 0 := by nlinarith
      constructor <;> linarith
  have := hg n m (2 * J) (by rw [hn]; exact ⟨r * z + a * k1, by ring⟩) (by linarith) (by linarith)
    (by rw [hm]; exact ⟨r * y + a * k2, by ring⟩)
    (by push_cast; refine le_of_mul_le_mul_left ?_ haR; rw [key]; linarith [hbounds.1])
    (by push_cast; refine lt_of_mul_lt_mul_left ?_ haR.le; rw [key]; linarith [hbounds.2])
  exact absurd this (by simp)

/-- Case 2b, the parity forced by a window of fractional parts. -/
lemma window {α : ℝ} (hα : Irrational α) (hg : Good α) {b c : ℤ} (hq : α ^ 2 = b * α + c)
    {u w : ℝ} (huw : u < w) (hu : 0 ≤ u) (hw : w ≤ 1) (e : ℤ)
    (he : ∀ θ, u < θ → θ < w → (e : ℝ) ≤ θ * (b - α) ∧ θ * (b - α) < e + 1) : Odd (b + c + e) := by
  obtain ⟨n, m, ⟨k1, hn⟩, ⟨k2, hm⟩, t0, t1⟩ := win1 hα 2 (by norm_num) 1 1 huw
  have hn' : Odd (n : ℤ) := ⟨k1, by rw [hn]; push_cast; ring⟩
  have hm' : Odd m := ⟨k2, by rw [hm]; push_cast; ring⟩
  obtain ⟨h1, h2⟩ := he _ t0 t1
  have key : m * α = b * m + c * n + (n * α - m) * (b - α) := by
    linear_combination (n : ℝ) * hq
  have := hg n m (b * m + c * n + e) hn' (by linarith) (by linarith) hm'
    (by push_cast; linarith) (by push_cast; linarith)
  have hp := par (b := b) (c := c) hm' hn'
  rw [Int.odd_add] at this ⊢
  rwa [← hp]

lemma nec {α : ℝ} (h0 : 0 < α) (hα : Irrational α) (hg : Good α) :
    ∃ b c : ℤ, α = ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * c)) / 2 ∧
    ((0 < c ∧ c ≤ b ∧ Even (b + c)) ∨ (c < 0 ∧ 1 - c < b ∧ Odd (b + c))) := by
  obtain ⟨a, b, c, x, y, z, ha, hq, hB⟩ := prim (quad h0 hα hg)
  obtain rfl := monic hα hg ha hq hB
  rw [Int.cast_one, one_mul] at hq
  refine ⟨b, c, ?_⟩
  have hirr : Irrational (b - α) := by exact_mod_cast hα.intCast_sub b
  have n0 : b - α ≠ 0 := by exact_mod_cast hirr.ne_int 0
  have n1 : b - α ≠ 1 := by exact_mod_cast hirr.ne_int 1
  have n2 : b - α ≠ -1 := by exact_mod_cast hirr.ne_int (-1)
  have hc : (c : ℝ) = - (α * (b - α)) := by linarith
  have fin : 0 < 2 * α - b → α = ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * c)) / 2 := by
    intro h
    have : (b : ℝ) ^ 2 + 4 * c = (2 * α - b) ^ 2 := by rw [hc]; ring
    rw [this, Real.sqrt_sq h.le]; ring
  have W := fun {u w : ℝ} (huw : u < w) hu hw e he => window hα hg hq huw hu hw e he
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b - α := ⟨_, rfl⟩
  rw [← hβ] at n0 n1 n2 hc W
  rcases lt_or_gt_of_ne n0 with hneg | hpos
  · have hE1 : 1 / (-β + 1) * (-β + 1) = 1 := by
      have : -β + 1 ≠ 0 := by linarith
      field_simp
    have hE : 0 < 1 / (-β + 1) := by
      have : 0 < -β + 1 := by linarith
      positivity
    have o1 := W hE le_rfl (by nlinarith) (-1) (fun θ h1 h2 => by
      push_cast
      constructor <;> nlinarith)
    have hev : Even (b + c) := by
      rw [← Int.not_odd_iff_even]; intro h
      rw [Int.odd_iff] at *; omega
    have hgt : -1 < β := by
      by_contra hle
      have hlt : β < -1 := lt_of_le_of_ne (not_lt.1 hle) n2
      have hb0 : 0 < -β := by linarith
      have i1 : 1 / (-β) * (-β) = 1 := by field_simp
      have i2 : 2 / (-β) * (-β) = 2 := by field_simp
      have i3 : 0 < 1 / (-β) := by positivity
      have o2 := W (u := 1 / (-β)) (w := min 1 (2 / (-β)))
        (lt_min (by nlinarith) (by gcongr; norm_num)) i3.le (min_le_left _ _) (-2) (fun θ h1 h2 => by
          have h3 := lt_of_lt_of_le h2 (min_le_right _ _)
          push_cast
          constructor <;> nlinarith)
      rw [Int.odd_iff] at *; omega
    have c1 : 0 < c := by
      have : (0 : ℝ) < c := by rw [hc]; nlinarith
      exact_mod_cast this
    have c2 : c < b + 1 := by
      have : (c : ℝ) < b + 1 := by
        have : 0 < (1 + α) * (1 + β) := mul_pos (by linarith) (by linarith)
        nlinarith
      exact_mod_cast this
    exact ⟨fin (by linarith), Or.inl ⟨c1, by omega, hev⟩⟩
  · have hE1 : 1 / (β + 1) * (β + 1) = 1 := by field_simp
    have hE : 0 < 1 / (β + 1) := by positivity
    have o1 := W hE le_rfl (by nlinarith) 0 (fun θ h1 h2 => by
      push_cast
      constructor <;> nlinarith)
    rw [add_zero] at o1
    have hlt : β < 1 := by
      by_contra hle
      have hlt : 1 < β := lt_of_le_of_ne (not_lt.1 hle) (Ne.symm n1)
      have i1 : 1 / β * β = 1 := by field_simp
      have i2 : 2 / β * β = 2 := by field_simp
      have i3 : 0 < 1 / β := by positivity
      have o2 := W (u := 1 / β) (w := min 1 (2 / β))
        (lt_min (by nlinarith) (by gcongr; norm_num)) i3.le (min_le_left _ _) 1 (fun θ h1 h2 => by
          have h3 := lt_of_lt_of_le h2 (min_le_right _ _)
          push_cast
          constructor <;> nlinarith)
      rw [Int.odd_iff] at *; omega
    have c1 : c < 0 := by
      have : (c : ℝ) < 0 := by rw [hc]; nlinarith [mul_pos h0 hpos]
      exact_mod_cast this
    have c1' : (c : ℝ) ≤ -1 := by exact_mod_cast (by omega : c ≤ -1)
    have hα1 : 1 < α := by nlinarith
    have c2 : 1 - c < b := by
      have : (1 : ℝ) - c < b := by
        have : 0 < (α - 1) * (1 - β) := mul_pos (by linarith) (by linarith)
        nlinarith
      exact_mod_cast this
    exact ⟨fin (by linarith), Or.inr ⟨c1, c2, o1⟩⟩

lemma final : L = {α | ∃ b c : ℤ, α = ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * c)) / 2 ∧
    ((0 < c ∧ c ≤ b ∧ Even (b + c)) ∨ (c < 0 ∧ 1 - c < b ∧ Odd (b + c)))} := by
  ext α
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact nec h0 h1 ((good_iff h0).1 h2)
  · rintro ⟨b, c, h1, h2⟩
    obtain ⟨h0, h3, h4⟩ := suff h1 h2
    exact ⟨h0, h3, (good_iff h0).2 h4⟩
end OMA.P_mo_353524_c2

theorem OMA.solution : type_of% @OMA.S_mo_353524_c2.main :=
  OMA.P_mo_353524_c2.final
