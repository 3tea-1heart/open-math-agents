import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R2_H2_R1

/-
A test at integer scales for the smoothed coefficients.

For the multiplied sequence b, take the finite heat sums with
weights b(n)/n² at 1/k, with exactly k² terms. Multiply by k
and take second differences. Only summability of these differences
with polynomial weights remains to be shown, allowing a different
Dirichlet polynomial multiplier at each order. The test asks for no
asymptotic coefficients, derivatives or estimates between samples.

The proof recovers an affine approximation from the two telescoping
sequences of slopes and intercepts. At a small y, use the variable
x with t = y + y²x. Every interval of length eight on a fixed
x-window contains an inverse-integer sample. Pad the sample to the
common cutoff and subtract the affine approximation. Repeated mean
value estimates give a small value of every derivative somewhere
in the window. The absolute series at 2 supplies a uniform bound
for the highest derivative. Descending now gives a uniform bound
for the second derivative. At x = 0 this is precisely the desired
finite sum times y⁴, so four extra orders suffice in this last step.
-/

open Filter Asymptotics Topology
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R2 (exp_pow finite_conv)

/-- Absolute convergence only at 2. The weighted_mass argument in
https://github.com/lefttosolve2/open-math-agents/pull/386129
bounds the absolute sum on every finite set at this exponent. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- Discrete second differences of finite, twice-integrated samples. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    ∀ r : ℕ, ∃ c : ℕ → ℂ, (Function.support c).Finite ∧ LSeries c 2 ≠ 0 ∧
      let d := LSeries.term (LSeries.convolution c (fun n ↦ (E.LFunction n : ℂ))) 2
      let V := fun k : ℕ ↦ (k:ℂ) * ∑ n ∈ Finset.range (k^2),
        d n * (Real.exp (-n*(1/(k:ℝ))) : ℂ)
      let D := fun k ↦ V (k+1) - V k
      Summable (fun k : ℕ ↦ ((k:ℝ)+1)^r * ‖D (k+1) - D k‖)

/-- Weighted summability of increments bounds the distance to the limiting value. -/
lemma weighted_limit (g : ℕ → ℂ) (J : ℕ) (u : ℕ → ℝ)
    (hs : Summable u) (hu : ∀ n : ℕ, ((n:ℝ)+1)^J * ‖g (n+1) - g n‖ ≤ u n) :
    ∃ A : ℂ, ∀ k : ℕ, 0 < k → ‖g k - A‖ ≤ (∑' n, u n) * (1/(k:ℝ))^J := by
  let f := fun n ↦ g (n+1) - g n
  have hu' (n : ℕ) : ‖f n‖ ≤ u n :=
    (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ ((n : ℝ)+1)^J from one_le_pow₀ (by simp))).trans (hu n)
  have hf : Summable f := Summable.of_norm_bounded hs hu'
  have hn (n) := (norm_nonneg _).trans (hu' n)
  refine ⟨g 0 + ∑' n, f n, ?_⟩
  intro k hk
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have he : g k - (g 0 + ∑' n, f n) = -(∑' n, f (n+k)) := by
    rw [← hf.sum_add_tsum_nat_add k, show ∑ n ∈ Finset.range k, f n = g k - g 0 from
      Finset.sum_range_sub g k]
    abel
  rw [he, norm_neg, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have ht := (summable_nat_add_iff k).mpr hf.norm
  have hs' := (summable_nat_add_iff k).mpr hs
  have htail : (∑' n, u (n+k)) ≤ ∑' n, u n := by
    conv_rhs => rw [← hs.sum_add_tsum_nat_add k]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ ↦ hn i))
  apply le_trans (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm ht) (by positivity))
  rw [← tsum_mul_right]
  apply le_trans _ htail
  apply (ht.mul_right _).tsum_le_tsum _ hs'
  intro n
  rw [mul_comm]
  apply le_trans _ (hu (n+k))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

/-- The slope D and intercept V(k) − k D(k) have controlled increments. -/
lemma affine_samples (s : ℕ → ℂ) (J : ℕ) :
    let V := fun k : ℕ ↦ (k : ℂ) * s k
    let D := fun k : ℕ ↦ V (k+1) - V k
    Summable (fun k : ℕ ↦ ((k:ℝ)+1)^(J+1) * ‖D (k+1) - D k‖) →
    ∃ (A B : ℂ) (C : ℝ), 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
      ‖s k - (A + ((1/(k:ℝ) : ℝ) : ℂ)*B)‖ ≤ C * (1/(k:ℝ))^J := by
  intro V D hs
  let u := fun k : ℕ ↦ ((k:ℝ)+1)^(J+1) * ‖D (k+1) - D k‖
  let T := fun k : ℕ ↦ V k - k * D k
  have hu (k : ℕ) : 0 ≤ u k := by unfold u; positivity
  obtain ⟨A, hA⟩ := weighted_limit D J u hs (fun n ↦ by
    unfold u
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by omega)) (norm_nonneg _))
  obtain ⟨B, hB⟩ := weighted_limit T J u hs (fun n ↦ by
    have hh : T (n+1) - T n = -((n:ℂ)+1) * (D (n+1) - D n) := by
      simp only [T, D, Nat.cast_add, Nat.cast_one]; ring
    rw [hh, norm_mul, norm_neg, show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
      rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]; simp]
    unfold u; rw [pow_succ, mul_assoc])
  let H := ∑' n, u n
  have hh : 0 ≤ H := tsum_nonneg hu
  refine ⟨A, B, H+H, by positivity, fun k hk ↦ ?_⟩
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : s k - (A + ((1/(k:ℝ) : ℝ) : ℂ)*B) =
      (D k - A) + ((1/(k:ℝ) : ℝ) : ℂ) * (T k - B) := by
    change _ = (D k - A) + _ * (V k - k * D k - B)
    rw [show V k = k * s k from rfl]
    push_cast
    field_simp
    ring
  rw [he, add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add (hA k hk) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (one_div_le_one_div_of_le one_pos hp |>.trans
    (by norm_num))).trans (hB k hk)

/-- Pair separated sample intervals to find small slopes, then propagate bounds downwards. -/
lemma mesh_bound (M : ℕ) (L B : ℝ) (hL : 9 * (2:ℝ)^M ≤ L) (hB : 0 ≤ B)
    (F : ℕ → ℝ → ℝ) (hd : ∀ j x, HasDerivAt (F j) (F (j+1) x) x)
    (hs : ∀ x, 0 ≤ x → x + 8 ≤ L → ∃ t, x ≤ t ∧ t ≤ x + 8 ∧ |F 0 t| ≤ B)
    (ht : ∀ x ∈ Set.Icc 0 L, |F M x| ≤ B) (i : ℕ) (hi : i ≤ M) :
    |F i 0| ≤ (1 + L) ^ (M-i) * (2 ^ M * B) := by
  let W := fun j : ℕ ↦ 9 * (2:ℝ)^j - 1
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have samp (j : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x + W j ≤ L) :
      ∃ t, x ≤ t ∧ t ≤ x + W j ∧ |F j t| ≤ 2 ^ j * B := by
    induction j generalizing x with
    | zero => norm_num [W] at hu ⊢; exact hs x hx hu
    | succ j ih =>
      have he : W (j+1) = 2 * W j + 1 := by unfold W; rw [pow_succ]; ring
      have hj : 0 ≤ W j := by
        have : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
        unfold W; linarith
      obtain ⟨a, ha, ha', hfa⟩ := ih x hx (by linarith)
      obtain ⟨b, hb, hb', hfb⟩ := ih (x + W j + 1) (by linarith) (by linarith)
      obtain ⟨t, ⟨h1, h2⟩, heq⟩ := exists_hasDerivAt_eq_slope (F j) (F (j+1))
        (show a < b by linarith) (fun u _ ↦ (hd j u).continuousAt.continuousWithinAt)
        (fun u _ ↦ hd j u)
      refine ⟨t, by linarith, by linarith, ?_⟩
      rw [heq, abs_div, abs_of_pos (by linarith : 0 < b-a)]
      apply (div_le_self (abs_nonneg _) (by linarith : 1 ≤ b-a)).trans
      rw [pow_succ]
      linarith [abs_sub (F j b) (F j a)]
  have full (k j : ℕ) (hkj : j + k = M) (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
      |F j x| ≤ (1+L)^k * (2^M * B) := by
    induction k generalizing j x with
    | zero =>
      have hj : j = M := by omega
      rw [hj, pow_zero, one_mul]
      exact (ht x hx).trans (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num)))
    | succ k ih =>
      have hj : (2:ℝ)^j ≤ 2^M := pow_le_pow_right₀ (by norm_num) (by omega)
      have hw : 0 + W j ≤ L := by unfold W; linarith
      obtain ⟨t, ht0, htl, hft⟩ := samp j 0 le_rfl hw
      have htm : t ∈ Set.Icc 0 L := ⟨ht0, htl.trans hw⟩
      let D := (1+L)^k * (2^M * B)
      have hD : 0 ≤ D := by unfold D; positivity
      have htD : |F j t| ≤ D := by
        apply hft.trans
        have : (2:ℝ)^j * B ≤ 2^M*B := mul_le_mul_of_nonneg_right hj hB
        exact this.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
      have hdiff : ‖F j x - F j t‖ ≤ D * ‖x-t‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ ↦ (hd j z).hasDerivWithinAt)
          (fun z hz ↦ by rw [Real.norm_eq_abs]; exact ih (j+1) (by omega) z hz)
          (convex_Icc _ _) htm hx
      have hxt : ‖x-t‖ ≤ L := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1, hx.2, htm.2]
      have ha := hdiff.trans (mul_le_mul_of_nonneg_left hxt hD)
      rw [Real.norm_eq_abs] at ha
      rw [pow_succ', mul_assoc]
      change |F j x| ≤ (1 + L) * D
      linarith [abs_sub_abs_le_abs_sub (F j x) (F j t)]
  exact full (M-i) i (by omega) 0 ⟨le_rfl, hl.le⟩

/-- Project onto a norming real functional at the desired evaluation point. -/
lemma complex_mesh (M : ℕ) (L B : ℝ) (hL : 9 * (2:ℝ)^M ≤ L) (hB : 0 ≤ B)
    (F : ℕ → ℝ → ℂ) (hd : ∀ j x, HasDerivAt (F j) (F (j+1) x) x)
    (hs : ∀ x, 0 ≤ x → x + 8 ≤ L → ∃ t, x ≤ t ∧ t ≤ x + 8 ∧ ‖F 0 t‖ ≤ B)
    (ht : ∀ x ∈ Set.Icc 0 L, ‖F M x‖ ≤ B) (i : ℕ) (hi : i ≤ M) :
    ‖F i 0‖ ≤ (1 + L) ^ (M-i) * (2 ^ M * B) := by
  obtain ⟨φ, hφ, he⟩ := exists_dual_vector' ℝ (F i 0)
  have hle (z : ℂ) : |φ z| ≤ ‖z‖ := by simpa [hφ] using φ.le_opNorm z
  have hd' (j x) : HasDerivAt (fun s ↦ φ (F j s)) (φ (F (j+1) x)) x := by
    simpa using (hasDerivAt_const x φ).clm_apply (hd j x)
  have h := mesh_bound M L B hL hB (fun j x ↦ φ (F j x)) hd' (by
    intro x hx hu
    obtain ⟨t, hl, hr, hf⟩ := hs x hx hu
    exact ⟨t, hl, hr, (hle _).trans hf⟩) (fun x hx ↦ (hle _).trans (ht x hx)) i hi
  simpa [he] using h

/-- Rounding down the reciprocal puts a sample in every interval of length eight. -/
lemma grid (y L : ℝ) (hy : 0 < y) (hs : y ≤ 1/4) (hl : y*L ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hu : x + 8 ≤ L) :
    ∃ u : ℝ, x ≤ u ∧ u ≤ x+8 ∧
      ∃ k : ℕ, 0 < k ∧ y + y^2*u = 1 / (k:ℝ) := by
  let t := y + y^2*x
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 2*y := by
    have h : y*x ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith : x ≤ L) hy.le).trans hl
    unfold t; nlinarith [mul_le_mul_of_nonneg_left h hy.le]
  let k := ⌊1/t⌋₊
  have hk : (k : ℝ) * t ≤ 1 :=
    (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hk' : 1 < ((k : ℝ)+1) * t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hk0 : 0 < (k : ℝ) := pos_of_mul_pos_left (by nlinarith : 0 < (k:ℝ)*t) ht.le
  have hlow : t ≤ 1 / (k:ℝ) := (le_div_iff₀ hk0).mpr (by linarith)
  have hhi : 1 / (k:ℝ) ≤ t + 8*y^2 := by
    have hhalf : 1 ≤ 2 * (k:ℝ) * t := by nlinarith
    have h' : t ≤ 2 * (k:ℝ) * t^2 := by nlinarith [mul_le_mul_of_nonneg_right hhalf ht.le]
    have hs' : t^2 ≤ 4*y^2 := by nlinarith
    apply (div_le_iff₀ hk0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs' hk0.le]
  refine ⟨(1/(k:ℝ)-y)/y^2, (le_div_iff₀ (by positivity)).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr ?_, k, by exact_mod_cast hk0, ?_⟩
  · unfold t at hlow; linarith
  · unfold t at hhi; linarith
  · rw [mul_div_cancel₀ _ (by positivity)]; ring

/-- Derivatives of the scaled finite sum with its affine part removed. -/
lemma tower (d : ℕ → ℂ) (N : ℕ) (A B : ℂ) (y : ℝ) :
    let F := fun (j : ℕ) (x : ℝ) ↦
      (∑ n ∈ Finset.range N, d n * ((-n : ℂ) * y^2)^j *
        (Real.exp (-n*(y+y^2*x)) : ℂ)) -
      (if j = 0 then A + (y+y^2*x : ℝ) * B else if j = 1 then (y:ℂ)^2 * B else 0)
    ∀ j x, HasDerivAt (F j) (F (j+1) x) x := by
  intro F j x
  apply HasDerivAt.sub
  · apply HasDerivAt.fun_sum
    intro n hn
    have hu : HasDerivAt (fun u : ℝ ↦ y + y^2*u) (y^2) x := by
      simpa using (((hasDerivAt_id' x).const_mul (y^2)).const_add y)
    have he := (((hu.const_mul (-(n:ℝ))).exp).ofReal_comp).const_mul
      (d n * ((-n : ℂ) * y^2)^j)
    convert! he using 1
    push_cast
    ring
  · by_cases hj : j = 0
    · subst j
      have hu : HasDerivAt (fun u : ℝ ↦ y + y^2*u) (y^2) x := by
        simpa using (((hasDerivAt_id' x).const_mul (y^2)).const_add y)
      simpa using (hu.ofReal_comp.mul_const B).const_add A
    · simp only [if_neg hj, Nat.succ_ne_zero, Nat.succ.injEq, if_false]
      exact hasDerivAt_const x _

/-- The exponential absorbs the highest power without increasing the cutoff. -/
lemma top_bound (d : ℕ → ℂ) (hd : Summable d) (N J : ℕ) (y x : ℝ) (hy : 0 < y)
    (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.range N, d n * ((-n : ℂ) * y^2)^J *
        (Real.exp (-n*(y+y^2*x)) : ℂ)‖ ≤
      (∑' n, ‖d n‖) * J.factorial * y^J := by
  apply (norm_sum_le _ _).trans
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hd.norm.sum_le_tsum (Finset.range N)
    (fun n _ ↦ norm_nonneg _)) (by positivity : 0 ≤ (J.factorial:ℝ)*y^J))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hy, abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ((n:ℝ)*y^2)^J * Real.exp (-(n*y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg (sq_nonneg y) hx)]
    _ = ((n:ℝ)*y)^J * Real.exp (-(n*y)) * y^J := by
      rw [show (n:ℝ)*y^2 = n*y*y by ring, mul_pow ((n:ℝ)*y) y]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_pow _ (by positivity) _) (by positivity)

/-- An explicit error bound for extending a sample to any larger cutoff. -/
lemma pad (d : ℕ → ℂ) (hd : Summable d) (J k N : ℕ) (hk : 0 < k) (hn : k^2 ≤ N) :
    let t := 1 / (k:ℝ)
    ‖(∑ n ∈ Finset.range N, d n * (Real.exp (-n*t) : ℂ)) -
      ∑ n ∈ Finset.range (k^2), d n * (Real.exp (-n*t) : ℂ)‖ ≤
      (∑' n, ‖d n‖) * J.factorial * t^J := by
  intro t
  have htk : t * k = 1 := one_div_mul_cancel (by positivity)
  have ht : 0 < t := by unfold t; positivity
  rw [← Finset.sum_range_add_sum_Ico _ hn, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hd.norm.sum_le_tsum (Finset.Ico (k^2) N)
    (fun n _ ↦ norm_nonneg _)) (by positivity : 0 ≤ (J.factorial:ℝ)*t^J))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn' ↦ ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hl : (k : ℝ)^2 ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn').1
  have ht' : 1 ≤ (n:ℝ)*t*t := by
    calc
      _ = ((k:ℝ)*t)^2 := by rw [mul_comm, htk, one_pow]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg t)]
  rw [neg_mul]
  calc
    _ ≤ ((n:ℝ)*t*t)^J * Real.exp (-(n*t)) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ ht')
    _ = ((n:ℝ)*t)^J * Real.exp (-(n*t)) * t^J := by rw [mul_pow ((n:ℝ)*t) t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_pow _ (by positivity) _) (by positivity)

/-- Samples of a single polynomial in the exponential on the scaled window. -/
lemma sampled (d : ℕ → ℂ) (hd : Summable d) (J : ℕ) (A B : ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hs : ∀ k : ℕ, 0 < k →
      ‖(∑ n ∈ Finset.range (k^2), d n * (Real.exp (-n*(1/(k:ℝ))) : ℂ)) -
        (A + ((1/(k:ℝ) : ℝ) : ℂ)*B)‖ ≤ C * (1/(k:ℝ))^J)
    (y L : ℝ) (hy : 0 < y) (hy' : y ≤ 1/4) (hl : y*L ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hu : x + 8 ≤ L) :
    ∃ u, x ≤ u ∧ u ≤ x+8 ∧
      ‖(∑ n ∈ Finset.range ⌈1/y^2⌉₊, d n * (Real.exp (-n*(y+y^2*u)) : ℂ)) -
        (A + ((y+y^2*u : ℝ) : ℂ)*B)‖ ≤
          ((∑' n, ‖d n‖) * J.factorial + C) * 2^J * y^J := by
  obtain ⟨u,h1,h2,k,hk,he⟩ := grid y L hy hy' hl x hx hu
  have h3 : 0 ≤ u := hx.trans h1
  have h4 : y*u ≤ 1 := (mul_le_mul_of_nonneg_left (h2.trans hu) hy.le).trans hl
  have h5 : y ≤ 1/(k:ℝ) := by rw [← he]; exact le_add_of_nonneg_right (by positivity)
  have h6 : 1/(k:ℝ) ≤ 2*y := by rw [← he]; nlinarith [mul_le_mul_of_nonneg_left h4 hy.le]
  have hn : k^2 ≤ ⌈1/y^2⌉₊ := by
    have ht : y * (k:ℝ) ≤ 1 := (le_div_iff₀ (by positivity)).mp h5
    have h : (k:ℝ)^2 ≤ 1/y^2 := by
      rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
      exact pow_le_one₀ (by positivity) ht
    exact_mod_cast h.trans (Nat.le_ceil _)
  refine ⟨u, h1, h2, ?_⟩
  rw [he, mul_assoc _ (2^J), ← mul_pow]
  rw [← sub_add_sub_cancel _ (∑ n ∈ Finset.range (k^2),
    d n * (Real.exp (-n*(1/(k:ℝ))) : ℂ)) _]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add (pad d hd J k _ hk hn) (hs k hk))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h6 J) (by positivity)

/-- Recover the unsmoothed sum by taking exactly two derivatives. -/
lemma recover (a : ℕ → ℂ) (ha : a 0 = 0) (h : LSeriesSummable a 2)
    (m : ℕ) (A B : ℂ) (C : ℝ) (hc : 0 ≤ C) :
    let J := m+4
    let d := LSeries.term a 2
    (∀ k : ℕ, 0 < k →
      ‖(∑ n ∈ Finset.range (k^2), d n * (Real.exp (-n*(1/(k:ℝ))) : ℂ)) -
        (A + ((1/(k:ℝ) : ℝ) : ℂ)*B)‖ ≤ C * (1/(k:ℝ))^J) →
    (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
      a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m := by
  intro J d hs
  have hd : Summable d := h
  let L := 9 * (2:ℝ)^J
  have hL : 0 < L := by unfold L; positivity
  let D := (∑' n, ‖d n‖) * J.factorial
  have hD : 0 ≤ D := by unfold D; positivity
  let R := (D + C) * 2^J
  have hR : 0 ≤ R := by unfold R; positivity
  let Q := (1+L)^(J-2) * 2^J * R
  apply IsBigO.of_bound Q
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/4)), eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : 0 < 1/L))] with y hy hy' hyL
  have py : 0 < y := hy
  have hlim : y*L ≤ 1 := (le_div_iff₀ hL).mp (le_of_lt hyL)
  let N := ⌈1 / y^2⌉₊
  let F := fun (j : ℕ) (x : ℝ) ↦
      (∑ n ∈ Finset.range N, d n * ((-n : ℂ) * y^2)^j *
        (Real.exp (-n*(y+y^2*x)) : ℂ)) -
      (if j = 0 then A + (y+y^2*x : ℝ) * B else if j = 1 then (y:ℂ)^2 * B else 0)
  have hsup : D ≤ R := (le_add_of_nonneg_right hc).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have top : ∀ x ∈ Set.Icc 0 L, ‖F J x‖ ≤ R * y^J := by
    intro x hx
    have h0 : J ≠ 0 := by unfold J; omega
    have h1 : J ≠ 1 := by unfold J; omega
    simp only [F, if_neg h0, if_neg h1, sub_zero]
    exact (top_bound d hd N J y x py hx.1).trans
      (mul_le_mul_of_nonneg_right hsup (by positivity))
  have samp : ∀ x, 0 ≤ x → x + 8 ≤ L → ∃ t, x ≤ t ∧ t ≤ x + 8 ∧ ‖F 0 t‖ ≤ R * y^J := by
    intro x hx hu
    simpa only [F, pow_zero, mul_one, if_true] using
      sampled d hd J A B C hc hs y L py (le_of_lt hy') hlim x hx hu
  have hmesh := complex_mesh J L (R*y^J) le_rfl (by positivity) F
    (tower d N A B y) samp top 2 (by unfold J; omega)
  let S := ∑ n ∈ Finset.range N, a n * (Real.exp (-n*y) : ℂ)
  have h2 : F 2 0 = S * (y:ℂ)^4 := by
    simp only [F, S, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, if_false, sub_zero,
      mul_zero, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcancel : d n * (n:ℂ)^2 = a n := by
      by_cases hn : n = 0
      · simp [hn, ha]
      unfold d
      rw [LSeries.term_def, if_neg hn, Complex.cpow_ofNat,
        div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hn : (n:ℂ) ≠ 0))]
    calc
      _ = (d n * (n:ℂ)^2) * (Real.exp (-n*y) : ℂ) * (y:ℂ)^4 := by ring
      _ = _ := by rw [hcancel]
  rw [h2, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos py] at hmesh
  rw [Real.norm_of_nonneg (pow_pos py m).le]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < y^4)
  apply hmesh.trans
  change (1 + L)^(J-2) * (2^J * (R * y^J)) ≤ Q * y^m * y^4
  unfold Q
  rw [show y^J = y^m * y^4 by unfold J; rw [pow_add]]
  exact le_of_eq (by ring)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R2.H2 := by
  intro hconv hdisc K _ _ _ E _ hK m
  obtain ⟨c, hc, hn, hs⟩ := hdisc K E hK (m+4+1)
  let a := LSeries.convolution c (fun n ↦ (E.LFunction n : ℂ))
  let s := fun k : ℕ ↦ ∑ n ∈ Finset.range (k^2),
    LSeries.term a 2 n * (Real.exp (-n*(1/(k:ℝ))) : ℂ)
  obtain ⟨A, B, C, hC, bound⟩ := affine_samples s (m+4) hs
  have ha : LSeriesSummable a 2 := (finite_conv hc 2).convolution (hconv K E hK)
  exact ⟨c, hc, hn, recover a (LSeries.convolution_map_zero _ _) ha m A B C hC bound⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R2_H2_R1
