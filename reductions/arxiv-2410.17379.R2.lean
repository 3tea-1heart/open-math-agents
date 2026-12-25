import OMAStatements.S_arxiv_2410_17379

-- Reduction arxiv-2410.17379.R2 of More on the optimal arrangement of $2d$ lines in $\mathbb{C}^d$
-- Credit: @SirMacke
-- Every odd prime d is settled inside `main` (quadratic-character conference sequences, a 2-circulant
-- version of the Paley construction). What is left: d ≤ 165 that are 2 or not prime (the paper's
-- certified range) and composite d > 165.

open Matrix Finset OMA.S_arxiv_2410_17379
open scoped Matrix

namespace OMA.R_arxiv_2410_17379_R2

/-- The certified range of the paper, without the odd primes. -/
def H1 : Prop := ∀ d : ℕ, 1 ≤ d → d ≤ 165 → (d = 2 ∨ ¬ d.Prime) →
  ∃ v : Fin 2 → Fin d → ℂ, IsETF (twoCirc v)

/-- Composite dimensions above the certified range. -/
def H2 : Prop := ∀ d : ℕ, 165 < d → ¬ d.Prime →
  ∃ v : Fin 2 → Fin d → ℂ, IsETF (twoCirc v)





variable {p : ℕ} [Fact p.Prime]

lemma ringChar_ne (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact hp

lemma χc_zero : ((quadraticChar (ZMod p) 0 : ℤ) : ℂ) = 0 := by simp

lemma χc_mul (a b : ZMod p) : ((quadraticChar (ZMod p) (a * b) : ℤ) : ℂ) = ((quadraticChar (ZMod p) a : ℤ) : ℂ) * ((quadraticChar (ZMod p) b : ℤ) : ℂ) := by
  simp [map_mul]

lemma χc_star (a : ZMod p) : star (((quadraticChar (ZMod p) a : ℤ) : ℂ)) = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := by
  simp

lemma χc_sq {a : ZMod p} (ha : a ≠ 0) : ((quadraticChar (ZMod p) a : ℤ) : ℂ) * ((quadraticChar (ZMod p) a : ℤ) : ℂ) = 1 := by
  have := quadraticChar_sq_one ha
  exact_mod_cast (by rw [← sq]; exact this)

lemma χc_sum (hp : p ≠ 2) : ∑ k : ZMod p, ((quadraticChar (ZMod p) k : ℤ) : ℂ) = 0 := by
  have := quadraticChar_sum_zero (ringChar_ne hp)
  exact_mod_cast this

lemma χc_shift_sum (hp : p ≠ 2) (i : ZMod p) : ∑ k : ZMod p, ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) = 0 := by
  rw [← χc_sum hp]
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)

lemma jac (hp : p ≠ 2) {i : ZMod p} (hi : i ≠ 0) :
    ∑ k : ZMod p, ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ) = -1 := by
  have hχ := quadraticChar_ne_one (ringChar_ne hp)
  have hJ := jacobiSum_nontrivial_inv hχ
  rw [(quadraticChar_isQuadratic (ZMod p)).inv] at hJ
  have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  -- substitute k = i * x
  have e : ∑ k : ZMod p, ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ)
      = ∑ x : ZMod p, ((quadraticChar (ZMod p) (i * x - i) : ℤ) : ℂ) * ((quadraticChar (ZMod p) (i * x) : ℤ) : ℂ) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ i hi) _ _ (fun _ => rfl)).symm
  rw [e]
  have e2 : ∀ x : ZMod p, ((quadraticChar (ZMod p) (i * x - i) : ℤ) : ℂ) * ((quadraticChar (ZMod p) (i * x) : ℤ) : ℂ)
      = ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) * (((quadraticChar (ZMod p) x : ℤ) : ℂ) * ((quadraticChar (ZMod p) (1 - x) : ℤ) : ℂ)) := by
    intro x
    have : i * x - i = i * (-1) * (1 - x) := by ring
    rw [this, χc_mul, χc_mul, χc_mul]
    have := χc_sq hi
    linear_combination (((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) * ((quadraticChar (ZMod p) (1 - x) : ℤ) : ℂ) * ((quadraticChar (ZMod p) x : ℤ) : ℂ)) * this
  simp_rw [e2, ← Finset.mul_sum]
  have hJc : ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) * ((quadraticChar (ZMod p) (1 - x) : ℤ) : ℂ) = - ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) := by
    rw [jacobiSum] at hJ
    exact_mod_cast hJ
  rw [hJc]
  have := χc_sq (p := p) hm1
  linear_combination (-1 : ℂ) * this

lemma δ_star (k : ZMod p) : star ((if k = 0 then (1 : ℂ) else 0)) = (if k = 0 then (1 : ℂ) else 0) := by
  split_ifs <;> simp

lemma sum_δ : ∑ k : ZMod p, (if k = 0 then (1 : ℂ) else 0) = 1 := by simp

lemma sum_δ_shift (i : ZMod p) : ∑ k : ZMod p, (if (k - i) = 0 then (1 : ℂ) else 0) = 1 := by
  simp [sub_eq_zero]

lemma sum_χ_δ (i : ZMod p) : ∑ k : ZMod p, ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) * (if k = 0 then (1 : ℂ) else 0) = ((quadraticChar (ZMod p) (-i) : ℤ) : ℂ) := by
  simp

lemma sum_δ_χ (i : ZMod p) : ∑ k : ZMod p, (if (k - i) = 0 then (1 : ℂ) else 0) * ((quadraticChar (ZMod p) k : ℤ) : ℂ) = ((quadraticChar (ZMod p) i : ℤ) : ℂ) := by
  simp [sub_eq_zero]

lemma sum_δ_δ {i : ZMod p} (hi : i ≠ 0) : ∑ k : ZMod p, (if (k - i) = 0 then (1 : ℂ) else 0) * (if k = 0 then (1 : ℂ) else 0) = 0 := by
  simp [sub_eq_zero, Ne.symm hi]

lemma autocorr (hp : p ≠ 2) (A B D : ℂ) {i : ZMod p} (hi : i ≠ 0) :
    ∑ k : ZMod p, star ((A + B * ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) + D * (if (k - i) = 0 then (1 : ℂ) else 0))) * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0)) =
      p * (star A * A) + star A * D + star D * A - star B * B +
        star B * D * ((quadraticChar (ZMod p) (-i) : ℤ) : ℂ) + star D * B * ((quadraticChar (ZMod p) i : ℤ) : ℂ) := by
  have h : ∀ k : ZMod p, star ((A + B * ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) + D * (if (k - i) = 0 then (1 : ℂ) else 0))) * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0)) =
      star A * A + star A * B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + star A * D * (if k = 0 then (1 : ℂ) else 0) + star B * A * ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) +
      star B * B * (((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ)) + star B * D * (((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) * (if k = 0 then (1 : ℂ) else 0)) +
      star D * A * (if (k - i) = 0 then (1 : ℂ) else 0) + star D * B * ((if (k - i) = 0 then (1 : ℂ) else 0) * ((quadraticChar (ZMod p) k : ℤ) : ℂ)) +
      star D * D * ((if (k - i) = 0 then (1 : ℂ) else 0) * (if k = 0 then (1 : ℂ) else 0)) := by
    intro k
    simp only [star_add, star_mul', χc_star, δ_star]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_δ, sum_δ_shift, sum_χ_δ, sum_δ_χ,
    sum_δ_δ hi, jac hp hi, χc_sum hp, χc_shift_sum hp, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  ring

lemma sum_χ_sq : ∑ k : ZMod p, ((quadraticChar (ZMod p) k : ℤ) : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ) = (p : ℂ) - 1 := by
  have : ∀ k : ZMod p, ((quadraticChar (ZMod p) k : ℤ) : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ) = 1 - (if k = 0 then (1 : ℂ) else 0) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [χc_zero]
    · rw [χc_sq hk]; simp [hk]
  simp only [this, Finset.sum_sub_distrib, sum_δ, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]

lemma w_norm (hp : p ≠ 2) (A B D : ℂ)
    (hw0 : star (A + D) * (A + D) = 1) (hw1 : star (A + B) * (A + B) = 1)
    (hw2 : star (A - B) * (A - B) = 1) (k : ZMod p) :
    star ((A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0))) * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0)) = 1 := by
  by_cases hk : k = 0
  · subst hk; rw [χc_zero]; simpa using hw0
  · rcases quadraticChar_dichotomy hk with h | h
    · have : ((quadraticChar (ZMod p) k : ℤ) : ℂ) = 1 := by simp [h]
      rw [this]; simpa [hk] using hw1
    · have : ((quadraticChar (ZMod p) k : ℤ) : ℂ) = -1 := by simp [h]
      rw [this]; simpa [hk, sub_eq_add_neg] using hw2

theorem conf_generic (hp : p ≠ 2) (s A B D : ℂ) (c : ℂ)
    (hw0 : star (A + D) * (A + D) = 1) (hw1 : star (A + B) * (A + B) = 1)
    (hw2 : star (A - B) * (A - B) = 1) (hc : star c = c)
    (h0 : s ^ 2 * ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) * ((p : ℂ) - 1) + c ^ 2 * p = 1)
    (hne : ∀ i : ZMod p, i ≠ 0 → s ^ 2 * ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) * (-1) + c ^ 2 *
      (p * (star A * A) + star A * D + star D * A - star B * B +
        star B * D * ((quadraticChar (ZMod p) (-i) : ℤ) : ℂ) + star D * B * ((quadraticChar (ZMod p) i : ℤ) : ℂ)) = 0) :
    (circulant (fun k => s * ((quadraticChar (ZMod p) k : ℤ) : ℂ))).mulVec (fun k => s * ((quadraticChar (ZMod p) k : ℤ) : ℂ)) +
      (circulant (fun j => star (c * (A + B * ((quadraticChar (ZMod p) (-j) : ℤ) : ℂ) + D * (if (-j) = 0 then (1 : ℂ) else 0))))).mulVec (fun k => c * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0))) =
      Pi.single 0 1 := by
  funext i
  simp only [Pi.add_apply, mulVec, dotProduct, circulant_apply, neg_sub]
  have t1 : ∑ k : ZMod p, s * ((quadraticChar (ZMod p) (i - k) : ℤ) : ℂ) * (s * ((quadraticChar (ZMod p) k : ℤ) : ℂ)) =
      s ^ 2 * ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) * ∑ k : ZMod p, ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : i - k = (-1) * (k - i) := by ring
    rw [this, χc_mul]; ring
  have t2 : ∑ k : ZMod p, star (c * (A + B * ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) + D * (if (k - i) = 0 then (1 : ℂ) else 0))) * (c * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0))) =
      c ^ 2 * ∑ k : ZMod p, star ((A + B * ((quadraticChar (ZMod p) (k - i) : ℤ) : ℂ) + D * (if (k - i) = 0 then (1 : ℂ) else 0))) * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', hc]; ring
  rw [t1, t2]
  by_cases hi : i = 0
  · subst hi
    simp only [sub_zero, sum_χ_sq, w_norm hp A B D hw0 hw1 hw2, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Pi.single_eq_same]
    exact h0
  · rw [jac hp hi, autocorr hp A B D hi, Pi.single_eq_of_ne hi]
    exact hne i hi

lemma χc_neg_one (hp : p ≠ 2) : ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = ((ZMod.χ₄ p : ℤ) : ℂ) := by
  classical
  have := quadraticChar_neg_one (F := ZMod p) (ringChar_ne hp)
  rw [ZMod.card] at this
  rw [this]

lemma χc_norm {j : ZMod p} (hj : j ≠ 0) : ‖((quadraticChar (ZMod p) j : ℤ) : ℂ)‖ = 1 := by
  rcases quadraticChar_dichotomy hj with h | h <;> simp [h]

lemma norm_of_star {u : ℂ} (h : star u * u = 1) : ‖u‖ = 1 := by
  have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast; rw [RCLike.star_def, Complex.conj_mul']
  have h3 : ‖u‖ ^ 2 = 1 := by exact_mod_cast h2
  have := norm_nonneg u
  nlinarith

/-- The `2`-circulant conference system for an odd prime `p` with `p % 4 = 3`. -/
theorem conf_three (hp : p ≠ 2) (h3 : p % 4 = 3) :
    ∃ (a b : ZMod p → ℂ) (c : ℝ),
      (∀ j, star (a (-j)) = a j) ∧ a 0 = 0 ∧
      (∀ j, j ≠ 0 → ‖a j‖ = c) ∧ (∀ j, ‖b j‖ = c) ∧
      (circulant a).mulVec a + (circulant (fun j ↦ star (b (-j)))).mulVec b = Pi.single 0 1 := by
  have hm1 : ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = -1 := by
    rw [χc_neg_one hp, ZMod.χ₄_nat_three_mod_four h3]; simp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set c : ℝ := (Real.sqrt (2 * p - 1))⁻¹ with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc2 : (c : ℂ) ^ 2 * (2 * p - 1) = 1 := by
    have hpos : (0 : ℝ) < 2 * p - 1 := by linarith
    have : c ^ 2 * (2 * p - 1) = 1 := by
      rw [hcdef, inv_pow, Real.sq_sqrt hpos.le]; field_simp
    exact_mod_cast this
  set x : ℝ := (3 - p) / (p + 1) with hxdef
  have hxp : ((p : ℝ) + 1) * x = 3 - p := by rw [hxdef]; field_simp
  have hx1 : x ^ 2 ≤ 1 := by
    have h1 : -1 ≤ x := by rw [hxdef, le_div_iff₀ (by linarith)]; linarith
    have h2 : x ≤ 1 := by rw [hxdef, div_le_iff₀ (by linarith)]; linarith
    nlinarith
  set z : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩ with hzdef
  have hz : star z * z = 1 := by
    apply Complex.ext <;>
      simp [hzdef, Complex.mul_re, Complex.mul_im, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - x ^ 2)]
    · nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - x ^ 2)]
    · ring
  have hzx : z + star z = 2 * x := by
    apply Complex.ext <;> simp [hzdef] ; ring
  have hxpC : ((p : ℂ) + 1) * x = 3 - p := by exact_mod_cast hxp
  let A : ℂ := (1 + z) / 2
  let D : ℂ := (1 - z) / 2
  let B : ℂ := -D
  have hw0 : star (A + D) * (A + D) = 1 := by
    have : A + D = 1 := by simp only [A, D]; ring
    rw [this]; simp
  have hw1 : star (A + B) * (A + B) = 1 := by
    have : A + B = z := by simp only [A, B, D]; ring
    rw [this, hz]
  have hw2 : star (A - B) * (A - B) = 1 := by
    have : A - B = 1 := by simp only [A, B, D]; ring
    rw [this]; simp
  have hcs : star (c : ℂ) = c := by simp
  refine ⟨fun k => (Complex.I * c) * ((quadraticChar (ZMod p) k : ℤ) : ℂ), fun k => (c : ℂ) * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0)), c,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    show star (Complex.I * c * ((quadraticChar (ZMod p) (-j) : ℤ) : ℂ)) = Complex.I * c * ((quadraticChar (ZMod p) j : ℤ) : ℂ)
    rw [neg_eq_neg_one_mul, χc_mul, hm1, star_mul', star_mul', star_mul', χc_star, hcs,
      star_neg, star_one]
    have hsI : star Complex.I = -Complex.I := by simp
    rw [hsI]
    ring
  · simp [χc_zero]
  · intro j hj
    rw [norm_mul, norm_mul, χc_norm hj, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc0]; ring
  · intro j
    rw [norm_mul, norm_of_star (w_norm hp A B D hw0 hw1 hw2 j), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc0, mul_one]
  · apply conf_generic hp _ A B D c hw0 hw1 hw2 hcs
    · rw [hm1]
      linear_combination hc2 - (c : ℂ) ^ 2 * ((p : ℂ) - 1) * Complex.I_sq
    · intro i hi
      rw [neg_eq_neg_one_mul i, χc_mul, hm1]
      have hZ : star z = 2 * x - z := by linear_combination hzx
      simp only [A, B, D, star_div₀, star_add, star_sub, star_neg, star_one, hZ]
      simp only [hZ] at hz
      have h2 : star (2 : ℂ) = 2 := by simp
      rw [h2]
      linear_combination (c : ℂ) ^ 2 * ((p - 3) / 4 * hz + 1 / 2 * hxpC) + (c : ℂ) ^ 2 * Complex.I_sq

/-- The `2`-circulant conference system for a prime `p` with `p % 4 = 1`. -/
theorem conf_one (hp : p ≠ 2) (h1 : p % 4 = 1) :
    ∃ (a b : ZMod p → ℂ) (c : ℝ),
      (∀ j, star (a (-j)) = a j) ∧ a 0 = 0 ∧
      (∀ j, j ≠ 0 → ‖a j‖ = c) ∧ (∀ j, ‖b j‖ = c) ∧
      (circulant a).mulVec a + (circulant (fun j ↦ star (b (-j)))).mulVec b = Pi.single 0 1 := by
  have hm1 : ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = 1 := by
    rw [χc_neg_one hp, ZMod.χ₄_nat_one_mod_four h1]; simp
  have hp5 : (5 : ℝ) ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have : 5 ≤ p := by omega
    exact_mod_cast this
  set c : ℝ := (Real.sqrt (2 * p - 1))⁻¹ with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc2 : (c : ℂ) ^ 2 * (2 * p - 1) = 1 := by
    have hpos : (0 : ℝ) < 2 * p - 1 := by linarith
    have : c ^ 2 * (2 * p - 1) = 1 := by
      rw [hcdef, inv_pow, Real.sq_sqrt hpos.le]; field_simp
    exact_mod_cast this
  set r : ℝ := Real.sqrt (2 * p - 1) with hrdef
  have hr2 : r ^ 2 = 2 * p - 1 := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set t : ℝ := (-1 + r) / (p - 1) with htdef
  have hpm : (0 : ℝ) < p - 1 := by linarith
  have ht : ((p : ℝ) - 1) * t ^ 2 + 2 * t - 2 = 0 := by
    rw [htdef]; field_simp; linear_combination hr2
  have ht1 : t ^ 2 ≤ 1 := by
    have hr1 : 1 ≤ r := by nlinarith
    have hrp : r ≤ p := by nlinarith
    have h0 : 0 ≤ t := by rw [htdef]; apply div_nonneg <;> linarith
    have h1' : t ≤ 1 := by rw [htdef, div_le_iff₀ hpm]; linarith
    nlinarith
  set u : ℝ := Real.sqrt (1 - t ^ 2) with hudef
  have hu : u ^ 2 + t ^ 2 = 1 := by
    rw [hudef, Real.sq_sqrt (by linarith)]; ring
  have htC : ((p : ℂ) - 1) * (t : ℂ) ^ 2 + 2 * t - 2 = 0 := by exact_mod_cast ht
  have huC : (u : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hu
  let A : ℂ := t
  let B : ℂ := Complex.I * u
  let D : ℂ := 1 - t
  have hst : star (t : ℂ) = t := by simp
  have hsu : star (u : ℂ) = u := by simp
  have hsI : star Complex.I = -Complex.I := by simp
  have hw0 : star (A + D) * (A + D) = 1 := by
    have : A + D = 1 := by simp only [A, D]; ring
    rw [this]; simp
  have hw1 : star (A + B) * (A + B) = 1 := by
    simp only [A, B, star_add, star_mul', hst, hsu, hsI]
    linear_combination huC - (u : ℂ) ^ 2 * Complex.I_sq
  have hw2 : star (A - B) * (A - B) = 1 := by
    simp only [A, B, star_sub, star_mul', hst, hsu, hsI]
    linear_combination huC - (u : ℂ) ^ 2 * Complex.I_sq
  have hcs : star (c : ℂ) = c := by simp
  refine ⟨fun k => (c : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ), fun k => (c : ℂ) * (A + B * ((quadraticChar (ZMod p) k : ℤ) : ℂ) + D * (if k = 0 then (1 : ℂ) else 0)), c,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    show star ((c : ℂ) * ((quadraticChar (ZMod p) (-j) : ℤ) : ℂ)) = (c : ℂ) * ((quadraticChar (ZMod p) j : ℤ) : ℂ)
    rw [neg_eq_neg_one_mul, χc_mul, hm1, one_mul, star_mul', χc_star, hcs]
  · simp [χc_zero]
  · intro j hj
    rw [norm_mul, χc_norm hj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, mul_one]
  · intro j
    rw [norm_mul, norm_of_star (w_norm hp A B D hw0 hw1 hw2 j), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc0, mul_one]
  · apply conf_generic hp _ A B D c hw0 hw1 hw2 hcs
    · rw [hm1]
      linear_combination hc2
    · intro i hi
      rw [neg_eq_neg_one_mul i, χc_mul, hm1, one_mul]
      simp only [A, B, D, star_sub, star_one, star_mul', hst, hsu, hsI]
      linear_combination (c : ℂ) ^ 2 * htC - (c : ℂ) ^ 2 * huC + (c : ℂ) ^ 2 * (u : ℂ) ^ 2 * Complex.I_sq


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8c54f13ed2e2d47430b6ee2940f9b766ae1cdb5/reductions/arxiv-2410.17379.R1.lean
-- (the conversion `from_correlations` from conference sequences to a 2-circulant ETF is copied from R1)
set_option maxHeartbeats 2400000 in
theorem etf_odd_prime (p : ℕ) [hpp : Fact p.Prime] (hp : p ≠ 2) :
    ∃ v : Fin 2 → Fin p → ℂ, IsETF (twoCirc v) := by
  classical
  let conv {d : ℕ} [NeZero d] (a b : (ZMod d → ℂ)) := (circulant a).mulVec b
  let rev {d : ℕ} [NeZero d] (a : (ZMod d → ℂ)) : (ZMod d → ℂ) := fun j ↦ star (a (-j))
  let impulse (d : ℕ) [NeZero d] : (ZMod d → ℂ) := Pi.single 0 1
  have fourier_conv {d : ℕ} [NeZero d] (a b : (ZMod d → ℂ)) (k : ZMod d) :
      ZMod.dft (conv a b) k = ZMod.dft a k * ZMod.dft b k := by
    classical
    simp only [ZMod.dft_apply, conv, mulVec, dotProduct, circulant_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun i ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [show -(i * k) = -((i-x)*k) + -(x*k) by ring, AddChar.map_add_eq_mul]
    ring
  have fourier_rev {d : ℕ} [NeZero d] (a : (ZMod d → ℂ)) (k : ZMod d) :
      ZMod.dft (rev a) k = star (ZMod.dft a k) := by
    classical
    simp only [ZMod.dft_apply, rev, smul_eq_mul, star_sum, star_mul']
    apply Fintype.sum_equiv (Equiv.neg _) _ _
    intro i
    simp only [Equiv.neg_apply, neg_mul, neg_neg, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    congr 1
    exact Circle.coe_inv_eq_conj _
  have fourier_impulse {d : ℕ} [NeZero d] (k : ZMod d) : ZMod.dft (impulse d) k = 1 := by
    classical
    simp [ZMod.dft_apply, impulse, Pi.single_apply]
  have rank_one_factor (r s : ℝ) (b : ℂ) (hr : 0 ≤ r) (hs : 0 ≤ s)
      (h : star b * b = (r : ℂ) * (s : ℂ)) :
      ∃ x y : ℂ, star x * x = r ∧ star y * y = s ∧ star x * y = b := by
    have sqrt_cast {t : ℝ} (ht : 0 ≤ t) :
        (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = t := by
      exact_mod_cast Real.mul_self_sqrt ht
    by_cases hz : r = 0
    · subst r
      have hb : b = 0 := by
        rcases mul_eq_zero.mp (by simpa using h : star b * b = 0) with hb | hb
        · simpa using hb
        · exact hb
      refine ⟨0, Real.sqrt s, ?_, ?_, ?_⟩ <;> simp [sqrt_cast hs, hb]
    · have hne : (Real.sqrt r : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne hr (Ne.symm hz))).ne'
      refine ⟨Real.sqrt r, b / (Real.sqrt r : ℂ), ?_, ?_, ?_⟩
      · simpa using sqrt_cast hr
      · rw [star_div₀, RCLike.star_def]
        simp only [Complex.conj_ofReal, div_mul_div_comm]
        apply (div_eq_iff (mul_ne_zero hne hne)).2
        rw [sqrt_cast hr, mul_comm (s : ℂ)]
        exact h
      · simp only [RCLike.star_def, Complex.conj_ofReal]; field_simp
  have fourier_factor {d : ℕ} [NeZero d] (a b : (ZMod d → ℂ)) (ha : rev a = a)
      (hab : conv a a + conv (rev b) b = impulse d) :
      ∃ x y : (ZMod d → ℂ), conv (rev x) x = impulse d + a ∧
        conv (rev y) y = impulse d - a ∧ conv (rev x) y = b := by
    classical
    have localFactor (k : ZMod d) :
        ∃ x y : ℂ, star x * x = 1 + ZMod.dft a k ∧
          star y * y = 1 - ZMod.dft a k ∧ star x * y = ZMod.dft b k := by
      have hreal : star (ZMod.dft a k) = ZMod.dft a k := by rw [← fourier_rev, ha]
      have hf := congrFun (congrArg (fun f : (ZMod d → ℂ) ↦ ZMod.dft f) hab) k
      simp only [map_add, Pi.add_apply, fourier_conv, fourier_rev, fourier_impulse] at hf
      let r := (ZMod.dft a k).re
      have hr : (r : ℂ) = ZMod.dft a k := by
        apply Complex.ext
        · rfl
        · have hi := congrArg Complex.im hreal
          simp [RCLike.star_def] at hi
          simp only [Complex.ofReal_im]; linarith
      have hsum : r*r + ‖ZMod.dft b k‖^2 = 1 := by
        rw [← hr, RCLike.star_def, Complex.conj_mul'] at hf
        exact_mod_cast hf
      have hc : star (ZMod.dft b k) * ZMod.dft b k = ((1+r : ℝ) : ℂ) * ((1-r : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul']
        norm_cast
        nlinarith
      have h₁ : 0 ≤ 1+r := by nlinarith [sq_nonneg (r+1), sq_nonneg ‖ZMod.dft b k‖]
      have h₂ : 0 ≤ 1-r := by nlinarith [sq_nonneg (r-1), sq_nonneg ‖ZMod.dft b k‖]
      simpa [← hr] using rank_one_factor (1+r) (1-r) (ZMod.dft b k) h₁ h₂ hc
    choose u v hu hv huv using localFactor
    refine ⟨ZMod.dft.symm u, ZMod.dft.symm v, ?_, ?_, ?_⟩
    all_goals
      apply ZMod.dft.injective
      funext k
      simp only [fourier_conv, fourier_rev, LinearEquiv.apply_symm_apply, map_add,
        map_sub, Pi.add_apply, Pi.sub_apply, fourier_impulse]
    · exact hu k
    · exact hv k
    · exact huv k
  have from_correlations (n : ℕ) (a b : (ZMod (n+1) → ℂ)) (c : ℝ) (ha : rev a = a)
      (h0 : a 0 = 0) (hA : ∀ j, j ≠ 0 → ‖a j‖ = c) (hB : ∀ j, ‖b j‖ = c)
      (hab : conv a a + conv (rev b) b = impulse (n+1)) :
      ∃ v : Fin 2 → Fin (n+1) → ℂ, IsETF (twoCirc v) := by
    classical
    obtain ⟨x, y, hx, hy, hb⟩ := fourier_factor a b ha hab
    let X := circulant x
    let Y := circulant y
    have gram {u v : (ZMod (n+1) → ℂ)} : (circulant u)ᴴ * circulant v = circulant (conv (rev u) v) := by
      rw [conjTranspose_circulant, circulant_mul]
      rfl
    have xx : Xᴴ * X = 1 + circulant a := by
      change (circulant x)ᴴ * circulant x = _
      rw [gram, hx, circulant_add]
      simp [impulse]
    have yy : Yᴴ * Y = 1 - circulant a := by
      change (circulant y)ᴴ * circulant y = _
      rw [gram, hy, circulant_sub]
      simp [impulse]
    have xy : Xᴴ * Y = circulant b := by
      change (circulant x)ᴴ * circulant y = _
      rw [gram, hb]
    have yx : Yᴴ * X = (circulant b)ᴴ := by
      rw [← xy, conjTranspose_mul, conjTranspose_conjTranspose]
    let v : Fin 2 → Fin (n+1) → ℂ := ![x, y]
    have v0 : ∀ i j : Fin (n+1), twoCirc v i (0,j) = X i j := fun _ _ ↦ rfl
    have v1 : ∀ i j : Fin (n+1), twoCirc v i (1,j) = Y i j := fun _ _ ↦ rfl
    have norm_column {M : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ} (j : ZMod (n+1))
        (hj : (Mᴴ * M) j j = 1) : ∑ i, ‖M i j‖^2 = 1 := by
      have h : (↑(∑ i, ‖M i j‖^2 : ℝ) : ℂ) = 1 := by
        push_cast
        simpa only [mul_apply, conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] using hj
      exact_mod_cast h
    have diagX (j : ZMod (n+1)) : ∑ i, ‖X i j‖^2 = 1 := by
      apply norm_column
      rw [xx]
      simp [Matrix.add_apply, h0]
    have diagY (j : ZMod (n+1)) : ∑ i, ‖Y i j‖^2 = 1 := by
      apply norm_column
      rw [yy]
      simp [Matrix.sub_apply, h0]
    have offX (j l : ZMod (n+1)) (hne : j ≠ l) : ‖(Xᴴ * X) j l‖ = c := by
      rw [xx]
      simpa [Matrix.add_apply, Matrix.one_apply, hne] using hA (j-l) (sub_ne_zero.mpr hne)
    have offY (j l : ZMod (n+1)) (hne : j ≠ l) : ‖(Yᴴ * Y) j l‖ = c := by
      rw [yy]
      simpa [Matrix.sub_apply, Matrix.one_apply, hne] using hA (j-l) (sub_ne_zero.mpr hne)
    have crossX (j l : ZMod (n+1)) : ‖(Xᴴ * Y) j l‖ = c := by rw [xy]; exact hB _
    have crossY (j l : ZMod (n+1)) : ‖(Yᴴ * X) j l‖ = c := by
      rw [yx, Matrix.conjTranspose_apply]
      simpa using hB (l-j)
    refine ⟨v, ?_, ⟨c, ?_⟩, ⟨(2 : ℂ), ?_⟩⟩
    · rintro ⟨i,j⟩
      fin_cases i
      · exact diagX j
      · exact diagY j
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      fin_cases i <;> fin_cases k
      · have hne : j ≠ l := by rintro rfl; exact h rfl
        exact offX j l hne
      · exact crossX j l
      · exact crossY j l
      · have hne : j ≠ l := by rintro rfl; exact h rfl
        exact offY j l hne
    · have normal (u : (ZMod (n+1) → ℂ)) : circulant u * (circulant u)ᴴ = (circulant u)ᴴ * circulant u := by
        rw [conjTranspose_circulant, circulant_mul_comm]
      have ht : X * Xᴴ + Y * Yᴴ = 2 • (1 : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ) := by
        change circulant x * _ + circulant y * _ = _
        rw [normal, normal]
        change Xᴴ * X + Yᴴ * Y = _
        rw [xx, yy, two_smul]
        abel
      have entry (i j : ZMod (n+1)) :
          (∑ k, X i k * star (X j k)) + (∑ k, Y i k * star (Y j k)) =
          (1 : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ) i j + (1 : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ) i j := by
        have he := congrArg (fun M : Matrix (ZMod (n+1)) (ZMod (n+1)) ℂ ↦ M i j) ht
        simpa only [two_smul, Matrix.add_apply, mul_apply, conjTranspose_apply] using he
      ext i j
      simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        v0, v1, Matrix.smul_apply, smul_eq_mul, two_mul]
      exact entry i j

  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.out.odd_of_ne_two hp)
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hpp.out.pos; omega⟩
  rcases hmod with h | h
  · obtain ⟨a, b, c, hs, h0, hA, hB, hab⟩ := conf_one hp h
    exact from_correlations n a b c (funext hs) h0 hA hB hab
  · obtain ⟨a, b, c, hs, h0, hA, hB, hab⟩ := conf_three hp h
    exact from_correlations n a b c (funext hs) h0 hA hB hab


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_17379.main := by
  intro h1 h2 d hd
  by_cases hpr : d.Prime ∧ d ≠ 2
  · haveI : Fact d.Prime := ⟨hpr.1⟩
    exact etf_odd_prime d hpr.2
  · by_cases hs : d ≤ 165
    · exact h1 d hd hs (by tauto)
    · refine h2 d (by omega) ?_
      intro hp
      have : d = 2 := by tauto
      omega

end OMA.R_arxiv_2410_17379_R2
