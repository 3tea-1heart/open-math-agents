import OMAReductions.R_mo_48669_c2_R1

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Authors: Jason Hickey, Claude
Released under the Apache License 2.0 as described in the repository LICENSE.
选自 https://github.com/jyh/salt/tree/eb3349e44a748f605c99826d5140cfdf061c75e8
按引理依赖裁剪和重组，调整了证明及其接口，以适配 Lean 4.33.1。
-/


-- Salt.LS.PsiDefs
section
namespace Salt.LS
open ArithmeticFunction
noncomputable def psiChi {q : ℕ} (x : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x, (vonMangoldt n : ℂ) * χ (n : ZMod q)
noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), vonMangoldt n
noncomputable def psiTot (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, vonMangoldt n
end Salt.LS
end

-- Salt.LS.Defs
section
namespace Salt.LS
open scoped BigOperators
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
noncomputable def expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * e (n * α)
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
@[simp] lemma e_zero : e 0 = 1 := by
  unfold e; simp
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring
@[simp] lemma e_one : e 1 = 1 := by
  have : e 1 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]
lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  rw [e_add, e_one, mul_one]
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
lemma continuous_e : Continuous e := by
  unfold e; fun_prop
lemma continuous_expSum (N : ℕ) (a : ℕ → ℂ) : Continuous (expSum N a) := by
  unfold expSum
  apply continuous_finsetSum
  intro n _
  unfold e
  fun_prop
end Salt.LS
end

-- Salt.LS.GaussSum
section
namespace Salt.LS
open scoped BigOperators
open AddChar DirichletCharacter ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
theorem gaussSum_normSq_of_primitive (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod q) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (q : ℝ) := by
  have hR : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]; exact Nat.pos_of_ne_zero (NeZero.ne q)
  have hψconj : ∀ x : ZMod q, conj (ψ x) = ψ (-x) := fun x => by
    rw [AddChar.starComp_apply hR, AddChar.inv_apply]
  have hconj : ∀ n : ZMod q, conj (χ n) = χ⁻¹ n := fun n => by
    rw [starRingEnd_apply, MulChar.star_apply']
  have hnn : ∀ n : ZMod q, χ⁻¹ n * conj (χ⁻¹ n) = χ n * conj (χ n) := fun n => by
    rw [← hconj n, Complex.conj_conj]; ring
  have hG : ∀ n : ZMod q, gaussSum χ (ψ.mulShift n) = χ⁻¹ n * gaussSum χ ψ :=
    fun n => gaussSum_mulShift_of_isPrimitive ψ hχ n
  have hexp : ∀ n : ZMod q,
      gaussSum χ (ψ.mulShift n) = ∑ a : ZMod q, χ a * ψ (n * a) := fun _ => rfl
  have Gn_conj : ∀ n : ZMod q,
      gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
        = ∑ a : ZMod q, ∑ b : ZMod q, χ a * conj (χ b) * ψ (n * (a - b)) := by
    intro n
    rw [hexp n, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul (starRingEnd ℂ), hψconj (n * b)]
    have hcomb : ψ (n * a) * ψ (-(n * b)) = ψ (n * (a - b)) := by
      rw [← AddChar.map_add_eq_mul, show n * a + -(n * b) = n * (a - b) from by ring]
    calc χ a * ψ (n * a) * (conj (χ b) * ψ (-(n * b)))
        = χ a * conj (χ b) * (ψ (n * a) * ψ (-(n * b))) := by ring
      _ = χ a * conj (χ b) * ψ (n * (a - b)) := by rw [hcomb]
  have hI : ∑ n : ZMod q, gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
      = (q : ℂ) * ∑ a : ZMod q, χ a * conj (χ a) := by
    simp_rw [Gn_conj]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hstep : ∀ b : ZMod q,
        ∑ n : ZMod q, χ a * conj (χ b) * ψ (n * (a - b))
          = χ a * conj (χ b) * (if a = b then (q : ℂ) else 0) := fun b => by
      rw [← Finset.mul_sum, AddChar.sum_mulShift (a - b) hψ, ZMod.card]
      congr 1
      simp only [Nat.cast_ite, Nat.cast_zero, sub_eq_zero]
    simp_rw [hstep, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ a (fun b => χ a * conj (χ b) * (q : ℂ))]
    rw [if_pos (Finset.mem_univ a)]
    ring
  have hII : ∑ n : ZMod q, gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
      = (∑ a : ZMod q, χ a * conj (χ a)) * (gaussSum χ ψ * conj (gaussSum χ ψ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hG n, map_mul, ← hnn n]
    ring
  have key : (∑ a : ZMod q, χ a * conj (χ a)) * (gaussSum χ ψ * conj (gaussSum χ ψ))
      = (q : ℂ) * ∑ a : ZMod q, χ a * conj (χ a) := by rw [← hII, hI]
  have hSumCast : (∑ a : ZMod q, χ a * conj (χ a))
      = ((∑ a : ZMod q, ‖χ a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_conj']; norm_cast
  have hτ : gaussSum χ ψ * conj (gaussSum χ ψ) = ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; norm_cast
  rw [hSumCast, hτ] at key
  have keyR : (∑ a : ZMod q, ‖χ a‖ ^ 2) * ‖gaussSum χ ψ‖ ^ 2
      = (q : ℝ) * ∑ a : ZMod q, ‖χ a‖ ^ 2 := by exact_mod_cast key
  have hS : (∑ a : ZMod q, ‖χ a‖ ^ 2) ≠ 0 := by
    have hpos : 0 < ∑ a : ZMod q, ‖χ a‖ ^ 2 := by
      apply Finset.sum_pos'
      · intro a _; positivity
      · refine ⟨1, Finset.mem_univ 1, ?_⟩
        rw [MulChar.map_one, norm_one]; norm_num
    exact ne_of_gt hpos
  have hcancel : (∑ a : ZMod q, ‖χ a‖ ^ 2) * ‖gaussSum χ ψ‖ ^ 2
      = (∑ a : ZMod q, ‖χ a‖ ^ 2) * (q : ℝ) := by rw [keyR]; ring
  exact mul_left_cancel₀ hS hcancel
theorem gaussSum_normSq (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)‖ ^ 2 = (q : ℝ) :=
  gaussSum_normSq_of_primitive χ hχ (ZMod.isPrimitive_stdAddChar q)
theorem gaussSum_ne_zero (hχ : χ.IsPrimitive) :
    gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 0 := by
  have hnorm := gaussSum_normSq χ hχ
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  intro h
  rw [h, norm_zero] at hnorm
  have hq0 : (q : ℝ) = 0 := by rw [← hnorm]; norm_num
  linarith
omit [NeZero q] in
theorem isPrimitive_inv (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  have h : χ⁻¹.conductor = q := by rw [DirichletCharacter.conductor_inv]; exact hχ
  exact h
theorem dirichlet_inversion (hχ : χ.IsPrimitive) (n : ZMod q) :
    ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a)
      = χ n * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  calc ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a)
      = gaussSum χ⁻¹ ((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift n) := by
        simp only [gaussSum, AddChar.mulShift_apply]
    _ = χ n * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
        rw [gaussSum_mulShift_of_isPrimitive _ hχ', inv_inv]
theorem dirichlet_inversion' (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n = (gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ))⁻¹
        * ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a) := by
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  rw [dirichlet_inversion χ hχ n, mul_comm (χ n),
    ← mul_assoc, inv_mul_cancel₀ (gaussSum_ne_zero χ⁻¹ hχ'), one_mul]
theorem stdAddChar_eq_e (a : ZMod q) :
    (ZMod.stdAddChar a : ℂ) = e ((a.val : ℝ) / q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
  unfold e
  congr 1
  push_cast
  ring
end Salt.LS
end

-- Salt.LS.Dist
section
namespace Salt.LS
noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|
@[simp]
theorem dist₁_self (x : ℝ) : dist₁ x x = 0 := by simp [dist₁]
theorem dist₁_nonneg (x y : ℝ) : 0 ≤ dist₁ x y := abs_nonneg _
theorem dist₁_le_half (x y : ℝ) : dist₁ x y ≤ 1 / 2 := abs_sub_round (x - y)
theorem dist₁_le_abs (x y : ℝ) : dist₁ x y ≤ |x - y| := by
  unfold dist₁
  simpa using round_le (x - y) 0
theorem dist₁_comm (x y : ℝ) : dist₁ x y = dist₁ y x := by
  have h1 : dist₁ x y ≤ dist₁ y x := by
    have := round_le (x - y) (-round (y - x))
    have he : x - y - ((-round (y - x) : ℤ) : ℝ) = -(y - x - round (y - x)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  have h2 : dist₁ y x ≤ dist₁ x y := by
    have := round_le (y - x) (-round (x - y))
    have he : y - x - ((-round (x - y) : ℤ) : ℝ) = -(x - y - round (x - y)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  exact le_antisymm h1 h2
theorem dist₁_add_int_left (x y : ℝ) (n : ℤ) : dist₁ (x + n) y = dist₁ x y := by
  unfold dist₁
  have hxy : x + (n : ℝ) - y = (x - y) + (n : ℝ) := by ring
  rw [hxy, round_add_intCast]
  congr 1
  push_cast
  ring
theorem dist₁_add_int_right (x y : ℝ) (n : ℤ) : dist₁ x (y + n) = dist₁ x y := by
  rw [dist₁_comm x (y + n), dist₁_add_int_left y x n, dist₁_comm]
theorem dist₁_triangle (x y z : ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  have h1 : |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
    round_le (x - z) (round (x - y) + round (y - z))
  have h2 : x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)
      = (x - y - round (x - y)) + (y - z - round (y - z)) := by push_cast; ring
  calc |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| := h1
    _ = |(x - y - round (x - y)) + (y - z - round (y - z))| := by rw [h2]
    _ ≤ |x - y - round (x - y)| + |y - z - round (y - z)| := abs_add_le _ _
theorem dist₁_eq_zero_iff (x y : ℝ) : dist₁ x y = 0 ↔ ∃ n : ℤ, x - y = n := by
  unfold dist₁
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round (x - y), h⟩
  · rintro ⟨n, hn⟩
    rw [hn, round_intCast]
end Salt.LS
end

-- Salt.BV.PolyaVinogradov
section
namespace Salt.BV
open scoped BigOperators
open Salt.LS
lemma chord (θ : ℝ) : 4 * dist₁ θ 0 ≤ ‖e θ - 1‖ := by
  have hdd : dist₁ θ 0 = |θ - (round θ : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  have hnorm : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have he : e θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
      unfold e; congr 1; push_cast; ring
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
        show (2 * Real.pi * θ) / 2 = Real.pi * θ from by ring,
        Real.norm_eq_abs, abs_mul, abs_two]
  have hsin_eq :
      |Real.sin (Real.pi * (θ - (round θ : ℝ)))| = |Real.sin (Real.pi * θ)| := by
    rw [show Real.pi * (θ - (round θ : ℝ)) = Real.pi * θ - (round θ : ℝ) * Real.pi from by ring,
        Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  have hsin : 2 * dist₁ θ 0 ≤ |Real.sin (Real.pi * θ)| := by
    rw [hdd, ← hsin_eq]
    have hle : |Real.pi * (θ - (round θ : ℝ))| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hh : |θ - (round θ : ℝ)| ≤ 1 / 2 := by rw [← hdd]; exact dist₁_le_half θ 0
      nlinarith [Real.pi_pos, hh]
    have hj := Real.mul_abs_le_abs_sin hle
    have hcompute :
        2 / Real.pi * |Real.pi * (θ - (round θ : ℝ))| = 2 * |θ - (round θ : ℝ)| := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp
    rw [hcompute] at hj
    exact hj
  rw [hnorm]; linarith [hsin]
lemma geom_e_bound (θ : ℝ) (t : ℕ) (hd : 0 < dist₁ θ 0) :
    ‖∑ m ∈ Finset.range t, (e θ) ^ m‖ ≤ 1 / (2 * dist₁ θ 0) := by
  have hchord : 4 * dist₁ θ 0 ≤ ‖e θ - 1‖ := chord θ
  have hpos : 0 < ‖e θ - 1‖ := lt_of_lt_of_le (by linarith) hchord
  have hzne : e θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hnum : ‖(e θ) ^ t - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ t - 1‖ ≤ ‖(e θ) ^ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hdpos2 : (0 : ℝ) < 2 * dist₁ θ 0 := by linarith
  rw [geom_sum_eq hzne t, norm_div, div_le_iff₀ hpos]
  calc ‖(e θ) ^ t - 1‖ ≤ 2 := hnum
    _ = 1 / (2 * dist₁ θ 0) * (4 * dist₁ θ 0) := by
        rw [eq_comm, div_mul_eq_mul_div, one_mul, div_eq_iff hdpos2.ne']; ring
    _ ≤ 1 / (2 * dist₁ θ 0) * ‖e θ - 1‖ := by
        apply mul_le_mul_of_nonneg_left hchord
        exact le_of_lt (one_div_pos.mpr hdpos2)
lemma dist_lb (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hf0 : (0 : ℝ) < f := by linarith
  have hfne : (f : ℝ) ≠ 0 := hf0.ne'
  have hkfpos : (0 : ℝ) < (k : ℝ) / (f : ℝ) := div_pos hkR hf0
  have key : ∀ n : ℤ,
      (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ |(k : ℝ) / (f : ℝ) - (n : ℝ)| := by
    intro n
    have h1 : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ (k : ℝ) / (f : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hf0 2) hf0]
      nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hf0.le]
    have h2 : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ ((f : ℝ) - k) / (f : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hf0 2) hf0]
      nlinarith [mul_nonneg (sq_nonneg ((f : ℝ) - k)) hf0.le]
    rcases le_or_gt (n : ℝ) 0 with hn | hn
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnZ
      have hkf1 : (k : ℝ) / (f : ℝ) < 1 := by rw [div_lt_one hf0]; exact hkfR
      rw [abs_of_nonpos (by linarith)]
      have hfk_eq : ((f : ℝ) - k) / (f : ℝ) = 1 - (k : ℝ) / (f : ℝ) := by field_simp
      linarith
  have hdd : dist₁ ((k : ℝ) / (f : ℝ)) 0
      = |(k : ℝ) / (f : ℝ) - (round ((k : ℝ) / (f : ℝ)) : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  rw [hdd]
  exact key (round ((k : ℝ) / (f : ℝ)))
lemma dist_pos (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    0 < dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hfkR : (0 : ℝ) < (f : ℝ) - k := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hBpos : (0 : ℝ) < (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 :=
    div_pos (mul_pos hkR hfkR) (pow_pos hf0 2)
  exact lt_of_lt_of_le hBpos (dist_lb f k hk hkf)
lemma term_le (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hfkR : (0 : ℝ) < (f : ℝ) - k := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hlb := dist_lb f k hk hkf
  have hBpos : (0 : ℝ) < (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 :=
    div_pos (mul_pos hkR hfkR) (pow_pos hf0 2)
  have step1 : 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ 1 / (2 * ((k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2)) := by
    apply one_div_le_one_div_of_le
    · linarith
    · linarith
  have step2 : 1 / (2 * ((k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2))
      = ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
    rw [eq_comm]
    field_simp
    ring
  rw [step2] at step1
  exact step1
lemma sum_H_le (f : ℕ) (hf : 2 ≤ f) :
    ∑ k ∈ Finset.range f,
        (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
      ≤ (f : ℝ) * (1 + Real.log f) := by
  have hEq : ((harmonic (f - 1) : ℚ) : ℝ) = ∑ k ∈ Finset.Icc 1 (f - 1), (1 : ℝ) / k := by
    rw [harmonic_eq_sum_Icc]; push_cast
    apply Finset.sum_congr rfl; intro k _; rw [one_div]
  have hA : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k ≤ 1 + Real.log f := by
    have hIco : Finset.Ico 1 f = Finset.Icc 1 (f - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco, ← hEq]
    calc ((harmonic (f - 1) : ℚ) : ℝ) ≤ 1 + Real.log ((f - 1 : ℕ) : ℝ) :=
          harmonic_le_one_add_log (f - 1)
      _ ≤ 1 + Real.log f := by
          have h01 : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by
            have : 0 < f - 1 := by omega
            exact_mod_cast this
          have hle : ((f - 1 : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.sub_le f 1
          have := Real.log_le_log h01 hle
          linarith
  have hBA : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k)
      = ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k := by
    apply Finset.sum_nbij' (fun k => f - k) (fun k => f - k)
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Nat.cast_sub hk.2.le]
  have hB : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k) ≤ 1 + Real.log f := by
    rw [hBA]; exact hA
  have hconv : ∀ k : ℕ,
      (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
        = (if k ≠ 0 then 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0) else 0) := by
    intro k; by_cases h : k = 0 <;> simp [h]
  have hrange :
      ∑ k ∈ Finset.range f,
          (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
        = ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0) := by
    rw [Finset.sum_congr rfl (fun k _ => hconv k), ← Finset.sum_filter]
    congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hrange]
  calc ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ∑ k ∈ Finset.Ico 1 f, ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_Ico] at hk
        exact term_le f k hk.1 hk.2
    _ = ((f : ℝ) / 2)
        * ((∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k)
            + (∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((f : ℝ) / 2) * (2 * (1 + Real.log f)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hA, hB]
    _ = (f : ℝ) * (1 + Real.log f) := by ring
theorem polya_vinogradov {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t : ℕ) :
    ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f) := by
  haveI : Fact (1 < f) := ⟨hf⟩
  set ψ : AddChar (ZMod f) ℂ := ZMod.stdAddChar with hψ
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  have hf0 : (0 : ℝ) < f := by
    have : 0 < f := by omega
    exact_mod_cast this
  have hA : ∑ m ∈ Finset.range t, χ (m : ZMod f)
      = (gaussSum χ⁻¹ ψ)⁻¹
        * ∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)) := by
    have expand : ∀ m : ℕ, χ (m : ZMod f)
        = (gaussSum χ⁻¹ ψ)⁻¹ * ∑ a : ZMod f, χ⁻¹ a * ψ ((m : ZMod f) * a) := by
      intro m
      rw [hψ]
      exact dirichlet_inversion' χ hχ (m : ZMod f)
    rw [Finset.sum_congr rfl (fun m _ => expand m), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hτnorm : ‖gaussSum χ⁻¹ ψ‖ = Real.sqrt f := by
    rw [hψ, ← Real.sqrt_sq (norm_nonneg _), gaussSum_normSq χ⁻¹ hχ']
  have hterm : ∀ a : ZMod f,
      ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)‖
        ≤ (if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) := by
    intro a
    by_cases ha : a.val = 0
    · rw [if_pos ha]
      have ha0 : a = 0 := (ZMod.val_eq_zero a).mp ha
      have hz : χ⁻¹ a = 0 := ha0 ▸ MulChar.map_nonunit χ⁻¹ not_isUnit_zero
      simp [hz]
    · rw [if_neg ha]
      have hval_pos : 0 < a.val := Nat.pos_of_ne_zero ha
      have hval_lt : a.val < f := ZMod.val_lt a
      have hnorm_le : ‖χ⁻¹ a‖ ≤ 1 := χ⁻¹.norm_le_one a
      have hGeq : (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))
          = ∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m := by
        apply Finset.sum_congr rfl; intro m _
        rw [show ((m : ZMod f) * a) = m • a from by rw [nsmul_eq_mul],
            AddChar.map_nsmul_eq_pow, hψ, stdAddChar_eq_e]
      rw [hGeq]
      have hdpos : 0 < dist₁ ((a.val : ℝ) / (f : ℝ)) 0 := dist_pos f a.val hval_pos hval_lt
      have hgeom : ‖∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m‖
          ≤ 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) :=
        geom_e_bound ((a.val : ℝ) / (f : ℝ)) t hdpos
      calc ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m‖
          ≤ 1 * (1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) :=
            mul_le_mul hnorm_le hgeom (norm_nonneg _) (by norm_num)
        _ = 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) := one_mul _
  have hinner :
      ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
        ≤ (f : ℝ) * (1 + Real.log f) := by
    calc ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
        ≤ ∑ a : ZMod f, ‖χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖ :=
          norm_sum_le _ _
      _ = ∑ a : ZMod f, ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)‖ := by
          simp_rw [norm_mul]
      _ ≤ ∑ a : ZMod f,
            (if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) := by
          apply Finset.sum_le_sum; intro a _; exact hterm a
      _ = ∑ k ∈ Finset.range f,
            (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)) := by
          apply Finset.sum_nbij' (fun a : ZMod f => a.val) (fun k : ℕ => (k : ZMod f))
          · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
          · intro k _; exact Finset.mem_univ _
          · intro a _; exact ZMod.natCast_zmod_val a
          · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
          · intro a _; rfl
      _ ≤ (f : ℝ) * (1 + Real.log f) := sum_H_le f hf
  have hspos : 0 < Real.sqrt f := Real.sqrt_pos.mpr hf0
  have hs : Real.sqrt f * Real.sqrt f = f := Real.mul_self_sqrt hf0.le
  have hsinv : (Real.sqrt f)⁻¹ * (f : ℝ) = Real.sqrt f := by
    rw [inv_mul_eq_div, div_eq_iff hspos.ne']; exact hs.symm
  rw [hA, norm_mul, norm_inv, hτnorm]
  calc (Real.sqrt f)⁻¹
        * ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
      ≤ (Real.sqrt f)⁻¹ * ((f : ℝ) * (1 + Real.log f)) := by
        apply mul_le_mul_of_nonneg_left hinner
        exact le_of_lt (inv_pos.mpr hspos)
    _ = Real.sqrt f * (1 + Real.log f) := by
        rw [← mul_assoc, hsinv]
theorem polya_vinogradov_sup' {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (T : ℕ) :
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun t => ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖)
      ≤ Real.sqrt f * (1 + Real.log f) := by
  rw [Finset.sup'_le_iff]
  intro t _
  exact polya_vinogradov χ hχ hf t
end Salt.BV
end

-- Salt.Maynard.Mertens
section
open Finset ArithmeticFunction
namespace Salt.Maynard
theorem divisors_eq_filter_Ioc {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors = (Finset.Ioc 0 N).filter (· ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hd, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hdn : d ≤ n := Nat.le_of_dvd hn hd
    exact ⟨⟨hdpos, hdn.trans hnN⟩, hd⟩
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, hn.ne'⟩
theorem sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have hstep : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N,
          (if d ∣ n then Λ d else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n),
      divisors_eq_filter_Ioc hn.1 hn.2, Finset.sum_filter]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div,
    nsmul_eq_mul, mul_comm]
theorem sum_log_le (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n ≤ (N : ℝ) * Real.log N := by
  have hle : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log N := by
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    apply Real.log_le_log (by exact_mod_cast hn.1)
    exact_mod_cast hn.2
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hle
  exact hle
theorem cast_div_ge {N d : ℕ} (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hdm := Nat.div_add_mod N d
  have hlt := Nat.mod_lt N hd
  have hnat : N ≤ d * (N / d) + d := by omega
  have hcast : (N : ℝ) ≤ (d : ℝ) * ((N / d : ℕ) : ℝ) + d := by exact_mod_cast hnat
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add]
  rw [div_le_iff₀ hdr]
  nlinarith [hcast]
theorem sum_vonMangoldt_eq_psi (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d = Chebyshev.psi (N : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
theorem sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d / d ≤ Real.log N + (Real.log 4 + 4) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        - (∑ d ∈ Finset.Ioc 0 N, Λ d)
      ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hge : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := cast_div_ge hd.1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd.1
    have : (N : ℝ) * (Λ d / d) - Λ d = Λ d * ((N : ℝ) / d - 1) := by
      have hdne : (d : ℝ) ≠ 0 := hdr.ne'
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hge hΛ
  have hstep1 : ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← sum_log_eq_sum_vonMangoldt_mul_div]
    exact sum_log_le N
  have hpsi : ∑ d ∈ Finset.Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
    rw [sum_vonMangoldt_eq_psi]
    exact Chebyshev.psi_le_const_mul_self hNr.le
  have hcomb : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
      ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
    calc (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        = ((N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
            - ∑ d ∈ Finset.Ioc 0 N, Λ d) + ∑ d ∈ Finset.Ioc 0 N, Λ d := by ring
      _ ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
            have := hlow.trans hstep1
            linarith [hpsi]
  rw [← le_div_iff₀' hNr] at hcomb
  have heq : ((N : ℝ) * Real.log N + (Real.log 4 + 4) * N) / N
      = Real.log N + (Real.log 4 + 4) := by
    field_simp
  exact hcomb.trans (le_of_eq heq)
theorem filter_prime_range_eq_Ioc (N : ℕ) :
    (Finset.range (N + 1)).filter Nat.Prime = (Finset.Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
theorem sum_log_div_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log N + (Real.log 4 + 4) := by
  rw [filter_prime_range_eq_Ioc]
  refine le_trans ?_ (sum_vonMangoldt_div_le hN)
  have hsub : (Finset.Ioc 0 N).filter Nat.Prime ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hcongr : ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log p / p
      = ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Λ p / p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  rw [hcongr]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro d _ _
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  positivity
open MeasureTheory Set intervalIntegral
noncomputable def mF (t : ℝ) : ℝ := (Real.log t)⁻¹
noncomputable def mC (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0
theorem mC_zero : mC 0 = 0 := by simp [mC, Nat.not_prime_zero]
theorem mC_one : mC 1 = 0 := by simp [mC, Nat.not_prime_one]
theorem mC_nonneg (k : ℕ) : 0 ≤ mC k := by
  unfold mC
  split
  · rename_i hp
    have : (1 : ℝ) ≤ k := by exact_mod_cast hp.one_lt.le
    have h0 : (0 : ℝ) ≤ Real.log k := Real.log_nonneg this
    positivity
  · exact le_refl 0
theorem hasDerivAt_mF {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt mF (-(x * Real.log x ^ 2)⁻¹) x := by
  have hx0 : x ≠ 0 := by positivity
  have hxlog : Real.log x ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 : HasDerivAt (fun t => (Real.log t)⁻¹) (-x⁻¹ / (Real.log x) ^ 2) x := h1.inv hxlog
  have heq : -x⁻¹ / (Real.log x) ^ 2 = -(x * Real.log x ^ 2)⁻¹ := by
    field_simp
  rw [heq] at h2
  exact h2
theorem differentiableAt_mF {x : ℝ} (hx : 2 ≤ x) : DifferentiableAt ℝ mF x :=
  (hasDerivAt_mF hx).differentiableAt
theorem deriv_mF {x : ℝ} (hx : 2 ≤ x) : deriv mF x = -(x * Real.log x ^ 2)⁻¹ :=
  (hasDerivAt_mF hx).deriv
theorem integrableOn_deriv_mF (N : ℕ) :
    IntegrableOn (deriv mF) (Set.Icc 2 (N : ℝ)) := by
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.log hne0
    have hbase : ContinuousOn (fun t : ℝ => t * Real.log t ^ 2) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.mul (hlogcont.pow 2)
    apply ContinuousOn.neg
    apply hbase.inv₀
    intro t ht
    simp only [Set.mem_Icc] at ht
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    positivity
  have hint : IntegrableOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) :=
    hcont.integrableOn_compact isCompact_Icc
  apply hint.congr_fun _ measurableSet_Icc
  intro t ht
  simp only [Set.mem_Icc] at ht
  rw [deriv_mF ht.1]
theorem sum_mC_Icc_eq (M : ℕ) :
    ∑ k ∈ Finset.Icc 0 M, mC k
      = ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p / p := by
  have hset : (Finset.Icc 0 M) = Finset.range (M + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hset]
  unfold mC
  rw [Finset.sum_filter]
theorem sum_mC_Icc_nonneg (M : ℕ) : 0 ≤ ∑ k ∈ Finset.Icc 0 M, mC k :=
  Finset.sum_nonneg (fun k _ => mC_nonneg k)
theorem sum_mC_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 0 M, mC k ≤ Real.log M + (Real.log 4 + 4) := by
  rw [sum_mC_Icc_eq]
  exact sum_log_div_prime_le hM
theorem continuousOn_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log hne0))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' hlog
theorem continuousOn_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul ((continuousOn_id.log hne0).pow 2))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlog)
theorem integral_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t)⁻¹
      = Real.log (Real.log N) - Real.log (Real.log 2) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlog hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => Real.log (Real.log t)) ((x * Real.log x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
    have hinner : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have houter : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) := Real.hasDerivAt_log hlogne
    have hcomp := houter.comp x hinner
    have hval : (Real.log x)⁻¹ * x⁻¹ = (x * Real.log x)⁻¹ := by rw [mul_inv]; ring
    rw [hval] at hcomp
    exact hcomp
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using key
theorem integral_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹
      = (Real.log 2)⁻¹ - (Real.log N)⁻¹ := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlogsq hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => -(Real.log t)⁻¹) ((x * Real.log x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx2 : (2 : ℝ) ≤ x := hx.1
    have h := (hasDerivAt_mF hx2).neg
    rwa [neg_neg] at h
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [key]; ring
theorem sum_inv_prime_le_aux {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p
      ≤ Real.log (Real.log N)
        + (1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2N : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hle
  set c₀ : ℝ := Real.log 4 + 4 with hc₀
  have hc₀nn : 0 ≤ c₀ := by
    rw [hc₀]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have habel := sum_mul_eq_sub_integral_mul₁ mC mC_zero mC_one (N : ℝ)
    (fun t ht => differentiableAt_mF (by simp only [Set.mem_Icc] at ht; exact ht.1))
    (integrableOn_deriv_mF N)
  rw [Nat.floor_natCast] at habel
  have hLHS : ∑ k ∈ Finset.Icc 0 N, mF k * mC k
      = ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p := by
    have hIcc : (Finset.Icc 0 N) = Finset.range (N + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold mF mC
    by_cases hk : k.Prime
    · simp only [hk, if_true]
      have hk2 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
      have hlogk : Real.log k ≠ 0 := ne_of_gt (Real.log_pos hk2)
      field_simp
    · simp only [hk, if_false, mul_zero]
  rw [hLHS] at habel
  rw [habel]
  set B : ℝ := ∑ k ∈ Finset.Icc 0 N, mC k with hB
  have hBle : B ≤ Real.log N + c₀ := sum_mC_Icc_le (by omega)
  have hBnn : 0 ≤ B := sum_mC_Icc_nonneg N
  have hT1 : mF (N : ℝ) * B ≤ 1 + c₀ / Real.log 2 := by
    have hmul : mF (N : ℝ) * B ≤ (Real.log N)⁻¹ * (Real.log N + c₀) := by
      rw [mF]; exact mul_le_mul_of_nonneg_left hBle (by positivity)
    have hsimp : (Real.log N)⁻¹ * (Real.log N + c₀) = 1 + c₀ / Real.log N := by
      field_simp
    have hfrac : c₀ / Real.log N ≤ c₀ / Real.log 2 :=
      div_le_div_of_nonneg_left hc₀nn hlog2pos hlog2N
    rw [hsimp] at hmul; linarith
  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k with hS
  have hgint : IntegrableOn (fun t => deriv mF t * S t) (Set.Ioc 2 (N : ℝ)) :=
    (integrableOn_mul_sum_Icc mC (m := 0) (by norm_num) (integrableOn_deriv_mF N)).mono_set
      Set.Ioc_subset_Icc_self
  have hUcont : ContinuousOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Icc 2 (N : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
      have := continuousOn_inv_tlogsq hN; rwa [Set.uIcc_of_le hle] at this
    have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
      intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
    exact h1.mul ((continuousOn_id.log hne0).add continuousOn_const)
  have hUint : IntegrableOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Ioc 2 (N : ℝ)) :=
    (hUcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Set.Ioc 2 (N : ℝ),
      -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) ≤ deriv mF t * S t := by
    intro t ht
    simp only [Set.mem_Ioc] at ht
    have ht2 : (2 : ℝ) ≤ t := le_of_lt ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hinvnn : (0 : ℝ) ≤ (t * Real.log t ^ 2)⁻¹ := by positivity
    have hfloor1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ t))
    have hfloorpos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast hfloor1
    have hSbound : S t ≤ Real.log t + c₀ := by
      rw [hS]
      refine (sum_mC_Icc_le hfloor1).trans ?_
      have : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
        Real.log_le_log hfloorpos (Nat.floor_le ht0.le)
      linarith
    have hderiv : deriv mF t = -(t * Real.log t ^ 2)⁻¹ := deriv_mF ht2
    rw [hderiv]
    have hkey : (t * Real.log t ^ 2)⁻¹ * S t
        ≤ (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀) :=
      mul_le_mul_of_nonneg_left hSbound hinvnn
    nlinarith [hkey]
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := by
    refine setIntegral_mono_on ?_ hgint measurableSet_Ioc hpt
    exact hUint.neg
  rw [MeasureTheory.integral_neg] at hmono
  have hUeval : ∫ t in Set.Ioc 2 (N : ℝ), (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
      = (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hle]
    have hsplit : ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
        = ∫ t in (2 : ℝ)..N, ((t * Real.log t)⁻¹ + c₀ * (t * Real.log t ^ 2)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
      field_simp
    rw [hsplit, intervalIntegral.integral_add (continuousOn_inv_tlog hN).intervalIntegrable
      ((continuousOn_inv_tlogsq hN).intervalIntegrable.const_mul c₀),
      intervalIntegral.integral_const_mul, integral_inv_tlog hN, integral_inv_tlogsq hN]
  have hIbound : -(∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t)
      ≤ (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← hUeval]; linarith [hmono]
  have hcNpos : 0 ≤ c₀ * (Real.log N)⁻¹ := by positivity
  have hc2 : c₀ * (Real.log 2)⁻¹ = c₀ / Real.log 2 := by rw [div_eq_mul_inv]
  have hmix : c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) ≤ c₀ / Real.log 2 := by
    rw [mul_sub, hc2]; linarith [hcNpos]
  have hInt_eq : (∫ t in Set.Ioc 2 (N : ℝ),
        deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      = ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := rfl
  rw [hInt_eq, mul_div_assoc]
  linarith [hT1, hIbound, hmix]
theorem sum_inv_prime_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p
        ≤ Real.log (Real.log n) + C :=
  ⟨1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2),
    fun _n hn => sum_inv_prime_le_aux hn⟩
theorem sum_Icc_telescope {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / k) = 1 - 1 / m := by
  induction m, hm using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm0 : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]
    field_simp
    ring
theorem sum_inv_prime_sub_one_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
        ≤ Real.log (Real.log n) + C := by
  obtain ⟨C, hC⟩ := sum_inv_prime_le
  refine ⟨C + 1, fun n hn => ?_⟩
  have hmain := hC n hn
  have hsplit : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
      = (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p)
        + ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
            ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hsplit]
  have htail : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) ≤ 1 := by
    have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Icc 2 n := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, by omega⟩
    have hnn : ∀ k ∈ Finset.Icc 2 n, 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) - 1 / k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hkk : (k : ℝ) - 1 ≤ k := by linarith
      have := one_div_le_one_div_of_le hk1 hkk
      linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)).trans ?_
    rw [sum_Icc_telescope hn]
    have hnpos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  linarith [hmain, htail]
end Salt.Maynard
end

-- Salt.BV.Defs
section
open Salt.LS
namespace Salt.BV
def SiegelWalfisz : Prop :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x →
    0 < q → ((q : ℝ) ≤ (Real.log x) ^ C) → Nat.Coprime a q →
    |psiAP x q a - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A
lemma siegelWalfisz_mono (hSW : SiegelWalfisz) {A C A' : ℝ} (hA : 0 < A)
    (hC : 0 < C) (_hA' : 0 < A') (hle : A' ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x → 1 ≤ Real.log x → 0 < q →
      ((q : ℝ) ≤ (Real.log x) ^ C) → Nat.Coprime a q →
      |psiAP x q a - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A' := by
  obtain ⟨K, hK0, hK⟩ := hSW A C hA hC
  refine ⟨K, hK0, fun x q a hx hlogx hq hqc hcop => ?_⟩
  have hbound := hK x q a hx hq hqc hcop
  have hlogxpos : 0 < Real.log x := by linarith
  have hmono : (Real.log x) ^ A' ≤ (Real.log x) ^ A :=
    Real.rpow_le_rpow_of_exponent_le hlogx hle
  have hnum : 0 ≤ K * (x : ℝ) := mul_nonneg hK0 (by positivity)
  exact hbound.trans (div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos hlogxpos A') hmono)
lemma psiAP_one (x a : ℕ) : psiAP x 1 a = psiTot x := by
  unfold psiAP psiTot
  congr 1
  apply Finset.filter_true_of_mem
  intro n _
  simp [Nat.mod_one]
lemma siegelWalfisz_psiTot (hSW : SiegelWalfisz) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℕ, 3 ≤ x →
      |psiTot x - (x : ℝ)| ≤ K * x / (Real.log x) ^ A := by
  obtain ⟨K, hK0, hK⟩ := hSW A 1 hA one_pos
  refine ⟨K, hK0, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := by omega
  have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlog1 : 1 ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    apply Real.log_le_log (Real.exp_pos 1)
    calc Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      _ ≤ (x : ℝ) := hxR
  have hqcond : ((1 : ℕ) : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    simp only [Nat.cast_one, Real.rpow_one]
    exact hlog1
  have hbound := hK x 1 0 hx2 one_pos hqcond (Nat.coprime_one_right 0)
  simpa [psiAP_one, Nat.totient_one] using hbound
lemma coprime_mod_left (a q : ℕ) : Nat.Coprime a q ↔ Nat.Coprime (a % q) q :=
  (ZMod.coprime_mod_iff_coprime a q).symm
end Salt.BV
end

-- Salt.LS.BDHPrep
section
namespace Salt.LS
open ArithmeticFunction Finset ComplexConjugate
theorem sum_vonMangoldt_sq_le (x : ℕ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 x, (vonMangoldt n) ^ 2 ≤ (Real.log 4 + 4) * x * Real.log x := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans one_le_two hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have step1 : ∑ n ∈ Finset.Icc 1 x, (vonMangoldt n) ^ 2
      ≤ (∑ n ∈ Finset.Icc 1 x, vonMangoldt n) * Real.log x := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hnx : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hn.2
    have hle : vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hlog : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hnx
    have hnn : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith only [hlog, hnn, hle]
  have step2 : ∑ n ∈ Finset.Icc 1 x, vonMangoldt n = Chebyshev.psi (x : ℝ) := by
    rw [Chebyshev.psi]
    simp only [Nat.floor_natCast]
    congr 1
  have step3 : Chebyshev.psi (x : ℝ) ≤ (Real.log 4 + 4) * x :=
    Chebyshev.psi_le_const_mul_self (by positivity)
  calc ∑ n ∈ Finset.Icc 1 x, (vonMangoldt n) ^ 2
      ≤ (∑ n ∈ Finset.Icc 1 x, vonMangoldt n) * Real.log x := step1
    _ = Chebyshev.psi (x : ℝ) * Real.log x := by rw [step2]
    _ ≤ (Real.log 4 + 4) * x * Real.log x := mul_le_mul_of_nonneg_right step3 hlogx
theorem psiChi_eq_sum_psiAP {q : ℕ} [NeZero q] (x : ℕ) (χ : DirichletCharacter ℂ q) :
    psiChi x χ
      = ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), χ (a : ZMod q) * (psiAP x q a : ℂ) := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  have hmaps : ∀ n ∈ Finset.Icc 1 x, n % q ∈ Finset.range q := fun n _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q)))
  have step1 : psiChi x χ = ∑ a ∈ Finset.range q, χ (a : ZMod q) * (psiAP x q a : ℂ) := by
    rw [psiChi, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun n => (vonMangoldt n : ℂ) * χ (n : ZMod q))]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha' : a % q = a := Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
    have hcast : (psiAP x q a : ℂ) = ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a),
        (vonMangoldt n : ℂ) := by
      unfold psiAP
      rw [ha', Complex.ofReal_sum]
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [Finset.mem_filter] at hn
    have hnq : (n : ZMod q) = (a : ZMod q) := by rw [← ZMod.natCast_mod n q, hn.2]
    rw [hnq]; ring
  have step2 : ∑ a ∈ S, χ (a : ZMod q) * (psiAP x q a : ℂ)
      = ∑ a ∈ Finset.range q, χ (a : ZMod q) * (psiAP x q a : ℂ) := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hc : Nat.Coprime q a
    · simp [hc]
    · have hnu : ¬ IsUnit (a : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; exact fun h => hc h.symm
      simp [hc, MulChar.map_nonunit χ hnu]
  rw [step1, ← step2]
theorem sum_normSq_psiChi_eq {q : ℕ} [NeZero q] (x : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, ‖psiChi x χ‖ ^ 2
      = (q.totient : ℝ) * ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), (psiAP x q a) ^ 2 := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  have double_sum_key : ∀ (a b : ZMod q), IsUnit b →
      ∑ χ : DirichletCharacter ℂ q, χ a * conj (χ b) = if a = b then (q.totient : ℂ) else 0 := by
    intro a b hb
    have conj_bridge : ∀ χ : DirichletCharacter ℂ q, conj (χ b) = χ (b⁻¹) := by
      intro χ
      have hb1 : χ (b⁻¹) * χ b = 1 := by
        rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hb b).mpr rfl, map_one]
      have hne : χ b ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hb1; exact one_ne_zero hb1.symm
      have hinv : (χ b)⁻¹ * χ b = 1 := inv_mul_cancel₀ hne
      have final : χ (b⁻¹) = (χ b)⁻¹ := mul_right_cancel₀ hne (hb1.trans hinv.symm)
      rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply_eq_inv']
      exact final.symm
    calc ∑ χ : DirichletCharacter ℂ q, χ a * conj (χ b)
        = ∑ χ : DirichletCharacter ℂ q, χ a * χ (b⁻¹) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [conj_bridge χ]
      _ = ∑ χ : DirichletCharacter ℂ q, χ (a * b⁻¹) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [map_mul]
      _ = if a * b⁻¹ = 1 then (q.totient : ℂ) else 0 :=
          DirichletCharacter.sum_characters_eq ℂ (a * b⁻¹)
      _ = if a = b then (q.totient : ℂ) else 0 := by
          congr 1
          rw [mul_comm, ZMod.inv_mul_eq_one_of_isUnit hb a]
          exact propext eq_comm
  have keyC : ∑ χ : DirichletCharacter ℂ q, (psiChi x χ * conj (psiChi x χ))
      = (q.totient : ℂ) * ∑ a ∈ S, (psiAP x q a : ℂ) ^ 2 := by
    calc ∑ χ : DirichletCharacter ℂ q, (psiChi x χ * conj (psiChi x χ))
        = ∑ χ : DirichletCharacter ℂ q,
            (∑ a ∈ S, χ a * (psiAP x q a : ℂ)) * (∑ b ∈ S, conj (χ b) * (psiAP x q b : ℂ)) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [psiChi_eq_sum_psiAP x χ]
          congr 1
          rw [map_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [map_mul, Complex.conj_ofReal]
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ a ∈ S, ∑ b ∈ S,
            (psiAP x q a : ℂ) * (psiAP x q b : ℂ) * (χ a * conj (χ b)) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          ring
      _ = ∑ a ∈ S, ∑ b ∈ S, (psiAP x q a : ℂ) * (psiAP x q b : ℂ)
            * ∑ χ : DirichletCharacter ℂ q, χ a * conj (χ b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ a ∈ S, ∑ b ∈ S, (psiAP x q a : ℂ) * (psiAP x q b : ℂ)
            * (if a = b then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
          have hbu : IsUnit (b : ZMod q) := by
            rw [ZMod.isUnit_iff_coprime]
            rw [hS, Finset.mem_filter] at hb
            exact hb.2.symm
          have hab : a ∈ Finset.range q := (Finset.mem_filter.mp (hS ▸ ha)).1
          have hbb : b ∈ Finset.range q := (Finset.mem_filter.mp (hS ▸ hb)).1
          have hcongr : ((a : ZMod q) = (b : ZMod q)) = (a = b) := by
            rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp hab),
              Nat.mod_eq_of_lt (Finset.mem_range.mp hbb)]
          rw [double_sum_key (a : ZMod q) (b : ZMod q) hbu]
          simp only [hcongr]
      _ = ∑ a ∈ S, (psiAP x q a : ℂ) ^ 2 * (q.totient : ℂ) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          have h0 : ∀ b ∈ S, b ≠ a →
              (psiAP x q a : ℂ) * (psiAP x q b : ℂ)
                * (if a = b then (q.totient : ℂ) else 0) = 0 := by
            intro b _ hne
            simp [Ne.symm hne]
          have h1 : a ∉ S →
              (psiAP x q a : ℂ) * (psiAP x q a : ℂ) * (if a = a then (q.totient : ℂ) else 0) = 0 :=
            fun h => absurd ha h
          rw [Finset.sum_eq_single a h0 h1]
          simp [sq]
      _ = (q.totient : ℂ) * ∑ a ∈ S, (psiAP x q a : ℂ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          ring
  have real_of_complex : (((∑ χ : DirichletCharacter ℂ q, ‖psiChi x χ‖ ^ 2 : ℝ) : ℂ))
      = (((q.totient : ℝ) * ∑ a ∈ S, (psiAP x q a) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← keyC]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [← Complex.mul_conj']
  exact_mod_cast real_of_complex
theorem variance_eq {q : ℕ} [NeZero q] (x : ℕ) :
    ∑ a ∈ (Finset.range q).filter (Nat.Coprime q),
        ‖(psiAP x q a : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖ ^ 2
      = (1 / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ‖psiChi x χ‖ ^ 2 := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  set T : ℝ := ∑ a ∈ S, psiAP x q a with hT
  set Q : ℝ := ∑ a ∈ S, (psiAP x q a) ^ 2 with hQ
  have hcard : S.card = q.totient := (Nat.totient_eq_card_coprime q).symm
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    exact_mod_cast this
  have htot_ne : (q.totient : ℝ) ≠ 0 := ne_of_gt htot_pos
  have expand1 : psiChi x (1 : DirichletCharacter ℂ q) = (T : ℂ) := by
    rw [hT, psiChi_eq_sum_psiAP x (1 : DirichletCharacter ℂ q), Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hcop : Nat.Coprime q a := (Finset.mem_filter.mp (hS ▸ ha)).2
    have hu : IsUnit (a : ZMod q) := by rw [ZMod.isUnit_iff_coprime]; exact hcop.symm
    rw [MulChar.one_apply hu, one_mul]
  have hLHS : ∑ a ∈ S,
      ‖(psiAP x q a : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖ ^ 2
      = Q - T ^ 2 / q.totient := by
    have expand_sq : ∑ a ∈ S, (psiAP x q a - T / q.totient) ^ 2
        = Q - 2 * (T / q.totient) * T + S.card * (T / q.totient) ^ 2 := by
      have hpt : ∀ a ∈ S, (psiAP x q a - T / q.totient) ^ 2
          = (psiAP x q a) ^ 2 - 2 * (T / q.totient) * psiAP x q a + (T / q.totient) ^ 2 := by
        intro a _; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hQ, hT]
    have hterm : ∀ a ∈ S,
        ‖(psiAP x q a : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖ ^ 2
          = (psiAP x q a - T / q.totient) ^ 2 := by
      intro a _
      rw [expand1, show ((T : ℂ)) / (q.totient : ℂ) = (((T / q.totient : ℝ)) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, expand_sq, hcard]
    field_simp
    ring
  have hsumsq : ∑ χ : DirichletCharacter ℂ q, ‖psiChi x χ‖ ^ 2 = q.totient * Q := by
    rw [hQ]; exact sum_normSq_psiChi_eq x
  have hone_sq : ‖psiChi x (1 : DirichletCharacter ℂ q)‖ ^ 2 = T ^ 2 := by
    rw [expand1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hRHS : (1 / (Nat.totient q : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiChi x χ‖ ^ 2
      = Q - T ^ 2 / q.totient := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hsumsq, hone_sq]
    field_simp
  rw [hLHS, hRHS]
end Salt.LS
end

-- Salt.BV.MaxReduction
section
namespace Salt.BV
open Finset Salt.LS
theorem psiAP_discrepancy_le {q : ℕ} [NeZero q] (x : ℕ) {a : ℕ}
    (ha : a < q) (hcop : Nat.Coprime q a) :
    ‖(psiAP x q a : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖ ≤
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiChi x χ‖ := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  have haS : a ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨ha, hcop⟩
  have hau : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]; exact hcop.symm
  have hauinv : IsUnit ((a : ZMod q)⁻¹) := by
    rw [isUnit_iff_exists]
    exact ⟨a, ZMod.inv_mul_of_unit _ hau, ZMod.mul_inv_of_unit _ hau⟩
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    exact_mod_cast this
  have htot_ne : (q.totient : ℂ) ≠ 0 := by
    have h : (q.totient : ℝ) ≠ 0 := ne_of_gt htot_pos
    exact_mod_cast h
  have key : ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * psiChi x χ
      = (psiAP x q a : ℂ) * (q.totient : ℂ) := by
    calc ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * psiChi x χ
        = ∑ χ : DirichletCharacter ℂ q,
            χ (a : ZMod q)⁻¹ * ∑ b ∈ S, χ (b : ZMod q) * (psiAP x q b : ℂ) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [psiChi_eq_sum_psiAP x χ]
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ b ∈ S,
            (psiAP x q b : ℂ) * (χ (a : ZMod q)⁻¹ * χ (b : ZMod q)) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          ring
      _ = ∑ b ∈ S, (psiAP x q b : ℂ) * ∑ χ : DirichletCharacter ℂ q,
            χ (a : ZMod q)⁻¹ * χ (b : ZMod q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ b ∈ S, (psiAP x q b : ℂ) *
            (if (a : ZMod q) = (b : ZMod q) then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hau (b : ZMod q)]
      _ = ∑ b ∈ S, (psiAP x q b : ℂ) * (if a = b then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun b hb => ?_)
          have hbb : b < q := Finset.mem_range.mp (Finset.mem_filter.mp (hS ▸ hb)).1
          have hcongr : ((a : ZMod q) = (b : ZMod q)) = (a = b) := by
            rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hbb]
          simp only [hcongr]
      _ = (psiAP x q a : ℂ) * (q.totient : ℂ) := by
          rw [Finset.sum_eq_single a
            (fun b _ hne => by rw [if_neg (Ne.symm hne), mul_zero])
            (fun h => absurd haS h)]
          simp
  have hone : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := MulChar.one_apply hauinv
  have split : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      χ (a : ZMod q)⁻¹ * psiChi x χ
      = (psiAP x q a : ℂ) * (q.totient : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : DirichletCharacter ℂ q)), key, hone, one_mul]
  have hdiv : (psiAP x q a : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)
      = (1 / (q.totient : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ (a : ZMod q)⁻¹ * psiChi x χ := by
    rw [split]
    field_simp
  rw [hdiv, norm_mul]
  have hnormfac : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
    rw [norm_div, norm_one]
    congr 1
    exact Complex.norm_natCast q.totient
  rw [hnormfac]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun χ _ => ?_)
  calc ‖χ (a : ZMod q)⁻¹ * psiChi x χ‖
      = ‖χ (a : ZMod q)⁻¹‖ * ‖psiChi x χ‖ := norm_mul _ _
    _ ≤ 1 * ‖psiChi x χ‖ :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
    _ = ‖psiChi x χ‖ := one_mul _
theorem psiAP_discrepancy_sup'_le {q : ℕ} [NeZero q] (x : ℕ)
    (hne : ((Finset.range q).filter (Nat.Coprime q)).Nonempty) :
    ((Finset.range q).filter (Nat.Coprime q)).sup' hne
        (fun a => ‖(psiAP x q a : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖)
      ≤ (1 / (q.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiChi x χ‖ := by
  refine Finset.sup'_le hne _ (fun a ha => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  exact psiAP_discrepancy_le x ha.1 ha.2
end Salt.BV
end

-- Salt.LS.Conductor
section
open ArithmeticFunction Finset
namespace Salt.LS
lemma conductor_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) : χ.conductor ∣ q :=
  χ.conductor_dvd_level
lemma primitiveCharacter_apply_of_isUnit {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : IsUnit (n : ZMod q)) :
    χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
  have hco : IsCoprime (n : ℤ) (q : ℤ) := by
    have hu : IsUnit ((n : ℤ) : ZMod q) := by rwa [Int.cast_natCast]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hu
    exact hu.symm
  have h := χ.primitiveCharacter_apply_of_isCoprime hco
  rwa [Int.cast_natCast, Int.cast_natCast] at h
lemma vonMangoldt_primePow_fiber_le {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ≤ x ∧ IsPrimePow n ∧ n.minFac = p) :
    ∑ n ∈ S, vonMangoldt n ≤ Real.log x := by
  classical
  set K := Nat.log p x with hKdef
  have hp1 : 1 < p := hp.one_lt
  have hx0 : x ≠ 0 := by omega
  have hsub : S ⊆ (Finset.Icc 1 K).image (fun k => p ^ k) := by
    intro n hn
    obtain ⟨hnx, hpp, hmf⟩ := hS n hn
    have hdecomp : p ^ n.factorization p = n := by
      have h := hpp.minFac_pow_factorization_eq
      rwa [hmf] at h
    have hn0 : n ≠ 0 := hpp.pos.ne'
    have hpdvd : p ∣ n := hmf ▸ Nat.minFac_dvd n
    have hkpos : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0 hpdvd
    have hkle : n.factorization p ≤ K := by
      rw [hKdef, Nat.le_log_iff_pow_le hp1 hx0, hdecomp]
      exact hnx
    rw [Finset.mem_image]
    exact ⟨n.factorization p, Finset.mem_Icc.mpr ⟨hkpos, hkle⟩, hdecomp⟩
  calc ∑ n ∈ S, vonMangoldt n
      ≤ ∑ n ∈ (Finset.Icc 1 K).image (fun k => p ^ k), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => vonMangoldt_nonneg)
    _ = ∑ k ∈ Finset.Icc 1 K, vonMangoldt (p ^ k) := by
        rw [Finset.sum_image (fun a _ b _ hab => Nat.pow_right_injective hp.two_le hab)]
    _ = ∑ _k ∈ Finset.Icc 1 K, Real.log p := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
        rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hp]
    _ = (K : ℝ) * Real.log p := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ Real.log x := by
        rw [← Real.log_pow]
        apply Real.log_le_log (by positivity)
        calc ((p : ℝ) ^ K) = ((p ^ K : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self p hx0
lemma norm_psiChi_sub_primitiveCharacter_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℕ} (hx : 1 ≤ x) :
    ‖psiChi x χ - psiChi x χ.primitiveCharacter‖
      ≤ (q.primeFactors.card : ℝ) * Real.log x := by
  classical
  have hq0 : q ≠ 0 := NeZero.ne q
  have hdiff : psiChi x χ - psiChi x χ.primitiveCharacter
      = ∑ n ∈ Finset.Icc 1 x,
          (vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)) := by
    unfold psiChi
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have step1 : ∑ n ∈ Finset.Icc 1 x,
        ‖(vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖
      ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)), vonMangoldt n := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun n _ => ?_)
    by_cases hu : IsUnit (n : ZMod q)
    · rw [if_neg (not_not.mpr hu), primitiveCharacter_apply_of_isUnit χ hu, sub_self, mul_zero,
        norm_zero]
    · rw [if_pos hu, norm_mul]
      have hLnorm : ‖(vonMangoldt n : ℂ)‖ = vonMangoldt n := by
        rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      rw [hLnorm]
      have hcn : ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 := by
        rw [χ.map_nonunit hu, zero_sub, norm_neg]
        exact χ.primitiveCharacter.norm_le_one _
      calc vonMangoldt n * ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖
          ≤ vonMangoldt n * 1 := mul_le_mul_of_nonneg_left hcn vonMangoldt_nonneg
        _ = vonMangoldt n := mul_one _
  refine step1.trans ?_
  set S' := (Finset.Icc 1 x).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q) ∧ IsPrimePow n) with hS'def
  have hdrop : ∑ n ∈ (Finset.Icc 1 x).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)), vonMangoldt n
      = ∑ n ∈ S', vonMangoldt n := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro n hn
      rw [hS'def, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn hn'
      rw [Finset.mem_filter] at hn
      rw [hS'def, Finset.mem_filter] at hn'
      rw [vonMangoldt_eq_zero_iff]
      exact fun hpp => hn' ⟨hn.1, hn.2, hpp⟩
  rw [hdrop]
  have hmaps : ∀ n ∈ S', n.minFac ∈ q.primeFactors := by
    intro n hn
    rw [hS'def, Finset.mem_filter] at hn
    obtain ⟨_, hnu, hpp⟩ := hn
    have hp : (n.minFac).Prime := Nat.minFac_prime hpp.ne_one
    have hpdvdq : n.minFac ∣ q := by
      by_contra hnd
      have hcop_p : Nat.Coprime (n.minFac) q := (hp.coprime_iff_not_dvd).mpr hnd
      have hdecomp : (n.minFac) ^ n.factorization (n.minFac) = n := hpp.minFac_pow_factorization_eq
      have hcop_n : Nat.Coprime n q := by rw [← hdecomp]; exact hcop_p.pow_left _
      exact hnu ((ZMod.isUnit_iff_coprime n q).mpr hcop_n)
    exact (Nat.mem_primeFactors_of_ne_zero hq0).mpr ⟨hp, hpdvdq⟩
  calc ∑ n ∈ S', vonMangoldt n
      = ∑ p ∈ q.primeFactors, ∑ n ∈ S'.filter (fun n => n.minFac = p), vonMangoldt n :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log x := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        refine vonMangoldt_primePow_fiber_le (Nat.prime_of_mem_primeFactors hp) hx _ ?_
        intro n hn
        rw [Finset.mem_filter, hS'def, Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨hn.1.1.2, hn.1.2.2, hn.2⟩
    _ = (q.primeFactors.card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]
lemma primeFactors_card_le_logb {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := by
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod (fun _ _ => by norm_num)
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have h2q : ((2 : ℝ)) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, le_div_iff₀ hlog2]
  calc (q.primeFactors.card : ℝ) * Real.log 2
      = Real.log ((2 : ℝ) ^ q.primeFactors.card) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log (by positivity) h2q
lemma norm_psiChi_sub_primitiveCharacter_le_logb {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℕ} (hx : 1 ≤ x) :
    ‖psiChi x χ - psiChi x χ.primitiveCharacter‖
      ≤ Real.logb 2 q * Real.log x := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  refine (norm_psiChi_sub_primitiveCharacter_le χ hx).trans ?_
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  exact mul_le_mul_of_nonneg_right (primeFactors_card_le_logb hq) hlogx
lemma sum_inv_totient_dvd_le_mul {f Q : ℕ} (hf : 1 ≤ f) :
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f ∣ q), (1 / (Nat.totient q : ℝ))
      ≤ (1 / (Nat.totient f : ℝ)) * ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) := by
  have hf0 : 0 < f := hf
  have hset : (Finset.Icc 1 Q).filter (fun q => f ∣ q)
      = (Finset.Icc 1 (Q / f)).image (fun m => f * m) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hq1, hqQ⟩, m, rfl⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at hq1
        · exact h
      refine ⟨m, ⟨hm1, ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hf0, Nat.mul_comm]
      exact hqQ
    · rintro ⟨m, ⟨hm1, hmQ⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hf0] at hmQ
      refine ⟨⟨Nat.mul_pos hf0 hm1, ?_⟩, ⟨m, rfl⟩⟩
      rw [Nat.mul_comm]
      exact hmQ
  rw [hset, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hf0 hab)]
  calc ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (Nat.totient (f * m) : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 (Q / f),
          (1 / (Nat.totient f : ℝ)) * (1 / (Nat.totient m : ℝ)) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [Finset.mem_Icc] at hm
        rw [div_mul_div_comm, one_mul]
        refine one_div_le_one_div_of_le ?_ ?_
        · have h1 : 0 < Nat.totient f := Nat.totient_pos.mpr hf0
          have h2 : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
          positivity
        · exact_mod_cast Nat.totient_super_multiplicative f m
    _ = (1 / (Nat.totient f : ℝ)) * ∑ m ∈ Finset.Icc 1 (Q / f), (1 / (Nat.totient m : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (Nat.totient f : ℝ)) * ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.div_le_self Q f)) (fun i _ _ => by positivity)
theorem sum_inv_totient_dvd_le {f Q : ℕ} (hf : 1 ≤ f) {C : ℝ}
    (hphi : ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) ≤ C * (1 + Real.log Q)) :
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f ∣ q), (1 / (Nat.totient q : ℝ))
      ≤ (C / (Nat.totient f : ℝ)) * (1 + Real.log Q) := by
  refine (sum_inv_totient_dvd_le_mul hf).trans ?_
  have hφf : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
  calc (1 / (Nat.totient f : ℝ)) * ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ))
      ≤ (1 / (Nat.totient f : ℝ)) * (C * (1 + Real.log Q)) :=
        mul_le_mul_of_nonneg_left hphi (by positivity)
    _ = (C / (Nat.totient f : ℝ)) * (1 + Real.log Q) := by ring
end Salt.LS
end

-- Salt.BV.SWChar
section
open Salt.LS ArithmeticFunction
namespace Salt.BV
theorem sum_dirichletCharacter_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) :
    ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), χ (a : ZMod q) = 0 := by
  have step2 : ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), χ (a : ZMod q)
      = ∑ a ∈ Finset.range q, χ (a : ZMod q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hc : Nat.Coprime q a
    · simp [hc]
    · have hnu : ¬ IsUnit (a : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; exact fun h => hc h.symm
      simp [hc, MulChar.map_nonunit χ hnu]
  rw [step2]
  have hbij : ∑ a ∈ Finset.range q, χ (a : ZMod q) = ∑ a : ZMod q, χ a := by
    refine Finset.sum_nbij' (fun a : ℕ => (a : ZMod q)) (fun b : ZMod q => b.val)
      ?_ ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro b _; exact Finset.mem_range.mpr (ZMod.val_lt b)
    · intro a ha; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)
    · intro b _; exact ZMod.natCast_zmod_val b
    · intro a _; rfl
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ
theorem psiChi_le_of_siegelWalfisz (hSW : SiegelWalfisz) {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℕ) (_ : 2 ≤ f) (χ : DirichletCharacter ℂ f), χ ≠ 1 →
      ∀ x : ℕ, 2 ≤ x → ((f : ℝ) ≤ (Real.log x) ^ C) →
      ‖psiChi x χ‖ ≤ K * (f.totient : ℝ) * x / (Real.log x) ^ A := by
  obtain ⟨K, hK0, hK⟩ := hSW A C hA hC
  refine ⟨K, hK0, fun f hf2 χ hχ x hx2 hfC => ?_⟩
  haveI : NeZero f := ⟨by omega⟩
  have hf0 : 0 < f := by omega
  have hzero : ∑ a ∈ (Finset.range f).filter (Nat.Coprime f), χ (a : ZMod f) = 0 :=
    sum_dirichletCharacter_eq_zero χ hχ
  have hrewrite : psiChi x χ
      = ∑ a ∈ (Finset.range f).filter (Nat.Coprime f),
          χ (a : ZMod f) * ((psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ)) := by
    rw [psiChi_eq_sum_psiAP x χ]
    have hexpand : ∀ a ∈ (Finset.range f).filter (Nat.Coprime f),
        χ (a : ZMod f) * (psiAP x f a : ℂ)
          = χ (a : ZMod f) * ((psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ))
            + χ (a : ZMod f) * ((x : ℂ) / (f.totient : ℂ)) := fun a _ => by ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul,
      add_zero]
  rw [hrewrite]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ a ∈ (Finset.range f).filter (Nat.Coprime f),
      ‖χ (a : ZMod f) * ((psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ))‖
        ≤ K * (x : ℝ) / (Real.log x) ^ A := by
    intro a ha
    rw [norm_mul]
    have hcop : Nat.Coprime f a := (Finset.mem_filter.mp ha).2
    have hcop' : Nat.Coprime a f := hcop.symm
    have hχnorm : ‖χ (a : ZMod f)‖ ≤ 1 := χ.norm_le_one _
    have hSWbound : |psiAP x f a - (x : ℝ) / f.totient| ≤ K * x / (Real.log x) ^ A :=
      hK x f a hx2 hf0 hfC hcop'
    have hnorm2 : ‖(psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ)‖
        = |psiAP x f a - (x : ℝ) / f.totient| := by
      rw [show ((x : ℂ) / (f.totient : ℂ)) = (((x : ℝ) / f.totient : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc ‖χ (a : ZMod f)‖ * ‖(psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ)‖
        ≤ 1 * ‖(psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hχnorm (norm_nonneg _)
      _ = ‖(psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ)‖ := one_mul _
      _ = |psiAP x f a - (x : ℝ) / f.totient| := hnorm2
      _ ≤ K * x / (Real.log x) ^ A := hSWbound
  calc ∑ a ∈ (Finset.range f).filter (Nat.Coprime f),
        ‖χ (a : ZMod f) * ((psiAP x f a : ℂ) - (x : ℂ) / (f.totient : ℂ))‖
      ≤ ∑ a ∈ (Finset.range f).filter (Nat.Coprime f), K * (x : ℝ) / (Real.log x) ^ A :=
        Finset.sum_le_sum hbound
    _ = ((Finset.range f).filter (Nat.Coprime f)).card * (K * (x : ℝ) / (Real.log x) ^ A) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (f.totient : ℝ) * (K * (x : ℝ) / (Real.log x) ^ A) := by
        rw [← Nat.totient_eq_card_coprime]
    _ = K * (f.totient : ℝ) * x / (Real.log x) ^ A := by ring
theorem psiChi_le_of_siegelWalfisz_absorbed (hSW : SiegelWalfisz) {A C : ℝ} (hA : 0 < A)
    (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℕ) (_ : 2 ≤ f) (χ : DirichletCharacter ℂ f), χ ≠ 1 →
      ∀ x : ℕ, 2 ≤ x → 1 ≤ Real.log x → ((f : ℝ) ≤ (Real.log x) ^ C) →
      ‖psiChi x χ‖ ≤ K * x / (Real.log x) ^ (A - C) := by
  obtain ⟨K, hK0, hK⟩ := psiChi_le_of_siegelWalfisz hSW hA hC
  refine ⟨K, hK0, fun f hf2 χ hχ x hx2 hlog1 hfC => ?_⟩
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hbase := hK f hf2 χ hχ x hx2 hfC
  have hphif : (f.totient : ℝ) ≤ (Real.log x) ^ C := by
    have h1 : (f.totient : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
    linarith
  have hApos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogpos A
  have hstep : K * (f.totient : ℝ) * x / (Real.log x) ^ A
      ≤ K * (Real.log x) ^ C * x / (Real.log x) ^ A := by
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := by positivity
    have h1 : K * (f.totient : ℝ) ≤ K * (Real.log x) ^ C := mul_le_mul_of_nonneg_left hphif hK0
    have hnum : K * (f.totient : ℝ) * x ≤ K * (Real.log x) ^ C * x :=
      mul_le_mul_of_nonneg_right h1 hx0
    exact div_le_div_of_nonneg_right hnum hApos.le
  have hfinal : K * (Real.log x) ^ C * x / (Real.log x) ^ A = K * x / (Real.log x) ^ (A - C) := by
    have hAne : (Real.log x) ^ A ≠ 0 := hApos.ne'
    have hCne : (Real.log x) ^ C ≠ 0 := (Real.rpow_pos_of_pos hlogpos C).ne'
    rw [show (Real.log x) ^ (A - C) = (Real.log x) ^ A / (Real.log x) ^ C from
      Real.rpow_sub hlogpos A C]
    field_simp
  calc ‖psiChi x χ‖ ≤ K * (f.totient : ℝ) * x / (Real.log x) ^ A := hbase
    _ ≤ K * (Real.log x) ^ C * x / (Real.log x) ^ A := hstep
    _ = K * x / (Real.log x) ^ (A - C) := hfinal
theorem norm_psiChi_one_sub_psiTot_le {q : ℕ} [NeZero q] {x : ℕ} (hx : 1 ≤ x) :
    ‖psiChi x (1 : DirichletCharacter ℂ q) - (psiTot x : ℂ)‖
      ≤ (q.primeFactors.card : ℝ) * Real.log x := by
  classical
  have hq0 : q ≠ 0 := NeZero.ne q
  have hdiff : psiChi x (1 : DirichletCharacter ℂ q) - (psiTot x : ℂ)
      = ∑ n ∈ Finset.Icc 1 x,
          (vonMangoldt n : ℂ) * ((1 : DirichletCharacter ℂ q) (n : ZMod q) - 1) := by
    unfold psiChi psiTot
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have step1 : ∑ n ∈ Finset.Icc 1 x,
        ‖(vonMangoldt n : ℂ) * ((1 : DirichletCharacter ℂ q) (n : ZMod q) - 1)‖
      ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)), vonMangoldt n := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun n _ => ?_)
    by_cases hu : IsUnit (n : ZMod q)
    · rw [if_neg (not_not.mpr hu), MulChar.one_apply hu, sub_self, mul_zero, norm_zero]
    · rw [if_pos hu, norm_mul]
      have hLnorm : ‖(vonMangoldt n : ℂ)‖ = vonMangoldt n := by
        rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      rw [hLnorm]
      have hcn : ‖(1 : DirichletCharacter ℂ q) (n : ZMod q) - 1‖ ≤ 1 := by
        rw [MulChar.map_nonunit _ hu, zero_sub, norm_neg, norm_one]
      calc vonMangoldt n * ‖(1 : DirichletCharacter ℂ q) (n : ZMod q) - 1‖
          ≤ vonMangoldt n * 1 := mul_le_mul_of_nonneg_left hcn vonMangoldt_nonneg
        _ = vonMangoldt n := mul_one _
  refine step1.trans ?_
  set S' := (Finset.Icc 1 x).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q) ∧ IsPrimePow n) with hS'def
  have hdrop : ∑ n ∈ (Finset.Icc 1 x).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)), vonMangoldt n
      = ∑ n ∈ S', vonMangoldt n := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro n hn
      rw [hS'def, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn hn'
      rw [Finset.mem_filter] at hn
      rw [hS'def, Finset.mem_filter] at hn'
      rw [vonMangoldt_eq_zero_iff]
      exact fun hpp => hn' ⟨hn.1, hn.2, hpp⟩
  rw [hdrop]
  have hmaps : ∀ n ∈ S', n.minFac ∈ q.primeFactors := by
    intro n hn
    rw [hS'def, Finset.mem_filter] at hn
    obtain ⟨_, hnu, hpp⟩ := hn
    have hp : (n.minFac).Prime := Nat.minFac_prime hpp.ne_one
    have hpdvdq : n.minFac ∣ q := by
      by_contra hnd
      have hcop_p : Nat.Coprime (n.minFac) q := (hp.coprime_iff_not_dvd).mpr hnd
      have hdecomp : (n.minFac) ^ n.factorization (n.minFac) = n := hpp.minFac_pow_factorization_eq
      have hcop_n : Nat.Coprime n q := by rw [← hdecomp]; exact hcop_p.pow_left _
      exact hnu ((ZMod.isUnit_iff_coprime n q).mpr hcop_n)
    exact (Nat.mem_primeFactors_of_ne_zero hq0).mpr ⟨hp, hpdvdq⟩
  calc ∑ n ∈ S', vonMangoldt n
      = ∑ p ∈ q.primeFactors, ∑ n ∈ S'.filter (fun n => n.minFac = p), vonMangoldt n :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log x := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        refine vonMangoldt_primePow_fiber_le (Nat.prime_of_mem_primeFactors hp) hx _ ?_
        intro n hn
        rw [Finset.mem_filter, hS'def, Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨hn.1.1.2, hn.1.2.2, hn.2⟩
    _ = (q.primeFactors.card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]
end Salt.BV
end

-- Salt.BV.SWMaxY
section
namespace Salt.BV
private theorem hasDerivAt_div_log_rpow {A t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => t / (Real.log t) ^ A)
      ((1 * (Real.log t) ^ A - t * (t⁻¹ * A * (Real.log t) ^ (A - 1))) / ((Real.log t) ^ A) ^ 2)
      t := by
  have ht0 : t ≠ 0 := (lt_trans one_pos ht).ne'
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have hlogne : Real.log t ≠ 0 := hlogpos.ne'
  have hd : HasDerivAt (fun t : ℝ => (Real.log t) ^ A)
      (t⁻¹ * A * (Real.log t) ^ (A - 1)) t :=
    (Real.hasDerivAt_log ht0).rpow_const (Or.inl hlogne)
  have hdenom : (Real.log t) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogpos A).ne'
  have hc : HasDerivAt (fun t : ℝ => t) (1 : ℝ) t := hasDerivAt_id t
  exact hc.div hd hdenom
private theorem deriv_div_log_rpow_nonneg {A t : ℝ} (ht : 1 < t) (hge : A ≤ Real.log t) :
    (0 : ℝ) ≤ (1 * (Real.log t) ^ A - t * (t⁻¹ * A * (Real.log t) ^ (A - 1)))
      / ((Real.log t) ^ A) ^ 2 := by
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have hnum : (1 * (Real.log t) ^ A - t * (t⁻¹ * A * (Real.log t) ^ (A - 1)))
      = (Real.log t) ^ A - A * (Real.log t) ^ (A - 1) := by field_simp
  rw [hnum]
  have hsplit : (Real.log t) ^ A = (Real.log t) ^ (A - 1) * (Real.log t) ^ (1 : ℝ) := by
    rw [← Real.rpow_add hlogpos]; ring_nf
  rw [hsplit, Real.rpow_one]
  have hpow_pos : 0 < (Real.log t) ^ (A - 1) := Real.rpow_pos_of_pos hlogpos _
  have hnum2 : (Real.log t) ^ (A - 1) * Real.log t - A * (Real.log t) ^ (A - 1)
      = (Real.log t) ^ (A - 1) * (Real.log t - A) := by ring
  rw [hnum2]
  exact div_nonneg (mul_nonneg hpow_pos.le (by linarith)) (by positivity)
private theorem monotoneOn_div_log_rpow {A : ℝ} (hA : 0 < A) :
    MonotoneOn (fun t : ℝ => t / (Real.log t) ^ A) (Set.Ici (Real.exp A)) := by
  have hExpA1 : 1 < Real.exp A := by
    have h := Real.exp_lt_exp.mpr hA
    simpa using h
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (Real.exp A))
  · intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hExpA1 ht
    exact (hasDerivAt_div_log_rpow ht1).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht1 : 1 < t := lt_trans hExpA1 ht
    exact (hasDerivAt_div_log_rpow ht1).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht1 : 1 < t := lt_trans hExpA1 ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
    have hlogge : A ≤ Real.log t := le_of_lt ((Real.lt_log_iff_exp_lt ht0).mpr ht)
    exact deriv_div_log_rpow_nonneg ht1 hlogge
theorem sup_div_log_pow_le {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ y → y ≤ x → 3 ≤ x →
      (y : ℝ) / (Real.log y) ^ A ≤ C + (x : ℝ) / (Real.log x) ^ A := by
  set C : ℝ := Real.exp A / (Real.log 2) ^ A with hCdef
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hCnonneg : 0 ≤ C := div_nonneg (Real.exp_pos A).le (Real.rpow_pos_of_pos hlog2pos A).le
  refine ⟨C, hCnonneg, ?_⟩
  intro x y hy2 hxy hx3
  have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hx3R : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
  have hxyR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxy
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hxlogpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hxnonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ A :=
    div_nonneg hxpos.le (Real.rpow_pos_of_pos hxlogpos A).le
  by_cases hcase : (y : ℝ) ≤ Real.exp A
  ·
    have hylog_ge : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2R
    have hpow_ge : (Real.log 2) ^ A ≤ (Real.log y) ^ A :=
      Real.rpow_le_rpow hlog2pos.le hylog_ge hA.le
    have hypos : (0 : ℝ) < (y : ℝ) := by linarith
    calc (y : ℝ) / (Real.log y) ^ A
        ≤ (y : ℝ) / (Real.log 2) ^ A :=
          div_le_div_of_nonneg_left hypos.le (Real.rpow_pos_of_pos hlog2pos A) hpow_ge
      _ ≤ Real.exp A / (Real.log 2) ^ A :=
          div_le_div_of_nonneg_right hcase (Real.rpow_pos_of_pos hlog2pos A).le
      _ = C := hCdef.symm
      _ ≤ C + (x : ℝ) / (Real.log x) ^ A := by linarith
  ·
    have hcase' : Real.exp A < (y : ℝ) := not_le.mp hcase
    have hyD : (y : ℝ) ∈ Set.Ici (Real.exp A) := le_of_lt hcase'
    have hxD : (x : ℝ) ∈ Set.Ici (Real.exp A) := le_trans hyD hxyR
    have hmono := monotoneOn_div_log_rpow hA hyD hxD hxyR
    calc (y : ℝ) / (Real.log y) ^ A ≤ (x : ℝ) / (Real.log x) ^ A := hmono
      _ ≤ C + (x : ℝ) / (Real.log x) ^ A := by linarith
end Salt.BV
end

-- Salt.LS.Vaughan
section
namespace Salt.LS
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
private theorem sum_le_add_lt (P : ℕ) (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ s.filter (· ≤ P), g c) + (∑ c ∈ s.filter (P < ·), g c) = ∑ c ∈ s, g c := by
  have h : s.filter (P < ·) = s.filter (fun c => ¬ c ≤ P) :=
    Finset.filter_congr (fun c _ => by rw [not_le])
  rw [h, Finset.sum_filter_add_sum_filter_not]
private noncomputable def vmLE (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun c => if c ≤ V then Λ c else 0, by simp⟩
@[simp] private theorem vmLE_apply (V c : ℕ) : vmLE V c = if c ≤ V then Λ c else 0 := rfl
private theorem mu_mul_vmLE_mul_zeta (V : ℕ) :
    (μ : ArithmeticFunction ℝ) * (vmLE V * ζ) = vmLE V := by
  rw [← mul_assoc, mul_comm (μ : ArithmeticFunction ℝ) (vmLE V), mul_assoc,
      coe_moebius_mul_coe_zeta, mul_one]
private theorem Tall_eq_zero {n : ℕ} (V : ℕ) (hn : V < n) :
    (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c) = 0 := by
  have hconv : (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c)
      = ((μ : ArithmeticFunction ℝ) * (vmLE V * ζ)) n := by
    rw [mul_apply,
        Nat.sum_divisorsAntidiagonal
          (fun a b => (μ : ArithmeticFunction ℝ) a * (vmLE V * ζ) b)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [coe_mul_zeta_apply, intCoe_apply, Finset.sum_filter]
    simp only [vmLE_apply]
  rw [hconv, mu_mul_vmLE_mul_zeta, vmLE_apply, if_neg (by omega)]
theorem vaughan {U V : ℕ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) {n : ℕ} (hn : V < n) :
    Λ n
      = (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c)
      + (∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c) := by
  have hfull : Λ n = ∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors, Λ c := by
    conv_lhs => rw [← moebius_mul_log_eq_vonMangoldt, mul_apply]
    rw [Nat.sum_divisorsAntidiagonal
          (fun a b => (μ : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [intCoe_apply, ArithmeticFunction.log_apply, ← ArithmeticFunction.vonMangoldt_sum]
  have hTall : (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c) = 0 :=
    Tall_eq_zero V hn
  have hP1 : (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      = ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * ∑ c ∈ (n / d).divisors, Λ c := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← ArithmeticFunction.vonMangoldt_sum]
  have hP2 : (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
              (μ d : ℝ) * Λ c)
      = ∑ d ∈ n.divisors.filter (· ≤ U),
          (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  have hP3 : (∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
              (μ d : ℝ) * Λ c)
      = ∑ d ∈ n.divisors.filter (U < ·),
          (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  rw [hP1, hP2, hP3]
  have hbody : ∀ d ∈ n.divisors.filter (· ≤ U),
      (μ d : ℝ) * (∑ c ∈ (n / d).divisors, Λ c)
        - (μ d : ℝ) * (∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c)
      = (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c := by
    intro d _
    rw [← mul_sub]
    congr 1
    rw [← sum_le_add_lt V ((n / d).divisors) (fun c => Λ c)]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hbody,
      sum_le_add_lt U n.divisors
        (fun d => (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c)]
  rw [hfull]
  have hsplit : ∀ d ∈ n.divisors,
      (μ d : ℝ) * ∑ c ∈ (n / d).divisors, Λ c
      = (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c
        + (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c := by
    intro d _
    rw [← mul_add, sum_le_add_lt V ((n / d).divisors) (fun c => Λ c)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hTall, zero_add]
theorem vaughan_sum {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * f n)
      = (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (· ≤ U),
              (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)
      - (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
              (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      + (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
              (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn' : V < n := (Finset.mem_Ioc.mp hn).1
  rw [vaughan hU hV hn']
  push_cast
  ring
end Salt.LS
end

-- Salt.LS.TypeSums
section
namespace Salt.LS
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
private theorem reindex_core {V x : ℕ} (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter P, F n d)
      = ∑ d ∈ (Finset.Icc 1 x).filter P,
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x), F (d * m) d := by
  have hcomm : (∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter P, F n d)
      = ∑ d ∈ (Finset.Icc 1 x).filter P,
          ∑ n ∈ (Finset.Ioc V x).filter (d ∣ ·), F n d := by
    apply Finset.sum_comm'
    intro n d
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hVn, hnx⟩, ⟨hdvd, _hn0⟩, hP⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdx : d ≤ x := le_trans (Nat.le_of_dvd (by omega) hdvd) hnx
      exact ⟨⟨⟨hVn, hnx⟩, hdvd⟩, ⟨⟨hdpos, hdx⟩, hP⟩⟩
    · rintro ⟨⟨⟨hVn, hnx⟩, hdvd⟩, ⟨_hd, hP⟩⟩
      exact ⟨⟨hVn, hnx⟩, ⟨hdvd, by omega⟩, hP⟩
  rw [hcomm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 0 < d := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
  refine Finset.sum_nbij' (fun n => n / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hVn, hnx⟩, hdvd⟩ := hn
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1; omega
    · exact le_trans (Nat.div_le_self n d) hnx
    · rw [hdn]; exact hVn
    · rw [hdn]; exact hnx
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨_hm1, _hmx⟩, hV, hx⟩ := hm
    exact ⟨⟨hV, hx⟩, Dvd.intro m rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m _hm
    exact Nat.mul_div_cancel_left m hd1
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]
private theorem reindex_core_all {V x : ℕ} (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors, F n d)
      = ∑ d ∈ Finset.Icc 1 x,
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x), F (d * m) d := by
  simpa only [Finset.filter_true] using reindex_core (fun _ => True) F
private theorem abs_moebius_real_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast abs_moebius_le_one
noncomputable def typeICoeff (U V t : ℕ) : ℝ :=
  ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), (μ d : ℝ) * Λ (t / d)
noncomputable def typeIIData (V m : ℕ) : ℝ :=
  ∑ c ∈ m.divisors.filter (V < ·), Λ c
theorem abs_typeICoeff_le (U V t : ℕ) : |typeICoeff U V t| ≤ Real.log t := by
  rw [typeICoeff]
  calc |∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), (μ d : ℝ) * Λ (t / d)|
      ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), |(μ d : ℝ) * Λ (t / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), Λ (t / d) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
        calc |(μ d : ℝ)| * Λ (t / d) ≤ 1 * Λ (t / d) :=
              mul_le_mul_of_nonneg_right (abs_moebius_real_le_one d) vonMangoldt_nonneg
          _ = Λ (t / d) := one_mul _
    _ ≤ ∑ d ∈ t.divisors, Λ (t / d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => vonMangoldt_nonneg)
    _ = ∑ c ∈ t.divisors, Λ c := Nat.sum_div_divisors t Λ
    _ = Real.log t := vonMangoldt_sum
theorem typeICoeff_eq_zero {U V t : ℕ} (h : U * V < t) : typeICoeff U V t = 0 := by
  rw [typeICoeff]
  apply Finset.sum_eq_zero
  intro d hd
  exfalso
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdvd, _⟩, hdU, htV⟩ := hd
  have ht : d * (t / d) = t := Nat.mul_div_cancel' hdvd
  have : t ≤ U * V := by
    calc t = d * (t / d) := ht.symm
      _ ≤ U * V := Nat.mul_le_mul hdU htV
  omega
theorem typeIIData_nonneg (V m : ℕ) : 0 ≤ typeIIData V m :=
  Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
theorem typeIIData_le_log (V m : ℕ) : typeIIData V m ≤ Real.log m := by
  rw [typeIIData]
  calc ∑ c ∈ m.divisors.filter (V < ·), Λ c
      ≤ ∑ c ∈ m.divisors, Λ c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log m := vonMangoldt_sum
private noncomputable def muTr (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ U then (μ d : ℝ) else 0, by simp⟩
@[simp] private theorem muTr_apply (U d : ℕ) : muTr U d = if d ≤ U then (μ d : ℝ) else 0 := rfl
private noncomputable def vmTr (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun c => if c ≤ V then Λ c else 0, by simp⟩
@[simp] private theorem vmTr_apply (V c : ℕ) : vmTr V c = if c ≤ V then Λ c else 0 := rfl
private theorem vmTr_mul_zeta_apply (V m : ℕ) :
    (vmTr V * ζ) m = ∑ c ∈ m.divisors.filter (· ≤ V), Λ c := by
  rw [coe_mul_zeta_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun c _ => rfl)
private theorem typeICoeff_eq (U V t : ℕ) : typeICoeff U V t = (muTr U * vmTr V) t := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => muTr U a * vmTr V b),
    typeICoeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [muTr_apply, vmTr_apply]
  split_ifs with h1 h2 h2 <;> simp_all
private theorem muTr_vmTr_zeta_apply (U V n : ℕ) :
    (muTr U * (vmTr V * ζ)) n
      = ∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
          (μ d : ℝ) * Λ c := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => muTr U a * (vmTr V * ζ) b),
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [muTr_apply, vmTr_mul_zeta_apply]
  split_ifs with h
  · rw [Finset.mul_sum]
  · rw [zero_mul]
private theorem sigma2_inner (U V n : ℕ) :
    (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V), (μ d : ℝ) * Λ c)
      = ∑ t ∈ n.divisors, typeICoeff U V t := by
  rw [← muTr_vmTr_zeta_apply, ← mul_assoc, coe_mul_zeta_apply]
  exact Finset.sum_congr rfl (fun t _ => (typeICoeff_eq U V t).symm)
theorem typeI_one_eq {U V x : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)
      = ∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (Real.log ((m : ℕ) : ℝ) : ℂ) * f (d * m) := by
  have step : (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)
      = ∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter (· ≤ U),
          (((μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [step, reindex_core (· ≤ U)
      (fun n d => (((μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hd1 : 0 < d := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
  rw [Nat.mul_div_cancel_left m hd1]
  push_cast
  ring
theorem typeI_two_eq {U V x : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x), f (t * m) := by
  have step : (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ n ∈ Finset.Ioc V x, ∑ t ∈ n.divisors, (typeICoeff U V t : ℂ) * f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [sigma2_inner, Complex.ofReal_sum, Finset.sum_mul]
  rw [step, reindex_core_all (fun n t => (typeICoeff U V t : ℂ) * f n)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.mul_sum]
theorem typeII_eq {U V x : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ d ∈ Finset.Ioc U x, (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (typeIIData V m : ℂ) * f (d * m) := by
  have step : (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter (U < ·),
          (((μ d : ℝ) * typeIIData V (n / d) : ℝ) : ℂ) * f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hc : (∑ c ∈ (n / d).divisors.filter (V < ·), (μ d : ℝ) * Λ c)
        = (μ d : ℝ) * typeIIData V (n / d) := by
      rw [typeIIData, Finset.mul_sum]
    rw [hc]
  rw [step, reindex_core (U < ·) (fun n d => (((μ d : ℝ) * typeIIData V (n / d) : ℝ) : ℂ) * f n)]
  have hrange : (Finset.Icc 1 x).filter (U < ·) = Finset.Ioc U x := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hrange]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hd1 : 0 < d := by
    have := (Finset.mem_Ioc.mp hd).1; omega
  rw [Nat.mul_div_cancel_left m hd1]
  push_cast
  ring
theorem tail_decomp {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * f n)
      = (∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (Real.log ((m : ℕ) : ℝ) : ℂ) * f (d * m))
      - (∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x), f (t * m))
      + (∑ d ∈ Finset.Ioc U x, (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (typeIIData V m : ℂ) * f (d * m)) := by
  rw [vaughan_sum hU hV x f, typeI_one_eq, typeI_two_eq, typeII_eq]
theorem chi_cast_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (d m : ℕ) :
    χ ((d * m : ℕ) : ZMod q) = χ (d : ZMod q) * χ (m : ZMod q) := by
  rw [Nat.cast_mul, map_mul]
theorem psiChi_eq_head_add_tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {V x : ℕ}
    (hVx : V ≤ x) :
    psiChi x χ = (∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q))
      + (∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * χ (n : ZMod q)) := by
  rw [psiChi]
  have hIcc : Finset.Icc 1 x = Finset.Ioc 0 x := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hIccV : Finset.Icc 1 V = Finset.Ioc 0 V := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc, hIccV, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le V) hVx]
theorem norm_head_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {V : ℕ} :
    ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤ (V : ℝ) * Real.log V := by
  calc ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q)‖
      ≤ ∑ n ∈ Finset.Icc 1 V, ‖(Λ n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 V, Real.log V := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        simp only [Finset.mem_Icc] at hn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        calc Λ n * ‖χ (n : ZMod q)‖ ≤ Λ n * 1 :=
              mul_le_mul_of_nonneg_left (χ.norm_le_one _) vonMangoldt_nonneg
          _ = Λ n := mul_one _
          _ ≤ Real.log n := vonMangoldt_le_log
          _ ≤ Real.log V := Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    _ = (V : ℝ) * Real.log V := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast [Nat.add_sub_cancel]
        ring
theorem psiChi_sub_head_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {U V : ℕ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) {x : ℕ} (hVx : V ≤ x) :
    psiChi x χ - (∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod q))
      = (∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (Real.log ((m : ℕ) : ℝ) : ℂ) * χ ((d * m : ℕ) : ZMod q))
      - (∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x), χ ((t * m : ℕ) : ZMod q))
      + (∑ d ∈ Finset.Ioc U x, (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (typeIIData V m : ℂ) * χ ((d * m : ℕ) : ZMod q)) := by
  rw [psiChi_eq_head_add_tail χ hVx, add_sub_cancel_left,
    tail_decomp hU hV x (fun n => χ (n : ZMod q))]
end Salt.LS
end

-- Salt.BV.TypeI
section
namespace Salt.BV
open Finset Salt.LS ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius
noncomputable def typeI₁ (U V y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ d ∈ (Finset.Icc 1 y).filter (· ≤ U), (μ d : ℂ) *
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y),
      (Real.log (m : ℝ) : ℂ) * χ ((d * m : ℕ) : ZMod q)
noncomputable def typeI₂ (U V y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ Finset.Icc 1 y, (typeICoeff U V t : ℂ) *
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < t * m ∧ t * m ≤ y),
      χ ((t * m : ℕ) : ZMod q)
private lemma filter_eq_Ioc (V y d : ℕ) (hd : 1 ≤ d) :
    (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y) = Finset.Ioc (V / d) (y / d) := by
  have hd0 : 0 < d := hd
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_h1, _hmy⟩, hVdm, hdmy⟩
    refine ⟨(Nat.div_lt_iff_lt_mul hd0).mpr ?_, (Nat.le_div_iff_mul_le hd0).mpr ?_⟩
    · rwa [Nat.mul_comm]
    · rwa [Nat.mul_comm]
  · rintro ⟨hVd, hyd⟩
    have hVdm : V < d * m := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hd0).mp hVd
    have hdmy : d * m ≤ y := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp hyd
    have hm1 : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) hVd
    have hmy : m ≤ y := le_trans hyd (Nat.div_le_self y d)
    exact ⟨⟨hm1, hmy⟩, hVdm, hdmy⟩
private lemma interval_char_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (a b : ℕ) :
    ‖∑ m ∈ Finset.Ioc a b, χ (m : ZMod f)‖ ≤ 2 * (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := by
  have hlogf0 : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
  have hB0 : 0 ≤ Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hPV : ∀ k, ‖∑ i ∈ Finset.range k, χ (i : ZMod f)‖
      ≤ Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)) := fun k => polya_vinogradov χ hχ hf k
  by_cases hab : a < b
  · have hcons := Finset.sum_Ico_consecutive (fun m => χ (m : ZMod f))
      (Nat.zero_le (a + 1)) (show a + 1 ≤ b + 1 by omega)
    have hdiff : ∑ m ∈ Finset.Ioc a b, χ (m : ZMod f)
        = (∑ m ∈ Finset.range (b + 1), χ (m : ZMod f))
          - ∑ m ∈ Finset.range (a + 1), χ (m : ZMod f) := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Nat.Ico_zero_eq_range (b + 1),
        ← Nat.Ico_zero_eq_range (a + 1), ← hcons]
      ring
    rw [hdiff]
    calc ‖(∑ m ∈ Finset.range (b + 1), χ (m : ZMod f))
            - ∑ m ∈ Finset.range (a + 1), χ (m : ZMod f)‖
        ≤ ‖∑ m ∈ Finset.range (b + 1), χ (m : ZMod f)‖
          + ‖∑ m ∈ Finset.range (a + 1), χ (m : ZMod f)‖ := norm_sub_le _ _
      _ ≤ (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)))
          + (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := add_le_add (hPV _) (hPV _)
      _ = 2 * (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := by ring
  · rw [Finset.Ioc_eq_empty hab, Finset.sum_empty, norm_zero]
    positivity
private lemma abel_log_char_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (a b : ℕ) :
    ‖∑ m ∈ Finset.Ioc a b, (Real.log (m : ℝ) : ℂ) * χ (m : ZMod f)‖
      ≤ 3 * Real.log (b : ℝ) * (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := by
  set B := Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)) with hBdef
  have hlogf0 : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
  have hB0 : 0 ≤ B := by rw [hBdef]; exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hlogb0 : 0 ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg b
  have hPV : ∀ k, ‖∑ i ∈ Finset.range k, χ (i : ZMod f)‖ ≤ B := fun k => polya_vinogradov χ hχ hf k
  by_cases hab : a < b
  · have hbp := Finset.sum_Ioc_by_parts (fun i => (Real.log (i : ℝ) : ℂ))
      (fun i => χ (i : ZMod f)) hab
    simp only [smul_eq_mul] at hbp
    rw [hbp]
    set S1 := ∑ i ∈ Finset.range (b + 1), χ (i : ZMod f) with hS1
    set S2 := ∑ i ∈ Finset.range (a + 1), χ (i : ZMod f) with hS2
    set S3 := ∑ i ∈ Finset.Ioc a (b - 1),
        ((Real.log ((i + 1 : ℕ) : ℝ) : ℂ) - (Real.log (i : ℝ) : ℂ)) *
          ∑ j ∈ Finset.range (i + 1), χ (j : ZMod f) with hS3
    have hT1 : ‖(Real.log (b : ℝ) : ℂ) * S1‖ ≤ Real.log (b : ℝ) * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogb0]
      exact mul_le_mul_of_nonneg_left (by rw [hS1]; exact hPV (b + 1)) hlogb0
    have hloga10 : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg (a + 1)
    have hloga1b : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.succ_pos a) (by exact_mod_cast (by omega : a + 1 ≤ b))
    have hT2 : ‖(Real.log ((a + 1 : ℕ) : ℝ) : ℂ) * S2‖ ≤ Real.log (b : ℝ) * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hloga10]
      calc Real.log ((a + 1 : ℕ) : ℝ) * ‖S2‖
          ≤ Real.log ((a + 1 : ℕ) : ℝ) * B :=
            mul_le_mul_of_nonneg_left (by rw [hS2]; exact hPV (a + 1)) hloga10
        _ ≤ Real.log (b : ℝ) * B := mul_le_mul_of_nonneg_right hloga1b hB0
    have hT3 : ‖S3‖ ≤ Real.log (b : ℝ) * B := by
      rw [hS3]
      calc ‖∑ i ∈ Finset.Ioc a (b - 1),
              ((Real.log ((i + 1 : ℕ) : ℝ) : ℂ) - (Real.log (i : ℝ) : ℂ)) *
                ∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)‖
          ≤ ∑ i ∈ Finset.Ioc a (b - 1),
              ‖((Real.log ((i + 1 : ℕ) : ℝ) : ℂ) - (Real.log (i : ℝ) : ℂ)) *
                ∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.Ioc a (b - 1),
              (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) * B := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [Finset.mem_Ioc] at hi
            have hi1 : 1 ≤ i := by omega
            have hmono : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast hi1)
                (by exact_mod_cast (by omega : i ≤ i + 1))
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (hPV (i + 1)) (by linarith)
        _ = (∑ i ∈ Finset.Ioc a (b - 1),
              (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) * B := by rw [Finset.sum_mul]
        _ ≤ (∑ i ∈ Finset.range b,
              (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB0
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro i hi; simp only [Finset.mem_Ioc] at hi; simp only [Finset.mem_range]; omega
            · intro i _ _
              rcases Nat.eq_zero_or_pos i with h | h
              · subst h
                simp only [Nat.cast_zero, Real.log_zero, Nat.zero_add, sub_zero]
                exact Real.log_natCast_nonneg 1
              · have : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
                  Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (by omega : i ≤ i + 1))
                linarith
        _ = Real.log (b : ℝ) * B := by
            have hts : (∑ i ∈ Finset.range b,
                (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) = Real.log (b : ℝ) := by
              have h := Finset.sum_range_sub (fun i => Real.log (i : ℝ)) b
              simpa only [Nat.cast_zero, Real.log_zero, sub_zero] using h
            rw [hts]
    refine le_trans (norm_sub_le _ _) ?_
    calc ‖(Real.log (b : ℝ) : ℂ) * S1 - (Real.log ((a + 1 : ℕ) : ℝ) : ℂ) * S2‖ + ‖S3‖
        ≤ (‖(Real.log (b : ℝ) : ℂ) * S1‖ + ‖(Real.log ((a + 1 : ℕ) : ℝ) : ℂ) * S2‖) + ‖S3‖ :=
          add_le_add (norm_sub_le _ _) (le_refl _)
      _ ≤ Real.log (b : ℝ) * B + Real.log (b : ℝ) * B + Real.log (b : ℝ) * B :=
          add_le_add (add_le_add hT1 hT2) hT3
      _ = 3 * Real.log (b : ℝ) * B := by ring
  · rw [Finset.Ioc_eq_empty hab, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hlogb0) hB0
open Classical in
theorem card_primitive_le (f : ℕ) [NeZero f] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)).card ≤ f.totient := by
  calc (Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)).card
      ≤ (Finset.univ : Finset (DirichletCharacter ℂ f)).card := Finset.card_filter_le _ _
    _ = Fintype.card (DirichletCharacter ℂ f) := Finset.card_univ
    _ = Nat.card (DirichletCharacter ℂ f) := (Nat.card_eq_fintype_card).symm
    _ = f.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
theorem sqrt_sum_le (Q : ℕ) :
    ∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ) ≤ (Q : ℝ) * Real.sqrt (Q : ℝ) := by
  calc ∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)
      ≤ ∑ _f ∈ Finset.Icc 1 Q, Real.sqrt (Q : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [Finset.mem_Icc] at hi
        exact Real.sqrt_le_sqrt (by exact_mod_cast hi.2)
    _ = ((Finset.Icc 1 Q).card : ℝ) * Real.sqrt (Q : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Q : ℝ) * Real.sqrt (Q : ℝ) := by rw [Nat.card_Icc]; simp
theorem typeI_one_char_le {x U V : ℕ} {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive) (hf : 2 ≤ f) :
    (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
        (fun y => ‖typeI₁ U V y χ‖)
      ≤ 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) * (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := by
  set B := Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)) with hBdef
  have hlogf0 : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
  have hB0 : 0 ≤ B := by rw [hBdef]; exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hlogx0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hUnn : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
  rw [Finset.sup'_le_iff]
  intro y hy
  have hyx : y ≤ x := (Finset.mem_Icc.mp hy).2
  simp only [typeI₁]
  calc ‖∑ d ∈ (Finset.Icc 1 y).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y),
            (Real.log (m : ℝ) : ℂ) * χ ((d * m : ℕ) : ZMod f)‖
      ≤ ∑ d ∈ (Finset.Icc 1 y).filter (· ≤ U),
          ‖(μ d : ℂ) * ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y),
            (Real.log (m : ℝ) : ℂ) * χ ((d * m : ℕ) : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ (Finset.Icc 1 y).filter (· ≤ U), 3 * Real.log (x : ℝ) * B := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hsplit : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y),
              (Real.log (m : ℝ) : ℂ) * χ ((d * m : ℕ) : ZMod f)
            = χ (d : ZMod f) *
                ∑ m ∈ Finset.Ioc (V / d) (y / d), (Real.log (m : ℝ) : ℂ) * χ (m : ZMod f) := by
          rw [filter_eq_Ioc V y d hd1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [chi_cast_mul χ d m]; ring
        rw [hsplit, norm_mul, norm_mul]
        have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
        have habel := abel_log_char_le χ hχ hf (V / d) (y / d)
        have hlogyd : Real.log ((y / d : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
          rcases Nat.eq_zero_or_pos (y / d) with h0 | hp
          · rw [h0]; simpa using hlogx0
          · exact Real.log_le_log (by exact_mod_cast hp)
              (by exact_mod_cast (le_trans (Nat.div_le_self y d) hyx))
        calc ‖(μ d : ℂ)‖ *
              (‖χ (d : ZMod f)‖ *
                ‖∑ m ∈ Finset.Ioc (V / d) (y / d), (Real.log (m : ℝ) : ℂ) * χ (m : ZMod f)‖)
            ≤ 1 * (1 * (3 * Real.log ((y / d : ℕ) : ℝ) * B)) := by
              refine mul_le_mul hμ ?_ (by positivity) (by norm_num)
              exact mul_le_mul (χ.norm_le_one _) habel (norm_nonneg _) (by norm_num)
          _ = 3 * Real.log ((y / d : ℕ) : ℝ) * B := by ring
          _ ≤ 3 * Real.log (x : ℝ) * B :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogyd (by norm_num)) hB0
    _ = (((Finset.Icc 1 y).filter (· ≤ U)).card : ℝ) * (3 * Real.log (x : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (U : ℝ) * (3 * Real.log (x : ℝ) * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by norm_num) hlogx0) hB0)
        have hcard : ((Finset.Icc 1 y).filter (· ≤ U)).card ≤ U := by
          calc ((Finset.Icc 1 y).filter (· ≤ U)).card ≤ (Finset.Icc 1 U).card := by
                refine Finset.card_le_card fun d hd => ?_
                simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; omega
            _ = U := by rw [Nat.card_Icc]; omega
        exact_mod_cast hcard
    _ ≤ 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) * B := by
        have h3UB : (0 : ℝ) ≤ 3 * (U : ℝ) * B := mul_nonneg (mul_nonneg (by norm_num) hUnn) hB0
        calc (U : ℝ) * (3 * Real.log (x : ℝ) * B) = (3 * (U : ℝ) * B) * Real.log (x : ℝ) := by ring
          _ ≤ (3 * (U : ℝ) * B) * (1 + Real.log (x : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) h3UB
          _ = 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) * B := by ring
theorem typeI_two_char_le {x U V : ℕ} {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive) (hf : 2 ≤ f) :
    (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
        (fun y => ‖typeI₂ U V y χ‖)
      ≤ 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) *
          (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := by
  set B := Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)) with hBdef
  have hlogf0 : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
  have hB0 : 0 ≤ B := by rw [hBdef]; exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hB20 : (0 : ℝ) ≤ 2 * B := by linarith
  have hlogx0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hUVnn : (0 : ℝ) ≤ (U : ℝ) * (V : ℝ) := by positivity
  rw [Finset.sup'_le_iff]
  intro y hy
  have hyx : y ≤ x := (Finset.mem_Icc.mp hy).2
  simp only [typeI₂]
  have hcoeffsum : ∑ t ∈ Finset.Icc 1 y, |typeICoeff U V t|
      ≤ (U : ℝ) * (V : ℝ) * Real.log (x : ℝ) := by
    have hdrop : ∑ t ∈ Finset.Icc 1 y, |typeICoeff U V t|
        = ∑ t ∈ (Finset.Icc 1 y).filter (· ≤ U * V), |typeICoeff U V t| := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro t ht htn
      have : ¬ (t ≤ U * V) := fun hle => htn (Finset.mem_filter.mpr ⟨ht, hle⟩)
      rw [typeICoeff_eq_zero (by omega : U * V < t), abs_zero]
    rw [hdrop]
    calc ∑ t ∈ (Finset.Icc 1 y).filter (· ≤ U * V), |typeICoeff U V t|
        ≤ ∑ _t ∈ (Finset.Icc 1 y).filter (· ≤ U * V), Real.log (x : ℝ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at ht
          calc |typeICoeff U V t| ≤ Real.log (t : ℝ) := abs_typeICoeff_le U V t
            _ ≤ Real.log (x : ℝ) := Real.log_le_log (by exact_mod_cast ht.1.1)
                (by exact_mod_cast (le_trans ht.1.2 hyx))
      _ = (((Finset.Icc 1 y).filter (· ≤ U * V)).card : ℝ) * Real.log (x : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * (V : ℝ) * Real.log (x : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hlogx0
          have hcard : ((Finset.Icc 1 y).filter (· ≤ U * V)).card ≤ U * V := by
            calc ((Finset.Icc 1 y).filter (· ≤ U * V)).card ≤ (Finset.Icc 1 (U * V)).card := by
                  refine Finset.card_le_card fun t ht => ?_
                  simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
              _ = U * V := by rw [Nat.card_Icc]; omega
          calc (((Finset.Icc 1 y).filter (· ≤ U * V)).card : ℝ) ≤ ((U * V : ℕ) : ℝ) := by
                exact_mod_cast hcard
            _ = (U : ℝ) * (V : ℝ) := by push_cast; ring
  calc ‖∑ t ∈ Finset.Icc 1 y, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < t * m ∧ t * m ≤ y), χ ((t * m : ℕ) : ZMod f)‖
      ≤ ∑ t ∈ Finset.Icc 1 y,
          ‖(typeICoeff U V t : ℂ) *
            ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < t * m ∧ t * m ≤ y),
              χ ((t * m : ℕ) : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.Icc 1 y, |typeICoeff U V t| * (2 * B) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hsplit : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < t * m ∧ t * m ≤ y),
              χ ((t * m : ℕ) : ZMod f)
            = χ (t : ZMod f) * ∑ m ∈ Finset.Ioc (V / t) (y / t), χ (m : ZMod f) := by
          rw [filter_eq_Ioc V y t ht1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [chi_cast_mul χ t m]
        rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ‖χ (t : ZMod f)‖ * ‖∑ m ∈ Finset.Ioc (V / t) (y / t), χ (m : ZMod f)‖
            ≤ 1 * (2 * B) :=
              mul_le_mul (χ.norm_le_one _) (interval_char_le χ hχ hf (V / t) (y / t))
                (norm_nonneg _) (by norm_num)
          _ = 2 * B := one_mul _
    _ = (∑ t ∈ Finset.Icc 1 y, |typeICoeff U V t|) * (2 * B) := by rw [Finset.sum_mul]
    _ ≤ ((U : ℝ) * (V : ℝ) * Real.log (x : ℝ)) * (2 * B) :=
        mul_le_mul_of_nonneg_right hcoeffsum hB20
    _ ≤ 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) * B := by
        have h2UVB : (0 : ℝ) ≤ 2 * ((U : ℝ) * (V : ℝ)) * B :=
          mul_nonneg (mul_nonneg (by norm_num) hUVnn) hB0
        calc ((U : ℝ) * (V : ℝ) * Real.log (x : ℝ)) * (2 * B)
            = (2 * ((U : ℝ) * (V : ℝ)) * B) * Real.log (x : ℝ) := by ring
          _ ≤ (2 * ((U : ℝ) * (V : ℝ)) * B) * (1 + Real.log (x : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) h2UVB
          _ = 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) * B := by ring
open Classical in
theorem typeI_one_maxdisc_le {x U V Q : ℕ} (_hx : 2 ≤ x) (_hU : 1 ≤ U) (_hV : 1 ≤ V)
    (hQx : Q ≤ x) :
    ∑ f ∈ (Finset.Icc 1 Q).filter (2 ≤ ·), (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
            (fun y => ‖typeI₁ U V y χ‖)
      ≤ 3 * (U : ℝ) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 := by
  have hlogx0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hUnn : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
  have h1x0 : (0 : ℝ) ≤ 1 + Real.log (x : ℝ) := by linarith
  have perf : ∀ f ∈ (Finset.Icc 1 Q).filter (2 ≤ ·),
      (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
            (fun y => ‖typeI₁ U V y χ‖)
        ≤ 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by
    intro f hf'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf'
    obtain ⟨⟨hf1, hfQ⟩, hf2⟩ := hf'
    haveI : NeZero f := ⟨by omega⟩
    have hfx : (f : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_trans hfQ hQx)
    have hlogfx : Real.log (f : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < f)) hfx
    have hsqrt0 : 0 ≤ Real.sqrt (f : ℝ) := Real.sqrt_nonneg _
    have hc : (0 : ℝ)
        ≤ 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by positivity
    have hφpos : 0 < (f.totient : ℝ) := by
      have := Nat.totient_pos.mpr (by omega : 0 < f); exact_mod_cast this
    have hchar : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
        (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
            (fun y => ‖typeI₁ U V y χ‖)
          ≤ 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by
      intro χ hχmem
      have hχp : χ.IsPrimitive := (Finset.mem_filter.mp hχmem).2
      refine le_trans (typeI_one_char_le χ hχp hf2) ?_
      have h1f : 1 + Real.log (f : ℝ) ≤ 1 + Real.log (x : ℝ) := by linarith
      have hcoef : (0 : ℝ) ≤ 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) * Real.sqrt (f : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hUnn) h1x0) hsqrt0
      calc 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) *
              (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)))
          = (3 * (U : ℝ) * (1 + Real.log (x : ℝ)) * Real.sqrt (f : ℝ)) *
              (1 + Real.log (f : ℝ)) := by ring
        _ ≤ (3 * (U : ℝ) * (1 + Real.log (x : ℝ)) * Real.sqrt (f : ℝ)) * (1 + Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left h1f hcoef
        _ = 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by ring
    calc (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
              (fun y => ‖typeI₁ U V y χ‖)
        ≤ (1 / (f.totient : ℝ)) *
            (((Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)).card : ℝ) *
              (3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := Finset.sum_le_card_nsmul
            (Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
            (fun χ => (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
              (fun y => ‖typeI₁ U V y χ‖))
            (3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ)) hchar
          rwa [nsmul_eq_mul] at this
      _ ≤ (1 / (f.totient : ℝ)) *
            ((f.totient : ℝ) * (3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_primitive_le f) hc
      _ = 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by
          rw [one_div, inv_mul_cancel_left₀ hφpos.ne']
  refine le_trans (Finset.sum_le_sum perf) ?_
  rw [← Finset.mul_sum]
  calc 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 *
          ∑ f ∈ (Finset.Icc 1 Q).filter (2 ≤ ·), Real.sqrt (f : ℝ)
      ≤ 3 * (U : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * ∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => Real.sqrt_nonneg _)
    _ = 3 * (U : ℝ) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 := by
        ring
open Classical in
theorem typeI_two_maxdisc_le {x U V Q : ℕ} (_hx : 2 ≤ x) (_hU : 1 ≤ U) (_hV : 1 ≤ V)
    (hQx : Q ≤ x) :
    ∑ f ∈ (Finset.Icc 1 Q).filter (2 ≤ ·), (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
            (fun y => ‖typeI₂ U V y χ‖)
      ≤ 2 * ((U : ℝ) * (V : ℝ)) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) *
          (1 + Real.log (x : ℝ)) ^ 2 := by
  have hlogx0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hUVnn : (0 : ℝ) ≤ (U : ℝ) * (V : ℝ) := by positivity
  have h1x0 : (0 : ℝ) ≤ 1 + Real.log (x : ℝ) := by linarith
  have perf : ∀ f ∈ (Finset.Icc 1 Q).filter (2 ≤ ·),
      (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
            (fun y => ‖typeI₂ U V y χ‖)
        ≤ 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by
    intro f hf'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf'
    obtain ⟨⟨hf1, hfQ⟩, hf2⟩ := hf'
    haveI : NeZero f := ⟨by omega⟩
    have hfx : (f : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_trans hfQ hQx)
    have hlogfx : Real.log (f : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < f)) hfx
    have hsqrt0 : 0 ≤ Real.sqrt (f : ℝ) := Real.sqrt_nonneg _
    have hc : (0 : ℝ)
        ≤ 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by
      positivity
    have hφpos : 0 < (f.totient : ℝ) := by
      have := Nat.totient_pos.mpr (by omega : 0 < f); exact_mod_cast this
    have hchar : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
        (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
            (fun y => ‖typeI₂ U V y χ‖)
          ≤ 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by
      intro χ hχmem
      have hχp : χ.IsPrimitive := (Finset.mem_filter.mp hχmem).2
      refine le_trans (typeI_two_char_le χ hχp hf2) ?_
      have h1f : 1 + Real.log (f : ℝ) ≤ 1 + Real.log (x : ℝ) := by linarith
      have hcoef : (0 : ℝ) ≤ 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) * Real.sqrt (f : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hUVnn) h1x0) hsqrt0
      calc 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) *
              (Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)))
          = (2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) * Real.sqrt (f : ℝ)) *
              (1 + Real.log (f : ℝ)) := by ring
        _ ≤ (2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) * Real.sqrt (f : ℝ)) *
              (1 + Real.log (x : ℝ)) := mul_le_mul_of_nonneg_left h1f hcoef
        _ = 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by ring
    calc (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
              (fun y => ‖typeI₂ U V y χ‖)
        ≤ (1 / (f.totient : ℝ)) *
            (((Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)).card : ℝ) *
              (2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := Finset.sum_le_card_nsmul
            (Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
            (fun χ => (Finset.Icc 0 x).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le x))
              (fun y => ‖typeI₂ U V y χ‖))
            (2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ)) hchar
          rwa [nsmul_eq_mul] at this
      _ ≤ (1 / (f.totient : ℝ)) *
            ((f.totient : ℝ) *
              (2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_primitive_le f) hc
      _ = 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 * Real.sqrt (f : ℝ) := by
          rw [one_div, inv_mul_cancel_left₀ hφpos.ne']
  refine le_trans (Finset.sum_le_sum perf) ?_
  rw [← Finset.mul_sum]
  calc 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 *
          ∑ f ∈ (Finset.Icc 1 Q).filter (2 ≤ ·), Real.sqrt (f : ℝ)
      ≤ 2 * ((U : ℝ) * (V : ℝ)) * (1 + Real.log (x : ℝ)) ^ 2 *
          ∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => Real.sqrt_nonneg _)
    _ = 2 * ((U : ℝ) * (V : ℝ)) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) *
          (1 + Real.log (x : ℝ)) ^ 2 := by ring
end Salt.BV
end

-- Salt.BV.Completion
section
namespace Salt.BV
open scoped BigOperators
open Salt.LS
lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hk : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
      rw [hk, e_add, ih, pow_succ]
lemma e_intCast (r : ℤ) : e ((r : ℝ)) = 1 := by
  have h : e ((r : ℝ)) = Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold e; congr 1; push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I r
private lemma dist₁_neg_zero (x : ℝ) : dist₁ (-x) 0 = dist₁ x 0 := by
  have h : dist₁ (-x) 0 = dist₁ 0 x := by unfold dist₁; simp only [sub_zero, zero_sub]
  rw [h, dist₁_comm]
theorem sum_e_eq (H : ℕ) (hH : 0 < H) (r : ℤ) :
    ∑ h ∈ Finset.range H, e ((h : ℝ) * (r : ℝ) / (H : ℝ))
      = if (H : ℤ) ∣ r then (H : ℂ) else 0 := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hterm : ∀ h : ℕ, e ((h : ℝ) * (r : ℝ) / (H : ℝ)) = (e ((r : ℝ) / (H : ℝ))) ^ h := by
    intro h; rw [mul_div_assoc, e_nat_mul]
  simp_rw [hterm]
  have hpow : (e ((r : ℝ) / (H : ℝ))) ^ H = 1 := by
    rw [← e_nat_mul, show (H : ℝ) * ((r : ℝ) / (H : ℝ)) = (r : ℝ) from by field_simp, e_intCast]
  by_cases hd : (H : ℤ) ∣ r
  · rw [if_pos hd]
    obtain ⟨s, hs⟩ := hd
    have hζ : e ((r : ℝ) / (H : ℝ)) = 1 := by
      have hrs : (r : ℝ) / (H : ℝ) = (s : ℝ) := by rw [hs]; push_cast; field_simp
      rw [hrs, e_intCast]
    rw [hζ]; simp
  · rw [if_neg hd]
    have hζne : e ((r : ℝ) / (H : ℝ)) ≠ 1 := by
      intro hζ
      apply hd
      have hd0 : dist₁ ((r : ℝ) / (H : ℝ)) 0 = 0 := by
        have hc := chord ((r : ℝ) / (H : ℝ))
        rw [hζ, sub_self, norm_zero] at hc
        have := dist₁_nonneg ((r : ℝ) / (H : ℝ)) 0
        linarith
      obtain ⟨m, hm⟩ := (dist₁_eq_zero_iff ((r : ℝ) / (H : ℝ)) 0).mp hd0
      rw [sub_zero] at hm
      have hrmR : (r : ℝ) = (H : ℝ) * (m : ℝ) := by rw [← hm]; field_simp
      have hrm : r = H * m := by exact_mod_cast hrmR
      exact ⟨m, hrm⟩
    rw [geom_sum_eq hζne H, hpow, sub_self, zero_div]
private lemma dvd_sub_eq_of_bounds {H n k : ℕ} (hn1 : 1 ≤ n) (hnH : n ≤ H)
    (hk1 : 1 ≤ k) (hkH : k ≤ H) :
    ((H : ℤ) ∣ ((n : ℤ) - (k : ℤ))) ↔ n = k := by
  constructor
  · intro hdvd
    have hn1' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
    have hnH' : (n : ℤ) ≤ (H : ℤ) := by exact_mod_cast hnH
    have hk1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    have hkH' : (k : ℤ) ≤ (H : ℤ) := by exact_mod_cast hkH
    rcases lt_trichotomy ((n : ℤ) - (k : ℤ)) 0 with hlt | heq | hgt
    · exfalso
      have hle := Int.le_of_dvd (by linarith : (0 : ℤ) < -((n : ℤ) - (k : ℤ))) (dvd_neg.mpr hdvd)
      omega
    · omega
    · exfalso
      have hle := Int.le_of_dvd hgt hdvd
      omega
  · intro h; subst h; simp
noncomputable def fourierCutoff (H Z h : ℕ) : ℂ :=
  (1 / (H : ℂ)) * ∑ k ∈ Finset.Icc 1 Z, e (-((h : ℝ) * (k : ℝ)) / (H : ℝ))
theorem fourierCutoff_indicator (H Z n : ℕ) (hH : 0 < H) (hn1 : 1 ≤ n) (hnH : n ≤ H)
    (hZH : Z ≤ H) :
    (if n ≤ Z then (1 : ℂ) else 0)
      = ∑ h ∈ Finset.range H, fourierCutoff H Z h * e ((h : ℝ) * (n : ℝ) / (H : ℝ)) := by
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  symm
  have hcomb : ∀ h k : ℕ,
      e (-((h : ℝ) * (k : ℝ)) / (H : ℝ)) * e ((h : ℝ) * (n : ℝ) / (H : ℝ))
        = e ((h : ℝ) * (((n : ℤ) - (k : ℤ) : ℤ) : ℝ) / (H : ℝ)) := by
    intro h k
    rw [← e_add]; congr 1; push_cast; ring
  calc ∑ h ∈ Finset.range H, fourierCutoff H Z h * e ((h : ℝ) * (n : ℝ) / (H : ℝ))
      = ∑ h ∈ Finset.range H, ∑ k ∈ Finset.Icc 1 Z,
          (1 / (H : ℂ)) * e ((h : ℝ) * (((n : ℤ) - (k : ℤ) : ℤ) : ℝ) / (H : ℝ)) := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        unfold fourierCutoff
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hcomb h k]
    _ = ∑ k ∈ Finset.Icc 1 Z, ∑ h ∈ Finset.range H,
          (1 / (H : ℂ)) * e ((h : ℝ) * (((n : ℤ) - (k : ℤ) : ℤ) : ℝ) / (H : ℝ)) := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 Z, (1 / (H : ℂ)) *
          (if (H : ℤ) ∣ ((n : ℤ) - (k : ℤ)) then (H : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.mul_sum, sum_e_eq H hH ((n : ℤ) - (k : ℤ))]
    _ = ∑ k ∈ Finset.Icc 1 Z, (if (H : ℤ) ∣ ((n : ℤ) - (k : ℤ)) then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hdv : (H : ℤ) ∣ ((n : ℤ) - (k : ℤ))
        · rw [if_pos hdv, if_pos hdv, one_div, inv_mul_cancel₀ hHC]
        · rw [if_neg hdv, if_neg hdv, mul_zero]
    _ = ∑ k ∈ Finset.Icc 1 Z, (if n = k then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        have hkH : k ≤ H := le_trans hk.2 hZH
        by_cases hnk : n = k
        · rw [if_pos hnk, if_pos (show (H : ℤ) ∣ ((n : ℤ) - (k : ℤ)) from by rw [hnk]; simp)]
        · have hnd : ¬ (H : ℤ) ∣ ((n : ℤ) - (k : ℤ)) :=
            fun hdv => hnk ((dvd_sub_eq_of_bounds hn1 hnH hk.1 hkH).mp hdv)
          rw [if_neg hnd, if_neg hnk]
    _ = (if n ≤ Z then (1 : ℂ) else 0) := by
        rw [Finset.sum_ite_eq (Finset.Icc 1 Z) n (fun _ => (1 : ℂ))]
        by_cases hnz : n ≤ Z
        · rw [if_pos hnz, if_pos (Finset.mem_Icc.mpr ⟨hn1, hnz⟩)]
        · rw [if_neg hnz, if_neg (fun hmem => hnz (Finset.mem_Icc.mp hmem).2)]
theorem norm_fourierCutoff_le (H Z h : ℕ) (hh1 : 1 ≤ h) (hhH : h < H) :
    ‖fourierCutoff H Z h‖ ≤ (1 / (H : ℝ)) * (1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0)) := by
  unfold fourierCutoff
  rw [norm_mul]
  have hnorm1 : ‖(1 / (H : ℂ))‖ = 1 / (H : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hnorm1]
  have hterm : ∀ k : ℕ,
      e (-((h : ℝ) * (k : ℝ)) / (H : ℝ)) = (e (-((h : ℝ) / (H : ℝ)))) ^ k := by
    intro k; rw [← e_nat_mul]; congr 1; ring
  have hsum : ‖∑ k ∈ Finset.Icc 1 Z, e (-((h : ℝ) * (k : ℝ)) / (H : ℝ))‖
      ≤ 1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0) := by
    simp_rw [hterm]
    have hfactor : (∑ k ∈ Finset.Icc 1 Z, (e (-((h : ℝ) / (H : ℝ)))) ^ k)
        = e (-((h : ℝ) / (H : ℝ))) * ∑ j ∈ Finset.range Z, (e (-((h : ℝ) / (H : ℝ)))) ^ j := by
      have hIcc : Finset.Icc 1 Z = Finset.Ico 1 (Z + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_add, pow_one]
    rw [hfactor, norm_mul, norm_e, one_mul]
    have hdθ : 0 < dist₁ (-((h : ℝ) / (H : ℝ))) 0 := by
      rw [dist₁_neg_zero]; exact dist_pos H h hh1 hhH
    have hb := geom_e_bound (-((h : ℝ) / (H : ℝ))) Z hdθ
    rwa [dist₁_neg_zero] at hb
  exact mul_le_mul_of_nonneg_left hsum (by positivity)
private lemma norm_fourierCutoff_zero_le (H Z : ℕ) (hH : 0 < H) (hZH : Z ≤ H) :
    ‖fourierCutoff H Z 0‖ ≤ 1 := by
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hval : fourierCutoff H Z 0 = (Z : ℂ) / (H : ℂ) := by
    unfold fourierCutoff
    simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, e_zero, Finset.sum_const,
               Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    ring
  rw [hval, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hHR]
  exact_mod_cast hZH
theorem sum_norm_fourierCutoff_le (H Z : ℕ) (hH : 0 < H) (hZH : Z ≤ H) :
    ∑ h ∈ Finset.range H, ‖fourierCutoff H Z h‖ ≤ 2 + Real.log H := by
  rcases lt_or_ge H 2 with hH1 | hH2
  ·
    have hHeq : H = 1 := by omega
    subst hHeq
    rw [Finset.range_one, Finset.sum_singleton]
    have hb := norm_fourierCutoff_zero_le 1 Z (by norm_num) hZH
    simp only [Nat.cast_one, Real.log_one]
    linarith [hb]
  · have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
    have hbound : ∀ h ∈ Finset.range H, ‖fourierCutoff H Z h‖
        ≤ (if h = 0 then (1 : ℝ) else (1 / (H : ℝ)) * (1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0))) := by
      intro h hh
      rw [Finset.mem_range] at hh
      by_cases h0 : h = 0
      · rw [if_pos h0, h0]
        exact norm_fourierCutoff_zero_le H Z hH hZH
      · rw [if_neg h0]
        exact norm_fourierCutoff_le H Z h (Nat.one_le_iff_ne_zero.mpr h0) hh
    calc ∑ h ∈ Finset.range H, ‖fourierCutoff H Z h‖
        ≤ ∑ h ∈ Finset.range H,
            (if h = 0 then (1 : ℝ) else (1 / (H : ℝ)) * (1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0))) :=
          Finset.sum_le_sum hbound
      _ = 1 + (1 / (H : ℝ)) *
            ∑ h ∈ Finset.range H,
              (if h = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0)) := by
          have hpt : ∀ h : ℕ,
              (if h = 0 then (1 : ℝ) else (1 / (H : ℝ)) * (1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0)))
                = (if h = 0 then (1 : ℝ) else 0)
                  + (1 / (H : ℝ)) *
                    (if h = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0)) := by
            intro h; by_cases h0 : h = 0 <;> simp [h0]
          rw [Finset.sum_congr rfl (fun h _ => hpt h), Finset.sum_add_distrib, ← Finset.mul_sum]
          have hone : ∑ h ∈ Finset.range H, (if h = 0 then (1 : ℝ) else 0) = 1 := by
            simp [hH]
          rw [hone]
      _ ≤ 1 + (1 / (H : ℝ)) * ((H : ℝ) * (1 + Real.log H)) := by
          have hstep := mul_le_mul_of_nonneg_left (sum_H_le H hH2)
            (by positivity : (0 : ℝ) ≤ 1 / (H : ℝ))
          linarith [hstep]
      _ = 2 + Real.log H := by
          rw [← mul_assoc, one_div, inv_mul_cancel₀ hHne, one_mul]; ring
theorem bilinear_factorization {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℕ → ℂ) (Y M H : ℕ) (hH : 0 < H) :
    (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 H).filter (fun n => m * n ≤ Y),
        a m * b n * χ ((m * n : ℕ) : ZMod q))
      = ∑ h ∈ Finset.range H,
          (∑ m ∈ Finset.Icc 1 M,
              a m * fourierCutoff H (min (Y / m) H) h * χ ((m : ℕ) : ZMod q))
            * (∑ n ∈ Finset.Icc 1 H,
                b n * e ((h : ℝ) * (n : ℝ) / (H : ℝ)) * χ ((n : ℕ) : ZMod q)) := by
  have hstep :
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 H).filter (fun n => m * n ≤ Y),
          a m * b n * χ ((m * n : ℕ) : ZMod q))
        = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 H, ∑ h ∈ Finset.range H,
            (a m * fourierCutoff H (min (Y / m) H) h * χ ((m : ℕ) : ZMod q))
              * (b n * e ((h : ℝ) * (n : ℝ) / (H : ℝ)) * χ ((n : ℕ) : ZMod q)) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_Icc] at hm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    have hZle : min (Y / m) H ≤ H := min_le_right _ _
    have hequiv : (m * n ≤ Y) ↔ (n ≤ min (Y / m) H) := by
      rw [le_min_iff, Nat.le_div_iff_mul_le hm.1]
      constructor
      · intro h; exact ⟨by rw [mul_comm]; exact h, hn.2⟩
      · intro h; rw [mul_comm]; exact h.1
    have hind : (if m * n ≤ Y then (a m * b n * χ ((m * n : ℕ) : ZMod q)) else 0)
        = (∑ h ∈ Finset.range H,
              fourierCutoff H (min (Y / m) H) h * e ((h : ℝ) * (n : ℝ) / (H : ℝ)))
            * (a m * b n * χ ((m * n : ℕ) : ZMod q)) := by
      rw [← fourierCutoff_indicator H (min (Y / m) H) n hH hn.1 hn.2 hZle]
      by_cases hc : m * n ≤ Y
      · rw [if_pos hc, if_pos (hequiv.mp hc), one_mul]
      · rw [if_neg hc, if_neg (fun hh => hc (hequiv.mpr hh)), zero_mul]
    rw [hind, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [chi_cast_mul]
    ring
  rw [hstep, Finset.sum_congr rfl (fun m _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.sum_mul_sum (Finset.Icc 1 M) (Finset.Icc 1 H)
        (fun m => a m * fourierCutoff H (min (Y / m) H) h * χ ((m : ℕ) : ZMod q))
        (fun n => b n * e ((h : ℝ) * (n : ℝ) / (H : ℝ)) * χ ((n : ℕ) : ZMod q))]
end Salt.BV
end

-- Salt.LS.Parseval
section
namespace Salt.LS
open scoped BigOperators
open intervalIntegral MeasureTheory
theorem integral_e_int (k : ℤ) :
    (∫ α in (0:ℝ)..1, e ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) Complex.I_ne_zero) h2
    have hrw : (∫ α in (0:ℝ)..1, e ((k : ℝ) * α))
        = ∫ α in (0:ℝ)..1, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * α) := by
      apply intervalIntegral.integral_congr
      intro α _
      unfold e
      exact congrArg Complex.exp (by push_cast; ring)
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hrw, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp,
      sub_self, zero_div]
theorem integral_e_mul_conj (n m : ℕ) :
    (∫ α in (0:ℝ)..1, e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))
      = if n = m then 1 else 0 := by
  have step : ∀ α : ℝ,
      e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))
        = e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [conj_e, ← e_add]
    congr 1
    push_cast; ring
  have hcongr : (∫ α in (0:ℝ)..1, e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))
      = ∫ α in (0:ℝ)..1, e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) :=
    intervalIntegral.integral_congr (fun α _ => step α)
  rw [hcongr, integral_e_int]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hne : ((n : ℤ) - (m : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    rw [if_neg hne, if_neg hnm]
theorem parseval (N : ℕ) (a : ℕ → ℂ) :
    (∫ α in (0:ℝ)..1, ‖expSum N a α‖ ^ 2) = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have pt : ∀ α : ℝ, ((‖expSum N a α‖ ^ 2 : ℝ) : ℂ)
      = expSum N a α * (starRingEnd ℂ) (expSum N a α) := by
    intro α
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have expand : ∀ α : ℝ, expSum N a α * (starRingEnd ℂ) (expSum N a α)
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (a n * (starRingEnd ℂ) (a m))
            * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
    intro α
    unfold expSum
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    rw [map_mul]; ring
  have cont2 : ∀ n ∈ Finset.range N, ∀ m ∈ Finset.range N,
      Continuous (fun α : ℝ => (a n * (starRingEnd ℂ) (a m))
        * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))) := by
    intro n _ m _; unfold e; fun_prop
  have cont1 : ∀ n ∈ Finset.range N,
      Continuous (fun α : ℝ => ∑ m ∈ Finset.range N,
        (a n * (starRingEnd ℂ) (a m))
          * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α)))) := by
    intro n hn
    apply continuous_finsetSum
    intro m hm
    exact cont2 n hn m hm
  have key : ((∫ α in (0:ℝ)..1, ‖expSum N a α‖ ^ 2 : ℝ) : ℂ)
      = ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    calc (∫ α in (0:ℝ)..1, ((‖expSum N a α‖ ^ 2 : ℝ) : ℂ))
        = ∫ α in (0:ℝ)..1, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (a n * (starRingEnd ℂ) (a m))
              * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
          simp_rw [pt, expand]
      _ = ∑ n ∈ Finset.range N, ∫ α in (0:ℝ)..1, ∑ m ∈ Finset.range N,
            (a n * (starRingEnd ℂ) (a m))
              * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
          rw [intervalIntegral.integral_finsetSum]
          intro n hn; exact (cont1 n hn).intervalIntegrable 0 1
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, ∫ α in (0:ℝ)..1,
            (a n * (starRingEnd ℂ) (a m))
              * (e ((n : ℝ) * α) * (starRingEnd ℂ) (e ((m : ℝ) * α))) := by
          apply Finset.sum_congr rfl; intro n _
          rw [intervalIntegral.integral_finsetSum]
          intro m hm; exact (cont2 n (by assumption) m hm).intervalIntegrable 0 1
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (a n * (starRingEnd ℂ) (a m)) * (if n = m then 1 else 0) := by
          apply Finset.sum_congr rfl; intro n _
          apply Finset.sum_congr rfl; intro m _
          rw [intervalIntegral.integral_const_mul, integral_e_mul_conj]
      _ = ∑ n ∈ Finset.range N, a n * (starRingEnd ℂ) (a n) := by
          apply Finset.sum_congr rfl; intro n hn
          rw [Finset.sum_eq_single n]
          · rw [if_pos rfl, mul_one]
          · intro m _ hmn; rw [if_neg (fun h => hmn h.symm), mul_zero]
          · intro hn'; exact absurd hn hn'
      _ = ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl; intro n _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast key
end Salt.LS
end

-- Salt.LS.Deriv
section
namespace Salt.LS
open scoped BigOperators
open Complex MeasureTheory
noncomputable def twist (a : ℕ → ℂ) (n : ℕ) : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) * a n
lemma hasDerivAt_expSum_term (a : ℕ → ℂ) (n : ℕ) (α : ℝ) :
    HasDerivAt (fun α : ℝ => a n * e ((n : ℝ) * α)) (twist a n * e ((n : ℝ) * α)) α := by
  set C : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) with hCdef
  have hval : e ((n : ℝ) * α) = Complex.exp (C * (α : ℂ)) := by
    unfold e; rw [hCdef]; push_cast; ring_nf
  have hfun : (fun α : ℝ => e ((n : ℝ) * α)) = fun α : ℝ => Complex.exp (C * (α : ℂ)) := by
    funext β; unfold e; rw [hCdef]; push_cast; ring_nf
  have h1 : HasDerivAt (fun α : ℝ => ((α : ℂ))) 1 α := by
    simpa using (hasDerivAt_id α).ofReal_comp
  have h2 : HasDerivAt (fun α : ℝ => C * (α : ℂ)) (C * 1) α := h1.const_mul _
  have h3 : HasDerivAt (fun α : ℝ => Complex.exp (C * (α : ℂ)))
      (Complex.exp (C * (α : ℂ)) * (C * 1)) α := h2.cexp
  have he : HasDerivAt (fun α : ℝ => e ((n : ℝ) * α)) (C * e ((n : ℝ) * α)) α := by
    rw [hfun, hval]; convert h3 using 1; ring
  have hmul := he.const_mul (a n)
  have hval2 : a n * (C * e ((n : ℝ) * α)) = twist a n * e ((n : ℝ) * α) := by
    rw [hCdef, twist]; ring
  rw [hval2] at hmul
  exact hmul
theorem hasDerivAt_expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    HasDerivAt (expSum N a) (expSum N (twist a) α) α := by
  have h := HasDerivAt.sum (u := Finset.range N)
    (A := fun n => fun α : ℝ => a n * e ((n : ℝ) * α))
    (A' := fun n => twist a n * e ((n : ℝ) * α))
    (fun n _ => hasDerivAt_expSum_term a n α)
  have hfun : expSum N a = ∑ n ∈ Finset.range N, fun α : ℝ => a n * e ((n : ℝ) * α) := by
    funext α; rw [Finset.sum_apply]; rfl
  rw [hfun]
  exact h
theorem deriv_expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    deriv (expSum N a) α = expSum N (twist a) α :=
  (hasDerivAt_expSum N a α).deriv
lemma contDiff_expSum_term (a : ℕ → ℂ) (n : ℕ) :
    ContDiff ℝ 1 (fun α : ℝ => a n * e ((n : ℝ) * α)) := by
  have hfun : (fun α : ℝ => a n * e ((n : ℝ) * α))
      = fun α : ℝ => a n * Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (α : ℂ)) := by
    funext β; unfold e; push_cast; ring_nf
  rw [hfun]
  have hof : ContDiff ℝ 1 (fun α : ℝ => (α : ℂ)) := Complex.ofRealCLM.contDiff
  exact contDiff_const.mul ((Complex.contDiff_exp).comp (contDiff_const.mul hof))
theorem contDiff_expSum (N : ℕ) (a : ℕ → ℂ) : ContDiff ℝ 1 (expSum N a) := by
  unfold expSum
  exact ContDiff.sum (fun n _ => contDiff_expSum_term a n)
lemma continuous_deriv_expSum (N : ℕ) (a : ℕ → ℂ) :
    Continuous (deriv (expSum N a)) := by
  have : deriv (expSum N a) = expSum N (twist a) := by
    funext α; exact deriv_expSum N a α
  rw [this]; exact continuous_expSum N (twist a)
lemma norm_twist_sq (a : ℕ → ℂ) (n : ℕ) :
    ‖twist a n‖ ^ 2 = 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ‖a n‖ ^ 2 := by
  unfold twist
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  rw [show ‖(2 : ℂ)‖ = 2 from by norm_num, Complex.norm_real, Complex.norm_I,
    Complex.norm_natCast, Real.norm_of_nonneg Real.pi_pos.le]
  ring
theorem integral_norm_deriv_sq_le (N : ℕ) (a : ℕ → ℂ) :
    (∫ α in (0:ℝ)..1, ‖deriv (expSum N a) α‖ ^ 2)
      ≤ (2 * Real.pi * N) ^ 2 * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have hrw : (∫ α in (0:ℝ)..1, ‖deriv (expSum N a) α‖ ^ 2)
      = ∑ n ∈ Finset.range N, ‖twist a n‖ ^ 2 := by
    rw [show (fun α => ‖deriv (expSum N a) α‖ ^ 2)
          = (fun α => ‖expSum N (twist a) α‖ ^ 2) from by
        funext α; rw [deriv_expSum]]
    exact parseval N (twist a)
  rw [hrw]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_twist_sq]
  have hnN : (n : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.mem_range.mp hn).le
  have hsq : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    nlinarith only [hnN, (Nat.cast_nonneg _ : 0 ≤ ↑N), (Nat.cast_nonneg _ : 0 ≤ ↑n)]
  have hcoef : 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 ≤ (2 * Real.pi * N) ^ 2 := by
    have hexp : (2 * Real.pi * N) ^ 2 = 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by ring
    rw [hexp]
    nlinarith only [hsq, sq_nonneg Real.pi]
  calc 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ‖a n‖ ^ 2
      ≤ (2 * Real.pi * N) ^ 2 * ‖a n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right hcoef (by positivity)
end Salt.LS
end

-- Salt.LS.Spacing
section
namespace Salt.LS
open scoped BigOperators
open MeasureTheory intervalIntegral Set
def Spaced {R : ℕ} (δ : ℝ) (α : Fin R → ℝ) : Prop :=
  ∀ r s, r ≠ s → δ ≤ dist₁ (α r) (α s)
theorem periodic_add_int {g : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x) (n : ℤ) (t : ℝ) :
    g (t + (n : ℝ)) = g t := by
  refine Int.induction_on n ?_ ?_ ?_
  · simp
  · intro k ih
    push_cast at ih ⊢
    rw [show t + ((k : ℝ) + 1) = (t + (k : ℝ)) + 1 by ring, hper]
    exact ih
  · intro k ih
    push_cast at ih ⊢
    have hh := hper (t + (-(k : ℝ)) - 1)
    rw [show t + (-(k : ℝ)) - 1 + 1 = t + (-(k : ℝ)) by ring] at hh
    rw [show t + (-(k : ℝ) - 1) = t + (-(k : ℝ)) - 1 by ring, ← hh]
    exact ih
theorem intervalIntegral_add_intCast {g : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x)
    (n : ℤ) (x y : ℝ) :
    (∫ t in (x + (n : ℝ))..(y + (n : ℝ)), g t) = ∫ t in x..y, g t := by
  rw [← intervalIntegral.integral_comp_add_right g (n : ℝ)]
  exact intervalIntegral.integral_congr (fun t _ => periodic_add_int hper n t)
theorem dist₁_fract (x y : ℝ) : dist₁ (Int.fract x) (Int.fract y) = dist₁ x y := by
  have hx : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by
    have h := Int.fract_add_floor x; push_cast; linarith
  have hy : Int.fract y = y + ((-⌊y⌋ : ℤ) : ℝ) := by
    have h := Int.fract_add_floor y; push_cast; linarith
  rw [hx, hy, dist₁_add_int_left, dist₁_add_int_right]
theorem dist₁_le_sub_int (x y : ℝ) (k : ℤ) : dist₁ x y ≤ |x - y - (k : ℝ)| := by
  unfold dist₁
  exact round_le (x - y) k
theorem sum_integral_le_period {R : ℕ} {δ : ℝ} {α : Fin R → ℝ} (g : ℝ → ℝ)
    (hper : ∀ x, g (x + 1) = g x) (hg : ∀ x, 0 ≤ g x) (hcont : Continuous g)
    (hsp : Spaced δ α) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), g t ≤ ∫ t in (0:ℝ)..1, g t := by
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hg t)
  set β : Fin R → ℝ := fun r => Int.fract (α r) with hβ
  have hβr : ∀ r, β r = Int.fract (α r) := fun r => rfl
  have hβ_nonneg : ∀ r, 0 ≤ β r := fun r => by rw [hβr]; exact Int.fract_nonneg _
  have hβ_lt : ∀ r, β r < 1 := fun r => by rw [hβr]; exact Int.fract_lt_one _
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hm0⟩ := Finset.exists_mem_eq_inf' hne β
  set m : ℝ := Finset.univ.inf' hne β with hm
  set a : ℝ := m - δ / 2 with ha
  have hm_le : ∀ r, m ≤ β r := fun r => Finset.inf'_le β (Finset.mem_univ r)
  have hm_nonneg : 0 ≤ m := by rw [hm0]; exact hβ_nonneg r₀
  have hstep1 : ∀ r, (∫ t in (α r - δ / 2)..(α r + δ / 2), g t)
      = ∫ t in (β r - δ / 2)..(β r + δ / 2), g t := by
    intro r
    have hfr := Int.fract_add_floor (α r)
    have e1 : α r - δ / 2 = (β r - δ / 2) + ((⌊α r⌋ : ℤ) : ℝ) := by rw [hβr]; linarith
    have e2 : α r + δ / 2 = (β r + δ / 2) + ((⌊α r⌋ : ℤ) : ℝ) := by rw [hβr]; linarith
    rw [e1, e2, intervalIntegral_add_intCast hper ⌊α r⌋]
  have hle_int : ∀ r, β r - δ / 2 ≤ β r + δ / 2 := fun r => by linarith
  have hstep2 : ∀ r, (∫ t in (β r - δ / 2)..(β r + δ / 2), g t)
      = ∫ t in Ioc (β r - δ / 2) (β r + δ / 2), g t := fun r =>
    intervalIntegral.integral_of_le (hle_int r)
  have hdisj : Pairwise (Function.onFun Disjoint (fun r => Ioc (β r - δ / 2) (β r + δ / 2))) := by
    intro r s hrs
    rw [Function.onFun, Set.disjoint_left]
    intro x hxr hxs
    have habs : |β r - β s| < δ := by
      rw [abs_lt]
      exact ⟨by have := hxs.1; have := hxr.2; linarith,
             by have := hxr.1; have := hxs.2; linarith⟩
    have hd1 : dist₁ (β r) (β s) < δ := lt_of_le_of_lt (dist₁_le_abs _ _) habs
    have heq : dist₁ (β r) (β s) = dist₁ (α r) (α s) := by rw [hβr, hβr]; exact dist₁_fract _ _
    have := hsp r s hrs
    linarith [heq ▸ hd1]
  have hsub : ∀ r, Ioc (β r - δ / 2) (β r + δ / 2) ⊆ Ioc a (a + 1) := by
    intro r
    have hbr : β r ≤ m + 1 - δ := by
      by_cases hr : r = r₀
      · subst hr; rw [← hm0]; linarith
      · have hβr0 : β r₀ = m := hm0.symm
        have hd : δ ≤ dist₁ (β r) (β r₀) := by
          rw [hβr, hβr, dist₁_fract]; exact hsp r r₀ hr
        have hle : dist₁ (β r) (β r₀) ≤ |β r - β r₀ - 1| := by
          simpa using dist₁_le_sub_int (β r) (β r₀) 1
        have hneg : β r - β r₀ - 1 ≤ 0 := by
          rw [hβr0]; have := hβ_lt r; linarith [hm_nonneg]
        rw [abs_of_nonpos hneg] at hle
        have hcomb : δ ≤ -(β r - β r₀ - 1) := le_trans hd hle
        rw [hβr0] at hcomb
        linarith
    apply Ioc_subset_Ioc
    · rw [ha]; linarith [hm_le r]
    · rw [ha]; linarith
  have hint_win : IntegrableOn g (Ioc a (a + 1)) := hcont.integrableOn_Ioc
  have hint_union : IntegrableOn g (⋃ r, Ioc (β r - δ / 2) (β r + δ / 2)) :=
    hint_win.mono_set (iUnion_subset hsub)
  calc ∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), g t
      = ∑ r, ∫ t in Ioc (β r - δ / 2) (β r + δ / 2), g t := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hstep1 r, hstep2 r]
    _ = ∫ t in ⋃ r, Ioc (β r - δ / 2) (β r + δ / 2), g t := by
        rw [MeasureTheory.integral_iUnion (fun r => measurableSet_Ioc) hdisj hint_union,
          tsum_fintype]
    _ ≤ ∫ t in Ioc a (a + 1), g t := by
        refine setIntegral_mono_set hint_win ?_ (iUnion_subset hsub).eventuallyLE
        exact Filter.Eventually.of_forall (fun t => hg t)
    _ = ∫ t in a..(a + 1), g t := (intervalIntegral.integral_of_le (by linarith)).symm
    _ = ∫ t in (0:ℝ)..1, g t := by
        have hp : Function.Periodic g 1 := hper
        simpa using hp.intervalIntegral_add_eq a 0
end Salt.LS
end

-- Salt.LS.Gallagher
section
namespace Salt.LS
open MeasureTheory intervalIntegral Set
theorem gallagher_pointwise {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {δ : ℝ} (hδ : 0 < δ)
    (t₀ : ℝ) :
    ‖f t₀‖ ^ 2
      ≤ δ⁻¹ * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2)
        + 2 * ∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ * ‖deriv f t‖ := by
  set c := t₀ - δ / 2 with hc_def
  set d := t₀ + δ / 2 with hd_def
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hcd : c ≤ d := by rw [hc_def, hd_def]; linarith
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv_one
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * inner ℝ (f s) (deriv f s)) s :=
    fun s => (hdiff s).hasDerivAt.norm_sq
  have hcont_g : Continuous (fun s : ℝ => 2 * inner ℝ (f s) (deriv f s)) := by fun_prop
  have hcont_k : Continuous (fun s : ℝ => 2 * (‖f s‖ * ‖deriv f s‖)) := by fun_prop
  have hCS : ∀ s : ℝ, ‖2 * inner ℝ (f s) (deriv f s)‖ ≤ 2 * (‖f s‖ * ‖deriv f s‖) := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
    have := abs_real_inner_le_norm (f s) (deriv f s)
    linarith
  set K := ∫ s in c..d, 2 * (‖f s‖ * ‖deriv f s‖) with hK_def
  have core : ∀ u ∈ Icc c d, ‖f t₀‖ ^ 2 - ‖f u‖ ^ 2 ≤ K := by
    intro u hu
    have ht₀ : t₀ ∈ Icc c d := ⟨by rw [hc_def]; linarith, by rw [hd_def]; linarith⟩
    have hFTC : (∫ s in u..t₀, 2 * inner ℝ (f s) (deriv f s)) = ‖f t₀‖ ^ 2 - ‖f u‖ ^ 2 :=
      integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont_g.intervalIntegrable u t₀)
    have hsub : Set.uIoc u t₀ ⊆ Icc c d :=
      Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc (le_inf hu.1 ht₀.1) (sup_le hu.2 ht₀.2))
    rw [← hFTC]
    calc (∫ s in u..t₀, 2 * inner ℝ (f s) (deriv f s))
        ≤ ‖∫ s in u..t₀, 2 * inner ℝ (f s) (deriv f s)‖ := Real.le_norm_self _
      _ ≤ ∫ s in Set.uIoc u t₀, ‖2 * inner ℝ (f s) (deriv f s)‖ :=
          norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.uIoc u t₀, 2 * (‖f s‖ * ‖deriv f s‖) :=
          setIntegral_mono_on hcont_g.norm.integrableOn_uIoc hcont_k.integrableOn_uIoc
            measurableSet_uIoc (fun s _ => hCS s)
      _ ≤ ∫ s in Icc c d, 2 * (‖f s‖ * ‖deriv f s‖) :=
          setIntegral_mono_set hcont_k.integrableOn_Icc
            (Filter.Eventually.of_forall (fun s => by positivity)) hsub.eventuallyLE
      _ = K := by
          rw [hK_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hcd]
  have hintegrated : δ * ‖f t₀‖ ^ 2 ≤ (∫ u in c..d, ‖f u‖ ^ 2) + δ * K := by
    have hii : IntervalIntegrable (fun u => ‖f u‖ ^ 2) volume c d :=
      (hcont_f.norm.pow 2).intervalIntegrable c d
    have hle : (∫ _u in c..d, ‖f t₀‖ ^ 2) ≤ ∫ u in c..d, (‖f u‖ ^ 2 + K) :=
      intervalIntegral.integral_mono_on hcd intervalIntegrable_const
        (hii.add intervalIntegrable_const)
        (fun u hu => by have := core u hu; linarith)
    rw [intervalIntegral.integral_add hii intervalIntegrable_const] at hle
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [show d - c = δ from by rw [hc_def, hd_def]; ring] at hle
    exact hle
  have hK : K = 2 * ∫ t in c..d, ‖f t‖ * ‖deriv f t‖ := by
    rw [hK_def, intervalIntegral.integral_const_mul]
  rw [hK] at hintegrated
  have hinv : (0 : ℝ) < δ⁻¹ := inv_pos.mpr hδ
  have key2 : ‖f t₀‖ ^ 2 ≤ δ⁻¹ * (δ * ‖f t₀‖ ^ 2) := by
    rw [← mul_assoc, inv_mul_cancel₀ hδ0, one_mul]
  refine key2.trans ?_
  calc δ⁻¹ * (δ * ‖f t₀‖ ^ 2)
      ≤ δ⁻¹ * ((∫ u in c..d, ‖f u‖ ^ 2) + δ * (2 * ∫ t in c..d, ‖f t‖ * ‖deriv f t‖)) :=
        mul_le_mul_of_nonneg_left hintegrated (le_of_lt hinv)
    _ = δ⁻¹ * (∫ t in c..d, ‖f t‖ ^ 2) + 2 * ∫ t in c..d, ‖f t‖ * ‖deriv f t‖ := by
        rw [mul_add]
        congr 1
        rw [← mul_assoc, inv_mul_cancel₀ hδ0, one_mul]
end Salt.LS
end

-- Salt.LS.AnalyticLS
section
namespace Salt.LS
open scoped BigOperators
open MeasureTheory intervalIntegral Complex
lemma e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  have h : e ((n : ℝ)) = Complex.exp (((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    unfold e; push_cast; ring_nf
  rw [h, Complex.exp_int_mul_two_pi_mul_I]
lemma expSum_add_one (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    expSum N a (α + 1) = expSum N a α := by
  unfold expSum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℝ) from by ring, e_add, e_natCast, mul_one]
lemma deriv_expSum_add_one (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    deriv (expSum N a) (α + 1) = deriv (expSum N a) α := by
  rw [deriv_expSum, deriv_expSum]
  exact expSum_add_one N (twist a) α
theorem analytic_LS {R N : ℕ} {δ : ℝ} {α : Fin R → ℝ} (a : ℕ → ℂ)
    (hsp : Spaced δ α) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ‖expSum N a (α r)‖ ^ 2 ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [expSum]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set P : ℝ := ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 with hP
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  set S : ℝ → ℂ := expSum N a with hS
  have hcontS : Continuous S := continuous_expSum N a
  have hcontDS : Continuous (deriv S) := continuous_deriv_expSum N a
  have hC1 : ContDiff ℝ 1 S := contDiff_expSum N a
  have hg1_per : ∀ x, ‖S (x + 1)‖ ^ 2 = ‖S x‖ ^ 2 := by
    intro x; simp only [hS, expSum_add_one]
  have hg1_nonneg : ∀ x, 0 ≤ ‖S x‖ ^ 2 := fun x => sq_nonneg _
  have hg1_cont : Continuous (fun t => ‖S t‖ ^ 2) := hcontS.norm.pow 2
  have hg2_per : ∀ x, ‖S (x + 1)‖ * ‖deriv S (x + 1)‖ = ‖S x‖ * ‖deriv S x‖ := by
    intro x; simp only [hS]; rw [expSum_add_one, deriv_expSum_add_one]
  have hg2_nonneg : ∀ x, 0 ≤ ‖S x‖ * ‖deriv S x‖ := fun x => by positivity
  have hg2_cont : Continuous (fun t => ‖S t‖ * ‖deriv S t‖) := hcontS.norm.mul hcontDS.norm
  have hgall : ∀ r, ‖S (α r)‖ ^ 2 ≤
      δ⁻¹ * (∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
        + 2 * ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖ :=
    fun r => gallagher_pointwise hC1 hδ (α r)
  have hper1 : (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
      ≤ ∫ t in (0:ℝ)..1, ‖S t‖ ^ 2 :=
    sum_integral_le_period (fun t => ‖S t‖ ^ 2) hg1_per hg1_nonneg hg1_cont hsp hδ hδ2
  set G : ℝ := ∫ t in (0:ℝ)..1, ‖S t‖ * ‖deriv S t‖ with hG
  have hper2 : (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖) ≤ G :=
    sum_integral_le_period (fun t => ‖S t‖ * ‖deriv S t‖) hg2_per hg2_nonneg hg2_cont hsp hδ hδ2
  have hparse : (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2) = P := by rw [hS, hP]; exact parseval N a
  have hL22 : (∫ t in (0:ℝ)..1, ‖deriv S t‖ ^ 2) ≤ (2 * Real.pi * N) ^ 2 * P := by
    rw [hS, hP]; exact integral_norm_deriv_sq_le N a
  have hcont_x2 : Continuous (fun t => ‖S t‖ ^ 2) := hg1_cont
  have hcont_y2 : Continuous (fun t => ‖deriv S t‖ ^ 2) := hcontDS.norm.pow 2
  have hint_lhs : IntervalIntegrable (fun t => 10 * (N : ℝ) * (‖S t‖ * ‖deriv S t‖)) volume 0 1 :=
    (continuous_const.mul hg2_cont).intervalIntegrable 0 1
  have hint_x2 : IntervalIntegrable (fun t => 25 * (N : ℝ) ^ 2 * ‖S t‖ ^ 2) volume 0 1 :=
    (continuous_const.mul hcont_x2).intervalIntegrable 0 1
  have hint_y2 : IntervalIntegrable (fun t => ‖deriv S t‖ ^ 2) volume 0 1 :=
    hcont_y2.intervalIntegrable 0 1
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) 1,
      10 * (N : ℝ) * (‖S t‖ * ‖deriv S t‖) ≤ 25 * (N : ℝ) ^ 2 * ‖S t‖ ^ 2 + ‖deriv S t‖ ^ 2 := by
    intro t _
    linarith only
        [sq_nonneg (5 * ↑N * ‖S t‖ - ‖deriv S t‖)]
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hint_lhs
    (hint_x2.add hint_y2) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_x2 hint_y2,
    intervalIntegral.integral_const_mul, ← hG] at hmono
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hyoung : 10 * (N : ℝ) * G ≤ 65 * (N : ℝ) ^ 2 * P := by
    have hNP : (0 : ℝ) ≤ (N : ℝ) ^ 2 * P := mul_nonneg (sq_nonneg _) hP_nonneg
    have hkey : (0 : ℝ) ≤ ((N : ℝ) ^ 2 * P) * (10 - Real.pi ^ 2) :=
      mul_nonneg hNP (by linarith [hpi])
    have hb : 25 * (N : ℝ) ^ 2 * (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2)
        + (∫ t in (0:ℝ)..1, ‖deriv S t‖ ^ 2) ≤ 65 * (N : ℝ) ^ 2 * P := by
      rw [hparse]
      linarith only [hkey, hL22]
    linarith [hmono, hb]
  have h5N : (0 : ℝ) < 5 * (N : ℝ) := by linarith
  have hfin : 2 * G ≤ 13 * (N : ℝ) * P := by nlinarith only [hNpos, hyoung]
  have hδinv : (0 : ℝ) ≤ δ⁻¹ := by positivity
  have hA : δ⁻¹ * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2) ≤ δ⁻¹ * P := by
    apply mul_le_mul_of_nonneg_left _ hδinv
    calc (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
        ≤ ∫ t in (0:ℝ)..1, ‖S t‖ ^ 2 := hper1
      _ = P := hparse
  have hB : 2 * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖)
      ≤ 13 * (N : ℝ) * P := by
    have : 2 * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖) ≤ 2 * G :=
      mul_le_mul_of_nonneg_left hper2 (by norm_num)
    linarith [this, hfin]
  calc ∑ r, ‖S (α r)‖ ^ 2
      ≤ δ⁻¹ * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
          + 2 * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun r _ => hgall r)
    _ ≤ δ⁻¹ * P + 13 * (N : ℝ) * P := by linarith [hA, hB]
    _ = (δ⁻¹ + 13 * N) * P := by ring
end Salt.LS
end

-- Salt.LS.Farey
section
namespace Salt.LS
theorem farey_spacing_core {q q' a a' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (ha : a < q) (ha' : a' < q') (hne : (a : ℝ) / q ≠ (a' : ℝ) / q') :
    1 / ((q : ℝ) * q') ≤ dist₁ ((a : ℝ) / q) ((a' : ℝ) / q') := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  set x : ℝ := (a : ℝ) / q with hxdef
  set y : ℝ := (a' : ℝ) / q' with hydef
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg a) hqR.le
  have hx1 : x < 1 := by
    rw [hxdef, div_lt_one hqR]
    exact_mod_cast ha
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg a') hq'R.le
  have hy1 : y < 1 := by
    rw [hydef, div_lt_one hq'R]
    exact_mod_cast ha'
  have key : ∀ n : ℤ, 1 / ((q : ℝ) * q') ≤ |x - y - (n : ℝ)| := by
    intro n
    set k : ℤ := (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) - n * (q : ℤ) * (q' : ℤ)
      with hkdef
    have hxy : x - y - (n : ℝ) = (k : ℝ) / ((q : ℝ) * q') := by
      rw [hxdef, hydef, hkdef]
      push_cast
      field_simp
    have hk0 : k ≠ 0 := by
      intro h0
      apply hne
      have hz : (k : ℝ) = 0 := by exact_mod_cast h0
      have hxyn : x - y - (n : ℝ) = 0 := by rw [hxy, hz, zero_div]
      have hnlt : (n : ℝ) < 1 := by linarith
      have hngt : (-1 : ℝ) < (n : ℝ) := by linarith
      have hn0 : n = 0 := by
        have h1 : n < 1 := by exact_mod_cast hnlt
        have h2 : -1 < n := by exact_mod_cast hngt
        omega
      have hn0R : (n : ℝ) = 0 := by exact_mod_cast hn0
      linarith
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have hZ : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast hZ
    rw [hxy, abs_div, abs_of_pos (mul_pos hqR hq'R)]
    gcongr
  have := key (round (x - y))
  unfold dist₁
  exact this
theorem farey_spacing {q q' Q a a' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hqQ : q ≤ Q) (hq'Q : q' ≤ Q) (ha : a < q) (ha' : a' < q')
    (hne : (a : ℝ) / q ≠ (a' : ℝ) / q') :
    1 / (Q : ℝ) ^ 2 ≤ dist₁ ((a : ℝ) / q) ((a' : ℝ) / q') := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hq'QR : (q' : ℝ) ≤ Q := by exact_mod_cast hq'Q
  have hcore := farey_spacing_core hq hq' ha ha' hne
  have hQR : (0 : ℝ) ≤ (Q : ℝ) := hqR.le.trans hqQR
  have hQQ : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have hmul : (q : ℝ) * q' ≤ (Q : ℝ) * Q := mul_le_mul hqQR hq'QR hq'R.le hQR
    linarith only [hmul]
  have hstep : 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') :=
    one_div_le_one_div_of_le (mul_pos hqR hq'R) hQQ
  exact hstep.trans hcore
end Salt.LS
end

-- Salt.LS.ArithmeticLS
section
namespace Salt.LS
open scoped BigOperators
def fareyPairs (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (Nat.Coprime q))
noncomputable def fareyFrac (x : Σ _ : ℕ, ℕ) : ℝ := (x.2 : ℝ) / (x.1 : ℝ)
@[simp] lemma fareyFrac_mk (q a : ℕ) : fareyFrac ⟨q, a⟩ = (a : ℝ) / q := rfl
theorem sum_expSum_sq_le_of_spaced {ι : Type*} {N : ℕ} {δ : ℝ}
    (S : Finset ι) (φ : ι → ℝ) (c : ℕ → ℂ)
    (hSp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist₁ (φ x) (φ y))
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ x ∈ S, ‖expSum N c (φ x)‖ ^ 2 ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  classical
  set R := Fintype.card {x // x ∈ S} with hRdef
  set σ : {x // x ∈ S} ≃ Fin R := Fintype.equivFin _ with hσdef
  set α : Fin R → ℝ := fun r => φ ((σ.symm r : {x // x ∈ S}) : ι) with hαdef
  have hspaced : Spaced δ α := by
    intro r s hrs
    have hne : σ.symm r ≠ σ.symm s := fun h => hrs (σ.symm.injective h)
    have hval : ((σ.symm r : {x // x ∈ S}) : ι) ≠ ((σ.symm s : {x // x ∈ S}) : ι) :=
      fun h => hne (Subtype.ext h)
    simpa only [hαdef] using hSp _ (σ.symm r).2 _ (σ.symm s).2 hval
  have hreindex : ∑ x ∈ S, ‖expSum N c (φ x)‖ ^ 2 = ∑ r : Fin R, ‖expSum N c (α r)‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S (fun x => ‖expSum N c (φ x)‖ ^ 2)]
    refine Fintype.sum_equiv σ _ _ (fun i => ?_)
    simp only [hαdef, Equiv.symm_apply_apply]
  rw [hreindex]
  exact analytic_LS c hspaced hδ hδ2
theorem arithmetic_LS {N Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime q),
        ‖expSum N c ((a : ℝ) / q)‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hQsq : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := one_div_pos.mpr hQsq
  have hδ2 : 1 / (Q : ℝ) ^ 2 ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hQR, (Nat.cast_nonneg _ : 0 ≤ ↑Q)]
  have hSp : ∀ x ∈ fareyPairs Q, ∀ y ∈ fareyPairs Q, x ≠ y →
      1 / (Q : ℝ) ^ 2 ≤ dist₁ (fareyFrac x) (fareyFrac y) := by
    rintro ⟨q, a⟩ hx ⟨q', a'⟩ hy hxy
    simp only [fareyPairs, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range] at hx hy
    obtain ⟨⟨hq1, hqQ⟩, ha_lt, hcop⟩ := hx
    obtain ⟨⟨hq'1, hq'Q⟩, ha'_lt, hcop'⟩ := hy
    have hqpos : 0 < q := hq1
    have hq'pos : 0 < q' := hq'1
    have hfrac_ne : (a : ℝ) / q ≠ (a' : ℝ) / q' := by
      intro heq
      apply hxy
      have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
      have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'pos
      rw [div_eq_div_iff hqR.ne' hq'R.ne'] at heq
      have heqN : a * q' = a' * q := by exact_mod_cast heq
      have hdvd1 : q ∣ q' := hcop.dvd_of_dvd_mul_left ⟨a', by rw [heqN]; ring⟩
      have hdvd2 : q' ∣ q := hcop'.dvd_of_dvd_mul_left ⟨a, by rw [← heqN]; ring⟩
      have hq_eq : q = q' := Nat.dvd_antisymm hdvd1 hdvd2
      have ha_eq : a = a' := by
        have hh := heqN
        rw [hq_eq] at hh
        exact Nat.eq_of_mul_eq_mul_right hq'pos hh
      rw [hq_eq, ha_eq]
    simp only [fareyFrac_mk]
    exact farey_spacing hqpos hq'pos hqQ hq'Q ha_lt ha'_lt hfrac_ne
  have hkey := sum_expSum_sq_le_of_spaced (N := N) (fareyPairs Q) fareyFrac c hSp hδ hδ2
  have hcoef : (1 / (Q : ℝ) ^ 2)⁻¹ = (Q : ℝ) ^ 2 := by rw [one_div, inv_inv]
  rw [hcoef] at hkey
  have hrewrite : ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime q),
        ‖expSum N c ((a : ℝ) / q)‖ ^ 2 = ∑ x ∈ fareyPairs Q, ‖expSum N c (fareyFrac x)‖ ^ 2 := by
    rw [fareyPairs, Finset.sum_sigma']
    simp only [fareyFrac]
  rw [hrewrite]
  exact hkey
theorem arithmetic_LS_one {N : ℕ} (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 1, ∑ a ∈ (Finset.range q).filter (Nat.Coprime q),
        ‖expSum N c ((a : ℝ) / q)‖ ^ 2 ≤ (1 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  have hfilter : (Finset.range 1).filter (Nat.Coprime 1) = {0} := by
    ext a
    simp
  have hexp0 : expSum N c 0 = ∑ n ∈ Finset.range N, c n := by
    unfold expSum
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_zero, e_zero, mul_one]
  rw [Finset.Icc_self, Finset.sum_singleton, hfilter, Finset.sum_singleton]
  simp only [Nat.cast_zero, Nat.cast_one, zero_div]
  rw [hexp0]
  have hnorm_sum : ‖∑ n ∈ Finset.range N, c n‖ ≤ ∑ n ∈ Finset.range N, ‖c n‖ :=
    norm_sum_le _ _
  have hcs : (∑ n ∈ Finset.range N, ‖c n‖) ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun n => ‖c n‖)
    simpa [Finset.card_range] using h
  have hsq : ‖∑ n ∈ Finset.range N, c n‖ ^ 2 ≤ (∑ n ∈ Finset.range N, ‖c n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  have hS2 : (0 : ℝ) ≤ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hNle : (N : ℝ) ≤ 1 + 13 * (N : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  calc ‖∑ n ∈ Finset.range N, c n‖ ^ 2
      ≤ (∑ n ∈ Finset.range N, ‖c n‖) ^ 2 := hsq
    _ ≤ (N : ℝ) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := hcs
    _ ≤ (1 + 13 * (N : ℝ)) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hNle hS2
end Salt.LS
end

-- Salt.LS.CharLS
section
namespace Salt.LS
open scoped BigOperators
open ComplexConjugate
lemma e_natCast_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
open Classical in
theorem char_LS_perQ {N : ℕ} (q : ℕ) [NeZero q] (c : ℕ → ℂ) :
    ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2
      ≤ ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), ‖expSum N c ((a : ℝ) / q)‖ ^ 2 := by
  classical
  set S : ZMod q → ℂ :=
    fun a => ∑ n ∈ Finset.range N, c n * ZMod.stdAddChar ((n : ZMod q) * a) with hS_def
  set T : DirichletCharacter ℂ q → ℂ := fun χ => ∑ a : ZMod q, χ⁻¹ a * S a with hT_def
  have hSval : ∀ a, S a = ∑ n ∈ Finset.range N, c n * ZMod.stdAddChar ((n : ZMod q) * a) :=
    fun a => by rw [hS_def]
  have hTval : ∀ χ, T χ = ∑ a : ZMod q, χ⁻¹ a * S a := fun χ => by rw [hT_def]
  have hconjInv : ∀ (χ : DirichletCharacter ℂ q) (b : ZMod q),
      (starRingEnd ℂ) (χ⁻¹ b) = χ b := by
    intro χ b
    rw [starRingEnd_apply, MulChar.star_apply', inv_inv]
  have horth : ∀ (a b : ZMod q), IsUnit a →
      (∑ χ : DirichletCharacter ℂ q, χ⁻¹ a * χ b) = if a = b then (q.totient : ℂ) else 0 := by
    intro a b ha
    have hterm : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ a * χ b = χ (Ring.inverse a * b) := by
      intro χ; rw [MulChar.inv_apply, ← map_mul]
    simp_rw [hterm]
    rw [DirichletCharacter.sum_characters_eq]
    have hiff : (Ring.inverse a * b = 1) ↔ (a = b) := by
      constructor
      · intro h
        have h2 : a * (Ring.inverse a * b) = a * 1 := by rw [h]
        rwa [← mul_assoc, Ring.mul_inverse_cancel a ha, one_mul, mul_one, eq_comm] at h2
      · rintro rfl
        exact Ring.inverse_mul_cancel a ha
    exact if_congr hiff rfl rfl
  have expand : ∀ χ : DirichletCharacter ℂ q,
      T χ * (starRingEnd ℂ) (T χ)
        = ∑ a : ZMod q, ∑ b : ZMod q, (χ⁻¹ a * χ b) * (S a * (starRingEnd ℂ) (S b)) := by
    intro χ
    have hTc : (starRingEnd ℂ) (T χ) = ∑ b : ZMod q, χ b * (starRingEnd ℂ) (S b) := by
      rw [hTval χ, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, hconjInv χ b]
    rw [hTval χ, hTc, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hcollapse : ∀ a : ZMod q,
      (∑ χ : DirichletCharacter ℂ q, ∑ b : ZMod q,
          (χ⁻¹ a * χ b) * (S a * (starRingEnd ℂ) (S b)))
        = (if IsUnit a then (q.totient : ℂ) * (S a * (starRingEnd ℂ) (S a)) else 0) := by
    intro a
    rw [Finset.sum_comm]
    by_cases ha : IsUnit a
    · rw [if_pos ha]
      have step : ∀ b : ZMod q,
          (∑ χ : DirichletCharacter ℂ q, (χ⁻¹ a * χ b) * (S a * (starRingEnd ℂ) (S b)))
            = (if a = b then (q.totient : ℂ) else 0) * (S a * (starRingEnd ℂ) (S b)) := by
        intro b
        rw [← Finset.sum_mul, horth a b ha]
      rw [Finset.sum_congr rfl fun b _ => step b]
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ a fun b => (q.totient : ℂ) * (S a * (starRingEnd ℂ) (S b))]
      rw [if_pos (Finset.mem_univ a)]
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun χ _ => ?_
      rw [MulChar.map_nonunit χ⁻¹ ha, zero_mul, zero_mul]
  have hplancherel : (∑ χ : DirichletCharacter ℂ q, T χ * (starRingEnd ℂ) (T χ))
      = (q.totient : ℂ) * ∑ a : ZMod q, (if IsUnit a then S a * (starRingEnd ℂ) (S a) else 0) := by
    calc (∑ χ : DirichletCharacter ℂ q, T χ * (starRingEnd ℂ) (T χ))
        = ∑ χ : DirichletCharacter ℂ q, ∑ a : ZMod q, ∑ b : ZMod q,
            (χ⁻¹ a * χ b) * (S a * (starRingEnd ℂ) (S b)) :=
          Finset.sum_congr rfl fun χ _ => expand χ
      _ = ∑ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, ∑ b : ZMod q,
            (χ⁻¹ a * χ b) * (S a * (starRingEnd ℂ) (S b)) := Finset.sum_comm
      _ = ∑ a : ZMod q, (if IsUnit a then (q.totient : ℂ) * (S a * (starRingEnd ℂ) (S a)) else 0) :=
          Finset.sum_congr rfl fun a _ => hcollapse a
      _ = (q.totient : ℂ) *
            ∑ a : ZMod q, (if IsUnit a then S a * (starRingEnd ℂ) (S a) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
  have descend_lhs : (∑ χ : DirichletCharacter ℂ q, T χ * (starRingEnd ℂ) (T χ))
      = ((∑ χ : DirichletCharacter ℂ q, ‖T χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Complex.mul_conj']; norm_cast
  have descend_rhs : (∑ a : ZMod q, (if IsUnit a then S a * (starRingEnd ℂ) (S a) else 0))
      = ((∑ a : ZMod q, (if IsUnit a then ‖S a‖ ^ 2 else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [Complex.mul_conj']; norm_cast
    · norm_num
  have hplancherelR : (∑ χ : DirichletCharacter ℂ q, ‖T χ‖ ^ 2)
      = (q.totient : ℝ) * ∑ a : ZMod q, (if IsUnit a then ‖S a‖ ^ 2 else 0) := by
    have h := hplancherel
    rw [descend_lhs, descend_rhs] at h
    have hcast : (↑(∑ χ : DirichletCharacter ℂ q, ‖T χ‖ ^ 2) : ℂ)
        = ↑((q.totient : ℝ) * ∑ a : ZMod q, (if IsUnit a then ‖S a‖ ^ 2 else 0)) := by
      rw [h]; push_cast; ring
    exact_mod_cast hcast
  have hP1 : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ‖T χ‖ ^ 2 = ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2 * (q : ℝ) := by
    intro χ hχ
    have hTeq : T χ = (∑ n ∈ Finset.range N, c n * χ (n : ZMod q)) *
        gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
      rw [hTval χ]
      calc ∑ a : ZMod q, χ⁻¹ a * S a
          = ∑ a : ZMod q, χ⁻¹ a *
              ∑ n ∈ Finset.range N, c n * ZMod.stdAddChar ((n : ZMod q) * a) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hSval a]
        _ = ∑ a : ZMod q, ∑ n ∈ Finset.range N,
              χ⁻¹ a * (c n * ZMod.stdAddChar ((n : ZMod q) * a)) :=
            Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        _ = ∑ n ∈ Finset.range N, ∑ a : ZMod q,
              χ⁻¹ a * (c n * ZMod.stdAddChar ((n : ZMod q) * a)) := Finset.sum_comm
        _ = ∑ n ∈ Finset.range N, c n *
              ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar ((n : ZMod q) * a) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ n ∈ Finset.range N, c n *
              (χ (n : ZMod q) * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [dirichlet_inversion χ hχ (n : ZMod q)]
        _ = (∑ n ∈ Finset.range N, c n * χ (n : ZMod q)) *
              gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => by ring
    rw [hTeq, norm_mul, mul_pow, gaussSum_normSq χ⁻¹ (isPrimitive_inv χ hχ)]
  have hSbridge : ∀ a : ZMod q, S a = expSum N c ((a.val : ℝ) / q) := by
    intro a
    rw [hSval a]
    unfold expSum
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    rw [show ((n : ZMod q) * a) = n • a from by rw [nsmul_eq_mul]]
    rw [AddChar.map_nsmul_eq_pow, stdAddChar_eq_e, e_natCast_mul]
  have hBunit : (∑ a : ZMod q, (if IsUnit a then ‖S a‖ ^ 2 else 0))
      = ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), ‖expSum N c ((a : ℝ) / q)‖ ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun a : ZMod q => a.val) (fun m : ℕ => (m : ZMod q)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ha ⊢
      refine ⟨ZMod.val_lt a, ?_⟩
      have h := ZMod.val_coe_unit_coprime ha.unit
      rw [IsUnit.unit_spec] at h
      exact h.symm
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hm ⊢
      exact (ZMod.isUnit_iff_coprime m q).mpr hm.2.symm
    · intro a _
      exact ZMod.natCast_zmod_val a
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact ZMod.val_natCast_of_lt hm.1
    · intro a _
      rw [hSbridge a]
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hrestrict :
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), ‖T χ‖ ^ 2)
        ≤ ∑ χ : DirichletCharacter ℂ q, ‖T χ‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro χ _ _
    positivity
  have hkey :
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2) * (q : ℝ)
        ≤ (q.totient : ℝ) *
            ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), ‖expSum N c ((a : ℝ) / q)‖ ^ 2 := by
    calc (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2) * (q : ℝ)
        = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖T χ‖ ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun χ hχ => (hP1 χ (Finset.mem_filter.mp hχ).2).symm
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖T χ‖ ^ 2 := hrestrict
      _ = (q.totient : ℝ) * ∑ a : ZMod q, (if IsUnit a then ‖S a‖ ^ 2 else 0) := hplancherelR
      _ = (q.totient : ℝ) *
            ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), ‖expSum N c ((a : ℝ) / q)‖ ^ 2 := by
          rw [hBunit]
  rw [div_mul_eq_mul_div, div_le_iff₀ hφpos]
  linarith only [hkey]
open Classical in
theorem char_LS {N Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  classical
  calc ∑ q ∈ Finset.Icc 1 Q,
          ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), ‖expSum N c ((a : ℝ) / q)‖ ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        haveI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
        exact char_LS_perQ q c
    _ ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := arithmetic_LS hQ c
end Salt.LS
end

-- Salt.BV.BilinearLS
section
namespace Salt.BV
open scoped BigOperators
open Salt.LS
noncomputable def gammaH (H h : ℕ) : ℝ :=
  if h = 0 then (1 : ℝ) else (1 / (H : ℝ)) * (1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0))
lemma gammaH_nonneg (H h : ℕ) : 0 ≤ gammaH H h := by
  unfold gammaH
  by_cases h0 : h = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have : (0 : ℝ) ≤ 2 * dist₁ ((h : ℝ) / (H : ℝ)) 0 := by
      have := dist₁_nonneg ((h : ℝ) / (H : ℝ)) 0; linarith
    exact mul_nonneg (by positivity) (by positivity)
private lemma norm_fourierCutoff_le_gammaH (H Y m h : ℕ) (hH : 0 < H) (hhH : h < H) :
    ‖fourierCutoff H (min (Y / m) H) h‖ ≤ gammaH H h := by
  unfold gammaH
  by_cases h0 : h = 0
  · rw [if_pos h0]
    subst h0
    have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hZH : min (Y / m) H ≤ H := min_le_right _ _
    have hval : fourierCutoff H (min (Y / m) H) 0 = ((min (Y / m) H : ℕ) : ℂ) / (H : ℂ) := by
      unfold fourierCutoff
      simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, e_zero, Finset.sum_const,
                 Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      ring
    rw [hval, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hHR]
    exact_mod_cast hZH
  · rw [if_neg h0]
    exact norm_fourierCutoff_le H (min (Y / m) H) h (Nat.one_le_iff_ne_zero.mpr h0) hhH
lemma sum_gammaH_le (H : ℕ) (hH : 0 < H) :
    ∑ h ∈ Finset.range H, gammaH H h ≤ 2 + Real.log H := by
  rcases lt_or_ge H 2 with hH1 | hH2
  · have hHeq : H = 1 := by omega
    subst hHeq
    rw [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Real.log_one]
    norm_num [gammaH]
  · have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
    calc ∑ h ∈ Finset.range H, gammaH H h
        = 1 + (1 / (H : ℝ)) *
            ∑ h ∈ Finset.range H,
              (if h = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0)) := by
          have hpt : ∀ h : ℕ, gammaH H h
              = (if h = 0 then (1 : ℝ) else 0)
                + (1 / (H : ℝ)) *
                  (if h = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((h : ℝ) / (H : ℝ)) 0)) := by
            intro h; unfold gammaH; by_cases h0 : h = 0 <;> simp [h0]
          rw [Finset.sum_congr rfl (fun h _ => hpt h), Finset.sum_add_distrib, ← Finset.mul_sum]
          have hone : ∑ h ∈ Finset.range H, (if h = 0 then (1 : ℝ) else 0) = 1 := by
            simp [hH]
          rw [hone]
      _ ≤ 1 + (1 / (H : ℝ)) * ((H : ℝ) * (1 + Real.log H)) := by
          have hstep := mul_le_mul_of_nonneg_left (sum_H_le H hH2)
            (by positivity : (0 : ℝ) ≤ 1 / (H : ℝ))
          linarith [hstep]
      _ = 2 + Real.log H := by
          rw [← mul_assoc, one_div, inv_mul_cancel₀ hHne, one_mul]; ring
private lemma cs_over_q_chi (Q : ℕ) (w P R C : ℕ → ℝ)
    (hw : ∀ q, 0 ≤ w q) (hP : ∀ q, 0 ≤ P q) (hR : ∀ q, 0 ≤ R q)
    (hC : ∀ q, C q ≤ Real.sqrt (P q) * Real.sqrt (R q)) :
    ∑ q ∈ Finset.Icc 1 Q, w q * C q
      ≤ Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * P q)
        * Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * R q) := by
  have hsumP : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, w q * P q :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (hw q) (hP q))
  have hstep1 : ∑ q ∈ Finset.Icc 1 Q, w q * C q
      ≤ ∑ q ∈ Finset.Icc 1 Q, Real.sqrt (w q * P q) * Real.sqrt (w q * R q) := by
    apply Finset.sum_le_sum
    intro q _
    calc w q * C q ≤ w q * (Real.sqrt (P q) * Real.sqrt (R q)) :=
          mul_le_mul_of_nonneg_left (hC q) (hw q)
      _ = Real.sqrt (w q * P q) * Real.sqrt (w q * R q) := by
          rw [Real.sqrt_mul (hw q), Real.sqrt_mul (hw q), mul_mul_mul_comm,
              Real.mul_self_sqrt (hw q)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
    (fun q => Real.sqrt (w q * P q)) (fun q => Real.sqrt (w q * R q))
  have hsqP : ∀ q, (Real.sqrt (w q * P q)) ^ 2 = w q * P q := fun q =>
    Real.sq_sqrt (mul_nonneg (hw q) (hP q))
  have hsqR : ∀ q, (Real.sqrt (w q * R q)) ^ 2 = w q * R q := fun q =>
    Real.sq_sqrt (mul_nonneg (hw q) (hR q))
  simp only [hsqP, hsqR] at hcs
  have hLHSnn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, Real.sqrt (w q * P q) * Real.sqrt (w q * R q) :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hfin : (∑ q ∈ Finset.Icc 1 Q, Real.sqrt (w q * P q) * Real.sqrt (w q * R q))
      ≤ Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * P q)
        * Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * R q) := by
    rw [← Real.sqrt_mul hsumP, ← Real.sqrt_sq hLHSnn]
    exact Real.sqrt_le_sqrt hcs
  exact le_trans hstep1 hfin
noncomputable def bilinCoeffA (a : ℕ → ℂ) (H Y h : ℕ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else a m * fourierCutoff H (min (Y / m) H) h
noncomputable def bilinCoeffB (b : ℕ → ℂ) (H h : ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else b n * e ((h : ℝ) * (n : ℝ) / (H : ℝ))
lemma bilinCoeffA_sum_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ)
    (H Y h M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), bilinCoeffA a H Y h m * χ ((m : ℕ) : ZMod q)
      = ∑ m ∈ Finset.Icc 1 M,
          a m * fourierCutoff H (min (Y / m) H) h * χ ((m : ℕ) : ZMod q) := by
  have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
    intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
  have hcompl : ∀ m ∈ Finset.range (M + 1), m ∉ Finset.Icc 1 M →
      bilinCoeffA a H Y h m * χ ((m : ℕ) : ZMod q) = 0 := by
    intro m hmr hm
    rw [Finset.mem_range] at hmr
    rw [Finset.mem_Icc] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [bilinCoeffA]
  rw [← Finset.sum_subset hsub hcompl]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm0 : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
  simp only [bilinCoeffA, if_neg hm0]
lemma bilinCoeffB_sum_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℕ → ℂ)
    (H h H' : ℕ) :
    ∑ n ∈ Finset.range (H' + 1), bilinCoeffB b H h n * χ ((n : ℕ) : ZMod q)
      = ∑ n ∈ Finset.Icc 1 H',
          b n * e ((h : ℝ) * (n : ℝ) / (H : ℝ)) * χ ((n : ℕ) : ZMod q) := by
  have hsub : Finset.Icc 1 H' ⊆ Finset.range (H' + 1) := by
    intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  have hcompl : ∀ n ∈ Finset.range (H' + 1), n ∉ Finset.Icc 1 H' →
      bilinCoeffB b H h n * χ ((n : ℕ) : ZMod q) = 0 := by
    intro n hnr hn
    rw [Finset.mem_range] at hnr
    rw [Finset.mem_Icc] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp [bilinCoeffB]
  rw [← Finset.sum_subset hsub hcompl]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
  simp only [bilinCoeffB, if_neg hn0]
lemma bilinCoeffA_mass_le (a : ℕ → ℂ) (H Y h M : ℕ) (hH : 0 < H) (hhH : h < H) :
    ∑ m ∈ Finset.range (M + 1), ‖bilinCoeffA a H Y h m‖ ^ 2
      ≤ (gammaH H h) ^ 2 * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
    intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
  have hzero : ∀ m ∈ Finset.range (M + 1), m ∉ Finset.Icc 1 M →
      ‖bilinCoeffA a H Y h m‖ ^ 2 = 0 := by
    intro m hmr hm
    have hm0 : m = 0 := by
      rw [Finset.mem_range] at hmr; rw [Finset.mem_Icc] at hm; omega
    simp only [bilinCoeffA, if_pos hm0, norm_zero]; ring
  rw [← Finset.sum_subset hsub hzero, Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  have hm0 : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
  have hfc : ‖fourierCutoff H (min (Y / m) H) h‖ ≤ gammaH H h :=
    norm_fourierCutoff_le_gammaH H Y m h hH hhH
  calc ‖bilinCoeffA a H Y h m‖ ^ 2
      = ‖a m‖ ^ 2 * ‖fourierCutoff H (min (Y / m) H) h‖ ^ 2 := by
        simp only [bilinCoeffA, if_neg hm0, norm_mul, mul_pow]
    _ ≤ ‖a m‖ ^ 2 * (gammaH H h) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) hfc 2
    _ = gammaH H h ^ 2 * ‖a m‖ ^ 2 := by ring
lemma bilinCoeffB_mass_eq (b : ℕ → ℂ) (H h H' : ℕ) :
    ∑ n ∈ Finset.range (H' + 1), ‖bilinCoeffB b H h n‖ ^ 2
      = ∑ n ∈ Finset.Icc 1 H', ‖b n‖ ^ 2 := by
  have hsub : Finset.Icc 1 H' ⊆ Finset.range (H' + 1) := by
    intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  have hzero : ∀ n ∈ Finset.range (H' + 1), n ∉ Finset.Icc 1 H' →
      ‖bilinCoeffB b H h n‖ ^ 2 = 0 := by
    intro n hnr hn
    have hn0 : n = 0 := by
      rw [Finset.mem_range] at hnr; rw [Finset.mem_Icc] at hn; omega
    simp only [bilinCoeffB, if_pos hn0, norm_zero]; ring
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
  simp only [bilinCoeffB, if_neg hn0, norm_mul, norm_e, mul_one]
open Classical in
theorem bilinear_LS_shell {M H Q : ℕ} (hQ : 2 ≤ Q) (hH : 0 < H) (a b : ℕ → ℂ) (Y : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 H).filter (fun n => m * n ≤ Y),
              a m * b n * χ ((m * n : ℕ) : ZMod q)‖
      ≤ 2 * (1 + Real.log H)
          * Real.sqrt ((Q : ℝ) ^ 2 + 13 * ((M : ℝ) + 1))
          * Real.sqrt ((Q : ℝ) ^ 2 + 13 * ((H : ℝ) + 1))
          * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Icc 1 H, ‖b n‖ ^ 2) := by
  classical
  set w : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ) with hw_def
  have hw_nonneg : ∀ q, 0 ≤ w q := fun q => by rw [hw_def]; positivity
  set KA := Real.sqrt ((Q : ℝ) ^ 2 + 13 * ((M : ℝ) + 1)) with hKA
  set KB := Real.sqrt ((Q : ℝ) ^ 2 + 13 * ((H : ℝ) + 1)) with hKB
  set Sa := Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) with hSa
  set Sb := Real.sqrt (∑ n ∈ Finset.Icc 1 H, ‖b n‖ ^ 2) with hSb
  have hKAnn : 0 ≤ KA := Real.sqrt_nonneg _
  have hKBnn : 0 ≤ KB := Real.sqrt_nonneg _
  have hSann : 0 ≤ Sa := Real.sqrt_nonneg _
  have hSbnn : 0 ≤ Sb := Real.sqrt_nonneg _
  set Af : (q : ℕ) → DirichletCharacter ℂ q → ℕ → ℂ :=
    fun q χ h => ∑ m ∈ Finset.range (M + 1), bilinCoeffA a H Y h m * χ ((m : ℕ) : ZMod q)
      with hAf_def
  set Bf : (q : ℕ) → DirichletCharacter ℂ q → ℕ → ℂ :=
    fun q χ h => ∑ n ∈ Finset.range (H + 1), bilinCoeffB b H h n * χ ((n : ℕ) : ZMod q)
      with hBf_def
  set P : ℕ → ℕ → ℝ := fun h q =>
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖Af q χ h‖ ^ 2 with hP_def
  set R : ℕ → ℕ → ℝ := fun h q =>
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖Bf q χ h‖ ^ 2 with hR_def
  set C : ℕ → ℕ → ℝ := fun h q =>
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖Af q χ h‖ * ‖Bf q χ h‖ with hC_def
  have hPnn : ∀ h q, 0 ≤ P h q := fun h q => by
    rw [hP_def]; exact Finset.sum_nonneg (fun χ _ => sq_nonneg _)
  have hRnn : ∀ h q, 0 ≤ R h q := fun h q => by
    rw [hR_def]; exact Finset.sum_nonneg (fun χ _ => sq_nonneg _)
  have hCle : ∀ h q, C h q ≤ Real.sqrt (P h q) * Real.sqrt (R h q) := by
    intro h q
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
      (fun χ => ‖Af q χ h‖) (fun χ => ‖Bf q χ h‖)
    have hCnn : 0 ≤ C h q := by
      rw [hC_def]; exact Finset.sum_nonneg (fun χ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc C h q = Real.sqrt ((C h q) ^ 2) := (Real.sqrt_sq hCnn).symm
      _ ≤ Real.sqrt (P h q * R h q) := by
          apply Real.sqrt_le_sqrt
          rw [hC_def, hP_def, hR_def]; exact hcs
      _ = Real.sqrt (P h q) * Real.sqrt (R h q) := Real.sqrt_mul (hPnn h q) _
  have hAfactor : ∀ h, h < H →
      ∑ q ∈ Finset.Icc 1 Q, w q * P h q
        ≤ ((Q : ℝ) ^ 2 + 13 * ((M : ℝ) + 1))
          * ((gammaH H h) ^ 2 * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) := by
    intro h hhH
    have hls := char_LS (N := M + 1) hQ (bilinCoeffA a H Y h)
    have hcast : ((Q : ℝ) ^ 2 + 13 * ((M + 1 : ℕ) : ℝ))
        = (Q : ℝ) ^ 2 + 13 * ((M : ℝ) + 1) := by push_cast; ring
    rw [hcast] at hls
    calc ∑ q ∈ Finset.Icc 1 Q, w q * P h q
        = ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ m ∈ Finset.range (M + 1), bilinCoeffA a H Y h m * χ ((m : ℕ) : ZMod q)‖ ^ 2 := by
          rw [hP_def, hw_def, hAf_def]
      _ ≤ ((Q : ℝ) ^ 2 + 13 * ((M : ℝ) + 1))
            * ∑ m ∈ Finset.range (M + 1), ‖bilinCoeffA a H Y h m‖ ^ 2 := hls
      _ ≤ ((Q : ℝ) ^ 2 + 13 * ((M : ℝ) + 1))
            * ((gammaH H h) ^ 2 * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left (bilinCoeffA_mass_le a H Y h M hH hhH)
          positivity
  have hBfactor : ∀ h,
      ∑ q ∈ Finset.Icc 1 Q, w q * R h q
        ≤ ((Q : ℝ) ^ 2 + 13 * ((H : ℝ) + 1)) * ∑ n ∈ Finset.Icc 1 H, ‖b n‖ ^ 2 := by
    intro h
    have hls := char_LS (N := H + 1) hQ (bilinCoeffB b H h)
    have hcast : ((Q : ℝ) ^ 2 + 13 * ((H + 1 : ℕ) : ℝ))
        = (Q : ℝ) ^ 2 + 13 * ((H : ℝ) + 1) := by push_cast; ring
    rw [hcast] at hls
    calc ∑ q ∈ Finset.Icc 1 Q, w q * R h q
        = ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ n ∈ Finset.range (H + 1), bilinCoeffB b H h n * χ ((n : ℕ) : ZMod q)‖ ^ 2 := by
          rw [hR_def, hw_def, hBf_def]
      _ ≤ ((Q : ℝ) ^ 2 + 13 * ((H : ℝ) + 1))
            * ∑ n ∈ Finset.range (H + 1), ‖bilinCoeffB b H h n‖ ^ 2 := hls
      _ = ((Q : ℝ) ^ 2 + 13 * ((H : ℝ) + 1)) * ∑ n ∈ Finset.Icc 1 H, ‖b n‖ ^ 2 := by
          rw [bilinCoeffB_mass_eq b H h H]
  have hperh : ∀ h ∈ Finset.range H,
      ∑ q ∈ Finset.Icc 1 Q, w q * C h q ≤ gammaH H h * (KA * KB * Sa * Sb) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have hcs := cs_over_q_chi Q w (P h) (R h) (C h) hw_nonneg (hPnn h) (hRnn h) (hCle h)
    have hAsqrt : Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * P h q)
        ≤ KA * (gammaH H h * Sa) := by
      calc Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * P h q)
          ≤ Real.sqrt (((Q : ℝ) ^ 2 + 13 * ((M : ℝ) + 1))
              * ((gammaH H h) ^ 2 * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2)) :=
            Real.sqrt_le_sqrt (hAfactor h hh)
        _ = KA * (gammaH H h * Sa) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
                Real.sqrt_sq (gammaH_nonneg H h), hKA, hSa]
    have hBsqrt : Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * R h q) ≤ KB * Sb := by
      calc Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * R h q)
          ≤ Real.sqrt (((Q : ℝ) ^ 2 + 13 * ((H : ℝ) + 1))
              * ∑ n ∈ Finset.Icc 1 H, ‖b n‖ ^ 2) := Real.sqrt_le_sqrt (hBfactor h)
        _ = KB * Sb := by rw [Real.sqrt_mul (by positivity), hKB, hSb]
    calc ∑ q ∈ Finset.Icc 1 Q, w q * C h q
        ≤ Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * P h q)
            * Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * R h q) := hcs
      _ ≤ (KA * (gammaH H h * Sa)) * (KB * Sb) := by
          apply mul_le_mul hAsqrt hBsqrt (Real.sqrt_nonneg _)
          exact mul_nonneg hKAnn (mul_nonneg (gammaH_nonneg H h) hSann)
      _ = gammaH H h * (KA * KB * Sa * Sb) := by ring
  calc ∑ q ∈ Finset.Icc 1 Q, w q *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 H).filter (fun n => m * n ≤ Y),
                a m * b n * χ ((m * n : ℕ) : ZMod q)‖
      ≤ ∑ q ∈ Finset.Icc 1 Q, w q *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ∑ h ∈ Finset.range H, ‖Af q χ h‖ * ‖Bf q χ h‖ := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        haveI : NeZero q := ⟨by omega⟩
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => ?_)) (hw_nonneg q)
        have hfac : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 H).filter (fun n => m * n ≤ Y),
              a m * b n * χ ((m * n : ℕ) : ZMod q)
            = ∑ h ∈ Finset.range H, Af q χ h * Bf q χ h := by
          rw [bilinear_factorization χ a b Y M H hH]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          simp only [hAf_def, hBf_def]
          rw [bilinCoeffA_sum_eq χ a H Y h M, bilinCoeffB_sum_eq χ b H h H]
        rw [hfac]
        calc ‖∑ h ∈ Finset.range H, Af q χ h * Bf q χ h‖
            ≤ ∑ h ∈ Finset.range H, ‖Af q χ h * Bf q χ h‖ := norm_sum_le _ _
          _ = ∑ h ∈ Finset.range H, ‖Af q χ h‖ * ‖Bf q χ h‖ := by
              refine Finset.sum_congr rfl (fun h _ => ?_); rw [norm_mul]
    _ = ∑ h ∈ Finset.range H, ∑ q ∈ Finset.Icc 1 Q, w q * C h q := by
        have hstep : ∀ q,
            w q * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ∑ h ∈ Finset.range H, ‖Af q χ h‖ * ‖Bf q χ h‖
              = ∑ h ∈ Finset.range H, w q * C h q := by
          intro q
          rw [Finset.sum_comm, Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.sum_comm]
    _ ≤ ∑ h ∈ Finset.range H, gammaH H h * (KA * KB * Sa * Sb) :=
        Finset.sum_le_sum hperh
    _ = (∑ h ∈ Finset.range H, gammaH H h) * (KA * KB * Sa * Sb) := by rw [Finset.sum_mul]
    _ ≤ (2 + Real.log H) * (KA * KB * Sa * Sb) := by
        apply mul_le_mul_of_nonneg_right (sum_gammaH_le H hH)
        positivity
    _ ≤ 2 * (1 + Real.log H) * KA * KB * Sa * Sb := by
        have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
        have hle : (2 : ℝ) + Real.log H ≤ 2 * (1 + Real.log H) := by linarith
        have hprod : 0 ≤ KA * KB * Sa * Sb := by positivity
        linarith only [mul_le_mul_of_nonneg_right hle hprod]
end Salt.BV
end

-- Salt.BV.DivisorSum
section
namespace Salt.BV
open Finset
theorem sum_card_divisors_le (x : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 x, ((n.divisors.card : ℝ)) ≤ x * (1 + Real.log x) := by
  have hIcc : Finset.Icc 1 x = Finset.Ioc 0 x := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hswap : ∑ n ∈ Finset.Icc 1 x, (n.divisors.card : ℕ)
      = ∑ n ∈ Finset.Icc 1 x, (x / n) := by
    rw [hIcc]
    simp only [← ArithmeticFunction.sigma_zero_apply]
    exact ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div x
  have hcast : ∑ n ∈ Finset.Icc 1 x, ((n.divisors.card : ℝ))
      = ∑ n ∈ Finset.Icc 1 x, ((x / n : ℕ) : ℝ) := by
    have := congrArg (fun s : ℕ => (s : ℝ)) hswap
    simpa using this
  rw [hcast]
  have hstep : ∑ n ∈ Finset.Icc 1 x, ((x / n : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 x, (x : ℝ) / n := by
    apply Finset.sum_le_sum
    intro n _
    exact Nat.cast_div_le
  have hfac : ∑ n ∈ Finset.Icc 1 x, (x : ℝ) / n
      = (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [mul_one_div])
  have hEq : ((harmonic x : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_congr rfl (fun n _ => by rw [one_div])
  have hharm : ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n ≤ 1 + Real.log x := by
    rw [← hEq]
    exact harmonic_le_one_add_log x
  calc ∑ n ∈ Finset.Icc 1 x, ((x / n : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 x, (x : ℝ) / n := hstep
    _ = (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := hfac
    _ ≤ (x : ℝ) * (1 + Real.log x) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
theorem sum_log_sq_le (x : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 x, (Real.log n) ^ 2 ≤ x * (Real.log x) ^ 2 := by
  have hcard : (Finset.Icc 1 x).card = x := by
    rw [Nat.card_Icc]; omega
  calc ∑ n ∈ Finset.Icc 1 x, (Real.log n) ^ 2
      ≤ ∑ _n ∈ Finset.Icc 1 x, (Real.log x) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have hnx : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hn.2
        have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg hn1
        have hlog_le : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hnx
        exact pow_le_pow_left₀ hlogn_nonneg hlog_le 2
    _ = (x : ℝ) * (Real.log x) ^ 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
end Salt.BV
end

-- Salt.BV.TypeII
section
namespace Salt.BV
open Finset Salt.LS ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius
noncomputable def typeII (U V y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ d ∈ Finset.Ioc U y, (μ d : ℂ) *
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y),
      (typeIIData V m : ℂ) * χ ((d * m : ℕ) : ZMod q)
noncomputable def typeIIBlock (V y D : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ d ∈ Finset.Ioc D (2 * D), (μ d : ℂ) *
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y),
      (typeIIData V m : ℂ) * χ ((d * m : ℕ) : ZMod q)
theorem typeIIData_eq_zero_of_le {V m : ℕ} (h : m ≤ V) : typeIIData V m = 0 := by
  rw [typeIIData]
  apply Finset.sum_eq_zero
  intro c hc
  exfalso
  rw [Finset.mem_filter, Nat.mem_divisors] at hc
  obtain ⟨⟨hcdvd, hm0⟩, hVc⟩ := hc
  have hcm : c ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hcdvd
  omega
theorem inner_dropguard (V y d : ℕ) (hd : 1 ≤ d) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y),
        (typeIIData V m : ℂ) * χ ((d * m : ℕ) : ZMod q)
      = ∑ m ∈ (Finset.Icc 1 y).filter (fun m => d * m ≤ y),
        (typeIIData V m : ℂ) * χ ((d * m : ℕ) : ZMod q) := by
  apply Finset.sum_subset
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.2⟩
  · intro m hm hm'
    rw [Finset.mem_filter] at hm hm'
    have hdmy : d * m ≤ y := hm.2
    have hnV : ¬ (V < d * m) := by
      intro hV
      exact hm' ⟨hm.1, hV, hdmy⟩
    have hmV : m ≤ V := le_trans (Nat.le_mul_of_pos_left m hd) (by omega)
    rw [typeIIData_eq_zero_of_le hmV]
    simp
private lemma mset_eq (y D d : ℕ) (hDd : D < d) (hD : 1 ≤ D) :
    (Finset.Icc 1 y).filter (fun m => d * m ≤ y)
      = (Finset.Icc 1 (y / D)).filter (fun m => d * m ≤ y) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm1, _hmy⟩, hdmy⟩
    refine ⟨⟨hm1, ?_⟩, hdmy⟩
    have h1 : m ≤ y / d :=
      (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [Nat.mul_comm]; exact hdmy)
    have h2 : y / d ≤ y / D := Nat.div_le_div_left (le_of_lt hDd) hD
    omega
  · rintro ⟨⟨hm1, hmyD⟩, hdmy⟩
    exact ⟨⟨hm1, le_trans hmyD (Nat.div_le_self y D)⟩, hdmy⟩
private lemma typeIIBlock_eq (V y D : ℕ) (hD : 1 ≤ D) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    typeIIBlock V y D χ
      = ∑ d ∈ Finset.Icc 1 (2 * D),
          ∑ m ∈ (Finset.Icc 1 (y / D)).filter (fun m => d * m ≤ y),
            (if D < d then (μ d : ℂ) else 0) * (typeIIData V m : ℂ) * χ ((d * m : ℕ) : ZMod q) := by
  rw [typeIIBlock]
  symm
  have hsub : Finset.Ioc D (2 * D) ⊆ Finset.Icc 1 (2 * D) := by
    intro d hd; rw [Finset.mem_Ioc] at hd; rw [Finset.mem_Icc]; omega
  have hzero : ∀ d ∈ Finset.Icc 1 (2 * D), d ∉ Finset.Ioc D (2 * D) →
      ∑ m ∈ (Finset.Icc 1 (y / D)).filter (fun m => d * m ≤ y),
          (if D < d then (μ d : ℂ) else 0) * (typeIIData V m : ℂ) * χ ((d * m : ℕ) : ZMod q)
        = 0 := by
    intro d hdI hdO
    rw [Finset.mem_Icc] at hdI; rw [Finset.mem_Ioc] at hdO
    apply Finset.sum_eq_zero
    intro m _
    rw [if_neg (by omega : ¬ D < d)]; ring
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hDd : D < d := (Finset.mem_Ioc.mp hd).1
  have hd1 : 1 ≤ d := by omega
  rw [inner_dropguard V y d hd1 χ, mset_eq y D d hDd hD, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [if_pos hDd]; ring
private lemma aMass_le (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 (2 * D), ‖(if D < d then (μ d : ℂ) else 0)‖ ^ 2 ≤ (D : ℝ) := by
  calc ∑ d ∈ Finset.Icc 1 (2 * D), ‖(if D < d then (μ d : ℂ) else 0)‖ ^ 2
      ≤ ∑ d ∈ Finset.Icc 1 (2 * D), (if D < d then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases h : D < d
        · rw [if_pos h, if_pos h]
          have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
          exact pow_le_one₀ (norm_nonneg _) hμ
        · rw [if_neg h, if_neg h, norm_zero]; norm_num
    _ = (((Finset.Icc 1 (2 * D)).filter (fun d => D < d)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ = (D : ℝ) := by
        have hset : (Finset.Icc 1 (2 * D)).filter (fun d => D < d) = Finset.Ioc D (2 * D) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hset, Nat.card_Ioc]
        congr 1; omega
private lemma bMass_le (V k x : ℕ) (hk : 1 ≤ k) (hkx : k ≤ x) :
    ∑ m ∈ Finset.Icc 1 k, ‖(typeIIData V m : ℂ)‖ ^ 2 ≤ (k : ℝ) * (1 + Real.log x) ^ 2 := by
  have hstep : ∑ m ∈ Finset.Icc 1 k, ‖(typeIIData V m : ℂ)‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 k, (Real.log m) ^ 2 := by
    apply Finset.sum_le_sum
    intro m _
    have hnn : 0 ≤ typeIIData V m := typeIIData_nonneg V m
    have hle : typeIIData V m ≤ Real.log m := typeIIData_le_log V m
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact pow_le_pow_left₀ hnn hle 2
  refine le_trans hstep (le_trans (sum_log_sq_le k hk) ?_)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hkR
  have hlogkx : Real.log k ≤ Real.log x :=
    Real.log_le_log (by linarith) (by exact_mod_cast hkx)
  have hsq : (Real.log k) ^ 2 ≤ (1 + Real.log x) ^ 2 := pow_le_pow_left₀ hlogk (by linarith) 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)
private lemma typeIIBlock_eq_zero_of_lt {V y D : ℕ} (hyD : y < D) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : typeIIBlock V y D χ = 0 := by
  rw [typeIIBlock]
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_Ioc] at hd
  have hempty : (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m hm
    rw [Finset.mem_Icc] at hm
    rintro ⟨-, hdmy⟩
    have : y < d * m := lt_of_lt_of_le (by omega : y < d) (Nat.le_mul_of_pos_right d (by omega))
    omega
  rw [hempty, Finset.sum_empty, mul_zero]
noncomputable def blockBound (x y D F : ℕ) : ℝ :=
  (1 / (F : ℝ)) * (2 * (1 + Real.log (x : ℝ))
      * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((2 * D : ℕ) : ℝ) + 1))
      * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((y / D : ℕ) : ℝ) + 1))
      * Real.sqrt ((D : ℝ))
      * (Real.sqrt (((y / D : ℕ) : ℝ)) * (1 + Real.log (x : ℝ))))
lemma blockBound_nonneg (x y D F : ℕ) : 0 ≤ blockBound x y D F := by
  rw [blockBound]; positivity
open Classical in
theorem typeII_block_le (V x y D F : ℕ) (hyx : y ≤ x) (hD : 1 ≤ D) (hF : 1 ≤ F) :
    ∑ f ∈ Finset.Icc F (2 * F), (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          ‖typeIIBlock V y D χ‖
      ≤ blockBound x y D F := by
  classical
  have hlogx0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hFR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  set RHS := blockBound x y D F with hRHSdef
  have hRHSnn : 0 ≤ RHS := by rw [hRHSdef]; exact blockBound_nonneg x y D F
  rcases lt_or_ge y D with hyD | hDy
  · have : ∑ f ∈ Finset.Icc F (2 * F), (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          ‖typeIIBlock V y D χ‖ = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero
      intro χ _
      rw [typeIIBlock_eq_zero_of_lt hyD χ, norm_zero]
    rw [this]; exact hRHSnn
  have hHpos : 0 < y / D := (Nat.one_le_div_iff (by omega : 0 < D)).mpr hDy
  have hbil := bilinear_LS_shell (M := 2 * D) (H := y / D) (Q := 2 * F)
    (by omega : 2 ≤ 2 * F) hHpos
    (fun d => if D < d then (μ d : ℂ) else 0) (fun m => (typeIIData V m : ℂ)) y
  have hEqLHS : ∑ f ∈ Finset.Icc 1 (2 * F), ((f : ℝ) / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          ‖typeIIBlock V y D χ‖
      = ∑ f ∈ Finset.Icc 1 (2 * F), ((f : ℝ) / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc 1 (2 * D),
              ∑ n ∈ (Finset.Icc 1 (y / D)).filter (fun n => m * n ≤ y),
                (if D < m then (μ m : ℂ) else 0) * (typeIIData V n : ℂ)
                  * χ ((m * n : ℕ) : ZMod f)‖ := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [typeIIBlock_eq V y D hD χ]
  have hMassBound : 2 * (1 + Real.log ((y / D : ℕ) : ℝ))
        * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((2 * D : ℕ) : ℝ) + 1))
        * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((y / D : ℕ) : ℝ) + 1))
        * Real.sqrt (∑ m ∈ Finset.Icc 1 (2 * D), ‖(if D < m then (μ m : ℂ) else 0)‖ ^ 2)
        * Real.sqrt (∑ n ∈ Finset.Icc 1 (y / D), ‖(typeIIData V n : ℂ)‖ ^ 2)
      ≤ 2 * (1 + Real.log (x : ℝ))
        * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((2 * D : ℕ) : ℝ) + 1))
        * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((y / D : ℕ) : ℝ) + 1))
        * Real.sqrt ((D : ℝ))
        * (Real.sqrt (((y / D : ℕ) : ℝ)) * (1 + Real.log (x : ℝ))) := by
    have hlogyDx : Real.log ((y / D : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hHpos)
        (by exact_mod_cast (le_trans (Nat.div_le_self y D) hyx))
    have hSaLe : Real.sqrt (∑ m ∈ Finset.Icc 1 (2 * D), ‖(if D < m then (μ m : ℂ) else 0)‖ ^ 2)
        ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt (aMass_le D)
    have hSbLe : Real.sqrt (∑ n ∈ Finset.Icc 1 (y / D), ‖(typeIIData V n : ℂ)‖ ^ 2)
        ≤ Real.sqrt (((y / D : ℕ) : ℝ)) * (1 + Real.log (x : ℝ)) := by
      refine le_trans (Real.sqrt_le_sqrt
        (bMass_le V (y / D) x hHpos (le_trans (Nat.div_le_self y D) hyx))) ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    gcongr
  calc ∑ f ∈ Finset.Icc F (2 * F), (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeIIBlock V y D χ‖
      ≤ ∑ f ∈ Finset.Icc F (2 * F), (1 / (F : ℝ)) * (((f : ℝ) / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeIIBlock V y D χ‖) := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        rw [Finset.mem_Icc] at hf
        have hf1 : 1 ≤ f := by omega
        have hfF : F ≤ f := hf.1
        have hφpos : (0 : ℝ) < (f.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hf1
        have hsumnn : 0 ≤ ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive), ‖typeIIBlock V y D χ‖ :=
          Finset.sum_nonneg (fun χ _ => norm_nonneg _)
        have hweight : (1 / (f.totient : ℝ)) ≤ (1 / (F : ℝ)) * ((f : ℝ) / (f.totient : ℝ)) := by
          have hfFR : (F : ℝ) ≤ (f : ℝ) := by exact_mod_cast hfF
          have hge1 : (1 : ℝ) ≤ (f : ℝ) / (F : ℝ) := (one_le_div hFR).mpr hfFR
          calc (1 / (f.totient : ℝ)) = 1 * (1 / (f.totient : ℝ)) := by ring
            _ ≤ ((f : ℝ) / (F : ℝ)) * (1 / (f.totient : ℝ)) :=
                mul_le_mul_of_nonneg_right hge1 (by positivity)
            _ = (1 / (F : ℝ)) * ((f : ℝ) / (f.totient : ℝ)) := by ring
        calc (1 / (f.totient : ℝ)) * (∑ χ ∈ _, ‖typeIIBlock V y D χ‖)
            ≤ ((1 / (F : ℝ)) * ((f : ℝ) / (f.totient : ℝ))) * (∑ χ ∈ _, ‖typeIIBlock V y D χ‖) :=
              mul_le_mul_of_nonneg_right hweight hsumnn
          _ = (1 / (F : ℝ)) * (((f : ℝ) / (f.totient : ℝ)) * (∑ χ ∈ _, ‖typeIIBlock V y D χ‖)) := by
              ring
    _ = (1 / (F : ℝ)) * ∑ f ∈ Finset.Icc F (2 * F), (((f : ℝ) / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeIIBlock V y D χ‖) := by rw [Finset.mul_sum]
    _ ≤ (1 / (F : ℝ)) * ∑ f ∈ Finset.Icc 1 (2 * F), (((f : ℝ) / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeIIBlock V y D χ‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro f hf; rw [Finset.mem_Icc] at hf ⊢; omega
        · intro f _ _
          exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun χ _ => norm_nonneg _))
    _ = (1 / (F : ℝ)) * ∑ f ∈ Finset.Icc 1 (2 * F), (((f : ℝ) / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc 1 (2 * D),
              ∑ n ∈ (Finset.Icc 1 (y / D)).filter (fun n => m * n ≤ y),
                (if D < m then (μ m : ℂ) else 0) * (typeIIData V n : ℂ)
                  * χ ((m * n : ℕ) : ZMod f)‖) := by rw [hEqLHS]
    _ ≤ (1 / (F : ℝ)) * (2 * (1 + Real.log ((y / D : ℕ) : ℝ))
          * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((2 * D : ℕ) : ℝ) + 1))
          * Real.sqrt (((2 * F : ℕ) : ℝ) ^ 2 + 13 * (((y / D : ℕ) : ℝ) + 1))
          * Real.sqrt (∑ m ∈ Finset.Icc 1 (2 * D), ‖(if D < m then (μ m : ℂ) else 0)‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Icc 1 (y / D), ‖(typeIIData V n : ℂ)‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hbil
    _ ≤ RHS := by
        rw [hRHSdef, blockBound]
        apply mul_le_mul_of_nonneg_left hMassBound (by positivity)
private lemma dyadic_d_partition (U : ℕ) (g : ℕ → ℂ) (J : ℕ) :
    ∑ d ∈ Finset.Ioc U (U * 2 ^ J), g d
      = ∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (U * 2 ^ j) (U * 2 ^ (j + 1)), g d := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hab : U * 2 ^ J ≤ U * 2 ^ (J + 1) :=
        Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))
      have hUb : U ≤ U * 2 ^ J := Nat.le_mul_of_pos_right U (by positivity)
      exact (Finset.sum_Ioc_consecutive g hUb hab).symm
theorem typeII_le_sum_blocks (U V y : ℕ) (J : ℕ) (hJ : y ≤ U * 2 ^ J)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖typeII U V y χ‖ ≤ ∑ j ∈ Finset.range J, ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
  have hExt : typeII U V y χ = ∑ j ∈ Finset.range J, typeIIBlock V y (U * 2 ^ j) χ := by
    rw [typeII]
    rw [Finset.sum_subset (s₁ := Finset.Ioc U y) (s₂ := Finset.Ioc U (U * 2 ^ J))]
    ·
      rw [dyadic_d_partition U _ J]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [typeIIBlock]
      have hpow : U * 2 ^ (j + 1) = 2 * (U * 2 ^ j) := by rw [pow_succ]; ring
      rw [hpow]
    · intro d hd; rw [Finset.mem_Ioc] at hd ⊢; exact ⟨hd.1, le_trans hd.2 hJ⟩
    · intro d hdBig hdSmall
      rw [Finset.mem_Ioc] at hdBig
      simp only [Finset.mem_Ioc, not_and, not_le] at hdSmall
      have hyd : y < d := hdSmall hdBig.1
      have hempty : (Finset.Icc 1 y).filter (fun m => V < d * m ∧ d * m ≤ y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm
        rw [Finset.mem_Icc] at hm
        rintro ⟨-, hdmy⟩
        have : y < d * m := lt_of_lt_of_le hyd (Nat.le_mul_of_pos_right d (by omega))
        omega
      rw [hempty, Finset.sum_empty, mul_zero]
  rw [hExt]
  exact norm_sum_le _ _
open Classical in
theorem typeII_disc_reduce (U V x y Q : ℕ) (hU : 1 ≤ U) (hyx : y ≤ x)
    (J : ℕ) (hJ : y ≤ U * 2 ^ J) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 Q) (hS2 : ∀ f ∈ S, 2 ≤ f) :
    ∑ f ∈ S, (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          ‖typeII U V y χ‖
      ≤ ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (Nat.log 2 (Q - 1) + 1),
          blockBound x y (U * 2 ^ j) (2 ^ i) := by
  classical
  set I := Nat.log 2 (Q - 1) with hIdef
  calc ∑ f ∈ S, (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeII U V y χ‖
      ≤ ∑ f ∈ S, (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ∑ j ∈ Finset.range J, ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => ?_)) (by positivity)
        exact typeII_le_sum_blocks U V y J hJ χ
    _ = ∑ j ∈ Finset.range J, ∑ f ∈ S, (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (I + 1),
          blockBound x y (U * 2 ^ j) (2 ^ i) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hmaps : ∀ f ∈ S, Nat.log 2 (f - 1) ∈ Finset.range (I + 1) := by
          intro f hf
          have hfIcc := hS hf; rw [Finset.mem_Icc] at hfIcc
          rw [Finset.mem_range]
          have hmono : Nat.log 2 (f - 1) ≤ Nat.log 2 (Q - 1) := Nat.log_mono_right (by omega)
          omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps
          (fun f => (1 / (f.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
              ‖typeIIBlock V y (U * 2 ^ j) χ‖)]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hUj : 1 ≤ U * 2 ^ j := by
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          calc 1 = 1 * 1 := by ring
            _ ≤ U * 2 ^ j := Nat.mul_le_mul hU h2j
        have hFi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        calc ∑ f ∈ S.filter (fun f => Nat.log 2 (f - 1) = i),
                (1 / (f.totient : ℝ)) *
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
                    ‖typeIIBlock V y (U * 2 ^ j) χ‖
            ≤ ∑ f ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
                (1 / (f.totient : ℝ)) *
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
                    ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro f hf
                rw [Finset.mem_filter] at hf
                obtain ⟨hfS, hflog⟩ := hf
                have hf2 := hS2 f hfS
                rw [Finset.mem_Icc]
                refine ⟨?_, ?_⟩
                · have hle := Nat.pow_log_le_self 2 (show f - 1 ≠ 0 by omega)
                  rw [hflog] at hle; omega
                · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (f - 1)
                  rw [hflog, pow_succ] at hlt; omega
              · intro f _ _
                exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg (fun χ _ => norm_nonneg _))
          _ ≤ blockBound x y (U * 2 ^ j) (2 ^ i) :=
              typeII_block_le V x y (U * 2 ^ j) (2 ^ i) hyx hUj hFi
end Salt.BV
end

-- Salt.BV.TypeIIClose
section
namespace Salt.BV
open Finset Salt.LS ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius
lemma sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have hab : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
    linarith only [hab, Real.sq_sqrt hb, Real.sq_sqrt ha]
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)
lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = Real.sqrt 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
lemma pow_le_two_log {k n : ℕ} (h : (2 : ℝ) ^ k ≤ (n : ℝ)) :
    (k : ℝ) ≤ 2 * Real.log n := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith only [h2, Real.log_two_gt_d9]
  have hpk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans hpk h
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hkey : (k : ℝ) * Real.log 2 ≤ Real.log n := by
    calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
      _ ≤ Real.log n := Real.log_le_log (by positivity) h
  linarith only [hkey, mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h2')]
lemma two_pow_clog_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ (Nat.clog 2 m) ≤ 2 * m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    simp [Nat.clog_one_right]
  · have hlt : 2 ^ ((Nat.clog 2 m).pred) < m := Nat.pow_pred_clog_lt_self (by norm_num) h
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) h
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 m = k + 1 :=
      ⟨(Nat.clog 2 m).pred, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hk] at hlt ⊢
    simp only [Nat.pred_succ] at hlt
    rw [pow_succ]
    omega
lemma sum_half_Icc (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ i = 2 * (1 / 2) ^ a - 2 * (1 / 2) ^ (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]; ring
  | succ b hab ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
lemma sum_half_Icc_le (a b : ℕ) : ∑ i ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2) ^ a := by
  rcases le_or_gt a b with h | h
  · rw [sum_half_Icc a b h]
    have : 0 ≤ 2 * (1 / 2 : ℝ) ^ (b + 1) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
lemma sum_two_pow_Icc_le (a b Q : ℕ) (hb : 2 ^ b ≤ Q) :
    ∑ i ∈ Finset.Icc a b, (2 : ℝ) ^ i ≤ 2 * (Q : ℝ) := by
  calc ∑ i ∈ Finset.Icc a b, (2 : ℝ) ^ i
      ≤ ∑ i ∈ Finset.range (b + 1), (2 : ℝ) ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · intro i _ _; positivity
    _ = (2 : ℝ) ^ (b + 1) - 1 := by rw [geom_sum_eq (by norm_num)]; norm_num
    _ ≤ 2 * (Q : ℝ) := by
        have hbQ : (2 : ℝ) ^ b ≤ (Q : ℝ) := by exact_mod_cast hb
        have : (2 : ℝ) ^ (b + 1) = 2 * (2 : ℝ) ^ b := by rw [pow_succ]; ring
        linarith only [this, hbQ]
lemma sqrt_two_ge : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
  nlinarith only [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith only [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
lemma sum_inv_sqrt_dyadic (U J : ℕ) (hU : 1 ≤ U) :
    ∑ j ∈ Finset.range J, (Real.sqrt ((U : ℝ) * 2 ^ j))⁻¹ ≤ 4 / Real.sqrt U := by
  have hUpos : (0 : ℝ) < Real.sqrt U := Real.sqrt_pos.mpr (by exact_mod_cast hU)
  have hr0 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hr1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact sqrt_two_gt_one
  have hterm : ∀ j, (Real.sqrt ((U : ℝ) * 2 ^ j))⁻¹ = (Real.sqrt U)⁻¹ * (1 / Real.sqrt 2) ^ j := by
    intro j
    rw [Real.sqrt_mul (by positivity), sqrt_two_pow, mul_inv, one_div, inv_pow]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range J, (1 / Real.sqrt 2 : ℝ) ^ j ≤ (1 - 1 / Real.sqrt 2)⁻¹ := by
    have hsum := sum_le_hasSum (Finset.range J)
      (fun j _ => pow_nonneg hr0 j) (hasSum_geometric_of_lt_one hr0 hr1)
    simpa using hsum
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv4 : (1 - 1 / Real.sqrt 2 : ℝ)⁻¹ ≤ 4 := by
    have hd : (1 - 1 / Real.sqrt 2 : ℝ) = (Real.sqrt 2 - 1) / Real.sqrt 2 := by field_simp
    rw [hd, inv_div, div_le_iff₀ (by linarith only [sqrt_two_gt_one] : (0:ℝ) < Real.sqrt 2 - 1)]
    linarith only [sqrt_two_ge]
  calc (Real.sqrt U)⁻¹ * ∑ j ∈ Finset.range J, (1 / Real.sqrt 2 : ℝ) ^ j
      ≤ (Real.sqrt U)⁻¹ * (1 - 1 / Real.sqrt 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (Real.sqrt U)⁻¹ * 4 := mul_le_mul_of_nonneg_left hinv4 (by positivity)
    _ = 4 / Real.sqrt U := by rw [mul_comm]; rw [div_eq_mul_inv]
lemma sum_sqrt_dyadic (U J : ℕ) :
    ∑ j ∈ Finset.range J, Real.sqrt ((U : ℝ) * 2 ^ j) ≤ 3 * Real.sqrt ((U : ℝ) * 2 ^ J) := by
  have hterm : ∀ j, Real.sqrt ((U : ℝ) * 2 ^ j) = Real.sqrt U * Real.sqrt 2 ^ j := by
    intro j; rw [Real.sqrt_mul (by positivity), sqrt_two_pow]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range J, Real.sqrt 2 ^ j ≤ 3 * Real.sqrt 2 ^ J := by
    rw [geom_sum_eq (by linarith only [sqrt_two_gt_one] : Real.sqrt 2 ≠ 1)]
    rw [div_le_iff₀ (by linarith only [sqrt_two_gt_one] : (0:ℝ) < Real.sqrt 2 - 1)]
    have hpow : (0 : ℝ) ≤ Real.sqrt 2 ^ J := by positivity
    nlinarith [mul_nonneg hpow (by nlinarith [sqrt_two_ge] : (0:ℝ) ≤ 3 * Real.sqrt 2 - 4)]
  calc Real.sqrt U * ∑ j ∈ Finset.range J, Real.sqrt 2 ^ j
      ≤ Real.sqrt U * (3 * Real.sqrt 2 ^ J) := mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)
    _ = 3 * (Real.sqrt U * Real.sqrt 2 ^ J) := by ring
lemma diag_bound (x : ℕ) (C : ℝ) (hx : 2 ≤ x) :
    2 * (1 / 2 : ℝ) ^ (Nat.log 2 ⌊(Real.log x) ^ C⌋₊) ≤ 8 / (Real.log x) ^ C := by
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hlogpos : 0 < Real.log x := Real.log_pos hxR
  have hrpos : (0 : ℝ) < (Real.log x) ^ C := Real.rpow_pos_of_pos hlogpos C
  set r := (Real.log x) ^ C with hr
  set n := ⌊r⌋₊ with hn
  set im := Nat.log 2 n with him
  have h2im_pos : (0 : ℝ) < (2 : ℝ) ^ im := by positivity
  have hlt : (n : ℝ) < 2 * (2 : ℝ) ^ im := by
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) n
    calc (n : ℝ) < ((2 ^ (im + 1) : ℕ) : ℝ) := by exact_mod_cast h
      _ = 2 * (2 : ℝ) ^ im := by push_cast [pow_succ]; ring
  have hfloor : r - 1 < (n : ℝ) := by rw [hn]; exact Nat.sub_one_lt_floor r
  have hfin : 2 * r ≤ 8 * (2 : ℝ) ^ im := by
    rcases le_or_gt 2 r with hcase | hcase
    · linarith only [hcase, hfloor, hlt]
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ im := one_le_pow₀ (by norm_num)
      linarith only [h1, hfloor, hlt, h2im_pos]
  have hgoal : 2 * (1 / 2 : ℝ) ^ im ≤ 8 / r := by
    have he : 2 * (1 / 2 : ℝ) ^ im = 2 / (2 : ℝ) ^ im := by rw [div_pow, one_pow, mul_one_div]
    rw [he, div_le_div_iff₀ h2im_pos hrpos]
    exact hfin
  simpa [hr] using hgoal
lemma blockBound_le_regimes (x y D F : ℕ) (hD1 : 1 ≤ D) (hDy : D ≤ y) (hF1 : 1 ≤ F) :
    blockBound x y D F
      ≤ 8 * (1 + Real.log x) ^ 2 * Real.sqrt y * (F : ℝ)
        + 4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ) / Real.sqrt D
        + 4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y * Real.sqrt D
        + 2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (y : ℝ) / (F : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hFR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF1
  have hFne : (F : ℝ) ≠ 0 := ne_of_gt hFR
  have hyDnat : 1 ≤ y / D := Nat.one_le_div_iff (by omega : 0 < D) |>.mpr hDy
  set sD := Real.sqrt (D : ℝ) with hsDdef
  set syD := Real.sqrt ((y / D : ℕ) : ℝ) with hsyDdef
  set sy := Real.sqrt (y : ℝ) with hsydef
  set Lx := (1 + Real.log (x : ℝ)) with hLxdef
  have hsDpos : 0 < sD := Real.sqrt_pos.mpr hDR
  have hsD_eq : sD * sD = (D : ℝ) := Real.mul_self_sqrt hDR.le
  have hsyD_eq : syD * syD = ((y / D : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  have hDyDnat : (D : ℝ) * ((y / D : ℕ) : ℝ) ≤ (y : ℝ) := by
    have : D * (y / D) ≤ y := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self y D
    exact_mod_cast this
  have hDyD : sD * syD ≤ sy := by
    rw [hsDdef, hsyDdef, hsydef, ← Real.sqrt_mul hDR.le]
    exact Real.sqrt_le_sqrt hDyDnat
  have hAle : Real.sqrt (13 * (((2 * D : ℕ) : ℝ) + 1)) ≤ Real.sqrt 39 * sD := by
    rw [hsDdef, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 39)]
    apply Real.sqrt_le_sqrt
    have : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by push_cast; ring
    rw [this]; linarith only [hD1R]
  have hBle : Real.sqrt (13 * (((y / D : ℕ) : ℝ) + 1)) ≤ Real.sqrt 26 * syD := by
    rw [hsyDdef, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 26)]
    apply Real.sqrt_le_sqrt
    have hyD1R : (1 : ℝ) ≤ ((y / D : ℕ) : ℝ) := by exact_mod_cast hyDnat
    linarith only [hyD1R]
  set P := ((2 * F : ℕ) : ℝ) with hPdef
  have hP2 : P = 2 * (F : ℝ) := by rw [hPdef]; push_cast; ring
  have hPnn : 0 ≤ P := by rw [hPdef]; positivity
  set A := 13 * (((2 * D : ℕ) : ℝ) + 1) with hAdef
  set B := 13 * (((y / D : ℕ) : ℝ) + 1) with hBdef
  have hAnn : 0 ≤ A := by rw [hAdef]; positivity
  have hBnn : 0 ≤ B := by rw [hBdef]; positivity
  have hM1 : Real.sqrt (P ^ 2 + A) ≤ P + Real.sqrt A := by
    calc Real.sqrt (P ^ 2 + A) ≤ Real.sqrt (P ^ 2) + Real.sqrt A :=
          sqrt_add_le _ _ (by positivity) hAnn
      _ = P + Real.sqrt A := by rw [Real.sqrt_sq hPnn]
  have hM2 : Real.sqrt (P ^ 2 + B) ≤ P + Real.sqrt B := by
    calc Real.sqrt (P ^ 2 + B) ≤ Real.sqrt (P ^ 2) + Real.sqrt B :=
          sqrt_add_le _ _ (by positivity) hBnn
      _ = P + Real.sqrt B := by rw [Real.sqrt_sq hPnn]
  have hprod : (1 / (F : ℝ)) * Real.sqrt (P ^ 2 + A) * Real.sqrt (P ^ 2 + B)
      ≤ (1 / (F : ℝ)) * (P + Real.sqrt A) * (P + Real.sqrt B) := by
    have h1F : (0 : ℝ) ≤ 1 / (F : ℝ) := by positivity
    calc (1 / (F : ℝ)) * Real.sqrt (P ^ 2 + A) * Real.sqrt (P ^ 2 + B)
        ≤ (1 / (F : ℝ)) * (P + Real.sqrt A) * Real.sqrt (P ^ 2 + B) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left hM1 h1F
      _ ≤ (1 / (F : ℝ)) * (P + Real.sqrt A) * (P + Real.sqrt B) := by
          apply mul_le_mul_of_nonneg_left hM2
          positivity
  have hexpand : (1 / (F : ℝ)) * (P + Real.sqrt A) * (P + Real.sqrt B)
      = 4 * (F : ℝ) + 2 * Real.sqrt A + 2 * Real.sqrt B
        + (1 / (F : ℝ)) * Real.sqrt A * Real.sqrt B := by
    rw [hP2]; field_simp; ring
  have hsDsyDy : (D : ℝ) * ((y / D : ℕ) : ℝ) ≤ (y : ℝ) := hDyDnat
  have tA : 8 * Lx ^ 2 * sD * syD * (F : ℝ) ≤ 8 * Lx ^ 2 * sy * (F : ℝ) := by
    linarith only [mul_nonneg (show (0 : ℝ) ≤ 8 * Lx ^ 2 * (F : ℝ) by positivity)
        (sub_nonneg.mpr hDyD)]
  have hDsyD : (D : ℝ) * syD ≤ sy * sD := by
    have hrw : (D : ℝ) * syD = sD * (sD * syD) := by rw [← hsD_eq]; ring
    rw [hrw]
    calc sD * (sD * syD) ≤ sD * sy := mul_le_mul_of_nonneg_left hDyD hsDpos.le
      _ = sy * sD := by ring
  have tC : 4 * Lx ^ 2 * sD * syD * Real.sqrt A ≤ 4 * Real.sqrt 39 * Lx ^ 2 * sy * sD := by
    calc 4 * Lx ^ 2 * sD * syD * Real.sqrt A
        ≤ 4 * Lx ^ 2 * sD * syD * (Real.sqrt 39 * sD) := by
          apply mul_le_mul_of_nonneg_left hAle; positivity
      _ = 4 * Real.sqrt 39 * Lx ^ 2 * (D : ℝ) * syD := by rw [← hsD_eq]; ring
      _ ≤ 4 * Real.sqrt 39 * Lx ^ 2 * (sy * sD) := by
          linarith only [mul_nonneg (show (0 : ℝ) ≤ 4 * Real.sqrt 39 * Lx ^ 2 by positivity)
              (sub_nonneg.mpr hDsyD)]
      _ = 4 * Real.sqrt 39 * Lx ^ 2 * sy * sD := by ring
  have hsDyDdiv : sD * ((y / D : ℕ) : ℝ) ≤ (y : ℝ) / sD := by
    rw [le_div_iff₀ hsDpos]
    have : sD * ((y / D : ℕ) : ℝ) * sD = (D : ℝ) * ((y / D : ℕ) : ℝ) := by rw [← hsD_eq]; ring
    rw [this]; exact hDyDnat
  have tB : 4 * Lx ^ 2 * sD * syD * Real.sqrt B ≤ 4 * Real.sqrt 26 * Lx ^ 2 * (y : ℝ) / sD := by
    calc 4 * Lx ^ 2 * sD * syD * Real.sqrt B
        ≤ 4 * Lx ^ 2 * sD * syD * (Real.sqrt 26 * syD) := by
          apply mul_le_mul_of_nonneg_left hBle; positivity
      _ = 4 * Real.sqrt 26 * Lx ^ 2 * (sD * ((y / D : ℕ) : ℝ)) := by rw [← hsyD_eq]; ring
      _ ≤ 4 * Real.sqrt 26 * Lx ^ 2 * ((y : ℝ) / sD) := by
          apply mul_le_mul_of_nonneg_left hsDyDdiv; positivity
      _ = 4 * Real.sqrt 26 * Lx ^ 2 * (y : ℝ) / sD := by ring
  have hABle : Real.sqrt A * Real.sqrt B ≤ Real.sqrt 1014 * (sD * syD) := by
    have h1 : Real.sqrt 39 * Real.sqrt 26 = Real.sqrt 1014 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc Real.sqrt A * Real.sqrt B ≤ (Real.sqrt 39 * sD) * (Real.sqrt 26 * syD) := by
          apply mul_le_mul hAle hBle (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt 1014 * (sD * syD) := by rw [← h1]; ring
  have tD : 2 * Lx ^ 2 * sD * syD * (1 / (F : ℝ)) * Real.sqrt A * Real.sqrt B
      ≤ 2 * Real.sqrt 1014 * Lx ^ 2 * (y : ℝ) / (F : ℝ) := by
    calc 2 * Lx ^ 2 * sD * syD * (1 / (F : ℝ)) * Real.sqrt A * Real.sqrt B
        = 2 * Lx ^ 2 * sD * syD * (1 / (F : ℝ)) * (Real.sqrt A * Real.sqrt B) := by ring
      _ ≤ 2 * Lx ^ 2 * sD * syD * (1 / (F : ℝ)) * (Real.sqrt 1014 * (sD * syD)) := by
          apply mul_le_mul_of_nonneg_left hABle; positivity
      _ = 2 * Real.sqrt 1014 * Lx ^ 2 * (1 / (F : ℝ)) * ((D : ℝ) * ((y / D : ℕ) : ℝ)) := by
          rw [← hsD_eq, ← hsyD_eq]; ring
      _ ≤ 2 * Real.sqrt 1014 * Lx ^ 2 * (1 / (F : ℝ)) * (y : ℝ) := by
          apply mul_le_mul_of_nonneg_left hDyDnat; positivity
      _ = 2 * Real.sqrt 1014 * Lx ^ 2 * (y : ℝ) / (F : ℝ) := by ring
  calc blockBound x y D F
      = 2 * Lx ^ 2 * sD * syD
          * ((1 / (F : ℝ)) * Real.sqrt (P ^ 2 + A) * Real.sqrt (P ^ 2 + B)) := by
        rw [blockBound]
        simp only [hsDdef, hsyDdef, hLxdef, hPdef, hAdef, hBdef]
        ring
    _ ≤ 2 * Lx ^ 2 * sD * syD
          * ((1 / (F : ℝ)) * (P + Real.sqrt A) * (P + Real.sqrt B)) := by
        apply mul_le_mul_of_nonneg_left hprod; positivity
    _ = 2 * Lx ^ 2 * sD * syD
          * (4 * (F : ℝ) + 2 * Real.sqrt A + 2 * Real.sqrt B
            + (1 / (F : ℝ)) * Real.sqrt A * Real.sqrt B) := by rw [hexpand]
    _ = 8 * Lx ^ 2 * sD * syD * (F : ℝ) + 4 * Lx ^ 2 * sD * syD * Real.sqrt B
          + 4 * Lx ^ 2 * sD * syD * Real.sqrt A
          + 2 * Lx ^ 2 * sD * syD * (1 / (F : ℝ)) * Real.sqrt A * Real.sqrt B := by ring
    _ ≤ 8 * Lx ^ 2 * sy * (F : ℝ) + 4 * Real.sqrt 26 * Lx ^ 2 * (y : ℝ) / sD
          + 4 * Real.sqrt 39 * Lx ^ 2 * sy * sD
          + 2 * Real.sqrt 1014 * Lx ^ 2 * (y : ℝ) / (F : ℝ) := by
        linarith [tA, tB, tC, tD]
theorem typeIIBlock_eq_zero_of_prod {V y D : ℕ} (hV : 1 ≤ V) (h : y ≤ D * V) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : typeIIBlock V y D χ = 0 := by
  rw [typeIIBlock]
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_Ioc] at hd
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨_hm1, _hmy⟩, _hVdm, hdmy⟩ := hm
  rcases le_or_gt m V with hmV | hmV
  · rw [typeIIData_eq_zero_of_le hmV]; simp
  · exfalso
    have hd1 : D + 1 ≤ d := by omega
    have hm1' : V + 1 ≤ m := by omega
    have hprod : D * V < d * m := by
      calc D * V < (D + 1) * (V + 1) := by nlinarith
        _ ≤ d * m := Nat.mul_le_mul hd1 hm1'
    omega
theorem typeII_le_sum_blocks_trunc (U V y : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (J₁ : ℕ)
    (hcov : y ≤ U * 2 ^ J₁ * V) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖typeII U V y χ‖ ≤ ∑ j ∈ Finset.range J₁, ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
  have hJ₀ : y ≤ U * 2 ^ (J₁ + y) := by
    calc y ≤ 2 ^ y := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ (J₁ + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ U * 2 ^ (J₁ + y) := Nat.le_mul_of_pos_left _ (by omega)
  refine le_trans (typeII_le_sum_blocks U V y (J₁ + y) hJ₀ χ) ?_
  apply le_of_eq
  symm
  apply Finset.sum_subset
  · intro a ha; simp only [Finset.mem_range] at *; omega
  · intro j _hj hj'
    rw [Finset.mem_range, not_lt] at hj'
    rw [typeIIBlock_eq_zero_of_prod hV ?_, norm_zero]
    calc y ≤ U * 2 ^ J₁ * V := hcov
      _ ≤ U * 2 ^ j * V := by
          gcongr
          omega
open Classical in
theorem typeII_disc_reduce_cutoff (U V x y Q : ℕ) (C : ℝ) (_hx : 2 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hyx : y ≤ x) (J₁ : ℕ) (hcov : y ≤ U * 2 ^ J₁ * V)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q) (hS2 : ∀ f ∈ S, 2 ≤ f)
    (hScut : ∀ f ∈ S, (Real.log x) ^ C < (f : ℝ)) :
    (∑ f ∈ S, (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          ‖typeII U V y χ‖)
      ≤ ∑ j ∈ Finset.range J₁,
          ∑ i ∈ Finset.Icc (Nat.log 2 ⌊(Real.log x) ^ C⌋₊) (Nat.log 2 (Q - 1)),
            blockBound x y (U * 2 ^ j) (2 ^ i) := by
  classical
  set I := Nat.log 2 (Q - 1) with hIdef
  set imin := Nat.log 2 ⌊(Real.log x) ^ C⌋₊ with himindef
  have hlogxnn : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hrpownn : 0 ≤ (Real.log x) ^ C := Real.rpow_nonneg hlogxnn C
  calc ∑ f ∈ S, (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeII U V y χ‖
      ≤ ∑ f ∈ S, (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ∑ j ∈ Finset.range J₁, ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => ?_)) (by positivity)
        exact typeII_le_sum_blocks_trunc U V y hU hV J₁ hcov χ
    _ = ∑ j ∈ Finset.range J₁, ∑ f ∈ S, (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range J₁, ∑ i ∈ Finset.Icc imin I,
          blockBound x y (U * 2 ^ j) (2 ^ i) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hmaps : ∀ f ∈ S, Nat.log 2 (f - 1) ∈ Finset.Icc imin I := by
          intro f hf
          have hfIcc := hS hf; rw [Finset.mem_Icc] at hfIcc
          have hf2 := hS2 f hf
          rw [Finset.mem_Icc, himindef, hIdef]
          refine ⟨Nat.log_mono_right ?_, Nat.log_mono_right ?_⟩
          · have hfloor : ⌊(Real.log x) ^ C⌋₊ < f := by
              rw [Nat.floor_lt hrpownn]; exact hScut f hf
            omega
          · omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps
          (fun f => (1 / (f.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
              ‖typeIIBlock V y (U * 2 ^ j) χ‖)]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hUj : 1 ≤ U * 2 ^ j := by
          calc 1 = 1 * 1 := by ring
            _ ≤ U * 2 ^ j := Nat.mul_le_mul hU Nat.one_le_two_pow
        have hFi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        calc ∑ f ∈ S.filter (fun f => Nat.log 2 (f - 1) = i),
                (1 / (f.totient : ℝ)) *
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
                    ‖typeIIBlock V y (U * 2 ^ j) χ‖
            ≤ ∑ f ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
                (1 / (f.totient : ℝ)) *
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
                    ‖typeIIBlock V y (U * 2 ^ j) χ‖ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro f hf
                rw [Finset.mem_filter] at hf
                obtain ⟨hfS, hflog⟩ := hf
                have hf2' := hS2 f hfS
                rw [Finset.mem_Icc]
                refine ⟨?_, ?_⟩
                · have hle := Nat.pow_log_le_self 2 (show f - 1 ≠ 0 by omega)
                  rw [hflog] at hle; omega
                · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (f - 1)
                  rw [hflog, pow_succ] at hlt; omega
              · intro f _ _
                exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg (fun χ _ => norm_nonneg _))
          _ ≤ blockBound x y (U * 2 ^ j) (2 ^ i) :=
              typeII_block_le V x y (U * 2 ^ j) (2 ^ i) hyx hUj hFi
private lemma final_le (c T Twin p : ℝ) (hc : c ≤ 2048) (hT : T ≤ Twin)
    (hTnn : 0 ≤ T) (hp : 0 ≤ p) : c * T * p ≤ 2048 * Twin * p :=
  mul_le_mul_of_nonneg_right (mul_le_mul hc hT hTnn (by norm_num)) hp
private lemma sqrtLe {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 2) : Real.sqrt a ≤ b := by
  rw [show b = Real.sqrt (b ^ 2) from (Real.sqrt_sq hb).symm]; exact Real.sqrt_le_sqrt h
private lemma dsA_bound (x Q y J₁ imin I : ℕ) (hJ1 : (J₁ : ℝ) ≤ 4 * (1 + Real.log x))
    (hisum : ∑ i ∈ Finset.Icc imin I, (2 : ℝ) ^ i ≤ 2 * (Q : ℝ))
    (hsy : Real.sqrt y ≤ Real.sqrt x) (h1L : (0 : ℝ) < 1 + Real.log x) :
    ∑ _j ∈ Finset.range J₁, ∑ i ∈ Finset.Icc imin I,
        (8 * (1 + Real.log x) ^ 2 * Real.sqrt y * ((2 ^ i : ℕ) : ℝ))
      ≤ 2048 * (Real.sqrt x * Q) * (1 + Real.log x) ^ 3 := by
  have hinner : ∀ (j : ℕ), ∑ i ∈ Finset.Icc imin I,
        (8 * (1 + Real.log x) ^ 2 * Real.sqrt y * ((2 ^ i : ℕ) : ℝ))
      = 8 * (1 + Real.log x) ^ 2 * Real.sqrt y * ∑ i ∈ Finset.Icc imin I, (2 : ℝ) ^ i := by
    intro _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by push_cast; ring)
  rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmid : 8 * (1 + Real.log x) ^ 2 * Real.sqrt y * (∑ i ∈ Finset.Icc imin I, (2 : ℝ) ^ i)
      ≤ 8 * (1 + Real.log x) ^ 2 * Real.sqrt x * (2 * (Q : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsy (by positivity)) hisum (by positivity) (by positivity)
  calc (J₁ : ℝ) * (8 * (1 + Real.log x) ^ 2 * Real.sqrt y * ∑ i ∈ Finset.Icc imin I, (2 : ℝ) ^ i)
      ≤ (4 * (1 + Real.log x)) * (8 * (1 + Real.log x) ^ 2 * Real.sqrt x * (2 * (Q : ℝ))) :=
        mul_le_mul hJ1 hmid (by positivity) (by linarith)
    _ = 64 * (Real.sqrt x * Q) * (1 + Real.log x) ^ 3 := by ring
    _ ≤ 2048 * (Real.sqrt x * Q) * (1 + Real.log x) ^ 3 :=
        final_le 64 _ _ _ (by norm_num) (le_refl _) (by positivity) (pow_nonneg h1L.le 3)
private lemma dsB_bound (x U y J₁ imin I : ℕ) (hU : 1 ≤ U)
    (hIcard : ((Finset.Icc imin I).card : ℝ) ≤ 2 * (1 + Real.log x))
    (hyx' : (y : ℝ) ≤ (x : ℝ)) (h1L : (0 : ℝ) < 1 + Real.log x) :
    ∑ j ∈ Finset.range J₁, ∑ _i ∈ Finset.Icc imin I,
        (4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ) / Real.sqrt ((U * 2 ^ j : ℕ) : ℝ))
      ≤ 2048 * ((x : ℝ) / Real.sqrt U) * (1 + Real.log x) ^ 3 := by
  have hs26 : Real.sqrt 26 ≤ 6 := sqrtLe (by norm_num) (by norm_num)
  have hinner : ∀ (j : ℕ), ∑ i ∈ Finset.Icc imin I,
        (4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ) / Real.sqrt ((U * 2 ^ j : ℕ) : ℝ))
      = ((Finset.Icc imin I).card : ℝ)
        * (4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ) / Real.sqrt ((U * 2 ^ j : ℕ) : ℝ)) :=
    fun _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]
  have hpull : ∑ j ∈ Finset.range J₁,
        (4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ) / Real.sqrt ((U * 2 ^ j : ℕ) : ℝ))
      = 4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ)
        * ∑ j ∈ Finset.range J₁, (Real.sqrt ((U : ℝ) * 2 ^ j))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show ((U * 2 ^ j : ℕ) : ℝ) = (U : ℝ) * 2 ^ j from by push_cast; ring, div_eq_mul_inv]
  rw [hpull]
  have hmid : 4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ)
        * (∑ j ∈ Finset.range J₁, (Real.sqrt ((U : ℝ) * 2 ^ j))⁻¹)
      ≤ 4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (x : ℝ) * (4 / Real.sqrt U) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hyx' (by positivity)) (sum_inv_sqrt_dyadic U J₁ hU)
      (by positivity) (by positivity)
  calc ((Finset.Icc imin I).card : ℝ) * (4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ)
          * ∑ j ∈ Finset.range J₁, (Real.sqrt ((U : ℝ) * 2 ^ j))⁻¹)
      ≤ (2 * (1 + Real.log x))
          * (4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (x : ℝ) * (4 / Real.sqrt U)) :=
        mul_le_mul hIcard hmid (by positivity) (by linarith)
    _ = 32 * Real.sqrt 26 * ((x : ℝ) / Real.sqrt U) * (1 + Real.log x) ^ 3 := by ring
    _ ≤ 2048 * ((x : ℝ) / Real.sqrt U) * (1 + Real.log x) ^ 3 :=
        final_le _ _ _ _ (by linarith only [hs26]) (le_refl _) (by positivity) (pow_nonneg h1L.le 3)
private lemma dsC_bound (x U V y J₁ imin I : ℕ) (hV : 1 ≤ V)
    (htight : (U : ℝ) * 2 ^ J₁ ≤ 2 * (y : ℝ) / (V : ℝ))
    (hIcard : ((Finset.Icc imin I).card : ℝ) ≤ 2 * (1 + Real.log x))
    (hyx' : (y : ℝ) ≤ (x : ℝ)) (h1L : (0 : ℝ) < 1 + Real.log x) :
    ∑ j ∈ Finset.range J₁, ∑ _i ∈ Finset.Icc imin I,
        (4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y * Real.sqrt ((U * 2 ^ j : ℕ) : ℝ))
      ≤ 2048 * ((x : ℝ) / Real.sqrt V) * (1 + Real.log x) ^ 3 := by
  have hsVpos : (0 : ℝ) < Real.sqrt V := Real.sqrt_pos.mpr (by exact_mod_cast hV)
  have hs39 : Real.sqrt 39 ≤ 7 := sqrtLe (by norm_num) (by norm_num)
  have hs2' : Real.sqrt 2 ≤ 2 := sqrtLe (by norm_num) (by norm_num)
  have hinner : ∀ (j : ℕ), ∑ i ∈ Finset.Icc imin I,
        (4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y * Real.sqrt ((U * 2 ^ j : ℕ) : ℝ))
      = ((Finset.Icc imin I).card : ℝ)
        * (4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y
          * Real.sqrt ((U * 2 ^ j : ℕ) : ℝ)) :=
    fun _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]
  have hpull : ∑ j ∈ Finset.range J₁,
        (4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y * Real.sqrt ((U * 2 ^ j : ℕ) : ℝ))
      = 4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y
        * ∑ j ∈ Finset.range J₁, Real.sqrt ((U : ℝ) * 2 ^ j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show ((U * 2 ^ j : ℕ) : ℝ) = (U : ℝ) * 2 ^ j from by push_cast; ring]
  rw [hpull]
  have hUJ : Real.sqrt ((U : ℝ) * 2 ^ J₁) ≤ Real.sqrt 2 * Real.sqrt y / Real.sqrt V := by
    have h := Real.sqrt_le_sqrt htight
    rwa [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (y : ℝ)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hgeom2 : ∑ j ∈ Finset.range J₁, Real.sqrt ((U : ℝ) * 2 ^ j)
      ≤ 3 * (Real.sqrt 2 * Real.sqrt y / Real.sqrt V) :=
    le_trans (sum_sqrt_dyadic U J₁) (mul_le_mul_of_nonneg_left hUJ (by norm_num))
  have hmid : 4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y
        * (∑ j ∈ Finset.range J₁, Real.sqrt ((U : ℝ) * 2 ^ j))
      ≤ 4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y
        * (3 * (Real.sqrt 2 * Real.sqrt y / Real.sqrt V)) :=
    mul_le_mul_of_nonneg_left hgeom2 (by positivity)
  have hT : (y : ℝ) / Real.sqrt V ≤ (x : ℝ) / Real.sqrt V := by gcongr
  calc ((Finset.Icc imin I).card : ℝ) * (4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y
          * ∑ j ∈ Finset.range J₁, Real.sqrt ((U : ℝ) * 2 ^ j))
      ≤ (2 * (1 + Real.log x)) * (4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y
          * (3 * (Real.sqrt 2 * Real.sqrt y / Real.sqrt V))) :=
        mul_le_mul hIcard hmid (by positivity) (by linarith)
    _ = 24 * Real.sqrt 39 * Real.sqrt 2 * (Real.sqrt y ^ 2 / Real.sqrt V)
          * (1 + Real.log x) ^ 3 := by ring
    _ = 24 * Real.sqrt 39 * Real.sqrt 2 * ((y : ℝ) / Real.sqrt V) * (1 + Real.log x) ^ 3 := by
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (y : ℝ))]
    _ ≤ 2048 * ((x : ℝ) / Real.sqrt V) * (1 + Real.log x) ^ 3 :=
        final_le _ _ _ _
          (by nlinarith only [hs39, hs2', Real.sqrt_nonneg (2 : ℝ)])
          hT (by positivity) (pow_nonneg h1L.le 3)
private lemma dsD_bound (x y J₁ imin I : ℕ) (C : ℝ)
    (hJ1 : (J₁ : ℝ) ≤ 4 * (1 + Real.log x))
    (hdiag : ∑ i ∈ Finset.Icc imin I, (1 / 2 : ℝ) ^ i ≤ 8 / (Real.log x) ^ C)
    (hyx' : (y : ℝ) ≤ (x : ℝ)) (h1L : (0 : ℝ) < 1 + Real.log x)
    (hLCpos : (0 : ℝ) < (Real.log x) ^ C) :
    ∑ _j ∈ Finset.range J₁, ∑ i ∈ Finset.Icc imin I,
        (2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (y : ℝ) / ((2 ^ i : ℕ) : ℝ))
      ≤ 2048 * ((x : ℝ) / (Real.log x) ^ C) * (1 + Real.log x) ^ 3 := by
  have hs1014 : Real.sqrt 1014 ≤ 32 := sqrtLe (by norm_num) (by norm_num)
  have hinner : ∀ (j : ℕ), ∑ i ∈ Finset.Icc imin I,
        (2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (y : ℝ) / ((2 ^ i : ℕ) : ℝ))
      = 2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (y : ℝ)
        * ∑ i ∈ Finset.Icc imin I, (1 / 2 : ℝ) ^ i := by
    intro _; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i from by push_cast; ring, div_pow, one_pow,
        mul_one_div]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmid : 2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (y : ℝ)
        * (∑ i ∈ Finset.Icc imin I, (1 / 2 : ℝ) ^ i)
      ≤ 2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (x : ℝ) * (8 / (Real.log x) ^ C) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hyx' (by positivity)) hdiag (by positivity)
      (by positivity)
  calc (J₁ : ℝ) * (2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (y : ℝ)
          * ∑ i ∈ Finset.Icc imin I, (1 / 2 : ℝ) ^ i)
      ≤ (4 * (1 + Real.log x)) * (2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (x : ℝ)
          * (8 / (Real.log x) ^ C)) := mul_le_mul hJ1 hmid (by positivity) (by linarith)
    _ = 64 * Real.sqrt 1014 * ((x : ℝ) / (Real.log x) ^ C) * (1 + Real.log x) ^ 3 := by ring
    _ ≤ 2048 * ((x : ℝ) / (Real.log x) ^ C) * (1 + Real.log x) ^ 3 :=
        final_le _ _ _ _ (by linarith only [hs1014]) (le_refl _)
          (div_nonneg (by positivity) hLCpos.le) (pow_nonneg h1L.le 3)
open Classical in
theorem typeII_disc_le {x U V Q : ℕ} (hx : 2 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hQ : 2 ≤ Q) (hQx : Q ≤ x) {C : ℝ} (_hC : 0 < C) (y : ℕ) (hyx : y ≤ x) :
    (∑ f ∈ (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (Real.log x) ^ C < (f : ℝ)),
        (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖typeII U V y χ‖)
      ≤ 2048 * (Real.sqrt x * Q + x / Real.sqrt U + x / Real.sqrt V + x / (Real.log x) ^ C)
          * (1 + Real.log x) ^ 3 := by
  classical
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hLpos : 0 < Real.log x := Real.log_pos hxR
  have h1L : (0 : ℝ) < 1 + Real.log x := by linarith
  have hLCpos : (0 : ℝ) < (Real.log x) ^ C := Real.rpow_pos_of_pos hLpos C
  have hsUpos : (0 : ℝ) < Real.sqrt U := Real.sqrt_pos.mpr (by exact_mod_cast hU)
  have hsVpos : (0 : ℝ) < Real.sqrt V := Real.sqrt_pos.mpr (by exact_mod_cast hV)
  have hTnn : (0 : ℝ) ≤ 2048 * (Real.sqrt x * Q + x / Real.sqrt U + x / Real.sqrt V
      + x / (Real.log x) ^ C) * (1 + Real.log x) ^ 3 := by
    apply mul_nonneg (mul_nonneg (by norm_num) ?_) (pow_nonneg h1L.le 3)
    have : (0:ℝ) ≤ (x:ℝ) / (Real.log x) ^ C := by positivity
    have h2 : (0:ℝ) ≤ (x:ℝ) / Real.sqrt U := by positivity
    have h3 : (0:ℝ) ≤ (x:ℝ) / Real.sqrt V := by positivity
    have h4 : (0:ℝ) ≤ Real.sqrt x * Q := by positivity
    linarith
  set S := (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (Real.log x) ^ C < (f : ℝ)) with hSdef
  have hSsub : S ⊆ Finset.Icc 1 Q := Finset.filter_subset _ _
  have hS2 : ∀ f ∈ S, 2 ≤ f := by intro f hf; rw [hSdef, Finset.mem_filter] at hf; exact hf.2.1
  have hScut : ∀ f ∈ S, (Real.log x) ^ C < (f : ℝ) := by
    intro f hf; rw [hSdef, Finset.mem_filter] at hf; exact hf.2.2
  have hcov : y ≤ U * 2 ^ (Nat.clog 2 (y / (U * V) + 1)) * V := by
    have hle : y / (U * V) + 1 ≤ 2 ^ (Nat.clog 2 (y / (U * V) + 1)) :=
      Nat.le_pow_clog (by norm_num) _
    have hnpos : 0 < U * V := by positivity
    have hkey : y < U * V * (y / (U * V) + 1) := by
      have h1 := Nat.div_add_mod y (U * V)
      have h2 := Nat.mod_lt y hnpos
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc y ≤ U * V * (y / (U * V) + 1) := hkey.le
      _ ≤ U * V * 2 ^ (Nat.clog 2 (y / (U * V) + 1)) := Nat.mul_le_mul (le_refl _) hle
      _ = U * 2 ^ (Nat.clog 2 (y / (U * V) + 1)) * V := by ring
  have hred := typeII_disc_reduce_cutoff U V x y Q C hx hU hV hyx
    (Nat.clog 2 (y / (U * V) + 1)) hcov S hSsub hS2 hScut
  refine le_trans hred ?_
  set J₁ := Nat.clog 2 (y / (U * V) + 1) with hJ₁def
  set imin := Nat.log 2 ⌊(Real.log x) ^ C⌋₊ with himindef
  set I := Nat.log 2 (Q - 1) with hIdef
  have hJ1bd : (J₁ : ℝ) ≤ 4 * (1 + Real.log x) := by
    have h2J1 : 2 ^ J₁ ≤ 4 * x := by
      have h := two_pow_clog_le (y / (U * V) + 1) (Nat.le_add_left 1 _)
      have hyn : y / (U * V) ≤ y := Nat.div_le_self y (U * V)
      rw [← hJ₁def] at h
      omega
    have h1 : (2 : ℝ) ^ J₁ ≤ ((4 * x : ℕ) : ℝ) := by exact_mod_cast h2J1
    have h2 := pow_le_two_log h1
    have hlog4x : Real.log ((4 * x : ℕ) : ℝ) ≤ 2 + Real.log x := by
      have he : ((4 * x : ℕ) : ℝ) = 4 * (x : ℝ) := by push_cast; ring
      rw [he, Real.log_mul (by norm_num) (by positivity)]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith only [Real.log_two_lt_d9]
      linarith
    linarith only [hlog4x, h2, hLpos]
  have hIcard : ((Finset.Icc imin I).card : ℝ) ≤ 2 * (1 + Real.log x) := by
    have hIle : (I : ℝ) ≤ 2 * Real.log x := by
      have h2I : 2 ^ I ≤ Q - 1 := Nat.pow_log_le_self 2 (by omega)
      have h1 : (2 : ℝ) ^ I ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast h2I
      have h2 := pow_le_two_log h1
      have h3 : Real.log ((Q - 1 : ℕ) : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast (show 0 < Q - 1 by omega))
          (by exact_mod_cast (by omega : Q - 1 ≤ x))
      linarith
    rw [Nat.card_Icc]
    have hc : ((I + 1 - imin : ℕ) : ℝ) ≤ (I : ℝ) + 1 := by
      have : I + 1 - imin ≤ I + 1 := by omega
      calc ((I + 1 - imin : ℕ) : ℝ) ≤ ((I + 1 : ℕ) : ℝ) := by exact_mod_cast this
        _ = (I : ℝ) + 1 := by push_cast; ring
    linarith [hIle]
  have hisum : ∑ i ∈ Finset.Icc imin I, (2 : ℝ) ^ i ≤ 2 * (Q : ℝ) :=
    sum_two_pow_Icc_le imin I Q (le_trans (Nat.pow_log_le_self 2 (by omega)) (by omega))
  have hdiag : ∑ i ∈ Finset.Icc imin I, (1 / 2 : ℝ) ^ i ≤ 8 / (Real.log x) ^ C := by
    refine le_trans (sum_half_Icc_le imin I) ?_
    have hd := diag_bound x C hx
    rw [← himindef] at hd
    exact hd
  rcases Nat.eq_zero_or_pos J₁ with hJ0 | hJpos
  · rw [hJ0]; simp only [Finset.range_zero, Finset.sum_empty]; exact hTnn
  have hUV2J : U * V * 2 ^ J₁ ≤ 2 * y := by
    have hm2 : 1 < y / (U * V) + 1 := by
      rcases Nat.lt_or_ge (y / (U * V) + 1) 2 with h | h
      · exfalso
        have hz : Nat.clog 2 (y / (U * V) + 1) = 0 := Nat.clog_of_right_le_one (by omega) _
        rw [← hJ₁def] at hz; omega
      · omega
    obtain ⟨k, hk⟩ : ∃ k, J₁ = k + 1 := ⟨J₁ - 1, by omega⟩
    have hpk : 2 ^ k < y / (U * V) + 1 := by
      have hp := Nat.pow_pred_clog_lt_self (show 1 < 2 by norm_num) hm2
      rw [← hJ₁def, hk] at hp; simpa using hp
    have hle : 2 ^ k ≤ y / (U * V) := by omega
    have hnyn : U * V * (y / (U * V)) ≤ y := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self y (U * V)
    calc U * V * 2 ^ J₁ = 2 * (U * V * 2 ^ k) := by rw [hk, pow_succ]; ring
      _ ≤ 2 * (U * V * (y / (U * V))) :=
          Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul (le_refl _) hle)
      _ ≤ 2 * y := by omega
  have htight : (U : ℝ) * 2 ^ J₁ ≤ 2 * (y : ℝ) / (V : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hV : (0 : ℝ) < V)]
    have : ((U * V * 2 ^ J₁ : ℕ) : ℝ) ≤ ((2 * y : ℕ) : ℝ) := by exact_mod_cast hUV2J
    push_cast at this ⊢; linarith only [this]
  have hDley : ∀ j ∈ Finset.range J₁, U * 2 ^ j ≤ y := by
    intro j hj
    rw [Finset.mem_range, hJ₁def] at hj
    have h2j : 2 ^ j < y / (U * V) + 1 := Nat.pow_lt_of_lt_clog hj
    have hle : 2 ^ j ≤ y / (U * V) := by omega
    have hUUV : U ≤ U * V := Nat.le_mul_of_pos_right U (by omega)
    calc U * 2 ^ j ≤ U * (y / (U * V)) := Nat.mul_le_mul (le_refl _) hle
      _ ≤ U * V * (y / (U * V)) := Nat.mul_le_mul hUUV (le_refl _)
      _ ≤ y := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self y (U * V)
  have hstep : ∑ j ∈ Finset.range J₁, ∑ i ∈ Finset.Icc imin I,
        blockBound x y (U * 2 ^ j) (2 ^ i)
      ≤ ∑ j ∈ Finset.range J₁, ∑ i ∈ Finset.Icc imin I,
        (8 * (1 + Real.log x) ^ 2 * Real.sqrt y * ((2 ^ i : ℕ) : ℝ)
          + 4 * Real.sqrt 26 * (1 + Real.log x) ^ 2 * (y : ℝ) / Real.sqrt ((U * 2 ^ j : ℕ) : ℝ)
          + 4 * Real.sqrt 39 * (1 + Real.log x) ^ 2 * Real.sqrt y * Real.sqrt ((U * 2 ^ j : ℕ) : ℝ)
          + 2 * Real.sqrt 1014 * (1 + Real.log x) ^ 2 * (y : ℝ) / ((2 ^ i : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun i _ => ?_))
    have hUj : 1 ≤ U * 2 ^ j := by
      calc 1 = 1 * 1 := by ring
        _ ≤ U * 2 ^ j := Nat.mul_le_mul hU Nat.one_le_two_pow
    exact blockBound_le_regimes x y (U * 2 ^ j) (2 ^ i) hUj (hDley j hj) Nat.one_le_two_pow
  refine le_trans hstep ?_
  have hsy : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt (by exact_mod_cast hyx)
  have hyx' : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have hb1 := dsA_bound x Q y J₁ imin I hJ1bd hisum hsy h1L
  have hb2 := dsB_bound x U y J₁ imin I hU hIcard hyx' h1L
  have hb3 := dsC_bound x U V y J₁ imin I hV htight hIcard hyx' h1L
  have hb4 := dsD_bound x y J₁ imin I C hJ1bd hdiag hyx' h1L hLCpos
  simp only [Finset.sum_add_distrib]
  have hcombine : 2048 * (Real.sqrt x * Q + x / Real.sqrt U + x / Real.sqrt V
        + x / (Real.log x) ^ C) * (1 + Real.log x) ^ 3
      = 2048 * (Real.sqrt x * Q) * (1 + Real.log x) ^ 3
        + 2048 * ((x : ℝ) / Real.sqrt U) * (1 + Real.log x) ^ 3
        + 2048 * ((x : ℝ) / Real.sqrt V) * (1 + Real.log x) ^ 3
        + 2048 * ((x : ℝ) / (Real.log x) ^ C) * (1 + Real.log x) ^ 3 := by ring
  rw [hcombine]
  linarith [hb1, hb2, hb3, hb4]
end Salt.BV
end

-- Salt.Brun.M3Expansion
section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega
namespace Salt.M3Expansion
noncomputable def nuStar (m : ℕ) : ℝ := 2 ^ (Ω m) / (m : ℝ)
noncomputable def gTwin (ℓ : ℕ) : ℝ := ∏ p ∈ ℓ.primeFactors, (2 : ℝ) / (p - 2)
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
lemma rad_eq_primeFactors {m ℓ : ℕ} (h : rad m = ℓ) : m.primeFactors = ℓ.primeFactors := by
  rw [← h, rad]
  exact (Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)).symm
lemma rad_odd {m : ℕ} (hm : Odd m) : Odd (rad m) := by
  have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
  rw [← Nat.coprime_two_left] at hm ⊢
  exact hm.coprime_dvd_right hdvd
lemma rad_squarefree (m : ℕ) : Squarefree (rad m) := by
  rw [rad]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp ha))
        (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hb))).mpr hab)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
lemma nuStar_eq {m : ℕ} (hm : m ≠ 0) :
    nuStar m = ∏ p ∈ m.primeFactors, ((2 : ℝ) / (p : ℝ)) ^ (m.factorization p) := by
  have hΩ : (Ω m : ℕ) = ∑ p ∈ m.primeFactors, m.factorization p := by
    rw [cardFactors_eq_sum_factorization]
    simp only [Finsupp.sum, Nat.support_factorization]
  have hprodnat : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    have h := Nat.prod_factorization_pow_eq_self hm
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden : ∏ p ∈ m.primeFactors, ((p : ℝ)) ^ (m.factorization p) = (m : ℝ) := by
    have hcast : ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) = (m : ℝ) := by
      rw [hprodnat]
    rw [Nat.cast_prod] at hcast
    simp only [Nat.cast_pow] at hcast
    exact hcast
  simp only [nuStar]
  rw [hΩ, ← hden, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [div_pow]
lemma geom_bound {ℓ p : ℕ} (hℓodd : Odd ℓ) (hp : p ∈ ℓ.primeFactors) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((2 : ℝ) / (p : ℝ)) ^ j ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ ℓ := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hℓodd)) hpdvd
  have hp3 : 3 ≤ p := by have := hpprime.two_le; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set r : ℝ := (2 : ℝ) / (p : ℝ) with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hp0]; linarith
  have hshift : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, r ^ j = r * ∑ j ∈ Finset.range N, r ^ j := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ]; ring
  rw [hshift K]
  have hgeo : ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => by positivity)
  calc r * ∑ j ∈ Finset.range K, r ^ j
      ≤ r * (1 - r)⁻¹ := by exact mul_le_mul_of_nonneg_left hgeo hr0
    _ = (2 : ℝ) / ((p : ℝ) - 2) := by
        rw [hr]
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have hp2ne : (p : ℝ) - 2 ≠ 0 := by linarith
        have h1 : (0 : ℝ) < 1 - 2 / (p : ℝ) := by rw [sub_pos, div_lt_one hp0]; linarith
        field_simp
lemma radical_fiber_bound (z ℓ : ℕ) (hℓodd : Odd ℓ) :
    ∑ m ∈ ((Finset.range z).filter Odd).filter (fun m => rad m = ℓ), nuStar m ≤ gTwin ℓ := by
  classical
  set F := ((Finset.range z).filter Odd).filter (fun m => rad m = ℓ) with hF
  have hFprop : ∀ m ∈ F, Odd m ∧ m < z ∧ rad m = ℓ := by
    intro m hm
    rw [hF, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨hm.1.2, hm.1.1, hm.2⟩
  let φ : ℕ → (∀ p ∈ ℓ.primeFactors, ℕ) := fun m p _ => m.factorization p
  have hval : ∀ m ∈ F, nuStar m
      = ∏ x ∈ ℓ.primeFactors.attach, ((2 : ℝ) / ((x : ℕ) : ℝ)) ^ (m.factorization (x : ℕ)) := by
    intro m hm
    obtain ⟨hmodd, _, hmrad⟩ := hFprop m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hmodd
    have hpfm : m.primeFactors = ℓ.primeFactors := rad_eq_primeFactors hmrad
    rw [nuStar_eq hm0, hpfm, ← Finset.prod_attach]
  have hinj : Set.InjOn φ ↑F := by
    intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    obtain ⟨hao, _, harad⟩ := hFprop a ha
    obtain ⟨hbo, _, hbrad⟩ := hFprop b hb
    have ha0 : a ≠ 0 := by rintro rfl; simp at hao
    have hb0 : b ≠ 0 := by rintro rfl; simp at hbo
    apply Nat.eq_of_factorization_eq ha0 hb0
    intro q
    by_cases hq : q ∈ ℓ.primeFactors
    · exact congrFun (congrFun hab q) hq
    · have hqa : a.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors harad]
        exact hq
      have hqb : b.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors hbrad]
        exact hq
      rw [hqa, hqb]
  have hsub : F.image φ ⊆ ℓ.primeFactors.pi (fun _ => Finset.Icc 1 z) := by
    refine Finset.forall_mem_image.2 fun m hmF => ?_
    obtain ⟨hmodd, hmz, hmrad⟩ := hFprop m hmF
    have hm0 : m ≠ 0 := by rintro rfl; simp at hmodd
    have hpfm : m.primeFactors = ℓ.primeFactors := rad_eq_primeFactors hmrad
    rw [Finset.mem_pi]
    intro p hp
    change m.factorization p ∈ Finset.Icc 1 z
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have hpm : p ∈ m.primeFactors := by rw [hpfm]; exact hp
      exact (Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors hpm)
    · have hlt : m.factorization p < m := Nat.factorization_lt p hm0
      omega
  calc ∑ m ∈ F, nuStar m
      = ∑ e ∈ F.image φ,
          ∏ x ∈ ℓ.primeFactors.attach, ((2 : ℝ) / ((x : ℕ) : ℝ)) ^ (e (x : ℕ) x.2) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl (fun m hm => hval m hm)
    _ ≤ ∑ e ∈ ℓ.primeFactors.pi (fun _ => Finset.Icc 1 z),
          ∏ x ∈ ℓ.primeFactors.attach, ((2 : ℝ) / ((x : ℕ) : ℝ)) ^ (e (x : ℕ) x.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact Finset.prod_nonneg (fun x _ => by positivity)
    _ = ∏ p ∈ ℓ.primeFactors, ∑ j ∈ Finset.Icc 1 z, ((2 : ℝ) / (p : ℝ)) ^ j :=
        (Finset.prod_sum ℓ.primeFactors (fun _ => Finset.Icc 1 z)
          (fun p j => ((2 : ℝ) / (p : ℝ)) ^ j)).symm
    _ ≤ ∏ p ∈ ℓ.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
        apply Finset.prod_le_prod
        · intro p _
          exact Finset.sum_nonneg (fun j _ => by positivity)
        · intro p hp
          exact geom_bound hℓodd hp z
    _ = gTwin ℓ := by rw [gTwin]
theorem nuStar_sum_le_gTwin_sum (z : ℕ) :
    (∑ m ∈ (Finset.range z).filter Odd, nuStar m)
      ≤ ∑ ℓ ∈ (Finset.range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ), gTwin ℓ := by
  have hmaps : ∀ m ∈ (Finset.range z).filter Odd,
      rad m ∈ (Finset.range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmz, hmodd⟩ := hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hmodd
    have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, rad_odd hmodd, rad_squarefree m⟩
    calc rad m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
      _ < z := hmz
  rw [← Finset.sum_fiberwise_of_maps_to hmaps nuStar]
  apply Finset.sum_le_sum
  intro ℓ hℓ
  exact radical_fiber_bound z ℓ (Finset.mem_filter.mp hℓ).2.1
end Salt.M3Expansion
end

-- Salt.Brun.CongruenceCounting
section
open Finset
variable (d : ℕ) (S : Finset ℕ)
lemma block_mod_bij (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) = Finset.range d := by
  have hinj : Set.InjOn (· % d) (Finset.Ico (N + 1) (N + 1 + d) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    simp only at hab
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have hcard : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)).card = d := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have hsub : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) ⊆ Finset.range d := by
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨n, _, rfl⟩ := hr
    simp [Nat.mod_lt _ hd]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
def congCount (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun n => n % d ∈ S)).card
lemma block_count (hd : 0 < d) (N : ℕ) :
    ((Finset.Ico (N + 1) (N + 1 + d)).filter (fun n => n % d ∈ S)).card
      = (S ∩ Finset.range d).card := by
  apply Finset.card_bij (fun n _ => n % d)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    simp only [Finset.mem_inter, Finset.mem_range]
    exact ⟨hn.2, Nat.mod_lt _ hd⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  · intro r hr
    simp only [Finset.mem_inter, Finset.mem_range] at hr
    have hex : r ∈ (Finset.Ico (N + 1) (N + 1 + d)).image (· % d) := by
      rw [block_mod_bij N d hd]; simp [hr.2]
    simp only [Finset.mem_image] at hex
    obtain ⟨n, hn, hnr⟩ := hex
    exact ⟨n, by simp only [Finset.mem_filter]; exact ⟨hn, hnr ▸ hr.1⟩, hnr⟩
lemma congCount_step (hd : 0 < d) (N : ℕ) :
    congCount d S (N + d) = congCount d S N + (S ∩ Finset.range d).card := by
  unfold congCount
  have hsplit : Finset.Icc 1 (N + d) = Finset.Icc 1 N ∪ Finset.Ico (N + 1) (N + 1 + d) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ico (N + 1) (N + 1 + d)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_Ico] at hn'
    omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [block_count d S hd N]
lemma congCount_telescoping (hd : 0 < d) (q s : ℕ) :
    congCount d S (q * d + s) = q * (S ∩ Finset.range d).card + congCount d S s := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : (q + 1) * d + s = (q * d + s) + d := by ring
    rw [heq, congCount_step d S hd (q * d + s), ih]
    ring
lemma congCount_base_bound (_hd : 0 < d) (s : ℕ) (hs : s < d) :
    (congCount d S s : ℝ) ≤ (S ∩ Finset.range d).card := by
  unfold congCount
  have hsub : (Finset.Icc 1 s).filter (fun n => n % d ∈ S) ⊆ S ∩ Finset.range d := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_inter, Finset.mem_range]
    have : n % d = n := Nat.mod_eq_of_lt (by omega)
    rw [this] at hn
    exact ⟨hn.2, by omega⟩
  exact_mod_cast Finset.card_le_card hsub
lemma congCount_pure_bound (d k q s gs : ℝ) (hd : 0 < d) (hs0 : 0 ≤ s) (hsd : s < d)
    (hk0 : 0 ≤ k) (hgs0 : 0 ≤ gs) (hgsk : gs ≤ k) :
    |(q * k + gs) - (q * d + s) * k / d| ≤ k := by
  have expand : (q * k + gs) - (q * d + s) * k / d = gs - s * k / d := by
    field_simp; ring
  rw [expand, abs_le]
  constructor
  · nlinarith [div_le_iff₀ hd |>.mpr (show s * k ≤ k * d by nlinarith)]
  · have : 0 ≤ s * k / d := by positivity
    linarith
theorem congCount_bound (hd : 0 < d) (N : ℕ) :
    |(congCount d S N : ℝ) - N * (S ∩ Finset.range d).card / d| ≤ (S ∩ Finset.range d).card := by
  have hNqs : N = (N / d) * d + N % d := by rw [Nat.div_add_mod']
  have hslt : N % d < d := Nat.mod_lt _ hd
  have hgeq : congCount d S N = (N / d) * (S ∩ Finset.range d).card + congCount d S (N % d) := by
    conv_lhs => rw [hNqs]
    exact congCount_telescoping d S hd (N / d) (N % d)
  have hgbound : (congCount d S (N % d) : ℝ) ≤ (S ∩ Finset.range d).card :=
    congCount_base_bound d S hd _ hslt
  have h1 : (congCount d S N : ℝ)
      = (N / d : ℕ) * (S ∩ Finset.range d).card + congCount d S (N % d) := by
    exact_mod_cast hgeq
  have h2 : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by exact_mod_cast hNqs
  rw [h1, h2]
  exact congCount_pure_bound d (S ∩ Finset.range d).card ((N / d : ℕ) : ℝ) ((N % d : ℕ) : ℝ)
    (congCount d S (N % d)) (by exact_mod_cast hd) (Nat.cast_nonneg _) (by exact_mod_cast hslt)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hgbound
end

-- Salt.Maynard.PhiAtom
section
open Finset
open Salt.M3Expansion (rad rad_squarefree rad_eq_primeFactors)
namespace Salt.Maynard
def sqfCop (x B : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun r => Squarefree r ∧ Nat.Coprime r B)
noncomputable def phiAtomSum (x B : ℕ) : ℝ :=
  ∑ r ∈ sqfCop x B, (1 : ℝ) / (Nat.totient r)
noncomputable def copHarmonic (x B : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range x).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
lemma totient_squarefree {r : ℕ} (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors r
  rw [Nat.prod_primeFactors_of_squarefree hr, mul_comm r] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr.ne_zero) h
lemma totient_squarefree_cast {r : ℕ} (hr : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  rw [totient_squarefree hr, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  push_cast [Nat.cast_sub h1]
  ring
lemma geom_inv_bound {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((p : ℝ))⁻¹ ^ j ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set r : ℝ := ((p : ℝ))⁻¹ with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, inv_lt_one_iff₀]; right; linarith
  have hshift : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, r ^ j = r * ∑ j ∈ Finset.range N, r ^ j := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ]; ring
  rw [hshift K]
  have hgeo : ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => by positivity)
  calc r * ∑ j ∈ Finset.range K, r ^ j
      ≤ r * (1 - r)⁻¹ := by exact mul_le_mul_of_nonneg_left hgeo hr0
    _ = ((p : ℝ) - 1)⁻¹ := by
        rw [hr]
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have h1 : (0 : ℝ) < 1 - ((p : ℝ))⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; right; linarith
        rw [← mul_inv]
        congr 1
        rw [mul_sub, mul_inv_cancel₀ hpne, mul_one]
lemma inv_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    ((m : ℝ))⁻¹ = ∏ p ∈ m.primeFactors, ((p : ℝ))⁻¹ ^ (m.factorization p) := by
  have hprodnat : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    have h := Nat.prod_factorization_pow_eq_self hm
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden : ∏ p ∈ m.primeFactors, ((p : ℝ)) ^ (m.factorization p) = (m : ℝ) := by
    have hcast : ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) = (m : ℝ) := by
      rw [hprodnat]
    rw [Nat.cast_prod] at hcast
    simp only [Nat.cast_pow] at hcast
    exact hcast
  rw [← hden, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [inv_pow]
lemma fiber_sum_le_inv_totient {x r : ℕ} (hr : Squarefree r) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ≠ 0 ∧ n < x ∧ rad n = r) :
    ∑ n ∈ F, ((n : ℝ))⁻¹ ≤ ((Nat.totient r : ℝ))⁻¹ := by
  classical
  let φe : ℕ → (∀ p ∈ r.primeFactors, ℕ) := fun m p _ => m.factorization p
  have hval : ∀ n ∈ F, ((n : ℝ))⁻¹
      = ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (n.factorization (q : ℕ)) := by
    intro n hn
    obtain ⟨hn0, _, hnrad⟩ := hF n hn
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [inv_eq_prod_primeFactors hn0, hpf, ← Finset.prod_attach]
  have hinj : Set.InjOn φe ↑F := by
    intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    obtain ⟨ha0, _, harad⟩ := hF a ha
    obtain ⟨hb0, _, hbrad⟩ := hF b hb
    apply Nat.eq_of_factorization_eq ha0 hb0
    intro q
    by_cases hq : q ∈ r.primeFactors
    · exact congrFun (congrFun hab q) hq
    · have hqa : a.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors harad]
        exact hq
      have hqb : b.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors hbrad]
        exact hq
      rw [hqa, hqb]
  have hsub : F.image φe ⊆ r.primeFactors.pi (fun _ => Finset.Icc 1 x) := by
    refine Finset.forall_mem_image.2 fun n hnF => ?_
    obtain ⟨hn0, hnx, hnrad⟩ := hF n hnF
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [Finset.mem_pi]
    intro p hp
    change n.factorization p ∈ Finset.Icc 1 x
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have hpn : p ∈ n.primeFactors := by rw [hpf]; exact hp
      exact (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hpn)
    · have hlt : n.factorization p < n := Nat.factorization_lt p hn0
      omega
  calc ∑ n ∈ F, ((n : ℝ))⁻¹
      = ∑ e ∈ F.image φe,
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl (fun n hn => hval n hn)
    _ ≤ ∑ e ∈ r.primeFactors.pi (fun _ => Finset.Icc 1 x),
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact Finset.prod_nonneg (fun q _ => by positivity)
    _ = ∏ p ∈ r.primeFactors, ∑ j ∈ Finset.Icc 1 x, ((p : ℝ))⁻¹ ^ j :=
        (Finset.prod_sum r.primeFactors (fun _ => Finset.Icc 1 x)
          (fun p j => ((p : ℝ))⁻¹ ^ j)).symm
    _ ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := by
        apply Finset.prod_le_prod
        · intro p _
          exact Finset.sum_nonneg (fun j _ => by positivity)
        · intro p hp
          exact geom_inv_bound (Nat.prime_of_mem_primeFactors hp) x
    _ = ((Nat.totient r : ℝ))⁻¹ := by
        rw [totient_squarefree_cast hr, ← Finset.prod_inv_distrib]
lemma copHarmonic_eq (x B : ℕ) :
    copHarmonic x B
      = ∑ n ∈ (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B), ((n : ℝ))⁻¹ := by
  unfold copHarmonic
  simp_rw [one_div]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  · intro n hn hn'
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_filter, not_and] at hn'
    have : n = 0 := by
      by_contra h0
      exact absurd ⟨h0, hn.2⟩ (hn' hn.1)
    simp [this]
lemma copHarmonic_le_phiAtomSum (x B : ℕ) : copHarmonic x B ≤ phiAtomSum x B := by
  classical
  rw [copHarmonic_eq]
  set dom := (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B) with hdom
  have hmaps : ∀ n ∈ dom, rad n ∈ sqfCop x B := by
    intro n hn
    rw [hdom, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnx, hn0, hncop⟩ := hn
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, rad_squarefree n, Nat.Coprime.coprime_dvd_left hdvd hncop⟩
    calc rad n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      _ < x := hnx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => ((n : ℝ))⁻¹)]
  unfold phiAtomSum
  simp_rw [one_div]
  apply Finset.sum_le_sum
  intro r hr
  rw [sqfCop, Finset.mem_filter] at hr
  refine fiber_sum_le_inv_totient (x := x) hr.2.1 _ (fun n hn => ?_)
  rw [Finset.mem_filter, hdom, Finset.mem_filter, Finset.mem_range] at hn
  exact ⟨hn.1.2.1, hn.1.1, hn.2⟩
def copRes (B : ℕ) : Finset ℕ := (Finset.range B).filter (fun a => Nat.Coprime a B)
lemma coprime_mod_iff {n B : ℕ} : Nat.Coprime (n % B) B ↔ Nat.Coprime n B := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
lemma copRes_card (B : ℕ) : (copRes B).card = Nat.totient B := by
  rw [Nat.totient_eq_card_coprime]
  unfold copRes
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [Nat.coprime_comm]
lemma block_coprime_card (B : ℕ) (hB : 0 < B) (j : ℕ) :
    ((Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B)).card
      = Nat.totient B := by
  have h := block_count B (copRes B) hB (j * B)
  have hfilter : (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => n % B ∈ copRes B)
      = (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B) := by
    apply Finset.filter_congr
    intro n _
    simp only [copRes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hc⟩; exact coprime_mod_iff.mp hc
    · intro hc; exact ⟨Nat.mod_lt _ hB, coprime_mod_iff.mpr hc⟩
  have hinter : copRes B ∩ Finset.range B = copRes B :=
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  rw [hfilter, hinter, copRes_card] at h
  exact h
lemma block_sum_lower (B : ℕ) (hB : 0 < B) (j : ℕ) :
    (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) ≤
      ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n := by
  have hpos : (0 : ℝ) < ((j : ℝ) + 1) * B := by positivity
  have hle : ∀ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / (((j : ℝ) + 1) * B) ≤ (1 : ℝ) / n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : 0 < n := by omega
    have h2 : n ≤ (j + 1) * B := by
      have : (j + 1) * B = j * B + B := by ring
      omega
    apply one_div_le_one_div_of_le
    · exact_mod_cast h1
    · exact_mod_cast h2
  have := Finset.card_nsmul_le_sum _ _ _ hle
  rw [block_coprime_card B hB j, nsmul_eq_mul] at this
  calc (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B : ℝ) * ((1 : ℝ) / (((j : ℝ) + 1) * B)) := by ring
    _ ≤ _ := this
lemma block_sum_upper (B : ℕ) (hB : 0 < B) (j : ℕ) (hj : 1 ≤ j) :
    ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) / ((j : ℝ) * B) := by
  have hpos : (0 : ℝ) < (j : ℝ) * B := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    positivity
  have hle : ∀ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ (1 : ℝ) / ((j : ℝ) * B) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : j * B < n := by omega
    apply one_div_le_one_div_of_le hpos
    exact_mod_cast h1.le
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [block_coprime_card B hB j, nsmul_eq_mul] at this
  calc ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) * ((1 : ℝ) / ((j : ℝ) * B)) := this
    _ = (Nat.totient B : ℝ) / ((j : ℝ) * B) := by ring
lemma block_sum_upper_zero (B : ℕ) (hB : 0 < B) :
    ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) := by
  have hle : ∀ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ 1 := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : 1 ≤ n := by omega
    have h1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    rw [div_le_one (by linarith)]
    exact h1R
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [block_coprime_card B hB 0, nsmul_eq_mul, mul_one] at this
  exact this
lemma sum_Icc_mul_eq_sum_blocks (B : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), f n
      = ∑ j ∈ Finset.range q,
          ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
            f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * B = q * B + B := by ring
    have hsplit : Finset.Icc 1 ((q + 1) * B)
        = Finset.Icc 1 (q * B) ∪ Finset.Ico (q * B + 1) (q * B + 1 + B) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, hmul]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * B)) (Finset.Ico (q * B + 1) (q * B + 1 + B)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico] at hn'
      omega
    rw [hsplit, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, Finset.sum_range_succ]
lemma harmonic_real (q : ℕ) :
    ((harmonic q : ℚ) : ℝ) = ∑ j ∈ Finset.range q, ((j : ℝ) + 1)⁻¹ := by
  unfold harmonic
  push_cast
  rfl
lemma sum_block_main (B : ℕ) (q : ℕ) :
    ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := by
  rw [harmonic_real, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
lemma copHarmonic_lower (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ copHarmonic x B := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  set q := (x - 1) / B with hq
  have hxq : x ≤ (q + 1) * B := by
    have h1 : B * q + (x - 1) % B = x - 1 := Nat.div_add_mod (x - 1) B
    have h2 : (x - 1) % B < B := Nat.mod_lt _ hB0
    have h3 : (q + 1) * B = B * q + B := by ring
    omega
  have hA : ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
      ≤ copHarmonic x B := by
    unfold copHarmonic
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      have hqx : q * B ≤ x - 1 := Nat.div_mul_le_self (x - 1) B
      exact ⟨by omega, hn.2⟩
    · intro n _ _
      positivity
  have hB1 : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := by
    rw [sum_Icc_mul_eq_sum_blocks]
    exact Finset.sum_le_sum (fun j _ => block_sum_lower B hB0 j)
  have hC : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := sum_block_main B q
  have hD : Real.log x - Real.log B ≤ ((harmonic q : ℚ) : ℝ) := by
    have h1 : Real.log ((q : ℝ) + 1) ≤ ((harmonic q : ℚ) : ℝ) := by
      have h := log_add_one_le_harmonic q
      push_cast at h
      exact h
    have h2 : Real.log x - Real.log B ≤ Real.log ((q : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hBR)]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hBR]
      have : (x : ℝ) ≤ ((q + 1) * B : ℕ) := by exact_mod_cast hxq
      push_cast at this
      linarith
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  calc (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      = (Nat.totient B / B : ℝ) * (Real.log x - Real.log B) := by ring
    _ ≤ (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hD hnn
    _ = ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) := hC.symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := hB1
    _ ≤ copHarmonic x B := hA
theorem phiAtom_lower (B : ℕ) (hB : B ≠ 0) :
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
      (Nat.totient B / B : ℝ) * Real.log x - C ≤ phiAtomSum x B := by
  refine ⟨(Nat.totient B / B : ℝ) * Real.log B, fun x hx => ?_⟩
  calc (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ copHarmonic x B := copHarmonic_lower B hB x hx
    _ ≤ phiAtomSum x B := copHarmonic_le_phiAtomSum x B
lemma sum_divisors_inv_totient_ge {r : ℕ} (hr : Squarefree r) :
    (r : ℝ) / (Nat.totient r) ≤ ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) := by
  classical
  have hr0 : r ≠ 0 := hr.ne_zero
  have hprime : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hcast : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hr]
    rw [Nat.cast_prod]
  have hL : (r : ℝ) / (Nat.totient r) = ∏ p ∈ r.primeFactors, (((p : ℝ) - 1)⁻¹ + 1) := by
    rw [totient_squarefree_cast hr, hcast, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hL, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  have hval : ∀ t ∈ r.primeFactors.powerset,
      ∏ p ∈ t, ((p : ℝ) - 1)⁻¹ = (1 : ℝ) / (Nat.totient (∏ p ∈ t, p)) := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hdvd : (∏ p ∈ t, p) ∣ r := by
      have h := Finset.prod_dvd_prod_of_subset t r.primeFactors (fun p => p) ht
      rwa [Nat.prod_primeFactors_of_squarefree hr] at h
    have hsq : Squarefree (∏ p ∈ t, p) := hr.squarefree_of_dvd hdvd
    have hpf : (∏ p ∈ t, p).primeFactors = t :=
      Nat.primeFactors_prod (fun p hp => hprime p (ht hp))
    rw [totient_squarefree_cast hsq, hpf, one_div, ← Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl hval]
  have hinj : Set.InjOn (fun t => ∏ p ∈ t, p)
      (r.primeFactors.powerset : Set (Finset ℕ)) := by
    intro t1 h1 t2 h2 h12
    simp only [Finset.mem_coe, Finset.mem_powerset] at h1 h2
    simp only at h12
    have k1 : (∏ p ∈ t1, p).primeFactors = t1 :=
      Nat.primeFactors_prod (fun p hp => hprime p (h1 hp))
    have k2 : (∏ p ∈ t2, p).primeFactors = t2 :=
      Nat.primeFactors_prod (fun p hp => hprime p (h2 hp))
    rw [← k1, ← k2, h12]
  calc ∑ t ∈ r.primeFactors.powerset, (1 : ℝ) / (Nat.totient (∏ p ∈ t, p))
      = ∑ d ∈ r.primeFactors.powerset.image (fun t => ∏ p ∈ t, p),
          (1 : ℝ) / (Nat.totient d) :=
        (Finset.sum_image (f := fun d => (1 : ℝ) / (Nat.totient d)) hinj).symm
    _ ≤ ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          rw [Finset.mem_image] at hd
          obtain ⟨t, ht, rfl⟩ := hd
          rw [Finset.mem_powerset] at ht
          rw [Nat.mem_divisors]
          refine ⟨?_, hr0⟩
          have h := Finset.prod_dvd_prod_of_subset t r.primeFactors (fun p => p) ht
          rwa [Nat.prod_primeFactors_of_squarefree hr] at h
        · intro d _ _
          positivity
lemma inv_totient_le_sum_antidiag {r : ℕ} (hr : Squarefree r) :
    (1 : ℝ) / (Nat.totient r) ≤
      ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hcongr : ∀ de ∈ r.divisorsAntidiagonal,
      (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) = 1 / r * (1 / Nat.totient de.1) := by
    intro de hde
    rw [Nat.mem_divisorsAntidiagonal] at hde
    have hprod : (de.1 : ℝ) * de.2 = (r : ℝ) := by exact_mod_cast congrArg Nat.cast hde.1
    rw [hprod, div_mul_div_comm, one_mul]
  have hinj : Set.InjOn Prod.fst (r.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    intro p1 h1 p2 h2 h12
    simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at h1 h2
    have h10 : p1.1 ≠ 0 := by
      rintro h
      rw [h, zero_mul] at h1
      exact h1.2 h1.1.symm
    refine Prod.ext h12 ?_
    have hmul : p1.1 * p1.2 = p1.1 * p2.2 := by
      rw [h1.1, h12, h2.1]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h10) hmul
  have hsum_eq : ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d)
      = ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (Nat.totient de.1) := by
    rw [← Nat.image_fst_divisorsAntidiagonal,
      Finset.sum_image (f := fun d => (1 : ℝ) / (Nat.totient d)) hinj]
  have hφ : (0 : ℝ) < Nat.totient r := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr0)
  calc (1 : ℝ) / (Nat.totient r) = 1 / r * ((r : ℝ) / (Nat.totient r)) := by
        field_simp
    _ ≤ 1 / r * ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) :=
        mul_le_mul_of_nonneg_left (sum_divisors_inv_totient_ge hr) (by positivity)
    _ = 1 / r * ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (Nat.totient de.1) := by
        rw [hsum_eq]
    _ = ∑ de ∈ r.divisorsAntidiagonal, 1 / (r : ℝ) * (1 / Nat.totient de.1) :=
        Finset.mul_sum _ _ _
    _ = ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) :=
        (Finset.sum_congr rfl hcongr).symm
lemma phiAtomSum_le_mul (x B : ℕ) :
    phiAtomSum x B ≤
      (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := by
  classical
  have hmem : ∀ r ∈ sqfCop x B, Squarefree r ∧ Nat.Coprime r B ∧ r < x := by
    intro r hr
    rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨hr.2.1, hr.2.2, hr.1⟩
  have h1 : phiAtomSum x B ≤ ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
      (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) :=
    Finset.sum_le_sum (fun r hr => inv_totient_le_sum_antidiag (hmem r hr).1)
  have hdisj : (↑(sqfCop x B) : Set ℕ).PairwiseDisjoint
      (fun r => r.divisorsAntidiagonal) := by
    intro r1 _ r2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
    exact hne (hp1.1.symm.trans hp2.1)
  have h2 : ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      = ∑ de ∈ (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal),
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := (Finset.sum_biUnion hdisj).symm
  have h3 : (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal)
      ⊆ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨r, hr, hpr⟩ := hp
    rw [Nat.mem_divisorsAntidiagonal] at hpr
    obtain ⟨hsqr, hcop, hrx⟩ := hmem r hr
    obtain ⟨hprod, hr0⟩ := hpr
    have hd1 : p.1 ∣ r := ⟨p.2, hprod.symm⟩
    have hd2 : p.2 ∣ r := ⟨p.1, by rw [← hprod, mul_comm]⟩
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [Finset.mem_product]
    constructor
    · rw [sqfCop, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hrpos hd1) hrx, hsqr.squarefree_of_dvd hd1,
        Nat.Coprime.coprime_dvd_left hd1 hcop⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hrpos hd2) hrx,
        Nat.Coprime.coprime_dvd_left hd2 hcop⟩
  have h4 : ∑ de ∈ (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal),
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      ≤ ∑ de ∈ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)),
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg h3
    intro de _ _
    positivity
  have h5 : ∑ de ∈ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)),
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      = (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := by
    rw [Finset.sum_product]
    unfold copHarmonic
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [div_mul_div_comm, one_mul]
    congr 1
    ring
  calc phiAtomSum x B
      ≤ ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := h1
    _ = _ := h2
    _ ≤ _ := h4
    _ = _ := h5
lemma sum_inv_mul_sqrt_aux (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d * Real.sqrt d) ≤ 2 - 2 / Real.sqrt N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h1 | h1
    · interval_cases n
      simp [Real.sqrt_one]
    · have ihn := ih h1
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      set a := Real.sqrt n with ha
      set b := Real.sqrt ((n : ℝ) + 1) with hb
      have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
      have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have ha2 : a ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
      have hb2 : b ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
      have key : (1 : ℝ) / (((n : ℝ) + 1) * b) ≤ 2 / a - 2 / b := by
        have hba : (b - a) * (b + a) = 1 := by linear_combination hb2 - ha2
        have hd2 : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
          rw [div_sub_div _ _ (ne_of_gt ha0) (ne_of_gt hb0)]
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (2 * a * b) * hba
        rw [hd2, ← hb2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) ha0.le) hb0.le,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hb0.le) hb0.le]
      have htop : (1 : ℝ) / ((((n + 1) : ℕ) : ℝ) * Real.sqrt (((n + 1) : ℕ) : ℝ))
          = (1 : ℝ) / (((n : ℝ) + 1) * b) := by
        rw [hb]
        push_cast
        rfl
      have hsqN : Real.sqrt (((n + 1) : ℕ) : ℝ) = b := by
        rw [hb]
        push_cast
        rfl
      rw [htop, hsqN]
      have hlast : 2 - 2 / a + (1 : ℝ) / (((n : ℝ) + 1) * b) ≤ 2 - 2 / b := by
        linarith [key]
      calc ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d * Real.sqrt d) + 1 / (((n : ℝ) + 1) * b)
          ≤ (2 - 2 / a) + 1 / (((n : ℝ) + 1) * b) := by linarith [ihn]
        _ ≤ 2 - 2 / b := hlast
lemma sum_inv_mul_sqrt_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d * Real.sqrt d) ≤ 2 := by
  rcases Nat.lt_or_ge N 1 with h | h
  · interval_cases N
    simp
  · have h1 := sum_inv_mul_sqrt_aux N h
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    have h3 : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
    have h4 : 0 < 2 / Real.sqrt N := by positivity
    linarith
lemma le_two_mul_totient_sq {d : ℕ} (hd : Squarefree d) :
    d ≤ 2 * Nat.totient d ^ 2 := by
  classical
  have hstep : ∀ p ∈ d.primeFactors, p ≠ 2 → p ≤ (p - 1) ^ 2 := by
    intro p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    have hk : 2 ≤ p - 1 := by omega
    calc p ≤ 2 * (p - 1) := by omega
      _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ hk
      _ = (p - 1) ^ 2 := (sq (p - 1)).symm
  rw [totient_squarefree hd]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  rw [← Finset.prod_pow]
  by_cases h2 : 2 ∈ d.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ (fun p => (p - 1) ^ 2) h2]
    have h11 : (2 - 1 : ℕ) ^ 2 = 1 := rfl
    rw [h11, one_mul]
    have hprod : ∏ p ∈ d.primeFactors.erase 2, p
        ≤ ∏ p ∈ d.primeFactors.erase 2, (p - 1) ^ 2 :=
      Finset.prod_le_prod' (fun p hp =>
        hstep p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
    exact Nat.mul_le_mul_left _ hprod
  · calc ∏ p ∈ d.primeFactors, p
        ≤ ∏ p ∈ d.primeFactors, (p - 1) ^ 2 :=
          Finset.prod_le_prod' (fun p hp => hstep p hp (fun h => h2 (h ▸ hp)))
      _ ≤ 2 * ∏ p ∈ d.primeFactors, (p - 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
lemma inv_mul_totient_le {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) :
    (1 : ℝ) / (d * Nat.totient d) ≤ Real.sqrt 2 * ((1 : ℝ) / (d * Real.sqrt d)) := by
  have hφ : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  have hφR : (0 : ℝ) < Nat.totient d := by exact_mod_cast hφ
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq : Real.sqrt d ≤ Real.sqrt 2 * Nat.totient d := by
    have h1 : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by
      exact_mod_cast le_two_mul_totient_sq hd
    calc Real.sqrt d ≤ Real.sqrt (2 * (Nat.totient d : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Nat.totient d := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hφR.le]
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (1 : ℝ) * ((d : ℝ) * Real.sqrt d) = (d : ℝ) * Real.sqrt d := one_mul _
    _ ≤ (d : ℝ) * (Real.sqrt 2 * Nat.totient d) := mul_le_mul_of_nonneg_left hsq hdR.le
    _ = Real.sqrt 2 * ((d : ℝ) * Nat.totient d) := by ring
lemma sum_inv_mul_totient_le (x B : ℕ) :
    ∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d) ≤ 4 := by
  classical
  set f : ℕ → ℝ := fun d => (1 : ℝ) / (d * Nat.totient d) with hf
  have hf1 : f 1 = 1 := by simp [hf]
  have hnn : ∀ d, 0 ≤ f d := fun d => by rw [hf]; positivity
  have hsplit : ∑ d ∈ sqfCop x B, f d ≤ f 1 + ∑ d ∈ (sqfCop x B).erase 1, f d := by
    by_cases h : 1 ∈ sqfCop x B
    · exact le_of_eq (Finset.add_sum_erase _ f h).symm
    · rw [Finset.erase_eq_of_notMem h]
      linarith [hnn 1]
  have herase : ∑ d ∈ (sqfCop x B).erase 1, f d ≤ Real.sqrt 2 * 2 := by
    have hsub : (sqfCop x B).erase 1 ⊆ Finset.Icc 2 x := by
      intro d hd
      have hne := Finset.ne_of_mem_erase hd
      have hmem := Finset.mem_of_mem_erase hd
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hmem
      have h0 : d ≠ 0 := hmem.2.1.ne_zero
      rw [Finset.mem_Icc]
      omega
    calc ∑ d ∈ (sqfCop x B).erase 1, f d
        ≤ ∑ d ∈ (sqfCop x B).erase 1, Real.sqrt 2 * ((1 : ℝ) / (d * Real.sqrt d)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hne := Finset.ne_of_mem_erase hd
          have hmem := Finset.mem_of_mem_erase hd
          rw [sqfCop, Finset.mem_filter] at hmem
          have h0 : d ≠ 0 := hmem.2.1.ne_zero
          exact inv_mul_totient_le hmem.2.1 (by omega)
      _ = Real.sqrt 2 * ∑ d ∈ (sqfCop x B).erase 1, (1 : ℝ) / (d * Real.sqrt d) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * ∑ d ∈ Finset.Icc 2 x, (1 : ℝ) / (d * Real.sqrt d) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          positivity
      _ ≤ Real.sqrt 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le x) (Real.sqrt_nonneg 2)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  calc ∑ d ∈ sqfCop x B, f d ≤ f 1 + ∑ d ∈ (sqfCop x B).erase 1, f d := hsplit
    _ ≤ 1 + Real.sqrt 2 * 2 := by rw [hf1]; linarith [herase]
    _ ≤ 4 := by linarith
lemma copHarmonic_upper (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    copHarmonic x B ≤ (Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1) := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  set q := (x - 1) / B with hq
  have hxq : x ≤ (q + 1) * B := by
    have h1 : B * q + (x - 1) % B = x - 1 := Nat.div_add_mod (x - 1) B
    have h2 : (x - 1) % B < B := Nat.mod_lt _ hB0
    have h3 : (q + 1) * B = B * q + B := by ring
    omega
  have hA : copHarmonic x B ≤
      ∑ n ∈ (Finset.Icc 1 ((q + 1) * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := by
    rw [copHarmonic_eq]
    simp_rw [one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hn.2.2⟩
    · intro n _ _
      positivity
  rw [sum_Icc_mul_eq_sum_blocks B _ (q + 1)] at hA
  rw [Finset.sum_range_succ'] at hA
  have hb0 : ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ (Nat.totient B : ℝ) :=
    block_sum_upper_zero B hB0
  have hbj : ∑ j ∈ Finset.range q,
        ∑ n ∈ (Finset.Ico ((j + 1) * B + 1) ((j + 1) * B + 1 + B)).filter
          (fun n => Nat.Coprime n B), (1 : ℝ) / n
      ≤ ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) := by
    apply Finset.sum_le_sum
    intro j _
    have h := block_sum_upper B hB0 (j + 1) (by omega)
    push_cast at h
    exact h
  have hharm : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := sum_block_main B q
  have hlog : ((harmonic q : ℚ) : ℝ) ≤ 1 + Real.log x := by
    have h1 := harmonic_le_one_add_log q
    have h2 : Real.log q ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h]
        norm_num
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
      · apply Real.log_le_log (by exact_mod_cast h)
        have hqx : q ≤ x := by
          have := Nat.div_le_self (x - 1) B
          omega
        exact_mod_cast hqx
    linarith
  have hratio : (Nat.totient B / B : ℝ) ≤ 1 := by
    rw [div_le_one hBR]
    exact_mod_cast Nat.totient_le B
  have hratio0 : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  have hmain : (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ)
      ≤ (Nat.totient B / B : ℝ) * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_left hlog hratio0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  calc copHarmonic x B
      ≤ (∑ j ∈ Finset.range q,
          ∑ n ∈ (Finset.Ico ((j + 1) * B + 1) ((j + 1) * B + 1 + B)).filter
            (fun n => Nat.Coprime n B), (1 : ℝ) / n)
        + ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
            (fun n => Nat.Coprime n B), (1 : ℝ) / n := hA
    _ ≤ (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) + (Nat.totient B : ℝ) := by
        rw [← hharm]
        linarith [hbj, hb0]
    _ ≤ (Nat.totient B / B : ℝ) * (1 + Real.log x) + (Nat.totient B : ℝ) := by
        linarith [hmain]
    _ ≤ (Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1) := by
        have : (Nat.totient B / B : ℝ) * (1 + Real.log x)
            = (Nat.totient B / B : ℝ) + (Nat.totient B / B : ℝ) * Real.log x := by ring
        linarith [hratio]
theorem phiAtom_upper_lossy (B : ℕ) (hB : B ≠ 0) :
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
      phiAtomSum x B ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x) + C := by
  refine ⟨4 * ((Nat.totient B : ℝ) + 1), fun x hx => ?_⟩
  have h1 := phiAtomSum_le_mul x B
  have h2 := sum_inv_mul_totient_le x B
  have h3 := copHarmonic_upper B hB x hx
  have hch : 0 ≤ copHarmonic x B := by
    unfold copHarmonic
    apply Finset.sum_nonneg
    intro n _
    positivity
  calc phiAtomSum x B
      ≤ (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := h1
    _ ≤ 4 * copHarmonic x B := mul_le_mul_of_nonneg_right h2 hch
    _ ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1)) := by
        linarith [h3]
    _ = 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := by
        ring
theorem phiAtom_upper_fallback (B : ℕ) (hB : B ≠ 0) :
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → phiAtomSum x B ≤ C * (1 + Real.log x) := by
  refine ⟨4 * ((Nat.totient B : ℝ) + 1) + 4, fun x hx => ?_⟩
  have h1 := phiAtomSum_le_mul x B
  have h2 := sum_inv_mul_totient_le x B
  have h3 := copHarmonic_upper B hB x hx
  have hch : 0 ≤ copHarmonic x B := by
    unfold copHarmonic
    apply Finset.sum_nonneg
    intro n _
    positivity
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hBR : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hratio : (Nat.totient B / B : ℝ) ≤ 1 := by
    rw [div_le_one hBR]
    exact_mod_cast Nat.totient_le B
  have hφ0 : (0 : ℝ) ≤ (Nat.totient B : ℝ) := Nat.cast_nonneg _
  have hratio0 : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  have hbase : phiAtomSum x B
      ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := by
    calc phiAtomSum x B
        ≤ (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := h1
      _ ≤ 4 * copHarmonic x B := mul_le_mul_of_nonneg_right h2 hch
      _ ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1)) := by
          linarith [h3]
      _ = 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := by
          ring
  have hstep : 4 * ((Nat.totient B / B : ℝ) * Real.log x) ≤ 4 * Real.log x := by
    have := mul_le_mul_of_nonneg_right hratio hlogx
    linarith
  calc phiAtomSum x B
      ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := hbase
    _ ≤ 4 * Real.log x + 4 * ((Nat.totient B : ℝ) + 1) := by linarith [hstep]
    _ ≤ (4 * ((Nat.totient B : ℝ) + 1) + 4) * (1 + Real.log x) := by
        linarith only [hlogx, mul_nonneg hφ0 hlogx]
end Salt.Maynard
end

-- Salt.LS.PhiSum
section
open Salt.Maynard (sum_divisors_inv_totient_ge sum_inv_mul_totient_le sqfCop)
open Salt.M3Expansion (rad rad_squarefree rad_eq_primeFactors)
namespace Salt.LS
private lemma totient_cast_eq (n : ℕ) :
    (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
  have h : ((Nat.totient n : ℚ) : ℝ)
      = (((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℚ))⁻¹) : ℚ) : ℝ) := by
    rw [Nat.totient_eq_mul_prod_factors n]
  push_cast at h
  exact h
lemma inv_totient_le_sum (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / (Nat.totient m : ℝ)
      ≤ ∑ d ∈ m.divisors,
          (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hrad0 : rad m ≠ 0 := (rad_squarefree m).ne_zero
  have hraddvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
  have hpf : (rad m).primeFactors = m.primeFactors := (rad_eq_primeFactors rfl).symm
  have hφm := totient_cast_eq m
  have hφr := totient_cast_eq (rad m)
  rw [hpf] at hφr
  have hφm_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφr_pos : (0 : ℝ) < (Nat.totient (rad m) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hrad0)
  have hratio : (m : ℝ) / (Nat.totient m : ℝ) = (rad m : ℝ) / (Nat.totient (rad m) : ℝ) := by
    rw [div_eq_div_iff hφm_pos.ne' hφr_pos.ne', hφm, hφr]; ring
  have hge : (rad m : ℝ) / (Nat.totient (rad m) : ℝ)
      ≤ ∑ d ∈ (rad m).divisors, (1 : ℝ) / (Nat.totient d : ℝ) :=
    sum_divisors_inv_totient_ge (rad_squarefree m)
  have hconv : ∑ d ∈ (rad m).divisors, (1 : ℝ) / (Nat.totient d : ℝ)
      ≤ ∑ d ∈ m.divisors, (if Squarefree d then (1 : ℝ) else 0) / (Nat.totient d : ℝ) := by
    have hL : ∑ d ∈ (rad m).divisors, (1 : ℝ) / (Nat.totient d : ℝ)
        = ∑ d ∈ (rad m).divisors,
            (if Squarefree d then (1 : ℝ) else 0) / (Nat.totient d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have : Squarefree d := (rad_squarefree m).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      rw [if_pos this]
    rw [hL]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hm0 hraddvd)
    intro d _ _
    split_ifs <;> positivity
  have hstep : (m : ℝ) / (Nat.totient m : ℝ)
      ≤ ∑ d ∈ m.divisors, (if Squarefree d then (1 : ℝ) else 0) / (Nat.totient d : ℝ) := by
    rw [hratio]; exact hge.trans hconv
  have hmR0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have key := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  rw [show (1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) = 1 / (Nat.totient m : ℝ) by
      field_simp] at key
  rw [Finset.mul_sum] at key
  refine key.trans (le_of_eq (Finset.sum_congr rfl (fun d _ => ?_)))
  rw [div_mul_div_comm, one_mul]
lemma sum_inv_dvd_multiples_le (d Q : ℕ) (hd : 1 ≤ d) (hdQ : d ≤ Q) :
    ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d ∣ m), (1 : ℝ) / m
      ≤ (1 + Real.log Q) / d := by
  have hd0 : 0 < d := hd
  have hset : (Finset.Icc 1 Q).filter (fun m => d ∣ m)
      = (Finset.Icc 1 (Q / d)).image (fun e => d * e) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmQ⟩, e, rfl⟩
      have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | h
        · simp at hm1
        · exact h
      exact ⟨e, ⟨he1, by rw [Nat.le_div_iff_mul_le hd0, Nat.mul_comm]; exact hmQ⟩, rfl⟩
    · rintro ⟨e, ⟨he1, heQ⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hd0] at heQ
      exact ⟨⟨Nat.mul_pos hd0 he1, by rw [Nat.mul_comm]; exact heQ⟩, e, rfl⟩
  rw [hset, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd0 hab)]
  simp only [Nat.cast_mul]
  have hfac : ∑ e ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / ((d : ℝ) * (e : ℝ))
      = (1 / (d : ℝ)) * ∑ e ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [one_div_mul_one_div]
  rw [hfac]
  have hEq : ((harmonic (Q / d) : ℚ) : ℝ)
      = ∑ e ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / e := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    rw [one_div]
  have hharm : ∑ e ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / e ≤ 1 + Real.log Q := by
    rw [← hEq]
    have hlog : Real.log ((Q / d : ℕ) : ℝ) ≤ Real.log Q := by
      apply Real.log_le_log
      · have h1 : 1 ≤ Q / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
      · exact_mod_cast Nat.div_le_self Q d
    calc ((harmonic (Q / d) : ℚ) : ℝ)
        ≤ 1 + Real.log ((Q / d : ℕ) : ℝ) := harmonic_le_one_add_log (Q / d)
      _ ≤ 1 + Real.log Q := by linarith
  calc (1 / (d : ℝ)) * ∑ e ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / e
      ≤ (1 / (d : ℝ)) * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (1 + Real.log Q) / d := by rw [mul_comm, mul_one_div]
theorem sum_inv_totient_le (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) ≤ 4 * (1 + Real.log Q) := by
  have h1 : ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 Q, ∑ d ∈ m.divisors,
          (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ)) := by
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact inv_totient_le_sum m hm.1
  have hstep1 : ∀ m ∈ Finset.Icc 1 Q,
      ∑ d ∈ m.divisors,
          (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ))
        = ∑ d ∈ Finset.Icc 1 Q,
            (if d ∈ m.divisors then
              (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ)) else 0) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hd
      exact ⟨⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hm.2⟩, hd⟩
    · rintro ⟨_, hd⟩; exact hd
  have h2 : ∑ m ∈ Finset.Icc 1 Q, ∑ d ∈ m.divisors,
              (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ))
      = ∑ d ∈ Finset.Icc 1 Q, ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d ∣ m),
              (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ)) := by
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hiff : (d ∈ m.divisors) ↔ (d ∣ m) := by
      rw [Nat.mem_divisors]; exact and_iff_left (by omega : m ≠ 0)
    simp only [hiff]
  have h3 : ∑ d ∈ Finset.Icc 1 Q, ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d ∣ m),
              (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ))
      ≤ (1 + Real.log Q) * ∑ d ∈ Finset.Icc 1 Q,
              (if Squarefree d then (1 : ℝ) else 0) / ((d : ℝ) * (Nat.totient d : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨hd1, hdQ⟩ := hd
    have hd0R : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    by_cases hsf : Squarefree d
    · simp only [if_pos hsf]
      have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hφne : (Nat.totient d : ℝ) ≠ 0 := hφpos.ne'
      have hfac : ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d ∣ m),
              (1 : ℝ) / ((m : ℝ) * (Nat.totient d : ℝ))
          = (1 / (Nat.totient d : ℝ))
              * ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d ∣ m), (1 : ℝ) / m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [one_div_mul_one_div, mul_comm (Nat.totient d : ℝ) (m : ℝ)]
      rw [hfac]
      have hmul := sum_inv_dvd_multiples_le d Q hd1 hdQ
      have hrhs : (1 + Real.log Q) * (1 / ((d : ℝ) * (Nat.totient d : ℝ)))
          = (1 / (Nat.totient d : ℝ)) * ((1 + Real.log Q) / d) := by
        field_simp
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
    · simp [if_neg hsf]
  have h4 : ∑ d ∈ Finset.Icc 1 Q,
        (if Squarefree d then (1 : ℝ) else 0) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 4 := by
    have hset : (Finset.Icc 1 Q).filter Squarefree = sqfCop (Q + 1) 1 := by
      ext d
      simp only [sqfCop, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨hd1, hdQ⟩, hsf⟩
        exact ⟨by omega, hsf, Nat.coprime_one_right d⟩
      · rintro ⟨hdQ, hsf, _⟩
        refine ⟨⟨?_, by omega⟩, hsf⟩
        rcases Nat.eq_zero_or_pos d with rfl | h
        · exact absurd hsf not_squarefree_zero
        · exact h
    have step1 : ∑ d ∈ Finset.Icc 1 Q,
          (if Squarefree d then (1 : ℝ) else 0) / ((d : ℝ) * (Nat.totient d : ℝ))
        = ∑ d ∈ Finset.Icc 1 Q,
            if Squarefree d then (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    rw [step1, ← Finset.sum_filter, hset]
    exact sum_inv_mul_totient_le (Q + 1) 1
  have hlogQ : (0 : ℝ) ≤ 1 + Real.log Q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Q by exact_mod_cast hQ)
    linarith
  calc ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 Q, ∑ d ∈ m.divisors,
          (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ)) := h1
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d ∣ m),
          (if Squarefree d then (1 : ℝ) else 0) / ((m : ℝ) * (Nat.totient d : ℝ)) := h2
    _ ≤ (1 + Real.log Q) * ∑ d ∈ Finset.Icc 1 Q,
          (if Squarefree d then (1 : ℝ) else 0) / ((d : ℝ) * (Nat.totient d : ℝ)) := h3
    _ ≤ (1 + Real.log Q) * 4 := mul_le_mul_of_nonneg_left h4 hlogQ
    _ = 4 * (1 + Real.log Q) := by ring
theorem sum_inv_totient_dvd_le' {f Q : ℕ} (hf : 1 ≤ f) (hQ : 1 ≤ Q) :
    ∑ q ∈ (Finset.Icc 1 Q).filter (f ∣ ·), (1 / (Nat.totient q : ℝ))
      ≤ (4 / (Nat.totient f : ℝ)) * (1 + Real.log Q) :=
  sum_inv_totient_dvd_le hf (sum_inv_totient_le Q hQ)
end Salt.LS
end

-- Salt.BV.Dispersion
section
namespace Salt.BV
open Finset Salt.LS ArithmeticFunction
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Classical in
noncomputable def primEnergyL1 (y f : ℕ) : ℝ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
    ‖psiChi y χ‖
lemma primEnergyL1_nonneg (y f : ℕ) : 0 ≤ primEnergyL1 y f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
open Classical in
lemma regroupL1_perq {y q Q : ℕ} [NeZero q] (hqQ : q ≤ Q) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖psiChi y χ.primitiveCharacter‖
      ≤ ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q), primEnergyL1 y f := by
  classical
  set D := (Finset.Icc 2 Q).filter (· ∣ q) with hD
  set tt : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) with htt
  set i : DirichletCharacter ℂ q → Σ f : ℕ, DirichletCharacter ℂ f :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩ with hi
  set G : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ := fun p => ‖psiChi y p.2‖ with hG
  set r : (Σ f : ℕ, DirichletCharacter ℂ f) → DirichletCharacter ℂ q :=
    fun p => if h : p.1 ∣ q then DirichletCharacter.changeLevel h p.2 else 1 with hr
  set T := D.sigma tt with hT
  have hri : ∀ χ : DirichletCharacter ℂ q, r (i χ) = χ := by
    intro χ
    simp only [hr, hi]
    rw [dif_pos χ.conductor_dvd_level]
    exact DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
  have hinj : ∀ a ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ∀ b ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, i a = i b → a = b := by
    intro a _ b _ hab
    have h := congrArg r hab
    rwa [hri a, hri b] at h
  have hRHS : ∑ p ∈ T, G p = ∑ f ∈ D, primEnergyL1 y f := by
    rw [hT, Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    simp only [hG, htt, primEnergyL1]
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖psiChi y χ.primitiveCharacter‖
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, G (i χ) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        simp only [hG, hi]
    _ = ∑ p ∈ (Finset.univ.erase 1).image i, G p :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ T, G p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · rw [Finset.image_subset_iff]
          intro χ hχ
          rw [Finset.mem_erase] at hχ
          obtain ⟨hχ1, _⟩ := hχ
          rw [hT, Finset.mem_sigma]
          have hcd : χ.conductor ∣ q := χ.conductor_dvd_level
          have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
          have hc_pos : 0 < χ.conductor := by
            rcases Nat.eq_zero_or_pos χ.conductor with h0 | hp
            · exact absurd (Nat.eq_zero_of_zero_dvd (h0 ▸ hcd)) (NeZero.ne q)
            · exact hp
          have hc_ne1 : χ.conductor ≠ 1 := by
            intro h
            exact hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
          have hc_le : χ.conductor ≤ q := Nat.le_of_dvd hqpos hcd
          simp only [hi]
          refine ⟨?_, ?_⟩
          · rw [hD, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, le_trans hc_le hqQ⟩, hcd⟩
          · rw [htt, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ)⟩
        · intro p _ _; simp only [hG]; positivity
    _ = ∑ f ∈ D, primEnergyL1 y f := hRHS
lemma swapPhi_le {y Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
        ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q), primEnergyL1 y f
      ≤ 4 * (1 + Real.log Q) *
        ∑ f ∈ Finset.Icc 2 Q, (1 / (f.totient : ℝ)) * primEnergyL1 y f := by
  have hdist : ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
        ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q), primEnergyL1 y f
      = ∑ q ∈ Finset.Icc 1 Q, ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q),
          (1 / (q.totient : ℝ)) * primEnergyL1 y f := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum]
  rw [hdist]
  rw [Finset.sum_comm' (t' := Finset.Icc 2 Q) (s' := fun f => (Finset.Icc 1 Q).filter (f ∣ ·))
      (by intro q f; simp only [Finset.mem_filter, Finset.mem_Icc]; tauto)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun f hf => ?_)
  rw [Finset.mem_Icc] at hf
  have hf1 : 1 ≤ f := by omega
  have hPnn : 0 ≤ primEnergyL1 y f := primEnergyL1_nonneg y f
  rw [← Finset.sum_mul]
  have hφsum := sum_inv_totient_dvd_le' hf1 hQ
  calc (∑ q ∈ (Finset.Icc 1 Q).filter (f ∣ ·), (1 / (q.totient : ℝ))) * primEnergyL1 y f
      ≤ ((4 / (f.totient : ℝ)) * (1 + Real.log Q)) * primEnergyL1 y f :=
        mul_le_mul_of_nonneg_right hφsum hPnn
    _ = 4 * (1 + Real.log Q) * ((1 / (f.totient : ℝ)) * primEnergyL1 y f) := by ring
lemma reduced_nonempty {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.range q).filter (Nat.Coprime q)).Nonempty := by
  rw [← Finset.card_pos, ← Nat.totient_eq_card_coprime]
  exact Nat.totient_pos.mpr hq
open Classical in
noncomputable def dispDisc (y q : ℕ) : ℝ :=
  if h : ((Finset.range q).filter (Nat.Coprime q)).Nonempty then
    ((Finset.range q).filter (Nat.Coprime q)).sup' h (fun a => ‖(psiAP y q a : ℂ) -
      psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖)
  else 0
lemma dispDisc_nonneg (y q : ℕ) : 0 ≤ dispDisc y q := by
  rw [dispDisc]
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact le_trans (norm_nonneg _) (Finset.le_sup'
      (fun a => ‖(psiAP y q a : ℂ) - psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖) ha)
  · exact le_refl 0
open Classical in
lemma dispDisc_perq_le {y q Q : ℕ} (hy : 1 ≤ y) (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    dispDisc y q ≤ (q.primeFactors.card : ℝ) * Real.log y
      + (1 / (q.totient : ℝ)) * ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q), primEnergyL1 y f := by
  haveI : NeZero q := ⟨by omega⟩
  have hne := reduced_nonempty hq
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hωnn : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) := by positivity
  set E : ℝ := (q.primeFactors.card : ℝ) * Real.log y with hEdef
  have hEnn : 0 ≤ E := by rw [hEdef]; positivity
  have hV1a : dispDisc y q ≤ (1 / (q.totient : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiChi y χ‖ := by
    rw [dispDisc, dif_pos hne]
    exact psiAP_discrepancy_sup'_le y hne
  have hdesc : ∀ χ : DirichletCharacter ℂ q,
      ‖psiChi y χ‖ ≤ ‖psiChi y χ.primitiveCharacter‖ + E := by
    intro χ
    have hsub := norm_psiChi_sub_primitiveCharacter_le χ hy
    have htri : ‖psiChi y χ‖ ≤ ‖psiChi y χ.primitiveCharacter‖
        + ‖psiChi y χ - psiChi y χ.primitiveCharacter‖ := by
      have hn := norm_add_le (psiChi y χ.primitiveCharacter)
        (psiChi y χ - psiChi y χ.primitiveCharacter)
      rwa [show psiChi y χ.primitiveCharacter + (psiChi y χ - psiChi y χ.primitiveCharacter)
        = psiChi y χ by ring] at hn
    rw [hEdef]; linarith
  set S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 with hSdef
  have hsum_desc : ∑ χ ∈ S, ‖psiChi y χ‖
      ≤ (∑ χ ∈ S, ‖psiChi y χ.primitiveCharacter‖) + (S.card : ℝ) * E := by
    calc ∑ χ ∈ S, ‖psiChi y χ‖
        ≤ ∑ χ ∈ S, (‖psiChi y χ.primitiveCharacter‖ + E) := Finset.sum_le_sum (fun χ _ => hdesc χ)
      _ = (∑ χ ∈ S, ‖psiChi y χ.primitiveCharacter‖) + (S.card : ℝ) * E := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ (q.totient : ℝ) := by
    have h1 : S.card ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card := by
      rw [hSdef]; exact Finset.card_erase_le
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    rw [h2] at h1; exact_mod_cast h1
  have hregroup : ∑ χ ∈ S, ‖psiChi y χ.primitiveCharacter‖
      ≤ ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q), primEnergyL1 y f := regroupL1_perq hqQ
  set P : ℝ := ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q), primEnergyL1 y f with hPdef
  have hPnn : 0 ≤ P := Finset.sum_nonneg (fun f _ => primEnergyL1_nonneg y f)
  have hwc : (1 / (q.totient : ℝ)) * (S.card : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hφpos]; exact hcard
  calc dispDisc y q ≤ (1 / (q.totient : ℝ)) * ∑ χ ∈ S, ‖psiChi y χ‖ := hV1a
    _ ≤ (1 / (q.totient : ℝ)) * ((∑ χ ∈ S, ‖psiChi y χ.primitiveCharacter‖) + (S.card : ℝ) * E) :=
        mul_le_mul_of_nonneg_left hsum_desc (by positivity)
    _ ≤ (1 / (q.totient : ℝ)) * (P + (S.card : ℝ) * E) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [hregroup]
    _ = (1 / (q.totient : ℝ)) * P + ((1 / (q.totient : ℝ)) * (S.card : ℝ)) * E := by ring
    _ ≤ (1 / (q.totient : ℝ)) * P + 1 * E :=
        by have := mul_le_mul_of_nonneg_right hwc hEnn; linarith
    _ = E + (1 / (q.totient : ℝ)) * P := by ring
lemma dispSum_le {y Q : ℕ} (hy : 1 ≤ y) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, dispDisc y q
      ≤ (∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) * Real.log y)
        + 4 * (1 + Real.log Q) *
          ∑ f ∈ Finset.Icc 2 Q, (1 / (f.totient : ℝ)) * primEnergyL1 y f := by
  trans (∑ q ∈ Finset.Icc 1 Q, ((q.primeFactors.card : ℝ) * Real.log y
      + (1 / (q.totient : ℝ)) * ∑ f ∈ (Finset.Icc 2 Q).filter (· ∣ q), primEnergyL1 y f))
  · refine Finset.sum_le_sum (fun q hq => ?_)
    rw [Finset.mem_Icc] at hq
    exact dispDisc_perq_le hy hq.1 hq.2
  rw [Finset.sum_add_distrib]
  exact add_le_add (le_refl _) (swapPhi_le hQ)
lemma vaughan_bridge {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) {U V y : ℕ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hVx : V ≤ y) :
    ‖psiChi y χ‖ ≤ ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖
      + ‖typeI₁ U V y χ‖ + ‖typeI₂ U V y χ‖ + ‖typeII U V y χ‖ := by
  have hid := psiChi_sub_head_eq χ hU hV hVx
  have he : psiChi y χ = (∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f))
      + (typeI₁ U V y χ - typeI₂ U V y χ + typeII U V y χ) := by
    have hpieces : typeI₁ U V y χ - typeI₂ U V y χ + typeII U V y χ
        = psiChi y χ - ∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f) := by
      unfold typeI₁ typeI₂ typeII
      exact hid.symm
    rw [hpieces]; ring
  rw [he]
  calc ‖(∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f))
          + (typeI₁ U V y χ - typeI₂ U V y χ + typeII U V y χ)‖
      ≤ ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖
          + ‖typeI₁ U V y χ - typeI₂ U V y χ + typeII U V y χ‖ := norm_add_le _ _
    _ ≤ ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖
          + (‖typeI₁ U V y χ‖ + ‖typeI₂ U V y χ‖ + ‖typeII U V y χ‖) := by
        gcongr
        calc ‖typeI₁ U V y χ - typeI₂ U V y χ + typeII U V y χ‖
            ≤ ‖typeI₁ U V y χ - typeI₂ U V y χ‖ + ‖typeII U V y χ‖ := norm_add_le _ _
          _ ≤ (‖typeI₁ U V y χ‖ + ‖typeI₂ U V y χ‖) + ‖typeII U V y χ‖ := by
              gcongr; exact norm_sub_le _ _
    _ = ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖
          + ‖typeI₁ U V y χ‖ + ‖typeI₂ U V y χ‖ + ‖typeII U V y χ‖ := by ring
open Classical in
lemma largeEnergy_le {x y Q U V : ℕ} {C : ℝ} (hx : 2 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hQ2 : 2 ≤ Q) (hQx : Q ≤ x) (hC : 0 < C) (hyx : y ≤ x) (hVy : V ≤ y) :
    ∑ f ∈ (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (Real.log x) ^ C < (f : ℝ)),
        (1 / (f.totient : ℝ)) * primEnergyL1 y f
      ≤ (Q : ℝ) * V * Real.log x
        + 3 * (U : ℝ) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) * (1 + Real.log x) ^ 2
        + 2 * ((U : ℝ) * (V : ℝ)) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) *
            (1 + Real.log x) ^ 2
        + 2048 * (Real.sqrt x * Q + x / Real.sqrt U + x / Real.sqrt V + x / (Real.log x) ^ C) *
            (1 + Real.log x) ^ 3 := by
  classical
  set S := (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (Real.log x) ^ C < (f : ℝ)) with hSdef
  have hSsub2 : S ⊆ (Finset.Icc 1 Q).filter (2 ≤ ·) := by
    intro f hf; rw [hSdef, Finset.mem_filter] at hf; rw [Finset.mem_filter]; exact ⟨hf.1, hf.2.1⟩
  have hlogx0 : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  set headSum := ∑ f ∈ S, (1 / (f.totient : ℝ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖ with hheadSumdef
  set tI1Sum := ∑ f ∈ S, (1 / (f.totient : ℝ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
        ‖typeI₁ U V y χ‖ with htI1Sumdef
  set tI2Sum := ∑ f ∈ S, (1 / (f.totient : ℝ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
        ‖typeI₂ U V y χ‖ with htI2Sumdef
  set tIISum := ∑ f ∈ S, (1 / (f.totient : ℝ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
        ‖typeII U V y χ‖ with htIISumdef
  have hstepA : ∑ f ∈ S, (1 / (f.totient : ℝ)) * primEnergyL1 y f
      ≤ headSum + tI1Sum + tI2Sum + tIISum := by
    have hle : ∑ f ∈ S, (1 / (f.totient : ℝ)) * primEnergyL1 y f
        ≤ ∑ f ∈ S, (1 / (f.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
              (‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖
                + ‖typeI₁ U V y χ‖ + ‖typeI₂ U V y χ‖ + ‖typeII U V y χ‖) := by
      refine Finset.sum_le_sum (fun f hf => ?_)
      rw [hSdef, Finset.mem_filter] at hf
      have hf2 : 2 ≤ f := hf.2.1
      haveI : NeZero f := ⟨by omega⟩
      rw [primEnergyL1]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun χ _ => vaughan_bridge χ hU hV hVy)) (by positivity)
    refine hle.trans (le_of_eq ?_)
    rw [hheadSumdef, htI1Sumdef, htI2Sumdef, htIISumdef,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  refine le_trans hstepA ?_
  have hhead : headSum ≤ (Q : ℝ) * V * Real.log x := by
    rw [hheadSumdef]
    have hper : ∀ f ∈ S, (1 / (f.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖ ≤ (V : ℝ) * Real.log x := by
      intro f hf
      rw [hSdef, Finset.mem_filter] at hf
      have hf2 : 2 ≤ f := hf.2.1
      haveI : NeZero f := ⟨by omega⟩
      have hφpos : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hVL : Real.log (V : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < V))
          (by exact_mod_cast (le_trans hVy hyx))
      have hVlognn : (0 : ℝ) ≤ (V : ℝ) * Real.log V := by
        have : 0 ≤ Real.log (V : ℝ) := Real.log_natCast_nonneg V
        positivity
      calc (1 / (f.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖
          ≤ (1 / (f.totient : ℝ)) *
              (((Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)).card : ℝ)
                * ((V : ℝ) * Real.log V)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := Finset.sum_le_card_nsmul
              (Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
              (fun χ => ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖)
              ((V : ℝ) * Real.log V) (fun χ _ => norm_head_le χ)
            rwa [nsmul_eq_mul] at this
        _ ≤ (1 / (f.totient : ℝ)) * ((f.totient : ℝ) * ((V : ℝ) * Real.log V)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_primitive_le f) hVlognn
        _ = (V : ℝ) * Real.log V := by rw [one_div, inv_mul_cancel_left₀ hφpos.ne']
        _ ≤ (V : ℝ) * Real.log x := by
            apply mul_le_mul_of_nonneg_left hVL; positivity
    calc ∑ f ∈ S, (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * χ (n : ZMod f)‖
        ≤ ∑ _f ∈ S, (V : ℝ) * Real.log x := Finset.sum_le_sum hper
      _ = (S.card : ℝ) * ((V : ℝ) * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * ((V : ℝ) * Real.log x) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcardS : S.card ≤ Q := by
            calc S.card ≤ (Finset.Icc 1 Q).card :=
                  Finset.card_le_card (hSsub2.trans (Finset.filter_subset _ _))
              _ = Q := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcardS
      _ = (Q : ℝ) * V * Real.log x := by ring
  have htI1 : tI1Sum ≤ 3 * (U : ℝ) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) *
      (1 + Real.log x) ^ 2 := by
    rw [htI1Sumdef]
    refine le_trans ?_ (typeI_one_maxdisc_le hx hU hV hQx)
    refine Finset.sum_le_sum_of_subset_of_nonneg hSsub2 ?_ |>.trans (Finset.sum_le_sum ?_)
    · intro f _ _
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun χ _ => norm_nonneg _))
    · intro f _
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => ?_)) (by positivity)
      exact Finset.le_sup' (fun y' => ‖typeI₁ U V y' χ‖) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hyx⟩)
  have htI2 : tI2Sum ≤ 2 * ((U : ℝ) * (V : ℝ)) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) *
      (1 + Real.log x) ^ 2 := by
    rw [htI2Sumdef]
    refine le_trans ?_ (typeI_two_maxdisc_le hx hU hV hQx)
    refine Finset.sum_le_sum_of_subset_of_nonneg hSsub2 ?_ |>.trans (Finset.sum_le_sum ?_)
    · intro f _ _
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun χ _ => norm_nonneg _))
    · intro f _
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => ?_)) (by positivity)
      exact Finset.le_sup' (fun y' => ‖typeI₂ U V y' χ‖) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hyx⟩)
  have htII : tIISum ≤ 2048 * (Real.sqrt x * Q + x / Real.sqrt U + x / Real.sqrt V +
      x / (Real.log x) ^ C) * (1 + Real.log x) ^ 3 := by
    rw [htIISumdef, hSdef]
    exact typeII_disc_le hx hU hV hQ2 hQx hC y hyx
  linarith [hhead, htI1, htI2, htII]
open Classical in
lemma smallEnergy_le {x y Q : ℕ} {C D K : ℝ} (hLCnn : 0 ≤ (Real.log x) ^ C)
    (hval : 0 ≤ K * y / (Real.log y) ^ D)
    (hSWloc : ∀ (f : ℕ), 2 ≤ f → ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      (f : ℝ) ≤ (Real.log x) ^ C → ‖psiChi y χ‖ ≤ K * y / (Real.log y) ^ D) :
    ∑ f ∈ (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (f : ℝ) ≤ (Real.log x) ^ C),
        (1 / (f.totient : ℝ)) * primEnergyL1 y f
      ≤ (Real.log x) ^ C * (K * y / (Real.log y) ^ D) := by
  classical
  set T := (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (f : ℝ) ≤ (Real.log x) ^ C) with hTdef
  have hper : ∀ f ∈ T, (1 / (f.totient : ℝ)) * primEnergyL1 y f
      ≤ K * y / (Real.log y) ^ D := by
    intro f hf
    rw [hTdef, Finset.mem_filter] at hf
    have hf2 : 2 ≤ f := hf.2.1
    have hfLC : (f : ℝ) ≤ (Real.log x) ^ C := hf.2.2
    haveI : NeZero f := ⟨by omega⟩
    have hφpos : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [primEnergyL1]
    calc (1 / (f.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive),
            ‖psiChi y χ‖
        ≤ (1 / (f.totient : ℝ)) *
            (((Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)).card : ℝ)
              * (K * y / (Real.log y) ^ D)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hb := Finset.sum_le_card_nsmul
            (Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
            (fun χ => ‖psiChi y χ‖) (K * y / (Real.log y) ^ D) (fun χ hχ => ?_)
          · rwa [nsmul_eq_mul] at hb
          · have hχp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
            have hχne1 : χ ≠ 1 := by
              intro h1
              have hc : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
              have hcf : χ.conductor = f := hχp
              omega
            exact hSWloc f hf2 χ hχne1 hfLC
        _ ≤ (1 / (f.totient : ℝ)) * ((f.totient : ℝ) * (K * y / (Real.log y) ^ D)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_primitive_le f) hval
        _ = K * y / (Real.log y) ^ D := by rw [one_div, inv_mul_cancel_left₀ hφpos.ne']
  have hcard : (T.card : ℝ) ≤ (Real.log x) ^ C := by
    have hsub : T ⊆ Finset.Icc 1 ⌊(Real.log x) ^ C⌋₊ := by
      intro f hf
      rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hf
      rw [Finset.mem_Icc]
      exact ⟨by omega, Nat.le_floor hf.2.2⟩
    calc (T.card : ℝ) ≤ ((Finset.Icc 1 ⌊(Real.log x) ^ C⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊(Real.log x) ^ C⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (Real.log x) ^ C := Nat.floor_le hLCnn
  calc ∑ f ∈ T, (1 / (f.totient : ℝ)) * primEnergyL1 y f
      ≤ ∑ _f ∈ T, (K * y / (Real.log y) ^ D) := Finset.sum_le_sum hper
    _ = (T.card : ℝ) * (K * y / (Real.log y) ^ D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log x) ^ C * (K * y / (Real.log y) ^ D) := mul_le_mul_of_nonneg_right hcard hval
open Classical in
lemma energy_split {x y Q : ℕ} {C : ℝ} :
    ∑ f ∈ Finset.Icc 2 Q, (1 / (f.totient : ℝ)) * primEnergyL1 y f
      = (∑ f ∈ (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (Real.log x) ^ C < (f : ℝ)),
            (1 / (f.totient : ℝ)) * primEnergyL1 y f)
        + (∑ f ∈ (Finset.Icc 1 Q).filter (fun (f : ℕ) => 2 ≤ f ∧ (f : ℝ) ≤ (Real.log x) ^ C),
            (1 / (f.totient : ℝ)) * primEnergyL1 y f) := by
  classical
  have hset : Finset.Icc 2 Q = (Finset.Icc 1 Q).filter (fun f => 2 ≤ f) := by
    ext f; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hset, ← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 Q).filter (fun f => 2 ≤ f)) (fun f => (Real.log x) ^ C < (f : ℝ))
    (fun f => (1 / (f.totient : ℝ)) * primEnergyL1 y f)]
  congr 1
  · rw [Finset.filter_filter]
  · rw [Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro f _; rw [not_lt]
lemma descentError_le {y Q : ℕ} (hy : 0 ≤ Real.log y) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) * Real.log y
      ≤ (Q : ℝ) * Real.logb 2 Q * Real.log y := by
  have hlogbQ : 0 ≤ Real.logb 2 Q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hQ)
  calc ∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) * Real.log y
      ≤ ∑ _q ∈ Finset.Icc 1 Q, Real.logb 2 Q * Real.log y := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        rw [Finset.mem_Icc] at hq
        have h1 : (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := primeFactors_card_le_logb hq.1
        have h2 : Real.logb 2 q ≤ Real.logb 2 Q :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq.1) (by exact_mod_cast hq.2)
        exact mul_le_mul_of_nonneg_right (le_trans h1 h2) hy
    _ = (Q : ℝ) * Real.logb 2 Q * Real.log y := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast [Nat.add_sub_cancel]; ring
open Filter Asymptotics Topology in
lemma absorb_real {θ k A M : ℝ} (hθ : θ < 1) (hk : 0 ≤ k) (hM : 0 ≤ M) :
    ∀ᶠ x : ℝ in atTop, M * x ^ θ * (1 + Real.log x) ^ k ≤ x / (Real.log x) ^ A := by
  have hε : (0 : ℝ) < 1 - θ := by linarith
  have hlog : (fun x : ℝ => (Real.log x) ^ (k + A)) =o[atTop] (fun x : ℝ => x ^ (1 - θ)) :=
    isLittleO_log_rpow_rpow_atTop (k + A) hε
  have hbigO : (fun x : ℝ => (1 + Real.log x) ^ k * (Real.log x) ^ A)
      =O[atTop] (fun x : ℝ => (Real.log x) ^ (k + A)) := by
    rw [isBigO_iff]
    refine ⟨2 ^ k, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hlogx1 : 1 ≤ Real.log x := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have hlogxpos : 0 < Real.log x := by linarith
    have hnn : 0 ≤ (1 + Real.log x) ^ k * (Real.log x) ^ A := by positivity
    have h1L : (1 + Real.log x) ^ k ≤ 2 ^ k * (Real.log x) ^ k := by
      rw [← Real.mul_rpow (by norm_num) hlogxpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hk
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    calc (1 + Real.log x) ^ k * (Real.log x) ^ A
        ≤ (2 ^ k * (Real.log x) ^ k) * (Real.log x) ^ A :=
          mul_le_mul_of_nonneg_right h1L (by positivity)
      _ = 2 ^ k * (Real.log x) ^ (k + A) := by rw [Real.rpow_add hlogxpos]; ring
  have hlittle : (fun x : ℝ => (1 + Real.log x) ^ k * (Real.log x) ^ A)
      =o[atTop] (fun x : ℝ => x ^ (1 - θ)) := hbigO.trans_isLittleO hlog
  have hmul : (fun x : ℝ => x ^ θ * ((1 + Real.log x) ^ k * (Real.log x) ^ A))
      =o[atTop] (fun x : ℝ => x ^ θ * x ^ (1 - θ)) :=
    (isBigO_refl (fun x : ℝ => x ^ θ) atTop).mul_isLittleO hlittle
  have hxeq : (fun x : ℝ => x ^ θ * x ^ (1 - θ)) =ᶠ[atTop] (fun x : ℝ => x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]; simp
  have hfinal : (fun x : ℝ => M * (x ^ θ * ((1 + Real.log x) ^ k * (Real.log x) ^ A)))
      =o[atTop] (fun x : ℝ => x) := (hmul.const_mul_left M).congr' EventuallyEq.rfl hxeq
  have hb := hfinal.bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (Real.exp 1)] with x hbx hx
  have hlogx1 : 1 ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogxpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hLApos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogxpos A
  have hval_nn : 0 ≤ M * (x ^ θ * ((1 + Real.log x) ^ k * (Real.log x) ^ A)) := by positivity
  rw [Real.norm_of_nonneg hval_nn, one_mul, Real.norm_of_nonneg hxpos.le] at hbx
  rw [le_div_iff₀ hLApos]
  calc M * x ^ θ * (1 + Real.log x) ^ k * (Real.log x) ^ A
      = M * (x ^ θ * ((1 + Real.log x) ^ k * (Real.log x) ^ A)) := by ring
    _ ≤ x := hbx
open Filter in
lemma absorb_nat {θ k A M : ℝ} (hθ : θ < 1) (hk : 0 ≤ k) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      M * (n : ℝ) ^ θ * (1 + Real.log n) ^ k ≤ (n : ℝ) / (Real.log n) ^ A :=
  tendsto_natCast_atTop_atTop.eventually (absorb_real hθ hk hM)
lemma psiTot_le (y : ℕ) : psiTot y ≤ (y : ℝ) * Real.log y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [psiTot]
  · have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
    calc psiTot y = ∑ n ∈ Finset.Icc 1 y, vonMangoldt n := rfl
      _ ≤ ∑ _n ∈ Finset.Icc 1 y, Real.log y := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [Finset.mem_Icc] at hn
          exact le_trans vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))
      _ = (y : ℝ) * Real.log y := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast [Nat.add_sub_cancel]; ring
lemma dispDisc_crude {y q : ℕ} (hq : 1 ≤ q) : dispDisc y q ≤ 2 * psiTot y := by
  haveI : NeZero q := ⟨by omega⟩
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hpsiTot0 : 0 ≤ psiTot y := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have hper : ∀ a : ℕ, ‖(psiAP y q a : ℂ) -
      psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖ ≤ 2 * psiTot y := by
    intro a
    have hAP : psiAP y q a ≤ psiTot y := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => vonMangoldt_nonneg)
    have hAP0 : 0 ≤ psiAP y q a := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hchi : ‖psiChi y (1 : DirichletCharacter ℂ q)‖ ≤ psiTot y := by
      rw [psiChi]
      refine le_trans (norm_sum_le _ _) ?_
      rw [psiTot]
      refine Finset.sum_le_sum (fun n _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      calc vonMangoldt n * ‖(1 : DirichletCharacter ℂ q) (n : ZMod q)‖
          ≤ vonMangoldt n * 1 :=
            mul_le_mul_of_nonneg_left ((1 : DirichletCharacter ℂ q).norm_le_one _)
              vonMangoldt_nonneg
        _ = vonMangoldt n := mul_one _
    have hdiv : ‖psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖ ≤ psiTot y := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith : (0 : ℝ) < (q.totient : ℝ))]
      nlinarith [hchi, hpsiTot0, hφ1]
    calc ‖(psiAP y q a : ℂ) - psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖
        ≤ ‖(psiAP y q a : ℂ)‖ + ‖psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ psiTot y + psiTot y := by
          rw [Complex.norm_real, Real.norm_of_nonneg hAP0]
          exact add_le_add hAP hdiv
      _ = 2 * psiTot y := by ring
  rw [dispDisc]
  split_ifs with h
  · exact Finset.sup'_le h _ (fun a _ => hper a)
  · linarith
lemma smallY_bound {x y : ℕ} {A B : ℝ} (hx : 3 ≤ x) (hB : A + 1 ≤ B) (_hA0 : 0 < A)
    (hy : (y : ℝ) ≤ Real.sqrt x) :
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, dispDisc y q
      ≤ 2 * x / (Real.log x) ^ A := by
  set L := Real.log (x : ℝ) with hLdef
  have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hL1 : 1 ≤ L := by
    rw [hLdef, show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hLpos : 0 < L := by linarith
  have hLBpos : 0 < L ^ B := Real.rpow_pos_of_pos hLpos B
  have hsqrtx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  set Q := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊ with hQdef
  have hs1 : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqle : Real.sqrt x ≤ x := by
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ x by positivity), hs1, hsqrtx]
  have hlogy : Real.log y ≤ L := by
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp [hLpos.le]
    · exact hLdef ▸ Real.log_le_log (by exact_mod_cast hy0) (le_trans hy hsqle)
  have hpsiTot0 : 0 ≤ psiTot y := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have h2psi : 2 * psiTot y ≤ 2 * (Real.sqrt x * L) := by
    have hpt : psiTot y ≤ (y : ℝ) * Real.log y := psiTot_le y
    have hlogy0 : 0 ≤ Real.log y := by
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hy0)
    have : (y : ℝ) * Real.log y ≤ Real.sqrt x * L :=
      mul_le_mul hy hlogy hlogy0 hsqrtx
    linarith
  have h2psinn : 0 ≤ 2 * (Real.sqrt x * L) := by positivity
  calc ∑ q ∈ Finset.Icc 1 Q, dispDisc y q
      ≤ ∑ _q ∈ Finset.Icc 1 Q, 2 * (Real.sqrt x * L) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        rw [Finset.mem_Icc] at hq
        exact le_trans (dispDisc_crude hq.1) h2psi
    _ = (Q : ℝ) * (2 * (Real.sqrt x * L)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast [Nat.add_sub_cancel]; ring
    _ ≤ (Real.sqrt x / L ^ B) * (2 * (Real.sqrt x * L)) := by
        refine mul_le_mul_of_nonneg_right ?_ h2psinn
        exact le_trans (Nat.floor_le (by positivity)) (le_refl _)
    _ = 2 * (Real.sqrt x * Real.sqrt x) * (L / L ^ B) := by ring
    _ = 2 * x * (L / L ^ B) := by rw [Real.mul_self_sqrt (by positivity)]
    _ ≤ 2 * x * (1 / L ^ A) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ hLBpos (Real.rpow_pos_of_pos hLpos A), one_mul]
        calc L * L ^ A = L ^ (1 : ℝ) * L ^ A := by rw [Real.rpow_one]
          _ = L ^ (1 + A) := (Real.rpow_add hLpos 1 A).symm
          _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    _ = 2 * x / L ^ A := by ring
lemma dispSum_split_le {x y Q U V : ℕ} {Cc K D : ℝ}
    (hx : 2 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) (hQ2 : 2 ≤ Q) (hQx : Q ≤ x) (hCc : 0 < Cc)
    (hyx : y ≤ x) (hVy : V ≤ y) (hy1 : 1 ≤ y)
    (hLCnn : 0 ≤ (Real.log x) ^ Cc) (hval : 0 ≤ K * y / (Real.log y) ^ D)
    (hSWloc : ∀ (f : ℕ), 2 ≤ f → ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      (f : ℝ) ≤ (Real.log x) ^ Cc → ‖psiChi y χ‖ ≤ K * y / (Real.log y) ^ D) :
    ∑ q ∈ Finset.Icc 1 Q, dispDisc y q
      ≤ (Q : ℝ) * Real.logb 2 Q * Real.log y
        + 4 * (1 + Real.log Q) *
          (((Q : ℝ) * V * Real.log x
              + 3 * (U : ℝ) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) * (1 + Real.log x) ^ 2
              + 2 * ((U : ℝ) * (V : ℝ)) * (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) *
                  (1 + Real.log x) ^ 2
              + 2048 * (Real.sqrt x * Q + x / Real.sqrt U + x / Real.sqrt V
                    + x / (Real.log x) ^ Cc) * (1 + Real.log x) ^ 3)
            + (Real.log x) ^ Cc * (K * y / (Real.log y) ^ D)) := by
  have hQ1 : 1 ≤ Q := by omega
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy1)
  refine le_trans (dispSum_le hy1 hQ1) ?_
  refine add_le_add (descentError_le hlogy0 hQ1) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [energy_split (x := x) (y := y) (Q := Q) (C := Cc)]
  exact add_le_add (largeEnergy_le hx hU hV hQ2 hQx hCc hyx hVy)
    (smallEnergy_le hLCnn hval hSWloc)
lemma sw_align {L ly Cc : ℝ} (hCc0 : 0 ≤ Cc) (hL : 2 ^ (Cc + 1) ≤ L) (hly : L / 2 ≤ ly) :
    L ^ Cc ≤ ly ^ (Cc + 1) := by
  have h2c : (0 : ℝ) < 2 ^ (Cc + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hLpos : 0 < L := lt_of_lt_of_le h2c hL
  have hL2pos : 0 < L / 2 := by linarith
  have hLCpos : 0 < L ^ Cc := Real.rpow_pos_of_pos hLpos Cc
  have hstep : L ^ Cc ≤ (L / 2) ^ (Cc + 1) := by
    rw [Real.div_rpow hLpos.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_add hLpos, Real.rpow_one,
      le_div_iff₀ h2c]
    exact mul_le_mul_of_nonneg_left hL hLCpos.le
  exact hstep.trans (Real.rpow_le_rpow hL2pos.le hly (by linarith))
open Filter Asymptotics Topology in
lemma eventually_two_polylog_le_sqrt {B : ℝ} :
    ∀ᶠ n : ℕ in atTop, 2 * (Real.log n) ^ B ≤ Real.sqrt n := by
  have h := isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2)
  have hb := h.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ B ≤ Real.sqrt x := by
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with x hbx hx1
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx0 B),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) (1 / 2))] at hbx
    rw [Real.sqrt_eq_rpow]
    linarith
  exact tendsto_natCast_atTop_atTop.eventually hev
open Filter Topology in
theorem psi_BV_of_siegelWalfisz (_hSW : SiegelWalfisz)
    (hlargeY : ∀ A : ℝ, 0 < A → ∃ Mc Kc : ℝ, 0 ≤ Mc ∧ 0 ≤ Kc ∧
      ∀ x y : ℕ, 1024 ≤ x → 1 ≤ Real.log x →
        2 ≤ ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ →
        ⌊Real.sqrt x⌋₊ < y → y ≤ x → Real.log x / 2 ≤ Real.log y →
        ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
          ≤ Mc * (x : ℝ) ^ (19 / 20 : ℝ) * (1 + Real.log x) ^ (4 : ℝ)
            + Kc * (x : ℝ) / (Real.log x) ^ A) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ x → y ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, dispDisc y q
        ≤ C * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨Mc, Kc, hMc, hKc, hLY⟩ := hlargeY A hA
  have hcrude : ∀ x y : ℕ, 2 ≤ x → y ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
        ≤ (⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot x) := by
    intro x y hx hy
    have hpsimono : psiTot y ≤ psiTot x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hy)
        (fun _ _ _ => vonMangoldt_nonneg)
    have hpsi0 : 0 ≤ psiTot y := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
        ≤ ∑ _q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, (2 * psiTot y) :=
          Finset.sum_le_sum (fun q hq => dispDisc_crude (Finset.mem_Icc.mp hq).1)
      _ = (⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot y) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast [Nat.add_sub_cancel]; ring
      _ ≤ (⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot x) := by
          gcongr
  have heph : ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, y ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
        ≤ (Kc + 3) * x / (Real.log x) ^ A := by
    filter_upwards [absorb_nat (θ := 19 / 20) (k := 4) (A := A) (M := Mc)
        (by norm_num) (by norm_num) hMc,
      eventually_two_polylog_le_sqrt (B := A + 6), eventually_ge_atTop 1024,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
      with x habs hsqrtev hx1024 hLev
    intro y hy
    have hL1 : 1 ≤ Real.log x := hLev
    have hLpos : 0 < Real.log x := by linarith
    have hLApos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hLpos A
    have hxpos : (0 : ℝ) < x := by
      have : (1024 : ℝ) ≤ x := by exact_mod_cast hx1024
      linarith
    have hQ2 : 2 ≤ ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_ofNat, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      linarith [hsqrtev]
    by_cases hys : y ≤ ⌊Real.sqrt x⌋₊
    ·
      have hyle : (y : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast hys) (Nat.floor_le (Real.sqrt_nonneg _))
      calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
          ≤ 2 * x / (Real.log x) ^ A :=
            smallY_bound (by omega) (by linarith) hA hyle
        _ ≤ (Kc + 3) * x / (Real.log x) ^ A := by
            rw [div_le_div_iff_of_pos_right hLApos]
            nlinarith [hKc, hxpos]
    ·
      have hyl : ⌊Real.sqrt x⌋₊ < y := not_le.mp hys
      have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have hsxy : Real.sqrt x ≤ (y : ℝ) := by
        have h1 : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (⌊Real.sqrt x⌋₊ : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hyl
        linarith
      have hly : Real.log x / 2 ≤ Real.log y := by
        rw [← Real.log_sqrt hxpos.le]
        exact Real.log_le_log hsqrtpos hsxy
      calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
          ≤ Mc * (x : ℝ) ^ (19 / 20 : ℝ) * (1 + Real.log x) ^ (4 : ℝ)
              + Kc * (x : ℝ) / (Real.log x) ^ A := hLY x y hx1024 hL1 hQ2 hyl hy hly
        _ ≤ (x : ℝ) / (Real.log x) ^ A + Kc * (x : ℝ) / (Real.log x) ^ A := by linarith [habs]
        _ = (1 + Kc) * x / (Real.log x) ^ A := by ring
        _ ≤ (Kc + 3) * x / (Real.log x) ^ A := by
            rw [div_le_div_iff_of_pos_right hLApos]
            nlinarith [hxpos, hKc]
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp heph
  set Csm : ℝ := ∑ x' ∈ Finset.Icc 2 x₀,
    (⌊Real.sqrt x' / (Real.log x') ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot x') * (Real.log x') ^ A / x'
    with hCsmdef
  have hCsm0 : 0 ≤ Csm := by
    rw [hCsmdef]
    refine Finset.sum_nonneg (fun x' hx' => ?_)
    rw [Finset.mem_Icc] at hx'
    have : 0 ≤ psiTot x' := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    positivity
  refine ⟨A + 6, max (Kc + 3) Csm, by linarith, le_trans hKc (by simp), fun x y hx hy => ?_⟩
  by_cases hxx : x₀ ≤ x
  ·
    refine le_trans (hx₀ x hxx y hy) ?_
    have hLApos : 0 < (Real.log x) ^ A :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 2 ≤ x))) A
    rw [div_le_div_iff_of_pos_right hLApos]
    have hxnn : (0 : ℝ) ≤ x := by positivity
    nlinarith [le_max_left (Kc + 3) Csm, hxnn]
  ·
    have hxmem : x ∈ Finset.Icc 2 x₀ := Finset.mem_Icc.mpr ⟨hx, by omega⟩
    have hxR2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hLApos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hLpos A
    have hxpos : (0 : ℝ) < x := by linarith
    have hsingle : (⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot x)
        * (Real.log x) ^ A / x ≤ Csm := by
      rw [hCsmdef]
      refine Finset.single_le_sum (f := fun x' : ℕ =>
        (⌊Real.sqrt x' / (Real.log x') ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot x') * (Real.log x') ^ A / x')
        (fun x' hx' => ?_) hxmem
      rw [Finset.mem_Icc] at hx'
      have : 0 ≤ psiTot x' := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
      positivity
    calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
        ≤ (⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot x) := hcrude x y hx hy
      _ = ((⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ : ℝ) * (2 * psiTot x) * (Real.log x) ^ A / x)
            * (x / (Real.log x) ^ A) := by field_simp
      _ ≤ Csm * (x / (Real.log x) ^ A) := by
          apply mul_le_mul_of_nonneg_right hsingle (by positivity)
      _ ≤ max (Kc + 3) Csm * x / (Real.log x) ^ A := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end Salt.BV
end

-- Salt.BV.DispersionClose
section
namespace Salt.BV
open Finset Salt.LS
open scoped BigOperators
private lemma one_le_rpow' {x e : ℝ} (hx : 1 ≤ x) (he : 0 ≤ e) : 1 ≤ x ^ e := by
  calc (1 : ℝ) = (1 : ℝ) ^ e := (Real.one_rpow e).symm
    _ ≤ x ^ e := Real.rpow_le_rpow (by norm_num) hx he
private lemma floor_ge_half {t : ℝ} (ht : 1 ≤ t) : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff t).mpr ht
  have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  linarith
private lemma align_pow {L m : ℝ} (hL4 : 4 ≤ L) (hm : 0 ≤ m) : L ^ m ≤ (L / 2) ^ (2 * m) := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hbase : L ≤ (L / 2) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [hL4, hLpos]
  calc L ^ m ≤ ((L / 2) ^ (2 : ℝ)) ^ m := Real.rpow_le_rpow hLpos.le hbase hm
    _ = (L / 2) ^ (2 * m) := (Real.rpow_mul (by linarith : (0 : ℝ) ≤ L / 2) 2 m).symm
private lemma Sf_le_QsqrtQ (Q : ℕ) :
    (∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ)) ≤ (Q : ℝ) * Real.sqrt Q := by
  have h := Finset.sum_le_card_nsmul (Finset.Icc 1 Q) (fun f => Real.sqrt (f : ℝ))
    (Real.sqrt Q) (fun f hf => by
      rw [Finset.mem_Icc] at hf
      exact Real.sqrt_le_sqrt (by exact_mod_cast hf.2))
  rwa [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at h
private lemma QsqrtQ_le {x Q : ℝ} (hx : 1 ≤ x) (hQ0 : 0 ≤ Q) (hQ : Q ≤ x ^ (1 / 2 : ℝ)) :
    Q * Real.sqrt Q ≤ x ^ (3 / 4 : ℝ) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hsqQ : Real.sqrt Q ≤ x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc Q ^ (1 / 2 : ℝ) ≤ (x ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hQ0 hQ (by norm_num)
      _ = x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hx0.le]; norm_num
  calc Q * Real.sqrt Q ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul hQ hsqQ (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
private lemma invSqrt_le {x U : ℝ} (hx : 0 < x) (hU : x ^ (1 / 10 : ℝ) / 2 ≤ U) :
    x / Real.sqrt U ≤ Real.sqrt 2 * x ^ (19 / 20 : ℝ) := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hx10 : (0 : ℝ) < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx _
  have hsqU : x ^ (1 / 20 : ℝ) / Real.sqrt 2 ≤ Real.sqrt U := by
    have h1 : Real.sqrt (x ^ (1 / 10 : ℝ) / 2) ≤ Real.sqrt U := Real.sqrt_le_sqrt hU
    have h2 : Real.sqrt (x ^ (1 / 10 : ℝ) / 2) = x ^ (1 / 20 : ℝ) / Real.sqrt 2 := by
      rw [Real.sqrt_div hx10.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
    linarith [h1, h2.ge, h2.le]
  have hsqUpos : (0 : ℝ) < Real.sqrt U := lt_of_lt_of_le (by positivity) hsqU
  have hlow : Real.sqrt 2 * x ^ (19 / 20 : ℝ) * (x ^ (1 / 20 : ℝ) / Real.sqrt 2)
      = x ^ (19 / 20 : ℝ) * x ^ (1 / 20 : ℝ) := by field_simp [h2pos.ne']
  have hlow2 : x ^ (19 / 20 : ℝ) * x ^ (1 / 20 : ℝ) = x := by rw [← Real.rpow_add hx]; norm_num
  rw [div_le_iff₀ hsqUpos]
  calc x = Real.sqrt 2 * x ^ (19 / 20 : ℝ) * (x ^ (1 / 20 : ℝ) / Real.sqrt 2) := by rw [hlow, hlow2]
    _ ≤ Real.sqrt 2 * x ^ (19 / 20 : ℝ) * Real.sqrt U :=
        mul_le_mul_of_nonneg_left hsqU (by positivity)
private lemma IItail_le {x L A : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) :
    (x / L ^ (A + 6)) * (1 + L) ^ 4 ≤ 16 * (x / L ^ A) := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hLsplit : L ^ (A + 6) = L ^ A * L ^ 6 := by
    rw [show (L : ℝ) ^ 6 = L ^ (6 : ℝ) by rw [← Real.rpow_natCast L 6]; norm_num,
      ← Real.rpow_add hLpos]
  have h16 : (1 + L) ^ 4 / L ^ 6 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 + L) ^ 4 ≤ 16 * L ^ 4 := by
          nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + L by positivity)
            (show 1 + L ≤ 2 * L by linarith) 4]
      _ ≤ 16 * L ^ 6 := by nlinarith [pow_le_pow_right₀ hL (show 4 ≤ 6 by norm_num)]
  rw [hLsplit, show (x / (L ^ A * L ^ 6)) * (1 + L) ^ 4 = (x / L ^ A) * ((1 + L) ^ 4 / L ^ 6) by
    field_simp]
  calc (x / L ^ A) * ((1 + L) ^ 4 / L ^ 6) ≤ (x / L ^ A) * 16 :=
        mul_le_mul_of_nonneg_left h16 (div_nonneg hx (Real.rpow_nonneg hLpos.le A))
    _ = 16 * (x / L ^ A) := by ring
private lemma small_term_le {x y L A K : ℝ} (hx : 0 ≤ x) (hyx : y ≤ x) (hy : 0 ≤ y)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hL4 : 4 ≤ L) (hly : L / 2 ≤ Real.log y) :
    4 * (1 + L) * (L ^ (A + 6) * (K * y / (Real.log y) ^ (2 * A + 7)))
      ≤ 8 * K * (2 : ℝ) ^ (2 * A + 7) * (x / L ^ A) := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2pos : (0 : ℝ) < L / 2 := by linarith
  have hlogypos : (0 : ℝ) < Real.log y := by linarith
  have he0 : (0 : ℝ) ≤ 2 * A + 7 := by linarith
  have h1 : (L / 2) ^ (2 * A + 7) ≤ (Real.log y) ^ (2 * A + 7) :=
    Real.rpow_le_rpow hL2pos.le hly he0
  have hLh_pos : (0 : ℝ) < (L / 2) ^ (2 * A + 7) := Real.rpow_pos_of_pos hL2pos _
  have hLA6pos : (0 : ℝ) < L ^ (A + 6) := Real.rpow_pos_of_pos hLpos _
  have h2 : K * y / (Real.log y) ^ (2 * A + 7)
      ≤ (2 : ℝ) ^ (2 * A + 7) * (K * y) / L ^ (2 * A + 7) := by
    have hstep : K * y / (Real.log y) ^ (2 * A + 7) ≤ K * y / (L / 2) ^ (2 * A + 7) :=
      div_le_div_of_nonneg_left (mul_nonneg hK hy) hLh_pos h1
    rw [Real.div_rpow hLpos.le (by norm_num), div_div_eq_mul_div] at hstep
    calc K * y / (Real.log y) ^ (2 * A + 7)
        ≤ K * y * (2 : ℝ) ^ (2 * A + 7) / L ^ (2 * A + 7) := hstep
      _ = (2 : ℝ) ^ (2 * A + 7) * (K * y) / L ^ (2 * A + 7) := by ring
  have hLquot : L ^ (A + 6) / L ^ (2 * A + 7) = 1 / L ^ (A + 1) := by
    rw [← Real.rpow_sub hLpos, show (A + 6) - (2 * A + 7) = -(A + 1) by ring,
      Real.rpow_neg hLpos.le, one_div]
  calc 4 * (1 + L) * (L ^ (A + 6) * (K * y / (Real.log y) ^ (2 * A + 7)))
      ≤ 4 * (1 + L) * (L ^ (A + 6) * ((2 : ℝ) ^ (2 * A + 7) * (K * y) / L ^ (2 * A + 7))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hLA6pos.le) (by positivity)
    _ = (2 : ℝ) ^ (2 * A + 7) * K * y * (4 * (1 + L)) * (L ^ (A + 6) / L ^ (2 * A + 7)) := by ring
    _ = (2 : ℝ) ^ (2 * A + 7) * K * y * (4 * (1 + L)) * (1 / L ^ (A + 1)) := by rw [hLquot]
    _ = (2 : ℝ) ^ (2 * A + 7) * K * y * (4 * (1 + L) / L ^ (A + 1)) := by ring
    _ ≤ (2 : ℝ) ^ (2 * A + 7) * K * x * (8 / L ^ A) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hyx (by positivity)
        · rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _),
            show L ^ (A + 1) = L ^ A * L by rw [Real.rpow_add hLpos, Real.rpow_one]]
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 * L - 4 by linarith)
            (Real.rpow_pos_of_pos hLpos A).le]
        · exact div_nonneg (by linarith) (Real.rpow_nonneg hLpos.le _)
        · positivity
    _ = 8 * K * (2 : ℝ) ^ (2 * A + 7) * (x / L ^ A) := by ring
set_option maxHeartbeats 1000000 in
open Filter Topology in
theorem largeY_bound (hSW : SiegelWalfisz) :
    ∀ A : ℝ, 0 < A → ∃ Mc Kc : ℝ, 0 ≤ Mc ∧ 0 ≤ Kc ∧
      ∀ x y : ℕ, 1024 ≤ x → 1 ≤ Real.log x →
        2 ≤ ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊ →
        ⌊Real.sqrt x⌋₊ < y → y ≤ x → Real.log x / 2 ≤ Real.log y →
        ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (A + 6)⌋₊, dispDisc y q
          ≤ Mc * (x : ℝ) ^ (19 / 20 : ℝ) * (1 + Real.log x) ^ (4 : ℝ)
            + Kc * (x : ℝ) / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨K, hK0, hKb⟩ := psiChi_le_of_siegelWalfisz_absorbed hSW
    (A := 2 * A + 7 + 2 * (A + 6)) (C := 2 * (A + 6)) (by linarith) (by linarith)
  refine ⟨26 + 16384 * Real.sqrt 2, 262144 + 8 * K * (2 : ℝ) ^ (2 * A + 7),
    by positivity,
    add_nonneg (by norm_num) (by
      exact mul_nonneg (mul_nonneg (by norm_num) hK0) (Real.rpow_nonneg (by norm_num) _)), ?_⟩
  intro x y hx1024 hLx1 hQ2 hyfl hyx hly
  set L := Real.log (x : ℝ) with hLdef
  rw [show (1 + L) ^ (4 : ℝ) = (1 + L) ^ 4 by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  set Q := ⌊Real.sqrt (x : ℝ) / L ^ (A + 6)⌋₊ with hQdef
  set U := ⌊(x : ℝ) ^ (1 / 10 : ℝ)⌋₊ with hUdef
  clear_value Q U
  have hxR : (1024 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1024
  have hx2 : 2 ≤ x := by omega
  have hxr1 : (1 : ℝ) ≤ (x : ℝ) := by linarith
  have hxr0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := hLx1
  have hL0 : (0 : ℝ) ≤ 1 + L := by linarith
  have hL0' : (1 : ℝ) ≤ 1 + L := by linarith
  have hpow13 : (1 + L) ≤ (1 + L) ^ 3 := by
    calc (1 + L) = (1 + L) ^ 1 := (pow_one _).symm
      _ ≤ (1 + L) ^ 3 := pow_le_pow_right₀ hL0' (by norm_num)
  have hL4 : (4 : ℝ) ≤ L := by
    have h1024 : Real.log (1024 : ℝ) ≤ L := by rw [hLdef]; exact Real.log_le_log (by norm_num) hxR
    have h2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have h3 := Real.log_two_gt_d9
    linarith
  have hsx0 : (0 : ℝ) ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  have hsxsx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxr0.le
  have hsx_eq : Real.sqrt (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hLA6pos : (0 : ℝ) < L ^ (A + 6) := Real.rpow_pos_of_pos hLpos _
  have hLA6_1 : (1 : ℝ) ≤ L ^ (A + 6) := one_le_rpow' hL1 (by linarith)
  have hQr_nn : (0 : ℝ) ≤ (Q : ℝ) := by positivity
  have hQr_le_frac : (Q : ℝ) ≤ Real.sqrt (x : ℝ) / L ^ (A + 6) := by
    rw [hQdef]; exact Nat.floor_le (by positivity)
  have hfrac_le_sqrt : Real.sqrt (x : ℝ) / L ^ (A + 6) ≤ Real.sqrt (x : ℝ) := by
    rw [div_le_iff₀ hLA6pos]; exact le_mul_of_one_le_right hsx0 hLA6_1
  have hQr_le_sqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ) := hQr_le_frac.trans hfrac_le_sqrt
  have hQr_le_x12 : (Q : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← hsx_eq]; exact hQr_le_sqrt
  have hsxQ : Real.sqrt (x : ℝ) * (Q : ℝ) ≤ (x : ℝ) / L ^ (A + 6) := by
    calc Real.sqrt (x : ℝ) * (Q : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.sqrt (x : ℝ) / L ^ (A + 6)) :=
          mul_le_mul_of_nonneg_left hQr_le_frac hsx0
      _ = (x : ℝ) / L ^ (A + 6) := by rw [← mul_div_assoc, hsxsx]
  have hsx_le_x : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
    rw [hsx_eq]
    calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hxr1 (by norm_num)
      _ = (x : ℝ) := Real.rpow_one _
  have hx10_1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 10 : ℝ) := one_le_rpow' hxr1 (by norm_num)
  have hUr_le : (U : ℝ) ≤ (x : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hUdef]; exact Nat.floor_le (by positivity)
  have hUr_ge : (x : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (U : ℝ) := by rw [hUdef]; exact floor_ge_half hx10_1
  have hUr_nn : (0 : ℝ) ≤ (U : ℝ) := by positivity
  have hU1 : 1 ≤ U := by rw [hUdef]; exact (Nat.one_le_floor_iff _).mpr hx10_1
  have hQx : Q ≤ x := by
    rw [hQdef]
    calc ⌊Real.sqrt (x : ℝ) / L ^ (A + 6)⌋₊ ≤ ⌊(x : ℝ)⌋₊ :=
          Nat.floor_mono (hfrac_le_sqrt.trans hsx_le_x)
      _ = x := Nat.floor_natCast x
  have hx10_le_sqrt : (x : ℝ) ^ (1 / 10 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [hsx_eq]; exact Real.rpow_le_rpow_of_exponent_le hxr1 (by norm_num)
  have hVy : U ≤ y := by
    have : U ≤ ⌊Real.sqrt (x : ℝ)⌋₊ := by rw [hUdef]; exact Nat.floor_mono hx10_le_sqrt
    omega
  have h1_le_flsqrt : 1 ≤ ⌊Real.sqrt (x : ℝ)⌋₊ := by
    apply (Nat.one_le_floor_iff _).mpr
    rw [hsx_eq]; exact one_le_rpow' hxr1 (by norm_num)
  have hy1 : 1 ≤ y := by omega
  have hy2 : 2 ≤ y := by omega
  have hCc : (0 : ℝ) < A + 6 := by linarith
  have hLCnn : (0 : ℝ) ≤ L ^ (A + 6) := hLA6pos.le
  have hlogy1 : (1 : ℝ) ≤ Real.log (y : ℝ) := by linarith
  have hlogy_nn : (0 : ℝ) ≤ Real.log (y : ℝ) := by linarith
  have hlogy_pos : (0 : ℝ) < Real.log (y : ℝ) := by linarith
  have hLApos : (0 : ℝ) < L ^ (2 * A + 7) := Real.rpow_pos_of_pos hLpos _
  have hval : (0 : ℝ) ≤ K * (y : ℝ) / (Real.log (y : ℝ)) ^ (2 * A + 7) :=
    div_nonneg (by positivity) (Real.rpow_nonneg hlogy_nn _)
  have hSWloc : ∀ (f : ℕ), 2 ≤ f → ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      (f : ℝ) ≤ L ^ (A + 6) → ‖psiChi y χ‖ ≤ K * y / (Real.log (y : ℝ)) ^ (2 * A + 7) := by
    intro f hf2 χ hχ hfLC
    have halign : (f : ℝ) ≤ (Real.log (y : ℝ)) ^ (2 * (A + 6)) := by
      refine hfLC.trans ?_
      calc L ^ (A + 6) ≤ (L / 2) ^ (2 * (A + 6)) := align_pow hL4 (by linarith)
        _ ≤ (Real.log (y : ℝ)) ^ (2 * (A + 6)) := Real.rpow_le_rpow (by linarith) hly (by linarith)
    have hb := hKb f hf2 χ hχ y hy2 hlogy1 halign
    rwa [show (2 * A + 7 + 2 * (A + 6) - 2 * (A + 6) : ℝ) = 2 * A + 7 by ring] at hb
  have hsplit := dispSum_split_le (x := x) (y := y) (Q := Q) (U := U) (V := U)
    (Cc := A + 6) (K := K) (D := 2 * A + 7)
    hx2 hU1 hU1 hQ2 hQx hCc hyx hVy hy1 hLCnn hval hSWloc
  rw [← hLdef] at hsplit
  clear_value L
  set Sf := ∑ f ∈ Finset.Icc 1 Q, Real.sqrt (f : ℝ) with hSfdef
  have hSf_nn : (0 : ℝ) ≤ Sf := Finset.sum_nonneg (fun f _ => Real.sqrt_nonneg _)
  have hSf_x34 : Sf ≤ (x : ℝ) ^ (3 / 4 : ℝ) :=
    (Sf_le_QsqrtQ Q).trans (QsqrtQ_le hxr1 hQr_nn hQr_le_x12)
  have hQU : (Q : ℝ) * (U : ℝ) ≤ (x : ℝ) ^ (3 / 5 : ℝ) := by
    calc (Q : ℝ) * (U : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 10 : ℝ) :=
          mul_le_mul hQr_le_x12 hUr_le hUr_nn (Real.rpow_nonneg hxr0.le _)
      _ = (x : ℝ) ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hxr0]; norm_num
  have hUSf : (U : ℝ) * Sf ≤ (x : ℝ) ^ (17 / 20 : ℝ) := by
    calc (U : ℝ) * Sf ≤ (x : ℝ) ^ (1 / 10 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul hUr_le hSf_x34 hSf_nn (Real.rpow_nonneg hxr0.le _)
      _ = (x : ℝ) ^ (17 / 20 : ℝ) := by rw [← Real.rpow_add hxr0]; norm_num
  have hUU : (U : ℝ) * (U : ℝ) ≤ (x : ℝ) ^ (1 / 5 : ℝ) := by
    calc (U : ℝ) * (U : ℝ) ≤ (x : ℝ) ^ (1 / 10 : ℝ) * (x : ℝ) ^ (1 / 10 : ℝ) :=
          mul_le_mul hUr_le hUr_le hUr_nn (Real.rpow_nonneg hxr0.le _)
      _ = (x : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hxr0]; norm_num
  have hUUSf : (U : ℝ) * (U : ℝ) * Sf ≤ (x : ℝ) ^ (19 / 20 : ℝ) := by
    calc (U : ℝ) * (U : ℝ) * Sf ≤ (x : ℝ) ^ (1 / 5 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul hUU hSf_x34 hSf_nn (Real.rpow_nonneg hxr0.le _)
      _ = (x : ℝ) ^ (19 / 20 : ℝ) := by rw [← Real.rpow_add hxr0]; norm_num
  have hlogQ_le_L : Real.log (Q : ℝ) ≤ L := by
    rw [hLdef]; exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQx)
  have hlogy_le_L : Real.log (y : ℝ) ≤ L := by
    rw [hLdef]; exact Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) (by exact_mod_cast hyx)
  have hQR2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hlogbQ_nn : (0 : ℝ) ≤ Real.logb 2 (Q : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogbQ : Real.logb 2 (Q : ℝ) ≤ 2 * L := by
    rw [Real.logb]
    calc Real.log (Q : ℝ) / Real.log 2 ≤ L / Real.log 2 := by gcongr
      _ ≤ 2 * L := by
          rw [div_le_iff₀ hlog2pos]
          calc L ≤ (2 * Real.log 2) * L :=
                le_mul_of_one_le_left (by linarith) (by linarith [Real.log_two_gt_d9])
            _ = 2 * L * Real.log 2 := by ring
  have hsh_desc : (Q : ℝ) * Real.logb 2 (Q : ℝ) * Real.log (y : ℝ)
      ≤ 2 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4) := by
    have hstep1 : (Q : ℝ) * Real.logb 2 (Q : ℝ) * Real.log (y : ℝ)
        ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (2 * (1 + L)) * (1 + L) := by
      apply mul_le_mul
      · exact mul_le_mul hQr_le_x12 (by linarith [hlogbQ]) hlogbQ_nn (Real.rpow_nonneg hxr0.le _)
      · linarith [hlogy_le_L]
      · exact hlogy_nn
      · exact mul_nonneg (Real.rpow_nonneg hxr0.le _) (by linarith)
    calc (Q : ℝ) * Real.logb 2 (Q : ℝ) * Real.log (y : ℝ)
        ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (2 * (1 + L)) * (1 + L) := hstep1
      _ = 2 * ((x : ℝ) ^ (1 / 2 : ℝ) * (1 + L) ^ 2) := by ring
      _ ≤ 2 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hxr1 (by norm_num))
            (pow_le_pow_right₀ hL0' (by norm_num)) (pow_nonneg hL0 2) (Real.rpow_nonneg hxr0.le _)
  have hsh_head : 4 * (1 + L) * ((Q : ℝ) * (U : ℝ) * L)
      ≤ 4 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4) := by
    have hbase : (Q : ℝ) * (U : ℝ) * L ≤ (x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 3 := by
      calc (Q : ℝ) * (U : ℝ) * L ≤ (x : ℝ) ^ (3 / 5 : ℝ) * (1 + L) :=
            mul_le_mul hQU (by linarith) (by linarith) (Real.rpow_nonneg hxr0.le _)
        _ ≤ (x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 3 := by
            exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hxr1 (by norm_num)) hpow13
              (by linarith) (Real.rpow_nonneg hxr0.le _)
    calc 4 * (1 + L) * ((Q : ℝ) * (U : ℝ) * L)
        ≤ 4 * (1 + L) * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 3) :=
          mul_le_mul_of_nonneg_left hbase (by linarith)
      _ = 4 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4) := by ring
  have hcore1 : (U : ℝ) * Sf * (1 + L) ^ 3 ≤ (x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4 := by
    calc (U : ℝ) * Sf * (1 + L) ^ 3 ≤ (x : ℝ) ^ (17 / 20 : ℝ) * (1 + L) ^ 3 :=
          mul_le_mul_of_nonneg_right hUSf (pow_nonneg hL0 3)
      _ ≤ (x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4 := by
          apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hxr1 (by norm_num))
            (pow_le_pow_right₀ hL0' (by norm_num)) (pow_nonneg hL0 3) (Real.rpow_nonneg hxr0.le _)
  have hsh_I1 : 4 * (1 + L) * (3 * (U : ℝ) * Sf * (1 + L) ^ 2)
      ≤ 12 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4) := by
    rw [show 4 * (1 + L) * (3 * (U : ℝ) * Sf * (1 + L) ^ 2) = 12 * ((U : ℝ) * Sf * (1 + L) ^ 3) by
      ring]
    exact mul_le_mul_of_nonneg_left hcore1 (by norm_num)
  have hcore2 : (U : ℝ) * (U : ℝ) * Sf * (1 + L) ^ 3 ≤ (x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4 := by
    calc (U : ℝ) * (U : ℝ) * Sf * (1 + L) ^ 3 ≤ (x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 3 :=
          mul_le_mul_of_nonneg_right hUUSf (pow_nonneg hL0 3)
      _ ≤ (x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL0' (by norm_num))
            (Real.rpow_nonneg hxr0.le _)
  have hsh_I2 : 4 * (1 + L) * (2 * ((U : ℝ) * (U : ℝ)) * Sf * (1 + L) ^ 2)
      ≤ 8 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4) := by
    rw [show 4 * (1 + L) * (2 * ((U : ℝ) * (U : ℝ)) * Sf * (1 + L) ^ 2)
        = 8 * ((U : ℝ) * (U : ℝ) * Sf * (1 + L) ^ 3) by ring]
    exact mul_le_mul_of_nonneg_left hcore2 (by norm_num)
  have hxU : (x : ℝ) / Real.sqrt (U : ℝ) ≤ Real.sqrt 2 * (x : ℝ) ^ (19 / 20 : ℝ) :=
    invSqrt_le hxr0 hUr_ge
  have hIItail : ((x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 4 ≤ 16 * ((x : ℝ) / L ^ A) :=
    IItail_le hxr0.le hL1
  have hbracket : Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
        + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)
      ≤ 2 * Real.sqrt 2 * (x : ℝ) ^ (19 / 20 : ℝ) + 2 * ((x : ℝ) / L ^ (A + 6)) := by
    linarith [hsxQ, hxU]
  have hsh_II : 4 * (1 + L) * (2048 * (Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
        + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 3)
      ≤ 16384 * Real.sqrt 2 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4)
        + 262144 * ((x : ℝ) / L ^ A) := by
    rw [show 4 * (1 + L) * (2048 * (Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
          + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 3)
        = 8192 * ((Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
          + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 4) by ring]
    have hstep : (Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
          + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 4
        ≤ (2 * Real.sqrt 2 * (x : ℝ) ^ (19 / 20 : ℝ) + 2 * ((x : ℝ) / L ^ (A + 6))) * (1 + L) ^ 4 :=
      mul_le_mul_of_nonneg_right hbracket (pow_nonneg hL0 4)
    calc 8192 * ((Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
          + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 4)
        ≤ 8192 * ((2 * Real.sqrt 2 * (x : ℝ) ^ (19 / 20 : ℝ)
            + 2 * ((x : ℝ) / L ^ (A + 6))) * (1 + L) ^ 4) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 16384 * Real.sqrt 2 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4)
            + 16384 * (((x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 4) := by ring
      _ ≤ 16384 * Real.sqrt 2 * ((x : ℝ) ^ (19 / 20 : ℝ) * (1 + L) ^ 4)
            + 262144 * ((x : ℝ) / L ^ A) := by linarith [hIItail]
  have hsh_small : 4 * (1 + L) * (L ^ (A + 6) * (K * y / (Real.log (y : ℝ)) ^ (2 * A + 7)))
      ≤ 8 * K * (2 : ℝ) ^ (2 * A + 7) * ((x : ℝ) / L ^ A) :=
    small_term_le hxr0.le (by exact_mod_cast hyx) (by positivity) hK0 (by linarith) hL4 hly
  have hINNER_nn : (0 : ℝ) ≤ ((Q : ℝ) * (U : ℝ) * L + 3 * (U : ℝ) * Sf * (1 + L) ^ 2
        + 2 * ((U : ℝ) * (U : ℝ)) * Sf * (1 + L) ^ 2
        + 2048 * (Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
            + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 3)
      + L ^ (A + 6) * (K * y / (Real.log (y : ℝ)) ^ (2 * A + 7)) := by
    have hd1 : (0 : ℝ) ≤ (x : ℝ) / Real.sqrt (U : ℝ) := by positivity
    have hd2 : (0 : ℝ) ≤ (x : ℝ) / L ^ (A + 6) := by positivity
    have hd3 : (0 : ℝ) ≤ K * y / (Real.log (y : ℝ)) ^ (2 * A + 7) := hval
    have hb1 : (0 : ℝ) ≤ (Q : ℝ) * (U : ℝ) * L := by positivity
    have hb2 : (0 : ℝ) ≤ 3 * (U : ℝ) * Sf * (1 + L) ^ 2 := by positivity
    have hb3 : (0 : ℝ) ≤ 2 * ((U : ℝ) * (U : ℝ)) * Sf * (1 + L) ^ 2 := by positivity
    have hb4 : (0 : ℝ) ≤ 2048 * (Real.sqrt (x : ℝ) * (Q : ℝ) + (x : ℝ) / Real.sqrt (U : ℝ)
        + (x : ℝ) / Real.sqrt (U : ℝ) + (x : ℝ) / L ^ (A + 6)) * (1 + L) ^ 3 := by positivity
    have hb5 : (0 : ℝ) ≤ L ^ (A + 6) * (K * y / (Real.log (y : ℝ)) ^ (2 * A + 7)) := by positivity
    linarith [hb1, hb2, hb3, hb4, hb5]
  have hfac : 4 * (1 + Real.log (Q : ℝ)) ≤ 4 * (1 + L) := by linarith [hlogQ_le_L]
  refine le_trans hsplit (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfac hINNER_nn))
    (le_trans (le_of_eq (by ring))
      (le_trans (add_le_add hsh_desc (add_le_add (add_le_add (add_le_add
          (add_le_add hsh_head hsh_I1) hsh_I2) hsh_II) hsh_small))
        (le_of_eq (by ring)))))
open Filter Topology in
theorem psi_BV_of_siegelWalfisz' (hSW : SiegelWalfisz) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ x → y ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, dispDisc y q
        ≤ C * x / (Real.log x) ^ A :=
  psi_BV_of_siegelWalfisz hSW (largeY_bound hSW)
end Salt.BV
end

-- Salt.Maynard
section
open Filter Asymptotics
def primesCount (x q a : ℕ) : ℕ :=
  Nat.count (fun p => p.Prime ∧ p % q = a) (x + 1)
theorem primesCount_monotone (q a : ℕ) : Monotone (fun x => primesCount x q a) :=
  fun _ _ h => Nat.count_monotone _ (Nat.succ_le_succ h)
@[simp]
theorem primesCount_one_zero (x : ℕ) :
    primesCount x 1 0 = Nat.count Nat.Prime (x + 1) := by
  unfold primesCount
  congr 1
  funext p
  simp [Nat.mod_one]
theorem primesCount_le (x q a : ℕ) (_hq : q ≠ 0) :
    primesCount x q a ≤ x / q + 1 := by
  unfold primesCount
  rw [Nat.count_eq_card_filter_range]
  have hsub :
      (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % q = a)
        ⊆ (Finset.range (x + 1)).filter (fun n => n % q = a) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hcard : ((Finset.range (x + 1)).filter (fun n => n % q = a)).card
      ≤ (Finset.range (x / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (· / q) ?_ ?_
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have hnx : n ≤ x := by omega
      have := Nat.div_le_div_right (c := q) hnx
      omega
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn1 hn2
      have e1 : n1 = q * (n1 / q) + n1 % q := (Nat.div_add_mod n1 q).symm
      have e2 : n2 = q * (n2 / q) + n2 % q := (Nat.div_add_mod n2 q).symm
      have heq' : n1 / q = n2 / q := heq
      rw [heq'] at e1
      rw [hn1.2] at e1
      rw [hn2.2] at e2
      omega
  rwa [Finset.card_range] at hcard
theorem exists_coprime_lt {q : ℕ} (hq : q ≠ 0) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).Nonempty := by
  by_cases hq1 : q = 1
  · exact ⟨0, by subst hq1; decide⟩
  · have hq2 : 1 < q := by omega
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq2, Nat.coprime_one_left q⟩⟩
noncomputable def maxDiscrepancy (x q : ℕ) : ℝ :=
  if hq : q = 0 then 0
  else ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
    (exists_coprime_lt hq)
    (fun a => |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|)
theorem maxDiscrepancy_nonneg (x q : ℕ) : 0 ≤ maxDiscrepancy x q := by
  unfold maxDiscrepancy
  split
  · exact le_refl 0
  · rename_i hq
    obtain ⟨a0, ha0⟩ := exists_coprime_lt hq
    refine le_trans (abs_nonneg
      ((primesCount x q a0 : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ))) ?_
    exact Finset.le_sup'
      (fun a => |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|) ha0
open Filter Asymptotics in
def EH (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, maxDiscrepancy x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ A
theorem EH_antitone {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) (_hθ₁ : 0 ≤ θ₁) (hEH : EH θ₂) : EH θ₁ := by
  intro A hA
  obtain ⟨C, hC⟩ := hEH A hA
  refine ⟨C, fun x hx => ?_⟩
  have hxr : (1 : ℝ) ≤ (x : ℝ) := by
    have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hsub : Finset.Icc 1 ⌊(x : ℝ) ^ θ₁⌋₊ ⊆ Finset.Icc 1 ⌊(x : ℝ) ^ θ₂⌋₊ := by
    apply Finset.Icc_subset_Icc_right
    exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hxr h)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => maxDiscrepancy_nonneg x q)).trans (hC x hx)
def BoundedGapsFromEH : Prop :=
  EH (1 / 2) → ∃ C : ℕ, ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧
    p.Prime ∧ q.Prime ∧ (q : ℤ) - (p : ℤ) ∈ Set.Icc (-(C : ℤ)) (C : ℤ)
end

-- Salt.Maynard.Level
section
open Finset
def HasLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (B C : ℝ), 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ / (Real.log x) ^ B⌋₊, maxDiscrepancy x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ A
theorem EH_hasLevel {θ : ℝ} (hEH : EH θ) : HasLevel θ := by
  intro A hA
  obtain ⟨C, hC⟩ := hEH A hA
  refine ⟨0, C, le_refl 0, fun x hx => ?_⟩
  rw [Real.rpow_zero, div_one]
  exact hC x hx
theorem HasLevel_antitone {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) (_hθ₁ : 0 ≤ θ₁)
    (hL : HasLevel θ₂) : HasLevel θ₁ := by
  intro A hA
  obtain ⟨B, C, hB0, hC⟩ := hL A hA
  refine ⟨B, C, hB0, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) < (x : ℝ) := by linarith [show (2 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx]
  have hxr : (1 : ℝ) ≤ (x : ℝ) := le_of_lt hx1
  have hden : (0 : ℝ) < (Real.log x) ^ B := Real.rpow_pos_of_pos (Real.log_pos hx1) B
  have hsub : Finset.Icc 1 ⌊(x : ℝ) ^ θ₁ / (Real.log x) ^ B⌋₊
      ⊆ Finset.Icc 1 ⌊(x : ℝ) ^ θ₂ / (Real.log x) ^ B⌋₊ := by
    apply Finset.Icc_subset_Icc_right
    apply Nat.floor_le_floor
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hxr h)
      (le_of_lt (inv_pos.mpr hden))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => maxDiscrepancy_nonneg x q)).trans (hC x hx)
end

-- Salt.Maynard.Rankin
section
open Finset
namespace Salt.Maynard
noncomputable def rFac (L p : ℕ) : ℝ := (L : ℝ) / ((p : ℝ) - 1)
lemma rFac_nonneg (L : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ rFac L p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  refine div_nonneg (by positivity) (by linarith)
lemma rankin_term_eq (L : ℕ) {q : ℕ} (hq : Squarefree q) :
    (L : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
      = ∏ p ∈ q.primeFactors, rFac L p := by
  simp only [rFac]
  rw [totient_squarefree_cast hq, Finset.prod_div_distrib, Finset.prod_const]
theorem rankin_bound (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∑ q ∈ (Finset.range Q).filter Squarefree,
          ((L : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ))
        ≤ (C * Real.log Q) ^ L := by
  obtain ⟨C₀, hC₀⟩ := sum_inv_prime_sub_one_le
  set C₀' : ℝ := max C₀ 0 with hC₀'def
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  have hC₀'ge : C₀ ≤ C₀' := le_max_left _ _
  refine ⟨Real.exp C₀', ?_, ?_⟩
  · calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp C₀' := Real.exp_le_exp.mpr hC₀'0
  intro Q hQ
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) < (Q : ℝ) := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  set SF := (Finset.range Q).filter Squarefree with hSF
  set P := (Finset.range Q).filter Nat.Prime with hP
  have hstep1 : ∑ q ∈ SF, ((L : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ))
      = ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hSF, Finset.mem_filter] at hq
    exact rankin_term_eq L hq.2
  rw [hstep1]
  have hinj : Set.InjOn Nat.primeFactors ↑SF := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hSF, Finset.mem_filter] at hx hy
    have hx' := Nat.prod_primeFactors_of_squarefree hx.2
    rw [← hx', hxy, Nat.prod_primeFactors_of_squarefree hy.2]
  have hsub : SF.image Nat.primeFactors ⊆ P.powerset := by
    refine Finset.forall_mem_image.2 fun q hq => ?_
    rw [hSF, Finset.mem_filter] at hq
    rw [Finset.mem_powerset]
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_range]
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hqr : q < Q := by have := hq.1; rwa [Finset.mem_range] at this
    have hq0 : 0 < q := Nat.pos_of_ne_zero hq.2.ne_zero
    have hpq : p ≤ q := Nat.le_of_dvd hq0 hpd
    exact ⟨by omega, hpp⟩
  have hprodadd : ∏ p ∈ P, (1 + rFac L p)
      = ∑ t ∈ P.powerset, ∏ p ∈ t, rFac L p := by
    have h := Finset.prod_add (fun p => rFac L p) (fun _ => (1 : ℝ)) P
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl (fun p _ => by ring)
  have hnonneg : ∀ t ∈ P.powerset, t ∉ SF.image Nat.primeFactors →
      0 ≤ ∏ p ∈ t, rFac L p := by
    intro t ht _
    rw [Finset.mem_powerset] at ht
    refine Finset.prod_nonneg (fun p hp => rFac_nonneg L ?_)
    have := ht hp
    rw [hP, Finset.mem_filter] at this
    exact this.2
  have himg : ∑ t ∈ SF.image Nat.primeFactors, (∏ p ∈ t, rFac L p)
      = ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p := Finset.sum_image hinj
  have hstep2 : ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p
      ≤ ∏ p ∈ P, (1 + rFac L p) := by
    rw [hprodadd, ← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hfacpos : ∀ p ∈ P, 0 < 1 + rFac L p := by
    intro p hp
    have hpp : p.Prime := by rw [hP, Finset.mem_filter] at hp; exact hp.2
    have := rFac_nonneg L hpp
    linarith
  have hprodpos : 0 < ∏ p ∈ P, (1 + rFac L p) := Finset.prod_pos hfacpos
  have hlogprod : Real.log (∏ p ∈ P, (1 + rFac L p))
      ≤ (L : ℝ) * (Real.log (Real.log Q) + C₀') := by
    rw [Real.log_prod (fun p hp => (hfacpos p hp).ne')]
    have h1 : ∑ p ∈ P, Real.log (1 + rFac L p) ≤ ∑ p ∈ P, rFac L p := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      linarith [Real.log_le_sub_one_of_pos (hfacpos p hp)]
    have h2 : ∑ p ∈ P, rFac L p = (L : ℝ) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by simp only [rFac]; ring)
    have h3 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (Real.log Q) + C₀' := by
      have hrange : Finset.range Q ⊆ Finset.range (Q + 1) := by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega
      have hsubP : P ⊆ (Finset.range (Q + 1)).filter Nat.Prime := by
        rw [hP]; exact Finset.filter_subset_filter _ hrange
      have hnn : ∀ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, p ∉ P →
          0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
        intro p hp _
        rw [Finset.mem_filter] at hp
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
        exact div_nonneg (by norm_num) (by linarith)
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubP hnn
        _ ≤ Real.log (Real.log Q) + C₀ := hC₀ Q hQ
        _ ≤ Real.log (Real.log Q) + C₀' := by linarith
    calc ∑ p ∈ P, Real.log (1 + rFac L p)
        ≤ ∑ p ∈ P, rFac L p := h1
      _ = (L : ℝ) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := h2
      _ ≤ (L : ℝ) * (Real.log (Real.log Q) + C₀') :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hRHSeq : Real.exp ((L : ℝ) * (Real.log (Real.log Q) + C₀'))
      = (Real.exp C₀' * Real.log Q) ^ L := by
    rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hlogQ]
    ring
  calc ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p
      ≤ ∏ p ∈ P, (1 + rFac L p) := hstep2
    _ = Real.exp (Real.log (∏ p ∈ P, (1 + rFac L p))) := (Real.exp_log hprodpos).symm
    _ ≤ Real.exp ((L : ℝ) * (Real.log (Real.log Q) + C₀')) := Real.exp_le_exp.mpr hlogprod
    _ = (Real.exp C₀' * Real.log Q) ^ L := hRHSeq
end Salt.Maynard
end

-- Salt.Maynard.EHConsume
section
open Finset
namespace Salt.Maynard
theorem maxDiscrepancy_le_trivial (N q : ℕ) :
    maxDiscrepancy N q ≤ (N : ℝ) / (Nat.totient q : ℝ) + 1 := by
  unfold maxDiscrepancy
  split
  · positivity
  · rename_i hq
    rw [Finset.sup'_le_iff]
    intro a ha
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hφ1N : 1 ≤ Nat.totient q := Nat.totient_pos.mpr hqpos
    have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hφ1N
    have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hφ1N
    have hA1 : (primesCount N q a : ℝ) ≤ (N : ℝ) / (Nat.totient q : ℝ) + 1 := by
      have h := primesCount_le N q a hq
      have hcast : (primesCount N q a : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by exact_mod_cast h
      have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
      have hqle : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) / (Nat.totient q : ℝ) := by
        rw [div_eq_mul_one_div, div_eq_mul_one_div (N : ℝ) (Nat.totient q : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le hφpos (by exact_mod_cast Nat.totient_le q)
      linarith [hcast, hdiv, hqle]
    have hA0 : (0 : ℝ) ≤ (primesCount N q a : ℝ) := by positivity
    have hB1 : (primesCount N 1 0 : ℝ) / (Nat.totient q : ℝ)
        ≤ (N : ℝ) / (Nat.totient q : ℝ) + 1 := by
      have h := primesCount_le N 1 0 (by norm_num)
      have hcast : (primesCount N 1 0 : ℝ) ≤ (N : ℝ) + 1 := by
        have h' : primesCount N 1 0 ≤ N / 1 + 1 := h
        simp only [Nat.div_one] at h'
        exact_mod_cast h'
      rw [div_le_iff₀ hφpos]
      have heq : ((N : ℝ) / (Nat.totient q : ℝ) + 1) * (Nat.totient q : ℝ)
          = (N : ℝ) + (Nat.totient q : ℝ) := by field_simp
      rw [heq]
      linarith [hcast, hφ1]
    have hB0 : (0 : ℝ) ≤ (primesCount N 1 0 : ℝ) / (Nat.totient q : ℝ) := by positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
theorem eh_error_small (k : ℕ) (hEH : EH (1 / 2)) :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∑ q ∈ (Finset.range (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1)).filter Squarefree,
          ((3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
        ≤ C * (N : ℝ) / (Real.log N) ^ 2 := by
  obtain ⟨C₁, hC₁1, hC₁⟩ := rankin_bound (9 * k ^ 2)
  obtain ⟨CA, hCA⟩ := hEH ((9 * k ^ 2 + 4 : ℕ) : ℝ) (by positivity)
  refine ⟨Real.sqrt (2 * CA * C₁ ^ (9 * k ^ 2)), 2, ?_⟩
  intro N hN2
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN1R : (1 : ℝ) < (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1R
  set qmax := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ with hqmax
  set S := (Finset.range (qmax + 1)).filter Squarefree with hSdef
  have hqmax1 : 1 ≤ qmax := by
    rw [hqmax]
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hQ2 : 2 ≤ qmax + 1 := by omega
  have hQleN : qmax + 1 ≤ N := by
    have hlt : qmax < N := by
      rw [hqmax, Nat.floor_lt (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))]
      have h := Real.rpow_lt_rpow_of_exponent_lt hN1R (by norm_num : (1 / 2 : ℝ) < 1)
      rwa [Real.rpow_one] at h
    omega
  have hQNreal : ((qmax + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQleN
  have hQ1r : (1 : ℝ) ≤ ((qmax + 1 : ℕ) : ℝ) := by
    have : 1 ≤ qmax + 1 := by omega
    exact_mod_cast this
  set LHS := ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q) with hLHS
  have hfg : ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q))
        * Real.sqrt (maxDiscrepancy N q) = LHS := by
    rw [hLHS]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [mul_assoc, Real.mul_self_sqrt (maxDiscrepancy_nonneg N q)]
  have hff : ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q)) ^ 2
        = ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [mul_pow, Real.sq_sqrt (maxDiscrepancy_nonneg N q)]
    congr 1
    rw [← pow_mul, mul_comm q.primeFactors.card 2, pow_mul]
    congr 1
    push_cast; ring
  have hgg : ∑ q ∈ S, (Real.sqrt (maxDiscrepancy N q)) ^ 2 = ∑ q ∈ S, maxDiscrepancy N q :=
    Finset.sum_congr rfl (fun q _ => Real.sq_sqrt (maxDiscrepancy_nonneg N q))
  have hLHSsq : LHS ^ 2
      ≤ (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
        * (∑ q ∈ S, maxDiscrepancy N q) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun q => (3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q))
      (fun q => Real.sqrt (maxDiscrepancy N q))
    rw [hfg, hff, hgg] at hcs
    exact hcs
  have hsub : S ⊆ Finset.Icc 1 qmax := by
    intro q hq
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqlt, hqsf⟩ := hq
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr hqsf.ne_zero, by omega⟩
  have hE : (∑ q ∈ S, maxDiscrepancy N q) ≤ CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 4) := by
    calc (∑ q ∈ S, maxDiscrepancy N q)
        ≤ ∑ q ∈ Finset.Icc 1 qmax, maxDiscrepancy N q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => maxDiscrepancy_nonneg N q)
      _ ≤ CA * (N : ℝ) / (Real.log N) ^ ((9 * k ^ 2 + 4 : ℕ) : ℝ) := hCA N hN2
      _ = CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 4) := by rw [Real.rpow_natCast]
  have hEnn : 0 ≤ ∑ q ∈ S, maxDiscrepancy N q :=
    Finset.sum_nonneg (fun q _ => maxDiscrepancy_nonneg N q)
  have hCAnn : 0 ≤ CA := by
    by_contra hcon
    rw [not_le] at hcon
    have hden : 0 < (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 4) := div_pos hNpos (pow_pos hlogN _)
    have hbad : CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 4) < 0 := by
      rw [mul_div_assoc]
      exact mul_neg_of_neg_of_pos hcon hden
    linarith [hE, hEnn]
  have hP : (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
      ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) := by
    have hterm : ∀ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q
        ≤ 2 * (N : ℝ) * (((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) := by
      intro q hq
      rw [hSdef, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨hqlt, hqsf⟩ := hq
      set t := ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card with ht
      have htnn : 0 ≤ t := by positivity
      have hqpos : 0 < q := Nat.pos_of_ne_zero hqsf.ne_zero
      have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hφN : (Nat.totient q : ℝ) ≤ (N : ℝ) := by
        have h1 : Nat.totient q ≤ q := Nat.totient_le q
        have h2 : q ≤ N := by omega
        exact_mod_cast le_trans h1 h2
      have hD := maxDiscrepancy_le_trivial N q
      have key1 : t * maxDiscrepancy N q ≤ t * ((N : ℝ) / (Nat.totient q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hD htnn
      have hstep : t ≤ (N : ℝ) * t / (Nat.totient q : ℝ) := by
        rw [le_div_iff₀ hφpos]
        linarith only [mul_nonneg htnn (sub_nonneg.mpr hφN)]
      have key2 : t * ((N : ℝ) / (Nat.totient q : ℝ) + 1)
          ≤ 2 * (N : ℝ) * (t / (Nat.totient q : ℝ)) := by
        have e1 : t * ((N : ℝ) / (Nat.totient q : ℝ) + 1)
            = (N : ℝ) * t / (Nat.totient q : ℝ) + t := by ring
        have e2 : 2 * (N : ℝ) * (t / (Nat.totient q : ℝ))
            = (N : ℝ) * t / (Nat.totient q : ℝ) + (N : ℝ) * t / (Nat.totient q : ℝ) := by ring
        rw [e1, e2]; linarith [hstep]
      exact key1.trans key2
    have hRank : ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
        ≤ (C₁ * Real.log ((qmax + 1 : ℕ) : ℝ)) ^ (9 * k ^ 2) := by
      have h := hC₁ (qmax + 1) hQ2
      rw [← hSdef] at h
      exact h
    have hbase : 0 ≤ C₁ * Real.log ((qmax + 1 : ℕ) : ℝ) :=
      mul_nonneg (by linarith) (Real.log_nonneg hQ1r)
    have hmono : C₁ * Real.log ((qmax + 1 : ℕ) : ℝ) ≤ C₁ * Real.log N := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply (Real.log_le_log_iff (by positivity) hNpos).mpr hQNreal
    calc ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q
        ≤ ∑ q ∈ S, 2 * (N : ℝ)
            * (((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * (N : ℝ)
            * ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (N : ℝ) * (C₁ * Real.log ((qmax + 1 : ℕ) : ℝ)) ^ (9 * k ^ 2) :=
          mul_le_mul_of_nonneg_left hRank (by positivity)
      _ ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ hbase hmono _
  have hPnn : 0 ≤ ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (by positivity) (maxDiscrepancy_nonneg N q))
  have hbP : 0 ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) :=
    mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by linarith) (le_of_lt hlogN)) _)
  set Kc := 2 * CA * C₁ ^ (9 * k ^ 2) with hKc
  have hKcnn : 0 ≤ Kc := by
    rw [hKc]
    exact mul_nonneg (mul_nonneg (by norm_num) hCAnn) (pow_nonneg (by linarith) _)
  have hlogNne : Real.log N ≠ 0 := ne_of_gt hlogN
  have h1ne : (Real.log N) ^ (9 * k ^ 2) ≠ 0 := pow_ne_zero _ hlogNne
  have h4ne : (Real.log N) ^ 4 ≠ 0 := pow_ne_zero _ hlogNne
  have hchain : LHS ^ 2 ≤ Kc * (N : ℝ) ^ 2 / (Real.log N) ^ 4 := by
    calc LHS ^ 2
        ≤ (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
            * (∑ q ∈ S, maxDiscrepancy N q) := hLHSsq
      _ ≤ (2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2))
            * (CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 4)) :=
          mul_le_mul hP hE hEnn hbP
      _ = Kc * (N : ℝ) ^ 2 / (Real.log N) ^ 4 := by
          rw [hKc, mul_pow, pow_add]
          field_simp
  have hsq : (Real.sqrt Kc) ^ 2 = Kc := Real.sq_sqrt hKcnn
  have htgt : (Real.sqrt Kc * (N : ℝ) / (Real.log N) ^ 2) ^ 2
      = Kc * (N : ℝ) ^ 2 / (Real.log N) ^ 4 := by
    rw [div_pow, mul_pow, hsq]; ring
  refine (abs_le_of_sq_le_sq' ?_ ?_).2
  · rw [htgt]; exact hchain
  · positivity
theorem eh_error_pow (k B : ℕ) (hB : 1 ≤ B) (hEH : EH (1 / 2)) :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∑ q ∈ (Finset.range (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1)).filter Squarefree,
          ((3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
        ≤ C * (N : ℝ) / (Real.log N) ^ B := by
  obtain ⟨C₁, hC₁1, hC₁⟩ := rankin_bound (9 * k ^ 2)
  obtain ⟨CA, hCA⟩ := hEH ((9 * k ^ 2 + 2 * B : ℕ) : ℝ) (by
    have h : 0 < 9 * k ^ 2 + 2 * B := by omega
    exact_mod_cast h)
  refine ⟨Real.sqrt (2 * CA * C₁ ^ (9 * k ^ 2)), 2, ?_⟩
  intro N hN2
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN1R : (1 : ℝ) < (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1R
  set qmax := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ with hqmax
  set S := (Finset.range (qmax + 1)).filter Squarefree with hSdef
  have hqmax1 : 1 ≤ qmax := by
    rw [hqmax]
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hQ2 : 2 ≤ qmax + 1 := by omega
  have hQleN : qmax + 1 ≤ N := by
    have hlt : qmax < N := by
      rw [hqmax, Nat.floor_lt (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))]
      have h := Real.rpow_lt_rpow_of_exponent_lt hN1R (by norm_num : (1 / 2 : ℝ) < 1)
      rwa [Real.rpow_one] at h
    omega
  have hQNreal : ((qmax + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQleN
  have hQ1r : (1 : ℝ) ≤ ((qmax + 1 : ℕ) : ℝ) := by
    have : 1 ≤ qmax + 1 := by omega
    exact_mod_cast this
  set LHS := ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q) with hLHS
  have hfg : ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q))
        * Real.sqrt (maxDiscrepancy N q) = LHS := by
    rw [hLHS]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [mul_assoc, Real.mul_self_sqrt (maxDiscrepancy_nonneg N q)]
  have hff : ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q)) ^ 2
        = ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [mul_pow, Real.sq_sqrt (maxDiscrepancy_nonneg N q)]
    congr 1
    rw [← pow_mul, mul_comm q.primeFactors.card 2, pow_mul]
    congr 1
    push_cast; ring
  have hgg : ∑ q ∈ S, (Real.sqrt (maxDiscrepancy N q)) ^ 2 = ∑ q ∈ S, maxDiscrepancy N q :=
    Finset.sum_congr rfl (fun q _ => Real.sq_sqrt (maxDiscrepancy_nonneg N q))
  have hLHSsq : LHS ^ 2
      ≤ (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
        * (∑ q ∈ S, maxDiscrepancy N q) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun q => (3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q))
      (fun q => Real.sqrt (maxDiscrepancy N q))
    rw [hfg, hff, hgg] at hcs
    exact hcs
  have hsub : S ⊆ Finset.Icc 1 qmax := by
    intro q hq
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqlt, hqsf⟩ := hq
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr hqsf.ne_zero, by omega⟩
  have hE : (∑ q ∈ S, maxDiscrepancy N q)
      ≤ CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) := by
    calc (∑ q ∈ S, maxDiscrepancy N q)
        ≤ ∑ q ∈ Finset.Icc 1 qmax, maxDiscrepancy N q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => maxDiscrepancy_nonneg N q)
      _ ≤ CA * (N : ℝ) / (Real.log N) ^ ((9 * k ^ 2 + 2 * B : ℕ) : ℝ) := hCA N hN2
      _ = CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) := by rw [Real.rpow_natCast]
  have hEnn : 0 ≤ ∑ q ∈ S, maxDiscrepancy N q :=
    Finset.sum_nonneg (fun q _ => maxDiscrepancy_nonneg N q)
  have hCAnn : 0 ≤ CA := by
    by_contra hcon
    rw [not_le] at hcon
    have hden : 0 < (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) :=
      div_pos hNpos (pow_pos hlogN _)
    have hbad : CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) < 0 := by
      rw [mul_div_assoc]
      exact mul_neg_of_neg_of_pos hcon hden
    linarith [hE, hEnn]
  have hP : (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
      ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) := by
    have hterm : ∀ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q
        ≤ 2 * (N : ℝ) * (((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) := by
      intro q hq
      rw [hSdef, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨hqlt, hqsf⟩ := hq
      set t := ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card with ht
      have htnn : 0 ≤ t := by positivity
      have hqpos : 0 < q := Nat.pos_of_ne_zero hqsf.ne_zero
      have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hφN : (Nat.totient q : ℝ) ≤ (N : ℝ) := by
        have h1 : Nat.totient q ≤ q := Nat.totient_le q
        have h2 : q ≤ N := by omega
        exact_mod_cast le_trans h1 h2
      have hD := maxDiscrepancy_le_trivial N q
      have key1 : t * maxDiscrepancy N q ≤ t * ((N : ℝ) / (Nat.totient q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hD htnn
      have hstep : t ≤ (N : ℝ) * t / (Nat.totient q : ℝ) := by
        rw [le_div_iff₀ hφpos]
        linarith only [mul_nonneg htnn (sub_nonneg.mpr hφN)]
      have key2 : t * ((N : ℝ) / (Nat.totient q : ℝ) + 1)
          ≤ 2 * (N : ℝ) * (t / (Nat.totient q : ℝ)) := by
        have e1 : t * ((N : ℝ) / (Nat.totient q : ℝ) + 1)
            = (N : ℝ) * t / (Nat.totient q : ℝ) + t := by ring
        have e2 : 2 * (N : ℝ) * (t / (Nat.totient q : ℝ))
            = (N : ℝ) * t / (Nat.totient q : ℝ) + (N : ℝ) * t / (Nat.totient q : ℝ) := by ring
        rw [e1, e2]; linarith [hstep]
      exact key1.trans key2
    have hRank : ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
        ≤ (C₁ * Real.log ((qmax + 1 : ℕ) : ℝ)) ^ (9 * k ^ 2) := by
      have h := hC₁ (qmax + 1) hQ2
      rw [← hSdef] at h
      exact h
    have hbase : 0 ≤ C₁ * Real.log ((qmax + 1 : ℕ) : ℝ) :=
      mul_nonneg (by linarith) (Real.log_nonneg hQ1r)
    have hmono : C₁ * Real.log ((qmax + 1 : ℕ) : ℝ) ≤ C₁ * Real.log N := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply (Real.log_le_log_iff (by positivity) hNpos).mpr hQNreal
    calc ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q
        ≤ ∑ q ∈ S, 2 * (N : ℝ)
            * (((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * (N : ℝ)
            * ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (N : ℝ) * (C₁ * Real.log ((qmax + 1 : ℕ) : ℝ)) ^ (9 * k ^ 2) :=
          mul_le_mul_of_nonneg_left hRank (by positivity)
      _ ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ hbase hmono _
  have hPnn : 0 ≤ ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (by positivity) (maxDiscrepancy_nonneg N q))
  have hbP : 0 ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) :=
    mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by linarith) (le_of_lt hlogN)) _)
  set Kc := 2 * CA * C₁ ^ (9 * k ^ 2) with hKc
  have hKcnn : 0 ≤ Kc := by
    rw [hKc]
    exact mul_nonneg (mul_nonneg (by norm_num) hCAnn) (pow_nonneg (by linarith) _)
  have hlogNne : Real.log N ≠ 0 := ne_of_gt hlogN
  have h1ne : (Real.log N) ^ (9 * k ^ 2) ≠ 0 := pow_ne_zero _ hlogNne
  have h4ne : (Real.log N) ^ (2 * B) ≠ 0 := pow_ne_zero _ hlogNne
  have hchain : LHS ^ 2 ≤ Kc * (N : ℝ) ^ 2 / (Real.log N) ^ (2 * B) := by
    calc LHS ^ 2
        ≤ (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
            * (∑ q ∈ S, maxDiscrepancy N q) := hLHSsq
      _ ≤ (2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2))
            * (CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B)) :=
          mul_le_mul hP hE hEnn hbP
      _ = Kc * (N : ℝ) ^ 2 / (Real.log N) ^ (2 * B) := by
          rw [hKc, mul_pow, pow_add]
          field_simp
  have hsq : (Real.sqrt Kc) ^ 2 = Kc := Real.sq_sqrt hKcnn
  have htgt : (Real.sqrt Kc * (N : ℝ) / (Real.log N) ^ B) ^ 2
      = Kc * (N : ℝ) ^ 2 / (Real.log N) ^ (2 * B) := by
    rw [div_pow, mul_pow, hsq, ← pow_mul, mul_comm B 2]
  refine (abs_le_of_sq_le_sq' ?_ ?_).2
  · rw [htgt]; exact hchain
  · positivity
end Salt.Maynard
end

-- Salt.BV.PsiToPi
section
namespace Salt.BV
open Finset Filter Salt.LS Salt.Maynard
open scoped BigOperators
lemma sum_maxDiscrepancy_crude (x : ℕ) (B : ℝ) :
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy x q
      ≤ (⌊Real.sqrt x / (Real.log x) ^ B⌋₊ : ℝ) * ((x : ℝ) + 1) := by
  set Q := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊ with hQ
  calc ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy x q
      ≤ ∑ _q ∈ Finset.Icc 1 Q, ((x : ℝ) + 1) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        rw [Finset.mem_Icc] at hq
        have hqpos : 0 < q := by omega
        have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
        have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
          have : 1 ≤ q.totient := Nat.totient_pos.mpr hqpos
          exact_mod_cast this
        calc maxDiscrepancy x q ≤ (x : ℝ) / (q.totient : ℝ) + 1 := maxDiscrepancy_le_trivial x q
          _ ≤ (x : ℝ) + 1 := by
              have hxdiv : (x : ℝ) / (q.totient : ℝ) ≤ (x : ℝ) :=
                div_le_self (by positivity) hφ1
              linarith
    _ = (Q : ℝ) * ((x : ℝ) + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast [Nat.add_sub_cancel]; ring
def PsiToPiTransfer : Prop :=
  (∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ x → y ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, dispDisc y q
        ≤ C * x / (Real.log x) ^ A) →
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ᶠ x : ℕ in atTop,
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy x q
        ≤ C * x / (Real.log x) ^ A
theorem hasLevel_half_of_siegelWalfisz_of_bridge
    (hSW : SiegelWalfisz) (hT : PsiToPiTransfer) :
    HasLevel (1 / 2) := by
  have hpi := hT (psi_BV_of_siegelWalfisz' hSW)
  intro A hA
  obtain ⟨B, C, hB, hC, hev⟩ := hpi A hA
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hev
  set Csm : ℝ := ∑ x' ∈ Finset.Icc 2 x₀,
      (⌊Real.sqrt x' / (Real.log x') ^ B⌋₊ : ℝ) * ((x' : ℝ) + 1) * (Real.log x') ^ A / x'
    with hCsmdef
  have hterm_nn : ∀ x' ∈ Finset.Icc 2 x₀,
      0 ≤ (⌊Real.sqrt x' / (Real.log x') ^ B⌋₊ : ℝ) * ((x' : ℝ) + 1) * (Real.log x') ^ A / x' := by
    intro x' _
    have hlog : (0 : ℝ) ≤ Real.log x' := Real.log_natCast_nonneg x'
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg hlog A))
      (by positivity)
  have hCsm0 : 0 ≤ Csm := Finset.sum_nonneg hterm_nn
  refine ⟨B, max C Csm, hB, fun x hx => ?_⟩
  rw [show ((x : ℝ) ^ (1 / 2 : ℝ)) = Real.sqrt x from (Real.sqrt_eq_rpow x).symm]
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLApos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hLpos A
  set t : ℝ := (x : ℝ) / (Real.log x) ^ A with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  rw [show max C Csm * (x : ℝ) / (Real.log x) ^ A = max C Csm * t by rw [htdef]; ring]
  by_cases hxx : x₀ ≤ x
  ·
    have hbound := hx₀ x hxx
    calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy x q
        ≤ C * x / (Real.log x) ^ A := hbound
      _ = C * t := by rw [htdef]; ring
      _ ≤ max C Csm * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
  ·
    have hxmem : x ∈ Finset.Icc 2 x₀ := Finset.mem_Icc.mpr ⟨hx, by omega⟩
    have hsingle :
        (⌊Real.sqrt x / (Real.log x) ^ B⌋₊ : ℝ) * ((x : ℝ) + 1) * (Real.log x) ^ A / x ≤ Csm := by
      rw [hCsmdef]
      exact Finset.single_le_sum hterm_nn hxmem
    calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy x q
        ≤ (⌊Real.sqrt x / (Real.log x) ^ B⌋₊ : ℝ) * ((x : ℝ) + 1) := sum_maxDiscrepancy_crude x B
      _ = ((⌊Real.sqrt x / (Real.log x) ^ B⌋₊ : ℝ) * ((x : ℝ) + 1) * (Real.log x) ^ A / x) * t := by
          rw [htdef]; field_simp
      _ ≤ Csm * t := mul_le_mul_of_nonneg_right hsingle ht0
      _ ≤ max C Csm * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
end Salt.BV
end

-- Salt.BV.Abel
section
namespace Salt.BV
open Finset Filter Salt.LS Salt.Maynard
open scoped BigOperators
lemma sum_omega_mul_le {Q : ℕ} (hQ : 1 ≤ Q) {L : ℝ} (hL : 0 ≤ L) :
    ∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) * L / (q.totient : ℝ)
      ≤ Real.logb 2 Q * L * (4 * (1 + Real.log Q)) := by
  have hlogbnn : 0 ≤ Real.logb 2 Q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hQ)
  have hstep : ∀ q ∈ Finset.Icc 1 Q,
      (q.primeFactors.card : ℝ) * L / (q.totient : ℝ)
        ≤ Real.logb 2 Q * L * (1 / (q.totient : ℝ)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq1 : 1 ≤ q := hq.1
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hω : (q.primeFactors.card : ℝ) ≤ Real.logb 2 Q := by
      calc (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := primeFactors_card_le_logb hq1
        _ ≤ Real.logb 2 Q :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq1) (by exact_mod_cast hq.2)
    have hLφ : (0 : ℝ) ≤ L / (q.totient : ℝ) := div_nonneg hL hφpos.le
    rw [mul_div_assoc]
    calc (q.primeFactors.card : ℝ) * (L / (q.totient : ℝ))
        ≤ Real.logb 2 Q * (L / (q.totient : ℝ)) := mul_le_mul_of_nonneg_right hω hLφ
      _ = Real.logb 2 Q * L * (1 / (q.totient : ℝ)) := by ring
  calc ∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) * L / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, Real.logb 2 Q * L * (1 / (q.totient : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = Real.logb 2 Q * L * ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ Real.logb 2 Q * L * (4 * (1 + Real.log Q)) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_le Q hQ) (by positivity)
def PsiToPiCore : Prop :=
  ∀ (x : ℕ) (B M : ℝ), 2 ≤ x → 0 ≤ B → 0 ≤ M →
    (∀ y : ℕ, y ≤ x →
        ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, dispDisc y q ≤ M) →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy x q
      ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (3 : ℝ) + 2 * M + 4 * x / (Real.log x) ^ B
theorem psiToPiTransfer_of_core (hCore : PsiToPiCore) : PsiToPiTransfer := by
  intro hψ A hA
  obtain ⟨B', C', hB', hC', hψb⟩ := hψ (A + 1) (by linarith)
  refine ⟨B' + A, 5 + 2 * C', add_nonneg hB' hA.le, by positivity, ?_⟩
  filter_upwards [absorb_nat (θ := (1 / 2 : ℝ)) (k := (3 : ℝ)) (A := A) (M := (1 : ℝ))
        (by norm_num) (by norm_num) (by norm_num),
      eventually_ge_atTop 3] with x habs hx3
  have hx2 : 2 ≤ x := by omega
  have hx3R : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    apply Real.log_le_log (Real.exp_pos 1)
    calc Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      _ ≤ (x : ℝ) := hx3R
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hLApos : (0 : ℝ) < (Real.log x) ^ A := Real.rpow_pos_of_pos hLpos A
  have hLA1pos : (0 : ℝ) < (Real.log x) ^ (A + 1) := Real.rpow_pos_of_pos hLpos (A + 1)
  have hM0 : 0 ≤ C' * (x : ℝ) / (Real.log x) ^ (A + 1) :=
    div_nonneg (mul_nonneg hC' hxpos.le) hLA1pos.le
  have hBmono : Real.sqrt x / (Real.log x) ^ (B' + A) ≤ Real.sqrt x / (Real.log x) ^ B' :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hLpos B')
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hsub : Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (B' + A)⌋₊
      ⊆ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B'⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor hBmono)
  have hyp : ∀ y : ℕ, y ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (B' + A)⌋₊, dispDisc y q
        ≤ C' * (x : ℝ) / (Real.log x) ^ (A + 1) := by
    intro y hyx
    calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (B' + A)⌋₊, dispDisc y q
        ≤ ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B'⌋₊, dispDisc y q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => dispDisc_nonneg y q)
      _ ≤ C' * (x : ℝ) / (Real.log x) ^ (A + 1) := hψb x y hx2 hyx
  have hcore := hCore x (B' + A) (C' * (x : ℝ) / (Real.log x) ^ (A + 1))
    hx2 (add_nonneg hB' hA.le) hM0 hyp
  refine le_trans hcore ?_
  rw [one_mul] at habs
  have hLexp1 : (Real.log x) ^ A ≤ (Real.log x) ^ (A + 1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLexp2 : (Real.log x) ^ A ≤ (Real.log x) ^ (B' + A) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h2M : 2 * (C' * (x : ℝ) / (Real.log x) ^ (A + 1))
      ≤ 2 * (C' * (x : ℝ) / (Real.log x) ^ A) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg hC' hxpos.le) hLApos hLexp1) (by norm_num)
  have h4 : 4 * (x : ℝ) / (Real.log x) ^ (B' + A) ≤ 4 * (x : ℝ) / (Real.log x) ^ A :=
    div_le_div_of_nonneg_left (by positivity) hLApos hLexp2
  calc (x : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (3 : ℝ)
          + 2 * (C' * (x : ℝ) / (Real.log x) ^ (A + 1))
          + 4 * (x : ℝ) / (Real.log x) ^ (B' + A)
      ≤ (x : ℝ) / (Real.log x) ^ A + 2 * (C' * (x : ℝ) / (Real.log x) ^ A)
          + 4 * (x : ℝ) / (Real.log x) ^ A :=
        add_le_add (add_le_add habs h2M) h4
    _ = (5 + 2 * C') * (x : ℝ) / (Real.log x) ^ A := by
        field_simp
        ring
end Salt.BV
end

-- Salt.BV.AbelCore
section
namespace Salt.BV
open Finset Filter Salt.LS Salt.Maynard ArithmeticFunction
open scoped BigOperators
noncomputable def ppTerm (n : ℕ) : ℝ :=
  vonMangoldt n / Real.log n - (if n.Prime then 1 else 0)
lemma ppTerm_prime {p : ℕ} (hp : p.Prime) : ppTerm p = 0 := by
  have hpos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold ppTerm
  rw [if_pos hp, vonMangoldt_apply_prime hp, div_self hpos.ne', sub_self]
lemma ppTerm_nonneg (n : ℕ) : 0 ≤ ppTerm n := by
  unfold ppTerm
  by_cases hp : n.Prime
  · have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
    rw [if_pos hp, vonMangoldt_apply_prime hp, div_self hpos.ne', sub_self]
  · rw [if_neg hp, sub_zero]
    exact div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)
lemma ppTerm_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ppTerm n * Real.log n = vonMangoldt n - (if n.Prime then Real.log n else 0) := by
  have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  unfold ppTerm
  by_cases hp : n.Prime
  · rw [if_pos hp, if_pos hp, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
  · rw [if_neg hp, if_neg hp, sub_zero, sub_zero, div_mul_cancel₀ _ hpos.ne']
lemma sum_ppTerm_mul_log_eq (x : ℕ) :
    ∑ n ∈ Finset.Ioc 1 x, ppTerm n * Real.log n
      = Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
  have hfloor : ⌊(x : ℝ)⌋₊ = x := Nat.floor_natCast x
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, hfloor]
  have hterm : ∀ n ∈ Finset.Ioc 1 x, ppTerm n * Real.log n
      = (if ¬ n.Prime then vonMangoldt n else (0 : ℝ)) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [ppTerm_mul_log hn.1]
    by_cases hp : n.Prime
    · rw [if_neg (not_not.mpr hp), if_pos hp, vonMangoldt_apply_prime hp, sub_self]
    · rw [if_pos hp, if_neg hp, sub_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  · intro n hn hn'
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    have hn1 : n = 1 := by
      by_contra hne
      exact hn' (by rw [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩)
    subst hn1
    exact vonMangoldt_apply_one
lemma sum_ppTerm_le (x : ℕ) :
    ∑ n ∈ Finset.Ioc 1 x, ppTerm n
      ≤ Real.sqrt x * Real.log x / Real.log 2 := by
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hstep : ∀ n ∈ Finset.Ioc 1 x, ppTerm n ≤ ppTerm n * Real.log n / Real.log 4 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn2 : 2 ≤ n := hn.1
    rw [le_div_iff₀ hlog4]
    by_cases h4 : 4 ≤ n
    · have hle : Real.log 4 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast h4)
      exact mul_le_mul_of_nonneg_left hle (ppTerm_nonneg n)
    · have hn4 : n ≤ 3 := by omega
      interval_cases n
      · rw [ppTerm_prime Nat.prime_two]; simp
      · rw [ppTerm_prime Nat.prime_three]; simp
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_div, sum_ppTerm_mul_log_eq]
  have hpsi : Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) ≤ 2 * Real.sqrt x * Real.log x := by
    rcases Nat.lt_or_ge x 2 with hx | hx
    · have hxr : (x : ℝ) < 2 := by exact_mod_cast hx
      rw [Chebyshev.psi_eq_zero_of_lt_two hxr, Chebyshev.theta_eq_zero_of_lt_two hxr, sub_zero]
      interval_cases x <;> simp
    · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans one_le_two hx
      exact Chebyshev.psi_sub_theta_le hx1
  have hlog42 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [hlog42]
  calc (Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ)) / (2 * Real.log 2)
      ≤ (2 * Real.sqrt x * Real.log x) / (2 * Real.log 2) := by gcongr
    _ = Real.sqrt x * Real.log x / Real.log 2 := by
        rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
lemma psiAP_eq_sum_range (k q a : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (if i % q = a % q then vonMangoldt i else 0) = psiAP k q a := by
  classical
  rw [← Finset.sum_filter]
  unfold psiAP
  symm
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hn.2⟩
  · intro n hn hn'
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hn0 : n = 0 := by
      by_contra h0
      exact hn' (by rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hn.2⟩)
    subst hn0
    exact ArithmeticFunction.map_zero
lemma primesCount_eq_indicator_sum {x q a : ℕ} (haq : a < q) :
    (primesCount x q a : ℝ)
      = ∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q),
          (if n.Prime then (1 : ℝ) else 0) := by
  classical
  have hset : (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % q = a)
      = ((Finset.Ioc 1 x).filter (fun n => n % q = a % q)).filter (fun n => n.Prime) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    rw [Nat.mod_eq_of_lt haq]
    constructor
    · rintro ⟨hlt, hp, hres⟩
      exact ⟨⟨⟨hp.one_lt, by omega⟩, hres⟩, hp⟩
    · rintro ⟨⟨⟨h1, hx⟩, hres⟩, hp⟩
      exact ⟨by omega, hp, hres⟩
  unfold primesCount
  rw [Nat.count_eq_card_filter_range, hset, Finset.card_filter]
  push_cast
  rfl
lemma primesCount_abel {x q a : ℕ} (hx : 2 ≤ x) (haq : a < q) :
    (primesCount x q a : ℝ)
      = (Real.log x)⁻¹ * psiAP x q a
        + ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * psiAP i q a
        - ∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q), ppTerm n := by
  classical
  set g : ℕ → ℝ := fun n => if n % q = a % q then vonMangoldt n else 0 with hg
  set f : ℕ → ℝ := fun n => (Real.log n)⁻¹ with hf
  have hbp := Finset.sum_Ioc_by_parts f g (show 1 < x from hx)
  simp only [smul_eq_mul] at hbp
  have hG : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), g i = psiAP k q a := by
    intro k; rw [hg]; exact psiAP_eq_sum_range k q a
  have hLHS : ∑ i ∈ Finset.Ioc 1 x, f i * g i
      = (primesCount x q a : ℝ)
        + ∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q), ppTerm n := by
    rw [primesCount_eq_indicator_sum haq, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_Ioc] at hi
    rw [hf, hg]
    by_cases hres : i % q = a % q
    · simp only [if_pos hres]
      have hpp : (Real.log i)⁻¹ * vonMangoldt i = ppTerm i + (if i.Prime then (1 : ℝ) else 0) := by
        unfold ppTerm; ring
      rw [hpp]; ring
    · simp only [if_neg hres, mul_zero, add_zero]
  have hpsi1 : psiAP 1 q a = 0 := by
    unfold psiAP
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have : n = 1 := by omega
    subst this; exact vonMangoldt_apply_one
  have hinner : ∑ i ∈ Finset.Ioc 1 (x - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)
      = ∑ i ∈ Finset.Ioc 1 (x - 1),
          ((Real.log ((i + 1 : ℕ) : ℝ))⁻¹ - (Real.log i)⁻¹) * psiAP i q a := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hG i, hf]
  rw [hLHS, hG x, hG 1, hpsi1, mul_zero, sub_zero, hinner] at hbp
  simp only [hf] at hbp
  have hneg : ∑ i ∈ Finset.Ioc 1 (x - 1),
        ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * psiAP i q a
      = - ∑ i ∈ Finset.Ioc 1 (x - 1),
          ((Real.log ((i + 1 : ℕ) : ℝ))⁻¹ - (Real.log i)⁻¹) * psiAP i q a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  rw [eq_sub_of_add_eq hbp, hneg]; ring
lemma psiAP_one_zero (t : ℕ) : psiAP t 1 0 = psiTot t := by
  unfold psiAP psiTot
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp [Nat.mod_one]
lemma sum_w_telescope {x : ℕ} (hx : 2 ≤ x) :
    ∑ i ∈ Finset.Ioc 1 (x - 1), ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
      = (Real.log 2)⁻¹ - (Real.log x)⁻¹ := by
  have hIco : Finset.Ioc 1 (x - 1) = Finset.Ico 2 x := by
    ext n; rw [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  have hcongr : ∑ k ∈ Finset.range (x - 2),
        ((Real.log ((2 + k : ℕ) : ℝ))⁻¹ - (Real.log ((2 + k + 1 : ℕ) : ℝ))⁻¹)
      = ∑ k ∈ Finset.range (x - 2),
          ((fun j : ℕ => (Real.log ((2 + j : ℕ) : ℝ))⁻¹) k
            - (fun j : ℕ => (Real.log ((2 + j : ℕ) : ℝ))⁻¹) (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k _
    have hk : (2 + k + 1 : ℕ) = 2 + (k + 1) := by omega
    simp only [hk]
  rw [hcongr, Finset.sum_range_sub']
  have h2 : 2 + (x - 2) = x := by omega
  simp only [Nat.add_zero, h2]
  norm_num
lemma abs_Epsi_le {t q a : ℕ} [NeZero q] (ht : 1 ≤ t)
    (ha : a ∈ (Finset.range q).filter (Nat.Coprime q)) :
    |psiAP t q a - psiTot t / (q.totient : ℝ)|
      ≤ dispDisc t q + (q.primeFactors.card : ℝ) * Real.log t / (q.totient : ℝ) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
  have hne : ((Finset.range q).filter (Nat.Coprime q)).Nonempty := ⟨a, ha⟩
  have hsup : ‖(psiAP t q a : ℂ) - psiChi t (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖
      ≤ dispDisc t q := by
    rw [dispDisc, dif_pos hne]
    exact Finset.le_sup' (fun a => ‖(psiAP t q a : ℂ) -
      psiChi t (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖) ha
  have hgap : ‖psiChi t (1 : DirichletCharacter ℂ q) - (psiTot t : ℂ)‖
      ≤ (q.primeFactors.card : ℝ) * Real.log t := norm_psiChi_one_sub_psiTot_le ht
  have habs : |psiAP t q a - psiTot t / (q.totient : ℝ)|
      = ‖(psiAP t q a : ℂ) - (psiTot t : ℂ) / (q.totient : ℂ)‖ := by
    rw [show ((psiTot t : ℂ) / (q.totient : ℂ)) = ((psiTot t / q.totient : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hrw : (psiAP t q a : ℂ) - (psiTot t : ℂ) / (q.totient : ℂ)
      = ((psiAP t q a : ℂ) - psiChi t (1 : DirichletCharacter ℂ q) / (q.totient : ℂ))
        + (psiChi t (1 : DirichletCharacter ℂ q) - (psiTot t : ℂ)) / (q.totient : ℂ) := by
    field_simp
    ring
  rw [habs, hrw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, Complex.norm_natCast]
  refine add_le_add hsup ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hgap (inv_nonneg.mpr hφpos.le)
lemma primesCount_one_zero_abel {x : ℕ} (hx : 2 ≤ x) :
    (primesCount x 1 0 : ℝ)
      = (Real.log x)⁻¹ * psiTot x
        + ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * psiTot i
        - ∑ n ∈ Finset.Ioc 1 x, ppTerm n := by
  rw [primesCount_abel hx (by norm_num : (0 : ℕ) < 1), psiAP_one_zero]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [psiAP_one_zero])
  · exact Finset.sum_congr (Finset.filter_true_of_mem (fun n _ => by simp [Nat.mod_one]))
      (fun _ _ => rfl)
lemma maxDiscrepancy_le_core {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    maxDiscrepancy x q
      ≤ (Real.log x)⁻¹
          * (dispDisc x q + (q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
        + ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
              * (dispDisc i q + (q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
        + 2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n := by
  haveI : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := by omega
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hLxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hP0 : 0 ≤ ∑ n ∈ Finset.Ioc 1 x, ppTerm n := Finset.sum_nonneg (fun n _ => ppTerm_nonneg n)
  have hw : ∀ i ∈ Finset.Ioc 1 (x - 1),
      0 ≤ (Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    have h1 : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi.1)
    have hmono : Real.log i ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
        (by exact_mod_cast (by omega : i ≤ i + 1))
    have hinv : (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log i)⁻¹ := by gcongr
    linarith
  rw [maxDiscrepancy, dif_neg hq0]
  refine Finset.sup'_le _ _ (fun a ha => ?_)
  rw [Finset.mem_filter, Finset.mem_range] at ha
  have haq : a < q := ha.1
  have hacop : a ∈ (Finset.range q).filter (Nat.Coprime q) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨haq, ha.2.symm⟩
  rw [primesCount_abel hx haq, primesCount_one_zero_abel hx]
  have key : ∑ i ∈ Finset.Ioc 1 (x - 1),
        ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * psiAP i q a
        - (∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * psiTot i) / (q.totient : ℝ)
      = ∑ i ∈ Finset.Ioc 1 (x - 1),
          ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
            * (psiAP i q a - psiTot i / (q.totient : ℝ)) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hinner_eq :
      (Real.log x)⁻¹ * psiAP x q a
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * psiAP i q a
          - ∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q), ppTerm n
        - ((Real.log x)⁻¹ * psiTot x
            + ∑ i ∈ Finset.Ioc 1 (x - 1),
                ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * psiTot i
            - ∑ n ∈ Finset.Ioc 1 x, ppTerm n) / (q.totient : ℝ)
      = (Real.log x)⁻¹ * (psiAP x q a - psiTot x / (q.totient : ℝ))
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
                * (psiAP i q a - psiTot i / (q.totient : ℝ))
          - (∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q), ppTerm n
              - (∑ n ∈ Finset.Ioc 1 x, ppTerm n) / (q.totient : ℝ)) := by
    rw [← key]; ring
  rw [hinner_eq]
  set S1 : ℝ := (Real.log x)⁻¹ * (psiAP x q a - psiTot x / (q.totient : ℝ)) with hS1
  set S2 : ℝ := ∑ i ∈ Finset.Ioc 1 (x - 1),
      ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
        * (psiAP i q a - psiTot i / (q.totient : ℝ)) with hS2
  set S3 : ℝ := ∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q), ppTerm n
      - (∑ n ∈ Finset.Ioc 1 x, ppTerm n) / (q.totient : ℝ) with hS3
  have htri : |S1 + S2 - S3| ≤ |S1| + |S2| + |S3| := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have := abs_add_le S1 S2
    linarith
  refine htri.trans ?_
  have hb1 : |S1| ≤ (Real.log x)⁻¹
      * (dispDisc x q + (q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ)) := by
    rw [hS1, abs_mul, abs_of_nonneg (inv_nonneg.mpr hLxpos.le)]
    exact mul_le_mul_of_nonneg_left (abs_Epsi_le (by omega) hacop) (inv_nonneg.mpr hLxpos.le)
  have hb2 : |S2| ≤ ∑ i ∈ Finset.Ioc 1 (x - 1),
      ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
        * (dispDisc i q + (q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ)) := by
    rw [hS2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Finset.mem_Ioc] at hi
    rw [abs_mul, abs_of_nonneg (hw i (Finset.mem_Ioc.mpr hi))]
    exact mul_le_mul_of_nonneg_left (abs_Epsi_le (by omega) hacop)
      (hw i (Finset.mem_Ioc.mpr hi))
  have hb3 : |S3| ≤ 2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n := by
    rw [hS3]
    have hPqa : ∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q), ppTerm n
        ≤ ∑ n ∈ Finset.Ioc 1 x, ppTerm n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => ppTerm_nonneg n)
    have hPqa0 : 0 ≤ ∑ n ∈ (Finset.Ioc 1 x).filter (fun n => n % q = a % q), ppTerm n :=
      Finset.sum_nonneg (fun n _ => ppTerm_nonneg n)
    have hmean : (∑ n ∈ Finset.Ioc 1 x, ppTerm n) / (q.totient : ℝ)
        ≤ ∑ n ∈ Finset.Ioc 1 x, ppTerm n := div_le_self hP0 hφ1
    have hmean0 : 0 ≤ (∑ n ∈ Finset.Ioc 1 x, ppTerm n) / (q.totient : ℝ) :=
      div_nonneg hP0 hφpos.le
    rw [abs_le]
    constructor <;> nlinarith [hPqa, hPqa0, hmean, hmean0]
  linarith [hb1, hb2, hb3]
def PsiToPiCore' : Prop :=
  ∀ (x : ℕ) (B M : ℝ), 3 ≤ x → 0 ≤ B → 0 ≤ M →
    (∀ y : ℕ, y ≤ x →
        ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, dispDisc y q ≤ M) →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy x q
      ≤ 5 * (1 + Real.log x) ^ 3 + 2 * M + 4 * x * (1 + Real.log x) / (Real.log x) ^ B
theorem psiToPiCore'_holds : PsiToPiCore' := by
  intro x B M hx3 hB hM hyp
  set Q := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊ with hQdef
  have hx2 : 2 ≤ x := by omega
  have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hLxpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLxnn : 0 ≤ Real.log x := hLxpos.le
  have hLx1 : 1 ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1logx : (0 : ℝ) ≤ 1 + Real.log x := by linarith
  have hLBpos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hLxpos B
  have hLBge1 : (1 : ℝ) ≤ (Real.log x) ^ B := by
    calc (1 : ℝ) = (Real.log x) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (Real.log x) ^ B := Real.rpow_le_rpow_of_exponent_le hLx1 hB
  have hsqrtnn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hQle_val : (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B := Nat.floor_le (by positivity)
  have hQle_sqrt : (Q : ℝ) ≤ Real.sqrt x := by
    refine hQle_val.trans ?_
    rw [div_le_iff₀ hLBpos]; nlinarith only [hLBge1, hsqrtnn]
  have hP10nn : 0 ≤ ∑ n ∈ Finset.Ioc 1 x, ppTerm n :=
    Finset.sum_nonneg (fun n _ => ppTerm_nonneg n)
  have hP10le : ∑ n ∈ Finset.Ioc 1 x, ppTerm n ≤ Real.sqrt x * Real.log x / Real.log 2 :=
    sum_ppTerm_le x
  have htele := sum_w_telescope hx2
  have hwnn : ∀ i ∈ Finset.Ioc 1 (x - 1),
      0 ≤ (Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    have h1 : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi.1)
    have hmono : Real.log i ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
        (by exact_mod_cast (by omega : i ≤ i + 1))
    have hinv : (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log i)⁻¹ := by gcongr
    linarith
  have hwsumnn : 0 ≤ ∑ i ∈ Finset.Ioc 1 (x - 1),
      ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) :=
    Finset.sum_nonneg hwnn
  have hRHSnn : 0 ≤ 5 * (1 + Real.log x) ^ 3 + 2 * M
      + 4 * x * (1 + Real.log x) / (Real.log x) ^ B := by
    have : 0 ≤ 4 * (x : ℝ) * (1 + Real.log x) / (Real.log x) ^ B := by positivity
    have h1 : 0 ≤ 5 * (1 + Real.log x) ^ 3 := by positivity
    linarith
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
  · rw [hQ0, show Finset.Icc 1 0 = (∅ : Finset ℕ) from rfl, Finset.sum_empty]
    exact hRHSnn
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  refine (Finset.sum_le_sum (fun q hq =>
    maxDiscrepancy_le_core hx2 (Finset.mem_Icc.mp hq).1)).trans ?_
  have hperq : ∀ q ∈ Finset.Icc 1 Q,
      (Real.log x)⁻¹ * (dispDisc x q + (q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
        + ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
              * (dispDisc i q + (q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
        + 2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n
      ≤ ((Real.log x)⁻¹ * dispDisc x q
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
        + (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2)
        + 2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hωnn : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) := by positivity
    have hωφnn : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ) := by positivity
    have hsplit :
        (Real.log x)⁻¹ * (dispDisc x q + (q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
                * (dispDisc i q + (q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
        = ((Real.log x)⁻¹ * dispDisc x q
            + ∑ i ∈ Finset.Ioc 1 (x - 1),
                ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
          + ((Real.log x)⁻¹ * ((q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
            + ∑ i ∈ Finset.Ioc 1 (x - 1),
                ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
                  * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))) := by
      have hdist : ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
              * (dispDisc i q + (q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
          = (∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
            + ∑ i ∈ Finset.Ioc 1 (x - 1),
                ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
                  * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [mul_add, hdist]; ring
    have hop : (Real.log x)⁻¹ * ((q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
                * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
        ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2) := by
      have e0 : (Real.log x)⁻¹ * ((q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
          = (q.primeFactors.card : ℝ) / (q.totient : ℝ) := by
        field_simp
      have e1 : ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
              * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
          ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ)
              * (Real.log x * ((Real.log 2)⁻¹ - (Real.log x)⁻¹)) := by
        rw [← htele, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [Finset.mem_Ioc] at hi
        have hlogi : Real.log i ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
            (by exact_mod_cast (by omega : i ≤ x))
        have hlogi0 : 0 ≤ Real.log i := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
        have hwi : 0 ≤ (Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ :=
          hwnn i (Finset.mem_Ioc.mpr hi)
        have : ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
              * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
            = (q.primeFactors.card : ℝ) / (q.totient : ℝ)
                * (Real.log i * ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)) := by
          ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ hωφnn
        exact mul_le_mul_of_nonneg_right hlogi hwi
      have ecomp : (q.primeFactors.card : ℝ) / (q.totient : ℝ)
            + (q.primeFactors.card : ℝ) / (q.totient : ℝ)
                * (Real.log x * ((Real.log 2)⁻¹ - (Real.log x)⁻¹))
          = (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2) := by
        field_simp
        ring
      rw [e0]
      linarith [e1, ecomp]
    rw [hsplit]
    linarith [hop]
  refine (Finset.sum_le_sum hperq).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdispTot : ∑ q ∈ Finset.Icc 1 Q,
        ((Real.log x)⁻¹ * dispDisc x q
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
      ≤ 2 * M := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbnd : ∑ q ∈ Finset.Icc 1 Q,
          ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q
        ≤ (∑ i ∈ Finset.Ioc 1 (x - 1), ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)) * M := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [Finset.mem_Ioc] at hi
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (hyp i (by omega)) (hwnn i (Finset.mem_Ioc.mpr hi))
    have hb0 : (Real.log x)⁻¹ * ∑ q ∈ Finset.Icc 1 Q, dispDisc x q ≤ (Real.log x)⁻¹ * M :=
      mul_le_mul_of_nonneg_left (hyp x le_rfl) (inv_nonneg.mpr hLxnn)
    have hle2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hlog2]; linarith only [hlog2, Real.log_two_gt_d9]
    have hcomb : (Real.log x)⁻¹ * M + (∑ i ∈ Finset.Ioc 1 (x - 1),
          ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)) * M ≤ 2 * M := by
      rw [← add_mul, htele]
      have : (Real.log x)⁻¹ + ((Real.log 2)⁻¹ - (Real.log x)⁻¹) = (Real.log 2)⁻¹ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hle2 hM
    linarith [hb0, hbnd, hcomb]
  have homegaTot : ∑ q ∈ Finset.Icc 1 Q,
        (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2)
      ≤ 5 * (1 + Real.log x) ^ 3 := by
    have hrw : ∑ q ∈ Finset.Icc 1 Q,
          (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2)
        = ∑ q ∈ Finset.Icc 1 Q,
            (q.primeFactors.card : ℝ) * (Real.log x / Real.log 2) / (q.totient : ℝ) := by
      refine Finset.sum_congr rfl (fun q _ => by ring)
    rw [hrw]
    refine (sum_omega_mul_le hQpos (by positivity)).trans ?_
    have hlogQ : Real.log Q ≤ Real.log x / 2 := by
      have := Real.log_le_log (show (0 : ℝ) < Q by exact_mod_cast hQpos) hQle_sqrt
      rwa [Real.log_sqrt hxpos.le] at this
    have hlogbQ : Real.logb 2 Q ≤ Real.log x / (2 * Real.log 2) := by
      rw [Real.logb, div_le_div_iff₀ hlog2 (by positivity)]
      nlinarith only [hlog2, hlogQ]
    have hlogQx : Real.log Q ≤ Real.log x := by linarith [hlogQ]
    have hLL2nn : 0 ≤ Real.log x / Real.log 2 := div_nonneg hLxnn hlog2.le
    have hlogQnn : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQpos)
    have hmidnn : 0 ≤ Real.log x / (2 * Real.log 2) * (Real.log x / Real.log 2) :=
      mul_nonneg (div_nonneg hLxnn (by positivity)) hLL2nn
    have hsqnn : 0 ≤ (Real.log x) ^ 2 * (1 + Real.log x) := mul_nonneg (sq_nonneg _) h1logx
    calc Real.logb 2 Q * (Real.log x / Real.log 2) * (4 * (1 + Real.log Q))
        ≤ (Real.log x / (2 * Real.log 2)) * (Real.log x / Real.log 2) * (4 * (1 + Real.log x)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hlogbQ hLL2nn
          · linarith [hlogQx]
          · linarith [hlogQnn]
          · exact hmidnn
      _ = (2 / (Real.log 2) ^ 2) * ((Real.log x) ^ 2 * (1 + Real.log x)) := by
          field_simp; ring
      _ ≤ 5 * ((Real.log x) ^ 2 * (1 + Real.log x)) := by
          refine mul_le_mul_of_nonneg_right ?_ hsqnn
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.log_two_gt_d9]
      _ ≤ 5 * ((1 + Real.log x) ^ 2 * (1 + Real.log x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul_of_nonneg_right ?_ h1logx
          linarith only [hLxpos]
      _ = 5 * (1 + Real.log x) ^ 3 := by ring
  have hfreightTot : ∑ q ∈ Finset.Icc 1 Q, (2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n)
      ≤ 4 * x * (1 + Real.log x) / (Real.log x) ^ B := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hsqrtsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have hb : (Q : ℝ) * (2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n)
        ≤ (Real.sqrt x / (Real.log x) ^ B) * (2 * (Real.sqrt x * Real.log x / Real.log 2)) := by
      apply mul_le_mul hQle_val _ (by positivity) (by positivity)
      linarith [hP10le]
    refine hb.trans ?_
    have hnum : Real.sqrt x * (2 * (Real.sqrt x * Real.log x / Real.log 2))
        ≤ 4 * x * (1 + Real.log x) := by
      have heq : Real.sqrt x * (2 * (Real.sqrt x * Real.log x / Real.log 2))
          = 2 * (Real.sqrt x * Real.sqrt x) * Real.log x / Real.log 2 := by ring
      rw [heq, hsqrtsq, div_le_iff₀ hlog2]
      nlinarith only [hLx1, hxR, hlog2, Real.log_two_gt_d9,
          mul_nonneg hxpos.le hLxnn, mul_nonneg hxpos.le hlog2.le]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hLBpos hLBpos]
    exact mul_le_mul_of_nonneg_right hnum hLBpos.le
  linarith [hdispTot, homegaTot, hfreightTot]
theorem psiToPiTransfer_of_core' (hCore : PsiToPiCore') : PsiToPiTransfer := by
  intro hψ A hA
  obtain ⟨B', C', hB', hC', hψb⟩ := hψ (A + 1) (by linarith)
  refine ⟨B' + A + 1, 9 + 2 * C', by linarith, by linarith, ?_⟩
  filter_upwards [absorb_nat (θ := (0 : ℝ)) (k := (3 : ℝ)) (A := A) (M := (5 : ℝ))
        (by norm_num) (by norm_num) (by norm_num),
      eventually_ge_atTop 3] with x habs hx3
  have hx2 : 2 ≤ x := by omega
  have hx3R : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    apply Real.log_le_log (Real.exp_pos 1)
    calc Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      _ ≤ (x : ℝ) := hx3R
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hLApos : (0 : ℝ) < (Real.log x) ^ A := Real.rpow_pos_of_pos hLpos A
  have hLA1pos : (0 : ℝ) < (Real.log x) ^ (A + 1) := Real.rpow_pos_of_pos hLpos (A + 1)
  have hM0 : 0 ≤ C' * (x : ℝ) / (Real.log x) ^ (A + 1) :=
    div_nonneg (mul_nonneg hC' hxpos.le) hLA1pos.le
  have hBmono : Real.sqrt x / (Real.log x) ^ (B' + A + 1) ≤ Real.sqrt x / (Real.log x) ^ B' :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hLpos B')
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hsub : Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (B' + A + 1)⌋₊
      ⊆ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B'⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor hBmono)
  have hyp : ∀ y : ℕ, y ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (B' + A + 1)⌋₊, dispDisc y q
        ≤ C' * (x : ℝ) / (Real.log x) ^ (A + 1) := by
    intro y hyx
    calc ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ (B' + A + 1)⌋₊, dispDisc y q
        ≤ ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B'⌋₊, dispDisc y q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => dispDisc_nonneg y q)
      _ ≤ C' * (x : ℝ) / (Real.log x) ^ (A + 1) := hψb x y hx2 hyx
  have hcore := hCore x (B' + A + 1) (C' * (x : ℝ) / (Real.log x) ^ (A + 1))
    hx3 (by positivity) hM0 hyp
  refine le_trans hcore ?_
  rw [Real.rpow_zero, mul_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at habs
  have hLexp1 : (Real.log x) ^ A ≤ (Real.log x) ^ (A + 1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h2M : 2 * (C' * (x : ℝ) / (Real.log x) ^ (A + 1))
      ≤ 2 * (C' * (x : ℝ) / (Real.log x) ^ A) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg hC' hxpos.le) hLApos hLexp1) (by norm_num)
  have hLA1eq : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have h4 : 4 * (x : ℝ) * (1 + Real.log x) / (Real.log x) ^ (B' + A + 1)
      ≤ 8 * (x : ℝ) / (Real.log x) ^ A := by
    have hstepA : 4 * (x : ℝ) * (1 + Real.log x) / (Real.log x) ^ (B' + A + 1)
        ≤ 4 * (x : ℝ) * (1 + Real.log x) / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left (by positivity) hLA1pos
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    refine hstepA.trans ?_
    rw [hLA1eq, div_le_div_iff₀ (by positivity) hLApos]
    linarith only [mul_nonneg (mul_nonneg hxpos.le hLApos.le)
        (by linarith : (0 : ℝ) ≤ Real.log x - 1)]
  calc 5 * (1 + Real.log x) ^ 3 + 2 * (C' * (x : ℝ) / (Real.log x) ^ (A + 1))
          + 4 * (x : ℝ) * (1 + Real.log x) / (Real.log x) ^ (B' + A + 1)
      ≤ (x : ℝ) / (Real.log x) ^ A + 2 * (C' * (x : ℝ) / (Real.log x) ^ A)
          + 8 * (x : ℝ) / (Real.log x) ^ A := add_le_add (add_le_add habs h2M) h4
    _ = (9 + 2 * C') * (x : ℝ) / (Real.log x) ^ A := by ring
theorem psiToPiTransfer_holds : PsiToPiTransfer := psiToPiTransfer_of_core' psiToPiCore'_holds
theorem hasLevel_half_of_siegelWalfisz (hSW : SiegelWalfisz) : HasLevel (1 / 2) :=
  hasLevel_half_of_siegelWalfisz_of_bridge hSW psiToPiTransfer_holds
end Salt.BV
end


theorem OMA.solution : OMA.R_mo_48669_c2_R1.H2 := Salt.BV.hasLevel_half_of_siegelWalfisz
