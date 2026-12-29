import OMAStatements.S_mse_5131524

open Finset OMA.S_mse_5131524

namespace CurveComparison

private theorem fourthPower {a b c : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b)
    (h : a * b = c ^ 2) : ∃ u : ℤ, u ≠ 0 ∧ a ^ 2 = u ^ 4 := by
  obtain ⟨u, hu⟩ := Int.sq_of_isCoprime hab h
  refine ⟨u, ?_, ?_⟩
  · rintro rfl
    simp [ha] at hu
  · rcases hu with hu | hu <;> rw [hu] <;> ring

-- 约分后 a、b、a²+b² 两两互素。若其积是平方，就得到费马四次方程的解。
private theorem notSquare {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) :
    ¬ IsSquare ((a ^ 2 + b ^ 2) * (a * b)) := by
  intro hs
  obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp hs
  have hd := Int.isCoprime_of_sq_sum' hab
  obtain ⟨w, hw⟩ := Int.sq_of_isCoprime hd hc
  obtain ⟨u, hu, hua⟩ := fourthPower (c := c) ha
    (hab.mul_right hd.symm.of_mul_left_left) (by rw [← hc]; ring)
  obtain ⟨v, hv, hvb⟩ := fourthPower (c := c) hb
    (hab.symm.mul_right hd.symm.of_mul_left_right) (by rw [← hc]; ring)
  apply not_fermat_42 (c := w) hu hv
  rw [← hua, ← hvb]
  exact hw.resolve_right (by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg w])

private theorem firstX {x y : ℚ} (h : y ^ 2 = x ^ 3 + x) : x = 0 := by
  by_contra hx
  have hcop : IsCoprime x.num (x.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
  apply notSquare (Rat.num_ne_zero.mpr hx) (by exact_mod_cast x.den_ne_zero) hcop
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨y * (x.den : ℚ) ^ 2, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  linear_combination -(x.den : ℚ) ^ 4 * h

-- 对 x ≠ 0 的点使用从第二条曲线到第一条曲线的二次同源映射。
private theorem secondX {x y : ℚ} (h : y ^ 2 = x ^ 3 - 4 * x) :
    x = 0 ∨ x = 2 ∨ x = -2 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  have hm : (y * (x ^ 2 + 4) / (8 * x ^ 2)) ^ 2 =
      ((x ^ 2 - 4) / (4 * x)) ^ 3 + (x ^ 2 - 4) / (4 * x) := by
    rw [div_pow, mul_pow y, h]
    field_simp
    ring
  have h4 := (div_eq_zero_iff.mp (firstX hm)).resolve_right (mul_ne_zero (by norm_num) hx)
  exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith))

theorem distinctReductions (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ({0, 2, -2} : Finset (ZMod p)).card = 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h := Ring.two_ne_zero hc
  exact card_triple_eq_three_iff.mpr
    ⟨h.symm, (neg_ne_zero.mpr h).symm, Ne.symm (mt (Ring.eq_self_iff_eq_zero_of_char_ne_two hc).mp h)⟩

private theorem atTwo : pointCount 1 2 = pointCount (-4) 2 := by
  simp only [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

section FiniteField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem roots (hc : ringChar F ≠ 2) (a : F) :
    (#{y : F | y ^ 2 = a} : ℤ) = quadraticChar F a + 1 := by
  simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hc a

private theorem affineCard (hc : ringChar F ≠ 2) (f : F → F) :
    (Nat.card {P : F × F // P.2 ^ 2 = f P.1} : ℤ) =
      (∑ x : F, quadraticChar F (f x)) + Fintype.card F := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, natCast_card_filter,
    Fintype.sum_prod_type]
  simp only [sum_boole, roots hc, sum_add_distrib, sum_const, card_univ, nsmul_one]

-- 方程 (x²+1)/x = t 的解由 z = 2x-t 与 z² = t²-4 的解一一对应。
private theorem fiberCard (hc : ringChar F ≠ 2) (t : F) :
    (#{x ∈ (univ : Finset F).erase 0 | (x ^ 2 + 1) / x = t} : ℤ) =
      quadraticChar F (t ^ 2 - 4) + 1 := by
  have h2 := Ring.two_ne_zero hc
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  rw [← roots hc, Nat.cast_inj]
  refine card_equiv ((Equiv.mulLeft₀ 2 h2).trans (Equiv.subRight t)) ?_
  intro x
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  change (x ≠ 0 ∧ (x ^ 2 + 1) / x = t) ↔ (2 * x - t) ^ 2 = t ^ 2 - 4
  constructor
  · rintro ⟨hx, he⟩
    linear_combination 4 * (div_eq_iff hx).mp he
  · intro hz
    have he : x ^ 2 + 1 = t * x := by
      apply mul_left_cancel₀ h4
      linear_combination hz
    have hx : x ≠ 0 := by
      rintro rfl
      simp at he
    exact ⟨hx, (div_eq_iff hx).mpr he⟩

-- 分组后多出的项是整个有限域上的二次特征和，恰为零。
private theorem charSum (hc : ringChar F ≠ 2) :
    (∑ x : F, quadraticChar F (x ^ 3 + x)) =
      ∑ t : F, quadraticChar F (t ^ 3 - 4 * t) := by
  calc
    _ = ∑ x ∈ (univ : Finset F).erase 0, quadraticChar F (x ^ 3 + x) :=
      (sum_erase _ (by simp)).symm
    _ = ∑ x ∈ (univ : Finset F).erase 0, quadraticChar F ((x ^ 2 + 1) / x) := by
      refine sum_congr rfl fun x hx ↦ ?_
      have hx0 := (mem_erase.mp hx).1
      have he : x ^ 3 + x = x ^ 2 * ((x ^ 2 + 1) / x) := by
        field_simp
      rw [he, map_mul, quadraticChar_sq_one' hx0, one_mul]
    _ = ∑ t : F, ∑ x ∈ (univ : Finset F).erase 0 with (x ^ 2 + 1) / x = t,
        quadraticChar F t :=
      (sum_fiberwise' _ (fun x : F ↦ (x ^ 2 + 1) / x) (quadraticChar F)).symm
    _ = ∑ t : F, (quadraticChar F (t ^ 3 - 4 * t) + quadraticChar F t) := by
      refine sum_congr rfl fun t _ ↦ ?_
      rw [sum_const, nsmul_eq_mul, fiberCard hc, show t ^ 3 - 4 * t = (t ^ 2 - 4) * t by ring,
        map_mul, add_mul, one_mul]
    _ = _ := by rw [sum_add_distrib, quadraticChar_sum_zero hc, add_zero]

end FiniteField

theorem localCounts (p : ℕ) (hp : p.Prime) : pointCount 1 p = pointCount (-4) p := by
  by_cases hp2 : p = 2
  · subst p
    exact atTwo
  let : Fact p.Prime := ⟨hp⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  unfold pointCount
  apply congrArg (· + 1)
  apply Nat.cast_injective (R := ℤ)
  simp only [Int.cast_one, one_mul, Int.cast_neg, Int.cast_ofNat, neg_mul, ← sub_eq_add_neg]
  rw [affineCard hc (fun x ↦ x ^ 3 + x), affineCard hc (fun x ↦ x ^ 3 - 4 * x), charSum hc]

end CurveComparison

open CurveComparison

theorem OMA.solution : type_of% @OMA.S_mse_5131524.main := by
  refine ⟨?_, ?_, distinctReductions, localCounts, ?_⟩
  · intro x y
    constructor
    · intro h
      obtain rfl := firstX h
      simpa using h
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro x y
    constructor
    · intro h
      refine ⟨secondX h, ?_⟩
      rcases secondX h with rfl | rfl | rfl <;> norm_num at h <;> exact h
    · rintro ⟨rfl | rfl | rfl, rfl⟩ <;> norm_num
  · intro X
    refine prod_congr rfl fun p hp ↦ ?_
    rw [localCounts p (Nat.prime_of_mem_primesLE hp)]
