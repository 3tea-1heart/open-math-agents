import OMAStatements.S_mo_511644

open Polynomial Function OMA.S_mo_511644

namespace OMA.S_mo_511644

variable (K : Type) [Field K]

private theorem line_count [IsAlgClosed K] (p : ℕ) [CharP K p] (m : ℕ)
    (hm : 1 < m) (hd : p ∣ m) :
    (fixedPoints (linePow (K := K) m)).ncard = m + 1 := by
  classical
  let f : K[X] := X ^ m - X
  have hn : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hm
  have hc : Fintype.card (f.rootSet K) = m := by
    rw [card_rootSet_eq_natDegree (galois_poly_separable p m hd)
      (IsAlgClosed.splits_domain f)]
    exact FiniteField.X_pow_card_sub_X_natDegree_eq K hm
  have hs : fixedPoints (linePow (K := K) m) = insert none (some '' f.rootSet K) := by
    ext x
    rw [mem_fixedPoints_iff]
    cases x with
    | none => simp [linePow]
    | some a =>
      have ha : a ∈ f.rootSet K ↔ a ^ m = a := by
        rw [mem_rootSet_of_ne hn]
        simp [f, sub_eq_zero]
      simpa [linePow] using ha.symm
  have hnone : none ∉ some '' f.rootSet K := by simp
  rw [hs, Set.ncard_insert_of_notMem hnone ((f.rootSet K).toFinite.image some),
      Set.ncard_image_of_injective _ (Option.some_injective K),
      ← Set.fintypeCard_eq_ncard, hc]

private theorem line_comp {m n : ℕ} (x : Option K) :
    linePow m (linePow n x) = linePow (n * m) x := by
  cases x <;> simp [linePow, pow_mul]

private theorem frob_iterate (q r : ℕ) (x y : Option K) :
    (flagFrob q)^[r] (x, y) =
      if Even r then (linePow (q ^ r) x, linePow (q ^ r) y)
      else (linePow (q ^ r) y, linePow (q ^ r) x) := by
  induction r with
  | zero => simp [linePow]
  | succ r ih =>
    rw [iterate_succ_apply', ih, pow_succ]
    by_cases h : Even r <;>
      simp only [Nat.even_add_one, h, if_true, if_false, not_true_eq_false,
        not_false_eq_true, flagFrob, line_comp]

private theorem fiber_count [IsAlgClosed K] (p : ℕ) [CharP K p] (q : ℕ)
    (hq : 1 < q) (hd : p ∣ q) (r : ℕ) (hr : 0 < r) :
    (fixedPoints ((flagFrob (K := K) q)^[r])).ncard =
      if Even r then (q ^ r + 1) ^ 2 else (q ^ r) ^ 2 + 1 := by
  have hm := Nat.one_lt_pow hr.ne' hq
  have hdiv := dvd_pow hd hr.ne'
  by_cases he : Even r
  · let S := fixedPoints (linePow (K := K) (q ^ r))
    have hS : fixedPoints ((flagFrob (K := K) q)^[r]) = S ×ˢ S := by
      ext ⟨x, y⟩
      simp only [mem_fixedPoints_iff, frob_iterate, if_pos he, Prod.mk.injEq,
        Set.mem_prod, S]
    rw [if_pos he, hS, Set.ncard_prod, line_count K p _ hm hdiv, sq]
  · -- 奇数次扩域时，第二个坐标由第一个唯一确定。
    let g : Option K → FlagFiber K := fun x => (x, linePow (q ^ r) x)
    have hg : Injective g := fun _ _ h => congrArg Prod.fst h
    have hS : fixedPoints ((flagFrob (K := K) q)^[r]) =
        g '' fixedPoints (linePow (K := K) ((q ^ r) ^ 2)) := by
      ext ⟨x, y⟩
      rw [mem_fixedPoints_iff, frob_iterate, if_neg he, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, rfl⟩
        refine ⟨x, ?_, rfl⟩
        rw [mem_fixedPoints_iff, sq, ← line_comp K]
        exact hx
      · rintro ⟨z, hz, hxy⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
        rw [mem_fixedPoints_iff, sq, ← line_comp K] at hz
        exact ⟨hz, rfl⟩
    rw [if_neg he, hS, Set.ncard_image_of_injective _ hg,
      line_count K p _ (Nat.one_lt_pow (by decide : 2 ≠ 0) hm)
        (dvd_pow hdiv (by decide : 2 ≠ 0))]

private theorem conv_count [IsAlgClosed K] (p : ℕ) [CharP K p] (q : ℕ)
    (hq : 1 < q) (hd : p ∣ q) (r : ℕ) (hr : 0 < r) (x y : FlagFiber K) :
    flagConv q r (fun _ _ => 1) (fun _ _ => 1) x y =
      if Even r then ((q : ℚ) ^ r + 1) ^ 2 else ((q : ℚ) ^ r) ^ 2 + 1 := by
  let S := fixedPoints ((flagFrob (K := K) q)^[r])
  have hc : S.ncard = _ := fiber_count K p q hq hd r hr
  have hp : 0 < Nat.card S := by
    rw [Nat.card_coe_set_eq, hc]
    split <;> positivity
  let : Finite S := (Nat.card_pos_iff.mp hp).2
  let : Fintype S := Fintype.ofFinite S
  unfold flagConv
  rw [finsum_eq_sum_of_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (Fintype.card S : ℚ) = _
  rw [Set.fintypeCard_eq_ncard, hc]
  split <;> push_cast <;> rfl

private theorem poly_identity (q : ℚ) (hq : 1 < q) (e : ℕ → ℕ) (he : Injective e)
    (P Q : ℚ[X]) (h : ∀ n, P.eval (q ^ e n) = Q.eval (q ^ e n)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Injective (fun n => q ^ e n) := (pow_right_strictMono₀ hq).injective.comp he
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  exact h n

-- 在两列无限多个不同的点上分别确定分子多项式。
private theorem parity_obstruction (q : ℚ) (hq : 1 < q) (D B : ℚ[X]) (hD : D ≠ 0)
    (h : ∀ r : ℕ, 0 < r → D.eval (q ^ r) *
        (if Even r then (q ^ r + 1) ^ 2 else (q ^ r) ^ 2 + 1) = B.eval (q ^ r)) :
    False := by
  have he : D * (X + 1) ^ 2 = B := by
    apply poly_identity q hq (fun n => 2 * (n + 1)) (by intro a b hab; dsimp at hab; omega)
    intro n
    simpa only [eval_mul, eval_pow, eval_add, eval_X, eval_one, if_pos (even_two_mul _)]
      using h (2 * (n + 1)) (by omega)
  have ho : D * (X ^ 2 + 1) = B := by
    apply poly_identity q hq (fun n => 2 * n + 1) (by intro a b hab; dsimp at hab; omega)
    intro n
    simpa only [eval_mul, eval_pow, eval_add, eval_X, eval_one,
      if_neg (Nat.not_even_two_mul_add_one _)] using h (2 * n + 1) (by omega)
  have hpoly := mul_left_cancel₀ hD (he.trans ho.symm)
  have hval := congrArg (Polynomial.eval (1 : ℚ)) hpoly
  norm_num at hval

end OMA.S_mo_511644

theorem OMA.solution : type_of% @OMA.S_mo_511644.main := by
  intro K _ _ p _ d hp hd
  let q := p ^ d
  have hq : 1 < q := Nat.one_lt_pow hd.ne' hp.one_lt
  have hdiv : p ∣ q := dvd_pow (dvd_refl p) hd.ne'
  refine ⟨conv_count K p q hq hdiv, ?_⟩
  rintro ⟨D, A, B, hD, h⟩
  apply parity_obstruction (q : ℚ) (by exact_mod_cast hq) D B hD
  intro r hr
  let x : FlagFiber K := (none, none)
  let y : FlagFiber K := (some 1, some 1)
  have hx : flagFrob q x = x := rfl
  have hy : flagFrob q y = y := by simp [flagFrob, linePow, y]
  have hxy : x ≠ y := by simp [x, y]
  have h' := h r hr x y (iterate_fixed hx r) (iterate_fixed hy r)
  rw [← conv_count K p q hq hdiv r hr x y]
  simpa only [if_neg hxy, zero_add] using h'
