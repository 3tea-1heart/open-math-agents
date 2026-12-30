import OMAStatements.S_oeis_a358982_c2

-- Credit: @pankajarm
-- The mathematics is due to K. G. Hare, S. Laishram and T. Stoll,
-- Stolarsky's conjecture and the sum of digits of polynomial values,
-- arXiv:1001.4169 (2010), proof of Theorem 1.3, equation (13), Lemma 3.1
-- and the opening example of section 4. We compute the decimal specialization.
-- @agchua #25989 (2026-11-28) identified the no-trailing-zero reading.
-- The parent scaling proof #26405 of the same day is independent of this proof.
-- Only this Lean proof is claimed.

namespace OMA.S_oeis_a358982_c2

theorem block {k a y : ℕ} (ha : a < 10 ^ k) (hy : 0 < y) :
    digitSum (a + 10 ^ k * y) = digitSum a + digitSum y := by
  have hl := (Nat.digits_length_le_iff (b := 10) (by decide) a).mpr ha
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (n := a)
    (k := k - (Nat.digits 10 a).length) (by decide) hy
  rw [Nat.add_sub_of_le hl] at h
  simp only [digitSum, ← h, List.sum_append, List.sum_replicate, nsmul_zero, add_zero]

theorem nines (k : ℕ) : digitSum (10 ^ k - 1) = 9 * k := by
  induction k with
  | zero => simp [digitSum]
  | succ k ih =>
    have hp : 0 < 10 ^ k := by positivity
    rw [show 10 ^ (k+1) - 1 = 9 + 10 * (10 ^ k - 1) by rw [pow_succ]; omega]
    unfold digitSum at ih ⊢
    rw [Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)),
      List.sum_cons, ih]
    omega

theorem identity (b : ℤ) :
    (3 + b * (3 + b * ((b - 1) + b * (2 + b * 3)))) ^ 3 =
      27 + b * (81 + b * (54 + b * (54 + b * (225 + b * (198 + b *
        (53 + b * (198 + b * (225 + b * (54 + b * (54 + b * (81 + b * 27))))))))))) := by
  ring

def blocks (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + b * blocks b l

theorem blocks_pos (b a : ℕ) (l : List ℕ) (ha : 0 < a) :
    0 < blocks b (a :: l) := by
  rw [blocks]
  exact Nat.add_pos_left ha _

theorem blocks_sum (k : ℕ) (l : List ℕ) (h : ∀ a ∈ l, 0 < a ∧ a < 10 ^ k) :
    digitSum (blocks (10 ^ k) l) = (l.map digitSum).sum := by
  induction l with
  | nil => simp [blocks, digitSum]
  | cons a l ih =>
    have ha := h a (by simp)
    cases l with
    | nil => simp [blocks]
    | cons b l =>
      have hb := h b (by simp)
      rw [blocks, block ha.2 (blocks_pos _ _ _ hb.1), List.map_cons, List.sum_cons,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

def coeffs : List ℕ := [27, 81, 54, 54, 225, 198, 53, 198, 225, 54, 54, 81, 27]

theorem coeffs_sum : (coeffs.map digitSum).sum = 134 := by decide

theorem coeffs_bounds : ∀ a ∈ coeffs, 0 < a ∧ a < 1000 := by decide

def family (k : ℕ) : ℕ :=
  let b := 10 ^ k
  3 + b * (3 + b * ((b - 1) + b * (2 + b * 3)))

theorem cube_eq (k : ℕ) : family k ^ 3 = blocks (10 ^ k) coeffs := by
  have hp : 1 ≤ 10 ^ k := by
    have : 0 < 10 ^ k := by positivity
    omega
  apply Int.ofNat_inj.mp
  simp only [family, coeffs, blocks, mul_zero, add_zero]
  push_cast [Nat.cast_sub hp]
  exact identity _

theorem family_sum (k : ℕ) (hk : 3 ≤ k) : digitSum (family k) = 9 * k + 11 := by
  have hb : 1000 ≤ 10 ^ k := Nat.pow_le_pow_right (n := 10) (by decide) hk
  have h3 : 3 < 10 ^ k := by omega
  have h2 : 2 < 10 ^ k := by omega
  have hsub : 10 ^ k - 1 < 10 ^ k := by omega
  simp only [family]
  rw [block h3 (by positivity), block h3 (by positivity),
    block hsub (by positivity), block h2 (by positivity), nines]
  have hd : digitSum 3 = 3 := by decide
  have he : digitSum 2 = 2 := by decide
  omega

theorem cube_sum (k : ℕ) (hk : 3 ≤ k) : digitSum (family k ^ 3) = 134 := by
  have hb : 1000 ≤ 10 ^ k := Nat.pow_le_pow_right (n := 10) (by decide) hk
  rw [cube_eq, blocks_sum, coeffs_sum]
  exact fun a ha => ⟨(coeffs_bounds a ha).1, lt_of_lt_of_le (coeffs_bounds a ha).2 hb⟩

theorem family_bound (k : ℕ) (hk : 3 ≤ k) :
    family k % 10 = 3 ∧ k < family k := by
  have h : k < 10 ^ k := Nat.lt_pow_self (by decide)
  have hp : 0 < 10 ^ k := by positivity
  simp only [family]
  constructor
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
  · exact lt_of_lt_of_le h (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_add_left _ _))

end OMA.S_oeis_a358982_c2

open OMA.S_oeis_a358982_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358982_c2.main := by
  intro C
  apply Set.infinite_of_forall_exists_gt
  intro n
  let k := C + n + 14
  have hk : 3 ≤ k := by omega
  obtain ⟨hl, hu⟩ := family_bound k hk
  refine ⟨family k, ⟨hl, ?_, cube_sum k hk, ?_⟩, by omega⟩
  · rw [family_sum k hk]
    omega
  · rw [cube_sum k hk, family_sum k hk]
    omega
