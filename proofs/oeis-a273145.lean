import OMAStatements.S_oeis_a273145
-- Credit: @EmadY

open OMA.S_oeis_a273145 PowerSeries Finset

lemma E (t x y) : state (t+1) x y = (state t x y == (state t (x-1) y && state t (x+1) y && state t x (y-1) && state t x (y+1))) := by
  rw [state]
  generalize state t x y = a, state t (x-1) y = b, state t (x+1) y = c, state t x (y-1) = d, state t x (y+1) = e
  revert a b c d e
  decide

def R (t s : ℕ) := t < s ∨ if t % 2 = 1 then s % 4 = (t + 1) % 4 else s % 4 ≠ t % 4

lemma N (P : ℕ → Prop) (x y : ℤ) : P ((x-1).natAbs + y.natAbs) ∧ P ((x+1).natAbs + y.natAbs) ∧ P (x.natAbs + (y-1).natAbs) ∧ P (x.natAbs + (y+1).natAbs) ↔ P (x.natAbs + y.natAbs + 1) ∧ (x.natAbs + y.natAbs = 0 ∨ P (x.natAbs + y.natAbs - 1)) := by
  rcases lt_trichotomy x 0 with h | h | h <;> rcases lt_trichotomy y 0 with g | g | g <;> grind

lemma st (t : ℕ) : ∀ x y, state (t + 1) x y ↔ R t (x.natAbs + y.natAbs) := by
  induction t with
  | zero =>
    intro x y
    rw [E]
    simp [state]
    grind [R]
  | succ t h =>
    intro x y
    rw [E, beq_iff_eq, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, and_assoc, h, N (R t)]
    grind [R]

noncomputable def B (t : ℕ) := Icc (-t : ℤ) t ×ˢ Icc (-t : ℤ) t

noncomputable def O (t M : ℕ) := (B t).filter fun p => p.1.natAbs + p.2.natAbs < 4 * M ∧ (p.1.natAbs + p.2.natAbs) % 4 = 2

lemma off (t M : ℕ) (h : 4 * M ≤ t + 1) : (O t M).card = 8 * M ^ 2 := by
  induction M with
  | zero => simp [O]
  | succ M i =>
    have I (f : ℤ → ℤ) (S : Finset ℤ) : (S.image fun x => (x, f x)).card = S.card := card_image_of_injective _ fun a b h => (Prod.mk.inj h).1
    have : O t (M + 1) = O t M ∪ ((Icc (-(4 * M + 2) : ℤ) (4 * M + 2)).image (fun x => (x, 4 * M + 2 - |x|)) ∪ (Ioo (-(4 * M + 2) : ℤ) (4 * M + 2)).image fun x => (x, |x| - (4 * M + 2))) := by
      ext ⟨x, y⟩
      simp [O, B]
      grind
    rw [this, card_union_of_disjoint, card_union_of_disjoint, I, I, i (by omega)]
    · simp
      grind
    all_goals
      simp [disjoint_left, O]
      grind

lemma A (n : ℕ) : (a (n + 2) : ℤ) = 56 * 4 ^ n - 16 * 2 ^ n + 1 := by
  obtain ⟨T, k⟩ : ∃ T, 4 * 2 ^ n = T + 2 := ⟨4 * 2 ^ n - 2, by have := Nat.one_le_two_pow (n := n); omega⟩
  have h := off (T + 1) (2 ^ n) (by omega)
  have g := card_filter_add_card_filter_not (s := B (T + 1)) fun p => state (T + 1) p.1 p.2
  have e : O (T + 1) (2 ^ n) = (B (T + 1)).filter fun p => ¬ state (T + 1) p.1 p.2 := filter_congr (by simp only [st, R]; grind)
  rw [← e, h] at g
  have g : (count (T + 1) : ℤ) + 8 * (2 ^ n) ^ 2 = (2 * T + 3) ^ 2 := by
    refine (mod_cast g : _ = ((B (T + 1)).card : ℤ)).trans ?_
    simp [B]
    grind
  rw [a, show 2 ^ (n + 2) - 1 = T + 1 by grind, show (4 : ℤ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul', pow_mul]; norm_num]
  zify at k
  linear_combination g - 2 * (2 * T + 2 + 8 * 2 ^ n) * k

lemma a0 : a 0 = 1 := by decide +kernel
lemma a1 : a 1 = 8 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a273145.main := by
  refine ⟨fun n h => ?_, fun n h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [A]
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [A]
    grind
  · set p := mk (fun n => (a n : ℤ))
    rw [show p * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) = p - X * (C 7 * p - X * (C 14 * p - X * (C 8 * p))) by simp only [map_ofNat]; ring, show 1 + X - X ^ 2 + 10 * X ^ 3 - 8 * X ^ 4 = 1 + X * (1 - X * (1 - X * (C 10 - X * C (8 : ℤ)))) by simp only [map_ofNat]; ring]
    ext n
    rcases n with _ | _ | _ | _ | _ | n <;> simp only [p, map_sub, map_add, coeff_zero_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_one, coeff_C, a0, A]
    all_goals grind [a1]
