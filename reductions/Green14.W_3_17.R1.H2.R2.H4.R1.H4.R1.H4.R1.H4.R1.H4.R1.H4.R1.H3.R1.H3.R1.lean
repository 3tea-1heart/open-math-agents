import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-!
Split H3 by c 50 = true vs c 50 = false.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 5) (k : Nat), c 50 = true → k < 2 →
    (i.val = 4 → k = 0) →
    (c (128 + k) = false ∧ c (150 - k) = false ∧
      ∀ j : Nat, j < k → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i.val) = c (139 + i.val) ∧
      (∀ j : Nat, j < i.val → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i.val) = true → i.val < 2) ∧
      (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136) ∧
      (c (138 - i.val) = false → i.val = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) → c 278 = false →
    (∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : Nat), o + 257 ≤ 279 →
      ∃ a d : Nat, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : Nat, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : Nat), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) → False

def H2 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 5) (k : Nat), c 50 = false → k < 2 →
    (i.val = 4 → k = 0) →
    (c (128 + k) = false ∧ c (150 - k) = false ∧
      ∀ j : Nat, j < k → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i.val) = c (139 + i.val) ∧
      (∀ j : Nat, j < i.val → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i.val) = true → i.val < 2) ∧
      (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136) ∧
      (c (138 - i.val) = false → i.val = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) → c 278 = false →
    (∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : Nat), o + 257 ≤ 279 →
      ∃ a d : Nat, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : Nat, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : Nat), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 c i k
  by_cases h : c 50 = true
  · exact h1 c i k h
  · exact h2 c i k (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
