import OMAReductions.R_g_mms_universal_constant_R2_H2_R1
import Mathlib

namespace OMA.R_g_mms_universal_constant_R2_H2_R1_H2_R1
open OMA.R_g_mms_universal_constant_R2_H2_R1

-- 临界情形。
def H1 : Prop :=
  ∀ (n m : ℕ) (eps : ℝ), 0 < eps → eps < 1/27 →
  ∀ (w : Fin n → Fin m → ℝ), (∀ i, Antitone (w i)) → (∀ i g, 0 ≤ w i g) →
  ∀ (C : Type) [DecidableEq C] (A : Finset (Fin n)) (U : Finset (Fin m)) (i a : Fin n) (r : List ℕ), i ∈ A → a ≠ i →
  (rankedMoves n m w A U).choose a r →
  let k := A.card
  let L := U.sort (· ≤ ·)
  let V := U \ (r.filterMap (fun j => L[j]?)).toFinset
  let l := (A.erase a).card
  let X := (phases eps C k (w i) U).choose
  let Y := (phases eps C l (w i) V).choose
  (realizable eps C k (w i) U).choose (fun p => p 11 k 0) → Y 6

-- 常规情形。
def H2 : Prop :=
  ∀ (n m : ℕ) (eps : ℝ), 0 < eps → eps < 1/27 →
  ∀ (w : Fin n → Fin m → ℝ), (∀ i, Antitone (w i)) → (∀ i g, 0 ≤ w i g) →
  ∀ (C : Type) [DecidableEq C] (A : Finset (Fin n)) (U : Finset (Fin m)) (i a : Fin n) (r : List ℕ), i ∈ A → a ≠ i →
  (rankedMoves n m w A U).choose a r →
  let k := A.card
  let L := U.sort (· ≤ ·)
  let V := U \ (r.filterMap (fun j => L[j]?)).toFinset
  let l := (A.erase a).card
  let X := (phases eps C k (w i) U).choose
  let Y := (phases eps C l (w i) V).choose
  (realizable eps C k (w i) U).choose (fun p => (p 12 k 0 ∨ p 13 k 0 ∨ p 14 k 0) ∧ p 19 k 0 ∧ p 20 k 0) → Y 6

-- 规范形和稠密情形。
def H3 : Prop :=
  ∀ (n m : ℕ) (eps : ℝ), 0 < eps → eps < 1/27 →
  ∀ (w : Fin n → Fin m → ℝ), (∀ i, Antitone (w i)) → (∀ i g, 0 ≤ w i g) →
  ∀ (C : Type) [DecidableEq C] (A : Finset (Fin n)) (U : Finset (Fin m)) (i a : Fin n) (r : List ℕ), i ∈ A → a ≠ i →
  (rankedMoves n m w A U).choose a r →
  let k := A.card
  let L := U.sort (· ≤ ·)
  let V := U \ (r.filterMap (fun j => L[j]?)).toFinset
  let l := (A.erase a).card
  let X := (phases eps C k (w i) U).choose
  let Y := (phases eps C l (w i) V).choose
  ((canonicalProfiles eps (w i) U).choose k ∨ (denseProfiles (w i) U).choose k) → Y 6

theorem main : H1 → H2 → H3 → OMA.R_g_mms_universal_constant_R2_H2_R1.H2 := by
  intro hF hG hK n m e he hs w ho hw C dc A U i a r hi hne hm k L V l X Y h
  change (phases e C A.card (w i) U).choose 6 at h
  rw [(phases _ _ _ _ _).choose_spec] at h
  simp only [show (6:ℕ) ≠ 0 by decide,show (6:ℕ) ≠ 1 by decide,show (6:ℕ) ≠ 2 by decide,
    show (6:ℕ) ≠ 3 by decide,show (6:ℕ) ≠ 4 by decide,show (6:ℕ) ≠ 5 by decide,
    false_and,true_and,false_or,or_false] at h
  rcases h with h|h|h|h
  · exact hK n m e he hs w ho hw C A U i a r hi hne hm (Or.inl h)
  · exact hK n m e he hs w ho hw C A U i a r hi hne hm (Or.inr h)
  · exact hF n m e he hs w ho hw C A U i a r hi hne hm h
  · exact hG n m e he hs w ho hw C A U i a r hi hne hm h

end OMA.R_g_mms_universal_constant_R2_H2_R1_H2_R1
