import OMAReductions.R_g_mms_universal_constant_R2_H2_R1_H1_R1
import Mathlib

namespace OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H1_R1
open OMA.R_g_mms_universal_constant_R2_H2_R1

-- 三个优先规则。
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
  (phaseTests w A U).choose 1 → (r = [0] ∨ r = [k-1,k] ∨ r = [2*k-2,2*k-1,2*k]) → X 0 → Y 0

-- 普通二元包。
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
  (phaseTests w A U).choose 1 → (∃ h, r = [0,h] ∧ (phaseTests w A U).choose 2) → X 0 → Y 0

theorem main : H1 → H2 → OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1.H1 := by
  intro hR hP n m e he hs w ho hw C dc A U i a r hi hne hm k L V l X Y ht hr
  rcases hr with h|h
  · exact hR n m e he hs w ho hw C A U i a r hi hne hm ht h
  · exact hP n m e he hs w ho hw C A U i a r hi hne hm ht h

end OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H1_R1
