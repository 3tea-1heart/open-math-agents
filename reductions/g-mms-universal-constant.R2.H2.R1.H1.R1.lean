import OMAReductions.R_g_mms_universal_constant_R2_H2_R1
import Mathlib

namespace OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1
open OMA.R_g_mms_universal_constant_R2_H2_R1

-- 处理优先规则和普通二元包。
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
  (phaseTests w A U).choose 1 → ((r = [0] ∨ r = [k-1,k] ∨ r = [2*k-2,2*k-1,2*k]) ∨ (∃ h, r = [0,h] ∧ (phaseTests w A U).choose 2)) → X 0 → Y 0

-- 处理三元包的临界和可分情形。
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
  (∃ s t, r = [0,s,t]) → (realizable eps C k (w i) U).choose (fun p => ((p 2 k 0 ∨ (∃ γ, p 3 k γ) ∨ p 6 k 0) ∨ (∃ γ, p 4 k γ))) → Y 0 ∨ X 2

-- 结合规范形、稠密情形与其余三元包。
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
  ((phaseTests w A U).choose 1 → ((r = [0] ∨ r = [k-1,k] ∨ r = [2*k-2,2*k-1,2*k]) ∨ (∃ h, r = [0,h] ∧ (phaseTests w A U).choose 2)) → X 0 → Y 0) →
  ((∃ s t, r = [0,s,t]) → (realizable eps C k (w i) U).choose (fun p => ((p 2 k 0 ∨ (∃ γ, p 3 k γ) ∨ p 6 k 0) ∨ (∃ γ, p 4 k γ))) → Y 0 ∨ X 2) → (phaseTests w A U).choose 0 → (phaseTests w A U).choose 1 → X 5 → Y 5

theorem main : H1 → H2 → H3 → OMA.R_g_mms_universal_constant_R2_H2_R1.H1 := by
  intro hS hT useBoth n m e he hs w ho hw C dc A U i a r hi hne hm k L V l X Y
  exact useBoth n m e he hs w ho hw C A U i a r hi hne hm (hS n m e he hs w ho hw C A U i a r hi hne hm) (hT n m e he hs w ho hw C A U i a r hi hne hm)

end OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1
