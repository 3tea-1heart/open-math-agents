import OMAReductions.R_g_mms_universal_constant_R2_H2_R1_H1_R1
import Mathlib

namespace OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H2_R1
open OMA.R_g_mms_universal_constant_R2_H2_R1

-- 可分情形，最大值至多 1/3。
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
  (∃ s t, r = [0,s,t]) → (realizable eps C k (w i) U).choose (fun p => (p 2 k 0 ∨ (∃ γ, p 3 k γ) ∨ p 6 k 0) ∧ p 22 k 0) → Y 0 ∨ X 2

-- 可分情形，最大值大于 1/3。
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
  (∃ s t, r = [0,s,t]) → (realizable eps C k (w i) U).choose (fun p => (p 2 k 0 ∨ (∃ γ, p 3 k γ) ∨ p 6 k 0) ∧ ¬p 22 k 0) → Y 0 ∨ X 2

-- 临界情形，最大值至多 1/3。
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
  (∃ s t, r = [0,s,t]) → (realizable eps C k (w i) U).choose (fun p => (∃ γ, p 4 k γ) ∧ p 22 k 0) → Y 0 ∨ X 2

-- 临界情形，最大值大于 1/3。
def H4 : Prop :=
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
  (∃ s t, r = [0,s,t]) → (realizable eps C k (w i) U).choose (fun p => (∃ γ, p 4 k γ) ∧ ¬p 22 k 0) → Y 0 ∨ X 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n m e he hs w ho hw C dc A U i a r hi hne hm k L V l X Y ht hr
  rw [(realizable _ _ _ _ _).choose_spec] at hr
  obtain ⟨Id,o,v,B,D,z,f,d,h0,hc,hv,h⟩ := hr
  let P := (physicalClasses e v B D z f d).choose
  rcases h with h|h
  · by_cases hl : P 22 k 0
    · apply h1 n m e he hs w ho hw C A U i a r hi hne hm ht
      rw [(realizable _ _ _ _ _).choose_spec]
      exact ⟨Id,o,v,B,D,z,f,d,h0,hc,hv,h,hl⟩
    · apply h2 n m e he hs w ho hw C A U i a r hi hne hm ht
      rw [(realizable _ _ _ _ _).choose_spec]
      exact ⟨Id,o,v,B,D,z,f,d,h0,hc,hv,h,hl⟩
  · by_cases hl : P 22 k 0
    · apply h3 n m e he hs w ho hw C A U i a r hi hne hm ht
      rw [(realizable _ _ _ _ _).choose_spec]
      exact ⟨Id,o,v,B,D,z,f,d,h0,hc,hv,h,hl⟩
    · apply h4 n m e he hs w ho hw C A U i a r hi hne hm ht
      rw [(realizable _ _ _ _ _).choose_spec]
      exact ⟨Id,o,v,B,D,z,f,d,h0,hc,hv,h,hl⟩

end OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1_H2_R1
