import OMAReductions.R_mo_413935_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Use the Sylvester construction suggested in the reduction. Doubling a symmetric
sign matrix replaces the two output blocks by their sum and difference.
The resulting exact squared norm identity survives truncation as an inequality.
-/

open OMA.S_mo_413935
open Finset hiding val

private def doubleSigns {α : Type} (A : α → α → Bool) : α ⊕ α → α ⊕ α → Bool
  | .inl i, .inl j => A i j
  | .inl i, .inr j => A i j
  | .inr i, .inl j => A i j
  | .inr i, .inr j => !(A i j)

private def rowVal {α : Type} [Fintype α] (A : α → α → Bool) (x : α → ℝ)
    (i : α) : ℝ := ∑ j, (sgn (A i j) : ℝ) * x j

private theorem sylvester (n : ℕ) :
    ∃ (α : Type) (_ : Fintype α), Fintype.card α = 2 ^ n ∧
      ∃ A : α → α → Bool, (∀ i j, A i j = A j i) ∧
        ∀ x : α → ℝ, (∑ i, rowVal A x i ^ 2) = (2 : ℝ) ^ n * ∑ j, x j ^ 2 := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, by simp, fun _ _ => true, fun _ _ => rfl, ?_⟩
    intro x
    simp [rowVal, sgn]
  | succ n ih =>
    obtain ⟨α, inst, hc, A, hsym, hnorm⟩ := ih
    refine ⟨α ⊕ α, inferInstance, ?_, doubleSigns A, ?_, ?_⟩
    · rw [Fintype.card_sum, hc, pow_succ, mul_two]
    · rintro (i | i) (j | j) <;> simp only [doubleSigns, hsym i j]
    intro x
    let y := fun i : α => x (Sum.inl i)
    let z := fun i : α => x (Sum.inr i)
    have flip (b : Bool) : (sgn (!b) : ℝ) = -(sgn b : ℝ) := by
      cases b <;> norm_num [sgn]
    have hl (i : α) : rowVal (doubleSigns A) x (.inl i) = rowVal A y i + rowVal A z i := by
      unfold rowVal
      rw [Fintype.sum_sum_type]
      rfl
    have hr (i : α) : rowVal (doubleSigns A) x (.inr i) = rowVal A y i - rowVal A z i := by
      unfold rowVal
      rw [Fintype.sum_sum_type]
      simp only [doubleSigns, flip, neg_mul, sum_neg_distrib, sub_eq_add_neg, y, z]
    have hpar (i : α) : rowVal (doubleSigns A) x (.inl i) ^ 2 +
        rowVal (doubleSigns A) x (.inr i) ^ 2 =
        2 * (rowVal A y i ^ 2 + rowVal A z i ^ 2) := by
      rw [hl, hr]
      ring
    rw [Fintype.sum_sum_type, ← sum_add_distrib, Fintype.sum_sum_type (fun j => x j ^ 2)]
    simp_rw [hpar]
    rw [← mul_sum, sum_add_distrib, hnorm y, hnorm z, pow_succ]
    dsimp [y, z]
    ring

theorem OMA.solution : OMA.R_mo_413935_R1_H1_R1.H1 := by
  classical
  intro d
  by_cases hd : d = 0
  · subst d
    exact ⟨fun _ _ => true, fun _ _ => rfl, fun x => by simp⟩
  have hex : ∃ n : ℕ, d ≤ 2 ^ n := ⟨d, Nat.lt_two_pow_self.le⟩
  let n := Nat.find hex
  have hlo : d ≤ 2 ^ n := Nat.find_spec hex
  have hhi : 2 ^ n ≤ 2 * d := by
    cases hn : n with
    | zero => simp only [pow_zero]; omega
    | succ k =>
      have hm : ¬ d ≤ 2 ^ k := Nat.find_min hex (show k < n by omega)
      rw [pow_succ]
      omega
  obtain ⟨α, inst, hc, A, hs, hnorm⟩ := sylvester n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card α by rwa [Fintype.card_fin, hc])
  refine ⟨fun i j => A (e i) (e j), fun i j => hs _ _, ?_⟩
  intro x
  let y : α → ℝ := Function.extend e x (fun _ => 0)
  have he (j : Fin d) : y (e j) = x j := e.injective.extend_apply _ _ _
  have hz (i : α) (hi : i ∉ Set.range e) : y i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hlen : (∑ j, x j ^ 2) = ∑ j, y j ^ 2 :=
    Fintype.sum_of_injective e e.injective _ _ (fun i hi => by simp [hz i hi])
      (fun j => by rw [he])
  have hrow (i : Fin d) :
      (∑ j, (sgn (A (e i) (e j)) : ℝ) * x j) = rowVal A y (e i) := by
    unfold rowVal
    exact Fintype.sum_of_injective e e.injective _ _ (fun j hj => by simp [hz j hj])
      (fun j => by rw [he])
  simp_rw [hrow]
  calc
    _ = ∑ i ∈ univ.image e, rowVal A y i ^ 2 := (sum_image e.injective.injOn).symm
    _ ≤ ∑ i, rowVal A y i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = (2 : ℝ) ^ n * ∑ j, x j ^ 2 := by rw [hnorm, hlen]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by positivity)
