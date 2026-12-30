import OMAReductions.R_opg_unit_vector_flows_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_opg_unit_vector_flows_R1_H2_R1

open Classical OMA.S_opg_unit_vector_flows

def H1 : Prop :=
  ∀ (m n : ℕ), m ≤ 300 → 2 ≤ m → 2 ≤ n →
    ∀ (src tgt : Fin n → Fin m),
      (∀ e : Fin n, src e ≠ tgt e) →
      Bridgeless src tgt →
      (∃ v : Fin m,
        Odd ((Finset.univ.filter (fun e => tgt e = v)).card +
          (Finset.univ.filter (fun e => src e = v)).card)) →
      ∃ φ : Fin n → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
        ∀ v : Fin m, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e

def H2 : Prop :=
  ∀ (m n : ℕ), 300 < m → 2 ≤ m → 2 ≤ n →
    ∀ (src tgt : Fin n → Fin m),
      (∀ e : Fin n, src e ≠ tgt e) →
      Bridgeless src tgt →
      (∃ v : Fin m,
        Odd ((Finset.univ.filter (fun e => tgt e = v)).card +
          (Finset.univ.filter (fun e => src e = v)).card)) →
      ∃ φ : Fin n → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
        ∀ v : Fin m, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e

theorem main : H1 → H2 → OMA.R_opg_unit_vector_flows_R1.H2 := by
  intro h1 h2 m n
  by_cases h : m ≤ 300
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_opg_unit_vector_flows_R1_H2_R1
