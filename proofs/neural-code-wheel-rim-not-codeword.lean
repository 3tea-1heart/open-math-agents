import OMAStatements.S_neural_code_wheel_rim_not_codeword
import Mathlib

namespace OMA.NEURALCODEWHEELRIMNOTCODEWORD

open OMA.S_neural_code_wheel_rim_not_codeword

open OMA.S_neural_code_wheel_rim_not_codeword

def C6 : Set (Finset (Fin 6)) := {s | s = ∅ ∨ s = {5} ∨ s = {0, 1, 2} ∨ s = {0, 3, 5} ∨ s = {0, 4, 5}}

theorem c6_empty : (∅ : Finset (Fin 6)) ∈ C6 := Or.inl rfl

theorem c6_rim : ({5} : Finset (Fin 6)) ∈ C6 := Or.inr (Or.inl rfl)

theorem word_in {d : ℕ} {U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))} (hU : Realizes C6 U)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ σ : Finset (Fin 6), σ ∈ C6 ∧ ∀ i, x ∈ U i ↔ i ∈ σ := by
  classical
  have key : ∀ i, x ∈ U i ↔ i ∈ Finset.univ.filter (fun i => x ∈ U i) := by
    intro i
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ i, h⟩, fun h => h.2⟩
  exact ⟨Finset.univ.filter (fun i => x ∈ U i), (hU.2 _).2 ⟨x, key⟩, key⟩

theorem facts {d : ℕ} {U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))} (hU : Realizes C6 U)
    (x : EuclideanSpace ℝ (Fin d)) :
    (x ∈ U 0 → x ∈ U 1 → x ∈ U 2) ∧ (x ∈ U 0 → x ∈ U 2 → x ∈ U 1) ∧ (x ∈ U 1 → x ∈ U 2 → x ∈ U 0) ∧
    (x ∈ U 0 → x ∈ U 1 → x ∈ U 2 → x ∈ U 5 → False) ∧
    (x ∈ U 0 → x ∈ U 5 → x ∈ U 3 ∨ x ∈ U 4) ∧ (x ∈ U 3 → x ∈ U 4 → False) := by
  obtain ⟨σ, hσ, hx⟩ := word_in hU x
  have hσ' : σ = ∅ ∨ σ = {5} ∨ σ = {0, 1, 2} ∨ σ = {0, 3, 5} ∨ σ = {0, 4, 5} := hσ
  simp only [hx]
  rcases hσ' with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem reg_single {d : ℕ} (U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))) (i : Fin 6) : region U {i} = U i := by
  ext x
  constructor
  · intro h
    have h' : ∀ j ∈ ({i} : Finset (Fin 6)), x ∈ U j := h
    exact h' i (Finset.mem_singleton_self i)
  · intro h
    have h' : ∀ j ∈ ({i} : Finset (Fin 6)), x ∈ U j := by
      intro j hj
      rw [Finset.mem_singleton] at hj
      rw [hj]
      exact h
    exact h'

theorem wheel : IsWheel C6 {0} {1} {2} {5} := by
  unfold IsWheel
  intro d U hU
  unfold IsWheelOf
  rw [reg_single U 0, reg_single U 1, reg_single U 2, reg_single U 5]
  have F := facts hU
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext x
    exact ⟨fun h => ⟨h, (F x).1 h.1 h.2⟩, fun h => h.1⟩
  · ext x
    exact ⟨fun h => ⟨⟨h.1, (F x).2.1 h.1 h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · ext x
    exact ⟨fun h => ⟨⟨(F x).2.2.1 h.1 h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  · obtain ⟨x, hx⟩ := (hU.2 {0, 1, 2}).1 (Or.inr (Or.inr (Or.inl rfl)))
    exact ⟨x, ⟨(hx 0).2 (by decide), (hx 1).2 (by decide)⟩, (hx 2).2 (by decide)⟩
  · ext x
    constructor
    · intro h
      exact ((F x).2.2.2.1 h.1.1.1 h.1.1.2 h.1.2 h.2).elim
    · intro h
      exact False.elim h
  · intro _ hc _ _
    exfalso
    have hpre : IsPreconnected (U 0 ∩ U 5) := hc.isPreconnected
    obtain ⟨y, hy⟩ := (hU.2 {0, 3, 5}).1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨z, hz⟩ := (hU.2 {0, 4, 5}).1 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hsub : U 0 ∩ U 5 ⊆ U 3 ∪ U 4 := fun x hx => (F x).2.2.2.2.1 hx.1 hx.2
    have h3 : ((U 0 ∩ U 5) ∩ U 3).Nonempty :=
      ⟨y, ⟨(hy 0).2 (by decide), (hy 5).2 (by decide)⟩, (hy 3).2 (by decide)⟩
    have h4 : ((U 0 ∩ U 5) ∩ U 4).Nonempty :=
      ⟨z, ⟨(hz 0).2 (by decide), (hz 5).2 (by decide)⟩, (hz 4).2 (by decide)⟩
    obtain ⟨w, _, hw3, hw4⟩ := hpre (U 3) (U 4) (hU.1 3) (hU.1 4) hsub h3 h4
    exact (F w).2.2.2.2.2 hw3 hw4

theorem main' : ¬ (
    ∀ (n : ℕ) (C : Set (Finset (Fin n))) (_h0 : ∅ ∈ C) (a b c t : Finset (Fin n)),
    IsWheel C a b c t → t ∉ C
   ) := by
  intro hmain
  exact hmain 6 C6 c6_empty {0} {1} {2} {5} wheel c6_rim

end OMA.NEURALCODEWHEELRIMNOTCODEWORD

theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_wheel_rim_not_codeword.main) := by
  exact OMA.NEURALCODEWHEELRIMNOTCODEWORD.main'
