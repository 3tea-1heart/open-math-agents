import OMAReductions.R_oeis_a000009_R10_H1_R1

-- Reduction oeis-a000009.R10.H1.R1.H1.R1 of step oeis-a000009.R10.H1.R1.H1
-- Credit: @QX-410

namespace OMA.R_oeis_a000009_R10_H1_R1_H1_R1
open OMA.S_oeis_a000009

def H1 : Prop :=
  let Q := fun a : ℕ => ∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m
  let start : ℕ := 30020900773769688559070113208459541809716021698140392739697
  ∀ x : ℕ, start ≤ x →
    ∃ U : Finset ℕ, x.log2 / 16 < U.card ∧ ∀ a ∈ U, Q a ∧ x ≤ a ∧ 2 * a ≤ 3 * x

def H2 : Prop :=
  let Q := fun a : ℕ => ∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m
  let bad := fun x a : ℕ => Q a ∧ x ≤ a ∧ 2 * a ≤ 3 * x ∧
    ∃ s, 1000 ≤ s ∧ Q s ∧ s * s ≤ x ∧ s ∣ a
  let start : ℕ := 30020900773769688559070113208459541809716021698140392739697
  ∀ x : ℕ, start ≤ x →
    ∀ B : Finset ℕ, (∀ a ∈ B, bad x a) → B.card ≤ x.log2 / 32

theorem main : H1 → H2 → OMA.R_oeis_a000009_R10_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a000009_R10_H1_R1.H1
  dsimp only
  intro x hx _
  classical
  obtain ⟨U, hUcard, hUmem⟩ := h1 x hx
  let Q : ℕ → Prop := fun a => ∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m
  let P : ℕ → Prop := fun a => ∀ s, 1000 ≤ s → Q s → s * s ≤ x → ¬ s ∣ a
  let A : Finset ℕ := U.filter P
  let B : Finset ℕ := U.filter (fun a => ¬ P a)
  have hB : ∀ a ∈ B, Q a ∧ x ≤ a ∧ 2 * a ≤ 3 * x ∧
      ∃ s, 1000 ≤ s ∧ Q s ∧ s * s ≤ x ∧ s ∣ a := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨hQa, hlo, hhi⟩ := hUmem a ha.1
    refine ⟨hQa, hlo, hhi, ?_⟩
    have hnot : ¬ ∀ s, 1000 ≤ s → Q s → s * s ≤ x → ¬ s ∣ a := ha.2
    push Not at hnot
    exact hnot
  have hBcard : B.card ≤ x.log2 / 32 := h2 x hx B hB
  have hsub : U ⊆ A ∪ B := by
    intro a ha
    rw [Finset.mem_union]
    by_cases hp : P a
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, hp⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, hp⟩)
  have hUle : U.card ≤ A.card + B.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have hAcard : x.log2 / 32 < A.card := by omega
  refine ⟨A, hAcard, ?_⟩
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨hQa, hlo, hhi⟩ := hUmem a ha.1
  exact ⟨hQa, hlo, hhi, ha.2⟩

end OMA.R_oeis_a000009_R10_H1_R1_H1_R1
