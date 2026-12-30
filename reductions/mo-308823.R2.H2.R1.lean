import OMAReductions.R_mo_308823_R2

-- Reduction mo-308823.R2.H2.R1
-- Credit: @qixingyiguan
-- Uses the eventual-box diagonal lemma from @SirMacke's mo-308823.R2.

namespace OMA.R_mo_308823_R2_H2_R1
open Set

/-- Allow countably many finite layers. No layer must cover the space
by itself and there is no bound on how many layers meet a point. -/
def H1 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|) →
  ∀ A : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (A y).Nonempty ∧ (A y).Countable) →
    (∀ y, ∃ V : ℕ → Set ℝ,
      (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → A y ⊆ A z) →
    ∃ P : ℕ → (ℕ → ℝ) → Set (ℕ → ℝ),
      (∀ n y, (P n y).Finite ∧ P n y ⊆ A y) ∧ (∀ y, ∃ n, (P n y).Nonempty) ∧
      ∀ n y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → P n y ⊆ P n z

/-- A scalar insertion problem with no labels. Majorize an upper
semicontinuous natural-valued function by a lower semicontinuous one. -/
def H2 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|) →
  ∀ f : (ℕ → ℝ) → ℕ,
    (∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f y) →
    ∃ g : (ℕ → ℝ) → ℕ, (∀ y, f y ≤ g y) ∧
      ∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → g y ≤ g z

theorem main : H1 → H2 → OMA.R_mo_308823_R2.H2 := by
  classical
  intro layers insertBound hsc hsm hch A ha hp
  obtain ⟨P, hP, cover, persist⟩ := layers hsc hsm hch A ha hp
  let f (y) := Nat.find (cover y)
  have first (y) : (P (f y) y).Nonempty := Nat.find_spec (cover y)
  have upper (y) : ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f y := by
    obtain ⟨V, hv, hs⟩ := persist (f y) y
    exact ⟨V, hv, fun z hz => Nat.find_min' (cover z) ((first y).mono (hs z hz))⟩
  obtain ⟨g, bound, lower⟩ := insertBound hsc hsm hch f upper
  let B (y) := ⋃ n ∈ Iic (g y), P n y
  refine ⟨B, fun y => ?_, fun y => ?_⟩
  · refine ⟨?_, (finite_Iic (g y)).biUnion (t := fun n => P n y)
      (fun n _ => (hP n y).1), ?_⟩
    · obtain ⟨a, ha'⟩ := first y
      exact ⟨a, mem_iUnion₂.mpr ⟨f y, bound y, ha'⟩⟩
    · intro a h
      obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp h
      exact (hP n y).2 hn
  · choose V hv hs using fun n => persist n y
    obtain ⟨W, hw, sub⟩ := OMA.R_mo_308823_R2.diag y V hv
    obtain ⟨U, hu, step⟩ := lower y
    refine ⟨fun i => W i ∩ U i, fun i => ⟨(hw i).1.inter (hu i).1,
      (hw i).2, (hu i).2⟩, ?_⟩
    rintro z ⟨N, hz⟩ a h
    obtain ⟨n, hn, hna⟩ := mem_iUnion₂.mp h
    have hle := step z ⟨N, fun i hi => (hz i hi).2⟩
    refine mem_iUnion₂.mpr ⟨n, (mem_Iic.mp hn).trans hle, hs n z ?_ hna⟩
    exact ⟨max N n, fun i hi => sub i n ((le_max_right _ _).trans hi)
      (hz i ((le_max_left _ _).trans hi)).1⟩

end OMA.R_mo_308823_R2_H2_R1
