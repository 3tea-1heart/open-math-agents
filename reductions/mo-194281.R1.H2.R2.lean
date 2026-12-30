import OMAReductions.R_mo_194281_R1
import Mathlib

-- Reduction mo-194281.R1.H2.R2 of MathOverflow 194281
-- Credit: @TheBeems
-- Work first with boxes modulo finitely many coordinates. Actual boxes
-- are required in the final answer. Each eventual box is a countable
-- union of genuine boxes. Compare proofs/mo-194281.R1.H1.lean for
-- countable disjoint refinement on the whole space.

namespace OMA.R_mo_194281_R1_H2_R2
open OMA.S_mo_194281

theorem expandTail (U : ℕ → Set (WithTop ℕ)) (hU : ∀ i, IsBasic (U i)) :
    ∃ S : Set (Set (ℕ → WithTop ℕ)), S.Countable ∧
      (∀ A ∈ S, IsBasicBox A) ∧
      {y : ℕ → WithTop ℕ | ∃ N : ℕ, ∀ i, N ≤ i → y i ∈ U i} = ⋃₀ S := by
  have free : IsBasic (Set.univ : Set (WithTop ℕ)) := by
    refine Or.inr ⟨0, ?_⟩
    ext z
    constructor
    · intro _
      change ((0 : ℕ) : WithTop ℕ) ≤ z
      exact bot_le
    · intro _
      exact Set.mem_univ z
  let W (N i : ℕ) : Set (WithTop ℕ) := if N ≤ i then U i else Set.univ
  let B (N : ℕ) : Set (ℕ → WithTop ℕ) := Set.pi Set.univ (W N)
  refine ⟨Set.range B, Set.countable_range B, ?_, ?_⟩
  · rintro A ⟨N,rfl⟩
    refine ⟨W N, ?_, rfl⟩
    intro i
    by_cases hi : N ≤ i
    · simpa only [W, if_pos hi] using hU i
    · simpa only [W, if_neg hi] using free
  · ext y
    constructor
    · rintro ⟨N, hy⟩
      refine Set.mem_sUnion.mpr ⟨B N, ⟨N, rfl⟩, ?_⟩
      intro i _
      by_cases hi : N ≤ i
      · simpa only [W, if_pos hi] using hy i hi
      · simp [W, hi]
    · intro hy
      obtain ⟨A, ⟨N, rfl⟩, h⟩ := Set.mem_sUnion.mp hy
      refine ⟨N, ?_⟩
      intro i hi
      have hi' : y i ∈ W N i := h i (Set.mem_univ i)
      simpa only [W, if_pos hi] using hi'

-- At each prefix length choose a finite subcover of the prefix product
-- over a fixed tail. Intersect the resulting restrictions diagonally.
def H1 : Prop :=
  let tail (R : Set (ℕ → WithTop ℕ)) := ∃ U : ℕ → Set (WithTop ℕ),
    (∀ i, IsBasic (U i)) ∧ R = {y | ∃ N : ℕ, ∀ i, N ≤ i → y i ∈ U i}
  ∀ C : Set (Set (ℕ → WithTop ℕ)), (∀ B ∈ C, IsBasicBox B) → ⋃₀ C = Set.univ →
    ∀ x : ℕ → WithTop ℕ, ∃ R, tail R ∧ x ∈ R ∧
      ∃ F : Set (Set (ℕ → WithTop ℕ)), F.Countable ∧ F ⊆ C ∧ R ⊆ ⋃₀ F

-- The disjoint refinement question on the eventual-equality quotient.
def H2 : Prop :=
  let tail (R : Set (ℕ → WithTop ℕ)) := ∃ U : ℕ → Set (WithTop ℕ),
    (∀ i, IsBasic (U i)) ∧ R = {y | ∃ N : ℕ, ∀ i, N ≤ i → y i ∈ U i}
  ∀ A : Set (Set (ℕ → WithTop ℕ)), (∀ R ∈ A, tail R) → ⋃₀ A = Set.univ →
    ∃ T : Set (Set (ℕ → WithTop ℕ)), (∀ R ∈ T, tail R) ∧ ⋃₀ T = Set.univ ∧
      (∀ R ∈ T, ∃ S ∈ A, R ⊆ S) ∧
      ∀ R ∈ T, ∀ S ∈ T, R ≠ S → Disjoint R S

-- Relative countable problem. Enumerate intersections of boxes from
-- the two families and subtract finitely many predecessors at each step.
def H3 : Prop := ∀ S F : Set (Set (ℕ → WithTop ℕ)),
  S.Countable → F.Countable → (∀ B ∈ S, IsBasicBox B) → (∀ B ∈ F, IsBasicBox B) →
  ⋃₀ S ⊆ ⋃₀ F → ∃ D : Set (Set (ℕ → WithTop ℕ)),
    (∀ B ∈ D, IsBasicBox B) ∧ ⋃₀ D = ⋃₀ S ∧
    (∀ B ∈ D, ∃ B' ∈ F, B ⊆ B') ∧
    ∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B'

theorem main : H1 → H2 → H3 → OMA.R_mo_194281_R1.H2 := by
  intro shrink quotient relative C _ basic cover
  let tail (R : Set (ℕ → WithTop ℕ)) := ∃ U : ℕ → Set (WithTop ℕ),
    (∀ i, IsBasic (U i)) ∧ R = {y | ∃ N : ℕ, ∀ i, N ≤ i → y i ∈ U i}
  let A : Set (Set (ℕ → WithTop ℕ)) := {R | tail R ∧
    ∃ F : Set (Set (ℕ → WithTop ℕ)), F.Countable ∧ F ⊆ C ∧ R ⊆ ⋃₀ F}
  have full : ⋃₀ A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨R, ht, hx, hf⟩ := shrink C basic cover x
    exact Set.mem_sUnion.mpr ⟨R, ⟨ht,hf⟩, hx⟩
  obtain ⟨T, ht, allT, sub, sep⟩ := quotient A (fun _ h => h.1) full
  have refinePiece : ∀ R ∈ T, ∃ D : Set (Set (ℕ → WithTop ℕ)),
      (∀ B ∈ D, IsBasicBox B) ∧ ⋃₀ D = R ∧
      (∀ B ∈ D, ∃ B' ∈ C, B ⊆ B') ∧
      ∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B' := by
    intro R hR
    obtain ⟨U,hU,e⟩ := ht R hR
    obtain ⟨S,cs,bs,es⟩ := expandTail U hU
    have er : R = ⋃₀ S := e.trans es
    obtain ⟨V,hV,rv⟩ := sub R hR
    obtain ⟨F,cf,fc,vf⟩ := hV.2
    have sf : ⋃₀ S ⊆ ⋃₀ F := by rw [← er]; exact rv.trans vf
    obtain ⟨D,bd,ed,df,dd⟩ := relative S F cs cf bs (fun B hb => basic B (fc hb)) sf
    refine ⟨D,bd,ed.trans er.symm,?_,dd⟩
    intro B hb
    obtain ⟨J,hJ,bj⟩ := df B hb
    exact ⟨J,fc hJ,bj⟩
  choose D hd using refinePiece
  let G : Set (Set (ℕ → WithTop ℕ)) := {B | ∃ R, ∃ h : R ∈ T, B ∈ D R h}
  refine ⟨G,?_,?_,?_,?_⟩
  · rintro B ⟨R,h,hB⟩
    exact (hd R h).1 B hB
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃₀ T := by rw [allT]; exact Set.mem_univ x
    obtain ⟨R,h,hxR⟩ := Set.mem_sUnion.mp hx
    rw [← (hd R h).2.1] at hxR
    obtain ⟨B,hB,hxB⟩ := Set.mem_sUnion.mp hxR
    exact Set.mem_sUnion.mpr ⟨B,⟨R,h,hB⟩,hxB⟩
  · rintro B ⟨R,h,hB⟩
    exact (hd R h).2.2.1 B hB
  · rintro B ⟨R,h,hB⟩ J ⟨V,k,hJ⟩ ne
    by_cases eq : R = V
    · subst V
      exact (hd R h).2.2.2 B hB J hJ ne
    · apply Set.disjoint_left.mpr
      intro x xb xj
      have xr : x ∈ R := (hd R h).2.1 ▸ (Set.mem_sUnion.mpr ⟨B,hB,xb⟩ : x ∈ ⋃₀ D R h)
      have xv : x ∈ V := (hd V k).2.1 ▸ (Set.mem_sUnion.mpr ⟨J,hJ,xj⟩ : x ∈ ⋃₀ D V k)
      exact Set.disjoint_left.mp (sep R h V k eq) xr xv

end OMA.R_mo_194281_R1_H2_R2
