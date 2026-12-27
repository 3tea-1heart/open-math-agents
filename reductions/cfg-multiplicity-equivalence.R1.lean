import OMAStatements.S_cfg_multiplicity_equivalence
import Mathlib

-- Reduction cfg-multiplicity-equivalence.R1
-- Credit: @TheBeems
-- Ordered derivation pairs for the SAME word are counted with multiplicity.
-- Index words by a finite prefix of codes, using [] for unused codes.

namespace OMA.R_cfg_multiplicity_equivalence_R1

open OMA.S_cfg_multiplicity_equivalence Finset

theorem collisions (k : ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ range k, (a i ^ 2 + b i ^ 2)) = 2 * (∑ i ∈ range k, a i * b i) ↔
      ∀ i < k, a i = b i := by
  constructor
  · intro h
    have hz : (∑ i ∈ range k, (a i - b i)^2) = 0 := by
      calc
        _ = ∑ i ∈ range k, ((a i ^ 2 + b i ^ 2) - 2 * (a i * b i)) := by
          apply sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [sum_sub_distrib, ← Finset.mul_sum, h, sub_self]
    intro i hi
    have hle := single_le_sum (f := fun j => (a j - b j)^2)
      (fun j _ => sq_nonneg _) (mem_range.mpr hi)
    rw [hz] at hle
    by_contra hne
    exact (not_lt_of_ge hle) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  · intro h
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi)]
    ring

def H1 : Prop :=
  ∃ test : (EncCFG × EncCFG) × ℕ → Bool, Computable test ∧
    ∀ G J : EncCFG, ValidCFG G → ValidCFG J → FiniteAmbiguity G → FiniteAmbiguity J →
      ∀ k : ℕ,
        let c := fun (A : EncCFG) (i : ℕ) =>
          ((leftmostDerivs A ((Encodable.decode (α := List ℕ) i).getD [])).ncard : ℤ)
        test ((G,J),k) = true ↔
          (∑ i ∈ range k, (c G i ^ 2 + c J i ^ 2)) = 2 * (∑ i ∈ range k, c G i * c J i)

def H2 : Prop :=
  ∃ bound : EncCFG × EncCFG → ℕ, Computable bound ∧
    ∀ G J : EncCFG, ValidCFG G → ValidCFG J → FiniteAmbiguity G → FiniteAmbiguity J →
      (∃ w, (leftmostDerivs G w).ncard ≠ (leftmostDerivs J w).ncard) →
      ∃ w : List ℕ, Encodable.encode w < bound (G,J) ∧
        (leftmostDerivs G w).ncard ≠ (leftmostDerivs J w).ncard

theorem main : H1 → H2 → type_of% @OMA.S_cfg_multiplicity_equivalence.main := by
  rintro ⟨test, ht, spec⟩ ⟨bound, hb, small⟩
  refine ⟨fun x => test (x, bound x), ht.comp (Computable.id.pair hb), ?_⟩
  intro G J hg hj fg fj
  let c := fun (A : EncCFG) (i : ℕ) =>
    ((leftmostDerivs A ((Encodable.decode (α := List ℕ) i).getD [])).ncard : ℤ)
  have eqv := (spec G J hg hj fg fj (bound (G,J))).trans
    (collisions (bound (G,J)) (c G) (c J))
  apply eqv.trans
  constructor
  · intro h w
    by_contra hn
    obtain ⟨v, hv, hne⟩ := small G J hg hj fg fj ⟨w, hn⟩
    have he := h (Encodable.encode v) hv
    apply hne
    simpa [c, Encodable.encodek] using he
  · intro h i _
    unfold c
    rw [h]

end OMA.R_cfg_multiplicity_equivalence_R1
