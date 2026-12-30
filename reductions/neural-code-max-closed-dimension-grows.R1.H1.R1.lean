import OMAReductions.R_neural_code_max_closed_dimension_grows_R1

-- Credit: @qixingyiguan
/-!
Choose one point of each atom, including an exterior point. Pull the realization
back to their affine hull. This proves the strict word-count bound and forces
every transversal of a minimum-dimensional realization to span. Only dense
codes with this spanning property remain, with or without a common point.
-/
open OMA.S_neural_code_max_closed_dimension_grows
open Module
namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (C : Set (Finset (Fin n))) (hc : ∅ ∈ C),
    max n ((n - 1).choose ((n - 1) / 2)) < Nat.card C →
    Finset.univ ∈ C →
    ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) →
    (∀ p : C → EuclideanSpace ℝ (Fin d), (∀ σ : C, ∀ i, p σ ∈ U i ↔ i ∈ σ.val) →
      Submodule.span ℝ (Set.range (fun σ : C => p σ - p ⟨∅,hc⟩)) = ⊤) →
    ∃ k < max n ((n - 1).choose ((n - 1) / 2)), RealizableIn C k

def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (C : Set (Finset (Fin n))) (hc : ∅ ∈ C),
    max n ((n - 1).choose ((n - 1) / 2)) < Nat.card C →
    Finset.univ ∉ C →
    ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) →
    (∀ p : C → EuclideanSpace ℝ (Fin d), (∀ σ : C, ∀ i, p σ ∈ U i ↔ i ∈ σ.val) →
      Submodule.span ℝ (Set.range (fun σ : C => p σ - p ⟨∅,hc⟩)) = ⊤) →
    ∃ k < max n ((n - 1).choose ((n - 1) / 2)), RealizableIn C k

lemma slice {n d : ℕ} {C : Set (Finset (Fin n))}
    {U : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hu : Codes C U)
    (hg : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (p : C → EuclideanSpace ℝ (Fin d)) (hp : ∀ σ : C, ∀ i, p σ ∈ U i ↔ i ∈ σ.val)
    (o : C) :
    RealizableIn C (finrank ℝ (Submodule.span ℝ (Set.range fun σ => p σ - p o))) := by
  let W := Submodule.span ℝ (Set.range fun σ => p σ - p o)
  let e : EuclideanSpace ℝ (Fin (finrank ℝ W)) ≃ₗ[ℝ] W :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])
  let L := W.subtype.comp e.toLinearMap
  let f := fun x => L x + p o
  have cont : Continuous f := L.continuous_of_finiteDimensional.add continuous_const
  refine ⟨fun i => f ⁻¹' U i, ?_, fun i => ⟨(hg i).1.preimage cont,
    ((hg i).2.translate_preimage_left (p o)).linear_preimage L⟩⟩
  intro σ
  constructor
  · intro hσ
    let w : W := ⟨p ⟨σ,hσ⟩ - p o, Submodule.subset_span ⟨⟨σ,hσ⟩,rfl⟩⟩
    have hw : f (e.symm w) = p ⟨σ,hσ⟩ := by
      change (e (e.symm w) : W).val + p o = _
      rw [e.apply_symm_apply]
      exact sub_add_cancel _ _
    refine ⟨e.symm w, fun i => ?_⟩
    change f (e.symm w) ∈ U i ↔ i ∈ σ
    rw [hw]
    exact hp ⟨σ,hσ⟩ i
  · rintro ⟨x,hx⟩
    exact (hu σ).mpr ⟨f x,hx⟩

theorem main : H1 → H2 → OMA.R_neural_code_max_closed_dimension_grows_R1.H1 := by
  classical
  intro full missing n hn C hc d hd
  obtain ⟨U,hu,hg⟩ := hd.1
  let o : C := ⟨∅,hc⟩
  have covers (p : C → EuclideanSpace ℝ (Fin d))
      (hp : ∀ σ : C, ∀ i, p σ ∈ U i ↔ i ∈ σ.val) :
      Submodule.span ℝ (Set.range fun σ => p σ - p o) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [finrank_euclideanSpace_fin]
    exact hd.2 (slice hu hg p hp o)
  have small : d < Nat.card C := by
    choose p hp using fun σ : C => (hu σ.val).mp σ.property
    let v := fun σ : C => p σ - p o
    have top : Submodule.span ℝ (Set.range v) = ⊤ := covers p hp
    rw [Nat.card_eq_fintype_card]
    by_contra! hle
    have ind : LinearIndependent ℝ v := by
      apply linearIndependent_iff_card_le_finrank_span.mpr
      change Fintype.card C ≤ finrank ℝ (Submodule.span ℝ (Set.range v))
      rw [top, finrank_top, finrank_euclideanSpace_fin]
      exact hle
    exact ind.ne_zero o (sub_self _)
  rcases le_or_gt (Nat.card C) (max n ((n - 1).choose ((n - 1) / 2))) with sparse | dense
  · exact small.trans_le sparse
  by_cases h : Finset.univ ∈ C
  · obtain ⟨k,hk,hr⟩ := full n hn C hc dense h d U hu hg covers
    exact lt_of_le_of_lt (hd.2 hr) hk
  · obtain ⟨k,hk,hr⟩ := missing n hn C hc dense h d U hu hg covers
    exact lt_of_le_of_lt (hd.2 hr) hk

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1
