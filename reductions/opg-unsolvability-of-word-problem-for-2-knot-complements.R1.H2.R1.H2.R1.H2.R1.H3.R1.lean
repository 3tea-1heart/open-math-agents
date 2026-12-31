import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
open scoped Manifold ContDiff

-- H1 constructs the local data from a homomorphism on the fundamental group.
def H1 : Prop :=
  ∀ (S : Set E4), IsOpen S → ∀ (x₀ : S) (G : Type) [Group G]
    (ρ : FundamentalGroup S x₀ →* G),
    ∃ (ι : Type) (U : ι → Set S) (i₀ : ι) (g : ι → ι → S → G),
      x₀ ∈ U i₀ ∧
      ((∀ i, IsOpen (U i)) ∧
       (∀ x : S, ∃ i, x ∈ U i) ∧
       (∀ i j x, x ∈ U i → x ∈ U j →
         ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ U i → y ∈ U j → g i j y = g i j x) ∧
       (∀ i x, x ∈ U i → g i i x = 1) ∧
       (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x)) ∧
      ∀ (γ : Path x₀ x₀),
        ∃ (m : ℕ) (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι),
          (t 0 = 0 ∧ t (Fin.last (m + 1)) = 1 ∧
           (∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) ∧
           (∀ k : Fin (m + 1), ∀ s : unitInterval, t k.castSucc ≤ s → s ≤ t k.succ →
             γ s ∈ U (α k))) ∧
          g i₀ (α 0) x₀ *
            ((List.finRange m).map (fun k : Fin m =>
              g (α k.castSucc) (α k.succ) (γ (t k.succ.castSucc)))).prod *
            g (α (Fin.last m)) i₀ x₀ =
            (ρ (FundamentalGroup.fromPath (Quotient.mk (Path.Homotopic.setoid x₀ x₀) γ)))⁻¹

-- H2 is the abstract group realization statement. A presentation theorem for the
-- ribbon construction supplies the two maps via a group isomorphism. H1 and main
-- supply all loop representatives, homotopies, open sets, and subdivision data.
def H2 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin (n + 1)) (c : Fin n → Fin (n + 1) × Bool),
    2 ≤ n →
    (∀ i, p i ≤ i.castSucc) →
    (∀ i, (c i).1 ≠ p i ∧ (c i).1 ≠ i.succ) →
    let R := Set.range (fun i : Fin n =>
      FreeGroup.of (p i) * FreeGroup.mk [c i] * (FreeGroup.mk [c i] * FreeGroup.of i.succ)⁻¹)
    ∃ (e : S2 → E4) (x₀ : ↥(Set.range e)ᶜ),
      IsSmoothEmbedding e ∧
      ∃ (f : PresentedGroup R →* FundamentalGroup (↥(Set.range e)ᶜ) x₀)
        (ρ : FundamentalGroup (↥(Set.range e)ᶜ) x₀ →* PresentedGroup R),
        Function.LeftInverse ρ f

theorem main : H1 → H2 → OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 n p c hn hp hc
  let R := Set.range (fun i : Fin n =>
    FreeGroup.of (p i) * FreeGroup.mk [c i] * (FreeGroup.mk [c i] * FreeGroup.of i.succ)⁻¹)
  obtain ⟨e, x₀, he, f, ρ, hρ⟩ := h2 n p c hn hp hc
  have hOpen : IsOpen (Set.range e)ᶜ :=
    (isCompact_range he.2.1.continuous).isClosed.isOpen_compl
  obtain ⟨ι, U, i₀, g, hbase, hcoc, hγ⟩ := h1 (Set.range e)ᶜ hOpen x₀ (PresentedGroup R) ρ
  have hrep (v : Fin (n+1)) : ∃ γ : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        f (PresentedGroup.of (rels := R) v) :=
    Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (f (PresentedGroup.of (rels := R) v)))
  choose ℓ hℓ using hrep
  refine ⟨e, x₀, he, ℓ, ?_, ι, U, i₀, g, hbase, hcoc, fun v => ?_⟩
  · intro i
    let L (v : Fin (n + 1)) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ v))
    change L (p i) * (if (c i).2 then L (c i).1 else (L (c i).1)⁻¹) =
      (if (c i).2 then L (c i).1 else (L (c i).1)⁻¹) * L i.succ
    simp only [L, hℓ]
    have hsingle : PresentedGroup.mk R (FreeGroup.mk [c i]) =
        if (c i).2 then PresentedGroup.of (c i).1 else (PresentedGroup.of (c i).1)⁻¹ := by
      rw [FreeGroup.lift_unique (PresentedGroup.mk R) (f := PresentedGroup.of) (fun _ => rfl),
        FreeGroup.lift_mk]
      rcases c i with ⟨v, flag⟩
      cases flag <;> simp
    have hrelation := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := R) (Set.mem_range_self (f := fun j : Fin n =>
        FreeGroup.of (p j) * FreeGroup.mk [c j] *
          (FreeGroup.mk [c j] * FreeGroup.of j.succ)⁻¹) i)
    have hf : f (PresentedGroup.mk R (FreeGroup.mk [c i])) =
        if (c i).2 then f (PresentedGroup.of (c i).1) else (f (PresentedGroup.of (c i).1))⁻¹ := by
      rw [hsingle]
      cases (c i).2 <;> simp
    have h := congrArg f hrelation
    simp only [map_mul] at h
    change f (PresentedGroup.of (p i)) * f (PresentedGroup.mk R (FreeGroup.mk [c i])) =
      f (PresentedGroup.mk R (FreeGroup.mk [c i])) * f (PresentedGroup.of i.succ) at h
    simpa only [hf] using h
  · obtain ⟨m, t, α, hcover, hprod⟩ := hγ (ℓ v)
    refine ⟨m, t, α, hcover, ?_⟩
    rw [hprod]
    change (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ v))))⁻¹ = _
    rw [hℓ v, hρ]

end OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1
