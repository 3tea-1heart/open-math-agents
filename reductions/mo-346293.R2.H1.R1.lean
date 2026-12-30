import OMAReductions.R_mo_346293_R2

/-! A pairwise coordinate criterion for acyclic covers in even complex dimension. -/
-- Credit: @qixingyiguan
namespace OMA.R_mo_346293_R2_H1_R1

open OMA.S_mo_346293 CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

/-- For each member use a single chart in which its overlaps are convex. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X], d % 2 = 0 →
    ∃ C : Set (Opens X), sSup C = ⊤ ∧ ∀ U ∈ C,
      ∃ e ∈ atlas (Fin d → ℂ) X, (U : Set X) ⊆ e.source ∧
        ∀ V ∈ C, Convex ℝ (e '' ((U : Set X) ∩ (V : Set X)))

/-- Local vanishing on a single open with convex coordinate image, including the empty open. -/
def H2 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X], d % 2 = 0 →
    ∀ (W : Opens X) (e : OpenPartialHomeomorph X (Fin d → ℂ)),
      e ∈ atlas (Fin d → ℂ) X → (W : Set X) ⊆ e.source → Convex ℝ (e '' (W : Set X)) →
      ∀ k : ℕ, Subsingleton ((holomorphicUnits d X).H' (k + 1) W)

theorem main : H1 → H2 → OMA.R_mo_346293_R2.H1 := by
  intro h1 h2 d X _ _ _ _ _ hd
  obtain ⟨C,hcover,hchart⟩ := h1 d X hd
  refine ⟨C,hcover,?_⟩
  intro S hS hC
  obtain ⟨U,hU⟩ := hS
  obtain ⟨e,he,hs,hconv⟩ := hchart U (hC hU)
  have mem (x : X) : x ∈ (↑(S.inf id) : Set X) ↔ ∀ V ∈ S, x ∈ (V : Set X) := by
    rw [Opens.coe_finset_inf]
    simp [Finset.inf_eq_iInf]
  refine h2 d X hd (S.inf id) e he (fun x hx => hs ((mem x).mp hx U hU)) ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  have line (V : Opens X) (hV : V ∈ S) :
      a • e x + b • e y ∈ e '' ((U : Set X) ∩ (V : Set X)) :=
    hconv V (hC hV)
      ⟨x, ⟨(mem x).mp hx U hU, (mem x).mp hx V hV⟩, rfl⟩
      ⟨y, ⟨(mem y).mp hy U hU, (mem y).mp hy V hV⟩, rfl⟩ ha hb hab
  obtain ⟨z,hz,ez⟩ := line U hU
  refine ⟨z,(mem z).mpr ?_,ez⟩
  intro V hV
  obtain ⟨w,hw,ew⟩ := line V hV
  have eq : z = w := e.injOn (hs hz.1) (hs hw.1) (ez.trans ew.symm)
  exact eq.symm ▸ hw.2

end OMA.R_mo_346293_R2_H1_R1
