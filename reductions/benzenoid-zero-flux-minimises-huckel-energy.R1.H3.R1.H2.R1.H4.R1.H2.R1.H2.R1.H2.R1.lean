import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
/-!
# Physical compact six-cell geometry and energy
Credit: @nlhoahiep (problem), merged reduction authors, @yhay81
(earlier four-cell analytic/lattice framework), @damred (this proof).
Each literal hypothesis is a genuine original physical Hückel-energy
inequality; connected three-step growth and the actual lattice
symmetries prove the registered band from these complete finite cases.
-/

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop := ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
  (∀ u v, θ v u = -θ u v) →
  traceAbs (hamiltonian {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} θ) ≤ traceAbs (hamiltonian {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} fun _ _=>0)

def H2 : Prop := ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
  (∀ u v, θ v u = -θ u v) →
  traceAbs (hamiltonian {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)} θ) ≤ traceAbs (hamiltonian {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)} fun _ _=>0)

def H3 : Prop := (∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
  (∀ u v, θ v u = -θ u v) →
  traceAbs (hamiltonian {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)} θ) ≤ traceAbs (hamiltonian {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)} fun _ _=>0)) ∧
  (∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
  (∀ u v, θ v u = -θ u v) →
  traceAbs (hamiltonian {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)} θ) ≤ traceAbs (hamiltonian {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)} fun _ _=>0))

def H4 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 6 → (verts H).card = 23 →
    (∃ v : ℤ × ℤ × Bool, cellsOf v⊆H) →
    ∃ (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool)),
      (∀ u, cellsOf (fV u) = (cellsOf u).image fC) ∧
      (H.image fC = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} ∨
    H.image fC = {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)} ∨
    H.image fC = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)} ∨
    H.image fC = {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)})

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology
lemma traceAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : traceAbs B = traceAbs A := by
  unfold traceAbs
  rw [← h, Matrix.charpoly_reindex]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  letI instDecIsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
    unfold IsEdge; infer_instance
  have mem_corners_iff (c : ℤ × ℤ) (u : ℤ × ℤ × Bool) :
      u ∈ corners c ↔ c ∈ cellsOf u := by
    rcases c with ⟨a, b⟩; rcases u with ⟨x, y, s⟩
    cases s <;> simp [corners, cellsOf] <;> omega
  have traceAbs_perm_eq (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
      (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
      (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
      traceAbs (hamiltonian (H.image fC) (fun x y => θ (fV.symm x) (fV.symm y))) =
      traceAbs (hamiltonian H θ) := by
    have hmem : ∀ u, u ∈ verts H ↔ fV u ∈ verts (H.image fC) := by
      intro u
      simp only [verts, Finset.mem_biUnion, Finset.mem_image, mem_corners_iff]
      constructor
      · rintro ⟨c, hc, hcu⟩
        exact ⟨fC c, ⟨c, hc, rfl⟩, by rw [hcells u]; exact Finset.mem_image_of_mem fC hcu⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, hcu⟩
        rw [hcells u] at hcu
        rcases Finset.mem_image.mp hcu with ⟨c', hc', heq⟩
        exact ⟨c, hc, by rwa [fC.injective heq] at hc'⟩
    let e : verts H ≃ verts (H.image fC) := {
      toFun u := ⟨fV u.1, (hmem u.1).mp u.2⟩
      invFun v := ⟨fV.symm v.1, (hmem (fV.symm v.1)).mpr (by simp [v.2])⟩
      left_inv u := Subtype.ext (by simp)
      right_inv v := Subtype.ext (by simp)
    }
    have hedge : ∀ u v, IsEdge (H.image fC) (fV u) (fV v) ↔ IsEdge H u v := by
      intro u v
      have hinter : (cellsOf u).image fC ∩ (cellsOf v).image fC = (cellsOf u ∩ cellsOf v).image fC := by
        ext d; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, by rwa [fC.injective hab] at hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      simp only [IsEdge, fV.injective.ne_iff, hcells u, hcells v, hinter,
        Finset.card_image_of_injective _ fC.injective]
      constructor
      · rintro ⟨hne, hcard, d, hd, hH⟩
        rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
        rcases Finset.mem_image.mp hH with ⟨c', hc', heq⟩
        exact ⟨hne, hcard, c, hc, by rwa [fC.injective heq] at hc'⟩
      · rintro ⟨hne, hcard, c, hc, hH⟩
        exact ⟨hne, hcard, fC c, Finset.mem_image_of_mem fC hc, Finset.mem_image_of_mem fC hH⟩
    apply traceAbs_reindex_eq e
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, hamiltonian]
    have h1 : IsEdge (H.image fC) (fV u.1) (fV v.1) ↔ IsEdge H u.1 v.1 := hedge u.1 v.1
    by_cases he : IsEdge H u.1 v.1
    · simp [h1.mpr he, he]
    · simp [mt h1.mp he, he]
  have bound_of_perm (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
      (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
      (H : Finset (ℤ × ℤ))
      (hbound : ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ' v u = -θ' u v) →
        traceAbs (hamiltonian (H.image fC) θ') ≤ traceAbs (hamiltonian (H.image fC) fun _ _ => 0))
      (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
    rw [← traceAbs_perm_eq fC fV hcells H θ, ← traceAbs_perm_eq fC fV hcells H (fun _ _ => 0)]
    exact hbound (fun x y => θ (fV.symm x) (fV.symm y)) (fun x y => hskew _ _)
  intro h1 h2 h3 h4 H hb hcard hvcard ⟨v,w,_,hv,_⟩ _ θ hskew _
  obtain ⟨fC,fV,hcells,hm⟩  := h4 H hb hcard hvcard ⟨v,hv⟩
  apply bound_of_perm fC fV hcells H _ θ hskew
  rcases hm with hm | hm | hm | hm
  · rw [hm]
    exact h1
  · rw [hm]
    exact h2
  · rw [hm]
    exact h3.1
  · rw [hm]
    exact h3.2

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
