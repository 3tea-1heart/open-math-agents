import OMAStatements.S_arxiv_2505_21222
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Reduce arxiv-2505.21222 by discharging n ≤ 1, lowering to Type, and splitting solvability

Unconditionally discharges `n = 0` and `n = 1` (by finiteness of the lattice of subgroups of a
finite group), lowers any finite group `G` across universes via a finite equivalence to `Fin m : Type`,
and splits `n ≥ 2` into solvable (`H1`) and non-solvable (`H2`) finite groups.
-/

namespace OMA.R_arxiv_2505_21222_R2

open OMA.S_arxiv_2505_21222

/-- Simultaneous minimal Sylow intersections for `n ≥ 2` distinct primes in finite solvable groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin n → ℕ),
      Function.Injective p → (∀ i, (p i).Prime) →
      ∀ P : (i : Fin n) → Sylow (p i) G,
        ∃ x : G, ∀ (i : Fin n) (g : G),
          ¬ conjugateIntersection (P i).toSubgroup g < conjugateIntersection (P i).toSubgroup x

/-- Simultaneous minimal Sylow intersections for `n ≥ 2` distinct primes in finite non-solvable groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin n → ℕ),
      Function.Injective p → (∀ i, (p i).Prime) →
      ∀ P : (i : Fin n) → Sylow (p i) G,
        ∃ x : G, ∀ (i : Fin n) (g : G),
          ¬ conjugateIntersection (P i).toSubgroup g < conjugateIntersection (P i).toSubgroup x

private lemma map_conjugateIntersection {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (K : Subgroup G) (g : G) :
    (conjugateIntersection K g).map e.toMonoidHom =
      conjugateIntersection (K.map e.toMonoidHom) (e g) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxK, hxC⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rcases hxC with ⟨z, hzK, hzx⟩
    refine ⟨e z, ⟨z, hzK, rfl⟩, ?_⟩
    have hzx' : g⁻¹ * z * g = x := by
      simpa [MulAut.conj_apply] using hzx
    have : (e g)⁻¹ * e z * e g = e x := by
      rw [← map_inv, ← map_mul, ← map_mul, hzx']
    simpa [MulAut.conj_apply] using this
  · rintro ⟨⟨x, hxK, rfl⟩, ⟨w, ⟨z, hzK, rfl⟩, hw⟩⟩
    refine ⟨x, ⟨hxK, ⟨z, hzK, ?_⟩⟩, rfl⟩
    have hw' : (e g)⁻¹ * e z * e g = e x := by
      simpa [MulAut.conj_apply] using hw
    have hEq : g⁻¹ * z * g = x := e.injective (by simpa [map_mul, map_inv] using hw')
    simpa [MulAut.conj_apply] using hEq

private lemma map_lt_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (A B : Subgroup G) :
    A.map e.toMonoidHom < B.map e.toMonoidHom ↔ A < B := by
  have hle : ∀ X Y : Subgroup G, X.map e.toMonoidHom ≤ Y.map e.toMonoidHom ↔ X ≤ Y := by
    intro X Y
    constructor
    · intro h x hx
      rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
      exact (e.injective hyx) ▸ hy
    · intro h
      exact Subgroup.map_mono h
  simp only [lt_iff_le_not_ge, hle]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_21222.main := by
  intro h1 h2 G _ _ n p hp hprime P
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨1, fun i => Fin.elim0 i⟩
  · by_cases hn1 : n = 1
    · subst hn1
      classical
      have : Fintype G := Fintype.ofFinite G
      let S : Finset (Subgroup G) :=
        Finset.univ.image (fun g : G => conjugateIntersection (P 0).toSubgroup g)
      have hSne : S.Nonempty := ⟨conjugateIntersection (P 0).toSubgroup 1,
        Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩
      obtain ⟨M, hMS, hMmin⟩ := S.exists_minimal hSne
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hMS
      refine ⟨x, fun i g hlt => ?_⟩
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      exact not_le_of_gt hlt (hMmin (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩) (le_of_lt hlt))
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨m, ⟨e0⟩⟩ := Finite.exists_equiv_fin G
      let φ : FreeGroup (Fin m) →* G := FreeGroup.lift e0.symm
      have hsurj : Function.Surjective φ := fun g =>
        ⟨FreeGroup.of (e0 g), by simp [φ]⟩
      let Q := FreeGroup (Fin m) ⧸ φ.ker
      let e : G ≃* Q := (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm
      have _instFin : Finite Q := Finite.of_equiv G e.toEquiv
      let P' : (i : Fin n) → Sylow (p i) Q := fun i =>
        { toSubgroup := (P i).toSubgroup.map e.toMonoidHom
          isPGroup' := (P i).isPGroup'.map e.toMonoidHom
          is_maximal' := by
            intro K hK hle
            have hle' : (P i).toSubgroup ≤ K.comap e.toMonoidHom := by
              intro a ha
              exact hle ⟨a, ha, rfl⟩
            have hK' : IsPGroup (p i) (K.comap e.toMonoidHom) :=
              hK.comap_of_injective e.toMonoidHom e.injective
            have hmax : K.comap e.toMonoidHom = (P i).toSubgroup := (P i).is_maximal' hK' hle'
            exact le_antisymm (fun y hy => by
              have hmem : e.symm y ∈ K.comap e.toMonoidHom := by
                change e (e.symm y) ∈ K
                simpa using hy
              rw [hmax] at hmem
              exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩) hle }
      have hex : ∃ y : Q, ∀ (i : Fin n) (g : Q),
          ¬ conjugateIntersection (P' i).toSubgroup g < conjugateIntersection (P' i).toSubgroup y := by
        by_cases hsol : Group.IsSolvable Q
        · exact h1 Q hsol n hn2 p hp hprime P'
        · exact h2 Q hsol n hn2 p hp hprime P'
      obtain ⟨y, hy⟩ := hex
      refine ⟨e.symm y, fun i g hlt => hy i (e g) ?_⟩
      have hlt' : (conjugateIntersection (P i).toSubgroup g).map e.toMonoidHom <
          (conjugateIntersection (P i).toSubgroup (e.symm y)).map e.toMonoidHom :=
        (map_lt_iff e _ _).mpr hlt
      rw [map_conjugateIntersection, map_conjugateIntersection, e.apply_symm_apply] at hlt'
      exact hlt'

end OMA.R_arxiv_2505_21222_R2
