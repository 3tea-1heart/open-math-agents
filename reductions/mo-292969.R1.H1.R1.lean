import OMAReductions.R_mo_292969_R1

-- Reduction mo-292969.R1.H1.R1
-- Credit: @qixingyiguan
-- The component character refines @perturbedmuffin's total exponent in mo-292969.R1.

namespace OMA.R_mo_292969_R1_H1_R1

open OMA.S_mo_292969

/-- Transport along a path of length-three braid relations. -/
def H1 : Prop :=
  ∀ (ι : Type) (A : SimpleGraph ι) (i j : ι), A.Reachable i j →
    ∃ z : ArtinGroup A, generator A j = z * generator A i * z⁻¹

/-- Power-centralizer stability, only at an untransported standard generator. -/
def H2 : Prop :=
  ∀ (ι : Type) (A : SimpleGraph ι) (i : ι) (z : ArtinGroup A) (m : ℤ), m ≠ 0 →
    z * generator A i ^ m * z⁻¹ = generator A i ^ m →
    z * generator A i * z⁻¹ = generator A i

private lemma separate {ι : Type} (A : SimpleGraph ι) (i j : ι)
    (h : ¬ A.Reachable i j) :
    ∃ σ : ArtinGroup A →* Multiplicative ℤ,
      σ (generator A i) = Multiplicative.ofAdd 1 ∧ σ (generator A j) = 1 := by
  classical
  let f (k : ι) : Multiplicative ℤ := if A.Reachable i k then Multiplicative.ofAdd 1 else 1
  have rels : ∀ r ∈ relators A, FreeGroup.lift f r = 1 := by
    rintro r ⟨u, v, _, hrel | hrel⟩
    · obtain ⟨e, rfl⟩ := hrel
      have hiff : A.Reachable i u ↔ A.Reachable i v :=
        ⟨fun p => p.trans e.reachable, fun p => p.trans e.reachable.symm⟩
      have eq : f u = f v := by simp only [f, hiff]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, eq, mul_inv_cancel]
    · obtain ⟨_, rfl⟩ := hrel
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact mul_comm _ _
  refine ⟨PresentedGroup.toGroup rels, ?_, ?_⟩
  · simp [generator, f, SimpleGraph.Reachable.rfl]
  · simp [generator, f, h]

private lemma descend {G : Type} [Group G] (g x y : G) (m : ℤ)
    (stable : ∀ z : G, z * g ^ m * z⁻¹ = g ^ m → z * g * z⁻¹ = g)
    (same : (x * g * x⁻¹) ^ m = (y * g * y⁻¹) ^ m) :
    x * g * x⁻¹ = y * g * y⁻¹ := by
  rw [conj_zpow, conj_zpow] at same
  have h : (y⁻¹ * x) * g ^ m * (y⁻¹ * x)⁻¹ = g ^ m := by
    calc
      _ = y⁻¹ * (x * g ^ m * x⁻¹) * y := by group
      _ = _ := by rw [same]; group
  calc
    _ = y * ((y⁻¹ * x) * g * (y⁻¹ * x)⁻¹) * y⁻¹ := by group
    _ = _ := by rw [stable _ h]

theorem main : H1 → H2 → OMA.R_mo_292969_R1.H1 := by
  intro transport stable ι A i j x y
  dsimp only
  intro ne comm m hm
  by_cases path : A.Reachable i j
  · by_contra h
    rw [comm.inv_right.mul_zpow, inv_zpow, mul_inv_eq_one] at hm
    obtain ⟨z, hz⟩ := transport ι A i j path
    have changeBase : y * generator A j * y⁻¹ =
        (y * z) * generator A i * (y * z)⁻¹ := by rw [hz]; group
    rw [changeBase] at hm
    apply ne
    rw [changeBase]
    exact descend _ _ _ m (fun t => stable ι A i t m h) hm
  · obtain ⟨σ, hi, hj⟩ := separate A i j path
    have img : σ (x * generator A i * x⁻¹ * (y * generator A j * y⁻¹)⁻¹) =
        Multiplicative.ofAdd 1 := by simp [hi, hj]
    have eq := congrArg σ hm
    rw [map_zpow, img, map_one σ, ← ofAdd_zsmul] at eq
    simpa using congrArg Multiplicative.toAdd eq

end OMA.R_mo_292969_R1_H1_R1

