import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1

namespace OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H1

variable {X : Type}

/-- A Noetherian algebra cannot contain point indicators at every point. -/
theorem missing [Infinite X] (B : Subalgebra ℝ (X → ℝ)) [IsNoetherianRing B] :
    ∃ p : X, ∀ b : B, (∀ y, y ≠ p → b.val y = 0) → b.val p = 0 := by
  classical
  by_contra! h
  choose b hb hn using h
  let J := Submodule.span B (Set.range b)
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian J
  have ht' : (t : Set B) ⊆ J := ht ▸ Submodule.subset_span
  obtain ⟨s, hs, hs'⟩ := Submodule.subset_span_finite_of_subset_span ht'
  choose f hf using fun a : (s : Set B) => hs a.property
  obtain ⟨p, hp⟩ := (Set.finite_range f).exists_notMem
  let e := (Pi.evalAlgHom ℝ (fun _ : X => ℝ) p).comp B.val
  have hle : J ≤ RingHom.ker e.toRingHom := by
    rw [← ht]
    refine (Submodule.span_le.mpr hs').trans (Submodule.span_le.mpr ?_)
    intro a ha
    let z : (s : Set B) := ⟨a,ha⟩
    have ne : p ≠ f z := fun eq => hp ⟨z,eq.symm⟩
    change a.val p = 0
    have he : b (f z) = a := hf z
    rw [← he]
    exact hb _ _ ne
  exact hn p (hle (Submodule.subset_span (Set.mem_range_self p)))

private theorem dual {V : Type} [AddCommGroup V] [Module ℝ V] {J : Submodule ℝ V} {a : V}
    (h : a ∉ J) : ∃ φ : Module.Dual ℝ V, φ a ≠ 0 ∧ J.map φ = ⊥ :=
  Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance

/-- Linear functionals on the cotangent space give point derivations. -/
theorem tangent (B : Subalgebra ℝ (X → ℝ)) (p : X)
    (e : B →ₐ[ℝ] ℝ) (he : ∀ b : B, e b = b.val p)
    (h : ¬ RingHom.ker e.toRingHom ≤ RingHom.ker e.toRingHom * RingHom.ker e.toRingHom) :
    ∃ D : (X → ℝ) →ₗ[ℝ] ℝ, D 1 = 0 ∧
      (∀ f ∈ B, ∀ g ∈ B, D (f * g) = f p * D g + g p * D f) ∧
      ∃ b : B, D b.val ≠ 0 := by
  let I := RingHom.ker e.toRingHom
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp (show ¬ (I : Set B) ⊆ ↑(I * I) from h)
  let J := (I * I : Ideal B).restrictScalars ℝ
  obtain ⟨φ, hφ, hz⟩ := dual (show a ∉ J from ha')
  let c := Algebra.linearMap ℝ B
  let d : B →ₗ[ℝ] ℝ := φ.comp (LinearMap.id - c.comp e.toLinearMap)
  have hd (x : B) : d x = φ (x - algebraMap ℝ B (e x)) := rfl
  have hmul (x y : B) : d (x*y) = e x * d y + e y * d x := by
    have mem (z : B) : z - algebraMap ℝ B (e z) ∈ I := by
      change e (z - algebraMap ℝ B (e z)) = 0
      simp
    have hzero : φ ((x - algebraMap ℝ B (e x)) * (y - algebraMap ℝ B (e y))) = 0 := by
      apply (Submodule.mem_bot ℝ).mp
      rw [← hz]
      exact ⟨_, Ideal.mul_mem_mul (mem x) (mem y), rfl⟩
    rw [hd, hd, hd, map_mul, map_mul]
    have eq : x * y - algebraMap ℝ B (e x) * algebraMap ℝ B (e y) =
        (x - algebraMap ℝ B (e x)) * (y - algebraMap ℝ B (e y)) +
        (e x) • (y - algebraMap ℝ B (e y)) + (e y) • (x - algebraMap ℝ B (e x)) := by
      simp only [Algebra.smul_def]
      ring
    rw [eq, map_add, map_add, hzero, zero_add, map_smul, map_smul]
    rfl
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective B.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr (show Function.Injective B.val from Subtype.val_injective))
  let D := d.comp g
  have agree (z : B) : D z.val = d z := congrArg d (DFunLike.congr_fun hg z)
  refine ⟨D, ?_, ?_, a, ?_⟩
  · rw [show (1 : X → ℝ) = (1 : B).val from rfl, agree, hd]
    simp
  · intro x hx y hy
    have hh := hmul ⟨x,hx⟩ ⟨y,hy⟩
    rw [he, he, ← agree, ← agree, ← agree] at hh
    exact hh
  · have ea : e a = 0 := ha
    rwa [agree, hd, ea, map_zero, sub_zero]

end OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H1

open OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1.H1 := by
  classical
  intro X inst G hG sep
  let B := Algebra.adjoin ℝ G
  have : IsNoetherianRing B := isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨G,hG,rfl⟩)
  obtain ⟨p,hp⟩ := missing B
  let e := (Pi.evalAlgHom ℝ (fun _ : X => ℝ) p).comp B.val
  let I := RingHom.ker e.toRingHom
  have h : ¬ I ≤ I * I := by
    intro le
    obtain ⟨b,hb,hb'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      I I (IsNoetherian.noetherian I) (by rw [Ideal.smul_eq_mul]; exact le)
    have b1 : b.val p - 1 = 0 := hb
    have b0 : b.val p = 0 := by
      apply hp
      intro y hy
      obtain ⟨f,hf,ne⟩ := sep y p hy
      let z : B := ⟨f, Algebra.subset_adjoin hf⟩
      have hz : z - algebraMap ℝ B (f p) ∈ I := by
        change e (z - algebraMap ℝ B (f p)) = 0
        rw [map_sub, AlgHom.commutes]
        exact sub_self (f p)
      have ev := congrArg (fun t : B => t.val y) (hb' _ hz)
      change b.val y * (f y - f p) = 0 at ev
      exact (mul_eq_zero.mp ev).resolve_right (sub_ne_zero.mpr ne)
    exact one_ne_zero ((sub_eq_zero.mp b1).symm.trans b0)
  obtain ⟨D,ho,hm,b,hb⟩ := tangent B p e (fun _ => rfl) h
  refine ⟨p,D,ho,hm,?_⟩
  by_contra! hx
  apply hb
  suffices hall : ∀ f ∈ Algebra.adjoin ℝ G, D f = 0 from hall _ b.property
  intro f gen
  induction gen using Algebra.adjoin_induction with
  | mem f hf => exact hx f hf
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    rw [map_smul, ho, smul_zero]
  | add x y _ _ dx dy => rw [map_add, dx, dy, add_zero]
  | mul x y hx hy dx dy => rw [hm x hx y hy, dx, dy, mul_zero, mul_zero, add_zero]
