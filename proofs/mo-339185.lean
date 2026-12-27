import OMAStatements.S_mo_339185
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_339185

variable {X : Type} [TopologicalSpace X] {H : Subgroup (X ≃ₜ X)} {x : X}

theorem key {g g' : H} (e : g = g') (p : Path x ((g : X ≃ₜ X) x)) (q : Path x ((g' : X ≃ₜ X) x))
    {y z : X} (p0 q0 : Path y z) (hp : ∀ t, p t = p0 t) (hq : ∀ t, q t = q0 t)
    (h : p0.Homotopic q0) :
    (⟨g, Path.Homotopic.Quotient.mk p⟩ : Loop H x) = ⟨g', Path.Homotopic.Quotient.mk q⟩ := by
  subst e
  have h1 : y = x := by simpa using (hp 0).symm
  have h2 : z = (g : X ≃ₜ X) x := by simpa using (hp 1).symm
  subst h1
  subst h2
  obtain rfl : p = p0 := Path.ext (funext hp)
  obtain rfl : q = q0 := Path.ext (funext hq)
  rw [Path.Homotopic.Quotient.eq.2 h]

/-- Composition on representatives. -/
theorem lmul_mk (g k : H) (p : Path x ((g : X ≃ₜ X) x)) (q : Path x ((k : X ≃ₜ X) x)) :
    lmul (⟨g, Path.Homotopic.Quotient.mk p⟩ : Loop H x) ⟨k, Path.Homotopic.Quotient.mk q⟩ =
      ⟨g * k, Path.Homotopic.Quotient.mk
        (p.trans (q.map (g : X ≃ₜ X).continuous) : Path x ((g : X ≃ₜ X) ((k : X ≃ₜ X) x)))⟩ := rfl

theorem rep (a : Loop H x) : ∃ (g : H) (p : Path x ((g : X ≃ₜ X) x)),
    a = ⟨g, Path.Homotopic.Quotient.mk p⟩ := by
  obtain ⟨g, γ⟩ := a
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  exact ⟨g, p, rfl⟩

theorem assoc (a b c : Loop H x) : lmul (lmul a b) c = lmul a (lmul b c) := by
  obtain ⟨g, p, rfl⟩ := rep a
  obtain ⟨k, q, rfl⟩ := rep b
  obtain ⟨l, r, rfl⟩ := rep c
  simp only [lmul_mk]
  refine key (mul_assoc g k l) _ _ _ _ (fun t => rfl) (fun t => ?_)
    (Path.Homotopic.trans_assoc p (q.map (g : X ≃ₜ X).continuous)
      ((r.map (k : X ≃ₜ X).continuous).map (g : X ≃ₜ X).continuous))
  rw [← Path.map_trans]
  rfl

theorem one_l (a : Loop H x) : lmul (lone H x) a = a := by
  obtain ⟨g, p, rfl⟩ := rep a
  exact (lmul_mk 1 g (Path.refl x) p).trans
    (key (one_mul g) _ _ _ _ (fun t => rfl) (fun t => rfl) (Path.Homotopic.refl_trans p))

theorem one_r (a : Loop H x) : lmul a (lone H x) = a := by
  obtain ⟨g, p, rfl⟩ := rep a
  exact (lmul_mk g 1 p (Path.refl x)).trans
    (key (mul_one g) _ _ _ _ (fun t => rfl) (fun t => rfl) (Path.Homotopic.trans_refl p))

theorem inv_ex (a : Loop H x) : ∃ b : Loop H x, lmul b a = lone H x ∧ lmul a b = lone H x := by
  obtain ⟨g, p, rfl⟩ := rep a
  have hx : x = ((g⁻¹ : H) : X ≃ₜ X) ((g : X ≃ₜ X) x) := ((g : X ≃ₜ X).symm_apply_apply x).symm
  refine ⟨⟨g⁻¹, Path.Homotopic.Quotient.mk
    ((p.symm.map ((g⁻¹ : H) : X ≃ₜ X).continuous).cast hx rfl)⟩, ?_, ?_⟩
  · refine (lmul_mk _ _ _ _).trans (key (inv_mul_cancel g) _ (Path.refl x) _ _ (fun t => ?_)
      (fun t => ?_) ((Path.Homotopic.symm_trans p).map
        (((g⁻¹ : H) : X ≃ₜ X) : C(X, X))))
    · erw [Path.map_trans]
      exact (Path.trans_apply _ _ t).trans (Path.trans_apply _ _ t).symm
    · exact hx
  · refine (lmul_mk _ _ _ _).trans (key (mul_inv_cancel g) _ (Path.refl x) _ _ (fun t => ?_)
      (fun t => rfl) (Path.Homotopic.trans_symm p))
    refine (Path.trans_apply _ _ t).trans (Eq.trans ?_ (Path.trans_apply _ _ t).symm)
    split_ifs
    · rfl
    · exact (g : X ≃ₜ X).apply_symm_apply _

theorem incl_mul (γ δ : Path.Homotopic.Quotient x x) :
    lmul (incl H x γ) (incl H x δ) = incl H x (γ.trans δ) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  exact (lmul_mk 1 1 p q).trans
    (key (one_mul 1) _ (p.trans q) _ _ (fun t => rfl) (fun t => rfl) (Path.Homotopic.refl _))

theorem surj [PathConnectedSpace X] : Function.Surjective (fun a : Loop H x => a.1) :=
  fun g => ⟨⟨g, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩, rfl⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_339185 in
theorem OMA.solution : type_of% @OMA.S_mo_339185.main := by
  intro X _ H x
  refine ⟨assoc, fun a => ⟨one_l a, one_r a⟩, inv_ex, fun _ _ => rfl, incl_mul, ?_, ?_, ?_, ?_⟩
  · intro γ δ h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨g, γ⟩
    constructor
    · intro h
      change g = 1 at h
      subst h
      exact ⟨γ, rfl⟩
    · rintro ⟨δ, h⟩
      rw [← h]
      rfl
  · intro _
    exact surj
  · intro _
    refine ⟨?_, surj⟩
    rintro ⟨g, γ⟩ ⟨k, δ⟩ h
    change g = k at h
    subst h
    rw [Subsingleton.elim γ δ]
