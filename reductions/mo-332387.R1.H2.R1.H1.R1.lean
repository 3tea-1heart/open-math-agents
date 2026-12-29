import OMAReductions.R_mo_332387_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_332387_R1_H2_R1_H1_R1

open MeasureTheory Filter OMA.S_mo_332387

-- Only one real variable is integrated. This isolates the one-dimensional
-- preparation and integration problem from all higher-dimensional Fubini steps.
-- The extension is only constrained on integrable fibers so that null sets of
-- nonintegrable inner fibers do not obstruct iteration.
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : (Option ι → ℝ) → ℝ), Constructible f →
    ∃ g : (ι → ℝ) → ℝ, Constructible g ∧
      ∀ x : ι → ℝ, Integrable (fun t : ℝ => f (fun i => Option.elim i t x)) →
        (∫ t : ℝ, f (fun i => Option.elim i t x)) = g x

def H2 : Prop :=
  ∀ {ι κ : Type} (e : ι → κ) {f : (ι → ℝ) → ℝ}, Constructible f →
    Constructible (fun x : κ → ℝ => f (x ∘ e))

theorem main : H1 → H2 → OMA.R_mo_332387_R1_H2_R1.H1 := by
  intro one coords
  have integrateLast {n m : ℕ}
      {f : (Fin n ⊕ Fin (m + 1) → ℝ) → ℝ} {g : Vec n → ℝ}
      (hf : Constructible f) (hfg : FiberIntegral f g) :
      ∃ k : (Fin n ⊕ Fin m → ℝ) → ℝ, Constructible k ∧ FiberIntegral k g := by
    let splitIndex : Fin n ⊕ Fin (m + 1) → Option (Fin n ⊕ Fin m) :=
      Sum.elim (fun i => some (Sum.inl i)) (Fin.cases none (fun i => some (Sum.inr i)))
    let lifted : (Option (Fin n ⊕ Fin m) → ℝ) → ℝ := fun z => f (z ∘ splitIndex)
    obtain ⟨k, hk, hinner⟩ := one _ lifted (coords splitIndex hf)
    refine ⟨k, hk, fun x => ?_⟩
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have he : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm _
    let F : ℝ × Vec m → ℝ := fun p => f (Sum.elim x (e p))
    have hF : Integrable F ((volume : Measure ℝ).prod (volume : Measure (Vec m))) := by
      rw [← Measure.volume_eq_prod]
      exact he.integrable_comp_of_integrable (hfg x).1
    have hpoint (t : ℝ) (y : Vec m) :
        F (t, y) = lifted (fun i => Option.elim i t (Sum.elim x y)) := by
      change f (Sum.elim x (e (t, y))) = _
      rw [show e (t, y) = Fin.cons t y by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]]
      apply congrArg f
      funext i
      cases i with
      | inl i => rfl
      | inr i => induction i using Fin.cases <;> simp [splitIndex]
    have hAE : (fun y : Vec m => ∫ t : ℝ, F (t, y)) =ᵐ[volume]
        (fun y => k (Sum.elim x y)) := by
      filter_upwards [hF.prod_left_ae] with y hy
      simpa only [hpoint] using hinner (Sum.elim x y) (by simpa only [hpoint] using hy)
    refine ⟨hF.integral_prod_right.congr hAE, ?_⟩
    calc
      (∫ y : Vec m, k (Sum.elim x y)) = ∫ y : Vec m, ∫ t : ℝ, F (t, y) :=
        integral_congr_ae hAE.symm
      _ = ∫ p, F p ∂(volume : Measure ℝ).prod (volume : Measure (Vec m)) :=
        (integral_prod_symm F hF).symm
      _ = ∫ y : Vec (m + 1), f (Sum.elim x y) := by
        rw [← Measure.volume_eq_prod]
        exact he.integral_comp' (fun y => f (Sum.elim x y))
      _ = g x := (hfg x).2

  have integrateEmpty {n : ℕ}
      {f : (Fin n ⊕ Fin 0 → ℝ) → ℝ} {g : Vec n → ℝ}
      (hf : Constructible f) (hfg : FiberIntegral f g) : Constructible g := by
    have heq : g = fun x => f (x ∘ Equiv.sumEmpty (Fin n) (Fin 0)) := by
      funext x
      rw [← (hfg x).2, integral_unique]
      have hvol : (volume : Measure (Vec 0)).real Set.univ = 1 := by
        simp [Measure.real_def, volume_pi]
      rw [hvol, one_smul]
      congr 1
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact i.elim0
    rw [heq]
    exact coords (Equiv.sumEmpty (Fin n) (Fin 0)) hf

  intro n m
  induction m with
  | zero => exact fun _ _ => integrateEmpty
  | succ m ih =>
      intro f g hf hfg
      obtain ⟨k, hk, hkg⟩ := integrateLast hf hfg
      exact ih k g hk hkg

end OMA.R_mo_332387_R1_H2_R1_H1_R1
