import OMAReductions.R_mo_332387_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_332387_R1_H2_R1_H1_R1_H2

open OMA.S_mo_332387

private theorem defines_comp {b : Bool} {ι : Type} {s : Set (ι → ℝ)}
    (hs : Defines b s) {κ : Type} (e : ι → κ) :
    Defines b {x : κ → ℝ | x ∘ e ∈ s} := by
  induction hs generalizing κ with
  | poly p =>
      simpa only [Set.mem_ofPred_eq, MvPolynomial.aeval_rename] using
        (Defines.poly (analytic := b) (MvPolynomial.rename e p))
  | restricted args out g hb hg =>
      exact Defines.restricted (e ∘ args) (e out) g hb hg
  | inter hs ht ihs iht =>
      exact Defines.inter (ihs e) (iht e)
  | compl hs ih =>
      exact Defines.compl (ih e)
  | @proj ι s hs ih =>
      have h := Defines.proj (ih (Option.map e))
      convert h using 1
      ext x
      change (∃ t : ℝ, (fun i => Option.elim i t (x ∘ e)) ∈ s) ↔
        (∃ t : ℝ, ((fun i => Option.elim i t x) ∘ Option.map e) ∈ s)
      have heq (t : ℝ) :
          (fun i => Option.elim i t (x ∘ e)) =
            (fun i => Option.elim i t x) ∘ Option.map e := by
        funext i
        cases i <;> rfl
      simp only [heq]

private theorem graph_comp {ι κ : Type} (e : ι → κ) {f : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) : HasGraph true (fun x : κ → ℝ => f (x ∘ e)) :=
  defines_comp hf (Option.map e)

theorem coords : OMA.R_mo_332387_R1_H2_R1_H1_R1.H2 := by
  intro ι κ e f hf
  induction hf with
  | basic h => exact Constructible.basic (graph_comp e h)
  | log h hp => exact Constructible.log (graph_comp e h) (fun x => hp (x ∘ e))
  | add _ _ h₁ h₂ => exact Constructible.add h₁ h₂
  | mul _ _ h₁ h₂ => exact Constructible.mul h₁ h₂

end OMA.P_mo_332387_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_332387_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_332387_R1_H2_R1_H1_R1_H2.coords
