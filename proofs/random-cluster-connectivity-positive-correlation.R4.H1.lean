import OMAReductions.R_random_cluster_connectivity_positive_correlation_R4
import Mathlib

-- Credit: @jmillertasirio
/-!
For a partition sum Z, the weighted component count M is t times
the derivative of Z. Applying the product rule before substituting
this identity cancels the need to divide by t. The derivative
formula therefore holds on the entire real line.
-/

open OMA.S_random_cluster_connectivity_positive_correlation
open Finset
open scoped Classical

private theorem monomial (k : ℕ) (t r : ℝ) :
    t * (k * t ^ (k - 1) * r) = k * (t ^ k * r) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R4.H1 := by
  intro n G z a b c d Z A B C T D F M L
  have allDeriv (t : ℝ) : HasDerivAt F (L t) t := by
    have moment (E : Finset (Sym2 (Fin n)) → Prop) :
        ∃ r : ℝ, HasDerivAt (fun u => Z u E) r t ∧ t * r = M t E := by
      let S := G.edgeFinset.powerset.filter E
      let r (x : Finset (Sym2 (Fin n))) :=
        (componentCount x : ℝ) * t ^ (componentCount x - 1) * ∏ e ∈ x, z e
      refine ⟨∑ x ∈ S, r x, ?_, ?_⟩
      · exact HasDerivAt.fun_sum (u := S) (A := fun x u => weight u z x) (A' := r)
          fun x _ => (hasDerivAt_pow (componentCount x) t).mul_const (∏ e ∈ x, z e)
      · rw [Finset.mul_sum]
        exact sum_congr rfl fun x _ => monomial (componentCount x) t (∏ e ∈ x, z e)
    obtain ⟨ra, ha, ma⟩ := moment A
    obtain ⟨rb, hb, mb⟩ := moment B
    obtain ⟨rc, hc, mc⟩ := moment C
    obtain ⟨rt, ht, mt⟩ := moment T
    have hd : HasDerivAt D (rc * Z t T + Z t C * rt - (ra * Z t B + Z t A * rb)) t :=
      (hc.mul ht).sub (ha.mul hb)
    have hi := hasDerivAt_id' t
    convert (hi.mul (hi.const_sub 1)).mul hd using 1
    all_goals try rfl
    simp only [L, Pi.mul_apply]
    rw [← ma, ← mb, ← mc, ← mt]
    ring
  exact ⟨continuous_iff_continuousAt.mpr fun t => (allDeriv t).continuousAt,
    fun t _ _ => allDeriv t⟩
