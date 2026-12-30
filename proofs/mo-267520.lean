import OMAStatements.S_mo_267520
import Mathlib
open OMA.S_mo_267520 Real

/-!
The function `a` is `smoothTransition`, smooth, constant `0` on `(-∞, 0]` and `1` on `[1, ∞)`,
so its derivative vanishes outside `[0, 1]`. Hamilton's equations are checked by computing the
derivatives directly. The map `C = -id` is linear with derivative `-id`, which preserves `omega`,
and evaluating at the origin shows `C ∘ S ∘ C ≠ S`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267520.main := by
  have hda : ∀ t, HasDerivAt a (b t) t := fun t =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  refine ⟨smoothTransition.contDiff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    show deriv a t = 0
    rcases ht with ht | ht
    · have h : a =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs =>
          smoothTransition.zero_of_nonpos (le_of_lt hs)
      exact h.deriv_eq.trans (deriv_const t 0)
    · have h : a =ᶠ[nhds t] fun _ => 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
          smoothTransition.one_of_one_le (le_of_lt hs)
      exact h.deriv_eq.trans (deriv_const t 1)
  · intro x t
    have hH : ∀ q p0 : ℝ, HasDerivAt (fun p => H t q p)
        (p0 + b t) p0 := by
      intro q p0
      have h := ((hasDerivAt_pow 2 p0).div_const 2).add
        ((hasDerivAt_id p0).const_mul (b t))
      exact h.congr_deriv (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [(hH _ _).deriv]
      exact ((((hasDerivAt_id t).mul_const x.2).const_add x.1).add (hda t)).congr_deriv
        (by simp [trajectory])
    · simp only [H, deriv_const, neg_zero]
      exact hasDerivAt_const t x.2
  · intro x t ht
    simp [trajectory, a, free, smoothTransition.zero_of_nonpos ht]
  · intro x t ht
    simp [trajectory, a, S, free, smoothTransition.one_of_one_le ht]
    ring
  · refine ⟨neg_neg, neg_neg, contDiff_neg, contDiff_neg, ?_⟩
    intro x u v
    have hC : fderiv ℝ C x = -ContinuousLinearMap.id ℝ Phase :=
      (hasFDerivAt_id x).neg.fderiv
    rw [hC]
    simp [omega]
  · intro h
    have h1 := congrArg Prod.fst (congrFun h (0, 0))
    norm_num [C, S] at h1
