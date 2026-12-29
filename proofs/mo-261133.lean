import OMAStatements.S_mo_261133
import Mathlib

/-! As in the previous proof, the variation is compared with the sum of `sign (x - t)` over the roots `t` of `p 0`: a suitable combination is
locally constant, hence constant, and the residue is Cauchy's formula for `(z - t)⁻¹ * (P' / Q)`, where `P = (X - t) Q`.
New here is the local study of the chain, a single induction on its length, applied to the shifted chain (`L`): near `x`,
`2 (variations x - variations y) = (sign (p 0 y) - sign (p 0 x)) * sign (p 1 x)`, and `p 0`, `p 1` have no common zero. It replaces the
separate analysis of consecutive terms and of each edge. If `p 1 x = 0`, then `p 0 x = - p 2 x`, and the two neighbouring edges cancel. -/

open Polynomial OMA.S_mo_261133 Filter Topology Real Finset
theorem OMA.solution : type_of% @OMA.S_mo_261133.main := by
  intro p m a b l A B d h c
  have V (P : ℝ[X]) x (h : eval x P ≠ 0) : ∀ᶠ y in 𝓝 x, sign (eval y P) = sign (eval x P) ∧ eval y P ≠ 0 := by
    filter_upwards [((P.continuous.mul_const _).tendsto x).eventually_const_lt (mul_self_pos.2 h)] with y k
    grind [Real.sign, mul_pos_iff]
  have L x : (eval x (p 0) ≠ 0 ∨ eval x (p 1) ≠ 0) ∧ ∀ᶠ y in 𝓝 x, 2 * (variations p m x - variations p m y) = (sign (eval y (p 0)) - sign (eval x (p 0))) * sign (eval x (p 1)) := by
    clear d A B
    unfold variations
    induction m generalizing p with
    | zero => exact ⟨.inl (h x), (V _ x (h x)).mono fun y k ↦ by simp [k]⟩
    | succ m t =>
      obtain ⟨u, v⟩ := t (fun i ↦ p (i + 1)) h fun i j ↦ c _ (by omega)
      simp only [sum_range_succ', zero_add] at *
      by_cases k : eval x (p 1) = 0
      · rcases m with _ | m
        · cases h x k
        obtain ⟨q, e⟩ := c 0 (by omega)
        have e := congrArg (eval x) e
        simp [k] at e u
        have w := neg_ne_zero.2 u
        rw [← e] at w
        exact ⟨.inl w, (v.and (V _ x w)).mono fun y v ↦ by
          simp [k, v.2, e, sign_neg] at *
          grind⟩
      · exact ⟨.inr k, (v.and (V _ x k)).mono fun y v ↦ by grind⟩
  have n : p 0 ≠ 0 := fun i ↦ by simp [i] at A
  have G (a q : ℝ) (h : q ≠ 0) : sign (a * q) * sign q = sign a := by
    rcases h.lt_or_gt with j | j <;> simp [Real.sign, mul_neg_iff, mul_pos_iff, j, j.not_gt] <;> grind
  have H {x : ℝ} {Q} (e : p 0 = (X - C x) * Q) : eval x Q ≠ 0 := by simpa [d, e, derivative_mul] using (L x).1
  constructor
  · have := (IsLocallyConstant.iff_eventually_eq fun x ↦ 2 * variations p m x + ∑ t ∈ (p 0).roots.toFinset, sign (x - t)).2 (fun x ↦ by
      have a : ∀ᶠ y in 𝓝 x, ∀ t ∈ (p 0).roots.toFinset, sign (y - t) = sign (x - t) + if x = t then sign (y - x) else 0 := by
        refine (Finset.eventually_all _).2 fun t _ ↦ ?_
        by_cases k : x = t
        · simp [k]
        · exact (V (X - C t) x (by simpa [sub_eq_zero])).mono fun y i ↦ by simp_all
      by_cases k : eval x (p 0) = 0
      · obtain ⟨Q, e⟩ := dvd_iff_isRoot.2 k
        filter_upwards [a, (L x).2, V Q x (H e)] with y a u b
        rw [sum_congr rfl a, sum_add_distrib, sum_ite_eq]
        simp [d, e, derivative_mul, ← b.1, G _ _ b.2] at u
        simp [n, k]
        linarith
      · filter_upwards [a, (L x).2, V _ x k] with y a u b
        rw [sum_congr rfl a, sum_add_distrib, sum_ite_eq]
        simp [k, b] at *
        linarith) |>.apply_eq_of_preconnectedSpace a b
    rw [withinRoots, natCast_card_filter, sum_congr rfl fun t i ↦ show _ = (sign (b - t) - sign (a - t)) / 2 from ?_, ← sum_div, sum_sub_distrib]
    · linarith
    simp [n] at i
    grind [Real.sign]
  · intro t i
    simp [withinRoots, n] at i
    obtain ⟨Q, e⟩ := dvd_iff_isRoot.2 i.1
    have g : eval (t : ℂ) (Q.map (algebraMap ℝ ℂ)) ≠ 0 := by
      simpa [eval_map, ← Complex.coe_algebraMap, eval₂_at_apply] using H e
    simp only [e, Polynomial.map_mul]
    generalize Q.map (algebraMap ℝ ℂ) = q at *
    obtain ⟨δ, d, i⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (q.continuous.continuousAt.eventually_ne g)
    refine ⟨δ, d, fun r s l ↦ ?_⟩
    have := DifferentiableOn.circleIntegral_sub_inv_smul (c := (t : ℂ)) (w := t) (R := r) (f := fun z ↦ ((z - t) * eval z (derivative q) + eval z q) / eval z q) (.div (by fun_prop) (by fun_prop) fun z j ↦ i (le_trans j l)) (by simpa)
    simpa [derivative_mul, g, div_eq_mul_inv, ← mul_assoc, mul_comm] using this
