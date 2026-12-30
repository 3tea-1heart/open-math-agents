import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3

-- Step two-ququint-maximal-stabilizer-entropy.R3.H1: hypothesis H1 of reduction two-ququint-maximal-stabilizer-entropy.R3
-- Credit: @Falcury
-- H1 := let r := fun (z : F2 → ℂ) (u v : F2) =>     ‖∑ x, star (z (x+u)) * ω ^ (dot v x).val * z x‖^2   ∀ ψ, IsNormalized ψ → ∃ φ, IsNormalized φ ∧ purity φ = purity ψ ∧     (∑ u, ∑ v, r φ u v) = 25 ∧     (∑ v ∈ (univ : Finset F2).erase 0, (r φ 0 v - 1/26)^2) ≤       25/26 * (purity ψ - 1/13)

namespace AxisBound
open OMA.S_two_ququint_maximal_stabilizer_entropy

-- Fourier and Parseval lemmas adapted from R1.H2.R1. The covariance identity
-- inside purity_qft is factored out so it can also identify the new axis.
-- Credit: @justinehler
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L26-L26 (via LTS Wiki)
private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L30-L31 (via LTS Wiki)
private noncomputable def qft (ψ : F2 → ℂ) : F2 → ℂ :=
  fun k => (1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L44-L45 (via LTS Wiki)
private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L50-L54 (via LTS Wiki)
private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L56-L60 (via LTS Wiki)
private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L62-L67 (via LTS Wiki)
private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L69-L81 (via LTS Wiki)
private lemma omega_ne_one : ω ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold ω at him
  have h1 : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I] at him
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero,
    zero_add, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L83-L85 (via LTS Wiki)
private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L87-L88 (via LTS Wiki)
private lemma omega_pow_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, omega_pow_mod, pow_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L90-L101 (via LTS Wiki)
private lemma star_omega_pow (a : ZMod 5) : star (ω ^ a.val) = ω ^ (-a).val := by
  have hstar_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]
    norm_num
  have h1 : star (ω ^ a.val) * ω ^ a.val = 1 := by
    rw [star_pow, ← mul_pow, hstar_mul, one_pow]
  have h2 : ω ^ a.val * ω ^ (-a).val = 1 := by
    rw [← omega_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  calc star (ω ^ a.val)
      = star (ω ^ a.val) * (ω ^ a.val * ω ^ (-a).val) := by rw [h2, mul_one]
    _ = (star (ω ^ a.val) * ω ^ a.val) * ω ^ (-a).val := by ring
    _ = ω ^ (-a).val := by rw [h1, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L103-L121 (via LTS Wiki)
private lemma sum_omega_zmod (a : ZMod 5) :
    (∑ c : ZMod 5, ω ^ (c * a).val) = if a = 0 then (5 : ℂ) else 0 := by
  have hgeom : (1 : ℂ) + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination omega_pow_five
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have hbij : (∑ c : ZMod 5, ω ^ (c * a).val) = ∑ d : ZMod 5, ω ^ d.val := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact Fintype.sum_equiv (Equiv.mulRight₀ a ha)
        (fun c => ω ^ (c * a).val) (fun d => ω ^ d.val) fun _ => rfl
    rw [hbij]
    change (∑ d : Fin 5, ω ^ d.val) = 0
    rw [Fin.sum_univ_five]
    change ω ^ (0 : ℕ) + ω ^ (1 : ℕ) + ω ^ (2 : ℕ) + ω ^ (3 : ℕ) + ω ^ (4 : ℕ) = 0
    simp only [pow_zero, pow_one]
    exact hgeom

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L123-L149 (via LTS Wiki)
private lemma sum_omega_F2 (z : F2) :
    (∑ v : F2, ω ^ (dot v z).val) = if z = 0 then (25 : ℂ) else 0 := by
  have hsplit :
      (∑ v : F2, ω ^ (dot v z).val) =
        (∑ a : ZMod 5, ω ^ (a * z 0).val) * (∑ b : ZMod 5, ω ^ (b * z 1).val) := by
    rw [Fintype.sum_equiv f2Equiv
      (fun v => ω ^ (dot v z).val)
      (fun p : ZMod 5 × ZMod 5 => ω ^ (p.1 * z 0).val * ω ^ (p.2 * z 1).val)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro v
      simp only [f2Equiv, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, omega_pow_add]
  rw [hsplit, sum_omega_zmod, sum_omega_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · simp only [hz, ↓reduceIte]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L151-L153 (via LTS Wiki)
private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L196-L234 (via LTS Wiki)
private lemma parseval_F2 (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) = 25 * ∑ x : F2, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp_rw [hnorm]
  calc (∑ v : F2, (∑ x : F2, g x * ω ^ (dot v x).val) *
          star (∑ y : F2, g y * ω ^ (dot v y).val))
      = ∑ v : F2, ∑ x : F2, ∑ y : F2,
          g x * star (g y) * ω ^ (dot v (x - y)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul]
        calc g x * ω ^ (dot v x).val * (star (ω ^ (dot v y).val) * star (g y))
            = g x * star (g y) * (ω ^ (dot v x).val * ω ^ (-dot v y).val) := by
              rw [star_omega_pow]; ring
          _ = g x * star (g y) * ω ^ (dot v (x - y)).val := by
              rw [← omega_pow_add, dot_sub]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (∑ v : F2, ω ^ (dot v (x - y)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (if x - y = 0 then (25 : ℂ) else 0) := by
        simp_rw [sum_omega_F2]
    _ = 25 * ∑ x : F2, g x * star (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [mul_comm]
        · intro y _ hne
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        · intro hx; exact absurd (Finset.mem_univ x) hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L236-L237 (via LTS Wiki)
private lemma card_F2 : Fintype.card F2 = 25 := by
  simp [F2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L242-L243 (via LTS Wiki)
private noncomputable def W (ψ : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L245-L256 (via LTS Wiki)
private lemma W_zero_zero (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : ‖W ψ 0 0‖ = 1 := by
  have hsum : W ψ 0 0 = 1 := by
    have hterm : ∀ x : F2,
        star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hd : dot 0 x = 0 := by simp [dot]
      rw [add_zero, hd, ZMod.val_zero, pow_zero, mul_one, mul_comm,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [W]
    simp_rw [hterm]
    exact_mod_cast hψ
  rw [hsum, norm_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L258-L270 (via LTS Wiki)
private lemma parseval_W (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  have hrew : ∀ v : F2,
      W ψ u v = ∑ x : F2, (star (ψ (x + u)) * ψ x) * ω ^ (dot v x).val := by
    intro v
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp_rw [hrew]
  rw [parseval_F2]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [norm_mul, norm_star]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L272-L288 (via LTS Wiki)
private lemma sum_W_sq_total (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 := by
  simp_rw [parseval_W]
  rw [← Finset.mul_sum]
  have hq_sum : (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1 := by
    calc ∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
        = ∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := Finset.sum_comm
      _ = ∑ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2) * ‖ψ x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : F2, 1 * ‖ψ x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [← hψ]
          exact Fintype.sum_equiv (Equiv.addLeft x)
            (fun u => ‖ψ (x + u)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
      _ = 1 := by simp_rw [one_mul]; exact hψ
  rw [hq_sum, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L401-L413 (via LTS Wiki)
private lemma isNormalized_qft (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : IsNormalized (qft ψ) := by
  unfold IsNormalized qft
  have hterm : ∀ k : F2,
      ‖(1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2 =
        (1 / 25 : ℝ) * ‖∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2 := by
    intro k
    rw [norm_mul, mul_pow]
    have h15 : ‖(1 / 5 : ℂ)‖ ^ 2 = (1 / 25 : ℝ) := by norm_num
    rw [h15]
  simp_rw [hterm, ← Finset.mul_sum, parseval_F2]
  unfold IsNormalized at hψ
  rw [hψ]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L416-L516 (via LTS Wiki)
private lemma W_qft (ψ : F2 → ℂ) : ∀ u v : F2,
      W (qft ψ) u v = ω ^ (-(dot u v)).val * W ψ v (-u) := by
    intro u v
    unfold W qft
    have hcoeff : ∀ k : F2,
        star ((1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot (k + u) x).val) *
          ω ^ (dot v k).val * ((1 / 5 : ℂ) * ∑ y : F2, ψ y * ω ^ (dot k y).val) =
        (1 / 25 : ℂ) * ∑ x : F2, ∑ y : F2,
          star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
      intro k
      have hstar15 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
      rw [star_mul, hstar15, star_sum]
      calc (∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val)) * (1 / 5 : ℂ) *
            ω ^ (dot v k).val * ((1 / 5 : ℂ) * ∑ y : F2, ψ y * ω ^ (dot k y).val)
          = (1 / 25 : ℂ) * (((∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val)) * ω ^ (dot v k).val) *
              (∑ y : F2, ψ y * ω ^ (dot k y).val)) := by ring
        _ = (1 / 25 : ℂ) * ((∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val) * ω ^ (dot v k).val) *
              (∑ y : F2, ψ y * ω ^ (dot k y).val)) := by rw [Finset.sum_mul]
        _ = (1 / 25 : ℂ) * ∑ x : F2, ∑ y : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [star_mul]
            have hexp : -(dot (k + u) x) + dot v k + dot k y =
                -(dot u x) + dot k (y - x + v) := by
              simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]
              ring
            calc star (ω ^ (dot (k + u) x).val) * star (ψ x) * ω ^ (dot v k).val *
                  (ψ y * ω ^ (dot k y).val)
                = star (ψ x) * ψ y *
                    (ω ^ (-(dot (k + u) x)).val * ω ^ (dot v k).val * ω ^ (dot k y).val) := by
                  rw [star_omega_pow]; ring
              _ = star (ψ x) * ψ y * ω ^ (-(dot (k + u) x) + dot v k + dot k y).val := by
                  rw [← omega_pow_add, ← omega_pow_add]
              _ = star (ψ x) * ψ y * ω ^ (-(dot u x) + dot k (y - x + v)).val := by
                  rw [hexp]
              _ = star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
                  rw [omega_pow_add]; ring
    simp_rw [hcoeff]
    rw [← Finset.mul_sum]
    have hswap :
        (∑ k : F2, ∑ x : F2, ∑ y : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val) =
          ∑ y : F2, ∑ x : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * (∑ k : F2, ω ^ (dot k (y - x + v)).val) := by
      rw [Finset.sum_comm]
      calc (∑ x : F2, ∑ k : F2, ∑ y : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val)
          = ∑ x : F2, ∑ y : F2, ∑ k : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y : F2, ∑ x : F2, ∑ k : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val :=
            Finset.sum_comm
        _ = ∑ y : F2, ∑ x : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val *
                (∑ k : F2, ω ^ (dot k (y - x + v)).val) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [sum_omega_F2]
    have hcollapse :
        (∑ y : F2, ∑ x : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val *
              (if y - x + v = 0 then (25 : ℂ) else 0)) =
          25 * (ω ^ (-(dot u v)).val * ∑ y : F2, star (ψ (y + v)) * ω ^ (dot (-u) y).val * ψ y) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (y + v)]
      · have hzero : y - (y + v) + v = 0 := by abel
        simp only [hzero, ↓reduceIte]
        have hexp : -(dot u (y + v)) = -(dot u v) + dot (-u) y := by
          simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply]
          ring
        rw [hexp, omega_pow_add]
        ring
      · intro x _ hne
        have hnz : y - x + v ≠ 0 := by
          intro h0
          apply hne
          calc x = x + (y - x + v) := by rw [h0, add_zero]
            _ = y + v := by abel
        simp [hnz]
      · intro hy; exact absurd (Finset.mem_univ (y + v)) hy
    rw [hcollapse]
    ring

private lemma purity_qft (ψ : F2 → ℂ) : purity (qft ψ) = purity ψ := by
  have hW_qft := W_qft ψ
  unfold purity
  congr 1
  have hnorm_eq : ∀ u v : F2, ‖W (qft ψ) u v‖ ^ 4 = ‖W ψ v (-u)‖ ^ 4 := by
    intro u v
    rw [hW_qft u v, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  change (∑ u : F2, ∑ v : F2, ‖W (qft ψ) u v‖ ^ 4) = ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4
  simp_rw [hnorm_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Fintype.sum_equiv (Equiv.neg F2) (fun u => ‖W ψ v (-u)‖ ^ 4) (fun u => ‖W ψ v u‖ ^ 4)
    fun _ => rfl

-- Quadratic phases and averaging over the 26 planes, following the spread
-- idea cited in R3 by @Magicalliuning (desk notes 3308705 and 3317411).
-- The matrix [[a₀,a₁],[a₁,2a₀]] has nonzero determinant for a ≠ 0.
private def slope (a u : F2) : F2 :=
  pair (a 0 * u 0 + a 1 * u 1) (a 1 * u 0 + 2 * a 0 * u 1)

private lemma slope_bijective (u : F2) (hu : u ≠ 0) :
    Function.Bijective (fun a : F2 => slope a u) := by
  have hn : ∀ a b x y : ZMod 5, a*x+b*y=0 → b*x+2*a*y=0 →
      (x=0 ∧ y=0) ∨ (a=0 ∧ b=0) := by decide +kernel
  apply Finite.injective_iff_bijective.mp
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  simp [slope, pair] at h0 h1
  rcases hn (a 0 - b 0) (a 1 - b 1) (u 0) (u 1)
      (by linear_combination h0) (by linear_combination h1) with h | h
  · exact (hu (by funext i; fin_cases i; exact h.1; exact h.2)).elim
  · funext i
    fin_cases i
    · exact sub_eq_zero.mp h.1
    · exact sub_eq_zero.mp h.2

private def quad (a x : F2) : ZMod 5 := 3 * dot (slope a x) x

private noncomputable def chirp (a : F2) (ψ : F2 → ℂ) (x : F2) : ℂ :=
  ω ^ (-quad a x).val * ψ x

private lemma isNormalized_chirp (a : F2) (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    IsNormalized (chirp a ψ) := by
  simp only [IsNormalized, chirp, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  exact hψ

private lemma polar (a u v x : F2) :
    quad a (x + u) + dot v x + -quad a x = quad a u + dot (v + slope a u) x := by
  calc
    _ = quad a u + (dot v x + (3 * 2) * dot (slope a u) x) := by
      simp [quad, slope, pair, dot, Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma norm_chirp (a : F2) (ψ : F2 → ℂ) (u v : F2) :
    ‖W (chirp a ψ) u v‖ = ‖W ψ u (v + slope a u)‖ := by
  have hw : W (chirp a ψ) u v = ω ^ (quad a u).val * W ψ u (v + slope a u) := by
    unfold W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he := congrArg (fun z : ZMod 5 => ω ^ z.val) (polar a u v x)
    simp only [omega_pow_add] at he
    simp only [chirp, star_mul, star_omega_pow, neg_neg]
    linear_combination star (ψ (x + u)) * ψ x * he
  rw [hw, norm_mul, norm_pow, norm_omega, one_pow, one_mul]

private lemma purity_chirp (a : F2) (ψ : F2 → ℂ) : purity (chirp a ψ) = purity ψ := by
  unfold purity
  congr 1
  change (∑ u : F2, ∑ v : F2, ‖W (chirp a ψ) u v‖ ^ 4) = ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4
  simp_rw [norm_chirp]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight (slope a u))
    (fun v => ‖W ψ u (v + slope a u)‖ ^ 4) (fun v => ‖W ψ u v‖ ^ 4) fun _ => rfl

open Finset

-- The vertical axis and the 25 graphs decompose all nonidentity labels.
private lemma spread (f : F2 → F2 → ℝ) :
    (∑ v ∈ univ.erase (0 : F2), f 0 v) +
      (∑ a : F2, ∑ u ∈ univ.erase (0 : F2), f u (slope a u)) =
    (∑ u : F2, ∑ v : F2, f u v) - f 0 0 := by
  have graphs : (∑ a : F2, ∑ u ∈ univ.erase (0 : F2), f u (slope a u)) =
      ∑ u ∈ univ.erase (0 : F2), ∑ v : F2, f u v := by
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    exact Fintype.sum_equiv (Equiv.ofBijective _ (slope_bijective u (mem_erase.mp hu).1))
      (fun a => f u (slope a u)) (f u) fun _ => rfl
  rw [graphs, ← add_sum_erase _ (fun u => ∑ v : F2, f u v) (mem_univ (0 : F2)),
    ← add_sum_erase _ (f 0) (mem_univ (0 : F2))]
  ring

private noncomputable def dev (ψ : F2 → ℂ) (u v : F2) : ℝ :=
  (‖W ψ u v‖ ^ 2 - 1/26)^2

private lemma total (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ u : F2, ∑ v : F2, dev ψ u v) - dev ψ 0 0 =
      25 * (purity ψ - 1/13) := by
  have he (u v : F2) :
      dev ψ u v = ‖W ψ u v‖ ^ 4 - (1/13) * ‖W ψ u v‖ ^ 2 + 1/676 := by
    unfold dev
    ring
  have h0 : dev ψ 0 0 = (1 - 1/26)^2 := by rw [dev, W_zero_zero ψ hn, one_pow]
  have hp : purity ψ = (1/25) * ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4 := rfl
  rw [h0, hp]
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_W_sq_total ψ hn]
  simp only [sum_const, card_univ, card_F2, nsmul_eq_mul]
  push_cast
  ring

private lemma vertical (a : F2) (ψ : F2 → ℂ) (v : F2) :
    dev (qft (chirp a ψ)) 0 v = dev ψ v (slope a v) := by
  unfold dev
  rw [W_qft, norm_mul, norm_pow, norm_omega, one_pow, one_mul, neg_zero, norm_chirp, zero_add]

private lemma select_axis (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∃ φ, IsNormalized φ ∧ purity φ = purity ψ ∧
      (∑ v ∈ univ.erase (0 : F2), dev φ 0 v) ≤ 25/26 * (purity ψ - 1/13) := by
  let B := 25/26 * (purity ψ - 1/13)
  by_contra h
  have bad (φ : F2 → ℂ) (hφ : IsNormalized φ) (hp : purity φ = purity ψ) :
      B < ∑ v ∈ univ.erase (0 : F2), dev φ 0 v :=
    lt_of_not_ge (fun le => h ⟨φ, hφ, hp, le⟩)
  have hg (a : F2) : B < ∑ v ∈ univ.erase (0 : F2), dev ψ v (slope a v) := by
    have h' := bad (qft (chirp a ψ)) (isNormalized_qft _ (isNormalized_chirp a ψ hn))
      ((purity_qft _).trans (purity_chirp a ψ))
    simpa only [vertical] using h'
  have hl := add_lt_add (bad ψ hn rfl)
    (sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset F2).Nonempty) (fun a _ => hg a))
  rw [spread, total ψ hn, sum_const, card_univ, card_F2, nsmul_eq_mul] at hl
  dsimp [B] at hl
  linarith

end AxisBound

open AxisBound

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3.H1 := by
  intro ψ hn
  obtain ⟨φ, hφ, hp, hd⟩ := select_axis ψ hn
  exact ⟨φ, hφ, hp, sum_W_sq_total φ hφ, hd⟩
