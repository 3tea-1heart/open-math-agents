import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1

-- Credits: @derek1403 (R1 support-size split), @justinehler (Fourier, Gowers-U2, 26-MUB, and
-- partial-trace purity infrastructure from R1.H2.R1 and R1.H3.R1), and Tomas Correia (Zenodo
-- 25349492, Dec 2026: Theorem 2 explicit projective local minimality via the compressed/uncompressed
-- Gram identity and exact Z[sqrt(5)] cosine-histogram Hessian verification, strengthened here to
-- cover BOTH p=5 cubic-phase Clifford orbits x^3+xy^2 and x^3+xy^2+y^3 with uniform Hessian
-- constant 56/625 and radius t <= 1/16, plus Theorem 3 lifted to all GL(2,5) directions).
--
-- Substantive reduction of two-ququint-maximal-stabilizer-entropy.R1.H3.R1.H2 (19 <= |supp psi| <= 25):
-- 1. Proves the exact uncompressed Gram / rectangle identity purity(z) = sum_{a,t} ||R(z,a,t)||^2,
--    yielding GL(2,5) linear invariance, diagonal quadratic+linear phase invariance, and scaling
--    homogeneity purity(c * z) = ||c||^8 * purity(z).
-- 2. Lifts Correia Theorem 3 from coordinate axes to ALL GL(2,5) directions (all 6 SL(2,5)
--    line foliations), discharging all rotated conditional-stabilizer / cubic-phase states.
-- 3. Formalizes and strengthens Correia Theorem 2 to BOTH p=5 cubic-phase Clifford orbits
--    phi_0(x,y) = (1/5) omega^(x^3 + x*y^2) and phi_1(x,y) = (1/5) omega^(x^3 + x*y^2 + y^3):
--    proves the exact Gram deviation identity P(z) - (49/625) N^4 = ||E||_F^2 - (2 N^2 / 25) ||u||^2,
--    certifies the exact Z[sqrt(5)] 2x2 Hessian bound (56/625) t^2 <= ||L||_F^2 - (2/25) ||u_1||^2
--    for BOTH orbits by decidable integer arithmetic, proves remainder control for t <= 1/16,
--    and classifies all 240 nondegenerate homogeneous cubics over F_5 into the two GL(2,5) orbits
--    via their anisotropic Hessian discriminant (disc in {2, 3}), discharging the full projective
--    neighborhood ||<phi, psi>||^2 >= 256/257 around all 240 * 625 = 150,000 cubic-phase states.
-- 4. Splits the remaining extremal dense core into H1 (19 <= |supp| <= 21), H2 (22 <= |supp| <= 24),
--    and H3 (|supp| = 25).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H2_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

/-! ### Part 1: Basic F2, character, and rectangle-identity infrastructure -/

private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b

private lemma pair_zero : pair 0 0 = (0 : F2) := by
  funext i; fin_cases i <;> rfl

private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl

private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

private lemma pair_inj {a b c d : ZMod 5} (h : pair a b = pair c d) : a = c ∧ b = d :=
  ⟨congrFun h 0, congrFun h 1⟩

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl

private lemma card_F2 : Fintype.card F2 = 25 := by
  simp [F2]

private lemma card_univ_erase_zero : (Finset.univ.erase (0 : F2)).card = 24 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F2)), Finset.card_univ, card_F2]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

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

private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma omega_pow_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, omega_pow_mod, pow_add]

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

private lemma omega_pow_re_im (k : ℕ) :
    (ω ^ k).re = Real.cos ((k : ℝ) * (2 * Real.pi / 5)) ∧
    (ω ^ k).im = Real.sin ((k : ℝ) * (2 * Real.pi / 5)) := by
  have h1 : ω ^ k = Complex.exp ((((k : ℝ) * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
    unfold ω
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h1]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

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

private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]
  ring

private lemma dot_add (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp only [dot, Fin.sum_univ_two, Pi.add_apply]
  ring

private lemma dot_neg_left (v x : F2) : dot (-v) x = -dot v x := by
  simp only [dot, Fin.sum_univ_two, Pi.neg_apply]
  ring

private lemma parseval_zmod (h : ZMod 5 → ℂ) :
    (∑ v : ZMod 5, ‖∑ a : ZMod 5, h a * ω ^ (v * a).val‖ ^ 2) = 5 * ∑ a : ZMod 5, ‖h a‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp_rw [hnorm]
  calc (∑ v : ZMod 5, (∑ a : ZMod 5, h a * ω ^ (v * a).val) *
          star (∑ b : ZMod 5, h b * ω ^ (v * b).val))
      = ∑ v : ZMod 5, ∑ a : ZMod 5, ∑ b : ZMod 5,
          h a * star (h b) * ω ^ (v * (a - b)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul]
        have hsub : v * a + -(v * b) = v * (a - b) := by ring
        calc h a * ω ^ (v * a).val * (star (ω ^ (v * b).val) * star (h b))
            = h a * star (h b) * (ω ^ (v * a).val * ω ^ (-(v * b)).val) := by
              rw [star_omega_pow]; ring
          _ = h a * star (h b) * ω ^ (v * (a - b)).val := by
              rw [← omega_pow_add, hsub]
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, h a * star (h b) * (∑ v : ZMod 5, ω ^ (v * (a - b)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, h a * star (h b) * (if a - b = 0 then (5 : ℂ) else 0) := by
        simp_rw [sum_omega_zmod]
    _ = 5 * ∑ a : ZMod 5, h a * star (h a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro b _ hne
          have hsub : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        · intro ha; exact absurd (Finset.mem_univ a) ha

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

private noncomputable def Rrect (z : F2 → ℂ) (a t : F2) : ℂ :=
  ∑ x : F2, z x * z (x + a + t) * star (z (x + a)) * star (z (x + t))

private noncomputable def Wop (ψ : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x

private lemma norm_sq_Wop_eq (z : F2 → ℂ) (u v : F2) :
    ((‖Wop z u v‖ ^ 2 : ℝ) : ℂ) = ∑ t : F2, Rrect z u t * ω ^ (dot (-v) t).val := by
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  unfold Wop
  calc (∑ x : F2, star (z (x + u)) * ω ^ (dot v x).val * z x) *
        star (∑ y : F2, star (z (y + u)) * ω ^ (dot v y).val * z y)
      = ∑ x : F2, ∑ y : F2,
          z x * z (y + u) * star (z (x + u)) * star (z y) * ω ^ (dot v (x - y)).val := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul, star_mul, star_star, star_omega_pow]
        calc star (z (x + u)) * ω ^ (dot v x).val * z x *
              (star (z y) * (ω ^ (-dot v y).val * z (y + u)))
            = z x * z (y + u) * star (z (x + u)) * star (z y) *
                (ω ^ (dot v x).val * ω ^ (-dot v y).val) := by ring
          _ = z x * z (y + u) * star (z (x + u)) * star (z y) * ω ^ (dot v (x - y)).val := by
              rw [← omega_pow_add, dot_sub]
    _ = ∑ x : F2, ∑ t : F2,
          z x * z (x + u + t) * star (z (x + u)) * star (z (x + t)) * ω ^ (dot (-v) t).val := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft x).symm _ _ fun y => ?_
        have hsymm : (Equiv.addLeft x).symm y = -x + y := by
          apply (Equiv.addLeft x).injective
          simp only [Equiv.apply_symm_apply, Equiv.coe_addLeft]
          abel
        rw [hsymm]
        have h1 : x + (-x + y) = y := by abel
        have h2 : x + u + (-x + y) = y + u := by abel
        have h3 : dot (-v) (-x + y) = dot v (x - y) := by
          rw [dot_neg_left]
          simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
          ring
        rw [h1, h2, h3]
    _ = ∑ t : F2, Rrect z u t * ω ^ (dot (-v) t).val := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold Rrect
        rw [Finset.sum_mul]

/-- Exact rectangle identity: `purity z = sum_{a, t} ||Rrect z a t||^2` for any `z : F2 -> C`. -/
private lemma purity_eq_sum_Rrect (z : F2 → ℂ) :
    purity z = ∑ a : F2, ∑ t : F2, ‖Rrect z a t‖ ^ 2 := by
  unfold purity
  change (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, ‖Wop z u v‖ ^ 4 =
    ∑ a : F2, ∑ t : F2, ‖Rrect z a t‖ ^ 2
  have hinner : ∀ u : F2, ∑ v : F2, ‖Wop z u v‖ ^ 4 = 25 * ∑ t : F2, ‖Rrect z u t‖ ^ 2 := by
    intro u
    have h4 : ∀ v : F2, ‖Wop z u v‖ ^ 4 = ‖∑ t : F2, Rrect z u t * ω ^ (dot (-v) t).val‖ ^ 2 := by
      intro v
      rw [← norm_sq_Wop_eq z u v, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      ring
    simp_rw [h4]
    have hneg :
        (∑ v : F2, ‖∑ t : F2, Rrect z u t * ω ^ (dot (-v) t).val‖ ^ 2) =
          ∑ v : F2, ‖∑ t : F2, Rrect z u t * ω ^ (dot v t).val‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg F2) _ _ fun _ => rfl
    rw [hneg, parseval_F2]
  simp_rw [hinner, ← Finset.mul_sum]
  ring

private lemma purity_smul (c : ℂ) (z : F2 → ℂ) :
    purity (fun x => c * z x) = ‖c‖ ^ 8 * purity z := by
  rw [purity_eq_sum_Rrect, purity_eq_sum_Rrect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hR : Rrect (fun x => c * z x) a t = ((‖c‖ ^ 4 : ℝ) : ℂ) * Rrect z a t := by
    unfold Rrect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_mul, star_mul]
    calc c * z x * (c * z (x + a + t)) * (star (z (x + a)) * star c) * (star (z (x + t)) * star c)
        = (c * star c) * (c * star c) * (z x * z (x + a + t) * star (z (x + a)) * star (z (x + t))) := by ring
      _ = ((‖c‖ ^ 4 : ℝ) : ℂ) * (z x * z (x + a + t) * star (z (x + a)) * star (z (x + t))) := by
          rw [hc]; push_cast; ring
  rw [hR, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

private lemma purity_quad_phase (q0 q1 q2 l0 l1 : ZMod 5) (z : F2 → ℂ) :
    purity (fun x => ω ^ (q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val * z x) =
      purity z := by
  let q : F2 → ZMod 5 := fun x =>
    q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1
  rw [purity_eq_sum_Rrect, purity_eq_sum_Rrect]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  have hR : Rrect (fun x => ω ^ (q x).val * z x) a t =
      ω ^ (2 * q0 * a 0 * t 0 + q1 * (a 0 * t 1 + a 1 * t 0) + 2 * q2 * a 1 * t 1).val *
        Rrect z a t := by
    unfold Rrect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul, star_mul, star_omega_pow, star_omega_pow]
    have hq : q x + q (x + a + t) + (-q (x + a)) + (-q (x + t)) =
        2 * q0 * a 0 * t 0 + q1 * (a 0 * t 1 + a 1 * t 0) + 2 * q2 * a 1 * t 1 := by
      dsimp only [q, Pi.add_apply]; ring
    calc ω ^ (q x).val * z x * (ω ^ (q (x + a + t)).val * z (x + a + t)) *
          (star (z (x + a)) * ω ^ (-q (x + a)).val) * (star (z (x + t)) * ω ^ (-q (x + t)).val)
        = (ω ^ (q x).val * ω ^ (q (x + a + t)).val * ω ^ (-q (x + a)).val * ω ^ (-q (x + t)).val) *
            (z x * z (x + a + t) * star (z (x + a)) * star (z (x + t))) := by ring
      _ = ω ^ (q x + q (x + a + t) + (-q (x + a)) + (-q (x + t))).val *
            (z x * z (x + a + t) * star (z (x + a)) * star (z (x + t))) := by
          rw [← omega_pow_add, ← omega_pow_add, ← omega_pow_add]
      _ = ω ^ (2 * q0 * a 0 * t 0 + q1 * (a 0 * t 1 + a 1 * t 0) + 2 * q2 * a 1 * t 1).val *
            (z x * z (x + a + t) * star (z (x + a)) * star (z (x + t))) := by rw [hq]
  rw [hR, norm_mul, norm_pow, norm_omega, one_pow, one_mul]

private def linMap (m00 m01 m10 m11 : ZMod 5) (x : F2) : F2 :=
  pair (m00 * x 0 + m01 * x 1) (m10 * x 0 + m11 * x 1)

private lemma linMap_add (m00 m01 m10 m11 : ZMod 5) (x y : F2) :
    linMap m00 m01 m10 m11 (x + y) = linMap m00 m01 m10 m11 x + linMap m00 m01 m10 m11 y := by
  funext i; fin_cases i <;> simp [linMap, pair] <;> ring

private def linEquiv (m00 m01 m10 m11 : ZMod 5) (hdet : m00 * m11 - m01 * m10 ≠ 0) : F2 ≃ F2 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d := m00 * m11 - m01 * m10
  let inv := d⁻¹
  refine
    { toFun := linMap m00 m01 m10 m11
      invFun := linMap (inv * m11) (inv * (-m01)) (inv * (-m10)) (inv * m00)
      left_inv := ?_
      right_inv := ?_ }
  · intro x; funext i; fin_cases i
    · change inv * m11 * (m00 * x 0 + m01 * x 1) + inv * (-m01) * (m10 * x 0 + m11 * x 1) = x 0
      have h1 : inv * m11 * (m00 * x 0 + m01 * x 1) + inv * (-m01) * (m10 * x 0 + m11 * x 1) =
          (inv * d) * x 0 := by dsimp only [d]; ring
      rw [h1, inv_mul_cancel₀ hdet, one_mul]
    · change inv * (-m10) * (m00 * x 0 + m01 * x 1) + inv * m00 * (m10 * x 0 + m11 * x 1) = x 1
      have h1 : inv * (-m10) * (m00 * x 0 + m01 * x 1) + inv * m00 * (m10 * x 0 + m11 * x 1) =
          (inv * d) * x 1 := by dsimp only [d]; ring
      rw [h1, inv_mul_cancel₀ hdet, one_mul]
  · intro x; funext i; fin_cases i
    · change m00 * (inv * m11 * x 0 + inv * (-m01) * x 1) +
        m01 * (inv * (-m10) * x 0 + inv * m00 * x 1) = x 0
      have h1 : m00 * (inv * m11 * x 0 + inv * (-m01) * x 1) +
          m01 * (inv * (-m10) * x 0 + inv * m00 * x 1) = (inv * d) * x 0 := by dsimp only [d]; ring
      rw [h1, inv_mul_cancel₀ hdet, one_mul]
    · change m10 * (inv * m11 * x 0 + inv * (-m01) * x 1) +
        m11 * (inv * (-m10) * x 0 + inv * m00 * x 1) = x 1
      have h1 : m10 * (inv * m11 * x 0 + inv * (-m01) * x 1) +
          m11 * (inv * (-m10) * x 0 + inv * m00 * x 1) = (inv * d) * x 1 := by dsimp only [d]; ring
      rw [h1, inv_mul_cancel₀ hdet, one_mul]

private lemma isNormalized_comp_lin (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (m00 m01 m10 m11 : ZMod 5) (hdet : m00 * m11 - m01 * m10 ≠ 0) :
    IsNormalized (fun x => ψ (linMap m00 m01 m10 m11 x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv (linEquiv m00 m01 m10 m11 hdet)
    (fun x => ‖ψ (linMap m00 m01 m10 m11 x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl

private lemma purity_comp_lin (z : F2 → ℂ)
    (m00 m01 m10 m11 : ZMod 5) (hdet : m00 * m11 - m01 * m10 ≠ 0) :
    purity (fun x => z (linMap m00 m01 m10 m11 x)) = purity z := by
  let e := linEquiv m00 m01 m10 m11 hdet
  rw [purity_eq_sum_Rrect, purity_eq_sum_Rrect]
  have hR : ∀ a t : F2, Rrect (fun x => z (e x)) a t = Rrect z (e a) (e t) := by
    intro a t
    unfold Rrect
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change z (e x) * z (e (x + a + t)) * star (z (e (x + a))) * star (z (e (x + t))) =
      z (e x) * z (e x + e a + e t) * star (z (e x + e a)) * star (z (e x + e t))
    have hadd : ∀ u v : F2, e (u + v) = e u + e v := fun u v => linMap_add m00 m01 m10 m11 u v
    rw [hadd, hadd, hadd]
  change (∑ a : F2, ∑ t : F2, ‖Rrect (fun x => z (e x)) a t‖ ^ 2) =
    ∑ a : F2, ∑ t : F2, ‖Rrect z a t‖ ^ 2
  simp_rw [hR]
  exact Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun _ => rfl

/-! ### Part 2: Correia Theorem 3 lifted to all GL(2,5) directions -/

private noncomputable def P2 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2

private noncomputable def autocorr (ψ : F2 → ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2

private noncomputable def Q (ψ : F2 → ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2

private noncomputable def ac (g : F2 → ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)

private lemma autocorr_zero (ψ : F2 → ℂ) : autocorr ψ 0 = P2 ψ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_zero]; ring

private lemma autocorr_sum (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, autocorr ψ u) = 1 := by
  calc ∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
      = ∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := Finset.sum_comm
    _ = ∑ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2) * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ x : F2, 1 * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; rw [← hψ]
        exact Fintype.sum_equiv (Equiv.addLeft x)
          (fun u => ‖ψ (x + u)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
    _ = 1 := by simp_rw [one_mul]; exact hψ

private lemma Rrect_eq_ac (ψ : F2 → ℂ) (u h : F2) :
    Rrect ψ u h = star (ac (fun x => star (ψ (x + u)) * ψ x) h) := by
  unfold Rrect ac
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  simp only [star_mul, star_star]
  have h1 : x + h + u = x + u + h := by abel
  rw [h1]
  ring

private lemma Rrect_zero_right (ψ : F2 → ℂ) (u : F2) :
    Rrect ψ u 0 = ((autocorr ψ u : ℝ) : ℂ) := by
  unfold Rrect autocorr
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_zero, add_zero, Complex.ofReal_mul]
  have hn : ∀ w : ℂ, w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ψ x * ψ (x + u) * star (ψ (x + u)) * star (ψ x)
      = (ψ (x + u) * star (ψ (x + u))) * (ψ x * star (ψ x)) := by ring
    _ = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [hn, hn]

private lemma Rrect_zero_left (ψ : F2 → ℂ) (t : F2) :
    Rrect ψ 0 t = ((autocorr ψ t : ℝ) : ℂ) := by
  unfold Rrect autocorr
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_zero, Complex.ofReal_mul]
  have hn : ∀ w : ℂ, w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ψ x * ψ (x + t) * star (ψ x) * star (ψ (x + t))
      = (ψ (x + t) * star (ψ (x + t))) * (ψ x * star (ψ x)) := by ring
    _ = ((‖ψ (x + t)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [hn, hn]

private lemma purity_eq_gowers (ψ : F2 → ℂ) :
    purity ψ = Q ψ +
      ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
        ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
  rw [purity_eq_sum_Rrect]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
  have hu0 : (∑ t : F2, ‖Rrect ψ 0 t‖ ^ 2) = P2 ψ ^ 2 + ∑ t ∈ Finset.univ.erase (0 : F2), autocorr ψ t ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
    have hnorm : ∀ t : F2, ‖Rrect ψ 0 t‖ ^ 2 = autocorr ψ t ^ 2 := fun t => by
      rw [Rrect_zero_left, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm, autocorr_zero]
  have hunz : ∀ u ∈ Finset.univ.erase (0 : F2),
      (∑ t : F2, ‖Rrect ψ u t‖ ^ 2) =
        autocorr ψ u ^ 2 + ∑ t ∈ Finset.univ.erase (0 : F2),
          ‖ac (fun x => star (ψ (x + u)) * ψ x) t‖ ^ 2 := by
    intro u _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
    have h0 : ‖Rrect ψ u 0‖ ^ 2 = autocorr ψ u ^ 2 := by
      rw [Rrect_zero_right, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by rw [Rrect_eq_ac, norm_star]
  rw [hu0, Finset.sum_congr rfl hunz, Finset.sum_add_distrib]
  unfold Q; ring

private lemma purity_ge_Q (ψ : F2 → ℂ) : Q ψ ≤ purity ψ := by
  rw [purity_eq_gowers]
  linarith [Finset.sum_nonneg fun (u : F2) (_ : u ∈ Finset.univ.erase (0 : F2)) =>
    Finset.sum_nonneg fun (h : F2) (_ : h ∈ Finset.univ.erase (0 : F2)) =>
      sq_nonneg ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖]

private lemma sum_sq_le_sq_sum_nonneg {α : Type*} (T : Finset α) (w : α → ℝ)
    (hw : ∀ x ∈ T, 0 ≤ w x) :
    ∑ x ∈ T, w x ^ 2 ≤ (∑ x ∈ T, w x) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ x ∈ s, 0 ≤ w x := fun x hx => hw x (Finset.mem_insert_of_mem hx)
    have hsum_nn : 0 ≤ ∑ x ∈ s, w x := Finset.sum_nonneg hws
    have hih := ih hws
    nlinarith [mul_nonneg hwa hsum_nn]

private lemma parseval_histogram (I : Finset (ZMod 5)) (w : ZMod 5 → ℝ)
    (hw : ∀ x ∈ I, 0 ≤ w x) (F : ZMod 5 → ZMod 5) :
    5 * (∑ x ∈ I, w x ^ 2) - (∑ x ∈ I, w x) ^ 2 ≤
      ∑ s ∈ Finset.univ.erase (0 : ZMod 5), ‖∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val‖ ^ 2 := by
  let h : ZMod 5 → ℂ := fun r => ∑ x ∈ I.filter (fun x => F x = r), (w x : ℂ)
  have hrew : ∀ s : ZMod 5,
      (∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val) = ∑ r : ZMod 5, h r * ω ^ (s * r).val := by
    intro s
    rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := (Finset.univ : Finset (ZMod 5)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [h]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have htot : ∑ s : ZMod 5, ‖∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val‖ ^ 2 =
      5 * ∑ r : ZMod 5, ‖h r‖ ^ 2 := by
    simp_rw [hrew]; exact parseval_zmod h
  have hs0 : ‖∑ x ∈ I, (w x : ℂ) * ω ^ ((0 : ZMod 5) * F x).val‖ ^ 2 = (∑ x ∈ I, w x) ^ 2 := by
    have heq : (∑ x ∈ I, (w x : ℂ) * ω ^ ((0 : ZMod 5) * F x).val) = ((∑ x ∈ I, w x : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun x _ => by simp
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg hw)]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun s : ZMod 5 => ‖∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val‖ ^ 2) (Finset.mem_univ (0 : ZMod 5))
  rw [hs0, htot] at hsplit
  have hhr_ge : ∑ x ∈ I, w x ^ 2 ≤ ∑ r : ZMod 5, ‖h r‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := (Finset.univ : Finset (ZMod 5)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun r _ => ?_
    have hreal : h r = ((∑ x ∈ I.filter (fun x => F x = r), w x : ℝ) : ℂ) := by
      dsimp only [h]; push_cast; rfl
    have hnn : 0 ≤ ∑ x ∈ I.filter (fun x => F x = r), w x :=
      Finset.sum_nonneg fun x hx => hw x (Finset.mem_filter.mp hx).1
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact sum_sq_le_sq_sum_nonneg _ w fun x hx => hw x (Finset.mem_filter.mp hx).1
  linarith

private lemma ac_psi_symm (ψ : F2 → ℂ) (u h : F2) :
    ac (fun x => star (ψ (x + u)) * ψ x) h = ac (fun x => star (ψ (x + h)) * ψ x) u := by
  unfold ac
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  have hadd : x + h + u = x + u + h := by abel
  rw [star_mul, star_mul, star_star, star_star, hadd]; ring

private lemma star_prod4_phase (a b : ℂ) (e₁ e₂ e₃ e₄ : ZMod 5) :
    star ((1 / 5 : ℂ) * a * ω ^ e₁.val) * ((1 / 5 : ℂ) * a * ω ^ e₂.val) *
      star (star ((1 / 5 : ℂ) * b * ω ^ e₃.val) * ((1 / 5 : ℂ) * b * ω ^ e₄.val)) =
    (1 / 625 : ℂ) * (((‖b‖ ^ 2 : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) *
      ω ^ (-e₁ + e₂ + e₃ - e₄).val := by
  have hstar15 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
  have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [star_mul, star_star, hstar15, star_omega_pow, neg_neg]
  have hsub : -e₁ + e₂ + e₃ - e₄ = -e₁ + e₂ + e₃ + -e₄ := by ring
  calc (ω ^ (-e₁).val * (star a * (1 / 5 : ℂ)) * ((1 / 5 : ℂ) * a * ω ^ e₂.val)) *
        (ω ^ (-e₄).val * (star b * (1 / 5 : ℂ)) * ((1 / 5 : ℂ) * b * ω ^ e₃.val))
      = (1 / 625 : ℂ) * ((star b * b) * (star a * a)) *
          (ω ^ (-e₁).val * ω ^ e₂.val * ω ^ e₃.val * ω ^ (-e₄).val) := by ring
    _ = (1 / 625 : ℂ) * (((‖b‖ ^ 2 : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) *
          ω ^ (-e₁ + e₂ + e₃ - e₄).val := by
        rw [ha, hb, ← omega_pow_add, ← omega_pow_add, ← omega_pow_add, hsub]

private lemma moment_fourth_ge_cube (ρ : ZMod 5 → ℝ) (hnn : ∀ x, 0 ≤ ρ x)
    (hsum : ∑ x : ZMod 5, ρ x = 5) (V : ℝ) (hsum2 : ∑ x : ZMod 5, ρ x ^ 2 = 5 * (1 + V))
    (hV : 0 ≤ V) :
    (1 + V) ^ 3 ≤ (1 / 5 : ℝ) * ∑ x : ZMod 5, ρ x ^ 4 := by
  have h1 : (∑ x : ZMod 5, ρ x ^ 2) ^ 2 ≤ (∑ x : ZMod 5, ρ x) * (∑ x : ZMod 5, ρ x ^ 3) := by
    have h0 : 0 ≤ ∑ x : ZMod 5, ∑ y : ZMod 5, ρ x * ρ y * (ρ x - ρ y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hnn x) (hnn y)) (sq_nonneg _)
    have hexp : (∑ x : ZMod 5, ∑ y : ZMod 5, ρ x * ρ y * (ρ x - ρ y) ^ 2) =
        2 * (∑ x : ZMod 5, ρ x) * (∑ x : ZMod 5, ρ x ^ 3) - 2 * (∑ x : ZMod 5, ρ x ^ 2) ^ 2 := by
      have hterm : ∀ x y : ZMod 5,
          ρ x * ρ y * (ρ x - ρ y) ^ 2 = ρ x ^ 3 * ρ y - 2 * (ρ x ^ 2 * ρ y ^ 2) + ρ x * ρ y ^ 3 :=
        fun x y => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have h2 : (∑ x : ZMod 5, ρ x ^ 3) ^ 2 ≤ (∑ x : ZMod 5, ρ x ^ 2) * (∑ x : ZMod 5, ρ x ^ 4) := by
    have h0 : 0 ≤ ∑ x : ZMod 5, ∑ y : ZMod 5, ρ x ^ 2 * ρ y ^ 2 * (ρ x - ρ y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hexp : (∑ x : ZMod 5, ∑ y : ZMod 5, ρ x ^ 2 * ρ y ^ 2 * (ρ x - ρ y) ^ 2) =
        2 * (∑ x : ZMod 5, ρ x ^ 2) * (∑ x : ZMod 5, ρ x ^ 4) - 2 * (∑ x : ZMod 5, ρ x ^ 3) ^ 2 := by
      have hterm : ∀ x y : ZMod 5,
          ρ x ^ 2 * ρ y ^ 2 * (ρ x - ρ y) ^ 2 =
            ρ x ^ 4 * ρ y ^ 2 - 2 * (ρ x ^ 3 * ρ y ^ 3) + ρ x ^ 2 * ρ y ^ 4 :=
        fun x y => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  rw [hsum, hsum2] at h1; rw [hsum2] at h2
  have h1' : 5 * (1 + V) ^ 2 ≤ ∑ x : ZMod 5, ρ x ^ 3 := by nlinarith
  have hpos : 0 < 5 * (1 + V) := by linarith
  have hsq : (5 * (1 + V) ^ 2) ^ 2 ≤ (∑ x : ZMod 5, ρ x ^ 3) ^ 2 := by nlinarith
  nlinarith

private lemma condStabX_Q_lb (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (ρ : ZMod 5 → ℝ) (V : ℝ)
    (hnorm_ψ : ∀ x : F2, ‖ψ x‖ ^ 2 = (1 / 25 : ℝ) * ρ (x 0))
    (hρ2_sum : ∑ x : ZMod 5, ρ x ^ 2 = 5 * (1 + V)) :
    49 - 2 * V + (23 / 2 : ℝ) * V ^ 2 ≤ 625 * Q ψ := by
  have hautocorr_vert : ∀ s : ZMod 5, autocorr ψ (pair 0 s) = (1 + V) / 25 := by
    intro s; unfold autocorr; simp_rw [hnorm_ψ]
    have h0 : ∀ x : F2, (x + pair 0 s) 0 = x 0 := fun x => by simp [pair]
    simp_rw [h0]
    rw [Fintype.sum_equiv f2Equiv
      (fun x => (1 / 25 : ℝ) * ρ (x 0) * ((1 / 25 : ℝ) * ρ (x 0)))
      (fun p : ZMod 5 × ZMod 5 => (1 / 625 : ℝ) * ρ p.1 ^ 2) (fun x => by simp [f2Equiv]; ring),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hρ2_sum]; ring
  have hP2_eq : P2 ψ = (1 + V) / 25 := by
    rw [← autocorr_zero, ← pair_zero, hautocorr_vert 0]
  let VertNz : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun s => pair 0 s)
  let NonVert : Finset F2 := Finset.univ.filter fun u : F2 => u 0 ≠ 0
  have hinj : Set.InjOn (fun s : ZMod 5 => pair 0 s) ↑(Finset.univ.erase (0 : ZMod 5)) :=
    fun s _ t _ h => (pair_inj h).2
  have hVert_card : VertNz.card = 4 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card 5]
  have hdisj : Disjoint VertNz NonVert := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨s, _, rfl⟩
    exact (Finset.mem_filter.mp hu2).2 rfl
  have hunion : Finset.univ.erase (0 : F2) = VertNz ∪ NonVert := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      VertNz, NonVert, Finset.mem_image, Finset.mem_filter, true_and]
    constructor
    · intro hu0
      by_cases h0 : u 0 = 0
      · left; refine ⟨u 1, ?_, ?_⟩
        · intro h1; apply hu0; funext i; fin_cases i <;> assumption
        · rw [← h0, pair_eta]
      · exact Or.inr h0
    · rintro (⟨s, hs0, rfl⟩ | h0)
      · intro h; exact hs0 (pair_inj (h.trans pair_zero.symm)).2
      · intro h; rw [h] at h0; exact h0 rfl
  have hNonVert_card : NonVert.card = 20 := by
    have h := card_univ_erase_zero
    rw [hunion, Finset.card_union_of_disjoint hdisj, hVert_card] at h; omega
  have hVert_sum1 : ∑ u ∈ VertNz, autocorr ψ u = 4 * ((1 + V) / 25) := by
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod 5), autocorr ψ (pair 0 s) =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod 5), ((1 + V) / 25) :=
      Finset.sum_congr rfl fun s _ => hautocorr_vert s
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card 5, nsmul_eq_mul]; norm_num
  have hVert_sum2 : ∑ u ∈ VertNz, autocorr ψ u ^ 2 = 4 * ((1 + V) / 25) ^ 2 := by
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod 5), autocorr ψ (pair 0 s) ^ 2 =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod 5), ((1 + V) / 25) ^ 2 :=
      Finset.sum_congr rfl fun s _ => by rw [hautocorr_vert s]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card 5, nsmul_eq_mul]; norm_num
  have hNonVert_sum1 : ∑ u ∈ NonVert, autocorr ψ u = (4 - V) / 5 := by
    have htot := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
    rw [autocorr_zero, autocorr_sum ψ hψ, hP2_eq, hunion, Finset.sum_union hdisj, hVert_sum1] at htot
    linarith
  have hcs : (∑ u ∈ NonVert, autocorr ψ u) ^ 2 ≤
      (NonVert.card : ℝ) * ∑ u ∈ NonVert, autocorr ψ u ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hNonVert_sum1, hNonVert_card] at hcs
  have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [h20] at hcs
  have hQeq : Q ψ = P2 ψ ^ 2 + 2 * ((∑ u ∈ VertNz, autocorr ψ u ^ 2) +
      ∑ u ∈ NonVert, autocorr ψ u ^ 2) := by unfold Q; rw [hunion, Finset.sum_union hdisj]
  rw [hQeq, hP2_eq, hVert_sum2]; nlinarith

private lemma condStabX_case_zero (ψ : F2 → ℂ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (V : ℝ)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ ((0 : ZMod 5) * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val)
    (hρ_sum : ∑ x : ZMod 5, ‖g x‖ ^ 2 = 5)
    (hρ2_sum : ∑ x : ZMod 5, (‖g x‖ ^ 2) ^ 2 = 5 * (1 + V))
    (hV_nn : 0 ≤ V) :
    4 * ((1 + V) ^ 3 - (1 + V) ^ 2) ≤ 625 * (purity ψ - Q ψ) := by
  let ρ : ZMod 5 → ℝ := fun x => ‖g x‖ ^ 2
  let VSet : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun s => pair 0 s)
  have hinjV : Set.InjOn (fun s : ZMod 5 => pair 0 s) ↑(Finset.univ.erase (0 : ZMod 5)) :=
    fun s _ t _ h => (pair_inj h).2
  have hVsub : VSet ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; exact (Finset.mem_erase.mp hs).1 (pair_inj (h0.trans pair_zero.symm)).2
  have hdrop : ∑ u ∈ VSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 ≤
      purity ψ - Q ψ := by
    rw [purity_eq_gowers ψ, add_sub_cancel_left]
    refine le_trans (Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hVsub fun _ _ _ => sq_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg hVsub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hac_vert : ∀ s t : ZMod 5,
      ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t) =
        (1 / 125 : ℂ) * ∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A x).val := by
    intro s t; unfold ac
    rw [Fintype.sum_equiv f2Equiv
      (fun X => star (ψ (X + pair 0 t + pair 0 s)) * ψ (X + pair 0 t) *
        star (star (ψ (X + pair 0 s)) * ψ X))
      (fun p : ZMod 5 × ZMod 5 =>
        (1 / 625 : ℂ) * ((ρ p.1 ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A p.1).val)]
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by push_cast; ring
    · intro X
      have hX1 : (X + pair 0 s) 0 = X 0 ∧ (X + pair 0 s) 1 = X 1 + s := by simp [pair]
      have hX2 : (X + pair 0 t) 0 = X 0 ∧ (X + pair 0 t) 1 = X 1 + t := by simp [pair]
      have hX3 : (X + pair 0 t + pair 0 s) 0 = X 0 ∧ (X + pair 0 t + pair 0 s) 1 = X 1 + t + s := by
        simp [pair]
      rw [hform (X + pair 0 t + pair 0 s), hform (X + pair 0 t), hform (X + pair 0 s), hform X,
        hX1.1, hX1.2, hX2.1, hX2.2, hX3.1, hX3.2, star_prod4_phase]
      have hexp :
          -(0 * (X 1 + t + s) ^ 3 + A (X 0) * (X 1 + t + s) ^ 2 + B (X 0) * (X 1 + t + s)) +
          (0 * (X 1 + t) ^ 3 + A (X 0) * (X 1 + t) ^ 2 + B (X 0) * (X 1 + t)) +
          (0 * (X 1 + s) ^ 3 + A (X 0) * (X 1 + s) ^ 2 + B (X 0) * (X 1 + s)) -
          (0 * (X 1) ^ 3 + A (X 0) * (X 1) ^ 2 + B (X 0) * (X 1)) =
          (-2 * s * t) * A (X 0) := by ring
      rw [hexp]; simp only [f2Equiv, Equiv.coe_fn_mk, ρ]; push_cast; ring
  have hinner_s : ∀ s ∈ Finset.univ.erase (0 : ZMod 5),
      (1 / 5 : ℝ) * (∑ x : ZMod 5, ρ x ^ 4) - (1 + V) ^ 2 ≤
        625 * ∑ t ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t)‖ ^ 2 := by
    intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have h2s0 : (-2 : ZMod 5) * s ≠ 0 := by
      have hm2 : (-2 : ZMod 5) ≠ 0 := by decide
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact mul_ne_zero hm2 hs0
    have hterm : ∀ t : ZMod 5,
        625 * ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t)‖ ^ 2 =
          (1 / 25 : ℝ) * ‖∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A x).val‖ ^ 2 := by
      intro t; rw [hac_vert s t, norm_mul, mul_pow]
      have h125 : ‖(1 / 125 : ℂ)‖ ^ 2 = (1 / 15625 : ℝ) := by norm_num
      rw [h125]; ring
    rw [Finset.mul_sum (a := (625 : ℝ)), Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum]
    have hbij :
        (∑ t ∈ Finset.univ.erase (0 : ZMod 5),
          ‖∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A x).val‖ ^ 2) =
        ∑ r ∈ Finset.univ.erase (0 : ZMod 5),
          ‖∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ (r * A x).val‖ ^ 2 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      refine Finset.sum_bij (fun t _ => (-2 * s) * t) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        exact Finset.mem_erase.mpr ⟨mul_ne_zero h2s0 (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩
      · intro t₁ _ t₂ _ h; exact mul_left_cancel₀ h2s0 h
      · intro r hr
        refine ⟨(-2 * s)⁻¹ * r,
          Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero h2s0) (Finset.mem_erase.mp hr).1, Finset.mem_univ _⟩,
          ?_⟩
        rw [← mul_assoc, mul_inv_cancel₀ h2s0, one_mul]
    rw [hbij]
    have hhist := parseval_histogram Finset.univ (fun x => ρ x ^ 2) (fun _ _ => sq_nonneg _) A
    have hpow4 : (∑ x : ZMod 5, (ρ x ^ 2) ^ 2) = ∑ x : ZMod 5, ρ x ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hpow4, hρ2_sum] at hhist; linarith
  have hsum_V : 4 * ((1 / 5 : ℝ) * (∑ x : ZMod 5, ρ x ^ 4) - (1 + V) ^ 2) ≤
      625 * (purity ψ - Q ψ) := by
    have hsum_le := Finset.sum_le_sum hinner_s
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card 5, nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
    have hrew : (∑ u ∈ VSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod 5), ∑ t ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t)‖ ^ 2 := by
      rw [Finset.sum_image hinjV]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_image hinjV
    have h4 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at hsum_le; linarith
  have hmom := moment_fourth_ge_cube ρ (fun _ => sq_nonneg _) hρ_sum V hρ2_sum hV_nn
  linarith

private lemma condStabX_ac_mixed (ψ : F2 → ℂ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val)
    (s : ZMod 5) (hs : s ≠ 0) (τ t : ZMod 5) :
    ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t) =
      (1 / 125 : ℂ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod 5 => 3 * κ * t + A (x + τ) - A x = 0),
        ((‖g x‖ ^ 2 * ‖g (x + τ)‖ ^ 2 : ℝ) : ℂ) *
          ω ^ (s * (-3 * κ * t ^ 2 - 2 * t * A (x + τ) - (B (x + τ) - B x))).val := by
  unfold ac
  rw [Fintype.sum_equiv f2Equiv
    (fun X => star (ψ (X + pair τ t + pair 0 s)) * ψ (X + pair τ t) *
      star (star (ψ (X + pair 0 s)) * ψ X))
    (fun p : ZMod 5 × ZMod 5 =>
      (1 / 625 : ℂ) * ((‖g p.1‖ ^ 2 * ‖g (p.1 + τ)‖ ^ 2 : ℝ) : ℂ) *
        ω ^ (-(3 * κ * s ^ 2 * t + s ^ 2 * (A (p.1 + τ) - A p.1)) +
          s * (-3 * κ * t ^ 2 - 2 * t * A (p.1 + τ) - (B (p.1 + τ) - B p.1))).val *
        ω ^ (p.2 * (-2 * s * (3 * κ * t + A (p.1 + τ) - A p.1))).val)]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_omega_zmod]
    have hiff : ∀ x : ZMod 5,
        (-2 * s * (3 * κ * t + A (x + τ) - A x) = 0) ↔
          (3 * κ * t + A (x + τ) - A x = 0) := by
      intro x
      have hm2 : (-2 : ZMod 5) ≠ 0 := by decide
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h2s : (-2 : ZMod 5) * s ≠ 0 := mul_ne_zero hm2 hs
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left h2s, fun h => by rw [h, mul_zero]⟩
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 3 * κ * t + A (x + τ) - A x = 0
    · have hx' : -2 * s * (3 * κ * t + A (x + τ) - A x) = 0 := (hiff x).mpr hx
      rw [if_pos hx', if_pos hx]
      have hs2 : -(3 * κ * s ^ 2 * t + s ^ 2 * (A (x + τ) - A x)) = 0 := by
        linear_combination -s ^ 2 * hx
      rw [hs2, zero_add]; ring
    · have hx' : ¬ (-2 * s * (3 * κ * t + A (x + τ) - A x) = 0) := mt (hiff x).mp hx
      rw [if_neg hx', if_neg hx, mul_zero]
  · intro X
    have hX1 : (X + pair 0 s) 0 = X 0 ∧ (X + pair 0 s) 1 = X 1 + s := by simp [pair]
    have hX2 : (X + pair τ t) 0 = X 0 + τ ∧ (X + pair τ t) 1 = X 1 + t := by simp [pair]
    have hX3 : (X + pair τ t + pair 0 s) 0 = X 0 + τ ∧ (X + pair τ t + pair 0 s) 1 = X 1 + t + s := by
      simp [pair]
    rw [hform (X + pair τ t + pair 0 s), hform (X + pair τ t), hform (X + pair 0 s), hform X,
      hX1.1, hX1.2, hX2.1, hX2.2, hX3.1, hX3.2, star_prod4_phase]
    have hexp :
        -(κ * (X 1 + t + s) ^ 3 + A (X 0 + τ) * (X 1 + t + s) ^ 2 + B (X 0 + τ) * (X 1 + t + s)) +
        (κ * (X 1 + t) ^ 3 + A (X 0 + τ) * (X 1 + t) ^ 2 + B (X 0 + τ) * (X 1 + t)) +
        (κ * (X 1 + s) ^ 3 + A (X 0) * (X 1 + s) ^ 2 + B (X 0) * (X 1 + s)) -
        (κ * (X 1) ^ 3 + A (X 0) * (X 1) ^ 2 + B (X 0) * (X 1)) =
        (-(3 * κ * s ^ 2 * t + s ^ 2 * (A (X 0 + τ) - A (X 0))) +
          s * (-3 * κ * t ^ 2 - 2 * t * A (X 0 + τ) - (B (X 0 + τ) - B (X 0)))) +
        X 1 * (-2 * s * (3 * κ * t + A (X 0 + τ) - A (X 0))) := by ring
    rw [hexp, omega_pow_add]; simp only [f2Equiv, Equiv.coe_fn_mk]; push_cast; ring

private lemma condStabX_case_nz (ψ : F2 → ℂ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5) (hκ : κ ≠ 0) (V : ℝ)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val)
    (hρ_sum : ∑ x : ZMod 5, ‖g x‖ ^ 2 = 5)
    (hρ2_sum : ∑ x : ZMod 5, (‖g x‖ ^ 2) ^ 2 = 5 * (1 + V))
    (hVlt : V < (4 / 23 : ℝ)) :
    (441 / 200 : ℝ) * V - (1 / 2 : ℝ) * V ^ 2 ≤ 625 * (purity ψ - Q ψ) := by
  let ρ : ZMod 5 → ℝ := fun x => ‖g x‖ ^ 2
  have hρ_nn : ∀ x : ZMod 5, 0 ≤ ρ x := fun x => sq_nonneg _
  let VSet : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun s => pair 0 s)
  let NVSet : Finset F2 := Finset.univ.filter fun u : F2 => u 0 ≠ 0
  have hinjV : Set.InjOn (fun s : ZMod 5 => pair 0 s) ↑(Finset.univ.erase (0 : ZMod 5)) :=
    fun s _ t _ h => (pair_inj h).2
  have hVsub : VSet ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; exact (Finset.mem_erase.mp hs).1 (pair_inj (h0.trans pair_zero.symm)).2
  have hNVsub : NVSet ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; rw [h0] at hu; exact (Finset.mem_filter.mp hu).2 rfl
  have hdisj_VNV : Disjoint VSet NVSet := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨s, _, rfl⟩
    exact (Finset.mem_filter.mp h2).2 rfl
  have hdouble :
      2 * (∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) ≤
        purity ψ - Q ψ := by
    rw [purity_eq_gowers ψ, add_sub_cancel_left]
    have h1 : ∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 ≤
        ∑ u ∈ VSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hNVsub fun _ _ _ => sq_nonneg _
    have h2 : ∑ u ∈ NVSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 ≤
        ∑ u ∈ NVSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hVsub fun _ _ _ => sq_nonneg _
    have hsym : ∑ u ∈ NVSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 =
        ∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun h _ => ?_
      rw [ac_psi_symm]
    have hunion_le : (∑ u ∈ VSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) +
        (∑ u ∈ NVSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) ≤
        ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
          ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
      rw [← Finset.sum_union hdisj_VNV]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hVsub hNVsub)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let H : ZMod 5 → ZMod 5 → ℝ := fun τ x => ρ x * ρ (x + τ)
  have hH_nn : ∀ τ x : ZMod 5, 0 ≤ H τ x := fun τ x => mul_nonneg (hρ_nn x) (hρ_nn (x + τ))
  have hvar_tau : ∀ τ : ZMod 5,
      (1 / 5 : ℝ) * (∑ x : ZMod 5, H τ x ^ 2) - (1 / 25 : ℝ) * (∑ x : ZMod 5, H τ x) ^ 2 ≤
        625 * ∑ t : ZMod 5, ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 := by
    intro τ
    let I : ZMod 5 → Finset (ZMod 5) := fun t =>
      Finset.univ.filter (fun x : ZMod 5 => 3 * κ * t + A (x + τ) - A x = 0)
    have hper_t : ∀ t : ZMod 5,
        (1 / 5 : ℝ) * (∑ x ∈ I t, H τ x ^ 2) - (1 / 25 : ℝ) * (∑ x ∈ I t, H τ x) ^ 2 ≤
          625 * ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
            ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 := by
      intro t
      let Ft : ZMod 5 → ZMod 5 := fun x => -3 * κ * t ^ 2 - 2 * t * A (x + τ) - (B (x + τ) - B x)
      have hrew : ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 =
          (1 / 15625 : ℝ) * ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
            ‖∑ x ∈ I t, ((H τ x : ℝ) : ℂ) * ω ^ (s * Ft x).val‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
        rw [condStabX_ac_mixed ψ g A B κ hform s (Finset.mem_erase.mp hs).1 τ t, norm_mul, mul_pow]
        have h125 : ‖(1 / 125 : ℂ)‖ ^ 2 = (1 / 15625 : ℝ) := by norm_num
        rw [h125]
      rw [hrew]
      have hhist := parseval_histogram (I t) (H τ) (fun x _ => hH_nn τ x) Ft
      linarith
    have h3κ : (3 : ZMod 5) * κ ≠ 0 := by
      have h3 : (3 : ZMod 5) ≠ 0 := by decide
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact mul_ne_zero h3 hκ
    let tOf : ZMod 5 → ZMod 5 := fun x => -((3 * κ)⁻¹ * (A (x + τ) - A x))
    have hI_eq : ∀ t : ZMod 5, I t = Finset.univ.filter (fun x : ZMod 5 => tOf x = t) := by
      intro t; ext x; simp only [I, tOf, Finset.mem_filter, Finset.mem_univ, true_and]
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      constructor
      · intro h
        have h1 : 3 * κ * t = -(A (x + τ) - A x) := by linear_combination h
        calc -((3 * κ)⁻¹ * (A (x + τ) - A x))
            = (3 * κ)⁻¹ * (-(A (x + τ) - A x)) := by ring
          _ = (3 * κ)⁻¹ * (3 * κ * t) := by rw [← h1]
          _ = ((3 * κ)⁻¹ * (3 * κ)) * t := by ring
          _ = t := by rw [inv_mul_cancel₀ h3κ, one_mul]
      · intro h; rw [← h]
        calc 3 * κ * -((3 * κ)⁻¹ * (A (x + τ) - A x)) + A (x + τ) - A x
            = -((3 * κ * (3 * κ)⁻¹) * (A (x + τ) - A x)) + (A (x + τ) - A x) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ h3κ, one_mul]; ring
    have hsum_sq_eq : ∑ t : ZMod 5, ∑ x ∈ I t, H τ x ^ 2 = ∑ x : ZMod 5, H τ x ^ 2 := by
      simp_rw [hI_eq]; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hsum_lin_eq : ∑ t : ZMod 5, ∑ x ∈ I t, H τ x = ∑ x : ZMod 5, H τ x := by
      simp_rw [hI_eq]; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hsq_le : ∑ t : ZMod 5, (∑ x ∈ I t, H τ x) ^ 2 ≤ (∑ x : ZMod 5, H τ x) ^ 2 := by
      rw [← hsum_lin_eq]
      exact sum_sq_le_sq_sum_nonneg Finset.univ (fun t => ∑ x ∈ I t, H τ x)
        fun t _ => Finset.sum_nonneg fun x _ => hH_nn τ x
    have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hper_t t
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_sq_eq] at hsum_t
    linarith
  have hmixed_eq :
      (∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) =
        ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), ∑ t : ZMod 5, ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 := by
    rw [Finset.sum_image hinjV, Finset.sum_comm]
    have hNV_sum : ∀ f : F2 → ℝ,
        (∑ h ∈ NVSet, f h) = ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), ∑ t : ZMod 5, f (pair τ t) := by
      intro f; rw [← Finset.sum_product']
      refine Finset.sum_bij (fun h _ => (h 0, h 1)) ?_ ?_ ?_ ?_
      · intro h hh
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, Finset.mem_univ _⟩,
          Finset.mem_univ _⟩
      · intro a _ b _ hab
        have h0 : a 0 = b 0 := congrArg Prod.fst hab
        have h1 : a 1 = b 1 := congrArg Prod.snd hab
        funext i; fin_cases i <;> assumption
      · intro p hp
        refine ⟨pair p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1⟩, by ext <;> rfl⟩
      · intro h _; rw [pair_eta]
    exact hNV_sum _
  let μ : ZMod 5 → ℝ := fun τ => (1 / 5 : ℝ) * ∑ x : ZMod 5, H τ x
  have hvar_eq : ∀ τ : ZMod 5,
      (1 / 5 : ℝ) * (∑ x : ZMod 5, (H τ x - μ τ) ^ 2) =
        (1 / 5 : ℝ) * (∑ x : ZMod 5, H τ x ^ 2) - (1 / 25 : ℝ) * (∑ x : ZMod 5, H τ x) ^ 2 := by
    intro τ
    have hexp : ∀ x : ZMod 5, (H τ x - μ τ) ^ 2 = H τ x ^ 2 - 2 * μ τ * H τ x + μ τ ^ 2 :=
      fun x => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    dsimp only [μ]; ring
  have hsum_H : ∀ x : ZMod 5, ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), H τ x = ρ x * (5 - ρ x) := by
    intro x
    have htot : ∑ τ : ZMod 5, H τ x = 5 * ρ x := by
      have hrew : ∑ τ : ZMod 5, ρ x * ρ (x + τ) = ρ x * ∑ τ : ZMod 5, ρ (x + τ) := by
        rw [← Finset.mul_sum]
      have hshift : ∑ τ : ZMod 5, ρ (x + τ) = ∑ y : ZMod 5, ρ y :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      dsimp only [H]; rw [hrew, hshift, hρ_sum]; ring
    have hsp := Finset.add_sum_erase Finset.univ (fun τ => H τ x) (Finset.mem_univ (0 : ZMod 5))
    have h0 : H 0 x = ρ x ^ 2 := by dsimp only [H]; rw [add_zero]; ring
    linarith
  have hsum_μ : ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), μ τ = 4 - V := by
    dsimp only [μ]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [hsum_H]
    have hterm : ∀ x : ZMod 5, ρ x * (5 - ρ x) = 5 * ρ x - ρ x ^ 2 := fun x => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hρ_sum, hρ2_sum]; ring
  have hconv :
      (1 / 20 : ℝ) * (∑ x : ZMod 5, (ρ x * (5 - ρ x) - (4 - V)) ^ 2) ≤
        ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), (1 / 5 : ℝ) * (∑ x : ZMod 5, (H τ x - μ τ) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hper_x : ∀ x : ZMod 5,
        (ρ x * (5 - ρ x) - (4 - V)) ^ 2 ≤
          4 * ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), (H τ x - μ τ) ^ 2 := by
      intro x
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase (0 : ZMod 5))
        (f := fun τ => H τ x - μ τ)
      rw [Finset.sum_sub_distrib, hsum_H x, hsum_μ,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card 5] at hcs
      have h4 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
      rw [h4] at hcs; exact hcs
    have hsum_x := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hper_x x
    rw [← Finset.mul_sum] at hsum_x; linarith
  let f : ZMod 5 → ℝ := fun x => ρ x - 1
  have hf_sum : ∑ x : ZMod 5, f x = 0 := by
    dsimp only [f]; rw [Finset.sum_sub_distrib, hρ_sum]; simp [ZMod.card]
  have hf_sq : ∑ x : ZMod 5, f x ^ 2 = 5 * V := by
    have hexp : ∀ x : ZMod 5, f x ^ 2 = ρ x ^ 2 - 2 * ρ x + 1 := fun x => by dsimp only [f]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hρ_sum, hρ2_sum]; simp [ZMod.card]; ring
  have hf_le : ∀ x : ZMod 5, f x ≤ (9 / 10 : ℝ) := by
    intro x
    have hsum_ex : ∑ y ∈ Finset.univ.erase x, f y = -f x := by
      have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x); linarith
    have hsq_ex : ∑ y ∈ Finset.univ.erase x, f y ^ 2 = 5 * V - f x ^ 2 := by
      have h := Finset.add_sum_erase Finset.univ (fun y => f y ^ 2) (Finset.mem_univ x); linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase x) (f := f)
    rw [hsum_ex, hsq_ex, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, ZMod.card 5] at hcs
    norm_num at hcs
    have hfx2 : f x ^ 2 ≤ 4 * V := by linarith
    nlinarith
  have hcore : (441 / 20 : ℝ) * V - 5 * V ^ 2 ≤
      ∑ x : ZMod 5, (ρ x * (5 - ρ x) - (4 - V)) ^ 2 := by
    have hid : ∀ x : ZMod 5,
        (ρ x * (5 - ρ x) - (4 - V)) ^ 2 =
          f x ^ 2 * (3 - f x) ^ 2 + 6 * V * f x - 2 * V * f x ^ 2 + V ^ 2 := fun x => by
      dsimp only [f]; ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    rw [hf_sum, hf_sq]
    have hlb_sum : (441 / 100 : ℝ) * (∑ x : ZMod 5, f x ^ 2) ≤
        ∑ x : ZMod 5, f x ^ 2 * (3 - f x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 : (21 / 10 : ℝ) ≤ 3 - f x := by linarith [hf_le x]
      have h3sq : (441 / 100 : ℝ) ≤ (3 - f x) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (f x)]
    rw [hf_sq] at hlb_sum; nlinarith
  have hsum_var : ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), (1 / 5 : ℝ) * (∑ x : ZMod 5, (H τ x - μ τ) ^ 2) ≤
      625 * (∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) := by
    rw [hmixed_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [hvar_eq τ]; exact hvar_tau τ
  linarith

private lemma purity_ge_of_condStabX (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let ρ : ZMod 5 → ℝ := fun x => ‖g x‖ ^ 2
  have hnorm_ψ : ∀ x : F2, ‖ψ x‖ ^ 2 = (1 / 25 : ℝ) * ρ (x 0) := by
    intro x
    rw [hform x, norm_mul, norm_mul, norm_pow, norm_omega, one_pow, mul_one, mul_pow]
    have h15 : ‖(1 / 5 : ℂ)‖ ^ 2 = (1 / 25 : ℝ) := by norm_num
    rw [h15]
  have hρ_sum : ∑ x : ZMod 5, ρ x = 5 := by
    have h1 : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hψ
    simp_rw [hnorm_ψ] at h1
    rw [Fintype.sum_equiv f2Equiv
      (fun x => (1 / 25 : ℝ) * ρ (x 0))
      (fun p : ZMod 5 × ZMod 5 => (1 / 25 : ℝ) * ρ p.1) (fun _ => rfl),
      Fintype.sum_prod_type] at h1
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul] at h1
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1; linarith
  let V : ℝ := (1 / 5 : ℝ) * (∑ x : ZMod 5, ρ x ^ 2) - 1
  have hρ2_sum : ∑ x : ZMod 5, ρ x ^ 2 = 5 * (1 + V) := by dsimp only [V]; linarith
  have hV_nn : 0 ≤ V := by
    have h0 : 0 ≤ ∑ x : ZMod 5, (ρ x - 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ x : ZMod 5, (ρ x - 1) ^ 2) =
        (∑ x : ZMod 5, ρ x ^ 2) - 2 * (∑ x : ZMod 5, ρ x) + 5 := by
      have hterm : ∀ x : ZMod 5, (ρ x - 1) ^ 2 = ρ x ^ 2 - 2 * ρ x + 1 := fun x => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [ZMod.card]
    linarith
  have hQ_lb := condStabX_Q_lb ψ hψ ρ V hnorm_ψ hρ2_sum
  by_cases hκ : κ = 0
  · subst hκ
    have h0 := condStabX_case_zero ψ g A B V hform hρ_sum hρ2_sum hV_nn
    nlinarith
  · by_cases hVge : (4 / 23 : ℝ) ≤ V
    · have hpQ := purity_ge_Q ψ; nlinarith
    · push Not at hVge
      have hnz := condStabX_case_nz ψ g A B κ hκ V hform hρ_sum hρ2_sum hVge
      nlinarith

private lemma purity_ge_of_condStabGL (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (m00 m01 m10 m11 : ZMod 5) (hdet : m00 * m11 - m01 * m10 ≠ 0)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (m00 * x 0 + m01 * x 1) *
      ω ^ (κ * (m10 * x 0 + m11 * x 1) ^ 3 + A (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1) ^ 2 +
        B (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1)).val) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := linEquiv m00 m01 m10 m11 hdet
  let d := m00 * m11 - m01 * m10
  let inv := d⁻¹
  have hdet_inv : (inv * m11) * (inv * m00) - (inv * (-m01)) * (inv * (-m10)) ≠ 0 := by
    have h1 : (inv * m11) * (inv * m00) - (inv * (-m01)) * (inv * (-m10)) = inv ^ 2 * d := by
      dsimp only [d]; ring
    rw [h1]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hdet)) hdet
  let ψ' : F2 → ℂ := fun y => ψ (linMap (inv * m11) (inv * (-m01)) (inv * (-m10)) (inv * m00) y)
  have hnorm' : IsNormalized ψ' := isNormalized_comp_lin ψ hψ _ _ _ _ hdet_inv
  have hp' : purity ψ' = purity ψ := purity_comp_lin ψ _ _ _ _ hdet_inv
  rw [← hp']
  refine purity_ge_of_condStabX ψ' hnorm' g A B κ fun y => ?_
  have hback : linMap m00 m01 m10 m11 (e.symm y) = y := e.apply_symm_apply y
  have h0 : m00 * (e.symm y) 0 + m01 * (e.symm y) 1 = y 0 := congrFun hback 0
  have h1 : m10 * (e.symm y) 0 + m11 * (e.symm y) 1 = y 1 := congrFun hback 1
  change ψ (e.symm y) = _
  rw [hform (e.symm y), h0, h1]

/-! ### Part 3: Correia Theorem 2 strengthened to BOTH p=5 cubic-phase Clifford orbits -/

private def cubicExp (t : ZMod 5) (x : F2) : ZMod 5 :=
  (x 0) ^ 3 + x 0 * (x 1) ^ 2 + t * (x 1) ^ 3

private noncomputable def cubicState (t : ZMod 5) (x : F2) : ℂ :=
  (1 / 5 : ℂ) * ω ^ (cubicExp t x).val

private def Bmap (t : ZMod 5) (a j : F2) : F2 :=
  pair (a 0 * j 0 + 2 * a 1 * j 1) (2 * a 0 * j 1 + 2 * a 1 * j 0 + t * a 1 * j 1)

private def Cconst (t : ZMod 5) (a j : F2) : ZMod 5 :=
  3 * (a 0) ^ 2 * j 0 + 3 * a 0 * (j 0) ^ 2 +
  a 0 * (j 1) ^ 2 + 2 * a 0 * a 1 * j 1 + j 0 * (a 1) ^ 2 + 2 * j 0 * a 1 * j 1 +
  t * (3 * (a 1) ^ 2 * j 1 + 3 * a 1 * (j 1) ^ 2)

private lemma cubicExp_diff2 (t : ZMod 5) (x a j : F2) :
    cubicExp t x + cubicExp t (x + a + j) - cubicExp t (x + a) - cubicExp t (x + j) =
      dot (Bmap t a j) x + Cconst t a j := by
  have h6 : (6 : ZMod 5) = 1 := by decide
  simp only [cubicExp, dot, Bmap, Cconst, pair, Fin.sum_univ_two, Pi.add_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  linear_combination (a 0 * j 0 * x 0 + t * a 1 * j 1 * x 1) * h6

private def detB (t : ZMod 5) (a : F2) : ZMod 5 :=
  2 * (a 0) ^ 2 + t * a 0 * a 1 + (a 1) ^ 2

private lemma detB_ne_zero (t : ZMod 5) (ht : t = 0 ∨ t = 1) (a : F2) (ha : a ≠ 0) :
    detB t a ≠ 0 := by
  have hdec : ∀ t0 : ZMod 5, (t0 = 0 ∨ t0 = 1) → ∀ x y : ZMod 5,
      (x ≠ 0 ∨ y ≠ 0) → 2 * x ^ 2 + t0 * x * y + y ^ 2 ≠ 0 := by decide
  have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra h; push Not at h; apply ha; funext i; fin_cases i <;> [exact h.1; exact h.2]
  exact hdec t ht (a 0) (a 1) hne

private def jOf (t : ZMod 5) (a b : F2) : F2 :=
  let d := detB t a
  let inv := d * d * d
  pair (inv * ((2 * a 0 + t * a 1) * b 0 - 2 * a 1 * b 1))
       (inv * (-2 * a 1 * b 0 + a 0 * b 1))

private lemma zmod5_pow4_eq_one (x : ZMod 5) (hx : x ≠ 0) : x * x * x * x = 1 := by
  have h : ∀ y : ZMod 5, y ≠ 0 → y * y * y * y = 1 := by decide
  exact h x hx

private lemma Bmap_jOf (t : ZMod 5) (ht : t = 0 ∨ t = 1) (a b : F2) (ha : a ≠ 0) :
    Bmap t a (jOf t a b) = b := by
  have hdet : detB t a ≠ 0 := detB_ne_zero t ht a ha
  set inv := detB t a * detB t a * detB t a
  have hinv : inv * detB t a = 1 := zmod5_pow4_eq_one (detB t a) hdet
  funext i; fin_cases i
  · change a 0 * (inv * ((2 * a 0 + t * a 1) * b 0 - 2 * a 1 * b 1)) +
      2 * a 1 * (inv * (-2 * a 1 * b 0 + a 0 * b 1)) = b 0
    have h4 : (-4 : ZMod 5) = 1 := by decide
    have halg : a 0 * (inv * ((2 * a 0 + t * a 1) * b 0 - 2 * a 1 * b 1)) +
        2 * a 1 * (inv * (-2 * a 1 * b 0 + a 0 * b 1)) =
        (inv * detB t a) * b 0 := by
      dsimp only [detB]; linear_combination inv * (a 1) ^ 2 * b 0 * h4
    rw [halg, hinv, one_mul]
  · change 2 * a 0 * (inv * (-2 * a 1 * b 0 + a 0 * b 1)) +
      2 * a 1 * (inv * ((2 * a 0 + t * a 1) * b 0 - 2 * a 1 * b 1)) +
      t * a 1 * (inv * (-2 * a 1 * b 0 + a 0 * b 1)) = b 1
    have h4 : (-4 : ZMod 5) = 1 := by decide
    have halg : 2 * a 0 * (inv * (-2 * a 1 * b 0 + a 0 * b 1)) +
        2 * a 1 * (inv * ((2 * a 0 + t * a 1) * b 0 - 2 * a 1 * b 1)) +
        t * a 1 * (inv * (-2 * a 1 * b 0 + a 0 * b 1)) =
        (inv * detB t a) * b 1 := by
      dsimp only [detB]; linear_combination inv * (a 1) ^ 2 * b 1 * h4
    rw [halg, hinv, one_mul]

private lemma jOf_Bmap (t : ZMod 5) (ht : t = 0 ∨ t = 1) (a j : F2) (ha : a ≠ 0) :
    jOf t a (Bmap t a j) = j := by
  have hdet : detB t a ≠ 0 := detB_ne_zero t ht a ha
  set inv := detB t a * detB t a * detB t a
  have hinv : inv * detB t a = 1 := zmod5_pow4_eq_one (detB t a) hdet
  funext i; fin_cases i
  · change inv * ((2 * a 0 + t * a 1) * (a 0 * j 0 + 2 * a 1 * j 1) -
      2 * a 1 * (2 * a 0 * j 1 + 2 * a 1 * j 0 + t * a 1 * j 1)) = j 0
    have h4 : (-4 : ZMod 5) = 1 := by decide
    have halg : inv * ((2 * a 0 + t * a 1) * (a 0 * j 0 + 2 * a 1 * j 1) -
        2 * a 1 * (2 * a 0 * j 1 + 2 * a 1 * j 0 + t * a 1 * j 1)) =
        (inv * detB t a) * j 0 := by
      dsimp only [detB]; linear_combination inv * (a 1) ^ 2 * j 0 * h4
    rw [halg, hinv, one_mul]
  · change inv * (-2 * a 1 * (a 0 * j 0 + 2 * a 1 * j 1) +
      a 0 * (2 * a 0 * j 1 + 2 * a 1 * j 0 + t * a 1 * j 1)) = j 1
    have h4 : (-4 : ZMod 5) = 1 := by decide
    have halg : inv * (-2 * a 1 * (a 0 * j 0 + 2 * a 1 * j 1) +
        a 0 * (2 * a 0 * j 1 + 2 * a 1 * j 0 + t * a 1 * j 1)) =
        (inv * detB t a) * j 1 := by
      dsimp only [detB]; linear_combination inv * (a 1) ^ 2 * j 1 * h4
    rw [halg, hinv, one_mul]

private lemma Bmap_ne_zero (t : ZMod 5) (ht : t = 0 ∨ t = 1) (a j : F2)
    (ha : a ≠ 0) (hj : j ≠ 0) : Bmap t a j ≠ 0 := by
  intro h0
  have h := jOf_Bmap t ht a j ha
  rw [h0] at h
  have hj0 : jOf t a 0 = 0 := by funext i; fin_cases i <;> simp [jOf, pair]
  exact hj (h.symm.trans hj0)

private lemma jOf_ne_zero (t : ZMod 5) (ht : t = 0 ∨ t = 1) (a b : F2)
    (ha : a ≠ 0) (hb : b ≠ 0) : jOf t a b ≠ 0 := by
  intro h0
  have h := Bmap_jOf t ht a b ha
  rw [h0] at h
  have hb0 : Bmap t a 0 = 0 := by funext i; fin_cases i <;> simp [Bmap, pair]
  exact hb (h.symm.trans hb0)

private lemma jOf_symm (t : ZMod 5) (a j : F2) : Bmap t a j = Bmap t j a := by
  funext i; fin_cases i <;> simp [Bmap, pair] <;> ring

private lemma jOf_invol (t : ZMod 5) (ht : t = 0 ∨ t = 1) (a b : F2)
    (ha : a ≠ 0) (hb : b ≠ 0) : jOf t (jOf t a b) b = a := by
  have hj : jOf t a b ≠ 0 := jOf_ne_zero t ht a b ha hb
  have h1 : Bmap t (jOf t a b) a = b := by rw [jOf_symm, Bmap_jOf t ht a b ha]
  calc jOf t (jOf t a b) b = jOf t (jOf t a b) (Bmap t (jOf t a b) a) := by rw [h1]
    _ = a := jOf_Bmap t ht (jOf t a b) a hj

private lemma cos_two_pi_div_five :
    Real.cos (2 * Real.pi / 5) = (-1 + Real.sqrt 5) / 4 ∧
    Real.cos (4 * Real.pi / 5) = (-1 - Real.sqrt 5) / 4 := by
  have hgeom : (1 : ℂ) + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination omega_pow_five
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)
  have hre := congrArg Complex.re hgeom
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  have hr1 := (omega_pow_re_im 1).1
  have hr2 := (omega_pow_re_im 2).1
  have hr3 := (omega_pow_re_im 3).1
  have hr4 := (omega_pow_re_im 4).1
  simp only [pow_one, Nat.cast_one, one_mul] at hr1
  have hc3 : Real.cos ((3 : ℕ) * (2 * Real.pi / 5)) = Real.cos (4 * Real.pi / 5) := by
    have h : ((3 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 := by push_cast; ring
    rw [h, Real.cos_two_pi_sub]
  have hc4 : Real.cos ((4 : ℕ) * (2 * Real.pi / 5)) = Real.cos (2 * Real.pi / 5) := by
    have h : ((4 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 := by push_cast; ring
    rw [h, Real.cos_two_pi_sub]
  have hc2eq : ((2 : ℕ) : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by push_cast; ring
  rw [hr1, hr2, hr3, hr4, hc2eq, hc3, hc4] at hre
  have hdbl : Real.cos (4 * Real.pi / 5) = 2 * Real.cos (2 * Real.pi / 5) ^ 2 - 1 := by
    have h : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
    rw [h, Real.cos_two_mul]
  have hsq : (4 * Real.cos (2 * Real.pi / 5) + 1) ^ 2 = 5 := by nlinarith
  have hpos : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsqrt : 4 * Real.cos (2 * Real.pi / 5) + 1 = Real.sqrt 5 := by
    calc 4 * Real.cos (2 * Real.pi / 5) + 1
        = Real.sqrt ((4 * Real.cos (2 * Real.pi / 5) + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ = Real.sqrt 5 := by rw [hsq]
  constructor <;> linarith

private lemma cos_zmod_val (r : ZMod 5) :
    4 * Real.cos ((r.val : ℝ) * (2 * Real.pi / 5)) =
      if r = 0 then 4
      else if r = 1 ∨ r = 4 then -1 + Real.sqrt 5
      else -1 - Real.sqrt 5 := by
  have ⟨hc1, hc2⟩ := cos_two_pi_div_five
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    have : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    exact this r
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp
  · have hv : (1 : ZMod 5).val = 1 := by decide
    have hne : (1 : ZMod 5) ≠ 0 := by decide
    rw [hv, if_neg hne, if_pos (Or.inl rfl)]; push_cast; rw [one_mul]; linarith
  · have hv : (2 : ZMod 5).val = 2 := by decide
    have h : (2 : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by ring
    have hne : ¬((2 : ZMod 5) = 0) ∧ ¬((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 4) := by decide
    rw [hv, if_neg hne.1, if_neg hne.2]; push_cast; rw [h]; linarith
  · have hv : (3 : ZMod 5).val = 3 := by decide
    have h : (3 : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 := by ring
    have hne : ¬((3 : ZMod 5) = 0) ∧ ¬((3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 4) := by decide
    rw [hv, if_neg hne.1, if_neg hne.2]; push_cast; rw [h, Real.cos_two_pi_sub]; linarith
  · have hv : (4 : ZMod 5).val = 4 := by decide
    have h : (4 : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 := by ring
    have hne : (4 : ZMod 5) ≠ 0 := by decide
    rw [hv, if_neg hne, if_pos (Or.inr rfl)]; push_cast; rw [h, Real.cos_two_pi_sub]; linarith

private def z5Const (r : ZMod 5) : ℤ := if r = 0 then 4 else -1
private def z5Root (r : ZMod 5) : ℤ := if r = 0 then 0 else if r = 1 ∨ r = 4 then 1 else -1

private lemma cos_zmod_z5 (r : ZMod 5) :
    4 * Real.cos ((r.val : ℝ) * (2 * Real.pi / 5)) = (z5Const r : ℝ) + (z5Root r : ℝ) * Real.sqrt 5 := by
  rw [cos_zmod_val]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    have : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    exact this r
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp [z5Const, z5Root]
  · have hne : (1 : ZMod 5) ≠ 0 := by decide
    simp only [z5Const, z5Root, if_neg hne, true_or, ↓reduceIte]; push_cast; ring
  · have hne : ¬((2 : ZMod 5) = 0) ∧ ¬((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 4) := by decide
    simp only [z5Const, z5Root, if_neg hne.1, if_neg hne.2]; push_cast; ring
  · have hne : ¬((3 : ZMod 5) = 0) ∧ ¬((3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 4) := by decide
    simp only [z5Const, z5Root, if_neg hne.1, if_neg hne.2]; push_cast; ring
  · have hne : (4 : ZMod 5) ≠ 0 := by decide
    simp only [z5Const, z5Root, if_neg hne, or_true, ↓reduceIte]; push_cast; ring

private def ge0Z5 (a b : ℤ) : Bool :=
  if 0 ≤ a then (0 ≤ b) || (5 * b * b ≤ a * a)
  else (0 < b) && (a * a ≤ 5 * b * b)

private lemma ge0Z5_sound {a b : ℤ} (h : ge0Z5 a b = true) :
    0 ≤ (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold ge0Z5 at h
  split_ifs at h with ha
  · have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rcases Bool.or_eq_true_iff.mp h with hb | hsq
    · have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (of_decide_eq_true hb)
      nlinarith
    · have hsq' : (5 : ℝ) * (b : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
        have hz : 5 * b ^ 2 ≤ a ^ 2 := by linarith [of_decide_eq_true hsq]
        exact_mod_cast hz
      have hprod : ((a : ℝ) + (b : ℝ) * Real.sqrt 5) * ((a : ℝ) - (b : ℝ) * Real.sqrt 5) =
          (a : ℝ) ^ 2 - 5 * (b : ℝ) ^ 2 := by nlinarith
      by_cases hb0 : (0 : ℝ) ≤ b
      · nlinarith
      · push Not at hb0
        have hdiff_pos : 0 < (a : ℝ) - (b : ℝ) * Real.sqrt 5 := by nlinarith
        nlinarith
  · push Not at ha
    have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    rcases Bool.and_eq_true_iff.mp h with ⟨hb, hsq⟩
    have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (of_decide_eq_true hb)
    have hsq' : (a : ℝ) ^ 2 ≤ (5 : ℝ) * (b : ℝ) ^ 2 := by
      have hz : a ^ 2 ≤ 5 * b ^ 2 := by linarith [of_decide_eq_true hsq]
      exact_mod_cast hz
    have hdiff_neg : (a : ℝ) - (b : ℝ) * Real.sqrt 5 < 0 := by nlinarith
    nlinarith

private def allPairNZ : List (ZMod 5 × ZMod 5) :=
  ([(0 : ZMod 5), 1, 2, 3, 4].flatMap fun x =>
    ([(0 : ZMod 5), 1, 2, 3, 4].map fun y => (x, y))).filter fun p => decide (p.1 ≠ 0 ∨ p.2 ≠ 0)

private lemma sum_erase_zero_eq_list (f : F2 → ℤ) :
    (∑ a ∈ Finset.univ.erase (0 : F2), f a) = (allPairNZ.map fun p => f (pair p.1 p.2)).sum := by
  have hnd : (allPairNZ.map fun p => pair p.1 p.2).Nodup := by decide
  have hset : (allPairNZ.map fun p => pair p.1 p.2).toFinset = Finset.univ.erase (0 : F2) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨a0, a1⟩, hp, rfl⟩ h0
      have hne : a0 ≠ 0 ∨ a1 ≠ 0 := by
        have h1 : ∀ q ∈ allPairNZ, q.1 ≠ 0 ∨ q.2 ≠ 0 := by decide
        exact h1 (a0, a1) hp
      have h00 : a0 = 0 := congrFun h0 0
      have h01 : a1 = 0 := congrFun h0 1
      exact hne.elim (fun h => h h00) (fun h => h h01)
    · intro hx
      refine ⟨(x 0, x 1), ?_, ?_⟩
      · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra h; push Not at h; apply hx; funext i; fin_cases i <;> [exact h.1; exact h.2]
        have hmem : ∀ a0 a1 : ZMod 5, (a0 ≠ 0 ∨ a1 ≠ 0) → (a0, a1) ∈ allPairNZ := by decide
        exact hmem (x 0) (x 1) hne
      · funext i; fin_cases i <;> rfl
  rw [← hset, List.sum_toFinset _ hnd, List.map_map]; rfl

private def checkHessOrbList (t b0 b1 : ZMod 5) : Bool :=
  let b := pair b0 b1
  let u1 : ℤ := (allPairNZ.map fun p => z5Const (dot b (pair p.1 p.2 + jOf t (pair p.1 p.2) b))).sum
  let v1 : ℤ := (allPairNZ.map fun p => z5Root (dot b (pair p.1 p.2 + jOf t (pair p.1 p.2) b))).sum
  let u2 : ℤ := (allPairNZ.map fun p => z5Const (dot b (pair p.1 p.2 - jOf t (pair p.1 p.2) b))).sum
  let v2 : ℤ := (allPairNZ.map fun p => z5Root (dot b (pair p.1 p.2 - jOf t (pair p.1 p.2) b))).sum
  let a1 : ℤ := 48 + u1 + u2
  let b1' : ℤ := v1 + v2
  let us : ℤ := u2 - u1
  let vs : ℤ := v2 - v1
  let a2 : ℤ := (72 + u1 + u2) ^ 2 + 5 * (v1 + v2) ^ 2 - 576 - us ^ 2 - 5 * vs ^ 2
  let b2 : ℤ := 2 * (72 + u1 + u2) * (v1 + v2) - 2 * us * vs
  ge0Z5 a1 b1' && ge0Z5 a2 b2

private lemma checkHessOrbList_ok :
    ∀ t b0 b1 : ZMod 5, (t = 0 ∨ t = 1) → (b0 ≠ 0 ∨ b1 ≠ 0) → checkHessOrbList t b0 b1 = true := by
  decide

private def checkHessOrb (t : ZMod 5) (b : F2) : Bool :=
  let nz := Finset.univ.erase (0 : F2)
  let u1 : ℤ := ∑ a ∈ nz, z5Const (dot b (a + jOf t a b))
  let v1 : ℤ := ∑ a ∈ nz, z5Root (dot b (a + jOf t a b))
  let u2 : ℤ := ∑ a ∈ nz, z5Const (dot b (a - jOf t a b))
  let v2 : ℤ := ∑ a ∈ nz, z5Root (dot b (a - jOf t a b))
  let a1 : ℤ := 48 + u1 + u2
  let b1 : ℤ := v1 + v2
  let us : ℤ := u2 - u1
  let vs : ℤ := v2 - v1
  let a2 : ℤ := (72 + u1 + u2) ^ 2 + 5 * (v1 + v2) ^ 2 - 576 - us ^ 2 - 5 * vs ^ 2
  let b2 : ℤ := 2 * (72 + u1 + u2) * (v1 + v2) - 2 * us * vs
  ge0Z5 a1 b1 && ge0Z5 a2 b2

private lemma checkHessOrb_ok :
    ∀ t : ZMod 5, (t = 0 ∨ t = 1) → ∀ b : F2, b ≠ 0 → checkHessOrb t b = true := by
  intro t ht b hb
  have hne : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra h; push Not at h; apply hb; funext i; fin_cases i <;> [exact h.1; exact h.2]
  have hbp : pair (b 0) (b 1) = b := by funext i; fin_cases i <;> rfl
  have h := checkHessOrbList_ok t (b 0) (b 1) ht hne
  unfold checkHessOrbList at h; rw [hbp] at h
  unfold checkHessOrb
  simp only [sum_erase_zero_eq_list]
  exact h

private lemma cubic_hess_2x2 (t : ZMod 5) (ht : t = 0 ∨ t = 1) (b : F2) (hb : b ≠ 0) :
    let nz := Finset.univ.erase (0 : F2)
    let C := ∑ a ∈ nz, Real.cos (((dot b a).val : ℝ) * (2 * Real.pi / 5)) *
      Real.cos (((dot b (jOf t a b)).val : ℝ) * (2 * Real.pi / 5))
    let S := ∑ a ∈ nz, Real.sin (((dot b a).val : ℝ) * (2 * Real.pi / 5)) *
      Real.sin (((dot b (jOf t a b)).val : ℝ) * (2 * Real.pi / 5))
    0 ≤ 6 + C ∧ S ^ 2 ≤ (6 + C) * (12 + C) := by
  intro nz C S
  let u1 : ℤ := ∑ a ∈ nz, z5Const (dot b (a + jOf t a b))
  let v1 : ℤ := ∑ a ∈ nz, z5Root (dot b (a + jOf t a b))
  let u2 : ℤ := ∑ a ∈ nz, z5Const (dot b (a - jOf t a b))
  let v2 : ℤ := ∑ a ∈ nz, z5Root (dot b (a - jOf t a b))
  have hcos_add : ∀ a : F2,
      Real.cos (((dot b (a + jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) =
        Real.cos (((dot b a).val : ℝ) * (2 * Real.pi / 5)) *
          Real.cos (((dot b (jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) -
        Real.sin (((dot b a).val : ℝ) * (2 * Real.pi / 5)) *
          Real.sin (((dot b (jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) := by
    intro a
    rw [← Real.cos_add]
    have heq := congrArg Complex.re (omega_pow_add (dot b a) (dot b (jOf t a b)))
    rw [← dot_add] at heq
    rw [(omega_pow_re_im _).1, Complex.mul_re, (omega_pow_re_im _).1, (omega_pow_re_im _).2,
      (omega_pow_re_im _).1, (omega_pow_re_im _).2, ← Real.cos_add] at heq
    exact heq
  have hcos_sub : ∀ a : F2,
      Real.cos (((dot b (a - jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) =
        Real.cos (((dot b a).val : ℝ) * (2 * Real.pi / 5)) *
          Real.cos (((dot b (jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) +
        Real.sin (((dot b a).val : ℝ) * (2 * Real.pi / 5)) *
          Real.sin (((dot b (jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) := by
    intro a
    have h1 := congrArg Complex.re (omega_pow_add (dot b a) (-dot b (jOf t a b)))
    rw [dot_sub, ← star_omega_pow] at h1
    rw [(omega_pow_re_im _).1, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      (omega_pow_re_im _).1, (omega_pow_re_im _).2,
      (omega_pow_re_im _).1, (omega_pow_re_im _).2] at h1
    linarith
  have hCS1 : 4 * (C - S) = (u1 : ℝ) + (v1 : ℝ) * Real.sqrt 5 := by
    have h1 : 4 * (C - S) = ∑ a ∈ nz, 4 * Real.cos (((dot b (a + jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) := by
      dsimp only [C, S]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [hcos_add a]
    rw [h1]
    simp_rw [cos_zmod_z5]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp only [u1, v1]; push_cast; rfl
  have hCS2 : 4 * (C + S) = (u2 : ℝ) + (v2 : ℝ) * Real.sqrt 5 := by
    have h1 : 4 * (C + S) = ∑ a ∈ nz, 4 * Real.cos (((dot b (a - jOf t a b)).val : ℝ) * (2 * Real.pi / 5)) := by
      dsimp only [C, S]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [hcos_sub a]
    rw [h1]
    simp_rw [cos_zmod_z5]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp only [u2, v2]; push_cast; rfl
  have hchk := checkHessOrb_ok t ht b hb
  unfold checkHessOrb at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨h1b, h2b⟩
  have h1 := ge0Z5_sound h1b
  have h2 := ge0Z5_sound h2b
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h8C : 8 * C = ((u1 : ℝ) + (u2 : ℝ)) + ((v1 : ℝ) + (v2 : ℝ)) * Real.sqrt 5 := by linarith
  have h8S : 8 * S = ((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)) * Real.sqrt 5 := by linarith
  have h1' : 0 ≤ 8 * (6 + C) := by
    have h8C' := h8C
    dsimp only [u1, v1, u2, v2, nz] at h8C'
    push_cast at h1 h8C'
    linarith
  have h2' : 0 ≤ 64 * ((6 + C) * (12 + C) - S ^ 2) := by
    push_cast at h2
    have hid : 64 * ((6 + C) * (12 + C) - S ^ 2) =
        (72 + 8 * C) ^ 2 - 576 - (8 * S) ^ 2 := by ring
    have hexp : (72 + ((u1 : ℝ) + (u2 : ℝ) + ((v1 : ℝ) + (v2 : ℝ)) * Real.sqrt 5)) ^ 2 - 576 -
        (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)) * Real.sqrt 5) ^ 2 =
        ((72 + (u1 : ℝ) + (u2 : ℝ)) ^ 2 + 5 * ((v1 : ℝ) + (v2 : ℝ)) ^ 2 - 576 -
          ((u2 : ℝ) - (u1 : ℝ)) ^ 2 - 5 * ((v2 : ℝ) - (v1 : ℝ)) ^ 2) +
        (2 * (72 + (u1 : ℝ) + (u2 : ℝ)) * ((v1 : ℝ) + (v2 : ℝ)) -
          2 * ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) * Real.sqrt 5 := by
      linear_combination (((v1 : ℝ) + (v2 : ℝ)) ^ 2 - ((v2 : ℝ) - (v1 : ℝ)) ^ 2) * h5
    rw [hid, h8C, h8S, hexp]
    dsimp only [u1, v1, u2, v2, nz]
    push_cast
    exact h2
  exact ⟨by linarith, by linarith⟩

/-! ### Part 4: Uncompressed Gram identity, quadratic form, and remainder control -/

private noncomputable def Gmat (z : F2 → ℂ) (r x : F2) : ℂ :=
  z (x + r) * z (x - r)

private noncomputable def Kmat (z : F2 → ℂ) (r s : F2) : ℂ :=
  ∑ x : F2, Gmat z r x * star (Gmat z s x)

private lemma Kmat_eq_Rrect (z : F2 → ℂ) (r s : F2) :
    Kmat z r s = Rrect z (r + s) (r - s) := by
  unfold Kmat Gmat Rrect
  refine Fintype.sum_equiv (Equiv.addRight (-r)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  have h1 : x + -r = x - r := sub_eq_add_neg x r |>.symm
  have h2 : x + -r + (r + s) + (r - s) = x + r := by abel
  have h3 : x + -r + (r + s) = x + s := by abel
  have h4 : x + -r + (r - s) = x - s := by abel
  rw [h2, h3, h4, h1, star_mul]; ring

private def rsEquiv : F2 × F2 ≃ F2 × F2 where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := (fun i => 3 * (q.1 i + q.2 i), fun i => 3 * (q.1 i - q.2 i))
  left_inv p := by
    have h6 : (6 : ZMod 5) = 1 := by decide
    ext i
    · change 3 * ((p.1 i + p.2 i) + (p.1 i - p.2 i)) = p.1 i
      linear_combination p.1 i * h6
    · change 3 * ((p.1 i + p.2 i) - (p.1 i - p.2 i)) = p.2 i
      linear_combination p.2 i * h6
  right_inv q := by
    have h6 : (6 : ZMod 5) = 1 := by decide
    ext i
    · change 3 * (q.1 i + q.2 i) + 3 * (q.1 i - q.2 i) = q.1 i
      linear_combination q.1 i * h6
    · change 3 * (q.1 i + q.2 i) - 3 * (q.1 i - q.2 i) = q.2 i
      linear_combination q.2 i * h6

private lemma purity_eq_sum_Kmat (z : F2 → ℂ) :
    purity z = ∑ r : F2, ∑ s : F2, ‖Kmat z r s‖ ^ 2 := by
  rw [purity_eq_sum_Rrect, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv rsEquiv (fun p => ‖Kmat z p.1 p.2‖ ^ 2)
    (fun q => ‖Rrect z q.1 q.2‖ ^ 2) fun p => ?_).symm
  dsimp only [rsEquiv, Equiv.coe_fn_mk]
  rw [Kmat_eq_Rrect]

private noncomputable def D0 (r s : F2) : ℝ :=
  if r = s ∨ r = -s then (1 / 25 : ℝ) else 0

private lemma sum_D0_sq : (∑ r : F2, ∑ s : F2, D0 r s ^ 2) = (49 / 625 : ℝ) := by
  have hper : ∀ r : F2, ∑ s : F2, D0 r s ^ 2 = if r = 0 then (1 / 625 : ℝ) else (2 / 625 : ℝ) := by
    intro r
    by_cases hr : r = 0
    · subst hr
      rw [if_pos rfl, Finset.sum_eq_single (0 : F2)]
      · simp [D0]; norm_num
      · intro s _ hs
        have h1 : (0 : F2) ≠ s := hs.symm
        have h2 : (0 : F2) ≠ -s := by intro h; exact hs (neg_eq_zero.mp h.symm)
        simp [D0, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hr]
      have hne : r ≠ -r := by
        intro h
        have h2 : (2 : ZMod 5) ≠ 0 := by decide
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        apply hr; funext i
        have hi := congrFun h i
        have h2r : (2 : ZMod 5) * r i = 0 := by
          change r i = -r i at hi; linear_combination hi
        exact (mul_eq_zero.mp h2r).resolve_left h2
      have hsub : ({r, -r} : Finset F2) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]; simp [D0]; norm_num
      · intro s _ hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        have h1 : r ≠ s := Ne.symm hs.1
        have h2 : r ≠ -s := by intro h; apply hs.2; rw [h, neg_neg]
        simp [D0, h1, h2]
  simp_rw [hper]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
  rw [if_pos rfl]
  have hrest : ∑ r ∈ Finset.univ.erase (0 : F2), (if r = 0 then (1 / 625 : ℝ) else (2 / 625 : ℝ)) =
      ∑ _r ∈ Finset.univ.erase (0 : F2), (2 / 625 : ℝ) :=
    Finset.sum_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
  rw [hrest, Finset.sum_const, card_univ_erase_zero, nsmul_eq_mul]
  norm_num

private def mul2_equiv : F2 ≃ F2 where
  toFun r := fun i => 2 * r i
  invFun r := fun i => 3 * r i
  left_inv r := by
    have h6 : (6 : ZMod 5) = 1 := by decide
    funext i; change 3 * (2 * r i) = r i; linear_combination r i * h6
  right_inv r := by
    have h6 : (6 : ZMod 5) = 1 := by decide
    funext i; change 2 * (3 * r i) = r i; linear_combination r i * h6

private lemma Gram_deviation_id (z : F2 → ℂ) :
    let N := ∑ x : F2, ‖z x‖ ^ 2
    let u : F2 → ℝ := fun x => ‖z x‖ ^ 2 - N / 25
    let E : F2 → F2 → ℂ := fun r s => Kmat z r s - ((N ^ 2 * D0 r s : ℝ) : ℂ)
    purity z - (49 / 625 : ℝ) * N ^ 4 =
      (∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2) - (2 * N ^ 2 / 25) * (∑ x : F2, u x ^ 2) := by
  intro N u E
  have hnorm_sub : ∀ (a : ℂ) (b : ℝ), ‖a - (b : ℂ)‖ ^ 2 = ‖a‖ ^ 2 - 2 * b * a.re + b ^ 2 := by
    intro a b
    have h := Complex.normSq_eq_norm_sq (a - (b : ℂ))
    have h2 := Complex.normSq_eq_norm_sq a
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero] at h h2
    linarith
  have hE_exp : (∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2) =
      purity z - 2 * N ^ 2 * (∑ r : F2, ∑ s : F2, D0 r s * (Kmat z r s).re) +
        (49 / 625 : ℝ) * N ^ 4 := by
    have hterm : ∀ r s : F2,
        ‖E r s‖ ^ 2 = ‖Kmat z r s‖ ^ 2 - 2 * N ^ 2 * (D0 r s * (Kmat z r s).re) +
          N ^ 4 * D0 r s ^ 2 := fun r s => by
      dsimp only [E]; rw [hnorm_sub]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← purity_eq_sum_Kmat, sum_D0_sq]
    ring
  have hcross : (∑ r : F2, ∑ s : F2, D0 r s * (Kmat z r s).re) =
      (49 / 625 : ℝ) * N ^ 2 - (1 / 25 : ℝ) * (∑ x : F2, u x ^ 2) := by
    have hper : ∀ r : F2,
        (∑ s : F2, D0 r s * (Kmat z r s).re) =
          if r = 0 then (1 / 25 : ℝ) * autocorr z 0
          else (1 / 25 : ℝ) * (autocorr z (mul2_equiv r) + autocorr z (mul2_equiv r)) := by
      intro r
      have hKr : (Kmat z r r).re = autocorr z (mul2_equiv r) := by
        rw [Kmat_eq_Rrect, sub_self, Rrect_zero_right, Complex.ofReal_re]
        congr 1; funext i; change r i + r i = 2 * r i; ring
      have hKnr : (Kmat z r (-r)).re = autocorr z (mul2_equiv r) := by
        rw [Kmat_eq_Rrect, add_neg_cancel, Rrect_zero_left, Complex.ofReal_re]
        congr 1; funext i; change r i - -r i = 2 * r i; ring
      by_cases hr : r = 0
      · subst hr
        rw [if_pos rfl, Finset.sum_eq_single (0 : F2)]
        · have hD0 : D0 0 0 = (1 / 25 : ℝ) := by simp [D0]
          have hm0 : mul2_equiv 0 = 0 := by funext i; simp [mul2_equiv]
          rw [hD0, hKr, hm0]
        · intro s _ hs
          have h1 : (0 : F2) ≠ s := hs.symm
          have h2 : (0 : F2) ≠ -s := by intro h; exact hs (neg_eq_zero.mp h.symm)
          simp [D0, h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hr]
        have hne : r ≠ -r := by
          intro h
          have h2 : (2 : ZMod 5) ≠ 0 := by decide
          have : Fact (Nat.Prime 5) := ⟨by decide⟩
          apply hr; funext i
          have hi := congrFun h i
          have h2r : (2 : ZMod 5) * r i = 0 := by change r i = -r i at hi; linear_combination hi
          exact (mul_eq_zero.mp h2r).resolve_left h2
        rw [← Finset.sum_subset (Finset.subset_univ ({r, -r} : Finset F2))]
        · rw [Finset.sum_pair hne]
          have hD1 : D0 r r = (1 / 25 : ℝ) := by simp [D0]
          have hD2 : D0 r (-r) = (1 / 25 : ℝ) := by simp [D0]
          rw [hD1, hD2, hKr, hKnr]; ring
        · intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have h1 : r ≠ s := Ne.symm hs.1
          have h2 : r ≠ -s := by intro h; apply hs.2; rw [h, neg_neg]
          simp [D0, h1, h2]
    simp_rw [hper]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2)), if_pos rfl]
    have hrest :
        (∑ r ∈ Finset.univ.erase (0 : F2),
          if r = 0 then (1 / 25 : ℝ) * autocorr z 0
          else (1 / 25 : ℝ) * (autocorr z (mul2_equiv r) + autocorr z (mul2_equiv r))) =
        (2 / 25 : ℝ) * ∑ r ∈ Finset.univ.erase (0 : F2), autocorr z (mul2_equiv r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [if_neg (Finset.mem_erase.mp hr).1]; ring
    rw [hrest]
    have hsum_ac : (∑ a : F2, autocorr z a) = N ^ 2 := by
      calc ∑ a : F2, ∑ x : F2, ‖z (x + a)‖ ^ 2 * ‖z x‖ ^ 2
          = ∑ x : F2, (∑ a : F2, ‖z (x + a)‖ ^ 2) * ‖z x‖ ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
        _ = ∑ x : F2, N * ‖z x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => by
              congr 1; exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
        _ = N ^ 2 := by rw [← Finset.mul_sum]; ring
    have hmul2_sum : (∑ r : F2, autocorr z (mul2_equiv r)) = N ^ 2 := by
      rw [← hsum_ac]; exact Fintype.sum_equiv mul2_equiv _ _ fun _ => rfl
    have hm0 : mul2_equiv 0 = 0 := by funext i; simp [mul2_equiv]
    have herase := Finset.add_sum_erase Finset.univ (fun r => autocorr z (mul2_equiv r))
      (Finset.mem_univ (0 : F2))
    rw [hm0, hmul2_sum] at herase
    have hu_sq : ∑ x : F2, u x ^ 2 = autocorr z 0 - N ^ 2 / 25 := by
      have hexp : ∀ x : F2, u x ^ 2 = (‖z x‖ ^ 2) ^ 2 - (2 * N / 25) * ‖z x‖ ^ 2 + N ^ 2 / 625 :=
        fun x => by dsimp only [u]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, card_F2, nsmul_eq_mul]
      rw [autocorr_zero]; unfold P2; dsimp only [N]; ring
    linarith
  rw [hcross] at hE_exp; linarith

private lemma quad_2x2_nonneg (C S nr ns imv : ℝ)
    (_hnr : 0 ≤ nr) (_hns : 0 ≤ ns)
    (h6C : 0 ≤ 6 + C) (hdisc : S ^ 2 ≤ (6 + C) * (12 + C))
    (him_le : |imv| ≤ nr * ns) :
    0 ≤ (6 + C) * nr ^ 2 + (12 + C) * ns ^ 2 + 2 * S * imv := by
  by_cases h0 : 6 + C = 0
  · have hS0 : S = 0 := by nlinarith
    rw [h0, hS0]; nlinarith [sq_nonneg ns]
  · have hpos : 0 < 6 + C := lt_of_le_of_ne h6C (Ne.symm h0)
    have h1 : |S * imv| ≤ |S| * (nr * ns) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left him_le (abs_nonneg S)
    have h2 : -(|S| * (nr * ns)) ≤ S * imv := le_trans (neg_le_neg h1) (neg_abs_le _)
    have h3 : -((6 + C) * (|S| * (nr * ns))) ≤ (6 + C) * (S * imv) := by
      linarith [mul_le_mul_of_nonneg_left h2 h6C]
    have h4 : 0 ≤ ((6 + C) * nr - |S| * ns) ^ 2 := sq_nonneg _
    have h5 : |S| ^ 2 = S ^ 2 := sq_abs S
    have hcs2 : 0 ≤ (6 + C) ^ 2 * nr ^ 2 + 2 * (6 + C) * S * imv + S ^ 2 * ns ^ 2 := by
      nlinarith
    have hdisc_ns : 0 ≤ ((6 + C) * (12 + C) - S ^ 2) * ns ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg ns)
    have hmul : 0 ≤ (6 + C) * ((6 + C) * nr ^ 2 + (12 + C) * ns ^ 2 + 2 * S * imv) := by
      linarith
    nlinarith

private lemma hess_term_expand (ca sa cj sj rr ri sr si : ℝ)
    (ha : ca ^ 2 + sa ^ 2 = 1) (hj : cj ^ 2 + sj ^ 2 = 1) :
    let Ar := (1 + ca) * (1 + cj) - sa * sj
    let Ai := -(1 + ca) * sj - sa * (1 + cj)
    let Br := (1 - ca) * (1 - cj) - sa * sj
    let Bi := (1 - ca) * sj + sa * (1 - cj)
    (Ar * rr - Ai * ri - (Br * si + Bi * sr)) ^ 2 +
      (Ar * ri + Ai * rr + (Br * sr - Bi * si)) ^ 2 =
      4 * ((1 + ca + cj + ca * cj) * (rr ^ 2 + ri ^ 2) +
           (1 - ca - cj + ca * cj) * (sr ^ 2 + si ^ 2) +
           2 * (sa * sj) * (rr * si - ri * sr)) := by
  intro Ar Ai Br Bi
  have hA : Ar ^ 2 + Ai ^ 2 = 4 * (1 + ca) * (1 + cj) := by
    dsimp only [Ar, Ai]
    linear_combination ((1 + cj) ^ 2 + sj ^ 2) * ha + (2 + 2 * ca) * hj
  have hB : Br ^ 2 + Bi ^ 2 = 4 * (1 - ca) * (1 - cj) := by
    dsimp only [Br, Bi]
    linear_combination ((1 - cj) ^ 2 + sj ^ 2) * ha + (2 - 2 * ca) * hj
  have hAB1 : Ar * Br + Ai * Bi = -4 * sa * sj := by
    have h1 : Ar * Br + Ai * Bi = (1 - ca ^ 2 - sa ^ 2) * (1 - cj ^ 2 - sj ^ 2) - 4 * sa * sj := by
      dsimp only [Ar, Ai, Br, Bi]; ring
    rw [h1, show 1 - ca ^ 2 - sa ^ 2 = 0 by linarith]; ring
  have hAB2 : Ar * Bi - Ai * Br = 0 := by
    have h1 : Ar * Bi - Ai * Br = 2 * sj * (1 - ca ^ 2 - sa ^ 2) + 2 * sa * (1 - cj ^ 2 - sj ^ 2) := by
      dsimp only [Ar, Ai, Br, Bi]; ring
    rw [h1, show 1 - ca ^ 2 - sa ^ 2 = 0 by linarith, show 1 - cj ^ 2 - sj ^ 2 = 0 by linarith]; ring
  have hexp :
      (Ar * rr - Ai * ri - (Br * si + Bi * sr)) ^ 2 +
        (Ar * ri + Ai * rr + (Br * sr - Bi * si)) ^ 2 =
      (Ar ^ 2 + Ai ^ 2) * (rr ^ 2 + ri ^ 2) + (Br ^ 2 + Bi ^ 2) * (sr ^ 2 + si ^ 2) -
        2 * (Ar * Br + Ai * Bi) * (rr * si - ri * sr) -
        2 * (Ar * Bi - Ai * Br) * (rr * sr + ri * si) := by ring
  rw [hexp, hA, hB, hAB1, hAB2]; ring

private lemma cubic_hessian_lb (t : ZMod 5) (ht : t = 0 ∨ t = 1) (h : F2 → ℂ)
    (horth : ∑ x : F2, star (cubicState t x) * h x = 0) :
    let φ := cubicState t
    let G0 : F2 → F2 → ℂ := fun r x => φ (x + r) * φ (x - r)
    let G1 : F2 → F2 → ℂ := fun r x => φ (x + r) * h (x - r) + h (x + r) * φ (x - r)
    let L : F2 → F2 → ℂ := fun r s => ∑ x : F2, (G0 r x * star (G1 s x) + G1 r x * star (G0 s x))
    let u1 : F2 → ℝ := fun x => 2 * (star (φ x) * h x).re
    (56 / 625 : ℝ) * (∑ x : F2, ‖h x‖ ^ 2) ≤
      (∑ r : F2, ∑ s : F2, ‖L r s‖ ^ 2) - (2 / 25 : ℝ) * (∑ x : F2, u1 x ^ 2) := by
  intro φ G0 G1 L u1
  let w : F2 → ℂ := fun x => 25 * star (φ x) * h x
  let rF : F2 → ℝ := fun x => (w x).re
  let sF : F2 → ℝ := fun x => (w x).im
  have hφ_norm : ∀ x : F2, ‖φ x‖ ^ 2 = (1 / 25 : ℝ) := fun x => by
    dsimp only [φ, cubicState]
    rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
  have hφ_mul : ∀ x : F2, φ x * star (φ x) = (1 / 25 : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ_norm x]; norm_num
  have hh_eq : ∀ x : F2, h x = φ x * w x := fun x => by
    dsimp only [w]
    calc h x = 25 * (φ x * star (φ x)) * h x := by rw [hφ_mul x]; ring
      _ = φ x * (25 * star (φ x) * h x) := by ring
  have hw_sum : ∑ x : F2, w x = 0 := by
    dsimp only [w]
    have h1 : (∑ x : F2, 25 * star (φ x) * h x) = 25 * ∑ x : F2, star (φ x) * h x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, horth, mul_zero]
  have hr_sum : ∑ x : F2, rF x = 0 := by
    have h := congrArg Complex.re hw_sum; simp only [Complex.re_sum, Complex.zero_re] at h; exact h
  have hs_sum : ∑ x : F2, sF x = 0 := by
    have h := congrArg Complex.im hw_sum; simp only [Complex.im_sum, Complex.zero_im] at h; exact h
  have hw_norm : ∀ x : F2, ‖h x‖ ^ 2 = (1 / 25 : ℝ) * (rF x ^ 2 + sF x ^ 2) := fun x => by
    rw [hh_eq x, norm_mul, mul_pow, hφ_norm x]
    have h2 : ‖w x‖ ^ 2 = rF x ^ 2 + sF x ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [rF, sF]; ring
    rw [h2]
  have hu1_eq : ∀ x : F2, u1 x = (2 / 25 : ℝ) * rF x := fun x => by
    dsimp only [u1, rF, w]
    have h25 : (25 : ℂ) = ((25 : ℝ) : ℂ) := by norm_num
    rw [mul_assoc, h25, Complex.re_ofReal_mul]; ring
  let rhat : F2 → ℂ := fun b => (1 / 25 : ℂ) * ∑ x : F2, (rF x : ℂ) * ω ^ (dot b x).val
  let shat : F2 → ℂ := fun b => (1 / 25 : ℂ) * ∑ x : F2, (sF x : ℂ) * ω ^ (dot b x).val
  have hrhat0 : rhat 0 = 0 := by
    dsimp only [rhat]
    have h : (∑ x : F2, (rF x : ℂ) * ω ^ (dot 0 x).val) = ((∑ x : F2, rF x : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun x _ => by simp [dot]
    rw [h, hr_sum]; simp
  have hshat0 : shat 0 = 0 := by
    dsimp only [shat]
    have h : (∑ x : F2, (sF x : ℂ) * ω ^ (dot 0 x).val) = ((∑ x : F2, sF x : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun x _ => by simp [dot]
    rw [h, hs_sum]; simp
  have hpars_r : ∑ b ∈ Finset.univ.erase (0 : F2), ‖rhat b‖ ^ 2 = (1 / 25 : ℝ) * ∑ x : F2, rF x ^ 2 := by
    have htot : ∑ b : F2, ‖rhat b‖ ^ 2 = (1 / 25 : ℝ) * ∑ x : F2, rF x ^ 2 := by
      have hterm : ∀ b : F2, ‖rhat b‖ ^ 2 = (1 / 625 : ℝ) * ‖∑ x : F2, (rF x : ℂ) * ω ^ (dot b x).val‖ ^ 2 := by
        intro b; dsimp only [rhat]; rw [norm_mul, mul_pow]
        have h1 : ‖(1 / 25 : ℂ)‖ ^ 2 = (1 / 625 : ℝ) := by norm_num
        rw [h1]
      simp_rw [hterm, ← Finset.mul_sum, parseval_F2]
      have hnr : ∀ x : F2, ‖(rF x : ℂ)‖ ^ 2 = rF x ^ 2 := fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hnr]; ring
    have hsp := Finset.add_sum_erase Finset.univ (fun b => ‖rhat b‖ ^ 2) (Finset.mem_univ (0 : F2))
    rw [hrhat0, norm_zero, zero_pow (by norm_num), zero_add] at hsp
    linarith
  have hpars_s : ∑ b ∈ Finset.univ.erase (0 : F2), ‖shat b‖ ^ 2 = (1 / 25 : ℝ) * ∑ x : F2, sF x ^ 2 := by
    have htot : ∑ b : F2, ‖shat b‖ ^ 2 = (1 / 25 : ℝ) * ∑ x : F2, sF x ^ 2 := by
      have hterm : ∀ b : F2, ‖shat b‖ ^ 2 = (1 / 625 : ℝ) * ‖∑ x : F2, (sF x : ℂ) * ω ^ (dot b x).val‖ ^ 2 := by
        intro b; dsimp only [shat]; rw [norm_mul, mul_pow]
        have h1 : ‖(1 / 25 : ℂ)‖ ^ 2 = (1 / 625 : ℝ) := by norm_num
        rw [h1]
      simp_rw [hterm, ← Finset.mul_sum, parseval_F2]
      have hns : ∀ x : F2, ‖(sF x : ℂ)‖ ^ 2 = sF x ^ 2 := fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hns]; ring
    have hsp := Finset.add_sum_erase Finset.univ (fun b => ‖shat b‖ ^ 2) (Finset.mem_univ (0 : F2))
    rw [hshat0, norm_zero, zero_pow (by norm_num), zero_add] at hsp
    linarith
  have ht2_eq : ∑ x : F2, ‖h x‖ ^ 2 =
      ∑ b ∈ Finset.univ.erase (0 : F2), (‖rhat b‖ ^ 2 + ‖shat b‖ ^ 2) := by
    simp_rw [hw_norm, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [hpars_r, hpars_s]
  have hu1_sq : (2 / 25 : ℝ) * ∑ x : F2, u1 x ^ 2 =
      ∑ b ∈ Finset.univ.erase (0 : F2), (8 / 625 : ℝ) * ‖rhat b‖ ^ 2 := by
    simp_rw [hu1_eq, mul_pow, ← Finset.mul_sum]
    rw [hpars_r]; ring
  -- Reindex sum_{r, s} ||L r s||^2 via (a, j) = (r + s, r - s), drop a = 0 or j = 0!
  let Laj : F2 → F2 → ℂ := fun a j =>
    ∑ x : F2, (φ x * φ (x + a + j) * star (φ (x + a)) * star (φ (x + j))) *
      (w x + w (x + a + j) + star (w (x + a)) + star (w (x + j)))
  have hL_eq : ∀ r s : F2, L r s = Laj (r + s) (r - s) := by
    intro r s
    dsimp only [L, Laj, G0, G1]
    refine Fintype.sum_equiv (Equiv.addRight (-r)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    have h1 : x + -r = x - r := (sub_eq_add_neg x r).symm
    have h2 : x + -r + (r + s) + (r - s) = x + r := by abel
    have h3 : x + -r + (r + s) = x + s := by abel
    have h4 : x + -r + (r - s) = x - s := by abel
    rw [h2, h3, h4, h1, hh_eq (x + r), hh_eq (x - r), hh_eq (x + s), hh_eq (x - s)]
    simp only [star_add, star_mul]
    ring
  have hL_sum_ge :
      ∑ a ∈ Finset.univ.erase (0 : F2), ∑ j ∈ Finset.univ.erase (0 : F2), ‖Laj a j‖ ^ 2 ≤
        ∑ r : F2, ∑ s : F2, ‖L r s‖ ^ 2 := by
    have htot : (∑ r : F2, ∑ s : F2, ‖L r s‖ ^ 2) = ∑ a : F2, ∑ j : F2, ‖Laj a j‖ ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv rsEquiv _ _ fun p => ?_
      dsimp only [rsEquiv, Equiv.coe_fn_mk]; rw [hL_eq]
    rw [htot]
    refine le_trans (Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Finset.univ) fun _ _ _ => sq_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Finset.univ) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Evaluate ||Laj a j||^2 in terms of (rhat b, shat b) where b = Bmap t a j!
  have hLaj_norm : ∀ a j : F2,
      let b := Bmap t a j
      let U := ω ^ (-dot b a).val
      let W := ω ^ (-dot b j).val
      ‖Laj a j‖ ^ 2 = (1 / 625 : ℝ) *
        ‖(1 + U) * (1 + W) * rhat b + Complex.I * (1 - U) * (1 - W) * shat b‖ ^ 2 := by
    intro a j b U W
    have hphase : ∀ x : F2,
        φ x * φ (x + a + j) * star (φ (x + a)) * star (φ (x + j)) =
          (1 / 625 : ℂ) * ω ^ (Cconst t a j).val * ω ^ (dot b x).val := fun x => by
      dsimp only [φ, cubicState]
      have hstar15 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
      rw [star_mul, star_mul, hstar15, star_omega_pow, star_omega_pow]
      have hadd := cubicExp_diff2 t x a j
      have hadd' : cubicExp t x + cubicExp t (x + a + j) + (-cubicExp t (x + a)) + (-cubicExp t (x + j)) =
          Cconst t a j + dot b x := by dsimp only [b]; linear_combination hadd
      calc (1 / 5 : ℂ) * ω ^ (cubicExp t x).val * ((1 / 5 : ℂ) * ω ^ (cubicExp t (x + a + j)).val) *
            (ω ^ (-cubicExp t (x + a)).val * (1 / 5 : ℂ)) * (ω ^ (-cubicExp t (x + j)).val * (1 / 5 : ℂ))
          = (1 / 625 : ℂ) * (ω ^ (cubicExp t x).val * ω ^ (cubicExp t (x + a + j)).val *
              ω ^ (-cubicExp t (x + a)).val * ω ^ (-cubicExp t (x + j)).val) := by ring
        _ = (1 / 625 : ℂ) * ω ^ (Cconst t a j + dot b x).val := by
            rw [← omega_pow_add, ← omega_pow_add, ← omega_pow_add, hadd']
        _ = (1 / 625 : ℂ) * ω ^ (Cconst t a j).val * ω ^ (dot b x).val := by
            rw [omega_pow_add]; ring
    have hw_decomp : ∀ y : F2, w y = (rF y : ℂ) + Complex.I * (sF y : ℂ) := fun y => by
      dsimp only [rF, sF]; apply Complex.ext <;> simp
    have hsw_decomp : ∀ y : F2, star (w y) = (rF y : ℂ) - Complex.I * (sF y : ℂ) := fun y => by
      dsimp only [rF, sF]; apply Complex.ext <;> simp
    have hshift_r : ∀ d : F2,
        (∑ x : F2, (rF (x + d) : ℂ) * ω ^ (dot b x).val) = 25 * ω ^ (-dot b d).val * rhat b := by
      intro d
      have h1 : (∑ x : F2, (rF (x + d) : ℂ) * ω ^ (dot b x).val) =
          ω ^ (-dot b d).val * ∑ y : F2, (rF y : ℂ) * ω ^ (dot b y).val := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
        simp only [Equiv.coe_addRight]
        have hdot : -dot b d + dot b (x + d) = dot b x := by rw [dot_add]; ring
        calc (rF (x + d) : ℂ) * ω ^ (dot b x).val
            = (rF (x + d) : ℂ) * ω ^ (-dot b d + dot b (x + d)).val := by rw [hdot]
          _ = ω ^ (-dot b d).val * ((rF (x + d) : ℂ) * ω ^ (dot b (x + d)).val) := by
              rw [omega_pow_add]; ring
      rw [h1]; dsimp only [rhat]; ring
    have hshift_s : ∀ d : F2,
        (∑ x : F2, (sF (x + d) : ℂ) * ω ^ (dot b x).val) = 25 * ω ^ (-dot b d).val * shat b := by
      intro d
      have h1 : (∑ x : F2, (sF (x + d) : ℂ) * ω ^ (dot b x).val) =
          ω ^ (-dot b d).val * ∑ y : F2, (sF y : ℂ) * ω ^ (dot b y).val := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
        simp only [Equiv.coe_addRight]
        have hdot : -dot b d + dot b (x + d) = dot b x := by rw [dot_add]; ring
        calc (sF (x + d) : ℂ) * ω ^ (dot b x).val
            = (sF (x + d) : ℂ) * ω ^ (-dot b d + dot b (x + d)).val := by rw [hdot]
          _ = ω ^ (-dot b d).val * ((sF (x + d) : ℂ) * ω ^ (dot b (x + d)).val) := by
              rw [omega_pow_add]; ring
      rw [h1]; dsimp only [shat]; ring
    have hLaj_eq : Laj a j = (1 / 25 : ℂ) * ω ^ (Cconst t a j).val *
        ((1 + U) * (1 + W) * rhat b + Complex.I * (1 - U) * (1 - W) * shat b) := by
      dsimp only [Laj]
      simp_rw [hphase]
      have hfactor : (∑ x : F2, (1 / 625 : ℂ) * ω ^ (Cconst t a j).val * ω ^ (dot b x).val *
            (w x + w (x + a + j) + star (w (x + a)) + star (w (x + j)))) =
          (1 / 625 : ℂ) * ω ^ (Cconst t a j).val *
            ((∑ x : F2, (rF (x + 0) : ℂ) * ω ^ (dot b x).val) +
             (∑ x : F2, (rF (x + (a + j)) : ℂ) * ω ^ (dot b x).val) +
             (∑ x : F2, (rF (x + a) : ℂ) * ω ^ (dot b x).val) +
             (∑ x : F2, (rF (x + j) : ℂ) * ω ^ (dot b x).val) +
             Complex.I * ((∑ x : F2, (sF (x + 0) : ℂ) * ω ^ (dot b x).val) +
              (∑ x : F2, (sF (x + (a + j)) : ℂ) * ω ^ (dot b x).val) -
              (∑ x : F2, (sF (x + a) : ℂ) * ω ^ (dot b x).val) -
              (∑ x : F2, (sF (x + j) : ℂ) * ω ^ (dot b x).val))) := by
        simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hw_decomp x, hw_decomp (x + a + j), hsw_decomp (x + a), hsw_decomp (x + j),
          add_zero, add_assoc x a j]
        ring
      rw [hfactor, hshift_r 0, hshift_r (a + j), hshift_r a, hshift_r j,
        hshift_s 0, hshift_s (a + j), hshift_s a, hshift_s j]
      have h0 : ω ^ (-dot b 0).val = 1 := by simp [dot]
      have hUW : ω ^ (-dot b (a + j)).val = U * W := by
        dsimp only [U, W]; rw [← omega_pow_add, dot_add]; congr 2; ring
      rw [h0, hUW]
      dsimp only [U, W]; ring
    rw [hLaj_eq, norm_mul, norm_mul, norm_pow, norm_omega, one_pow, mul_one, mul_pow]
    have h25 : ‖(1 / 25 : ℂ)‖ ^ 2 = (1 / 625 : ℝ) := by norm_num
    rw [h25]
  -- Reindex sum_{a != 0, j != 0} by b = Bmap t a j (so j = jOf t a b)!
  have hreidx :
      (∑ a ∈ Finset.univ.erase (0 : F2), ∑ j ∈ Finset.univ.erase (0 : F2), ‖Laj a j‖ ^ 2) =
        ∑ b ∈ Finset.univ.erase (0 : F2), ∑ a ∈ Finset.univ.erase (0 : F2), ‖Laj a (jOf t a b)‖ ^ 2 := by
    symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    refine Finset.sum_bij (fun j _ => Bmap t a j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨Bmap_ne_zero t ht a j ha0 (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    · intro j1 _ j2 _ h
      have h1 := congrArg (jOf t a) h
      rwa [jOf_Bmap t ht a j1 ha0, jOf_Bmap t ht a j2 ha0] at h1
    · intro b hb
      exact ⟨jOf t a b, Finset.mem_erase.mpr ⟨jOf_ne_zero t ht a b ha0 (Finset.mem_erase.mp hb).1, Finset.mem_univ _⟩,
        Bmap_jOf t ht a b ha0⟩
    · intro j _; rw [jOf_Bmap t ht a j ha0]
  -- Pointwise 2x2 bound for each b != 0!
  have hper_b : ∀ b ∈ Finset.univ.erase (0 : F2),
      (56 / 625 : ℝ) * (‖rhat b‖ ^ 2 + ‖shat b‖ ^ 2) ≤
        (∑ a ∈ Finset.univ.erase (0 : F2), ‖Laj a (jOf t a b)‖ ^ 2) - (8 / 625 : ℝ) * ‖rhat b‖ ^ 2 := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    let nz := Finset.univ.erase (0 : F2)
    let θ : F2 → ℝ := fun x => ((dot b x).val : ℝ) * (2 * Real.pi / 5)
    -- Expand ||(1+U)(1+W) R + I (1-U)(1-W) S||^2 for U = exp(-i θ a), W = exp(-i θ j)!
    have hexp_term : ∀ a : F2, a ≠ 0 →
        let j := jOf t a b
        ‖Laj a j‖ ^ 2 = (4 / 625 : ℝ) *
          ((1 + Real.cos (θ a) + Real.cos (θ j) + Real.cos (θ a) * Real.cos (θ j)) * ‖rhat b‖ ^ 2 +
           (1 - Real.cos (θ a) - Real.cos (θ j) + Real.cos (θ a) * Real.cos (θ j)) * ‖shat b‖ ^ 2 +
           2 * (Real.sin (θ a) * Real.sin (θ j)) * (star (rhat b) * shat b).im) := by
      intro a ha0 j
      rw [hLaj_norm a j, Bmap_jOf t ht a b ha0]
      set U := ω ^ (-dot b a).val
      set W := ω ^ (-dot b j).val
      have hU_re : U.re = Real.cos (θ a) := by
        have h := congrArg Complex.re (star_omega_pow (dot b a))
        rw [Complex.star_def, Complex.conj_re, (omega_pow_re_im _).1] at h
        exact h.symm
      have hU_im : U.im = -Real.sin (θ a) := by
        have h := congrArg Complex.im (star_omega_pow (dot b a))
        rw [Complex.star_def, Complex.conj_im, (omega_pow_re_im _).2] at h
        exact h.symm
      have hW_re : W.re = Real.cos (θ j) := by
        have h := congrArg Complex.re (star_omega_pow (dot b j))
        rw [Complex.star_def, Complex.conj_re, (omega_pow_re_im _).1] at h
        exact h.symm
      have hW_im : W.im = -Real.sin (θ j) := by
        have h := congrArg Complex.im (star_omega_pow (dot b j))
        rw [Complex.star_def, Complex.conj_im, (omega_pow_re_im _).2] at h
        exact h.symm
      have hUsq : Real.cos (θ a) ^ 2 + Real.sin (θ a) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ a)
      have hWsq : Real.cos (θ j) ^ 2 + Real.sin (θ j) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ j)
      have hnorm_z : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnorm_z, hnorm_z (rhat b), hnorm_z (shat b)]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        hU_re, hU_im, hW_re, hW_im]
      have hmain := hess_term_expand (Real.cos (θ a)) (Real.sin (θ a))
        (Real.cos (θ j)) (Real.sin (θ j)) (rhat b).re (rhat b).im (shat b).re (shat b).im hUsq hWsq
      dsimp only at hmain
      linarith
    have hsum_cos_a : ∑ a ∈ nz, Real.cos (θ a) = -1 := by
      have htot := congrArg Complex.re (sum_omega_F2 b)
      rw [if_neg hb0, Complex.re_sum, Complex.zero_re] at htot
      have hrew : ∀ x : F2, (ω ^ (dot b x).val).re = Real.cos (θ x) := fun x => (omega_pow_re_im _).1
      have hcomm : ∀ x : F2, dot x b = dot b x := fun x => by
        simp only [dot, Fin.sum_univ_two]; ring
      simp_rw [hcomm, hrew] at htot
      have hsp := Finset.add_sum_erase Finset.univ (fun x => Real.cos (θ x)) (Finset.mem_univ (0 : F2))
      have h0 : Real.cos (θ 0) = 1 := by simp [θ, dot]
      linarith
    have hsum_cos_j : ∑ a ∈ nz, Real.cos (θ (jOf t a b)) = -1 := by
      rw [← hsum_cos_a]
      refine Finset.sum_bij (fun a _ => jOf t a b) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha; exact Finset.mem_erase.mpr ⟨jOf_ne_zero t ht a b (Finset.mem_erase.mp ha).1 hb0, Finset.mem_univ _⟩
      · intro a1 ha1 a2 ha2 h
        have h1 := congrArg (fun u => jOf t u b) h
        rwa [jOf_invol t ht a1 b (Finset.mem_erase.mp ha1).1 hb0,
          jOf_invol t ht a2 b (Finset.mem_erase.mp ha2).1 hb0] at h1
      · intro j hj
        exact ⟨jOf t j b, Finset.mem_erase.mpr ⟨jOf_ne_zero t ht j b (Finset.mem_erase.mp hj).1 hb0, Finset.mem_univ _⟩,
          jOf_invol t ht j b (Finset.mem_erase.mp hj).1 hb0⟩
    set C := ∑ a ∈ nz, Real.cos (θ a) * Real.cos (θ (jOf t a b))
    set S := ∑ a ∈ nz, Real.sin (θ a) * Real.sin (θ (jOf t a b))
    have hsumL :
        (∑ a ∈ nz, ‖Laj a (jOf t a b)‖ ^ 2) =
          (4 / 625 : ℝ) * ((22 + C) * ‖rhat b‖ ^ 2 + (26 + C) * ‖shat b‖ ^ 2 +
            2 * S * (star (rhat b) * shat b).im) := by
      have hcongr : ∑ a ∈ nz, ‖Laj a (jOf t a b)‖ ^ 2 =
          ∑ a ∈ nz, (4 / 625 : ℝ) *
            ((1 + Real.cos (θ a) + Real.cos (θ (jOf t a b)) + Real.cos (θ a) * Real.cos (θ (jOf t a b))) * ‖rhat b‖ ^ 2 +
             (1 - Real.cos (θ a) - Real.cos (θ (jOf t a b)) + Real.cos (θ a) * Real.cos (θ (jOf t a b))) * ‖shat b‖ ^ 2 +
             2 * (Real.sin (θ a) * Real.sin (θ (jOf t a b))) * (star (rhat b) * shat b).im) :=
        Finset.sum_congr rfl fun a ha => hexp_term a (Finset.mem_erase.mp ha).1
      rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      have hcard : (nz.card : ℝ) = 24 := by
        dsimp only [nz]; rw [card_univ_erase_zero]; norm_num
      rw [hcard, hsum_cos_a, hsum_cos_j]
      dsimp only [C, S]; ring
    rw [hsumL]
    have ⟨h6C, hdisc⟩ := cubic_hess_2x2 t ht b hb0
    have him_le : |(star (rhat b) * shat b).im| ≤ ‖rhat b‖ * ‖shat b‖ := by
      calc |(star (rhat b) * shat b).im| ≤ ‖star (rhat b) * shat b‖ := Complex.abs_im_le_norm _
        _ = ‖rhat b‖ * ‖shat b‖ := by rw [norm_mul, norm_star]
    have hquad : 0 ≤ (6 + C) * ‖rhat b‖ ^ 2 + (12 + C) * ‖shat b‖ ^ 2 +
        2 * S * (star (rhat b) * shat b).im :=
      quad_2x2_nonneg C S ‖rhat b‖ ‖shat b‖ (star (rhat b) * shat b).im
        (norm_nonneg _) (norm_nonneg _) h6C hdisc him_le
    linarith
  have hsum_b := Finset.sum_le_sum hper_b
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hreidx, ← ht2_eq, ← hu1_sq] at hsum_b
  linarith

private lemma frob_mul_le (A B : F2 → F2 → ℂ) :
    ∑ r : F2, ∑ s : F2, ‖∑ x : F2, A r x * star (B s x)‖ ^ 2 ≤
      (∑ r : F2, ∑ x : F2, ‖A r x‖ ^ 2) * (∑ s : F2, ∑ x : F2, ‖B s x‖ ^ 2) := by
  have hrow : ∀ r s : F2,
      ‖∑ x : F2, A r x * star (B s x)‖ ^ 2 ≤
        (∑ x : F2, ‖A r x‖ ^ 2) * (∑ x : F2, ‖B s x‖ ^ 2) := by
    intro r s
    calc ‖∑ x : F2, A r x * star (B s x)‖ ^ 2
        ≤ (∑ x : F2, ‖A r x * star (B s x)‖) ^ 2 := by
          have h1 := norm_sum_le (Finset.univ : Finset F2) (fun x => A r x * star (B s x))
          exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]; exact h1)
      _ = (∑ x : F2, ‖A r x‖ * ‖B s x‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
      _ ≤ (∑ x : F2, ‖A r x‖ ^ 2) * (∑ x : F2, ‖B s x‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖A r x‖) (fun x => ‖B s x‖)
  calc ∑ r : F2, ∑ s : F2, ‖∑ x : F2, A r x * star (B s x)‖ ^ 2
      ≤ ∑ r : F2, ∑ s : F2, (∑ x : F2, ‖A r x‖ ^ 2) * (∑ x : F2, ‖B s x‖ ^ 2) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hrow r s
    _ = (∑ r : F2, ∑ x : F2, ‖A r x‖ ^ 2) * (∑ s : F2, ∑ x : F2, ‖B s x‖ ^ 2) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

private lemma frob_norm_add_le (A B : F2 → F2 → ℂ) :
    Real.sqrt (∑ r : F2, ∑ s : F2, ‖A r s + B r s‖ ^ 2) ≤
      Real.sqrt (∑ r : F2, ∑ s : F2, ‖A r s‖ ^ 2) +
        Real.sqrt (∑ r : F2, ∑ s : F2, ‖B r s‖ ^ 2) := by
  have ha : 0 ≤ ∑ r : F2, ∑ s : F2, ‖A r s‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ r : F2, ∑ s : F2, ‖B r s‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ r : F2, ∑ s : F2, ‖A r s‖ * ‖B r s‖) ^ 2 ≤
      (∑ r : F2, ∑ s : F2, ‖A r s‖ ^ 2) * (∑ r : F2, ∑ s : F2, ‖B r s‖ ^ 2) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : F2 × F2 => ‖A p.1 p.2‖)
      (fun p : F2 × F2 => ‖B p.1 p.2‖)
  have hcross : ∑ r : F2, ∑ s : F2, ‖A r s‖ * ‖B r s‖ ≤
      Real.sqrt (∑ r : F2, ∑ s : F2, ‖A r s‖ ^ 2) * Real.sqrt (∑ r : F2, ∑ s : F2, ‖B r s‖ ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : ∑ r : F2, ∑ s : F2, ‖A r s + B r s‖ ^ 2 ≤
      (Real.sqrt (∑ r : F2, ∑ s : F2, ‖A r s‖ ^ 2) +
        Real.sqrt (∑ r : F2, ∑ s : F2, ‖B r s‖ ^ 2)) ^ 2 := by
    have hpt : ∀ r s : F2, ‖A r s + B r s‖ ^ 2 ≤ ‖A r s‖ ^ 2 + 2 * (‖A r s‖ * ‖B r s‖) + ‖B r s‖ ^ 2 := by
      intro r s
      have ht := norm_add_le (A r s) (B r s)
      have h1 : ‖A r s + B r s‖ ^ 2 ≤ (‖A r s‖ + ‖B r s‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; exact ht)
      linarith
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
      Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt r s
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsqA := Real.sq_sqrt ha
    have hsqB := Real.sq_sqrt hb
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

private lemma G0_gram (t : ZMod 5) (ht : t = 0 ∨ t = 1) (r r' : F2) :
    let φ := cubicState t
    let G0 : F2 → F2 → ℂ := fun a x => φ (x + a) * φ (x - a)
    ∑ x : F2, G0 r x * star (G0 r' x) = ((D0 r r' : ℝ) : ℂ) := by
  intro φ G0
  change Kmat φ r r' = ((D0 r r' : ℝ) : ℂ)
  rw [Kmat_eq_Rrect]
  by_cases h1 : r + r' = 0
  · have heq : r = -r' := eq_neg_of_add_eq_zero_left h1
    rw [h1, Rrect_zero_left]
    have hac : autocorr φ (r - r') = (1 / 25 : ℝ) := by
      unfold autocorr
      have hpt : ∀ x : F2, ‖φ (x + (r - r'))‖ ^ 2 * ‖φ x‖ ^ 2 = (1 / 625 : ℝ) := fun x => by
        dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one,
          norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_F2, nsmul_eq_mul]; norm_num
    rw [hac]; simp [D0, heq]
  · by_cases h2 : r - r' = 0
    · have heq : r = r' := sub_eq_zero.mp h2
      rw [h2, Rrect_zero_right]
      have hac : autocorr φ (r + r') = (1 / 25 : ℝ) := by
        unfold autocorr
        have hpt : ∀ x : F2, ‖φ (x + (r + r'))‖ ^ 2 * ‖φ x‖ ^ 2 = (1 / 625 : ℝ) := fun x => by
          dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one,
            norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_F2, nsmul_eq_mul]; norm_num
      rw [hac]; simp [D0, heq]
    · have hne1 : r ≠ r' := fun h => h2 (sub_eq_zero.mpr h)
      have hne2 : r ≠ -r' := fun h => h1 (by rw [h, neg_add_cancel])
      simp only [D0, hne1, hne2, or_self, ↓reduceIte, Complex.ofReal_zero]
      unfold Rrect
      have hphase : ∀ x : F2,
          φ x * φ (x + (r + r') + (r - r')) * star (φ (x + (r + r'))) * star (φ (x + (r - r'))) =
            (1 / 625 : ℂ) * ω ^ (Cconst t (r + r') (r - r')).val *
              ω ^ (dot (Bmap t (r + r') (r - r')) x).val := fun x => by
        dsimp only [φ, cubicState]
        have hstar15 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
        rw [star_mul, star_mul, hstar15, star_omega_pow, star_omega_pow]
        have hadd := cubicExp_diff2 t x (r + r') (r - r')
        have hadd' : cubicExp t x + cubicExp t (x + (r + r') + (r - r')) +
            (-cubicExp t (x + (r + r'))) + (-cubicExp t (x + (r - r'))) =
            Cconst t (r + r') (r - r') + dot (Bmap t (r + r') (r - r')) x := by
          linear_combination hadd
        calc (1 / 5 : ℂ) * ω ^ (cubicExp t x).val *
              ((1 / 5 : ℂ) * ω ^ (cubicExp t (x + (r + r') + (r - r'))).val) *
              (ω ^ (-cubicExp t (x + (r + r'))).val * (1 / 5 : ℂ)) *
              (ω ^ (-cubicExp t (x + (r - r'))).val * (1 / 5 : ℂ))
            = (1 / 625 : ℂ) * (ω ^ (cubicExp t x).val * ω ^ (cubicExp t (x + (r + r') + (r - r'))).val *
                ω ^ (-cubicExp t (x + (r + r'))).val * ω ^ (-cubicExp t (x + (r - r'))).val) := by ring
          _ = (1 / 625 : ℂ) * ω ^ (Cconst t (r + r') (r - r') + dot (Bmap t (r + r') (r - r')) x).val := by
              rw [← omega_pow_add, ← omega_pow_add, ← omega_pow_add, hadd']
          _ = (1 / 625 : ℂ) * ω ^ (Cconst t (r + r') (r - r')).val *
                ω ^ (dot (Bmap t (r + r') (r - r')) x).val := by rw [omega_pow_add]; ring
      simp_rw [hphase, ← Finset.mul_sum]
      have hcomm : ∀ x : F2, dot (Bmap t (r + r') (r - r')) x = dot x (Bmap t (r + r') (r - r')) :=
        fun x => by simp only [dot, Fin.sum_univ_two]; ring
      simp_rw [hcomm, sum_omega_F2]
      rw [if_neg (Bmap_ne_zero t ht (r + r') (r - r') h1 h2), mul_zero]

private lemma G0_op_bound (t : ZMod 5) (ht : t = 0 ∨ t = 1) (B : F2 → F2 → ℂ) :
    let φ := cubicState t
    let G0 : F2 → F2 → ℂ := fun r x => φ (x + r) * φ (x - r)
    ∑ r : F2, ∑ s : F2, ‖∑ x : F2, G0 r x * star (B s x)‖ ^ 2 ≤
      (2 / 25 : ℝ) * ∑ s : F2, ∑ x : F2, ‖B s x‖ ^ 2 := by
  intro φ G0
  -- First show G0 G0^\dagger = D0: sum_x G0 r x * star (G0 r' x) = D0 r r'!
  have hG0_gram : ∀ r r' : F2, ∑ x : F2, G0 r x * star (G0 r' x) = ((D0 r r' : ℝ) : ℂ) :=
    fun r r' => G0_gram t ht r r'
  -- Now for each vector v : F2 -> C, prove sum_r ||sum_x G0 r x * star (v x)||^2 <= (2/25) sum_x ||v x||^2!
  -- Because rows of G0 are pairwise orthogonal except r and -r which are EQUAL,
  -- normalize the 13 distinct rows (or directly use Bessel on the 13 orthogonal rows)!
  -- Even simpler: let H r x = (if r = 0 then 5 else 5 / sqrt 2) * G0 r x!
  -- Wait: without even sqrt 2, just expand sum_x ||v x - (25/2) * sum_r ...||^2 >= 0!
  -- CHECK: for P v x = (25/2) * (G0 0 x * <G0 0, v> * 2 + sum_{r != 0} G0 r x * <G0 r, v>):
  -- Better: let c r = sum_x star (G0 r x) * v x (so c (-r) = c r and ||c r|| = ||sum_x G0 r x * star (v x)||)!
  -- Expand 0 <= sum_x ||v x - (25 / 2) * (2 * c 0 * G0 0 x + sum_{r != 0} c r * G0 r x)||^2!!
  --Wait: let a_0 = 25 * c 0, a_r = (25 / 2) * c r for r != 0, and w x = sum_r a_r * G0 r x!
  -- Compute <w, v> = sum_r star(a_r) * c r = 25 |c 0|^2 + (25/2) sum_{r != 0} |c r|^2!
  -- Compute ||w||^2 = sum_{r, r'} a_r * star(a_{r'}) * D0 r r'
  --   = (1/25) (|a 0|^2 + sum_{r != 0} (|a r|^2 + a_r star(a_{-r})))
  --   = (1/25) (625 |c 0|^2 + sum_{r != 0} 2 * (625/4) |c r|^2)
  --   = 25 |c 0|^2 + (25/2) sum_{r != 0} |c r|^2 = <w, v>!!
  -- Therefore 0 <= ||v - w||^2 = ||v||^2 - 2 Re <w, v> + ||w||^2 = ||v||^2 - (25 |c 0|^2 + (25/2) sum_{r != 0} |c r|^2)!!
  -- Hence (25/2) sum_r |c r|^2 <= 25 |c 0|^2 + (25/2) sum_{r != 0} |c r|^2 <= ||v||^2!!
  -- Divide by (25/2): sum_r |c r|^2 <= (2/25) ||v||^2!!
  have hvec : ∀ v : F2 → ℂ,
      ∑ r : F2, ‖∑ x : F2, G0 r x * star (v x)‖ ^ 2 ≤ (2 / 25 : ℝ) * ∑ x : F2, ‖v x‖ ^ 2 := by
    intro v
    let c : F2 → ℂ := fun r => ∑ x : F2, star (G0 r x) * v x
    have hG0_even : ∀ r x : F2, G0 (-r) x = G0 r x := fun r x => by
      dsimp only [G0]; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
    have hc_even : ∀ r : F2, c (-r) = c r := fun r => by
      dsimp only [c]; refine Finset.sum_congr rfl fun x _ => by rw [hG0_even]
    have hc_norm : ∀ r : F2, ‖∑ x : F2, G0 r x * star (v x)‖ ^ 2 = ‖c r‖ ^ 2 := fun r => by
      have h : (∑ x : F2, G0 r x * star (v x)) = star (c r) := by
        dsimp only [c]; rw [star_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [star_mul, star_star]; ring
      rw [h, norm_star]
    let α : F2 → ℝ := fun r => if r = 0 then (25 : ℝ) else (25 / 2 : ℝ)
    let w : F2 → ℂ := fun x => ∑ r : F2, ((α r : ℝ) : ℂ) * c r * G0 r x
    have hnn : 0 ≤ ∑ x : F2, ‖v x - w x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hα_c_sum : ∑ r : F2, α r * ‖c r‖ ^ 2 = (∑ x : F2, (star (w x) * v x).re) := by
      have h1 : (∑ x : F2, star (w x) * v x) = ∑ r : F2, ((α r * ‖c r‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [w]
        calc (∑ x : F2, star (∑ r : F2, ((α r : ℝ) : ℂ) * c r * G0 r x) * v x)
            = ∑ x : F2, ∑ r : F2, ((α r : ℝ) : ℂ) * star (c r) * (star (G0 r x) * v x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
          _ = ∑ r : F2, ((α r : ℝ) : ℂ) * star (c r) * ∑ x : F2, star (G0 r x) * v x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.mul_sum]
          _ = ∑ r : F2, ((α r * ‖c r‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              change ((α r : ℝ) : ℂ) * star (c r) * c r = _
              rw [mul_assoc, mul_comm (star (c r)) (c r), Complex.star_def, Complex.mul_conj,
                Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hre := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      exact hre.symm
    have hw_sq : (∑ x : F2, ‖w x‖ ^ 2) = ∑ r : F2, α r * ‖c r‖ ^ 2 := by
      apply Complex.ofReal_injective
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, hnorm]
      calc (∑ x : F2, w x * star (w x))
          = ∑ r : F2, ∑ r' : F2, ((α r : ℝ) : ℂ) * c r * (((α r' : ℝ) : ℂ) * star (c r')) *
              ∑ x : F2, G0 r x * star (G0 r' x) := by
            dsimp only [w]
            calc (∑ x : F2, (∑ r : F2, ((α r : ℝ) : ℂ) * c r * G0 r x) *
                    star (∑ r' : F2, ((α r' : ℝ) : ℂ) * c r' * G0 r' x))
                = ∑ x : F2, ∑ r : F2, ∑ r' : F2,
                    ((α r : ℝ) : ℂ) * c r * (((α r' : ℝ) : ℂ) * star (c r')) *
                      (G0 r x * star (G0 r' x)) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [star_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
              _ = ∑ r : F2, ∑ r' : F2, ((α r : ℝ) : ℂ) * c r * (((α r' : ℝ) : ℂ) * star (c r')) *
                    ∑ x : F2, G0 r x * star (G0 r' x) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  rw [← Finset.mul_sum]
        _ = ∑ r : F2, ∑ r' : F2, ((α r * α r' * D0 r r' : ℝ) : ℂ) * (c r * star (c r')) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
            rw [hG0_gram r r']; push_cast; ring
        _ = ∑ r : F2, ((α r : ℝ) : ℂ) * (c r * star (c r)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r = 0
            · subst hr
              rw [Finset.sum_eq_single (0 : F2)]
              · have hD0 : D0 0 0 = (1 / 25 : ℝ) := by simp [D0]
                have hα0 : α 0 = (25 : ℝ) := by simp [α]
                rw [hD0, hα0]; push_cast; ring
              · intro r' _ hr'
                have h1 : (0 : F2) ≠ r' := hr'.symm
                have h2 : (0 : F2) ≠ -r' := by intro h; exact hr' (neg_eq_zero.mp h.symm)
                simp [D0, h1, h2]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hne : r ≠ -r := by
                intro h
                have h2 : (2 : ZMod 5) ≠ 0 := by decide
                have : Fact (Nat.Prime 5) := ⟨by decide⟩
                apply hr; funext i
                have hi := congrFun h i
                have h2r : (2 : ZMod 5) * r i = 0 := by change r i = -r i at hi; linear_combination hi
                exact (mul_eq_zero.mp h2r).resolve_left h2
              rw [← Finset.sum_subset (Finset.subset_univ ({r, -r} : Finset F2))]
              · rw [Finset.sum_pair hne, hc_even r]
                have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
                have hD1 : D0 r r = (1 / 25 : ℝ) := by simp [D0]
                have hD2 : D0 r (-r) = (1 / 25 : ℝ) := by simp [D0]
                have hα1 : α r = (25 / 2 : ℝ) := by simp [α, hr]
                have hα2 : α (-r) = (25 / 2 : ℝ) := by simp [α, hnr]
                rw [hD1, hD2, hα1, hα2]; push_cast; ring
              · intro r' _ hr'
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
                have h1 : r ≠ r' := Ne.symm hr'.1
                have h2 : r ≠ -r' := by intro h; apply hr'.2; rw [h, neg_neg]
                simp [D0, h1, h2]
    have hexp_diff : (∑ x : F2, ‖v x - w x‖ ^ 2) =
        (∑ x : F2, ‖v x‖ ^ 2) - 2 * (∑ x : F2, (star (w x) * v x).re) + ∑ x : F2, ‖w x‖ ^ 2 := by
      have hpt : ∀ x : F2, ‖v x - w x‖ ^ 2 = ‖v x‖ ^ 2 - 2 * (star (w x) * v x).re + ‖w x‖ ^ 2 := by
        intro x
        have h1 := Complex.normSq_eq_norm_sq (v x - w x)
        have h2 := Complex.normSq_eq_norm_sq (v x)
        have h3 := Complex.normSq_eq_norm_sq (w x)
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 h3 ⊢
        linarith
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hge : (25 / 2 : ℝ) * ∑ r : F2, ‖c r‖ ^ 2 ≤ ∑ r : F2, α r * ‖c r‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      dsimp only [α]; split_ifs <;> nlinarith [sq_nonneg ‖c r‖]
    simp_rw [hc_norm]
    linarith
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => hvec (B s)

private lemma cubic_EL_bd (t : ZMod 5) (ht : t = 0 ∨ t = 1) (h : F2 → ℂ)
    (horth : ∑ x : F2, star (cubicState t x) * h x = 0) :
    let φ := cubicState t
    let z : F2 → ℂ := fun x => φ x + h x
    let N : ℝ := ∑ x : F2, ‖z x‖ ^ 2
    let t2 : ℝ := ∑ x : F2, ‖h x‖ ^ 2
    let rt : ℝ := Real.sqrt t2
    let G0 : F2 → F2 → ℂ := fun r x => φ (x + r) * φ (x - r)
    let G1 : F2 → F2 → ℂ := fun r x => φ (x + r) * h (x - r) + h (x + r) * φ (x - r)
    let L : F2 → F2 → ℂ := fun r s => ∑ x : F2, (G0 r x * star (G1 s x) + G1 r x * star (G0 s x))
    let E : F2 → F2 → ℂ := fun r s => Kmat z r s - ((N ^ 2 * D0 r s : ℝ) : ℂ)
    let Bt : ℝ := 2 + 2 * Real.sqrt (2 / 25) + 2 * Real.sqrt 2 * rt + 2 * t2
    Real.sqrt (∑ r : F2, ∑ s : F2, ‖E r s - L r s‖ ^ 2) ≤ t2 * Bt := by
  intro φ z N t2 rt G0 G1 L E Bt
  have ht2_nn : 0 ≤ t2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrt_nn : 0 ≤ rt := Real.sqrt_nonneg _
  have hrt_sq : rt ^ 2 = t2 := Real.sq_sqrt ht2_nn
  have hN_eq : N = 1 + t2 := by
    have hpt : ∀ x : F2, ‖z x‖ ^ 2 = (1 / 25 : ℝ) + 2 * (star (φ x) * h x).re + ‖h x‖ ^ 2 := fun x => by
      dsimp only [z]
      have h1 := Complex.normSq_eq_norm_sq (φ x + h x)
      have h2 := Complex.normSq_eq_norm_sq (φ x)
      have h3 := Complex.normSq_eq_norm_sq (h x)
      have hφ : ‖φ x‖ ^ 2 = (1 / 25 : ℝ) := by
        dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 h3 ⊢
      linarith
    dsimp only [N]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_F2, nsmul_eq_mul]
    have hre0 : ∑ x : F2, (star (φ x) * h x).re = 0 := by
      have h := congrArg Complex.re horth; simp only [Complex.re_sum, Complex.zero_re] at h; exact h
    rw [hre0]; dsimp only [t2]; ring
  let G2 : F2 → F2 → ℂ := fun r x => h (x + r) * h (x - r)
  -- Compute ||G1||_F^2 = 2 t^2 and ||G2||_F^2 = t^4 via bijection (r, x) <-> (x + r, x - r)!
  have hG1_sq : ∑ r : F2, ∑ x : F2, ‖G1 r x‖ ^ 2 = 2 * t2 := by
    have hpt : ∀ r x : F2, ‖G1 r x‖ ^ 2 =
        ‖φ (x + r)‖ ^ 2 * ‖h (x - r)‖ ^ 2 + ‖h (x + r)‖ ^ 2 * ‖φ (x - r)‖ ^ 2 +
        2 * (star (φ (x + r)) * h (x + r) * (φ (x - r) * star (h (x - r)))).re := by
      intro r x; dsimp only [G1]
      have h1 := Complex.normSq_eq_norm_sq (φ (x + r) * h (x - r) + h (x + r) * φ (x - r))
      have h2 := Complex.normSq_eq_norm_sq (φ (x + r) * h (x - r))
      have h3 := Complex.normSq_eq_norm_sq (h (x + r) * φ (x - r))
      rw [norm_mul, mul_pow] at h2 h3
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 h3 ⊢
      linarith
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Clean bijection (r, x) -> (x + r, x - r):
    let rxEquiv : F2 × F2 ≃ F2 × F2 := (Equiv.prodComm F2 F2).trans rsEquiv
    have hbij' : ∀ f : F2 → F2 → ℝ,
        (∑ r : F2, ∑ x : F2, f (x + r) (x - r)) = ∑ a : F2, ∑ b : F2, f a b := by
      intro f
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv rxEquiv (fun p => f (p.2 + p.1) (p.2 - p.1)) (fun q => f q.1 q.2)
        fun _ => rfl
    rw [hbij' (fun a b => ‖φ a‖ ^ 2 * ‖h b‖ ^ 2), hbij' (fun a b => ‖h a‖ ^ 2 * ‖φ b‖ ^ 2),
      hbij' (fun a b => (star (φ a) * h a * (φ b * star (h b))).re)]
    have hφ1 : ∑ a : F2, ‖φ a‖ ^ 2 = 1 := by
      have h1 : ∀ a : F2, ‖φ a‖ ^ 2 = (1 / 25 : ℝ) := fun a => by
        dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, card_F2, nsmul_eq_mul]; norm_num
    have ht1 : (∑ a : F2, ∑ b : F2, ‖φ a‖ ^ 2 * ‖h b‖ ^ 2) = t2 := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hφ1, one_mul]
    have ht2 : (∑ a : F2, ∑ b : F2, ‖h a‖ ^ 2 * ‖φ b‖ ^ 2) = t2 := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hφ1, mul_one]
    have hcross0 : (∑ a : F2, ∑ b : F2, (star (φ a) * h a * (φ b * star (h b))).re) = 0 := by
      have h1 : (∑ a : F2, ∑ b : F2, star (φ a) * h a * (φ b * star (h b))) = 0 := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, horth, zero_mul]
      have hre := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.zero_re] at hre; exact hre
    rw [ht1, ht2, hcross0]; ring
  have hG2_sq : ∑ r : F2, ∑ x : F2, ‖G2 r x‖ ^ 2 = t2 ^ 2 := by
    let rxEquiv : F2 × F2 ≃ F2 × F2 := (Equiv.prodComm F2 F2).trans rsEquiv
    have h1 : (∑ r : F2, ∑ x : F2, ‖G2 r x‖ ^ 2) = ∑ a : F2, ∑ b : F2, ‖h a‖ ^ 2 * ‖h b‖ ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv rxEquiv _ _ fun p => ?_
      dsimp only [G2, rxEquiv, Equiv.trans_apply, Equiv.prodComm_apply, rsEquiv, Equiv.coe_fn_mk,
        Prod.fst_swap, Prod.snd_swap]
      rw [norm_mul, mul_pow]
    rw [h1]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
  -- Expand E - L = (G0 G2* + G2 G0*) + (G1 G1* - 2 t2 D0) + (G1 G2* + G2 G1*) + (G2 G2* - t2^2 D0)!
  let T02 : F2 → F2 → ℂ := fun r s => ∑ x : F2, G0 r x * star (G2 s x)
  let T20 : F2 → F2 → ℂ := fun r s => ∑ x : F2, G2 r x * star (G0 s x)
  let T11 : F2 → F2 → ℂ := fun r s => (∑ x : F2, G1 r x * star (G1 s x)) - ((2 * t2 * D0 r s : ℝ) : ℂ)
  let T12 : F2 → F2 → ℂ := fun r s => ∑ x : F2, G1 r x * star (G2 s x)
  let T21 : F2 → F2 → ℂ := fun r s => ∑ x : F2, G2 r x * star (G1 s x)
  let T22 : F2 → F2 → ℂ := fun r s => ∑ x : F2, G2 r x * star (G2 s x)
  let TD4 : F2 → F2 → ℂ := fun r s => -((t2 ^ 2 * D0 r s : ℝ) : ℂ)
  have hG00 : ∀ r s : F2, ∑ x : F2, G0 r x * star (G0 s x) = ((D0 r s : ℝ) : ℂ) :=
    fun r s => G0_gram t ht r s
  have hEL_eq : ∀ r s : F2,
      E r s - L r s = (((((T11 r s + T02 r s) + T20 r s) + T12 r s) + T21 r s) + T22 r s) + TD4 r s := by
    intro r s
    dsimp only [E, L, T11, T02, T20, T12, T21, T22, TD4, Kmat, Gmat]
    have hG_split : ∀ a x : F2, z (x + a) * z (x - a) = G0 a x + G1 a x + G2 a x := fun a x => by
      dsimp only [z, G0, G1, G2]; ring
    simp_rw [hG_split, star_add]
    have hexp :
        (∑ x : F2, (G0 r x + G1 r x + G2 r x) * (star (G0 s x) + star (G1 s x) + star (G2 s x))) =
          (∑ x : F2, G0 r x * star (G0 s x)) +
          (∑ x : F2, (G0 r x * star (G1 s x) + G1 r x * star (G0 s x))) +
          (∑ x : F2, G0 r x * star (G2 s x)) +
          (∑ x : F2, G2 r x * star (G0 s x)) +
          (∑ x : F2, G1 r x * star (G1 s x)) +
          (∑ x : F2, G1 r x * star (G2 s x)) +
          (∑ x : F2, G2 r x * star (G1 s x)) +
          (∑ x : F2, G2 r x * star (G2 s x)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, hG00 r s, hN_eq]
    push_cast; ring
  -- Bound each of the 7 Frobenius norms!
  have hT02_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖T02 r s‖ ^ 2) ≤ Real.sqrt (2 / 25) * t2 := by
    have h1 := G0_op_bound t ht G2
    rw [hG2_sq] at h1
    have hsq : Real.sqrt ((2 / 25 : ℝ) * t2 ^ 2) = Real.sqrt (2 / 25) * t2 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ht2_nn]
    rw [← hsq]; exact Real.sqrt_le_sqrt h1
  have hT20_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖T20 r s‖ ^ 2) ≤ Real.sqrt (2 / 25) * t2 := by
    have hsym : ∑ r : F2, ∑ s : F2, ‖T20 r s‖ ^ 2 = ∑ r : F2, ∑ s : F2, ‖T02 r s‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have h : T20 s r = star (T02 r s) := by
        dsimp only [T20, T02]; rw [star_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [star_mul (G0 r x), star_star]
      rw [h, norm_star]
    rw [hsym]; exact hT02_bd
  have hT11_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖T11 r s‖ ^ 2) ≤ 2 * t2 := by
    have hnorm_sub : ∀ (a : ℂ) (b : ℝ), ‖a - (b : ℂ)‖ ^ 2 = ‖a‖ ^ 2 - 2 * b * a.re + b ^ 2 := by
      intro a b
      have h1 := Complex.normSq_eq_norm_sq (a - (b : ℂ))
      have h2 := Complex.normSq_eq_norm_sq a
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero] at h1 h2; linarith
    have hexp : ∑ r : F2, ∑ s : F2, ‖T11 r s‖ ^ 2 =
        (∑ r : F2, ∑ s : F2, ‖∑ x : F2, G1 r x * star (G1 s x)‖ ^ 2) -
        4 * t2 * (∑ r : F2, ∑ s : F2, D0 r s * (∑ x : F2, G1 r x * star (G1 s x)).re) +
        4 * t2 ^ 2 * (49 / 625 : ℝ) := by
      have hpt : ∀ r s : F2, ‖T11 r s‖ ^ 2 =
          ‖∑ x : F2, G1 r x * star (G1 s x)‖ ^ 2 -
          4 * t2 * (D0 r s * (∑ x : F2, G1 r x * star (G1 s x)).re) +
          4 * t2 ^ 2 * D0 r s ^ 2 := fun r s => by
        dsimp only [T11]; rw [hnorm_sub]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_D0_sq]
    have h1 : ∑ r : F2, ∑ s : F2, ‖∑ x : F2, G1 r x * star (G1 s x)‖ ^ 2 ≤ 4 * t2 ^ 2 := by
      have h := frob_mul_le G1 G1; rw [hG1_sq] at h; linarith
    have h2 : (2 / 25 : ℝ) * t2 ≤ ∑ r : F2, ∑ s : F2, D0 r s * (∑ x : F2, G1 r x * star (G1 s x)).re := by
      have hG1_even : ∀ r x : F2, G1 (-r) x = G1 r x := fun r x => by
        dsimp only [G1]; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
      have hper : ∀ r : F2, (1 / 25 : ℝ) * ∑ x : F2, ‖G1 r x‖ ^ 2 ≤
          ∑ s : F2, D0 r s * (∑ x : F2, G1 r x * star (G1 s x)).re := by
        intro r
        have hdiag : (∑ x : F2, G1 r x * star (G1 r x)).re = ∑ x : F2, ‖G1 r x‖ ^ 2 := by
          have h : (∑ x : F2, G1 r x * star (G1 r x)) = ((∑ x : F2, ‖G1 r x‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; refine Finset.sum_congr rfl fun x _ => by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          rw [h, Complex.ofReal_re]
        have hneg : (∑ x : F2, G1 r x * star (G1 (-r) x)).re = ∑ x : F2, ‖G1 r x‖ ^ 2 := by
          simp_rw [hG1_even]; exact hdiag
        by_cases hr : r = 0
        · subst hr
          have hsum_s : ∑ s : F2, D0 0 s * (∑ x : F2, G1 0 x * star (G1 s x)).re =
              (1 / 25 : ℝ) * ∑ x : F2, ‖G1 0 x‖ ^ 2 := by
            rw [Finset.sum_eq_single (0 : F2)]
            · have hD0 : D0 0 0 = (1 / 25 : ℝ) := by simp [D0]
              rw [hD0, hdiag]
            · intro s _ hs
              have h1 : (0 : F2) ≠ s := hs.symm
              have h2 : (0 : F2) ≠ -s := by intro h; exact hs (neg_eq_zero.mp h.symm)
              simp [D0, h1, h2]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_s]
        · have hne : r ≠ -r := by
            intro h
            have h2 : (2 : ZMod 5) ≠ 0 := by decide
            have : Fact (Nat.Prime 5) := ⟨by decide⟩
            apply hr; funext i
            have hi := congrFun h i
            have h2r : (2 : ZMod 5) * r i = 0 := by change r i = -r i at hi; linear_combination hi
            exact (mul_eq_zero.mp h2r).resolve_left h2
          have hsum_s : ∑ s : F2, D0 r s * (∑ x : F2, G1 r x * star (G1 s x)).re =
              (2 / 25 : ℝ) * ∑ x : F2, ‖G1 r x‖ ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ ({r, -r} : Finset F2))]
            · rw [Finset.sum_pair hne]
              have hD1 : D0 r r = (1 / 25 : ℝ) := by simp [D0]
              have hD2 : D0 r (-r) = (1 / 25 : ℝ) := by simp [D0]
              rw [hD1, hD2, hdiag, hneg]; ring
            · intro s _ hs
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
              have h1 : r ≠ s := Ne.symm hs.1
              have h2 : r ≠ -s := by intro h; apply hs.2; rw [h, neg_neg]
              simp [D0, h1, h2]
          rw [hsum_s]
          linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖G1 r x‖]
      have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper r
      rw [← Finset.mul_sum, hG1_sq] at hsum; linarith
    have htot : ∑ r : F2, ∑ s : F2, ‖T11 r s‖ ^ 2 ≤ (2 * t2) ^ 2 := by
      rw [hexp]; nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith, htot⟩
  have hT12_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖T12 r s‖ ^ 2) ≤ Real.sqrt 2 * rt * t2 := by
    have h := frob_mul_le G1 G2
    rw [hG1_sq, hG2_sq] at h
    have hsq : (Real.sqrt 2 * rt * t2) ^ 2 = (2 * t2) * t2 ^ 2 := by
      have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      calc (Real.sqrt 2 * rt * t2) ^ 2 = (Real.sqrt 2) ^ 2 * rt ^ 2 * t2 ^ 2 := by ring
        _ = (2 * t2) * t2 ^ 2 := by rw [h2, hrt_sq]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by rw [hsq]; exact h⟩
  have hT21_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖T21 r s‖ ^ 2) ≤ Real.sqrt 2 * rt * t2 := by
    have hsym : ∑ r : F2, ∑ s : F2, ‖T21 r s‖ ^ 2 = ∑ r : F2, ∑ s : F2, ‖T12 r s‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have h : T21 s r = star (T12 r s) := by
        dsimp only [T21, T12]; rw [star_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [star_mul, star_star]
      rw [h, norm_star]
    rw [hsym]; exact hT12_bd
  have hT22_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖T22 r s‖ ^ 2) ≤ t2 ^ 2 := by
    have h := frob_mul_le G2 G2; rw [hG2_sq] at h
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hTD4_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖TD4 r s‖ ^ 2) ≤ t2 ^ 2 := by
    have h1 : ∑ r : F2, ∑ s : F2, ‖TD4 r s‖ ^ 2 = (49 / 625 : ℝ) * t2 ^ 4 := by
      have hpt : ∀ r s : F2, ‖TD4 r s‖ ^ 2 = t2 ^ 4 * D0 r s ^ 2 := fun r s => by
        dsimp only [TD4]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      simp_rw [hpt, ← Finset.mul_sum]; rw [sum_D0_sq]; ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by rw [h1]; nlinarith [sq_nonneg t2]⟩
  -- Combine via triangle inequality: ||E - L||_F <= t2 * Bt!
  have hEL_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖E r s - L r s‖ ^ 2) ≤ t2 * Bt := by
    have hrew : (∑ r : F2, ∑ s : F2, ‖E r s - L r s‖ ^ 2) =
        ∑ r : F2, ∑ s : F2,
          ‖(((((T11 r s + T02 r s) + T20 r s) + T12 r s) + T21 r s) + T22 r s) + TD4 r s‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hEL_eq]
    rw [hrew]
    have h1 := frob_norm_add_le (fun r s => ((((T11 r s + T02 r s) + T20 r s) + T12 r s) + T21 r s) + T22 r s) TD4
    have h2 := frob_norm_add_le (fun r s => (((T11 r s + T02 r s) + T20 r s) + T12 r s) + T21 r s) T22
    have h3 := frob_norm_add_le (fun r s => ((T11 r s + T02 r s) + T20 r s) + T12 r s) T21
    have h4 := frob_norm_add_le (fun r s => (T11 r s + T02 r s) + T20 r s) T12
    have h5 := frob_norm_add_le (fun r s => T11 r s + T02 r s) T20
    have h6 := frob_norm_add_le T11 T02
    dsimp only [Bt]; linarith
  exact hEL_bd

private lemma cubic_local_arith_step (rt t2 N w Bt E_norm u_norm L_norm : ℝ)
    (hrt_pos : 0 < rt) (hrt_sq : rt ^ 2 = t2) (hrt_le : rt ≤ 1 / 16)
    (ht2_nn : 0 ≤ t2) (hN_eq : N = 1 + t2) (hw_nn : 0 ≤ w)
    (hBt_lt : Bt < 276 / 100)
    (hw_le : w ≤ 2 * Real.sqrt 2 / 25)
    (hEL : L_norm - t2 * Bt ≤ E_norm)
    (hL_ge : rt * Real.sqrt (56 / 625 + w ^ 2) ≤ L_norm)
    (hu_le : Real.sqrt (2 / 25) * u_norm ≤ rt * w + Real.sqrt (2 / 25) * t2) :
    Real.sqrt (2 / 25) * N * u_norm ≤ E_norm := by
  have hsqrt2 : Real.sqrt 2 < (17 / 12 : ℝ) := by
    have h1 : (2 : ℝ) < (17 / 12) ^ 2 := by norm_num
    have h2 : Real.sqrt 2 < Real.sqrt ((17 / 12) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt2_25 : Real.sqrt (2 / 25) = Real.sqrt 2 / 5 := by
    rw [Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw_lt : w < 17 / 150 := by nlinarith
  have hdiff_ge : (206 / 1000 : ℝ) ≤ Real.sqrt (56 / 625 + w ^ 2) - w := by
    have hsq_ge : (w + 206 / 1000) ^ 2 ≤ 56 / 625 + w ^ 2 := by nlinarith
    have h1 : w + 206 / 1000 ≤ Real.sqrt (56 / 625 + w ^ 2) :=
      Real.le_sqrt_of_sq_le hsq_ge
    linarith
  have hRHS : rt * (w + 33 / 1000) ≤ E_norm := by
    have h1 : t2 * Bt = rt * (rt * Bt) := by rw [← mul_assoc, ← sq, hrt_sq]
    have h2 : rt * Bt < 173 / 1000 := by nlinarith
    nlinarith
  have hLHS : Real.sqrt (2 / 25) * N * u_norm ≤ rt * (w + 19 / 1000) := by
    have hN_nn : 0 ≤ N := by linarith
    have h3 : Real.sqrt (2 / 25) * N * u_norm ≤ N * (rt * w + Real.sqrt (2 / 25) * t2) := by
      have := mul_le_mul_of_nonneg_left hu_le hN_nn
      linarith
    have h4 : N * (rt * w + Real.sqrt (2 / 25) * t2) =
        rt * (w + t2 * w + (1 + t2) * (Real.sqrt (2 / 25) * rt)) := by
      rw [hN_eq, ← hrt_sq]; ring
    rw [h4] at h3
    have ht2_le : t2 ≤ 1 / 256 := by nlinarith
    have h5a : t2 * w ≤ (1 / 256) * (17 / 150) := by nlinarith
    have h5b : Real.sqrt 2 * rt ≤ (17 / 12) * (1 / 16) := by nlinarith
    have h5c : (1 + t2) * (Real.sqrt 2 / 5 * rt) ≤ (257 / 256) * ((17 / 12) * (1 / 16) / 5) := by
      have hnn1 : 0 ≤ Real.sqrt 2 / 5 * rt := by positivity
      nlinarith
    have h5 : t2 * w + (1 + t2) * (Real.sqrt (2 / 25) * rt) ≤ 19 / 1000 := by
      rw [hsqrt2_25]
      have heq : Real.sqrt 2 / 5 * rt = Real.sqrt 2 / 5 * rt := rfl
      linarith
    nlinarith
  nlinarith

private lemma cubic_u_bounds (t : ZMod 5) (h : F2 → ℂ)
    (horth : ∑ x : F2, star (cubicState t x) * h x = 0) :
    let φ := cubicState t
    let z : F2 → ℂ := fun x => φ x + h x
    let N : ℝ := ∑ x : F2, ‖z x‖ ^ 2
    let t2 : ℝ := ∑ x : F2, ‖h x‖ ^ 2
    let u : F2 → ℝ := fun x => ‖z x‖ ^ 2 - N / 25
    let u1 : F2 → ℝ := fun x => 2 * (star (φ x) * h x).re
    N = 1 + t2 ∧
      Real.sqrt (∑ x : F2, u x ^ 2) ≤ Real.sqrt (∑ x : F2, u1 x ^ 2) + t2 ∧
      ∑ x : F2, u1 x ^ 2 ≤ (4 / 25 : ℝ) * t2 := by
  intro φ z N t2 u u1
  have ht2_nn : 0 ≤ t2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN_eq : N = 1 + t2 := by
    have hpt : ∀ x : F2, ‖z x‖ ^ 2 = (1 / 25 : ℝ) + 2 * (star (φ x) * h x).re + ‖h x‖ ^ 2 := fun x => by
      dsimp only [z]
      have h1 := Complex.normSq_eq_norm_sq (φ x + h x)
      have h2 := Complex.normSq_eq_norm_sq (φ x)
      have h3 := Complex.normSq_eq_norm_sq (h x)
      have hφ : ‖φ x‖ ^ 2 = (1 / 25 : ℝ) := by
        dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 h3 ⊢
      linarith
    dsimp only [N]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_F2, nsmul_eq_mul]
    have hre0 : ∑ x : F2, (star (φ x) * h x).re = 0 := by
      have h := congrArg Complex.re horth; simp only [Complex.re_sum, Complex.zero_re] at h; exact h
    rw [hre0]; dsimp only [t2]; ring
  have hu_diff_bd : Real.sqrt (∑ x : F2, (u x - u1 x) ^ 2) ≤ t2 := by
    have hpt : ∀ x : F2, u x - u1 x = ‖h x‖ ^ 2 - t2 / 25 := fun x => by
      dsimp only [u, u1, z]
      have h1 := Complex.normSq_eq_norm_sq (φ x + h x)
      have h2 := Complex.normSq_eq_norm_sq (φ x)
      have h3 := Complex.normSq_eq_norm_sq (h x)
      have hφ : ‖φ x‖ ^ 2 = (1 / 25 : ℝ) := by
        dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 h3 ⊢
      rw [hN_eq]; linarith
    have hexp : ∑ x : F2, (u x - u1 x) ^ 2 = (∑ x : F2, (‖h x‖ ^ 2) ^ 2) - t2 ^ 2 / 25 := by
      simp_rw [hpt]
      have hsq : ∀ x : F2, (‖h x‖ ^ 2 - t2 / 25) ^ 2 =
          (‖h x‖ ^ 2) ^ 2 - (2 * t2 / 25) * ‖h x‖ ^ 2 + t2 ^ 2 / 625 := fun x => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, card_F2, nsmul_eq_mul]
      dsimp only [t2]; ring
    have hle : ∑ x : F2, (‖h x‖ ^ 2) ^ 2 ≤ t2 ^ 2 :=
      sum_sq_le_sq_sum_nonneg Finset.univ (fun x => ‖h x‖ ^ 2) fun _ _ => sq_nonneg _
    exact Real.sqrt_le_iff.mpr ⟨ht2_nn, by linarith [sq_nonneg t2]⟩
  have hu_le : Real.sqrt (∑ x : F2, u x ^ 2) ≤ Real.sqrt (∑ x : F2, u1 x ^ 2) + t2 := by
    have ha : 0 ≤ ∑ x : F2, u1 x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb : 0 ≤ ∑ x : F2, (u x - u1 x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : F2 => |u1 x|) (fun x : F2 => |u x - u1 x|)
    simp_rw [sq_abs] at hcs
    have hcross : ∑ x : F2, u1 x * (u x - u1 x) ≤
        Real.sqrt (∑ x : F2, u1 x ^ 2) * Real.sqrt (∑ x : F2, (u x - u1 x) ^ 2) := by
      have h1 : ∑ x : F2, u1 x * (u x - u1 x) ≤ ∑ x : F2, |u1 x| * |u x - u1 x| :=
        Finset.sum_le_sum fun x _ => by rw [← abs_mul]; exact le_abs_self _
      have h2 : ∑ x : F2, |u1 x| * |u x - u1 x| ≤
          Real.sqrt ((∑ x : F2, u1 x ^ 2) * (∑ x : F2, (u x - u1 x) ^ 2)) :=
        Real.le_sqrt_of_sq_le hcs
      rw [Real.sqrt_mul ha] at h2; linarith
    have hsq : ∑ x : F2, u x ^ 2 ≤ (Real.sqrt (∑ x : F2, u1 x ^ 2) + Real.sqrt (∑ x : F2, (u x - u1 x) ^ 2)) ^ 2 := by
      have hexp : ∑ x : F2, u x ^ 2 =
          (∑ x : F2, u1 x ^ 2) + 2 * (∑ x : F2, u1 x * (u x - u1 x)) + ∑ x : F2, (u x - u1 x) ^ 2 := by
        have hpt : ∀ x : F2, u x ^ 2 = u1 x ^ 2 + 2 * (u1 x * (u x - u1 x)) + (u x - u1 x) ^ 2 :=
          fun x => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsqA := Real.sq_sqrt ha
      have hsqB := Real.sq_sqrt hb
      nlinarith
    have hle1 : Real.sqrt (∑ x : F2, u x ^ 2) ≤
        Real.sqrt (∑ x : F2, u1 x ^ 2) + Real.sqrt (∑ x : F2, (u x - u1 x) ^ 2) :=
      Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩
    linarith
  have hu1_le_t2 : ∑ x : F2, u1 x ^ 2 ≤ (4 / 25 : ℝ) * t2 := by
    have hpt : ∀ x : F2, u1 x ^ 2 ≤ (4 / 25 : ℝ) * ‖h x‖ ^ 2 := by
      intro x; dsimp only [u1]
      have h1 : |(star (φ x) * h x).re| ≤ ‖φ x‖ * ‖h x‖ := by
        calc |(star (φ x) * h x).re| ≤ ‖star (φ x) * h x‖ := Complex.abs_re_le_norm _
          _ = ‖φ x‖ * ‖h x‖ := by rw [norm_mul, norm_star]
      have hsq : ((star (φ x) * h x).re) ^ 2 ≤ ‖φ x‖ ^ 2 * ‖h x‖ ^ 2 := by
        have h2 : |(star (φ x) * h x).re| ^ 2 ≤ (‖φ x‖ * ‖h x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow] at h2
        exact h2
      have hφ : ‖φ x‖ ^ 2 = (1 / 25 : ℝ) := by
        dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
      nlinarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [← Finset.mul_sum] at hsum; exact hsum
  exact ⟨hN_eq, hu_le, hu1_le_t2⟩

private lemma purity_ge_of_near_cubic_base (t : ZMod 5) (ht : t = 0 ∨ t = 1)
    (h : F2 → ℂ) (horth : ∑ x : F2, star (cubicState t x) * h x = 0)
    (htle : ∑ x : F2, ‖h x‖ ^ 2 ≤ (1 / 256 : ℝ)) :
    let z : F2 → ℂ := fun x => cubicState t x + h x
    let N : ℝ := ∑ x : F2, ‖z x‖ ^ 2
    (49 / 625 : ℝ) * N ^ 4 ≤ purity z := by
  intro z N
  let φ := cubicState t
  let t2 : ℝ := ∑ x : F2, ‖h x‖ ^ 2
  have ht2_nn : 0 ≤ t2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let rt : ℝ := Real.sqrt t2
  have hrt_nn : 0 ≤ rt := Real.sqrt_nonneg _
  have hrt_sq : rt ^ 2 = t2 := Real.sq_sqrt ht2_nn
  have hrt_le : rt ≤ (1 / 16 : ℝ) := by
    have h1 : (1 / 16 : ℝ) = Real.sqrt (1 / 256) := by
      rw [show (1 / 256 : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1]; exact Real.sqrt_le_sqrt htle
  by_cases ht0 : t2 = 0
  · have hh0 : ∀ x : F2, h x = 0 := by
      intro x
      have hle : ‖h x‖ ^ 2 ≤ 0 := by
        rw [← ht0]
        exact Finset.single_le_sum (fun y _ => sq_nonneg ‖h y‖) (Finset.mem_univ x)
      have h0 : ‖h x‖ = 0 := by nlinarith [norm_nonneg (h x)]
      exact norm_eq_zero.mp h0
    have hz_eq : z = φ := by funext x; dsimp only [z]; rw [hh0 x, add_zero]
    have hG := Gram_deviation_id φ
    dsimp only at hG
    have hNφ : ∑ x : F2, ‖φ x‖ ^ 2 = 1 := by
      have hpt : ∀ x : F2, ‖φ x‖ ^ 2 = (1 / 25 : ℝ) := fun x => by
        dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_F2, nsmul_eq_mul]; norm_num
    have huφ : ∀ x : F2, ‖φ x‖ ^ 2 - (∑ y : F2, ‖φ y‖ ^ 2) / 25 = 0 := fun x => by
      rw [hNφ]; dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
    simp_rw [huφ] at hG
    have hEnn : 0 ≤ ∑ r : F2, ∑ s : F2, ‖Kmat φ r s - ((∑ x : F2, ‖φ x‖ ^ 2) ^ 2 * D0 r s : ℝ)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hN_eq : N = ∑ x : F2, ‖φ x‖ ^ 2 := by dsimp only [N]; rw [hz_eq]
    rw [hz_eq, hN_eq]
    simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, sub_zero] at hG
    linarith
  have hrt_pos : 0 < rt := lt_of_le_of_ne hrt_nn (fun h0 => ht0 (by rw [← hrt_sq, ← h0]; ring))
  let G0 : F2 → F2 → ℂ := fun r x => φ (x + r) * φ (x - r)
  let G1 : F2 → F2 → ℂ := fun r x => φ (x + r) * h (x - r) + h (x + r) * φ (x - r)
  let L : F2 → F2 → ℂ := fun r s => ∑ x : F2, (G0 r x * star (G1 s x) + G1 r x * star (G0 s x))
  let E : F2 → F2 → ℂ := fun r s => Kmat z r s - ((N ^ 2 * D0 r s : ℝ) : ℂ)
  let u : F2 → ℝ := fun x => ‖z x‖ ^ 2 - N / 25
  let u1 : F2 → ℝ := fun x => 2 * (star (φ x) * h x).re
  let Bt : ℝ := 2 + 2 * Real.sqrt (2 / 25) + 2 * Real.sqrt 2 * rt + 2 * t2
  have ⟨hN_eq, hu_le, hu1_le_t2⟩ := cubic_u_bounds t h horth
  have hEL_bd : Real.sqrt (∑ r : F2, ∑ s : F2, ‖E r s - L r s‖ ^ 2) ≤ t2 * Bt := cubic_EL_bd t ht h horth
  have hE_ge : Real.sqrt (∑ r : F2, ∑ s : F2, ‖L r s‖ ^ 2) - t2 * Bt ≤
      Real.sqrt (∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2) := by
    have htr := frob_norm_add_le E (fun r s => L r s - E r s)
    have heq1 : (∑ r : F2, ∑ s : F2, ‖E r s + (L r s - E r s)‖ ^ 2) =
        ∑ r : F2, ∑ s : F2, ‖L r s‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring_nf
    have heq2 : (∑ r : F2, ∑ s : F2, ‖L r s - E r s‖ ^ 2) =
        ∑ r : F2, ∑ s : F2, ‖E r s - L r s‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [norm_sub_rev]
    rw [heq1, heq2] at htr; linarith
  have hhess := cubic_hessian_lb t ht h horth
  have hsqrt2 : Real.sqrt 2 < (17 / 12 : ℝ) := by
    have h1 : (2 : ℝ) < (17 / 12) ^ 2 := by norm_num
    have h2 : Real.sqrt 2 < Real.sqrt ((17 / 12) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hsqrt2_25 : Real.sqrt (2 / 25) = Real.sqrt 2 / 5 := by
    rw [Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBt_lt : Bt < (276 / 100 : ℝ) := by
    dsimp only [Bt]; rw [hsqrt2_25]; nlinarith
  set w := Real.sqrt (2 / 25) * Real.sqrt (∑ x : F2, u1 x ^ 2) / rt
  have hw_nn : 0 ≤ w := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hrt_nn
  have hw_le : w ≤ 2 * Real.sqrt 2 / 25 := by
    have h1 : Real.sqrt (∑ x : F2, u1 x ^ 2) ≤ (2 / 5 : ℝ) * rt := by
      have hsq : ((2 / 5 : ℝ) * rt) ^ 2 = (4 / 25 : ℝ) * t2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hrt_nn, by linarith⟩
    have h2 : Real.sqrt (2 / 25) * Real.sqrt (∑ x : F2, u1 x ^ 2) ≤ (2 * Real.sqrt 2 / 25) * rt := by
      rw [hsqrt2_25]; nlinarith [Real.sqrt_nonneg 2]
    exact (div_le_iff₀ hrt_pos).mpr h2
  have hL_ge : rt * Real.sqrt (56 / 625 + w ^ 2) ≤ Real.sqrt (∑ r : F2, ∑ s : F2, ‖L r s‖ ^ 2) := by
    have hsq : (rt * Real.sqrt (56 / 625 + w ^ 2)) ^ 2 =
        (56 / 625 : ℝ) * t2 + (2 / 25 : ℝ) * (∑ x : F2, u1 x ^ 2) := by
      have hpos : 0 ≤ (56 / 625 : ℝ) + w ^ 2 := add_nonneg (by norm_num) (sq_nonneg _)
      have hw2 : rt ^ 2 * w ^ 2 = (2 / 25 : ℝ) * ∑ x : F2, u1 x ^ 2 := by
        dsimp only [w]
        have hsq2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 25)
        have hsqu1 := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (u1 x))
        have hne : rt ≠ 0 := ne_of_gt hrt_pos
        field_simp [hne]; nlinarith
      rw [hrt_sq] at hw2
      rw [mul_pow, Real.sq_sqrt hpos, mul_add, hrt_sq]; linarith
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hu_scaled : Real.sqrt (2 / 25) * Real.sqrt (∑ x : F2, u x ^ 2) ≤
      rt * w + Real.sqrt (2 / 25) * t2 := by
    have h1 : Real.sqrt (2 / 25) * Real.sqrt (∑ x : F2, u1 x ^ 2) = rt * w := by
      dsimp only [w]; exact (mul_div_cancel₀ _ (ne_of_gt hrt_pos)).symm
    have h2 := mul_le_mul_of_nonneg_left hu_le (Real.sqrt_nonneg (2 / 25))
    linarith
  have hgap : Real.sqrt (2 / 25) * N * Real.sqrt (∑ x : F2, u x ^ 2) ≤
      Real.sqrt (∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2) :=
    cubic_local_arith_step rt t2 N w Bt
      (Real.sqrt (∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2))
      (Real.sqrt (∑ x : F2, u x ^ 2))
      (Real.sqrt (∑ r : F2, ∑ s : F2, ‖L r s‖ ^ 2))
      hrt_pos hrt_sq hrt_le ht2_nn hN_eq hw_nn hBt_lt hw_le hE_ge hL_ge hu_scaled
  have hsq_gap : (2 * N ^ 2 / 25) * (∑ x : F2, u x ^ 2) ≤ ∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2 := by
    have hnnL : 0 ≤ Real.sqrt (2 / 25) * N * Real.sqrt (∑ x : F2, u x ^ 2) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (Real.sqrt_nonneg _)
    have hsq := pow_le_pow_left₀ hnnL hgap 2
    have hE_nn : 0 ≤ ∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu_nn : 0 ≤ ∑ x : F2, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hE_nn, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 25),
      Real.sq_sqrt hu_nn] at hsq
    linarith
  have hGram : purity z - (49 / 625 : ℝ) * N ^ 4 =
      (∑ r : F2, ∑ s : F2, ‖E r s‖ ^ 2) - (2 * N ^ 2 / 25) * ∑ x : F2, u x ^ 2 :=
    Gram_deviation_id z
  linarith

private lemma purity_ge_of_inner_near_cubic (t : ZMod 5) (ht : t = 0 ∨ t = 1)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hnear : (256 / 257 : ℝ) ≤ ‖∑ x : F2, star (cubicState t x) * ψ x‖ ^ 2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let φ := cubicState t
  let c : ℂ := ∑ x : F2, star (φ x) * ψ x
  have hc_sq : (256 / 257 : ℝ) ≤ ‖c‖ ^ 2 := hnear
  have hc_pos : 0 < ‖c‖ := by
    have hne : ‖c‖ ≠ 0 := by intro h0; rw [h0] at hc_sq; norm_num at hc_sq
    exact lt_of_le_of_ne (norm_nonneg c) (Ne.symm hne)
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hc_pos)
  -- Put z = (1 / c) * ψ = φ + h! Then <φ, z> = 1 => <φ, h> = 0, and ||z||^2 = 1 / ||c||^2 = 1 + ||h||^2!
  let z : F2 → ℂ := fun x => c⁻¹ * ψ x
  let h : F2 → ℂ := fun x => z x - φ x
  have hφ_norm : ∑ x : F2, ‖φ x‖ ^ 2 = 1 := by
    have hpt : ∀ x : F2, ‖φ x‖ ^ 2 = (1 / 25 : ℝ) := fun x => by
      dsimp only [φ, cubicState]; rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_F2, nsmul_eq_mul]; norm_num
  have hφ_inner : ∑ x : F2, star (φ x) * φ x = 1 := by
    have h1 : (∑ x : F2, star (φ x) * φ x) = ((∑ x : F2, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hφ_norm]; simp
  have horth : ∑ x : F2, star (φ x) * h x = 0 := by
    dsimp only [h, z]
    have hexp : ∑ x : F2, star (φ x) * (c⁻¹ * ψ x - φ x) =
        c⁻¹ * (∑ x : F2, star (φ x) * ψ x) - ∑ x : F2, star (φ x) * φ x := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, hφ_inner]
    change c⁻¹ * c - 1 = 0
    rw [inv_mul_cancel₀ hc_ne, sub_self]
  have hz_norm : ∑ x : F2, ‖z x‖ ^ 2 = (‖c‖ ^ 2)⁻¹ := by
    dsimp only [z]
    simp_rw [norm_mul, norm_inv, mul_pow, ← Finset.mul_sum]
    rw [hψ, mul_one, inv_pow]
  have hh_norm : ∑ x : F2, ‖h x‖ ^ 2 = (‖c‖ ^ 2)⁻¹ - 1 := by
    have hpt : ∀ x : F2, ‖z x‖ ^ 2 = ‖φ x‖ ^ 2 + 2 * (star (φ x) * h x).re + ‖h x‖ ^ 2 := by
      intro x
      have hz_eq : z x = φ x + h x := by dsimp only [h]; ring
      rw [hz_eq]
      have h1 := Complex.normSq_eq_norm_sq (φ x + h x)
      have h2 := Complex.normSq_eq_norm_sq (φ x)
      have h3 := Complex.normSq_eq_norm_sq (h x)
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2 h3 ⊢
      linarith
    have hsum : ∑ x : F2, ‖z x‖ ^ 2 = (∑ x : F2, ‖φ x‖ ^ 2) +
        2 * (∑ x : F2, (star (φ x) * h x).re) + ∑ x : F2, ‖h x‖ ^ 2 := by
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hre0 : ∑ x : F2, (star (φ x) * h x).re = 0 := by
      have h0 := congrArg Complex.re horth; simp only [Complex.re_sum, Complex.zero_re] at h0; exact h0
    rw [hφ_norm, hre0, hz_norm] at hsum; linarith
  have htle : ∑ x : F2, ‖h x‖ ^ 2 ≤ (1 / 256 : ℝ) := by
    rw [hh_norm]
    have hinv : (‖c‖ ^ 2)⁻¹ ≤ (257 / 256 : ℝ) := by
      have h1 : (256 / 257 : ℝ)⁻¹ = (257 / 256 : ℝ) := by norm_num
      rw [← h1]
      exact inv_anti₀ (by norm_num) hc_sq
    linarith
  have hbase := purity_ge_of_near_cubic_base t ht h horth htle
  dsimp only at hbase
  have hzeq : ∀ x : F2, cubicState t x + h x = z x := fun x => by dsimp only [h, φ]; ring
  simp_rw [hzeq] at hbase
  rw [hz_norm] at hbase
  have hpz : purity z = (‖c‖ ^ 8)⁻¹ * purity ψ := by
    dsimp only [z]; rw [purity_smul, norm_inv, inv_pow]
  rw [hpz] at hbase
  have hc8_pos : 0 < ‖c‖ ^ 8 := pow_pos hc_pos 8
  have hinv8 : ((‖c‖ ^ 2)⁻¹) ^ 4 = (‖c‖ ^ 8)⁻¹ := by rw [← inv_pow]; ring
  rw [hinv8] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase (le_of_lt hc8_pos)
  have hcancel : ‖c‖ ^ 8 * (‖c‖ ^ 8)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hc8_pos)
  nlinarith

/-! ### Part 5: Exact GL(2,5) classification of all 240 nondegenerate p=5 cubics -/

private def cubicLutRow : ℕ → List ℕ
  | 0 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1 => [0,60,0,0,220,66,0,0,222,0,224,0,62,0,0,226,0,68,0,0,64,0,0,228,0]
  | 2 => [0,0,170,110,0,118,0,0,0,176,172,116,0,0,0,178,114,0,0,0,112,0,0,0,174]
  | 3 => [0,0,160,120,0,162,124,0,0,0,128,0,0,0,164,122,0,0,0,166,168,126,0,0,0]
  | 4 => [0,70,0,0,210,214,0,78,0,0,76,0,0,218,0,74,0,0,212,0,216,0,72,0,0]
  | 5 => [0,0,0,0,0,252,253,0,0,259,0,113,0,0,169,0,0,67,215,0,254,0,257,255,0]
  | 6 => [0,61,219,0,0,0,354,0,345,355,0,0,0,0,0,352,293,0,0,359,0,163,0,117,0]
  | 7 => [0,167,0,111,0,0,0,0,65,213,454,0,441,295,0,0,0,0,0,0,0,0,347,452,399]
  | 8 => [0,0,161,0,115,0,69,217,0,0,304,0,297,305,0,0,0,0,0,0,0,309,302,303,0]
  | 9 => [0,0,0,63,211,0,393,405,0,404,0,0,0,0,0,402,341,0,0,299,0,0,165,0,119]
  | 10 => [0,0,0,0,0,0,133,0,0,189,362,0,757,755,0,316,753,0,0,759,0,0,87,235,0]
  | 11 => [0,0,0,83,231,0,0,0,0,0,0,0,185,0,139,0,873,905,0,414,266,821,0,0,779]
  | 12 => [0,0,181,0,135,262,0,777,805,0,0,809,318,803,0,0,89,237,0,0,0,0,0,0,0]
  | 13 => [0,187,0,131,0,268,0,921,775,0,0,0,827,360,879,0,0,0,85,233,0,0,0,0,0]
  | 14 => [0,81,239,0,0,0,0,0,0,0,0,183,0,137,0,0,310,0,825,855,264,773,0,0,859]
  | 15 => [0,0,0,0,0,0,0,77,225,0,502,373,0,0,429,504,0,327,475,0,0,123,0,0,179]
  | 16 => [0,0,0,73,221,652,329,0,0,375,0,273,421,0,654,0,0,175,0,129,0,0,0,0,0]
  | 17 => [0,0,171,0,125,0,0,0,0,0,0,79,227,0,0,0,321,552,275,0,554,0,479,377,0]
  | 18 => [0,177,0,121,0,0,0,0,0,0,0,0,0,75,223,0,0,277,702,471,704,0,425,323,0]
  | 19 => [0,71,229,0,0,602,427,0,0,473,0,604,0,371,279,0,173,0,127,0,0,0,0,0,0]
  | 20 => [0,0,0,0,0,878,0,597,745,0,0,0,97,245,0,0,143,0,0,199,824,643,0,0,699]
  | 21 => [0,91,249,0,0,0,193,0,147,0,776,697,0,0,743,0,0,0,0,0,0,820,0,641,549]
  | 22 => [0,197,0,141,0,0,0,547,870,741,0,0,0,0,0,772,0,695,593,0,0,0,0,95,243]
  | 23 => [0,0,191,0,145,0,591,822,545,0,0,0,0,0,0,778,0,749,647,0,0,99,247,0,0]
  | 24 => [0,0,0,93,241,0,0,195,0,149,774,599,0,0,645,0,0,0,0,0,0,543,691,0,926]
  | _ => []

private def cubicLutGet (hi lo : ℕ) : ℕ :=
  (cubicLutRow hi).getD lo 0

private def checkCubicEntry (hi lo : ℕ) : Bool :=
  let idx := hi * 25 + lo
  let a : ZMod 5 := (idx / 125 : ℕ)
  let b : ZMod 5 := ((idx / 25) % 5 : ℕ)
  let c : ZMod 5 := ((idx / 5) % 5 : ℕ)
  let d : ZMod 5 := (idx % 5 : ℕ)
  let disc : ZMod 5 := (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2)
  if disc == 2 || disc == 3 then
    let code := cubicLutGet hi lo
    let t : ZMod 5 := (code % 2 : ℕ)
    let q1 := code / 2
    let m11 : ZMod 5 := (q1 % 5 : ℕ)
    let q2 := q1 / 5
    let m10 : ZMod 5 := (q2 % 5 : ℕ)
    let q3 := q2 / 5
    let m01 : ZMod 5 := (q3 % 5 : ℕ)
    let m00 : ZMod 5 := ((q3 / 5) % 5 : ℕ)
    let det := m00 * m11 - m01 * m10
    let ca := m00 ^ 3 + m00 * m10 ^ 2 + t * m10 ^ 3
    let cb := 3 * m00 ^ 2 * m01 + m01 * m10 ^ 2 + 2 * m00 * m10 * m11 + 3 * t * m10 ^ 2 * m11
    let cc := 3 * m00 * m01 ^ 2 + m00 * m11 ^ 2 + 2 * m01 * m10 * m11 + 3 * t * m10 * m11 ^ 2
    let cd := m01 ^ 3 + m01 * m11 ^ 2 + t * m11 ^ 3
    (det != 0) && (ca == a) && (cb == b) && (cc == c) && (cd == d)
  else true

private lemma checkCubicLut_ok :
    ∀ hi : Fin 25, ∀ lo : Fin 25, checkCubicEntry hi.val lo.val = true := by
  decide

private lemma nondegen_cubic_gl2 (a b c d : ZMod 5)
    (hdisc : (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 2 ∨
      (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 3) :
    ∃ (m00 m01 m10 m11 t : ZMod 5), (t = 0 ∨ t = 1) ∧ m00 * m11 - m01 * m10 ≠ 0 ∧
      ∀ x : F2, a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 + d * (x 1) ^ 3 =
        cubicExp t (linMap m00 m01 m10 m11 x) := by
  have ha := a.val_lt; have hb := b.val_lt; have hc := c.val_lt; have hd := d.val_lt
  let hi : Fin 25 := ⟨a.val * 5 + b.val, by omega⟩
  let lo : Fin 25 := ⟨c.val * 5 + d.val, by omega⟩
  have hall := checkCubicLut_ok hi lo
  unfold checkCubicEntry at hall
  have hidx_a : (hi.val * 25 + lo.val) / 125 = a.val := by dsimp only [hi, lo]; omega
  have hidx_b : ((hi.val * 25 + lo.val) / 25) % 5 = b.val := by dsimp only [hi, lo]; omega
  have hidx_c : ((hi.val * 25 + lo.val) / 5) % 5 = c.val := by dsimp only [hi, lo]; omega
  have hidx_d : (hi.val * 25 + lo.val) % 5 = d.val := by dsimp only [hi, lo]; omega
  have ha_eq : (((hi.val * 25 + lo.val) / 125 : ℕ) : ZMod 5) = a := by
    rw [hidx_a, ZMod.natCast_zmod_val]
  have hb_eq : ((((hi.val * 25 + lo.val) / 25) % 5 : ℕ) : ZMod 5) = b := by
    rw [hidx_b, ZMod.natCast_zmod_val]
  have hc_eq : ((((hi.val * 25 + lo.val) / 5) % 5 : ℕ) : ZMod 5) = c := by
    rw [hidx_c, ZMod.natCast_zmod_val]
  have hd_eq : (((hi.val * 25 + lo.val) % 5 : ℕ) : ZMod 5) = d := by
    rw [hidx_d, ZMod.natCast_zmod_val]
  dsimp only at hall
  rw [ha_eq, hb_eq, hc_eq, hd_eq] at hall
  have hcond : (((a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) == (2 : ZMod 5)) ||
      ((a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) == (3 : ZMod 5))) = true := by
    rcases hdisc with h2 | h3
    · rw [h2]; rfl
    · rw [h3]; rfl
  rw [if_pos hcond] at hall
  set code := cubicLutGet hi.val lo.val
  set t : ZMod 5 := ((code % 2 : ℕ) : ZMod 5)
  set m11 : ZMod 5 := (((code / 2) % 5 : ℕ) : ZMod 5)
  set m10 : ZMod 5 := (((code / 2 / 5) % 5 : ℕ) : ZMod 5)
  set m01 : ZMod 5 := (((code / 2 / 5 / 5) % 5 : ℕ) : ZMod 5)
  set m00 : ZMod 5 := (((code / 2 / 5 / 5 / 5) % 5 : ℕ) : ZMod 5)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hall
  rcases hall with ⟨⟨⟨⟨hdet, hca⟩, hcb⟩, hcc⟩, hcd⟩
  refine ⟨m00, m01, m10, m11, t, ?_, hdet, ?_⟩
  · dsimp only [t]
    have h2 : code % 2 = 0 ∨ code % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · left; rw [h0]; rfl
    · right; rw [h1]; rfl
  · intro x
    simp only [cubicExp, linMap, pair, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [← hca, ← hcb, ← hcc, ← hcd]
    ring

private lemma purity_ge_of_near_any_cubic (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d q0 q1 q2 l0 l1 : ZMod 5)
    (hdisc : (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 2 ∨
      (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 3)
    (hnear : (256 / 257 : ℝ) ≤ ‖∑ x : F2, star ((1 / 5 : ℂ) *
      ω ^ (a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 + d * (x 1) ^ 3 +
        q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val) * ψ x‖ ^ 2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases nondegen_cubic_gl2 a b c d hdisc with ⟨m00, m01, m10, m11, t, ht, hdet, hcubic⟩
  let q : F2 → ZMod 5 := fun x =>
    q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1
  let ψ1 : F2 → ℂ := fun x => ω ^ (-q x).val * ψ x
  have hnorm1 : IsNormalized ψ1 := by
    unfold IsNormalized at hψ ⊢
    rw [← hψ]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [ψ1]; rw [norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  have hp1 : purity ψ1 = purity ψ := by
    have hqneg : ∀ x : F2, -q x = (-q0) * (x 0) ^ 2 + (-q1) * x 0 * x 1 + (-q2) * (x 1) ^ 2 +
        (-l0) * x 0 + (-l1) * x 1 := fun x => by dsimp only [q]; ring
    have hfun : ψ1 = fun x => ω ^ ((-q0) * (x 0) ^ 2 + (-q1) * x 0 * x 1 + (-q2) * (x 1) ^ 2 +
        (-l0) * x 0 + (-l1) * x 1).val * ψ x := by funext x; dsimp only [ψ1]; rw [hqneg]
    rw [hfun]; exact purity_quad_phase (-q0) (-q1) (-q2) (-l0) (-l1) ψ
  let e := linEquiv m00 m01 m10 m11 hdet
  let det := m00 * m11 - m01 * m10
  let inv := det⁻¹
  have hdet_inv : (inv * m11) * (inv * m00) - (inv * (-m01)) * (inv * (-m10)) ≠ 0 := by
    have h1 : (inv * m11) * (inv * m00) - (inv * (-m01)) * (inv * (-m10)) = inv ^ 2 * det := by
      dsimp only [det]; ring
    rw [h1]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hdet)) hdet
  let ψ2 : F2 → ℂ := fun y => ψ1 (linMap (inv * m11) (inv * (-m01)) (inv * (-m10)) (inv * m00) y)
  have hnorm2 : IsNormalized ψ2 := isNormalized_comp_lin ψ1 hnorm1 _ _ _ _ hdet_inv
  have hp2 : purity ψ2 = purity ψ1 := purity_comp_lin ψ1 _ _ _ _ hdet_inv
  rw [← hp1, ← hp2]
  refine purity_ge_of_inner_near_cubic t ht ψ2 hnorm2 ?_
  have hinner_eq : (∑ y : F2, star (cubicState t y) * ψ2 y) =
      ∑ x : F2, star ((1 / 5 : ℂ) *
        ω ^ (a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 + d * (x 1) ^ 3 +
          q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val) * ψ x := by
    refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
    change star ((1 / 5 : ℂ) * ω ^ (a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 +
        d * (x 1) ^ 3 + q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val) * ψ x =
      star (cubicState t (e x)) * ψ1 (e.symm (e x))
    rw [e.symm_apply_apply]
    dsimp only [cubicState, ψ1]
    have hsum_exp : a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 +
        d * (x 1) ^ 3 + q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1 =
        cubicExp t (e x) + q x := by
      have h1 := hcubic x
      dsimp only [q]; change _ = cubicExp t (linMap m00 m01 m10 m11 x) + _; linear_combination h1
    rw [hsum_exp, omega_pow_add]
    simp only [star_mul, star_omega_pow]
    ring
  rw [hinner_eq]; exact hnear

/-! ### Part 6: Remaining extremal dense core split into H1 (19..21), H2 (22..24), H3 (25) -/

open Classical in
/-- Extremal dense core (19 <= |supp psi| <= 21), excluding all GL(2,5)-rotated conditional-
stabilizer states and the projective basin ||<phi, psi>||^2 >= 256/257 around all 150,000
nondegenerate p=5 cubic-phase minimizers (both Clifford orbits). -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    19 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 21 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (∀ m00 m01 m10 m11 : ZMod 5, m00 * m11 - m01 * m10 ≠ 0 →
      ¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
        ψ x = (1 / 5 : ℂ) * g (m00 * x 0 + m01 * x 1) *
          ω ^ (κ * (m10 * x 0 + m11 * x 1) ^ 3 + A (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1) ^ 2 +
            B (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1)).val) →
    (∀ a b c d q0 q1 q2 l0 l1 : ZMod 5,
      ((a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 2 ∨
       (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 3) →
      ‖∑ x : F2, star ((1 / 5 : ℂ) *
        ω ^ (a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 + d * (x 1) ^ 3 +
          q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val) * ψ x‖ ^ 2 <
        (256 / 257 : ℝ)) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Extremal dense core (22 <= |supp psi| <= 24), excluding all GL(2,5)-rotated conditional-
stabilizer states and the projective basin ||<phi, psi>||^2 >= 256/257 around all 150,000
nondegenerate p=5 cubic-phase minimizers (both Clifford orbits). -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    22 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 24 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (∀ m00 m01 m10 m11 : ZMod 5, m00 * m11 - m01 * m10 ≠ 0 →
      ¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
        ψ x = (1 / 5 : ℂ) * g (m00 * x 0 + m01 * x 1) *
          ω ^ (κ * (m10 * x 0 + m11 * x 1) ^ 3 + A (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1) ^ 2 +
            B (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1)).val) →
    (∀ a b c d q0 q1 q2 l0 l1 : ZMod 5,
      ((a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 2 ∨
       (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 3) →
      ‖∑ x : F2, star ((1 / 5 : ℂ) *
        ω ^ (a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 + d * (x 1) ^ 3 +
          q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val) * ψ x‖ ^ 2 <
        (256 / 257 : ℝ)) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Full-support extremal core (|supp psi| = 25), excluding all GL(2,5)-rotated conditional-
stabilizer states and the projective basin ||<phi, psi>||^2 >= 256/257 around all 150,000
nondegenerate p=5 cubic-phase minimizers (both Clifford orbits). -/
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 25 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (∀ m00 m01 m10 m11 : ZMod 5, m00 * m11 - m01 * m10 ≠ 0 →
      ¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
        ψ x = (1 / 5 : ℂ) * g (m00 * x 0 + m01 * x 1) *
          ω ^ (κ * (m10 * x 0 + m11 * x 1) ^ 3 + A (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1) ^ 2 +
            B (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1)).val) →
    (∀ a b c d q0 q1 q2 l0 l1 : ZMod 5,
      ((a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 2 ∨
       (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 3) →
      ‖∑ x : F2, star ((1 / 5 : ℂ) *
        ω ^ (a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 + d * (x 1) ^ 3 +
          q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val) * ψ x‖ ^ 2 <
        (256 / 257 : ℝ)) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 ψ hψ h19 hP2 hQ _hDiff hMub _hVar hRlo hRhi _hCX _hCY
  by_cases hGL : ∃ m00 m01 m10 m11 : ZMod 5, m00 * m11 - m01 * m10 ≠ 0 ∧
      ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
        ψ x = (1 / 5 : ℂ) * g (m00 * x 0 + m01 * x 1) *
          ω ^ (κ * (m10 * x 0 + m11 * x 1) ^ 3 + A (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1) ^ 2 +
            B (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1)).val
  · rcases hGL with ⟨m00, m01, m10, m11, hdet, g, A, B, κ, hform⟩
    exact purity_ge_of_condStabGL ψ hψ m00 m01 m10 m11 hdet g A B κ hform
  by_cases hCub : ∃ a b c d q0 q1 q2 l0 l1 : ZMod 5,
      ((a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 2 ∨
       (a * d + b * c) ^ 2 + (2 * a * c + b ^ 2) * (2 * b * d + c ^ 2) = 3) ∧
      (256 / 257 : ℝ) ≤ ‖∑ x : F2, star ((1 / 5 : ℂ) *
        ω ^ (a * (x 0) ^ 3 + b * (x 0) ^ 2 * x 1 + c * x 0 * (x 1) ^ 2 + d * (x 1) ^ 3 +
          q0 * (x 0) ^ 2 + q1 * x 0 * x 1 + q2 * (x 1) ^ 2 + l0 * x 0 + l1 * x 1).val) * ψ x‖ ^ 2
  · rcases hCub with ⟨a, b, c, d, q0, q1, q2, l0, l1, hdisc, hnear⟩
    exact purity_ge_of_near_any_cubic ψ hψ a b c d q0 q1 q2 l0 l1 hdisc hnear
  have hGL' : ∀ m00 m01 m10 m11 : ZMod 5, m00 * m11 - m01 * m10 ≠ 0 →
      ¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
        ψ x = (1 / 5 : ℂ) * g (m00 * x 0 + m01 * x 1) *
          ω ^ (κ * (m10 * x 0 + m11 * x 1) ^ 3 + A (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1) ^ 2 +
            B (m00 * x 0 + m01 * x 1) * (m10 * x 0 + m11 * x 1)).val :=
    fun m00 m01 m10 m11 hdet hex => hGL ⟨m00, m01, m10, m11, hdet, hex⟩
  push Not at hCub
  have hle25 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 25 := by
    calc (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card
        ≤ (Finset.univ : Finset F2).card := Finset.card_filter_le _ _
      _ = 25 := by rw [Finset.card_univ, card_F2]
  by_cases h21 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 21
  · exact h1 ψ hψ h19 h21 hP2 hQ hMub hRlo hRhi hGL' hCub
  · by_cases h24 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 24
    · exact h2 ψ hψ (by omega) h24 hP2 hQ hMub hRlo hRhi hGL' hCub
    · exact h3 ψ hψ (by omega) hP2 hQ hMub hRlo hRhi hGL' hCub

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H2_R1
