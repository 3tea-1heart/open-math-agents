import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Credit: PythonProgrammer77 (15点に合わせて調整した平方和検証器の原著者)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/95f6b96ded34feae8f0fc96bc9132800390f4f41/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean (PR #386645)

-- Background: Smart-turtleの15点以下の支持に対する下界 (7841 / 100000)。
-- https://gist.github.com/Smart-turtle/4b0e69a4fc08476f5167f87966df57d0
-- ここでは指定された二つの支持で49 / 625を示す整数係数を個別に検証する。

namespace PuritySupport151FFE71FFEB
open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators
private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b
private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl
private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl
private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl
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
private lemma sum_omega_zmod (a : ZMod 5) :
    (∑ c : ZMod 5, ω ^ (c * a).val) = if a = 0 then (5 : ℂ) else 0 := by
  have hgeom : (1 : ℂ) + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination omega_pow_five
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)
  by_cases ha : a = 0
  . subst ha; simp
  . simp only [ha, ↓reduceIte]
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
    . rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    . intro v
      simp only [f2Equiv, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, omega_pow_add]
  rw [hsplit, sum_omega_zmod, sum_omega_zmod]
  by_cases hz : z = 0
  . subst hz; norm_num
  . simp only [hz, ↓reduceIte]
    have hne : z 0 ≠ 0 \/ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz; funext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    . simp [h0]
    . simp [h1]
private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring
private lemma parseval_F2 (g : F2 -> ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) = 25 * ∑ x : F2, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; simp_rw [hnorm]
  calc (∑ v : F2, (∑ x : F2, g x * ω ^ (dot v x).val) *
          star (∑ y : F2, g y * ω ^ (dot v y).val))
      = ∑ v : F2, ∑ x : F2, ∑ y : F2, g x * star (g y) * ω ^ (dot v (x - y)).val := by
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
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (if x - y = 0 then (25 : ℂ) else 0) := by
        simp_rw [sum_omega_F2]
    _ = 25 * ∑ x : F2, g x * star (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        . simp [mul_comm]
        . intro y _ hne
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        . intro hx; exact absurd (Finset.mem_univ x) hx
private noncomputable def W (ψ : F2 -> ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x
private noncomputable def P2 (ψ : F2 -> ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2
private noncomputable def P4 (ψ : F2 -> ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 4
private noncomputable def autocorr (ψ : F2 -> ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
private noncomputable def Q (ψ : F2 -> ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2
private noncomputable def gShift (ψ : F2 -> ℂ) (u : F2) : F2 -> ℂ :=
  fun x => star (ψ (x + u)) * ψ x
private noncomputable def ac (g : F2 -> ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)
private noncomputable def Aval (g : F2 -> ℂ) : ℝ := ∑ x : F2, ‖g x‖ ^ 2
private noncomputable def Bval (g : F2 -> ℂ) : ℝ := ∑ x : F2, (‖g x‖ ^ 2) ^ 2
private noncomputable def extraG (g : F2 -> ℂ) : ℝ :=
  ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2
private lemma Aval_gShift (ψ : F2 -> ℂ) (u : F2) : Aval (gShift ψ u) = autocorr ψ u := by
  unfold Aval gShift autocorr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_star, mul_pow]
private lemma autocorr_neg (ψ : F2 -> ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  exact Fintype.sum_equiv (Equiv.addRight (-u))
    (fun x => ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2)
    (fun y => ‖ψ (y + u)‖ ^ 2 * ‖ψ y‖ ^ 2) fun x => by
      change ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ (x + -u + u)‖ ^ 2 * ‖ψ (x + -u)‖ ^ 2
      rw [neg_add_cancel_right]; ring
private lemma sum_Bval_gShift (ψ : F2 -> ℂ) :
    (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) = P2 ψ ^ 2 - P4 ψ := by
  have htot : (∑ u : F2, Bval (gShift ψ u)) = P2 ψ ^ 2 := by
    have hterm : ∀ u x : F2, (‖gShift ψ u x‖ ^ 2) ^ 2 = (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      intro u x; unfold gShift; rw [norm_mul, norm_star]; ring
    unfold Bval; simp_rw [hterm]; rw [Finset.sum_comm]
    calc ∑ x : F2, ∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2
        = ∑ x : F2, (∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2) * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : F2, P2 ψ * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1; unfold P2
          exact Fintype.sum_equiv (Equiv.addLeft x)
            (fun u => (‖ψ (x + u)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
      _ = P2 ψ ^ 2 := by rw [← Finset.mul_sum]; unfold P2; ring
  have h0 : Bval (gShift ψ 0) = P4 ψ := by
    unfold Bval gShift P4
    refine Finset.sum_congr rfl fun x _ => by rw [add_zero, norm_mul, norm_star]; ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u => Bval (gShift ψ u)) (Finset.mem_univ (0 : F2))
  linarith
private lemma fourier_fourth_eq_sum_ac_sq (g : F2 -> ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4) =
      25 * ∑ h : F2, ‖ac g h‖ ^ 2 := by
  have hsq : ∀ v : F2,
      ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        ∑ h : F2, ac g h * ω ^ (dot v h).val := by
    intro v
    have hnorm : ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        (∑ y : F2, g y * ω ^ (dot v y).val) * star (∑ x : F2, g x * ω ^ (dot v x).val) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, star_sum, Finset.sum_mul]
    calc (∑ y : F2, g y * ω ^ (dot v y).val * ∑ x : F2, star (g x * ω ^ (dot v x).val))
        = ∑ y : F2, ∑ x : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul, star_omega_pow]
          calc g y * ω ^ (dot v y).val * (ω ^ (-dot v x).val * star (g x))
              = g y * star (g x) * (ω ^ (dot v y).val * ω ^ (-dot v x).val) := by ring
            _ = g y * star (g x) * ω ^ (dot v (y - x)).val := by
                rw [← omega_pow_add, dot_sub]
      _ = ∑ x : F2, ∑ y : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := Finset.sum_comm
      _ = ∑ x : F2, ∑ h : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Fintype.sum_equiv (Equiv.addLeft x)
            (fun h => g (x + h) * star (g x) * ω ^ (dot v h).val)
            (fun y => g y * star (g x) * ω ^ (dot v (y - x)).val)
            fun h => by simp [add_sub_cancel_left]).symm
      _ = ∑ h : F2, ac g h * ω ^ (dot v h).val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => by unfold ac; rw [Finset.sum_mul]
  have h4 : ∀ v : F2,
      ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        ‖∑ h : F2, ac g h * ω ^ (dot v h).val‖ ^ 2 := by
    intro v
    have h1 := congrArg norm (hsq v)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
    have h2 : ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        (‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) ^ 2 := by ring
    rw [h2, h1]
  simp_rw [h4]
  exact parseval_F2 (ac g)
private lemma ac_zero (g : F2 -> ℂ) : ‖ac g 0‖ ^ 2 = Aval g ^ 2 := by
  have hsum : ac g 0 = ((Aval g : ℝ) : ℂ) := by
    unfold ac Aval
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 <= Aval g from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
private lemma ac_gShift_zero (ψ : F2 -> ℂ) (h : F2) :
    ‖ac (gShift ψ 0) h‖ ^ 2 = autocorr ψ h ^ 2 := by
  have hsum : ac (gShift ψ 0) h = ((autocorr ψ h : ℝ) : ℂ) := by
    unfold ac gShift autocorr
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, add_zero, star_mul, star_star, Complex.ofReal_mul]
    have h1 : star (ψ (x + h)) * ψ (x + h) = ((‖ψ (x + h)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 <= autocorr ψ h from Finset.sum_nonneg fun _ _ => by positivity)]
private lemma purity_eq_Q_add_extra (ψ : F2 -> ℂ) :
    purity ψ = Q ψ + ∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u) := by
  have hinner : ∀ u : F2,
      (∑ v : F2, ‖W ψ u v‖ ^ 4) = 25 * ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    intro u
    have hrew : ∀ v : F2, W ψ u v = ∑ x : F2, gShift ψ u x * ω ^ (dot v x).val := by
      intro v; unfold W gShift
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hrew]
    exact fourier_fourth_eq_sum_ac_sq (gShift ψ u)
  have hp : purity ψ = ∑ u : F2, ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    unfold purity
    change (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4 = _
    simp_rw [hinner, ← Finset.mul_sum]; ring
  rw [hp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
  have hu0 : (∑ h : F2, ‖ac (gShift ψ 0) h‖ ^ 2) =
      P2 ψ ^ 2 + ∑ h ∈ Finset.univ.erase (0 : F2), autocorr ψ h ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
    simp_rw [ac_gShift_zero]
    have h0 : autocorr ψ 0 = P2 ψ := by
      unfold autocorr P2
      refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
    rw [h0]
  have hune : ∀ u ∈ Finset.univ.erase (0 : F2),
      (∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2) = autocorr ψ u ^ 2 + extraG (gShift ψ u) := by
    intro u _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2)), ac_zero, Aval_gShift]
    rfl
  rw [hu0, Finset.sum_congr rfl hune, Finset.sum_add_distrib]
  unfold Q; ring
private def affMap (a b c d tx ty : ZMod 5) (x : F2) : F2 :=
  pair (a * x 0 + b * x 1 + tx) (c * x 0 + d * x 1 + ty)
private lemma affMap_add_sub (a b c d tx ty : ZMod 5) (x u : F2) :
    affMap a b c d tx ty (x + u) =
      affMap a b c d tx ty x + affMap a b c d 0 0 u := by
  funext i; fin_cases i <;> simp [affMap, pair] <;> ring
private def affEquiv (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) : F2 ≃ F2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  refine
    { toFun := affMap a b c d tx ty
      invFun := fun y =>
        affMap (d * detInv) (-b * detInv) (-c * detInv) (a * detInv)
          (-(d * detInv * tx + (-b * detInv) * ty))
          (-((-c * detInv) * tx + a * detInv * ty)) y
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  . have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    . change d * detInv * (a * x 0 + b * x 1 + tx) + -b * detInv * (c * x 0 + d * x 1 + ty) +
          -(d * detInv * tx + -b * detInv * ty) = x 0
      linear_combination x 0 * hinv
    . change -c * detInv * (a * x 0 + b * x 1 + tx) + a * detInv * (c * x 0 + d * x 1 + ty) +
          -(-c * detInv * tx + a * detInv * ty) = x 1
      linear_combination x 1 * hinv
  . have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    . change a * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          b * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          tx = y 0
      linear_combination (y 0 - tx) * hinv
    . change c * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          d * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          ty = y 1
      linear_combination (y 1 - ty) * hinv
private lemma isNormalized_comp_aff (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    IsNormalized (fun x => ψ (affMap a b c d tx ty x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
private lemma ac_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h : F2) :
    ac (fun x => g (affMap a b c d tx ty x)) h = ac g (affMap a b c d 0 0 h) := by
  unfold ac
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => g (affMap a b c d tx ty (x + h)) * star (g (affMap a b c d tx ty x)))
    (fun y => g (y + affMap a b c d 0 0 h) * star (g y))
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Aval_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Aval (fun x => g (affMap a b c d tx ty x)) = Aval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖g (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖g y‖ ^ 2) fun _ => rfl
private lemma affMap_lin_zero (a b c d : ZMod 5) : affMap a b c d 0 0 0 = 0 := by
  funext i; fin_cases i <;> simp [affMap, pair]
private lemma extraG_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    extraG (fun x => g (affMap a b c d tx ty x)) = extraG g := by
  have htot : (∑ h : F2, ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) =
      ∑ h : F2, ‖ac g h‖ ^ 2 := by
    simp_rw [ac_comp_aff g a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun h => ‖ac g (affMap a b c d 0 0 h)‖ ^ 2) (fun h => ‖ac g h‖ ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun h => ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ (fun h => ‖ac g h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : ‖ac (fun x => g (affMap a b c d tx ty x)) 0‖ ^ 2 = ‖ac g 0‖ ^ 2 := by
    rw [ac_zero, ac_zero, Aval_comp_aff g a b c d tx ty hdet]
  unfold extraG; linarith
private lemma P2_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    P2 (fun x => ψ (affMap a b c d tx ty x)) = P2 ψ :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖ψ (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
private lemma autocorr_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (u : F2) :
    autocorr (fun x => ψ (affMap a b c d tx ty x)) u = autocorr ψ (affMap a b c d 0 0 u) := by
  unfold autocorr
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty (x + u))‖ ^ 2 * ‖ψ (affMap a b c d tx ty x)‖ ^ 2)
    (fun y => ‖ψ (y + affMap a b c d 0 0 u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Q_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Q (fun x => ψ (affMap a b c d tx ty x)) = Q ψ := by
  have htot : (∑ u : F2, autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) =
      ∑ u : F2, autocorr ψ u ^ 2 := by
    simp_rw [autocorr_comp_aff ψ a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => autocorr ψ (affMap a b c d 0 0 u) ^ 2) (fun u => autocorr ψ u ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr ψ u ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : autocorr (fun x => ψ (affMap a b c d tx ty x)) 0 = autocorr ψ 0 := by
    rw [autocorr_comp_aff ψ a b c d tx ty hdet 0, affMap_lin_zero]
  unfold Q
  rw [P2_comp_aff ψ a b c d tx ty hdet]
  rw [h0] at h1
  linarith
private lemma purity_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    purity (fun x => ψ (affMap a b c d tx ty x)) = purity ψ := by
  rw [purity_eq_Q_add_extra, purity_eq_Q_add_extra, Q_comp_aff ψ a b c d tx ty hdet]
  congr 1
  have hstep : ∀ u : F2,
      extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u) =
        extraG (gShift ψ (affMap a b c d 0 0 u)) := by
    intro u
    have hfun : gShift (fun x => ψ (affMap a b c d tx ty x)) u =
        fun x => gShift ψ (affMap a b c d 0 0 u) (affMap a b c d tx ty x) := by
      funext x; unfold gShift; dsimp only; rw [affMap_add_sub]
    rw [hfun]
    exact extraG_comp_aff (gShift ψ (affMap a b c d 0 0 u)) a b c d tx ty hdet
  have htot : (∑ u : F2, extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) =
      ∑ u : F2, extraG (gShift ψ u) := by
    simp_rw [hstep]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => extraG (gShift ψ (affMap a b c d 0 0 u)))
      (fun u => extraG (gShift ψ u)) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift ψ u)) (Finset.mem_univ (0 : F2))
  have h0 : extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) 0) = extraG (gShift ψ 0) := by
    rw [hstep 0, affMap_lin_zero]
  linarith
private lemma full_diff_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0) :
    ∀ u : F2, u ≠ 0 -> ∃ x : F2,
      ψ (affMap a b c d tx ty (x + u)) ≠ 0 /\ ψ (affMap a b c d tx ty x) ≠ 0 := by
  intro u hu
  let eL := affEquiv a b c d 0 0 hdet
  let e := affEquiv a b c d tx ty hdet
  have hu' : affMap a b c d 0 0 u ≠ 0 := by
    intro h0; apply hu; apply eL.injective
    change affMap a b c d 0 0 u = affMap a b c d 0 0 0
    rw [h0, affMap_lin_zero]
  rcases hDiff (affMap a b c d 0 0 u) hu' with ⟨y, hy1, hy2⟩
  refine ⟨e.symm y, ?_, ?_⟩
  . rw [affMap_add_sub]
    change ψ (e (e.symm y) + affMap a b c d 0 0 u) ≠ 0
    rwa [e.apply_symm_apply]
  . change ψ (e (e.symm y)) ≠ 0
    rwa [e.apply_symm_apply]
private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)
private def f2OfNat (n : Nat) : F2 := pair ((n / 5 : Nat) : ZMod 5) ((n % 5 : Nat) : ZMod 5)
private def natOfF2 (x : F2) : Nat := 5 * (x 0).val + (x 1).val
private lemma natOfF2_lt (x : F2) : natOfF2 x < 25 := by
  unfold natOfF2
  have h0 : (x 0).val < 5 := ZMod.val_lt (x 0)
  have h1 : (x 1).val < 5 := ZMod.val_lt (x 1)
  omega
private lemma f2OfNat_natOfF2 (x : F2) : f2OfNat (natOfF2 x) = x := by
  have h : ∀ a b : ZMod 5, f2OfNat (5 * a.val + b.val) = pair a b := by decide
  rw [← pair_eta x]
  exact h (x 0) (x 1)
private lemma natOfF2_f2OfNat (n : Nat) (hn : n < 25) : natOfF2 (f2OfNat n) = n := by
  have h : ∀ k : Fin 25, natOfF2 (f2OfNat k.val) = k.val := by decide
  exact h ⟨n, hn⟩
private lemma natOfF2_inj : Function.Injective natOfF2 := by
  intro x y h
  have := congrArg f2OfNat h
  rwa [f2OfNat_natOfF2, f2OfNat_natOfF2] at this
private def subF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + 5 - b / 5) % 5) + (a % 5 + 5 - b % 5) % 5
private def addF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + b / 5) % 5) + (a % 5 + b % 5) % 5
private lemma addF2Nat_spec (x y : F2) :
    addF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x + y) := by
  have h : ∀ a b c d : ZMod 5,
      addF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a + c).val + (b + d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)
private def detNat (a b c d : Nat) : Nat :=
  (a * d + 5 - (b * c) % 5) % 5
private lemma detNat_ne_zero (a b c d : Nat) (h : detNat a b c d ≠ 0) :
    ((a : ZMod 5) * (d : ZMod 5) - (b : ZMod 5) * (c : ZMod 5)) ≠ 0 := by
  intro h0
  have heq : ((a * d : Nat) : ZMod 5) = ((b * c : Nat) : ZMod 5) := by
    push_cast; exact sub_eq_zero.mp h0
  have hmod : (a * d) % 5 = (b * c) % 5 := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp heq
  unfold detNat at h
  omega
private def setOfPts (pts : List Nat) : Finset F2 :=
  (pts.map f2OfNat).toFinset
private lemma mem_setOfPts_iff (pts : List Nat) (hvalid : ∀ p ∈ pts, p < 25) (x : F2) :
    x ∈ setOfPts pts ↔ natOfF2 x ∈ pts := by
  unfold setOfPts
  rw [List.mem_toFinset, List.mem_map]
  constructor
  . rintro ⟨p, hp, rfl⟩
    rwa [natOfF2_f2OfNat p (hvalid p hp)]
  . intro hx
    exact ⟨natOfF2 x, hx, f2OfNat_natOfF2 x⟩
private def getDNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNat xs n
private lemma getDNat_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
private lemma getDNat_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i ∈ xs := by
  rw [getDNat_eq_getElem xs i hi]
  exact List.getElem_mem hi
private lemma sum_setOfPts {M : Type*} [AddCommMonoid M] (pts : List Nat)
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25) (f : F2 -> M) :
    ∑ x ∈ setOfPts pts, f x = ∑ i ∈ Finset.range pts.length, f (f2OfNat (getDNat pts i)) := by
  have hnd_map : (pts.map f2OfNat).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    have := congrArg natOfF2 hab
    rwa [natOfF2_f2OfNat a (hlt a ha), natOfF2_f2OfNat b (hlt b hb)] at this
  unfold setOfPts
  rw [List.sum_toFinset _ hnd_map, List.map_map]
  have hsum : ∀ (l : List Nat) (g : Nat -> M),
      (l.map g).sum = ∑ i ∈ Finset.range l.length, g (getDNat l i) := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        getDNat, ih, add_comm]
  exact hsum pts (fun p => f (f2OfNat p))
private def ptsValid (pts : List Nat) : Bool :=
  pts.all (· < 25) && pts.Nodup
private lemma ptsValid_spec (pts : List Nat) (h : ptsValid pts = true) :
    (∀ p ∈ pts, p < 25) /\ pts.Nodup := by
  simp only [ptsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h
private def pairsList (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun d => (i, i + d)
private lemma mem_pairsList_iff (m : Nat) (p : Nat × Nat) :
    p ∈ pairsList m ↔ p.1 <= p.2 /\ p.2 < m := by
  unfold pairsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  . rintro ⟨i, hi, d, hd, heq⟩
    cases heq; omega
  . rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2 - p.1, by omega, Prod.ext rfl (by dsimp; omega)⟩
private def halfShiftsNat : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def hshiftOfDiff (d : Nat) : Nat :=
  match d with
  | 1 | 4 => 0 | 2 | 3 => 1 | 5 | 20 => 2 | 6 | 24 => 3 | 7 | 23 => 4 | 8 | 22 => 5
  | 9 | 21 => 6 | 10 | 15 => 7 | 11 | 19 => 8 | 12 | 18 => 9 | 13 | 17 => 10 | _ => 11
private lemma hshiftOfDiff_symm (a b : Nat) (ha : a < 25) (hb : b < 25) :
    hshiftOfDiff (subF2Nat a b) = hshiftOfDiff (subF2Nat b a) := by
  have h : ∀ x y : Fin 25, hshiftOfDiff (subF2Nat x.val y.val) = hshiftOfDiff (subF2Nat y.val x.val) := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩
private lemma hshiftOfDiff_lt (d : Nat) : hshiftOfDiff d < 12 := by
  unfold hshiftOfDiff; split <;> omega
private lemma hshiftOfDiff_spec (x y : F2) (hxy : x ≠ y) (k : Nat) (hk : k < 12) :
    hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k ↔
      y = x + f2OfNat (getDNat halfShiftsNat k) \/ x = y + f2OfNat (getDNat halfShiftsNat k) := by
  have h : ∀ a b : Fin 25, ∀ c : Fin 12, a ≠ b →
      ((hshiftOfDiff (subF2Nat a.val b.val) == c.val) =
       (b.val == addF2Nat a.val (getDNat halfShiftsNat c.val) ||
        a.val == addF2Nat b.val (getDNat halfShiftsNat c.val))) := by decide
  have hne : (⟨natOfF2 x, natOfF2_lt x⟩ : Fin 25) ≠ ⟨natOfF2 y, natOfF2_lt y⟩ := fun heq =>
    hxy (natOfF2_inj (Fin.mk.inj heq))
  have h0 := h ⟨natOfF2 x, natOfF2_lt x⟩ ⟨natOfF2 y, natOfF2_lt y⟩ ⟨k, hk⟩ hne
  have hk25 : getDNat halfShiftsNat k < 25 := by
    have : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25 := by decide
    exact this ⟨k, hk⟩
  have h1 : natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ↔ y = x + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) = natOfF2 (x + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec x (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have h2 : natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) ↔ x = y + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) = natOfF2 (y + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec y (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have hiff : (hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k) ↔
      (natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ∨
       natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k)) :=
    iff_of_eq (by simpa only [beq_iff_eq, Bool.or_eq_true] using congrArg (fun b => b = true) h0)
  rw [hiff, h1, h2]
private lemma sum_erase_zero_eq_two_halfShifts (f : F2 -> ℝ) (hneg : ∀ u : F2, f (-u) = f u) :
    (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      2 * ∑ k ∈ Finset.range 12, f (f2OfNat (getDNat halfShiftsNat k)) := by
  have hsub25 : ∀ a : Fin 25, subF2Nat 0 a.val < 25 := by decide
  have hhs25 : ∀ k : Nat, k < 12 -> getDNat halfShiftsNat k < 25 := fun k hk =>
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk⟩
  have hfin : ∀ g : Fin 25 -> ℝ, (∀ i : Fin 25, g ⟨subF2Nat 0 i.val, hsub25 i⟩ = g i) →
      (∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, g i) =
      2 * ∑ k : Fin 12, g ⟨getDNat halfShiftsNat k.val, hhs25 k.val k.isLt⟩ := by
    intro g hg
    have h24 : ((Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩) =
        {⟨1, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨5, by decide⟩, ⟨20, by decide⟩, ⟨6, by decide⟩, ⟨24, by decide⟩,
         ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨8, by decide⟩, ⟨22, by decide⟩,
         ⟨9, by decide⟩, ⟨21, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩,
         ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨12, by decide⟩, ⟨18, by decide⟩,
         ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩} := by decide
    have hpair : ∀ a b : Fin 25, subF2Nat 0 a.val = b.val -> g b = g a := fun a b hab => by
      have hfin_eq : (⟨subF2Nat 0 a.val, hsub25 a⟩ : Fin 25) = b := Fin.ext hab
      rw [← hfin_eq]; exact hg a
    have h4 : g ⟨4, by decide⟩ = g ⟨1, by decide⟩ := hpair ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h3 : g ⟨3, by decide⟩ = g ⟨2, by decide⟩ := hpair ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h20 : g ⟨20, by decide⟩ = g ⟨5, by decide⟩ := hpair ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
    have h24' : g ⟨24, by decide⟩ = g ⟨6, by decide⟩ := hpair ⟨6, by decide⟩ ⟨24, by decide⟩ (by decide)
    have h23 : g ⟨23, by decide⟩ = g ⟨7, by decide⟩ := hpair ⟨7, by decide⟩ ⟨23, by decide⟩ (by decide)
    have h22 : g ⟨22, by decide⟩ = g ⟨8, by decide⟩ := hpair ⟨8, by decide⟩ ⟨22, by decide⟩ (by decide)
    have h21 : g ⟨21, by decide⟩ = g ⟨9, by decide⟩ := hpair ⟨9, by decide⟩ ⟨21, by decide⟩ (by decide)
    have h15 : g ⟨15, by decide⟩ = g ⟨10, by decide⟩ := hpair ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide)
    have h19 : g ⟨19, by decide⟩ = g ⟨11, by decide⟩ := hpair ⟨11, by decide⟩ ⟨19, by decide⟩ (by decide)
    have h18 : g ⟨18, by decide⟩ = g ⟨12, by decide⟩ := hpair ⟨12, by decide⟩ ⟨18, by decide⟩ (by decide)
    have h17 : g ⟨17, by decide⟩ = g ⟨13, by decide⟩ := hpair ⟨13, by decide⟩ ⟨17, by decide⟩ (by decide)
    have h16 : g ⟨16, by decide⟩ = g ⟨14, by decide⟩ := hpair ⟨14, by decide⟩ ⟨16, by decide⟩ (by decide)
    rw [h24, Fin.sum_univ_def]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, List.finRange,
      List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    dsimp only [Fin.succ, Fin.val_zero, Fin.val_succ, halfShiftsNat, getDNat] at *
    linarith
  have hbij : (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      ∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, f (f2OfNat i.val) := by
    refine Finset.sum_bij (fun u _ => ⟨natOfF2 u, natOfF2_lt u⟩) (fun u hu => ?_) (fun u1 _ u2 _ h => ?_)
      (fun i hi => ⟨f2OfNat i.val, ?_, ?_⟩) (fun u _ => by rw [f2OfNat_natOfF2])
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
      apply natOfF2_inj; have h0' := Fin.mk.inj h0; exact h0'.trans (by decide : (0 : Nat) = natOfF2 0)
    . exact natOfF2_inj (Fin.mk.inj h)
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hi).1 ?_, Finset.mem_univ _⟩
      apply Fin.ext; rw [← natOfF2_f2OfNat i.val i.isLt, h0]; decide
    . apply Fin.ext; exact natOfF2_f2OfNat i.val i.isLt
  rw [hbij, ← Fin.sum_univ_eq_sum_range (fun k => f (f2OfNat (getDNat halfShiftsNat k))) 12]
  refine hfin (fun i => f (f2OfNat i.val)) fun i => ?_
  have hsub : f2OfNat (subF2Nat 0 i.val) = -(f2OfNat i.val) := by
    have : ∀ a : Fin 25, f2OfNat (subF2Nat 0 a.val) = -(f2OfNat a.val) := by decide
    exact this i
  rw [hsub, hneg]
private lemma Bval_gShift_neg (ψ : F2 -> ℂ) (u : F2) :
    Bval (gShift ψ (-u)) = Bval (gShift ψ u) := by
  unfold Bval gShift
  exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
    change (‖star (ψ (x + -u)) * ψ x‖ ^ 2) ^ 2 = (‖star (ψ (x + -u + u)) * ψ (x + -u)‖ ^ 2) ^ 2
    rw [neg_add_cancel_right, norm_mul, norm_mul, norm_star, norm_star]; ring
private lemma extraG_gShift_neg (ψ : F2 -> ℂ) (u : F2) :
    extraG (gShift ψ (-u)) = extraG (gShift ψ u) := by
  have hrel : ∀ x : F2, gShift ψ (-u) x = star (gShift ψ u (x + -u)) := fun x => by
    unfold gShift; rw [neg_add_cancel_right, star_mul, star_star, mul_comm]
  have hac : ∀ h : F2, ‖ac (gShift ψ (-u)) h‖ ^ 2 = ‖ac (gShift ψ u) h‖ ^ 2 := fun h => by
    have hst : ac (gShift ψ (-u)) h = star (ac (gShift ψ u) h) := by
      unfold ac; rw [star_sum]
      exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
        change gShift ψ (-u) (x + h) * star (gShift ψ (-u) x) =
          star (gShift ψ u ((x + -u) + h) * star (gShift ψ u (x + -u)))
        rw [hrel (x + h), hrel x, star_mul, star_star, add_right_comm, mul_comm]
    rw [hst, norm_star]
  unfold extraG; exact Finset.sum_congr rfl fun h _ => hac h
private lemma purity_eq_halfShifts (ψ : F2 -> ℂ) :
    purity ψ = P4 ψ + 2 * ∑ k ∈ Finset.range 12,
      (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
       2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
       extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) := by
  rw [purity_eq_Q_add_extra]
  unfold Q
  have hP2 : P2 ψ ^ 2 = P4 ψ + ∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u) := by
    linarith [sum_Bval_gShift ψ]
  rw [hP2]
  have hcomb :
      (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) +
      2 * (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) +
      (∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u)) =
      ∑ u ∈ Finset.univ.erase (0 : F2), (Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hneg : ∀ u : F2,
      Bval (gShift ψ (-u)) + 2 * autocorr ψ (-u) ^ 2 + extraG (gShift ψ (-u)) =
      Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u) := fun u => by
    rw [Bval_gShift_neg, autocorr_neg, extraG_gShift_neg]
  linarith [hcomb, sum_erase_zero_eq_two_halfShifts
    (fun u => Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) hneg]
private def mkShTbl (pts : List Nat) : List (List Nat) :=
  pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)
private lemma getSh_mkShTbl (pts : List Nat) (i j : Nat)
    (hi : i < pts.length) (hj : j < pts.length) :
    ((mkShTbl pts).getD i []).getD j 0 = hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) := by
  unfold mkShTbl
  have hi' : i < (pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)).length := by simp [hi]
  have hj' : j < (pts.map fun y => hshiftOfDiff (subF2Nat pts[i] y)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hj',
    List.getElem_map, getDNat_eq_getElem pts i hi, getDNat_eq_getElem pts j hj]
private def normP (x0 x1 y0 y1 : Nat) : (Nat × Nat) × (Nat × Nat) :=
  if x0 < y0 || (x0 == y0 && x1 <= y1) then ((x0, x1), (y0, y1)) else ((y0, y1), (x0, x1))
private def merge22 (u0 u1 v0 v1 : Nat) : Nat × Nat × Nat × Nat :=
  if u0 <= v0 then
    if u1 <= v0 then (u0, u1, v0, v1)
    else if u1 <= v1 then (u0, v0, u1, v1)
    else (u0, v0, v1, u1)
  else
    if v1 <= u0 then (v0, v1, u0, u1)
    else if v1 <= u1 then (v0, u0, v1, u1)
    else (v0, u0, u1, v1)
private def quadsSet (m : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter
    fun t => t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2
private lemma mem_quadsSet_iff (m : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet m ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2 /\ t.2.2.2 < m := by
  unfold quadsSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma normP_eq_iff (u0 u1 v0 v1 p0 p1 q0 q1 : Nat) :
    normP u0 u1 v0 v1 = normP p0 p1 q0 q1 ↔
      ((u0 = p0 /\ u1 = p1 /\ v0 = q0 /\ v1 = q1) \/ (u0 = q0 /\ u1 = q1 /\ v0 = p0 /\ v1 = p1)) := by
  unfold normP
  by_cases h1 : u0 < v0 \/ (u0 = v0 /\ u1 <= v1) <;> by_cases h2 : p0 < q0 \/ (p0 = q0 /\ p1 <= q1)
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_pos hb1, if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    . intro h; left; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_pos hb1, if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    . intro h; right; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_neg (by rw [hb1]; decide), if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    . intro h; right; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_neg (by rw [hb1]; decide), if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    . intro h; left; omega
    . rintro (h | h) <;> omega
private lemma merge22_m2_fiber_mem (a b c d x0 x1 y0 y1 : Nat)
    (hab : a <= b) (hbc : b <= c) (hcd : c <= d)
    (hx : x0 <= x1) (hy : y0 <= y1) :
    merge22 x0 x1 y0 y1 = (a, b, c, d) ↔
      normP x0 x1 y0 y1 = normP a b c d ∨
      normP x0 x1 y0 y1 = normP a c b d ∨
      normP x0 x1 y0 y1 = normP a d b c := by
  rw [normP_eq_iff, normP_eq_iff, normP_eq_iff]
  unfold merge22
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega
private def mkPairs2 (P : (Nat × Nat) × (Nat × Nat)) : Finset ((Nat × Nat) × (Nat × Nat)) :=
  {P, (P.2, P.1)}
private lemma normP_ord (u0 u1 v0 v1 : Nat) :
    (normP u0 u1 v0 v1).1.1 < (normP u0 u1 v0 v1).2.1 ∨
    ((normP u0 u1 v0 v1).1.1 = (normP u0 u1 v0 v1).2.1 /\ (normP u0 u1 v0 v1).1.2 <= (normP u0 u1 v0 v1).2.2) := by
  unfold normP
  by_cases h : u0 < v0 \/ (u0 = v0 /\ u1 <= v1)
  . have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h]
    rw [if_pos hb]; exact h
  . have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    rw [if_neg (by rw [hb]; decide)]; dsimp only; omega
private lemma mem_mkPairs2_iff (P : (Nat × Nat) × (Nat × Nat)) (u v : Nat × Nat)
    (hord : P.1.1 < P.2.1 \/ (P.1.1 = P.2.1 /\ P.1.2 <= P.2.2)) :
    (u, v) ∈ mkPairs2 P ↔ normP u.1 u.2 v.1 v.2 = P := by
  rcases P with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩; rcases u with ⟨x0, x1⟩; rcases v with ⟨y0, y1⟩
  dsimp only at hord ⊢
  have hnormP : normP a0 a1 b0 b1 = ((a0, a1), (b0, b1)) := by
    unfold normP; have hb : (a0 < b0 || (a0 == b0 && a1 <= b1)) = true := by simp [hord]
    rw [if_pos hb]
  simp only [mkPairs2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  . rintro (h | h)
    . rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact hnormP
    . rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨e1, e2⟩; rcases Prod.mk.inj h2 with ⟨e3, e4⟩
      subst x0; subst x1; subst y0; subst y1
      unfold normP
      by_cases h1 : b0 < a0 \/ (b0 = a0 /\ b1 <= a1)
      . have e0 : a0 = b0 := by omega
        have e1 : a1 = b1 := by omega
        subst e0; subst e1; simp
      . have hb : (b0 < a0 || (b0 == a0 && b1 <= a1)) = false := by simp; omega
        rw [if_neg (by rw [hb]; decide)]
  . intro h
    unfold normP at h
    split_ifs at h
    . exact Or.inl h
    . rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Or.inr (Prod.ext h2 h1)
private lemma sum_mkPairs2 (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u) (P : (Nat × Nat) × (Nat × Nat)) :
    ∑ uv ∈ mkPairs2 P, F uv.1 uv.2 = (if P.1 = P.2 then 1 else 2) * F P.1 P.2 := by
  rcases P with ⟨u, v⟩
  by_cases huv : u = v
  . subst huv; simp [mkPairs2]
  . have hne : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    dsimp only [mkPairs2]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, if_neg huv, hsym v u]; ring
private lemma disjoint_mkPairs2 (P Q : (Nat × Nat) × (Nat × Nat))
    (hP : P.1.1 < P.2.1 \/ (P.1.1 = P.2.1 /\ P.1.2 <= P.2.2))
    (hQ : Q.1.1 < Q.2.1 \/ (Q.1.1 = Q.2.1 /\ Q.1.2 <= Q.2.2))
    (hne : P ≠ Q) : Disjoint (mkPairs2 P) (mkPairs2 Q) := by
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ hu hv
  rw [mem_mkPairs2_iff P u v hP] at hu; rw [mem_mkPairs2_iff Q u v hQ] at hv
  exact hne (hu.symm.trans hv)
private lemma normP_eq_bounds (m u0 u1 v0 v1 x0 x1 y0 y1 : Nat)
    (h : normP u0 u1 v0 v1 = normP x0 x1 y0 y1)
    (hx : x0 <= x1 /\ x1 < m) (hy : y0 <= y1 /\ y1 < m) :
    u0 <= u1 /\ u1 < m /\ v0 <= v1 /\ v1 < m := by
  rw [normP_eq_iff] at h; rcases h with h | h <;> omega
private lemma sum_union3_mkPairs2 (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u)
    (p1 p2 p3 : (Nat × Nat) × (Nat × Nat))
    (hp1o : p1.1.1 < p1.2.1 \/ (p1.1.1 = p1.2.1 /\ p1.1.2 <= p1.2.2))
    (hp2o : p2.1.1 < p2.2.1 \/ (p2.1.1 = p2.2.1 /\ p2.1.2 <= p2.2.2))
    (hp3o : p3.1.1 < p3.2.1 \/ (p3.1.1 = p3.2.1 /\ p3.1.2 <= p3.2.2)) :
    ∑ x ∈ mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3, F x.1 x.2 =
      (if p1.1 = p1.2 then 1 else 2) * F p1.1 p1.2 +
      (if p2 = p1 then 0 else (if p2.1 = p2.2 then 1 else 2) * F p2.1 p2.2) +
      (if p3 = p1 \/ p3 = p2 then 0 else (if p3.1 = p3.2 then 1 else 2) * F p3.1 p3.2) := by
  by_cases h21 : p2 = p1 <;> by_cases h31 : p3 = p1 <;> by_cases h32 : p3 = p2
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 := by rw [h21, h31]; ext x; simp
    rw [hu, sum_mkPairs2 F hsym]; simp [h21, h31]
  . exact absurd (h31.trans h21.symm) h32
  . exact absurd (h32.trans h21) h31
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p3 := by rw [h21]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  . exact absurd (h32.symm.trans h31) h21
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h31]; ext x; simp; tauto
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h32]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h32]
  . have hd12 := disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)
    have hd13 := disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)
    have hd23 := disjoint_mkPairs2 p2 p3 hp2o hp3o (Ne.symm h32)
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]
    simp [h21, h31, h32]
private lemma sum_m2_pair_regroup_gen (m : Nat) (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u) :
    (∑ u ∈ (pairsList m).toFinset, ∑ v ∈ (pairsList m).toFinset, F u v) =
    ∑ t ∈ quadsSet m,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let ev (P : (Nat × Nat) × (Nat × Nat)) : ℝ :=
        (if P.1 = P.2 then 1 else 2) * F P.1 P.2
      ev p1 + (if p2 = p1 then 0 else ev p2) + (if p3 = p1 \/ p3 = p2 then 0 else ev p3) := by
  let Pm := (pairsList m).toFinset
  rw [← Finset.sum_product']
  have hmaps : ∀ uv ∈ Pm ×ˢ Pm, merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 ∈ quadsSet m := by
    intro uv huv
    simp only [Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff] at huv
    rw [mem_quadsSet_iff]; unfold merge22; split_ifs <;> dsimp only <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet_iff] at ht; dsimp only at ht
  rcases ht with ⟨hab, hbc, hcd, hdm⟩
  let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
  have hfib_eq : (Pm ×ˢ Pm).filter (fun uv => merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 = (a, b, c, d)) =
      mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 := by
    ext ⟨⟨u0, u1⟩, ⟨v0, v1⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff,
      Finset.mem_union, mem_mkPairs2_iff p1 (u0, u1) (v0, v1) (normP_ord a b c d),
      mem_mkPairs2_iff p2 (u0, u1) (v0, v1) (normP_ord a c b d),
      mem_mkPairs2_iff p3 (u0, u1) (v0, v1) (normP_ord a d b c)]
    constructor
    . rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hm⟩
      have hm' := (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd hu1 hv1).mp hm
      tauto
    . intro hor
      have huv_in : u0 <= u1 /\ u1 < m /\ v0 <= v1 /\ v1 < m := by
        rcases hor with (h | h) | h
        . exact normP_eq_bounds m u0 u1 v0 v1 a b c d h ⟨hab, by omega⟩ ⟨hcd, hdm⟩
        . exact normP_eq_bounds m u0 u1 v0 v1 a c b d h ⟨by omega, by omega⟩ ⟨by omega, hdm⟩
        . exact normP_eq_bounds m u0 u1 v0 v1 a d b c h ⟨by omega, hdm⟩ ⟨hbc, by omega⟩
      refine ⟨⟨⟨huv_in.1, huv_in.2.1⟩, ⟨huv_in.2.2.1, huv_in.2.2.2⟩⟩, ?_⟩
      exact (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd huv_in.1 huv_in.2.2.1).mpr (by tauto)
  rw [hfib_eq]
  exact sum_union3_mkPairs2 F hsym p1 p2 p3 (normP_ord a b c d) (normP_ord a c b d) (normP_ord a d b c)
private lemma normP_ordered_1 (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    normP a b c d = ((a, b), (c, d)) := by
  unfold normP; have hb : (a < c || (a == c && b <= d)) = true := by
    by_cases h : a < c <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_2 (a b c d : Nat) (hab : a <= b) (hcd : c <= d) :
    normP a c b d = ((a, c), (b, d)) := by
  unfold normP; have hb : (a < b || (a == b && c <= d)) = true := by
    by_cases h : a < b <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_3 (a b c d : Nat) (hab : a <= b) :
    normP a d b c = if a = b /\ c < d then ((b, c), (a, d)) else ((a, d), (b, c)) := by
  unfold normP
  by_cases h : a = b /\ c < d
  . have hb : (a < b || (a == b && d <= c)) = false := by simp; omega
    rw [if_pos h, if_neg (by rw [hb]; decide)]
  . have hb : (a < b || (a == b && d <= c)) = true := by
      by_cases hlt : a < b <;> simp [hlt]; omega
    rw [if_neg h, if_pos hb]
private lemma multinom_coeff_eq (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
    let w (P : (Nat × Nat) × (Nat × Nat)) : Int :=
      (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
    w p1 + (if p2 = p1 then 0 else w p2) + (if p3 = p1 \/ p3 = p2 then 0 else w p3) =
      if a = b then
        if b = c then (if c = d then 1 else 4) else (if c = d then 6 else 12)
      else
        if b = c then (if c = d then 4 else 12) else (if c = d then 12 else 24) := by
  dsimp only
  rw [normP_ordered_1 a b c d hab hbc hcd, normP_ordered_2 a b c d hab hcd, normP_ordered_3 a b c d hab]
  by_cases eab : a = b <;> by_cases ebc : b = c <;> by_cases ecd : c = d
  . subst eab; subst ebc; subst ecd; simp
  . subst eab; subst ebc
    have hlt : a < d := by omega
    simp [hlt, ne_of_lt hlt]
  . subst eab; subst ecd
    have hlt : a < c := by omega
    simp [ne_of_lt hlt, ne_of_gt hlt]
  . subst eab
    have h1 : a < c := by omega
    have h2 : c < d := by omega
    have h3 : a < d := by omega
    simp [h2, ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h1]
  . subst ebc; subst ecd
    have h1 : a < b := by omega
    simp [ne_of_lt h1]
  . subst ebc
    have h1 : a < b := by omega
    have h2 : b < d := by omega
    have h3 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  . subst ecd
    have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : a < c := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  . have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : c < d := by omega
    have h4 : a < c := by omega
    have h5 : b < d := by omega
    have h6 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4, ne_of_lt h5, ne_of_lt h6,
      ne_of_gt h2, ne_of_gt h3]
private lemma normP_prod4 (p : Nat -> ℝ) (u0 u1 v0 v1 : Nat) :
    p (normP u0 u1 v0 v1).1.1 * p (normP u0 u1 v0 v1).1.2 *
    p (normP u0 u1 v0 v1).2.1 * p (normP u0 u1 v0 v1).2.2 = p u0 * p u1 * p v0 * p v1 := by
  unfold normP; split_ifs <;> ring
private def allRangeBool : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (Nat.add i 1) f
private lemma allRangeBool_iff (k i : Nat) (f : Nat -> Bool) :
    allRangeBool k i f = true ↔ ∀ x, i <= x -> x < i + k -> f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Nat.add_eq, Bool.and_eq_true, ih]
    constructor
    . rintro ⟨h0, hrest⟩ x h1 h2
      by_cases hxi : x = i
      . subst hxi; exact h0
      . exact hrest x (by omega) (by omega)
    . intro hall
      exact ⟨hall i (le_refl i) (by omega), fun x h1 h2 => hall x (by omega) (by omega)⟩
private lemma getDNat_eq_getD (l : List Nat) (i : Nat) : getDNat l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [getDNat, ih]
private lemma natBeq_eq_beq (x y : Nat) : Nat.beq x y = (x == y) := by
  have h : ∀ a b : Nat, Nat.beq a b = true ↔ a = b := by
    intro a; induction a with
    | zero => intro b; cases b <;> simp [Nat.beq]
    | succ a ih => intro b; cases b <;> simp [Nat.beq, ih]
  exact Bool.eq_iff_iff.mpr ((h x y).trans beq_iff_eq.symm)
private lemma sum_map_range_nat (n : Nat) (f : Nat -> Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
private def getDList {α : Type} : List (List α) -> Nat -> List α
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDList xs n
private lemma getDList_eq_getD {α : Type} (l : List (List α)) (i : Nat) :
    getDList l i = l.getD i [] := by
  induction l generalizing i with
  | nil => simp [getDList]
  | cons x xs ih => cases i <;> simp [getDList, ih]
private def getPairRow : List (Nat × List Nat) -> Nat -> Nat × List Nat
  | [], _ => (0, [])
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getPairRow xs n
private lemma getPairRow_eq_getD (l : List (Nat × List Nat)) (i : Nat) :
    getPairRow l i = l.getD i (0, []) := by
  induction l generalizing i with
  | nil => simp [getPairRow]
  | cons x xs ih => cases i <;> simp [getPairRow, ih]
private def forceList {α : Type} (xs : List α) (k : List α -> Bool) : Bool :=
  match xs with
  | [] => k []
  | h :: t => k (h :: t)
private lemma forceList_eq {α : Type} (xs : List α) (k : List α -> Bool) :
    forceList xs k = k xs := by
  cases xs <;> rfl
private def dotNatAux : List Nat -> List Nat -> Nat -> Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: xs, b :: ys, acc => dotNatAux xs ys (Nat.add acc (Nat.mul a b))
private lemma dotNatAux_add (xs ys : List Nat) (acc : Nat) :
    dotNatAux xs ys acc = acc + dotNatAux xs ys 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotNatAux]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dotNatAux]
    | cons b ys =>
      simp only [dotNatAux, Nat.add_eq, Nat.mul_eq, zero_add]
      rw [ih ys (acc + a * b), ih ys (a * b)]; omega
private lemma dotNat_signed (u v : List Nat) (R H : Nat) (hu : u.length = R) (hv : v.length = R) :
    (∑ r ∈ Finset.range R, (((u.getD r 0 : Int) - (H : Int)) * ((v.getD r 0 : Int) - (H : Int)))) =
      ((dotNatAux u v 0 + R * (H * H) : Nat) : Int) - ((H * (u.sum + v.sum) : Nat) : Int) := by
  induction R generalizing u v with
  | zero =>
    have h1 : u = [] := List.eq_nil_of_length_eq_zero hu
    have h2 : v = [] := List.eq_nil_of_length_eq_zero hv
    subst h1; subst h2; simp [dotNatAux]
  | succ R ih =>
    cases u with
    | nil => simp at hu
    | cons a xs =>
      cases v with
      | nil => simp at hv
      | cons b ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, dotNatAux,
          Nat.add_eq, Nat.mul_eq, zero_add]
        rw [dotNatAux_add xs ys (a * b), ih xs ys hu hv]
        push_cast; ring
private def quadsSet15 : Finset (Nat × Nat × Nat × Nat) := quadsSet 15
private lemma mem_quadsSet15_iff (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet15 ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2 /\ t.2.2.2 < 15 :=
  mem_quadsSet_iff 15 t
private def mkPosTbl (pts : List Nat) : List Nat :=
  (List.range 25).map fun x => pts.idxOf x
private lemma getDNat_mkPosTbl (pts : List Nat) (x : Nat) (hx : x < 25) :
    getDNat (mkPosTbl pts) x = pts.idxOf x := by
  unfold mkPosTbl
  rw [getDNat_eq_getElem _ x (by simp [hx]), List.getElem_map, List.getElem_range]
private def sort4 (i j l m : Nat) : Nat × Nat × Nat × Nat :=
  merge22 (min i j) (max i j) (min l m) (max l m)
private lemma sort4_prod (p : Nat -> ℝ) (i j l m : Nat) :
    let t := sort4 i j l m
    p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 = p i * p j * p l * p m := by
  unfold sort4 merge22
  dsimp only
  by_cases hij : i <= j <;> by_cases hlm : l <= m
  . simp only [min_eq_left hij, max_eq_right hij, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  . have hml : m <= l := Nat.le_of_not_le hlm
    simp only [min_eq_left hij, max_eq_right hij, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
  . have hji : j <= i := Nat.le_of_not_le hij
    simp only [min_eq_right hji, max_eq_left hji, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  . have hji : j <= i := Nat.le_of_not_le hij
    have hml : m <= l := Nat.le_of_not_le hlm
    simp only [min_eq_right hji, max_eq_left hji, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
private lemma sort4_mem_quadsSet15 (i j l m : Nat)
    (hi : i < 15) (hj : j < 15) (hl : l < 15) (hm : m < 15) :
    sort4 i j l m ∈ quadsSet15 := by
  rw [mem_quadsSet15_iff]
  unfold sort4 merge22
  split_ifs <;> dsimp only <;> omega
private def u1HitAux (pts pos : List Nat) (u h : Nat) :
    Nat -> Nat -> Nat -> Option (Nat × Nat × Nat × Nat) -> Option (Nat × Nat × Nat × Nat)
  | 0, _, cnt, res => if cnt == 1 then res else none
  | rem + 1, i, cnt, res =>
    let x := getDNat pts i
    let xu := addF2Nat x u
    let j := getDNat pos xu
    if j < 15 then
      let xh := addF2Nat x h
      let l := getDNat pos xh
      if l < 15 then
        let m := getDNat pos (addF2Nat xu h)
        if m < 15 then
          if cnt == 0 then u1HitAux pts pos u h rem (i + 1) 1 (some (sort4 i j l m))
          else none
        else u1HitAux pts pos u h rem (i + 1) cnt res
      else u1HitAux pts pos u h rem (i + 1) cnt res
    else u1HitAux pts pos u h rem (i + 1) cnt res
private def u1Hit (pts pos : List Nat) (u h : Nat) : Option (Nat × Nat × Nat × Nat) :=
  u1HitAux pts pos u h 15 0 0 none
private lemma u1HitAux_spec (pts : List Nat) (u h : Nat) :
    let pos := mkPosTbl pts
    let pred (i : Nat) : Prop :=
      getDNat pos (addF2Nat (getDNat pts i) u) < 15 ∧
      getDNat pos (addF2Nat (getDNat pts i) h) < 15 ∧
      getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 15
    ∀ rem i cnt res t,
      i + rem = 15 →
      u1HitAux pts pos u h rem i cnt res = some t →
      (cnt = 0 /\ ∃ i0, i <= i0 /\ i0 < 15 /\ pred i0 ∧
        (∀ i1, i <= i1 -> i1 < 15 -> pred i1 -> i1 = i0) ∧
        t = sort4 i0
              (getDNat pos (addF2Nat (getDNat pts i0) u))
              (getDNat pos (addF2Nat (getDNat pts i0) h))
              (getDNat pos (addF2Nat (addF2Nat (getDNat pts i0) u) h))) ∨
      (cnt = 1 /\ res = some t /\ ∀ i1, i <= i1 -> i1 < 15 -> ¬pred i1) := by
  intro pos pred rem
  induction rem with
  | zero =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    by_cases hc1 : cnt = 1
    . subst hc1; simp only [beq_self_eq_true, ↓reduceIte] at hres
      exact Or.inr ⟨rfl, hres, fun i1 h1 h2 => by omega⟩
    . have hbf : (cnt == 1) = false := beq_false_of_ne hc1
      simp [hbf] at hres
  | succ rem ih =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    dsimp only at hres
    by_cases hp : pred i
    . rcases hp with ⟨hj, hl, hm⟩
      rw [if_pos hj, if_pos hl, if_pos hm] at hres
      by_cases hc0 : cnt = 0
      . subst hc0
        simp only [beq_self_eq_true, ↓reduceIte] at hres
        rcases ih (i + 1) 1 (some (sort4 i _ _ _)) t (by omega) hres with hleft | ⟨_, hreq, hnone⟩
        . omega
        . injection hreq with ht
          refine Or.inl ⟨rfl, i, le_refl _, by omega, ⟨hj, hl, hm⟩, ?_, ht.symm⟩
          intro i1 h1 h2 hp1
          by_cases heq : i1 = i
          . exact heq
          . exfalso; exact hnone i1 (by omega) h2 hp1
      . have hbf : (cnt == 0) = false := beq_false_of_ne hc0
        simp [hbf] at hres
    . have hskip : u1HitAux pts pos u h rem (i + 1) cnt res = some t := by
        by_cases hj : getDNat pos (addF2Nat (getDNat pts i) u) < 15
        . rw [if_pos hj] at hres
          by_cases hl : getDNat pos (addF2Nat (getDNat pts i) h) < 15
          . rw [if_pos hl] at hres
            have hm : ¬(getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 15) := fun h' => hp ⟨hj, hl, h'⟩
            rwa [if_neg hm] at hres
          . rwa [if_neg hl] at hres
        . rwa [if_neg hj] at hres
      rcases ih (i + 1) cnt res t (by omega) hskip with ⟨rfl, i0, hi01, hi02, hp0, huniq, ht⟩ | ⟨rfl, hreq, hnone⟩
      . refine Or.inl ⟨rfl, i0, by omega, hi02, hp0, ?_, ht⟩
        intro i1 h1 h2 hp1
        by_cases heq : i1 = i
        . subst heq; exact absurd hp1 hp
        . exact huniq i1 (by omega) h2 hp1
      . refine Or.inr ⟨rfl, hreq, fun i1 h1 h2 hp1 => ?_⟩
        by_cases heq : i1 = i
        . subst heq; exact hp hp1
        . exact hnone i1 (by omega) h2 hp1
private lemma idxOf_lt_iff_mem (pts : List Nat) (hlen : pts.length = 15) (x : Nat) :
    pts.idxOf x < 15 ↔ x ∈ pts := by
  rw [← hlen]; exact List.idxOf_lt_length_iff
private lemma getDNat_idxOf (pts : List Nat) (x : Nat) (hx : x ∈ pts) :
    getDNat pts (pts.idxOf x) = x := by
  have hlt : pts.idxOf x < pts.length := List.idxOf_lt_length_iff.mpr hx
  rw [getDNat_eq_getElem pts _ hlt, List.getElem_idxOf]
private lemma u1Hit_le_ac_sq (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (u h : Nat) (hu : u < 25) (hh : h < 25) :
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (match u1Hit pts (mkPosTbl pts) u h with
     | none => (0 : ℝ)
     | some (a, b, c, d) => p a * p b * p c * p d) ≤
    ‖ac (gShift ψ (f2OfNat u)) (f2OfNat h)‖ ^ 2 := by
  intro p
  cases hhit : u1Hit pts (mkPosTbl pts) u h with
  | none => exact sq_nonneg _
  | some t =>
    rcases t with ⟨a, b, c, d⟩
    dsimp only
    rcases ptsValid_spec pts hvalid with ⟨hlt, _⟩
    rcases u1HitAux_spec pts u h 15 0 0 none (a, b, c, d) rfl hhit with
      ⟨_, i0, _, hi0, ⟨hj0, hl0, hm0⟩, huniq, hteq⟩ | hbad
    . let uF := f2OfNat u; let hF := f2OfNat h
      let x0 := f2OfNat (getDNat pts i0)
      have hxi0_lt : getDNat pts i0 < 25 := hlt _ (getDNat_mem pts i0 (by omega))
      have hadd_lt : ∀ x y, addF2Nat x y < 25 := fun x y => by unfold addF2Nat; omega
      have hj_eq : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u) = pts.idxOf (addF2Nat (getDNat pts i0) u) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hl_eq : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h) = pts.idxOf (addF2Nat (getDNat pts i0) h) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hm_eq : getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h) =
          pts.idxOf (addF2Nat (addF2Nat (getDNat pts i0) u) h) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hmem_j : addF2Nat (getDNat pts i0) u ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hj_eq])
      have hmem_l : addF2Nat (getDNat pts i0) h ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hl_eq])
      have hmem_m : addF2Nat (addF2Nat (getDNat pts i0) u) h ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hm_eq])
      have hac_eq : ac (gShift ψ uF) hF = gShift ψ uF (x0 + hF) * star (gShift ψ uF x0) := by
        unfold ac
        rw [Finset.sum_eq_single x0]
        . intro x _ hne
          by_cases hxS : x ∈ setOfPts pts
          . by_cases hxuS : x + uF ∈ setOfPts pts
            . by_cases hxhS : x + hF ∈ setOfPts pts
              . by_cases hxuhS : x + hF + uF ∈ setOfPts pts
                . exfalso
                  rw [mem_setOfPts_iff pts hlt] at hxS hxuS hxhS hxuhS
                  let i1 := pts.idxOf (natOfF2 x)
                  have hi1_lt : i1 < 15 := (idxOf_lt_iff_mem pts hlen _).mpr hxS
                  have hpi1 : getDNat pts i1 = natOfF2 x := getDNat_idxOf pts _ hxS
                  have ha1 : addF2Nat (getDNat pts i1) u = natOfF2 (x + uF) := by
                    rw [hpi1, ← natOfF2_f2OfNat u hu]; exact addF2Nat_spec x uF
                  have ha2 : addF2Nat (getDNat pts i1) h = natOfF2 (x + hF) := by
                    rw [hpi1, ← natOfF2_f2OfNat h hh]; exact addF2Nat_spec x hF
                  have ha3 : addF2Nat (addF2Nat (getDNat pts i1) u) h = natOfF2 (x + hF + uF) := by
                    rw [ha1, ← natOfF2_f2OfNat h hh, addF2Nat_spec (x + uF) hF, add_right_comm]
                  have hp1 : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) u) < 15 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) h) < 15 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i1) u) h) < 15 := by
                    rw [getDNat_mkPosTbl pts _ (hadd_lt _ _), getDNat_mkPosTbl pts _ (hadd_lt _ _),
                      getDNat_mkPosTbl pts _ (hadd_lt _ _), ha3, ha1, ha2]
                    exact ⟨(idxOf_lt_iff_mem pts hlen _).mpr hxuS,
                           (idxOf_lt_iff_mem pts hlen _).mpr hxhS,
                           (idxOf_lt_iff_mem pts hlen _).mpr hxuhS⟩
                  have heq_i := huniq i1 (Nat.zero_le _) hi1_lt hp1
                  apply hne
                  have hnx : natOfF2 x = getDNat pts i0 := by rw [← hpi1, heq_i]
                  dsimp only [x0]; rw [← hnx, f2OfNat_natOfF2]
                . simp [gShift, hsupp _ hxuhS]
              . simp [gShift, hsupp _ hxhS]
            . simp [gShift, hsupp _ hxuS]
          . simp [gShift, hsupp _ hxS]
        . intro hx0; exact absurd (Finset.mem_univ x0) hx0
      have hnorm : ‖ac (gShift ψ uF) hF‖ ^ 2 =
          ‖ψ (x0 + hF + uF)‖ ^ 2 * ‖ψ (x0 + hF)‖ ^ 2 * ‖ψ (x0 + uF)‖ ^ 2 * ‖ψ x0‖ ^ 2 := by
        rw [hac_eq]; unfold gShift; simp only [norm_mul, norm_star]; ring
      have hadd_f2 : ∀ a b : Nat, a < 25 -> b < 25 -> f2OfNat (addF2Nat a b) = f2OfNat a + f2OfNat b := fun a b ha hb => by
        apply natOfF2_inj
        rw [natOfF2_f2OfNat _ (hadd_lt a b), ← addF2Nat_spec, natOfF2_f2OfNat a ha, natOfF2_f2OfNat b hb]
      have hpj : p (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u)) = ‖ψ (x0 + uF)‖ ^ 2 := by
        dsimp only [p]; rw [hj_eq, getDNat_idxOf pts _ hmem_j, hadd_f2 _ _ hxi0_lt hu]
      have hpl : p (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h)) = ‖ψ (x0 + hF)‖ ^ 2 := by
        dsimp only [p]; rw [hl_eq, getDNat_idxOf pts _ hmem_l, hadd_f2 _ _ hxi0_lt hh]
      have hpm : p (getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h)) = ‖ψ (x0 + hF + uF)‖ ^ 2 := by
        dsimp only [p]; rw [hm_eq, getDNat_idxOf pts _ hmem_m, hadd_f2 _ _ (hadd_lt _ _) hh,
          hadd_f2 _ _ hxi0_lt hu, add_right_comm]
      have hprod := sort4_prod p i0
        (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u))
        (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h))
        (getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h))
      rw [← hteq] at hprod
      dsimp only at hprod
      rw [hnorm, hprod, hpj, hpl, hpm]; dsimp only [p, x0]; linarith
    . omega
private def mkU1HitsNat (pts pos a4 : List Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 12).flatMap fun k =>
    let w : Nat := 5000 * (4 - getDNat a4 k)
    if w == 0 then []
    else
      let u := getDNat halfShiftsNat k
      (List.range 24).filterMap fun dh =>
        match u1Hit pts pos u (dh + 1) with
        | some (a, b, c, d) => some (a, b, c, d, w)
        | none => none
private def mkU1BucketsNat (pts pos a4 : List Nat) : List (List (Nat × Nat × Nat × Nat)) :=
  let hits := mkU1HitsNat pts pos a4
  (List.range 15).map fun a =>
    hits.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none
private def evalU1N (b c d : Nat) : List (Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (b', c', d', w) :: rest =>
    Nat.add (if Nat.beq b' b && Nat.beq c' c && Nat.beq d' d then w else 0) (evalU1N b c d rest)
private def evalU1HitsNat (a b c d : Nat) : List (Nat × Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (a', b', c', d', w) :: rest =>
    (if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0) + evalU1HitsNat a b c d rest
private lemma evalU1HitsNat_append (a b c d : Nat) (l1 l2 : List (Nat × Nat × Nat × Nat × Nat)) :
    evalU1HitsNat a b c d (l1 ++ l2) = evalU1HitsNat a b c d l1 + evalU1HitsNat a b c d l2 := by
  induction l1 with
  | nil => simp [evalU1HitsNat]
  | cons e rest ih => rcases e with ⟨a', b', c', d', w⟩; simp [evalU1HitsNat, ih, add_assoc]
private lemma evalU1N_filterMap (a b c d : Nat) (hits : List (Nat × Nat × Nat × Nat × Nat)) :
    evalU1N b c d (hits.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none) =
      evalU1HitsNat a b c d hits := by
  induction hits with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a', b', c', d', w⟩
    simp only [List.filterMap_cons, evalU1HitsNat]
    by_cases ha : a' = a
    . subst ha
      simp only [beq_self_eq_true, ↓reduceIte, evalU1N, Nat.add_eq, ih]
      congr 1
      by_cases e2 : b' = b <;> by_cases e3 : c' = c <;> by_cases e4 : d' = d <;> simp [e2, e3, e4]
    . have hbf : (a' == a) = false := beq_false_of_ne ha
      simp only [hbf, ha, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
      exact ih
private lemma evalU1HitsNat_filterMap_dh (pts pos : List Nat) (u w a b c d : Nat) (l : List Nat) :
    evalU1HitsNat a b c d (l.filterMap fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => some (a', b', c', d', w)
      | none => none) =
    (l.map fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0
      | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons dh rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases u1Hit pts pos u (dh + 1) with
    | none => simp [ih]
    | some q => rcases q with ⟨a', b', c', d'⟩; simp [evalU1HitsNat, ih]
private lemma evalU1HitsNat_flatMap_k (pts pos : List Nat) (wf : Nat -> Nat) (M a b c d : Nat) (ks : List Nat) :
    evalU1HitsNat a b c d (ks.flatMap fun k =>
      let w : Nat := wf k
      if w == 0 then []
      else
        let u := getDNat halfShiftsNat k
        (List.range M).filterMap fun dh =>
          match u1Hit pts pos u (dh + 1) with
          | some (a', b', c', d') => some (a', b', c', d', w)
          | none => none) =
    (ks.map fun k =>
      ∑ dh ∈ Finset.range M,
        match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
        | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then wf k else 0
        | none => 0).sum := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.flatMap_cons, evalU1HitsNat_append, ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases hw : wf k = 0
    . have hbt : (wf k == 0) = true := beq_iff_eq.mpr hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_pos hbt]; simp only [evalU1HitsNat]; symm
      exact Finset.sum_eq_zero fun dh _ => by cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) <;> simp [hw]
    . have hbf : (wf k == 0) = false := beq_false_of_ne hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_neg (by rw [hbf]; decide), evalU1HitsNat_filterMap_dh, sum_map_range_nat]
private lemma evalU1N_mkU1BucketsNat (pts pos a4 : List Nat) (a b c d : Nat) (ha : a < 15) :
    evalU1N b c d (getDList (mkU1BucketsNat pts pos a4) a) =
      ∑ k ∈ Finset.range 12,
        ∑ dh ∈ Finset.range 24,
          let w : Nat := 5000 * (4 - getDNat a4 k)
          match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
          | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0
          | none => 0 := by
  rw [getDList_eq_getD]; unfold mkU1BucketsNat
  have ha' : a < ((List.range 15).map fun a => (mkU1HitsNat pts pos a4).filterMap fun e =>
      if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none).length := by simp [ha]
  rw [List.getD_eq_getElem _ _ ha', List.getElem_map, List.getElem_range,
    evalU1N_filterMap, mkU1HitsNat,
    evalU1HitsNat_flatMap_k pts pos (fun k => 5000 * (4 - getDNat a4 k)) 24, sum_map_range_nat]
private lemma sum_U1_reg (pts a4 : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ha4 : ∀ k < 12, getDNat a4 k <= 4)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let pos := mkPosTbl pts
    let bks := mkU1BucketsNat pts pos a4
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) ≤
    ∑ k ∈ Finset.range 12,
      (5000 * (4 - (getDNat a4 k : ℝ))) * extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) := by
  intro pos bks p
  have hrew :
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
      ∑ k ∈ Finset.range 12,
        (5000 * (4 - (getDNat a4 k : ℝ))) *
          ∑ dh ∈ Finset.range 24,
            match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
            | none => (0 : ℝ)
            | some (a, b, c, d) => p a * p b * p c * p d := by
    have h1 : ∀ t ∈ quadsSet15,
        (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) =
        ∑ k ∈ Finset.range 12, ∑ dh ∈ Finset.range 24,
          (5000 * (4 - (getDNat a4 k : ℝ))) *
            (match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
             | none => (0 : ℝ)
             | some q => if q = t then p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 else 0) := by
      intro ⟨a, b, c, d⟩ ht
      have ha15 : a < 15 := by rw [mem_quadsSet15_iff] at ht; omega
      dsimp only [bks]; rw [evalU1N_mkU1BucketsNat pts pos a4 a b c d ha15]
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk12 := Finset.mem_range.mp hk
      have h4le : getDNat a4 k <= 4 := ha4 k hk12
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun dh _ => ?_
      cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
      | none => simp
      | some q =>
        rcases q with ⟨a', b', c', d'⟩
        by_cases heq : a' = a /\ b' = b /\ c' = c /\ d' = d
        . rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h4le]
        . have hne : (a', b', c', d') ≠ (a, b, c, d) := fun h => by
            rcases Prod.mk.inj h with ⟨e1, h'⟩; rcases Prod.mk.inj h' with ⟨e2, h''⟩
            rcases Prod.mk.inj h'' with ⟨e3, e4⟩; exact heq ⟨e1, e2, e3, e4⟩
          simp [heq, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dh _ => ?_
    rw [← Finset.mul_sum]; congr 1
    cases hhit : u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
    | none => simp
    | some q =>
      have hq_mem : q ∈ quadsSet15 := by
        rcases u1HitAux_spec pts _ _ 15 0 0 none q rfl hhit with
          ⟨_, i0, _, hi0, ⟨hj, hl, hm⟩, _, rfl⟩ | hbad
        . exact sort4_mem_quadsSet15 _ _ _ _ hi0 hj hl hm
        . omega
      rcases q with ⟨a, b, c, d⟩
      rw [Finset.sum_eq_single (a, b, c, d)]
      . simp
      . intro t _ hne; simp [Ne.symm hne]
      . intro hn; exact absurd hq_mem hn
  rw [hrew]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk12 := Finset.mem_range.mp hk
  have hw_nn : 0 <= (5000 * (4 - (getDNat a4 k : ℝ))) := by
    have : (getDNat a4 k : ℝ) <= 4 := by exact_mod_cast ha4 k hk12
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  have hu25 : getDNat halfShiftsNat k < 25 :=
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk12⟩
  have hsum_ac :
      (∑ dh ∈ Finset.range 24, ‖ac (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) (f2OfNat (dh + 1))‖ ^ 2) =
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) := by
    unfold extraG
    refine Finset.sum_bij (fun dh _ => f2OfNat (dh + 1)) (fun dh hdh => ?_)
      (fun a ha b hb h => ?_) (fun v hv => ⟨natOfF2 v - 1, ?_, ?_⟩) (fun _ _ => rfl)
    . have hlt25 : dh + 1 < 25 := by have := Finset.mem_range.mp hdh; omega
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
      have := congrArg natOfF2 h0
      rw [natOfF2_f2OfNat _ hlt25, show natOfF2 0 = 0 by decide] at this; omega
    . have ha' : a + 1 < 25 := by have := Finset.mem_range.mp ha; omega
      have hb' : b + 1 < 25 := by have := Finset.mem_range.mp hb; omega
      have := congrArg natOfF2 h
      rw [natOfF2_f2OfNat _ ha', natOfF2_f2OfNat _ hb'] at this; omega
    . have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
      have hv25 := natOfF2_lt v
      exact Finset.mem_range.mpr (by omega)
    . have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
      have hadd1 : natOfF2 v - 1 + 1 = natOfF2 v := by omega
      rw [hadd1, f2OfNat_natOfF2]
  rw [← hsum_ac]
  refine Finset.sum_le_sum fun dh hdh => ?_
  have hdh24 := Finset.mem_range.mp hdh
  exact u1Hit_le_ac_sq pts hvalid hlen ψ hsupp (getDNat halfShiftsNat k) (dh + 1) hu25 (by omega)
private def pairGRow (shX shY wK : List Nat) (mult x0 x1 y0 y1 : Nat) : Nat :=
  if Nat.beq x0 x1 || Nat.beq y0 y1 then 0
  else
    let s1 := getDNat shX x1
    let s2 := getDNat shY y1
    if Nat.beq s1 s2 then Nat.mul mult (getDNat wK s1) else 0
private def sos105D (shA shB shC wK bK : List Nat)
    (u1BkA : List (Nat × Nat × Nat × Nat))
    (la lb lc : List (Nat × List Nat)) (S2 H RH2 a b c : Nat)
    (sab : Nat) (lab : List Nat) (sbc : Nat) (lbc : List Nat)
    (sac : Nat) (lac : List Nat) (d : Nat) : Bool :=
  let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
  let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
  let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
  let gDiag :=
    if Nat.beq a d then 10000
    else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c)
    else 0
  let gU1 := evalU1N b c d u1BkA
  let multinom :=
    if Nat.beq a b then
      if Nat.beq b c then (if Nat.beq c d then 1 else 4)
      else (if Nat.beq c d then 6 else 12)
    else
      if Nat.beq b c then (if Nat.beq c d then 4 else 12)
      else (if Nat.beq c d then 12 else 24)
  let gPos := Nat.add (Nat.add (Nat.add (Nat.add g1 g2) g3) gDiag) gU1
  match getPairRow lc (Nat.sub d c) with
  | (scd, lcd) =>
    let m1 := if Nat.beq a d then 1 else 2
    let qp1 := Nat.mul m1 (Nat.add (dotNatAux lab lcd 0) RH2)
    let qn1 := Nat.mul m1 (Nat.mul H (Nat.add sab scd))
    if Nat.beq b c then
      if Nat.beq a b || Nat.beq c d then
        Nat.ble (Nat.add (Nat.mul 10000 qp1) (Nat.mul S2 (Nat.mul 784 multinom)))
                (Nat.add (Nat.mul 10000 qn1) (Nat.mul S2 gPos))
      else
        match getPairRow la (Nat.sub d a) with
        | (sad, lad) =>
          let qp3 := Nat.add qp1 (Nat.mul 2 (Nat.add (dotNatAux lad lbc 0) RH2))
          let qn3 := Nat.add qn1 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
          Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
    else
      match getPairRow lb (Nat.sub d b) with
      | (sbd, lbd) =>
        let m2 := if Nat.beq a b && Nat.beq c d then 1 else 2
        let qp2 := Nat.add qp1 (Nat.mul m2 (Nat.add (dotNatAux lac lbd 0) RH2))
        let qn2 := Nat.add qn1 (Nat.mul m2 (Nat.mul H (Nat.add sac sbd)))
        if Nat.beq a b || Nat.beq c d then
          Nat.ble (Nat.add (Nat.mul 10000 qp2) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn2) (Nat.mul S2 gPos))
        else
          match getPairRow la (Nat.sub d a) with
          | (sad, lad) =>
            let qp3 := Nat.add qp2 (Nat.mul 2 (Nat.add (dotNatAux lad lbc 0) RH2))
            let qn3 := Nat.add qn2 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
            Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                    (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
private def s105Hoist (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S2 H RH2 : Nat) (L : List (List (Nat × List Nat))) (aLo aLen : Nat) : Bool :=
  allRangeBool aLen aLo fun a =>
    forceList (getDList u1Bks a) fun bkA =>
    forceList (getDList shTbl a) fun shA =>
    forceList (getDList L a) fun la =>
    allRangeBool (Nat.sub 15 a) a fun b =>
      forceList (getDList shTbl b) fun shB =>
      forceList (getDList L b) fun lb =>
      match getPairRow la (Nat.sub b a) with
      | (sab, lab) =>
        allRangeBool (Nat.sub 15 b) b fun c =>
          forceList (getDList shTbl c) fun shC =>
          forceList (getDList L c) fun lc =>
          match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
          | (sbc, lbc), (sac, lac) =>
            allRangeBool (Nat.sub 15 c) c fun d =>
              sos105D shA shB shC wK bK bkA la lb lc S2 H RH2 a b c sab lab sbc lbc sac lac d
private def s105Meta (pts p1000 a4 : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S R : Nat) (L : List (List (Nat × List Nat))) : Bool :=
  ptsValid pts && pts.length == 15 && S > 0 &&
  a4.length == 12 && a4.all (fun x => x <= 4) &&
  shTbl == mkShTbl pts &&
  wK == (List.range 12).map (fun k => 40000 + 5 * getDNat a4 k * getDNat p1000 k) &&
  bK == (List.range 12).map (fun k => 20000 - 1250 * getDNat a4 k) &&
  u1Bks == mkU1BucketsNat pts (mkPosTbl pts) a4 &&
  L.length == 15 &&
  (List.range 15).all fun x0 =>
    let row := getDList L x0
    row.length == 15 - x0 &&
    row.all fun e => e.2.length == R && e.1 == e.2.sum
private lemma autocorr_and_Bval_on_pts15 (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (k : Nat) (hk : k < 12) :
    (autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts j))‖ ^ 2 else 0) ∧
    (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          (‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) ^ 2 * (‖ψ (f2OfNat (getDNat pts j))‖ ^ 2) ^ 2 else 0) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let u := f2OfNat (getDNat halfShiftsNat k)
  have hu_ne : u ≠ 0 := (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ 0) ⟨k, hk⟩
  have h2u_ne : u ≠ -u :=
    (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ -(f2OfNat (getDNat halfShiftsNat c.val))) ⟨k, hk⟩
  have hgen : ∀ (f : F2 -> ℝ), (∀ x : F2, x ∉ setOfPts pts -> f x = 0) →
      (∑ x : F2, f (x + u) * f x) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
    intro f hf
    let E := setOfPts pts
    have h1 : (∑ x : F2, f (x + u) * f x) = ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by
      have hsub : ∑ x : F2, f (x + u) * f x = ∑ x ∈ E, f (x + u) * f x := by
        symm; exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hf x hx]
      rw [hsub]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxu : x + u ∈ E
      . rw [Finset.sum_eq_single (x + u)]
        . simp
        . intro y _ hy; rw [if_neg hy]
        . intro hn; exact absurd hxu hn
      . rw [hf _ hxu, zero_mul]; symm
        exact Finset.sum_eq_zero fun y hy => by rw [if_neg (fun heq => hxu (by rw [← heq]; exact hy))]
    have h2 : 2 * (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
        ∑ x ∈ E, ∑ y ∈ E, if y = x + u \/ x = y + u then f x * f y else 0 := by
      have hswap : (∑ x ∈ E, ∑ y ∈ E, if x = y + u then f x * f y else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by rw [Finset.sum_comm]
      have hcomm : (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f x * f y else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hdisj : ∀ x y : F2, (if y = x + u \/ x = y + u then f x * f y else 0) =
          (if y = x + u then f x * f y else 0) + (if x = y + u then f x * f y else 0) := by
        intro x y
        by_cases h1' : y = x + u <;> by_cases h2' : x = y + u
        . exfalso; apply h2u_ne
          have : u + u = 0 := by have := congrArg (· - x) h2'; rw [h1'] at this; simpa [add_assoc] using this.symm
          exact eq_neg_of_add_eq_zero_left this
        . rw [if_pos (Or.inl h1'), if_pos h1', if_neg h2', add_zero]
        . rw [if_pos (Or.inr h2'), if_neg h1', if_pos h2', zero_add]
        . simp only [h1', h2', or_self, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hdisj x y]
      simp_rw [Finset.sum_add_distrib, hswap, hcomm]; ring
    have h3 : (∑ x ∈ E, ∑ y ∈ E, if y = x + u \/ x = y + u then f x * f y else 0) =
        2 * ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
      dsimp only [E]; rw [sum_setOfPts pts hnd hlt]; simp_rw [sum_setOfPts pts hnd hlt, hlen]
      have hiff : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
          (if f2OfNat (getDNat pts j) = f2OfNat (getDNat pts i) + u ∨
              f2OfNat (getDNat pts i) = f2OfNat (getDNat pts j) + u
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          (if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) +
          (if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) := by
        intro i hi j hj
        have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by omega))
        by_cases hij : i = j
        . subst hij
          have hno : ¬(f2OfNat (getDNat pts i) = f2OfNat (getDNat pts i) + u) := fun h =>
            hu_ne (by have := congrArg (· - f2OfNat (getDNat pts i)) h; simpa using this.symm)
          simp [hno]
        . have hneF : f2OfNat (getDNat pts i) ≠ f2OfNat (getDNat pts j) := fun heq => by
            have := congrArg natOfF2 heq
            rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj, getDNat_eq_getElem pts i (by omega),
              getDNat_eq_getElem pts j (by omega)] at this
            exact hij ((List.Nodup.getElem_inj_iff hnd).mp this)
          have hsp := hshiftOfDiff_spec (f2OfNat (getDNat pts i)) (f2OfNat (getDNat pts j)) hneF k hk
          rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj] at hsp
          rcases lt_trichotomy i j with hlt' | rfl | hgt'
          . rw [if_neg (by omega : ¬(j < i /\ _)), add_zero]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            . rw [if_pos (hsp.mp hsh), if_pos ⟨hlt', hsh⟩]
            . rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
          . exact absurd rfl hij
          . rw [if_neg (by omega : ¬(i < j /\ _)), zero_add]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            . rw [if_pos (hsp.mp hsh), if_pos ⟨hgt', hsh⟩]
            . rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hiff i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hsw2 : (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by have := Finset.mem_range.mp hi; omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by have := Finset.mem_range.mp hj; omega))
        rw [hshiftOfDiff_symm _ _ hlj hli]; split_ifs <;> ring
      rw [hsw2]; ring
    linarith
  refine ⟨?_, ?_⟩
  . exact hgen (fun x => ‖ψ x‖ ^ 2) fun x hx => by simp [hsupp x hx]
  . have hB : Bval (gShift ψ u) = ∑ x : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      unfold Bval gShift; refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]; ring
    rw [hB]; exact hgen (fun x => (‖ψ x‖ ^ 2) ^ 2) fun x hx => by simp [hsupp x hx]
private lemma pow4_sum_eq_quadsSet15 (p : Nat -> ℝ) :
    (∑ i ∈ Finset.range 15, p i) ^ 4 =
    ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      ((if Nat.beq a b then
          if Nat.beq b c then (if Nat.beq c d then 1 else 4)
          else (if Nat.beq c d then 6 else 12)
        else
          if Nat.beq b c then (if Nat.beq c d then 4 else 12)
          else (if Nat.beq c d then 12 else 24) : Nat) : ℝ) * (p a * p b * p c * p d) := by
  have hsq : (∑ i ∈ Finset.range 15, p i) ^ 2 =
      ∑ u ∈ (pairsList 15).toFinset, (if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2) := by
    have hset : (pairsList 15).toFinset = (Finset.range 15 ×ˢ Finset.range 15).filter fun u : Nat × Nat => u.1 <= u.2 := by
      ext u; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsp : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
        p i * p j = (if i = j then p i * p j else 0) + (if i < j then p i * p j else 0) + (if j < i then p i * p j else 0) := by
      intro i _ j _; rcases lt_trichotomy i j with h | rfl | h
      . simp [h, ne_of_lt h, not_lt_of_gt h]
      . simp
      . simp [h, ne_of_gt h, not_lt_of_gt h]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]; simp_rw [Finset.sum_add_distrib]
    have hsw : (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if j < i then p i * p j else 0) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if i < j then p i * p j else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    . simp [le_of_lt h, ne_of_lt h, h]; ring
    . simp
    . simp [not_le_of_gt h, ne_of_gt h, not_lt_of_gt h]
  have h4 : (∑ i ∈ Finset.range 15, p i) ^ 4 = ((∑ i ∈ Finset.range 15, p i) ^ 2) ^ 2 := by ring
  rw [h4, hsq, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [sum_m2_pair_regroup_gen 15 (fun u v => ((if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2)) *
      ((if v.1 = v.2 then (1 : ℝ) else 2) * (p v.1 * p v.2))) (fun u v => by ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let w : (Nat × Nat) × (Nat × Nat) -> Int := fun P =>
    (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
  have hw_term : ∀ u0 u1 v0 v1,
      let P := normP u0 u1 v0 v1
      (if P.1 = P.2 then (1 : ℝ) else 2) * (((if P.1.1 = P.1.2 then (1 : ℝ) else 2) * (p P.1.1 * p P.1.2)) *
        ((if P.2.1 = P.2.2 then (1 : ℝ) else 2) * (p P.2.1 * p P.2.2))) =
      (w P : ℝ) * (p u0 * p u1 * p v0 * p v1) := fun u0 u1 v0 v1 => by
    dsimp only [w]; rw [← normP_prod4 p u0 u1 v0 v1]; split_ifs <;> push_cast <;> ring
  have hmc := multinom_coeff_eq a b c d hab hbc hcd
  have hc_real : ((w (normP a b c d) +
      (if normP a c b d = normP a b c d then 0 else w (normP a c b d)) +
      (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0 else w (normP a d b c)) : Int) : ℝ) =
      ((if Nat.beq a b then if Nat.beq b c then if Nat.beq c d then 1 else 4 else if Nat.beq c d then 6 else 12
        else if Nat.beq b c then if Nat.beq c d then 4 else 12 else if Nat.beq c d then 12 else 24 : Nat) : ℝ) := by
    rw [hmc]
    by_cases e1 : a = b <;> by_cases e2 : b = c <;> by_cases e3 : c = d <;> simp [e1, e2, e3]
  dsimp only; rw [← hc_real, hw_term a b c d]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h31 : normP a d b c = normP a b c d <;>
    by_cases h32 : normP a d b c = normP a c b d
  . simp [h21, h31]
  . exact absurd (h31.trans h21.symm) h32
  . exact absurd (h32.trans h21) h31
  . rw [hw_term a d b c]; simp only [h21, h31, or_self, ↓reduceIte, add_zero]; push_cast; ring
  . exact absurd (h32.symm.trans h31) h21
  . rw [hw_term a c b d]; simp only [h21, h31, true_or, ↓reduceIte, add_zero]; push_cast; ring
  . rw [hw_term a c b d]; simp only [h21, h32, or_true, ↓reduceIte, add_zero]; push_cast; ring
  . rw [hw_term a c b d, hw_term a d b c]; simp only [h21, h31, h32, or_self, ↓reduceIte]; push_cast; ring
private lemma ordered_pairings_sum {α : Type} [AddCommMonoid α]
    (F : (Nat × Nat) -> (Nat × Nat) -> α)
    (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
    (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
    (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
    (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) +
      (if b = c then 0 else if a = b /\ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) +
      (if a = b \/ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
  have hp1 : normP a b c d = ((a, b), (c, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have hp2 : normP a c b d = ((a, c), (b, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have h1_diag : ((a, b) = (c, d)) ↔ a = d := by simp; omega
  have h21_iff : normP a c b d = normP a b c d ↔ b = c := by rw [hp1, hp2]; simp; omega
  have h2_diag : ((a, c) = (b, d)) ↔ a = b /\ c = d := by simp
  have h3_dup : (normP a d b c = normP a b c d \/ normP a d b c = normP a c b d) ↔ a = b \/ c = d := by
    rw [normP_eq_iff, normP_eq_iff]; omega
  have ht1_eq : (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) =
      (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) := by
    rw [hp1]; simp only [h1_diag]
  have ht2_eq : (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) =
      (if b = c then 0 else if a = b /\ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) := by
    by_cases h : b = c
    . rw [if_pos (h21_iff.mpr h), if_pos h]
    . rw [if_neg (fun hc => h (h21_iff.mp hc)), if_neg h, hp2]; simp only [h2_diag]
  have ht3_eq : (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
      (if a = b \/ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
    by_cases h : a = b \/ c = d
    . rw [if_pos (h3_dup.mpr h), if_pos h]
    . have hab' : a < b := by omega
      have hp3 : normP a d b c = ((a, d), (b, c)) := by unfold normP; rw [if_pos (by simp; omega)]
      have hne3 : (a, d) ≠ (b, c) := by intro heq; have := (Prod.mk.inj heq).1; omega
      rw [if_neg (fun hc => h (h3_dup.mp hc)), if_neg h, hp3, if_neg hne3]
  rw [ht1_eq, ht2_eq, ht3_eq]
private lemma sos105_Ak2_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (wK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
    ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let shA := getDList shTbl a; let shB := getDList shTbl b; let shC := getDList shTbl c
      let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
      let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
      let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
      ((Nat.add (Nat.add g1 g2) g3 : Nat) : ℝ) * (p a * p b * p c * p d) := by
  intro shTbl p
  let P15 := (pairsList 15).toFinset
  have hP15 : P15 = (Finset.range 15 ×ˢ Finset.range 15).filter fun u : Nat × Nat => u.1 <= u.2 := by
    ext u; simp only [P15, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hsh_get : ∀ i j, getDNat (getDList shTbl i) j = (shTbl.getD i []).getD j 0 := fun i j => by
    rw [getDList_eq_getD, getDNat_eq_getD]
  have hAk_P15 : ∀ k < 12, autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ u ∈ P15, if u.1 ≠ u.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k then p u.1 * p u.2 else 0 := by
    intro k hk
    rw [(autocorr_and_Bval_on_pts15 pts hvalid hlen ψ hsupp k hk).1, hP15, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
    dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    . by_cases h4 : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4, p]
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4]
    . simp
    . simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  have hstep : ∀ k ∈ Finset.range 12,
      (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 =
      ∑ u ∈ P15, ∑ v ∈ P15,
        if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k /\ (shTbl.getD v.1 []).getD v.2 0 = k
        then (getDNat wK k : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) else 0 := by
    intro k hk
    rw [hAk_P15 k (Finset.mem_range.mp hk), sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u.1 ≠ u.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k <;>
      by_cases hv : v.1 ≠ v.2 /\ (shTbl.getD v.1 []).getD v.2 0 = k
    . rw [if_pos hu, if_pos hv, if_pos ⟨hu.1, hv.1, hu.2, hv.2⟩]; ring
    . rw [if_pos hu, if_neg hv, mul_zero, mul_zero, if_neg (fun hc => hv ⟨hc.2.1, hc.2.2.2⟩)]
    . rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
    . rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
  have hAk2_sum :
      (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
      ∑ u ∈ P15, ∑ v ∈ P15,
        (if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
         then (getDNat wK ((shTbl.getD u.1 []).getD u.2 0) : ℝ) else 0) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu15 : u.1 < 15 /\ u.2 < 15 := by simp only [P15, List.mem_toFinset, mem_pairsList_iff] at hu; omega
    have hsh_lt : (shTbl.getD u.1 []).getD u.2 0 < 12 := by
      dsimp only [shTbl]; rw [getSh_mkShTbl pts u.1 u.2 (by omega) (by omega)]; exact hshiftOfDiff_lt _
    rw [Finset.sum_eq_single ((shTbl.getD u.1 []).getD u.2 0)]
    . by_cases hc : u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
      . rw [if_pos ⟨hc.1, hc.2.1, rfl, hc.2.2.symm⟩, if_pos hc]
      . rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.symm⟩), if_neg hc, zero_mul]
    . intro k _ hkne; rw [if_neg (fun h => hkne h.2.2.1.symm)]
    . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
  rw [hAk2_sum, sum_m2_pair_regroup_gen 15 _ (fun u v => by
    by_cases h1 : u.1 = u.2 <;> by_cases h2 : v.1 = v.2 <;>
      by_cases h3 : (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . rw [h3]; simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
    . rw [if_neg (fun hc => h3 hc.2.2), if_neg (fun hc => h3 hc.2.2.symm)]; ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let F : (Nat × Nat) -> (Nat × Nat) -> Nat := fun u v =>
    if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    then getDNat wK ((shTbl.getD u.1 []).getD u.2 0) else 0
  have hord := ordered_pairings_sum F a b c d hab hbc hcd
  have hpair_eq : ∀ mult x0 x1 y0 y1,
      pairGRow (getDList shTbl x0) (getDList shTbl y0) wK mult x0 x1 y0 y1 = mult * F (x0, x1) (y0, y1) := by
    intro mult x0 x1 y0 y1; unfold pairGRow; dsimp only [F]; rw [hsh_get, hsh_get]
    simp only [natBeq_eq_beq, beq_iff_eq, Nat.mul_eq]
    by_cases e1 : x0 = x1 <;> by_cases e2 : y0 = y1 <;>
      by_cases e3 : (shTbl.getD x0 []).getD x1 0 = (shTbl.getD y0 []).getD y1 0 <;> simp [e1, e2, e3]
  have hcoef : ∀ P : (Nat × Nat) × (Nat × Nat),
      (if P.1 = P.2 then (1 : ℝ) else 2) *
        ((if P.1.1 ≠ P.1.2 /\ P.2.1 ≠ P.2.2 /\ (shTbl.getD P.1.1 []).getD P.1.2 0 = (shTbl.getD P.2.1 []).getD P.2.2 0
          then (getDNat wK ((shTbl.getD P.1.1 []).getD P.1.2 0) : ℝ) else 0) *
          (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
      ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Nat) : ℝ) *
        (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
    intro ⟨u, v⟩; dsimp only [F]
    by_cases h1 : u = v <;> by_cases h2 : u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    . rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; ring
    . rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
    . rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; push_cast; ring
    . rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
  dsimp only at hord ⊢
  rw [hcoef (normP a b c d), normP_prod4 p a b c d]
  have hrhs :
      ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
         else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
        (if normP a c b d = normP a b c d then 0
         else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
         else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
        (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
         else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
         else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Nat) =
      Nat.add (Nat.add (pairGRow (getDList shTbl a) (getDList shTbl c) wK (if Nat.beq a d then 1 else 2) a b c d)
        (if Nat.beq b c then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d))
        (if Nat.beq a b || Nat.beq c d then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK 2 a d b c) := by
    rw [hord, hpair_eq, hpair_eq, hpair_eq]
    simp only [Nat.add_eq, natBeq_eq_beq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    split_ifs <;> omega
  rw [← hrhs]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d \/ normP a d b c = normP a c b d
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
private lemma sos105_Diag_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (bK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    10000 * P4 ψ + ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
    ∑ t ∈ quadsSet15,
      ((if Nat.beq t.1 t.2.2.2 then 10000
        else if Nat.beq t.1 t.2.1 && Nat.beq t.2.2.1 t.2.2.2 then getDNat bK (getDNat (getDList shTbl t.1) t.2.2.1)
        else 0 : Nat) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  intro shTbl p
  have hP4_q : 10000 * P4 ψ =
      ∑ t ∈ quadsSet15, (if t.1 = t.2.1 /\ t.2.1 = t.2.2.1 /\ t.2.2.1 = t.2.2.2 then (10000 : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0) := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 4 = P4 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen, Finset.mul_sum]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun i hi => ⟨(i, i, i, i), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet15_iff, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; dsimp only at h ht1 ht2; subst h; simp_all
    . simp only [Finset.mem_range] at hi; simp only [Finset.mem_filter, mem_quadsSet15_iff]
      exact ⟨⟨le_refl i, le_refl i, le_refl i, hi⟩, trivial, trivial, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, e2, e3⟩; rw [← e3, ← e2, ← e1]; dsimp only [p]; ring
  have hBk_q : ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ t ∈ quadsSet15,
        if t.1 = t.2.1 /\ t.2.1 < t.2.2.1 /\ t.2.2.1 = t.2.2.2 then
          (getDNat bK ((shTbl.getD t.1 []).getD t.2.2.1 0) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0 := by
    have h1 : (∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j then (getDNat bK ((shTbl.getD i []).getD j 0) : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
      have hk_e : ∀ k ∈ Finset.range 12,
          (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
          ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
            if i < j /\ (shTbl.getD i []).getD j 0 = k then (getDNat bK k : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
        intro k hk
        rw [(autocorr_and_Bval_on_pts15 pts hvalid hlen ψ hsupp k (Finset.mem_range.mp hk)).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hk_e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
      have hsh_lt : (shTbl.getD i []).getD j 0 < 12 := by
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; exact hshiftOfDiff_lt _
      rw [Finset.sum_eq_single ((shTbl.getD i []).getD j 0)]
      . by_cases hij : i < j <;> simp [hij]
      . intro k _ hkne; rw [if_neg (fun h => hkne h.2.symm)]
      . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
    rw [h1, ← Finset.sum_product', ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2.1)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun ij hij => ⟨(ij.1, ij.1, ij.2, ij.2), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet15_iff, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp_all
    . simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rw [mem_quadsSet15_iff]; exact ⟨⟨le_refl ij.1, le_of_lt hij.2, le_refl ij.2, hij.1.2⟩, trivial, hij.2, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, _, e3⟩; rw [← e1, ← e3]; ring
  rw [hP4_q, hBk_q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht ⊢
  simp only [getDList_eq_getD, getDNat_eq_getD, natBeq_eq_beq, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> first | omega | ring
private def signedDot (L : List (List (Nat × List Nat))) (R H x0 x1 y0 y1 : Nat) : Int :=
  let rx := getPairRow (getDList L x0) (x1 - x0)
  let ry := getPairRow (getDList L y0) (y1 - y0)
  ∑ r ∈ Finset.range R, (((rx.2.getD r 0 : Int) - (H : Int)) * ((ry.2.getD r 0 : Int) - (H : Int)))
private lemma signedDot_comm (L : List (List (Nat × List Nat))) (R H x0 x1 y0 y1 : Nat) :
    signedDot L R H x0 x1 y0 y1 = signedDot L R H y0 y1 x0 x1 := by
  unfold signedDot; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
private lemma sos105_Q_nonneg_and_reg (L : List (List (Nat × List Nat))) (R H : Nat) (p : Nat -> ℝ) :
    0 <= ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
  let P15 := (pairsList 15).toFinset
  have hQ_nn : 0 <= ∑ u ∈ P15, ∑ v ∈ P15,
      ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    have hgram :
        (∑ u ∈ P15, ∑ v ∈ P15,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
        ∑ r ∈ Finset.range R,
          (∑ u ∈ P15, ((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) ^ 2 := by
      have hdot : ∀ u ∈ P15, ∀ v ∈ P15,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) =
          ∑ r ∈ Finset.range R,
            (((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) *
            (((((getPairRow (getDList L v.1) (v.2 - v.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p v.1 * p v.2)) := by
        intro u _ v _; unfold signedDot; rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hdot u hu v hv]
      calc _ = ∑ u ∈ P15, ∑ r ∈ Finset.range R, ∑ v ∈ P15, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range R, ∑ u ∈ P15, ∑ v ∈ P15, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun r _ => by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hgram]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_reg :
      (∑ u ∈ P15, ∑ v ∈ P15,
        ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
      ∑ t ∈ quadsSet15,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
    rw [sum_m2_pair_regroup_gen 15 _ (fun u v => by rw [signedDot_comm]; ring)]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
    let F : (Nat × Nat) -> (Nat × Nat) -> Int := fun u v => signedDot L R H u.1 u.2 v.1 v.2
    have hord := ordered_pairings_sum F a b c d hab hbc hcd
    have hcoef : ∀ P : (Nat × Nat) × (Nat × Nat),
        (if P.1 = P.2 then (1 : ℝ) else 2) * (((F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
        ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
      intro ⟨u, v⟩; by_cases h1 : u = v <;> (simp [h1]; try ring)
    dsimp only at hord ⊢
    change (if (normP a b c d).1 = (normP a b c d).2 then (1 : ℝ) else 2) * (((F (normP a b c d).1 (normP a b c d).2 : Int) : ℝ) * (p (normP a b c d).1.1 * p (normP a b c d).1.2 * p (normP a b c d).2.1 * p (normP a b c d).2.2)) +
      (if normP a c b d = normP a b c d then 0 else (if (normP a c b d).1 = (normP a c b d).2 then (1 : ℝ) else 2) * (((F (normP a c b d).1 (normP a c b d).2 : Int) : ℝ) * (p (normP a c b d).1.1 * p (normP a c b d).1.2 * p (normP a c b d).2.1 * p (normP a c b d).2.2))) +
      (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0 else (if (normP a d b c).1 = (normP a d b c).2 then (1 : ℝ) else 2) * (((F (normP a d b c).1 (normP a d b c).2 : Int) : ℝ) * (p (normP a d b c).1.1 * p (normP a d b c).1.2 * p (normP a d b c).2.1 * p (normP a d b c).2.2))) = _
    rw [hcoef (normP a b c d), normP_prod4 p a b c d]
    have hrhs :
        ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
           else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
          (if normP a c b d = normP a b c d then 0
           else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
           else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
          (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
           else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
           else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Int) =
        ((if a = d then 1 else 2) * signedDot L R H a b c d +
          (if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d) +
          (if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c)) := by
      rw [hord]
      by_cases ead : a = d <;> by_cases ebc : b = c <;> by_cases eab : a = b <;> by_cases ecd : c = d <;>
        simp [ead, ebc, eab, ecd, F] <;> omega
    rw [← hrhs]
    by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d \/ normP a d b c = normP a c b d
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  rwa [← hQ_reg]
private lemma sos105D_spec (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (L : List (List (Nat × List Nat))) (S2 H R a b c d : Nat)
    (hab : a <= b) (hbc : b <= c) (hcd : c <= d) (hd15 : d < 15)
    (hL : ∀ x0 < 15, ∀ x1, x0 <= x1 -> x1 < 15 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum)
    (hchk :
      let la := getDList L a; let lb := getDList L b; let lc := getDList L c
      let pab := getPairRow la (b - a); let pbc := getPairRow lb (c - b); let pac := getPairRow la (c - a)
      sos105D (getDList shTbl a) (getDList shTbl b) (getDList shTbl c) wK bK (getDList u1Bks a)
        la lb lc S2 H (R * (H * H)) a b c pab.1 pab.2 pbc.1 pbc.2 pac.1 pac.2 d = true) :
    let shA := getDList shTbl a; let shB := getDList shTbl b; let shC := getDList shTbl c
    let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
    let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
    let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
    let gDiag := if Nat.beq a d then 10000 else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c) else 0
    let gU1 := evalU1N b c d (getDList u1Bks a)
    let multinom : Nat :=
      if Nat.beq a b then if Nat.beq b c then (if Nat.beq c d then 1 else 4) else (if Nat.beq c d then 6 else 12)
      else if Nat.beq b c then (if Nat.beq c d then 4 else 12) else (if Nat.beq c d then 12 else 24)
    let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
    let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
    let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
    10000 * (q1 + q2 + q3) <= (S2 : Int) * (((g1 + g2 + g3 + gDiag + gU1 : Nat) : Int) - 784 * (multinom : Int)) := by
  have hsd : ∀ x0 x1 y0 y1, x0 <= x1 -> x1 < 15 -> y0 <= y1 -> y1 < 15 →
      let rx := getPairRow (getDList L x0) (x1 - x0)
      let ry := getPairRow (getDList L y0) (y1 - y0)
      signedDot L R H x0 x1 y0 y1 =
        ((dotNatAux rx.2 ry.2 0 + R * (H * H) : Nat) : Int) - ((H * (rx.1 + ry.1) : Nat) : Int) := by
    intro x0 x1 y0 y1 hx1 hx2 hy1 hy2
    rcases hL x0 (by omega) x1 hx1 hx2 with ⟨hlx, hsx⟩
    rcases hL y0 (by omega) y1 hy1 hy2 with ⟨hly, hsy⟩
    unfold signedDot; dsimp only; rw [dotNat_signed _ _ R H hlx hly, hsx, hsy]
  have h1 := hsd a b c d hab (by omega) hcd hd15
  have h2 := hsd a c b d (by omega) (by omega) (by omega) hd15
  have h3 := hsd a d b c (by omega) hd15 hbc (by omega)
  dsimp only [sos105D] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hchk
  set shA := getDList shTbl a
  set shB := getDList shTbl b
  set shC := getDList shTbl c
  set gPos : Nat :=
    pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d +
    (if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d) +
    (if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c) +
    (if Nat.beq a d then 10000 else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c) else 0) +
    evalU1N b c d (getDList u1Bks a)
  set multinom : Nat :=
    if Nat.beq a b then if Nat.beq b c then (if Nat.beq c d then 1 else 4) else (if Nat.beq c d then 6 else 12)
    else if Nat.beq b c then (if Nat.beq c d then 4 else 12) else (if Nat.beq c d then 12 else 24)
  change (match getPairRow (getDList L c) (d - c) with
    | (scd, lcd) =>
      let m1 := if Nat.beq a d then 1 else 2
      let qp1 := m1 * (dotNatAux (getPairRow (getDList L a) (b - a)).2 lcd 0 + R * (H * H))
      let qn1 := m1 * (H * ((getPairRow (getDList L a) (b - a)).1 + scd))
      if Nat.beq b c then
        if Nat.beq a b || Nat.beq c d then
          Nat.ble (10000 * qp1 + S2 * (784 * multinom)) (10000 * qn1 + S2 * gPos)
        else
          match getPairRow (getDList L a) (d - a) with
          | (sad, lad) =>
            Nat.ble (10000 * (qp1 + 2 * (dotNatAux lad (getPairRow (getDList L b) (c - b)).2 0 + R * (H * H))) + S2 * (784 * multinom))
                    (10000 * (qn1 + 2 * (H * (sad + (getPairRow (getDList L b) (c - b)).1))) + S2 * gPos)
      else
        match getPairRow (getDList L b) (d - b) with
        | (sbd, lbd) =>
          let m2 := if Nat.beq a b && Nat.beq c d then 1 else 2
          let qp2 := qp1 + m2 * (dotNatAux (getPairRow (getDList L a) (c - a)).2 lbd 0 + R * (H * H))
          let qn2 := qn1 + m2 * (H * ((getPairRow (getDList L a) (c - a)).1 + sbd))
          if Nat.beq a b || Nat.beq c d then
            Nat.ble (10000 * qp2 + S2 * (784 * multinom)) (10000 * qn2 + S2 * gPos)
          else
            match getPairRow (getDList L a) (d - a) with
            | (sad, lad) =>
              Nat.ble (10000 * (qp2 + 2 * (dotNatAux lad (getPairRow (getDList L b) (c - b)).2 0 + R * (H * H))) + S2 * (784 * multinom))
                      (10000 * (qn2 + 2 * (H * (sad + (getPairRow (getDList L b) (c - b)).1))) + S2 * gPos)) = true at hchk
  change 10000 * ((if a = d then 1 else 2) * signedDot L R H a b c d +
      (if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d) +
      (if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c)) ≤
    (S2 : Int) * ((gPos : Int) - 784 * (multinom : Int))
  simp only [natBeq_eq_beq] at hchk
  by_cases hbc_eq : b = c
  . have hbc_b : (b == c) = true := beq_iff_eq.mpr hbc_eq
    rw [if_pos hbc_b] at hchk
    by_cases h3_eq : a = b \/ c = d
    . have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      rw [if_pos hbc_eq, if_pos h3_eq, h1]
      by_cases ead : a = d
      . rw [if_pos (beq_iff_eq.mpr ead)] at hleI; rw [if_pos ead]; push_cast at hleI ⊢; linarith
      . rw [if_neg (by rw [beq_false_of_ne ead]; decide)] at hleI; rw [if_neg ead]; push_cast at hleI ⊢; linarith
    . have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_pos hbc_eq, if_neg h3_eq, if_neg hne_ad, h1, h3]
      push_cast at hleI ⊢; linarith
  . have hbc_b : (b == c) = false := beq_false_of_ne hbc_eq
    rw [if_neg (by rw [hbc_b]; decide)] at hchk
    by_cases h3_eq : a = b \/ c = d
    . have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_neg hbc_eq, if_pos h3_eq, if_neg hne_ad, h1, h2]
      by_cases eab : a = b /\ c = d
      . have h12b : (a == b && c == d) = true := by simp [eab.1, eab.2]
        rw [if_pos h12b] at hleI; rw [if_pos eab]; push_cast at hleI ⊢; linarith
      . have h12b : (a == b && c == d) = false := by
          by_cases e1 : a = b
          . have e2 : c ≠ d := fun h => eab ⟨e1, h⟩; simp [e1, beq_false_of_ne e2]
          . simp [beq_false_of_ne e1]
        rw [if_neg (by rw [h12b]; decide)] at hleI; rw [if_neg eab]; push_cast at hleI ⊢; linarith
    . have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      have h12b : (a == b && c == d) = false := by simp [beq_false_of_ne h1']
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide), if_neg (by rw [h12b]; decide)] at hleI
      rw [if_neg hbc_eq, if_neg h3_eq, if_neg hne_ad, if_neg (fun hc => h1' hc.1), h1, h2, h3]
      push_cast at hleI ⊢; linarith
private lemma sos105_sound_slices3 (pts p1000 a4 : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S H R : Nat) (L : List (List (Nat × List Nat)))
    (hMeta : s105Meta pts p1000 a4 shTbl wK bK u1Bks S R L = true)
    (h0 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 0 2 = true)
    (h1 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 2 3 = true)
    (h2 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 5 10 = true)
    (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (hshift : ∀ k < 12, getDNat a4 k > 0 →
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat p1000 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) :
    (49 / 625 : ℝ) <= purity ψ := by
  simp only [s105Meta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvalid, hlen⟩, hS_pos⟩, ha4_len⟩, ha4_le⟩, hSh⟩, hWK⟩, hBK⟩, hU1⟩, hLlen⟩, hLrows⟩
  subst hSh; subst hU1
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  have ha4_bound : ∀ k < 12, getDNat a4 k <= 4 := fun k hk => by
    have hk' : k < a4.length := by omega
    rw [getDNat_eq_getElem a4 k hk']; exact ha4_le a4[k] (List.getElem_mem hk')
  have hWK_at : ∀ k < 12, getDNat wK k = 40000 + 5 * getDNat a4 k * getDNat p1000 k := fun k hk => by
    rw [hWK, getDNat_eq_getElem _ k (by simp [hk]), List.getElem_map, List.getElem_range]
  have hBK_at : ∀ k < 12, getDNat bK k = 20000 - 1250 * getDNat a4 k := fun k hk => by
    rw [hBK, getDNat_eq_getElem _ k (by simp [hk]), List.getElem_map, List.getElem_range]
  have hL_ok : ∀ x0 < 15, ∀ x1, x0 <= x1 -> x1 < 15 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum := by
    intro x0 hx0 x1 hx1 hx15
    rcases hLrows x0 (List.mem_range.mpr hx0) with ⟨hrow_len, hrow_all⟩
    have hlt_row : x1 - x0 < (getDList L x0).length := by omega
    rw [getPairRow_eq_getD, List.getD_eq_getElem _ _ hlt_row]
    exact hrow_all _ (List.getElem_mem hlt_row)
  let shTbl := mkShTbl pts
  let pos := mkPosTbl pts
  let u1Bks := mkU1BucketsNat pts pos a4
  let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
  have hsum_p : ∑ i ∈ Finset.range 15, p i = 1 := by
    have hsub : ∑ x ∈ setOfPts pts, ‖ψ x‖ ^ 2 = 1 := by
      rw [← hψ]; exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
  have hU1_le := sum_U1_reg pts a4 hvalid hlen ha4_bound ψ hsupp
  have hpur_lb :
      10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 15, p i) ^ 4 ≤
      10000 * (purity ψ - 49 / 625) := by
    rw [hsum_p, one_pow, mul_one, purity_eq_halfShifts ψ]
    have hsum_k :
        (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
          (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
          (5000 * (4 - (getDNat a4 k : ℝ))) * extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))) ≤
        ∑ k ∈ Finset.range 12, 20000 * (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
          2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
          extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk12 := Finset.mem_range.mp hk
      have ha4k := ha4_bound k hk12
      have h1250 : 1250 * getDNat a4 k <= 20000 := by omega
      rw [hBK_at k hk12, hWK_at k hk12, Nat.cast_sub h1250]; push_cast
      by_cases ha0 : getDNat a4 k = 0
      . rw [ha0]; push_cast; linarith
      . have hpos : getDNat a4 k > 0 := by omega
        have hsh := hshift k hk12 hpos
        have ha_nn : (0 : ℝ) <= (getDNat a4 k : ℝ) := Nat.cast_nonneg _
        nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_k
    dsimp only [u1Bks, pos, p] at hU1_le ⊢
    linarith
  have hQ_nn := sos105_Q_nonneg_and_reg L R H p
  have hall_d : ∀ a < 15, ∀ b, a <= b -> b < 15 -> ∀ c, b <= c -> c < 15 -> ∀ d, c <= d -> d < 15 →
      let la := getDList L a; let lb := getDList L b; let lc := getDList L c
      let pab := getPairRow la (b - a); let pbc := getPairRow lb (c - b); let pac := getPairRow la (c - a)
      sos105D (getDList shTbl a) (getDList shTbl b) (getDList shTbl c) wK bK (getDList u1Bks a)
        la lb lc (S * S) H (R * (H * H)) a b c pab.1 pab.2 pbc.1 pbc.2 pac.1 pac.2 d = true := by
    intro a ha b hab hb c hbc hc d hcd hd
    have ha_ok :
        forceList (getDList u1Bks a) (fun bkA => forceList (getDList shTbl a) fun shA => forceList (getDList L a) fun la =>
          allRangeBool (Nat.sub 15 a) a fun b =>
            forceList (getDList shTbl b) fun shB => forceList (getDList L b) fun lb =>
            match getPairRow la (Nat.sub b a) with
            | (sab, lab) =>
              allRangeBool (Nat.sub 15 b) b fun c =>
                forceList (getDList shTbl c) fun shC => forceList (getDList L c) fun lc =>
                match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
                | (sbc, lbc), (sac, lac) =>
                  allRangeBool (Nat.sub 15 c) c fun d =>
                    sos105D shA shB shC wK bK bkA la lb lc (S * S) H (R * (H * H)) a b c sab lab sbc lbc sac lac d) = true := by
      by_cases hlt2 : a < 2
      . exact (allRangeBool_iff 2 0 _).mp h0 a (Nat.zero_le _) hlt2
      . by_cases hlt5 : a < 5
        . exact (allRangeBool_iff 3 2 _).mp h1 a (by omega) hlt5
        . exact (allRangeBool_iff 10 5 _).mp h2 a (by omega) (by omega)
    simp only [forceList_eq, Nat.sub_eq] at ha_ok
    have hb_ok := (allRangeBool_iff (15 - a) a _).mp ha_ok b hab (by omega)
    have hc_ok := (allRangeBool_iff (15 - b) b _).mp hb_ok c hbc (by omega)
    exact (allRangeBool_iff (15 - c) c _).mp hc_ok d hcd (by omega)
  have hterm_le :
      10000 * (∑ t ∈ quadsSet15,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) ≤
      ((S * S : Nat) : ℝ) *
        (10000 * P4 ψ +
         (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
           (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
         (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
           (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
         784 * (∑ i ∈ Finset.range 15, p i) ^ 4) := by
    rw [Finset.sum_add_distrib, ← add_assoc, sos105_Diag_reg pts hvalid hlen bK ψ hsupp,
      sos105_Ak2_reg pts hvalid hlen wK ψ hsupp, pow4_sum_eq_quadsSet15 p,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, hd15⟩
    have hd_chk := hall_d a (by omega) b hab (by omega) c hbc (by omega) d hcd hd15
    have hint := sos105D_spec shTbl wK bK u1Bks L (S * S) H R a b c d hab hbc hcd hd15 hL_ok hd_chk
    have hreal : ((_ : Int) : ℝ) <= ((_ : Int) : ℝ) := Int.cast_le.mpr hint
    have hp4_nn : 0 <= p a * p b * p c * p d := by dsimp only [p]; positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hp4_nn
    dsimp only [shTbl, u1Bks, pos] at hmul ⊢
    simp only [Nat.add_eq] at hmul ⊢
    push_cast at hmul ⊢; linarith
  have hS2_pos : (0 : ℝ) < ((S * S : Nat) : ℝ) := by positivity
  have h10Q_nn : 0 <= 10000 * (∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) := by linarith
  have hG_nn : 0 <= 10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 15, p i) ^ 4 :=
    nonneg_of_mul_nonneg_right (le_trans h10Q_nn hterm_le) hS2_pos
  linarith

namespace PuritySupport1FFE7Proof

-- 各点は 5 * 行 + 列 で表し、辞書順に並べる。
private def points : List Nat := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
private def zeroWeights : List Nat := List.replicate 12 0
private def wK : List Nat := List.replicate 12 40000
private def bK : List Nat := List.replicate 12 20000
private def shifts : List (List Nat) := [
  [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 7, 11],
  [0, 11, 0, 6, 2, 3, 4, 5, 11, 7, 8, 9, 10, 8, 7],
  [1, 0, 11, 5, 6, 2, 3, 4, 10, 11, 7, 8, 9, 9, 8],
  [2, 6, 5, 11, 0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8],
  [3, 2, 6, 0, 11, 0, 1, 1, 6, 2, 3, 4, 5, 11, 7],
  [4, 3, 2, 1, 0, 11, 0, 1, 5, 6, 2, 3, 4, 10, 11],
  [5, 4, 3, 1, 1, 0, 11, 0, 4, 5, 6, 2, 3, 9, 10],
  [6, 5, 4, 0, 1, 1, 0, 11, 3, 4, 5, 6, 2, 8, 9],
  [7, 11, 10, 2, 6, 5, 4, 3, 11, 0, 1, 1, 0, 2, 3],
  [8, 7, 11, 3, 2, 6, 5, 4, 0, 11, 0, 1, 1, 6, 2],
  [9, 8, 7, 4, 3, 2, 6, 5, 1, 0, 11, 0, 1, 5, 6],
  [10, 9, 8, 5, 4, 3, 2, 6, 1, 1, 0, 11, 0, 4, 5],
  [11, 10, 9, 6, 5, 4, 3, 2, 0, 1, 1, 0, 11, 3, 4],
  [7, 8, 9, 7, 11, 10, 9, 8, 2, 6, 5, 4, 3, 11, 0],
  [11, 7, 8, 8, 7, 11, 10, 9, 3, 2, 6, 5, 4, 0, 11]
]
private def hits : List (List (Nat × Nat × Nat × Nat)) := [
  [(2, 8, 10, 20000), (2, 9, 11, 20000), (2, 10, 12, 20000), (2, 8, 11, 20000), (2, 9, 12, 20000), (2, 8, 10, 20000), (2, 9, 12, 20000), (2, 8, 11, 20000), (2, 10, 12, 20000), (2, 9, 11, 20000), (3, 9, 14, 20000), (3, 9, 14, 20000), (4, 8, 14, 20000), (4, 8, 14, 20000), (5, 12, 14, 20000), (5, 12, 14, 20000), (6, 11, 14, 20000), (6, 11, 14, 20000), (7, 10, 14, 20000), (7, 10, 14, 20000), (2, 8, 10, 20000), (2, 8, 10, 20000), (4, 8, 14, 20000), (2, 10, 13, 20000), (2, 10, 13, 20000), (4, 8, 14, 20000), (2, 9, 11, 20000), (2, 9, 11, 20000), (3, 9, 14, 20000), (2, 9, 14, 20000), (2, 9, 14, 20000), (3, 9, 14, 20000), (2, 10, 12, 20000), (2, 10, 12, 20000), (7, 10, 14, 20000), (2, 10, 13, 20000), (2, 10, 13, 20000), (7, 10, 14, 20000), (2, 8, 11, 20000), (2, 8, 11, 20000), (6, 11, 14, 20000), (6, 11, 14, 20000), (2, 9, 12, 20000), (2, 9, 12, 20000), (5, 12, 14, 20000), (2, 9, 14, 20000), (2, 9, 14, 20000), (5, 12, 14, 20000)],
  [],
  [(5, 8, 13, 20000), (5, 8, 13, 20000), (6, 12, 13, 20000), (6, 12, 13, 20000), (7, 11, 13, 20000), (7, 11, 13, 20000), (3, 10, 13, 20000), (3, 10, 13, 20000), (4, 9, 13, 20000), (4, 9, 13, 20000), (3, 10, 13, 20000), (3, 10, 13, 20000), (7, 11, 13, 20000), (7, 11, 13, 20000), (6, 12, 13, 20000), (6, 12, 13, 20000), (5, 8, 13, 20000), (5, 8, 13, 20000), (4, 9, 13, 20000), (4, 9, 13, 20000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

-- 各 (i, j) に平方和の係数列と、その列の合計を持たせる。
private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (47454797, [1409863, 1253381, 1271455, 1192924, 1614640, 1482945, 1307972, 1298192, 1348154, 1334820, 1278214, 1336498, 1414258, 1004117, 1304700, 1534172, 1245656, 1520324, 1187269, 1605101, 1288960, 1239177, 1032426, 1308604, 1140291, 1574960, 1188642, 1812436, 1133642, 1263311, 1164138, 1317681, 1172449, 1220488, 1286429, 1366508]),
  (43166228, [115893, 867923, 1298425, 1045329, 1386711, 1442237, 1094072, 1470477, 1385111, 1201193, 2056964, 867326, 1407436, 977647, 800253, 1281759, 874714, 1246999, 1559349, 1582503, 1173310, 1623465, 1510079, 901545, 1031138, 1063620, 1454400, 973139, 1450785, 416718, 1089788, 1207789, 1326661, 1344679, 1390539, 1246252]),
  (48122002, [895793, 634190, 1525491, 2017505, 465680, 1329385, 1308736, 468175, 1360116, 1250506, 1181255, 1299676, 1727337, 1105980, 1675112, 1439839, 1574783, 1170350, 1305091, 1563261, 1648214, 1138462, 903810, 1889065, 645733, 1190102, 1623025, 1220707, 1361970, 1376097, 1980187, 1377363, 1702061, 1569674, 1201242, 1996029]),
  (48767626, [1210132, 840026, 1798767, 1439521, 1878566, 1087261, 1732417, 1003631, 1409974, 1108164, 1787918, 2098320, 1102912, 1005065, 802910, 1049950, 1384517, 1048824, 1605306, 776401, 1103306, 1381593, 1199820, 1552255, 2214839, 1185655, 1696110, 1521529, 1321212, 1594513, 1606692, 873573, 1123718, 1038870, 1585213, 1598146]),
  (47185923, [1341383, 1110181, 1070596, 1582810, 1071543, 1368536, 2059515, 1882991, 870953, 1358882, 940513, 994213, 659473, 1535724, 1524269, 1382827, 1061816, 1754467, 1862941, 1497262, 975649, 1053329, 1141460, 1275896, 1895331, 1702018, 920594, 1171652, 1797111, 815581, 1644357, 698951, 1261683, 1662478, 842732, 1396206]),
  (47975932, [1159953, 1091942, 939050, 1054107, 1287376, 1382236, 1394304, 1042801, 967340, 1467736, 476341, 1280254, 1587775, 1385822, 1138121, 1157634, 1036255, 1612172, 1653058, 1186270, 1437347, 1040446, 2272966, 1358273, 1181741, 1878229, 1552274, 1376473, 1608101, 1972338, 1046619, 1207888, 1910251, 1142937, 2027212, 662290]),
  (45193665, [1212734, 1243086, 1294958, 1914335, 1509164, 1262526, 1042650, 1353315, 624973, 1091582, 1065487, 1665343, 1077017, 1248526, 1300029, 956107, 2096814, 1157172, 1042543, 1587976, 1301575, 1504517, 1013288, 461964, 1143834, 1528187, 1254902, 863053, 1655653, 1683968, 1418186, 1985728, 630490, 1039065, 1234167, 728751]),
  (50935289, [1415366, 1939569, 1444944, 1566857, 1144067, 1146295, 1630364, 1867659, 1632756, 1520452, 1547211, 1910972, 1366921, 913468, 2130014, 1147464, 1244371, 1170324, 1150653, 1435518, 2049398, 2031697, 1417181, 1550291, 1481027, 1347712, 1300263, 908414, 1395585, 958407, 783406, 1229202, 1711980, 714993, 1436686, 1293802]),
  (47372027, [1885434, 1579037, 787751, 1617416, 1057395, 1433355, 932583, 1852368, 1553232, 431740, 1440594, 1456273, 869649, 1245213, 950456, 1571699, 1533184, 1407897, 1125701, 684671, 1127080, 956426, 2008942, 1624248, 892385, 1190384, 1256539, 1450755, 1309726, 1153848, 1260480, 1343417, 989969, 1807333, 1819803, 1765044]),
  (43429456, [1359505, 1189606, 1886342, 1243296, 1143366, 970480, 1804122, 1434754, 1415459, 377977, 1083579, 640329, 1571770, 1453364, 1485212, 1336527, 598799, 1208348, 598551, 1070766, 924123, 1575988, 1191061, 1026504, 1273876, 764113, 698519, 1343687, 1249957, 2030325, 879923, 1244661, 1417988, 1396421, 1300225, 1239933]),
  (45457411, [1113548, 1399390, 1415357, 671540, 1209613, 1549160, 1250290, 1338226, 1102317, 1698883, 1486200, 1289800, 1155399, 1180300, 2046650, 576268, 1758148, 247846, 1237835, 1310023, 944579, 718079, 1581618, 1194687, 1510121, 964649, 969906, 1871019, 1186302, 1201425, 919179, 1632071, 1550885, 1893518, 1026430, 1256150]),
  (46698394, [1567882, 1909600, 2057843, 1023767, 1257846, 839175, 1287709, 1222615, 1389720, 1793962, 1390859, 1451243, 963361, 1496291, 974198, 1621584, 1350877, 1683689, 1045451, 1433557, 1322757, 474778, 932473, 1284304, 1095279, 701647, 1785035, 1093407, 1091979, 941158, 1595901, 1400854, 1539964, 1551210, 1623459, 502960]),
  (45950448, [1880181, 1461452, 1147746, 1384868, 1401871, 1686465, 775023, 888557, 1478768, 1420503, 1601439, 909641, 1728471, 1630349, 908880, 1432248, 1498595, 1673075, 1292631, 1142569, 1155149, 695780, 1294926, 1462219, 2019633, 1364483, 1157481, 478313, 1304562, 1302984, 620141, 1346285, 1441504, 806025, 586004, 1571627]),
  (47635447, [1850959, 1677795, 1024740, 1590686, 1207628, 1709716, 429374, 1663608, 1496808, 832726, 1260679, 1243027, 829647, 1326587, 1064425, 1374643, 1544054, 1369155, 1170018, 642262, 1429209, 1494460, 1969329, 1429437, 815807, 1015338, 1251845, 1692956, 1454706, 1061076, 1479539, 1045504, 962377, 1830494, 1625479, 1769354]),
  (47364628, [1857269, 1689057, 955852, 1054603, 1676469, 1544203, 871419, 560395, 1842845, 1549684, 1082772, 1081174, 1914407, 2113769, 1050288, 1580986, 1644615, 1302008, 1369704, 1306198, 876613, 1214776, 1121299, 1039691, 1848523, 1250932, 1008635, 570290, 1453022, 1046195, 974417, 1362427, 1597932, 951833, 1066300, 1934026])
]
private def row1 : MatrixRow := [
  (47202573, [1377641, 1285170, 1436283, 1368187, 1616444, 1307955, 1196250, 1143162, 1258665, 1441977, 1116050, 1216041, 1242411, 1151828, 1207179, 1551006, 1282839, 1235198, 1144790, 1639483, 1346150, 1408091, 1122152, 1515556, 1349348, 1501859, 1252522, 1722844, 1009793, 1037548, 1161523, 1444025, 1159029, 1345286, 1267682, 1340606]),
  (42879035, [222344, 754038, 1301236, 914634, 1347777, 1328474, 624128, 1457126, 1417084, 1187461, 2017378, 974529, 1108853, 1278018, 831675, 1009013, 849334, 1155330, 1135301, 1433455, 1376026, 1585182, 1351866, 1145689, 903541, 1829071, 1541103, 673367, 1393446, 725414, 1158058, 1304447, 1387132, 1639528, 1369829, 1148148]),
  (49586498, [1473916, 2064785, 1449062, 1457609, 920988, 1101722, 1588813, 1703087, 1187794, 1539812, 1473883, 1930091, 1299840, 974385, 1810973, 1058917, 1241807, 1237552, 1204655, 1335682, 1743447, 2073297, 1285683, 1983415, 1336334, 1391060, 1170060, 748112, 1397113, 949404, 801115, 1172812, 1818019, 856884, 1502634, 1301736]),
  (47261038, [1328042, 1006910, 1842150, 1301223, 1731076, 924010, 1310149, 930360, 1302592, 979139, 1493643, 2024575, 1264246, 869301, 670135, 877888, 1318560, 990772, 1663170, 863143, 1272679, 1319757, 1123985, 1576897, 2269894, 1176343, 1570051, 1389661, 1592287, 1597439, 1621647, 743704, 1234788, 1232413, 1434739, 1413670]),
  (47434682, [1382518, 1064666, 1002589, 1519928, 1006624, 1381097, 1943583, 1843380, 1234991, 1232458, 913600, 1265900, 828898, 1562083, 1649298, 1289469, 906357, 1660548, 1753069, 1842702, 1204344, 887604, 1078751, 990459, 1893736, 1604383, 1101947, 1392649, 2001230, 785377, 1447142, 832226, 1113113, 1689822, 884225, 1243916]),
  (48516214, [1228523, 708502, 894240, 1124034, 1782810, 1260945, 1664152, 1092935, 987731, 1481103, 716340, 1375499, 1422070, 1470281, 1367207, 1231903, 1068073, 1688116, 1331033, 1388985, 1667617, 877431, 2310886, 1378919, 1153305, 1545186, 1691232, 1390202, 1462987, 1792238, 834858, 1296485, 1805490, 1107128, 1970017, 947751]),
  (46332783, [1416810, 970391, 1170553, 1977685, 1538170, 1217945, 1360632, 1410859, 449311, 1099569, 1301798, 1620179, 1260630, 1313259, 1230781, 930159, 2128854, 1297392, 1184548, 1678613, 1158773, 1666159, 1025965, 751849, 1169455, 1129150, 1097217, 758193, 1484960, 1576237, 1402668, 2071430, 916023, 1261240, 1398822, 906504]),
  (46987412, [1798713, 1621854, 1467081, 1017148, 1319960, 1997031, 1175264, 627116, 1406621, 1104813, 1357097, 1113285, 1958955, 1369964, 1143275, 1528164, 1333060, 1915936, 1391676, 1118268, 1156572, 889232, 1366205, 943878, 1889045, 1325938, 981137, 652475, 1486584, 1075041, 804563, 1841136, 1409293, 933757, 964466, 1502809]),
  (48383299, [1623530, 1522554, 1115701, 1762344, 894282, 2043939, 644136, 1914580, 1202264, 755546, 1264372, 1385630, 1224891, 1342270, 1087586, 1469751, 1505329, 1388527, 1000072, 857041, 1274828, 1147000, 1997546, 1541180, 1290807, 773972, 1381070, 1777505, 1521075, 936561, 1480311, 1333615, 952896, 1526546, 1890438, 1553604]),
  (44561561, [1056639, 1192060, 2013361, 1469844, 1169629, 1015288, 1336600, 1488008, 1495085, 759987, 1019162, 821183, 1253143, 1882917, 1703015, 1576692, 719883, 1216130, 479123, 1075208, 912614, 1509381, 939676, 1268651, 1544136, 815234, 1042101, 1186383, 1126538, 1998796, 915527, 1017636, 1349949, 1363850, 1634745, 1193387]),
  (44998946, [1432049, 941420, 1348966, 695415, 1376058, 1520079, 730364, 1588357, 1213144, 1920259, 1534924, 1340235, 1149660, 1214699, 2026568, 988376, 1665018, 446678, 1459762, 1120997, 1366786, 718551, 1291408, 1352908, 1409272, 976148, 694812, 1332933, 1086010, 1651892, 1002883, 1139711, 1469712, 1697819, 853220, 1241853]),
  (48308425, [1575895, 1968509, 1838059, 1269725, 1156849, 898090, 1503775, 1683265, 1774529, 1615785, 1491875, 1577824, 1076549, 1275274, 666413, 1688911, 1271811, 1392251, 1580997, 1409997, 1394676, 481918, 1233785, 913350, 862123, 1092238, 1397121, 1316858, 1108395, 1417221, 1611661, 1685159, 1744343, 1425072, 1324708, 583414]),
  (44434110, [1154619, 1228579, 1697976, 1239177, 1146665, 940152, 1617125, 1442762, 1450055, 706774, 1305071, 703215, 1229035, 1745026, 1458110, 1892729, 1006188, 1040244, 471155, 980210, 780461, 1789449, 981695, 1136792, 1279349, 1036655, 901302, 1440043, 1339694, 2105562, 909915, 1091032, 1500558, 1180175, 1380084, 1126477]),
  (46992933, [1818414, 1647220, 777993, 1569043, 1174368, 1858209, 682320, 1984316, 1385107, 602922, 1256551, 1434662, 1197613, 1214377, 925129, 1543470, 1668654, 1421290, 1073159, 572437, 1250419, 1230123, 1689139, 1533180, 794956, 1156391, 1392763, 1619064, 1253055, 1073873, 1341097, 937694, 941261, 1694541, 1613452, 1664671])
]
private def row2 : MatrixRow := [
  (46709491, [1337374, 1488084, 1509209, 1193959, 1456129, 1194166, 1250730, 1196939, 1423978, 1355158, 873501, 1076055, 1115406, 1154937, 1148209, 1474502, 1298827, 1264512, 1064833, 1347321, 1553172, 1453847, 1381269, 1493367, 1408677, 1532675, 1215425, 1408984, 1116603, 1214787, 1409641, 1497566, 1070407, 1415897, 1017654, 1295691]),
  (46456605, [1300525, 1162098, 1086533, 2138065, 1707533, 1109558, 1194609, 1518074, 615956, 1216315, 1175418, 1490962, 1337010, 1428127, 1125268, 849427, 1991710, 1225346, 1449416, 1739123, 1276746, 1663646, 1132658, 948898, 1115798, 973045, 1077033, 758964, 1595399, 1773450, 1283175, 2046869, 582459, 1253080, 1134992, 979320]),
  (51188275, [1470933, 2070630, 1375656, 1484188, 1023315, 1424715, 1626959, 1888041, 1603736, 1507787, 1475915, 2059697, 1226420, 837875, 1863945, 1183108, 1101505, 1226706, 1301756, 1482160, 1722528, 2030014, 1311111, 1707636, 1278311, 1557158, 1261005, 853066, 1450522, 1154543, 790775, 1379925, 1733078, 740166, 1638672, 1344718]),
  (46825755, [1533456, 649971, 1852862, 1229373, 1782127, 1141179, 1303531, 1006953, 1667958, 968578, 1467403, 2112161, 1271794, 972770, 880254, 921941, 1290343, 803820, 1419256, 973266, 1254528, 1230025, 1129417, 1305978, 2163798, 1301810, 1688660, 1462417, 1437205, 1469378, 1651321, 733051, 949212, 855685, 1524475, 1419799]),
  (47010038, [1472292, 891639, 931301, 1333375, 870771, 1145402, 1810236, 1983744, 1102041, 1409846, 1050903, 1465192, 911780, 2005589, 1717025, 1365959, 912150, 1684365, 1331310, 1470193, 1193155, 986352, 911325, 1050268, 1880211, 1768883, 1337558, 1332626, 1797368, 833482, 1492618, 781778, 1145065, 1744301, 608809, 1281126]),
  (47754989, [1127813, 810024, 930594, 1034191, 1640781, 1255615, 1428155, 1070488, 960510, 1535763, 593485, 1381266, 1373790, 1916604, 1192156, 837708, 1154026, 1820868, 1399657, 1369590, 1641340, 1219556, 2246456, 1643359, 1031489, 1393723, 1643991, 1544685, 1248385, 1909158, 905900, 1092529, 1830362, 1126766, 1640470, 803736]),
  (46690311, [1725094, 1796046, 1681820, 1290313, 1336783, 956095, 1347555, 1363560, 1139917, 1693986, 1678505, 1341132, 1017911, 1331285, 833818, 1472873, 1407707, 1306118, 1114990, 1612570, 1399328, 534069, 997951, 1079923, 1087268, 572229, 1656166, 1594771, 1235130, 774672, 1700032, 1500932, 2083989, 1227335, 1438991, 359447]),
  (47830942, [1634235, 1696492, 1222468, 1265483, 1380161, 1689555, 969020, 460477, 1601153, 1505076, 1625829, 1030773, 1635033, 1719559, 1137584, 1501826, 1687963, 2105598, 1245223, 1317742, 970599, 853153, 1121870, 1318878, 2093792, 1283889, 1276704, 562697, 1368964, 1110018, 449441, 1540842, 1410461, 1207120, 1235159, 1596105]),
  (46913379, [1824104, 1389613, 717484, 1705072, 1179966, 1698149, 472375, 1829840, 1269749, 895029, 1498621, 1419293, 869052, 1146777, 1036215, 1684145, 1647007, 1594171, 1044728, 471122, 1273449, 1126277, 1898593, 1650627, 990825, 924053, 1017012, 1583452, 1390202, 1181036, 1407654, 1037759, 1065195, 1503932, 1646557, 1824244]),
  (44872102, [1291004, 1382789, 1500021, 1364961, 1074287, 649798, 1788316, 1544794, 1609444, 438422, 1548337, 759295, 1164932, 1528127, 1320472, 1736935, 814492, 1010787, 831896, 1171162, 783367, 1460265, 1188503, 1063225, 1197378, 1152058, 889873, 1332792, 1179546, 2325201, 755803, 1255516, 1495541, 1456768, 1487579, 1318416]),
  (43782644, [1225859, 1113104, 1465727, 509683, 1400651, 1691083, 1485205, 1227031, 1200028, 1602926, 1189170, 1377842, 1405891, 749965, 2103429, 829046, 1620830, 534082, 1338204, 1177417, 895741, 730948, 1465249, 1052498, 1207420, 805010, 642542, 1649272, 1258485, 1156789, 802844, 1539559, 1312264, 1754933, 1006898, 1255019]),
  (43482530, [998711, 1493129, 1081901, 392256, 1043817, 1870114, 1368672, 1310576, 855949, 1481300, 1414935, 1214867, 1163473, 1059637, 2059170, 1015851, 1836437, 266473, 1661232, 1065479, 1325364, 679456, 1344192, 1242647, 1531082, 1028647, 987590, 1479155, 711125, 1515453, 933203, 1271550, 1009139, 1593314, 1091058, 1085576]),
  (43653303, [1256649, 1321629, 1825525, 1283276, 966472, 1116069, 1746027, 1296890, 1289322, 443222, 1365118, 453638, 1389610, 1551909, 1361335, 1538744, 835038, 1413017, 871272, 1318778, 1065257, 1781159, 1021473, 808862, 1179170, 752239, 883589, 1582416, 1054743, 1957860, 731757, 961872, 1375461, 1142809, 1482866, 1228230])
]
private def row3 : MatrixRow := [
  (46909885, [1372359, 1356337, 1241499, 1199556, 1481822, 1084274, 1140504, 1435205, 1257199, 1393122, 1081153, 1176905, 1330076, 975113, 1164525, 1523069, 1210417, 1388226, 1268509, 1453991, 1329148, 1376710, 1128168, 1495377, 1438893, 1576221, 1169639, 1661023, 909131, 1294946, 1313885, 1563254, 1187823, 1318829, 1197400, 1415577]),
  (42194160, [171131, 1156269, 1188981, 685021, 1523460, 1331597, 902501, 1635635, 1273429, 977758, 1694034, 1059671, 1337913, 1057922, 905578, 1171533, 677601, 1378818, 1337087, 1273567, 998383, 1455734, 1520092, 981259, 1054802, 1318080, 1305634, 589677, 1313531, 689132, 1512824, 1461651, 1442830, 1198492, 1247697, 1364836]),
  (49386148, [827476, 1030571, 1363214, 1567404, 761414, 1465532, 1203261, 928434, 1404807, 969338, 1154442, 1210274, 1507880, 1178212, 1797166, 1432031, 1709844, 1407237, 1269122, 1531609, 1597215, 979577, 967400, 1693526, 983503, 1063492, 1841868, 1499636, 1596990, 1538293, 2009513, 1699602, 1946713, 1215523, 1082032, 1951997]),
  (48524926, [818320, 953755, 1549572, 1606071, 714374, 1244829, 1167716, 922886, 1590000, 965824, 939671, 1247253, 1474949, 1234369, 1922126, 1496218, 1782417, 1575702, 1278767, 1529893, 1468155, 1014915, 952790, 1654714, 1022957, 957933, 1834587, 1181433, 1236532, 1537838, 1920211, 1523406, 1835751, 1326215, 1094413, 1948364]),
  (42737581, [186694, 969938, 973362, 779833, 1529715, 1286851, 608161, 1777077, 1314029, 1202971, 1888982, 1172925, 1336368, 1267504, 954535, 1202282, 757577, 1190992, 1335421, 1426438, 1060838, 1484589, 1474498, 1228323, 1146068, 1151193, 1327515, 558963, 1124158, 881818, 1471668, 1259856, 1482546, 1353928, 1216328, 1353637]),
  (46578556, [1260406, 939040, 1586121, 995211, 1369750, 1064878, 1585657, 801295, 1467949, 1132909, 1540990, 1936197, 1119764, 994308, 854737, 1043988, 1304418, 1200844, 1544049, 835127, 1194990, 1557037, 1328631, 1368068, 2282604, 838624, 1550564, 1585728, 1351453, 1485370, 1842893, 981687, 799903, 787740, 1640889, 1404737]),
  (48172148, [1423748, 1256613, 716988, 1277118, 1012693, 1365607, 1936639, 1791004, 1171842, 1603947, 902038, 1269034, 1059215, 2036947, 1473245, 1460336, 1092489, 1446588, 1672542, 1723962, 883267, 1371027, 1003237, 1041159, 1786569, 1446128, 975133, 1358638, 1759303, 931919, 1818357, 625911, 1221152, 1585184, 1047234, 1625335]),
  (46222775, [1122536, 1294875, 651450, 818688, 1440121, 1414886, 1577367, 986627, 877537, 1375728, 638115, 1224978, 1412368, 1562737, 1265648, 1035830, 1296193, 1578076, 1639990, 1234965, 1501528, 1064604, 1925055, 1516412, 981367, 1582028, 1777507, 1297794, 892378, 1974638, 1006465, 778487, 1531106, 1203668, 1910519, 830504]),
  (44826513, [1526464, 1409698, 1026227, 1952495, 1711269, 970871, 1218941, 1308165, 597255, 1295299, 1203513, 1254199, 1411974, 1208310, 1304002, 602173, 1754716, 1294147, 1163546, 1628668, 1360132, 1434817, 997617, 508179, 1028029, 1075155, 1205334, 695859, 1344428, 1730187, 1583301, 1695703, 591335, 1175206, 1332166, 1227133]),
  (49479052, [1727922, 1816785, 1020297, 1270955, 915894, 1189936, 1593768, 1730241, 1684281, 1443079, 1582305, 1665862, 1458977, 876828, 2044744, 912188, 1216535, 1188995, 1075410, 1156870, 1701611, 2127931, 1169568, 1698695, 1356616, 1534819, 1366308, 936899, 1545099, 969853, 1040617, 1443491, 1676924, 766649, 1557832, 1014268]),
  (45936883, [1793986, 1460094, 1066884, 1507165, 1080979, 1570139, 593647, 1785486, 1255158, 950904, 1304629, 1392207, 1139530, 1353578, 1169545, 1396878, 1596618, 1542159, 1007514, 325687, 1168512, 1184754, 1670012, 1393338, 619109, 1169520, 1315197, 1716538, 1486832, 906217, 1331776, 967488, 748277, 1478205, 1689356, 1798965]),
  (44382797, [1301332, 1308305, 1581038, 1358872, 1194815, 1300843, 1631244, 1224996, 1379587, 661451, 1475010, 603140, 1591069, 1718191, 1399756, 1376945, 496663, 1139101, 808534, 906964, 1009420, 1826170, 779070, 1215337, 1123456, 901995, 931495, 1675130, 1322061, 2109210, 970069, 1158025, 1374472, 1354639, 1172789, 1001603])
]
private def row4 : MatrixRow := [
  (46970208, [1438793, 1397672, 1275169, 1175221, 1423219, 1196546, 1022423, 1336784, 1218521, 1379940, 1009236, 1124722, 1419906, 1048324, 1170881, 1429645, 1185458, 1290218, 1169282, 1582670, 1307084, 1431631, 1196627, 1527974, 1483517, 1559489, 1245657, 1694176, 1035485, 1176138, 1392042, 1535156, 1191219, 1336770, 1216707, 1345906]),
  (41637949, [0, 985065, 1105323, 869379, 1459264, 1335419, 722339, 1632469, 1577837, 1151830, 1546818, 1126296, 1161225, 1232647, 891409, 1108513, 837032, 1294163, 1224101, 1488480, 1054547, 1402986, 1307575, 1193950, 1153078, 1204474, 1465785, 543263, 1079273, 713506, 1287609, 1317955, 1323905, 1285131, 1336792, 1218511]),
  (49022543, [981615, 958732, 1385860, 1526945, 902415, 1350672, 1021607, 1029190, 1584943, 1125847, 1201517, 1125357, 1427867, 1099442, 1899348, 1587180, 1720207, 1399366, 1536359, 1553684, 1557787, 922388, 1027978, 1807305, 860147, 1010997, 1679866, 1174456, 1463455, 1829144, 1964835, 1433997, 1784097, 1199232, 866162, 2022544]),
  (48898816, [845774, 1220290, 1314750, 1572238, 794872, 1164386, 1310576, 1135040, 1643142, 876945, 1172640, 1102387, 1509912, 1119419, 1652191, 1461470, 1782465, 1473183, 1545649, 1399898, 1460798, 852666, 971182, 1748962, 846082, 1163189, 1739219, 1317637, 1403769, 1846055, 1933460, 1588621, 1848417, 1193835, 868931, 2018766]),
  (49240145, [1525022, 2164598, 1140692, 1341726, 1107233, 1171909, 1487033, 1630116, 1575103, 1559094, 1165592, 1762374, 1390889, 1289082, 1869694, 1220047, 1336212, 882930, 1308607, 1482542, 1405097, 2168891, 1241793, 1582384, 1275766, 1239480, 1224913, 845437, 1483740, 873065, 965694, 1065892, 1734427, 473947, 1697514, 1551610]),
  (45587700, [1381647, 1185454, 1477720, 1063966, 1577267, 1374302, 1504306, 862704, 1232113, 823976, 1444058, 1878135, 1251008, 916265, 833269, 919895, 1332106, 748216, 1720404, 872416, 1103223, 1312433, 927554, 1596009, 2092494, 1170574, 1813427, 1328066, 1174450, 1649672, 1609763, 549572, 876183, 1029883, 1543390, 1411780]),
  (46330709, [1643802, 1228575, 763205, 1605247, 1065711, 1139530, 1782252, 1705826, 1211632, 1601338, 1043008, 974474, 811877, 1429714, 1669408, 1019539, 691794, 1641714, 1683890, 1471253, 1119875, 943345, 965035, 816185, 1721444, 1615029, 1260163, 1204810, 1701880, 976961, 1759238, 647926, 1103657, 1709664, 1053690, 1548018]),
  (46742363, [1342663, 831091, 547811, 1095463, 1518465, 1313919, 1573137, 1051094, 1244953, 1582466, 756779, 1300370, 1693741, 1303270, 1369468, 988867, 1118698, 1689942, 1211039, 1037074, 1219243, 1106488, 1972462, 1552046, 982482, 1697429, 1577594, 1370507, 1423545, 1841526, 1208895, 1152465, 1729922, 1077988, 1777962, 481499]),
  (44682393, [1168717, 1271502, 851867, 1711428, 1170643, 1058715, 1243154, 1182944, 685452, 1314933, 1132397, 1639371, 1121570, 1422912, 1181459, 997576, 1951872, 1319385, 1177265, 1657059, 1353807, 1655600, 1260076, 701376, 1307192, 843801, 956492, 980457, 1430964, 1728474, 1563828, 2055929, 453661, 942365, 1241658, 946492]),
  (48016541, [1532794, 1805326, 1160020, 1370558, 1352823, 1800978, 1063306, 480201, 1643166, 1589292, 1690545, 869545, 1759471, 1880568, 1012105, 1306514, 1323021, 1905805, 1335039, 916664, 1369364, 1010160, 985619, 1203581, 1929541, 1374654, 1297712, 930020, 1506205, 1273208, 615048, 1683765, 1236847, 1146537, 1093450, 1563089]),
  (46707763, [1912919, 1459783, 951395, 1651060, 1073685, 1609496, 764512, 1456613, 1643048, 581269, 1405752, 1601086, 857938, 1526321, 1183833, 1395679, 1405099, 1483603, 1190156, 732696, 1085890, 1341326, 1971997, 1566604, 648753, 1041547, 1403829, 1679580, 1227881, 819346, 1355453, 1216662, 756603, 1646271, 1553487, 1506591])
]
private def row5 : MatrixRow := [
  (47020417, [1418080, 1349240, 1324300, 1266999, 1473291, 1128859, 1035755, 1360759, 1217764, 1433945, 1032084, 1161222, 1415210, 1111876, 1191633, 1576248, 1075747, 1217170, 1316938, 1543363, 1344968, 1407894, 1226080, 1540267, 1425608, 1554603, 1204688, 1577144, 941687, 1303588, 1396133, 1501968, 1148243, 1342298, 1101892, 1352873]),
  (42387125, [64124, 1109750, 1031020, 806425, 1494451, 1239712, 985014, 1842481, 1705462, 1091840, 1687123, 1084133, 1329890, 1083697, 636662, 1153682, 766117, 1201916, 1496672, 1268378, 1177850, 1285494, 1277780, 1084540, 913372, 1363742, 1376209, 687191, 1305398, 856365, 1321433, 1457460, 1363672, 1345493, 1209426, 1283151]),
  (48380710, [968944, 1037382, 1579998, 1373566, 766194, 1255275, 1201257, 869628, 1459476, 801561, 1153947, 1230387, 1483010, 1041892, 1982872, 1444311, 1603038, 1562224, 1517197, 1371360, 1519500, 865481, 1115326, 1517411, 825938, 1237865, 1762329, 1344114, 1601873, 1558048, 1886106, 1720755, 1774188, 1082766, 809067, 2056424]),
  (44245499, [1228431, 1541112, 918168, 1631557, 1326078, 1381134, 1223366, 1361005, 498365, 1014113, 1109565, 1385691, 1161798, 1380925, 1223260, 983921, 2031083, 927990, 1477416, 1582232, 1312624, 1332952, 823421, 913085, 1088290, 1269392, 1296696, 683346, 1296184, 1931954, 1396726, 1804128, 408631, 1089629, 1358659, 852572]),
  (48582428, [1561871, 2222015, 1276583, 1588119, 1207070, 1059291, 1447139, 1681108, 1592181, 1639406, 1342890, 1766484, 1222083, 901723, 1998009, 791236, 782310, 1212939, 1195683, 1162197, 1851211, 1777241, 1281098, 1582275, 1174858, 1374361, 1292317, 756900, 1382175, 1100153, 1047918, 1214631, 1447348, 659970, 1471963, 1517672]),
  (47002727, [1571491, 773217, 1468056, 1082631, 1648396, 1192022, 1541908, 974386, 1622327, 962081, 1668128, 2075964, 1488316, 892313, 887015, 774640, 1259834, 1012522, 1266523, 809789, 1021582, 1400615, 1039695, 1574427, 2099773, 1407777, 1610268, 1474433, 1414870, 1545283, 1895722, 919478, 1075779, 1055131, 1341313, 1155022]),
  (46497205, [1329569, 995768, 688621, 1253194, 741368, 1131984, 1969112, 1609794, 1312203, 1555560, 1101530, 1217177, 625535, 1593202, 1595073, 1434177, 990973, 1828815, 1566633, 1702914, 1213792, 1174506, 1290078, 1062194, 1959728, 1248321, 1143899, 1436634, 1785630, 915908, 1631534, 875907, 839867, 1483802, 886502, 1305701]),
  (48069751, [1283587, 1068280, 690798, 851594, 1734381, 1230388, 1348526, 1058323, 1252786, 1702711, 408859, 1264717, 1574427, 1866275, 1345052, 1477454, 1346629, 1317589, 1455413, 1212224, 1283617, 1260689, 2043968, 1217198, 1048819, 1518699, 1606301, 1265166, 1472561, 1876682, 1228937, 967250, 1852383, 958203, 1948438, 1030827]),
  (46239506, [1790655, 1785123, 1751576, 1320842, 1310694, 1089246, 1306848, 1149611, 1306526, 1616278, 1694824, 1329352, 882109, 1438850, 979049, 1545758, 1345862, 1397720, 1398165, 1496112, 1138603, 776363, 1111226, 1178224, 829891, 720927, 1603908, 1425631, 1027973, 806218, 1800724, 1327886, 1829708, 1166044, 1343974, 217006]),
  (45984913, [1590732, 1619480, 1077333, 1466486, 1429521, 1673166, 1138314, 490657, 1568415, 1450322, 1574733, 932626, 1687212, 1712213, 903365, 1424763, 1583694, 1610983, 1108087, 1103487, 1390009, 859748, 1386444, 1179565, 1975125, 1347553, 1004790, 744202, 1291662, 1004792, 649462, 1421349, 1374656, 891935, 716830, 1601202])
]
private def row6 : MatrixRow := [
  (47267035, [1429408, 1332866, 1430275, 1128437, 1374612, 1134826, 1143224, 1375862, 1194563, 1324748, 1118849, 1130572, 1402568, 994270, 1291890, 1482664, 1147926, 1372406, 1373081, 1493496, 1217240, 1418074, 1282341, 1398334, 1414394, 1649873, 1263580, 1722192, 1022826, 1178579, 1369118, 1643465, 1143291, 1244391, 1247344, 1375450]),
  (43795189, [58327, 1058799, 1005031, 809363, 1544746, 1503836, 939037, 1624192, 1393296, 1017448, 1867681, 1123660, 1412700, 1202364, 895103, 1137256, 740245, 1204012, 1068539, 1365261, 1307471, 1418873, 1431687, 1014878, 1298088, 1299807, 1394318, 835163, 1436829, 608377, 1556285, 1605431, 1561395, 1421449, 1354270, 1279972]),
  (47117522, [1311991, 1216816, 795397, 1074941, 1684416, 1091375, 1453062, 1023470, 1283449, 1659363, 630578, 1225056, 1502694, 1447875, 1366014, 759947, 835154, 1701422, 1386661, 1336236, 1578461, 795116, 2125036, 1137620, 889355, 1628536, 1615321, 1381112, 1428030, 1987151, 1181101, 1036270, 1497828, 1048555, 1891373, 1110740]),
  (45385528, [1462813, 1123003, 892023, 1791836, 1680483, 1155962, 1364174, 1386449, 895196, 1127334, 1275549, 1514873, 1491713, 1212944, 1364646, 874827, 2006191, 1377871, 1068056, 1455074, 1011250, 1505631, 929511, 883984, 964066, 1324105, 1104806, 839551, 1666990, 1623579, 1592097, 2032866, 583888, 1005167, 1110883, 686137]),
  (49164877, [1406335, 1957617, 1127105, 1282475, 834732, 1260137, 1930238, 1609747, 1517515, 1593032, 1465662, 1893623, 1255579, 1019055, 1840880, 1114166, 1036304, 1286874, 1080383, 1389708, 1859626, 2084855, 1555377, 1735272, 1395369, 991581, 1265176, 904674, 1219298, 1010259, 1031096, 1491761, 1339049, 641859, 1366949, 1371509]),
  (48214808, [1508470, 995007, 1581596, 927447, 1921462, 1068252, 1460350, 974834, 1480795, 1106592, 1292176, 2084504, 1548044, 1434642, 852669, 1224708, 1430284, 761092, 1572492, 952917, 994308, 1588564, 1121842, 1274991, 2058510, 1030370, 1594078, 1412087, 1474380, 1414997, 1854540, 807214, 1205929, 912294, 1572600, 1719771]),
  (45249330, [1479552, 1257925, 679435, 1124085, 890165, 1605976, 1925795, 1848880, 1033187, 1121589, 945427, 1091672, 688830, 1717043, 1605646, 1397023, 987130, 1320922, 1720606, 1445796, 1366507, 900544, 750266, 1041689, 1729199, 1714860, 1339827, 1226209, 1424913, 1071402, 1633636, 632251, 952138, 1487257, 855784, 1236164]),
  (44132375, [1110887, 1151241, 1264260, 760586, 1266202, 1399195, 1360032, 1091417, 1367616, 1797485, 1379793, 1402521, 1443402, 1018131, 2049124, 885848, 1834793, 527574, 1442196, 1046708, 1178690, 820486, 1578770, 975992, 1370734, 873655, 493804, 1585057, 894041, 1168094, 910527, 1314048, 1321615, 1826377, 1002714, 1218760]),
  (46589195, [1713761, 1775661, 1877718, 968755, 1161386, 1016326, 1467638, 1205481, 1241371, 1939994, 1717554, 1405346, 1009889, 1367396, 771256, 1956377, 1376481, 1328117, 1179150, 1463227, 1264999, 672320, 925402, 1190937, 743479, 943002, 1585579, 1172288, 1211504, 1123725, 1645263, 1252251, 1567557, 1321722, 1565656, 460627])
]
private def row7 : MatrixRow := [
  (47080086, [1349130, 1278837, 1351212, 1168162, 1418634, 1073274, 1156081, 1321557, 1203625, 1342907, 1104704, 1267428, 1352410, 1107135, 1309875, 1512820, 1239220, 1433919, 1145199, 1569979, 1254884, 1429003, 1157377, 1511113, 1479942, 1500593, 1238037, 1675419, 830319, 1144595, 1367556, 1535429, 1181433, 1402333, 1339270, 1326675]),
  (47327586, [1705391, 958922, 660844, 1242384, 927616, 1376415, 2043474, 1873851, 1417542, 1328195, 1145377, 1145651, 1317329, 1510856, 1730934, 1261453, 948544, 1654493, 1502981, 1424342, 958452, 1089356, 953680, 1114671, 1707780, 1701256, 1272733, 1310699, 1908542, 900515, 1860579, 904989, 1006804, 1648780, 842256, 969900]),
  (47147819, [1112495, 910657, 673850, 835975, 1254195, 1207760, 1686657, 916803, 1151671, 1668811, 766955, 1301500, 1257606, 1643533, 1323323, 1085082, 1156044, 1831242, 1336925, 1198387, 1516479, 1216148, 2318032, 1319664, 1220831, 1323945, 1718780, 1541751, 1253272, 1870324, 1164967, 1374456, 1515898, 921440, 1760804, 791557]),
  (46156888, [1477733, 1250919, 951933, 1728823, 1729447, 1077987, 1294261, 1286008, 683594, 1418778, 990200, 1440406, 1210483, 1655157, 1177714, 1122968, 2229455, 1066410, 1096259, 1558440, 930626, 1908709, 1031811, 712295, 1053057, 1079002, 1209167, 679980, 1447933, 1588080, 1588832, 1894491, 908637, 1129486, 1294154, 1253653]),
  (48473260, [1467049, 2229187, 1054207, 1101848, 998964, 1573830, 1784150, 1730178, 1204308, 1307997, 1427815, 1725430, 1179395, 1154980, 1856387, 1131835, 1256908, 922702, 1262548, 1344571, 1905972, 1932353, 1054650, 1811405, 1246015, 1337012, 1556245, 760191, 951178, 1131420, 882337, 1137057, 1416257, 723877, 1523872, 1389130]),
  (47061682, [1569303, 1139447, 1701291, 1172471, 1941779, 883063, 1375638, 945030, 1595265, 1070040, 1473536, 1924709, 1367731, 967056, 1053537, 696237, 997077, 988731, 1476059, 811573, 1444030, 1196221, 1170996, 1061350, 1967557, 1227636, 1751598, 1360506, 1344779, 1592038, 1804215, 788263, 828708, 1137700, 1521542, 1714970]),
  (45056351, [1265464, 1447498, 1620611, 1321105, 1089766, 944992, 1790150, 1297594, 1313093, 814809, 1723518, 651899, 1455937, 1612938, 1342415, 1732979, 758400, 1035033, 578633, 1243708, 957192, 1634209, 1227730, 1080739, 1115362, 1013417, 744242, 1480728, 1252517, 2251325, 1090925, 872094, 1341130, 1278156, 1394804, 1281239]),
  (44885247, [1149370, 1177047, 1494457, 841074, 1126130, 1408057, 1306391, 1447964, 1197696, 2046279, 1454259, 1211592, 1350018, 1190504, 2004535, 696403, 1838148, 508133, 1505598, 821886, 1035479, 807957, 1379591, 914900, 1139699, 1118442, 982807, 1840320, 1010898, 1185121, 777890, 1345790, 1217056, 1756565, 1088816, 1508375])
]
private def row8 : MatrixRow := [
  (46848363, [1400948, 1293801, 1349014, 1255738, 1392068, 1110409, 1265114, 1353959, 1240292, 1478724, 1178468, 1048667, 1460184, 1214655, 1187910, 1511075, 1341255, 1307491, 1308666, 1438010, 1255988, 1359777, 1208002, 1470696, 1292925, 1647362, 1337141, 1687978, 830354, 1118661, 1248423, 1423949, 1000333, 1141000, 1251520, 1437806]),
  (42766516, [239781, 967988, 1063276, 1098965, 1375789, 1447091, 884036, 1596973, 1480557, 1322131, 1904983, 984867, 1548724, 1427580, 724481, 1090627, 629017, 1038113, 1674856, 1196559, 1217610, 1556764, 1376748, 1021970, 843011, 1301249, 1453021, 674247, 1096468, 734154, 1424986, 1349471, 1290775, 1248481, 1205485, 1275682]),
  (47418888, [919357, 999419, 1465530, 1774184, 663243, 1317295, 1174141, 552258, 1707980, 939094, 1178157, 1334692, 1425760, 1276350, 1844085, 1377973, 1581489, 1343492, 1346774, 1607803, 1473616, 972481, 1094094, 1651999, 639951, 1223186, 1691461, 1307525, 1298278, 1462393, 1896577, 1384205, 1661848, 1169211, 761357, 1901630]),
  (47119459, [869598, 1054946, 1411330, 1749361, 525842, 1293827, 1286205, 493531, 1457410, 1215943, 989966, 1180280, 1541025, 1078944, 1717531, 1536926, 1661323, 1317793, 1270753, 1331003, 1524131, 1090314, 1060434, 1651412, 787582, 1110200, 1571701, 1186123, 1254874, 1479884, 2058027, 1315396, 1770172, 1374060, 941527, 1960085]),
  (42924136, [140461, 1096517, 1010681, 843690, 1261250, 1286998, 930115, 1494177, 1306079, 1403523, 2048186, 1131734, 1494916, 1350509, 777316, 1253353, 884783, 1190892, 1299650, 1301819, 1061428, 1596852, 1411123, 954163, 961656, 1426736, 1503030, 635457, 1077577, 745869, 1511566, 1152656, 1350933, 1386705, 1289572, 1352164]),
  (47487849, [1423886, 842547, 1867534, 1328443, 1669209, 1201658, 1517081, 780583, 1625839, 1060171, 1611079, 2133741, 1266958, 1075150, 701841, 895947, 1324771, 935773, 1635024, 732680, 1239854, 1461013, 1114536, 1327352, 2017926, 1372641, 1534719, 1580239, 1348732, 1530248, 1676238, 732811, 979714, 1070590, 1479952, 1391369]),
  (48010099, [1270418, 1085540, 955362, 1715606, 1071786, 1525640, 2056991, 1647145, 1045857, 1583231, 1120827, 1159750, 807574, 1711554, 1692786, 1599039, 994366, 1667493, 1818554, 1472243, 1083839, 1220419, 1190753, 1067555, 1779582, 1545671, 1124634, 1458593, 1836269, 756586, 1640656, 590276, 1047492, 1735091, 693360, 1237561])
]
private def row9 : MatrixRow := [
  (46888197, [1536773, 1231721, 1220580, 1402607, 1402191, 1106864, 1236805, 1220701, 1268681, 1333145, 1237881, 1085782, 1353948, 1124590, 1264111, 1493127, 1106963, 1226235, 1363806, 1524602, 1223736, 1359522, 1250681, 1440134, 1348974, 1601232, 1253267, 1658100, 817691, 1104198, 1331335, 1611069, 1187309, 1221196, 1342282, 1396358]),
  (42199261, [163247, 835256, 911257, 1058413, 1276024, 1254504, 910335, 1517395, 1411642, 1219177, 1921444, 1135972, 1457592, 1218352, 834448, 1284962, 755887, 1077368, 1250047, 1216341, 1174292, 1449971, 1445910, 924803, 1078257, 1353760, 1289801, 622210, 1143334, 623388, 1441349, 1368337, 1436423, 1361403, 1448988, 1327372]),
  (47873731, [870414, 890143, 1450295, 1596217, 674865, 1484278, 1402954, 735209, 1432052, 1218574, 1192579, 1205265, 1387535, 1122965, 1692779, 1622846, 1698096, 1175457, 1074491, 1468854, 1645987, 908686, 981095, 1719154, 599945, 1267476, 1564819, 1244976, 1476083, 1651490, 1967717, 1379150, 1673167, 1206216, 1066641, 2125261]),
  (47261147, [994454, 940253, 1416883, 1543941, 560752, 1170988, 1218272, 736501, 1457481, 1212275, 1118463, 1313004, 1667953, 1218836, 1604727, 1406660, 1663265, 1367871, 1410286, 1434264, 1672570, 1003785, 835394, 1712547, 554834, 1075155, 1722331, 1300134, 1380324, 1566920, 1788751, 1315777, 1698889, 1289540, 827063, 2060004]),
  (49685871, [1546851, 1943588, 1315073, 1553146, 992737, 1414519, 1785064, 1590899, 1508972, 1635335, 1520109, 1911167, 1409319, 788594, 1804867, 1223579, 1117953, 1151340, 1218682, 1367437, 1827868, 2197879, 1362978, 1692220, 1130868, 1374531, 1160698, 865299, 1388832, 923942, 760899, 1124513, 1629386, 750984, 1440732, 1255011]),
  (48586326, [1353300, 826138, 1877023, 1364439, 1741130, 1122740, 1654237, 713809, 1431421, 1108550, 1798925, 2060171, 1236390, 1030265, 699560, 1040588, 1384615, 913460, 1635456, 927613, 1265479, 1530000, 1176398, 1387579, 2008952, 1280522, 1624735, 1567103, 1440825, 1517602, 1657626, 737416, 1049731, 1207183, 1669672, 1545673])
]
private def row10 : MatrixRow := [
  (47059755, [1418441, 1260133, 1309376, 1210548, 1314104, 940505, 1092606, 1252501, 1140844, 1378936, 1277213, 1069237, 1411732, 1209621, 1271354, 1574061, 1200472, 1218555, 1344963, 1535162, 1373996, 1487669, 1249576, 1510483, 1401123, 1623886, 1158671, 1705861, 1049809, 1191666, 1354371, 1481920, 1081086, 1258087, 1325144, 1376043]),
  (41562701, [199208, 860932, 1211042, 763275, 1315003, 1267842, 975336, 1615021, 1296227, 1293701, 1729496, 965195, 1239300, 1252045, 776160, 1126368, 733167, 988177, 1502372, 1109588, 1229921, 1555952, 1270631, 967220, 724247, 1429995, 1404354, 678752, 1329446, 663391, 1313340, 1374897, 1307197, 1289199, 1371626, 1433078]),
  (47937314, [812673, 1121114, 1404802, 1637822, 724369, 1458214, 1232202, 606861, 1537120, 1132939, 1089365, 1292267, 1460662, 1186174, 1669548, 1421063, 1559592, 1353772, 1314949, 1334328, 1684632, 1050261, 792843, 1730926, 658281, 1195352, 1622726, 1439871, 1469057, 1612229, 1966486, 1490809, 1796853, 1351839, 810824, 1914489]),
  (45173324, [1379949, 1077617, 1063204, 2118316, 1539147, 1075950, 1401006, 1242778, 612259, 1259270, 1208404, 1399238, 1311009, 1213586, 1045384, 823146, 2054188, 1166761, 1245419, 1697279, 1305354, 1615441, 992816, 894416, 922818, 1117693, 1066542, 721868, 1557140, 1651016, 1272135, 1888617, 536737, 1421370, 1366123, 909328]),
  (49674366, [1508289, 1981355, 1447585, 1459023, 1101694, 1327318, 1674405, 1597075, 1478558, 1681266, 1468198, 1874937, 1312598, 852466, 1964927, 1142741, 1070845, 1113595, 1107402, 1331990, 1969687, 2194078, 1382909, 1720234, 1216330, 1440269, 1190262, 756556, 1450142, 971061, 829488, 1125292, 1523888, 808658, 1316285, 1282960])
]
private def row11 : MatrixRow := [
  (46387937, [1364294, 1402788, 1280460, 1218075, 1523486, 1023154, 1172439, 1194731, 1219234, 1394985, 1157276, 1063847, 1372282, 1125218, 1247714, 1428956, 1140664, 1224080, 1314537, 1430006, 1341527, 1364324, 1078282, 1549340, 1290356, 1658583, 1210398, 1763840, 1106514, 1145585, 1291600, 1504477, 1092514, 1216050, 1149475, 1326846]),
  (42105479, [130258, 1093658, 1031808, 891846, 1339504, 1365523, 863864, 1274339, 1430738, 1258715, 1826370, 1085025, 1253495, 1180179, 885649, 1061600, 703450, 1242907, 1530378, 1239934, 999145, 1690223, 1418352, 973087, 954850, 1392859, 1323724, 701135, 1051792, 657895, 1533488, 1350148, 1434075, 1493579, 1254744, 1187143]),
  (47767064, [1260480, 920873, 947725, 1099858, 1511429, 1293065, 1519831, 925497, 1067033, 1710339, 635682, 1374602, 1544673, 1724055, 1194334, 872040, 1020564, 1606899, 1303695, 1206983, 1636072, 1143677, 2226762, 1342824, 862291, 1794198, 1785644, 1510072, 1368382, 1909316, 935356, 1086841, 1706991, 1226192, 1712390, 780399]),
  (45059689, [1247163, 1336612, 1144976, 1992854, 1460986, 1099219, 1089416, 1220198, 660876, 1237630, 1206365, 1553184, 1112446, 1275551, 1178872, 792347, 2134079, 1154346, 1124044, 1502879, 1207340, 1670238, 1026423, 669145, 1034579, 1397478, 1080588, 896757, 1670111, 1749054, 1464591, 1930445, 618171, 1259349, 1142542, 718835])
]
private def row12 : MatrixRow := [
  (46633402, [1375769, 1323854, 1274474, 1246694, 1520477, 1027100, 1272286, 1195890, 1195131, 1447494, 1224822, 1033738, 1372979, 1150479, 1238479, 1482208, 1341533, 1289942, 1203963, 1505327, 1321179, 1371524, 1222375, 1551169, 1333732, 1617518, 1152093, 1666594, 889141, 1036597, 1419218, 1397054, 1115509, 1191806, 1286656, 1338598]),
  (46746837, [1550123, 1052500, 984577, 1447897, 814318, 1338641, 2059664, 1663606, 1138318, 1507251, 1036173, 1175889, 782323, 1820459, 1502489, 1265598, 909743, 1709139, 1611401, 1483713, 1205600, 1141916, 1055410, 1036961, 1681035, 1704074, 1167525, 1327929, 1822845, 733606, 1629137, 666285, 959928, 1821129, 651985, 1287650]),
  (48074931, [1077483, 968002, 964029, 1044595, 1500491, 1390165, 1401646, 812276, 1097466, 1718328, 773125, 1301039, 1528925, 1666124, 1376849, 1116445, 1088689, 1798188, 1500821, 1255744, 1396183, 1141922, 2263765, 1476200, 927373, 1711583, 1483027, 1591194, 1620681, 1904869, 1051996, 988512, 1620461, 956473, 1937811, 622451])
]
private def row13 : MatrixRow := [
  (47714116, [1418721, 1204642, 1399701, 1312411, 1464781, 1247740, 1092344, 1412666, 1169634, 1440155, 1223638, 1322453, 1426442, 1105531, 1264610, 1594588, 1148981, 1394935, 1322322, 1600786, 1304317, 1434437, 1109745, 1279017, 1361904, 1551996, 1399906, 1681882, 868606, 1270935, 1127153, 1443055, 1181638, 1456016, 1244451, 1431977]),
  (43811308, [230498, 859627, 1519416, 838352, 1479354, 1563484, 1008509, 1688803, 1292406, 1151179, 1802812, 844670, 1201195, 1272748, 629270, 778741, 1040132, 1494117, 1439880, 1417954, 1126335, 1651320, 1330867, 1472712, 920097, 1557881, 1229846, 715296, 1226791, 671497, 1331838, 1315424, 1621046, 1551808, 1250365, 1285038])
]
private def row14 : MatrixRow := [
  (47464401, [1341949, 1384016, 1418393, 1438849, 1419331, 1090133, 1037066, 1263313, 1237801, 1485680, 1000143, 1123516, 1269875, 1034018, 1168757, 1536965, 1067051, 1291345, 1413594, 1443774, 1331397, 1470776, 1362149, 1424880, 1516408, 1478179, 1303195, 1549315, 1010400, 1297738, 1239341, 1603991, 1235125, 1545965, 1265532, 1364441])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape :
    s105Meta points zeroWeights zeroWeights shifts wK bK hits 1048576 36 certificate = true := by
  decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits 1099511627776 1293879 60268423199076
      certificate 0 2 = true := by
  decide
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits 1099511627776 1293879 60268423199076
      certificate 2 3 = true := by
  decide
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits 1099511627776 1293879 60268423199076
      certificate 5 10 = true := by
  decide

private theorem maskSpec (i : Fin 25) :
    (0x001ffe7 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x001ffe7 : Nat).testBit i.val = true ↔ i.val ∈ points) i

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x001ffe7 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x001ffe7 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x001ffe7 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x001ffe7 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_slices3 points zeroWeights zeroWeights shifts wK bK hits 1048576 1293879
    36 certificate certificateShape certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  intro k hk hpos
  have hz : getDNat zeroWeights k = 0 :=
    (by decide : ∀ i : Fin 12, getDNat zeroWeights i.val = 0) ⟨k, hk⟩
  omega

end PuritySupport1FFE7Proof

namespace PuritySupport1FFEBProof

-- 各点は 5 * 行 + 列 で表し、辞書順に並べる。
private def points : List Nat := [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
private def zeroWeights : List Nat := List.replicate 12 0
private def wK : List Nat := List.replicate 12 40000
private def bK : List Nat := List.replicate 12 20000
private def shifts : List (List Nat) := [
  [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 7, 11],
  [0, 11, 1, 6, 2, 3, 4, 5, 11, 7, 8, 9, 10, 8, 7],
  [1, 1, 11, 4, 5, 6, 2, 3, 9, 10, 11, 7, 8, 10, 9],
  [2, 6, 4, 11, 0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8],
  [3, 2, 5, 0, 11, 0, 1, 1, 6, 2, 3, 4, 5, 11, 7],
  [4, 3, 6, 1, 0, 11, 0, 1, 5, 6, 2, 3, 4, 10, 11],
  [5, 4, 2, 1, 1, 0, 11, 0, 4, 5, 6, 2, 3, 9, 10],
  [6, 5, 3, 0, 1, 1, 0, 11, 3, 4, 5, 6, 2, 8, 9],
  [7, 11, 9, 2, 6, 5, 4, 3, 11, 0, 1, 1, 0, 2, 3],
  [8, 7, 10, 3, 2, 6, 5, 4, 0, 11, 0, 1, 1, 6, 2],
  [9, 8, 11, 4, 3, 2, 6, 5, 1, 0, 11, 0, 1, 5, 6],
  [10, 9, 7, 5, 4, 3, 2, 6, 1, 1, 0, 11, 0, 4, 5],
  [11, 10, 8, 6, 5, 4, 3, 2, 0, 1, 1, 0, 11, 3, 4],
  [7, 8, 10, 7, 11, 10, 9, 8, 2, 6, 5, 4, 3, 11, 0],
  [11, 7, 9, 8, 7, 11, 10, 9, 3, 2, 6, 5, 4, 0, 11]
]
private def hits : List (List (Nat × Nat × Nat × Nat)) := [
  [(3, 9, 14, 20000), (3, 9, 14, 20000), (4, 8, 14, 20000), (4, 8, 14, 20000), (5, 12, 14, 20000), (5, 12, 14, 20000), (6, 11, 14, 20000), (6, 11, 14, 20000), (7, 10, 14, 20000), (7, 10, 14, 20000), (4, 8, 14, 20000), (2, 11, 13, 20000), (2, 11, 13, 20000), (4, 8, 14, 20000), (3, 9, 14, 20000), (3, 9, 14, 20000), (7, 10, 14, 20000), (2, 10, 14, 20000), (2, 10, 14, 20000), (7, 10, 14, 20000), (6, 11, 14, 20000), (2, 11, 13, 20000), (2, 11, 13, 20000), (6, 11, 14, 20000), (5, 12, 14, 20000), (2, 10, 14, 20000), (2, 10, 14, 20000), (5, 12, 14, 20000)],
  [(4, 8, 13, 20000), (4, 8, 13, 20000), (5, 12, 13, 20000), (5, 12, 13, 20000), (6, 11, 13, 20000), (6, 11, 13, 20000), (7, 10, 13, 20000), (7, 10, 13, 20000), (3, 9, 13, 20000), (3, 9, 13, 20000), (3, 9, 13, 20000), (2, 11, 14, 20000), (2, 11, 14, 20000), (3, 9, 13, 20000), (7, 10, 13, 20000), (2, 12, 13, 20000), (2, 12, 13, 20000), (7, 10, 13, 20000), (6, 11, 13, 20000), (2, 11, 14, 20000), (2, 11, 14, 20000), (6, 11, 13, 20000), (5, 12, 13, 20000), (2, 12, 13, 20000), (2, 12, 13, 20000), (5, 12, 13, 20000), (4, 8, 13, 20000), (4, 8, 13, 20000)],
  [(6, 8, 13, 20000), (6, 9, 14, 20000), (6, 9, 14, 20000), (6, 8, 13, 20000), (7, 12, 13, 20000), (7, 8, 14, 20000), (7, 8, 14, 20000), (7, 12, 13, 20000), (3, 11, 13, 20000), (3, 12, 14, 20000), (3, 11, 13, 20000), (3, 12, 14, 20000), (4, 11, 14, 20000), (4, 10, 13, 20000), (4, 11, 14, 20000), (4, 10, 13, 20000), (5, 9, 13, 20000), (5, 10, 14, 20000), (5, 10, 14, 20000), (5, 9, 13, 20000), (3, 11, 13, 20000), (4, 11, 14, 20000), (4, 11, 14, 20000), (3, 11, 13, 20000), (7, 12, 13, 20000), (3, 12, 14, 20000), (3, 12, 14, 20000), (7, 12, 13, 20000), (6, 8, 13, 20000), (7, 8, 14, 20000), (6, 13, 14, 20000), (6, 13, 14, 20000), (6, 8, 13, 20000), (7, 8, 14, 20000), (6, 9, 14, 20000), (5, 9, 13, 20000), (6, 13, 14, 20000), (6, 13, 14, 20000), (6, 9, 14, 20000), (5, 9, 13, 20000), (4, 10, 13, 20000), (5, 10, 14, 20000), (5, 10, 14, 20000), (4, 10, 13, 20000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

-- 各 (i, j) に平方和の係数列と、その列の合計を持たせる。
private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (40780671, [1175890, 1133541, 1197065, 956562, 1234085, 1005304, 938697, 1051710, 1095120, 1153600, 1173018, 1088077, 1101645, 981709, 1040562, 1534697, 1061364, 1154358, 1255632, 1299606, 1341675, 1171613, 986742, 1352882, 1137960, 1579851, 966568, 1423448, 977437, 1174003, 993690, 1133915, 747979, 1110860, 955111, 1094695]),
  (37078690, [166243, 858128, 1176525, 993091, 1163239, 1141383, 1044784, 1238822, 1425051, 1180143, 1930931, 738457, 940945, 665814, 539470, 1005404, 678641, 971548, 1608773, 1116950, 933701, 1373619, 1277770, 543330, 983343, 1083274, 1334191, 629312, 900938, 462381, 830857, 1081164, 1267374, 1315073, 1245064, 1232957]),
  (42191819, [746113, 677273, 1713345, 1604762, 577274, 1370628, 975939, 540292, 1121109, 998068, 937230, 935463, 1510537, 970843, 1356962, 1223534, 1313856, 1022355, 701459, 1436455, 1805935, 1173087, 1087500, 1457827, 662497, 1245259, 1749225, 899312, 1100832, 1304963, 1780556, 1106667, 1588948, 1216685, 718427, 1560602]),
  (42924290, [1144814, 476989, 1520999, 1062182, 1573021, 992459, 1465581, 742313, 1172507, 761238, 1522491, 2020685, 1173159, 1141413, 873097, 958936, 1074041, 1106814, 1196363, 828535, 845442, 1162089, 845851, 1336413, 2220764, 1019514, 1457952, 1305202, 1424336, 1368405, 1501527, 714024, 882513, 1042175, 1579805, 1410641]),
  (42132530, [1300999, 1192365, 881204, 1434588, 718426, 1189813, 1554954, 1618164, 857161, 1226970, 492460, 792290, 484142, 1394509, 1527041, 1054477, 679436, 1193028, 1797957, 1374819, 1090092, 1035639, 1230338, 1219332, 1743632, 1738542, 1101576, 989895, 1447120, 867462, 1582201, 366364, 1479476, 1596271, 978259, 901528]),
  (43250832, [979606, 808619, 683866, 916005, 1345771, 1033301, 1204460, 866542, 784971, 1392576, 648280, 1235232, 1513294, 1110893, 826693, 1128476, 1241428, 1626812, 1283427, 1417449, 1238648, 1117499, 2120316, 1200567, 868519, 1388941, 1607944, 1221540, 1564216, 1823084, 690607, 1258743, 1472657, 1030469, 1924982, 674399]),
  (40056993, [1215527, 1231621, 1290681, 1780920, 1348902, 1197684, 1106164, 1403780, 569519, 850358, 1066590, 1325894, 625012, 991313, 1163190, 473630, 1775778, 995932, 1047382, 1597458, 871380, 1373225, 917341, 462853, 1214771, 1319785, 1083861, 783234, 1422811, 1442055, 1034623, 1909543, 499602, 972663, 791633, 900278]),
  (44089173, [1334098, 1776390, 1287245, 1430541, 1157489, 962559, 1659090, 1440125, 1601112, 1534975, 1380129, 1977754, 1123045, 729894, 1601178, 868100, 1098754, 849816, 1246403, 1051126, 1798789, 1596582, 1254496, 1635355, 922621, 1186098, 1058543, 779654, 1171513, 828138, 602519, 1049486, 1465058, 399678, 1162831, 1067989]),
  (42780768, [1388882, 1603146, 1135281, 1333396, 1013661, 1405651, 1254222, 1876345, 1580015, 247056, 1124512, 1109922, 593433, 1130668, 963142, 1463063, 1303564, 1262139, 1120189, 530733, 1043852, 924877, 1642239, 1318578, 623127, 859057, 1456341, 1569716, 1010618, 1436455, 1190806, 1083002, 784016, 1549186, 1383730, 1466148]),
  (40527572, [931986, 923549, 1716223, 848341, 1241031, 1405922, 1454736, 1380999, 866245, 682337, 978748, 734555, 1838425, 1024144, 1851264, 1342514, 1052720, 1173732, 1134341, 851866, 721070, 1666641, 866463, 834303, 1186385, 817471, 505206, 1592878, 822905, 1249819, 845608, 1261564, 1679745, 1025822, 1388853, 629161]),
  (41706387, [1238784, 1071409, 1356365, 757689, 873526, 1403681, 1257930, 1251565, 1491123, 1733051, 1231483, 1132607, 1415898, 1574294, 1510079, 417213, 1081879, 816923, 1180934, 1524336, 998927, 411226, 1106363, 1433612, 1110809, 690471, 1144625, 1528244, 1393092, 1048947, 495835, 1423053, 726981, 1841826, 803301, 1228306]),
  (39990651, [1415969, 1467407, 1440117, 1157519, 1314083, 693346, 978107, 939200, 1079196, 1617581, 1098351, 1131901, 619439, 1134981, 1048238, 1684598, 1650330, 1511062, 637125, 1298710, 1033974, 324095, 499490, 1009523, 1097000, 636456, 1236227, 931196, 771116, 899023, 1228730, 1017839, 1564571, 1264404, 1811292, 748455]),
  (41476288, [1781821, 1347252, 786476, 1386839, 1135639, 1419075, 633149, 792849, 1187841, 974268, 1647164, 572946, 1601371, 1530208, 927866, 1344379, 1416458, 1327779, 1147671, 769936, 1013957, 815869, 1640442, 1327571, 1786409, 1132329, 617880, 575754, 1302930, 1119819, 1002678, 1140348, 1539332, 733444, 600331, 1396208]),
  (41619015, [1250995, 1705538, 1177464, 1067170, 1202761, 1689898, 1181024, 1409162, 1489154, 379599, 995862, 1183670, 429989, 842295, 1061210, 1283174, 1070200, 1468263, 695475, 259017, 973746, 1056430, 1787991, 1091472, 589180, 1012941, 1222023, 1821738, 1214655, 1200141, 1272615, 1121180, 906287, 1545933, 1207281, 1753482]),
  (40611715, [1772842, 1594962, 669472, 1108619, 918622, 1067893, 803282, 728919, 1452900, 794107, 1332537, 852316, 1675110, 1937235, 771671, 1756783, 1094730, 750455, 989073, 1088296, 855504, 1075497, 1528771, 829412, 1676772, 1097333, 615596, 386137, 1419774, 1396972, 866432, 1121238, 1485293, 942821, 613848, 1540491])
]
private def row1 : MatrixRow := [
  (41259024, [1240452, 1057056, 1120057, 1107386, 1345480, 1118813, 938668, 1070253, 963602, 1258631, 1042472, 1227572, 1201295, 890980, 1066938, 1505121, 1062232, 1035553, 1189257, 1314479, 1235261, 1182044, 1174557, 1356323, 1185747, 1421114, 868088, 1455502, 975901, 816342, 1133505, 1331376, 850063, 1193111, 1058876, 1264917]),
  (42903832, [435119, 913090, 1514667, 1774575, 816567, 1227199, 799101, 673489, 1181066, 1324183, 969830, 1139941, 1459106, 1054741, 1392012, 1238844, 1287542, 1247689, 842393, 1142857, 1623044, 1180324, 882022, 1132219, 737417, 1233279, 1441754, 1214692, 1369503, 1450681, 1890050, 1214712, 1677893, 1369130, 447980, 1605121]),
  (44163823, [1325688, 1798890, 1116223, 1390981, 1090510, 987471, 1534468, 1493561, 1519398, 1499099, 1278705, 2057387, 1045486, 764382, 1546501, 916138, 1244407, 1004327, 1188618, 999989, 1897644, 1700210, 1226762, 1718454, 1022530, 952155, 1017927, 703168, 1119289, 833249, 674820, 1051002, 1566310, 591799, 1180659, 1105616]),
  (42162319, [1087941, 607392, 1647144, 1109307, 1536846, 953269, 1409023, 707100, 1114917, 640116, 1401810, 1900931, 1169582, 1175703, 807264, 821959, 960358, 993563, 1193986, 880901, 892613, 1091466, 911976, 1570037, 2192935, 1011843, 1234196, 1120185, 1366478, 1521400, 1434639, 675947, 844483, 1048110, 1670347, 1456552]),
  (42013260, [1272923, 1299728, 958485, 1267658, 764555, 1072523, 1486297, 1702302, 779222, 1341686, 704793, 816251, 554407, 1293239, 1493520, 1042992, 704283, 1233356, 1775086, 1311572, 1084181, 1042235, 1232269, 1062293, 1617809, 1713259, 942395, 1140116, 1626147, 929635, 1711474, 291451, 1400673, 1518347, 944057, 882041]),
  (43512661, [1008916, 785576, 628938, 1015372, 1302338, 1119053, 1298581, 968747, 859236, 1312508, 688275, 1561648, 1488223, 1120504, 914663, 1278592, 1186020, 1754253, 1233304, 1458854, 1105598, 949694, 1993415, 1047592, 945526, 1471765, 1819359, 1289528, 1536631, 1601536, 486998, 1272553, 1522126, 1071809, 1665206, 749724]),
  (40698310, [1346900, 1179481, 1264112, 1792456, 1459302, 1335543, 1185504, 1420136, 621537, 879245, 1008714, 1333275, 835119, 1122596, 1143917, 507108, 1761224, 1107350, 1103292, 1487464, 901092, 1416131, 956236, 314581, 1240775, 1195261, 1068392, 697294, 1294207, 1346226, 1205970, 1994076, 526600, 996241, 775342, 875611]),
  (39466951, [1663776, 1524495, 1206583, 1011361, 811729, 1159036, 767413, 680567, 1138984, 632484, 1574673, 828652, 1609875, 1186040, 1027697, 1435089, 853842, 1270339, 773354, 807673, 1056130, 856024, 1855735, 910915, 1738331, 1035641, 595642, 659666, 1470691, 1178446, 1002505, 1330488, 1477205, 875746, 568308, 891816]),
  (42729041, [1274756, 1526822, 1075730, 937739, 1099271, 1773933, 1268594, 1757933, 1273751, 577196, 1098100, 960927, 544623, 1053511, 1150259, 1071927, 1512943, 1070678, 848854, 468635, 1227396, 932131, 1712242, 1195137, 925258, 782163, 1515307, 1857143, 1272856, 1024211, 1290115, 1234632, 892873, 1326148, 1353688, 1841559]),
  (42838556, [894743, 806986, 1645802, 868987, 917986, 1414881, 1210955, 1552819, 1168891, 1059184, 1171429, 1122480, 1581748, 1568056, 1917558, 1550864, 1440241, 1244159, 882166, 945307, 783267, 1737308, 853861, 897427, 1300320, 1118440, 633814, 1470108, 574551, 1231127, 1027919, 1201955, 1545863, 1122777, 1762765, 611812]),
  (41016346, [1412232, 959428, 1401711, 833024, 976721, 1835882, 941118, 1121206, 1615692, 1878356, 1003135, 993122, 1352232, 1399827, 1333406, 533468, 1058879, 1296846, 1542971, 1495392, 915357, 508086, 824541, 1537181, 1162858, 629605, 1013599, 1069620, 1121879, 1393252, 465659, 1096038, 754169, 1485678, 736554, 1317622]),
  (40829592, [1666236, 1439486, 1264632, 1287399, 1524047, 424454, 1177550, 1190942, 1123900, 1142803, 1289959, 1035245, 618380, 1314205, 668760, 1522732, 1401187, 1210261, 986022, 1508838, 1154272, 303375, 492049, 1135259, 730878, 721103, 1091169, 1166539, 976403, 1130018, 1166482, 1206877, 1826102, 1484278, 1600112, 847638]),
  (41817046, [873551, 1035030, 1330805, 587531, 1209113, 1303489, 1470490, 1259285, 1181168, 1131579, 761714, 848005, 1654163, 1731421, 1808759, 1708446, 1549905, 631915, 846359, 1007254, 515796, 2061182, 614881, 787169, 1194139, 1017314, 715289, 1443424, 1002497, 1186546, 842341, 1058266, 1651205, 1128101, 1571432, 1097482]),
  (39370236, [1346480, 1483850, 1225533, 1003139, 1116771, 1655779, 1112944, 1572234, 1161333, 261610, 871487, 936911, 578131, 802615, 1056104, 1191448, 1203756, 1095805, 781185, 108131, 1240948, 994594, 1657454, 1130563, 547056, 930900, 1452081, 1590939, 852373, 1388750, 1079378, 824581, 719428, 1420547, 1286050, 1689348])
]
private def row2 : MatrixRow := [
  (41836441, [1141479, 1161622, 1095108, 1081916, 1318609, 1288405, 1135255, 1085445, 1119736, 1167920, 1165755, 1185164, 1083501, 1002544, 1153396, 1686745, 966911, 1242098, 1322097, 1440408, 1404400, 1226189, 1017508, 1173843, 1155244, 1336828, 927152, 1289307, 945211, 1026927, 954574, 1056698, 829321, 1219484, 1042942, 1386699]),
  (42599695, [869122, 868860, 524539, 1036431, 1130968, 1228576, 1245721, 938850, 889917, 1336859, 625462, 1515609, 1465342, 1027235, 650416, 1267435, 1115680, 1601413, 1163382, 1642286, 1200512, 1058722, 2140266, 993934, 856125, 1331196, 1497063, 1426914, 1535499, 1810655, 661776, 1189528, 1406767, 977374, 1825278, 543983]),
  (40252547, [1226910, 1203409, 1218888, 1677551, 1490740, 1221311, 1233237, 1354271, 452648, 825923, 947258, 1328677, 694966, 1107359, 1283464, 547088, 1830774, 1060100, 1084521, 1518392, 1101996, 1363657, 1006980, 357804, 1173578, 1317067, 905720, 609609, 1412054, 1268400, 1112350, 2068765, 338980, 1027095, 851741, 1029264]),
  (43535595, [1479304, 1635946, 1091815, 1516117, 948451, 1022074, 1421547, 1520360, 1465299, 1550773, 1449959, 2010592, 1116476, 730407, 1508030, 944183, 1185022, 778474, 1258680, 939600, 1769585, 1763774, 1213363, 1524827, 1076631, 962959, 1545045, 778123, 1048155, 723365, 553086, 1005779, 1541995, 431111, 1124778, 899910]),
  (42552153, [1039393, 582224, 1672932, 1140178, 1596075, 878618, 1415735, 850282, 1079987, 650439, 1416320, 2025988, 1233756, 1382207, 656767, 805569, 890049, 1312547, 974394, 1086300, 885005, 1213707, 860923, 1784944, 1997529, 1024467, 1180877, 1212410, 1450110, 1377458, 1552544, 635326, 786719, 1018784, 1496406, 1385184]),
  (41805620, [1232250, 1259622, 986361, 1386716, 804783, 1020044, 1634176, 1497582, 792636, 1515066, 508386, 540799, 542977, 1350178, 1402986, 892179, 574029, 1191647, 1982512, 999526, 1053895, 1143991, 1218942, 1105664, 1791660, 1705503, 1088865, 990627, 1444837, 1022797, 1631167, 534704, 1551319, 1504075, 936966, 966153]),
  (40106341, [949199, 1041554, 1544736, 952975, 688754, 1099518, 1003816, 991631, 1602866, 1935924, 1180148, 1246839, 1326423, 1530784, 1619247, 664897, 1279194, 1200614, 1361667, 1192520, 738137, 438509, 1160748, 1449377, 1138139, 674403, 1072370, 1227891, 1107557, 1283883, 343115, 1098334, 466433, 1765053, 751620, 977466]),
  (40243673, [1649353, 1287581, 1492363, 1169755, 1748860, 868512, 961948, 1035676, 827602, 1650751, 1146281, 776623, 522484, 1217430, 685015, 1655474, 1440674, 1147496, 1065649, 1134565, 1142665, 325334, 354905, 1167190, 974329, 592721, 1289339, 1031003, 1138433, 1017661, 1199208, 1286778, 1812464, 1035412, 1555325, 836814]),
  (41950020, [1763418, 1539774, 846722, 1297997, 839667, 1194672, 697232, 859800, 1392396, 600801, 1785917, 917183, 1669455, 1668674, 807250, 1412895, 1100936, 1130794, 1038670, 889088, 1343023, 769902, 1757901, 1034665, 1783910, 1311138, 527144, 547995, 1187858, 1312592, 994658, 1348137, 1540108, 1174001, 786147, 1077500]),
  (39620362, [1417167, 1657860, 1248360, 930847, 1108342, 1573055, 1053746, 1483724, 1280740, 342872, 827935, 1018177, 444688, 665504, 1223311, 1273376, 1081354, 1157655, 787466, 229981, 837691, 1026124, 1881285, 1187728, 645190, 716683, 1401017, 1579364, 1165759, 1385594, 1145677, 988989, 746270, 1281929, 1242648, 1582254]),
  (42258688, [1152296, 587724, 1307398, 981338, 990021, 1618153, 1357427, 1387935, 1054790, 851407, 1208957, 748150, 1506228, 1292838, 1837839, 1231721, 1440006, 844520, 897302, 1143454, 669155, 1997777, 726424, 971578, 1208330, 1024591, 534475, 1895679, 1089800, 986797, 870129, 1290463, 1809655, 1244431, 1692500, 807400]),
  (40158432, [1615076, 1754643, 1145672, 1228010, 1763834, 439036, 835332, 1141696, 839397, 1471678, 1532096, 851373, 823459, 884820, 1226956, 1241673, 1331829, 1275244, 657897, 1627808, 1062031, 184340, 484128, 930518, 741040, 775927, 1170431, 1101270, 779714, 1270129, 1359045, 793187, 1654720, 1257594, 1956339, 950490]),
  (39355146, [1636536, 566378, 1023511, 497486, 752674, 1465015, 1341552, 1110868, 1989004, 1870676, 920207, 1088926, 1506445, 1162307, 1374796, 306846, 1134645, 1282355, 1261343, 1125783, 1148142, 364063, 753472, 1339775, 993058, 732735, 929432, 1195733, 1232852, 1138753, 751052, 1440344, 468085, 1676519, 716299, 1057479])
]
private def row3 : MatrixRow := [
  (41101414, [1222753, 1277256, 1054903, 1096172, 1173433, 870440, 942212, 1187090, 1158307, 1139341, 1026680, 1025433, 1212083, 829502, 877192, 1287607, 1137491, 1089690, 1193305, 1386848, 1212450, 1304121, 1039971, 1391320, 1356241, 1346551, 1031370, 1539294, 775513, 1112902, 1133846, 1267630, 952422, 1228404, 1017974, 1203667]),
  (35541056, [61016, 1013091, 1105574, 439458, 1239389, 1127975, 884576, 1517859, 1224711, 888102, 1676074, 889291, 962190, 820523, 657286, 943770, 612608, 1294245, 1195256, 1098197, 740403, 1089300, 1199259, 983889, 815652, 1049412, 1065660, 465620, 1191515, 487911, 1135469, 1210219, 1301245, 957522, 1076007, 1120782]),
  (43496970, [504989, 856101, 1228492, 1408100, 713212, 1105028, 991669, 845727, 1311307, 942777, 1083063, 1175756, 1458616, 903461, 1620361, 1306396, 1506285, 879733, 1121225, 1409413, 1540449, 876579, 945108, 1160377, 821898, 1071313, 1586469, 1348151, 1504472, 1412493, 1959812, 1519742, 1812876, 1240787, 653869, 1670864]),
  (41859035, [617380, 878665, 1343830, 1297519, 540204, 1172308, 646353, 644425, 1330808, 859984, 712608, 1313839, 1361665, 916470, 1889153, 1327074, 1400234, 1278571, 1028209, 1410498, 1443158, 1003223, 825558, 1303949, 795281, 957180, 1588304, 877021, 1113027, 1452596, 1921358, 1356972, 1697370, 1241553, 756277, 1556411]),
  (37462165, [165466, 795466, 801720, 733956, 1417808, 1260654, 596334, 1626690, 1392689, 1038291, 1714853, 851606, 922415, 1067528, 758272, 896884, 863255, 1244147, 1306120, 1219989, 660895, 1312196, 1061315, 1286077, 913940, 1120089, 1256228, 381022, 1079765, 487141, 1032318, 1220256, 1332410, 1112495, 1215783, 1316092]),
  (42032479, [1114210, 499100, 1291755, 982536, 1230347, 861688, 1535940, 829547, 1284256, 907136, 1411670, 1763789, 1073863, 1336854, 914627, 1120015, 1023429, 1374503, 1147955, 912167, 1044026, 1225974, 909985, 1332578, 2122498, 614064, 1197883, 1301177, 1419336, 1307537, 1771924, 930146, 584752, 639622, 1637497, 1378093]),
  (41536496, [1217786, 1399335, 792823, 1177571, 852616, 972074, 1616157, 1560902, 1017046, 1456325, 307802, 864214, 778263, 1793526, 1365027, 1233917, 712152, 1046772, 1539863, 1219122, 787326, 1341701, 1122895, 915279, 1536380, 1578575, 1097003, 970234, 1357103, 1018251, 1565165, 327839, 1421180, 1364783, 881399, 1328090]),
  (42025615, [845341, 1103527, 355346, 856086, 1170171, 1269829, 1296253, 1031549, 635586, 1172470, 784370, 1283863, 1597371, 1413300, 822793, 1128301, 1347475, 1457833, 1344737, 1422435, 1308143, 1043516, 1685758, 1362947, 818584, 1283207, 1854438, 1192280, 1171385, 1918713, 750631, 1024492, 1158666, 953833, 1653787, 506599]),
  (39131643, [1388601, 1301251, 1011222, 1671906, 1527637, 1003111, 1013613, 1328182, 466256, 1007651, 1201456, 1208025, 1014744, 1059738, 1506489, 209956, 1445841, 1184025, 776838, 1542637, 966172, 1237503, 1030555, 231311, 1037959, 1220783, 843485, 729296, 957232, 1474564, 1300480, 1543841, 496994, 920350, 1050812, 1221127]),
  (42202661, [1663452, 1514460, 883830, 956511, 1077714, 918417, 1722639, 1352316, 1843067, 1462682, 1334786, 1781229, 1301586, 568512, 1387240, 748658, 1158229, 900957, 1057470, 766331, 1923384, 1552873, 933073, 1403727, 804622, 1207423, 1084248, 760527, 1311367, 935684, 960696, 1095310, 1398506, 655751, 964170, 811214]),
  (40470863, [1558329, 1428040, 1177574, 1132422, 934258, 1540210, 845739, 1611961, 1141510, 760512, 1002305, 1019946, 605732, 1102462, 1110842, 1151701, 1235460, 1063422, 964106, 67403, 952294, 1123858, 1534551, 1260809, 428989, 839775, 1549428, 1656334, 1123287, 1300348, 1131066, 976299, 680534, 1309307, 1351904, 1798146]),
  (42242129, [1146192, 809823, 1444289, 1082786, 1087735, 1577415, 1506788, 1171841, 1010776, 780213, 1355747, 534732, 1571027, 1463177, 1742234, 1301594, 1079723, 1281609, 985884, 927474, 878983, 1969711, 554352, 1003177, 1000002, 1162150, 650583, 1845191, 1103739, 1055151, 766992, 1408972, 1632793, 1015339, 1593991, 739944])
]
private def row4 : MatrixRow := [
  (42228539, [1225291, 1304257, 1093966, 951005, 1312799, 1064723, 976824, 1204158, 1181323, 1252024, 986038, 1124054, 1272457, 994641, 964600, 1279948, 1132408, 1113171, 1155788, 1378627, 1236659, 1190537, 1145488, 1327787, 1445130, 1362612, 1194202, 1557070, 787653, 968299, 1224102, 1423750, 997398, 1203885, 958868, 1236997]),
  (36653557, [0, 1045322, 973175, 623994, 1078412, 1222209, 697313, 1416040, 1486568, 975753, 1538911, 1076360, 935094, 1113493, 734712, 926628, 952094, 1251570, 1233600, 1210079, 609272, 1150843, 1081530, 1043090, 935089, 1310665, 1246065, 402608, 938433, 304491, 1165460, 1241744, 1273561, 1050459, 1345047, 1063873]),
  (44142341, [579251, 882105, 1292323, 1549463, 831463, 1317814, 773701, 1035235, 1297701, 1151498, 1012014, 1020305, 1449364, 941553, 1718434, 1390511, 1308572, 1223138, 1123501, 1353756, 1410915, 889646, 804346, 1516433, 812456, 1081520, 1514611, 952799, 1329779, 1818891, 1857328, 1461043, 1712266, 1070065, 723599, 1934942]),
  (43462164, [688577, 800407, 1283797, 1528145, 610300, 878545, 952937, 1042343, 1292306, 816581, 1117789, 1174966, 1556885, 921910, 1684877, 1411831, 1254585, 1075424, 1227519, 1393569, 1552129, 841167, 906214, 1244542, 737559, 1093755, 1493338, 1061848, 1276861, 1642146, 1823936, 1545216, 1696222, 1302354, 776870, 1754714]),
  (43310079, [1383549, 1921301, 1048930, 1077017, 1109639, 936129, 1667842, 1290235, 1738017, 1549251, 1046877, 1710057, 1285060, 1088219, 1422588, 1101723, 1412736, 473429, 1118205, 1103305, 1430981, 1768152, 1167496, 1272920, 1035636, 1040925, 1291854, 748965, 1302722, 918807, 652826, 823297, 1462689, 376332, 1115543, 1416825]),
  (40987225, [1051982, 990803, 1155699, 1022924, 1201270, 1212221, 1484250, 729326, 866371, 694585, 1489598, 1712731, 1481825, 1230409, 775939, 944562, 1087622, 855082, 1337248, 881241, 861312, 1015378, 587735, 1641428, 1894012, 941244, 1453044, 1107302, 1196991, 1553545, 1643082, 594195, 489962, 900616, 1703143, 1198548]),
  (41311738, [1466812, 1384078, 721685, 1364833, 1038758, 883140, 1170681, 1561495, 831631, 1397136, 813013, 572779, 918234, 1252485, 1857771, 637702, 420871, 1342312, 1524798, 1272758, 1099288, 1065097, 1158925, 850859, 1547630, 1548922, 1162984, 1059657, 1151375, 1037284, 1718796, 262165, 1309601, 1443080, 1349530, 1113573]),
  (41475077, [1350457, 566565, 242675, 737179, 1292817, 1085727, 1468523, 921727, 1121762, 1297165, 731851, 1119718, 1591712, 946170, 821138, 1015506, 1270135, 1933417, 923615, 1169225, 1299848, 1127687, 1528116, 1173464, 708561, 1469326, 1668239, 1158414, 1612116, 1634600, 820828, 1226931, 1252865, 1108449, 1472548, 606001]),
  (40358640, [1315889, 1151089, 1113180, 1458360, 1283360, 1201271, 1366424, 1156361, 762900, 1080336, 948687, 1206086, 615823, 1367784, 1223858, 698800, 1612443, 1275988, 1109317, 1627216, 1140067, 1518873, 1176907, 375044, 1135699, 774254, 847826, 780302, 1252951, 1280003, 1602538, 2002368, 355209, 631969, 922601, 986857]),
  (40852774, [1609366, 1596227, 805993, 1463019, 823972, 1253739, 566158, 726492, 1148891, 655706, 1742818, 798395, 1801403, 1780611, 863195, 1378298, 907845, 1229746, 889214, 690238, 1551602, 1031839, 1494330, 1003282, 1660176, 1073747, 598798, 746352, 1348346, 1138157, 899805, 1253804, 1346255, 1211233, 781595, 982127]),
  (41453062, [1465146, 1558757, 1255095, 1429786, 1249669, 1559310, 1038251, 1433348, 1756817, 474654, 962483, 1142854, 565093, 1201382, 1048214, 1279459, 1040379, 1204864, 911911, 405751, 754858, 1114294, 1751441, 1132304, 417921, 843680, 1617012, 1702496, 961263, 1236971, 1381334, 907102, 774505, 1378987, 1194295, 1301376])
]
private def row5 : MatrixRow := [
  (41753487, [1201033, 1208213, 1027805, 1153379, 1328473, 1139296, 853964, 1237678, 1196431, 1283461, 964775, 1068339, 1270882, 894238, 914547, 1355471, 1064089, 1123587, 1275286, 1340103, 1184570, 1256035, 1056629, 1390576, 1365000, 1382256, 1052863, 1518676, 778683, 1096118, 1175434, 1322264, 988377, 1066563, 991626, 1226767]),
  (36219946, [155064, 944237, 848693, 701649, 1032602, 865813, 793311, 1640112, 1508153, 792790, 1728198, 845251, 972923, 870251, 562111, 1002685, 779258, 1103127, 1463107, 1220072, 789774, 1123452, 1033163, 1017812, 788730, 1123757, 1016128, 410487, 1143968, 593307, 1008187, 1281334, 1175381, 1168759, 1471466, 1244834]),
  (42186894, [565292, 739025, 1401923, 1424477, 684103, 1011631, 1065473, 813397, 1130083, 945000, 1115899, 1155804, 1426259, 706987, 1734044, 1447238, 1199544, 1074836, 1146851, 1314512, 1458353, 767125, 1023020, 1160104, 818946, 1064946, 1503612, 1094432, 1285021, 1600845, 1824347, 1510770, 1733321, 1006593, 489923, 1743158]),
  (40719719, [1090472, 1569812, 1062103, 1581163, 1356550, 1519396, 1252259, 1391200, 393925, 893578, 1081654, 1208388, 1098122, 1356283, 1221104, 715873, 1724140, 939223, 1282953, 1441925, 1117284, 1249500, 821961, 610588, 1133323, 1204411, 1182853, 584668, 1158884, 1512245, 1336869, 1786773, 240995, 891129, 953386, 754727]),
  (41836404, [1381007, 1785108, 789887, 1421416, 1213998, 810997, 1287835, 1424145, 1422678, 1553756, 1456472, 1869998, 1152127, 631110, 1700302, 636010, 1031152, 844465, 903435, 1102827, 1693340, 1563500, 1096418, 1291484, 909085, 893379, 1069231, 932596, 886602, 1037470, 790704, 705345, 1529678, 565118, 1297119, 1156610]),
  (41579942, [1543549, 398945, 1179707, 792481, 1548246, 1054585, 1610711, 766951, 1321186, 814614, 1463116, 1817709, 1363736, 961522, 884571, 781656, 828103, 1269103, 1075499, 700906, 882234, 1109276, 592052, 1549210, 1812414, 1148408, 1259419, 995277, 1416199, 1461130, 1713058, 942710, 771152, 1119308, 1380915, 1250284]),
  (41554712, [1253334, 1135443, 782390, 1328875, 625479, 732218, 1548967, 1492409, 1086216, 1508866, 642717, 645196, 431525, 1425407, 1465132, 1078856, 664543, 1391635, 1626827, 1314688, 1259792, 1240629, 1428588, 1019940, 1806515, 1110185, 1163276, 1133127, 1494494, 821322, 1846372, 625951, 1120958, 1341952, 1027603, 933285]),
  (41834353, [981198, 957485, 520570, 590738, 1292309, 945164, 1229877, 967587, 956551, 1459653, 406376, 1422414, 1580346, 1511338, 756001, 1420728, 1376156, 1378725, 1089636, 1387113, 933249, 1289762, 1775614, 791590, 844425, 1382323, 1625624, 1163619, 1563425, 1839213, 612422, 968314, 1410327, 926986, 1462288, 1015207]),
  (40219684, [1847628, 1345478, 1478530, 1114766, 1696503, 849209, 1115627, 853168, 898838, 1358135, 1309209, 904747, 522849, 1462919, 753135, 1562838, 1298633, 1168896, 1093275, 1352839, 1103567, 365775, 417442, 1121653, 643121, 681281, 1410045, 1193150, 859757, 918440, 1284072, 1173964, 1831805, 1124593, 1412343, 691454]),
  (40433250, [1539351, 1410013, 729751, 1401046, 996743, 1394469, 729057, 467005, 1210787, 787198, 1656552, 824801, 1545350, 1651162, 999161, 1379382, 1196613, 1112572, 934793, 753195, 1482421, 732599, 1751144, 1008746, 1751152, 1237714, 322469, 598422, 1093319, 1093152, 992446, 1102032, 1471046, 1073648, 823846, 1180093])
]
private def row6 : MatrixRow := [
  (40734964, [1220495, 1236888, 1155011, 823762, 1255961, 1017251, 1029620, 1199114, 1028071, 1152065, 1017979, 1127178, 1238073, 744810, 1104737, 1489979, 1035816, 1085276, 1209457, 1348816, 1162007, 1078831, 1187723, 1270600, 1340322, 1313102, 1026121, 1459411, 864462, 1044638, 1188756, 1316429, 898134, 995800, 889067, 1179202]),
  (37547535, [31301, 920018, 740621, 529858, 1430364, 1254662, 930642, 1555846, 1434208, 892600, 1711364, 980411, 971883, 1135670, 836966, 942241, 920512, 987823, 1161205, 1279085, 926982, 1134949, 1164916, 976913, 994528, 1018464, 1389993, 582882, 1168795, 163164, 1092959, 1304334, 1299406, 1325056, 1179673, 1177241]),
  (41654799, [1106884, 979243, 420548, 970956, 1457050, 926710, 1068033, 974307, 832052, 1342033, 850160, 1230533, 1549850, 1145809, 1075828, 848095, 1014125, 1771193, 974868, 1550128, 1243892, 884032, 1897591, 783816, 807109, 1239253, 1630488, 1463114, 1278827, 1705775, 744129, 956775, 1350479, 810516, 1834502, 936096]),
  (40082826, [1637857, 1094887, 960893, 1459175, 1425327, 1247583, 1455159, 1291037, 852758, 861813, 983767, 1219152, 1100585, 1012428, 1135126, 571313, 1506650, 1230314, 976060, 1421908, 1144493, 1407075, 647806, 353900, 891044, 1328810, 979994, 563684, 1439381, 1288019, 1348033, 1980101, 331198, 1150624, 848583, 936289]),
  (43341943, [1295814, 1638507, 923981, 1305929, 876689, 899962, 1808499, 1291352, 1510725, 1746624, 1368535, 1607637, 1023029, 912238, 1588834, 965893, 1230386, 994995, 1068009, 977943, 1815020, 1726962, 1411875, 1615389, 1132698, 712298, 1147481, 775025, 1054886, 789268, 988216, 1212523, 1200222, 302918, 1258427, 1163154]),
  (40677100, [1156150, 697946, 1273626, 792206, 1584284, 883651, 1412345, 728610, 1251093, 837775, 997542, 1858354, 1264125, 1520198, 822587, 1158433, 958527, 751903, 1009004, 982974, 736752, 1403125, 576321, 1193455, 1910711, 900166, 1183192, 1076915, 1497479, 1543243, 1375837, 472465, 858067, 874129, 1433123, 1700787]),
  (41503099, [1182081, 1291684, 857947, 1174185, 729238, 1185063, 1613153, 1600062, 761727, 1286313, 751024, 792601, 810038, 1674886, 1411211, 1002690, 790847, 1208850, 1965975, 1025325, 1302885, 923781, 991923, 1048222, 1572174, 1784489, 1241553, 982763, 1021920, 1120833, 1781997, 392485, 1219675, 1250556, 1037388, 715555]),
  (38897779, [1232028, 777525, 1271996, 963990, 764570, 1470371, 1176963, 867992, 1713128, 2033382, 987449, 1134316, 1419225, 1370827, 1314659, 493929, 1085708, 1070595, 1439859, 1229652, 885831, 344082, 1078910, 1244378, 1053845, 553466, 668047, 1281423, 1018526, 1258991, 462232, 1047385, 594484, 1681785, 692533, 1213697]),
  (40519821, [1597840, 1456445, 1444079, 1230517, 1586472, 889576, 1032925, 885282, 871626, 1801358, 1344388, 784105, 593940, 1119518, 743155, 1822361, 1537483, 1074640, 869498, 1265585, 1206615, 454699, 345094, 1098657, 826244, 572263, 1331188, 1028263, 1120540, 985443, 1384243, 993475, 1515875, 1255435, 1758845, 692149])
]
private def row7 : MatrixRow := [
  (41563366, [1157521, 1315930, 1131071, 972122, 1181051, 1001802, 961795, 1118494, 1060958, 1213865, 977424, 1191883, 1236566, 950286, 1052568, 1310414, 1072667, 1188136, 1151840, 1322338, 1172842, 1247732, 1088145, 1342273, 1410565, 1448467, 1140195, 1486653, 663640, 961883, 1172559, 1440220, 963586, 1196027, 1056375, 1203473]),
  (41278426, [1627111, 1058129, 831365, 1068496, 849487, 1038792, 1747449, 1591430, 1289220, 1292000, 552679, 602268, 900860, 1147261, 1458999, 786276, 538137, 1392870, 1502600, 1087516, 1134010, 1021331, 952877, 1056346, 1510419, 1852736, 1206303, 869369, 1476896, 965221, 1705381, 622214, 1291106, 1544688, 899515, 807069]),
  (41707650, [969734, 775913, 436061, 833973, 1052753, 919462, 1283558, 862910, 928429, 1466183, 727886, 1129371, 1305703, 1315305, 837890, 1168853, 1305923, 1970696, 1110477, 1388859, 1330286, 1304482, 1960540, 1052236, 978288, 908731, 1672344, 1411879, 1473691, 1558699, 945393, 1249764, 1178931, 679256, 1557157, 656034]),
  (40574943, [1313504, 1511924, 1079414, 1382278, 1504808, 1091417, 1334473, 1151390, 730399, 1108473, 737861, 1201114, 1014293, 1434131, 1208299, 884957, 1763755, 856622, 938554, 1495286, 559382, 1720581, 921735, 311504, 1102819, 1167902, 1044542, 479451, 1383048, 1453440, 1174232, 1770139, 529775, 1034296, 851811, 1327334]),
  (43137111, [1299433, 1844401, 1001963, 1120252, 1068921, 1178955, 1612794, 1423625, 1226379, 1353176, 1360385, 1809754, 1198137, 971074, 1500478, 957248, 1310315, 618646, 1518507, 1025859, 1973941, 1592760, 1062672, 1754757, 806707, 934589, 1410093, 671943, 888521, 1056533, 860743, 883844, 1205808, 555624, 1193039, 885235]),
  (40652472, [1161473, 863409, 1193659, 1110436, 1690980, 765230, 1069031, 777177, 1153796, 757518, 1522187, 1673366, 1255219, 924306, 1228348, 655562, 747663, 1046727, 936029, 1023238, 903412, 1064806, 737232, 1276605, 1963050, 858282, 1229704, 1329156, 1348856, 1592457, 1548334, 440688, 744368, 889688, 1747161, 1423319]),
  (42206774, [1075993, 528735, 1370706, 868699, 948962, 1718506, 1416213, 1287653, 1163921, 1069871, 1400673, 664175, 1356156, 1338923, 1833674, 1605179, 1373228, 923265, 893454, 1059268, 914114, 1958353, 791911, 1038624, 1100198, 1076282, 456615, 1585374, 874603, 1315103, 1031232, 1169375, 1513493, 1155524, 1730192, 598527]),
  (39584691, [1028496, 1036223, 1476443, 918111, 596597, 1033594, 1047522, 1050645, 1497645, 1974847, 1246834, 1240718, 1415832, 1520572, 1575462, 603739, 1186440, 991982, 1289115, 1160399, 817387, 362090, 1200955, 1225895, 946795, 784314, 849825, 1413889, 1257485, 1187116, 478438, 1157896, 403039, 1651378, 816306, 1140667])
]
private def row8 : MatrixRow := [
  (40585212, [1218160, 1234973, 997101, 1040357, 1200627, 999318, 992972, 1055773, 1065617, 1186933, 1081613, 1026495, 1196284, 894019, 1064584, 1471925, 1017143, 1038147, 1161702, 1380054, 1130799, 1240029, 1047512, 1364952, 1229819, 1421122, 1090291, 1561451, 860897, 1002489, 1091258, 1224407, 786889, 1039297, 943267, 1226936]),
  (36307440, [101428, 947592, 869042, 699008, 1313427, 1117656, 698131, 1340016, 1363630, 1074268, 1794233, 854951, 977528, 1192349, 618573, 818093, 663079, 1045626, 1384842, 1028369, 834849, 1321881, 1061682, 1008095, 599156, 1220891, 1108849, 633964, 1183785, 421944, 1206673, 1207284, 1153427, 1071275, 1235488, 1136356]),
  (42554088, [715134, 869299, 1387721, 1614030, 684742, 1151628, 935674, 506159, 1376153, 988071, 962723, 976488, 1576299, 985693, 1592246, 1232072, 1243751, 1165139, 1067837, 1414955, 1455544, 1087573, 923765, 1208727, 620133, 1040478, 1677142, 1051022, 1096122, 1450540, 1961082, 1341466, 1607617, 1189441, 680446, 1717176]),
  (42586512, [610572, 848431, 1215731, 1724414, 706144, 1137067, 1118871, 575792, 1366417, 1072719, 923036, 1089199, 1599630, 859115, 1547929, 1410214, 1246676, 1112284, 1154962, 1259306, 1416215, 1017529, 933833, 1066066, 637704, 971814, 1557639, 1112033, 1086685, 1425835, 1980467, 1412652, 1658506, 1235463, 694392, 1801170]),
  (37162422, [137817, 914148, 1011435, 644020, 1236166, 1106963, 884116, 1440973, 1257248, 1178572, 1937683, 812057, 1044900, 1101355, 582991, 1001218, 857464, 1032795, 1326380, 1175586, 740973, 1382870, 1281460, 958002, 635211, 1200820, 1155222, 521799, 1141997, 403827, 1269029, 1073338, 1096307, 1047449, 1289506, 1280725]),
  (42582211, [1114628, 593657, 1489919, 1244866, 1559373, 971229, 1452314, 534011, 1155484, 750184, 1498203, 1999210, 1173649, 1327642, 737266, 857666, 864127, 1018687, 1230686, 885025, 903976, 1157295, 764155, 1553693, 1969125, 1081654, 1172075, 1354279, 1567091, 1395380, 1625579, 739859, 753558, 925082, 1680411, 1481173]),
  (41500644, [1190478, 1240649, 886720, 1449166, 884132, 1219928, 1729971, 1359875, 881888, 1415975, 677576, 612360, 477912, 1433813, 1521204, 998517, 389852, 1109468, 1661816, 1212795, 1182161, 1149603, 1192455, 887475, 1681478, 1739572, 1277768, 1083051, 1387266, 919620, 1578221, 302706, 1411330, 1622989, 857918, 872936])
]
private def row9 : MatrixRow := [
  (41034159, [1211796, 1245027, 1024534, 1112493, 1165888, 1046429, 1003772, 1009366, 1120727, 1228201, 1034839, 1215521, 1145669, 900379, 1020960, 1491274, 923923, 1090942, 1142877, 1351414, 1147049, 1234608, 1080995, 1304983, 1226519, 1427901, 1051692, 1579451, 824415, 922543, 1145332, 1376296, 869416, 1153522, 1032659, 1170747]),
  (35801388, [38635, 762265, 863045, 858453, 1247415, 1162616, 955252, 1358802, 1362346, 1177377, 1751931, 821594, 1012662, 1086550, 512560, 978035, 773274, 916618, 1178333, 1035274, 715499, 1226235, 1233526, 953458, 733414, 1184941, 1125279, 526930, 1075031, 316994, 1188275, 1165957, 1153665, 1046471, 1202552, 1100124]),
  (43115206, [655514, 741053, 1334273, 1633796, 552922, 1152016, 1152033, 782650, 1107911, 1176407, 1205382, 1075926, 1532631, 988593, 1446587, 1462473, 1280487, 948280, 902524, 1402949, 1445159, 1065609, 965965, 1281628, 576625, 1121131, 1580474, 1045299, 1177763, 1643834, 1887651, 1303802, 1627739, 1371831, 626410, 1859879]),
  (41741452, [614489, 798429, 1346585, 1562665, 493328, 962427, 728697, 780648, 1034256, 1029581, 990125, 1140144, 1573912, 945478, 1452869, 1294306, 1312942, 1096981, 1135820, 1204764, 1654482, 1162000, 773767, 1121793, 589077, 1068633, 1503722, 1116240, 1143907, 1618696, 1838415, 1233834, 1632206, 1329041, 683533, 1773660]),
  (43290728, [1534235, 1697715, 1143446, 1411972, 1002329, 1103212, 1570356, 1301746, 1493656, 1555994, 1379699, 2062685, 1155825, 648688, 1385824, 1005799, 1156697, 687380, 1343937, 944605, 1865288, 1757501, 1206667, 1390308, 902593, 997263, 1391007, 689001, 1090670, 715885, 557222, 855109, 1529562, 538974, 1137282, 1080596]),
  (42548132, [1137796, 562799, 1545457, 1115160, 1587774, 943458, 1425397, 584533, 1088311, 702727, 1622469, 2104088, 1236677, 1212282, 860651, 903691, 943589, 1042564, 1258594, 858079, 928926, 1151373, 933105, 1401341, 2018706, 976223, 1224737, 1321228, 1358767, 1409093, 1676361, 606722, 742731, 1114385, 1649074, 1299264])
]
private def row10 : MatrixRow := [
  (40856106, [1221013, 1210602, 1028872, 979980, 1232772, 953454, 965020, 1043534, 1042378, 1265203, 1136942, 1063511, 1217958, 935489, 1051804, 1477685, 1109366, 995363, 1193591, 1315436, 1174118, 1276184, 1152475, 1339444, 1168843, 1422414, 975001, 1563809, 856888, 1035156, 1222025, 1194394, 779879, 1095090, 946833, 1213580]),
  (35775435, [195404, 799465, 989622, 740095, 1053056, 994087, 682672, 1469505, 1218076, 1127784, 1708323, 752753, 1056035, 1169258, 494341, 800292, 823395, 959139, 1360513, 937620, 882499, 1374718, 1079366, 989327, 651959, 1133384, 1234483, 540819, 1019640, 377867, 1103344, 1153082, 1071499, 1163530, 1400013, 1268470]),
  (42692008, [533643, 876930, 1211780, 1612512, 736967, 1246873, 796532, 655977, 1236190, 1055440, 1056664, 1179060, 1477600, 1045268, 1619658, 1422955, 1082722, 1304094, 1009772, 1298895, 1760843, 1136981, 681323, 1111949, 701786, 1002813, 1627401, 1109572, 1187611, 1552517, 1813920, 1330400, 1559700, 1307798, 621386, 1726476]),
  (39707132, [1332582, 1127271, 1186062, 1915992, 1517100, 1292399, 1088009, 1300654, 596845, 901156, 886702, 1390997, 838943, 1086903, 1211751, 734812, 1668038, 905764, 1157617, 1448376, 987002, 1444737, 975647, 277152, 952137, 1237667, 866305, 604949, 1436872, 1219063, 1274819, 1853283, 239007, 1055335, 878603, 816581]),
  (42841368, [1452220, 1671927, 1329376, 1519778, 1049434, 938123, 1485834, 1265767, 1489876, 1642362, 1317262, 1698707, 1202528, 558390, 1445892, 847340, 1144496, 618742, 1107558, 953680, 1861822, 1808225, 1274796, 1676216, 869892, 1094839, 1183438, 767847, 1307121, 788429, 650096, 854300, 1484300, 339135, 1155914, 985706])
]
private def row11 : MatrixRow := [
  (40340263, [1224603, 1199539, 1003464, 1075658, 1267303, 966589, 857028, 1096755, 1047228, 1215896, 1021058, 1093074, 1207787, 1070584, 1077169, 1358652, 909564, 1070375, 1018386, 1233626, 1276271, 1190098, 989681, 1401179, 1165766, 1430369, 1035963, 1595327, 878392, 953460, 1136695, 1297003, 880550, 1038463, 910488, 1146220]),
  (36576483, [192992, 1010679, 849685, 863042, 1335130, 1124890, 812579, 1212016, 1584820, 948339, 1826552, 802867, 997883, 1123575, 543098, 878966, 725333, 1126285, 1362419, 1198079, 693176, 1388752, 1118065, 943375, 643155, 1104285, 1302948, 654370, 1075280, 326072, 1231868, 1143783, 1166877, 1160275, 1160968, 944005]),
  (42555237, [953902, 640541, 555618, 1081618, 1258369, 1258217, 1220207, 783043, 856260, 1416797, 710071, 1439225, 1474767, 1245868, 759746, 1067900, 1226896, 1553442, 1076621, 1488477, 1263527, 980174, 2002407, 1045044, 737453, 1691648, 1653873, 1508533, 1545581, 1639396, 523189, 1059993, 1475491, 884633, 1752404, 724306]),
  (41456898, [1171929, 1304544, 1246433, 1876348, 1479043, 1318500, 1138785, 1329684, 640385, 1041175, 1072300, 1471042, 763904, 1237470, 1128347, 660926, 1743604, 1134168, 978701, 1471479, 1073180, 1400708, 839455, 349752, 994140, 1534736, 849763, 722912, 1479534, 1387098, 1318184, 1954659, 246694, 1259805, 896224, 941287])
]
private def row12 : MatrixRow := [
  (40775014, [1179423, 1137563, 1113934, 1022588, 1287689, 921204, 1119998, 1010605, 1083962, 1192040, 1038461, 1105697, 1225473, 1020412, 1040583, 1422455, 1001809, 974952, 1052690, 1323201, 1218930, 1183702, 1235462, 1365303, 1224772, 1478673, 1030641, 1513740, 750646, 948099, 1201555, 1320016, 872712, 1084123, 914278, 1157623]),
  (42091889, [1231438, 1276034, 989297, 1458821, 882921, 1127957, 1514503, 1591921, 811708, 1591994, 558710, 811778, 698861, 1365902, 1420941, 947208, 621190, 1301468, 1730472, 991249, 1190373, 1150953, 1120996, 922306, 1624067, 1792081, 1089665, 1166420, 1436627, 838758, 1815063, 332530, 1424441, 1614757, 836099, 812380]),
  (42537156, [866960, 968963, 510507, 969574, 1243770, 1166869, 1054201, 719015, 813942, 1529922, 717337, 1341252, 1387237, 1198968, 863635, 1186809, 1174800, 1803547, 1202750, 1338548, 1131300, 1175727, 1986374, 1171207, 743844, 1443664, 1604196, 1443535, 1588847, 1808639, 652401, 1174914, 1362568, 860037, 1787704, 543593])
]
private def row13 : MatrixRow := [
  (41567189, [1225661, 1196959, 1429172, 1045270, 1212248, 799173, 1018945, 1169879, 1207465, 1242843, 1087342, 874366, 1223035, 915135, 889621, 1054129, 1252621, 1248913, 1115794, 1189690, 1238202, 1401516, 1176883, 1271502, 1406178, 1420681, 1243990, 1438528, 842882, 1077426, 1031160, 1336057, 980322, 1160734, 1007004, 1135863]),
  (37571497, [170236, 856015, 1231678, 626566, 1314038, 1199921, 1018539, 1658817, 1121548, 964671, 1632469, 1097641, 913900, 1378192, 571440, 1057348, 756208, 1537719, 877257, 1470726, 951821, 1264985, 1109658, 1478860, 730265, 1104167, 1016431, 466436, 1223578, 372741, 1044347, 945702, 1175071, 1087595, 831395, 1313516])
]
private def row14 : MatrixRow := [
  (41668440, [1269193, 1148760, 1329610, 1179225, 1202546, 936118, 871175, 1199666, 1098407, 1286033, 920510, 1046403, 1313830, 961652, 829847, 1116041, 1158715, 1154809, 1169815, 1228822, 1095777, 1358328, 1259791, 1239786, 1452498, 1328690, 1251842, 1370155, 732190, 901382, 1100745, 1354003, 1154950, 1331848, 1080139, 1235139])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape :
    s105Meta points zeroWeights zeroWeights shifts wK bK hits 1048576 36 certificate = true := by
  decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits 1099511627776 1143097 47040147050724
      certificate 0 2 = true := by
  decide
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits 1099511627776 1143097 47040147050724
      certificate 2 3 = true := by
  decide
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits 1099511627776 1143097 47040147050724
      certificate 5 10 = true := by
  decide

private theorem maskSpec (i : Fin 25) :
    (0x001ffeb : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x001ffeb : Nat).testBit i.val = true ↔ i.val ∈ points) i

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x001ffeb : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x001ffeb : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x001ffeb : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x001ffeb : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_slices3 points zeroWeights zeroWeights shifts wK bK hits 1048576 1143097
    36 certificate certificateShape certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  intro k hk hpos
  have hz : getDNat zeroWeights k = 0 :=
    (by decide : ∀ i : Fin 12, getDNat zeroWeights i.val = 0) ⟨k, hk⟩
  omega

end PuritySupport1FFEBProof

end PuritySupport151FFE71FFEB

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport151FFE71FFEB.PuritySupport1FFE7Proof.bound ψ hψ hmask
  · exact PuritySupport151FFE71FFEB.PuritySupport1FFEBProof.bound ψ hψ hmask
