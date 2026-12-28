import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Credit: PythonProgrammer77 (15点に合わせて調整した平方和検証器の原著者)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/95f6b96ded34feae8f0fc96bc9132800390f4f41/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean (PR #386645)

namespace PuritySupport15BfffFdff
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

namespace PuritySupportBFFFProof

-- 各点は 5 * 行 + 列 で表し、辞書順に並べる。
private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]
private def zeroWeights : List Nat := List.replicate 12 0
private def wK : List Nat := List.replicate 12 40000
private def bK : List Nat := List.replicate 12 20000
private def shifts : List (List Nat) := [
  [11, 0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 7],
  [0, 11, 0, 1, 1, 6, 2, 3, 4, 5, 11, 7, 8, 9, 8],
  [1, 0, 11, 0, 1, 5, 6, 2, 3, 4, 10, 11, 7, 8, 9],
  [1, 1, 0, 11, 0, 4, 5, 6, 2, 3, 9, 10, 11, 7, 10],
  [0, 1, 1, 0, 11, 3, 4, 5, 6, 2, 8, 9, 10, 11, 11],
  [2, 6, 5, 4, 3, 11, 0, 1, 1, 0, 2, 3, 4, 5, 7],
  [3, 2, 6, 5, 4, 0, 11, 0, 1, 1, 6, 2, 3, 4, 11],
  [4, 3, 2, 6, 5, 1, 0, 11, 0, 1, 5, 6, 2, 3, 10],
  [5, 4, 3, 2, 6, 1, 1, 0, 11, 0, 4, 5, 6, 2, 9],
  [6, 5, 4, 3, 2, 0, 1, 1, 0, 11, 3, 4, 5, 6, 8],
  [7, 11, 10, 9, 8, 2, 6, 5, 4, 3, 11, 0, 1, 1, 2],
  [8, 7, 11, 10, 9, 3, 2, 6, 5, 4, 0, 11, 0, 1, 6],
  [9, 8, 7, 11, 10, 4, 3, 2, 6, 5, 1, 0, 11, 0, 5],
  [10, 9, 8, 7, 11, 5, 4, 3, 2, 6, 1, 1, 0, 11, 4],
  [7, 8, 9, 10, 11, 7, 11, 10, 9, 8, 2, 6, 5, 4, 11]
]
private def hits : List (List (Nat × Nat × Nat × Nat)) := [
  [(5, 10, 14, 20000), (5, 10, 14, 20000), (7, 13, 14, 20000), (7, 13, 14, 20000), (8, 12, 14, 20000), (8, 12, 14, 20000), (9, 11, 14, 20000), (9, 11, 14, 20000), (5, 10, 14, 20000), (1, 11, 14, 20000), (2, 12, 14, 20000), (3, 13, 14, 20000), (3, 13, 14, 20000), (2, 12, 14, 20000), (1, 11, 14, 20000), (5, 10, 14, 20000), (9, 11, 14, 20000), (1, 11, 14, 20000), (1, 11, 14, 20000), (9, 11, 14, 20000), (8, 12, 14, 20000), (2, 12, 14, 20000), (2, 12, 14, 20000), (8, 12, 14, 20000), (7, 13, 14, 20000), (3, 13, 14, 20000), (3, 13, 14, 20000), (7, 13, 14, 20000)],
  [(6, 10, 14, 20000), (6, 10, 14, 20000), (8, 13, 14, 20000), (8, 13, 14, 20000), (9, 12, 14, 20000), (9, 12, 14, 20000), (5, 11, 14, 20000), (5, 11, 14, 20000), (5, 11, 14, 20000), (5, 11, 14, 20000), (9, 12, 14, 20000), (2, 13, 14, 20000), (4, 10, 14, 20000), (4, 10, 14, 20000), (2, 13, 14, 20000), (9, 12, 14, 20000), (8, 13, 14, 20000), (2, 13, 14, 20000), (2, 13, 14, 20000), (8, 13, 14, 20000), (6, 10, 14, 20000), (4, 10, 14, 20000), (4, 10, 14, 20000), (6, 10, 14, 20000)],
  [(7, 10, 14, 20000), (7, 10, 14, 20000), (9, 13, 14, 20000), (9, 13, 14, 20000), (5, 12, 14, 20000), (5, 12, 14, 20000), (6, 11, 14, 20000), (6, 11, 14, 20000), (5, 12, 14, 20000), (5, 12, 14, 20000), (9, 13, 14, 20000), (9, 13, 14, 20000), (8, 14, 14, 20000), (3, 10, 14, 20000), (4, 11, 14, 20000), (4, 11, 14, 20000), (3, 10, 14, 20000), (8, 14, 14, 20000), (7, 10, 14, 20000), (3, 10, 14, 20000), (3, 10, 14, 20000), (7, 10, 14, 20000), (6, 11, 14, 20000), (4, 11, 14, 20000), (4, 11, 14, 20000), (6, 11, 14, 20000)],
  [(8, 10, 14, 20000), (8, 10, 14, 20000), (5, 13, 14, 20000), (5, 13, 14, 20000), (6, 12, 14, 20000), (6, 12, 14, 20000), (7, 11, 14, 20000), (7, 11, 14, 20000), (5, 13, 14, 20000), (5, 13, 14, 20000), (8, 10, 14, 20000), (8, 10, 14, 20000), (7, 11, 14, 20000), (4, 12, 14, 20000), (4, 12, 14, 20000), (7, 11, 14, 20000), (6, 12, 14, 20000), (4, 12, 14, 20000), (4, 12, 14, 20000), (6, 12, 14, 20000)],
  [(9, 10, 14, 20000), (9, 10, 14, 20000), (6, 13, 14, 20000), (6, 13, 14, 20000), (7, 12, 14, 20000), (7, 12, 14, 20000), (8, 11, 14, 20000), (8, 11, 14, 20000), (9, 10, 14, 20000), (9, 10, 14, 20000), (8, 11, 14, 20000), (8, 11, 14, 20000), (7, 12, 14, 20000), (7, 12, 14, 20000), (6, 13, 14, 20000), (6, 13, 14, 20000)],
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
  (32808302, [944775, 1041048, 1431742, 1017972, 1255829, 1112822, 867210, 745360, 1017401, 1053459, 1122067, 1235408, 1066224, 1172492, 1410298, 1201413, 1151611, 1415641, 1250850, 1089172, 1095679, 955161, 1473265, 1419389, 1358465, 1469856, 1167973, 1265720]),
  (31632162, [852289, 1411099, 640495, 1512475, 970534, 719371, 1156158, 1692727, 464032, 590968, 1084749, 902527, 695182, 1312927, 1227057, 788718, 1126280, 976823, 807996, 1212707, 1543978, 2002445, 1571699, 1535611, 839751, 1648500, 1505719, 839345]),
  (34988398, [1465140, 1365191, 1398186, 1132807, 1323118, 521485, 1754061, 1633345, 1443477, 1732961, 689173, 274941, 1771413, 1204572, 1143737, 1694735, 855347, 1682655, 826368, 975042, 1225879, 1144672, 1291504, 1161481, 1339878, 1451975, 1051821, 1433434]),
  (34675533, [1411271, 1421821, 1253208, 1229569, 1425148, 573539, 1761190, 1661794, 1391909, 1675923, 779384, 355067, 1815853, 1161267, 971278, 1703446, 993435, 1598267, 692254, 646374, 1209169, 981860, 1382223, 1194915, 1597462, 1407733, 986236, 1393938]),
  (31187275, [936239, 1470520, 631535, 1498403, 1033940, 644272, 1071870, 1610864, 511315, 475086, 1127245, 832509, 678629, 1212460, 1251541, 767899, 1204809, 987908, 763541, 1225541, 1627805, 1933773, 1604675, 1254568, 912809, 1675200, 1389345, 852974]),
  (30697266, [838364, 1106533, 1205505, 751986, 1841400, 1261973, 896684, 743320, 1777351, 653617, 563293, 1593802, 1395723, 1413318, 1039327, 1548496, 585862, 436841, 817665, 952960, 1354917, 1981538, 1000600, 870353, 1070104, 834604, 798837, 1362293]),
  (30929843, [1646544, 1456760, 543460, 1332000, 1007363, 1015191, 922520, 512423, 1520435, 566299, 1387641, 767591, 1291073, 1266266, 1381685, 751839, 944471, 1499100, 1625866, 596668, 1409836, 942323, 140523, 898830, 1520054, 980226, 1777956, 1224900]),
  (30808406, [1537179, 1098053, 1583243, 601418, 1362204, 1312056, 837766, 1530942, 729200, 651784, 1197135, 1167564, 1509792, 1019612, 680295, 1063955, 1767427, 1674911, 1246288, 821722, 661345, 1525702, 1043146, 1413648, 1273692, 294480, 851035, 352812]),
  (36467559, [1161430, 1593310, 1411999, 1009355, 641436, 1365832, 1282314, 1581094, 1623061, 1138690, 551552, 1499922, 1105907, 1410124, 1310062, 897280, 1533638, 1342522, 1992968, 1937217, 1142155, 1343359, 1623986, 693613, 1172156, 681225, 1687631, 1733721]),
  (36793693, [1302159, 1282614, 996883, 1224159, 1542064, 1960032, 1297529, 1823196, 586513, 1490642, 1841369, 1627639, 1605340, 1462920, 1390467, 1173127, 979232, 759496, 1817827, 883878, 939286, 1293500, 724048, 1326313, 1124924, 1741887, 969309, 1627340]),
  (33597056, [1514695, 465765, 590303, 1424908, 1788509, 1460559, 1135837, 870109, 1309695, 1923598, 852841, 1544552, 663282, 1375818, 732315, 1191309, 1963881, 1562502, 911157, 1256587, 1429384, 1083271, 960495, 1126437, 722523, 1269436, 1436476, 1030812]),
  (33366990, [979379, 1307370, 1863125, 1364369, 982172, 1393718, 1349179, 1277548, 2080381, 1520341, 1882471, 995095, 21066, 774688, 931991, 1008725, 933488, 1036963, 1275147, 1031807, 1235510, 1508766, 987505, 1304160, 1449160, 1177030, 856661, 839175]),
  (32033381, [724302, 582094, 1396741, 1562907, 1512867, 1520105, 1841937, 1092077, 961329, 546985, 1738501, 727963, 1256498, 1469980, 1073286, 1388070, 1018043, 853756, 950641, 1579172, 1365682, 372965, 1327674, 1074992, 995456, 384547, 1518226, 1196585]),
  (28803973, [1925680, 949104, 515545, 1082533, 967711, 1148557, 887267, 752923, 1034057, 1206202, 1253850, 891364, 1088489, 153434, 537566, 1251859, 660160, 648842, 1465801, 1311663, 645149, 987662, 1809448, 1280721, 843976, 979718, 1052889, 1471803]),
  (32405045, [1406725, 192454, 219527, 912881, 1578508, 1508637, 1184477, 1231197, 1462580, 1682040, 958715, 1587259, 580958, 1135793, 1348978, 1426275, 1840627, 1807847, 562827, 1584962, 1243820, 942049, 862208, 739492, 859016, 1570580, 1236436, 738177])
]
private def row1 : MatrixRow := [
  (32963866, [1014016, 989969, 1505587, 1069798, 1154342, 1080476, 1001311, 797233, 1118252, 937287, 1152215, 1247815, 1139519, 1055304, 1448312, 1167322, 1329400, 1369076, 1256663, 1073290, 1002952, 954356, 1465235, 1363088, 1224352, 1549527, 1212580, 1284589]),
  (31365376, [1051570, 1535106, 764520, 1309699, 1148805, 664083, 1039319, 1743052, 399884, 511110, 1144871, 877186, 654152, 1200200, 1241081, 860768, 1264122, 987883, 694343, 1240120, 1638215, 1887137, 1592024, 1373343, 850303, 1580400, 1415648, 696432]),
  (34172962, [1372864, 1244477, 1231518, 1245957, 1349348, 436066, 1652981, 1604050, 1521788, 1699190, 654056, 351287, 1781193, 1259938, 942070, 1573468, 753678, 1668345, 820256, 698071, 1278190, 1004252, 1211179, 1233517, 1536401, 1527302, 1108392, 1413128]),
  (34558077, [1392878, 1318527, 1294629, 1245819, 1441861, 429404, 1658756, 1572153, 1475680, 1727737, 683978, 409112, 1868353, 1206491, 1066214, 1794944, 857183, 1522314, 766094, 852947, 1317593, 1073691, 1197110, 1277252, 1321306, 1520276, 899389, 1366386]),
  (36131749, [1174600, 1272138, 902838, 1239177, 1489677, 1960911, 1225999, 1860895, 696271, 1497366, 1675329, 1581552, 1543075, 1609245, 1604836, 1250103, 779305, 812973, 1766395, 906312, 588911, 1196444, 645267, 1558137, 1040049, 1618318, 1185342, 1450284]),
  (30890602, [977292, 1099027, 1330120, 868123, 1567454, 1312312, 786747, 595480, 1915926, 650407, 659872, 1740173, 1550561, 1438402, 1126669, 1448397, 554098, 480796, 747780, 960181, 1254246, 1999580, 1174452, 901787, 779481, 956331, 909466, 1105442]),
  (30669282, [1690904, 1296133, 628789, 1154618, 870820, 1112668, 873509, 499809, 1376675, 689243, 1426969, 701141, 1333931, 1437968, 1504635, 497513, 928381, 1517514, 1602142, 624941, 1699732, 988018, 363611, 674411, 1419086, 1033189, 1607362, 1115570]),
  (31060490, [1553207, 1131110, 1491966, 768381, 1177971, 1369438, 987753, 1566196, 729232, 715786, 1139054, 1307743, 1559611, 858552, 617886, 1171214, 1944202, 1526259, 1222889, 522927, 830918, 1403228, 1135914, 1272250, 1584617, 304084, 697022, 471080]),
  (35785022, [989281, 1611083, 1302537, 851826, 787058, 1304055, 1288767, 1809173, 1581684, 1139737, 497833, 1473082, 1118432, 1086930, 1182859, 976481, 1476192, 1324072, 1924060, 2000286, 1295885, 1257397, 1454212, 589347, 1241568, 752126, 1683782, 1785277]),
  (29479185, [1029372, 1785504, 1268717, 886488, 730413, 1133427, 2069706, 524839, 759299, 1214782, 867134, 1645161, 811616, 1528747, 577001, 596320, 938538, 1150035, 826160, 1360724, 870344, 783494, 736123, 1331815, 1102367, 1264411, 476221, 1210427]),
  (32681456, [1226238, 600009, 478762, 926207, 1748098, 1778659, 1371795, 921725, 1315850, 1691898, 1107661, 1305327, 566747, 1234795, 926092, 1359105, 1888321, 1655604, 606891, 1141842, 1334901, 1043327, 1088881, 775120, 499513, 1308070, 1586187, 1193831]),
  (32896949, [1088278, 1586695, 1722823, 1833149, 1208828, 1677091, 782170, 1194219, 1883221, 1542998, 1732493, 744415, 257141, 786179, 823299, 925913, 856293, 1124469, 1001411, 1112438, 773207, 1391833, 1190514, 1016932, 1594122, 1154838, 1024963, 867017]),
  (31966590, [967919, 381451, 1290461, 1687433, 1477889, 1236689, 1455496, 1334675, 1103560, 499199, 1508398, 955168, 1260263, 1699525, 1014458, 1222441, 854365, 924677, 1028048, 1830626, 1486273, 226128, 1358214, 1235533, 1371444, 434492, 1130323, 991442]),
  (34144194, [691528, 1706704, 1766031, 1602020, 977525, 1053014, 879580, 1030719, 2095387, 1936409, 2223488, 863258, 261524, 1162395, 1007708, 1416071, 1257003, 925015, 1308225, 1142611, 1076384, 1475736, 1183656, 1123562, 1385869, 1046963, 1028926, 516883])
]
private def row2 : MatrixRow := [
  (32945422, [1126772, 1089931, 1505976, 992241, 1200066, 1093179, 904785, 708291, 1057806, 995955, 1252475, 1205628, 1121262, 1105979, 1538771, 1171802, 1244253, 1428852, 1219913, 1142986, 1123525, 913503, 1385693, 1346213, 1156187, 1519965, 1155415, 1237998]),
  (31501050, [912111, 1504016, 683450, 1472580, 1025782, 642116, 1168626, 1560423, 574821, 426380, 993044, 936986, 665855, 1243617, 1368051, 1080647, 1184234, 893021, 711191, 1299397, 1544833, 2002621, 1563607, 1456992, 824543, 1652208, 1389089, 720809]),
  (35120524, [1443932, 1302182, 1332828, 1162854, 1295673, 605696, 1789123, 1701773, 1373477, 1775342, 877853, 388937, 1808033, 1160206, 1252451, 1785703, 769905, 1647525, 751709, 908556, 1285354, 1087697, 1246518, 1162730, 1346014, 1540266, 942887, 1375300]),
  (35210346, [1096535, 1567536, 1493744, 878668, 508093, 1295178, 1125764, 1724392, 1610427, 1059518, 416777, 1524447, 1211839, 1248172, 1100112, 973448, 1440702, 1263828, 2015663, 1902939, 1236743, 1137892, 1501043, 706856, 951257, 936804, 1731489, 1550480]),
  (36517330, [1123874, 1086059, 885885, 1170269, 1304360, 1947708, 1412195, 1688355, 658304, 1576199, 1836975, 1545932, 1643552, 1757143, 1641131, 1011800, 831528, 759153, 1823445, 901028, 699948, 1592682, 899741, 1418010, 1163494, 1623397, 1070462, 1444701]),
  (31101751, [895559, 1166554, 1282986, 1012425, 1641235, 1390794, 829683, 585070, 1798389, 732940, 514614, 1665449, 1616203, 1264826, 1193632, 1591201, 859396, 331031, 792629, 763430, 1471321, 1776914, 1169696, 751111, 1055492, 983832, 685806, 1279533]),
  (30005904, [1500606, 1199878, 601587, 1237391, 750616, 942650, 891221, 771837, 1265400, 647998, 1503060, 885114, 1178190, 1303630, 1156623, 847379, 804687, 1612555, 1405751, 490721, 1631464, 1135566, 168570, 449177, 1498146, 1012095, 1776544, 1337448]),
  (30642710, [1359837, 1200872, 1420780, 591757, 1375576, 1330336, 885039, 1467056, 721929, 784214, 1114768, 1149199, 1493128, 971353, 776036, 1244448, 1796372, 1674378, 1298746, 702019, 571145, 1394950, 1068663, 1381408, 1461932, 202322, 886416, 318031]),
  (29543550, [1436181, 1033187, 224423, 731264, 853675, 1168705, 1185209, 728016, 1143534, 1213210, 1409490, 800132, 1049299, 343973, 686184, 1339228, 976956, 611387, 1344687, 1058989, 842198, 990129, 1831565, 1609990, 985589, 781823, 1262592, 1901935]),
  (28817148, [1131775, 1908004, 1209963, 1241061, 979061, 1233870, 1625774, 540570, 578312, 1216713, 942648, 1605756, 1054217, 1313001, 409513, 574730, 648798, 1314747, 534596, 1452237, 440057, 772980, 852885, 903257, 1132940, 1270098, 782630, 1146955]),
  (32389323, [1412518, 328595, 278230, 1088295, 1600968, 1435349, 1023188, 1139183, 1673719, 1595408, 829732, 1482421, 637113, 1690705, 813343, 1123020, 1777992, 1631474, 810822, 1306338, 1193409, 867218, 1213684, 1001255, 945145, 1461782, 1200639, 827778]),
  (34779220, [1002005, 1561136, 1714729, 2007986, 875460, 1291606, 872541, 1104203, 1952144, 1682555, 1939625, 922064, 350574, 1038459, 806310, 1230617, 1432015, 1051594, 1190559, 1097314, 1119716, 1524097, 1022372, 1458547, 1464023, 1027104, 985876, 1053989]),
  (31948308, [888650, 264536, 1627389, 1772149, 1538509, 1381870, 1716770, 1223472, 929931, 526813, 1502877, 829815, 1412287, 1338248, 974129, 1257862, 813256, 667744, 1101822, 1916328, 1762068, 141764, 1128429, 1317042, 1245697, 497166, 1361956, 809729])
]
private def row3 : MatrixRow := [
  (33016101, [979127, 1037590, 1480903, 1090411, 1212283, 1186324, 940053, 729302, 1022042, 1081533, 1190809, 1155107, 1196499, 1058615, 1400615, 1143772, 1267721, 1364577, 1341654, 1115817, 1102101, 961152, 1423459, 1399698, 1201665, 1639398, 1091698, 1202176]),
  (31401983, [806082, 1505316, 722735, 1407566, 989637, 735785, 1135223, 1695549, 478317, 607046, 1000762, 812182, 655080, 1230233, 1236676, 790217, 1260115, 945308, 798268, 1311797, 1619196, 1894171, 1734001, 1282941, 848239, 1599883, 1497510, 802148]),
  (30920790, [1441699, 946952, 1417019, 615836, 1190346, 1394362, 1047374, 1509945, 830571, 612539, 1180425, 1057368, 1501256, 1121523, 908673, 1013130, 1993546, 1634401, 1286906, 661912, 661559, 1585301, 1128110, 1376366, 1456142, 267387, 624868, 455274]),
  (36813620, [1077868, 1785800, 1406893, 1100822, 789798, 1348916, 1317757, 1648852, 1624279, 1180792, 507136, 1647382, 1333703, 1050846, 1141166, 890550, 1665823, 1291275, 2048049, 1781440, 1459390, 1072588, 1624438, 658361, 1208607, 832097, 1562288, 1756704]),
  (35638508, [1153409, 1114370, 861741, 1147930, 1416969, 1949591, 1250240, 1994187, 490216, 1529087, 1787352, 1581411, 1500521, 1488940, 1380100, 1213706, 670420, 859063, 1695976, 946144, 804877, 1478915, 688386, 1205491, 1158418, 1631315, 1046413, 1593320]),
  (31428297, [838158, 1391741, 1166172, 866440, 1788998, 1478045, 800650, 538588, 1805796, 628441, 496977, 1515021, 1398266, 1517040, 1144524, 1768165, 658250, 519561, 871705, 905566, 1266463, 1794811, 1128781, 980989, 1108305, 891895, 834176, 1324773]),
  (31041221, [1771495, 1358762, 715170, 1217890, 876930, 1040573, 779682, 612103, 1501636, 514556, 1575785, 798289, 1410497, 1294887, 1268080, 592419, 859567, 1587174, 1492670, 794112, 1481555, 1093019, 257172, 710248, 1303600, 1224627, 1853613, 1055110]),
  (31689134, [1069387, 465766, 1519003, 1911611, 1691400, 1436556, 1594395, 1098670, 841849, 520359, 1400647, 821708, 1283923, 1315667, 961670, 1259964, 656717, 889917, 1120906, 1843275, 1166990, 477351, 1284079, 1023924, 1268373, 503335, 1372364, 889328]),
  (28748437, [1797818, 829140, 286955, 682047, 715741, 881740, 769512, 1084898, 1451614, 933357, 1383776, 957375, 920820, 643654, 687998, 1261858, 799453, 757193, 1368794, 1394096, 789275, 759068, 1701170, 1615217, 899723, 928312, 797922, 1649911]),
  (31283346, [1177914, 1874899, 1187685, 1388160, 749644, 905593, 1802133, 405377, 710910, 1349513, 1251016, 1771457, 1165670, 1573833, 585171, 673639, 1309222, 1253077, 634716, 1497809, 807635, 969251, 675822, 1366378, 1066821, 1052817, 626540, 1450644]),
  (32429974, [1360292, 261968, 640896, 945617, 1793181, 1617730, 1553533, 1026154, 1385479, 1770887, 734510, 1566686, 356252, 1139762, 830123, 1042205, 1577822, 1657609, 993936, 1114688, 1538414, 1186424, 1019964, 1025762, 766005, 1339921, 1263786, 920368]),
  (28746791, [1955397, 908672, 424015, 719138, 365930, 1143297, 986480, 632165, 862641, 1591936, 1169678, 870585, 941697, 545540, 1170964, 1474803, 795429, 379742, 1207903, 976488, 928607, 835104, 1948331, 1633963, 851802, 519879, 1342172, 1564433])
]
private def row4 : MatrixRow := [
  (32488842, [979782, 988851, 1532414, 1075270, 1133863, 1148013, 872397, 797292, 1044017, 1010135, 1110533, 1193488, 1188294, 1058625, 1438330, 1087996, 1258248, 1413251, 1171079, 1041547, 1057503, 898724, 1422756, 1430827, 1239304, 1525982, 1177274, 1193047]),
  (31080648, [1666325, 1430695, 626995, 1341209, 952337, 1030014, 882876, 634124, 1349205, 629732, 1459448, 907988, 1395423, 1159860, 1296950, 701655, 924499, 1532320, 1585352, 493455, 1757874, 909916, 342085, 523372, 1571236, 1129622, 1640641, 1205440]),
  (30649166, [1303683, 1100443, 1313435, 567530, 1246565, 1272709, 931328, 1697008, 694803, 746237, 1140351, 1223553, 1441385, 1035137, 668574, 1218901, 1770522, 1696294, 1144018, 589597, 724168, 1542844, 1115603, 1318102, 1645578, 176484, 809682, 514632]),
  (36198020, [1000067, 1720598, 1393347, 992405, 795194, 1209744, 1233378, 1616872, 1635007, 1140412, 399915, 1516149, 1185942, 1191354, 1252389, 1117146, 1526798, 1353054, 1986866, 1957085, 1054113, 1145567, 1412492, 819771, 1153174, 804059, 1907155, 1677967]),
  (36054398, [1166078, 1162594, 905538, 1005132, 1448721, 1938607, 1178563, 1869535, 702001, 1453926, 1831677, 1560240, 1662318, 1580180, 1327122, 1031272, 710603, 799880, 1792327, 1046517, 787222, 1399033, 764701, 1533301, 1057399, 1809692, 1129590, 1400629]),
  (31662571, [1042132, 1164306, 1309986, 875828, 1550564, 1420970, 840759, 501740, 1795378, 603236, 706658, 1501827, 1531674, 1542763, 1241330, 1673987, 921936, 370361, 811891, 913780, 1386572, 1963151, 1236058, 839174, 855039, 992475, 754958, 1314038]),
  (33449793, [979816, 1522966, 1517940, 1525841, 1095536, 1206800, 785472, 1348821, 2235414, 1449772, 2011029, 896559, 172186, 1251877, 922430, 1056933, 1137282, 1066029, 1133024, 1086123, 1004018, 1203829, 1303239, 1167710, 1634056, 1048397, 762867, 923827]),
  (33956767, [1203185, 452382, 1601056, 2046095, 1408272, 1053296, 1625614, 1010580, 830583, 700578, 1699951, 1097077, 1411649, 1539029, 862256, 1448313, 1180091, 852959, 1230281, 1787562, 1588499, 677774, 1146357, 1370753, 1115797, 485421, 1394819, 1136538]),
  (29943213, [1716063, 819841, 497175, 730593, 764178, 1189967, 1478625, 804183, 1248179, 1122562, 1166243, 1149791, 813177, 150906, 784537, 1309234, 638853, 812193, 1618717, 1143321, 1020872, 1167434, 1744109, 1744058, 942868, 904402, 943818, 1517314]),
  (28742316, [644988, 1913096, 1029919, 917611, 790518, 1220376, 1841775, 568061, 767360, 1120607, 1186337, 1319535, 1002844, 1547708, 583803, 702178, 1073067, 1307292, 535895, 1244191, 602235, 702052, 751146, 1041266, 836266, 1150877, 788294, 1553019]),
  (28530141, [1085260, 1852253, 1266858, 1150021, 830124, 867503, 1929177, 472075, 583591, 1259782, 753440, 1626448, 954699, 1352701, 664455, 480072, 1078319, 860175, 595852, 1594519, 399710, 770866, 601013, 942246, 1500274, 1380936, 499488, 1178284])
]
private def row5 : MatrixRow := [
  (31986885, [961878, 864565, 1572296, 1168148, 1181243, 843737, 786785, 872463, 964335, 1127884, 1223925, 1337840, 1007104, 1015764, 1363152, 1140621, 1202289, 1427889, 1232531, 1080763, 1078379, 1046965, 1209559, 1273832, 1101117, 1350927, 1115506, 1435388]),
  (30571235, [953676, 1460742, 693961, 1498365, 1213846, 612674, 1470791, 1685072, 699049, 472053, 878566, 1078066, 431549, 953654, 1553112, 765573, 1183204, 902422, 1099874, 987580, 1698663, 1567571, 1341654, 1574600, 563122, 1434189, 1121766, 675841]),
  (32684114, [1291958, 1139863, 1368143, 1231658, 1176529, 514280, 1815792, 1597294, 1483480, 1751155, 852930, 156344, 1812504, 1081741, 1221411, 1418620, 922659, 1614862, 779002, 673356, 966104, 1148091, 1235897, 986240, 734047, 1233170, 920246, 1556738]),
  (33171127, [1637142, 1285065, 1564063, 1297289, 1615008, 505672, 1665416, 1650950, 1458115, 1761193, 770892, 292869, 1740188, 1069873, 1236135, 1183246, 687812, 1561242, 817038, 868039, 955158, 957066, 1250262, 917493, 893729, 1244823, 886799, 1398550]),
  (30957040, [990281, 1586848, 531373, 1603069, 1427601, 538509, 970698, 1887973, 737918, 525692, 1093131, 1114043, 578361, 1142904, 1542182, 649744, 1252905, 903605, 773459, 1105942, 1509505, 1450936, 1597132, 1410090, 669086, 1355301, 1209511, 799241]),
  (29708287, [814935, 1020000, 1028847, 777767, 1589825, 1318127, 698891, 739638, 1708751, 851215, 549997, 1463147, 1329663, 1266551, 1437357, 1626545, 714707, 510532, 707753, 1222725, 1226427, 1792596, 834772, 767458, 968132, 872082, 613109, 1256738]),
  (29665183, [1365883, 1444611, 617953, 1280401, 821295, 701077, 767537, 487533, 1391207, 1028753, 1611792, 813529, 1331550, 1293597, 1337351, 966124, 996787, 1301333, 1713373, 636741, 1412760, 925287, 294461, 459602, 1219923, 1007987, 1735350, 701386]),
  (29611497, [1347645, 885085, 1599608, 639303, 1160346, 1314503, 847478, 1510894, 797335, 870398, 1051145, 1002349, 1604143, 804847, 731847, 934024, 1796244, 1378539, 1230104, 905144, 907603, 1346936, 728685, 1579039, 1236425, 289081, 838341, 274406]),
  (34282168, [1174430, 1595577, 1429590, 708743, 460961, 1262914, 1038756, 1658453, 1352587, 1455817, 506767, 1419397, 994492, 1264148, 1470351, 1079840, 1415504, 1014248, 1704359, 1706336, 1407765, 949780, 1482245, 795081, 1016814, 491810, 1757527, 1667876]),
  (33420780, [1393023, 478824, 653663, 1138043, 1723488, 1746141, 1332820, 745713, 1303580, 1997003, 715424, 1390024, 730505, 1377087, 765705, 1107995, 1937628, 1563064, 825310, 1029181, 1495688, 1060026, 1298662, 935148, 739691, 1509049, 1692501, 735794])
]
private def row6 : MatrixRow := [
  (31333509, [760192, 860716, 1430475, 1126307, 1112494, 1002968, 933588, 882612, 1002835, 1040306, 1191245, 1240226, 1060737, 1020224, 1355569, 1101561, 1205597, 1406784, 1209329, 894679, 1024345, 959199, 1313580, 1220116, 1094816, 1295941, 1102425, 1484643]),
  (30162304, [933366, 1691787, 704663, 1779165, 1541089, 692552, 1000473, 1714567, 475453, 514313, 846721, 860799, 645226, 932531, 1320456, 607465, 1171405, 846351, 885246, 1121688, 1410662, 1480810, 1502832, 1314147, 623059, 1376497, 1290017, 878964]),
  (33321357, [1678634, 1174744, 1349124, 1047801, 1503756, 245973, 1524196, 1854543, 1749064, 1631217, 838162, 427798, 1564206, 1488382, 1112634, 1389143, 764825, 1521916, 928792, 886812, 963402, 826033, 1204410, 1155897, 948432, 1402824, 789030, 1349607]),
  (34549248, [1595168, 1168776, 1596432, 1358246, 1404890, 241509, 1788729, 1538998, 1605037, 1801223, 963844, 428914, 1816664, 1261134, 1246507, 1326238, 1063405, 1482386, 790634, 895821, 1140892, 1223235, 1060930, 1224149, 850479, 1245631, 901303, 1528074]),
  (34892830, [889432, 1361037, 979271, 1290494, 1439261, 1550668, 1137629, 1604353, 602930, 1866197, 1902962, 1584250, 1545348, 1376836, 1395729, 1449689, 875669, 617671, 1996810, 937040, 702813, 1265791, 649722, 1244089, 845349, 1496400, 1203785, 1081605]),
  (29423816, [711955, 827464, 1423003, 719416, 1461091, 1442522, 798109, 789445, 1849126, 797082, 591907, 1477410, 1713698, 1079123, 1116300, 1213618, 555007, 295667, 701840, 1095354, 1561695, 1634522, 850029, 1033240, 784007, 997413, 947600, 956173]),
  (29218422, [1873234, 1344818, 691776, 1157456, 556722, 1043832, 751067, 616758, 1268806, 925199, 1332329, 785519, 1126053, 1388197, 1639152, 827743, 953595, 1069761, 1340603, 420534, 1423385, 714922, 395407, 660330, 1212265, 786217, 1767102, 1145640]),
  (29147705, [1463107, 974926, 1600485, 757223, 1163145, 1091937, 1088283, 1466136, 610563, 846717, 966591, 1194600, 1417677, 811625, 829341, 1002984, 2021875, 1127456, 1212165, 736125, 492598, 1340495, 809805, 1022665, 1552082, 486418, 708828, 351853]),
  (29596343, [900424, 2043480, 1114697, 827518, 679400, 1224658, 1597405, 446634, 586271, 1426908, 1073076, 1502054, 1096792, 1603533, 631349, 722779, 784554, 1508451, 496813, 1631432, 1122924, 695125, 728663, 1402297, 977580, 1119540, 549840, 1102146])
]
private def row7 : MatrixRow := [
  (32014856, [951677, 871157, 1481080, 1038838, 1156240, 918067, 791960, 960492, 1066263, 1057251, 1257199, 1285271, 1027516, 1139055, 1442592, 1139527, 1112864, 1407046, 1232335, 1112145, 1036543, 950867, 1347754, 1247540, 1198744, 1420034, 1024782, 1340017]),
  (32075916, [1087410, 1522000, 699282, 1949867, 1389816, 522834, 1039426, 1552920, 657292, 733962, 1026310, 1107240, 799798, 1037723, 1522721, 544999, 1468184, 843388, 815626, 1162233, 1693877, 1775637, 1417086, 1673061, 540853, 1258925, 1306946, 926500]),
  (33643974, [1571909, 1093214, 1541940, 1103479, 1203394, 509579, 1994429, 1619134, 1551336, 1710862, 800879, 465185, 1710125, 1056777, 1284089, 1329847, 703103, 1692827, 810867, 745830, 1256697, 1148181, 1125797, 1132263, 901541, 1365078, 874538, 1341074]),
  (34816768, [940456, 1382069, 1548698, 828753, 682473, 1195441, 1145724, 1831405, 1668150, 1172972, 576132, 1533366, 1305733, 1040783, 1134022, 843594, 1455810, 1110779, 1868432, 1973053, 1550256, 955774, 1194035, 947882, 958742, 813112, 1672997, 1486125]),
  (34603492, [1301968, 1199245, 1031549, 1023472, 1089571, 1962669, 1180961, 1697036, 482709, 1762403, 1578515, 1415904, 1383169, 1517868, 1774651, 1245522, 931020, 384783, 1533874, 692127, 879633, 1176604, 724867, 1502959, 991709, 1343550, 1200122, 1595032]),
  (28968178, [887900, 1050779, 1333082, 927256, 1535022, 1261532, 899416, 627908, 1557502, 708440, 493727, 1445046, 1424703, 1269551, 1116676, 1502905, 875186, 203249, 817121, 990480, 1074472, 1755380, 921330, 411279, 887215, 1110440, 624335, 1256246]),
  (29866393, [1637854, 1282086, 433466, 1182596, 879035, 1026659, 698551, 775440, 1391581, 756135, 1418115, 819444, 1215543, 1066139, 1653996, 880836, 1005521, 1571151, 1364348, 1018969, 1483838, 871687, 69739, 396774, 1425591, 1160609, 1431923, 948767]),
  (29781621, [1598220, 931682, 133538, 842891, 834417, 926697, 1190918, 712456, 1294708, 1101253, 1477868, 974106, 1218451, 9681, 596378, 1461251, 828508, 695495, 1578515, 1504957, 735547, 1124324, 1821804, 1538664, 1109601, 1114392, 972672, 1452627])
]
private def row8 : MatrixRow := [
  (31966258, [990155, 877342, 1555658, 1007643, 1208010, 990716, 1047620, 814032, 1056998, 1034399, 1151180, 1273172, 979566, 978093, 1437830, 992589, 1103045, 1401254, 1363648, 1073354, 1160413, 1037246, 1236355, 1355542, 1164153, 1374844, 991570, 1309831]),
  (30022231, [770112, 1684935, 543280, 1555999, 1403483, 806475, 1249919, 1575279, 503587, 493946, 985456, 702278, 540968, 998707, 1546454, 696008, 1419280, 907059, 955762, 1028609, 1501026, 1571884, 1505486, 1322922, 362719, 1251916, 1140510, 998172]),
  (29067894, [1534592, 911048, 1549593, 601724, 883704, 1327315, 826364, 1453475, 587632, 1157394, 966928, 1042968, 1224892, 1180524, 1077258, 1123716, 1814539, 1162562, 1142638, 484292, 728662, 1269074, 1022281, 1394951, 1275516, 0, 909456, 414796]),
  (33991676, [974826, 1402470, 1452404, 1183790, 666581, 1129675, 1404211, 1609185, 1578569, 1169678, 415703, 1626077, 1273997, 823905, 1230766, 789109, 1763753, 849990, 1803480, 1719984, 909159, 1006682, 1250357, 523918, 1172115, 928665, 1727145, 1605482]),
  (34554523, [1068457, 1084415, 675873, 1080534, 1400004, 1870242, 1167476, 1884837, 657999, 1652576, 1766434, 1627016, 1403615, 1190748, 1873973, 1236519, 810347, 881762, 1468323, 1268902, 681072, 1238393, 520780, 1161092, 1225233, 1432984, 864145, 1360772]),
  (29861368, [449246, 1194744, 1048413, 907371, 1638167, 1015609, 648903, 546385, 1785897, 1202108, 849347, 1599040, 1628471, 1372033, 1153891, 1566834, 804609, 350954, 989424, 998852, 1281958, 1703359, 1157024, 655338, 874432, 769815, 785548, 883596]),
  (32921612, [959884, 325152, 1521401, 1835500, 1457160, 1325717, 1772140, 1098606, 809646, 504138, 1632390, 853409, 1375964, 1542721, 1182525, 1614400, 924471, 761925, 980580, 1980039, 1466182, 349662, 1399977, 999773, 1435382, 523200, 1422542, 867126])
]
private def row9 : MatrixRow := [
  (31755385, [940710, 958166, 1559897, 1138244, 1276884, 984244, 808542, 884641, 956392, 1046384, 1178391, 1273842, 1048503, 928779, 1393948, 1111704, 1091581, 1439239, 1205327, 1107120, 1019413, 935912, 1295420, 1161507, 1127366, 1378326, 1107219, 1397684]),
  (29197371, [1520475, 1294925, 638358, 1323962, 930906, 848097, 1039697, 568627, 1326812, 708219, 1274443, 829421, 1269396, 1115096, 1398565, 631534, 1151377, 1157151, 1483128, 618643, 1208834, 850975, 76212, 398771, 1572216, 1172345, 1693558, 1095628]),
  (29353223, [1377927, 818875, 1267500, 625044, 1162102, 1171089, 814021, 1697207, 771659, 920423, 1125782, 1226984, 1314758, 880029, 1070114, 1202030, 1750529, 1643225, 1093763, 986936, 612509, 1420879, 768936, 1122820, 1378961, 219567, 563094, 346460]),
  (35026779, [646628, 1624315, 1356459, 986160, 686156, 947602, 1147770, 1565191, 1678811, 1517111, 815137, 1572229, 1267982, 1158043, 1217017, 1043754, 1531164, 1232576, 2086099, 1886847, 1239573, 1188804, 1425340, 644203, 936344, 630861, 1681168, 1313435]),
  (34985752, [1021057, 1113208, 1109707, 1208662, 1466317, 1909504, 1193225, 1765593, 646520, 1662621, 1606759, 1535444, 1720847, 1185798, 1475255, 1003294, 786559, 553889, 1727873, 1058149, 1040741, 1140078, 465336, 1612190, 977104, 1589313, 1148393, 1262316]),
  (33693148, [1034661, 1525930, 1749139, 1704868, 726102, 1809063, 943007, 1390289, 2103239, 1458309, 1787704, 768252, 167922, 713372, 1102375, 1128942, 1210199, 942755, 775529, 1037026, 1165952, 1273804, 1070868, 1338134, 1747371, 1250747, 853210, 914379])
]
private def row10 : MatrixRow := [
  (31586141, [849497, 882634, 1500222, 1111442, 1083405, 1015176, 833630, 851006, 979866, 1120107, 1119109, 1288196, 1100050, 890579, 1462380, 1169253, 1200519, 1342775, 1186221, 1054286, 1084195, 859618, 1292372, 1268725, 1226092, 1484262, 1091217, 1239307]),
  (30602721, [808318, 1515958, 578205, 1505860, 1103033, 532477, 1174976, 1695130, 512907, 693851, 984320, 970595, 584407, 1019041, 1607540, 803198, 1275600, 767015, 693658, 1283743, 1615397, 1660336, 1435867, 1417370, 899291, 1449952, 1312533, 702143]),
  (33517025, [1455673, 1217693, 1416042, 1225370, 1306258, 389609, 1719216, 1592919, 1450424, 1959297, 761225, 376840, 1841315, 1029665, 1309463, 1592128, 822341, 1438321, 690725, 912402, 1130184, 943968, 1127949, 1120261, 1104955, 1368588, 1039616, 1174578]),
  (33603638, [1470921, 1237415, 1433106, 1147333, 1314571, 492952, 1774835, 1572263, 1498038, 1949681, 784200, 283340, 1859263, 951694, 1355265, 1467411, 839969, 1453812, 698276, 979420, 1187405, 1025125, 1193725, 1085302, 1111308, 1396540, 899781, 1140687]),
  (31626865, [915186, 1223733, 1269726, 807397, 1531736, 1231054, 743317, 557208, 1807852, 630330, 598927, 1709008, 1611858, 1502657, 1261445, 1908358, 711443, 382257, 665115, 949745, 1419382, 1985681, 1162784, 924519, 1013915, 1074446, 895623, 1132163])
]
private def row11 : MatrixRow := [
  (31792901, [816844, 887668, 1460305, 1107618, 1069206, 1032326, 912464, 782592, 940497, 1178301, 1143016, 1285382, 1113583, 989326, 1514331, 1206541, 1157762, 1421350, 1251423, 1050772, 1085099, 944436, 1424153, 1198256, 1159010, 1414215, 1049108, 1197317]),
  (30162829, [885890, 1575963, 655801, 1406318, 1131826, 642298, 1090831, 1615364, 550835, 721536, 962216, 807148, 683758, 1022070, 1535558, 654607, 1278688, 706804, 750700, 1348605, 1588812, 1610438, 1481012, 1388809, 665470, 1580017, 1331685, 489770]),
  (34117324, [1526359, 1236875, 1400914, 1137772, 1299255, 440787, 1663505, 1640728, 1530077, 1930978, 815943, 416562, 1855389, 1215283, 1412594, 1489028, 786917, 1488144, 541797, 913597, 1087379, 911053, 1286495, 1216466, 1224113, 1334796, 1138802, 1175716]),
  (36734786, [1128555, 1156433, 810553, 1195611, 1321961, 2063337, 1111531, 1864725, 592141, 1597395, 1804412, 1382723, 1823455, 1684065, 1562342, 1167806, 898038, 767799, 1789714, 1072221, 743069, 1449597, 823768, 1416347, 1241571, 1900531, 946709, 1418377])
]
private def row12 : MatrixRow := [
  (31773250, [932279, 855734, 1556912, 987525, 1152425, 947838, 841200, 826483, 977158, 1134126, 1187908, 1206336, 1038218, 1027797, 1508097, 1109927, 1230124, 1323941, 1187492, 1140836, 1028287, 933702, 1301142, 1254651, 1173025, 1462495, 1152450, 1295142]),
  (30837525, [963067, 1539582, 667702, 1600033, 1100221, 589545, 1107577, 1646713, 478689, 717347, 1054350, 939335, 710366, 967780, 1566172, 810174, 1370462, 701412, 744243, 1283307, 1559711, 1667318, 1560133, 1303419, 757405, 1500128, 1305703, 625631]),
  (36087405, [1063931, 1626977, 1526994, 1005468, 394583, 1381232, 1172096, 1728234, 1435894, 1200330, 243983, 1420651, 1300501, 1216408, 1238737, 1096582, 1519462, 1320313, 1948558, 2070965, 1251615, 1227756, 1539141, 559824, 1265793, 996349, 1813907, 1521121])
]
private def row13 : MatrixRow := [
  (32176354, [934973, 889158, 1492364, 1060434, 1060976, 973138, 900285, 826941, 996742, 1096151, 1212870, 1389570, 1124894, 935311, 1525217, 1112770, 1156877, 1414226, 1132748, 1126809, 1109111, 975688, 1351983, 1295955, 1278675, 1444260, 1076984, 1281244]),
  (31229020, [1304056, 1319394, 1401143, 391157, 1261808, 1349810, 866324, 1613506, 598815, 712765, 1190887, 1151699, 1562208, 922742, 713601, 1378668, 1986095, 1642762, 1071499, 512741, 850473, 1389325, 1161558, 1489801, 1691243, 278026, 1003442, 413472])
]
private def row14 : MatrixRow := [
  (30407903, [731191, 809039, 1241808, 1270741, 967235, 904851, 727352, 1192300, 936727, 1146432, 1163681, 1194086, 1099706, 1127816, 874368, 1164311, 1068155, 1319802, 1054848, 896190, 1109820, 1055959, 1137852, 997992, 1186129, 1290493, 1210422, 1528597])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape :
    s105Meta points zeroWeights zeroWeights shifts wK bK hits 1048576 28 certificate = true := by
  decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits 1099511627776 1145531 36742755614908
      certificate 0 2 = true := by
  decide
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits 1099511627776 1145531 36742755614908
      certificate 2 3 = true := by
  decide
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits 1099511627776 1145531 36742755614908
      certificate 5 10 = true := by
  decide

private theorem maskSpec (i : Fin 25) :
    (0x000bfff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x000bfff : Nat).testBit i.val = true ↔ i.val ∈ points) i

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x000bfff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x000bfff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x000bfff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x000bfff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_slices3 points zeroWeights zeroWeights shifts wK bK hits 1048576 1145531
    28 certificate certificateShape certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  intro k hk hpos
  have hz : getDNat zeroWeights k = 0 :=
    (by decide : ∀ i : Fin 12, getDNat zeroWeights i.val = 0) ⟨k, hk⟩
  omega

end PuritySupportBFFFProof

namespace PuritySupportFDFFProof

-- 各点は 5 * 行 + 列 で表し、辞書順に並べる。
private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15]
private def zeroWeights : List Nat := List.replicate 12 0
private def wK : List Nat := List.replicate 12 40000
private def bK : List Nat := List.replicate 12 20000
private def shifts : List (List Nat) := [
  [11, 0, 1, 1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 7],
  [0, 11, 0, 1, 1, 6, 2, 3, 4, 11, 7, 8, 9, 10, 8],
  [1, 0, 11, 0, 1, 5, 6, 2, 3, 10, 11, 7, 8, 9, 9],
  [1, 1, 0, 11, 0, 4, 5, 6, 2, 9, 10, 11, 7, 8, 10],
  [0, 1, 1, 0, 11, 3, 4, 5, 6, 8, 9, 10, 11, 7, 11],
  [2, 6, 5, 4, 3, 11, 0, 1, 1, 2, 3, 4, 5, 6, 7],
  [3, 2, 6, 5, 4, 0, 11, 0, 1, 6, 2, 3, 4, 5, 11],
  [4, 3, 2, 6, 5, 1, 0, 11, 0, 5, 6, 2, 3, 4, 10],
  [5, 4, 3, 2, 6, 1, 1, 0, 11, 4, 5, 6, 2, 3, 9],
  [7, 11, 10, 9, 8, 2, 6, 5, 4, 11, 0, 1, 1, 0, 2],
  [8, 7, 11, 10, 9, 3, 2, 6, 5, 0, 11, 0, 1, 1, 6],
  [9, 8, 7, 11, 10, 4, 3, 2, 6, 1, 0, 11, 0, 1, 5],
  [10, 9, 8, 7, 11, 5, 4, 3, 2, 1, 1, 0, 11, 0, 4],
  [11, 10, 9, 8, 7, 6, 5, 4, 3, 0, 1, 1, 0, 11, 3],
  [7, 8, 9, 10, 11, 7, 11, 10, 9, 2, 6, 5, 4, 3, 11]
]
private def hits : List (List (Nat × Nat × Nat × Nat)) := [
  [(5, 9, 14, 20000), (5, 9, 14, 20000), (6, 13, 14, 20000), (6, 13, 14, 20000), (7, 12, 14, 20000), (7, 12, 14, 20000), (8, 11, 14, 20000), (8, 11, 14, 20000), (5, 9, 14, 20000), (1, 10, 14, 20000), (2, 11, 14, 20000), (3, 12, 14, 20000), (4, 13, 14, 20000), (4, 13, 14, 20000), (3, 12, 14, 20000), (2, 11, 14, 20000), (1, 10, 14, 20000), (5, 9, 14, 20000), (1, 10, 14, 20000), (1, 10, 14, 20000), (8, 11, 14, 20000), (2, 11, 14, 20000), (2, 11, 14, 20000), (8, 11, 14, 20000), (7, 12, 14, 20000), (3, 12, 14, 20000), (3, 12, 14, 20000), (7, 12, 14, 20000), (6, 13, 14, 20000), (4, 13, 14, 20000), (4, 13, 14, 20000), (6, 13, 14, 20000)],
  [(6, 9, 14, 20000), (6, 9, 14, 20000), (7, 13, 14, 20000), (7, 13, 14, 20000), (8, 12, 14, 20000), (8, 12, 14, 20000), (5, 10, 14, 20000), (5, 10, 14, 20000), (5, 10, 14, 20000), (5, 10, 14, 20000), (1, 11, 14, 20000), (2, 12, 14, 20000), (3, 13, 14, 20000), (4, 9, 14, 20000), (4, 9, 14, 20000), (3, 13, 14, 20000), (2, 12, 14, 20000), (1, 11, 14, 20000), (8, 12, 14, 20000), (2, 12, 14, 20000), (2, 12, 14, 20000), (8, 12, 14, 20000), (7, 13, 14, 20000), (3, 13, 14, 20000), (3, 13, 14, 20000), (7, 13, 14, 20000), (6, 9, 14, 20000), (4, 9, 14, 20000), (4, 9, 14, 20000), (6, 9, 14, 20000)],
  [(7, 9, 14, 20000), (7, 9, 14, 20000), (8, 13, 14, 20000), (8, 13, 14, 20000), (5, 11, 14, 20000), (5, 11, 14, 20000), (6, 10, 14, 20000), (6, 10, 14, 20000), (5, 11, 14, 20000), (5, 11, 14, 20000), (8, 13, 14, 20000), (3, 9, 14, 20000), (4, 10, 14, 20000), (4, 10, 14, 20000), (3, 9, 14, 20000), (8, 13, 14, 20000), (7, 9, 14, 20000), (3, 9, 14, 20000), (3, 9, 14, 20000), (7, 9, 14, 20000), (6, 10, 14, 20000), (4, 10, 14, 20000), (4, 10, 14, 20000), (6, 10, 14, 20000)],
  [(8, 9, 14, 20000), (8, 9, 14, 20000), (5, 12, 14, 20000), (5, 12, 14, 20000), (6, 11, 14, 20000), (6, 11, 14, 20000), (7, 10, 14, 20000), (7, 10, 14, 20000), (5, 12, 14, 20000), (5, 12, 14, 20000), (8, 9, 14, 20000), (8, 9, 14, 20000), (7, 10, 14, 20000), (4, 11, 14, 20000), (4, 11, 14, 20000), (7, 10, 14, 20000), (6, 11, 14, 20000), (4, 11, 14, 20000), (4, 11, 14, 20000), (6, 11, 14, 20000)],
  [(5, 13, 14, 20000), (5, 13, 14, 20000), (6, 12, 14, 20000), (6, 12, 14, 20000), (7, 11, 14, 20000), (7, 11, 14, 20000), (8, 10, 14, 20000), (8, 10, 14, 20000), (5, 13, 14, 20000), (5, 13, 14, 20000), (8, 10, 14, 20000), (8, 10, 14, 20000), (7, 11, 14, 20000), (7, 11, 14, 20000), (6, 12, 14, 20000), (6, 12, 14, 20000)],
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
  (37784551, [1228578, 1534660, 1591236, 1295337, 1359830, 1270148, 1130000, 817583, 1484807, 1238698, 1146870, 1165697, 1089826, 1309081, 1502851, 1672910, 1212703, 1368225, 1540158, 1246899, 1356093, 1353584, 1589472, 1360782, 1451977, 1592093, 1365901, 1508552]),
  (37051217, [1018016, 1612042, 1311867, 1608102, 1104319, 807872, 1420146, 1758570, 588921, 1001475, 1230131, 1306815, 1260339, 1313729, 1540328, 1106815, 1067581, 1205577, 749483, 1552433, 1978083, 2129390, 1543049, 1778677, 1162878, 1943552, 1155824, 795203]),
  (39081093, [1244418, 1213919, 1646234, 1065511, 1287055, 894013, 1386591, 2022662, 1631948, 1697755, 964496, 912800, 2247622, 1711771, 1554332, 1326884, 1562201, 1993379, 898144, 1287901, 716999, 862997, 1798514, 1361014, 1517586, 1467414, 1443682, 1363251]),
  (39356476, [1221837, 1213402, 1810188, 987553, 1377721, 812549, 1395773, 2025070, 1664169, 1735407, 1082007, 970945, 2103756, 1559503, 1471103, 1308081, 1703680, 2007372, 806951, 1418372, 621464, 1009981, 1690860, 1331533, 1600630, 1480040, 1522320, 1424209]),
  (36710791, [1007149, 1614744, 1272418, 1485036, 1182194, 848503, 1494113, 1791280, 532969, 998958, 1141149, 1235656, 1202109, 1247014, 1583068, 1371447, 1133726, 1235335, 665166, 1640239, 2009298, 2099059, 1554863, 1673096, 1058548, 1830160, 1056019, 747475]),
  (34441210, [1484794, 1999337, 1244949, 1306545, 1506740, 986925, 618109, 1667400, 1697091, 1140203, 1593836, 1089572, 1179767, 1981101, 1035749, 1509649, 1069235, 784951, 1024394, 850301, 944727, 1469757, 643712, 1488681, 611517, 874621, 819293, 1818254]),
  (36475433, [1538909, 1170483, 834006, 1101405, 1340665, 1388432, 1777554, 891861, 1159087, 1354307, 860059, 722987, 1822276, 1262800, 1334404, 1916494, 1764564, 1022144, 1172629, 1412544, 1607819, 2089192, 890870, 951062, 1885152, 340685, 1466539, 1396504]),
  (38821388, [692677, 1380155, 1217612, 1381303, 1310256, 1655429, 1633608, 1702322, 1734347, 1090494, 2028861, 1480834, 1004104, 715256, 1276192, 1277799, 2093030, 1905003, 1713253, 1340387, 1053618, 1948053, 846616, 731998, 1161120, 1697610, 1087904, 1661547]),
  (36525112, [1127520, 1192215, 757147, 1514529, 970676, 1490985, 1073061, 1507223, 1502297, 1261525, 794741, 1789033, 1923922, 1556072, 666886, 1581772, 674754, 1647867, 2437657, 1508180, 1354748, 1387867, 1542125, 1165621, 826980, 1162754, 1277367, 829588]),
  (39094103, [1952779, 1773289, 595517, 886190, 1714618, 1361960, 1739002, 958596, 814254, 1563735, 1671114, 1562575, 1049928, 1712258, 1091707, 1190368, 1353538, 2092132, 1410273, 1556430, 1593721, 775758, 1000757, 1624539, 1277503, 1569714, 1780244, 1421604]),
  (37587039, [1637748, 365386, 1206365, 1467277, 1580887, 1266070, 1344587, 1278760, 1977737, 2010360, 1354533, 1541148, 689722, 1724220, 1257466, 1017921, 1775448, 1010767, 1179135, 964259, 1906751, 1462250, 1884643, 1094994, 824222, 1374323, 1233270, 1156790]),
  (37244558, [1588094, 1315137, 1485965, 1258119, 1091124, 1945420, 1650723, 1693638, 1826275, 533318, 1705310, 1659725, 943674, 1222173, 1309255, 1620197, 704881, 1282731, 796078, 944066, 1238408, 1151129, 1542660, 1406041, 1740759, 748991, 2060617, 780050]),
  (35123943, [1410914, 600765, 1729688, 1687279, 1094342, 1618096, 996344, 1132242, 697418, 962701, 1975158, 344593, 1398319, 1095039, 1035104, 1186483, 1512947, 1129165, 1481134, 1785864, 1237062, 925608, 1407048, 1632903, 708537, 1071997, 1651560, 1615633]),
  (34808989, [1429605, 1065083, 1221069, 1557283, 750571, 829660, 1903064, 811016, 1277985, 1410458, 1679768, 1978665, 1439165, 1026763, 1133888, 1444107, 884821, 991907, 967004, 1670008, 998377, 815857, 1443270, 1172823, 1598554, 1244985, 291600, 1771633]),
  (36690420, [1525876, 2042864, 670330, 842185, 1897655, 1330431, 1974625, 819970, 981646, 1750324, 1257458, 1255138, 657054, 1620271, 949808, 710470, 1109843, 1962312, 1253828, 1900897, 1212748, 781843, 1051779, 1645270, 1109448, 1314526, 1772286, 1289535])
]
private def row1 : MatrixRow := [
  (38374785, [1215733, 1530482, 1508635, 1322882, 1382286, 1380386, 1192948, 871387, 1462910, 1314180, 1094165, 1289451, 1211899, 1240561, 1572926, 1726003, 1222444, 1346108, 1590549, 1275790, 1362766, 1350486, 1678359, 1351391, 1319691, 1581835, 1446122, 1532410]),
  (36744243, [964224, 1661182, 1214816, 1451695, 1111974, 841615, 1543935, 1796474, 677546, 874653, 1242923, 1210747, 1199121, 1168187, 1517387, 1272204, 1308305, 1263911, 772620, 1533205, 1942871, 2039711, 1557772, 1754023, 997892, 2023686, 1055806, 745758]),
  (38884552, [1261506, 1176042, 1731190, 957830, 1350762, 816937, 1420365, 1974707, 1637447, 1799435, 970651, 785817, 2184075, 1657492, 1463025, 1303989, 1545538, 1929766, 768027, 1404832, 742589, 1027961, 1697304, 1340047, 1693939, 1368357, 1449770, 1425152]),
  (38837999, [1157376, 1344960, 1699808, 989948, 1340469, 831883, 1269821, 2057712, 1626723, 1805742, 1149413, 806671, 2012886, 1855290, 1696459, 1304122, 1537150, 1808836, 827212, 1429911, 644744, 851321, 1687553, 1333605, 1587622, 1403514, 1416367, 1360881]),
  (38595314, [1427223, 1402432, 1492413, 1558001, 1468799, 1634602, 1043507, 1505724, 1081496, 834486, 726056, 1930548, 1380402, 1675735, 1528075, 223544, 1804026, 733962, 1808562, 1282478, 1264418, 1310671, 1182065, 1678542, 2130508, 1189789, 1526334, 1770916]),
  (35436580, [1600029, 2082470, 1454651, 1191265, 1330414, 1098985, 671574, 1530136, 1784829, 1247869, 1704467, 1134597, 1131118, 2017135, 1206470, 1541608, 1056666, 701289, 1221973, 940041, 1011563, 1669395, 637880, 1433156, 541889, 926674, 815430, 1753007]),
  (35436985, [1441713, 1090658, 761586, 1004674, 1185471, 1662912, 1838000, 921902, 905509, 1398590, 849661, 618595, 1767983, 1404970, 1448933, 1832536, 1485397, 1029503, 1176835, 1143409, 1675840, 2040111, 800809, 793347, 1810725, 573219, 1301927, 1472170]),
  (38249767, [653661, 1347628, 970711, 1602642, 1346004, 1535032, 1486272, 1695348, 1736024, 1047735, 1937306, 1390836, 1050227, 701972, 1158769, 1334305, 2185234, 1993485, 1639433, 1182242, 994564, 1702749, 849449, 725241, 1429560, 1733269, 1121076, 1698993]),
  (36098675, [1187373, 1144202, 1365100, 1214855, 748746, 914510, 1901018, 1091516, 1434863, 1599953, 1751802, 2019954, 1378432, 936231, 943332, 1455712, 1245693, 795590, 1202730, 1522039, 1453121, 690125, 1612031, 1638403, 1572320, 1120714, 321912, 1836398]),
  (37286895, [1906033, 1791380, 688651, 716513, 1426924, 1567436, 1952044, 891657, 1087129, 1411426, 1224406, 1458909, 802876, 1664597, 1101890, 983127, 1251084, 2049734, 1189913, 1583942, 1289487, 842421, 954650, 1928397, 1012384, 1405846, 1735837, 1368202]),
  (35903822, [1886673, 491125, 1030613, 1416376, 1278717, 1142886, 1052774, 1029616, 1880545, 1664783, 1385263, 1340908, 783654, 1645698, 1028144, 846927, 1944935, 958018, 927386, 1174311, 1689420, 1507261, 1972707, 672595, 870689, 1542817, 1560987, 1177994]),
  (36977323, [1359982, 1369086, 1521397, 1746535, 1557167, 1940049, 1798363, 1463501, 1610200, 636152, 1914388, 1525865, 1146444, 1375468, 1330271, 1472250, 452734, 1323774, 733732, 859757, 1148372, 1090401, 1646388, 889273, 1698631, 869526, 1704677, 792940]),
  (37128643, [1621553, 330107, 1316797, 1777327, 1448613, 1521261, 866613, 1436697, 644834, 1203359, 2091598, 570221, 1347368, 1075666, 1431739, 1535476, 1238344, 1301949, 1759369, 1773471, 1255806, 963653, 1252332, 1900914, 1135344, 1196106, 1567146, 1564980]),
  (36112746, [1977171, 329965, 939391, 1468745, 1427160, 1094034, 964763, 952070, 2148417, 1909293, 1347979, 1428300, 828008, 1607677, 1382045, 818933, 1860176, 983440, 999230, 1092116, 1816673, 1475377, 1785049, 761153, 914948, 1652377, 1360690, 787566])
]
private def row2 : MatrixRow := [
  (37535299, [1213536, 1452871, 1574599, 1178511, 1423420, 1328129, 1138900, 789680, 1426763, 1289076, 1113660, 1179787, 1137346, 1226768, 1492073, 1634724, 1172230, 1395637, 1515921, 1226140, 1382646, 1417356, 1638262, 1355213, 1462056, 1535150, 1320766, 1514079]),
  (36919475, [1150555, 1762330, 1302070, 1509569, 1025187, 769073, 1436813, 1753916, 666050, 874455, 1324700, 1174224, 1260881, 1352416, 1596843, 1280496, 1176281, 1219665, 822932, 1530286, 1961075, 2059702, 1533787, 1745973, 976441, 1918955, 1023191, 711609]),
  (39307733, [1296095, 1322337, 1864743, 1043483, 1371427, 916215, 1356288, 2016783, 1639402, 1748991, 991627, 843745, 2138794, 1672374, 1554095, 1115512, 1671441, 1920916, 896660, 1420172, 765207, 846747, 1791437, 1349317, 1703922, 1417151, 1347610, 1285242]),
  (36050773, [950581, 1128698, 871842, 1324699, 1177543, 1500321, 1052564, 1493076, 1551917, 1139206, 745804, 1877692, 2020954, 1512372, 566723, 1588293, 745196, 1412817, 2251281, 1747791, 1421866, 1291948, 1374376, 1061664, 676331, 1306788, 1396392, 862038]),
  (38759775, [1450941, 1362860, 1390182, 1635068, 1460424, 1773853, 1126904, 1531386, 957524, 967684, 823253, 1905499, 1397338, 1727547, 1668538, 151537, 1494800, 743678, 1813614, 1211899, 1261786, 1455321, 1283608, 1534965, 2051196, 1368728, 1360388, 1849254]),
  (35203820, [1638487, 2096446, 1350269, 1338886, 1534228, 1120672, 586832, 1624817, 1672680, 1241911, 1461361, 1082724, 1166921, 1907584, 997091, 1738849, 1274787, 745303, 1106038, 818789, 997243, 1280568, 662725, 1466815, 695782, 1052614, 804694, 1738704]),
  (35189728, [1393365, 1036302, 861205, 892757, 1355052, 1633896, 1790928, 1078999, 901574, 1388093, 816256, 714871, 1714402, 1389497, 1113238, 1798405, 1658500, 1037624, 1011141, 1327289, 1592155, 2081921, 954502, 905629, 1747561, 386088, 1173187, 1435291]),
  (35627133, [1668200, 277997, 1520339, 1699787, 1067598, 1611220, 1076408, 1313368, 959798, 970203, 1617434, 589190, 1097035, 1074096, 1433475, 1421634, 1210148, 1379618, 1548324, 1798633, 982204, 1090997, 1160654, 2203555, 930756, 964643, 1519748, 1440071]),
  (33650659, [1257294, 1179894, 1332640, 1117248, 378497, 736882, 1644394, 918506, 1231029, 1270821, 1711962, 1774354, 1351877, 956030, 800111, 1257353, 1280316, 761690, 1005837, 1614350, 1332537, 630812, 1525139, 1162886, 1603136, 1243534, 663604, 1907926]),
  (37999651, [1852073, 1787905, 835170, 1216507, 1756697, 1417282, 2118889, 634671, 947489, 1569808, 1476964, 1482427, 1070100, 1796603, 911276, 954862, 1043728, 2192608, 1121972, 1544204, 1186819, 1040911, 995563, 1566836, 1009833, 1463305, 1546172, 1458977]),
  (38006093, [2013405, 406064, 828455, 1545297, 1503792, 1109429, 1012279, 1196563, 1773060, 1749437, 1448560, 1609440, 916742, 1697514, 1493227, 1300542, 1946376, 1078813, 1148687, 1121313, 1960965, 1214957, 1623721, 826283, 1135766, 1718397, 1576066, 1050943]),
  (38947223, [1094272, 1478699, 1819950, 1592788, 1453292, 1985440, 1791115, 1695989, 1729961, 975922, 1963641, 1674878, 1132820, 1334206, 1133650, 1530033, 802714, 1210466, 890454, 777663, 1687099, 1059070, 1689730, 1309541, 1565194, 695437, 1904219, 968980]),
  (37301917, [1426210, 1450080, 1695964, 1296016, 1546610, 1959215, 1925456, 1690524, 1601326, 787281, 2044786, 1382102, 1153722, 1145963, 1133479, 1627133, 649306, 856779, 1060593, 693371, 1126536, 1045176, 1611879, 997177, 1871643, 1163549, 1923700, 436341])
]
private def row3 : MatrixRow := [
  (37737393, [1264924, 1510772, 1559680, 1264658, 1417705, 1320843, 1137932, 848330, 1397676, 1252462, 1078312, 1231062, 1108965, 1199526, 1498912, 1607986, 1212863, 1390827, 1558621, 1171364, 1337595, 1369147, 1707938, 1370454, 1468903, 1555126, 1354095, 1540715]),
  (36107588, [1031051, 1571882, 1241255, 1464609, 1034678, 839569, 1445383, 1783374, 545090, 936772, 1137661, 1249738, 1283718, 1316251, 1449159, 1306160, 1096308, 1265429, 823076, 1427590, 1927444, 1973954, 1524643, 1742700, 976217, 2088327, 1024143, 601407]),
  (38383345, [683696, 1329481, 964837, 1619392, 1118003, 1573254, 1658863, 1570317, 1759926, 1056040, 1955818, 1430183, 1063332, 779318, 1449002, 1200227, 1971705, 1992581, 1695825, 1127884, 959670, 1974842, 814563, 769956, 1252638, 1745205, 1145948, 1720839]),
  (36668158, [1156240, 1233193, 928663, 1357228, 1135420, 1553234, 984463, 1588339, 1540402, 1237223, 677285, 1886538, 2011366, 1407078, 510818, 1678712, 871525, 1577077, 2279468, 1671462, 1438470, 1181166, 1436876, 1053387, 756140, 1258639, 1377197, 880549]),
  (38097255, [1410838, 1241834, 1520818, 1510847, 1489176, 1620237, 994688, 1631677, 935148, 1106936, 844433, 2026940, 1436348, 1592061, 1400415, 51477, 1440111, 804484, 1623449, 1260645, 1202091, 1630765, 1160638, 1589214, 2009429, 1242833, 1460035, 1859688]),
  (34836624, [1582135, 2097585, 1164006, 1343241, 1414551, 1017553, 586691, 1480606, 1795199, 1039786, 1535527, 1116675, 1154014, 2004340, 1232423, 1632449, 1228995, 801861, 1131912, 893227, 864335, 1363713, 677573, 1512306, 723800, 879696, 835246, 1727179]),
  (36618700, [1277542, 1571844, 1688865, 1293237, 1068362, 1912961, 1594030, 1553124, 1575919, 625567, 2040876, 1312495, 1133932, 1335552, 930136, 1303333, 868328, 1089453, 832849, 861488, 1490879, 991036, 1727090, 914060, 1638743, 913387, 2112580, 961032]),
  (35617453, [1550181, 368594, 1485395, 2182876, 1408684, 1552492, 1183210, 1070667, 703702, 1014802, 1782343, 564629, 1335955, 1212135, 1368069, 1381192, 1071431, 1448956, 1468310, 1751271, 822163, 1106528, 1302829, 1684558, 845581, 1080096, 1353768, 1517036]),
  (36444219, [1583138, 1111898, 1046731, 1221349, 734763, 796159, 1532486, 1200860, 1141222, 1422808, 1902157, 2063712, 1377832, 944723, 1089156, 1705760, 1255799, 921810, 1185604, 1730839, 1471507, 599057, 1498205, 1286897, 1939848, 1334303, 514434, 1831162]),
  (39256644, [1488876, 1784384, 960188, 863601, 1865235, 1449295, 2222933, 914787, 1143281, 1942347, 1632520, 1560658, 983794, 1678247, 956437, 908799, 1152444, 1851920, 1409086, 1461414, 1477031, 1081433, 1177088, 1997485, 852469, 1291127, 1628686, 1521079]),
  (35729683, [1940695, 332843, 814227, 1333779, 1209718, 1276584, 1133344, 1211314, 2117571, 1581986, 997414, 1482386, 548734, 1606020, 1487190, 1060015, 1768813, 1059562, 920408, 1221684, 1589606, 1365611, 1716593, 1145576, 967457, 1441873, 1425110, 973570]),
  (35576293, [1462903, 403907, 1377655, 1722827, 1420909, 1903057, 792136, 1400329, 762281, 1209331, 1807186, 375754, 1468774, 601482, 1431897, 1379732, 1287683, 1269229, 1460257, 1597462, 1168244, 918845, 1270225, 2163407, 775112, 1099899, 1455743, 1590027])
]
private def row4 : MatrixRow := [
  (37501798, [1094282, 1483079, 1525279, 1237042, 1458513, 1402689, 1140333, 767833, 1436755, 1248737, 1153450, 1227391, 1197338, 1152605, 1536862, 1639007, 1273465, 1355781, 1445805, 1218586, 1323751, 1302266, 1600854, 1369574, 1400115, 1658210, 1364517, 1487679]),
  (36237057, [1580977, 1156501, 930182, 982417, 1387480, 1626218, 1769376, 1032233, 1005301, 1399557, 747630, 565384, 1797444, 1327302, 1110057, 1966360, 1697891, 1030447, 1175534, 1348608, 1705849, 1961806, 863917, 791448, 1890462, 652475, 1279238, 1454963]),
  (37275738, [394713, 1211909, 936389, 1341466, 1275559, 1537544, 1501691, 1748384, 1620186, 1126925, 1982378, 1489342, 967501, 901892, 1200083, 1151109, 2040982, 2025091, 1513718, 1192981, 888764, 1910027, 857358, 830021, 1355179, 1612027, 1016415, 1646104]),
  (36271320, [817485, 1124174, 837920, 1492658, 1097653, 1397633, 1056396, 1427715, 1672834, 1198168, 640340, 1823688, 1989555, 1607061, 697553, 1674852, 873561, 1471847, 2234543, 1760905, 1383559, 1109329, 1185562, 1214078, 900132, 1278139, 1513831, 790149]),
  (39407250, [1478331, 1420266, 1663262, 1479618, 1537506, 1729608, 1058150, 1576792, 1091226, 917957, 920728, 1824863, 1482033, 1647605, 1393769, 169390, 1534089, 634588, 1810317, 1526797, 1438334, 1580702, 1241673, 1484164, 2023890, 1455038, 1373837, 1912717]),
  (36285029, [1952324, 398207, 964258, 1834584, 1612349, 1222750, 1337590, 926967, 1954217, 1597697, 1185303, 1471628, 889119, 1704685, 1357789, 999285, 1566986, 1214056, 857469, 1140660, 1469054, 1522112, 1821588, 685876, 886970, 1517289, 1139268, 1054949]),
  (39106148, [1555699, 1406129, 1479756, 1391514, 1503470, 1800584, 1453546, 1789815, 1470428, 689456, 2171479, 1687222, 1277204, 1289712, 1253992, 1792135, 856281, 1265266, 992112, 891679, 1654981, 963659, 1532404, 998921, 1914898, 1059378, 2065852, 898576]),
  (37256622, [1244807, 329616, 1725134, 1910358, 1430064, 1623727, 1295900, 1411806, 800540, 1328512, 1844485, 636067, 1211404, 1252660, 1108219, 1410343, 1282666, 1313576, 1708226, 1512359, 1176685, 1194848, 1468793, 2226004, 815412, 928477, 1382292, 1683642]),
  (34725150, [1576980, 1000571, 1173204, 1103313, 254091, 850760, 1747438, 1010190, 1592841, 1149219, 1357688, 1943641, 1242633, 891974, 1328143, 1463838, 1113505, 1030290, 1056995, 1714451, 1255759, 741465, 1224943, 1667696, 1711155, 1159390, 622830, 1740147]),
  (36824870, [1578442, 1900074, 856442, 755257, 1380964, 1318913, 1891288, 677370, 933965, 1518438, 1628040, 1223588, 1072128, 1771235, 716655, 674952, 1343865, 1873828, 1222868, 1483963, 1472033, 939945, 1104779, 1514561, 933775, 1512202, 1947770, 1577530]),
  (34513541, [1249773, 1342652, 1209134, 1351537, 310878, 858828, 1635771, 1098946, 1075102, 1802698, 1509410, 2183049, 1202183, 786775, 1097327, 1607052, 1313244, 631582, 942823, 1626884, 1171635, 519896, 1620041, 1231836, 1554700, 1066707, 615058, 1898020])
]
private def row5 : MatrixRow := [
  (36383379, [1127909, 1256067, 1570611, 978207, 1512576, 1117214, 1017381, 930176, 1214164, 1256622, 1233085, 1417406, 1029282, 1259201, 1486465, 1609024, 1157859, 1380580, 1479623, 1127694, 1404574, 1321735, 1460897, 1158835, 1389304, 1469663, 1486627, 1530598]),
  (35765078, [899071, 1581282, 1284507, 1642800, 1313977, 596746, 1874353, 1689816, 686747, 851801, 1036843, 1215512, 1142955, 1191750, 1701399, 1227038, 1353957, 1205549, 1024279, 1182580, 2050363, 1667014, 1506948, 1822774, 790726, 1542880, 1026605, 654806]),
  (38301386, [1485529, 1076480, 1943228, 706417, 909523, 908500, 1549890, 2141818, 1556138, 1684037, 1019198, 954503, 1986716, 1586940, 1991712, 1191038, 1440429, 2025602, 1174751, 1230068, 926740, 808624, 1413158, 1252880, 1312351, 1306572, 1313982, 1404562]),
  (37461498, [1167963, 1269156, 1722525, 763379, 971644, 856816, 1540991, 2017575, 1391499, 1700933, 1276571, 749289, 2136223, 1701418, 1799572, 995392, 1457525, 1660559, 1169705, 1207937, 838544, 682863, 1808749, 908313, 1253192, 1312210, 1522131, 1578824]),
  (34069681, [1643430, 2190843, 1295038, 1210799, 1632924, 858667, 898731, 1568602, 1898018, 1262534, 1366178, 955621, 801680, 1656439, 1221076, 1302120, 890835, 753494, 1302474, 1331230, 864592, 1315526, 576018, 1297794, 721527, 806911, 910376, 1536204]),
  (34152915, [1494185, 1051831, 904789, 1025276, 1136079, 1396621, 1522370, 684200, 1047683, 1592659, 1044904, 573567, 1765277, 1301134, 1359514, 1467770, 1630414, 1072202, 1253057, 1107138, 1765774, 1831809, 633266, 718387, 1904571, 621908, 1285797, 960733]),
  (37370591, [781367, 1261897, 1246990, 1457773, 1516929, 1603767, 1859966, 1675489, 1614310, 1200272, 1982031, 1419906, 1029297, 625363, 1209291, 1268219, 1912154, 1632051, 1796631, 881854, 826894, 1695707, 818574, 690887, 1261268, 1773197, 1024397, 1304110]),
  (34668543, [1027526, 1005381, 525718, 1309972, 1321751, 1645593, 771285, 1656256, 1359421, 1373156, 666071, 1759961, 1944738, 906891, 939831, 1557835, 691781, 1522492, 2081070, 1384065, 1281065, 1058414, 1324270, 1400800, 741065, 1126340, 1380846, 904949]),
  (37337026, [1316181, 1461763, 1765012, 1646298, 1189546, 1678031, 982818, 1462684, 776640, 1369470, 743698, 2101219, 1307056, 1393076, 1451139, 317559, 1816802, 606686, 1608093, 1262206, 1206419, 1213704, 1045210, 1475724, 1801096, 1172838, 1493998, 1672060]),
  (39290861, [1770694, 1938354, 846348, 809193, 1599495, 1751493, 1966404, 612867, 909483, 1856087, 1675300, 1681570, 1260522, 1695098, 1048724, 1043415, 1345872, 2104513, 1088511, 1322391, 1354169, 1010120, 938311, 1972074, 951458, 1632621, 1796136, 1309638])
]
private def row6 : MatrixRow := [
  (36131237, [1234032, 1256832, 1660605, 1017421, 1343549, 1225238, 1103538, 883326, 1345474, 1120913, 1050967, 1346686, 1032041, 1117693, 1438986, 1529680, 1220114, 1468329, 1440985, 1144053, 1327553, 1373437, 1434392, 1323049, 1326241, 1450761, 1416463, 1498879]),
  (34542228, [1062804, 1799890, 1226416, 1503547, 1080371, 647022, 1549588, 1753794, 493811, 575727, 1123195, 1067917, 1231306, 1042188, 1405653, 1065107, 1349650, 1178835, 873748, 1370757, 1954015, 1661555, 1707779, 1442169, 784985, 1669329, 1147537, 773533]),
  (38963575, [1574713, 1123113, 1900753, 1218909, 1411316, 721292, 1694598, 1909360, 1548473, 1597694, 1065407, 993380, 2232302, 1611932, 2021897, 1098687, 1284951, 2073866, 1079929, 1203456, 799664, 889367, 1592029, 947494, 1208744, 1215746, 1359330, 1585173]),
  (37678690, [1528823, 1313102, 1565812, 1543847, 1392708, 1475433, 847591, 1317428, 1135369, 1209622, 1104257, 1725965, 1503264, 1477869, 1515861, 0, 1668269, 757218, 1932024, 1061058, 1532852, 1369544, 1001326, 1512057, 2105001, 1329121, 1416569, 1336700]),
  (34039094, [1667747, 1961174, 1529225, 1139028, 1690924, 1114541, 1087561, 1555216, 1727670, 1185032, 1542448, 1050279, 1172908, 1608888, 1060194, 1589517, 1033144, 444844, 1303365, 675775, 638790, 1330003, 525047, 1371707, 674713, 1211889, 811043, 1336422]),
  (34275852, [1657740, 1094630, 566003, 940687, 1303484, 1745595, 1487886, 1090166, 888915, 1520795, 792940, 622644, 1799812, 740979, 1455822, 1690812, 1511438, 1077291, 1100569, 1064905, 1606472, 1766105, 835873, 1040246, 1641570, 477714, 1332710, 1422049]),
  (36909917, [457208, 1579034, 1263485, 1780305, 962497, 1560252, 1462827, 1571705, 1400390, 1624658, 1748220, 1666355, 880543, 623927, 1201872, 1272238, 2209115, 1738728, 1437585, 1139546, 922345, 1516013, 805007, 652415, 1190168, 1461391, 1242530, 1539558]),
  (34915010, [1032773, 1312330, 822970, 1319568, 1366252, 1333667, 1065752, 1559437, 1509552, 1334641, 630877, 1748034, 1534110, 1343901, 857324, 1394666, 506969, 1581949, 2290663, 1970334, 1165593, 1130801, 1271439, 964389, 900337, 916578, 1394855, 655249]),
  (34923170, [1370483, 1089796, 1077186, 1030194, 647227, 792975, 1733169, 915808, 1570268, 1386453, 1817668, 1791073, 1440279, 863287, 1213818, 1314517, 913878, 820911, 1183950, 1824044, 1433755, 665040, 1458411, 1478872, 1908485, 1329911, 188088, 1663624])
]
private def row7 : MatrixRow := [
  (36314565, [1109196, 1327440, 1621226, 1204744, 1632917, 1256433, 1112371, 775560, 1359145, 1121623, 1104895, 1318448, 1180061, 1202824, 1550816, 1473661, 1081345, 1471886, 1370487, 1185782, 1349092, 1303979, 1529136, 1166475, 1303587, 1416305, 1278598, 1506533]),
  (36457808, [1303892, 1520409, 1265433, 1580454, 1298940, 470722, 1487678, 1941947, 467836, 812203, 1160521, 1430967, 1140844, 1148113, 1631746, 1503897, 1319878, 1229372, 887394, 1343561, 2109532, 1760872, 1281194, 1522367, 965494, 1902799, 1268136, 701607]),
  (36046606, [1093078, 1145402, 920150, 1364284, 1375158, 1519551, 1282832, 1476150, 1475733, 1290431, 910056, 1843548, 2007536, 1321421, 755416, 1708632, 741238, 1232936, 2395242, 1326199, 1053845, 1222519, 1363668, 1131219, 892680, 1322523, 1393618, 481541]),
  (37344956, [1504626, 1186108, 1313226, 1360122, 1608957, 1808944, 878251, 1616465, 999924, 1141633, 892940, 1796156, 1665174, 946146, 1651219, 169706, 1466484, 641401, 1645188, 1051567, 1369791, 1287827, 1058107, 1799760, 1807664, 1374116, 1472160, 1831294]),
  (33401715, [1356691, 2135748, 1324586, 1381322, 1178010, 1022800, 729090, 1411927, 1530832, 1382682, 1346963, 1345990, 1072471, 1678713, 1117632, 1580007, 1355512, 601589, 964948, 829226, 701177, 1223536, 685021, 1417923, 506538, 789265, 1018173, 1713343]),
  (34061905, [1494790, 1370871, 828929, 973528, 1471787, 1524650, 1691139, 1079933, 901885, 1507661, 627527, 543719, 1224788, 1257859, 1298284, 1544591, 1475756, 1130037, 1210227, 1694410, 1480777, 1691173, 866424, 606440, 1856514, 376274, 1168765, 1163167]),
  (37407225, [785744, 1303454, 1265084, 1663129, 1185807, 1278040, 1301530, 1410002, 1791163, 1349768, 2092144, 1357885, 1072663, 748052, 1350994, 964523, 2025830, 1998617, 1751322, 1150740, 1242238, 1788328, 591949, 580580, 1413501, 1587050, 1102863, 1254225]),
  (36325682, [1301569, 378739, 1827680, 1991209, 1128841, 1624894, 1059612, 1079612, 633249, 1289200, 1988067, 394030, 1091720, 1523565, 1319436, 1375090, 1326418, 1209626, 1755772, 2060565, 969742, 1076087, 1315465, 1826836, 884546, 1072776, 1459727, 1361609])
]
private def row8 : MatrixRow := [
  (36686050, [954542, 1302524, 1544976, 1114470, 1576278, 1183011, 1254319, 890867, 1377063, 1287828, 1136751, 1295278, 1042356, 1244362, 1457086, 1536276, 1163385, 1353520, 1532069, 1062567, 1463471, 1301874, 1606175, 1354095, 1309472, 1340869, 1394664, 1605902]),
  (36423606, [822450, 1242921, 936937, 1352295, 1392721, 1729605, 1341229, 1726865, 1556429, 1229581, 1826489, 1400607, 1119363, 194201, 1430373, 1085602, 1854351, 1914855, 1517136, 1049705, 1043305, 1637719, 812247, 853195, 1074095, 1549974, 1070183, 1659173]),
  (35272800, [858866, 1279135, 937061, 1556561, 891467, 1485682, 1073138, 1477866, 1381343, 1557239, 676216, 1983423, 1799253, 1252465, 868738, 1650786, 924694, 1268959, 2132792, 1545080, 1278251, 968635, 1240162, 1056879, 670838, 1092573, 1568175, 796523]),
  (36633666, [1482580, 1397080, 1491512, 1490007, 1695987, 1412943, 1174340, 1517151, 979578, 976577, 751466, 1821369, 1117887, 1403504, 1453244, 22184, 1402881, 767531, 1799780, 1536875, 1147033, 1255948, 1076841, 1344604, 1939090, 1078629, 1475706, 1621339]),
  (33797670, [1683382, 1920350, 1398709, 1322221, 1338123, 940026, 479461, 1334417, 1695192, 1418754, 1648303, 1026690, 1161486, 1746956, 1213236, 1313833, 1007960, 863227, 1228279, 762533, 1024691, 1424310, 455669, 1297943, 824412, 1031161, 859235, 1377111]),
  (34876496, [1488418, 1128599, 1025332, 919594, 1489643, 1629094, 2066926, 1070693, 920043, 1563166, 903807, 584108, 1624192, 1244678, 1282928, 1830719, 1532364, 732041, 1404993, 1027437, 1463257, 1722854, 722302, 762388, 1803569, 752579, 1200396, 980376]),
  (37403590, [1222598, 1603244, 1632143, 1423706, 1279814, 2109517, 1255706, 1554001, 1652511, 727846, 2011071, 1728285, 1194335, 1188165, 1343517, 1443459, 649982, 1396004, 449921, 1018665, 1551356, 1015157, 1607882, 1027143, 1846584, 650197, 2086215, 734566])
]
private def row9 : MatrixRow := [
  (36659453, [1135596, 1431776, 1624351, 1120209, 1434482, 1297239, 1084969, 779027, 1351983, 1346847, 1111673, 1243381, 1051611, 1125686, 1543162, 1562057, 1186231, 1379118, 1516805, 1123424, 1361544, 1300133, 1559039, 1331394, 1356123, 1494442, 1378757, 1428394]),
  (35940373, [1146145, 1731266, 1355632, 1505141, 1102944, 821030, 1487248, 1696328, 511927, 1064802, 1256752, 1314501, 1191499, 1014477, 1738541, 1223308, 1215966, 1118599, 816492, 1511552, 1808245, 1942676, 1552988, 1627031, 893866, 1798016, 1069934, 423467]),
  (38193686, [1282294, 1296490, 1832804, 913665, 1341045, 853894, 1359649, 1941004, 1523756, 1926634, 1189137, 933634, 2222394, 1403845, 1864581, 1065226, 1470322, 1863325, 916489, 1347941, 746546, 762669, 1625021, 1132555, 1380651, 1251623, 1529176, 1217316]),
  (38519577, [1329341, 1270684, 1804483, 948018, 1336752, 705434, 1392068, 1971440, 1482116, 1910240, 1200679, 895413, 2168800, 1520946, 1828665, 1168529, 1568992, 1804425, 1069768, 1354000, 697053, 786713, 1682264, 1112811, 1470718, 1330955, 1477063, 1231207]),
  (35702213, [1130647, 1685445, 1291788, 1399635, 1248195, 652414, 1513681, 1664700, 522602, 983234, 1239252, 1383842, 1239823, 989726, 1705144, 1222011, 1228763, 1152755, 805323, 1447086, 1832439, 1933388, 1470786, 1729825, 918706, 1760335, 1115499, 435169]),
  (35518759, [1548466, 2218556, 1245483, 1342707, 1479508, 1146879, 371642, 1597403, 1788156, 1345387, 1648326, 1024707, 1188362, 2054898, 1310106, 1693893, 1174694, 813104, 1079492, 900201, 978205, 1426048, 607497, 1535761, 737501, 1049225, 656453, 1556099])
]
private def row10 : MatrixRow := [
  (37003414, [1181771, 1463928, 1572599, 1169980, 1453270, 1240226, 1105671, 804973, 1382642, 1358096, 1128481, 1235617, 1070507, 1069820, 1559368, 1602338, 1155793, 1351790, 1553417, 1191457, 1333405, 1308951, 1576447, 1360498, 1436568, 1493435, 1412458, 1429908]),
  (35766117, [1065756, 1729194, 1307406, 1453906, 1091213, 785224, 1542677, 1651154, 606982, 1051802, 1260920, 1216217, 1218593, 996130, 1757949, 1167044, 1305894, 1016763, 881232, 1552513, 1888476, 1796776, 1456561, 1703927, 877231, 1861658, 1113656, 409263]),
  (37888650, [1200857, 1245197, 1789468, 850796, 1345627, 849169, 1430010, 1966339, 1531947, 1965383, 1118829, 882260, 2129340, 1511698, 1817953, 1059298, 1392984, 1871476, 944814, 1245149, 664951, 794576, 1661860, 1180728, 1445799, 1369682, 1401559, 1220901]),
  (38046998, [1244429, 1280546, 1772429, 915014, 1391178, 889706, 1280672, 1936627, 1542402, 1810587, 1107111, 849920, 2194455, 1509752, 1811764, 1134303, 1658781, 1840775, 886386, 1351738, 786803, 633586, 1641372, 1160939, 1453105, 1385618, 1421498, 1155502]),
  (39156538, [1443175, 1513580, 1518238, 1670392, 1451250, 1840840, 986384, 1517277, 999001, 1104730, 759982, 1851160, 1482375, 1700719, 1637434, 58658, 1432616, 678677, 1750545, 1404215, 1124245, 1570475, 1252358, 1553639, 2218213, 1512520, 1397002, 1726838])
]
private def row11 : MatrixRow := [
  (36186195, [1086172, 1365408, 1577222, 1078502, 1474253, 1270106, 1095201, 802133, 1337241, 1374284, 1164384, 1285677, 1058296, 1068716, 1575982, 1507235, 1038173, 1323423, 1465887, 1159798, 1353576, 1246833, 1486899, 1249722, 1333807, 1510259, 1429028, 1467978]),
  (35363195, [1041942, 1634907, 1259436, 1548797, 1124375, 692863, 1485620, 1624605, 549773, 998085, 1128232, 1304034, 1216181, 1062266, 1760006, 1266268, 1284012, 1118419, 779222, 1413376, 1871835, 1772419, 1321579, 1751611, 873873, 1857775, 1205242, 416442]),
  (37665371, [1194904, 1244711, 1851942, 822573, 1370713, 911344, 1375581, 1980466, 1428187, 1827676, 1130206, 972161, 2094164, 1561655, 1865825, 1114845, 1533909, 1869196, 905051, 1308249, 725712, 709501, 1670290, 1042079, 1376090, 1259611, 1331375, 1187355]),
  (36148372, [832167, 1286898, 1031909, 1296354, 987793, 1640715, 816802, 1389363, 1619854, 1305963, 700019, 1807627, 2214462, 1492773, 496856, 1572373, 827793, 1485042, 2190400, 1826535, 1470983, 1257157, 1383117, 1063804, 736927, 1427592, 1325295, 661799])
]
private def row12 : MatrixRow := [
  (36710857, [1064520, 1440466, 1649815, 1057712, 1532626, 1281914, 1038469, 799155, 1391706, 1277306, 1131941, 1333303, 1114048, 1108421, 1496662, 1562189, 1236950, 1311320, 1416979, 1264666, 1371461, 1318981, 1599310, 1284545, 1347596, 1446032, 1379207, 1453557]),
  (35903217, [1142529, 1729535, 1327169, 1490083, 1057999, 801735, 1423910, 1623900, 532188, 1028130, 1254624, 1314961, 1230498, 1063476, 1845279, 1184845, 1101533, 1206334, 763590, 1618144, 1819287, 1998299, 1396477, 1646841, 889774, 1797794, 1149894, 464389]),
  (37964719, [470980, 1370214, 811648, 1463338, 1297537, 1549127, 1501062, 1713386, 1828246, 1070097, 1906375, 1295113, 857726, 629619, 1366299, 1247919, 2179925, 1978719, 1611208, 1414099, 704450, 1921351, 902089, 916400, 1408871, 1771409, 1169750, 1607762])
]
private def row13 : MatrixRow := [
  (36671256, [1107408, 1429215, 1594964, 1117787, 1450158, 1236158, 1061574, 799269, 1333695, 1333824, 1157067, 1233837, 1062813, 1181623, 1484669, 1566135, 1228656, 1346590, 1552872, 1160506, 1351458, 1292654, 1607493, 1309479, 1433894, 1495916, 1331550, 1409992]),
  (36360729, [1257559, 1125025, 934350, 936939, 1420452, 1624933, 1750920, 1014410, 995055, 1665313, 766191, 675779, 1823142, 1319005, 1174772, 1981345, 1661638, 902783, 986496, 1382913, 1763086, 2146648, 852042, 897216, 1973134, 533918, 1356173, 1439492])
]
private def row14 : MatrixRow := [
  (35967263, [1409563, 1226090, 1614757, 1429751, 1310700, 1072159, 1075621, 1096178, 1243311, 1246860, 971937, 1281774, 1045299, 1169857, 1077090, 1539060, 1197347, 1690341, 1312055, 1022588, 1311382, 1294689, 1194345, 1387236, 1635104, 1522259, 1275672, 1314238])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape :
    s105Meta points zeroWeights zeroWeights shifts wK bK hits 1048576 28 certificate = true := by
  decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits 1099511627776 1310098 48057989548912
      certificate 0 2 = true := by
  decide
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits 1099511627776 1310098 48057989548912
      certificate 2 3 = true := by
  decide
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits 1099511627776 1310098 48057989548912
      certificate 5 10 = true := by
  decide

private theorem maskSpec (i : Fin 25) :
    (0x000fdff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x000fdff : Nat).testBit i.val = true ↔ i.val ∈ points) i

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x000fdff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x000fdff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x000fdff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x000fdff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_slices3 points zeroWeights zeroWeights shifts wK bK hits 1048576 1310098
    28 certificate certificateShape certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  intro k hk hpos
  have hz : getDNat zeroWeights k = 0 :=
    (by decide : ∀ i : Fin 12, getDNat zeroWeights i.val = 0) ⟨k, hk⟩
  omega

end PuritySupportFDFFProof

end PuritySupport15BfffFdff

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport15BfffFdff.PuritySupportBFFFProof.bound ψ hψ hmask
  · exact PuritySupport15BfffFdff.PuritySupportFDFFProof.bound ψ hψ hmask
