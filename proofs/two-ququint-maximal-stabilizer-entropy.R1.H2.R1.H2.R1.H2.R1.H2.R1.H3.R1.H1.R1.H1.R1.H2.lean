import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
namespace Support14H2B3S1T1U2Proof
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
private lemma Bval_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Bval (fun x => g (affMap a b c d tx ty x)) = Bval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖g (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖g y‖ ^ 2) ^ 2) fun _ => rfl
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
private lemma extraG_nonneg (g : F2 -> ℂ) : 0 <= extraG g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)
private lemma extraG_of_affImage_subset (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E T : Finset F2) (hsub : affImage a b c d tx ty E ⊆ T) (mu : ℝ)
    (hT : ∀ g' : F2 -> ℂ, (∀ x : F2, x ∉ T -> g' x = 0) →
      extraG g' + (1 / 4 : ℝ) * Bval g' >= mu * Aval g' ^ 2)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ E -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= mu * Aval g ^ 2 := by
  let e := affEquiv a b c d tx ty hdet
  let g' : F2 -> ℂ := fun y => g (e.symm y)
  have hg_eq : g = fun x => g' (affMap a b c d tx ty x) := by
    funext x; dsimp only [g']; change g x = g (e.symm (e x)); rw [e.symm_apply_apply]
  have hg'_supp : ∀ y : F2, y ∉ T -> g' y = 0 := by
    intro y hy
    apply hsupp (e.symm y)
    intro hm
    exact hy (hsub (Finset.mem_image.mpr ⟨e.symm y, hm, e.apply_symm_apply y⟩))
  have hb := hT g' hg'_supp
  rw [hg_eq, extraG_comp_aff _ _ _ _ _ _ _ hdet, Bval_comp_aff _ _ _ _ _ _ _ hdet,
    Aval_comp_aff _ _ _ _ _ _ _ hdet]
  exact hb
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
private lemma subF2Nat_spec (x y : F2) :
    subF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x - y) := by
  have h : ∀ a b c d : ZMod 5,
      subF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a - c).val + (b - d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)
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
private def evalSp (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0
private lemma evalSp_foldl_shift (xs : List (Nat × Int)) (k : Nat) (init : Int) :
    xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) init =
      init + evalSp xs k := by
  unfold evalSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : a.1 = k
    . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
      rw [ih (init + a.2), ih a.2]; ring
    . have hb : (a.1 == k) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih init
private lemma evalSp_cons (a : Nat × Int) (xs : List (Nat × Int)) (k : Nat) :
    evalSp (a :: xs) k = (if a.1 = k then a.2 else 0) + evalSp xs k := by
  unfold evalSp; simp only [List.foldl_cons]
  by_cases h : a.1 = k
  . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
    exact evalSp_foldl_shift xs k a.2
  . have hb : (a.1 == k) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h, zero_add]
private lemma maxKeySp_spec (xs : List (Nat × Int)) :
    ∀ p ∈ xs, p.1 < xs.foldl (fun acc q => max acc (q.1 + 1)) 0 := by
  have hgen : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have h1 := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) h1.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h1.1)
      . exact h1.2 p hm
  exact (hgen xs 0).2
private def cIntPQ (pts : List Nat) (p_num q_den : Nat) (p0 p1 q0 q1 : Nat) : Int :=
  let L : Int := 4 * (q_den : Int)
  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  let diag : Int :=
    if p0 == q0 && p1 == q1 then
      if p0 == p1 then (q_den : Int) - 4 * (p_num : Int)
      else -(8 * (p_num : Int))
    else 0
  ex + diag
private lemma sum_4tuple_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat -> Nat -> Nat -> Nat -> M) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      F i j k l) =
    ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
      if p.1 = p.2 then
        if q.1 = q.2 then F p.1 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
      else
        if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by

  have h2 : ∀ (G : Nat -> Nat -> M),
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        ∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1 := by
    intro G
    have hsplit : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        G a b = (if a = b then G a a else 0) + (if a < b then G a b else 0) +
          (if b < a then G a b else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      . simp
      . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hL : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        (∑ a ∈ Finset.range m, G a a) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      calc ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b
          = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
              ((if a = b then G a a else 0) + (if a < b then G a b else 0) +
               (if b < a then G a b else 0)) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb
        _ = (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ a ∈ Finset.range m, G a a) +
            ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
            have hd : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) =
                ∑ a ∈ Finset.range m, G a a := Finset.sum_congr rfl fun a ha => by simp [ha]
            have hsw : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) =
                ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G b a else 0 := by
              rw [Finset.sum_comm]
            rw [hd, hsw, add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have hR : (∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1) =
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a <= b then (if a = b then G a a else G a b + G b a) else 0 := by
      have hset : (pairsList m).toFinset =
          (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
        ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega
      rw [hset, Finset.sum_filter, Finset.sum_product]
    rw [hL, hR]
    have hsplitR : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
          (if a = b then G a a else 0) + (if a < b then G a b + G b a else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [le_of_lt hlt, ne_of_lt hlt, hlt]
      . simp
      . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hR2 : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
        (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplitR a ha b hb
    rw [hR2]
    congr 1
    exact (Finset.sum_congr rfl fun a ha => by simp [ha]).symm

  calc (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
      = ∑ i ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
            = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_comm
    _ = ∑ p ∈ (pairsList m).toFinset,
          if p.1 = p.2 then ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.1
          else (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.2) +
               (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.2 j k p.1) :=
        h2 (fun i l => ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l)
    _ = ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
          if p.1 = p.2 then
            if q.1 = q.2 then F p.1 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
          else
            if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = p.2
        . simp only [hp, ↓reduceIte]
          exact h2 (fun j k => F p.2 j k p.2)
        . simp only [hp, ↓reduceIte]
          rw [h2 (fun j k => F p.1 j k p.2), h2 (fun j k => F p.2 j k p.1),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by
            split_ifs <;> abel
private lemma diag_dom_herm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (R : ι -> ι -> ℝ) (hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p)
    (hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| <= R p p)
    (u : ι -> ℂ) :
    0 <= (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re := by
  have hre : (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re =
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re := by
    simp only [Complex.re_sum, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre]
  have hterm : ∀ p ∈ s, ∀ q ∈ s,
      (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
        R p q * (u p * star (u q)).re := by
    intro p _ q _
    by_cases hpq : p = q
    . subst hpq
      have h1 : (u p * star (u p)).re = ‖u p‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [if_pos rfl, h1]
    . simp only [hpq, ↓reduceIte]
      have h1 : |(u p * star (u q)).re| <= ‖u p‖ * ‖u q‖ := by
        calc |(u p * star (u q)).re| <= ‖u p * star (u q)‖ := Complex.abs_re_le_norm _
          _ = ‖u p‖ * ‖u q‖ := by rw [norm_mul, norm_star]
      have h2 : ‖u p‖ * ‖u q‖ <= (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖u p‖ - ‖u q‖)]
      have h3 : |R p q * (u p * star (u q)).re| <= |R p q| * ((‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (abs_nonneg _)
      have h4 := neg_abs_le (R p q * (u p * star (u q)).re)
      linarith
  have hsum_le :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
  have hsplit :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
      ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
    have hinner : ∀ p ∈ s,
        (∑ q ∈ s, if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
        R p p * ‖u p‖ ^ 2 - (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 -
          (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2 := by
      intro p hp
      rw [← Finset.add_sum_erase s _ hp]
      simp only [↓reduceIte]
      have hrest : ∑ q ∈ s.erase p,
          (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
          ∑ q ∈ s.erase p, (-(1 / 2 : ℝ) * (|R p q| * ‖u p‖ ^ 2) +
            -(1 / 2 : ℝ) * (|R p q| * ‖u q‖ ^ 2)) :=
        Finset.sum_congr rfl fun q hq => by
          simp only [Ne.symm (Finset.mem_erase.mp hq).1, ↓reduceIte]; ring
      rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hsym_sum :
        (∑ p ∈ s, (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ p ∈ s, (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
      have h1 : ∀ p ∈ s, (∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ q ∈ s, if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0 := by
        intro p hp
        rw [← Finset.add_sum_erase s (fun q => if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) hp]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
      rw [← Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ q ∈ s, ∑ p ∈ s, (if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) =
          ∑ q ∈ s, (∑ p ∈ s.erase q, |R q p|) * ‖u q‖ ^ 2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← Finset.add_sum_erase s _ hq]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp => by
          have hne := (Finset.mem_erase.mp hp).1
          simp only [hne, not_false_eq_true, ↓reduceIte]
          rw [hsym p (Finset.mem_erase.mp hp).2 q hq]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hsym_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hnn : 0 <= ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sub_nonneg.mpr (hdd p hp)) (sq_nonneg _)
  linarith
private lemma cIntPQ_symm (pts : List Nat) (p_num q_den : Nat)
    (p0 p1 q0 q1 : Nat) :
    cIntPQ pts p_num q_den p0 p1 q0 q1 = cIntPQ pts p_num q_den q0 q1 p0 p1 := by
  have hhit : ∀ i j k l,
      (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
       subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) =
      (subF2Nat (getDNat pts k) (getDNat pts l) != 0 &&
       subF2Nat (getDNat pts k) (getDNat pts l) == subF2Nat (getDNat pts i) (getDNat pts j)) := by
    intro i j k l
    by_cases h1 : subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l)
    . rw [h1]
    . have h2 : subF2Nat (getDNat pts k) (getDNat pts l) ≠
          subF2Nat (getDNat pts i) (getDNat pts j) := Ne.symm h1
      have hb1 : (subF2Nat (getDNat pts i) (getDNat pts j) ==
          subF2Nat (getDNat pts k) (getDNat pts l)) = false := beq_false_of_ne h1
      have hb2 : (subF2Nat (getDNat pts k) (getDNat pts l) ==
          subF2Nat (getDNat pts i) (getDNat pts j)) = false := beq_false_of_ne h2
      rw [hb1, hb2, Bool.and_false, Bool.and_false]
  unfold cIntPQ
  dsimp only
  have hdiag :
      (if (p0 == q0 && p1 == q1) = true then
        if (p0 == p1) = true then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
       else 0) =
      (if (q0 == p0 && q1 == p1) = true then
        if (q0 == q1) = true then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
       else 0) := by
    by_cases h0 : p0 = q0
    . subst h0
      by_cases h1 : p1 = q1
      . subst h1; rfl
      . have h1' : q1 ≠ p1 := Ne.symm h1; simp [h1, h1']
    . have h0' : q0 ≠ p0 := Ne.symm h0; simp [h0, h0']
  rw [hdiag]
  congr 1
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  . subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; rw [hhit]
  . subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p0, hhit p0 q1 q0 p0]; ring
  . subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte]
    rw [hhit p0 q0 q0 p1, hhit p1 q0 q0 p0]; ring
  . simp only [beq_iff_eq, hp, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p1, hhit p0 q1 q0 p1, hhit p1 q0 q1 p0, hhit p1 q1 q0 p0]; ring
private lemma phi_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (hvalid : ptsValid pts = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (pairsList pts.length).toFinset, ∑ q ∈ (pairsList pts.length).toFinset,
        ((cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) *
          (g (f2OfNat (getDNat pts p.1)) * g (f2OfNat (getDNat pts p.2))) *
          star (g (f2OfNat (getDNat pts q.1)) * g (f2OfNat (getDNat pts q.2))) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let L : Int := 4 * (q_den : Int)
  let E := setOfPts pts
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

  have hex_eq : ((extraG g : ℝ) : ℂ) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
           subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
        then u (i, l) * star (u (j, k)) else 0 := by
    unfold extraG
    rw [Complex.ofReal_sum]
    have hac_expand : ∀ h : F2,
        ac g h = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h then
            z i * star (z j) else 0 := by
      intro h
      have h1 : ac g h = ∑ x ∈ E, g (x + h) * star (g x) := by
        unfold ac; symm
        exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      have h2 : ∑ x ∈ E, g (x + h) * star (g x) =
          ∑ x ∈ E, ∑ y ∈ E, if y - x = h then g y * star (g x) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxh : x + h ∈ E
        . rw [Finset.sum_eq_single (x + h)]
          . rw [if_pos (by abel)]
          . intro y _ hy; have hne : y - x ≠ h := fun heq => hy (by rw [← heq]; abel); rw [if_neg hne]
          . intro hn; exact absurd hxh hn
        . rw [hsupp _ hxh, zero_mul]; symm
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y - x ≠ h := fun heq => hxh (by
            have : x + h = y := by rw [← heq]; abel
            rwa [this])
          rw [if_neg hne]
      rw [h1, h2]
      dsimp only [E]
      rw [sum_setOfPts pts hnd hlt]
      simp_rw [sum_setOfPts pts hnd hlt]
      rw [Finset.sum_comm]
    have hterm_h : ∀ h ∈ Finset.univ.erase (0 : F2),
        ((‖ac g h‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h ∧
               f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
            then u (i, l) * star (u (j, k)) else 0 := by
      intro h _
      rw [hnorm, hac_expand h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h1 : f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h <;>
        by_cases h2 : f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
      . rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        dsimp only [u]; rw [star_mul, star_mul, star_star]; ring
      . rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 hc.2), star_zero, mul_zero]
      . rw [if_neg h1, if_pos h2, if_neg (fun hc => h1 hc.1), zero_mul]
      . rw [if_neg h1, if_neg h2, if_neg (fun hc => h1 hc.1), zero_mul]
    rw [Finset.sum_congr rfl hterm_h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (Finset.mem_range.mp hi))
    have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (Finset.mem_range.mp hj))
    have hlk : getDNat pts k < 25 := hlt _ (getDNat_mem pts k (Finset.mem_range.mp hk))
    have hll : getDNat pts l < 25 := hlt _ (getDNat_mem pts l (Finset.mem_range.mp hl))
    set d1F := f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j)
    set d2F := f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l)
    have hd1 : natOfF2 d1F = subF2Nat (getDNat pts i) (getDNat pts j) := by
      dsimp only [d1F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj]
    have hd2 : natOfF2 d2F = subF2Nat (getDNat pts k) (getDNat pts l) := by
      dsimp only [d2F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hlk, natOfF2_f2OfNat _ hll]
    have hnat0 : natOfF2 (0 : F2) = 0 := by decide
    have h0eq : d1F = 0 ↔ subF2Nat (getDNat pts i) (getDNat pts j) = 0 := by
      rw [← hd1]; constructor
      . intro h; rw [h, hnat0]
      . intro h; apply natOfF2_inj; rw [h, hnat0]
    have heq12 : d1F = d2F ↔ subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l) := by
      rw [← hd1, ← hd2]; exact ⟨congrArg natOfF2, fun h => natOfF2_inj h⟩
    by_cases hnz : d1F = 0
    . have hnz' := h0eq.mp hnz
      rw [if_neg (fun hc => hc.1 hnz')]
      refine Finset.sum_eq_zero fun h hh => ?_
      have hne0 := (Finset.mem_erase.mp hh).1
      rw [if_neg (fun ⟨hc, _⟩ => hne0 (hc.symm.trans hnz))]
    . have hnz' : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 := fun hc => hnz (h0eq.mpr hc)
      rw [Finset.sum_eq_single d1F]
      . by_cases he : d1F = d2F
        . have he' := heq12.mp he
          rw [if_pos ⟨rfl, he.symm⟩, if_pos ⟨hnz', he'⟩]
        . have he' : subF2Nat (getDNat pts i) (getDNat pts j) ≠
              subF2Nat (getDNat pts k) (getDNat pts l) := fun hc => he (heq12.mpr hc)
          rw [if_neg (fun hc => he hc.2.symm), if_neg (fun hc => he' hc.2)]
      . intro h _ hne; rw [if_neg (fun hc => hne hc.1.symm)]
      . intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩) hnot

  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  have hex_reg :
      ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == p.2 then
              if q.1 == q.2 then hit p.1 q.1 q.1 p.1
              else hit p.1 q.1 q.2 p.1 + hit p.1 q.2 q.1 p.1
            else
              if q.1 == q.2 then hit p.1 q.1 q.1 p.2 + hit p.2 q.1 q.1 p.1
              else hit p.1 q.1 q.2 p.2 + hit p.1 q.2 q.1 p.2 +
                   hit p.2 q.1 q.2 p.1 + hit p.2 q.2 q.1 p.1 : Int) : ℝ) : ℂ) *
            u p * star (u q) := by
    push_cast; rw [hex_eq, Finset.mul_sum]
    have hmul4 :
        (∑ i ∈ Finset.range m, ((4 : ℂ) * (q_den : ℂ)) *
          ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
               subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
            then u (i, l) * star (u (j, k)) else 0) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((hit i j k l : ℝ) : ℂ) * (u (i, l) * star (u (j, k))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [hit]
      by_cases hc : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
          subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hc
        rw [if_pos hc, if_pos hb]; dsimp only [L]; push_cast; ring
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = false := by
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
          tauto
        rw [if_neg hc, if_neg (by rw [hb]; decide)]; simp
    rw [hmul4, sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    . subst hp; subst hq; rw [if_pos rfl, if_pos rfl, if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _)]; ring
    . subst hp
      rw [if_pos rfl, if_neg hq, if_pos (beq_self_eq_true _), if_neg (by simp [hq])]
      push_cast; rw [hu_comm q1 q0]; ring
    . subst hq
      rw [if_neg hp, if_pos rfl, if_neg (by simp [hp]), if_pos (beq_self_eq_true _)]
      push_cast; rw [hu_comm p1 p0]; ring
    . rw [if_neg hp, if_neg hq, if_neg (by simp [hp]), if_neg (by simp [hq])]
      push_cast; rw [hu_comm p1 p0, hu_comm q1 q0]; ring

  have hdiag_eq :
      (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q) := by
    have hdiag_sum :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ p ∈ Pset,
          (((if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) : ℂ) *
            ((‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p]
      . simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_assoc]
        congr 1; dsimp only [u]
        rw [Complex.ofReal_mul, hnorm, hnorm, star_mul]; ring
      . intro q _ hqp
        have hne : (p.1 == q.1 && p.2 == q.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra h; push Not at h; exact hqp (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      . intro hnot; exact absurd hp hnot
    rw [hdiag_sum]
    have hA : Aval g = ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 := by
      have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hB : Bval g = ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := by
      have hsub : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hset : Pset = (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
      ext p; simp only [Pset, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product]
    have hreal : (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0 := by
      rw [hA, hB, sq, Finset.sum_mul]
      have hsq_exp : (∑ i ∈ Finset.range m, ‖z i‖ ^ 2 * ∑ j ∈ Finset.range m, ‖z j‖ ^ 2) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsq_exp]
      have hA2 : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2) =
          (∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2) +
          2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            ‖z i‖ ^ 2 * ‖z j‖ ^ 2 = (if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
              (if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
              (if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
          . simp; ring
          . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
        calc ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2
            = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
              (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
              (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
          _ = _ := by
              have hd : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) =
                  ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun i hi => by simp [hi]
              have hsw : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) =
                  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              rw [hd, hsw]; ring
      rw [hA2]
      have hR : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0) =
          (∑ i ∈ Finset.range m, ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            (if i <= j then
              ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
            else 0) =
            (if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
            (if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          . simp only [le_of_lt hlt, ↓reduceIte, beq_iff_eq, ne_of_lt hlt, hlt, zero_add]
            push_cast; ring
          . simp only [le_refl, ↓reduceIte, beq_self_eq_true, lt_self_iff_false, add_zero]
            push_cast; ring
          . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
        calc _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                  if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
                ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                  if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
          _ = _ := by
              congr 1; exact Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [hR, ← Finset.mul_sum]
      have hpull : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) =
          -(8 * (p_num : ℝ)) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hpull]; ring
    rw [hreal]; push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i <= j <;> by_cases heq : i = j <;> simp [hij, heq]
  have hadd : ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) + (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hadd, hex_reg, hdiag_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold cIntPQ; dsimp only [hit, L]; push_cast; ring
private def get3H (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD k []
private def get3G (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD (k - j) []
private def spSortedFrom (lo : Nat) : List (Nat × Int) -> Bool
  | [] => true
  | (k, _) :: rest => decide (lo <= k) && spSortedFrom (k + 1) rest
private lemma evalSp_eq_zero_of_lt {lo k : Nat} {xs : List (Nat × Int)}
    (hs : spSortedFrom lo xs = true) (hk : k < lo) : evalSp xs k = 0 := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih =>
    simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [evalSp_cons, if_neg (by omega), zero_add]
    exact ih hs.2 (by omega)
private def dotSpFuel : Nat -> List (Nat × Int) -> List (Nat × Int) -> Int -> Int
  | 0, _, _, acc => acc
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | n + 1, (i, a) :: xs, (j, b) :: ys, acc =>
    if i == j then dotSpFuel n xs ys (acc + a * b)
    else if i < j then dotSpFuel n xs ((j, b) :: ys) acc
    else dotSpFuel n ((i, a) :: xs) ys acc
private def dotSpM (xs ys : List (Nat × Int)) : Int :=
  match xs, ys with
  | [], _ => 0
  | _, [] => 0
  | _, _ => dotSpFuel (xs.length + ys.length) xs ys 0
private lemma dotSpFuel_eq_sum_range (n : Nat) (xs ys : List (Nat × Int)) (acc : Int)
    (lo K : Nat) (hn : xs.length + ys.length <= n)
    (hxs : spSortedFrom lo xs = true) (hys : spSortedFrom lo ys = true)
    (hxK : ∀ p ∈ xs, p.1 < K) (hyK : ∀ p ∈ ys, p.1 < K) :
    dotSpFuel n xs ys acc = acc + ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  induction n generalizing xs ys acc lo with
  | zero =>
    have hxl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxl; simp [dotSpFuel, evalSp]
  | succ n ih =>
    cases xs with
    | nil => simp [dotSpFuel, evalSp]
    | cons p xs =>
      cases ys with
      | nil => simp [dotSpFuel, evalSp]
      | cons q ys =>
        rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
        simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hxs hys
        simp only [List.length_cons] at hn
        dsimp only [dotSpFuel]
        by_cases hij : i = j
        . subst hij
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih xs ys (acc + a * b) (i + 1) (by omega) hxs.2 hys.2
            (fun r hr => hxK r (List.mem_cons_of_mem _ hr))
            (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
          have hiK : i ∈ Finset.range K := Finset.mem_range.mpr (hxK (i, a) (List.mem_cons_self ..))
          have hsplit : ∑ r ∈ Finset.range K, evalSp ((i, a) :: xs) r * evalSp ((i, b) :: ys) r =
              a * b + ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
            rw [← Finset.add_sum_erase _ _ hiK, ← Finset.add_sum_erase (Finset.range K) (fun r => evalSp xs r * evalSp ys r) hiK]
            have hxi := evalSp_eq_zero_of_lt hxs.2 (Nat.lt_succ_self i)
            have hyi := evalSp_eq_zero_of_lt hys.2 (Nat.lt_succ_self i)
            rw [evalSp_cons, evalSp_cons, if_pos rfl, if_pos rfl, hxi, hyi, add_zero, add_zero, zero_mul, zero_add]
            congr 1; refine Finset.sum_congr rfl fun r hr => ?_
            have hne : i ≠ r := Ne.symm (Finset.mem_erase.mp hr).1
            rw [evalSp_cons, evalSp_cons, if_neg hne, if_neg hne, zero_add, zero_add]
          rw [hsplit]; ring
        . have hbeq : (i == j) = false := beq_false_of_ne hij
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < j
          . simp only [hlt, ↓reduceIte]
            have hys' : spSortedFrom (i + 1) ((j, b) :: ys) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hys.2⟩
            rw [ih xs ((j, b) :: ys) acc (i + 1) (by simp only [List.length_cons]; omega) hxs.2 hys'
              (fun r hr => hxK r (List.mem_cons_of_mem _ hr)) hyK]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (i, a) xs r]
            by_cases hri : i = r
            . subst hri; rw [evalSp_eq_zero_of_lt hys' (Nat.lt_succ_self i)]; ring
            . dsimp only; rw [if_neg hri, zero_add]
          . simp only [hlt, ↓reduceIte]
            have hgt : j < i := by omega
            have hxs' : spSortedFrom (j + 1) ((i, a) :: xs) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hxs.2⟩
            rw [ih ((i, a) :: xs) ys acc (j + 1) (by simp only [List.length_cons]; omega) hxs' hys.2 hxK
              (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (j, b) ys r]
            by_cases hrj : j = r
            . subst hrj; rw [evalSp_eq_zero_of_lt hxs' (Nat.lt_succ_self j)]; ring
            . dsimp only; rw [if_neg hrj, zero_add]
private lemma dotSpM_eq_sum_range (xs ys : List (Nat × Int)) (K : Nat)
    (hxs : spSortedFrom 0 xs = true) (hys : spSortedFrom 0 ys = true)
    (hxK : ∀ p ∈ xs, p.1 < K) (hyK : ∀ p ∈ ys, p.1 < K) :
    dotSpM xs ys = ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  cases xs with
  | nil => simp [dotSpM, evalSp]
  | cons p xs =>
    cases ys with
    | nil => simp [dotSpM, evalSp]
    | cons q ys =>
      change dotSpFuel ((p :: xs).length + (q :: ys).length) (p :: xs) (q :: ys) 0 = _
      rw [dotSpFuel_eq_sum_range _ _ _ 0 0 K (le_refl _) hxs hys hxK hyK, zero_add]
private lemma dotSpM_comm (xs ys : List (Nat × Int))
    (hxs : spSortedFrom 0 xs = true) (hys : spSortedFrom 0 ys = true) :
    dotSpM xs ys = dotSpM ys xs := by
  let K := max (xs.foldl (fun acc q => max acc (q.1 + 1)) 0)
               (ys.foldl (fun acc q => max acc (q.1 + 1)) 0)
  have hxK : ∀ p ∈ xs, p.1 < K := fun p hp => Nat.lt_of_lt_of_le (maxKeySp_spec xs p hp) (le_max_left _ _)
  have hyK : ∀ p ∈ ys, p.1 < K := fun p hp => Nat.lt_of_lt_of_le (maxKeySp_spec ys p hp) (le_max_right _ _)
  rw [dotSpM_eq_sum_range xs ys K hxs hys hxK hyK, dotSpM_eq_sum_range ys xs K hys hxs hyK hxK]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private def sp4Sorted (L : List (List (List (List (Nat × Int))))) : Bool :=
  L.all fun a => a.all fun b => b.all fun c => spSortedFrom 0 c
private def maxKeySp4 (L : List (List (List (List (Nat × Int))))) : Nat :=
  L.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) 0
private lemma getD_mem_or_eq {α : Type} (l : List α) (k : Nat) (d : α) :
    l.getD k d = d \/ l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => left; rfl
  | some x => right; exact List.mem_of_getElem? h
private lemma sp4Sorted_get (L : List (List (List (List (Nat × Int))))) (hs : sp4Sorted L = true)
    (a b c : Nat) : spSortedFrom 0 (((L.getD a []).getD b []).getD c []) = true := by
  rcases getD_mem_or_eq L a [] with ha | ha
  . rw [ha]; rfl
  . rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    . rw [hb]; rfl
    . rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      . rw [hc]; rfl
      . unfold sp4Sorted at hs
        exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hs _ ha) _ hb) _ hc
private lemma maxKeySp4_spec (L : List (List (List (List (Nat × Int))))) (a b c : Nat) :
    ∀ p ∈ (((L.getD a []).getD b []).getD c []), p.1 < maxKeySp4 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hr := ih (max init (x.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      . exact hr.2 p hm
  have h2 : ∀ (l : List (List (Nat × Int))) (init : Nat),
      init <= l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ d ∈ l, ∀ p ∈ d, p.1 < l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h1 x init; have hxs := ih (x.foldl (fun a3 q => max a3 (q.1 + 1)) init)
      refine ⟨le_trans hx.1 hxs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 p hp) hxs.1
      . exact hxs.2 d hm p hp
  have h3 : ∀ (l : List (List (List (Nat × Int)))) (init : Nat),
      init <= l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ c ∈ l, ∀ d ∈ c, ∀ p ∈ d, p.1 < l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h2 x init
      have hxs := ih (x.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init)
      refine ⟨le_trans hx.1 hxs.1, fun c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 d hd p hp) hxs.1
      . exact hxs.2 c hm d hd p hp
  have h4 : ∀ (l : List (List (List (List (Nat × Int))))) (init : Nat),
      init <= l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init ∧
      ∀ b ∈ l, ∀ c ∈ b, ∀ d ∈ c, ∀ p ∈ d,
        p.1 < l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h3 x init
      have hxs := ih (x.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init)
      refine ⟨le_trans hx.1 hxs.1, fun b hb c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 c hc d hd p hp) hxs.1
      . exact hxs.2 b hm c hc d hd p hp
  rcases getD_mem_or_eq L a [] with ha | ha
  . rw [ha]; intro p hp; simp at hp
  . rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    . rw [hb]; intro p hp; simp at hp
    . rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      . rw [hc]; intro p hp; simp at hp
      . exact (h4 L 0).2 _ ha _ hb _ hc
private def mkDiffTbl (pts : List Nat) : List (List Nat) :=
  pts.map fun x => pts.map fun y => subF2Nat x y
private def getDiff (dt : List (List Nat)) (i j : Nat) : Nat :=
  (dt.getD i []).getD j 0
private lemma getDiff_mkDiffTbl (pts : List Nat) (i j : Nat)
    (hi : i < pts.length) (hj : j < pts.length) :
    getDiff (mkDiffTbl pts) i j = subF2Nat (getDNat pts i) (getDNat pts j) := by
  unfold getDiff mkDiffTbl
  have hi' : i < (pts.map fun x => pts.map fun y => subF2Nat x y).length := by simp [hi]
  have hj' : j < (pts.map fun y => subF2Nat pts[i] y).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hj',
    List.getElem_map, getDNat_eq_getElem pts i hi, getDNat_eq_getElem pts j hj]
private def sumRangeInt : Nat -> Nat -> (Nat -> Int) -> Int -> Int
  | 0, _, _, acc => acc
  | k + 1, i, f, acc => sumRangeInt k (i + 1) f (acc + f i)
private def allRangeBool : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (i + 1) f
private lemma sumRangeInt_eq (k i : Nat) (f : Nat -> Int) (acc : Int) :
    sumRangeInt k i f acc = acc + ∑ d ∈ Finset.range k, f (i + d) := by
  induction k generalizing i acc with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt, ih (i + 1) (acc + f i), Finset.sum_range_succ']
    have hshift : ∀ d, i + 1 + d = i + (d + 1) := fun d => by omega
    simp_rw [hshift]; simp only [add_zero]; ring
private lemma allRangeBool_iff (k i : Nat) (f : Nat -> Bool) :
    allRangeBool k i f = true ↔ ∀ x, i <= x -> x < i + k -> f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Bool.and_eq_true, ih (i + 1)]
    constructor
    . rintro ⟨h0, hr⟩ x hge hlt
      by_cases hx : x = i
      . subst hx; exact h0
      . exact hr x (by omega) (by omega)
    . intro h; exact ⟨h i (le_refl _) (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩
private def cIntFast (dt : List (List Nat)) (L q_den4p q_den8p : Int) (p0 p1 q0 q1 : Nat) : Int :=
  let hit (i j k l : Nat) : Int :=
    let d1 := getDiff dt i j
    if d1 != 0 && d1 == getDiff dt k l then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  if p0 == q0 && p1 == q1 then
    if p0 == p1 then ex + q_den4p else ex - q_den8p
  else ex
private lemma cIntFast_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (p0 p1 q0 q1 : Nat) (hp0 : p0 < pts.length) (hp1 : p1 < pts.length)
    (hq0 : q0 < pts.length) (hq1 : q1 < pts.length) :
    cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
      (8 * (p_num : Int)) p0 p1 q0 q1 = cIntPQ pts p_num q_den p0 p1 q0 q1 := by
  unfold cIntFast cIntPQ
  have hd : ∀ a b, a < pts.length -> b < pts.length →
      getDiff (mkDiffTbl pts) a b = subF2Nat (getDNat pts a) (getDNat pts b) :=
    fun a b ha hb => getDiff_mkDiffTbl pts a b ha hb
  dsimp only
  simp only [hd p0 q0 hp0 hq0, hd q0 p0 hq0 hp0, hd p0 q1 hp0 hq1, hd q1 p0 hq1 hp0,
    hd p1 q0 hp1 hq0, hd q0 p1 hq0 hp1, hd p1 q1 hp1 hq1, hd q1 p1 hq1 hp1]
  split_ifs <;> ring
private def c3IntFast (dt : List (List Nat)) (L q_den4p q_den8p : Int)
    (p0 p1 p2 q0 q1 q2 : Nat) : Int :=
  let one (s a0 a1 : Nat) : Int :=
    let r0 := if s == q0 then cIntFast dt L q_den4p q_den8p a0 a1 q1 q2 else 0
    let r1 := if q1 != q0 && s == q1 then cIntFast dt L q_den4p q_den8p a0 a1 q0 q2 else 0
    let r2 := if q2 != q1 && s == q2 then cIntFast dt L q_den4p q_den8p a0 a1 q0 q1 else 0
    r0 + r1 + r2
  let t0 := one p0 p1 p2
  let t1 := if p1 != p0 then one p1 p0 p2 else 0
  let t2 := if p2 != p1 then one p2 p0 p1 else 0
  t0 + t1 + t2
private def spH2Fast (LH : List (List (List (List (Nat × Int)))))
    (p0 p1 p2 q0 q1 q2 : Nat) : Int :=
  let one (k x y : Nat) : Int :=
    let r0 := dotSpM (get3H LH q1 q2 k) (get3H LH x y q0)
    let r1 := if q1 != q0 then dotSpM (get3H LH q0 q2 k) (get3H LH x y q1) else 0
    let r2 := if q2 != q1 then dotSpM (get3H LH q0 q1 k) (get3H LH x y q2) else 0
    r0 + r1 + r2
  let t0 := one p0 p1 p2
  let t1 := if p1 != p0 then one p1 p0 p2 else 0
  let t2 := if p2 != p1 then one p2 p0 p1 else 0
  t0 + t1 + t2
private def spHerm2CheckOne (dt : List (List Nat)) (m : Nat) (L q_den4p q_den8p S2 T2 : Int)
    (LH LG : List (List (List (List (Nat × Int))))) (p0 p1 p2 : Nat) : Bool :=
  let lgp := get3G LG p0 p1 p2
  let rPP : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p0 p1 p2 p0 p1 p2 - spH2Fast LH p0 p1 p2 p0 p1 p2) - dotSpM lgp lgp
  let offSum : Int :=
    sumRangeInt m 0 (fun q0 =>
      sumRangeInt (m - q0) q0 (fun q1 =>
        sumRangeInt (m - q1) q1 (fun q2 =>
          if p0 == q0 && p1 == q1 && p2 == q2 then 0
          else
            let rPQ : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p0 p1 p2 q0 q1 q2 - spH2Fast LH p0 p1 p2 q0 q1 q2) - dotSpM lgp (get3G LG q0 q1 q2)
            if rPQ < 0 then -rPQ else rPQ) 0) 0) 0
  rPP >= offSum
private def h2c (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int))))) (p0 p1 : Nat) : Bool :=
  ptsValid pts && !pts.isEmpty && q_den > 0 && S > 0 && T > 0 &&
  let dt := mkDiffTbl pts
  let m := pts.length
  let L : Int := 4 * (q_den : Int)
  let q_den4p : Int := (q_den : Int) - 4 * (p_num : Int)
  let q_den8p : Int := 8 * (p_num : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  allRangeBool (m - p1) p1 (fun p2 =>
    spHerm2CheckOne dt m L q_den4p q_den8p S2 T2 LH LG p0 p1 p2)
private def triplesSet (m : Nat) : Finset (Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter fun t => t.1 <= t.2.1 /\ t.2.1 <= t.2.2
private def sort3 (s a b : Nat) : Nat × Nat × Nat :=
  if s <= a then (s, a, b)
  else if s <= b then (a, s, b)
  else (a, b, s)
private lemma mem_triplesSet_iff (m : Nat) (t : Nat × Nat × Nat) :
    t ∈ triplesSet m ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2 /\ t.2.2 < m := by
  unfold triplesSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma sum_triplesSet_eq {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat -> Nat -> Nat -> M) :
    ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ d1 ∈ Finset.range (m - q0), ∑ d2 ∈ Finset.range (m - (q0 + d1)),
        F q0 (q0 + d1) (q0 + d1 + d2) := by
  have h1 : ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ q1 ∈ Finset.range m, ∑ q2 ∈ Finset.range m,
        if q0 <= q1 /\ q1 <= q2 then F q0 q1 q2 else 0 := by
    unfold triplesSet
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q0 _ => by rw [Finset.sum_product]
  rw [h1]
  refine Finset.sum_congr rfl fun q0 hq0 => ?_
  have hq0m : q0 < m := Finset.mem_range.mp hq0
  have hinner : ∀ q1 ∈ Finset.range m,
      (∑ q2 ∈ Finset.range m, if q0 <= q1 /\ q1 <= q2 then F q0 q1 q2 else 0) =
      if q0 <= q1 then ∑ d2 ∈ Finset.range (m - q1), F q0 q1 (q1 + d2) else 0 := by
    intro q1 hq1
    have hq1m : q1 < m := Finset.mem_range.mp hq1
    by_cases h01 : q0 <= q1
    . simp only [h01, true_and, ↓reduceIte]
      have hfil : (∑ q2 ∈ Finset.range m, if q1 <= q2 then F q0 q1 q2 else 0) =
          ∑ q2 ∈ (Finset.range m).filter (fun q2 => q1 <= q2), F q0 q1 q2 := (Finset.sum_filter _ _).symm
      rw [hfil]
      refine Finset.sum_bij (fun q2 _ => q2 - q1) (fun q2 hq2 => ?_) (fun a ha b hb h => ?_)
        (fun d hd => ⟨q1 + d, ?_, by omega⟩) (fun q2 hq2 => ?_)
      . simp only [Finset.mem_filter, Finset.mem_range] at hq2 ⊢; omega
      . simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      . simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
      . simp only [Finset.mem_filter, Finset.mem_range] at hq2; congr 1; omega
    . simp only [h01, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_bij (fun q1 _ => q1 - q0) (fun q1 hq1 => ?_) (fun a ha b hb h => ?_)
    (fun d hd => ⟨q0 + d, ?_, by omega⟩) (fun q1 hq1 => ?_)
  . simp only [Finset.mem_filter, Finset.mem_range] at hq1 ⊢; omega
  . simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
  . simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
  . simp only [Finset.mem_filter, Finset.mem_range] at hq1
    have hqeq : q0 + (q1 - q0) = q1 := by omega
    rw [hqeq]
private lemma sum_s_pair_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (G : Nat -> Nat -> Nat -> M) :
    (∑ s ∈ Finset.range m, ∑ p ∈ (pairsList m).toFinset, G s p.1 p.2) =
    ∑ t ∈ triplesSet m,
      (G t.1 t.2.1 t.2.2 +
       (if t.2.1 ≠ t.1 then G t.2.1 t.1 t.2.2 else 0) +
       (if t.2.2 ≠ t.2.1 then G t.2.2 t.1 t.2.1 else 0)) := by
  have hPset : (pairsList m).toFinset = (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 <= p.2 := by
    ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  rw [hPset]
  let P := (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 <= p.2
  rw [← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.range m ×ˢ P, sort3 x.1 x.2.1 x.2.2 ∈ triplesSet m := by
    intro x hx; rcases x with ⟨s, ⟨a, b⟩⟩
    simp only [Finset.mem_product, Finset.mem_range, P, Finset.mem_filter] at hx
    rw [mem_triplesSet_iff]; dsimp only [sort3]; split_ifs <;> dsimp only <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
  rw [mem_triplesSet_iff] at hp; dsimp only at hp
  rcases hp with ⟨h01, h12, h2m⟩
  have hmem_fib : ∀ s a b, (s, (a, b)) ∈ (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) ↔
      (s = p0 /\ a = p1 /\ b = p2) \/ (s = p1 /\ a = p0 /\ b = p2) \/ (s = p2 /\ a = p0 /\ b = p1) := by
    intro s a b
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    . rintro ⟨⟨hs, ⟨ha, hb⟩, hab⟩, hsort⟩
      unfold sort3 at hsort
      split_ifs at hsort with h1 h2
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    . rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, h12⟩, ?_⟩; unfold sort3; simp [h01]
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, by omega⟩, ?_⟩; unfold sort3
        by_cases heq : s = a
        . rw [heq]; simp
        . have hlt : ¬(s <= a) := by omega
          simp [hlt, h12]
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, h01⟩, ?_⟩; unfold sort3
        by_cases h1 : s <= a
        . have e1 : a = b := by omega
          have e2 : b = s := by omega
          rw [e1, e2]; simp
        . by_cases h2 : s <= b
          . have e2 : b = s := by omega
            rw [e2]; simp [h1]
          . simp [h1, h2]
  by_cases e01 : p1 = p0 <;> by_cases e12 : p2 = p1
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) = {(p0, (p1, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12, e01]; tauto
    rw [hfib, Finset.sum_singleton]; simp [e12, e01]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e01]; tauto
    have hne : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (by have := (Prod.mk.inj h).1; omega)
    have he20 : p2 ≠ p0 := by omega
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, he20]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12]; tauto
    have hne : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, e12]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩
      rw [hmem_fib, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    have hne1 : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    have hne2 : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => by have := (Prod.mk.inj h).1; omega
    have hne3 : (p1, (p0, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    simp only [e01, e12, ne_eq, not_false_eq_true, ↓reduceIte, add_assoc]
private lemma sum3x3_symm (F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int)
    (hs : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1)
    (p0 p1 p2 q0 q1 q2 : Nat) :
    let row (s a0 a1 : Nat) : Int :=
      F s a0 a1 q0 q1 q2 +
      (if (q1 != q0) = true then F s a0 a1 q1 q0 q2 else 0) +
      (if (q2 != q1) = true then F s a0 a1 q2 q0 q1 else 0)
    let col (r b0 b1 : Nat) : Int :=
      F r b0 b1 p0 p1 p2 +
      (if (p1 != p0) = true then F r b0 b1 p1 p0 p2 else 0) +
      (if (p2 != p1) = true then F r b0 b1 p2 p0 p1 else 0)
    row p0 p1 p2 + (if (p1 != p0) = true then row p1 p0 p2 else 0) +
      (if (p2 != p1) = true then row p2 p0 p1 else 0) =
    col q0 q1 q2 + (if (q1 != q0) = true then col q1 q0 q2 else 0) +
      (if (q2 != q1) = true then col q2 q0 q1 else 0) := by
  dsimp only
  rw [hs p0 p1 p2 q0 q1 q2, hs p0 p1 p2 q1 q0 q2, hs p0 p1 p2 q2 q0 q1,
    hs p1 p0 p2 q0 q1 q2, hs p1 p0 p2 q1 q0 q2, hs p1 p0 p2 q2 q0 q1,
    hs p2 p0 p1 q0 q1 q2, hs p2 p0 p1 q1 q0 q2, hs p2 p0 p1 q2 q0 q1]
  by_cases hp1 : (p1 != p0) = true <;> by_cases hp2 : (p2 != p1) = true <;>
    by_cases hq1 : (q1 != q0) = true <;> by_cases hq2 : (q2 != q1) = true <;>
    simp only [hp1, hp2, hq1, hq2, Bool.false_eq_true, ↓reduceIte] <;> ring
private lemma c3IntFast_symm (pts : List Nat) (p_num q_den : Nat)
    (p0 p1 p2 q0 q1 q2 : Nat)
    (hp0 : p0 < pts.length) (hp1 : p1 < pts.length) (hp2 : p2 < pts.length)
    (hq0 : q0 < pts.length) (hq1 : q1 < pts.length) (hq2 : q2 < pts.length) :
    c3IntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
      (8 * (p_num : Int)) p0 p1 p2 q0 q1 q2 =
    c3IntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
      (8 * (p_num : Int)) q0 q1 q2 p0 p1 p2 := by
  let F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int := fun s a0 a1 r b0 b1 =>
    if s == r then cIntPQ pts p_num q_den a0 a1 b0 b1 else 0
  have hF_sym : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1 := fun s a0 a1 r b0 b1 => by
    dsimp only [F]
    by_cases hsr : s = r
    . subst hsr; simp [cIntPQ_symm]
    . have h1 : (s == r) = false := beq_false_of_ne hsr
      have h2 : (r == s) = false := beq_false_of_ne (Ne.symm hsr)
      simp [h1, h2]
  have heq_side : ∀ a0 a1 a2 b0 b1 b2,
      a0 < pts.length -> a1 < pts.length -> a2 < pts.length →
      b0 < pts.length -> b1 < pts.length -> b2 < pts.length →
      c3IntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
        (8 * (p_num : Int)) a0 a1 a2 b0 b1 b2 =
      (F a0 a1 a2 b0 b1 b2 + (if (b1 != b0) = true then F a0 a1 a2 b1 b0 b2 else 0) +
        (if (b2 != b1) = true then F a0 a1 a2 b2 b0 b1 else 0)) +
      (if (a1 != a0) = true then
        F a1 a0 a2 b0 b1 b2 + (if (b1 != b0) = true then F a1 a0 a2 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F a1 a0 a2 b2 b0 b1 else 0) else 0) +
      (if (a2 != a1) = true then
        F a2 a0 a1 b0 b1 b2 + (if (b1 != b0) = true then F a2 a0 a1 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F a2 a0 a1 b2 b0 b1 else 0) else 0) := by
    intro a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
    have hone : ∀ s x0 x1, x0 < pts.length -> x1 < pts.length →
        (if (s == b0) = true then cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int)) (8 * (p_num : Int)) x0 x1 b1 b2 else 0) +
        (if (b1 != b0 && s == b1) = true then cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int)) (8 * (p_num : Int)) x0 x1 b0 b2 else 0) +
        (if (b2 != b1 && s == b2) = true then cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int)) (8 * (p_num : Int)) x0 x1 b0 b1 else 0) =
        F s x0 x1 b0 b1 b2 + (if (b1 != b0) = true then F s x0 x1 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F s x0 x1 b2 b0 b1 else 0) := by
      intro s x0 x1 hx0 hx1
      rw [cIntFast_eq_cIntPQ pts p_num q_den x0 x1 b1 b2 hx0 hx1 hb1 hb2,
        cIntFast_eq_cIntPQ pts p_num q_den x0 x1 b0 b2 hx0 hx1 hb0 hb2,
        cIntFast_eq_cIntPQ pts p_num q_den x0 x1 b0 b1 hx0 hx1 hb0 hb1]
      dsimp only [F]
      by_cases h1 : (b1 != b0) = true <;> by_cases h2 : (b2 != b1) = true <;>
        simp [h1, h2]
    unfold c3IntFast; dsimp only
    rw [hone a0 a1 a2 ha1 ha2, hone a1 a0 a2 ha0 ha2, hone a2 a0 a1 ha0 ha1]
  rw [heq_side p0 p1 p2 q0 q1 q2 hp0 hp1 hp2 hq0 hq1 hq2,
    heq_side q0 q1 q2 p0 p1 p2 hq0 hq1 hq2 hp0 hp1 hp2]
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spH2Fast_symm (LH : List (List (List (List (Nat × Int)))))
    (hs : sp4Sorted LH = true) (p0 p1 p2 q0 q1 q2 : Nat) :
    spH2Fast LH p0 p1 p2 q0 q1 q2 = spH2Fast LH q0 q1 q2 p0 p1 p2 := by
  let F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int := fun k x y s i j =>
    dotSpM (get3H LH i j k) (get3H LH x y s)
  have hF_sym : ∀ k x y s i j, F k x y s i j = F s i j k x y := fun k x y s i j =>
    dotSpM_comm _ _ (sp4Sorted_get LH hs i (j - i) k) (sp4Sorted_get LH hs x (y - x) s)
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spHerm2_of_allIJ (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int)))))
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ p0 < pts.length, ∀ p1, p0 <= p1 -> p1 < pts.length →
      h2c pts p_num q_den S T LH LG p0 p1 = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  have hA_nn : 0 <= Aval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA0 : Aval g = 0
  . rw [hA0]; have hB_nn : 0 <= Bval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_nn : 0 <= extraG g := extraG_nonneg g; linarith
  have hA_pos : 0 < Aval g := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hne_pts : pts.length > 0 := by
    by_contra h0; push Not at h0
    have hnil : pts = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply hA0; unfold Aval; refine Finset.sum_eq_zero fun x _ => ?_
    have : g x = 0 := hsupp x (by simp [hnil, setOfPts])
    simp [this]
  have h00 := hall 0 hne_pts 0 (le_refl _) hne_pts
  simp only [h2c, Bool.and_eq_true, decide_eq_true_eq] at h00
  rcases h00 with ⟨⟨⟨⟨⟨hvalid, _⟩, hq_pos⟩, hS_pos⟩, hT_pos⟩, _⟩
  simp only [Bool.and_eq_true] at hsort
  rcases hsort with ⟨hsLH, hsLG⟩
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let dt := mkDiffTbl pts
  let L : Int := 4 * (q_den : Int)
  let q_den4p : Int := (q_den : Int) - 4 * (p_num : Int)
  let q_den8p : Int := 8 * (p_num : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u2 : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let u3 : Nat × Nat × Nat -> ℂ := fun t => z t.1 * z t.2.1 * z t.2.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let Tset : Finset (Nat × Nat × Nat) := triplesSet m

  have hPhi_eq := phi_eq_cIntPQ pts p_num q_den hvalid g hsupp
  have hAval_C : ((Aval g : ℝ) : ℂ) = ∑ s ∈ Finset.range m, z s * star (z s) := by
    have hsub : ∑ x ∈ setOfPts pts, ‖g x‖ ^ 2 = Aval g :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hPhi3_eq :
      ((Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) : ℝ) : ℂ) =
        ∑ p ∈ Tset, ∑ q ∈ Tset,
          ((c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q) := by
    rw [Complex.ofReal_mul, hAval_C, hPhi_eq, Finset.sum_mul]
    have hstep1 :
        (∑ s ∈ Finset.range m, z s * star (z s) *
          ∑ p' ∈ Pset, ∑ q' ∈ Pset, ((cIntPQ pts p_num q_den p'.1 p'.2 q'.1 q'.2 : ℝ) : ℂ) * u2 p' * star (u2 q')) =
        ∑ s ∈ Finset.range m, ∑ p' ∈ Pset, ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
          (if s = r then ((cIntPQ pts p_num q_den p'.1 p'.2 q'.1 q'.2 : ℝ) : ℂ) else 0) *
            (z s * u2 (p'.1, p'.2)) * star (z r * u2 q') := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_eq_single s]
      . rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
        dsimp only [u2]; rw [if_pos rfl, star_mul, star_mul, star_mul]; ring
      . intro r _ hrs; refine Finset.sum_eq_zero fun q' _ => by rw [if_neg hrs.symm]; ring
      . intro hn; exact absurd hs hn
    rw [hstep1]
    rw [sum_s_pair_regroup m (fun s a0 a1 =>
      ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
        (if s = r then ((cIntPQ pts p_num q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
          (z s * u2 (a0, a1)) * star (z r * u2 q'))]
    refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
    rw [mem_triplesSet_iff] at hp; dsimp only at hp
    have hu3_p : ∀ s a0 a1, (s = p0 /\ a0 = p1 /\ a1 = p2) \/ (s = p1 /\ a0 = p0 /\ a1 = p2) \/ (s = p2 /\ a0 = p0 /\ a1 = p1) →
        z s * u2 (a0, a1) = u3 (p0, p1, p2) := by
      rintro s a0 a1 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> dsimp only [u2, u3] <;> ring
    have hreg_q : ∀ s a0 a1, a0 < m -> a1 < m →
        (∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
          (if s = r then ((cIntPQ pts p_num q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
            u3 (p0, p1, p2) * star (z r * u2 q')) =
        ∑ q ∈ Tset,
          (((if s == q.1 then cIntFast dt L q_den4p q_den8p a0 a1 q.2.1 q.2.2 else 0) +
            (if q.2.1 != q.1 && s == q.2.1 then cIntFast dt L q_den4p q_den8p a0 a1 q.1 q.2.2 else 0) +
            (if q.2.2 != q.2.1 && s == q.2.2 then cIntFast dt L q_den4p q_den8p a0 a1 q.1 q.2.1 else 0) : Int) : ℝ) *
            u3 (p0, p1, p2) * star (u3 q) := by
      intro s a0 a1 ha0 ha1
      have hq_eta : ∀ r q', star (z r * u2 q') = star (z r * u2 (q'.1, q'.2)) := fun _ _ => rfl
      simp_rw [hq_eta]
      rw [sum_s_pair_regroup m (fun r b0 b1 =>
        (if s = r then ((cIntPQ pts p_num q_den a0 a1 b0 b1 : ℝ) : ℂ) else 0) *
          u3 (p0, p1, p2) * star (z r * u2 (b0, b1)))]
      refine Finset.sum_congr rfl fun ⟨q0, q1, q2⟩ hq => ?_
      rw [mem_triplesSet_iff] at hq; dsimp only at hq
      have hq_0 : z q0 * u2 (q1, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      have hq_1 : z q1 * u2 (q0, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      have hq_2 : z q2 * u2 (q0, q1) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      rw [hq_0, hq_1, hq_2,
        cIntFast_eq_cIntPQ pts p_num q_den a0 a1 q1 q2 ha0 ha1 (by omega) (by omega),
        cIntFast_eq_cIntPQ pts p_num q_den a0 a1 q0 q2 ha0 ha1 (by omega) (by omega),
        cIntFast_eq_cIntPQ pts p_num q_den a0 a1 q0 q1 ha0 ha1 (by omega) (by omega)]
      have hq_case : ∀ (x y z : Int) (u : ℂ),
          ((if s = q0 then ((x : ℝ) : ℂ) else 0) * u +
           (if q1 ≠ q0 then (if s = q1 then ((y : ℝ) : ℂ) else 0) * u else 0) +
           (if q2 ≠ q1 then (if s = q2 then ((z : ℝ) : ℂ) else 0) * u else 0)) =
          (((if s == q0 then x else 0) + (if q1 != q0 && s == q1 then y else 0) +
            (if q2 != q1 && s == q2 then z else 0) : Int) : ℝ) * u := by
        intro x y z u
        have h1 : (if s = q0 then ((x : ℝ) : ℂ) else 0) * u =
            (((if s == q0 then x else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases e0 : s = q0 <;> simp [e0]
        have h2 : (if q1 ≠ q0 then (if s = q1 then ((y : ℝ) : ℂ) else 0) * u else 0) =
            (((if q1 != q0 && s == q1 then y else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases d01 : q1 = q0 <;> by_cases e1 : s = q1 <;> simp [d01, e1]
        have h3 : (if q2 ≠ q1 then (if s = q2 then ((z : ℝ) : ℂ) else 0) * u else 0) =
            (((if q2 != q1 && s == q2 then z else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases d12 : q2 = q1 <;> by_cases e2 : s = q2 <;> simp [d12, e2]
        rw [h1, h2, h3]; push_cast; ring
      have hmul_assoc : ∀ (a b c : ℂ), a * b * c = a * (b * c) := fun _ _ _ => mul_assoc _ _ _
      simp_rw [hmul_assoc]
      exact hq_case (cIntPQ pts p_num q_den a0 a1 q1 q2) (cIntPQ pts p_num q_den a0 a1 q0 q2)
        (cIntPQ pts p_num q_den a0 a1 q0 q1) (u3 (p0, p1, p2) * star (u3 (q0, q1, q2)))
    have h0' : ∀ r q', (if p0 = r then ((cIntPQ pts p_num q_den p1 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p0 * u2 (p1, p2)) * star (z r * u2 q') =
        (if p0 = r then ((cIntPQ pts p_num q_den p1 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p0 p1 p2 (Or.inl ⟨rfl, rfl, rfl⟩)]
    have h1' : ∀ r q', (if p1 = r then ((cIntPQ pts p_num q_den p0 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p1 * u2 (p0, p2)) * star (z r * u2 q') =
        (if p1 = r then ((cIntPQ pts p_num q_den p0 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p1 p0 p2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))]
    have h2' : ∀ r q', (if p2 = r then ((cIntPQ pts p_num q_den p0 p1 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p2 * u2 (p0, p1)) * star (z r * u2 q') =
        (if p2 = r then ((cIntPQ pts p_num q_den p0 p1 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p2 p0 p1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))]
    simp_rw [h0', h1', h2']
    rw [hreg_q p0 p1 p2 (by omega) (by omega)]
    by_cases d01 : p1 = p0
    . by_cases d12 : p2 = p1
      . subst d01; subst d12
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      . have d20 : p2 ≠ p0 := by omega
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_neg (by simp [d01]), add_zero, if_pos d12, hr2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
    . by_cases d12 : p2 = p1
      . have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        rw [if_pos d01, if_neg (by simp [d12]), add_zero, hr1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      . have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_pos d01, if_pos d12, hr1, hr2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring

  have hLH_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KH := maxKeySp4 LH
    let v3 : Nat × Nat -> Nat -> ℂ := fun ab k => star (z ab.1) * star (z ab.2) * z k
    have hreg :
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)) =
        ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) *
            (v3 ij k * star (v3 xy s)) := by
      have hv3_eq : ∀ ij xy : Nat × Nat, ∀ k s : Nat,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) * (v3 ij k * star (v3 xy s)) =
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) * (z k * u2 (xy.1, xy.2)) * star (z s * u2 (ij.1, ij.2)) := fun ij xy k s => by
        dsimp only [v3, u2]; rw [star_mul, star_mul, star_mul, star_mul, star_star, star_star]; ring
      simp_rw [hv3_eq]
      symm
      rw [sum_s_pair_regroup m (fun k x y =>
        ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH x y s) : ℝ) : ℂ) *
            (z k * u2 (x, y)) * star (z s * u2 (ij.1, ij.2)))]
      refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
      rw [mem_triplesSet_iff] at hp; dsimp only at hp
      have hreg_q : ∀ k x y,
          (∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
            ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH x y s) : ℝ) : ℂ) *
              u3 (p0, p1, p2) * star (z s * u2 (ij.1, ij.2))) =
          ∑ q ∈ Tset,
            (((dotSpM (get3H LH q.2.1 q.2.2 k) (get3H LH x y q.1) +
               (if q.2.1 != q.1 then dotSpM (get3H LH q.1 q.2.2 k) (get3H LH x y q.2.1) else 0) +
               (if q.2.2 != q.2.1 then dotSpM (get3H LH q.1 q.2.1 k) (get3H LH x y q.2.2) else 0) : Int) : ℝ) : ℂ) *
              u3 (p0, p1, p2) * star (u3 q) := by
        intro k x y
        rw [sum_s_pair_regroup m (fun s i j =>
          ((dotSpM (get3H LH i j k) (get3H LH x y s) : ℝ) : ℂ) *
            u3 (p0, p1, p2) * star (z s * u2 (i, j)))]
        refine Finset.sum_congr rfl fun ⟨q0, q1, q2⟩ _ => ?_
        have hq0 : z q0 * u2 (q1, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        have hq1 : z q1 * u2 (q0, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        have hq2 : z q2 * u2 (q0, q1) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        rw [hq0, hq1, hq2]
        by_cases d12 : q2 = q1
        . subst d12
          simp only [ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases d01 : q2 = q0
          . subst d01; simp only [not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          . simp only [d01, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]; push_cast; ring
        . simp only [d12, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]
          by_cases d01 : q1 = q0
          . simp only [d01, not_true_eq_false, ↓reduceIte, add_zero]; push_cast; ring
          . simp only [d01, not_false_eq_true, ↓reduceIte]; push_cast; ring
      have hp0 : z p0 * u2 (p1, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp1 : z p1 * u2 (p0, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp2 : z p2 * u2 (p0, p1) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      simp_rw [hp0, hp1, hp2]
      rw [hreg_q p0 p1 p2]
      by_cases d01 : p1 = p0
      . by_cases d12 : p2 = p1
        . subst d01; subst d12
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        . have d20 : p2 ≠ p0 := by omega
          rw [if_neg (by simp [d01]), add_zero, if_pos d12, hreg_q p2 p0 p1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      . by_cases d12 : p2 = p1
        . rw [if_pos d01, if_neg (by simp [d12]), add_zero, hreg_q p1 p0 p2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
        . rw [if_pos d01, if_pos d12, hreg_q p1 p0 p2, hreg_q p2 p0 p1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring
    rw [hreg]
    have hdot : ∀ i j k x y s,
        ((dotSpM (get3H LH i j k) (get3H LH x y s) : ℝ) : ℂ) =
          ∑ r ∈ Finset.range KH,
            ((evalSp (get3H LH i j k) r : ℝ) : ℂ) * ((evalSp (get3H LH x y s) r : ℝ) : ℂ) := by
      intro i j k x y s; unfold get3H
      rw [dotSpM_eq_sum_range _ _ KH (sp4Sorted_get LH hsLH i (j - i) k)
        (sp4Sorted_get LH hsLH x (y - x) s) (maxKeySp4_spec LH i (j - i) k) (maxKeySp4_spec LH x (y - x) s)]
      push_cast; rfl
    have hgram :
        (∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) *
            (v3 ij k * star (v3 xy s))) =
        ∑ r ∈ Finset.range KH,
          ((‖∑ k ∈ Finset.range m, ∑ ij ∈ Pset,
            ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k‖ ^ 2 : ℝ) : ℂ) := by

      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ r ∈ Finset.range KH, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KH, ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            have hsw : (∑ ij ∈ Pset,
                ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k *
                  star (∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) * v3 xy s)) =
              ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
                ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) *
                  (v3 ij k * star (v3 xy s)) := by
              have h1 : ∀ ij ∈ Pset,
                  ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k *
                    star (∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) * v3 xy s) =
                  ∑ s ∈ Finset.range m, ∑ xy ∈ Pset,
                    ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) *
                      (v3 ij k * star (v3 xy s)) := by
                intro ij _; rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
                rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => ?_
                rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              calc _ = ∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ∑ ij ∈ Pset, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
            exact hsw
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _

  have hLG_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KG := maxKeySp4 LG
    have hdot : ∀ p q : Nat × Nat × Nat,
        ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) =
          ∑ r ∈ Finset.range KG,
            ((evalSp (get3G LG p.1 p.2.1 p.2.2) r : ℝ) : ℂ) *
            ((evalSp (get3G LG q.1 q.2.1 q.2.2) r : ℝ) : ℂ) := by
      intro p q; unfold get3G
      rw [dotSpM_eq_sum_range _ _ KG (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
        (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
        (maxKeySp4_spec LG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
        (maxKeySp4_spec LG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))]
      push_cast; rfl
    have hgram :
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)) =
        ∑ r ∈ Finset.range KG,
          ((‖∑ p ∈ Tset, ((evalSp (get3G LG p.1 p.2.1 p.2.2) r : ℝ) : ℂ) * u3 p‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ p ∈ Tset, ∑ r ∈ Finset.range KG, ∑ q ∈ Tset, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KG, ∑ p ∈ Tset, ∑ q ∈ Tset, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _

  let R3 : Nat × Nat × Nat -> Nat × Nat × Nat -> Int := fun p q =>
    T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 -
      spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2) -
      dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2)
  have hR_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    refine diag_dom_herm_nonneg Tset (fun p q => (R3 p q : ℝ)) ?_ ?_ u3
    . intro p hp q hq
      rw [mem_triplesSet_iff] at hp hq
      congr 1; dsimp only [R3, dt, L, q_den4p, q_den8p]
      rw [c3IntFast_symm pts p_num q_den p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        spH2Fast_symm LH hsLH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2]
      congr 1; unfold get3G
      exact dotSpM_comm _ _ (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
          (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
    . intro p hp
      rw [mem_triplesSet_iff] at hp
      have hij := hall p.1 (by omega) p.2.1 hp.1 (by omega)
      simp only [h2c, Bool.and_eq_true, decide_eq_true_eq] at hij
      have hone := (allRangeBool_iff (m - p.2.1) p.2.1 _).mp hij.2 p.2.2 hp.2.1 (by omega)
      simp only [spHerm2CheckOne, decide_eq_true_eq] at hone
      have hoff_eq :
          sumRangeInt m 0 (fun q0 =>
            sumRangeInt (m - q0) q0 (fun q1 =>
              sumRangeInt (m - q1) q1 (fun q2 =>
                if p.1 == q0 && p.2.1 == q1 && p.2.2 == q2 then 0
                else
                  let rPQ : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q0 q1 q2 -
                    spH2Fast LH p.1 p.2.1 p.2.2 q0 q1 q2) - dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q0 q1 q2)
                  if rPQ < 0 then -rPQ else rPQ) 0) 0) 0 =
          ∑ q ∈ Tset.erase p, |R3 p q| := by
        simp_rw [sumRangeInt_eq, zero_add]
        rw [← sum_triplesSet_eq m (fun q0 q1 q2 =>
          if p.1 == q0 && p.2.1 == q1 && p.2.2 == q2 then (0 : Int)
          else
            let rPQ : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q0 q1 q2 -
              spH2Fast LH p.1 p.2.1 p.2.2 q0 q1 q2) - dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q0 q1 q2)
            if rPQ < 0 then -rPQ else rPQ)]
        rw [← Finset.add_sum_erase Tset _ (mem_triplesSet_iff m p |>.mpr hp)]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hbf : (p.1 == q.1 && p.2.1 == q.2.1 && p.2.2 == q.2.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra hc; push Not at hc
          exact hne (Prod.ext hc.1.1.symm (Prod.ext hc.1.2.symm hc.2.symm))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        by_cases hneg : R3 p q < 0
        . dsimp only [R3] at hneg ⊢; rw [if_pos hneg, abs_of_neg hneg]
        . dsimp only [R3] at hneg ⊢; rw [if_neg hneg, abs_of_nonneg (not_lt.mp hneg)]
      have hint : (∑ q ∈ Tset.erase p, |R3 p q|) <= R3 p p := by
        dsimp only [m, dt, L, q_den4p, q_den8p, S2, T2, R3] at hoff_eq hone ⊢
        rwa [hoff_eq] at hone
      have hreal : ((∑ q ∈ Tset.erase p, |R3 p q| : Int) : ℝ) <= (R3 p p : ℝ) := by exact_mod_cast hint
      simpa only [Int.cast_sum, Int.cast_abs] using hreal

  have hident :
      (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) =
      (T : ℝ) ^ 2 * (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re +
      (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)).re +
      (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    have hC :
        (((T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
          (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) : ℝ) : ℂ) =
        ((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)) +
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)) +
        (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)) := by
      rw [Complex.ofReal_mul, hPhi3_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [R3, S2, T2]; push_cast; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re] at hre
    have hTre : (((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q))).re =
        (T : ℝ) ^ 2 * (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
      have : ((T : ℝ) ^ 2 : ℂ) = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hTre] at hre; exact hre
  have hTS_pos : (0 : ℝ) < (T : ℝ) ^ 2 * (S : ℝ) ^ 2 := by positivity
  have hT2_nn : (0 : ℝ) <= (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi3_nn : 0 <= Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) := by
    have hprod_nn : 0 <= (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) := by
      rw [hident]; nlinarith
    nlinarith
  have hPhi_nn : 0 <= 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (p_num : ℝ) * Aval g ^ 2 <= (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by linarith
  calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
      = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
    _ <= ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hq_posR)
    _ = extraG g + (1 / 4 : ℝ) * Bval g := by field_simp [ne_of_gt hq_posR]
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
private def quadsSet14 : Finset (Nat × Nat × Nat × Nat) := quadsSet 14
private lemma mem_quadsSet14_iff (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet14 ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2 /\ t.2.2.2 < 14 :=
  mem_quadsSet_iff 14 t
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
private lemma sort4_mem_quadsSet14 (i j l m : Nat)
    (hi : i < 14) (hj : j < 14) (hl : l < 14) (hm : m < 14) :
    sort4 i j l m ∈ quadsSet14 := by
  rw [mem_quadsSet14_iff]
  unfold sort4 merge22
  split_ifs <;> dsimp only <;> omega
private def u1HitAux (pts pos : List Nat) (u h : Nat) :
    Nat -> Nat -> Nat -> Option (Nat × Nat × Nat × Nat) -> Option (Nat × Nat × Nat × Nat)
  | 0, _, cnt, res => if cnt == 1 then res else none
  | rem + 1, i, cnt, res =>
    let x := getDNat pts i
    let xu := addF2Nat x u
    let j := getDNat pos xu
    if j < 14 then
      let xh := addF2Nat x h
      let l := getDNat pos xh
      if l < 14 then
        let m := getDNat pos (addF2Nat xu h)
        if m < 14 then
          if cnt == 0 then u1HitAux pts pos u h rem (i + 1) 1 (some (sort4 i j l m))
          else none
        else u1HitAux pts pos u h rem (i + 1) cnt res
      else u1HitAux pts pos u h rem (i + 1) cnt res
    else u1HitAux pts pos u h rem (i + 1) cnt res
private def u1Hit (pts pos : List Nat) (u h : Nat) : Option (Nat × Nat × Nat × Nat) :=
  u1HitAux pts pos u h 14 0 0 none
private lemma u1HitAux_spec (pts : List Nat) (u h : Nat) :
    let pos := mkPosTbl pts
    let pred (i : Nat) : Prop :=
      getDNat pos (addF2Nat (getDNat pts i) u) < 14 ∧
      getDNat pos (addF2Nat (getDNat pts i) h) < 14 ∧
      getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 14
    ∀ rem i cnt res t,
      i + rem = 14 →
      u1HitAux pts pos u h rem i cnt res = some t →
      (cnt = 0 /\ ∃ i0, i <= i0 /\ i0 < 14 /\ pred i0 ∧
        (∀ i1, i <= i1 -> i1 < 14 -> pred i1 -> i1 = i0) ∧
        t = sort4 i0
              (getDNat pos (addF2Nat (getDNat pts i0) u))
              (getDNat pos (addF2Nat (getDNat pts i0) h))
              (getDNat pos (addF2Nat (addF2Nat (getDNat pts i0) u) h))) ∨
      (cnt = 1 /\ res = some t /\ ∀ i1, i <= i1 -> i1 < 14 -> ¬pred i1) := by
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
        by_cases hj : getDNat pos (addF2Nat (getDNat pts i) u) < 14
        . rw [if_pos hj] at hres
          by_cases hl : getDNat pos (addF2Nat (getDNat pts i) h) < 14
          . rw [if_pos hl] at hres
            have hm : ¬(getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 14) := fun h' => hp ⟨hj, hl, h'⟩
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
private lemma idxOf_lt_iff_mem (pts : List Nat) (hlen : pts.length = 14) (x : Nat) :
    pts.idxOf x < 14 ↔ x ∈ pts := by
  rw [← hlen]; exact List.idxOf_lt_length_iff
private lemma getDNat_idxOf (pts : List Nat) (x : Nat) (hx : x ∈ pts) :
    getDNat pts (pts.idxOf x) = x := by
  have hlt : pts.idxOf x < pts.length := List.idxOf_lt_length_iff.mpr hx
  rw [getDNat_eq_getElem pts _ hlt, List.getElem_idxOf]
private lemma u1Hit_le_ac_sq (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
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
    rcases u1HitAux_spec pts u h 14 0 0 none (a, b, c, d) rfl hhit with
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
                  have hi1_lt : i1 < 14 := (idxOf_lt_iff_mem pts hlen _).mpr hxS
                  have hpi1 : getDNat pts i1 = natOfF2 x := getDNat_idxOf pts _ hxS
                  have ha1 : addF2Nat (getDNat pts i1) u = natOfF2 (x + uF) := by
                    rw [hpi1, ← natOfF2_f2OfNat u hu]; exact addF2Nat_spec x uF
                  have ha2 : addF2Nat (getDNat pts i1) h = natOfF2 (x + hF) := by
                    rw [hpi1, ← natOfF2_f2OfNat h hh]; exact addF2Nat_spec x hF
                  have ha3 : addF2Nat (addF2Nat (getDNat pts i1) u) h = natOfF2 (x + hF + uF) := by
                    rw [ha1, ← natOfF2_f2OfNat h hh, addF2Nat_spec (x + uF) hF, add_right_comm]
                  have hp1 : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) u) < 14 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) h) < 14 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i1) u) h) < 14 := by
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
  (List.range 14).map fun a =>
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
private lemma evalU1N_mkU1BucketsNat (pts pos a4 : List Nat) (a b c d : Nat) (ha : a < 14) :
    evalU1N b c d (getDList (mkU1BucketsNat pts pos a4) a) =
      ∑ k ∈ Finset.range 12,
        ∑ dh ∈ Finset.range 24,
          let w : Nat := 5000 * (4 - getDNat a4 k)
          match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
          | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0
          | none => 0 := by
  rw [getDList_eq_getD]; unfold mkU1BucketsNat
  have ha' : a < ((List.range 14).map fun a => (mkU1HitsNat pts pos a4).filterMap fun e =>
      if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none).length := by simp [ha]
  rw [List.getD_eq_getElem _ _ ha', List.getElem_map, List.getElem_range,
    evalU1N_filterMap, mkU1HitsNat,
    evalU1HitsNat_flatMap_k pts pos (fun k => 5000 * (4 - getDNat a4 k)) 24, sum_map_range_nat]
private lemma sum_U1_reg (pts a4 : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (ha4 : ∀ k < 12, getDNat a4 k <= 4)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let pos := mkPosTbl pts
    let bks := mkU1BucketsNat pts pos a4
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ t ∈ quadsSet14, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) ≤
    ∑ k ∈ Finset.range 12,
      (5000 * (4 - (getDNat a4 k : ℝ))) * extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) := by
  intro pos bks p
  have hrew :
      (∑ t ∈ quadsSet14, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
      ∑ k ∈ Finset.range 12,
        (5000 * (4 - (getDNat a4 k : ℝ))) *
          ∑ dh ∈ Finset.range 24,
            match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
            | none => (0 : ℝ)
            | some (a, b, c, d) => p a * p b * p c * p d := by
    have h1 : ∀ t ∈ quadsSet14,
        (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) =
        ∑ k ∈ Finset.range 12, ∑ dh ∈ Finset.range 24,
          (5000 * (4 - (getDNat a4 k : ℝ))) *
            (match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
             | none => (0 : ℝ)
             | some q => if q = t then p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 else 0) := by
      intro ⟨a, b, c, d⟩ ht
      have ha14 : a < 14 := by rw [mem_quadsSet14_iff] at ht; omega
      dsimp only [bks]; rw [evalU1N_mkU1BucketsNat pts pos a4 a b c d ha14]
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
      have hq_mem : q ∈ quadsSet14 := by
        rcases u1HitAux_spec pts _ _ 14 0 0 none q rfl hhit with
          ⟨_, i0, _, hi0, ⟨hj, hl, hm⟩, _, rfl⟩ | hbad
        . exact sort4_mem_quadsSet14 _ _ _ _ hi0 hj hl hm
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
    allRangeBool (Nat.sub 14 a) a fun b =>
      forceList (getDList shTbl b) fun shB =>
      forceList (getDList L b) fun lb =>
      match getPairRow la (Nat.sub b a) with
      | (sab, lab) =>
        allRangeBool (Nat.sub 14 b) b fun c =>
          forceList (getDList shTbl c) fun shC =>
          forceList (getDList L c) fun lc =>
          match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
          | (sbc, lbc), (sac, lac) =>
            allRangeBool (Nat.sub 14 c) c fun d =>
              sos105D shA shB shC wK bK bkA la lb lc S2 H RH2 a b c sab lab sbc lbc sac lac d
private def s105Meta (pts p1000 a4 : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S R : Nat) (L : List (List (Nat × List Nat))) : Bool :=
  ptsValid pts && pts.length == 14 && S > 0 &&
  a4.length == 12 && a4.all (fun x => x <= 4) &&
  shTbl == mkShTbl pts &&
  wK == (List.range 12).map (fun k => 40000 + 5 * getDNat a4 k * getDNat p1000 k) &&
  bK == (List.range 12).map (fun k => 20000 - 1250 * getDNat a4 k) &&
  u1Bks == mkU1BucketsNat pts (mkPosTbl pts) a4 &&
  L.length == 14 &&
  (List.range 14).all fun x0 =>
    let row := getDList L x0
    row.length == 14 - x0 &&
    row.all fun e => e.2.length == R && e.1 == e.2.sum
private lemma autocorr_and_Bval_on_pts14 (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (k : Nat) (hk : k < 12) :
    (autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts j))‖ ^ 2 else 0) ∧
    (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          (‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) ^ 2 * (‖ψ (f2OfNat (getDNat pts j))‖ ^ 2) ^ 2 else 0) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let u := f2OfNat (getDNat halfShiftsNat k)
  have hu_ne : u ≠ 0 := (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ 0) ⟨k, hk⟩
  have h2u_ne : u ≠ -u :=
    (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ -(f2OfNat (getDNat halfShiftsNat c.val))) ⟨k, hk⟩
  have hgen : ∀ (f : F2 -> ℝ), (∀ x : F2, x ∉ setOfPts pts -> f x = 0) →
      (∑ x : F2, f (x + u) * f x) =
        ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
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
        2 * ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
      dsimp only [E]; rw [sum_setOfPts pts hnd hlt]; simp_rw [sum_setOfPts pts hnd hlt, hlen]
      have hiff : ∀ i ∈ Finset.range 14, ∀ j ∈ Finset.range 14,
          (if f2OfNat (getDNat pts j) = f2OfNat (getDNat pts i) + u ∨
              f2OfNat (getDNat pts i) = f2OfNat (getDNat pts j) + u
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          (if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) +
          (if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) := by
        intro i hi j hj
        have hi14 := Finset.mem_range.mp hi; have hj14 := Finset.mem_range.mp hj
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
      have hsw2 : (∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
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
private lemma pow4_sum_eq_quadsSet14 (p : Nat -> ℝ) :
    (∑ i ∈ Finset.range 14, p i) ^ 4 =
    ∑ t ∈ quadsSet14,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      ((if Nat.beq a b then
          if Nat.beq b c then (if Nat.beq c d then 1 else 4)
          else (if Nat.beq c d then 6 else 12)
        else
          if Nat.beq b c then (if Nat.beq c d then 4 else 12)
          else (if Nat.beq c d then 12 else 24) : Nat) : ℝ) * (p a * p b * p c * p d) := by
  have hsq : (∑ i ∈ Finset.range 14, p i) ^ 2 =
      ∑ u ∈ (pairsList 14).toFinset, (if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2) := by
    have hset : (pairsList 14).toFinset = (Finset.range 14 ×ˢ Finset.range 14).filter fun u : Nat × Nat => u.1 <= u.2 := by
      ext u; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsp : ∀ i ∈ Finset.range 14, ∀ j ∈ Finset.range 14,
        p i * p j = (if i = j then p i * p j else 0) + (if i < j then p i * p j else 0) + (if j < i then p i * p j else 0) := by
      intro i _ j _; rcases lt_trichotomy i j with h | rfl | h
      . simp [h, ne_of_lt h, not_lt_of_gt h]
      . simp
      . simp [h, ne_of_gt h, not_lt_of_gt h]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]; simp_rw [Finset.sum_add_distrib]
    have hsw : (∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14, if j < i then p i * p j else 0) =
        ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14, if i < j then p i * p j else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    . simp [le_of_lt h, ne_of_lt h, h]; ring
    . simp
    . simp [not_le_of_gt h, ne_of_gt h, not_lt_of_gt h]
  have h4 : (∑ i ∈ Finset.range 14, p i) ^ 4 = ((∑ i ∈ Finset.range 14, p i) ^ 2) ^ 2 := by ring
  rw [h4, hsq, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [sum_m2_pair_regroup_gen 14 (fun u v => ((if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2)) *
      ((if v.1 = v.2 then (1 : ℝ) else 2) * (p v.1 * p v.2))) (fun u v => by ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet14_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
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
private lemma sos105_Ak2_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (wK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
    ∑ t ∈ quadsSet14,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let shA := getDList shTbl a; let shB := getDList shTbl b; let shC := getDList shTbl c
      let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
      let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
      let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
      ((Nat.add (Nat.add g1 g2) g3 : Nat) : ℝ) * (p a * p b * p c * p d) := by
  intro shTbl p
  let P14 := (pairsList 14).toFinset
  have hP14 : P14 = (Finset.range 14 ×ˢ Finset.range 14).filter fun u : Nat × Nat => u.1 <= u.2 := by
    ext u; simp only [P14, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hsh_get : ∀ i j, getDNat (getDList shTbl i) j = (shTbl.getD i []).getD j 0 := fun i j => by
    rw [getDList_eq_getD, getDNat_eq_getD]
  have hAk_P14 : ∀ k < 12, autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ u ∈ P14, if u.1 ≠ u.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k then p u.1 * p u.2 else 0 := by
    intro k hk
    rw [(autocorr_and_Bval_on_pts14 pts hvalid hlen ψ hsupp k hk).1, hP14, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi14 := Finset.mem_range.mp hi; have hj14 := Finset.mem_range.mp hj
    dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    . by_cases h4 : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4, p]
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4]
    . simp
    . simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  have hstep : ∀ k ∈ Finset.range 12,
      (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 =
      ∑ u ∈ P14, ∑ v ∈ P14,
        if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k /\ (shTbl.getD v.1 []).getD v.2 0 = k
        then (getDNat wK k : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) else 0 := by
    intro k hk
    rw [hAk_P14 k (Finset.mem_range.mp hk), sq, Finset.sum_mul, Finset.mul_sum]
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
      ∑ u ∈ P14, ∑ v ∈ P14,
        (if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
         then (getDNat wK ((shTbl.getD u.1 []).getD u.2 0) : ℝ) else 0) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu14 : u.1 < 14 /\ u.2 < 14 := by simp only [P14, List.mem_toFinset, mem_pairsList_iff] at hu; omega
    have hsh_lt : (shTbl.getD u.1 []).getD u.2 0 < 12 := by
      dsimp only [shTbl]; rw [getSh_mkShTbl pts u.1 u.2 (by omega) (by omega)]; exact hshiftOfDiff_lt _
    rw [Finset.sum_eq_single ((shTbl.getD u.1 []).getD u.2 0)]
    . by_cases hc : u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
      . rw [if_pos ⟨hc.1, hc.2.1, rfl, hc.2.2.symm⟩, if_pos hc]
      . rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.symm⟩), if_neg hc, zero_mul]
    . intro k _ hkne; rw [if_neg (fun h => hkne h.2.2.1.symm)]
    . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
  rw [hAk2_sum, sum_m2_pair_regroup_gen 14 _ (fun u v => by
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
  rw [mem_quadsSet14_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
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
private lemma sos105_Diag_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (bK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    10000 * P4 ψ + ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
    ∑ t ∈ quadsSet14,
      ((if Nat.beq t.1 t.2.2.2 then 10000
        else if Nat.beq t.1 t.2.1 && Nat.beq t.2.2.1 t.2.2.2 then getDNat bK (getDNat (getDList shTbl t.1) t.2.2.1)
        else 0 : Nat) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  intro shTbl p
  have hP4_q : 10000 * P4 ψ =
      ∑ t ∈ quadsSet14, (if t.1 = t.2.1 /\ t.2.1 = t.2.2.1 /\ t.2.2.1 = t.2.2.2 then (10000 : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0) := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 4 = P4 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen, Finset.mul_sum]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun i hi => ⟨(i, i, i, i), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet14_iff, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; dsimp only at h ht1 ht2; subst h; simp_all
    . simp only [Finset.mem_range] at hi; simp only [Finset.mem_filter, mem_quadsSet14_iff]
      exact ⟨⟨le_refl i, le_refl i, le_refl i, hi⟩, trivial, trivial, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, e2, e3⟩; rw [← e3, ← e2, ← e1]; dsimp only [p]; ring
  have hBk_q : ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ t ∈ quadsSet14,
        if t.1 = t.2.1 /\ t.2.1 < t.2.2.1 /\ t.2.2.1 = t.2.2.2 then
          (getDNat bK ((shTbl.getD t.1 []).getD t.2.2.1 0) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0 := by
    have h1 : (∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) =
        ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if i < j then (getDNat bK ((shTbl.getD i []).getD j 0) : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
      have hk_e : ∀ k ∈ Finset.range 12,
          (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
          ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
            if i < j /\ (shTbl.getD i []).getD j 0 = k then (getDNat bK k : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
        intro k hk
        rw [(autocorr_and_Bval_on_pts14 pts hvalid hlen ψ hsupp k (Finset.mem_range.mp hk)).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hi14 := Finset.mem_range.mp hi; have hj14 := Finset.mem_range.mp hj
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hk_e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi14 := Finset.mem_range.mp hi; have hj14 := Finset.mem_range.mp hj
      have hsh_lt : (shTbl.getD i []).getD j 0 < 12 := by
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; exact hshiftOfDiff_lt _
      rw [Finset.sum_eq_single ((shTbl.getD i []).getD j 0)]
      . by_cases hij : i < j <;> simp [hij]
      . intro k _ hkne; rw [if_neg (fun h => hkne h.2.symm)]
      . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
    rw [h1, ← Finset.sum_product', ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2.1)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun ij hij => ⟨(ij.1, ij.1, ij.2, ij.2), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet14_iff, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp_all
    . simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rw [mem_quadsSet14_iff]; exact ⟨⟨le_refl ij.1, le_of_lt hij.2, le_refl ij.2, hij.1.2⟩, trivial, hij.2, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, _, e3⟩; rw [← e1, ← e3]; ring
  rw [hP4_q, hBk_q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet14_iff] at ht; dsimp only at ht ⊢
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
    0 <= ∑ t ∈ quadsSet14,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
  let P14 := (pairsList 14).toFinset
  have hQ_nn : 0 <= ∑ u ∈ P14, ∑ v ∈ P14,
      ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    have hgram :
        (∑ u ∈ P14, ∑ v ∈ P14,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
        ∑ r ∈ Finset.range R,
          (∑ u ∈ P14, ((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) ^ 2 := by
      have hdot : ∀ u ∈ P14, ∀ v ∈ P14,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) =
          ∑ r ∈ Finset.range R,
            (((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) *
            (((((getPairRow (getDList L v.1) (v.2 - v.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p v.1 * p v.2)) := by
        intro u _ v _; unfold signedDot; rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hdot u hu v hv]
      calc _ = ∑ u ∈ P14, ∑ r ∈ Finset.range R, ∑ v ∈ P14, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range R, ∑ u ∈ P14, ∑ v ∈ P14, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun r _ => by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hgram]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_reg :
      (∑ u ∈ P14, ∑ v ∈ P14,
        ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
      ∑ t ∈ quadsSet14,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
    rw [sum_m2_pair_regroup_gen 14 _ (fun u v => by rw [signedDot_comm]; ring)]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet14_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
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
    (hab : a <= b) (hbc : b <= c) (hcd : c <= d) (hd14 : d < 14)
    (hL : ∀ x0 < 14, ∀ x1, x0 <= x1 -> x1 < 14 →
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
  have hsd : ∀ x0 x1 y0 y1, x0 <= x1 -> x1 < 14 -> y0 <= y1 -> y1 < 14 →
      let rx := getPairRow (getDList L x0) (x1 - x0)
      let ry := getPairRow (getDList L y0) (y1 - y0)
      signedDot L R H x0 x1 y0 y1 =
        ((dotNatAux rx.2 ry.2 0 + R * (H * H) : Nat) : Int) - ((H * (rx.1 + ry.1) : Nat) : Int) := by
    intro x0 x1 y0 y1 hx1 hx2 hy1 hy2
    rcases hL x0 (by omega) x1 hx1 hx2 with ⟨hlx, hsx⟩
    rcases hL y0 (by omega) y1 hy1 hy2 with ⟨hly, hsy⟩
    unfold signedDot; dsimp only; rw [dotNat_signed _ _ R H hlx hly, hsx, hsy]
  have h1 := hsd a b c d hab (by omega) hcd hd14
  have h2 := hsd a c b d (by omega) (by omega) (by omega) hd14
  have h3 := hsd a d b c (by omega) hd14 hbc (by omega)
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
    (h2 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 5 9 = true)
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
  have hL_ok : ∀ x0 < 14, ∀ x1, x0 <= x1 -> x1 < 14 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum := by
    intro x0 hx0 x1 hx1 hx14
    rcases hLrows x0 (List.mem_range.mpr hx0) with ⟨hrow_len, hrow_all⟩
    have hlt_row : x1 - x0 < (getDList L x0).length := by omega
    rw [getPairRow_eq_getD, List.getD_eq_getElem _ _ hlt_row]
    exact hrow_all _ (List.getElem_mem hlt_row)
  let shTbl := mkShTbl pts
  let pos := mkPosTbl pts
  let u1Bks := mkU1BucketsNat pts pos a4
  let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
  have hsum_p : ∑ i ∈ Finset.range 14, p i = 1 := by
    have hsub : ∑ x ∈ setOfPts pts, ‖ψ x‖ ^ 2 = 1 := by
      rw [← hψ]; exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
  have hU1_le := sum_U1_reg pts a4 hvalid hlen ha4_bound ψ hsupp
  have hpur_lb :
      10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet14, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 14, p i) ^ 4 ≤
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
  have hall_d : ∀ a < 14, ∀ b, a <= b -> b < 14 -> ∀ c, b <= c -> c < 14 -> ∀ d, c <= d -> d < 14 →
      let la := getDList L a; let lb := getDList L b; let lc := getDList L c
      let pab := getPairRow la (b - a); let pbc := getPairRow lb (c - b); let pac := getPairRow la (c - a)
      sos105D (getDList shTbl a) (getDList shTbl b) (getDList shTbl c) wK bK (getDList u1Bks a)
        la lb lc (S * S) H (R * (H * H)) a b c pab.1 pab.2 pbc.1 pbc.2 pac.1 pac.2 d = true := by
    intro a ha b hab hb c hbc hc d hcd hd
    have ha_ok :
        forceList (getDList u1Bks a) (fun bkA => forceList (getDList shTbl a) fun shA => forceList (getDList L a) fun la =>
          allRangeBool (Nat.sub 14 a) a fun b =>
            forceList (getDList shTbl b) fun shB => forceList (getDList L b) fun lb =>
            match getPairRow la (Nat.sub b a) with
            | (sab, lab) =>
              allRangeBool (Nat.sub 14 b) b fun c =>
                forceList (getDList shTbl c) fun shC => forceList (getDList L c) fun lc =>
                match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
                | (sbc, lbc), (sac, lac) =>
                  allRangeBool (Nat.sub 14 c) c fun d =>
                    sos105D shA shB shC wK bK bkA la lb lc (S * S) H (R * (H * H)) a b c sab lab sbc lbc sac lac d) = true := by
      by_cases hlt2 : a < 2
      . exact (allRangeBool_iff 2 0 _).mp h0 a (Nat.zero_le _) hlt2
      . by_cases hlt5 : a < 5
        . exact (allRangeBool_iff 3 2 _).mp h1 a (by omega) hlt5
        . exact (allRangeBool_iff 9 5 _).mp h2 a (by omega) (by omega)
    simp only [forceList_eq, Nat.sub_eq] at ha_ok
    have hb_ok := (allRangeBool_iff (14 - a) a _).mp ha_ok b hab (by omega)
    have hc_ok := (allRangeBool_iff (14 - b) b _).mp hb_ok c hbc (by omega)
    exact (allRangeBool_iff (14 - c) c _).mp hc_ok d hcd (by omega)
  have hterm_le :
      10000 * (∑ t ∈ quadsSet14,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) ≤
      ((S * S : Nat) : ℝ) *
        (10000 * P4 ψ +
         (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
           (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
         (∑ t ∈ quadsSet14, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
           (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
         784 * (∑ i ∈ Finset.range 14, p i) ^ 4) := by
    rw [Finset.sum_add_distrib, ← add_assoc, sos105_Diag_reg pts hvalid hlen bK ψ hsupp,
      sos105_Ak2_reg pts hvalid hlen wK ψ hsupp, pow4_sum_eq_quadsSet14 p,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet14_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, hd14⟩
    have hd_chk := hall_d a (by omega) b hab (by omega) c hbc (by omega) d hcd hd14
    have hint := sos105D_spec shTbl wK bK u1Bks L (S * S) H R a b c d hab hbc hcd hd14 hL_ok hd_chk
    have hreal : ((_ : Int) : ℝ) <= ((_ : Int) : ℝ) := Int.cast_le.mpr hint
    have hp4_nn : 0 <= p a * p b * p c * p d := by dsimp only [p]; positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hp4_nn
    dsimp only [shTbl, u1Bks, pos] at hmul ⊢
    simp only [Nat.add_eq] at hmul ⊢
    push_cast at hmul ⊢; linarith
  have hS2_pos : (0 : ℝ) < ((S * S : Nat) : ℝ) := by positivity
  have h10Q_nn : 0 <= 10000 * (∑ t ∈ quadsSet14,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) := by linarith
  have hG_nn : 0 <= 10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet14, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 14, p i) ^ 4 :=
    nonneg_of_mul_nonneg_right (le_trans h10Q_nn hterm_le) hS2_pos
  linarith
private abbrev Row5 := Bool × Bool × Bool × Bool × Bool
private abbrev Grid5 := Row5 × Row5 × Row5 × Row5 × Row5
private def pop5 : Bool -> Bool -> Bool -> Bool -> Bool -> Nat
  | false, false, false, false, false => 0
  | true, false, false, false, false => 1
  | false, true, false, false, false => 1
  | false, false, true, false, false => 1
  | false, false, false, true, false => 1
  | false, false, false, false, true => 1
  | true, true, false, false, false => 2
  | true, false, true, false, false => 2
  | true, false, false, true, false => 2
  | true, false, false, false, true => 2
  | false, true, true, false, false => 2
  | false, true, false, true, false => 2
  | false, true, false, false, true => 2
  | false, false, true, true, false => 2
  | false, false, true, false, true => 2
  | false, false, false, true, true => 2
  | false, false, true, true, true => 3
  | false, true, false, true, true => 3
  | false, true, true, false, true => 3
  | false, true, true, true, false => 3
  | true, false, false, true, true => 3
  | true, false, true, false, true => 3
  | true, false, true, true, false => 3
  | true, true, false, false, true => 3
  | true, true, false, true, false => 3
  | true, true, true, false, false => 3
  | false, true, true, true, true => 4
  | true, false, true, true, true => 4
  | true, true, false, true, true => 4
  | true, true, true, false, true => 4
  | true, true, true, true, false => 4
  | true, true, true, true, true => 5
private def rowPop (r : Row5) : Nat := pop5 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
private def gridPop (G : Grid5) : Nat :=
  rowPop G.1 + rowPop G.2.1 + rowPop G.2.2.1 + rowPop G.2.2.2.1 + rowPop G.2.2.2.2
private def rowAny (r : Row5) : Bool :=
  r.1 || r.2.1 || r.2.2.1 || r.2.2.2.1 || r.2.2.2.2
private def gridNonempty (G : Grid5) : Bool :=
  rowAny G.1 || rowAny G.2.1 || rowAny G.2.2.1 || rowAny G.2.2.2.1 || rowAny G.2.2.2.2
private def rowAnd (a b : Row5) : Row5 :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2.1 && b.2.2.2.1, a.2.2.2.2 && b.2.2.2.2)
private def rowRot (r : Row5) : Nat -> Row5
  | 0 => r
  | 1 => (r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1)
  | 2 => (r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1, r.2.1)
  | 3 => (r.2.2.2.1, r.2.2.2.2, r.1, r.2.1, r.2.2.1)
  | _ => (r.2.2.2.2, r.1, r.2.1, r.2.2.1, r.2.2.2.1)
private def gridRotRows (G : Grid5) : Nat -> Grid5
  | 0 => G
  | 1 => (G.2.1, G.2.2.1, G.2.2.2.1, G.2.2.2.2, G.1)
  | 2 => (G.2.2.1, G.2.2.2.1, G.2.2.2.2, G.1, G.2.1)
  | 3 => (G.2.2.2.1, G.2.2.2.2, G.1, G.2.1, G.2.2.1)
  | _ => (G.2.2.2.2, G.1, G.2.1, G.2.2.1, G.2.2.2.1)
private def gridShiftAnd (G : Grid5) (dx dy : Nat) : Grid5 :=
  let H := gridRotRows G dx
  (rowAnd G.1 (rowRot H.1 dy), rowAnd G.2.1 (rowRot H.2.1 dy),
   rowAnd G.2.2.1 (rowRot H.2.2.1 dy), rowAnd G.2.2.2.1 (rowRot H.2.2.2.1 dy),
   rowAnd G.2.2.2.2 (rowRot H.2.2.2.2 dy))
private abbrev Counts5 := Nat × Nat × Nat × Nat × Nat
private def rowCounts (G : Grid5) : Counts5 :=
  (rowPop G.1, rowPop G.2.1, rowPop G.2.2.1, rowPop G.2.2.2.1, rowPop G.2.2.2.2)
private def colCounts (G : Grid5) : Counts5 :=
  (pop5 G.1.1 G.2.1.1 G.2.2.1.1 G.2.2.2.1.1 G.2.2.2.2.1,
   pop5 G.1.2.1 G.2.1.2.1 G.2.2.1.2.1 G.2.2.2.1.2.1 G.2.2.2.2.2.1,
   pop5 G.1.2.2.1 G.2.1.2.2.1 G.2.2.1.2.2.1 G.2.2.2.1.2.2.1 G.2.2.2.2.2.2.1,
   pop5 G.1.2.2.2.1 G.2.1.2.2.2.1 G.2.2.1.2.2.2.1 G.2.2.2.1.2.2.2.1 G.2.2.2.2.2.2.2.1,
   pop5 G.1.2.2.2.2 G.2.1.2.2.2.2 G.2.2.1.2.2.2.2 G.2.2.2.1.2.2.2.2 G.2.2.2.2.2.2.2.2)
private def dirCounts (G : Grid5) : Nat -> Counts5
  | 0 => rowCounts G
  | 1 => colCounts G
  | 2 => colCounts (G.1, rowRot G.2.1 4, rowRot G.2.2.1 3, rowRot G.2.2.2.1 2, rowRot G.2.2.2.2 1)
  | 3 => colCounts (G.1, rowRot G.2.1 3, rowRot G.2.2.1 1, rowRot G.2.2.2.1 4, rowRot G.2.2.2.2 2)
  | 4 => colCounts (G.1, rowRot G.2.1 2, rowRot G.2.2.1 4, rowRot G.2.2.2.1 1, rowRot G.2.2.2.2 3)
  | _ => colCounts (G.1, rowRot G.2.1 1, rowRot G.2.2.1 2, rowRot G.2.2.2.1 3, rowRot G.2.2.2.2 4)
private def nz5 (c : Counts5) : Nat := pop5 (c.1 > 0) (c.2.1 > 0) (c.2.2.1 > 0) (c.2.2.2.1 > 0) (c.2.2.2.2 > 0)
private def cntEq5 (k : Nat) (c : Counts5) : Nat :=
  pop5 (c.1 == k) (c.2.1 == k) (c.2.2.1 == k) (c.2.2.2.1 == k) (c.2.2.2.2 == k)
private def gridNoTwoEmpty (G : Grid5) : Bool :=
  nz5 (dirCounts G 0) >= 4 && nz5 (dirCounts G 1) >= 4 && nz5 (dirCounts G 2) >= 4 &&
  nz5 (dirCounts G 3) >= 4 && nz5 (dirCounts G 4) >= 4 && nz5 (dirCounts G 5) >= 4
private def gridFullDiff (G : Grid5) : Bool :=
  gridNonempty (gridShiftAnd G 0 1) && gridNonempty (gridShiftAnd G 0 2) &&
  gridNonempty (gridShiftAnd G 1 0) && gridNonempty (gridShiftAnd G 1 1) &&
  gridNonempty (gridShiftAnd G 1 2) && gridNonempty (gridShiftAnd G 1 3) &&
  gridNonempty (gridShiftAnd G 1 4) && gridNonempty (gridShiftAnd G 2 0) &&
  gridNonempty (gridShiftAnd G 2 1) && gridNonempty (gridShiftAnd G 2 2) &&
  gridNonempty (gridShiftAnd G 2 3) && gridNonempty (gridShiftAnd G 2 4)
private def rowGet (r : Row5) : Nat -> Bool
  | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2.1 | _ => r.2.2.2.2
private def gridGet (G : Grid5) (x y : Nat) : Bool :=
  match x with
  | 0 => rowGet G.1 y | 1 => rowGet G.2.1 y | 2 => rowGet G.2.2.1 y
  | 3 => rowGet G.2.2.2.1 y | _ => rowGet G.2.2.2.2 y
private def rowSet (r : Row5) : Nat -> Row5
  | 0 => (true, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
  | 1 => (r.1, true, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
  | 2 => (r.1, r.2.1, true, r.2.2.2.1, r.2.2.2.2)
  | 3 => (r.1, r.2.1, r.2.2.1, true, r.2.2.2.2)
  | _ => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, true)
private def gridSet (G : Grid5) (p : Nat) : Grid5 :=
  match p / 5 with
  | 0 => (rowSet G.1 (p % 5), G.2.1, G.2.2.1, G.2.2.2.1, G.2.2.2.2)
  | 1 => (G.1, rowSet G.2.1 (p % 5), G.2.2.1, G.2.2.2.1, G.2.2.2.2)
  | 2 => (G.1, G.2.1, rowSet G.2.2.1 (p % 5), G.2.2.2.1, G.2.2.2.2)
  | 3 => (G.1, G.2.1, G.2.2.1, rowSet G.2.2.2.1 (p % 5), G.2.2.2.2)
  | _ => (G.1, G.2.1, G.2.2.1, G.2.2.2.1, rowSet G.2.2.2.2 (p % 5))
private def rowAffSub (a b c d tx ty : Nat) (r : Row5) (x : Nat) (T : Grid5) : Bool :=
  (!r.1 || gridGet T ((a * x + tx) % 5) ((c * x + ty) % 5)) &&
  (!r.2.1 || gridGet T ((a * x + b + tx) % 5) ((c * x + d + ty) % 5)) &&
  (!r.2.2.1 || gridGet T ((a * x + 2 * b + tx) % 5) ((c * x + 2 * d + ty) % 5)) &&
  (!r.2.2.2.1 || gridGet T ((a * x + 3 * b + tx) % 5) ((c * x + 3 * d + ty) % 5)) &&
  (!r.2.2.2.2 || gridGet T ((a * x + 4 * b + tx) % 5) ((c * x + 4 * d + ty) % 5))
private def gridAffSubset (a b c d tx ty : Nat) (G T : Grid5) : Bool :=
  rowAffSub a b c d tx ty G.1 0 T &&
  rowAffSub a b c d tx ty G.2.1 1 T &&
  rowAffSub a b c d tx ty G.2.2.1 2 T &&
  rowAffSub a b c d tx ty G.2.2.2.1 3 T &&
  rowAffSub a b c d tx ty G.2.2.2.2 4 T
private def rowEmpty : Row5 := (false, false, false, false, false)
private def gridEmpty : Grid5 := (rowEmpty, rowEmpty, rowEmpty, rowEmpty, rowEmpty)
private def gridOfPts (pts : List Nat) : Grid5 := pts.foldl gridSet gridEmpty
private def runRange (f : Nat -> List Nat -> Option (List Nat)) : Nat -> Nat -> List Nat -> Option (List Nat)
  | _, 0, ws => some ws
  | i, k + 1, ws => match f i ws with | none => none | some ws' => runRange f (i + 1) k ws'
private def rowOfMask (m : Nat) : Row5 :=
  (m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1, m / 16 % 2 == 1)
private def gridOfMask (m : Nat) : Grid5 :=
  (rowOfMask m, rowOfMask (m / 32), rowOfMask (m / 1024), rowOfMask (m / 32768), rowOfMask (m / 1048576))
private def halfShifts2 : List (Nat × Nat) :=
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)]
private def gridAny2Fives (G : Grid5) : Bool :=
  2 <= cntEq5 5 (dirCounts G 0) || 2 <= cntEq5 5 (dirCounts G 1) ||
  2 <= cntEq5 5 (dirCounts G 2) || 2 <= cntEq5 5 (dirCounts G 3) ||
  2 <= cntEq5 5 (dirCounts G 4) || 2 <= cntEq5 5 (dirCounts G 5)
private def gridN5 (G : Grid5) : Nat :=
  (if cntEq5 5 (dirCounts G 0) == 1 then 1 else 0) +
  (if cntEq5 5 (dirCounts G 1) == 1 then 1 else 0) +
  (if cntEq5 5 (dirCounts G 2) == 1 then 1 else 0) +
  (if cntEq5 5 (dirCounts G 3) == 1 then 1 else 0) +
  (if cntEq5 5 (dirCounts G 4) == 1 then 1 else 0) +
  (if cntEq5 5 (dirCounts G 5) == 1 then 1 else 0)
private def gridHasPar4 (G : Grid5) : Bool :=
  (cntEq5 5 (dirCounts G 0) == 1 && 1 <= cntEq5 4 (dirCounts G 0)) ||
  (cntEq5 5 (dirCounts G 1) == 1 && 1 <= cntEq5 4 (dirCounts G 1)) ||
  (cntEq5 5 (dirCounts G 2) == 1 && 1 <= cntEq5 4 (dirCounts G 2)) ||
  (cntEq5 5 (dirCounts G 3) == 1 && 1 <= cntEq5 4 (dirCounts G 3)) ||
  (cntEq5 5 (dirCounts G 4) == 1 && 1 <= cntEq5 4 (dirCounts G 4)) ||
  (cntEq5 5 (dirCounts G 5) == 1 && 1 <= cntEq5 4 (dirCounts G 5))
private def gridClassifyH2 (G : Grid5) : Nat :=
  if gridAny2Fives G then 1
  else if gridN5 G == 0 then 0
  else if 2 <= gridN5 G then 2
  else if gridHasPar4 G then 3
  else 4
private def gridSumSq (G : Grid5) : Nat :=
  2 * (halfShifts2.map fun hs => (gridPop (gridShiftAnd G hs.1 hs.2)) ^ 2).sum
private def gridSumCube (G : Grid5) : Nat :=
  2 * (halfShifts2.map fun hs => (gridPop (gridShiftAnd G hs.1 hs.2)) ^ 3).sum
private def baseH3 : Grid5 :=
  ((true,true,true,true,true), (true,true,true,true,false), rowEmpty, rowEmpty, rowEmpty)
private abbrev LNR := List (Nat × List Nat)
private abbrev L2M := List (List (List (List (Nat × Int))))
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def h2cSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : L2M) (lo len : Nat) : Bool :=
  (((pairsList pts.length).drop lo).take len).all fun p => h2c pts p_num q_den S T LH LG p.1 p.2
private def bP0 : List Nat := [0,1,3,5,6,10,11]
private def bH0 : L2M := [[[[(5,58),(14,39),(37,35),(44,-19),(56,-49),(74,-38),(106,-26)],[(16,65),(72,27)],[(33,385)],[(26,396)],[(45,306)],[],[]],[[(6,277),(13,135),(38,-154),(43,-77),(57,-249),(75,-97),(107,-48)],[(5,277),(14,135),(37,-154),(44,-77),(56,-249),(74,-97),(106,-48)],[(2,573)],[(25,341),(51,128),(53,47),(115,-6)],[(26,341),(50,128),(52,47),(116,-6)],[(67,46)],[(68,46)]],[[(2,196),(71,-105),(78,278)],[(33,385)],[(5,94),(14,85),(37,26),(44,347)],[(49,334)],[(80,262)],[(66,307)],[]],[[(0,149),(7,153),(10,-107),(17,-142),(27,86),(83,199),(98,4),(102,-41)],[(20,424),(55,-11),(109,43)],[(42,283),(86,-56)],[(5,-72),(14,307),(37,-50),(44,27),(56,151),(74,-92),(106,82)],[(16,202),(72,294)],[(26,396)],[(45,343)]],[[(1,150),(8,134),(9,116),(18,-37),(28,-69),(82,-98),(99,-66),(103,23)],[(0,219),(7,541)],[(21,-155),(31,179),(65,311),(89,-16),(91,22)],[(6,217),(13,494)],[(5,153),(14,91),(37,54),(44,42),(56,33),(74,281)],[(25,-134),(51,331)],[(26,328),(50,137),(52,-46),(116,34)]],[[(3,235),(11,177),(39,361)],[(23,411)],[(58,317)],[(0,596)],[(20,14),(55,325)],[(5,189),(14,199),(37,361)],[(16,479)]],[[(4,251),(12,-62),(40,-42),(60,209),(76,-42),(100,-9),(104,-11),(118,-9)],[(3,570)],[(24,179),(34,-194),(62,313)],[(1,211),(8,-31),(9,530)],[(0,202),(7,198),(10,216),(17,-213),(27,394)],[(6,543)],[(5,227),(14,-68),(37,-24),(44,59),(56,224),(74,-49),(106,54)]]],[[[(15,65),(73,27)],[(6,58),(13,39),(38,35),(43,-19),(57,-49),(75,-38),(107,-26)],[(32,385)],[(46,306)],[(25,396)],[],[]],[[(32,385)],[(2,196),(71,297)],[(6,94),(13,85),(38,26),(43,347)],[(79,262)],[(49,332),(92,28),(93,-27)],[],[(66,307)]],[[(1,219),(8,541)],[(0,150),(7,134),(10,116),(17,-37),(27,-69),(83,-98),(98,-66),(102,23)],[(21,112),(31,-209),(65,312)],[(6,153),(13,91),(38,54),(43,42),(57,33),(75,281)],[(5,217),(14,494)],[(25,328),(51,137),(53,-46),(115,34)],[(26,-134),(50,331)]],[[(19,424),(54,-11),(108,43)],[(1,149),(8,153),(9,-107),(18,-142),(28,86),(82,199),(99,4),(103,-41)],[(41,283),(87,-56)],[(15,202),(73,294)],[(6,-72),(13,307),(38,-50),(43,27),(57,151),(75,-92),(107,82)],[(46,343)],[(25,396)]],[[(4,570)],[(3,251),(11,-62),(39,-42),(61,209),(77,-42),(101,-9),(105,-11),(117,-9)],[(24,409)],[(1,202),(8,198),(9,216),(18,-213),(28,394)],[(0,211),(7,-31),(10,530)],[(6,227),(13,-68),(38,-24),(43,59),(57,224),(75,-49),(107,54)],[(5,543)]],[[(22,411)],[(4,235),(12,177),(40,361)],[(59,317)],[(19,14),(54,325)],[(1,596)],[(15,479)],[(6,189),(13,199),(38,361)]]],[[[(6,161),(13,119),(43,328),(57,-59),(75,-27),(107,-15)],[(5,161),(14,119),(44,328),(56,-59),(74,-27),(106,-15)],[(2,36),(71,-38),(78,-55)],[(25,-64),(51,24),(53,327)],[(26,-64),(50,24),(52,327)],[(67,307)],[(68,307)]],[[(21,418)],[(42,349)],[(0,112),(7,181),(10,89),(17,-15),(27,-15),(83,16),(98,17),(114,59)],[(2,190),(71,3),(78,5),(110,8),(121,6)],[(33,-31),(36,368)],[(49,227),(92,16),(93,187)],[(80,185),(95,185)]],[[(41,349)],[(21,149),(31,391)],[(1,112),(8,181),(9,89),(18,-15),(28,-15),(82,16),(99,17),(113,59)],[(32,-31),(35,368)],[(2,190),(71,3),(78,5),(110,8),(121,6)],[(79,185),(94,185)],[(49,211),(92,205)]],[[(24,98),(34,369)],[(58,289),(96,36)],[(3,193),(11,67),(39,-35),(61,44),(77,-23),(101,100)],[(21,170),(31,96),(65,-61),(89,223)],[(42,86),(86,240)],[(2,174),(78,4),(110,63)],[(33,-4),(36,269),(85,240)]],[[(59,289),(97,36)],[(24,-132),(34,175),(62,313)],[(4,193),(12,67),(40,-35),(60,44),(76,-23),(100,100)],[(41,86),(87,240)],[(21,151),(31,124),(65,-72),(89,63),(91,210)],[(32,-4),(35,269),(84,240)],[(2,174),(78,4),(110,63)]]],[[[(3,-6),(11,345),(39,41),(61,153),(77,-114),(101,4),(105,73),(117,4)],[(23,-60),(69,234),(120,8)],[(58,57),(96,168)],[(0,58),(7,-10),(27,-3),(83,-87),(102,8)],[(20,258),(55,-90),(109,67)],[(5,-23),(14,353),(37,28),(44,24),(56,141),(74,-99),(106,77)],[(16,-24),(72,263)]],[[(4,235),(12,363),(40,59),(60,315)],[(3,235),(11,363),(39,59),(61,315)],[(24,165),(34,-143),(62,33),(90,215)],[(1,-152),(8,200),(9,214),(18,67),(28,91),(82,-18),(99,138)],[(0,-152),(7,200),(10,214),(17,67),(27,91),(83,-18),(98,138)],[(6,224),(13,357),(38,88),(43,80),(57,317)],[(5,224),(14,357),(37,88),(44,80),(56,317)]],[[(29,391)],[(47,336)],[],[(3,-58),(11,306),(39,-45),(61,155),(77,-107),(105,83)],[(23,175),(69,298)],[(0,150),(7,-100),(10,119),(17,136),(27,-72),(83,242)],[(20,433)]],[[(30,323),(63,128),(112,52)],[(29,-139),(64,313)],[(81,259)],[(4,148),(12,108),(40,26),(60,15),(76,278)],[(3,213),(11,496)],[(1,207),(8,190),(9,188),(18,460)],[(0,142),(7,72),(10,72),(17,68),(27,114),(83,-101),(98,-81),(102,95)]]],[[[(22,-60),(70,234),(119,8)],[(4,-6),(12,345),(40,41),(60,153),(76,-114),(100,4),(104,73),(118,4)],[(59,57),(97,168)],[(19,258),(54,-90),(108,67)],[(1,58),(8,-10),(28,-3),(82,-87),(103,8)],[(15,-24),(73,263)],[(6,-23),(13,353),(38,28),(43,24),(57,141),(75,-99),(107,77)]],[[(30,-139),(63,313)],[(29,323),(64,128),(111,52)],[(81,129),(88,224)],[(4,213),(12,496)],[(3,148),(11,108),(39,26),(61,15),(77,278)],[(1,142),(8,72),(9,72),(18,68),(28,114),(82,-101),(99,-81),(103,95)],[(0,207),(7,190),(10,188),(17,460)]],[[(48,336)],[(30,391)],[],[(22,175),(70,298)],[(4,-58),(12,306),(40,-45),(60,155),(76,-107),(104,83)],[(19,433)],[(1,150),(8,-100),(9,119),(18,136),(28,-72),(82,242)]]],[[[],[],[],[(29,391)],[(47,324)],[(3,28),(11,22),(39,76),(61,-10),(77,-32),(101,19),(105,-47),(117,18)],[(23,357),(69,193),(120,8)]],[[],[],[],[(30,319),(63,141),(112,62)],[(29,319),(64,141),(111,62)],[(4,207),(12,116),(40,-125),(60,-201),(76,-46),(100,-4),(104,41),(118,12)],[(3,207),(11,116),(39,-125),(61,-201),(77,-46),(101,-4),(105,41),(117,12)]]],[[[],[],[],[(48,324)],[(30,391)],[(22,357),(70,193),(119,8)],[(4,28),(12,22),(40,76),(60,-10),(76,-32),(100,19),(104,-47),(118,18)]]]]
private def bG0 : L2M := [[[[(69,271)],[(41,805)],[(66,295)],[(79,219)],[(25,2648),(36,-38),(56,385)],[(47,430)],[(16,2931),(27,-602),(33,1398),(49,125),(65,296)]],[[(42,805)],[(24,3041)],[(25,2897)],[(26,2897)],[(16,3609)],[(17,3609)]],[[(41,132),(61,304)],[(9,3854)],[(13,1628),(23,3319)],[(12,3775)],[(4,1685),(6,4101)]],[[(47,-30),(75,237)],[(16,1275),(27,-400),(33,2528)],[(45,540)],[(20,3415),(31,-140),(39,111),(57,340)]],[[(17,-579),(28,-238),(34,2059),(50,419)],[(20,89),(31,2627)],[(19,3464)]],[[(67,4),(73,255)],[(21,3377)]],[[(22,2820),(38,1500),(44,245),(51,412)]]],[[[(70,271)],[(59,306)],[(26,2648),(35,-30),(55,386)],[(80,219)],[(17,2931),(28,-597),(34,1398),(50,126),(60,305)],[(48,430)]],[[(42,132),(62,301)],[(13,3699)],[(10,3852)],[(4,4452)],[(11,3791)]],[[(16,-579),(27,-236),(33,2059),(49,419)],[(17,1275),(28,-406),(34,2527)],[(20,3464)],[(19,89),(32,2627)]],[[(48,-30),(76,237)],[(19,3415),(32,-140),(40,111),(58,340)],[(46,540)]],[[(21,2820),(37,1500),(43,245),(52,412)],[(22,3377)]],[[(68,4),(74,255)]]],[[[(24,609),(81,194)],[(25,238),(36,2522)],[(26,236),(35,2522)],[(16,-125),(27,2777)],[(17,-131),(28,2776)]],[[(12,488),(15,3617)],[(4,1045),(6,704),(18,3525)],[(1,5660)],[(2,405),(3,5203)]],[[(11,488),(14,3617)],[(2,5221)],[(0,5662)]],[[(7,3881)],[(5,4431)]],[[(8,3881)]]],[[[(45,128),(77,223)],[(20,2005),(31,-729),(39,807)],[(67,284)],[(21,-577),(37,1863),(43,719)]],[[(19,2005),(32,-729),(40,807)],[(21,1323),(37,2522)],[(22,1323),(38,2522)]],[[(63,296)],[(29,2685)]],[[(30,2557),(53,403)]]],[[[(46,128),(78,223)],[(22,-577),(38,1863),(44,719)],[(68,284)]],[[(29,2557),(54,403)],[(30,2685)]],[[(64,296)]]],[[[(71,263)],[(82,148)]],[[(83,148)]]],[[[(72,263)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 7 40 32 8 bH0 bG0 0 7 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 7 40 32 8 bH0 bG0 7 7 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 7 40 32 8 bH0 bG0 14 7 = true := by decide
private theorem ok2_0_3 : h2cSlice bP0 7 40 32 8 bH0 bG0 21 7 = true := by decide
private def bP1 : List Nat := [0,3,6,7,8,10,15]
private def bH1 : L2M := [[[[(3,-27),(17,67),(82,-83),(88,-78),(100,-8),(149,-14)],[(13,8),(39,23),(41,-139),(61,-117),(96,66),(126,-52)],[(42,-39),(44,-61),(47,-9),(97,213)],[(21,369),(26,-154),(58,-107),(76,-187),(108,26)],[(23,-208),(40,332),(57,41),(94,121),(117,51),(123,7)],[(0,197),(12,207),(71,363)],[(2,230),(8,151),(32,-31),(68,375),(92,19),(106,18),(111,9),(128,-6),(146,16)]],[[(6,253),(51,170),(59,-108),(77,170),(98,-107),(99,-78),(127,-14),(129,-28)],[(3,301),(17,171),(82,-61),(88,-146),(100,159)],[(23,-216),(40,403),(57,118),(94,176),(117,8),(123,62)],[(35,-256),(70,9),(107,-75),(132,37)],[(11,-39),(29,420),(31,-29),(50,34),(125,58)],[(15,24),(19,537)],[(37,343),(63,-7),(81,18),(86,286)]],[[(5,262),(62,395)],[(1,295),(10,596)],[(3,292),(17,-90),(82,214),(88,168),(100,-3),(119,-14),(122,64)],[(18,552)],[(6,619)],[(35,-51),(70,299),(107,101)],[(43,69),(46,442)]],[[(4,213),(20,101),(67,-95),(74,-83),(80,234),(91,-74),(109,6),(121,37),(136,-9)],[(24,-19),(55,-137),(134,36)],[(64,222),(66,-54),(87,277)],[(3,286),(17,87),(82,-190),(88,-16),(100,104),(119,-59),(122,-5),(149,13)],[(18,-133),(36,-35),(60,410)],[(23,37),(40,468)],[(53,424)]],[[(1,208),(10,190),(14,-114),(69,-44),(78,-52),(104,-97),(112,-52),(130,-24),(148,5)],[(16,124),(34,134),(49,-41),(54,423)],[(13,-14),(39,-21),(41,-152),(61,-173),(96,221)],[(64,393)],[(3,178),(17,28),(82,-147),(88,-106),(100,-133),(119,45),(122,3),(149,17)],[(7,-155),(21,521)],[(15,-41),(19,220),(27,-258),(48,30),(73,359)]],[[(2,211),(8,56),(32,-33),(68,382)],[(9,-251),(33,484)],[(24,508)],[(1,699)],[(4,485),(20,153),(67,-179),(74,54),(80,331)],[(3,136),(17,148),(82,323)],[(11,-26),(29,-81),(31,-64),(50,433)]],[[(0,249),(12,110),(71,301),(85,-95),(95,-10),(105,9),(113,-23),(120,-3),(144,-12)],[(53,151),(83,-64),(103,133)],[(25,36),(72,49),(101,-56),(133,8)],[(37,-200),(63,154),(81,-63),(86,219),(131,-15)],[(9,232),(33,363),(38,21),(65,-176),(115,50)],[(16,-178),(34,-123),(49,316),(54,194),(75,59),(151,-10)],[(3,200),(17,182),(82,-19),(88,275)]]],[[[(64,69),(66,228),(87,214),(139,29)],[(6,72),(51,68),(59,-18),(77,31),(98,-71),(99,-38),(127,6),(129,-14),(142,-8)],[(11,-138),(29,491)],[(42,54),(44,287),(47,-58),(97,-95),(114,76)],[(7,-53),(21,15),(26,31),(58,418)],[(43,240),(46,-82),(90,204),(102,-131),(145,12)],[(28,36),(30,-85),(45,404),(56,-41),(89,18),(110,57),(157,5)]],[[(24,81),(55,420)],[(5,223),(62,-137),(79,-83),(84,-169),(116,-23),(124,-45),(140,14),(143,-13)],[(6,195),(51,-139),(59,126),(77,54),(98,88),(99,-95),(127,-17),(129,-20),(142,21)],[(13,219),(39,392),(41,12),(61,-214),(96,29),(126,-3),(154,8)],[(64,62),(66,385)],[(42,300),(44,164),(47,-145),(97,-190),(137,32)],[(22,257),(52,-132),(147,18)]],[[(16,553)],[(4,304),(20,142),(67,-107),(74,-60),(80,-154),(91,-52),(109,-5),(121,-17),(136,33)],[(18,-179),(36,-87),(60,341),(93,207),(152,10)],[(6,141),(51,80),(59,313),(77,50),(98,-134),(99,-9),(127,57)],[(13,566)],[(11,96),(29,395),(31,-34),(50,53),(125,45),(141,22)],[(0,265),(12,582)]],[[(5,639)],[(1,24),(10,200),(14,272),(69,-158),(78,150),(104,9),(112,31),(130,14),(148,17)],[(3,609),(17,-9),(88,-78),(100,-68),(119,67)],[(18,28),(36,-126),(60,-259),(93,251)],[(6,296),(51,6),(59,-88),(77,-193),(98,23),(99,164)],[(35,381),(70,-5),(107,-24),(132,33)],[(43,454)]],[[(37,474)],[(2,45),(8,284),(32,181),(68,33),(92,-154),(106,-30),(111,84)],[(4,643)],[(5,620),(62,-36),(79,-44),(84,-9),(116,65),(124,-25),(140,-8)],[(16,-130),(34,484)],[(6,88),(51,299),(59,33),(77,-72),(98,168)],[(7,136),(21,67),(26,-183),(58,314),(76,-208),(108,-60)]],[[(15,-84),(19,175),(27,496)],[(0,193),(12,62),(71,-229),(85,-84),(95,-37),(105,115)],[(9,599)],[(28,-29),(30,-49),(45,446)],[(2,289),(8,601)],[(1,323),(10,120),(14,558)],[(6,195),(51,103),(59,-65),(77,336),(98,39),(127,-11),(129,51)]]],[[[(9,12),(33,25),(38,-3),(65,28),(153,10)],[(25,501)],[(5,79),(62,-16),(79,-76),(84,72),(116,11),(124,19),(140,-17),(143,21)],[(16,26),(34,-82),(49,-128),(54,-28),(75,348)],[(24,18),(55,27),(155,-5)],[(39,472)],[(23,128),(40,-13),(57,-170),(94,247)]],[[(37,-19),(63,15),(81,326)],[(2,437),(8,140),(32,487)],[(4,183),(20,126),(67,384)],[(5,224),(62,294),(79,65),(84,66),(116,40),(124,40),(140,29)],[(16,-61),(34,-67),(49,-134),(54,-3),(75,332),(135,33)],[(6,431),(51,55),(59,411)],[(7,-265),(21,-32),(26,237),(58,9),(76,-290),(108,93)]],[[(25,334),(72,193),(101,139)],[(28,495)],[(1,128),(10,165),(14,130),(69,370)],[(4,302),(20,521)],[(5,277),(62,-101),(79,85),(84,316)],[(18,-36),(36,477)],[(42,455)]],[[(43,-10),(46,229),(90,121),(102,109),(145,20)],[(15,557)],[(2,182),(8,170),(32,159),(68,27),(92,253)],[(25,309),(72,210),(101,-70),(133,37)],[(37,4),(63,26),(81,166),(86,-19),(131,42)],[(5,292),(62,-3),(79,339)],[(64,84),(66,294),(87,37),(139,-19),(158,3)]],[[(35,-14),(70,369)],[(7,256),(21,-85),(26,501)],[(0,275),(12,225),(71,-24),(85,68),(95,241)],[(22,521)],[(15,44),(19,3),(27,47),(48,438)],[(30,491)],[(5,312),(62,192),(79,-116),(84,77),(116,-5),(124,61)]]],[[[(25,-230),(72,362)],[(28,-94),(30,-193),(45,39),(56,223),(89,-146),(110,86)],[(1,227),(10,57),(14,200),(69,128),(78,341)],[(4,16),(20,25),(67,-35),(74,-27),(80,-21),(91,-46),(109,92)],[(5,301),(62,291),(79,104),(84,121),(116,71)],[(18,-301),(36,90),(60,393),(93,83),(118,24)],[(42,34),(44,14),(47,438)]],[[(2,687)],[(9,-179),(38,473)],[(24,-284),(55,50),(134,-9),(155,7)],[(1,204),(10,-4),(14,158),(69,48),(78,317),(104,-32),(112,6),(130,49)],[(4,45),(20,268),(67,-138),(74,169),(80,116),(91,260)],[(3,644)],[(11,593)]],[[(53,233),(83,316)],[(22,-72),(52,389),(147,12),(156,-3)],[(28,-29),(30,-82),(45,-47),(56,419)],[(2,179),(8,-58),(32,193),(68,-16),(92,-76),(106,51),(111,-16),(128,51)],[(25,-209),(72,319),(101,-78),(133,10)],[(4,247),(20,-65),(67,-22),(74,46),(80,132),(91,-60),(109,-53),(121,6)],[(13,191),(39,64),(41,139),(61,400)]],[[(23,518)],[(42,-49),(47,401),(97,21),(114,50),(137,10)],[(43,-21),(46,-208),(90,261)],[(0,185),(12,180),(71,191),(85,-145),(95,-164),(105,4),(113,-23),(120,67)],[(22,53),(52,426)],[(9,392),(33,-16),(38,319),(65,-153),(115,73)],[(4,186),(20,126),(67,-79),(74,349)]]],[[[(28,373),(30,-86),(45,-121),(56,-152),(89,237),(110,-5)],[(37,68),(63,393)],[(16,36),(34,61),(49,-35),(54,147),(75,20)],[(24,-285),(55,30),(134,-35)],[(1,63),(10,50),(14,42),(69,55),(78,67),(104,58),(112,-18),(130,6),(148,-17)],[(64,253),(66,-132),(87,-178),(139,-12)],[(35,481)]],[[(15,226),(19,-64),(27,19),(48,-242),(73,317)],[(0,741)],[(9,-99),(33,11),(38,93),(65,391)],[(28,371),(30,-70),(45,-115),(56,-5),(89,267)],[(2,306),(8,66),(32,-273),(68,-107),(92,-62),(106,-98),(111,-10),(128,-12),(146,18)],[(1,357),(10,-180),(14,92),(69,-8),(78,-15),(104,130)],[(6,437),(51,429)]],[[(7,205),(21,178),(26,301),(58,54),(76,348)],[(11,72),(29,-21),(31,490)],[(53,18),(83,17),(103,-9),(138,30)],[(43,206),(46,-58),(90,-35),(102,136)],[(0,242),(12,43),(71,110),(85,-182),(95,87),(105,-61),(113,-34),(120,-35),(144,20)],[(37,3),(63,358),(81,-45),(86,-28),(131,-22)],[(1,136),(10,-5),(14,275),(69,73),(78,-156),(104,-45),(112,81)]]],[[[(11,-78),(29,-109),(31,-109),(50,354),(125,11),(141,-3),(150,-10)],[(23,-5),(40,-27),(57,418)],[(22,124),(52,272),(147,-16),(156,6)],[(15,399),(19,3),(27,-75),(48,-297),(73,-7)],[(53,-26),(83,229),(103,95),(138,-5)],[(2,97),(8,32),(32,15),(68,15),(92,55),(106,-10),(111,-5),(128,-21),(146,6)],[(16,-114),(34,376),(49,51),(54,27),(75,-40),(135,6),(151,11)]],[[(3,291),(17,552)],[(13,-103),(39,-6),(41,467)],[(42,17),(44,451)],[(7,603)],[(23,150),(40,-72),(57,369),(94,134),(117,71)],[(0,161),(12,185),(71,43),(85,306)],[(2,137),(8,252),(92,111),(106,111)]]],[[[(16,-36),(34,-102),(49,435)],[(4,244),(20,167),(67,-119),(74,323),(80,-40),(91,-7),(109,-9),(121,66)],[(18,82),(36,149),(60,151),(93,-215),(118,68)],[(6,236),(51,126),(77,343)],[(13,-6),(39,-156),(41,354),(61,-240),(96,-18),(126,57)],[(11,-191),(29,-25),(31,349),(50,50),(125,-34),(141,14),(150,13)],[(0,-15),(12,70),(71,10),(85,46),(95,32),(105,-12),(113,79)]]]]
private def bG1 : L2M := [[[[(34,-246),(52,109),(70,335)],[(9,3013)],[(4,3447)],[(40,-291),(65,341)],[(8,1712),(22,663)],[(28,541)],[(11,277),(13,128),(25,-205),(45,173),(59,374)]],[[(57,382)],[(19,1784)],[(3,3488)],[(4,1298),(33,490)],[(12,34),(32,492)],[(5,3356)]],[[(6,3293)],[(12,-1995),(32,99),(39,-72),(56,389)],[(1,4212)],[(2,1397),(10,2913)],[(16,2107)]],[[(1,1217),(43,450)],[(28,-287),(46,-241),(72,43),(83,224)],[(17,-83),(41,454)],[(63,-113),(69,336)]],[[(15,-1330),(20,201),(36,472)],[(5,1949),(21,677)],[(18,1431),(30,517)]],[[(14,814),(24,624)],[(34,487)]],[[(3,1052),(35,473)]]],[[[(7,35),(37,469)],[(40,11),(65,-7),(67,341)],[(8,-2018),(22,-221),(27,556)],[(19,712),(54,395)],[(15,2209)],[(2,-911),(10,569),(26,17),(38,-238),(58,380)]],[[(28,-26),(46,-93),(72,330)],[(15,883),(20,-125),(36,80),(42,450)],[(6,3245),(49,420)],[(62,21),(77,-37),(82,282)],[(0,1115),(64,343)]],[[(6,1919),(49,120),(60,-69),(71,334)],[(12,2548)],[(11,2793)],[(14,1754),(24,333),(29,-77),(47,436)]],[[(1,322),(43,-128),(55,393)],[(2,-522),(10,1396),(26,581)],[(16,-478),(44,449)]],[[(18,1682),(30,77),(31,504)],[(9,296),(23,-165),(48,435)]],[[(8,-245),(22,23),(27,-169),(50,415)]]],[[[(5,-300),(21,15),(76,-7),(80,283)],[(62,360)],[(11,69),(13,2445)],[(63,359)],[(68,85),(79,294)]],[[(11,399),(13,499),(25,70),(45,449)],[(2,3952)],[(18,2021)],[(9,2229),(23,-318),(48,139),(81,282)]],[[(17,2040)],[(0,4664)],[(7,3198)]],[[(57,67),(61,360)],[(4,396),(33,-5),(53,402)]],[[(15,-1932),(20,754)]]],[[[(2,474),(10,-172),(26,-90),(38,465)],[(17,537),(41,-121),(75,319)],[(0,1417),(64,-8),(78,308)],[(7,1154),(37,213),(66,341)]],[[(5,-134),(21,-231),(76,317)],[(14,2434)],[(34,-149),(52,404)]],[[(68,338)],[(40,461)]],[[(6,584),(49,185),(60,360)]]],[[[(62,-51),(77,313)],[(16,-829),(44,-41),(51,410)],[(57,-85),(61,-16),(74,323)]],[[(9,-2110),(23,628)],[(8,3018)]],[[(12,1580),(32,56),(39,462)]]],[[[(3,537),(35,204),(73,326)],[(28,-207),(46,444)]],[[(11,1705),(13,142),(25,614)]]],[[[(14,368),(24,110),(29,523)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 29 200 16 8 bH1 bG1 0 7 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 29 200 16 8 bH1 bG1 7 7 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 29 200 16 8 bH1 bG1 14 7 = true := by decide
private theorem ok2_1_3 : h2cSlice bP1 29 200 16 8 bH1 bG1 21 7 = true := by decide
private def bP2 : List Nat := [1,2,3,5,6,10]
private def bH2 : L2M := [[[[(3,38),(22,46),(44,-5),(46,50),(59,-13),(64,69)],[(21,-43),(34,377)],[],[(32,389)],[(28,247),(80,17)],[]],[[(5,-12),(10,205),(16,157),(40,11),(49,4),(56,210),(65,11)],[(3,21),(22,371),(44,17),(46,-72),(59,3),(64,-13)],[(21,-43),(34,377)],[(15,89),(17,-157),(39,359)],[(32,321),(38,204),(72,35)],[]],[[(0,348),(48,307)],[(5,287),(10,90),(16,444)],[(3,179),(22,213),(44,-79),(46,314)],[(23,-4),(27,409)],[(15,444)],[(62,147)]],[[(4,-36),(11,241),(45,67),(47,212),(51,79),(67,49)],[(20,430)],[],[(3,218),(22,-5),(44,-228),(46,-54),(59,-27),(64,-29),(69,45)],[(21,221),(34,297),(74,32)],[(28,409)]],[[(2,130),(6,97),(29,87),(43,68),(52,43),(54,248)],[(4,397),(11,202),(45,49),(47,308)],[(20,37),(25,414)],[(5,241),(10,484)],[(3,242),(22,-26),(44,335)],[(32,362),(38,19),(72,25),(87,3)]],[[(1,163),(50,91),(55,243)],[(9,49),(12,113),(14,455)],[(19,-9),(36,368)],[(2,248),(6,187),(29,406)],[(4,230),(11,484)],[(3,169),(22,112),(46,90),(59,167)]]],[[[(0,324),(48,-116),(53,-10),(57,-204),(77,22)],[(5,15),(10,-2),(16,52),(40,-19),(49,8),(56,-89),(65,-2)],[(3,64),(22,421)],[(23,251),(27,-198),(78,-12)],[(15,-82),(17,-46),(39,349),(71,36)],[]],[[(33,377)],[(0,246),(48,-189),(53,-21),(57,-198),(77,21)],[(5,223),(10,-103),(16,22),(40,86),(49,-42),(56,242)],[(31,216)],[(23,420)],[]],[[(2,260),(6,297),(29,-85),(43,347)],[(4,225),(11,-40),(45,316)],[(20,349),(25,-79),(73,8)],[(5,171),(10,112),(16,-56),(40,11),(49,285)],[(3,389),(22,376),(44,-7),(46,-7),(59,-10),(64,-3),(69,-16)],[(32,-116),(38,361)]],[[(7,171),(8,10),(13,456)],[(2,139),(6,100),(29,-161),(43,-122),(52,271)],[(4,558)],[(0,625)],[(5,164),(10,200),(16,-154),(40,-93),(49,-239),(56,-104),(65,56)],[(15,-82),(17,-46),(39,349),(71,36)]],[[(24,57),(37,366)],[(1,315),(50,278)],[(9,45),(12,483)],[(7,-199),(8,-61),(13,231),(35,321),(75,26)],[(2,105),(6,534)],[(5,196),(10,218),(16,14),(40,355)]]],[[[],[(33,377)],[(0,47),(48,63),(53,59),(57,-34),(77,2),(85,6)],[],[(31,402)],[]],[[(7,-23),(8,501)],[(2,567)],[(4,183),(11,22),(45,30),(47,65),(51,276)],[(0,196),(48,-66),(53,24),(57,216)],[(5,549)],[(15,46),(17,441)]],[[(42,210),(83,7)],[(7,506)],[(2,181),(6,100),(29,7),(43,-52),(52,-217),(54,113),(66,-25)],[(33,304)],[(0,237),(48,51),(53,-79),(57,84),(77,-6)],[(23,232),(27,286),(78,21)]],[[],[(24,206),(37,276),(61,156)],[(1,251),(50,13),(55,92),(58,170)],[(42,352)],[(7,91),(8,135),(13,-201),(35,374)],[(0,266),(48,25),(53,252)]]],[[[(9,297),(12,-156),(14,-125),(18,168),(70,37)],[(19,182),(36,-61),(82,13)],[],[(4,62),(11,45),(45,16),(51,-29),(67,-21),(76,30)],[(20,313),(25,-116),(73,32)],[(21,422)]],[[(1,621)],[(9,105),(12,-107),(14,-39),(18,438)],[(19,432)],[(2,196),(6,-54),(29,83),(43,189),(52,-71),(54,-170),(60,-10),(66,50)],[(4,214),(11,-10),(45,-257),(47,-8),(51,-96),(67,31)],[(3,566)]],[[(41,355)],[(26,183)],[],[(1,210),(50,-40),(55,-83),(58,-100),(63,80)],[(9,494)],[(4,147),(11,167),(45,147),(47,-137),(51,121),(67,-40),(76,15),(86,4)]]],[[[(24,207),(37,-165),(61,-24),(79,18)],[(1,363),(50,-46),(55,-51),(58,51),(63,-33),(68,45)],[(9,-173),(12,86),(14,-39),(18,379),(70,10)],[(7,295),(8,-126),(13,153),(35,-59),(75,31)],[(2,-11),(6,49),(29,-2),(43,61),(52,-52),(54,7),(60,-32)],[(5,206),(10,243),(16,-141),(40,-27),(49,-237),(56,-121),(65,56)]],[[(30,248),(84,6)],[(41,346),(81,15)],[(26,413)],[(24,416)],[(1,288),(50,-110),(55,-51),(58,38),(63,-33),(68,45)],[(2,25),(6,183),(29,173),(43,-187),(52,-7),(54,-37),(60,165)]]],[[[],[],[],[(30,403)],[(41,346),(81,15)],[(1,68),(50,47),(58,64),(63,2)]]]]
private def bG2 : L2M := [[[[(49,260)],[(51,221)],[(35,326)],[(26,502)],[(9,2516),(21,701)],[(5,3207)]],[[(35,10),(54,207)],[(33,332)],[(9,3007)],[(8,2499),(18,965)],[(1,1024),(12,2612)]],[[(17,1357)],[(8,3051)],[(7,2212),(29,465)],[(6,3196)]],[[(24,613)],[(5,1930),(15,1854),(20,790)],[(10,2937)]],[[(1,-563),(12,-783),(19,627),(25,604)],[(2,3368)]],[[(3,3343)]]],[[[(33,46),(52,219)],[(17,265),(40,286)],[(8,822),(18,724),(23,631)],[(7,8),(29,17),(50,225)],[(6,-1255),(14,2377)]],[[(37,294)],[(7,3114)],[(4,1896),(34,326)],[(16,1827)]],[[(5,753),(15,2203)],[(1,1796),(12,132),(19,933)],[(2,1847),(30,113),(32,338)]],[[(6,-249),(14,451),(28,61),(38,293)],[(0,1395),(43,281)]],[[(41,285)]]],[[[(44,279)],[(4,3288)],[(45,272)],[(11,2817)]],[[(1,3420)],[(6,139),(14,2082),(28,484)],[(0,3606)]],[[(16,-442),(48,261)],[(47,266)]],[[(13,2405)]]],[[[(27,491)],[(10,1162),(22,654)],[(31,340)]],[[(2,687),(30,461)],[(3,1329),(36,316)]],[[(39,290)]]],[[[(0,272),(43,114),(53,209)],[(41,-27),(55,199)]],[[(42,283)]]],[[[(46,270)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 7 40 32 8 bH2 bG2 0 7 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 7 40 32 8 bH2 bG2 7 7 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 7 40 32 8 bH2 bG2 14 7 = true := by decide
private def bP3 : List Nat := [0,1,2,5,6,7,10]
private def bH3 : L2M := [[[[(1,156),(17,93),(38,54),(54,-78),(67,144),(81,-18)],[(41,889)],[],[(24,535),(50,654)],[(70,196)],[],[]],[[(5,-95),(8,358),(14,364),(22,295),(43,-427),(72,-410),(80,-55)],[(1,391),(17,-317),(38,206),(54,615),(67,-204),(81,17)],[(41,895)],[(27,806),(40,553),(47,-277)],[(24,387),(50,630)],[(70,526)],[]],[[(7,473),(18,421),(28,138),(42,136),(56,736)],[(5,346),(8,1331)],[(1,834),(17,128),(38,-144),(54,-152),(67,550)],[(26,56),(32,991)],[(27,55),(40,139),(47,831)],[(24,1113)],[(74,458)]],[[(9,308),(10,110),(25,-182),(37,186),(52,638),(65,29),(69,-413)],[(29,1021)],[(57,59)],[(1,-104),(17,610),(38,-12),(54,624),(67,-61),(81,26)],[(41,758)],[],[(24,434),(50,808)]],[[(0,117),(3,314),(4,136),(12,393),(16,127),(20,496),(46,229),(68,548)],[(9,592),(10,443),(25,646),(37,-48),(52,794)],[(29,136),(34,185),(61,-485)],[(5,485),(8,422),(14,297),(22,1139)],[(1,873),(17,254),(38,-235),(54,-570),(67,233),(81,-38)],[(41,782)],[(27,-316),(40,898)]],[[(2,56),(11,518),(13,259),(49,-284),(73,174),(77,-164)],[(0,427),(3,258),(4,405),(12,1263)],[(9,1321)],[(7,690),(18,99),(28,1046)],[(5,116),(8,430),(14,1242)],[(1,293),(17,181),(38,14),(54,-188),(67,-477),(81,44)],[(26,1090)]],[[(6,805),(35,-72),(60,685)],[(33,203),(51,767)],[(66,181),(78,324)],[(9,595),(10,435),(25,-287),(37,918)],[(29,107),(34,934)],[(57,733)],[(1,408),(17,426),(38,903)]]],[[[(7,72),(18,642),(28,-191),(42,587),(56,36),(76,136)],[(8,129),(14,-26),(22,10),(43,65),(72,161),(80,21)],[(1,563),(17,-282),(38,193),(54,573),(67,-84),(81,14)],[(26,-222),(32,-309),(55,543),(75,-10)],[(27,702),(40,139),(47,-335)],[(24,-304),(50,468)],[(74,-78)]],[[(30,728),(59,-585)],[(7,-42),(18,553),(28,-210),(42,586),(56,-116),(76,127)],[(5,466),(8,261),(14,-167),(22,-351),(43,100),(72,-465),(80,-59)],[(44,710)],[(26,-362),(32,390),(55,668),(75,180)],[(27,1050)],[]],[[(0,351),(3,508),(4,354),(12,-296),(16,-173),(20,1156)],[(9,537),(10,-61),(25,318),(37,-155),(52,-97),(65,469),(69,357)],[(29,770),(34,-179),(61,424)],[(5,-188),(8,350),(14,192),(22,362),(43,732),(72,52),(80,-57)],[(1,825),(17,462),(38,188),(54,744)],[(41,-195)],[(27,775),(40,214),(47,-196)]],[[(2,606),(11,164),(13,1244)],[(0,327),(3,-442),(4,333),(12,100),(16,-24),(20,501),(46,-234),(68,-276)],[(9,365),(10,418),(25,1091)],[(7,542),(18,1170)],[(5,574),(8,-529),(14,228),(22,302),(43,-110),(72,-94),(80,19)],[(1,1445)],[(26,-43),(32,-389),(55,742)]],[[(36,883)],[(2,713),(11,-112),(13,411),(49,-52),(73,-418),(77,40)],[(0,1457)],[(30,232),(59,695)],[(7,532),(18,525),(28,131),(42,892)],[(5,319),(8,342),(14,506),(22,-232),(43,183),(72,483)],[(44,-288)]],[[(15,84),(21,241),(23,1120)],[(6,694),(35,-118),(60,-113),(64,-620),(79,-111)],[(33,359),(51,806)],[(0,615),(3,-117),(4,20),(12,85),(16,338),(20,761),(46,837)],[(9,407),(10,476),(25,377),(37,509),(52,-498),(65,530),(69,226)],[(29,-331),(34,418),(61,667)],[(5,393),(8,395),(14,48),(22,122),(43,308),(72,208),(80,276)]]],[[[(63,150)],[(30,730),(59,-537)],[(7,160),(18,14),(28,-43),(42,-60),(56,146),(76,102)],[(62,145)],[(44,780)],[(26,-221),(32,758),(55,326),(75,257)],[]],[[(2,577),(11,1271)],[(0,207),(3,99),(4,1378)],[(9,295),(10,328),(25,244),(37,-179),(52,-385),(65,26),(69,-432)],[(7,267),(18,301),(28,370),(42,-361),(56,103),(76,236)],[(5,405),(8,627),(14,341),(22,-330),(43,884)],[(1,598),(17,1180)],[(26,245),(32,737),(55,339),(75,443)]],[[(36,-67)],[(2,502),(11,285),(13,589),(49,814)],[(0,512),(3,-150),(4,395),(12,-37),(16,350),(20,-206),(46,94),(68,357)],[(30,598),(59,-505)],[(7,336),(18,566),(28,66),(42,-357),(56,-48),(76,-336)],[(5,1376)],[(44,862)]],[[],[(36,927)],[(2,324),(11,308),(13,-381),(49,560),(73,205),(77,-130)],[(63,282)],[(30,1006)],[(7,369),(18,-351),(28,374),(42,578),(56,-209),(76,-137)],[(62,658)]],[[(19,1162)],[(15,236),(21,1153)],[(6,395),(35,508),(60,80),(64,-627),(79,40)],[(2,1437)],[(0,122),(3,561),(4,286),(12,172),(16,1193)],[(9,145),(10,1291)],[(7,564),(18,265),(28,-386),(42,-126),(56,-236),(76,381)]]],[[[(6,538),(35,352),(60,-34),(64,645)],[(33,568),(51,-533)],[(66,15),(78,-53)],[(9,51),(10,41),(25,-11),(37,56),(52,-152),(65,-156),(69,50)],[(29,701),(34,-278),(61,241)],[(57,-50)],[(1,37),(17,727),(38,131),(54,557),(67,15),(81,-16)]],[[(15,471),(21,-143),(23,-58),(31,-624),(53,716)],[(6,1358)],[(33,567),(51,-598)],[(0,82),(3,406),(4,262),(12,-301),(16,-333),(20,214),(46,530),(68,182)],[(9,-217),(10,367),(25,643),(37,75),(52,318),(65,-207),(69,-170)],[(29,734),(34,-313),(61,265)],[(5,530),(8,-161),(14,425),(22,834),(43,744),(72,35),(80,31)]],[[(19,163),(39,902)],[(15,-583),(21,338),(23,-95),(31,270),(53,752)],[(6,966),(35,930)],[(2,625),(11,-162),(13,478),(49,-443),(73,472)],[(0,212),(3,1431)],[(9,473),(10,380),(25,142),(37,-356),(52,214),(65,-132),(69,528)],[(7,1337)]],[[(45,810)],[(48,710)],[(58,84)],[(6,342),(35,456),(60,-61),(64,624),(79,-15)],[(33,983)],[(66,576)],[(9,-50),(10,355),(25,-162),(37,323),(52,41),(65,637)]]],[[[(19,-196),(39,7)],[(15,632),(21,-287),(23,-223),(31,-266),(53,304)],[(6,777),(35,-330),(60,37),(64,-338),(79,71)],[(2,128),(11,-37),(13,776),(49,323),(73,23),(77,3)],[(0,-69),(3,131),(4,-16),(12,-5),(16,100),(20,36),(46,-127)],[(9,-118),(10,454),(25,674),(37,-10),(52,352),(65,-242),(69,-78)],[(7,481),(18,599),(42,-433),(56,-61),(76,-236)]],[[(71,497)],[(19,-274),(39,658)],[(15,701),(21,-511),(23,-288),(31,216),(53,671)],[(36,834)],[(2,-27),(11,-14),(13,684),(49,428),(73,-24),(77,-26)],[(0,532),(3,331),(4,-209),(12,306),(16,-185),(20,-425),(46,195),(68,-129)],[(30,416),(59,667)]],[[],[(45,692)],[(48,808)],[(15,1198)],[(6,662),(35,-422),(60,52),(64,-199),(79,28)],[(33,422),(51,621)],[(3,38),(4,-9),(12,244),(16,284),(20,29),(46,571),(68,-367)]]],[[[],[(71,447)],[(19,-99),(39,857)],[],[(36,845)],[(2,126),(11,88),(13,36),(49,-140),(73,-74),(77,114)],[(63,647)]],[[],[],[(45,838)],[(19,60),(39,871)],[(15,209),(21,331),(23,233),(31,991)],[(6,623),(35,-50),(60,-272),(64,-360),(79,282)],[(2,417),(11,210),(13,388),(49,-158),(73,-269),(77,374)]]],[[[],[],[],[(45,833)],[(48,815)],[(58,722)],[(6,163),(35,129),(60,17),(64,-125),(79,60)]]]]
private def bG3 : L2M := [[[[(78,577)],[(67,612)],[(31,-12),(71,595)],[(73,586)],[(16,1718)],[(5,7769)],[(41,793)]],[[(31,901)],[(22,-87),(45,767)],[(16,597),(37,846)],[(5,4404),(21,-296),(36,850)],[(2,8167)],[(7,7598)]],[[(32,-57),(70,599)],[(5,7154),(21,149),(36,192),(47,746)],[(2,485),(24,210),(33,-125),(62,654)],[(1,8372)],[(0,788),(6,7694)]],[[(41,-18),(49,714)],[(7,3785),(27,-487),(48,722)],[(0,8434)],[(39,178),(64,639)]],[[(0,-1890),(6,796),(18,-334),(20,24),(40,-42),(58,672)],[(9,7282)],[(13,5190),(19,692),(46,750)]],[[(3,5679),(14,5113)],[(4,7930)]],[[(50,91),(69,603)]]],[[[(22,1138)],[(32,896)],[(5,544),(21,1155)],[(2,3336),(24,1086)],[(1,-933),(35,71),(44,-44),(68,604)],[(0,-277),(6,-4248),(18,-159),(20,1165)]],[[(57,676)],[(2,7954),(24,-356),(33,872)],[(1,2755),(35,850)],[(61,39),(65,637)],[(9,746),(17,1465)]],[[(7,249),(27,1037)],[(0,2292),(6,-1375),(18,1447)],[(9,2610),(17,333),(26,-106),(30,194),(52,698)],[(13,5901)]],[[(9,1444),(17,-36),(26,1046)],[(3,1625),(14,2234),(29,-335),(38,-94),(43,782)],[(4,804),(11,4229),(25,-712),(42,788)]],[[(15,3260)],[(23,-91),(51,211),(55,-21),(83,490)]],[[(12,5990)]]],[[[(76,581)],[(1,6199),(35,-62),(44,776)],[(61,654)],[(75,582)],[(3,3618),(14,-3177),(29,941)]],[[(0,7224),(6,-882),(18,-382),(20,-116),(40,824)],[(9,3406),(17,263),(26,-434),(30,914)],[(3,8009)],[(4,2497),(11,6556)]],[[(3,400),(14,-101),(29,40),(38,840)],[(15,2281),(53,690)],[(23,-164),(51,701)]],[[(81,545)],[(8,7583)]],[[(10,4006),(34,-19),(54,687)]]],[[[(39,830)],[(13,1421),(19,1223)],[(4,-2005),(11,3871),(25,-168),(42,302),(74,583)],[(50,704)]],[[(4,-288),(11,971),(25,1070)],[(23,-2),(51,-53),(55,683)],[(12,2214),(28,967)]],[[(8,4768),(60,196),(66,614)],[(10,6970)]],[[(63,650)]]],[[[(23,1091)],[(8,925),(60,667)],[(10,644),(34,864)]],[[(79,571)],[(56,678)]],[[(59,668)]]],[[[(77,580)],[(80,546)]],[[(82,537)]]],[[[(72,594)]]]]
private theorem ok2s_3 : (sp4Sorted bH3 && sp4Sorted bG3) = true := by decide
private theorem ok2_3_0 : h2cSlice bP3 33 200 32 8 bH3 bG3 0 7 = true := by decide
private theorem ok2_3_1 : h2cSlice bP3 33 200 32 8 bH3 bG3 7 7 = true := by decide
private theorem ok2_3_2 : h2cSlice bP3 33 200 32 8 bH3 bG3 14 7 = true := by decide
private theorem ok2_3_3 : h2cSlice bP3 33 200 32 8 bH3 bG3 21 7 = true := by decide
private def bP4 : List Nat := [1,2,3,5,10,11]
private def bH4 : L2M := [[[[(1,20),(40,6),(43,5),(66,4),(68,48)],[(21,183)],[],[],[(18,204)],[]],[[(4,83),(5,-10),(10,40),(31,22),(32,145)],[(1,125),(40,137)],[(21,183)],[],[(6,215)],[(18,139)]],[[(0,131),(39,-26),(44,121)],[(4,126),(5,81),(10,209)],[(1,131),(40,-26),(43,121)],[(45,101)],[(7,58),(23,169)],[(6,58),(24,169)]],[[],[(25,103),(53,91)],[],[(1,67),(43,-4),(63,61)],[(36,138)],[]],[[(2,95),(19,-10),(42,125)],[(9,8),(15,204)],[],[],[(1,103),(40,-79),(43,-20),(55,79)],[(21,153),(79,17)]],[[(3,95),(20,-10),(41,125)],[(2,272)],[(9,211)],[(37,138)],[(4,263)],[(1,103),(40,-79),(43,-20),(55,-52),(63,4),(66,59)]]],[[[(0,154),(39,133),(44,25),(67,9)],[(4,4),(10,26),(31,-33),(32,-29)],[(1,154),(40,133),(43,25),(68,9)],[(45,71),(58,72)],[(7,122),(23,-67),(72,31)],[(6,122),(24,-67),(73,31)]],[[(22,183)],[(0,125),(39,137)],[(4,25),(5,80),(10,40),(31,147)],[],[(17,139)],[(7,215)]],[[(26,103),(54,91)],[],[(25,103),(53,58),(59,71)],[(4,69),(5,44),(10,12),(31,12),(32,11),(57,76)],[(33,138)],[(36,98),(47,98)]],[[(3,272)],[(2,60),(19,26),(29,150)],[(9,8),(15,124),(28,162)],[(37,98),(48,98)],[(4,87),(5,56),(10,-49),(31,-14),(32,-12),(46,100)],[(1,279)]],[[(8,8),(14,204)],[(3,60),(20,26),(30,150)],[(2,184),(19,201)],[(34,138)],[(0,279)],[(4,87),(5,56),(10,-49),(31,-14),(32,-12),(46,-89),(57,3),(69,46)]]],[[[],[(22,183)],[(0,20),(39,6),(44,5),(65,4),(67,48)],[],[],[(17,204)]],[[],[(26,103),(54,58),(60,71)],[],[(0,67),(44,-4),(64,61)],[],[(33,98),(50,98)]],[[(8,211)],[(3,184),(20,201)],[(2,57),(19,77),(42,125)],[(34,98),(51,98)],[(0,103),(39,-79),(44,-20),(56,79)],[(4,109),(5,240)]],[[],[(8,8),(14,124),(27,162)],[(3,57),(20,77),(41,125)],[],[(22,153),(80,17)],[(0,103),(39,-79),(44,-20),(56,-52),(64,4),(65,59)]]],[[[],[],[],[],[],[]],[[(38,138)],[(35,138)],[],[(2,72),(19,32),(29,6),(42,17),(62,67)],[],[(25,165)]],[[],[(38,98),(49,98)],[(35,98),(52,98)],[(3,72),(20,32),(30,6),(41,17),(61,67)],[(26,165)],[]]],[[[(13,-16),(16,204)],[(11,142),(77,17)],[],[],[(2,6),(19,3)],[(9,-53),(15,156),(28,77),(70,31)]],[[(12,206)],[(13,120),(16,129),(76,29)],[(11,206)],[],[(3,94),(20,41),(30,-101),(41,-79),(74,31)],[(2,94),(19,41),(29,-101),(42,-79),(75,31)]]],[[[],[(12,142),(78,17)],[(13,205)],[],[(8,-53),(14,156),(27,77),(71,31)],[(3,6),(20,3)]]]]
private def bG4 : L2M := [[[[(51,532)],[(49,648)],[(28,5727)],[(12,8345)],[(47,1155)],[(27,6593)]],[[(28,1117),(55,191)],[(37,2514)],[(5,11668)],[(27,4410),(46,1265)],[(20,6971)]],[[(29,5727)],[(0,12775)],[(20,1869),(31,5527)],[(21,1868),(30,5527)]],[[(14,7995)],[(3,11688)],[(2,12474)]],[[(40,2073)],[(22,6906)]],[[(24,6871)]]],[[[(37,424),(54,516)],[(29,1120),(50,584)],[(0,623),(16,7857)],[(20,3830),(31,-2074),(38,2315)],[(21,3945),(30,-2113),(39,2075)]],[[(53,530)],[(4,11669)],[(21,6956)],[(26,4335),(45,1429)]],[[(19,7691)],[(2,1089),(8,10947)],[(1,1078),(9,10919)]],[[(22,4334),(34,2776)],[(24,3632),(25,3870),(32,3556)]],[[(23,4305),(33,2812)]]],[[[(52,532)],[(13,8345)],[(26,6625)],[(48,893)]],[[(15,7995)],[(1,12483)],[(6,11648)]],[[(24,-450),(25,6849)],[(23,6884)]],[[(41,2029)]]],[[[(42,1769)],[(17,7813)],[(18,7813)]],[[(10,8441)],[(7,11258)]],[[(11,8441)]]],[[[(43,1756)],[(35,2736)]],[[(36,2736)]]],[[[(44,1756)]]]]
private theorem ok2s_4 : (sp4Sorted bH4 && sp4Sorted bG4) = true := by decide
private theorem ok2_4_0 : h2cSlice bP4 7 40 16 32 bH4 bG4 0 7 = true := by decide
private theorem ok2_4_1 : h2cSlice bP4 7 40 16 32 bH4 bG4 7 7 = true := by decide
private theorem ok2_4_2 : h2cSlice bP4 7 40 16 32 bH4 bG4 14 7 = true := by decide
private def bP5 : List Nat := [0,3,4,5,6,10]
private def bH5 : L2M := [[[[(3,61),(42,44),(45,61),(56,-22),(61,-34)],[(48,3)],[(27,397)],[(49,-268),(78,36)],[(13,428)],[]],[[(1,300),(44,324)],[(3,280),(42,-17),(45,322)],[(2,263),(6,468)],[(9,123),(32,384)],[(10,114),(43,331)],[(53,274)]],[[(2,235),(6,18),(11,-115),(52,30),(57,124),(64,163)],[(27,397)],[(3,253),(42,-168),(45,-80),(56,-198),(61,41),(71,57)],[(13,295),(20,-94),(21,189)],[(9,444)],[]],[[(4,189),(23,125),(31,-168),(47,-73),(51,181),(55,-203),(77,23)],[(15,427)],[(0,581)],[(3,189),(42,308),(45,-29),(56,3),(61,-35)],[(2,567)],[(49,-268),(78,36)]],[[(0,236),(22,-51),(46,57),(60,34),(62,163),(67,-53),(72,-3),(79,36)],[],[(15,41),(19,413)],[(27,309),(30,184),(81,28)],[(3,187),(42,-75),(56,253)],[]],[[(17,178),(54,138),(63,179)],[(16,22),(29,33),(40,340)],[(5,133),(7,10),(25,179),(39,349)],[(4,240),(23,401)],[(8,-8),(12,108),(14,-55),(33,377)],[(3,219),(42,88),(45,89),(56,5),(61,213)]]],[[[],[(1,46),(44,67),(58,39),(65,-31),(68,-16),(76,39)],[(35,368)],[(26,399)],[],[]],[[(35,368)],[(2,51),(6,129),(11,165),(52,123),(57,245)],[(1,255),(44,-125),(58,235),(65,6),(68,3),(76,-8)],[(10,435)],[(26,287)],[]],[[(18,121),(37,-234),(84,19)],[(4,126),(23,53),(31,137),(47,42),(51,286)],[(8,284),(12,-210),(14,42),(33,100),(66,124)],[(1,207),(44,-46),(58,-192),(65,-84),(68,78)],[(35,319),(87,17)],[(9,-51),(32,63),(34,376)]],[[(8,-6),(12,9),(14,427)],[(0,126),(22,149),(46,152),(60,-96),(62,190)],[(4,324),(23,112),(31,384)],[(2,225),(6,158),(11,431)],[(1,180),(44,45),(58,-150),(65,141)],[(13,20),(20,410)]],[[],[(17,206),(54,138),(63,96),(88,6)],[(28,176),(41,337)],[(18,417)],[],[(1,218),(44,16),(58,-70),(65,138),(68,-11),(76,-10)]]],[[[(1,324),(44,-48),(58,243)],[(3,321),(42,-163),(45,-4),(56,-202),(61,34),(71,57)],[(2,-5),(6,63),(11,-10),(52,-30),(57,-72),(64,-32)],[(9,245),(32,-174),(34,88),(75,41)],[(10,246),(43,-163),(83,21)],[(53,-124)]],[[(8,451)],[(0,374),(22,402)],[(4,144),(23,35),(31,51),(47,315)],[(2,229),(6,-62),(11,106),(52,-100),(57,-4),(64,-105),(69,66)],[(1,577)],[(13,-45),(20,27),(21,403)]],[[(4,545)],[(15,-30),(19,301),(59,231)],[(0,89),(22,104),(46,169),(60,220)],[(3,555)],[(2,157),(6,-54),(11,163),(52,104),(57,-74),(64,102),(69,-18),(73,45)],[(49,295)]],[[(28,395)],[(5,53),(7,-88),(25,400)],[(17,251),(54,269)],[(8,17),(12,430)],[(18,95),(37,356)],[(2,231),(6,37),(11,48),(52,281)]]],[[[(17,383),(54,137),(63,51)],[(16,425)],[(5,-141),(7,319),(25,76),(39,64),(70,58)],[(4,-10),(23,21),(31,35),(51,-55),(55,-13),(77,-5)],[(8,327),(12,-158),(14,-102),(33,109),(66,45),(74,41)],[(3,244),(42,333)]],[[(5,-9),(7,454)],[(24,400)],[(16,255),(29,277),(40,-73)],[(0,229),(22,58),(46,-147),(60,-86),(62,-81),(67,86)],[(4,215),(23,-17),(31,109),(47,-206),(51,-105),(55,107),(77,36)],[(27,-73),(30,386)]],[[(50,291)],[(38,353)],[(36,273),(85,18)],[(17,328),(54,105),(63,19)],[(28,275),(41,92),(86,18)],[(4,103),(23,169),(31,-11),(47,70),(51,100),(55,268)]]],[[[(16,-46),(29,388)],[],[(24,279),(82,21)],[(15,-145),(19,318),(59,75),(80,28)],[(0,48),(22,35),(46,-20),(60,-10),(62,4),(67,-56),(72,51)],[(48,302)]],[[(36,364)],[],[(38,255),(89,6)],[(5,479)],[(17,423)],[(0,234),(22,28),(46,317)]]],[[[],[],[],[(50,291)],[],[(17,101),(54,24),(63,-16),(88,4)]]]]
private def bG5 : L2M := [[[[(44,269)],[(22,998)],[(47,254)],[(32,-104),(49,243)],[(51,231)],[(2,22),(4,3290)]],[[(21,1365)],[(35,436)],[(1,494),(17,2642)],[(11,3040)],[(10,3146)]],[[(22,176),(52,223)],[(11,1188),(16,2214),(28,674)],[(32,487)],[(8,1384),(18,2419)]],[[(2,15),(4,648),(27,-16),(55,148)],[(15,2260),(23,896)],[(7,3231)]],[[(37,372)],[(9,3159)]],[[(13,2957)]]],[[[(43,287)],[(42,309)],[(40,325)],[(3,3336)],[(0,3613)]],[[(21,279),(53,207)],[(3,1680),(39,327)],[(1,3570)],[(14,2817)]],[[(10,673),(12,1102),(34,437)],[(8,3223)],[(38,354)]],[[(2,3448)],[(6,3245)]],[[(5,3253)]]],[[[(35,34),(48,244)],[(1,1314),(17,-1302),(30,532)],[(11,-62),(16,2689)],[(10,440),(12,3038)]],[[(8,1596),(18,460),(24,776)],[(2,1556),(4,-74),(27,733)],[(6,1176),(33,456)]],[[(15,2729)],[(7,-559),(26,739)]],[[(19,2303)]]],[[[(7,634),(26,3),(50,238)],[(9,589),(25,775)],[(13,576),(41,320)]],[[(29,618)],[(31,526)]],[[(45,265)]]],[[[(36,389)],[(54,197)]],[[(20,1620)]]],[[[(46,265)]]]]
private theorem ok2s_5 : (sp4Sorted bH5 && sp4Sorted bG5) = true := by decide
private theorem ok2_5_0 : h2cSlice bP5 7 40 32 8 bH5 bG5 0 7 = true := by decide
private theorem ok2_5_1 : h2cSlice bP5 7 40 32 8 bH5 bG5 7 7 = true := by decide
private theorem ok2_5_2 : h2cSlice bP5 7 40 32 8 bH5 bG5 14 7 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,5,6,8,9,11,13,15,16,20]
private def cB0 : List Nat := [0,0,0,0,0,0,0,175,0,145,175,165]
private def cA0 : List Nat := [0,0,0,0,0,0,0,4,0,4,4,4]
private def cWK0 : List Nat := [40000,40000,40000,40000,40000,40000,40000,43500,40000,42900,43500,43300]
private def cBK0 : List Nat := [20000,20000,20000,20000,20000,20000,20000,15000,20000,15000,15000,15000]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,5,6,8,10,7,11,2],[0,11,0,1,1,6,2,4,5,7,9,8,7,3],[1,0,11,0,1,5,6,3,4,11,8,9,8,4],[1,1,0,11,0,4,5,2,3,10,7,10,9,5],[0,1,1,0,11,3,4,6,2,9,11,11,10,6],[2,6,5,4,3,11,0,1,0,3,5,7,8,7],[3,2,6,5,4,0,11,1,1,2,4,11,7,8],[5,4,3,2,6,1,1,11,0,5,2,9,10,10],[6,5,4,3,2,0,1,0,11,4,6,8,9,11],[8,7,11,10,9,3,2,5,4,11,1,6,2,11],[10,9,8,7,11,5,4,2,6,1,11,4,5,9],[7,8,9,10,11,7,11,9,8,6,4,11,0,2],[11,7,8,9,10,8,7,10,9,2,5,0,11,6],[2,3,4,5,6,7,8,10,11,11,9,2,6,11]]
private def cU0 : LU1 := [[(4,11,12,20000),(4,11,12,20000),(2,9,10,20000),(3,9,10,20000),(3,9,10,20000),(2,9,10,20000),(2,9,10,20000),(2,9,10,20000)],[(3,9,10,20000),(4,9,10,20000),(3,9,10,20000),(4,9,10,20000),(4,5,13,20000),(5,9,13,20000),(5,9,13,20000),(4,5,13,20000),(5,8,10,20000),(5,8,10,20000),(4,5,13,20000),(5,8,10,20000),(5,8,10,20000),(4,5,13,20000)],[(4,9,10,20000),(4,9,10,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000)],[(4,11,12,20000),(4,11,12,20000),(5,10,11,20000),(5,10,11,20000)],[(5,5,9,20000),(5,5,9,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(272820,[10023,7459,11048,9550,9199,11483,9212,11246,10998,9259,9167,8600,9576,7478,10311,7277,11308,10962,12477,8789,8944,11513,10151,12102,10097,8408,6599,9584]),(290139,[9433,16939,15500,4057,12607,7288,7412,9810,5978,13117,11716,6090,10653,8753,13768,8732,15124,13355,10026,9346,7620,7881,8470,8751,10543,10819,12361,13990]),(268951,[10174,8248,12489,13906,6249,5324,5286,10337,6271,11950,13656,10553,3537,12369,4556,10934,10524,10798,10764,15075,6989,14803,8098,7880,11054,10523,10288,6316]),(261422,[9194,6998,11913,12318,5949,4623,4638,9256,8121,13216,12876,13054,4218,11770,5223,9062,8753,10456,12651,15951,7033,11977,6800,7496,11323,8240,11455,6858]),(283394,[7564,15557,14499,2763,11681,9765,7595,10635,5391,13818,11783,2493,8440,10349,13240,9531,12875,9811,8603,12780,10764,7065,9727,9268,12721,9603,9440,15633]),(246910,[9491,4459,4396,8234,12559,11295,6933,6638,8217,15593,4824,12678,5330,10711,13483,10352,13945,8349,8103,4980,9569,5984,11659,5722,7425,9963,9476,6542]),(266516,[13448,11438,5049,5721,5808,10840,6512,11129,9173,5566,14310,12954,12070,14417,11879,10378,7956,10358,6103,7746,12332,12988,8804,7164,9752,3574,6410,12637]),(272645,[9632,12583,11518,13072,11509,8324,12649,9305,11640,8904,4026,7015,15473,15331,6984,11108,9434,10170,13054,10211,7830,8450,9220,2306,10761,10272,3692,8172]),(292562,[14573,5300,7876,8188,8382,13631,10139,7906,5319,7479,10156,7537,16186,9558,9092,14976,10202,8597,15699,11408,8319,9637,10237,11798,9984,13041,16931,10411]),(287946,[9644,8128,13179,9393,8174,9723,17061,14385,5500,13773,5093,16065,11632,12522,8379,5478,5997,10004,5414,10857,9048,10938,13044,12943,7525,9520,11379,13148]),(275034,[8410,12608,8105,13599,8294,10837,15352,11515,8126,8155,9449,9256,7724,1494,9338,17263,11843,15078,6608,11707,14180,6020,6827,10423,10303,5254,9475,7791]),(281781,[7229,12573,7807,15181,14167,12728,13222,7021,11136,13390,17861,6293,11389,9298,8796,10272,8366,4045,6838,8750,4999,12583,11445,12782,8824,5973,9658,9155]),(268996,[12649,9902,9761,6153,11770,12257,8874,4857,18822,7023,7421,9193,5998,7618,2531,8409,7964,10487,5715,11727,10247,10035,9188,10122,10554,11807,13125,14787]),(266457,[11967,4014,8962,12586,13515,13958,7234,8945,8443,13701,5684,12926,4105,9680,15270,10820,13200,5416,8712,6068,11225,7499,10860,3367,5910,10185,11158,11047])]
private def n0_1 : LNR := [(264349,[9447,6484,11202,9336,8927,9120,9162,10131,10134,8390,9978,8020,10558,7196,10568,5950,10033,10987,12019,9566,10610,11337,10874,9373,9848,8522,7555,9022]),(271159,[6895,16023,13427,3725,12542,7805,6961,11028,3510,14041,10252,6176,8401,6177,12865,9262,10350,10514,10912,9137,9087,7570,7571,8366,10007,10811,11027,16717]),(258949,[8402,9309,10307,12307,6614,7842,4575,8388,5331,13513,11143,11452,3443,12724,3844,10498,9345,9727,11933,16190,7117,14489,6114,11033,9887,8325,9639,5458]),(261401,[10796,7653,11312,12104,4023,4758,6038,10202,8622,14057,10893,13006,2950,12551,5247,10805,9202,11084,12280,12295,2549,11809,6585,9860,13766,8309,11022,7623]),(301505,[13947,4890,5413,10412,9603,14746,9520,7905,5622,9215,11229,7278,17128,8752,7652,13808,10397,11003,12807,9591,9386,12958,9522,10544,14385,15184,16023,12585]),(254702,[7766,6014,9076,10540,9558,14435,6005,5972,8626,15814,4511,12760,7185,9721,10964,9996,14247,6903,7161,3097,13355,6459,11775,7248,8553,9428,10444,7089]),(261752,[7388,9727,11557,12519,11859,11480,3134,12979,10557,3720,9558,12047,10284,10339,13756,7867,3747,8350,6767,10469,8266,4341,6576,12001,10037,15404,10379,6644]),(275784,[8696,13230,11676,12563,8469,8819,13025,10462,13450,9879,5182,6555,15586,14433,7476,12727,9739,8454,10825,10074,9049,11093,7659,909,9899,12685,3856,9314]),(279363,[7050,9075,9940,12707,14911,11514,13906,6257,13504,14869,17666,8318,12661,8716,11214,10136,6829,5565,9365,8923,3300,9970,9872,11927,6663,6068,9668,8769]),(306830,[8543,11375,7074,12236,11618,2328,11352,9237,14433,10834,8684,8809,6884,14477,14350,11053,8586,10934,14950,8387,17562,11555,10788,14980,9941,11467,12211,12182]),(290900,[9466,8168,11514,10726,9101,7697,15006,12356,5660,10100,5704,16335,12358,12300,9283,6428,12519,11584,3239,13860,6664,9945,15690,14396,7949,10217,8276,14359]),(279275,[7120,11437,10909,15003,12140,11314,12627,6684,12323,13194,17028,6861,11719,8722,10584,10820,6463,5703,7992,6305,3581,11730,13143,11889,9038,4203,10584,10159]),(280587,[14125,12400,7423,3784,5653,13721,8177,9045,11284,6859,15905,15570,13142,15427,11495,9676,10443,9640,8104,8338,14395,11612,5785,9312,8871,2831,7272,10298])]
private def n0_2 : LNR := [(268247,[10446,8800,9869,8924,9848,9803,10711,10729,10511,9637,10436,9318,9731,6738,9440,5981,10539,11452,12113,7330,8927,11445,10132,10730,10406,9549,6745,7957]),(277279,[7089,15586,14752,3176,11855,8141,8134,9906,5510,13308,12143,4208,8520,8641,12374,9294,13097,10683,9716,9693,9112,6901,7721,9453,11495,10681,10430,15660]),(267344,[10533,11138,10526,13191,7183,6008,4434,11162,6687,12565,11658,10120,3965,13671,3367,9538,11781,11272,10877,15328,6069,14549,8453,8846,9876,8295,12063,4189]),(275449,[8319,12949,10981,13312,8493,10269,9608,9662,12449,11793,1784,9137,15849,12881,7676,12666,7072,8080,13673,10517,8397,9952,8631,5138,11899,10261,1996,12005]),(295066,[13384,7139,8029,7847,10926,12133,9612,6502,5946,7552,11168,10783,17271,9741,5935,14149,12257,9801,15536,8622,7361,9708,10152,12510,12332,12532,15996,10142]),(254571,[12428,13098,3069,5379,5067,9684,7905,9112,8390,5370,13466,13400,11868,13199,11707,10714,10976,9964,5523,7380,9909,11952,5886,7853,7537,5262,5992,12481]),(259205,[6291,7561,10815,11797,12378,9524,3167,12869,9027,4922,9418,10142,11764,10531,12473,7624,4165,8643,4839,9041,10854,7261,6102,13162,13895,15102,10056,5782]),(276172,[12178,8835,10867,6620,11917,11436,9909,5722,19646,6390,7679,9427,5312,7936,5262,9599,7445,13895,5381,12480,8053,9990,11616,8544,11571,11365,12814,14283]),(294153,[10712,7557,12560,8703,7167,10349,17601,16540,5782,12996,7119,16211,9871,14028,8581,6545,7054,9242,5938,10534,8510,9211,13916,13962,8142,10923,10534,13865]),(300423,[7374,13665,4139,11436,9695,4504,13431,7822,12963,8963,9696,9491,6986,13982,14724,7674,9423,9583,16071,10049,16471,11833,12033,11826,10378,11911,14016,10284]),(306077,[7985,8738,12908,10203,8907,12597,17214,16288,8675,11518,7282,15561,11618,12499,8935,4543,13103,9810,5064,15073,9999,11169,12030,12359,6400,11868,11862,11869]),(255951,[3813,6279,13153,10827,11956,9165,6029,11627,8863,803,10161,9912,10744,10883,15196,8864,5731,9279,5744,10210,8091,7337,7426,11700,13830,12697,10537,5094])]
private def n0_3 : LNR := [(273685,[10506,8492,9021,9946,9806,11175,10094,12010,10557,9740,10524,9198,9269,6584,10124,6225,10882,11502,12076,8251,9102,12027,9160,10307,10255,10522,6905,9425]),(282135,[10572,15150,16006,4718,11061,7511,6794,8471,6754,15437,10529,4561,9913,8844,13331,5712,12292,10516,9253,11208,10078,5307,8021,10866,13079,9636,10640,15875]),(257541,[5851,10634,11031,10593,12515,8584,5793,13185,9382,2860,9203,10533,12072,10408,11453,8137,6030,9099,5147,6696,8182,6741,8466,11281,15071,13938,12020,2636]),(275864,[9197,13866,11595,14178,9087,11127,12005,8307,12109,9655,4665,7681,14061,14895,7727,11992,9052,10385,12619,9962,7373,8387,7339,2807,9641,12536,2862,10754]),(267931,[10048,5022,6521,12317,11130,12686,5589,10952,8933,15130,6747,10036,5702,11354,12663,11505,15044,5879,5614,5715,11959,8005,14930,4748,11121,9819,9625,9137]),(262423,[13239,11658,5077,4184,4776,10844,7194,9933,9983,4789,13036,13683,11933,14796,13252,9880,8911,10464,8083,8870,9627,11172,8738,8142,9404,1875,7394,11486]),(267613,[9985,11165,8078,14294,6250,7662,15134,12217,9154,8554,9191,9463,8669,1722,8941,16208,10717,14264,7987,10886,14485,3387,6052,9876,8862,5400,10644,8366]),(278275,[7091,8811,12216,14629,13429,12899,12379,7310,13600,14371,14887,6253,12908,9543,11633,9639,6391,5160,8331,8155,4409,11334,10051,12895,5478,3121,12292,9060]),(275627,[10681,10917,8614,13275,8987,10712,13537,12688,9029,10382,8475,9060,8560,2509,8206,16063,9166,12381,8720,13226,15475,2987,8476,12226,11072,3621,8273,8309]),(310063,[11456,13043,6665,12444,13302,2061,12601,6313,13324,9728,9434,11513,7682,13642,14783,9798,10105,10477,15194,9582,16141,11729,11220,15412,9687,12788,10506,9433]),(280254,[6054,14399,9950,13099,10945,11680,11556,9723,12770,8555,3751,9800,14943,14484,6723,10955,11275,10721,15540,11291,7648,8042,8310,2041,8312,10919,5790,10978])]
private def n0_4 : LNR := [(268737,[10868,9652,9815,9518,9760,10203,10808,9903,9182,6902,8196,8624,8818,7423,12752,7623,10921,10902,11373,8901,7471,13124,10373,9120,9937,8804,8610,9154]),(273657,[14396,12019,7846,5346,6879,12966,6912,9710,9896,5183,16058,17412,11668,14141,10817,8640,8860,8668,10711,8441,14072,9846,5624,8784,6778,3255,6780,11949]),(255663,[7437,8220,10878,11574,11533,7333,5824,14241,10702,3523,11006,9261,10842,10917,13344,9081,5894,8453,4043,6970,7913,6061,5515,10596,11733,15916,11964,4889]),(285924,[14215,5784,5589,6927,6591,12812,10540,8647,6273,9900,8801,8132,17723,9583,8368,12370,10107,8751,15705,9935,7448,7612,10533,11966,10822,13532,17304,9954]),(272435,[7624,4728,8268,11801,11130,15171,6783,8708,8879,14734,8097,12272,6656,11055,11939,11306,15538,9987,7565,3943,12643,8231,14155,4053,8798,10270,10993,7108]),(310602,[8676,12156,4751,13432,9864,5274,11882,10942,13906,10772,10284,9327,5968,14267,14358,9374,8044,9314,14757,8323,16696,11993,12460,14777,12664,12917,10722,12702]),(280064,[12210,8952,11326,4151,14502,10440,11212,5371,19428,6564,9907,10439,7028,8780,3643,9709,7625,14218,6026,12035,10066,10985,11412,6822,11371,10478,14747,10617]),(264059,[11157,10775,8362,4971,14415,11800,10596,3748,16994,7262,5825,10339,5850,7118,3203,8698,7302,11251,4908,11250,9839,10667,8814,9280,10875,11992,13642,13126]),(274558,[11621,12923,7585,15236,8672,10149,13167,12713,7747,7470,9090,9702,7759,1743,9769,17078,10000,11923,7910,13804,13281,2859,9264,11071,9964,3583,9598,8877]),(290954,[14432,3629,6389,9103,7799,12317,10562,5713,4058,9994,12323,8633,17153,7344,7931,13875,9259,11160,14621,10798,10206,10874,8795,11199,11393,16853,12467,12074])]
private def n0_5 : LNR := [(278505,[12047,9330,9853,10042,8105,11561,10282,11746,12367,10659,11135,7584,8568,8664,10070,6582,10621,12144,10836,8634,9148,9444,10735,10552,10878,10685,7428,8805]),(293608,[10727,16261,16366,3022,11958,7755,7809,12048,6618,16234,9560,6375,11237,7250,14982,9673,11942,8926,10846,10828,10442,9298,7664,8335,11714,9792,12426,13520]),(261336,[10441,9585,13299,14003,3814,7575,5118,5799,7446,12691,9857,9924,4109,12158,5402,7866,9906,9941,11059,16380,9055,13977,5771,8786,10291,8708,13232,5143]),(300292,[8783,15592,15147,3257,15558,7793,6263,11167,6647,15041,11198,6250,10961,9375,14722,11524,14819,13622,9557,11778,9317,8856,8602,10003,10912,10077,9888,13583]),(270292,[13602,12350,6160,3958,6174,13419,7016,8863,9853,5560,16886,16875,12251,15529,11331,8374,9929,9240,8613,8133,13274,10222,4862,9340,7059,3373,7286,10760]),(275856,[4356,11172,9507,12827,10329,10206,11531,12529,13311,10194,4491,6667,16574,15062,6021,11015,12127,9395,12447,13223,9926,9459,6504,3314,7617,11756,3318,10978]),(280357,[5394,7901,9429,15923,14505,13450,11389,8396,13236,12792,16750,7449,12321,7976,12789,9408,6073,4456,9063,11201,4443,12257,11186,11456,5075,4405,10945,10689]),(289404,[7775,6546,15008,8136,7319,9618,17575,15938,5166,11777,8032,15304,9899,12802,6010,9569,8717,10518,4366,8168,10042,11693,13529,15729,6209,11961,8749,13249]),(273055,[7053,9801,10796,15080,14323,9212,11906,4170,12330,13863,17606,10091,11277,7929,9731,10028,6800,4763,8672,6254,2991,9722,10758,12734,9440,5774,8651,11300])]
private def n0_6 : LNR := [(268119,[10821,8605,10511,8968,9235,10479,10117,11013,10534,8330,9977,8371,9120,7222,10533,6663,11243,11669,12664,7792,8803,11542,10129,10266,8034,9832,7649,7997]),(262370,[7566,9577,10231,11294,4312,7398,5531,10198,7367,13830,10768,11100,2646,11842,6068,13540,9476,10992,12000,14647,5139,14635,6431,9830,8917,9755,11017,6263]),(265133,[8445,9316,13365,11555,5220,7488,5858,8488,7030,12094,11817,12501,3180,12201,4331,10096,9300,9266,12390,14765,7963,14889,6819,9695,11352,8467,11841,5401]),(267398,[8270,7258,9806,12082,9015,11849,6117,8689,9311,13485,8814,12898,6693,10349,9905,10729,15900,6885,7738,2327,13449,6118,17614,3733,9887,9552,11267,7658]),(256741,[4665,8299,12064,7915,10385,8238,5801,13298,11549,4202,11458,12483,11342,9527,13333,10126,4545,6645,7714,8558,8382,4139,7480,12332,13275,15548,9461,3977]),(262960,[11273,9031,8788,3753,12479,11829,9270,6603,18664,8961,7481,8884,5985,7607,3976,9121,5105,12524,6039,11346,10038,9333,9972,7867,8796,12112,12706,13417]),(268532,[9206,10654,8899,12753,14575,9926,14032,5954,11802,14734,16240,7157,12413,9346,10677,8147,4719,5118,6967,8542,4668,10922,11459,11171,7512,4257,10518,6164]),(303475,[11279,9764,12834,10818,7067,8596,16212,14136,8054,11226,6586,16945,11445,12278,10289,6425,12146,11195,4565,13225,6624,10103,15603,13943,7068,11865,10640,12544])]
private def n0_7 : LNR := [(269807,[11310,8760,10784,9099,8738,9743,8681,11980,11195,9589,8541,8302,10161,6493,10798,7509,9876,9747,11810,8259,9873,12744,10417,11271,9336,8899,7265,8627]),(293347,[10182,14443,17311,4050,12300,8091,7669,11113,7099,14741,13893,5631,10094,9799,12515,9315,11297,14074,10739,8697,10193,6405,8564,8130,11147,10292,11658,13905]),(274332,[9548,12982,10120,11649,14863,10247,13243,9931,11087,10569,4212,8619,13590,14431,6026,11875,8875,10456,13554,9559,10083,10320,5541,2405,9071,11727,3244,6505]),(253565,[10423,3847,9072,9402,10589,10620,7005,5127,9730,14360,5079,12503,5973,9436,13049,11019,16915,5422,7144,5015,10365,5556,12674,5779,8815,10696,8947,9003]),(298890,[7752,10837,6291,10715,9844,4004,12369,6957,13926,8843,9773,7601,7249,15717,15478,11086,10349,10402,14400,10232,14728,9519,12445,16471,7912,12791,10218,10981]),(275031,[11127,8496,8841,13495,8167,10484,15796,10041,8484,8855,11354,9343,8353,1934,9566,15358,10001,14986,8222,12746,14313,3508,7265,10515,12128,6711,6945,7997]),(276025,[10820,11331,7638,14608,9469,9416,13026,12079,7317,8855,9327,10751,8128,2254,9234,14290,9382,13944,10410,13134,14782,2757,10102,10221,12087,2584,9598,8481])]
private def n0_8 : LNR := [(264747,[11271,9401,10698,9550,8373,10122,9474,10336,10256,8540,8799,7444,8968,5904,10997,7288,10922,9659,11293,7863,9209,12454,10172,10852,8712,9994,7499,8697]),(265772,[8016,8272,12366,10478,14183,11948,6290,14080,8190,3088,10162,9820,8715,12165,13063,11017,5157,7183,6101,8841,8760,6018,6193,13556,13470,15401,7835,5404]),(301410,[12979,6118,5905,8979,10219,12173,9264,8397,5068,9709,10461,10025,18718,7755,7025,14752,11929,8884,13505,10136,8920,13878,10453,12185,13282,14918,14937,10836]),(293820,[9077,9132,12568,9344,5717,10465,17201,12036,6995,12113,8590,15932,12283,10752,11116,4868,8833,11493,4769,13996,8426,10295,14921,11609,6661,13974,9608,11046]),(300396,[7482,11121,3711,12726,10165,3139,13115,7573,13413,10186,10478,9201,5726,13927,15200,9692,10559,10349,14285,8106,15163,11616,9776,14544,11037,13589,11805,12712]),(259521,[9896,10128,8285,3265,13244,10481,9098,6651,16493,6396,8554,9879,5062,6470,3437,11661,5760,11526,6300,11970,9531,10539,12704,7317,8510,12047,10893,13424])]
private def n0_9 : LNR := [(259847,[8793,8910,10547,7966,8854,9001,9814,8728,9875,7688,7409,9634,9833,6771,9497,8792,10763,7737,11786,8892,9543,12347,10557,11894,10325,7875,7604,8412]),(268106,[9622,8467,10047,13266,3914,6837,5475,8536,7119,13853,12953,10403,2976,13126,6246,9437,11668,11959,10235,17335,4720,14616,6899,9547,13396,9171,10163,6120]),(297283,[16343,7117,8494,10556,9292,11396,8187,8377,5497,7197,10923,8362,17991,9216,6778,11738,10941,10183,15135,9648,8632,9873,12139,11521,10319,14457,17560,9411]),(257710,[9187,3498,10596,13051,9447,13507,6511,4658,8104,11264,7167,10389,5421,11771,12022,9363,15217,6499,8990,6501,12687,4795,14871,4664,6543,10648,10191,10148]),(269280,[10304,10155,8071,6277,12827,11367,7633,7618,16980,7832,7485,8670,6963,6606,4189,10737,5204,12727,2757,11293,11060,14805,11836,7071,10243,10495,14713,13362])]
private def n0_10 : LNR := [(271347,[12664,10224,10749,9988,9161,8942,8551,11264,9929,8678,10538,8684,10081,7232,9285,8414,9466,9571,11284,9820,10860,10760,13273,9447,6710,10353,7508,7911]),(242446,[6461,9148,11911,11654,14048,5635,5800,12078,7148,1552,10119,11534,11457,10161,10471,6282,4360,7653,5227,6568,10082,4556,6679,9189,13725,12581,11346,5021]),(284250,[7364,14245,10752,14578,10470,13089,12033,10201,10738,9808,3985,11396,14343,12453,8188,10608,7113,8395,15105,10806,10075,11345,7515,330,11943,11478,3929,11965]),(295013,[8644,11705,4123,12448,9511,5761,11884,7379,12522,10141,8502,5332,6561,16878,14057,8874,7947,13728,13409,6865,15938,10905,12077,16872,9750,11758,10217,11225])]
private def n0_11 : LNR := [(257103,[9282,8685,9560,8566,7936,8894,10466,11071,9553,8191,9177,8593,9336,6432,8964,8330,11529,8036,10719,6539,10043,12050,8697,10435,7711,9923,7933,10452]),(281850,[9770,15705,14428,3956,11526,7881,6262,10410,5072,15621,10477,3308,10148,8683,14108,8590,12056,11356,7814,9727,10585,7868,8011,8531,13067,9783,10957,16150]),(278879,[11160,3279,10622,9157,13267,12455,8516,10061,10358,14006,8952,12595,5462,11774,12018,12103,15376,6671,9658,5376,13241,7284,15355,4508,10212,9816,10076,5521])]
private def n0_12 : LNR := [(261963,[6436,9392,8657,7701,9725,9475,8037,10851,10285,9057,9307,9023,11136,6593,8570,7658,10647,10229,11966,9224,10980,10937,11561,10705,8449,8682,8254,8426]),(280138,[17405,5929,5978,7451,7637,11056,9641,10107,5938,9578,7842,5913,17773,9756,6182,13028,8532,5957,14394,10174,7165,9487,10987,12396,11359,12742,16459,9272])]
private def n0_13 : LNR := [(271919,[10029,11051,10275,10302,9763,11396,10843,11822,9429,7846,10213,8446,8178,7211,8048,7252,12628,8684,10777,7211,10140,11994,8517,10983,9729,10861,8903,9388])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 8192 28 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWK0 cBK0 cU0 67108864 9823 2701757212 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWK0 cBK0 cU0 67108864 9823 2701757212 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWK0 cBK0 cU0 67108864 9823 2701757212 cN0 5 9 = true := by decide
private def cW0 : List (Nat × Nat × Nat) := [(7,1,2023),(9,3,11098),(10,5,9910),(11,7,14361)]
private def cP1 : List Nat := [0,1,2,4,5,6,7,8,10,11,13,15,16,20]
private def cSh1 : LNN := [[11,0,1,0,2,3,4,5,7,8,10,7,11,2],[0,11,0,1,6,2,3,4,11,7,9,8,7,3],[1,0,11,1,5,6,2,3,10,11,8,9,8,4],[0,1,1,11,3,4,5,6,8,9,11,11,10,6],[2,6,5,3,11,0,1,1,2,3,5,7,8,7],[3,2,6,4,0,11,0,1,6,2,4,11,7,8],[4,3,2,5,1,0,11,0,5,6,3,10,11,9],[5,4,3,6,1,1,0,11,4,5,2,9,10,10],[7,11,10,8,2,6,5,4,11,0,1,2,3,7],[8,7,11,9,3,2,6,5,0,11,1,6,2,11],[10,9,8,11,5,4,3,2,1,1,11,4,5,9],[7,8,9,11,7,11,10,9,2,6,4,11,0,2],[11,7,8,10,8,7,11,10,3,2,5,0,11,6],[2,3,4,6,7,8,9,10,7,11,9,2,6,11]]
private def cU1 : LU1 := [[(2,8,10,20000),(2,8,10,20000),(6,7,8,20000),(6,7,8,20000),(6,7,8,20000),(7,10,12,20000),(7,10,12,20000),(6,7,8,20000),(2,8,10,20000),(2,8,10,20000),(7,10,12,20000),(7,10,12,20000)],[(3,9,10,20000),(3,9,10,20000),(6,10,13,20000),(6,8,12,20000),(6,8,12,20000),(6,10,13,20000),(2,10,11,20000),(2,10,11,20000),(3,9,10,20000),(3,9,10,20000),(6,10,13,20000),(2,10,11,20000),(2,10,11,20000),(6,10,13,20000),(6,8,12,20000),(6,8,12,20000)],[(7,8,12,20000),(7,8,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(4,10,12,20000),(5,10,13,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(5,10,13,20000),(7,8,12,20000),(3,8,12,20000),(3,8,12,20000),(7,8,12,20000)],[(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000),(6,7,9,20000),(6,10,12,20000),(6,10,12,20000),(6,7,9,20000),(6,7,9,20000),(7,12,13,20000),(7,12,13,20000),(6,7,9,20000),(4,8,12,20000),(4,8,12,20000),(7,12,13,20000),(7,12,13,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[],[],[(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(7,11,13,20000),(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(719004,[18314,26575,22074,20740,21681,19808,21808,23681,18149,25348,22067,23465,21656,21555,22148,19612,21334,22690,21444,21415,23558,23994,19696,21958,31849,26831,22922,19327,24999,25405,23724,19177]),(665112,[31038,18267,26155,21778,22429,14332,29097,11987,16278,23242,13309,29229,24071,17810,16474,21484,28116,18388,23645,16733,10893,20987,29700,23676,32446,10304,21057,18112,11652,15963,24009,22451]),(745267,[25155,28239,32655,22436,18813,32763,19609,21649,16979,31441,32499,14969,18402,21759,24888,20855,25898,23064,24064,23058,7505,19923,26264,18979,18486,33141,19582,31790,12349,29004,21074,27975]),(668199,[35399,16230,20629,25776,24970,22174,22924,9786,8747,21468,11432,26242,21803,21296,15366,21597,32184,16601,26030,24492,14499,23152,18190,22152,26469,13304,19421,17448,12559,25226,30468,20165]),(743063,[26796,24087,19739,31225,31434,7053,13702,26553,14650,20235,29502,28478,24767,26992,20667,24652,19701,27913,26438,23965,25097,14439,23370,37203,17084,25715,18622,25644,24370,17454,20505,25011]),(689921,[26923,22281,18173,17956,17141,27639,19889,29704,13527,24203,14356,31198,26477,27021,36779,17241,23804,19317,12573,18707,27295,12296,20042,13019,16775,19265,26407,26759,20690,20425,18085,23954]),(752094,[18492,21446,21456,29243,13036,33653,25274,14722,23601,14258,25192,29429,30309,16296,24473,20120,26051,31865,20587,20396,20589,23464,34052,30360,18334,21054,15963,15362,38281,27499,24411,22826]),(699698,[15724,17804,11678,17515,21590,17265,31203,20577,31102,17503,12393,15805,24685,24744,21843,21022,23795,23322,26365,24601,23118,16661,27873,28767,16452,32740,35554,16720,13725,32520,15303,19729]),(724327,[24349,30345,24535,9216,19976,20278,28309,20204,28107,19166,20320,15541,19269,23480,33403,26371,21086,15440,34863,38129,19457,18153,16161,24147,22056,18309,18703,18953,31862,15029,23691,25419]),(762304,[27039,13355,20986,18331,26567,29814,24562,22141,25544,19641,35234,22298,14519,25227,24313,33112,29963,22882,26983,13918,38410,28807,20143,24367,28869,18855,23205,21090,16673,23569,21258,20629]),(629605,[25599,21034,23420,27002,22125,20261,17934,10725,28420,19388,17827,13627,17634,20263,12954,28603,11263,20145,11346,15450,27668,13379,13769,10601,18266,33743,14162,13021,24380,19418,25451,30727]),(731059,[27439,28727,20187,16179,21852,22854,29399,20865,27414,26303,20711,12361,16743,26166,31869,29906,13145,16389,27539,34234,19293,15293,21075,27389,25117,13830,19083,22778,34277,16879,24859,20904]),(725500,[21260,31038,33554,28009,26348,27364,30576,28020,16509,18022,25029,12672,33208,22160,14111,18261,17782,28850,20468,24432,25136,27942,14098,23140,14342,14772,31748,21536,18191,16973,23734,16215]),(707864,[22650,23542,17388,28241,26065,7577,7604,23208,22560,19767,31399,25625,28654,33030,22872,22856,19593,27763,25298,21738,17155,17214,17638,34110,21234,23664,20957,21815,21330,14386,14110,26821])]
private def n1_1 : LNR := [(735960,[23423,25380,21271,16539,23762,22974,24711,21099,22820,25830,20567,25273,22272,26847,19480,23621,22495,25057,19652,24697,21860,22443,21658,19463,28017,26957,25602,21106,27560,22983,20320,20221]),(665962,[27967,17446,28131,19206,25093,17091,30587,10601,7124,23761,14712,31644,18300,17294,19019,24803,22021,24911,19823,21918,14290,26693,24086,24939,25934,9821,17840,15884,11890,21364,25725,26044]),(776404,[24296,26982,33058,23315,19952,30414,17818,17746,17704,37255,32164,12931,24181,20017,29029,15674,25182,25152,23021,22819,18193,16726,33359,19941,25007,27309,22792,31381,14168,34991,24781,29046]),(693305,[18667,18157,11694,14804,32128,19612,25590,26033,27679,22351,19922,20850,32750,19993,16869,13283,24599,14963,23878,17119,21606,31969,22619,21005,20432,20546,7158,39054,25300,23832,19092,19751]),(709266,[27527,21987,16698,27478,30013,5390,12035,17325,21492,21577,33627,26637,27045,23365,28017,21404,19800,32661,21908,26836,20419,14464,13615,31101,16792,24155,21783,22591,24094,19237,17470,20723]),(629347,[17606,20743,12591,21253,13332,25232,17832,31599,10362,20786,14645,24861,19649,26785,33055,21369,19372,23240,15475,12384,23872,12459,25328,7871,18402,14964,22716,25771,23932,13977,11550,26334]),(732199,[14472,23327,20439,30689,15828,34056,24053,17874,27253,13115,25647,29149,24903,19759,25689,22337,26109,23875,13772,21982,14457,29800,27303,31190,17955,24394,13408,13105,34938,24803,23345,23173]),(681996,[22626,24785,27979,26025,21343,26586,27077,24086,17373,12804,34584,11039,24560,27393,9488,11234,17692,27722,22733,27946,27421,27045,15666,15738,19661,14510,26706,22162,17652,19164,22145,9051]),(722425,[22575,23711,24904,11564,29161,26555,23095,27357,25869,18162,20958,17372,17705,23327,32689,23613,7130,15658,33217,27281,15573,18057,22523,29604,23359,16859,20504,17946,29097,18832,34214,23954]),(718911,[18189,24071,23553,28780,19228,15314,4528,23721,23530,30029,19191,24277,15603,17167,23048,21532,22183,17464,22980,28102,25779,44402,28189,17317,16589,22475,37330,17523,23348,15054,23099,25316]),(761639,[28391,15435,22409,26555,27567,32993,25776,23061,24596,24739,28734,18212,18967,17948,27902,35102,25288,25849,31763,14208,34363,28451,10047,25229,27407,21722,23269,17162,18100,26542,11615,22237]),(705514,[18947,20153,29087,8021,22606,21340,22539,27021,25051,23880,16179,10261,19054,23351,31978,20039,22458,15337,37244,27110,21403,14043,24463,30054,21225,15688,18947,16266,34086,19036,30287,18360]),(674631,[26428,21362,19368,18694,7948,25703,20361,33978,13997,15428,21125,32142,24588,25184,35548,20939,26540,19016,20947,13766,19935,15999,17061,7354,17916,22570,24293,24633,21343,16964,19341,24160])]
private def n1_2 : LNR := [(728199,[21196,23040,20864,24436,26978,20382,23011,21259,23516,26079,19808,25240,17468,25473,23410,19606,21546,25514,22637,26918,24513,20044,21355,17559,27354,25826,21872,22868,22573,24805,23609,17440]),(746299,[25946,26548,28935,25894,19726,29209,19959,18042,19601,23054,23519,6971,20406,25394,27792,22674,27980,26900,21266,19331,12371,18524,31679,21153,21476,27084,20313,37379,18691,34347,17331,26804]),(691615,[19367,15592,16464,17966,15903,12378,38182,22132,26973,19863,20124,17051,26659,18659,20862,21043,20928,20059,20806,25826,20183,22119,21327,28336,15738,31317,36227,15643,17850,35505,12089,18444]),(669722,[20603,13401,16683,20906,26020,21595,22348,29986,27206,23443,18477,21821,27214,15829,13331,23335,17968,16118,22075,22214,19582,29177,26972,19323,20716,20830,6789,37887,27196,17809,9091,13777]),(739072,[19365,24082,25294,25026,29109,7274,13272,25650,20977,20691,29353,31372,27620,30107,21963,26460,20866,30420,29852,20189,14512,20872,13122,31655,16263,27402,22138,25838,23984,16706,18390,29248]),(663629,[15264,26955,17735,22677,12659,22840,21163,28833,10697,19327,19073,33821,24114,22028,33274,21920,19534,17614,20332,12658,28729,11534,26512,7237,22003,15311,26329,19505,20809,19807,15519,27816]),(620348,[24678,20280,22342,23966,20895,23482,13792,12691,27423,17634,15512,12443,20652,20901,10065,28739,12652,19467,11671,13653,27619,11926,13180,14013,20826,32281,14925,14266,22941,19566,25326,30541]),(679603,[13864,32483,26088,22135,25560,25808,24412,19239,17588,13863,25711,9239,31590,23210,18555,7334,23832,29314,17464,24551,29924,25429,17340,22072,18315,12274,25630,25121,16265,15768,26981,12644]),(804431,[30310,21493,25418,24800,31258,29977,26553,23125,28971,24053,28762,22336,21204,16197,29602,34538,36195,20241,36494,12753,39134,27070,13677,23342,29725,18117,24703,19707,21342,22214,15197,25923]),(713861,[21635,18675,26132,21317,18522,16501,7664,24181,26035,26242,16138,19760,13883,16867,25088,26293,21275,22616,24147,20671,24440,40136,31847,20498,14569,21900,34407,20541,27590,17606,30335,16350]),(762607,[28294,13509,18304,16785,25905,39019,20779,24135,31418,20232,35012,25854,20473,19421,24576,38148,28953,25907,21132,23651,31223,21128,19109,25570,30130,18938,25565,20082,11026,20424,18200,19705]),(766034,[16156,18268,15160,31320,12065,36268,30575,18510,22293,24077,23607,31581,23450,25844,20312,16864,26762,27714,22662,26004,22322,26368,27306,32831,18325,26816,14309,15223,34766,19787,28931,29558])]
private def n1_3 : LNR := [(712310,[17624,23385,21203,24929,24490,21942,22404,20665,18936,23133,16516,24104,16959,19984,25039,22275,20883,24971,25980,23370,25874,21617,25374,20632,24410,28096,21388,21200,24375,21531,21437,17584]),(667867,[20237,27403,20595,11671,11435,27320,17958,26132,14654,16853,24329,36632,24945,31149,29862,20401,22192,16800,22971,12909,23006,12030,26270,7888,14335,17256,28638,20503,22269,19863,17889,21472]),(765479,[14985,18592,22857,23192,16485,31528,29820,19071,20901,22612,25726,36315,24230,23072,19370,25335,25012,30343,15571,27322,23433,27598,25982,33175,9737,19951,13741,18992,34272,28099,27342,30818]),(688636,[15695,18558,11713,17277,14992,12244,38051,25832,30710,20307,19390,19368,20578,22828,23695,20519,25525,19155,17714,25916,21074,21111,21048,29887,16761,28990,30892,18942,10906,31401,16579,20978]),(692647,[19898,11695,20867,14279,24650,18055,22314,26070,33322,28489,20467,27855,37592,10744,19020,16363,16915,16124,24669,24334,19636,28629,20373,14687,27223,23550,11591,36179,26289,20269,14516,15983]),(743105,[23354,17690,29058,22228,29727,31226,21572,18797,29162,25073,33498,23581,13561,18902,28292,31707,27077,18075,22497,9154,36638,28153,16244,30188,29129,13911,25000,18387,17448,23856,10839,19081]),(725613,[29017,26895,21103,22571,18775,19120,7390,25901,28575,22966,14669,17472,20097,19571,22617,23689,28173,21418,20369,29196,23767,42376,31612,17594,15663,20046,33952,17259,22662,12787,18249,30062]),(689461,[22943,19234,27692,22724,36355,24823,33490,32108,20606,13269,22485,13635,24613,17599,15282,10001,11960,36275,19857,14809,18088,22863,22381,19221,17328,14009,33837,24872,22570,12136,28181,14215]),(712147,[10755,30553,24967,28724,28274,28523,31781,27005,21733,19759,24354,17544,24159,27144,17327,6594,22567,26010,20072,20060,26022,26294,12761,22735,18477,16831,27306,25954,16708,7565,33412,20177]),(654237,[28154,23628,25174,26365,9241,18711,13502,17894,34228,17338,11249,17547,19443,22430,14381,28991,12119,24948,15920,14297,29488,12334,12314,20397,20374,26510,13394,22903,18452,23368,33488,25655]),(689313,[17962,22562,18591,25708,25779,21037,20425,19834,26703,21591,25735,27182,34986,16203,11810,17948,12443,5338,24857,25812,24996,29023,21576,10627,30199,22552,9812,31224,22541,24779,16124,23354])]
private def n1_4 : LNR := [(722440,[23201,26036,22601,20583,21430,21420,18659,27332,18901,22286,21155,20493,21834,20817,19519,23225,26466,21905,21327,24196,24828,22363,21944,19045,28331,27563,20021,19236,23323,27261,25160,19979]),(667663,[30077,16661,22376,26412,24006,15977,30237,11536,11091,21320,18805,23980,24177,24223,17122,21593,31798,15136,19561,17544,11624,22774,27360,20333,31720,8524,21204,16104,18127,19915,24374,21972]),(749718,[31940,24093,26676,25382,22452,26606,27918,20696,18803,28941,33933,13527,15624,22419,29423,20587,16959,23882,25159,17773,12916,25860,31632,14834,17499,35625,18077,29129,12612,25876,21120,31745]),(746407,[22917,17559,30286,24773,16750,25988,21043,12186,14524,30753,30172,15592,19949,24947,32898,20445,20399,23282,25919,20355,17543,26085,25174,19291,19945,36238,20315,36497,12943,25907,29407,26325]),(761489,[27456,27635,22242,32308,21825,7870,12014,27056,22018,19549,25015,29131,29518,33386,25339,23351,17941,33398,30111,19696,25035,17645,23031,36294,21722,22433,17774,24495,19234,20813,22064,24090]),(674229,[21375,22065,13859,22126,16692,25556,17427,31280,17384,24136,23228,32134,26534,24052,36469,22954,22855,15635,18921,15352,19141,13751,12355,8264,14453,15389,27865,23723,22715,24104,20992,21443]),(682623,[16477,11041,14405,14317,13506,19546,32266,21942,29280,13174,22751,24096,20130,26271,15804,26880,23634,22163,25841,31395,17794,17901,20654,24901,25755,33195,34185,20738,10069,22997,12460,17055]),(736203,[22751,26835,26100,15312,22696,28192,25509,25491,27007,17701,17606,15937,18370,27054,25052,30777,17952,12571,31675,33355,15814,11448,22572,29933,24882,13493,22752,25710,31932,19620,28370,21734]),(754462,[24143,12337,26965,27037,34034,30439,24417,24890,29085,22043,29214,20139,16339,17684,28390,33489,28544,23166,24698,13026,38066,22459,20365,23311,27875,13612,21176,15329,16988,25602,12497,27103]),(731453,[23572,26659,26291,14473,19341,22584,25730,24953,23977,26783,16383,12025,21074,19923,31730,25566,15373,14190,28090,33192,21926,11975,19942,34499,27907,10927,23081,24301,33573,19636,26529,25248])]
private def n1_5 : LNR := [(717990,[20170,26129,22925,17391,24634,20906,22102,24913,19611,20724,22098,24046,20840,23654,22808,22772,22740,24332,19834,21465,20949,26467,19310,19652,29002,28013,20111,18854,24984,24475,23408,18671]),(639672,[27841,13488,20324,20702,21830,18595,25812,11768,10964,31876,19733,25429,26809,18615,13075,23354,27559,18423,21702,18756,7106,22220,20001,19001,26606,11039,24673,10622,15389,18145,27821,20394]),(757311,[22253,28573,36884,28715,24810,31028,23125,20663,20781,33244,28622,16953,16670,25688,25792,20997,24377,21591,24062,18828,8553,17406,30364,19683,18866,33849,20458,31216,12361,27607,19352,23940]),(699805,[21694,19309,13199,18765,30257,21157,24426,28807,26057,28301,22200,18763,34464,10812,15700,17175,21358,14133,30397,18410,22820,28313,24046,18399,19680,20410,8474,33276,24471,27073,18518,18941]),(728412,[21089,24315,24730,27058,26576,3231,11669,23359,20583,21999,31031,28400,25915,25223,21664,21026,24633,31447,28837,19851,22247,11081,22691,33962,21508,25034,22389,23917,25734,14895,18214,24104]),(755711,[13742,23498,16356,37381,14429,36735,27278,22182,25227,21181,23340,34559,20307,20552,21545,11916,28146,27973,23730,26542,20161,25694,23629,31106,17726,25143,11391,15361,31554,19032,29819,28476]),(711420,[20044,27201,27385,24089,28519,26237,30109,26941,17466,10904,25363,9546,29872,19329,16269,10679,16064,30801,18948,20233,27980,27246,20168,20645,19410,15960,30443,25921,18740,15189,28734,24985]),(696895,[19035,24618,21049,9019,20979,23947,28560,17197,23256,23740,26332,13360,13752,25907,29953,25050,16567,7821,28105,27618,20740,16294,19919,30029,23669,17310,23806,23794,34119,11375,27094,22881]),(763089,[29151,13328,23260,24137,25621,35184,21707,18043,26208,23717,24082,20141,18459,20851,27530,29669,25914,26347,29398,14088,36424,28581,19293,26852,33360,20880,25640,19939,17506,21408,12209,24162])]
private def n1_6 : LNR := [(718626,[18504,23411,23943,28387,27181,24099,21141,24977,21422,23186,18809,24735,19177,24779,23960,23400,20800,20799,19905,25044,20284,21074,22678,21513,25851,25373,19712,19354,20788,24827,23702,15811]),(696456,[35953,25561,24101,20394,26830,13814,28517,8672,18459,22454,14828,27307,25854,26949,24058,17922,38453,16818,23848,27245,17961,25909,25031,19544,25023,11277,16413,11449,13215,14415,24334,23848]),(718799,[13988,13487,20706,20125,14652,15148,32114,23357,30400,19601,15422,17210,31295,25691,21247,20925,23858,21954,21015,28330,22836,16673,29086,26908,23956,29004,38373,18375,13453,30250,15092,24268]),(701604,[20143,16891,13157,15854,24112,22343,23204,23602,32691,25218,22482,27274,33745,13692,15973,20014,19159,17220,24648,28474,19556,28376,21754,17887,26442,22306,9206,39394,22921,21080,18196,14590]),(652325,[25854,26945,20209,18200,6249,27237,13905,30439,14881,14231,12871,32246,24529,26881,36848,16450,16702,19344,22835,12294,26336,19884,12576,14772,19456,17537,20110,26131,14874,22345,17365,21789]),(639936,[24309,23101,29887,18703,16574,21099,14834,13067,30578,18739,18161,17469,21551,20230,7772,30308,17546,17307,10508,16471,28452,10888,14169,15535,19327,31103,17150,17470,23938,19758,28110,25822]),(715411,[21226,24591,28595,27236,30913,24577,32246,26836,24500,16356,24718,21442,19825,21664,10482,8479,16146,31984,22466,19706,26957,25750,18820,14625,16524,10341,35525,26390,22377,18285,28937,16892]),(722160,[23695,20051,21691,24893,18643,17314,6337,27995,20146,25028,19004,17885,12899,11002,20858,27666,26628,19226,23608,31945,26434,38803,29910,17455,16126,22995,35412,19556,29188,19683,26155,23929])]
private def n1_7 : LNR := [(736016,[25481,24281,18352,22833,19367,19855,27064,25279,19507,25490,23861,21997,20130,26590,16395,23298,22854,24874,20213,23291,23206,23551,23442,20056,27382,23846,21862,23579,27165,25610,23327,21978]),(764612,[22097,16829,19002,24167,17142,41577,23812,18005,27518,15101,22683,35397,29872,17999,21401,26316,25874,35316,18625,25255,18789,21766,29581,29848,20003,25039,18663,19880,30658,17496,25034,23867]),(666131,[13617,11518,17031,23278,13286,12332,33555,26688,27042,16522,19404,20404,17694,20428,23163,18003,23491,17249,19579,28981,19954,20644,19386,29190,15479,27538,30530,18065,10261,33358,16164,22297]),(731946,[28842,26074,21009,29960,26508,9506,11372,23837,16315,20404,34715,22045,39617,24542,24156,26514,18476,29437,22139,27431,22028,12923,18421,33294,17894,18850,20776,19858,23112,22458,16773,22660]),(727175,[21357,23551,23916,27229,23911,19239,7640,28306,24528,24318,19226,23818,12751,12322,20394,28912,28009,20446,21130,31380,21209,35634,24201,13220,15688,19462,37151,23538,25338,19922,26836,22593]),(631539,[20456,24511,23225,22872,24724,24168,15477,8901,25129,16544,19444,16561,19836,22161,7205,24800,10709,17558,15833,18934,31753,15462,14531,12976,16812,31892,11263,15655,22024,22091,25554,32478]),(642970,[26927,22429,28853,22796,16039,20758,14835,15962,34065,21932,12361,19208,15464,21835,8163,28634,16125,20372,14468,12919,28804,12959,14263,22497,16000,24904,13779,19901,18552,23100,32574,21492])]
private def n1_8 : LNR := [(711897,[22936,25297,20958,21088,21174,22294,21960,28976,20885,22007,21735,24078,18519,23837,18773,24816,24221,18196,19036,20959,16873,22950,20782,25005,25821,25841,22750,20602,24100,24582,24355,16491]),(673948,[27414,15565,24586,21621,26470,10974,32557,12978,13329,26164,17770,24971,20025,19980,17880,26862,27068,25837,20694,16724,11224,23984,23324,14834,30205,9820,19184,16826,17780,20799,27644,28855]),(718954,[21574,23452,34933,21832,21736,30003,16908,14213,16083,33045,28012,15283,17607,15265,28518,22760,27915,26690,23484,24653,10075,12888,23446,18609,17853,30975,21650,30498,14544,28952,24118,21380]),(725423,[28497,23420,16495,32317,27189,4711,13805,25070,17626,24900,36447,27724,23860,19990,22339,19465,21835,24894,27261,22250,25970,8719,21806,33556,15363,22536,23195,24874,23664,20189,23114,22342]),(675368,[21706,28205,19644,15714,14608,26480,20470,27819,9974,16686,17025,33002,26692,30556,32940,21245,21957,17452,19948,12584,27312,13351,29272,8942,17334,17743,25940,24955,22001,17634,13066,23111]),(724812,[26312,21821,19339,8236,30034,23988,28081,25106,24113,22151,20269,15520,15875,25765,33765,25283,10949,14342,30825,32584,22936,16576,20057,27423,19936,13718,20837,20393,30672,18877,31954,27075])]
private def n1_9 : LNR := [(716802,[22266,26050,21488,19978,22664,22684,20722,25871,21115,26480,22825,23815,22471,24307,19432,21484,20405,22012,14994,22813,22381,22429,22826,23296,28857,25701,21730,15975,23143,25395,22309,18884]),(765249,[23759,23229,32353,20762,19708,33067,18130,14977,21122,34542,25932,13492,22271,24786,26097,11325,25309,29178,26955,22716,13491,17911,32699,17187,24713,27987,26716,33816,17705,33962,19833,29519]),(665648,[17494,18112,18642,17140,32827,20463,20279,24471,29522,22713,18791,25462,27939,17134,13669,13555,21277,8356,26474,16165,19709,26323,25330,19153,24484,20481,12158,32378,24406,21428,9740,19573]),(745775,[27506,23246,16224,31648,27552,7119,14407,23344,20382,22683,35022,26956,27306,30684,21143,24233,18499,32371,30241,22610,17526,16567,18926,31483,20178,28221,22434,25365,26037,14530,18778,22554]),(699388,[17060,22026,36513,24879,31582,24064,30558,24137,15193,18466,22952,13023,30295,22619,17944,15676,17678,28578,15680,21871,27292,25164,14134,17018,15945,20347,29816,25788,23606,12382,26045,11057])]
private def n1_10 : LNR := [(722779,[22913,22057,22949,23051,19877,20963,22868,25683,21892,20557,25041,20085,21611,25286,19603,23606,26007,15646,16409,18554,23243,22897,23959,26075,22706,22087,22912,26946,22792,25082,28052,21370]),(744980,[15099,16612,22261,23893,17072,28328,32788,14126,19132,24608,23631,39109,19242,20579,18586,23317,20751,30234,18451,26579,25123,29148,26726,29756,11007,16223,13968,20234,33228,26879,25613,32677]),(698742,[14067,22643,12055,18059,18599,12552,36351,18897,30792,18942,15347,19897,26670,20993,25991,22807,23022,20688,23192,25163,22799,22303,26416,29289,16362,34403,31565,14729,6816,35416,13958,17959]),(691223,[13626,26890,20102,28059,19951,18776,11523,31794,25244,27627,15950,15988,8858,21935,18887,32762,25238,24119,21763,29770,21207,34398,32999,13195,14802,14921,22304,22147,23922,15840,15810,20816])]
private def n1_11 : LNR := [(716743,[20215,22797,19323,18169,23569,21696,19218,26417,17945,23792,20328,21046,19547,25129,21099,19441,24182,24530,18630,23909,25441,22378,22013,23909,29488,24046,20522,20464,23480,27908,24222,21890]),(661709,[35773,17798,18840,26846,22140,17480,26830,7429,14182,20027,15569,22519,23532,21257,19487,20029,32379,19907,20022,23221,14963,22228,27595,17267,32729,13048,18674,15535,16480,13918,26559,17446]),(747926,[28804,27016,22571,26860,31522,5941,11641,24550,22930,24120,28355,28945,30905,28924,24259,20425,27279,30956,29671,23479,21969,15266,20103,30734,16100,23186,19070,18821,21428,16743,18122,27231])]
private def n1_12 : LNR := [(697965,[19656,23942,21585,20496,22405,23340,19057,22702,20685,21914,21096,24309,20906,21227,24168,19028,19042,25147,18008,22416,17304,23747,16795,23883,29019,20102,22629,18575,24684,27233,19746,23119]),(708845,[23107,17357,19681,17245,24879,19423,21535,22563,33556,24498,23972,25568,37942,11649,17175,14671,19748,13236,21963,21403,19482,28652,25927,18242,24927,22181,12102,38656,26948,23987,16146,20424])]
private def n1_13 : LNR := [(719039,[18574,30503,20126,16510,24505,21534,20877,21045,21258,19758,23471,24082,19102,22667,22566,20828,25783,24128,18883,20036,23850,23755,21639,22991,27296,23593,22220,22888,24404,26101,24046,20020])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 16384 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 268435456 22201 15772300832 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 268435456 22201 15772300832 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 268435456 22201 15772300832 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,5,6,8,9,10,11,12,15,16,20]
private def cB2 : List Nat := [0,0,0,0,0,0,0,0,0,175,175,0]
private def cA2 : List Nat := [0,0,0,0,0,0,0,0,0,4,4,0]
private def cWK2 : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,43500,43500,40000]
private def cBK2 : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,15000,15000,20000]
private def cSh2 : LNN := [[11,0,1,1,2,3,5,6,7,8,9,7,11,2],[0,11,0,1,6,2,4,5,11,7,8,8,7,3],[1,0,11,0,5,6,3,4,10,11,7,9,8,4],[1,1,0,11,4,5,2,3,9,10,11,10,9,5],[2,6,5,4,11,0,1,0,2,3,4,7,8,7],[3,2,6,5,0,11,1,1,6,2,3,11,7,8],[5,4,3,2,1,1,11,0,4,5,6,9,10,10],[6,5,4,3,0,1,0,11,3,4,5,8,9,11],[7,11,10,9,2,6,4,3,11,0,1,2,3,7],[8,7,11,10,3,2,5,4,0,11,0,6,2,11],[9,8,7,11,4,3,6,5,1,0,11,5,6,10],[7,8,9,10,7,11,9,8,2,6,5,11,0,2],[11,7,8,9,8,7,10,9,3,2,6,0,11,6],[2,3,4,5,7,8,10,11,7,11,10,2,6,11]]
private def cU2 : LU1 := [[(2,8,10,20000),(3,8,10,20000),(2,8,10,20000),(3,8,10,20000),(6,10,11,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(2,8,10,20000),(2,8,10,20000),(2,10,11,20000),(2,10,11,20000),(3,10,12,20000),(3,10,12,20000)],[(3,8,10,20000),(3,8,10,20000),(5,10,13,20000),(7,8,13,20000),(7,8,13,20000),(5,10,13,20000),(4,6,10,20000),(4,6,10,20000),(7,10,11,20000),(7,10,11,20000),(4,6,10,20000),(4,6,10,20000),(5,10,13,20000),(7,10,11,20000),(7,10,11,20000),(5,10,13,20000),(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(7,8,13,20000)],[(3,8,9,20000),(3,8,9,20000),(6,8,12,20000),(6,8,12,20000),(4,10,13,20000),(6,8,13,20000),(7,9,13,20000),(4,10,13,20000),(7,9,13,20000),(6,8,13,20000),(4,10,11,20000),(4,10,11,20000),(4,10,13,20000),(4,10,11,20000),(8,10,13,20000),(8,10,13,20000),(4,10,11,20000),(4,10,13,20000),(7,11,12,20000),(7,11,12,20000),(7,9,13,20000),(7,9,13,20000)],[(4,6,8,20000),(6,8,11,20000),(6,8,11,20000),(4,6,8,20000),(7,8,12,20000),(7,8,12,20000),(4,6,8,20000),(4,6,8,20000),(9,10,13,20000),(9,10,13,20000)],[],[],[(10,12,13,20000),(10,12,13,20000)],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(323126,[10187,9103,9042,9645,9308,10364,12742,10250,10960,11030,10131,9528,11153,9241,12400,11824,10605,11465,8462,10675,10508,9191,9397,9924,10630,10008,8917,7870,8075,7390,11277,11824]),(358910,[10850,11303,11173,7980,12058,4859,15285,15337,8008,15563,13437,9978,10267,13545,12934,12485,9167,11958,9746,12696,7259,13628,16255,14206,13690,11945,8610,10428,13277,10333,3218,7432]),(308574,[8369,13753,4359,9718,5150,11350,7533,10085,10268,10858,11651,10674,10564,11034,9998,3943,13248,7617,11990,12549,13089,9594,6322,6974,14774,7894,6601,12512,13552,10533,8702,3316]),(319507,[9176,13951,5490,7178,8655,12805,10321,8280,10414,8706,11502,11757,11353,9538,8064,9694,13868,5542,8117,8998,15101,7999,8196,8506,16334,10777,7298,12988,14586,11816,8300,4197]),(348377,[7701,9374,8498,15481,12570,16124,10486,9868,4960,8566,14278,9855,7372,10059,8201,7699,16210,9727,9860,11004,10405,13733,14083,13653,11293,10739,12416,4759,12913,10204,12502,13784]),(324007,[13415,5893,15527,7369,9102,13079,5568,16590,9151,5212,11732,9734,8203,14079,9493,11105,6793,8555,9709,7822,8223,11972,7522,8597,12086,11759,11940,12160,12423,5967,13694,9533]),(367790,[10001,9025,9426,12875,13604,13071,5023,17624,12411,16194,9737,11460,14082,8048,7951,13527,9896,17120,11185,11093,14641,11792,5519,12498,12179,14337,12365,7627,9335,14372,9900,9872]),(355055,[8303,12672,13183,16396,8694,9115,9544,12141,15152,6597,12116,15511,11965,10656,7501,12220,10906,10067,7526,12942,15709,11961,16447,8292,6928,14390,6534,14946,8026,7096,9373,12146]),(353664,[10247,12001,12201,10305,8492,13270,11854,8657,11861,16755,9426,16811,4645,4698,9597,12981,7267,11155,10725,11230,7146,7040,13226,14346,12995,9084,12848,16123,11117,9984,16444,9133]),(329853,[8940,11539,8639,10126,12331,9424,9976,4094,11928,6584,10877,8747,15391,14193,6842,8935,8769,18660,11800,7610,7296,6877,9512,17237,5888,11690,12837,11531,13576,8749,9449,9806]),(326542,[12323,14101,8847,6449,10987,10409,9217,13402,11172,9556,6179,8137,12942,10776,4489,12933,12518,7413,17576,9636,4334,11825,14678,6585,7333,9616,6139,8755,5898,15587,13483,13247]),(344498,[13965,9955,11833,12108,10290,11401,10218,5935,9386,16491,8108,15626,8756,4520,9704,10093,7685,8706,12904,13731,7407,6692,13525,14371,12303,10134,13656,14402,8996,8580,15414,7603]),(344499,[10880,7270,10966,13634,5620,13352,14203,8821,9573,12660,7599,8484,11033,10636,16784,10730,7673,6319,12585,7372,11379,11823,7731,11277,5910,12533,9144,14982,14818,16173,7004,15531]),(346223,[6551,10541,10952,16286,12108,14921,11493,8191,4239,11399,12599,8980,6401,12465,9113,7996,15964,8054,8039,12446,10131,15023,13370,11936,10887,10288,13382,4832,12845,9772,12500,12519])]
private def n2_1 : LNR := [(329390,[11691,11400,8505,9211,11970,13013,12269,11386,10090,8495,8536,11920,10776,8838,12123,10323,9932,12572,9021,10244,11130,9961,10285,10352,10494,9489,9682,8928,8457,8545,8848,10904]),(351451,[15754,10406,11438,9049,10074,6620,12588,12615,9439,13713,12143,4600,11305,12094,11186,11017,9457,12120,7332,16571,6455,12949,15829,15854,14478,10231,8716,12049,12138,10607,3700,8924]),(306973,[8493,12382,5060,6763,8036,12297,7076,5967,9905,9045,12875,8044,9517,9280,13155,7678,12621,5636,10991,12220,12993,7769,6248,8930,13125,13348,7121,13130,12989,12945,9827,1507]),(347515,[10334,10083,13734,15907,8695,8235,7602,12660,12698,6504,12559,13389,12036,9761,10294,11660,9858,12527,4167,12671,14419,9688,16592,7734,6364,13714,3596,14591,10817,9879,13856,10891]),(339149,[6116,9767,11972,13106,11628,15480,11360,7983,1636,12672,12934,8473,8357,12837,7927,8248,13803,8985,5861,10425,12523,10571,14185,12704,11425,9430,12173,4939,11963,10912,13697,15057]),(376528,[16541,17042,12649,13238,13040,10840,13172,14209,17617,10340,14182,10016,13960,13245,12632,10040,12967,4473,9084,10720,12084,6903,7638,10075,10659,7526,16418,9120,11730,11726,10982,11660]),(364632,[10114,7410,8465,10962,13835,12222,2704,13456,14768,15620,10707,12149,11884,8470,9572,16106,8270,13513,12885,13392,16882,13622,5649,14040,12570,12537,10761,5057,12046,13588,10807,10569]),(335905,[10976,8076,9662,14168,7431,11117,13037,10866,9431,12470,9784,9516,12599,6670,13393,6750,7778,6974,13133,4209,11741,15951,7042,13567,5702,10084,9685,15611,13199,12962,6690,15631]),(352028,[11238,10197,10716,11336,7518,10699,12123,8968,10829,12964,6563,15850,10150,5303,8271,10314,6209,7683,14022,14877,9879,6490,15018,13208,14882,12745,15131,14775,9035,8406,14939,11690]),(339669,[7179,12206,9936,7812,12321,7609,8444,4996,13227,9306,8498,10667,14300,14377,8213,10355,13896,15985,10557,9237,6284,6527,8118,14756,9287,13635,12229,12151,15875,5984,10860,14842]),(337676,[6678,10304,7597,11393,11676,7893,12136,6926,13029,8956,7657,9146,14738,16652,7638,9461,10432,17757,9948,9440,6998,6261,8368,12455,7293,13782,14608,13680,13903,9221,10482,11168]),(348396,[12697,11153,12509,13099,10254,9205,11968,9838,7540,16026,7280,16040,7676,4770,8665,10301,9682,9603,17160,12128,9580,3817,13060,14222,12325,10339,13342,13763,9408,7828,13529,9589]),(306584,[13060,4923,15429,8384,6950,11102,4743,14784,11273,6613,12281,12529,4326,12098,7847,10412,7488,9805,10830,5920,6603,11918,10078,5330,10418,9972,14895,9844,12259,8076,6853,9541])]
private def n2_2 : LNR := [(327088,[10502,10405,8350,11428,12735,11044,12835,10085,12686,9355,8992,9583,9320,8525,12535,9859,8351,10098,9379,10321,9332,9849,9699,9159,11453,12520,10892,9087,8433,10177,9724,10375]),(349238,[11837,8063,12374,6628,12605,4983,13894,14335,7736,15072,13693,8478,12556,14969,12070,9413,7470,11653,10889,13502,9215,7465,16062,13596,15653,11575,6414,8325,11834,10862,4417,11600]),(360466,[8238,8519,11071,12689,12333,11957,3536,12886,13941,17263,7582,11997,10335,12188,10154,15376,9867,14089,8218,10813,15030,13961,5481,13975,13860,11474,11903,7724,8823,16795,8882,9506]),(344465,[8869,9500,13467,16733,11308,7840,9601,12514,10005,7735,12879,14479,11609,9224,10880,9680,9907,13716,5836,16768,11847,10813,14703,5797,2975,12264,6735,16000,9141,12406,11458,7776]),(310964,[14050,5708,14378,6661,10141,9488,5549,12571,9091,7286,13934,11935,5771,13868,6441,13316,5255,5518,11124,9308,10238,10727,7242,6366,10725,12241,12894,9496,12339,4642,10500,12161]),(363781,[15063,12269,10987,9099,13447,8461,14599,16412,12162,8790,11876,12067,12738,14016,14991,7026,12602,4924,7861,9529,13644,8607,8406,17121,8299,5831,15363,9346,10433,12073,17434,8305]),(362337,[13386,9353,14617,6785,13544,8232,12967,4078,11010,10966,12007,7537,13544,9438,11521,10756,14983,15134,11576,5914,17328,15526,12503,4327,16102,9889,13550,12993,7763,11486,13965,9557]),(337587,[8808,6850,11569,11081,5239,11401,12617,8557,9424,11401,8257,10434,14332,7859,15573,11534,8840,5811,12726,7275,10641,15206,6166,11758,6776,10665,8005,14556,14451,13026,8399,18350]),(356750,[10801,10796,11187,12939,9013,12686,12614,9686,10715,16856,9716,16326,7405,2949,8154,12940,8232,9738,15146,12698,7641,6122,14514,14961,13445,8553,12807,14920,11566,6740,15653,9231]),(338744,[13237,14824,9637,10122,10938,11432,10351,10379,12073,10273,8956,8234,10968,12851,6220,15718,14836,8659,17154,5782,4175,10033,12159,9794,8738,10021,4981,9140,6000,15926,13402,11731]),(343176,[5322,12938,6702,9443,10461,8593,11463,8690,14480,7614,9216,7294,9912,14357,7783,11155,10382,18954,12370,8837,8853,7210,10785,13218,6530,10039,16267,15379,15685,8617,10372,14255]),(375874,[14782,17019,15358,8814,10978,10069,9684,11709,16719,7630,14285,13308,11554,11911,17634,8736,12958,6431,10199,14232,12210,9121,8570,13868,8601,7992,15076,6290,11317,14162,13224,11433])]
private def n2_3 : LNR := [(327476,[11561,9733,8299,11448,9589,10125,12151,10271,12061,12170,10781,9947,11092,9543,11349,12145,11500,10529,7883,11908,9026,10882,9030,8077,9876,10088,10674,8508,8547,7862,9712,11109]),(373355,[13757,17412,13965,10442,11946,11075,13519,16842,14558,9341,15827,10883,11508,12588,13418,7650,12731,8325,10181,11081,12300,7811,6431,13808,7626,7326,15743,10469,9689,11813,12547,10743]),(361993,[7955,11731,8131,13042,12937,14295,1881,14647,12463,15223,7519,12109,14243,12860,11559,13273,7158,13084,10908,10567,16476,12768,8354,11363,13768,11206,12767,10060,6282,12607,9558,11199]),(358830,[7348,9703,9191,12924,11493,17118,9119,12846,3313,9597,13539,7814,12297,10809,9986,9204,15597,9640,7297,11336,9778,13939,15493,12841,11493,10760,12489,6791,13883,8314,18015,14863]),(311075,[10906,8846,17540,8351,7970,8675,5883,12953,6890,9030,11570,13025,6100,15184,8349,11483,6859,9062,9971,6693,5726,12331,7135,5953,10355,10770,15202,10360,11836,8008,9690,8369]),(338584,[12677,16138,10328,8072,12815,10109,10739,11486,10403,10300,6333,9629,12389,11135,5151,14738,12727,8275,15775,9586,3494,12433,10542,8518,7934,12423,4762,9074,8003,17351,13380,11865]),(362964,[13502,7842,13969,9905,14971,8486,14096,5680,12128,9498,12115,8014,11567,8274,12948,9688,13301,15521,13786,5916,15583,15767,12299,4442,16126,9687,11493,12961,8436,11263,14448,9252]),(333123,[9268,5799,9903,11666,4854,11860,14610,9957,9426,13269,8736,9879,12935,6840,15022,9163,6544,6700,11077,4497,11509,13929,9351,12757,4962,9548,8705,15572,15109,14896,7795,16985]),(366685,[13239,10172,12133,9297,11776,8096,14930,5269,11694,8703,14143,9755,10550,8843,11331,9430,9529,16989,15201,9903,15166,16407,11033,4432,15723,9280,13047,11719,10143,12268,14277,12207]),(322310,[12844,13734,8381,8146,10300,12242,10886,11524,11177,8158,6723,6881,10606,11552,4754,12108,10196,8870,18465,11341,6748,9517,13959,7232,7290,8698,6328,8062,5749,16672,11671,11496]),(360388,[6754,10302,7480,13924,14055,11160,4659,16314,11615,15562,7428,11424,8104,13064,12152,13974,9341,14631,11576,10425,16938,12626,6516,12538,13034,11334,11809,10191,7118,13391,9505,11444])]
private def n2_4 : LNR := [(327045,[9944,10333,10353,9502,9681,11916,13301,8873,11347,11378,9921,9749,9858,10601,12567,12023,10563,11347,8298,12506,9980,10293,8760,9386,9648,9864,9114,8055,8612,7886,10458,10928]),(354017,[10430,8497,12451,9064,15243,6765,13865,13123,10435,12646,14290,6587,10449,13570,11949,7639,7767,11359,12822,15198,8129,11544,14888,14979,15949,10469,7605,11929,10272,9988,4294,9822]),(318418,[6549,15522,5649,6129,8033,11233,10042,8392,10219,9751,12670,14586,10810,9853,7455,4506,11113,8430,10829,12074,13605,9698,6849,7176,14780,11473,6209,11358,15591,12423,7564,7847]),(361460,[12170,10296,12881,8244,11652,9633,12767,13097,11017,10781,13308,6469,10049,13191,14185,11045,8205,11260,11173,13229,8119,11453,17427,17128,17397,11554,6876,12063,10769,10817,3963,9242]),(350702,[8023,8349,7178,14607,11808,17359,8904,9972,2752,8922,16535,9667,11484,12054,8975,10326,15638,9876,8343,10607,9163,10621,14549,12994,12336,8885,12017,7446,9740,11829,14082,15661]),(314083,[14624,5475,15850,7964,6474,11172,6495,13243,8748,9184,11693,12185,7927,14669,7033,8803,8797,9086,10469,9867,4688,11151,8603,4048,9196,12909,14312,9450,13287,8714,8689,9278]),(377337,[15776,16979,12821,13452,13137,7637,13161,15144,17154,9183,12453,13132,12322,12394,14657,8140,14433,4671,10317,11634,11956,7103,6929,12729,11507,8571,14517,6478,12158,11334,12547,12911]),(353829,[11779,9109,12156,13356,9140,10703,13935,9796,9343,16167,8710,16004,8087,4235,8283,13708,10125,10289,14267,12939,7820,5021,11577,14192,13139,10170,12976,13870,11916,8872,14918,7227]),(323366,[7876,10787,6798,9248,13440,7371,7285,7263,13420,7907,6695,7049,13600,11534,10443,10816,10827,16251,7443,7226,7434,5652,11811,14217,7540,10046,15197,13242,15458,7897,10100,11493]),(364037,[10515,11355,13730,10469,8762,13964,10918,8887,9786,19280,10504,16066,9624,5953,11059,13216,8764,10002,15585,11964,8450,4884,14424,12307,10626,10847,12626,14963,11667,7980,16116,8744])]
private def n2_5 : LNR := [(331234,[10387,10744,10523,8975,7923,12506,12191,10212,11345,10723,10442,10210,10711,9266,13308,10628,11230,12216,9881,11790,9365,10717,9519,10114,9616,10960,10153,8990,7033,8062,9463,12031]),(313325,[10314,15824,7285,9425,7098,10630,7554,9050,7043,7626,10376,11857,8088,7511,11498,4345,13570,9312,9929,11610,11283,8194,6710,8717,16975,10706,7589,12605,13122,13985,7733,5761]),(304079,[8492,16452,6936,4875,8445,11578,8451,7972,9265,11288,13263,10347,9635,6962,7629,5159,11043,7880,7000,10168,13637,8457,6497,7733,12417,13228,7472,12511,13296,13782,7442,4767]),(350470,[9380,9138,13201,16818,11559,10564,8905,9781,14345,6640,11980,14396,9397,11897,12660,11558,12334,11160,7203,12067,13737,7780,17181,7187,5055,14167,5409,15035,9391,11474,9637,9434]),(352487,[8378,10502,8380,17117,12014,16121,12008,11102,3102,10036,12872,7081,7120,10754,9167,10094,16158,9054,10241,9361,11578,11306,14012,13218,11634,14068,13413,4330,12068,9996,13080,13122]),(314150,[13904,4395,14166,7963,6870,10915,5735,14957,12360,7622,12100,11015,4187,14503,7555,10053,9027,10025,8695,7156,6081,12816,9661,5893,10964,10348,15733,10409,13957,7715,8877,8493]),(317075,[7838,6181,10265,13572,9923,8800,13268,10442,10985,9076,8189,9690,13113,4717,13689,10470,6495,3989,11463,5268,10144,12258,8895,11780,7812,8041,11016,10882,13540,14562,6611,14101]),(347204,[12125,8627,10175,8934,10560,10656,10404,7465,11005,17280,8838,16796,7187,5174,9840,11836,9803,7610,14356,13301,9568,7035,15016,14573,10402,11289,13829,12644,11255,7241,14811,7569]),(339754,[6613,12936,9608,9323,13083,8684,10030,6176,11552,6534,4005,9471,14041,14190,9921,14183,12670,15797,11949,10057,9174,7935,10640,13281,8171,10967,14182,12168,17131,5257,8990,11035])]
private def n2_6 : LNR := [(333654,[8184,10708,11416,11021,11462,12891,12059,10757,11129,9654,10979,10275,10746,10729,13454,10110,10519,11627,11810,11457,9595,10160,8372,9649,10021,10303,8860,10252,7051,7584,9897,10923]),(359236,[10943,8837,11080,6968,11644,9043,12122,12754,10882,12394,13326,8061,9203,15491,11810,12981,10994,10019,7206,15432,6716,12164,15962,14708,17324,9549,10517,15073,8171,12691,3407,11764]),(376449,[13121,17760,11366,10227,10234,8655,14372,14804,16059,9524,16622,9325,11251,12898,15433,9911,8461,9470,11526,11704,13348,8351,8995,11676,6901,7322,17610,7153,12676,13964,14957,10773]),(362529,[10050,9200,8694,13930,12760,11249,4400,14711,10714,16349,7284,14081,14952,12600,10312,12840,10166,13988,12714,11482,16362,14628,6698,12659,11429,9954,12955,8428,8424,13112,7993,7411]),(347853,[12289,11453,13265,17751,9477,8119,7978,9708,11278,5548,13208,15310,12286,10038,10765,11999,8310,11941,5254,11131,12403,9453,15513,9804,6603,14836,4073,14710,8802,12427,12438,9683]),(321766,[10733,13780,9118,7644,12045,9855,10805,10438,11592,10819,5996,8364,10171,11804,4655,14381,11784,8372,13916,9456,4680,11784,11652,8112,7690,9561,5304,8207,6338,17486,14513,10711]),(357516,[14331,6890,11987,8696,13047,7869,13556,4096,12510,10849,11368,9097,11363,8939,12670,10106,13414,15608,11762,7999,15163,14759,11396,3972,16251,8313,11917,12691,10177,11561,14476,10683]),(358179,[15138,9572,12723,7536,8951,9322,14732,4888,12108,11244,13523,6422,12176,10160,11007,11606,12827,15897,14335,5133,18115,14652,13389,6544,13147,10178,10913,11306,8389,10482,13606,8158])]
private def n2_7 : LNR := [(331633,[10808,9744,10092,11974,9696,11436,12420,10395,11963,11697,11307,9819,9539,11167,12518,11508,11912,11900,10262,11586,9723,9900,7727,9149,9370,7561,7694,9922,10861,8189,9731,10063]),(305188,[12102,5698,18688,8301,8978,11759,6577,15168,6987,5389,10877,9167,7318,13364,7382,11118,6315,7965,14221,7764,9374,8438,9115,6277,9480,10023,14553,9183,9978,6574,9282,7773]),(370953,[14311,16439,14375,9676,10365,8934,9999,11463,17369,8972,13362,12525,11935,12194,16543,8291,12195,6870,8010,13100,12297,7301,7933,13123,10480,8584,15668,5786,9671,15099,14522,13561]),(382394,[9923,8412,8089,13344,12749,15988,8293,14650,13032,17051,8976,11620,15881,14912,8156,14365,8009,14684,12245,14527,14550,13941,5680,11699,10421,15496,12933,9518,9743,14171,10978,8358]),(330806,[9764,10596,7285,9178,12623,7058,9692,7489,12880,6456,5145,9379,13397,13795,6172,8281,11714,17382,10925,9815,8526,5838,9328,14243,8544,12051,13374,12781,15625,6848,8949,15673]),(327874,[13062,14841,8506,8084,13335,8650,9339,11956,11038,10646,8801,8137,12065,9592,6536,14910,12533,8859,15632,6833,3197,10177,12774,8089,8479,10739,3899,7002,7779,16166,14787,11431]),(336984,[9782,6625,10811,11977,7228,10752,13731,8347,7648,11190,7721,9353,13230,6956,15645,8768,6742,5404,14730,9084,10940,15217,7348,12339,5485,12478,10871,15117,12110,14442,7278,17635])]
private def n2_8 : LNR := [(336778,[11573,11472,11112,9347,7593,12111,10677,9239,10632,10202,8604,12945,12059,10321,12637,10252,11369,11983,10770,12478,10749,11748,10861,10881,10091,9387,9662,7375,9924,8384,9296,11044]),(360466,[11358,7442,10621,7900,12939,5528,14048,15332,10776,13329,11842,8597,9706,14491,13519,10614,9704,11784,10188,15972,6698,11595,15197,13931,17270,11295,5493,11686,13755,11462,4917,11477]),(293747,[6032,13140,4118,7364,8925,10221,7992,8019,8686,9122,10492,8147,9336,8989,12529,6440,10399,4913,9976,12730,14328,5905,6706,7420,14877,11299,6707,10849,13051,12711,9698,2626]),(364049,[6209,10801,9678,16073,12624,17107,11545,10845,4129,11681,15033,7775,10668,11739,8618,9259,15239,9577,9540,12613,9975,14349,14718,10649,11021,11150,12707,6795,14378,8881,14320,14353]),(307128,[13083,7750,15113,9347,8792,8057,5400,11676,6272,7578,13005,12635,8032,15148,7922,12525,5755,7488,9617,6321,7044,12125,8213,5852,11262,10976,15466,9413,11348,5763,9358,8792]),(348115,[14842,7762,9158,10621,9748,9194,10181,7551,13736,16054,9524,15186,5070,4573,4572,12629,9235,8033,13890,14894,10241,7132,11205,16104,12956,10324,11541,12429,13619,7527,16219,12365])]
private def n2_9 : LNR := [(333417,[9267,11822,11880,9481,12596,14092,13117,10952,10865,10523,9419,11950,10598,9403,12554,10626,10044,10762,10091,10839,10105,9965,10103,9541,9117,10084,9561,9351,9051,7851,8809,8998]),(355065,[8825,12467,11886,9019,11983,4215,13510,12746,7107,13345,12347,7373,8401,15907,14205,13263,9615,11025,8336,13894,6470,12895,12548,15457,17036,11782,10053,13435,9052,10488,6621,9759]),(347916,[9553,12790,14101,15841,9975,6674,6895,11394,12202,7160,11381,11889,7669,9492,11227,13374,11953,11990,6484,14082,15380,11224,15926,8575,4248,11872,6636,16074,9909,9975,11024,10947]),(349164,[8599,8755,9361,13899,14078,15456,10193,8564,1330,9139,13022,10257,9591,11075,9130,9378,14334,9602,8339,14341,12091,12521,13195,11776,10772,9322,12598,4958,13687,11827,12225,15749]),(328919,[9001,5343,8655,9000,8701,8247,15882,14777,9495,12292,9074,10545,13203,8287,13521,7380,10067,4506,8980,3430,13323,13565,7698,15229,5432,7866,8858,16537,12957,12662,10689,13717])]
private def n2_10 : LNR := [(338565,[10973,11965,11310,9675,13562,13628,11680,9640,10375,9262,10758,11515,8722,10005,12349,10841,10941,12695,11137,10404,10421,10927,9162,10620,8437,8609,10569,11614,8625,10430,8196,9518]),(360705,[9453,7880,9634,11520,12130,11598,3036,15700,11554,16018,7318,12982,12626,9831,9958,13461,11356,16119,11129,12367,16446,13105,6069,13955,11436,12579,11499,5725,9720,15537,10115,8849]),(341501,[9079,11337,14282,16170,7725,7314,9157,8702,13093,6619,13195,12569,9669,12112,7231,14304,13554,9870,7139,10646,17696,11865,14914,10620,5698,14435,5407,12988,7396,8541,10544,7630]),(352383,[13431,8502,13426,7559,14486,6716,13722,4296,10395,11612,9378,7868,13790,8936,11795,8446,10550,14351,10774,8633,17993,13305,12848,2714,17675,8880,13054,10586,8874,11608,14681,11499])]
private def n2_11 : LNR := [(330187,[10113,10621,9016,8550,9231,12924,12490,10886,10945,11062,9684,11334,9547,10236,13344,11602,10472,12117,10457,10330,10927,10145,11348,9333,8569,10092,10544,8395,8402,7376,9320,10775]),(360137,[11063,8572,10807,5125,11328,7176,14150,16487,9069,11387,11941,8109,11318,16279,13039,9753,9494,10058,9603,14841,9997,12626,15718,17790,15250,9920,7255,13674,9899,10706,8253,9450]),(362081,[10875,13356,7953,15550,12309,17756,10828,10865,4560,11594,13353,8630,9900,11090,8808,7327,15088,10148,5008,8827,9912,15929,15543,13913,12534,11614,11964,7015,14199,8997,13188,13448])]
private def n2_12 : LNR := [(338368,[9985,12245,12335,8912,10366,12856,13148,11486,10936,10522,7861,11731,10571,9610,11880,10674,11638,11916,8400,10954,9401,12010,9236,10177,9741,11410,10718,9507,8249,8048,10407,11438]),(341568,[9819,10753,12620,21336,11478,7814,11625,9325,13601,5534,11726,15964,13377,11728,7274,9875,7035,11639,6179,12507,12530,12058,13442,8869,7524,12446,4932,12397,8357,10057,11093,6654])]
private def n2_13 : LNR := [(327907,[10530,9607,8373,10483,9218,9356,11548,10930,9435,10341,12650,10388,11934,8777,11572,12078,11323,12227,8764,10956,8758,8323,8789,10004,10134,11540,11270,8657,7664,9461,11002,11815])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cB2 cA2 cSh2 cWK2 cBK2 cU2 8192 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWK2 cBK2 cU2 67108864 10668 3641799168 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWK2 cBK2 cU2 67108864 10668 3641799168 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWK2 cBK2 cU2 67108864 10668 3641799168 cN2 5 9 = true := by decide
private def cW2 : List (Nat × Nat × Nat) := [(9,9,892),(10,11,12124)]
private def cP3 : List Nat := [0,1,2,3,5,6,7,8,9,11,13,15,16,20]
private def cB3 : List Nat := [0,0,0,0,0,0,0,175,0,0,175,0]
private def cA3 : List Nat := [0,0,0,0,0,0,0,4,0,0,4,0]
private def cWK3 : List Nat := [40000,40000,40000,40000,40000,40000,40000,43500,40000,40000,43500,40000]
private def cBK3 : List Nat := [20000,20000,20000,20000,20000,20000,20000,15000,20000,20000,15000,20000]
private def cSh3 : LNN := [[11,0,1,1,2,3,4,5,6,8,10,7,11,2],[0,11,0,1,6,2,3,4,5,7,9,8,7,3],[1,0,11,0,5,6,2,3,4,11,8,9,8,4],[1,1,0,11,4,5,6,2,3,10,7,10,9,5],[2,6,5,4,11,0,1,1,0,3,5,7,8,7],[3,2,6,5,0,11,0,1,1,2,4,11,7,8],[4,3,2,6,1,0,11,0,1,6,3,10,11,9],[5,4,3,2,1,1,0,11,0,5,2,9,10,10],[6,5,4,3,0,1,1,0,11,4,6,8,9,11],[8,7,11,10,3,2,6,5,4,11,1,6,2,11],[10,9,8,7,5,4,3,2,6,1,11,4,5,9],[7,8,9,10,7,11,10,9,8,6,4,11,0,2],[11,7,8,9,8,7,11,10,9,2,5,0,11,6],[2,3,4,5,7,8,9,10,11,11,9,2,6,11]]
private def cU3 : LU1 := [[(2,9,10,20000),(3,9,10,20000),(3,9,10,20000),(2,9,10,20000),(6,10,11,20000),(6,10,11,20000),(2,9,10,20000),(2,9,10,20000),(5,11,12,20000),(5,11,12,20000)],[(3,9,10,20000),(3,9,10,20000),(4,9,13,20000),(6,10,13,20000),(4,9,13,20000),(6,10,13,20000),(4,8,10,20000),(4,8,10,20000),(4,8,10,20000),(4,8,10,20000),(6,10,13,20000),(3,10,12,20000),(3,10,12,20000),(6,10,13,20000)],[(8,9,13,20000),(8,9,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(8,9,13,20000),(8,9,13,20000)],[(4,10,11,20000),(4,10,11,20000),(6,9,11,20000),(6,9,11,20000)],[],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[(7,11,12,20000),(7,11,12,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(289382,[9218,9869,10571,8633,10069,6916,9879,10925,10001,9594,9056,9502,8467,5194,9079,7431,8896,7981,10567,8858,8319,10005,9352,11340,9683,7211,9022,9390,9033,10671,8303,6347]),(296856,[11104,3634,8286,7811,9474,8353,7575,6801,15152,8701,10870,3837,8031,9017,9699,10159,9449,14297,12875,8125,9949,11308,5314,11015,9614,11496,12591,10423,9171,2094,14267,6364]),(336053,[12680,4536,13144,14793,12266,5316,10201,8219,9277,8424,10933,9927,9378,12300,9915,10849,10693,3011,10266,14843,12962,8671,13294,12259,9757,9005,12479,7928,15849,10145,11430,11303]),(340035,[13109,6239,11534,13072,12307,5809,9496,8511,9015,8359,10241,7602,10566,11167,11903,13086,11611,4646,10358,11644,13114,10960,13768,11681,10659,7403,11242,8653,18821,11431,9659,12369]),(290836,[11713,11310,4529,8563,5680,9631,9085,11784,6312,3226,10741,7446,10448,13294,7583,3931,10731,8288,10505,12705,12213,7537,9846,5847,7455,13085,12203,13689,8097,12181,7213,3965]),(318982,[8490,11805,11399,11341,9526,11091,13497,11532,13574,7669,13220,10568,10185,8658,14027,5189,12039,11750,6276,14180,6433,9271,5717,6987,5388,6712,3809,12364,10285,8502,14293,13205]),(293755,[5833,6760,8702,7914,6473,15515,5259,5514,7047,10108,7703,9199,12068,7860,10923,6862,8642,14825,8682,8117,11381,2420,12761,11761,14174,5223,7119,8665,14849,12666,10430,8300]),(287910,[7655,17298,6720,7797,13262,8505,7897,2202,10916,3707,8309,7141,7217,5638,8502,13743,9520,9439,6397,11753,7545,8956,12012,8200,9982,10552,11447,7562,5657,10887,8173,13319]),(314601,[6440,10683,8768,13173,13287,8759,13537,9250,3237,10483,13790,10216,6783,10500,10236,10576,5838,11199,16214,1823,7193,8841,10670,5206,9343,13040,10545,9199,9259,13317,13130,10066]),(297292,[3657,8297,11514,7879,3859,9569,12348,10890,8793,9081,1951,10614,11144,12162,14245,14272,7606,7194,9705,10330,4756,9894,12565,11310,8868,14469,6336,13184,11050,5925,6592,7233]),(298004,[11170,15119,2294,11882,5989,5961,13021,10801,9801,12723,4861,12674,9633,9045,6723,10954,6813,9872,7479,7503,17923,11549,3435,9585,9721,8001,7058,6092,11574,6157,11985,10606]),(307781,[14835,8003,12970,5737,9574,13862,7412,10599,5325,13561,7816,7333,10051,6043,13273,8108,13735,6761,8745,6920,13631,11437,11964,9907,7434,10162,9284,11279,2210,6680,7875,15255]),(296169,[12031,3248,10445,6941,11053,7754,11688,8708,11386,9403,10374,11602,8940,15616,6955,8582,4511,13818,6317,9897,8200,13341,7304,8775,13008,7496,6581,8858,5784,13356,1529,12668]),(304561,[10421,12085,4757,6347,8159,11935,6130,14500,8979,6176,12869,6003,9108,13448,8045,5879,11731,7600,7432,10892,13738,9196,8627,9532,6336,16340,11191,12221,10665,14772,5286,4161])]
private def n3_1 : LNR := [(282841,[9332,9772,9086,7619,9401,7537,9944,9571,7963,9782,8648,10468,7722,6910,7568,6761,8013,7657,11098,10053,7522,9287,8891,10184,8905,6670,11618,10191,9647,9052,8197,7772]),(296226,[10217,5070,8616,9142,12183,9792,6094,8191,13839,9636,9882,1734,7834,9581,7580,11934,4975,13906,11518,8401,7661,10674,6031,11729,7611,11158,11715,12889,9197,3868,15191,8377]),(331678,[12301,7921,13494,11670,12101,1912,10484,7840,6694,8929,12193,8059,11387,11361,9472,12061,13059,6938,7904,12718,14112,9194,13018,13903,7395,9846,11402,9478,17398,7805,8287,11342]),(318031,[3825,9531,12356,10961,11952,12253,15856,11069,3270,7952,15844,9975,9729,9686,11206,11843,7015,9756,14937,6127,10442,10953,11085,5783,6102,8050,10211,6541,7505,12203,14133,9880]),(297607,[12769,9626,6660,5838,5585,14659,6384,12759,10670,950,11048,8630,9285,12421,7652,5722,13608,8570,10047,8972,11150,11279,11861,4455,7893,12131,11568,7656,13205,12353,6902,5299]),(308899,[6313,12413,9747,10956,13699,10868,13435,8782,10036,9684,8813,7675,8593,8998,14292,3942,16778,11543,6596,15555,4713,9606,1659,8777,8222,10313,6340,8387,12459,8817,8498,12390]),(275712,[3819,6057,4335,11389,7878,8357,4710,6540,7319,12521,9828,9705,13103,5098,10404,6183,11346,12420,7389,3852,10093,2508,12529,8896,12592,8336,6754,8640,11637,12322,10530,8622]),(311335,[9118,15654,8376,11041,10561,6306,5135,4216,11066,2422,8839,14263,12121,5295,12355,12377,5447,12316,8393,14023,9510,10404,10745,10030,11431,11713,11874,8964,5017,11365,9852,11106]),(314925,[12733,8044,11729,5890,6989,12600,6996,8788,9471,14988,8803,6792,9612,5137,14737,9724,13770,5424,10831,7732,12427,12744,10656,8182,8450,8589,11038,13198,2674,12425,7938,15814]),(314949,[11609,14158,15916,15027,6090,10961,7833,9959,10349,15210,9586,11759,10319,14417,5124,11185,13031,11841,6061,10345,7295,7907,11005,3609,8924,6156,13192,9916,6218,6155,9794,3998]),(291463,[5482,6611,7892,7914,4742,11163,11133,10988,11148,9746,5085,11643,6469,12395,13223,15502,8894,6891,11638,10228,4695,8548,14754,11646,7390,10968,4592,10597,9664,4720,6140,8962]),(292399,[14237,10098,12456,6368,7495,10751,6348,9598,7336,10849,6078,4262,11198,8056,13167,7727,11168,2834,11787,7238,12713,9875,9853,7395,10752,8780,8410,10105,1481,8388,8912,16684]),(313394,[11184,10262,7847,10215,16322,10167,13771,14309,11335,10141,10192,10523,7043,9616,14268,3342,13556,10750,4825,12743,4341,4061,5393,9898,7567,11192,5733,10582,9824,7594,11733,13065])]
private def n3_2 : LNR := [(288085,[10152,9372,10207,6403,9442,7702,7784,10183,10448,11477,10209,11256,6339,7187,9171,8218,7682,7481,10753,9899,7892,9071,8753,9545,9637,7859,8857,9263,9886,10113,8060,7784]),(291888,[10974,3722,7340,8050,12144,8620,6168,6711,12723,7814,8313,2987,8911,8922,9116,10879,7695,13788,14124,8991,8976,11808,5389,9698,10837,10566,10702,11557,9948,2318,15147,6950]),(310379,[10794,17536,9701,5814,11985,12126,7098,3604,9283,741,11494,10846,8614,6850,8454,13658,8935,11074,7944,12211,7122,9241,12394,13540,10989,9896,11432,7944,8898,8873,9529,11759]),(299457,[3495,10086,12363,10418,8037,11187,14782,7912,1944,9311,10946,6737,6145,8161,9729,10317,6908,11125,15355,7425,8688,7635,6380,5163,9941,9901,14480,8618,11945,12974,8574,12775]),(284885,[11617,10933,1992,10609,8275,10813,7448,11477,8035,4428,9600,4335,6540,12977,7409,3172,11185,6450,10773,10406,9210,9152,12155,6894,8545,15523,9296,11336,8413,13797,8162,3928]),(318523,[11003,13268,8750,11012,13578,6566,14734,10187,10757,8672,10761,11939,13700,8229,15113,3099,12508,11852,8887,12999,5300,7066,3682,8190,6343,8771,8105,11920,9758,8546,12715,10513]),(276891,[3407,5591,8390,7816,8913,12540,6721,6265,6645,11711,11674,7870,14678,7739,6226,5191,7323,11532,5496,11701,10509,4681,14936,8097,8306,5571,3475,8586,10828,11989,13625,8859]),(278273,[8001,5849,7888,7684,11054,4064,11972,5208,8788,8035,10699,9875,10488,17518,6620,8326,9486,12527,7857,6906,11350,13760,6624,10860,9978,5141,7846,5735,5489,10984,1071,10590]),(296271,[2786,8340,11407,8533,1097,8292,12674,12126,9724,6497,5408,11407,10392,11426,12528,12889,8500,7933,10725,8298,5313,8641,13108,14621,7205,12997,5870,14215,12100,5597,7375,8247]),(318068,[7651,14344,13326,14129,8032,8112,6044,14898,9415,14338,10606,9772,10498,12919,8739,10665,14753,10683,5676,7922,7199,11578,10139,6753,15308,7289,11536,6824,7587,5965,10374,4994]),(308722,[4978,7279,7014,9388,4152,9413,13198,13122,12928,10159,3255,13680,8388,9518,10866,13147,10754,11789,11228,9232,6278,7775,17075,12424,7804,11840,8758,13363,7386,6205,5437,10889]),(284411,[5457,3042,6866,11175,9803,13118,5795,7184,8609,12541,12032,10736,15173,4532,10392,8297,9040,11869,4628,7245,12860,689,12123,9221,13064,7060,7407,9512,9094,10821,8375,6651])]
private def n3_3 : LNR := [(296663,[9231,10717,10243,7346,9594,7755,10549,10593,11703,10643,10863,9700,8923,5558,8476,7602,8497,8890,10205,8386,7812,11719,10174,9732,9620,7691,10059,8380,10555,9446,7942,8059]),(288378,[2834,7902,5965,10479,7913,12274,7848,6708,8121,12070,8610,5069,14827,4575,11012,7913,10496,11534,6805,9399,11586,3094,10023,11642,13448,5719,8010,8608,11244,14890,9365,8395]),(286824,[10997,15575,6794,9641,12718,7237,7169,3582,7661,3656,9054,9720,3316,6587,10595,12665,9198,10216,5488,9498,7105,9578,14943,9613,9847,10203,9556,7658,2984,12066,12027,9877]),(324970,[6072,11080,9962,12297,10697,11489,13059,11916,6410,9084,16721,9843,10656,11178,14376,13431,2793,11932,15158,5932,11679,9310,8153,4334,7627,11920,12060,7063,9253,9594,8872,11019]),(294066,[8795,9841,6768,8396,4922,11383,8469,13955,8317,3577,10756,6484,9594,11890,6325,2979,11666,8496,7990,13237,13605,11670,12124,5186,6590,12278,11606,10301,8855,12968,10088,4955]),(311120,[13094,12196,10911,8972,10700,12035,12336,8745,13967,5495,10037,12062,7832,11961,13835,4031,14278,13503,10012,9267,5295,3224,4721,8819,6855,7893,5125,9745,13406,8965,9465,12338]),(304824,[11700,15635,2119,12163,7704,10344,12968,10353,9259,12639,3197,13564,7805,7981,4946,12483,8996,7951,10004,9548,16116,10153,6101,6843,11128,6780,6234,9960,11648,6480,10479,11543]),(303225,[13110,9172,15332,3955,4876,11755,6813,8663,8054,13578,6304,6549,10137,6626,13546,6578,12055,5444,9377,6295,13972,10973,9932,8042,8462,12379,10809,11814,2764,8886,9888,17085]),(312499,[9465,11460,3787,10054,9990,10673,10249,12653,9248,13853,5865,16693,5519,7441,1853,12503,10181,8515,8976,8187,16248,9482,6416,9613,9373,12361,7057,9006,12224,9252,11895,12407]),(310924,[12174,12299,14763,14388,8351,10510,5693,9685,7955,17002,8573,10081,9927,12492,6787,11819,11678,10771,8808,14460,4496,7836,9729,6718,10999,8306,11409,7020,6372,7837,8642,3344]),(292374,[7679,13035,9730,11529,13189,10902,4566,2455,11093,1161,10272,13722,7315,5731,9423,12218,6297,7379,4277,12070,7431,11351,11115,11497,11916,13491,9284,6281,6252,9232,10295,10186])]
private def n3_4 : LNR := [(284125,[10784,8858,11305,8705,8917,7821,8271,10761,10190,8067,8750,11031,9696,5723,8700,8097,8518,8959,10253,7029,7451,9634,9647,8688,8413,7898,7780,8612,10441,9988,8218,6920]),(287697,[8593,6191,11115,6280,9119,9106,7875,8854,15276,7942,6084,1453,7243,9111,7407,11564,7329,15291,9379,8097,11510,10349,5893,9863,7195,9467,12118,12997,9118,3591,14315,7972]),(332091,[12927,6094,10061,12928,11412,5762,11113,7256,9712,10883,8664,7899,8718,10012,10795,12059,13083,6198,7965,9058,11347,11640,13419,10607,6198,8039,16121,8512,18396,13658,9388,12167]),(317734,[13347,6271,11615,14722,9872,2125,8701,7884,9795,8966,7683,7352,8677,12939,10207,11620,10274,7112,8474,10802,12980,7649,12661,11059,6011,9372,12791,7971,16597,11644,7731,12830]),(281217,[6414,3793,7939,8969,11472,7289,5740,6474,15620,8544,10310,5588,8329,8317,6155,12559,9862,11801,12078,8913,9603,9940,5006,4850,7363,9867,12459,13601,8495,1773,13287,8807]),(318643,[10744,10314,8440,8538,11813,10017,11678,12798,11680,9128,10459,12691,9254,11413,17276,6010,14434,12785,6433,11965,3928,6490,1968,10023,6468,8953,6226,9332,11361,9976,13007,13041]),(318961,[9974,13889,6163,9244,12604,7767,6172,7234,10034,4861,9355,15032,8980,2902,7443,15556,9879,13819,7856,14234,8364,8763,15110,11876,9760,14751,11438,8372,3867,10838,10520,12304]),(300739,[14009,8689,14188,3269,6999,9994,7925,6993,5950,14539,9255,5809,9671,6442,12532,6539,12459,3517,9271,7942,12032,11091,10304,8782,11436,13924,7392,10961,4635,9062,10485,14643]),(307330,[5653,7062,7894,9297,4992,10144,13464,13371,10474,10099,7109,10141,9068,11967,13161,14609,7667,6592,9877,9566,3787,9266,15066,13818,10505,12336,5946,14230,9946,4679,6479,9065]),(293495,[13785,9932,10992,6885,7560,10061,4985,6337,5837,14974,8588,6827,8073,6957,15230,5658,11367,5850,13426,7457,13652,11467,10170,8827,6623,10068,8634,10489,2748,7240,7290,15506])]
private def n3_5 : LNR := [(279222,[9305,8650,9667,8780,10072,8340,8979,11190,10574,8953,9206,9201,8423,6231,8710,9814,8383,5513,9477,8377,7698,9119,6819,10092,9316,7834,8089,6838,9788,9430,8149,8205]),(284975,[10558,5921,7059,8561,6815,3701,7568,8940,13634,8963,9795,1666,7061,9311,9021,9866,8493,15149,10720,4954,9083,9975,5988,9848,10114,9357,12068,13386,8920,4386,16033,8061]),(319611,[13350,4562,11776,14519,12254,4802,11972,6769,8185,9623,10671,9103,6985,11320,10066,12579,11267,5464,6607,13064,14426,8765,13935,11302,5113,7730,12556,9851,14991,8522,7916,9566]),(331387,[14472,5374,12521,15795,9790,4184,10879,7427,9278,9077,10323,8408,11256,9721,10534,11849,11392,6544,8858,10673,10717,9840,13864,12648,4396,7625,13092,11487,16678,13134,9463,10088]),(308456,[10046,10287,4151,9590,6923,12098,7854,15924,12046,1257,12119,7706,10764,13034,5932,6005,13518,6112,11264,9494,12731,8035,10302,6924,11147,12905,11965,12624,9211,13059,6216,7213]),(277314,[6500,4455,6313,8362,10832,14272,7659,5835,8884,11617,6284,7326,16045,6594,9098,7638,9219,12408,3841,6951,9497,2905,14587,7480,11535,9106,7410,5228,11691,9659,9368,8715]),(305396,[9571,5101,11586,5720,14181,7880,11259,6565,12000,10289,9880,12974,10139,18395,7086,7615,6026,12504,7874,8619,8732,12174,5627,10828,12258,8523,6335,10116,6180,14438,2914,12007]),(316064,[13299,7810,11995,7404,7287,14036,4587,9709,6177,14174,8640,8630,10870,6823,14335,7998,11209,5231,11616,7199,13428,11233,8620,11621,10409,10605,9551,11933,2950,10568,9774,16343]),(315183,[5228,7643,5921,10252,6891,10811,13196,10218,12593,10913,6334,11877,11196,11741,13322,7980,6451,7046,16136,11845,3369,11976,15142,14609,9458,13419,9902,9774,7978,4533,9402,8027])]
private def n3_6 : LNR := [(286707,[10172,9319,9280,8090,11136,6615,7811,10417,10848,9072,9751,10315,10699,7236,8620,8709,9743,8607,10889,8761,9352,9053,10199,6777,9513,7633,7376,7460,10337,7630,6846,8441]),(296277,[8882,4239,9647,9835,10689,7321,5504,10013,13154,7548,8919,4713,9036,6777,6836,12960,7797,13349,11728,8423,10064,11252,5020,10164,8401,9328,10318,16215,8222,4900,16836,8187]),(334419,[12231,7134,16355,9629,12610,4690,12483,6327,7983,7578,8160,9542,11390,11476,9604,10181,11883,5642,7266,9652,14289,9183,14116,12541,8098,12054,13989,10199,17730,9556,11578,9270]),(312623,[5231,7851,13251,12304,7991,10988,13531,10641,5453,8653,14562,13132,5714,8122,7270,11788,7030,13477,16042,7504,10325,5572,7314,2791,9233,13267,12791,7006,9968,10875,8287,14659]),(319677,[11309,10900,9717,12201,17665,14235,15108,13806,10796,9403,9283,10756,7065,7601,15039,2815,12077,13088,4978,11823,7269,7987,6001,11469,4562,9441,5794,11506,10390,6364,9116,10113]),(307185,[10318,13682,4642,11312,6053,9562,13479,9764,9950,11728,4705,14627,6925,8219,4760,12072,8192,7147,9840,10749,18854,11728,4533,11206,10968,7628,5237,7040,10062,8954,13156,10093]),(293649,[11905,2920,8231,7657,11274,8320,14356,6791,9169,8622,11020,12551,11978,14726,3187,8204,8364,11089,6081,5621,6204,13807,6738,10405,12957,6988,9879,9099,4277,13613,6792,10824]),(322480,[9073,14861,15403,12327,6754,10727,5449,10701,11468,16671,12043,10885,10031,16210,8138,12679,14001,9578,7744,11262,6145,7912,10543,8140,11687,4340,13177,8353,4983,7619,11001,2575])]
private def n3_7 : LNR := [(285265,[9937,10154,11521,7760,9614,8787,8628,11708,10365,8767,9024,9998,8585,6039,9018,8277,7254,8304,9241,8079,8421,9577,9502,8308,9308,7454,9277,8496,11525,7715,6667,7955]),(305531,[10746,4453,6702,6186,10945,9750,6713,10142,14781,9539,10452,3841,7946,8283,9264,14457,10400,14508,8492,6310,8077,12846,6372,8883,9011,8656,12710,14600,10398,5102,15205,9761]),(295479,[11946,15955,8841,6649,12223,6679,9349,5257,12196,4918,8580,9464,7323,6244,9616,14669,5894,9629,4484,10765,8003,5167,13774,10640,10431,13354,9120,6582,3218,13478,11984,9047]),(280970,[10239,7104,4136,6780,7085,10646,5057,14932,5699,4295,5956,7747,7300,13624,10089,5338,11778,7287,8785,14430,11678,11071,7437,4793,9499,14411,12517,8145,8533,14159,7004,3416]),(310494,[11944,11432,14803,17081,7177,12390,7001,8807,7746,12768,9530,10117,10235,13189,3291,10424,12721,9025,7103,9774,2768,10601,8685,9274,14497,9181,12346,7523,6929,6446,9882,5804]),(314965,[11796,13433,4123,10390,6387,11907,12054,9132,9019,12280,7806,15023,6947,8078,5546,13494,8226,8061,11170,10738,16531,10751,3528,11142,11653,8044,5619,9619,12749,9675,11444,8600]),(320531,[10473,14952,4690,8213,10303,12674,11399,9228,11572,13464,5471,12861,7561,10926,6081,10855,8797,6700,10001,8845,17027,12346,6841,11288,11726,8106,4059,6515,14322,8373,14936,9926])]
private def n3_8 : LNR := [(282630,[9376,10849,8623,8383,9841,6711,8122,12115,9205,9701,7658,9132,10581,8304,8582,7651,7200,7634,9265,7352,7711,9242,8372,10169,8690,7486,10328,6986,10518,8048,8941,9854]),(281251,[6568,4787,6675,10248,8837,12865,7718,5823,5045,12186,11547,7758,15156,4677,11212,6556,6596,11134,3234,9143,11038,2144,12250,10757,14978,8337,7709,10117,11431,8744,10130,5851]),(322852,[3116,9624,12377,11511,13172,12232,15408,13996,6119,8553,13097,8811,6515,8816,13761,12828,5679,10383,15214,8476,11890,7530,9368,3940,11515,6434,14277,6800,8519,10767,9812,12312]),(300721,[6999,5759,7739,7858,3268,7933,15352,12742,10232,9721,5683,10587,10802,8494,11172,13813,9242,9377,14769,12489,4789,8440,12559,13739,9372,13861,6789,10321,7224,6901,6582,6113]),(315765,[10203,14624,15495,11694,6704,10669,7448,10595,10214,15515,12017,8328,10700,14092,7964,12975,13775,9412,7996,10202,6325,8917,9067,8003,10517,7176,10892,6208,6128,9016,10708,2186]),(278456,[8949,4855,8896,6357,11462,5198,12352,4769,6830,8905,10894,11471,6879,16813,6198,6780,9654,12144,7447,7569,11473,13460,6815,12252,12257,4850,7321,8435,4272,10877,2100,9922])]
private def n3_9 : LNR := [(295956,[8731,8897,12000,10028,11384,10527,8130,9218,11525,9271,8024,11517,10325,7774,6910,7003,7817,7474,10578,9409,9435,8890,8446,11559,6923,8993,9047,9377,9344,9624,8893,8883]),(333498,[16074,4757,13026,13116,12668,2738,8982,8984,9482,9599,10293,7542,6680,11837,11526,11000,9337,4565,9023,11647,12416,10158,14333,12015,11960,9633,8753,9294,18243,11261,12664,9892]),(324397,[5903,11518,12771,13405,10883,13771,13878,9161,5379,10039,15318,9390,8524,9454,14157,10576,4082,12683,15791,3476,10636,11271,8434,7075,7756,11762,11650,3702,10598,12332,9495,9527]),(298087,[8094,9783,4577,8915,7951,13991,6427,15508,7613,3829,10755,9204,5431,13963,9293,2784,10894,5361,6886,12028,12018,11599,10690,8509,9992,12615,14068,9294,9059,12273,9279,5404]),(284802,[6292,3978,9511,4455,11069,6413,12718,8619,6243,7611,12057,8999,12072,15691,4297,8807,7377,13254,7994,10565,8687,16117,12546,8919,7458,2335,4095,8435,5748,11086,9572,11782])]
private def n3_10 : LNR := [(294603,[10354,8607,7800,10143,9687,10761,7652,10395,9380,10422,11258,9893,10502,9136,8131,11268,7879,5824,9463,9382,6328,8645,6962,9784,8263,8308,8760,10027,9255,10772,8650,10912]),(291029,[4967,7889,7281,8698,9632,13363,6792,4402,8217,11688,9581,7288,14183,6306,10563,7442,8605,12504,7304,7433,12746,2326,11960,12875,14085,5279,6228,10908,12105,13382,10133,4864]),(303777,[8541,18174,8303,5260,12840,7124,7059,1950,7914,2211,14635,10218,9583,8374,9283,14612,10502,8834,8988,13243,9074,10211,12811,13191,9577,10831,9403,8653,6349,7532,8694,9803]),(315253,[8176,15308,14453,12908,8519,8808,6567,8292,8797,15865,10268,8344,10919,11735,5912,9385,15946,11352,12220,13204,3720,11607,9389,4823,12191,8425,9823,6532,10693,6226,8402,6444])]
private def n3_11 : LNR := [(289438,[9971,10445,8878,7836,8367,8274,7437,10716,8103,10620,8944,11081,9828,8076,9707,8106,5827,8435,9888,10386,6952,9355,8413,8688,7857,6500,11494,10328,9938,10070,9400,9518]),(299752,[7481,5584,10242,7939,7347,8399,6919,7724,15445,8033,11384,2008,8249,8134,7973,10751,8925,15626,10410,9810,10293,14397,5497,9467,7156,8212,10983,14212,10440,4824,16425,9463]),(290509,[12176,10992,4145,10107,6203,13874,7051,14638,10879,2063,8544,4152,11109,12065,6217,6659,10702,8686,9061,9751,10655,9334,10529,4183,7268,13318,10545,10238,10051,13447,4837,7030])]
private def n3_12 : LNR := [(286575,[8723,10876,9406,8559,10097,8586,7378,10396,9522,10801,9047,9682,9597,7536,7625,7262,7833,8599,9750,6756,7303,11399,9690,10132,6780,9623,8207,7178,11434,8972,8317,9509]),(306552,[4211,9491,17535,9880,11075,9479,15621,10718,3497,5735,8168,10643,9265,9137,8998,10923,6917,12681,13611,3648,10968,5840,8194,3133,8812,13105,13468,7798,10637,11364,11490,10510])]
private def n3_13 : LNR := [(300834,[10285,10179,10476,9655,6876,9362,10773,10817,8419,10128,9761,9320,10823,6757,9843,10506,6949,8122,8204,10202,7554,10744,6478,10749,10219,8078,9404,10764,10242,11441,7908,9796])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cB3 cA3 cSh3 cWK3 cBK3 cU3 8192 32 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWK3 cBK3 cU3 67108864 9427 2843786528 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWK3 cBK3 cU3 67108864 9427 2843786528 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWK3 cBK3 cU3 67108864 9427 2843786528 cN3 5 9 = true := by decide
private def cW3 : List (Nat × Nat × Nat) := [(7,1,2023),(10,5,1606)]
private def cP4 : List Nat := [0,1,3,4,5,6,7,8,9,13,14,15,16,20]
private def cSh4 : LNN := [[11,0,1,0,2,3,4,5,6,10,11,7,11,2],[0,11,1,1,6,2,3,4,5,9,10,8,7,3],[1,1,11,0,4,5,6,2,3,7,8,10,9,5],[0,1,0,11,3,4,5,6,2,11,7,11,10,6],[2,6,4,3,11,0,1,1,0,5,6,7,8,7],[3,2,5,4,0,11,0,1,1,4,5,11,7,8],[4,3,6,5,1,0,11,0,1,3,4,10,11,9],[5,4,2,6,1,1,0,11,0,2,3,9,10,10],[6,5,3,2,0,1,1,0,11,6,2,8,9,11],[10,9,7,11,5,4,3,2,6,11,0,4,5,9],[11,10,8,7,6,5,4,3,2,0,11,3,4,8],[7,8,10,11,7,11,10,9,8,4,3,11,0,2],[11,7,9,10,8,7,11,10,9,5,4,0,11,6],[2,3,5,6,7,8,9,10,11,9,8,2,6,11]]
private def cU4 : LU1 := [[(4,11,13,20000),(4,11,13,20000),(5,10,11,20000),(5,10,11,20000),(7,9,12,20000),(7,9,12,20000),(4,11,13,20000),(4,11,13,20000),(7,9,12,20000),(7,9,12,20000),(5,10,11,20000),(5,10,11,20000)],[(5,7,9,20000),(5,7,9,20000),(6,9,13,20000),(6,9,13,20000),(5,7,9,20000),(7,9,11,20000),(7,9,11,20000),(5,7,9,20000),(2,9,12,20000),(2,9,12,20000),(2,10,11,20000),(2,10,11,20000),(6,9,13,20000),(7,9,11,20000),(2,9,12,20000),(2,9,12,20000),(7,9,11,20000),(6,9,13,20000),(2,10,11,20000),(2,10,11,20000)],[(4,6,10,20000),(4,10,12,20000),(4,10,12,20000),(4,6,10,20000),(5,10,13,20000),(5,10,13,20000),(4,6,10,20000),(4,6,10,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000)],[(4,10,11,20000),(4,10,11,20000),(6,9,12,20000),(6,9,12,20000),(7,12,13,20000),(7,12,13,20000),(4,10,11,20000),(4,10,11,20000),(7,12,13,20000),(7,12,13,20000),(6,9,12,20000),(6,9,12,20000)],[(8,11,12,20000),(8,11,12,20000),(10,12,13,20000),(10,12,13,20000),(8,11,12,20000),(8,11,12,20000),(10,12,13,20000),(10,12,13,20000)],[(8,11,13,20000),(8,11,13,20000),(8,11,13,20000),(8,11,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[(8,11,12,20000),(8,11,12,20000),(9,11,13,20000),(9,11,13,20000),(8,11,12,20000),(8,11,12,20000),(9,11,13,20000),(9,11,13,20000)],[],[],[],[],[],[]]
private def n4_0 : LNR := [(76558,[2765,2466,3119,1959,2455,2292,1553,2206,2126,2657,2348,2143,2310,2246,2575,2650,2597,2543,2374,2784,2294,1922,2684,2022,2251,3169,2784,2283,2474,1914,2328,2265]),(73683,[3060,3434,479,1738,3119,2550,2784,1767,2630,1986,1844,2948,2618,1295,867,929,2109,1666,3069,2969,1720,3006,2358,2710,1632,3417,2729,1589,3278,1796,3075,2512]),(73118,[1612,2681,1267,1533,2064,2256,2637,2092,2118,3197,2562,2682,2517,1738,2804,3814,3611,1691,1926,2563,3141,2335,1663,3734,1982,2810,1608,1658,100,2175,2015,2532]),(68218,[3230,2836,704,2219,2641,2527,2928,1741,2859,1114,1495,2610,2022,911,1322,1347,2393,2494,3520,3274,1167,2316,1725,2248,1086,2817,3072,1495,2338,1800,1905,2062]),(67313,[2237,841,2153,2149,3619,3046,2042,2574,1369,1567,3032,1749,1726,2447,309,2823,2701,2618,1354,1330,1536,2799,3219,1005,2284,2084,1705,2129,1373,2058,1630,3805]),(72946,[1565,1052,2212,3284,960,1892,2840,2793,2049,2094,2700,2070,1874,1053,3252,1562,2374,1741,1818,3356,1748,2540,3502,2558,3728,2749,1058,2181,3630,1500,1950,3261]),(76540,[1646,3844,3163,2246,2001,2243,2932,1838,2365,1288,2718,1942,2666,2419,2082,1800,2748,3710,1572,19,2311,1838,2073,3617,3227,3197,2131,1733,2891,2490,3295,2495]),(69397,[1910,903,2127,2779,1445,2167,1101,1398,1931,3186,2038,2408,2377,2496,2632,2366,2862,3461,3825,1333,3041,2384,1355,2022,298,1151,1641,1372,3423,2486,2885,2594]),(75648,[2673,2248,2505,4091,1337,1947,1369,2744,2697,2613,797,2644,2756,2931,1174,3192,1850,1693,1686,2254,1677,3227,969,2831,2219,3342,2646,3226,2501,3429,1619,2761]),(65430,[2416,2671,1774,2451,1134,2076,3153,2273,2102,2078,2567,1439,2273,3995,3324,2974,486,1776,1733,1742,1357,2398,2948,1087,1035,2393,2019,1599,1620,1478,2617,442]),(69220,[2394,1636,3409,1704,2463,2128,2550,2214,1487,1801,1751,2963,2456,1106,2576,797,3717,1027,1505,1525,3333,3012,1876,1323,2554,1815,2259,3861,1990,2608,2885,495]),(71086,[1769,3343,2451,1732,3024,2815,251,2801,3092,1292,2350,1920,2361,1847,3179,1344,553,2562,1574,3032,3406,1945,2491,3266,2334,456,2249,2774,2198,2540,1449,2686]),(72115,[3459,2041,2892,2118,2889,2793,2799,2786,3070,2444,2095,2682,2388,1840,3034,1024,3244,1319,1948,1384,2649,1770,1006,342,2810,2061,1248,3408,2695,2747,2217,913]),(73440,[2537,1017,2522,2327,3645,2734,2251,2677,3483,2413,3397,2076,2107,2256,879,2331,1458,2060,3008,547,2169,2466,3114,1510,2453,2482,2714,2771,462,1727,1890,3957])]
private def n4_1 : LNR := [(73049,[2170,2543,2855,2390,2077,2049,2122,1899,1737,2617,2075,2480,2754,2559,2130,2275,2275,2299,2058,2914,2275,1384,2749,2062,1964,2990,2132,2080,2190,2552,2105,2288]),(72064,[2057,2111,1478,1418,2533,1909,2013,1763,3010,3352,2437,2571,2498,2317,3623,2638,4177,2213,1941,2655,2104,3037,1395,3344,2439,2271,1075,1320,427,2224,1076,2638]),(73848,[2012,2511,1151,1472,2287,2250,2131,2030,2198,3031,2337,2100,1742,2423,2995,3680,3318,1551,2601,1823,3579,2804,1837,3781,2515,3643,1671,1712,385,2039,1638,2601]),(75294,[3095,2504,1819,3560,1297,2000,527,3101,3305,2951,1581,2425,2707,2911,1289,3488,2089,1786,2065,1888,887,2629,1182,2369,3475,2607,2613,2862,3138,3192,1527,2425]),(70288,[2734,1494,2142,1639,2547,3496,2808,2496,2724,1956,2046,2758,2220,2239,864,3363,1849,2974,1324,613,2376,1885,3355,878,2635,2112,1345,2322,1440,1575,2242,3837]),(74245,[1880,451,1616,4184,1422,2036,3242,2681,2251,2437,2594,1551,1286,2181,2564,1006,2421,2273,1411,3422,3422,1825,2100,2727,2922,2426,2253,2446,2834,1661,2881,3839]),(78794,[2277,3372,3536,2440,1879,2457,2391,2923,1880,854,2522,1980,1778,2842,2923,1516,3933,3276,1669,328,1095,1941,2408,3999,2231,3091,2571,2619,2863,2841,3625,2734]),(70615,[885,1877,2650,2129,2286,1923,2241,2107,1627,3039,1679,1871,2882,1630,2484,2596,2716,3356,3094,1354,2625,2658,1836,2466,937,1068,1166,3016,4398,1790,1390,2839]),(85067,[1601,1941,1425,1769,1983,2467,2695,2663,3820,2232,3277,2646,2399,3216,2210,3443,3288,4275,3097,3261,2567,2145,3291,1624,2432,2683,3340,3923,2169,3273,2659,1253]),(68950,[2378,2615,2069,2427,2427,1670,2915,3089,2091,2421,3316,1140,1636,3746,2906,2410,1111,2086,729,2118,1920,3821,2642,1378,926,2524,2468,1290,2772,1362,1992,555]),(79833,[4275,2585,3159,2021,2564,2109,3050,2411,2370,2394,2722,2292,1384,3464,2194,2697,2465,1226,4244,2592,3032,1389,2865,2420,3471,808,2319,1122,3075,2651,2434,2029]),(78414,[2041,4200,2341,2902,3105,2599,1231,2325,2598,1875,2638,2211,2659,1259,3731,2207,657,2862,2284,3028,3488,2692,2502,1564,2585,1184,2686,1969,1657,2995,2804,3535]),(74345,[1604,463,2332,2809,673,1690,3355,2651,2605,2085,3314,2509,2174,807,3071,1547,1617,1335,2162,3932,2205,2139,2279,2968,3490,2552,2811,2248,2997,1669,2654,3598])]
private def n4_2 : LNR := [(75191,[2405,2545,2631,2253,2908,1833,1806,2592,1805,3009,2582,2239,2415,2132,2348,1959,2447,2478,2442,2405,2464,1786,2717,2184,2298,3150,2215,2602,2561,1794,2043,2143]),(67635,[3313,3328,432,1815,1922,2751,2818,931,2195,1215,2080,2548,2336,1282,1203,1316,1788,2059,3072,3237,1237,1810,2473,2336,1263,3014,2007,2334,2596,2508,1973,2443]),(79044,[2460,3483,3044,2764,1981,2655,2799,2294,2552,1847,3436,2420,1711,2969,2993,1105,3312,3412,1973,148,1166,1454,2004,4084,2405,2482,2594,1859,2619,2826,3884,2309]),(72821,[2241,1003,2978,1854,891,3123,1545,2118,1714,3331,1354,1619,3576,2478,2735,2102,2313,3484,3317,1749,2641,2873,1872,2716,670,1130,1858,2790,3485,2147,2288,2826]),(79168,[2391,2687,2327,4134,2979,1927,1941,2742,3003,2990,1012,2733,3406,2774,1253,3839,2014,1521,1742,2357,1186,2459,1006,3120,3231,2205,2421,3462,3434,2750,1690,2432]),(68130,[1725,821,1971,2361,3134,2936,2578,2666,2128,831,2193,2352,2820,2840,1051,2943,1812,2936,2309,761,1978,1271,3215,1081,3020,2703,1715,1570,1072,1731,1821,3785]),(73699,[2046,1199,1988,3618,797,1552,3293,2498,2754,2234,2947,1340,1261,612,2772,2584,2251,1788,1868,2184,3273,2536,2498,2250,3356,2945,2068,1903,3552,1601,3182,2949]),(77359,[1881,4225,2062,2415,3267,2575,745,2993,2619,1484,2134,1992,3009,1007,3652,2459,912,2625,1948,3011,3546,2571,3325,2230,2640,653,1868,2075,2162,3413,2842,3019]),(78404,[3428,2552,3360,2114,2662,1580,3688,2460,1653,2249,1820,2175,1708,3764,1300,2200,2294,1512,4211,2426,3427,2201,2865,3152,3522,1146,2964,911,2607,2740,1312,2401]),(70586,[2073,2702,2609,2070,2700,2177,3226,2705,2477,2480,2761,2022,1827,4224,2696,2783,1004,1584,392,3046,1821,3272,2165,1283,625,2556,2532,972,2796,1487,2304,1215]),(85753,[1871,2061,2012,1524,2380,2784,2552,1632,4004,2609,2669,2415,1889,3237,2661,3357,3398,3700,2635,3514,2293,2129,3632,1420,2648,2303,3675,3815,2942,3282,2532,2178]),(68618,[1530,614,2404,1815,1930,2008,1752,1538,1007,2755,1967,2850,2188,2307,2805,2708,1593,3776,3921,1808,2239,2844,1276,2448,534,1216,2019,2340,3466,2211,2474,2275])]
private def n4_3 : LNR := [(77375,[2685,2448,2739,2502,2513,2418,1845,2842,1827,2889,2301,2748,3168,2560,2556,2128,2326,2514,2525,2844,2242,1727,2384,2182,2224,2971,2298,2181,2225,2012,2211,2340]),(76484,[2578,327,2454,4425,1191,1801,3147,2673,3015,1890,3285,2056,1822,950,3235,1959,2380,2185,2036,3329,2633,2233,3303,2940,2381,2491,1541,1987,2983,1822,2598,2834]),(80059,[2002,3626,3314,2598,3123,2273,2644,2715,2579,1588,3190,1612,2146,2448,2356,2596,3149,3674,2368,1078,1000,2563,1506,3577,2856,2957,1371,2050,2955,2032,4112,2001]),(67808,[941,1194,2160,1575,2236,1970,1129,1424,1420,3143,1663,2591,2110,1751,3129,3194,2804,3158,3342,1272,2082,2330,1682,1717,963,1224,2611,2064,3980,1597,2491,2861]),(72484,[2609,2040,1593,4143,2131,1647,1109,2075,2948,2630,1174,2908,2893,2772,798,3288,1636,1846,717,1802,2055,2290,1366,3443,3392,2073,3030,2834,2992,2552,1826,1872]),(71513,[2511,1436,2494,2614,3244,2616,2751,1607,2077,2314,3278,2619,2096,2526,614,2185,1490,2811,1761,1204,2293,2003,2968,1341,2184,2288,1386,3315,897,2076,2238,4276]),(70800,[2818,1349,2778,2154,2843,2906,2084,2308,1438,1183,1458,3155,1803,2166,3091,1293,3193,1387,2120,2182,2937,2745,1333,1393,2991,2206,1405,3214,1956,3435,3384,92]),(75394,[1209,3862,2743,2924,3470,2337,423,2211,3026,989,1875,1613,2629,1660,3045,2235,1746,1732,2325,3128,3702,2644,3241,2411,1777,1069,2909,2281,1865,2379,2768,3166]),(72266,[2405,1378,2849,1795,3484,3645,2659,1885,2022,2579,978,2329,2353,894,3620,1243,2829,1185,1653,1406,2338,2432,2326,1221,3347,2622,2282,2695,2439,3640,2856,877]),(66786,[2498,2510,1783,678,1430,1210,2869,3384,2211,3026,2235,1552,2534,3614,2500,1715,1195,1635,340,2351,1353,3261,2868,1914,1218,1831,2386,1755,2168,1820,3470,1472]),(70437,[2492,2528,2315,3901,1155,1207,2134,2530,2871,2590,653,2255,2514,2640,1825,3517,1322,2255,1842,1434,1062,2170,1513,2505,3146,2430,3027,3566,2089,3032,565,1352])]
private def n4_4 : LNR := [(77059,[2192,2655,2721,2738,2235,2309,2770,2453,2208,2625,2367,2386,3063,2367,2228,2800,2384,2766,2155,2377,2958,2083,1975,1697,2127,2855,2758,1658,2080,2298,2337,2434]),(71241,[3011,3367,336,1931,2867,2687,3650,2029,1606,1983,1941,2461,2691,271,1412,1245,1976,2133,2988,2883,1305,2939,1822,2281,1337,2446,2879,2225,2571,2548,2479,2941]),(72918,[2242,2764,1113,1290,2326,1593,2780,2200,1806,3008,2134,2304,2392,1959,3996,3601,2885,1500,2572,2136,2691,1945,1979,3903,2616,3053,1029,2599,445,2345,1144,2568]),(74114,[2779,2122,1051,620,1987,1430,2432,1936,2457,2667,2614,1509,3036,2509,3111,3667,2666,1887,2191,1982,3820,2706,1614,3904,2880,2849,1167,3047,1094,1912,1954,2514]),(69637,[3412,3044,1025,1255,1910,2656,3322,1052,3059,820,2344,2622,2691,958,1030,2137,2396,1917,3091,3120,1779,2259,1501,2485,724,2692,3129,2546,2817,2054,1870,1920]),(71674,[1257,1246,2431,1740,2335,2334,2038,1972,2072,3994,2444,3749,1627,1103,2784,2657,1077,3261,3955,1140,2792,2676,1690,2209,1746,1481,1961,2342,3407,1565,2604,1985]),(74424,[2286,1866,1687,4177,3140,1985,1553,1941,2803,2986,231,2270,2528,2177,1641,3930,1742,1447,1505,1588,1272,2142,2121,3005,3248,2429,3279,2887,2925,3606,2207,1820]),(75710,[1475,3562,2821,2793,3540,2740,405,2772,3744,1617,1942,1015,2569,1638,2673,1591,1242,1456,2391,2556,3646,2641,3350,2259,1937,1520,3001,2698,1722,2243,2307,3844]),(79254,[3234,2060,4030,1688,2636,2121,3648,2518,1199,2435,1433,2217,2292,3747,1779,1880,2451,1387,3785,3170,2996,2248,3236,3439,3438,645,2773,1340,2718,2645,1490,2576]),(73162,[1767,3821,3396,2101,2995,3896,203,2360,3437,1288,2257,2431,1972,1894,2694,1423,1156,2576,843,3448,3438,2752,2149,3139,2388,1540,2444,1629,2256,1744,1265,2460])]
private def n4_5 : LNR := [(76538,[2733,2641,2609,2611,2483,2220,2165,2023,1714,2456,2313,2515,2332,2481,2765,2116,1889,3066,2273,2600,2882,2009,2117,1710,2532,3133,2305,2192,2355,2675,2142,2481]),(70530,[3531,3106,755,1962,2201,2644,2881,1233,2561,1316,1412,2132,2273,1157,1214,975,1936,2324,3566,2898,1630,2706,1911,2929,1417,3077,3167,2618,2119,1888,2532,2459]),(75164,[2388,2133,1410,980,2750,1119,2531,2394,2865,2865,3125,1702,2384,2166,3616,3733,3550,1415,2277,2162,3124,2446,1606,3083,1342,3499,1611,2407,1028,2817,1556,3080]),(72827,[2530,2082,1183,1482,2578,1924,2814,2408,1979,2854,2666,1720,2353,2251,3686,3053,3894,2264,1818,2104,2949,2907,1329,3235,2303,2372,2510,2149,149,2013,590,2678]),(77919,[2343,2761,3152,1882,2775,2547,2803,2161,2355,951,3191,2169,1260,3010,3233,1883,2624,3125,1731,413,800,1592,1905,4502,2785,2882,3328,2234,2889,2786,3317,2530]),(64317,[771,870,1990,1407,1841,2087,1116,1845,1739,2700,1759,2683,2765,2263,2471,2049,1649,3531,3682,1502,2500,2111,1410,2619,808,1097,1454,1716,3778,2372,1822,1910]),(68233,[2579,1720,3252,2257,2944,1740,2132,2194,2335,2115,1919,3205,2574,1776,1846,397,3595,578,1562,1348,3184,2551,1519,1103,2466,2104,1931,3614,2239,2596,2395,463]),(75853,[1147,3734,2985,2821,3094,1836,1215,2146,2801,814,3315,1466,3317,1819,3052,2660,1333,1676,2613,3229,3332,2540,2427,2375,2255,462,2916,2648,1612,2656,2901,2656]),(78881,[3427,2623,4004,1643,2586,1552,3687,2267,1884,2672,1473,2589,1716,3044,1090,3064,3037,1343,3598,3404,3524,1859,3382,3098,3251,1177,2203,497,2784,2070,2169,2164])]
private def n4_6 : LNR := [(75840,[2898,2507,2984,2116,2396,1844,2142,2548,2291,2463,2283,2182,2021,2474,2395,2489,2148,2686,2284,2828,2630,2417,1813,1663,1934,3225,2040,2138,2453,2704,2406,2438]),(72568,[3933,2892,762,1785,2495,2835,3203,1828,1914,1320,2741,2669,3139,1043,2180,1370,1866,2175,2352,2782,1594,2802,1814,2307,1042,2510,3241,2864,3613,1716,1287,2494]),(72770,[3421,1532,870,950,2285,1852,1998,2931,2274,3320,2508,1504,2594,1838,3747,3180,2902,2798,2099,2375,2534,2117,1584,3780,2988,1911,2139,2367,87,2777,1437,2071]),(72705,[1785,98,2182,2614,677,1694,2762,3146,3258,2101,2502,2182,2398,1433,2718,1545,2088,1561,1304,4122,1893,2266,2905,3199,3067,3021,1829,1534,2915,1312,3447,3147]),(75934,[2205,3962,2955,1920,1551,2797,2332,2114,2872,1147,3283,2883,1555,2576,2691,1958,3095,3083,1625,233,1186,1511,1974,3452,2406,2343,1516,2270,2705,3462,3491,2781]),(69782,[2102,3414,1963,2547,1374,2982,3380,1484,2275,3593,3413,1299,1670,3534,2736,2533,1113,1579,1632,1776,2203,3461,2871,1418,1513,1901,2269,1362,2204,1303,2337,541]),(72546,[2795,1046,2849,2785,3087,3662,2283,2201,1826,1347,1509,3034,2442,1747,3521,1532,3245,1085,2236,1822,2226,2889,2201,1170,2692,2505,2045,2912,1392,3202,3122,136]),(84580,[241,2472,1085,1967,2262,2593,2766,3259,3454,2258,3307,3076,2582,3787,1929,2556,3431,3659,3390,3451,3324,2055,3202,1753,2624,2935,3113,3129,2617,2989,2372,942])]
private def n4_7 : LNR := [(76011,[2447,2927,2697,2490,2657,2689,2483,3000,1986,2631,2258,1893,2070,2498,2187,2582,2094,2733,2478,2663,2623,2121,1318,1859,2492,2629,2142,2318,2456,2105,2278,2207]),(73114,[3563,3356,0,1951,3109,2573,3085,1468,2339,560,1831,2971,2099,1886,1803,1403,1597,2195,3609,3069,1789,3209,2142,2652,1694,3043,2617,2207,3138,1828,2037,2291]),(68839,[3107,1415,2365,1871,2974,2899,2068,3075,2313,1441,4011,2713,2249,2382,509,2308,2327,2170,1959,958,1715,2044,3063,533,2528,1531,1018,2584,1515,2093,1465,3636]),(75441,[2177,1220,2620,3342,428,2118,3200,2550,2103,1860,3048,2901,1438,735,3196,3340,2476,2124,1813,4225,2211,2775,2469,2170,3243,1801,1838,1869,2656,2016,2713,2766]),(85217,[1074,2151,1107,2159,2147,3192,2751,2491,3131,3913,2950,2901,2130,3113,2192,2221,3762,3755,2324,3961,2495,1992,3542,1961,2832,1826,3458,4054,2168,3184,2469,1811]),(61505,[1857,3117,2179,2285,1222,1542,3101,2440,2129,3197,1867,1438,1747,2977,2512,2205,553,1498,1803,1819,528,2312,3306,1467,1113,1874,2304,2368,772,1623,1822,528]),(67517,[1974,3145,2137,1461,1959,1113,2311,2388,2192,2824,1333,2044,2036,3649,2571,1905,1473,2780,988,2519,1098,3781,3109,1050,1192,2154,2916,1278,1214,1478,3931,1514])]
private def n4_8 : LNR := [(75880,[2574,2211,2570,2438,2581,2218,2276,2429,1620,2212,2483,2477,2693,2665,2901,2511,2056,2357,2142,2576,2515,1243,2288,2177,2146,2882,2905,2556,2687,1953,2279,2259]),(77699,[2697,2955,1471,4014,1690,2824,548,2749,2032,3275,2182,3116,3134,2637,889,3724,2209,808,2139,2040,1344,2886,2108,2881,3179,2411,2803,2554,3034,2924,2042,2400]),(71204,[3124,960,2667,2685,3220,3062,2173,2062,1786,1652,3202,1968,2073,2468,500,3303,1546,3406,2656,1595,1855,2386,2841,988,2617,2219,1593,2581,604,1656,2560,3196]),(75679,[3150,2629,4007,1548,2511,1590,3415,2649,1854,3025,1059,2749,1396,3229,764,2481,2564,1441,3596,3228,3221,1666,2735,3005,2863,977,2604,903,1942,2412,2241,2225]),(85619,[440,2141,1271,2582,2231,3409,2711,3178,3297,2854,3055,2517,2740,3493,1923,2035,3186,3287,3242,3429,2842,2524,3885,1848,2755,2664,3204,3358,2288,3343,2418,1469]),(70594,[2489,1104,3107,2389,3417,2408,2184,2036,2719,1404,990,3457,3060,1992,2991,698,3520,851,1820,1564,2674,2735,2017,1315,2674,2501,1530,2653,1882,2861,3106,446])]
private def n4_9 : LNR := [(75372,[1947,2325,3110,2161,2338,2542,2741,2077,1824,2601,2572,2215,3056,2354,2466,2272,2258,1981,2230,2783,2231,2210,1794,2103,2215,2066,3057,2725,1939,2264,2187,2728]),(72595,[3684,3130,1194,1335,3006,2110,2975,1291,3313,2128,2230,2455,2506,416,1509,1333,2189,2389,2905,3220,1477,2843,1693,2386,1755,3522,3041,1862,2699,2073,1762,2164]),(78428,[2567,3531,3611,2873,1733,1705,2500,2705,1714,1961,2244,1854,1611,2322,2432,1394,3565,4601,1612,717,1278,3027,2254,3292,2395,2960,3352,1945,2204,2294,3331,2844]),(65852,[894,1315,2140,2434,1776,1740,1209,855,2552,3322,1184,3087,2225,2588,2692,1922,2953,3315,3550,1578,2382,2895,1095,1765,634,994,1518,1073,3076,2024,1919,3146]),(81862,[1408,2625,601,2689,2275,3011,2764,2077,3299,3293,2595,1978,1500,4220,2111,1777,3597,3401,2033,3253,3533,1176,2677,1435,2697,2240,2722,3958,3351,2386,2610,2570])]
private def n4_10 : LNR := [(74818,[2050,2334,2538,1830,2525,2724,2293,2667,2040,2589,2560,2303,2373,2788,2424,2269,1943,1825,2119,2879,2245,1763,1329,2089,2463,2640,2563,2671,2408,2399,2307,2868]),(72867,[2185,525,2216,3156,1068,1479,2625,2068,3526,2203,2821,2354,1742,1493,3547,1630,2608,1716,1730,3808,1316,2541,2808,2854,3283,2542,856,1796,2803,1416,2352,3800]),(80254,[2359,3800,3876,2776,1797,3387,2205,2624,2938,2497,3465,3457,1592,2193,2340,1783,3004,3490,1937,1123,866,1747,1981,4420,2269,2530,2601,1760,2082,2120,2979,2256]),(82913,[4151,2475,3638,2063,1719,3490,3466,2330,1367,2844,1046,1423,3414,3729,2431,1971,2815,2211,3599,2712,3001,2207,3602,2864,3119,1017,2083,1348,3090,2510,2166,3012])]
private def n4_11 : LNR := [(74470,[1820,2436,2866,2074,2292,1900,2178,2097,2234,2056,2645,2407,2921,2462,2288,2487,1707,2427,3074,2487,1724,2177,2429,2213,2487,2910,1945,2585,1972,2648,2553,1969]),(69318,[3260,2990,342,1765,2133,3032,3025,2041,2122,399,1247,2243,2675,868,1758,2094,2023,2650,3499,2606,1592,2267,2230,2536,1405,3093,3024,2251,3157,1256,1622,2113]),(68512,[2599,661,1928,2375,2868,2906,2036,2835,1244,948,3587,2395,2512,2459,655,2773,2755,2659,1974,857,1736,2607,3082,1214,2542,1832,2174,1992,850,2119,1309,4029])]
private def n4_12 : LNR := [(71262,[1864,2448,2562,1944,2134,2045,1482,1902,2011,2138,2258,2382,2055,2450,1974,2115,2089,1999,2196,2348,2538,1795,2534,2089,2927,3269,2181,2131,2647,2148,2349,2258]),(74176,[3282,1810,1148,3854,2440,1561,1074,2595,2705,3128,1553,2339,2282,2081,1001,3942,1745,2468,960,1892,1864,2522,1183,3630,3451,1919,2854,3070,3100,3306,1864,1553])]
private def n4_13 : LNR := [(74288,[2171,2779,2624,2808,2132,2529,1895,2777,1756,2671,2667,2036,1971,1777,2359,2358,2803,1930,2496,2183,2030,1943,2858,2619,1799,2276,2238,2737,2150,2243,2669,2004])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 32 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2318 171939968 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2318 171939968 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2318 171939968 cN4 5 9 = true := by decide
private def leafMasks : List Nat := [1158015,1158647,1154927,1158127,1172475]
private def b2n (b : Bool) : Nat := if b then 1 else 0
private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 \/ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  . exact ⟨0, 1, by simp [ha]⟩
  . exact ⟨1, 0, by simp [hb]⟩
private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 \/ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
private lemma dirListF2_det_ne_zero :
    ∀ p ∈ dirListF2, ∀ q ∈ dirListF2, p ≠ q -> p.1 * q.2 - p.2 * q.1 ≠ 0 := by decide
private def lineCount (E : Finset F2) (a b r : ZMod 5) : Nat :=
  (E.filter fun x => a * x 0 + b * x 1 = r).card
private lemma normalize_dir (a b : ZMod 5) (hab : a ≠ 0 \/ b ≠ 0) :
    ∃ s : ZMod 5, s ≠ 0 /\ (s * a, s * b) ∈ dirListF2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases ha : a = 0
  . subst ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    refine ⟨b⁻¹, inv_ne_zero hb, ?_⟩
    rw [mul_zero, inv_mul_cancel₀ hb]
    exact dirListF2_mem_01
  . refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    rw [inv_mul_cancel₀ ha]
    exact dirListF2_mem_1 (a⁻¹ * b)
private lemma lineCount_scale (E : Finset F2) (s a b r : ZMod 5) (hs : s ≠ 0) :
    lineCount E (s * a) (s * b) (s * r) = lineCount E a b r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold lineCount
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  . rintro ⟨hx, heq⟩
    refine ⟨hx, ?_⟩
    have h1 : s * (a * x 0 + b * x 1) = s * r := by linear_combination heq
    exact mul_left_cancel₀ hs h1
  . rintro ⟨hx, heq⟩
    exact ⟨hx, by linear_combination s * heq⟩
private def shiftSet (S : Finset F2) (u : F2) : Finset F2 :=
  S.filter fun x => x + u ∈ S
private lemma card_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (E : Finset F2) :
    (affImage a b c d tx ty E).card = E.card :=
  Finset.card_image_of_injective E (affEquiv a b c d tx ty hdet).injective
private lemma line_pullback (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (d' : ZMod 5 × ZMod 5) (hd' : d' ∈ dirListF2) :
    ∃ d0 ∈ dirListF2, ∃ σ : ZMod 5 ≃ ZMod 5, ∀ E : Finset F2, ∀ r : ZMod 5,
      lineCount (affImage a b c d tx ty E) d'.1 d'.2 r = lineCount E d0.1 d0.2 (σ r) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne' : d'.1 ≠ 0 \/ d'.2 ≠ 0 := dirListF2_ne_zero d' hd'
  let u0 := d'.1 * a + d'.2 * c
  let u1 := d'.1 * b + d'.2 * d
  let t0 := d'.1 * tx + d'.2 * ty
  have hu : u0 ≠ 0 \/ u1 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : d'.1 * (a * d - b * c) = 0 := by
      have hu0 : d'.1 * a + d'.2 * c = 0 := h.1
      have hu1 : d'.1 * b + d'.2 * d = 0 := h.2
      linear_combination d * hu0 - c * hu1
    have h2 : d'.2 * (a * d - b * c) = 0 := by
      have hu0 : d'.1 * a + d'.2 * c = 0 := h.1
      have hu1 : d'.1 * b + d'.2 * d = 0 := h.2
      linear_combination a * hu1 - b * hu0
    rcases hne' with hne1 | hne2
    . exact (mul_eq_zero.mp h1).resolve_left hne1 |> hdet
    . exact (mul_eq_zero.mp h2).resolve_left hne2 |> hdet
  rcases normalize_dir u0 u1 hu with ⟨s, hs, hmem⟩
  let σ : ZMod 5 ≃ ZMod 5 :=
    (Equiv.addRight (-t0)).trans (Equiv.mulLeft₀ s hs)
  refine ⟨(s * u0, s * u1), hmem, σ, fun E r => ?_⟩
  let e := affEquiv a b c d tx ty hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ h => e.symm.injective h) (fun x hx => ?_)
  . simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
    have hsym : e.symm (affMap a b c d tx ty x) = x := e.symm_apply_apply x
    rw [hsym]
    refine ⟨hx, ?_⟩
    have h0 : (affMap a b c d tx ty x) 0 = a * x 0 + b * x 1 + tx := rfl
    have h1 : (affMap a b c d tx ty x) 1 = c * x 0 + d * x 1 + ty := rfl
    rw [h0, h1] at hlin
    change s * u0 * x 0 + s * u1 * x 1 = s * (r + -t0)
    dsimp only [u0, u1, t0]
    linear_combination s * hlin
  . simp only [Finset.mem_filter] at hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    have h0 : (e x) 0 = a * x 0 + b * x 1 + tx := rfl
    have h1 : (e x) 1 = c * x 0 + d * x 1 + ty := rfl
    rw [h0, h1]
    have hx' : s * (u0 * x 0 + u1 * x 1) = s * (r - t0) := by
      have := hx.2
      change s * u0 * x 0 + s * u1 * x 1 = s * (r + -t0) at this
      linear_combination this
    have hcancel := mul_left_cancel₀ hs hx'
    dsimp only [u0, u1, t0] at hcancel
    linear_combination hcancel
private def sortedPtsOfSet (E : Finset F2) : List Nat :=
  (List.range 25).filter fun p => decide (f2OfNat p ∈ E)
private lemma mem_sortedPtsOfSet (E : Finset F2) (p : Nat) :
    p ∈ sortedPtsOfSet E ↔ p < 25 /\ f2OfNat p ∈ E := by
  unfold sortedPtsOfSet
  simp [List.mem_filter, List.mem_range]
private lemma sortedPtsOfSet_nodup (E : Finset F2) : (sortedPtsOfSet E).Nodup :=
  List.Nodup.filter _ List.nodup_range
private lemma sortedPtsOfSet_pairwise_lt (E : Finset F2) :
    (sortedPtsOfSet E).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
private lemma pair_zero_apply (a b : ZMod 5) : pair a b 0 = a := rfl
private lemma pair_one_apply (a b : ZMod 5) : pair a b 1 = b := rfl
private def rowOfSet (S : Finset F2) (i : ZMod 5) : Row5 :=
  (decide (pair i 0 ∈ S), decide (pair i 1 ∈ S), decide (pair i 2 ∈ S),
   decide (pair i 3 ∈ S), decide (pair i 4 ∈ S))
private def gridOfSet (S : Finset F2) : Grid5 :=
  (rowOfSet S 0, rowOfSet S 1, rowOfSet S 2, rowOfSet S 3, rowOfSet S 4)
private lemma pop5_eq_sum : ∀ b0 b1 b2 b3 b4 : Bool,
    pop5 b0 b1 b2 b3 b4 = b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 := by decide
private lemma sum_zmod5_eq (f : ZMod 5 -> Nat) :
    ∑ r : ZMod 5, f r = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [h5]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  omega
private lemma sum_zmod5_ite (P : ZMod 5 -> Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      pop5 (decide (P 0)) (decide (P 1)) (decide (P 2)) (decide (P 3)) (decide (P 4)) := by
  rw [pop5_eq_sum, Finset.card_filter, sum_zmod5_eq]
  simp [b2n]
private lemma lineCount_row (S : Finset F2) (i : ZMod 5) :
    lineCount S 1 0 i = rowPop (rowOfSet S i) := by
  unfold rowPop rowOfSet
  rw [← sum_zmod5_ite (fun j : ZMod 5 => pair i j ∈ S)]
  unfold lineCount
  refine Finset.card_bij (fun x _ => x 1) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun j hj => ?_)
  . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx0 : x 0 = i := by simpa using hx.2
    rw [← hx0, pair_eta]; exact hx.1
  . simp only [Finset.mem_filter] at hx hy
    have hx0 : x 0 = i := by simpa using hx.2
    have hy0 : y 0 = i := by simpa using hy.2
    funext k; fin_cases k
    . exact hx0.trans hy0.symm
    . exact hxy
  . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨pair i j, Finset.mem_filter.mpr ⟨hj, by simp [pair]⟩, rfl⟩
private lemma lineCount_slope (S : Finset F2) (m j : ZMod 5) :
    lineCount S m 1 j =
      pop5 (decide (pair 0 j ∈ S)) (decide (pair 1 (j - m) ∈ S))
        (decide (pair 2 (j - 2 * m) ∈ S)) (decide (pair 3 (j - 3 * m) ∈ S))
        (decide (pair 4 (j - 4 * m) ∈ S)) := by
  have hsum := sum_zmod5_ite (fun i : ZMod 5 => pair i (j - m * i) ∈ S)
  have h0 : j - m * 0 = j := by ring
  have h1 : j - m * 1 = j - m := by ring
  have h2 : j - m * 2 = j - 2 * m := by ring
  have h3 : j - m * 3 = j - 3 * m := by ring
  have h4 : j - m * 4 = j - 4 * m := by ring
  rw [h0, h1, h2, h3, h4] at hsum
  rw [← hsum]
  unfold lineCount
  refine Finset.card_bij (fun x _ => x 0) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun i hi => ?_)
  . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx1 : j - m * x 0 = x 1 := by linear_combination -hx.2
    rw [hx1, pair_eta]; exact hx.1
  . simp only [Finset.mem_filter] at hx hy
    funext k; fin_cases k
    . exact hxy
    . change x 1 = y 1; linear_combination hx.2 - hy.2 - m * hxy
  . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨pair i (j - m * i), Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
    change m * i + 1 * (j - m * i) = j; ring
private lemma dirCounts_0_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 0 =
      (lineCount S 1 0 0, lineCount S 1 0 1, lineCount S 1 0 2, lineCount S 1 0 3, lineCount S 1 0 4) := by
  simp [dirCounts, rowCounts, gridOfSet, lineCount_row]
private lemma dirCounts_1_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 1 =
      (lineCount S 0 1 0, lineCount S 0 1 1, lineCount S 0 1 2, lineCount S 0 1 3, lineCount S 0 1 4) := by
  simp [dirCounts, colCounts, gridOfSet, rowOfSet, lineCount_slope]
private lemma dirCounts_2_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 2 =
      (lineCount S 1 1 0, lineCount S 1 1 1, lineCount S 1 1 2, lineCount S 1 1 3, lineCount S 1 1 4) := by
  have hm0 : (0 : ZMod 5) - 1 = 4 /\ (0 : ZMod 5) - 2 * 1 = 3 /\ (0 : ZMod 5) - 3 * 1 = 2 /\ (0 : ZMod 5) - 4 * 1 = 1 := by decide
  have hm1 : (1 : ZMod 5) - 1 = 0 /\ (1 : ZMod 5) - 2 * 1 = 4 /\ (1 : ZMod 5) - 3 * 1 = 3 /\ (1 : ZMod 5) - 4 * 1 = 2 := by decide
  have hm2 : (2 : ZMod 5) - 1 = 1 /\ (2 : ZMod 5) - 2 * 1 = 0 /\ (2 : ZMod 5) - 3 * 1 = 4 /\ (2 : ZMod 5) - 4 * 1 = 3 := by decide
  have hm3 : (3 : ZMod 5) - 1 = 2 /\ (3 : ZMod 5) - 2 * 1 = 1 /\ (3 : ZMod 5) - 3 * 1 = 0 /\ (3 : ZMod 5) - 4 * 1 = 4 := by decide
  have hm4 : (4 : ZMod 5) - 1 = 3 /\ (4 : ZMod 5) - 2 * 1 = 2 /\ (4 : ZMod 5) - 3 * 1 = 1 /\ (4 : ZMod 5) - 4 * 1 = 0 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]
private lemma dirCounts_3_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 3 =
      (lineCount S 1 3 0, lineCount S 1 3 3, lineCount S 1 3 1, lineCount S 1 3 4, lineCount S 1 3 2) := by
  have hsc : ∀ j : ZMod 5, lineCount S 1 3 (3 * j) = lineCount S 2 1 j := fun j => by
    have h := lineCount_scale S 3 2 1 j (by decide)
    have h32 : (3 : ZMod 5) * 2 = 1 := by decide
    have h31 : (3 : ZMod 5) * 1 = 3 := by decide
    rwa [h32, h31] at h
  have h0 : lineCount S 1 3 0 = lineCount S 2 1 0 := by simpa using hsc 0
  have h1 : lineCount S 1 3 3 = lineCount S 2 1 1 := by simpa using hsc 1
  have h2 : lineCount S 1 3 1 = lineCount S 2 1 2 := by
    have := hsc 2; rwa [show (3 : ZMod 5) * 2 = 1 by decide] at this
  have h3 : lineCount S 1 3 4 = lineCount S 2 1 3 := by
    have := hsc 3; rwa [show (3 : ZMod 5) * 3 = 4 by decide] at this
  have h4 : lineCount S 1 3 2 = lineCount S 2 1 4 := by
    have := hsc 4; rwa [show (3 : ZMod 5) * 4 = 2 by decide] at this
  rw [h0, h1, h2, h3, h4]
  have hm0 : (0 : ZMod 5) - 2 = 3 /\ (0 : ZMod 5) - 2 * 2 = 1 /\ (0 : ZMod 5) - 3 * 2 = 4 /\ (0 : ZMod 5) - 4 * 2 = 2 := by decide
  have hm1 : (1 : ZMod 5) - 2 = 4 /\ (1 : ZMod 5) - 2 * 2 = 2 /\ (1 : ZMod 5) - 3 * 2 = 0 /\ (1 : ZMod 5) - 4 * 2 = 3 := by decide
  have hm2 : (2 : ZMod 5) - 2 = 0 /\ (2 : ZMod 5) - 2 * 2 = 3 /\ (2 : ZMod 5) - 3 * 2 = 1 /\ (2 : ZMod 5) - 4 * 2 = 4 := by decide
  have hm3 : (3 : ZMod 5) - 2 = 1 /\ (3 : ZMod 5) - 2 * 2 = 4 /\ (3 : ZMod 5) - 3 * 2 = 2 /\ (3 : ZMod 5) - 4 * 2 = 0 := by decide
  have hm4 : (4 : ZMod 5) - 2 = 2 /\ (4 : ZMod 5) - 2 * 2 = 0 /\ (4 : ZMod 5) - 3 * 2 = 3 /\ (4 : ZMod 5) - 4 * 2 = 1 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]
private lemma dirCounts_4_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 4 =
      (lineCount S 1 2 0, lineCount S 1 2 2, lineCount S 1 2 4, lineCount S 1 2 1, lineCount S 1 2 3) := by
  have hsc : ∀ j : ZMod 5, lineCount S 1 2 (2 * j) = lineCount S 3 1 j := fun j => by
    have h := lineCount_scale S 2 3 1 j (by decide)
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    have h21 : (2 : ZMod 5) * 1 = 2 := by decide
    rwa [h23, h21] at h
  have h0 : lineCount S 1 2 0 = lineCount S 3 1 0 := by simpa using hsc 0
  have h1 : lineCount S 1 2 2 = lineCount S 3 1 1 := by simpa using hsc 1
  have h2 : lineCount S 1 2 4 = lineCount S 3 1 2 := by
    have := hsc 2; rwa [show (2 : ZMod 5) * 2 = 4 by decide] at this
  have h3 : lineCount S 1 2 1 = lineCount S 3 1 3 := by
    have := hsc 3; rwa [show (2 : ZMod 5) * 3 = 1 by decide] at this
  have h4 : lineCount S 1 2 3 = lineCount S 3 1 4 := by
    have := hsc 4; rwa [show (2 : ZMod 5) * 4 = 3 by decide] at this
  rw [h0, h1, h2, h3, h4]
  have hm0 : (0 : ZMod 5) - 3 = 2 /\ (0 : ZMod 5) - 2 * 3 = 4 /\ (0 : ZMod 5) - 3 * 3 = 1 /\ (0 : ZMod 5) - 4 * 3 = 3 := by decide
  have hm1 : (1 : ZMod 5) - 3 = 3 /\ (1 : ZMod 5) - 2 * 3 = 0 /\ (1 : ZMod 5) - 3 * 3 = 2 /\ (1 : ZMod 5) - 4 * 3 = 4 := by decide
  have hm2 : (2 : ZMod 5) - 3 = 4 /\ (2 : ZMod 5) - 2 * 3 = 1 /\ (2 : ZMod 5) - 3 * 3 = 3 /\ (2 : ZMod 5) - 4 * 3 = 0 := by decide
  have hm3 : (3 : ZMod 5) - 3 = 0 /\ (3 : ZMod 5) - 2 * 3 = 2 /\ (3 : ZMod 5) - 3 * 3 = 4 /\ (3 : ZMod 5) - 4 * 3 = 1 := by decide
  have hm4 : (4 : ZMod 5) - 3 = 1 /\ (4 : ZMod 5) - 2 * 3 = 3 /\ (4 : ZMod 5) - 3 * 3 = 0 /\ (4 : ZMod 5) - 4 * 3 = 2 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]
private lemma dirCounts_5_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 5 =
      (lineCount S 1 4 0, lineCount S 1 4 4, lineCount S 1 4 3, lineCount S 1 4 2, lineCount S 1 4 1) := by
  have hsc : ∀ j : ZMod 5, lineCount S 1 4 (4 * j) = lineCount S 4 1 j := fun j => by
    have h := lineCount_scale S 4 4 1 j (by decide)
    have h44 : (4 : ZMod 5) * 4 = 1 := by decide
    have h41 : (4 : ZMod 5) * 1 = 4 := by decide
    rwa [h44, h41] at h
  have h0 : lineCount S 1 4 0 = lineCount S 4 1 0 := by simpa using hsc 0
  have h1 : lineCount S 1 4 4 = lineCount S 4 1 1 := by simpa using hsc 1
  have h2 : lineCount S 1 4 3 = lineCount S 4 1 2 := by
    have := hsc 2; rwa [show (4 : ZMod 5) * 2 = 3 by decide] at this
  have h3 : lineCount S 1 4 2 = lineCount S 4 1 3 := by
    have := hsc 3; rwa [show (4 : ZMod 5) * 3 = 2 by decide] at this
  have h4 : lineCount S 1 4 1 = lineCount S 4 1 4 := by
    have := hsc 4; rwa [show (4 : ZMod 5) * 4 = 1 by decide] at this
  rw [h0, h1, h2, h3, h4]
  have hm0 : (0 : ZMod 5) - 4 = 1 /\ (0 : ZMod 5) - 2 * 4 = 2 /\ (0 : ZMod 5) - 3 * 4 = 3 /\ (0 : ZMod 5) - 4 * 4 = 4 := by decide
  have hm1 : (1 : ZMod 5) - 4 = 2 /\ (1 : ZMod 5) - 2 * 4 = 3 /\ (1 : ZMod 5) - 3 * 4 = 4 /\ (1 : ZMod 5) - 4 * 4 = 0 := by decide
  have hm2 : (2 : ZMod 5) - 4 = 3 /\ (2 : ZMod 5) - 2 * 4 = 4 /\ (2 : ZMod 5) - 3 * 4 = 0 /\ (2 : ZMod 5) - 4 * 4 = 1 := by decide
  have hm3 : (3 : ZMod 5) - 4 = 4 /\ (3 : ZMod 5) - 2 * 4 = 0 /\ (3 : ZMod 5) - 3 * 4 = 1 /\ (3 : ZMod 5) - 4 * 4 = 2 := by decide
  have hm4 : (4 : ZMod 5) - 4 = 0 /\ (4 : ZMod 5) - 2 * 4 = 1 /\ (4 : ZMod 5) - 3 * 4 = 2 /\ (4 : ZMod 5) - 4 * 4 = 3 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]
private lemma lineCount_sum_univ (S : Finset F2) (a b : ZMod 5) :
    ∑ r : ZMod 5, lineCount S a b r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  . congr 1; ext x; simp
  . intro r1 _ r2 _ hne
    exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
      hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
private lemma gridPop_ofSet (S : Finset F2) : gridPop (gridOfSet S) = S.card := by
  rw [← lineCount_sum_univ S 1 0, sum_zmod5_eq]
  unfold gridPop gridOfSet
  simp only [← lineCount_row]
private lemma rowAny_iff_pos : ∀ r : Row5, rowAny r = true ↔ 0 < rowPop r := by decide
private lemma gridNonempty_iff_pop_pos (G : Grid5) :
    gridNonempty G = true ↔ 0 < gridPop G := by
  unfold gridNonempty gridPop
  simp only [Bool.or_eq_true, rowAny_iff_pos]
  omega
private lemma gridNonempty_ofSet (S : Finset F2) :
    gridNonempty (gridOfSet S) = true ↔ S.Nonempty := by
  rw [gridNonempty_iff_pop_pos, gridPop_ofSet, Finset.card_pos]
private lemma nz5_perm_3 (a b c d e : Nat) :
    nz5 (a, d, b, e, c) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma nz5_perm_2 (a b c d e : Nat) :
    nz5 (a, c, e, b, d) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma nz5_perm_4 (a b c d e : Nat) :
    nz5 (a, e, d, c, b) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma cntEq5_perm_3 (k a b c d e : Nat) :
    cntEq5 k (a, d, b, e, c) = cntEq5 k (a, b, c, d, e) := by
  unfold cntEq5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma cntEq5_perm_2 (k a b c d e : Nat) :
    cntEq5 k (a, c, e, b, d) = cntEq5 k (a, b, c, d, e) := by
  unfold cntEq5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma cntEq5_perm_4 (k a b c d e : Nat) :
    cntEq5 k (a, e, d, c, b) = cntEq5 k (a, b, c, d, e) := by
  unfold cntEq5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma nz5_lineCount (S : Finset F2) (a b : ZMod 5) :
    nz5 (lineCount S a b 0, lineCount S a b 1, lineCount S a b 2, lineCount S a b 3, lineCount S a b 4) =
      (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S a b r).card := by
  rw [sum_zmod5_ite (fun r : ZMod 5 => 0 < lineCount S a b r)]
  rfl
private lemma cntEq5_lineCount (S : Finset F2) (a b : ZMod 5) (k : Nat) :
    cntEq5 k (lineCount S a b 0, lineCount S a b 1, lineCount S a b 2, lineCount S a b 3, lineCount S a b 4) =
      (Finset.univ.filter fun r : ZMod 5 => lineCount S a b r = k).card := by
  rw [sum_zmod5_ite (fun r : ZMod 5 => lineCount S a b r = k)]
  unfold cntEq5
  have heq : ∀ r : ZMod 5, (lineCount S a b r == k) = decide (lineCount S a b r = k) := fun r => by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  simp only [heq]
private lemma gridNoTwoEmpty_ofSet (S : Finset F2)
    (hNo2 : ∀ a b : ZMod 5, (a ≠ 0 \/ b ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S a b r).card) :
    gridNoTwoEmpty (gridOfSet S) = true := by
  have h0 : nz5 (dirCounts (gridOfSet S) 0) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 0 r).card := by
    rw [dirCounts_0_ofSet, nz5_lineCount]
  have h1 : nz5 (dirCounts (gridOfSet S) 1) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 0 1 r).card := by
    rw [dirCounts_1_ofSet, nz5_lineCount]
  have h2 : nz5 (dirCounts (gridOfSet S) 2) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 1 r).card := by
    rw [dirCounts_2_ofSet, nz5_lineCount]
  have h3 : nz5 (dirCounts (gridOfSet S) 3) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 3 r).card := by
    rw [dirCounts_3_ofSet, nz5_perm_3, nz5_lineCount]
  have h4 : nz5 (dirCounts (gridOfSet S) 4) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 2 r).card := by
    rw [dirCounts_4_ofSet, nz5_perm_2, nz5_lineCount]
  have h5 : nz5 (dirCounts (gridOfSet S) 5) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 4 r).card := by
    rw [dirCounts_5_ofSet, nz5_perm_4, nz5_lineCount]
  unfold gridNoTwoEmpty
  rw [h0, h1, h2, h3, h4, h5]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hNo2 1 0 (Or.inl (by decide)), hNo2 0 1 (Or.inr (by decide))⟩,
    hNo2 1 1 (Or.inl (by decide))⟩, hNo2 1 3 (Or.inl (by decide))⟩,
    hNo2 1 2 (Or.inl (by decide))⟩, hNo2 1 4 (Or.inl (by decide))⟩
private lemma rowRot_ofSet (S : Finset F2) (i : ZMod 5) (dy : Nat) (hdy : dy < 5) :
    rowRot (rowOfSet S i) dy =
      (decide (pair i (0 + (dy : ZMod 5)) ∈ S), decide (pair i (1 + (dy : ZMod 5)) ∈ S),
       decide (pair i (2 + (dy : ZMod 5)) ∈ S), decide (pair i (3 + (dy : ZMod 5)) ∈ S),
       decide (pair i (4 + (dy : ZMod 5)) ∈ S)) := by
  have ha0 : (0 : ZMod 5) + 0 = 0 /\ (1 : ZMod 5) + 0 = 1 /\ (2 : ZMod 5) + 0 = 2 /\ (3 : ZMod 5) + 0 = 3 /\ (4 : ZMod 5) + 0 = 4 := by decide
  have ha1 : (0 : ZMod 5) + 1 = 1 /\ (1 : ZMod 5) + 1 = 2 /\ (2 : ZMod 5) + 1 = 3 /\ (3 : ZMod 5) + 1 = 4 /\ (4 : ZMod 5) + 1 = 0 := by decide
  have ha2 : (0 : ZMod 5) + 2 = 2 /\ (1 : ZMod 5) + 2 = 3 /\ (2 : ZMod 5) + 2 = 4 /\ (3 : ZMod 5) + 2 = 0 /\ (4 : ZMod 5) + 2 = 1 := by decide
  have ha3 : (0 : ZMod 5) + 3 = 3 /\ (1 : ZMod 5) + 3 = 4 /\ (2 : ZMod 5) + 3 = 0 /\ (3 : ZMod 5) + 3 = 1 /\ (4 : ZMod 5) + 3 = 2 := by decide
  have ha4 : (0 : ZMod 5) + 4 = 4 /\ (1 : ZMod 5) + 4 = 0 /\ (2 : ZMod 5) + 4 = 1 /\ (3 : ZMod 5) + 4 = 2 /\ (4 : ZMod 5) + 4 = 3 := by decide
  interval_cases dy <;>
    simp only [rowRot, rowOfSet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ha0, ha1, ha2, ha3, ha4]
private lemma rowAnd_shift_ofSet (S : Finset F2) (i i' dx dy : ZMod 5) (hi : i + dx = i') :
    rowAnd (rowOfSet S i)
      (decide (pair i' (0 + dy) ∈ S), decide (pair i' (1 + dy) ∈ S),
       decide (pair i' (2 + dy) ∈ S), decide (pair i' (3 + dy) ∈ S),
       decide (pair i' (4 + dy) ∈ S)) =
    rowOfSet (shiftSet S (pair dx dy)) i := by
  subst hi
  have heq : ∀ j : ZMod 5,
      (decide (pair i j ∈ S) && decide (pair (i + dx) (j + dy) ∈ S)) =
      decide (pair i j ∈ shiftSet S (pair dx dy)) := by
    intro j
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    simp only [shiftSet, Finset.mem_filter, pair_add]
  simp only [rowAnd, rowOfSet, heq]
private lemma gridShiftAnd_ofSet (S : Finset F2) (dx dy : Nat) (hdx : dx < 5) (hdy : dy < 5) :
    gridShiftAnd (gridOfSet S) dx dy = gridOfSet (shiftSet S (pair (dx : ZMod 5) (dy : ZMod 5))) := by
  interval_cases dx <;>
    simp only [gridShiftAnd, gridRotRows, gridOfSet, rowRot_ofSet _ _ dy hdy,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  . rw [rowAnd_shift_ofSet S 0 0 0 dy (by decide), rowAnd_shift_ofSet S 1 1 0 dy (by decide),
      rowAnd_shift_ofSet S 2 2 0 dy (by decide), rowAnd_shift_ofSet S 3 3 0 dy (by decide),
      rowAnd_shift_ofSet S 4 4 0 dy (by decide)]
  . rw [rowAnd_shift_ofSet S 0 1 1 dy (by decide), rowAnd_shift_ofSet S 1 2 1 dy (by decide),
      rowAnd_shift_ofSet S 2 3 1 dy (by decide), rowAnd_shift_ofSet S 3 4 1 dy (by decide),
      rowAnd_shift_ofSet S 4 0 1 dy (by decide)]
  . rw [rowAnd_shift_ofSet S 0 2 2 dy (by decide), rowAnd_shift_ofSet S 1 3 2 dy (by decide),
      rowAnd_shift_ofSet S 2 4 2 dy (by decide), rowAnd_shift_ofSet S 3 0 2 dy (by decide),
      rowAnd_shift_ofSet S 4 1 2 dy (by decide)]
  . rw [rowAnd_shift_ofSet S 0 3 3 dy (by decide), rowAnd_shift_ofSet S 1 4 3 dy (by decide),
      rowAnd_shift_ofSet S 2 0 3 dy (by decide), rowAnd_shift_ofSet S 3 1 3 dy (by decide),
      rowAnd_shift_ofSet S 4 2 3 dy (by decide)]
  . rw [rowAnd_shift_ofSet S 0 4 4 dy (by decide), rowAnd_shift_ofSet S 1 0 4 dy (by decide),
      rowAnd_shift_ofSet S 2 1 4 dy (by decide), rowAnd_shift_ofSet S 3 2 4 dy (by decide),
      rowAnd_shift_ofSet S 4 3 4 dy (by decide)]
private lemma rowSet_ofSet (S : Finset F2) (i : ZMod 5) (j : Nat) (hj : j < 5) :
    rowSet (rowOfSet S i) j = rowOfSet (insert (pair i (j : ZMod 5)) S) i := by
  have hmem : ∀ a b : ZMod 5,
      decide (pair i a ∈ insert (pair i b) S) = (decide (a = b) || decide (pair i a ∈ S)) := by
    intro a b
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
      Finset.mem_insert]
    constructor
    . rintro (heq | hm)
      . left; have := congrFun heq 1; simpa [pair] using this
      . exact Or.inr hm
    . rintro (rfl | hm)
      . exact Or.inl rfl
      . exact Or.inr hm
  have hne : ∀ a b : ZMod 5, a ≠ b -> decide (a = b) = false := fun a b h => decide_eq_false h
  interval_cases j <;>
    simp only [rowSet, rowOfSet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hmem]
  . rw [hne 1 0 (by decide), hne 2 0 (by decide), hne 3 0 (by decide), hne 4 0 (by decide)]; simp
  . rw [hne 0 1 (by decide), hne 2 1 (by decide), hne 3 1 (by decide), hne 4 1 (by decide)]; simp
  . rw [hne 0 2 (by decide), hne 1 2 (by decide), hne 3 2 (by decide), hne 4 2 (by decide)]; simp
  . rw [hne 0 3 (by decide), hne 1 3 (by decide), hne 2 3 (by decide), hne 4 3 (by decide)]; simp
  . rw [hne 0 4 (by decide), hne 1 4 (by decide), hne 2 4 (by decide), hne 3 4 (by decide)]; simp
private lemma rowOfSet_insert_ne (S : Finset F2) (i i' j : ZMod 5) (hne : i ≠ i') :
    rowOfSet (insert (pair i' j) S) i = rowOfSet S i := by
  have hmem : ∀ a : ZMod 5,
      decide (pair i a ∈ insert (pair i' j) S) = decide (pair i a ∈ S) := by
    intro a
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Finset.mem_insert]
    constructor
    . rintro (heq | hm)
      . exfalso; apply hne; have := congrFun heq 0; simpa [pair] using this
      . exact hm
    . exact Or.inr
  simp only [rowOfSet, hmem]
private lemma gridSet_ofSet (S : Finset F2) (p : Nat) (hp : p < 25) :
    gridSet (gridOfSet S) p = gridOfSet (insert (f2OfNat p) S) := by
  have hd : p / 5 < 5 := by omega
  have hm : p % 5 < 5 := Nat.mod_lt p (by decide)
  have hrow := rowSet_ofSet S ((p / 5 : Nat) : ZMod 5) (p % 5) hm
  unfold gridSet gridOfSet f2OfNat
  generalize hq : p / 5 = q at hd hrow ⊢
  interval_cases q <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hrow ⊢ <;>
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    first | exact hrow | exact (rowOfSet_insert_ne _ _ _ _ (by decide)).symm
private lemma lineCount_affImage_mapRow (S : Finset F2) (a b c d r0 s : ZMod 5)
    (hs : s ≠ 0) (hdet : (s * a) * d - (s * b) * c ≠ 0) (r : ZMod 5) :
    lineCount (affImage (s * a) (s * b) c d (-s * r0) 0 S) 1 0 (s * (r - r0)) =
      lineCount S a b r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := affEquiv (s * a) (s * b) c d (-s * r0) 0 hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_) (fun _ _ _ _ h => e.symm.injective h)
    (fun x hx => ⟨e x, ?_, e.symm_apply_apply x⟩)
  . simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
    have hs' : e.symm (affMap (s * a) (s * b) c d (-s * r0) 0 x) = x := e.symm_apply_apply x
    rw [hs']; refine ⟨hx, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0) at hlin
    have hmul : s * (a * x 0 + b * x 1) = s * r := by linear_combination hlin
    exact mul_left_cancel₀ hs hmul
  . simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0)
    linear_combination s * hx.2
private lemma gridOfSet_eq_base_plus_rest (S B : Finset F2)
    (hB_sub : ∀ x ∈ B, x 0 = 0 \/ x 0 = 1)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) -> (x ∈ S ↔ x ∈ B)) :
    ∃ rest : List Nat,
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, 10 <= p /\ p < 25) ∧
      rest.length + B.card = S.card ∧
      gridOfSet S = rest.foldl gridSet (gridOfSet B) := by
  let rest := (sortedPtsOfSet S).filter (fun p => !(p < 10))
  have hrest_pw : rest.Pairwise (· < ·) := (sortedPtsOfSet_pairwise_lt S).filter _
  have hrest_bd : ∀ p ∈ rest, 10 <= p /\ p < 25 := by
    intro p hp
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    exact ⟨by omega, hp.1.1⟩
  have hB_eq : B = S.filter (fun x => x 0 = 0 \/ x 0 = 1) := by
    ext x; simp only [Finset.mem_filter]
    constructor
    . intro hx; exact ⟨(hmatch x (hB_sub x hx)).mpr hx, hB_sub x hx⟩
    . rintro ⟨hxS, hx01⟩; exact (hmatch x hx01).mp hxS
  have hR_set : setOfPts rest = S.filter (fun x => ¬(x 0 = 0 \/ x 0 = 1)) := by
    ext x
    rw [mem_setOfPts_iff rest (fun p hp => (hrest_bd p hp).2) x]
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, f2OfNat_natOfF2, natOfF2_lt, true_and,
      Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_filter]
    have hlt10 : natOfF2 x < 10 ↔ x 0 = 0 \/ x 0 = 1 := by
      have h : ∀ a b : ZMod 5, 5 * a.val + b.val < 10 ↔ a = 0 \/ a = 1 := by decide
      exact h (x 0) (x 1)
    rw [hlt10]
  have hdisj : Disjoint B (setOfPts rest) := by
    rw [hB_eq, hR_set, Finset.disjoint_left]
    intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : B ∪ setOfPts rest = S := by
    rw [hB_eq, hR_set]; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hrest_card : (setOfPts rest).card = rest.length := by
    unfold setOfPts
    have hnd : (rest.map f2OfNat).Nodup := by
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) ((sortedPtsOfSet_nodup S).filter _)
      have := congrArg natOfF2 hab
      rwa [natOfF2_f2OfNat a (hrest_bd a ha).2, natOfF2_f2OfNat b (hrest_bd b hb).2] at this
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hlen : rest.length + B.card = S.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hrest_card] at this; omega
  have hfold : ∀ (l : List Nat) (T : Finset F2), (∀ p ∈ l, p < 25) →
      l.foldl gridSet (gridOfSet T) = gridOfSet (T ∪ setOfPts l) := by
    intro l
    induction l with
    | nil => intro T _; simp [setOfPts]
    | cons a l ih =>
      intro T hl
      simp only [List.foldl_cons]
      rw [gridSet_ofSet T a (hl a (List.mem_cons_self ..)),
        ih (insert (f2OfNat a) T) (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
      congr 1; ext x; simp [setOfPts]
  refine ⟨rest, hrest_pw, hrest_bd, hlen, ?_⟩
  rw [hfold rest B (fun p hp => (hrest_bd p hp).2), hunion]
private lemma filter_nonempty_of_hDiff (ψ : F2 -> ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0) :
    let G := gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)
    gridNonempty (gridShiftAnd G 0 1) = true /\ gridNonempty (gridShiftAnd G 0 2) = true ∧
    gridNonempty (gridShiftAnd G 1 0) = true /\ gridNonempty (gridShiftAnd G 1 1) = true ∧
    gridNonempty (gridShiftAnd G 1 2) = true /\ gridNonempty (gridShiftAnd G 1 3) = true ∧
    gridNonempty (gridShiftAnd G 1 4) = true /\ gridNonempty (gridShiftAnd G 2 0) = true ∧
    gridNonempty (gridShiftAnd G 2 1) = true /\ gridNonempty (gridShiftAnd G 2 2) = true ∧
    gridNonempty (gridShiftAnd G 2 3) = true /\ gridNonempty (gridShiftAnd G 2 4) = true := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hne : ∀ dx dy : Nat, dx < 5 -> dy < 5 -> pair (dx : ZMod 5) (dy : ZMod 5) ≠ 0 →
      gridNonempty (gridShiftAnd (gridOfSet S) dx dy) = true := by
    intro dx dy hdx hdy hnz
    rw [gridShiftAnd_ofSet S dx dy hdx hdy, gridNonempty_ofSet]
    rcases hDiff (pair (dx : ZMod 5) (dy : ZMod 5)) hnz with ⟨x, hx1, hx2⟩
    exact ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩⟩
  refine ⟨hne 0 1 (by decide) (by decide) (by decide), hne 0 2 (by decide) (by decide) (by decide),
    hne 1 0 (by decide) (by decide) (by decide), hne 1 1 (by decide) (by decide) (by decide),
    hne 1 2 (by decide) (by decide) (by decide), hne 1 3 (by decide) (by decide) (by decide),
    hne 1 4 (by decide) (by decide) (by decide), hne 2 0 (by decide) (by decide) (by decide),
    hne 2 1 (by decide) (by decide) (by decide), hne 2 2 (by decide) (by decide) (by decide),
    hne 2 3 (by decide) (by decide) (by decide), hne 2 4 (by decide) (by decide) (by decide)⟩
private def l1Pts : List (List Nat) := []
private def l1P1000 : List Nat := []
private def l2Pts : List (List Nat) := [bP0,bP1,bP2,bP3,bP4,bP5]
private def l2P1000 : List Nat := [175,145,175,165,175,175]
private def checkOneShiftWit (G : Grid5) (p1000 : List Nat) (k : Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  match ws.find? (fun e => e.1 == k) with
  | none => false
  | some (_, lidTp, pack) =>
    let tp := lidTp % 2; let lid := lidTp / 2
    let a := pack % 5; let m := pack / 5
    let b := m % 5; let m := m / 5
    let c := m % 5; let m := m / 5
    let d := m % 5; let m := m / 5
    let tx := m % 5; let ty := m / 5
    let hs := halfShifts2.getD k (0, 0)
    detNat a b c d != 0 &&
    if tp == 0 then
      lid < 0 && getDNat p1000 k <= getDNat l1P1000 lid &&
      gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l1Pts.getD lid []))
    else
      lid < 6 && getDNat p1000 k <= getDNat l2P1000 lid &&
      gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l2Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  let ssq := gridSumSq G
  if 0 <= ssq && ssq <= 1414 then
    let scb := gridSumCube G
    if 11043 <= scb && scb <= 11066 then
      if gridClassifyH2 G == 3 && gridNoTwoEmpty G && gridFullDiff G then
        match ws with
        | [] => none
        | w :: rest =>
          let oid := w % 32
          let m := w / 32
          let a := m % 5; let m := m / 5
          let b := m % 5; let m := m / 5
          let c := m % 5; let m := m / 5
          let d := m % 5; let m := m / 5
          let tx := m % 5; let ty := m / 5
          if detNat a b c d != 0 && oid < 5 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
            some rest
          else none
      else some ws
    else some ws
  else some ws
private def checkLeafABC (a b cLo cLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun c =>
    runRange (fun d =>
      runRange (fun e =>
        let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH3 a) b) c) d) e
        stepGridLeaf G
      ) (d + 1) (24 - d)
    ) (c + 1) (24 - c)
  ) cLo cLen ws).isSome
private def checkLeafAB (a bLo bLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun b =>
    runRange (fun c =>
      runRange (fun d =>
        runRange (fun e =>
          let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH3 a) b) c) d) e
          stepGridLeaf G
        ) (d + 1) (24 - d)
      ) (c + 1) (24 - c)
    ) (b + 1) (24 - b)
  ) bLo bLen ws).isSome
private def checkLeafA (aLo aLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun a =>
    runRange (fun b =>
      runRange (fun c =>
        runRange (fun d =>
          runRange (fun e =>
            let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH3 a) b) c) d) e
            stepGridLeaf G
          ) (d + 1) (24 - d)
        ) (c + 1) (24 - c)
      ) (b + 1) (24 - b)
    ) (a + 1) (24 - a)
  ) aLo aLen ws).isSome
private def lw_0 : List Nat := []
private def lw_1 : List Nat := [214432,961,41282,41250,209632,1537]
private def lw_2 : List Nat := [962,81570,21121,417632,6432,81377]
private def lw_3 : List Nat := []
private def lw_4 : List Nat := [116032,61026,21506,41249,304032,61409]
private def lw_5 : List Nat := [21505,80993,412832,81378,1154,11232]
private def lw_6 : List Nat := [24131,32132,137731,231331,434531,125732]
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [12032,1346,81186,81569,408032,21089]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [61217,41281,318432,61442,21090,105632]
private def lw_11 : List Nat := [407232,81185,21313,16832,1538,80994]
private def lw_12 : List Nat := [136132,429731,232131,127331,333732,38531]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [41057,21122,61410,110432,61441,313632]
private def lw_15 : List Nat := [204832,1345,41474,41058,1153,219232]
private def lw_16 : List Nat := [439331,128131,33731,226531,229732,324132]
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [308832,115232,61025,21314,61218,41473]
private def lw_19 : List Nat := [335331,437732,325731,428132,336131,330531]
private def lw_20 : List Nat := []
private def lw_21 : List Nat := [130532,236931,26532,28931,132931,424931]
private def lw_22 : List Nat := []
private def lw_23 : List Nat := []
private def lw_24 : List Nat := []
private theorem ok_leaf_0 : checkLeafABC 10 11 12 3 lw_0 = true := by decide
private theorem ok_leaf_1 : checkLeafABC 10 11 15 10 lw_1 = true := by decide
private theorem ok_leaf_2 : checkLeafABC 10 12 13 6 lw_2 = true := by decide
private theorem ok_leaf_3 : checkLeafABC 10 12 19 6 lw_3 = true := by decide
private theorem ok_leaf_4 : checkLeafAB 10 13 1 lw_4 = true := by decide
private theorem ok_leaf_5 : checkLeafAB 10 14 1 lw_5 = true := by decide
private theorem ok_leaf_6 : checkLeafAB 10 15 4 lw_6 = true := by decide
private theorem ok_leaf_7 : checkLeafAB 10 19 6 lw_7 = true := by decide
private theorem ok_leaf_8 : checkLeafABC 11 12 13 6 lw_8 = true := by decide
private theorem ok_leaf_9 : checkLeafABC 11 12 19 6 lw_9 = true := by decide
private theorem ok_leaf_10 : checkLeafAB 11 13 1 lw_10 = true := by decide
private theorem ok_leaf_11 : checkLeafAB 11 14 1 lw_11 = true := by decide
private theorem ok_leaf_12 : checkLeafAB 11 15 4 lw_12 = true := by decide
private theorem ok_leaf_13 : checkLeafAB 11 19 6 lw_13 = true := by decide
private theorem ok_leaf_14 : checkLeafAB 12 13 1 lw_14 = true := by decide
private theorem ok_leaf_15 : checkLeafAB 12 14 1 lw_15 = true := by decide
private theorem ok_leaf_16 : checkLeafAB 12 15 4 lw_16 = true := by decide
private theorem ok_leaf_17 : checkLeafAB 12 19 6 lw_17 = true := by decide
private theorem ok_leaf_18 : checkLeafAB 13 14 1 lw_18 = true := by decide
private theorem ok_leaf_19 : checkLeafAB 13 15 4 lw_19 = true := by decide
private theorem ok_leaf_20 : checkLeafAB 13 19 6 lw_20 = true := by decide
private theorem ok_leaf_21 : checkLeafAB 14 15 4 lw_21 = true := by decide
private theorem ok_leaf_22 : checkLeafAB 14 19 6 lw_22 = true := by decide
private theorem ok_leaf_23 : checkLeafA 15 2 lw_23 = true := by decide
private theorem ok_leaf_24 : checkLeafA 17 8 lw_24 = true := by decide
private def setOfGrid (G : Grid5) : Finset F2 :=
  Finset.univ.filter fun x : F2 => gridGet G (x 0).val (x 1).val = true
private lemma rowGet_rowOfSet (S : Finset F2) (i : ZMod 5) (j : Nat) (hj : j < 5) :
    rowGet (rowOfSet S i) j = decide (pair i (j : ZMod 5) ∈ S) := by
  interval_cases j <;> rfl
private lemma gridGet_gridOfSet (S : Finset F2) (i j : Nat) (hi : i < 5) (hj : j < 5) :
    gridGet (gridOfSet S) i j = decide (pair (i : ZMod 5) (j : ZMod 5) ∈ S) := by
  interval_cases i <;> exact rowGet_rowOfSet S _ j hj
private lemma gridOfSet_setOfGrid (G : Grid5) : gridOfSet (setOfGrid G) = G := by
  have hrow : ∀ (r : Row5),
      (decide (rowGet r 0 = true), decide (rowGet r 1 = true),
       decide (rowGet r 2 = true), decide (rowGet r 3 = true),
       decide (rowGet r 4 = true)) = r := by decide
  have hmem : ∀ (a b : ZMod 5), pair a b ∈ setOfGrid G ↔ gridGet G a.val b.val = true := fun a b => by
    simp [setOfGrid, pair_zero_apply, pair_one_apply]
  rcases G with ⟨r0, r1, r2, r3, r4⟩
  unfold gridOfSet rowOfSet; simp only [hmem]
  exact Prod.ext (hrow r0) (Prod.ext (hrow r1) (Prod.ext (hrow r2) (Prod.ext (hrow r3) (hrow r4))))
private lemma card_setOfGrid (G : Grid5) : (setOfGrid G).card = gridPop G := by
  rw [← gridPop_ofSet, gridOfSet_setOfGrid]
private lemma setOfGrid_gridOfSet (S : Finset F2) : setOfGrid (gridOfSet S) = S := by
  ext x
  simp only [setOfGrid, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [gridGet_gridOfSet S (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)),
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pair_eta, decide_eq_true_eq]
private lemma gridOfPts_eq (pts : List Nat) (hlt : ∀ p ∈ pts, p < 25) :
    gridOfPts pts = gridOfSet (setOfPts pts) := by
  have hfold : ∀ (l : List Nat) (T : Finset F2), (∀ p ∈ l, p < 25) →
      l.foldl gridSet (gridOfSet T) = gridOfSet (T ∪ setOfPts l) := by
    intro l; induction l with
    | nil => intro T _; simp [setOfPts]
    | cons a l ih =>
      intro T hl
      simp only [List.foldl_cons]
      rw [gridSet_ofSet T a (hl a (List.mem_cons_self ..)),
        ih (insert (f2OfNat a) T) (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
      congr 1; ext x; simp [setOfPts]
  have hempty : gridEmpty = gridOfSet ∅ := by simp [gridEmpty, gridOfSet, rowOfSet, rowEmpty]
  unfold gridOfPts; rw [hempty, hfold pts ∅ hlt, Finset.empty_union]
private lemma setOfGrid_gridOfPts (pts : List Nat) (hlt : ∀ p ∈ pts, p < 25) :
    setOfGrid (gridOfPts pts) = setOfPts pts := by
  rw [gridOfPts_eq pts hlt, setOfGrid_gridOfSet]
private lemma rowAffSub_spec (a b c d tx ty x : Nat) (r : Row5) (T : Grid5)
    (h : rowAffSub a b c d tx ty r x T = true) (iy : Nat) (hiy : iy < 5)
    (hg : rowGet r iy = true) :
    gridGet T ((a * x + b * iy + tx) % 5) ((c * x + d * iy + ty) % 5) = true := by
  unfold rowAffSub at h; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  interval_cases iy <;> simp only [rowGet] at hg
  . simpa [Nat.mul_zero, Nat.add_zero] using h.1.1.1.1.resolve_left (by simp [hg])
  . simpa [Nat.mul_one] using h.1.1.1.2.resolve_left (by simp [hg])
  . simpa [Nat.mul_comm] using h.1.1.2.resolve_left (by simp [hg])
  . simpa [Nat.mul_comm] using h.1.2.resolve_left (by simp [hg])
  . simpa [Nat.mul_comm] using h.2.resolve_left (by simp [hg])
private lemma gridAffSubset_spec (a b c d tx ty : Nat) (E : Finset F2) (T : Grid5)
    (h : gridAffSubset a b c d tx ty (gridOfSet E) T = true) :
    affImage (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) E ⊆
      setOfGrid T := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  simp only [setOfGrid, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0val : ((affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 0).val =
      (a * (x 0).val + b * (x 1).val + tx) % 5 := by
    have : (affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 0 =
        (((a * (x 0).val + b * (x 1).val + tx : Nat)) : ZMod 5) := by
      change (a : ZMod 5) * x 0 + (b : ZMod 5) * x 1 + (tx : ZMod 5) = _; push_cast; simp
    rw [this, ZMod.val_natCast]
  have h1val : ((affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 1).val =
      (c * (x 0).val + d * (x 1).val + ty) % 5 := by
    have : (affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 1 =
        (((c * (x 0).val + d * (x 1).val + ty : Nat)) : ZMod 5) := by
      change (c : ZMod 5) * x 0 + (d : ZMod 5) * x 1 + (ty : ZMod 5) = _; push_cast; simp
    rw [this, ZMod.val_natCast]
  rw [h0val, h1val]
  have hx_mem : gridGet (gridOfSet E) (x 0).val (x 1).val = true := by
    rw [gridGet_gridOfSet E (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pair_eta, decide_eq_true_eq]; exact hx
  have hcheck : ∀ (G : Grid5) (ix iy : Nat), ix < 5 -> iy < 5 →
      gridAffSubset a b c d tx ty G T = true →
      gridGet G ix iy = true →
      gridGet T ((a * ix + b * iy + tx) % 5) ((c * ix + d * iy + ty) % 5) = true := by
    intro G ix iy hix hiy hab hget
    unfold gridAffSubset at hab; simp only [Bool.and_eq_true] at hab
    interval_cases ix <;> simp only [gridGet] at hget
    . exact rowAffSub_spec a b c d tx ty 0 G.1 T hab.1.1.1.1 iy hiy hget
    . exact rowAffSub_spec a b c d tx ty 1 G.2.1 T hab.1.1.1.2 iy hiy hget
    . exact rowAffSub_spec a b c d tx ty 2 G.2.2.1 T hab.1.1.2 iy hiy hget
    . exact rowAffSub_spec a b c d tx ty 3 G.2.2.2.1 T hab.1.2 iy hiy hget
    . exact rowAffSub_spec a b c d tx ty 4 G.2.2.2.2 T hab.2 iy hiy hget
  exact hcheck (gridOfSet E) (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)) h hx_mem
private lemma halfShifts2_spec : ∀ k : Fin 12,
    (halfShifts2.getD k.val (0, 0)).1 < 5 /\ (halfShifts2.getD k.val (0, 0)).2 < 5 ∧
    f2OfNat (getDNat halfShiftsNat k.val) =
      pair ((halfShifts2.getD k.val (0, 0)).1 : ZMod 5) ((halfShifts2.getD k.val (0, 0)).2 : ZMod 5) := by decide
private lemma l1_bound_of_idx (lid : Nat) (hlid : lid < 0)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l1Pts.getD lid [])) -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((getDNat l1P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | _ + 0 => omega
private lemma l2_bound_core (G : Grid5) (pts : List Nat) (p_num q_den S T step n p1000 : Nat)
    (LH LG : L2M) (hgrid : G = gridOfPts pts)
    (hmeta : (∀ p ∈ pts, p < 25) /\ step > 0 /\ q_den > 0 ∧
      (pairsList pts.length).length <= n * step /\ p1000 * q_den <= p_num * 1000)
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ j < n, h2cSlice pts p_num q_den S T LH LG (j * step) step = true)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid G -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((p1000 : ℝ) / 1000) * Aval g ^ 2 := by
  rcases hmeta with ⟨hlt, hstep, hq, hlen, hmul⟩
  have hset : setOfGrid G = setOfPts pts := by rw [hgrid]; exact setOfGrid_gridOfPts pts hlt
  have hallIJ : ∀ p0 < pts.length, ∀ p1, p0 <= p1 -> p1 < pts.length →
      h2c pts p_num q_den S T LH LG p0 p1 = true := by
    intro p0 hp0 p1 h01 hp1
    have hmem : (p0, p1) ∈ pairsList pts.length := (mem_pairsList_iff pts.length (p0, p1)).mpr ⟨h01, hp1⟩
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    have hj : k / step < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hk hlen)
    have hslice := hall (k / step) hj
    unfold h2cSlice at hslice; rw [List.all_eq_true] at hslice
    have hcm := Nat.mul_comm (k / step) step
    have hdm := Nat.div_add_mod k step
    have hmod := Nat.mod_lt k hstep
    have hk' : k % step < (((pairsList pts.length).drop (k / step * step)).take step).length := by
      simp only [List.length_take, List.length_drop]; omega
    have heq : (((pairsList pts.length).drop (k / step * step)).take step)[k % step]'hk' = (p0, p1) := by
      rw [List.getElem_take, List.getElem_drop, ← hget]; congr 1; omega
    have hres := hslice _ (List.getElem_mem hk')
    rwa [heq] at hres
  have hb := spHerm2_of_allIJ pts p_num q_den S T LH LG hsort hallIJ g (fun x hx => hg x (by rwa [hset]))
  have hq_pos : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq
  have hrat : ((p1000 : ℝ) / 1000) <= ((p_num : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hmul
  have hA2 : 0 <= Aval g ^ 2 := sq_nonneg _; nlinarith
private lemma l2_bound_of_idx (lid : Nat) (hlid : lid < 6)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l2Pts.getD lid [])) -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((getDNat l2P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero] at hg ⊢
    exact l2_bound_core (gridOfPts bP0) bP0 7 40 32 8 7 4 175 bH0 bG0 rfl (by decide) ok2s_0
      (fun j hj => match j with
      | 0 => ok2_0_0
      | 1 => ok2_0_1
      | 2 => ok2_0_2
      | 3 => ok2_0_3
      | _ + 4 => by omega) g hg
  | 1 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP1) bP1 29 200 16 8 7 4 145 bH1 bG1 rfl (by decide) ok2s_1
      (fun j hj => match j with
      | 0 => ok2_1_0
      | 1 => ok2_1_1
      | 2 => ok2_1_2
      | 3 => ok2_1_3
      | _ + 4 => by omega) g hg
  | 2 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP2) bP2 7 40 32 8 7 3 175 bH2 bG2 rfl (by decide) ok2s_2
      (fun j hj => match j with
      | 0 => ok2_2_0
      | 1 => ok2_2_1
      | 2 => ok2_2_2
      | _ + 3 => by omega) g hg
  | 3 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP3) bP3 33 200 32 8 7 4 165 bH3 bG3 rfl (by decide) ok2s_3
      (fun j hj => match j with
      | 0 => ok2_3_0
      | 1 => ok2_3_1
      | 2 => ok2_3_2
      | 3 => ok2_3_3
      | _ + 4 => by omega) g hg
  | 4 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP4) bP4 7 40 16 32 7 3 175 bH4 bG4 rfl (by decide) ok2s_4
      (fun j hj => match j with
      | 0 => ok2_4_0
      | 1 => ok2_4_1
      | 2 => ok2_4_2
      | _ + 3 => by omega) g hg
  | 5 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP5) bP5 7 40 32 8 7 3 175 bH5 bG5 rfl (by decide) ok2s_5
      (fun j hj => match j with
      | 0 => ok2_5_0
      | 1 => ok2_5_1
      | 2 => ok2_5_2
      | _ + 3 => by omega) g hg
  | _ + 6 => omega
private lemma shiftWits_sound (pts p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat))
    (hchk : checkShiftWits (gridOfPts pts) p1000 a4 ws = true)
    (ψ : F2 -> ℂ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = gridOfPts pts) :
    ∀ k < 12, getDNat a4 k > 0 →
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat p1000 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := by
  intro k hk hpos
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have h1 := (allRangeBool_iff 12 0 _).mp hchk k (Nat.zero_le _) hk
  have ha_ne : (getDNat a4 k == 0) = false := beq_false_of_ne (by omega)
  rw [if_neg (by rw [ha_ne]; decide)] at h1
  unfold checkOneShiftWit at h1
  cases hfind : ws.find? (fun e => e.1 == k) with
  | none => rw [hfind] at h1; cases h1
  | some e =>
    rcases e with ⟨k', lidTp, pack⟩
    rw [hfind] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    rcases h1 with ⟨hdet_nat, htp⟩
    have hdet := detNat_ne_zero _ _ _ _ hdet_nat
    rcases halfShifts2_spec ⟨k, hk⟩ with ⟨hdx, hdy, hu⟩
    have hsupp : ∀ x : F2, x ∉ shiftSet S (f2OfNat (getDNat halfShiftsNat k)) →
        gShift ψ (f2OfNat (getDNat halfShiftsNat k)) x = 0 := by
      intro x hx; unfold gShift
      simp only [shiftSet, S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
      by_cases hx0 : ψ x = 0
      . simp [hx0]
      . have hx1 : ψ (x + f2OfNat (getDNat halfShiftsNat k)) = 0 := by by_contra hne; exact hx hx0 hne
        simp [hx1]
    by_cases h0 : lidTp % 2 = 0
    . rw [if_pos (beq_iff_eq.mpr h0)] at htp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
      rcases htp with ⟨⟨hlid, hple⟩, hsub_g⟩
      rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
      have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
      have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
        (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
        (setOfGrid (gridOfPts (l1Pts.getD (lidTp / 2) []))) hsub ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000)
        (l1_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
      rw [Aval_gShift] at hb
      have hleR : ((getDNat p1000 k : ℝ) / 1000) <= ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
      have hA2 : 0 <= autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
      nlinarith
    . rw [if_neg (by rw [beq_false_of_ne h0]; decide)] at htp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
      rcases htp with ⟨⟨hlid, hple⟩, hsub_g⟩
      rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
      have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
      have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
        (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
        (setOfGrid (gridOfPts (l2Pts.getD (lidTp / 2) []))) hsub ((getDNat l2P1000 (lidTp / 2) : ℝ) / 1000)
        (l2_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
      rw [Aval_gShift] at hb
      have hleR : ((getDNat p1000 k : ℝ) / 1000) <= ((getDNat l2P1000 (lidTp / 2) : ℝ) / 1000) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
      have hA2 : 0 <= autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
      nlinarith
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 5)
    (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = getOrbGrid oid) :
    (49 / 625 : ℝ) <= purity ψ := by
  unfold getOrbGrid at hG
  match oid with
  | 0 =>
    have hlt : ∀ p ∈ cP0, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 0) = gridOfPts cP0 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP0 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP0 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 8192 9823 28 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP0) cB0 cA0 cW0 = true := by decide
    exact shiftWits_sound cP0 cB0 cA0 cW0 hsh_ok ψ (by rwa [hGeq] at hG)
  | 1 =>
    have hlt : ∀ p ∈ cP1, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 1) = gridOfPts cP1 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP1 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP1 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 16384 22201 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 2 =>
    have hlt : ∀ p ∈ cP2, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 2) = gridOfPts cP2 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP2 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP2 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP2 cB2 cA2 cSh2 cWK2 cBK2 cU2 8192 10668 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP2) cB2 cA2 cW2 = true := by decide
    exact shiftWits_sound cP2 cB2 cA2 cW2 hsh_ok ψ (by rwa [hGeq] at hG)
  | 3 =>
    have hlt : ∀ p ∈ cP3, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 3) = gridOfPts cP3 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP3 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP3 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP3 cB3 cA3 cSh3 cWK3 cBK3 cU3 8192 9427 32 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP3) cB3 cA3 cW3 = true := by decide
    exact shiftWits_sound cP3 cB3 cA3 cW3 hsh_ok ψ (by rwa [hGeq] at hG)
  | 4 =>
    have hlt : ∀ p ∈ cP4, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 4) = gridOfPts cP4 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP4 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP4 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 2318 32 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 5 => omega
private lemma gridFullDiff_ofSet (ψ : F2 -> ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0) :
    gridFullDiff (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = true := by
  have h := filter_nonempty_of_hDiff ψ hDiff
  unfold gridFullDiff; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2⟩
private lemma runRange_elim (f : Nat -> List Nat -> Option (List Nat))
    (i k : Nat) (ws ws' : List Nat) (h : runRange f i k ws = some ws') :
    ∀ x, i <= x -> x < i + k -> ∃ w1 w2, f x w1 = some w2 := by
  induction k generalizing i ws with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [runRange] at h
    cases hi : f i ws with
    | none => rw [hi] at h; cases h
    | some wmid =>
      rw [hi] at h
      intro x h1 h2
      by_cases hxi : x = i
      . subst hxi; exact ⟨ws, wmid, hi⟩
      . exact ih (i + 1) wmid h x (by omega) (by omega)
private lemma cntEq5_dirCounts_ofSet (S : Finset F2) (v : Nat) :
    cntEq5 v (dirCounts (gridOfSet S) 0) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 0 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 1) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 0 1 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 2) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 1 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 3) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 3 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 4) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 2 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 5) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 4 r = v).card := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  . rw [dirCounts_0_ofSet, cntEq5_lineCount]
  . rw [dirCounts_1_ofSet, cntEq5_lineCount]
  . rw [dirCounts_2_ofSet, cntEq5_lineCount]
  . rw [dirCounts_3_ofSet, cntEq5_perm_3, cntEq5_lineCount]
  . rw [dirCounts_4_ofSet, cntEq5_perm_2, cntEq5_lineCount]
  . rw [dirCounts_5_ofSet, cntEq5_perm_4, cntEq5_lineCount]
private lemma gridAny2Fives_iff (S : Finset F2) :
    gridAny2Fives (gridOfSet S) = true ↔
      ∃ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
        2 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card := by
  have hc := cntEq5_dirCounts_ofSet S 5
  unfold gridAny2Fives; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  . rintro (((((h | h) | h) | h) | h) | h)
    . exact ⟨(1, 0), by simp, h⟩
    . exact ⟨(0, 1), by simp, h⟩
    . exact ⟨(1, 1), by simp, h⟩
    . exact ⟨(1, 3), by simp, h⟩
    . exact ⟨(1, 2), by simp, h⟩
    . exact ⟨(1, 4), by simp, h⟩
  . rintro ⟨d, hd, h⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    . exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    . exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    . exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    . exact Or.inl (Or.inr h)
    . exact Or.inl (Or.inl (Or.inr h))
    . exact Or.inr h
private lemma gridAny2Fives_false_of_le1 (S : Finset F2)
    (h : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card <= 1) :
    gridAny2Fives (gridOfSet S) = false := by
  cases h1 : gridAny2Fives (gridOfSet S) with
  | false => rfl
  | true =>
    rcases (gridAny2Fives_iff S).mp h1 with ⟨d, hd, h2⟩
    have := h d (by simpa [dirListF2] using hd); omega
private lemma gridN5_ofSet (S : Finset F2) :
    gridN5 (gridOfSet S) =
      (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
        (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card = 1).card := by
  have hc := cntEq5_dirCounts_ofSet S 5
  unfold gridN5; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  simp only [beq_iff_eq]
  let P : (ZMod 5 × ZMod 5) -> Prop := fun d => (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card = 1
  have hcard : ∀ (p : (ZMod 5 × ZMod 5) -> Prop) [DecidablePred p],
      (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter p).card =
      (if p (1, 0) then 1 else 0) + (if p (0, 1) then 1 else 0) + (if p (1, 1) then 1 else 0) +
      (if p (1, 3) then 1 else 0) + (if p (1, 2) then 1 else 0) + (if p (1, 4) then 1 else 0) := by
    intro p _; rw [Finset.card_filter]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      show (1 : ZMod 5) ≠ 0 by decide, show (0 : ZMod 5) ≠ 1 by decide, show (1 : ZMod 5) ≠ 2 by decide,
      show (1 : ZMod 5) ≠ 3 by decide, show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
      show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide, show (0 : ZMod 5) ≠ 2 by decide,
      show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
      and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton]
    omega
  exact (hcard P).symm
private lemma gridHasPar4_iff (S : Finset F2) :
    gridHasPar4 (gridOfSet S) = true ↔
      ∃ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
        (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card = 1 ∧
        1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card := by
  have hc5 := cntEq5_dirCounts_ofSet S 5
  have hc4 := cntEq5_dirCounts_ofSet S 4
  unfold gridHasPar4
  rw [hc5.1, hc5.2.1, hc5.2.2.1, hc5.2.2.2.1, hc5.2.2.2.2.1, hc5.2.2.2.2.2,
      hc4.1, hc4.2.1, hc4.2.2.1, hc4.2.2.2.1, hc4.2.2.2.2.1, hc4.2.2.2.2.2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  . rintro (((((h | h) | h) | h) | h) | h)
    . exact ⟨(1, 0), by simp, h⟩
    . exact ⟨(0, 1), by simp, h⟩
    . exact ⟨(1, 1), by simp, h⟩
    . exact ⟨(1, 3), by simp, h⟩
    . exact ⟨(1, 2), by simp, h⟩
    . exact ⟨(1, 4), by simp, h⟩
  . rintro ⟨d, hd, h⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    . exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    . exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    . exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    . exact Or.inl (Or.inr h)
    . exact Or.inl (Or.inl (Or.inr h))
    . exact Or.inr h
private lemma gridHasPar4_of_exists (S : Finset F2) (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (h5 : (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card = 1)
    (h4 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card) :
    gridHasPar4 (gridOfSet S) = true :=
  (gridHasPar4_iff S).mpr ⟨d, by simpa [dirListF2] using hd, h5, h4⟩
private lemma gridClassifyH2_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridClassifyH2 (gridOfSet (affImage a b c d tx ty S)) = gridClassifyH2 (gridOfSet S) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let dirs : Finset (ZMod 5 × ZMod 5) := {(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)}
  have hdir_mem : ∀ x, x ∈ dirs ↔ x ∈ dirListF2 := fun x => by simp [dirs, dirListF2]
  let pullDir : (ZMod 5 × ZMod 5) -> (ZMod 5 × ZMod 5) := fun dir =>
    let la := dir.1 * a + dir.2 * c
    let lb := dir.1 * b + dir.2 * d
    if la = 0 then (0, 1) else (1, lb * la⁻¹)
  have hsc_all : ∀ dir ∈ dirs, ∃ s : ZMod 5, s ≠ 0 /\ s * (dir.1 * a + dir.2 * c) = (pullDir dir).1 ∧
      s * (dir.1 * b + dir.2 * d) = (pullDir dir).2 := by
    intro dir hdir
    have hnz : dir.1 * a + dir.2 * c ≠ 0 \/ dir.1 * b + dir.2 * d ≠ 0 := by
      have hdnz : dir.1 ≠ 0 \/ dir.2 ≠ 0 := dirListF2_ne_zero dir ((hdir_mem dir).mp hdir)
      by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
      have hdet_d1 : (a * d - b * c) * dir.1 = 0 := by linear_combination d * h1 - c * h2
      have hdet_d2 : (a * d - b * c) * dir.2 = 0 := by linear_combination -b * h1 + a * h2
      rcases hdnz with hd1 | hd2
      . exact mul_ne_zero hdet hd1 hdet_d1
      . exact mul_ne_zero hdet hd2 hdet_d2
    unfold pullDir; dsimp only
    by_cases h1 : dir.1 * a + dir.2 * c = 0
    . rw [if_pos h1]
      have h2 : dir.1 * b + dir.2 * d ≠ 0 := hnz.resolve_left (not_not.mpr h1)
      exact ⟨(dir.1 * b + dir.2 * d)⁻¹, inv_ne_zero h2, by simp [h1], inv_mul_cancel₀ h2⟩
    . rw [if_neg h1]
      exact ⟨(dir.1 * a + dir.2 * c)⁻¹, inv_ne_zero h1, inv_mul_cancel₀ h1, by ring⟩
  have hpull_mem : ∀ dir ∈ dirs, pullDir dir ∈ dirs := fun dir _ => by
    unfold pullDir; dsimp only; split_ifs
    . exact (hdir_mem _).mpr dirListF2_mem_01
    . exact (hdir_mem _).mpr (dirListF2_mem_1 _)
  have hpull_card : ∀ (v : Nat) (dir : ZMod 5 × ZMod 5), dir ∈ dirs →
      (Finset.univ.filter fun r : ZMod 5 => lineCount (affImage a b c d tx ty S) dir.1 dir.2 r = v).card =
      (Finset.univ.filter fun r : ZMod 5 => lineCount S (pullDir dir).1 (pullDir dir).2 r = v).card := by
    intro v dir hdir
    rcases hsc_all dir hdir with ⟨s, hs, hs1, hs2⟩
    let c0 : ZMod 5 := dir.1 * tx + dir.2 * ty
    refine Finset.card_bij (fun r _ => s * (r - c0)) (fun r hr => ?_)
      (fun r1 _ r2 _ h => sub_left_inj.mp (mul_left_cancel₀ hs h))
      (fun r hr => ⟨s⁻¹ * r + c0, ?_, by rw [add_sub_cancel_right, mul_inv_cancel_left₀ hs]⟩)
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [← hr]; unfold lineCount
      refine Finset.card_bij (fun x _ => affMap a b c d tx ty x) (fun x hx => ?_)
        (fun x1 _ x2 _ h => (affEquiv a b c d tx ty hdet).injective h)
        (fun y hy => ?_)
      . simp only [Finset.mem_filter, affImage, Finset.mem_image] at hx ⊢
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = r
        have hlin : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) = s * (r - c0) := by
          have : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) =
              (s * (dir.1 * a + dir.2 * c)) * x 0 + (s * (dir.1 * b + dir.2 * d)) * x 1 := by dsimp only [c0]; ring
          rw [this, hs1, hs2, hx.2]
        exact sub_left_inj.mp (mul_left_cancel₀ hs hlin)
      . simp only [Finset.mem_filter, affImage, Finset.mem_image] at hy
        rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
        change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = r at hlin
        have : (pullDir dir).1 * x 0 + (pullDir dir).2 * x 1 =
            s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) := by
          rw [← hs1, ← hs2]; dsimp only [c0]; ring
        rw [this, hlin]
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [← hr]; unfold lineCount
      refine Finset.card_bij (fun y _ => (affEquiv a b c d tx ty hdet).symm y) (fun y hy => ?_)
        (fun y1 _ y2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
        (fun x hx => ⟨affMap a b c d tx ty x, ?_, (affEquiv a b c d tx ty hdet).symm_apply_apply x⟩)
      . simp only [Finset.mem_filter, affImage, Finset.mem_image] at hy ⊢
        rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
        have hsym : (affEquiv a b c d tx ty hdet).symm (affMap a b c d tx ty x) = x :=
          (affEquiv a b c d tx ty hdet).symm_apply_apply x
        rw [hsym]; refine ⟨hx, ?_⟩
        change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = s⁻¹ * r + c0 at hlin
        have : (pullDir dir).1 * x 0 + (pullDir dir).2 * x 1 =
            s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) := by
          rw [← hs1, ← hs2]; dsimp only [c0]; ring
        rw [this, hlin, add_sub_cancel_right, mul_inv_cancel_left₀ hs]
      . simp only [Finset.mem_filter, affImage, Finset.mem_image] at hx ⊢
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = s⁻¹ * r + c0
        have hlin : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) = r := by
          have : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) =
              (s * (dir.1 * a + dir.2 * c)) * x 0 + (s * (dir.1 * b + dir.2 * d)) * x 1 := by dsimp only [c0]; ring
          rw [this, hs1, hs2, hx.2]
        have hsub := congrArg (s⁻¹ * ·) hlin
        rw [inv_mul_cancel_left₀ hs] at hsub
        linear_combination hsub
  have hpull_inj : ∀ d1 ∈ dirs, ∀ d2 ∈ dirs, pullDir d1 = pullDir d2 -> d1 = d2 := by
    intro d1 hd1 d2 hd2 heq
    rcases hsc_all d1 hd1 with ⟨s1, hs1, h1a, h1b⟩
    rcases hsc_all d2 hd2 with ⟨s2, hs2, h2a, h2b⟩
    rw [heq] at h1a h1b
    have hA : (s1 * d1.1 - s2 * d2.1) * a + (s1 * d1.2 - s2 * d2.2) * c = 0 := by linear_combination h1a - h2a
    have hB : (s1 * d1.1 - s2 * d2.1) * b + (s1 * d1.2 - s2 * d2.2) * d = 0 := by linear_combination h1b - h2b
    have hX : (a * d - b * c) * (s1 * d1.1 - s2 * d2.1) = 0 := by linear_combination d * hA - c * hB
    have hY : (a * d - b * c) * (s1 * d1.2 - s2 * d2.2) = 0 := by linear_combination -b * hA + a * hB
    have hx0 : s1 * d1.1 = s2 * d2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left hdet)
    have hy0 : s1 * d1.2 = s2 * d2.2 := sub_eq_zero.mp ((mul_eq_zero.mp hY).resolve_left hdet)
    have hd1_cases : d1 = (0, 1) \/ d1.1 = 1 := by
      have := (hdir_mem d1).mp hd1; simp [dirListF2] at this; rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    have hd2_cases : d2 = (0, 1) \/ d2.1 = 1 := by
      have := (hdir_mem d2).mp hd2; simp [dirListF2] at this; rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    rcases hd1_cases with rfl | h11 <;> rcases hd2_cases with rfl | h21
    . rfl
    . simp [h21] at hx0; exact (hs2 hx0.symm).elim
    . simp [h11] at hx0; exact (hs1 hx0).elim
    . rw [h11, h21, mul_one, mul_one] at hx0; subst hx0
      exact Prod.ext (h11.trans h21.symm) (mul_left_cancel₀ hs1 hy0)
  have hsurj : ∀ d0 ∈ dirs, ∃ dir ∈ dirs, pullDir dir = d0 := by
    have himg_sub : dirs.image pullDir ⊆ dirs := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨dir, hdir, rfl⟩; exact hpull_mem dir hdir
    have himg_card : (dirs.image pullDir).card = dirs.card :=
      Finset.card_image_of_injOn (fun x hx y hy h => hpull_inj x hx y hy h)
    have himg_eq : dirs.image pullDir = dirs := Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
    intro d0 hd0; rw [← himg_eq] at hd0; exact Finset.mem_image.mp hd0
  have hany2_eq : gridAny2Fives (gridOfSet (affImage a b c d tx ty S)) = gridAny2Fives (gridOfSet S) := by
    apply Bool.eq_iff_iff.mpr; rw [gridAny2Fives_iff, gridAny2Fives_iff]
    constructor
    . rintro ⟨dir, hdir, h2⟩; exact ⟨pullDir dir, hpull_mem dir hdir, by rwa [← hpull_card 5 dir hdir]⟩
    . rintro ⟨d0, hd0, h2⟩; rcases hsurj d0 hd0 with ⟨dir, hdir, rfl⟩
      exact ⟨dir, hdir, by rwa [hpull_card 5 dir hdir]⟩
  have hn5_eq : gridN5 (gridOfSet (affImage a b c d tx ty S)) = gridN5 (gridOfSet S) := by
    rw [gridN5_ofSet, gridN5_ofSet]
    refine Finset.card_bij (fun dir _ => pullDir dir) (fun dir hdir => ?_)
      (fun d1 h1 d2 h2 h => hpull_inj d1 (Finset.mem_filter.mp h1).1 d2 (Finset.mem_filter.mp h2).1 h)
      (fun d0 hd0 => ?_)
    . rcases Finset.mem_filter.mp hdir with ⟨hd, h1⟩
      exact Finset.mem_filter.mpr ⟨hpull_mem dir hd, by rwa [← hpull_card 5 dir hd]⟩
    . rcases Finset.mem_filter.mp hd0 with ⟨hd0', h1⟩
      rcases hsurj d0 hd0' with ⟨dir, hdir, heq⟩
      exact ⟨dir, Finset.mem_filter.mpr ⟨hdir, by rw [hpull_card 5 dir hdir, heq]; exact h1⟩, heq⟩
  have hpar4_eq : gridHasPar4 (gridOfSet (affImage a b c d tx ty S)) = gridHasPar4 (gridOfSet S) := by
    apply Bool.eq_iff_iff.mpr; rw [gridHasPar4_iff, gridHasPar4_iff]
    constructor
    . rintro ⟨dir, hdir, h5, h4⟩
      exact ⟨pullDir dir, hpull_mem dir hdir, by rwa [← hpull_card 5 dir hdir], by rwa [← hpull_card 4 dir hdir]⟩
    . rintro ⟨d0, hd0, h5, h4⟩; rcases hsurj d0 hd0 with ⟨dir, hdir, rfl⟩
      exact ⟨dir, hdir, by rwa [hpull_card 5 dir hdir], by rwa [hpull_card 4 dir hdir]⟩
  unfold gridClassifyH2; rw [hany2_eq, hn5_eq, hpar4_eq]
private lemma gridSumSq_ofSet (ψ : F2 -> ℂ) :
    gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) =
      ∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ ψ (x + u) ≠ 0).card ^ 2 := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hsh : ∀ u : F2, (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ ψ (x + u) ≠ 0).card = (shiftSet S u).card := fun u => by
    congr 1; ext x; simp [S, shiftSet]
  have hneg : ∀ u : F2, (shiftSet S (-u)).card = (shiftSet S u).card := fun u => by
    refine Finset.card_bij (fun x _ => x - u) (fun x hx => ?_) (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun y hy => ⟨y + u, ?_, add_sub_cancel_right y u⟩)
    . simp only [shiftSet, Finset.mem_filter] at hx ⊢
      exact ⟨by simpa [sub_eq_add_neg] using hx.2, by simpa [sub_add_cancel] using hx.1⟩
    . simp only [shiftSet, Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, by simpa [add_neg_cancel_right] using hy.1⟩
  have hreal := sum_erase_zero_eq_two_halfShifts (fun u => ((shiftSet S u).card ^ 2 : ℝ)) (fun u => by rw [hneg u])
  have h12 : (∑ k ∈ Finset.range 12, ((shiftSet S (f2OfNat (getDNat halfShiftsNat k))).card ^ 2 : ℝ)) =
      ((halfShifts2.map fun hs => (gridPop (gridShiftAnd (gridOfSet S) hs.1 hs.2)) ^ 2).sum : ℝ) := by
    have hterm : ∀ k dx dy : Nat, dx < 5 -> dy < 5 →
        f2OfNat (getDNat halfShiftsNat k) = pair (dx : ZMod 5) (dy : ZMod 5) →
        gridPop (gridShiftAnd (gridOfSet S) dx dy) = (shiftSet S (f2OfNat (getDNat halfShiftsNat k))).card :=
      fun k dx dy h1 h2 h3 => by rw [gridShiftAnd_ofSet S dx dy h1 h2, gridPop_ofSet, ← h3]
    simp only [halfShifts2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hterm 0 0 1 (by decide) (by decide) (by decide),
      hterm 1 0 2 (by decide) (by decide) (by decide),
      hterm 2 1 0 (by decide) (by decide) (by decide),
      hterm 3 1 1 (by decide) (by decide) (by decide),
      hterm 4 1 2 (by decide) (by decide) (by decide),
      hterm 5 1 3 (by decide) (by decide) (by decide),
      hterm 6 1 4 (by decide) (by decide) (by decide),
      hterm 7 2 0 (by decide) (by decide) (by decide),
      hterm 8 2 1 (by decide) (by decide) (by decide),
      hterm 9 2 2 (by decide) (by decide) (by decide),
      hterm 10 2 3 (by decide) (by decide) (by decide),
      hterm 11 2 4 (by decide) (by decide) (by decide)]
    push_cast; ring
  have heqR : (gridSumSq (gridOfSet S) : ℝ) =
      ((∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ ψ (x + u) ≠ 0).card ^ 2 : Nat) : ℝ) := by
    unfold gridSumSq; rw [Nat.cast_mul, Nat.cast_ofNat, ← h12, ← hreal]
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hsh u]; push_cast; rfl
  exact_mod_cast heqR
private lemma gridSumCube_ofSet (ψ : F2 -> ℂ) :
    gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) =
      ∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ ψ (x + u) ≠ 0).card ^ 3 := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hsh : ∀ u : F2, (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ ψ (x + u) ≠ 0).card = (shiftSet S u).card := fun u => by
    congr 1; ext x; simp [S, shiftSet]
  have hneg : ∀ u : F2, (shiftSet S (-u)).card = (shiftSet S u).card := fun u => by
    refine Finset.card_bij (fun x _ => x - u) (fun x hx => ?_) (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun y hy => ⟨y + u, ?_, add_sub_cancel_right y u⟩)
    . simp only [shiftSet, Finset.mem_filter] at hx ⊢
      exact ⟨by simpa [sub_eq_add_neg] using hx.2, by simpa [sub_add_cancel] using hx.1⟩
    . simp only [shiftSet, Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, by simpa [add_neg_cancel_right] using hy.1⟩
  have hreal := sum_erase_zero_eq_two_halfShifts (fun u => ((shiftSet S u).card ^ 3 : ℝ)) (fun u => by rw [hneg u])
  have h12 : (∑ k ∈ Finset.range 12, ((shiftSet S (f2OfNat (getDNat halfShiftsNat k))).card ^ 3 : ℝ)) =
      ((halfShifts2.map fun hs => (gridPop (gridShiftAnd (gridOfSet S) hs.1 hs.2)) ^ 3).sum : ℝ) := by
    have hterm : ∀ k dx dy : Nat, dx < 5 -> dy < 5 →
        f2OfNat (getDNat halfShiftsNat k) = pair (dx : ZMod 5) (dy : ZMod 5) →
        gridPop (gridShiftAnd (gridOfSet S) dx dy) = (shiftSet S (f2OfNat (getDNat halfShiftsNat k))).card :=
      fun k dx dy h1 h2 h3 => by rw [gridShiftAnd_ofSet S dx dy h1 h2, gridPop_ofSet, ← h3]
    simp only [halfShifts2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hterm 0 0 1 (by decide) (by decide) (by decide),
      hterm 1 0 2 (by decide) (by decide) (by decide),
      hterm 2 1 0 (by decide) (by decide) (by decide),
      hterm 3 1 1 (by decide) (by decide) (by decide),
      hterm 4 1 2 (by decide) (by decide) (by decide),
      hterm 5 1 3 (by decide) (by decide) (by decide),
      hterm 6 1 4 (by decide) (by decide) (by decide),
      hterm 7 2 0 (by decide) (by decide) (by decide),
      hterm 8 2 1 (by decide) (by decide) (by decide),
      hterm 9 2 2 (by decide) (by decide) (by decide),
      hterm 10 2 3 (by decide) (by decide) (by decide),
      hterm 11 2 4 (by decide) (by decide) (by decide)]
    push_cast; ring
  have heqR : (gridSumCube (gridOfSet S) : ℝ) =
      ((∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ ψ (x + u) ≠ 0).card ^ 3 : Nat) : ℝ) := by
    unfold gridSumCube; rw [Nat.cast_mul, Nat.cast_ofNat, ← h12, ← hreal]
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hsh u]; push_cast; rfl
  exact_mod_cast heqR
private lemma shiftMoment_affImage (p : Nat) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => x ∈ affImage a b c d tx ty S /\ x + u ∈ affImage a b c d tx ty S).card ^ p) =
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => x ∈ S /\ x + u ∈ S).card ^ p) := by
  have hlin_inj : Function.Injective (fun u : F2 => affMap a b c d 0 0 u) := (affEquiv a b c d 0 0 hdet).injective
  have hlin_zero : affMap a b c d 0 0 0 = 0 := by funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply]
  have hlin_add : ∀ x u : F2, affMap a b c d tx ty (x + u) = affMap a b c d tx ty x + affMap a b c d 0 0 u := fun x u => by
    funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply] <;> ring
  refine Finset.sum_bij (fun u _ => (affEquiv a b c d 0 0 hdet).symm u) (fun u hu => ?_)
    (fun u1 _ u2 _ h => (affEquiv a b c d 0 0 hdet).symm.injective h)
    (fun v hv => ⟨affMap a b c d 0 0 v, ?_, (affEquiv a b c d 0 0 hdet).symm_apply_apply v⟩)
    (fun u _ => ?_)
  . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
    have := congrArg (affEquiv a b c d 0 0 hdet) h0
    rw [(affEquiv a b c d 0 0 hdet).apply_symm_apply] at this; exact this.trans hlin_zero
  . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hv).1 (hlin_inj (h0.trans hlin_zero.symm)), Finset.mem_univ _⟩
  . congr 1
    let v := (affEquiv a b c d 0 0 hdet).symm u
    have huv : affMap a b c d 0 0 v = u := (affEquiv a b c d 0 0 hdet).apply_symm_apply u
    refine Finset.card_bij (fun y _ => (affEquiv a b c d tx ty hdet).symm y) (fun y hy => ?_)
      (fun y1 _ y2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
      (fun x hx => ⟨affMap a b c d tx ty x, ?_, (affEquiv a b c d tx ty hdet).symm_apply_apply x⟩)
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and, affImage, Finset.mem_image] at hy ⊢
      rcases hy with ⟨⟨x1, hx1, he1⟩, ⟨x2, hx2, he2⟩⟩
      have hs1 : (affEquiv a b c d tx ty hdet).symm y = x1 := by rw [← he1]; exact (affEquiv a b c d tx ty hdet).symm_apply_apply x1
      rw [hs1]; refine ⟨hx1, ?_⟩
      have heq : affMap a b c d tx ty (x1 + v) = affMap a b c d tx ty x2 := by rw [hlin_add, he1, huv, he2]
      rwa [(affEquiv a b c d tx ty hdet).injective heq]
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and, affImage, Finset.mem_image] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x + v, hx.2, by rw [hlin_add, huv]⟩⟩
private lemma gridSumSq_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridSumSq (gridOfSet (affImage a b c d tx ty S)) = gridSumSq (gridOfSet S) := by
  let χ : F2 -> ℂ := fun x => if x ∈ S then 1 else 0
  let χ' : F2 -> ℂ := fun x => if x ∈ affImage a b c d tx ty S then 1 else 0
  have hS : (Finset.univ.filter fun x : F2 => χ x ≠ 0) = S := by ext x; simp [χ]
  have hS' : (Finset.univ.filter fun x : F2 => χ' x ≠ 0) = affImage a b c d tx ty S := by ext x; simp [χ']
  rw [← hS', gridSumSq_ofSet, ← hS, gridSumSq_ofSet]
  have h1 : ∀ u, (Finset.univ.filter fun x : F2 => χ' x ≠ 0 /\ χ' (x + u) ≠ 0) =
      (Finset.univ.filter fun x : F2 => x ∈ affImage a b c d tx ty S /\ x + u ∈ affImage a b c d tx ty S) := fun u => by ext x; simp [χ']
  have h2 : ∀ u, (Finset.univ.filter fun x : F2 => χ x ≠ 0 /\ χ (x + u) ≠ 0) =
      (Finset.univ.filter fun x : F2 => x ∈ S /\ x + u ∈ S) := fun u => by ext x; simp [χ]
  simp_rw [h1, h2]; exact shiftMoment_affImage 2 a b c d tx ty hdet S
private lemma gridSumCube_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridSumCube (gridOfSet (affImage a b c d tx ty S)) = gridSumCube (gridOfSet S) := by
  let χ : F2 -> ℂ := fun x => if x ∈ S then 1 else 0
  let χ' : F2 -> ℂ := fun x => if x ∈ affImage a b c d tx ty S then 1 else 0
  have hS : (Finset.univ.filter fun x : F2 => χ x ≠ 0) = S := by ext x; simp [χ]
  have hS' : (Finset.univ.filter fun x : F2 => χ' x ≠ 0) = affImage a b c d tx ty S := by ext x; simp [χ']
  rw [← hS', gridSumCube_ofSet, ← hS, gridSumCube_ofSet]
  have h1 : ∀ u, (Finset.univ.filter fun x : F2 => χ' x ≠ 0 /\ χ' (x + u) ≠ 0) =
      (Finset.univ.filter fun x : F2 => x ∈ affImage a b c d tx ty S /\ x + u ∈ affImage a b c d tx ty S) := fun u => by ext x; simp [χ']
  have h2 : ∀ u, (Finset.univ.filter fun x : F2 => χ x ≠ 0 /\ χ (x + u) ≠ 0) =
      (Finset.univ.filter fun x : F2 => x ∈ S /\ x + u ∈ S) := fun u => by ext x; simp [χ]
  simp_rw [h1, h2]; exact shiftMoment_affImage 3 a b c d tx ty hdet S
private lemma purity_of_affImage_14_h2 (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1414)
    (hclo : 11043 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11066)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 →
      0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1414 →
      11043 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11066 →
      (49 / 625 : ℝ) <= purity φ) :
    (49 / 625 : ℝ) <= purity ψ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := affEquiv a b c d tx ty hdet
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv; let b' := -b * detInv; let c' := -c * detInv; let d' := a * detInv
  let tx' := -(a' * tx + b' * ty); let ty' := -(c' * tx + d' * ty)
  have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      dsimp only [a', b', c', d']; linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  let φ : F2 -> ℂ := fun x => ψ (affMap a' b' c' d' tx' ty' x)
  have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a' b' c' d' tx' ty' hdet'
  have hφ_pur : purity φ = purity ψ := purity_comp_aff ψ a' b' c' d' tx' ty' hdet'
  have hφ_supp : (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
      affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) := by
    ext y; simp only [φ, affImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    . intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    . rintro ⟨x, hx, rfl⟩; change ψ (e.symm (e x)) ≠ 0; rw [e.symm_apply_apply]; exact hx
  have hφ_14 : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 := by
    rw [hφ_supp, card_affImage a b c d tx ty hdet, h14]
  have hφ_diff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0 :=
    full_diff_comp_aff ψ a' b' c' d' tx' ty' hdet' hDiff
  have hφ_no2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card := by
    intro la lb hab
    rcases normalize_dir la lb hab with ⟨s, hs, hmem⟩
    rcases line_pullback a b c d tx ty hdet (s * la, s * lb) hmem with ⟨d0, hd0, σ, hlc⟩
    have hd0_nz : d0.1 ≠ 0 \/ d0.2 ≠ 0 := dirListF2_ne_zero d0 hd0
    have h4 := hNo2 d0.1 d0.2 hd0_nz
    have hcard_eq :
        (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card =
        (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) d0.1 d0.2 r).card := by
      refine Finset.card_bij (fun r _ => σ (s * r)) (fun r hr => ?_)
        (fun r1 _ r2 _ h => mul_left_cancel₀ hs (σ.injective h))
        (fun r hr => ⟨s⁻¹ * σ.symm r, ?_, by rw [mul_inv_cancel_left₀ hs, σ.apply_symm_apply]⟩)
      . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← hlc _ (s * r), ← hφ_supp, lineCount_scale _ s la lb r hs]; exact hr
      . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← lineCount_scale _ s la lb (s⁻¹ * σ.symm r) hs, mul_inv_cancel_left₀ hs,
          hφ_supp, hlc, σ.apply_symm_apply]; exact hr
    omega
  have hφ_cls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 := by
    rw [hφ_supp, gridClassifyH2_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1414 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 11043 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11066 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 5, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1414)
    (hclo : 11043 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11066)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (0 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1414) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11043 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11066) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hclo, hchi⟩
  have hc3 : ((gridClassifyH2 (gridOfSet S) == 3) && gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hcls, gridNoTwoEmpty_ofSet S hNo2⟩, gridFullDiff_ofSet ψ hDiff⟩
  unfold stepGridLeaf at hstep; dsimp only at hstep; rw [if_pos hc1, if_pos hc2, if_pos hc3] at hstep
  cases w1 with
  | nil => simp at hstep
  | cons w rest =>
    dsimp only at hstep; split_ifs at hstep with hok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hdet_nat, hoid⟩, hsub_g⟩
    let aN := w / 32 % 5; let bN := w / 32 / 5 % 5
    let cN := w / 32 / 5 / 5 % 5; let dN := w / 32 / 5 / 5 / 5 % 5
    let txN := w / 32 / 5 / 5 / 5 / 5 % 5; let tyN := w / 32 / 5 / 5 / 5 / 5 / 5
    have hdet : (aN : ZMod 5) * (dN : ZMod 5) - (bN : ZMod 5) * (cN : ZMod 5) ≠ 0 :=
      detNat_ne_zero aN bN cN dN hdet_nat
    have hsub := gridAffSubset_spec aN bN cN dN txN tyN S (getOrbGrid (w % 32)) hsub_g
    have hpop14 : gridPop (getOrbGrid (w % 32)) = 14 := orbPop_eq_14 ⟨w % 32, hoid⟩
    have hcard_eq : (affImage (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
        (txN : ZMod 5) (tyN : ZMod 5) S).card =
        (setOfGrid (getOrbGrid (w % 32))).card := by
      rw [card_affImage _ _ _ _ _ _ hdet, card_setOfGrid, h14, hpop14]
    have hEq : affImage (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
        (txN : ZMod 5) (tyN : ZMod 5) S = setOfGrid (getOrbGrid (w % 32)) :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    refine purity_of_affImage_14_h2 ψ hψ (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
      (txN : ZMod 5) (tyN : ZMod 5) hdet h14 hDiff hNo2 hcls hlo hhi hclo hchi ?_
    intro φ hφ hSφ _ _ _ _ _ _ _ _
    have hGφ : gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0) = getOrbGrid (w % 32) := by
      rw [hSφ, show (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = S from rfl, hEq, gridOfSet_setOfGrid]
    exact purity_of_orb_idx (w % 32) hoid φ hφ hGφ
private lemma hNo2_conv (ψ : F2 -> ℂ)
    (hNo2 : ∀ a b : ZMod 5, (a ≠ 0 \/ b ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 /\ a * x 0 + b * x 1 = r).card) :
    ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card := by
  intro la lb hab
  have heq : (Finset.univ.filter fun r : ZMod 5 =>
      0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r) =
      (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 /\ la * x 0 + lb * x 1 = r) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineCount, Finset.card_pos]
    constructor
    . rintro ⟨x, hx⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact ⟨x, hx⟩
    . rintro ⟨x, hx⟩; exact ⟨x, by simp [hx]⟩
  rw [heq]; exact hNo2 la lb hab
private lemma lineCount_filter_eq (ψ : F2 -> ℂ) (a b r : ZMod 5) :
    lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) a b r =
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ a * x 0 + b * x 1 = r).card := by
  unfold lineCount; congr 1; ext x; simp [Finset.mem_filter]
private lemma row_all_of_lineCount5 (S : Finset F2) (i : ZMod 5) (hi5 : lineCount S 1 0 i = 5) :
    ∀ y : ZMod 5, pair i y ∈ S := by
  let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S
  have hY5 : Y.card = 5 := by
    rw [lineCount_row] at hi5; unfold rowPop rowOfSet at hi5
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]; exact hi5
  have hY_univ : Y = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ Y) (by rw [hY5]; decide)
  intro y; have hy : y ∈ Y := by rw [hY_univ]; exact Finset.mem_univ y
  exact (Finset.mem_filter.mp hy).2
private lemma exists_missing_of_lineCount4 (S : Finset F2) (i : ZMod 5) (hi4 : lineCount S 1 0 i = 4) :
    ∃ m : ZMod 5, ∀ y : ZMod 5, pair i y ∈ S ↔ y ≠ m := by
  let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S
  have hY4 : Y.card = 4 := by
    rw [lineCount_row] at hi4; unfold rowPop rowOfSet at hi4
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]; exact hi4
  have hcomp : (Finset.univ \ Y).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY4]
    have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
    omega
  rcases Finset.card_eq_one.mp hcomp with ⟨m, hm⟩
  refine ⟨m, fun y => ?_⟩
  have hy_in : y ∈ Finset.univ \ Y ↔ y = m := by rw [hm, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
  constructor
  . intro h heq; exact (hy_in.mpr heq) h
  . intro hne; by_contra hnot; exact hne (hy_in.mp hnot)
private def setBaseH3 : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 \/ (x 0 = 1 /\ x 1 ≠ 4)
private lemma gridOfSet_setBaseH3 : gridOfSet setBaseH3 = baseH3 := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseH3 ↔ a = 0 \/ (a = 1 /\ b ≠ 4) := fun a b => by
    simp [setBaseH3, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet baseH3 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseH3 : setBaseH3.card = 9 := by decide
private lemma disp_H3 (φ : F2 -> ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hDf : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3)
    (hssq_lo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1414)
    (hscb_lo : 11043 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11066)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseH3)) :
    (49 / 625 : ℝ) <= purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  have hBsub : ∀ x ∈ setBaseH3, x 0 = 0 \/ x 0 = 1 := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with h0 | ⟨h1, _⟩; exact Or.inl h0; exact Or.inr h1
  rcases gridOfSet_eq_base_plus_rest Sf setBaseH3 hBsub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseH3, h14f] at hlen
  have hlen5 : rest.length = 5 := by omega
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen5
  . omega
  . omega
  . omega
  . omega
  . omega
  . simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    have ha := hbd a (by simp); have hb := hbd b (by simp); have hc := hbd c (by simp)
    have hd' := hbd d (by simp); have he := hbd e (by simp)
    simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseH3] at hgrid
    have hrunABC : ∀ aa bb cLo cLen ws, checkLeafABC aa bb cLo cLen ws = true -> a = aa -> b = bb -> cLo <= c -> c < cLo + cLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bb cLo cLen ws hchk hae hbe hc1 hc2; subst hae hbe
      unfold checkLeafABC at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ cLo cLen ws ws' hsome c hc1 hc2 with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [← hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hrunAB : ∀ aa bLo bLen ws, checkLeafAB aa bLo bLen ws = true -> a = aa -> bLo <= b -> b < bLo + bLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bLo bLen ws hchk hae hb1 hb2; subst hae
      unfold checkLeafAB at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ bLo bLen ws ws' hsome b hb1 hb2 with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [← hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hrunA : ∀ aLo aLen ws, checkLeafA aLo aLen ws = true -> aLo <= a -> a < aLo + aLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aLo aLen ws hchk ha1 ha2
      unfold checkLeafA at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
      rcases runRange_elim _ (a + 1) (24 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [← hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hex : ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      if ha_10 : a = 10 then
        if hb_11 : b = 11 then
          if hc_0 : c < 15 then
            exact hrunABC 10 11 12 3 lw_0 ok_leaf_0 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 11 15 10 lw_1 ok_leaf_1 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_12 : b = 12 then
          if hc_2 : c < 19 then
            exact hrunABC 10 12 13 6 lw_2 ok_leaf_2 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 12 19 6 lw_3 ok_leaf_3 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_4 : b < 14 then
          exact hrunAB 10 13 1 lw_4 ok_leaf_4 (by omega) (by omega) (by omega)
        else
        if hb_5 : b < 15 then
          exact hrunAB 10 14 1 lw_5 ok_leaf_5 (by omega) (by omega) (by omega)
        else
        if hb_6 : b < 19 then
          exact hrunAB 10 15 4 lw_6 ok_leaf_6 (by omega) (by omega) (by omega)
        else
        exact hrunAB 10 19 6 lw_7 ok_leaf_7 (by omega) (by omega) (by omega)
      else
      if ha_11 : a = 11 then
        if hb_12 : b = 12 then
          if hc_8 : c < 19 then
            exact hrunABC 11 12 13 6 lw_8 ok_leaf_8 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 12 19 6 lw_9 ok_leaf_9 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_10 : b < 14 then
          exact hrunAB 11 13 1 lw_10 ok_leaf_10 (by omega) (by omega) (by omega)
        else
        if hb_11 : b < 15 then
          exact hrunAB 11 14 1 lw_11 ok_leaf_11 (by omega) (by omega) (by omega)
        else
        if hb_12 : b < 19 then
          exact hrunAB 11 15 4 lw_12 ok_leaf_12 (by omega) (by omega) (by omega)
        else
        exact hrunAB 11 19 6 lw_13 ok_leaf_13 (by omega) (by omega) (by omega)
      else
      if ha_12 : a = 12 then
        if hb_14 : b < 14 then
          exact hrunAB 12 13 1 lw_14 ok_leaf_14 (by omega) (by omega) (by omega)
        else
        if hb_15 : b < 15 then
          exact hrunAB 12 14 1 lw_15 ok_leaf_15 (by omega) (by omega) (by omega)
        else
        if hb_16 : b < 19 then
          exact hrunAB 12 15 4 lw_16 ok_leaf_16 (by omega) (by omega) (by omega)
        else
        exact hrunAB 12 19 6 lw_17 ok_leaf_17 (by omega) (by omega) (by omega)
      else
      if ha_13 : a = 13 then
        if hb_18 : b < 15 then
          exact hrunAB 13 14 1 lw_18 ok_leaf_18 (by omega) (by omega) (by omega)
        else
        if hb_19 : b < 19 then
          exact hrunAB 13 15 4 lw_19 ok_leaf_19 (by omega) (by omega) (by omega)
        else
        exact hrunAB 13 19 6 lw_20 ok_leaf_20 (by omega) (by omega) (by omega)
      else
      if ha_14 : a = 14 then
        if hb_21 : b < 19 then
          exact hrunAB 14 15 4 lw_21 ok_leaf_21 (by omega) (by omega) (by omega)
        else
        exact hrunAB 14 19 6 lw_22 ok_leaf_22 (by omega) (by omega) (by omega)
      else
      if ha_23 : a < 17 then
        exact hrunA 15 2 lw_23 ok_leaf_23 (by omega) (by omega)
      else
      exact hrunA 17 8 lw_24 ok_leaf_24 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGridLeaf φ hφ h14f hDf hN2f hclsf hssq_lo hssq_hi hscb_lo hscb_hi w1 w2 hst
  . omega
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hnopar5 hpar4 hm0 hm1 hm2
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases hpar4 with ⟨a, b, r0, r1, hab, hr10, hc0_raw, hc1_raw⟩
  have hcls : gridClassifyH2 (gridOfSet S0) = 3 := by
    have hno2f : gridAny2Fives (gridOfSet S0) = false := by
      have hle1 : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card <= 1 := by
        intro d hd; by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨ra, hra⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
            0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).erase ra).card) with ⟨rb, hrb⟩
        rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
        have hle4 := hnopar5 d.1 d.2 ra rb (dirListF2_ne_zero d hd) hrba
          (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
        have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rb).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
        omega
      exact gridAny2Fives_false_of_le1 S0 hle1
    rcases normalize_dir a b hab with ⟨sc, hsc, hd0⟩
    have hlc0 : lineCount S0 (sc * a) (sc * b) (sc * r0) = 5 := by
      rw [lineCount_scale S0 sc a b r0 hsc]; simpa only [S0, lineCount_filter_eq] using hc0_raw
    have hlc1 : lineCount S0 (sc * a) (sc * b) (sc * r1) = 4 := by
      rw [lineCount_scale S0 sc a b r1 hsc]; simpa only [S0, lineCount_filter_eq] using hc1_raw
    have huniq_n5 : gridN5 (gridOfSet S0) = 1 := by
      rw [gridN5_ofSet]
      have heq_sing : ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter
          (fun d => (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card = 1) =
          {(sc * a, sc * b)} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        . rintro ⟨hd_mem, hc5⟩
          by_contra hne
          have hdet_ne : (sc * a) * d.2 - (sc * b) * d.1 ≠ 0 :=
            dirListF2_det_ne_zero _ hd0 d (by simpa [dirListF2] using hd_mem) (Ne.symm hne)
          rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨rd, hrd⟩
          have hle4 := hnoint5 (sc * a) (sc * b) (sc * r0) d.1 d.2 rd hdet_ne
            (by simpa only [S0, lineCount_filter_eq] using hlc0)
          have hd5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rd).card = 5 := by
            simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrd).2
          omega
        . rintro rfl
          refine ⟨by simpa [dirListF2] using hd0, ?_⟩
          dsimp only
          have hle1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card <= 1 := by
            by_contra hgt
            rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card) with ⟨ra, hra⟩
            rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
                0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).erase ra).card) with ⟨rb, hrb⟩
            rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
            have hle4 := hnopar5 (sc * a) (sc * b) ra rb (dirListF2_ne_zero _ hd0) hrba
              (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
            have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = rb).card = 5 := by
              simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
            omega
          have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card :=
            Finset.card_pos.mpr ⟨sc * r0, by simp [hlc0]⟩
          omega
      rw [heq_sing, Finset.card_singleton]
    have hpar4_true : gridHasPar4 (gridOfSet S0) = true := by
      have hc5_1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card = 1 := by
        have hle1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card <= 1 := by
          by_contra hgt
          rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card) with ⟨ra, hra⟩
          rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
              0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).erase ra).card) with ⟨rb, hrb⟩
          rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
          have hle4 := hnopar5 (sc * a) (sc * b) ra rb (dirListF2_ne_zero _ hd0) hrba
            (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
          have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = rb).card = 5 := by
            simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
          omega
        have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card :=
          Finset.card_pos.mpr ⟨sc * r0, by simp [hlc0]⟩
        omega
      have hc4_ge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 4).card :=
        Finset.card_pos.mpr ⟨sc * r1, by simp [hlc1]⟩
      exact gridHasPar4_of_exists S0 (sc * a, sc * b) hd0 hc5_1 hc4_ge1
    unfold gridClassifyH2; rw [hno2f, huniq_n5, hpar4_true]; decide
  have hssq_lo : 0 <= gridSumSq (gridOfSet S0) := Nat.zero_le _
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1414 := by rw [gridSumSq_ofSet]; exact hm0
  have hscb_lo : 11043 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hm2
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11066 := by rw [gridSumCube_ofSet]; exact hm1
  rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
  let s := (r1 - r0)⁻¹
  have hs : s ≠ 0 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hr10)
  have hdet1 : (s * a) * ld - (s * b) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * a) * ld - (s * b) * lc = s * (a * ld - b * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_14_h2 ψ hψ (s * a) (s * b) lc ld (-s * r0) 0 hdet1 h14 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r0)) = lineCount S0 a b r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 a b lc ld r0 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 5 := by
    have := hrow_map r0; rw [sub_self, mul_zero] at this; rw [this]
    simpa only [S0, lineCount_filter_eq] using hc0_raw
  have h1_c1 : lineCount S1 1 0 1 = 4 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map r1; rw [inv_mul_cancel₀ (sub_ne_zero.mpr hr10)] at this; rw [this]
    simpa only [S0, lineCount_filter_eq] using hc1_raw
  have hrow0_all : ∀ y : ZMod 5, pair 0 y ∈ S1 := row_all_of_lineCount5 S1 0 h1_c0
  rcases exists_missing_of_lineCount4 S1 1 h1_c1 with ⟨m1, hm1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
  refine purity_of_affImage_14_h2 ψ1 hψ1 1 0 0 1 0 (4 - m1) hdet2 h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 ?_
  intro ψ2 hψ2 hS2_eq h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hmatch2 : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) -> (x ∈ S2 ↔ x ∈ setBaseH3) := by
    intro x hx01; dsimp only [S2]; rw [hS2_eq]
    have haff : x ∈ affImage 1 0 0 1 0 (4 - m1) S1 ↔ pair (x 0) (x 1 - (4 - m1)) ∈ S1 := by
      simp only [affImage, Finset.mem_image]
      constructor
      . rintro ⟨y, hy, heq⟩
        have h0 : y 0 = x 0 := by have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
        have h1 : y 1 = x 1 - (4 - m1) := by have := congrFun heq 1; change 0 * y 0 + 1 * y 1 + (4 - m1) = x 1 at this; linear_combination this
        rwa [← h1, ← h0, pair_eta]
      . intro hm; refine ⟨pair (x 0) (x 1 - (4 - m1)), hm, ?_⟩
        funext i; fin_cases i
        . change 1 * x 0 + 0 * _ + 0 = x 0; ring
        . change 0 * x 0 + 1 * (x 1 - (4 - m1)) + (4 - m1) = x 1; ring
    rw [haff]; simp only [setBaseH3, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx01 with h0 | h1
    . rw [h0]; simp [hrow0_all]
    . rw [h1, hm1]; simp only [show (1 : ZMod 5) ≠ 0 by decide, false_or, true_and]
      constructor <;> intro h heq <;> apply h <;> linear_combination heq
  exact disp_H3 ψ2 hψ2 h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 hmatch2
end Support14H2B3S1T1U2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 :=
  Support14H2B3S1T1U2Proof.solution_aux
