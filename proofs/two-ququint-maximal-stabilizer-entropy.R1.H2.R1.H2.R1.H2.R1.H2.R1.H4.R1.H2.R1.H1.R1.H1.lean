import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
namespace Support14H2B4S2T1U1Proof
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
private lemma nodup_pairsList (m : Nat) : (pairsList m).Nodup := by
  unfold pairsList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => List.Nodup.map (fun d1 d2 h => by injection h with _ h2; omega)
    List.nodup_range, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun i _ j _ hij => ?_
  intro p hp1 hp2
  simp only [List.mem_map, List.mem_range] at hp1 hp2
  rcases hp1 with ⟨d1, _, rfl⟩
  rcases hp2 with ⟨d2, _, h⟩
  injection h with h1 _; exact hij h1.symm
private lemma mem_zipIdx_iff {α : Type*} (l : List α) (a : α) (i : Nat) :
    (a, i) ∈ l.zipIdx ↔ ∃ hi : i < l.length, l[i] = a := by
  have h : ∀ (l : List α) (n : Nat) (a : α) (i : Nat),
      (a, i) ∈ l.zipIdx n ↔ n <= i /\ ∃ hi : i - n < l.length, l[i - n] = a := by
    intro l
    induction l with
    | nil => intro n a i; simp
    | cons x xs ih =>
      intro n a i
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, ih (n + 1) a i]
      constructor
      . rintro (⟨rfl, rfl⟩ | ⟨hge, hi, hget⟩)
        . exact ⟨le_refl _, ⟨by simp, by simp⟩⟩
        . refine ⟨by omega, ⟨by simp; omega, ?_⟩⟩
          have hsub : i - n = (i - (n + 1)) + 1 := by omega
          simp [hsub, hget]
      . rintro ⟨hge, hi, hget⟩
        by_cases hni : i = n
        . left; subst hni; simp at hget; exact ⟨hget.symm, rfl⟩
        . right
          have hge' : n + 1 <= i := by omega
          have hsub : i - n = (i - (n + 1)) + 1 := by omega
          have hi' : i - (n + 1) < xs.length := by simp at hi; omega
          refine ⟨hge', hi', ?_⟩
          simp [hsub] at hget; exact hget
  simpa using h l 0 a i
private lemma nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  have h : ∀ (l : List α) (n : Nat), (l.zipIdx n).Nodup := by
    intro l; induction l with
    | nil => intro n; simp
    | cons x xs ih =>
      intro n
      simp only [List.zipIdx_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (n + 1)⟩
      have hge := (List.mem_zipIdx hmem).1
      omega
  exact h l 0
private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α -> Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring
private def getDSp2H (L : List (List (List (Nat × Int)))) (i j : Nat) : List (Nat × Int) :=
  (L.getD i []).getD j []
private def getDSp2G (L : List (List (List (Nat × Int)))) (p : Nat) : List (Nat × Int) :=
  (L.getD (p / 8) []).getD (p % 8) []
private def evalSp (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0
private def dotSp (xs ys : List (Nat × Int)) : Int :=
  xs.foldl (fun acc p => acc + p.2 * evalSp ys p.1) 0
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
private lemma dotSp_foldl_shift (xs ys : List (Nat × Int)) (init : Int) :
    xs.foldl (fun acc p => acc + p.2 * evalSp ys p.1) init = init + dotSp xs ys := by
  unfold dotSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + a.2 * evalSp ys a.1), ih (a.2 * evalSp ys a.1)]; ring
private lemma dotSp_cons (a : Nat × Int) (xs ys : List (Nat × Int)) :
    dotSp (a :: xs) ys = a.2 * evalSp ys a.1 + dotSp xs ys := by
  unfold dotSp; simp only [List.foldl_cons, zero_add]
  exact dotSp_foldl_shift xs ys (a.2 * evalSp ys a.1)
private lemma dotSp_eq_sum_range (xs ys : List (Nat × Int)) (K : Nat)
    (hx : ∀ p ∈ xs, p.1 < K) :
    dotSp xs ys = ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  induction xs with
  | nil => simp [dotSp, evalSp]
  | cons a xs ih =>
    rw [dotSp_cons, ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]
    have ha : a.1 < K := hx a (List.mem_cons_self ..)
    have hsplit : (∑ r ∈ Finset.range K, evalSp (a :: xs) r * evalSp ys r) =
        (∑ r ∈ Finset.range K, (if a.1 = r then a.2 * evalSp ys r else 0)) +
        ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evalSp_cons]; split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq (Finset.range K) a.1 (fun r => a.2 * evalSp ys r),
      if_pos (Finset.mem_range.mpr ha)]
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
private lemma dotSp_comm (xs ys : List (Nat × Int)) : dotSp xs ys = dotSp ys xs := by
  let K := max (xs.foldl (fun acc q => max acc (q.1 + 1)) 0)
               (ys.foldl (fun acc q => max acc (q.1 + 1)) 0)
  have hx : ∀ p ∈ xs, p.1 < K := fun p hp =>
    Nat.lt_of_lt_of_le (maxKeySp_spec xs p hp) (le_max_left _ _)
  have hy : ∀ p ∈ ys, p.1 < K := fun p hp =>
    Nat.lt_of_lt_of_le (maxKeySp_spec ys p hp) (le_max_right _ _)
  rw [dotSp_eq_sum_range xs ys K hx, dotSp_eq_sum_range ys xs K hy]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private def maxKeySp3 (L : List (List (List (Nat × Int)))) : Nat :=
  L.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) 0
private lemma maxKeySp3_spec (L : List (List (List (Nat × Int)))) (i j : Nat) :
    ∀ p ∈ (L.getD i []).getD j [], p.1 < maxKeySp3 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have hr := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      . exact hr.2 p hm
  have h2 : ∀ (b : List (List (Nat × Int))) (init : Nat),
      init <= b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ c ∈ b, ∀ p ∈ c, p.1 < b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro b; induction b with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons c cs ih =>
      intro init
      let mid := c.foldl (fun a3 q => max a3 (q.1 + 1)) init
      have hc := h1 c init; have hcs := ih mid
      refine ⟨le_trans hc.1 hcs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      . exact Nat.lt_of_lt_of_le (hc.2 p hp) hcs.1
      . exact hcs.2 d hm p hp
  have h3 : ∀ (L' : List (List (List (Nat × Int)))) (init : Nat),
      init <= L'.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ b ∈ L', ∀ c ∈ b, ∀ p ∈ c,
        p.1 < L'.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro L'; induction L' with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons b bs ih =>
      intro init
      let mid := b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init
      have hb := h2 b init; have hbs := ih mid
      refine ⟨le_trans hb.1 hbs.1, fun b' hb' c hc p hp => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hm
      . exact Nat.lt_of_lt_of_le (hb.2 c hc p hp) hbs.1
      . exact hbs.2 b' hm c hc p hp
  have hgetD_mem : ∀ {α : Type} (l : List α) (k : Nat) (d : α), l.getD k d = d \/ l.getD k d ∈ l := by
    intro α l k d; rw [List.getD_eq_getElem?_getD]
    cases h : l[k]? with
    | none => left; rfl
    | some x => right; exact List.mem_of_getElem? h
  rcases hgetD_mem L i [] with hi0 | him
  . rw [hi0]; intro p hp; simp at hp
  . rcases hgetD_mem (L.getD i []) j [] with hj0 | hjm
    . rw [hj0]; intro p hp; simp at hp
    . exact (h3 L 0).2 _ him _ hjm
private def spHContribPQ (LH : List (List (List (Nat × Int)))) (p0 p1 q0 q1 : Nat) : Int :=
  let term (i j k l : Nat) : Int :=
    dotSp (getDSp2H LH i j) (getDSp2H LH k l)
  if p0 == p1 then
    if q0 == q1 then term p0 q0 q0 p0
    else term p0 q0 q1 p0 + term p0 q1 q0 p0
  else
    if q0 == q1 then term p0 q0 q0 p1 + term p1 q0 q0 p0
    else term p0 q0 q1 p1 + term p0 q1 q0 p1 + term p1 q0 q1 p0 + term p1 q1 q0 p0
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
private def spHermCheckRow (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int)))) (psIdx : List ((Nat × Nat) × Nat))
    (p0 p1 p : Nat) : Bool :=
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let lgp := getDSp2G LG p
  let rPP : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 p0 p1 - spHContribPQ LH p0 p1 p0 p1) -
    dotSp lgp lgp
  let offSum : Int := psIdx.foldl (fun acc ((q0, q1), q) =>
    if p == q then acc
    else
      let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 q0 q1 - spHContribPQ LH p0 p1 q0 q1) -
        dotSp lgp (getDSp2G LG q)
      acc + (if rPQ < 0 then -rPQ else rPQ)) 0
  rPP >= offSum
private def spHermCheckSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int)))) (lo len : Nat) : Bool :=
  ptsValid pts && q_den > 0 && S > 0 && T > 0 &&
  let psIdx := (pairsList pts.length).zipIdx
  ((psIdx.drop lo).take len).all fun ((p0, p1), p) =>
    spHermCheckRow pts p_num q_den S T LH LG psIdx p0 p1 p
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
private lemma spHContribPQ_symm (LH : List (List (List (Nat × Int)))) (p0 p1 q0 q1 : Nat) :
    spHContribPQ LH p0 p1 q0 q1 = spHContribPQ LH q0 q1 p0 p1 := by
  unfold spHContribPQ
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  . simp only [hp, hq, beq_self_eq_true, ↓reduceIte]; exact dotSp_comm _ _
  . simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
  . simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
  . simp only [hp, hq, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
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
private lemma spHerm_of_allRows (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hvalid : ptsValid pts = true) (hq_pos : 0 < q_den) (hS_pos : 0 < S) (hT_pos : 0 < T)
    (hall : ∀ x ∈ (pairsList pts.length).zipIdx,
      spHermCheckRow pts p_num q_den S T LH LG ((pairsList pts.length).zipIdx) x.1.1 x.1.2 x.2 = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let v : Nat × Nat -> ℂ := fun ij => z ij.1 * star (z ij.2)
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let L : Int := 4 * (q_den : Int)
  have hPhi_eq := phi_eq_cIntPQ pts p_num q_den hvalid g hsupp

  have hLH_nn : 0 <= (∑ p ∈ Pset, ∑ q ∈ Pset,
      ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
    let KH := maxKeySp3 LH
    have hKH_get : ∀ i j, ∀ p ∈ getDSp2H LH i j, p.1 < KH := maxKeySp3_spec LH
    have hreg :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l))) := by
      rw [sum_4tuple_regroup m]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hv_eq : ∀ i j k l, v (i, j) * star (v (k, l)) = u (i, l) * star (u (j, k)) := by
        intro i j k l; dsimp only [v, u]; rw [star_mul, star_mul, star_star]; ring
      have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
      simp_rw [hv_eq]
      unfold spHContribPQ
      rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
      by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
      . subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; ring
      . subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte, Int.cast_add,
          Complex.ofReal_add, hu_comm]; ring
      . subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte, Int.cast_add,
          Complex.ofReal_add, hu_comm]; ring
      . simp only [beq_iff_eq, hp, hq, ↓reduceIte, Int.cast_add, Complex.ofReal_add, hu_comm]; ring
    rw [hreg]
    have hgram :
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l)))) =
        ∑ r ∈ Finset.range KH,
          ((‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) * v (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ i j k l,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KH,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) := by
        intro i j k l
        rw [dotSp_eq_sum_range _ _ KH (hKH_get i j)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      have hswap :
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ∑ r ∈ Finset.range KH,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l)))) =
          ∑ r ∈ Finset.range KH,
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l))) := by
        calc _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ => ?_
      symm
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _

  let psIdx := (pairsList m).zipIdx
  have hpsIdx_uniq : ∀ p i1 i2, (p, i1) ∈ psIdx -> (p, i2) ∈ psIdx -> i1 = i2 := by
    intro p i1 i2 h1 h2
    rcases (mem_zipIdx_iff (pairsList m) p i1).mp h1 with ⟨hi1, he1⟩
    rcases (mem_zipIdx_iff (pairsList m) p i2).mp h2 with ⟨hi2, he2⟩
    have hnd_p := nodup_pairsList m
    exact (List.Nodup.getElem_inj_iff hnd_p).mp (he1.trans he2.symm)
  let pIdx : Nat × Nat -> Nat := fun p => (pairsList m).idxOf p
  have hpIdx_mem : ∀ p ∈ Pset, (p, pIdx p) ∈ psIdx := by
    intro p hp
    have hmem : p ∈ pairsList m := List.mem_toFinset.mp hp
    have hlt_i : pIdx p < (pairsList m).length := List.idxOf_lt_length_iff.mpr hmem
    exact (mem_zipIdx_iff (pairsList m) p (pIdx p)).mpr ⟨hlt_i, List.getElem_idxOf hlt_i⟩
  have hpIdx_inj : Set.InjOn pIdx Pset := by
    intro p1 hp1 p2 hp2 heq
    rcases (mem_zipIdx_iff (pairsList m) p1 (pIdx p1)).mp (hpIdx_mem p1 hp1) with ⟨h1, he1⟩
    rcases (mem_zipIdx_iff (pairsList m) p2 (pIdx p2)).mp (hpIdx_mem p2 hp2) with ⟨h2, he2⟩
    rw [← he1, ← he2]; congr 1

  have hLG_nn : 0 <= (∑ p ∈ Pset, ∑ q ∈ Pset,
      ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re := by
    let KG := maxKeySp3 LG
    have hKG_get : ∀ a, ∀ p ∈ getDSp2G LG a, p.1 < KG := fun a => maxKeySp3_spec LG (a / 8) (a % 8)
    have hgram :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ r ∈ Finset.range KG,
          ((‖∑ p ∈ Pset, ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) * u p‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ p q,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KG,
              ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
              ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) := by
        intro p q
        rw [dotSp_eq_sum_range _ _ KG (hKG_get _)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ p ∈ Pset, ∑ r ∈ Finset.range KG, ∑ q ∈ Pset,
                ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
                ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KG, ∑ p ∈ Pset, ∑ q ∈ Pset,
              ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
              ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
              star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _

  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let Rint : Nat × Nat -> Nat × Nat -> Int := fun p q =>
    T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 - spHContribPQ LH p.1 p.2 q.1 q.2) -
      dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q))
  have hR_nn : 0 <= (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    refine diag_dom_herm_nonneg Pset (fun p q => (Rint p q : ℝ)) ?_ ?_ u
    . intro p _ q _
      congr 1; dsimp only [Rint]
      rw [cIntPQ_symm pts p_num q_den p.1 p.2 q.1 q.2,
        spHContribPQ_symm LH p.1 p.2 q.1 q.2, dotSp_comm]
    . intro p hp
      have hchk_p := hall (p, pIdx p) (hpIdx_mem p hp)
      simp only [spHermCheckRow, decide_eq_true_eq] at hchk_p
      have hfold_eq :
          psIdx.foldl (fun acc ((q0, q1), q) =>
            if pIdx p == q then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                spHContribPQ LH p.1 p.2 q0 q1) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG q)
              acc + (if rPQ < 0 then -rPQ else rPQ)) 0 =
          ∑ q ∈ Pset.erase p, |Rint p q| := by
        have hstep : ∀ acc (x : (Nat × Nat) × Nat),
            (if pIdx p == x.2 then acc
             else
               let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
               acc + (if rPQ < 0 then -rPQ else rPQ)) =
            acc + (if pIdx p == x.2 then 0
             else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
               spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|) := by
          intro acc ⟨⟨q0, q1⟩, q⟩
          by_cases hEq : pIdx p == q
          . simp [hEq]
          . simp only [hEq]
            by_cases hlt0 : T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                spHContribPQ LH p.1 p.2 q0 q1) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG q) < 0
            . simp [hlt0, abs_of_neg hlt0]
            . simp [hlt0, abs_of_nonneg (not_lt.mp hlt0)]
        have hfeq : (fun acc (x : (Nat × Nat) × Nat) =>
            if pIdx p == x.2 then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
              acc + (if rPQ < 0 then -rPQ else rPQ)) =
            (fun acc (x : (Nat × Nat) × Nat) =>
              acc + (if pIdx p == x.2 then 0
               else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|)) :=
          funext fun a => funext fun b => hstep a b
        change psIdx.foldl (fun acc (x : (Nat × Nat) × Nat) =>
          if pIdx p == x.2 then acc
          else
            let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
              spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
            acc + (if rPQ < 0 then -rPQ else rPQ)) 0 = _
        rw [hfeq, foldl_add_eq_sum, zero_add]
        have hnd_z : psIdx.Nodup := nodup_zipIdx (pairsList m)
        rw [← List.sum_toFinset _ hnd_z]
        have hbij :
            (∑ x ∈ psIdx.toFinset,
              if pIdx p == x.2 then (0 : Int)
              else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|) =
            ∑ q ∈ Pset, if p = q then (0 : Int) else |Rint p q| := by
          refine Finset.sum_bij (fun x _ => x.1) (fun x hx => ?_) (fun x1 hx1 x2 hx2 h => ?_)
            (fun q hq => ⟨(q, pIdx q), List.mem_toFinset.mpr (hpIdx_mem q hq), rfl⟩)
            (fun x hx => ?_)
          . rw [List.mem_toFinset] at hx ⊢
            rcases (mem_zipIdx_iff (pairsList m) x.1 x.2).mp hx with ⟨hlt_i, heq⟩
            rw [← heq]; exact List.getElem_mem hlt_i
          . rw [List.mem_toFinset] at hx1 hx2
            have heq2 := hpsIdx_uniq x1.1 x1.2 x2.2 hx1 (h ▸ hx2)
            exact Prod.ext h heq2
          . rw [List.mem_toFinset] at hx
            have hq_mem : x.1 ∈ Pset := by
              rw [List.mem_toFinset]
              rcases (mem_zipIdx_iff (pairsList m) x.1 x.2).mp hx with ⟨hlt_i, heq⟩
              rw [← heq]; exact List.getElem_mem hlt_i
            have hx2 : x.2 = pIdx x.1 := hpsIdx_uniq x.1 x.2 (pIdx x.1) hx (hpIdx_mem x.1 hq_mem)
            rw [hx2]
            by_cases hpq : p = x.1
            . subst hpq; simp
            . have hne : pIdx p ≠ pIdx x.1 := fun h => hpq (hpIdx_inj hp hq_mem h)
              simp [hpq, hne, Rint]
        rw [hbij, ← Finset.add_sum_erase Pset _ hp]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
      have hint : (∑ q ∈ Pset.erase p, |Rint p q|) <= Rint p p := by
        dsimp only [m, S2, T2, psIdx, Rint] at hfold_eq hchk_p ⊢
        rwa [hfold_eq] at hchk_p
      have hreal : ((∑ q ∈ Pset.erase p, |Rint p q| : Int) : ℝ) <= (Rint p p : ℝ) := by
        exact_mod_cast hint
      simpa only [Int.cast_sum, Int.cast_abs] using hreal

  have hident :
      (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) =
      (T : ℝ) ^ 2 * (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    have hC :
        (((T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
          (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) : ℝ) : ℂ) =
        ((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) +
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) +
        (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)) := by
      rw [Complex.ofReal_mul, hPhi_eq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [Rint, S2, T2]; push_cast; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re] at hre
    have hTre : (((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q))).re =
        (T : ℝ) ^ 2 * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
      have : ((T : ℝ) ^ 2 : ℂ) = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hTre] at hre
    exact hre
  have hTS_pos : (0 : ℝ) < (T : ℝ) ^ 2 * (S : ℝ) ^ 2 := by positivity
  have hT2_nn : (0 : ℝ) <= (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi_nn : 0 <= 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    have hprod_nn : 0 <= (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) := by
      rw [hident]; nlinarith
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (p_num : ℝ) * Aval g ^ 2 <= (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by
    linarith
  calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
      = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
    _ <= ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hq_posR)
    _ = extraG g + (1 / 4 : ℝ) * Bval g := by field_simp [ne_of_gt hq_posR]
private lemma spHerm_of_slices3 (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hlen : (pairsList pts.length).length <= 45)
    (h0 : spHermCheckSlice pts p_num q_den S T LH LG 0 15 = true)
    (h1 : spHermCheckSlice pts p_num q_den S T LH LG 15 15 = true)
    (h2 : spHermCheckSlice pts p_num q_den S T LH LG 30 15 = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  simp only [spHermCheckSlice, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0 h1 h2
  rcases h0 with ⟨⟨⟨⟨hv, hq⟩, hS⟩, hT⟩, hall0⟩
  have hall1 := h1.2; have hall2 := h2.2
  have hall : ∀ x ∈ (pairsList pts.length).zipIdx,
      spHermCheckRow pts p_num q_den S T LH LG ((pairsList pts.length).zipIdx) x.1.1 x.1.2 x.2 = true := by
    intro x hx
    let L := (pairsList pts.length).zipIdx
    rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
    have hkL : k < (pairsList pts.length).length := by simpa [L] using hk
    have hLle : L.length <= 45 := by simp [L, hlen]
    by_cases hk15 : k < 15
    . apply hall0
      simp only [List.drop_zero]
      have hk' : k < (L.take 15).length := by simp [L]; omega
      have heq : (L.take 15)[k]'hk' = L[k]'hk := List.getElem_take
      rw [← heq]; exact List.getElem_mem hk'
    by_cases hk30 : k < 30
    . apply hall1
      have hk' : k - 15 < ((L.drop 15).take 15).length := by simp [L]; omega
      have heq : ((L.drop 15).take 15)[k - 15]'hk' = L[k]'hk := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk'
    . apply hall2
      have hk' : k - 30 < ((L.drop 30).take 15).length := by simp [L]; omega
      have heq : ((L.drop 30).take 15)[k - 30]'hk' = L[k]'hk := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk'
  exact spHerm_of_allRows pts p_num q_den S T LH LG hv hq hS hT hall g hsupp
private abbrev h1c := @spHermCheckSlice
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
private def all25 : List (Nat × Nat) :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),
   (3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
private def nz24 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),
   (3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
private def gridVw2 (G : Grid5) : Nat :=
  let eu := nz24.map fun u => (u, gridPop (gridShiftAnd G u.1 u.2))
  (all25.map fun x =>
    if gridGet G x.1 x.2 then
      ((eu.map fun e => if gridGet G ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum) ^ 2
    else 0).sum
private def baseH4 : Grid5 :=
  ((true,true,true,true,true), (true,true,true,false,false), rowEmpty, rowEmpty, rowEmpty)
private abbrev LNR := List (Nat × List Nat)
private abbrev L1M := List (List (List (Nat × Int)))
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def aP0 : List Nat := [0,2,4,5,10,11]
private def aH0 : L1M := [[[(10,-128),(11,-13)],[(2,420)],[(9,91)],[(4,413)],[],[(0,432),(19,5)]],[[(3,420)],[(10,50),(11,5)],[(2,419),(12,23)],[],[],[]],[[(8,91)],[(3,419),(13,23)],[(10,-128),(11,-11)],[(6,413)],[(0,432)],[]],[[(5,413)],[],[(7,413)],[],[(4,412),(14,18)],[(6,412),(16,18)]],[[],[],[(1,432)],[(5,412),(15,18)],[(10,129)],[(8,393)]],[[(1,432),(18,5)],[],[],[(7,412),(17,18)],[(9,393)],[(10,126),(11,24)]]]
private def aG0 : L1M := [[[(17,213)],[(8,358)],[(4,4325)],[(15,216)],[(0,4898)],[(12,305)],[(4,853),(6,464)],[(7,408)]],[[(1,4678)],[(3,4588)],[(2,4589)],[(14,220)],[(16,216)],[(11,324)],[(0,4892),(5,10),(18,210)],[(0,905),(5,534)]],[[(9,333)],[(10,333)],[(19,199)],[(20,172)],[(13,227)]]]
private theorem ok1_0_0 : h1c aP0 33 200 16 8 aH0 aG0 0 15 = true := by decide
private theorem ok1_0_1 : h1c aP0 33 200 16 8 aH0 aG0 15 15 = true := by decide
private theorem ok1_0_2 : h1c aP0 33 200 16 8 aH0 aG0 30 15 = true := by decide
private def aP1 : List Nat := [0,2,5,6,7,10]
private def aH1 : L1M := [[[(10,69),(11,248)],[(6,804)],[(0,853),(14,11)],[],[],[]],[[(7,804)],[(10,-169),(11,194)],[(8,332)],[(4,817),(18,6)],[(0,865)],[]],[[(1,853),(15,11)],[(9,332)],[(10,-114),(11,-151)],[(2,830),(12,34)],[(6,313),(16,7)],[(0,844),(20,3)]],[[],[(5,817),(19,6)],[(3,830),(13,34)],[(10,-8),(11,66)],[(2,834)],[(4,827)]],[[],[(1,865)],[(7,313),(17,7)],[(3,834)],[(10,146),(11,-211)],[(8,803)]],[[],[],[(1,844),(21,3)],[(5,827)],[(9,803)],[(10,257)]]]
private def aG1 : L1M := [[[(16,422)],[(19,334)],[(17,411)],[(2,9246)],[(1,9640)],[(3,9233)],[(14,427)],[(1,8616),(6,673)]],[[(9,513)],[(18,379)],[(0,9648)],[(3,1376),(11,483)],[(8,592)],[(0,8514),(4,729)],[(20,297)],[(0,1904),(4,53),(5,711)]],[[(7,647)],[(10,488)],[(12,453)],[(15,424)],[(13,438)]]]
private theorem ok1_1_0 : h1c aP1 33 200 32 8 aH1 aG1 0 15 = true := by decide
private theorem ok1_1_1 : h1c aP1 33 200 32 8 aH1 aG1 15 15 = true := by decide
private theorem ok1_1_2 : h1c aP1 33 200 32 8 aH1 aG1 30 15 = true := by decide
private def aP2 : List Nat := [1,3,4,5,6,10]
private def aH2 : L1M := [[[(10,-51)],[(2,420)],[(3,420)],[(4,405)],[(6,405)],[]],[[(3,420),(13,22)],[(10,128)],[(8,103),(16,3)],[(0,432)],[],[]],[[(2,420),(12,22)],[(9,103),(17,3)],[(10,128),(18,3)],[],[(0,432),(14,5)],[]],[[(5,405)],[(1,432)],[],[(10,-128)],[(8,346)],[(6,410)]],[[(7,405)],[],[(1,432),(15,5)],[(9,346)],[(10,-128)],[(4,410)]],[[],[],[],[(7,410)],[(5,410)],[(10,23),(11,68)]]]
private def aG2 : L1M := [[[(4,3387),(8,1918)],[(9,1348)],[(10,1348)],[(17,959)],[(18,959)],[(1,18778)],[(13,1018)],[(4,17173)]],[[(11,1249)],[(0,19590)],[(2,18552)],[(16,1013)],[(0,19585),(19,443)],[(12,1228)],[(3,18552)],[(14,1018)]],[[(1,8452),(20,188)],[(6,3460)],[(15,1018)],[(7,3460)],[(5,3541)]]]
private theorem ok1_2_0 : h1c aP2 33 200 16 32 aH2 aG2 0 15 = true := by decide
private theorem ok1_2_1 : h1c aP2 33 200 16 32 aH2 aG2 15 15 = true := by decide
private theorem ok1_2_2 : h1c aP2 33 200 16 32 aH2 aG2 30 15 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,6,8,9,10,11,13,15,16,20]
private def cSh0 : LNN := [[11,0,1,1,0,3,5,6,7,8,10,7,11,2],[0,11,0,1,1,2,4,5,11,7,9,8,7,3],[1,0,11,0,1,6,3,4,10,11,8,9,8,4],[1,1,0,11,0,5,2,3,9,10,7,10,9,5],[0,1,1,0,11,4,6,2,8,9,11,11,10,6],[3,2,6,5,4,11,1,1,6,2,4,11,7,8],[5,4,3,2,6,1,11,0,4,5,2,9,10,10],[6,5,4,3,2,1,0,11,3,4,6,8,9,11],[7,11,10,9,8,6,4,3,11,0,1,2,3,7],[8,7,11,10,9,2,5,4,0,11,1,6,2,11],[10,9,8,7,11,4,2,6,1,1,11,4,5,9],[7,8,9,10,11,11,9,8,2,6,4,11,0,2],[11,7,8,9,10,7,10,9,3,2,5,0,11,6],[2,3,4,5,6,8,10,11,7,11,9,2,6,11]]
private def cU0 : LU1 := [[(1,6,7,20000),(4,6,7,20000),(4,6,7,20000),(1,6,7,20000),(1,5,13,20000),(1,5,13,20000),(1,5,13,20000),(5,7,8,20000),(1,5,13,20000),(5,7,8,20000),(1,6,7,20000),(1,6,7,20000),(4,6,7,20000),(4,6,7,20000),(5,7,8,20000),(5,7,8,20000),(1,9,11,20000),(3,10,11,20000),(3,10,11,20000),(1,9,11,20000),(1,9,11,20000),(1,9,11,20000),(3,10,11,20000),(4,10,12,20000),(3,10,11,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000)],[(3,7,13,20000),(7,8,13,20000),(7,8,13,20000),(3,7,13,20000),(6,7,9,20000),(6,7,9,20000),(3,7,13,20000),(6,7,9,20000),(6,7,9,20000),(3,7,13,20000),(7,8,13,20000),(7,8,13,20000)],[(3,6,7,20000),(3,6,7,20000),(3,6,7,20000),(3,6,7,20000),(6,8,12,20000),(6,8,12,20000),(6,8,13,20000),(6,8,13,20000),(4,8,12,20000),(4,8,12,20000),(6,8,12,20000),(6,8,13,20000),(4,8,12,20000),(4,8,12,20000),(6,8,13,20000),(6,8,12,20000)],[(7,8,12,20000),(7,8,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(7,8,12,20000),(7,8,12,20000)],[(6,12,13,20000),(6,12,13,20000),(6,12,13,20000),(6,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(326103,[10258,12647,10025,12081,12262,11609,9727,8007,10949,8253,11613,11325,11024,10935,8717,8677,11215,11483,9741,8340,11575,11358,8167,8207,9055,9757,8243,11486,10524,10244,9810,8789]),(345183,[12438,8016,13254,9497,16087,11916,15362,12195,11750,9070,8478,9110,8845,7740,7201,7500,8263,4563,5865,16076,18848,12290,11935,12333,11644,7647,10822,10653,15910,9369,6400,14106]),(302280,[8871,10117,10562,3511,7587,14447,11254,6779,8630,6970,6723,10510,2556,9404,12835,9208,10985,11485,11529,14913,10883,10073,11625,8909,11929,11943,10721,10011,7377,7041,11239,1653]),(323509,[14500,11486,10652,3249,1376,13039,10106,7056,10487,8506,9006,13709,6866,12199,7400,10335,12723,11954,11723,14364,11453,14760,14053,10299,13703,10214,8568,8549,6548,6613,12817,5196]),(345608,[6309,8770,13122,10041,17053,10832,10323,12381,13782,7613,7892,13219,7868,4928,8801,13840,11296,9519,4040,13318,11017,14239,14930,15031,12217,10201,6939,8040,16433,12644,7817,11153]),(329411,[8716,8570,8458,20632,10641,6333,15345,8403,8834,11854,13087,10439,7522,7890,11886,14708,10242,9642,8879,14838,8501,12603,4556,12078,14260,8525,12295,9248,1820,9765,10047,8794]),(323821,[7016,15780,11774,5365,14016,9385,10540,8387,10019,15902,7461,13038,12229,7365,15846,3680,11741,8332,11031,10402,4313,6654,12831,8530,11559,6761,7012,11527,7318,12637,10633,14737]),(324138,[9550,6133,9196,7748,10321,9322,10048,14050,8591,8283,4198,7886,17632,14812,8955,7571,7842,11576,14204,8271,5153,15479,4113,11372,16855,11335,11319,13160,12315,8835,8007,10006]),(333504,[4253,11641,10388,8641,5052,9738,17458,12200,9942,8834,14805,9738,14634,12282,9649,10124,14986,15802,4627,11191,9668,4647,11016,9828,5902,13218,17250,8844,12324,7557,6555,10710]),(339445,[9426,8729,12476,12112,9200,10494,5478,14160,5426,15873,15090,12113,7671,14727,9105,13557,7378,12180,14879,9754,11581,8378,13781,8248,11304,2749,10251,12005,15380,12246,6753,6941]),(332473,[9811,4371,11839,8811,13942,9719,9412,11631,16439,8828,14250,10827,11921,12764,14219,12637,7635,4645,13762,4197,16214,7186,11911,10609,10024,11830,8506,5712,5094,9361,15163,9203]),(351098,[11285,9808,9835,8209,8375,10924,17446,16512,14269,13382,14331,12559,13724,7026,5476,8595,14445,17581,11460,7374,11206,3582,9649,13883,8035,12072,12730,7976,11097,9485,8835,9932]),(332762,[11546,10742,16667,16046,3977,11538,12795,8824,8927,11316,7385,6594,7249,9908,12713,11957,10731,8164,8907,5912,7776,9258,10494,11587,8388,16612,5037,13210,14108,10368,9833,14193]),(355160,[13084,13949,5087,13472,11984,6836,8575,12843,16311,8935,10293,8275,4533,12639,13044,7290,8030,12902,9778,10715,7703,10854,14720,7767,11494,13078,16902,14377,13975,9694,13434,12587])]
private def n0_1 : LNR := [(334301,[10611,9589,12609,8998,12531,11463,7823,7523,10492,12051,8544,10877,11455,9928,11667,11248,9839,12593,9327,10599,11096,9189,8896,9882,10143,11306,12722,10475,11261,9244,11543,8777]),(335705,[10999,5669,11584,10645,11485,11921,8771,10852,14087,12453,10605,15625,9253,8154,7740,6738,11431,5845,4067,13028,12221,14240,13689,15274,12768,8244,6768,8060,17163,9533,6249,10544]),(322442,[5762,12545,10557,5327,7931,10886,13432,6812,10751,6929,9165,9521,4390,11138,6761,13289,11393,15695,11168,14079,12001,14273,13283,8237,15530,13036,4505,10220,7783,9942,11371,4730]),(295164,[5653,10496,8363,6735,4334,15632,14116,8214,11101,7171,7337,12337,4814,10554,7673,8120,7866,13883,10534,10493,13866,13580,10211,3156,9644,10233,6967,10122,7536,10246,10856,3321]),(367255,[14069,14335,6409,13369,11863,8649,8755,10702,18291,9004,9908,8094,4723,13495,12913,4531,11524,12389,13063,9773,8047,12136,13364,11590,11495,11901,16801,14251,13857,12093,12931,12930]),(318842,[8538,10712,6794,10327,11584,17658,6381,10029,13686,10300,12257,6265,15301,9793,4806,12769,8763,6821,15717,12947,4582,11003,10759,7478,8043,11923,11476,7943,8486,8136,5849,11716]),(320308,[5585,17755,12645,8082,10653,8649,9906,11723,9608,13035,6914,11841,13898,7909,14339,5275,13648,7449,8699,11975,5281,10241,11520,5451,9697,4883,7374,10275,7543,7082,14747,16626]),(339744,[10031,12099,13571,15653,6664,12623,12594,9362,4336,12728,12028,9066,8641,6585,9858,9819,7611,8488,14117,5316,11262,7988,9558,10981,10672,18213,6310,9223,15285,9750,15716,13596]),(342451,[11399,9953,11349,8512,8632,9438,19361,15162,13469,11942,11849,13241,13602,11603,6973,9916,14161,15029,9265,8077,7027,6874,9939,13285,4259,11130,13421,7761,11651,9155,8274,6742]),(276058,[9080,8307,9279,8167,5961,3793,4288,8860,9275,7800,10900,4996,9672,5383,7065,6779,7888,12175,7178,10501,10054,8530,10912,14937,5038,7657,10693,8895,6783,12345,11576,11291]),(337923,[9958,9799,13884,12214,7726,11078,6611,13787,4211,12484,13572,11496,8614,15274,11657,14408,7395,11330,13068,9582,10234,5867,14879,9206,11173,1807,10477,13859,15000,14173,5052,8048]),(347079,[13086,11083,7258,7240,11672,9215,18768,15200,8328,12209,13391,10618,12479,10124,10726,11696,16824,16759,8427,8491,10114,6985,11358,12857,7507,13074,10745,7500,11536,6042,7455,8312]),(336273,[10549,8207,7650,19867,8286,8295,14577,9324,9209,14505,12150,12037,9061,7781,15495,12716,9334,10628,8031,16094,9954,11982,3954,9854,14229,7987,13136,10541,2303,9716,8792,10029])]
private def n0_2 : LNR := [(332466,[9827,10362,10952,10345,11529,11841,9266,9087,9737,11322,9820,11335,12408,9189,10560,9327,10361,12246,8339,8280,12831,11566,9916,8461,8462,11233,10996,14202,9195,9759,9463,10249]),(336628,[9480,7447,11544,11552,13455,14349,11006,12729,13916,7335,10047,12857,9481,9249,11871,8607,9697,6942,4404,14700,13944,13420,9645,12067,11984,8415,5272,7641,19181,7573,5929,10889]),(311225,[10336,12193,11808,3070,5470,11578,14108,7943,10552,8827,7822,8497,3320,9321,9675,11179,7445,12296,13093,14028,15410,12200,12967,6715,13391,10334,9369,9812,5905,4996,11476,6089]),(309682,[11359,6501,11270,5233,12567,6430,12166,13798,7396,8452,5639,9544,13160,14436,5978,5960,9542,6468,10509,9827,4241,12626,4746,12260,13421,14135,11446,13191,7213,12643,8184,9341]),(338326,[7427,9984,7441,13220,8587,9394,14294,8997,11445,14390,14642,10505,7983,5948,14872,17687,9612,10872,5697,11827,8818,12547,2058,11333,16080,7665,13330,10410,7128,11524,9246,13363]),(331692,[10453,15780,5357,11989,13191,14865,9404,8425,11424,14356,10054,4540,13509,8902,7187,14064,7746,4248,14102,10155,9479,13781,12574,9392,6315,13066,13589,5231,10302,11957,8793,7462]),(366478,[10772,4786,14134,10401,12322,11730,11108,10549,16155,7717,10783,7884,12605,14402,12726,12905,12672,6916,12786,6496,17267,10388,12770,14726,9883,9073,12832,8516,6148,12906,19553,12567]),(319422,[10122,9981,15749,15288,7029,12020,12689,7140,5020,7690,11478,10881,7933,9133,8987,10409,8914,7727,11717,5583,5802,6441,12408,11301,9858,17231,4514,11381,11337,9474,10387,13798]),(342243,[6530,9509,13342,10541,9755,8781,7242,14271,3043,12309,17007,11964,8111,15245,8837,14702,10846,10332,13090,13559,10036,10192,11802,7218,9830,5145,11095,14198,12911,13649,8951,8200]),(289880,[10101,11560,2029,9480,8572,4894,5394,8464,6645,7462,10053,8497,8036,8955,7162,8236,11821,12690,12004,9695,15546,10979,6461,14678,4074,6844,6105,7256,10561,11108,11339,13179]),(342859,[11530,11205,16476,11706,11113,8479,5980,15724,6185,10355,14730,13846,7364,13412,8820,16056,9412,11018,15838,9096,9640,11192,10735,7825,8748,6204,9950,11898,11968,12062,7227,7065]),(333654,[12436,12735,4722,11126,10204,15064,9451,6317,11741,12780,6263,9647,15323,10357,7572,17399,8159,5975,13870,13662,8715,10271,13976,8169,5880,12589,13228,6339,10114,13649,5785,10136])]
private def n0_3 : LNR := [(346504,[10810,12719,11103,9526,12311,10640,12133,9053,7856,9862,10232,12635,12285,11734,11628,10574,8858,11748,9568,10856,12487,10684,10159,12505,7978,11406,11436,12129,9972,10461,10732,10424]),(343717,[12460,5603,13940,12310,16796,12096,11209,12254,15544,7934,9303,13299,9312,5582,10404,8352,11844,7446,10292,15020,12048,13355,12435,13296,9063,7228,6179,11354,16182,7770,5899,7908]),(325318,[6647,14147,10968,9543,14298,9693,8599,9519,10301,14515,8682,13499,14613,8002,13305,3431,12088,11131,12227,12202,6390,7928,13383,5021,12677,6981,7218,8219,6527,8617,11979,12968]),(340586,[13427,13659,3018,12336,15493,9271,12098,7248,11413,9801,11607,5145,4640,11849,13120,7105,10778,8505,12678,9335,9435,11049,12071,8451,11245,12646,14083,9435,16656,13423,14350,5216]),(330254,[9917,8798,9205,16871,7131,10431,13856,6681,11461,14756,11427,12453,8409,6369,12913,14887,8041,10437,4655,10363,8859,13000,4006,10660,15959,6275,15612,11332,4429,10408,9800,10853]),(275743,[8351,4844,6317,8714,9324,2082,4880,7671,9317,8852,9391,10025,8077,6914,9312,6569,7356,13652,10199,8846,13620,7927,8832,13790,4240,7467,8063,6865,8088,17191,7707,11260]),(339687,[9757,10141,15023,9465,10861,12609,6638,14317,17209,10485,12036,6564,9413,14117,13465,12074,8137,6911,12019,4360,12914,10395,9471,14570,8990,9601,9834,9686,4439,7088,15312,11786]),(346192,[9959,12073,9829,9439,9886,12490,14385,16077,13070,12540,13816,10406,10782,8619,4733,8976,16802,17642,9785,5154,10646,3691,11019,13637,10567,12157,13975,7283,11495,8472,7554,9233]),(337450,[7507,5688,10092,9073,12902,8242,8042,12156,16796,8289,12832,11744,12510,13609,15966,16970,9630,6549,12600,2975,14583,8219,12699,9772,9501,10747,9485,7594,6500,8906,16623,8649]),(294921,[12856,11643,8476,10149,3753,3665,7194,11158,9993,6622,11167,6118,14103,4986,12257,6575,10385,11645,9754,11186,12687,12742,5109,10346,3472,8836,7782,5869,8329,15475,8809,11780]),(308027,[7165,16502,12470,9215,11043,8582,9804,8490,9755,12401,7699,11278,15408,6844,10135,6924,10361,8014,6529,10005,4156,6672,15451,5822,10820,2060,6665,11521,9421,9133,15727,11955])]
private def n0_4 : LNR := [(338515,[12337,11419,9772,7647,11036,13818,11219,7941,8619,10781,12205,10680,11683,9977,10634,10517,12017,10180,8490,9682,10242,10136,9199,12180,10601,10769,9503,13072,9969,10977,10607,10606]),(333190,[8767,11415,8803,11636,9580,17256,4394,8590,12283,14423,9478,7597,14213,8237,5767,12267,8893,7096,13618,13840,8668,13643,10463,8408,7240,14111,16562,6183,10148,12582,6529,10500]),(307923,[12462,3050,7737,8030,9605,7285,12077,13960,5583,7445,5134,10700,15433,13276,8274,7355,7652,6726,11652,6352,6682,14017,5204,9516,17698,9513,12693,11369,11336,10102,8930,11075]),(355225,[14637,17459,7442,10662,13273,6584,8913,10346,13784,6887,11984,13500,4920,14410,13243,5836,8248,10568,9851,9647,8211,10950,11665,8257,10885,14588,16027,11965,13671,13801,12079,10932]),(346795,[9846,10658,15035,10226,9445,8242,4939,14589,5033,15013,17951,13157,7396,15781,6941,12725,12814,10552,15286,12685,10912,9825,9703,8339,11093,4456,9378,12934,13849,12480,7543,7969]),(289005,[11154,7967,7179,9671,7391,3410,5399,9687,7475,7780,11515,4349,10518,6146,11230,6483,9915,12997,8182,9573,11432,11216,11637,15479,4668,8781,7280,8986,7965,15146,8700,9694]),(328451,[7862,8301,16297,15278,6068,10793,14136,7107,7964,9149,10255,6186,9039,10776,9622,12920,6847,10189,11056,7381,7129,8066,10466,8937,9303,16990,5799,11993,15532,9212,12044,15754]),(325986,[10181,7403,15087,15322,7102,10853,12883,6373,5427,10601,6316,9861,6435,9659,12777,9248,12572,8149,15888,8298,9467,6605,8308,10004,7481,16047,6626,10044,15080,9977,11451,14461]),(358095,[9540,6693,13200,9927,9768,10370,9709,11105,17862,8240,11196,11060,13168,15810,15022,12997,11358,5196,13546,6731,15360,7354,14467,15409,9117,10352,11707,10182,4313,9850,16429,11057]),(327638,[11303,8286,8527,10331,12226,10457,11824,16792,6364,4087,2420,8646,15198,10722,6419,10823,9172,10431,11189,7575,10767,9534,7454,10227,18253,9892,11950,11142,9537,13016,11173,11901])]
private def n0_5 : LNR := [(344722,[12391,11273,9379,10470,11082,10996,10570,9350,8347,12058,8866,10890,12598,12411,11016,12091,8572,11673,7811,11436,11872,10180,11448,11589,8878,10578,9942,12880,9922,10752,11514,11887]),(324176,[8713,13145,12201,6215,3974,16052,11253,9343,12201,5879,9762,9655,6619,12929,10848,8087,6549,16856,10732,11883,12725,16714,11103,8087,12792,11049,6312,9388,5913,9277,10749,7171]),(317809,[4299,10820,8347,5872,2936,13692,13448,10571,8638,5822,9273,9225,5973,13183,11780,10903,12652,13615,9307,14811,12884,12398,13629,5873,10239,12968,8736,12333,8288,9856,11161,4277]),(311648,[8443,6825,8320,6963,11078,5731,10873,14375,7709,8198,3820,7207,16862,13241,8223,10144,7756,8700,13219,7595,7416,13770,5500,9281,16116,11307,11428,13689,13048,7427,9606,7778]),(344620,[14040,12913,3343,11723,11377,10484,10924,8834,14203,5839,10032,11000,4421,13501,13020,6000,11721,9118,13812,11301,9145,6450,9847,10366,10085,9279,16073,12683,14503,12593,13449,12541]),(339068,[13951,13280,7180,11136,7636,13785,8579,10411,12897,10790,10641,9523,16978,5230,11442,13938,8701,5837,15304,13284,8798,13146,11821,7913,7387,13429,12188,5327,9664,14498,4219,10155]),(324044,[10323,6691,15901,15269,7025,10226,11916,4663,7349,10093,12006,9387,10092,9018,10140,10373,9879,8241,11058,8720,8089,9629,9319,6125,9711,16725,6174,11289,17015,4902,12517,14179]),(326389,[12023,8567,8510,6042,9807,10816,14896,14076,12632,12697,13470,12596,10064,11527,6407,13406,14097,17524,6039,6274,7147,2837,10163,9481,9698,11916,12217,4892,10870,6620,6901,12177]),(343832,[14066,11810,17055,8351,10410,9480,9352,13560,4040,12876,16265,9629,6593,10773,10504,12763,9847,9598,13347,8673,16021,9758,11294,6327,12075,2881,14231,12104,13749,11279,6442,8679])]
private def n0_6 : LNR := [(336384,[10831,12176,11877,12924,10569,10453,9111,9011,9812,11150,9221,10147,14222,11464,9678,10512,9452,11751,8124,11411,10298,8854,9658,12107,11215,10142,10158,10088,11014,10116,11496,7342]),(339622,[10592,6653,11969,10612,13072,13186,16227,13850,15140,10409,7984,14187,7695,10160,6387,6997,7194,4928,4164,16509,15051,12815,12605,15191,7242,8768,7646,9773,15148,8562,7110,11796]),(320828,[11463,14229,9018,10398,13170,14151,5547,9206,9840,7830,10495,11477,12777,8669,5919,19203,7785,4678,14336,10149,6832,11949,12004,6646,6338,11976,13001,5368,8400,11216,6184,10574]),(339154,[7041,16700,10307,8646,10914,7553,11838,14321,9214,14904,8472,13050,14774,8558,16445,4115,12369,9016,10724,12401,9416,13143,11681,4521,7349,7418,6635,10266,9080,9494,14839,13950]),(353286,[13525,14420,3948,13052,11133,7380,9245,11130,16650,7878,9915,9989,4840,12021,14182,8566,9827,11845,13587,10324,5151,11076,11939,11806,9723,10314,13421,14136,17285,11667,14896,8415]),(266494,[12223,7163,6430,9209,6536,1147,4940,5180,7904,10176,9086,6365,8249,6183,7208,9268,10659,12313,6450,8426,10842,11797,11494,11334,4116,6496,9868,6866,7652,8754,10902,11258]),(349304,[9305,6293,11738,10709,11534,15975,9655,12278,11160,5296,9221,9550,12225,9665,13602,13779,13013,7493,12514,6879,18182,5461,12096,11241,10588,7926,12251,9054,6336,12997,18666,12622]),(360256,[8709,7182,16957,8882,10398,8596,8645,8931,16820,6482,11098,11594,12745,13416,13298,12818,14764,5998,13832,7176,15655,10100,12986,15445,9466,10429,12556,9722,4374,12033,16590,12559])]
private def n0_7 : LNR := [(329982,[12781,8125,8426,9912,13082,12181,8913,10648,8129,11159,11293,10601,10145,10256,11510,10302,11527,11122,8688,9729,9105,10518,11501,10412,9229,11355,8084,12354,7960,10655,9560,10720]),(335540,[9571,11332,10188,18736,10923,8632,14352,7977,10891,8965,13511,9649,9142,9117,15500,11704,9956,12269,10734,16054,8826,12615,3798,12769,15266,8974,10892,7344,2606,7626,6400,9221]),(331704,[8839,10153,7994,10212,10552,16033,8246,8201,11517,10523,11044,8717,15852,4048,6282,14118,10823,5913,16144,14418,8961,10265,12796,6167,6662,13041,15951,7520,9817,12188,7361,11346]),(322574,[11587,9611,5377,8920,10787,5925,12152,12268,6388,5861,6117,11557,15511,13094,3149,9649,10764,7940,13204,7384,12020,13976,5725,10621,16662,10124,9551,15379,11164,8868,9881,11358]),(336352,[12581,10797,17955,9274,11324,11842,6747,12764,3408,11030,13400,10401,7300,14064,8129,13571,11544,10350,11966,11549,9947,7703,9367,8822,12384,3257,12167,8624,14094,13330,9549,7112]),(275797,[9101,6326,7229,6109,7724,1893,5445,6713,11119,8930,10716,8298,10523,5704,10859,8852,8273,11009,8363,8835,11763,6766,6941,13704,5518,7163,8971,7707,11589,17195,8412,8047]),(341545,[9329,8321,14210,14270,5899,9339,14319,6301,8155,14083,11330,10419,6937,9124,7811,9789,9310,10032,14527,7256,8086,9284,12698,11917,12612,17353,3793,10897,14369,12773,12545,14457])]
private def n0_8 : LNR := [(326364,[11705,12154,10731,9066,11432,8871,9462,10057,11232,12967,8250,8050,8932,11119,10191,12109,10194,10242,8106,11784,10547,6997,10337,10129,10433,11813,9102,11568,8889,9450,11022,9423]),(338742,[12607,7742,11557,13744,11840,13741,8726,13308,12033,7503,8721,13601,11272,8389,10840,8096,10183,5696,3116,16017,15930,11669,11720,12427,11456,10209,7984,8902,17444,5985,7029,9255]),(310409,[10500,10850,10697,8432,5301,15276,13207,6733,11208,8552,6273,10763,7704,13054,8178,8615,10646,16016,11112,9072,9772,16243,11803,6754,8876,7981,6080,9879,6591,9377,13041,1823]),(343441,[14779,12999,6820,13738,9804,8656,7459,12371,16103,8099,12086,10427,5422,11309,12993,4536,12375,11021,8979,5821,4546,11022,12809,7069,13447,11873,15331,12842,13029,13440,12233,10003]),(337493,[9669,9005,8439,13461,10193,10398,15760,8357,9831,13275,12575,12276,5245,4546,13797,14564,7468,8945,9168,12834,9763,14148,6190,13663,14615,6314,14324,14169,2180,10452,7742,14127]),(344124,[8530,10419,8851,4906,8327,12549,15414,14852,11873,14462,12433,11308,11578,9450,11397,13744,16400,15818,7086,8326,5791,10818,8218,12859,6012,10508,12956,7038,13269,6777,8655,13500])]
private def n0_9 : LNR := [(339442,[11756,10672,9924,9285,11862,10930,9345,8437,10184,12433,10261,12336,11509,10255,9803,11760,9393,11824,8697,10916,11835,9278,7942,10683,9539,12031,9635,14289,9406,11648,11295,10279]),(312935,[12813,8740,9769,4325,5047,14222,13504,9893,10491,9289,7100,9108,3395,12461,9665,10650,10483,13232,9436,13630,12316,12606,12037,5151,12964,10577,6599,7786,5882,11119,11911,6734]),(318727,[11949,7845,10274,6339,14023,6375,14077,13161,7083,7587,5310,5618,14629,12279,7421,7620,6038,9396,12234,8749,11780,12152,8714,8932,15958,10704,13289,13699,9624,7248,5337,13283]),(355463,[15123,14634,5958,11009,14234,7430,9627,8697,14325,7152,13090,7922,4430,12914,10266,7490,9977,12684,12683,11578,5624,9555,11293,10370,13191,11564,14819,11423,16169,11300,16488,12444]),(332264,[7874,7646,14022,15494,9025,10537,13375,6262,4605,13289,8904,8071,5512,8537,11705,9898,11363,9391,13311,6503,10533,8436,10685,10962,10718,18399,6875,9829,14734,8902,12477,14390])]
private def n0_10 : LNR := [(335001,[10811,9529,10778,9240,10691,11960,7829,9643,10389,11606,8899,10762,12289,10431,12410,10079,11975,10829,8380,11490,11169,8389,8063,10205,9516,12597,10235,13818,10469,10624,10806,9090]),(343942,[12082,12353,7462,8306,6554,15167,6329,8349,11315,11732,10587,11867,14626,8779,8065,13541,10742,5319,15981,15214,7289,13607,15503,11235,8253,13273,15007,7739,9417,8249,7493,12507]),(334800,[6905,17191,14006,8786,14980,8031,9148,7843,9500,12036,6525,14362,13512,9810,12690,6880,11983,12703,8821,11846,7939,8175,15042,5661,14581,6246,6778,6267,8845,12302,10640,14766]),(278199,[9221,10582,8279,7760,6614,3901,4979,7777,6370,5947,11546,7834,10007,8306,9976,5899,7194,12926,7838,10443,14212,9976,5540,13429,4024,8953,10933,4594,10029,11288,9362,12460])]
private def n0_11 : LNR := [(336531,[11696,9234,9582,11454,11984,12439,9582,10267,10584,12520,9981,8463,11189,11952,9411,10957,12609,9780,7911,11258,9746,9728,9818,11492,9881,10668,8182,13606,8153,11001,10741,10662]),(338918,[6338,11231,11143,11802,15919,10021,9466,12489,11637,11827,9663,11885,8152,9220,10304,8453,9828,4263,4637,13466,16790,14916,12327,15366,12087,12808,8925,6061,16365,9088,6907,5534]),(357135,[14539,12115,7937,12074,10523,9909,8360,13217,14213,5819,14031,8762,6603,10829,11580,5506,9753,10730,9253,13105,6696,11907,11473,8238,10392,14541,17504,13712,14262,12668,15966,10918])]
private def n0_12 : LNR := [(327483,[10021,8742,10618,11582,12512,10934,8733,8922,10928,11576,11672,9858,12380,9453,10317,8891,8524,12616,9493,8953,11215,11213,9255,8244,9184,10757,9746,12728,10156,7261,11382,9617]),(302552,[9030,4802,8786,7631,10283,9141,9619,14840,6177,6467,3355,10765,14600,13619,7150,7125,8523,7344,13355,5521,5061,12802,7023,12352,17039,9795,12603,11951,9333,8339,8447,9674])]
private def n0_13 : LNR := [(325836,[10117,11991,9186,9191,12315,10661,8568,10061,10208,10404,12434,9538,9948,12018,9406,11266,11432,9340,8545,9712,10325,8856,8356,10286,10496,12424,7637,13481,8386,10261,8838,10149])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 8192 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 67108864 10316 3405435392 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 67108864 10316 3405435392 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 67108864 10316 3405435392 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,2,3,5,6,7,9,10,11,12,13,15,16,20]
private def cSh1 : LNN := [[11,1,1,2,3,4,6,7,8,9,10,7,11,2],[1,11,0,5,6,2,4,10,11,7,8,9,8,4],[1,0,11,4,5,6,3,9,10,11,7,10,9,5],[2,5,4,11,0,1,0,2,3,4,5,7,8,7],[3,6,5,0,11,0,1,6,2,3,4,11,7,8],[4,2,6,1,0,11,1,5,6,2,3,10,11,9],[6,4,3,0,1,1,11,3,4,5,6,8,9,11],[7,10,9,2,6,5,3,11,0,1,1,2,3,7],[8,11,10,3,2,6,4,0,11,0,1,6,2,11],[9,7,11,4,3,2,5,1,0,11,0,5,6,10],[10,8,7,5,4,3,6,1,1,0,11,4,5,9],[7,9,10,7,11,10,8,2,6,5,4,11,0,2],[11,8,9,8,7,11,9,3,2,6,5,0,11,6],[2,4,5,7,8,9,11,7,11,10,9,2,6,11]]
private def cU1 : LU1 := [[(1,8,10,20000),(2,7,9,20000),(2,7,9,20000),(1,8,10,20000),(4,7,12,20000),(4,7,12,20000),(5,10,11,20000),(5,10,11,20000),(4,7,12,20000),(4,11,12,20000),(4,11,12,20000),(4,7,12,20000),(1,8,10,20000),(1,8,10,20000),(2,7,9,20000),(2,7,9,20000),(5,10,11,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(2,11,12,20000),(2,7,8,20000),(2,7,8,20000),(2,11,12,20000),(10,11,13,20000),(6,8,13,20000),(6,8,13,20000),(10,11,13,20000),(3,10,12,20000),(3,10,12,20000),(3,10,12,20000),(6,11,12,20000),(6,11,12,20000),(3,10,12,20000),(2,11,12,20000),(2,11,12,20000),(10,11,13,20000),(6,11,12,20000),(6,11,12,20000),(10,11,13,20000),(2,7,8,20000),(2,7,8,20000),(6,8,13,20000),(6,8,13,20000)],[(6,7,12,20000),(6,7,12,20000),(9,11,13,20000),(9,11,13,20000),(5,8,11,20000),(5,8,11,20000),(6,7,12,20000),(6,7,12,20000),(9,11,13,20000),(5,8,11,20000),(8,9,13,20000),(8,9,13,20000),(5,8,11,20000),(9,11,13,20000),(8,9,13,20000),(8,9,13,20000)],[(6,11,12,20000),(6,11,12,20000),(4,12,13,20000),(4,12,13,20000),(6,11,12,20000),(6,11,12,20000),(4,12,13,20000),(4,12,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(293465,[8915,10222,7655,7889,8934,11217,6257,10619,7812,9721,10086,9096,7671,9880,10085,7883,8625,9616,9608,10807,7655,9408,7800,7746,11366,11986,8596,6907,8787,11235,9408,9973]),(287109,[10388,11386,10783,12032,13874,6383,14548,5517,6565,10264,9984,14812,7121,8006,11298,14205,7465,9596,4153,12537,2479,11915,9892,2101,7361,6353,8907,5018,9387,7903,6924,7952]),(291938,[8624,11151,7921,14591,11543,11479,12901,8342,8961,13876,12014,12588,8842,9340,10086,15198,11562,9220,3960,9566,5052,10090,7678,3684,5578,1122,8293,5040,6202,13318,6599,7517]),(298918,[11460,16543,8276,7944,9991,5808,2665,5417,10450,9061,5104,14332,12373,11652,8076,12139,8765,8878,11733,8891,9545,9711,8477,14149,6803,9079,11892,10426,1420,9063,10374,8421]),(283609,[9032,5841,4766,14219,4312,8703,7333,1800,4864,8475,6599,7711,11888,9554,12300,8440,11030,6146,7040,6257,10289,15451,8051,10501,12704,9257,5100,11982,14097,8658,12505,8704]),(294343,[7676,7030,15713,12622,4122,13537,9276,11899,4337,13184,9632,8809,11623,8919,10291,8949,13567,7841,12355,7006,10313,8505,8953,8596,4457,12599,9991,8627,3320,2810,5834,11950]),(320772,[11758,6434,7593,11434,5705,5914,14391,9240,11949,9036,13546,13099,11562,7628,7213,9956,8829,12071,10463,12201,11702,4338,8697,12993,7709,15141,5113,9819,11469,16064,8613,9092]),(284502,[7241,5912,8545,8766,16691,8305,12296,8825,2762,8023,5127,2570,10844,5019,10496,5980,7988,11712,13014,10503,9456,7580,10663,12287,9934,4816,11128,9240,4945,13521,11009,9304]),(273438,[10621,8077,13293,5092,6969,4064,6153,9136,12893,7084,4353,7101,7526,8280,8527,9803,12244,4726,11086,12104,12171,9583,7558,10954,8789,6783,10063,2151,16497,9038,1539,9180]),(342693,[9512,4967,8691,6012,11766,11042,9938,10583,12573,9632,10637,11999,4223,12888,12676,12620,15044,14056,10788,7344,13830,12250,7691,8242,11884,8566,16355,14241,10899,11006,11541,9197]),(294217,[8449,8372,13553,9295,12083,14005,6952,7493,14099,3210,12511,4413,9347,6856,7530,9961,8079,11495,1668,7852,11200,7189,10972,9151,4069,11792,9274,7453,9842,10001,15711,10340]),(310486,[7961,7473,8571,7545,13527,11709,16930,8279,6848,12355,375,6596,12872,6413,9343,7675,6160,10998,12412,11633,10096,6920,11173,14338,13688,8341,12345,4922,8780,10856,11562,11790]),(312879,[9426,11689,8118,9209,9456,11601,13048,12508,8600,5434,12694,5104,11246,14166,2895,9467,6969,9826,13135,15960,14583,15081,8163,5910,10706,9043,7681,14117,9600,3772,7527,6145]),(303717,[10616,12319,6532,11179,13666,3887,3364,8053,14213,11680,8662,14137,12721,11119,10048,4858,8604,7926,9658,11113,7894,13545,8898,15759,5762,10582,10355,10164,2954,6490,9498,7461])]
private def n1_1 : LNR := [(292522,[7951,9943,7278,8955,9163,7665,9162,12530,9203,9049,8134,10299,7350,10456,7753,8220,10372,9839,6687,11049,10968,6960,10560,8635,11613,9667,9236,8702,8475,8383,10105,8160]),(273972,[10954,5299,9911,6820,8251,15393,6667,2474,9653,9061,9021,12812,12250,9657,4825,5302,9860,7190,10681,8934,6203,2884,10580,5106,13452,4176,7872,13050,11077,4512,9358,10687]),(289513,[7473,14801,8030,5788,8157,8210,14117,12393,13440,11980,11387,7736,6624,3249,16564,3160,5469,9737,9692,5875,10793,7963,8757,8050,7189,5453,4406,14327,8464,9497,7160,13572]),(313763,[12020,10482,8490,10274,8535,4610,13869,7956,7511,11772,11681,11181,9205,9238,4441,9381,9396,7905,13742,10991,7816,6577,10119,9986,5571,18200,4927,12555,12862,14836,9627,8007]),(298665,[10864,16014,4788,7128,9963,7253,3808,4731,11392,6957,10157,14175,13024,12022,12155,8370,6693,11632,10588,10008,8640,9317,9113,14515,5721,10840,12783,6549,5668,6977,8753,8067]),(301352,[9866,6388,10470,15150,5739,14049,8759,11924,4334,9294,9444,4743,9533,12072,14771,10383,10857,12507,11705,8906,8830,6655,14640,10181,7118,13816,8261,8343,5893,4260,2390,10071]),(298660,[6954,9082,11925,10677,15161,13108,9859,6913,15916,8489,12657,2286,9276,8508,9500,6006,12963,7238,3227,7160,9150,9152,6770,8640,6675,14954,10103,6610,11074,6013,13968,8646]),(317661,[10896,10374,11447,8435,11335,10938,7230,13676,8119,4530,17074,7060,13404,7628,3680,12777,4853,11735,9164,11017,15193,15628,11705,8874,10043,6820,6619,11135,9599,9339,8602,8732]),(280479,[10959,4745,8974,7567,13333,11932,13377,8257,4567,9098,5582,5544,8019,7697,7916,6853,5712,9424,12554,10124,9820,9731,5844,14641,11872,8212,9033,4932,1672,12242,11682,8564]),(264700,[13321,7824,12217,6068,5561,2866,3612,8437,11434,7733,5507,4254,7446,7835,9383,9336,11267,6756,10035,13444,11067,10536,5872,10534,7206,5781,10535,4157,13943,10245,3116,7372]),(347654,[10491,3839,12260,5188,11657,12036,8982,10811,12237,9772,7644,15816,3965,10193,12482,12416,15271,14563,11360,8567,11381,14613,6185,10579,12242,10251,14502,14607,12553,10515,9876,10800]),(270954,[7737,7434,13738,5190,4971,9025,4130,11427,13054,7560,4888,6028,7545,10943,9876,12742,7437,2013,9779,11460,8712,7624,9429,10885,6736,6229,9985,6465,12795,14003,4307,6807]),(292761,[5410,6727,13505,14160,3288,11643,9030,13911,5221,7802,7768,10822,12496,8420,10915,10472,15226,11212,13425,7097,8874,7803,10618,8471,3746,10703,9346,6846,4510,3236,7369,12689])]
private def n1_2 : LNR := [(307883,[8929,11089,10757,9134,10990,10323,10074,11351,8430,9220,9750,10716,8622,10403,11013,7510,9165,8920,9741,8662,9721,7670,10446,11265,11041,8741,8220,7059,11641,9776,11196,6308]),(313737,[7622,8290,13297,15054,5412,11744,11601,14212,7586,6737,7170,8392,10173,11713,11071,7743,17884,6737,9468,7858,5668,11685,15563,12287,8550,12957,7023,10786,4608,7608,3954,13284]),(267918,[7776,12877,3681,5164,5312,8073,10266,14746,13842,11105,9557,6741,7923,3268,9396,2068,6538,12067,8390,4674,6127,10478,9692,8843,6401,5992,9589,11944,8587,9940,8021,8840]),(306309,[12911,8033,7031,13288,8051,5958,11961,7174,8839,13178,11259,10852,9315,8629,3689,11865,8238,8235,9662,8815,12078,3255,9693,13074,4747,15184,5525,14162,11290,15675,8281,6362]),(296883,[10443,8123,7676,13652,4845,2947,7109,8037,4467,8708,6876,8700,13182,12429,14491,10150,7319,6398,6479,5705,11278,13220,8376,4687,11771,9414,7703,12272,12741,9671,16795,11219]),(343367,[11778,3801,10196,5369,12896,10574,10098,10999,11614,6994,12752,13118,3761,12432,10986,12002,12766,15567,10127,6775,10737,15073,8619,10745,10659,10444,16168,13708,12379,10673,8098,11459]),(280893,[6041,8244,12241,8978,14687,11168,7759,7577,15324,7464,11739,3100,8630,8707,8999,6950,10181,8797,2157,10269,9177,6840,1368,7745,6432,16569,7230,7156,7555,6198,15261,10350]),(309304,[9456,12322,10334,10198,14377,7474,7227,11148,4645,5873,15025,3867,14287,6939,7666,10319,7244,11510,12507,14025,17211,13467,10638,6225,10777,6797,8573,12735,8622,7211,4538,6067]),(289078,[7425,4478,6198,9602,13039,7091,13386,8185,8588,9974,4181,6798,7732,5585,6607,9506,7825,10072,14861,12042,9744,8519,11273,12549,10610,6536,10806,4555,4970,8640,14276,13425]),(262161,[79,8077,13156,5495,12191,11532,5770,4730,11085,2886,8943,4298,7555,6403,10148,12524,8083,10533,6793,7676,6641,7553,6270,8801,5460,16425,6395,9803,8384,9681,12550,6241]),(337717,[11911,4008,5552,4689,11725,15029,9263,11826,11868,11242,9064,12368,7437,10048,14491,13768,11900,11920,11262,7356,12359,13099,4653,8232,13012,13011,15140,12360,11059,12608,7144,8313]),(294068,[7140,16063,7539,3736,4549,10857,14179,11114,10952,12628,12192,5201,7865,3803,12352,8394,4784,10652,8658,6734,3878,9539,9576,12084,9452,6883,9929,14614,10398,6503,8530,13290])]
private def n1_3 : LNR := [(296540,[7705,10685,10515,10386,9239,9344,7485,8989,6941,7639,9848,9579,9405,7384,10929,8357,8043,9963,8524,10694,7800,9498,8161,6898,11384,11337,11761,9537,9593,11645,8387,8885]),(297097,[11221,5427,10768,5733,11151,9045,8106,5251,11940,9008,13316,12864,12625,9313,4740,7241,8183,5946,14000,5810,5219,4661,14922,5556,15638,7741,10237,7527,12133,7252,8675,15848]),(290138,[9020,10838,10059,9012,11042,12067,17300,3839,8405,9601,7741,15805,8577,12562,7884,9737,11991,11374,3887,11695,6473,13899,9826,3176,4205,4153,7926,5087,9112,10508,6925,6412]),(256740,[11599,2185,9632,6555,10369,11469,4385,5478,8019,9355,12506,12439,9214,8618,5166,7167,6223,8325,8626,6051,4254,1592,8357,9842,14611,6171,7486,11126,9047,3313,6484,11076]),(331058,[9387,14882,9964,11237,10148,7348,4101,4460,15776,13602,6263,11816,16173,13210,11631,11479,5931,13179,10665,12488,9598,10879,11287,12648,7547,10001,11220,9114,5125,8031,10160,11708]),(289040,[11762,4320,4976,14466,8108,7338,6987,9291,8488,9846,8727,11329,12085,6349,13528,9682,6520,4353,7997,1395,11383,14928,11507,8063,11348,9174,7943,7639,11340,7826,16190,4152]),(298244,[9964,9532,13425,13297,1184,10448,10444,10342,3962,9610,14097,7526,6992,10217,11313,6014,16571,11682,9991,8025,8386,7378,12233,13774,5427,11158,10882,6394,5455,4480,8879,9162]),(273185,[2579,12324,7964,1581,5205,10573,9898,12642,11157,13294,8447,7168,6032,7085,12119,6732,4667,4881,8165,11118,7066,8765,11183,10423,7144,6618,4442,16148,9116,10302,7852,10495]),(286118,[6835,4816,8475,13098,13406,7830,12663,11281,6127,13810,4189,5948,6632,8906,3513,3686,5156,13192,13731,8930,9215,10211,5016,13079,8752,5595,15531,7215,8285,9281,12271,9443]),(276649,[15165,8705,11311,6620,5555,5312,4940,11961,11810,6808,5850,4523,8297,9964,11199,9074,11124,5902,11251,12776,11891,7343,7069,9883,7957,4423,9590,1365,15514,12250,4327,6890]),(290030,[8246,5448,6302,10437,12269,10658,13912,7486,7277,8394,4189,2640,6439,7769,7118,8996,7262,8635,15164,13967,10359,7837,7581,11519,12003,6537,11074,6099,3191,12802,14118,14302])]
private def n1_4 : LNR := [(297033,[6133,10789,9115,9105,8804,10456,7890,10486,8591,10356,9796,9865,8596,11187,7250,9162,11117,9584,7474,8598,10009,7748,10108,10008,11886,9349,8980,7031,9033,11323,10286,6918]),(288038,[12251,3939,12311,7891,11449,8582,7365,9034,8272,4079,12243,11888,13189,11532,6602,7205,8763,9646,9914,5709,3414,3159,9889,7447,14335,4922,8676,12374,9561,9284,9569,13544]),(299912,[10319,10669,9088,11707,14510,9780,15012,7231,7583,12490,10675,13498,7255,9172,12453,9084,11383,8993,4563,13097,5130,11572,10192,4181,5437,2625,8739,6063,10729,11104,7285,8293]),(314616,[13844,6758,7389,7283,5993,7088,15618,9688,10307,12453,11821,12286,14830,7378,5809,10612,8530,10026,10741,12838,11215,6192,8686,10143,7395,16791,4752,11591,9098,12633,10380,4448]),(312653,[10804,14542,8043,10074,8641,5622,3897,4274,13785,9733,9245,11726,9484,14816,12991,12694,8111,11553,13118,12037,7961,9438,12454,14944,6880,7304,9432,9409,3144,6447,11319,8731]),(294366,[6767,5387,6747,15423,5046,6982,6256,8020,5105,9075,7460,11063,10357,6822,13742,8073,7188,5503,6376,9426,10101,15393,11807,7983,9476,7406,9462,11396,13570,10041,17812,9101]),(288607,[7724,7461,11420,12188,4086,11338,10787,13436,5304,6910,8703,8080,10104,13374,12774,7270,12340,7696,10644,7296,7080,7698,12607,7810,3866,15100,12636,7360,3779,5357,5119,11260]),(312975,[7774,11374,9201,11442,9469,11421,9394,12981,9181,4085,14611,5637,9559,12181,5101,12011,4229,8484,12295,16065,15819,12673,9675,5749,10475,7520,9612,12806,11937,5170,7741,7303]),(290872,[6707,5943,7366,10335,13340,10314,15283,6810,7273,10160,2126,3398,10273,6049,7295,8112,6899,10876,12751,13553,10789,7385,7834,14571,11767,6478,12004,6331,3790,10540,12262,12258]),(272599,[15519,9831,12827,6303,6393,5246,6763,11689,10982,8433,2098,4875,8071,10664,9225,9802,9834,6274,8223,9244,12279,5826,7937,10073,7809,6327,8886,5351,15658,8348,4342,7467])]
private def n1_5 : LNR := [(294490,[8401,10854,7979,7977,9904,8200,8894,11232,7694,11332,9048,9665,8042,10176,7989,9758,10563,9072,7326,8483,8580,8784,10713,9002,13246,11429,8418,7737,9180,7541,9589,7682]),(294097,[7038,9915,9175,13977,11997,8255,13334,5813,8013,13093,12275,12292,6966,10028,11398,11422,11013,9683,5910,14233,3534,11441,5584,3415,7627,4954,9194,5612,8256,11817,5752,11081]),(281263,[7343,14675,11383,4539,5367,8988,11422,11139,12888,13468,12041,7442,3296,6807,10841,5856,4153,10805,11055,4478,10494,8655,11103,6430,6860,4029,5438,12645,5943,10554,11430,9696]),(303250,[7545,6839,8014,8688,6696,5588,11637,7376,6807,10234,11986,10385,10656,6488,8883,13585,9226,11216,12412,11117,8590,3081,11065,10704,5556,16014,6727,13339,11852,16219,9467,5258]),(307994,[9491,13608,6071,8303,10436,6342,2177,7309,12935,9297,9899,13028,13359,15442,11700,9989,7717,7652,11526,11412,6934,10810,9726,15032,6032,9787,11166,8087,3090,9163,10853,9621]),(316024,[10273,9425,7791,12567,3833,10421,9955,6386,6791,11596,7370,8790,16157,7814,13823,9693,6178,8912,6501,5853,10837,14512,7864,10571,12252,10594,8093,7643,15279,9150,14779,14321]),(288145,[7592,7585,9944,10184,13484,11527,8481,6894,16908,4430,10279,2442,8706,6593,8931,9557,11677,9422,2665,9762,9190,6239,9892,6858,5436,14471,9253,6913,8906,7168,16441,10315]),(311340,[5356,13220,8790,11554,10311,8418,10604,11953,9358,3440,14878,6720,12388,9354,3874,13006,8391,10704,12990,11314,12388,14104,8780,9290,10356,5999,9661,11212,13653,5654,5713,7907]),(349010,[12509,8061,11898,7102,13060,13530,8884,8337,11560,9323,8785,13584,3568,9087,15514,9356,14033,9482,9009,8248,13781,13050,11438,10301,11797,11575,15840,16276,12293,10629,8640,8460])]
private def n1_6 : LNR := [(304031,[9358,10941,8879,7412,8994,11387,7216,10497,9200,10641,9612,8927,9482,10530,7900,8800,11351,8534,8158,9460,7928,10583,10796,8757,12330,11595,7979,7337,9506,11753,9749,8439]),(294880,[6708,5526,6139,12877,2462,8452,8513,6892,6011,8893,10664,11803,11758,10842,14319,8673,4785,4101,7797,6743,13366,13008,6914,8617,12523,8894,11317,7638,13048,9964,16454,9179]),(297398,[7175,6569,13871,10847,4610,12477,10261,13140,5417,8941,8591,10120,12557,9961,11985,7846,17009,11039,12579,6828,9916,9274,13301,8910,3378,10508,8187,6623,4549,3865,6342,10722]),(281286,[11039,13026,7008,5121,4216,8607,13801,11661,14427,8990,9888,6546,5144,4153,11229,7064,4662,8366,10872,3330,4868,13764,11724,8154,8316,8113,8020,13091,7812,8990,7636,11648]),(315484,[12973,9167,10450,8578,4959,5504,16296,6893,7989,11334,11653,11615,9477,8905,5982,11758,11130,10601,10881,9615,12201,3476,9758,11460,6336,14308,5498,12455,12575,14359,10932,6366]),(267443,[11841,7014,11215,7222,7087,4939,6217,12774,13636,9346,5274,5853,8599,8810,9163,11058,10949,3408,7170,8616,12462,5745,7668,11411,8541,3148,11691,4949,12307,10270,2992,6068]),(342253,[9001,5434,10421,9049,12504,11839,8629,10095,11797,13737,6866,13026,5808,10165,8982,6970,12960,16122,11995,7962,10035,15124,6855,11320,8941,10061,18588,15234,14403,10896,9085,8349]),(308428,[8145,11023,10465,9703,12916,9989,8735,14883,5545,4512,15588,8137,10590,7739,4696,15016,6193,9077,11084,12942,14620,13697,9436,9174,11035,6555,5352,11132,10186,4387,8808,7068])]
private def n1_7 : LNR := [(296272,[8066,11311,8510,11763,9545,9351,7486,10821,9452,8088,7678,10977,7821,7512,8209,9243,10115,11408,9376,7947,8528,9465,7866,9452,12085,10912,7157,8059,9371,11090,9179,8429]),(278022,[14063,5878,10538,7736,7821,14913,4699,5218,9328,6101,9660,12209,11824,10697,4635,4653,10571,7094,11081,10003,4228,2106,9016,6565,13419,3977,7742,12005,11617,7744,10478,10403]),(284136,[9690,10875,6786,11585,10574,10500,13064,6360,7473,12896,11612,11412,9340,9752,9945,16135,11830,9367,4334,10034,4185,9489,6676,3141,7492,1778,11560,5811,7333,11462,5409,6236]),(295143,[9852,8435,7225,14567,12038,9696,15153,7873,9755,13179,11443,12623,7881,8718,11884,14046,8707,8537,3052,12829,3086,10279,10629,7769,8663,3542,8505,6503,8962,8617,5086,6009]),(315442,[12122,16010,6603,8518,11410,5405,3643,5977,12050,10058,9116,12662,11758,10710,12515,11794,8405,7966,15001,14542,8417,9533,9121,12323,8299,10331,11007,7611,3079,4798,13426,11232]),(289751,[8631,6348,6263,11619,4742,3864,8402,7938,4798,8089,4913,9087,11992,11632,13947,7061,10877,5399,5752,8523,10370,14839,7933,6486,9748,8302,7009,12966,13068,9578,17970,11605]),(289920,[10263,5528,7772,9514,14333,11056,12433,9447,4343,11238,1929,5325,8937,6946,4152,7012,6607,9127,11553,8016,10735,8782,10633,12329,9105,8027,14411,9146,4235,13517,11400,12069])]
private def n1_8 : LNR := [(292505,[9286,11915,8891,9217,6972,8743,8621,10004,8452,10793,7765,8178,8290,9971,5695,10789,10169,9887,7170,7596,8822,8974,9894,7848,11212,10634,11832,9480,8432,8951,9474,8548]),(300982,[9803,8097,11567,7098,8887,10998,8573,9016,8224,7751,13098,10781,13430,9281,7586,8228,8263,8180,9726,9165,896,3551,8239,12032,14201,4699,10996,12926,13763,6008,11892,14027]),(282150,[11345,9939,10564,11714,12530,10109,14573,4157,4715,9497,10557,15197,3725,7859,10694,12724,7497,9711,4779,12666,4587,12787,7000,1734,7519,7272,8125,5484,9022,9074,5801,9193]),(318330,[11505,8530,7559,10938,9818,4518,13650,7497,9910,12815,12438,11207,11301,8066,5382,11468,10911,7190,11345,10688,11031,3160,11125,9857,3958,14969,6776,14041,12705,15687,8688,9597]),(311240,[11300,16042,7039,7879,12367,6479,4379,3834,11539,8905,7110,12733,12168,14948,13307,9368,4799,10336,9740,11107,8831,9844,13563,12792,5600,10432,11395,10092,5780,6929,10037,10566]),(306432,[7589,10570,7600,12675,12634,10224,8734,12590,5695,5395,16204,2945,11653,11139,7579,10621,5026,10333,11476,12138,15460,12407,10822,6894,11308,7570,9421,12540,11659,6189,2875,6467])]
private def n1_9 : LNR := [(300430,[9510,11820,8758,9771,8592,8716,8720,12435,8346,10361,8114,9112,7530,10844,7067,9405,8919,8727,7064,10736,9480,9040,8196,7782,12113,12004,9720,8723,9006,9172,9716,10931]),(293850,[9567,6275,15523,10093,10751,9955,7498,6068,9343,9042,10604,11487,12475,11058,4598,5663,6823,8713,10422,6451,3747,2591,10677,7551,15717,5102,11990,15334,10228,8219,7609,12676]),(277276,[7873,14448,6416,3712,8192,9174,12380,12121,11879,12218,9668,8196,6170,5799,12623,4402,4884,10864,9339,3619,9436,9589,9508,8045,6283,6507,3873,14830,7147,9295,6192,12594]),(309147,[11110,8433,6977,11335,9694,5096,14613,7700,9899,10031,10790,13479,11744,5146,4668,11419,10736,5444,9692,8821,11354,5130,9402,14060,6486,16034,5191,12829,12177,13584,7587,8486]),(271073,[2641,9076,11935,7377,13669,11845,6817,5137,15047,6330,10242,2217,8473,8547,9831,10565,8776,10050,4213,7449,9660,5028,6518,7143,5606,15021,7246,7222,9630,7392,13624,6746])]
private def n1_10 : LNR := [(300242,[10014,11664,9776,8647,10938,10211,8768,11931,8395,8418,7248,9758,9133,9969,9786,8261,9360,8938,9697,8344,7689,8856,9980,9289,12049,10367,8271,7139,9749,11057,10727,5813]),(295628,[6140,7945,14654,13348,5326,13070,8002,14115,3743,10883,8964,10885,12583,9185,12863,8227,14071,9110,14353,7305,8765,8568,8712,6938,3477,12139,9748,6849,3978,6537,4332,10813]),(277674,[6502,14452,7732,5671,5195,10197,11467,12277,11987,10961,11458,9700,5282,4023,12869,2774,6906,10691,8314,4204,12571,8661,10519,8006,8888,3437,4702,12523,6173,10752,7011,11769]),(340177,[10959,4244,8682,7279,12491,12438,7611,12948,14873,11773,6998,12664,3192,10610,12429,11495,13518,15477,12285,9820,10980,12973,5031,8741,10835,11441,11940,14126,12797,8507,10014,11006])]
private def n1_11 : LNR := [(299228,[9990,12081,7779,10323,8806,11157,8191,8716,8127,8748,7533,9278,9154,11564,6624,9907,9903,8131,7458,6649,9844,11549,9127,9907,9985,10667,9324,8652,9023,11516,8929,10586]),(268687,[11618,1415,8765,10693,7788,14133,4157,3149,6531,9519,13641,10869,8528,10626,6317,6037,6972,8732,7814,8023,4532,4812,12271,10780,14654,5800,6461,10766,10529,3895,6260,12600]),(299714,[14156,13173,9198,7954,9412,4097,2467,3863,10557,9047,10265,10235,13121,8118,11343,7048,9026,13901,10701,13755,9421,11846,7876,13176,8797,10428,10993,9844,1946,9107,7827,7016])]
private def n1_12 : LNR := [(291033,[9293,10278,10340,8492,9775,7037,9098,11703,7640,10651,8038,8518,6816,9355,8494,11298,7925,10599,8018,7539,8902,7175,9557,8683,10987,11236,9508,8887,9813,6537,10412,8429]),(318707,[12158,7750,8894,7972,9247,4007,12677,6993,10003,14402,14201,10155,11674,9271,3706,9677,12993,8121,15114,10007,8518,6617,16330,6316,7048,15943,3525,9649,11741,15062,8817,10119])]
private def n1_13 : LNR := [(295110,[6952,12106,6787,8443,8794,10594,9600,8438,8953,8088,8301,11907,9872,9661,7879,8765,10544,10006,9238,7714,10144,9783,8153,9391,11680,9757,9004,6438,10251,10800,7778,9289])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9294 2764109952 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9294 2764109952 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9294 2764109952 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,4,6,7,8,10,11,13,15,16,20]
private def cB2 : List Nat := [0,0,0,165,0,0,0,0,165,0,0,0]
private def cA2 : List Nat := [0,0,0,4,0,0,0,0,4,0,0,0]
private def cWK2 : List Nat := [40000,40000,40000,43300,40000,40000,40000,40000,43300,40000,40000,40000]
private def cBK2 : List Nat := [20000,20000,20000,15000,20000,20000,20000,20000,15000,20000,20000,20000]
private def cSh2 : LNN := [[11,0,1,1,0,3,4,5,7,8,10,7,11,2],[0,11,0,1,1,2,3,4,11,7,9,8,7,3],[1,0,11,0,1,6,2,3,10,11,8,9,8,4],[1,1,0,11,0,5,6,2,9,10,7,10,9,5],[0,1,1,0,11,4,5,6,8,9,11,11,10,6],[3,2,6,5,4,11,0,1,6,2,4,11,7,8],[4,3,2,6,5,0,11,0,5,6,3,10,11,9],[5,4,3,2,6,1,0,11,4,5,2,9,10,10],[7,11,10,9,8,6,5,4,11,0,1,2,3,7],[8,7,11,10,9,2,6,5,0,11,1,6,2,11],[10,9,8,7,11,4,3,2,1,1,11,4,5,9],[7,8,9,10,11,11,10,9,2,6,4,11,0,2],[11,7,8,9,10,7,11,10,3,2,5,0,11,6],[2,3,4,5,6,8,9,10,7,11,9,2,6,11]]
private def cU2 : LU1 := [[(2,5,7,20000),(3,5,7,20000),(3,5,7,20000),(2,5,7,20000),(6,7,8,20000),(6,7,8,20000),(3,5,7,20000),(3,5,7,20000),(6,7,8,20000),(6,7,8,20000),(1,9,11,20000),(3,10,11,20000),(3,10,11,20000),(1,9,11,20000),(3,10,11,20000),(3,10,11,20000)],[(6,10,13,20000),(2,10,11,20000),(2,10,11,20000),(6,10,13,20000),(6,8,12,20000),(6,8,12,20000)],[(4,5,7,20000),(4,5,7,20000),(5,10,13,20000),(5,10,13,20000),(4,5,7,20000),(4,5,7,20000),(7,8,12,20000),(4,8,12,20000),(4,8,12,20000),(7,8,12,20000)],[(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000)],[(5,10,11,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[(8,10,12,20000),(8,10,12,20000)],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(149195,[4959,4979,4941,5575,4244,5688,5027,4746,4964,4438,4649,5008,5171,4718,5542,4393,4970,5107,5341,4929,4355,5371,4956,4819,4297,3615,4310,3591,3127,2893,4237,4235]),(158389,[5975,3143,5038,3626,4816,1184,6865,3124,5130,5684,4653,4012,4197,6819,4095,4207,5039,5520,3073,6035,4186,7125,8336,6796,7418,4375,6348,4611,5211,4318,2269,5161]),(154735,[5690,4432,4003,3992,3692,4902,4232,5675,4386,4527,6534,3132,5717,4311,6189,3944,5610,2317,1831,5653,9048,6422,1933,6414,5227,6298,5590,5721,4061,4236,6286,2730]),(149862,[4046,5331,2199,5233,4541,3848,2602,5027,4372,4726,5985,1919,7439,4573,5330,4560,6043,3254,2510,7011,7127,5473,2260,6809,5901,5518,3399,5129,3476,6318,6053,1850]),(150214,[6007,3647,4508,3808,5035,2819,5910,4414,4607,4040,5017,2500,2297,7114,1986,2605,6034,3521,4184,7500,2843,7100,6964,6370,4893,3090,6235,5360,6468,4357,3235,5746]),(153469,[5702,5914,4967,3900,5136,4265,2959,7847,6001,5217,5272,6840,4570,8235,6297,5128,2595,1263,4448,1732,3734,5211,5377,2812,3156,4018,5218,7193,5051,5085,4984,3342]),(161883,[3436,6480,5459,3475,4286,6982,3629,5816,6617,2696,3759,3918,4183,6470,6339,5778,3510,8396,5195,5837,3977,3263,5104,5520,6693,6216,7064,2115,6804,6921,3951,1994]),(165044,[2381,5624,5182,5043,3656,5086,4015,7473,8897,7013,6494,5413,5836,4838,874,5150,5230,5491,5169,3841,7955,5378,4997,4143,5194,4652,4920,3507,4860,4397,4152,8183]),(162438,[4789,6590,5572,5061,2661,5982,4970,2780,4720,8022,5720,7604,3080,1989,4966,4081,3773,2912,5401,6052,2691,3966,5896,6335,6887,3823,6912,5515,4423,5783,8326,5156]),(160775,[3339,5246,5726,5036,4947,4124,5412,2413,4820,2904,6371,4485,7023,4505,5052,4374,2368,8220,5591,4184,4515,6373,4128,6991,2330,5000,3891,8017,6523,4271,6455,6141]),(162193,[7035,6554,4963,4175,5558,7442,5701,3256,5520,2729,3008,2094,5746,4895,5142,6827,5286,2050,7308,4383,6065,3908,6278,3589,6860,5820,2378,7411,3741,5863,3532,7076]),(152958,[4776,7396,3366,5278,3211,5733,4684,2782,3449,7916,4341,5951,4980,1566,3770,5788,4601,2618,4671,6010,2966,1579,6192,6975,3772,4413,8059,5977,5269,4472,5142,5255]),(152134,[5122,2232,4715,7205,2357,5329,5730,4753,3596,5730,1475,7865,4951,5345,5842,5622,5536,5004,2130,5844,3303,6019,1933,3593,4173,4963,3477,4117,6715,8216,3333,5909]),(164799,[3643,6150,4964,6350,7580,5356,5409,4736,295,6089,5598,5313,2747,5890,5377,5180,5601,4291,7545,3055,6878,6750,4392,4852,6058,6531,4925,3505,6880,3660,4510,4689])]
private def n2_1 : LNR := [(147807,[4273,5991,4109,4719,5141,4747,5765,4759,4952,3333,4486,5150,4087,3893,5119,4451,5519,5051,4606,5481,4707,5427,4410,4158,3829,4837,4911,3928,3693,3684,3967,4624]),(157138,[5802,3362,4549,3616,4727,2680,7034,4704,5469,5415,6041,2251,5278,6809,2650,3065,5066,4400,5083,7761,2696,6988,7392,6035,6256,3657,5350,4330,6070,5297,2273,5032]),(150205,[5207,3842,5165,4610,3681,5404,3818,5246,4401,5135,6121,2020,5716,4316,5855,3920,4844,1604,1678,5957,7559,6757,2797,6381,5115,5263,4643,4173,3452,5005,7779,2741]),(144188,[5833,4467,3331,5246,2109,5375,3688,3844,4169,4844,6078,3654,6270,5938,4003,5683,4750,2211,2732,6342,7239,5003,2753,6669,4776,4880,2557,4199,3315,5080,6407,743]),(175863,[6546,6231,5943,7490,7593,7128,5907,6374,558,8496,5887,4766,4675,6533,5821,5932,5606,6505,6658,4224,5526,6418,4051,5518,5130,5795,6286,4577,4865,3491,2241,3092]),(153385,[4944,6306,3874,5189,6543,2030,4006,6978,6179,5514,4667,6066,5894,6611,6141,5205,1162,1088,4999,3735,4681,4909,5627,1902,2640,4129,6493,5789,5757,5592,4952,3783]),(161280,[4524,5116,5218,2627,5803,7573,2030,5439,7841,3609,4407,3918,4315,5003,6695,5878,3087,7115,4559,5715,3978,4645,4848,5875,6444,5952,6163,2321,7993,4528,5024,3037]),(148448,[3846,2660,3979,6049,3735,5662,6242,6236,3638,4350,3697,6702,5548,2860,5954,4347,4593,5543,1639,2652,3119,5398,3481,5051,6257,3998,2269,6760,6654,7570,2155,5804]),(157850,[4830,6914,4264,4504,3773,6802,3581,2059,3505,6935,5587,6805,5240,2101,4419,5125,5285,2409,4135,6390,3448,2461,6450,6125,4763,4136,8256,5984,4800,4818,5567,6379]),(139564,[6545,3258,5771,2310,5579,4058,3745,3485,5053,5938,4818,3881,6239,4631,2936,2045,5116,6868,6082,1177,2643,3612,2318,2192,5735,5596,5973,3467,2570,4995,6190,4738]),(164470,[2731,6552,7105,5476,3642,3206,4987,2178,4151,3390,6158,5211,6791,6181,5678,5244,3205,7790,5642,5208,4595,6324,3024,6668,2679,5027,3887,7485,6165,4265,6706,7119]),(156185,[2854,5471,2085,4228,3323,5724,4710,3998,2907,7324,4603,6136,3993,1497,4760,6675,3700,3352,6152,6623,3048,3330,5811,7362,5557,4834,7680,5769,3605,5729,6615,6730]),(158498,[5570,5743,3662,5114,5807,3087,3387,7614,6607,4448,6310,6793,4622,6794,6662,4871,2256,2153,5657,2668,4292,5495,6226,4017,2474,4382,6399,6321,4077,6384,4709,3897])]
private def n2_2 : LNR := [(149950,[4460,5344,4837,4332,6181,5301,5804,4640,5019,4078,4436,5082,5047,4519,5302,5326,5374,4735,3722,4468,4209,5138,5174,4585,4559,3814,4498,4051,3727,2779,4680,4729]),(153494,[6439,2236,5972,3013,4013,3587,5978,4546,5484,4402,6200,4281,4654,7198,2959,1830,3910,4452,4716,7561,3553,5619,6943,6508,6993,4325,5294,5048,4806,3987,1971,5016]),(152678,[4615,3827,1722,5556,4008,4321,4269,4718,4772,4667,5475,3232,6463,5274,5002,5682,4259,3194,1888,5086,7866,6858,3335,7127,6612,6257,4529,5012,3124,5433,7209,1286]),(166794,[4743,4482,7626,7551,6286,3019,5638,7582,4722,5417,4145,5244,5294,4489,3230,4412,5028,6332,2565,6740,5593,2021,7323,1785,5860,8388,4040,5711,4733,4292,7303,5200]),(161474,[4272,5755,5385,6670,6743,6646,4345,4944,806,6571,7348,4232,4267,4513,5877,3434,4431,4363,8330,2759,6277,6111,5355,4604,6371,5516,3747,3154,6664,3384,3972,4628]),(163622,[6024,6016,4087,4675,6195,4149,3373,8405,5938,4921,5852,7669,4845,7258,6472,4994,2348,1965,5596,4154,3682,5536,6106,3196,2112,4050,6525,7383,5116,5552,5516,3912]),(167184,[7413,5115,4905,6308,5158,6271,5159,3490,7476,3221,1876,2348,4912,5304,6381,5480,6821,3513,7414,3468,6136,4139,5410,5092,6247,5841,4394,8598,4116,4907,3837,6434]),(148862,[6061,3829,4535,6032,2667,6059,5127,5975,2431,3491,3527,7238,5544,3945,4706,5174,5229,4328,2029,3527,2762,6047,3008,3708,4913,5414,3392,4244,6819,7340,2729,7032]),(164425,[3223,5858,7195,5679,4304,3172,3766,2184,3970,2214,5861,6076,6868,5832,4629,4985,3687,8239,5680,5223,4900,6928,3951,6288,3632,2919,4409,7788,6240,4267,7828,6630]),(135631,[6062,3753,3392,2202,4943,2157,3768,3518,4203,5947,3773,3573,4917,4756,3528,3283,5594,6834,7193,2059,3106,3747,2195,3333,4756,5616,5504,3901,2114,5707,6234,3963]),(167846,[3301,7632,8070,5369,3781,3788,6284,3250,3085,2496,7128,3887,6646,6328,5475,6503,3812,8027,5371,5452,5334,5616,3129,6811,3265,3425,6019,6637,4310,6185,5278,6152]),(157306,[3265,5724,6190,2319,6846,5591,1613,5116,6542,4987,3537,4379,2788,4422,7076,6417,3936,6630,4479,7710,4651,3713,4256,5360,6104,5145,4451,3310,7610,6431,3636,3072])]
private def n2_3 : LNR := [(150128,[4293,5620,4678,4264,5806,5058,4551,3975,4736,3644,5039,5304,4557,5009,4971,5059,5728,5133,3704,4214,4697,5400,5283,4773,3929,5556,4704,4371,3477,3233,4083,5279]),(150221,[5563,2662,5795,3725,5164,1813,8148,3889,5449,4216,5096,3326,3228,6016,2660,2107,4645,4287,5245,6853,5099,5217,6559,7479,5343,3639,6453,4918,4826,5146,1346,4309]),(165940,[3558,6294,4124,5016,2858,5352,4699,6522,9228,7067,6670,6644,4978,4546,2261,3938,5873,6503,5511,4028,9459,5352,5212,4476,4167,2873,4535,2433,5236,5421,4016,7090]),(163812,[5236,3424,5610,5865,5052,3488,5900,8016,3357,2973,5180,4180,4932,4429,4225,6398,6727,6372,3712,4930,4967,2381,9569,3417,5313,5603,4171,5394,4651,5381,8681,4278]),(161954,[3420,5236,6561,5042,5867,5827,5094,5959,724,6730,6166,5887,4135,7042,4908,5332,6332,3921,7864,2464,5644,4639,3650,5448,7492,5718,3298,4680,7301,2620,3939,3014]),(137017,[5871,4592,4147,3152,4245,4698,3735,4275,3749,6368,3420,2235,6734,4512,2338,3373,4306,6629,7243,3465,2490,3629,1895,2261,3993,5661,5787,4229,2604,4955,5994,4432]),(179393,[8421,5537,5503,5522,6303,7381,6155,4095,7635,4206,1770,3648,5510,5470,4963,7626,6075,3617,7045,4775,6096,6058,5508,5248,5768,6673,4309,7529,5141,5096,4739,5971]),(154667,[3938,7375,3592,4798,2821,5708,5300,1580,3682,7678,4413,7234,4430,1552,4065,5840,4096,2782,4325,5274,3916,1713,6820,7406,5005,4790,7888,6296,5546,4694,5230,4880]),(164042,[6393,6941,5730,5542,4759,6234,6206,2676,6487,3426,2052,2237,5632,5279,5098,7239,4819,2787,7401,4943,7372,4380,5969,3052,5612,5602,3450,6609,4157,6933,2775,6250]),(138996,[6715,2741,5094,2685,5956,3616,3083,3670,4745,6548,4835,2574,5472,3453,1106,6441,5486,6130,6175,3346,2852,4163,1942,1880,3801,4980,5638,3635,4413,5433,6279,4109]),(165195,[3169,4410,2354,4701,2911,6427,4656,6463,7666,8713,4407,6218,3141,6442,4123,3888,5770,6864,4997,4390,7260,5863,4780,4739,5438,3725,3785,4458,4307,4183,6128,8819])]
private def n2_4 : LNR := [(153354,[4889,5199,4117,5664,5000,4728,5426,5007,5192,4687,4953,4542,4843,5334,5942,5209,4789,5152,4258,5494,4796,4225,3787,4361,4555,5244,5320,3600,4304,2681,4037,6019]),(169193,[3210,6481,4987,2288,6129,6109,2495,7259,7680,4263,4364,4503,5489,5039,7918,4323,6607,6795,6194,7852,3548,4118,4697,4966,7008,3663,6070,4787,7548,5491,4912,2400]),(155619,[2246,5006,5746,3625,3463,5498,4750,7209,7877,7777,3610,5317,4435,5089,3122,3498,5585,6239,4363,2284,8376,5277,5158,5268,4107,2899,3354,4377,5079,4136,4476,6373]),(156775,[4467,3460,6096,6914,5158,4303,4195,7099,3070,4950,4638,4841,4936,3326,5420,3183,4895,7273,2495,6142,5463,2219,9419,2749,5803,6347,3371,6686,2851,4782,5670,4554]),(169047,[4679,7406,5783,5789,5520,3937,4582,2169,2890,3026,5860,5870,6199,6816,4454,5449,4399,8544,5174,6630,5203,6399,3364,6018,2594,3219,4595,7428,5817,5540,7079,6615]),(144163,[6327,3644,7024,2986,6091,4170,4487,4070,4889,6727,4660,3789,5122,5019,1587,4183,4183,5669,5575,2592,2100,4198,1355,2417,6170,5671,5623,4752,3151,4432,6978,4522]),(155888,[5894,3520,3035,7115,3600,5627,7415,6566,4107,1906,5411,7785,6396,2619,4664,4782,5843,5043,3062,3306,2902,5738,3061,4165,6759,3329,4136,4608,6840,8217,2749,5688]),(153330,[6093,2544,4674,6313,3382,5138,5297,7003,4268,3753,4706,5989,3903,2341,6037,5451,5473,5452,3191,3187,3073,5011,2049,5521,5194,4907,4111,4866,7129,8509,2665,6100]),(157428,[5998,4890,5061,6180,6506,6416,3849,2437,7287,2832,2096,2436,4635,5817,6290,5715,5575,2226,7481,3125,6475,2880,5478,4471,4909,4934,3418,7282,3786,6518,3864,6561]),(161906,[4186,3328,7783,6318,4198,3851,3914,5971,3651,3980,4966,5139,5574,4157,4606,6280,7557,6014,2909,6386,5282,2967,9021,2525,4254,7407,4159,5433,3829,4717,6637,4907])]
private def n2_5 : LNR := [(154788,[4556,4359,4621,4394,4665,5789,5096,5147,4331,5381,4823,4680,5258,4420,6767,4414,3257,5365,4792,5192,4492,5139,5006,4801,4562,4851,4049,3970,3657,5075,5574,6305]),(157033,[5415,2951,7093,1467,4972,3567,5976,3678,4440,4540,6217,4458,4363,6960,2477,3874,5447,3543,4333,7112,3359,8406,7833,6132,6133,4801,5132,4260,4011,6027,2046,6010]),(153036,[6236,5592,2193,4940,3983,4244,2903,4087,4122,3885,7122,2699,5745,4983,4560,4270,5251,2966,1092,5270,9095,6717,3086,6826,6007,6559,4390,4887,3055,6477,7218,2576]),(161779,[5033,2947,6273,7231,5728,3667,4849,6545,4464,2933,4960,5608,4839,3619,3829,3650,6551,6557,4332,5760,4620,2343,8774,4138,3528,8528,3323,5510,5178,4253,7659,4550]),(167077,[4427,5074,4499,7310,7257,4416,4672,4411,1315,6336,6408,5994,4692,5533,6221,4958,5643,5554,9024,3001,6294,5745,4753,5956,6575,6651,5148,2457,6029,4030,2288,4406]),(158594,[4722,4433,4461,2108,6299,6368,1975,5699,7097,3515,5200,3914,3019,4352,6496,6931,5056,7561,4686,7430,4147,3060,3909,5518,5619,4955,4664,3891,8340,5897,4452,2820]),(148477,[4954,2774,4406,7596,3699,6350,7167,5651,4894,2099,4485,6191,6134,1999,4089,4371,4989,4598,2700,1920,2567,5408,2743,4661,7069,2999,4281,5284,7163,6968,3300,4968]),(153753,[3817,6912,4402,3509,4647,4052,6293,1628,5467,7750,4476,7373,5263,0,4597,6391,4244,1516,4862,5313,4059,1923,6010,8061,4826,5162,6779,4626,5519,4204,5748,4324]),(160065,[3034,5351,6223,6055,3002,2598,4583,2703,3600,2818,4592,3940,5965,5968,4913,7326,3131,7792,5515,5371,4461,7277,3516,5338,3562,3261,6081,8783,6592,4045,6528,6141])]
private def n2_6 : LNR := [(156129,[5751,4729,4450,4188,6106,5748,6224,4672,5208,4646,5754,5433,4447,5337,5683,5286,4491,5542,3874,5366,4832,4023,4256,4518,4355,4523,4445,4568,4475,3161,4545,5493]),(160346,[6425,4168,6297,3834,5737,3488,6241,4422,5206,5481,5145,4325,2996,7031,2392,1319,5173,3839,4327,7500,2186,7068,6843,7856,6618,3847,5834,4640,4815,5330,4549,5414]),(164881,[2511,5568,2916,5261,3825,6235,4283,8159,7392,7418,4270,5221,4079,5045,1814,5739,5801,6505,4939,4135,7629,5890,5564,5449,4169,3827,5992,3340,4249,4658,4481,8517]),(166458,[7185,4265,7477,7287,4469,2388,4536,6091,3934,4165,5624,5814,4467,3722,4517,6089,6257,6406,4270,6607,6205,2857,8405,3542,5227,4780,3322,4657,4469,5358,7646,4420]),(153127,[4547,5530,3575,7424,5741,3174,2522,6505,7050,5329,5871,5495,3473,7447,7182,4835,2354,1710,5299,3048,2929,4597,6459,3018,1940,4605,6359,6495,3798,5602,4425,4789]),(165326,[7323,5367,5085,5223,4659,7448,5438,4437,5988,3478,804,3610,4679,5488,5802,5947,5472,3522,8087,4978,5676,5416,5386,4855,5058,6392,2697,7342,3747,5344,4588,5990]),(154706,[4931,2835,3411,6447,4574,4844,6228,6064,4612,3203,4508,7624,6993,2917,5856,3903,5918,4643,3210,3362,2942,4885,2483,4833,6648,3209,3633,5276,7299,8551,2834,6030]),(135687,[5803,3021,4711,2451,5609,3400,2820,2506,4449,5503,4359,4213,5131,4027,2405,2824,5648,6432,6212,3366,4429,3509,1534,1713,4744,5668,6789,4666,2222,5606,5567,4350])]
private def n2_7 : LNR := [(150554,[5243,5368,4678,5211,5015,4699,5911,4383,5562,4116,5320,6072,3134,4686,4599,5162,5187,4953,4813,5623,4830,4011,4039,4370,3889,4969,3771,3696,4127,4322,4658,4137]),(161966,[4454,6846,5956,3271,4448,6805,3245,6491,5899,1434,4001,3505,3904,5304,6668,5775,3362,7986,5523,5860,4316,3654,5184,5310,6756,4836,8308,2214,7210,6058,4088,3295]),(163016,[2367,5704,4361,4280,3649,4090,3972,8206,7330,7356,4383,5174,4602,3980,2834,5919,5611,6719,5969,4106,8181,5834,4378,5685,4203,3544,3902,3801,4656,5323,4655,8242]),(174554,[3613,4027,5406,6290,6360,7449,6261,4721,1441,7726,8556,5044,5342,6398,5104,6110,6684,4756,8743,4089,5119,6114,5541,5161,4230,7070,4724,4122,6872,4421,4171,2889]),(141601,[5554,1968,3905,1961,5515,4736,4915,2974,4454,5977,3543,3891,6058,5255,2819,4662,6120,6912,6005,2470,3427,4574,3094,1575,4347,4584,6977,4465,3000,5361,6853,3650]),(166648,[6928,4380,5237,5579,4546,6697,6674,3300,8018,3459,957,3234,4835,5508,7101,4829,6104,3848,8049,3891,6734,4785,6070,5033,5705,4953,4411,7486,3887,4619,4562,5229]),(165383,[7020,6565,4836,5982,5073,6024,5486,2387,7263,4505,2581,1623,5685,5457,6646,4893,6307,3106,7275,4400,6361,3921,5631,4556,5116,5283,2310,6604,5322,5750,4992,6423])]
private def n2_8 : LNR := [(153731,[4592,5089,5306,3859,4415,5266,5798,4113,5434,4653,5616,4479,4688,4299,6443,5398,5016,4760,4062,4137,4547,5964,4908,4620,3548,5772,4524,3927,4300,3755,5064,5379]),(154200,[5843,2251,4714,2629,5825,3183,7071,5098,4230,4230,6164,3024,4406,6448,2444,3849,4767,3816,5076,7862,3628,6846,7442,6342,4846,4086,5669,4443,4615,5538,1890,5925]),(144746,[4980,3618,4014,5910,4051,4953,3256,4185,4925,3485,4197,4567,6133,5500,3865,4375,5334,1811,2812,5545,8087,5717,2583,7384,3597,4619,4747,3460,4086,5336,6676,938]),(167736,[4972,4239,4844,7339,6786,5575,4654,4030,2119,7365,7607,5141,5462,5585,5976,4798,6047,3590,9327,4007,6086,5218,4834,5260,5265,5606,4276,1924,8320,3505,3840,4139]),(159741,[5005,6049,3554,5107,6309,1734,3276,7799,6156,6402,5868,6516,5607,7599,6413,5787,1383,2581,4442,3335,3994,6693,6246,2281,3756,4321,6281,6889,4646,5277,4741,3694]),(160068,[4459,5868,5033,3055,4379,5590,5974,3393,4852,6731,4566,8841,5463,954,4160,6464,3702,2074,6384,6190,3947,2465,5640,7438,6129,4359,6732,6091,4478,3720,5998,4939])]
private def n2_9 : LNR := [(151228,[4704,4975,4851,4304,5423,5394,5447,4410,5307,4858,5026,5281,3687,4518,6457,5769,4705,5368,4115,5463,4387,4943,4483,4478,4314,4594,3895,4112,3446,3305,4292,4917]),(149062,[4538,3536,4288,5380,4412,5027,4452,6078,4489,4000,4787,3079,6342,5236,4798,4207,5416,2005,2424,6460,7325,3911,1037,8448,3983,6679,4884,4499,2431,5522,6294,3095]),(160170,[5709,3614,5984,7465,5119,1569,4753,5491,3752,4524,3882,5592,5350,3848,4360,5652,5006,6962,2910,5190,5792,3542,9621,3945,6316,6246,3873,4817,3781,4314,6973,4218]),(161905,[4747,3897,5123,6378,7156,6090,5858,5213,269,6636,5144,6277,3617,4362,5439,3527,4956,4633,7756,4353,8481,6342,4460,3970,5839,4896,5604,4734,6969,2642,3951,2586]),(148437,[5109,2753,4054,5412,3304,5287,6619,6264,3205,3723,3799,5809,5201,3975,6995,4471,7011,4739,2607,1598,2891,3546,3351,5137,5879,2585,3722,4958,7398,7028,3884,6123])]
private def n2_10 : LNR := [(155591,[5054,4946,6460,4160,4130,5035,5643,4826,4899,5580,4714,4884,4171,3488,6472,4835,4271,4658,4423,5352,5311,6384,4742,4015,4063,4940,4625,4089,4481,4966,4863,5111]),(160675,[1751,6031,3988,1728,6187,4455,1817,5805,6818,4751,4319,3279,5715,4660,7885,5009,6044,6664,5743,8359,4036,4931,5041,4810,7980,4177,4927,4818,7147,6215,3754,1831]),(159824,[2599,6704,3368,5952,3367,5861,5023,7858,8162,7548,5342,4761,3879,4641,1524,4195,6870,7875,4122,3294,8063,5396,6062,5038,4093,2258,4316,3855,3416,4227,3481,6674]),(144059,[6488,5302,3948,3133,6892,2572,5752,4041,4904,7947,2888,3039,7022,4783,2270,3693,3866,6695,4617,2929,3531,3979,2238,1078,4553,6489,5806,4380,5052,4952,5650,3570])]
private def n2_11 : LNR := [(153019,[4851,4638,4437,4527,5737,5231,5851,5134,5238,4039,5864,4939,4211,5415,5307,5819,4702,4989,4396,5555,4426,3169,4108,4775,5027,4706,4377,4326,3955,3204,4455,5611]),(153902,[6601,3822,5825,2952,4693,3818,6023,4845,3681,5271,4798,2185,3341,7581,2902,2284,5227,3261,3484,6260,3321,6695,7595,6418,5445,3310,5660,4723,6688,4256,3976,6961]),(173115,[4047,6106,6045,8024,9239,6895,5172,4876,1983,7154,6786,5975,4293,5758,4442,4287,7291,4707,6883,4048,5159,6466,3964,4391,5771,5758,5127,4931,6165,3865,4100,3407])]
private def n2_12 : LNR := [(151990,[4981,5604,4636,4752,4303,5435,5081,5209,5077,3323,5440,5701,3383,5492,4083,5512,4755,4642,4590,4822,4057,4227,3979,4555,5702,5759,4359,5134,4835,3227,4700,4635]),(167348,[5579,2754,6691,6678,5179,3992,4074,6427,4790,3303,5481,6431,6104,3409,4937,3799,5827,7666,4906,5460,4616,2715,9777,4568,4188,7998,3630,4456,4380,4476,7516,5541])]
private def n2_13 : LNR := [(147113,[4782,5225,4683,6096,4774,5055,5912,4044,5256,3910,4835,5027,3908,4822,4875,4785,4198,4723,4438,5626,4326,4601,4573,4109,3935,3939,4521,3010,4089,3744,4680,4612])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cB2 cA2 cSh2 cWK2 cBK2 cU2 4096 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWK2 cBK2 cU2 16777216 4890 765187200 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWK2 cBK2 cU2 16777216 4890 765187200 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWK2 cBK2 cU2 16777216 4890 765187200 cN2 5 9 = true := by decide
private def cW2 : List (Nat × Nat × Nat) := [(3,0,30),(8,0,129)]
private def cP3 : List Nat := [0,1,2,3,4,7,8,9,10,11,13,15,16,20]
private def cB3 : List Nat := [0,0,0,0,0,0,0,165,165,0,0,0]
private def cA3 : List Nat := [0,0,0,0,0,0,0,2,2,0,0,0]
private def cWK3 : List Nat := [40000,40000,40000,40000,40000,40000,40000,41650,41650,40000,40000,40000]
private def cBK3 : List Nat := [20000,20000,20000,20000,20000,20000,20000,17500,17500,20000,20000,20000]
private def cSh3 : LNN := [[11,0,1,1,0,4,5,6,7,8,10,7,11,2],[0,11,0,1,1,3,4,5,11,7,9,8,7,3],[1,0,11,0,1,2,3,4,10,11,8,9,8,4],[1,1,0,11,0,6,2,3,9,10,7,10,9,5],[0,1,1,0,11,5,6,2,8,9,11,11,10,6],[4,3,2,6,5,11,0,1,5,6,3,10,11,9],[5,4,3,2,6,0,11,0,4,5,2,9,10,10],[6,5,4,3,2,1,0,11,3,4,6,8,9,11],[7,11,10,9,8,5,4,3,11,0,1,2,3,7],[8,7,11,10,9,6,5,4,0,11,1,6,2,11],[10,9,8,7,11,3,2,6,1,1,11,4,5,9],[7,8,9,10,11,10,9,8,2,6,4,11,0,2],[11,7,8,9,10,11,10,9,3,2,5,0,11,6],[2,3,4,5,6,9,10,11,7,11,9,2,6,11]]
private def cU3 : LU1 := [[(2,5,7,20000),(2,5,7,20000),(8,11,13,20000),(8,11,13,20000),(2,5,7,20000),(2,5,7,20000),(7,9,11,20000),(7,9,11,20000),(8,11,13,10000),(1,9,11,10000),(3,10,11,10000),(3,10,11,10000),(1,9,11,10000),(8,11,13,10000),(7,9,11,10000),(1,9,11,10000),(1,9,11,10000),(7,9,11,10000),(3,10,11,20000),(3,10,11,20000)],[(4,5,7,20000),(4,5,7,20000),(8,12,13,20000),(8,12,13,20000),(4,5,7,20000),(4,5,7,20000),(8,12,13,10000),(8,12,13,10000)],[(4,5,7,20000),(4,5,7,20000),(4,5,7,20000),(4,5,7,20000),(5,6,10,20000),(5,6,10,20000),(5,6,10,20000),(6,8,12,20000),(6,8,12,20000),(5,6,10,20000),(7,10,11,20000),(7,9,13,20000),(7,9,13,20000),(7,10,11,20000),(7,10,11,10000),(4,8,12,10000),(4,8,12,10000),(7,10,11,10000),(6,8,12,20000),(4,8,12,20000),(4,8,12,20000),(6,8,12,20000),(7,9,13,20000),(7,9,13,20000)],[(5,7,10,20000),(5,7,10,20000),(5,7,10,20000),(5,7,10,20000)],[(7,8,11,20000),(7,8,11,20000),(5,10,12,20000),(5,10,12,20000),(7,8,11,10000),(7,8,11,10000),(5,10,12,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(766704,[15192,16530,17978,19085,16414,22832,17178,21010,21662,17102,19197,17910,20526,25031,17136,19294,19474,17078,18313,20211,20508,20070,16680,20603,16254,23102,17438,23833,21098,16014,20364,18811,19198,21278,17691,22032,19946,18551,17090,16990]),(710357,[29841,15610,21842,22666,22608,17385,20642,26053,21964,16935,8466,11566,20688,15675,7957,17642,21102,20047,23226,8413,21970,18366,17872,8483,13827,23474,24702,19264,7977,8004,19455,20258,25066,11823,9990,14607,17055,17552,26954,13330]),(731939,[17483,21372,10218,12314,14640,17579,24673,22815,14629,20760,26498,18342,15208,13649,11194,11763,15575,27050,19766,17231,17393,17443,20177,11373,23039,20132,19874,24858,18287,22926,5889,11680,11473,16572,23127,34613,12202,31035,19107,17980]),(756215,[17911,29055,8497,15090,16852,19347,25803,21312,20525,18167,21441,16874,17606,14160,12621,18664,21217,22482,20822,16781,17282,17078,20774,13987,21017,13459,7236,22789,18299,25184,6201,14355,15286,27335,20167,24718,14849,34987,26762,19223]),(727144,[26951,18512,24991,26060,24241,17997,8214,25583,21894,22504,18071,21728,18971,19581,12694,17531,21001,17795,21818,12214,25640,22045,14596,5985,13357,20282,23064,16186,6068,6639,13655,24017,16545,14395,16815,11570,14092,25801,24203,13838]),(665856,[14048,23237,14513,11098,21270,16233,10670,21749,18834,16701,20467,17735,15222,17853,11137,14942,10360,14167,4792,8527,7311,12846,16145,13322,25029,22192,11961,21811,24200,15748,27635,15973,14864,21756,20947,2640,25711,18734,22865,20611]),(675792,[6419,7012,19793,18011,13519,20215,12550,23131,20140,23520,14329,18718,16764,18821,19709,28247,24990,23620,10078,16042,21826,5305,20449,21274,19634,16580,15279,6814,20180,17710,13028,7376,23692,11296,14038,13926,11697,21843,16943,21274]),(784630,[16551,13520,8967,12745,33030,10562,21639,18733,20721,20161,23359,16148,17855,14672,18116,20279,7696,21303,20328,21909,29869,21412,28723,27698,16046,27170,26695,14008,15180,26271,20681,24624,25289,22277,17407,11716,15449,20425,13534,21862]),(767567,[18466,22423,23078,16899,22204,14890,13768,15572,18502,15895,14668,21022,14569,19062,31766,12265,26142,26924,25905,20902,13683,8143,14321,19507,17765,14244,21719,33590,19337,23888,15688,23024,27609,10819,28365,14501,21994,13254,18026,13168]),(769997,[17705,24422,32709,18622,9523,9064,28866,22989,17941,15629,27058,29610,16526,25012,23562,14021,13682,15589,21870,14445,15220,23710,18864,29942,20110,13755,20717,15551,19155,20944,17950,19057,16710,14518,5745,16728,19806,17435,23757,21478]),(708359,[16051,17642,8536,21377,22065,19014,26125,16742,6744,23889,19501,25716,16082,18008,19014,14278,18844,4432,12935,23132,21170,13597,19255,9260,14073,6615,24339,14498,18855,13228,26519,17773,23946,24853,16545,27775,17739,12594,21618,13980]),(757215,[20372,22076,20045,21278,11133,17525,15062,13798,18271,16954,12345,20393,12629,13344,23592,6362,24926,31175,19681,31519,17756,8232,10327,22131,23798,14278,26840,28408,20131,21141,14996,28903,23791,18022,25343,13056,22027,15373,14754,15428]),(721974,[26112,18136,18313,18844,9653,21816,17594,8786,22113,27378,28225,5798,20991,17563,26479,22138,21845,20204,18948,22205,9228,18205,17375,23174,16200,24011,18181,9737,8710,14247,16660,14300,9183,22433,23876,15387,22548,10467,21675,13236]),(690478,[19087,16739,25394,19148,17041,11525,15753,29859,13717,12967,9610,18045,19388,12389,16165,27831,18280,9862,15434,26236,3673,23377,15507,19032,19524,15593,14549,14697,13036,22973,19629,26750,11263,20576,22073,25866,12453,16546,1755,17136])]
private def n3_1 : LNR := [(738494,[16553,17242,20710,20394,20086,16109,21090,19676,23058,16739,21736,15823,18271,22444,20184,17481,16451,18463,15725,21258,19859,18850,14840,12210,18091,20239,17842,20928,20678,18729,20541,14057,17357,14901,20150,19049,17499,15901,15801,21479]),(719021,[26620,13746,21522,24943,15632,16962,20131,25782,19064,20165,17210,12038,21758,20380,7476,16707,21590,19294,26657,14608,19610,23290,17227,11587,4197,21008,23274,22561,12682,7935,11802,22781,16315,19866,11208,4184,18112,24326,23702,21069]),(792891,[23385,20324,13335,15782,21334,18769,22617,22441,18698,17538,20095,19789,18048,19837,15994,18889,21297,26403,19377,19164,15522,17250,25888,15755,17749,21626,14640,26410,17588,24483,6003,16588,12739,24817,20439,33338,9832,28675,29451,20982]),(745966,[22256,17539,8849,17413,13394,17295,20783,20353,19654,10310,19001,19998,11669,16562,16245,18237,15913,23627,21192,18329,9020,12115,21660,15451,19208,23145,21023,24958,18521,24171,12738,15109,11019,20667,18311,34407,14812,36434,24255,20323]),(711150,[9750,11570,14626,23333,14100,15265,18877,8929,15270,15235,14320,22756,28335,21665,19155,14629,15977,27594,26614,11009,19164,25817,27914,11056,23543,17838,6435,11575,23398,20697,19344,20434,16205,18834,22311,14937,16871,19007,15024,11737]),(688349,[12482,27004,11134,10974,22296,19744,12981,25358,21278,23197,15596,21055,18728,14797,14095,8903,16835,7359,11328,10692,13730,13587,18830,16031,26004,24063,15391,22180,20157,23188,20988,20216,6401,21826,17383,5413,19767,15645,21059,20654]),(654440,[6839,7524,23924,20528,18164,20556,12802,13985,18696,21173,16080,13650,14307,13063,16348,18635,28090,18456,6943,14709,28654,8891,18727,28110,16840,10330,15884,11883,13689,18318,13532,9547,15974,7563,17770,17593,15801,24780,16952,19130]),(738255,[16277,24269,19581,14047,10777,23251,12927,6778,21721,29230,24018,15953,18752,16741,21334,24406,14813,22191,19790,23637,11909,22613,11097,18511,11671,25478,21626,5874,10499,19264,20670,17120,15085,16454,24650,21092,24946,13896,29425,15882]),(760355,[14036,22338,19789,19012,14804,17358,17153,18714,19871,19891,14836,20541,14913,17304,25812,11114,26602,28759,26567,27328,15705,3810,14127,20032,18215,16173,23095,26081,21307,15478,16292,26784,27905,23025,24661,11712,18830,14955,12545,12881]),(730680,[27108,16405,20028,13378,17070,26002,10064,15890,10529,12107,18792,17815,16024,9807,24357,14771,15782,10076,22669,22779,24755,29356,17533,18300,30625,16475,16043,19982,24233,12093,7063,14640,25106,13020,17533,19247,20102,16099,19322,27700]),(779556,[21809,22740,29748,15735,8445,14168,28965,23154,17996,18449,26862,23083,11158,28716,21494,18190,14749,18017,16301,10923,15249,21228,25528,32887,24389,20222,18112,20925,17611,16142,19475,22131,19500,15843,8463,17677,20638,17991,18215,16628]),(749368,[17350,24362,23996,15475,14450,18294,11065,18542,16239,11606,15970,21554,15400,17490,27275,12183,26922,27237,24974,25147,15730,5065,15333,16474,11646,15328,22730,25180,22965,22881,19308,24836,26813,18662,22670,13532,18500,16346,18343,11495]),(690549,[2481,13029,13972,22063,16642,17752,18306,4140,20562,9146,12998,21105,25128,20248,16170,11590,19009,20522,27307,10429,20337,25371,23466,15717,22475,20263,11854,15695,20514,16625,18723,25414,15481,16328,17244,23545,19020,14401,13863,11614])]
private def n3_2 : LNR := [(735353,[17939,17105,17524,15047,20505,17547,18788,20837,20482,14918,20169,20204,17051,24504,20283,15153,23351,15473,12583,16063,22114,18561,16442,16389,15543,19840,19975,16104,17692,19169,17102,21030,19238,18449,22442,19348,17887,16294,17719,18489]),(688700,[24894,15980,20002,27848,18910,16934,11253,25503,14090,19491,12038,14024,19241,19346,11791,12020,21478,14835,26097,8285,18726,17095,16516,14522,12663,24339,25176,17814,8954,4730,11515,18763,20769,17709,11085,13531,23670,29990,17796,9277]),(730154,[15993,16633,15734,13347,12147,14674,24037,19471,21353,14019,16264,13551,15272,12891,13371,18040,17467,22780,16609,19980,16004,15736,25258,12353,27640,17971,18580,24503,15411,19286,5746,19305,12161,28932,23009,31389,10000,23778,32588,16871]),(715314,[13458,14616,26614,12663,28178,17305,16851,31172,16200,24512,13178,17804,14451,16733,15654,24104,15673,13829,17687,27779,7090,25775,24683,19397,12565,18803,11054,19999,16147,26169,16729,23740,15503,21648,14209,18012,14497,14433,3869,12531]),(697030,[7258,10273,15123,24467,22321,19838,16253,3416,21428,9543,15843,20476,26244,15516,16966,8492,21736,28311,25964,9756,16075,26650,22892,13799,19621,13492,11387,12187,24902,22154,20205,26544,15073,14504,13299,21922,22766,12799,14733,12802]),(681588,[13604,24671,14248,12876,27129,14484,9679,19188,22005,23352,18286,16332,24461,16095,15856,11749,11720,15172,4584,13018,5235,17008,9541,18946,27955,16995,10934,23988,20749,15833,22919,15611,11588,17809,21347,4518,28428,19130,24958,19587]),(730200,[21009,10138,9974,25375,19856,25626,31871,12778,4155,28063,16176,25063,18314,21593,25639,19338,13742,10167,13049,20229,14479,16052,16458,10806,16224,12090,20147,23686,14720,12318,32934,17074,23651,22719,17231,19215,11880,16077,25075,15209]),(722244,[16845,29765,14802,14769,6954,24836,13880,7195,23796,25087,24489,8226,16663,13569,24088,24615,18068,19059,18154,23786,13630,20787,18181,20564,8162,28287,15131,3459,10799,16005,18501,22641,18509,15794,20982,23977,19550,12853,26399,19387]),(744713,[19150,25554,25235,20922,12189,8317,25996,27558,24615,12944,21758,25004,14441,26525,24777,18879,9238,15608,26641,8082,12581,21492,22263,31660,20792,5805,16265,15416,12335,19910,19248,13055,22311,14588,13309,16124,18265,13051,20517,22293]),(712788,[29293,18586,25281,7391,14228,26060,10061,14908,10563,9047,12744,23879,17282,8497,16527,19491,17666,11215,21922,17150,26415,19619,17530,15331,22373,13674,15831,15098,24298,17843,16535,12590,20807,20388,17463,19571,20506,14986,18747,31392]),(767917,[17222,30076,30398,19417,9533,18114,27080,20775,20145,18509,21489,24333,18753,27497,22640,18554,10165,17615,14987,9000,19770,16902,21612,30178,29012,12517,27547,16936,21192,13581,16488,17572,16968,21748,6318,19698,17299,18428,13681,14168]),(690946,[20151,27677,9433,14380,16328,11538,12771,19519,21111,15641,20226,13799,22138,13751,15238,19728,18513,12256,7473,8772,10854,13226,21030,17916,21113,25605,13143,29609,24345,24155,29026,16673,14323,6436,13123,8759,23322,17790,16952,23103])]
private def n3_3 : LNR := [(733826,[15175,15721,21629,20543,21375,18332,22128,17639,23393,13981,21154,13185,22232,18857,18616,17867,17569,14996,15656,20965,19978,14750,16129,15850,18564,21958,16677,18768,19692,16505,17931,17258,20207,19185,19743,19953,17821,18785,15081,17978]),(677117,[27781,18531,20967,19391,16986,18198,17196,27498,19625,25131,14243,12603,18067,22277,4058,12871,15767,23135,19804,9957,25039,16567,15898,4179,12789,20538,21986,17141,11987,10266,13129,22748,22169,10499,8523,12147,17976,20052,17912,11486]),(759426,[19822,17643,10536,18788,33218,16888,16202,17764,10095,12218,27901,12957,14328,12032,14390,22092,13985,24007,21433,17930,24339,19662,17528,28783,20929,22458,28459,7193,19033,30787,20686,20914,23675,19386,17523,12701,16894,17272,17927,19048]),(681502,[12988,17754,26149,18546,20399,13426,17591,23149,6333,21594,11265,13990,16202,17251,14623,28515,13977,17241,11358,20463,6209,26482,15993,20782,8831,15795,14712,16216,20086,22698,10530,27653,13926,20060,22758,21797,16288,13412,6250,18210]),(735743,[7522,11721,15131,24949,17932,16242,14169,5124,19427,15925,18114,25382,22910,22405,16910,16222,22932,27065,26786,11438,16877,27334,23567,5304,25416,17195,15629,12932,21789,16045,26312,23086,11798,20300,17021,17852,22921,15951,13325,26783]),(703496,[24376,13189,20923,7821,13054,24409,9752,20475,14821,12873,16939,22755,16947,8498,22479,8290,9768,14638,23023,24009,25916,27071,17387,16233,13846,17542,11951,21477,23144,11412,14205,12513,24515,22240,15037,21647,17904,13467,17761,29189]),(712157,[15615,19231,6056,23618,20146,17867,27562,13616,8715,23646,14489,23196,13207,20803,24403,18227,23517,5846,9392,20994,21527,20253,12682,10523,17468,9485,21992,18940,14685,15871,26778,13911,23602,23660,13711,23830,19060,15506,22893,15634]),(756914,[16954,18714,21894,17282,12774,13789,13164,18071,21381,16957,13456,23367,14546,17068,24794,13863,23911,25036,29104,28907,11299,635,10149,17328,21076,14826,26252,25297,18044,23278,16744,28731,25645,18466,24988,13553,22438,16958,21248,14927]),(749126,[21428,16446,11912,26336,20307,26163,23558,15826,8544,23702,19646,27643,24564,19328,17624,20879,20945,8082,8729,22324,21197,12903,20901,12266,18048,4587,27023,19681,16820,16950,24713,19252,19160,25054,12697,24155,19974,15041,22662,12056]),(702739,[32068,11468,18838,11813,15847,26547,8954,14212,18177,19539,12710,13290,18734,14882,19016,12611,11752,12429,22915,22547,21734,22371,15845,22473,23988,12704,10757,20490,27639,16813,10297,16381,24605,16582,10250,22171,17293,11313,16087,24597]),(704314,[14668,7226,23681,16842,11772,19857,15042,14639,25975,19695,14376,21139,9123,15314,14833,27066,29259,16943,13748,15303,27190,19222,15493,28144,15476,11205,21096,20057,22349,17404,25702,7721,11608,10498,22406,13474,9096,26730,17178,15764])]
private def n3_4 : LNR := [(748908,[21681,16368,19567,20060,17163,16711,20411,21369,18983,15656,22087,13225,19792,19683,18610,15684,25303,15807,16988,17917,19883,20230,14117,20125,17101,18816,15140,22698,19210,20428,19353,18366,17078,17357,19717,19215,20759,16071,19038,21141]),(665767,[6376,3842,23530,20571,17349,20204,15458,16776,18371,19690,13103,19034,10425,13808,13210,17937,24812,24531,7592,16563,22839,8829,21910,29012,10890,15973,14150,9714,15359,14779,18165,7069,19776,10559,17301,20251,18040,24173,19280,24516]),(766290,[21614,10433,10635,18005,30712,12161,13557,17161,12696,17506,30437,11845,15479,16657,15012,24521,8436,24715,18231,19787,28815,23999,16179,27600,27949,20029,24856,12512,15929,24934,20065,20863,21550,23734,21346,12124,20542,21601,17425,14638]),(700674,[17238,13909,24966,20009,14995,12521,19327,27846,10852,14569,10954,21712,26322,19741,17236,29225,13249,16383,14263,26410,10753,28935,22288,15038,8629,15180,15443,16279,15455,24973,12573,17629,16678,13784,30657,15575,16881,19082,4148,8967]),(756421,[15785,26747,26144,16372,12213,8563,30390,20747,20552,16079,26198,30103,18827,27118,25329,15567,12175,17614,18791,16792,16372,19566,22521,32005,21097,10556,20699,16411,17006,12366,13739,18082,17489,15866,3571,20011,20044,17571,20358,18985]),(719886,[22989,15713,18559,9479,22014,25831,12220,16363,16985,19871,11853,15070,20518,12190,22561,16854,8637,7467,29583,17673,19608,20280,15054,18239,25631,16892,13062,20256,25286,11255,8802,11274,28546,19059,17348,23097,20836,16205,13837,32889]),(721976,[16835,27494,18956,7003,5256,23659,17769,7910,23170,25033,26203,10666,16921,16525,27160,21533,20579,20286,18261,17233,14943,26004,16280,15877,11354,26564,18561,6677,6387,15731,26888,16741,21368,16906,24691,20006,17153,16877,18084,16432]),(715439,[22194,27293,13635,14626,10530,27076,13134,8862,20098,26167,20477,7848,22545,23320,16797,22646,20316,20045,24145,21128,9636,15380,18150,23333,15161,25508,17642,6294,11368,15968,22818,17307,11744,20921,20589,20912,20073,5318,20250,14185]),(732523,[17368,15721,5980,22851,20055,22091,28774,14058,5870,29283,16189,25167,18289,15250,19115,17359,22445,15554,16274,18672,14996,18010,16313,15033,18908,5726,18205,24436,13202,17092,29521,18872,24914,29393,13323,17423,13549,13818,22391,21033]),(767609,[24696,19064,3306,18291,33609,14355,18807,17349,17694,14813,23969,19792,17851,17615,16546,26581,15390,19901,17346,14267,28998,16668,10717,27662,19980,22657,25743,7647,26071,24675,19528,18753,22575,23743,21991,20232,18588,17125,12631,10383])]
private def n3_5 : LNR := [(752982,[15940,19987,19578,20844,20654,18024,21928,17344,22133,17414,15390,17389,20234,22866,23057,17188,19053,15872,15781,21848,20622,20069,17283,17192,21133,21679,21648,17964,19274,19844,17626,15576,14407,16987,16659,16299,17344,17615,17504,23733]),(677795,[22704,21795,18505,28136,20762,19623,15360,28617,19261,15258,13810,16969,13275,21393,14136,13097,13890,14328,30806,6453,16264,20879,16145,12868,10383,12421,26096,17907,2482,12210,15256,16068,19990,7234,12109,14539,18825,18403,19217,20321]),(747923,[17773,16114,11417,15822,12876,18647,21564,20533,19177,19871,18569,21542,14320,11661,14393,18647,15010,21116,23561,20801,11767,12521,15464,10184,23752,23796,24475,25530,17650,23127,5979,16814,8261,20584,21487,36135,16093,36026,25272,19592]),(675730,[8578,9137,19667,16840,13717,20326,10344,19031,23595,18990,18670,18471,14763,12473,17057,29662,26665,17523,13802,20595,30916,7011,19003,23032,14680,9562,17635,13205,21315,11877,19518,13058,11904,12576,18498,12910,10797,24868,17778,15681]),(814862,[27264,14796,7767,18625,31817,13093,21614,16948,19212,20515,24821,17737,21895,14319,18814,24509,12264,22292,20626,13247,32332,15679,23103,29991,13547,23133,27359,16906,20806,26365,20920,24544,19916,22659,21842,19476,25592,17966,13218,17333]),(708491,[11672,9050,13719,26609,14119,20009,16177,7327,19951,13587,14881,18916,26919,16126,14808,12875,20706,29300,24884,11182,14018,26666,21467,8733,26055,13258,13489,14049,20811,20026,27088,26885,15730,19705,11534,20708,17796,14690,14436,18530]),(730931,[19995,16549,10174,22250,23691,21103,21233,12861,4045,23376,24303,24531,22851,25603,18214,18761,25718,9298,9680,24455,17698,17244,17083,15604,15543,9306,18383,26094,17266,16851,23996,14851,23564,15225,16128,23546,15621,13814,23020,11403]),(721024,[20160,27392,15020,8690,5197,20626,17072,7382,24189,26388,22640,6911,20876,18537,21786,21550,22177,17693,18343,17070,13398,26154,21493,20463,11765,24053,20478,8339,8769,15809,23527,10534,24109,18207,27188,19809,15348,15805,19560,16517]),(704040,[29148,16745,23996,7644,15758,23295,12314,10379,11958,13760,14390,16325,18334,14985,15512,20527,11293,15091,19259,21121,30355,21436,14171,14311,20422,15527,10521,24677,21142,13939,7786,16614,23226,17345,17681,20894,22889,12845,17399,29026])]
private def n3_6 : LNR := [(766409,[16488,17415,22756,22174,19456,20239,20756,18532,20462,17565,20214,20303,21228,17013,14932,18836,17998,20717,18123,19362,18206,16429,16273,18485,16503,22850,20821,22749,18466,19017,22824,14088,18014,18117,23080,19513,20813,16476,16776,22340]),(695661,[28781,20778,21164,24713,18041,25743,21312,23868,21659,16535,17794,11969,14043,18450,12878,18014,12564,19671,25166,13537,16873,15042,14402,8118,12682,20287,23224,14627,11401,4542,18165,26394,16606,4729,11545,9538,19321,27397,18002,16086]),(721036,[18078,27483,16263,13882,15498,20283,12087,24504,22064,16388,19057,14299,24004,18157,21099,15254,12051,10619,4718,3841,16520,18865,22128,16905,25858,19181,18286,25559,23699,19629,25668,23416,11128,21156,19958,6564,18474,18595,20460,19358]),(680037,[9860,5840,22933,20555,7818,19470,11892,14527,23068,23869,11886,16580,15581,20449,16607,26140,21384,18692,13005,18432,29491,8489,18451,26128,16144,10358,17132,13249,21611,21254,18359,12354,12453,14339,12605,16249,8407,24268,18460,21648]),(703031,[14276,15371,29295,9439,24154,15242,16145,28365,16073,20358,13997,15914,16044,14100,16114,26870,19747,14277,14478,25658,10680,24767,23618,14377,12355,16309,13310,22045,11950,25197,16705,24544,16440,22259,13660,23459,18653,11923,3364,11499]),(713943,[27611,19695,18485,7344,21296,25652,14373,9584,20277,10375,10506,22679,14739,13573,14142,19285,19186,9165,22566,22737,21219,27577,14609,20561,20570,14431,14809,18971,27826,3220,13568,10595,25456,25276,19180,15434,19604,16669,13331,27767]),(719329,[24731,12470,8107,26316,20456,22981,28462,12786,6926,23623,15563,27568,15666,22023,25629,18905,13897,11268,7285,18260,16165,16596,17831,12238,13139,10008,21016,19988,21459,19275,27103,17439,22429,18589,20603,22174,12692,13873,22574,11216]),(748557,[18879,18794,12935,26462,18189,23540,27707,14785,6358,23474,20806,23018,20423,18630,18658,16250,21900,4365,12952,28143,19496,18575,24296,12661,15343,9518,13122,18253,14262,20216,27552,13286,25593,20409,17755,17062,21283,27961,23945,11701])]
private def n3_7 : LNR := [(736752,[17813,19774,21751,18897,17705,18548,19087,20693,19173,19289,22046,15918,17069,16849,16017,18281,16448,21160,17499,19157,19521,14965,22350,16619,18774,18556,18995,18793,26881,15163,19860,15686,16952,19340,19682,19813,15717,12835,18260,14816]),(703147,[14303,10551,12950,17651,17373,14986,13639,7691,20963,15917,12897,13847,23742,29561,13986,14169,23098,22706,31566,11733,15841,21862,25437,14572,24078,11857,8817,12830,20976,22470,25352,22662,13567,18455,11976,23561,22357,12903,13656,16589]),(681640,[18917,25338,8542,15049,15481,13001,10493,24654,16210,15581,15745,20537,21486,12286,14921,14187,17960,15091,4375,8985,9706,16383,17649,16988,22146,25081,13400,29257,20284,25224,25751,19347,13809,14888,16063,7238,23932,12934,20699,22022]),(773927,[20144,21170,12351,15235,30022,12651,15983,14679,9848,11432,25729,15485,24495,14113,11112,28073,11595,22580,23799,19126,28265,18275,15405,28323,18133,20114,30429,15345,17604,26563,24531,17443,21362,22732,18289,13375,16164,22572,17983,21398]),(750465,[17585,24363,23895,18978,10750,9168,30109,22978,20022,14343,27148,31099,13840,29737,24398,16876,11834,15728,23684,9358,14888,21874,12345,32999,20930,13727,15171,15428,17631,17164,17074,12715,19909,16896,8347,21514,16813,16695,22421,20031]),(754460,[32895,15757,22855,17841,14058,28610,13992,19786,17084,10695,9394,16834,16067,10732,20135,14856,18733,7142,22708,23003,24223,26244,15437,18395,22044,21609,11583,16491,26483,21118,15746,11904,25325,26470,17677,19598,20358,16629,14802,29147]),(750103,[18696,29425,14929,13208,10448,24768,12627,12604,21085,25262,26818,14789,22711,17160,26668,24892,24120,19089,17113,18547,16386,19503,20152,21581,7175,31046,14605,5729,6398,11473,14442,21125,19174,22292,24311,23549,20298,11081,27330,17494])]
private def n3_8 : LNR := [(756468,[16484,22342,21009,25211,21511,19542,19498,20355,19821,18994,17379,18212,17952,18087,15836,17521,18118,15785,19935,22268,18105,15141,18571,18240,20916,23570,16264,17793,22263,17970,20747,14291,16691,17088,19144,20850,18694,16187,16666,21417]),(655905,[23864,18315,18907,21024,21341,22356,22532,25536,16971,14528,11147,13770,15112,15221,5747,14502,22314,21740,21518,6608,18177,18171,9421,8663,13716,20493,28473,15399,10756,8826,11565,17729,16579,11556,12323,13072,19086,15285,18009,15553]),(739426,[17475,18846,10519,17263,15627,15935,23406,13347,25484,14283,18863,17651,9577,22171,14528,21447,18950,20993,16340,17132,12467,19394,24149,14619,16213,20495,20510,27840,20979,21461,5130,11248,14253,28875,19942,26871,11605,29373,23218,20947]),(716032,[20283,14928,25562,19554,14348,8992,17627,31526,10614,19411,14033,17766,24750,14742,20775,29843,19365,15570,12982,22399,8308,25431,16137,14506,13884,17080,11561,13067,13188,23889,14704,25303,18859,19835,26403,24958,15640,21237,1094,15878]),(667185,[5916,12761,16496,22023,18581,14275,19161,3277,18315,5945,12810,19092,26191,13913,15521,12575,17741,19523,25838,12362,18599,21220,25552,14008,20268,18059,7630,13213,19390,17026,19691,26316,13131,15736,15999,20675,22106,18460,19195,8595]),(774659,[17851,21791,24735,19095,14228,20273,14537,18447,19870,20576,16314,16822,15341,20245,20657,5549,29634,28588,20767,27950,17335,8689,15371,17506,18154,14047,24546,23919,23415,23950,14353,29687,32078,21371,21855,10348,19582,16644,15483,13056])]
private def n3_9 : LNR := [(748426,[18876,21283,21531,24755,21389,21797,19506,18476,19398,15644,21572,15425,18389,19741,16977,18023,14976,15576,16779,21866,19793,17280,18686,18077,19609,18973,16765,21957,19851,16058,21070,17195,16647,13299,22779,18411,15725,19187,18220,16865]),(737419,[22503,15634,10079,16019,19584,15796,25126,13910,23681,19676,22565,19615,14639,20870,15206,13450,21558,20761,16960,17072,8349,17453,19398,15878,18900,22301,18886,22459,17936,27260,5491,9228,14382,21416,22063,28931,10488,33506,18205,20185]),(792178,[24001,13120,10629,16740,29765,7396,15211,27103,23013,15555,22625,13476,18454,12760,12130,25223,13349,22673,23869,24751,28896,19068,22982,26162,22900,24462,23747,11014,12534,24468,26354,17588,28630,21926,15878,15803,19409,18820,24080,15614]),(718485,[17233,19039,27296,6472,24182,13565,20166,23822,13213,18059,12584,23530,18711,18507,17977,30816,17418,16036,11374,24995,16949,26155,17966,14037,19924,17111,12425,16973,11832,17746,11484,25449,13195,20591,25448,21257,19910,18732,3989,12317]),(713186,[23710,25856,17650,13528,16219,19101,8599,10879,15864,24304,23364,7583,27654,18784,25790,16113,16472,27931,13832,20488,5890,23325,18417,23102,13528,18701,20270,6061,12653,6734,19984,12922,12565,21309,25053,17298,22094,17209,26614,15736])]
private def n3_10 : LNR := [(752594,[19914,23557,18569,22413,18375,21405,19328,19867,21069,19216,17120,19718,17186,20338,16671,17511,17043,19168,19772,23058,22211,18076,16161,19112,19027,21802,16900,19690,21698,18200,21255,16721,12101,15718,18620,20448,15808,15120,15695,16933]),(714674,[12762,28139,12444,18032,20202,20651,14542,24547,19960,25203,17574,15956,23818,12845,14941,12749,13335,12247,9282,9773,14685,15544,15601,18780,18442,18424,3569,27438,23301,22835,18207,21934,13668,21573,17453,3834,28615,25388,26545,19836]),(709532,[6741,4857,17544,18038,16540,24782,10255,21259,21945,21602,15046,24168,11367,19859,16900,23472,28566,26267,5403,16719,28992,13140,19570,26456,14159,16830,13112,13583,15126,13042,19060,14763,18729,10160,17950,18266,16351,22598,21368,24947]),(711818,[28865,9543,23992,10585,18396,28608,22287,11865,6017,18843,12009,15087,17021,11535,23751,15713,13033,13914,25069,18125,21695,19567,17885,21221,23673,22702,10076,18987,26996,16183,5983,12367,20936,18323,15335,16388,21717,13534,16144,27848])]
private def n3_11 : LNR := [(734059,[18815,17342,19983,16364,21205,17068,22657,16620,22439,15039,18099,14639,20512,21850,22434,14400,19729,14795,15911,19031,20683,18932,19270,15869,15165,19189,20871,17416,19024,22662,17684,18821,14544,18907,19725,15496,15188,16678,17964,21039]),(651453,[21277,16692,25387,24914,25408,19388,16516,24048,10856,21769,14942,9637,15585,16260,10352,10647,14866,23389,20915,8575,14091,16750,12900,8784,7630,21410,28574,14809,11949,5915,10847,17144,15793,13208,7861,14163,18659,18735,21117,19691]),(704886,[14387,18062,23115,15004,25840,13210,17086,25038,18612,23795,8488,18828,16150,13048,25846,30117,11373,14405,23205,19284,3842,23057,19545,14025,12416,10742,15971,20323,15734,25120,16675,22018,21978,14558,22054,22068,15695,15766,4818,13588])]
private def n3_12 : LNR := [(745659,[15796,16861,20032,19607,21848,14281,18374,20549,19514,16988,22260,14157,19792,24066,17912,19244,17014,16067,21513,20022,19508,16335,16054,16762,19874,18170,16375,20242,20535,14156,23075,15643,19000,18389,22002,20292,16568,17172,18471,21139]),(786545,[18440,16507,14768,19831,25587,14051,15820,17043,20943,17884,21247,21713,16848,11326,5814,25030,7824,22908,19823,22446,26469,20404,13174,24676,21348,22298,30732,9416,20583,31558,22359,20315,22385,19472,21352,16709,28178,16880,25147,17237])]
private def n3_13 : LNR := [(739891,[16488,17248,17412,20817,21924,16186,21063,18786,20446,17631,18448,19588,16617,20562,22990,17411,19164,21176,18723,21227,20107,17796,15264,15366,18872,18977,17625,19518,13720,17785,21390,15183,14843,20650,17462,16050,18415,14450,17180,25331])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cB3 cA3 cSh3 cWK3 cBK3 cU3 16384 40 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWK3 cBK3 cU3 268435456 18217 13274363560 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWK3 cBK3 cU3 268435456 18217 13274363560 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWK3 cBK3 cU3 268435456 18217 13274363560 cN3 5 9 = true := by decide
private def cW3 : List (Nat × Nat × Nat) := [(7,2,878),(8,4,9902)]
private def cP4 : List Nat := [1,2,3,4,6,7,8,9,10,12,13,15,16,20]
private def cSh4 : LNN := [[11,0,1,1,2,3,4,5,11,8,9,8,7,3],[0,11,0,1,6,2,3,4,10,7,8,9,8,4],[1,0,11,0,5,6,2,3,9,11,7,10,9,5],[1,1,0,11,4,5,6,2,8,10,11,11,10,6],[2,6,5,4,11,0,1,1,6,3,4,11,7,8],[3,2,6,5,0,11,0,1,5,2,3,10,11,9],[4,3,2,6,1,0,11,0,4,6,2,9,10,10],[5,4,3,2,1,1,0,11,3,5,6,8,9,11],[11,10,9,8,6,5,4,3,11,1,1,2,3,7],[8,7,11,10,3,2,6,5,1,11,0,5,6,10],[9,8,7,11,4,3,2,6,1,0,11,4,5,9],[8,9,10,11,11,10,9,8,2,5,4,11,0,2],[7,8,9,10,7,11,10,9,3,6,5,0,11,6],[3,4,5,6,8,9,10,11,7,10,9,2,6,11]]
private def cU4 : LU1 := [[(1,6,7,20000),(1,6,7,20000),(2,8,10,20000),(2,8,10,20000),(8,12,13,20000),(4,9,13,20000),(8,12,13,20000),(4,9,13,20000),(1,6,7,20000),(1,6,7,20000),(7,9,11,20000),(7,9,11,20000),(8,12,13,20000),(4,12,12,20000),(1,9,12,20000),(4,12,12,20000),(1,9,12,20000),(8,12,13,20000),(4,9,13,20000),(7,9,11,20000),(1,9,12,20000),(1,9,12,20000),(7,9,11,20000),(4,9,13,20000),(2,8,10,20000),(2,8,10,20000)],[(2,9,10,20000),(2,9,10,20000),(3,8,9,20000),(3,8,9,20000),(6,8,12,20000),(6,8,12,20000),(6,8,13,20000),(6,8,13,20000),(2,9,10,20000),(2,9,10,20000),(8,9,13,20000),(8,9,13,20000),(3,8,12,20000),(3,8,12,20000),(3,8,9,20000),(3,8,9,20000),(6,8,12,20000),(6,8,13,20000),(8,9,13,20000),(3,8,12,20000),(8,9,13,20000),(3,8,12,20000),(6,8,13,20000),(6,8,12,20000)],[(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000)],[(4,10,11,20000),(4,10,11,20000),(4,10,11,20000),(4,10,11,20000)],[],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(638816,[26953,20987,17430,28173,26225,24375,22831,20491,22941,30161,21122,25224,26248,25550,27995,24820,28236,26037,24883,24503,27954,23596,22338,23907,25740,20096]),(629038,[12511,32526,23136,29327,28342,14396,14887,22402,17237,12107,33822,22677,29179,27909,23368,38742,30547,32980,22902,23967,12806,22816,18737,21338,34784,25593]),(541946,[26169,9591,17689,14726,12830,21677,27582,23670,32809,11944,26820,19368,18803,15293,23457,24786,30606,17515,13977,31381,24689,23167,11502,22471,26617,12807]),(608430,[22643,18127,22570,16013,10764,29098,35938,23486,33829,12549,29113,30929,16018,15781,31086,27584,27657,26651,21396,25950,21829,27011,13002,24004,33175,12227]),(565987,[21333,29257,24375,27082,11432,29432,15592,18542,20825,30554,18279,28036,6826,35126,27040,17799,15558,27418,17363,19757,21442,20760,11650,25864,13900,30745]),(588770,[35300,15147,23094,26942,33411,23051,19345,25100,18597,16960,22609,20008,7484,15173,19834,18940,26936,25999,14836,15105,28419,28522,35335,17779,23449,31395]),(637661,[15061,37390,19652,32525,21559,17482,29669,35306,26751,18975,21253,22776,14696,30259,19614,25385,18810,16173,27266,25926,39417,22531,32204,26392,25832,14757]),(669446,[24866,20753,31502,35772,23723,33132,31069,23184,27231,19504,24437,16462,34460,23331,14837,21453,25161,19432,33447,25316,27347,41833,14835,19052,21489,35818]),(611819,[28590,16941,32816,3835,27992,17756,15360,36405,22156,28115,9718,28905,25111,30978,19255,30374,22926,27037,36191,27660,18977,25211,17017,19421,21693,21379]),(588990,[18387,27195,28249,26580,21688,2476,26273,25720,20884,33093,26180,28107,28385,9043,27087,14457,15868,30042,22225,17433,22646,32087,18916,32183,15167,18619]),(556857,[14399,20269,17538,18195,19563,22300,24636,15418,23921,32768,21137,28115,29464,16216,17114,30604,22861,5528,19730,18080,23457,18938,31589,10426,23331,31260]),(569589,[13877,16466,17202,21997,25994,14654,24744,26596,17633,25108,30098,28394,36372,15287,19537,8394,8093,30827,22136,20420,26077,21185,22287,34318,21626,20267]),(648830,[36152,33386,17570,16772,26513,28322,34407,28656,17860,14172,20732,26932,34283,24738,39284,27264,22742,16686,19798,23038,13520,21956,26464,34803,13502,29278]),(612267,[32097,22510,23891,21798,38231,24577,24736,26103,17507,12995,24959,30616,13463,21859,19854,15351,27212,31875,14398,13490,32193,24662,33950,10914,24250,28776])]
private def n4_1 : LNR := [(621428,[26504,20005,17128,20707,23095,25721,21623,23304,21572,23357,28625,26008,23126,21402,21540,26464,28658,22985,26671,24030,25970,22988,23903,30079,19157,26806]),(606377,[13836,31377,23143,29049,33395,25165,17758,19813,25254,14777,26275,15663,32810,27370,21185,38666,32112,27957,21119,8144,15978,23827,22139,24339,21858,13368]),(537936,[20876,14884,20121,15452,11379,31627,27723,23294,34482,11601,31189,20996,20934,12367,24510,24625,20435,20610,13307,29622,22565,23247,14412,14410,25242,8026]),(657419,[28740,14402,30397,31498,18311,23175,17346,36221,36052,32560,27082,12280,30520,30075,26615,20991,31184,26015,23655,20785,23175,5722,32431,26598,29953,21636]),(555919,[20151,31080,20297,33389,16298,33666,12045,24545,17368,27905,7918,23790,17403,26182,24750,13997,31293,22743,13469,21631,24657,20373,8028,24593,14545,23803]),(620313,[33221,25017,28345,29300,33733,23710,20067,25284,19819,10636,16971,28470,14786,6309,22395,20527,23460,33781,20561,20532,29963,27011,34459,12742,25138,34076]),(657175,[19428,32155,25678,28794,18895,24557,31829,30613,14409,21331,21676,25814,13512,30770,20322,30515,15512,17989,20438,31701,37947,25734,36609,35515,30543,14889]),(644313,[17324,30578,30288,16510,32642,28958,22760,12326,33065,22585,27831,18060,14799,28927,30934,6418,33064,20718,35471,36288,14385,26736,31412,27336,22682,22216]),(649501,[36352,29018,21886,21079,25466,20417,32022,28272,27409,15100,18843,32812,32588,29763,41847,29798,14495,11374,20086,24241,11953,23418,23122,28085,19680,30375]),(585112,[22881,18375,27216,26872,15515,6748,18777,20574,16444,29843,24474,33592,38066,21458,22864,10259,18352,25717,18028,19524,23277,34190,27364,29359,17512,17831]),(545861,[13101,21492,12656,17493,22295,15687,35142,18127,23797,33419,14015,26773,21706,21611,15477,26418,25683,16921,25192,16006,17685,18207,29960,7891,19369,29738]),(579000,[19010,24211,23607,23401,24437,7173,24151,25766,20857,32861,27333,25407,28179,11159,25321,9947,12305,27687,19936,17120,24296,34895,22346,34182,16224,17189]),(594180,[20718,32531,26424,26037,18434,18965,28583,23004,13193,20084,22444,15561,13511,23646,23441,30283,15983,12540,30892,21976,40340,19438,28181,28434,26284,13253])]
private def n4_2 : LNR := [(632433,[30804,24263,19012,28409,22839,23837,22578,21540,25066,28269,25200,24679,20476,20316,21809,25505,24339,27207,27295,24038,18527,24840,22353,28377,26651,24204]),(601630,[12548,26642,20860,27438,31432,24654,19074,19101,22666,13181,23442,12036,30938,30104,20927,36676,23695,37160,17980,16693,15500,24970,26430,25680,24502,17301]),(689560,[22559,17287,31038,37237,26244,29550,36843,23825,23773,23996,23917,24256,32391,33897,21724,21401,20208,30629,26383,33643,26877,36949,16293,13314,26324,29002]),(616970,[25063,20890,36297,27153,12474,25630,20477,31883,24761,26701,28116,14016,27491,25584,25822,16163,19929,22460,26299,14972,21842,6582,30434,24399,34723,26809]),(580866,[19200,31448,24279,25733,17946,29256,14817,20902,20584,28202,19780,27813,18936,26414,22759,20440,25205,27353,12706,29692,28595,13587,6644,24999,12550,31026]),(608275,[34126,21069,26760,25464,30196,23668,23980,24570,15078,13332,24327,29103,13648,15605,22569,22541,29237,32946,23517,14408,34172,20161,31386,11904,17026,27482]),(583444,[10755,23258,16821,19361,18228,24203,30810,22920,19946,34645,21365,33372,24793,18436,13923,27069,28520,12951,17728,22508,13544,23453,31990,12724,28582,31539]),(636342,[29143,24982,29401,5868,20262,26660,10034,27088,22068,29934,15720,32808,29433,29289,20573,28697,20245,28483,30939,24695,27121,36144,25570,17137,27381,16667]),(630641,[35046,25267,22611,19741,24159,22228,29745,34803,20303,13383,21610,27046,26258,30058,39743,31476,17451,11150,23240,24047,11679,24117,21184,28881,13468,31947]),(609749,[18342,25922,30816,23017,35782,24468,15689,11362,29004,20765,26987,26683,21703,22425,31145,11069,25795,13249,29395,35825,13544,21443,29456,23888,23309,18666]),(600127,[10577,17692,22599,20185,20597,21891,35345,19232,19827,36946,14509,29276,20093,16418,19829,31659,31482,16769,18202,21558,19002,22730,34882,21738,22662,34427]),(652855,[25578,11946,32732,36354,33407,27128,32180,20913,25782,28856,28806,14379,32098,29276,14723,23433,19062,18228,21461,28342,29058,35532,14820,18412,22423,27926])]
private def n4_3 : LNR := [(622856,[34174,25605,19573,26270,21705,22547,23856,20134,27347,26470,21872,22104,22174,24353,20733,24140,23369,28488,24756,27405,21442,22309,24519,23242,21585,22684]),(647194,[17449,37803,23754,27315,18936,13091,26372,29579,18233,21714,24680,19331,16451,29296,19300,29225,23461,16496,24641,36780,44840,22640,31516,26438,26290,21563]),(641536,[23725,13234,26847,36155,26830,24539,28654,20590,18933,22834,24797,17015,33345,29344,19443,20668,24968,19382,32359,28802,27737,36151,11569,15599,26634,31382]),(650238,[27653,21640,29291,21943,11434,26621,19860,33429,25371,24079,30258,16022,29967,27443,27357,14758,29288,24225,25969,18057,22262,12430,31611,30346,35280,33644]),(578066,[18872,31256,24551,26421,15811,34232,12941,22135,22942,28866,19218,28736,14169,30160,23277,16494,23946,22143,11769,18835,26076,21693,10303,28236,15279,29705]),(580018,[17567,20231,18541,27368,20481,5153,20369,24229,22684,25380,24289,25765,31125,15043,28114,11720,12010,29745,22573,20861,22887,33752,23365,35320,19352,22094]),(619123,[16741,25414,33599,19342,35425,23611,24828,13992,30253,27018,25087,23376,15263,27104,25268,11013,32808,16300,29822,30532,15944,21425,28023,29839,19507,17589]),(662827,[24554,17858,26334,10383,31252,26130,9470,37323,31873,34386,22725,33165,22427,26978,20270,33470,22940,27817,32564,22636,29709,31028,21611,21975,25643,18306]),(628979,[24392,22574,30722,6869,26062,28516,14508,31788,18426,30398,9864,28524,26167,21267,21183,31342,18455,29695,36024,28179,25030,27732,20062,22519,30479,18202]),(598816,[17309,27610,33276,20972,38716,26559,20636,13954,25662,22507,29571,19083,16815,16109,23657,17433,23897,16175,36478,32375,11150,17032,25477,26728,19340,20295]),(627055,[28529,18424,32834,19450,16876,22905,24080,29872,21995,29053,29517,13243,32946,29549,32112,14816,28939,27043,18968,18632,27418,3060,27286,21678,32141,25689])]
private def n4_4 : LNR := [(612230,[28159,26195,20542,28155,26129,23863,22564,20127,20970,25695,24222,28450,25852,20635,19972,23496,22002,19747,25783,23293,22592,18766,19312,24292,29790,21627]),(586658,[13567,27600,26015,24430,26460,17997,17904,13449,17570,14913,28768,15293,25351,27502,23445,39498,26875,34068,22503,13866,11676,25772,20633,25898,26619,18986]),(545861,[24458,7506,16786,14951,9939,25373,24510,20661,26743,8929,34161,24905,18360,22079,23144,24855,26200,15875,19455,24270,27163,25246,16604,21931,27038,14719]),(551136,[21963,10770,10160,17245,13372,21281,26789,20958,31986,12720,25092,22644,17195,22855,33586,22454,26271,17966,20958,23007,26530,28113,14360,17673,33256,11932]),(627472,[24394,21234,35229,28487,12986,26646,24068,33382,31560,28352,25025,12017,29194,22390,29109,17079,23554,21949,28203,10926,25049,7105,29665,26039,28736,25094]),(587861,[28389,21262,25126,24194,35564,26629,23496,30941,17333,9719,24438,31040,14279,17668,14018,13261,27789,28211,14216,14023,29158,20549,33721,12087,20379,30371]),(629952,[16682,28985,25168,29016,24045,17634,31794,32781,12019,24920,8257,17861,14622,20519,21717,31461,24126,19583,26955,35837,34646,25230,31900,34460,25961,13773]),(654595,[26820,25065,25790,0,33773,33301,12985,32363,25525,33298,22897,25534,25321,21199,21210,29451,22703,27491,28222,24391,29113,31778,20463,24693,28857,22352]),(663173,[35174,29180,16962,19548,28673,27607,35340,34447,22575,16218,23466,27574,30923,28233,39366,31003,24696,15701,18378,24988,13475,22387,22449,30834,14171,29805]),(584227,[18674,22923,22664,22732,22461,1978,23280,27323,21543,30233,30530,31361,33164,15187,24566,14215,19743,29716,19957,17345,23781,31804,19929,30484,12073,16561])]
private def n4_5 : LNR := [(616677,[30993,24415,17021,26332,25175,23746,26454,18121,23720,28043,21791,24305,23573,23912,20915,24698,20489,26332,27029,23946,22551,18705,23536,25426,24871,20578]),(599900,[15480,26237,24288,26126,27432,18849,17896,18643,24574,14261,24681,13144,26838,33238,20985,39463,29319,34054,20654,14560,13905,25414,22618,25047,23211,18983]),(539290,[25192,7294,21524,16963,11237,20841,30199,22095,33452,10522,24394,23547,16624,20948,21766,23019,24303,22595,17462,30404,21349,22890,15914,19500,23820,11436]),(649918,[22836,11233,29109,32441,31586,31101,31980,22101,13116,26366,29653,18497,31782,29165,23417,22791,19835,19558,26680,29443,27279,31904,11021,20497,24891,31636]),(588370,[20628,28473,24704,27218,17921,30471,10060,17064,24703,24183,16588,30305,17797,25157,21874,24011,27064,22667,13745,23894,28150,16936,7038,31859,20731,35129]),(597775,[31450,26112,22248,24378,39180,20514,23291,28396,21457,11174,20084,23561,11455,17593,23145,14273,19630,29565,16235,17309,27743,25377,28984,11894,30606,32121]),(664610,[17386,28047,34283,23491,33065,27356,20569,8668,33548,23673,29953,32793,22286,24645,34035,15327,30598,20537,32276,30194,24750,21859,33064,23634,20396,18177]),(651294,[26108,23276,31595,11302,27009,34255,12283,32558,26775,32330,16863,32520,25353,20318,26799,33143,14363,27713,31496,22859,27076,31814,20932,18404,27692,16458]),(603871,[9785,22181,19087,18669,13552,23227,35162,19772,25245,36625,17346,25830,21758,19984,19312,29864,25333,23499,21096,26222,14968,26735,36794,13803,21207,36815])]
private def n4_6 : LNR := [(616475,[31238,24452,16970,28746,23719,25713,23635,23083,25253,28195,22779,23987,25403,22774,19154,23288,22700,24740,25067,25056,18651,21361,23325,24358,24428,18400]),(590940,[11040,26014,20757,28152,29592,23687,14770,21578,16699,12460,23276,13509,32550,28718,23252,35353,28339,32603,16352,20578,14163,23641,24903,23846,26296,18812]),(653828,[18807,30137,22167,32449,23113,16269,27162,29632,19172,25387,19106,21833,16832,26833,21576,29883,28367,15783,27066,28146,42422,25448,33235,32449,25987,14567]),(646369,[27439,23145,34480,22479,11723,31294,24282,33520,24909,28560,34199,9866,25652,23564,27704,17141,27265,25102,23076,14511,22103,15181,31579,29413,29052,29130]),(567322,[22043,32607,30592,24488,18459,26644,15596,17037,17293,25745,17045,34528,15967,31208,15904,19407,27152,22824,13808,21563,26419,12679,6335,26554,17969,27456]),(581352,[15361,22198,22642,18372,17527,20787,29750,12187,27776,36950,19618,22770,23529,19705,16524,32134,21295,13550,16077,21573,18106,25017,33407,15376,25406,33715]),(611263,[18176,21055,29868,21046,36482,24747,18738,8089,30144,26210,25408,18846,18430,27162,33689,10886,23472,20657,28116,38057,19183,19130,31388,24049,19754,18481]),(608125,[18398,32760,27625,15851,34670,25591,23241,14097,31479,18140,26323,17606,16818,21443,25615,8499,29913,17960,33131,33708,13993,25304,27283,26196,22174,20307])]
private def n4_7 : LNR := [(619765,[30182,27378,16363,25169,23044,21761,23302,22250,22965,27391,26987,23543,21112,26104,18087,23093,23666,27069,26301,26683,18925,23685,22617,22447,26134,23507]),(605332,[28667,17874,21216,27334,38894,24037,24436,28409,22638,15736,22312,28563,8535,13384,24269,20654,25497,30708,21057,8406,27557,23037,28914,16533,26728,29937]),(635854,[21284,16160,28948,30791,32015,31243,36414,23338,18856,22726,26091,18011,32799,28980,14638,18042,16888,18654,27789,22083,27638,34924,10401,19953,27932,29256]),(629497,[24289,22618,31312,23193,12683,24399,21606,29780,26188,23074,27496,15340,29285,26748,26501,11987,27341,22342,34679,14232,24549,7057,30347,26181,37310,28960]),(603323,[22633,19954,24562,22543,20733,4361,23642,18615,21902,29289,28143,29053,33790,11463,24175,18914,20731,32604,21419,20943,27877,30661,19663,38915,14701,22037]),(594477,[16218,25048,20486,19878,16326,19504,32081,13671,27170,33799,13507,23507,26153,17944,23365,32345,24482,20354,16674,27596,22806,20598,35561,9286,20904,35214]),(649390,[24221,21490,30019,9046,26640,30078,12354,35403,23259,33802,20281,28859,21810,18487,29847,33922,13739,30288,32225,29062,24292,30384,18927,21159,27115,22681])]
private def n4_8 : LNR := [(610486,[29273,29046,21629,25538,24754,25664,28389,21165,24988,25865,21889,21822,22712,22313,17503,24167,17789,25758,24622,23491,19447,22410,21453,24750,25287,18762]),(534370,[26486,11834,25165,19454,9270,24207,23778,18568,25702,12606,30261,21634,20373,17851,25885,25291,23204,15752,16170,29017,26053,22974,18544,15481,22852,5958]),(573486,[25302,10457,19606,12380,14733,22730,29934,18501,32766,10729,25487,24693,20917,10343,24841,27173,32858,23720,18629,31717,25780,22365,12573,27981,31310,15961]),(567567,[18098,32887,19343,26928,17174,31481,13954,20603,18295,25516,20938,31056,16786,29625,22616,15967,22785,26854,17365,25344,31627,10951,6933,20368,13246,30827]),(594131,[34606,23005,23049,24564,36924,25959,19193,29453,20841,13392,25039,25376,15569,15899,15540,14900,27067,26499,13372,14451,31045,25974,34416,9653,21222,27123]),(656171,[38127,31048,22126,24423,25060,21557,26085,24884,26054,14061,21223,30061,33426,25775,44017,34808,17893,12927,18160,23658,16749,24092,26802,26356,15590,31209])]
private def n4_9 : LNR := [(616110,[29985,23544,19979,25824,26137,24458,23686,22567,26936,28180,24907,20563,22300,24242,19436,25131,17890,28813,23139,27996,22076,19428,23932,22842,20021,22098]),(605230,[15936,31225,25045,30677,31890,23788,19148,17237,23290,13672,23393,15773,36437,23588,21546,38914,26752,30502,18047,10769,14824,24254,24893,23293,27965,12372]),(665979,[22654,14897,26401,32150,26558,29534,33828,20483,21472,20997,19315,14552,31560,27665,22975,18593,24139,26814,31537,33140,31149,38879,13837,19700,26639,36511]),(626369,[26798,25446,27287,21394,9960,19912,17945,34792,20311,26871,30530,11098,29329,26081,28134,15096,29727,29581,30773,22738,16352,13980,25613,18523,34059,34039]),(608266,[14579,22543,22991,20402,36036,27556,22011,11729,25659,24934,29903,25400,11027,29756,37976,11066,28071,20332,37879,24981,16950,18551,26286,25217,17861,18570])]
private def n4_10 : LNR := [(609103,[28532,24253,14874,20490,24595,27750,25349,20832,19679,28621,24051,19295,23631,26404,24707,20592,26625,25112,23583,21873,24126,24168,23842,24119,21877,20123]),(650287,[20836,40190,24397,25525,20538,12420,31878,31222,22378,24794,30702,16193,15760,30902,18993,30568,19642,18362,21242,36932,37636,22336,30574,24958,24787,16522]),(702397,[22075,19325,30267,36568,23734,37465,40101,27581,25629,22890,33488,24529,30677,31098,17928,21065,21978,29532,29438,28576,28518,36147,15772,15282,22401,30333]),(579029,[13301,19965,12124,21392,17667,19384,31134,17794,30029,33393,17670,24637,23545,16954,17768,29202,20654,20187,24576,24712,18803,17758,32177,14512,19063,40628])]
private def n4_11 : LNR := [(627425,[29347,24843,16127,30524,22218,27795,20349,24273,26191,24731,23561,24380,25340,20059,21327,26038,22610,22232,28087,23864,23100,24002,27048,25137,21812,22430]),(592239,[9845,25671,21676,30814,25679,17575,11516,22384,21281,11215,24615,18019,24255,31042,24973,38132,27740,28502,22060,14601,10842,31711,22019,24273,27924,23875]),(575564,[17533,30106,27908,26162,17481,34584,15429,20551,26639,22844,8224,27329,18907,32302,15844,17180,20477,25923,14196,19913,25763,19850,14665,32485,15867,27402])]
private def n4_12 : LNR := [(613246,[29934,21869,21208,25418,19757,22371,21443,19846,24845,25955,27682,27289,20361,28808,18513,25962,19705,22428,26328,21502,22129,21901,26534,26251,21472,23735]),(602118,[31916,16062,36872,18807,14125,15159,23662,31916,22478,24928,17231,10676,30201,28631,23007,15947,29590,26511,27708,23178,18060,9609,24781,23150,33094,24819])]
private def n4_13 : LNR := [(617217,[28980,24088,17561,25429,20475,27802,18273,22988,18215,25850,26665,24027,26585,24067,19081,23217,27801,22420,26713,25093,22384,24854,26387,24471,21618,22173])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 268435456 23576 14451522176 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 268435456 23576 14451522176 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 268435456 23576 14451522176 cN4 5 9 = true := by decide
private def leafMasks : List Nat := [1159007,1162989,1158623,1159071,1161182]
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
private def l1Pts : List (List Nat) := [aP0,aP1,aP2]
private def l1P1000 : List Nat := [165,165,165]
private def checkOneShiftWit (G : Grid5) (p1000 : List Nat) (k : Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  match ws.find? (fun e => e.1 == k) with
  | none => false
  | some (_, lidTp, pack) =>
    let lid := lidTp / 2
    let a := pack % 5; let m := pack / 5
    let b := m % 5; let m := m / 5
    let c := m % 5; let m := m / 5
    let d := m % 5; let m := m / 5
    let tx := m % 5; let ty := m / 5
    let hs := halfShifts2.getD k (0, 0)
    detNat a b c d != 0 && lid < 3 &&
    getDNat p1000 k <= getDNat l1P1000 lid &&
    gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l1Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  let ssq := gridSumSq G
  if 1399 <= ssq && ssq <= 1406 then
    let scb := gridSumCube G
    if 0 <= scb && scb <= 10958 then
      if gridClassifyH2 G == 4 && gridNoTwoEmpty G && gridFullDiff G then
      let vw := gridVw2 G
      if 0 <= vw && vw <= 140475 then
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
  else some ws
private def checkLeafABC (a b cLo cLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun c =>
    runRange (fun d =>
      runRange (fun e =>
        runRange (fun f =>
          let G := gridSet (gridSet (gridSet (gridSet (gridSet (gridSet baseH4 a) b) c) d) e) f
          stepGridLeaf G
        ) (e + 1) (24 - e)
      ) (d + 1) (24 - d)
    ) (c + 1) (24 - c)
  ) cLo cLen ws).isSome
private def checkLeafAB (a bLo bLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun b =>
    runRange (fun c =>
      runRange (fun d =>
        runRange (fun e =>
          runRange (fun f =>
            let G := gridSet (gridSet (gridSet (gridSet (gridSet (gridSet baseH4 a) b) c) d) e) f
            stepGridLeaf G
          ) (e + 1) (24 - e)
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
            runRange (fun f =>
              let G := gridSet (gridSet (gridSet (gridSet (gridSet (gridSet baseH4 a) b) c) d) e) f
              stepGridLeaf G
            ) (e + 1) (24 - e)
          ) (d + 1) (24 - d)
        ) (c + 1) (24 - c)
      ) (b + 1) (24 - b)
    ) (a + 1) (24 - a)
  ) aLo aLen ws).isSome
private def lw_0 : List Nat := [113632,41089,209632,81569]
private def lw_1 : List Nat := [207234,217635,406435,170148,18434,252452]
private def lw_2 : List Nat := [20961,312032,1537,11232]
private def lw_3 : List Nat := [247044,97796]
private def lw_4 : List Nat := []
private def lw_5 : List Nat := [405634,104835,19235,90916,316034,335524]
private def lw_6 : List Nat := [307235,316835,104034,411684,117634,414756]
private def lw_7 : List Nat := []
private def lw_8 : List Nat := []
private def lw_9 : List Nat := [21505,308832,14432,993]
private def lw_10 : List Nat := []
private def lw_11 : List Nat := []
private def lw_12 : List Nat := [167972,177028]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [211264,81793,211267,12064,12066,211266,12067]
private def lw_15 : List Nat := [62369]
private def lw_16 : List Nat := [415232,61057,61441,408032]
private def lw_17 : List Nat := [419234,5635,118435,93988,306434,328612]
private def lw_18 : List Nat := [418564,326276]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := [216834,4834,204035,416035,249380,173220]
private def lw_21 : List Nat := []
private def lw_22 : List Nat := []
private def lw_23 : List Nat := []
private def lw_24 : List Nat := []
private def lw_25 : List Nat := [313667,42241,313664,1761,409667,313666,409666]
private def lw_26 : List Nat := [409664]
private def lw_27 : List Nat := [212832,81025,41473,110432]
private def lw_28 : List Nat := [405508,339492]
private def lw_29 : List Nat := []
private def lw_30 : List Nat := []
private def lw_31 : List Nat := []
private def lw_32 : List Nat := [115264,108066,115266,108064,115267,21889,22273,108067]
private def lw_33 : List Nat := []
private def lw_34 : List Nat := [84740,256260]
private def lw_35 : List Nat := []
private def lw_36 : List Nat := [41857,310467,310466,412866,412867,2305,310464]
private def lw_37 : List Nat := [412864]
private def lw_38 : List Nat := [82337,214464,8867,8866,214466,8864,214467]
private def lw_39 : List Nat := [61825]
private def lw_40 : List Nat := []
private def lw_41 : List Nat := []
private theorem ok_leaf_0 : checkLeafABC 10 11 12 1 lw_0 = true := by decide
private theorem ok_leaf_1 : checkLeafABC 10 11 13 1 lw_1 = true := by decide
private theorem ok_leaf_2 : checkLeafABC 10 11 14 1 lw_2 = true := by decide
private theorem ok_leaf_3 : checkLeafABC 10 11 15 4 lw_3 = true := by decide
private theorem ok_leaf_4 : checkLeafABC 10 11 19 6 lw_4 = true := by decide
private theorem ok_leaf_5 : checkLeafABC 10 12 13 1 lw_5 = true := by decide
private theorem ok_leaf_6 : checkLeafABC 10 12 14 1 lw_6 = true := by decide
private theorem ok_leaf_7 : checkLeafABC 10 12 15 4 lw_7 = true := by decide
private theorem ok_leaf_8 : checkLeafABC 10 12 19 6 lw_8 = true := by decide
private theorem ok_leaf_9 : checkLeafABC 10 13 14 1 lw_9 = true := by decide
private theorem ok_leaf_10 : checkLeafABC 10 13 15 4 lw_10 = true := by decide
private theorem ok_leaf_11 : checkLeafABC 10 13 19 6 lw_11 = true := by decide
private theorem ok_leaf_12 : checkLeafABC 10 14 15 4 lw_12 = true := by decide
private theorem ok_leaf_13 : checkLeafABC 10 14 19 6 lw_13 = true := by decide
private theorem ok_leaf_14 : checkLeafAB 10 15 2 lw_14 = true := by decide
private theorem ok_leaf_15 : checkLeafAB 10 17 8 lw_15 = true := by decide
private theorem ok_leaf_16 : checkLeafABC 11 12 13 1 lw_16 = true := by decide
private theorem ok_leaf_17 : checkLeafABC 11 12 14 1 lw_17 = true := by decide
private theorem ok_leaf_18 : checkLeafABC 11 12 15 4 lw_18 = true := by decide
private theorem ok_leaf_19 : checkLeafABC 11 12 19 6 lw_19 = true := by decide
private theorem ok_leaf_20 : checkLeafABC 11 13 14 1 lw_20 = true := by decide
private theorem ok_leaf_21 : checkLeafABC 11 13 15 4 lw_21 = true := by decide
private theorem ok_leaf_22 : checkLeafABC 11 13 19 6 lw_22 = true := by decide
private theorem ok_leaf_23 : checkLeafABC 11 14 15 4 lw_23 = true := by decide
private theorem ok_leaf_24 : checkLeafABC 11 14 19 6 lw_24 = true := by decide
private theorem ok_leaf_25 : checkLeafAB 11 15 2 lw_25 = true := by decide
private theorem ok_leaf_26 : checkLeafAB 11 17 8 lw_26 = true := by decide
private theorem ok_leaf_27 : checkLeafABC 12 13 14 1 lw_27 = true := by decide
private theorem ok_leaf_28 : checkLeafABC 12 13 15 4 lw_28 = true := by decide
private theorem ok_leaf_29 : checkLeafABC 12 13 19 6 lw_29 = true := by decide
private theorem ok_leaf_30 : checkLeafABC 12 14 15 4 lw_30 = true := by decide
private theorem ok_leaf_31 : checkLeafABC 12 14 19 6 lw_31 = true := by decide
private theorem ok_leaf_32 : checkLeafAB 12 15 2 lw_32 = true := by decide
private theorem ok_leaf_33 : checkLeafAB 12 17 8 lw_33 = true := by decide
private theorem ok_leaf_34 : checkLeafABC 13 14 15 4 lw_34 = true := by decide
private theorem ok_leaf_35 : checkLeafABC 13 14 19 6 lw_35 = true := by decide
private theorem ok_leaf_36 : checkLeafAB 13 15 2 lw_36 = true := by decide
private theorem ok_leaf_37 : checkLeafAB 13 17 8 lw_37 = true := by decide
private theorem ok_leaf_38 : checkLeafAB 14 15 2 lw_38 = true := by decide
private theorem ok_leaf_39 : checkLeafAB 14 17 8 lw_39 = true := by decide
private theorem ok_leaf_40 : checkLeafA 15 2 lw_40 = true := by decide
private theorem ok_leaf_41 : checkLeafA 17 8 lw_41 = true := by decide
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
private lemma l1_bound_of_idx (lid : Nat) (hlid : lid < 3)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l1Pts.getD lid [])) -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((getDNat l1P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero] at hg ⊢
    have hlt : ∀ p ∈ aP0, p < 25 := by decide
    have hlen : (pairsList aP0.length).length <= 45 := by decide
    have hrat : ((165 : ℝ) / 1000) <= ((33 : ℝ) / (200 : ℝ)) := by norm_num
    have hb := spHerm_of_slices3 aP0 33 200 16 8 aH0 aG0 hlen ok1_0_0 ok1_0_1 ok1_0_2 g
      (fun x hx => hg x (by rwa [setOfGrid_gridOfPts aP0 hlt]))
    have hA2 : 0 <= Aval g ^ 2 := sq_nonneg _
    push_cast at hb ⊢; nlinarith
  | 1 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    have hlt : ∀ p ∈ aP1, p < 25 := by decide
    have hlen : (pairsList aP1.length).length <= 45 := by decide
    have hrat : ((165 : ℝ) / 1000) <= ((33 : ℝ) / (200 : ℝ)) := by norm_num
    have hb := spHerm_of_slices3 aP1 33 200 32 8 aH1 aG1 hlen ok1_1_0 ok1_1_1 ok1_1_2 g
      (fun x hx => hg x (by rwa [setOfGrid_gridOfPts aP1 hlt]))
    have hA2 : 0 <= Aval g ^ 2 := sq_nonneg _
    push_cast at hb ⊢; nlinarith
  | 2 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    have hlt : ∀ p ∈ aP2, p < 25 := by decide
    have hlen : (pairsList aP2.length).length <= 45 := by decide
    have hrat : ((165 : ℝ) / 1000) <= ((33 : ℝ) / (200 : ℝ)) := by norm_num
    have hb := spHerm_of_slices3 aP2 33 200 16 32 aH2 aG2 hlen ok1_2_0 ok1_2_1 ok1_2_2 g
      (fun x hx => hg x (by rwa [setOfGrid_gridOfPts aP2 hlt]))
    have hA2 : 0 <= Aval g ^ 2 := sq_nonneg _
    push_cast at hb ⊢; nlinarith
  | _ + 3 => omega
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
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨⟨hdet_nat, hlid⟩, hple⟩, hsub_g⟩
    have hdet := detNat_ne_zero _ _ _ _ hdet_nat
    rcases halfShifts2_spec ⟨k, hk⟩ with ⟨hdx, hdy, hu⟩
    rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
    have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
    have hsupp : ∀ x : F2, x ∉ shiftSet S (f2OfNat (getDNat halfShiftsNat k)) →
        gShift ψ (f2OfNat (getDNat halfShiftsNat k)) x = 0 := by
      intro x hx; unfold gShift
      simp only [shiftSet, S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
      by_cases hx0 : ψ x = 0
      . simp [hx0]
      . have hx1 : ψ (x + f2OfNat (getDNat halfShiftsNat k)) = 0 := by by_contra hne; exact hx hx0 hne
        simp [hx1]
    have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
      (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
      (setOfGrid (gridOfPts (l1Pts.getD (lidTp / 2) []))) hsub ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000)
      (l1_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
    rw [Aval_gShift] at hb
    have hleR : ((getDNat p1000 k : ℝ) / 1000) <= ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000) :=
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 8192 10316 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 1 =>
    have hlt : ∀ p ∈ cP1, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 1) = gridOfPts cP1 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP1 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP1 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 9294 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cB2 cA2 cSh2 cWK2 cBK2 cU2 4096 4890 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cB3 cA3 cSh3 cWK3 cBK3 cU3 16384 18217 40 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 23576 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
private lemma gridHasPar4_false_of_forall (S : Finset F2)
    (h : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card = 1 →
      (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card = 0) :
    gridHasPar4 (gridOfSet S) = false := by
  cases h1 : gridHasPar4 (gridOfSet S) with
  | false => rfl
  | true =>
    rcases (gridHasPar4_iff S).mp h1 with ⟨d, hd, h5, h4⟩
    have := h d (by simpa [dirListF2] using hd) h5; omega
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
private lemma all25_sum (f : F2 -> Nat) :
    (all25.map fun p => f (pair (p.1 : ZMod 5) (p.2 : ZMod 5))).sum = ∑ x : F2, f x := by
  rw [Fintype.sum_equiv f2Equiv f (fun p => f (pair p.1 p.2)) (fun x => by simp [f2Equiv, pair_eta]),
    Fintype.sum_prod_type]
  simp only [all25, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sum_zmod5_eq]
  have h0 : ((0 : Nat) : ZMod 5) = 0 := rfl; have h1 : ((1 : Nat) : ZMod 5) = 1 := rfl
  have h2 : ((2 : Nat) : ZMod 5) = 2 := rfl; have h3 : ((3 : Nat) : ZMod 5) = 3 := rfl
  have h4 : ((4 : Nat) : ZMod 5) = 4 := rfl
  simp only [h0, h1, h2, h3, h4]; ring
private lemma nz24_sum (f : F2 -> Nat) :
    (nz24.map fun p => f (pair (p.1 : ZMod 5) (p.2 : ZMod 5))).sum = ∑ u ∈ Finset.univ.erase (0 : F2), f u := by
  have h := all25_sum f
  have h0 : ∑ x : F2, f x = f 0 + ∑ u ∈ Finset.univ.erase (0 : F2), f u :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
  have h00 : pair ((0 : Nat) : ZMod 5) ((0 : Nat) : ZMod 5) = (0 : F2) := by
    funext i; fin_cases i <;> rfl
  have hcons : all25 = (0, 0) :: nz24 := rfl
  rw [hcons, List.map_cons, List.sum_cons, h00, h0] at h
  exact Nat.add_left_cancel h
private lemma gridVw2_ofSet (ψ : F2 -> ℂ) :
    gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) =
      ∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0),
        (∑ u ∈ Finset.univ.erase (0 : F2),
          if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0) ^ 2 := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hmod5 : ∀ n : Nat, ((n % 5 : Nat) : ZMod 5) = (n : ZMod 5) := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n 5]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, zero_mul, add_zero]
  have hpair_add : ∀ a b c d : Nat,
      pair (((a + c) % 5 : Nat) : ZMod 5) (((b + d) % 5 : Nat) : ZMod 5) =
        pair (a : ZMod 5) (b : ZMod 5) + pair (c : ZMod 5) (d : ZMod 5) := fun a b c d => by
    funext i; fin_cases i
    . change (((a + c) % 5 : Nat) : ZMod 5) = (a : ZMod 5) + (c : ZMod 5)
      rw [hmod5, Nat.cast_add]
    . change (((b + d) % 5 : Nat) : ZMod 5) = (b : ZMod 5) + (d : ZMod 5)
      rw [hmod5, Nat.cast_add]
  have hall25_lt : ∀ p ∈ all25, p.1 < 5 /\ p.2 < 5 := by decide
  have hnz24_lt : ∀ p ∈ nz24, p.1 < 5 /\ p.2 < 5 := by decide
  have hsh_eq : ∀ u : F2, (shiftSet S u).card = (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card := fun u => by
    congr 1; ext y; simp [S, shiftSet]
  have hinner_gen : ∀ (x : Nat × Nat) (l : List (Nat × Nat)), (∀ u ∈ l, u.1 < 5 /\ u.2 < 5) →
      ((l.map fun u => (u, gridPop (gridShiftAnd (gridOfSet S) u.1 u.2))).map fun e =>
        if gridGet (gridOfSet S) ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0) =
      l.map fun u =>
        if ψ (pair (x.1 : ZMod 5) (x.2 : ZMod 5) + pair (u.1 : ZMod 5) (u.2 : ZMod 5)) ≠ 0 then
          (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + pair (u.1 : ZMod 5) (u.2 : ZMod 5)) ≠ 0).card else 0 := by
    intro x l hl
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    rcases hl u hu with ⟨hu1, hu2⟩
    dsimp only [Function.comp]
    rw [gridGet_gridOfSet S _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hpair_add, gridShiftAnd_ofSet S u.1 u.2 hu1 hu2, gridPop_ofSet, hsh_eq]
    simp [S]
  have houter_gen : ∀ (l : List (Nat × Nat)), (∀ x ∈ l, x.1 < 5 /\ x.2 < 5) →
      (l.map fun x =>
        if gridGet (gridOfSet S) x.1 x.2 then
          (((nz24.map fun u => (u, gridPop (gridShiftAnd (gridOfSet S) u.1 u.2))).map fun e =>
            if gridGet (gridOfSet S) ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum) ^ 2
        else 0) =
      l.map fun x =>
        if pair (x.1 : ZMod 5) (x.2 : ZMod 5) ∈ S then
          (∑ u ∈ Finset.univ.erase (0 : F2),
            if ψ (pair (x.1 : ZMod 5) (x.2 : ZMod 5) + u) ≠ 0 then
              (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0) ^ 2
        else 0 := by
    intro l hl
    refine List.map_congr_left fun x hx => ?_
    rcases hl x hx with ⟨hx1, hx2⟩
    rw [gridGet_gridOfSet S x.1 x.2 hx1 hx2]
    by_cases hmem : pair (x.1 : ZMod 5) (x.2 : ZMod 5) ∈ S
    . simp only [hmem, decide_true, ↓reduceIte]
      refine congrArg (· ^ 2) ?_
      rw [hinner_gen x nz24 hnz24_lt]
      exact nz24_sum fun u => if ψ (pair (x.1 : ZMod 5) (x.2 : ZMod 5) + u) ≠ 0 then
        (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0
    . simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold gridVw2; dsimp only
  rw [houter_gen all25 hall25_lt]
  rw [all25_sum fun x => if x ∈ S then (∑ u ∈ Finset.univ.erase (0 : F2),
    if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0) ^ 2 else 0]
  rw [← Finset.sum_filter]
  congr 1; ext x; simp [S]
private lemma gridVw2_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridVw2 (gridOfSet (affImage a b c d tx ty S)) = gridVw2 (gridOfSet S) := by
  let χ : F2 -> ℂ := fun x => if x ∈ S then 1 else 0
  let χ' : F2 -> ℂ := fun x => if x ∈ affImage a b c d tx ty S then 1 else 0
  have hS : (Finset.univ.filter fun x : F2 => χ x ≠ 0) = S := by ext x; simp [χ]
  have hS' : (Finset.univ.filter fun x : F2 => χ' x ≠ 0) = affImage a b c d tx ty S := by ext x; simp [χ']
  rw [← hS', gridVw2_ofSet, ← hS, gridVw2_ofSet, hS', hS]
  have hlin_inj : Function.Injective (fun u : F2 => affMap a b c d 0 0 u) := (affEquiv a b c d 0 0 hdet).injective
  have hlin_zero : affMap a b c d 0 0 0 = 0 := by funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply]
  have hlin_add : ∀ x u : F2, affMap a b c d tx ty (x + u) = affMap a b c d tx ty x + affMap a b c d 0 0 u := fun x u => by
    funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply] <;> ring
  have hmem_aff : ∀ z : F2, χ' z ≠ 0 ↔ z ∈ affImage a b c d tx ty S := fun z => by simp [χ']
  have hmem_S : ∀ z : F2, χ z ≠ 0 ↔ z ∈ S := fun z => by simp [χ]
  refine Finset.sum_bij (fun y _ => (affEquiv a b c d tx ty hdet).symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
    (fun x hx => ⟨affMap a b c d tx ty x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, (affEquiv a b c d tx ty hdet).symm_apply_apply x⟩)
    (fun y hy => ?_)
  . rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    change (affEquiv a b c d tx ty hdet).symm (affEquiv a b c d tx ty hdet x) ∈ S
    rwa [(affEquiv a b c d tx ty hdet).symm_apply_apply]
  . refine congrArg (· ^ 2) ?_
    let x0 := (affEquiv a b c d tx ty hdet).symm y
    have hyx0 : affMap a b c d tx ty x0 = y := (affEquiv a b c d tx ty hdet).apply_symm_apply y
    refine Finset.sum_bij (fun u _ => (affEquiv a b c d 0 0 hdet).symm u) (fun u hu => ?_)
      (fun u1 _ u2 _ h => (affEquiv a b c d 0 0 hdet).symm.injective h)
      (fun v hv => ⟨affMap a b c d 0 0 v, ?_, (affEquiv a b c d 0 0 hdet).symm_apply_apply v⟩)
      (fun u _ => ?_)
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
      have := congrArg (affEquiv a b c d 0 0 hdet) h0
      rw [(affEquiv a b c d 0 0 hdet).apply_symm_apply] at this; exact this.trans hlin_zero
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hv).1 (hlin_inj (h0.trans hlin_zero.symm)), Finset.mem_univ _⟩
    . let v := (affEquiv a b c d 0 0 hdet).symm u
      have huv : affMap a b c d 0 0 v = u := (affEquiv a b c d 0 0 hdet).apply_symm_apply u
      have hiff : χ' (y + u) ≠ 0 ↔ χ (x0 + v) ≠ 0 := by
        rw [hmem_aff, hmem_S, ← hyx0, ← huv, ← hlin_add]
        simp only [affImage, Finset.mem_image]
        exact ⟨fun ⟨z, hz, heq⟩ => by rwa [← (affEquiv a b c d tx ty hdet).injective heq], fun h => ⟨x0 + v, h, rfl⟩⟩
      by_cases hc : χ (x0 + v) ≠ 0
      . rw [if_pos (hiff.mpr hc), if_pos hc]
        refine Finset.card_bij (fun z _ => (affEquiv a b c d tx ty hdet).symm z) (fun z hz => ?_)
          (fun z1 _ z2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
          (fun z hz => ⟨affMap a b c d tx ty z, ?_, (affEquiv a b c d tx ty hdet).symm_apply_apply z⟩)
        . simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_aff, hmem_S, affImage, Finset.mem_image] at hz ⊢
          rcases hz with ⟨⟨x1, hx1, he1⟩, ⟨x2, hx2, he2⟩⟩
          have hs1 : (affEquiv a b c d tx ty hdet).symm z = x1 := by rw [← he1]; exact (affEquiv a b c d tx ty hdet).symm_apply_apply x1
          rw [hs1]; refine ⟨hx1, ?_⟩
          have heq : affMap a b c d tx ty (x1 + v) = affMap a b c d tx ty x2 := by rw [hlin_add, he1, huv, he2]
          rwa [(affEquiv a b c d tx ty hdet).injective heq]
        . simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_aff, hmem_S, affImage, Finset.mem_image] at hz ⊢
          exact ⟨⟨z, hz.1, rfl⟩, ⟨z + v, hz.2, by rw [hlin_add, huv]⟩⟩
      . rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
private lemma purity_of_affImage_14_h2 (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1399 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1406)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 10958)
    (hvlo : 0 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hvhi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 140475)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4 →
      1399 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1406 →
      0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10958 →
      0 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 140475 →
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
  have hφ_cls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4 := by
    rw [hφ_supp, gridClassifyH2_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1399 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1406 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10958 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  have hφ_vlo : 0 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridVw2_affImage a b c d tx ty hdet]; exact hvlo
  have hφ_vhi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 140475 := by
    rw [hφ_supp, gridVw2_affImage a b c d tx ty hdet]; exact hvhi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi hφ_vlo hφ_vhi
private lemma orbPop_eq_14 : ∀ oid : Fin 5, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1399 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1406)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 10958)
    (hvlo : 0 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hvhi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 140475)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1399 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1406) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (0 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 10958) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hclo, hchi⟩
  have hc3 : ((gridClassifyH2 (gridOfSet S) == 4) && gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hcls, gridNoTwoEmpty_ofSet S hNo2⟩, gridFullDiff_ofSet ψ hDiff⟩
  have hc4 : (0 <= gridVw2 (gridOfSet S) && gridVw2 (gridOfSet S) <= 140475) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hvlo, hvhi⟩
  unfold stepGridLeaf at hstep; dsimp only at hstep; rw [if_pos hc1, if_pos hc2, if_pos hc3, if_pos hc4] at hstep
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
      (txN : ZMod 5) (tyN : ZMod 5) hdet h14 hDiff hNo2 hcls hlo hhi hclo hchi hvlo hvhi ?_
    intro φ hφ hSφ _ _ _ _ _ _ _ _ _ _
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
private lemma sum_lineCount_dir (S : Finset F2) (d : ZMod 5 × ZMod 5) :
    ∑ r : ZMod 5, lineCount S d.1 d.2 r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  . congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨d.1 * x 0 + d.2 * x 1, hx, rfl⟩⟩
  . intro r1 _ r2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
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
private lemma exists_two_missing_of_lineCount3 (S : Finset F2) (i : ZMod 5) (hi3 : lineCount S 1 0 i = 3) :
    ∃ y1 y2 : ZMod 5, y1 ≠ y2 /\ ∀ y : ZMod 5, pair i y ∈ S ↔ y ≠ y1 /\ y ≠ y2 := by
  let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S
  have hY3 : Y.card = 3 := by
    rw [lineCount_row] at hi3; unfold rowPop rowOfSet at hi3
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]; exact hi3
  have hcomp : (Finset.univ \ Y).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY3]
    have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
    omega
  rcases Finset.card_eq_two.mp hcomp with ⟨y1, y2, hy12, hm⟩
  refine ⟨y1, y2, hy12, fun y => ?_⟩
  have hy_in : y ∈ Finset.univ \ Y ↔ y = y1 \/ y = y2 := by rw [hm, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
  constructor
  . intro h; constructor
    . intro h1; exact (hy_in.mpr (Or.inl h1)) h
    . intro h2; exact (hy_in.mpr (Or.inr h2)) h
  . rintro ⟨h1, h2⟩; by_contra hnot; rcases hy_in.mp hnot with e | e; exact h1 e; exact h2 e
private def setBaseH4 : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 \/ (x 0 = 1 /\ x 1 ≠ 3 /\ x 1 ≠ 4)
private lemma gridOfSet_setBaseH4 : gridOfSet setBaseH4 = baseH4 := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseH4 ↔ a = 0 \/ (a = 1 /\ b ≠ 3 /\ b ≠ 4) := fun a b => by
    simp [setBaseH4, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet baseH4 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseH4 : setBaseH4.card = 8 := by decide
private lemma disp_H4 (φ : F2 -> ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hDf : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4)
    (hssq_lo : 1399 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1406)
    (hscb_lo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10958)
    (hvw_lo : 0 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hvw_hi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 140475)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseH4)) :
    (49 / 625 : ℝ) <= purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  have hBsub : ∀ x ∈ setBaseH4, x 0 = 0 \/ x 0 = 1 := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with h0 | ⟨h1, _⟩; exact Or.inl h0; exact Or.inr h1
  rcases gridOfSet_eq_base_plus_rest Sf setBaseH4 hBsub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseH4, h14f] at hlen
  have hlen6 : rest.length = 6 := by omega
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen6
  . omega
  . omega
  . omega
  . omega
  . omega
  . omega
  . simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    have ha := hbd a (by simp); have hb := hbd b (by simp); have hc := hbd c (by simp)
    have hd' := hbd d (by simp); have he := hbd e (by simp); have hf := hbd f (by simp)
    simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseH4] at hgrid
    have hrunABC : ∀ aa bb cLo cLen ws, checkLeafABC aa bb cLo cLen ws = true -> a = aa -> b = bb -> cLo <= c -> c < cLo + cLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bb cLo cLen ws hchk hae hbe hc1 hc2; subst hae hbe
      unfold checkLeafABC at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ cLo cLen ws ws' hsome c hc1 hc2 with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rcases runRange_elim _ (e + 1) (24 - e) we1 we2 he_ok f (by omega) (by omega) with ⟨wf1, wf2, hf_ok⟩
      dsimp only at hf_ok; rw [← hgrid] at hf_ok; exact ⟨wf1, wf2, hf_ok⟩
    have hrunAB : ∀ aa bLo bLen ws, checkLeafAB aa bLo bLen ws = true -> a = aa -> bLo <= b -> b < bLo + bLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bLo bLen ws hchk hae hb1 hb2; subst hae
      unfold checkLeafAB at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ bLo bLen ws ws' hsome b hb1 hb2 with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rcases runRange_elim _ (e + 1) (24 - e) we1 we2 he_ok f (by omega) (by omega) with ⟨wf1, wf2, hf_ok⟩
      dsimp only at hf_ok; rw [← hgrid] at hf_ok; exact ⟨wf1, wf2, hf_ok⟩
    have hrunA : ∀ aLo aLen ws, checkLeafA aLo aLen ws = true -> aLo <= a -> a < aLo + aLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aLo aLen ws hchk ha1 ha2
      unfold checkLeafA at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
      rcases runRange_elim _ (a + 1) (24 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rcases runRange_elim _ (e + 1) (24 - e) we1 we2 he_ok f (by omega) (by omega) with ⟨wf1, wf2, hf_ok⟩
      dsimp only at hf_ok; rw [← hgrid] at hf_ok; exact ⟨wf1, wf2, hf_ok⟩
    have hex : ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      if ha_10 : a = 10 then
        if hb_11 : b = 11 then
          if hc_0 : c < 13 then
            exact hrunABC 10 11 12 1 lw_0 ok_leaf_0 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_1 : c < 14 then
            exact hrunABC 10 11 13 1 lw_1 ok_leaf_1 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_2 : c < 15 then
            exact hrunABC 10 11 14 1 lw_2 ok_leaf_2 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_3 : c < 19 then
            exact hrunABC 10 11 15 4 lw_3 ok_leaf_3 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 11 19 6 lw_4 ok_leaf_4 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_12 : b = 12 then
          if hc_5 : c < 14 then
            exact hrunABC 10 12 13 1 lw_5 ok_leaf_5 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_6 : c < 15 then
            exact hrunABC 10 12 14 1 lw_6 ok_leaf_6 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_7 : c < 19 then
            exact hrunABC 10 12 15 4 lw_7 ok_leaf_7 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 12 19 6 lw_8 ok_leaf_8 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_13 : b = 13 then
          if hc_9 : c < 15 then
            exact hrunABC 10 13 14 1 lw_9 ok_leaf_9 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_10 : c < 19 then
            exact hrunABC 10 13 15 4 lw_10 ok_leaf_10 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 13 19 6 lw_11 ok_leaf_11 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b = 14 then
          if hc_12 : c < 19 then
            exact hrunABC 10 14 15 4 lw_12 ok_leaf_12 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 14 19 6 lw_13 ok_leaf_13 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b < 17 then
          exact hrunAB 10 15 2 lw_14 ok_leaf_14 (by omega) (by omega) (by omega)
        else
        exact hrunAB 10 17 8 lw_15 ok_leaf_15 (by omega) (by omega) (by omega)
      else
      if ha_11 : a = 11 then
        if hb_12 : b = 12 then
          if hc_16 : c < 14 then
            exact hrunABC 11 12 13 1 lw_16 ok_leaf_16 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_17 : c < 15 then
            exact hrunABC 11 12 14 1 lw_17 ok_leaf_17 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_18 : c < 19 then
            exact hrunABC 11 12 15 4 lw_18 ok_leaf_18 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 12 19 6 lw_19 ok_leaf_19 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_13 : b = 13 then
          if hc_20 : c < 15 then
            exact hrunABC 11 13 14 1 lw_20 ok_leaf_20 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_21 : c < 19 then
            exact hrunABC 11 13 15 4 lw_21 ok_leaf_21 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 13 19 6 lw_22 ok_leaf_22 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b = 14 then
          if hc_23 : c < 19 then
            exact hrunABC 11 14 15 4 lw_23 ok_leaf_23 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 14 19 6 lw_24 ok_leaf_24 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_25 : b < 17 then
          exact hrunAB 11 15 2 lw_25 ok_leaf_25 (by omega) (by omega) (by omega)
        else
        exact hrunAB 11 17 8 lw_26 ok_leaf_26 (by omega) (by omega) (by omega)
      else
      if ha_12 : a = 12 then
        if hb_13 : b = 13 then
          if hc_27 : c < 15 then
            exact hrunABC 12 13 14 1 lw_27 ok_leaf_27 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_28 : c < 19 then
            exact hrunABC 12 13 15 4 lw_28 ok_leaf_28 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 12 13 19 6 lw_29 ok_leaf_29 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b = 14 then
          if hc_30 : c < 19 then
            exact hrunABC 12 14 15 4 lw_30 ok_leaf_30 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 12 14 19 6 lw_31 ok_leaf_31 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_32 : b < 17 then
          exact hrunAB 12 15 2 lw_32 ok_leaf_32 (by omega) (by omega) (by omega)
        else
        exact hrunAB 12 17 8 lw_33 ok_leaf_33 (by omega) (by omega) (by omega)
      else
      if ha_13 : a = 13 then
        if hb_14 : b = 14 then
          if hc_34 : c < 19 then
            exact hrunABC 13 14 15 4 lw_34 ok_leaf_34 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 13 14 19 6 lw_35 ok_leaf_35 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_36 : b < 17 then
          exact hrunAB 13 15 2 lw_36 ok_leaf_36 (by omega) (by omega) (by omega)
        else
        exact hrunAB 13 17 8 lw_37 ok_leaf_37 (by omega) (by omega) (by omega)
      else
      if ha_14 : a = 14 then
        if hb_38 : b < 17 then
          exact hrunAB 14 15 2 lw_38 ok_leaf_38 (by omega) (by omega) (by omega)
        else
        exact hrunAB 14 17 8 lw_39 ok_leaf_39 (by omega) (by omega) (by omega)
      else
      if ha_40 : a < 17 then
        exact hrunA 15 2 lw_40 ok_leaf_40 (by omega) (by omega)
      else
      exact hrunA 17 8 lw_41 ok_leaf_41 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGridLeaf φ hφ h14f hDf hN2f hclsf hssq_lo hssq_hi hscb_lo hscb_hi hvw_lo hvw_hi w1 w2 hst
  . omega
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hline5 hle3 hm0 hm1 hm2 hm3
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases hline5 with ⟨a, b, r0, hab, hc0_raw⟩
  have hcls : gridClassifyH2 (gridOfSet S0) = 4 := by
    have hno2f : gridAny2Fives (gridOfSet S0) = false := by
      have hle1 : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card <= 1 := by
        intro d hd; by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨ra, hra⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
            0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).erase ra).card) with ⟨rb, hrb⟩
        rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
        have hle := hle3 d.1 d.2 ra rb (dirListF2_ne_zero d hd) hrba
          (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
        have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rb).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
        omega
      exact gridAny2Fives_false_of_le1 S0 hle1
    rcases normalize_dir a b hab with ⟨sc, hsc, hd0⟩
    have hlc0 : lineCount S0 (sc * a) (sc * b) (sc * r0) = 5 := by
      rw [lineCount_scale S0 sc a b r0 hsc]; simpa only [S0, lineCount_filter_eq] using hc0_raw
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
            have hle := hle3 (sc * a) (sc * b) ra rb (dirListF2_ne_zero _ hd0) hrba
              (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
            have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = rb).card = 5 := by
              simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
            omega
          have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card :=
            Finset.card_pos.mpr ⟨sc * r0, by simp [hlc0]⟩
          omega
      rw [heq_sing, Finset.card_singleton]
    have hpar4_false : gridHasPar4 (gridOfSet S0) = false := by
      refine gridHasPar4_false_of_forall S0 fun d hd hc5 => ?_
      have hdeq : d = (sc * a, sc * b) := by
        by_contra hne
        have hdet_ne : (sc * a) * d.2 - (sc * b) * d.1 ≠ 0 := dirListF2_det_ne_zero _ hd0 d hd (Ne.symm hne)
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨rd, hrd⟩
        have hle4 := hnoint5 (sc * a) (sc * b) (sc * r0) d.1 d.2 rd hdet_ne
          (by simpa only [S0, lineCount_filter_eq] using hlc0)
        have hd5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rd).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrd).2
        omega
      subst hdeq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr4
      dsimp only at hr4
      by_cases hreq : r = sc * r0
      . subst hreq; omega
      . have hle := hle3 (sc * a) (sc * b) (sc * r0) r (dirListF2_ne_zero _ hd0) hreq
          (by simpa only [S0, lineCount_filter_eq] using hlc0)
        have h4 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = r).card = 4 := by
          simpa only [S0, lineCount_filter_eq] using hr4
        omega
    unfold gridClassifyH2; rw [hno2f, huniq_n5, hpar4_false]; decide
  have hssq_lo : 1399 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hm0
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1406 := by rw [gridSumSq_ofSet]; exact hm1
  have hscb_lo : 0 <= gridSumCube (gridOfSet S0) := Nat.zero_le _
  have hscb_hi : gridSumCube (gridOfSet S0) <= 10958 := by rw [gridSumCube_ofSet]; exact hm2
  have hvw_lo : 0 <= gridVw2 (gridOfSet S0) := Nat.zero_le _
  have hvw_hi : gridVw2 (gridOfSet S0) <= 140475 := by rw [gridVw2_ofSet]; exact hm3
  rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
  have h1ne : (1 : ZMod 5) ≠ 0 := by decide
  have hdet1 : (1 * a) * ld - (1 * b) * lc ≠ 0 := by simpa using hdet0
  refine purity_of_affImage_14_h2 ψ hψ (1 * a) (1 * b) lc ld (-(1) * r0) 0 hdet1 h14 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi hvw_lo hvw_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 hvlo1 hvhi1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (1 * (r - r0)) = lineCount S0 a b r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 a b lc ld r0 1 h1ne hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 5 := by
    have := hrow_map r0; rw [sub_self, mul_zero] at this; rw [this]
    simpa only [S0, lineCount_filter_eq] using hc0_raw
  have h1_other_le3 : ∀ r : ZMod 5, r ≠ 0 -> lineCount S1 1 0 r <= 3 := by
    intro r hr0
    have hmap := hrow_map (r + r0)
    rw [add_sub_cancel_right, one_mul] at hmap
    rw [hmap]
    have hne : r + r0 ≠ r0 := by intro h; apply hr0; linear_combination h
    simpa only [S0, lineCount_filter_eq] using hle3 a b r0 (r + r0) hab hne hc0_raw
  have hex_r3 : ∃ r1 : ZMod 5, r1 ≠ 0 /\ lineCount S1 1 0 r1 = 3 := by
    have hsum := sum_lineCount_dir S1 (1, 0)
    dsimp only at hsum
    rw [sum_zmod5_eq, h14_1, h1_c0] at hsum
    have h1 := h1_other_le3 1 (by decide); have h2 := h1_other_le3 2 (by decide)
    have h3 := h1_other_le3 3 (by decide); have h4 := h1_other_le3 4 (by decide)
    by_cases c1 : lineCount S1 1 0 1 = 3
    . exact ⟨1, by decide, c1⟩
    by_cases c2 : lineCount S1 1 0 2 = 3
    . exact ⟨2, by decide, c2⟩
    by_cases c3 : lineCount S1 1 0 3 = 3
    . exact ⟨3, by decide, c3⟩
    by_cases c4 : lineCount S1 1 0 4 = 3
    . exact ⟨4, by decide, c4⟩
    omega
  rcases hex_r3 with ⟨r1, hr10, h1_cr1⟩
  have hr1_inv : r1⁻¹ ≠ 0 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero hr10
  have hdet2 : r1⁻¹ * 1 - (0 : ZMod 5) * 0 ≠ 0 := by simpa using hr1_inv
  refine purity_of_affImage_14_h2 ψ1 hψ1 r1⁻¹ 0 0 1 0 0 hdet2 h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 hvlo1 hvhi1 ?_
  intro ψ2 hψ2 hS2_eq h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 hvlo2 hvhi2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hrow_map2 : ∀ r : ZMod 5, lineCount S2 1 0 (r1⁻¹ * (r - 0)) = lineCount S1 1 0 r := fun r => by
    dsimp only [S2]; rw [hS2_eq]
    have hdet2' : (r1⁻¹ * 1) * 1 - (r1⁻¹ * 0) * 0 ≠ 0 := by simpa using hr1_inv
    have := lineCount_affImage_mapRow S1 1 0 0 1 0 r1⁻¹ hr1_inv hdet2' r
    simpa only [mul_one, mul_zero, neg_zero] using this
  have h2_c0 : lineCount S2 1 0 0 = 5 := by
    have := hrow_map2 0; simp only [sub_self, mul_zero] at this; exact this.trans h1_c0
  have h2_c1 : lineCount S2 1 0 1 = 3 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map2 r1; rw [sub_zero, inv_mul_cancel₀ hr10] at this; exact this.trans h1_cr1
  have hrow0_all2 : ∀ y : ZMod 5, pair 0 y ∈ S2 := row_all_of_lineCount5 S2 0 h2_c0
  rcases exists_two_missing_of_lineCount3 S2 1 h2_c1 with ⟨y1, y2, hy12, hmiss⟩
  let t := (y2 - y1)⁻¹
  have ht : t ≠ 0 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hy12.symm)
  have hdet3 : (1 : ZMod 5) * t - 0 * 0 ≠ 0 := by simpa using ht
  refine purity_of_affImage_14_h2 ψ2 hψ2 1 0 0 t 0 (3 - t * y1) hdet3 h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 hvlo2 hvhi2 ?_
  intro ψ3 hψ3 hS3_eq h14_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3 hvlo3 hvhi3
  let S3 := Finset.univ.filter fun x : F2 => ψ3 x ≠ 0
  have hmatch3 : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) -> (x ∈ S3 ↔ x ∈ setBaseH4) := by
    intro x hx01; dsimp only [S3]; rw [hS3_eq]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have haff : x ∈ affImage 1 0 0 t 0 (3 - t * y1) S2 ↔ pair (x 0) (t⁻¹ * (x 1 - (3 - t * y1))) ∈ S2 := by
      simp only [affImage, Finset.mem_image]
      constructor
      . rintro ⟨y, hy, heq⟩
        have h0 : y 0 = x 0 := by have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
        have h1 : t * y 1 = x 1 - (3 - t * y1) := by have := congrFun heq 1; change 0 * y 0 + t * y 1 + (3 - t * y1) = x 1 at this; linear_combination this
        have hy1 : y 1 = t⁻¹ * (x 1 - (3 - t * y1)) := by rw [← h1, inv_mul_cancel_left₀ ht]
        rwa [← hy1, ← h0, pair_eta]
      . intro hm; refine ⟨pair (x 0) (t⁻¹ * (x 1 - (3 - t * y1))), hm, ?_⟩
        funext i; fin_cases i
        . change 1 * x 0 + 0 * _ + 0 = x 0; ring
        . change 0 * x 0 + t * (t⁻¹ * (x 1 - (3 - t * y1))) + (3 - t * y1) = x 1
          rw [mul_inv_cancel_left₀ ht]; ring
    rw [haff]; simp only [setBaseH4, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx01 with h0 | h1
    . rw [h0]; simp [hrow0_all2]
    . rw [h1, hmiss]
      have h10 : (1 : ZMod 5) ≠ 0 := one_ne_zero
      have ht_y2 : t * (y2 - y1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hy12.symm)
      have heq3 : t⁻¹ * (x 1 - (3 - t * y1)) = y1 ↔ x 1 = 3 := by
        constructor
        . intro h; have := congrArg (t * ·) h; rw [mul_inv_cancel_left₀ ht] at this; linear_combination this
        . intro h; rw [h]; have : (3 : ZMod 5) - (3 - t * y1) = t * y1 := by ring
          rw [this, inv_mul_cancel_left₀ ht]
      have heq4 : t⁻¹ * (x 1 - (3 - t * y1)) = y2 ↔ x 1 = 4 := by
        constructor
        . intro h; have := congrArg (t * ·) h; rw [mul_inv_cancel_left₀ ht] at this
          linear_combination this + ht_y2
        . intro h; rw [h]; have : (4 : ZMod 5) - (3 - t * y1) = t * y2 := by linear_combination -ht_y2
          rw [this, inv_mul_cancel_left₀ ht]
      simp only [ne_eq, heq3, heq4]
      exact ⟨fun h => Or.inr ⟨trivial, h⟩, fun h => h.elim (fun h' => absurd h' h10) (fun h' => h'.2)⟩
  exact disp_H4 ψ3 hψ3 h14_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3 hvlo3 hvhi3 hmatch3
end Support14H2B4S2T1U1Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 :=
  Support14H2B4S2T1U1Proof.solution_aux
