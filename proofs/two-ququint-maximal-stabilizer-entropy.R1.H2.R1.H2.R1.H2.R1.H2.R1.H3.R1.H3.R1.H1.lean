import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
namespace Support14H2B3S3T1Proof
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
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,5,6,8,9,11,12,13,15,20]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,5,6,8,9,10,7,2],[0,11,0,1,1,6,2,4,5,7,8,9,8,3],[1,0,11,0,1,5,6,3,4,11,7,8,9,4],[1,1,0,11,0,4,5,2,3,10,11,7,10,5],[0,1,1,0,11,3,4,6,2,9,10,11,11,6],[2,6,5,4,3,11,0,1,0,3,4,5,7,7],[3,2,6,5,4,0,11,1,1,2,3,4,11,8],[5,4,3,2,6,1,1,11,0,5,6,2,9,10],[6,5,4,3,2,0,1,0,11,4,5,6,8,11],[8,7,11,10,9,3,2,5,4,11,0,1,6,11],[9,8,7,11,10,4,3,6,5,0,11,0,5,10],[10,9,8,7,11,5,4,2,6,1,0,11,4,9],[7,8,9,10,11,7,11,9,8,6,5,4,11,2],[2,3,4,5,6,7,8,10,11,11,10,9,2,11]]
private def cU0 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(3,9,11,20000),(2,9,11,20000),(5,12,13,20000),(5,12,13,20000),(7,10,12,20000),(7,10,12,20000),(8,9,12,20000),(8,9,12,20000),(5,12,13,20000),(1,9,12,20000),(2,10,12,20000),(3,11,12,20000),(3,11,12,20000),(2,10,12,20000),(1,9,12,20000),(5,12,13,20000),(2,9,11,20000),(2,9,11,20000),(8,9,12,20000),(1,9,12,20000),(1,9,12,20000),(8,9,12,20000),(7,10,12,20000),(2,10,12,20000),(10,11,13,20000),(2,10,12,20000),(10,11,13,20000),(7,10,12,20000),(3,9,11,20000),(3,9,11,20000),(3,11,12,20000),(10,11,13,20000),(3,11,12,20000),(10,11,13,20000)],[(3,9,11,20000),(4,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,9,13,20000),(6,10,13,20000),(5,9,13,20000),(6,10,13,20000),(8,10,12,20000),(8,10,12,20000),(5,9,12,20000),(5,9,12,20000),(3,9,11,20000),(3,9,11,20000),(5,9,13,20000),(5,9,12,20000),(5,9,12,20000),(5,9,13,20000),(6,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(6,10,13,20000),(4,9,11,20000),(4,9,11,20000),(2,11,12,20000),(2,11,12,20000)],[(4,9,11,20000),(4,9,11,20000),(4,9,11,20000),(4,9,11,20000)],[],[(7,9,12,20000),(7,10,13,20000),(7,10,13,20000),(7,9,12,20000),(7,9,12,20000),(7,9,12,20000),(7,10,13,20000),(7,10,13,20000)],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[(11,12,13,20000),(11,12,13,20000),(11,12,13,20000),(11,12,13,20000)],[],[],[],[],[],[]]
private def n0_0 : LNR := [(65012,[2740,2971,2440,2516,2288,2372,2133,2948,2496,2370,2645,2906,2336,2845,3024,2355,1806,2319,2810,2205,1925,3130,1911,2457,2809,2255]),(71792,[3390,2673,2523,2127,3345,2311,3735,2518,2205,1964,1839,3647,2758,2346,3777,3239,3778,2496,1971,3806,4078,3653,1752,2788,2269,804]),(72969,[1599,2423,1853,1837,3652,2552,807,2931,2954,3960,2611,3844,2417,1664,3316,2679,2756,3548,3304,3228,3673,3201,2915,1932,3327,3986]),(70655,[2140,2271,1273,1920,3432,2786,492,2657,3020,3240,2392,3474,2619,1592,3292,2638,3234,3776,3400,2976,2766,3388,3497,1796,2403,4181]),(71767,[3634,3338,2446,2251,3530,2779,3175,2746,2080,2162,1855,3499,2534,2770,3474,3482,4043,2572,1632,3922,3589,3408,2036,2244,1765,801]),(64621,[2194,2431,1685,2427,2144,2906,3044,1093,1873,2398,2190,2535,4346,3240,1311,4049,2248,1296,2129,1223,3347,3333,2253,2498,2444,3984]),(74415,[1731,4238,4704,2438,3285,1766,3644,2690,2043,2306,2705,2211,3702,3090,4330,2760,2404,2761,3331,2401,2544,2271,3402,1887,2063,3708]),(64476,[3510,3569,2521,3170,3372,1709,1625,1539,2011,3032,1788,2458,2937,2340,1474,752,1982,2350,2406,3206,2767,1882,3888,4131,2047,2010]),(72706,[3068,1746,3765,3287,2347,3554,2053,1288,2894,3917,4319,1397,2553,3118,3067,2422,3294,1485,2517,3595,2045,3844,2661,2809,3169,2492]),(65997,[2664,2153,2872,2128,2123,2223,2330,2416,3152,2138,3200,1618,1418,3756,1061,3735,2294,2854,5079,2898,4264,1508,2143,1860,2221,1889]),(66731,[1754,2440,2672,3141,3623,4339,2666,3127,4058,1755,3149,1943,3092,195,2692,3260,2189,1658,3095,1996,2311,1665,1852,4219,1596,2244]),(68940,[2948,665,2529,3366,2131,1998,3554,4193,404,2356,4239,3947,2463,2402,2328,2073,3126,2177,2903,2962,2199,1979,2952,3486,2027,3533]),(73290,[3059,3071,2041,3630,843,2221,3615,3710,3795,3288,2629,2014,1058,2236,3701,2767,2067,2978,1175,2050,4432,3259,3844,3459,3283,3065]),(63804,[2900,2553,2530,2929,2659,3645,2674,1327,1828,2577,1603,2992,3189,3028,1799,3421,2907,1070,1307,758,3578,1989,1857,1354,3462,3868])]
private def n0_1 : LNR := [(65739,[2757,2798,2919,2326,1701,2494,2278,3161,2546,2402,2522,2695,2905,2538,2795,2420,1764,2555,2875,2211,2291,3292,2127,2705,2365,2297]),(71245,[3998,2689,2687,1492,3547,1851,3513,2300,2279,1664,2624,3363,2981,1999,3561,3567,3983,3101,1696,3538,3729,3557,1452,2655,2195,1224]),(71653,[2115,2085,1311,2185,3696,2877,691,2691,3453,3604,2378,4347,2590,1902,3665,2533,2381,3058,3640,3109,3157,3432,3090,1478,2465,3720]),(71923,[1256,1953,1907,2008,3110,2308,857,3330,3222,3971,2322,4126,2913,1872,3124,3012,2423,2942,3165,3723,3636,3183,3271,1996,2479,3814]),(72257,[3209,1886,3292,2877,2340,3484,2258,1177,3230,3735,4004,1282,2706,3091,3292,2158,3626,1169,2983,3191,1370,4269,3543,2627,3141,2317]),(60009,[1467,1900,1509,2113,1950,2685,3321,987,773,2405,1834,2458,3653,2625,1590,3756,2479,2095,1696,1615,2296,2862,3248,2049,3270,3373]),(74128,[3234,2137,2217,2880,2814,3159,2095,4001,3276,2583,1797,1788,4185,4308,3060,3408,2293,3663,1914,3653,1998,1417,2409,3013,4171,2655]),(67090,[3949,3770,2803,2627,3825,1991,2150,1782,1792,3561,2097,2792,2635,2029,1487,1236,1462,2170,2506,3141,2705,1782,3145,4182,3253,2218]),(72701,[3397,3749,1630,3522,2153,2136,3106,3068,4067,2809,3988,2045,1044,3195,3335,3180,1866,2876,686,1239,4156,3213,3813,2672,2492,3264]),(65180,[2564,3542,2558,1730,1614,3056,2490,2221,2673,2730,2369,1497,688,3809,1411,3795,2899,2249,4981,3496,3449,1102,1942,1888,1973,2454]),(65821,[1113,2603,1870,3905,3755,4035,2817,3074,2864,1926,3223,1285,2607,287,2336,3387,2160,2840,3013,2361,2338,2030,2021,3972,2100,1899]),(64781,[2816,1894,3429,1083,1783,2119,2729,2582,2935,2603,3125,1054,1458,2525,1523,3199,2801,2749,4743,2972,4220,979,2748,1800,2710,2202]),(72879,[1640,4263,5020,3322,3235,1764,3475,2601,1775,2311,1624,2245,2930,2972,4564,2482,3065,3031,2836,2748,2118,2108,3037,1721,1913,4079])]
private def n0_2 : LNR := [(65546,[2692,3278,2872,2500,1832,2304,2194,2474,2500,2821,2639,3019,2339,2481,3018,2720,2286,2741,2663,2230,1702,2604,2074,2399,2948,2216]),(68977,[3231,3135,2057,1979,3035,2388,3107,2194,1896,1415,2407,3171,3066,2281,3355,3310,4206,2655,1749,3716,3436,3694,2282,2501,1959,752]),(72768,[2518,2435,1887,1571,3147,2792,640,3297,3371,3853,2349,3561,2899,1291,3505,2857,3028,2918,3633,3218,3105,3379,3122,2015,2105,4272]),(65491,[3580,3508,2618,2315,3322,2730,2130,2057,1444,3116,1568,2103,2788,2389,1669,306,1463,2488,2819,2911,3454,2456,3085,4027,3145,2000]),(73104,[3158,1288,4030,3737,1999,3747,2229,1285,2933,3429,3827,1473,3192,2835,2866,2406,2867,2468,2671,3358,2301,4286,3138,2380,2977,2224]),(72625,[1669,3783,3674,3079,3724,1678,4094,2487,2673,2567,2744,1973,3270,3492,4498,1962,2163,2252,3553,2412,2772,2482,2757,1692,1646,3529]),(73789,[3165,2069,1675,2383,2650,3323,2712,3785,3496,2999,1861,1978,3924,4483,3507,3171,2262,3162,2548,3483,1840,1270,2771,3233,3802,2237]),(73840,[2402,3367,2520,2185,3208,2733,4126,3611,4022,3476,2922,3712,2965,2916,589,1858,4112,2445,3070,1959,1528,3509,2956,2372,2827,2450]),(70265,[2788,3298,1813,2572,1069,2964,3183,4101,3382,2558,2765,1940,1117,2700,3546,2352,2281,2531,1178,1469,4181,3356,4121,3105,2809,3086]),(64653,[2686,2720,2804,2035,2416,1634,2344,3093,2769,1876,3413,1246,1400,3041,815,3744,2048,2144,4239,3535,3980,2004,2009,1331,2952,2375]),(64652,[1146,2500,2327,3754,3195,3456,2978,2567,4033,1775,3466,1851,2683,9,2483,3076,2278,3301,2366,2681,2222,1118,1548,3835,1669,2335]),(70706,[2999,2297,1303,3409,2521,2684,2316,4122,3183,2955,1919,1895,4038,4330,3269,2674,2642,2975,1752,4023,1721,973,2808,2225,3323,2350])]
private def n0_3 : LNR := [(65659,[2831,3175,2947,2518,2041,2465,1983,2414,2497,2679,2993,2964,2397,2667,2818,2706,2232,3005,2541,2065,1772,2630,2003,2359,2792,2165]),(70422,[3404,3118,1957,2453,3092,2583,3486,2043,1999,1567,2375,3810,2894,2210,3552,2978,3974,2959,1830,3876,3671,3362,2445,1995,2335,454]),(70578,[3180,2005,1621,2637,3205,2352,2310,4111,2928,2963,2268,1249,3777,4203,3033,3431,2429,3470,1703,3619,1607,1309,2668,2673,3359,2468]),(67419,[3593,3683,3004,2870,3304,2856,1867,1872,2052,2944,1675,2582,3101,2515,1477,681,1156,2710,2620,3229,3406,2074,3349,4066,2442,2291]),(60781,[1972,1942,1455,2519,1619,2683,3368,1039,1849,3475,1616,2544,3810,2536,1854,3396,2498,1805,1678,1589,3168,2336,1571,2395,2354,3710]),(71052,[1265,3880,4093,3235,3315,1726,3849,2925,1875,2641,2176,1793,3205,2882,4555,1915,2555,2594,3194,2482,2783,2344,2505,1821,2080,3364]),(72374,[2743,2151,1829,2851,2693,3335,3446,3736,120,2646,4407,3604,1787,3213,2920,2446,2891,2309,3404,2639,2444,2156,2525,4047,2663,3369]),(69364,[2285,2521,2855,2126,3162,2164,4193,4093,3262,3701,2134,2808,2711,2471,290,1709,3805,3454,2819,1948,1409,4029,2648,2225,2382,2160]),(72862,[3377,3095,1888,2986,1544,2209,3509,2991,4047,2949,3025,2352,913,2877,3345,3300,1932,3339,1438,1503,3946,3343,4239,3251,2326,3138]),(70325,[3498,641,2970,2596,1770,2300,3421,3579,896,1484,3761,4537,2203,2339,3058,1929,2987,2488,3212,2735,2337,2113,2604,3877,2794,4196]),(64076,[3359,3700,3082,2321,3672,2141,1519,2184,2019,2749,1478,2670,2358,2729,1240,1106,1431,1691,1750,3444,2698,2321,3365,4406,1962,2681])]
private def n0_4 : LNR := [(62796,[2283,2747,2506,2382,1920,2199,1824,2835,2564,2421,2837,2619,2466,2852,2947,2332,2353,2389,2579,2132,2137,2693,1943,2548,2310,1978]),(75609,[1859,4108,4288,3326,3479,1529,3779,2670,2059,2384,2460,2066,3494,3494,4379,2379,2237,3069,3896,2048,2553,3233,3084,2015,2200,3521]),(72461,[3720,1730,1797,2298,2470,2036,2914,3165,3818,2797,2157,1695,4335,3782,3627,2745,2857,3849,2234,3365,2063,1141,2102,3068,3858,2838]),(70617,[2676,824,3970,2887,2861,3009,2337,1521,2435,3918,4246,1424,2262,3029,2961,2816,3133,1699,1970,3493,1735,3957,3316,2544,3243,2351]),(61786,[2348,1821,1916,2404,2136,2877,3306,1311,1705,2815,1110,2629,3837,2510,1623,3875,2343,1167,2019,1411,2669,2999,2220,2288,2733,3714]),(67133,[2131,2618,2666,4126,4362,3457,2390,3590,3437,842,3468,1477,3133,104,1928,3152,2063,2256,2868,2255,2172,2569,2258,2700,2761,2350]),(73162,[3736,1649,1587,3784,2723,3103,3212,3000,1079,1408,4261,4326,2335,4038,2593,2445,2385,2647,3572,2545,1877,2560,3078,3795,1505,3919]),(70534,[1303,3347,2172,1641,2845,3340,4539,3125,3759,2668,2727,3276,2363,3295,923,1040,3371,2688,2718,2817,1498,3960,2202,2617,3419,2881]),(70623,[1408,2408,2530,2225,3488,3323,3817,2673,3595,3410,1694,3172,1513,3520,1454,1242,4255,3663,3439,1521,1803,3487,2388,3453,3085,2057]),(73206,[2479,1572,4418,4537,1982,4295,1960,1587,2763,4237,3681,1743,2628,2938,2789,2458,2832,2314,1948,3919,2592,3668,2339,2664,2609,2254])]
private def n0_5 : LNR := [(63911,[2840,2725,2680,2898,1861,2274,1939,2410,2303,2391,2551,2725,2470,2320,2495,2712,2567,3226,2795,1989,1850,2567,2455,2144,2615,2109]),(72055,[3142,3036,2924,2259,3349,2852,2869,2151,1964,1066,2650,4005,3241,2562,3462,3724,3867,2981,1473,3748,3835,3031,2459,2527,2101,777]),(73280,[1705,2827,1524,1862,2669,3348,878,3191,2999,4100,2319,3870,3139,1588,3622,2222,2705,3383,3694,3154,3427,3255,3413,2113,2651,3622]),(70432,[2960,3051,2215,1978,3198,2791,2768,2545,1715,1755,2758,2969,3189,2449,3361,3313,4322,2970,1852,3436,4148,3460,2227,2604,2004,394]),(70813,[1655,3880,4635,2846,3048,1805,3749,2856,1926,2971,1881,1212,2747,2799,3978,2445,3349,2738,3298,2210,2663,1582,3609,1889,1651,3391]),(74602,[3316,1890,2233,2406,2373,3765,2657,3870,3055,2288,1743,1305,4283,3649,2880,3552,2150,4578,2223,3440,2059,1738,2969,3205,3896,3079]),(67307,[4086,3233,2908,2738,3107,1967,2613,1633,2548,2882,2314,2552,3526,2246,1668,324,1071,2997,2600,3310,3304,2005,3095,3941,2166,2473]),(70815,[3989,3778,2127,2606,2195,3006,3838,2717,3839,2679,3074,3041,674,2427,3598,2728,1773,2630,695,1460,3508,2387,3286,1623,3632,3505]),(70176,[3333,2702,1694,3612,1773,1762,3310,3845,3458,2980,2602,2038,540,2384,3517,2883,2145,2667,1109,1478,4123,3655,3690,3080,2892,2904])]
private def n0_6 : LNR := [(64656,[2314,2753,2901,2675,1975,2557,2273,2631,2744,2701,2668,3293,2235,2534,2916,2465,1916,2934,2439,2316,1902,2370,2158,2226,2791,1969]),(70993,[2199,2213,1693,1944,3235,3329,589,2814,2721,3347,1945,3198,2293,1700,3551,2299,3250,4028,3660,2820,3410,3462,2668,1775,2648,4202]),(71220,[1986,2194,1858,1721,3619,2395,615,2871,3436,3157,2282,3582,2592,1800,3298,2617,2600,3299,3093,3236,3457,3740,2685,1745,2932,4410]),(59510,[1295,2364,1630,2152,1403,2788,2871,1257,1541,2521,1573,2323,3946,2726,1866,3001,2734,1202,1716,1585,3468,2799,1961,2323,3127,3338]),(70020,[1764,3616,4630,3320,3850,1190,3383,2876,1863,2323,2026,1497,2752,2717,4267,2430,2737,2797,2510,2567,2240,2564,2286,1975,1837,4003]),(73420,[3364,2619,1656,2794,2600,2813,2162,3692,3238,2819,2139,1741,3906,4301,3285,3038,3428,3485,2067,3460,1377,1266,2485,3108,3719,2858]),(72511,[1875,3309,2937,1376,3676,2724,3797,3355,3620,3063,2343,2974,1883,3812,693,2321,3799,3326,3062,1598,1319,4201,2167,3729,2998,2554]),(64326,[2605,2658,2544,2164,2104,2085,2610,2302,2677,2789,2468,1432,899,3389,1375,3929,2571,2522,4736,3711,3671,1589,2048,1816,1518,2114])]
private def n0_7 : LNR := [(67038,[2873,2590,3102,2646,2022,1887,2323,2689,2491,2731,2722,3146,2652,2448,3034,2750,2259,3155,2856,1937,2004,2854,2097,2854,2756,2160]),(73678,[3586,3483,2342,1722,3209,2641,3826,2212,2066,1785,2683,3741,3126,2090,3421,3780,3713,2788,1991,4069,3436,3601,2637,2384,2423,923]),(64408,[3762,2752,2783,2392,3927,2558,2061,1386,2022,2600,1144,2413,2504,2878,1753,350,1510,2724,2627,2405,2824,2562,3999,3825,2693,1954]),(76996,[2192,1926,4156,4107,1832,3040,2202,1679,3286,3658,3870,1823,2775,3291,2709,2944,2803,1814,2745,4377,2815,4712,2887,3356,3533,2464]),(65117,[1574,1814,2432,2622,2625,2839,2997,1083,1811,2785,2092,2943,4175,3139,1679,3713,2501,1731,1825,552,4084,2588,2139,2258,3661,3455]),(70251,[2395,2648,3106,3637,4138,4266,2580,3575,3747,1349,2719,2506,2879,273,2396,4210,2027,1335,3600,1678,1903,2181,3056,3424,2620,2003]),(70596,[3542,1847,1552,3136,2429,3050,2894,2874,1562,1395,4368,3894,1934,3746,2735,2093,3167,2245,3289,2764,2048,1997,2484,3902,1270,4379])]
private def n0_8 : LNR := [(64402,[2657,2897,2626,2353,1745,2414,2103,2669,2446,2379,2781,2967,2593,2632,2873,2450,2108,2792,2852,2116,1718,2909,2506,2322,2525,1969]),(74445,[3476,2072,2370,3018,1810,2588,2054,4601,3163,2499,1176,1626,4526,3697,3152,3186,3310,3231,2511,3348,2125,1610,3067,3606,4096,2527]),(64392,[3742,3247,2566,1922,3679,1627,1969,1271,2176,2489,2783,1613,3177,2014,1215,691,1374,3258,2401,3034,3346,2029,4011,3720,2767,2271]),(75720,[2789,1852,4013,4068,2556,3052,2344,955,3073,3396,4269,2011,2875,2669,2863,2972,3162,2343,2794,3575,1944,3946,3325,2570,3938,2366]),(66626,[2930,2886,2821,2508,1993,2335,2557,2217,2939,2489,2470,1619,774,3525,1020,4300,2357,2776,4805,3865,3450,1599,2293,1868,1753,2477]),(71610,[2013,2830,3001,1660,2808,2573,4064,3762,3511,4480,2879,2905,2698,3180,606,1726,3975,3563,2337,2016,1950,3633,1845,2883,2092,2620])]
private def n0_9 : LNR := [(67290,[2527,2789,2972,3167,2290,2208,2622,2089,2625,2843,2727,3189,2226,2410,2684,2611,2469,3259,2405,2615,2047,2103,2094,2432,3475,2412]),(74042,[3199,3179,3606,2116,2910,2846,3109,2975,2232,1784,2913,4136,3621,2372,2784,3232,3419,3686,1783,3435,4298,3277,2122,2391,1741,876]),(72940,[1412,2847,1427,1928,3676,2896,769,2484,3253,3735,2405,4242,2361,1915,3610,3021,2391,3401,3575,3749,2976,3175,3297,1934,2295,4166]),(69812,[2792,659,3836,2906,2418,3158,1670,1152,3408,3820,3808,1799,2470,3445,3618,2795,2484,954,2185,3983,1550,4360,3013,2776,2595,2158]),(71873,[2924,2536,2575,1276,2303,3214,4820,3192,3852,3389,2066,3080,2287,2350,1235,1587,3739,3145,3238,2539,1342,4057,2560,2390,2841,3336])]
private def n0_10 : LNR := [(66704,[2783,2516,2712,2978,2115,2296,2844,1925,3271,2545,2530,3311,2195,2190,2780,2808,2421,3033,2286,2776,1922,2150,2820,2173,2781,2543]),(74230,[3972,3493,3342,2073,2954,3643,2971,2574,2027,1402,2288,4162,2823,2377,3362,3167,4419,2153,1521,3747,4145,2911,1710,2522,2993,1479]),(68257,[3800,4108,2215,3708,4464,1165,1554,1810,1804,4212,2242,3034,2727,2484,1760,1180,1830,1812,2637,2799,3421,1399,3043,3505,3501,2043]),(65664,[2496,0,2209,2355,2717,2043,3300,2983,123,2436,4185,3567,1946,2783,2707,2501,2931,2185,3082,2568,2013,2067,3373,3581,2360,3153])]
private def n0_11 : LNR := [(65325,[2562,2550,3020,2789,1902,3180,2176,2580,2520,2626,2410,2906,2413,2650,2530,2249,2690,3299,2740,2042,2297,2235,2758,1872,2303,2026]),(71618,[3898,2249,1624,1954,2930,2967,1630,3514,3298,2140,2394,1667,4137,4554,3243,3420,3576,3008,1974,2864,1539,1140,2987,2951,2660,3300]),(65767,[2698,1912,2855,2920,3988,3272,2940,3008,4557,1207,2407,2237,2995,349,3332,3406,1911,1781,3274,1208,2001,2006,2044,3632,1849,1978])]
private def n0_12 : LNR := [(66516,[2227,3013,3093,3058,2160,2897,2344,3300,2374,2418,2827,2677,2875,2881,2160,1994,2842,2267,2182,2539,2667,2571,2788,1889,2071,2402]),(65081,[1994,2263,1889,2589,2227,2207,2876,722,2314,1930,1987,2885,5165,3023,1525,3772,2017,2035,1906,1377,3563,3561,1977,2039,3488,3750])]
private def n0_13 : LNR := [(69287,[2289,3426,2915,2533,2220,2525,2293,2655,2783,2314,3324,3029,2335,2724,2514,2891,2646,2456,2765,2501,2105,2484,2708,2824,3755,2273])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2651 182722826 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2651 182722826 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2651 182722826 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,6,7,8,9,10,12,13,15,20]
private def cSh1 : LNN := [[11,0,1,1,0,3,4,5,6,7,9,10,7,2],[0,11,0,1,1,2,3,4,5,11,8,9,8,3],[1,0,11,0,1,6,2,3,4,10,7,8,9,4],[1,1,0,11,0,5,6,2,3,9,11,7,10,5],[0,1,1,0,11,4,5,6,2,8,10,11,11,6],[3,2,6,5,4,11,0,1,1,6,3,4,11,8],[4,3,2,6,5,0,11,0,1,5,2,3,10,9],[5,4,3,2,6,1,0,11,0,4,6,2,9,10],[6,5,4,3,2,1,1,0,11,3,5,6,8,11],[7,11,10,9,8,6,5,4,3,11,1,1,2,7],[9,8,7,11,10,3,2,6,5,1,11,0,5,10],[10,9,8,7,11,4,3,2,6,1,0,11,4,9],[7,8,9,10,11,11,10,9,8,2,5,4,11,2],[2,3,4,5,6,8,9,10,11,7,10,9,2,11]]
private def cU1 : LU1 := [[(1,10,11,20000),(4,10,11,20000),(4,10,11,20000),(1,10,11,20000),(9,12,13,20000),(9,12,13,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(9,12,13,20000),(9,12,13,20000),(1,10,11,20000),(1,10,11,20000),(4,10,11,20000),(4,10,11,20000)],[(2,10,11,20000),(2,10,11,20000),(5,10,13,20000),(6,11,13,20000),(8,9,13,20000),(8,9,13,20000),(6,11,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(2,10,11,20000),(2,10,11,20000),(5,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(5,10,13,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(8,9,13,20000),(8,9,13,20000)],[(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(3,10,11,20000)],[(4,10,11,20000),(4,10,11,20000),(4,10,12,20000),(4,10,12,20000),(4,10,11,20000),(4,10,11,20000),(4,10,12,20000),(4,10,12,20000)],[(5,11,12,20000),(5,11,12,20000),(5,9,13,20000),(7,10,13,20000),(8,11,13,20000),(8,11,13,20000),(7,10,13,20000),(5,9,13,20000),(5,9,13,20000),(5,9,13,20000),(7,10,13,20000),(7,10,13,20000),(5,11,12,20000),(8,11,13,20000),(8,11,13,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(286111,[9941,8660,9496,6082,11983,8327,9092,6575,9449,7523,9670,10274,10473,10024,9131,9802,8836,9746,6661,8110,10794,7178,9718,7849,8471,10160,9477,9342,7634,8059,6961,10613]),(273152,[5711,5444,15757,8873,8490,10712,9246,6162,10721,11565,8995,11451,3989,7792,8100,4341,8190,8682,9473,13669,7301,14078,8066,13840,8069,7096,9290,8480,3697,2500,4170,9202]),(271043,[7856,10098,6434,7845,8382,5348,12551,10191,11068,5276,6849,12624,3973,6609,9554,9766,10713,8919,10864,11389,8815,11144,10637,3193,4765,7463,9548,9928,11784,14294,1356,1807]),(255754,[6843,9448,4832,7785,6055,6563,11784,7024,11959,3082,6021,11378,5204,7850,4474,6529,12413,6917,10893,9130,9775,11387,11122,2709,4421,7996,9399,9928,9607,13820,4595,4811]),(267578,[2589,5100,14242,7727,6676,9622,8124,7612,9338,10421,11253,9520,8157,5533,4095,6876,9565,10733,6797,11179,6997,14678,12413,15816,8186,7648,7013,6093,5650,4743,3590,9592]),(261275,[9709,7883,7885,8120,13116,8796,7812,4760,9951,10166,10030,4122,11379,5857,9839,9400,9553,10251,10976,14377,1981,4876,4664,8157,4670,6601,9255,3186,4399,10859,12242,6403]),(284898,[7938,11531,4734,14551,12060,9566,6093,10162,9603,13603,5210,11830,9109,6432,7888,9547,9547,2858,15764,7260,11389,4989,6743,10118,8592,12986,12582,5151,8101,3289,5603,10069]),(271224,[7550,12457,8005,7056,5986,8630,9735,10970,5921,9911,11137,9871,16713,11528,14087,1462,5290,6688,9777,7740,5393,9757,10258,4101,9963,1087,7333,6681,10118,7953,6421,11645]),(298790,[7122,4792,5770,9923,8657,10869,14919,12499,10308,9515,4039,3505,10512,14321,10187,6390,11645,11254,7551,12193,9730,7401,4111,13337,12306,13510,6889,6175,9259,12760,6406,10935]),(255968,[8720,593,11022,9921,10617,13722,1352,12172,4999,11371,4552,7732,5210,12249,6856,11787,8620,8448,5450,3062,4658,7200,11407,2870,10358,6716,9469,8457,6594,11831,9721,8232]),(302039,[6149,6573,10265,11950,9491,7592,9652,8992,10495,7089,17077,10469,10111,13894,10843,12830,6408,4967,12954,3027,9625,10829,6529,12832,9404,9059,6035,10878,7206,13305,11485,4024]),(278187,[7608,14202,16981,11760,8834,4913,5245,11483,5492,4254,7008,6454,6163,5599,8440,1716,7015,11139,9665,9124,11336,4063,10525,7395,8184,13911,3984,10407,8455,12045,13219,11568]),(236537,[8011,6152,8013,9571,6392,10234,1033,7896,949,5087,6261,5690,4179,12773,8894,11151,10042,10796,4474,4882,4742,4583,10045,8262,9959,5408,13224,9794,9041,7022,6383,5594]),(321378,[9914,10634,7539,7991,6365,11877,10061,9382,12919,7108,7575,10593,7339,5047,12877,10904,13711,13590,9614,5897,3983,11688,12933,9799,11261,11773,11922,13043,12627,4156,16460,10796])]
private def n1_1 : LNR := [(283810,[11475,8697,11355,8558,9558,9437,9523,7701,8457,8634,9917,11623,9855,9897,9346,8711,8885,8591,8620,8159,10243,6199,6067,6372,9848,9112,8101,8042,9151,9369,6286,8021]),(285079,[6056,7147,14065,8835,6931,13797,7335,7836,7231,10603,10159,16328,8286,3639,6418,6956,8167,8927,3209,14922,6495,14149,11338,15636,8487,8498,9634,5890,7064,7831,5899,7311]),(265141,[4349,12645,4710,7425,7028,8532,13069,6014,11907,6612,7813,10283,3700,8443,5953,9978,8687,12403,9928,8417,9752,11216,11751,4144,3422,9014,9134,6971,8791,15273,3770,4007]),(271274,[5186,9411,4872,9896,7031,9006,13496,6425,15314,5867,8260,7986,2724,8264,9596,6864,13612,12090,9887,9333,12344,9592,11877,3379,5659,5106,10482,9417,6805,12811,4964,3718]),(315733,[7835,11034,11827,9551,5100,9994,10377,6991,13548,9639,3301,11333,9820,6150,7352,9272,9838,12688,14935,5927,5169,7361,7491,9962,14682,7928,12808,13623,14136,9448,15099,11514]),(260623,[8371,5221,6799,8467,7033,8628,3472,4629,9716,10673,11343,4612,13879,6027,7631,7763,7241,8440,14739,14888,2436,3611,6251,9856,7145,7238,8078,4811,7909,16386,11095,6235]),(295104,[2333,12147,4527,15143,9915,10575,7475,11205,8277,13108,7635,10491,12922,4950,9224,12861,10135,3394,9996,9359,13401,6901,9317,7698,8332,14422,11770,2560,9205,6313,7891,11622]),(253512,[6802,8208,7134,6249,3901,5293,7734,6913,5442,11958,4998,9020,12252,11844,13827,3817,1197,8473,8108,6718,10065,13773,9891,2823,8496,4157,5998,4820,12542,7928,10565,12566]),(259866,[13029,10508,11131,6346,6693,3011,8725,10880,12891,7916,8405,6740,6632,7831,5669,14384,11712,4655,3429,6485,10236,6433,8383,12058,3831,1779,2760,6894,10052,6422,10813,13133]),(280972,[9474,4655,7879,3544,10113,10463,13519,14299,3961,11025,14256,2944,8634,1051,5747,7284,6216,6946,9037,9395,12471,6236,9697,7626,9826,8141,10356,14791,12406,9432,8692,10856]),(302798,[5726,7888,10684,5766,10426,6101,5483,11524,6006,4356,14528,11175,8601,14709,12957,13456,7404,3801,13513,3728,10860,14144,8284,14240,6296,10385,9465,12051,9695,11751,11776,6019]),(281262,[13516,9086,4408,1653,11346,7444,15411,11836,3460,14596,11830,6153,8609,6426,5190,7609,9150,6116,7239,9588,8934,9674,12099,8304,13682,8680,11715,12019,7344,5079,9299,3767]),(253724,[13133,3503,4978,7907,10751,5628,6234,4066,9722,5496,10223,6217,12000,6788,9190,8325,9581,11172,15091,14710,3557,6365,5470,8923,5663,7504,7330,4908,2870,6338,12779,7302])]
private def n1_2 : LNR := [(286802,[9598,11404,8229,7609,7743,9370,7528,7025,9834,10079,8695,8013,11803,8814,9483,9709,10762,10000,6812,8369,10873,7254,9387,9300,8801,8675,8759,11723,7323,8810,7072,7946]),(270513,[5117,4692,13355,7580,6541,11324,8610,7258,9756,8877,9896,11875,6539,4241,8451,4621,9810,10254,9290,11168,7022,13616,10688,16003,9167,9380,7012,9006,5033,2214,4456,7661]),(261778,[11787,11248,7028,4636,5441,6940,12296,7060,11463,5107,5317,10073,1707,9621,7942,7579,9446,10284,12349,9931,7712,10293,10437,2790,3543,12064,10313,8048,8512,13030,2977,4804]),(282558,[9329,6621,5642,8298,11072,12434,9698,12386,11514,6699,5245,4371,9308,14721,4722,7453,7829,8002,6804,12212,6722,8630,2455,11576,12183,11153,6455,9592,11106,12221,3966,12139]),(326029,[6936,10053,8355,9326,8666,10544,10890,9011,16214,8791,10167,10068,8200,7259,8337,11782,9991,15451,10856,7702,6498,13158,9123,6106,13602,8103,13439,10210,13117,5937,14690,13447]),(254337,[9284,4965,5210,7681,11625,5589,5467,2203,11597,10129,8658,1566,11688,5566,7984,8757,6387,10649,12259,12365,4665,8200,9348,9808,5273,5855,10336,4176,7042,10710,11389,7906]),(282618,[6563,12803,7780,14014,12115,14625,9573,6711,7044,11492,5014,9022,8994,6462,7506,11972,7727,2160,13043,8662,12584,6752,7664,6463,7654,10714,12602,3597,7568,5754,6677,11307]),(286064,[8450,10560,12465,15903,13546,3760,7407,9434,8559,4581,8585,8663,7546,8521,6785,5382,4807,11035,9620,9552,12364,6266,13493,7168,11318,10230,1981,11373,6298,10718,9325,10369]),(253508,[5754,3014,10010,14162,5436,8891,4056,9669,4604,9982,11204,6972,3764,14924,8552,8125,11900,8937,4362,6862,4867,2082,10019,5419,6340,7480,13829,10937,9749,6982,7973,6651]),(274070,[10223,5923,6585,1215,11349,8407,12089,13884,4590,15151,10553,8932,6229,4806,5253,5637,7911,9663,8562,5503,14638,6063,10078,9021,10243,5497,10727,7475,9123,9569,11127,8044]),(300295,[5459,10592,8813,7678,11801,7775,6130,10650,6716,6466,15660,7879,8496,13904,12596,12001,9409,4373,12176,3013,9492,13593,7671,14704,6661,9920,8009,9750,7471,12248,13226,5963]),(297485,[10367,12469,8137,14839,10068,11871,8716,12897,7648,11671,7884,8289,10705,7679,9646,12577,7003,6674,12312,6866,11113,8315,9193,7428,7966,14696,13349,995,6240,4368,6133,9371])]
private def n1_3 : LNR := [(287600,[10863,9182,8526,7521,9926,9314,8445,6919,8880,10034,9956,10532,10513,9667,8547,9543,10216,10296,6960,9721,9850,7447,6963,7205,8140,9658,8828,12047,6951,8258,6726,9966]),(268101,[5712,7511,15221,4689,7159,11794,6627,8309,9373,9722,8967,10524,8090,8992,3523,4763,8934,7164,7842,14796,6478,13232,12675,12816,11966,8231,6053,7446,5993,3238,4356,5905]),(272914,[4408,11099,7949,4029,5906,6641,9618,9027,6003,11463,8848,8993,14156,12129,15577,6190,7352,8001,6956,8513,6962,9874,12171,3920,10520,4599,6242,4644,10838,8643,7710,13933]),(278837,[8586,7017,3473,8999,13803,11882,12434,10374,10825,8563,5359,2968,6108,13652,9905,4450,9261,7827,3391,9689,6486,10500,4209,12791,8522,12526,6651,6275,11528,10693,7415,12675]),(325914,[9337,11430,11079,9152,10771,12161,11623,7444,15315,7940,6778,9377,5734,8892,9934,11763,9966,12186,11976,9044,5077,11284,10364,7254,12805,5987,12592,12528,13399,5161,15914,11647]),(259409,[9156,8267,7410,4747,11016,6306,6735,2788,9065,8766,6830,5620,13124,6128,8471,9940,8751,11106,12931,10949,1780,3572,8185,13029,5943,6550,10422,4250,5996,12836,11384,7356]),(306252,[6058,7963,14182,6616,9425,9103,5575,11999,8410,5511,14848,9853,8825,14243,12888,9681,7715,4490,12032,6578,12810,11506,5436,11638,3738,10180,11894,10528,9219,13292,12049,7967]),(265275,[16487,5501,9405,5678,5306,8068,7445,11519,11432,12193,5838,10994,5009,7887,6478,11708,11353,6397,7129,4797,14758,6351,7978,10470,6472,3441,4298,2781,7953,8746,12138,9265]),(245130,[4879,3250,9796,14733,5237,6141,6642,8382,3887,9119,8811,7299,4473,13726,8235,9057,9176,10913,4077,4495,5500,2259,11548,5917,7581,7224,13614,10924,8081,6331,8624,5199]),(277899,[11776,12848,12027,14431,12690,863,3059,11082,8207,7040,7578,8067,6164,4571,10302,3159,7433,11225,8587,7776,10259,9086,9796,7826,10959,11804,3279,11143,9110,8472,9134,8146]),(249457,[8249,9073,8130,6261,2913,7091,10265,4490,6594,10478,7044,8636,12349,10198,17089,3602,4235,4955,8506,4634,7518,10704,7463,3770,10870,6425,5867,7183,9330,6841,7593,11101])]
private def n1_4 : LNR := [(297512,[9520,8740,8614,8435,9713,8292,8145,8606,8393,9796,8716,12158,11398,8864,10577,10994,8292,9581,7445,10077,9888,8062,10161,9389,10388,9090,9169,9641,7540,12163,6790,8875]),(285245,[7486,11396,3923,16845,10511,10664,7747,7847,7351,11297,7665,8261,7977,8088,7317,12307,4768,4177,11415,9003,13540,9248,10590,8185,7755,11722,14833,815,9541,4405,7188,11378]),(259088,[7287,9406,6410,6897,7261,4592,10729,5456,7163,9743,7532,9186,14175,12764,13485,4259,4162,6114,11275,7127,5151,10201,11211,4262,8775,4148,6265,10011,10344,3667,6929,13101]),(275974,[8408,9883,6860,8801,12645,10041,13052,11609,6849,6720,1996,8622,7140,14344,8117,2736,11005,8981,3518,11098,4636,4365,2648,15569,10035,10155,8010,6126,11897,11371,8760,9977]),(323426,[8829,12505,9577,9564,7580,11210,9857,10501,16354,10544,12353,11603,8875,7991,7545,12213,9462,13272,12555,5842,2375,9362,5356,7532,14735,9003,10740,9205,16470,7961,11570,10885]),(275955,[7316,8541,6907,3898,11695,11013,13906,9891,890,13083,12927,6395,4973,2935,4850,7885,6326,8727,10670,9471,14488,4668,7424,7726,10957,4802,10206,12720,10598,9918,11105,9044]),(285143,[11297,13775,13611,16142,13617,3445,4091,12147,8164,8151,8449,8414,7728,4527,8574,1876,8824,8975,7103,7467,9870,10546,11457,2840,8628,13345,3068,11162,8249,9897,11802,7902]),(271713,[14280,7778,13141,9347,3508,5525,12763,8656,11826,9276,8291,10604,7065,10609,6199,15150,9907,4902,6499,9369,10558,3930,6245,10394,6702,4762,1578,5745,6456,6548,12849,11251]),(268729,[14127,6633,10048,6256,1761,8079,6837,10130,12825,9494,5357,7166,7305,4792,11545,13033,12073,2260,4968,6798,14982,6065,8604,13376,5535,6907,4242,7923,12042,7028,10650,9888]),(281611,[9640,5409,1858,10053,10820,13336,13117,13129,8125,1975,5903,5708,12635,11369,5470,4573,10049,9921,4692,9512,9781,12127,3653,13097,10349,10520,5967,7977,10701,11716,7800,10629])]
private def n1_5 : LNR := [(281625,[9103,10166,7472,7536,9647,9180,7642,6547,10658,8425,9123,10080,9822,10482,9520,7697,8626,10420,7390,8359,11489,6113,8837,9267,7555,9381,9216,11315,6481,6725,8346,9005]),(264167,[2188,8642,13607,5968,7414,12895,6739,9045,8318,9852,8190,11002,6794,4989,4290,6097,6887,9305,9462,10455,6265,12307,13321,16095,7144,8280,3915,9368,7700,4100,6505,7028]),(271274,[8858,10209,3938,7790,6095,6099,10095,12182,10840,4785,6289,13922,3222,8207,9603,9358,9160,8911,12325,12549,7683,9241,11703,4568,3171,7968,9680,10801,9298,13940,4598,4186]),(254478,[7154,10046,3191,9536,5811,5748,9778,12070,12503,6286,6168,12462,3946,7480,6949,4434,10614,7040,9928,9835,8550,9995,9762,4725,5076,4208,12384,9296,8067,12253,6242,2941]),(280414,[9107,7149,3807,10188,11270,14345,13659,11431,6856,4689,4769,5089,9311,13313,8628,3800,10909,10684,6461,10123,9140,9122,1496,13664,11240,11931,4503,6111,12205,9384,8582,7448]),(262273,[11893,4403,6879,8306,10573,5941,6832,3328,8078,7364,9283,4376,14655,5099,7271,7107,11424,12225,15095,13770,4913,7417,7335,8359,4548,6844,8827,4301,5204,10209,12258,8156]),(286461,[8836,8404,7955,14587,8825,11812,8616,9303,9951,11045,4914,7061,12844,3186,11046,13505,8113,1326,10441,7835,14041,7868,9852,8755,5477,12987,12565,5668,12227,4533,3996,8887]),(268475,[15579,7747,9989,10375,1286,6135,11178,8731,10931,8204,10902,11257,6294,7982,5708,13046,11949,4137,3977,8124,9774,6909,6975,10471,7198,5838,2872,6799,7509,7074,11562,11963]),(283715,[10356,5698,7500,3650,11951,9891,16434,8966,3976,13287,15023,5780,5193,3125,5935,7871,7895,5955,8338,8664,12567,7905,10069,8462,10038,6993,10952,14052,10085,9140,7781,10183])]
private def n1_6 : LNR := [(281119,[8264,10183,6031,7880,8725,8580,6668,7989,8491,9901,9102,11480,9679,8619,9905,9890,7253,9282,4761,9262,9673,7973,8314,9797,9619,8995,9232,11373,7153,9809,9071,8165]),(270324,[3877,3042,14502,6506,10413,13905,7294,10610,10552,10536,7040,13931,7697,7794,4604,6846,6954,9667,6463,7914,5995,12534,15091,11513,6885,9719,5733,5875,3931,6815,7119,8967]),(253374,[6493,10461,4145,8872,4136,5807,11174,12151,12807,4529,6407,11614,3565,8089,7970,8171,11745,8202,9843,8579,7210,10401,9560,2855,1965,7969,10026,9591,6511,12198,5486,4842]),(269748,[9107,11377,8208,7863,6111,9743,9439,11266,5218,7669,11265,10074,17099,10069,15524,2293,7087,6831,8570,6236,5742,10353,10884,4919,9898,1698,7625,6083,10589,5481,4450,10977]),(322559,[7473,9257,8752,5997,6556,14240,7762,9898,15234,7142,8124,7111,8077,7700,12222,12775,12032,14266,12660,9409,6726,8636,11326,6828,13726,11717,8479,13317,14445,5199,15301,10172]),(243655,[8998,4148,5889,5748,9942,7283,4382,3279,5722,7820,9906,8115,13526,3756,6674,9560,9966,13481,11714,12431,4691,6856,4014,6265,3426,10533,6945,3484,8367,9201,10597,6936]),(292997,[14042,12706,15401,13527,12111,3915,9540,10711,5948,6320,6775,6652,7664,6374,11780,8406,3294,15522,8694,8818,11183,7762,10140,7762,10064,12038,3921,8334,7923,10540,8319,6811]),(304350,[6243,7631,15668,7503,8260,3299,7732,8673,6953,6779,10436,9754,9210,15344,10178,11736,8364,3882,11870,7864,10640,15666,4723,12266,9123,10951,13739,9002,9465,13109,12066,6221])]
private def n1_7 : LNR := [(280884,[10612,11418,8540,7922,7699,9899,7229,7292,9644,11028,7825,8863,10238,9996,7073,8026,8108,10681,6517,7616,11050,8306,8166,8298,6177,9470,9104,10688,8457,8425,9000,7517]),(265529,[4339,5019,14594,7276,6815,11580,11303,8304,11396,8806,10528,12019,8149,6898,5388,5005,4622,8258,8208,8460,5055,10902,12749,14254,6454,11460,6447,9057,5485,3605,5375,7719]),(271968,[8587,11033,4650,12229,12205,11408,6238,9356,8500,10984,5438,10904,8703,6502,10405,11376,7773,3290,15510,6047,11805,4695,7660,9710,8922,12284,9469,4409,8298,424,4437,8717]),(285652,[9410,6192,2087,12310,10232,10760,11716,10882,5504,6022,3443,6875,12377,12956,5405,6289,13288,10816,8070,7755,6763,10652,5292,15357,10269,9702,4776,10428,11758,12259,4388,11619]),(318433,[8344,8138,7595,10906,8973,14311,11021,7111,13122,8044,11257,11430,7239,6354,10863,10284,14600,13614,10600,6220,5604,13009,6181,5026,11534,9746,8868,11197,14965,5487,16310,10480]),(281264,[8546,8953,11092,6401,7016,7112,5713,7593,8607,4989,13101,7674,9163,12311,9874,11400,7588,3739,12094,3723,8316,14865,2096,11027,9662,12765,10404,9671,4861,12677,10469,7762]),(291876,[11564,10817,13338,13356,11049,5874,4079,6457,7547,6151,10756,8239,6022,7063,8174,4088,8904,8855,7558,11555,11111,7441,13240,4657,14109,14757,4006,8638,9619,12746,8722,11384])]
private def n1_8 : LNR := [(287711,[9035,11213,7606,8602,9798,9243,7345,8285,10361,11251,10559,8859,9034,9936,10259,8305,7335,10760,6336,9791,10734,7186,8195,8870,6616,9392,8835,11283,7314,8170,8947,8256]),(256687,[9495,2834,4609,7737,9812,6011,4909,4715,8830,5700,10588,7411,14817,3858,9304,7717,11696,10745,12397,14975,4365,5344,6492,9504,4534,8451,7642,5174,6595,8609,13591,8226]),(270999,[8775,11465,8274,4532,5019,5605,12381,7644,2679,12559,6740,9512,14435,13442,13496,5411,5799,6078,9413,10810,7040,12172,13253,5076,10586,5968,4855,7398,11418,4069,10528,4567]),(288519,[9664,6952,4738,9864,12188,9855,12985,12617,7713,5603,2950,4503,10298,14258,5742,5895,10380,11506,6617,10821,9155,12826,2896,14384,8162,11340,6972,9682,12117,8273,7578,9985]),(274543,[10739,5004,6731,3645,10735,8120,13104,12944,3802,9285,13850,6100,9044,1689,5013,9325,6416,7948,6828,9749,11799,8288,8568,7107,13475,6373,10739,13312,8626,9268,6771,10146]),(275212,[11902,10295,12128,7965,5660,5884,10046,10186,10975,8130,9568,7985,5739,8934,6507,16826,12823,8040,4331,8504,12491,7147,9327,11517,6881,1035,1972,4268,8681,7431,9611,12423])]
private def n1_9 : LNR := [(289267,[8919,9916,9586,10344,7063,8445,9804,7289,8326,11684,8372,7004,11068,9609,9968,10415,10893,9362,8362,8422,8486,8467,7515,8527,9132,9768,8408,12470,6692,8275,8843,7833]),(260721,[6447,13445,4138,6035,3064,5517,12530,11221,10106,4745,5239,9086,1523,6308,12365,11782,8755,8837,8290,10948,7308,11113,8965,4807,5603,11246,11814,7952,5466,15118,4726,6222]),(262101,[8361,12102,1510,7503,5539,5895,11546,8856,13654,5059,6221,8252,5352,8299,6725,6864,11909,5448,9411,8558,8238,11797,13371,2576,8847,8946,10741,9152,3987,14913,6460,6009]),(327764,[10322,9335,10622,7925,8622,10396,12123,6200,14420,6826,9510,12366,7173,7756,9929,11663,8845,15769,9999,7250,5134,11010,11436,6976,13066,11601,14582,8846,14678,6331,14826,12227]),(233284,[6187,2748,6677,11873,8406,8346,3182,6846,4161,9421,7283,6716,3095,12149,7058,10353,7213,10296,1834,5832,5438,6121,10818,6769,7935,6227,13764,8762,9691,6352,7220,4511])]
private def n1_10 : LNR := [(264840,[8237,9150,9549,6883,10887,9123,9156,7839,8695,5997,6700,7891,9765,9167,7960,9543,7646,8583,5991,7353,9455,8419,6260,8105,9076,8728,9844,9772,5896,6008,9488,7674]),(280271,[5532,5050,15440,8321,8199,10521,9453,6727,11718,10710,10304,11479,4866,5193,8771,5334,9307,10888,8262,11482,5934,13397,11952,16195,10740,8546,8142,8649,2293,4967,1206,10693]),(269984,[5242,9553,10658,4523,4981,4636,8639,7532,6144,9960,8336,12036,13266,13516,13402,3486,5167,7994,8312,11057,10226,11641,8552,3104,11923,4665,8369,3136,11616,6135,8028,14149]),(282702,[12262,14950,12762,14058,12713,5044,7423,5091,7510,5634,6992,11719,6122,5699,7484,2620,5231,8701,6623,7788,6922,3352,11179,11146,12460,10739,5803,9213,11891,12447,11339,9785])]
private def n1_11 : LNR := [(282429,[10340,11730,7210,8727,8463,10835,6862,9266,8299,9798,9297,6556,9067,8025,11439,9995,8444,9833,8001,9598,7951,7485,8043,10000,9011,6353,8128,11262,7199,9316,7990,7906]),(305747,[7951,11882,7349,17399,11111,14258,7963,7517,7056,10834,7118,10308,11038,6572,7303,11714,8664,1204,12314,12263,11886,9069,11863,9213,11512,9636,15362,2539,8911,6948,6381,10609]),(289640,[6155,8160,10975,6440,7749,6460,3640,9846,11499,8521,17402,9215,10279,11613,6586,12327,4900,4600,11225,6529,7123,11551,4226,12325,11803,11514,9959,8257,11682,14107,9449,3523])]
private def n1_12 : LNR := [(276952,[7498,8646,8009,9451,9634,9800,8013,5001,9373,11430,9288,8354,9847,9823,7250,8825,7077,9544,6225,8400,10986,8021,7857,7292,6703,9902,8065,10934,8721,8666,9788,8529]),(313672,[8479,5273,10966,8110,10315,15302,8840,12945,12407,10957,5120,11185,8338,7503,9341,11871,8967,13299,12598,4676,4345,9536,10175,4299,12451,7754,9062,10877,13012,8872,17235,9562])]
private def n1_13 : LNR := [(276715,[8427,10922,9798,6852,7448,9320,6800,8328,7148,9482,7095,8751,11188,9105,6597,9497,9863,10199,9009,8637,8679,6889,6910,8359,7982,9545,8803,12197,7486,8653,7000,9746])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 67108864 8701 2422636832 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 67108864 8701 2422636832 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 67108864 8701 2422636832 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,4,5,6,7,8,11,12,13,15,20]
private def cSh2 : LNN := [[11,0,1,1,0,2,3,4,5,8,9,10,7,2],[0,11,0,1,1,6,2,3,4,7,8,9,8,3],[1,0,11,0,1,5,6,2,3,11,7,8,9,4],[1,1,0,11,0,4,5,6,2,10,11,7,10,5],[0,1,1,0,11,3,4,5,6,9,10,11,11,6],[2,6,5,4,3,11,0,1,1,3,4,5,7,7],[3,2,6,5,4,0,11,0,1,2,3,4,11,8],[4,3,2,6,5,1,0,11,0,6,2,3,10,9],[5,4,3,2,6,1,1,0,11,5,6,2,9,10],[8,7,11,10,9,3,2,6,5,11,0,1,6,11],[9,8,7,11,10,4,3,2,6,0,11,0,5,10],[10,9,8,7,11,5,4,3,2,1,0,11,4,9],[7,8,9,10,11,7,11,10,9,6,5,4,11,2],[2,3,4,5,6,7,8,9,10,11,10,9,2,11]]
private def cU2 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(3,9,11,20000),(2,9,11,20000),(5,12,13,20000),(5,12,13,20000),(7,11,12,20000),(7,11,12,20000),(8,10,12,20000),(8,10,12,20000),(5,12,13,20000),(1,9,12,20000),(2,10,12,20000),(3,11,12,20000),(3,11,12,20000),(2,10,12,20000),(1,9,12,20000),(5,12,13,20000),(2,9,11,20000),(2,9,11,20000),(1,9,12,20000),(1,9,12,20000),(8,10,12,20000),(2,10,12,20000),(2,10,12,20000),(8,10,12,20000),(3,9,11,20000),(3,9,11,20000),(7,11,12,20000),(3,11,12,20000),(3,11,12,20000),(7,11,12,20000)],[(3,9,11,20000),(4,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,9,13,20000),(6,10,13,20000),(7,11,13,20000),(5,9,13,20000),(7,11,13,20000),(6,10,13,20000),(5,9,12,20000),(5,9,12,20000),(3,9,11,20000),(3,9,11,20000),(5,9,13,20000),(5,9,12,20000),(5,9,12,20000),(5,9,13,20000),(6,10,13,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(6,10,13,20000),(4,9,11,20000),(4,9,11,20000),(7,11,13,20000),(2,11,12,20000),(2,11,12,20000),(7,11,13,20000)],[(4,9,11,20000),(4,9,11,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(4,9,11,20000),(4,9,11,20000)],[(6,10,12,20000),(6,10,12,20000),(6,10,12,20000),(6,10,12,20000)],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(115351,[4384,3910,4027,4522,4591,4996,3810,5379,4548,3233,3385,4722,3999,4093,4493,4922,5336,4238,4748,4033,4698,4895,4974,4620,3811,4984]),(102617,[6520,3692,2921,5427,4898,2960,3862,5620,6017,4219,2622,3203,5101,3568,2839,4919,2221,5465,3709,4026,2731,3115,3388,3973,2845,2756]),(104346,[5041,2370,4352,3274,1900,3751,5235,3840,5895,4035,5048,3218,2869,3740,6247,4707,5537,3667,2877,4415,3337,4312,2638,1829,4374,5838]),(103746,[5168,2570,4615,3410,2616,3572,4233,3198,5829,3075,5849,4210,3219,2970,5517,4273,5618,4134,2371,5295,3615,4440,2377,1796,3839,5937]),(105631,[7002,3463,3787,5147,4768,3580,3721,6173,5330,4236,3303,4244,4832,4086,2503,4557,1722,5507,3217,4535,2280,4487,3104,4221,3008,2818]),(121709,[1628,6175,5847,4473,5646,3287,3443,4381,5863,6853,3963,5396,3651,4811,5536,5984,4729,5265,3860,6781,3596,4407,3586,4492,3916,4140]),(114295,[4894,4549,5115,4413,5760,4247,4570,3658,3796,3777,6254,3528,2435,5066,2018,5976,5335,4479,2670,3630,5205,4993,5610,4075,6383,1859]),(107274,[3621,2266,3514,3234,4683,5892,2358,3808,3104,5560,5441,3167,4153,6087,4520,4781,1873,2960,2986,4644,4991,3347,5313,5607,3414,5950]),(107260,[3626,3728,5726,3359,4453,4287,4802,2396,4622,5202,3029,5622,5201,3459,2471,2420,3711,5407,4421,2595,3139,4217,7336,2275,3932,5824]),(116458,[4403,4529,4284,7400,5009,4884,5222,4685,3430,6501,6612,4565,2383,1552,4852,2653,3526,3555,6101,3431,4478,4937,3741,4947,3959,4819]),(97764,[1469,6347,6383,4804,3444,4066,3651,5420,2977,1981,3215,1623,3371,3914,3114,2692,3567,3356,3041,3811,3985,4262,3013,4776,4600,4882]),(111750,[4537,4277,4687,2047,4417,4761,4786,5571,3534,5823,3485,3421,8484,2631,4839,3037,5291,2229,3742,4670,7181,4944,3894,3407,4148,1907]),(116908,[4563,5955,4045,3697,4666,5397,6065,4396,3260,2104,6985,5435,6661,6247,4923,5162,4859,4510,5999,3201,2723,1503,3088,3885,3317,4262]),(116066,[2284,6080,4181,4242,3715,4051,4109,4702,5508,6774,3697,5773,2844,5092,5065,4409,5457,5320,3689,7513,3265,2554,5330,4709,2683,3020])]
private def n2_1 : LNR := [(113453,[4449,3196,4337,4462,4523,4694,4153,4957,4242,3648,3237,5275,4229,4681,4453,4252,5419,4451,3995,3550,4516,4858,4780,4841,3459,4796]),(105799,[6184,3243,3354,6527,3581,3465,4109,5283,5715,4690,3427,2735,5456,4285,1612,5417,2515,5085,3951,5127,2651,3765,3664,4665,2067,3226]),(101045,[4331,2011,4099,2722,1888,4237,5236,4142,4995,3402,5453,3627,2309,3258,5241,4935,5123,4739,2619,4999,4095,4132,2002,1628,4258,5564]),(107259,[5055,3001,4964,3370,2662,3931,5036,3324,5761,4057,5223,3683,2689,3841,5752,5271,4996,4118,3033,4549,4146,5161,1288,1823,4118,6407]),(98038,[3066,3737,3281,3888,4054,2522,4000,873,3972,1852,3175,5534,3160,2483,5443,5909,2522,3250,5195,3773,4735,5024,4294,5704,4290,2302]),(124606,[1588,6519,5073,5095,5071,4416,4570,5014,5747,6615,3177,5658,4933,5005,5763,6427,3334,5152,2922,5532,4617,4503,4204,4482,4838,4351]),(116807,[4394,4803,4211,4544,5141,6165,4127,3507,5384,3553,5968,2628,2838,5465,2398,4987,5509,5272,3768,3820,5009,5757,6348,3758,5985,1468]),(109670,[4196,2272,4125,2311,4785,4506,2767,4819,3040,5083,6093,2495,4100,5995,5429,4034,1991,2714,3725,5336,3453,3877,6132,5985,4151,6256]),(111660,[4015,6429,3577,3783,5291,5437,3670,4687,3506,2170,6812,5886,5825,5508,4793,5343,5213,4037,5890,3129,2785,1689,2882,2687,2773,3843]),(114418,[4206,4140,3420,6895,5493,5408,4872,5231,3861,6700,6093,3959,2411,514,5573,2783,4470,4266,5525,2778,4473,3836,4061,5182,4097,4171]),(102252,[3178,6527,7038,4882,3564,4542,4074,5377,3956,1572,2411,2152,3340,4835,3418,1078,4069,2978,2603,4889,4418,2574,2955,5869,5022,4931]),(117321,[5584,3883,4643,7783,5206,5110,5268,4877,3708,6533,6622,5121,2104,1224,5312,1916,4003,3555,5573,3444,4835,3596,4209,4799,4165,4248]),(117142,[6162,4935,4895,4154,5591,3930,5184,3313,4878,4440,6086,3251,2729,6591,2847,4806,5804,4036,2439,2977,4768,5008,6272,4249,6428,1369])]
private def n2_2 : LNR := [(115229,[4701,3748,3923,4294,4753,4148,4348,5351,4293,3437,3452,4797,3706,4560,3961,4792,5102,4299,4973,4497,5529,4058,4746,4389,4170,5202]),(107956,[6819,3314,3980,5396,4508,4082,4295,6263,5686,4597,3133,3946,5217,4054,2108,4656,2058,5266,3649,4590,2441,4314,2608,4537,3455,2984]),(104772,[4819,2516,4323,3568,2831,3952,5072,3499,5894,3385,5419,3105,3164,3191,6101,4788,5563,4487,2465,4017,3934,4497,2147,2237,3881,5917]),(108963,[3333,3738,5289,3794,4463,4545,5902,2532,4210,5015,2740,4807,4969,4059,3092,3130,3390,6216,4472,2881,3380,4344,7300,1819,4004,5539]),(104461,[2850,3431,4670,3515,3698,4159,3689,2357,5692,1830,3519,4368,3595,3235,5497,5066,2038,3969,7087,4030,4557,5295,4464,5595,4195,2060]),(121081,[1890,5699,4855,3325,5803,3902,4453,4762,5677,6196,3848,4793,4148,4066,5507,5192,5206,6062,3834,7288,3104,3464,4014,5440,4612,3941]),(112033,[4753,4552,4313,3609,5178,5697,5513,3457,3968,4277,5903,3251,2305,4689,1925,6063,6078,3787,3097,3224,3932,5015,5257,4661,5827,1702]),(106106,[4777,3882,3119,4697,3283,4901,1926,2851,1285,5145,2247,3580,4957,3998,4839,4361,6054,6203,4536,3983,3915,4105,2667,4490,6369,3936]),(113063,[4019,5491,4159,4293,3979,5510,5087,5066,3336,3100,5959,5518,5983,6136,5297,4776,4819,3722,6195,3219,2428,1800,3531,2921,3228,3491]),(114844,[5643,4695,4438,7156,5163,3911,3866,5511,3710,6166,6167,4844,1683,1325,6253,1785,3861,3967,5192,3303,4208,4218,5140,4736,3937,3966]),(101325,[2308,6336,6406,5371,3649,4283,4340,4851,3438,1827,3105,2099,3378,4700,3012,1964,3893,3055,2631,4251,4558,3979,2874,5286,4444,5287]),(111391,[4419,2955,3384,2746,5339,6178,2448,3339,3498,4785,6364,3800,4441,5315,4465,4461,1765,3213,3010,5054,4442,4077,4800,6338,3921,6834])]
private def n2_3 : LNR := [(116484,[4978,4360,4144,4216,4146,4351,4498,5122,4504,3401,3432,5053,3916,4534,3986,4626,5169,4177,4774,4384,5254,4225,4738,5007,4030,5459]),(104758,[6908,3987,3417,5139,4623,3749,4006,5358,5888,4400,2999,3791,5012,3954,1782,4471,2089,5303,3878,4841,2900,3557,2569,4272,2938,2927]),(109393,[4697,2136,4282,3209,4983,4834,2489,3208,3134,5611,5563,3034,4520,6156,4344,5063,1929,2600,3765,5410,4524,3049,5413,5450,3679,6311]),(106316,[3592,3226,6453,2891,5119,3811,4827,3061,3952,5226,2514,4526,4936,3513,3241,3591,4071,5993,4435,1923,2879,3958,6852,2505,3561,5660]),(102673,[3408,2273,5278,3758,3332,3456,4309,2496,4487,2222,3116,5128,4123,2915,5963,5109,2656,3173,5965,4302,4082,4349,4702,5863,4608,1600]),(120515,[2285,6035,4872,3707,5495,4084,5212,4529,5697,6756,3065,4840,4189,4449,5966,5682,4897,4922,3419,6739,3371,2851,3722,5011,4761,3959]),(113925,[4967,5156,4845,2899,4351,5000,4593,5184,3396,4980,4127,3311,7354,2512,4816,3304,4689,2581,3825,5724,6857,5937,4677,2873,3412,2555]),(110585,[5495,4839,3047,5249,2713,4934,2003,2343,1637,4895,2442,4020,4474,5080,5318,4123,5072,6360,5022,4763,3942,5214,3303,3807,6339,4151]),(114123,[4201,6657,3483,5336,5127,5745,4852,4054,3271,1956,6773,6011,6298,5709,5307,5226,4230,3548,5297,2755,2009,3155,3588,2946,2407,4182]),(113107,[3923,4662,3036,2296,4258,3604,5996,5232,3791,5164,4673,3110,7154,4334,5212,2581,4288,3857,3740,4151,7676,6514,4324,3684,3120,2727]),(105192,[2511,3704,5111,3123,5264,4053,5452,3174,3863,4885,3028,4917,5224,2485,2269,3417,3725,6270,4231,1889,3531,3689,5979,2774,4502,6122])]
private def n2_4 : LNR := [(116197,[4926,3679,4229,4448,4656,4548,4252,5300,4398,3374,3239,4958,3937,4540,4181,4610,5360,4077,4820,4550,5173,4192,4777,4651,4189,5133]),(117980,[5259,4572,5363,3864,5136,5217,4639,3584,4816,4254,6490,3084,2552,5700,2401,5877,5560,4553,3678,3432,4496,5621,5704,4265,6154,1709]),(106077,[4381,2960,3479,3055,4808,5250,3224,3065,2868,5374,5145,2519,3814,5873,4468,5114,2079,2605,3138,4962,4873,2863,5487,5826,2849,5998]),(106875,[3392,3531,6060,3390,3860,4272,5679,2942,3414,5201,2816,4756,4681,3804,2692,3648,3828,6084,4588,2674,3274,3955,6807,2491,3475,5561]),(102551,[3680,2708,4971,4112,2735,3588,4381,2089,4745,2473,2919,5516,4125,3218,5865,4976,2310,2798,5575,4428,4577,4155,4626,5313,5139,1529]),(100410,[2394,5714,6599,5388,3610,3871,2665,5910,3761,2054,3478,2748,3277,4895,3831,1456,3587,2701,3102,4078,3380,4040,3933,4108,5339,4491]),(111088,[4791,5340,4649,2162,4525,3345,3748,5423,3144,5173,4294,3565,6741,3169,4997,3762,4505,2850,4062,4575,6386,6871,4694,2855,2614,2848]),(105857,[4602,4236,2008,5466,3672,4226,1381,2307,1384,4897,2486,3004,5551,3990,4811,4623,6464,6464,4878,3673,3450,4285,2913,4763,6272,4051]),(110623,[5679,6390,1071,4049,2368,5394,2791,2544,2807,4233,3089,4541,4817,3655,4615,3119,4943,5755,4114,4762,3098,5184,4189,5118,7045,5253]),(100376,[3540,2592,4627,3093,2332,4003,5066,2566,4730,3539,2583,5837,3801,3479,5606,4527,2924,2499,5984,3158,4177,3787,3596,6296,4516,1518])]
private def n2_5 : LNR := [(114565,[4133,4204,3615,5028,4047,3915,4590,5410,4332,3789,3585,4786,3977,4660,3791,4916,4821,3293,4926,4518,5107,4321,4935,3976,4733,5157]),(101400,[5431,2673,2792,5053,5150,3886,4432,6411,4517,4588,3199,3846,4683,4174,1636,4169,1811,4761,3846,5107,1708,4736,2724,3814,3691,2562]),(104589,[4000,1893,3982,3435,2587,4520,5167,4389,5484,3802,5757,3842,2964,3207,6040,4738,4544,4565,2436,4373,4090,4391,2187,1416,5135,5645]),(103181,[4482,2477,3486,3479,2645,4506,4094,3852,6179,4026,5271,4589,3073,3672,5825,4623,5168,3862,1978,3426,3968,4881,2037,1623,4217,5742]),(114893,[5246,4116,4983,4602,4813,4856,5629,2746,5000,4686,6195,4132,2676,6119,2158,4082,6296,4061,2972,3278,5300,4047,4879,4684,5656,1681]),(106500,[4272,2753,4045,4109,4313,4399,2527,2881,2910,5522,6047,3451,4931,5570,3669,4424,3013,1834,2803,4695,4157,3107,5265,6166,3210,6427]),(111699,[2854,2815,6110,4371,4549,3352,5197,3612,4664,3897,3856,4391,6024,3053,2905,3452,3966,7325,4111,2914,3726,4162,7653,3034,4015,5691]),(104262,[3824,5207,2967,3485,4169,4692,3568,5378,2804,2245,5876,5382,4653,5301,4773,4191,5815,4713,4801,4113,2361,1082,4650,3455,2046,2711]),(113039,[5026,5907,3838,3696,6143,5310,4012,4825,3414,1762,5918,5607,5434,5843,5895,4487,4153,4602,5984,3229,2951,2037,3832,2242,3152,3740])]
private def n2_6 : LNR := [(113825,[4362,3789,3604,4693,4765,4941,4489,4691,4523,3603,3172,5043,4195,4582,4004,4506,5588,3097,4643,4184,4343,4624,4602,4582,4187,5013]),(102530,[5621,3327,2355,5363,4784,3609,5144,5520,5180,4346,3190,2887,5165,4132,1831,4823,2491,5202,3930,4808,1965,4532,2599,4376,2568,2782]),(105741,[4145,2063,4096,3991,1700,4602,4398,4052,5991,4251,5709,4030,3462,3345,5560,5454,5331,4469,2426,3947,4158,4474,2206,1745,4338,5798]),(122794,[1543,5349,4811,5037,5713,3151,4867,4228,5716,5938,3852,5819,4475,4535,5654,4931,4826,5691,3151,8059,4323,3062,4461,4894,4572,4136]),(115465,[5072,4398,4700,4900,5027,4503,5922,3013,4457,4268,6259,3515,2899,6103,2669,4419,5564,4211,2429,3397,5312,4726,6014,4054,6372,1262]),(113608,[4653,3622,2634,2240,4245,5821,2762,4348,3564,4569,6562,2502,4648,5104,4732,4329,1962,3443,3505,5545,3536,4665,6134,6954,4447,7082]),(113097,[5957,4491,3966,5427,2918,4467,1822,1681,1448,4900,2559,4616,5316,5340,4862,3535,5644,7051,4788,4877,4289,5500,2620,4862,5646,4515]),(114591,[5288,4752,3762,7235,5289,3808,4272,4978,4479,6083,5973,3713,3141,1145,6406,3052,4711,4055,4897,1650,4039,3631,4392,5671,3902,4267])]
private def n2_7 : LNR := [(112588,[4312,3854,3355,4062,4544,4003,4412,5440,4053,3266,3443,4799,4051,4247,3841,4695,5389,3814,4433,4265,4636,4329,4868,4685,4562,5230]),(105115,[6584,3417,3272,5871,4128,3362,5065,5800,5053,4606,2572,3949,4916,4856,2694,4639,1930,4949,2636,4464,2373,4820,3295,4411,2681,2772]),(98521,[3174,3435,3438,3303,3481,3347,4091,1680,4876,2444,3121,5742,3923,2779,5643,4823,2014,2309,5051,3713,4127,4665,4548,5710,5081,2003]),(122008,[1322,5580,4601,4413,6046,2875,4654,4286,6145,6580,3714,4920,4737,5274,5680,5079,5130,4737,3942,6827,2930,4320,4218,4707,5138,4153]),(119150,[5937,4952,5593,3171,4564,4901,4832,4077,4839,4653,6565,3850,2487,6027,2801,5632,6058,4830,3216,2250,4639,4736,5029,5802,6305,1404]),(112449,[4647,4976,4304,2832,3851,4477,3859,5422,4614,5825,4388,3591,7664,2873,3893,2924,5288,2426,4611,4428,7517,5298,3846,3457,3097,2341]),(98163,[2256,6740,6268,5040,3287,3962,4179,4233,3776,2463,3361,2030,2700,4925,3021,2633,4102,3244,3077,3586,4728,3459,2207,5022,3014,4850])]
private def n2_8 : LNR := [(114951,[4506,4050,3689,4720,4244,3715,4379,4810,4727,3493,3404,4468,4518,4749,3786,4441,5475,3422,4650,4840,4998,4599,4915,4506,4613,5234]),(105802,[3327,3893,4781,3455,5094,3495,5180,2008,4183,4869,3216,4192,5333,3613,2928,2613,4052,5817,4700,2657,2594,4895,7209,2393,3520,5785]),(105471,[2891,2760,4258,3263,3569,3166,4605,2285,4659,1994,4314,5589,4407,2999,5528,4968,2606,3702,6113,3989,3973,5325,4187,6666,5143,2512]),(119442,[2015,7195,4162,3998,6105,3408,5406,4060,5574,6933,2907,5070,3193,4587,5325,6972,4044,4868,3618,5645,4192,3111,3488,4683,4337,4546]),(101888,[1356,5840,6010,4544,4143,4953,2537,5793,4856,2313,3599,2429,3163,5086,3336,1570,3423,4076,4327,2581,4182,4591,2363,4816,4882,5119]),(108413,[4387,5153,4915,2246,3734,3867,4117,5171,2635,5347,4754,4273,6904,2427,3965,3922,4723,2938,3175,5101,7148,5428,3587,3070,2914,2512])]
private def n2_9 : LNR := [(114804,[4382,3985,3066,4253,4175,3956,4667,5340,4847,3853,3774,4039,4153,4881,4309,4303,4564,4031,5433,4197,5144,4106,4958,4130,5199,5059]),(108713,[6475,3619,3468,4594,5713,3948,4837,5461,5692,4279,3467,3901,5025,4897,2123,3554,1762,5515,3966,4648,2901,4916,1734,5213,3549,3456]),(103962,[5752,2416,4595,3387,2717,4365,5140,3679,5791,3349,4485,3050,2391,3293,6485,5257,5658,3531,2790,4892,3047,4936,2454,1290,3401,5811]),(100035,[3708,3788,3416,3870,3944,2081,3383,2081,5832,2231,3566,4550,3902,2402,5857,5570,2961,4181,4550,2578,5189,3601,4336,6673,3623,2162]),(107695,[5493,5105,2800,5669,2671,4139,2780,1858,514,4684,2230,4546,4457,4615,4552,4225,5100,5822,4464,4858,4300,4761,3334,4345,5679,4694])]
private def n2_10 : LNR := [(113348,[4465,3723,3768,4397,4678,3734,4339,4953,4620,3709,3571,4248,4230,4461,3714,4503,4880,3703,5319,4343,5626,3673,4345,4035,5063,5248]),(105178,[6051,2511,2701,5160,4885,4009,5439,5470,4869,4829,2349,4655,4173,6291,2322,2780,2511,4769,4251,5102,2499,5339,2220,4557,2676,2760]),(106797,[4454,3225,6437,2831,4377,4407,5090,2813,4495,5042,2298,5082,4628,3380,2910,3114,4475,6058,4030,1842,3365,3626,6761,3159,3100,5798]),(115936,[4235,5674,4597,3087,3376,3371,4564,6551,3096,5235,4319,4289,6679,3862,5297,4364,3305,3958,3609,3859,7264,6628,5266,3621,2736,3094])]
private def n2_11 : LNR := [(108155,[3850,4189,3736,4295,3695,3059,3882,4126,4378,4364,4896,5128,4129,4332,2898,4075,4439,3118,4699,4550,4540,4172,4063,3584,5134,4824]),(112463,[4739,2508,4029,4238,3423,5356,3182,3325,3466,5550,5782,2766,4997,5763,4355,5284,2385,2847,3532,5942,4769,3431,5897,6332,2326,6239]),(103156,[1192,5851,5143,4846,3686,6257,3002,4714,5298,1949,3594,1784,2861,4651,3189,1732,3481,4492,4531,4236,5535,5282,3203,4198,4256,4193])]
private def n2_12 : LNR := [(109782,[4183,4500,3782,4009,4073,2923,4329,4973,3606,4646,3750,4490,3470,4438,3576,5187,3999,3978,5265,4263,5033,3815,4125,3659,4621,5089]),(124777,[1867,5519,5586,5414,5838,3069,4247,4147,5855,5993,4096,5606,5002,4778,5564,4470,4912,4243,4007,8237,2761,4326,5214,4357,5344,4325])]
private def n2_13 : LNR := [(115911,[4921,4358,4159,3698,3660,3738,4349,4914,5000,3640,4491,4428,4294,4084,3539,4617,5335,4427,5382,4590,4805,4147,4256,5064,4609,5406])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 9437184 4242 467858664 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 9437184 4242 467858664 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 9437184 4242 467858664 cN2 5 9 = true := by decide
private def cP3 : List Nat := [1,2,3,4,6,7,8,9,11,12,13,15,16,20]
private def cSh3 : LNN := [[11,0,1,1,2,3,4,5,7,8,9,8,7,3],[0,11,0,1,6,2,3,4,11,7,8,9,8,4],[1,0,11,0,5,6,2,3,10,11,7,10,9,5],[1,1,0,11,4,5,6,2,9,10,11,11,10,6],[2,6,5,4,11,0,1,1,2,3,4,11,7,8],[3,2,6,5,0,11,0,1,6,2,3,10,11,9],[4,3,2,6,1,0,11,0,5,6,2,9,10,10],[5,4,3,2,1,1,0,11,4,5,6,8,9,11],[7,11,10,9,2,6,5,4,11,0,1,6,2,11],[8,7,11,10,3,2,6,5,0,11,0,5,6,10],[9,8,7,11,4,3,2,6,1,0,11,4,5,9],[8,9,10,11,11,10,9,8,6,5,4,11,0,2],[7,8,9,10,7,11,10,9,2,6,5,0,11,6],[3,4,5,6,8,9,10,11,11,10,9,2,6,11]]
private def cU3 : LU1 := [[(1,6,7,20000),(1,6,7,20000),(2,5,7,20000),(2,8,10,20000),(3,8,10,20000),(2,8,10,20000),(3,8,10,20000),(2,5,7,20000),(4,8,12,20000),(4,11,13,20000),(4,8,12,20000),(4,11,13,20000),(2,5,7,20000),(2,5,7,20000),(1,6,13,20000),(4,9,13,20000),(5,10,13,20000),(5,10,13,20000),(4,9,13,20000),(1,6,13,20000),(1,6,7,20000),(1,6,7,20000),(1,6,13,20000),(6,7,8,20000),(6,7,8,20000),(1,6,13,20000),(6,7,8,20000),(7,9,11,20000),(7,9,11,20000),(6,7,8,20000),(2,8,10,20000),(2,8,10,20000),(4,8,12,20000),(1,9,12,20000),(2,10,12,20000),(2,10,12,20000),(1,9,12,20000),(4,8,12,20000),(4,11,13,20000),(4,9,13,20000),(7,9,11,20000),(1,9,12,20000),(1,9,12,20000),(4,11,13,20000),(7,9,11,20000),(4,9,13,20000),(3,8,10,20000),(3,8,10,20000),(5,10,13,20000),(2,10,12,20000),(2,10,12,20000),(5,10,13,20000)],[(3,8,10,20000),(3,8,10,20000),(4,9,12,20000),(4,12,13,20000),(4,9,12,20000),(4,12,13,20000),(4,9,12,20000),(4,9,12,20000),(4,12,13,20000),(4,12,13,20000),(3,8,10,20000),(3,8,10,20000)],[(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000)],[],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(268929,[9054,10369,10622,9978,8447,10018,12722,9226,7029,9977,10877,11506,7726,9047,9859,12307,11469,12386,9879,12151,11719,12422,8800,9974,12405,8960]),(258985,[16211,6487,11035,4645,9368,6018,3463,2712,13504,11247,13932,8268,8323,12137,6417,13294,14420,9831,11488,13553,4397,9424,12905,10752,13869,11285]),(269321,[9949,19553,7407,13075,12839,7091,4931,7809,13060,10185,6548,15618,11659,11185,9913,8017,8849,11198,7984,15535,11317,8003,9322,15070,10529,2675]),(268900,[7931,18282,8230,12549,10567,8193,9325,10983,14541,6075,7572,9817,10477,16264,10880,8803,8439,12041,9014,16440,13160,4388,5274,15893,9248,4514]),(220029,[2581,9144,14276,7631,14265,9373,6766,10654,6816,5559,9759,7987,5206,4087,12707,4640,10185,9283,9729,1881,4577,5723,9071,10803,15850,11476]),(280523,[8258,10545,10240,8529,9849,11990,11472,12470,13242,3461,13721,13698,15290,2565,11856,12346,4395,13138,6447,13962,7321,13894,14071,13361,6583,17819]),(285435,[11234,5224,8319,11521,10348,16203,4070,13259,12600,11957,12273,10962,5125,12434,17175,5339,11813,13128,14562,16105,15133,11141,8212,5802,7819,13677]),(245326,[10182,7348,7617,10225,5812,9872,7794,12494,12374,19039,9564,6505,12703,3817,10634,16807,6568,4368,13010,8084,11742,9363,2660,10448,8913,7383]),(271047,[11648,9881,7472,2344,12733,13874,12426,7175,3398,14956,4760,12079,11740,16623,10520,8133,3615,10899,11736,8119,13283,11627,13552,15560,9226,13668]),(294354,[13136,4231,14204,15478,10378,12660,13814,10793,11009,13072,14902,6513,16231,10601,10525,5802,12651,13670,4796,8658,17274,7126,16743,13075,13070,3942]),(276165,[8662,10993,7614,13409,12278,5247,12443,14284,15560,11775,7196,9873,7488,8938,403,9943,16284,12706,14647,4554,13774,12668,10041,12121,7987,15277]),(300647,[8976,5580,16040,17499,10773,11401,12678,5671,11754,13938,11417,11628,17540,11671,15626,10768,14468,11536,5379,8763,11436,8696,12130,14794,11174,9311]),(265687,[8414,14126,6524,2882,4536,12364,12993,7820,4805,13878,11028,9745,13537,17503,12086,5739,8820,9712,12660,8089,13139,9173,13160,12630,6875,13449]),(282915,[7411,11280,13747,3889,10819,10496,11893,17798,14487,7053,13442,8007,13735,7012,10845,15060,4522,15138,7489,14953,10936,10461,15062,7792,6553,13035])]
private def n3_1 : LNR := [(265138,[9493,12609,10371,12289,8988,11417,11700,7331,8844,10100,10653,10568,10524,8034,9285,10063,11601,11281,11594,11690,10599,6784,11778,7803,8855,10884]),(240125,[15276,5254,7272,4614,9643,8681,7181,5385,12281,5947,16347,8281,9952,12838,4871,10317,14132,6464,6907,13101,8584,6766,9027,11702,9237,10065]),(260435,[9431,14762,9778,12423,9609,7532,9139,8794,13243,4656,5117,14409,7922,12039,9750,11185,6928,13905,8927,14158,12007,8446,4761,14799,13400,3315]),(245779,[12010,6094,10468,11178,11361,5793,12357,11317,6229,8209,7502,7413,15864,11783,12397,7723,11762,12958,12681,9329,4040,14418,8771,7039,1942,5141]),(242516,[2445,12162,11292,3676,14116,9509,11991,12117,8136,8830,12286,8391,8692,6250,11608,4279,12182,7966,10350,7390,7425,8927,6834,8530,17435,9697]),(279870,[7661,11846,13545,6154,11413,10629,7523,14431,13908,6443,13431,9198,15502,4396,9287,14283,4507,12981,8593,14341,12216,13140,12453,11442,6125,14422]),(296196,[12136,6452,6452,11791,13937,12625,7188,13582,13140,13308,12331,10385,6197,12386,17852,6745,10690,12237,14386,17260,14555,10119,9752,7014,9866,13810]),(293416,[12860,16431,9953,10371,12795,11668,11236,7904,11985,6095,10960,9921,10294,12671,14831,16239,12545,4233,11392,6471,13530,16962,13183,5095,13685,10106]),(269508,[10602,12507,8917,3117,5680,12831,12136,6767,2697,12669,7005,11198,12416,16830,12500,7708,6036,11789,10818,8295,13251,11642,12281,15916,9059,14841]),(294842,[7836,3281,15768,13668,13577,11846,12425,8510,12777,13195,10788,8866,15536,11576,11403,10277,12490,15414,5922,7166,15568,8313,14908,14212,12863,6657]),(279888,[6770,10073,8177,14677,8193,6690,12393,13789,13711,10924,10744,10488,6181,12357,4718,10245,14906,10037,15106,5078,13130,12646,10487,16104,6449,15815]),(298513,[11017,6001,14418,13998,9419,14676,13672,11960,10859,13017,12581,6966,15378,10968,9754,7418,14210,12585,5927,9289,15428,10464,13969,14291,15219,5029]),(276998,[8897,5025,7317,11287,9700,15963,4670,12986,11075,10722,11376,15128,4299,12441,16888,6522,11713,12477,12671,14633,13067,11619,9546,6149,10244,10583])]
private def n3_2 : LNR := [(262514,[9913,10045,11150,10710,10428,13106,13759,7571,10241,10837,7977,10623,9609,8164,7880,9298,10489,10431,10421,12697,10068,9235,10127,7345,10400,9990]),(250964,[16581,6496,10170,3637,9282,10119,5159,7030,12911,7421,11371,11549,10403,11094,6559,13534,17229,7587,7351,10395,6682,5911,9220,11334,10869,11070]),(264850,[14670,11098,6642,11000,6350,10526,12319,9679,11736,20221,14600,7625,8331,5027,11971,14953,6218,11579,8558,7135,9879,12382,3341,11837,9994,7179]),(251458,[12869,6748,11548,10373,11027,6767,9776,13534,5254,8115,6418,9718,13771,8918,11242,9851,12269,12187,16518,8812,4657,14174,9556,8472,5330,3554]),(241525,[3638,11970,14002,6854,13661,8414,9807,11331,6472,7656,12630,8386,7147,6660,12288,4470,11447,6783,8953,7391,8174,9850,5192,11775,14896,11678]),(281077,[7127,11494,9731,6011,11704,12460,10055,13574,12083,5151,13010,11360,14405,3785,10647,14668,4667,15680,6006,14770,7247,14903,14513,12355,8160,15511]),(269981,[12161,11304,10602,15131,8943,7790,8423,14895,7532,10742,11249,11941,14703,14898,5245,10463,6553,10011,9250,9234,7311,8023,7645,4376,15603,15953]),(268876,[12790,15045,7832,11325,10288,12540,11052,9128,11817,2230,9620,7448,10130,11085,13402,13908,10111,3615,11431,5002,15597,14195,12604,4710,12286,9685]),(269795,[8975,12504,8065,3231,6362,13633,10556,5214,4214,13375,6079,8858,13653,16696,11688,8220,7856,12661,13617,7893,13078,11525,11924,15050,9524,15344]),(264448,[11488,8589,11192,16894,8023,7717,8580,11750,9352,11212,12273,10943,12884,16290,6356,8767,2545,7405,10424,10419,6388,8657,9667,6688,14786,15159]),(277038,[8372,9699,7235,12081,9570,5150,14180,13893,16132,11903,7786,14449,5164,9948,5245,8361,14353,11799,11005,5398,12582,13491,13571,13157,8354,14160]),(236990,[8855,8119,5150,11772,4675,8526,9889,10514,8666,17304,9217,6566,7530,5065,13348,17594,7148,8715,6404,8692,9960,8550,6892,10753,9409,7677])]
private def n3_3 : LNR := [(268940,[10539,11715,11104,11548,11932,14027,12376,8354,8044,11267,9173,10411,8708,8446,7915,10847,10766,10404,11770,12183,9250,8300,10907,9657,8984,10313]),(289324,[10422,6399,4735,12395,10458,12358,8504,12732,10133,10787,13625,14945,6039,10570,18452,8366,14406,14220,11996,16529,11834,11497,9011,4749,11814,12348]),(252094,[11319,11458,5079,12349,5180,8908,10106,10953,9350,19269,11108,6298,9268,5100,13370,14079,8565,7660,6424,9161,8633,10747,7547,12642,10045,7476]),(256813,[11753,7090,11681,10765,10028,7525,11417,12527,9079,7592,7230,9390,14867,10667,13137,8364,11694,11610,16649,9063,2970,13877,9463,9077,4706,4592]),(234128,[5887,11970,12685,7079,12936,5089,11629,11034,5436,7062,12627,8641,6512,4685,13832,2660,11005,6997,7713,7867,9246,6429,9105,10570,13289,12143]),(275459,[6293,9777,6984,13752,12334,5743,9516,10319,14290,11886,9262,12861,5649,9493,5375,10770,15219,14781,12555,3781,10536,13416,14600,13877,8845,13545]),(274198,[13158,12016,12938,15420,9974,6447,9369,15173,6775,12956,12288,13830,13031,16436,5074,10538,6639,8624,7462,9318,7832,8759,7694,4718,12554,15175]),(264031,[12179,11491,6202,11131,14390,11181,13234,6750,11440,4248,9276,6636,8547,12887,13760,14159,6982,3670,10319,6835,13118,14664,13984,5471,12149,9328]),(272512,[12331,13515,8489,12625,13825,11844,13092,6935,14130,4778,10050,7591,10307,11800,14042,14640,10307,4095,10378,4490,13293,13110,11315,4302,11742,9486]),(268978,[13452,11468,14332,15109,9693,6973,7146,12365,9532,13708,9576,12695,12873,15632,6135,8747,4238,9451,7790,9267,6365,8021,11007,4973,13133,15297]),(263914,[13394,8310,12143,10746,11974,6989,10989,13351,8381,9092,5791,7989,15970,10612,12653,6883,12448,10017,15414,11228,3661,15527,9021,10436,5079,5816])]
private def n3_4 : LNR := [(271172,[10347,12826,9008,11075,14370,11389,10168,8752,10284,12259,11313,10078,11182,8869,9026,8885,9083,9898,11616,11658,10305,7992,12990,9423,8723,9653]),(240212,[14594,5379,6495,3287,6322,9556,6105,6789,13780,6558,14443,8376,12043,10245,5114,12050,14501,5009,11985,11506,10066,5730,9870,9918,10318,10173]),(253835,[11913,12776,9510,10894,9170,5315,8167,7716,13882,6208,3514,14672,9088,10430,9639,8828,4990,13665,9394,14036,14811,7681,6837,12454,14163,4082]),(274794,[8716,17145,11371,11517,9268,5224,7916,8491,15879,6762,4428,9910,10015,12774,11450,11364,9683,13895,12254,14421,12891,7630,7618,13922,15493,4757]),(242416,[4856,14484,17463,4459,8211,4722,9649,9990,7513,11467,13429,8711,8120,6209,12752,2492,11282,7117,10901,7826,10549,9377,7740,8373,12786,11938]),(283675,[4796,10192,12718,4613,10675,10423,14764,15657,13292,7899,12524,8073,12952,8867,8851,16121,5795,13594,6685,17229,8679,13225,12950,10312,9811,12978]),(296007,[11129,8104,7457,7392,13824,14813,9749,16242,15100,12505,9780,17024,6576,13705,18478,8637,14744,12707,9223,12290,11407,8740,8277,6106,9284,12714]),(273424,[13067,14540,14638,11521,13147,11051,10511,7031,10782,4243,10810,9753,7340,12923,13567,15419,8402,7556,7689,3672,16751,15389,11941,3871,6627,11183]),(269710,[9030,11010,6900,3843,8544,14012,10372,6941,0,13554,5479,9918,10829,16847,11055,12027,7957,12288,12097,8776,13970,11843,12186,16205,10218,13809]),(298987,[9537,3579,15399,15855,9013,14783,14742,9349,10174,12656,14082,9653,16885,11936,11297,7964,13808,10732,5830,8606,15676,8876,13975,14793,14360,5427])]
private def n3_5 : LNR := [(268864,[10942,11472,11791,11711,11234,13466,12092,8324,10161,11417,8179,9321,8979,8240,8502,9323,10053,9183,12374,13211,9567,8226,11120,9878,9373,10725]),(255873,[15967,6605,8365,3989,9054,9565,7704,6645,11805,7448,14766,9214,9079,13105,5607,13960,15770,8381,9787,12259,6421,6182,9979,12471,11802,9943]),(265174,[10111,17059,10515,12353,8958,6607,5272,6784,13432,6682,6268,15360,11206,11128,9656,9285,7844,13625,9729,14825,14763,10368,4400,12761,12262,3921]),(244509,[10887,5160,10939,10589,10820,7568,10004,14148,6657,8202,6453,6951,13094,11111,11267,8921,10049,11888,15125,9635,3442,13806,10835,9063,5392,2503]),(244624,[4048,11463,13598,6506,13488,5819,9375,11412,6411,9038,11559,9816,7354,4535,13549,5075,12644,6214,10359,8237,9799,8055,7764,10430,16367,11709]),(279155,[8070,11672,14107,4121,9907,8853,11567,15551,11881,7754,13098,9404,12807,6053,9780,15786,4852,14047,6972,16144,11625,11440,13932,9068,6783,13881]),(257448,[11528,9447,9299,15109,10502,6901,7568,11634,8090,12583,11199,10606,14188,14145,4600,8223,4945,11241,8245,9310,7680,7600,10912,2266,14486,15141]),(279457,[14025,13615,10534,12298,16312,10926,11370,6843,10779,5487,10027,7630,9060,11941,13119,15158,10372,4654,8757,6682,14363,17281,11227,5849,10865,10283]),(272866,[6906,9055,7854,12943,13585,5460,11715,13258,15280,11781,8496,12044,6161,10323,3283,9805,15073,12318,11114,5402,13579,12964,10430,13782,6224,14031])]
private def n3_6 : LNR := [(269313,[11028,11267,10750,11341,11993,13530,12970,9334,9208,11315,9386,11817,9601,7109,7799,10093,10049,9205,12146,12022,9624,7997,10757,9214,9621,10137]),(258520,[17904,5944,10247,4038,11569,7945,5270,5977,11820,9358,11782,8645,7895,11779,7027,13768,14616,7538,9100,13156,5999,6460,12914,14559,12293,10917]),(260321,[11416,10659,5942,11797,6268,8989,10927,10595,14147,19154,11036,7102,10882,5540,15239,15358,7154,7286,8846,7691,8092,8591,5822,13065,9949,8774]),(256738,[12340,9856,10427,11453,11891,6611,9561,14217,6427,7728,5652,6234,14114,10192,12255,8474,12786,12462,15269,10984,3209,13733,11026,10245,4591,5001]),(242917,[4564,10405,14861,5889,14924,7121,10856,10822,7858,9419,12682,8135,7038,6775,12241,3776,10050,6496,9309,7394,8452,9859,4977,12414,14881,11719]),(268303,[6228,9247,7789,13077,7806,4343,11818,13809,14837,11409,8355,12910,5302,9083,4403,9040,14854,8774,11881,7642,13617,13526,14993,12449,7994,13117]),(253587,[11004,10162,10813,16475,8732,10139,6181,14084,7713,10770,8704,9117,12142,15938,4778,9642,5887,10512,6300,8861,6016,7856,9242,4531,12781,15207]),(267921,[9711,12238,11484,16234,8059,8760,5199,10804,9164,13427,11170,11815,14294,15322,6018,9320,6584,9481,8728,10084,4629,10101,10977,3903,15009,15406])]
private def n3_7 : LNR := [(273965,[10015,13260,9970,12440,11291,13277,10831,9847,7446,11136,12684,9785,10236,10525,8864,11269,10472,11266,11929,10817,9345,6916,10726,11193,8997,9428]),(287010,[12336,6452,8812,13318,8444,15559,7273,15712,12018,10224,11504,7728,1717,13587,16651,6179,12236,14320,12191,15401,13168,11592,7215,8899,10677,13797]),(258873,[6045,9991,7836,14267,5108,9987,9261,7003,12251,18853,9153,9018,12277,6051,15889,17207,12228,6954,5432,9111,7155,11532,5738,11185,9229,10112]),(259667,[13155,9941,14007,9780,9353,5508,10624,13297,9208,9773,8320,9415,14433,12558,13728,6501,11739,9818,14785,9866,3128,12730,12375,8649,3100,3876]),(293186,[11572,3408,16312,13462,12040,14015,12639,12067,11988,11365,10267,8851,15807,10161,10106,7969,13346,11802,4801,7649,15782,8221,14594,14417,14765,5780]),(263166,[3441,8460,6863,13770,10692,9308,8847,10781,13349,10496,11263,17002,5594,10488,2896,8707,13676,10543,10391,5165,11036,15581,13746,13310,6375,11386]),(267910,[15424,12928,11769,12297,12642,11043,11503,5876,11779,4536,13170,10769,7238,11237,14373,13769,6034,5541,10626,2472,15152,13990,12158,5177,7006,9401])]
private def n3_8 : LNR := [(266985,[8625,10651,10657,10615,11487,13788,11572,8840,10920,11783,7243,9380,11084,8243,8299,10226,12431,9868,11419,12296,9855,8383,10284,7936,10571,10529]),(257690,[14155,6912,9923,4331,8776,11140,4089,8023,10748,7371,14519,13434,9367,11248,5260,14863,15674,5353,10785,11697,7800,6885,10699,14166,11057,9415]),(250794,[7092,16652,6635,13362,9385,6216,6814,8688,12208,5236,5611,13092,9502,13070,10818,9227,8633,12830,6048,16255,13435,5933,7782,13359,10118,2793]),(250500,[12579,8789,10798,8400,7108,6426,14454,14679,8271,7342,7007,9650,13513,11436,11911,8507,12354,11932,14314,8984,3265,12485,11046,6422,6034,2794]),(229807,[7676,11969,15926,6126,13597,7874,8111,10394,6325,7606,11291,7814,6493,3999,12126,2628,9715,8785,9153,3834,10075,6690,6378,10761,12794,11667]),(271995,[12474,15596,9437,11747,14376,13220,11595,8815,11334,5957,11849,5086,6956,14496,11508,13479,10632,4275,6891,7610,13151,16850,11679,5176,8836,8970])]
private def n3_9 : LNR := [(275293,[12292,12055,11435,10715,11945,13556,12791,9121,12582,11838,9409,10706,10079,8319,9471,8376,9619,8695,11921,11199,8347,8814,10458,10526,9396,11628]),(257841,[16570,7210,12201,4035,9242,11847,3434,6258,9923,7298,13548,12616,8022,10797,4924,14625,16430,8543,9019,10396,7420,9112,9665,13995,10880,9831]),(237694,[8967,9384,6493,10483,5744,11866,6083,11661,11241,19799,8009,6331,8422,4644,12154,15529,6060,7612,6810,7441,8755,11031,6741,11272,9272,5890]),(251496,[10718,5904,10636,9969,10158,6079,11415,10666,9326,8036,7786,6698,15409,11351,12545,7545,11381,12238,16723,9970,1784,15337,9965,8734,5939,5184]),(262614,[11255,9159,9585,15310,10534,10828,6568,13702,8652,9760,9268,11946,15488,14447,5247,10090,4478,11457,9657,6597,6706,7952,7235,4879,16687,15127])]
private def n3_10 : LNR := [(276664,[10585,10945,11376,12901,11390,12165,13221,9742,8628,10875,10943,12568,9353,9508,9892,11818,9074,8760,12891,11431,9388,7108,10318,11848,9157,10779]),(301022,[13847,9038,7337,10547,9979,15191,9700,17782,10093,11021,13219,14732,4663,12098,17910,7671,14561,13371,10189,14043,12374,12521,8131,7516,12422,11066]),(251164,[11079,12500,7260,9934,6125,12020,8092,10209,11305,19902,10402,8994,9401,3734,11033,14989,7160,10674,7671,5825,8222,11663,6924,10538,10749,4759]),(271706,[8366,9820,5621,14875,9217,4955,11487,11319,14135,11226,9216,13423,5764,6638,3740,6984,12903,10087,11146,8693,12652,16996,14953,14889,7898,14703])]
private def n3_11 : LNR := [(273261,[9263,10519,12379,10614,9890,13283,12747,8803,8327,11428,9115,10626,9651,8442,8161,11924,10722,10054,13335,13041,10992,9818,10104,8610,10678,10735]),(244685,[14752,4301,8879,3953,9165,9414,7231,5628,12109,7898,13255,10429,8179,12591,5853,13204,15180,5518,8282,13200,6397,7264,9450,11737,11168,9648]),(245343,[4470,11121,13492,6690,15183,5708,9987,9730,6138,9216,13343,7080,5251,5881,13515,6313,10764,11009,11172,6495,7077,8018,9145,10850,17465,10230])]
private def n3_12 : LNR := [(272951,[10738,11578,11722,12307,8683,13404,13690,8593,9125,9427,10170,11384,9223,7749,8963,10460,10528,9916,12550,12509,8903,9766,9802,9983,10251,11527]),(252826,[12121,6134,10601,9911,10623,5740,12043,12667,7068,6812,5316,11993,17550,9244,13045,9271,12931,10635,14245,8916,5511,13034,9297,7959,4836,5323])]
private def n3_13 : LNR := [(267331,[12203,11948,12497,11094,8968,13262,12089,9471,9789,9726,7950,10325,8536,7583,8814,10237,12566,11126,10497,11085,9302,7897,10013,9015,9825,11513])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10281 2748172986 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10281 2748172986 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10281 2748172986 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,4,5,6,9,10,11,12,13,15,16,20]
private def cSh4 : LNN := [[11,0,1,0,2,3,6,7,8,9,10,7,11,2],[0,11,0,1,6,2,5,11,7,8,9,8,7,3],[1,0,11,1,5,6,4,10,11,7,8,9,8,4],[0,1,1,11,3,4,2,8,9,10,11,11,10,6],[2,6,5,3,11,0,0,2,3,4,5,7,8,7],[3,2,6,4,0,11,1,6,2,3,4,11,7,8],[6,5,4,2,0,1,11,3,4,5,6,8,9,11],[7,11,10,8,2,6,3,11,0,1,1,2,3,7],[8,7,11,9,3,2,4,0,11,0,1,6,2,11],[9,8,7,10,4,3,5,1,0,11,0,5,6,10],[10,9,8,11,5,4,6,1,1,0,11,4,5,9],[7,8,9,11,7,11,8,2,6,5,4,11,0,2],[11,7,8,10,8,7,9,3,2,6,5,0,11,6],[2,3,4,6,7,8,11,7,11,10,9,2,6,11]]
private def cU4 : LU1 := [[(3,9,10,20000),(3,9,10,20000),(2,7,9,20000),(2,7,9,20000),(2,7,9,20000),(2,7,9,20000),(2,9,11,20000),(2,9,11,20000),(2,9,11,20000),(9,10,13,20000),(2,9,11,20000),(9,10,13,20000),(3,9,10,20000),(3,9,10,20000),(9,10,13,20000),(3,10,12,20000),(3,10,12,20000),(9,10,13,20000),(3,10,12,20000),(3,10,12,20000)],[(3,5,6,20000),(3,8,10,20000),(3,8,10,20000),(3,5,6,20000),(3,5,6,20000),(3,5,6,20000),(6,7,13,20000),(6,7,13,20000),(6,10,12,20000),(6,10,12,20000),(3,8,10,20000),(3,8,10,20000),(6,10,12,20000),(10,10,13,20000),(10,10,13,20000),(6,10,12,20000),(6,7,13,20000),(6,7,13,20000)],[(4,9,13,20000),(10,11,13,20000),(4,9,13,20000),(10,11,13,20000),(4,9,11,20000),(4,9,11,20000),(4,9,13,20000),(4,9,11,20000),(7,9,13,20000),(7,9,13,20000),(4,9,11,20000),(4,9,13,20000),(3,7,12,20000),(3,7,12,20000),(10,11,13,20000),(10,11,13,20000),(7,9,13,20000),(3,7,12,20000),(7,9,13,20000),(3,7,12,20000)],[(5,6,8,20000),(6,8,12,20000),(6,8,12,20000),(5,6,8,20000),(4,5,9,20000),(4,5,9,20000),(5,6,8,20000),(4,5,9,20000),(5,6,8,20000),(4,5,9,20000),(9,12,13,20000),(9,12,13,20000),(6,8,12,20000),(6,8,12,20000),(9,12,13,20000),(9,12,13,20000)],[],[(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(65516,[2185,2860,3207,2999,2253,2118,2392,2166,3325,2699,2360,2412,2480,2876,2483,3202,2287,2200,2212,2403,2871,2575,2032,2269,2537,2113]),(65582,[2300,4328,2022,2379,1394,3185,1293,3117,2382,2460,2082,2541,1999,3181,2103,1816,2214,3912,2210,2366,2693,943,3746,3643,3080,2193]),(64915,[2762,3095,1338,2170,2127,3859,2223,1819,2483,3379,2281,1180,1988,2463,1306,2245,2783,1882,2399,3006,1820,4550,1727,2625,3346,4059]),(66889,[2549,4556,2414,3400,1468,2996,1110,3732,1806,2966,2347,2846,2153,3145,2072,1782,3518,2982,1439,3150,2366,899,4161,3294,1873,1865]),(75312,[1572,3119,1457,3463,3080,2735,4084,3004,2002,3149,2703,3405,2532,4141,3492,3719,1372,3475,3157,2220,2672,4082,2729,3340,1935,2673]),(73663,[2631,3776,3397,2375,2519,3635,3409,2991,3898,2399,3495,3548,4583,1187,2422,1687,2116,3421,1883,2257,2471,3744,3147,1716,2572,2384]),(63915,[3396,2349,1390,2249,4419,2961,466,1984,1831,2305,3159,3690,2741,2268,2249,3175,2079,2005,3061,1186,3399,2557,3016,1836,2200,1944]),(71082,[2507,1686,2522,2675,2370,2311,3222,1586,2666,2192,2996,2669,3800,4670,2292,1575,2620,2142,3177,4087,2837,2500,4056,1573,4033,2318]),(67847,[3627,1560,3427,1905,3545,2457,2742,2898,2412,3293,2392,2219,2025,2276,2847,3008,2432,4527,2408,3679,861,2455,1696,2899,3332,925]),(66671,[2859,1441,3229,2998,2705,2177,4070,1154,2605,3933,3819,2400,706,1991,2277,1742,3231,3398,2624,1089,3255,1311,3269,2633,2067,3688]),(64053,[3329,1810,4136,2547,1884,3275,2969,2833,878,1463,1352,3304,2204,2978,4016,1003,2955,978,2607,1617,2578,3596,1630,3527,2252,2332]),(74827,[3504,1886,2293,2359,1951,3138,3116,1469,2888,2725,3667,2505,3370,4794,3257,2685,2907,2122,3533,3902,3331,1966,3678,1439,4039,2303]),(68961,[3278,2545,2155,2019,2231,1601,2372,3679,3278,2769,1499,2954,3291,2768,2920,2231,3279,3951,3835,3304,3264,1756,838,1718,1305,4121]),(74792,[1090,3073,1911,4022,2729,2372,3425,2932,791,2725,3238,2824,3434,3912,3202,4156,1958,4160,2903,2447,2953,3682,2466,3206,2053,3128])]
private def n4_1 : LNR := [(66431,[2563,2776,2990,3342,2184,2421,2656,2798,3301,2680,2056,2229,2838,2790,2408,3107,2504,2070,2329,2068,2590,2519,2001,2296,2797,2118]),(63056,[2101,4261,1595,1576,1350,3216,2151,3982,2141,1743,2339,2134,1108,3285,2867,2343,2650,3468,2452,2001,2327,996,3825,2711,2729,1705]),(62876,[2439,3686,2210,1496,2318,2830,2439,1461,2010,3548,2925,1212,2204,2576,675,2310,3189,1833,2949,3000,795,3963,1422,2742,2507,4137]),(61156,[3315,1914,1137,2726,4346,2295,1172,2222,1671,2016,3117,2964,3306,2145,1396,2489,1630,2006,2713,1564,3816,2536,2711,2136,2060,1753]),(73585,[1481,2767,1480,3529,3325,2144,3713,3386,1749,3300,2683,2899,3328,4275,3790,3406,1639,3116,2211,2451,2044,3937,2837,3764,1633,2698]),(69228,[1426,3286,1644,3878,3862,2413,2911,3168,2619,1959,2575,3401,2309,965,3388,2424,3366,1409,3246,3868,1541,1451,2648,2850,3841,2780]),(72500,[3440,2377,2215,2106,3064,2354,2563,3562,3917,2870,1560,3394,3117,3412,2433,2029,3476,3496,2762,3651,3680,1849,1091,2535,1250,4297]),(72119,[2649,1493,2607,2721,1410,2666,2877,1971,2212,3447,3051,2373,3884,4195,3073,2223,2575,2516,3942,3616,2580,2212,3741,810,4284,2991]),(71546,[3915,1414,3807,2340,3802,4286,2110,2294,2848,2964,1985,2738,1923,2334,2840,3568,2325,4621,2647,3322,1260,2626,2077,2992,3244,1264]),(68729,[3463,3113,3156,3273,3478,1313,3667,1078,2720,3095,3166,1784,518,2220,4005,2515,2927,3475,1556,1468,3347,2517,3498,1478,2306,3593]),(70150,[3276,1295,3682,2804,3487,3081,2257,2987,2681,2546,2957,2319,1789,2355,2244,3128,3051,4763,3013,3639,1280,2847,2061,2874,3014,720]),(71444,[2932,1275,2660,2868,1990,3155,3352,1925,2532,2344,3095,2517,3788,4640,2465,2116,2427,1926,3425,3612,2444,2079,4310,1125,3651,2791]),(75212,[2414,3581,3244,2315,2414,3537,3497,3197,4314,2559,4948,3340,4366,1366,2354,1430,3216,3061,1972,2110,2750,3341,3313,2367,1971,2235])]
private def n4_2 : LNR := [(66455,[2625,3013,3231,2886,2073,1997,1950,2371,2799,2974,2740,2359,2724,2495,3347,2899,2041,2313,2254,2624,2465,2306,2169,2225,2766,2809]),(65261,[3943,3976,1731,1714,1893,3065,2724,406,2980,2811,2410,2393,2128,2887,760,3144,3529,2115,2562,2632,984,3873,1574,2944,2809,3274]),(68651,[1981,2774,1183,4166,3293,2860,3451,3241,3130,2575,2612,3329,1756,872,3414,2434,3323,665,3117,3854,2082,1704,2382,2931,3242,2280]),(61803,[3733,1832,1197,2250,3884,2109,1248,2226,1837,1848,3623,3331,2995,2299,1432,2977,1477,2463,2857,1184,3351,1791,2091,2658,2649,2461]),(70342,[2338,2121,3293,940,1998,1038,2692,2754,2740,1664,2260,3688,2101,1600,2259,4035,2570,2461,2413,3801,3427,3849,4129,3720,2727,3724]),(67489,[3293,1968,4041,2568,1738,3305,3331,3022,1050,2613,1812,3724,2366,2822,3141,1112,3229,1574,2939,1205,3075,2778,1328,3669,3497,2289]),(68460,[2767,1873,2759,2000,3286,2784,2385,3701,3245,2622,1563,2670,3285,3046,2428,2575,3376,3028,2863,3561,3591,1780,1453,1411,383,4025]),(73853,[2455,1874,2693,3041,2251,3188,3364,1570,2770,2275,3518,1805,3666,5264,2887,1941,2511,1876,3743,4298,3386,2331,4105,1005,4026,2010]),(71721,[3220,1498,4171,2810,3879,3921,2361,1971,1568,2902,2058,1559,3502,1630,2886,3498,2932,4811,1945,3806,1887,2232,2376,3699,2762,1837]),(68581,[3007,1920,2945,3567,2895,1678,3578,1698,2989,3399,3385,2532,767,2227,2684,1612,3742,3595,1671,1066,3002,2528,4256,1964,2247,3627]),(68782,[3201,1693,3791,2459,4211,2695,2237,2921,2706,2674,2861,1078,2001,2419,3073,2599,3054,4247,2584,4008,1649,2904,1840,3199,2393,285]),(71408,[2513,1988,3537,1288,2223,1080,3003,4078,3100,2859,2268,2708,2412,2165,1472,3706,2141,1823,2541,3299,3362,3233,4183,3921,3423,3082])]
private def n4_3 : LNR := [(71089,[2226,2192,3260,3288,2553,2776,1878,2512,3102,2478,3069,2775,2788,2799,2356,2997,2800,2667,2574,2114,2892,2851,2620,3366,2988,3168]),(71503,[1765,4176,3143,1613,2267,3139,3558,2626,3137,2159,3847,3598,4581,1488,2653,2418,2849,3618,1514,2275,3154,3063,2021,1572,3463,1806]),(70741,[2321,2203,3238,1300,2075,1578,3196,4394,2703,2621,1537,3281,1503,1577,1387,3674,2466,2233,3359,3315,3767,4112,4553,2465,3175,2708]),(74229,[1495,2717,1315,3222,3366,2714,4410,3638,1761,3245,3035,2426,3086,4352,3485,3754,1995,2814,2340,2155,2497,3904,2717,3621,1548,2617]),(69858,[3057,1552,3845,2801,3563,3193,2183,2715,2350,2636,3169,1462,1950,2055,2805,2786,2883,4466,2955,4399,2167,3240,1955,2854,2272,545]),(68831,[3570,3331,3546,3495,3977,751,3516,1306,2557,2515,3081,1813,1052,2132,3260,1931,3130,3538,1647,1830,2859,2183,3815,1889,2412,3695]),(61706,[3017,1857,3040,2397,1634,1862,2780,1722,1730,2113,1369,3019,3008,2272,4583,518,2253,1559,2913,1574,2356,3634,2103,4262,2467,1664]),(66858,[2490,1359,2157,1976,2345,2003,2801,3125,3480,3675,1735,3247,3208,2994,2510,1605,3422,3833,3182,2633,3237,980,942,2007,1992,3920]),(69428,[2279,2535,2702,1712,3813,1755,2478,3221,3939,2798,1391,3820,3050,3653,2353,1637,2984,3326,3466,3131,3335,1232,1080,2574,1722,3442]),(70086,[3829,2894,4641,2627,1855,3673,2960,2871,530,2653,1827,3808,2193,2962,3816,1765,2835,1379,3588,1802,3040,3208,1630,2998,2498,2204]),(61919,[3884,1421,1033,2432,3739,2881,751,3127,1396,2543,3018,2470,3114,1856,2604,3167,1668,1981,2102,1483,3626,2999,2679,854,2636,2455])]
private def n4_4 : LNR := [(67258,[2292,2746,3313,3226,2357,2493,2218,2253,3516,2095,2558,2226,2640,2818,2671,3389,2500,2192,2622,2225,2572,2605,2396,2614,2245,2476]),(63731,[1856,3679,1486,1829,1060,3388,1193,3143,2347,2775,2142,1821,2325,2794,3233,1762,2737,3232,2009,2328,2962,1420,4019,3901,2472,1818]),(65056,[2303,3829,2178,2324,1280,3727,1819,3369,1937,2360,2347,2077,2224,2952,2377,2256,2255,3354,2040,2433,2923,410,3949,3678,2234,2421]),(75743,[1823,3217,1620,3394,3430,3058,4195,3211,1933,3564,2610,2853,2866,4020,3451,3757,1712,3011,3007,2272,2551,4007,2935,3380,1433,2433]),(73851,[3015,3840,3021,3029,2009,3648,3187,3247,3572,2295,3362,3726,4292,1302,2357,1860,1921,3627,1710,2251,2912,3941,2556,1463,3241,2467]),(70036,[2490,1885,3629,1333,2556,677,2973,4449,2794,2807,1985,3196,2200,2228,1596,3786,2501,2037,2002,3138,2851,3462,4605,2847,3081,2928]),(68939,[1673,3147,1972,3507,3699,2643,2562,3137,2478,2875,2855,3528,2399,1174,4132,2938,3358,931,2334,3814,1018,1502,2678,2144,3325,3116]),(74282,[3412,2188,2613,2835,2327,2697,3317,1477,2838,2128,2610,2141,3677,4365,3007,2204,2615,2384,3837,3959,2990,2297,4081,1648,4137,2498]),(62395,[2266,453,3046,2342,2872,3135,2398,2360,2329,2104,2607,2153,1733,2136,2483,2552,1940,4656,1932,4111,1274,3010,1719,2726,2627,1431]),(71006,[2601,1467,2676,2335,1879,3555,3492,1404,2659,2521,3460,2079,3407,4748,2476,2181,2455,1748,3218,4074,3073,1976,3676,1396,3849,2601])]
private def n4_5 : LNR := [(65895,[2733,2842,3010,2725,1998,2369,2464,2582,3388,2477,2392,2205,2299,2695,3064,3101,1693,2188,2670,2345,2415,2616,1931,2432,2649,2612]),(62695,[2189,3667,2338,1363,2838,2877,2486,1604,2017,3370,2623,1659,2168,2886,667,1776,3052,1815,2383,2780,760,3984,2001,2748,2459,4185]),(61439,[4052,1934,997,2460,3878,2188,1556,2621,1736,1537,3263,2287,3511,1623,1926,2585,1614,2095,3308,1402,3211,2701,2739,2244,1951,2020]),(73475,[1214,3020,1418,3768,3274,2295,4216,3245,1812,2344,3172,2841,2618,4202,3281,3729,1967,3358,2606,2507,2541,3669,2526,3257,1850,2745]),(73955,[2076,4094,3413,2378,2225,2955,3451,2158,3504,2502,3907,4001,5103,1177,2669,2522,2459,3890,1021,2430,3087,2640,2224,2038,3709,2322]),(70579,[2685,1991,3405,1248,1563,1100,3156,3336,2356,3170,3341,3056,2114,1487,1271,4652,2977,1974,2470,3828,4039,2730,3438,3721,2515,2956]),(69482,[2000,2241,2694,2063,4099,2655,2188,3873,3935,2978,1573,2937,2937,3629,2446,1553,3106,2960,2706,3381,3871,1465,1289,1932,1400,3571]),(73354,[3547,2348,2698,2219,2398,2548,3417,1063,2370,2349,2735,2527,3965,4776,3246,2796,2625,1848,3159,4144,2820,1763,3789,1799,3784,2621]),(70246,[3417,1853,3617,2068,3979,3189,2486,2874,2646,3787,2407,1797,2346,2500,3091,3054,3161,3856,2904,3299,1391,2897,2244,2742,2509,132])]
private def n4_6 : LNR := [(67166,[2053,2445,3116,3405,2184,2667,2011,2381,3333,2275,2567,2169,2733,2660,2827,3004,3105,2272,2491,2286,2610,2896,2510,2477,2044,2645]),(72616,[2451,3556,3388,2095,2020,3799,3463,2857,3640,3231,4028,4024,4425,1072,2235,2333,2008,3123,1871,2332,2471,2996,2679,1663,2568,2288]),(72386,[1889,2717,3952,1171,2762,1790,2480,3926,2742,2711,1998,3161,1478,2073,1783,3816,2889,2093,3494,2969,4185,3930,4154,2704,3384,2135]),(67439,[1876,3146,2050,3856,3036,2423,2779,3668,2204,2552,2894,2471,2370,628,3486,2851,2098,1177,3924,4025,1619,1263,2110,2103,3533,3297]),(62181,[4140,1463,1479,2874,3747,1751,1102,2891,1669,1707,3324,3076,3602,2793,1264,3029,1983,2046,2339,1165,2557,2482,2916,1751,2557,2474]),(69781,[3141,1147,3325,2285,3768,3996,2308,3092,2857,2271,2936,1831,1917,2344,2773,2886,2731,4608,2488,3451,1478,2923,2133,3121,2907,1064]),(70813,[3483,3397,3273,3513,3776,1326,3847,1386,2759,3478,2732,1630,1065,2242,3340,2106,2834,3776,1971,1531,3326,2178,3507,1757,2805,3775]),(70490,[3151,2115,1574,1869,2690,2123,2288,3717,3982,3146,2109,3169,2726,3268,2725,1852,3429,3837,2700,3563,3972,1988,640,2215,1465,4177])]
private def n4_7 : LNR := [(67577,[2355,2756,3084,3374,2222,2165,2112,2566,3646,2324,2945,2456,2448,3017,2600,2819,2253,2148,2771,2279,2557,2761,2151,2806,2489,2473]),(61334,[2075,4068,1995,2428,1082,2534,1793,3177,1817,2701,2064,2104,2356,3287,2065,1538,2361,3621,1683,2682,2313,693,3553,3315,2237,1792]),(64536,[2702,3790,1885,617,3125,3091,2347,1324,2554,3504,3112,1010,2060,3108,1718,2299,2769,1445,1930,2999,1405,3585,1557,3312,3137,4151]),(67102,[1956,3942,1814,1498,2842,3275,2481,1833,2364,3167,2653,960,2405,2570,1378,2437,4021,2300,3152,2163,2320,3906,1202,3186,4046,3231]),(75048,[1572,2783,1691,3319,3290,3048,4203,2615,1908,3783,2485,3283,3084,4051,3309,4231,1347,3178,2918,2170,2600,3166,2665,3726,1994,2629]),(68815,[2914,3573,2797,1868,1371,3241,3722,2046,3568,2505,3763,4144,3857,1138,2510,2505,2914,2907,1507,2488,2345,3598,2713,1394,1570,1857]),(73643,[2990,2233,2865,2678,2209,3018,3132,1135,2578,1937,3084,2549,3547,4331,2814,2391,2804,2372,4742,3802,2766,2217,4203,1283,3454,2509])]
private def n4_8 : LNR := [(66095,[2182,2751,3243,2635,2252,2352,2490,2338,3433,2909,2706,2355,2627,2554,2981,2925,1782,2023,2868,2167,2314,2338,2124,2732,2396,2618]),(69063,[3911,4004,1762,2548,510,4081,2109,3058,2427,3509,1957,2405,2735,3099,2290,3059,2701,3017,2049,2436,2386,871,4252,4015,1487,2385]),(64508,[2648,3397,1841,1385,2661,3974,2972,1801,2689,2718,2100,866,1883,2982,670,2377,3537,1696,2754,2423,1632,4098,1929,2826,2780,3869]),(62799,[3817,2026,878,2334,3729,2087,647,2292,1770,3010,3151,3093,3423,1954,2327,3022,2027,2095,3415,1212,3303,2882,2564,1869,2349,1523]),(78051,[1629,2864,1509,3570,3226,3026,3882,3730,1880,3196,3533,2693,2903,4040,3748,3881,2118,3588,3344,2040,2406,3862,2917,3606,1713,3147]),(70312,[2770,2139,2280,2418,3270,2218,2151,3364,4156,2656,754,2764,3021,3080,3240,1879,3361,3563,2784,3435,4075,2272,1543,2207,1321,3591])]
private def n4_9 : LNR := [(69006,[2345,2898,2584,2649,3006,2919,2824,2739,3206,2153,2172,2071,2792,2500,2562,3076,3545,2413,3150,1765,2817,2761,2686,2520,2569,2284]),(66697,[2100,4470,1874,3396,834,2820,1085,3428,1491,2935,2106,3001,1802,3063,2394,1912,3333,4188,2500,2506,2677,2091,3942,2522,2619,1608]),(68933,[1885,2312,1126,3833,2406,3388,2963,3070,2759,1944,2941,3700,1247,832,3721,3174,3059,1465,3171,4177,1954,2259,2388,2396,3080,3683]),(65405,[3885,1126,1111,3271,3833,2695,740,3144,2011,2418,3319,2919,3454,2081,1546,2704,2001,2068,1661,1681,4106,3135,2591,2402,3001,2502]),(63018,[3177,2234,4269,2917,1861,2353,3644,2958,588,797,1941,3531,2246,3275,3035,1133,3280,737,1935,2197,2794,2701,1092,3752,2630,1941])]
private def n4_10 : LNR := [(72765,[2637,2842,3300,3081,2457,2771,2226,2798,3553,2283,3108,2457,3122,2671,2837,2781,2873,2650,3341,2204,2463,2717,3017,3064,2374,3138]),(67773,[2004,2082,3485,1501,1925,781,2779,3742,2610,2934,1729,2414,2192,1530,1737,3577,1761,2172,2905,3518,3574,3774,3880,3002,3144,3021]),(71245,[1985,3019,1863,4517,4142,2819,2535,3189,3245,2784,2299,4110,1866,1500,2980,2839,3531,912,2443,4127,1594,1376,2607,2848,3545,2570]),(67700,[3443,2639,2998,3405,3341,1453,3980,1147,3086,2973,3154,2413,0,2329,3080,1943,2742,3530,2160,1369,3240,1801,3657,2130,2499,3188])]
private def n4_11 : LNR := [(68787,[2747,2492,3158,3244,2114,2549,2240,2689,3473,2115,2606,2338,2880,2908,2750,3370,2818,2185,2590,1920,2522,2606,2305,2912,2509,2747]),(65282,[2326,4338,1974,3267,1358,3380,1284,3158,2358,2358,1952,1960,2242,3034,2150,1509,2160,3431,2330,2867,2586,1757,4193,3379,2010,1921]),(78225,[1798,3044,2547,4050,3744,3135,3815,2510,1249,3768,2693,2725,3948,3885,2582,4089,1498,3521,2109,2734,3188,3232,2580,4058,2197,3526])]
private def n4_12 : LNR := [(65713,[2248,2527,2722,2641,2177,2642,2893,2795,3270,2117,2763,1965,2686,2752,2845,2952,2434,2203,2380,1838,2707,2001,1940,2814,2987,2414]),(60118,[3824,1723,279,1988,3398,1367,1249,1796,2013,2836,2664,2849,3761,1784,3191,1821,1865,1805,2644,1179,2785,2959,2887,3281,2379,1791])]
private def n4_13 : LNR := [(66030,[2432,2561,3289,2800,1942,2766,1988,2237,3059,2782,2669,2751,2482,2426,2816,2724,1464,2587,2866,2547,2244,2555,2154,2636,2404,2849])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2639 181072346 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2639 181072346 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2639 181072346 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,2,3,4,5,6,7,8,11,12,13,15,16,20]
private def cSh5 : LNN := [[11,1,1,0,2,3,4,5,8,9,10,7,11,2],[1,11,0,1,5,6,2,3,11,7,8,9,8,4],[1,0,11,0,4,5,6,2,10,11,7,10,9,5],[0,1,0,11,3,4,5,6,9,10,11,11,10,6],[2,5,4,3,11,0,1,1,3,4,5,7,8,7],[3,6,5,4,0,11,0,1,2,3,4,11,7,8],[4,2,6,5,1,0,11,0,6,2,3,10,11,9],[5,3,2,6,1,1,0,11,5,6,2,9,10,10],[8,11,10,9,3,2,6,5,11,0,1,6,2,11],[9,7,11,10,4,3,2,6,0,11,0,5,6,10],[10,8,7,11,5,4,3,2,1,0,11,4,5,9],[7,9,10,11,7,11,10,9,6,5,4,11,0,2],[11,8,9,10,8,7,11,10,2,6,5,0,11,6],[2,4,5,6,7,8,9,10,11,10,9,2,6,11]]
private def cU5 : LU1 := [[(2,4,6,20000),(1,8,10,20000),(2,8,10,20000),(2,8,10,20000),(1,8,10,20000),(2,4,6,20000),(4,11,13,20000),(4,11,13,20000),(2,4,6,20000),(2,4,6,20000),(6,10,11,20000),(6,10,11,20000),(4,11,13,20000),(1,9,11,20000),(2,10,11,20000),(5,11,12,20000),(5,11,12,20000),(2,10,11,20000),(1,9,11,20000),(4,11,13,20000),(1,8,10,20000),(1,8,10,20000),(1,8,12,20000),(1,8,12,20000),(1,9,11,20000),(1,9,11,20000),(2,8,10,20000),(2,8,10,20000),(6,10,11,20000),(2,10,11,20000),(2,10,11,20000),(6,10,11,20000),(5,11,12,20000),(1,8,12,20000),(5,11,12,20000),(1,8,12,20000)],[(3,5,7,20000),(3,8,10,20000),(3,8,10,20000),(3,5,7,20000),(5,7,9,20000),(5,7,9,20000),(3,5,13,20000),(5,10,13,20000),(10,11,13,20000),(10,11,13,20000),(5,10,13,20000),(3,5,13,20000),(4,10,12,20000),(4,10,12,20000),(3,5,7,20000),(3,5,7,20000),(5,7,9,20000),(3,5,13,20000),(5,9,12,20000),(5,12,13,20000),(5,9,12,20000),(5,12,13,20000),(3,5,13,20000),(5,7,9,20000),(5,9,12,20000),(5,9,12,20000),(5,10,13,20000),(4,10,12,20000),(5,12,13,20000),(5,12,13,20000),(4,10,12,20000),(5,10,13,20000),(10,11,13,20000),(10,11,13,20000),(3,8,10,20000),(3,8,10,20000)],[],[(5,10,11,20000),(5,10,11,20000),(5,10,11,20000),(5,10,11,20000)],[(5,12,13,20000),(5,12,13,20000),(5,12,13,20000),(5,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(353863,[9592,12001,11890,11845,13873,12924,11625,11856,11791,10632,11235,10041,11647,9755,11358,11109,9714,9487,9740,13629,9706,10852,12638,7631,12610,11052,11414,10851,8671,9812,11017,11865]),(321387,[4707,13276,3706,12979,10465,11877,11589,5606,13547,12160,14301,12242,6487,11328,11669,9410,4424,10793,8314,10075,7771,10211,7957,9613,3980,11584,8904,13070,12108,14731,12837,9666]),(348523,[4365,14105,5976,16795,7823,7545,10382,9100,11584,10834,10964,16219,9930,8484,9204,13539,6420,9186,9513,13973,10016,9844,6106,11506,11811,9281,7273,16121,14716,16213,16622,13073]),(304015,[10157,9737,12225,9024,7937,7671,13025,12518,11090,5176,7973,7561,4064,5682,11909,12142,13680,12174,9411,12664,6553,7821,4285,10344,11552,5819,16366,5506,10722,10460,9402,9365]),(330995,[12729,11535,10757,5056,2896,14214,11462,8150,11463,12428,13163,14315,12454,6174,10260,11414,6893,5670,11348,10424,16858,12321,13596,8497,12250,9188,12786,11120,12176,8704,5638,5056]),(353012,[13150,8594,7804,9319,12039,12708,5368,13564,10618,17445,13849,4470,11020,14650,10006,12109,12955,13425,14879,9910,13677,7673,5072,3903,11141,10472,12486,15418,14725,6812,13459,10292]),(387662,[13167,11475,12500,11482,14367,11471,21662,15429,8854,13994,8523,12664,8106,12479,14005,11892,13603,11577,13034,12311,11846,14944,12471,14070,10704,7155,4055,14802,14987,13090,8276,8667]),(329285,[10995,11827,8201,9242,14575,12052,10429,9214,6439,11946,4230,12440,5699,12046,7464,6701,8158,10882,10487,7583,13401,3329,16592,15045,12392,9035,13290,7420,10955,9683,12502,15031]),(386053,[13466,13365,13777,13979,11609,11531,11022,10171,15037,10266,12321,14629,8166,12609,8985,15181,15114,13532,7310,8716,15742,17013,8897,13055,5907,9621,15375,10228,10101,7438,11805,20085]),(339376,[14710,10262,9889,12275,11343,10915,12855,7219,6416,7833,13433,16014,16597,10448,7259,4395,10551,15459,15867,7295,5358,14564,10112,6908,12870,10552,8331,7050,10561,9632,11864,10539]),(335415,[8149,5351,12685,14490,11565,7282,12703,13414,13811,8765,13696,6604,13134,13541,8177,7702,7404,8360,15436,7700,14426,8291,7516,16918,13683,13662,8982,12848,3830,8966,6871,9453]),(323132,[16149,9936,11934,13341,9507,5068,1951,13004,11857,14242,11246,8747,8408,10069,9811,11607,11041,9611,4598,13140,6850,12478,14503,12002,10873,11190,1937,6730,12470,10093,8443,10296]),(383212,[10175,16632,13677,8298,9064,10299,8217,13650,8088,11160,12696,11107,16138,10973,12981,6862,12706,13961,9835,13060,6147,11631,11935,18735,9957,17765,16659,14606,10486,12476,13504,9732]),(341955,[14093,15572,13940,10712,5388,12353,10791,6390,9417,11975,12577,9090,12900,7931,12519,11891,7011,4540,10869,9048,16451,11697,14241,11183,11482,5487,14190,10564,12186,12621,8918,3928])]
private def n5_1 : LNR := [(350858,[10303,9893,12039,14739,12518,11414,11003,10859,8904,9175,11200,9796,9801,9689,11635,12008,10865,10051,12067,10469,9967,9880,13299,8911,11026,11799,12627,11845,10336,9348,13389,10003]),(320245,[8449,11432,10994,6081,8760,8289,13290,15297,15243,7533,10900,9679,6186,10261,9027,14913,10710,11588,11465,14101,2193,7835,8869,7816,15205,6607,15159,6429,7108,10618,7630,10578]),(321226,[3773,16551,6489,11364,12660,8168,10827,7261,11998,7567,11664,12488,10550,9060,10398,12479,4440,10280,8988,11942,11000,9671,5094,9688,6176,10200,5447,14874,12346,12055,14844,10884]),(344935,[12343,9906,8189,8576,11640,13773,12921,9698,9347,11086,5562,13213,5515,11904,10331,5278,7702,12039,9186,11785,13832,5002,16347,14810,13186,8751,12490,5445,14878,11952,13861,14387]),(314858,[8812,4581,7977,7153,11659,8817,7921,9807,4679,9060,2180,15840,12286,12066,13610,14614,12980,11072,7692,9386,13775,15139,10286,6621,8448,13094,11850,8984,4786,13501,7353,8829]),(352717,[11854,14676,12267,8625,7316,10949,11134,6582,13798,13737,12750,10809,11916,6808,7084,11561,8302,9970,10305,8310,17020,13172,17033,7132,15143,8559,14646,14567,11113,13460,6695,5424]),(350008,[11837,8158,6802,7248,12536,12314,8846,10601,7850,15756,14944,4988,14420,14381,10659,14346,15490,10884,11705,13539,14034,6304,5811,8876,11737,8344,11245,10889,16911,6706,12844,9003]),(376375,[8374,13997,13290,9007,6797,10612,10785,14340,9151,12843,13550,11397,16716,10400,15552,7729,10579,14570,7643,13753,6872,12935,10357,19099,11161,16978,15996,12603,9269,8680,13608,7732]),(325359,[16052,13979,12050,14924,7762,2838,3478,13576,10768,14795,10887,6246,10135,9388,10330,11019,11394,7157,6744,10421,7801,11662,14425,10725,9985,10496,4113,6817,11381,11315,10160,12536]),(389020,[16200,13200,16933,11394,13917,14766,10298,10414,17621,12513,12036,15593,6507,9446,10962,15607,13841,13227,10417,10534,16135,13527,5102,10942,8645,12942,10303,8554,6802,9840,15379,15423]),(335865,[12062,12205,9648,12572,9983,12715,12237,8777,7161,7374,13367,14025,15634,9871,6671,4287,11677,16221,14390,8228,6203,16089,9299,5036,12861,10712,7415,6697,11527,10543,8454,11924]),(387068,[10958,15777,12994,13289,11703,12800,8175,8966,15226,12751,11063,15111,9616,12360,9216,16021,14794,11971,12028,10004,14923,15054,9205,12437,6840,10505,15448,10769,12064,5165,9923,19912]),(367595,[12404,10270,15226,7957,14316,7889,17891,14814,9120,9983,12264,12678,8356,12173,14242,9854,14311,10244,10749,9233,10858,9281,12264,10732,8988,11004,5013,17379,15945,12740,6534,12883])]
private def n5_2 : LNR := [(352308,[11472,10506,9460,11223,9932,12061,10663,8736,11560,8901,12092,9101,11500,9482,11471,11991,14281,11690,12059,11689,10216,9375,14069,11639,10127,11349,9177,12122,9180,11957,11112,12115]),(322395,[11494,12334,8368,7352,8943,7329,12068,14326,11739,5874,9194,9504,4399,11205,7418,11230,14098,9494,13956,14085,3947,9781,8179,9955,11504,6959,17951,8925,11102,11653,9552,8477]),(391585,[13310,12357,10943,11621,14507,11812,20777,15980,8553,14898,9780,11773,9309,13119,15753,11424,13381,12242,10931,12683,11173,14354,11262,11619,13252,8932,6973,15799,13267,13468,6091,10242]),(342656,[12430,9236,8227,7928,13156,13149,12708,7802,10960,13047,6875,14365,6150,13748,10917,4672,6713,9681,9877,13185,12940,4173,15612,13365,13548,11600,10779,5997,11388,10869,13673,13886]),(323995,[11959,7012,7926,7186,7071,7176,9373,9533,7297,8698,6509,15207,11804,13323,16478,14376,9540,8298,11279,12484,13205,12857,9468,8208,6463,16572,10317,9757,8030,9638,8563,8388]),(343277,[14073,12862,13092,9180,5777,12160,14579,7341,11481,12041,14032,11689,11214,7327,7481,10172,7993,4848,8915,9481,16145,11171,14495,8444,12188,10340,14523,13193,11517,12995,7857,4671]),(321363,[7955,5338,11460,12914,13207,8752,10064,10801,11645,10035,13315,7119,10438,13045,7315,6627,8852,9242,13932,9608,14141,11066,6082,16486,11123,8852,8821,13632,4340,8909,6921,9326]),(367225,[7839,13398,15489,5160,10808,13136,8118,13509,10146,12975,8886,10278,15449,8033,11846,6900,12068,12305,8740,13270,7274,14025,10878,17657,9855,15186,14215,12959,11537,10762,15442,9082]),(325615,[15984,12044,10911,13101,11786,4610,4891,11743,10304,11933,10646,4446,10129,9681,10129,12013,8915,7652,3804,11033,9524,16670,13890,10484,10128,9210,7381,8635,12272,8377,9703,13586]),(329875,[5740,4859,12697,13148,12594,7343,9401,10949,14243,10589,12681,8648,12993,10426,9509,5840,10248,8525,14782,8185,15231,11429,7044,17386,11549,10247,10014,10209,6269,9933,5632,11532]),(348170,[12462,10996,12038,11097,10239,13732,11698,10104,6349,6355,14405,11346,14613,13263,9687,7958,10160,12691,15485,4279,8172,16463,9746,7711,13065,9447,8712,3573,12384,13212,15829,10899]),(344205,[11955,7735,9259,9586,13795,13998,11050,8612,6819,12748,7601,13022,6951,11082,8542,8254,4172,13027,11483,12017,12249,5503,16220,15698,10533,11252,13024,5951,13689,11510,11094,15774])]
private def n5_3 : LNR := [(350151,[9657,9366,9456,13008,10010,12811,10554,12050,12485,9626,9464,9806,10954,8177,11269,12130,11785,11957,12848,12146,10370,10665,14203,10742,10831,11596,9383,12219,9768,9099,11506,10210]),(354454,[9820,8060,9742,11249,12071,12965,8492,12149,8585,13577,15367,8412,12950,14581,7276,13765,15381,11142,10015,11228,13783,5037,6280,7199,15497,13414,10116,10757,17010,6819,13142,8573]),(375603,[12634,12209,13643,9932,12453,7531,20757,15637,7445,13176,11570,12284,9519,13397,17414,9148,12433,10577,13981,12415,11736,11035,12620,8511,10917,8322,5604,14666,14996,9668,7032,12341]),(341112,[11815,9939,7181,8663,13965,13520,12450,9427,8152,13470,7695,10024,5864,11098,8959,5102,4464,10466,11448,11410,13915,6691,14868,13804,12922,15038,12544,5829,11818,10687,13211,14673]),(338527,[11671,7951,7084,8511,11200,8199,7791,12589,6957,7930,5072,15997,12318,14662,14527,15684,11033,12754,9012,8903,14048,13756,9735,8568,8361,15732,12490,10554,7151,13171,7231,7885]),(338742,[13375,8172,11990,10320,11584,13126,10180,10560,7146,10879,12657,15943,13696,5108,9062,6891,11923,13419,15908,4055,7058,16308,7818,8574,10730,8886,7942,6713,11732,12369,13842,10776]),(346149,[8708,3987,13546,15139,15584,8754,9489,11581,15247,9021,13424,8440,13865,12999,10048,5452,8481,7898,11354,12960,14991,11597,8517,14322,11818,7845,12417,11339,6766,13424,7188,9948]),(372352,[8214,13590,14874,4675,8210,9017,9657,11778,11684,13233,11408,12490,17217,12210,13465,7998,11057,14151,7091,13238,5861,12670,12437,17679,12775,13338,14739,14505,8312,8425,16169,10185]),(376339,[7701,12344,16550,6356,8819,11650,10075,12066,10004,13530,11589,8084,14696,11456,12226,7495,12487,16768,8267,12014,6933,11923,12195,16030,8208,15357,14200,15184,11818,15437,14088,10789]),(328851,[7059,5477,11929,12750,14347,11327,9323,10788,16307,11293,11319,7629,10866,14203,8223,3346,11763,6319,11506,10738,12592,13626,6348,12407,12305,9013,10096,13301,5349,11854,5492,9956]),(328674,[10321,7043,6941,7462,8047,7404,11822,8835,9971,11698,1801,13249,14243,14713,14817,14478,12653,8952,7852,9267,12300,12325,10686,6445,10309,14497,10061,7745,6535,14921,11196,10085])]
private def n5_4 : LNR := [(354897,[11928,10775,11774,11463,12910,12261,9866,10194,11450,9873,9423,10391,12120,7011,10747,10764,12086,10738,14104,12302,9542,10515,12963,10496,10442,11085,10186,12893,11310,10000,13027,10258]),(313027,[12717,9180,9836,7664,11284,5038,15766,10690,11900,5690,8622,3543,5659,7614,5905,13422,12269,10865,8805,12683,6346,12917,7277,11301,9983,8717,17063,8105,13128,9337,9230,10471]),(334958,[6304,14220,5023,14133,9986,7284,9219,7425,9633,9869,13962,15743,8994,9344,10775,11581,6390,9496,8671,14581,8187,10876,5402,10956,10318,6712,7665,17353,12696,14957,14627,12576]),(332884,[3710,16268,6296,15062,10174,10167,12410,10350,11472,9982,9048,12315,11844,9738,8340,13147,4877,6894,8391,11821,11766,11432,5633,10731,7145,11515,5820,13254,14678,11035,15183,12386]),(359900,[8854,8440,8263,9316,13819,12443,8666,12744,9075,14500,15352,6246,16366,14281,11812,15311,11258,13997,9535,11376,14491,7219,9767,5375,13040,6061,14211,11525,14515,7345,13704,10993]),(370918,[11204,11851,14594,11638,13169,8475,18588,12809,12255,10439,10511,12319,7934,16285,18490,12151,13027,9335,12788,5534,8195,9908,11580,12758,10526,10110,6281,15411,15646,9162,8021,9924]),(356477,[7924,11607,6564,9957,12841,13886,9403,9664,9602,14249,8960,13730,4115,13371,10351,7591,6645,12944,14920,12178,12521,7316,17727,15501,10710,13450,14255,7453,13134,8789,8240,16879]),(334356,[15747,15028,12057,16552,9423,5195,4878,10997,8886,14859,12488,6078,11096,9069,15193,12974,9551,9810,6999,11096,8893,9996,14190,13058,12174,8006,6719,6702,7647,10385,8880,9730]),(378651,[14305,13810,16563,12299,13086,13632,10849,10096,17014,10570,13276,14484,7223,9634,11908,14152,13689,13766,7719,7811,16457,11175,6707,8280,7656,13393,11693,9355,6709,9708,13276,18356]),(326245,[16803,11706,11479,13873,9016,7823,2643,14129,12203,15428,11566,8102,8979,10163,9203,11601,10513,9781,5448,11366,6127,10806,13651,11623,10073,12130,3563,7379,11322,9703,7108,10935])]
private def n5_5 : LNR := [(355250,[11941,10231,7670,11416,11023,11545,12608,7869,12941,11831,11388,10668,13775,9400,11232,12888,12312,12112,10492,10784,8826,10641,11792,11370,11525,11071,8949,11750,10479,11971,11213,11537]),(335784,[9582,12162,12524,8238,11746,7038,15049,13486,14881,8148,9036,8854,9407,8096,8369,14177,8654,14369,13934,16023,4963,8006,7566,10235,11093,9323,16798,4854,11250,11541,6868,9514]),(329846,[3200,15639,6956,12159,12582,6760,9069,10995,9972,8978,13656,12803,8652,6807,12128,12169,2257,9159,10752,11511,11721,9322,5440,9971,11467,10670,7736,15743,11377,13099,15511,11585]),(355419,[12732,12595,12636,9233,7678,13276,9671,8727,13877,11610,14273,13021,9714,9551,12348,12859,9467,3841,11706,4111,13643,10054,15059,11154,13395,9240,17243,12328,11946,14404,8827,5200]),(363458,[6792,8853,9298,10258,12259,12715,7704,13377,8951,16606,14795,11015,12793,15902,6217,15269,16508,11366,11431,12674,13496,7450,10816,8224,11768,9662,13359,10329,16012,5059,12272,10228]),(365135,[11045,9438,17190,7030,12728,9145,15161,12526,9189,9032,11183,10946,7577,10406,15543,10301,13568,14279,12956,11192,12031,10471,12754,11505,8279,10025,4072,16122,17967,12733,7224,11517]),(369993,[9640,15455,13216,6509,6510,12259,8992,15406,11775,11773,10202,11746,16321,12920,12890,4283,13411,13299,5790,11914,5809,11629,11127,17197,9720,14784,15468,14296,10938,10066,14322,10326]),(329752,[16193,14258,13084,14808,11271,5998,2116,14608,9305,15422,10786,8062,9783,9539,9593,12288,9657,7199,6796,12425,6562,12182,15397,10873,10422,10413,3384,6831,10463,11090,8545,10399]),(387072,[13207,15158,15747,14694,11453,14611,10695,9715,16888,9726,12174,15442,6845,12234,10409,15453,13566,12884,8165,9641,17179,13448,6549,10986,8301,12429,12266,8755,7711,8939,14260,17542])]
private def n5_6 : LNR := [(351813,[9569,9025,9641,11536,10547,11441,11511,9208,11490,8625,12163,9835,10547,9962,11069,13678,13403,12495,11321,11042,10589,9421,13668,12316,12320,11694,9864,11719,9256,9317,12465,11076]),(323787,[12960,9218,10991,8843,10573,7210,11839,14053,14657,6409,7431,9735,5821,6988,7987,12960,9657,12117,14058,13878,4058,9776,5786,10511,11967,9228,16930,8364,12901,9206,9581,8094]),(329922,[10975,6985,7848,10260,8580,6205,10980,9014,6211,12403,3853,11555,14077,12694,14607,15435,10879,8880,12393,8553,12240,12064,9596,7284,6891,17800,12339,9493,7547,12792,9474,10015]),(335231,[11443,11693,14345,6419,5860,14567,10594,6101,12004,10685,12935,10882,9644,8268,5909,12420,8786,6457,8919,6252,15741,12033,13844,9163,14409,10413,12188,14186,13631,13599,6222,5619]),(355954,[10642,6385,10348,10588,10942,12925,4828,14740,12026,13501,12380,8747,15554,15585,11433,11875,13091,12973,10259,12843,15317,6580,8070,5962,10523,7804,11474,9710,19139,7224,14829,7657]),(335659,[10078,6982,11051,14561,12058,9085,10523,12528,15533,10190,11869,7345,13617,15729,7541,6439,9776,8134,12660,8262,13723,9810,5787,16207,11631,9821,10583,13433,4086,11192,6077,9348]),(362174,[7545,13251,13919,4905,8948,12157,12027,15108,11175,13541,12559,12396,16123,8614,11042,5266,13716,11479,6029,11718,5037,10917,11809,14523,8594,18105,13271,13249,10354,11078,13044,10675]),(336243,[13380,12599,8767,10284,10515,13198,11959,11058,6697,5547,15395,11632,13064,12667,9490,6745,10426,14836,14905,2793,8080,16318,8903,7823,11621,8693,7872,6290,10238,11661,14192,8595])]
private def n5_7 : LNR := [(344983,[10565,9541,9510,10925,11234,13535,10381,10092,11176,7124,11673,10418,10562,9575,10721,11059,13073,10116,10687,12363,9481,10248,13371,10411,10253,11613,9808,13918,9540,9415,10577,12018]),(348117,[12704,7677,6951,8714,14048,14137,10975,9359,9882,12194,7676,11249,5566,14387,9109,6797,5131,12470,10407,8320,11240,6536,14796,15163,11577,13141,13233,8749,14683,13204,12677,15365]),(329981,[9618,5626,9561,8858,10098,8856,8877,6348,6440,11095,4603,14065,14105,14090,15001,16822,10064,12658,9319,11423,11525,11626,9799,7510,8869,15057,11725,9789,6665,13627,7649,8613]),(337536,[12755,12596,15595,10352,5440,15404,11587,6204,10434,11039,13828,12450,11407,8956,8611,12505,6628,8021,8293,8830,13100,10429,14057,10793,10796,8658,14660,12197,13493,10530,6061,1827]),(330054,[12456,9451,10469,14157,8340,14195,13032,11715,5189,10046,12842,12920,15314,9597,6261,6419,10832,13317,12911,5191,5533,13691,8590,5225,10919,8943,8847,6400,8778,12396,14190,11888]),(338139,[5203,3646,14250,12731,11020,9372,9850,11013,14379,12815,12686,9653,12986,12467,9067,6576,10146,8272,13169,12776,14562,12601,9026,15782,11814,6672,9211,10416,4663,12826,6800,11689]),(335366,[7592,6589,11633,16148,12005,8973,9278,13018,14997,10591,8849,9919,13535,12736,8865,4180,11651,9524,14199,10351,14958,10957,8908,16264,10873,6870,9405,11302,5623,11302,6270,8001])]
private def n5_8 : LNR := [(353630,[12700,9629,9939,11304,11368,13028,10657,9515,12674,8510,11141,10633,12508,10356,10733,12630,13672,10573,11343,12270,9407,8675,12763,12107,9964,11760,8347,12009,10044,11040,11857,10474]),(332252,[9635,12704,11799,8185,10365,7583,12715,11774,12921,7493,8584,7176,6223,7549,7946,14049,12552,13545,15740,16639,5697,9697,8560,9809,12432,9152,16031,4712,10991,13046,7417,9531]),(332025,[3046,16088,6732,13955,12650,8379,10502,9559,12185,7350,10546,14349,10283,9206,7584,11396,6106,9180,7908,13127,11116,9565,7220,7778,10753,9978,7631,14145,12070,14744,16166,10728]),(327573,[9288,9958,10344,7518,11065,9870,8236,6826,4325,9928,4294,11902,12313,15304,14157,14855,10425,8490,12207,12269,13169,13018,8724,7280,8548,17449,9996,9122,7390,12595,7077,9631]),(332241,[10993,12412,11423,8156,4790,14820,10802,5515,13198,12588,15922,12111,7302,9251,8292,11998,7484,7159,9976,8305,12235,12732,15058,9221,8823,9177,13999,13853,12194,13074,6748,2630]),(355689,[6704,15620,17587,7873,8725,11201,11501,11913,7491,12314,7381,9118,14184,11690,8689,6306,13606,10800,6813,12577,6739,12073,11886,15315,10842,14390,14646,14202,8168,9114,16591,9630])]
private def n5_9 : LNR := [(348347,[10848,10035,7368,11383,10327,13399,11824,11190,12451,9235,10363,8186,12315,8558,12434,10910,13373,10875,10413,11383,10771,10997,12727,9345,10996,10573,9728,12429,10001,10964,11215,11731]),(322801,[10482,10185,11827,11917,7349,7097,14567,9220,13558,10009,6590,6407,6472,9236,8692,12309,12958,13782,12526,13007,4234,8301,4774,10069,11646,7491,16505,7675,12022,12916,9146,9832]),(331392,[10331,9816,5373,7703,13937,14496,12319,11091,10822,13095,8159,11618,5231,11783,10560,4905,3961,10785,10246,9186,11371,7110,15892,12693,8153,11906,12766,5576,13677,11537,10904,14390]),(323904,[9369,7402,8038,8370,9539,6073,9265,10125,6592,10872,3210,13759,12378,14425,13670,14585,11982,12615,9615,9533,14425,13500,10406,7026,6157,13917,11229,9333,6317,12846,10405,6926]),(348717,[8988,5554,12438,12133,12656,12240,7898,16510,13741,10906,11078,8397,13086,13685,9247,7424,6913,8011,17501,12120,13760,13859,7016,15169,12878,9390,9671,12356,5229,10407,5839,12617])]
private def n5_10 : LNR := [(354824,[12030,10598,8479,11702,10519,14858,11254,10657,11621,10308,10886,9478,12829,10588,11861,11622,12691,8599,10870,10756,9097,9979,11415,12351,10444,9500,10323,12490,10461,12878,10697,12983]),(374187,[10391,11860,14468,10350,15304,6361,20717,16272,7754,13037,10300,12973,8460,10770,15591,10714,13486,9286,13446,10658,12255,12308,13868,9906,9344,6601,6379,15312,13824,11673,9779,10740]),(336717,[10665,9504,6962,13566,11491,13256,12144,6154,7264,15781,5067,12393,2857,12108,11011,4348,9813,12054,10024,9273,11950,6426,14171,14030,13389,13029,12197,8351,13344,7977,11869,14249]),(325177,[10749,13588,7820,9455,11180,12282,10878,10362,3511,8704,15895,13696,15539,7541,10689,4950,13058,15593,12583,5281,9267,13681,7789,5749,12649,9220,8803,5177,8854,9656,8004,12974])]
private def n5_11 : LNR := [(348730,[10719,10399,10845,11915,9989,12640,10758,9868,12760,6513,9844,8877,10696,10503,12165,11237,12898,10264,11899,9746,11602,9849,13629,10801,11169,11709,9244,11068,11376,10557,13135,10056]),(331451,[13326,9649,9818,8439,6399,6788,13963,12110,14141,8826,9281,7294,4768,11989,8575,12311,11935,11368,14139,16303,4012,9428,6205,8235,13120,9226,16386,9012,10713,11486,11792,10414]),(348879,[12944,10881,13183,6769,4738,14211,10462,7166,12360,15418,14255,14130,8807,5757,10909,11696,8419,6337,12924,8983,15779,14176,13953,9190,13278,7909,14737,12611,12356,10869,8504,5168])]
private def n5_12 : LNR := [(337730,[10612,11119,9645,11883,8930,12354,10838,11862,10739,6175,9949,9331,12121,9808,11467,10346,11751,10989,9608,11328,11607,9220,13482,10137,10725,9135,10539,11705,9664,8726,10255,11680]),(326631,[12258,5346,6827,8486,14101,7261,12471,10022,7283,7892,3774,12547,13358,11930,12837,17617,10727,8795,7214,9395,11875,15525,9228,9369,7164,15596,12901,9016,8701,11321,8198,7596])]
private def n5_13 : LNR := [(347321,[10844,9142,10542,12664,11169,11620,10155,8960,10568,8669,12848,9393,10042,10182,12435,10228,11635,10914,11697,13975,10099,10316,13411,8239,9711,11864,11125,12374,8743,11128,11822,10807])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 32 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10831 3753937952 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10831 3753937952 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10831 3753937952 cN5 5 9 = true := by decide
private def cP6 : List Nat := [2,3,4,5,7,8,9,10,11,12,13,15,16,20]
private def cSh6 : LNN := [[11,0,1,5,2,3,4,10,11,7,8,9,8,4],[0,11,0,4,6,2,3,9,10,11,7,10,9,5],[1,0,11,3,5,6,2,8,9,10,11,11,10,6],[5,4,3,11,1,1,0,2,3,4,5,7,8,7],[2,6,5,1,11,0,1,5,6,2,3,10,11,9],[3,2,6,1,0,11,0,4,5,6,2,9,10,10],[4,3,2,0,1,0,11,3,4,5,6,8,9,11],[10,9,8,2,5,4,3,11,0,1,1,2,3,7],[11,10,9,3,6,5,4,0,11,0,1,6,2,11],[7,11,10,4,2,6,5,1,0,11,0,5,6,10],[8,7,11,5,3,2,6,1,1,0,11,4,5,9],[9,10,11,7,10,9,8,2,6,5,4,11,0,2],[8,9,10,8,11,10,9,3,2,6,5,0,11,6],[4,5,6,7,9,10,11,7,11,10,9,2,6,11]]
private def cU6 : LU1 := [[(1,9,10,20000),(1,9,10,20000),(2,7,10,20000),(2,7,9,20000),(2,8,10,20000),(2,8,10,20000),(2,7,9,20000),(2,7,10,20000),(5,7,12,20000),(5,7,12,20000),(6,10,11,20000),(10,11,13,20000),(5,7,13,20000),(6,8,13,20000),(6,8,13,20000),(5,7,13,20000),(10,11,13,20000),(6,10,11,20000),(3,10,12,20000),(3,10,12,20000),(1,9,10,20000),(1,9,10,20000),(7,9,13,20000),(7,9,13,20000),(2,7,10,20000),(2,7,10,20000),(6,10,11,20000),(3,10,12,20000),(6,11,12,20000),(2,7,12,20000),(2,7,12,20000),(6,11,12,20000),(3,10,12,20000),(6,10,11,20000),(10,11,13,20000),(6,11,12,20000),(6,11,12,20000),(10,11,13,20000),(2,7,9,20000),(2,7,9,20000),(5,7,12,20000),(5,7,13,20000),(7,9,13,20000),(2,7,12,20000),(7,9,13,20000),(2,7,12,20000),(5,7,13,20000),(5,7,12,20000),(2,8,10,20000),(2,8,10,20000),(6,8,13,20000),(6,8,13,20000)],[(4,6,10,20000),(6,7,12,20000),(6,7,12,20000),(4,6,10,20000),(4,6,10,20000),(4,6,10,20000),(7,10,13,20000),(7,10,13,20000),(6,7,12,20000),(7,10,13,20000),(7,10,13,20000),(6,7,12,20000)],[(6,7,11,20000),(6,7,11,20000),(3,7,12,20000),(3,7,12,20000),(6,7,11,20000),(3,7,12,20000),(6,7,11,20000),(3,7,12,20000)],[(6,11,12,20000),(6,11,12,20000),(5,7,9,20000),(5,7,9,20000),(7,11,13,20000),(7,11,13,20000),(5,7,9,20000),(5,7,9,20000),(7,11,13,20000),(7,11,13,20000),(6,11,12,20000),(6,11,12,20000)],[(6,8,10,20000),(6,8,10,20000),(6,8,10,20000),(6,8,10,20000)],[],[(8,10,11,20000),(8,10,11,20000),(8,10,11,20000),(8,10,11,20000)],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(309492,[9598,8710,10285,10613,11355,9489,8111,10272,10635,8674,8587,10589,9323,8226,9008,10180,8838,11499,9413,10336,9421,12783,8359,8527,8552,9918,10901,8371,9454,10261,11281,7923]),(369791,[10709,9375,12913,11994,10236,5006,13842,13591,15070,12164,12606,6471,10400,9464,11120,8510,10492,15603,11708,10922,9211,12751,9538,13662,14848,17148,13556,11740,15285,4672,15694,9490]),(336824,[9074,7677,8139,8889,13448,9977,6431,13556,7334,11888,2940,6063,5447,13716,10767,11896,13213,11313,11770,10829,15725,9493,17091,14358,13123,9987,14172,8517,9999,12048,7200,10744]),(356535,[15475,15250,15606,11590,13957,15161,15197,9161,9028,7785,10000,9789,8013,6451,8515,12510,7379,8302,14857,8274,8470,11468,14150,9023,8970,14423,10225,5792,14607,13962,9933,13212]),(312789,[11308,10430,3506,11488,5707,13826,10122,9448,9628,10596,13037,7472,12239,10186,4928,10024,14523,14740,8151,7298,11619,5196,10128,10384,7029,17344,7289,9634,8289,11467,7022,8731]),(341365,[10805,4408,7126,13205,11769,12229,13177,10186,7918,7258,11393,8291,12209,11990,14527,8454,13706,6832,13075,8606,13210,9913,8880,7675,9295,6771,7499,11561,10602,14042,20890,13863]),(351900,[18016,11295,12421,7105,13728,13716,8471,6084,14263,9859,16878,13376,7825,9878,9188,13111,13872,9227,7317,8740,10828,12867,7021,16127,12672,4003,12106,13682,12583,9038,9560,7043]),(332894,[5466,13418,11684,15864,6345,8721,9355,3068,14008,10539,6836,10856,12990,13284,11421,8103,12778,11752,17517,9164,7644,15897,10725,12620,7093,8998,7832,12280,7307,7639,6053,15637]),(328981,[4634,14079,11565,6781,8914,7201,12890,13383,11769,12096,13120,10396,9293,12801,12291,11293,12431,7669,5137,4925,5648,13437,16028,6647,12944,9166,8000,13091,8515,15887,11287,5663]),(352743,[3329,16114,11104,7506,13511,10276,9173,8354,6273,8029,11376,16594,11691,13614,12093,14048,9020,11332,9752,14221,17157,9054,7147,9623,12120,11868,7973,11227,16300,11109,13277,8478]),(314595,[14352,15153,10563,11992,7107,14483,11470,10634,8760,15660,6225,6338,12405,14861,13821,8998,2185,8920,4527,11702,8249,5467,6222,11294,8681,6455,11855,9625,10112,7236,10454,8789]),(333763,[14696,4355,8907,9408,10443,3153,11682,10329,9736,14921,12844,16861,12820,8859,13157,6444,7902,13059,10124,14293,8798,7748,11229,8579,10880,9021,6813,9557,12959,16387,5505,12294]),(318465,[13991,11701,15710,14790,11459,10422,11153,12352,6696,14827,6966,8199,9178,17030,8570,7429,7423,8251,3997,11311,12365,5156,5547,8809,7412,8272,10116,12810,6878,7063,9822,12760]),(363087,[16774,13099,9165,9675,11728,12125,8671,8255,16917,9317,13677,11489,8758,9859,7961,8876,15195,7182,5356,14454,15154,15088,9343,14911,12799,6591,15631,12150,9816,11254,11216,10601])]
private def n6_1 : LNR := [(318653,[9640,9526,10130,10038,9569,11099,6444,10976,10254,11501,10034,11203,8793,8968,8679,8229,9100,10058,12136,10687,9159,11395,10612,10576,8202,8455,9407,11172,12530,9314,11753,9014]),(353020,[9205,6644,12650,11624,10662,9046,14261,9602,16113,14740,13135,4910,7326,7773,12212,8947,8640,13675,11937,8912,11823,12631,6729,10154,14096,17333,12851,13594,13384,6796,12371,9244]),(356108,[17394,15181,9954,10152,14553,9506,6528,6445,13854,10854,15852,9130,10940,8774,10087,10393,17049,6556,6174,13812,13950,12969,10326,10810,10101,7545,13619,11756,11545,9865,9995,10439]),(330914,[7258,6187,12907,7128,9272,13967,13010,11257,8512,7250,12779,9583,15937,9365,12437,12356,12539,8747,12248,17610,7399,10393,14481,7332,9644,9544,13405,10932,5944,5275,9652,6564]),(329771,[12670,8968,7170,11890,4279,13200,6902,12641,9527,9955,14081,10106,11212,11613,7923,12691,14890,14293,9368,8409,11822,7790,8698,11054,8522,17592,7139,8935,7588,14810,8734,5299]),(337869,[12324,7969,4238,15413,9727,11823,14814,12763,5547,6669,10961,7117,14793,9652,10263,9205,12831,7419,15159,6687,13745,11022,7444,5897,11428,4986,11273,12059,12773,12960,14572,14336]),(327299,[14223,5717,13059,7545,9038,6215,10891,7899,7088,14501,13238,15243,9947,6404,17460,4466,9627,12790,8695,11249,8459,7979,12671,8106,12329,9370,8425,7320,8575,15998,8220,14552]),(338295,[8583,15391,11590,12228,5025,8575,8429,8366,15213,6302,7957,13397,11879,16695,12722,9501,9191,12387,15729,9642,9644,14533,8677,10118,12019,8605,10368,11075,6690,7695,5751,14318]),(340742,[7048,12840,9941,10732,12038,11162,10179,13814,11822,14142,11534,8473,13365,13699,13473,13989,9543,11556,3494,2795,5056,14242,14651,9279,9618,6805,10584,12174,10336,13606,10523,8229]),(351450,[5043,12587,11428,8810,12150,11501,9702,5503,4978,9269,7960,17280,14633,11434,11674,14786,8634,11490,7996,12767,17477,12834,8001,11268,12144,13521,8011,10200,15488,11373,13666,7842]),(332913,[8537,11397,9854,13171,7293,8433,9307,6019,16030,10696,7438,13599,9192,16100,11892,12046,14299,11606,15343,9049,8886,14678,7370,9679,10644,9241,6979,10139,6773,7400,5013,14810]),(324215,[13789,4960,8785,10991,12025,4367,9102,7902,9368,9296,8382,16754,14398,7616,12631,6007,6314,13249,7467,12765,5128,6897,11380,10704,14177,10376,11069,11034,9076,15758,8861,13587]),(362287,[13261,13874,12235,7862,16750,15931,14915,13245,12657,7705,8706,11479,7929,9868,6950,9305,7646,9747,14373,11406,9873,9067,14867,10077,7813,16409,6906,11442,13551,13268,7234,15936])]
private def n6_2 : LNR := [(314581,[9578,10786,10616,8618,10777,8894,6685,12609,10850,9833,10488,10434,9987,8393,9857,8493,9823,9791,11310,9000,9829,10862,10050,9691,8157,9703,9325,8782,10798,7490,11895,11177]),(334219,[12957,4927,3894,15294,9616,10972,14112,14106,10735,5662,8643,9857,13297,10974,10036,10936,10710,5757,13865,8729,13344,9521,7016,7475,12145,5933,9304,11992,10961,12809,15519,13121]),(368965,[15224,14505,14366,10465,15945,15792,12750,11051,11369,9867,9626,10548,10165,7051,8602,13568,6613,10082,16536,10282,8792,9957,14864,11698,7611,13926,7204,10495,11518,15069,10752,12672]),(321762,[4901,6433,14073,7242,9579,12469,12927,9596,9135,7528,14895,9323,14383,8934,9765,13406,11414,7831,13602,15234,8563,7753,11876,6761,10011,8202,15836,11491,6611,6707,6259,9022]),(306316,[11774,6847,8961,12859,5298,14149,7741,6444,8731,6738,13808,9022,7117,12980,5941,11898,13421,15692,7496,8565,9035,7114,11810,9101,7845,16081,6197,6412,7230,11364,11496,7149]),(315233,[13048,14381,15958,13942,8389,10751,12783,12466,8973,12710,6986,6797,12524,16320,11194,7798,4028,9045,6032,11910,11914,5496,3827,11289,8416,5483,11335,8118,8147,8535,10237,6401]),(322016,[13207,8116,7822,10500,9647,5801,10180,5688,4606,12374,13231,13491,12987,7793,12634,5510,4331,13817,6868,11005,5952,9318,14664,12709,11748,10194,11947,8770,13079,12871,6776,14380]),(341163,[9532,13432,12380,14393,6573,9397,7721,4881,12310,9134,6226,11897,12749,14475,12227,11522,14095,9905,17086,8839,5910,15142,7246,12573,11238,10127,10315,11334,10167,9054,5532,13751]),(335748,[4016,13145,10239,10280,12035,8622,13309,13298,11332,13347,13077,9096,10413,12810,10997,9198,11705,9839,6718,4919,7108,15818,14357,9096,8555,7817,8280,14252,9928,16795,10458,4889]),(336448,[4769,12775,11590,11638,13235,9735,11984,15462,12269,8950,11340,11336,10473,12407,13903,9990,10485,9955,3775,5343,5740,13955,14418,8654,12324,9208,8743,13791,5863,14923,10978,6437]),(341997,[7319,13140,9636,14662,4019,10559,10043,7263,12273,9989,7161,16944,6937,14613,14425,9271,13696,10017,16437,9351,6033,11315,7737,15417,9051,10778,10277,13445,11393,8375,7273,13148]),(339513,[7666,6595,12681,6671,8909,14411,10972,11496,8376,12373,15843,9811,14405,8935,14566,15472,11449,6505,12206,14792,10428,8385,13224,8699,8137,9258,13342,13087,4711,6917,7372,11819])]
private def n6_3 : LNR := [(312502,[8687,10834,8008,8582,10670,11523,7771,10133,10795,11780,9623,10431,9897,6010,9361,8976,8449,11378,10423,8821,10217,10252,9855,8965,9165,9038,10559,10363,10889,9704,10973,10370]),(330992,[6632,9244,10836,9258,12120,4289,9170,12314,7927,10828,3772,5285,7284,10202,10384,14074,14362,12141,10582,11341,14773,7841,14363,15953,9363,8279,14088,10529,10493,13967,8665,10633]),(322880,[8093,10508,9041,9050,11272,8077,9638,11225,6412,8695,3057,5500,4063,11732,10077,10334,13894,10670,10613,10936,13891,7922,16986,14679,14607,8478,13846,9636,10785,10941,8736,9486]),(372781,[9144,8703,14819,11676,11903,9331,11898,11855,19857,12535,12069,6752,11542,11904,14024,8114,9279,17210,12527,8456,14391,7100,9624,8809,14231,16165,11656,12022,14599,6015,14165,10406]),(326075,[10668,8691,5022,12257,4093,16302,10717,11317,10949,7892,12424,11356,7415,10685,9601,10015,15958,12758,8438,9748,9306,6134,6506,13563,6346,18833,10147,10608,9718,14128,6379,8101]),(326850,[14236,5466,7192,12419,9214,7874,10853,13115,7492,5673,10629,9059,12551,11185,13635,10445,12895,6249,12813,5693,12117,10257,9352,8221,9423,7006,9215,9996,11628,9245,18882,12820]),(343908,[16206,12945,9149,10685,12441,11078,10376,8097,15654,8469,13471,11514,7878,8525,8084,10299,13803,7247,1865,13474,15497,14409,9813,12156,12707,6288,9509,12920,11151,8100,7458,12640]),(344235,[16328,12758,16179,9101,14191,11140,14734,10639,9250,10251,7935,12707,7055,9836,5662,14010,6116,8047,12992,6601,10522,9930,14430,7726,4472,15272,10621,11739,9496,10139,9803,14553]),(352016,[6993,14296,8618,6041,12081,7477,11069,8848,6084,10359,10185,16047,12129,13731,9845,14314,8829,11734,9400,15542,15261,12731,6295,9571,11383,14586,9311,9519,13480,10887,15886,9484]),(315418,[13852,13281,14828,15069,8810,13162,13099,12509,6599,15867,5990,6291,10700,13294,9789,7464,5393,9632,6383,13201,8906,7218,4464,11590,8666,6063,10094,8046,8466,9442,11116,6134]),(342003,[5965,13537,8168,12473,12990,10946,7470,7643,6213,7877,10627,17887,11394,13647,9433,15137,6166,8631,7973,13947,12144,9466,10537,11849,14788,14465,8624,9271,13381,6796,15236,7322])]
private def n6_4 : LNR := [(315481,[9443,10438,9815,8324,11104,9451,7468,12438,11458,11516,9767,11350,10201,7396,9281,9025,10447,9714,12075,10216,9253,10057,7772,8970,9512,9495,9995,8150,11706,9802,10725,9117]),(356929,[10941,8720,11964,13492,9185,8530,12491,13135,15290,12599,12574,4843,7940,7943,15418,11131,7330,17383,10424,9882,12400,11783,8442,9612,12332,14375,12341,12888,14099,4909,11640,10893]),(328375,[8519,6251,9946,10297,14315,8320,7422,10127,9172,8482,1262,6632,9989,10194,12142,14881,12626,10813,8929,9124,13961,10143,14654,15607,10379,9769,15267,6570,12441,13659,6308,10174]),(358718,[16611,16325,15087,6504,11601,13392,13388,14045,11390,7060,9733,10730,8078,6757,8617,14378,6147,9188,13437,9415,10581,10939,14001,12312,7407,15134,7995,9331,9343,12213,10848,16731]),(334077,[8157,3392,12280,6840,12080,15129,14799,10787,10273,11223,12144,9719,16021,10488,12568,13044,12042,6723,12245,14689,8766,10656,11361,7916,6838,10630,14291,11878,6092,4751,7189,9066]),(327718,[10422,10026,4958,12772,5657,13331,7766,10595,11649,8575,12341,10272,9954,11365,6430,11878,14165,15806,7811,11560,9943,7465,8709,10415,5798,17433,10542,9636,5586,14807,11140,8911]),(348735,[11958,8853,5685,15292,10002,11128,16174,14947,6746,5618,10341,12272,12993,9070,11422,7960,13655,7408,14391,5999,12675,9430,7364,10990,13374,6225,12809,12068,10310,12836,15992,12748]),(344618,[10851,14252,10659,11880,5853,10829,8050,5070,12447,10792,5788,13488,9151,15759,14730,10330,13792,10930,18088,9898,5510,15387,8280,11531,11421,10213,10215,11024,8501,8784,7661,13454]),(341179,[5558,12182,7155,9479,14264,9311,11101,16372,12124,12761,16707,9324,9883,16349,12051,9925,8830,8316,6917,4839,4632,13612,13596,12213,12740,10833,7838,11422,9440,12554,9593,9258]),(318211,[13482,5406,9872,8695,9119,5641,9763,5638,6589,12423,12824,14576,8598,7391,11467,5749,4503,13899,10359,12463,10164,10404,13233,8271,14284,10236,9405,12514,7689,15678,6633,11243])]
private def n6_5 : LNR := [(317010,[9818,10037,10380,9158,11365,10300,7206,10599,9978,12186,9065,11254,10109,6459,10073,7596,11243,9069,12106,9277,10063,10452,8893,9867,8736,10530,9700,10934,11819,9230,9845,9663]),(353432,[7431,8739,13364,13766,9032,7478,14528,10414,16919,11694,11084,4455,8799,6002,11399,10606,9144,17849,10506,12099,9947,11214,6767,10970,12863,13985,12907,13584,14075,8528,12815,10469]),(343169,[17270,12901,10618,10814,13222,10450,9769,5656,14640,10128,14162,10098,9048,9766,5891,10755,14622,8081,2316,14135,13705,13601,9737,9334,9616,5973,12856,13719,11312,8495,7582,12897]),(371819,[15635,13709,16180,10251,12774,12887,11909,12963,11203,8318,9450,11440,9054,9354,7238,12566,7042,10011,15756,10923,8650,10701,15012,11834,4808,15040,10637,12626,10446,15985,12925,14492]),(345488,[8573,7158,10174,8198,8778,14347,14472,12281,10102,10059,14099,12721,13048,8011,14273,15349,13165,5770,13771,15622,9024,7585,12922,9241,10450,10959,15152,12324,7651,5896,6316,7997]),(322842,[12464,12183,9382,12455,6989,15095,7138,9838,8980,7291,13210,9723,11306,10374,9420,11322,17502,16481,7818,7583,9053,4625,8700,8813,9596,16451,7881,4594,7259,11507,10496,7313]),(322964,[13452,8846,10263,7368,8989,5754,11049,8592,6508,10055,13541,13251,12483,7668,11790,6562,6259,12915,8439,12758,6833,7312,10129,12325,17171,9266,8161,8880,9703,14739,5405,16498]),(355730,[8674,13646,11553,15866,6561,12318,7000,6481,14652,13156,7279,14749,11233,15018,14080,11250,12252,11447,15778,9473,10572,14703,12219,12614,12201,8443,6763,9009,6086,5455,9306,15893]),(327736,[7190,11910,9165,11534,5240,6926,12041,4549,15800,9048,6489,13043,11214,16225,10211,9248,12713,10280,15871,8610,7690,14490,9973,14536,8298,9478,7553,10178,8048,7599,8392,14194])]
private def n6_6 : LNR := [(318585,[10320,11046,10022,10196,12110,7247,9853,10221,9208,10670,10054,10946,9299,7828,10812,8404,12347,7504,11680,9444,9190,9324,9643,10635,10060,12749,8956,10628,10401,8684,10634,8470]),(333684,[14367,6157,5334,15741,10939,10287,10854,14176,9889,2713,7948,9976,11765,9616,12985,10360,10290,9451,11621,10737,10781,11645,8089,7239,10985,5787,9111,14411,7135,13046,18500,11749]),(356941,[15862,11949,7652,10563,12407,13621,12710,8171,14755,7894,15430,12253,7585,10339,7812,6184,15081,6171,3978,14382,13422,14981,9860,16050,10388,8043,14990,11361,13166,9421,9858,10602]),(351591,[13834,15983,13771,9046,10806,13280,14597,10475,13604,9216,9010,11746,9911,6482,5121,12281,5323,6749,14374,6971,10463,7781,16139,9541,8509,13210,10772,10001,11514,15484,9903,15694]),(339231,[9219,8294,11330,6215,8859,14815,14016,13714,9220,9939,14000,10592,15037,7213,13682,14142,11269,9574,14200,16514,10082,9580,15130,10277,8146,7739,10786,12343,5132,4539,6992,6641]),(314352,[13103,13533,17174,14970,8130,12511,12525,12937,5528,15877,5050,7739,9720,14953,10195,7355,5507,7524,5469,12886,11159,6167,5249,10442,9317,6752,10160,9166,7557,7690,9802,8205]),(337887,[15269,6038,8330,5089,9827,2958,11940,7383,9179,16419,12432,15807,13005,10055,14403,8443,5891,15146,10319,14605,9730,10396,9043,8976,10623,10183,7607,8852,11402,16952,7575,14010]),(332927,[5358,13407,11797,8557,9813,8059,11384,15500,10626,13829,13536,9697,8804,15178,10075,11570,11717,8583,4635,5013,3731,14694,14678,6335,12815,7560,10267,10742,10633,14984,11668,7682])]
private def n6_7 : LNR := [(328107,[10336,10585,8735,9425,11027,10870,9810,11231,11796,13227,8108,10900,11478,9106,8986,9664,10832,7465,10311,10325,9248,10468,9763,11186,13511,11056,7075,10445,11142,9978,10673,9345]),(353080,[11867,6984,13827,11375,7207,11164,10589,10079,13657,14824,11048,7111,5780,9271,11038,13642,8191,16089,10531,8499,9157,10403,7808,6749,15948,13261,14992,12541,16646,6202,14212,12388]),(331131,[9992,10771,8703,7903,15020,8342,10219,9668,6769,9422,4945,5608,4363,12256,9448,10351,13660,12148,13022,12561,12352,10289,17521,15450,13339,8827,14929,7393,7858,10929,9720,7353]),(340391,[9354,8134,6920,8301,17152,11438,8464,13013,8045,11008,2050,6940,6156,12645,10303,10343,13592,15882,11009,12421,13408,9414,15729,13898,10474,8514,14861,10016,11730,11438,7423,10316]),(316028,[10053,10143,4844,14246,6490,16741,7205,6130,9276,8044,14166,11401,8632,12599,6749,12179,11220,13289,8129,8540,9143,4236,11662,9260,10374,17644,9538,6279,9027,12248,9859,6682]),(337207,[13002,4494,3339,16441,11937,10472,13852,12116,7228,7152,12172,7409,12194,11710,11382,10926,10622,6436,18011,8605,13584,10520,9406,6103,9749,4788,9199,11739,13632,12242,15215,11530]),(356881,[3858,15659,11304,8078,13318,8695,11142,6467,4524,10244,10601,16818,14082,12006,11302,13140,9317,12171,8928,13531,18326,13178,7852,9909,9158,14537,8961,9425,14549,11184,16839,7778])]
private def n6_8 : LNR := [(324951,[9475,11527,8525,9473,11239,12762,8047,10546,11099,12171,9769,10724,10698,6356,9609,8622,9073,10556,12519,9918,10723,11225,10381,10309,10945,8359,8989,11314,9760,9662,11405,9171]),(368103,[8098,8406,12001,10223,9747,10109,12704,12845,15093,15632,11862,4491,9831,9817,10621,10516,10816,15897,11740,10118,10110,9126,8706,10485,16992,16190,12828,12111,16203,7320,12989,14476]),(331104,[8852,7256,12424,11366,13457,8871,5846,12613,8928,9673,3133,5062,5927,10483,13573,12158,13190,11603,11288,11496,17083,7589,15304,13908,12808,8342,12854,6436,7895,14587,7478,9621]),(331527,[7476,5752,13240,7386,9243,12666,13857,11779,8231,9445,15235,11423,12632,9822,11193,13727,11813,8491,13892,14936,9253,7081,13975,10043,8008,8411,13563,12921,7999,3283,6913,7838]),(307427,[10710,9139,6467,12924,5750,12262,10451,7090,9341,10119,15159,8459,8180,10154,7723,9130,13729,13453,10188,6316,12863,8825,8471,9839,8652,18170,8950,5292,3080,13285,8234,5022]),(337381,[8779,11783,13122,7211,14638,7598,11350,13042,12507,12117,14332,11195,9352,12640,11154,15560,13485,11689,6989,2934,4285,12577,10214,12690,11239,5034,7386,11962,10998,15819,8803,4897])]
private def n6_9 : LNR := [(322130,[9841,10121,10277,9862,9903,9866,7970,12818,10435,12719,9515,12586,10842,7032,8422,9819,11001,9769,11333,9288,10141,10496,9625,12044,10062,9183,8731,8772,10383,8330,11731,9213]),(359115,[9921,7721,13629,11940,8207,6058,14514,11270,15286,11309,13306,5204,10581,9428,9384,8615,9406,17590,11994,10299,11847,12215,10263,10080,14841,14260,12234,12272,17113,5230,13700,9398]),(358983,[14253,12438,14677,9752,12680,12608,13789,12433,11193,8190,11427,11389,11037,8885,7948,10634,4388,6820,14392,6704,12724,13903,14322,13417,6001,17308,11005,7208,10852,14043,8995,13568]),(317633,[5930,5347,12117,4799,5035,13627,13639,10492,12054,5764,11765,9164,15611,8289,14438,11846,9266,6636,11172,15680,9418,8499,14878,9719,9486,9354,11426,11430,6826,5888,10086,7952]),(345675,[8167,11922,12538,15451,7735,11305,8828,5271,14297,11100,6467,13618,12938,17598,10601,7684,12454,12201,17637,10676,7676,15940,10379,9907,8247,8187,8257,11569,9203,8784,6973,12065])]
private def n6_10 : LNR := [(314756,[7408,11242,8826,10084,10911,8829,8327,11832,9788,11260,11154,9977,9523,8673,7955,10650,10418,7917,9974,10498,9490,8837,10004,9772,11063,10040,8901,9387,11372,7838,10202,12604]),(346808,[16047,12699,10942,8444,10956,10945,9407,6347,15866,7072,15270,10242,9302,10282,5801,8818,14488,5492,5041,14320,12633,14644,9751,14333,11844,5833,15086,11147,11662,10647,11229,10218]),(354467,[14954,13520,16898,11665,14616,11694,15413,11359,11484,7235,9625,10093,6969,8153,8007,16466,7207,7564,12011,11275,8784,12468,13095,8884,5563,14972,8579,7897,12262,13102,8269,14384]),(339400,[15035,6729,8516,9051,11141,4398,8723,9033,8540,12426,14025,13373,13170,9158,16354,4390,7825,12201,9376,14486,6268,9471,10756,10189,12940,11855,10326,8287,12220,16079,8149,14910])]
private def n6_11 : LNR := [(323525,[8984,10033,8503,8963,11415,11918,6336,11096,11272,12688,10211,10139,12288,9047,8726,9288,8430,10216,11439,9470,9903,10414,10000,11038,9210,8600,9875,11034,9724,9706,12126,11433]),(365926,[11001,7256,15479,9364,12521,9901,12437,9788,18559,11448,13043,7046,9657,9258,12309,9555,11096,17405,11254,6187,12369,7966,8297,12267,14694,12833,12072,14947,16725,7090,14243,7859]),(313556,[11531,10214,3697,12695,2905,17433,9679,7802,8852,9360,12560,8742,8910,8655,10122,12308,13009,16765,5147,9000,10048,7878,9933,9741,4640,13868,9812,7417,11467,12112,8689,8565])]
private def n6_12 : LNR := [(326364,[7416,11008,11946,10368,9480,9940,8042,12864,10926,9506,11557,11856,10216,9009,7007,9854,10528,10960,10940,11306,11844,10088,9013,9039,11079,8295,9834,9337,11836,11358,9189,10723]),(327816,[7950,6818,14918,3568,7090,15012,10413,10155,7811,9035,11832,7961,17324,9331,12218,12761,13211,6375,11573,13331,6480,10046,11690,7988,11406,12348,13544,12998,8278,5683,7605,11063])]
private def n6_13 : LNR := [(317084,[9106,10297,10372,10553,11327,9591,8676,12865,9112,9507,11597,11666,9150,8725,8635,8219,10137,10298,11395,8177,10758,10643,7753,9911,9231,9613,12272,8838,10571,7919,9016,11154])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 32 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 67108864 10445 3491136800 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 67108864 10445 3491136800 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 67108864 10445 3491136800 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,2,3,4,6,7,8,10,11,12,13,15,16]
private def cSh7 : LNN := [[11,0,1,1,0,3,4,5,7,8,9,10,7,11],[0,11,0,1,1,2,3,4,11,7,8,9,8,7],[1,0,11,0,1,6,2,3,10,11,7,8,9,8],[1,1,0,11,0,5,6,2,9,10,11,7,10,9],[0,1,1,0,11,4,5,6,8,9,10,11,11,10],[3,2,6,5,4,11,0,1,6,2,3,4,11,7],[4,3,2,6,5,0,11,0,5,6,2,3,10,11],[5,4,3,2,6,1,0,11,4,5,6,2,9,10],[7,11,10,9,8,6,5,4,11,0,1,1,2,3],[8,7,11,10,9,2,6,5,0,11,0,1,6,2],[9,8,7,11,10,3,2,6,1,0,11,0,5,6],[10,9,8,7,11,4,3,2,1,1,0,11,4,5],[7,8,9,10,11,11,10,9,2,6,5,4,11,0],[11,7,8,9,10,7,11,10,3,2,6,5,0,11]]
private def cU7 : LU1 := [[(2,5,7,20000),(3,5,7,20000),(3,5,7,20000),(2,5,7,20000),(2,5,7,20000),(2,5,7,20000),(5,6,11,20000),(5,8,13,20000),(5,8,13,20000),(5,6,11,20000),(5,6,11,20000),(6,7,8,20000),(6,11,12,20000),(6,11,12,20000),(6,7,8,20000),(5,6,11,20000),(3,5,7,20000),(3,5,7,20000),(6,7,8,20000),(7,10,12,20000),(7,10,12,20000),(6,7,8,20000),(5,8,13,20000),(3,11,12,20000),(3,11,12,20000),(5,8,13,20000),(7,10,12,20000),(7,10,12,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000)],[(5,9,13,20000),(5,9,13,20000),(6,8,13,20000),(6,8,13,20000),(7,11,12,20000),(7,11,12,20000),(5,9,13,20000),(5,9,13,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000),(6,8,13,20000),(6,8,13,20000)],[(7,8,13,20000),(7,8,13,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(4,8,13,20000),(4,8,13,20000),(7,8,13,20000),(4,8,13,20000),(4,8,13,20000),(7,8,13,20000)],[(7,8,12,20000),(7,8,12,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(7,8,12,20000),(7,8,12,20000)],[(5,7,8,20000),(5,11,12,20000),(5,11,12,20000),(5,7,8,20000),(5,7,8,20000),(7,9,12,20000),(7,9,12,20000),(5,7,8,20000),(7,9,12,20000),(7,9,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[(8,11,13,20000),(8,11,13,20000),(8,11,13,20000),(8,11,13,20000)],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(67946,[2434,2720,3463,2723,3386,2827,3051,2355,2332,2584,2200,2784,2419,2737,2230,2405,1859,2412,2523,2849,2726,2304,2447,3382,2597,2197]),(68989,[3313,3103,1872,2481,1901,3187,1640,1393,3817,3638,2483,3063,3144,2929,3582,629,2755,2480,2598,3208,2747,3213,3556,2925,2511,821]),(65113,[2482,1360,1293,2366,2855,1150,2379,2937,2548,1230,4239,2745,3596,2413,1851,1988,2291,2081,2580,2593,2671,1852,4067,4154,2333,3059]),(65039,[1606,1132,1232,2847,2898,1542,2485,2814,3036,1463,4125,2696,3751,2769,1928,2314,2180,1660,2155,2894,3375,1755,3338,3544,2036,3464]),(67239,[1633,3295,1874,2343,1977,3798,997,1699,4107,3115,2049,2735,3568,2627,3635,966,2786,2492,2811,3003,3464,2535,2598,2883,2921,1328]),(66926,[2209,1315,4201,2239,2838,2951,2928,2817,1978,2817,3633,3848,2423,2694,2570,2492,3966,3453,2444,2001,1747,1141,3641,348,2984,1248]),(62953,[2202,2514,2266,2267,1873,3180,2866,2664,1396,2783,2275,2188,982,1462,3174,3334,3123,640,825,3830,2948,2888,3717,2378,2266,2912]),(69517,[2207,1514,3170,2261,871,4256,2792,3099,1750,2144,2406,1021,3240,3011,2133,3113,2924,3793,4436,3833,2953,3024,2412,2914,1400,2840]),(65535,[2801,4464,2828,439,3291,1823,1942,3939,4133,1792,2054,1818,2674,3081,2677,3762,1901,2432,2875,2622,1503,2094,3027,1793,1577,2193]),(59467,[2030,1643,1557,2187,2053,1630,2528,1622,2365,1375,2103,3070,1692,3490,2864,3149,1654,2691,2206,3698,782,3510,1233,2139,4156,2040]),(59620,[2120,2178,2803,2915,1606,1312,2732,1164,2976,3958,3139,1288,1619,2548,1429,3340,2801,995,3345,1155,3180,2775,1688,2420,2460,1674]),(64709,[2211,4284,1916,3254,2270,2002,3488,1071,2099,2167,2445,3270,1339,2492,3893,1842,3026,4049,2602,1778,2839,1216,1981,2378,882,3915]),(62316,[2955,3903,3747,570,2172,1986,1610,3480,3698,1986,2521,2492,3429,1959,2324,3220,1262,1919,2421,2542,1886,1595,2205,1436,1984,3014]),(72078,[3052,2991,2350,3513,2987,2372,2350,4522,2826,3320,2911,2018,1417,2482,2366,1098,2601,2274,3860,3159,2504,2550,2345,2098,4381,3731])]
private def n7_1 : LNR := [(66213,[2464,2907,2760,2537,3509,2544,2965,2207,2016,2839,2125,2442,2749,2778,1652,2435,2233,2996,2209,2940,2587,2328,2446,2882,2598,2065]),(68225,[2700,3156,1893,2311,1988,3144,904,1614,4205,3433,2451,3376,3114,2185,2999,1164,3190,2748,2507,3405,3277,2894,2955,2883,2848,881]),(64779,[1994,1360,1937,2872,2943,1855,2026,2559,2937,1160,4386,2561,3351,2917,1927,1829,1533,1881,2331,2600,3227,1634,3738,3579,2293,3349]),(64499,[1890,1264,1884,3099,2959,1749,2376,2487,2866,1263,4021,2839,3292,2816,2222,1724,1021,1764,2248,2609,3445,1935,3796,3365,2109,3456]),(62669,[1343,2812,3720,3708,2556,1892,1374,3335,2079,1889,1474,2368,3382,2116,2794,1674,3573,3092,1259,382,1809,4083,2364,2911,1863,2817]),(68206,[2054,1352,3678,1963,2900,3031,3309,2791,2416,2654,3740,3519,2281,2700,3012,2762,4202,3165,2644,1995,1252,1232,3744,1565,2894,1351]),(64417,[1396,2275,2626,2613,1997,3118,3157,2976,2089,3182,2161,2385,1107,1306,2982,3179,2742,1144,842,4308,3036,3044,3678,2434,1764,2876]),(74338,[2485,2968,2964,2258,3720,2342,2606,4388,2773,3647,3252,2355,2144,2498,2411,706,3018,2343,3807,3266,3008,3443,1633,1819,4142,4342]),(65472,[2734,4174,3292,930,3025,1972,1698,3524,3595,1726,2216,2078,3243,2921,2683,3736,1795,1950,3191,2855,1610,2274,2936,1443,1345,2526]),(59724,[2001,1485,1564,2644,2321,2091,2273,1481,2447,1977,2023,3186,2303,2751,3220,3261,1658,2257,2443,3545,127,3210,1097,2137,3666,2556]),(63206,[1659,2534,2415,2545,1918,1271,3472,1329,2884,3993,3557,866,1969,3101,2202,3684,2905,1386,3498,944,3326,3323,1583,2814,2323,1705]),(65722,[2324,2148,2541,3496,2456,2453,1997,1324,2531,1405,1845,2723,1698,3438,3426,3500,1624,2197,3220,3569,530,3188,2106,2863,4429,2691]),(68227,[3597,4199,3764,1507,2359,1731,2571,3187,3718,1977,2753,1392,3808,1885,3130,3559,1344,2739,2414,3114,1829,2315,3271,1333,2179,2552])]
private def n7_2 : LNR := [(67598,[2468,3296,3077,2850,3231,2747,3062,2251,1983,2706,2460,2683,3151,2276,1940,2318,2194,2903,2327,2614,2486,2156,2345,2949,2864,2261]),(70112,[2598,3177,1763,2282,2117,3164,1503,1653,4027,3082,1893,3330,3335,2640,3466,1261,3234,2538,3078,3031,3520,3152,3209,3122,2979,958]),(64917,[2875,930,1665,2785,3048,1952,2633,2160,3083,1203,3725,2566,3670,3147,1715,1823,1798,1530,2506,2558,2723,1627,4140,3436,2297,3322]),(68287,[2325,2328,1630,1981,1932,4770,3891,3211,3420,2110,2657,3452,2160,3395,1926,2968,1061,3519,1809,729,2952,3811,2328,2468,2530,2924]),(65310,[2256,2088,3444,3430,3265,1959,1317,3774,2409,1768,1295,2398,3248,2311,3100,2444,3919,2469,1443,1002,2215,3676,2163,3325,1846,2746]),(67209,[2309,1154,4046,1826,2877,3099,2779,2900,2257,2907,3542,3222,2072,2903,3543,2378,3707,2951,2477,1749,1752,944,3858,1326,3265,1366]),(71822,[2410,3376,2207,3204,2007,1780,2868,1362,2441,3577,2426,3592,1743,3386,3746,2871,3027,4065,2908,2234,3075,1218,2836,3064,1512,4887]),(70122,[2499,2641,2424,2001,3859,2537,2534,3680,2702,3287,3206,2036,1441,2056,2102,537,3012,2568,3560,3156,2531,3779,1984,2067,3539,4384]),(67815,[2996,4363,3744,697,2956,1560,1717,3527,3462,1901,3056,2325,2861,2645,2944,3682,1332,2375,2975,3222,2294,2764,2699,1867,1444,2407]),(63044,[1779,1882,1677,3845,2741,2465,1931,1803,2617,2004,2381,2895,1745,3433,3326,3639,991,2609,2725,4105,340,3041,1417,2358,3589,1706]),(61705,[1938,2536,2388,3120,2237,1399,3421,1437,3362,3997,3650,508,2114,2464,2049,3121,2824,1714,2831,1326,2684,2842,1826,2115,2229,1573]),(62375,[1828,2045,1597,2849,1815,1577,2174,2048,1260,2185,2398,3168,2843,3414,3574,3416,1378,2363,2644,3096,1229,3282,1426,1941,4569,2256])]
private def n7_3 : LNR := [(67542,[2408,3083,2858,2637,3561,2720,3133,2294,2063,2909,2387,2849,2829,2385,1931,2497,2225,2672,2274,2871,2565,2328,2249,3151,2551,2112]),(67783,[2628,2971,1679,1924,2004,3002,1484,1614,3938,3121,2288,3156,3275,1908,3663,1032,3171,2748,2669,3241,3578,3245,2658,3083,2704,999]),(65171,[3492,1701,3236,2134,820,4110,2945,3129,1671,2023,2082,1238,2902,3690,2191,2125,2979,2187,3879,3491,2033,2059,1447,3886,1303,2418]),(69676,[3221,2536,886,2575,2347,4476,3227,3319,3177,2952,3299,3242,2084,2580,2051,3435,1705,3520,1879,917,2405,3707,2439,2465,2326,2906]),(66121,[2035,1848,3351,3374,3104,1479,1558,3884,2583,1823,1288,2749,2878,2469,2718,2643,4324,3080,1459,1295,2413,4027,2063,3266,1905,2505]),(62139,[2249,1973,3171,3343,2323,1558,3788,928,3321,3494,2740,952,1867,2207,2565,3052,2176,1352,3683,807,3155,3057,2137,2178,2365,1698]),(69207,[3068,3631,2376,3262,2233,1767,2876,1410,2272,2737,2682,3577,1670,3422,3891,2400,3100,3643,2730,2276,2782,1250,2112,2613,1206,4221]),(68223,[2467,2758,1754,2540,3634,2255,2674,4180,2247,3316,2559,2014,1825,2723,1986,544,2892,2761,3856,2952,2688,3024,2222,1110,3470,3772]),(66239,[3298,3648,3740,469,2824,1297,2034,3877,3754,2327,2208,1963,2976,2106,3022,3661,740,2840,2847,3167,2311,2508,2935,1743,1498,2446]),(62650,[2943,3448,1932,2555,1939,1647,2916,1035,1950,2238,1981,3534,1442,2910,3477,2095,2871,3627,2443,2018,2927,929,2144,2308,1314,4027]),(61172,[2390,2628,2612,3909,2007,1456,3053,1696,3845,3301,3023,890,1548,1767,1740,3287,2755,1559,3385,1302,2715,2141,1985,2423,2445,1310])]
private def n7_4 : LNR := [(67247,[2441,2925,2751,2376,3439,2728,2876,2331,2156,2814,2357,3011,2719,2541,1645,2770,2336,2690,2386,2880,2864,2158,2028,3110,2788,2127]),(62842,[1652,2762,3098,1927,1847,3316,2544,2435,1767,2813,2562,1753,188,1709,2694,3042,2633,832,835,4163,2919,2919,3955,2849,2575,3053]),(68220,[3022,1837,2931,2918,1252,3721,3257,3132,1467,1829,2657,1048,3151,3854,2896,2570,2733,3339,3409,3766,2725,2518,1660,3272,1242,2014]),(70204,[3395,2361,1091,2726,1957,4601,2767,3699,3681,3280,3293,3564,1983,2601,1964,3593,2032,2888,1996,1106,2274,3196,2293,2789,2168,2906]),(61591,[2005,1465,1486,2477,1888,1512,3057,2069,2661,2476,1980,3160,2978,2824,3377,3217,1709,2555,2242,3534,0,2998,1305,2218,4116,2282]),(59547,[2115,2403,2725,3172,2153,1347,3059,1349,2889,3525,2876,623,1728,1696,2211,3202,2209,1534,3619,1014,2886,2633,1987,2603,2339,1650]),(67120,[2952,3833,2346,2851,2067,1701,3249,1210,2352,2256,2221,3282,1529,3050,3587,2171,3466,3723,2610,2052,2601,1124,2190,2943,1574,4180]),(73054,[2513,2946,1885,2785,3333,1919,3032,4677,2585,3677,2532,2086,1858,2625,2025,958,3057,3001,4006,3185,3003,3044,2821,1520,4240,3741]),(70634,[3382,2789,2203,3068,3349,2365,2988,4014,2712,2620,2655,1914,2249,2399,2153,964,3249,1892,3109,3409,3385,3178,1425,1059,4033,4071]),(68056,[2969,3323,2238,2509,1840,1607,2744,1279,2045,3284,2016,2800,2225,3182,3899,2781,2605,4028,2184,1928,3509,846,2537,2692,2425,4561])]
private def n7_5 : LNR := [(68611,[2092,2639,2466,2987,3374,3052,2459,2418,1990,2961,2991,2042,3280,2625,3012,3240,2090,2445,2712,2596,2693,2413,2414,2455,2445,2720]),(67099,[2583,2945,1311,1937,2807,3358,2025,1485,3270,2759,2399,3563,3233,927,4130,775,2918,2846,3508,3079,3247,3330,2619,2836,2171,1038]),(65414,[2357,1883,884,2778,1979,714,3546,3065,2716,1149,4252,2660,4027,2749,2198,2252,2329,2035,1723,2973,2532,1664,3733,4228,2388,2600]),(72314,[3325,2481,1388,3346,1988,4018,2642,4003,3276,3200,2659,4043,1632,2856,1537,4057,1616,3357,2169,1307,3310,3329,2623,2700,2825,2627]),(71441,[3072,1707,4230,3517,3029,1847,2395,3171,3483,2539,1139,2297,3671,2581,3858,2628,3716,2900,1029,1661,2040,4104,2386,2909,2239,3293]),(70010,[3209,1940,3757,1457,2726,2343,2865,2827,970,2353,4175,3239,1920,2872,3459,3047,3780,3371,2839,1848,2238,2122,3411,2141,4160,941]),(64185,[2738,2983,2110,3152,2272,3169,2742,2726,2373,1855,2488,1620,787,1099,2543,3597,3758,1050,773,4087,3479,2415,3147,2082,2739,2401]),(69023,[3288,2802,1533,2566,2917,2197,3107,4222,2188,4390,1643,1511,2529,2332,2219,611,2860,2355,3592,2949,2098,2482,2742,1375,4317,4198]),(68843,[3550,4207,3395,723,3496,1323,1636,3658,4026,1880,2249,2823,2971,2552,2368,3995,1887,2264,3623,3349,1980,2804,3210,1510,852,2512])]
private def n7_6 : LNR := [(70518,[2494,2944,3117,2549,3432,2762,3080,2255,2169,2982,2327,2555,3109,2339,2307,3105,2306,2845,2402,2712,3090,2427,2501,3125,3114,2470]),(69298,[3016,3430,1070,2278,2595,3456,1908,1929,3711,2668,1531,3001,3493,2369,4209,1668,3247,1967,3642,2746,3526,2660,2959,2624,2777,818]),(66714,[3261,1855,3480,3599,887,4016,2775,3118,1656,1811,2266,888,3400,2669,2201,2452,2230,3470,3623,4209,2588,2238,1927,2325,1443,2327]),(68542,[4002,2386,1122,2534,2231,4233,2503,3507,2810,3153,3082,3079,2166,2304,1895,3686,1446,3325,1890,817,2301,3201,2987,2384,2488,3010]),(68452,[2035,2344,3060,3747,2617,1833,1750,3414,3011,1702,1456,2303,3747,2448,2443,3002,4733,3020,1415,1460,2233,4074,2486,2704,2485,2930]),(61646,[2104,1853,3766,1730,2401,2843,2408,3273,1428,2690,3841,3620,2631,2342,2497,2305,3572,2693,2188,1673,1990,687,2215,675,3218,1003]),(66264,[2017,4073,2626,3137,2076,2024,2759,1339,2454,1872,2313,3143,1007,3108,3384,2306,2675,4089,2578,1813,3586,1230,2510,2306,1711,4128]),(71890,[3218,2982,3093,2504,2869,2591,2576,3676,2474,3471,3253,2207,2017,2444,2075,416,3043,1944,3378,2907,2597,3358,2027,1974,4322,4474])]
private def n7_7 : LNR := [(66982,[2521,2718,2316,1987,3555,2774,3173,2134,2194,2540,2217,2659,2898,2199,1761,2962,2958,2790,2472,2734,2539,2432,2251,2620,2963,2615]),(60200,[1846,3526,2005,2225,2017,3044,2661,2723,482,2325,1931,1861,872,2106,3447,2572,2680,990,737,3268,3150,3025,3663,2049,2379,2616]),(66569,[3467,1721,3158,2756,1174,3717,2796,3402,1491,1432,2587,1016,3048,2831,2468,2445,2626,3243,3202,3644,3565,2255,839,2953,2225,2508]),(66233,[3432,2812,2050,2027,1248,4476,2637,3466,3192,2786,2709,3774,2297,2508,1562,3090,1070,2695,1941,436,2493,2709,2275,2551,2896,3101]),(69024,[2313,2295,4314,3426,2841,1645,1663,3136,2451,1435,1347,3029,2557,2018,2838,2790,3801,2895,2232,1258,2213,4457,2464,3978,2922,2706]),(60264,[2293,2328,3134,2738,2392,1275,2948,877,2778,3541,3254,1054,1959,2613,1831,3161,2564,633,3784,898,3394,3213,1887,1997,2006,1712]),(70899,[2917,2727,2628,3270,2295,1449,2234,1287,2385,3127,2137,3961,1770,2845,3392,3296,2799,3996,3112,2628,4036,1248,2474,2565,1683,4638])]
private def n7_8 : LNR := [(68518,[2760,2761,2597,2863,3516,2846,2234,2245,2045,2840,3072,2808,2971,2252,2304,3227,2860,2029,2644,2824,2211,2505,2248,3066,2243,2547]),(68956,[2797,3325,1316,2251,2495,3160,962,1476,3475,2439,2707,2549,3151,1854,3980,1550,2977,3471,3108,2795,3513,3057,3296,3212,3205,835]),(63954,[2514,1803,1647,3153,2959,1543,3354,2179,2697,380,3265,3028,3566,3095,1563,1537,1641,1349,2343,2542,3319,2153,4007,2808,2541,2968]),(64417,[3173,2242,2382,2693,1901,1106,3095,2169,2858,832,3670,3204,4037,2767,1184,1584,1932,1282,2157,2441,2561,2262,4063,2853,2948,3021]),(62543,[2851,852,3612,3222,2936,1396,914,3579,2407,2346,813,2081,3403,2461,2651,2595,3156,3313,1082,1097,2903,3196,1892,3102,2080,2603]),(65782,[1696,1135,3960,1636,2763,3404,2818,2888,1973,2576,3840,3465,2276,2811,2977,2327,4144,3325,2648,1762,1437,780,3692,1001,3175,1273])]
private def n7_9 : LNR := [(69127,[2622,2885,2670,2692,3666,2755,2735,2011,2280,2936,2515,2734,3003,2594,1887,3155,2650,2574,2132,3089,3016,2460,2234,2660,2748,2424]),(67219,[2985,2984,1381,1777,2009,3287,1316,1564,3131,3386,2400,2878,3750,2477,4184,1166,2949,2220,2891,2789,3733,3058,2612,2699,2608,985]),(62951,[2462,1644,1799,3662,2542,1267,2933,2432,2155,596,3367,3449,3783,2048,1571,1538,1341,1665,2757,2551,3303,2111,3945,2804,2234,2992]),(72878,[3837,2648,1484,2557,2066,4572,3245,3430,3643,2806,2742,3944,2061,3217,1862,3846,1922,2686,2465,553,2361,3284,2729,3106,2943,2869]),(64474,[2380,2320,3525,3852,2562,1456,1338,2830,2665,1918,1141,2229,3186,2607,1812,2024,3949,3547,820,1467,1664,4130,3141,2984,2218,2709])]
private def n7_10 : LNR := [(67494,[2593,2887,2376,2792,3611,2681,2336,2552,1959,2970,2129,2837,2833,2315,1985,3066,2443,2589,2611,2721,2721,2031,2328,3244,2627,2257]),(66456,[3380,1985,1862,1833,2911,3505,1517,1065,4151,2610,1956,2575,3166,1924,3828,963,2927,2594,2678,2939,4009,2806,2338,2728,2866,1340]),(67963,[2488,1524,3192,2392,1082,4171,2743,2418,1952,1838,2367,1653,3001,2510,1489,3195,3099,3881,4351,4018,2825,2687,2311,2697,1231,2848]),(69909,[3786,2762,1537,3085,2510,4599,2833,3127,3625,2714,3848,3323,2154,3621,1667,3148,1781,2933,723,1420,2514,3277,1745,2104,2377,2696])]
private def n7_11 : LNR := [(68262,[2346,2744,2326,2309,3325,2981,2236,2311,2414,2819,2178,2746,3229,2655,2157,3261,2978,2140,2899,2612,2433,1982,2503,2881,2594,3203]),(66294,[1155,2515,2960,2437,1538,3269,2593,2887,2214,3743,2437,2623,1126,2137,2749,2915,3061,1082,64,4576,2899,2960,4241,2847,2256,3010]),(61576,[3614,1505,2903,2305,779,4079,3046,2865,916,2345,1589,974,3157,3374,2104,1672,2261,2721,3818,3206,1850,2373,2118,3053,641,2308])]
private def n7_12 : LNR := [(69140,[2957,3157,3155,2876,2861,2268,3042,2521,2104,2879,2682,3005,2708,1952,2202,2407,2117,2884,2552,2893,2653,2672,2398,3386,2735,2074]),(68851,[2160,2748,1319,1966,2615,3324,977,2159,3680,3326,2256,3026,3531,2431,4049,1643,3138,2859,3069,3143,4008,2728,2175,2999,2778,744])]
private def n7_13 : LNR := [(67525,[2384,2955,3126,2363,2993,2843,3417,2410,2467,2416,1774,2978,2181,2295,2195,2501,2091,2839,2510,2687,2799,2600,2482,3115,3007,2097])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2561 170526746 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2561 170526746 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2561 170526746 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [1096575,1095647,1096191,1162206,1162871,1161725,1163196,114143]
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
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  let ssq := gridSumSq G
  if 1423 <= ssq && ssq <= 1442 then
    let scb := gridSumCube G
    if 0 <= scb && scb <= 11570 then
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
          if detNat a b c d != 0 && oid < 8 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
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
private def lw_0 : List Nat := [417632,6432,108833,404834,316034,209632,112834,4833,108034,214432,419234,113633,305634,16832,407232]
private def lw_1 : List Nat := [419363,41284,419365,252454,405541,251686,405539,41252]
private def lw_2 : List Nat := [110432,212034,316833,8834,313632,315234,405633,409634,412832,11232,335525,84774,419366,89381,964,335523]
private def lw_3 : List Nat := [89379,81572]
private def lw_4 : List Nat := [116032,304032,206434,18434,208033,168611,21508,252453,326310,177830,168613,61028,252451]
private def lw_5 : List Nat := [89382,326309,1156,326307,81380,98595,414758,98597]
private def lw_6 : List Nat := []
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [4034,216834,212833,318432,105632,12032,408032,310434,414434,104033,84773,410150,81188,84771,336291,1348,93990,336293]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [308832,217633,211234,13634,115232,251683,61444,173221,167846,251685,336294,173219,21092]
private def lw_11 : List Nat := [93987,80996,1540,330915,405542,93989,330917,98598]
private def lw_12 : List Nat := []
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [204832,9633,107234,117634,219232,335526,257061,167845,168614,21124,167843,257059,61412]
private def lw_15 : List Nat := [257062,410149,41060,414755,41476,410147,247078,414757]
private def lw_16 : List Nat := []
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [61220,247075,177827,21316,173222,177829,247077,330918]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := []
private def lw_21 : List Nat := []
private def lw_22 : List Nat := []
private def lw_23 : List Nat := [206471,316071,108071,414471,404871,117671,310471,212071,8871,13671,419271,107271,4071,18471,211271,315271,112871,409671]
private def lw_24 : List Nat := [216871,305671]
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 8)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2651 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 8701 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 4242 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 3 =>
    have hlt : ∀ p ∈ cP3, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 3) = gridOfPts cP3 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP3 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP3 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 10281 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 4 =>
    have hlt : ∀ p ∈ cP4, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 4) = gridOfPts cP4 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP4 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP4 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 2639 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 5 =>
    have hlt : ∀ p ∈ cP5, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 5) = gridOfPts cP5 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP5 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP5 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 10831 32 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 6 =>
    have hlt : ∀ p ∈ cP6, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 6) = gridOfPts cP6 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP6 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP6 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 10445 32 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 7 =>
    have hlt : ∀ p ∈ cP7, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 7) = gridOfPts cP7 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP7 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP7 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2561 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 8 => omega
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
    (hlo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1442)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11570)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 →
      1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1442 →
      0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11570 →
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
  have hφ_lo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1442 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11570 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 8, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1442)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11570)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1423 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1442) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (0 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11570) = true := by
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
    (hssq_lo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1442)
    (hscb_lo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11570)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hnopar5 hpar4 hSsqLo hSsqHi hScbHi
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
  have hssq_lo : 1423 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1442 := by rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 0 <= gridSumCube (gridOfSet S0) := Nat.zero_le _
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11570 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B3S3T1Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  Support14H2B3S3T1Proof.solution_aux
