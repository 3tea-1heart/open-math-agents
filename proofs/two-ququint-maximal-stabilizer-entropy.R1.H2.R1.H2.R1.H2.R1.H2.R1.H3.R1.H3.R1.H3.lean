import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
namespace Support14H2B3S3T3Proof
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
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,8,10,11,12,15,16]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,4,5,7,8,9,7,11],[0,11,0,1,1,6,2,3,4,11,7,8,8,7],[1,0,11,0,1,5,6,2,3,10,11,7,9,8],[1,1,0,11,0,4,5,6,2,9,10,11,10,9],[0,1,1,0,11,3,4,5,6,8,9,10,11,10],[2,6,5,4,3,11,0,1,1,2,3,4,7,8],[3,2,6,5,4,0,11,0,1,6,2,3,11,7],[4,3,2,6,5,1,0,11,0,5,6,2,10,11],[5,4,3,2,6,1,1,0,11,4,5,6,9,10],[7,11,10,9,8,2,6,5,4,11,0,1,2,3],[8,7,11,10,9,3,2,6,5,0,11,0,6,2],[9,8,7,11,10,4,3,2,6,1,0,11,5,6],[7,8,9,10,11,7,11,10,9,2,6,5,11,0],[11,7,8,9,10,8,7,11,10,3,2,6,0,11]]
private def cU0 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(5,10,13,20000),(5,10,13,20000),(6,9,13,20000),(6,9,13,20000),(7,8,9,20000),(7,8,9,20000),(7,8,9,20000),(8,11,12,20000),(8,11,12,20000),(7,8,9,20000),(2,9,11,20000),(2,9,11,20000),(6,9,13,20000),(2,11,12,20000),(2,11,12,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000),(3,9,11,20000),(3,9,11,20000),(8,11,12,20000),(2,11,12,20000),(2,11,12,20000),(8,11,12,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(7,9,13,20000),(7,9,13,20000),(5,11,13,20000),(5,11,13,20000),(4,9,11,20000),(4,9,11,20000),(5,11,13,20000),(5,11,13,20000),(3,9,11,20000),(3,9,11,20000),(7,9,13,20000),(7,9,13,20000)],[(4,9,11,20000),(4,9,11,20000),(5,8,10,20000),(8,9,13,20000),(8,9,13,20000),(5,8,10,20000),(5,8,10,20000),(5,11,12,20000),(5,11,12,20000),(5,8,10,20000),(5,11,12,20000),(5,11,12,20000),(4,9,13,20000),(4,9,13,20000),(4,9,11,20000),(4,9,11,20000),(8,9,13,20000),(4,9,13,20000),(4,9,13,20000),(8,9,13,20000)],[(8,9,12,20000),(8,9,12,20000),(6,11,12,20000),(6,11,12,20000),(8,9,12,20000),(8,9,12,20000),(6,11,12,20000),(6,11,12,20000)],[(5,6,11,20000),(5,9,13,20000),(5,9,13,20000),(5,6,11,20000),(5,6,11,20000),(5,6,11,20000),(7,11,12,20000),(7,11,12,20000),(8,10,12,20000),(8,10,12,20000),(5,9,13,20000),(5,9,13,20000),(8,10,12,20000),(8,10,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(51937,[2412,1960,2184,2067,1539,2119,1544,1964,1605,2584,2244,1838,1760,2105,2142,2530,1979,2043,1981,1768,1687,2280,1653,1835,2034,2080]),(55634,[2398,2274,1298,1616,2084,1734,2627,2197,2184,1635,1991,2791,2860,2880,2556,2866,3209,2058,1509,2338,2158,2899,1783,1785,1051,853]),(56931,[2255,2048,1350,1315,2840,2184,691,2650,2721,2981,1973,2814,1887,1143,2472,2036,2403,2860,2525,2794,2599,1775,2551,1429,2322,2313]),(57290,[2357,1911,1338,1738,2923,2440,852,2534,2677,2944,2042,3148,1704,826,2704,2166,2374,2533,2438,2861,2506,1672,2530,1499,2310,2263]),(57353,[2777,2359,1719,1624,2177,2260,2619,2091,2124,1437,2158,2845,2947,2773,2598,3192,3247,1676,1550,2304,2289,2500,2173,1735,1257,922]),(50921,[1200,1049,1360,1418,2259,1131,2137,1967,1705,1797,1866,2013,2971,2787,2644,2090,2150,2030,1733,828,2151,1415,2135,2216,1824,4045]),(54391,[2784,1993,2012,2261,1813,2512,2588,3464,1990,1771,2434,2199,2241,2471,2703,481,1839,2531,2131,2278,381,1449,2177,2070,1669,2149]),(58907,[2199,3221,2212,2567,2556,1974,2412,2619,923,1645,1664,1709,3028,1105,3057,2447,1603,2398,2410,2427,2217,2641,1550,2719,3344,2260]),(56673,[2772,1784,2967,1625,2432,2692,2283,813,2303,3058,1265,2014,2750,3141,2694,1480,1060,1469,2152,2166,2398,1873,2838,2177,2958,1509]),(53009,[1366,2071,2698,2460,2138,1272,2565,2409,3359,1082,1463,1840,666,2591,2231,3250,1383,2469,3338,1857,1902,1808,2065,969,1914,1843]),(54425,[2256,1570,1514,2640,2372,2177,2162,3476,2185,2337,2384,269,1699,2123,1858,2316,1619,1214,1833,2408,3283,2030,2526,2916,1537,1721]),(54509,[2532,2083,2826,1556,1997,1282,2173,1870,1344,1910,2231,3070,1195,2192,1010,2134,2623,2075,2456,2680,2243,1211,1918,3951,1868,2079]),(52454,[1460,2443,2796,2453,2124,1641,2532,2486,2688,1422,1090,1938,667,2249,2357,2345,2444,892,3606,1944,1808,1873,1975,931,2186,2104]),(51518,[1637,3914,647,2167,2217,2866,2137,1566,2142,1979,2355,2048,1767,2704,907,1692,1505,2269,1653,1423,2158,1642,1770,2070,2259,2024])]
private def n0_1 : LNR := [(50358,[2121,1944,2233,1843,1521,1970,1540,1886,1544,2379,2383,1817,1885,1919,1877,2408,1798,2266,1975,1783,1718,2242,1884,1700,1922,1800]),(55017,[2562,2078,1257,1790,1868,2205,2428,1933,1883,1119,1856,3148,2825,2837,2456,2898,2854,1962,1613,2493,2429,2822,1879,1708,1087,1027]),(56308,[2187,1877,1257,1248,2750,2170,1185,2536,2734,3125,2085,3073,1456,1059,2877,1763,2141,2814,2330,2773,2709,2006,2075,1461,2260,2357]),(55047,[1842,2054,1097,1294,2657,2195,583,2916,2566,2893,1696,3319,1805,1281,2489,1877,2059,2158,2346,2820,2352,2123,2259,1510,2384,2472]),(49192,[1762,2129,2046,2084,1921,1847,1567,740,3584,1242,1465,1240,2130,1073,1750,1669,2604,1804,1090,2798,1188,2489,1947,2503,1990,2530]),(50671,[949,1395,1727,1563,2185,1398,2446,1847,1366,1805,1882,1986,2887,2300,2721,1977,2172,2238,1603,1241,2279,1181,2342,1893,1561,3727]),(55855,[2872,1979,2172,2263,1628,2669,2227,3304,2154,1608,2570,1958,2177,2817,2675,740,2212,2930,1964,2325,641,1400,2273,2051,2141,2105]),(58155,[2742,3168,1887,2304,2773,1827,2250,2318,910,1943,1744,1505,2824,1124,3000,2511,2017,1889,3109,2123,1736,2892,1343,2900,2856,2460]),(55458,[1438,3815,930,2920,2616,2878,2193,1169,2388,2126,3293,2461,1554,2545,1752,2075,1026,2084,2040,1359,2168,1937,2381,2478,1849,1983]),(53047,[2217,2695,2585,2294,1551,1328,2287,2769,3276,1403,1115,1794,1564,2481,2026,2746,1844,1847,3343,1456,2240,1208,1880,1061,1992,2045]),(50824,[2067,1250,1304,2689,2316,2281,2268,3365,1618,2244,1623,675,1586,1789,1513,1913,1506,1238,1657,2384,3045,2246,2641,2724,1259,1623]),(53909,[1982,1268,1724,2527,2376,2248,2404,3577,2390,2688,2279,456,1663,2176,2092,2488,1517,1435,1318,2391,3231,1961,1795,2678,1660,1585]),(51869,[1575,2527,2621,3044,1189,1066,2430,2187,2768,1503,1260,2182,1365,2238,2314,1930,1886,1577,3611,1893,2321,1578,2320,803,1921,1760])]
private def n0_2 : LNR := [(51008,[2261,1720,2217,1895,1807,2031,1568,1819,1801,2380,2606,1780,1828,1941,1999,2402,1866,2063,2167,1824,1646,2301,1551,1891,1856,1788]),(54931,[2034,1874,1476,1439,2190,2029,2793,1853,1861,1197,2007,3078,2679,2548,2411,2958,3016,2030,1709,2648,2031,2970,2290,1710,1302,798]),(58259,[2075,2110,1357,1416,2464,2358,635,2679,3138,2925,2256,3004,1838,1377,2958,2060,2374,2526,2697,2891,2681,1660,2143,2022,2278,2337]),(55006,[2720,1741,2497,1769,2212,2362,2334,771,2390,3503,997,2056,2993,2903,2269,1392,1291,1536,2705,1883,2246,1680,2698,2296,2614,1148]),(49377,[2311,2041,1731,2591,1258,1741,1228,911,3289,1072,1369,1492,2175,1351,1951,1075,2605,1765,1359,2337,1829,2706,2108,2441,2136,2505]),(51654,[1391,958,1718,1974,2951,1267,1855,1534,1376,1591,2276,1922,2934,2549,2612,1866,2022,2329,2005,1225,2480,1422,2257,1889,1656,3595]),(57105,[3095,1862,2173,2027,1997,2392,2747,3162,1901,1657,2946,1934,1949,2808,2321,795,2187,2784,2168,2678,285,1815,2862,1815,2455,2290]),(60280,[1886,2094,3391,2219,1790,2420,3065,2869,2866,2941,2617,2880,2839,1936,844,1613,2037,2131,1999,1786,2719,3413,1473,1732,1698,3022]),(54307,[1752,3534,592,2572,2368,2399,2619,1209,2194,2251,2971,2243,998,2669,1890,1451,1748,2465,2042,1131,2593,2230,1792,2143,2456,1995]),(52258,[1885,2432,2645,2367,1771,1458,2483,2517,2896,1256,931,1827,901,2501,2171,2642,1918,1609,3747,1657,2053,1698,1907,978,1838,2170]),(53428,[2248,2720,3101,2245,2245,363,2347,2061,1422,2526,1751,2686,1447,1573,1708,1961,2645,2793,1406,2325,2069,1157,1846,3299,1776,1708]),(52842,[2337,1108,1269,3375,2374,2363,2038,3266,1599,2237,1760,905,1881,1995,1274,2392,1860,1326,1509,2538,3231,1946,2229,2155,2187,1688])]
private def n0_3 : LNR := [(50733,[2032,1649,2137,1981,1579,2089,1667,1873,1734,2349,2574,2132,1918,1827,2046,2305,1830,1794,2193,1689,1509,2230,1716,1928,2176,1776]),(56425,[2131,1992,1390,1717,2308,1826,2425,2071,2173,1529,2197,2721,3161,2823,2439,3266,3460,2250,1655,2302,2050,2539,2083,1929,1577,411]),(58863,[2237,3074,2401,2068,2926,2254,2251,2602,949,1784,1551,1218,2392,1594,3010,2822,1850,2339,2549,2310,1908,3010,1166,2815,3358,2425]),(55024,[2449,1789,2482,1654,2477,2025,2296,892,2563,3229,1247,1739,3031,3007,2425,1500,906,1795,2631,2243,2304,1926,2451,2400,2292,1271]),(50835,[2140,1918,2487,2135,1798,2350,1721,948,3649,795,1819,1297,2190,846,2129,1676,2473,1966,1167,2301,1872,2196,1984,2454,2307,2217]),(54298,[1445,1222,1946,1599,2583,2127,1873,1709,1360,1597,2455,1930,2963,2685,2714,2408,2391,1702,1928,1152,2388,1319,2711,2073,1884,4134]),(53872,[2126,2176,3031,1928,2237,1342,1614,1980,1258,2114,1817,3009,970,2411,1088,1895,2805,2215,2216,2352,2463,1329,1848,4117,1667,1864]),(61600,[1983,2240,3043,2581,2339,2307,2305,2471,2764,2922,2839,2106,3205,1879,626,2134,2678,2767,2646,1853,2323,3283,2131,1696,1801,2678]),(54005,[2127,3569,567,2293,2515,2567,2553,1348,2374,1858,2773,2385,1178,2615,1392,2274,960,2771,1894,1112,2064,2066,2208,2331,2090,2121]),(62009,[2152,1518,2834,3333,1924,2394,2930,2244,2414,2535,2778,2871,2692,2195,973,1709,2226,2679,2704,2533,2481,3381,1705,1799,1999,3006]),(52803,[2651,2622,2995,2162,2501,961,1747,1709,1283,2376,1799,2885,1219,2339,1345,2005,2533,1758,1503,2876,1899,1290,1579,3090,1426,2250])]
private def n0_4 : LNR := [(52297,[2262,2034,2362,2278,1754,2020,1455,1988,1878,2497,2134,1891,1878,2153,2281,2572,1776,2230,1824,1721,1720,2317,1520,1938,1792,2022]),(57107,[2723,1930,2040,2610,1704,3072,2513,3119,1667,1895,2309,1875,1644,3028,3034,780,2332,2509,2282,2613,208,1794,2882,2151,1815,2578]),(57999,[2344,3277,2268,2462,2585,1806,2533,2339,668,1584,1712,1518,2839,1044,3099,2116,1749,2263,2665,2671,2318,2808,1516,2408,3195,2212]),(56340,[2482,1615,3090,1459,2664,2041,2324,1198,2417,3200,1426,1940,2458,3220,2326,1434,1239,1903,2018,1958,2480,2097,2630,2103,3460,1158]),(51838,[2472,1840,2161,2288,1898,2095,1485,1022,3928,795,1999,1452,2266,1060,2114,1458,2565,1867,1473,1730,1568,2587,2189,3015,2281,2230]),(50104,[1802,1130,1043,2789,1878,1769,2797,3329,2047,2896,1998,373,1468,1617,1733,1816,1696,1428,1457,2712,3005,1896,2208,2637,1279,1301]),(55197,[2352,2627,3223,1552,2264,1525,2278,2131,1310,2299,1486,2699,814,2016,1157,2108,2913,2567,1992,2216,2312,1467,2245,3944,1564,2136]),(60338,[1692,1986,2906,2564,2074,2448,3070,2240,2503,2762,2696,2957,3024,1863,981,1849,1846,2125,2489,2383,2365,3478,1679,1922,1422,3014]),(51712,[1686,2885,1093,3078,2867,3589,2770,873,1779,2177,2361,2431,1612,1493,1405,2171,1939,2343,1714,1086,2157,882,1692,1736,2243,1650]),(60486,[2052,2070,3147,1877,2143,2522,2815,2452,2467,2804,2982,2154,2658,2196,901,1609,2537,2198,2499,2114,2672,3445,1644,1504,1750,3274])]
private def n0_5 : LNR := [(51619,[2114,1855,2001,1885,1752,1888,1910,1788,1624,1822,2497,2287,1859,1797,1936,2331,1224,1880,2298,2303,1864,2325,2389,1945,1975,2070]),(55425,[2007,1789,1683,1438,1685,2707,3119,2047,2190,1043,1980,3158,2956,2582,2671,2862,2725,2104,1452,2546,2592,2560,1538,1712,1420,859]),(56334,[1440,2555,1754,1522,2405,2443,615,2580,2437,3069,1905,3137,1628,1287,3001,1783,2444,2477,1912,2768,2642,2152,2512,1221,2284,2361]),(53929,[1959,1929,1227,1880,2896,1892,517,2341,2161,2490,2034,2774,940,2032,2595,655,2352,2844,2351,2671,3346,2638,1859,1049,2360,2137]),(55570,[1572,1436,1551,1372,1902,1425,2418,1528,1598,2107,2864,1383,2740,2571,2529,2437,3045,2438,2780,1391,2860,1259,2668,2162,2117,3417]),(54616,[2650,2430,1973,1914,1643,2641,2321,3191,1751,1700,2435,1626,2251,3052,2044,877,1975,2809,1660,3055,576,1242,2362,1828,2369,2241]),(56222,[2390,3516,2729,2856,2246,1232,2683,2360,760,1741,1892,1679,2965,527,3283,1790,1929,2493,2208,1942,2527,2201,1442,2226,2822,1783]),(50558,[1725,2654,2917,2193,1552,1819,2043,2691,2878,1396,795,1678,1273,2267,1621,2614,1968,1926,3265,1332,1901,1387,2061,795,1829,1978]),(52599,[2066,1227,1537,2630,1861,2406,2330,3601,2187,2467,2178,477,1883,1435,1827,2127,1687,1481,1782,1989,3401,1765,2596,3056,1171,1432])]
private def n0_6 : LNR := [(50643,[2106,1768,2237,1932,1270,2251,1599,1856,1526,2090,2438,2044,1913,1786,1991,2277,1673,2138,2201,1789,2013,1940,1961,1943,2149,1752]),(55601,[2068,1748,1395,1725,1916,2376,2363,2376,1993,997,1799,3150,2840,2754,2366,2759,2975,2200,1837,2094,2514,2888,2233,2102,1564,569]),(54674,[1321,1685,1586,1881,3241,2337,535,2379,2538,2480,2007,3041,1518,1423,2561,2052,1670,2776,2172,3507,2440,1948,1910,1362,2039,2265]),(49570,[2303,2391,1858,1645,1564,2117,1267,1035,3267,1057,1566,941,2070,1555,1391,1562,2860,1858,1124,2366,1517,2820,1963,2289,2470,2714]),(52913,[1220,1027,1506,1743,2350,1503,2175,1958,1521,1820,2014,1822,3036,2542,2535,2205,2325,2327,2068,981,2420,1419,2478,2243,1999,3676]),(58035,[2389,2058,2443,2440,1890,2921,2358,2800,1729,1709,2978,1657,1862,3091,2498,683,2581,2894,2366,2987,771,1697,2863,1937,2204,2229]),(52431,[1753,3538,758,2578,2700,2518,2683,1433,2130,2120,2692,2442,1178,2380,1320,1566,1270,2265,1693,655,2185,2182,2455,2208,1952,1777]),(53776,[1734,2570,3050,2547,2078,1313,2455,2551,3038,1057,1490,1761,1238,2368,1888,2798,2029,1701,3494,1663,2032,1394,2305,877,2518,1827])]
private def n0_7 : LNR := [(51051,[2023,1884,2268,2029,1455,1920,1448,1808,1538,2075,2663,1941,2008,1941,1883,2286,1666,2051,2223,2086,1854,2253,2064,1922,2041,1721]),(54116,[1771,1617,1840,1259,2245,2014,3142,2203,2055,949,1744,2977,2171,2530,2565,3159,2471,2595,1546,2103,2054,3086,2225,1911,1269,615]),(53421,[2894,1616,2280,1309,2293,2523,2394,797,1993,3410,718,1740,2316,2962,2498,1432,1402,1384,2712,1777,2053,2366,2411,1946,2592,1603]),(51049,[1986,1863,2069,2288,1621,1685,1653,868,3574,782,1701,1659,1970,1513,1971,1383,2550,1841,1381,2692,1812,2595,1928,2767,2504,2393]),(50301,[1066,630,1427,2178,2826,1792,1967,1419,1320,1903,1925,1778,2759,2476,2103,2314,2764,2289,2104,1236,2044,920,1851,1692,2060,3458]),(59441,[1747,1924,3095,2905,1752,2605,2624,2650,2519,2813,2213,2983,3145,1999,652,1720,1962,2088,2181,1801,2185,3331,1690,2029,1818,3010]),(54536,[1993,3479,600,2695,2435,2937,2848,1064,2027,2119,3089,2615,1326,2335,1517,2102,1509,1731,1809,1309,2204,1631,2486,2170,2454,2052])]
private def n0_8 : LNR := [(51612,[1373,2231,2463,1978,1268,2206,1802,1976,1750,2264,2312,1743,2063,2080,2371,1947,2016,2153,1862,2085,1879,2186,1700,1964,2059,1881]),(61293,[2565,2479,1438,3439,1878,2017,2276,2363,962,1930,1621,1954,2798,1725,2744,3220,2419,2325,2798,2299,2404,2973,1581,2725,4096,2264]),(54353,[2563,1799,2580,2242,2585,2933,2615,452,2040,3370,874,1647,2718,2387,2361,1690,1308,2040,2236,2283,2140,1437,2687,1973,2100,1293]),(51928,[2609,1763,2060,2171,1477,2092,2114,1160,3526,1346,1541,1541,1564,1078,2203,2068,2643,1367,1147,2066,1552,2709,2298,2477,2450,2906]),(54745,[2160,2417,3025,1529,1842,1820,1611,1856,1386,2183,1796,3065,1027,2133,870,2282,2942,2204,2339,2602,2232,958,2315,4160,1826,2165]),(58795,[2254,1742,3346,2086,2168,2389,2923,2592,2398,2631,2903,2824,2820,1475,563,1941,1809,2606,2086,1803,2666,3030,1653,1533,1781,2773])]
private def n0_9 : LNR := [(51806,[2424,1852,2208,1941,1739,2114,1982,1995,1771,1776,2335,2257,2419,1567,1655,2276,1386,1925,2105,2278,1911,1564,2277,1853,2157,2039]),(51415,[1768,1948,1803,1212,2182,2148,2629,2426,1597,961,1935,3170,2484,2373,2153,2192,2825,1538,1206,1729,2466,3075,2239,1422,1526,408]),(56398,[2212,2305,1219,1479,2877,2245,401,2815,2637,3205,1903,3401,1651,939,2882,1745,2508,2290,2185,3067,2697,1847,2103,1100,2202,2483]),(54143,[949,1362,2248,1832,2520,1536,2057,1433,1439,1722,2674,1545,2672,2813,2741,2311,2558,2127,1801,1636,2548,1443,2818,1739,1801,3818]),(56815,[2788,1806,2365,2648,2003,2972,2308,3361,2135,1736,2594,1896,2091,2882,3247,698,2418,2923,1901,2295,239,1228,2267,2128,1730,2156])]
private def n0_10 : LNR := [(51843,[1868,1821,2180,1927,1262,2429,1744,1799,1566,1975,2441,1969,1916,1817,1884,2525,1715,2176,2339,2078,1997,2150,2040,2066,2234,1925]),(54915,[2305,1748,1825,1833,1965,2206,2712,2221,1771,1195,1987,3174,2504,2621,2468,2864,3210,2092,979,1908,2465,2634,2558,1339,1872,459]),(52541,[2476,1720,1907,2333,1429,1958,1641,1317,3945,1208,2323,1973,2141,1043,2234,1598,2764,1312,1119,1777,1760,2166,2086,2945,3037,2329]),(49486,[761,1081,1782,1431,2729,998,1969,1820,1376,1967,2590,1985,3092,2177,2076,1855,2542,1831,1998,976,2115,912,2382,1882,2042,3117])]
private def n0_11 : LNR := [(52714,[1550,2041,2530,2027,1492,2414,1469,2012,1913,2322,2235,1877,1776,2259,2313,2326,1917,2286,1825,1879,2160,2275,1645,2182,2077,1912]),(56075,[2667,1816,2619,1428,2398,1905,2187,625,2797,3504,1380,1871,3159,3305,2418,1445,1079,1880,2582,2231,2332,1752,2656,2284,2818,937]),(51436,[1982,1992,2000,2218,1576,1943,1973,1089,3468,1706,1401,1278,1873,884,1741,1955,3147,2123,1131,2137,1141,2557,2794,2436,2437,2454])]
private def n0_12 : LNR := [(51255,[2435,1994,1965,1575,1969,1764,2018,1998,1661,2098,2641,1962,2112,1784,1624,2336,1694,1669,2140,2231,1661,2076,1824,1683,2238,2103]),(57003,[2812,2349,2140,1623,2433,2255,1988,2238,1904,1403,2063,2521,2824,2976,2622,3495,3162,2094,1193,1840,2260,2998,2502,1396,1087,825])]
private def n0_13 : LNR := [(52156,[1804,1841,2143,1930,1529,2120,1873,2148,1994,2493,2300,2081,1834,2164,2310,2490,1835,1709,1939,1839,1619,2326,1408,2127,2396,1904])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 2359296 2080 112486400 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 2359296 2080 112486400 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 2359296 2080 112486400 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,6,7,8,9,11,12,13,15,20]
private def cSh1 : LNN := [[11,0,1,1,0,3,4,5,6,8,9,10,7,2],[0,11,0,1,1,2,3,4,5,7,8,9,8,3],[1,0,11,0,1,6,2,3,4,11,7,8,9,4],[1,1,0,11,0,5,6,2,3,10,11,7,10,5],[0,1,1,0,11,4,5,6,2,9,10,11,11,6],[3,2,6,5,4,11,0,1,1,2,3,4,11,8],[4,3,2,6,5,0,11,0,1,6,2,3,10,9],[5,4,3,2,6,1,0,11,0,5,6,2,9,10],[6,5,4,3,2,1,1,0,11,4,5,6,8,11],[8,7,11,10,9,2,6,5,4,11,0,1,6,11],[9,8,7,11,10,3,2,6,5,0,11,0,5,10],[10,9,8,7,11,4,3,2,6,1,0,11,4,9],[7,8,9,10,11,11,10,9,8,6,5,4,11,2],[2,3,4,5,6,8,9,10,11,11,10,9,2,11]]
private def cU1 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(3,9,11,20000),(2,9,11,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(8,9,12,20000),(8,9,12,20000),(1,9,12,20000),(2,10,12,20000),(3,11,12,20000),(3,11,12,20000),(2,10,12,20000),(1,9,12,20000),(2,9,11,20000),(2,9,11,20000),(8,9,12,20000),(1,9,12,20000),(1,9,12,20000),(8,9,12,20000),(7,10,12,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(3,9,11,20000),(3,9,11,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000)],[(3,9,11,20000),(4,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,10,13,20000),(6,11,13,20000),(6,11,13,20000),(5,10,13,20000),(7,8,9,20000),(7,8,9,20000),(7,8,9,20000),(8,10,12,20000),(8,10,12,20000),(7,8,9,20000),(3,9,11,20000),(3,9,11,20000),(5,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(5,10,13,20000),(4,9,11,20000),(4,9,11,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000)],[(4,9,11,20000),(4,9,11,20000),(4,9,11,20000),(4,9,11,20000)],[],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(62635,[2478,2628,2129,1965,2006,2267,3020,2321,2731,2001,2590,2840,1519,2069,2688,2217,2885,2300,2560,2947,2282,2513,3132,2347,1937,2263]),(67734,[1138,2977,3386,2240,2206,1301,2280,1608,3405,1402,1933,2799,3321,2838,2705,3691,977,3342,2436,2859,3167,3508,3384,3237,3140,2454]),(64701,[3663,3398,2710,2506,1990,2718,2285,515,1690,1629,2742,3220,3800,2685,1900,1965,3963,878,3329,1618,3290,3783,1608,1644,3034,2138]),(62770,[4184,3097,1582,2004,2388,2283,2383,729,2622,1230,2001,2730,3898,3536,2471,1875,3383,954,2417,1360,2989,2957,1764,2363,2687,2883]),(67298,[1058,3266,3685,3017,2276,1456,1925,1313,3290,1480,1133,3052,2333,2602,3325,3457,1289,3467,2564,3108,3656,3204,2555,2655,3262,2870]),(69606,[1899,2853,2578,2833,3103,1816,921,2984,2764,3879,2952,2307,2189,2032,3951,1878,4163,1755,2553,1840,1612,2267,3515,3359,3889,3714]),(62214,[2241,1452,3786,1719,3450,2749,3404,2550,2442,1556,3138,1638,1663,3852,2355,2587,1831,863,2594,3442,1496,1433,1158,3311,3409,2095]),(63404,[1224,2849,3624,3173,1380,2980,2554,3190,3117,2816,2981,1307,2324,2968,2048,1881,2348,1986,3344,1129,3942,1975,2423,2046,556,3239]),(71287,[3196,2295,1323,2706,3090,1481,2882,3461,2843,2363,4206,1761,3854,2929,3774,2418,2993,4098,2893,3061,3395,2066,2204,2183,2369,1443]),(68764,[3038,2305,2931,2563,2979,1513,4844,4111,1293,3006,2071,2889,1718,2633,1002,3434,2188,2907,2473,1280,2372,4233,2500,2014,3067,3400]),(64682,[3341,1464,2765,2161,2182,3159,1785,3847,3979,1775,2298,3304,4117,455,1164,2465,2297,2408,3227,2964,1299,1621,2313,2112,2638,3542]),(64856,[2138,2753,2430,2518,4199,4064,4153,1422,3376,3364,1388,2252,3130,1812,2484,1326,2067,3114,1181,1781,2702,2005,3035,2459,2583,1120]),(51578,[2421,2344,2528,2889,569,952,1456,3491,699,2730,1169,1749,2414,1705,1982,1371,2430,2732,1190,2705,1809,2431,1282,3379,2280,871]),(59958,[1718,1330,1000,2090,1961,2927,2084,627,1078,3541,3540,3231,2092,2362,2805,3176,1908,3719,2201,2145,2061,2173,1470,3275,1826,3618])]
private def n1_1 : LNR := [(62188,[2091,2953,1966,1953,2091,2195,2490,2694,2710,2037,2775,2586,1611,2176,2513,1900,2894,2283,2544,3045,2208,2916,2868,2271,2091,2327]),(68293,[2267,2484,3595,1825,2707,961,2249,1248,3648,1289,1670,2505,2666,3038,2054,2807,772,3061,3481,3144,3470,3522,3149,4480,2906,3295]),(65251,[3229,3889,1590,2711,2515,2733,2524,1597,2190,862,2018,3405,4031,2851,2706,2156,3769,930,2192,1502,3261,2924,1281,2634,2760,2991]),(61393,[3686,3401,2187,2345,2443,1894,2272,829,2517,1329,2374,3633,3696,2567,2332,2484,3779,583,2355,1228,2945,2656,1311,2254,2423,1870]),(65275,[2691,2276,2695,1717,2611,3350,2507,947,219,3013,4099,2863,1952,1540,2314,3074,3038,3948,1851,2794,3221,1989,2444,3098,1662,3362]),(69714,[2270,1954,2521,2756,3103,1899,1257,3659,2992,3327,3008,2477,2079,2361,3981,2826,3696,1740,1742,1080,2070,1872,4033,4087,3702,3222]),(60895,[1851,1622,3959,1898,3315,3102,3382,2510,2297,1574,3450,1600,1465,3545,2935,2776,1915,1183,1965,3126,1399,1919,715,2170,3334,1888]),(64777,[1067,2422,3869,2723,1256,3649,2320,3306,2864,3071,2815,1290,3031,2966,1611,2159,3064,2106,3230,1605,4077,2249,2402,2037,717,2871]),(52612,[3016,2020,2372,2803,471,1299,1405,3333,1281,3236,1204,2067,2314,1659,1921,1246,1131,2337,1040,2375,2544,2713,1162,3617,2981,1065]),(69486,[2690,3441,2120,2051,2668,1031,4788,3896,1832,4307,1791,2957,2131,2632,1984,3900,2300,2573,2859,2006,2290,2905,1992,1401,2868,4073]),(63333,[2592,1854,2511,2523,1700,3395,1645,3132,3961,1791,2891,2826,4125,902,1090,2495,1907,2989,3022,2920,736,1891,2193,1383,3411,3448]),(65039,[3145,1810,2352,3651,2841,1560,4645,3419,1389,2257,1582,2174,1045,2340,1523,3375,2857,2999,2489,1002,2144,3746,2667,1471,2741,3815]),(67322,[1837,2042,3112,3722,2767,1711,1498,2090,1934,3451,2692,1836,2611,2644,3532,2327,4068,1906,2171,1914,1082,1984,4819,2698,3830,3044])]
private def n1_2 : LNR := [(67906,[3232,2724,2510,2986,1763,3088,2607,2527,2814,2683,2805,2590,1948,2970,2493,2622,2492,2391,2022,3342,2348,2699,2592,2738,2280,2640]),(68567,[2368,2686,3969,2090,2803,1566,1639,1555,3949,1614,1380,1885,2470,1980,3026,3607,1761,3617,2745,2876,3430,3769,2531,3351,2751,3149]),(62911,[3595,3965,1917,2432,2543,1995,2511,784,2257,1928,2358,3162,4350,2791,2677,2007,2945,367,2220,1928,2930,2641,1547,1948,2409,2704]),(70783,[3109,1716,1262,3393,3268,1586,3100,3489,2799,2583,3969,1719,3349,2190,3991,2257,2950,3539,3716,2885,2991,3279,1978,2363,2116,1186]),(58831,[2202,1834,1885,1981,2880,2409,2161,810,1039,2374,4144,2862,2165,1565,2802,2938,1879,3548,1169,2122,2185,1907,2156,2736,1318,3760]),(69729,[1616,2817,2994,3337,3324,1564,1041,2797,2415,4206,3357,2498,2055,2497,3278,2207,3873,1716,2273,1928,1816,2253,3620,3263,3963,3021]),(61863,[1875,2231,2996,1465,3298,3500,3636,3196,1886,1025,3384,1053,1683,2156,3140,2819,2157,863,2558,3038,2130,1736,1114,3163,3766,1995]),(61055,[3467,2764,1893,2906,3591,3515,682,2775,1321,1746,1098,2606,1291,3342,2755,3137,1638,2807,3226,1723,2744,1419,3097,1806,2128,1578]),(52815,[2751,2448,2647,2281,595,1095,1942,3312,1207,3022,1055,2017,2662,1609,2109,1568,1923,2321,1286,2137,1939,2580,1538,3596,2262,913]),(67525,[2943,2515,2485,3159,2839,1271,4938,3692,1339,2997,2124,2939,1753,2364,947,3439,2307,2937,2617,1527,2313,3523,2815,1118,3028,3596]),(62813,[2482,1391,2392,2107,1696,3043,1728,3373,3840,1224,2236,3827,3838,1448,1733,2637,2689,2877,2676,2508,504,1766,2739,1744,3033,3282]),(60477,[2053,2101,3583,298,3202,2738,3039,2871,2921,2062,3409,1406,1527,3142,3134,2546,1774,1162,2098,2926,1865,2144,1373,1399,3577,2127])]
private def n1_3 : LNR := [(66400,[2871,2815,2162,2484,2004,2588,2769,2705,3117,2594,2879,2750,1735,2597,2888,2351,2522,2056,2161,3383,2252,2869,2621,2634,1945,2648]),(70003,[2069,2846,4051,2555,2397,1755,2096,1286,3217,1592,1408,2530,2460,2384,2852,3620,1669,3537,2776,3424,4065,3340,2971,3247,2970,2886]),(61455,[839,2500,3034,2802,1360,2881,2723,3164,2544,2718,2892,1309,2854,2892,2458,1567,1895,1657,3185,1676,3990,1380,2749,1996,934,3456]),(70005,[2501,1540,1727,3223,3385,1416,2604,3396,2871,2615,4057,2661,3723,2959,3232,2281,2823,3950,2793,3030,3460,2733,2022,1646,2468,889]),(61089,[1895,2117,1976,1227,2454,2743,2110,928,809,3117,4259,3077,2465,2012,2045,2686,2133,3725,2333,2231,1888,2717,2124,3220,1369,3429]),(70635,[1868,3009,3180,3116,2790,2158,1135,2634,1918,3915,3095,2337,2568,2819,3482,2288,4043,1959,1963,2300,2014,1608,4048,3001,4080,3307]),(63758,[2265,3433,2046,1960,3594,3733,3613,1678,4240,3167,1746,1891,2494,1191,1817,1684,2843,3545,1346,1766,2374,1656,2905,2860,2739,1172]),(61110,[3297,3467,1766,2413,3973,2930,498,2926,1612,2537,1780,2466,1891,2975,2410,3290,790,1981,3080,2606,2602,1559,3451,1905,1500,1405]),(55466,[3346,2638,2772,2412,314,1581,1805,3514,1127,3136,1338,1454,2632,2168,1868,1532,1935,2799,1179,2115,2164,3242,1262,3318,2657,1158]),(63638,[2056,2720,2559,2555,3443,3679,4312,1161,3314,3579,1433,2918,2585,1318,3093,1418,2120,2889,1704,1495,2404,2291,3063,2403,2314,812]),(61087,[509,2174,3216,2908,1793,2795,2676,3252,2825,2450,2783,2247,2792,3209,1779,862,1837,1537,3194,1215,3564,2436,2936,2274,734,3090])]
private def n1_4 : LNR := [(65528,[2678,2513,2123,2413,1969,2721,2614,2704,3050,2486,2507,2662,2000,2496,2872,2689,2944,2110,2092,3376,2081,3054,2761,2467,1706,2440]),(61810,[1930,1325,3845,1449,3354,3504,3234,2709,1968,1049,3361,1442,1740,3366,2554,2506,2238,1499,1791,2702,1785,2903,1637,2439,3784,1696]),(61437,[645,2076,3070,2395,2038,2799,2300,3366,3073,2893,2536,1900,2893,2982,1548,1625,2425,1684,3153,1556,3809,2175,2213,2450,455,3378]),(71318,[2951,2064,1483,3609,3202,1677,2908,3455,2667,2215,3600,2036,3847,3082,3646,1955,2641,4077,3488,3126,2876,2543,1636,2703,2398,1433]),(60582,[2124,2025,2116,2008,2783,2893,2247,748,725,2260,4228,2793,2260,1490,2524,2614,2179,3885,2088,2186,1739,2686,2310,2843,1219,3609]),(65034,[2809,1876,3085,2900,1773,2928,2221,3238,3192,2221,2789,3950,3853,674,1482,2869,1717,2158,3154,3181,1522,1041,2844,1153,3201,3203]),(62872,[1821,2954,1656,1683,3170,4051,4016,1586,3013,3113,1405,1608,2359,1030,2396,1704,3230,3186,2101,2206,3167,1666,3161,2298,2965,1327]),(62109,[3439,3897,1391,2510,3637,3237,500,3250,1875,2420,1929,2351,1445,3410,2285,2922,758,2430,2897,2336,2693,1861,3140,1711,2006,1779]),(60363,[3056,2675,1198,2657,3808,3145,487,2703,1839,2382,1818,2654,1176,3297,1092,2939,1398,2311,3647,2368,2527,2686,3443,1906,2160,991]),(71319,[2656,1780,1214,3306,3283,1508,2687,3566,2650,2403,3945,2439,3295,2657,3276,1870,3034,3866,3631,3282,3627,2955,1553,2600,2908,1328])]
private def n1_5 : LNR := [(63036,[2526,2388,1945,2836,2008,2301,2553,2444,2888,2442,2525,2753,1644,2432,2585,2250,2271,2054,1793,3597,2418,2659,2441,2299,2205,2779]),(68607,[1706,3312,4266,2015,2205,1465,2039,1417,3161,1537,1377,2332,2882,2397,3127,3841,1571,3458,2819,3388,3308,3576,3301,2921,2630,2556]),(60563,[2996,3362,1321,2594,2568,2245,2232,1302,2529,920,2473,2976,4132,2296,2549,2549,3126,690,1630,1217,3067,2813,1774,1908,2700,2594]),(58970,[3406,2228,1781,2591,2857,1721,1926,714,2001,2241,2122,3320,3588,2201,2276,2770,3190,181,2249,1339,3737,2657,1471,1424,2455,2524]),(59199,[2853,2556,2243,1157,2258,2186,2144,1163,1192,2668,4273,2119,2633,1764,2567,3048,2455,3574,1848,2075,1028,2249,2442,3187,200,3317]),(67286,[2007,2221,2519,3728,2486,1712,1155,2028,2492,3590,3074,1779,2181,3017,2777,2418,3566,1997,2271,1807,1557,1816,4284,2761,4820,3223]),(59111,[1796,1678,3582,434,3890,2967,2829,3037,1614,1123,2238,1430,1901,2913,2956,2030,3034,1348,2532,3443,1263,2579,1561,1738,3054,2141]),(63122,[3536,3124,1567,3060,3335,3456,980,2796,1821,1858,1647,2390,1510,3820,2756,3702,788,2545,3254,2188,2307,1244,3431,2202,2024,1781]),(69939,[2407,3341,2008,2560,3021,1614,4553,4076,1609,3226,1847,2876,2602,3166,647,4005,2365,2689,2234,1999,2290,3265,2475,2258,2890,3916])]
private def n1_6 : LNR := [(65256,[2983,2219,2244,2539,1646,2744,2626,2380,2945,2733,2566,2490,1976,2951,2620,2465,2852,2205,2008,3257,2260,2887,2906,2072,2042,2640]),(67914,[1571,2839,3788,1495,2509,1592,1795,1442,3599,1700,988,2492,2825,2542,3263,3369,2083,3740,2643,3412,3439,3403,2679,2649,2879,3178]),(59541,[3236,3530,1477,2721,2752,1634,2042,845,2633,1278,1794,3579,2902,2729,2389,1841,3808,904,2083,1721,3268,2160,838,1973,2578,2826]),(68733,[3105,1778,1705,3537,3349,978,2599,2922,2761,2689,3975,1573,3751,2985,3238,1954,2893,3944,3201,3162,3134,2131,1952,1618,2423,1376]),(60537,[2100,1434,2252,1968,2795,3299,1723,819,818,2886,4224,3040,2276,1891,1992,2640,2079,3827,1431,2144,1978,3030,1771,3058,1679,3383]),(70462,[1616,2638,2600,3008,3062,2098,1321,2713,2127,4123,2943,2313,2502,2057,3526,1846,3711,1505,2840,2095,1727,2880,4180,3641,4095,3295]),(63201,[1673,2926,2217,2343,3019,4187,4131,1419,3345,3456,1200,2048,3227,2077,2420,2161,2660,3077,1440,1633,1939,1950,2861,2397,2683,712]),(64004,[2777,2317,3004,2476,1643,3347,1931,3121,3578,1754,2673,3243,3390,504,1680,2489,2502,2854,3866,2666,962,1569,2254,1174,3149,3081])]
private def n1_7 : LNR := [(64919,[2481,2124,1887,2711,1828,2798,2740,2379,2835,2417,2500,2855,1865,2569,2790,2373,2764,2003,2131,3425,2463,2812,3026,2530,2043,2570]),(66158,[1599,2607,4120,2766,2623,1195,1641,1441,3214,1165,1496,2526,2424,2066,2315,3447,1622,3494,2129,3477,3849,3226,2790,3235,2963,2728]),(64224,[917,2925,3004,2630,1620,3183,2073,3561,3256,3050,2646,1229,2515,3087,1623,2786,3085,1863,3359,1652,3991,1874,1796,2550,587,3362]),(69235,[2875,1803,2060,3425,3193,1208,2794,2837,2258,2324,3741,2014,3870,3224,2936,2080,3417,3892,3536,3704,2764,2303,2148,1783,1973,1073]),(61136,[2482,1669,1894,1848,2965,2869,2132,932,1008,2890,4138,2912,2107,1798,2303,2689,1910,3702,2139,1768,2057,2444,1842,3642,1234,3762]),(66258,[3409,1477,3652,2572,2445,3243,2051,3489,3536,1903,2294,4618,3328,997,1216,1887,2347,2638,3318,2790,1632,1208,2369,1947,2742,3150]),(62505,[1829,3033,1701,2211,3404,3491,3751,1513,3733,3497,1323,2222,2352,1563,1500,1804,2856,3319,1543,1905,2680,1766,2705,2968,3097,739])]
private def n1_8 : LNR := [(64070,[2731,2446,2287,2510,2133,2139,2673,2681,3069,2458,2772,2860,1808,2108,2448,2836,2750,1815,2318,2937,2140,2549,3076,2754,1629,2143]),(58463,[1202,2063,3009,1485,2449,2663,3904,2430,2018,1095,2535,1358,1809,3841,2549,3170,2484,1345,2990,3159,994,904,1024,2900,3479,1604]),(60753,[1681,1682,3478,3489,2040,2970,2553,3093,2890,2063,2125,1136,1707,3384,1447,1458,3190,2535,3153,664,3395,2255,2257,2259,483,3366]),(72619,[3939,1230,1763,3267,3187,1387,2879,3254,2957,2965,3614,1622,3588,3049,3611,2677,3151,4032,2986,3384,3585,2254,1850,2197,2356,1835]),(71138,[2541,3890,2091,2256,2854,1612,4568,3965,1589,3695,1503,3388,2147,3205,1190,3747,2594,3007,2920,2188,2066,3491,1939,1963,2915,3814]),(62291,[3230,3645,1368,2856,3108,3579,607,2692,1964,2104,2401,2113,1465,3555,2005,3116,722,2630,3264,1996,2316,2608,3274,1866,2488,1319])]
private def n1_9 : LNR := [(66653,[3099,1907,2433,2681,1966,3191,2742,2161,2919,3049,2209,2714,2060,2895,3153,2323,2722,2430,2522,2814,2215,2862,2152,2344,2315,2775]),(65983,[1368,3018,3696,2369,2966,1458,1567,1171,3496,1684,711,2457,2627,2777,2512,3063,1981,3851,2107,3708,2728,3539,2765,2482,2517,3365]),(64663,[3901,3853,2395,2869,2472,2340,2253,692,2322,1097,2849,3437,3826,2447,2188,2299,3430,383,2164,1453,3573,3282,1716,2211,2839,2372]),(72850,[2421,2177,1566,2584,2766,1918,2927,3754,2170,2474,4014,2714,4587,3940,3567,2146,2487,4018,2414,3455,3358,2669,2619,1686,2799,1620]),(62595,[3146,3599,1292,2476,3825,3868,1146,3018,1446,2001,1572,1874,1710,2651,3156,2467,779,2127,3814,2798,2037,2273,3473,2267,1752,2028])]
private def n1_10 : LNR := [(67209,[2502,1913,2259,2816,2133,3100,2724,2702,2630,2717,2111,3228,2333,2867,3269,2642,2751,2053,2164,3006,2432,2801,2769,2774,2048,2465]),(65360,[1078,3361,3351,2899,2239,1241,2093,946,3548,1759,726,2571,2281,2239,3221,3449,1598,3614,3355,3512,2734,3061,2116,2823,2702,2843]),(64756,[759,3165,3719,2714,847,3478,2360,3037,3224,2589,3229,2130,2454,3298,2065,1752,2801,1991,4029,752,3857,2325,2037,2174,1080,2890]),(66302,[2516,3479,2205,2303,2597,4078,4188,1900,2701,2556,2238,2209,2324,1767,1920,1510,2920,3954,1131,2275,3502,1206,3619,2775,3094,1335])]
private def n1_11 : LNR := [(61414,[2122,1768,1613,2702,1982,2395,2577,2221,2622,2278,2218,2728,2377,2909,2312,2692,2777,2024,2172,2838,2022,2647,3076,2418,1835,2089]),(59261,[2468,1336,3332,61,2635,1984,3668,1935,2377,1306,2910,1499,1540,3915,2462,1860,2157,1309,3489,3286,1967,1049,1610,3209,3571,2326]),(65231,[2808,1443,2769,2542,1652,3289,1675,3800,3598,1811,2200,4836,2578,1115,2251,2892,2672,2828,3058,2094,1693,1009,2093,1936,3646,2943])]
private def n1_12 : LNR := [(65730,[3244,2553,2285,2331,1987,2940,2338,2600,3068,3045,2534,1813,2228,2380,2582,2190,2192,2129,2061,3069,2707,2969,2586,2237,2659,3003]),(59767,[2298,1140,2397,2018,2721,2863,2029,531,330,3852,3744,2323,2813,1182,2070,3803,2022,2526,2264,2661,2974,1866,1877,2608,1453,3402])]
private def n1_13 : LNR := [(66910,[3001,2463,2688,2264,1898,2678,2696,2326,2708,2896,2612,3011,2182,2824,2303,2521,2929,2029,2720,3305,2223,2962,2807,2895,1931,2038])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2469 158494986 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2469 158494986 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2469 158494986 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,5,6,7,8,9,11,12,13,15,20]
private def cSh2 : LNN := [[11,0,1,1,2,3,4,5,6,8,9,10,7,2],[0,11,0,1,6,2,3,4,5,7,8,9,8,3],[1,0,11,0,5,6,2,3,4,11,7,8,9,4],[1,1,0,11,4,5,6,2,3,10,11,7,10,5],[2,6,5,4,11,0,1,1,0,3,4,5,7,7],[3,2,6,5,0,11,0,1,1,2,3,4,11,8],[4,3,2,6,1,0,11,0,1,6,2,3,10,9],[5,4,3,2,1,1,0,11,0,5,6,2,9,10],[6,5,4,3,0,1,1,0,11,4,5,6,8,11],[8,7,11,10,3,2,6,5,4,11,0,1,6,11],[9,8,7,11,4,3,2,6,5,0,11,0,5,10],[10,9,8,7,5,4,3,2,6,1,0,11,4,9],[7,8,9,10,7,11,10,9,8,6,5,4,11,2],[2,3,4,5,7,8,9,10,11,11,10,9,2,11]]
private def cU2 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(3,9,11,20000),(3,9,11,20000),(2,9,11,20000),(4,12,13,20000),(4,12,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(8,9,12,20000),(8,9,12,20000),(4,12,13,20000),(1,9,12,20000),(2,10,12,20000),(3,11,12,20000),(3,11,12,20000),(2,10,12,20000),(1,9,12,20000),(4,12,13,20000),(2,9,11,20000),(2,9,11,20000),(8,9,12,20000),(1,9,12,20000),(1,9,12,20000),(8,9,12,20000),(1,10,11,20000),(1,10,11,20000),(7,10,12,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(3,9,11,20000),(3,9,11,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000)],[(3,9,11,20000),(3,9,11,20000),(4,9,13,20000),(5,10,13,20000),(6,11,13,20000),(4,9,13,20000),(6,11,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(4,9,12,20000),(4,9,12,20000),(3,9,11,20000),(3,9,11,20000),(4,9,13,20000),(4,9,12,20000),(4,9,12,20000),(4,9,13,20000),(5,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(5,10,13,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000)],[(3,9,10,20000),(3,9,10,20000),(8,9,13,20000),(8,9,13,20000),(5,9,12,20000),(5,9,12,20000),(3,9,10,20000),(3,9,10,20000),(8,9,13,20000),(5,9,12,20000),(5,9,12,20000),(8,9,13,20000)],[(6,9,12,20000),(6,9,12,20000),(6,9,12,20000),(9,10,13,20000),(9,10,13,20000),(6,9,12,20000),(9,10,13,20000),(9,10,13,20000)],[],[(9,12,13,20000),(9,12,13,20000),(8,12,13,20000),(8,12,13,20000),(9,12,13,20000),(8,12,13,20000),(8,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(59650,[2406,2142,2387,2187,2716,2297,2244,2279,2421,1905,2042,2292,2050,2340,2203,2234,3174,1905,2047,2200,2241,2292,2743,2293,2298,2312]),(55294,[3469,2546,2084,2914,2934,1626,1722,2123,2937,1802,1898,2579,1968,2959,1800,2739,1049,2301,1498,996,1698,2428,1645,2429,1797,1353]),(53013,[1653,1219,2039,2336,1148,2587,2841,1870,1937,2045,2614,1146,1665,3081,3004,2945,2119,2085,1420,1933,1440,2050,2716,798,1708,2614]),(51405,[2090,941,2507,2177,1345,2065,2885,1631,2143,2016,2397,1662,1385,2906,2451,2751,1779,1472,1957,1541,1469,1758,2515,694,2043,2825]),(55879,[1959,1334,2077,2150,1738,1697,1754,1827,3005,2037,3337,1731,2293,1459,1687,2680,2043,1163,2810,3121,1894,3362,1908,3090,1923,1800]),(59227,[981,3386,2589,2233,2349,1783,2090,2556,2426,3774,2014,2434,1125,2350,1621,2352,2039,2463,2259,2395,1797,2495,2052,2328,1952,3384]),(54811,[2811,2026,2288,1567,2580,2294,2046,2287,1114,3427,2510,2196,2214,2008,1218,1896,1519,1908,1911,2671,2630,1647,3478,1850,1839,876]),(56103,[2447,2195,1099,944,2073,2406,2097,2694,2134,1315,2371,2549,1656,1569,2608,2498,1333,2806,2246,2362,1560,1312,2810,3106,2997,2916]),(55940,[1326,1959,2320,1511,2826,2802,2321,823,2363,1633,1050,2778,2306,2359,2464,2498,1732,2689,3007,2945,2997,2493,1786,1582,1447,1923]),(56980,[2433,2831,2584,3534,2576,2449,1627,1914,2460,1754,2979,1943,1940,746,2865,727,1739,2128,2361,2230,2585,2264,2012,885,2928,2486]),(53185,[705,2397,2146,3239,1928,2783,2410,3462,1789,1078,1930,2205,2612,1472,1597,2413,2031,1513,2492,1067,2711,1407,2197,2631,1237,1733]),(56193,[1827,2149,2157,1525,2360,1757,1461,2279,1823,2342,1473,966,4334,3015,2609,1433,1753,1470,2181,1673,2529,2652,2083,2529,2535,3278]),(56296,[2213,2249,1734,1273,2302,2751,2868,2181,2651,3150,2926,3018,2904,1979,2938,1709,3122,1844,1676,2013,1622,1193,346,2062,2277,1295]),(51777,[2267,1899,2031,2240,1147,1407,942,1730,2555,2004,2459,1548,1604,1619,1643,2544,2653,1030,2664,3576,1309,2755,1509,2961,2100,1581])]
private def n2_1 : LNR := [(58351,[2222,2106,2411,2218,2199,2053,1821,2128,2727,2127,1847,2625,2061,2103,2225,2123,2891,2108,1811,2183,2665,2354,2676,1965,2310,2392]),(55580,[3626,2347,2041,3106,3134,1671,2579,2023,3088,1814,1472,1828,1804,3172,1705,2185,1384,2145,1136,1609,1563,2198,1823,2688,1931,1508]),(52579,[1817,1318,2062,2129,958,2418,2673,1733,2039,2148,2326,1911,1914,2899,2660,3203,1735,1761,1936,1563,1384,2016,2734,439,2094,2709]),(56678,[1531,2288,2571,1511,2883,2893,2169,955,1852,1709,965,2481,2229,2636,2937,2594,1776,2650,3190,2954,2605,2730,1627,1721,1864,1357]),(57494,[1994,1731,1318,2262,1741,1568,2503,1970,2858,2112,3341,1764,2469,1347,1922,2681,2210,1233,2565,3284,2118,3737,2304,2744,2240,1478]),(62739,[1086,3561,2279,2508,2233,1879,2612,2914,2304,3658,2488,2692,1250,2661,1805,2889,1762,2719,2575,2496,2350,2283,1902,2363,2545,2925]),(55352,[2210,1985,2780,1890,2420,2596,1431,2493,951,2754,3001,2006,2613,2391,1369,2229,1826,2542,1078,2860,2458,1769,3174,1876,1776,874]),(56055,[2502,1464,1478,1051,2485,2815,2035,2766,2156,1374,2212,2574,1532,1433,2858,1961,1222,2403,1741,2714,1865,1498,2553,3437,2480,3446]),(52976,[2213,1863,2125,1162,1801,2280,2506,2334,2712,3112,2492,2681,2856,1619,2930,1386,3460,1855,1536,2225,1044,1073,514,2058,1683,1456]),(56651,[2406,2389,3061,3320,2725,2321,1612,2478,2103,1503,3120,1788,1875,1183,2832,572,1548,2581,2799,2163,2137,2598,1523,904,2468,2642]),(51690,[956,2494,1838,3203,2037,2878,2634,3047,1634,1341,1273,1923,2215,1100,1664,2359,2338,1040,2197,1124,2973,1344,2242,2863,1255,1718]),(54823,[2381,3180,2718,3214,2745,1794,2248,1656,1330,1346,3058,1915,1780,1174,2390,1058,2029,2056,1955,2138,2265,2054,1503,1126,3309,2401]),(57784,[661,3483,1788,2038,2823,1165,2534,2174,2115,3764,2648,2388,904,2515,1577,2198,2208,2662,2452,1970,1840,2509,2274,2382,1563,3149])]
private def n2_2 : LNR := [(59928,[2385,1747,2118,2279,2605,2371,1985,2770,2264,2119,2116,2528,2255,2187,2017,2483,2836,2424,2225,2155,2479,2461,2402,1841,2369,2507]),(55311,[3235,2523,1537,3064,2507,2299,2427,2190,3241,2081,1160,2337,2241,2728,1696,1763,1265,2360,742,1895,1532,2850,1900,2148,2014,1576]),(55514,[2550,2239,1413,1126,2114,2420,1800,2185,2250,1627,2091,2278,1322,998,3151,2653,1447,2761,1431,2162,2205,1339,2777,3366,2871,2938]),(55624,[1483,1848,2529,1400,3068,2726,2442,751,2512,1718,911,2570,2009,2350,2585,2457,1683,2538,3203,2806,2902,2285,1646,1779,1664,1759]),(55514,[1671,1561,2028,2240,1612,1462,1621,1851,3171,1909,3307,1761,2258,1521,1572,2661,2482,1238,2442,3229,1869,3439,2092,2832,2262,1423]),(58030,[892,3251,2174,2247,2553,1632,2612,2666,1768,3849,1775,2718,1363,2268,1692,2130,1965,1979,2085,2680,1455,2678,2029,2311,2129,3129]),(55637,[2703,2468,3025,1375,1848,2803,1523,1945,1087,2724,3074,2539,2264,2466,856,2217,1574,2274,1789,2250,2847,1658,3167,1941,2204,1016]),(58697,[2388,1509,2553,2996,1382,1599,2700,920,1624,2355,1861,2354,2808,2080,2029,1416,2646,3659,2884,1334,2096,2348,2971,3499,2101,2585]),(57062,[2292,1758,2261,1718,2006,2855,2060,2150,2657,3358,2846,3378,2870,2181,3279,1653,2791,1536,1933,1650,1908,1319,637,2348,2031,1587]),(55670,[2534,3224,2352,3450,2613,2290,1568,1943,1757,1302,2894,1843,1861,1226,2777,955,1925,2306,2847,2325,1727,2042,2023,733,3043,2110]),(54479,[1428,2921,1917,3208,1934,2837,2749,3197,1831,1228,1799,1668,2538,1073,1908,2863,2287,1504,2429,1445,2640,1425,2242,2694,1135,1579]),(53137,[2456,1673,3471,1242,2568,2581,2056,1925,1141,3052,2699,1672,1947,1733,1126,1767,1864,2006,989,2279,2733,2006,2983,1956,1928,1284])]
private def n2_3 : LNR := [(59453,[2411,2111,1994,2145,2489,2462,1890,2252,2631,2073,2133,2439,1993,2397,2023,2260,3115,2119,2300,2203,2469,2246,2636,2020,2123,2519]),(54800,[2662,2142,2200,1579,2528,2293,1630,2262,1121,3127,2995,1897,2352,2413,1310,1941,1721,2578,1940,2663,2428,1403,3367,1818,1616,814]),(54778,[2342,2280,1272,724,2151,2252,1948,2486,1870,1369,2321,2647,1305,1246,2860,2338,1329,2654,1858,1824,2071,1956,2761,3202,2988,2724]),(55331,[1582,1785,2575,1514,3547,2353,2386,1037,1989,1738,1012,2018,2088,2227,2558,2932,1866,2845,2934,2723,2814,2247,1287,1790,1901,1583]),(55193,[1863,2095,1288,2185,1447,1747,2237,1576,2806,1965,3150,1323,2265,1483,1635,2855,2366,1290,2440,3130,2126,3400,1994,2775,2332,1420]),(59409,[949,2902,2407,2482,2399,1586,2016,2840,1711,3825,2087,2553,1254,2498,1929,2253,2066,2579,1839,2919,1988,2794,1711,2329,2292,3201]),(57426,[2451,2224,1934,1717,2102,1665,1460,2831,1703,2458,1622,1615,3985,3261,2780,1589,1538,667,2749,1903,2900,2397,2118,2576,2174,3007]),(59043,[2528,1633,2909,3055,870,2067,2467,1220,1237,2355,1842,2794,2554,2237,2377,1537,2746,3192,2802,1989,1670,2737,2809,3392,1703,2321]),(54072,[1927,2034,2307,1477,1943,2105,2558,1989,2910,3124,2488,3147,2844,1588,2790,1225,3220,1729,1710,1840,1345,871,915,2022,2385,1579]),(58338,[1964,2991,3060,1035,2009,1893,1798,2550,2490,2091,1626,864,4188,2954,2295,1953,1955,1686,2081,1644,2411,2410,2492,2246,2815,2837]),(54607,[2988,1836,1340,790,2094,2141,2130,2675,2226,1878,1729,2120,1081,953,2863,2281,1386,2808,2089,1848,2030,1674,2549,3277,3016,2805])]
private def n2_4 : LNR := [(58149,[2306,2077,2106,2371,2347,2053,1913,2460,2388,1829,1920,2243,1777,2589,2138,2181,3072,1962,2156,2479,2502,2081,2557,2127,2326,2189]),(54120,[2867,2434,1773,2868,2564,1987,1975,2175,3301,1731,1540,2610,2154,2972,1378,2062,1102,2454,1179,1340,1401,2591,1926,2371,1979,1386]),(51248,[1773,590,2039,2148,1819,1896,2679,2289,1674,2343,2152,1799,1657,2648,2625,2860,1812,1599,2043,1405,1270,2286,2481,545,2186,2630]),(52361,[1832,945,1975,2176,1471,2477,2952,1957,1974,2348,2359,1362,1396,2785,2660,2847,1950,1901,1903,1246,1593,2080,2463,693,2462,2554]),(54364,[2999,2511,1471,2937,2177,2029,2312,2135,3136,1743,1531,2819,2143,2831,1569,1921,1026,2298,726,1777,1949,2925,1763,2162,1973,1501]),(57917,[979,3523,2273,2332,2441,1068,2749,2214,1954,3732,2310,2546,960,2201,1802,1877,1998,2046,1720,2433,2446,2601,1860,2435,2299,3118]),(54934,[2597,1970,1928,2328,2901,2712,1566,1981,708,3281,2757,1942,2432,2037,1471,2045,1564,2020,1536,2999,2667,1294,3065,1917,2148,1068]),(52885,[2281,2299,1292,996,1539,1964,1637,2345,2040,958,2226,2722,1837,1269,2617,2462,1398,2778,1551,2791,1804,1346,2827,2647,1876,3383]),(50471,[2187,2097,2327,1493,1604,2126,1539,1930,2228,2944,1906,2585,2382,1689,2471,1689,3611,1817,1712,1812,861,1341,514,2300,2060,1246]),(56628,[2284,2217,2392,1357,1960,2477,2866,2097,2962,2861,2665,3333,2689,2165,2876,1479,3222,1929,1801,2028,1542,653,790,2108,2500,1375])]
private def n2_5 : LNR := [(59284,[2245,1982,2175,2383,2500,2231,1896,2455,2261,1924,2049,2398,1889,2669,2174,2214,3081,2050,2186,2308,2445,2223,2453,2214,2717,2162]),(53993,[3184,2415,1518,2860,2562,2314,1881,2479,2864,1815,1450,2224,2088,2910,1320,2085,1387,2673,1176,1446,1304,2953,1505,2227,1761,1592]),(51459,[1958,883,2375,2093,1345,2098,2939,1926,1817,2141,2353,1402,1217,2869,2681,2754,1914,1743,1792,1293,1679,2223,2420,820,2150,2574]),(50486,[1786,709,2129,2387,1391,1928,2469,1692,1965,2310,2249,1850,1650,2652,2367,2847,1865,1541,2032,1426,1277,1752,2568,622,2319,2703]),(57676,[2177,1809,1607,2358,1501,1621,2379,1578,3466,2169,3263,1454,2438,1549,1509,3000,2223,1397,2941,3380,1894,2720,2021,2907,2621,1694]),(59251,[1009,3652,1942,2757,2611,1558,2396,1943,2034,3595,2503,2581,1105,2614,2113,2232,2191,2233,1926,2844,1799,2122,2108,2503,1564,3316]),(54234,[2119,1952,2208,1621,2732,2168,1464,2303,1728,3093,2939,1955,2535,2218,1116,1768,1699,2654,1978,2411,2373,1124,3823,1629,1796,828]),(61461,[2709,1840,2802,2913,1251,2189,2922,1150,1366,2651,1840,2535,2964,2030,2219,1879,2846,3786,2908,1570,1745,2632,2884,3315,2167,2348]),(57127,[2524,2658,2777,3241,2525,2065,1600,2300,2016,1476,3422,1556,1697,1573,3301,887,1644,2803,2878,2224,2404,2391,1299,1144,2620,2102])]
private def n2_6 : LNR := [(59089,[2497,2233,2011,2390,2346,2367,2155,2384,2162,1957,1830,2513,1956,2335,2283,2215,3024,1789,2008,2401,2628,2356,2442,1977,2545,2285]),(55030,[3435,2365,1679,2905,2405,1987,2114,2327,3368,2064,1409,2367,1901,2962,1540,2047,1200,2499,1530,1424,1646,2627,1660,2353,1742,1474]),(51677,[1450,1073,2264,2318,1235,2310,2503,1752,2165,2351,2260,1449,1459,2782,2939,2890,2011,1751,1601,1289,1423,2012,2824,837,2420,2309]),(55927,[652,2148,2864,1366,2975,2285,1871,983,2762,1402,994,2570,2766,2405,2483,2590,1868,3154,2410,2698,2528,2419,2141,1580,2501,1512]),(56373,[1972,1632,1170,2308,1943,1812,2158,979,2990,2014,3604,1818,2435,1625,1143,2961,2274,1306,2637,2560,2412,3126,1982,2901,2658,1953]),(60762,[1188,3913,2179,1911,3018,1870,2307,2343,1538,3457,2855,2581,1372,2850,2201,2665,2441,2384,1975,1891,1564,3017,1975,2491,1623,3153]),(57812,[2444,2432,1961,1603,1918,2031,1395,2527,1859,2395,1662,1037,3802,3377,2935,1425,1611,1399,2902,1920,2702,2588,2025,2677,2233,2952]),(52838,[788,2279,2233,3567,1981,2663,2518,3028,2116,1506,1493,1680,2358,1551,1736,2173,2097,1358,2156,1873,2562,972,2243,2968,906,2033])]
private def n2_7 : LNR := [(59246,[2442,2305,2127,2213,2239,2080,2066,2537,2312,1940,1900,2480,1907,2480,2173,2347,3138,2066,2221,2315,2592,2246,2554,1934,2470,2162]),(56662,[3344,2215,2087,3010,2796,2204,2065,2377,3151,1801,1562,2542,2196,2903,1576,2486,1240,2379,1038,1411,1546,2848,1609,2536,1948,1792]),(55593,[2513,1666,1589,1163,2404,2441,1973,2843,1544,952,2187,2851,1450,1647,3069,2164,1374,2464,1737,2791,1431,1868,2693,3373,2407,2999]),(55215,[810,1772,2492,1600,3025,2480,2402,1106,2649,1520,1050,2418,2473,2732,2275,2395,1795,3057,2669,3179,2325,2006,1690,1645,2202,1448]),(55531,[2123,1451,1484,2065,2226,1780,1942,1597,2613,1879,3459,1890,2261,1261,1137,3044,2326,1034,2919,2683,1982,3494,1788,2619,2680,1794]),(53457,[900,2020,2378,2614,1828,2747,2365,3419,2185,1353,2236,2277,2013,1676,1413,1970,2030,1867,2924,828,3172,1526,1770,2772,1287,1887]),(55942,[2444,2787,2448,1028,1520,1610,1666,2381,2310,2085,1895,1346,3802,3234,2098,1331,1705,1314,2280,2030,2727,2403,2225,2083,1694,3496])]
private def n2_8 : LNR := [(59198,[2362,2217,1904,2236,2495,2269,2414,2400,2363,1947,2051,2310,1856,2610,1933,2026,3008,2000,2438,2258,2402,2177,2613,2067,2662,2180]),(55515,[2777,2110,3000,1275,2879,2927,2153,2136,1445,3312,2896,1553,2069,2025,1172,1628,1463,2179,1742,2276,2490,1637,3196,2101,2076,998]),(53763,[2295,2096,1592,1104,2204,2012,2105,2160,1669,883,2435,2441,1402,1677,2538,2142,1215,2493,1661,2482,2232,1106,2115,3347,3177,3180]),(55074,[1372,2273,1695,1557,2881,2742,3014,786,2121,1649,1087,1938,2545,2224,2224,2593,1857,3141,2590,3318,2858,2375,1418,1292,1695,1829]),(55679,[2665,2945,2529,3269,2351,2399,1198,1977,2113,1504,3212,1896,1476,1129,3074,623,1941,2400,2679,2064,2259,2748,1869,859,2255,2245]),(60288,[2513,1395,2818,3035,1412,1717,2693,1230,1526,2415,2053,2551,3010,2064,2314,1699,2976,3835,2568,1610,1803,2474,2914,3351,1927,2385])]
private def n2_9 : LNR := [(57192,[2518,2364,2255,2221,2326,1914,2339,2449,1814,1813,2002,1853,1943,2561,1960,2406,2788,2285,2367,2201,2122,1817,1971,1985,2848,2070]),(54922,[3138,2209,950,2983,2304,2051,1998,2475,3266,2404,1000,2385,2365,2403,1535,2328,1165,2937,1346,1358,1904,2720,1588,2147,2302,1661]),(53603,[1648,1061,2183,2184,1318,2619,2992,1893,2261,2153,2652,1483,1529,3149,2718,2762,1864,1627,1178,1723,1848,2497,2489,701,2129,2942]),(55914,[1593,2176,2309,1455,3331,2268,1872,732,2171,1663,1429,2356,1840,2429,3079,3370,1643,2944,3255,2477,3030,2362,1757,1543,1393,1437]),(59283,[2673,2243,2641,2676,408,2805,2501,1177,1069,2303,1761,3105,2526,2275,2214,1611,2823,3268,2953,1884,2107,2711,2642,2902,1892,2113])]
private def n2_10 : LNR := [(58344,[2539,2244,2095,2099,1816,2201,2193,2688,2213,2106,2095,2072,1953,2568,1800,2161,2867,2355,2487,2573,2701,1994,1933,1965,2360,2266]),(53921,[3315,2271,1599,3026,2340,1343,1844,2394,2736,2034,1270,2877,2176,2564,1432,2419,1192,2524,1115,1505,2121,2781,1482,2041,1892,1628]),(54005,[2835,1913,1351,771,2252,2763,1914,2452,2010,1084,2179,2387,1428,1515,2548,2145,1633,2543,1629,2289,1617,1479,2452,3010,2162,3644]),(59709,[2686,3132,2179,1137,2289,1021,2522,2458,2233,2073,2090,1342,3845,2823,3364,1698,2002,1243,2469,1948,2574,2719,2972,2283,2095,2512])]
private def n2_11 : LNR := [(57746,[2430,2072,1863,2336,1836,2116,1908,2628,2163,2161,2159,1780,1978,2667,2149,2327,2931,2578,2508,2430,2330,1898,1909,2235,2178,2176]),(54988,[2681,1695,2644,2066,2755,2044,2618,2147,1595,2891,2788,1511,1890,2725,1592,1161,1548,1817,1682,3107,2695,1300,3343,2533,1388,772]),(59959,[1627,2895,3243,3240,2056,2905,2818,3736,2294,1632,1697,2334,2302,1299,2222,3336,1831,1398,2628,1790,2684,1472,2247,2562,2114,1597])]
private def n2_12 : LNR := [(57927,[2441,1997,2222,2238,1862,1618,2218,2653,2271,2333,1900,2481,2179,2007,2188,2348,2550,2283,2085,2682,2805,2083,2154,1745,2075,2509]),(58922,[2107,1427,1863,2701,1944,1929,1725,1756,3023,2253,3327,2178,2763,1484,1268,3470,1778,1117,3356,3349,1338,2733,2225,2613,3047,2148])]
private def n2_13 : LNR := [(56896,[2366,2099,1767,2015,2628,2520,2110,2254,1888,1946,2180,1942,2297,2054,1949,2565,2996,2238,2217,1843,2345,2515,1798,1960,2063,2341])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 2359296 2167 122093114 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 2359296 2167 122093114 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 2359296 2167 122093114 cN2 5 9 = true := by decide
private def cP3 : List Nat := [1,2,3,4,5,6,7,8,9,10,12,13,15,20]
private def cSh3 : LNN := [[11,0,1,1,6,2,3,4,5,11,8,9,8,3],[0,11,0,1,5,6,2,3,4,10,7,8,9,4],[1,0,11,0,4,5,6,2,3,9,11,7,10,5],[1,1,0,11,3,4,5,6,2,8,10,11,11,6],[6,5,4,3,11,0,1,1,0,2,4,5,7,7],[2,6,5,4,0,11,0,1,1,6,3,4,11,8],[3,2,6,5,1,0,11,0,1,5,2,3,10,9],[4,3,2,6,1,1,0,11,0,4,6,2,9,10],[5,4,3,2,0,1,1,0,11,3,5,6,8,11],[11,10,9,8,2,6,5,4,3,11,1,1,2,7],[8,7,11,10,4,3,2,6,5,1,11,0,5,10],[9,8,7,11,5,4,3,2,6,1,0,11,4,9],[8,9,10,11,7,11,10,9,8,2,5,4,11,2],[3,4,5,6,7,8,9,10,11,7,10,9,2,11]]
private def cU3 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(5,10,13,20000),(6,11,13,20000),(8,9,13,20000),(8,9,13,20000),(6,11,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(1,10,11,20000),(1,10,11,20000),(5,10,13,20000),(8,10,12,20000),(1,11,12,20000),(1,11,12,20000),(8,10,12,20000),(5,10,13,20000),(2,9,11,20000),(2,9,11,20000),(6,11,13,20000),(1,11,12,20000),(1,11,12,20000),(6,11,13,20000),(8,9,13,20000),(8,9,13,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,10,20000),(3,9,10,20000),(7,9,13,20000),(7,9,13,20000),(2,10,11,20000),(2,10,11,20000),(9,10,13,20000),(9,10,13,20000),(3,9,10,20000),(3,9,10,20000),(7,9,13,20000),(9,10,13,20000),(9,10,13,20000),(7,9,13,20000)],[(3,10,11,20000),(3,10,11,20000),(6,9,13,20000),(6,9,13,20000),(9,11,13,20000),(9,11,13,20000),(6,9,13,20000),(9,11,13,20000),(9,11,13,20000),(6,9,13,20000),(3,10,12,20000),(3,10,12,20000),(3,10,11,20000),(3,10,11,20000),(3,10,12,20000),(3,10,12,20000)],[(5,11,12,20000),(5,11,12,20000),(5,9,13,20000),(7,10,13,20000),(8,11,13,20000),(8,11,13,20000),(7,10,13,20000),(5,9,13,20000),(5,9,13,20000),(5,9,13,20000),(7,10,13,20000),(7,10,13,20000),(5,11,12,20000),(8,11,13,20000),(8,11,13,20000),(5,11,12,20000)],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(588771,[18123,13828,21036,21866,18883,19583,12998,20658,16882,21080,18880,19858,14557,15965,18980,22188,16979,17576,15182,20568,18344,22893,21462,20097,15368,21255,16292,17270,14932,21552,19546,14090]),(598252,[20785,17979,5462,10226,29514,29233,8545,17105,17489,15682,17592,20096,20410,20178,18271,11171,22270,17764,23029,13346,28806,12995,29645,22158,14062,20389,24551,15410,7702,15473,23664,27250]),(619179,[26236,15441,5937,23681,13026,17511,31017,24638,26989,25935,15634,21473,14883,12210,7967,26746,13982,30639,15574,15698,16924,16886,29337,13323,20194,19365,20172,15338,19934,17648,16341,28500]),(561466,[17466,14967,11175,20525,9833,12414,26349,26908,22930,23762,9633,16049,13327,12759,7472,21961,13590,22449,23050,23870,15707,15468,26644,6868,19777,15321,20481,15467,17927,15061,14667,27589]),(676637,[13822,18989,27983,18449,13907,29254,16852,16832,28003,20163,36965,14199,23086,20701,10590,14089,21762,29900,28882,26416,22279,28438,16573,17644,17712,20663,21921,15814,22665,18928,24725,18431]),(604710,[25991,27045,24030,16852,16218,10516,12409,7365,22540,20232,15236,22416,29116,10543,25807,14229,18702,26014,11935,28870,16218,18054,18458,19942,14317,25450,6859,23637,17022,13254,15204,30229]),(621956,[15312,22507,25985,3177,22024,11875,29121,21759,15214,13405,12379,18689,17271,13656,20198,26231,22810,26809,11317,15069,16332,19535,24058,26932,16125,20003,29193,25973,19806,16678,28037,14476]),(640805,[24236,25345,21106,15841,24792,19992,15561,26711,18212,14541,22883,21374,14099,21661,6570,32010,19944,5490,16864,19755,21635,21034,13558,17386,33112,22760,14656,29471,19983,14368,19206,26649]),(601735,[13441,15095,13438,8848,18585,25779,24303,11920,18530,30910,22592,21176,17046,27987,24181,19563,10561,8041,27786,20445,5835,12115,19042,24406,14020,22265,14455,20891,28808,27080,14076,18515]),(549060,[377,18603,18046,29721,19472,22551,14604,22051,19648,13600,13698,15889,20659,14870,19391,15505,25729,20423,15691,16231,16042,5887,19189,20304,23313,13077,11632,22837,26421,8028,13818,11753]),(621606,[23264,29171,18466,25099,16513,25624,26689,10211,24836,20621,6734,15702,14988,24791,24273,14645,19614,9963,11909,29268,25636,17368,18333,10514,23470,10827,22011,22045,15342,25153,30941,7585]),(635184,[22521,27436,23747,27016,22942,11041,20605,17566,16786,21513,25157,14623,16658,5903,30591,20953,28224,12468,33845,2466,22745,23999,21517,9263,18542,20563,25248,18323,20814,25042,10556,16511]),(645826,[25980,17036,16290,26061,18120,25146,27693,22987,28357,20134,13580,16240,15955,24999,32822,7980,26954,9505,9579,24105,17330,26226,14214,16778,24317,10472,20879,20319,17230,21000,30323,17215]),(606676,[15237,19983,25563,6921,20229,9822,29068,18821,22557,19011,7919,18506,14192,24126,13912,19160,22078,28979,19679,11253,18473,22215,18238,31113,11831,25312,27288,30550,12540,13248,19918,8934])]
private def n3_1 : LNR := [(593664,[18882,14069,17369,18591,19834,16046,17619,17846,15284,17385,20069,14464,15252,19247,18926,19814,18523,20451,14350,23479,19801,20652,23755,17475,22542,25108,20315,17802,19607,18843,15663,14601]),(594382,[18323,14953,14642,8154,21729,29600,10431,18080,15772,19236,13124,22319,18937,21910,26581,16823,22691,17502,26379,17725,28084,9532,24146,14107,22497,15796,28971,15027,8071,8891,17200,27149]),(611258,[17033,11917,11955,26769,10491,17861,23370,24700,28650,20126,7187,25387,13640,15687,9137,25482,18685,29225,23971,18719,14798,21322,22808,10877,22232,13808,22531,14001,19282,27030,13759,28818]),(626610,[19866,13217,17370,9458,25625,31660,26961,17336,20740,25532,17011,14704,21903,20475,23751,22891,11725,10742,22939,21300,13703,19305,17439,26986,15294,21612,9288,18822,32769,23151,9741,23294]),(641547,[20087,22947,24467,15316,1804,25925,15842,18913,23659,16836,33211,14567,21619,18600,13427,14714,14091,22466,23902,24887,21454,25186,21191,27648,17315,14600,29099,15641,24896,16722,25091,15424]),(592668,[25141,32293,18001,11765,14579,8495,12773,16234,23575,21420,15921,26803,22797,11931,24452,14357,13681,21562,20283,28534,16302,19875,11192,12918,21037,30064,8485,15564,19433,10629,20270,22302]),(597892,[16828,17271,22485,10567,16643,11187,26781,19942,19039,20077,9354,19101,18248,17376,18015,24305,17841,21957,15161,14016,12969,17448,10300,27493,10028,28113,33869,30422,15614,11605,26087,17750]),(632349,[22631,26549,22905,14405,19764,20709,16122,26001,12946,15179,27473,16861,12244,25709,7943,26477,24904,11752,15663,15651,15192,24051,16714,17864,27403,18406,12117,31706,16195,19048,21331,30434]),(650882,[24742,12437,37598,28742,27501,6540,20489,23056,13743,15364,20812,22613,20451,23891,20047,13762,13427,20843,22088,22633,28747,6016,19068,26029,15935,15514,17629,15029,21397,27976,20542,26221]),(555581,[4412,24565,13019,17831,24662,10988,18131,19647,6740,30683,21536,20770,32741,23430,11139,20273,19706,17596,9454,18992,20732,21618,10770,13524,15380,6712,22597,10585,16945,21323,15236,13844]),(647486,[23094,21058,21677,29314,18695,23431,21307,21030,33901,22419,11781,14896,23055,28059,27686,9032,18651,7098,6102,20191,16101,22819,19040,13015,26480,17352,24130,20368,16307,24263,29484,15650]),(599903,[22811,25573,19571,23354,19102,13027,22080,14168,16049,20708,26801,16038,14292,3000,25824,18538,27664,11775,26672,1488,22572,23570,22355,11061,13799,19118,23796,18999,23218,23434,14812,14634]),(643451,[23895,24081,16114,20958,20866,18777,20140,20257,16821,9268,31458,25353,11825,30091,14512,36315,25642,14537,16597,17937,16875,19946,14503,18747,28033,14272,11989,29932,14675,14719,17559,26757])]
private def n3_2 : LNR := [(586743,[15056,11360,15885,21823,20522,18408,16915,16571,15713,16234,18558,16867,16584,14780,17107,19970,19049,16843,18514,22066,21533,21430,17512,16562,23715,23392,17799,17799,20376,19655,21607,16538]),(589764,[22592,11558,17266,11275,21944,34127,6005,5371,15320,20884,11919,21500,19058,21020,23227,17967,23797,22604,25083,12061,23314,15229,27091,19283,18991,10221,20620,18871,6742,18073,21780,24971]),(605419,[22997,22740,20952,11476,17765,19714,14474,28042,18747,7619,28523,19115,12441,24301,14117,30849,23803,10632,10430,16057,20618,20622,13243,17590,21865,15746,11988,29944,17267,19388,16785,25569]),(633908,[10959,16281,16174,10982,21974,22987,29054,14950,25595,26459,20630,19879,24884,25604,24073,23777,6325,8402,25527,17251,19537,14092,24757,27513,22070,25615,11397,19957,26437,22637,10490,17639]),(632354,[18181,19364,19609,17271,0,24027,16110,13829,24786,18649,34020,15670,21352,22838,12452,15189,17906,23623,27823,23947,18100,19095,12172,19628,16534,19892,33234,18204,26673,20587,23087,18502]),(596879,[16129,30231,21753,16397,10108,9376,15366,12422,19567,14165,12105,22915,24078,16535,28624,16370,23554,24849,22139,26364,15609,23655,11738,17908,22056,25748,7350,13904,16826,15024,15604,28410]),(636659,[19913,14529,24090,8794,25043,13530,24321,25733,23506,22351,10211,17762,23212,17593,15801,23664,20836,28458,20879,17309,14303,25145,9778,29581,19207,25343,29869,26614,11349,14570,24473,8892]),(626669,[23819,30068,21470,23171,26854,16851,14559,22451,13865,16804,23829,13185,18082,5322,28765,20335,21247,16009,32058,11623,16353,25591,24409,10343,14812,16532,25717,21117,21010,28051,11201,11166]),(577800,[8887,23117,22036,31948,21500,26456,6880,27043,28141,14994,15334,23651,17441,19727,17960,12621,19153,18571,10111,10056,10105,10492,20716,22798,19826,19904,19211,19257,28916,8193,14585,8170]),(535461,[4587,22027,14263,19643,20172,10939,20312,17347,4594,27924,24189,18324,33949,25544,12236,17484,13514,17160,7678,18943,16846,18103,14717,9088,10544,10217,22332,15807,12286,21005,15618,18069]),(633832,[28075,12802,33188,26090,20942,10628,19162,23149,5664,19259,19685,24659,13024,20559,21672,10559,10740,23596,17344,20634,24665,9471,18310,26259,19248,14603,19618,23684,24906,24726,21162,25749]),(616003,[12848,13143,14448,7766,21666,26231,32690,20046,22834,24878,20782,19133,18393,21573,29254,21136,13894,10070,23095,17611,12931,15049,18442,23025,19457,19461,9001,16863,31134,26661,11479,21009])]
private def n3_3 : LNR := [(608431,[19492,14102,18915,22781,20607,17897,15893,19671,19528,20779,21632,19099,16662,17065,18634,19430,16361,16502,12164,19715,20422,23514,25021,21925,16662,23744,18573,16123,16829,19853,20765,18071]),(629277,[13613,22086,22645,8925,26507,13565,26287,17914,19773,19750,8727,22104,18726,14895,15325,33687,18397,26258,19793,20477,19113,20572,13592,30476,19879,22453,27813,21662,14209,13921,29087,7046]),(613890,[20085,21468,14744,16621,20963,11677,10842,21334,24286,11678,30840,20548,11468,32660,11483,29487,27485,6582,20389,18902,16878,16452,14575,17532,21160,20343,17926,31804,14860,17890,17210,23718]),(629372,[10886,12211,20936,7513,24159,25147,26233,17385,20229,27439,20765,16851,14804,27972,27266,18481,15455,13468,26617,17324,9914,23748,20504,21177,22177,23627,10044,17162,29555,24471,11865,23987]),(653676,[22349,11003,30265,15224,9678,26758,21626,12694,28020,22050,34642,13792,26966,12267,10420,13513,22129,25314,22053,25701,28255,19511,16073,24410,20882,14451,23682,21172,25966,16708,16321,19781]),(576927,[18658,31262,15099,10386,15071,11013,6440,12861,21826,9499,14230,22603,27101,4605,27390,15266,16762,23072,14054,30300,12061,19582,18373,16647,17766,23528,12411,18970,22433,23471,19354,24833]),(638581,[25351,29425,19383,22713,21814,23819,33922,14341,23573,22068,12926,16036,17900,27375,23051,10536,24049,11022,7493,26933,24758,20136,21813,7556,21945,11382,19233,18351,19093,16677,28713,15194]),(645405,[22700,15955,30018,27277,23806,6177,21480,26475,5195,16501,21596,26020,13697,24009,25607,12001,8393,25365,23717,21921,29587,4721,16651,21872,22112,14965,16997,21249,22910,26611,23378,26442]),(579983,[5373,19437,21576,34370,17629,24782,15022,25322,15935,16993,14781,15072,22342,15961,18608,15222,29688,13471,21764,16366,11071,7685,21538,28073,17891,18702,12762,19436,26825,79,21789,14418]),(563595,[11565,24182,18544,28779,20836,32375,12659,27391,22134,15477,17892,21007,12405,17102,18808,14799,20665,23413,10067,14024,15789,6062,15157,21371,15760,18305,13823,21269,27360,9084,8999,6492]),(608512,[15964,21468,22016,16038,3307,29540,18820,15555,23524,15156,32887,9256,15825,13231,8299,9188,16420,20146,26521,23814,23500,25514,12024,25924,17175,14726,25408,16980,20006,23860,26444,19976])]
private def n3_4 : LNR := [(586902,[20792,10523,16738,22176,17239,17268,17618,16684,15033,16700,18558,15246,18503,19047,19048,20661,18924,17479,17810,18274,20582,21882,19436,16828,22215,23844,15775,16526,19284,20463,21967,13779]),(617489,[17506,14038,10309,12258,26268,33137,8459,18104,12537,19798,16291,18458,19679,22878,26602,18147,22120,24089,24376,16046,26696,12879,23129,15614,18612,19786,26695,16893,8611,13641,23245,30588]),(608766,[17364,13249,15427,24072,9807,19303,23622,32568,26737,23083,9709,17829,19694,10870,10027,26110,16519,25919,21282,21857,16769,18179,29951,11900,15593,14556,15493,18237,14278,23522,17170,28070]),(606676,[21428,15251,6221,26128,12720,18044,26449,29683,28218,19930,12474,18523,17216,16868,11579,27186,13175,30619,20680,21676,16036,15835,26198,13597,14883,13763,15865,18862,15771,21200,15787,24811]),(588184,[20041,14674,15645,10353,26018,25667,4926,16521,18674,19653,12436,16985,19786,23024,23510,20477,20931,18057,28696,13754,31491,11348,22822,14023,16184,14928,24430,11927,12575,9790,22118,26720]),(593121,[21179,30824,16264,18693,8138,9135,5932,11293,21453,22447,10101,23886,23029,15166,26335,16344,21253,22579,18426,26007,20656,25199,11735,22802,16425,27236,8320,17677,17264,17541,14213,25569]),(618011,[25637,26216,18560,10883,15054,19228,14402,26627,16850,16401,30849,17439,9141,25138,11594,31479,28581,8122,9400,16244,19003,16498,19011,21687,25643,20234,15261,26745,14632,20713,15697,25042]),(605272,[9098,16785,15372,8145,18861,30407,30100,18616,16154,22155,14450,21729,15910,25496,23578,15949,5002,12321,26377,17179,17718,20964,21886,23919,22047,24313,9261,21759,25146,24628,8675,21272]),(539704,[12968,23321,18807,18062,17520,11734,20042,15889,7958,23684,20711,17192,32143,26117,11459,17507,10472,15363,7640,13112,11274,23598,17774,15618,18738,11637,28786,11054,13826,17838,10704,17156]),(545178,[18866,20155,17561,12714,25021,10171,18148,20509,14274,24313,26239,18639,34860,22697,9290,11948,11204,18455,11641,13505,12250,22603,16961,16617,21853,9774,18902,8960,11423,18354,12232,15039])]
private def n3_5 : LNR := [(575066,[19977,12781,19834,18426,18528,19012,18583,19791,18407,12679,17392,14176,17045,17822,17201,17091,18590,16248,15446,21255,18873,19523,19854,16085,17354,26790,18808,14184,18682,20657,17127,16845]),(566642,[23432,18656,13292,7140,27706,29584,7555,14043,16697,16597,11953,17467,15744,17971,19337,17078,16054,22936,25233,11673,28835,8762,23360,15130,18756,12111,23857,12659,14267,13330,20120,25307]),(599309,[16456,14082,9924,26017,14255,13932,27321,25573,33689,22753,12011,22450,12453,11378,12427,28527,15169,23175,19423,20857,19086,20212,22202,10855,13825,10252,19714,12045,19467,18179,20436,31164]),(607475,[22048,12006,12381,25164,8641,19509,21816,26637,29024,25102,11200,26668,17189,12575,9246,23737,12922,26363,18209,15021,11500,19368,25771,10892,20390,14874,20906,18849,18814,24145,17733,28775]),(642431,[13639,20794,25270,23050,9830,28610,19280,9979,22584,13633,33548,13011,18189,19966,13852,15214,10818,27263,22770,21798,26428,32534,15550,21900,17933,15322,25148,18509,25926,14786,23309,21988]),(656411,[17412,21121,23927,8691,23168,11369,24115,27161,21854,19653,6692,18679,17571,21894,14395,20391,24061,32612,18486,13345,22458,28366,16327,31224,16486,27011,28318,30021,17620,18296,22761,10926]),(599921,[21472,26777,22942,16320,23852,24889,16232,23560,24731,15587,31248,24618,7097,24120,9395,30568,24626,10738,14864,20422,19382,13966,7245,15255,17151,18987,9512,25955,11851,15162,11487,19910]),(553274,[7331,17899,18146,31943,16788,24008,15686,24572,16344,14402,13938,16504,21644,16122,16789,14158,27215,20292,21036,12066,12565,10712,22004,25259,17997,14817,7688,21815,22087,4944,18889,7614]),(629746,[26972,26839,16690,21590,17080,24126,27690,14385,23064,23147,14145,15848,15400,26670,27093,11126,18643,14948,10632,29568,21047,17210,22900,8125,26374,11225,21139,23811,15117,21524,29777,5841])]
private def n3_6 : LNR := [(583423,[21100,14137,18118,20389,17822,17715,18084,15873,17148,18836,18973,18686,15040,18985,16640,21992,17525,15491,14869,17926,22880,20284,20627,17207,15179,25933,17886,14072,19342,20546,20144,13974]),(615793,[24266,17040,12536,11790,21353,30511,9164,11778,17111,19285,14085,23521,22058,24191,22371,18797,21236,22423,27572,5535,25451,12126,23598,18610,22143,18259,24476,13605,9913,17576,25185,28228]),(625237,[18326,17769,17477,28439,12596,16593,21670,29329,29442,28610,14590,18073,11931,17085,13665,27088,16442,32844,20746,16648,13789,20637,28660,9778,15605,14627,14788,16614,18389,18615,16976,27396]),(652079,[11105,17555,12602,9684,25081,28574,29592,15920,18788,27081,21776,16682,21339,23092,29945,24718,13190,13060,22601,24273,13035,17728,23697,29079,18723,23037,13596,17279,28211,26124,12973,21939]),(569686,[22401,32182,20304,19020,8704,9406,11442,8800,18179,19388,8565,16499,22046,13057,25789,15308,16741,19118,15987,23676,17054,23898,10912,22794,22187,28994,10534,13447,19373,8897,12674,32310]),(629561,[12922,17114,25846,5820,22295,11669,29495,18537,24133,17669,7907,25244,19470,19060,14901,19243,27723,27207,18595,11636,20361,27670,16733,32865,13648,23567,26917,26483,13371,16013,22514,12933]),(629305,[26351,12839,30390,29772,25119,9254,20738,16349,10003,11954,17024,22085,19009,23417,20125,16016,12120,19186,24772,27178,21527,10859,20479,31063,17559,8820,19684,16588,23245,24309,18129,23342]),(631501,[20927,25477,19117,27546,23925,13855,19075,21380,17622,20894,25777,17293,18324,4676,29839,18118,23311,14027,31897,10201,20264,26238,21748,10826,17008,19935,26926,24935,16876,22657,8342,12465])]
private def n3_7 : LNR := [(574158,[17143,10838,19006,19892,18693,17154,16313,15215,14563,18001,19026,17193,16214,19007,18644,21590,17168,21701,15836,18149,21950,20373,16874,13483,19582,21919,15116,18270,19638,19958,21182,14467]),(599105,[22276,13541,20230,11944,22411,32264,9942,16041,16460,19900,13744,18774,21261,18300,25841,18432,15934,15126,25906,13249,25651,13397,25707,16907,19757,18708,24363,13288,3578,13079,23786,29308]),(611018,[23988,22178,17664,11364,18014,16418,15223,22742,18537,7400,31945,23934,13205,25208,15743,32428,24371,8797,15175,19521,19594,18334,18309,20586,28569,11197,12030,30778,12778,15770,17092,22126]),(625132,[12719,19934,20220,17586,5265,29918,18444,17698,23179,13605,33666,13488,19754,17547,7642,9226,14435,25119,27799,24652,25613,28702,13208,25386,19934,17105,24258,17319,19267,22036,22176,18232]),(602794,[22612,33941,16833,16961,19918,13853,9878,9764,23912,24207,15284,22047,23011,6172,25680,13165,15196,29256,15562,28162,16182,17909,8859,18793,22498,27779,8794,19317,16367,18636,17131,25115]),(612557,[21080,28056,19634,24674,27333,14987,20872,18091,19357,13051,24624,12339,21289,5520,23287,18217,19076,13440,29402,7209,20538,22326,22568,8852,14694,20182,23892,25876,18785,28020,13099,12187]),(656406,[23985,17999,31165,30454,24950,9977,18968,22759,7723,19814,19186,25373,14221,24553,17692,11701,16467,21545,22124,25413,21489,6276,20951,27414,18550,18357,21457,14761,22864,29019,22711,26488])]
private def n3_8 : LNR := [(589014,[20725,13528,19261,18302,19066,21238,20038,14512,13776,14899,17674,16280,15973,19955,16803,21007,20917,23013,14601,19289,19412,19330,20657,16182,19214,24428,17720,15251,21049,21477,17653,15784]),(631583,[12942,22338,23062,12642,28109,10824,27263,19306,25567,19934,8591,19714,15492,15754,13692,24374,20142,22724,18830,13855,20859,20606,14083,32252,16784,30209,32609,22871,12512,14875,25330,13438]),(611117,[14713,10602,10575,7768,22883,23819,31095,19527,20167,25387,20552,17399,13261,25817,33325,17351,13979,13186,20730,20319,12175,25294,17997,27913,14822,15392,7583,19292,27853,19797,17263,23281]),(615876,[14322,19716,26173,15875,1835,27208,15749,17584,25707,18634,33934,11093,17577,11943,11489,12980,17312,19478,21698,21984,26976,23622,14769,28204,18315,17177,24536,13079,21156,23666,23418,18667]),(619684,[24406,24865,18116,25830,15572,22742,26013,11689,26794,24549,10041,16629,15487,25782,21482,12796,26805,7315,12639,29231,21909,17612,19167,13227,20893,10992,19670,20693,13876,23659,29816,9387]),(550854,[6519,19809,20968,30597,19311,23271,15340,21866,17426,14043,14539,15879,18941,14223,17222,12092,27028,17788,18676,15397,8171,9753,20670,23455,24062,15586,15323,18192,25423,941,15275,13068])]
private def n3_9 : LNR := [(574356,[21262,14247,19874,20935,18376,22854,19821,16885,16450,15299,18758,21536,19566,15594,17480,21436,16823,16743,17491,19260,15740,19458,17319,17356,14778,22254,14553,14058,14614,18313,21365,13858]),(643663,[24914,15555,12398,29856,10976,17027,28833,23573,26452,22029,12799,21565,16306,22233,13630,32735,19595,29608,22297,17853,14818,21015,22688,11144,16171,15262,22342,14859,22985,16575,14426,31144]),(594643,[22047,10442,8133,21407,7825,14497,27021,33409,28292,22222,11329,21166,16047,10163,15547,27174,14219,26839,18356,15885,16715,17449,19399,13890,20945,9759,19425,14718,22423,23643,17436,26821]),(575604,[26423,28400,10252,13923,15433,6863,10303,16400,22706,18296,16146,18870,24290,14509,23071,7741,19682,29177,18413,25721,12339,20679,11602,21880,21033,25210,5876,16422,16158,20557,15057,22172]),(539668,[8935,18248,15995,14684,17805,10495,15380,20581,7735,30518,26490,19446,31429,28019,11832,17912,13949,13992,11162,13766,11830,17128,10713,8332,14467,14259,27909,16201,16714,18689,15725,19328])]
private def n3_10 : LNR := [(575078,[24556,14039,21625,18035,18948,18775,19670,17277,16371,16836,19107,16520,20415,18472,17257,18746,21015,21559,20816,17169,13153,17890,15779,17272,21125,17557,13622,15841,15762,17770,19327,12772]),(599426,[22816,10454,11105,10962,23316,32170,5586,19571,14244,15031,13153,23174,23563,22192,25627,18553,24353,16263,23182,18329,24418,14872,21004,17449,15974,17992,29659,14539,10543,14395,18505,26432]),(602500,[9194,12015,16755,7603,22259,26349,21920,11341,21037,29055,19612,21705,18202,22648,27617,18812,9462,9673,27815,19813,5192,16955,24622,24868,17161,18673,10836,23762,22716,28052,15587,21189]),(656997,[23160,8538,36660,26132,28243,11424,20900,12626,19888,16980,23824,25488,25611,17080,18832,12384,15753,22875,16556,26303,29089,4272,21244,24221,16211,17403,19849,21571,23274,24326,17505,28775])]
private def n3_11 : LNR := [(591711,[25904,16969,16115,17835,19579,19973,23079,16570,17341,14466,22066,16043,21351,20795,18319,17944,18205,22849,18806,17282,17527,20126,18031,17027,20124,19546,15860,15340,20006,14707,19342,12584]),(632158,[24270,26533,9498,17243,25776,14248,12940,21052,22410,14570,32432,19852,11001,30137,7430,27154,24680,10214,14917,19672,23120,21068,21326,22885,20096,18446,14054,30268,14827,15028,17776,27235]),(622973,[22774,30068,17893,17215,24838,13353,15503,17991,12563,12064,22569,15730,16924,2389,27455,23479,23218,15862,24788,15450,12340,23319,30728,11307,14183,16321,29614,25351,25941,26859,20014,14870])]
private def n3_12 : LNR := [(607033,[18167,13056,19589,19338,21306,17692,18569,18723,17214,16356,21651,23992,18979,21919,18896,20326,20062,18824,19380,20893,19024,20499,17730,13332,19457,26643,17557,14755,19194,18748,21261,13901]),(595303,[17479,31561,17705,18117,15118,10432,6102,14714,22396,19097,14328,14965,23944,13928,31018,20878,18564,23835,12672,28591,21672,21294,7662,23924,14528,27924,8190,14979,18609,19135,18151,23791])]
private def n3_13 : LNR := [(600704,[19983,13758,14806,20388,17343,19668,19384,16451,13450,16253,15601,23683,20502,17998,16331,17425,20839,18799,17110,17978,23151,25033,18588,17965,20403,22747,17249,18441,23151,19945,19528,16753])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 32 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 268435456 18902 11433139328 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 268435456 18902 11433139328 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 268435456 18902 11433139328 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,3,5,6,7,8,9,10,11,13,15,16]
private def cSh4 : LNN := [[11,0,1,1,2,3,4,5,6,7,8,10,7,11],[0,11,0,1,6,2,3,4,5,11,7,9,8,7],[1,0,11,0,5,6,2,3,4,10,11,8,9,8],[1,1,0,11,4,5,6,2,3,9,10,7,10,9],[2,6,5,4,11,0,1,1,0,2,3,5,7,8],[3,2,6,5,0,11,0,1,1,6,2,4,11,7],[4,3,2,6,1,0,11,0,1,5,6,3,10,11],[5,4,3,2,1,1,0,11,0,4,5,2,9,10],[6,5,4,3,0,1,1,0,11,3,4,6,8,9],[7,11,10,9,2,6,5,4,3,11,0,1,2,3],[8,7,11,10,3,2,6,5,4,0,11,1,6,2],[10,9,8,7,5,4,3,2,6,1,1,11,4,5],[7,8,9,10,7,11,10,9,8,2,6,4,11,0],[11,7,8,9,8,7,11,10,9,3,2,5,0,11]]
private def cU4 : LU1 := [[(2,10,11,20000),(2,10,11,20000),(4,10,13,20000),(4,10,13,20000),(5,9,13,20000),(5,9,13,20000),(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(8,10,12,20000),(8,10,12,20000),(5,9,13,20000),(3,11,12,20000),(3,11,12,20000),(5,9,13,20000),(2,10,11,20000),(2,10,11,20000),(4,10,13,20000),(8,10,12,20000),(2,10,13,20000),(2,10,13,20000),(4,10,13,20000),(8,10,12,20000),(6,11,12,20000),(7,11,13,20000),(3,11,12,20000),(3,11,12,20000),(7,11,13,20000),(6,11,12,20000),(2,10,13,20000),(6,13,13,20000),(6,13,13,20000),(2,10,13,20000)],[(3,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000),(7,11,12,20000),(7,11,12,20000),(8,11,13,20000),(8,11,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(3,11,13,20000),(3,11,13,20000),(4,10,12,20000),(3,9,11,20000),(3,9,11,20000),(7,11,12,20000),(8,11,13,20000),(3,11,13,20000),(3,11,13,20000),(8,11,13,20000),(7,11,12,20000),(6,9,13,20000),(6,9,13,20000)],[(7,9,13,20000),(7,9,13,20000),(8,11,12,20000),(8,11,12,20000),(4,11,13,20000),(4,11,13,20000),(5,10,12,20000),(5,10,12,20000),(8,11,12,20000),(4,11,13,20000),(4,11,13,20000),(8,11,12,20000),(7,9,13,20000),(7,9,13,20000),(5,10,12,20000),(5,10,12,20000)],[(7,9,12,20000),(7,9,12,20000),(8,9,13,20000),(8,9,13,20000),(4,11,12,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(6,10,12,20000),(6,10,12,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(4,11,12,20000),(7,9,12,20000),(8,9,13,20000),(7,9,12,20000),(8,9,13,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(40055,[1620,1692,2096,1319,1895,1716,1559,1673,1936,1792,2448,2210,1287,2058,1508,2040,1495,1695,1751,2175,1907,2183]),(40070,[1297,1429,1528,1629,1290,2307,2767,2766,1125,1995,1532,1697,2932,1746,2056,2076,1097,507,2605,2231,1077,2381]),(41621,[2462,1169,1572,2632,2806,1947,1425,2507,1476,1598,2079,2877,2728,1727,2065,834,1272,2490,1214,2063,1956,722]),(41131,[2585,1180,1355,2540,2475,1763,1378,2161,1418,1605,2081,3298,2752,1871,2051,874,1315,2352,1429,1945,1987,716]),(41329,[2786,2331,1557,324,2147,2361,2742,1840,2636,1199,576,1307,1630,2560,1679,911,1830,2716,2387,1580,2232,1998]),(33888,[2329,1235,2535,1002,566,1431,1879,1274,1423,1312,1970,1922,1617,251,2816,1072,1184,2442,1093,874,1062,2599]),(42040,[698,1367,1002,2645,1269,1416,1591,949,2927,2513,1035,2118,2419,1773,2223,2728,2053,3120,2169,1579,2051,2395]),(39273,[1477,2704,2648,1475,2100,1206,2897,1179,2016,2020,2480,1475,2577,1535,1036,2319,2424,2027,1414,1402,444,418]),(34576,[2275,1155,2341,1572,1321,2904,991,323,2222,1792,500,1850,2245,1479,1083,1815,1972,397,708,2436,1892,1303]),(39963,[3235,2511,1129,3322,1513,1609,1886,1639,938,2596,1752,1145,912,2258,1091,1736,1827,1792,1406,1869,998,2799]),(36450,[1290,2907,1666,2234,2556,1572,2267,1411,1194,1603,1304,1814,840,136,1748,2329,754,1036,2041,1417,3241,1090]),(33435,[1423,1101,285,1200,1720,1036,1379,3001,2953,2109,1848,1686,522,768,2094,1229,2748,943,1415,1821,1048,1106]),(36095,[3224,2435,147,2406,459,1425,1501,1093,639,2157,2324,1225,1167,2548,888,2263,1859,1661,1608,1657,1659,1750]),(37561,[562,1833,2851,2729,626,2777,1176,2169,1814,1124,2247,957,1055,2259,1395,409,2634,1723,2369,894,2370,1588])]
private def n4_1 : LNR := [(40211,[1671,1831,2079,1440,1680,1417,1602,1892,2071,1576,2395,2153,1535,2100,1421,2094,1489,1728,1613,2170,2075,2179]),(40849,[1516,1459,1505,1673,1318,2426,2603,2847,1274,1966,1650,1785,2947,1581,2062,2061,1332,422,2729,1959,1206,2528]),(41990,[2769,890,1631,2500,2706,2311,1718,2281,1188,1623,2393,2933,2617,1769,1735,1094,1511,2483,1393,1478,2205,762]),(34999,[2352,1265,2555,1623,1255,2847,786,551,2245,1757,493,1744,2190,1507,939,2054,1941,498,874,2264,1940,1319]),(40561,[2658,2300,1217,194,1987,2299,2726,1667,2572,1288,605,1419,1645,2390,1645,830,2029,2526,2446,1882,2338,1898]),(32333,[2257,1324,2252,926,267,1232,1773,1238,1398,1410,2020,2084,1681,326,2494,848,1033,2297,1040,747,1292,2394]),(42627,[859,1332,1201,2748,1524,1560,1401,966,2946,2592,1222,1937,2499,1653,2486,2566,2056,3143,2167,1397,1924,2448]),(39248,[1400,2890,2475,1571,2036,1118,2913,1090,1958,2015,2382,1780,2580,1569,1098,2088,2659,1887,1494,1539,276,430]),(35901,[587,1746,1525,2512,803,2488,1569,1764,1550,707,2733,627,1775,1519,1153,359,2590,1775,1927,1881,2613,1698]),(38278,[2908,2757,533,3205,1190,1628,1895,1465,1112,2477,1736,1521,668,2560,1418,1592,1401,1772,1176,2098,874,2292]),(30333,[855,1317,1071,1312,2883,897,996,1176,789,147,1046,2045,1807,2769,1196,1763,1487,1290,1877,466,955,2189]),(37894,[1018,2675,2610,2301,1955,1816,1947,1642,1479,2334,1303,2412,176,1238,2407,1872,887,1093,2477,852,2608,792]),(36916,[2411,2803,736,2146,1355,1779,926,800,389,2624,1843,1443,801,2078,1584,1586,1610,2090,2036,3127,725,2024])]
private def n4_2 : LNR := [(40169,[1805,1895,2083,1483,1694,1315,1529,1903,2173,1501,2373,2140,1577,2064,1455,2097,1556,1606,1632,2115,1995,2178]),(41550,[1700,1586,1440,1849,1131,2353,2693,2587,1490,1636,1628,1943,2890,1655,2455,2069,1579,270,3127,2020,1100,2349]),(39318,[1404,2760,2554,1403,1955,1314,2862,1104,1753,2173,2375,1737,2449,1671,1169,2134,2826,1948,1526,1465,365,371]),(35028,[2268,1307,2679,1690,1472,2646,760,645,2304,1995,306,1806,2234,1643,1048,1802,1955,423,710,2099,1751,1485]),(40568,[2619,2308,1369,211,2195,2296,2699,1769,2588,1383,626,1436,1485,2395,1475,752,1944,2611,2516,1702,2238,1951]),(32848,[2383,1199,2319,848,241,1246,1873,1222,1295,1420,2037,1959,1752,431,2465,1020,1230,2321,1139,547,1466,2435]),(42295,[710,1479,949,2660,1537,1548,1453,773,2875,2473,1239,2050,2547,1585,2403,2662,2187,3085,2021,1417,2120,2522]),(33855,[1757,912,560,1039,1806,1291,1221,2836,2673,2402,1924,1746,511,1090,1904,1504,2814,776,1564,1168,1333,1024]),(36488,[350,1837,1919,2831,1074,2637,1502,1888,1683,728,2624,800,1512,1619,1071,269,2562,1803,1679,1698,2374,2028]),(36778,[1415,3263,1819,2255,2426,1362,2105,1446,1330,1653,1163,1845,911,171,2054,2226,710,915,1960,1342,3298,1109]),(31822,[648,1084,1019,899,2986,1675,1146,697,281,467,1598,1874,1309,2028,1699,2098,1525,1843,1966,1908,843,2229]),(36606,[533,2299,1977,1691,2241,1970,2640,1990,1107,2775,1237,2024,624,964,1408,2307,412,1675,1134,1377,3042,1179])]
private def n4_3 : LNR := [(39358,[1546,1708,1845,1224,1629,1794,1817,1443,1867,1675,2509,2300,1437,2067,1561,1926,1653,1583,1490,2149,1982,2153]),(42194,[686,1311,1146,2422,1483,1747,1348,776,2689,2774,1222,1820,2429,1780,2291,2879,2183,3224,2144,1284,2241,2315]),(39050,[1506,2955,2573,1433,1891,1139,2637,1044,1948,1941,2360,1424,2540,1554,1137,2226,2705,2116,1711,1518,354,338]),(33402,[2100,1210,2407,1648,1165,2588,789,508,2156,1816,218,1588,2258,1576,1062,1791,1899,426,713,2277,1973,1234]),(40946,[2775,2441,1551,217,2166,2467,2285,1720,2825,1498,727,1331,1339,2550,1797,904,1922,2685,2488,1351,2196,1711]),(32973,[2436,1261,2552,1103,372,1216,1882,1240,1354,1273,1826,1682,1569,201,2674,1212,1339,2392,1077,587,1147,2578]),(31420,[730,1416,1187,1474,2968,1033,1189,1063,609,187,847,2087,1412,2479,1766,1782,1913,1403,1875,962,904,2134]),(33444,[1737,967,271,1126,2219,1039,1051,2747,2776,2339,2279,1366,642,648,1821,1303,2591,910,1445,1658,1310,1199]),(38130,[3077,2755,526,3080,1228,1612,1771,1357,786,2610,1890,1290,822,2432,676,1455,1739,1763,1858,2182,811,2410]),(33555,[1375,755,830,1260,1948,1305,1962,3438,2374,2529,1345,1544,484,1327,1560,1895,2231,1198,72,1098,1540,1485]),(34100,[900,1695,2118,1458,3344,769,176,1855,1353,650,1200,1799,1859,1910,964,2034,1179,1926,2240,1291,627,2753])]
private def n4_4 : LNR := [(39712,[1731,1665,2222,1569,1817,1130,1654,1771,1691,1785,2105,1520,1567,2388,2131,1891,1857,1499,1469,2078,2232,1940]),(38967,[1357,2132,1344,1232,1269,2561,1563,2975,1136,2274,1704,998,3031,1952,2462,2071,1057,775,2297,1562,1211,2004]),(41366,[2561,1173,1782,2254,1954,2155,1230,2834,609,1413,1629,2967,2103,1787,1939,1787,2279,2732,1548,1853,2174,603]),(40789,[2385,1284,1941,2242,1841,1891,1028,2990,732,1325,1527,2849,2096,1735,1791,1856,2015,2896,1726,2049,2069,521]),(39647,[1430,2285,1253,1113,1318,2716,1484,2922,1208,2150,1966,1162,2996,1849,2457,2351,1213,729,2226,1473,1267,2079]),(38705,[2627,1501,1496,804,2057,2203,2820,1847,2602,952,938,734,1268,2328,1683,1411,1146,2632,2465,1855,1949,1387]),(34149,[2126,1426,2572,1227,506,1459,1512,1223,1658,1803,2212,2456,1369,1101,2518,813,779,1985,1677,354,1322,2051]),(37934,[838,2311,2562,1230,2149,1602,2973,1659,1733,2549,2170,1805,2011,1868,760,1975,2047,2145,903,1399,560,685]),(38464,[2923,2735,642,3074,1187,1729,1754,1333,915,2628,1900,1579,584,2364,1208,1525,1453,1814,1453,2345,795,2524]),(36394,[1369,2935,1579,2380,2791,1428,2345,1526,1178,1674,1266,1481,942,120,1806,2247,713,1104,1682,1363,3316,1149])]
private def n4_5 : LNR := [(39601,[1708,1650,2194,1496,1749,1109,1614,1656,1652,1742,2154,1518,1662,2377,2132,1863,1827,1573,1532,2205,2247,1941]),(40420,[1382,2361,1386,1147,1326,2841,1558,2935,1288,2231,1914,1349,2947,1937,2540,2276,1161,733,2197,1491,1318,2102]),(41093,[2504,1301,1961,2252,2060,2018,996,2867,671,1437,1583,2724,2161,1665,1792,1747,2057,2922,1684,2043,2098,550]),(40946,[2404,1334,1911,2064,1895,2049,1042,2875,614,1489,1579,2847,2175,1670,1734,1735,2205,2941,1581,2001,2231,570]),(34425,[2081,1001,2709,1902,1394,2637,866,579,2021,2014,520,1735,1802,1729,1087,1786,1566,489,1383,2191,1694,1239]),(40065,[2382,1889,1386,485,2329,2595,2720,1518,2464,1127,923,1238,1244,2231,1881,1100,1457,2668,2538,2297,1837,1756]),(41362,[876,1323,1372,2803,1940,1236,1224,1158,2823,2499,1110,1525,2564,1389,2191,2296,1826,3002,2292,1594,1792,2527]),(37826,[311,2086,1903,2421,1168,3034,1544,2044,1880,792,2962,1101,1373,1485,811,559,2548,1841,1642,1848,2330,2143]),(39092,[3223,2401,1042,3322,1494,1516,1897,1777,783,2695,1693,1093,847,2357,869,1609,1736,1758,1356,1808,981,2835])]
private def n4_6 : LNR := [(40357,[1797,1643,2229,1504,1869,1168,1807,1702,1665,1792,2109,1629,1649,2216,2168,1898,2007,1498,1462,2182,2230,2133]),(40161,[1411,2139,1406,1233,1339,2784,1676,2881,1187,2212,1857,1271,3052,1974,2542,2201,1169,719,2247,1466,1252,2143]),(42414,[2652,1409,1951,2212,2020,2152,1100,2737,759,1356,1773,3042,2153,1602,1882,1939,2345,2784,1771,1945,2147,683]),(37304,[1073,2596,2352,1366,2026,1291,2546,1171,1522,2397,2220,1364,2204,1580,1372,1576,2188,2201,1499,2167,236,357]),(35270,[2163,1411,2344,1687,1444,2589,842,797,2340,1833,723,1842,2079,1587,930,1891,1680,747,830,2279,1774,1458]),(31502,[2457,1287,1772,836,217,1042,1542,1061,1352,1614,2354,1675,1911,796,1944,1203,794,2253,1225,471,1836,1860]),(34469,[1660,868,520,1378,2346,1139,1123,2892,2828,2217,1937,1483,683,549,1954,1431,2873,898,1524,1725,995,1446]),(37326,[531,1763,2057,2746,952,2750,1524,1814,1670,649,2869,725,1398,1617,930,507,2833,1791,2213,1522,2468,1997])]
private def n4_7 : LNR := [(39937,[1670,1667,2263,1485,1868,1211,1633,1735,1660,1837,2129,1543,1559,2316,2170,1854,1877,1598,1428,2197,2219,2018]),(39965,[1306,2285,1393,1132,1312,2720,1674,3008,1151,2245,1698,1238,2954,1859,2480,2306,1212,842,2142,1627,1163,2218]),(39901,[499,839,1101,2397,1643,1642,1812,1272,2503,2909,1138,1793,2239,1712,1771,2381,1626,3090,1611,1427,2205,2291]),(38269,[1260,2578,2477,1670,1955,894,2849,1347,1917,2195,2084,1660,2590,1627,1229,1502,2245,1852,1684,1854,364,436]),(40993,[2676,1747,2134,955,2100,2522,2601,1816,2683,1397,889,1210,934,2567,1752,1150,1525,2299,3115,1364,1921,1636]),(31433,[787,1503,1064,1516,2993,889,1239,1270,796,120,1012,2183,1785,2576,1389,1815,1840,1182,1633,539,1024,2278]),(34577,[1720,405,640,1110,1914,1437,1400,2684,2461,2291,2147,1711,197,810,1692,2076,3143,712,1934,1599,1192,1302])]
private def n4_8 : LNR := [(40055,[1778,1626,2250,1542,1953,1232,1670,1709,1618,1892,2143,1381,1697,2278,2100,1785,2035,1564,1423,2044,2284,2051]),(32977,[2172,1437,2576,997,963,865,1070,1540,1518,1567,1903,1668,1770,275,1865,894,934,2376,1736,978,1214,2659]),(39099,[1111,924,664,2206,1175,1406,1606,612,2195,2652,1625,1587,2583,1791,1732,2526,1864,2763,2466,1361,2443,1807]),(33863,[1811,1318,2048,1405,1302,2816,822,240,1966,1690,776,1979,1623,1534,1689,1852,1538,824,994,3027,1386,1223]),(37574,[1588,2960,1803,2502,2772,1390,2264,1431,1172,1895,1279,1628,961,207,1884,2172,754,845,2235,1337,3261,1234]),(30201,[694,1162,1006,1543,3170,1093,1217,1165,712,92,1106,1932,1561,2712,1560,1734,1515,1256,1513,500,837,2121])]
private def n4_9 : LNR := [(39774,[1797,1578,2112,1463,1955,1104,1706,1668,1710,1940,2212,1632,1773,2348,2032,1689,1729,1448,1522,2069,2352,1935]),(40209,[1314,2253,1468,1195,1289,2753,1545,3044,1270,2114,1819,1274,2977,2046,2259,2400,1114,784,2231,1595,1201,2264]),(42471,[2574,1058,2007,2087,2530,2440,1076,2714,596,1407,1935,2872,2000,1371,1805,1979,2105,2891,1627,2262,2070,1065]),(38883,[2692,1641,1708,1131,2107,2331,2111,1886,3235,611,1532,369,1222,2700,1733,2015,650,2703,2265,1608,1566,1067]),(33005,[2290,855,2532,1228,332,1317,2191,1159,1186,1317,2142,2025,1648,159,2665,1091,991,2229,1287,825,960,2576])]
private def n4_10 : LNR := [(39431,[1774,1606,2264,1572,1853,1039,1720,1802,1570,1907,1941,1474,1644,2329,2005,1866,1936,1462,1425,1893,2330,2019]),(40532,[2242,1206,1798,1984,2020,1885,911,3064,674,1683,1596,2831,2064,1583,1601,1766,1785,3109,1603,2205,2237,685]),(34966,[2327,1064,2851,1667,1148,2984,786,642,2135,1794,238,1685,1858,1480,1118,2080,2091,523,1032,2434,1614,1415]),(39481,[2668,1167,1842,1248,2219,2400,2668,1958,2871,665,1460,281,1224,2472,2197,1769,466,2750,2131,2310,1571,1144])]
private def n4_11 : LNR := [(38945,[1798,1408,2088,1752,1814,1122,1848,1680,1441,1904,1981,1247,1722,2318,2331,1782,1896,1415,1589,2059,2091,1659]),(43844,[849,1393,1011,2592,1771,1629,1740,826,3010,2634,1260,2190,2506,1850,2475,2672,2050,3222,1765,1380,2322,2697]),(40495,[1784,2780,2573,1573,2131,1344,3201,1029,1996,1725,2641,1923,2696,1384,1076,2328,2807,1839,1430,1472,255,508])]
private def n4_12 : LNR := [(37541,[1490,1473,1969,1759,1242,848,1905,1955,1834,1492,1659,1930,1736,1836,1465,1752,1476,1649,1973,2471,1864,1763]),(39731,[1587,1454,1061,1412,1848,2493,2066,2157,1567,2681,2313,1952,3337,2072,1857,1004,604,541,2477,1636,1663,1949])]
private def n4_13 : LNR := [(37457,[1564,1892,1584,1735,1153,953,1985,1932,2067,1374,1394,2183,1759,1973,1554,1510,1669,1528,1715,2252,1925,1756])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1536 22 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 2359296 1719 65009142 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 2359296 1719 65009142 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 2359296 1719 65009142 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,3,4,5,6,7,8,9,10,11,12,15,16]
private def cSh5 : LNN := [[11,0,1,0,2,3,4,5,6,7,8,9,7,11],[0,11,1,1,6,2,3,4,5,11,7,8,8,7],[1,1,11,0,4,5,6,2,3,9,10,11,10,9],[0,1,0,11,3,4,5,6,2,8,9,10,11,10],[2,6,4,3,11,0,1,1,0,2,3,4,7,8],[3,2,5,4,0,11,0,1,1,6,2,3,11,7],[4,3,6,5,1,0,11,0,1,5,6,2,10,11],[5,4,2,6,1,1,0,11,0,4,5,6,9,10],[6,5,3,2,0,1,1,0,11,3,4,5,8,9],[7,11,9,8,2,6,5,4,3,11,0,1,2,3],[8,7,10,9,3,2,6,5,4,0,11,0,6,2],[9,8,11,10,4,3,2,6,5,1,0,11,5,6],[7,8,10,11,7,11,10,9,8,2,6,5,11,0],[11,7,9,10,8,7,11,10,9,3,2,6,0,11]]
private def cU5 : LU1 := [[(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(5,9,13,20000),(7,11,12,20000),(7,11,12,20000),(5,9,13,20000),(5,9,13,20000),(2,9,11,20000),(2,9,11,20000),(7,11,12,20000),(2,11,13,20000),(2,11,13,20000),(7,11,12,20000),(2,11,13,20000),(2,11,13,20000)],[(3,9,11,20000),(2,9,11,20000),(2,9,11,20000),(3,9,11,20000),(5,9,12,20000),(5,9,12,20000),(6,9,13,20000),(6,9,13,20000),(8,11,12,20000),(8,11,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(3,9,11,20000),(3,9,11,20000),(8,11,12,20000),(3,9,12,20000),(3,9,12,20000),(8,11,12,20000),(2,9,11,20000),(2,9,11,20000),(5,9,12,20000),(6,9,13,20000),(3,9,12,20000),(3,9,12,20000),(5,9,12,20000),(6,9,13,20000)],[(7,10,13,20000),(7,10,13,20000),(8,9,13,20000),(8,9,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(8,9,13,20000),(8,9,13,20000),(7,10,13,20000),(7,10,13,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000)],[(4,9,13,20000),(4,9,13,20000),(6,11,12,20000),(6,11,12,20000),(4,9,13,20000),(4,9,13,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(70528,[2988,2829,2857,2411,1754,2056,2314,2950,2520,2724,2653,2933,3510,2485,3217,3002,3125,2026,2439,2815,2843,3047,2639,3017,2641,2733]),(65203,[2455,2737,3160,1403,2007,1260,2935,1699,4114,2447,3700,2625,3131,3219,1496,2790,2435,3482,3357,2255,1931,1567,3075,2187,2602,1134]),(73032,[2849,2498,2987,1896,2759,3358,1994,2686,3589,4241,2980,1287,1835,2741,3726,4482,1099,2726,2687,1964,3780,2429,3499,2975,2623,3342]),(64837,[3021,2891,3096,1214,2779,1424,2792,1534,3923,2196,3517,2705,3716,2735,1714,2878,2214,3654,3047,2116,1370,1416,2747,2382,2405,1351]),(71535,[1838,2708,2376,2851,2377,3274,2687,206,1851,3294,2439,4114,2924,2649,1610,2782,2825,2396,3897,3855,2529,2834,3513,2936,2515,4255]),(64566,[2749,1975,567,3071,3069,2176,1577,2077,1797,935,3000,2949,1731,3215,2722,3493,3678,3316,1619,2861,4240,2329,2371,1760,2988,2301]),(70786,[3707,1202,2231,2703,3687,2219,3987,2483,2787,2507,2427,2385,3728,3205,2922,1137,1530,1792,4070,2413,4400,3552,2212,2360,2474,2666]),(69008,[2331,2696,2218,1994,3479,3529,1971,4289,2980,1589,4173,2497,3043,2025,1156,1947,1637,2137,1727,3890,2200,3720,3043,2977,2449,3311]),(65797,[624,2786,3375,2723,3354,1835,3724,2555,2241,2754,3420,1672,1813,1269,4259,1944,3788,2293,2628,2621,2409,2589,2805,1533,1858,2925]),(69497,[2680,2123,2594,3474,900,3507,2284,3703,3591,3402,1478,2354,2829,1766,2552,1877,3426,4694,3669,3387,3082,1261,923,1925,2560,3456]),(67357,[2178,1386,3629,3893,3025,3665,2404,2396,2158,3583,2215,3151,3226,2210,1444,2189,3064,2609,903,867,2858,2565,2971,3982,3156,1630]),(74468,[3138,2297,2116,2745,3698,4389,2264,4168,2797,3520,2700,4156,2417,3831,3479,3462,3641,1444,3986,2731,897,2372,2403,2033,2159,1625]),(69890,[2246,1816,3078,3503,1622,3825,2841,2777,3478,1845,1289,1144,2914,2191,2823,3283,2936,3989,3354,4056,2023,2563,251,3550,3827,2666]),(72302,[2937,4399,1996,2947,2939,1900,2668,2725,2430,4165,1667,1830,2767,3885,3124,1801,2444,4401,1696,2729,2015,4513,3570,1904,2521,2329])]
private def n5_1 : LNR := [(70608,[2864,2492,2881,2206,2039,1917,2111,3243,2485,3070,2763,3094,3095,2465,2938,2791,3522,2219,2493,2778,2700,2928,2726,2982,2806,3000]),(72018,[2942,1942,3122,1801,3233,3398,1803,2157,3907,4108,2623,1528,1234,2630,3096,4777,1997,2778,2515,1875,3566,3057,2874,3233,2514,3308]),(73709,[2797,2238,3002,2274,2815,3219,1959,2022,3814,4063,3146,1603,1908,3137,3351,4683,1783,2979,2357,1401,3377,3878,2973,2273,2903,3754]),(65636,[691,2566,3165,3109,3099,2042,3735,2316,2002,2398,3718,1567,1619,1785,4756,1597,3150,2372,2488,2655,2088,2464,3108,1997,2092,3057]),(72086,[1701,3171,2379,2738,2035,3453,2869,362,1361,2787,2701,4079,2813,2809,2084,2747,2271,2099,4172,3659,2665,2784,3472,3452,3329,4094]),(65381,[3216,2018,1599,2759,2813,2356,1815,2138,1209,826,2841,2419,1898,3355,2601,3421,3491,3416,2019,3447,4524,1578,3016,1831,2627,2148]),(68757,[3970,1181,2635,2583,3999,1906,3227,2508,2617,2178,1721,2245,3738,2664,3005,1421,1799,1682,4312,2232,3886,3517,1996,2453,2625,2657]),(69157,[2799,3221,2172,2203,3427,3563,1759,3673,3193,1794,4524,1996,2517,2091,1042,1551,1917,2139,1957,3906,2563,4186,2402,2867,2492,3203]),(69076,[3511,4391,1451,2132,3066,2232,2875,3263,1259,4040,741,2288,2362,2504,2690,2107,2046,4741,2231,2722,1012,3690,4035,3051,2261,2375]),(66750,[2030,1694,2609,2930,626,4215,3427,3245,3425,2693,1265,2502,2675,1496,2831,2638,2896,3701,3027,3852,2787,2410,710,2219,2361,2486]),(69163,[2713,2972,2953,3953,2960,4236,2247,1915,2927,2214,2149,3051,4078,1369,2458,1959,3679,2744,1247,258,3024,2769,3117,3707,2879,1585]),(67371,[1166,3428,2454,4128,2698,3670,2643,2666,2125,3966,2694,1992,4513,3052,1369,2442,3423,1933,1298,712,3512,1679,2224,2920,3030,1634]),(73387,[1802,930,2690,3235,1028,3520,3680,3922,3849,2405,2030,2801,2364,2704,2697,2235,2589,4707,2982,3728,2945,3209,1817,3323,3319,2876])]
private def n5_2 : LNR := [(71184,[2740,2858,3352,2783,2339,1957,2175,2891,2178,3085,2796,2817,3459,2406,2948,3269,3013,2459,2311,2944,2594,2935,2156,2925,3037,2757]),(65334,[2342,3177,3397,1514,1820,1358,2685,1489,4407,2500,3654,3084,2971,3769,1639,2298,2144,3298,2963,2264,2000,1776,2583,1996,3061,1145]),(66123,[3693,1274,2923,2646,3481,1507,2754,2539,2560,2535,1710,2218,3312,2962,2856,943,1871,1386,4040,2207,4148,3594,1924,2064,2087,2889]),(66995,[2323,3116,2376,1549,2769,3549,1854,3819,3148,1636,3866,2221,2873,1662,1299,1804,1754,1734,1577,4159,2487,4046,3361,2819,2260,2934]),(66174,[641,2655,3311,2661,3376,2256,3715,2165,2460,2374,3492,1680,1863,1497,4753,1941,3156,2274,2659,3158,2396,1895,2753,2400,1826,2817]),(73521,[1619,3330,2376,2664,1952,3228,3454,513,1543,3045,2654,3437,2851,3274,1631,3235,2743,2172,4359,3583,2915,3041,3520,3778,2620,3984]),(67326,[3280,1943,1651,2732,3329,2447,1888,2132,1338,453,2768,2071,2290,3391,2528,3719,3683,3542,2000,3424,4004,1911,3122,1998,3334,2348]),(78742,[3432,2205,2804,4640,3810,3551,1590,3607,3520,2435,3361,4121,2969,3464,3842,3619,3476,2570,3607,2850,808,3176,3974,1840,1348,2123]),(70132,[3875,4219,2129,3623,3068,1980,4635,3125,3518,2402,2150,3770,1401,1948,1887,3192,2588,1385,1742,2003,2343,2269,1717,2305,2966,3892]),(68378,[3128,4321,746,2444,3056,1755,2392,2955,1824,4095,1127,2120,2720,2879,3107,1586,2410,4768,2337,2230,1692,3919,3291,2812,2187,2477]),(67537,[4936,3217,3042,3274,1886,2421,4021,3157,2168,2830,2438,3696,705,2582,2072,1906,2586,1728,1299,2859,2101,1017,2378,2351,2831,4036]),(76769,[3051,2254,3170,3028,4416,4200,2807,4205,2271,3094,2759,3507,2467,3145,2644,4075,3479,2064,4356,3441,1202,2795,3007,1532,2711,1089])]
private def n5_3 : LNR := [(73909,[3195,3070,3168,2411,2039,2131,2640,3298,2254,2772,3239,2772,3219,2617,3193,3023,3177,2301,2943,2818,2920,2975,2952,3121,2967,2694]),(66504,[2978,2255,1407,2798,3208,2356,2156,2371,1359,1222,2830,2257,2432,3188,2294,3969,3622,3269,1886,3357,4442,1526,2737,1602,2827,2156]),(66045,[3775,782,2414,2484,3713,1658,3348,2511,2454,2812,1722,2384,3656,2508,2644,1456,1734,1562,3883,2438,3969,3125,1980,2347,2119,2567]),(67381,[2448,2483,2851,1910,3225,3686,1627,3815,3119,1870,4034,2165,2468,2058,1062,1800,2098,1794,1839,4179,2316,3789,2388,2758,2496,3103]),(64851,[792,2669,3132,2520,3235,2274,3631,2449,2436,2354,3210,1467,1489,1546,4574,1726,3387,2146,2636,2732,2071,2172,3059,2406,1885,2853]),(71062,[1717,3229,2741,2851,2235,3501,2964,414,1465,3064,2386,3580,2983,2668,1723,3246,2294,1999,3981,3947,2653,2798,3047,3343,2464,3769]),(68354,[1857,2824,2418,4018,3042,3767,2415,2731,2461,2959,2438,2271,4091,1733,1364,2571,3722,2352,2227,0,2973,2540,2632,4153,3231,1564]),(75684,[2927,1715,2509,3316,3596,3478,2176,3681,3230,3575,2534,3563,3389,4676,3202,3376,3641,2136,2940,3050,1036,1725,3249,1921,2080,2963]),(66910,[3600,3262,2433,4246,2224,1529,3801,3179,3112,2197,2145,3825,1106,1839,2417,3168,1537,1686,1479,2029,1881,2092,2588,2511,3501,3523]),(69116,[3524,4016,2206,2424,3109,2375,2031,2619,1843,3585,447,2159,2256,2717,3095,2305,2015,4156,2104,3509,1859,3825,4119,3181,2375,1262]),(73295,[4181,3720,2893,4077,3536,1658,4260,2667,3199,2430,2535,3520,1462,1831,1905,3323,2909,2506,2071,2433,2116,2717,1272,2502,3432,4140])]
private def n5_4 : LNR := [(74402,[3196,2586,2996,2352,2136,2611,2884,2974,2274,2993,3266,3182,3488,2602,3399,2733,3061,2657,2424,2983,2868,3106,2815,2862,3366,2588]),(61984,[2530,2590,2928,1296,2215,2162,2428,1340,3638,1873,3514,3444,2965,3047,2256,2541,1748,3683,2811,1725,1330,1953,1549,2568,2737,1113]),(73004,[2523,2648,2851,1640,2813,3974,2307,2986,3318,3049,2612,2216,1891,2365,3605,4391,1255,3091,3096,980,3714,3182,3073,2346,3307,3771]),(72558,[2529,2703,3323,1500,3014,3558,1969,3031,3192,3385,2612,2119,2387,2360,3317,4645,1288,3033,2668,1189,3645,2500,3089,2304,2997,4201]),(61654,[2692,2745,3012,1153,1937,1737,2909,1694,3247,1856,3738,3393,2889,3132,1734,2568,2269,3377,2940,1255,1271,1989,2150,2038,2380,1549]),(76956,[1801,3769,3274,3097,3329,2732,2632,290,2143,3599,2883,4543,2427,2844,1684,2912,3408,3204,3807,3747,3321,3158,2237,3456,2463,4196]),(65029,[2715,2360,1217,3124,2621,2842,1738,2422,1434,1693,2835,2136,2123,3981,2339,2918,3192,3089,1730,2858,4443,1873,2469,1268,3632,1977]),(70699,[3360,1331,3077,2203,4103,1349,3627,3407,2810,3152,1600,2560,3519,3451,2252,1108,1945,2121,3988,2349,4511,2344,2624,2807,2379,2722]),(69365,[2091,1683,2516,3156,485,3769,3829,3870,3370,2839,1573,2025,2632,1762,2358,2998,3040,4073,3731,3786,2838,2449,1361,2879,1940,2312]),(70157,[2099,2643,2692,3987,3179,4033,2534,2365,2804,2154,2127,2244,4373,2609,2123,2776,3619,2379,1503,470,2732,2834,2732,4435,2587,2124])]
private def n5_5 : LNR := [(75521,[2728,2872,3006,2455,2458,2445,2808,3386,2401,3103,3378,3270,3256,2770,3192,2767,3084,2904,2754,2717,3261,3151,2488,3000,3421,2446]),(64051,[2636,3145,3000,853,2253,2113,3042,1959,3446,2053,3449,3348,3056,3605,2017,2359,1760,3668,2932,1797,1654,1456,2057,2778,2017,1598]),(71880,[2990,2056,3341,1810,2967,3473,2125,2978,3068,4004,2856,2383,2020,2104,2983,4505,1296,3243,2509,1305,3619,2466,3380,1864,2376,4159]),(72619,[2949,1933,2621,1501,3149,3682,2372,2849,3438,3857,2623,2427,2414,2163,3431,4567,1478,3175,2512,1423,3078,2716,3330,1925,2789,4217]),(65657,[209,3226,3380,3296,2768,2129,3722,2312,2790,3469,3186,1438,1714,2658,4368,1638,3079,1754,1739,2789,2678,2332,2928,1341,2434,2280]),(71954,[1476,3522,3226,2405,2363,3451,2383,1194,1911,2647,1566,3934,2435,3182,1572,2604,2565,1920,4371,3458,3163,2827,3519,3027,3730,3503]),(66715,[4127,2234,2300,2462,2472,2698,2294,2183,1185,1826,2716,2820,1477,4095,2391,3077,3844,2983,1078,3692,4389,1949,2505,1301,2109,2508]),(68740,[3396,4163,1398,2268,3206,2025,2360,3276,1421,3462,1421,1605,2300,3224,2788,1863,2592,4385,2751,2214,1511,4126,3006,3318,2038,2623]),(71365,[1780,1822,3041,3887,691,3219,2710,4113,4028,2543,1435,2013,3191,2655,2168,2375,3070,4607,3569,3254,3157,1876,2138,2460,2284,3279])]
private def n5_6 : LNR := [(73792,[3093,2838,3299,2382,2474,2358,2846,3222,1861,2953,3210,3090,3136,2822,3262,2958,3104,2609,2443,2756,2713,3099,2330,3029,3262,2643]),(63657,[2830,2920,3315,770,2450,2203,3008,1561,3633,2250,3462,3387,2842,3546,1851,2278,2163,3532,2881,1828,1378,1491,1864,2132,2622,1460]),(69988,[2844,2139,3101,1641,2861,3975,1764,2492,2969,3481,2433,2697,1927,2122,3584,4279,1018,3043,2024,1124,3413,2939,3200,2381,2747,3790]),(70817,[2104,1422,2488,1808,3086,2823,2504,4129,3844,2325,4041,2532,2557,2132,925,2121,2040,2386,1336,4417,2701,3875,3715,3949,2693,2864]),(68405,[394,3708,3747,2619,3590,1950,3402,2752,2917,2121,2429,2019,2078,2404,4735,1929,3226,2194,2173,3110,2852,1974,3222,2375,1843,2642]),(73145,[1844,3130,3974,3114,2267,2674,2406,623,2052,3138,1682,3844,2147,2808,1309,3503,2830,2317,4291,4017,2592,3835,3782,2747,3390,2829]),(66842,[4177,3605,2493,4580,1778,1582,3762,3400,2867,2005,2470,3003,1370,1977,1961,3000,1671,1248,2193,1766,1775,2189,3164,2032,3427,3347]),(67790,[3124,4250,1052,2070,3319,1964,2272,3562,1478,3823,821,1838,2774,2797,2684,2044,2243,4412,2726,2727,1688,3046,3229,3428,1854,2565])]
private def n5_7 : LNR := [(74130,[3402,2822,3058,2212,2129,2458,2875,3071,2519,3147,3268,3042,2944,2602,3338,2768,3225,2433,2448,3085,3099,2813,2642,3254,2931,2545]),(63320,[2854,2967,3651,1161,1891,2297,3063,1460,3555,1698,3495,3044,3259,3400,2186,2806,1906,3198,2833,1934,1417,1913,2245,2089,1793,1205]),(62925,[2849,1162,2941,2930,3354,889,2323,2585,1888,2712,1372,2753,3781,2446,3053,1805,976,1066,3684,2579,3773,3439,1766,2594,1907,2298]),(71995,[2578,3243,3425,2379,3691,3503,2246,4378,2769,1856,4065,2001,2951,2422,664,2320,2052,2308,2230,4103,2601,3456,3197,2646,2024,2887]),(67838,[944,2975,3873,2693,3685,2746,3228,1528,3109,2574,2874,950,1858,2431,4680,1440,3754,1984,2223,3508,2042,2119,2284,2319,2857,3160]),(74265,[2916,1784,2222,3547,3542,3554,1215,3825,3331,3190,2624,4091,2776,3531,3629,3236,3834,1862,3869,2736,890,2634,3106,1686,2540,2095]),(68155,[3961,4049,2573,4044,2318,1975,4091,3220,2855,1933,1812,3489,1398,2102,2023,3323,1885,1683,1846,2130,1951,1976,2255,2540,3245,3478])]
private def n5_8 : LNR := [(74474,[3168,2945,2817,2523,2190,2425,2680,3040,2226,3151,3488,3138,3466,2418,3391,2786,2911,2795,2699,2910,3110,2921,2800,3044,3045,2387]),(69998,[2624,2763,1678,2076,3685,2611,2334,2775,2446,1507,1950,2711,2372,3161,2211,3871,3941,2953,2581,3776,4779,1749,3196,1076,3765,1407]),(69046,[3194,1529,3172,3217,4116,1281,2224,2677,2486,2209,1746,2669,4209,3167,2901,1921,1651,2394,3718,2277,3671,3208,1198,2501,2219,3491]),(69678,[1428,3487,3102,2631,2595,3503,1999,4259,3145,2066,3898,1913,3520,3308,1006,2234,1350,1649,1515,3662,2879,3772,3077,2381,2470,2829]),(69367,[2547,2411,2456,3378,2874,4146,3123,2160,3198,2552,1920,2611,4006,2027,2225,1768,4498,2255,1228,649,3088,2408,3266,3833,2414,2326]),(75705,[3453,2079,2413,4210,3916,4050,2110,3357,3027,2951,3127,3875,2451,3571,3592,2998,2799,2123,3979,3058,740,2114,3392,2324,2184,1812])]
private def n5_9 : LNR := [(73933,[2987,3383,2244,2913,2402,3152,3330,2957,2730,2333,3269,2803,2811,3098,3336,2611,2081,2728,2954,2817,3221,2823,2368,3218,2884,2480]),(61354,[2602,3062,3359,733,1970,1816,1707,2297,3517,2268,3699,2795,2187,3290,1989,2178,2503,3086,3484,1584,1352,1559,1438,2787,2980,1112]),(73936,[3636,1470,3235,1823,3244,3532,2661,1980,3490,3899,3161,896,1966,2501,3407,4551,1639,3142,2637,1573,3404,3689,2936,2491,2810,4163]),(74664,[1402,3109,2799,2737,2183,2653,2313,739,2253,2781,2090,4017,3215,3987,2183,2863,2984,2439,3654,3065,2751,3625,3211,3086,3929,4596]),(63889,[2895,1739,1691,2631,2543,2722,1966,2195,632,569,2933,2734,1887,3650,2504,3832,3707,3351,1230,3157,4104,1551,3064,1700,2637,2265])]
private def n5_10 : LNR := [(76139,[3454,3047,3177,2637,2151,2773,2881,3146,2788,2750,3095,3017,3011,2927,3432,2453,3187,2626,2781,2731,3273,3265,2883,2972,3224,2458]),(65054,[2413,3154,2989,1319,1891,1706,3316,1818,3487,1542,3990,2758,2786,4315,1998,2984,2234,3544,3118,1319,1159,2647,2001,3142,2004,1420]),(68231,[46,2610,3158,3001,3178,1919,4132,2862,2079,2233,3298,2136,2034,2298,4831,1784,2615,2813,2335,2795,2154,2361,3510,2546,2930,2573]),(73252,[1801,3833,2743,3081,2172,2888,1765,839,2147,2746,2425,3734,1944,3118,1906,2630,3047,2213,4690,3671,3043,2678,3578,4063,2668,3829])]
private def n5_11 : LNR := [(72683,[2979,2720,2749,2562,2061,2820,2941,3224,2093,2372,3206,2424,3032,2474,3024,2598,2903,2969,3256,2749,2611,2214,3518,2863,3374,2947]),(67200,[2062,2838,2341,1929,3513,3373,1028,4195,3182,1779,4153,2639,2820,1175,1000,1942,1775,2133,1538,4262,2576,3341,2954,3155,2017,3480]),(68565,[744,3504,3270,2505,3708,1729,2767,2330,2996,3037,2714,2055,2167,2140,5101,2516,2859,1704,2265,3900,2612,1119,2264,3476,2757,2326])]
private def n5_12 : LNR := [(76855,[3231,3123,2645,3119,2925,2812,3076,2591,3122,3110,3699,2905,2592,2798,3114,2860,2732,2879,2903,2969,3341,3134,2555,3375,2863,2382]),(62012,[2694,2868,2915,999,1264,600,2221,1784,4038,1960,3837,2407,2452,3943,1812,2772,3234,2641,3132,1643,1822,2728,1999,2563,2051,1633])]
private def n5_13 : LNR := [(71699,[3609,2585,2520,2461,2062,2810,2794,2807,2663,3450,3059,2553,2825,2112,2853,2302,3427,2258,2616,2873,3093,2545,3104,2814,2968,2536])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2697 189119034 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2697 189119034 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2697 189119034 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,1,2,4,5,6,7,8,9,10,11,13,15,16]
private def cSh6 : LNN := [[11,0,1,0,2,3,4,5,6,7,8,10,7,11],[0,11,0,1,6,2,3,4,5,11,7,9,8,7],[1,0,11,1,5,6,2,3,4,10,11,8,9,8],[0,1,1,11,3,4,5,6,2,8,9,11,11,10],[2,6,5,3,11,0,1,1,0,2,3,5,7,8],[3,2,6,4,0,11,0,1,1,6,2,4,11,7],[4,3,2,5,1,0,11,0,1,5,6,3,10,11],[5,4,3,6,1,1,0,11,0,4,5,2,9,10],[6,5,4,2,0,1,1,0,11,3,4,6,8,9],[7,11,10,8,2,6,5,4,3,11,0,1,2,3],[8,7,11,9,3,2,6,5,4,0,11,1,6,2],[10,9,8,11,5,4,3,2,6,1,1,11,4,5],[7,8,9,11,7,11,10,9,8,2,6,4,11,0],[11,7,8,10,8,7,11,10,9,3,2,5,0,11]]
private def cU6 : LU1 := [[(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(5,9,13,20000),(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(8,10,12,20000),(8,10,12,20000),(5,9,13,20000),(5,9,13,20000),(8,10,12,20000),(8,10,12,20000),(2,9,11,20000),(2,9,11,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(6,11,12,20000)],[(3,10,11,20000),(3,10,11,20000),(6,9,13,20000),(6,9,13,20000),(7,11,12,20000),(7,11,12,20000),(8,11,13,20000),(8,11,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(3,10,11,20000),(3,10,11,20000),(7,11,12,20000),(8,11,13,20000),(8,11,13,20000),(7,11,12,20000),(6,9,13,20000),(6,9,13,20000)],[(6,9,12,20000),(6,9,12,20000),(7,9,13,20000),(7,9,13,20000),(8,11,12,20000),(8,11,12,20000),(4,11,13,20000),(4,11,13,20000),(5,10,12,20000),(5,10,12,20000),(8,11,12,20000),(4,11,13,20000),(3,9,13,20000),(3,9,13,20000),(4,11,13,20000),(8,11,12,20000),(7,12,12,20000),(3,10,12,20000),(3,10,12,20000),(7,12,12,20000),(6,9,12,20000),(7,9,13,20000),(3,9,13,20000),(3,9,13,20000),(6,9,12,20000),(7,9,13,20000),(5,10,12,20000),(3,10,12,20000),(3,10,12,20000),(5,10,12,20000)],[(8,10,13,20000),(8,10,13,20000),(4,9,13,20000),(4,9,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(7,10,12,20000),(7,10,12,20000),(4,9,13,20000),(4,9,13,20000),(8,10,13,20000),(7,10,12,20000),(8,10,13,20000),(7,10,12,20000),(7,13,13,20000),(7,13,13,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000)],[],[],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[]]
private def n6_0 : LNR := [(28015,[1215,1297,1431,1203,1490,1170,990,1157,1459,1326,872,1304,1282,877,1401,1282,1572,1640,1173,1091,1617,1166]),(27123,[1386,757,2004,1331,1464,973,1914,1844,679,1117,1034,844,1057,1802,944,762,1503,781,1374,991,1809,753]),(28680,[780,1350,324,1347,1071,1724,1823,1809,1880,803,1634,1002,1742,846,1341,1422,1874,884,1292,1409,1528,795]),(27385,[1543,1142,1817,1389,1356,1053,1809,1853,411,1226,1039,959,875,1899,1060,930,1268,1061,1538,867,1930,360]),(29235,[1729,724,421,1011,1197,790,1875,1764,1293,1902,684,1730,1742,1721,1473,1218,1105,1907,1172,1119,937,1721]),(29966,[1761,1540,1596,910,1513,1982,1443,1156,1524,1366,2207,1437,1135,1433,568,479,1709,2050,896,1110,859,1292]),(29943,[2099,1415,1892,1317,610,1636,1451,993,2043,1106,1186,1507,1180,1612,1647,2273,1044,825,1032,559,1232,1284]),(27286,[1555,1585,1225,1061,1318,657,1684,209,1372,423,1232,1639,1348,1152,1569,650,1091,1061,2314,1521,1134,1486]),(27983,[1966,601,1383,1389,1327,1678,544,1405,933,1849,1344,1249,1560,680,1779,1140,1616,587,1602,1879,493,979]),(29921,[669,1886,1654,1090,1083,1549,1034,2349,1733,1356,756,1511,459,1440,1092,1308,1210,1390,2132,1627,794,1799]),(27535,[537,2041,1294,1891,1192,806,1118,978,1210,2262,1676,1581,1541,1249,1487,798,1118,481,823,770,1220,1462]),(30487,[631,590,1141,938,1330,1807,1139,384,1182,2006,1755,1356,1112,1943,1203,1919,1582,1299,1845,1784,2031,1510]),(30805,[870,1555,1479,1477,1386,1732,464,2565,1628,848,1115,1996,783,1450,1213,1230,788,1180,1869,1518,1552,2107]),(28367,[1176,1092,1258,1606,2109,1239,2093,1287,678,1088,1677,1122,637,588,1768,2102,502,1772,1014,1223,927,1409])]
private def n6_1 : LNR := [(28455,[1303,1215,1442,1368,1387,1163,883,1203,1395,1228,970,1427,1330,977,1474,1250,1582,1647,1137,1106,1719,1249]),(27448,[1384,781,2026,1366,1473,939,1979,1796,639,1158,1017,1176,967,1782,917,826,1570,706,1430,1120,1794,602]),(28078,[846,1418,276,1299,903,1570,1702,1759,1947,995,1774,643,1526,778,1433,1403,1704,1084,1255,1400,1721,642]),(28553,[2058,937,1504,1445,1361,1570,553,1482,956,1912,1465,1032,1694,746,1749,1231,1336,852,1696,1808,455,711]),(29542,[1746,703,514,1211,959,887,1762,1898,1290,1791,734,1466,1848,1734,1444,1130,917,2023,1278,1224,1062,1921]),(30072,[1723,1561,1393,991,1627,2349,1427,1223,1438,1365,2098,1623,1208,1318,590,498,1435,2102,1061,847,976,1219]),(30454,[2224,1596,1785,1432,558,1762,1550,910,1965,1196,1128,1304,1044,1815,1744,2183,970,993,1080,641,1297,1277]),(27237,[1651,1738,1165,1094,1360,663,1467,314,1386,347,1282,1504,1565,1220,1498,562,987,1114,2309,1431,1133,1447]),(26522,[809,788,1344,1871,1521,1367,1831,1217,643,831,1569,735,555,604,1803,1619,711,1897,1047,1265,840,1655]),(30050,[664,1871,1650,1163,1332,1301,797,2324,1997,1355,1065,1590,311,1525,1157,1366,1236,1282,2027,1474,965,1598]),(22910,[889,1305,904,1359,1336,1231,775,687,1326,848,411,1247,1155,1840,558,1334,1089,1079,353,1901,586,697]),(28425,[1263,2104,804,1428,1737,786,1536,973,1036,2425,1572,1714,940,828,1313,1126,1271,368,658,1136,1609,1798]),(29879,[901,1849,1518,448,1584,1534,516,2427,1399,1029,1202,1235,750,1817,1901,1200,1251,1078,1643,1576,1141,1880])]
private def n6_2 : LNR := [(28262,[1166,1340,1449,1091,1574,1261,1020,1148,1349,1287,906,1415,1387,1009,1533,1349,1619,1547,1191,934,1523,1164]),(28693,[717,1312,543,1461,981,1450,1774,1770,2136,841,1663,980,1819,845,1227,1413,1718,1141,1370,1495,1498,539]),(26983,[1550,1700,1243,955,1196,792,1651,287,1311,511,1181,1309,1481,1005,1380,628,963,1186,2309,1565,1221,1559]),(28907,[2007,715,1613,1511,1263,1660,614,1440,1007,1848,1450,1286,1605,629,1843,1115,1392,813,1602,2009,663,822]),(29903,[1730,759,639,1026,1298,705,1924,1809,1628,2089,683,1551,1789,1600,1338,1305,773,2068,1316,1263,1005,1605]),(29333,[1664,1418,1557,1106,1264,2114,1421,1096,1555,1408,2059,1442,947,1251,516,348,1639,2104,788,1139,1065,1432]),(30175,[2019,1483,1940,1454,454,1658,1596,985,2026,1119,1207,1411,1146,1638,1651,2223,982,836,1061,680,1260,1346]),(30714,[589,574,1193,1163,1221,1948,1169,413,1010,1758,1619,1494,1327,2039,1292,1825,1364,1423,1884,1869,2054,1486]),(25752,[589,785,1412,1798,1630,1094,1736,1266,766,895,1663,1079,624,662,1586,1806,676,1781,993,970,449,1492]),(27597,[635,2170,1127,1917,1051,1040,1230,1061,938,2380,1577,1547,1498,1302,1421,766,991,572,877,654,1287,1556]),(23814,[1252,1477,559,930,1373,1237,443,1043,905,587,775,675,1185,2376,1328,1175,1162,1189,178,1869,960,1136]),(29636,[1051,2428,1280,1985,1739,980,1227,1094,1304,2230,1661,776,1868,1161,1220,976,392,931,1110,989,1844,1390])]
private def n6_3 : LNR := [(28925,[1264,1314,1320,1261,1731,1368,992,1246,1288,1207,950,1476,1448,1055,1496,1358,1668,1385,1199,946,1608,1345]),(30011,[1765,1351,1545,1128,1536,2184,1538,1229,1535,1264,2105,1648,1093,1206,464,500,1580,1891,862,1162,1007,1418]),(29864,[2098,1299,1787,1471,476,1775,1543,1022,2040,1219,1072,1335,976,1512,1609,2073,1031,766,931,819,1490,1520]),(27616,[1700,1680,1086,1171,1304,879,1675,289,1333,376,1135,1460,1545,1119,1412,549,1010,1010,2292,1572,1333,1686]),(28448,[1893,791,1495,1611,1211,1622,720,1334,1038,1950,1234,1224,1447,717,1860,1081,1501,858,1658,1987,514,702]),(29483,[1761,590,566,1213,1087,616,1799,1861,1531,1873,732,1632,1735,1525,1342,1143,1045,2012,1133,1279,1137,1871]),(29050,[701,2356,1337,1759,1499,1039,1611,989,1190,2582,1529,1234,1546,1213,1257,982,947,728,944,911,1266,1430]),(23185,[1167,1362,662,1243,1597,1140,597,724,1437,757,591,1041,1009,1992,762,1389,1016,1074,406,1788,677,754]),(24386,[630,661,1333,1381,1328,1004,1461,1099,705,802,1776,1053,626,656,1814,1715,835,1872,968,753,525,1389]),(27096,[360,906,2332,1163,1652,1014,2010,1253,907,746,1520,859,1233,621,1711,1811,1040,1477,718,1447,489,1827]),(31096,[565,586,1334,1298,1082,1902,801,753,890,1465,1935,1877,1870,2196,1173,1663,871,1585,1780,1788,2177,1505])]
private def n6_4 : LNR := [(29251,[1349,1481,1379,1411,1579,1265,1031,1218,1190,1211,933,1262,1460,1056,1247,1512,1808,1551,1304,1066,1533,1405]),(24916,[1420,860,1724,1077,1037,918,1590,1791,496,1255,1118,914,922,1497,609,957,1251,788,1540,711,1827,614]),(28861,[873,1698,489,1016,782,1471,1943,1796,1588,913,1751,1224,1656,658,1430,1676,1682,1077,1181,1677,1644,636]),(29263,[719,1660,589,1112,755,1524,1889,1878,1554,826,1721,1217,1799,947,1538,1518,1775,1211,1153,1682,1572,624]),(25306,[1333,774,1690,1036,1205,1062,1635,1815,509,1117,1134,980,1074,1593,605,985,1258,647,1567,683,1840,764]),(30351,[1739,712,700,1193,1301,521,1775,1886,1484,1788,1004,1691,1989,1688,1161,1378,1020,1872,1241,1372,1003,1833]),(29478,[1812,1488,1475,848,1486,2136,1528,1107,1335,1388,1870,1868,942,1133,652,487,1519,1841,684,1365,1230,1284]),(26691,[1409,1674,1363,714,1352,963,1587,353,1446,655,1109,931,1658,1039,1434,515,761,1238,2154,1440,1256,1640]),(30456,[843,1973,1546,930,1461,1203,629,2386,2018,1377,1094,1660,341,1611,1121,1475,961,1418,2165,1565,1193,1486]),(28964,[694,2140,994,2456,1156,1106,1490,1012,1127,2340,1706,1025,1393,1419,1251,780,1366,544,982,855,1167,1961])]
private def n6_5 : LNR := [(29257,[1377,1470,1413,1394,1490,1214,1081,1187,1083,1247,934,1239,1388,1060,1351,1521,1813,1630,1255,1152,1561,1397]),(25403,[1401,780,1817,917,1248,968,1662,1731,497,1244,1081,971,1154,1576,667,970,1215,742,1484,820,1867,591]),(29108,[846,1759,607,1021,792,1523,2046,1768,1533,989,1595,1192,1728,807,1448,1573,1751,1190,1106,1772,1537,525]),(28715,[823,1703,576,1167,624,1412,1808,1855,1579,860,1752,1293,1817,771,1483,1470,1626,1219,1109,1649,1607,512]),(28728,[2022,886,1306,1217,1623,1614,663,1439,1032,1775,1625,1013,1584,737,1633,1438,1368,548,1679,1878,531,1117]),(29475,[1620,587,755,1105,1025,592,1732,1874,1590,1944,852,1533,1810,1666,1437,1073,1185,1967,1081,1214,1035,1798]),(29502,[1777,1193,2184,1283,411,1547,1393,1139,1929,978,1257,1275,1429,1517,1629,1965,1076,735,667,891,1419,1808]),(24636,[748,726,1280,1257,1688,849,1542,1036,951,843,1928,1127,630,431,1609,1942,558,1856,1027,776,629,1203]),(29379,[640,1916,1523,879,1236,1562,800,2323,1696,1308,738,1808,367,1317,1143,1455,1217,1185,2191,1455,864,1756])]
private def n6_6 : LNR := [(28996,[1296,1525,1486,1329,1367,1254,1046,1191,1161,1306,943,1018,1582,1033,1190,1523,1641,1677,1301,1180,1517,1430]),(24734,[1227,752,1766,958,1112,1115,1612,1829,408,1132,1058,994,1244,1491,504,939,1246,549,1472,693,1707,926]),(29677,[800,1704,683,1139,766,1564,2028,1861,1471,921,1617,1411,1719,812,1521,1592,1717,1212,1128,1837,1605,569]),(27940,[1595,1815,1254,631,1440,904,1354,582,1116,397,1318,1177,1550,1564,2028,546,875,1165,1859,1619,1458,1693]),(28685,[2051,799,1239,1531,1151,1767,708,1437,1126,1907,1476,728,1352,801,1739,1179,1463,877,1827,1892,619,1016]),(30609,[1646,1308,1408,1380,1753,2490,1277,1480,1397,1071,1865,1842,1343,1271,723,494,1028,1943,884,1126,1396,1484]),(30797,[467,457,1132,1019,1397,1783,1145,452,1253,1727,1827,1521,1268,2277,1273,1992,1650,1405,1765,1646,1917,1424]),(25880,[1099,1033,1142,1870,1397,787,1258,1314,352,491,2126,1154,496,883,1523,1949,735,1879,1089,919,823,1561])]
private def n6_7 : LNR := [(29189,[1341,1462,1298,1313,1647,1418,1039,1246,1227,1213,949,1276,1672,1032,1192,1534,1637,1498,1401,968,1404,1422]),(25032,[1338,881,1742,853,1183,1229,1704,1836,364,1242,949,882,1164,1524,696,878,1131,786,1496,672,1733,749]),(29648,[2148,1481,1919,1377,531,1638,1303,1024,1820,1156,1199,1437,1242,1404,1476,2157,611,899,860,909,1587,1470]),(27637,[1338,1497,1495,798,1229,907,1779,303,1391,513,1226,1028,1589,1197,1612,559,1237,1039,2041,1737,1118,2004]),(29671,[1899,758,448,1165,1238,589,1828,1737,1416,1991,874,1577,1415,1515,1295,1342,1232,1775,1034,1423,1053,2067]),(22435,[1132,1414,561,1260,1537,1207,392,811,1327,693,573,949,1128,1997,731,1239,877,1133,128,1798,881,667]),(30695,[423,269,1042,1232,1376,1763,1040,452,1107,1847,1843,1823,1249,2143,1261,2031,1493,1316,1933,1612,2046,1394])]
private def n6_8 : LNR := [(29305,[1288,1449,1372,1429,1455,1299,1066,1215,1167,1222,1047,1185,1558,1121,1227,1541,1849,1607,1396,960,1424,1428]),(30226,[1890,1574,1652,888,1448,1849,1341,1250,1235,1286,2115,1883,1048,1252,546,663,1556,1903,650,1510,1263,1424]),(30614,[1877,1231,1926,1712,514,1988,1362,1135,1766,899,1096,1607,1534,1712,1670,1935,724,893,1004,873,1579,1577]),(29651,[1997,1015,1442,1388,1403,1532,522,1607,936,1705,1726,828,1664,1358,2030,1167,1485,910,1652,1827,537,920]),(27055,[521,2098,1232,1373,1325,847,1113,958,1130,2382,1649,1756,1560,1370,1509,784,1180,468,779,457,1116,1448]),(22823,[1105,1417,500,1370,1463,1281,579,739,1392,815,353,837,1107,1980,525,1472,1112,1062,345,1833,693,843])]
private def n6_9 : LNR := [(29274,[1400,1510,1254,1575,1454,1055,919,1229,1220,1144,1243,1211,1368,1178,1212,1566,1808,1499,1400,1052,1485,1492]),(25505,[1460,793,1718,875,1453,939,1455,1962,359,1250,1053,1041,1121,1466,716,1030,1103,721,1428,766,2074,722]),(29186,[849,1630,463,1166,902,1469,1810,1958,1571,738,1657,1249,1745,798,1614,1522,1669,1067,953,1815,1806,735]),(30902,[1677,601,1096,1491,1401,255,1598,1783,2124,1853,1356,1100,2064,1843,1148,1210,871,2119,1271,1487,1192,1362]),(28949,[1607,1152,1491,1081,1669,2183,1359,1131,2047,1239,2299,1555,950,1110,391,319,1690,1887,966,636,991,1196])]
private def n6_10 : LNR := [(28810,[1437,1646,1374,1337,1211,1140,1044,1110,1061,1378,983,1200,1337,1019,1193,1610,1627,1684,1318,1203,1498,1400]),(28161,[931,1633,371,1182,706,1530,1539,1902,1677,835,1895,765,1810,716,1170,1561,1191,1264,1248,1599,1861,775]),(28864,[2020,840,1577,1460,1473,1592,582,1455,963,1813,1389,1346,1932,694,1802,1272,1434,801,1795,1774,341,509]),(30602,[1727,519,1140,1106,1528,33,1591,1961,2005,1669,1142,1703,2023,1487,987,1371,1373,1623,918,1604,1254,1838])]
private def n6_11 : LNR := [(29705,[1305,1607,1430,1413,1508,1161,1069,1320,1055,1148,1127,1312,1654,1255,1129,1682,1652,1590,1415,1092,1363,1418]),(30864,[2316,1543,1855,1641,630,1685,1632,920,2154,1135,984,1544,1087,1693,1807,2311,857,913,1043,674,1422,1018]),(28215,[1685,1572,1175,1241,1515,442,1751,198,1599,237,1361,1747,1270,1118,1657,463,1498,885,2299,1643,1349,1510])]
private def n6_12 : LNR := [(28273,[1280,1267,1409,1824,981,1205,1166,1155,1316,1304,1287,1118,934,1222,1281,1010,1757,1538,1295,1300,1287,1337]),(24317,[1379,550,1385,1090,1283,1544,1739,1756,325,1123,525,910,1105,1024,949,744,1221,532,1365,727,1925,1116])]
private def n6_13 : LNR := [(28232,[1304,1255,1662,1344,1000,1153,1169,1139,1241,1585,1107,1216,1013,1180,1574,1047,1420,1664,1124,1564,1400,1071])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 1024 22 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 1048576 1291 36666982 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 1048576 1291 36666982 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 1048576 1291 36666982 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,2,3,4,5,6,7,8,9,10,11,13,15,16]
private def cSh7 : LNN := [[11,1,1,0,2,3,4,5,6,7,8,10,7,11],[1,11,0,1,5,6,2,3,4,10,11,8,9,8],[1,0,11,0,4,5,6,2,3,9,10,7,10,9],[0,1,0,11,3,4,5,6,2,8,9,11,11,10],[2,5,4,3,11,0,1,1,0,2,3,5,7,8],[3,6,5,4,0,11,0,1,1,6,2,4,11,7],[4,2,6,5,1,0,11,0,1,5,6,3,10,11],[5,3,2,6,1,1,0,11,0,4,5,2,9,10],[6,4,3,2,0,1,1,0,11,3,4,6,8,9],[7,10,9,8,2,6,5,4,3,11,0,1,2,3],[8,11,10,9,3,2,6,5,4,0,11,1,6,2],[10,8,7,11,5,4,3,2,6,1,1,11,4,5],[7,9,10,11,7,11,10,9,8,2,6,4,11,0],[11,8,9,10,8,7,11,10,9,3,2,5,0,11]]
private def cU7 : LU1 := [[(2,9,11,20000),(2,9,11,20000),(4,9,12,20000),(4,9,12,20000),(5,9,13,20000),(5,9,13,20000),(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(8,10,12,20000),(8,10,12,20000),(2,9,11,20000),(2,9,11,20000),(4,9,12,20000),(5,9,13,20000),(2,11,12,20000),(5,12,13,20000),(5,12,13,20000),(2,11,12,20000),(4,9,12,20000),(5,9,13,20000),(8,10,12,20000),(1,10,13,20000),(1,10,13,20000),(8,10,12,20000),(6,11,12,20000),(7,11,13,20000),(2,11,12,20000),(2,11,12,20000),(7,11,13,20000),(6,11,12,20000),(5,12,13,20000),(1,10,13,20000),(5,12,13,20000),(1,10,13,20000)],[(3,10,11,20000),(3,10,11,20000),(6,10,13,20000),(6,10,13,20000),(7,9,13,20000),(7,9,13,20000),(8,11,12,20000),(8,11,12,20000),(4,11,13,20000),(4,11,13,20000),(5,10,12,20000),(5,10,12,20000),(8,11,12,20000),(4,11,13,20000),(8,12,13,20000),(3,9,13,20000),(3,9,13,20000),(8,12,13,20000),(4,11,13,20000),(8,11,12,20000),(8,12,13,20000),(3,10,12,20000),(3,10,12,20000),(8,12,13,20000),(7,9,13,20000),(3,9,13,20000),(3,9,13,20000),(7,9,13,20000),(3,10,11,20000),(3,10,11,20000),(6,10,13,20000),(5,10,12,20000),(3,10,12,20000),(3,10,12,20000),(6,10,13,20000),(5,10,12,20000)],[(8,9,13,20000),(8,9,13,20000),(4,11,12,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(6,10,12,20000),(6,10,12,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(4,11,12,20000),(8,9,13,20000),(8,9,13,20000),(6,10,12,20000),(6,10,12,20000)],[(4,9,13,20000),(4,9,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(7,10,12,20000),(7,10,12,20000),(4,9,13,20000),(4,9,13,20000),(7,10,12,20000),(7,10,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000)],[(5,12,13,20000),(5,12,13,20000),(5,12,13,20000),(5,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(51963,[1823,2286,2149,1914,2385,2059,2567,1579,2002,2244,2210,2285,2020,1593,1444,1938,1762,1876,1644,2178,2131,1740,2115,1880,2228,1911]),(49187,[2452,1549,1533,2581,2258,2493,1496,2918,1334,2260,3212,1391,2170,2457,1655,1457,639,1912,2167,2498,1543,1288,1036,2102,1470,1316]),(48664,[2107,1334,1209,2318,2258,2166,1704,2604,1423,2205,3698,1066,1992,1855,2126,1518,1033,2073,2346,2326,1647,921,1238,2350,1527,1620]),(50213,[523,2097,1487,2203,1449,2884,1109,2174,2286,1971,1305,2903,2318,2141,2415,1449,1876,1015,2610,2372,2533,1798,2621,1957,1634,1083]),(45960,[1733,1331,2392,1370,2180,2539,2516,1529,1267,1107,1522,2406,1942,1426,1199,1588,2459,2870,2832,1458,806,2134,1574,1857,596,1327]),(47522,[1957,2169,1350,2920,1273,837,1258,2518,1228,2573,1233,2118,1187,738,1737,1828,2299,3356,1373,2492,1700,1769,2416,1527,2049,1617]),(50166,[2738,1074,1558,2374,2179,2774,1925,1311,1812,1785,1469,1686,1323,2027,2238,1767,3228,1320,790,2298,2558,1677,1623,2711,1159,2762]),(52445,[2174,2029,578,2113,1165,1922,2531,2857,2557,878,2558,2285,1656,2634,967,2002,2377,2022,2418,1304,2256,2525,2167,1301,2424,2745]),(47537,[1142,1323,2371,2064,1779,1921,1636,1907,1519,1301,2104,998,2327,1936,1786,2785,2080,1989,577,846,1624,2437,2274,2823,3037,951]),(45135,[2045,1613,1813,1091,744,1742,1541,788,2641,2219,1444,2146,1093,2358,1591,3566,703,1771,1815,2454,1173,1264,1535,2232,1766,1987]),(44694,[1869,1812,1922,2003,1403,505,1463,1263,1285,2606,2335,1549,3085,1486,1398,2098,2075,511,2317,851,2565,1801,1886,1132,1046,2428]),(51190,[1286,3268,3000,2356,1689,1888,1984,2441,3050,2012,2241,1379,1621,2065,3106,1547,1405,2452,1042,1302,1707,2371,1514,1283,696,2485]),(41853,[1760,1360,1758,335,758,2238,1671,1338,2407,2891,1323,1601,791,2023,1498,2553,954,1545,1427,1736,849,853,1983,1657,2152,2392]),(45429,[2297,1903,1212,2182,2810,1763,1878,1268,2548,534,895,1306,2391,886,2493,1689,1371,1688,2378,1962,1591,1716,901,1044,2915,1808])]
private def n7_1 : LNR := [(49645,[1685,2365,1957,1666,2378,1863,2338,2046,1987,2074,2039,2349,1908,1633,1390,1805,1600,1754,1361,1866,2274,1592,2179,1681,1996,1859]),(50884,[471,2208,1783,1878,1041,3196,1024,1686,2234,2021,1843,2665,2417,1578,2534,1486,2097,1084,2694,2748,2438,1968,2170,2219,2093,1308]),(45650,[2012,1380,1056,2603,2187,1640,1533,2854,1419,1855,3002,1103,1820,1855,1522,1138,457,1750,2067,2271,1612,1407,1383,2979,1256,1489]),(54086,[2362,2099,615,1855,1095,2359,2058,2958,2478,1169,2487,2193,1992,2597,1164,2035,2425,2346,2598,1300,2174,2601,2200,1427,2486,3013]),(48736,[1021,1331,1989,1972,1899,1997,1799,1860,1450,1532,2188,1200,2759,2122,2324,2690,2101,2126,533,778,1388,2203,2289,2711,3207,1267]),(46187,[1482,973,2130,1080,2378,2654,2346,1475,1252,1560,1808,2662,2032,1492,1302,1425,2213,3067,2431,1392,1134,2692,1356,1566,760,1525]),(49299,[2060,1842,1321,2661,1507,895,1008,2062,1476,2757,1507,2237,991,1146,2022,1987,2462,3524,1712,2457,1847,1759,2800,1603,2241,1415]),(49941,[2755,1151,1897,2350,1757,2799,2435,1375,1093,1682,1593,1802,1658,1845,2372,1868,2874,1361,417,2499,2528,1567,1604,2354,1213,3092]),(52155,[1313,3408,3028,2818,1967,1908,2248,2320,2757,1948,1899,912,1190,2192,2876,2144,1817,2274,1750,1551,1549,2473,1470,1385,807,2151]),(45613,[2130,1336,1658,2317,3071,1685,1397,703,2774,796,1047,1449,1763,1274,2367,1093,864,1911,2439,1783,2045,1737,1571,1016,3049,2338]),(45054,[1939,2064,1603,2043,1701,722,1259,1310,1335,3300,1397,1168,2715,1947,1193,1582,2370,599,2564,468,2628,2174,1768,1731,1328,2146]),(53058,[1943,1846,3261,1776,2142,451,2152,2176,1482,1830,1967,3141,1406,3027,2490,1327,2393,1222,2449,2137,1133,1880,1671,2624,2869,2263]),(47719,[2793,1655,2672,2144,1346,1112,1371,1331,1699,2477,2432,1326,3248,1522,1425,2243,2482,957,2386,823,2679,1783,2067,883,1156,1707])]
private def n7_2 : LNR := [(51426,[1756,2267,2053,1969,2231,1954,2567,1478,1930,2194,2027,2138,1961,1768,1477,1816,1716,2159,1532,1992,2403,1609,1978,2197,2275,1979]),(49961,[386,2046,1667,2310,1026,2974,1452,1752,1959,2010,1858,2890,2341,2064,2729,1337,1912,1010,2425,2506,2356,1691,2440,1618,1883,1319]),(48588,[2753,1005,1609,2046,2098,2632,1831,1335,1990,1316,1947,1646,1032,1490,2362,2077,3352,980,787,2202,2522,1576,2079,2458,990,2473]),(52875,[2622,2255,979,2282,661,2445,2509,2549,1836,763,2451,2287,1168,2715,1080,2252,2208,2230,2558,1271,2154,2592,2084,1487,2702,2735]),(48507,[1125,1389,2465,2170,1902,2020,1493,2384,1311,1179,1763,1141,2563,1910,1892,2852,1973,1788,674,1002,1203,2503,2458,2836,3013,1498]),(46196,[1383,830,2199,1418,2399,2942,2641,1921,1439,1772,1254,2452,1874,1604,1297,1585,2475,3051,2468,888,1277,2125,1177,1536,829,1360]),(49138,[2010,1548,1506,3083,1740,738,1172,2492,1656,2724,1382,2373,1104,1036,1682,2054,2262,3131,1309,2651,1714,2411,2672,1098,2056,1534]),(50036,[1756,1354,2876,1088,1960,0,2097,2514,2272,2006,2449,2895,1393,2297,2390,1061,2480,972,2033,2106,1789,2292,1104,2320,2531,2001]),(51917,[1333,3531,2166,1886,1954,1869,2148,2058,2717,2379,1924,851,1587,2713,3482,1569,1952,2751,1459,1233,1765,2375,1542,1498,816,2359]),(43330,[1813,1397,1622,747,731,1794,1814,1072,2762,2457,1000,2001,1345,2460,1545,3483,599,1825,1739,2230,1059,983,1238,2001,1603,2010]),(55136,[2161,3043,3435,2266,1675,1942,1572,2334,3577,2126,2193,922,2282,2281,2438,1777,1796,2844,1703,1768,1859,2382,2028,1431,926,2375]),(50137,[1873,1601,2855,557,2246,541,1716,2835,1630,1778,1796,2330,987,2370,2489,1502,2605,1685,2539,2062,2742,1641,1284,2426,2532,1515])]
private def n7_3 : LNR := [(51860,[1687,2400,1979,1969,2335,1948,2550,1809,1959,2241,1852,2194,2062,1486,1626,2170,1695,1933,1656,2010,2249,1634,1802,2328,2193,2093]),(48403,[1873,1949,952,2504,1748,753,1139,2203,1557,2814,1548,1961,1264,911,1907,1977,2630,3100,1665,2693,1475,2017,2842,1306,2070,1545]),(50058,[2701,906,1620,1933,2071,2656,1935,1448,1762,1526,2070,1983,1374,1688,2676,1901,3381,1198,648,2380,2228,1476,1998,2351,1111,3037]),(53293,[2303,1998,717,2028,839,1895,2717,2604,2277,877,2571,2054,1842,2496,1064,2117,2162,2406,2551,1434,2462,2648,2283,1714,2427,2807]),(48375,[910,1306,2474,2090,1970,1989,1311,1991,1487,1176,1932,1026,2385,2359,1866,3048,2150,1947,802,1051,1459,2259,2549,2656,2901,1281]),(47301,[1418,855,2528,1507,2367,2777,2918,1649,1050,1605,1714,2406,2049,1459,1330,1720,2229,3010,2692,1323,1201,2161,1637,1138,876,1682]),(45933,[2479,1833,2182,2121,1372,1021,1389,1265,1357,3166,2095,1685,2805,1418,1448,2132,2074,949,2425,295,2612,1814,1589,1062,1375,1970]),(51166,[1599,1593,3123,1164,2097,568,1816,2621,2006,2178,1842,2317,979,2481,2166,1285,2730,1160,2583,2208,1693,2489,1026,2641,2710,2091]),(46708,[2458,1641,1465,2125,2865,1754,1522,746,2313,958,681,1471,1892,1432,2788,1011,650,1902,2402,1666,1746,2275,1746,1395,3126,2678]),(46534,[2621,1764,1801,1895,2982,2061,1418,804,2170,683,1530,1692,1456,1542,2520,1361,1042,2026,2321,1690,2887,1715,1246,693,3034,1580]),(47260,[1128,3157,2714,1831,1457,2003,2161,2181,2962,2237,1966,270,1116,1871,1887,947,1677,2027,1247,1724,1483,2568,1927,1389,1077,2253])]
private def n7_4 : LNR := [(52186,[2130,2575,1984,1684,2610,2136,2201,1775,1678,2183,1883,2345,1955,1754,1636,2140,1676,1719,1817,1968,1946,1803,2314,2071,2138,2065]),(50186,[1235,2094,1867,1873,796,2962,1798,2240,1904,1861,1064,2422,2503,1815,2782,1566,1544,1068,2462,2745,2597,2190,2476,1732,1705,885]),(49834,[2526,1287,1396,2363,2396,2242,1633,2750,1648,2481,3278,1121,1797,2157,2049,1502,796,1693,2488,2416,1256,1494,1514,2542,1615,1394]),(50160,[2483,1173,1274,2449,2472,2059,2142,2850,1749,2487,3249,1012,1909,2045,2079,1525,954,1596,2489,2269,1327,1496,1694,2599,1461,1318]),(49410,[896,2201,1706,1957,852,2792,1721,2100,1960,1858,1305,2709,2318,1732,2617,1323,1728,1033,2365,2508,2795,2062,2319,2221,1692,640]),(43406,[1431,1416,2366,605,1877,2580,2288,1400,1410,1407,1859,2049,1856,1606,960,809,2340,2710,2326,1483,635,1898,2044,1568,948,1535]),(49213,[2371,1896,1360,3049,1514,977,1726,1934,1638,2672,1506,2164,1388,1188,1776,1844,2555,3023,1305,2970,1253,1971,2507,1089,2262,1275]),(57511,[2474,1805,1577,2404,1186,2576,2259,2556,3087,1485,2438,2038,2295,2782,968,2335,2681,2430,3047,1622,2321,2068,2265,1493,2533,2786]),(43641,[1965,1461,1794,1123,697,1645,1924,1058,3100,2392,1307,2101,1040,2259,1180,3304,593,1836,1378,1924,1484,1103,1384,2314,1669,1606]),(44757,[2421,2172,1560,1887,1321,798,1545,1105,978,3037,1555,1298,2976,2102,1722,1682,2344,913,2436,248,2267,1717,1831,1492,1260,2090])]
private def n7_5 : LNR := [(51480,[2084,2511,1828,1505,2739,2145,1909,2081,1869,2202,1795,2257,1913,1689,1516,2134,1748,1700,1667,1913,2040,2128,2130,1945,2063,1969]),(51283,[1186,2091,1891,2064,966,2881,1935,2152,2203,1803,1227,2392,2639,1705,2714,1524,1853,956,2463,2920,2349,2348,2610,1837,1691,883]),(49274,[2624,1223,1452,2432,2467,2102,2009,2898,1443,2187,3035,1054,1719,2108,1949,1668,780,1574,2507,2304,1375,1461,1721,2564,1424,1194]),(49912,[2735,1149,1459,2590,2407,2170,1814,2861,1795,2558,2812,1070,1632,2132,1928,1560,812,1651,2533,1996,1440,1536,1781,2896,1376,1219]),(46804,[1248,1801,2034,2058,1866,1536,1726,1864,1771,802,2185,1224,2697,1683,1997,2704,2123,1779,713,884,1323,1890,2185,2712,2979,1020]),(46025,[1672,1295,2091,1092,2239,2216,2224,1371,1466,1275,1870,2892,2390,1700,1317,1049,2158,3319,2317,1296,1204,2135,1498,1855,704,1380]),(46711,[2489,1413,1555,1614,2154,2400,1450,1628,1731,936,1611,1595,1056,1894,2270,1753,3144,1566,880,2145,3216,926,1542,2424,1020,2299]),(46602,[2251,1500,1484,2666,2939,1760,1571,883,2520,1001,563,1334,2202,1521,2395,1119,983,1840,2517,1835,1774,1984,1280,1083,3092,2505]),(44811,[1916,1421,1743,795,645,1811,1531,875,2859,2734,1352,2131,1363,2130,1518,3558,647,1827,1636,2302,1235,1253,1124,2286,1955,2164])]
private def n7_6 : LNR := [(52150,[2024,2634,1910,1549,2617,2072,2170,1823,1823,2210,2054,2209,2008,1609,1585,2133,1765,1809,1766,1987,2101,1840,2310,2100,2028,2014]),(49761,[989,1999,1689,1781,791,2799,1843,2034,1848,1904,1302,2222,2534,1626,2664,1401,1679,952,2444,2767,2659,2420,2671,1981,1738,1024]),(48500,[2506,1112,1263,2341,2555,2076,1849,2858,1548,2233,3036,919,1935,2268,1817,1603,752,1443,2423,2482,1199,1375,1849,2241,1414,1403]),(53507,[2430,2112,841,2164,898,2297,2368,3101,2230,1120,2194,2638,2057,2638,1291,2099,2088,2336,2297,1176,2060,2000,1953,1616,2505,2998]),(50234,[1589,1416,3124,2036,1627,2192,1352,2034,1835,1380,2225,921,2621,1991,1588,2610,2085,2296,950,988,1889,2209,2414,2744,3004,1114]),(46183,[1752,2100,1322,2440,1409,1409,1469,2217,1623,2892,1464,1551,731,896,1556,1211,2641,2827,1296,2473,1252,1828,2595,1062,2659,1508]),(52303,[1275,3107,2680,2288,1872,1763,2105,2222,2831,2179,2138,1326,1723,2739,3331,1622,1462,2666,1154,1397,1750,2310,1977,1339,542,2505]),(47297,[2428,1307,1718,2230,3126,1860,1325,931,2577,932,984,1717,1959,1473,2678,1221,663,1883,2412,1446,2165,1923,1888,930,3022,2499])]
private def n7_7 : LNR := [(51773,[1986,2607,1754,1563,2707,2188,2082,1981,1754,2303,1783,2143,2007,1673,1578,2109,1817,1777,1700,1947,2048,1949,2098,2053,2145,2021]),(49801,[1137,2010,1910,1996,895,2765,2028,2186,2031,1642,1077,2439,2573,1707,2490,1167,1465,1007,2267,2762,2503,2316,2826,1923,1714,965]),(51680,[2938,964,2007,2339,2082,2549,2222,1221,2232,1615,2042,1871,1609,1751,2232,1904,3232,1499,728,2399,2689,1542,2034,2280,1077,2622]),(51624,[2405,2235,714,1639,831,2290,2110,2703,1868,928,2657,1891,1531,2481,1310,2422,2298,2100,2661,1429,2473,2296,1780,1183,2682,2707]),(44670,[1285,1521,1828,1406,2294,2151,2471,1747,1591,1193,1704,2487,2679,1057,1448,1832,2572,2668,2469,1513,508,1925,918,1342,660,1401]),(53375,[2002,1561,3352,1381,1822,779,2423,2277,2009,2295,2130,2607,1270,1895,2311,1487,2636,1364,2437,2512,1811,2838,661,2617,2962,1936]),(51067,[1896,3571,2958,2248,1753,1818,1894,2420,2725,1831,1902,1367,1156,2412,3180,1904,1228,2510,1185,1264,1736,2477,1772,1372,479,2009])]
private def n7_8 : LNR := [(52077,[2028,2606,1767,1652,2703,2121,2243,1791,1985,2308,1929,2167,1923,1654,1700,2183,1911,1625,1767,1992,1824,2163,2059,1986,2120,1870]),(48050,[1960,1895,1285,2307,1914,982,956,2331,1361,2558,1513,2046,933,1679,2050,2112,2834,2920,1643,2594,1723,1573,2846,820,2056,1159]),(46415,[2509,1310,1531,1874,1835,2697,2078,2049,1718,1544,1420,1796,1462,1567,2091,1515,2897,1091,268,2020,2004,817,1699,2318,1275,3030]),(49247,[1461,1491,2361,2293,2010,1762,1256,1686,1766,1239,2086,2018,2671,2505,1833,2297,2030,2178,721,583,1206,1911,2642,3213,2877,1151]),(43805,[1996,2036,1687,1875,1431,694,885,1168,1355,2697,2402,1631,2846,1047,1570,1918,2231,533,2492,382,2345,1865,1878,1324,1140,2377]),(52825,[2005,1631,3249,1073,1843,434,2047,2508,1493,2006,2170,2716,1458,2317,2889,1381,2628,1377,2608,2598,1550,2219,885,2474,2884,2382])]
private def n7_9 : LNR := [(51957,[2188,2538,1771,1246,2676,1966,1847,2019,1941,2113,1936,2044,2108,1679,1717,2154,1749,1996,1823,2023,2177,2144,2066,2183,1888,1965]),(50782,[1363,2172,2021,1607,649,3189,1864,2075,1697,2155,1006,2311,2405,1830,2931,1288,1632,1272,2337,2553,2748,2261,2564,1916,1986,950]),(49479,[2372,1072,1213,2256,2401,2196,2722,2910,1287,2571,3009,851,1955,2366,2023,1563,883,1709,2280,2479,1472,1111,1541,2143,1784,1310]),(43374,[1992,2171,1954,1188,1780,2079,2558,995,1201,863,1375,1811,2123,1989,864,923,2505,2783,2525,1875,698,1940,1382,2011,752,1037]),(48502,[1677,1872,1250,3179,1678,628,842,2235,1254,2667,1255,1922,1318,816,1413,1750,2376,3651,1884,2869,1589,2042,2635,1993,1931,1776])]
private def n7_10 : LNR := [(51371,[2114,2614,2008,1642,2499,2141,1929,1870,1595,1985,1913,1967,1835,1293,1772,2458,1785,1791,2126,2103,1800,1980,2013,2191,1910,2037]),(48784,[2740,1367,1350,2589,2404,1668,2266,2746,1606,1967,2604,975,2043,2499,1863,1356,697,1633,2246,2416,1687,1305,1961,2664,1145,987]),(47885,[727,1362,2203,2302,2123,1773,1403,1965,1303,985,1887,1103,2689,2189,1898,3086,1975,2197,533,978,1585,2524,2353,2738,2895,1109]),(45644,[1765,1664,2190,1061,2557,2594,1203,1111,1099,1302,1884,2722,2418,2965,606,972,2065,2859,1777,2279,893,2525,1407,1307,828,1591])]
private def n7_11 : LNR := [(51584,[2407,2621,2196,1545,2322,2123,1608,1972,1562,1934,2035,1912,2018,1625,1816,2512,1860,1751,1976,2192,1867,2038,2058,1819,2016,1799]),(49560,[2529,780,1656,2077,2188,2752,1682,1253,1662,1588,2380,1802,1071,1659,2442,1992,3469,1241,665,2417,2576,1620,1929,2180,870,3080]),(53070,[2426,1954,833,1852,692,2277,2607,2526,2408,714,3062,2313,1222,2176,853,2237,1893,2209,2646,1250,2608,3073,2350,1528,2599,2762])]
private def n7_12 : LNR := [(50639,[1514,2128,1719,1440,2239,1673,2098,2139,1711,1962,1719,1708,2309,2056,1629,2101,1887,2066,2009,2471,2522,1538,1916,1924,1900,2261]),(48830,[1025,2404,1684,2513,523,3242,1976,2369,1418,2093,1403,3029,2279,1575,2602,1091,1615,1121,1588,2344,2564,1683,1413,1883,2199,1194])]
private def n7_13 : LNR := [(51069,[1348,2115,2010,2220,2233,1700,2583,1617,1869,1820,2046,1992,2077,2278,1725,2132,1909,1985,1963,2101,2053,1225,2184,1833,1948,2103])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 1536 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 2359296 1892 93071264 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 2359296 1892 93071264 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 2359296 1892 93071264 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [105983,1096671,1096687,1095678,110575,106491,110583,110589]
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
    if 11715 <= scb && scb <= 999999 then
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
private def lw_0 : List Nat := [4032,19233,104033,311233,212032,312033,118433,4833,404832]
private def lw_1 : List Nat := []
private def lw_2 : List Nat := [108032,415233,208033,8832,14433,108833]
private def lw_3 : List Nat := []
private def lw_4 : List Nat := [405633,305632,217633]
private def lw_5 : List Nat := []
private def lw_6 : List Nat := [24130,336931,133731,137730,231330]
private def lw_7 : List Nat := [434530]
private def lw_8 : List Nat := [207233,316032,416033,409632,113633,9633]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [212833,410433,112832]
private def lw_11 : List Nat := []
private def lw_12 : List Nat := [429730,232130,127330,128931,237731]
private def lw_13 : List Nat := [38530]
private def lw_14 : List Nat := [216832,316833,306433]
private def lw_15 : List Nat := []
private def lw_16 : List Nat := [425731,232931,439330,128130,33730]
private def lw_17 : List Nat := [226530]
private def lw_18 : List Nat := []
private def lw_19 : List Nat := [335330,325730,29731,24931,336130]
private def lw_20 : List Nat := [330530]
private def lw_21 : List Nat := [236930,28930,132930,424930]
private def lw_22 : List Nat := [228131,124131]
private def lw_23 : List Nat := [24132,136133,37734,439332,327335,238535,128132,134535,32133,431335,433734,335332,228935,33732,28134,332935,130533,429732,437733,236932,25735,36135,226532,324934,124935,436935,325732,26533,424134,137732,329734,231332,35335,232132,428133,30535,233735,229733,328135,434532,28932,32934]
private def lw_24 : List Nat := [225734,336132,426535,139335,127332,324133,132932,428934,333733,330532,129735,432135,337735,424932,136934,125733,38532,224135]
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 2080 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 2469 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 2167 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 18902 32 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1536 1719 22 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 2697 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 1024 1291 22 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 1536 1892 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
private lemma gridSumCube_le_999999 (G : Grid5) : gridSumCube G <= 999999 := by
  have hpop : ∀ G' : Grid5, gridPop G' ^ 3 <= 15625 := fun G' => by
    have h25 : gridPop G' <= 25 := by rw [← card_setOfGrid]; exact (Finset.card_le_univ _).trans (by decide)
    have : gridPop G' * gridPop G' * gridPop G' <= 25 * 25 * 25 := Nat.mul_le_mul (Nat.mul_le_mul h25 h25) h25
    simpa [pow_succ, pow_zero] using this
  have hsum : ∀ l : List (Nat × Nat), (l.map fun hs => gridPop (gridShiftAnd G hs.1 hs.2) ^ 3).sum <= l.length * 15625 := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (tl.length * 15625) 15625]
      exact Nat.add_le_add (hpop _) ih
  have h12 := hsum halfShifts2
  have hlen : halfShifts2.length = 12 := rfl
  rw [hlen] at h12
  exact (Nat.mul_le_mul_left 2 h12).trans (by decide)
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
    (hclo : 11715 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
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
      11715 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 →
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
  have hφ_clo : 11715 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 := by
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
    (hclo : 11715 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1423 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1442) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11715 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 999999) = true := by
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
    (hscb_lo : 11715 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hnopar5 hpar4 hSsqLo hSsqHi hScbLo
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
  have hscb_lo : 11715 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 999999 := gridSumCube_le_999999 (gridOfSet S0)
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
end Support14H2B3S3T3Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 :=
  Support14H2B3S3T3Proof.solution_aux
