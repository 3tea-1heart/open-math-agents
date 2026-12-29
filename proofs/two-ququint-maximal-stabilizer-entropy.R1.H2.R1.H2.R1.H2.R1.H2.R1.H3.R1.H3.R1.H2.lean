import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
namespace Support14H2B3S3T2Proof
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
private def bP0 : List Nat := [0,1,2,5,6]
private def bH0 : L2M := [[[[(1,20),(31,6),(35,4),(40,4),(44,48)],[(22,183)],[],[(18,204)],[]],[[(4,25),(5,80),(8,39),(29,21),(30,146)],[(1,124),(31,137)],[(22,183)],[(7,215)],[(18,138)]],[[(0,133),(32,-26),(36,121)],[(4,125),(5,81),(8,211)],[(1,133),(31,-26),(35,121)],[(6,57),(23,169)],[(7,57),(24,169)]],[[(2,58),(20,78),(33,125)],[(9,7),(15,127),(25,160)],[],[(1,103),(31,-79),(35,-20),(38,79)],[(22,153),(54,17)]],[[(3,58),(19,78),(34,125)],[(2,184),(20,199)],[(9,211)],[(4,108),(5,239)],[(1,103),(31,-79),(35,-20),(38,-51),(40,61)]]],[[[(0,154),(32,133),(36,25),(43,9)],[(4,3),(8,26),(29,-33),(30,-29)],[(1,154),(31,133),(35,25),(44,9)],[(6,123),(23,-67),(49,31)],[(7,123),(24,-67),(50,31)]],[[(21,183)],[(0,124),(32,137)],[(4,83),(5,-10),(8,39),(29,148)],[(17,138)],[(6,215)]],[[(3,184),(19,199)],[(2,59),(20,26),(28,150)],[(9,7),(15,204)],[(4,86),(5,56),(8,-49),(29,-14),(30,-12),(37,101)],[(1,280)]],[[(10,7),(16,127),(26,160)],[(3,59),(19,26),(27,150)],[(2,271)],[(0,280)],[(4,86),(5,56),(8,-49),(29,-14),(30,-12),(37,-89),(42,48)]]],[[[],[(21,183)],[(0,20),(32,6),(36,4),(41,4),(43,48)],[],[(17,204)]],[[(10,211)],[(3,271)],[(2,97),(20,-10),(33,125)],[(0,103),(32,-79),(36,-20),(39,79)],[(4,262)]],[[],[(10,7),(16,204)],[(3,97),(19,-10),(34,125)],[(21,153),(55,17)],[(0,103),(32,-79),(36,-20),(39,-51),(41,61)]]],[[[(13,-14),(14,204)],[(12,142),(52,19)],[],[(2,6),(20,3)],[(9,-53),(15,157),(25,75),(47,32)]],[[(11,206)],[(13,120),(14,129),(51,31)],[(12,206)],[(3,93),(19,41),(27,-102),(34,-79),(45,32)],[(2,93),(20,41),(28,-102),(33,-79),(46,32)]]],[[[],[(11,142),(53,19)],[(13,205)],[(10,-53),(16,157),(26,75),(48,32)],[(3,6),(19,3)]]]]
private def bG0 : L2M := [[[[(30,265)],[(32,245)],[(8,2846)],[(26,488)],[(7,3281)]],[[(8,552),(27,469)],[(17,1188)],[(7,2175),(25,822)],[(1,3516)]],[[(9,2846)],[(1,913),(11,2718)],[(0,897),(10,2724)]],[[(19,1032)],[(3,3450)]],[[(4,-228),(5,3420)]]],[[[(17,307),(34,127)],[(9,556),(28,324)],[(1,1978),(11,-1065),(20,1024)],[(0,1945),(10,-1040),(18,1109)]],[[(33,178)],[(0,3526)],[(6,2156),(22,909)]],[[(3,2163),(13,1385)],[(4,1844),(5,1960),(12,1757)]],[[(2,2179),(14,1358)]]],[[[(31,265)],[(6,3298)],[(29,312)]],[[(4,3433)],[(2,3453)]],[[(21,1003)]]],[[[(23,877)],[(15,1354)]],[[(16,1354)]]],[[[(24,877)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 7 40 16 16 bH0 bG0 0 7 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 7 40 16 16 bH0 bG0 7 7 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 7 40 16 16 bH0 bG0 14 7 = true := by decide
private def bP1 : List Nat := [0,4,5,6,7,10]
private def bH1 : L2M := [[[[(1,53),(36,35),(49,-2),(54,53),(64,-31),(75,4),(77,56)],[(16,-177),(19,345),(29,103),(78,53)],[(42,-209),(94,24)],[(13,299),(66,-42),(85,38)],[(14,282),(60,237)],[]],[[(0,210),(37,43),(48,-170),(55,-149),(63,47),(74,58)],[(1,210),(36,43),(49,-170),(54,-149),(64,47),(75,58)],[(13,436)],[(14,429)],[(12,436)],[]],[[(4,166),(22,120),(33,375)],[(2,590)],[(1,126),(36,166),(49,-72),(54,268),(64,-38),(77,-11)],[(0,595)],[(17,425)],[(42,-209),(94,24)]],[[(2,230),(5,85),(8,-113),(59,23),(65,-202),(70,79)],[(3,574)],[(16,-56),(19,267),(29,318),(78,15),(93,27)],[(1,125),(36,127),(49,315)],[(0,399),(37,365)],[(43,340)]],[[(3,190),(23,43),(32,-148),(44,16),(56,18),(61,225)],[(9,-18),(26,-61),(30,377)],[(11,46),(40,-340),(58,104)],[(16,4),(19,418)],[(1,248),(36,-78),(49,-13),(54,55),(64,-57),(75,-24),(77,5),(90,29)],[(12,173),(67,211)]],[[(15,263),(41,170),(68,-70),(69,-120),(96,2)],[(7,58),(21,417)],[(4,305),(22,414)],[(10,41),(27,384)],[(9,446)],[(1,191),(36,38),(49,66),(54,140),(64,224)]]],[[[(17,-177),(18,345),(28,103),(79,53)],[(0,53),(37,35),(48,-2),(55,53),(63,-31),(74,4),(76,56)],[(14,282),(60,-227),(73,70)],[(12,299),(67,-42),(84,38)],[(43,-209),(95,24)],[]],[[(10,-18),(27,-61),(31,377)],[(4,190),(22,43),(33,-148),(45,16),(57,18),(62,225)],[(0,248),(37,-78),(48,-13),(55,55),(63,-57),(74,-24),(76,5),(91,29)],[(17,4),(18,418)],[(11,46),(40,355)],[(13,173),(66,211)]],[[(4,574)],[(2,162),(5,184),(8,-113),(59,23),(65,216)],[(1,399),(36,365)],[(0,125),(37,127),(48,315)],[(17,-56),(18,267),(28,318),(79,15),(92,27)],[(42,340)]],[[(2,212),(5,551)],[(3,166),(23,120),(32,375)],[(16,425)],[(1,595)],[(0,126),(37,166),(48,-72),(55,268),(63,-38),(76,-11)],[(43,-209),(95,24)]],[[(6,58),(20,417)],[(15,290),(41,118),(68,-70),(69,120)],[(10,446)],[(9,41),(26,384)],[(3,305),(23,414)],[(0,191),(37,38),(48,66),(55,140),(63,224)]]],[[[(15,244),(41,350)],[(7,-160),(21,17),(34,369)],[(4,7),(22,28),(33,-50),(57,-58)],[(10,-168),(27,66),(31,362),(88,33)],[(9,-7),(30,-3)],[(1,174),(36,181),(49,-60),(54,306)]],[[(7,24),(21,-142),(34,316),(86,36)],[(24,411)],[(2,267),(5,-105),(8,3),(59,-127),(65,63),(70,-2),(82,43)],[(4,248),(22,-53),(33,-128),(45,-130),(57,7),(62,-167),(72,75)],[(10,-168),(27,66),(31,362),(88,33)],[(16,17),(19,-141),(29,382)]],[[(24,86),(38,155),(46,321)],[(25,86),(39,155),(47,321)],[(3,318),(23,-34),(32,-60),(44,339)],[(2,278),(5,191),(8,476)],[(4,318),(22,-34),(33,-60),(45,339)],[(11,443)]],[[(52,313)],[(50,313)],[(15,179),(41,309),(69,24),(96,-3)],[(6,158),(20,288),(35,41),(87,25)],[(25,-73),(39,362)],[(4,105),(22,155),(33,-123),(45,4),(57,296)]]],[[[(24,258),(38,-49),(46,-171),(81,47)],[(25,258),(39,-49),(47,-171),(80,47)],[(3,313),(23,-54),(32,-149),(44,-63),(56,-5),(61,-167),(71,75)],[(2,3),(5,2),(8,93),(59,50),(70,-4),(82,-8),(83,-9)],[(4,313),(22,-54),(33,-149),(45,-63),(57,-5),(62,-167),(72,75)],[(11,51),(40,39),(58,260)]],[[(25,411)],[(6,24),(20,-142),(35,316),(87,36)],[(9,-168),(26,66),(30,362),(89,33)],[(3,248),(23,-53),(32,-128),(44,-130),(56,7),(61,-167),(71,75)],[(2,-2),(5,287),(8,3),(59,-127),(65,-60),(70,21),(83,43)],[(17,17),(18,-141),(28,382)]],[[(50,269)],[(51,269)],[(7,481)],[(15,317),(41,165),(68,192)],[(6,481)],[(2,203),(5,140),(8,35),(59,251)]]],[[[(6,-160),(20,17),(35,369)],[(15,427)],[(10,-7),(31,-3)],[(9,-168),(26,66),(30,362),(89,33)],[(3,7),(23,28),(32,-50),(56,-58)],[(0,174),(37,181),(48,-60),(55,306)]],[[(51,313)],[(53,313)],[(24,-73),(38,362)],[(7,158),(21,288),(34,41),(86,25)],[(15,356),(41,-30),(69,-24),(96,-3)],[(3,105),(23,155),(32,-123),(44,4),(56,296)]]],[[[],[],[(52,312)],[],[(53,312)],[(15,68),(41,35),(68,70),(96,15)]]]]
private def bG1 : L2M := [[[[(39,272)],[(23,731)],[(19,-35),(48,226)],[(15,1581),(21,777)],[(27,570)],[(2,3009)]],[[(24,731)],[(14,2241)],[(19,803)],[(15,2235)],[(0,3595)]],[[(2,586),(29,-24),(35,309)],[(7,409),(11,2280)],[(8,2480)],[(5,2791)]],[[(8,-963),(10,1712),(22,734)],[(1,-1118),(30,493)],[(6,1896),(33,339)]],[[(0,1166),(26,615)],[(13,2253)]],[[(4,2912)]]],[[[(40,272)],[(28,556)],[(14,1577),(20,802)],[(19,-37),(48,-106),(53,199)],[(1,3010)]],[[(0,1170),(26,-512),(34,325)],[(2,-1118),(29,514)],[(7,2485)],[(12,2257)]],[[(7,-961),(11,1715),(25,701)],[(8,404),(10,2283)],[(5,1904),(37,285)]],[[(1,582),(30,-57),(38,279)],[(6,2788)]],[[(3,2912)]]],[[[(5,547),(37,31),(46,-38),(52,213)],[(6,-6),(33,68),(44,239)],[(13,1553),(18,991)],[(4,571),(45,234)]],[[(13,312),(18,156),(55,164)],[(49,-73),(54,193)],[(32,358)]],[[(12,1548),(17,999)],[(9,2355)]],[[(36,300)]]],[[[(49,225)],[(12,310),(17,154),(50,222)],[(9,-786),(31,446)]],[[(5,-6),(37,23),(46,231)],[(42,267)]],[[(16,2204)]]],[[[(6,543),(33,60),(44,-51),(51,214)],[(3,567),(47,228)]],[[(43,261)]]],[[[(41,270)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 7 40 32 8 bH1 bG1 0 7 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 7 40 32 8 bH1 bG1 7 7 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 7 40 32 8 bH1 bG1 14 7 = true := by decide
private def bP2 : List Nat := [0,1,2,5,6,7]
private def bH2 : L2M := [[[[(5,24),(12,23),(31,77),(44,-9),(51,-34),(61,12),(66,-38),(80,35)],[(24,390)],[],[(18,353),(47,189),(71,15),(93,17)],[(35,323),(89,22)],[]],[[(1,149),(6,-106),(9,117),(14,143),(26,-76),(54,226)],[(5,-64),(12,311),(31,-77),(44,135),(51,-102),(61,71),(66,7),(80,-7)],[(24,390)],[(16,429),(101,3)],[(18,168),(47,308)],[(35,335)]],[[(4,173),(10,215),(28,362)],[(1,588)],[(5,173),(12,215),(31,362)],[(19,423)],[(16,14),(37,329)],[(18,423)]],[[(2,225),(11,-47),(29,9),(42,231),(53,-67),(65,55),(78,-6),(83,24)],[(23,318),(41,156),(76,36)],[],[(5,225),(12,-47),(31,9),(44,231),(51,-67),(66,55),(80,-6),(84,24)],[(24,318),(39,156),(75,36)],[]],[[(0,146),(7,109),(8,117),(15,-26),(27,-46),(55,-90),(57,120),(95,14)],[(2,215),(11,375),(29,71),(42,314)],[(23,-144),(41,318)],[(1,211),(6,199),(9,201),(14,444)],[(5,156),(12,99),(31,35),(44,30),(51,275)],[(24,318),(39,156),(75,35),(97,8)]],[[(3,225),(13,112),(30,-85),(45,-189),(50,-67),(67,60)],[(0,211),(7,-39),(8,525)],[(2,551)],[(4,551)],[(1,211),(6,-39),(9,525)],[(5,225),(12,112),(31,-85),(44,-189),(51,-67),(66,60)]]],[[[(4,-25),(10,358),(28,10),(43,134),(52,-109),(59,73)],[(1,57),(6,-4),(9,-4),(54,-89)],[(5,-25),(12,358),(31,10),(44,134),(51,-109),(61,73)],[(19,-69),(48,248),(69,44)],[(16,256),(37,-97),(72,42)],[(18,-69),(47,248),(71,44)]],[[(25,390)],[(4,-64),(10,311),(28,-77),(43,135),(52,-102),(59,71),(64,7),(79,-7)],[(1,149),(6,125),(9,-97),(14,-138),(26,84),(54,226)],[(32,335)],[(19,168),(48,308)],[(16,429)]],[[(0,211),(7,526)],[(2,156),(11,99),(29,35),(42,30),(53,275)],[(23,318),(41,156),(76,35),(98,8)],[(1,146),(6,64),(9,69),(14,69),(26,122),(54,-90),(56,121)],[(5,215),(12,375),(31,71),(44,314)],[(24,-144),(39,318)]],[[(3,215),(13,494)],[(0,-154),(7,207),(8,222),(15,52),(27,91),(57,-70),(63,68)],[(2,215),(11,494)],[(4,215),(10,494)],[(1,-154),(6,207),(9,222),(14,52),(26,91),(56,-70),(62,68)],[(5,215),(12,494)]],[[(22,318),(38,156),(74,35),(96,8)],[(3,156),(13,99),(30,35),(45,30),(50,275)],[(0,211),(7,199),(8,201),(15,444)],[(25,-144),(40,318)],[(4,215),(10,375),(28,71),(43,314)],[(1,146),(6,109),(9,117),(14,-26),(26,-46),(54,-90),(56,120),(94,14)]]],[[[],[(25,390)],[(4,24),(10,23),(28,77),(43,-9),(52,-34),(59,12),(64,-38),(79,35)],[],[(32,323),(87,22)],[(19,353),(48,189),(69,15),(90,17)]],[[(3,551)],[(0,211),(7,185),(8,213),(15,-225),(27,383)],[(2,225),(11,112),(29,-85),(42,-189),(53,-67),(65,60)],[(4,225),(10,112),(28,-85),(43,-189),(52,-67),(64,60)],[(1,211),(6,185),(9,213),(14,-225),(26,383)],[(5,551)]],[[(22,-144),(38,318)],[(3,215),(13,375),(30,71),(45,314)],[(0,146),(7,64),(8,69),(15,69),(27,122),(55,-90),(57,121)],[(25,318),(40,156),(77,35),(99,8)],[(4,156),(10,99),(28,35),(43,30),(52,275)],[(1,211),(6,526)]],[[],[(22,318),(38,156),(74,36)],[(3,225),(13,-47),(30,9),(45,231),(50,-67),(67,55),(81,-6),(85,24)],[],[(25,318),(40,156),(77,36)],[(4,225),(10,-47),(28,9),(43,231),(52,-67),(64,55),(79,-6),(82,24)]]],[[[(20,353),(49,189),(68,15),(91,17)],[(34,323),(86,22)],[],[(2,24),(11,23),(29,77),(42,-9),(53,-34),(58,12),(65,-38),(78,35)],[(23,390)],[]],[[(17,429),(100,3)],[(20,168),(49,308)],[(34,335)],[(0,149),(7,125),(8,-97),(15,-138),(27,84),(55,226)],[(2,-64),(11,311),(29,-77),(42,135),(53,-102),(58,71),(65,7),(78,-7)],[(23,390)]],[[(21,423)],[(17,14),(36,329)],[(20,423)],[(3,173),(13,215),(30,362)],[(0,588)],[(2,173),(11,215),(29,362)]]],[[[(21,-69),(46,248),(70,44)],[(17,256),(36,-97),(73,42)],[(20,-69),(49,248),(68,44)],[(3,-25),(13,358),(30,10),(45,134),(50,-109),(60,73)],[(0,57),(7,-4),(8,-4),(55,-89)],[(2,-25),(11,358),(29,10),(42,134),(53,-109),(58,73)]],[[(33,335)],[(21,168),(46,308)],[(17,429)],[(22,390)],[(3,-64),(13,311),(30,-77),(45,135),(50,-102),(60,71),(67,7),(81,-7)],[(0,149),(7,-106),(8,117),(15,143),(27,-76),(55,226)]]],[[[],[(33,323),(88,22)],[(21,353),(46,189),(70,15),(92,17)],[],[(22,390)],[(3,24),(13,23),(30,77),(45,-9),(50,-34),(60,12),(67,-38),(81,35)]]]]
private def bG2 : L2M := [[[[(50,249)],[(40,289)],[(44,283)],[(34,291)],[(7,2534),(25,652)],[(2,2803),(12,1485),(18,213),(32,506)]],[[(44,-17),(48,271)],[(30,508)],[(7,2727)],[(2,1328),(12,2577)],[(0,3467)]],[[(42,-17),(46,283)],[(2,3414)],[(0,97),(10,2672)],[(3,3414)]],[[(35,291)],[(9,2719)],[(4,3414)]],[[(4,-553),(15,1910),(20,787)],[(1,3467)]],[[(5,2803),(13,1485),(19,213),(33,506)]]],[[[(30,132),(54,193)],[(42,287)],[(2,-544),(12,1892),(18,806)],[(0,2040),(10,-751),(16,1026)],[(3,-553),(14,1910),(21,787)]],[[(38,290)],[(0,3395),(10,6),(16,109),(22,693)],[(3,1317),(14,2571)],[(8,2719)]],[[(9,2548),(27,586)],[(4,1317),(15,2571)],[(1,97),(11,2672)]],[[(1,2040),(11,-751),(17,1026)],[(5,1328),(13,2577)]],[[(6,2534),(24,653)]]],[[[(51,249)],[(3,2803),(14,1483),(21,200),(28,518)],[(8,2548),(26,587)],[(36,291)]],[[(4,2803),(15,1483),(20,200),(29,518)],[(1,3395),(11,6),(17,109),(23,693)],[(5,3414)]],[[(5,-544),(13,1892),(19,806)],[(6,2727)]],[[(37,291)]]],[[[(52,249)],[(39,290)],[(43,-17),(47,283)]],[[(43,287)],[(31,508)]],[[(45,283)]]],[[[(31,132),(55,193)],[(45,-17),(49,271)]],[[(41,289)]]],[[[(53,249)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 7 40 32 8 bH2 bG2 0 7 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 7 40 32 8 bH2 bG2 7 7 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 7 40 32 8 bH2 bG2 14 7 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,9,10,11,12,15,16]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,4,6,7,8,9,7,11],[0,11,0,1,1,6,2,3,5,11,7,8,8,7],[1,0,11,0,1,5,6,2,4,10,11,7,9,8],[1,1,0,11,0,4,5,6,3,9,10,11,10,9],[0,1,1,0,11,3,4,5,2,8,9,10,11,10],[2,6,5,4,3,11,0,1,0,2,3,4,7,8],[3,2,6,5,4,0,11,0,1,6,2,3,11,7],[4,3,2,6,5,1,0,11,1,5,6,2,10,11],[6,5,4,3,2,0,1,1,11,3,4,5,8,9],[7,11,10,9,8,2,6,5,3,11,0,1,2,3],[8,7,11,10,9,3,2,6,4,0,11,0,6,2],[9,8,7,11,10,4,3,2,5,1,0,11,5,6],[7,8,9,10,11,7,11,10,8,2,6,5,11,0],[11,7,8,9,10,8,7,11,9,3,2,6,0,11]]
private def cU0 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000),(7,8,10,20000),(7,8,10,20000),(7,8,10,20000),(8,11,13,20000),(8,11,13,20000),(7,8,10,20000),(2,9,11,20000),(2,9,11,20000),(6,9,13,20000),(2,11,12,20000),(2,11,12,20000),(6,9,13,20000),(3,9,11,20000),(3,9,11,20000),(8,11,13,20000),(2,11,12,20000),(2,11,12,20000),(8,11,13,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(7,9,13,20000),(7,9,13,20000),(8,11,12,20000),(8,11,12,20000),(4,9,11,20000),(4,9,11,20000),(8,11,12,20000),(8,11,12,20000),(3,9,11,20000),(3,9,11,20000),(7,9,13,20000),(7,9,13,20000)],[(4,9,11,20000),(4,9,11,20000),(7,9,12,20000),(7,9,12,20000),(5,8,11,20000),(5,8,11,20000),(5,8,11,20000),(5,11,12,20000),(5,11,12,20000),(5,8,11,20000),(5,11,12,20000),(5,11,12,20000),(8,12,13,20000),(4,9,13,20000),(4,9,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(4,9,11,20000),(4,9,11,20000),(7,9,12,20000),(4,9,13,20000),(4,9,13,20000),(7,9,12,20000)],[(8,9,13,20000),(8,9,13,20000),(6,7,9,20000),(6,11,12,20000),(6,11,12,20000),(6,7,9,20000),(6,7,9,20000),(7,10,12,20000),(7,10,12,20000),(6,7,9,20000),(8,9,13,20000),(8,9,13,20000),(7,10,12,20000),(7,10,12,20000),(6,11,12,20000),(6,11,12,20000)],[(8,10,13,20000),(8,10,13,20000),(5,9,13,20000),(5,9,13,20000),(7,11,12,20000),(7,11,12,20000),(5,9,13,20000),(5,9,13,20000),(8,10,13,20000),(8,10,13,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(93838,[4540,3353,4520,3830,3396,3236,2906,2868,3098,3956,4480,3696,3255,3460,3920,4878,3855,3285,3747,3222,2916,3707,2686,3970,3587,3471]),(100280,[4683,4518,2799,3201,3768,4189,4516,4317,3202,1669,3579,4613,5419,4958,4664,4040,6426,3891,2988,3531,5374,5163,2566,2712,1983,1511]),(107716,[3659,3532,2366,2761,5173,3395,1299,4973,5701,5408,5036,5462,2321,3923,4776,5110,3691,5199,4569,5129,4346,4865,4582,2570,4295,3575]),(106368,[3234,3407,2338,2479,5316,3576,1799,4878,4960,5791,4622,5892,2730,2555,5236,5233,3363,5010,4948,5347,4371,4612,4772,2917,3681,3301]),(96770,[4731,3541,2688,4093,4049,4039,4256,4586,2769,1921,3080,5327,5648,4530,3818,4130,6177,4232,1675,3586,4615,4570,3174,2062,2471,1002]),(94121,[2485,893,2804,2709,4328,2146,4295,3152,3627,3849,3169,2671,5008,4750,4288,4148,4970,3320,3910,2405,3858,3643,4527,2205,3946,7015]),(105714,[3887,3958,5119,3705,4955,3821,4461,6475,1579,3312,5530,3130,3223,4302,6477,1746,4662,4545,3488,5055,2242,2392,3933,4532,4479,4706]),(95050,[5142,4018,2232,2938,5531,5036,3454,3862,3520,3607,2374,1277,6079,3272,2830,3726,2168,6171,5274,4072,1966,2828,2687,4439,2900,3647]),(95138,[2580,5593,4150,2122,2998,3607,4008,399,5565,3118,3489,3483,4096,3008,4067,3560,5244,3247,3012,7061,3302,1197,4467,3839,3818,4108]),(90294,[4259,5023,4975,4420,3161,1838,4283,4989,4473,2479,1316,3290,1286,4780,4037,3109,2165,3660,5999,2464,4110,2945,3994,1237,3051,2951]),(102689,[4422,3552,2239,4714,3897,3971,5545,5507,5470,2531,4333,1362,2121,3319,3529,6411,3513,1755,3102,4145,5235,3528,4322,5807,4429,3930]),(102650,[3616,4195,4011,4839,3592,1399,4611,4263,3709,4605,2242,5753,3079,2160,1356,2416,5622,4205,4279,4429,3347,6026,3631,7155,3108,5002]),(86050,[3214,5032,4613,5089,2817,3123,2925,5097,3991,3125,1355,2773,2213,2654,3850,1949,2796,1937,5828,3489,3985,3608,3034,594,3261,3698]),(93812,[3727,5822,1596,4387,4022,4718,3123,2336,2755,4819,4506,4617,2743,5849,2529,2093,2739,3946,2021,1858,5146,2252,2806,3859,4453,5090])]
private def n0_1 : LNR := [(91429,[4105,3313,4229,3413,2949,3426,3040,3229,3161,3636,4838,3706,3103,3739,3610,4421,3312,3281,3698,3186,2614,3963,2852,3902,3413,3290]),(96860,[4416,4450,2391,3772,3338,3916,4231,4645,2468,1762,2739,5314,5557,4389,4275,4583,6000,3235,2346,3743,4692,5121,3342,2360,2238,1537]),(105347,[3164,3180,2633,2642,5525,3820,1549,4751,4748,5961,4611,5626,2370,3341,4894,5197,3466,4455,4666,5692,4906,4629,3982,2550,3453,3536]),(105174,[3506,3413,2740,3240,5972,4374,1200,4860,5304,5539,4542,5468,2385,2453,5094,4687,3711,4105,4327,5533,4322,5013,4046,2228,3244,3868]),(93314,[2586,5198,4175,2555,2872,3626,3972,844,5462,2698,3241,3725,3605,3713,4556,3533,4343,2979,2786,6718,3191,1499,4683,3987,2929,3838]),(95156,[2453,1592,2031,2382,3854,1864,4618,3682,4220,4013,3527,3117,5448,5088,4704,4062,4398,2715,4008,2334,3074,3961,3997,2657,4184,7173]),(105143,[4013,2919,5060,4700,4605,3852,3691,6309,1717,2986,4918,3514,3044,5628,6245,1973,4088,5101,2617,5015,2565,2318,4871,4549,4238,4607]),(108240,[6258,4053,5047,3387,3952,2931,4962,2171,5218,5993,4597,2838,5192,5027,4532,2008,2490,2914,3093,4274,4424,6241,4732,3533,6051,2322]),(94518,[2329,6569,1709,5011,5022,5303,4272,2115,2373,3821,4514,4974,2697,4114,3588,2311,1662,3338,2800,1689,4439,3676,3811,3839,3670,4872]),(91427,[3991,5332,4823,4347,2813,1404,4137,5054,4580,2467,1133,3749,2092,3892,3993,3060,1979,3140,6468,2836,4621,3029,3579,1973,3602,3333]),(100822,[4975,1916,1896,4181,3541,4475,5920,4906,4286,4469,4485,1724,2313,2994,3532,5371,4477,2181,4523,3548,6200,1703,4075,6566,3761,2804]),(97869,[3810,2992,2466,4625,2917,4266,4791,5645,4463,4008,4368,842,2699,2379,3037,5552,3864,2562,2092,4085,6216,2964,3301,5284,5085,3556]),(90451,[4412,4500,5050,5269,2888,2688,3032,4751,4759,2952,763,3563,1842,3868,3522,2556,3226,2801,5858,2410,4107,2847,4111,1484,4040,3152])]
private def n0_2 : LNR := [(94037,[4504,3765,4529,3692,3101,3284,2852,2899,3336,3511,4851,3816,3421,3480,4261,4420,3148,3457,3736,3271,3153,3948,2755,4228,3192,3427]),(97267,[4689,4460,2231,3774,2989,3928,4111,4472,2989,2828,3083,4469,5926,4697,4570,4092,6380,4357,2008,3469,4821,4474,2707,2168,2193,1382]),(108719,[4254,3486,2203,2910,5051,3774,1102,4702,4979,5327,4956,5838,2317,3837,4908,4848,3854,4988,4969,5799,4834,4382,4649,2616,3640,4496]),(105802,[5494,3185,4794,3740,3562,3876,4378,2947,5425,5959,3248,3269,4837,5980,4289,1934,2116,2871,2863,3937,4333,6031,4842,4279,5307,2306]),(94099,[1698,5223,4173,2614,2908,3587,3590,1658,5381,2554,2179,4195,3920,4739,3975,4566,3851,2733,2585,6691,2899,1671,4645,4764,3843,3457]),(96050,[2570,1331,2781,3016,4123,2224,3800,2689,3886,3308,3025,3521,5599,4847,4982,4387,4296,2233,4823,1699,3630,4320,4347,3337,3918,7358]),(92832,[5399,3819,2379,2309,5413,5329,2891,4744,3231,3769,2614,1683,5983,3888,861,3941,1727,4580,5110,4700,1205,3265,2920,4019,3309,3744]),(113634,[2869,3999,6300,5426,1691,5799,5746,4658,5263,4634,5437,6035,5826,3630,2337,4656,3436,4664,4783,3650,4258,3513,3164,2982,3807,5071]),(98026,[2008,7030,2436,5206,5615,4220,3624,1791,2389,4938,4910,4149,3601,4748,2623,3171,2350,3911,3313,1723,5498,2988,4344,3882,3909,3649]),(85397,[2336,4460,4308,5447,3395,1950,3970,5169,4436,2992,2089,2343,1735,3035,3997,2445,2898,2142,6473,3207,3457,3404,2944,540,4048,2177]),(97175,[3866,3640,4224,4377,4333,1192,4850,3965,3515,4226,2643,4643,2651,1528,1636,2473,5196,5400,2374,4535,2751,6063,3351,5433,3116,5194]),(104276,[5337,3661,2522,4713,4017,4678,5147,5126,5010,2799,4287,1733,2578,2383,3371,5747,3705,2096,3417,3654,5998,3437,4395,6216,4125,4124])]
private def n0_3 : LNR := [(91538,[4478,3255,3829,3466,2990,3519,2963,3144,3428,3754,4879,3922,3270,3767,3830,4122,3362,3217,3599,3075,2231,3745,3147,3904,3223,3419]),(99438,[4277,4603,2053,3578,2905,4338,4509,3815,2478,2203,3236,4863,5811,4350,5045,4354,6754,3682,3096,3815,4494,5109,3101,2652,2916,1401]),(97746,[4613,3877,2495,3593,5093,5634,3124,3950,3219,3280,1708,2216,5587,4277,1822,4619,2099,5799,5495,4609,1930,3297,2916,4777,4253,3464]),(104919,[4820,2951,4963,4982,3957,3927,4089,3083,5218,5713,2940,3365,5277,5096,4780,2009,2052,2575,2931,3508,3815,5828,5349,4520,5493,1678]),(92997,[2070,5141,4966,2129,3678,3832,3089,1639,6384,1721,3063,4505,4428,3617,4208,3025,3623,2143,2799,6101,3903,1130,3769,5146,3421,3467]),(110098,[3886,4172,5487,4167,4164,4663,3787,6784,1089,2814,4432,3977,3334,5003,6876,2358,3933,4308,3990,4949,2499,3150,4777,5873,4421,5205]),(100106,[3529,3618,3688,4727,3609,1637,4308,3998,4058,4444,2641,5010,2604,3011,1208,2323,6399,4815,4083,4218,3169,5876,2833,6783,3150,4367]),(113564,[3174,4641,6320,5065,2524,6102,5068,5134,5366,4972,5395,5580,5473,3721,1794,5292,4217,4509,4326,3278,3237,3710,3181,2558,3908,5019]),(98532,[3156,7250,2012,5042,5574,3250,4202,1662,2507,3998,5566,4834,3107,4500,3274,2924,1982,4728,3401,943,5378,2727,5133,3593,3531,4258]),(110147,[4636,2763,5845,5049,3036,5245,6940,3625,4669,4484,4902,6041,4580,3869,3132,4760,2851,4558,4081,4726,4163,2698,2919,2109,2969,5497]),(100186,[4028,4373,5342,4163,4818,2304,3922,3319,3135,5025,2286,3804,2324,3054,1803,3040,6270,4423,3287,4404,3645,6032,2023,5948,2927,4487])]
private def n0_4 : LNR := [(91672,[4104,3536,4047,3510,2775,2805,3034,3369,3083,3908,4944,3814,3860,3280,3656,4328,3024,3482,3585,3398,2603,3818,3665,3805,2923,3316]),(105171,[4190,3801,5373,3884,4313,4169,4379,6527,1164,3861,4494,3197,3090,4645,6528,1657,4645,4572,3708,4613,2730,2283,4213,5037,3524,4574]),(96601,[5066,4122,2509,3030,4954,5425,2395,4384,2756,3348,2397,1922,6328,3684,1956,3687,2199,4861,5579,4599,2891,3319,2019,4775,4322,4074]),(105934,[4960,3328,4846,3541,3510,3539,4176,3133,5104,6886,3472,2821,5394,5260,4065,2118,3029,2695,3462,3940,3689,5723,5185,4082,6503,1473]),(94965,[2144,1001,3678,2992,5385,1644,4393,3090,3973,3791,3046,2773,5803,3541,5270,4595,4968,3138,3894,1379,3774,3503,3079,3039,4535,6537]),(101206,[4373,3557,2341,5032,4053,3103,5692,5478,4667,3047,5610,987,2965,2477,3420,5370,3467,1736,3548,4685,6403,3044,3869,5167,3722,3393]),(99327,[3277,3331,4253,3840,4488,1847,4553,4070,3707,4067,3196,4096,1897,3765,867,2513,6187,5192,4006,4267,3288,6100,3131,6405,2760,4224]),(111916,[2632,3833,6432,4496,2762,6663,5649,4365,6156,4174,6000,5744,4960,3644,2621,4640,3385,4902,4922,2541,3812,3946,2089,3370,4011,4167]),(95387,[2502,6333,2055,5901,5618,4727,4020,1914,2211,5361,3488,4921,2871,4101,3651,3960,2773,2680,1881,1620,3331,2972,3773,3653,4454,4616]),(112388,[3780,3732,6122,5022,2182,6008,5696,4055,4969,4891,4779,4330,4786,4648,2765,5107,3675,4969,4517,4020,4507,4219,3500,2424,1880,5805])]
private def n0_5 : LNR := [(92575,[4271,3150,4448,2984,3101,3175,2875,2982,2540,3968,4278,3996,3268,3479,3718,4587,3531,3205,4099,3449,3380,3765,3123,4064,4010,3129]),(97471,[4133,4261,2435,2584,4092,5104,4595,4199,2536,839,3459,4601,4702,3841,4430,4149,5843,3470,3036,3899,4751,6030,3862,1667,3618,1335]),(102833,[2540,3752,1247,2587,4091,4266,1425,5169,5375,6195,4487,5028,2257,2531,5366,4743,3618,4979,4691,5029,4059,4593,4633,2783,3792,3597]),(96087,[3719,3771,2257,4329,4247,3935,3674,4789,1952,1485,3874,5166,6088,4034,3422,3734,5542,2794,2774,4703,5489,4733,3459,1576,3567,974]),(97355,[2030,1577,3318,2424,4105,3013,3997,2479,3616,4204,3009,2151,5429,4906,4777,4002,4836,3172,4822,2241,4783,4392,4660,3375,3028,7009]),(107845,[3044,3187,5547,4646,4707,4815,3781,5879,1088,3584,3930,3567,2741,5241,6045,2383,4683,4822,3503,5358,3351,2787,4102,4685,5840,4529]),(95374,[5309,3820,2794,3533,5742,4204,3989,4035,3411,3452,2699,1553,6656,2314,2392,4350,1890,6121,4747,4715,999,3217,2674,3940,3555,3263]),(86837,[2773,4485,4534,5489,1767,2664,3176,5024,4675,2150,1646,2864,2198,3119,4000,2430,2145,3710,5868,2333,3699,3475,4026,1626,3971,2990]),(98197,[4177,3044,3040,3412,4006,3918,5627,5897,4474,3714,5149,1603,2753,2112,2614,4579,3134,1572,3194,3645,6590,2456,4408,5930,3659,3490])]
private def n0_6 : LNR := [(92689,[4101,3255,3709,3591,2305,3336,3078,2950,3144,3431,4528,3632,3084,3118,4113,4350,3182,4306,3620,3438,2903,4250,3532,3992,4254,3487]),(95869,[4207,2990,1996,3433,3464,4638,5033,4717,3130,1368,2452,5539,5011,3934,4405,3636,5729,5060,2339,2736,4539,4545,3922,3080,3093,873]),(103345,[2870,4198,3441,1871,5768,3825,742,5323,5261,5645,3701,5149,2528,2176,4929,4815,3066,5108,3568,4645,5238,4940,4361,2776,3544,3857]),(94949,[3261,4968,4546,1711,3394,3730,3545,1269,5958,1863,3342,4396,3794,4495,3040,3551,4240,3007,2373,6748,3281,1312,4309,4280,4538,3998]),(95512,[1708,1422,2731,3135,4204,2852,4163,3053,4200,3378,2832,3186,5443,4139,5256,4112,4532,2414,4482,1770,3290,4409,4443,3489,3921,6948]),(108761,[4987,2739,5131,5633,4315,4325,4565,5567,824,3177,4500,4841,3442,4581,6399,2445,3992,4325,3621,5909,2943,1973,4651,4474,3871,5531]),(97029,[3196,6920,2719,4456,4828,3910,4096,1694,1889,4922,4956,4370,3578,4323,3333,2448,2259,4816,2816,866,5593,2536,4475,4240,3391,4399]),(88938,[3652,5349,4940,4154,2822,2045,3540,5128,4257,2744,1980,2758,2099,4035,3243,2714,2982,2914,6641,2517,4091,2849,3518,1025,4056,2885])]
private def n0_7 : LNR := [(93770,[3555,2869,4475,4270,2707,3685,2800,2744,2825,3503,3771,3453,3421,3322,3933,4550,3137,4273,3590,3985,4034,4359,3239,4165,3759,3346]),(107547,[2422,4946,2660,1072,4353,4268,2560,5429,5069,5532,4109,4718,1932,4395,5807,5732,3137,4844,4523,4856,4428,6072,3826,3890,2783,4184]),(103735,[6297,3444,5110,4325,4343,4121,3831,2853,5615,5140,3233,3350,4527,3786,3895,1578,2465,2895,2192,3666,2744,6905,5907,3214,5413,2886]),(94151,[3159,4340,4151,3146,2995,4119,4271,1119,5937,2891,2562,4931,3904,3798,4252,3648,4202,2671,2713,6224,2911,678,4181,4570,2923,3855]),(96690,[2303,1722,3399,3812,5573,3556,2718,3018,3636,3359,2612,3947,5370,4224,4493,4548,4974,1569,3856,1691,3615,3997,3367,3321,5138,6872]),(115769,[3161,4377,6627,5009,2235,6302,5784,4807,5023,4181,6059,5641,6309,3164,2073,5087,3946,4795,4951,3414,4039,3748,3024,2938,4198,4877]),(92777,[2990,6081,1459,4450,4041,4987,4874,1729,1419,4850,4897,4579,2845,4164,3165,2301,1859,3933,2639,2148,4781,3198,3807,2958,3975,4648])]
private def n0_8 : LNR := [(94802,[3855,3093,3557,3888,2659,3520,3929,3139,2306,4813,3652,4110,3286,3196,3841,4502,3584,4273,4263,3713,3278,3422,4322,3371,4092,3138]),(109523,[4536,4521,6721,4353,4927,4424,2335,5831,1292,3636,3744,3133,3316,4692,5726,3772,5361,4283,2989,4194,3495,2779,3812,5412,5639,4600]),(96119,[4853,3382,2729,3459,4832,6373,3532,2848,3483,3252,2729,1246,5452,3247,2822,3322,2188,6305,5271,4846,3025,3753,2373,3762,2481,4554]),(100712,[4901,3413,2781,4296,1533,2994,4403,3537,5808,5719,3781,2603,4541,5965,4916,2009,2595,4116,1404,3708,3908,5470,2745,4233,6341,2992]),(98542,[5220,2279,2938,4379,3290,5843,4723,4295,5003,3633,3513,1139,1483,3205,3245,4768,4416,2276,3735,2854,6832,2643,4828,6107,2921,2974]),(98608,[3061,3409,3909,4848,4614,1255,4498,3886,3466,3779,3484,5154,2819,2959,0,1438,5864,5192,4294,4551,3303,5616,3636,6223,3078,4272])]
private def n0_9 : LNR := [(92132,[3388,3086,3952,3002,3074,3514,3654,3200,2473,4285,4720,3681,3183,3381,3196,3891,3608,3290,4324,3775,3264,3830,3492,3300,4653,2916]),(97042,[4420,4503,2595,2716,2859,4786,4367,4503,2477,1323,2437,4763,5096,3108,4131,4361,5980,4856,2420,2941,4895,5135,4767,2387,3782,1434]),(103916,[4105,3028,2588,1849,6109,3614,1105,5095,5401,5927,4419,6039,1680,3543,4837,5311,3322,4681,4001,5376,4555,4352,3921,2659,2460,3939]),(96167,[2731,1121,3240,2882,4217,2489,2956,3439,4129,2252,3895,3078,5476,4570,4010,4560,4814,3252,4204,1183,3484,4140,5042,3438,4276,7289]),(108791,[3113,3650,5382,4910,4247,4546,4137,6586,1765,3473,5269,3245,3295,4354,7434,1907,4973,4981,3762,4737,2535,2262,4043,5182,4676,4327])]
private def n0_10 : LNR := [(93831,[3635,2981,4010,4092,2396,3436,3090,2563,2862,3725,4488,3585,3272,3411,3499,4534,3279,3777,4071,4110,3529,4229,3910,3560,4442,3345]),(95045,[4667,3985,2670,1856,2957,5216,4628,4704,1768,1246,2942,5611,4903,4563,3278,4058,5566,2703,2613,3555,4650,5138,4183,2458,3481,1646]),(90032,[2696,4008,3962,3225,3331,3322,2595,1674,6905,1768,4877,4504,4562,2928,3896,1829,4756,3276,2695,5224,2480,546,4362,4894,2855,2862]),(96114,[2003,1190,3796,2947,5353,2064,4377,2741,4281,3560,3387,3092,5745,2965,5145,4313,4961,3691,3797,997,4404,3595,3219,2967,5398,6126])]
private def n0_11 : LNR := [(96168,[2928,3542,4493,4326,2794,3955,2475,3639,2906,3781,3605,3044,3643,3789,3221,4832,3332,4314,3322,4030,4293,4114,4404,3970,3787,3629]),(111573,[5772,4405,5388,3744,3690,3040,4234,2129,5105,5822,4583,2468,5583,6273,5108,1935,2948,2351,3506,4847,4740,7292,5497,3501,5103,2509]),(91343,[3597,4943,3730,2147,2114,3930,3361,936,5726,3017,3577,3778,3251,2235,3944,3344,5810,3316,2484,5666,2063,1112,5529,3267,4275,4191])]
private def n0_12 : LNR := [(93838,[4128,3701,3958,2309,3592,3332,4196,3714,3409,3923,4485,3957,3117,3917,3627,4154,3296,3060,4398,3091,2747,3758,2681,4249,3936,3103]),(93695,[4534,3919,2030,3642,3060,4167,4041,5115,2029,2479,2579,5083,5577,5256,3220,4874,6253,2905,1699,3700,3302,4524,4215,2142,2227,1123])]
private def n0_13 : LNR := [(91672,[3677,3154,4463,3887,3254,3376,2915,3320,3669,2850,4584,3822,3369,3641,3833,4287,2557,3783,3106,3100,2888,4081,3380,4266,3068,3342])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 3072 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 9437184 3783 372088314 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 9437184 3783 372088314 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 9437184 3783 372088314 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,5,7,8,9,11,12,13,15,20]
private def cSh1 : LNN := [[11,0,1,1,0,2,4,5,6,8,9,10,7,2],[0,11,0,1,1,6,3,4,5,7,8,9,8,3],[1,0,11,0,1,5,2,3,4,11,7,8,9,4],[1,1,0,11,0,4,6,2,3,10,11,7,10,5],[0,1,1,0,11,3,5,6,2,9,10,11,11,6],[2,6,5,4,3,11,1,1,0,3,4,5,7,7],[4,3,2,6,5,1,11,0,1,6,2,3,10,9],[5,4,3,2,6,1,0,11,0,5,6,2,9,10],[6,5,4,3,2,0,1,0,11,4,5,6,8,11],[8,7,11,10,9,3,6,5,4,11,0,1,6,11],[9,8,7,11,10,4,2,6,5,0,11,0,5,10],[10,9,8,7,11,5,3,2,6,1,0,11,4,9],[7,8,9,10,11,7,10,9,8,6,5,4,11,2],[2,3,4,5,6,7,9,10,11,11,10,9,2,11]]
private def cU1 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(3,9,11,20000),(2,9,11,20000),(5,12,13,20000),(5,12,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(8,9,12,20000),(8,9,12,20000),(5,12,13,20000),(1,9,12,20000),(2,10,12,20000),(3,11,12,20000),(3,11,12,20000),(2,10,12,20000),(1,9,12,20000),(5,12,13,20000),(2,9,11,20000),(2,9,11,20000),(8,9,12,20000),(1,9,12,20000),(1,9,12,20000),(8,9,12,20000),(7,10,12,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(3,9,11,20000),(3,9,11,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000)],[(3,9,11,20000),(4,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,9,13,20000),(6,11,13,20000),(5,9,13,20000),(6,11,13,20000),(8,10,12,20000),(8,10,12,20000),(5,9,12,20000),(5,9,12,20000),(3,9,11,20000),(3,9,11,20000),(5,9,13,20000),(5,9,12,20000),(5,9,12,20000),(5,9,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(4,9,11,20000),(4,9,11,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000)],[(4,9,11,20000),(4,9,11,20000),(6,7,11,20000),(6,7,11,20000),(6,7,11,20000),(6,7,11,20000),(8,11,12,20000),(8,9,13,20000),(8,9,13,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(4,9,11,20000),(4,9,11,20000),(8,9,13,20000),(8,9,13,20000)],[(8,10,13,20000),(8,10,13,20000),(8,10,13,20000),(8,10,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(264150,[11269,9412,7104,10943,6486,10972,13200,10157,11405,8295,10967,10675,9041,10305,8973,11806,10963,8352,8743,12320,10471,9885,11942,10071,10173,10220]),(277392,[5834,11174,13725,7022,11612,3408,9124,6346,13827,6375,8069,7448,11577,9604,10699,15821,7767,13998,13415,14527,12724,11381,13708,12437,13181,12589]),(255856,[14363,12651,12889,13943,6829,8059,8762,2286,9802,8978,6583,13935,14623,10970,10970,7929,11244,4515,11608,5492,14676,14920,7599,6771,8325,7134]),(257319,[15231,15486,9653,12304,9060,7925,10377,3696,8464,5710,3606,12682,15039,11558,12426,7000,11825,4738,11213,5923,12174,13110,5946,11264,9161,11748]),(260090,[3328,11944,12566,7553,10207,3080,8068,5481,14961,4364,10182,7142,9369,8307,9766,13533,7829,13931,11956,11647,13433,10863,12944,12124,14024,11488]),(231258,[5758,5610,5508,1795,11304,8588,10158,6334,1760,12401,12213,13329,11670,7913,10339,10840,9564,5425,9493,8375,7171,9469,11189,7698,12090,15264]),(244284,[13385,5441,14610,4648,9347,11583,15092,9728,10070,5945,10654,5795,6949,15111,16612,7580,6411,11575,9591,5976,10643,3940,8854,9402,5959,9383]),(254070,[2888,6400,8847,12416,7966,16151,7976,13203,11521,11159,9616,3952,12756,11309,8040,7851,12219,8808,13132,9616,14723,11840,5156,5853,6592,14080]),(280713,[14723,8912,7485,9785,13276,8213,8881,14098,4703,7690,16755,8355,15945,12325,8604,7682,11862,16842,9555,10899,12387,12973,11596,10185,11414,5568]),(258959,[11943,10599,14043,11296,8420,7855,16108,12087,5656,13176,6295,10051,3040,5144,4326,11723,12945,16472,9731,5634,7330,15256,6885,10233,10043,12668]),(256935,[13833,9305,11111,8110,9743,12169,5983,14681,16013,6229,9305,15358,11748,5774,6438,8972,10746,10492,15711,7868,3500,5080,7777,8370,11026,11593]),(270078,[8120,10723,8158,8193,18629,15721,15145,7636,14523,13261,6194,10237,11547,8447,10353,6558,12035,10925,5936,8207,10311,7219,12871,8181,15886,5062]),(243978,[7986,10482,6743,11857,8615,1833,8940,16851,15001,16476,9844,10535,11658,9857,12098,12170,1843,7119,4090,9245,7404,11233,5019,12907,7692,6480]),(250613,[7580,8365,8803,1086,9245,12043,6793,4445,3664,15856,14176,16950,12510,8363,8380,14297,9700,9719,6869,11424,10477,9240,9291,10957,5918,14462])]
private def n1_1 : LNR := [(257518,[11368,10002,6764,9536,6079,11861,10000,8117,11542,9481,10301,9587,9465,11177,8013,11748,11539,9028,8046,12361,9401,10026,10195,11362,10675,9844]),(279272,[8233,9951,11510,5735,12211,4812,10243,7027,15915,4657,9557,9119,7519,8358,11545,13900,7604,11566,17181,13128,16372,11607,10424,14009,13021,14068]),(268988,[13472,13262,13691,11985,9114,9965,10535,8760,7122,5242,5089,15140,16240,11826,11470,8308,10625,3345,9134,6256,12127,15597,5895,12274,13529,8985]),(249381,[13227,15960,14162,12740,8515,7050,8763,3910,8464,6690,4833,13597,15490,10248,10157,7841,12260,4198,7428,5765,12248,12786,7468,8791,7236,9554]),(259436,[13162,12092,4735,8973,14905,7274,7940,12696,6346,6341,17723,4873,14055,9235,7372,4120,11681,14094,10011,12166,10088,14821,10910,10770,8023,5030]),(291685,[10491,10420,13819,15504,10994,7664,7715,11028,8998,14410,14753,8305,9464,11827,14666,8973,15288,6085,9509,8135,7033,5219,16106,16702,14228,14349]),(239299,[11021,8270,13203,5978,7418,10751,17667,8846,9805,5435,12028,5323,7174,13148,15936,9282,7781,9674,9911,6741,9317,3794,8767,11328,3321,7380]),(266413,[1855,7015,10854,12597,6336,15096,7471,12078,12468,14508,10721,5636,14358,12216,8289,10616,12453,9948,14293,5593,14124,13246,10515,7626,5166,11335]),(254689,[12248,9092,6602,10544,8736,2401,7560,15902,14382,17723,9709,11203,10484,10347,13941,13368,1596,8907,2841,9362,12280,11836,6636,8539,8668,9782]),(256488,[10941,11880,12280,10664,6160,7924,16037,13455,2964,12721,6871,8647,3817,5423,5142,10888,12526,15135,10049,7758,9852,11906,6736,10505,12568,13639]),(254652,[13380,10076,11908,10809,6767,11705,6515,12043,15389,6520,11845,13955,12815,2176,9225,8712,8892,11900,14362,8232,2681,6209,10568,5487,10464,12017]),(248522,[9983,8443,12455,13728,10645,6702,14832,9198,7285,12046,5277,11190,1649,11423,1492,11350,12550,18920,7779,6609,5824,13473,5881,7716,8481,13591]),(280715,[12309,8505,12707,17175,13594,9948,5221,7215,9186,14674,15496,8293,3479,11855,15636,8818,16213,6250,12100,10494,8363,7433,8555,11655,13539,12002])]
private def n1_2 : LNR := [(264115,[11647,6951,11001,9504,7892,12994,9797,10959,11041,8798,9822,10398,8649,10085,10079,10520,10501,9460,6546,12809,11033,12405,11179,9945,10317,9783]),(271330,[6392,12320,14227,7446,11196,5989,9164,5008,14342,6550,11023,5290,10483,7227,8885,12535,4892,11710,13822,11725,13474,14388,14969,11807,12937,13529]),(259403,[12977,14077,11197,13024,6423,9138,9899,3845,8868,5849,5908,15954,14659,12435,11998,7901,10730,5791,9950,4873,12081,14572,6644,12388,10321,7901]),(255308,[1447,8620,7172,13953,5975,12793,7464,13646,11074,9495,9004,6041,12831,11807,8818,10234,14593,10321,12665,7910,15022,8753,10039,8097,3523,14011]),(233566,[4932,3548,4496,5945,12457,10196,10492,5149,4017,9633,14783,17239,9783,7034,10754,12462,7962,8067,8439,7914,7332,9753,8883,9381,10002,12913]),(280662,[8522,10109,15052,17926,13869,9638,7782,11363,7835,11881,13868,8483,6703,9541,15693,6757,13047,6330,8817,10703,7922,6693,9494,13777,15818,13039]),(224583,[12784,8776,11403,5150,6965,12218,13310,7082,9246,7154,12683,2933,6425,12322,13730,6302,6333,11058,8692,4723,8440,3868,6881,12002,6140,7963]),(248899,[11396,13217,8092,12835,12973,13992,5267,12202,3563,7844,6966,10018,4788,14035,5724,11861,3038,9255,11677,7902,11100,7227,15649,8715,11361,8202]),(246631,[11162,10095,5898,9830,10516,2528,10606,16143,14072,16741,7884,8375,11390,9325,11082,10400,2885,4894,4991,9533,9730,11763,7406,10895,8633,9854]),(262527,[11380,10813,14478,11136,11171,6310,16304,11391,6606,13370,7620,11871,2988,7575,1114,11363,14379,16291,9107,7072,8063,13888,6599,10662,8305,12671]),(262476,[16184,10627,11318,9866,6498,12271,5776,12036,14962,7947,8948,12375,14931,4680,8760,11565,10442,12089,15116,9818,78,5779,9813,8529,10125,11943]),(239869,[11607,12237,15618,2331,7608,11528,15238,10983,8746,7216,12482,4181,7641,16424,13500,8987,7342,8128,9994,8646,7149,4619,4359,7265,6677,9363])]
private def n1_3 : LNR := [(260575,[11049,9935,8772,9321,8038,11529,9985,10586,12012,8138,9459,10754,7690,10664,10369,8450,10786,9884,7391,13619,8655,12519,11740,10935,8419,9876]),(268825,[4553,12633,12934,7448,10652,4283,9325,6533,14395,4869,9694,6397,10125,10236,9157,13463,7309,12878,11519,12981,12568,11618,12344,10574,16705,13632]),(245345,[13869,8998,13303,4207,8344,10961,13210,7351,10521,8997,12376,4809,8376,16751,13471,9713,7192,11338,9483,4284,7597,4178,8963,12053,4802,10198]),(272322,[14275,8377,8253,10147,13328,7515,8596,12039,5301,8775,17212,7409,15281,9391,8806,6258,12031,16121,9630,12203,14633,13168,9824,8830,9607,5312]),(229109,[6054,6912,5772,4889,10677,9924,8471,4553,2994,11444,12953,12847,12288,5600,10188,11583,9680,6829,5789,9666,6174,9794,11588,8236,8381,15823]),(297590,[9790,12959,13823,16587,11456,11013,7685,9854,8337,13908,16436,9448,6710,12285,13828,11773,16028,6940,7854,11313,9817,6448,10733,15017,14600,12948]),(265233,[6548,12330,6579,8183,17062,13899,14288,7690,15939,13186,6830,11382,10159,5875,11363,9238,13217,12209,7828,4775,9481,8659,12746,10598,12069,3100]),(234612,[8685,13203,7941,11808,11853,12557,3166,12302,4036,7957,7414,11304,3737,13728,7396,9566,3071,9624,10527,9160,13129,6945,11757,6587,10963,6196]),(239827,[11127,10093,7068,10042,8283,2559,9147,15310,14531,17675,10534,7750,10300,7540,10782,11116,3271,6109,4286,8902,10121,11270,5636,8273,9213,8889]),(267636,[7524,9999,5641,10297,15769,16575,15158,5331,15131,13579,7094,11468,10887,8622,8567,8559,10119,11615,8552,10678,11522,5346,9162,11755,15069,3617]),(266504,[1937,5745,7274,14198,7472,15535,9590,15050,11845,9013,7134,7494,14067,12431,10444,9730,11229,11159,12499,8927,14023,9961,6728,9681,7473,15865])]
private def n1_4 : LNR := [(259791,[10189,8848,9276,10458,8483,11018,11032,10689,11991,8432,10295,10613,8640,10160,8142,9592,11031,7684,6902,13077,9184,11589,12990,11508,8579,9389]),(278011,[9532,11075,11173,15255,11253,10293,5120,9073,8985,12671,14827,8486,4186,9725,18442,9766,15728,7900,8764,12319,8696,7488,8200,12343,14845,11866]),(273372,[1502,10663,7438,12371,7799,14523,10070,14525,11438,10937,10350,8018,12537,12763,10341,7981,11994,11197,14977,8668,14272,11892,8060,10264,4047,14745]),(264764,[12869,7724,6017,13109,12223,6031,11107,10941,5705,7984,15273,7890,16240,8745,10653,7194,11233,15690,10748,14826,11751,11259,9133,8016,8951,3452]),(239013,[5592,4949,6875,5262,11434,10298,10647,4065,3256,11893,14424,15810,12097,6058,10730,12476,7337,6722,10825,9074,7029,10622,11287,9525,7100,13626]),(249025,[12078,7797,11665,9633,6697,9956,5980,14141,15355,7853,12185,16969,10759,4277,6344,6584,9381,10732,13907,7229,6540,3862,9414,6552,12252,10883]),(269888,[9412,13062,7464,6596,16848,15407,14724,7917,14168,13210,6523,9698,10747,7528,10449,9412,13523,11203,6711,8275,13870,6060,12037,5375,12487,7182]),(249419,[11961,12044,8621,15618,12251,13524,5185,11460,3775,8359,6900,10254,4808,12383,8852,11509,746,10894,10425,8519,12403,7482,16754,6430,8497,9765]),(242661,[10660,14098,8178,11247,13752,12509,4639,13269,3524,8449,6571,9734,4174,13117,6344,14141,4348,5643,14986,9293,9253,8460,13808,8366,9848,4250]),(274311,[14260,8722,8484,11441,11994,7635,11867,12651,3562,8201,15516,6623,17772,8818,6765,7807,12017,14150,10307,12807,14289,10595,9402,12595,11982,4049])]
private def n1_5 : LNR := [(264615,[11230,9498,11813,8742,7245,10026,11475,11777,10300,9896,9625,10750,8115,11015,9337,8953,11545,8125,9072,13140,9669,11834,13473,8712,9293,9955]),(245817,[13676,13023,11642,13630,7762,7863,7291,2327,8881,6214,4654,14678,13400,10026,11538,7362,12510,8418,5273,6665,14863,11575,7620,7675,6954,10297]),(246565,[13470,13178,12201,12552,8796,7427,7252,4518,9116,4821,5061,13429,13549,12026,10756,10087,13490,4901,7561,4118,11019,14201,6503,7419,10014,9100]),(256266,[6090,10223,15294,6713,11903,4074,8175,6737,14229,4981,8384,4238,11253,6713,7869,15313,9147,9472,10637,14032,14124,9127,10780,11864,14226,10668]),(288089,[11025,10600,12254,18578,13203,8923,7127,6372,11141,14649,15807,8348,4805,13605,13323,10626,15634,8700,11159,10448,5380,8865,9997,12088,13211,12221]),(231640,[11351,6409,13880,5595,7041,11101,12521,9306,9748,6507,11593,5824,7768,14507,13478,12279,7898,10707,7429,3963,6414,3861,8461,12672,5949,5378]),(247634,[3587,2568,10122,11143,6556,14054,4631,11383,11956,14159,6671,4835,12711,10522,8479,8382,14003,9459,14894,5996,12589,13843,8971,10357,5741,10022]),(269756,[12352,12438,6670,8996,6535,7085,9379,12307,13756,19902,11869,11662,12463,11516,11069,13030,1902,9759,5906,12002,12308,11561,5521,10588,7710,11470]),(262536,[10382,10283,6310,10548,9382,2657,9788,17338,14742,15379,11283,12515,10038,12397,12066,13892,2369,9213,3597,8849,9770,12304,6476,11248,9926,9784])]
private def n1_6 : LNR := [(253576,[9785,9195,9398,8823,8713,10631,10209,11593,11084,8417,9417,11032,7452,8645,10074,7957,11125,7047,8692,13248,9907,11535,11774,11511,8656,7656]),(257349,[4846,11501,13871,7405,11748,3737,8597,5761,13354,4115,8313,5663,8004,7015,9948,13302,7648,12690,13387,13245,12400,12718,12634,8696,14147,12604]),(253057,[13374,14026,10328,12866,10937,6539,8113,6565,8849,5447,3890,13012,13679,9797,15280,9903,13893,5152,7816,3547,12337,13810,8132,7772,7654,10339]),(261605,[13538,9247,5422,10769,14004,4440,10287,12082,5596,6966,14423,7149,15228,12700,8223,6618,13748,15171,9018,14888,10393,8956,10155,6588,9805,6191]),(245019,[7322,4776,8195,3494,13706,10372,9779,6895,2128,13114,9954,14655,12645,8595,10454,13199,9886,5560,10262,10943,6389,10976,10712,7724,8612,14672]),(281782,[8188,10841,14620,17696,13717,9301,6498,9085,9404,14903,15173,8800,6119,11333,15870,7665,14198,5982,9511,12020,6518,7312,7742,12242,14574,12470]),(265912,[8677,11198,6163,7507,11870,16998,13099,7114,13681,13814,5736,8423,13903,9703,8192,8468,12914,10912,5096,6956,9631,7684,12727,9958,18891,6597]),(274668,[14366,10695,13852,10326,5411,14142,7330,13751,15099,7977,14033,15718,12499,4015,8947,11519,8900,13220,13844,9113,5241,7344,10826,4922,10470,11108])]
private def n1_7 : LNR := [(265721,[10786,9324,9533,9392,8244,11466,11374,11302,10462,9019,9373,10527,8173,11169,9245,10233,11902,8052,9276,13660,8436,12695,12055,10507,10180,9336]),(259909,[4858,10458,12747,7863,10566,4206,9181,5061,14184,4335,8705,6438,9756,8488,9439,13284,5510,13599,13573,12545,12546,11103,10101,13610,16011,11742]),(262553,[2066,8741,5687,14199,8285,13150,9285,11387,12308,11572,7772,5777,14117,12237,8510,9874,14060,9977,15488,9106,11940,10138,8132,12517,2454,13774]),(261915,[12525,7339,5436,10462,12865,4943,7713,12234,6266,7740,15171,9084,15673,11425,10168,6275,12972,16946,9753,12501,9731,12286,8391,10264,9814,3938]),(238629,[5892,5695,6166,4187,13382,11161,10354,5173,2910,11404,14314,15491,10727,5403,9925,15204,9476,6415,8876,9330,7749,9981,10018,9051,7410,12935]),(255922,[13864,10419,13024,7378,8365,10585,5668,13661,16116,7373,11489,17358,11679,6383,3984,6351,10712,9900,12481,11349,8310,1733,8687,7661,8496,12896]),(273365,[7265,11289,7512,6953,14302,13119,13274,6926,15189,15856,7245,12550,11597,12955,11238,5335,11979,12406,8088,6903,11590,7510,15355,6025,15042,5862])]
private def n1_8 : LNR := [(254020,[10288,7957,7796,9623,6384,10097,10854,11149,10764,8062,9960,10050,6750,9969,10520,10105,11326,8538,8802,11275,9904,11950,12676,8408,11330,9483]),(234293,[7535,12100,13437,3345,6615,9538,14837,11277,8720,6066,11184,6641,7352,17554,15132,8823,8784,11132,9087,7422,6220,2828,4954,9023,6768,7919]),(255427,[3326,4559,7644,15977,9350,12839,9994,11246,12353,10299,7872,5312,13893,14823,5411,8345,12135,11216,11774,7781,11125,10583,8425,7592,5637,15916]),(271373,[13977,6967,7448,10708,13975,8682,7905,13112,5133,7504,12247,6094,16357,12433,12025,10397,12416,17879,9264,13225,6018,14241,8497,8378,11145,5346]),(260367,[11874,12849,13384,10898,7322,7629,17732,12559,4319,13942,6916,9602,4860,3501,2947,11550,13021,14015,11472,8766,11193,11549,5706,11857,9639,11265]),(239547,[10416,12572,9137,13018,14433,14495,4210,11578,4326,7278,7861,11899,3948,13414,3796,11322,1588,6909,13001,10571,12084,7470,12510,7904,8407,5400])]
private def n1_9 : LNR := [(264774,[9971,7866,12588,10682,10472,11986,11666,11581,10514,9262,10085,10531,8865,9013,10527,8996,9012,8080,9766,14226,9846,11695,10763,10876,8097,7808]),(249699,[4518,10197,14288,7590,9053,5728,6010,4670,13434,6469,5785,5687,10965,7576,10131,10512,6011,15337,8926,14879,10662,10301,11469,11653,14934,12914]),(262307,[13922,14838,12402,14850,7232,9160,11423,2908,8704,5080,5765,15914,16378,11813,11274,8981,9991,3656,10029,6184,14131,14214,5075,10250,10425,7708]),(274469,[16120,8409,7041,8592,13845,5641,8744,13413,5121,8288,15054,6989,16478,12518,8653,7484,14600,15152,9526,12549,13058,11524,11132,8808,9879,5851]),(236783,[12636,16075,5637,10557,11326,15241,4207,10275,4994,9178,9304,4753,4747,8943,5829,8295,3146,7054,12229,7718,10921,11315,13087,10869,9074,9373])]
private def n1_10 : LNR := [(255581,[11445,8829,9637,10654,7454,10774,10821,9174,10830,9565,9166,10041,8051,9189,8875,10051,11320,7990,9491,14669,9286,10759,12052,9690,8079,7689]),(275396,[6122,11021,14722,6628,12921,5966,7548,6361,13353,6437,7103,6655,11717,9476,9006,15557,6619,13515,13793,16496,13379,10041,10623,15495,12744,12098]),(268062,[1109,5678,12923,13182,5298,15480,9409,12893,12376,12222,12292,6418,14172,12013,7866,10091,11569,8274,15894,7590,14700,13704,7742,7502,6691,10974]),(268977,[5446,12110,6213,9392,15335,14529,16094,8332,14329,13510,8210,12341,9233,6790,13331,9485,12329,12451,8632,8384,12674,5493,9861,8525,13468,2480])]
private def n1_11 : LNR := [(256294,[9644,11951,6439,8648,6686,9952,9638,9401,10411,10558,8513,11063,7429,11557,10253,10181,11727,9565,11214,12676,8109,10615,10736,10185,10687,8456]),(250545,[14124,6566,9941,2577,9078,10614,16986,9730,11898,3731,12433,5837,6375,15959,15037,8123,8215,9032,13133,5755,10656,5715,5978,12633,8064,12355]),(269182,[14770,10201,12372,10357,4895,9084,9005,15861,12516,9022,10320,13433,14526,4114,8991,7341,10502,10670,13529,8093,5587,3182,16523,9419,11005,13864])]
private def n1_12 : LNR := [(266862,[10139,9657,11346,9746,10567,11187,10266,11762,10235,10557,7889,10631,8335,8952,13410,6278,9436,10677,9740,12244,9842,12383,12537,9447,9038,10561]),(225457,[4382,4768,6862,5792,11350,7532,10352,4649,1790,11146,12382,13630,12120,3684,11795,12833,7777,6769,8922,8807,5617,9661,13624,9540,7417,12256])]
private def n1_13 : LNR := [(261312,[8883,11052,10372,10276,9648,10749,10046,9617,11006,9561,8374,10444,10274,10610,9696,8394,10595,9848,9390,14394,6007,11925,10285,12668,8518,8680])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9951 2574582426 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9951 2574582426 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9951 2574582426 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,4,6,7,8,9,10,11,12,15,20]
private def cSh2 : LNN := [[11,0,1,1,0,3,4,5,6,7,8,9,7,2],[0,11,0,1,1,2,3,4,5,11,7,8,8,3],[1,0,11,0,1,6,2,3,4,10,11,7,9,4],[1,1,0,11,0,5,6,2,3,9,10,11,10,5],[0,1,1,0,11,4,5,6,2,8,9,10,11,6],[3,2,6,5,4,11,0,1,1,6,2,3,11,8],[4,3,2,6,5,0,11,0,1,5,6,2,10,9],[5,4,3,2,6,1,0,11,0,4,5,6,9,10],[6,5,4,3,2,1,1,0,11,3,4,5,8,11],[7,11,10,9,8,6,5,4,3,11,0,1,2,7],[8,7,11,10,9,2,6,5,4,0,11,0,6,11],[9,8,7,11,10,3,2,6,5,1,0,11,5,10],[7,8,9,10,11,11,10,9,8,2,6,5,11,2],[2,3,4,5,6,8,9,10,11,7,11,10,2,11]]
private def cU2 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(9,12,13,20000),(9,12,13,20000),(2,9,11,20000),(2,9,11,20000),(9,12,13,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(9,12,13,20000),(1,10,12,20000),(1,10,12,20000),(3,9,11,20000),(3,9,11,20000),(2,11,12,20000),(2,11,12,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,11,13,20000),(8,9,13,20000),(8,9,13,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(9,10,13,20000),(9,10,13,20000),(4,9,11,20000),(4,9,11,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(5,11,13,20000),(3,9,11,20000),(3,9,11,20000),(8,9,13,20000),(9,10,13,20000),(9,10,13,20000),(8,9,13,20000)],[(4,9,11,20000),(4,9,11,20000),(7,9,13,20000),(8,10,13,20000),(8,10,13,20000),(7,9,13,20000),(9,11,13,20000),(9,11,13,20000),(7,12,12,20000),(4,10,12,20000),(4,10,12,20000),(7,12,12,20000),(4,9,11,20000),(4,9,11,20000),(7,9,13,20000),(9,11,13,20000),(9,11,13,20000),(7,9,13,20000),(8,10,13,20000),(4,10,12,20000),(4,10,12,20000),(8,10,13,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(73549,[2908,2363,2420,2699,2847,2799,2445,3521,2757,2639,2669,3309,2545,2762,2166,2937,3950,2478,2931,2929,3442,2855,2968,2859,2543,2808]),(72104,[4740,2008,2364,3853,3144,2608,3242,3519,3612,2551,2367,2887,3397,3089,1606,2955,1408,3441,2703,3129,1320,2772,2283,3356,1488,2262]),(67398,[3326,1642,2587,1952,1354,3364,3568,2380,3637,1932,3050,2017,1810,2487,4175,3511,3383,2811,2161,2217,2000,2495,2044,1129,2606,3760]),(68110,[3256,1035,2169,2538,1634,2938,3233,2148,3841,1929,3035,3047,2177,2090,4512,3069,3393,3458,1823,2230,2307,2808,2175,1004,2951,3310]),(72257,[4537,2667,2534,3201,3498,2813,3053,4221,3762,2254,2029,2620,3197,2964,1738,3217,1062,3339,2857,3448,1598,2974,1914,2848,1498,2414]),(77119,[1600,3246,3568,3338,3305,2249,3247,3826,3505,5067,3979,2952,2453,3841,3094,3312,3161,3184,2631,1684,2119,2356,3086,1923,2498,1895]),(69706,[3352,2584,3348,1788,3300,3076,2289,3467,1347,1532,3196,2663,1696,2860,3265,3329,1896,2627,1658,2449,2456,2650,4173,3270,4307,1128]),(73639,[1833,2320,1431,1323,3319,3683,2837,1731,3244,4068,2176,2252,2851,3346,2737,3802,2643,2685,2823,4276,2014,2297,3071,3912,3295,3670]),(67309,[1908,2158,3538,2100,2224,3325,3179,1975,2408,2953,2527,2850,3515,1988,744,2513,1549,2851,2902,1684,3153,3417,4530,1680,2105,3533]),(76275,[2224,2969,2914,3504,3300,3451,1970,3202,1426,2732,3991,3365,3175,1985,3806,3200,2230,1888,4858,2136,1959,4113,1731,3220,2670,4256]),(66899,[1440,2556,2970,4507,3434,2702,3454,2255,2301,1767,4144,2057,1621,2166,1375,1306,2827,3024,2501,3986,3011,995,1663,2557,3605,2675]),(69439,[4099,4144,2481,2145,3063,3385,2344,2374,3040,3958,2352,1622,3949,853,2608,2257,3526,2478,2524,1070,3380,1926,1538,3125,3234,1964]),(79957,[2911,1824,3554,3543,3237,4055,3347,3697,1027,3471,3081,3264,2999,2175,4605,1432,2561,2689,4025,2775,2533,4308,2134,3670,3220,3820]),(71329,[3024,3244,3669,3629,1720,1458,1998,1836,3603,3107,3164,2102,2465,2252,3579,3018,2456,751,2605,4144,3442,3586,3047,3507,1755,2168])]
private def n2_1 : LNR := [(73665,[2919,2440,2253,2796,3205,2970,2723,3502,3029,2595,2646,3269,2642,2698,2449,2641,3818,2046,2695,2776,3091,2623,3355,2746,2711,3027]),(70905,[4778,2341,2364,3492,3427,2821,2552,3644,3222,2618,2139,2786,2729,3220,1705,3247,1353,3299,3121,3742,1222,2879,2274,2479,1354,2097]),(68460,[3706,1563,2324,2069,1125,3154,2748,2081,3612,2305,3557,3001,2237,2460,4083,3270,2953,3020,1977,2468,2569,2699,1917,589,3163,3810]),(70116,[3168,1681,2381,1919,1563,2380,3425,2413,4307,1760,3720,2628,1758,2077,4072,3026,3486,3935,2360,1989,2277,3799,2137,1497,2692,3666]),(70269,[2192,3320,2646,4070,1660,1546,2417,2587,2936,3246,2577,1962,3128,1522,3717,3262,2143,1619,1388,4138,3679,3217,3856,3044,2013,2384]),(77388,[1787,3212,3745,3007,3091,2661,3172,3861,3055,5003,3792,2989,2539,4704,2907,3615,2744,2825,2415,2074,3177,2670,2539,1576,2361,1867]),(71889,[3329,3059,3449,2122,3291,3716,1840,3145,1968,1639,2824,3009,1163,2562,3160,3780,1687,3226,2177,2387,2818,2449,3969,3319,4329,1472]),(74314,[1865,2261,1876,946,3707,3230,3081,1765,3170,3875,2461,1902,2645,3228,2903,3907,2490,2959,3141,3990,2259,2323,2848,4371,2940,4171]),(71934,[1815,4806,2604,1788,2217,2386,3595,2569,1799,1607,2715,4506,3734,2590,2991,2438,3974,3939,2749,3557,1582,2461,2579,3132,1575,2226]),(77417,[2238,2340,3546,4188,2584,4546,3090,3725,1145,3193,2732,3290,3183,1881,4274,2454,2518,1976,3636,2281,2369,4321,1391,3774,2968,3774]),(62954,[2003,2473,3487,3523,3575,2520,2007,2464,1778,2314,3537,1288,1350,2610,1614,554,3119,3173,1803,3414,2520,1529,1647,2519,2674,3459]),(67194,[1647,2425,3078,4116,3952,2258,3404,2493,2219,1865,3919,2150,1505,2108,1921,1508,2357,3083,2930,4091,3770,814,1358,2124,3215,2884]),(72293,[1253,3354,3178,3057,2919,1922,3525,3923,3432,4957,3245,3219,1963,4278,2962,2850,2631,2528,2546,1197,1967,2321,2378,2278,2685,1725])]
private def n2_2 : LNR := [(72571,[2726,2226,2288,2591,3378,2690,2677,3330,3023,2535,2705,3319,2283,2617,2730,2437,3741,2550,2843,2587,3293,3102,3064,2947,2307,2582]),(74215,[4847,2365,2207,3243,3332,2435,3341,3936,3792,2577,2432,3369,3435,2888,1525,2828,983,3481,2952,4072,1683,3161,2280,2665,2082,2304]),(70007,[3638,1689,2368,2259,1099,2476,4455,2685,3665,2186,3882,2097,2508,2067,3860,3508,3165,2880,1749,2003,2979,2299,2326,1415,2615,4134]),(66032,[2088,1730,3733,2811,3074,3716,3375,886,2082,3138,1558,3467,3247,2180,1132,2430,1861,2124,2915,2039,3117,2885,4127,1329,2303,2685]),(72067,[2073,3443,3048,4067,1825,2313,2291,1970,3939,3018,2524,2221,2447,1770,3635,3030,2347,1653,1995,4648,3750,3892,3043,3133,2496,1496]),(77997,[1953,4073,4100,2577,3589,2031,3121,3394,3876,4803,3329,3189,1805,4234,3654,3017,2268,3327,2833,1501,2733,2852,2406,2133,2558,2641]),(71819,[3765,3197,3040,1700,2865,2886,2739,3272,904,2066,3051,2247,1334,2856,3391,3436,2254,3406,2065,2627,2565,2486,4739,3369,4325,1234]),(70688,[1796,2544,2088,3378,2028,2230,1834,3699,2782,1588,1413,1381,4785,3777,3644,2204,2461,4091,3661,1668,3679,2054,3702,2517,2735,2949]),(73045,[2285,5530,1881,2251,2077,3293,3264,2020,2083,1635,2722,5227,3692,3167,2880,2564,3483,2995,2140,3266,1814,2238,2702,2812,1684,3340]),(80467,[3081,1889,3603,4259,2650,3889,2798,3166,1067,3527,3523,3318,3081,2363,4346,2052,2700,2554,4207,2496,1956,4333,2047,4052,3387,4123]),(72404,[4175,3959,2558,2292,3355,3630,2115,1821,3425,3823,3101,2183,4138,817,2252,2348,3699,2955,2944,1625,3189,2447,1268,3203,3736,1346]),(69819,[2926,2394,3483,1796,2713,3424,1577,3375,1603,1070,4236,2904,2546,3522,2836,3554,1736,2355,1422,2020,2746,2868,3507,3682,4189,1335])]
private def n2_3 : LNR := [(73857,[3033,2929,2279,2776,3119,2340,2642,3208,2934,2618,2459,3055,2059,2854,2205,3031,3699,2475,3115,2588,3196,3122,3061,2702,3084,3274]),(70134,[4519,1927,1985,4053,3013,2528,3283,3890,2905,2751,1851,2501,3191,3392,1523,2988,1985,3162,2312,3597,839,3025,2348,2867,1744,1955]),(73777,[2357,1752,1800,1048,3667,2812,2601,1314,3057,4067,2796,2673,2969,3717,3088,3595,2449,2711,2899,4048,2740,2045,2659,4263,2967,3683]),(67969,[2481,1758,4346,2395,2489,2714,3267,907,2547,3016,2096,3255,3322,2267,875,2404,2292,2674,3349,1952,2592,3398,4311,1987,2520,2755]),(69554,[2346,3358,3111,3369,1592,1287,2236,2632,3285,3036,2834,1692,2295,1555,3614,3223,2388,1627,2168,4023,3751,3707,3458,3430,1468,2069]),(75974,[1607,2968,4073,3119,3472,2303,2865,4164,3443,4887,3117,3234,2450,4001,3400,3295,2937,3134,2313,1665,2551,2106,2716,1868,2415,1871]),(69364,[3860,3934,2143,1939,3485,3990,2254,2889,2870,3850,2338,1884,4123,866,2568,1781,3322,2211,2288,1856,3553,2076,1960,2409,2720,2195]),(70300,[2298,2645,1508,3307,1371,2652,1899,3125,2527,2318,1917,1985,3742,4420,3584,1873,2057,3164,4694,2527,3595,1680,3558,2196,3044,2614]),(70271,[1841,4695,2360,2100,3129,2370,2972,2421,1609,1266,3514,4409,3726,2402,3112,3524,3308,2693,3177,3023,1527,2432,2206,2385,1382,2688]),(76518,[2338,3249,1790,3415,2267,2765,2986,2667,3549,1616,2299,1553,4639,4409,3892,2029,2581,3058,4387,2639,3375,2519,3963,2374,3609,2550]),(72071,[1634,1661,2172,1108,3531,3024,2264,2203,3784,3718,1772,3299,3000,2597,3037,3318,2273,2844,2479,3855,2656,1528,2680,4742,2870,4022])]
private def n2_4 : LNR := [(74895,[3114,2277,2612,2909,2904,2725,2225,3144,2577,2658,2563,3550,2638,3122,2408,3297,3417,2741,3039,2879,3754,2838,2840,2657,2825,3182]),(72628,[3461,3190,2947,1890,3067,3806,2330,3441,2183,1675,3888,3020,1106,2609,3147,2997,1672,2701,2124,2161,2705,2874,4340,3829,3859,1606]),(71783,[1761,1606,1761,1190,3850,2597,3177,1851,3417,3972,2345,2764,3024,2873,3044,3453,2275,2510,2514,3683,2380,1457,2769,4509,3257,3744]),(67982,[2134,2268,3846,2307,2997,3298,3546,1509,2306,2688,2084,2473,3771,2530,764,2641,2202,2221,2525,1975,2769,3755,4421,1357,2431,3164]),(71052,[2263,3473,2709,3705,2030,2190,1639,2161,3200,3216,2907,2353,2695,1901,3826,3053,2115,1569,1652,4442,3811,4087,3444,2782,1495,2334]),(66048,[2046,3074,2707,3944,3303,2940,1554,2085,1657,2521,3706,1631,935,2808,1726,1246,2948,4106,2385,3760,2521,2103,1877,1908,3141,3416]),(70329,[4197,3531,2703,1902,2764,3305,1447,2260,3298,3782,3546,2484,4038,923,2279,2464,3507,2556,3628,1892,3145,1779,1507,2863,3301,1228]),(72114,[1717,2930,1733,3555,2341,2336,1922,3192,3979,1263,2182,1768,4107,4025,3651,1800,2376,3545,4164,1640,3027,2091,3680,3368,2940,2782]),(71990,[2859,4996,2207,1896,2633,2323,3847,2026,1431,1578,2608,4581,3806,3195,3262,2247,3686,2755,1881,3364,2254,2393,2677,2672,1958,2855]),(66888,[2486,2199,3991,1485,2830,2614,3515,1605,2696,2920,1918,2941,2627,1926,921,1656,1832,2589,3826,2213,3015,3910,4180,1540,2644,2809])]
private def n2_5 : LNR := [(74501,[3017,2723,2673,2887,2892,2645,2691,3334,2939,2527,2214,3042,2631,3113,2195,3231,3842,2397,2468,2647,3421,2803,2974,2809,3128,3258]),(69574,[4330,2219,2080,3626,3292,2884,2856,3564,3158,2552,1748,2842,3013,3481,1620,3260,1251,3096,2440,3251,1455,3501,1472,2787,1889,1907]),(66145,[3374,1192,2646,1821,1721,2457,3136,2215,3767,1825,3112,2900,2158,2110,4256,3139,3288,2692,2526,2417,2171,2633,1859,795,2771,3164]),(66219,[2958,1505,2325,1920,1493,2745,3864,2577,3720,1874,3117,2746,1763,1895,4209,3010,3114,2682,2236,2243,2165,2796,1882,1073,3014,3293]),(69108,[2138,2155,3361,2771,2626,3030,4383,1212,2212,3012,2602,2383,3045,2156,899,2446,2453,2916,2887,1579,2498,3691,4755,2202,2523,3173]),(69667,[2255,3433,2842,3963,1537,1999,1427,2019,3453,3467,2468,2018,2853,1921,3524,2821,2568,2022,745,3871,3150,4080,3300,3366,2409,2156]),(77071,[2187,3371,3298,3144,3698,2222,3514,3414,3073,5009,3743,3238,2581,4654,3529,2589,2607,2457,2549,2001,2983,2490,2816,1299,2666,1939]),(71392,[2300,4352,3530,2592,1847,1824,3560,2109,1763,1994,2034,4844,3109,2710,3171,2861,3713,3752,2806,2984,1738,1564,2479,3647,1772,2337]),(64028,[1719,2814,2943,3750,4091,2310,2213,2595,2255,1528,3802,1355,1724,2309,1715,1347,2999,3360,1799,2863,2468,1482,1813,2760,2296,3718])]
private def n2_6 : LNR := [(75578,[3128,2830,2851,2778,3030,2683,2658,3208,3212,2311,2601,3249,2673,3217,2274,2733,3737,2142,2781,2861,3347,2990,2777,2948,3242,3317]),(69587,[4803,2133,1961,3477,2861,2091,3363,3799,2987,2679,1951,2882,3049,3317,1497,2828,1205,2835,3086,3561,1605,3026,1943,2798,1827,2023]),(66127,[3267,1364,2507,2084,1674,2269,3612,2365,3604,1680,3168,2741,2256,2025,4126,3836,3050,2458,2415,2351,2499,2243,1890,682,2867,3094]),(72999,[1803,1300,1611,1493,3699,3476,2843,1757,2931,3898,1905,2583,2654,3265,3090,4128,2755,3273,2240,3770,3058,2079,2712,4359,2623,3694]),(68631,[2337,2032,3398,2380,3232,3185,3295,709,2637,2977,2315,3155,3098,2590,1120,1726,2107,3254,2858,1529,2846,4320,4245,1894,2308,3084]),(71651,[2505,3506,2501,3468,1918,1747,2131,2491,3372,3281,2766,1695,2635,1654,3499,2919,2754,1728,2112,4617,3196,4326,4006,2839,1822,2163]),(69944,[2302,3242,1548,3888,1406,3073,1874,2661,2906,1948,1730,1429,3688,4535,3513,2018,2392,3252,3517,1355,2901,2059,3481,2878,3322,3026]),(69114,[4298,3761,2108,1639,3050,3097,1609,2308,2180,4226,3082,2229,4072,1550,2747,1706,3183,2700,2377,1720,3909,2486,1417,2467,2916,2277])]
private def n2_7 : LNR := [(74672,[2848,2483,2416,3149,2661,2709,2874,3404,2819,2664,2544,3282,2630,2996,2291,3123,3953,2255,2665,2615,3316,2919,2965,2988,3145,2958]),(69819,[4286,2457,1634,3838,3304,2574,3727,3544,3188,2625,1617,2747,2972,3251,1790,2985,1317,3328,2107,3041,1476,3236,1945,2872,2203,1755]),(70517,[3363,2782,3444,1647,3295,3530,1673,3407,2029,1343,3208,3320,1995,2888,3265,2985,1411,2255,1593,2414,2660,2364,4313,3417,4157,1759]),(75540,[2024,1286,1945,829,3581,2803,2719,2230,2728,4079,2838,2121,3564,3377,2677,3865,2616,3348,3085,4835,2893,2625,2571,3921,3268,3712]),(69671,[1905,2173,3701,2982,2363,3631,3489,1356,2465,2832,2611,3181,3179,1942,632,3363,1774,2949,3425,1982,3516,3309,4267,1600,2114,2930]),(72091,[3679,3846,2386,1882,2387,3244,1904,2638,3567,3840,3385,2185,4241,739,1863,2239,3573,3804,2793,1495,3037,2953,1554,3452,3721,1684]),(72006,[2174,2300,2346,3284,2434,2841,1771,2977,3455,1590,1920,1511,4280,4287,3745,1623,2926,3372,4366,2388,3115,2250,3703,2453,2719,2176])]
private def n2_8 : LNR := [(74940,[2919,2909,2364,3104,2618,3017,2621,3205,2863,2684,2445,3239,2560,3103,2124,3197,3712,2407,2460,2779,3332,2966,2903,2753,3323,3333]),(75132,[1615,3595,3425,2612,2740,2511,2646,3638,3561,5258,3868,3372,2151,4606,2979,2491,2508,2579,2891,1826,1995,2691,2619,1851,3051,2053]),(73854,[3421,2564,3934,2004,3307,3648,1990,3027,2377,748,4293,2933,2177,3368,2942,3640,2036,2429,2274,2711,2764,2715,3963,3763,3717,1109]),(75599,[1670,1918,2044,1395,3631,3179,3397,2052,3431,3817,2765,2599,2700,2820,3007,3930,2221,3234,2954,4003,3230,1831,2397,4677,3047,3650]),(63919,[1427,2860,3292,3270,3413,2241,1873,3234,2347,1693,3604,1324,1642,2266,1197,1112,3132,3436,2325,3693,1864,1806,1869,2443,3008,3548]),(71914,[2214,4498,2520,1808,2310,3074,3495,2177,1870,1620,2842,4568,3285,3350,2891,2496,3728,3508,2998,3430,2360,2774,2305,2779,770,2244])]
private def n2_9 : LNR := [(73215,[2895,2811,2955,2966,2987,2061,2924,2848,2608,2541,2398,2733,2715,2962,2368,3343,3829,2237,2901,2669,2929,2730,2511,2797,3721,2776]),(66558,[4066,2207,1547,3575,2509,2220,3605,3948,2696,2782,1637,2788,2470,2939,1378,3266,1308,3166,2375,2454,1912,2923,1629,3593,1738,1827]),(66940,[3566,899,2305,2095,1253,2714,3096,2228,3762,2016,3532,2992,2404,2316,4282,2970,3300,3124,1947,2447,2076,2570,2089,846,3133,2978]),(69635,[2837,2791,3294,3811,1543,1661,1989,1796,3149,3010,3128,2201,2098,2376,3564,2798,2801,904,2590,3870,4215,3622,2994,4018,903,1672]),(83099,[3089,2645,3991,4089,3470,4312,3689,3306,1900,3058,3048,3059,3174,2486,4611,2261,2216,2505,4068,2717,2283,4072,1620,3719,3532,4179])]
private def n2_10 : LNR := [(74645,[3236,3028,3224,3067,3061,2179,2725,2549,3007,2736,2076,2928,2564,3300,2668,3036,3328,2572,2734,2407,2890,2700,2577,2994,3679,3380]),(64717,[3902,2011,1570,2604,2974,1818,3439,3773,2828,2150,1269,2800,2662,3239,1481,2794,1316,2807,2870,2917,1866,3757,1417,2937,1916,1600]),(70821,[3266,1991,4054,2720,2919,2747,4013,1525,2033,3084,2944,2379,3553,2168,1259,2614,2026,2759,2783,1497,3326,2914,4567,2257,1483,3940]),(74964,[2804,4940,2736,1965,2658,2277,3923,2019,1128,2060,2639,3790,2901,2454,3862,3065,4345,4546,2674,3478,1785,2394,3488,2917,1910,2206])]
private def n2_11 : LNR := [(74709,[2603,3199,2954,2885,2706,2841,2628,3140,3186,2487,2256,3155,2715,3073,2240,3093,3345,2422,2410,2898,2916,3183,2563,2643,3778,3390]),(71361,[2307,1694,1940,674,2981,3275,3219,1423,2694,3738,2722,1615,2899,4073,2733,3953,2786,2329,3058,3929,2840,2288,1902,3942,2833,3514]),(70376,[2230,2987,2213,3520,1914,2010,2161,3167,2435,1882,770,1658,3789,3777,3932,2503,1969,3440,4127,2406,3982,1306,3618,2435,2981,3164])]
private def n2_12 : LNR := [(75610,[3033,3352,3375,2459,3059,2687,2346,3062,3248,2835,2200,3182,2214,3127,2674,2933,2747,2915,2874,2803,3626,3000,2719,2603,3106,3431]),(68857,[2383,3401,2495,4120,1939,1111,914,1890,2814,3173,3314,2649,2283,1181,3077,4164,2178,1302,3359,3532,2614,3942,3355,3010,1954,2703])]
private def n2_13 : LNR := [(76083,[3098,2659,2707,3017,2106,2925,2755,3527,2906,2997,3133,3102,2494,2773,2049,2724,3602,2979,3040,3068,3297,2668,3180,3049,3076,3152])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2765 198775850 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2765 198775850 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2765 198775850 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,4,5,6,7,10,11,12,13,14,15,16]
private def cSh3 : LNN := [[11,0,1,0,2,3,4,7,8,9,10,11,7,11],[0,11,0,1,6,2,3,11,7,8,9,10,8,7],[1,0,11,1,5,6,2,10,11,7,8,9,9,8],[0,1,1,11,3,4,5,8,9,10,11,7,11,10],[2,6,5,3,11,0,1,2,3,4,5,6,7,8],[3,2,6,4,0,11,0,6,2,3,4,5,11,7],[4,3,2,5,1,0,11,5,6,2,3,4,10,11],[7,11,10,8,2,6,5,11,0,1,1,0,2,3],[8,7,11,9,3,2,6,0,11,0,1,1,6,2],[9,8,7,10,4,3,2,1,0,11,0,1,5,6],[10,9,8,11,5,4,3,1,1,0,11,0,4,5],[11,10,9,7,6,5,4,0,1,1,0,11,3,4],[7,8,9,11,7,11,10,2,6,5,4,3,11,0],[11,7,8,10,8,7,11,3,2,6,5,4,0,11]]
private def cU3 : LU1 := [[(4,6,9,20000),(4,8,13,20000),(4,8,13,20000),(4,6,9,20000),(4,6,9,20000),(6,10,12,20000),(6,10,12,20000),(4,6,9,20000),(2,9,12,20000),(2,9,12,20000),(4,8,13,20000),(4,8,13,20000),(2,9,12,20000),(2,9,12,20000),(6,10,12,20000),(6,10,12,20000)],[(6,11,12,20000),(6,11,12,20000),(4,9,13,20000),(4,9,13,20000),(3,11,13,20000),(3,11,13,20000),(4,9,13,20000),(2,10,12,20000),(2,10,12,20000),(4,9,13,20000),(2,10,12,20000),(2,10,12,20000),(6,11,12,20000),(3,11,13,20000),(3,11,13,20000),(6,11,12,20000)],[(6,7,12,20000),(6,7,12,20000),(4,5,11,20000),(4,9,12,20000),(4,10,13,20000),(4,9,12,20000),(4,10,13,20000),(4,5,11,20000),(4,5,11,20000),(5,8,12,20000),(5,8,12,20000),(4,5,11,20000),(4,9,12,20000),(4,9,12,20000),(4,10,13,20000),(3,7,13,20000),(3,7,13,20000),(4,10,13,20000),(2,11,12,20000),(3,8,12,20000),(3,8,12,20000),(2,11,12,20000),(6,7,12,20000),(3,7,13,20000),(3,7,13,20000),(6,7,12,20000),(5,8,12,20000),(3,8,12,20000),(3,8,12,20000),(5,8,12,20000)],[(4,7,13,20000),(4,7,13,20000),(5,11,13,20000),(5,11,13,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(5,11,13,20000),(5,11,13,20000),(4,7,13,20000),(4,7,13,20000),(6,9,12,20000),(3,9,13,20000),(3,9,13,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000)],[(6,9,11,20000),(6,8,11,20000),(6,8,11,20000),(6,9,11,20000),(6,9,11,20000),(6,9,11,20000),(9,11,13,20000),(9,11,13,20000),(6,8,11,20000),(6,8,11,20000),(9,11,13,20000),(9,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(31423,[1255,1329,1186,1552,1221,1338,1790,926,1070,1276,1215,1207,1034,1070,808,1051,1356,1306,1273,1291,1195,1232,1009,1116,1038,1279]),(30803,[1710,748,787,439,868,992,721,790,1318,936,1688,1060,1154,1705,816,1433,2245,1509,1110,1599,1624,1381,1020,1228,911,1011]),(33951,[1975,2132,1294,1273,1280,1148,665,914,1154,933,297,1945,1539,1228,1679,1014,1171,1681,1724,1585,1248,1556,738,1262,1472,1044]),(30730,[1556,1151,662,336,803,857,977,911,1151,922,2102,1687,938,1583,918,1810,1718,1472,747,1635,1501,1037,925,1458,785,1088]),(26118,[666,1495,1228,971,304,1351,699,1789,836,804,1328,534,1012,1029,900,436,798,1434,1303,1551,538,1095,1412,981,989,635]),(30564,[353,1402,1034,327,1225,825,1452,1035,1013,1549,1366,1172,1517,1435,1311,965,1190,501,1631,1261,1156,1933,1029,454,1693,1735]),(36684,[1801,1008,1423,962,1416,1029,2076,2093,1535,1997,1545,854,918,1520,1988,941,924,2106,1014,1520,1418,1093,1582,979,1588,1354]),(31755,[304,1170,978,1188,1169,2056,781,700,1730,1220,1071,1027,1388,989,1287,1372,933,2036,1175,650,2135,1353,1339,1203,1041,1460]),(31443,[1068,1325,434,1868,528,1024,1413,1438,1256,1003,726,946,1102,1801,1509,1637,1550,710,1561,671,1532,484,1484,1463,1722,1188]),(31963,[1629,1196,1271,1634,843,257,1156,967,1517,1487,1398,1004,1979,523,648,1796,820,1219,1026,854,1023,1738,1852,1547,1545,1034]),(32946,[1323,1351,1020,1120,1900,1672,1110,1654,628,1459,1372,794,1637,1609,1211,1587,1218,1141,1183,568,394,1663,968,2130,670,1564]),(28383,[696,356,1331,1862,1502,684,632,658,901,1503,724,1226,741,1595,1670,940,1168,1205,386,1439,822,1377,1242,1263,947,1513]),(34394,[283,1377,1392,1207,1319,1911,854,1404,1831,1274,1502,1588,1419,622,1137,1350,1080,1866,1197,960,2081,772,1431,1581,1173,1783]),(29937,[753,677,1138,1932,1293,883,799,1154,1263,1366,872,1735,748,1270,1622,1008,1119,833,37,1930,892,1286,1298,1278,1020,1731])]
private def n3_1 : LNR := [(31722,[1341,1302,1018,1522,1253,1487,1534,921,857,1326,1276,1384,1200,1051,937,1099,1329,1263,1481,1367,1108,1167,1279,905,1062,1253]),(32995,[1636,648,1149,228,764,1377,1082,757,1402,906,2100,1790,1219,1820,1122,1536,1900,1608,959,1801,1178,1069,1306,1466,1195,977]),(33995,[1879,2005,1584,1735,699,1297,875,1212,1698,1323,617,1826,1341,1352,1416,804,1278,1404,1179,1169,1401,1855,222,1267,1526,1031]),(28815,[1855,745,1098,828,1660,1237,1203,1559,1256,397,940,1444,1456,830,968,434,681,324,1224,876,1728,891,1448,1324,912,1497]),(26592,[783,1724,1165,958,327,1272,587,1670,735,726,1385,762,777,730,1163,534,845,1259,1194,1450,550,1142,1580,1278,1214,782]),(30043,[132,1540,1099,394,1149,742,1616,1032,1530,1514,1371,1209,1238,1664,906,1103,1022,579,1485,1129,1246,1704,914,464,1496,1765]),(29110,[759,442,916,1805,1536,843,410,969,912,1465,635,1583,1036,1291,1778,914,1346,1060,481,1590,814,1379,1514,1170,1065,1397]),(32563,[404,1183,1059,1274,1467,1861,676,734,1644,1081,1183,1195,1348,840,1116,1272,914,2201,1361,813,1951,1029,1419,1471,1511,1556]),(32108,[1275,1214,740,1742,565,973,1516,1243,1024,776,734,850,1296,1759,1672,1748,1445,915,1739,968,1332,321,1289,1707,1778,1487]),(31609,[1474,873,1329,1527,658,220,1365,1132,1246,1572,1416,1078,1851,561,736,1956,499,1309,1246,1224,1108,1775,1473,1519,1361,1101]),(33524,[1251,1395,898,1220,1828,1719,946,1665,1100,1421,1499,863,1799,1749,1141,1529,1113,983,1383,863,427,1721,968,2037,452,1554]),(30536,[875,1182,612,1806,757,1008,1973,1332,1287,684,763,873,1217,1697,1281,1614,1811,996,1215,552,1216,421,1187,1644,1739,794]),(32915,[525,1343,1290,1153,1183,1765,1017,1011,1534,1261,1101,1121,953,641,1204,1265,1191,2246,1258,708,2161,1097,1206,1633,974,2074])]
private def n3_2 : LNR := [(29812,[1174,1266,1044,1245,1271,1060,1560,1104,1207,1151,1192,1513,891,1193,863,1226,1068,1376,1328,998,904,1161,1106,888,855,1168]),(33543,[2128,1829,1804,1356,728,1282,536,584,1327,1492,496,1703,1026,1704,1518,897,1133,1250,1903,852,1450,1732,993,1293,1272,1255]),(33105,[1227,1769,1811,1823,1437,1419,1246,1151,1076,606,2178,1032,1011,667,2122,2027,1546,564,1023,1023,1524,1297,1244,491,801,990]),(27166,[1893,484,1117,706,1340,1677,1445,1197,913,611,929,1209,1370,791,1275,523,430,304,842,860,1802,806,967,1306,944,1425]),(26339,[865,1543,1020,1034,582,1522,858,1639,984,989,1130,251,496,464,1043,395,1077,1139,1246,1675,694,1451,1004,1548,1175,515]),(34708,[1430,1472,946,1352,1885,2085,848,1576,1172,1536,1483,1067,1396,1795,940,1703,996,893,1311,934,244,1572,1069,2143,1059,1801]),(30689,[691,686,1529,1881,1491,628,712,1045,1082,1320,646,1682,927,1452,1418,867,1551,1081,273,1897,967,1156,1576,1396,805,1930]),(33257,[91,952,1207,1265,1260,2019,803,1091,1628,1156,1255,1527,1409,774,1154,1454,955,2340,1509,827,2022,878,1385,1328,1342,1626]),(31712,[959,1248,390,1775,752,732,1635,1119,1292,888,774,851,1059,1835,1409,1579,1603,805,1919,915,1535,421,1554,1703,1770,1190]),(31135,[1630,944,1534,1476,573,477,1352,900,1343,1335,1102,710,2144,417,542,2001,780,1396,928,1127,943,1750,1727,1414,1392,1198]),(31125,[1524,934,1395,1680,918,64,1187,956,1226,1583,1355,920,2126,419,556,1982,592,1492,923,1272,1189,1631,1320,1419,1683,779]),(31321,[1100,1176,355,1457,745,915,1929,1262,1286,1574,787,1124,1411,1183,1980,1544,1545,701,1614,1179,1315,166,1292,1742,1208,731])]
private def n3_3 : LNR := [(31972,[1262,1065,1087,1343,1395,1218,1729,881,1338,1088,1174,1265,1375,1159,1014,914,1311,1438,1578,1393,1112,1185,1199,1299,1003,1147]),(30883,[410,1516,1045,495,1377,584,1236,857,899,1551,1554,1159,1429,1580,1147,907,1196,558,1818,1168,1360,1839,1150,403,1735,1910]),(34763,[1905,1225,713,1211,1588,1162,1617,1848,1316,1900,1803,792,1107,1574,2061,576,1014,1966,686,1094,1336,1328,1528,721,1639,1053]),(32531,[1278,1787,1707,1500,1849,1236,1253,982,1709,434,1501,898,706,504,2049,2033,1524,667,1399,1393,907,1292,1388,580,987,968]),(31814,[980,1063,512,1795,351,1327,1667,1354,1351,1375,695,788,1329,1703,1634,1805,1454,453,1545,1114,1603,420,1133,1643,1659,1061]),(30668,[1578,1016,1525,1439,815,196,1285,970,957,1891,1352,768,2093,538,700,1842,783,1225,927,738,1205,1400,1649,1567,1209,1000]),(33762,[1102,1325,1103,1409,1993,1762,996,1842,1006,1354,1419,973,1638,1875,997,1805,955,1108,1259,796,285,1718,890,1994,617,1541]),(29511,[585,573,1316,1642,1693,1034,762,617,1132,1374,638,1335,974,1458,1619,947,1188,1026,0,2027,796,1287,1417,1515,1108,1448]),(31862,[369,967,989,1144,1127,2124,893,1051,1545,1547,1096,1148,1096,552,1335,1546,746,2144,1168,993,2121,1020,1091,1290,981,1779]),(30031,[742,785,1409,1629,1289,827,717,1403,1151,1230,445,1826,1199,1491,1411,944,1413,953,512,1946,852,882,1964,960,395,1656]),(33138,[993,1559,1145,1229,2136,1498,955,1842,1352,1237,1562,1086,1604,2015,917,1880,644,1114,1409,969,313,1038,647,1838,857,1299])]
private def n3_4 : LNR := [(32503,[1349,1352,1309,1369,1524,1526,1425,1020,864,1327,1207,1131,1248,1061,936,1106,1388,1322,1259,1565,1088,908,1188,1230,1410,1391]),(31249,[1714,586,1106,501,995,1220,404,1239,1780,1186,1607,1327,1115,1520,625,1774,2033,1186,1022,1752,1245,973,1050,996,1315,978]),(33286,[1763,2382,1622,1028,1076,1227,972,918,968,1233,205,2142,1445,1566,1350,1140,877,1465,1133,1236,1740,1667,957,1372,1153,649]),(27928,[588,1461,1509,995,603,1117,751,1760,1201,820,1459,673,743,1127,948,468,815,1440,1768,1701,613,975,1248,1492,1025,628]),(30088,[251,1466,1159,169,1162,899,1655,998,1198,1717,1156,1288,1401,1272,1283,1107,1189,569,1319,1203,1067,1584,899,616,1862,1599]),(34178,[1774,1129,1072,1026,1474,1073,1883,1843,1590,1809,1289,521,682,1535,1791,906,907,2000,903,1245,1527,1350,1506,886,1380,1077]),(31767,[1243,1633,1553,1306,1696,1246,1326,957,1698,956,1577,1095,1015,395,2200,1735,1621,547,1373,1121,908,945,1298,963,672,688]),(28138,[1769,347,1548,755,1480,1265,1364,1398,1177,266,906,1109,1302,851,1164,521,914,646,1071,653,1590,1017,906,1373,1222,1524]),(33793,[338,758,1378,1237,1065,2168,1070,1134,1709,1363,1199,1546,1126,649,1098,1465,1072,1948,1525,686,1878,1372,1639,1405,1351,1614]),(31739,[1103,1169,649,1813,387,1028,1602,1408,1049,972,634,874,1165,1939,1620,1786,1463,885,1679,895,1440,279,1249,1604,1810,1237])]
private def n3_5 : LNR := [(32150,[1285,1443,1346,1507,1441,1414,1473,1103,1033,1295,1257,1293,1139,1151,639,1145,1243,1198,1209,1418,1176,978,1390,936,1325,1313]),(31667,[1653,578,1372,426,996,1394,726,662,1092,1047,1899,1046,1371,1838,802,1437,2188,1396,1134,1800,1393,919,814,1504,1405,775]),(28756,[1571,614,1198,899,1658,1129,1447,1526,1333,90,1102,1371,1365,1025,997,635,624,529,823,753,1649,1196,1232,1366,1427,1197]),(28414,[828,1444,1383,1031,528,1235,816,1692,855,888,1335,639,344,917,951,671,853,1348,1665,1580,801,1483,1471,1695,1327,634]),(31380,[727,1638,1248,287,1350,619,1431,1132,1281,1416,1139,1259,1213,1027,1367,955,1516,757,1669,1130,1007,1665,793,768,1868,2118]),(33909,[1730,925,1424,933,1205,1260,1883,1924,1549,1705,1247,741,1073,1782,1828,1129,809,2013,885,1019,974,1206,1615,498,1419,1133]),(31826,[1086,1543,1743,1651,1729,1066,970,1049,1579,866,1930,972,1083,763,2069,1812,1223,657,1511,1152,1142,1003,1114,618,770,725]),(29772,[654,607,1306,1588,1609,382,1148,1074,1019,1135,492,1498,642,1400,1426,950,1574,1471,718,1686,1077,1320,1540,1464,361,1631]),(34952,[476,1102,1216,1287,1071,2166,872,1552,1774,1490,1254,1313,1461,603,1236,1197,1344,1748,1419,1109,2191,1286,1430,1539,918,1898])]
private def n3_6 : LNR := [(31382,[1154,1224,885,1403,1351,1265,1266,1379,971,1251,1399,1649,1382,986,1013,1076,1401,1326,1283,1162,1090,1047,1296,831,1338,954]),(34602,[1097,1502,1910,1628,1695,1113,1536,1075,895,654,1822,1086,944,514,2087,2018,1496,864,1610,1528,1399,1589,1280,1217,1010,1033]),(28124,[1828,214,1401,857,1354,1365,1514,1310,1215,92,959,1418,1313,838,1187,605,792,879,1096,442,1179,1309,759,1263,1343,1592]),(26776,[926,1551,1409,936,166,1377,692,1571,937,959,1084,715,688,1063,908,714,701,1336,1586,1715,467,934,1653,1068,671,949]),(30243,[391,1820,1348,429,1311,629,1383,1320,1554,1501,1326,1079,1592,1175,900,1179,1106,668,1157,1438,1217,1019,402,615,1625,2059]),(35141,[1720,1282,1005,986,1786,1109,1909,1969,1576,1488,1021,348,1148,1878,1553,890,1130,1989,985,1386,1610,1390,1836,778,1380,989]),(33996,[1607,1377,816,1218,1890,1843,699,1854,911,1707,1411,1029,1636,1823,1093,1831,1117,975,1486,620,132,1516,1034,1966,688,1717]),(30269,[451,769,1721,1836,1462,873,770,789,1044,1691,1064,1646,849,1647,1514,845,1294,769,46,1457,1017,1099,1822,1370,1115,1309])]
private def n3_7 : LNR := [(31966,[1199,1193,1220,1512,1414,1514,1474,1284,934,1388,1178,1370,1150,1101,704,1076,1319,1254,1332,1410,1300,1043,1245,863,1278,1211]),(31866,[1674,869,1108,323,883,1198,666,1203,1259,1063,1672,1492,767,1579,794,1907,2069,1365,944,1565,1665,1141,1145,1189,1359,967]),(32224,[1642,1872,1559,1334,1122,1105,862,1238,1148,1435,399,1802,1849,1365,1494,882,1380,1411,1311,819,1498,1519,611,1169,1103,295]),(32618,[1465,1935,1765,1307,1103,1256,901,1125,1166,1220,362,1934,1799,1744,1442,1030,1108,1456,1329,1128,1297,1456,545,1209,1129,407]),(30331,[1475,811,1022,513,1200,1128,480,1006,1152,1026,2019,1388,1001,1803,710,1705,1935,1375,659,1387,1479,982,927,1100,1306,742]),(26528,[957,1555,1144,956,364,1347,1055,1625,817,1148,1394,722,353,530,1067,364,1237,1297,1257,1112,561,1412,1240,1659,851,504]),(30467,[690,1589,1533,581,786,544,1274,931,1054,1654,1264,1208,1333,1492,1074,1020,1333,610,1736,787,1048,1607,1008,527,1449,2335])]
private def n3_8 : LNR := [(31673,[1385,1171,1244,1489,1305,1506,1497,1096,931,1495,1206,1372,1036,987,860,1163,1263,1220,1414,1398,1163,900,1122,939,1286,1225]),(31090,[1709,909,954,338,1100,1084,489,1244,1095,1162,1820,1489,988,1567,715,1797,2052,1263,937,1330,1575,978,1226,1171,1263,835]),(32516,[1609,1957,1667,1260,1177,1259,950,1082,1216,1321,127,1715,1610,1638,1341,1034,1197,1353,1346,1103,1583,1540,778,1229,1034,390]),(32855,[1535,2057,1558,1358,1250,1270,835,1018,1174,1065,286,1942,1615,1589,1377,1048,1090,1452,1261,1223,1500,1610,695,1197,1376,474]),(28605,[1907,328,1085,970,1541,1341,1233,1355,1202,502,1306,1357,1197,989,1192,407,455,293,1192,773,1785,1270,982,1472,1086,1385]),(26854,[741,1489,1104,1007,332,1252,713,1885,603,861,1506,820,976,656,1103,387,1125,1520,1416,1330,479,1150,1395,1409,1021,574])]
private def n3_9 : LNR := [(31746,[1350,1173,1279,1528,1518,1380,1385,1058,820,1404,1337,1321,1154,1104,863,1095,1163,1211,1390,1397,1113,958,1134,984,1490,1137]),(32130,[1736,855,1354,347,992,1230,569,1159,1163,1233,1849,1433,810,1614,780,1840,2002,1283,879,1455,1562,1100,1101,1398,1421,965]),(32902,[1476,1934,1782,1244,934,1332,1117,1224,1000,1344,301,1994,1617,1614,1548,1169,1020,1412,1131,1111,1544,1482,617,1298,1197,460]),(32102,[1192,1712,1569,1570,1718,1254,1166,851,1279,521,1786,896,908,671,2279,1925,1209,616,1250,1370,1304,1474,1285,646,822,829]),(28936,[1606,381,1241,773,1669,1163,1541,1171,1517,122,1022,1345,1342,1195,913,229,795,514,1505,738,1686,1175,1423,1555,1070,1245])]
private def n3_10 : LNR := [(31465,[1459,1105,1172,1523,1501,1386,1325,1087,1028,1496,1212,1389,997,991,856,1094,1203,1279,1445,1276,1069,916,1016,1034,1364,1242]),(32022,[1586,797,1254,427,942,1113,512,1243,1326,1266,1917,1648,879,1799,692,1873,1854,1250,1080,1463,1538,933,1218,1277,1204,931]),(37356,[1749,1184,1282,1098,1223,1304,2193,1825,1488,1525,1756,1251,1011,1731,2113,928,1040,2114,811,1500,1114,1455,1567,1004,1798,1292]),(31986,[1250,1639,2024,1652,1747,1132,1278,996,1180,391,1695,811,854,584,2037,1917,1476,849,1376,1099,1256,1231,1211,547,831,923])]
private def n3_11 : LNR := [(31942,[1310,1202,1350,1460,1510,1375,1456,1101,1019,1618,1208,1250,1181,1023,802,1060,1430,1195,1375,1294,1119,844,1110,1177,1318,1155]),(29634,[412,1684,1163,282,1005,677,1926,1002,1438,1614,1182,1531,902,1365,991,1209,1043,609,1356,1111,1081,1677,643,582,1398,1751]),(37109,[1874,1112,1080,1623,1479,967,1673,2241,1540,1598,1778,1087,869,1721,1745,728,1062,1938,1125,1288,1478,1753,1374,807,1838,1331])]
private def n3_12 : LNR := [(31990,[1423,1419,1299,1468,1260,1508,1381,794,1192,1385,1129,815,1193,1313,872,991,1258,1179,1240,1456,1336,1133,1238,1138,1163,1407]),(30787,[1458,391,965,407,865,1412,644,962,1286,1185,1952,1378,1499,1650,930,1518,1979,1290,1118,1969,1556,1024,696,944,1005,704])]
private def n3_13 : LNR := [(31594,[1388,1404,1086,1369,1091,1626,1595,1009,1340,1197,1228,1389,1166,1174,800,1200,1369,1224,1003,1099,914,1173,1365,973,1195,1217])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1024 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 1048576 1211 38129546 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 1048576 1211 38129546 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 1048576 1211 38129546 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,4,5,6,7,9,10,11,12,13,15,16,20]
private def cSh4 : LNN := [[11,0,0,2,3,4,6,7,8,9,10,7,11,2],[0,11,1,6,2,3,5,11,7,8,9,8,7,3],[0,1,11,3,4,5,2,8,9,10,11,11,10,6],[2,6,3,11,0,1,0,2,3,4,5,7,8,7],[3,2,4,0,11,0,1,6,2,3,4,11,7,8],[4,3,5,1,0,11,1,5,6,2,3,10,11,9],[6,5,2,0,1,1,11,3,4,5,6,8,9,11],[7,11,8,2,6,5,3,11,0,1,1,2,3,7],[8,7,9,3,2,6,4,0,11,0,1,6,2,11],[9,8,10,4,3,2,5,1,0,11,0,5,6,10],[10,9,11,5,4,3,6,1,1,0,11,4,5,9],[7,8,11,7,11,10,8,2,6,5,4,11,0,2],[11,7,10,8,7,11,9,3,2,6,5,0,11,6],[2,3,6,7,8,9,11,7,11,10,9,2,6,11]]
private def cU4 : LU1 := [[(2,9,10,20000),(2,9,10,20000),(5,10,11,20000),(5,10,11,20000),(9,10,13,20000),(9,10,13,20000),(2,9,10,20000),(2,9,10,20000),(5,10,11,20000),(9,10,13,20000),(9,10,13,20000),(5,10,11,20000)],[(2,7,9,20000),(2,8,10,20000),(2,7,10,20000),(2,7,10,20000),(2,8,10,20000),(2,7,9,20000),(5,10,13,20000),(5,10,13,20000),(6,9,11,20000),(6,10,12,20000),(6,10,12,20000),(6,9,11,20000),(2,7,9,20000),(2,7,9,20000),(6,9,11,20000),(6,9,11,20000),(2,8,10,20000),(2,8,10,20000),(5,10,13,20000),(6,10,12,20000),(6,10,12,20000),(5,10,13,20000),(2,7,10,20000),(2,7,10,20000)],[(4,10,11,20000),(4,10,11,20000),(5,9,11,20000),(5,10,12,20000),(5,10,12,20000),(5,9,11,20000),(9,12,13,20000),(9,12,13,20000),(5,9,11,20000),(9,12,13,20000),(9,12,13,20000),(5,9,11,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000)],[(9,10,11,20000),(9,10,11,20000),(9,10,11,20000),(9,10,11,20000)],[(6,8,10,20000),(6,8,10,20000),(6,8,10,20000),(6,8,10,20000)],[(9,11,13,20000),(9,11,13,20000),(9,11,13,20000),(9,11,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(132169,[5229,3954,5819,6054,4638,4827,4023,4186,6546,4772,5303,6117,5028,5308,5441,6151,4771,3948,4530,4580,4815,6027,3659,5738,5671,5034]),(121413,[4448,7849,4325,2626,4975,6685,3839,4449,4029,7064,4585,4487,4996,3497,6303,4746,5530,2647,4240,3577,8252,3124,2543,3224,6466,2907]),(124998,[5189,7883,4684,3331,4697,6122,4580,4148,3454,7901,5987,3237,4299,3560,5706,4652,6290,2148,4435,3427,8020,3574,2588,4710,6673,3703]),(143239,[3540,6671,5616,5609,7022,7174,6057,2492,6051,7014,4828,6182,3556,3713,3536,5919,3121,6459,6580,6912,7115,8405,6190,5211,2844,5422]),(131188,[4392,2173,4501,2782,4623,3083,7447,7316,3198,6421,6000,7884,8349,4006,4383,3954,4538,6028,4626,4632,6232,7154,4153,5467,4336,3510]),(137855,[4826,4947,5818,4551,7683,7519,7570,8529,5189,1738,4963,3713,3873,4817,7938,3620,4383,2301,3958,4821,4737,7710,5839,4372,6133,6307]),(121342,[5363,6171,2835,3603,4490,1303,2796,3196,2306,4594,5970,5096,3074,7458,5175,5406,4506,3900,3878,5822,3740,6714,8884,4935,5194,4933]),(133857,[5188,2345,8973,3693,3942,6722,5982,3738,3722,4836,5946,5546,5851,6332,4515,5666,5854,3575,7753,7812,3966,2397,6189,2099,5354,5861]),(135537,[6832,5578,5725,5724,3021,6654,4125,5709,4343,6891,4546,4363,3658,6101,7208,2653,5461,8830,6989,4958,1817,6894,3593,4861,5817,3186]),(147036,[6205,4217,4589,6254,4887,3304,7014,3551,7856,5369,8492,4707,4517,5023,8470,4694,6916,8030,5546,1760,7473,3533,7764,4202,5482,7181]),(131395,[4886,8817,8985,4748,5770,2429,6656,3526,5732,2223,2950,5227,6020,5221,4249,2793,7156,5441,4948,4222,4262,3333,4678,8906,3320,4897]),(141179,[6000,3220,7638,3359,4055,7417,5327,5256,4869,5557,5941,6526,5893,8394,4613,5323,6586,2934,7821,7412,5255,2775,5774,3593,3061,6580]),(130121,[5871,3948,4759,8246,7127,5032,2791,6332,4853,4414,5160,3731,6023,6151,3764,2172,3345,6745,2105,8290,7197,3065,3899,3606,5938,5557]),(148355,[4350,6820,6400,6540,6681,7526,5530,2967,4752,5459,5752,5922,3639,3482,3027,6984,4212,7386,6611,6989,8059,8267,6334,5968,4099,4599])]
private def n4_1 : LNR := [(132397,[4345,4794,5959,6519,3162,4686,4673,5469,6077,4688,5450,5902,4892,5452,5365,6338,4778,4519,4121,4779,5109,5893,3777,4979,5286,5385]),(129489,[3360,5434,1611,2434,3669,7285,5425,5512,7536,3940,5823,4231,5161,5845,768,5287,5156,5964,6017,4914,3304,4753,5317,5544,8377,6822]),(124084,[6133,6206,2623,3355,4243,2320,2684,3811,3235,3915,4293,6359,3254,7167,6493,6406,3835,4658,3781,6288,4516,6009,9205,4067,5192,4036]),(143461,[3395,6794,5659,6319,5765,7523,5662,3387,5752,6061,4332,5518,4373,2651,4115,6634,3773,7171,6316,7221,7435,8222,7089,5109,2257,4928]),(135608,[4164,2092,3864,2192,4270,3268,7841,7428,3419,4856,6936,6945,8107,4794,6434,4560,4349,7777,5696,4047,7183,6092,4454,7001,4372,3467]),(131976,[4395,5089,2218,7942,7444,5470,3852,5313,2685,5450,4247,7629,5503,3247,6314,6722,6180,4401,6677,3362,2740,2466,4378,6245,3655,8352]),(136718,[5535,3896,4690,6655,7962,5534,4099,4506,4390,5448,4177,3753,7508,7370,5081,3679,5971,7788,592,8344,5602,4589,3107,3825,5896,6721]),(133848,[5168,2395,8453,4291,3677,7392,4740,4251,3975,4881,5991,5803,6807,5855,4564,4419,6731,2696,7278,7165,4184,3086,6991,2775,3989,6291]),(132182,[8725,3803,5525,5474,2725,6360,3210,5413,5506,7359,2536,4546,2110,4442,6561,2299,5655,7955,7185,5137,2912,6323,3941,6461,6064,3955]),(141601,[7810,4591,5317,6581,6765,3470,6884,4395,8939,7138,7010,5366,4084,5548,4292,4312,5541,5817,4699,0,7049,4485,7964,2354,5163,6027]),(134120,[8243,5949,5967,5787,3250,5876,4201,5688,4383,7068,5164,3921,3473,4758,7022,2832,4102,8091,7665,4972,1741,6399,3371,5472,5375,3350]),(138464,[5770,3173,7664,4773,3199,7070,6130,5253,3477,5532,6983,5430,6225,6943,4501,4972,6769,2857,7677,7827,4704,2559,6295,3207,3598,5876]),(129321,[4692,1492,4341,2972,5232,3205,7463,6485,3129,5430,6248,8153,7435,3614,4520,3657,4372,5958,4359,5043,6089,6184,4305,6928,5083,2932])]
private def n4_2 : LNR := [(133200,[5738,4183,4922,5478,4652,5080,4321,3994,6561,4023,5310,5596,5382,5527,6080,5790,4790,3797,4984,4909,5478,5894,3720,6365,4811,5815]),(129651,[4927,2515,4698,2257,5804,2407,5512,7153,3101,5604,6679,7722,8071,3782,3961,3842,5223,6262,5707,3939,6043,7710,3732,5143,4036,3821]),(137733,[3278,4896,6280,4946,7690,6675,6218,8996,5306,1667,5919,3987,3394,3835,8337,4355,4779,3035,4955,5499,4531,7083,6283,3928,7358,4503]),(125570,[4009,4887,2275,7753,7194,5282,4333,6085,3243,4761,3032,6370,5035,2650,6327,7274,5213,5456,6900,3145,2627,1524,5009,5213,3089,6884]),(143231,[3824,6066,5870,6994,5704,5798,6368,2506,5115,5759,4750,4899,2935,2438,3661,6391,5862,6802,6512,8148,8045,8638,6004,4876,3257,6009]),(132065,[8483,4390,5307,5421,3187,6987,4084,6383,4602,7221,3554,4439,1671,6135,6571,2994,5302,7781,6946,5139,2083,6516,3133,5763,4838,3135]),(141130,[9286,4791,4719,6294,6149,4284,7984,4822,8042,5673,6687,4410,4825,6006,5252,4888,4713,6135,4926,1276,6743,4076,7090,1656,4883,5520]),(132155,[4394,9217,6979,5890,5394,3222,8204,2644,6164,2442,1927,6068,7923,6222,5046,1610,7355,5463,4390,5656,3191,4166,4454,5563,4425,4146]),(137382,[3622,4070,5631,5440,7735,5812,2749,5153,5371,7104,4548,1951,8493,7519,6036,4219,4469,8433,833,7020,5549,4299,4412,4881,4560,7473]),(134917,[4849,3578,5285,7292,7082,4748,4535,6323,5239,6287,7376,3440,5404,5784,4027,3705,4654,7077,205,8484,5054,3297,3702,5864,4825,6801]),(133496,[5042,7533,8574,4888,6844,2876,6463,4844,6056,2663,1859,6155,4347,6915,2303,4144,7772,5519,5359,4181,5401,2805,4453,8087,4730,3683]),(134552,[6558,6874,4416,3704,3869,3085,2830,4597,2406,5024,4213,7357,3795,6600,6256,6080,3704,4322,3005,5692,5301,5632,10176,6047,6927,6082])]
private def n4_3 : LNR := [(133815,[4699,4080,5819,5934,4587,4623,4196,4078,6590,4503,5306,4883,5627,5539,5981,6825,4987,4742,5133,4546,5037,6175,3855,5573,5685,4812]),(122846,[4264,7152,4139,3111,4662,6971,4574,3963,3530,7816,4875,2760,5089,3700,6456,5455,6095,2655,4064,3549,8044,3245,3473,5015,5632,2557]),(138256,[5676,6742,1848,2474,3690,6924,5885,5921,8108,4715,5009,5588,6706,4546,2175,6096,5500,5730,5396,6039,3357,4947,4633,5569,8167,6815]),(116681,[4853,6617,4793,2232,4503,6483,5163,3248,2964,6716,4828,2811,3420,3950,5848,5491,5922,3137,3230,3185,8079,3213,2207,4527,5173,4088]),(143945,[4765,6849,5551,6835,6540,7121,6816,3063,6080,6257,5599,6449,4102,2342,3766,6172,2271,5939,5998,8337,7382,7721,5676,4647,3466,4201]),(131515,[5114,1878,4291,2605,4907,2669,7293,7505,3064,5289,6404,7442,7497,3861,4821,5174,5381,6699,4709,5409,6441,6751,3572,5371,3844,3524]),(135782,[6064,3792,6334,5004,8431,7136,6707,7964,4340,1419,5908,2848,3174,3683,6522,3804,5569,2341,4235,4789,3994,7769,6209,5091,7091,5564]),(127619,[4837,4583,3502,7819,6940,5473,6439,5117,1470,5362,2823,6223,5042,4056,5568,7870,3090,5398,6757,3153,2236,2091,3777,5479,5077,7437]),(144605,[4759,3751,8842,3361,4743,7292,4506,5303,4219,5483,7287,6056,5905,7950,4458,6358,6915,3693,8428,7118,4845,2550,6607,4289,4164,5723]),(136355,[6894,5716,4752,6025,2859,7480,4274,6611,5624,7010,4659,6244,2827,7130,7054,1806,4079,7283,7008,4889,2753,6182,3609,5823,5476,2288]),(132306,[5981,2824,8240,4024,3830,7033,3687,4187,4559,4703,6983,6107,6340,5865,3947,4638,6360,2727,7489,7335,4299,2619,6455,3089,3544,5441])]
private def n4_4 : LNR := [(131805,[4491,4327,6475,6288,4004,4046,4460,5105,6568,5209,4857,4801,5243,5444,4995,6694,4498,4256,4814,4587,5069,5624,4026,5590,5519,4815]),(121950,[4688,7548,5157,3387,4409,6446,5017,3855,2847,6935,5680,3183,5067,2988,6218,6001,7426,3182,2763,3891,7305,3321,2889,4009,5283,2455]),(131599,[4550,5960,2379,2562,3215,6765,4595,5286,7725,4401,5603,4768,6380,3191,1396,5444,5668,6066,5097,5458,3101,5183,5813,5393,8683,6917]),(128333,[5919,6398,2398,4885,2978,2245,3812,4952,3516,4502,4639,6048,3302,7715,5432,6299,4915,3888,3384,7037,5242,5811,9437,4566,5158,3855]),(143631,[3555,6841,5647,6516,6086,6591,6103,2621,5608,6086,5189,5483,4252,2577,3901,6277,3618,6624,6449,7671,7084,8235,6675,5641,3161,5140]),(126659,[4114,1328,3497,1671,5491,3029,7371,6071,3179,4963,5596,7352,7168,5302,4686,4732,3770,6307,6009,5288,6621,6596,3127,6018,4792,2581]),(134488,[5125,4070,6200,3151,8361,5316,6760,7837,6632,3468,6082,3786,1175,3120,8012,4351,4637,2726,3845,7100,3542,6142,5095,5841,6088,6026]),(137183,[4885,4912,5298,5968,7937,5211,2073,6225,4702,5960,5226,3017,7260,7497,4853,3353,3600,8076,2318,7843,6353,3854,3546,4844,5303,7069]),(135825,[5639,3015,7256,3857,2614,7397,5087,4620,4924,5637,6708,5604,5980,6733,5132,4886,6117,2554,7506,7483,4591,2710,6350,3902,2346,7177]),(133367,[7036,5460,5368,6925,2680,6502,4226,5915,4480,6829,4679,4605,3638,5455,6855,2216,5825,7723,6697,4955,1675,6617,3928,5234,5038,2806])]
private def n4_5 : LNR := [(133233,[4662,4117,5289,6268,4462,4358,5137,4684,5999,5511,4648,3623,5949,5945,5068,6403,5373,3787,5714,4453,4840,6312,4592,5980,5188,4871]),(137480,[5526,6811,2971,2397,3770,6273,4672,6333,8294,4704,5998,5399,6054,3595,1572,6563,6144,6010,4934,5319,3474,5450,4691,5500,7989,7037]),(129795,[3806,5810,2768,8171,7036,3731,5484,6545,1879,4850,5069,6295,4638,3654,5245,7155,4362,5171,7251,4881,2956,2312,3348,5060,5048,7270]),(131095,[6521,7036,3889,4354,3573,2480,3736,5493,3482,4962,5405,6519,4119,7291,5706,6984,4323,3871,2312,6642,3312,5928,9548,5561,4085,3963]),(141887,[2934,5738,5580,7305,5488,7879,6619,2562,5202,5447,5989,5310,3715,3355,3661,6346,4108,7574,4739,8200,6287,7911,6327,6027,2531,5053]),(131906,[4993,1205,4889,2431,5114,3601,6444,7691,3115,5345,4780,8026,5985,4848,3522,5132,6669,6806,4619,4173,7717,6750,4532,6678,3445,3396]),(125843,[3922,8764,8030,4709,6052,1916,6613,3043,6715,2176,3259,5463,6362,5016,4581,1731,6100,5259,5568,4867,3595,2936,4825,6912,3807,3622]),(135473,[4365,5522,4920,5977,7394,4669,3160,6927,4986,7311,4417,2412,7161,8108,4501,2332,3462,6772,2293,6871,6344,4290,3809,4619,4815,8036]),(136849,[7081,3669,3947,6745,6493,4329,7359,3327,8412,6536,7398,5741,3689,5504,5165,3920,5417,5976,4578,1231,5888,3692,7708,2414,5478,5152])]
private def n4_6 : LNR := [(132220,[5118,4048,5058,6027,4395,4743,4442,4692,6420,4444,3996,3931,5971,6037,5497,6289,5052,3995,5859,4440,5491,6045,4498,5753,5133,4846]),(133302,[4861,2244,4592,1477,6513,3595,5840,7179,3652,5182,5586,8104,7495,4620,4475,5174,5312,6821,5699,3743,6872,6996,4302,6660,3571,2737]),(139008,[4312,4717,5300,3346,8581,6404,7247,8085,6432,3211,5271,3635,2901,4227,8750,4091,4306,2599,5226,6558,4119,6092,6053,5619,6702,5224]),(127065,[6148,6242,3480,7387,6660,4111,5301,6822,2291,4366,4043,5072,5159,3099,5501,7849,3719,6083,7300,3662,1878,3034,3134,3885,3225,7614]),(126729,[8182,6804,3462,4829,2796,2891,3689,4420,2353,4535,5668,5447,4712,6227,5107,5853,2567,3361,2912,6060,4272,6351,9313,5101,4633,5184]),(140036,[7306,4087,6220,6283,3155,6591,4865,5415,3845,7896,3069,5206,2615,5355,6732,2745,7603,8335,6166,5014,2612,7085,4199,6562,7314,3761]),(144474,[7189,4347,5263,5947,7640,4517,6950,3471,7811,6398,7403,5712,5481,6303,6045,5286,6032,6714,5030,777,5850,4388,7658,1427,5941,4894]),(139581,[5515,4733,4368,7534,7576,4196,1890,6212,5544,5878,6458,3543,6232,6755,4460,3177,5320,6828,2627,8788,7418,3377,3473,5812,5675,6192])]
private def n4_7 : LNR := [(128321,[4991,4180,5815,6246,4578,4318,3934,4477,5927,5206,5140,3861,6274,4733,4793,6114,4335,4088,4877,4304,4122,6121,4827,5441,5006,4613]),(122353,[4182,6387,4842,4016,4371,8462,5298,3869,2440,6919,5410,3485,4911,3841,5482,4979,5822,3100,2817,2414,7681,2696,4626,6384,5488,2431]),(132510,[4939,6056,1728,2378,3427,7829,4697,5438,8466,3729,6123,4665,5634,4840,1644,5528,5320,5736,5583,5472,3281,4195,5217,6322,7507,6756]),(133229,[3836,5854,1570,4102,1904,6852,5401,5943,7667,4208,4846,5058,6250,4463,1290,4205,5383,4935,6072,5309,5007,4771,5208,6317,9029,7749]),(146119,[3871,6626,6825,6016,5819,7320,6523,2766,5843,6226,4285,6459,3384,3187,3919,7386,2499,7059,6047,7211,7750,8069,6247,5190,3766,5826]),(132458,[6741,3681,4931,1735,4438,2805,6283,7356,3523,4931,6124,8041,8936,2917,5119,4370,4780,7136,4701,4810,5704,6808,4124,5274,3458,3732]),(139257,[4904,2578,7891,3694,4595,6620,4519,3930,4572,6205,5515,5703,6715,6977,5338,3980,6307,2565,9326,7536,4836,3143,6490,3568,4775,6975])]
private def n4_8 : LNR := [(129950,[3923,3972,6005,6449,4383,4527,4580,4997,6331,5079,5249,5178,4903,5798,5088,6404,4056,4114,4943,4374,4897,5595,3973,5186,5600,4346]),(127931,[5385,7931,4902,3771,4404,8310,4392,5525,3512,6665,5333,3754,5571,3991,6396,6538,6235,3422,3390,3386,8219,2409,3273,4598,4958,1661]),(127672,[3765,6564,1290,2375,3064,7641,4720,5868,8469,3138,5662,5642,5227,4998,1070,5558,5251,6530,5076,4877,3059,4359,4836,4943,7443,6247]),(131886,[6205,6588,3896,4618,3529,1912,3267,4421,3096,4858,4181,6731,3876,6841,6455,6465,4007,4567,3191,7368,4921,5210,9566,4908,6929,4280]),(147978,[3098,7269,6343,6848,6007,7284,5476,3018,6055,6246,5857,5476,5339,2907,3942,5750,3879,6701,6342,6577,7426,8417,7866,6208,2858,4789]),(134821,[5237,4756,4611,6769,7308,4676,2149,6427,5234,6145,5592,2484,6838,7055,4062,2273,3886,6224,2804,7089,7212,4362,4133,5218,5105,7172])]
private def n4_9 : LNR := [(133569,[3991,4860,5962,5731,4427,4277,5081,6144,6267,6529,5013,3780,6034,5476,4670,5942,5099,4326,5337,4297,4282,6119,5631,5006,4759,4529]),(134009,[3760,8915,6184,3513,5252,6759,4250,4993,1842,7205,7279,4164,4913,3826,5620,6290,7072,3877,4943,3636,7925,4092,2905,4491,7246,3057]),(128258,[3825,4537,1623,7998,8605,5382,5281,5749,3389,6285,2758,7482,4980,4128,5778,7249,4275,4406,6559,3028,2060,1515,4993,6258,3577,6538]),(137382,[6334,6940,4253,4281,4041,1443,3247,4405,3400,5323,5424,6632,4187,6335,6710,6767,4122,3525,3540,7266,4736,5207,9685,7111,7097,5371]),(128858,[4632,8267,8197,4932,5605,2763,6699,4181,6037,2487,2019,5930,4668,6425,3548,2447,6892,4804,5167,3631,5368,3416,4359,7731,2928,5725])]
private def n4_10 : LNR := [(133771,[5535,4840,4840,5551,5267,3841,4796,5314,6013,5151,4206,3469,5558,5467,4949,6789,5947,4823,6463,5888,4923,5648,4777,4601,5317,3798]),(139316,[3251,4634,5825,5175,7300,7299,7609,9310,5317,2114,5018,2809,4123,4961,8513,3568,5302,1939,4211,5205,4393,8262,6314,4724,6017,6123]),(128111,[3883,5124,1464,8966,7354,4912,4023,5811,3035,5332,3807,7811,4674,2772,5740,6707,6544,3745,6377,3522,2720,3737,3758,5565,2630,8098]),(148299,[6118,4938,4494,6443,4907,3653,8451,4213,7667,5405,8926,4707,4546,6963,7427,5657,6345,8049,5423,1765,7468,3672,6755,2988,4844,6475])]
private def n4_11 : LNR := [(128246,[4711,4453,5574,6066,4480,4806,3385,4791,5895,3640,5544,6112,4232,5427,4950,5710,5096,4599,4892,4109,5337,5692,3512,4609,5443,5181]),(115273,[4629,6402,4784,2573,3793,6787,4034,3229,4069,6996,4412,3102,4413,2295,6357,4839,3791,3191,3781,3414,8033,1657,3875,5379,6246,3192]),(141841,[5831,6457,5310,6700,5879,8043,6416,2382,5323,4667,4787,5844,4177,2780,3764,6739,3208,6277,5528,7631,7862,8181,5780,5388,2344,4543])]
private def n4_12 : LNR := [(130185,[4260,4473,6706,6345,3340,4631,4962,5553,5178,4508,5233,4684,5149,5191,4990,6181,4363,4866,4329,3806,4821,6037,4476,4921,5603,5579]),(131070,[5768,6397,3178,4688,4074,2805,4088,3247,2344,4127,3691,5673,5932,7482,6702,5836,4203,4477,3859,6106,4381,6110,9779,5095,6912,4116])]
private def n4_13 : LNR := [(131887,[4176,4145,6443,6199,4204,4527,4317,4943,6435,4898,4486,5592,5317,5320,5595,6515,4124,4622,4664,4573,5074,5783,4049,4864,5963,5059])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 4096 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 16777216 5137 686107994 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 16777216 5137 686107994 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 16777216 5137 686107994 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,3,4,5,6,7,9,10,11,12,15,16,20]
private def cB5 : List Nat := [0,0,0,0,175,0,0,0,0,175,175,0]
private def cA5 : List Nat := [0,0,0,0,2,0,0,0,0,2,2,0]
private def cWK5 : List Nat := [40000,40000,40000,40000,41750,40000,40000,40000,40000,41750,41750,40000]
private def cBK5 : List Nat := [20000,20000,20000,20000,17500,20000,20000,20000,20000,17500,17500,20000]
private def cSh5 : LNN := [[11,0,1,0,2,3,4,6,7,8,9,7,11,2],[0,11,1,1,6,2,3,5,11,7,8,8,7,3],[1,1,11,0,4,5,6,3,9,10,11,10,9,5],[0,1,0,11,3,4,5,2,8,9,10,11,10,6],[2,6,4,3,11,0,1,0,2,3,4,7,8,7],[3,2,5,4,0,11,0,1,6,2,3,11,7,8],[4,3,6,5,1,0,11,1,5,6,2,10,11,9],[6,5,3,2,0,1,1,11,3,4,5,8,9,11],[7,11,9,8,2,6,5,3,11,0,1,2,3,7],[8,7,10,9,3,2,6,4,0,11,0,6,2,11],[9,8,11,10,4,3,2,5,1,0,11,5,6,10],[7,8,10,11,7,11,10,8,2,6,5,11,0,2],[11,7,9,10,8,7,11,9,3,2,6,0,11,6],[2,3,5,6,7,8,9,11,7,11,10,2,6,11]]
private def cU5 : LU1 := [[(2,4,6,20000),(2,8,10,20000),(2,8,10,20000),(2,4,6,20000),(2,4,6,10000),(2,4,6,10000),(6,7,9,10000),(6,7,9,10000),(6,7,9,20000),(6,7,9,20000),(2,8,10,10000),(2,8,10,10000)],[(3,8,10,20000),(2,8,10,20000),(2,8,10,20000),(3,8,10,20000),(7,10,11,20000),(7,10,11,20000),(3,8,10,20000),(3,8,10,20000),(7,10,11,20000),(7,10,11,20000),(2,8,10,20000),(2,8,10,20000)],[(3,5,6,20000),(3,5,6,20000),(7,8,12,20000),(7,8,12,20000),(4,4,10,10000),(4,4,10,10000),(3,5,6,20000),(3,5,6,20000),(6,8,13,20000),(6,8,13,20000),(7,8,12,10000),(6,8,13,10000),(3,9,12,10000),(3,9,12,10000),(6,8,13,10000),(7,8,12,10000),(3,9,12,10000),(3,9,12,10000)],[],[],[],[(10,11,13,20000),(10,11,13,20000),(10,11,13,10000),(10,11,13,10000)],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(789582,[16977,21005,21390,20235,25090,18392,19453,22391,19559,15973,20728,19134,21327,22416,18593,18464,20045,18474,16652,24646,23535,19893,15674,22865,19724,23542,18286,21733,22329,18466,19775,15706,18904,20140,18024,18932,18799,14360,17408,20543]),(758993,[24351,10970,15836,26816,21560,11890,29137,29069,17056,16239,17574,18205,25046,17538,9719,16916,20405,18736,28054,12145,19587,17918,10637,20543,15642,18826,18901,19184,12444,15863,7716,17521,31395,17740,18293,22679,20696,25400,22859,17887]),(747336,[10219,26467,11669,11698,12156,21096,23223,18540,15052,16468,26457,19587,14148,19336,22137,18459,23524,20376,21728,18250,23723,20759,22462,13520,12865,25303,36437,19845,16693,17803,17917,15172,14296,23196,10120,11070,14943,21645,25105,13872]),(753280,[18108,16238,26355,24465,17361,11711,27097,28920,20778,17453,17739,16488,25635,22362,9022,12819,27163,19174,25318,18770,16154,24684,11835,19699,14931,7784,22828,18056,10630,16983,9754,19267,28189,15683,16834,19693,16456,28082,17148,15614]),(832514,[17902,25252,17497,25111,22428,11903,24643,16593,14405,25722,27699,25706,20378,12325,19774,26837,24575,23316,15219,17647,21232,34412,19838,21286,26104,24395,15301,12855,22324,21807,19484,28271,15178,15891,27034,19571,20773,26296,14365,11165]),(724879,[17882,18719,22642,20310,25221,13277,12421,18364,27488,18802,12229,18055,24009,23912,11397,20181,16539,19544,5064,9151,11777,14564,22745,8533,15455,21225,23256,16108,22309,18221,17642,24262,14179,21513,18741,12684,28722,16321,24095,17320]),(740794,[19912,15050,26949,16387,22785,26261,18070,15854,17543,17921,9967,11347,16600,14105,24502,14980,18561,31367,18389,12235,18653,19389,20366,16900,34288,24086,14372,11843,12516,22172,16864,8326,20385,26287,15565,14120,12227,23487,16768,23395]),(791029,[23472,14363,11530,17329,25690,18769,13229,19590,27899,21775,19955,24382,14563,20893,10801,22254,12508,25775,17884,23454,29229,13813,30911,20701,14862,17802,19511,20184,15793,20434,29703,17886,23265,12110,16109,27049,13544,30838,11497,19673]),(790041,[17967,22993,17333,22818,20185,11212,12036,11695,26145,22223,17131,20789,14984,19018,28807,10514,23707,24059,30411,18833,13581,15971,23822,24828,13594,21133,23636,17607,22500,28344,13478,18738,28828,15406,26787,21618,22081,9590,14715,20924]),(768987,[16257,10198,29683,12720,7883,21746,17538,16295,24091,23557,23207,30120,11843,17187,17536,18398,14875,16706,20389,22146,15960,23692,8536,20523,16377,25896,17164,16867,22330,22552,19745,18531,14560,12591,16468,23615,22072,21306,28454,29373]),(791818,[16550,29773,18248,26123,12185,27918,30673,26034,16205,19190,19856,24673,16417,15945,18980,20505,12391,13290,14452,21727,12172,16182,24282,13394,17283,15647,14190,15533,19832,21440,24779,22102,29987,30410,16555,24333,18874,13732,15849,24107]),(815047,[24911,25166,11110,22995,16538,19411,11335,12294,26637,21322,16225,25541,20343,22707,22737,10795,26133,29753,29297,23795,11525,14336,20830,24325,16866,19026,19726,23285,24981,29334,10305,21487,23481,22372,24837,15024,21105,13075,17322,22760]),(796320,[25985,15304,17304,20339,18593,29555,18253,19702,20002,14371,21249,18887,22353,27173,30862,25377,16789,18498,14246,26494,15212,20826,18232,23362,22595,11655,23488,17915,8967,12487,18256,19015,18130,14216,31688,21956,20262,15549,28704,12469]),(834990,[30407,24496,18104,24277,17275,9408,21062,18747,12910,24434,22155,25350,25881,14860,19665,29678,22299,17914,20023,17592,21586,30020,20127,20853,27034,28622,21021,14746,15033,22986,18808,27851,9657,20951,23036,23324,21940,20401,10312,20145])]
private def n5_1 : LNR := [(773901,[17037,19453,19131,19193,19966,15357,21548,18637,17166,13504,23426,16426,20544,23678,20072,14725,17708,19394,18261,22665,22266,17965,20133,21034,23140,21481,17909,22457,18554,20754,19993,16794,18437,18439,19259,18561,21977,14879,18814,23164]),(748874,[12238,31627,13656,13809,14391,19669,23028,21315,20929,18860,22671,13905,11414,18001,14479,24623,29282,21773,17498,24940,21294,26163,22931,19900,8895,22112,25291,21493,15851,14147,13921,13589,13741,23729,9845,10035,12834,19225,29633,16137]),(762225,[15884,26656,11052,15982,22940,18740,19085,22326,13831,13477,19576,20032,15229,18451,24079,20034,23878,18666,17455,21426,16349,20419,23118,19967,12450,27786,35740,19108,22092,16915,10016,15862,10753,27490,4890,20134,13922,23087,29279,14049]),(794653,[25815,11870,12176,19284,24171,18268,17137,22760,26190,16003,24517,18758,17260,16412,13548,21685,15587,32552,12101,23229,20233,8424,27465,22310,13630,17239,21142,18409,23494,20075,28382,21419,17290,17401,15804,27502,19617,31141,14238,20115]),(837953,[24622,23500,13921,26792,18098,10814,24911,15049,10613,26331,24637,26304,27185,17115,21605,31431,20596,23957,16173,18070,21412,31779,21879,20123,27228,27133,16311,14152,24641,20483,20023,23837,17247,16366,25236,12880,17122,24020,15120,19237]),(734106,[10709,18581,21424,26208,21014,15737,14182,15311,33215,21086,8975,17683,20856,22636,6507,19647,16165,15542,7983,10077,18733,22733,25475,4641,21962,17972,22512,22390,20452,22081,16760,22997,13891,18675,21692,15468,24515,13622,25521,18476]),(752084,[12789,24863,19195,13540,28294,23094,12550,24639,16662,23534,27735,9918,18166,19011,17081,17365,20041,5271,29444,13680,9444,13862,20652,25287,24248,14704,9842,20235,20333,26970,20925,27986,17636,12838,19430,15264,14378,25884,20762,14532]),(766516,[22866,16450,17519,25149,14607,25000,16790,21847,17177,22607,20099,18301,16767,26011,31261,23150,19901,19601,17114,25576,14160,18487,13933,15427,21987,14339,22044,14582,12436,10991,27194,16146,15365,4982,26856,23382,18842,13457,31475,12638]),(771213,[14269,22517,11635,17184,17280,20644,14164,13998,25992,28805,17088,23335,20890,20210,23353,10717,23352,30830,27193,23570,15912,15792,15630,19913,10031,21199,19359,19488,23719,26086,9833,19195,24267,20222,26440,20787,23133,8807,9603,14771]),(800874,[24944,15802,30527,6200,10638,22211,13042,12015,19927,21900,25880,33502,17642,21372,19216,15027,16396,14026,19992,19820,19693,27312,12858,15457,17551,20873,13903,22659,25476,21803,14307,17602,23471,17270,15921,26268,20007,27844,28096,32424]),(784520,[22830,14572,32773,9751,5768,23175,8551,19757,17175,15848,22684,22356,19420,15476,19496,24459,18014,12039,18562,20185,23117,22898,14842,19181,16567,18018,19785,22263,27992,28489,13904,12741,20341,16700,23298,22120,22357,26161,23912,26943]),(784164,[20191,23648,14941,17312,15195,20610,16256,12970,33192,18230,13480,21466,23389,17191,29990,17892,27561,27068,28199,20308,14658,10151,16257,22895,12891,22658,19690,16810,21002,27758,12507,22506,23058,18898,25090,14620,20534,10043,11788,21261]),(763233,[15794,14903,22104,22984,21200,15971,17677,11601,26671,18513,10033,20300,23868,23452,14035,16317,13709,13203,13636,10381,20216,17834,22973,10953,15063,24304,25349,20622,15408,24032,26633,28600,15877,24560,23727,11912,26144,19251,30003,13420])]
private def n5_2 : LNR := [(784690,[20965,17878,17812,17952,26989,20074,19979,22871,17756,14955,17746,18757,17460,21508,20533,18233,20048,16525,19505,23433,20507,22751,16797,17111,21305,20945,20160,21531,22037,22403,18861,19699,20905,18851,15622,20501,18096,15087,17754,22788]),(715601,[18881,16519,19642,27021,14591,12583,24202,25475,14561,13870,18193,19015,23913,19433,12605,12549,18162,18453,23276,16804,20418,16915,8780,18398,17839,14959,22436,21720,5459,15582,9589,19429,24529,6100,16199,18377,27618,30485,9540,21481]),(744835,[17975,13222,25887,16028,22308,25894,19844,13515,17990,19133,12967,11843,15999,12773,21140,16454,18353,32846,18149,10669,20074,21141,21450,17331,32250,23788,16785,17126,7915,19790,18397,8719,17689,28807,21334,15796,13702,19930,15322,24500]),(751967,[13246,21423,19188,13523,25969,21672,12137,27100,15617,28951,24712,12006,18424,19420,18384,19720,14308,6990,32722,12535,10668,16784,24430,24495,19583,15593,13185,26664,20990,19809,24708,17140,11402,17356,22519,15489,14463,24395,16221,18026]),(827320,[16702,12982,14883,21401,26745,25859,13051,24625,26484,18003,26984,19394,11645,13571,15395,21742,16334,32403,14613,23991,27045,20400,27028,24769,12722,20128,17795,12904,20080,20730,24158,33403,23772,13618,19833,26608,19207,33090,16596,16627]),(742695,[12629,14403,18335,25592,23744,16156,12593,19920,25403,12935,6881,21116,27625,25127,13663,23311,12989,17851,9702,10044,17443,19218,24383,11450,20894,23741,19866,14109,26294,16602,18565,19999,18822,20158,20527,9063,28119,19639,27984,15800]),(788733,[14826,27205,19759,28271,10961,28211,27335,27545,16891,17472,19067,28174,19052,11913,17836,22941,14455,12917,12514,18003,10315,15174,23681,20994,17993,18208,15300,19068,17209,18423,24357,18608,28174,31669,16780,26964,18694,13225,14382,24167]),(723424,[25142,16105,20759,18257,14451,17531,21859,8232,13467,23184,12315,11302,13986,10625,18311,13841,18893,14425,23860,24922,23288,15941,19440,20944,20867,10842,20465,18458,30794,3252,24200,31043,15070,22245,15397,19119,19829,16393,16340,18030]),(786941,[21770,17833,16586,23353,20492,20136,17820,17546,19061,20027,20216,15023,22015,27632,32481,18605,20320,17591,16687,25730,12221,21466,25334,18100,20937,11837,24114,12789,9974,14046,23614,13659,19592,7612,31767,31330,18017,12547,31954,15107]),(718291,[20366,19206,22694,13941,13654,14056,19393,12219,18442,16511,15432,17460,18038,13587,18243,15946,18172,20702,26963,20478,25154,19948,15099,21011,24565,7076,18241,18688,28687,0,22572,26535,15949,20139,16020,23462,18355,11561,14269,15457]),(798404,[15451,31846,25598,28286,14301,22309,28462,23765,13370,22195,17697,31238,15383,18805,21544,21837,14983,12756,13181,19223,16326,10526,23186,17057,17817,11601,13079,22052,19622,24894,21742,18218,26771,33192,14364,26381,21430,14273,17399,16244]),(741830,[16769,26360,15051,15825,22819,21317,10434,23311,16605,27050,26078,6681,21445,17297,20532,21667,17472,5627,20052,8019,18815,13194,16083,27480,20876,17961,9209,26418,22987,24099,23625,19352,14855,15932,17040,17012,16212,23282,20296,16691])]
private def n5_3 : LNR := [(777304,[18792,20994,20879,19755,21215,21814,19837,20622,20442,20124,23087,17028,18498,20921,16851,20956,20350,16444,20511,22033,25427,18748,21212,17546,19268,22221,18663,16660,20471,14220,17192,16888,21521,18414,18906,17080,17032,14138,16125,24419]),(740131,[20080,18065,18326,17744,22953,16524,14643,25593,28562,22491,3576,20425,21896,25176,11882,14632,9654,15271,16481,10793,20169,24865,27641,5563,15285,24609,18796,15178,23845,19412,20433,24444,15985,17653,22591,11245,22810,18950,23902,11988]),(755930,[10729,16871,28096,17742,27514,28012,17665,16817,18153,18172,16306,11361,9290,10938,24662,12648,18062,34410,15291,14240,21666,25703,18268,19550,29027,20923,15010,11931,9566,24801,16152,20559,21185,22231,22222,19218,14206,20612,18551,17570]),(755173,[9116,24220,23060,18880,24558,23250,9965,19507,14244,23162,29064,8064,21300,20013,15778,23589,15851,13190,29226,9564,5328,12870,17006,26628,18966,16614,13189,26115,24067,20042,26799,21696,13749,17591,18650,16468,17852,22951,20958,22033]),(797637,[22181,23034,16065,22116,22370,8707,22440,11854,14937,24369,25506,28439,24350,17430,19579,27208,19522,16508,16038,19627,17573,27618,18599,14565,29956,22399,16464,16015,18536,20851,16295,19462,10200,28009,27248,23012,20071,23619,7386,17479]),(771135,[23513,10514,27601,9534,10934,20510,18398,10957,18290,23652,23800,28651,21193,15638,19313,12105,14384,13925,14356,22361,19264,21793,18849,16024,15728,19785,14105,21025,27857,24789,11605,13025,20418,17766,20546,24969,14810,27224,31083,30841]),(817824,[13916,29239,24450,25404,13944,21684,30406,23216,14981,22786,9630,28258,15244,14796,21651,21094,16318,13344,15411,20250,15906,16078,27786,18923,18124,16194,18549,24675,18932,25347,27831,15999,32762,25308,18588,27239,22424,11950,19346,19841]),(734654,[21792,13726,17391,17849,11867,12820,21875,15499,18931,17007,13219,17474,12387,12992,23132,22273,17839,20178,24338,25713,19743,13086,7993,18975,30592,13158,21200,18934,28822,5660,27454,29881,15501,18187,14655,17120,21898,12394,22996,18103]),(774482,[27220,16031,19661,19159,14322,27133,18227,18909,18043,20436,23094,19520,22403,34798,30563,20716,26290,20213,9237,21321,14348,17839,20841,23952,20877,14118,14291,14998,8822,10835,20863,17303,17150,13923,24832,25048,16822,12914,27273,10137]),(746476,[29115,14537,19045,17005,15699,16891,21917,13755,12412,21837,11230,12310,17504,11861,20469,13861,16427,20824,27239,25768,26074,17250,17175,21473,24801,6796,19262,23707,27933,8328,24277,29090,15057,24608,12902,17233,20467,14783,19702,15852]),(815408,[22668,8230,11858,21484,24786,21949,12176,21548,29294,11355,19383,24081,14570,19009,16020,26415,23709,23473,15832,22302,23528,17216,29437,25515,14247,16013,22323,21148,20028,19532,32031,16125,21423,20606,16569,23754,16306,33737,13592,22136])]
private def n5_4 : LNR := [(794642,[16875,21998,19046,19981,22900,17668,21937,21555,19620,17357,20119,17899,19047,21118,21152,15269,19371,19553,19065,22039,22826,20133,19663,19656,22657,18916,20752,22040,24095,20062,22214,14710,19796,13485,22416,19173,19390,15202,19964,23923]),(735477,[16939,12106,27595,29404,17201,11341,28048,29102,20362,20041,17600,23184,14329,22136,15821,18091,19898,17572,22894,16626,19397,13931,6871,23389,16389,14222,22383,17595,11909,19260,7867,16562,21959,11310,18903,16849,19643,25664,16111,14973]),(750431,[9643,27037,8386,16160,16210,18992,17641,19896,14814,15805,28230,21858,11255,20107,21322,20299,23302,19693,22061,21284,23227,18411,18166,11067,13508,25442,34410,19360,16616,18197,16042,11586,15597,30211,13807,13684,13441,22215,27645,13804]),(721602,[20773,13078,21407,28666,14414,6369,28408,26327,18285,23944,18437,16923,23593,19250,13797,10370,17096,17202,20251,17825,22957,16875,13396,21361,13412,8403,18460,19187,11528,18189,4166,15755,23523,17710,19577,17652,15223,26400,21141,20272]),(846869,[27606,26483,20196,23422,18589,7268,21331,13776,11986,27928,24449,30574,26901,17594,17689,28045,21418,20833,20103,19675,23186,32044,23372,25846,30363,18266,20115,14793,15085,26224,21150,23183,16118,19302,18660,11916,21973,21116,18440,19851]),(779920,[15593,15137,22701,23837,20977,16693,8820,22353,29836,13771,9735,19632,22996,25567,17970,21522,12993,13327,12824,12459,21125,23473,24067,11024,20500,20050,27354,20673,19393,20936,18407,28666,18060,23066,27179,11346,25786,18300,25089,16683]),(744240,[17212,17893,26538,13325,25143,23693,21602,15941,22974,13491,16182,11103,14722,13283,26051,19794,16472,32421,20193,10191,18383,21715,17696,16349,29052,21125,13684,14699,6638,20599,16108,11480,16647,27950,19194,15518,16627,21248,13875,27429]),(805775,[24731,27675,16967,22065,17956,20707,12326,10699,27614,22424,17026,17638,21873,23650,22865,11271,26879,21430,29533,23180,17111,11284,19489,27647,10074,28455,20635,13025,19547,25023,10636,23547,22636,22299,25988,19752,23188,12302,13098,21530]),(818162,[23616,12408,32542,9781,12809,22583,19960,9870,20941,19990,19769,20683,21915,20428,16103,20815,21014,16519,21441,23836,18745,26856,11647,14444,15059,26752,17827,25727,21533,24972,21882,23226,25016,14441,17032,28237,15427,25210,28879,28227]),(786157,[19428,21453,15266,25273,24326,20027,11957,11296,28539,22126,15860,22576,24460,18286,24938,11660,25481,24621,24880,24579,12417,15926,15526,26154,11322,25895,17430,18614,25720,26958,9034,21067,19704,22990,19567,22763,19119,11613,12066,15240])]
private def n5_5 : LNR := [(792493,[18278,21033,17963,20496,24605,18734,23391,20613,20398,18832,22780,16170,21523,20139,19048,15273,21772,18982,17222,20927,23975,19112,14619,19451,18955,20209,19934,21099,21673,21155,24934,15895,19107,18190,17571,18588,20592,16082,19699,23474]),(719774,[22629,14159,18359,28704,17250,11827,24858,27781,14673,17026,17552,22601,19852,19416,14269,9761,18282,17758,21978,12164,18351,19274,11127,19983,16012,12307,22190,24760,10547,13772,5762,17531,26139,10213,17382,16912,21655,29376,14806,20776]),(757933,[14347,30626,12495,12865,19183,14798,25210,18221,15136,13747,17307,22607,12780,14427,24171,19761,14971,20399,24661,20733,20364,21822,26651,17782,14465,25295,32681,23856,15700,21321,11167,15566,10355,17099,10532,23215,14970,17664,31876,17107]),(818625,[21208,15001,11748,17083,23207,23465,13729,21314,26323,18867,19048,24565,19112,19457,16447,31631,12909,32110,22163,23373,31401,9071,24526,21179,13861,13283,19211,20664,17000,22429,25097,21042,21075,17105,17541,25075,20747,27368,17847,20343]),(827672,[21283,21411,17302,21463,16393,9355,25765,16155,16336,24401,27932,30040,27481,16179,20936,31676,25731,20810,18414,14602,22807,28416,20933,23222,28311,22590,14518,14817,16509,20946,19037,21976,10276,21684,23903,14350,24883,22140,12765,19924]),(734037,[20843,20606,26764,26092,21853,17642,12393,18333,28899,13673,15283,17667,26208,19925,8403,18925,10367,15686,14642,9286,20714,19863,25029,5610,14637,23880,19553,15826,23404,18006,18408,25306,14307,18357,18930,10405,25162,13671,24990,14489]),(767898,[23550,15243,14900,21271,17608,32522,19639,10554,12438,17105,22938,18869,25205,31345,24980,18578,16103,17592,16089,22798,12247,19853,12848,17016,20379,16312,24675,17252,10403,13074,25454,17757,18234,15517,29248,22127,18738,19722,27086,10629]),(758470,[17290,24358,10382,18290,10673,18253,13688,10781,29905,21568,15320,16552,18131,22859,21409,15435,24340,22823,23689,23381,11261,21736,17144,25020,8121,21672,18251,20030,21832,28150,14109,19250,24623,22302,27389,17035,22719,11211,7166,20322]),(804900,[24210,10901,27310,9060,8830,20825,15934,16277,18480,20873,23368,22074,20162,19881,13650,21408,23080,20598,19322,18060,16739,21233,13438,13742,20489,30065,14707,26683,25908,21969,15985,16545,27598,20209,16269,29052,20670,22178,30143,26975])]
private def n5_6 : LNR := [(785991,[20241,21782,24163,19677,22121,20965,23254,21355,18083,20272,20940,17686,21935,17476,22088,17151,16908,19554,16514,19279,26505,18782,18100,20291,14218,15975,20263,19999,19326,19413,21283,18624,16165,20618,22053,17860,19279,14990,19377,21426]),(735701,[8364,26675,17000,11930,8415,19055,24058,24775,18791,15716,21580,19822,8890,16278,15831,22093,14525,22642,25893,22574,20103,20668,19519,17828,17220,28764,33185,14551,14383,16746,15842,16502,5538,17817,12542,20181,16131,18566,27788,16920]),(761477,[16127,23924,13015,12677,22821,21785,15229,23687,17297,28655,21767,6882,21354,19850,22222,24317,16370,7668,28084,9391,15837,10741,17184,23171,22258,22779,8133,29299,21743,19389,22160,22127,16795,16617,22457,18117,14777,23507,21215,20049]),(788155,[24764,14663,10961,17410,24910,22717,12752,16511,29260,17550,22611,25252,17140,20475,11975,25466,12630,25016,16800,24388,31701,11236,29675,25734,17680,13445,17964,17082,13331,21524,24140,19968,20141,15869,15541,25513,14794,28632,13159,17775]),(830321,[22929,20155,24032,20768,19791,6017,26969,11641,12003,24748,24774,24067,25395,21225,23173,34004,26126,19998,19045,16912,18667,28687,24261,18576,23023,25895,18723,21365,17370,26775,22193,24142,13798,18016,19196,21712,24124,18927,8869,12230]),(684019,[22482,11334,15876,11880,14556,12796,21061,7065,14775,20030,10428,13217,12160,12840,19176,18936,17160,17511,23580,27231,21154,19224,16188,16789,20665,11861,17334,20629,28128,3359,24374,23821,19396,24423,15397,16639,19943,14600,11542,14459]),(746614,[29357,19323,9809,16195,22939,26817,15606,22228,13981,17834,16239,20157,21199,28902,28275,19559,25120,11566,8344,22737,11819,20673,17069,18092,23191,12221,23952,15327,14447,19304,20716,14448,19953,6668,22198,25855,18316,11337,23791,11050]),(790287,[10154,28874,18758,27408,10363,27376,27017,23665,14965,15923,16712,28247,21227,14277,22333,16659,17478,8839,17659,26305,13755,16314,26567,18507,22120,16395,7342,20933,17793,18842,21617,18232,28943,27699,15618,22977,26164,21505,15743,18982])]
private def n5_7 : LNR := [(802203,[18728,21387,20487,22772,23034,22520,20995,22430,21906,20111,22626,16232,18646,22113,21799,20443,19288,19363,19349,20807,20934,22230,19478,16480,19466,19175,19688,19978,24680,15525,17228,18782,19739,18095,18066,19646,17205,16352,17374,27046]),(742508,[20328,17111,22508,24759,15247,13298,11832,21797,25735,16008,10182,16876,22940,30018,23972,19544,12472,15872,11534,6850,21112,21548,25898,7338,12373,19825,16630,15990,22283,24695,21272,26956,16820,27238,11181,12288,25486,17126,23898,13668]),(769858,[23569,15520,24689,16072,22264,23930,15443,19237,19106,20505,11384,10384,15313,12516,25729,15393,21097,31956,18965,13471,20711,24496,17772,22458,33515,21163,20144,17656,7770,25744,20076,14073,21483,27165,12469,12769,15302,18015,17575,22959]),(766774,[13947,24730,23333,9480,16259,24801,8520,25172,19146,18819,25961,5070,27706,12436,18120,28827,20362,8174,24534,15984,15730,15145,17512,27275,22796,13170,15930,26985,23902,25131,18194,20090,15270,17141,24263,19104,18587,23394,20040,15734]),(787934,[23526,13689,30951,6618,15529,24329,14881,10779,17597,23388,20720,31981,13907,18080,16894,18828,25801,14262,18173,17351,21533,25568,9798,15309,15414,21886,16230,21971,26306,25895,16555,14593,24445,16798,15935,22714,21233,24000,28301,26166]),(823369,[22102,28466,23056,27325,12914,25389,27500,27708,14984,14410,15704,24571,19217,12177,17183,18954,19558,11391,14915,21070,12633,12398,24971,21899,16849,22618,20079,19593,16937,21008,31731,21273,31051,32333,21421,23204,18824,15269,18473,22211]),(760281,[26052,16748,15601,16499,22291,28682,16666,19961,15863,18173,24474,19671,21149,30220,26602,19821,24301,18353,16854,23863,14723,23305,18592,18483,16540,14552,13068,9789,7528,10814,22725,15590,19348,14260,27408,24142,15360,13424,30113,8673])]
private def n5_8 : LNR := [(801130,[22025,21405,20825,19454,23582,20612,20990,21359,19587,15812,23446,18179,19121,21825,19228,14486,21866,17961,19301,23015,24265,18013,15308,19064,18053,21474,19302,19666,19251,21619,23609,18195,16655,23478,21470,17459,21331,17345,19346,22148]),(722825,[21780,11953,23824,25673,16340,13998,29453,25489,12797,12943,12509,16609,21893,21275,9310,16843,22934,18415,22504,15360,16854,12109,10682,20875,16643,12652,24110,23053,10547,22844,7659,20490,21008,12929,21926,16788,17415,27477,15978,18884]),(740149,[11092,27974,7114,13891,13576,21029,21818,20874,14168,13980,22921,16835,13060,18256,18959,21816,24176,22505,18960,20250,18778,23271,23641,18916,10382,26557,32818,23869,19690,13761,8511,17066,10284,22436,10362,14429,14613,20750,27291,19470]),(862458,[24387,20218,17858,21539,23097,10646,27474,17805,15066,22577,23203,28186,29696,16783,23948,31550,21119,19711,19378,19033,16333,30083,18451,23468,28715,32381,21777,14594,24971,20424,20977,23430,14495,20864,23715,18905,20796,26360,13156,15289]),(733296,[16072,16816,20836,19475,22105,12355,16096,18014,33062,13048,9123,19129,23482,22054,8482,19627,16990,12763,11074,10972,18890,20651,24571,9206,18662,25487,16156,17549,19868,16385,20122,22331,20162,20081,21801,12881,31866,16632,27511,10909]),(810657,[16949,24820,16431,19699,19430,20085,14691,13568,31505,24528,19275,17077,17035,17684,23651,9735,28386,27842,23878,22743,11685,17993,20978,26574,15234,23277,21184,15247,25559,26269,11081,25812,30403,18413,27740,20064,21066,14845,14437,13784])]
private def n5_9 : LNR := [(788796,[18117,19995,21160,21585,22713,20018,22722,20634,21090,13835,21319,16659,19973,21484,19874,17561,18836,20524,20125,21993,22043,20989,17590,19098,18435,19993,16810,21340,23693,19054,24266,14826,16877,18381,24039,17359,16501,17449,17124,22712]),(703722,[24261,14090,18421,28325,21237,13864,29793,26023,11342,18346,15183,17378,17278,21338,10769,14870,16939,17319,20775,11486,19576,15140,9462,20790,13426,16253,19587,19328,15604,20764,3200,14330,23218,10458,19040,20348,16061,27966,14257,15877]),(814183,[26105,10553,6747,15955,21039,17946,16545,23097,26727,15331,25275,18248,19167,16106,12629,24464,11884,28577,18402,23422,29907,12271,26020,22675,16346,22291,16226,23386,14313,21582,27857,22348,28017,19628,16089,29302,20846,26913,21662,18285]),(815183,[19713,25428,16163,21675,14961,10815,24461,16864,11960,21162,22443,26781,28654,18865,22205,26180,24621,21492,19358,19476,21776,32556,21854,15843,27559,25922,15763,16142,17392,17548,22121,25077,13442,13200,19104,20342,25553,27969,6965,15778]),(749897,[27899,20642,20347,18744,20171,22881,16244,18137,16776,20858,27349,18264,22742,27914,25006,22453,21972,23957,12614,23520,6634,11936,15739,15153,18909,13327,19319,14258,8504,7926,22568,13235,14918,12673,23623,21019,26415,13303,27065,14883])]
private def n5_10 : LNR := [(795680,[19669,20519,21965,21023,22460,21752,19862,21182,20359,23625,15906,19271,19460,19048,18246,17917,21373,18271,18065,20052,23920,21991,18002,22974,17502,22168,20107,23240,22198,15301,24196,12810,18917,19720,20170,19158,18593,17038,17505,20145]),(729335,[8318,25471,15106,12980,25544,22519,11317,24832,18317,24046,20488,14055,22443,14414,19618,15779,18034,3064,26122,16749,11634,11039,20998,25044,24283,17426,6261,24495,18268,23094,24443,21753,14093,13381,16249,14396,19640,30499,19011,14112]),(787127,[20679,7913,7827,23683,20957,24454,7957,21947,18431,17910,26251,24983,11837,21428,11977,21371,20397,26776,16659,18553,32348,13443,28649,23460,18137,16891,16745,18162,15260,25041,25717,22192,21204,17115,13257,25009,22661,21569,15535,22742]),(691594,[22062,10956,16114,11613,17510,16056,20651,9398,7324,16902,13429,15381,15558,14336,19260,15795,16350,19508,25612,27610,20743,16351,16502,16366,22831,11131,17756,15960,32553,5375,22449,27143,22044,20583,17955,11559,18386,16371,14119,13992])]
private def n5_11 : LNR := [(780048,[16485,15576,19584,21661,24171,19628,20512,20557,16897,16786,24874,15823,19554,18607,19456,16875,22506,17649,15892,22229,21636,18883,18248,18920,21397,19343,20490,19858,21734,23001,19915,21813,18765,19657,18811,18240,18389,12857,19660,23109]),(728483,[22986,11250,21934,26645,22278,12888,27652,30328,14873,19321,22103,17546,23672,18932,10538,15835,18752,25103,22435,14093,11913,16141,11837,16160,9727,12782,23625,18211,15055,13617,6495,15783,22641,12427,19723,20297,20274,27527,12786,22298]),(827214,[24322,22957,19247,19924,18598,6154,28549,17100,11749,22993,24551,27131,20317,19648,21346,32255,21220,21346,21057,19113,17863,28740,24945,15529,27144,26209,18617,16243,19445,28668,23313,23031,16279,14266,25296,17914,20527,20894,9631,13083])]
private def n5_12 : LNR := [(779094,[14813,18717,21829,18804,22142,21484,20228,19136,17614,17974,21951,19478,23036,22047,20405,14710,18906,21481,15220,21516,22300,19029,18537,22017,20911,22132,18255,19484,24795,16291,19930,13874,20322,19299,19162,15526,18928,17260,17929,21622]),(805761,[17043,8017,15240,19244,18104,20530,14425,24415,29451,22526,22314,25711,11239,18489,16051,29815,16200,28195,14473,23658,27556,7887,28231,27564,18496,15925,25911,17410,19121,19393,25677,19757,17207,14513,17099,23202,20807,27313,15148,22404])]
private def n5_13 : LNR := [(797021,[19656,22029,20725,18646,22516,18840,21527,21064,20133,17235,20269,19322,20668,25229,16644,15099,18820,18253,18211,22495,22149,19878,18191,21336,23503,18497,21941,20387,20125,21337,22565,19606,20386,17901,18344,18814,17033,13587,18423,25637])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cB5 cA5 cSh5 cWK5 cBK5 cU5 16384 40 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWK5 cBK5 cU5 268435456 19331 14947502440 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWK5 cBK5 cU5 268435456 19331 14947502440 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWK5 cBK5 cU5 268435456 19331 14947502440 cN5 5 9 = true := by decide
private def cW5 : List (Nat × Nat × Nat) := [(4,1,501),(9,3,12849),(10,5,1806)]
private def cP6 : List Nat := [1,3,4,6,7,8,9,10,11,12,13,15,16,20]
private def cSh6 : LNN := [[11,1,1,2,3,4,5,11,7,8,9,8,7,3],[1,11,0,5,6,2,3,9,10,11,7,10,9,5],[1,0,11,4,5,6,2,8,9,10,11,11,10,6],[2,5,4,11,0,1,1,6,2,3,4,11,7,8],[3,6,5,0,11,0,1,5,6,2,3,10,11,9],[4,2,6,1,0,11,0,4,5,6,2,9,10,10],[5,3,2,1,1,0,11,3,4,5,6,8,9,11],[11,9,8,6,5,4,3,11,0,1,1,2,3,7],[7,10,9,2,6,5,4,0,11,0,1,6,2,11],[8,11,10,3,2,6,5,1,0,11,0,5,6,10],[9,7,11,4,3,2,6,1,1,0,11,4,5,9],[8,10,11,11,10,9,8,2,6,5,4,11,0,2],[7,9,10,7,11,10,9,3,2,6,5,0,11,6],[3,5,6,8,9,10,11,7,11,10,9,2,6,11]]
private def cU6 : LU1 := [[(1,8,10,20000),(2,7,9,20000),(1,8,10,20000),(2,7,9,20000),(3,4,9,20000),(3,8,12,20000),(3,8,12,20000),(3,4,9,20000),(3,4,9,20000),(7,12,13,20000),(3,9,13,20000),(7,12,13,20000),(3,9,13,20000),(3,4,9,20000),(5,6,8,20000),(5,10,11,20000),(5,10,11,20000),(5,6,8,20000),(5,6,8,20000),(6,9,11,20000),(6,9,11,20000),(5,6,8,20000),(1,8,10,20000),(1,8,10,20000),(3,8,12,20000),(7,12,13,20000),(7,8,13,20000),(7,8,13,20000),(3,8,12,20000),(7,12,13,20000),(2,7,9,20000),(2,7,9,20000),(3,9,13,20000),(6,9,11,20000),(6,9,11,20000),(3,9,13,20000),(5,10,11,20000),(5,10,11,20000),(7,8,13,20000),(7,8,13,20000)],[(3,10,12,20000),(3,10,12,20000),(3,10,12,20000),(3,10,12,20000)],[(3,10,11,20000),(3,10,11,20000),(3,7,13,20000),(3,7,13,20000),(3,7,13,20000),(3,7,13,20000),(3,10,11,20000),(3,10,11,20000)],[(4,9,10,20000),(4,9,10,20000),(4,9,10,20000),(4,9,10,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[(6,7,8,20000),(6,7,8,20000),(6,7,8,20000),(6,7,8,20000)],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(627421,[26848,21883,21458,27018,25340,20162,30044,21842,17407,24223,26753,24418,26624,22517,23304,27282,27296,21851,23690,30117,23388,26682,22497,23777,19470,21530]),(619418,[26806,17647,16776,8141,25543,12950,17175,23924,35432,27441,29375,30513,27918,28452,27108,18092,25772,25900,17152,24568,31139,37724,14698,16626,28524,24022]),(623437,[20719,12960,18906,16925,25779,15301,19379,14635,35615,27512,26867,27995,33683,27060,25075,14248,30593,23349,21234,28306,35386,24246,15378,21905,36618,23763]),(657299,[11934,35369,27815,28209,15274,23178,34626,36183,35554,17428,19995,31185,29523,14403,18513,32946,22060,33840,25030,26128,24550,27366,11893,24177,19496,30624]),(639279,[20680,32507,30346,30128,19837,24513,22006,31457,23160,27626,26500,15613,21858,32073,27408,23628,28452,25527,35777,18843,28710,29191,21173,13908,28358,0]),(634640,[15628,21039,20154,22483,26850,11401,25883,28549,27624,25363,29360,16872,3943,33467,22594,30697,18626,27127,22547,35230,25828,19007,35630,31272,30735,26731]),(599034,[24311,15636,17919,24572,20995,42622,33396,29686,26306,4614,25512,17154,19645,22113,23821,19047,27540,22953,17162,24868,30508,17218,23566,16118,26325,25427]),(703279,[36824,35131,32438,13713,23811,30164,36107,27202,19491,33437,18129,18851,25300,18159,23032,17386,26992,20082,27868,26854,29474,34357,30640,26402,32921,38514]),(707754,[28981,15487,26121,33333,27813,29532,21101,33173,32620,28351,38855,25716,31396,37942,17787,27484,22692,18480,33163,16488,19882,33036,26027,27399,17015,37880]),(674498,[26005,20566,39547,35264,30009,28296,17135,18451,11631,23862,25759,35335,28638,24561,25319,18035,15857,46368,17276,28161,30408,22204,27876,26642,28641,22652]),(564301,[26782,25339,22067,30514,22801,16632,20558,12868,20805,18481,8125,36420,13304,25339,28200,22907,16185,8120,29904,16889,25134,21124,32589,10710,23311,29193]),(641880,[32254,29747,30517,28795,31513,23598,22193,21948,19625,30453,30760,30007,25818,28203,23826,17487,14708,45327,11772,20896,19234,18306,28504,15089,18683,22617]),(686330,[24401,12102,20840,37248,33290,24465,21700,33886,28620,26044,31187,26591,31443,27106,21678,15655,28087,22809,41365,15255,20318,23574,28723,36661,19350,33932]),(599869,[16922,27742,32094,18739,25413,21414,26576,17864,19377,20679,22935,11564,17707,33536,25059,17158,30381,29902,42356,14278,28826,23411,22739,26849,18013,8335])]
private def n6_1 : LNR := [(640148,[29803,22574,15501,28637,22428,26453,23930,21462,22037,27135,21235,25319,26776,23520,23988,27240,25406,27100,26683,27255,24432,26213,23244,27995,23947,19835]),(634068,[25172,27884,28817,28280,28865,19169,19623,17043,23390,11359,27418,17410,25108,15434,28622,39489,33576,23540,17684,14823,20666,28631,21309,31568,29711,29477]),(598152,[19395,9873,20442,25022,24976,42213,27847,28222,20001,6831,23758,18297,21628,28397,28798,17200,18414,23541,18168,29037,20464,28697,22468,18507,31028,24928]),(595906,[26616,24354,33259,24703,17082,24096,10443,32377,24433,24363,16401,22960,24588,23877,26928,15911,29069,16438,19897,32815,19777,12516,14713,34404,19023,24863]),(642074,[11564,33922,23986,22221,12360,22911,29566,29721,28810,19556,13115,30871,32993,26237,15827,29104,25960,34627,25561,25695,19216,28958,23376,20118,22927,32872]),(624625,[19822,33684,31165,28070,31884,21796,25096,29701,17760,27387,22921,15454,20210,32759,25747,22149,26527,25412,34219,17424,25981,31857,14080,17134,18275,8111]),(590100,[24196,20373,24948,30857,20467,15584,26486,22890,24598,20512,9845,32290,20315,23041,32500,25806,6858,12046,24643,12950,34148,25877,31836,20998,22788,23248]),(607624,[16851,25979,21390,16022,26957,37211,10417,23690,19892,33456,23069,30196,17248,12627,21173,28288,25280,20007,34803,21902,25851,18693,26889,13209,27859,28665]),(713298,[31544,37371,31175,19265,34018,30656,35280,18768,24160,27871,21189,23051,28729,24301,26492,16598,28967,13855,26999,36252,25687,32143,34118,28559,25257,30993]),(678881,[30139,16744,27786,30392,25600,26178,23533,30793,30191,24503,41620,24276,34088,31574,17593,26235,17229,18455,37588,17965,18399,27230,25215,28487,13821,33247]),(644415,[13409,24086,21595,14548,28650,38693,15336,23167,21262,37207,29704,29762,21470,16277,29899,32010,26671,23161,32041,23631,27878,16210,28081,17824,23049,28794]),(550722,[19568,20128,22826,28302,18181,16698,33201,11877,18959,24855,16074,32142,21391,22371,26216,22029,11976,7813,20619,14254,26511,21058,29210,22014,18538,23911]),(581918,[25847,17058,14585,22686,20777,36751,36771,31428,19295,8968,30112,17589,19336,21814,28213,18509,23878,21951,15491,23633,19519,22463,19396,15418,25535,24895])]
private def n6_2 : LNR := [(627004,[28271,24609,16065,25302,21632,26882,25835,19783,22171,25184,26189,26480,24005,22851,21062,26887,23866,24136,24328,28481,24519,27049,21884,29396,19870,20267]),(652534,[16256,27255,19462,34258,32999,13763,28955,30448,24924,30772,27160,13568,17673,33312,15839,32846,22832,22480,17766,37178,27334,11760,33402,26187,27420,26685]),(594383,[25799,17383,15439,22460,24101,38816,33193,26296,23603,8048,25149,16290,22742,30016,28571,18961,24016,23189,18334,25104,19927,17109,21529,13038,26521,28749]),(586596,[30540,25848,32479,24392,10791,22074,12120,32794,26277,26907,19550,22008,19219,20635,27864,15010,28261,18074,16124,29923,18726,15256,17149,31111,18063,25401]),(628026,[11397,33651,23499,21118,9841,22499,26747,28973,27521,20859,14959,26909,35503,27826,16073,29072,22477,37929,22381,24429,18776,28726,21967,20895,21772,32227]),(668220,[27397,21494,37780,29301,33952,26046,22199,19937,10531,24031,30351,33059,25090,25162,25547,18320,17900,44090,15539,25787,33701,24009,24370,25269,20190,27168]),(576824,[24852,17649,22477,27852,25386,17425,28816,18435,21142,26755,6793,29865,24284,26038,28814,26858,13007,15143,19712,9040,30960,20167,31047,23753,16787,23767]),(623553,[16750,28718,20347,16153,27603,35911,15641,28480,19554,36930,25728,25292,22702,8633,22038,30561,25452,22021,31238,21738,31697,16756,26269,13614,26543,27184]),(721493,[34862,28666,36894,13683,24951,31262,37582,20309,30880,31206,18136,22809,25517,24404,24419,21528,31310,20271,26156,34375,25305,36132,37849,24951,28005,30031]),(692502,[32726,30028,28852,18772,27335,24288,36161,22213,20835,35314,17030,19888,26698,20285,28607,16116,31662,21626,27245,31261,17411,37010,34179,24906,32043,30011]),(620617,[13951,22503,21933,15154,29174,37253,12994,25300,21967,34736,25032,27412,22592,12115,28247,32245,22366,22309,32955,25560,24142,17805,28418,16592,24665,23197]),(586859,[28356,19705,38031,17550,14185,21760,14889,32796,25965,25814,21914,24984,22626,23412,29637,19446,22229,15632,18755,33255,15726,14247,16652,33325,16205,19763])]
private def n6_3 : LNR := [(632374,[32475,23145,20856,28102,23452,23321,23228,22144,25356,25320,20824,26467,18377,26500,24381,27484,26653,28320,25169,24242,18770,24640,20440,21957,24982,25769]),(638576,[24597,32760,28275,25714,25592,22590,18000,16466,21805,14555,31319,20563,31538,19921,30296,35591,29796,21338,16068,8532,17378,24196,27235,33305,35421,25725]),(597545,[25063,23223,17134,14344,33046,7735,15287,19176,33030,19446,26991,27863,33377,23622,24728,14031,25052,19103,26129,31468,27166,30124,15655,15860,27100,21792]),(653404,[26642,20925,16021,14518,28686,17234,17969,20670,40194,26871,26666,24699,32400,30423,28566,16865,20224,27998,26537,23614,40493,22577,12747,25919,36178,27768]),(586448,[29137,20565,38965,18281,10804,24842,15840,29079,25121,28326,23296,25994,24296,24523,21230,19450,21700,14970,17599,30300,18693,10886,16829,31935,23534,20253]),(621517,[6219,29281,19620,28045,16757,17162,30592,31331,30895,19033,16611,31073,29306,15390,21711,16598,27965,35234,31525,20863,14109,25161,23901,27901,22124,33110]),(630208,[15292,27818,34852,28335,25058,23622,25560,27165,19555,27339,22658,12245,16117,34316,29802,23883,28929,26043,37857,19583,27279,31327,18149,20620,24429,2375]),(616173,[13874,23521,17849,22175,25643,12011,34687,20771,13370,30322,29489,18731,19129,35954,19425,31165,25267,18381,20946,35021,20145,13548,31145,24652,29154,29798]),(716631,[33045,25215,34226,11386,26707,30738,35300,19795,29126,26949,16631,23783,21730,23339,27472,22946,34207,24238,26387,34522,27255,36349,42615,28626,26117,27927]),(693184,[30400,16702,27383,33802,23504,27067,21658,32064,31203,27642,43934,25382,32579,31881,18306,22819,20634,17851,35548,18146,20175,29824,31604,23572,15894,33610]),(660003,[28895,27453,34545,29228,30725,22017,23694,19128,5959,21967,31388,36249,27877,20655,25143,17760,21116,43204,19603,27941,35222,18373,24505,22946,19279,25131])]
private def n6_4 : LNR := [(633899,[30559,22710,19791,27223,21769,27545,25517,17626,25797,27322,23145,26376,23946,24617,20961,27340,22703,27433,24102,27338,22019,24815,21081,27979,24778,19407]),(640201,[26242,31053,26656,21996,28820,21963,17140,20155,26203,12844,28615,22975,27311,21574,26548,40269,35167,21633,14932,11968,20255,25079,28123,31297,29131,22252]),(613061,[26416,19312,21155,14200,33980,9164,16709,19644,34787,21443,24240,24169,33723,22458,25408,15761,19831,26029,27256,29883,30365,28814,13230,17447,32956,24681]),(590215,[22684,8702,17236,23903,23924,37674,31989,28647,22986,3761,22244,16760,23689,21830,26613,20541,28198,20646,21842,29892,25638,20976,26328,17175,26422,19915]),(589857,[29938,24455,36675,19522,10754,22017,15851,28932,20569,26148,23822,20971,26359,21420,27061,17764,26646,13885,21654,31128,20715,11603,14639,33229,19043,25057]),(644114,[10430,33550,23777,19406,18287,19912,36158,30397,29796,17934,17279,37338,27634,27149,16802,28171,23822,33382,28361,26419,16748,23597,19097,25133,22006,31529]),(626545,[15622,30805,31692,26036,23146,23452,30235,22502,24380,27489,27398,12367,16899,32291,32821,20760,27380,26610,36005,15970,27262,31362,14000,24049,18594,7418]),(634640,[13656,23502,21663,17802,32801,39195,15008,25090,18792,38596,25778,29782,14035,15169,27941,32942,24272,23445,27649,24150,24277,24341,18373,20850,22660,32871]),(709183,[33970,32210,28012,17538,29718,28373,38856,28562,25702,32899,18477,22953,28523,19781,31853,17093,29947,19346,24694,29832,19763,33440,37733,27061,28242,24605]),(567882,[22517,19451,23047,33292,23692,18159,30601,22146,22487,28327,11065,28217,25276,21853,21721,24961,16349,7334,15148,12191,33544,24764,27240,18156,15321,21023])]
private def n6_5 : LNR := [(625730,[32386,23379,17296,25779,22242,25889,24583,21981,23661,25565,23119,25947,22490,23086,18760,27486,20886,27012,25589,25074,23074,26424,20611,27962,24542,20907]),(670098,[27889,26397,29942,28046,33388,23864,17281,18696,28506,18086,26262,23775,25595,27202,28720,41339,37250,25414,15790,11962,16514,26324,23732,30131,29473,28520]),(648621,[16284,33079,19058,31977,30794,16037,27747,26858,22411,25468,29486,13691,13170,31643,19698,31630,19086,19473,23295,38790,28946,15143,27472,28077,29664,29644]),(581888,[20189,16038,20878,20927,28551,42499,29555,27377,23351,4677,24473,17092,24984,27727,20748,16375,19842,19747,16505,25914,24184,22762,21102,19412,26334,20645]),(572317,[29801,22461,31458,18679,12573,21000,14515,30726,20345,29912,18122,17604,26129,25702,24916,17997,29140,17424,14824,30294,18202,13381,15048,31196,14577,26291]),(652723,[12738,37473,20464,22608,19826,22351,30918,32326,32494,22309,18064,36980,35075,24530,22145,25367,21600,39183,21098,25531,15583,19000,25937,23262,20209,25652]),(572049,[24464,23288,22882,29184,20407,18747,26123,13624,21891,23828,7883,28817,23631,27939,29517,24339,12636,11657,23776,12618,30069,21311,31716,17280,17492,26930]),(597334,[12650,23755,22321,18387,28825,35455,14119,24064,18529,39753,28061,25787,19580,10607,22430,30433,23716,20976,24740,23685,20325,22873,22961,14336,24893,24073]),(622920,[14218,24251,22854,19729,27680,37868,10756,22850,26181,36395,27841,24050,18942,9768,31316,30988,16127,26544,29967,24641,24488,22266,23809,16799,25534,27058])]
private def n6_6 : LNR := [(640502,[30419,21059,19224,24754,20190,24224,24841,26517,22264,25461,25546,27426,24008,24180,23895,29041,22328,25863,22830,26971,24287,30315,25181,26358,26125,17195]),(602604,[17573,31408,28817,17683,29127,25110,28862,27321,18311,23040,24388,22513,15988,36619,18463,16225,29669,23837,32962,10163,23341,26430,18387,27949,23350,5068]),(647248,[15454,29200,18809,25140,31100,14484,24274,25203,23481,24000,26984,15854,10261,38460,20540,31744,19762,21826,25995,40062,27202,16601,33344,29870,29756,27842]),(595127,[31822,21468,16232,21480,29712,35136,34180,31573,21033,7928,25010,14597,25169,26770,30196,20294,18396,25835,16126,22438,18032,19627,21422,10825,21393,28433]),(580385,[29488,19296,35844,22385,10919,19090,18534,33600,23401,28154,22233,23138,17188,18357,27909,17660,27693,17266,18091,26548,17904,13893,10413,32013,23537,25831]),(668239,[29577,23325,38606,37108,31624,25681,23838,17163,10431,25548,30888,33761,27411,23739,20339,17793,18709,38590,20291,28403,28233,18457,25043,20551,26680,26450]),(568435,[17619,22738,19800,34238,20143,21951,24776,13193,22882,24677,10239,30511,26092,26749,29284,21964,15910,7424,16345,14561,29276,24174,31252,21074,19604,21959]),(688400,[29466,29886,29296,20812,27655,30737,36718,20299,30137,33226,17432,19875,21232,16711,24461,13189,32714,24441,19867,28173,24455,34514,35246,30186,29030,28642])]
private def n6_7 : LNR := [(624955,[32782,26639,19742,28941,20971,23674,24790,21317,23984,24865,26807,26496,21013,23575,22359,23446,23590,26607,26035,23984,18116,23540,24182,19305,25938,22257]),(635256,[26170,25594,33071,26528,31387,21877,19049,14176,29146,15419,22834,17125,24319,19617,23613,39676,37022,25655,17730,11048,19541,19840,26431,29647,31144,27597]),(639954,[22756,17063,16857,19960,26498,13671,22789,15311,35301,30462,30247,28714,33324,26980,30336,17268,28486,22020,23161,28386,37213,24283,9696,17354,35934,25884]),(599367,[21567,20520,17114,16087,30537,11393,13483,13238,39518,22731,28477,23353,35534,25211,19930,12407,25998,25652,22043,27927,30674,27248,20228,18460,28317,21720]),(646799,[10018,24250,28159,28295,13996,19339,30822,27259,34575,20695,14859,30186,33790,19543,26018,32087,22261,36787,31831,34918,14557,27285,20831,23100,19077,22261]),(621709,[18010,34596,26516,20989,17572,22921,28537,24364,17173,24781,28927,14099,20473,34674,28975,20956,33951,29693,34965,11383,32591,27195,19429,23276,16075,9588]),(711561,[26532,15423,23149,34044,30210,28425,20434,35323,27726,27495,39174,26596,34375,31836,21848,21943,30260,18980,37474,18082,21570,26401,32025,30121,15477,36638])]
private def n6_8 : LNR := [(620472,[28809,27045,17019,25730,21402,26441,23980,17566,28834,27197,24974,21022,26111,22754,23259,24457,21020,25806,25263,25870,20046,24129,23980,25320,22611,19827]),(647882,[24035,26756,30180,28917,26598,20933,24006,16518,24250,15348,33250,26531,25920,17422,28420,39261,34232,19418,15899,14301,15703,25879,24555,30367,35282,23901]),(639836,[22734,18676,12107,15357,29275,9161,18740,24620,32866,26555,29915,29240,31064,25798,34100,19262,32400,23237,18687,30626,37227,33729,16720,18271,25954,23515]),(606561,[31287,29496,32505,22852,9071,23653,12252,31806,23107,22752,24305,28972,16544,24439,34081,16754,24748,16964,18158,32315,20536,14130,16662,34739,18928,25505]),(647780,[12170,30369,27082,22894,12668,19336,33701,33942,36541,18772,19849,32698,30537,17580,16396,29159,22825,36862,25558,25829,22849,26281,24684,21633,19950,27615]),(700435,[36209,30142,32269,19471,32159,23917,36930,28120,21165,31687,14350,15988,27874,13391,26036,19660,27752,24991,27169,30867,24815,38289,30814,25720,27393,33257])]
private def n6_9 : LNR := [(623538,[26863,26489,16206,23287,19837,28301,24237,21077,26369,25620,24355,23316,23726,24023,22399,22689,20840,26799,23886,23089,23421,24487,25607,31320,26650,18645]),(640886,[26187,33115,31911,26669,28228,19330,18779,19122,23988,11631,33480,19665,31470,16072,25087,40694,28274,20314,16578,13320,20622,28316,24484,29647,31168,22735]),(583746,[24684,12734,19455,18870,29890,37687,34037,28258,24763,3628,22790,15271,23445,24037,27482,17797,22720,25279,19484,24337,23884,18185,21631,15506,22654,25238]),(598129,[30617,23207,36007,22189,7084,23199,10857,32076,27072,25771,20374,20046,21123,23211,29242,18919,30051,18737,18066,29827,20454,16073,21339,29345,18000,25243]),(621944,[16922,23435,22308,17721,27826,39113,16826,24295,23597,37501,27193,29909,17451,9301,21501,34636,26121,22666,29994,22739,26133,24089,17733,15915,21226,25793])]
private def n6_10 : LNR := [(622622,[29173,22070,19045,21183,19104,25855,19854,24838,22323,26081,24539,24851,20343,26978,20894,26312,25627,29787,23952,20726,22614,26739,28061,24806,26263,20604]),(631250,[14249,24403,20683,27480,31818,12853,27117,29183,25935,28867,26909,9603,12980,28360,15786,30654,17296,24777,19493,36372,26426,15279,33386,31987,32232,27122]),(601450,[22296,14714,17961,27773,22811,39738,29692,31881,17922,6923,24706,16216,22676,25844,29909,17658,20192,23731,18786,27983,20879,30462,17389,14964,28203,30141]),(591219,[22959,20975,23195,32900,20834,19804,27124,21421,27108,26548,10420,28661,19600,26095,26532,23081,17418,12500,18404,10398,37233,23692,32930,19139,17631,24617])]
private def n6_11 : LNR := [(638627,[29662,26110,15531,27254,24411,25086,27972,25449,24544,25003,24028,28252,24141,19150,21238,25650,26507,25104,24462,23780,27502,22824,23599,28720,22728,19920]),(607344,[26490,26061,28287,18603,29519,19170,18198,15711,19535,11150,25541,18483,32814,20221,22049,39836,30159,21119,20137,13810,14495,23573,25107,32629,32193,22454]),(624006,[9667,36927,22515,29397,9735,23655,27336,24704,30782,21397,17119,26196,38054,23943,14618,26169,27254,31071,24955,28274,13860,28661,22235,17583,19728,28171])]
private def n6_12 : LNR := [(626731,[29236,25323,17532,24062,23045,27272,22435,21048,25819,23653,24653,24662,20200,22280,20395,25188,20741,26876,24013,27094,26080,28043,24119,31015,20945,21002]),(612470,[32646,27684,35578,16576,12824,23636,14565,36523,23270,25273,18706,24484,18226,28149,26172,19138,22183,17164,22748,26211,23570,12572,14259,34477,27075,28761])]
private def n6_13 : LNR := [(633777,[28772,22647,17925,21179,20816,26389,21761,24300,21118,25457,23074,24866,26585,27229,21932,28775,21817,26663,23563,25472,24533,27564,28809,28596,25414,18521])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 16384 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 268435456 24290 15340106600 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 268435456 24290 15340106600 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 268435456 24290 15340106600 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,2,4,5,6,7,9,10,11,13,15,16,20]
private def cSh7 : LNN := [[11,0,1,0,2,3,4,6,7,8,10,7,11,2],[0,11,0,1,6,2,3,5,11,7,9,8,7,3],[1,0,11,1,5,6,2,4,10,11,8,9,8,4],[0,1,1,11,3,4,5,2,8,9,11,11,10,6],[2,6,5,3,11,0,1,0,2,3,5,7,8,7],[3,2,6,4,0,11,0,1,6,2,4,11,7,8],[4,3,2,5,1,0,11,1,5,6,3,10,11,9],[6,5,4,2,0,1,1,11,3,4,6,8,9,11],[7,11,10,8,2,6,5,3,11,0,1,2,3,7],[8,7,11,9,3,2,6,4,0,11,1,6,2,11],[10,9,8,11,5,4,3,6,1,1,11,4,5,9],[7,8,9,11,7,11,10,8,2,6,4,11,0,2],[11,7,8,10,8,7,11,9,3,2,5,0,11,6],[2,3,4,6,7,8,9,11,7,11,9,2,6,11]]
private def cU7 : LU1 := [[(3,5,6,20000),(3,5,6,20000),(2,8,10,20000),(2,8,10,20000),(5,6,10,20000),(5,6,10,20000),(3,5,6,20000),(3,5,6,20000),(5,6,10,20000),(6,10,11,20000),(6,10,11,20000),(5,6,10,20000),(2,8,10,20000),(2,8,10,20000),(6,10,11,20000),(6,10,11,20000)],[(2,4,7,20000),(2,4,7,20000),(3,9,10,20000),(3,9,10,20000),(6,10,13,20000),(6,10,13,20000),(2,4,7,20000),(2,4,7,20000),(4,7,10,20000),(7,10,12,20000),(7,10,12,20000),(4,7,10,20000),(4,7,10,20000),(4,7,10,20000),(3,9,10,20000),(3,9,10,20000),(6,10,13,20000),(7,10,12,20000),(7,10,12,20000),(6,10,13,20000)],[(4,6,8,20000),(6,8,11,20000),(6,8,11,20000),(4,6,8,20000),(10,11,13,20000),(10,11,13,20000),(4,6,8,20000),(4,10,12,20000),(4,10,12,20000),(4,6,8,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(10,11,13,20000),(10,11,13,20000),(6,8,11,20000),(3,8,12,20000),(3,8,12,20000),(6,8,11,20000)],[(4,8,12,20000),(4,8,12,20000),(6,10,12,20000),(6,10,12,20000),(4,8,12,20000),(4,8,12,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(102816,[3320,4584,3881,3423,5466,3388,4314,3680,4175,3858,4072,3275,4639,3274,3110,3748,3836,3840,4460,3584,4071,3452,3930,4973,4550,3913]),(104632,[3153,3240,4060,5168,3348,2963,4196,5379,5011,4095,4833,5646,3962,2673,4887,3547,3080,1299,3313,6266,5337,4586,5149,4960,3171,1310]),(92644,[5131,4319,2397,3555,4638,5025,3171,1937,2633,2992,4719,6373,2791,3357,4528,3259,3655,1259,4128,1498,3139,2276,4450,4723,1526,5165]),(107276,[2020,2253,4239,6703,3702,3526,4135,5126,5857,3981,4946,6074,3515,3280,3949,3934,4717,1797,3074,5007,6178,3929,5300,4727,3103,2204]),(88630,[3027,3395,2692,3140,3081,3624,4627,6003,3838,3182,1814,2085,4527,4629,4992,2302,2456,2197,1108,2472,4710,3457,2020,3805,4719,4728]),(92297,[5791,3507,4538,1684,2389,3800,3499,4525,3094,5684,3155,5138,4660,1736,1006,3327,4623,4059,3293,2121,3776,4758,3048,3114,3769,2203]),(105213,[4733,2981,4642,3296,4012,5300,4028,2780,4320,5246,4745,3213,3585,4035,6517,896,5442,6675,2366,4933,3246,2423,3697,4579,4667,2856]),(109422,[5353,3570,2161,3358,2482,2454,3802,4419,3960,1340,6437,4612,4749,5396,3998,5327,4903,5265,3937,3547,4009,5584,4131,3931,5744,4953]),(101961,[4847,4595,3763,4324,3369,5224,2773,4759,6284,3896,3940,2293,3512,4689,2138,1089,3155,3444,5863,4532,2992,4884,5128,2224,2793,5451]),(97964,[3644,5904,6535,4595,2353,1623,4517,2655,2967,4642,4295,1863,2083,4276,4665,4397,3537,4330,3974,2069,4837,4059,4812,3728,1969,3635]),(88680,[2580,3589,1439,3544,3414,4059,0,1664,3126,4501,3806,2613,2718,4134,2778,5970,2506,4674,3976,5133,6066,2298,3872,3013,4678,2529]),(105194,[4910,4977,3516,5458,3991,4338,2631,4424,6210,5641,4723,3571,3833,5577,2293,1609,2760,3218,5360,4360,2679,5136,3036,2435,2924,5584]),(96375,[2631,3499,4523,3726,4162,1146,3303,5251,4134,3488,1555,5559,2421,3039,4604,4172,5211,5106,5107,5071,2069,2014,2963,2821,3602,5198]),(86346,[1678,3645,2021,4292,3285,3453,4243,6182,3459,3024,1917,2372,3890,5688,4075,2474,3084,3432,1687,1215,3742,3334,2779,3909,4156,3310])]
private def n7_1 : LNR := [(100703,[2875,4179,4056,3298,5158,3730,4749,3308,3503,3968,4356,3750,3780,3761,2680,3422,3521,3569,3907,4071,4758,3901,3206,4310,4448,4439]),(102839,[2653,3156,4071,5033,2523,4146,3937,6222,4422,3574,5796,5305,3358,2167,4522,3054,2702,2840,4485,5412,5520,3959,4551,5226,3002,1203]),(96774,[4966,3475,2993,3724,3541,5250,3237,2132,1575,3618,3649,6164,3918,3669,5015,2515,3636,1883,5799,1685,4488,2639,4957,4205,2569,5472]),(104501,[5755,2534,2982,4364,2181,2774,4833,4376,3324,1004,6688,4478,4099,5840,2474,4895,4164,5271,3142,3695,3132,4047,4098,4295,5457,4599]),(91124,[2133,4181,2662,3882,3351,4288,2899,6069,3209,3791,2339,2541,4058,4689,5164,3008,2930,2264,1180,1250,3326,4407,3132,4470,5733,4168]),(92345,[4958,4062,3860,2778,2620,4037,3672,3895,3360,4322,2038,3821,3798,2054,939,3688,7490,3098,3877,2767,4234,5570,3040,3123,4073,1171]),(106014,[2281,4483,3206,3946,2777,5934,5110,3946,3211,4750,3346,3388,5895,3331,3617,6428,3900,5191,3116,5551,2084,4029,4386,5558,1473,5077]),(93761,[3103,3880,3850,3031,3574,1182,3253,4458,3241,3818,1907,5302,2084,1461,4459,4111,3356,4595,5041,5357,1594,3260,3914,3011,5545,5374]),(102102,[4534,4781,4031,4113,3560,4413,2762,5057,5546,4865,4379,2506,3732,6005,2573,1623,3924,2455,6075,5144,2037,4012,3643,2323,3212,4797]),(99821,[3222,2171,5386,3808,5258,4966,5292,3066,5679,2848,3436,4447,3172,4717,4995,6257,2307,4370,5633,1686,2169,4837,1781,2905,3816,1597]),(99570,[4391,5242,6415,3980,2974,1919,4236,3813,2827,4798,4623,1182,1708,3835,5071,4858,3656,4363,3750,2429,4894,3947,4557,3889,1848,4365]),(103022,[4632,3685,5034,4163,3040,4740,2139,4765,5841,4862,4106,2357,4487,5488,1985,1766,3312,2190,5809,5142,2288,4250,4622,2824,4255,5240]),(98268,[5500,3274,3853,3416,3788,3598,3422,5255,3599,5592,3072,4581,5296,1636,1105,3816,6308,4541,3544,1827,4742,4684,3291,2677,3177,2674])]
private def n7_2 : LNR := [(98955,[2447,4845,3984,4116,4273,4053,4397,2602,3815,3548,3959,3643,3745,3515,3179,3383,4317,3537,4041,4000,4657,4107,2707,3816,4321,3948]),(91730,[5091,3223,3151,3463,3887,4062,3507,1522,1195,2448,3424,5370,5233,4264,5504,2382,3704,1384,5397,2574,3723,3620,4149,4088,1202,4163]),(104023,[1849,4173,3446,3825,2187,6124,4412,3903,3415,3950,2556,3523,5957,2874,2990,5817,3858,5525,3471,4947,1786,4686,5287,6444,2056,4962]),(103482,[4374,3191,1581,2688,2677,3012,4731,4274,3429,1120,7154,3889,3642,5430,3643,4881,5870,4978,3371,4252,3725,4949,4216,3007,4555,4843]),(90751,[2801,3141,1912,3860,3627,3088,3430,5401,6033,3254,1635,2131,5681,4311,4894,3328,3213,2056,1216,1488,4358,2996,2883,4099,4790,5125]),(103055,[5201,2483,3367,5645,4160,4770,5149,1329,5019,4449,3848,3694,3651,3952,4830,1331,4997,6315,2318,4197,2636,2083,5399,4624,5171,2437]),(90766,[3529,2886,1581,3182,3911,3665,210,2105,3285,5166,3434,2872,2955,5104,3127,5648,2269,4986,4060,5200,6354,2296,3825,3040,3366,2710]),(95213,[4004,3162,4732,4348,3527,1505,2935,4967,2755,3380,1632,5331,2112,2179,4491,4144,3559,4835,4463,5748,2437,2960,1514,3665,4972,5856]),(102656,[4320,4842,6603,5924,3395,2207,4046,3926,3285,3170,3012,1106,2569,3314,3877,4421,3390,4851,4053,1629,6032,4607,7287,2607,2994,5189]),(103114,[4947,2295,5150,4138,4518,6744,5574,3831,4150,3941,3497,3788,3362,4046,4868,6505,2378,3314,4431,3317,2951,4270,2076,1530,5037,2456]),(103510,[4994,6442,5760,4328,2838,1624,4877,3662,2945,4667,3711,1346,2223,4115,5247,5443,4061,3093,3744,3247,4696,3808,5615,4432,2956,3636]),(109441,[5016,3453,3892,3717,4771,4872,3681,2523,4361,6018,4745,3413,3954,3776,6880,1239,5521,6124,2461,4483,2834,4078,4066,5253,5263,3047])]
private def n7_3 : LNR := [(100588,[4019,4649,3706,3758,5157,4266,5164,3450,3714,3742,4368,3559,4014,3471,3017,3458,3512,3702,3434,4378,4639,3295,3426,2863,3743,4084]),(86778,[4428,2669,4271,1543,2621,2699,3998,4338,2173,5729,3554,4343,4595,2713,542,3410,5426,3561,3564,2196,3250,4225,3024,3245,3551,1110]),(106157,[4475,2643,4130,4120,4061,5128,4091,3135,3978,5352,4863,2789,4203,3340,5957,1311,5648,6539,3825,3814,3079,1571,4391,5220,5568,2926]),(103251,[2169,3409,4007,4605,2947,6320,4441,3067,2349,4585,3095,3487,5993,2673,2495,5151,2839,6059,2662,5095,2003,5536,5293,5638,2100,5233]),(93792,[1780,3280,1979,2941,3250,3884,4942,6066,3923,3721,1567,2925,4764,5920,4920,3213,2671,2776,1603,1917,4740,3686,3805,3534,5707,4278]),(102939,[4972,5888,6574,3791,2118,2133,4687,3172,3151,5284,4061,1515,2259,3426,5191,5139,2911,3839,4022,2384,5115,3937,5824,3932,3650,3964]),(100603,[3814,2775,4461,4236,5122,5231,5020,2632,5575,3239,3039,3983,3042,4121,5258,5798,2923,3796,5580,2533,2120,5579,2096,2614,4375,1641]),(97687,[3171,3286,4338,4309,5340,1105,3511,4619,2333,4232,1802,6013,1609,3139,4531,4052,4429,4691,4006,5625,2212,3328,2605,2882,4631,5888]),(93964,[3314,4453,2868,3700,3762,1857,3385,5044,3375,3411,2232,5053,1535,1259,4762,4070,4366,4391,4456,5796,1885,3113,2806,2591,4661,5819]),(92121,[4240,2558,1649,2996,4022,3822,618,2203,5066,4816,3235,3027,2975,4644,3341,5597,2637,5208,3507,4860,6132,2701,3450,3614,2251,2952]),(105904,[4698,4951,2364,3878,2000,2662,4199,3974,4341,657,6439,5303,4507,5972,3484,5001,4831,5477,3383,3560,3572,4535,3668,3549,4756,4143])]
private def n7_4 : LNR := [(100414,[3597,4817,4331,2907,5803,3413,3703,3577,4305,3142,4147,3913,4223,3903,3056,3911,3501,3853,3310,4002,3922,3495,3773,4299,3708,3803]),(103459,[2788,2267,4228,5282,3864,3211,3381,5892,4336,4504,5611,5296,2833,2650,4377,3377,3061,2103,2891,5971,4980,4947,5008,5240,3524,1837]),(101539,[5012,3013,3249,3733,4592,5019,2984,2807,1774,4295,3506,6401,2700,5796,4532,3628,4513,1639,4718,2253,4791,3059,3971,5861,2277,5416]),(104671,[3118,2780,4111,5110,3457,3402,4150,6332,5222,3660,5052,5696,3829,2391,4682,3523,2662,2531,4205,5476,5455,4103,5059,4724,2661,1280]),(88464,[2306,3462,2388,4082,2965,3189,3714,5148,4845,3464,1792,3087,4317,4840,4538,2875,2772,2649,1006,1243,4634,3684,2263,4213,4575,4413]),(97025,[5433,3434,4632,2405,3062,3535,3343,4608,3187,5580,2995,4722,5750,1952,1527,3596,5938,3756,3676,2352,4118,4955,3140,2936,4280,2113]),(105353,[3505,4991,2341,5106,3456,4241,5177,3558,2941,4540,2331,2333,6877,3400,4204,6069,4276,4142,4223,5553,2027,4776,4268,5627,1215,4176]),(99306,[3088,4556,3906,4088,3017,4567,3315,4345,5999,5209,4743,2471,3289,5823,1891,2000,3986,2281,5545,4794,1714,3577,4645,2048,3228,5181]),(102537,[4955,5581,7256,4618,2333,2220,3997,2845,3373,3796,3460,1422,2520,3231,4883,4828,3507,4110,3595,2484,5461,4158,6346,3727,3613,4218]),(104155,[4636,4452,3828,3956,3388,4588,2919,4957,6144,5178,4177,2419,4107,5641,2374,1791,3177,2739,6554,4699,2344,3850,4566,2580,3645,5446])]
private def n7_5 : LNR := [(101089,[3057,5140,4190,3270,5535,3973,3949,3763,3952,3222,4547,3670,3975,3069,3373,3634,3615,4165,4000,3545,4431,3890,3240,4226,3747,3911]),(103437,[1533,2257,4170,5590,3020,3079,3119,4845,5284,3886,5627,5511,4063,2148,5214,4003,3777,1763,3969,5286,5655,4793,5229,4540,3208,1868]),(95129,[5315,2844,2536,2991,4766,5234,4080,2880,1970,2682,3257,5455,2320,4121,4378,3327,4541,1636,5072,2327,4058,2465,5088,5178,1727,4881]),(101165,[4840,3079,2833,3295,1825,1984,3829,4261,3114,916,7305,3571,4325,5020,3986,4930,4694,4853,4445,3803,3484,5059,2669,4058,4482,4505]),(90346,[2751,4467,2012,4407,3466,3629,4108,5558,3711,3107,1786,2333,4338,5027,5170,2668,3574,2285,946,1919,4021,4189,2357,3933,4624,3960]),(101480,[4850,2477,4906,3854,3924,4630,4147,1224,5405,3750,3524,3703,4090,4348,5381,332,4900,6526,2307,4544,3486,2425,3874,5722,4382,2769]),(97249,[3295,3992,3752,5041,4416,1427,3459,4880,3516,3415,1482,5671,2172,2493,4253,3879,4886,5293,4110,5624,2826,2875,2800,2119,4077,5496]),(102762,[4400,5365,4364,3755,2953,5208,2175,4438,6279,4530,4487,2479,3794,4922,3016,1964,3506,2082,5949,4662,1757,4577,4395,2697,3860,5148]),(105686,[4856,5166,6405,3774,3590,1355,5283,3377,3553,5608,3874,2199,2601,4952,4854,5128,3541,3951,3039,2993,5160,4008,5996,3291,2797,4335])]
private def n7_6 : LNR := [(97077,[3607,4574,4289,2850,4228,3446,3880,2854,3977,2828,3789,4239,4482,3921,3475,3419,2657,3662,4226,3920,3627,3774,3342,4733,4344,2934]),(95915,[4931,2286,2914,3007,4587,5536,3792,2891,2182,2556,3423,5034,2560,3555,3844,3207,4637,1973,5383,2579,4993,2129,4700,5357,2093,5766]),(98563,[3282,2971,4264,4284,1689,5733,5493,4099,2256,4431,3215,2580,5837,3222,3005,5596,2860,4390,3595,5790,1889,3172,2801,5423,1827,4859]),(105716,[4980,4551,2667,3963,2546,3073,3978,4651,3283,830,7624,4324,4676,5022,3883,5440,5702,4551,3462,3432,3179,3699,3661,2935,5065,4539]),(96539,[6409,4460,2999,2417,2971,2622,4016,4789,4755,6731,2959,5363,4762,1844,1253,3319,4216,5124,3283,1238,4570,5260,2471,3373,2422,2913]),(91726,[3396,3290,1495,3813,4199,3846,757,2417,2617,4934,3433,2103,3331,4736,2789,5399,2909,4837,3988,5366,6189,2409,4535,2801,4016,2121]),(98551,[3481,4406,4846,5229,4471,1734,2520,4022,4097,2784,882,6299,2388,2855,4482,3946,4541,5311,3756,5448,2521,3331,2626,2595,4171,5809]),(104147,[3790,1659,4588,3889,5663,5463,5706,3667,4863,4443,3761,3707,2510,4314,4633,6688,3360,3255,5062,2552,2748,4630,3035,2158,5574,2429])]
private def n7_7 : LNR := [(102075,[4084,4956,4388,3127,5510,3799,3946,3606,3393,3217,3622,3869,4633,3739,3405,3504,2988,4134,3929,4293,4193,3872,3557,4408,4418,3485]),(95217,[4425,3526,4325,2602,3492,3974,3305,5136,2429,5308,3141,4885,4487,2673,1135,3577,6684,4424,3307,2199,4227,4592,3938,2205,3526,1695]),(106390,[3929,3010,3945,4313,3860,4651,4108,1904,4479,5774,4850,3577,3287,3853,5765,1122,5677,5997,2971,4169,3402,3245,3804,5743,5457,3498]),(103962,[5850,3669,3935,4862,1129,2912,3854,4418,3251,708,6694,4350,4684,4940,2343,4676,4400,4158,3662,3973,3348,4021,2784,4055,6193,5093]),(106661,[5065,5940,6683,3344,2669,2439,4998,3971,4262,5015,3926,2893,2589,4099,5588,5064,3326,4463,3329,2480,5517,3581,5586,3160,2466,4208]),(102448,[3697,2018,4880,4343,5676,5200,4744,2990,4543,4465,4285,3459,2642,4155,4944,6984,3177,2789,4970,2613,2115,5143,2008,2730,5159,2719]),(94242,[2375,3834,3990,3663,3758,1072,3376,4601,3475,3281,1655,5414,2186,2297,4717,3578,4412,5178,5176,5121,2233,3233,3016,2829,4305,5467])]
private def n7_8 : LNR := [(102226,[4125,4339,4501,2878,5648,3432,4415,4091,4048,3428,3971,3805,3916,4115,2861,3804,3358,3899,3523,4274,4265,3546,3412,4689,3903,3980]),(105782,[3399,3307,4038,6066,3792,3623,3879,6031,3947,3692,5191,5460,3775,2826,4957,3249,3007,2046,3471,5920,5013,4727,5163,4706,3302,1195]),(94120,[4636,4037,1938,4016,5256,4849,3705,2751,2631,2812,4228,5596,3587,3600,4696,3349,4441,1240,5197,1448,3335,1067,5060,4374,1587,4684]),(87392,[2441,3351,2566,3254,3232,3391,3287,5537,5338,3318,2436,2094,4919,4017,5161,3269,2970,2315,733,1378,3880,2985,2703,3809,4561,4447]),(91956,[5399,3213,3950,2635,3694,2412,3498,3403,2845,5261,2834,4858,6093,2575,1591,3322,5917,3413,3297,2379,3229,5788,3752,2416,2945,1237]),(102346,[3143,4641,4931,3907,3403,4955,2392,4345,6340,4766,4577,3028,4227,5698,2461,1427,3566,2645,5428,4651,2560,4139,4823,1699,3329,5265])]
private def n7_9 : LNR := [(100356,[3404,4721,4465,3398,5595,3905,4200,3430,3809,3264,4313,3690,4104,3463,2834,3498,3133,3785,3481,4110,4354,3572,3360,4158,4220,4090]),(98506,[4455,3115,3916,2883,3545,5735,2528,1707,1815,2874,3099,6680,4168,4385,4715,3108,3730,1444,5397,2192,5054,3328,5084,4604,3166,5779]),(103629,[5439,3107,2623,3320,2787,2110,4270,3386,4103,1185,6782,4515,4481,5313,3279,5190,4467,4531,2933,3865,2866,4923,4720,3532,5168,4734]),(84562,[2054,3801,2189,4204,3406,3919,3129,5941,2859,2993,2250,2236,3931,4679,4606,2170,2265,3297,1215,1068,3397,4335,2863,3856,4245,3654]),(91876,[2830,3576,4048,3567,3672,1392,3069,4280,3531,3737,2203,5656,1819,1782,4586,3806,3827,4778,4000,5274,2326,2960,2676,2328,4304,5849])]
private def n7_10 : LNR := [(102036,[4449,3556,4313,2581,4952,4515,4076,4494,3540,3618,4563,3524,4370,3335,4089,4098,3784,3665,3125,4792,4285,3772,4122,2864,3681,3873]),(104823,[4585,4018,3670,4405,4218,4866,3583,2118,3714,5347,4521,2966,4006,3843,6613,890,5565,6101,3298,4225,2816,3099,3738,5010,5653,1955]),(103552,[1627,4260,2921,3916,2285,6391,5961,3089,2412,4836,2892,3707,5373,3246,2465,5498,2985,5926,3305,5194,2341,5025,4869,5524,1908,5596]),(97331,[4370,3169,4166,4097,4142,5934,5466,2032,4803,3059,2765,2744,1314,3573,4103,6108,4212,1906,4987,3369,2937,5702,1554,3054,5637,2128])]
private def n7_11 : LNR := [(102540,[3077,4660,4384,2949,5246,4031,4433,3751,3499,3098,4278,3518,4622,3723,3610,3413,3635,3784,4046,4556,4732,3819,3316,3916,4082,4362]),(96730,[2449,3256,4085,5145,3426,3541,3921,4974,4810,3637,5980,5653,2620,1747,3746,3372,2307,1614,2387,5288,4529,4092,4797,4707,3177,1470]),(86965,[2576,2772,2593,4603,3281,3624,3567,5378,3648,2331,1813,1627,4588,4157,4556,2044,2233,3496,1783,1029,4224,4272,3792,3522,4791,4665])]
private def n7_12 : LNR := [(99828,[3217,4694,3968,4124,4725,3421,4270,3382,3748,3460,4315,3315,4692,3353,3174,3299,3513,4067,4756,3760,4706,3356,2577,4149,4031,3756]),(109527,[5042,5242,2550,3387,2052,3328,3824,4819,3638,1759,6802,5566,4564,5920,3987,5401,4608,4999,3208,3746,4057,4473,3349,3286,5397,4523])]
private def n7_13 : LNR := [(99790,[3733,5004,4202,3718,5392,3783,4344,3326,3252,3392,4199,3854,4380,3327,2882,3374,2798,3923,3860,3899,3921,3443,3477,4134,4395,3778])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 3072 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 9437184 3822 379799784 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 9437184 3822 379799784 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 9437184 3822 379799784 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [106239,1096639,1089503,130295,1162995,1154811,1163226,1158903]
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
private def l2Pts : List (List Nat) := [bP0,bP1,bP2]
private def l2P1000 : List Nat := [175,175,175]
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
      lid < 3 && getDNat p1000 k <= getDNat l2P1000 lid &&
      gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l2Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  let ssq := gridSumSq G
  if 1423 <= ssq && ssq <= 1442 then
    let scb := gridSumCube G
    if 11571 <= scb && scb <= 11714 then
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
private def lw_0 : List Nat := [304832,307233,118434,216032,207234,218433,8032,12832,410434,15233,415234,10433,319232,205632,217634,204033,317633,104034]
private def lw_1 : List Nat := [344899,359299,80996,81573,84774,967,1543,80997,98598,81572]
private def lw_2 : List Nat := [112032,311234,114433,408832,411233,14434,309632,308033,113634,215232,213633,208034,448899,168614,61413,255299,1157,414758,1156,21127,81383]
private def lw_3 : List Nat := [61412]
private def lw_4 : List Nat := [106432,104833,316834,418432,4834,416833,48099,152099,41284,251686,41285,21125,335526,21124,41255,61415]
private def lw_5 : List Nat := [80999,21511,458499,177830,61029,245699,1540,61028,405542,1541]
private def lw_6 : List Nat := []
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [404032,19234,406433,116832,306434,119233,210432,208833,212834,314432,108834,312833,256099,965,419366,444099,61444,964,167846,61445]
private def lw_9 : List Nat := [81575,21095]
private def lw_10 : List Nat := [413632,111232,9634,412033,109633,312034,61223,41287,151299,52899,21316,21317,330918,41253,252454,41252]
private def lw_11 : List Nat := [250499,453699,61220,21319,81191,1348,410150,1349,61221,173222]
private def lw_12 : List Nat := []
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [17632,16033,405634,7232,5633,416034,47299,41477,247078,41063,61447,156899,336294,21093,41476,21092]
private def lw_15 : List Nat := [354499,93990,81189,349699,81188,1159,1351,81380,89382,81381]
private def lw_16 : List Nat := []
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [146499,57699,21508,41060,326310,21509,41479,61031,41061,257062]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := []
private def lw_21 : List Nat := []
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
private lemma l2_bound_of_idx (lid : Nat) (hlid : lid < 3)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l2Pts.getD lid [])) -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((getDNat l2P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero] at hg ⊢
    exact l2_bound_core (gridOfPts bP0) bP0 7 40 16 16 7 3 175 bH0 bG0 rfl (by decide) ok2s_0
      (fun j hj => match j with
      | 0 => ok2_0_0
      | 1 => ok2_0_1
      | 2 => ok2_0_2
      | _ + 3 => by omega) g hg
  | 1 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP1) bP1 7 40 32 8 7 3 175 bH1 bG1 rfl (by decide) ok2s_1
      (fun j hj => match j with
      | 0 => ok2_1_0
      | 1 => ok2_1_1
      | 2 => ok2_1_2
      | _ + 3 => by omega) g hg
  | 2 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP2) bP2 7 40 32 8 7 3 175 bH2 bG2 rfl (by decide) ok2s_2
      (fun j hj => match j with
      | 0 => ok2_2_0
      | 1 => ok2_2_1
      | 2 => ok2_2_2
      | _ + 3 => by omega) g hg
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 3072 3783 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 9951 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2765 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1024 1211 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 4096 5137 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cB5 cA5 cSh5 cWK5 cBK5 cU5 16384 19331 40 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP5) cB5 cA5 cW5 = true := by decide
    exact shiftWits_sound cP5 cB5 cA5 cW5 hsh_ok ψ (by rwa [hGeq] at hG)
  | 6 =>
    have hlt : ∀ p ∈ cP6, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 6) = gridOfPts cP6 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP6 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP6 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 16384 24290 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 3072 3822 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
    (hclo : 11571 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11714)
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
      11571 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11714 →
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
  have hφ_clo : 11571 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11714 := by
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
    (hclo : 11571 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11714)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1423 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1442) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11571 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11714) = true := by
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
    (hscb_lo : 11571 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11714)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hnopar5 hpar4 hSsqLo hSsqHi hScbLo hScbHi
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
  have hscb_lo : 11571 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11714 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B3S3T2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  Support14H2B3S3T2Proof.solution_aux
