import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
namespace Support14H2B2S3T2Proof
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
private def pt16 (i : Nat) : Nat := (i / 4 + 1) * 5 + (i % 4 + 1)
private def baseH2 : Grid5 :=
  ((true,true,true,true,true), (true,false,false,false,false),
   (true,false,false,false,false), (true,false,false,false,false), (true,false,false,false,false))
private abbrev LNR := List (Nat × List Nat)
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,5,6,7,8,9,10,11,13,15,16,20]
private def cSh0 : LNN := [[11,0,1,2,3,4,5,6,7,8,10,7,11,2],[0,11,0,6,2,3,4,5,11,7,9,8,7,3],[1,0,11,5,6,2,3,4,10,11,8,9,8,4],[2,6,5,11,0,1,1,0,2,3,5,7,8,7],[3,2,6,0,11,0,1,1,6,2,4,11,7,8],[4,3,2,1,0,11,0,1,5,6,3,10,11,9],[5,4,3,1,1,0,11,0,4,5,2,9,10,10],[6,5,4,0,1,1,0,11,3,4,6,8,9,11],[7,11,10,2,6,5,4,3,11,0,1,2,3,7],[8,7,11,3,2,6,5,4,0,11,1,6,2,11],[10,9,8,5,4,3,2,6,1,1,11,4,5,9],[7,8,9,7,11,10,9,8,2,6,4,11,0,2],[11,7,8,8,7,11,10,9,3,2,5,0,11,6],[2,3,4,7,8,9,10,11,7,11,9,2,6,11]]
private def cU0 : LU1 := [[(2,9,10,20000),(2,8,10,20000),(2,8,10,20000),(2,9,10,20000),(6,10,12,20000),(6,10,12,20000),(2,9,10,20000),(2,9,10,20000),(2,8,10,20000),(2,8,10,20000),(6,10,12,20000),(6,10,12,20000)],[(5,10,13,20000),(5,10,13,20000),(3,7,10,20000),(7,10,12,20000),(7,10,12,20000),(3,7,10,20000),(3,7,10,20000),(3,7,10,20000),(5,10,13,20000),(7,10,12,20000),(7,10,12,20000),(5,10,13,20000)],[(6,8,12,20000),(6,8,12,20000),(7,9,13,20000),(7,9,13,20000),(3,10,12,20000),(3,10,12,20000),(3,10,12,20000),(3,10,12,20000),(6,8,12,20000),(6,8,12,20000),(7,9,13,20000),(7,9,13,20000)],[],[],[(6,11,12,20000),(6,11,12,20000),(6,11,13,20000),(7,12,13,20000),(7,12,13,20000),(6,11,13,20000),(6,11,12,20000),(6,11,12,20000),(6,11,13,20000),(6,11,13,20000),(7,12,13,20000),(7,12,13,20000)],[(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(6,12,13,20000),(6,12,13,20000)],[(10,12,13,20000),(10,12,13,20000),(10,12,13,20000),(10,12,13,20000)],[],[],[],[],[],[]]
private def n0_0 : LNR := [(80162,[2975,2745,2501,2650,2353,2805,2161,2356,2684,2644,2398,2583,2281,1950,1943,2060,2290,2732,2504,3167,2332,2514,2385,3077,2410,2313,1967,2323,2822,2846,2436,2955]),(72968,[653,2043,2900,2198,2597,1555,2923,1163,2698,2348,1591,2717,3324,2915,1844,769,2525,3711,1869,2660,2978,3451,2083,2442,2527,1654,3387,588,2389,2321,2015,2130]),(73432,[3389,1435,3334,2245,2524,1995,1162,2832,712,2587,2943,1845,3119,3066,2068,3064,3390,2137,2453,3021,1681,2337,1763,1708,2342,965,2732,2055,3371,1173,1262,2722]),(81243,[3159,3108,1860,2256,1932,2023,2312,3149,4077,2207,1879,2878,3729,2483,3469,1455,2347,1650,3493,2499,3266,2013,3089,1623,1802,2083,3659,3486,1868,2232,1767,2390]),(78804,[1559,2804,2205,1428,1476,2044,3491,2647,2552,2194,2257,2518,2059,1201,3157,4397,3044,3450,3499,3970,1976,2717,2460,1461,2776,2346,2243,2171,1559,1662,3007,2474]),(80763,[2911,2313,2350,3301,1585,2818,3998,2036,1820,2550,2635,2782,1936,3794,2843,3193,1418,3012,3589,1327,2567,1409,1465,2855,1905,3381,3140,1727,3064,2981,1996,2062]),(75224,[1421,2936,2006,1991,4504,2769,3579,4430,1039,2209,1820,2086,2272,3211,1759,1374,1746,1810,2404,2810,1599,1402,2698,1953,2194,2833,1532,2635,2667,3131,2591,1813]),(67535,[1246,1909,2869,2057,1696,3367,1409,1763,2456,2453,157,2954,2346,2105,2199,2647,2301,958,2014,2266,1044,1912,2179,3366,1764,3655,1978,2835,1754,1013,2116,2747]),(76786,[2985,1297,1080,2416,3215,1683,2450,2499,2489,2202,3167,2994,1119,1729,1723,2277,2097,991,2750,2009,2985,4000,2049,2553,3121,3181,3261,2517,3058,1028,3522,2339]),(70505,[2855,2095,2260,939,2024,1472,1684,1531,2031,2941,2451,1554,2184,2335,1933,1431,2808,3007,3510,1276,2933,951,1436,2382,1979,2543,1684,3120,1616,2358,4572,2610]),(74269,[2312,4458,2115,2204,3172,2110,1476,1753,1343,2280,3006,3258,1185,1733,4166,2220,2275,3552,883,1097,1518,2475,3251,2036,1811,2493,2459,2499,2228,1956,1941,3004]),(77136,[2462,1033,1555,3146,3187,2576,2050,3040,2897,1807,3273,2836,757,1714,1905,2340,2666,875,2758,1707,3023,4047,2356,2608,2444,2845,3451,1724,2014,1864,3588,2588]),(77046,[2646,1519,1507,2449,2541,3091,2127,2780,3043,2457,3139,2566,3950,2801,1696,3557,1706,3222,437,2519,3658,1952,3122,2911,2802,2443,1547,2168,1634,1794,2598,664]),(80247,[2734,2834,3460,2909,2185,1783,1905,3497,3629,2601,2189,2323,2899,2488,3172,1585,1345,1365,3246,2325,3881,2209,3271,1863,2833,1426,3404,3628,1414,1888,1121,2835])]
private def n0_1 : LNR := [(76296,[2256,2528,2606,3299,2601,2754,1863,1993,2498,2309,2689,2284,2107,1940,1925,2194,1995,2636,2516,2972,2295,1776,2321,2283,2487,2795,2319,2370,2710,2546,1820,2609]),(75659,[521,2459,2741,1963,3211,2519,3132,244,2097,2169,1374,2783,3032,3526,1479,1665,2563,2721,2279,2663,3443,3844,2571,2143,2232,2196,2991,1810,2403,2496,2144,2245]),(64773,[1290,1404,1929,1306,889,2635,1072,2729,2910,2686,291,3232,1998,2427,1818,2647,2496,1291,1630,2319,989,1440,2463,3117,2478,3076,2032,1957,2141,2227,1711,2143]),(77814,[3317,3256,1315,2679,1819,1533,1952,3509,3342,1847,1906,3297,3557,2743,3054,1739,2220,1795,2783,2580,3407,1844,2392,1542,2248,2005,3688,2859,864,2845,973,2904]),(75252,[1581,3072,1616,2258,1827,1560,3343,2838,2263,3003,2226,1273,1534,1730,2708,4042,2391,2957,3764,3364,2130,3207,2788,1353,3076,2538,1045,1910,1163,1898,2140,2654]),(79798,[3768,1686,1970,3190,1980,2453,4555,1907,2216,3473,2040,3118,1170,3350,2633,2815,2188,3017,3084,1078,2734,1657,1681,3739,2439,2528,2336,2547,2559,2892,1424,1571]),(75996,[1737,2042,1971,1603,3240,2876,3713,4126,1262,1789,2810,2763,2645,2924,2482,732,1538,2045,2611,3646,1067,1536,2853,2182,1677,2304,1827,3133,2512,3394,3250,1706]),(79915,[2618,1595,2403,2122,2662,2020,1976,2457,3728,1937,3447,1971,3487,3011,2942,3548,1670,3315,853,3255,3570,1756,3261,3461,1843,2500,1219,2325,1960,1806,3467,1730]),(75354,[2646,1411,1833,2864,2811,1600,2009,2695,3182,1723,3544,3613,677,1900,1828,2295,2568,1132,2767,2298,2186,3460,2200,2779,2302,2001,3244,1318,2507,2030,3660,2271]),(79944,[2914,3390,2862,3323,2445,2231,2999,1688,3249,2435,2847,896,3533,3329,1102,2956,3197,1360,1635,1064,515,3439,2903,2279,2640,2360,2405,3401,2080,3648,2414,2405]),(70744,[2436,2681,2164,1572,1970,2191,1267,1658,1313,3227,2654,1970,2884,1855,1553,1396,2976,2471,3280,1234,3405,1409,1242,2165,1612,2776,1670,2519,2139,2504,4186,2365]),(75637,[1428,1123,2459,3014,3613,2233,1866,2880,3564,2211,2883,3086,752,1881,2642,2811,2622,508,2131,1883,2561,3389,930,1701,2602,2274,3366,2519,2861,2080,3781,1983]),(73949,[2197,3208,2866,2207,1503,1922,3749,2524,2048,2178,1543,1309,1523,827,2699,4107,2835,2577,3496,3562,2192,3003,3057,394,1907,2386,1777,1460,1823,1873,2683,2514])]
private def n0_2 : LNR := [(79018,[2183,2595,2837,2852,2616,2374,1853,2315,2722,2953,2440,2186,1964,2195,2259,2173,2241,2843,2208,3095,2308,2141,1876,2980,2769,2538,2497,2677,2554,2949,2258,2567]),(76193,[1322,2234,1867,2258,3511,2696,3847,4511,1572,1763,2222,2110,2606,2558,2127,1208,1943,2413,2769,2820,1592,1281,2979,2538,2511,1658,1403,2494,3323,2439,2948,2670]),(64256,[1119,1779,2001,2140,242,2856,1620,1958,2788,2483,690,2723,1969,2378,1822,2671,1826,990,1606,2284,1059,1448,2663,2864,1591,2950,2458,2487,3094,1518,1731,2448]),(78687,[3402,3370,2444,2928,2214,1800,2455,2900,3117,1925,1639,3483,3385,2431,3154,1154,2213,1537,3104,2766,3391,2064,2227,1840,1709,2130,2749,3831,922,2120,1242,3041]),(73118,[1881,3219,2446,1965,1459,1644,3144,3065,2473,1648,1796,2320,1405,811,2304,3890,2315,3854,3935,3481,1777,3257,1887,1068,2677,2179,1480,2142,1696,1987,2449,1464]),(82221,[3403,2692,2793,2556,1928,3011,4065,2031,1778,2626,2447,2221,2137,3252,3393,3274,2105,1881,3660,1561,3018,1349,2353,3978,2544,3313,2901,1196,2947,2934,1569,1305]),(75202,[2110,3959,1871,2314,3126,2240,1266,2038,1623,2443,3222,3248,1367,1884,4261,1914,2876,3645,1681,727,1284,2610,3539,2248,1892,2510,2353,2191,2799,1645,1808,2508]),(73340,[2741,2481,2010,2474,3236,2048,2307,2263,2974,2137,2893,2061,3117,2058,2286,3700,1320,2603,202,2735,3762,1680,2867,3250,1439,2204,1137,1700,1939,1268,2748,1700]),(69651,[3434,2386,1719,116,2190,1257,2043,1667,1828,3160,2075,2358,2173,1407,1139,1742,2301,2702,2899,1219,3086,1640,991,2503,2499,2344,2315,3390,2150,2049,4494,2375]),(80536,[2903,2580,1869,2941,2095,2693,2922,1820,3523,2845,2919,1845,4004,2669,2390,2918,3287,1799,1763,1234,541,3414,2312,2081,3105,2009,1467,2770,2615,3626,2942,2635]),(69685,[3072,1806,2821,1275,903,947,2036,1691,740,2915,2812,2810,2146,2119,1876,1258,1843,1964,2341,1910,3138,1357,2242,1487,3079,2634,1313,2808,1975,3426,4228,2713]),(82538,[2905,1593,2878,2886,2098,3095,4064,2009,1790,2459,2066,1924,1851,3605,3907,3618,1666,2748,3109,796,3196,1953,1775,2993,2234,3445,3492,2265,2997,3134,2021,1966])]
private def n0_3 : LNR := [(78025,[2753,2765,2307,2660,2247,2270,1969,2113,2501,2524,2151,1992,1868,1924,2208,2178,1959,2617,2357,3130,2450,2578,2354,3178,2785,2204,2519,2721,2898,2772,2385,2688]),(74188,[622,2100,2656,1032,2763,1676,3129,759,2403,1549,1957,2259,2530,3335,1841,1278,3044,3166,1514,2500,3526,3551,2638,2410,2411,2490,3471,2081,2347,2709,2100,2341]),(72194,[3312,815,2437,2352,2338,1995,1385,2669,1198,2790,2883,1262,2893,3025,3123,2654,3271,2662,2239,3228,1744,2652,1361,1676,1412,1160,3051,1837,3108,1601,1263,2798]),(75117,[4577,1824,2456,2029,2972,2076,1380,2324,526,2326,2441,1880,3407,3107,2412,3152,3167,1811,2540,3538,1695,2822,2436,1950,1175,1975,2851,1513,3049,1417,1702,2587]),(77455,[955,2302,3053,1946,2701,1473,3330,477,2648,1931,1642,3405,2646,3640,1069,1948,3192,2908,2443,2432,2753,3768,3359,2423,2138,1786,2865,2026,2745,2766,2159,2526]),(78026,[3151,3090,2801,3054,2452,2622,2117,2953,3753,1546,1362,2687,2698,2837,3212,1434,2382,1364,2869,2402,3516,1506,2522,1416,2338,1307,3509,3286,743,1894,1933,3270]),(76569,[1623,3323,3027,2580,1156,1969,2943,2853,1636,1667,1811,1938,1846,1523,3213,4107,3017,3056,3358,3570,2405,3252,2207,1247,2736,2339,1913,2091,1140,2019,3284,1720]),(73838,[1457,1964,2617,2628,3058,1784,3571,3578,209,2197,2900,2555,2573,2225,2710,297,1832,1423,2373,3578,1720,1263,3245,2182,2644,2542,1359,2630,2456,3240,3029,1999]),(74633,[1999,1698,1818,2402,2901,2563,2069,3360,3350,1770,4129,3058,670,2014,1389,2165,2265,1025,2529,1774,2779,3817,1516,2676,2490,2439,3362,1796,2247,1367,3104,2092]),(68993,[3251,2272,1936,234,1786,1955,2263,1255,1707,3610,2647,2221,2470,1419,1245,1988,2370,2716,3122,847,2755,1048,1310,1570,1960,1881,2263,3410,2420,2625,4048,2389]),(80811,[2189,1562,2299,2913,3467,2758,1874,3340,3108,2075,3382,3716,1581,2034,1551,2167,2229,1631,2550,2156,2507,4034,1371,2200,2924,3794,2931,1673,2213,1410,3707,3465])]
private def n0_4 : LNR := [(75954,[2468,2565,2329,2254,2623,2995,1717,2135,2390,2103,2180,2106,1925,1687,2450,2386,1990,2526,2522,2722,2750,2547,2007,2647,2539,2115,2092,2431,2793,3084,1987,2889]),(75788,[801,2167,2878,2214,3569,1525,2822,642,2526,1829,795,2648,3001,3374,1703,1608,2691,3641,2406,2385,2932,3593,2810,2613,1932,2184,3039,1718,2247,2370,2412,2713]),(77489,[4005,1747,2660,2187,2399,2425,1765,3061,738,3546,2369,1312,2757,3283,2248,2407,3776,2478,1609,3830,2378,2567,2367,2607,2537,816,3082,1862,2936,1189,1953,2593]),(72460,[3687,828,1787,2008,2612,1585,1106,2391,475,2441,2581,1417,3042,3238,2578,2675,3408,2306,2405,3139,1912,2902,2092,2325,2695,1674,2820,2267,3125,1253,1472,2214]),(70668,[1023,2197,2259,2247,555,3334,905,2943,1894,2626,898,3048,2211,3185,1440,3426,1712,1252,1764,2041,1488,2347,2881,2941,1971,3122,2788,2457,2130,2489,2641,2453]),(78635,[2455,3247,1911,2991,2341,1543,2167,3501,2985,2276,1670,3168,3465,2065,2411,2182,2303,1582,3023,1829,3874,1635,2793,1477,2515,1250,3828,3816,1751,2498,1471,2612]),(77603,[3116,1888,2577,3287,1682,2844,4010,2447,1965,2679,1957,2084,1599,3376,3580,2599,2171,3061,2537,764,2801,1964,880,2880,2498,2762,3130,1461,2455,3285,1717,1547]),(73837,[2109,2319,3140,2692,3004,2224,2429,2584,3047,2483,3262,2273,3488,2151,2558,3204,1512,2041,676,2570,3869,1826,2605,2473,1219,2467,364,1454,2328,1542,2176,1748]),(73039,[2617,285,1824,3405,3245,2269,2604,2293,3077,1846,3806,3328,217,1508,1363,2593,2773,1237,2610,2008,2209,3074,2168,2248,2309,2480,2905,2128,1265,1714,2719,2912]),(69174,[3260,1972,2546,1305,1851,1929,1559,1521,1861,3303,2568,2657,3048,1800,813,1521,1812,3277,3433,1262,2408,991,2023,1378,1964,2506,1792,1843,1954,2965,3879,2173])]
private def n0_5 : LNR := [(79834,[2676,2434,2211,2600,2593,2644,1902,2334,2424,2506,2524,2667,2151,2208,1937,2510,2083,2723,2085,3351,2638,2618,2313,2466,2652,2625,2253,2683,2832,3336,2280,2575]),(73150,[1045,1713,2924,892,3052,1008,3081,494,3122,1321,1597,2087,2969,2827,2106,1603,2029,2794,2140,2518,3197,3353,3010,2281,3431,2390,3430,1642,2930,2454,1610,2100]),(73224,[4395,1141,2569,2317,1865,1900,1863,2772,1735,2217,2440,898,2145,3464,1814,2235,3537,2791,2233,3237,1681,2314,2189,2448,1227,1799,2989,2413,3367,891,1404,2934]),(72978,[1519,2199,2260,1897,3830,2613,3793,3980,1125,2379,2284,1956,2596,1905,2621,926,2000,1114,2051,3038,1291,1607,2708,2643,1695,1674,2400,2715,2748,3293,2734,1384]),(67255,[851,1553,2148,2225,876,2558,1338,2798,2318,3138,566,2999,2052,2562,1807,3114,2264,1113,1325,1983,1647,1702,2522,2577,1677,3513,2490,2563,2805,2123,1775,2273]),(76367,[2424,3491,2671,2492,1938,1746,3511,2499,2355,2709,1069,1922,1313,1015,2622,4124,3028,2811,3318,3695,2166,3115,2830,884,2079,2765,1634,1824,1721,1697,3178,1721]),(80013,[2350,3489,2899,2025,2840,2573,1551,2399,2145,2789,3341,3017,1274,2344,3853,1872,3044,3675,1559,1255,1509,2183,4242,2283,2944,2963,2295,2837,2832,1521,1811,2299]),(68805,[1929,2503,1719,2708,2292,3018,2207,1719,2998,1224,3556,1972,3459,1892,2090,3043,1793,2367,784,2649,3676,1449,2423,2996,1722,1242,703,1774,2490,951,2340,1117]),(79191,[3048,3904,2737,3365,1917,2061,2900,1597,2999,2356,3064,1450,3681,3107,1718,2761,2718,1293,1593,1127,416,3387,2107,2745,3467,1772,1973,2924,1857,3377,3086,2684])]
private def n0_6 : LNR := [(75295,[2199,1847,1927,2816,2012,2696,1853,2237,2499,1956,2142,1684,1911,2722,2272,2273,2023,2825,2546,2632,2333,2457,2692,2572,2103,2565,2109,2634,2471,2650,2467,3170]),(73592,[242,2585,2724,1903,2281,1605,3281,0,1998,2269,2493,3041,2673,2872,2308,1560,2556,3110,1814,3263,3012,3501,1836,1928,1178,2005,3647,1937,2488,3016,2071,2395]),(75329,[3759,1616,3499,3142,1497,2379,4022,1123,1485,1824,2065,3734,1512,3087,2858,2431,1348,2044,2935,1345,2858,1477,1819,2447,2830,2455,1478,2051,2797,3191,2105,2116]),(76833,[1690,1657,2552,2062,3667,3046,3104,4509,1404,2276,2174,2007,2626,1997,3420,822,2456,2296,2095,2746,1334,2256,2833,2639,1666,2473,2237,2905,2118,3816,2931,1019]),(81785,[3065,2957,1451,2651,1425,2586,1877,3808,2913,1640,1912,3647,4176,2885,2478,2173,1702,2253,2950,2097,4017,2568,3389,1342,2826,1684,3372,3871,1705,2357,2039,1969]),(75485,[2900,3937,2411,3183,1657,2034,2881,1463,3320,1921,3302,1007,3173,3015,1899,2395,2923,1096,1438,1922,495,3079,1593,2613,3532,1942,1772,2910,1977,2697,2480,2518]),(75744,[2302,3799,2258,1914,3443,2697,977,1791,1795,2385,3394,2929,1271,1965,4420,2024,2689,3465,2203,418,1681,2360,3911,2328,2391,2746,1889,2360,2705,1491,1438,2305]),(78322,[2526,3467,3013,2378,3167,2986,1332,1870,2678,2889,3259,3103,1218,2116,3948,1235,2910,3623,1278,1142,1483,2670,3683,1554,2687,2967,1727,2725,3246,1479,1707,2256])]
private def n0_7 : LNR := [(75967,[2657,2707,2436,2083,2910,2440,1827,2273,2432,2182,2129,2161,1965,1887,2296,2613,1654,2803,2258,2580,1989,2337,2542,2799,2639,2004,2801,2006,2309,2983,2321,2944]),(74314,[2229,3037,2865,2115,1453,2438,3463,3550,2134,2222,1332,2066,1309,1000,2383,3396,2966,3648,2058,3311,2374,3953,1566,1053,3185,2442,1595,2021,1395,1659,2804,1292]),(81046,[3273,1886,2659,3052,2255,3777,4032,1668,2030,2089,1506,2517,1751,3668,3825,3466,1563,2724,3259,939,3089,1657,1506,2632,2784,2305,2955,1992,3362,2250,2644,1931]),(69544,[543,1541,2161,2401,653,1887,835,2547,3153,2431,734,3030,2309,2485,2716,3282,2826,1241,1720,2655,1267,1058,2180,2614,2346,2978,2695,2265,3215,2697,2799,2280]),(67404,[2313,2299,2782,1123,2075,1878,704,1748,1719,2715,2820,1688,2170,2189,1737,1535,2679,2368,3733,946,3285,1529,1834,2275,2060,1766,1162,2630,1533,3246,3544,1319]),(77773,[2840,3405,2111,3481,2056,2363,3294,1892,3415,2862,3302,389,3720,3029,1966,2413,2508,907,1549,1245,224,3328,2226,2163,3113,2530,1754,3118,1893,3297,2235,3145]),(75039,[2112,2445,1890,2721,2975,2128,2573,2734,2892,1477,3152,2364,3801,1772,1791,3945,1782,3003,434,2131,3843,1519,2626,3192,1711,2208,910,1946,2771,1358,2930,1903])]
private def n0_8 : LNR := [(76864,[2284,2253,1889,2515,2071,3034,2174,2212,2763,2541,2578,2243,2040,1969,1955,2131,2296,2752,2846,2768,2697,2536,2831,2560,2511,1815,2109,2592,2846,2891,1772,2390]),(71163,[684,1705,2262,2117,2237,1688,3487,806,2069,1551,2046,1731,3078,2863,2080,958,2759,3044,1665,2283,3177,3346,2652,1750,2119,2622,3483,1201,2213,2323,1981,3183]),(77446,[3416,1622,3603,1521,2426,2432,1224,2846,1026,2895,3042,1881,2969,3568,2278,2657,2886,2655,2492,3573,1604,2824,1797,2051,2638,1288,3157,2473,3410,822,1466,2904]),(79524,[3380,2918,2055,2262,2480,2260,1936,3879,3614,1556,1497,3267,3813,2247,2866,2211,1995,1886,2638,1680,3581,1622,2428,934,2727,2143,3429,3010,1537,2831,1554,3288]),(74729,[1291,3305,2902,2738,1910,1372,2997,2906,2582,2651,1646,1539,1388,1355,2871,4026,1874,4034,3463,3262,2057,2562,1756,1226,3149,2051,2132,1848,1591,1621,2998,1626]),(75749,[2151,1297,1721,3411,3256,2324,1854,2568,3154,1691,3993,3070,1398,1698,1953,2045,2964,811,3532,2379,2320,3228,1842,2283,2225,3402,3164,1614,2150,1377,3243,1631])]
private def n0_9 : LNR := [(75665,[2254,2391,2052,2878,2239,2972,1841,2058,2327,2229,2832,2114,1944,1813,2067,2225,2131,2864,2411,3008,2584,1916,2062,2292,2578,2532,2475,2521,2693,2970,1951,2441]),(70490,[3637,1030,3455,2096,2862,1749,1411,2948,770,1983,2856,2181,2960,2436,1605,2959,3672,2656,2580,2275,1498,2269,1936,2098,1823,1236,2132,1632,3301,1446,530,2468]),(67568,[1145,1686,2327,1693,415,3155,1397,2656,2356,3122,897,2699,2289,2148,2104,2795,1479,1428,1455,2098,1396,1982,2721,3292,1958,2845,2585,2520,2020,1851,2030,3024]),(82319,[3574,3006,3671,2950,2413,1971,1730,2831,3587,2087,1798,3104,4049,2007,2924,1579,1906,1333,3288,2757,3278,1358,3223,1761,3238,1718,3856,2839,1708,2249,1808,2718]),(79561,[2653,3037,2261,1471,2902,2237,2627,2303,3323,2703,3311,2505,3306,2569,2187,3798,2747,1922,579,3313,4105,1418,2488,3542,1858,2967,1369,1458,2539,2093,2624,1346])]
private def n0_10 : LNR := [(75384,[2325,2005,2247,1810,2759,3549,2063,2138,2310,2510,2005,1960,2255,1854,2469,2416,2347,2070,2233,2426,2782,2688,2625,2324,2579,2259,2126,2293,2422,3008,2070,2457]),(79278,[3805,2376,2681,3443,1217,3180,3604,1579,2039,2149,2034,2179,1909,3406,3839,2189,1037,2328,3593,1636,2856,2177,1554,3551,2756,3104,2497,1688,2987,2486,2028,1371]),(79999,[1663,2136,2158,1738,4206,2622,4054,4576,2113,2319,2209,2483,2454,3357,2472,1149,1981,2508,2506,3498,1197,1195,2559,3036,1800,1944,1407,2838,3021,2828,3348,2624]),(75613,[2232,3302,1378,2702,1932,1883,2511,1834,3208,2962,3565,906,3128,3544,2065,2754,2598,1612,2316,2064,683,3478,1741,2038,3458,2563,803,2885,1658,3156,1961,2693])]
private def n0_11 : LNR := [(77480,[2294,2182,2578,2623,2787,3034,2264,2108,2605,2519,2650,2024,1931,1801,1982,2547,2059,2823,2484,3008,2341,1848,2097,2316,2716,2445,2400,2586,2464,2991,2077,2896]),(75323,[502,2469,2377,1364,2756,1849,3230,21,2106,1213,2028,2767,3117,3075,1800,1535,2945,3038,2308,2890,2837,3505,3260,2719,2312,2287,3647,1251,2154,3264,1914,2783]),(76591,[2783,2411,1801,2691,2657,1306,2207,2858,3099,2311,1672,3074,3871,1943,2613,1579,1988,1844,3148,2058,3428,1529,2966,1333,3546,1983,3683,3450,1317,2048,793,2601])]
private def n0_12 : LNR := [(77858,[2145,2689,2293,2764,2018,2689,2253,3003,2212,2628,2531,2700,2634,2009,1913,1928,2842,2636,2702,2311,2898,2832,1790,2439,2247,2817,2038,2269,2702,2594,1843,2489]),(64983,[1829,1778,2145,2368,261,1955,849,2860,2846,1551,74,1943,1541,2742,2124,2333,2416,1465,1573,2279,1448,1693,2925,3582,1215,3423,2394,2464,2675,2052,1886,2294])]
private def n0_13 : LNR := [(76309,[2079,2329,2053,2175,2257,3135,2430,2100,2493,2532,2453,2290,2140,1512,2557,2283,2632,2565,2620,2584,2325,2056,2085,3277,2591,1801,2403,2620,2159,2503,2328,2942])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2363 178680608 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2363 178680608 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2363 178680608 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,5,6,7,8,9,10,13,15,16,20]
private def cSh1 : LNN := [[11,0,1,1,2,3,4,5,6,7,10,7,11,2],[0,11,0,1,6,2,3,4,5,11,9,8,7,3],[1,0,11,0,5,6,2,3,4,10,8,9,8,4],[1,1,0,11,4,5,6,2,3,9,7,10,9,5],[2,6,5,4,11,0,1,1,0,2,5,7,8,7],[3,2,6,5,0,11,0,1,1,6,4,11,7,8],[4,3,2,6,1,0,11,0,1,5,3,10,11,9],[5,4,3,2,1,1,0,11,0,4,2,9,10,10],[6,5,4,3,0,1,1,0,11,3,6,8,9,11],[7,11,10,9,2,6,5,4,3,11,1,2,3,7],[10,9,8,7,5,4,3,2,6,1,11,4,5,9],[7,8,9,10,7,11,10,9,8,2,4,11,0,2],[11,7,8,9,8,7,11,10,9,3,5,0,11,6],[2,3,4,5,7,8,9,10,11,7,9,2,6,11]]
private def cU1 : LU1 := [[(3,9,10,20000),(2,9,10,20000),(3,9,10,20000),(2,9,10,20000),(7,10,12,20000),(7,10,12,20000),(8,12,13,20000),(8,12,13,20000),(3,9,10,20000),(3,9,10,20000),(3,10,11,20000),(3,10,11,20000),(2,9,10,20000),(2,9,10,20000),(7,10,12,20000),(3,10,11,20000),(3,10,11,20000),(7,10,12,20000),(8,12,13,20000),(6,12,12,20000),(6,12,12,20000),(8,12,13,20000)],[(3,9,10,20000),(3,9,10,20000),(4,5,9,20000),(5,11,13,20000),(5,9,11,20000),(5,9,11,20000),(5,11,13,20000),(4,5,9,20000),(4,5,9,20000),(4,5,9,20000),(5,11,13,20000),(5,11,13,20000),(3,9,10,20000),(3,9,10,20000),(5,9,11,20000),(5,9,11,20000)],[(7,9,12,20000),(7,9,12,20000),(5,8,10,20000),(5,8,10,20000),(4,10,12,20000),(4,10,12,20000),(5,8,10,20000),(5,12,13,20000),(5,12,13,20000),(5,8,10,20000),(4,10,12,20000),(5,12,13,20000),(5,12,13,20000),(4,10,12,20000),(7,9,12,20000),(7,9,12,20000)],[(4,10,11,20000),(4,10,11,20000),(4,10,11,20000),(4,10,11,20000)],[],[(6,11,12,20000),(6,11,12,20000),(8,11,13,20000),(8,11,13,20000),(6,11,12,20000),(6,11,12,20000),(8,11,13,20000),(8,11,13,20000)],[(7,11,12,20000),(7,11,12,20000),(8,12,13,20000),(8,12,13,20000),(7,11,12,20000),(7,11,12,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(73745,[3027,2363,2599,3087,2166,3177,3480,3197,2754,2698,2505,3273,2420,2953,3024,2753,2834,2344,2328,3131,2927,2582,2887,3614,2618,3004]),(66954,[1896,3167,3034,1903,1977,543,2916,2301,3159,2250,2971,1790,1749,2806,3727,3472,1244,2523,2236,4086,3189,3931,2822,2694,1964,2604]),(67759,[4207,4330,3318,2135,3502,2482,3819,830,2212,2822,2156,3171,3219,2824,2695,1703,2545,914,2890,1410,3115,1980,1858,2873,2409,2340]),(65276,[3482,4247,2101,1755,2607,2209,3320,1408,2208,2702,1902,2288,3472,4031,2317,1449,3024,1520,2756,1866,3059,2414,1306,2851,1489,3493]),(67312,[2809,2060,1905,3581,2051,2939,2129,2052,1126,2126,4686,3682,4324,1709,2650,2451,1920,3408,964,2426,3252,3358,2016,2282,2957,2449]),(72156,[2259,2842,3328,2199,3771,2582,1794,3381,495,2567,1989,3070,2420,2743,3375,3272,4196,1623,2413,2929,1700,3495,3260,1911,4252,4290]),(74071,[1529,2650,3833,1462,2723,2726,3533,1975,2625,2113,4052,2478,3098,2978,1443,3451,4491,3823,3301,2187,2577,2086,3585,4213,2983,2156]),(69557,[1480,1730,3601,3153,1935,3471,1508,2710,3839,2514,1737,2332,3434,3519,3370,2395,2450,1751,2877,1300,4338,3175,3644,1869,3053,2372]),(75815,[2556,3818,2536,4656,4029,2146,2722,2743,3319,1644,3620,2332,1913,2229,4691,1990,3215,3509,3502,2730,2937,1380,3016,2303,2874,3405]),(77226,[4599,2374,2290,1546,3897,2742,2572,3683,3139,4161,2780,2185,2643,3037,2336,2811,2375,4481,2518,2232,4020,3380,3808,2350,1862,3405]),(65697,[1718,1674,3594,1691,3454,2606,1252,2869,3332,3355,2476,4139,2873,2265,1770,1627,1728,2849,2924,4495,2406,955,1397,2842,1765,3641]),(79490,[4873,2556,2698,2340,4289,3515,2880,2942,2610,3358,1803,2521,3479,2729,2718,3486,2362,4609,2794,3241,3968,3801,3293,1982,2181,2462]),(71474,[3432,2990,1547,4278,2396,2885,1035,1711,2788,3868,2950,2255,1821,4412,1915,2534,2952,2478,4138,3202,1676,3507,2309,3807,3354,1234]),(64421,[3434,2372,1340,2880,776,2843,1873,1969,1399,1795,3844,2937,4315,1767,2384,3167,1558,3833,1793,2295,2561,1946,2440,2443,3033,3424])]
private def n1_1 : LNR := [(72635,[2596,2683,2435,2918,2298,3256,3169,2718,3096,2578,2572,3620,2308,2557,2717,2737,3320,2255,2282,3281,2890,2708,3368,3120,2419,2734]),(67558,[3282,2600,3249,1551,1072,380,3139,2939,3136,1879,2777,2286,1926,2828,3777,3853,1230,2506,2567,3962,3326,3328,2396,2922,2610,2037]),(67113,[3414,4706,2751,1889,3169,2396,3136,958,2253,2808,2235,2605,3328,3147,2375,1889,3173,1047,2922,1814,3268,2452,1982,2604,1463,3329]),(72030,[2806,3499,1757,4338,4313,1979,2599,2822,3521,1316,2911,2301,2125,2863,4444,1803,3144,3723,2448,2283,2214,1457,2609,3056,3062,2637]),(65546,[2783,1329,1418,3815,1529,2572,2462,1476,1111,2710,3464,2905,4125,1150,2469,2917,1685,3226,2107,2009,2944,2682,2727,3184,2853,3894]),(72155,[3416,2126,3784,2520,3539,2111,1815,3357,1119,3042,1885,3307,2589,2993,3418,3616,3673,1699,1958,2149,1044,3610,3205,2835,4051,3294]),(74337,[2226,1583,4216,2540,2974,2266,3656,2104,3165,2011,4181,2115,3393,3079,1629,3361,4898,3692,3357,2411,2418,2928,2502,2947,2554,2131]),(67265,[2062,2108,3342,1906,1657,3497,1124,2143,4207,2172,2070,2515,3025,2462,3237,2178,2328,2103,3335,1267,3865,2403,3522,1998,4101,2638]),(73822,[2981,3331,2172,3933,2788,3185,1673,1387,3256,4267,3587,2021,1898,4015,1406,2738,2212,2288,3421,3884,2281,3121,2821,2755,4179,2222]),(60983,[1683,3315,2568,3318,2049,2192,2874,3846,1632,3380,1252,2605,1519,1950,960,3285,2908,3360,2128,1872,3038,1744,2048,1791,2604,1062]),(73372,[1686,3091,1538,2306,3821,3499,4018,4535,3467,3244,3615,2399,3848,1551,3434,2907,1893,1778,3369,2675,2084,3172,1952,2631,3160,1699]),(80288,[4242,3110,2735,2010,3442,4041,3045,2984,3006,3591,1593,2387,2315,2195,3146,2515,2680,4987,3371,2856,3856,4524,2444,2769,2392,4052]),(73407,[2518,3014,3435,2225,2982,2132,1704,3646,1214,3786,1889,2405,3716,3285,3852,3075,3963,2221,1334,3277,1111,3249,3600,2699,3984,3091])]
private def n1_2 : LNR := [(71256,[2618,2711,2584,2692,2197,3079,3090,2754,3150,2734,2573,3211,1949,3061,2736,1670,3015,2899,2416,2803,2534,3415,2541,3025,2720,3079]),(68384,[2345,3218,2861,2027,2198,1508,3043,2537,3194,1283,2616,2017,2297,2512,3185,4369,1495,2358,1366,4611,3414,4040,2036,3135,2542,2177]),(68713,[1827,1422,3319,2839,2329,3866,1011,2382,4034,2337,1645,2601,3351,2680,3679,2693,2983,1684,2361,1243,4499,2908,3352,2456,3408,1804]),(78798,[2927,4116,2538,4784,3439,1402,2815,2946,4107,1589,3853,2911,2587,2330,4731,2438,3490,3921,3454,2753,2487,1242,3195,2260,3088,3395]),(65715,[2781,2370,1854,3110,1035,2886,2068,1430,1010,2511,3951,3340,4140,547,2884,2303,2187,3776,2406,2412,2642,3095,2279,2860,2706,3132]),(72079,[2111,3412,3108,1367,2771,1952,1534,3610,669,3639,1888,3080,3029,3622,3682,3077,3791,2374,2187,2685,1311,2710,4085,3005,3834,3546]),(71335,[1611,2198,3828,1911,2778,2677,3695,2481,2510,1808,4148,1068,3424,3770,1364,2305,4185,3659,3476,2655,2714,2270,2813,3394,2804,1789]),(67967,[2264,1302,3520,2410,4109,2628,1257,3181,3141,2493,2654,4552,3039,2863,1787,2391,2165,2562,2666,3984,2390,1287,1695,3098,1329,3200]),(71244,[2592,2601,870,1788,3151,2777,3128,5009,3706,4160,4176,2128,2874,1583,2659,3345,2593,1146,3335,1735,2581,3335,1562,2533,2636,3241]),(60064,[1912,2055,2146,3105,2819,1656,3375,2864,1823,2493,970,3333,1159,2409,1024,3155,2830,3239,2854,1652,2667,2063,2425,1453,3197,1386]),(71662,[1393,2721,1956,2708,3941,3480,4092,3916,4217,3094,3960,2071,3658,2075,1999,3199,1440,1649,2828,1754,871,3856,3616,2097,2099,2972]),(74280,[1882,1542,4194,1713,2600,3392,4547,1556,2845,3152,3739,1571,2919,3297,2443,3521,3741,3976,3109,2261,2942,1553,2362,3770,3068,2585])]
private def n1_3 : LNR := [(71861,[3239,2655,2558,2811,2220,2959,3132,3063,3206,2306,2723,3519,2142,2762,2263,2390,3038,2322,2428,2891,2472,2755,3476,3041,2548,2942]),(73810,[1945,1304,3937,2492,2736,2426,4520,2363,2230,1948,4120,1366,3008,3690,1862,2813,4268,3378,3455,2842,3225,2210,2738,3193,3028,2713]),(70477,[2219,2386,3917,2409,1825,3826,1423,3131,3670,2184,1929,2618,3149,2896,3229,1872,2102,1870,3147,1112,4639,2813,2946,2741,4292,2132]),(75563,[2715,3566,1798,4342,4186,1408,2452,3147,3874,1620,3072,2834,2889,2593,4461,2417,3436,3627,2436,2512,2888,1482,2604,2989,3500,2715]),(64239,[2283,1604,1709,3637,1863,2456,2344,1567,1160,2556,3992,3028,3346,1124,2727,1688,2226,3339,1647,1885,2829,3612,2552,3225,2505,3335]),(72427,[2847,2861,3832,2284,2964,2281,1789,3809,975,3144,1665,2487,2784,2842,3529,3298,3577,2109,2133,2741,1086,3202,2876,3313,4020,3979]),(64329,[1956,3285,3411,3806,2194,1909,3389,3294,2317,3436,1133,3027,1714,1618,947,3070,2454,3638,2894,1612,2529,2205,2112,1654,2834,1891]),(77331,[4550,2744,2405,1598,4253,3645,2384,2658,2903,3823,2546,2076,2732,2985,2227,3127,2211,5043,2215,2905,3802,3251,4010,1914,2134,3190]),(67356,[1149,1687,3372,2297,3792,2766,1591,2854,2787,3119,2615,3949,2623,2659,2325,1632,2216,2553,3362,4585,3033,1390,2096,2470,1147,3287]),(60556,[2714,3194,3097,3195,2681,2380,3248,3320,1745,2074,1171,3476,1711,1744,1526,2544,2198,3527,3066,1569,1933,2097,1899,835,3069,543]),(68358,[1147,2471,3354,3007,1617,3874,1396,2545,4192,1841,1527,1890,4024,3386,2701,2426,2360,2192,2529,1776,3659,3386,3848,1446,2950,2814])]
private def n1_4 : LNR := [(69440,[2870,2529,2090,2564,2158,3474,2934,2810,2918,2197,2520,2994,2344,2680,2638,2650,3386,2573,2449,3375,2240,2796,3138,2334,2130,2649]),(64736,[2039,2708,3019,1505,2217,1231,2889,1738,2993,2491,3323,1534,266,2302,3286,3121,1451,2217,1854,3771,3551,3667,3037,2631,2949,2946]),(65981,[3307,4097,2718,2080,2698,2598,3650,1308,2151,3247,2368,2386,3477,3791,2876,1998,2897,1009,2170,1731,3024,1712,1829,2504,1245,3110]),(66869,[3565,3810,2664,2205,2980,2552,3844,1037,2358,3279,2089,2835,3727,3539,3041,2298,2955,1087,2717,1883,2917,2362,1181,2106,1343,2495]),(65993,[2463,2947,3548,1803,2498,1074,2844,2057,3037,1677,3094,2262,1174,2673,3476,3803,1185,2405,1834,3468,3040,3844,2888,3102,1848,1949]),(65481,[2787,1957,1562,3691,1653,2354,2282,2005,1233,2373,4121,2705,4094,1651,2225,2523,1720,3251,1363,2261,2954,2706,2917,2737,2477,3879]),(69340,[1766,2001,3158,2830,1923,3020,1727,2631,4620,2200,1288,2568,4353,3044,3125,2326,2138,2085,2823,1464,3555,3232,3806,2352,3030,2275]),(75705,[4691,2599,2175,1558,4084,3571,2093,2796,2509,3600,2243,1977,2839,2963,2378,2884,1891,4873,3644,2514,3360,3311,3626,2148,2265,3113]),(71916,[2724,3165,1374,1576,2922,3185,3241,5408,3839,3530,4394,2154,2698,1678,1986,2849,2202,1299,3269,1738,2161,3013,2030,3416,3443,2622]),(80398,[4898,3113,3019,2314,4353,3441,2268,3354,2434,3341,2259,2298,2932,1995,2693,3059,2628,3893,3626,3029,4383,3817,3732,2760,1776,2983])]
private def n1_5 : LNR := [(69373,[3052,2841,2620,2832,2560,3060,2446,3043,2787,2125,2418,2537,2569,2031,2304,2719,2964,2134,2778,3206,2486,2539,3414,3441,2068,2399]),(63106,[2890,1814,2982,1485,2341,871,2433,1926,3102,1796,3191,2066,901,2931,3770,4132,1204,2325,2140,3214,3294,3301,2703,2250,1926,2118]),(64847,[3511,4582,2823,1817,2986,2692,3148,451,2878,2839,2225,2680,3189,3059,2462,1928,3124,1296,1582,1703,2757,1846,1935,2242,1742,3350]),(64749,[4217,3917,2132,1350,2370,1968,2556,1604,2885,3175,2577,2342,3662,2845,2579,2375,3830,1261,2824,1932,2842,2059,807,2082,1536,3022]),(72490,[2441,2882,1188,4237,4160,1659,3086,3240,3429,2221,2089,1700,2508,2582,4500,2033,3516,3495,2422,2691,3098,1429,2284,3390,3640,2570]),(73144,[2732,1629,4046,1743,2137,2506,4169,2654,2873,1859,4111,1647,3755,3740,1450,2623,4434,3741,2633,2709,2311,2545,2927,2924,3272,1974]),(75876,[2692,3543,2164,4684,2412,3414,1394,1642,3002,4578,3677,2428,2357,4620,2000,2923,2781,2516,2938,3761,1660,3900,2785,3036,3439,1530]),(80637,[3619,2938,3088,2118,4049,4359,2817,2881,2174,4111,2221,2795,3054,2691,3912,3914,2363,4945,2668,2677,3817,3342,2731,3593,1461,2299]),(73925,[2103,2875,1619,2246,3672,3393,4572,4368,3895,2921,3752,3366,3485,2453,2881,3425,1169,1490,3473,1584,922,3305,2513,2673,2943,2827])]
private def n1_6 : LNR := [(71457,[2981,2616,2378,2787,2054,3317,3002,3364,2646,2018,2893,3069,2325,2901,2944,2339,3350,2297,2840,3259,2681,2887,3072,2581,2247,2609]),(65662,[2318,2756,3232,1802,1856,1199,3106,2561,2815,1790,3142,1728,1443,3240,3953,3763,569,2856,1983,3514,2717,3390,2440,3036,2138,2315]),(67372,[3721,4249,2767,1721,2589,2204,3633,1523,2455,3567,2243,2625,3319,3333,2994,1748,3481,998,2248,2228,3433,1979,1146,2258,2266,2644]),(69886,[2134,2256,4110,3083,1809,3357,1285,2914,4097,2409,2068,2180,3555,2926,3297,1733,2212,2075,2610,1073,3814,2740,3832,2681,3385,2251]),(73603,[2493,2981,3581,2653,3735,1612,1967,3499,816,2977,1774,3486,3270,3407,3090,3043,3434,1998,2342,2677,1191,3875,3788,2792,3681,3441]),(66784,[1796,1577,3874,2647,3550,3611,1536,2972,2963,3416,2569,3234,2548,2485,2263,1865,2198,2971,1867,4233,2218,1277,1411,3506,1146,3051]),(72017,[2647,2440,1285,4300,2470,3487,1582,932,3110,4166,3034,2319,1682,4440,2302,3198,2636,2496,4221,3678,1917,3423,1942,3125,3733,1452]),(66367,[2595,3713,3405,4005,1537,1919,3204,3746,2507,3136,1295,2976,2105,1584,810,3694,2997,3625,2533,2312,2615,2467,1969,1426,2193,1999])]
private def n1_7 : LNR := [(69661,[3334,2047,2091,2656,1967,3054,3139,2928,2965,2430,2426,2931,2361,2673,2657,2763,3217,2130,2429,3182,2533,2442,3180,2948,2551,2627]),(66657,[2277,2944,3161,1779,2778,677,2765,2547,2722,1542,3187,2403,1379,2895,3392,3376,1317,1875,2119,3936,3665,4040,2872,2739,2580,1690]),(72676,[1894,1768,3987,2149,3261,3031,3962,2176,2597,1624,3751,1362,3563,3256,1522,2932,4280,3786,2802,2642,2335,2763,2755,3521,2880,2077]),(67380,[2959,1776,1919,4172,1780,2196,2407,2131,813,2691,4507,3499,3754,1968,2316,1667,1382,3096,2461,2039,2806,3392,3255,3222,2152,3020]),(63398,[1679,3394,2475,3794,1981,2444,3395,3416,1822,3288,1300,2734,1309,1855,987,3771,2661,3345,2976,1578,3018,1918,2088,1864,2275,2031]),(65217,[1688,1742,3345,1979,3405,2931,830,2886,3537,2713,2645,3997,2315,2381,1654,1804,2501,2902,2476,4358,2195,1397,977,2646,2008,3905]),(67930,[1804,1584,3356,2404,3658,2547,2130,3658,2854,3133,2449,3404,3331,2741,2017,1123,1808,2629,2917,4655,2638,1186,1384,3256,1913,3351])]
private def n1_8 : LNR := [(70741,[2920,2870,2273,2612,2348,3577,2909,2936,2942,1960,2572,3093,2051,2729,2207,2470,3208,2422,2340,3283,2696,2825,2949,2857,2572,3120]),(69408,[3034,2364,3886,2660,3194,2760,1754,3321,666,2971,1839,1906,2360,3119,3623,3276,3485,1880,2001,2457,851,3092,2880,2545,3515,3969]),(73551,[2649,3240,1693,4225,4222,1416,2895,2768,3982,1940,3203,2936,2087,2937,4399,1843,3561,3833,1705,1873,2608,1697,2915,2855,3289,2780]),(70004,[2244,2390,1960,2360,3758,3693,4318,3456,3533,3075,3647,2621,3143,1822,2577,3606,1137,1211,3457,1768,966,2673,3245,2140,2623,2581]),(65665,[2721,3761,2891,4067,1015,2293,2946,4123,2110,2703,1482,2952,2973,2287,1268,4278,2466,3844,2492,2364,2256,1307,2235,1001,2301,1529]),(75370,[2985,3145,1870,4288,2482,2974,1579,1424,3380,4036,3101,3001,2203,4707,1719,3398,2252,2521,3994,2865,2086,3188,2664,4033,3562,1913])]
private def n1_9 : LNR := [(71208,[3257,2487,2404,3016,1870,3166,3198,2942,2975,2253,2242,2958,2470,2677,2675,2279,3077,2650,2998,3315,2265,2848,3244,2765,2299,2878]),(66362,[4113,4845,2890,1707,3159,2394,3145,1194,2358,2691,2046,2870,3536,3162,2268,1579,2864,1087,2562,1947,2847,2042,1973,2838,1699,2546]),(66752,[2795,1827,1446,3354,1580,2669,2342,1781,664,2628,3895,3184,3925,1005,2489,2574,1740,2993,2537,2540,3433,2725,2786,3350,3254,3236]),(72175,[1468,2982,2689,1700,2549,2012,2306,3790,382,3073,1868,3203,3023,4076,3862,3469,3626,2189,2885,2610,1424,2692,3672,2588,3799,4238]),(77926,[3989,3049,2148,1509,3911,4028,2235,3729,2122,3217,2658,2481,2314,3230,2822,3247,2291,4625,3461,2845,4476,3538,2941,2100,1911,3049])]
private def n1_10 : LNR := [(69753,[2677,2621,2140,2805,2672,3348,2786,2499,2598,2097,2605,2944,2519,2196,2858,2753,3386,2426,3283,3345,2379,2667,3264,2144,2242,2499]),(74993,[1879,1801,4086,2573,2603,2910,4521,2596,2311,1502,3339,1005,3394,3698,1564,2547,4101,3324,3974,3042,3034,2993,1897,3693,3273,3333]),(69663,[1893,1481,3986,3571,1793,4134,1672,2648,4138,1843,1569,2290,3314,3215,3032,2672,2557,1302,2378,1139,4633,2971,3334,2342,2855,2901]),(65533,[1734,3999,3346,3539,1453,2586,3023,3638,2063,3794,1645,2707,1546,1296,2066,2746,2989,4289,2858,1610,2301,2571,1828,2120,2303,1483])]
private def n1_11 : LNR := [(72624,[3016,2676,2484,2489,1674,3238,3224,2877,3077,2675,2431,3631,2438,2914,3238,2394,3012,3039,2929,2859,2407,2639,2754,2795,2799,2915]),(65174,[2589,2439,3391,1458,1737,458,2857,2130,3707,1888,3282,2043,855,3268,3610,3718,859,2965,1735,3212,3212,3650,2624,2837,2315,2335]),(63673,[3212,1571,1001,2971,1368,1735,1552,1824,1900,2835,3773,2656,3856,634,2713,2506,2790,2788,2600,2071,3036,2963,1989,2810,2640,3879])]
private def n1_12 : LNR := [(71408,[2879,2816,2784,2404,2657,2445,2967,2178,3074,3169,2316,2918,2951,2040,2426,2609,2695,2550,2748,3167,2823,2162,3756,3094,3264,2516]),(77313,[2671,3812,2583,4710,4268,2039,2875,2819,2947,1638,3976,2789,1953,2816,4838,2244,3342,3029,3299,2394,3426,814,3180,2605,2960,3286])]
private def n1_13 : LNR := [(70401,[3084,1978,2565,2935,2333,3184,3386,2438,2600,2655,2562,3171,2185,2584,3096,2219,2816,2530,2634,3383,2671,3009,2934,2139,3039,2271])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2704 190102016 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2704 190102016 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2704 190102016 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,4,5,6,7,8,9,10,12,15,16,20]
private def cSh2 : LNN := [[11,0,1,0,2,3,4,5,6,7,9,7,11,2],[0,11,0,1,6,2,3,4,5,11,8,8,7,3],[1,0,11,1,5,6,2,3,4,10,7,9,8,4],[0,1,1,11,3,4,5,6,2,8,10,11,10,6],[2,6,5,3,11,0,1,1,0,2,4,7,8,7],[3,2,6,4,0,11,0,1,1,6,3,11,7,8],[4,3,2,5,1,0,11,0,1,5,2,10,11,9],[5,4,3,6,1,1,0,11,0,4,6,9,10,10],[6,5,4,2,0,1,1,0,11,3,5,8,9,11],[7,11,10,8,2,6,5,4,3,11,1,2,3,7],[9,8,7,10,4,3,2,6,5,1,11,5,6,10],[7,8,9,11,7,11,10,9,8,2,5,11,0,2],[11,7,8,10,8,7,11,10,9,3,6,0,11,6],[2,3,4,6,7,8,9,10,11,7,10,2,6,11]]
private def cU2 : LU1 := [[(2,9,10,20000),(2,9,10,20000),(7,8,10,20000),(7,10,11,20000),(7,10,11,20000),(7,8,10,20000),(7,8,10,20000),(8,10,12,20000),(8,12,13,20000),(8,12,13,20000),(8,10,12,20000),(7,8,10,20000),(2,9,10,20000),(2,9,10,20000),(2,10,11,20000),(2,10,11,20000),(7,10,11,20000),(8,10,12,20000),(2,10,11,20000),(2,10,11,20000),(8,10,12,20000),(7,10,11,20000),(8,12,13,20000),(8,12,13,20000)],[(3,9,10,20000),(3,9,10,20000),(6,8,9,20000),(6,8,9,20000),(6,8,9,20000),(8,10,11,20000),(8,10,11,20000),(6,8,9,20000),(3,9,10,20000),(3,9,10,20000),(8,10,11,20000),(8,10,11,20000)],[(3,9,10,20000),(3,9,10,20000),(7,9,12,20000),(7,9,12,20000),(4,10,13,20000),(7,9,13,20000),(4,10,13,20000),(7,9,13,20000),(4,10,11,20000),(4,10,11,20000),(4,10,13,20000),(4,10,11,20000),(9,10,13,20000),(9,10,13,20000),(4,10,11,20000),(4,10,13,20000),(8,11,12,20000),(3,9,12,20000),(3,9,12,20000),(8,11,12,20000),(8,11,12,20000),(7,11,11,20000),(7,11,11,20000),(8,11,12,20000),(3,9,10,20000),(3,9,10,20000),(7,9,12,20000),(7,9,13,20000),(9,10,13,20000),(3,9,12,20000),(9,10,13,20000),(3,9,12,20000),(7,9,13,20000),(7,9,12,20000)],[(6,10,11,20000),(6,10,11,20000),(6,10,11,20000),(6,11,12,20000),(6,11,12,20000),(6,10,11,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(8,12,13,20000),(8,12,13,20000),(7,11,13,20000),(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(7,11,13,20000),(8,12,13,20000),(8,12,13,20000)],[(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000)],[],[],[],[],[],[]]
private def n2_0 : LNR := [(51228,[2175,1896,1814,2004,1955,1930,1481,2365,2134,1663,1808,1861,1596,1920,1822,2151,2798,1844,1751,1991,2277,1681,2156,1714,2033,2408]),(49172,[2566,2503,1835,2628,2929,1784,1760,1569,2496,1352,2241,2643,1648,2680,1717,2263,988,953,1044,483,1757,1940,2208,2199,1312,1674]),(45366,[1798,693,1030,2237,1079,2460,2360,2470,1481,2372,1933,1143,1756,3186,1940,1737,1085,1799,1408,1841,1146,1647,1869,574,1864,2458]),(48997,[2058,2711,2232,2961,2526,1700,1307,1756,2691,1373,2164,2569,1668,2771,1845,1702,921,1281,715,1200,1730,2171,2090,2144,845,1866]),(49742,[788,2169,1780,1724,1772,1070,2140,1081,2289,1716,2449,1619,1941,1903,708,3060,1327,1373,2252,2578,2102,2223,2590,1912,3007,2169]),(49970,[1425,1889,3213,2040,1455,1860,2429,1974,1498,2964,1614,1148,1007,2482,1808,2177,2558,1875,2093,966,2305,1567,1911,2961,1832,919]),(47178,[2130,1402,1483,1334,2519,2646,1326,2272,1130,1218,2943,1409,886,1152,2504,1914,1052,2103,2052,2573,2137,1472,2597,2093,2298,533]),(55791,[2878,1877,2154,1321,1988,1744,2679,2283,1867,2222,1351,1807,2207,2315,2842,2598,1237,2025,1485,3349,2131,2398,1539,3280,1348,2866]),(44931,[1824,1649,2723,918,1418,1420,1815,969,2440,1416,1387,1704,1316,671,2707,904,1698,2557,1783,988,1109,2418,2575,1668,1795,3059]),(48560,[1757,3315,857,1357,1822,2297,1442,1445,1578,3474,2470,2652,1325,1539,1809,1491,1883,1888,2501,1853,1823,1066,973,1783,1665,2495]),(50313,[2139,3151,1782,2245,1883,1715,2376,3345,1414,1456,1963,1580,2310,1252,1057,2182,2274,3014,1605,1584,553,2930,1187,1827,2343,1146]),(48689,[805,2704,1295,1710,2203,1995,892,2215,2263,3513,2464,2611,1702,1117,2133,1198,1547,2029,2429,2193,2030,1032,523,1854,1660,2572]),(51459,[2495,1352,2412,955,1570,1804,2078,1743,1820,1420,3503,2524,3331,2556,1437,1517,2611,1854,2445,1859,1756,1429,1827,2136,1374,1651]),(50296,[403,2436,1691,1726,1550,1168,2111,1091,2488,1863,2301,1793,2183,1912,1130,3099,1586,1515,2044,2679,1801,2224,2814,1779,2801,2108])]
private def n2_1 : LNR := [(52895,[2080,1846,2066,2261,2036,1674,1725,2387,1975,1769,1732,2269,1490,1938,2051,2347,2508,1941,2199,2127,2255,2078,2188,1630,1936,2387]),(50132,[2530,2615,1840,2363,2635,1689,1358,1693,2785,1559,2341,2992,2173,2804,2061,2523,988,1493,959,387,1939,1732,2092,1623,1704,1254]),(46801,[2157,756,1554,2300,1003,2370,2086,2446,1701,2568,1785,1133,1944,3015,1608,1974,925,1832,1841,1666,1161,1345,2145,556,2339,2591]),(48243,[2007,1814,2948,1405,2011,1070,2747,1292,2609,1743,1523,1838,1290,984,2640,460,1475,2733,1706,1504,1602,2022,2249,1563,2499,2509]),(47209,[608,2127,1122,1393,1839,946,2424,826,2011,1874,2200,1585,1718,2088,1166,2643,1724,1243,1700,2849,2248,2738,2436,1515,2577,1609]),(50095,[570,1383,3037,2282,2036,2024,2447,2041,1487,2719,1597,1733,1404,2304,1840,2228,2882,2518,1466,868,2101,1364,1612,3294,1827,1031]),(47633,[1953,1722,2110,1193,2568,2736,791,2347,758,1450,2035,2002,1457,1541,2475,1674,1221,2238,1726,2975,1911,1321,2882,1672,2387,488]),(52974,[2744,1387,1477,832,2268,1302,2471,2457,1929,2167,1702,1265,2696,2207,2941,2593,1461,1966,1035,2724,2305,1957,1338,3396,1631,2723]),(52703,[2388,1149,2417,1850,2146,1713,2275,1499,2475,1533,3536,2046,2912,2599,1773,1051,2987,1445,2930,2642,878,1561,2151,1992,1193,1562]),(45726,[1908,1851,2775,2713,1590,2301,1612,897,1268,1511,1306,1802,3023,1042,2260,2362,2166,1014,1369,2281,2377,1755,330,952,1525,1736]),(48006,[2198,2274,2455,2756,1214,3326,2115,901,1532,791,1873,1284,2147,1329,1953,1725,2342,1337,949,2184,2847,1401,783,1499,2289,2502]),(51155,[1809,3294,1386,1800,2276,2166,1764,1334,1622,3428,2245,2736,1485,1677,1832,1854,1604,2009,3053,2013,1621,1029,1011,1939,1685,2483]),(50105,[1352,1335,3012,2250,1224,1865,1896,1823,2005,3225,2103,1232,891,2160,1843,2242,2552,2383,1670,1257,2276,1917,1758,3168,1929,737])]
private def n2_2 : LNR := [(53499,[2120,2262,2133,2001,1866,2357,1795,2293,2194,1969,1715,2147,1716,2218,2170,1751,2712,1655,1912,2221,2021,2068,2290,1728,1967,2218]),(47047,[1612,913,1880,2219,1443,2729,2871,2587,1923,2502,1621,1357,1973,2701,1085,1773,831,1680,1881,1713,1365,1125,2221,695,1856,2491]),(53658,[3269,1681,1245,673,2200,1420,2647,2524,1815,2521,1574,1494,2271,1925,2841,3029,1415,1784,1681,2472,2186,2339,1601,2932,1742,2377]),(46387,[1646,1665,2541,679,2182,1138,2573,1365,2295,1732,1629,2223,1605,771,2799,1074,2004,2747,1592,870,1762,1705,2460,849,2025,2456]),(48186,[857,2164,1320,1741,1610,1130,2114,445,1804,1795,1893,2046,1587,2359,1493,2452,1824,1026,1655,2658,1411,3154,2370,2075,3106,2097]),(48576,[656,1630,3278,2133,1941,1726,2408,1951,1105,2626,1672,1211,1416,2379,2167,2005,2705,1440,2066,601,2104,1662,1732,3203,1624,1135]),(44969,[1860,1735,2280,989,2332,2228,812,2411,521,1180,1461,2266,1093,1755,1859,1829,1041,2040,1939,2719,2301,989,2715,1779,2077,758]),(49488,[2031,2026,485,2856,1870,1660,1697,1607,2026,2144,407,1342,3083,1492,1678,939,1912,2714,3000,1780,2558,2592,2833,2262,1102,1392]),(47460,[1469,2863,841,1370,1982,2330,870,1385,1994,3334,2586,2441,1140,1688,1577,1407,1782,2119,2562,2033,2062,1075,460,2011,1547,2532]),(50186,[2101,3000,1869,2827,1640,1303,2252,3688,1218,1353,2409,1560,2011,896,1028,1548,2061,2795,1491,2036,784,2939,1285,2139,2333,1620]),(46419,[2228,1971,2220,2526,1568,2892,1977,643,1994,1383,1892,1058,2586,698,2471,2391,2345,1273,1472,2466,2350,1526,530,1056,1668,1235]),(49212,[1889,1452,1914,1677,2484,2927,858,2314,1024,1307,2376,1884,1107,1189,2608,2369,974,2262,2400,2633,1365,1492,3171,2285,2205,1046])]
private def n2_3 : LNR := [(51916,[1967,1984,1862,1837,2028,2177,1743,2455,2185,1766,1638,2117,1508,1963,2020,2042,2691,1438,2073,1820,2195,2032,2211,1726,2132,2306]),(48947,[1286,1757,2964,1981,559,1692,1633,1932,1499,3265,2035,1336,1176,2213,2190,2125,2625,2089,1404,1376,2264,1880,1983,2994,1624,1065]),(46944,[2046,1535,2026,1310,2558,2601,845,2189,562,1199,2189,1834,1251,1288,2203,1931,1005,2023,1947,2481,1828,1354,2799,2366,2435,1139]),(55253,[3308,1747,2046,1338,2717,1221,2403,2217,2189,2768,1483,1520,2318,1977,2249,2521,1694,2261,1204,3361,2311,1892,1703,2684,1416,2705]),(46739,[2158,1587,2303,833,1712,1549,2496,936,2380,1608,1547,2317,1475,836,2990,1219,1619,2744,1716,658,1304,2342,2300,1494,2107,2509]),(48758,[561,1817,1329,1446,2394,1106,1951,556,2086,2011,2091,1889,1955,2516,1206,2511,1962,1478,1716,2639,1556,2888,2216,1791,3327,1760]),(45480,[2245,1922,2509,2746,1685,2553,1829,1037,1670,1689,1356,1331,2701,627,2100,2062,2283,708,1462,2345,2256,1732,424,888,1968,1352]),(52652,[1651,1775,768,3107,1990,1877,1551,1779,2560,1921,1203,1285,3268,2136,2402,1117,1938,2580,3106,1862,2565,2242,2860,2229,1822,1058]),(50896,[2267,1008,2710,949,1664,1937,1964,1959,1733,1414,2996,2939,3344,2460,931,619,2496,1351,2430,2176,1838,2070,1451,2512,1763,1915]),(50509,[1842,2518,844,2464,1664,1887,1966,1456,1619,1758,836,1474,3087,2180,1990,1138,1886,2683,2620,1713,3252,2116,3120,1702,1158,1536]),(45753,[2125,1590,2403,1373,1373,1071,2242,1083,2675,1655,1379,2146,1259,602,2608,880,1827,2684,1702,1324,1028,1819,2443,1706,2237,2519])]
private def n2_4 : LNR := [(52090,[1858,1679,1880,2118,2375,1953,1566,2308,2225,1744,1824,1898,1658,2019,2003,2000,2751,1963,1760,2040,2410,1882,2082,1697,2031,2366]),(47805,[2444,2508,1779,2744,2422,1686,1269,1297,2610,1258,2027,2625,1283,2863,1852,2079,949,1637,745,1072,1713,2274,2064,2088,1066,1451]),(48083,[1598,397,1387,2278,2142,3115,2476,2598,1569,2839,1891,1349,2168,2625,1370,1968,930,1974,1966,1249,1054,2052,1975,688,1912,2513]),(46087,[1884,756,1468,2307,1250,2682,2259,2298,1911,2983,1442,1484,1682,2754,1397,1873,1360,1759,1479,2229,610,1457,2249,539,1582,2393]),(46123,[2066,2421,1288,2763,2469,1623,1412,1834,2792,1582,2376,2768,1509,1906,1901,1688,975,472,434,1043,1720,2138,2110,2373,904,1556]),(48675,[670,2436,1672,1241,1776,1303,2117,898,2552,1631,2338,1174,2103,2260,803,2967,1566,1345,1966,2679,2196,2058,2599,1577,3009,1739]),(49889,[2137,1901,2298,2015,2771,2681,987,2199,511,1094,1971,2133,1076,1425,2508,2162,935,2152,2683,2803,1573,1233,2873,2210,2548,1010]),(46953,[1631,2982,537,1028,2046,2247,1435,1411,1734,2998,2152,2682,1355,1947,1566,1618,2169,2358,2484,1588,1906,761,479,1768,1875,2196]),(49128,[2386,1797,2647,2802,1734,2909,2401,924,1709,1434,1581,1618,2151,931,2190,2248,1985,1022,1924,2107,2459,2495,371,1284,2369,1650]),(48310,[1444,2765,1014,1683,2298,2099,1339,1693,2153,2989,2603,2233,1585,1490,1616,1515,1618,2523,2584,1927,2135,657,412,2009,1642,2284])]
private def n2_5 : LNR := [(51851,[2024,1717,1660,2129,2027,1898,1830,2463,2102,1449,1799,2001,1503,2021,2054,2100,2698,1678,2094,1932,2290,1951,2094,1863,2101,2373]),(49583,[2050,2266,2297,2959,2613,1502,1317,1923,3005,1459,2177,3071,1402,2786,1952,2025,813,1713,1021,1322,2045,2326,1840,1591,896,1212]),(44042,[1964,395,1210,2329,1425,2258,2326,2389,1028,2441,1512,1534,1747,2738,1395,1798,1102,1738,1599,1690,884,1744,1904,665,1737,2490]),(44859,[1953,232,1496,2212,1847,2710,2405,2366,2099,2371,1529,1263,1796,2305,726,2225,1319,1996,1633,1669,589,1117,1857,1014,1718,2412]),(47712,[2172,1870,2866,889,1675,1726,2795,1331,2697,1414,1829,1614,1020,897,2401,774,1413,2648,1951,1044,1984,2134,2385,1401,2036,2746]),(48798,[1184,2071,2793,2163,1319,1324,3004,2121,1333,2848,1655,1406,1241,2501,2520,2050,2723,1361,2022,1087,1806,1197,1987,2781,1693,608]),(53434,[2976,1246,2751,1658,1559,1844,1346,1084,1949,2030,3497,2462,2872,2406,1069,1719,2993,2056,2597,2027,1140,1922,2372,2264,1539,2056]),(48139,[1269,2843,832,1470,2596,2090,1613,1387,1521,3016,2212,2493,1076,1749,1882,1529,2036,1876,2861,1960,1743,1457,544,2042,1363,2679]),(48761,[2335,2068,2415,2948,1857,2899,2161,608,1568,1279,1868,1354,2465,1150,2439,2351,2131,1319,1485,2072,2463,1703,657,1196,2233,1737])]
private def n2_6 : LNR := [(52234,[2053,2048,1642,2066,1415,2324,2016,2442,2001,1876,1828,2473,1881,1870,2181,2031,2378,1585,1645,1895,2250,1758,2351,1882,2185,2158]),(47485,[2342,2584,2210,2693,2516,1185,1419,1945,3023,1220,2007,2509,1652,2511,1458,2113,744,946,1254,981,1704,1581,2067,2056,1200,1565]),(46212,[1792,946,1534,2314,1810,2473,2363,2385,2368,2565,1827,709,1584,3051,1695,1278,1503,1593,1769,2231,764,1065,1977,548,1896,2172]),(54985,[2650,1594,2002,532,2443,1884,2393,1997,1942,2259,1085,1822,2773,2656,3231,3096,1399,2448,1312,2659,2370,2536,1261,2760,1303,2578]),(49677,[821,2057,1518,1293,2136,1644,2358,763,2239,1796,1876,1982,1852,2257,758,2281,1861,1143,1673,2665,2168,3044,2201,2017,3539,1735]),(48297,[2212,2132,522,2722,1277,1558,1530,1411,1927,1839,528,1199,2876,2001,1862,846,1748,2630,3156,1813,2804,2435,3092,2112,912,1153]),(50728,[2500,948,2540,1259,1375,1627,2217,2020,1873,1130,3218,2912,2801,2634,1197,972,2545,1467,2921,2026,1732,2208,1190,2262,1713,1441]),(49462,[1878,3363,1873,2017,1598,1728,1703,3383,1113,1410,2202,1318,2674,1502,1426,1976,2287,2844,1350,1788,657,2844,1137,1699,1998,1694])]
private def n2_7 : LNR := [(51939,[1863,1554,1488,2069,1755,1966,1948,2616,2310,1778,1914,2407,1894,1848,2188,2028,2476,1819,1823,1765,2349,1763,2059,1965,2302,1992]),(47837,[2621,2324,1978,2779,2811,1310,1942,1992,2963,1287,2158,2457,1040,2419,1473,1838,713,1377,1168,1117,2205,2215,1531,1939,1011,1169]),(45434,[1789,1919,1609,1211,1668,2969,679,1983,901,738,1986,1842,1123,1550,2823,2279,1452,1725,2123,2628,1262,1329,2966,2177,1710,993]),(46097,[1246,1790,2796,865,1848,1697,1654,1739,2653,1974,1596,1779,1640,444,2520,584,1666,2174,1312,1356,1682,2410,2485,1436,1769,2982]),(50334,[2366,3389,1778,1929,1590,1657,2347,3534,1646,1642,2205,1190,2020,1307,748,1946,2303,2712,1819,1678,786,3054,1172,1752,2540,1224]),(50310,[1561,1706,1185,2690,2367,1847,1658,1569,1803,2263,684,1649,3182,1635,1535,1076,1952,2590,2884,2010,2775,2713,2863,1869,941,1303]),(49571,[2364,2268,788,2720,1560,1820,1543,1143,1781,1843,537,1341,2961,2199,1425,1049,1996,2544,2716,1647,2574,2026,2996,2503,1527,1700])]
private def n2_8 : LNR := [(52334,[1737,1943,1645,1810,1661,2600,2114,2249,2399,1512,1718,2464,1622,2123,2245,2145,2297,1975,2126,1936,2070,2071,1869,1927,2080,1996]),(52330,[1054,1855,3100,2444,1587,1935,1946,2048,1385,3297,1626,1874,2001,2296,2260,2266,2845,2095,1351,502,1943,1368,2336,3320,2581,1015]),(54903,[2645,1801,1708,1388,2165,1794,2455,2157,1745,1695,2269,1165,2818,2456,2487,2471,1317,2720,986,2389,2768,1641,1702,3268,1821,3072]),(48066,[2060,2269,2945,2791,1716,2570,2102,565,1499,1693,1025,2073,2853,1137,2275,2647,2226,1860,1221,2779,2127,1540,637,443,1503,1510]),(51785,[2008,3448,1999,1974,1775,1593,2008,3810,1242,1681,2504,1298,2304,1217,1316,2062,2098,2763,1706,1696,1128,3263,1521,1391,2308,1672]),(52493,[2736,1339,2667,1327,1384,1740,2516,1748,1826,1513,3680,2723,2970,2422,1126,826,2575,1290,2838,2204,1741,1928,2045,2215,1420,1694])]
private def n2_9 : LNR := [(48590,[1951,1382,1422,1790,2302,1924,1709,2159,1886,1484,2008,1817,1613,1721,1497,2062,2525,1884,1764,1552,2238,1875,1666,2120,1993,2246]),(47036,[2274,730,1739,2538,1580,2574,1951,2534,1504,2433,1938,734,1605,3279,1570,1521,671,1740,1893,1669,1293,1716,1882,505,2504,2659]),(52021,[744,1728,1513,1999,1605,814,2060,1180,2203,2009,2726,2266,2282,1895,1766,3453,1121,1936,2251,2129,2419,2354,2371,1756,3487,1954]),(47122,[593,1687,2743,2544,1269,1327,2786,2332,1317,2465,1480,1303,1339,2315,2195,1814,2554,1466,1799,1361,1784,1045,1679,3288,1624,1013]),(49971,[1083,3021,1362,1705,2308,2301,1344,1737,1561,3105,2420,2665,1448,1915,2156,1434,1636,2087,2998,1847,2117,1232,589,1658,1601,2641])]
private def n2_10 : LNR := [(50128,[1820,1577,1519,2001,1633,2042,2415,2265,1948,1452,1629,2775,1619,1970,2011,1846,2224,1974,1929,2053,2069,1779,1860,1752,1818,2148]),(55754,[3092,1886,1798,865,1894,1715,2529,2627,2267,2778,1651,1192,1994,2232,2959,2851,1388,2102,969,3358,2476,2571,1724,3068,1236,2532]),(42374,[1757,1569,2640,787,1308,1120,1564,1328,2488,1152,1111,1440,1560,626,2351,941,1428,2373,2091,1010,1079,1775,2142,2086,1567,3081]),(50547,[2510,1937,679,2419,1781,1293,1565,1584,1362,2887,893,2128,3203,1428,2077,1431,1907,1968,2914,1359,2798,2738,2898,1660,1813,1315])]
private def n2_11 : LNR := [(49894,[1786,1585,1891,2021,2850,1711,1882,2002,1750,1621,1891,1457,1680,1940,2115,2114,2401,1671,2400,1817,1999,1982,1644,1941,1828,1915]),(48326,[2331,2361,2485,2351,2988,1813,1382,2313,3168,1387,1905,2699,1335,2675,1416,1680,652,1183,674,996,2596,1896,2124,1627,1059,1230]),(48764,[115,2366,1956,1200,1198,1150,1899,1524,2276,1156,1753,2066,2442,2288,1480,3254,1055,1221,2599,2163,2167,2476,2113,1904,2649,2294])]
private def n2_12 : LNR := [(51073,[2193,1720,1946,2318,1821,1625,1497,2070,1940,1764,1811,2177,1521,1757,1600,2253,2626,2103,1842,2170,2251,1635,2117,1897,2053,2366]),(45497,[2010,1537,2544,1218,1791,866,2133,1385,2949,1555,1461,1482,1190,1213,2760,574,1795,2589,1916,1371,1089,1862,2082,1315,2408,2402])]
private def n2_13 : LNR := [(49025,[1902,1705,1819,1821,2091,1764,1528,2326,1912,1645,1586,1999,1576,1705,1648,2069,2835,1520,1850,1974,2197,1690,1998,1782,1817,2266])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 2359296 1905 94354650 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 2359296 1905 94354650 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 2359296 1905 94354650 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,2,3,5,6,7,8,9,10,11,12,15,16,20]
private def cSh3 : LNN := [[11,1,1,2,3,4,5,6,7,8,9,7,11,2],[1,11,0,5,6,2,3,4,10,11,7,9,8,4],[1,0,11,4,5,6,2,3,9,10,11,10,9,5],[2,5,4,11,0,1,1,0,2,3,4,7,8,7],[3,6,5,0,11,0,1,1,6,2,3,11,7,8],[4,2,6,1,0,11,0,1,5,6,2,10,11,9],[5,3,2,1,1,0,11,0,4,5,6,9,10,10],[6,4,3,0,1,1,0,11,3,4,5,8,9,11],[7,10,9,2,6,5,4,3,11,0,1,2,3,7],[8,11,10,3,2,6,5,4,0,11,0,6,2,11],[9,7,11,4,3,2,6,5,1,0,11,5,6,10],[7,9,10,7,11,10,9,8,2,6,5,11,0,2],[11,8,9,8,7,11,10,9,3,2,6,0,11,6],[2,4,5,7,8,9,10,11,7,11,10,2,6,11]]
private def cU3 : LU1 := [[(1,8,10,20000),(2,8,10,20000),(1,8,10,20000),(2,8,10,20000),(4,8,12,20000),(4,8,12,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(1,8,10,20000),(1,8,10,20000),(4,8,12,20000),(1,10,11,20000),(4,11,12,20000),(4,11,12,20000),(1,10,11,20000),(4,8,12,20000),(2,8,10,20000),(2,8,10,20000),(1,10,11,20000),(1,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(6,8,12,20000),(6,8,12,20000),(3,10,13,20000),(6,8,13,20000),(7,9,13,20000),(3,10,13,20000),(7,9,13,20000),(6,8,13,20000),(3,10,11,20000),(3,10,11,20000),(3,10,13,20000),(3,10,11,20000),(8,10,13,20000),(8,10,13,20000),(3,10,11,20000),(3,10,13,20000),(3,12,12,20000),(7,11,12,20000),(7,11,12,20000),(3,12,12,20000),(7,11,12,20000),(7,11,12,20000),(6,8,12,20000),(6,8,13,20000),(8,10,13,20000),(8,10,13,20000),(6,8,13,20000),(6,8,12,20000),(7,9,13,20000),(7,9,13,20000)],[(7,8,12,20000),(7,8,12,20000),(7,8,12,20000),(7,8,12,20000),(9,10,13,20000),(9,10,13,20000),(9,10,13,20000),(9,10,13,20000)],[(4,11,12,20000),(7,11,12,20000),(4,11,12,20000),(7,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,12,13,20000),(4,12,13,20000),(7,11,12,20000),(7,11,12,20000),(4,12,13,20000),(4,12,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(676049,[22676,14752,21028,21681,22007,22334,23124,20934,17353,15976,24710,23155,20975,21025,21031,23723,19251,19830,21023,25386,21321,22171,21555,18596,24707,26409,21391,15892,23490,20026,22309,16208]),(707222,[30668,22893,16429,25903,18143,24787,17336,28502,24229,18524,22962,23461,19226,20061,10748,19570,20252,25173,24500,7516,37198,30749,24836,27527,16527,20528,28705,8992,20315,21972,20534,28456]),(724691,[28040,26129,21039,26098,17126,20963,22975,31683,16734,20914,19143,21427,17795,13568,18287,26254,26393,21356,35287,9388,32880,24996,27989,30443,20914,20945,23368,12001,21765,21739,20607,26445]),(644758,[17677,27899,23349,12395,12001,16991,10515,26584,23327,19082,29752,12859,19755,13822,20005,8522,19045,34848,23765,20648,14434,25040,23819,19426,24815,25424,18859,24993,25710,20824,17756,10817]),(695989,[9596,28879,21914,24570,28242,12692,22399,23540,24774,19930,13105,19330,22319,23289,17556,18325,29710,17595,18886,35813,36415,29428,18976,18480,17283,25657,14495,25704,21773,14370,21156,19788]),(720483,[24740,12930,34651,21380,16193,9501,12571,15009,20953,25469,24512,25757,27820,29997,32057,25114,21756,25513,21417,26458,24724,19723,31858,23740,23281,14407,20162,25274,18872,18139,17909,28596]),(676830,[13774,19815,19025,15290,18680,34786,27471,23106,17043,18941,12613,27597,13376,19416,25482,18378,27203,28843,17401,30714,18026,23736,17534,23355,23113,9502,32678,20364,17832,22747,14405,24584]),(650744,[22174,11805,9800,24011,17579,24197,17540,11424,26609,20023,10036,14323,31085,16019,26770,24863,10501,21601,18315,14714,17942,35157,15334,27833,26000,21055,12306,28260,23337,24137,23373,22621]),(677579,[8062,25390,30308,30567,29293,23453,24115,15573,27756,26602,25783,18650,22248,22244,23997,25159,20616,13854,21910,8818,18123,17691,20447,21077,16116,18025,31291,16655,33680,17771,10873,11432]),(624801,[17020,17800,15084,29529,16017,13117,24419,19081,6635,18554,20386,22115,19524,28850,14559,6037,22500,16353,23826,18005,17753,10203,14519,25759,25686,16189,22807,26170,24750,16229,28517,26808]),(701647,[35209,19374,29163,13810,23397,28436,26214,26826,24931,28261,18809,16393,19304,19756,25243,9145,16951,4923,18276,21544,25329,20404,21094,11666,22077,19805,24753,30898,22272,28523,27578,21283]),(639562,[10707,27118,29865,30617,19844,21400,23648,11776,26882,21988,21076,21102,20132,18078,23745,22722,22593,9487,20273,10738,12708,22630,24973,17261,18385,16116,31622,13613,23337,15033,16264,13829]),(675688,[18846,28599,24264,17274,26150,27513,27764,16471,15684,13878,18523,28670,21011,28043,19139,22843,24478,25307,9397,8550,13304,18580,30563,18799,21540,26851,2983,22566,20825,27050,21380,28843]),(627517,[23407,24359,20476,8801,8957,13060,15755,24887,23918,16935,21788,17627,22148,17639,17790,11067,27877,31679,27271,18216,14113,20844,23190,18200,17428,24050,19423,22336,26473,26076,15759,5968])]
private def n3_1 : LNR := [(670368,[24012,20027,17435,21213,21756,19409,27708,18296,18780,19333,21097,17426,21609,28295,18318,19748,21709,16966,22284,25428,19570,20945,23350,21670,23380,23303,20503,15955,20645,19773,20165,20260]),(684647,[15393,19036,14357,14529,24179,32807,16476,23598,23784,29865,27627,30766,28070,13956,19375,21151,18688,17950,25842,26548,17434,17135,27251,22392,23507,25305,16932,19012,11201,6417,29790,24274]),(678836,[18907,23130,16513,15759,16984,31815,21459,18744,22579,18025,11299,32475,19170,21113,23859,19452,22056,26737,19385,34716,21601,19141,14508,22776,21299,8881,35438,16194,22725,29222,9474,23400]),(607681,[19352,9006,16422,13680,17364,21884,21020,10525,21643,20130,9748,17866,22450,15989,25984,22016,9856,17063,19934,14117,16252,28722,11155,28261,18126,27019,12244,25210,31309,18038,18096,27200]),(654549,[21778,28483,13001,15517,9793,21930,11403,22487,14663,17848,31475,13912,27476,21760,23279,12202,17834,30953,29256,23583,16930,32134,19035,11630,21351,20644,19658,26264,26176,23257,21073,7764]),(636494,[12854,29746,29342,17407,25470,12120,19716,22308,27490,20565,10232,21092,12633,20896,12918,22163,21693,24970,16292,30620,33637,25817,16709,14450,16554,21124,7479,17119,21060,11798,24154,16066]),(720967,[18984,12327,27588,17475,21856,6415,15070,25438,19467,21112,25753,24201,29375,33546,28206,27995,29279,21694,15682,20649,21034,26805,30647,31310,13061,19851,28075,32652,16492,18661,15977,24290]),(650481,[32329,26852,20698,15081,32741,16276,14525,10336,20341,14526,27584,11213,18864,9576,20762,31984,27710,19887,24029,22395,19134,16937,6292,17947,24392,17283,26876,20897,9183,24448,19550,29833]),(713779,[19365,32231,27794,18236,32154,28884,24857,27891,11612,14054,19169,25621,22717,28231,23839,28421,19323,28807,15004,12466,8812,15571,25523,20349,24576,22586,9352,22686,26701,29982,23527,23438]),(634139,[3844,24888,32472,31749,20246,24404,24922,11624,26984,22946,22196,18330,21740,17859,20990,20402,23164,12422,24914,7473,10571,26312,23916,13524,19161,17570,32611,14281,21106,15649,16515,9354]),(720190,[28881,20516,30825,16554,23894,26128,27794,24704,29814,26039,22662,19177,19724,21465,29217,6652,15274,9788,17402,20737,31261,16146,19873,17147,25566,20682,23853,29734,18650,32764,29529,17738]),(663319,[22821,8415,18045,39692,20772,14212,16501,29991,20688,26759,26579,21046,18304,19734,18816,12689,28400,25868,17931,18651,15820,1879,16697,19163,27591,22702,18625,24986,33015,16582,16096,24249]),(749864,[24633,16435,29165,22720,13848,6454,18441,19968,24319,33033,28440,24259,19682,33314,33514,35812,21442,27592,20747,23137,24351,24506,33018,20582,22107,15630,22647,26191,17269,19806,20028,26774])]
private def n3_2 : LNR := [(666450,[18963,15467,19965,20454,20698,20076,24835,20649,20018,18146,24221,19651,18920,23603,17581,23939,20232,16262,22454,24835,21498,20668,21968,19219,22780,26085,20651,16352,20753,26519,21910,17078]),(710739,[19489,7267,26460,19771,23173,7697,19040,13511,19221,24813,22305,23271,21517,29609,30644,24350,24356,30791,22457,21686,23917,23370,37237,22824,20979,14452,27319,25366,16127,19143,22653,25924]),(685578,[17071,19887,14344,16957,14979,34444,24888,27065,20562,21498,10411,27731,16396,24877,20549,24571,22220,29110,18502,30533,18010,26010,13111,19201,24872,10071,35749,23076,18217,25921,13886,20859]),(640607,[16994,12968,13589,19410,26167,13509,25523,17605,28920,16124,12058,20582,24269,11834,30011,20337,8142,20805,25880,17692,17760,31009,15019,31021,17798,19630,13455,21653,25099,23054,18244,24446]),(620006,[20271,27436,17150,12334,9821,16125,12546,27215,15606,18667,23868,12739,23420,17216,25461,10948,25368,28538,25028,19967,12069,23308,24506,16401,15345,25119,21913,21088,22205,22370,18457,7501]),(693414,[21688,29820,25867,23176,22470,12393,18140,23169,23502,22465,9050,27952,24110,20178,22761,21126,29282,19214,14413,36293,34888,22492,14621,19744,21705,24334,10198,16086,27237,14586,24974,15480]),(686013,[36237,16977,27055,21634,24477,29977,23899,25616,26645,25743,14928,11695,18098,17910,20088,9402,15635,10504,17761,24378,24947,19376,27666,18956,13292,18336,23537,35542,16978,26654,25273,16797]),(646001,[30088,25167,21716,16541,34503,15156,10583,11672,14593,26039,26703,13756,22611,12925,14258,25727,24053,19241,21902,26345,17332,18893,7177,19202,19660,17960,24149,18080,18369,25902,16009,29689]),(738953,[19112,32092,26787,18049,34915,27107,22191,28763,20316,7668,26471,22328,28611,28794,21159,28907,19665,26360,11072,15109,12929,16365,26874,25629,21380,23367,17308,26517,31712,27054,21322,23020]),(652460,[28278,25572,15766,20494,32196,13498,15510,10508,19515,28331,25502,11992,21379,16582,14661,29000,27447,25238,17192,17412,17560,19923,6861,15152,18886,19525,25379,17377,15041,27159,25241,28283]),(709793,[29822,22808,28630,14968,24381,26568,37747,18597,19050,27955,23983,15113,16727,14218,25446,12729,11672,15749,18492,20352,34234,19065,20490,15063,20876,24663,25177,37995,24931,18633,24759,18900]),(643331,[11617,25935,13322,13528,13226,32950,28946,20443,20524,20202,15862,22693,14776,19473,21554,21511,23328,25122,10860,28748,25079,17185,18943,23486,25035,7945,27774,19440,15198,26280,7450,24896])]
private def n3_3 : LNR := [(654737,[22212,17154,19154,20382,18994,17487,24058,26336,19662,20503,20702,18923,20246,21733,19769,25698,15722,19206,17530,23476,20605,22084,21549,17242,20235,24851,24048,14642,22030,19726,20601,18177]),(668496,[12004,21635,13108,11900,23243,28459,17747,26254,29314,22922,27532,25485,26299,19615,24182,21679,18174,13835,28255,20745,17156,10157,19171,24373,17310,25498,21846,20020,12823,8435,31940,27380]),(718699,[29048,26802,25305,25997,14341,26857,18157,27324,15940,19483,18427,19197,24735,16626,16951,22502,20440,24433,28869,6401,37636,25336,23174,30290,23550,23605,24232,13458,22802,17616,19017,30148]),(708974,[28684,19020,28890,22750,13413,29506,22129,29683,18072,17934,20329,15226,22068,16035,8934,25752,26680,20283,32564,11903,30883,24751,24617,32326,22916,16695,18367,14800,25741,18028,22105,27890]),(683959,[11331,22401,11801,16293,24919,31460,11437,25774,28487,34603,26309,20422,27778,26242,17256,22271,21344,13999,29588,26346,19511,12170,24437,21658,17936,28292,18322,17752,9268,17171,23320,24061]),(637476,[16121,28319,17081,13415,8207,17279,8242,22410,24536,14073,33855,17053,17438,9872,25648,11863,23523,26421,22308,21935,17280,22842,28064,8891,20322,21329,20302,22577,28503,27448,21818,18501]),(693215,[13524,29273,25031,25256,21736,18367,17545,15321,25293,14958,10460,19291,12758,26394,15285,24973,26995,26013,16417,32311,32583,22090,17248,19800,19477,28982,17465,26749,25235,15710,32532,18143]),(733967,[19581,11212,33071,16981,16423,7081,19656,18065,18126,29366,27579,29234,22763,36513,31360,28181,22840,24723,22721,20993,22448,24645,26903,25259,24719,16227,22626,28272,15494,23319,24672,22914]),(642103,[13712,22594,34508,32977,21474,25832,26121,14431,24603,21973,20851,23716,21803,16801,25227,20349,23464,13603,26926,12520,12423,22389,18825,11682,12341,15703,26392,16968,21681,11359,16584,12271]),(637748,[23286,11239,14231,38662,19997,14686,20851,26498,16684,24446,22990,27727,16947,27815,9305,5818,21105,22711,19327,20164,13823,7959,14570,23259,30358,20019,15583,26980,26915,15280,15160,23353]),(663600,[12651,26360,30058,29963,21750,24805,25869,8365,25504,26230,19845,21024,22961,24941,20453,23755,23770,10027,25355,8051,14178,26663,21622,17630,23821,21091,27828,18042,25230,13294,14487,7977])]
private def n3_4 : LNR := [(661676,[22413,18869,22014,23295,20285,20763,23839,20773,17415,16436,21186,15432,21832,23348,19392,23383,17125,21962,18991,21758,20246,21965,21553,17103,23050,27680,24240,16808,16047,19045,22675,20753]),(702749,[13216,26770,16645,15563,23302,28241,16284,27043,30082,35085,24280,27640,27843,21630,18365,24328,11491,20903,27165,23736,17474,11730,23419,26738,21236,29433,19664,20607,9339,15478,25662,22357]),(723988,[27665,23264,21889,24342,16703,26882,15466,29182,18253,22531,22374,17178,21742,15737,11100,22151,26378,21537,27076,11995,34834,28963,28742,31124,19910,20337,22741,12401,25430,22297,20012,33752]),(713953,[28610,19443,20488,24845,16381,24030,19481,26413,17036,18944,14110,21720,20950,12806,10705,29470,26567,19838,36041,14415,31182,20481,30468,24323,17689,19208,27539,15479,31401,21666,23886,28338]),(673071,[19947,16323,13570,25046,21884,21168,22140,10817,31033,18686,11180,18278,21582,21313,30504,20130,11664,22954,27866,13158,17125,32957,14885,20065,25495,23216,9980,25413,27032,22874,23231,31555]),(664230,[21967,30198,18425,15508,4808,15123,18394,23066,27366,19167,32168,13163,21337,18637,18009,11310,20476,34009,24378,24169,13726,22944,24983,17679,15735,24707,18129,23237,28035,28419,19806,15152]),(671131,[15596,31641,26615,22419,19238,16086,16946,20668,25287,20168,9486,22856,16164,24450,17448,23602,31481,17141,14234,33300,33580,25015,16901,15114,15848,23971,9140,20287,21286,15777,31888,17498]),(690418,[19981,26169,24575,19149,27301,28183,30340,22171,14311,13244,23546,27993,22768,27742,18185,23721,29186,24491,11689,10074,14509,15454,27433,20571,19679,22941,5026,24938,23092,27173,18614,26169]),(633593,[11701,27146,29889,29791,16647,21236,20986,9198,27352,25759,23912,22724,21640,24120,21190,27135,24844,8281,22447,8430,11636,22713,20873,17513,20882,16138,27668,14044,27153,12173,14060,4312]),(629334,[22513,14431,13916,34135,21292,12021,20741,24843,17508,23809,20445,24613,18483,25856,7286,8596,17167,18985,15960,22180,16012,10401,19040,27669,32393,15372,19066,27854,23385,16424,19515,17423])]
private def n3_5 : LNR := [(659763,[23315,15235,21699,24489,19662,22226,22494,20398,18612,17958,22402,21139,22479,19785,18798,23912,17208,18352,20013,23664,21445,19216,22372,16008,17725,27102,20740,17682,18695,26105,19265,19568]),(701057,[16471,22557,12430,13455,26157,30141,11960,22380,28474,26868,24098,25415,27683,23303,19842,24671,14832,18003,33072,27725,18431,8883,26347,25287,19664,25732,24732,19592,17460,12350,30462,22580]),(684273,[24198,22766,18257,25345,11079,19619,22951,27502,6315,20240,15473,20806,22878,19322,14003,17795,23526,19866,31836,9127,30973,24707,23560,29384,14550,19579,29274,14474,24081,18741,29907,32139]),(704895,[19529,19064,19987,19466,12181,35584,27089,23567,25807,21768,12197,25689,19351,26955,22272,23247,26450,31189,13533,30291,16836,20611,14329,21666,23256,12097,36020,16238,20722,26000,18092,23812]),(664940,[19886,13589,10422,23508,19649,18188,22954,13441,29834,21321,10001,16467,26548,14225,30637,24025,14240,19412,17603,17381,18090,30620,16908,29119,20566,22922,13034,26329,28343,23845,24162,27671]),(640074,[21263,27350,12241,10331,8286,14861,17037,23516,21988,21930,28994,15584,21242,13804,21231,14112,21865,35706,23446,17883,19962,21384,23216,11564,19427,26016,20591,23907,28353,23970,17720,11294]),(667905,[33326,23917,22443,15541,28515,12760,19259,15811,20366,25793,26601,20039,14856,14175,12666,28471,32222,17873,20808,22253,11807,26713,6857,17846,21792,21685,25965,23464,14900,21014,19084,29083]),(648293,[24642,32667,14988,14563,26546,26443,26275,26826,15178,12800,18980,24111,19295,25351,18860,31694,19788,19678,8437,13913,14167,16233,33320,17296,20472,10729,7106,23941,22738,20961,17165,23130]),(697586,[32144,17955,26669,19511,26973,30153,27005,25200,23542,26667,27687,18130,11460,18835,31261,6541,21834,12813,18989,22013,27312,22453,21016,25289,19204,15612,15507,25117,14761,24776,26844,14313])]
private def n3_6 : LNR := [(663918,[18052,15440,21820,20417,21043,21040,20584,20512,15794,17603,23690,19165,19989,22668,19874,23225,17032,17809,18983,23587,23555,22579,21927,18832,25524,24783,22757,17259,19945,26138,23907,18385]),(675324,[21410,25470,9592,9667,25998,30730,15664,21474,26732,25653,24883,26534,26274,27491,22152,21905,14961,17615,30695,19273,22729,12308,22076,18892,26699,25727,20147,16757,10586,8153,25707,21370]),(733116,[23921,9224,23875,21514,18983,7995,20043,24379,21437,32027,28735,23172,24359,31042,31831,31374,25397,28639,17420,24184,22833,26153,31862,19720,21403,13639,22393,27522,19950,14626,17877,25587]),(683219,[11643,21540,13202,19420,12958,32434,27294,23478,21289,21432,16815,23435,15528,23894,27798,23099,23926,27414,19105,31977,25450,16892,15531,17564,16509,9733,30457,20548,21788,30177,10354,30535]),(646991,[21053,17875,10573,23236,19528,17034,17836,15070,29375,19183,8980,14942,19851,17104,37421,25580,9967,15758,19064,16704,16535,27282,14547,29607,19891,25728,14781,20833,29514,23763,20422,27954]),(686316,[32139,18117,24301,17528,23878,27075,30500,20946,22600,31133,18297,16484,19128,16003,22408,13160,17642,11005,18997,18900,28727,14016,25262,22571,14331,19095,22453,35168,17366,29661,23665,13760]),(660044,[30063,28149,22112,19037,32358,10246,22717,10256,22849,16128,27809,8198,16542,18152,14055,24588,26567,20903,26407,26884,14790,16359,9945,25714,22973,21456,27212,18823,11121,22639,16159,28833]),(667559,[27978,22248,21867,21372,31211,14277,18272,14342,20645,17994,28203,15776,18905,9574,16676,29265,32621,21683,23066,22272,14405,20555,5117,19278,21344,21003,27770,25869,11413,23419,22998,26141])]
private def n3_7 : LNR := [(644279,[17054,19679,25371,20137,21175,19693,21310,22461,19165,15902,18641,16099,17651,19868,19267,22756,15515,19751,18133,21064,21747,17934,24399,23712,24633,24176,21221,17789,16921,21938,21074,18043]),(695878,[15846,26780,23503,19109,23631,20526,23713,15123,17846,18472,16155,19861,21601,21135,24446,23204,28509,23034,20810,33678,41990,18690,13010,18210,17213,27268,13682,26529,29130,10687,27355,15132]),(716395,[24867,13231,33061,16861,13435,10143,12259,13231,18686,26439,26351,28517,18863,31173,35099,28608,19194,26825,20391,22516,24902,23814,31438,20485,24952,17440,26295,25252,19885,14070,18537,29575]),(677485,[11082,19770,18157,19152,16323,31177,31310,24258,24408,15613,21788,22157,16801,25376,21518,18803,18316,30303,22351,31363,23662,22904,10833,21654,21495,4525,27233,17482,18376,27327,12261,29707]),(652293,[23214,15009,16548,39607,20168,16485,17624,28482,17509,21698,22856,23442,14186,27006,17586,7642,20346,21283,20411,21721,15502,7617,12342,22306,28652,23761,19853,25830,27906,15663,15817,24221]),(704569,[31879,17520,32935,21699,26518,24938,30494,26790,31861,30016,17916,19169,17159,12987,22015,5319,19759,15323,18278,20250,23246,23871,29670,10377,13885,19222,24943,33826,11187,26014,26186,19317]),(729893,[21356,32367,25634,21466,32434,27487,26974,24291,12115,15805,23077,29153,27187,29161,22141,22775,18071,27522,16534,15469,7908,21989,27009,15369,21015,22665,10947,20909,25414,31785,24677,29187])]
private def n3_8 : LNR := [(660051,[18713,17958,23844,24687,20300,20431,23559,23353,17726,21200,21023,21944,20070,19692,19862,21602,18664,25438,20055,16754,22722,20370,19416,15351,21512,26411,19922,18844,14090,23944,21971,18623]),(709601,[20214,21585,16372,19204,23202,29990,15657,24744,33027,30662,24183,32688,22526,20949,20241,19544,22425,21337,27628,26647,11428,12470,23740,28166,18737,34685,18105,20135,13466,9473,25676,20695]),(733066,[30096,26128,19656,25953,13895,20538,25078,28833,15057,24366,22075,23530,16407,17731,13167,24721,24882,17335,31053,14017,32695,31459,29900,32789,17602,23380,22687,12362,25833,20705,20460,28676]),(625613,[16757,25884,21697,11466,2548,16388,17088,21245,22370,20330,33928,12815,21551,16932,15807,12521,25758,27599,23124,20924,12356,24476,20864,24678,19599,18383,14756,20208,24759,27436,22640,8726]),(662060,[12341,28454,22913,18016,20374,7112,19165,22468,20316,25284,3313,21394,20958,24195,13312,23831,27914,15470,16948,36314,33091,26944,15534,17726,23509,24152,14380,19691,25269,18597,26313,16762]),(602801,[12567,24035,34696,23078,26776,19305,19376,16317,27126,21317,19587,20072,17120,18855,18756,21712,12821,11213,18588,14893,13638,26261,21576,20912,15370,14967,26830,11084,24107,10062,9576,10208])]
private def n3_9 : LNR := [(665985,[22710,16409,19955,27360,20402,19505,25659,21764,17741,20048,24133,22484,21579,20492,18871,26300,17318,19995,18742,24144,19394,22229,21661,17654,16711,23204,21703,20364,18391,21774,21058,16231]),(663677,[16468,25222,12211,13385,19832,26801,22727,20623,28778,28835,28306,27930,26227,14747,21976,20711,20243,16466,19353,23456,19998,8449,25639,27149,17306,27538,18214,18591,7945,8113,24946,25492]),(620261,[23404,11834,12227,19017,18259,18852,21287,18626,30176,18050,6373,19104,27178,13750,25980,24506,11525,18325,21609,13689,14263,29470,16478,25704,25225,19030,8592,24004,22160,21275,17458,22831]),(610215,[21881,30546,11729,15467,5553,16893,8950,25463,19296,20572,28474,15908,23638,22021,23214,9186,21264,27301,19593,16859,19892,27217,20717,20751,16784,19662,15899,18628,14339,28540,19370,4608]),(711198,[19118,26156,22186,15642,36171,22072,20914,32266,16494,7961,24562,27230,32789,29710,17956,22915,24613,18652,10687,12119,17698,23252,27167,23756,19494,19292,16598,28046,23807,27116,18629,26130])]
private def n3_10 : LNR := [(642307,[22310,16645,22351,24593,18651,22498,17977,21757,17184,17836,20996,23027,19197,18479,17868,26280,13922,20620,19281,20669,23796,17232,19470,18848,19868,22365,20704,22780,18023,21150,18830,17100]),(680542,[20688,18230,13636,16641,20770,35161,20773,20402,24916,20567,14373,30912,16567,27724,17834,16775,24335,30543,13895,28306,24226,26484,18470,22538,17935,9205,33853,14077,21517,26881,11485,20823]),(642494,[27281,12338,10983,22110,25002,20316,19677,14532,31034,14659,8085,16276,21081,12889,35097,21972,15996,19001,25243,17795,19373,25916,17028,34472,24651,17524,9183,17437,24644,22858,21466,16575]),(671702,[30948,24006,24054,19091,32509,16198,16205,6963,14308,24846,25377,16733,26766,11642,17469,23146,27995,24308,24251,26545,15440,18648,9608,18852,21721,21553,27569,18378,14725,27167,15573,29108])]
private def n3_11 : LNR := [(660035,[21888,18336,19234,22831,22657,20090,24865,20058,15206,18063,25095,22347,19006,18963,21082,22513,14622,20742,18185,25409,21288,24214,22610,19954,22385,23622,20358,16656,17930,20342,22823,16661]),(693963,[7627,22672,16167,13055,25345,30685,9785,31153,28535,26391,26717,21876,30800,24715,19606,20863,21871,12258,27696,26115,21134,16441,24118,23463,16946,33288,20004,22265,11890,12752,20623,27107]),(633634,[19109,28656,13252,11351,13234,12583,13745,19112,25855,11988,30614,14418,19210,17003,25968,13373,22715,29670,28699,21019,17235,20165,27165,16830,15555,19392,20186,23399,28570,24966,20959,7638])]
private def n3_12 : LNR := [(683103,[20625,19507,19832,23035,27668,24071,16769,18495,15359,20077,22169,26851,22823,20080,21453,21678,20854,22134,23859,22641,23556,21500,19414,17869,18962,17920,23569,20783,22013,25948,22832,18757]),(641219,[15917,14957,15143,22277,12814,19387,23150,16022,25406,14442,12749,24989,28217,9633,33756,23021,13011,15951,19791,17766,13180,22673,9955,28736,17435,18315,17225,22613,28427,19905,33072,31284])]
private def n3_13 : LNR := [(641516,[21668,14006,19364,21510,19919,22935,17909,18637,15883,17365,21000,22183,18291,19246,21919,23254,21636,20537,16289,19369,23579,19716,23675,16113,21950,26205,19999,17032,19998,20095,21528,18706])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 32 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20995 14105280800 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20995 14105280800 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20995 14105280800 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,3,4,5,6,7,8,9,10,11,13,15,16,20]
private def cSh4 : LNN := [[11,1,0,2,3,4,5,6,7,8,10,7,11,2],[1,11,0,4,5,6,2,3,9,10,7,10,9,5],[0,0,11,3,4,5,6,2,8,9,11,11,10,6],[2,4,3,11,0,1,1,0,2,3,5,7,8,7],[3,5,4,0,11,0,1,1,6,2,4,11,7,8],[4,6,5,1,0,11,0,1,5,6,3,10,11,9],[5,2,6,1,1,0,11,0,4,5,2,9,10,10],[6,3,2,0,1,1,0,11,3,4,6,8,9,11],[7,9,8,2,6,5,4,3,11,0,1,2,3,7],[8,10,9,3,2,6,5,4,0,11,1,6,2,11],[10,7,11,5,4,3,2,6,1,1,11,4,5,9],[7,10,11,7,11,10,9,8,2,6,4,11,0,2],[11,9,10,8,7,11,10,9,3,2,5,0,11,6],[2,5,6,7,8,9,10,11,7,11,9,2,6,11]]
private def cU4 : LU1 := [[(1,8,10,20000),(1,9,10,20000),(1,8,10,20000),(1,9,10,20000),(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000),(1,8,10,20000),(1,8,10,20000),(4,8,12,20000),(1,10,11,20000),(4,11,12,20000),(4,11,12,20000),(1,10,11,20000),(4,8,12,20000),(1,9,10,20000),(1,9,10,20000),(5,10,11,20000),(1,10,11,20000),(1,10,11,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(7,8,12,20000),(7,8,12,20000),(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(8,10,13,20000),(8,10,13,20000),(3,10,11,20000),(7,8,12,20000),(8,10,13,20000),(8,10,13,20000),(7,8,12,20000)],[(3,8,12,20000),(3,8,12,20000),(4,10,11,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000)],[(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(125427,[3405,4379,3960,3828,3241,4342,4332,4485,4278,3853,4256,3779,3821,4386,4680,3996,4022,4690,4174,3714,4205,3739,3295,3986,3396,4300,3205,3415,2716,3244,3724,4581]),(138235,[3881,5148,2449,2478,3793,5364,4703,6012,6297,4856,4092,3969,4389,4326,3918,3257,5852,5627,3294,3314,4879,2811,5177,3594,5417,4422,3311,5425,5670,4991,3779,1740]),(126895,[4039,4174,6172,3089,4322,4100,4838,4148,3957,3934,3709,4457,3593,6244,2111,3060,4372,1911,4926,2992,3126,5209,4249,4546,5556,3596,3238,2976,5665,2899,1515,4172]),(129854,[3879,3383,1842,3967,4819,5153,2908,5306,2441,3774,5017,5494,5185,4355,2473,5671,3396,2403,2866,5674,6265,3252,2641,4985,3508,4277,4046,2957,4568,5541,2975,4833]),(136747,[4097,1384,3782,4589,4264,3417,3093,3420,4785,5572,5423,2600,1816,5722,4485,4274,4272,6282,5133,5677,5268,4754,4575,3747,4936,3398,7155,2691,4085,4039,3381,4631]),(130580,[4856,3452,4701,3833,3231,2752,3201,5662,4840,4555,4132,4117,5602,5102,6561,3344,3291,2930,1476,2438,2937,5736,3116,4572,4533,3282,5643,4680,3346,5406,4259,2994]),(125706,[5418,3208,4759,4615,3232,2738,2658,4872,3474,4779,4714,4001,5130,3395,2964,3609,4428,3705,3625,4349,3347,4765,6245,1604,1116,5550,2313,3792,4741,4133,4809,3618]),(147178,[4308,6492,4877,5417,5141,4027,3959,2707,2336,4690,5284,5548,5779,5260,5986,4929,4171,4921,3780,2688,4915,3387,5836,3325,5908,4658,3617,3940,4403,3725,5084,6080]),(122481,[4875,4806,3900,4698,3917,3394,4989,1776,5907,3216,3812,3658,2966,2026,4962,3729,3179,2993,1827,5846,3605,1977,4276,4671,4135,3346,4125,2232,5630,2936,5092,3980]),(139187,[6175,4193,4789,2674,5148,5972,4626,3079,4561,3883,2972,3508,5531,3155,4447,2483,2918,4007,5548,4815,6311,4987,4223,5100,2744,5212,5416,5448,3462,2763,4755,4282]),(126694,[3287,4446,2680,5202,4666,2209,5152,4339,4641,357,4699,2758,4920,3026,1675,4611,4483,4148,5515,2278,3532,4537,4713,3796,4396,2660,5668,5142,3015,4563,4578,5002]),(127489,[3661,4846,4453,3984,3313,3663,4049,2898,5769,3941,3252,4890,3214,1768,4170,4882,4933,3331,2295,5240,2926,2285,3587,4671,3992,5129,6265,2032,5869,2212,5572,4397]),(135611,[3406,3171,2016,6535,3205,5985,4875,3203,4100,6820,3347,4772,3277,3363,4867,4496,4173,3854,5667,3310,1695,4650,3727,5286,3822,3781,3345,5912,5140,4598,4135,5078]),(131548,[3884,4574,2893,4633,4388,5391,3548,4709,3053,3463,4669,3877,3798,6026,2547,5859,2797,1544,3169,5537,6363,3018,2106,4198,3191,4212,3893,4676,4698,5705,4821,4308])]
private def n4_1 : LNR := [(128163,[3630,4432,4871,4636,4194,4479,4101,4444,4159,4230,3476,3245,3561,4289,3924,4674,4640,4733,3645,3514,4132,4157,3912,4505,3924,4083,3429,3678,2622,3251,3594,3999]),(123956,[3129,3426,5444,3368,5221,4185,3880,4012,3826,2353,3951,4455,4100,4695,3432,1910,3827,2145,4912,4280,2831,5876,4394,4331,5436,3762,3768,3597,5878,2407,863,4262]),(132538,[4180,3991,4116,3743,4109,2673,3762,5426,4685,4681,3854,4606,4912,5031,7431,2994,4264,2840,1197,3040,3018,6016,3423,4885,3776,3051,5200,3752,3112,6253,5012,3505]),(124023,[5478,2941,4869,4408,2273,2777,2642,4124,4473,4456,6249,5308,4552,3057,2841,4496,4840,3209,3888,5522,4006,4814,4083,1695,2342,4600,1528,4264,3375,3399,4700,2814]),(145859,[4762,6430,4825,4406,5378,4916,3499,1861,2136,3301,5503,5240,3105,4147,6136,6195,4692,5239,3080,3417,4585,5113,6045,3350,4983,4532,4489,5735,4863,4663,4161,5072]),(128530,[4457,3437,3047,5098,5238,5153,3055,4973,2142,3637,4305,3455,4185,5677,2200,3888,3440,2779,2462,4599,6925,3364,1667,4218,3646,4376,4078,4394,4689,5832,3771,4343]),(140735,[4199,1722,4491,3670,3838,4094,2860,3615,6088,5997,5500,2786,3265,5729,3858,4890,3447,6572,5698,5008,4687,5410,4161,3151,4831,4314,6246,2326,4763,4363,3778,5378]),(127235,[2382,4283,4007,3170,4343,2401,5051,3040,2455,3886,1703,4099,5762,3930,4437,4856,3525,4937,6007,5048,3953,4477,2379,3640,5329,5525,3403,3185,4360,4654,5446,1562]),(130561,[3692,3420,2394,4747,4075,1887,5423,4703,5393,906,4131,4213,4099,3295,2332,4786,5095,4014,5513,2904,4061,3970,4768,4502,3795,3766,5655,5565,2814,4742,4489,5412]),(130492,[5321,4808,4150,4712,3783,3996,4828,2656,5549,3524,3762,4465,4078,3115,3741,4607,2786,4067,1391,5001,4364,2574,3640,6372,3215,4522,6362,2906,6239,928,5543,3487]),(129165,[3062,3841,3171,4832,3398,2810,5624,4735,4565,1865,4540,2974,4813,3052,1220,4529,4034,4550,4634,2087,2928,4899,5414,3789,2785,4021,5275,5269,4077,5159,5332,5881]),(126232,[4044,3715,5260,2990,4372,2425,5487,3510,1149,4640,2681,3756,4840,3564,3922,5326,3658,5289,6186,5228,2837,2869,2820,3903,4852,3794,4177,3734,4055,5865,4306,978]),(123710,[4827,3918,4353,4789,3415,2627,2217,3937,4202,5344,4947,6683,3427,3910,2377,3611,4221,3433,4333,3815,4200,4755,5714,1444,2106,4433,2087,3842,3563,3413,5271,2496])]
private def n4_2 : LNR := [(122872,[3771,4100,3365,3625,3566,4149,3919,4121,3992,4117,4352,2833,3563,4092,4313,4427,3690,4584,3375,3310,3804,4475,3499,3981,3897,4520,3318,4132,3149,3066,3671,4096]),(142814,[4095,2083,4189,4772,4373,3586,4258,3983,5405,6028,5500,1933,3876,5975,4355,5273,4120,5460,5415,5811,5101,4049,5069,3381,5010,4623,6394,2187,4255,4321,3526,4408]),(139529,[4015,3705,4757,3850,3688,3105,4816,4931,4872,4746,4511,5470,4520,5160,6899,4006,4242,2170,1359,3957,4054,6171,4393,6236,4496,3792,5103,3803,1977,5924,5293,3508]),(130998,[5234,2378,5169,6153,3889,2764,2876,4589,4145,4709,3803,4400,3923,3563,3023,2987,5459,4486,3378,5405,4523,5731,5566,2199,1367,5435,2479,5483,4264,3952,4622,3044]),(146541,[6048,5977,5151,5642,3933,3957,3827,2642,2589,2722,5973,5051,4997,4131,5961,4782,3847,5897,4545,2704,5350,4557,4402,3720,6082,5077,3545,4756,4798,4197,4211,5470]),(131162,[3839,5071,2932,4694,5048,5712,2584,5673,2753,3868,4850,4353,4434,5942,2009,5059,2215,1987,3368,4850,5450,2887,2463,3884,2970,5120,4303,4050,4534,5750,4313,4197]),(135098,[6211,3477,4655,674,4207,5705,4356,3883,3801,4793,1989,3654,5215,3544,4765,3119,3681,3496,5395,4509,5254,4049,4714,4332,2560,4559,4579,4706,3497,3478,5544,6697]),(124881,[2323,5567,4614,2941,4155,1891,5499,2790,2462,4361,2081,4079,4076,3286,4073,3910,2964,5790,5617,5099,4103,4599,2303,3704,4013,3900,3401,3023,4674,6027,4852,2704]),(133482,[2912,2648,3611,6538,3654,4740,3296,3126,3946,6084,4278,5102,2607,3140,4421,3908,3720,3583,6157,3653,2294,3170,4003,7275,4882,3466,3040,6888,3681,4471,4893,4295]),(127470,[3902,3804,3644,6276,3663,4186,3863,3199,3863,6621,4711,3504,4748,2987,5252,2959,4714,2321,6562,2263,3181,1869,3051,5547,3616,2819,3387,4972,3914,4718,4040,3314]),(127728,[2074,4955,3552,4442,3664,3317,4434,4641,4599,1933,4262,4223,4262,1784,1925,4822,6210,3300,4649,3269,3174,4059,4253,2148,4790,3811,7065,4639,2499,4489,4610,5874]),(146164,[5024,6631,4641,5127,5068,4416,2981,2193,2977,2858,5006,4515,4737,5475,6536,5170,5898,4988,4299,2818,4431,4077,4557,3427,5178,5345,3268,4689,5301,4128,4777,5628])]
private def n4_3 : LNR := [(125065,[3295,3371,4169,3475,4289,4600,3988,4018,4098,3538,4648,3697,3351,3275,4656,4261,3606,4696,3386,4533,3854,4204,3994,3907,4292,4182,3341,4366,2881,3351,3710,4033]),(130926,[4220,5421,5700,3660,3891,4581,4742,3755,2627,3622,4556,4589,3413,5474,2557,1753,3988,3253,5128,5444,3183,6353,4573,5620,4167,2965,5077,4584,4999,1682,1786,3563]),(141777,[3373,5024,3867,2439,3921,5747,4382,6834,5882,5193,5112,6093,4006,3918,3517,2841,4831,5981,4839,3233,4894,2835,4223,3433,5297,3437,3735,5276,5791,3969,4770,3084]),(138821,[3791,4793,2324,2833,3115,6145,4144,6688,5117,4304,4063,4647,4060,4242,3745,2744,5164,4858,3637,3606,4590,3353,6239,3605,6482,5055,3858,4521,5555,4151,5471,1921]),(127634,[3775,5044,5702,2966,4834,2926,4570,5063,3111,3405,4394,3452,3121,5366,3145,2857,5322,1643,4974,5211,3461,4973,4755,4960,5435,2828,3236,2870,5371,2507,1712,4645]),(128054,[3648,5062,3470,4603,3630,5749,2487,5470,2099,3530,4536,4141,3608,3876,2116,5251,3614,2277,2925,5260,5350,3169,1733,3414,3921,4466,5785,4260,3958,6049,3542,5055]),(143460,[4802,3042,4053,5279,4475,4362,5161,3617,6269,6098,5462,2063,3854,5885,4255,4954,3590,5562,5047,5468,4518,5036,4182,2208,4709,3821,5427,2772,4060,5213,3249,4967]),(125750,[4573,2927,5180,3964,1967,3530,3385,4411,3118,4427,5325,4194,4109,4028,2405,4718,4354,4202,3654,3256,2882,5751,5841,2674,0,5123,2482,4398,5608,4226,5202,3836]),(128491,[5329,4612,4752,5223,3709,3675,4528,2646,6295,3942,3655,3841,3466,3440,3692,4891,2628,3985,1695,4423,4183,2459,3389,5797,3841,3749,5041,2982,6081,1660,5872,3010]),(132802,[6520,4389,4287,1321,4690,5089,4014,3701,4440,5288,1223,3536,5368,3337,4590,4187,3015,2802,5382,3643,5923,3688,5562,3991,3383,3620,4188,4893,2298,3449,4770,6215]),(122251,[5004,4511,3709,4984,3205,3413,4988,3138,5640,3430,3010,4091,4081,2786,4353,4216,3671,3415,2077,4696,2877,1297,4042,4589,3865,4266,4686,1338,5922,1875,4591,4485])]
private def n4_4 : LNR := [(130507,[3102,4582,4317,4206,5321,3923,4367,4395,4447,4722,3876,3451,4023,3859,4150,4272,3586,4851,3753,3709,4105,4368,5125,3781,3495,3716,3368,4501,3386,3374,4190,4186]),(130376,[3819,5032,4863,3844,5025,4246,3706,5339,2806,2882,4123,2980,4703,5783,2580,2746,4746,2237,5959,4761,2473,6015,4575,5378,6215,3089,3251,2316,5599,1865,2955,4465]),(136959,[3003,5045,3462,1489,2434,4624,5243,6945,5038,4881,5052,5626,3884,3899,3993,3006,6064,5426,3769,3888,5510,2217,4260,3853,5396,3872,3141,4770,5508,4409,4118,3134]),(139495,[3562,5164,3320,2908,2028,5894,6129,6070,5885,3708,4621,4324,3843,3915,4294,2408,4209,5414,3286,5454,4578,2562,5258,3652,6225,5064,2964,5281,4844,5497,3861,3273]),(143338,[5143,6104,4146,6080,3996,4485,3327,1539,3004,2957,5150,6367,5735,4608,5472,4604,4380,6751,3522,3212,4076,4519,5113,3641,4875,4592,4267,5062,4707,4475,2238,5191]),(123290,[3896,4191,3177,4367,6013,5864,2514,4795,2231,3399,3807,3697,3518,5938,2275,4221,2380,2578,2198,4655,4455,2289,2516,2783,3566,4498,4300,5074,3686,6141,3774,4494]),(141696,[4976,4523,6065,4334,4697,3131,4291,6324,4887,4913,5244,4739,5183,4178,5878,3526,5322,2725,2901,2967,3154,4617,3873,6306,3665,2699,4517,2595,2989,6859,5260,4358]),(135092,[3763,2485,3045,6335,3708,5078,4123,3510,4279,6779,2731,4811,2721,2978,5716,4259,3855,2481,6493,3085,3527,3466,3389,5483,4235,3560,3628,7080,5442,4417,3763,4867]),(118723,[4727,4364,2986,4181,4297,3421,4089,1792,5925,3473,3156,3947,3602,2796,4220,4654,2886,2867,1089,4708,3108,1453,3958,4416,4300,3979,4605,2057,6594,1688,5588,3797]),(132743,[6576,3176,4678,1013,3845,6065,3117,3496,4742,3607,1601,3602,5356,3028,4967,4432,2956,3637,5774,3978,6079,4069,5416,4655,3201,4276,5233,4174,3028,3792,3475,5699])]
private def n4_5 : LNR := [(129921,[3722,3530,3611,4026,3444,4528,4707,4066,4623,3370,4303,4162,3874,4500,4944,4734,4325,4332,3966,4843,4307,4239,3943,4279,4357,3852,3040,4246,2739,3192,4069,4048]),(124614,[4723,4053,5687,3019,5581,3400,5024,4256,3880,3262,4275,4003,2084,4758,2606,3018,3672,1689,3560,4539,2144,5587,4499,4384,6207,3070,2910,3851,5435,3064,1842,4532]),(140911,[4364,5353,3170,2493,3808,5156,5170,5597,6256,5702,4232,5423,4341,4095,2368,2446,5301,6482,3191,3371,5147,2979,5046,4277,5671,4968,3884,5962,4592,4545,3173,2348]),(127243,[4647,2652,5742,5182,3672,2852,2031,4797,3970,4558,4234,5635,4314,3329,2767,3892,5897,4071,4218,4394,5033,4559,5635,2560,1531,4499,2103,3318,3966,3747,4219,3219]),(143986,[5143,6448,4967,4908,3516,3992,3064,2985,1945,2954,4490,4567,4880,4892,5659,4997,4677,6622,3456,3478,3682,4127,5367,4453,4873,5659,3448,5041,4984,4307,3822,6583]),(140205,[3192,2830,5044,4083,3316,4277,3472,3576,5920,6030,5676,3503,3349,4670,4029,4981,5072,3950,5375,5766,3934,3803,4215,1956,5724,5092,7841,1874,3755,4118,3998,5784]),(124949,[3242,5001,3270,5317,4436,1912,5611,4292,4982,795,4313,2800,3650,2828,2809,3717,4115,3842,5017,2317,4758,4099,4571,2804,3511,2367,5408,4974,3301,5127,4813,4950]),(131145,[3064,3924,3069,6391,3370,5074,3519,2329,3894,6472,4724,4035,2595,3034,4626,3329,3917,2955,6598,2724,2455,3590,4315,7047,3744,4629,3492,5334,3629,4947,4498,3822]),(124763,[2009,3354,4620,2312,4853,1592,5469,2673,2174,4359,2911,4770,5119,3450,4669,4577,2744,5015,5463,4664,4301,3723,2975,3632,4593,5866,3672,3794,4610,4792,3904,2104])]
private def n4_6 : LNR := [(129834,[3967,3853,4241,4370,4247,4788,4915,4943,3862,3996,3992,3633,3415,4356,4433,4143,3861,4963,3933,3642,3791,4405,3463,4255,3443,4685,3790,4153,3061,2701,4316,4218]),(126472,[4625,4808,4829,3498,4394,3522,4008,4592,3788,3903,3811,3910,3224,5563,3524,3264,3566,1690,5277,4259,2803,6113,4322,3740,5610,2929,3497,4782,5673,1992,1157,3799]),(139735,[3652,5052,3993,3674,4527,2631,3176,5641,5600,4647,4743,3942,4798,4584,6465,3736,4407,3618,2259,4513,3104,6695,3689,6576,3081,3208,4506,4065,3824,6096,5518,3715]),(129608,[4715,2874,5718,5646,3158,2703,2831,4418,3896,4274,4996,5022,4012,3092,3409,3885,4811,3878,4466,5982,4574,4908,5849,2115,1727,4176,2625,5220,3532,3849,4659,2588]),(132488,[4467,4299,2314,4505,5000,5386,3197,5105,3384,3156,4160,5965,2878,5723,2950,5386,2920,3128,3564,5717,5113,3147,2429,4596,2385,5598,4315,4125,4396,6454,1995,4731]),(128452,[3316,4587,4793,2767,4114,2176,4738,2538,2612,5299,1409,5223,4346,4249,2823,4730,2784,5788,5880,4746,3711,4948,2789,4094,4927,5139,3958,3360,3772,5172,5297,2367]),(124715,[2363,3746,3089,4031,4375,2801,4876,3094,5285,872,4140,4001,4581,4798,3099,3917,5435,3761,5019,2048,4030,3766,3889,2484,3504,2427,5792,6161,3098,4504,4976,4753]),(127415,[3599,4774,2691,4466,4618,1811,5908,3507,5074,1713,4379,3091,4778,3965,1606,3940,5211,3770,4855,2144,3984,3394,5064,3955,3482,3853,5815,5313,2529,4784,4460,4882])]
private def n4_7 : LNR := [(127364,[3766,3991,3414,4041,5092,4466,4308,4832,3939,3952,4619,3927,3742,3437,4907,3812,3786,4678,4209,3722,3721,4172,3634,3915,3534,4731,3592,3343,3454,2856,4009,3763]),(138984,[5668,1930,5124,3901,3900,3949,4960,4647,4219,5571,5615,1896,3035,5738,4528,5718,4056,5574,5549,4665,3304,3202,4921,3318,4531,3971,6653,1964,4120,5715,3503,3539]),(133084,[4962,4456,5246,3678,4073,2570,2368,5201,5821,4301,4251,4233,5145,3587,6287,3081,4298,3398,2038,3556,3126,5621,2611,5710,4188,3673,4784,3765,3003,6462,4012,3579]),(141224,[4979,5648,4664,4563,4888,3988,3400,1337,2440,3470,6210,4546,5568,5439,5927,4744,5210,5254,3445,3129,4617,3172,4527,3447,5495,5110,2767,5372,4536,3694,4243,5395]),(131730,[5620,3570,4521,1286,4365,6205,3610,2583,4840,3105,2414,3194,5405,3344,5168,3345,3848,2497,5418,4244,5644,4459,5962,4415,2840,4510,5012,4737,2773,3891,4597,4308]),(130716,[2718,4427,5020,2819,4315,3228,4561,3005,2509,3858,2196,4308,4993,3175,3624,5938,4079,5114,5989,5125,4225,5482,1617,4149,5194,4352,3420,4181,4974,4739,5678,1704]),(136637,[3220,3269,3083,6901,2970,4559,4907,4246,3780,6888,3020,3449,4102,3308,5566,3437,4152,2653,6367,3345,3424,3408,3870,5853,3532,4015,3588,5888,5118,4497,4825,5397])]
private def n4_8 : LNR := [(129686,[3626,3564,4089,4325,3493,4703,4998,4697,3966,3975,3988,4451,3728,4205,4630,4994,3403,4341,3502,3976,4669,4387,4281,4329,4328,3600,3500,4161,2753,3210,3874,3940]),(127074,[3993,4169,5388,2914,4848,3681,4585,4535,3030,3831,4142,4260,4439,5318,2635,2953,4386,2073,4595,4954,2198,5500,4894,4301,5632,2245,4094,4091,5377,2133,1357,4523]),(131572,[4536,6282,2133,1886,3785,6048,4445,5167,6070,5497,4674,4718,3164,3633,2430,3314,5345,5121,3435,2207,4512,3442,5152,2953,5316,4334,3166,3936,4697,4994,3878,1302]),(128088,[3182,4842,2705,4972,5015,5658,3025,5050,2293,3939,3980,3307,4240,4888,2407,4176,3561,3527,2807,7174,5081,2209,2349,4320,2759,4239,4261,4290,3719,5714,3371,5028]),(140573,[4264,1797,3791,4257,4558,3367,2797,3889,6112,5826,5408,2045,3627,6190,4770,5169,3073,6065,5670,5026,5352,4541,4843,2784,5381,4544,6316,2405,4407,4145,3401,4753]),(125230,[4380,3234,4748,4450,4186,3720,4272,2742,5182,3584,3272,4310,3334,2404,3759,4263,3714,4637,1520,4311,3903,2310,3129,5145,4112,2520,5237,2870,6969,2009,6419,4585])]
private def n4_9 : LNR := [(127699,[3400,3782,4480,3894,4405,4948,4479,4698,4050,3841,4272,4111,3562,3618,4799,4760,4197,4838,3893,3844,3628,3977,3382,3954,3777,3871,3594,3797,2859,2923,3855,4211]),(140325,[3245,4781,2450,2320,3512,5060,4146,6766,5578,4960,4132,4465,4313,4941,3750,2753,5987,5934,3337,4847,5206,2964,5538,4069,6130,4585,3551,5189,4904,3866,4919,2127]),(145332,[4674,6102,5110,5550,3907,4060,2984,2299,2328,3105,4683,5634,4982,5352,5864,5308,5140,6092,3857,3852,4100,3157,5671,4329,5692,4319,4459,4996,4005,4207,4152,5362]),(125970,[2980,3964,3206,4839,4856,6302,1819,5082,2998,2744,4123,4818,4010,5774,2177,4482,2863,2926,3179,5034,5780,2421,3199,4532,2927,4249,3996,2808,4366,5890,2913,4713]),(130504,[3042,2840,3191,6102,3448,5537,3930,2770,3083,6290,4220,3522,2919,2272,5013,3105,4856,3049,5608,2893,3487,3677,4345,6229,4152,3903,3998,5739,4536,5195,3864,3689])]
private def n4_10 : LNR := [(130664,[4251,3746,3905,4291,5201,4261,4912,4825,4353,4626,3860,4010,4698,3320,4945,3754,3808,4481,4414,4090,3595,3637,3581,3073,3383,4102,3795,4297,4138,3400,3465,4447]),(133235,[4460,4302,3723,4009,3374,2040,3219,5842,5186,4619,3811,4547,5517,5253,6850,3227,3605,3220,820,3301,3483,6794,3617,4694,4198,3255,5329,4265,2996,5872,3868,3939]),(128010,[3851,3011,6616,5868,2321,3015,3150,4380,3622,4556,3679,3666,3078,3337,3404,3222,5202,4204,3076,4669,5972,4846,5863,2309,1518,5859,2749,5170,4059,4231,4274,3233]),(126332,[3403,4480,4138,3907,4547,2392,4793,3524,1909,3977,742,4176,4196,3601,4355,5647,2894,5635,5506,4930,3581,5090,3491,4141,5103,4567,4401,2814,3441,5221,4779,951])]
private def n4_11 : LNR := [(128200,[4332,3693,3694,3954,4459,4990,4445,4474,3762,3572,4223,4249,3544,3639,4385,5256,4451,4554,3976,3505,3658,4582,3487,4512,4100,3701,3369,3223,3074,3618,3769,3950]),(125376,[3871,3088,4837,3757,4783,3243,4766,3881,2408,4279,4156,3851,3587,6113,2479,1582,4983,2456,3450,4660,3878,5878,4049,4776,5909,2586,3648,3841,4987,1826,2782,4986]),(130475,[3551,4882,3226,4386,4319,6577,4107,4451,2589,2945,5040,4495,3630,5171,2608,3676,2537,2350,3388,6414,4745,2626,2721,4064,3357,5025,3888,3683,3912,6785,4662,4665])]
private def n4_12 : LNR := [(131482,[5091,3458,4345,4338,4451,4435,4765,4666,4471,3213,4531,3994,3952,3501,4397,3776,4595,4808,4406,3697,4028,4154,3050,4525,3791,4462,3325,3140,3626,3931,4058,4502]),(143390,[5459,7021,5057,5619,3601,5024,3242,2311,1976,3244,5461,5869,5482,4653,5805,4158,4306,6670,3592,3823,3892,4434,4677,3996,4484,4085,4902,5020,4610,3631,2763,4523])]
private def n4_13 : LNR := [(128133,[3614,3753,3825,4025,3970,4909,4173,4040,4598,4102,4303,3918,4338,3842,4149,4694,4575,4591,3906,4165,3446,4651,2587,3646,4024,4200,3535,4188,2823,3172,3984,4387])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 32 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 9437184 4111 540810272 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 9437184 4111 540810272 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 9437184 4111 540810272 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,2,4,5,6,7,8,9,10,11,13,15,16,20]
private def cSh5 : LNN := [[11,1,0,2,3,4,5,6,7,8,10,7,11,2],[1,11,1,5,6,2,3,4,10,11,8,9,8,4],[0,1,11,3,4,5,6,2,8,9,11,11,10,6],[2,5,3,11,0,1,1,0,2,3,5,7,8,7],[3,6,4,0,11,0,1,1,6,2,4,11,7,8],[4,2,5,1,0,11,0,1,5,6,3,10,11,9],[5,3,6,1,1,0,11,0,4,5,2,9,10,10],[6,4,2,0,1,1,0,11,3,4,6,8,9,11],[7,10,8,2,6,5,4,3,11,0,1,2,3,7],[8,11,9,3,2,6,5,4,0,11,1,6,2,11],[10,8,11,5,4,3,2,6,1,1,11,4,5,9],[7,9,11,7,11,10,9,8,2,6,4,11,0,2],[11,8,10,8,7,11,10,9,3,2,5,0,11,6],[2,4,6,7,8,9,10,11,7,11,9,2,6,11]]
private def cU5 : LU1 := [[(1,8,10,20000),(1,8,10,20000),(4,7,8,20000),(4,8,12,20000),(4,8,12,20000),(4,7,8,20000),(5,6,8,20000),(5,6,8,20000),(5,6,8,20000),(6,10,12,20000),(6,10,12,20000),(5,6,8,20000),(4,7,8,20000),(4,7,8,20000),(4,8,12,20000),(4,11,12,20000),(4,11,12,20000),(4,8,12,20000),(1,8,10,20000),(1,8,10,20000),(6,10,12,20000),(6,10,12,20000),(4,11,12,20000),(4,11,12,20000)],[(2,9,10,20000),(2,9,10,20000),(6,8,12,20000),(6,8,12,20000),(10,11,13,20000),(10,11,13,20000),(3,10,12,20000),(3,10,12,20000),(3,10,12,20000),(7,11,12,20000),(2,8,12,20000),(2,8,12,20000),(7,11,12,20000),(3,10,12,20000),(10,11,13,20000),(7,11,12,20000),(7,11,12,20000),(10,11,13,20000),(6,8,12,20000),(2,8,12,20000),(2,8,12,20000),(6,8,12,20000),(2,9,10,20000),(2,9,10,20000)],[(3,8,12,20000),(3,8,12,20000),(5,6,9,20000),(5,10,12,20000),(5,10,12,20000),(5,6,9,20000),(5,6,9,20000),(6,12,13,20000),(6,12,13,20000),(5,6,9,20000),(3,8,12,20000),(3,8,12,20000),(6,12,13,20000),(6,12,13,20000),(5,10,12,20000),(5,10,12,20000)],[(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[(6,11,12,20000),(6,11,12,20000),(6,11,13,20000),(6,11,13,20000),(6,11,12,20000),(6,11,12,20000),(6,11,13,20000),(6,11,13,20000)],[(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(286178,[14290,11794,10460,10040,11127,10229,8468,13523,10208,9981,10788,11873,11633,10322,10968,12297,9107,10041,9735,13893,10916,10023,9403,9737,13977,11345]),(305826,[13421,10398,13165,5546,11938,13249,11122,6538,11380,12026,14012,13148,9159,9084,15757,16069,7523,13206,17640,10055,11163,13656,13274,16448,10420,6429]),(219031,[9666,9045,6125,7780,8497,8787,10092,10470,5647,8995,12220,6227,9421,10275,13538,10265,6176,7300,6167,6111,10405,5074,8483,10368,7917,3980]),(301170,[9650,15335,12953,12946,10443,8248,11908,5684,15598,12591,8464,8201,13939,13844,16536,14022,15172,5411,8004,12420,12803,6562,13969,12068,10941,13458]),(272686,[16478,5979,11531,13573,8042,9223,10283,9587,14962,3884,12289,6680,11929,10547,3692,8721,16048,12731,10977,11006,10635,10486,14040,12874,11792,4697]),(277133,[5663,6649,11974,5907,10773,5047,12128,11643,13679,14832,9571,6975,11869,14043,9150,11267,8534,15281,8684,13974,14906,17226,9052,7141,11045,10120]),(255585,[8492,9987,5123,7412,12154,12200,5594,10743,17033,7608,9899,10463,10457,7857,7995,9307,10577,4273,17240,7737,12000,11234,9231,7476,7405,16088]),(275994,[9165,15112,10825,17064,10417,9071,9079,7878,12070,11162,12128,13510,8631,12264,7831,8695,2864,17394,13081,10713,10064,5989,13851,7130,8748,11258]),(297828,[7277,13276,12993,16704,19956,17671,11360,13478,8485,8946,12904,6344,14144,10462,11293,12535,12520,10145,11043,10587,11330,13373,8291,7465,9066,6180]),(270454,[11010,9358,8563,11554,11303,6811,11346,9690,2655,10787,2464,9811,13203,11578,13337,6377,13712,13732,16536,12574,9206,9789,7830,14375,10374,12479]),(275413,[10408,9606,8866,9521,8880,17245,12679,9728,8920,19567,10081,12345,5715,8668,6717,5462,13113,6494,9316,18443,8580,12041,14407,9091,10461,9059]),(299041,[7789,12553,11974,16840,17613,13160,11517,15354,8614,11919,14927,10251,12720,12237,10711,14104,16063,8321,13261,10257,7945,13645,5935,7452,7624,6255]),(277659,[13968,14563,10224,11801,8810,9856,12993,6815,10650,10105,14792,13740,6083,4069,14433,6188,14538,15417,4564,7354,13065,13955,3782,10774,10195,14925]),(296356,[11868,13833,13720,14415,6781,9212,14469,5497,15233,12854,8412,8561,14568,13900,16763,13875,12232,3156,9320,11765,11769,9119,12734,9083,10054,13163])]
private def n5_1 : LNR := [(282078,[13366,11262,9715,10519,10675,10395,6882,11770,9826,10439,10836,11253,9339,11519,11622,13247,11216,10822,10642,13201,11831,9163,7998,9383,13017,12140]),(302813,[12408,8183,16202,6812,13377,12761,6590,7494,12109,14119,14149,11814,9144,9873,15972,12913,8332,13257,15134,9080,9310,12379,13700,18915,11998,6788]),(252338,[8811,7572,9163,7703,17093,10285,7370,10474,16597,8272,8411,11599,9503,5725,7513,8004,9539,3756,15393,6909,10720,10697,10391,6563,9093,15182]),(275812,[7808,14564,13414,16675,10588,9062,11242,6365,11114,10924,14354,13761,7924,13922,5934,7896,1572,15100,12592,11285,10021,6667,10486,9308,11338,11896]),(292955,[9016,16013,13223,14771,7982,6444,14072,6963,15708,11043,8508,8155,12829,12829,16347,13786,12548,2601,10028,11347,12547,8412,12380,12133,11466,11804]),(271575,[16373,4187,11553,14173,7202,10673,12626,11737,17456,4734,10393,5736,10199,9827,5576,8386,14766,14013,10448,12511,10017,7371,11279,12821,12841,4677]),(275793,[5683,6189,14833,6232,7943,4688,11304,12046,10923,13216,12404,8913,11137,13842,10907,8625,10911,14336,9181,13012,17122,17401,8678,6152,9822,10293]),(267778,[12154,9379,11026,9584,8590,15374,11926,10163,6749,19439,9467,10834,3287,8087,6997,5687,12819,5033,10427,18003,10197,11374,14214,9860,7917,9191]),(285583,[16333,13617,7903,10864,11776,9085,13658,10098,11955,11492,14680,12579,7590,8756,12127,6158,13569,12762,3654,4519,8941,15271,8609,12594,10918,16075]),(272186,[10480,13988,8104,13052,10780,11416,9188,7950,3988,9057,1709,6354,17404,12153,12176,4029,9990,12719,14665,11169,10255,14231,7448,15362,13141,11378]),(269427,[8089,4803,10982,15949,3630,15092,8234,12730,8071,8473,7118,14929,12673,10142,10118,16134,8186,9617,8243,7229,6331,14109,13262,11124,9742,14417]),(280939,[8418,10994,8188,8338,12113,11303,13848,13410,8845,15665,1952,7765,15878,12259,12913,6194,12021,14850,15420,8504,6473,7234,4919,14831,14104,14500]),(284886,[5771,6425,10516,6359,10162,5703,12689,13456,11804,10168,9964,8557,10772,16692,11938,10528,10134,15450,9072,13722,17148,17600,12875,6274,10365,10742])]
private def n5_2 : LNR := [(287693,[12753,10780,10141,11531,9952,9997,8281,13669,9171,10419,13278,11405,11812,10636,10972,11800,9311,8817,11539,13693,11147,10675,9906,9973,13984,12051]),(271647,[16636,6841,12712,13005,5894,10005,10934,10825,15677,6262,10395,6503,12042,8955,4723,10811,16483,13870,11806,10015,9585,8278,11491,10045,12436,5418]),(283507,[6776,6517,14818,7187,10626,5586,13564,14509,11538,13144,10320,4015,11246,13830,10289,10499,8455,14363,9092,10826,16965,16014,12253,6860,10445,13770]),(250834,[7764,8487,8398,5893,16251,10349,5765,11305,16396,6073,8537,12402,9513,5729,8060,6678,11275,5739,14090,9255,10836,9333,10039,9365,8037,15265]),(277239,[5852,15579,11170,14967,11992,8762,12341,6674,11423,9348,14146,12600,6767,13065,6411,8917,4013,16973,12613,14718,7179,5914,13637,9447,10417,12314]),(295016,[8768,14954,12876,14227,9106,6408,12545,6594,15586,10610,8994,9663,13808,13463,17229,12850,14514,3874,8904,12969,10707,8276,14596,11159,9996,12340]),(274875,[9774,9679,9401,11555,10853,8415,14313,8666,2939,11002,4053,10128,16191,12714,11487,4582,13034,12368,17204,10173,6934,11908,6909,13930,13860,12803]),(272607,[3608,9119,11236,12404,3316,17577,6484,12457,8851,7125,8438,13479,10132,12653,8792,14312,12185,11514,8254,7287,9837,13784,11654,13786,10538,13785]),(290726,[15771,13238,7961,10530,12931,9925,15060,11344,12560,8897,13903,13771,6956,9435,12575,6133,11967,13230,2432,5602,7994,15903,10380,12279,14569,15380]),(292296,[16261,13102,5281,11746,12026,10502,14593,7391,11087,9625,15133,11242,8405,9954,10863,8400,12837,12910,4766,6258,10011,17647,11031,11572,12515,17138]),(280361,[10735,12251,8019,10208,9264,14259,11447,14573,8807,21343,9589,11441,3544,10192,5930,5806,15158,6331,11385,14610,12185,10459,15117,12713,8459,6536]),(268909,[7825,16257,13191,13221,9830,9983,10308,4593,10436,11541,12457,13171,5618,12960,6814,10107,5005,15881,13618,11113,9383,5973,10664,4891,11740,12329])]
private def n5_3 : LNR := [(286563,[12700,12910,11854,10020,9790,10655,9347,13649,9470,10277,12267,10438,11586,8357,10972,11957,9143,9773,11074,13491,11828,10067,8648,10390,13401,12499]),(224295,[10073,11020,5880,4436,10375,8771,10522,7928,6162,9289,12709,5416,11678,12194,10448,12833,6714,7191,4662,9694,5604,7410,9952,10457,7025,5852]),(305960,[12778,8210,12326,5559,12230,14738,13040,9187,12954,9737,13215,11432,7853,10626,19464,13862,8106,13310,16539,10830,7411,13247,13688,15728,12192,7698]),(301653,[11249,7771,11408,6605,10527,13039,9264,6339,11812,12752,15779,13509,9049,9173,17639,14380,9834,12744,18996,10079,8916,14341,13824,12882,13485,6257]),(220506,[9111,10198,7078,4711,8615,8760,10915,8415,4686,10300,11903,8549,10413,10230,11435,12250,8145,7367,5710,6927,8556,4936,9575,7834,9835,4052]),(298759,[8909,15142,13404,15940,8149,6557,12582,9928,16360,15334,9217,9473,15986,11163,16768,11762,12992,4099,8834,10266,9841,7257,14824,13034,9478,11460]),(278048,[16244,7875,13334,12622,6677,10901,13107,11454,15593,6835,11958,6045,11970,8836,3404,10408,15296,13525,12428,8480,11958,7089,11709,13160,11088,6052]),(256622,[8392,5616,6366,8052,14950,12715,7134,11431,19299,8769,7839,13348,10597,9247,10408,6423,8986,6449,13162,9249,10842,7167,4989,10688,9573,14931]),(308334,[8692,11487,11818,14698,18064,16229,15444,15940,9365,10586,14247,12624,15038,12273,11106,13051,15005,11510,11601,10840,10680,11111,6899,7286,5640,7100]),(269948,[10733,11607,10016,11391,12525,6551,10319,8965,2151,9490,1770,11656,18543,8923,11842,2673,11855,15000,15066,9796,9441,12522,9691,14443,12880,10099]),(302687,[8156,13730,10031,16202,18943,15859,10846,13688,10151,12064,13114,11520,13828,12671,10231,13301,14396,10485,11484,10848,9748,14194,5924,7568,8708,4997])]
private def n5_4 : LNR := [(289973,[12471,11731,9923,9186,10210,11264,10097,14534,8962,8656,13425,11481,11037,10217,11166,11073,11113,10722,12158,13038,11810,8672,11193,10675,11496,13663]),(215284,[7290,5569,6396,6766,9735,6532,11532,8037,4784,9454,14035,10687,10907,9163,11486,9163,7978,6782,4802,8867,5833,5248,9972,9774,10864,3628]),(301411,[12929,8023,13614,6800,10476,16363,10687,7751,13702,14426,14351,10793,9618,8826,18630,13687,7792,13684,17391,7994,6926,12899,10531,12486,12535,8497]),(303829,[11945,8959,16196,6562,13570,15339,9673,6683,12297,12007,13926,9373,10202,7444,17480,13325,6799,13504,15106,9572,9543,12851,13821,16528,12522,8602]),(277974,[9823,15805,11575,15580,9184,11563,8893,6412,12720,11454,13391,11634,9405,15317,6974,8421,3984,17859,11914,12153,7539,7648,11251,7940,6076,13459]),(298012,[8654,17046,14047,13038,7838,6815,12553,7451,15668,10450,7891,12135,14243,11008,17928,11979,14745,5595,8557,14251,12649,7738,13981,11336,9157,11259]),(282175,[5551,6848,12375,5292,8496,6502,14199,14469,13341,13916,9031,9186,12922,11888,10807,9743,9460,17155,8435,12831,17244,13570,10660,6336,11898,10020]),(289614,[14037,16934,6775,11475,12278,9376,11614,8460,10935,12268,13001,13860,10329,4306,11302,7434,13855,15260,4198,5010,11914,16664,10559,11919,11587,14264]),(305779,[8834,14132,12828,17453,21006,13301,12472,15621,7995,10574,13125,11063,12707,12335,10378,17841,15187,10263,11885,9888,10662,12774,5535,6799,6680,4441]),(268961,[13737,9494,10882,11528,11888,7985,11558,9854,3627,10270,1003,9863,15058,12340,11849,5293,11427,13298,14976,11382,7475,10480,7123,14042,10775,11754])]
private def n5_5 : LNR := [(285537,[13645,10186,11158,10900,9563,11376,7885,12162,11170,11781,12247,12544,11908,10560,11515,11786,9476,10025,9821,13075,11384,9492,6898,10380,12835,11765]),(225646,[7079,11409,6354,6094,9583,13998,7642,8340,4979,6053,13452,5315,14075,10788,12919,7761,8402,8480,3687,7949,10512,6895,9903,9198,10295,4484]),(302791,[12679,8877,11509,5986,12258,13629,7900,7377,12019,12198,13192,10677,8483,8552,18670,14242,8841,14620,16786,8567,11052,12738,16068,15304,12808,7759]),(255856,[7360,9688,5361,5926,14634,10696,5675,10606,17206,7980,10260,9733,10244,6097,7817,10132,13041,6772,16472,10755,8576,9574,9605,8233,6630,16783]),(276293,[8544,14076,12335,14160,10159,11124,12003,6198,11398,9553,13265,13088,7186,12510,8507,8975,4345,18737,12119,13404,10404,4159,12102,7273,6913,13756]),(279012,[15386,10086,12042,11284,5421,10859,12533,9403,14623,12001,12491,9182,14189,10215,0,10071,15185,11681,14412,4185,12979,8186,11244,12375,13529,5450]),(280357,[15581,10917,10032,8176,9576,16141,11318,11716,7411,18149,8427,12081,5736,14746,6403,6646,12390,5296,10643,14658,12056,11015,15880,10243,5981,9139]),(290419,[13831,16033,11584,10037,10724,10085,13750,14874,12137,8641,13380,14145,6594,8555,13888,5884,14323,13830,2799,3248,7443,14605,11370,10052,13618,14989]),(261925,[6287,9309,10299,16411,4619,13854,7472,13028,8781,7787,4814,11585,8469,8664,7656,17427,8106,9848,7749,8836,8428,15105,11453,15283,8986,11669])]
private def n5_6 : LNR := [(284612,[12985,10531,10730,10278,11005,10083,11994,14649,8737,9439,10693,12666,11679,8049,11893,11587,8286,10546,11258,12177,12738,8616,11046,9799,11628,11520]),(223098,[9598,9356,9398,3636,10886,9034,10669,8435,5052,7616,14013,7017,10852,13630,10682,12003,8182,8143,4159,6588,7252,4602,8903,10584,6570,6238]),(280144,[4940,8155,11412,6092,8561,6252,13596,13806,13793,16246,10047,5299,11746,11618,10676,11318,8860,15662,8867,12252,15445,16053,8692,7770,11552,11434]),(264464,[7576,10307,9414,4881,17446,10404,6597,11710,18621,7092,9367,13864,11482,7887,5959,7105,10690,5647,13928,10553,8460,10577,9250,11801,9000,14846]),(297087,[9682,15940,13481,13592,7889,7784,10915,6043,15161,11309,9079,12072,15144,10887,17718,10314,17395,6774,8700,12040,15107,5358,13802,10177,9178,11546]),(270522,[4424,8959,13603,13789,4998,15313,8317,13456,8281,9726,7125,13936,9050,8192,8041,16429,11096,11935,6879,7238,8277,11686,10858,15328,8806,14780]),(271849,[14511,11844,13526,8764,10859,15755,10429,10247,6764,18272,4824,7965,4076,10067,7452,7878,12632,6164,9142,17447,9219,11645,17055,6653,8001,10658]),(280375,[12408,10404,8263,10024,9631,15835,10899,12157,6945,19182,9095,12861,5312,12372,6936,4751,12699,6189,10850,14560,12838,11126,16796,12080,7951,8211])]
private def n5_7 : LNR := [(289844,[13249,13062,10689,9755,9786,10298,8272,13587,9341,10219,12752,11445,12335,10664,10059,12562,9497,9572,10997,13398,12175,10240,9522,11558,12406,12404]),(272329,[15267,7815,11457,13555,6218,8135,14756,10358,14994,4253,11596,6641,11554,7685,3378,10981,14148,11986,12661,11728,10584,10598,12133,13737,11541,4570]),(281280,[7524,7964,12606,6394,8743,5282,11646,14314,13118,13845,9993,8563,11402,14551,10623,10148,9440,14216,9988,11271,15234,18464,10594,4568,10917,9872]),(265254,[8720,14986,13418,16641,9897,8730,8524,9562,11971,9758,11712,11734,6087,11611,9067,6552,2702,15833,13621,10237,7891,5461,12682,5864,10429,11564]),(271505,[12228,11727,9719,9719,11399,8729,11044,9437,6341,13103,1386,7317,14040,13035,11041,6964,12596,14652,14431,12199,3658,11052,5822,12721,14081,13064]),(270037,[2343,3825,10133,16242,5238,13681,8189,14690,6689,9257,8280,13025,7838,9158,9770,17987,11723,11269,7556,9656,8793,11622,13116,14730,10026,15201]),(282557,[14893,13134,7246,12983,11035,8857,16471,9517,10682,9576,14069,13026,6871,7034,13323,7114,10743,11446,5228,6437,10613,16353,7060,12446,11371,15029])]
private def n5_8 : LNR := [(293137,[13821,10647,11005,9418,10729,11753,11776,13763,9736,10240,11853,13164,14110,9551,10639,11324,9004,10883,10094,12604,12444,9514,10727,11044,10222,13072]),(224518,[10536,11649,7778,3121,9229,9140,9785,9708,5640,7549,10820,10377,12450,12656,11608,10863,8406,8652,5014,5588,6522,6267,11551,7079,9383,3147]),(299539,[13307,8818,12813,6165,12930,12379,9579,6526,11370,10920,12622,11892,6942,8095,18369,15728,8259,13829,16980,10424,11413,12726,14299,15753,11155,6246]),(301561,[8415,17383,10383,13150,9472,9804,12362,7509,17321,10448,5239,14423,14131,13560,15832,11854,14597,6164,7154,12255,15905,7642,13525,12607,12240,8186]),(277591,[18074,3245,14448,13668,9094,8989,9505,10777,16274,6640,10660,5934,10814,11070,5129,8465,16284,15051,10010,11775,11421,6492,9937,13724,14160,5951]),(296653,[9132,10591,11290,17278,20177,14037,12504,13194,7362,12527,11748,10976,12310,10809,10665,15231,16044,10774,11982,8333,12167,10668,6990,4490,8722,6652])]
private def n5_9 : LNR := [(289657,[13382,12550,9963,9845,10770,10533,8201,12683,9208,11472,12011,10800,12235,10553,9951,13702,9537,10479,10557,12262,13319,9191,9587,11205,12948,12713]),(296876,[12674,7595,17036,7582,12926,11565,8283,8387,11248,13344,12017,11565,6257,9028,17782,14169,6970,12510,15811,8272,9968,13286,12405,17870,11846,6480]),(272875,[9431,13132,11452,17509,13398,8721,9719,6273,11794,10894,10859,12376,6163,14916,7037,9527,2220,16815,11144,10612,10145,6130,12601,8728,9439,11840]),(302952,[9219,14845,16649,11671,8250,8736,19304,4988,13186,8988,9630,14313,14151,14834,14038,13167,12873,1712,10702,11428,14894,8703,10881,11578,11578,12634]),(275953,[15057,13102,7759,12340,12000,8770,12703,8901,11330,9835,12976,10586,5321,5600,13709,7487,13183,12822,3691,5951,10365,15562,7876,11104,12220,15703])]
private def n5_10 : LNR := [(294692,[11371,12595,10625,10420,10915,10113,11165,15489,9276,10735,13463,11642,12030,10375,10195,11336,10517,10336,12381,12803,11391,9527,10492,13389,9500,12611]),(279069,[5782,7932,13443,6553,10399,4126,14369,15979,11638,9674,7774,5441,9798,13652,10895,11239,9446,15245,9433,11243,16650,17447,14376,6727,9552,10256]),(250532,[8825,6098,8535,5782,16329,9574,4604,7748,15520,5820,11172,9234,8638,8038,7838,9219,13453,2389,17349,9916,11535,11510,8984,7182,7076,18164]),(274334,[5991,5726,11640,14789,4568,14416,8494,12055,7378,8225,8238,15432,11886,10520,8969,16903,11129,10912,7406,7865,6612,14303,14095,12410,10093,14279])]
private def n5_11 : LNR := [(282791,[12270,10229,10481,11351,11470,9642,10875,12442,7623,10108,11332,11079,10692,8736,9830,12379,10068,9584,10429,12897,13477,8599,10324,10547,14777,11550]),(222724,[8406,8882,9136,3720,9264,8541,5965,6782,4894,8925,16934,7081,14026,12206,12798,9677,6705,7465,2236,10956,7740,8200,8990,11369,7103,4723]),(297592,[9228,14257,14813,15276,8240,11098,11306,6797,14261,8533,8966,8024,13612,13787,19074,9203,15220,4912,9119,11510,14419,7013,14001,10666,11721,12536])]
private def n5_12 : LNR := [(273281,[12873,10516,7767,10818,8745,12352,10326,10012,12026,11118,8987,12718,11960,11760,8789,11924,8063,10190,10590,8851,11194,12689,9504,8460,11703,9346]),(288108,[7687,16087,8595,15285,13957,9218,10579,4296,13236,11325,15381,11184,10191,14907,5855,10688,3020,18393,11013,15839,7964,5426,13995,10937,9306,13744])]
private def n5_13 : LNR := [(289640,[13132,12234,12204,9507,11027,9407,8965,14196,9185,9922,12632,11073,10750,11713,9423,12679,10732,9082,10744,12570,11653,9633,9742,11555,12797,13083])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10719 2987320986 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10719 2987320986 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10719 2987320986 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,2,3,4,5,6,7,8,10,12,13,15,16,20]
private def cSh6 : LNN := [[11,1,1,0,2,3,4,5,7,9,10,7,11,2],[1,11,0,1,5,6,2,3,10,7,8,9,8,4],[1,0,11,0,4,5,6,2,9,11,7,10,9,5],[0,1,0,11,3,4,5,6,8,10,11,11,10,6],[2,5,4,3,11,0,1,1,2,4,5,7,8,7],[3,6,5,4,0,11,0,1,6,3,4,11,7,8],[4,2,6,5,1,0,11,0,5,2,3,10,11,9],[5,3,2,6,1,1,0,11,4,6,2,9,10,10],[7,10,9,8,2,6,5,4,11,1,1,2,3,7],[9,7,11,10,4,3,2,6,1,11,0,5,6,10],[10,8,7,11,5,4,3,2,1,0,11,4,5,9],[7,9,10,11,7,11,10,9,2,5,4,11,0,2],[11,8,9,10,8,7,11,10,3,6,5,0,11,6],[2,4,5,6,7,8,9,10,7,10,9,2,6,11]]
private def cU6 : LU1 := [[(2,8,9,20000),(2,8,9,20000),(5,5,9,20000),(5,8,12,20000),(5,8,12,20000),(5,5,9,20000),(5,8,12,20000),(5,11,12,20000),(5,11,12,20000),(5,8,12,20000),(2,8,9,20000),(2,8,9,20000),(2,9,12,20000),(2,9,12,20000),(5,11,12,20000),(2,9,12,20000),(5,11,12,20000),(2,9,12,20000)],[(2,11,12,20000),(2,11,12,20000),(3,8,10,20000),(3,8,10,20000),(6,7,10,20000),(6,7,10,20000),(6,7,10,20000),(7,8,12,20000),(7,8,12,20000),(6,7,10,20000),(5,10,13,20000),(10,11,13,20000),(10,11,13,20000),(5,10,13,20000),(4,10,12,20000),(4,10,12,20000),(3,8,10,20000),(3,8,10,20000),(5,10,13,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(5,10,13,20000),(2,11,12,20000),(2,11,12,20000),(10,11,13,20000),(10,11,13,20000),(7,8,12,20000),(3,8,12,20000),(3,8,12,20000),(7,8,12,20000)],[(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(6,12,13,20000),(6,9,12,20000),(6,9,12,20000),(6,12,13,20000),(6,7,9,20000),(6,12,13,20000),(6,12,13,20000),(6,9,12,20000),(6,9,12,20000)],[(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000),(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000)],[(5,12,13,20000),(5,12,13,20000),(5,12,13,20000),(5,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(111596,[5467,4349,3217,4053,3809,4842,4723,3070,4075,5051,3808,4896,4364,4449,4616,4644,4471,3762,3725,4247,4508,4692,4151,4753,4300,3554]),(93470,[3292,2448,3028,1962,2479,2887,4410,4385,3164,755,4206,3975,4537,3561,4468,3401,5032,3454,4937,5568,4810,5433,2202,3598,4383,1095]),(97478,[4085,3036,3171,1317,3602,2045,5043,3021,3828,1029,6007,3808,4624,2860,5358,3901,3667,4269,3899,5054,4591,5091,2543,3434,4831,3364]),(106838,[1758,5820,4295,4584,3851,5045,2864,2876,5402,1987,4563,3450,2671,6258,4434,7331,3145,5068,2633,3319,3553,4219,4036,5113,4965,3598]),(96779,[4683,4969,2016,4076,3383,4774,2780,3969,2575,4783,6018,1699,2911,5208,3945,2363,3325,3243,6014,1658,5570,2242,4488,3398,3296,3393]),(108396,[5540,2687,4829,4287,4431,7139,3724,4468,3976,2243,4547,5232,2783,3379,2742,3452,2033,3633,3999,3143,4077,6138,5299,2133,6611,5871]),(114994,[3843,6069,2792,6066,6724,4247,6613,5862,2939,3212,4551,4053,2865,3368,5077,3555,6492,4920,3548,5041,3482,3895,4437,3043,4147,4153]),(117628,[5760,3603,5786,4088,5327,2739,3807,5679,3839,3933,3750,2512,3441,4723,2794,5160,5162,5239,3739,4868,6870,5915,3622,6190,3378,5704]),(101263,[5243,4222,5901,4747,4697,3421,3141,6268,4553,5332,2868,5437,4385,2425,4285,5481,2690,3251,3516,3400,3838,2808,2069,2473,3289,1523]),(96276,[1438,4345,1752,2695,3826,3600,3265,4030,2436,5348,2592,5752,3968,2409,1716,4751,3761,3562,3204,4965,4226,3033,4884,4575,3845,6298]),(109160,[3071,4269,6567,3652,5581,3210,4661,1225,5482,4840,4938,4973,3162,4740,3626,4044,4679,1946,5888,5404,3679,4234,5214,2990,2550,4535]),(102458,[4585,4345,5821,4306,5238,4039,3852,5671,4309,5636,3688,4884,4435,1931,4820,5878,2698,2894,3680,2459,3495,3431,1276,2949,3027,3111]),(110545,[3496,2392,3477,4562,5577,2460,5217,3356,5719,4894,1913,4747,4988,4700,5134,3555,2666,7862,5657,2483,4189,3295,5154,4022,4884,4146]),(104531,[4900,5903,3539,4103,3032,3928,2464,3680,3707,4336,5701,3254,4083,4048,3689,2580,5071,4144,5993,1848,7188,1495,4227,3671,4105,3842])]
private def n6_1 : LNR := [(108350,[4441,4028,3288,4787,4206,4348,2848,3464,3992,4516,4194,5187,3724,4636,4791,3859,3139,4381,4349,5178,4341,4445,3806,4699,3592,4111]),(104648,[2069,4813,4845,5423,3755,5415,2827,2345,3989,3023,4232,2338,4299,5435,3778,7259,4105,5480,1657,3082,3671,4988,4835,4353,4488,2144]),(99070,[4241,981,3140,1417,4332,3770,4658,3943,3810,651,5609,4479,4476,2393,5706,4242,4568,4701,3048,4457,5798,5078,4474,3444,3043,2611]),(118658,[4286,2437,5465,5531,4828,2445,3890,6650,4818,5340,4582,2729,3721,5385,2352,5034,4714,4220,3840,4144,6471,6225,3049,6289,4650,5563]),(111308,[3710,2368,5683,4218,1840,5870,3873,5059,3804,5787,2929,3997,5829,5614,5265,3264,6109,5068,3216,5370,3861,1732,3394,3617,4564,5267]),(99622,[4735,5565,2488,3514,3496,4978,2686,3937,4518,4327,5858,1775,3564,4684,2803,2091,4265,3464,5442,2207,6405,1501,3881,3825,4094,3519]),(102850,[6231,3420,4225,5719,3388,5664,3709,3891,4110,2163,2826,3277,3733,3124,3685,2993,3085,2687,4809,2863,2775,6220,4237,1991,5331,6694]),(108013,[2942,3237,6662,3200,5887,3260,3979,2066,5705,5303,4807,4843,3015,4849,2322,4180,4928,2226,6365,5610,2955,4233,5386,2295,3661,4097]),(109772,[5990,5506,5656,3581,5899,3252,3193,6834,4493,3815,3020,5705,6124,3861,5283,6436,2589,2013,3400,3236,4118,2102,3097,3705,3427,3437]),(111519,[3757,6405,5131,2388,3013,3285,3232,5141,4695,5728,5108,5362,4892,3948,4888,1615,5523,4222,3226,2564,1508,6409,5264,6327,4009,3879]),(93391,[2099,4585,1147,3410,3403,3491,4697,3540,1738,4963,2992,4768,4850,2384,1121,4917,3552,2715,2468,4090,3897,4089,4982,4046,3278,6169]),(118906,[4116,5638,4709,2249,3942,4417,4577,4494,3203,5767,4843,3583,4869,2741,7901,3666,4845,4374,5320,3015,1948,6491,5908,6789,4872,4629]),(110745,[4781,6407,3362,5900,6029,3640,6035,5872,3878,3331,4733,2798,1740,2955,5205,2691,4926,4414,2139,7123,3105,2829,4857,3535,4788,3672])]
private def n6_2 : LNR := [(111497,[5358,4002,3077,4267,3459,4694,4080,3435,4185,5065,4334,5005,3834,4261,3998,4888,4567,4574,4766,4822,3922,4240,3707,4713,4604,3640]),(103485,[1803,5457,4266,4600,4102,4851,2432,2939,4358,2319,3977,2744,3936,5663,3059,6850,5199,5807,3041,2531,2102,4476,3929,4093,5305,3646]),(117488,[2843,5516,2882,6140,5184,5058,6498,6967,3539,3753,4608,4274,3102,3333,5576,3980,6592,4111,3667,5498,4722,4002,4859,2770,4577,3437]),(114719,[4619,3189,5244,4594,3701,2623,4298,7148,3798,3418,4044,2492,3508,5276,2274,5486,4630,3906,5855,4466,5864,5690,3067,6938,2936,5655]),(106761,[3663,3430,6207,4328,2572,5168,5244,3945,2542,4337,3994,4710,5489,6428,4893,2146,4138,5332,3234,4544,3110,2531,2073,3291,3650,5762]),(103263,[4350,4763,3544,4828,4304,4653,2622,3283,3502,4436,6739,2943,4106,3770,3841,2381,3630,3982,5289,1761,6785,1833,4522,4207,3434,3755]),(97001,[1592,4105,2706,3697,2922,3592,4402,3446,2624,4971,2141,5918,3593,2534,2803,4615,3436,2239,2505,4192,5620,3499,4725,4842,4208,6074]),(106098,[3299,3495,3127,4751,4626,3301,5169,3821,6255,4462,739,4081,5361,4080,4377,2952,3013,6865,5306,3191,4720,4516,4885,3862,3112,2732]),(98318,[5396,4300,5950,4063,4214,3265,2569,5839,4816,4792,2781,4141,3722,2265,5017,5584,2417,2480,3780,3871,3054,2144,2089,3372,3972,2425]),(113589,[3026,4535,7043,2898,5380,4089,5365,1727,4989,5180,4718,3847,4008,4254,4161,4572,4977,2005,6618,5498,3324,3960,5757,3748,3821,4089]),(93005,[2088,4125,1633,3165,3668,2535,3844,3639,1787,5567,2670,4998,3794,2649,1631,4591,3477,3275,2897,4212,3722,3088,5500,3797,3922,6731]),(112682,[4629,2635,4628,4863,5089,3405,3644,5493,4261,4476,3757,1627,3715,4653,3133,5080,4887,4340,4442,4840,5945,5788,2637,6369,2117,6229])]
private def n6_3 : LNR := [(110534,[5448,4260,3647,4634,2723,4241,4208,4004,3930,4557,4433,4427,5003,4370,3504,4896,3933,4523,3889,5115,3992,4184,4880,4219,3996,3518]),(108692,[5845,3748,3970,5507,3809,5621,2639,4364,4540,1945,3079,5002,3619,3779,4158,3053,2909,2656,5062,3754,3872,5920,4696,1985,6319,6841]),(112252,[2447,5330,2507,8252,5142,4491,4843,5694,4094,4327,5500,3279,2447,2011,5477,2844,5070,4360,3637,6925,3250,3813,4433,3462,3963,4654]),(115374,[5429,3287,5532,4647,5517,2293,4221,4972,3538,4564,3885,2505,3385,5854,3133,4781,4362,4295,3182,4396,6508,6055,3434,6291,3247,6061]),(111544,[3856,2780,5997,3585,2593,5971,4995,4497,3930,4504,4925,5403,4818,5787,5166,2801,5054,5908,3863,4165,3250,1739,1937,3807,3941,6272]),(108260,[4026,4914,4731,2093,2985,4012,2374,4913,4713,5839,4680,4605,3717,3128,6064,1745,4701,4314,3665,3267,1748,6608,5500,6272,3971,3675]),(110136,[3296,4191,6571,3680,4934,3579,4919,2079,4022,4515,4125,4633,3434,5158,4056,4596,5111,2150,6680,5356,3435,4110,6437,2475,2373,4221]),(109425,[2973,2836,3476,4699,5064,2375,4975,4542,5378,4613,2000,5217,4251,5661,4360,2813,1740,7116,6049,3798,4333,3673,4974,4413,5299,2797]),(106435,[3614,4425,3127,4414,4740,2643,6241,3902,6939,4265,836,3368,4906,4578,4013,2854,2452,5948,5350,3602,3932,3941,4413,4409,4656,2867]),(110181,[2963,3677,6783,3521,6272,5125,5498,2421,5106,4542,6044,3766,4276,4554,1944,3771,3173,1478,5445,5686,3674,4053,5907,3869,3584,3049]),(109418,[3380,3730,5839,3729,2639,6988,5840,3672,3871,4587,3878,4418,5941,5261,4976,2573,4549,4913,3061,4222,4091,2869,1440,3605,3684,5662])]
private def n6_4 : LNR := [(109476,[5157,4309,3353,4855,3958,4256,4339,3788,3580,3969,4127,5408,4545,4202,3195,4160,4254,4712,4939,4607,3724,4331,3647,5017,3530,3514]),(98149,[2360,4029,4391,4404,4651,5335,3369,2654,5382,1791,3434,2908,2542,5235,3018,5966,5627,4525,3201,1471,1651,3542,3092,5632,4201,3738]),(96379,[3953,1532,3057,2086,4185,1788,3944,3345,3970,1430,5405,4048,5333,3486,4743,3846,4377,3894,3032,5135,4850,4320,3144,3659,5413,2404]),(96331,[4175,2343,2771,2322,3609,1194,5371,2429,3947,2113,5648,4529,4385,3577,5685,3943,4566,3274,2717,3719,4801,5694,2325,3522,4893,2779]),(101890,[4130,5483,3117,4459,4568,5386,4143,3550,4109,4382,6198,2004,5044,4259,2557,2184,3275,2050,5004,1450,6187,2635,4267,4412,4062,2975]),(111254,[4074,5735,4273,5168,6003,4417,5939,5644,3163,3408,3530,3788,1577,3329,4759,2642,6235,4493,2827,6235,4170,3361,4686,3598,5288,2912]),(118001,[4548,3553,5704,3707,4330,3483,5049,5378,2753,5671,4060,1221,3347,3745,4263,5786,4327,4447,5931,4703,5700,6612,2968,6743,4849,5123]),(108229,[5515,6128,4618,3415,6101,3408,2875,5796,4224,5378,3877,4750,5694,3215,5796,6777,2691,3699,3581,3413,3441,2822,2051,2348,3024,3592]),(112634,[3997,5986,4620,2107,2980,4198,2251,5654,6117,5601,5114,4960,4678,3257,5359,1150,4884,4631,3084,3688,2137,6354,5675,6410,3676,4066]),(99890,[5351,3988,6138,3854,5267,4159,2559,5309,3758,5455,2960,5215,3409,2332,4808,5865,2734,3434,3130,3181,4006,3045,1766,2690,3433,2044])]
private def n6_5 : LNR := [(105820,[4011,4456,3457,3948,4704,3957,2862,3226,3481,4425,3216,4914,4374,4254,3830,3919,3995,4037,4387,5199,4000,4795,3089,4556,4515,4213]),(105657,[2875,5516,4928,5742,2815,4441,2378,2281,4564,1132,3241,3336,3929,5385,4446,7362,5179,5324,2716,2725,3531,3899,5051,4458,5128,3275]),(97247,[3360,744,2669,3206,2990,1289,4126,4280,4713,1792,6012,3962,5090,3716,6185,3938,4244,2845,3867,4784,4537,4941,3302,3550,5025,2080]),(111802,[4215,2526,5605,3550,4590,4845,4371,4086,4264,4891,4053,4803,5410,7135,5694,2303,4945,4851,1870,4502,3851,967,3444,4056,4834,6141]),(110370,[6402,2863,4793,4243,4016,6456,3656,4464,4172,2016,3652,4949,3489,2057,3481,3560,3428,4170,5105,2954,3720,5968,5242,1791,6863,6860]),(112422,[4329,7079,2673,5313,6079,4470,6549,6405,4579,2513,3359,2856,3455,3549,4089,2543,5421,3663,3330,7091,3709,3191,4668,3668,5228,2613]),(110972,[2929,4265,2848,3860,5122,2539,6366,4467,5522,4951,2403,4661,3828,5643,4468,3616,776,7577,6456,3320,4145,3881,5551,3837,4679,3262]),(100043,[5637,4687,6459,4329,5367,3680,4053,5144,3621,5945,3983,5519,3833,793,4716,5919,2902,3668,2876,2557,3901,2630,856,2085,2871,2012]),(111454,[3974,6053,5174,2144,2515,4227,3071,5204,5257,5976,5043,4397,4809,2991,5934,1794,4247,4573,2858,2741,2419,7441,5434,5646,3502,4030])]
private def n6_6 : LNR := [(110591,[5271,3984,3005,4730,3479,4651,4064,3711,3701,4709,4575,5362,4428,4511,3733,4651,4209,4359,4325,4766,4094,4472,4252,4680,3512,3357]),(105709,[1677,5559,5097,5612,2892,4322,2796,3175,5700,2490,5227,3849,3411,4503,2886,6207,4735,5824,2846,2421,3023,4719,4058,4800,4436,3444]),(117352,[4952,4043,5659,4273,3868,3198,4473,6188,3995,3546,3634,2192,3090,5777,3437,5310,3880,3714,4402,5494,7077,5928,3583,6657,3667,5315]),(98929,[4821,4833,3414,4703,3675,3878,2427,2975,3249,4623,5716,2394,3361,3998,4025,2225,3692,3654,5255,1886,6696,1516,4703,3575,4219,3416]),(109429,[5577,2933,4324,6038,4096,5942,4004,4254,4365,2101,4077,4948,4399,2990,3909,3133,2767,2369,5179,2628,3524,6243,4102,2988,6309,6230]),(112039,[3150,3757,6967,3850,6062,3989,4439,2032,4067,4837,4574,4161,4701,4728,3245,4478,5162,2223,6404,5806,3260,4194,5897,3089,3264,3703]),(106096,[2986,2807,2511,5658,5757,3751,3967,3926,6807,4760,595,3302,4974,4101,4905,2799,2344,6254,5616,4515,3976,3532,4451,4958,3418,3426]),(94240,[2246,4049,1867,2947,2784,3096,4521,4000,3162,5327,2409,4551,3645,2911,2265,5019,3759,2527,2667,3855,3711,2959,5148,4152,3988,6675])]
private def n6_7 : LNR := [(112796,[5299,4209,3362,4510,3397,5061,4249,3534,4505,4827,4504,4993,3887,4001,4121,4960,3908,3997,4438,5204,4383,4245,4091,4886,4604,3621]),(116954,[3212,5802,3025,6229,6163,4084,5958,5566,2326,3568,4368,3501,3554,3715,6612,4075,6514,3591,4398,5440,3041,3511,5096,4082,5329,4194]),(113302,[3249,3571,5555,3857,3429,6313,5245,4242,3970,4232,4387,5269,5860,6868,4762,2702,4497,4853,2973,4595,4476,2428,1610,3704,4709,5946]),(100401,[4413,5462,2245,3679,4269,5248,2092,3695,3619,4370,5161,2215,3657,4604,4248,2080,4359,3265,5661,2056,6661,1845,4106,3949,3764,3678]),(96344,[2687,2636,2715,2774,3180,3889,4676,4355,2784,4717,2723,4351,4867,2155,1691,5236,4242,3477,2361,4083,3894,2274,6118,4677,4132,5650]),(112898,[3555,4737,6707,3449,4875,3209,4678,1994,5089,4878,4598,4706,5050,5084,2650,4226,5562,2578,6230,5857,4437,4703,6159,1757,2436,3694]),(111378,[2959,4305,6525,3344,5332,3588,5090,2571,5242,5123,5701,4077,4113,4906,3084,4512,4095,2160,5971,6062,3393,4470,5748,2232,2491,4284])]
private def n6_8 : LNR := [(110736,[5891,4765,2908,4133,4486,4465,3757,3297,4431,4394,4283,4868,4176,4294,3583,4776,4714,4246,3916,4576,3897,4280,3706,4492,3976,4426]),(98780,[3874,2358,2950,2354,4103,1773,5207,2741,3465,916,6178,4821,5324,3012,5597,3710,3610,4162,3537,4546,5050,5578,2934,3894,4031,3055]),(95620,[3732,1421,2367,2053,3572,2573,4493,3570,4824,1716,4981,3422,5640,2358,5134,3717,5561,3960,3982,4188,4669,4988,2884,3626,3136,3053]),(100206,[4974,5282,3852,3524,3857,4935,2509,3371,2515,4627,5115,2151,3556,3425,3561,1682,4277,4419,5348,2604,6940,1370,4654,4323,4251,3084]),(107674,[5632,3173,4372,4591,3738,6432,2451,5499,3195,1581,3678,4903,3899,4161,4155,3337,2225,3894,4921,3967,3816,6308,5440,1145,5547,5614]),(101488,[5259,4229,5536,4106,5553,3263,2982,6031,2390,4771,4042,4880,4777,3127,5459,6237,1828,3686,3793,2957,2871,2968,2595,3148,2281,2719])]
private def n6_9 : LNR := [(113066,[5294,4175,3790,4395,3587,4615,4615,4024,4016,4746,5037,5059,4575,4059,3221,4720,4343,4771,4656,4594,3813,4020,4409,5010,4334,3188]),(104566,[1675,4586,3888,4854,5174,4974,2377,2647,4354,3158,5214,2514,4304,5346,3575,6878,4572,5763,2717,2528,2398,4692,3964,3816,5376,3222]),(112500,[5369,3230,5199,4311,4326,2629,4126,5387,3417,4744,3688,1777,2331,4927,3375,5592,4296,4891,4638,4796,5543,5848,2659,6416,2728,6257]),(105417,[3625,4078,5658,4087,635,5055,5375,3875,3520,4591,4220,2869,6363,5796,4739,2471,2978,5315,2887,5826,3735,2409,2046,3114,4400,5750]),(109151,[2910,3480,6636,4167,4340,3608,5116,2400,5336,4892,4828,4136,3899,5136,3611,4557,4634,1639,5562,5062,3834,4267,6498,2224,2749,3630])]
private def n6_10 : LNR := [(109211,[5981,3964,3290,3900,3773,4651,4695,3138,4534,4838,4035,4587,3539,4086,3686,4800,4496,4672,3774,4121,3892,3975,4328,4453,4159,3844]),(116113,[3967,5857,4094,6570,4811,4137,6391,6008,4300,2743,5526,3961,2604,2543,4983,3690,5110,4824,2870,6350,4324,3244,5175,3539,4207,4285]),(118690,[4529,2705,5200,3962,5082,3620,3892,6512,3964,5781,4844,2234,3496,4860,2524,5209,4840,4896,4419,4752,6772,6606,2748,5638,4457,5148]),(99229,[1495,3910,1912,2994,2896,3633,3795,4984,3134,5473,2796,5147,4261,3000,2196,5398,4132,2995,3050,4700,4666,2890,5244,3624,4606,6298])]
private def n6_11 : LNR := [(110802,[5687,3810,3448,4422,3446,4795,4672,3460,4421,5080,4448,4807,3972,4672,3999,4695,4288,3999,3599,4295,4375,4553,4489,4221,4000,3149]),(100827,[1774,5175,4874,5401,3953,5175,1768,1913,3719,2406,3581,3487,2581,5041,4099,6268,4176,5098,2663,3184,3221,4958,3750,4809,5194,2559]),(103211,[4406,5329,3464,5174,3551,4100,2598,3479,2925,4371,5348,3205,4318,3564,3774,2108,5001,3358,6277,1662,6510,1947,4384,4861,4397,3100])]
private def n6_12 : LNR := [(109258,[5095,3547,3473,4258,3390,4666,4699,4215,5244,4450,4222,4089,3383,4777,4520,5322,4448,3600,3564,3857,3823,3671,4790,4173,3604,4378]),(103687,[3167,3302,6380,4428,2049,5163,6198,4503,2362,3192,3380,4960,4709,6637,4119,2051,5257,4432,3445,3469,2905,2467,1836,4684,3797,4795])]
private def n6_13 : LNR := [(111079,[5766,4052,3448,3800,3688,4823,4801,3954,4089,4273,4192,4748,4684,4277,3257,4838,4551,4355,4179,4640,3978,4153,4599,4843,3938,3153])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4126 442620776 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4126 442620776 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4126 442620776 cN6 5 9 = true := by decide
private def leafMasks : List Nat := [1159143,1157103,1153015,1155053,1159161,1159157,1160701]
private def b2n (b : Bool) : Nat := if b then 1 else 0
private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 \/ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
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
  if 1411 <= ssq && ssq <= 1422 then
    let scb := gridSumCube G
    if 11259 <= scb && scb <= 11342 then
      if gridClassifyH2 G == 2 && gridNoTwoEmpty G && gridFullDiff G then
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
          if detNat a b c d != 0 && oid < 7 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
            some rest
          else none
      else some ws
    else some ws
  else some ws
private def checkLeafABC (a b cLo cLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun c =>
    runRange (fun d =>
      runRange (fun e =>
        let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH2 (pt16 a)) (pt16 b)) (pt16 c)) (pt16 d)) (pt16 e)
        stepGridLeaf G
      ) (d + 1) (15 - d)
    ) (c + 1) (15 - c)
  ) cLo cLen ws).isSome
private def checkLeafAB (a bLo bLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun b =>
    runRange (fun c =>
      runRange (fun d =>
        runRange (fun e =>
          let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH2 (pt16 a)) (pt16 b)) (pt16 c)) (pt16 d)) (pt16 e)
          stepGridLeaf G
        ) (d + 1) (15 - d)
      ) (c + 1) (15 - c)
    ) (b + 1) (15 - b)
  ) bLo bLen ws).isSome
private def checkLeafA (aLo aLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun a =>
    runRange (fun b =>
      runRange (fun c =>
        runRange (fun d =>
          runRange (fun e =>
            let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH2 (pt16 a)) (pt16 b)) (pt16 c)) (pt16 d)) (pt16 e)
            stepGridLeaf G
          ) (d + 1) (15 - d)
        ) (c + 1) (15 - c)
      ) (b + 1) (15 - b)
    ) (a + 1) (15 - a)
  ) aLo aLen ws).isSome
private def lw_0 : List Nat := [21120,24129,28130,324930,20960,24130,32129,332930,20963,24035]
private def lw_1 : List Nat := [21122,21121,32036,32032,32037,84742,20965,82338,84738,20964,24128,82342,28133,36132]
private def lw_2 : List Nat := [21440,328930,28129,36130,21442,21441,24032,24037,24036,21123,82178,88578,21125]
private def lw_3 : List Nat := [28035,88582,82182,21124,32132,28128,36133]
private def lw_4 : List Nat := [22564,23041,81410,88614,22242,327042,92454,81250,22561,83110,23044,82630,21762,338562,21763,32131]
private def lw_5 : List Nat := [22243,28131]
private def lw_6 : List Nat := [24065,24066,22560,24064,22565,81414,88610,23844,325442,22245]
private def lw_7 : List Nat := [338466,24067,335522,24069,84706,32033]
private def lw_8 : List Nat := [24068,23043,326242,28034,335234,23845,96194,22240,22241,23842,92358]
private def lw_9 : List Nat := [83394]
private def lw_10 : List Nat := [21280,336930,32130,36129,22721,84774,81570,22724,82950,22884,21922,334722]
private def lw_11 : List Nat := [81090,96294,22881,22082,330882,82790,21923,24131,22083,36131]
private def lw_12 : List Nat := [20962,92422,21283,32035,82018,21285,92418,20961,36036,36037,36032,24133,21284,32128]
private def lw_13 : List Nat := [28132,82022]
private def lw_14 : List Nat := [32065,81574,84770,330466,32068,22723,32067,339362,333922,24034,339234]
private def lw_15 : List Nat := [32066,22880,23524,32064,22885,21925,333122]
private def lw_16 : List Nat := [32069,88514,23525,92386,36033,21920,21921,83714,23522]
private def lw_17 : List Nat := [96198]
private def lw_18 : List Nat := [21443,81858,96258,21445,21282,96262,21281,28037,28032,28036,36035,21444,24132,32133]
private def lw_19 : List Nat := [81862,36128]
private def lw_20 : List Nat := [28066,22720,334466,28069,28065,22725,28064,28067,327842,88546,24033]
private def lw_21 : List Nat := [23684,28068,22883,92354,23685]
private def lw_22 : List Nat := [81094,96290,329282,22085,330082,327234,36034,84678,22080,23682,83554]
private def lw_23 : List Nat := [22081]
private def lw_24 : List Nat := [326466,36068,22563,36066,23040,36069,23364,84674,23365]
private def lw_25 : List Nat := [36065,36067,331682,81254,92450,337762,331234,32034]
private def lw_26 : List Nat := [23045,36064,96226,28033,21765,336962,21760,83874,88518,23362,21761]
private def lw_27 : List Nat := []
private def lw_28 : List Nat := [32100,24099,32096,22722,32101]
private def lw_29 : List Nat := [24096,28099,23042,24101,24100,83878,23841,92390,82946,83398,82786,88550,23361,28098,32097,333698,23843]
private def lw_30 : List Nat := [22244,23360]
private def lw_31 : List Nat := [83718,82626,83558,23521,96230,84710,23681,83106,36100,36101,32099,36096,22562,24098,21924,337698,36097,23523]
private def lw_32 : List Nat := [23680]
private def lw_33 : List Nat := [28101,28096,36099,28100,22882,24097,325698,36098,23683,22084,23520,21764,329698,28097,23363,23840,32098]
private def lw_34 : List Nat := []
private theorem ok_leaf_0 : checkLeafABC 0 1 2 3 lw_0 = true := by decide
private theorem ok_leaf_1 : checkLeafABC 0 1 5 11 lw_1 = true := by decide
private theorem ok_leaf_2 : checkLeafABC 0 2 3 3 lw_2 = true := by decide
private theorem ok_leaf_3 : checkLeafABC 0 2 6 10 lw_3 = true := by decide
private theorem ok_leaf_4 : checkLeafABC 0 3 4 6 lw_4 = true := by decide
private theorem ok_leaf_5 : checkLeafABC 0 3 10 6 lw_5 = true := by decide
private theorem ok_leaf_6 : checkLeafAB 0 4 1 lw_6 = true := by decide
private theorem ok_leaf_7 : checkLeafAB 0 5 1 lw_7 = true := by decide
private theorem ok_leaf_8 : checkLeafAB 0 6 4 lw_8 = true := by decide
private theorem ok_leaf_9 : checkLeafAB 0 10 6 lw_9 = true := by decide
private theorem ok_leaf_10 : checkLeafABC 1 2 3 3 lw_10 = true := by decide
private theorem ok_leaf_11 : checkLeafABC 1 2 6 10 lw_11 = true := by decide
private theorem ok_leaf_12 : checkLeafABC 1 3 4 6 lw_12 = true := by decide
private theorem ok_leaf_13 : checkLeafABC 1 3 10 6 lw_13 = true := by decide
private theorem ok_leaf_14 : checkLeafAB 1 4 1 lw_14 = true := by decide
private theorem ok_leaf_15 : checkLeafAB 1 5 1 lw_15 = true := by decide
private theorem ok_leaf_16 : checkLeafAB 1 6 4 lw_16 = true := by decide
private theorem ok_leaf_17 : checkLeafAB 1 10 6 lw_17 = true := by decide
private theorem ok_leaf_18 : checkLeafABC 2 3 4 6 lw_18 = true := by decide
private theorem ok_leaf_19 : checkLeafABC 2 3 10 6 lw_19 = true := by decide
private theorem ok_leaf_20 : checkLeafAB 2 4 1 lw_20 = true := by decide
private theorem ok_leaf_21 : checkLeafAB 2 5 1 lw_21 = true := by decide
private theorem ok_leaf_22 : checkLeafAB 2 6 4 lw_22 = true := by decide
private theorem ok_leaf_23 : checkLeafAB 2 10 6 lw_23 = true := by decide
private theorem ok_leaf_24 : checkLeafAB 3 4 1 lw_24 = true := by decide
private theorem ok_leaf_25 : checkLeafAB 3 5 1 lw_25 = true := by decide
private theorem ok_leaf_26 : checkLeafAB 3 6 4 lw_26 = true := by decide
private theorem ok_leaf_27 : checkLeafAB 3 10 6 lw_27 = true := by decide
private theorem ok_leaf_28 : checkLeafAB 4 5 1 lw_28 = true := by decide
private theorem ok_leaf_29 : checkLeafAB 4 6 4 lw_29 = true := by decide
private theorem ok_leaf_30 : checkLeafAB 4 10 6 lw_30 = true := by decide
private theorem ok_leaf_31 : checkLeafAB 5 6 4 lw_31 = true := by decide
private theorem ok_leaf_32 : checkLeafAB 5 10 6 lw_32 = true := by decide
private theorem ok_leaf_33 : checkLeafA 6 2 lw_33 = true := by decide
private theorem ok_leaf_34 : checkLeafA 8 8 lw_34 = true := by decide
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 7)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2363 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 2704 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 1905 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 20995 32 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 4111 32 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 10719 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 4126 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 7 => omega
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 1411 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1422)
    (hclo : 11259 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11342)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2 →
      1411 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422 →
      11259 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11342 →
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
  have hφ_cls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2 := by
    rw [hφ_supp, gridClassifyH2_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1411 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 11259 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11342 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 7, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 1411 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1422)
    (hclo : 11259 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11342)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1411 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1422) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11259 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11342) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hclo, hchi⟩
  have hc3 : ((gridClassifyH2 (gridOfSet S) == 2) && gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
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
private def setBaseH2 : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 \/ x 1 = 0
private lemma gridOfSet_setBaseH2 : gridOfSet setBaseH2 = baseH2 := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseH2 ↔ a = 0 \/ b = 0 := fun a b => by
    simp [setBaseH2, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet baseH2; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseH2 : setBaseH2.card = 9 := by decide
private lemma gridOfSet_eq_baseH2_plus_rest (S : Finset F2) (hsub : setBaseH2 ⊆ S) :
    ∃ rest : List Nat, rest.Pairwise (· < ·) /\ (∀ p ∈ rest, p < 16) ∧
      rest.length + 9 = S.card ∧
      rest.foldl (fun g i => gridSet g (pt16 i)) baseH2 = gridOfSet S := by
  let R := S \ setBaseH2
  have hR_card : R.card + 9 = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hsub; rwa [card_setBaseH2] at this
  let toI : F2 -> Nat := fun x => ((x 0).val - 1) * 4 + ((x 1).val - 1)
  have hR_nz : ∀ x ∈ R, x 0 ≠ 0 /\ x 1 ≠ 0 := by
    intro x hx
    have hnot : x ∉ setBaseH2 := (Finset.mem_sdiff.mp hx).2
    simp only [setBaseH2, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    exact hnot
  have htoI_lt : ∀ x ∈ R, toI x < 16 := by
    intro x hx; rcases hR_nz x hx with ⟨h0, h1⟩
    have hv0 : 0 < (x 0).val /\ (x 0).val < 5 := ⟨Nat.pos_of_ne_zero (fun h => h0 (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)), ZMod.val_lt _⟩
    have hv1 : 0 < (x 1).val /\ (x 1).val < 5 := ⟨Nat.pos_of_ne_zero (fun h => h1 (by rw [← ZMod.natCast_zmod_val (x 1), h]; rfl)), ZMod.val_lt _⟩
    dsimp only [toI]; omega
  have hpt16_toI : ∀ x ∈ R, f2OfNat (pt16 (toI x)) = x := by
    intro x hx; rcases hR_nz x hx with ⟨h0, h1⟩
    have hv0 : 0 < (x 0).val /\ (x 0).val < 5 := ⟨Nat.pos_of_ne_zero (fun h => h0 (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)), ZMod.val_lt _⟩
    have hv1 : 0 < (x 1).val /\ (x 1).val < 5 := ⟨Nat.pos_of_ne_zero (fun h => h1 (by rw [← ZMod.natCast_zmod_val (x 1), h]; rfl)), ZMod.val_lt _⟩
    have hpt : pt16 (toI x) = (x 0).val * 5 + (x 1).val := by dsimp only [pt16, toI]; omega
    rw [hpt]; funext i; fin_cases i
    . change (((((x 0).val * 5 + (x 1).val) / 5 : Nat) : ZMod 5)) = x 0
      rw [show ((x 0).val * 5 + (x 1).val) / 5 = (x 0).val by omega, ZMod.natCast_zmod_val]
    . change (((((x 0).val * 5 + (x 1).val) % 5 : Nat) : ZMod 5)) = x 1
      rw [show ((x 0).val * 5 + (x 1).val) % 5 = (x 1).val by omega, ZMod.natCast_zmod_val]
  have htoI_inj : Set.InjOn toI R := by
    intro x hx y hy heq
    have := congrArg (fun k => f2OfNat (pt16 k)) heq
    rwa [hpt16_toI x hx, hpt16_toI y hy] at this
  let N := R.image toI
  let rest := N.sort (· <= ·)
  have hmem_rest : ∀ i, i ∈ rest ↔ i ∈ N := fun i => Finset.mem_sort (· <= ·)
  have hpw : rest.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort N (· <= ·)
    have hnd := Finset.sort_nodup N (· <= ·)
    exact hle.imp₂ (fun _ _ h1 h2 => lt_of_le_of_ne h1 h2) hnd
  have hbd : ∀ i ∈ rest, i < 16 := by
    intro i hi; rcases Finset.mem_image.mp ((hmem_rest i).mp hi) with ⟨x, hx, rfl⟩; exact htoI_lt x hx
  have hlen : rest.length + 9 = S.card := by
    rw [Finset.length_sort, Finset.card_image_of_injOn htoI_inj]; exact hR_card
  have hfold : ∀ (l : List Nat) (T : Finset F2), (∀ i ∈ l, i < 16) →
      l.foldl (fun g i => gridSet g (pt16 i)) (gridOfSet T) =
        gridOfSet (T ∪ (l.map fun i => f2OfNat (pt16 i)).toFinset) := by
    intro l; induction l with
    | nil => intro T _; simp
    | cons a l ih =>
      intro T hl
      simp only [List.foldl_cons, List.map_cons, List.toFinset_cons]
      have ha16 : a < 16 := hl a (List.mem_cons_self ..)
      have hpt25 : pt16 a < 25 := by dsimp only [pt16]; omega
      rw [gridSet_ofSet T (pt16 a) hpt25, ih (insert (f2OfNat (pt16 a)) T) (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
      congr 1; ext x; simp
  refine ⟨rest, hpw, hbd, hlen, ?_⟩
  rw [← gridOfSet_setBaseH2, hfold rest setBaseH2 hbd]
  congr 1; ext x
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  . rintro (hb | ⟨i, hi, rfl⟩)
    . exact hsub hb
    . rcases Finset.mem_image.mp ((hmem_rest i).mp hi) with ⟨y, hy, rfl⟩
      rw [hpt16_toI y hy]; exact (Finset.mem_sdiff.mp hy).1
  . intro hx
    by_cases hb : x ∈ setBaseH2
    . exact Or.inl hb
    . right; have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hx, hb⟩
      exact ⟨toI x, (hmem_rest _).mpr (Finset.mem_image.mpr ⟨x, hxR, rfl⟩), hpt16_toI x hxR⟩
private lemma disp_H2 (φ : F2 -> ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hDf : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2)
    (hssq_lo : 1411 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422)
    (hscb_lo : 11259 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11342)
    (hsub : setBaseH2 ⊆ Finset.univ.filter fun x : F2 => φ x ≠ 0) :
    (49 / 625 : ℝ) <= purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  rcases gridOfSet_eq_baseH2_plus_rest Sf hsub with ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [h14f] at hlen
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
    simp only [List.foldl_cons, List.foldl_nil] at hgrid
    have hrunABC : ∀ aa bb cLo cLen ws, checkLeafABC aa bb cLo cLen ws = true -> a = aa -> b = bb -> cLo <= c -> c < cLo + cLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bb cLo cLen ws hchk hae hbe hc1 hc2; subst hae hbe
      unfold checkLeafABC at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ cLo cLen ws ws' hsome c hc1 hc2 with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (15 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (15 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hrunAB : ∀ aa bLo bLen ws, checkLeafAB aa bLo bLen ws = true -> a = aa -> bLo <= b -> b < bLo + bLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bLo bLen ws hchk hae hb1 hb2; subst hae
      unfold checkLeafAB at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ bLo bLen ws ws' hsome b hb1 hb2 with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (15 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (15 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (15 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hrunA : ∀ aLo aLen ws, checkLeafA aLo aLen ws = true -> aLo <= a -> a < aLo + aLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aLo aLen ws hchk ha1 ha2
      unfold checkLeafA at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
      rcases runRange_elim _ (a + 1) (15 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (15 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (15 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (15 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hex : ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      if ha_0 : a = 0 then
        if hb_1 : b = 1 then
          if hc_0 : c < 5 then
            exact hrunABC 0 1 2 3 lw_0 ok_leaf_0 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 0 1 5 11 lw_1 ok_leaf_1 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_2 : b = 2 then
          if hc_2 : c < 6 then
            exact hrunABC 0 2 3 3 lw_2 ok_leaf_2 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 0 2 6 10 lw_3 ok_leaf_3 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_3 : b = 3 then
          if hc_4 : c < 10 then
            exact hrunABC 0 3 4 6 lw_4 ok_leaf_4 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 0 3 10 6 lw_5 ok_leaf_5 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_6 : b < 5 then
          exact hrunAB 0 4 1 lw_6 ok_leaf_6 (by omega) (by omega) (by omega)
        else
        if hb_7 : b < 6 then
          exact hrunAB 0 5 1 lw_7 ok_leaf_7 (by omega) (by omega) (by omega)
        else
        if hb_8 : b < 10 then
          exact hrunAB 0 6 4 lw_8 ok_leaf_8 (by omega) (by omega) (by omega)
        else
        exact hrunAB 0 10 6 lw_9 ok_leaf_9 (by omega) (by omega) (by omega)
      else
      if ha_1 : a = 1 then
        if hb_2 : b = 2 then
          if hc_10 : c < 6 then
            exact hrunABC 1 2 3 3 lw_10 ok_leaf_10 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 1 2 6 10 lw_11 ok_leaf_11 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_3 : b = 3 then
          if hc_12 : c < 10 then
            exact hrunABC 1 3 4 6 lw_12 ok_leaf_12 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 1 3 10 6 lw_13 ok_leaf_13 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b < 5 then
          exact hrunAB 1 4 1 lw_14 ok_leaf_14 (by omega) (by omega) (by omega)
        else
        if hb_15 : b < 6 then
          exact hrunAB 1 5 1 lw_15 ok_leaf_15 (by omega) (by omega) (by omega)
        else
        if hb_16 : b < 10 then
          exact hrunAB 1 6 4 lw_16 ok_leaf_16 (by omega) (by omega) (by omega)
        else
        exact hrunAB 1 10 6 lw_17 ok_leaf_17 (by omega) (by omega) (by omega)
      else
      if ha_2 : a = 2 then
        if hb_3 : b = 3 then
          if hc_18 : c < 10 then
            exact hrunABC 2 3 4 6 lw_18 ok_leaf_18 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 2 3 10 6 lw_19 ok_leaf_19 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_20 : b < 5 then
          exact hrunAB 2 4 1 lw_20 ok_leaf_20 (by omega) (by omega) (by omega)
        else
        if hb_21 : b < 6 then
          exact hrunAB 2 5 1 lw_21 ok_leaf_21 (by omega) (by omega) (by omega)
        else
        if hb_22 : b < 10 then
          exact hrunAB 2 6 4 lw_22 ok_leaf_22 (by omega) (by omega) (by omega)
        else
        exact hrunAB 2 10 6 lw_23 ok_leaf_23 (by omega) (by omega) (by omega)
      else
      if ha_3 : a = 3 then
        if hb_24 : b < 5 then
          exact hrunAB 3 4 1 lw_24 ok_leaf_24 (by omega) (by omega) (by omega)
        else
        if hb_25 : b < 6 then
          exact hrunAB 3 5 1 lw_25 ok_leaf_25 (by omega) (by omega) (by omega)
        else
        if hb_26 : b < 10 then
          exact hrunAB 3 6 4 lw_26 ok_leaf_26 (by omega) (by omega) (by omega)
        else
        exact hrunAB 3 10 6 lw_27 ok_leaf_27 (by omega) (by omega) (by omega)
      else
      if ha_4 : a = 4 then
        if hb_28 : b < 6 then
          exact hrunAB 4 5 1 lw_28 ok_leaf_28 (by omega) (by omega) (by omega)
        else
        if hb_29 : b < 10 then
          exact hrunAB 4 6 4 lw_29 ok_leaf_29 (by omega) (by omega) (by omega)
        else
        exact hrunAB 4 10 6 lw_30 ok_leaf_30 (by omega) (by omega) (by omega)
      else
      if ha_5 : a = 5 then
        if hb_31 : b < 10 then
          exact hrunAB 5 6 4 lw_31 ok_leaf_31 (by omega) (by omega) (by omega)
        else
        exact hrunAB 5 10 6 lw_32 ok_leaf_32 (by omega) (by omega) (by omega)
      else
      if ha_33 : a < 8 then
        exact hrunA 6 2 lw_33 ok_leaf_33 (by omega) (by omega)
      else
      exact hrunA 8 8 lw_34 ok_leaf_34 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGridLeaf φ hφ h14f hDf hN2f hclsf hssq_lo hssq_hi hscb_lo hscb_hi w1 w2 hst
  . omega
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnopar5 hint5 hSsqLo hSsqHi hScbLo hScbHi
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases hint5 with ⟨a1, b1, r1, a2, b2, r2, hdet, hc1_raw, hc2_raw⟩
  have hcls : gridClassifyH2 (gridOfSet S0) = 2 := by
    have hno2f : gridAny2Fives (gridOfSet S0) = false := by
      have hle1 : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card <= 1 := by
        intro d hd; by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨ra, hra⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
            0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).erase ra).card) with ⟨rb, hrb⟩
        rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
        have ha5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = ra).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2
        have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rb).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
        have hle4 := hnopar5 d.1 d.2 ra rb (dirListF2_ne_zero d hd) hrba ha5
        omega
      exact gridAny2Fives_false_of_le1 S0 hle1
    have hab1 : a1 ≠ 0 \/ b1 ≠ 0 := by by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
    have hab2 : a2 ≠ 0 \/ b2 ≠ 0 := by by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
    rcases normalize_dir a1 b1 hab1 with ⟨s1, hs1, hd1⟩
    rcases normalize_dir a2 b2 hab2 with ⟨s2, hs2, hd2⟩
    have hd12 : (s1 * a1, s1 * b1) ≠ (s2 * a2, s2 * b2) := by
      intro heq; rcases Prod.mk.inj heq with ⟨ha, hb⟩
      have h0 : s1 * s2 * (a1 * b2 - b1 * a2) = 0 := by linear_combination s2 * b2 * ha - s2 * a2 * hb
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact mul_ne_zero (mul_ne_zero hs1 hs2) hdet h0
    have hlc_eq1 : lineCount S0 (s1 * a1) (s1 * b1) (s1 * r1) = 5 := by
      rw [lineCount_scale S0 s1 a1 b1 r1 hs1]; simpa only [S0, lineCount_filter_eq] using hc1_raw
    have hlc_eq2 : lineCount S0 (s2 * a2) (s2 * b2) (s2 * r2) = 5 := by
      rw [lineCount_scale S0 s2 a2 b2 r2 hs2]; simpa only [S0, lineCount_filter_eq] using hc2_raw
    have hc5_1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s1 * a1) (s1 * b1) r = 5).card = 1 := by
      have hle1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s1 * a1) (s1 * b1) r = 5).card <= 1 := by
        by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s1 * a1) (s1 * b1) r = 5).card) with ⟨ra, hra⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
            0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s1 * a1) (s1 * b1) r = 5).erase ra).card) with ⟨rb, hrb⟩
        rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
        have hle4 := hnopar5 (s1 * a1) (s1 * b1) ra rb (dirListF2_ne_zero _ hd1) hrba
          (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
        have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (s1 * a1) * x 0 + (s1 * b1) * x 1 = rb).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
        omega
      have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s1 * a1) (s1 * b1) r = 5).card :=
        Finset.card_pos.mpr ⟨s1 * r1, by simp [hlc_eq1]⟩
      omega
    have hc5_2 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s2 * a2) (s2 * b2) r = 5).card = 1 := by
      have hle1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s2 * a2) (s2 * b2) r = 5).card <= 1 := by
        by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s2 * a2) (s2 * b2) r = 5).card) with ⟨ra, hra⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
            0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s2 * a2) (s2 * b2) r = 5).erase ra).card) with ⟨rb, hrb⟩
        rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
        have hle4 := hnopar5 (s2 * a2) (s2 * b2) ra rb (dirListF2_ne_zero _ hd2) hrba
          (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
        have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (s2 * a2) * x 0 + (s2 * b2) * x 1 = rb).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
        omega
      have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (s2 * a2) (s2 * b2) r = 5).card :=
        Finset.card_pos.mpr ⟨s2 * r2, by simp [hlc_eq2]⟩
      omega
    have hn5 : 2 <= gridN5 (gridOfSet S0) := by
      rw [gridN5_ofSet]
      have hsub2 : ({(s1 * a1, s1 * b1), (s2 * a2, s2 * b2)} : Finset (ZMod 5 × ZMod 5)) ⊆
          ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter
            fun d => (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card = 1 := by
        intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        . exact Finset.mem_filter.mpr ⟨by simpa [dirListF2] using hd1, hc5_1⟩
        . exact Finset.mem_filter.mpr ⟨by simpa [dirListF2] using hd2, hc5_2⟩
      have h2 := Finset.card_le_card hsub2
      rwa [Finset.card_pair hd12] at h2
    unfold gridClassifyH2; rw [hno2f]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hne0 : (gridN5 (gridOfSet S0) == 0) = false := beq_false_of_ne (by omega)
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte, if_pos hn5]
  have hssq_lo : 1411 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1422 := by rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 11259 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11342 := by rw [gridSumCube_ofSet]; exact hScbHi
  refine purity_of_affImage_14_h2 ψ hψ a1 b1 a2 b2 (-r1) (-r2) hdet h14 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow0 : ∀ y : ZMod 5, pair 0 y ∈ S1 := by
    have hcard5 : (S1.filter fun x : F2 => x 0 = 0).card = 5 := by
      have hsub5 : (S0.filter fun z : F2 => a1 * z 0 + b1 * z 1 = r1).image (affMap a1 b1 a2 b2 (-r1) (-r2)) ⊆
          (S1.filter fun x : F2 => x 0 = 0) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_filter.mp hz with ⟨hzS, hzl⟩
        refine Finset.mem_filter.mpr ⟨by dsimp only [S1]; rw [hS1_eq]; exact Finset.mem_image.mpr ⟨z, hzS, rfl⟩, ?_⟩
        change a1 * z 0 + b1 * z 1 + (-r1) = 0; linear_combination hzl
      have hle := Finset.card_le_card hsub5
      have hinj1 : Function.Injective (affMap a1 b1 a2 b2 (-r1) (-r2)) := (affEquiv a1 b1 a2 b2 (-r1) (-r2) hdet).injective
      rw [Finset.card_image_of_injective _ hinj1] at hle
      have h5 : (S0.filter fun z : F2 => a1 * z 0 + b1 * z 1 = r1).card = 5 := by
        simpa only [S0, Finset.filter_filter] using hc1_raw
      have hle_univ : (S1.filter fun x : F2 => x 0 = 0).card <= 5 := by
        have hsub' : (S1.filter fun x : F2 => x 0 = 0) ⊆ Finset.univ.filter fun x : F2 => x 0 = 0 :=
          fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        exact (Finset.card_le_card hsub').trans_eq (by decide)
      omega
    have heq_row : (S1.filter fun x : F2 => x 0 = 0) = (Finset.univ.filter fun x : F2 => x 0 = 0) :=
      Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (by rw [hcard5]; decide)
    intro y; have hm : pair 0 y ∈ S1.filter fun x : F2 => x 0 = 0 := by rw [heq_row]; simp [pair_zero_apply]
    exact (Finset.mem_filter.mp hm).1
  have hcol0 : ∀ x : ZMod 5, pair x 0 ∈ S1 := by
    have hcard5 : (S1.filter fun z : F2 => z 1 = 0).card = 5 := by
      have hsub5 : (S0.filter fun z : F2 => a2 * z 0 + b2 * z 1 = r2).image (affMap a1 b1 a2 b2 (-r1) (-r2)) ⊆
          (S1.filter fun z : F2 => z 1 = 0) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_filter.mp hz with ⟨hzS, hzl⟩
        refine Finset.mem_filter.mpr ⟨by dsimp only [S1]; rw [hS1_eq]; exact Finset.mem_image.mpr ⟨z, hzS, rfl⟩, ?_⟩
        change a2 * z 0 + b2 * z 1 + (-r2) = 0; linear_combination hzl
      have hle := Finset.card_le_card hsub5
      have hinj1 : Function.Injective (affMap a1 b1 a2 b2 (-r1) (-r2)) := (affEquiv a1 b1 a2 b2 (-r1) (-r2) hdet).injective
      rw [Finset.card_image_of_injective _ hinj1] at hle
      have h5 : (S0.filter fun z : F2 => a2 * z 0 + b2 * z 1 = r2).card = 5 := by
        simpa only [S0, Finset.filter_filter] using hc2_raw
      have hle_univ : (S1.filter fun z : F2 => z 1 = 0).card <= 5 := by
        have hsub' : (S1.filter fun z : F2 => z 1 = 0) ⊆ Finset.univ.filter fun z : F2 => z 1 = 0 :=
          fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        exact (Finset.card_le_card hsub').trans_eq (by decide)
      omega
    have heq_col : (S1.filter fun z : F2 => z 1 = 0) = (Finset.univ.filter fun z : F2 => z 1 = 0) :=
      Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (by rw [hcard5]; decide)
    intro x; have hm : pair x 0 ∈ S1.filter fun z : F2 => z 1 = 0 := by rw [heq_col]; simp [pair_one_apply]
    exact (Finset.mem_filter.mp hm).1
  have hsub1 : setBaseH2 ⊆ S1 := by
    intro x hx; simp only [setBaseH2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with hx0 | hx1
    . rw [← pair_eta x, hx0]; exact hrow0 (x 1)
    . rw [← pair_eta x, hx1]; exact hcol0 (x 0)
  exact disp_H2 ψ1 hψ1 h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 hsub1
end Support14H2B2S3T2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  Support14H2B2S3T2Proof.solution_aux
