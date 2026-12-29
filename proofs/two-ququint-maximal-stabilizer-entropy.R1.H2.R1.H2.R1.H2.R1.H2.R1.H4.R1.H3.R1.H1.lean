import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
namespace Support14H2B4S3T1Proof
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
private def baseH4 : Grid5 :=
  ((true,true,true,true,true), (true,true,true,false,false), rowEmpty, rowEmpty, rowEmpty)
private abbrev LNR := List (Nat × List Nat)
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,3,4,5,7,8,9,10,11,13,15,16,20]
private def cSh0 : LNN := [[11,0,1,0,2,4,5,6,7,8,10,7,11,2],[0,11,1,1,6,3,4,5,11,7,9,8,7,3],[1,1,11,0,4,6,2,3,9,10,7,10,9,5],[0,1,0,11,3,5,6,2,8,9,11,11,10,6],[2,6,4,3,11,1,1,0,2,3,5,7,8,7],[4,3,6,5,1,11,0,1,5,6,3,10,11,9],[5,4,2,6,1,0,11,0,4,5,2,9,10,10],[6,5,3,2,0,1,0,11,3,4,6,8,9,11],[7,11,9,8,2,5,4,3,11,0,1,2,3,7],[8,7,10,9,3,6,5,4,0,11,1,6,2,11],[10,9,7,11,5,3,2,6,1,1,11,4,5,9],[7,8,10,11,7,10,9,8,2,6,4,11,0,2],[11,7,9,10,8,11,10,9,3,2,5,0,11,6],[2,3,5,6,7,9,10,11,7,11,9,2,6,11]]
private def cU0 : LU1 := [[(3,11,12,20000),(3,11,12,20000),(2,9,10,20000),(2,9,10,20000),(5,10,11,20000),(5,10,11,20000),(7,9,11,20000),(7,9,11,20000),(2,10,11,20000),(2,10,11,20000),(7,9,11,20000),(7,9,11,20000),(2,9,10,20000),(2,9,10,20000),(5,10,11,20000),(2,10,11,20000),(2,10,11,20000),(5,10,11,20000),(3,11,12,20000),(3,11,12,20000)],[(3,8,10,20000),(3,8,10,20000),(6,6,8,20000),(6,10,11,20000),(6,10,11,20000),(6,6,8,20000),(7,11,11,20000),(3,8,11,20000),(3,8,11,20000),(7,11,11,20000),(6,10,11,20000),(6,10,11,20000),(3,8,10,20000),(3,8,10,20000),(3,8,11,20000),(3,8,11,20000)],[(4,7,9,20000),(4,7,9,20000),(4,7,9,20000),(4,10,11,20000),(4,10,11,20000),(4,7,9,20000),(4,10,13,20000),(4,10,13,20000),(4,10,11,20000),(4,10,13,20000),(4,10,13,20000),(4,10,11,20000)],[(4,8,12,20000),(4,8,12,20000),(5,10,12,20000),(5,10,12,20000),(4,8,12,20000),(4,8,12,20000),(5,10,12,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(706079,[19337,15505,17801,19479,16697,18068,18639,17700,17797,14334,17620,18837,21638,22353,24965,16285,18796,16050,15109,19188,17751,13111,14619,17946,21178,16070,13564,17985,19568,18020,15809,14833,18675,18040,18609,13770,16131,17203,16311,20688]),(684600,[25905,22510,14421,17111,8988,16866,14066,20580,15801,27303,25365,11209,19756,9859,19351,12051,18820,12644,30681,11987,7783,9574,23882,18798,5218,16251,19168,16823,15411,18291,17621,19323,23470,14258,17362,12733,11964,21850,15215,24331]),(785493,[16354,32103,21531,18266,21579,16330,18103,17432,15881,17853,7337,14605,13424,17997,21343,20677,20015,16332,23105,23146,29816,20203,25522,26000,22890,11667,14444,8834,23793,15713,23542,19364,13963,18334,22824,20125,27214,16705,20029,31098]),(667483,[25859,23137,20572,18248,5776,15123,12340,16411,9649,22359,28422,12698,19561,16475,13363,13459,14440,20051,31991,15943,10537,16123,17444,16422,9298,7577,20681,16460,15781,21551,20425,17909,19473,17117,15232,14369,7239,8063,18004,21901]),(716688,[15061,16084,23561,21934,20334,22806,27926,13128,20453,27937,12007,22622,11975,24136,10865,15622,12819,24253,10988,21205,16653,15059,17404,21952,15853,22549,11154,14618,8092,22064,16662,30001,19283,9207,7747,18649,11643,23637,13081,25664]),(776337,[11336,22902,24392,19208,13101,16019,20236,10098,26898,7250,21643,25800,21349,18974,21645,27666,11619,14203,29455,25684,11842,25357,19405,17820,14364,24848,18765,25678,19044,17308,16785,16307,20723,21593,18764,24603,19007,23048,12002,19596]),(735291,[18968,17898,22261,24132,10881,19477,10832,26449,23275,25935,18759,18052,19318,17964,19928,28522,23722,18273,13373,25689,25540,23075,8054,14639,12142,9955,26498,13535,7789,26216,16146,17375,16502,17647,20167,14305,25457,17817,9596,9128]),(661470,[7842,19677,11487,13638,24195,10686,20884,23713,15067,17075,6435,23327,28510,19988,17335,13111,19721,19166,27134,7452,18046,10535,17675,10929,15557,13545,16049,21166,13997,16027,22298,14288,11491,7424,14880,27082,23101,18648,16525,5764]),(753467,[28191,22464,16559,7257,14291,14688,15764,18873,17418,23058,17627,23442,16989,13235,24241,15307,21790,16715,16298,16074,15123,31920,14895,25678,28907,24742,16774,21264,21342,20994,15742,17494,9370,20449,14833,14547,11987,31189,26693,9243]),(750998,[21576,5860,24069,20817,25417,21614,8763,17982,18905,27622,12047,21251,19704,19944,13512,22752,7793,22271,18951,21074,8129,16062,14785,16370,14604,16212,13423,21628,24897,17830,24697,14505,21336,26180,19269,15624,28099,17171,32742,15511]),(765591,[18100,15071,12495,8796,28451,14833,25786,12756,25015,19400,25174,13862,31356,22233,8737,23064,19747,18415,5349,20586,16750,16521,27358,25770,19524,14054,27886,19339,20487,19943,27023,19517,18840,14314,31372,18416,10343,14544,16144,18220]),(729688,[19126,27459,14643,9990,19776,21234,13409,18240,11587,26399,24700,26717,14861,16916,21436,16772,12022,16365,16492,9985,18346,30348,7164,25106,30146,28623,18782,17755,24188,16641,16891,16501,14334,18379,15814,11716,13125,17948,19359,10393]),(702395,[22479,17042,5070,22380,12048,17037,14073,18454,14900,10072,18923,17339,9053,13775,15395,19641,18675,14568,8710,22152,18866,16830,23402,13160,26369,22253,19299,16392,23200,16585,15236,20024,30410,13042,12867,33001,20046,9801,24161,15665]),(681905,[20215,15610,25713,24402,19225,18642,27354,14681,17260,18683,15390,19999,13208,12667,9727,12613,5827,23570,10585,19737,22981,13322,25190,22828,17946,24903,8765,14645,10636,18323,21748,21357,18594,15424,3393,18331,10551,20562,8210,19088])]
private def n0_1 : LNR := [(693727,[16047,16261,20435,15576,18192,17126,17981,16678,14902,14476,17876,13887,16138,17581,23896,19277,20113,20048,16047,21724,17103,14229,13788,15422,16359,22127,16638,14600,21343,16012,18343,17779,17476,15915,18980,14313,18366,18397,15851,16425]),(801943,[18591,30409,24324,18661,21248,18814,20358,17428,4628,18908,19368,24337,18167,17134,26157,18962,22637,16009,19905,21202,28516,13887,20295,28255,23466,9398,15870,10496,19111,17175,21411,15603,18780,23175,18925,24142,24942,15651,24218,31380]),(764308,[22247,23001,24373,17896,20257,14095,14058,11688,13342,15289,11056,18138,14000,18630,21056,12784,19210,12545,24002,19581,34048,17022,24275,27893,22242,11004,18375,9256,20291,19827,22159,9753,22237,19081,20267,21068,27944,25197,16799,28322]),(675154,[11103,21849,10197,15360,18006,17030,23951,12610,11386,17584,8738,17192,29007,21892,16591,15829,22333,21236,23910,3912,14882,14657,21454,9858,20276,18186,21249,19032,13250,15983,22280,12551,11632,15536,10878,24276,29747,15646,15797,8268]),(785903,[13678,17199,26140,28644,20374,22322,20915,19240,28651,25505,22545,11515,20227,13990,17815,15593,28620,20002,24046,13580,26807,20350,20433,10387,23390,20669,12719,14678,26290,19587,10569,20443,16501,29667,19205,21466,13443,16617,18423,13658]),(763620,[6704,23469,21626,18316,14373,13539,22411,11328,30973,11883,17700,22900,19655,20203,24045,27927,6873,12525,27090,25642,15189,23999,17988,17177,16705,25328,23523,31626,15321,11208,14936,14512,21422,18806,20144,21466,15271,19632,16646,23539]),(757509,[18200,22784,21906,22781,8653,24459,11818,23994,15737,22248,13411,22271,22406,24213,15313,23113,22949,19845,12411,29332,22590,18176,17795,23113,9208,18092,27968,20767,9414,28346,10302,25182,16855,17893,15746,15457,26458,16608,10543,9152]),(707663,[17352,13902,8796,30282,10011,9607,15445,21219,17824,14567,14329,22192,5940,14623,19243,19172,20287,17815,7220,12219,12354,22232,22472,14535,22151,19688,21176,13187,20095,18448,23651,21771,32994,12068,23036,28381,16567,13639,22194,14979]),(707763,[23357,26934,15553,7640,12208,19359,13366,12125,19287,22102,13545,23830,18199,16060,22156,11208,16812,20457,13482,15635,14602,25061,10075,25495,26256,21421,15011,19609,14978,17597,10527,17018,8807,17846,21698,14316,14527,23444,30896,15264]),(709469,[27231,12591,17207,21099,21423,23896,29042,30484,10049,10413,19402,16814,13302,19088,9042,14683,10808,17640,20414,13901,14380,27226,14119,13139,16158,18409,14836,23524,19204,14658,7848,15330,10217,16176,30039,16461,23786,16364,11079,27987]),(708718,[20553,5901,20448,14447,26773,18214,12264,17440,22125,24027,15921,19404,20330,16510,12033,22009,9500,14134,16196,23693,6665,16260,13900,16939,17526,8664,6451,19184,22464,18042,18999,18954,28407,26415,12066,13503,32506,13433,28687,17731]),(690089,[24751,20184,19701,5691,12359,17532,11961,21905,18290,18832,16019,23444,16687,17576,25317,13196,11748,15541,14958,13763,15702,25367,14281,27581,26693,16773,14230,17864,18492,18630,14160,16291,7459,21988,21225,19258,5442,22097,22530,4571]),(776472,[7500,15120,22654,23420,18456,23459,14154,24986,28396,20431,25691,8815,18325,18971,12235,13385,25858,22942,22183,10676,30070,16811,18286,17438,19704,27466,18004,17081,25830,21272,11292,17151,18687,25587,16207,20706,14296,18465,27268,17194])]
private def n0_2 : LNR := [(717594,[20182,17896,22475,15039,17458,16439,13087,16212,17339,12847,17626,16826,19821,22180,21605,17220,20818,17622,19736,18033,18826,13762,16841,16468,18500,19550,14537,23097,19115,18739,16387,21715,19296,16343,21062,15288,16601,16615,16659,17732]),(655966,[19282,20696,10845,17757,6114,16806,15941,19715,10895,24817,21934,6835,21053,15076,23068,12467,15330,18968,23637,17414,6221,16238,21620,17667,7078,12505,20333,11235,22640,20124,20389,14873,21161,23948,16908,13953,3758,14700,9744,22221]),(771302,[6614,24819,24838,24985,10352,15005,25774,11728,28204,12600,24588,23101,15920,15532,24075,28390,12275,16220,26997,21234,9752,24332,15793,19581,19078,17660,19749,29989,17468,16672,19552,13327,19755,13760,18331,26004,21123,23177,13556,19392]),(705732,[10114,13149,10198,15720,22097,11228,18762,17938,13099,16272,10802,24379,32753,21563,18513,13888,20700,26462,25321,10104,18303,19447,16232,9885,14559,12950,22269,18942,14119,19072,21624,22001,12884,17626,8787,25283,25249,20765,20810,11863]),(691954,[23582,19473,28377,13538,22784,26207,25351,14158,22295,17897,11347,18892,15943,19697,14703,19655,10408,31959,8582,14921,20592,20060,20071,13724,9041,19905,8984,8512,12230,18821,17324,16707,24083,9072,10701,20075,9976,20920,10283,21104]),(768392,[3940,13463,24536,22599,21068,29730,15950,21253,30663,22349,25867,13219,21149,18861,17368,2936,26438,14416,22795,13360,23665,23788,19571,14939,19558,23906,16523,9716,19171,22005,13755,19853,23838,25980,19716,19673,15493,18641,21526,15115]),(714426,[22507,8139,18247,15818,23655,21447,29777,25645,10882,16326,22352,16002,9584,13622,20055,14865,14202,13973,15975,18802,15520,21931,11657,11753,14447,17147,22368,27489,15820,13126,12985,21818,5453,19856,26584,20883,21510,14726,18120,29358]),(740223,[23380,12162,13040,18810,26802,11356,25672,10443,22369,18515,20341,14915,28373,22479,4275,24269,24947,11561,11962,14037,15243,20997,20741,28947,23799,11741,24276,17657,20128,25797,22283,17538,18457,16174,27261,15347,10571,12931,13107,17520]),(711662,[20209,22996,20181,11752,16655,10291,6339,16851,14361,30787,16643,25143,13477,16911,16874,12840,13995,24930,11273,19009,11355,24582,12594,28005,25306,32269,14284,17928,19379,21185,17357,9338,5180,16585,22595,17862,15998,24338,23053,10952]),(750958,[21892,14691,8567,15715,25854,18784,21596,13132,22877,15978,22984,8454,26596,22803,11070,25891,24607,10973,7231,17274,23231,18656,17435,27729,16553,20652,23993,25005,18604,18268,33675,12375,16751,17845,19789,17811,11498,15221,18028,20870]),(707339,[22392,11783,11431,17129,25874,21227,24150,22093,15323,14984,24643,17001,5553,16193,15169,10798,14704,20033,17467,20954,17789,22817,23239,16101,12844,15405,20237,28929,19170,11490,7617,21236,6143,21923,24879,16554,25872,13902,11443,20848]),(696487,[18790,20992,18560,18223,10141,22664,10244,27706,20197,17820,13823,23164,11242,15580,11423,27984,21983,11177,14412,21804,28553,16288,12231,12637,16667,15335,28108,17173,10184,21729,19028,16180,14490,20551,14669,6132,24156,21674,9438,13335])]
private def n0_3 : LNR := [(726336,[18393,16620,18947,14913,21252,17288,19796,18078,16137,17246,17816,18629,16680,17309,22390,21273,20804,20504,19565,20657,15236,12217,17288,15251,25081,17831,20574,17281,17205,19044,15279,20872,18030,16697,17543,13212,17191,18281,17400,20526]),(777872,[8672,16157,25247,21451,19560,24818,20489,28358,30650,25975,18848,17613,19173,22167,18711,6473,24226,15010,27091,15783,25108,14418,20260,13082,21133,25810,15561,14101,19581,16589,10135,17682,21013,27189,25110,20552,12454,14071,23367,14184]),(717347,[18831,25368,16107,13650,9810,29143,10882,24999,18998,16960,17155,17096,18574,18606,17142,29688,20886,18256,10548,16386,28149,20352,17054,13256,12385,16771,23992,21734,5271,24459,11500,15321,17495,22709,17221,13751,26451,15438,9974,14979]),(714967,[13608,20366,11112,21771,25549,8635,21414,18672,9127,12729,18807,19218,30487,13601,14236,18784,22862,18469,25967,10937,14001,16449,15982,12114,16602,23944,18267,15438,14483,19120,29807,20876,10959,18674,8540,28480,26439,25020,13876,9545]),(694167,[19970,17122,22696,20068,17718,20114,32375,10399,22812,25030,8833,14570,17075,18399,16806,22198,13319,23149,11159,17249,21469,25224,18121,17440,16848,16366,1679,11903,11947,21911,19096,23095,16552,11540,7988,20404,7427,19679,12352,22065]),(745159,[25303,11729,23961,18791,24813,25300,15297,21418,20596,21955,13810,18331,24651,17356,12428,22498,9137,16556,16288,20061,5520,13486,14144,19047,16164,11508,8976,19324,29051,15217,18005,15404,27296,23724,17182,15734,35085,18516,27411,14086]),(744363,[21887,9146,13761,20624,23277,19756,28379,22826,14902,18851,25146,21908,7268,21978,17171,14094,19206,21577,20772,20053,15415,25648,22998,13618,9880,14138,20082,26682,19203,12411,10104,13687,5168,16101,26511,24082,23038,19545,18374,25096]),(701927,[19806,17334,4950,27241,7662,14779,11262,17380,20350,6229,18076,21014,10121,15103,17717,15002,19689,18061,7920,18821,16847,19109,14742,11366,22382,23352,20146,10683,17610,14268,18029,26744,32360,14106,23828,27476,17076,16969,25740,20577]),(728286,[20519,20549,10848,30483,9338,12804,15113,22727,18083,16990,17677,19544,6357,14878,21384,20543,19305,16967,6807,13517,13138,17626,24705,15315,25470,19481,21431,17045,21712,9620,20652,25656,29362,14163,20170,29264,18698,13085,22384,14876]),(733721,[13827,14042,13116,11214,24964,18092,20744,14173,22272,21399,25951,23037,21974,25463,8864,25053,17960,10866,11077,14074,25280,22876,14907,23281,18605,18351,22830,16519,28867,17865,29812,16436,20294,8959,24737,5927,11438,11226,17401,19948]),(696399,[11954,15941,11338,13912,23341,10579,15371,20243,12516,12558,9939,20238,28494,24463,16042,9178,20071,17486,26451,12453,21107,18335,18603,9241,18207,19721,20884,20902,16129,22360,27208,22979,13961,14519,7352,24685,23376,18311,16919,9032])]
private def n0_4 : LNR := [(720929,[20788,17214,15060,19707,19280,17183,19695,15651,17933,14739,16606,14620,16841,15550,22428,16192,19172,18419,18723,20318,18235,16948,18687,16685,19904,22896,17620,21678,17491,19431,17530,17501,22731,18474,15972,9524,17977,20165,19050,16311]),(794733,[16201,27307,19121,17599,22803,16446,18572,20871,10216,13515,12165,15952,15103,14849,24584,20748,20888,21752,25370,15126,29604,19995,17576,36190,19137,13695,14509,11523,17599,20529,24630,16306,24438,21841,20299,22461,22641,17445,24370,30757]),(774767,[14442,27673,27177,9872,28029,13514,15441,19808,15092,14988,14267,15427,10277,18406,22977,15451,21566,11599,23286,21931,24252,18615,23991,27558,23290,9993,23648,9976,18392,21734,21213,21233,19524,17960,14018,16613,28504,18407,21801,32822]),(673651,[22569,19350,15878,23058,16739,12679,20453,16007,6328,20294,21448,12425,20370,20694,5051,18220,19525,12886,27088,15653,5321,15115,14836,23820,16447,10274,22757,14385,14040,22863,12632,17018,25596,21675,24868,16092,4560,15033,11796,17808]),(676763,[19397,15162,22126,19859,20517,20087,28282,15639,20934,25063,18664,27414,15885,22626,13176,18935,5316,17314,11091,10417,27480,21137,16153,18110,15207,16276,9867,12491,16220,13812,21237,20197,22555,7100,4530,9937,8943,16384,11315,19908]),(768708,[6391,17158,23751,23446,22683,28625,14323,21457,30628,17015,25184,12911,22218,16452,13618,7852,28500,14176,22994,15432,23860,23276,19000,15191,19414,26278,11005,14699,21193,21138,8761,21117,19509,27931,20327,23332,15140,15223,21478,16022]),(742236,[23446,17927,22301,20826,12741,23450,9294,20072,20320,18764,19520,16678,20208,18904,9822,30086,25338,18022,12002,22007,28585,19651,7886,15277,12760,20870,30887,18956,5440,20573,23537,14965,14598,26515,13489,14711,22518,21464,9666,18160]),(681656,[19490,26458,18731,7679,13708,11622,7019,19500,17672,20508,19100,19249,17103,13596,17303,12883,12674,21986,7592,15785,15031,23049,13116,28027,27132,28458,13595,17732,21836,20472,12346,11043,3273,17734,20642,16677,14134,22340,21868,13493]),(752158,[24981,12425,25693,19382,22512,24170,15583,23243,16515,25458,14466,15706,26433,18538,16100,25844,9231,20898,16419,22965,9457,10299,15690,17105,13781,11230,15103,19173,30452,10494,17993,14105,21682,20936,16870,16804,27980,22295,30857,13290]),(711179,[27417,20084,17388,11534,13873,12616,6937,14123,14820,31219,17737,25167,16623,14265,26397,14422,16922,18994,15719,16071,18776,28523,11888,26670,21981,23559,15541,15733,23166,19597,12581,11089,10536,15148,18789,21189,14299,22557,19866,7363])]
private def n0_5 : LNR := [(701683,[18089,14489,20354,20116,19947,17245,17476,14892,15486,13590,14538,16947,20612,18848,21469,19805,21187,18192,15580,17940,16156,13415,13290,18973,19316,20337,18613,19094,19524,17425,12805,17352,17879,16093,20462,12590,17415,16813,18538,18791]),(664831,[17123,26410,15466,16532,9027,17073,19555,17569,3360,21621,19856,10365,16278,17013,6038,15749,23485,19866,26734,21532,6095,17666,19162,14056,13371,11891,19678,19566,17178,21429,17641,14208,23708,21192,14312,9472,5061,18934,18545,21014]),(774307,[12923,23366,27033,15921,16691,11378,22375,16767,10777,19774,12029,21733,12236,19584,23762,17026,22705,17208,19024,15845,23822,23964,22642,25577,17606,12256,19297,5827,18368,20336,25597,14138,20443,21864,24480,14801,32860,17097,24079,31096]),(730265,[17526,22459,17137,19736,15520,27900,10582,24206,20425,18388,17974,20570,9473,12393,17205,26076,16640,19045,14186,22558,27305,10597,13963,16759,14828,14903,25374,21620,9216,34081,18044,16917,16818,19587,21466,14418,24472,18992,12456,8450]),(659041,[10926,21361,9833,12920,24946,8952,21354,22888,16744,11375,17487,17615,22896,21719,17863,12188,21758,17192,22073,7535,14995,13531,8277,10654,15070,17236,23064,14258,11890,14938,27535,18265,10088,17404,9740,22822,23910,17814,19315,8610]),(773975,[5695,19966,19250,23729,23039,24833,19993,22661,24712,29095,28195,19343,19851,20200,18381,11878,24766,12803,24859,11369,27365,21203,15204,13314,21999,25880,17615,13896,30017,16674,14104,20226,23639,23043,18395,12659,11013,9352,20114,13645]),(741750,[18883,14695,11550,5541,22597,21524,23725,8740,25523,18498,27067,11495,24719,21589,12378,24564,19524,15039,12064,22299,23001,14421,26503,23229,19035,12196,22736,18806,23019,18625,26254,18718,14562,9119,27999,18354,15170,15672,18208,14109]),(723738,[22069,17872,10148,29383,10809,13754,9104,18962,20591,13570,19037,21224,12745,20899,16312,16971,17325,15902,11599,20336,16307,16908,22366,8416,27407,18002,22387,11727,17316,8536,20366,26324,29708,11070,24485,26023,18760,18536,23394,17088]),(731744,[23290,11715,17876,17652,25286,19332,20924,27342,12781,16650,23911,13168,9922,19252,18570,12181,14417,19704,18582,23551,18422,27285,15452,14493,12065,17571,19558,28298,20022,9608,14182,21174,7955,15402,24344,23900,22288,14391,12405,26823])]
private def n0_6 : LNR := [(722118,[18427,14950,20581,24599,18546,15490,18680,15210,16783,14994,17350,20562,15080,17250,23898,15904,19729,18171,14346,16366,15132,14609,21358,18408,16691,18384,20798,18531,19919,22750,18312,17600,18249,20179,20277,17414,15410,16960,17332,16889]),(643517,[22702,18837,9040,20120,6848,16560,15232,15973,14040,24286,21073,11349,16066,13332,14362,13240,17676,20447,33034,12028,9298,14002,11973,20240,8497,9250,22769,14249,14116,13171,18369,14955,22930,21015,15613,10662,7139,17934,16890,24200]),(749470,[8857,25866,20634,17241,11856,10287,21922,9272,34068,12549,15588,18822,18715,19871,23592,29950,9252,13519,26009,22739,13786,22606,18162,15774,16351,25556,19352,28382,16218,13337,16841,13383,17728,23454,20016,19930,19912,19315,16112,22646]),(722101,[17210,20234,17968,19188,13328,19058,7014,26181,17584,24747,20893,22495,13237,13689,13929,29119,19212,17313,12555,21760,31209,10709,15954,19410,13624,11633,23659,27608,2974,22200,13235,19860,19081,26162,20165,15368,23292,19588,9263,10393]),(647158,[13869,11792,19995,10024,23048,24090,22485,9904,22839,23092,11593,23572,13216,20590,16137,11955,10485,20360,7902,16869,17450,20214,19077,19572,12422,14703,5354,16606,3958,21808,17345,21075,24577,12126,4427,19030,12603,16283,13553,21158]),(715507,[22158,7254,18129,19662,18308,24982,26123,28801,11546,12141,17069,15472,8351,22283,13709,10097,16468,15651,19237,19812,18835,29955,13637,14361,13782,17033,19543,26405,18686,13355,12495,18331,8713,13113,30365,16867,23197,17483,16062,26036]),(769384,[18712,7226,6095,7711,21781,21551,19714,14462,24636,19918,22074,17453,27680,23302,15842,25795,23279,18531,17196,16045,22547,13698,25821,21309,25155,17832,20090,20785,25367,24732,30382,16264,15792,11380,25961,12153,15560,16588,14887,24078]),(752755,[24419,20252,6511,12098,22920,15488,26562,19983,23865,16366,22795,15317,31064,22292,12984,20659,20090,14826,8055,25028,20963,14437,27266,20279,21246,19663,16319,19366,25592,22016,26384,6279,16703,11616,25642,12326,16248,11921,16959,19956])]
private def n0_7 : LNR := [(695888,[16023,17561,20727,19917,20916,14264,15758,20156,20282,10999,16334,15825,15437,13130,19047,18322,18529,16999,16162,21175,16874,15398,19456,20447,18689,19878,19859,17639,15218,17446,18103,17498,16036,16208,15398,14318,14191,16757,21218,17694]),(771775,[8448,20035,24871,20256,24609,23289,17885,24408,26071,23507,25934,12082,18011,18345,18256,13057,27630,20344,21257,14282,24031,13779,17954,12606,24855,22788,9554,16052,22892,17419,7922,21169,21082,31095,20358,21419,13205,16851,17324,16843]),(795866,[10959,26226,22650,19288,18729,18168,22776,13438,26434,18148,29068,23695,18842,20232,22023,31313,8334,15409,28334,16735,15418,22688,14086,23082,22878,26061,21246,30057,20164,15795,19782,13564,23501,12327,12146,19841,19514,19925,12992,19998]),(679650,[14535,19468,15633,12780,16375,9319,21352,19215,14143,10154,18394,24444,27123,15141,13537,15820,20465,24227,26365,7052,18196,9677,19048,10183,19653,17517,16445,14090,17714,20094,19986,22890,7850,13721,14989,21352,29846,17728,16427,6702]),(733849,[23570,7639,20696,16744,26236,23206,9745,18942,17163,28392,14385,18778,20422,16697,17259,21466,8874,15804,18869,26785,8184,10578,15467,14550,14668,14489,8577,23792,25578,16294,24719,17602,25238,22557,13039,13791,31069,16663,30307,15015]),(709676,[25028,14962,13698,26172,23389,19448,19582,19054,17906,8958,21417,15287,13301,16555,14496,7425,8846,19703,18731,21806,19675,27299,13776,11687,13428,14502,16231,26362,23732,17324,14415,19483,4355,21733,25573,19043,23050,15044,10463,26737]),(754014,[28132,22856,12945,25517,11088,18706,17024,15485,15191,10707,18850,25822,12400,18998,22273,23982,18254,15834,9637,14074,16867,16677,22389,3983,22720,21051,22210,14946,20390,16061,19713,25536,28010,19988,21867,30153,13075,14535,26672,19396])]
private def n0_8 : LNR := [(713452,[17333,16995,22220,22817,19891,16392,14117,17751,15638,12092,19440,17182,19401,19619,18900,17946,20420,18036,16479,18827,17438,14693,19702,24441,16658,19646,17371,21505,15990,16207,15747,18549,16109,14443,16734,15265,16003,17048,20750,17657]),(669337,[18677,20065,9650,15404,5490,20964,14321,17540,10268,25892,21877,954,19765,18579,14163,13679,16764,19144,27722,16402,11662,15598,20266,17647,6094,20243,24670,14812,20380,20216,16102,15082,24585,16028,14632,8670,12638,21323,18664,22705]),(769121,[16337,21948,25382,14640,19456,18913,16096,11760,9158,16748,8113,18988,14602,19195,24629,17225,21156,13220,27959,17708,32048,18932,20343,26837,22734,8945,21968,7555,21075,18113,21631,15956,24304,17785,25569,19604,24484,21022,18269,28714]),(691638,[29227,11566,23445,21627,16059,15069,23590,13185,25926,21888,17643,24843,13371,21466,12396,10085,9503,23570,11675,18287,26730,15321,26243,15854,15724,20172,12364,10133,12470,15153,19095,12729,18154,17383,5979,15219,13444,26086,8702,20262]),(787231,[10575,21058,25108,23467,20563,27064,23091,24532,27974,25006,21309,16051,20588,21187,16738,7349,29939,17560,24691,16693,23791,15696,16798,15137,21119,29163,14967,13500,20591,15005,12059,16393,21268,24467,22918,23283,14200,12998,20510,12825]),(708291,[18722,21701,15826,9276,12606,19916,11066,17500,14110,25197,17286,23942,23802,15981,22180,12985,11111,21830,11725,20197,12051,26423,10807,27934,32413,20800,20242,14165,20499,17316,8876,17273,7795,19725,17630,21005,11293,22243,18741,14101])]
private def n0_9 : LNR := [(695388,[14308,14549,18505,15539,19054,18750,18502,15163,14393,13119,18420,18724,17395,15891,18677,22118,21122,18707,16462,24044,18370,13897,18433,18316,18950,20153,17140,14785,20416,12807,15645,17059,17565,16686,17395,14897,16477,18592,18139,16224]),(776258,[19552,33099,21526,15168,21315,14113,17194,18996,13940,18926,7888,14886,12583,17827,20042,17471,23292,13112,23450,22887,27300,18572,23822,25516,23641,11128,12649,11409,24455,17434,25838,21149,15212,23247,16710,19221,27442,16544,15927,31775]),(659269,[9700,18289,13467,17695,19851,11488,19931,20049,9309,17801,7624,22921,28533,15242,17380,9476,16485,18600,28749,8947,23234,10710,18278,11026,16297,13579,17682,20476,18652,18191,24676,16798,11161,9204,14958,27747,19534,17534,15943,2052]),(718646,[19914,17218,26527,15457,20227,18604,29691,17014,19185,21744,13337,17410,17697,14527,20527,9033,9703,26974,4488,18147,21478,19778,20050,18733,15515,24831,13904,16998,12454,18335,25200,23296,25015,13989,8629,17780,12124,22310,7960,22843]),(733537,[26579,20717,12493,23056,12832,22077,12039,17525,20035,7304,22193,17269,10124,21554,26092,19931,18760,20342,10836,12529,12272,20973,27985,8439,27513,13266,18475,12643,17805,15615,19642,22203,29108,14607,18572,28029,19076,17353,20065,15609])]
private def n0_10 : LNR := [(698467,[16478,14648,17677,19330,19963,14179,18329,17940,15394,16722,16679,15356,15784,12922,18324,22115,18496,18215,18395,17489,19572,17223,22184,19310,15959,17798,19268,20121,16735,14349,14471,16179,16084,20585,14802,16152,14597,16431,24381,17831]),(789966,[7195,26550,26015,22260,11426,15456,23617,12646,31918,10517,20206,20856,23948,21399,26148,27014,7117,16448,27563,26995,12606,25007,20081,17162,17607,17820,18337,30640,18999,19643,17215,11166,20276,20161,18482,26709,15906,21679,16655,18521]),(758373,[21874,24957,15820,17661,12286,25057,16148,28959,16031,22391,18411,21055,16773,19338,23924,28714,23960,15184,10584,20369,31324,17115,12268,15186,10425,14426,26636,21746,5854,26963,14844,22422,17732,23073,15678,17691,21300,18818,13425,11951]),(714451,[22545,8714,16938,23219,19341,24629,27101,16083,18923,14808,20391,14361,4235,17175,18683,9784,23363,18417,20943,19891,15541,29818,13317,15128,13428,12467,18963,26009,21994,16535,14898,17665,3465,10949,24787,21486,23729,18720,12687,23321])]
private def n0_11 : LNR := [(732497,[19232,16768,16699,18829,19090,20625,17004,14216,17193,17755,13778,20711,22974,19680,22114,16328,21400,18765,16911,17241,14086,16011,20113,20684,19925,18498,20922,20609,14749,18290,12868,22470,18843,19301,19213,15298,18316,20120,15359,19509]),(665569,[21176,24969,12962,14261,8962,18845,13150,20524,8615,25185,26407,10136,17823,15383,15072,19725,18233,20882,27302,14573,3067,14259,22335,14181,7817,18018,20093,10886,18686,21552,16547,14087,23615,14641,14097,14796,8690,13592,12734,27691]),(716295,[21175,12909,23890,15632,18548,19544,33657,18223,20985,19396,17109,23876,12430,21949,11152,18535,15937,27475,13177,22852,18898,18452,15223,22982,16176,20904,6839,9713,8750,19190,20458,23333,23191,14096,7869,19226,11200,25082,10754,15508])]
private def n0_12 : LNR := [(693016,[17690,13106,20635,19214,18087,14919,15374,13710,17850,12460,19536,19079,19355,16557,21268,19223,23364,15526,17797,19461,17495,15421,17645,17364,14687,19262,14126,17996,16643,16100,17208,20370,16714,20111,14748,13732,16107,16910,18623,17543]),(686812,[6200,17736,14566,19500,23154,11700,23117,16112,10400,18988,13685,18485,24800,20422,15286,15147,18726,19883,21451,6221,13325,14934,17119,9397,17250,19785,22087,16158,10460,19871,28002,19114,6966,16752,16295,26968,25355,20690,22130,8575])]
private def n0_13 : LNR := [(705055,[15666,15121,19807,18566,21543,16089,16984,14961,16682,15820,16949,19171,19411,16211,21888,20179,20509,20282,17798,17412,16997,16200,18006,17983,18346,20250,18155,17841,17546,15914,13185,21636,19263,13606,19498,9933,18266,14578,18892,17911])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 16384 40 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 268435456 18095 13097161000 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 268435456 18095 13097161000 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 268435456 18095 13097161000 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,5,6,8,9,10,12,13,15,16,20]
private def cSh1 : LNN := [[11,0,1,1,2,3,5,6,7,9,10,7,11,2],[0,11,0,1,6,2,4,5,11,8,9,8,7,3],[1,0,11,0,5,6,3,4,10,7,8,9,8,4],[1,1,0,11,4,5,2,3,9,11,7,10,9,5],[2,6,5,4,11,0,1,0,2,4,5,7,8,7],[3,2,6,5,0,11,1,1,6,3,4,11,7,8],[5,4,3,2,1,1,11,0,4,6,2,9,10,10],[6,5,4,3,0,1,0,11,3,5,6,8,9,11],[7,11,10,9,2,6,4,3,11,1,1,2,3,7],[9,8,7,11,4,3,6,5,1,11,0,5,6,10],[10,9,8,7,5,4,2,6,1,0,11,4,5,9],[7,8,9,10,7,11,9,8,2,5,4,11,0,2],[11,7,8,9,8,7,10,9,3,6,5,0,11,6],[2,3,4,5,7,8,10,11,7,10,9,2,6,11]]
private def cU1 : LU1 := [[(1,4,5,20000),(1,4,5,20000),(2,8,10,20000),(2,8,10,20000),(1,4,5,20000),(1,4,5,20000),(1,5,13,20000),(1,5,13,20000),(1,5,13,20000),(1,5,13,20000),(7,12,13,20000),(7,12,13,20000),(3,9,12,20000),(3,9,12,20000),(2,8,10,20000),(2,8,10,20000),(7,12,13,20000),(3,9,12,20000),(3,9,12,20000),(7,12,13,20000)],[(3,8,9,20000),(3,8,9,20000),(4,5,8,20000),(5,11,13,20000),(5,8,11,20000),(5,8,11,20000),(5,11,13,20000),(4,5,8,20000),(5,9,13,20000),(7,8,13,20000),(7,8,13,20000),(5,9,13,20000),(4,5,8,20000),(4,5,8,20000),(5,11,13,20000),(5,9,13,20000),(5,11,13,20000),(5,9,13,20000),(3,8,9,20000),(3,8,9,20000),(5,8,11,20000),(7,8,13,20000),(5,8,11,20000),(7,8,13,20000)],[(3,6,7,20000),(3,6,7,20000),(3,6,7,20000),(3,6,7,20000),(6,8,12,20000),(6,8,12,20000),(6,8,13,20000),(6,8,13,20000),(6,8,12,20000),(6,8,13,20000),(6,8,13,20000),(6,8,12,20000)],[(7,8,12,20000),(7,8,12,20000),(7,8,12,20000),(7,8,12,20000)],[],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(256745,[10185,11078,9027,8682,5864,10983,10314,11030,11539,9459,8922,11108,6121,9428,10018,10398,11361,8808,10181,11134,10285,11624,10952,10916,7018,10310]),(262317,[7492,7739,13104,7001,9209,3214,12046,7177,13085,6444,11560,6360,9536,14635,11358,11486,5075,14003,6192,19168,9901,13667,11972,7072,12941,10880]),(246751,[12303,16403,8722,12814,11399,9968,18388,3438,6712,4816,8431,8710,12212,11271,7255,8456,11650,6521,8239,9208,11102,12091,3398,9264,7297,6683]),(236887,[14530,16566,8702,14301,6534,7922,13645,6739,8402,6232,6643,6223,13784,12029,9658,7366,6869,7110,5851,4563,12707,10395,5753,9612,6655,8096]),(250629,[6810,12507,3085,4434,10580,8761,6429,11292,6423,8924,14036,14919,12302,9620,11495,8583,10229,13019,7217,5408,9768,15255,10086,10662,12605,6180]),(251227,[12887,12511,12716,11787,9602,7244,7705,9320,4010,11923,15896,5995,7070,2194,8794,5740,12386,10441,11267,11467,3559,10832,9459,9357,10990,16075]),(252356,[5081,3890,13951,9760,10292,13003,8237,10648,3709,8507,8258,7883,14721,10494,11845,9898,13089,7036,5466,10112,15830,10599,12916,8529,4846,13756]),(258296,[9202,8692,4986,13333,8560,4803,10760,6626,7232,12741,8881,12409,8810,14557,15323,11348,13430,3462,17444,10347,8892,6179,11683,4461,14194,9941]),(268942,[16424,4373,7839,10236,13203,12518,12749,9736,11792,6082,13042,7773,7532,6210,9499,7463,8993,15730,14524,6874,16932,5969,13340,10905,9598,9606]),(245252,[5094,14219,11140,10048,14769,8600,9782,15262,7270,13947,3385,7858,3228,8504,8975,11805,8101,12115,7837,9800,13453,6575,7505,7621,11612,6747]),(257856,[10560,11375,11134,10096,6671,13145,5345,12403,9195,6623,11988,15114,13226,11215,5119,8742,7129,8646,10850,16043,12230,2802,4426,11150,12930,9699]),(278802,[18050,7173,7639,9156,14694,14027,10519,7547,9340,8210,11804,8390,8160,10505,12609,12993,6693,15591,14768,8890,14668,7094,13812,10513,7717,8240]),(221531,[11312,7941,6348,3553,11441,7294,6072,3602,15162,16304,6069,8675,13990,5193,8956,9509,11644,8698,7269,11264,8099,6060,7564,10419,4549,4544]),(244922,[6670,12381,2694,2508,9180,7696,7983,11033,5432,8626,13277,14188,12487,9294,8755,8643,10167,13994,8108,3920,9507,14184,9976,12096,13199,8924])]
private def n1_1 : LNR := [(243987,[11073,8351,10103,9970,7476,10599,11027,10253,8480,10337,8884,12300,7370,11128,6590,8257,8975,9304,9053,9275,7454,10820,12190,7746,8259,8713]),(267561,[9152,5303,14271,3769,7852,6846,14574,6114,13202,8650,10779,6832,10054,15077,11726,7881,8034,13711,10860,15528,9310,14437,7729,10288,14503,11079]),(269491,[14533,18333,12374,13234,7536,7403,18089,5778,7902,9968,7175,10081,15389,10891,10391,9463,9391,9609,8169,7519,12938,13167,4215,11938,3481,10524]),(245662,[8222,9682,5655,14493,6214,2063,8664,9138,8296,10226,7865,9615,10783,10480,15262,5131,11398,4422,17383,9242,9991,7606,12896,7118,12279,11538]),(244985,[5141,14307,2680,3275,7395,10815,4693,10706,6187,8632,15696,14495,12246,9192,11839,9455,7926,14150,8230,4218,10698,13905,10507,8699,12738,7160]),(257238,[8763,9223,17999,13298,13047,6320,3879,8863,14102,5598,9090,11515,10798,9550,8294,10886,14063,11682,10359,4365,5080,9676,11144,13388,11292,4964]),(249195,[8593,3393,13864,7734,12959,12530,5254,11355,3914,6626,5037,8118,13048,9697,9260,9739,12531,6712,8557,8097,15537,14240,10138,9343,7020,15899]),(217379,[7925,6829,7167,7566,8470,9049,3620,1055,16679,18197,9411,7048,10216,5358,9674,6697,10269,7975,6310,11021,11008,7153,10058,8951,3172,6501]),(266393,[7813,6294,4240,14444,11643,9855,13465,16789,15890,11928,13144,8365,13548,8887,5131,13732,7061,8698,8437,7288,7495,11689,6344,9824,9573,14816]),(267119,[5392,13015,11645,9583,13610,11403,15572,13118,8553,16577,4551,7951,5209,8245,9320,9008,11735,12571,8178,9721,14243,5670,10463,8871,16251,6664]),(258588,[7654,7090,4750,14110,11724,11252,12323,17926,14592,11761,11226,4775,14084,9635,7868,14603,5826,8308,10985,8061,4071,12167,6632,8458,8232,10475]),(283176,[16670,8874,5911,11353,12559,15840,10482,7253,10762,7698,10644,7563,7793,10602,11874,11587,6063,14181,14505,10238,14166,8456,15883,13434,10433,8352]),(253229,[15629,13890,9679,9315,12184,9727,6631,8609,4087,11845,13901,5473,4592,6010,10121,9605,14623,10787,7584,13479,645,8433,7421,11182,10396,17381])]
private def n1_2 : LNR := [(245786,[10235,7417,9676,9832,7600,11902,10973,10085,9145,10523,9657,12172,6749,11011,10970,8603,8207,8158,9415,9081,8040,10609,10808,10554,6513,7851]),(267506,[11021,7997,13344,5983,8989,4639,8883,8441,14409,7937,12101,4511,5878,17004,13396,10014,6664,11754,8155,17772,11949,15158,7020,12054,11818,10615]),(243097,[6613,5043,12985,6830,11765,14244,6424,9865,5431,7122,6253,6530,13688,9801,8533,11515,10361,3593,7340,8335,14463,12216,12922,7884,8199,15142]),(257638,[7113,8662,3396,15636,6432,3656,11749,9167,6229,11173,6130,10812,13130,14947,13833,9292,14343,7874,14527,11254,9029,6046,14662,5032,11427,12087]),(236327,[10082,10222,11125,9858,5404,9388,10548,6438,3232,10318,12608,6930,7541,1718,12272,12025,10150,13506,6225,9585,2210,6139,9422,11663,11396,16322]),(266788,[6270,12962,17526,15294,11593,9821,4038,8601,14330,7747,10634,8504,11786,13725,11051,6220,13668,12322,9756,5509,4284,7135,13057,14852,10642,5461]),(245217,[9917,10571,12740,11643,4774,11715,3794,14210,6896,7259,13805,14330,13218,9649,6291,9634,4730,7015,9711,16953,13201,2261,3961,8183,11764,6992]),(293961,[17114,9892,8699,12052,16094,13639,10339,6033,10602,7461,10466,12436,9622,9366,9353,13871,6701,15694,13522,11975,13418,9227,17263,9326,9902,9894]),(273804,[9481,3990,6170,13926,13300,9546,15102,16340,15771,13194,15569,7985,13593,7258,7236,10861,9546,7944,10353,7306,9082,12098,5300,11039,9884,11930]),(248972,[7462,9800,12524,8524,14124,5887,11879,15548,5648,15118,3871,10261,3235,7233,6757,11185,9266,12850,9537,8294,13424,8161,7861,11259,12890,6374]),(267688,[8311,8208,6689,15252,16585,10595,10205,14900,17333,12644,13835,7285,10784,9449,8272,11919,6406,6767,9807,8355,5667,11752,5078,9637,7519,14434]),(248216,[9876,7541,15896,12684,7904,10672,5857,9115,14851,5081,9177,8513,9228,11340,9625,11752,17526,12620,9784,2936,5552,7318,8171,8727,13002,3468])]
private def n1_3 : LNR := [(265176,[9962,11502,8512,10392,7830,11827,11665,11514,12903,9878,9845,10659,7986,8561,11586,10247,11458,7408,8591,10810,9030,9782,12297,11628,10469,8834]),(257510,[5835,8973,16393,12237,10933,10703,5373,7055,13784,6006,10369,9804,8606,13706,8887,10116,15881,12859,13108,3259,4928,9004,8254,14520,9663,7254]),(248645,[6739,4281,15918,7452,7337,15375,8372,10600,4276,10445,8387,7640,12379,9416,9490,7930,9841,3759,7568,7620,14854,13329,14807,9585,7564,13681]),(251407,[8457,12801,3350,4556,12410,9114,7185,11828,3723,10434,16518,13764,12401,13026,10079,6175,8686,11826,6386,6514,8838,13030,12094,13267,9969,4976]),(247917,[10634,10839,11643,12109,6097,6517,10133,6701,2157,12089,14119,7782,7399,423,11708,13053,11850,13589,7260,10717,3854,8152,9114,11055,10785,18138]),(250339,[5152,12991,9939,8580,15002,7583,12210,14195,10897,14373,2327,10469,3456,12012,4019,8937,6849,12307,7241,8297,13447,4888,9331,9762,13074,13001]),(211187,[9319,7355,5627,4340,10540,7147,6038,1697,15121,15617,7699,6580,11765,3564,7361,8593,12165,7770,8505,11150,9442,6073,8091,8142,6746,4740]),(260084,[13810,7646,7741,10229,14271,13002,10316,6112,12072,3473,9073,10520,9012,4969,10861,10191,3238,15395,15045,7847,12691,7152,16046,9115,10148,10109]),(251388,[12678,9583,12411,8047,5192,14742,6001,12680,9398,8400,12586,13376,12918,9912,7654,7702,7904,8176,12038,14384,11462,1811,2513,8317,13573,7930]),(250983,[8282,13123,10031,11091,15240,10595,9594,15693,5730,15604,1893,6105,2907,8488,7852,8860,11528,13747,8396,8899,12320,8283,6937,7296,15899,6590]),(248015,[2598,6441,13725,8889,11922,14553,9190,9364,6857,7051,9621,7302,14221,9322,10001,7604,11244,4386,5395,9894,14279,10564,14060,7613,7245,14674])]
private def n1_4 : LNR := [(254365,[10100,9832,9126,8791,6848,11663,11453,11276,11282,9098,8991,12447,6188,9790,8858,9679,11193,8463,10023,11009,8782,11707,11104,9502,7147,10013]),(257921,[8535,8160,12830,6074,8361,4728,12291,7139,12489,7844,11873,4407,8161,15028,12164,9431,6189,11566,5651,17965,10408,13371,10828,9155,14974,8299]),(240690,[14111,15337,9774,12353,8734,7780,15921,5292,8218,4920,8135,8836,12034,10223,8432,7845,9103,5528,7434,5645,13394,11142,2920,11841,7260,8478]),(235997,[6267,5342,11286,7143,7922,7511,11775,6092,11376,6276,11696,3370,4952,14968,13004,10195,3201,8857,5981,14639,8920,12568,9809,10873,14440,7534]),(265794,[7954,15990,3670,4037,11450,7481,5217,12401,7279,8751,17151,13734,11223,10620,12019,13170,10889,11182,7884,5946,12874,15206,10312,9925,11301,8128]),(260099,[7564,10227,16521,12972,9581,9127,5561,8776,12610,6793,8904,9136,10262,14362,6463,11405,15608,14140,10853,4113,4833,8514,11414,12754,10745,6861]),(261664,[6731,5823,15025,7671,12529,14110,7554,9408,6228,9448,7061,8757,15632,9474,10566,9832,11563,4686,7367,9431,13636,12800,14879,8848,7940,14665]),(270184,[15359,7823,7789,10738,14215,11973,10826,9121,11860,4685,9338,9806,8946,7161,10995,9540,4351,17359,13904,8522,13504,6644,15269,10979,7421,12056]),(268892,[5719,6312,6664,15630,12856,11255,14121,14359,12852,13235,13536,6425,14587,7268,4656,12768,7625,10302,13666,9957,5760,14852,6951,8507,9447,9582]),(278304,[17495,5659,8492,10229,15172,14377,11701,8664,10529,6323,12375,9886,8375,8501,12101,8690,7263,16061,15348,8645,15042,7746,14155,7899,9143,8433])]
private def n1_5 : LNR := [(258583,[9747,10324,9178,8526,9468,10277,11555,10061,13602,9895,10405,13593,6763,9297,9676,9099,11047,7377,8355,9801,9693,9284,10359,9277,9692,12232]),(246133,[13949,16456,11570,12883,6074,7497,15278,5427,8861,6861,7673,8975,12602,8288,8201,9343,8694,7822,8895,4647,14005,13314,4351,7531,8157,8779]),(229028,[15212,13078,9602,12492,5615,6545,14038,6936,10194,4700,4823,9474,15027,7584,9797,5371,7962,10687,3450,3916,13615,9782,4594,6983,8655,8896]),(237788,[8977,7539,2695,11382,10776,0,11369,11320,7270,9645,6253,9798,12637,12738,13549,10381,10852,2604,15644,8813,5602,4736,12670,10930,10180,9428]),(257135,[16368,12313,9628,11607,9949,10604,8394,11604,4539,9913,14482,3645,7030,5756,11949,7915,13899,10690,6908,13476,2291,7883,8982,12141,9753,15416]),(247378,[8539,8919,15094,12097,9603,8826,4477,8934,14623,7274,10787,6893,7797,15135,4980,11415,15388,10994,8770,2476,6173,6905,11230,14526,9892,5631]),(225062,[8407,9273,5393,9310,10857,10404,2201,1041,13485,16629,6469,7649,8880,7080,8569,7629,11063,10316,9357,13694,9598,10961,8574,8886,2796,6541]),(270173,[12988,9925,9978,6846,10758,14839,12913,7263,11725,6220,11639,6676,7607,7927,14029,12616,3175,14659,17054,8310,12437,5554,15499,12315,6247,10974]),(280212,[10392,6527,6955,14207,13457,11422,13260,15345,13985,14894,10798,8636,15851,10527,5581,16081,5886,9680,9630,9478,4265,16278,7666,8200,9875,11336])]
private def n1_6 : LNR := [(254901,[11134,9736,9669,8896,7814,9832,10581,11299,12419,9374,9344,12979,6672,9657,7986,8519,10372,8310,7621,9959,9570,10437,12348,9853,8608,11912]),(272327,[9742,6746,12831,6866,8540,4736,12979,7911,13131,8799,12266,5014,7713,15000,15177,11014,8306,12482,5839,17873,12019,13618,9096,11914,14418,8297]),(273122,[8846,11690,17848,13927,10808,11512,4531,10832,16592,7814,10048,10215,9528,14937,13302,10842,13909,12626,11414,1136,5339,6463,7959,10371,10721,9912]),(245992,[7688,9004,3280,14477,9236,4319,8735,6431,6785,11509,6848,13135,9405,15372,13575,9419,11120,4016,14845,10303,8424,5590,12123,6083,12286,11984]),(249897,[8848,13548,4265,2240,11974,10943,8089,13314,6820,8348,15413,13563,12406,11337,13783,7199,10799,12060,7942,5887,6866,12391,10396,6468,10005,4993]),(248809,[1960,14738,12705,9229,15840,6992,13459,13671,7897,14168,4746,10167,4472,6926,8635,10009,7912,12418,9116,10675,12894,6250,10053,7388,9635,6854]),(242611,[8425,9657,11005,11956,5567,14925,4685,10671,7537,6903,13210,13948,9779,9919,4441,8572,6181,7019,12102,16161,12099,5044,3646,10759,11807,6593]),(249997,[11509,11918,11776,7291,3617,11456,4213,14876,8811,6615,10529,12195,14049,10803,5891,12182,5331,8046,13442,16645,10813,2624,4820,9588,11445,9512])]
private def n1_7 : LNR := [(245934,[10286,9549,11023,9001,9874,7726,10615,11365,10765,8037,9984,11057,7533,9204,6912,7404,10385,9719,11149,11817,7695,10670,10446,6960,7030,9728]),(242160,[17076,12790,8311,9137,8733,11637,7241,10388,4206,10784,12076,3605,4129,5436,9840,12493,12974,8860,4800,10546,2426,8354,9061,11050,12323,13884]),(269354,[10308,6707,16552,4526,14483,13090,7552,11011,6927,9841,5898,10025,15358,9304,11131,10834,11530,2632,8949,9819,11860,13897,13052,9283,9476,15309]),(243228,[10140,6322,2340,13407,8656,1915,9011,10002,6011,11943,6903,11867,8526,14894,11934,6555,9899,4058,15614,7784,10138,7164,12030,12346,11964,11805]),(275365,[9507,6682,6669,17139,14252,13501,11210,13314,14356,14169,11833,11613,13361,8510,8239,15313,5999,7999,9878,8272,4493,16967,4916,7058,10505,9610]),(252788,[4268,14427,7698,8050,13509,9697,10915,12979,7800,14468,2242,10743,4558,12788,5042,9318,9469,15742,7808,9018,13546,5473,7374,9850,12530,13476]),(223110,[8694,8371,5935,5066,10572,9864,5694,73,14930,19215,8498,8723,10870,6108,8399,10226,9973,8724,8526,10949,9766,7225,9184,9131,2067,6327])]
private def n1_8 : LNR := [(257266,[8646,11012,8966,10061,8437,10395,9918,11043,10874,8251,6935,11177,8940,6886,10507,8267,12858,11110,11867,12433,9229,11918,8831,9850,9375,9480]),(258536,[14139,17022,10367,12871,7868,11022,16941,3752,7266,9499,7635,8591,14149,13959,8524,8299,10583,8372,7093,8225,12743,11408,4344,10591,5126,8147]),(241374,[13099,17545,11602,11212,12707,8383,17223,3917,6662,5473,8675,8727,12007,11069,7973,7721,8777,5607,8579,7761,10509,11234,3651,10226,5453,5582]),(261432,[6480,15031,4945,866,7500,11378,9436,10833,7754,11985,17567,11228,13038,10327,8836,7802,10722,12882,10869,4589,11522,14457,13603,6173,13224,8385]),(239212,[10513,9105,12310,10187,5241,8017,12213,6959,2193,11917,14010,8875,7254,337,11181,13906,10774,11433,6406,9145,2716,6166,8244,13319,10011,16780]),(266538,[12388,6404,6928,12481,13174,11212,10313,7751,8374,3727,11161,6520,8287,8518,8830,13022,8197,17846,13764,10687,14978,6357,17244,11179,7115,10081])]
private def n1_9 : LNR := [(251339,[10490,8542,10276,9924,7329,9918,10571,10548,10897,9555,9023,12205,5388,8591,9436,9392,10965,8913,11340,10544,9433,12980,9499,9275,7057,9248]),(241141,[8372,6478,11938,7450,8484,6056,10539,6837,12627,7686,9974,5142,7381,15505,13454,9803,2173,11992,5742,13939,7107,13569,8060,7789,13548,9496]),(247106,[5975,3561,13715,5422,11802,14020,8004,9810,5722,5665,6828,9183,14272,9227,13319,13809,13310,5368,7610,8247,14701,11076,8020,7765,6589,14086]),(244560,[11926,9708,6715,11583,6544,218,9141,11962,6395,10146,6167,10487,13066,12507,13681,10437,8149,5038,17917,9351,7675,6214,12291,5579,11547,10116]),(240355,[7637,10102,10689,9664,5166,16894,5740,9992,7947,7727,11008,13115,11439,8438,5936,7212,4563,7435,14119,14708,10300,4331,3006,11625,13769,7793])]
private def n1_10 : LNR := [(251061,[10220,9497,9751,9898,7292,9831,10702,11668,10489,8523,8599,12709,6189,8137,8809,11454,10068,7902,8817,11018,9399,12332,11381,9776,8247,8353]),(255487,[8159,10855,17056,11154,6866,8253,6123,8420,12857,6141,8539,7475,11407,11913,5614,12659,15461,13308,13789,4152,4854,8915,11436,11887,11491,6703]),(257538,[7465,5998,12967,5841,11841,15259,7174,10464,7547,7480,3744,7895,15115,9347,12072,10192,11159,3060,6243,8406,12500,12494,11910,14084,10726,16555]),(262915,[3974,14024,14523,10734,14488,9043,12362,15064,7554,16915,3547,10652,4987,8265,9733,6879,7220,14501,9808,8727,12938,7305,9258,9137,12041,9236])]
private def n1_11 : LNR := [(258362,[9270,9349,9431,9543,6600,10968,11164,11191,9577,9809,9593,13210,7963,10710,10457,10875,10036,9260,8719,11482,8287,10273,12179,12428,7061,8927]),(261720,[11349,2857,13430,6843,11099,4616,11933,9447,13328,7056,10704,9089,8767,14253,14745,4414,8294,13423,6969,16371,8259,14156,6236,10212,15289,8581]),(239815,[8103,12929,3189,5170,5166,8185,5285,12059,8279,9192,13288,11294,12034,7650,10277,7275,8207,13741,5845,2714,12278,14319,11611,9080,13752,8893])]
private def n1_12 : LNR := [(248060,[10703,9071,10677,9792,7154,11493,9622,9609,10560,11581,9368,11474,7969,10151,8542,8410,8094,9249,7931,8948,8762,11509,12647,5816,8744,10184]),(251280,[7513,8867,4708,15048,9616,2426,10054,5854,7605,11530,10132,14147,9954,11425,14629,11176,11214,373,15014,9322,10161,4887,14603,6525,14698,9799])]
private def n1_13 : LNR := [(266199,[9491,11051,8829,9935,7559,11152,11627,12184,11375,9662,9738,10016,8791,9474,12795,9371,11828,8664,10539,11417,9853,11138,10595,13125,7484,8506])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9744 2468583936 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9744 2468583936 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 67108864 9744 2468583936 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,2,3,5,6,7,9,10,11,13,14,15,16,20]
private def cSh2 : LNN := [[11,1,1,2,3,4,6,7,8,10,11,7,11,2],[1,11,0,5,6,2,4,10,11,8,9,9,8,4],[1,0,11,4,5,6,3,9,10,7,8,10,9,5],[2,5,4,11,0,1,0,2,3,5,6,7,8,7],[3,6,5,0,11,0,1,6,2,4,5,11,7,8],[4,2,6,1,0,11,1,5,6,3,4,10,11,9],[6,4,3,0,1,1,11,3,4,6,2,8,9,11],[7,10,9,2,6,5,3,11,0,1,0,2,3,7],[8,11,10,3,2,6,4,0,11,1,1,6,2,11],[10,8,7,5,4,3,6,1,1,11,0,4,5,9],[11,9,8,6,5,4,2,0,1,0,11,3,4,8],[7,9,10,7,11,10,8,2,6,4,3,11,0,2],[11,8,9,8,7,11,9,3,2,5,4,0,11,6],[2,4,5,7,8,9,11,7,11,9,8,2,6,11]]
private def cU2 : LU1 := [[(2,7,9,20000),(1,8,10,20000),(2,7,9,20000),(1,8,10,20000),(4,7,12,20000),(4,10,11,20000),(4,7,12,20000),(4,10,11,20000),(5,9,11,20000),(5,9,11,20000),(2,7,9,20000),(2,7,9,20000),(4,7,12,20000),(2,9,11,20000),(4,11,12,20000),(4,11,12,20000),(2,9,11,20000),(4,7,12,20000),(5,9,11,20000),(2,9,11,20000),(2,9,11,20000),(5,9,11,20000),(1,8,10,20000),(1,8,10,20000),(4,10,11,20000),(4,11,12,20000),(4,11,12,20000),(4,10,11,20000)],[(2,7,8,20000),(2,7,8,20000),(3,5,7,20000),(5,11,13,20000),(5,7,11,20000),(5,7,11,20000),(5,11,13,20000),(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(5,11,13,20000),(2,7,11,20000),(2,7,11,20000),(5,11,13,20000),(2,7,8,20000),(2,7,8,20000),(5,7,11,20000),(2,7,11,20000),(2,7,11,20000),(5,7,11,20000)],[(6,10,11,20000),(6,7,12,20000),(6,7,12,20000),(6,10,11,20000),(3,9,11,20000),(3,9,11,20000),(5,8,11,20000),(5,8,11,20000),(3,9,11,20000),(7,9,13,20000),(7,9,13,20000),(3,9,11,20000),(6,10,11,20000),(6,10,11,20000),(6,7,12,20000),(7,9,13,20000),(7,9,13,20000),(6,7,12,20000),(5,8,11,20000),(5,8,11,20000)],[(4,11,12,20000),(4,11,12,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(4,11,12,20000),(4,11,12,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[(5,11,12,20000),(5,11,12,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(5,11,12,20000),(5,11,12,20000)],[(7,9,12,20000),(7,9,12,20000),(7,9,12,20000),(7,9,12,20000),(6,12,13,20000),(6,12,13,20000),(6,12,13,20000),(6,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(555482,[20667,17466,18553,24565,24048,18470,19212,27525,18273,19137,21264,22445,19276,24916,19723,21865,25098,17013,24821,21363,20095,22718,19578,19083,20574,27734]),(481177,[23236,8759,18130,9342,22200,20514,12916,10483,22293,19162,27434,22358,10716,29172,34196,22422,10083,17269,14475,9055,15522,23950,17078,16065,20712,23635]),(474987,[21820,11751,24063,12890,20946,20689,13817,11593,14556,24717,16960,21334,7144,30539,34986,25712,19989,16392,9787,10680,16013,21435,20654,12563,15095,18862]),(516882,[12173,20096,24992,26429,21733,20442,17128,17715,37440,18635,27576,10858,28739,11208,20800,18950,24994,12202,19157,23652,15102,26329,22273,4660,16885,16714]),(469636,[8727,15968,17396,22798,20568,10377,19769,21503,16343,13680,12553,23843,27412,28431,11278,29751,11242,20091,23131,17541,25577,19204,16229,21591,11579,3054]),(562505,[14583,22039,17805,32398,17120,16793,26196,15026,28201,25934,20292,23458,17067,27670,21294,22316,22445,28622,5609,33896,18293,10840,13048,27977,28339,25244]),(547518,[24667,8276,26323,21207,15426,20689,20993,10064,16341,29465,12576,25966,18661,11464,12853,26543,17139,27448,32082,27536,16321,23812,34751,21399,20915,24601]),(525566,[15387,24509,29566,5192,20984,18251,15141,24552,23381,26540,9779,17041,30094,13404,21404,17085,29413,26880,26060,9064,14519,19870,7322,28311,24269,27548]),(499884,[20026,25622,7887,26488,18731,16360,21917,21501,21251,33968,22212,28758,15031,12741,21243,2188,12309,15562,22790,13830,27451,21463,19952,21393,9877,19333]),(528140,[15135,26211,17227,19102,26777,33476,15159,26620,12662,18953,30201,13813,3628,16723,13794,22488,19984,25427,20865,21458,16748,23765,18835,27721,32068,9300]),(560836,[14201,27417,22424,15282,15291,23690,24467,14441,13292,11297,27821,26472,25674,22260,23173,20257,34996,21001,12496,20357,23996,23760,32973,31399,8897,23502]),(539960,[15685,25154,22781,12827,24452,15507,19376,22436,19753,30994,10760,250,31379,15365,24731,22519,23409,25176,23998,10743,17647,22653,14827,35478,21963,30097]),(596395,[14116,27066,25362,10813,19012,26323,19945,14651,21174,13460,35215,32375,29497,22309,24124,20559,27389,23358,19753,25218,27488,22037,29860,28641,10346,26304]),(495810,[18220,15349,25359,23606,19218,19017,17243,14826,25087,25365,30988,13923,28313,9991,10708,21919,29238,6065,15049,21758,20442,25433,18051,6852,20944,12846])]
private def n2_1 : LNR := [(549322,[21787,19643,19790,21198,18153,15822,21181,23742,22687,17881,20838,21235,15614,23147,19219,25991,25721,19945,27639,18589,24188,18177,21240,18259,23744,23892]),(558830,[38938,20757,19211,17057,30838,23863,22014,24543,29549,20679,15577,15511,22007,30148,7284,15197,19709,25088,14120,20288,18210,20652,31625,18689,18542,18734]),(541048,[33088,19782,14165,14509,17457,15691,15041,27012,9280,21005,23312,15244,30720,13219,32869,24384,20946,23935,16823,32238,25422,17351,17619,17665,26440,15831]),(540391,[21650,7382,24957,20036,24232,21618,30735,12721,15706,22300,10446,25681,17091,9245,21003,21053,17619,26633,32979,32409,13146,26318,27035,20043,15567,22786]),(504010,[13935,16435,19939,25113,18953,17270,18398,18504,27914,21313,24138,15698,26157,9864,14023,20095,28512,7497,10019,21284,23619,34885,23504,5801,20854,20286]),(568187,[21173,18446,14399,36155,13962,18765,31383,20180,25705,29319,26218,27233,22595,24324,17148,22316,24535,29751,9192,21570,12195,20179,8507,26606,24852,21479]),(521838,[9965,22438,23612,16421,26951,36178,18148,32659,13347,23966,30939,16488,4386,13627,11595,25314,17820,19062,17816,23572,19091,14946,18304,24971,27566,12656]),(569234,[16179,31683,19390,13707,17025,26665,22354,11757,19564,8461,33130,21844,23141,22116,26177,22110,29563,26753,18926,21797,24543,24008,29011,28195,8403,22732]),(514781,[21509,30641,5342,27155,25498,19756,18092,13075,22992,31996,16797,27962,16814,16376,24258,14737,17595,10553,25736,16472,26573,8399,24508,24746,14055,13144]),(550949,[28498,27969,37709,33812,15283,23533,21757,22006,13554,16779,24615,19200,21768,19546,21281,14509,9071,14837,24450,13350,23656,24115,15521,19687,17613,26830]),(517725,[29184,24353,33800,32460,20002,27481,20636,14487,7728,7732,19013,18597,22718,19661,16109,13803,10023,13650,20859,16883,29242,16557,9130,18665,25073,29879]),(485154,[19972,32057,6830,20769,25266,11215,22445,12923,16958,30478,17863,27491,14204,13140,20409,6583,17787,15480,23226,15081,25112,11655,23454,18816,17247,18693]),(557257,[19078,18765,17185,30118,13694,16054,25988,17674,30368,26341,24856,24320,17865,25089,17140,20987,17988,27204,9371,32321,16763,18636,6498,31216,24388,27350])]
private def n2_2 : LNR := [(557876,[20580,21374,23884,22396,22826,17319,17522,23869,22551,19380,23881,23638,19794,25273,19442,25669,24264,17660,27210,20689,20788,15262,19424,17566,22937,22678]),(549604,[18472,20045,15337,32893,14391,18762,31338,20408,28342,26023,18316,26204,17431,23465,17681,23611,20837,27441,6273,28015,13291,15776,6223,26168,24225,28636]),(564056,[32711,24421,11991,14593,17001,26205,16710,27924,16457,22426,20553,21617,36602,12476,31154,28454,16592,29134,17100,26525,23330,16327,14922,12044,28285,18502]),(583481,[19249,8026,27720,21586,24597,28421,25156,14000,18861,29764,18254,27281,20998,15191,21280,20655,13595,28114,36462,34043,19365,26191,27380,20218,16755,20319]),(479398,[5015,18234,18099,22269,18994,10554,15868,22530,18603,12123,11960,24605,29937,31096,13429,22738,8089,24219,18994,19878,27488,24556,19856,20605,15381,4278]),(540255,[29775,28307,29314,33513,16859,30356,22455,8915,13032,7765,18744,12974,17717,20410,20409,17172,10243,12453,23570,17239,33843,22883,11222,25311,25595,30179]),(509013,[12416,20778,21184,18152,27004,29687,18926,31685,7161,23648,28554,10967,2466,12261,12842,24551,20968,23787,15452,18601,20185,17143,24414,24528,28167,13486]),(522792,[11928,24404,29216,11362,17844,19495,8782,23672,23925,28926,6710,8093,30326,18448,22256,14890,28463,19042,24639,12753,15161,19965,17139,36634,21624,27095]),(488673,[18425,29726,7503,20593,20298,15557,24373,12791,22094,32499,20754,25542,14118,15740,23229,6515,17236,16640,28827,14636,26972,8317,19725,17041,14964,14558]),(525938,[11396,32774,19417,12700,20732,26457,24776,30965,10616,19544,25784,17588,1607,20472,17728,19470,16623,14674,19631,28222,10678,30402,22091,21740,36130,13721]),(547473,[28461,25067,31741,35847,23963,25676,21906,23913,20006,5113,16635,23376,21449,11700,25945,15882,11545,14485,20264,10376,23670,25996,17361,24838,20025,22233]),(531028,[30960,22371,8219,16803,16914,18812,13599,27510,18451,14432,24154,14105,31657,10399,34431,26806,15101,26484,20912,26716,17888,16432,18418,16816,24641,17997])]
private def n2_3 : LNR := [(555477,[21808,18073,18689,22543,23192,16559,18610,25733,23958,17849,19040,24125,15943,21986,21712,23747,27181,19827,23935,16878,24203,22102,21698,19770,24598,21718]),(538042,[35478,18522,16494,14665,20790,25835,24984,28787,28478,19636,15323,10899,19263,31742,10243,10903,16543,22144,13019,22415,21633,21788,31787,21623,15823,19225]),(489118,[22206,8351,18141,10263,23248,23899,15602,10412,21994,24633,25729,24001,16969,30196,29037,27790,12111,11451,16525,9382,10815,20254,14519,18983,17626,24981]),(544594,[35549,19560,23932,12162,27001,20179,26075,26372,27512,18818,18546,15684,20968,32033,8361,10103,17609,19003,15352,25091,20687,16455,29457,19272,15920,22893]),(501469,[14091,22576,21027,23995,16243,15512,23808,16550,29879,26157,21282,6461,23660,11253,17284,25121,26452,9689,14907,21106,19426,36867,18974,6291,16613,16245]),(501509,[11509,15665,19805,26112,22953,15839,18025,18071,13907,15133,18285,24800,31936,33682,14797,19442,15422,23778,21987,18192,26204,20252,15988,19831,18199,1695]),(550302,[32697,24966,13419,13472,18170,15538,19856,34050,9472,22411,23541,21126,29449,16253,31141,24187,17043,16294,23001,34305,14525,20472,15588,16197,26772,16357]),(566302,[22178,11130,24559,24971,17770,25911,21109,10332,17554,26161,10260,23767,17349,15785,21347,25656,18115,28463,33151,34384,17352,25068,32505,19323,19537,22565]),(521474,[7273,18199,29761,12883,18134,22983,12882,28645,20543,28161,6727,12119,30413,18168,26600,9530,25639,22643,20143,13234,20667,14804,18788,30447,25265,26823]),(501522,[22403,32471,11687,17164,24051,16764,16299,15838,24579,34269,20481,29986,15577,12207,19583,8552,14901,20840,28373,14495,27522,12763,17244,14744,11788,16941]),(503158,[10617,22593,22286,13729,24831,15222,10883,22062,16497,24168,10069,7395,30177,19647,17293,14698,26247,24778,25118,13448,14198,18939,13968,29888,22251,32156])]
private def n2_4 : LNR := [(557056,[18521,19196,22268,23267,25134,18540,21756,25120,20212,18777,18760,20548,17594,22810,23207,21424,27099,22487,22118,18490,27268,18298,22673,15209,22591,23689]),(557668,[35231,19774,16530,12462,23165,23510,25010,24908,31296,19310,17591,13500,22246,32693,7332,14140,15872,20466,13743,22632,24559,21213,33431,24217,20202,22635]),(480181,[17688,11322,17872,9830,21400,19664,21652,8834,20809,16902,23239,19896,14795,29308,34175,26332,11024,14466,16069,9793,11803,16752,21867,15451,24066,25172]),(558564,[19079,6275,23412,24602,19203,22620,20509,12192,20141,24316,16047,24885,20997,13582,17507,21119,13579,29416,35503,31754,15518,23162,32737,20515,20520,29374]),(479312,[15647,19128,27376,17456,16202,14442,15356,11132,30018,22480,23921,11424,22029,10649,12010,22033,29902,6613,13756,25901,21748,26672,20259,7004,20735,15419]),(550510,[22437,16545,23003,34225,11865,18918,31244,18782,25686,30053,21701,23339,19813,26384,15712,22991,27677,29609,8786,22793,11928,11942,6535,24863,20503,23176]),(555866,[34207,23513,16536,14113,18925,13630,18345,28351,10622,25729,26158,15579,31520,12920,32109,29297,18223,24413,17749,27445,21327,18056,17865,17463,26027,15744]),(587372,[15874,31328,21050,12488,16725,22407,19492,14953,15342,12773,38063,30221,28590,22962,22851,24007,32484,23610,19669,23316,23616,24262,30177,29346,6250,25516]),(517668,[11686,19440,23351,12101,24353,21372,14428,23089,17879,27605,10417,7984,31836,18137,20274,11887,29927,18607,26605,8950,13535,19225,16371,37079,26736,24794]),(482238,[20792,29718,8591,18599,23864,16663,17457,15849,26168,27134,17315,31820,12389,9100,22596,4502,16595,17269,27338,17077,24512,9884,17688,18008,14871,16439])]
private def n2_5 : LNR := [(554835,[21854,19446,19426,23598,22573,19096,16891,22381,20394,17771,23505,22136,18753,25134,20676,20019,27027,24484,26453,17457,20470,19417,21948,15527,25703,22696]),(493360,[19085,12933,23258,9393,20451,21061,17706,14822,18142,22261,22870,25729,11947,30696,38069,19806,11326,16799,11531,11750,11468,24706,19780,14258,15256,28257]),(526715,[36072,15792,7558,20517,15014,15398,19681,28856,7217,23908,23746,12577,32715,14557,31591,28906,19818,17788,21777,29376,19503,16036,14018,17727,20026,16541]),(578880,[15868,14234,25215,19441,19588,27397,27842,15279,15297,26892,10924,30976,22072,15966,19506,21075,13811,21515,32162,33983,15012,25387,35045,20828,31104,22461]),(490185,[9959,25910,22717,18808,18878,5634,21144,20084,19132,16225,14547,16714,26272,29729,12093,30853,7608,27127,27974,16424,23276,26796,15096,15060,16320,5805]),(552162,[18766,20141,21796,28818,17917,13789,28031,16113,30084,22322,19643,25151,14054,20835,23377,16011,22898,34711,5489,29003,18908,19490,7714,27089,28138,21874]),(497498,[13569,20794,17926,17006,24975,30909,17683,29649,12029,21969,33236,12237,321,9409,9304,27147,18876,22290,17213,20153,18318,16518,17817,28533,26435,13182]),(571414,[18373,33119,20578,14250,18242,25262,25013,14146,15501,9914,31942,27391,27416,17804,22384,28800,31506,24775,18082,20549,18467,21348,28765,28018,6970,22799]),(523862,[27704,26502,32937,36975,17194,23665,18085,18923,9013,12039,18548,20375,18821,18797,16505,18073,9402,13905,17603,15472,29065,19498,17009,19574,17792,30386])]
private def n2_6 : LNR := [(565098,[21083,17820,18962,22625,23864,17386,22633,25054,21055,17919,18668,21994,15528,22489,25168,22024,26349,20272,23576,21274,26840,24233,21769,20362,24566,21585]),(495869,[17189,19357,23306,24134,24602,14263,9994,20794,21915,9664,13274,28522,24300,27575,14464,26465,14546,24323,24348,18521,16895,24360,16123,23104,13831,0]),(584719,[19005,22974,22360,32718,18179,17100,34836,17143,31640,29195,24314,22533,20290,25613,18935,27886,21593,26969,13747,24090,13215,14274,9303,28453,25377,22977]),(551322,[16084,9856,20454,28416,24728,29228,18477,11590,15324,24606,11090,23676,23628,13613,17532,24496,13965,29909,28479,31495,15419,23276,32128,13607,21127,29119]),(504348,[14452,23165,18604,21314,16628,23694,18296,16812,32896,19854,21616,14815,23663,9911,15130,20757,27462,5297,15973,24195,16567,35522,18934,9691,23633,15467]),(491624,[23667,31051,9338,26035,20440,14998,16557,8946,18335,32205,19894,19393,12789,21256,24105,4217,26245,17019,31686,16430,19277,11843,21150,16862,16039,11847]),(532902,[33827,26656,34064,30715,13052,29717,27895,15861,12486,10682,17698,16484,19151,17144,21798,15991,10784,14431,22903,9822,28123,24090,12583,23134,22415,21396]),(541661,[18324,28403,22768,14217,17233,19451,24415,13639,17231,9213,28496,25741,19911,15642,21033,27366,33893,22820,13939,21945,21493,16117,30481,31828,5373,20689])]
private def n2_7 : LNR := [(529981,[17819,15199,19736,21218,19626,20558,23361,25025,18363,16535,15444,22208,17081,21230,24389,16198,26586,21974,18271,20499,26471,21722,21449,18397,20614,20008]),(564489,[36812,22430,17808,11251,31172,23254,21105,27161,30485,18577,17038,16426,22284,33677,9028,13028,17352,23380,14832,26382,19620,21978,28963,18837,18530,23079]),(481123,[19665,13451,21820,11486,21212,21870,17499,14877,17842,20033,23055,21279,11296,27076,35345,28196,11285,15448,11868,9419,10948,19494,20725,14497,13707,27730]),(534498,[29820,26773,17907,15420,28042,23092,23139,24920,27680,13897,17564,10511,21161,29887,11394,12082,13770,27815,14334,20914,15988,15342,35772,11888,23463,21923]),(528811,[22394,14594,23771,20259,21585,22320,21616,14647,29090,25230,26132,22187,32116,6947,12028,21600,26356,10670,11822,14078,24081,33247,22821,8595,26725,13900]),(490590,[6727,18434,18786,21009,20457,8887,18947,19768,19689,15468,15022,22887,30347,32108,10813,31325,6240,27197,22222,18659,29471,19800,14797,20361,17411,3758]),(532036,[11439,23832,29368,13970,15149,23310,14493,25633,19923,28447,9140,11057,34229,22964,22934,11405,28109,15382,25508,12565,11626,16759,17846,34060,27422,25466])]
private def n2_8 : LNR := [(542149,[20182,16352,16358,21675,17747,18623,20123,24660,23719,15803,17313,23593,16681,21677,20468,23467,25613,19385,22786,17453,26276,22474,20627,20968,24255,23871]),(482144,[21294,5910,18763,12449,27739,17972,22060,10447,16166,21425,22849,21732,14823,27858,33027,23806,15096,14448,13554,9930,10828,21298,19312,17637,17623,24098]),(487507,[21036,9322,24220,8560,25131,19053,16221,12024,19332,21587,24865,22982,12167,29369,32831,23239,14224,14410,13166,8987,11630,23710,19207,17724,18589,23921]),(578847,[15858,10625,25480,23689,16375,27331,18469,14097,22705,29528,17472,25249,18816,16233,18166,25210,12247,28653,38119,34738,17487,25534,31294,20564,19270,25638]),(479282,[11834,17617,20902,19889,18254,21472,21924,11876,29600,15161,27423,12757,25101,12929,14722,14049,26254,6318,19789,26964,18042,26063,14778,3620,24149,17795]),(559700,[19508,31300,22768,9593,11353,24844,26778,17220,14040,13025,32920,32455,25906,18957,17414,21806,31370,28613,18387,16773,21021,22952,26072,22260,7784,24581])]
private def n2_9 : LNR := [(520008,[18588,16672,15117,18873,16735,20150,23456,26306,19727,16288,15098,23080,16134,20794,18902,19479,24366,19500,22172,18118,25160,21086,19794,18723,21506,24184]),(555695,[32926,21578,17478,17120,24292,26162,29053,23335,32740,16597,21534,10188,24428,34369,11555,13416,15835,18859,18845,22639,17792,14239,31937,18939,18726,21113]),(566562,[18419,23095,21246,30967,15858,17255,25592,14799,28113,27036,19086,25915,15422,27544,22378,25535,27867,33765,3887,27810,18459,13392,9905,21767,28414,23036]),(533412,[29780,17865,11550,19403,15119,12489,19430,31893,12123,18159,27015,7223,29205,16411,35487,19142,16906,23479,21890,34971,20658,17471,17862,18549,22097,17235]),(576633,[29685,29047,36526,28262,26531,27586,26843,15611,16543,9872,16507,19693,20428,13260,24817,20700,12314,15389,19670,15714,36063,23934,13036,25491,26910,26201])]
private def n2_10 : LNR := [(548679,[19574,18487,20199,21749,18914,19158,22526,26609,21033,17819,18300,23254,17394,24509,21305,23705,27093,20151,24438,17658,24726,19283,19935,15019,23318,22523]),(465515,[12432,19378,18326,22085,17700,4628,14971,21661,17416,9739,12723,27975,27330,25771,10487,27716,9127,21692,18978,16874,19347,23960,20141,25471,16012,3575]),(576138,[22313,22349,26139,33641,18958,14900,26337,16114,29531,25915,24533,28137,19146,24574,20898,19782,28075,31745,9857,27517,8989,15457,8583,26685,26221,19742]),(520948,[21308,31498,9709,26876,24799,15862,19192,18887,21346,36260,16660,30566,15671,13697,25363,9495,20197,13447,23300,13996,23772,12390,27165,19112,14453,15927])]
private def n2_11 : LNR := [(534368,[23050,18866,18108,21249,18889,25782,24029,23151,24516,14883,15002,21314,16947,18970,24509,21648,24255,20586,22867,17923,20389,23902,17555,21422,16194,18362]),(545293,[35915,16975,22025,10963,29366,24291,20654,26820,28259,23580,13454,15776,22744,33438,5717,18531,17051,17060,9952,28374,25841,15733,27405,20047,9455,25867]),(517244,[11338,11261,20494,29104,25342,18898,27929,21604,28984,21426,29384,13174,34241,8571,15526,17804,25932,5335,15168,17988,18634,28232,20981,9727,21951,18216])]
private def n2_12 : LNR := [(537796,[22562,21549,17632,22081,15277,18824,14229,23611,20699,17792,20302,24005,16985,24502,17115,23470,23694,17309,26179,20328,19499,20231,21302,20075,24451,24093]),(535685,[21746,2856,25684,20843,14099,21346,26418,14500,19268,25424,11789,22828,17001,11741,18234,19450,13914,29032,31280,30125,15881,23545,34496,20982,18007,25196])]
private def n2_13 : LNR := [(564601,[21483,18541,21817,22981,21596,18501,19204,25151,23670,19190,24661,20331,17419,25963,22421,22256,25059,19631,30153,20853,23298,20294,19279,19973,19374,21502])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 16384 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 268435456 20452 10875391904 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 268435456 20452 10875391904 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 268435456 20452 10875391904 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,2,3,5,6,7,9,10,12,13,14,15,16,20]
private def cSh3 : LNN := [[11,1,1,2,3,4,6,7,9,10,11,7,11,2],[1,11,0,5,6,2,4,10,7,8,9,9,8,4],[1,0,11,4,5,6,3,9,11,7,8,10,9,5],[2,5,4,11,0,1,0,2,4,5,6,7,8,7],[3,6,5,0,11,0,1,6,3,4,5,11,7,8],[4,2,6,1,0,11,1,5,2,3,4,10,11,9],[6,4,3,0,1,1,11,3,5,6,2,8,9,11],[7,10,9,2,6,5,3,11,1,1,0,2,3,7],[9,7,11,4,3,2,5,1,11,0,1,5,6,10],[10,8,7,5,4,3,6,1,0,11,0,4,5,9],[11,9,8,6,5,4,2,0,1,0,11,3,4,8],[7,9,10,7,11,10,8,2,5,4,3,11,0,2],[11,8,9,8,7,11,9,3,6,5,4,0,11,6],[2,4,5,7,8,9,11,7,10,9,8,2,6,11]]
private def cU3 : LU1 := [[(1,7,9,20000),(2,8,10,20000),(2,8,10,20000),(1,7,9,20000),(3,6,10,20000),(6,10,13,20000),(6,10,13,20000),(3,6,10,20000),(4,7,12,20000),(4,10,11,20000),(4,7,12,20000),(4,10,11,20000),(5,9,11,20000),(5,10,12,20000),(5,10,12,20000),(5,9,11,20000),(3,6,10,20000),(3,6,10,20000),(4,7,12,20000),(4,11,12,20000),(4,11,12,20000),(4,7,12,20000),(1,7,9,20000),(1,7,9,20000),(5,9,11,20000),(5,9,11,20000),(2,8,10,20000),(2,8,10,20000),(6,10,13,20000),(4,10,11,20000),(5,10,12,20000),(4,11,12,20000),(4,11,12,20000),(6,10,13,20000),(5,10,12,20000),(4,10,11,20000)],[],[(6,10,11,20000),(6,7,12,20000),(6,7,12,20000),(6,10,11,20000),(8,11,13,20000),(8,11,13,20000),(6,10,11,20000),(6,10,11,20000),(6,7,12,20000),(6,7,12,20000),(8,11,13,20000),(5,11,11,20000),(5,11,11,20000),(8,11,13,20000)],[(6,7,10,20000),(6,7,10,20000),(6,7,10,20000),(6,7,10,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000)],[],[(7,10,11,20000),(10,11,13,20000),(10,11,13,20000),(7,10,11,20000),(7,10,11,20000),(7,10,11,20000),(10,11,13,20000),(10,11,13,20000)],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(546163,[22882,15380,27017,25524,19107,22025,22350,16204,19543,24803,20565,20228,18816,17290,20604,14638,24652,22467,23612,22922,22515,23982,18735,20426,21205,18671]),(588597,[29573,33408,15499,20196,24548,11609,13608,21325,25181,27180,4780,22601,20986,26378,19121,21248,31033,18955,20782,31614,27542,19571,22327,27789,34221,17522]),(542215,[33184,32555,15442,19253,15608,24853,8571,19930,22187,24636,8687,17219,22501,24539,10550,21830,24813,23633,17410,26311,33977,10254,18880,28883,27337,9172]),(515594,[10049,14650,19249,31233,33478,10016,22737,26556,21545,15533,25532,10323,22698,21696,22513,27952,23603,18468,12771,13680,26642,22509,13818,28368,17571,2404]),(533153,[4255,29583,21629,10509,22725,29254,7735,25658,7802,13369,29673,16318,18247,18463,28134,10880,20649,24918,26633,28413,21948,26776,20731,23991,23553,21307]),(571227,[18529,13835,14061,16810,15374,21661,33665,24521,21436,18672,23291,29048,33061,20226,14180,20463,7988,36521,9929,29534,30975,29439,21400,18153,24925,23530]),(496587,[33959,13010,15870,15357,32009,15362,18750,24560,16883,25773,20524,21445,16543,22019,24224,7508,18415,21342,9718,14585,7409,14779,32271,8937,22095,23240]),(541669,[13813,21549,16863,18647,31697,30241,25391,7165,27318,24407,13533,17537,16236,23792,30739,22433,17371,15077,22235,18024,35522,12168,16519,14082,14281,35029]),(611040,[23988,20459,28342,16287,20416,36519,25094,26627,26782,24436,21764,12144,23986,26304,13656,29504,31953,18380,16622,11640,14741,31259,31453,33275,17996,27413]),(521772,[23689,29676,25792,23534,9553,14371,13187,20921,21129,20015,29299,16810,36151,28825,20420,18472,28673,12417,17304,19683,16224,18666,7679,5250,15910,28122]),(579300,[31042,30605,31152,21846,14729,11176,26220,15348,7127,25997,30344,21793,15260,21588,29666,33218,6109,19303,25867,17098,22853,19402,30326,26063,22899,22269]),(514871,[4174,16333,21004,16520,27633,21507,15949,10623,27438,32851,7967,23539,22964,24708,30508,26492,13401,19054,27498,15749,26985,14476,16387,10959,16655,23497]),(572490,[28287,28208,36414,21262,14877,15439,21574,26653,25188,20079,30456,20294,16368,15642,22932,27728,3175,17323,31815,21690,28057,12585,33642,17339,20009,15454]),(535230,[11029,17144,21470,34821,33477,9816,20854,26466,26865,18254,31429,13373,20178,14487,24746,25519,21933,23634,7399,23079,20825,12095,11692,28738,18736,17171])]
private def n3_1 : LNR := [(544821,[21446,19336,23091,26071,23868,26671,24490,19001,15490,20232,16708,20295,23814,18596,17592,19555,20346,23475,26253,24023,18434,17411,19624,18704,22171,18124]),(547808,[26511,13297,13722,8886,20814,20561,24739,17788,26579,21711,37345,31012,16937,25834,14255,23476,26603,21196,32036,23029,14277,17045,12383,22137,19409,16226]),(520610,[20633,26352,19821,19773,10362,23214,23303,17943,23711,9694,13791,35241,22842,11031,34740,20976,28893,20320,16068,15660,12870,21665,22979,20222,15879,12627]),(499769,[32208,9342,22890,17160,29738,23049,11135,23516,20529,18456,19807,20359,12003,23103,22572,11680,18323,19065,8752,24748,15418,20663,31525,7975,16063,19690]),(535363,[14577,16330,22383,33872,30787,9842,24221,23624,23160,20133,29874,11202,19813,20212,23575,20169,25080,24633,11174,20502,21705,18356,15329,30994,13261,10555]),(544181,[26664,22090,11180,16005,18115,14540,32377,29382,22765,17501,17819,17155,27839,11987,15447,17078,11149,32141,19244,19167,28245,31029,16551,18621,19990,30100]),(524884,[23832,23634,25197,22942,9404,17517,15353,21870,17509,17096,26224,12357,36933,30856,22075,23928,27307,13955,18683,18215,19252,21393,9616,5585,19671,24480]),(564510,[10971,27831,16271,19644,29252,27639,25586,5814,30741,31612,18307,19621,15408,29000,29388,21240,15326,22956,24751,17124,27561,22979,22126,14379,15066,23917]),(516275,[15195,16078,16917,27799,12568,21422,24135,22554,21701,10773,16006,18707,9029,27887,19540,14870,17145,11162,23592,20104,20943,14707,19801,29434,27133,37073]),(602077,[21905,17209,19541,24381,22777,31459,11613,27792,28862,30757,23646,15218,30189,13191,18526,27715,24054,17963,25392,13955,12506,29552,29640,32520,21641,30073]),(609993,[15746,12747,25564,16693,21555,29705,22576,30171,24257,28616,20976,19339,32311,21024,16138,31781,32077,19234,20932,12514,19041,21924,38464,30695,17618,28295]),(489277,[14839,10533,18135,30728,9044,16742,21986,20421,26104,10966,14305,21946,7581,30504,13329,13054,16489,13084,26995,14658,18279,20808,19791,25874,25528,27554]),(575587,[25238,13979,11073,17761,17544,14355,31131,23940,21669,16544,21656,23806,30447,15319,19412,16844,17752,37828,19170,20627,37508,27047,24145,18544,22165,30083])]
private def n3_2 : LNR := [(543997,[20730,23316,22508,24863,28024,23547,24875,18891,15608,17945,18127,23254,21323,18241,15789,19549,20674,20183,24399,20390,18370,19455,20853,18598,23999,20486]),(571944,[25947,18804,12401,17362,19706,13697,28427,25375,23315,13994,18775,23721,31320,16751,17348,17622,12523,34732,18636,21980,30694,34717,20009,21674,21649,30765]),(515525,[21348,24667,19480,20634,12291,22447,23459,14714,29888,6504,11138,28479,18181,7624,36192,23588,24240,18744,19647,19917,13082,24633,21252,23433,17135,12808]),(486882,[32265,12393,25492,11069,28596,20940,13687,23046,15686,17426,16036,20242,17050,29096,23103,11524,13031,15682,9140,25024,12992,19799,25220,15545,11776,21022]),(505135,[3380,24436,27304,8467,18144,21037,13009,18362,11541,21111,27243,10093,18164,15728,24082,6744,22044,27244,26172,27066,19788,25693,20419,23557,24761,19546]),(609759,[21690,13384,24557,22056,26609,32449,12821,25809,30707,25578,26133,20237,28885,16607,18897,26811,24717,12508,20215,14473,17363,29847,30296,31989,27150,27971]),(574386,[27210,28057,31042,21903,14585,8104,23553,21389,11929,27416,29435,24086,22031,20071,28252,28153,9166,20067,24772,15796,23784,8709,30447,26212,22200,26017]),(526489,[12519,25210,7725,22252,26412,30021,19093,9554,26685,31481,18603,16726,20468,22492,28433,22309,11238,18545,24393,16261,28683,17869,21298,12855,12262,23102]),(522526,[13589,14349,17178,28974,9221,20441,25887,28098,22167,14622,14927,19822,9580,35238,18583,12446,20969,13156,27314,15725,22168,18767,25407,25746,22142,26010]),(526731,[23437,23057,25596,29277,13209,8609,15100,12148,23153,15603,26835,14488,29166,24828,14628,27954,33674,15553,14248,25136,19137,23512,17855,1450,20673,28405]),(583087,[17152,24358,24755,16306,24974,30339,17478,26571,28098,28384,21699,15497,22186,17444,12063,31971,24494,15976,14396,10632,12191,31377,26786,34243,22536,31181]),(491942,[22110,23811,20007,18351,8205,20369,27098,14391,20443,15627,16035,31403,17460,6303,29773,20401,26450,10555,12624,17286,16842,26851,24053,21361,17010,7123])]
private def n3_3 : LNR := [(539105,[21161,22776,19494,26840,24217,23197,24946,20400,16036,19606,18902,20170,23854,17700,14398,19218,21640,18590,24274,24189,17028,18726,23600,18057,19948,20138]),(547001,[25829,12862,9077,6084,19764,18118,27515,21782,21469,23866,31683,24813,14591,27413,17642,28151,28916,17753,34275,26159,15950,22395,15137,21785,17343,16629]),(571623,[32324,31237,16603,17429,20581,22982,15892,19281,23891,25091,11636,16828,20727,27460,18765,17794,27835,24050,17563,26486,30938,11484,21075,28021,32998,12652]),(550374,[28209,11817,12846,12911,21903,18062,22087,14336,18643,27143,34536,31158,12715,23016,16485,24854,29522,25564,33851,25730,17398,21204,10429,22138,15167,18650]),(525861,[14812,17817,20222,30449,31768,7289,22629,29166,24722,19477,30048,12967,18676,13658,26624,17867,24921,17855,13951,20029,26786,15301,12724,28467,13867,13769]),(538915,[22664,16386,14994,12821,17990,14172,28791,21110,26010,12949,14114,19813,34469,15463,14735,19943,12093,37190,19840,21118,29147,25362,19109,22132,17677,28823]),(511966,[22186,24528,16608,19557,9940,27667,26771,15804,21622,14257,13453,26356,17946,7655,36267,23359,25505,22435,15291,17198,9632,22021,18505,21942,22879,12582]),(479526,[30622,8415,28084,11802,30477,18825,16095,22153,16543,22614,10892,13577,13051,24018,23769,14411,15249,22383,11177,22466,11541,20626,24425,13898,12717,19696]),(512392,[6202,24998,9638,21721,23689,30472,20611,13800,27214,36370,18332,22468,18467,22054,23926,25505,9820,14069,14166,20509,29716,16311,17409,10790,10771,23364]),(504820,[13425,11968,16167,31531,6835,17414,22031,23460,21915,16740,15944,19913,8242,31858,18133,12885,18623,19902,24471,15085,17544,15738,22278,27187,25326,30205]),(552243,[7805,27298,13494,22077,32571,25086,19285,10478,27684,34787,16112,30199,19539,24897,27282,21480,12519,17411,21634,16831,27821,20814,21618,12823,15573,25125])]
private def n3_4 : LNR := [(542738,[21175,19470,20287,23065,24000,24066,26887,15938,14759,19550,19489,17302,23705,17232,18393,21091,24387,23779,23234,19971,17979,16983,24860,19317,23447,22372]),(513974,[26225,12790,11476,7376,22539,16618,21044,14884,22489,20541,32747,30327,13113,19097,13722,28782,24954,17714,29424,23678,15268,16438,7883,22436,22000,20409]),(581325,[32512,26126,20525,20650,22459,17671,12917,18664,23210,32811,7163,23123,23043,24103,19395,16336,27763,24114,21044,25569,29266,15657,16070,30351,35610,15173]),(475791,[30898,9986,23830,11709,29018,17010,14140,30303,23133,23331,14005,12428,11237,20653,23274,15773,12450,21689,16699,16786,11414,17271,29583,4871,16702,17598]),(498561,[4778,30428,29622,7193,18600,24609,13618,22987,15135,19929,27807,21699,17841,14633,14667,8611,17984,25022,21495,18079,20400,20438,19060,20296,27499,16131]),(557465,[21708,17490,14908,18888,16395,18418,26095,30554,19801,18393,17546,25460,31256,16445,18465,19917,8982,40287,14423,23877,27681,26821,15078,19375,17791,31411]),(495760,[14872,23797,22527,16284,8508,19424,24748,18741,27106,17594,8075,32015,24859,8331,34505,22831,22645,18050,17137,20116,7324,15910,20647,21897,16399,11418]),(589968,[32285,32632,29868,25335,13916,11735,24883,21377,11000,24510,30336,16925,17670,22682,26463,33601,2846,17672,29947,23518,27346,19432,30061,24851,21598,17479]),(568041,[8357,24303,16213,21378,32756,27824,23607,7863,28046,31294,17883,23901,17156,27486,29867,25099,16662,16920,20403,19930,33465,22187,20786,11866,14057,28732]),(494395,[9621,14502,12432,32398,7430,21800,24099,24356,20990,15184,13520,18091,8338,33900,13806,16838,13496,11938,23719,16425,17101,19431,21939,27029,30965,25047])]
private def n3_5 : LNR := [(545699,[20434,21354,21496,25169,26585,23995,25566,21952,16845,19448,18370,21722,24217,16881,16794,19905,22392,18360,25599,23672,19569,15989,22412,15929,20848,20196]),(569228,[29675,32277,17119,19167,19568,17526,10655,19917,27956,27142,7145,18240,20667,24309,16325,19815,28312,21026,19391,35057,30213,13541,21714,29353,26945,16173]),(514027,[21893,27006,19168,20632,11049,23054,23329,16060,24176,8655,10467,25716,18711,6928,34896,23298,27346,16691,18196,21830,14501,29599,21391,21586,14522,13327]),(560082,[15672,17725,26190,34578,32812,13471,20877,31442,25418,19505,29976,16001,16092,20328,25938,25469,23236,29586,9902,21548,21524,16504,10564,25693,17817,12214]),(522237,[3457,20826,28936,7790,22387,16126,12792,18768,13436,22902,21895,17621,22618,16332,27218,11399,23812,27250,29590,20528,21775,23020,21182,20332,29570,20675]),(578517,[24005,18220,17907,15819,17068,18410,33510,28595,33499,15890,24520,20486,26984,15923,17170,16925,8142,32703,19037,27905,30258,30080,23633,15076,23221,23531]),(531624,[23293,26732,25541,29023,8773,15855,12243,14431,22348,17368,27769,14149,27883,25508,17728,25120,31550,19442,15582,18317,19431,23622,13775,0,23459,32682]),(586167,[31116,29914,32662,22197,17612,9919,26385,19067,8935,23894,25681,22807,17912,22818,28262,29984,9250,16627,27658,17724,26879,19720,30415,28165,19234,21330]),(576955,[20933,15836,27835,18243,20003,31308,11481,26268,32900,25067,22992,18809,33343,16721,11152,28305,22615,19142,22099,11651,14990,21071,28715,32317,15547,27612])]
private def n3_6 : LNR := [(531375,[19782,18637,24539,25216,20153,26083,23787,18795,18178,19635,18013,20039,21663,17135,15014,22615,20023,25494,20952,23003,17242,13289,20387,19507,20675,21519]),(505430,[2735,29837,26325,3666,20104,21775,16135,18103,11683,21422,27626,15542,12715,16123,15262,15225,24687,25105,17679,21374,19484,26379,22266,22997,29306,21875]),(502520,[18920,23277,16966,21484,10986,23651,24730,22238,18136,16233,9527,29384,18161,5896,37281,26377,23030,13925,15483,19113,13280,26929,16727,20391,18585,11810]),(488181,[27443,11378,21846,12912,27919,16487,12285,24586,18839,19535,14925,19517,12524,25646,24060,16630,17240,20850,9703,22498,12643,18218,37101,8489,14181,20726]),(517579,[11542,17222,18121,30797,31368,9294,24267,26943,23927,15177,31464,12330,20366,19181,22916,24474,24526,18071,6770,18995,25842,13439,15358,28019,17256,9914]),(549373,[11770,16375,17778,35328,12738,18591,23631,27557,25386,12286,15412,28116,6085,36953,18852,13994,19022,17509,30556,15314,17498,23437,24714,24480,30612,25379]),(616885,[23654,14975,23793,23308,24804,36539,9687,24359,28463,24956,25361,17384,31066,17476,20124,27676,24046,16539,20738,16487,17527,31666,30806,34985,21080,29386]),(607797,[31397,28691,33176,22754,16653,19717,25615,19634,13020,20698,32650,17873,18535,27055,32437,33750,4526,20731,27101,23634,20861,23078,26101,23819,24758,19533])]
private def n3_7 : LNR := [(537273,[21842,24724,23386,25588,24202,23292,24326,21623,18416,22460,18891,24324,21190,15960,13464,18489,18353,17925,22419,22511,16498,19245,16941,18392,21075,21737]),(577816,[28810,26173,22097,17585,20642,24097,12798,25951,18535,24294,6578,22778,26521,28138,20285,18559,27047,20223,21510,31543,35210,10710,18987,30714,28045,9986]),(565817,[29206,33796,12420,21028,18549,18214,9691,21947,24284,28094,9078,18442,20372,24053,15248,19096,29331,22500,20172,30548,29149,16624,25157,27418,28352,13048]),(568245,[23522,14776,16320,12126,23000,18983,19695,20292,23220,23357,28954,32952,12742,27337,17755,30739,29529,26068,33140,26572,15317,22220,11608,23449,13747,20825]),(541083,[17538,20695,25615,30470,32143,13599,26667,23924,27846,16207,29200,13990,18522,23375,26367,22093,22260,28274,9947,11117,20440,13815,5178,30402,21882,9517]),(510241,[6290,30929,23992,8984,20660,21915,8354,19104,11273,18219,30467,17725,17056,14943,22290,6251,19144,30739,24962,22143,19084,22553,21533,22401,26047,23183]),(551005,[13736,27384,14611,18117,26147,34083,27392,7895,25571,29086,23416,24541,21459,29372,26918,22720,17111,17161,15766,15242,30688,13834,22879,11301,12762,21813])]
private def n3_8 : LNR := [(533589,[22438,22024,16840,27034,21035,25758,24640,17098,13244,20876,21891,16754,23280,19299,17381,19598,21749,22880,22160,21470,17362,17621,19616,18583,22674,20284]),(538860,[24365,10435,10186,12062,21861,20561,19597,21210,19359,23637,33352,34172,11055,19518,14210,32306,27291,16447,28173,27489,20803,21574,11050,17898,20521,19728]),(565098,[32015,31435,13582,21014,18786,22453,6137,25891,21118,27648,8694,22298,18382,26499,16937,19834,24270,25197,17541,25946,34226,17222,17609,27848,29414,13102]),(524465,[21729,19911,20823,23900,6945,23536,26800,10233,24726,16138,14674,26717,18439,3300,33943,19146,30139,14624,18120,22321,19198,32582,26349,23375,17596,9201]),(466846,[30750,7670,24072,11399,28077,17617,16060,21294,15000,28706,14337,16709,14092,20962,21349,12936,18117,19145,8954,14075,12722,17571,26896,10957,17347,20032]),(533160,[19642,20570,31233,26025,13816,6372,14477,15649,20590,18769,22295,14673,31721,28303,19460,25293,31824,13147,21008,24213,21985,29719,13137,3965,18849,26425])]
private def n3_9 : LNR := [(542201,[20080,22300,22698,27038,25752,22115,25158,22270,16086,19686,16460,20992,21567,19036,15220,21884,21812,21875,26336,20594,17488,18867,20974,15820,21180,18913]),(539877,[24917,11897,14379,9242,20924,17647,21691,19049,23590,18302,31433,31672,11959,21383,12987,30771,29877,21428,32118,25643,21914,18482,14330,21280,13070,19892]),(573970,[23338,23491,16985,12727,21415,20959,35632,24313,22903,15335,19024,30328,30125,20998,11447,17428,10656,30844,8928,22019,30553,35922,15883,19009,27564,26144]),(519099,[19727,24129,17046,20789,9262,25056,24599,18672,19720,10297,10276,30990,20789,15402,37348,25591,26158,19933,17354,18051,14505,25418,22966,22676,14459,7886]),(581710,[21523,18863,24034,18224,27577,29454,12396,21906,30455,20476,20711,19951,33967,16655,13459,27737,21757,12896,23027,9400,14097,29338,30555,33483,22371,27398])]
private def n3_10 : LNR := [(537649,[21778,26639,21761,25233,26288,23026,24897,20698,17725,18323,18697,23870,19253,17208,12649,19061,20448,20284,21535,19665,16708,21038,19190,19177,21414,21084]),(524541,[3442,29126,25009,9777,20656,21919,10317,20203,7716,17544,27518,12504,19885,16356,25964,9665,22112,30342,27112,26647,16882,24271,24189,22232,30910,22243]),(581074,[19484,13821,17086,16551,18864,15070,34098,22073,24440,18760,19390,26601,32335,18572,16954,20835,11943,35562,11132,30166,29304,30092,24116,19772,26896,27157]),(529517,[17404,11474,14263,34882,7756,22923,22283,25518,20793,16508,21649,23143,12127,35380,21019,10195,19526,20867,22138,14063,15906,17668,23357,23225,29067,26383])]
private def n3_11 : LNR := [(531361,[22949,18867,23658,22585,21615,24303,18660,20997,15851,19344,19455,20612,23916,24021,18944,16267,19802,18418,23424,22314,20493,23672,15985,23336,11695,20178]),(517899,[24599,8994,12088,6176,21423,24221,18571,18335,19528,16938,35002,29574,19554,18022,17195,29574,22605,15257,31984,26997,17248,12261,9392,18853,27827,15681]),(535136,[16163,19451,21560,26852,32704,4162,22804,25644,22859,19689,27505,18123,19067,17830,28475,19240,25625,22710,9353,14608,24281,10696,12729,34395,15291,23320])]
private def n3_12 : LNR := [(531655,[20862,23119,16643,27049,21166,24111,21973,20438,14569,21831,20566,17741,20912,20163,13709,22238,20083,21039,22587,24877,18035,22976,22642,16614,18005,17707]),(486864,[31703,11368,18647,7073,29126,17319,23407,29757,17256,25586,15107,14600,19966,25016,27352,9486,13889,10009,17835,19387,7285,22421,23206,12584,20524,16955])]
private def n3_13 : LNR := [(533180,[24731,23304,24035,24934,24804,22217,21514,19568,20069,15874,20100,22671,19289,18414,14219,15073,19126,19610,25761,22310,21930,18452,19709,19717,15898,19851])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20783 11230260314 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20783 11230260314 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20783 11230260314 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,3,4,5,6,7,9,10,11,12,13,15,16,20]
private def cSh4 : LNN := [[11,1,0,2,3,4,6,7,8,9,10,7,11,2],[1,11,0,4,5,6,3,9,10,11,7,10,9,5],[0,0,11,3,4,5,2,8,9,10,11,11,10,6],[2,4,3,11,0,1,0,2,3,4,5,7,8,7],[3,5,4,0,11,0,1,6,2,3,4,11,7,8],[4,6,5,1,0,11,1,5,6,2,3,10,11,9],[6,3,2,0,1,1,11,3,4,5,6,8,9,11],[7,9,8,2,6,5,3,11,0,1,1,2,3,7],[8,10,9,3,2,6,4,0,11,0,1,6,2,11],[9,11,10,4,3,2,5,1,0,11,0,5,6,10],[10,7,11,5,4,3,6,1,1,0,11,4,5,9],[7,10,11,7,11,10,8,2,6,5,4,11,0,2],[11,9,10,8,7,11,9,3,2,6,5,0,11,6],[2,5,6,7,8,9,11,7,11,10,9,2,6,11]]
private def cU4 : LU1 := [[(1,7,10,20000),(1,7,9,20000),(1,8,10,20000),(1,7,10,20000),(1,8,10,20000),(1,7,9,20000),(4,7,12,20000),(4,7,12,20000),(5,10,11,20000),(5,10,11,20000),(1,7,10,20000),(1,7,10,20000),(4,7,12,20000),(1,10,11,20000),(4,11,12,20000),(4,11,12,20000),(1,10,11,20000),(4,7,12,20000),(1,7,9,20000),(1,7,9,20000),(1,8,10,20000),(1,8,10,20000),(5,10,11,20000),(1,10,11,20000),(1,10,11,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(6,7,12,20000),(6,7,12,20000),(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(7,10,13,20000),(7,10,13,20000),(3,10,11,20000),(6,7,12,20000),(7,10,13,20000),(7,10,13,20000),(6,7,12,20000)],[(3,7,12,20000),(3,7,12,20000),(4,10,11,20000),(4,10,11,20000),(3,7,12,20000),(3,7,12,20000),(4,10,11,20000),(4,10,11,20000)],[(4,11,12,20000),(4,11,12,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(4,11,12,20000),(4,11,12,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[(9,11,13,20000),(9,11,13,20000),(9,11,13,20000),(9,11,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(297536,[8834,8161,8430,8344,10002,8426,8686,11425,10409,9398,10973,8977,10417,10440,11464,8775,10044,10699,9447,9926,9095,8017,10192,8611,9493,8696,9015,7836,5293,7644,10505,9862]),(333683,[8363,13133,10444,5054,11594,14115,9465,10669,16979,8589,9444,12650,11629,8328,10742,9014,14899,16241,14146,11507,8903,7143,4422,8722,10267,10080,9463,7463,13244,14270,5998,6703]),(300184,[7321,11789,10945,7185,13567,13091,13587,14585,5379,9390,10619,4470,8497,11365,8082,5843,6981,2721,8593,12031,8940,8875,6299,11213,13253,8283,11578,10661,11871,7968,3465,11737]),(304189,[11790,11762,7855,10770,7002,11973,4437,6394,3301,8340,5685,10656,12012,14634,7410,15177,13750,6766,10704,7538,12728,10954,5974,12964,12402,9392,7936,4997,9309,7465,11598,10514]),(341387,[13385,1989,13744,10364,7834,10174,5854,12542,11280,13706,5378,10167,5794,17453,7218,11026,13067,11216,8619,15043,8103,10735,12951,6868,12235,12349,12650,13175,10052,12425,9865,14126]),(334733,[12322,9743,9369,14610,11140,9072,12023,11713,14391,11218,8351,11056,13541,11869,14670,5631,9797,8831,5773,4340,7552,18839,10279,11155,11777,6303,12008,9333,10436,11322,11302,4967]),(324488,[9960,8323,8039,12783,14299,12775,7043,10531,3684,10384,9748,14470,10306,8457,15756,11581,5436,11263,3812,9965,12115,4373,14838,12233,8562,13431,8682,9977,11787,13547,7118,9210]),(329217,[9912,11632,7205,15451,6976,11011,13430,5016,18864,9596,11066,10112,13669,7873,9722,11384,11821,5914,6705,10710,11137,4276,11265,8711,10978,10314,12400,11995,12806,2545,10600,14121]),(318808,[10176,15250,18146,10879,11838,7198,13478,9130,9675,11238,7421,13090,7405,7844,9547,6538,7776,7110,12561,10400,12153,10195,11568,5409,4923,8622,8257,2521,10368,10689,15021,12382]),(329490,[4499,8528,13015,5892,10378,10099,10429,6306,7661,9336,9903,9145,14376,9085,9823,11176,5595,12985,15447,7100,16217,15042,12563,6848,14363,13253,14917,14245,6604,8903,7235,8522]),(317073,[6665,9434,9259,11246,10205,3900,11621,14413,11749,2051,9660,6943,14199,7681,4755,14990,7468,10166,12227,7356,7291,10019,12136,13600,9095,10294,4693,11726,11304,16035,11856,13036]),(323340,[9624,13287,4522,14365,5979,8655,12158,7740,13203,9070,7247,7899,9884,11056,11438,10952,12101,10694,10333,8596,9448,4900,9448,7705,5176,12206,19806,13675,12661,4675,11465,13372]),(307204,[10429,8081,6641,9123,4268,11283,14157,7317,7849,12630,11492,11428,3649,7814,6527,6380,7479,11742,13951,11211,8529,5808,11280,15893,15110,9027,8240,11548,10628,8748,14725,4217]),(309251,[13117,9428,7306,13519,11395,11208,7480,3550,3379,9304,10424,9547,11117,14485,7655,14045,14843,10066,10523,5908,9875,11278,3582,9802,12506,11899,7756,4436,10386,7858,11876,9698])]
private def n4_1 : LNR := [(307530,[8720,10203,7975,7922,8285,9264,13020,11764,9293,10035,8802,9122,10377,12457,10126,10062,10228,11815,7765,10244,8968,9742,10437,8272,7856,10487,8087,8746,8139,8487,10701,10129]),(298351,[9875,12652,11954,6894,13465,10927,9294,12776,8033,4939,9136,5747,8602,10832,9210,7135,6025,4574,6852,15306,6264,12233,9577,14234,12230,9207,12121,7907,11733,5604,3887,9126]),(328180,[12235,8414,9542,14678,11076,6934,11535,13541,13081,9884,11123,8713,11358,9792,15506,7862,11941,8568,4063,4565,10492,12305,7811,11210,10915,5803,15722,8131,8384,14205,14301,4490]),(294428,[14401,11506,7794,8889,5979,8449,4995,11963,9168,11841,15712,8713,11345,4310,7567,6715,8488,6671,6904,10229,15096,10555,4610,9301,4951,12773,5194,13674,7055,10852,8426,10302]),(322184,[6352,8715,7089,13938,15058,12657,6804,9493,6364,10301,7703,12685,6216,8708,15553,11385,9460,10558,5700,10545,11810,6150,16474,11437,8647,14614,7888,10907,9872,14077,7125,7899]),(339869,[15412,5680,14903,9594,10493,6079,4489,12356,12359,12743,11719,11471,8539,18294,6358,11944,10063,11715,12679,14215,6915,9241,13270,5357,11572,9318,11753,13381,8707,10009,8453,10788]),(310022,[3796,5297,10575,4468,10747,10629,10186,3976,5552,8573,8086,8691,13378,8295,10314,11377,5588,11760,11469,9364,16257,14628,10102,2972,13600,12239,15988,12823,9963,10519,11988,6822]),(318340,[8633,7219,9459,10860,10279,5723,11769,12739,10839,1130,9992,9323,12732,7201,6783,13497,7094,8718,13231,6351,5250,10548,12441,14274,10321,10928,5429,13077,11289,15245,11713,14253]),(320371,[10650,8890,6630,9493,10375,10195,14962,6590,12180,15541,9012,12887,9077,5092,4067,8176,14098,6608,9477,12539,8821,7443,11368,12880,14881,10687,7938,13535,10589,6249,15659,3782]),(344300,[10488,14229,11922,16538,6939,9766,12357,6112,13920,7737,8681,10774,10669,10043,15999,11746,9526,8659,10470,11554,13239,5684,8011,8496,8123,10820,13022,12174,14960,991,12835,17816]),(310415,[6241,5877,12184,9025,11815,7539,10385,11769,9653,7645,10414,9693,12378,5834,6853,10452,7663,9724,9959,3249,3613,10363,8859,13905,7933,8391,6429,14505,12527,12863,14054,18621]),(326809,[2342,10012,11022,6615,9411,7609,12385,7224,6669,13055,13051,8696,12850,7257,9370,13222,9771,9674,11620,10016,15367,14242,13148,5136,14790,10086,14947,12129,7682,11752,5995,9664]),(294435,[13844,11759,7865,9634,4287,8289,7594,7668,8371,10491,15143,8222,7383,8363,11260,4059,8008,6958,11066,10866,9781,13594,5356,8368,5149,13513,6453,15327,6932,13662,5554,9616])]
private def n4_2 : LNR := [(311301,[8336,9728,9584,9186,10407,12075,10753,11631,10319,9416,9466,10309,10043,10963,9486,9375,11410,12652,8065,8746,8366,10729,9719,7889,9957,10896,8464,8990,6453,6877,10783,10228]),(350454,[15212,7266,14392,9294,8787,8607,6547,13275,12557,15038,9328,11173,10429,18561,6066,13987,8757,10929,9341,14234,8363,7857,12853,6478,11322,10975,12481,13757,10071,12186,9525,10806]),(336308,[9199,9846,7474,13949,10295,6835,11292,11290,17876,11555,9890,8785,8848,13281,14847,9783,10162,6534,4070,5368,12616,15432,11061,14401,14270,7573,10697,8614,8494,13828,11934,6209]),(301477,[15569,7575,11462,9200,7633,7264,6767,7428,8570,9606,14399,8672,4897,5144,11444,5803,11169,11184,6452,12685,12744,14251,4214,9395,5106,11855,6101,13590,7968,10761,10162,12407]),(308098,[11023,12989,9070,14319,8112,10709,5545,6658,2155,9822,10057,9250,12964,13205,7186,14234,13611,7837,13614,6775,9953,10947,4565,9817,11806,9358,7693,4307,11728,8920,10889,8980]),(327207,[15753,13095,13288,6895,11306,12012,15529,8279,11403,10677,9964,9539,7611,8422,10137,9163,8519,5886,15574,7424,13601,11512,16696,7927,4556,9267,7677,3879,7067,11514,11419,11616]),(313515,[7276,8437,11699,5726,10533,8307,8596,4805,7392,9453,8319,8042,13144,2863,11532,12879,10438,10170,8982,9938,11495,13773,12937,3781,14807,10805,16792,11375,9381,10363,9635,9840]),(326329,[7977,8802,8790,12400,10517,4679,13630,13598,8271,2520,5808,14002,12682,8035,5786,10793,9525,10976,11419,9987,5221,11597,10155,11048,8414,10181,8577,12526,12423,16173,13509,16308]),(310745,[12170,9703,8254,8346,8149,10948,13493,8208,7381,14062,7738,10626,8358,7056,7132,5832,6725,12931,13765,12184,7934,6390,9750,16204,13049,5770,8797,14452,9932,5698,17338,2370]),(328487,[8455,10252,5439,9216,10207,5698,12076,10505,8551,18095,11507,9982,10188,6062,6701,6904,11989,12265,13626,14493,6910,9102,10640,16792,12001,9911,11427,11411,9255,7411,15952,5464]),(310453,[7857,8389,8323,10395,12067,2758,10857,13931,9140,2405,10424,14796,8563,8974,3168,11465,10077,9093,10191,3550,9635,11089,11731,10921,7613,8505,10138,12988,13985,10442,11083,15900]),(322121,[9293,9468,8364,14265,15520,12755,4438,10128,6409,7461,11131,14970,9990,7428,14326,11468,9146,8630,6134,12080,11937,4708,15683,11176,7732,11847,8157,10180,9224,11207,9866,7000])]
private def n4_3 : LNR := [(298592,[10553,7630,8133,7873,10769,9513,11218,10171,11931,8810,9151,9536,10528,9115,8435,10827,10369,11483,7989,8863,9980,8945,10508,8743,9036,9841,9112,8117,7187,6794,7799,9633]),(310898,[9330,11188,16858,9392,12836,12683,14086,11173,8038,5446,9560,7627,8495,11371,8896,6872,8312,3419,8450,15874,7014,11630,7672,13888,9975,8561,12982,9457,12717,4322,4422,8352]),(325682,[5912,13617,9793,3952,9009,14262,5929,11679,15878,7838,11902,14954,12184,10898,11523,6026,12452,13317,14908,7431,11927,5204,4220,9904,11304,8237,10655,10858,11768,13280,6318,8543]),(322930,[8416,11049,11379,9375,10283,15758,13607,15592,7852,7247,12462,4271,11671,13655,7216,6350,8387,5070,7281,15831,9557,13612,10707,11630,10244,7884,10333,9141,13979,7031,5931,10129]),(310734,[12160,12936,7748,10851,8745,7023,6393,7122,442,7944,15510,12732,8871,13802,5739,12626,15730,10715,11104,4690,10349,11633,8855,11772,10516,8891,10843,4405,12925,5650,10379,11633]),(320239,[13884,5544,14363,11911,3227,9650,6794,13872,10654,14099,10028,12494,8359,14080,6791,13141,8215,8651,11065,11016,6114,8289,11718,4077,15029,8447,10064,11652,8400,12986,5841,9784]),(345771,[10046,9769,10634,17017,15020,5369,12728,9220,15663,11970,11259,7428,9899,12785,12684,10045,10818,11872,5944,8117,15055,14215,5450,13942,12208,7573,12040,8476,7006,15984,9365,6170]),(287378,[12308,8802,12430,7410,7169,9360,7033,4103,9709,9089,14696,7579,7724,9074,7949,5939,9997,8333,3908,7512,7851,11755,6206,10785,2526,11375,5693,17150,8335,12158,11679,11741]),(331265,[10378,12582,10718,17181,7876,8415,10744,7628,16271,9868,9372,5448,9666,7473,13751,10820,7399,8981,10945,9842,11581,5183,7962,6705,12092,16049,10798,11616,14549,2287,12909,14176]),(337066,[14264,14235,12900,7866,12018,14156,14042,9109,10128,14243,7945,9080,6189,6621,10296,8492,9370,8913,14939,7634,13044,11335,14908,9106,6613,8370,8805,1687,7940,14758,12020,16040]),(336355,[9749,12969,5398,16215,7808,10855,10889,7883,14248,11629,10668,8303,11569,8173,15522,11784,8712,10864,10163,11475,8463,6270,8430,7527,9062,8995,13936,10748,14089,4377,11743,17839])]
private def n4_4 : LNR := [(315106,[11331,10952,10601,7733,9015,10447,11348,11250,10356,9035,9027,7510,10868,8567,10079,12555,9348,13468,7818,9692,7959,9500,9037,9116,9769,10911,10960,8958,8837,10171,10805,8083]),(306320,[8036,8702,10746,9335,12305,14202,12697,12942,9112,3708,14077,7520,9820,14415,5412,6962,4061,5187,7992,14600,9617,10498,6461,13617,10182,9877,12954,7507,11777,5680,7075,9244]),(322181,[7530,15163,10793,4115,8411,10335,9537,9545,13692,8545,8927,15780,10012,10356,11891,4660,16568,13173,9361,7495,10569,7754,9155,6336,13954,10124,6475,10579,15883,11134,4723,9606]),(306133,[7446,7127,8615,13733,9250,10472,11054,7384,3452,9122,10046,14360,8400,11986,16345,12489,6978,10556,7754,12404,8550,3174,15676,12175,6147,12202,7415,11458,8701,12602,5625,3435]),(305575,[13056,9860,9952,13026,11819,9512,5545,4763,3103,6856,10903,5786,11430,15072,7703,13264,15383,12591,13242,8900,12113,7634,6198,10854,11959,4893,6431,4302,9067,8850,10800,10708]),(341662,[13172,5162,14212,12790,9959,12111,3809,11240,14252,15803,12711,11255,10983,15568,3080,12115,9345,10040,10920,11244,3812,10080,12199,6967,10511,12105,12027,10437,9602,12159,9225,12767]),(339758,[8263,12273,6748,13842,9899,6027,10556,14778,11182,13240,12476,12977,13181,9521,14889,8133,15755,8088,4419,7971,7495,15568,10676,15306,11754,3762,13382,9331,6455,12604,11279,7928]),(328638,[13416,10371,5473,9301,10864,12160,12903,8602,7616,13893,9410,11993,5160,4785,5070,6736,7241,12642,15066,11998,11255,7557,11307,14468,16816,7507,9262,12597,12951,8760,16617,4841]),(324735,[9444,10940,6532,15658,7220,11574,10581,5766,18047,9018,8497,4855,11896,9237,12893,11283,9406,7612,11785,8549,11049,2531,9859,8707,7634,11918,14096,11893,13631,4051,12358,16215]),(312946,[12596,11704,14267,7419,9722,12249,13347,8989,10285,15335,6515,9798,5717,7729,9125,9580,7339,6320,13275,5371,13996,8847,13306,9875,4494,8221,8791,1045,8921,13699,10882,14187])]
private def n4_5 : LNR := [(315641,[8948,11481,9860,8633,9271,10331,10018,13121,10057,11599,10490,6834,11612,10586,10037,10955,10212,11187,8615,10398,9626,8945,10286,9578,9425,10239,7095,9689,7033,8771,12003,8706]),(321036,[10108,13793,11209,2394,9041,10274,12883,7732,14121,5886,11076,13446,10677,12157,12059,6343,14417,13958,10341,9883,6874,4076,6177,8636,10218,12325,10427,7624,13613,15053,8535,5680]),(300759,[13758,12589,9606,11923,10547,7981,6165,5583,11227,12061,11686,7832,8024,6121,6369,9171,8272,10634,5674,11584,14143,13894,2181,11806,4670,9169,6320,15875,5690,14296,4358,11550]),(327006,[6707,5695,11185,13314,12186,14283,6069,9493,7002,10843,9687,12932,6843,9576,14365,13497,11908,9602,6704,11126,12188,7198,16009,13743,4315,12643,8225,10866,13265,12590,8806,4141]),(312122,[11885,12221,8446,11442,8402,8553,5407,5623,2050,10626,12692,9377,11726,14301,8991,12821,16087,8622,10749,4111,11661,11646,7608,11836,12903,9902,6681,4310,14010,5665,9581,12187]),(335377,[14253,9589,11263,8057,10085,5776,5886,14898,9185,14767,7721,10959,4768,16624,6404,15136,9534,12655,9584,9702,6180,7356,12853,6853,10288,10246,18655,13127,9909,11666,7914,13484]),(296293,[5471,6200,8843,12131,9985,4455,12707,12762,10983,2736,6255,8684,12402,8469,3495,11306,9660,7773,12982,5512,6718,9573,12356,9829,8164,7503,4455,12997,12074,15350,10869,13594]),(302409,[10521,7820,7078,9404,7571,6880,9738,5793,10884,12806,12097,11618,6752,4635,7550,5600,9635,9327,15778,13444,4196,8703,12506,15528,15201,11748,8275,10323,7801,6148,11981,5068]),(315802,[3277,10622,12636,4911,5710,8821,8813,4639,7407,8395,7863,8803,13870,6356,10817,12971,5002,12189,10332,13235,12884,16650,13655,6965,12542,9222,13980,11363,11016,10785,11041,9030])]
private def n4_6 : LNR := [(309667,[9587,8587,9548,8843,10660,12284,10947,10857,11260,9836,9990,10042,8971,9769,11286,12162,8524,11979,9423,8922,8684,10006,7502,9062,10611,9454,7597,9102,7060,6749,9752,10611]),(345773,[10460,8353,14251,9119,9366,6957,7589,12799,11285,18005,13240,8769,10327,15800,6571,14089,11316,10389,10785,12113,6190,7857,13100,7792,14072,10441,12591,13498,6574,13085,6712,12278]),(328510,[11476,9725,8092,13472,11257,7144,9406,11171,13883,10014,10978,10965,10818,12384,15020,8743,9685,9074,5165,4740,8646,14443,8739,12197,9946,3847,14484,9446,10339,12374,14943,5894]),(284494,[15130,12533,9074,11252,2891,7790,8560,8719,7765,10473,10654,8576,8011,4367,8837,8119,9070,11001,7933,11949,9172,13505,5499,7485,2683,9931,8250,13558,6713,11716,5446,7832]),(322309,[5579,9037,5907,14722,15171,12923,9449,6107,6153,12898,10546,13475,8739,12519,11745,9420,5950,13730,4762,12459,13060,4828,13994,11429,7297,12697,7437,10469,10853,13334,7064,8556]),(296798,[11343,14765,11780,7052,11121,10264,10770,10110,11030,13443,5671,11455,5162,8391,8564,8379,6902,3334,11822,6663,12699,7540,12550,6955,5150,8298,10258,2355,6599,12327,12283,11763]),(317644,[4399,3812,12189,5656,9199,10150,10837,5636,6540,9088,11536,10489,13313,6298,11741,13003,8909,9212,14227,10937,14820,14745,9899,3803,10411,9983,15916,11919,9975,10748,11048,7206]),(325890,[13914,10649,7340,8709,10112,10099,12425,8553,8367,12954,9357,11888,6761,4580,5769,8200,11216,11152,14279,12752,9708,7436,11444,14494,14960,8039,10336,14268,9722,6132,16340,3935])]
private def n4_7 : LNR := [(314859,[8873,8983,9605,12516,9990,12555,9076,11608,10829,9030,9589,11255,7260,8157,10294,11581,9529,10611,10783,10624,8598,11067,7949,8422,11363,9889,10244,7318,7568,9533,9859,10301]),(307788,[9922,6320,10381,7078,12445,14121,12841,15082,7817,8048,8389,3315,8671,13188,10887,5472,7117,5672,8135,14478,9423,11109,7435,12940,10846,6467,10821,9302,15522,7738,5066,11740]),(308546,[7288,11156,11574,1104,8484,10989,5166,9880,18139,5594,10170,12916,11911,9947,11466,6595,14055,13032,13335,7590,10365,4938,5130,11279,9542,9930,9711,8211,11963,13229,6918,6939]),(328211,[8812,12696,6277,5768,6292,10505,7565,11812,14105,10522,14451,12603,11390,11573,13534,6135,14547,10282,15812,10108,9691,9914,6034,5178,8944,13385,5681,8720,16936,13334,8289,7316]),(292313,[12682,9924,10266,11913,7918,10205,6135,5944,2676,7919,8265,10008,14821,13404,6548,7978,13514,12249,10160,4497,11974,9456,8888,11544,12266,7047,8086,3500,8715,4976,6690,12145]),(356495,[16157,6580,16704,10292,8198,9084,5986,13949,12328,15462,7559,10883,8770,17201,5513,13297,8745,12274,8287,13565,9720,7999,14163,6621,13250,10294,12290,12311,11756,13501,12266,11490]),(334999,[9143,13244,8547,15191,5685,10232,11484,7578,13839,9981,5329,5338,11447,9909,14325,10816,11818,10611,11636,9597,11867,4110,7876,10479,7540,12150,17082,14151,11054,5335,11650,15955])]
private def n4_8 : LNR := [(316244,[9035,10060,9054,9062,9567,13079,10966,10672,11430,10442,10094,10025,8888,9297,11170,12237,9682,11437,9454,9071,8874,11747,10286,9608,9962,9447,7434,9055,7061,6528,10344,11176]),(307671,[9018,6929,9316,7211,11821,12080,13719,12890,8079,7063,13975,6894,9668,11010,9090,6007,8604,4095,5269,17272,10902,11812,10309,11004,12628,5394,11479,7179,13270,7756,3798,12130]),(337231,[9484,14771,8680,3380,11801,13908,10496,10712,14793,7468,7531,16257,12322,12813,12693,7127,16397,12746,13459,10234,8554,7777,6326,7072,9421,10990,9404,10870,12904,14236,5745,6860]),(324524,[6112,7610,12430,13892,12486,11022,7763,9210,6879,11755,10343,11970,10108,8745,15128,10760,11477,11374,7707,11106,12863,5034,16995,14303,4420,12519,8111,11120,9765,10095,5325,6097]),(301336,[12038,10975,7024,9107,10598,5350,3755,5621,3889,9520,8735,6809,12578,15492,9031,13169,11986,10827,13575,7408,10746,12885,7519,13156,10268,11518,8763,2760,12902,4470,8619,10243]),(314243,[10520,7771,4022,6357,10424,6635,10256,8556,11016,14397,9610,13619,6723,5089,4396,6433,9873,11824,13626,14020,10597,8179,10451,17174,11827,8952,11408,11530,9747,6957,13677,8577])]
private def n4_9 : LNR := [(316380,[10474,9348,9954,7389,13467,10343,10760,10314,9166,11458,10132,9360,8627,9698,12397,11203,8794,12335,9403,9546,7744,10226,7896,8307,9439,9275,8082,10605,10125,8478,11312,10723]),(316739,[7841,9343,14054,7618,10072,16932,12691,15765,7879,5872,11514,5527,5167,11090,8254,8914,7737,4261,8101,14826,8956,12773,8592,13389,11118,10836,14242,7877,13370,6700,6917,8511]),(289060,[13595,14926,11096,7551,2952,7592,4454,4735,8539,6904,14073,5675,6633,6098,9778,7776,7508,11512,6182,12911,10058,15213,9888,9216,4897,9708,6721,13818,8644,12380,9227,8800]),(324468,[7043,11056,7462,14767,14512,15219,3870,9605,5542,10016,5908,13457,9643,8896,14339,9975,11095,10881,8215,12234,9713,6038,16768,12013,8861,11491,8029,12391,9551,11709,6127,8042]),(293987,[3933,8965,7901,11748,10528,3306,11102,14429,9572,3765,8128,8396,11214,9328,5146,10724,8426,7243,12701,5686,6593,8451,12096,10283,7827,7339,3309,13982,13206,13371,12196,13093])]
private def n4_10 : LNR := [(311041,[11082,8357,11306,9466,11234,9893,10333,10782,10808,12334,10261,10264,10314,5812,10891,9726,8057,10545,10809,8425,9231,9183,8419,10094,10033,9981,9235,8237,8596,9235,6688,11410]),(329448,[13336,7460,8686,15248,11967,5191,10342,13858,15216,8990,9586,9309,10832,11718,15813,8767,9501,6400,4712,5076,11012,16694,9261,11108,14394,6468,13318,8897,8507,13162,12063,2556]),(277408,[12376,14266,11154,13129,5442,10881,7908,7623,8337,6479,9048,4019,6568,5433,7602,6062,12139,13964,4985,9287,7531,12905,6724,5185,4615,11317,7318,13717,5295,11097,8314,6688]),(300061,[4156,5280,8984,3456,9409,8141,11156,5602,6516,9298,9388,6970,13158,6701,11273,14373,6590,9894,10880,11691,13112,13253,10853,1369,12262,11580,15038,10787,8905,10680,12063,7243])]
private def n4_11 : LNR := [(327275,[9550,8762,8083,9913,9134,12253,10365,10434,10750,8460,11377,11680,8937,11423,11374,12780,10449,10301,11960,11066,10429,12128,9501,10362,9110,10417,8254,9161,7278,8809,11740,11035]),(309303,[9088,7368,11971,7452,12560,15537,12824,12331,8255,5892,6902,4160,8988,12796,8240,6337,9780,5159,5210,18101,7330,12289,7018,14130,11459,8927,12924,8708,11459,7701,6927,11480]),(304941,[10919,12576,9544,9709,9653,8088,6187,3537,3061,10894,8150,11890,11157,14310,8381,11153,17386,8687,9596,5283,10101,12349,7398,10590,15556,9548,5264,5175,13347,7267,6676,11509])]
private def n4_12 : LNR := [(316633,[8823,10058,8369,9359,10746,8728,11350,12144,9448,12297,9125,11051,10815,10985,11484,9223,8306,11015,10754,11674,9696,10042,7124,8247,8695,9870,6927,11136,8669,8586,10527,11360]),(324514,[8269,10664,13440,14589,13998,11701,8759,7995,5469,8053,9867,17928,10469,10468,14508,10924,8470,7026,6570,11940,10601,3917,13253,14261,4474,13356,9319,11835,9644,9708,7702,5337])]
private def n4_13 : LNR := [(309349,[9183,9390,10730,10259,10353,9703,10215,11592,10851,9388,9188,9847,9816,9944,10578,7825,9823,12771,9615,8378,8898,11784,10968,8820,9349,11231,8405,8772,6871,5671,9812,9319])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 32 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9903 3138221088 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9903 3138221088 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9903 3138221088 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,2,4,5,6,8,9,10,13,14,15,16,20]
private def cSh5 : LNN := [[11,0,1,0,2,3,5,6,7,10,11,7,11,2],[0,11,0,1,6,2,4,5,11,9,10,8,7,3],[1,0,11,1,5,6,3,4,10,8,9,9,8,4],[0,1,1,11,3,4,6,2,8,11,7,11,10,6],[2,6,5,3,11,0,1,0,2,5,6,7,8,7],[3,2,6,4,0,11,1,1,6,4,5,11,7,8],[5,4,3,6,1,1,11,0,4,2,3,9,10,10],[6,5,4,2,0,1,0,11,3,6,2,8,9,11],[7,11,10,8,2,6,4,3,11,1,0,2,3,7],[10,9,8,11,5,4,2,6,1,11,0,4,5,9],[11,10,9,7,6,5,3,2,0,0,11,3,4,8],[7,8,9,11,7,11,9,8,2,4,3,11,0,2],[11,7,8,10,8,7,10,9,3,5,4,0,11,6],[2,3,4,6,7,8,10,11,7,9,8,2,6,11]]
private def cU5 : LU1 := [[(2,4,6,20000),(2,8,9,20000),(2,8,9,20000),(2,4,6,20000),(6,9,13,20000),(6,9,13,20000),(5,6,10,20000),(5,6,10,20000),(2,4,6,20000),(2,4,6,20000),(5,6,10,20000),(6,9,12,20000),(6,9,12,20000),(5,6,10,20000),(2,8,9,20000),(2,8,9,20000),(6,9,13,20000),(6,9,12,20000),(3,9,12,20000),(3,9,12,20000),(6,9,13,20000),(6,9,12,20000),(3,9,12,20000),(3,9,12,20000)],[(3,8,9,20000),(3,8,9,20000),(7,9,12,20000),(7,9,12,20000),(3,10,12,20000),(3,10,12,20000),(7,9,12,20000),(7,9,12,20000),(3,10,12,20000),(3,10,12,20000),(3,8,9,20000),(3,8,9,20000)],[(3,8,9,20000),(3,8,9,20000),(6,10,11,20000),(6,10,11,20000),(4,9,12,20000),(4,9,12,20000),(3,8,9,20000),(3,8,9,20000),(4,9,12,20000),(3,8,12,20000),(3,8,12,20000),(4,9,12,20000),(6,10,11,20000),(6,10,11,20000),(3,8,12,20000),(3,8,12,20000)],[(5,10,12,20000),(5,9,11,20000),(5,10,12,20000),(5,9,11,20000),(6,12,13,20000),(6,12,13,20000),(5,10,12,20000),(5,10,12,20000),(6,12,13,20000),(6,12,13,20000),(5,9,11,20000),(5,9,11,20000)],[],[(9,10,12,20000),(9,10,12,20000),(9,10,12,20000),(9,10,12,20000)],[(9,11,13,20000),(9,11,13,20000),(9,11,13,20000),(9,11,13,20000)],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[]]
private def n5_0 : LNR := [(593193,[25013,19419,21221,21212,21085,16519,20641,25054,24680,23470,20252,23561,19650,20808,19979,28374,22071,22973,22040,23212,23641,29774,24028,23196,28418,22902]),(549983,[23080,23205,33316,23637,24939,10414,11393,24557,30284,25708,31526,21676,21675,22271,20767,15924,14212,12825,30599,22354,9533,11682,16122,26113,26958,15213]),(524867,[24212,10994,14158,13651,20826,21499,16654,20580,26331,21684,26970,14941,19340,29308,26751,30376,32705,16730,23692,719,26896,16146,13446,15174,16577,24507]),(585434,[20276,29164,32206,25242,28583,9178,18941,20595,28697,26568,33304,22785,21949,22754,25061,23247,19473,14870,30158,27827,14671,9058,16308,25761,28837,9921]),(555186,[19105,7399,18743,23939,32759,25548,26070,16426,16940,19510,28075,9162,24842,23810,27016,22410,18591,19248,11764,31381,8079,30595,26994,21391,18175,27214]),(531918,[13094,20264,20620,14564,15598,20436,31139,28270,35656,21666,15998,16181,14127,13050,26922,9675,23323,18610,8303,28123,28995,13566,16358,21757,27099,28524]),(597716,[12141,13135,31751,33806,15645,18804,22860,14145,13578,19547,22967,28440,29120,17187,29029,15315,27819,21448,32175,18295,30943,20015,37674,14056,27402,30419]),(513856,[12709,27967,14363,21460,17398,14819,14734,24491,18765,5520,30153,20790,26138,13230,16210,20090,13378,35905,24467,22872,22264,25259,15007,16549,17194,22124]),(560860,[14884,33462,25949,22642,34043,23282,13385,23339,17992,31407,7978,28771,25839,17394,19770,19375,30909,20934,16805,15775,14339,30321,14663,15087,16575,25940]),(552712,[35625,20502,14314,15785,16081,19669,27606,19146,14914,28248,7297,10806,26984,17194,19189,15116,30589,31986,37135,30564,14627,14851,22755,25312,20615,15802]),(562336,[30616,18387,25044,28246,17405,40079,17756,5915,24071,19105,19035,29988,21534,9744,21244,30590,17765,21702,17134,24125,25586,16707,11477,24922,26568,17591]),(566889,[15495,30096,17075,22706,35372,24173,22171,25083,18978,35670,11327,34075,19950,18245,23334,18915,29343,17107,21624,16662,16236,31020,13814,12318,13867,22233]),(589157,[34615,27431,27727,30467,12516,34046,19592,3103,32098,17575,23701,24881,18441,15680,26772,23381,17328,24661,19923,20348,21289,27772,16553,29227,17258,22772]),(578159,[19842,9529,19905,27755,30215,24259,30675,17497,22894,20387,25737,14504,27857,35393,25632,25054,20137,20593,13256,33235,9797,28953,24982,11630,17650,20791])]
private def n5_1 : LNR := [(607409,[30463,21677,21523,21973,20953,18975,21478,25447,20671,23977,20463,24792,26996,23827,23292,26459,21200,21047,20943,25478,26277,24103,20020,24070,26361,24944]),(578451,[22753,24167,31707,21264,27998,17817,5530,21402,34714,28827,29495,22722,26337,25455,23650,16030,16620,17723,27289,21566,15664,13528,24387,25235,27839,8732]),(518893,[21422,18349,17568,7664,24083,22707,21189,16176,24782,17183,21186,14855,27876,23930,24929,37084,30211,12525,20331,3954,23043,12098,16101,19474,17004,23169]),(521023,[14835,23604,9683,14990,16058,12001,16319,18785,23396,16950,34847,22602,26365,16415,12338,19582,14255,28028,25149,29035,29936,30462,16159,16638,13041,19550]),(568428,[19273,11803,14919,28004,27005,27465,26110,16853,25243,21819,27872,11851,28345,32042,20657,23163,17760,18546,15395,30399,8262,25846,24288,12792,24480,28236]),(555644,[17172,24074,28212,17619,28819,18268,19059,11385,13512,24266,17528,19698,5649,35258,14211,28179,13693,29230,19063,26044,29901,15065,25167,26084,22695,25793]),(569979,[15417,15118,29317,32009,23119,17761,22267,14112,10145,18763,25001,24705,27323,13843,24374,17512,28061,14837,29658,20095,30342,14771,30517,15216,25564,30132]),(539646,[32336,20737,26424,25978,13294,32658,23787,4451,26345,22119,20653,26921,16819,9472,18517,21753,13176,19682,16676,18079,18183,26878,16938,27287,17276,23207]),(583089,[31152,34452,11303,23588,20377,19435,28408,26220,15796,23203,35255,25886,14721,25688,19926,12665,31401,22513,8905,11228,18509,21539,35960,23563,22985,18411]),(560764,[28142,18605,15712,14014,22160,26277,26488,19498,14101,30867,11029,8798,23085,14318,16845,16026,29722,32485,36690,25651,17825,20546,25633,26303,24828,15116]),(562843,[13336,24148,22465,34892,9206,26466,19108,35510,19321,22636,15670,13159,16942,24918,22211,25732,19948,12191,25227,18304,25204,29665,25114,29537,17177,14756]),(592962,[8408,31578,22622,25573,32042,25944,25163,24177,19322,33707,14726,31150,27547,21523,25794,16882,26243,27388,17463,16068,17976,29298,6503,18905,23865,23095]),(538819,[21468,14208,22580,20808,19804,19590,25755,33257,38732,17806,8938,22846,15714,14240,21152,13895,22564,23362,12617,26433,27166,13799,24057,15358,19538,23132])]
private def n5_2 : LNR := [(581706,[27755,21797,24107,18690,16919,20822,23089,24869,18392,24703,21173,23712,26674,24614,23905,20580,17712,24553,17948,19465,23747,26130,19782,21238,27042,22288]),(530649,[21302,13238,25066,2282,15485,19032,19451,14355,29960,18594,24100,16508,20339,27210,20985,33489,35821,16174,25591,9160,25519,20815,16412,17177,18114,24470]),(587848,[13673,14265,29104,34763,18775,13811,27646,12616,16159,23311,23592,25309,25290,16728,26511,12571,27731,17746,33986,18624,32597,21811,28744,14842,28276,29367]),(515721,[14671,28278,12270,17515,15771,16192,13131,21076,20944,8380,28999,21938,32675,14316,14673,21233,13686,30885,23522,25254,26099,22139,18598,20078,11996,21402]),(501196,[20914,15267,20518,18662,24690,16009,28421,28810,32404,16121,10970,19251,15379,7726,26425,13875,16647,18917,5919,24083,26393,11711,24819,15889,22859,18517]),(551886,[16314,22465,20963,16190,25634,16531,16605,12667,14430,21907,14771,28274,7085,37980,24746,27051,10461,26894,21297,24960,23159,17011,30576,27349,19672,26894]),(561858,[33486,20806,18168,18483,19609,21384,25453,22729,12115,26729,13322,10491,20506,10428,25055,19384,29106,33923,37947,26608,14609,15244,23678,25027,18795,18773]),(570522,[12980,31535,24603,29114,16222,30640,23457,34834,14300,17417,15142,11994,19441,20609,22784,32560,20339,7686,25687,20779,25897,31082,22766,25293,21720,11641]),(590553,[29266,27623,16985,22588,25210,26133,27142,27815,14366,11050,32079,31434,17252,28449,7997,15741,34554,19688,14524,20072,19334,16345,31723,28723,25922,18538]),(599142,[27836,34443,15341,24728,22285,28220,26280,26980,17703,17864,34962,23461,15368,25930,16235,8183,34277,18260,15428,20824,23757,15071,25367,29045,25459,25835]),(545981,[11876,22064,23564,27386,10793,33554,26160,31811,15499,23481,16091,13929,23578,22755,10025,31852,16427,5966,23311,21938,23810,24597,25149,26947,19268,14150]),(566822,[20346,30768,23406,20225,31854,19494,22116,15908,14235,29129,17449,18096,8186,32664,19411,23965,8542,28973,23190,21620,28698,13023,26454,19906,18530,30634])]
private def n5_3 : LNR := [(598997,[25032,18486,24208,23562,25068,21861,22712,27210,19795,17475,21762,22822,21273,20862,21351,26992,22728,27690,22523,20469,22198,23448,20589,24251,30067,24563]),(536012,[20766,20639,11148,14809,24931,18246,27373,29058,37261,18394,8297,21326,17302,9921,26398,17489,18443,16798,12252,29258,25931,14332,26922,18987,26149,23582]),(569666,[16646,30200,26720,10449,34601,20668,25103,15609,14340,20356,19483,19259,4589,31490,23547,22395,8181,22802,25745,24122,27845,24929,27958,27444,15799,29386]),(492991,[12899,19897,10122,17798,15000,11445,17117,22429,14919,12519,33640,24022,27694,11127,13900,18982,13049,31042,21063,27054,25503,27761,10554,18703,13530,21222]),(579094,[18914,14210,18936,27376,23394,32279,24705,20706,24689,21478,30558,13141,22526,27042,25036,26176,20737,21648,17611,33081,6177,29483,27370,6329,19490,26002]),(560806,[11917,28351,21228,33267,8824,26725,25236,34395,18493,21883,15947,13214,20674,27676,15708,29901,18909,13276,22973,16970,22889,25161,25425,31743,18709,11312]),(570769,[38514,23118,30124,32289,17154,34728,27449,8053,29953,27365,22106,25473,18236,8091,14105,25449,12487,24445,18004,16174,23011,20047,17385,21300,14775,20934]),(576698,[9078,26829,24223,22676,31736,28419,19446,26552,17069,36370,10521,35722,27446,20845,19220,16428,28485,24528,17240,19085,16967,30247,7459,17175,18345,24587]),(569584,[36575,28015,25894,32380,16185,27067,21060,143,28113,21160,15947,27689,18011,20435,28528,25207,15600,27694,14171,16174,23955,25662,18395,21410,23376,10738]),(576601,[30162,19134,13290,19147,17947,20176,22460,18386,17286,31084,11604,9604,25062,18607,26490,14570,33542,35876,36559,28622,17739,15386,28529,28575,19375,17389]),(499288,[18347,24977,12269,18125,16374,9662,17851,19724,17672,4658,24272,23841,32715,21275,13101,15038,11480,28930,26314,24993,24774,26086,13436,17066,17249,19059])]
private def n5_4 : LNR := [(608923,[24145,21688,25901,18591,18685,22827,19093,28606,21187,22226,22858,22303,22290,21208,25812,24848,24099,24439,22124,24374,24481,27321,20750,25767,25564,27736]),(547952,[22675,22153,33801,17452,23311,20583,9692,25603,29078,28092,31554,26011,19812,19927,24900,11955,11695,16810,29776,20991,10211,17720,18979,17933,28148,9090]),(542106,[21012,11186,10356,16586,19186,25724,19642,20542,25952,27391,31022,19554,15524,27840,31675,31678,31056,17611,24424,4183,27220,12257,12802,16818,18825,22040]),(588642,[21032,24428,31380,17726,26204,15667,18566,23948,31077,25243,31368,27729,27890,23185,26005,18912,14514,15442,31178,23778,10778,14440,21390,29063,27732,9967]),(576821,[19281,15609,23543,28506,30001,27167,20959,16884,22295,12706,28126,9532,26769,25631,25045,29016,26179,22753,13866,35313,7783,27970,26055,13228,21823,20781]),(586515,[13787,16189,27325,29314,18090,24283,18769,16977,20349,23796,22241,25073,35495,15347,17678,17839,21251,18225,26757,17585,31019,15784,39877,13274,28439,31752]),(536773,[14243,20964,12918,21404,18817,14443,19690,22302,22718,11723,31705,23584,30188,20765,13734,19686,11954,34982,22360,22169,30714,28755,13307,20796,17066,15786]),(552160,[17402,26534,20131,26056,33235,20899,16562,24259,18543,25332,7290,34617,27872,18307,16472,22723,28686,17964,19448,18882,9825,24150,9888,20098,17416,29569]),(556493,[16392,30924,21488,32403,9448,24249,26440,31959,15482,21300,14578,17197,22971,27574,23924,30368,14758,6617,23709,20511,23419,25052,25216,26114,12171,12229]),(561684,[12969,26143,20633,24591,34413,20801,19778,22838,18013,32168,11895,32949,26584,17415,17669,19287,29764,18739,18452,19948,14149,25272,9844,23701,15071,28598])]
private def n5_5 : LNR := [(602794,[27882,21799,23045,19259,22409,21076,22411,25793,19996,24910,20584,23304,30198,24253,25504,22780,18881,21256,19914,22198,27043,25679,19825,24233,24862,23700]),(535326,[22123,14594,11976,9980,21037,25822,21623,14157,28864,16535,22406,23480,20997,24834,26703,33430,27004,13650,30172,4956,22996,17625,15450,18806,23794,22312]),(543010,[21942,18588,19594,9106,19893,20432,24591,18873,26328,17255,27322,16583,20631,26293,27287,31223,32162,17441,26831,2234,20266,18872,13949,20041,16654,28619]),(530177,[15383,24935,6325,20609,22828,18282,8143,25054,25571,13379,29814,20715,28839,13123,14084,19924,13300,31368,25418,22344,29785,27313,21219,18162,13997,20263]),(583977,[17578,26838,24428,21302,32522,20915,21765,17400,18152,24174,15673,21032,8127,38351,23459,28042,7645,34259,21643,22147,28734,11591,27426,26282,20338,24154]),(589284,[14600,17626,28498,34982,16530,12270,24453,12674,14327,21893,22216,27153,29673,18073,28567,17596,28691,20632,31926,19056,29953,15022,34044,13657,25363,29809]),(581877,[34126,24725,28531,31591,16607,32186,25851,4227,29330,22705,20553,25011,20724,10892,17333,28437,17514,23615,17575,21158,22900,21162,18608,28152,17001,21363]),(583131,[6919,25858,24540,23601,31463,23566,20118,23076,17571,29667,11279,37828,23472,18343,21138,25599,34939,28986,15998,20873,14751,28417,12701,23723,17963,20742]),(522175,[15794,22076,21431,34546,8519,21783,18361,31103,14892,23629,13862,11504,18682,24071,18147,29152,18470,8708,21241,17034,22823,25388,23272,25804,17322,14561])]
private def n5_6 : LNR := [(600362,[27673,24455,21897,20917,26175,24756,23998,25975,20078,24746,23783,19838,29010,21880,20358,22043,17440,20862,22212,21036,27654,20844,20821,21197,25163,25551]),(563771,[16261,19000,34917,10315,25617,19159,16271,22222,26414,28128,33909,24285,28159,17879,26957,15357,16728,17221,23678,23706,10522,15673,24032,32611,25895,8855]),(563276,[17224,24250,30863,15095,25174,23802,19892,19017,12618,25542,20342,20764,0,29589,22288,27490,10516,27083,25950,30530,27302,16939,20698,21886,17434,30988]),(585124,[23164,20923,20658,31480,28380,23067,23215,16655,26865,12130,22819,7141,26304,33229,30277,21240,19817,19968,14590,27714,2726,33501,21748,20036,22537,34940]),(543709,[17006,31749,20138,12398,14840,19774,35688,23965,37084,17913,14194,16350,16780,14257,26445,9565,26221,19407,8905,26888,27414,14343,23293,18850,26805,23437]),(600200,[31017,27946,17676,23908,22305,25695,21563,28024,16998,10056,35342,31158,13295,25772,9304,16796,38117,22200,16420,21875,19134,21607,29465,26716,27993,19818]),(551592,[34669,13291,16077,20006,20186,24029,20994,23944,17372,18377,5988,16136,23422,26219,20176,10508,28144,30617,41433,25919,17972,22286,18679,22645,18198,14305]),(566532,[30680,22853,12291,14361,14408,24561,23103,16731,15962,30486,11166,14237,25198,19430,21896,18664,31605,27820,35504,34321,15619,15265,26263,26992,17768,19348])]
private def n5_7 : LNR := [(608749,[28444,19527,24055,19760,21164,21640,18852,28656,21050,22233,22078,23708,24645,20843,24792,26855,21053,23333,21108,23996,26164,26903,23167,23852,25108,25763]),(523516,[21570,20274,21067,15746,19059,21286,32445,30406,31597,14558,8729,24310,17037,15834,26532,12242,18500,17304,12136,27824,26416,11415,19396,11477,25000,21356]),(511401,[16835,28524,14965,16074,17960,9863,18476,19484,16765,16295,33606,19673,27099,16973,12364,18706,14543,29601,21919,26631,32142,29352,9698,10708,15828,17317]),(567524,[21454,9942,19624,24362,30012,26348,25810,16049,23760,18731,28453,9996,22737,28164,25903,23745,23813,17246,14530,35581,11002,32498,25486,13383,18064,20831]),(542117,[11864,23788,18489,31833,12163,22467,28781,33758,15391,24138,15860,14380,19749,24265,17781,30271,13716,13511,22403,13508,22533,27149,23989,27746,22118,10466]),(581626,[36043,30174,14328,25046,25562,24523,24963,27936,13890,20743,33997,29221,15631,25626,14306,10177,29770,19703,13856,13713,20202,19710,31750,22634,19371,18751]),(573177,[29758,20339,26557,30122,13983,29089,28667,4636,30647,19634,19361,28717,18168,14333,20525,24726,14026,28045,18622,17009,20219,27019,18113,27925,24252,18685])]
private def n5_8 : LNR := [(622757,[26473,24706,20358,20940,20464,22688,24782,26287,23206,22684,23779,27419,25725,23298,24706,28603,21452,22742,24123,23872,22498,25097,20983,22219,26573,27080]),(514280,[21522,12324,14178,6639,22191,22398,18678,14392,26777,21428,22526,13402,23619,28709,21077,34367,33032,13526,21930,3438,27425,14182,13248,17992,22620,22660]),(568734,[21762,18553,29741,20977,28891,17083,16987,25302,30266,28909,34081,25591,20650,22177,29154,14005,10334,14263,30068,19450,12525,17301,17107,25546,28285,9726]),(601626,[22689,11819,22077,30448,34822,29555,30443,18687,24737,17952,27648,8727,31069,31541,26822,19013,20384,21155,15454,29933,14578,28169,23863,18909,16766,24366]),(556030,[18969,20621,27540,16301,17132,14425,35711,32239,39498,21054,12884,19605,20372,18745,19434,18051,22120,27990,8612,26455,27221,9758,23906,15014,20600,21773]),(580610,[11731,28300,23215,27242,35347,18678,19529,22497,22505,28019,12984,31280,21223,16039,22044,19211,34905,22557,21202,18043,17158,30157,11328,25983,13680,25753])]
private def n5_9 : LNR := [(580591,[21621,15760,26178,20146,16717,24552,19865,26349,20288,24430,24623,23206,23765,24806,26160,19022,22476,25423,19892,21599,23410,23912,20100,26479,17085,22727]),(571118,[20412,26164,28975,20390,27525,11905,15660,24364,28352,22760,32433,26841,24383,19433,31779,20199,15675,14279,31374,22845,7636,13234,19393,28004,26963,10140]),(575982,[17028,25853,26032,9660,27705,27368,23412,13938,17902,20697,14626,27237,7657,34438,18402,23500,7821,26601,30048,28335,25271,19962,30978,24172,17584,29755]),(569084,[11736,11318,29451,34937,20172,11788,24080,10838,10998,19182,25456,28224,23004,13195,29088,15686,28132,14432,31723,20328,30764,16775,30417,17364,29311,30685]),(585057,[33348,25863,20207,22183,26922,27657,23283,26685,13508,8848,29871,30703,15562,27183,10602,12762,34943,19290,13150,18539,22856,23499,29661,24494,27584,15854])]
private def n5_10 : LNR := [(609011,[26864,23030,23352,18923,16393,23424,20115,26380,23244,24551,26174,24028,21552,21466,26112,23246,23069,23799,23675,24095,22913,27021,22862,24112,19919,28692]),(528533,[17966,13499,23577,18136,21626,17055,24039,32030,36709,14567,10630,19221,11438,14919,27919,13505,23575,23601,10286,26863,29495,15444,19207,19256,21117,22853]),(601515,[19161,33045,25824,18522,39322,18933,25503,19557,20237,20385,18250,19293,7146,29067,19407,30497,9484,26248,30471,22134,29088,17722,29233,24074,17768,31144]),(535941,[12775,21793,17934,36149,6050,23659,19879,33042,14678,24906,16686,17272,11135,25852,21514,31250,19961,15635,22219,19233,21363,23948,20906,24964,21468,11670])]
private def n5_11 : LNR := [(597076,[25043,22560,24304,17040,17940,18596,22872,23876,19392,25573,23382,24329,26111,22471,25985,26001,22145,19583,17277,25467,24536,26312,22793,23089,24223,26176]),(569997,[20038,19628,31611,17619,26163,11684,14119,22669,34347,30681,33421,25797,19993,22506,17150,18356,18982,17198,26480,24680,13377,20279,22555,25580,29750,5334]),(585846,[16105,18464,19819,29217,31082,27318,26469,16908,24314,15035,28337,7795,27492,30647,30976,25371,22218,22058,14295,31441,9320,25417,25812,16479,19845,23612])]
private def n5_12 : LNR := [(567052,[26561,25348,22962,17892,19653,19041,14419,22734,19813,22554,18180,20366,22726,22542,21940,23998,23967,18036,18769,24018,23591,23658,20815,19404,27622,26443]),(528373,[18284,27499,9625,18705,17382,13203,17866,20484,19083,14182,37218,20889,28528,12375,12168,22563,13714,32057,21677,27732,29055,27388,14599,17374,15593,19130])]
private def n5_13 : LNR := [(619113,[25912,23669,25159,19634,20663,21636,20338,28126,22477,22984,20774,23623,27436,24969,25723,26659,21065,25378,20934,23166,24603,26229,21961,24498,26098,25399])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 16384 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 268435456 21818 12376653224 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 268435456 21818 12376653224 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 268435456 21818 12376653224 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,2,3,4,5,6,8,9,11,12,13,15,16,20]
private def cSh6 : LNN := [[11,1,1,0,2,3,5,6,8,9,10,7,11,2],[1,11,0,1,5,6,3,4,11,7,8,9,8,4],[1,0,11,0,4,5,2,3,10,11,7,10,9,5],[0,1,0,11,3,4,6,2,9,10,11,11,10,6],[2,5,4,3,11,0,1,0,3,4,5,7,8,7],[3,6,5,4,0,11,1,1,2,3,4,11,7,8],[5,3,2,6,1,1,11,0,5,6,2,9,10,10],[6,4,3,2,0,1,0,11,4,5,6,8,9,11],[8,11,10,9,3,2,5,4,11,0,1,6,2,11],[9,7,11,10,4,3,6,5,0,11,0,5,6,10],[10,8,7,11,5,4,2,6,1,0,11,4,5,9],[7,9,10,11,7,11,9,8,6,5,4,11,0,2],[11,8,9,10,8,7,10,9,2,6,5,0,11,6],[2,4,5,6,7,8,10,11,11,10,9,2,6,11]]
private def cU6 : LU1 := [[(1,8,10,20000),(2,8,10,20000),(2,8,10,20000),(1,8,10,20000),(4,5,8,20000),(4,11,13,20000),(4,11,13,20000),(4,5,8,20000),(4,5,8,20000),(4,5,8,20000),(4,11,13,20000),(1,9,11,20000),(2,10,11,20000),(5,11,12,20000),(5,11,12,20000),(2,10,11,20000),(1,9,11,20000),(4,11,13,20000),(1,8,10,20000),(1,8,10,20000),(1,9,11,20000),(1,9,11,20000),(2,8,10,20000),(2,8,10,20000),(2,10,11,20000),(2,10,11,20000),(5,11,12,20000),(5,11,12,20000)],[(3,8,10,20000),(3,8,10,20000),(5,6,9,20000),(5,6,9,20000),(10,11,13,20000),(10,11,13,20000),(4,10,12,20000),(4,10,12,20000),(5,6,9,20000),(5,9,12,20000),(5,9,12,20000),(5,6,9,20000),(5,9,12,20000),(5,9,12,20000),(4,10,12,20000),(7,11,12,20000),(7,11,12,20000),(4,10,12,20000),(10,11,13,20000),(7,11,12,20000),(7,11,12,20000),(10,11,13,20000),(3,8,10,20000),(3,8,10,20000)],[],[(5,7,8,20000),(5,7,8,20000),(5,7,8,20000),(5,7,8,20000)],[(7,11,12,20000),(7,11,12,20000),(5,12,13,20000),(5,12,13,20000),(7,11,12,20000),(7,11,12,20000),(5,12,13,20000),(5,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(760702,[17730,17737,24204,21667,15803,21752,22411,23209,17803,17662,21690,17630,17772,19354,17513,20057,17953,18294,18852,18888,17698,16339,16355,19261,21103,17766,18341,19658,23957,16883,19706,13814,18462,18397,22711,13365,19824,16455,20792,21834]),(690445,[10031,13448,27589,10236,22550,12055,14162,18890,23043,10489,18832,15587,15887,17743,7503,16855,14444,17011,17418,21736,18696,22009,20768,2896,23856,17627,15462,19418,15378,12281,27272,27441,13013,19689,25045,20769,14326,23974,10226,14790]),(722991,[10137,8090,24269,15533,28354,16606,21197,18914,27858,13843,25063,16157,29310,14434,16847,11330,15754,21991,13948,28767,19887,19870,7362,7425,13323,14763,13892,15815,14587,16362,28209,28025,16714,16046,19241,20673,19555,19852,15874,17114]),(754788,[22395,19308,13071,14821,20168,11741,12876,25529,10405,19372,24325,7239,23475,22384,17005,20648,26598,18604,12812,16351,20771,17836,18808,14386,19403,18144,13313,16830,27788,30704,6558,19392,14525,28715,18597,25177,28585,16205,24587,15337]),(782449,[30148,21952,18035,8640,16429,27189,27332,10145,15329,26450,17059,26884,22818,18017,10954,16961,30772,16268,22235,35973,16965,25312,21907,15569,19883,19545,16064,16709,18259,14290,15992,12805,20246,17509,19812,19692,14074,18120,20671,19435]),(795032,[27767,16390,22219,16107,16444,30509,13127,31264,20574,19434,22465,26067,22024,17425,23761,16217,16614,9161,24022,14504,22520,14105,24281,22533,16319,31523,21729,7561,21474,18725,19075,21336,17349,22886,15668,22255,18946,25347,6466,18839]),(743615,[9422,23931,22218,16463,15847,17287,19834,17449,20671,17941,19692,25457,26181,15637,15237,11185,9203,32288,18902,14095,23221,11760,31612,19371,13693,20648,21960,28422,12791,21195,5146,14597,20460,22447,15349,17392,15056,16843,18215,24497]),(766581,[11738,20539,25419,24111,16289,6667,16802,15382,18313,26121,15129,26898,21806,16762,11455,20066,20938,11643,23577,7052,13589,27316,19040,29649,19659,23016,15682,17118,26658,15451,25222,24311,22995,17359,17169,23886,14890,17144,26982,12738]),(712434,[17209,9621,2402,18397,10799,23201,17182,15573,12250,18426,20220,16142,14019,19282,20588,16032,20822,25428,22381,13794,24957,13463,13177,24694,24688,16603,12511,24639,11089,18351,32863,16661,20036,23335,15056,22123,12885,14040,18552,18943]),(743451,[31489,16917,17447,23491,20224,8039,14282,17591,38084,11737,6095,19972,13151,17554,17809,18667,17226,22654,16691,23269,17889,17475,23020,26497,16468,11870,13006,14270,18876,21245,18658,14283,16225,24349,18608,11000,25898,21685,20175,19565]),(795954,[11590,20510,17703,10105,20164,34527,10691,13039,23368,16826,14391,22495,18810,21957,26398,24562,15413,14746,18990,17312,11757,22943,16513,17125,26467,9430,29376,20052,24482,24137,18729,22992,30864,17600,13400,18611,27325,22931,27402,20221]),(807536,[10225,16046,19651,22844,25186,14045,24612,22637,15812,19871,18823,6691,12470,23801,33813,23261,27498,20250,24498,25368,23756,17078,30368,26405,16515,15512,18105,22560,14926,13883,15430,18970,21091,4070,22469,27400,22307,26773,20790,21726]),(781831,[19367,28033,9897,29361,29686,19356,20085,12449,18502,17168,17669,15578,20035,18335,18488,28135,12018,4047,16485,21391,27890,17384,15054,15007,16905,27567,22173,24353,16578,21502,18417,22712,19144,21592,22082,16035,15373,15385,22556,28037]),(773824,[32472,15657,16839,19247,25454,24569,30510,16517,7365,26400,17025,29193,17354,14750,9778,12644,19722,16975,22089,29466,23689,31168,21282,14649,22475,8174,18580,20727,20387,16081,12949,15648,19931,13631,19045,26635,15329,13861,17660,17897])]
private def n6_1 : LNR := [(768007,[17706,16059,20178,21400,16967,20953,22589,21543,17680,19312,18871,17371,20536,22365,20612,17496,20735,19470,18875,18039,19549,24230,20382,15749,19513,15873,20019,15482,23810,22393,18413,19104,15103,22309,14809,14843,16399,19424,19942,21904]),(737940,[23907,14848,16319,9712,20665,14736,15857,28292,14107,20540,33914,10902,14484,27335,13078,21765,20620,20882,12736,13475,16228,12686,14609,19992,17250,24822,10757,23249,25902,25067,10851,13705,14078,19105,21634,21569,26100,12165,25779,14218]),(751852,[13454,17269,30050,13907,25760,15804,19717,24786,20041,19610,21471,19267,17939,19197,16237,20073,9413,18568,22193,26473,20085,13168,11599,6985,15878,3772,15997,17416,14504,19655,32097,26713,18614,24000,26469,24238,17082,21741,13933,16677]),(754534,[5471,21690,21092,15414,20016,20338,24317,19370,18836,15275,12071,27213,28323,22364,19276,19432,18887,28224,21997,13151,25109,12961,24710,21601,9399,25458,13064,28203,11428,22176,7995,14342,21718,24431,22297,12412,15266,15033,15640,18534]),(778381,[10999,25126,23626,23682,18286,7083,13121,19990,11910,31813,16231,29343,25935,13164,20880,20831,19211,15288,14224,10685,18344,25309,17825,29167,16800,15377,22480,25519,26941,7452,22942,18824,12122,18810,17089,24936,19575,24817,26767,15857]),(806903,[26921,20991,21503,20500,21389,25348,7830,24500,15721,16654,28285,29991,22491,13506,19936,18252,25079,11124,30972,18402,23598,11023,26570,16873,21446,28032,23007,9301,23021,18962,19717,21052,20988,17670,11860,19179,25104,21761,5977,22367]),(692132,[17887,25664,16192,21754,15097,22856,16808,14172,28689,28109,17078,12373,14272,15318,20989,17689,21753,22144,15247,9649,11813,19093,10823,18701,15491,19254,29694,9131,10542,21805,11066,17196,14687,12390,20042,25005,10587,18607,4897,17568]),(812307,[19075,27882,14394,28910,24226,19928,17757,14885,25847,25028,21310,13793,19473,19953,20559,21016,9365,7858,9589,24556,24853,21576,17546,14897,28236,30668,15801,20201,16271,22199,19668,24228,29029,20625,21086,12005,14379,20110,27824,25701]),(789203,[14941,11945,17436,21747,23806,15749,25471,21025,13629,23313,18262,4217,12576,20114,27417,17966,23332,17192,29376,27224,21536,16853,33997,25262,15325,14796,20402,16021,14241,15282,12986,23230,23051,8975,24770,25743,23012,27090,20154,19739]),(741948,[22320,10672,9430,22637,11423,26227,25589,9258,14326,13057,12751,14393,12639,13119,24127,20755,18040,28013,14057,14440,22099,9027,15124,20554,20625,23746,14258,21018,25540,17145,35095,17604,20492,25136,18135,29092,17785,12546,16598,23056]),(731353,[31979,12838,23326,26787,17389,9510,10452,13562,31347,8484,11281,19521,17250,17267,18506,20894,14818,24327,16615,24773,16586,24494,16708,28582,18724,11574,10949,13007,14069,16057,13044,12385,17091,25406,21686,10713,27769,19245,22443,19895]),(723791,[20052,17979,11445,23809,6660,19407,24797,12510,12377,9388,20624,12671,19294,8552,24071,13817,21372,21764,25016,17269,21182,9756,16039,18534,25085,20045,17626,23556,16923,17599,30190,15955,16710,28400,12904,24363,21425,17471,17594,9560]),(785891,[22298,28795,19401,28196,14616,22630,19508,20654,27199,26318,24416,18858,9132,18138,18329,18243,29119,31458,23493,15673,9184,20492,7757,15068,10700,24466,26956,18657,9679,21322,19244,24616,16589,15021,21456,18129,13771,19792,19851,16667])]
private def n6_2 : LNR := [(774815,[21017,20686,18597,19092,18206,18922,23007,24996,16319,18297,17472,15481,20218,22532,20262,19914,15316,20419,22504,18633,14891,19683,19556,19520,21970,17989,17726,14736,18940,17075,19020,25172,21660,21415,20227,16093,17899,19439,18495,21419]),(738613,[20483,25951,16558,11977,22590,16241,13645,22006,16194,11201,32679,7883,16442,19247,12151,25141,19931,20489,10813,17242,15890,22406,22335,13647,21919,22601,12605,15695,28478,23273,9698,11287,17522,22959,14996,28994,19461,15170,22175,18638]),(783987,[20191,26585,23681,28591,15379,19719,15294,19208,24399,26715,22947,18675,14623,17242,17697,21345,27779,32620,19482,13279,14115,20947,6098,16560,25685,22181,29805,22331,12849,19414,13447,23560,15644,11814,24409,22191,12821,21036,9512,14117]),(760868,[13640,20642,27839,14015,22896,15967,25184,14344,18420,17310,18508,23500,21968,19191,16341,13758,14033,29007,26267,9497,22384,14050,29458,17045,15860,24535,18132,31413,22635,24499,11446,12556,26020,20260,18066,8990,10372,17159,14896,18765]),(746967,[27186,17177,19660,6200,16742,29481,23935,17069,20996,25593,9340,21691,22219,18004,9035,15286,24916,9243,17529,31508,16403,23609,21077,20736,17705,17853,17091,18123,19732,14121,12683,15250,14454,17380,23799,23700,11265,15280,19180,24716]),(799161,[21418,18872,21757,24630,19608,29972,15649,29674,18282,12329,24053,30261,24440,19012,15465,20431,25627,10584,21993,9482,24932,12843,26712,18199,14607,21977,21540,12421,22485,18487,25042,18466,12871,18476,15317,19401,27683,21851,9260,23052]),(773594,[13287,22863,16160,12288,20714,33952,10932,12884,22084,14976,14492,20095,17896,23555,24508,17848,14754,17310,19995,19261,12089,22374,15963,19687,17338,8527,31722,20837,24829,23392,16897,20824,27520,16736,10865,19297,28103,21282,28829,16629]),(800215,[18048,29605,17329,26585,21679,18601,16191,9770,17810,24789,10668,15628,23487,26244,20064,20756,8670,9618,16967,22260,35081,20096,16943,11534,25235,31120,20222,17010,18291,24885,23435,19307,17550,18646,23470,20941,18059,16050,23898,23673]),(765068,[7836,12351,15491,22525,21495,15660,18337,24156,15040,21276,19417,12677,9063,25663,25713,18123,29484,15749,27781,25385,25467,17363,27041,21121,24422,16674,19501,23579,8708,11301,17914,12926,22145,7718,20698,24252,20164,22919,16745,21188]),(776048,[13693,22899,10997,8528,14793,30693,14904,12163,24035,18331,18043,22912,19342,18858,25607,23804,14836,15676,22914,15234,16225,21199,15202,15577,21728,8011,24528,24262,23163,20383,17359,19254,27784,17116,17742,15766,30173,26040,29955,16319]),(746442,[33567,13779,24611,20219,17583,3565,15149,15993,27745,10926,12116,27805,11911,22128,24311,19106,17047,17485,13993,24611,18871,16597,18691,23834,20682,14929,19550,10195,11879,26226,17896,12754,17184,21894,18765,12840,23007,22951,23378,20669]),(746860,[12748,23778,21057,11388,23192,17984,23106,14968,19527,17373,23565,25013,20701,10333,16444,18707,9328,30260,21118,14109,22629,14461,31231,20332,12891,21197,18938,21841,7646,23695,10175,13664,23825,23568,16414,12513,14766,20312,17558,24505])]
private def n6_3 : LNR := [(742105,[17917,17551,17748,17931,15701,15815,22373,22244,19434,19005,19005,17378,22194,21755,17745,18911,15296,21513,22333,18400,16895,20702,18092,18419,21415,20234,18204,14955,21471,15952,20266,19820,16332,13780,17512,12559,20453,15877,20482,18436]),(811669,[28058,14115,21319,20066,22301,28872,11174,24405,23767,17581,29691,25112,24433,18600,19143,12637,22468,12000,22903,9783,21789,14350,28990,20238,18108,24711,18438,13986,25215,17894,25666,20212,19626,19913,19956,13916,23539,27093,8738,20863]),(734687,[19923,22227,22083,26410,17103,22334,17913,12880,20582,29659,22507,19673,14085,21581,19869,21858,29528,25967,16383,12964,11095,23060,5631,14779,14121,23665,21479,17908,9287,24782,13432,21376,16153,13806,22037,15894,18006,13232,5434,13981]),(769214,[10039,23270,26492,23095,13752,8703,16390,19457,17015,22347,14046,25612,19284,12582,12804,22372,25041,11758,19811,11956,13887,26866,18173,27724,7637,19889,18489,22680,26675,17242,27581,23227,19915,21349,13303,25478,15644,17800,27513,22316]),(801538,[29050,19179,20386,9094,12628,25409,24106,16562,20621,26434,17779,26936,21283,21452,4574,11956,27457,18670,20468,33064,21364,24073,20708,18205,28041,14936,23081,24938,18297,11550,16487,15189,15689,20113,19783,23589,11493,20255,22296,24343]),(771993,[29028,12142,18126,27342,12595,10724,17423,14837,29723,11723,13186,24935,14344,19164,20890,24624,12561,29046,9676,21696,26954,22819,19830,21453,14132,14907,22170,12261,20099,19193,19204,11718,19070,22271,20245,22241,26085,21991,15384,26181]),(763255,[13489,20044,7605,12325,24347,26650,10408,17435,23032,15605,12809,28342,17387,23654,23793,20671,17312,18012,17163,17995,4478,15124,17463,19060,22819,13323,30038,25039,20641,22730,19978,20276,24176,10239,17936,22537,24933,18282,26174,19931]),(805459,[20965,31232,18074,27219,28259,20245,21003,17336,22835,25495,13032,12213,23090,24158,19968,14940,9743,6447,14171,19904,24714,15785,16558,15430,24246,30918,19211,20499,13691,21007,21998,21440,20482,22242,19728,17039,17317,17846,27331,27648]),(781307,[22902,26358,15286,24431,27858,18289,17793,9442,16665,20456,17509,16297,16948,26755,22618,19943,12829,7106,18696,24010,34420,17686,9510,18497,22165,30958,22203,17080,18308,21869,19610,21166,18429,18326,14116,12263,11658,24200,26604,20048]),(815267,[18298,23665,14961,9358,24647,29048,12073,14059,16246,16323,8436,17419,23121,21113,25732,24179,17076,21493,20393,19113,10590,24687,19507,23607,23887,13354,31367,24171,25516,23686,22245,22741,27642,15430,22201,18885,29862,22583,22091,14462]),(719133,[13240,19216,23867,21593,13210,6206,16494,14666,13107,23539,18695,26566,24640,11422,20430,16986,18882,11115,8617,19366,9885,21571,19264,28973,8132,21871,13747,24258,26787,16290,24335,17303,16885,16930,18103,22262,11303,23337,24181,11859])]
private def n6_4 : LNR := [(756524,[16707,19987,17496,22273,19380,18318,22423,20289,17032,18273,19393,20137,18011,20860,18831,21010,15155,21737,19938,22102,18301,19221,19041,16634,20087,19573,22160,14259,25335,18698,20606,17594,18331,18348,16064,14278,21008,13146,15592,18896]),(723876,[18180,19191,2734,6998,19223,10639,6168,31786,13052,19566,30434,15649,20889,21432,15151,18408,19911,21053,11831,19304,21148,21212,15347,21088,20200,20888,15637,20526,18518,26561,14790,10212,20996,19786,15077,26552,19009,12378,22331,20021]),(739159,[11587,9649,26791,16818,17913,13118,18541,18833,24980,18767,26724,13333,25561,16193,11865,19499,17258,18592,17465,25251,19088,16155,17298,6417,22010,5199,16976,17152,16017,16005,24767,32664,24858,22800,23389,18347,14567,20854,17820,18038]),(753540,[23388,19124,16735,7463,26623,14634,14902,26587,11941,18311,29918,10968,20998,26489,17654,19970,17611,19954,16050,14660,17075,15077,17989,19270,19190,21880,20177,9497,21851,22687,11766,8478,17531,28784,23944,30540,19880,16704,27137,10103]),(820506,[30323,17080,20827,17613,16174,26714,15233,30029,20350,14729,29210,27795,21470,14385,28009,20693,25375,7569,23804,14848,26379,17227,23503,22722,14970,21536,19946,16669,21514,19892,21358,27660,15375,23988,17504,16910,22210,18268,9910,20735]),(756967,[17790,27663,27592,24994,12293,21440,18343,10154,23422,24239,27486,15627,15283,23117,19398,11216,22720,28684,17588,10269,16357,24540,6181,24268,17502,18424,24034,10389,11113,22526,14884,21295,20856,14683,25397,20892,16504,15693,13518,18593]),(710270,[10755,21514,22636,17176,15934,19306,20347,12115,21079,10785,19470,23869,20722,11603,21049,17049,15194,25723,25436,11909,23156,11690,30363,10772,12493,22675,20229,28799,12595,19272,9616,14063,16565,25158,13855,14348,12643,15914,23070,9323]),(767829,[18681,14859,19354,32168,24180,19626,26291,25785,12160,22856,17431,13761,8049,17585,22408,15350,17003,15754,29198,20674,23284,22459,26458,20863,18141,10191,10020,21943,17696,16438,9605,15651,23723,5812,22797,28533,21053,21030,20020,18939]),(707528,[25976,9862,11944,23487,14011,21288,24943,11051,9632,16243,14171,11168,14835,15366,22881,14574,19067,25472,16854,12882,15435,5931,13838,25074,22402,17904,12176,24605,16799,14270,30435,21880,18307,26089,11676,25549,14861,14445,16496,23649]),(770661,[7986,13657,21551,20320,22344,16760,23100,22266,19302,21051,19477,8956,5014,22904,29849,16979,25223,16373,24688,23621,25922,15901,29827,25700,22053,18071,15148,16628,19098,10911,11905,19666,18576,4448,20769,24371,24658,25582,18212,21794])]
private def n6_5 : LNR := [(747050,[23435,19936,21111,21871,16510,18135,15581,23696,18949,17910,18301,14376,19963,17821,18059,16749,17311,19736,19085,20499,16421,17372,20774,20596,21160,15242,21219,18986,18552,16376,20432,21458,19453,16840,20749,12377,17418,14217,20495,17879]),(745032,[8710,8490,25763,17359,28847,18195,18046,18097,18655,23626,20488,15700,20419,21160,9506,21086,13706,21303,22146,28356,19473,13653,17742,6874,12901,11067,21381,11592,17241,17342,24478,27626,17210,27082,24438,22461,18107,25063,17988,11655]),(765222,[12172,9155,24869,14140,23619,11111,18695,20227,26778,17883,21863,18946,22508,20983,15020,23991,10392,24267,15487,27871,27884,14778,13762,6396,14721,13891,24683,18603,21623,18045,31633,27041,17169,20215,22350,25022,18273,18382,11617,19157]),(816424,[29450,19892,21578,10910,16603,28209,28047,10412,20052,20927,24428,23879,22741,19755,10303,16970,25705,18819,23241,32937,15984,28797,21129,20336,23401,16646,17603,20895,19077,8870,14274,17294,16291,22874,25079,25896,12823,15490,22059,26748]),(778755,[21726,22954,20182,17794,12146,24689,13795,19502,14772,8158,27446,26729,25500,9592,22609,18134,28353,9363,30313,16811,24616,10165,23868,14969,17758,23779,22239,11657,24091,20940,19634,23636,15352,22264,17359,17585,28260,22051,9578,18386]),(750589,[19725,27018,16690,26858,19260,21536,20533,17651,18886,24902,23518,23766,12632,19290,20973,13862,29084,33477,14949,9698,17392,22367,6471,13226,17210,18659,23042,9541,15019,24107,16587,23973,13733,11438,18789,16287,14056,21230,13842,19312]),(750185,[20991,26253,17552,27845,25925,19982,22172,11883,21497,13830,18231,10615,17816,22095,17555,18037,16118,2656,19205,19996,25372,17236,8472,13303,16753,29649,17319,18511,17641,19742,21814,11870,22462,19724,19806,13027,14742,18330,24695,29463]),(799810,[9100,18171,18313,22943,19082,20057,29400,24376,18579,20822,21241,9008,5988,19992,28560,18245,25794,17706,22049,25641,24491,18797,33113,24138,19174,20318,16717,15890,15037,15263,13019,23432,20026,4329,21959,26290,25697,23556,23109,20388]),(725279,[20399,10681,8704,20831,13708,21506,28148,12588,15571,16727,13965,13460,13843,22206,22408,18964,19647,20430,20528,11894,13428,5545,16152,24982,24602,18734,14287,25872,18501,16568,32222,17990,18054,31282,12128,24232,17039,13847,14811,18795])]
private def n6_6 : LNR := [(752249,[16859,20054,14650,20747,18356,20096,20620,25848,13759,16715,16710,20095,19544,20956,19234,20195,17360,21161,17840,20877,18930,19612,17100,20880,19465,18643,20282,17025,17758,14060,21442,20313,19799,19324,20350,13721,19564,13607,18026,20672]),(788868,[22462,25072,15532,13442,27255,11453,12307,29611,23973,18220,27301,9247,20999,21884,18420,19538,25205,22578,18566,17183,20987,15931,14843,20246,23223,18500,17034,20547,27911,21072,13273,10129,25544,26948,17515,28299,21870,8039,24708,12001]),(740459,[12806,21785,27999,9207,22175,16990,23091,17820,17187,17097,14328,29150,18698,19187,27929,14401,15221,28570,17074,15376,25982,14509,26457,12850,14354,23945,16050,26430,15999,21765,11975,13579,21382,20929,15575,11928,8603,17211,19244,15601]),(749850,[13971,25389,21398,21132,19163,7631,12262,16774,14084,27109,16144,26083,19911,8120,18995,24096,19796,13627,13447,10546,16525,23104,18243,30009,13456,14983,20298,25001,26637,10096,26138,22474,14681,19384,18347,22894,14637,26348,19347,17570]),(808689,[28166,19760,15814,11845,21305,27688,33446,14928,21494,23884,19392,25875,22936,15870,8199,18716,27660,14665,17006,26152,22097,26819,23138,23602,26932,11020,21390,23557,18741,20890,16756,17038,13175,15824,26965,19024,9129,16276,20313,21202]),(749643,[27145,9979,21181,22365,16117,9022,17596,19801,26216,13417,9909,19589,18000,21054,18678,19925,19957,20893,6858,23675,19397,24378,24938,25412,20170,15602,18828,12261,15502,26487,20409,10898,14229,22177,13210,9907,28111,29840,16562,19948]),(800033,[18270,16954,16154,11938,18417,31162,14484,15276,16639,12971,14854,25125,21493,24086,23387,23364,14560,19533,15277,22089,9877,18353,14985,23071,22283,20940,22013,29756,23300,28747,20907,21902,27744,8262,24046,20937,27970,25496,25090,8321]),(782071,[18159,18912,18921,8805,21635,28456,18256,15494,23272,13859,15172,21892,22561,17534,29066,16062,14382,16581,23080,14049,6977,25125,11823,17028,22817,13270,25965,25752,22233,19846,18274,22058,26097,13452,15492,17488,34639,20829,28903,17855])]
private def n6_7 : LNR := [(762370,[19158,21732,21226,18440,14975,20596,18662,21874,17828,17892,18603,18644,16455,20003,24967,20380,17516,18565,15612,21442,18370,18656,18653,20119,21000,17898,16740,14581,24665,15243,17777,22407,19577,19130,22511,15032,16317,17419,19576,22129]),(768997,[24247,21818,21933,24616,19694,21343,16788,14227,19797,29078,18958,15399,19303,18531,20681,19620,30928,31643,15883,9475,13156,22992,4955,19714,14203,23976,22999,21261,15499,25371,14953,23035,18051,11330,26828,13437,16369,20601,7088,19217]),(758516,[10968,18281,20420,15801,18059,19048,22255,19331,20231,16721,18846,27572,22067,14250,20052,21985,13032,27684,16407,12623,23547,13844,29434,20475,18483,23102,17711,32278,8121,19157,2621,22337,22939,25546,21154,10875,15270,17895,19693,18401]),(785415,[10782,21685,22300,23262,20631,10731,14197,15301,13589,25861,23440,25738,21242,13138,17714,18975,21642,14642,15514,17634,13379,29945,22015,35589,10403,21989,21203,17587,16979,11988,30944,21778,19325,26726,20942,20060,18580,19009,27442,11514]),(715075,[20748,9805,10454,23416,8966,23175,23827,15880,6294,12993,19135,14765,16476,12964,25469,14532,17753,24806,15117,17552,15877,10460,13034,23196,26187,20952,11104,30004,17534,21833,30206,18858,17016,26098,9809,23631,16533,18518,15784,14314]),(709325,[32287,11400,20792,31825,19666,12149,13449,16085,20835,12041,9924,21337,10769,14788,17749,20740,11187,19883,22081,24775,18183,27388,18478,21203,17547,8745,12138,13119,13147,20590,8040,10495,20661,19715,17958,16607,27610,21482,17125,15332]),(789602,[16806,25369,15114,30424,24050,20449,14831,12257,23513,25126,15078,10891,27061,20264,22953,17766,17258,7473,21513,20888,26183,22370,19580,8235,20372,26328,11258,21158,19142,29376,21135,19909,8669,19953,18183,16016,17926,17901,26796,30028])]
private def n6_8 : LNR := [(750994,[14593,18162,17926,22298,19041,20167,22759,23383,16245,14106,16634,16082,20451,16635,19440,23069,18634,20415,20946,21357,16316,19028,18411,18914,20640,20768,23388,16374,20606,15310,18519,18008,16283,19289,19858,13825,17621,17117,18713,19663]),(761824,[22998,16417,19983,13409,26754,14129,14243,30942,12634,22538,27784,12070,18519,22330,15012,25114,20176,21937,13608,15974,19870,17348,15940,16782,23823,22309,17474,17969,23992,24760,10116,9952,15374,26158,12266,28712,27856,9963,24118,10471]),(709376,[11165,10386,27219,12221,27597,12493,15356,20523,21560,14115,21903,15161,27682,15636,9551,14582,13340,20571,16496,24649,19718,15722,12470,9210,18384,7809,10402,17273,18107,20037,28611,29255,14242,15072,23728,20598,19725,24316,13736,18755]),(770708,[7745,28763,24519,22867,16348,5516,15034,15353,15194,27788,14564,30309,18579,16498,14319,22601,19831,11200,21343,16612,11392,21166,22192,27343,12906,21844,22273,17072,22173,17276,30736,19871,14118,22943,17544,26141,20093,20461,22711,15470]),(750260,[25174,18833,20642,7753,16748,25210,32006,14749,23551,21309,10443,21179,19313,21440,3859,14081,29228,12943,16078,27452,17426,26510,21107,17918,23315,16425,19402,19837,23508,16336,13736,19303,12376,17645,13142,23974,11708,17687,16745,20169]),(774170,[22860,26355,13247,26807,23579,20249,18538,14431,23445,24809,11799,12085,25294,21038,17409,17737,7077,4566,16946,16171,30622,15943,15772,13020,23488,31221,24101,19345,12530,22343,20720,16923,18057,17362,23625,20983,14256,20276,25743,23398])]
private def n6_9 : LNR := [(741562,[19870,20611,17236,18542,19186,21236,20162,21543,15864,17513,21427,19720,21012,22850,22111,21680,15184,19612,17114,21510,18027,20441,18722,20808,17775,18679,14743,15632,19819,15143,20512,17670,18918,14545,16941,12411,16378,17676,16491,16248]),(776900,[20221,20771,15117,14740,24763,11960,17902,28509,18331,18318,25858,9134,23051,25433,18914,20143,25799,19375,10114,17221,19357,23053,15830,17107,18840,19604,17247,22817,28760,24699,10208,9704,21779,27018,20723,28587,23715,14369,16751,11058]),(719593,[7776,19172,26287,10157,18603,16851,20403,19966,19917,17667,18816,23509,14622,17172,14039,16076,12513,26770,21675,11242,19956,21672,33479,8039,15594,28220,15820,29470,10329,21400,12302,11745,19582,23583,18852,10382,11946,20207,17676,16106]),(789430,[14564,18156,24511,22413,17259,8046,17393,18998,15611,28549,20346,28040,20089,13894,18375,17489,19449,15662,22225,15695,15579,28935,16447,27853,10352,26144,19542,24944,24683,6869,27807,19991,13781,19562,15724,21662,21439,25092,31620,14640]),(801790,[16366,17704,23022,11086,16602,29750,17010,19008,19265,14934,13866,21460,21455,22851,25762,28229,18599,14777,14006,16802,5833,17447,17431,19521,23497,14625,27583,23512,21277,27204,19546,16035,30127,11168,16717,20967,26130,23697,29263,27656])]
private def n6_10 : LNR := [(733603,[23391,19078,17798,19286,15864,16460,21443,19471,18251,16237,22281,16916,20697,21890,19654,20295,14362,17273,18068,18900,16517,19429,19794,20160,18304,17912,20562,17664,19216,14854,19249,20413,22804,14027,15868,13905,17058,15726,15618,16908]),(775213,[19343,24211,22615,22657,14283,22191,19010,20022,26883,27133,25116,19540,15192,19226,18683,13034,24932,32957,23157,16334,11387,23654,2795,15119,14867,26546,21767,17721,12944,23712,15666,22996,16777,9569,19204,20494,21207,20502,13306,18461]),(763989,[14879,20960,23086,13688,16490,19732,18726,13710,22435,22891,16462,24933,27639,20669,27832,15312,12684,31622,25989,14753,24527,16620,29474,15415,9828,19693,7636,28432,17899,20282,5567,19058,23117,27060,17707,14238,9839,18272,16488,18345]),(753720,[26582,15119,23214,27095,11128,10557,12846,12241,20604,10824,13849,20846,10374,19378,10999,23808,17649,23015,18577,29955,20304,21832,17656,25876,24231,19276,15565,13140,15255,20608,11267,16940,15434,28359,20628,11528,32010,25156,21715,18280])]
private def n6_11 : LNR := [(752696,[23774,18522,15915,18199,19364,17349,21902,20682,17328,17703,16676,17775,18545,18777,17974,20472,17871,17555,20014,18476,14314,18796,22328,17778,19557,19698,24259,18180,17325,17801,20548,25908,19952,16536,21693,14551,18723,13973,18009,17894]),(712857,[22479,18539,11221,8938,23517,15923,8000,29919,20169,25662,24596,6207,24128,16797,15922,20568,20149,17989,12484,8378,14532,16879,16636,16110,22251,21320,20313,11358,19207,20659,7330,10596,13743,26855,24768,31983,17057,13607,20391,15677]),(790030,[26821,20106,14850,9483,15757,30256,27085,7668,16371,24555,17252,28635,22391,20132,10462,18922,24870,23932,15268,31403,26704,24592,23350,18439,22215,19052,15369,16665,24051,14058,18579,16045,15585,14946,21507,28129,13322,12649,17148,21406])]
private def n6_12 : LNR := [(764155,[15625,19286,19023,20299,17782,21393,22310,24820,19747,18477,19175,17697,20923,21031,17736,21552,18585,19860,19392,15585,17066,21234,17840,18116,22407,17942,15869,18177,18546,19880,22396,13254,19041,18594,17740,12361,18484,22078,19969,22863]),(707026,[9645,21517,12098,17105,12626,3421,7397,19797,12411,29437,20148,25319,19964,14960,15968,21059,23241,12095,16201,17684,16563,25213,18371,26006,10479,15496,22279,26267,20801,9247,25205,17822,21120,16033,15103,17000,14768,16796,20638,19726])]
private def n6_13 : LNR := [(778328,[21610,20827,18570,17909,19527,18929,19960,26121,19608,16274,13711,15930,22054,21021,18943,21686,17337,22331,20039,17471,19233,24480,21241,21565,19326,18833,17431,18997,21509,18925,21375,21918,18441,18386,19807,16116,15411,21289,16030,18157])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 16384 40 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 268435456 19042 14503910560 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 268435456 19042 14503910560 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 268435456 19042 14503910560 cN6 5 9 = true := by decide
private def cP7 : List Nat := [1,2,3,5,6,7,8,9,10,12,13,15,16,20]
private def cSh7 : LNN := [[11,0,1,6,2,3,4,5,11,8,9,8,7,3],[0,11,0,5,6,2,3,4,10,7,8,9,8,4],[1,0,11,4,5,6,2,3,9,11,7,10,9,5],[6,5,4,11,0,1,1,0,2,4,5,7,8,7],[2,6,5,0,11,0,1,1,6,3,4,11,7,8],[3,2,6,1,0,11,0,1,5,2,3,10,11,9],[4,3,2,1,1,0,11,0,4,6,2,9,10,10],[5,4,3,0,1,1,0,11,3,5,6,8,9,11],[11,10,9,2,6,5,4,3,11,1,1,2,3,7],[8,7,11,4,3,2,6,5,1,11,0,5,6,10],[9,8,7,5,4,3,2,6,1,0,11,4,5,9],[8,9,10,7,11,10,9,8,2,5,4,11,0,2],[7,8,9,8,7,11,10,9,3,6,5,0,11,6],[3,4,5,7,8,9,10,11,7,10,9,2,6,11]]
private def cU7 : LU1 := [[(2,8,10,20000),(2,8,9,20000),(2,8,9,20000),(2,8,10,20000),(4,11,13,20000),(4,8,11,20000),(4,8,11,20000),(4,11,13,20000),(8,12,13,20000),(4,9,13,20000),(8,12,13,20000),(4,9,13,20000),(8,12,13,20000),(8,12,13,20000),(4,11,13,20000),(4,9,13,20000),(4,11,13,20000),(4,9,13,20000),(2,8,10,20000),(2,8,10,20000),(2,8,9,20000),(2,8,9,20000),(4,8,11,20000),(4,8,11,20000)],[(6,8,12,20000),(6,8,12,20000),(6,8,13,20000),(6,8,13,20000),(8,9,13,20000),(8,9,13,20000),(6,8,12,20000),(6,8,13,20000),(8,9,13,20000),(8,9,13,20000),(6,8,13,20000),(6,8,12,20000)],[(9,11,13,20000),(9,11,13,20000),(5,9,12,20000),(5,9,12,20000),(9,11,13,20000),(9,11,13,20000),(5,9,12,20000),(5,9,12,20000)],[(8,11,13,20000),(8,11,13,20000),(8,11,13,20000),(8,11,13,20000)],[(5,11,12,20000),(5,11,12,20000),(7,11,13,20000),(7,11,13,20000),(5,11,12,20000),(5,11,12,20000),(7,11,13,20000),(7,11,13,20000)],[(6,11,12,20000),(6,11,12,20000),(7,12,13,20000),(7,12,13,20000),(6,11,12,20000),(6,11,12,20000),(7,12,13,20000),(7,12,13,20000)],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(98970,[2887,4257,4256,4384,4895,3396,4014,3274,3828,3880,3949,4141,3656,3085,3416,3422,3067,4230,4523,3308,3822,3000,5205,3534,3927,3614]),(96732,[4281,1936,3296,2664,3696,3930,4009,3938,4444,6099,4241,4093,2377,2965,3982,1766,2971,3182,1679,4359,4540,6102,5531,5327,3236,2088]),(99027,[5474,1980,4478,4882,5400,6152,5120,4507,3439,3131,4390,3615,1837,5607,4145,3527,4120,1753,5185,3215,3353,1742,2815,4455,1546,3159]),(108034,[3178,3870,2493,6086,1288,5826,4562,2749,3927,2797,5231,6742,3390,4527,3024,4006,4747,6011,3702,3360,5368,5190,3048,3909,4534,4469]),(85371,[1926,5140,4108,4214,2485,3120,3978,5896,4413,1009,1686,3242,3828,4357,2780,5281,2463,1821,832,2370,3026,3457,4569,4343,3261,1766]),(80737,[3187,1688,4828,2098,1962,3341,4910,2277,2827,3328,2141,3862,5342,2658,2529,2285,5506,5243,3340,3619,3840,1652,2702,1899,2410,1263]),(102433,[2447,5941,3197,3262,4869,5657,2132,3916,3607,5193,4989,1941,6713,3568,5276,3794,5120,4795,2607,2938,3528,3733,3044,4566,1903,3697]),(101326,[4832,2783,3246,2146,2971,3262,2654,5413,1299,2043,4464,2934,5301,3911,2631,4209,2902,4203,5672,6004,4988,3611,5362,5247,4291,4947]),(92230,[5528,5781,1560,4630,3342,4263,3786,1159,5224,2627,3211,722,3669,3928,1953,3905,3371,3685,4066,6195,1321,4835,4386,1853,4262,2968]),(84689,[3104,3164,3373,1777,3196,1255,1896,710,5384,2591,4826,4179,2244,3153,4003,4660,3820,2005,3663,3329,4572,2586,2929,4103,2032,6135]),(102209,[3331,3530,4231,5206,2679,451,4173,3803,2562,6367,4813,2128,3413,5609,5725,5610,3772,3646,4210,4056,4153,4006,3065,3205,5412,3053]),(88196,[2998,3732,2169,2278,3741,976,3298,1322,4957,2286,4549,5246,3023,3352,5847,3448,3318,1994,3823,3367,3753,3372,2413,4164,2664,6106]),(100785,[3861,4354,6413,1078,3256,5315,3441,4755,5184,5111,2273,3902,2014,4650,4649,3769,1492,4976,4425,3673,2399,4190,2701,2630,4528,5746]),(79476,[3641,2485,3901,2848,2004,2394,3817,3685,2178,4097,2196,3641,4000,2956,2565,668,5324,5500,5131,1467,1898,3542,2346,2465,2186,2541])]
private def n7_1 : LNR := [(99164,[2976,4869,4347,4329,4819,3377,4082,3316,3543,4192,4183,4447,3977,3243,2743,3055,3107,3754,3992,3859,4383,3117,4199,3437,4087,3731]),(93442,[4418,2208,2830,2146,3553,3930,2879,3143,4338,6853,4984,4719,2621,3115,4003,2197,3028,2450,1413,4744,3246,5282,5291,4612,3886,1553]),(94776,[5247,2507,2920,2421,2598,3913,2689,4643,1745,2571,3566,2783,5084,3222,2740,4254,2391,4043,4201,5362,4825,773,4722,5801,5040,4715]),(108893,[3100,2650,3554,5417,1651,5154,4028,2736,5111,2969,6492,5618,4946,5912,2967,3682,4163,5679,4030,2804,2922,5367,3472,4562,5449,4458]),(87112,[2697,4564,3934,3747,2999,2804,2812,5458,4409,2041,3202,3034,4866,4876,1698,5751,2277,907,1684,1479,2925,4184,4832,3843,3168,2921]),(83705,[4298,2386,4861,2322,2037,2212,4092,3602,2025,3576,3099,4093,4677,1948,2024,2700,5351,4761,4897,1952,2896,4223,3019,1572,2263,2819]),(99563,[3372,5318,2548,4084,4374,5918,3332,3649,2520,5322,3953,2072,5327,2245,4925,4383,4115,4323,3284,2022,3771,4260,3170,4624,1160,5492]),(103202,[3666,1525,3113,5559,6505,2786,3917,5141,4284,3392,1502,4561,4792,2984,5389,3099,5544,3650,2631,3745,2064,4070,4367,2911,5879,6126]),(98537,[4058,4879,5972,1841,3753,4886,2513,5247,3870,4121,3061,3763,1219,4537,4932,3310,1584,5012,4385,3623,2207,4668,3218,1758,4658,5462]),(90418,[3503,3492,3478,3032,4140,1679,1645,1224,4825,2042,3226,4801,2993,3593,5428,3363,3633,2535,4476,3986,5593,4086,2157,4276,1937,5275]),(99994,[1855,3880,4458,3621,2429,1806,5254,3762,3627,5630,4105,1823,2456,3877,5792,5658,4915,3908,4442,3542,4849,2750,2493,4622,5983,2457]),(86276,[2661,3720,3149,3340,3077,1723,1954,1805,5549,1814,2996,4603,3260,2920,5463,2464,3093,3239,3725,4783,5251,3583,1255,4304,1876,4669]),(97653,[3012,4727,3330,4324,4788,5590,2364,3996,2306,4588,5061,2060,5606,2335,5115,4871,4131,5603,1546,3651,3770,3659,2919,3905,521,3875])]
private def n7_2 : LNR := [(99728,[3568,3826,4329,3126,5351,3226,4282,3305,3970,3895,4359,3723,3949,3654,2302,3765,3547,3893,4406,3355,4063,4594,3950,3344,3753,4193]),(101748,[3045,6648,3120,4106,4718,4951,3062,3981,2650,5120,4823,2543,5598,3744,5002,3965,3705,4731,2496,3532,1581,4254,3387,5404,1222,4360]),(99189,[5590,2237,2646,2333,3281,3657,4217,3982,1590,2757,1985,3044,5239,4205,3191,3354,2722,4659,5101,4463,4770,2519,5214,6848,4739,4846]),(106810,[3127,3864,2530,4546,2017,5513,4067,2929,3937,2770,4925,5829,3600,6339,3862,3060,5248,5837,3774,1774,4876,5016,3658,4075,5397,4240]),(84430,[1632,3839,3885,4625,3063,3498,3270,5456,3312,1285,2416,2529,3811,4448,2681,4293,1480,1877,1640,1385,4909,4132,4773,3346,3564,3281]),(81397,[3900,3165,5569,3305,1773,2221,4796,3388,1728,2599,3591,4270,4005,1419,2660,1901,4598,5421,2839,3295,2534,2851,2553,2368,2387,2261]),(99820,[2268,3711,4398,4275,2756,1005,4065,2523,3067,5536,4749,1320,2451,5056,5274,6129,5226,4004,3880,3597,5251,2034,5090,3665,4658,3832]),(90987,[4391,5175,1222,4873,2806,4401,5228,2096,5313,2286,2925,1260,3595,2399,3329,3615,3398,3262,4657,5745,1505,4730,3628,1391,4373,3384]),(100617,[5311,5092,6498,2830,2882,5663,1566,4037,4934,4441,2591,3516,2593,3849,4391,4792,1774,5317,4246,3785,3050,2926,4302,1335,4239,4657]),(97363,[2637,1224,2681,5371,5558,2690,1763,6492,5272,4545,2544,4023,4691,3516,3753,3051,5400,4090,3011,4014,2496,2963,3100,2287,5466,4725]),(105613,[4092,3716,6301,5226,2211,1123,4282,3003,3879,5727,4163,1171,4816,5137,4821,5336,5118,2569,3592,4932,5216,4080,2973,4013,5470,2646]),(98622,[5014,3480,1784,1802,3297,3715,1825,5621,1230,2820,3944,3234,5053,4167,2589,4252,2412,4205,6102,6398,4286,3361,3680,5700,5150,3501])]
private def n7_3 : LNR := [(98430,[3872,4124,3883,3234,5284,3191,4960,3374,4103,4196,4046,4173,3797,3616,2513,3330,3197,4007,3380,3507,4161,3420,3129,4063,4222,3648]),(95523,[3781,2252,3673,3186,3342,4156,3513,3208,3263,5435,5283,4037,2109,1916,4424,1739,2873,2287,2435,3806,4199,5972,7111,4107,4310,3106]),(97051,[5127,1985,3816,4678,5063,5937,4935,4635,3891,3110,4396,3036,1903,5301,3886,3496,4529,1162,5315,3008,3461,2277,3139,4061,1355,3549]),(100107,[4910,2733,4610,4861,4857,5044,4527,5675,3129,3072,5987,3839,1831,5474,4021,3177,4198,1829,5170,3958,3481,2512,3314,3197,1574,3127]),(94707,[4166,1847,2959,2631,3746,4736,2062,2818,3558,6318,4339,4355,2415,2659,4075,2854,3773,2836,2026,4366,4954,5485,5818,4198,4107,1606]),(90413,[2728,5177,3122,4492,2675,2576,3431,6802,4480,2180,2719,3061,4602,4652,2715,3986,1944,1936,2324,1534,5132,4976,4123,2954,3317,2775]),(96778,[2619,6420,3747,4254,4539,5700,2898,3450,2210,4382,4638,2070,5610,2526,5571,2787,3662,4629,2226,3034,2693,3295,2710,5270,1929,3909]),(99368,[3888,3614,2276,2187,2745,3746,2828,5207,1824,2863,3190,3645,4632,4219,2800,3621,3068,4579,5829,6206,4173,2027,4924,6574,4421,4282]),(104515,[5133,4183,6821,1758,2826,5296,3914,4595,4772,4576,2542,4189,3583,4576,5126,3464,1405,4030,4686,4066,2648,5098,3151,1833,4599,5645]),(89781,[4285,3752,3177,3494,4355,1478,1261,1452,5958,1570,4036,4932,3214,2149,5257,4531,2532,2971,5194,2963,3882,3609,2999,4642,1993,4095]),(100032,[3755,4440,6050,1150,3047,6022,3773,4075,5193,4037,1152,4698,2567,4915,5391,4900,1607,5398,2702,4565,3514,2965,3800,2141,3769,4406])]
private def n7_4 : LNR := [(97955,[3772,3979,4390,3864,4829,3082,3897,3810,3980,3757,3820,3685,2847,3811,2398,3249,3732,4417,3427,3492,5113,4166,2984,4189,3402,3863]),(92012,[4482,2427,3015,2665,2375,4533,2964,3320,3921,6108,5134,4616,1409,1472,3641,3127,4051,2212,973,4902,3978,4753,4998,4277,4522,2137]),(102980,[5299,3012,4228,5354,4719,6014,4462,4496,3440,3354,4328,4554,2965,5875,4538,4054,4735,1453,5197,4589,4660,2177,3626,2707,1066,2078]),(101110,[4698,2669,3264,5289,4988,5450,5606,5859,4351,2864,5580,4055,3603,4053,4726,3032,3320,2071,5943,4210,4283,2114,2901,2689,1903,1589]),(103486,[2775,3400,2358,4683,686,5136,4661,3546,5240,2724,5459,6020,4092,5112,2756,3894,5236,4478,3483,2533,3517,4393,2555,4520,4706,5523]),(84166,[3321,2403,4508,1983,2334,1851,4371,3921,2047,4476,2556,4205,5251,3307,2757,1434,4665,4986,5293,2885,1927,4137,3395,2016,1390,2747]),(101675,[3503,6419,2937,3778,5079,5156,4157,3870,1507,5581,4601,2714,5296,2381,4351,4831,4121,4012,2393,2796,2467,4132,3754,4907,1145,5787]),(89083,[3022,4937,1413,4513,4041,4834,3045,1404,4148,2622,2170,444,1906,4137,2270,3263,4357,3656,5511,5432,2517,5187,4521,1978,3971,3784]),(105509,[5351,6067,6105,1598,2618,5250,3147,5293,5373,5021,2643,4522,2611,3280,4457,4406,2686,4894,4224,4303,3523,2685,3908,1596,4367,5581]),(87896,[3351,4275,3267,1607,4267,972,1951,226,5508,2005,5006,4880,3895,4003,5705,2963,3367,2061,3983,3573,3813,1830,3401,4549,2749,4689])]
private def n7_5 : LNR := [(99650,[2742,3725,3697,2982,5049,3470,4489,4111,4093,4520,3638,4598,3930,3624,2659,3546,3360,3654,4402,4012,4098,4485,3154,3987,3776,3849]),(96230,[5412,2363,2942,3373,2628,4012,3709,3733,4480,5576,4422,4463,2561,1711,4693,1852,3197,2532,1525,4224,4868,5753,5668,4386,3762,2385]),(102354,[5386,2470,4861,4934,5923,5295,4230,5087,3425,2407,5912,3429,2504,5431,4469,3587,4460,2596,5504,3682,2963,3146,2967,3878,2366,1442]),(96773,[5041,3046,1951,3032,3196,4248,3309,3760,0,2715,2706,4344,5070,3979,3512,4148,1855,4170,4734,5340,5471,2321,4431,5215,4897,4282]),(93705,[3127,4452,6108,4285,2969,3044,3861,4577,3489,1784,2379,2300,5061,6034,2402,3862,2890,1024,1604,2659,4793,5696,4528,3627,3910,3240]),(84818,[3039,3321,5077,2402,2579,2662,5173,3170,1148,2751,2528,4852,4073,2745,3289,2618,5457,5837,3954,2551,2574,3117,4275,2273,1891,1462]),(107395,[4593,3515,3677,6157,4962,2099,2796,6566,4652,4167,2494,4701,4140,2606,3758,4180,6403,4377,2516,5483,3568,2632,4863,1615,4585,6290]),(94559,[2468,6237,1854,4667,3359,5050,4183,2323,4257,2106,3442,670,2952,2851,2934,2615,4328,3302,5785,5963,1973,5452,4716,2606,4874,3592]),(99337,[3835,3783,2935,4006,3369,542,5260,3061,4061,6428,3555,1273,2710,4929,5189,6700,3885,4193,4756,3047,3783,3248,3938,3461,4855,2535])]
private def n7_6 : LNR := [(100330,[3220,3899,4383,3814,4996,3800,4828,3513,4505,4309,3937,4300,4258,3129,2645,3496,2903,3933,4023,3732,4408,3368,3376,3831,4228,3496]),(93136,[4206,2172,2884,1992,3547,4007,2947,4098,4836,5710,4609,3856,2122,1889,4734,1580,3494,2907,2497,3236,3194,4979,6092,5321,4366,1861]),(97662,[2122,4401,3250,4757,4387,4901,2595,3924,2680,4927,4965,1947,6348,2818,5631,3412,3553,5439,1986,3935,3735,3837,2172,4790,889,4261]),(107724,[3654,3383,2677,4764,2423,4794,4423,2720,4910,1520,5457,6115,3835,5386,3913,4402,4766,6677,3849,1861,3639,4830,4541,4755,4594,3836]),(85470,[1541,4488,2829,3161,2595,3325,3715,6323,4595,1840,2509,3125,3886,4202,2712,4885,2304,1702,2341,1592,4226,3999,4234,3397,3265,2679]),(106833,[2901,4718,5202,5757,2036,1935,4385,3211,3068,5612,3261,2842,3709,4153,5793,5997,4896,2994,5364,4336,4312,4309,3395,4829,5722,2096]),(102432,[3735,1928,2836,5503,5793,2589,3987,6043,3997,3202,2150,4652,4049,2326,4453,4403,5899,4049,2211,5157,1857,3667,3957,2798,5296,5895]),(100195,[4363,1989,2962,4284,6499,3562,3253,4734,3552,3494,1653,4035,4270,3612,4352,3859,6750,3287,1850,3385,3375,3462,3347,2233,6471,5562])]
private def n7_7 : LNR := [(99311,[3285,4801,4059,3557,5138,3111,4154,3627,3529,4626,4337,4428,3653,3898,2392,3270,3509,3530,3845,3577,3791,3243,4078,3601,4099,4173]),(88064,[4411,3012,5239,1186,2021,2443,6512,2850,2321,3350,3090,3756,5567,3201,3311,2220,6022,4560,3254,2911,3061,3513,3442,2113,2565,2133]),(98847,[4945,3448,3573,1999,2206,4100,3586,4726,1633,2134,4089,3332,4553,3230,2985,4237,2972,3817,4264,5661,4371,1363,4294,6934,5709,4686]),(104005,[4096,3684,2525,4967,1270,4382,4089,2984,4968,2886,5423,5028,3083,6201,2924,3167,5063,5782,3044,1718,3804,4416,3830,4714,4594,5363]),(91958,[3316,3617,3295,2731,4045,1576,2935,828,6057,2216,2916,5821,3672,3062,5393,3982,3138,2183,4590,4287,4562,3297,2951,5030,1520,4938]),(100564,[3381,3699,4032,5101,2472,1107,5119,3402,3096,6025,3279,2220,1889,3951,4891,7171,4064,4099,4741,3089,4516,3778,3579,4373,4582,2908]),(90292,[2684,4889,2729,4316,3788,5268,3677,1322,4418,2027,2658,702,1581,2636,1983,3220,4988,3510,4908,5611,3317,5039,4086,2194,4516,4225])]
private def n7_8 : LNR := [(100082,[3803,4276,3956,2931,4918,3820,3852,3907,4228,4473,3108,3814,3516,3915,2490,4248,4363,3861,3546,4025,4354,3851,2657,4641,4033,3496]),(101365,[5170,982,3798,4848,5097,6074,5031,4690,4183,3796,5229,2763,2590,4879,3533,5041,4039,2191,5520,3017,4290,2953,3970,3021,814,3846]),(93629,[5634,1890,3977,4816,5250,6057,5266,4051,3427,3023,4498,2545,1903,5076,4418,3140,3508,1704,4927,2583,3414,1195,2633,3851,2342,2501]),(86982,[1130,5213,4523,3750,3258,3102,3336,6199,3668,843,2584,4220,3149,4956,2686,5173,1570,2553,1455,3322,3353,4636,4822,2999,2845,1637]),(83369,[4275,2648,4443,2185,2644,2781,2761,3351,1577,4197,1987,4433,4913,2556,2648,2235,5962,4629,5823,1102,3121,4213,3272,1667,2451,1495]),(102301,[4267,4664,7358,1701,2730,5520,2506,4613,4336,4503,4103,4621,2647,3255,4672,4189,1381,4025,4576,4350,2115,4541,3053,1594,5393,5588])]
private def n7_9 : LNR := [(100704,[4138,5040,3882,3797,4378,3364,5122,4092,3989,3972,3442,4753,3464,2955,3264,3520,3881,3731,3692,3552,4935,3313,3369,3511,3722,3826]),(93480,[5326,2693,2448,3720,2597,4629,2355,3052,4143,6383,3702,5286,2384,2011,4796,2419,2779,2066,1900,4051,4135,5037,5172,4956,3994,1446]),(93617,[5136,3140,1222,1951,3772,3582,2853,4630,118,2373,3763,3982,4836,4037,2522,4880,2471,4754,4806,6406,4837,2490,2870,4449,4574,3163]),(106356,[3519,3508,2210,4665,2263,6171,3492,1896,4070,3374,4839,5958,4398,6440,3875,3529,5905,5174,2540,2344,4978,4420,3655,2814,6003,4316]),(99781,[3202,2039,3559,5764,5501,2618,2326,6258,5107,3578,2260,4360,4091,2923,3547,3514,6273,3552,2138,5113,1489,2496,4056,3260,4936,5821])]
private def n7_10 : LNR := [(99719,[3437,4381,4521,4231,4706,3458,3974,3083,4333,4349,3785,4453,4743,3753,2431,3272,3240,3488,4058,3475,4033,3224,3603,4080,4329,3279]),(103132,[3488,5897,3402,3727,4638,5249,4369,3906,2804,5258,4374,2373,6114,2925,5470,3904,3778,4502,1974,4215,2785,4719,2063,5426,1177,4595]),(97129,[4050,1476,2545,2418,2958,3860,3853,4005,1387,2152,3405,3720,6079,4444,3004,4551,1470,4426,4386,5925,4060,3000,4590,6010,4741,4614]),(104772,[2745,3611,5047,5091,2323,1426,4873,3760,3478,5580,3411,1864,2516,4072,5662,6068,4625,4230,5124,3867,5538,3905,3088,4659,5384,2825])]
private def n7_11 : LNR := [(96537,[3823,4204,4621,4076,4987,4003,3620,2655,3501,3300,4346,3898,4007,2750,3146,3899,3289,3845,3546,2970,3495,3010,3712,3554,4814,3466]),(91493,[4880,2423,3075,2411,3220,4353,2930,3632,4163,5777,4257,4208,1359,1320,3624,2626,4172,2495,1479,4222,3740,4704,5362,5447,3898,1716]),(87576,[3511,4861,2698,4684,2077,2750,4435,6512,4687,1692,3925,2508,5138,3533,3190,3372,948,1944,1656,1563,4873,3951,4249,2559,3388,2872])]
private def n7_12 : LNR := [(93984,[3825,4363,4095,4560,4394,3401,3642,3119,2819,4198,4356,3727,3408,3423,2755,2787,3091,3913,3359,3291,3407,2562,3130,3976,4164,4219]),(107171,[5406,4052,2704,4926,2064,4415,4019,2962,5097,2018,6416,5985,3817,6458,2765,4510,5092,5601,3015,2523,2661,5106,3496,4413,4384,3266])]
private def n7_13 : LNR := [(97379,[3322,3944,3741,4979,4331,3751,3937,2797,3178,4319,2853,4924,4416,3884,3112,3966,2650,3235,4111,3832,3573,4093,3438,3769,3579,3645])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 3072 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 9437184 3721 359991866 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 9437184 3721 359991866 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 9437184 3721 359991866 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [1159099,1161071,1175277,1177325,1163001,1173367,1162109,1161198]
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
  if 1407 <= ssq && ssq <= 1414 then
    let scb := gridSumCube G
    if 0 <= scb && scb <= 11138 then
      if gridClassifyH2 G == 4 && gridNoTwoEmpty G && gridFullDiff G then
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
private def lw_0 : List Nat := []
private def lw_1 : List Nat := [62624,2561,23072,63169]
private def lw_2 : List Nat := []
private def lw_3 : List Nat := [61345,41249,41090,42243,20964,81795,1538,43845,83397]
private def lw_4 : List Nat := []
private def lw_5 : List Nat := [2560,42657,83136,23073]
private def lw_6 : List Nat := [42656,43040,83137,82593]
private def lw_7 : List Nat := [89382,413222,30439]
private def lw_8 : List Nat := [434439]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [335239,168614,333990]
private def lw_11 : List Nat := [129639]
private def lw_12 : List Nat := [1281,21506,63973,1153,20962,63429,996,61827,62371]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [61408,166374,227335,137735,1216,41253]
private def lw_15 : List Nat := [1285,96198]
private def lw_16 : List Nat := []
private def lw_17 : List Nat := [3104,43041,82592,22689]
private def lw_18 : List Nat := [81185,61058,3365,21409,1763,22275,61444,81570]
private def lw_19 : List Nat := [23877]
private def lw_20 : List Nat := [63168,3105,22688,62625]
private def lw_21 : List Nat := [228839,232039,251686,254758]
private def lw_22 : List Nat := []
private def lw_23 : List Nat := [328039,132839]
private def lw_24 : List Nat := [330918,175526]
private def lw_25 : List Nat := [41152,416966,21312,245446,81189,61349]
private def lw_26 : List Nat := [326535,38535]
private def lw_27 : List Nat := []
private def lw_28 : List Nat := [81313,21121,81026,41476,21891,2307,61442,3909,23493]
private def lw_29 : List Nat := []
private def lw_30 : List Nat := [92454,410150,431239,33639]
private def lw_31 : List Nat := []
private def lw_32 : List Nat := [425735,439335,81248,21125,81376,21413]
private def lw_33 : List Nat := [337894,324678]
private def lw_34 : List Nat := [41377,61217,41859,82339,81028,41474,994,83941]
private def lw_35 : List Nat := [43461]
private def lw_36 : List Nat := [41280,407910,21184,61221,81317,258662]
private def lw_37 : List Nat := [336135,24935]
private def lw_38 : List Nat := [1344,41381,124135,236935,61120,179430]
private def lw_39 : List Nat := [87142,1157]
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 16384 18095 40 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 9744 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 16384 20452 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 20783 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 9903 32 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 16384 21818 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 16384 19042 40 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 3072 3721 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
private lemma purity_of_affImage_14_h2 (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1407 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1414)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11138)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4 →
      1407 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1414 →
      0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11138 →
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
  have hφ_lo : 1407 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1414 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11138 := by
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1407 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1414)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11138)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1407 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1414) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (0 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11138) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hclo, hchi⟩
  have hc3 : ((gridClassifyH2 (gridOfSet S) == 4) && gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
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
    (hssq_lo : 1407 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1414)
    (hscb_lo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11138)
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
    exact purity_of_stepGridLeaf φ hφ h14f hDf hN2f hclsf hssq_lo hssq_hi hscb_lo hscb_hi w1 w2 hst
  . omega
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hline5 hle3 hSsqLo hSsqHi hScbHi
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
  have hssq_lo : 1407 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1414 := by rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 0 <= gridSumCube (gridOfSet S0) := Nat.zero_le _
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11138 := by rw [gridSumCube_ofSet]; exact hScbHi
  rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
  have h1ne : (1 : ZMod 5) ≠ 0 := by decide
  have hdet1 : (1 * a) * ld - (1 * b) * lc ≠ 0 := by simpa using hdet0
  refine purity_of_affImage_14_h2 ψ hψ (1 * a) (1 * b) lc ld (-(1) * r0) 0 hdet1 h14 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1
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
  refine purity_of_affImage_14_h2 ψ1 hψ1 r1⁻¹ 0 0 1 0 0 hdet2 h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 ?_
  intro ψ2 hψ2 hS2_eq h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2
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
  refine purity_of_affImage_14_h2 ψ2 hψ2 1 0 0 t 0 (3 - t * y1) hdet3 h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 ?_
  intro ψ3 hψ3 hS3_eq h14_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3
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
  exact disp_H4 ψ3 hψ3 h14_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3 hmatch3
end Support14H2B4S3T1Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 :=
  Support14H2B4S3T1Proof.solution_aux
