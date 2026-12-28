import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
namespace Support14H2B3S2T1Proof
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
private def bP0 : List Nat := [0,1,4,5,6,7,10]
private def bH0 : L2M := [[[[(2,8),(7,59),(13,-8),(42,18),(71,29),(86,22),(95,-40),(106,91)],[(4,342),(46,-262),(58,17),(72,102),(85,-5),(92,37),(99,-25),(105,54),(119,-17),(127,50)],[(5,53),(15,56),(30,347),(79,68),(89,231),(93,83),(102,100)],[(25,-68),(61,379),(69,-24),(108,-13),(133,34)],[(27,331),(43,-155),(140,-10)],[(38,-63),(67,375)],[]],[[(5,25),(15,21),(30,325),(79,75),(89,196),(93,133),(102,63),(121,20),(125,51)],[(2,263),(7,75),(13,-67),(42,126),(71,-118),(86,-108),(95,114),(106,-12),(109,83)],[(11,-100),(32,392),(37,-129),(50,101),(68,107),(104,87),(136,28)],[(45,160),(53,433)],[(25,203),(61,347),(69,-180),(108,84)],[(27,441),(43,-77),(140,16)],[]],[[(4,281),(46,-290),(72,94),(85,-16),(92,16),(99,-37),(105,92)],[(34,-96),(49,452)],[(2,-4),(7,181),(13,198),(42,-218),(71,-29),(86,-33),(95,192)],[(27,521)],[(38,324),(67,366)],[(40,472)],[]],[[(6,152),(10,-32),(29,75),(48,185),(56,145),(83,305)],[(9,30),(16,-109),(19,218),(31,189),(54,-363),(84,26),(122,56)],[(1,224),(8,633)],[(2,91),(7,36),(13,163),(42,230),(71,352)],[(4,653)],[(34,99),(49,-122),(75,334)],[(25,-109),(61,404)]],[[(1,175),(8,140),(12,36),(24,-63),(41,-334),(70,6),(78,16),(90,-115),(100,106)],[(6,173),(10,162),(29,270),(48,137),(56,412)],[(3,446),(17,-8),(28,131),(65,152),(76,-85),(80,315)],[(5,190),(15,349),(30,282),(79,54),(89,283)],[(2,169),(7,-246),(13,162),(42,-42),(71,-92),(86,82),(95,-40),(106,-15),(109,31),(112,75)],[(4,436),(46,-5),(58,74),(72,347)],[(45,464)]],[[(3,204),(17,152),(28,28),(65,385)],[(1,706)],[(26,-38),(36,304),(39,-64),(66,-72),(81,314)],[(11,114),(32,5),(37,496)],[(5,333),(15,145),(30,513)],[(2,182),(7,47),(13,258),(42,33),(71,-36),(86,-98),(95,-93),(106,7),(109,-9),(112,-14),(141,-12)],[(40,181),(52,86),(87,298)]],[[(0,395),(77,130),(88,288)],[(44,120),(51,-31),(62,300),(96,102),(129,43)],[(14,85),(20,543)],[(6,259),(10,275),(29,-34),(48,456)],[(9,-105),(16,71),(19,-129),(31,509)],[(26,521)],[(2,135),(7,115),(13,225),(42,138),(71,-46),(86,301)]]],[[[(11,-104),(32,375),(37,-163),(50,101),(68,71),(104,94)],[(5,56),(15,22),(30,14),(79,-7),(89,88),(93,-75),(102,45),(121,-10),(125,14),(128,47)],[(34,111),(49,18),(75,168),(91,242)],[(40,-111),(52,277),(87,-21)],[(45,-42),(53,370),(64,27),(111,81)],[(25,350),(61,78),(69,-309),(108,27),(133,5)],[]],[[(2,235),(7,643)],[(4,302),(46,153),(58,73),(72,-42),(85,54),(92,235)],[(5,249),(15,87),(30,108),(79,-17),(89,148),(93,-226),(102,42),(125,11),(128,-27)],[(25,523)],[(27,97),(43,347),(140,15)],[(38,357),(67,-21),(74,280)],[]],[[(1,33),(8,329),(12,254),(24,242),(41,-19),(70,361)],[(6,180),(10,67),(29,-138),(48,-110),(56,188),(83,44),(98,-11),(101,-25),(113,22),(117,65)],[(3,321),(17,561)],[(5,176),(15,181),(30,-211),(79,-69),(89,150),(93,235)],[(2,297),(7,42),(13,226),(42,466)],[(4,410),(46,463)],[(45,39),(53,412),(64,102),(111,58),(142,6)]],[[(3,656)],[(1,156),(8,-57),(12,37),(24,282),(41,13),(70,236),(78,10),(90,147),(100,83),(103,6),(138,25)],[(26,55),(36,83),(39,-27),(66,-23),(81,-277),(130,4),(131,42)],[(11,-66),(32,193),(37,-76),(50,412),(68,64),(136,13)],[(5,27),(15,331),(30,132),(79,-38),(89,-166),(93,-196),(102,13),(121,56)],[(2,689)],[(40,-88),(52,434)]],[[(26,-54),(36,499)],[(3,206),(17,129),(28,-57),(65,-175),(76,78),(80,-58),(107,-3),(115,34),(123,-13)],[(9,-79),(16,104),(31,-236),(54,78),(84,304)],[(34,258),(49,36),(75,46),(91,18),(116,-26),(135,31)],[(11,69),(32,503)],[(5,334),(15,-89),(30,41),(79,-56),(89,-138),(93,91),(102,-46),(121,-21),(125,-12),(128,-4)],[(38,-74),(67,-56),(74,335)]],[[(14,73),(20,89),(22,535)],[(0,232),(77,98),(88,157),(97,-26),(114,-67),(120,20),(126,-8),(143,3)],[(18,207),(23,-39),(57,412)],[(1,241),(8,152),(12,61),(24,523)],[(6,245),(10,598)],[(9,27),(16,566)],[(5,178),(15,130),(30,-29),(79,321)]]],[[[(34,-95),(49,436),(91,-62),(116,34),(135,23)],[(11,-102),(32,-59),(37,93),(50,31),(68,369)],[(4,68),(46,39),(72,36),(85,49),(92,9),(99,110)],[(38,491)],[(40,257),(52,84),(87,-179)],[(45,-112),(53,21),(64,300),(111,17)],[]],[[(9,-7),(16,-70),(19,548)],[(26,-104),(36,27),(39,115),(66,381)],[(6,250),(10,-28),(29,111),(48,3),(56,-226),(83,-48),(98,-50),(101,-14),(113,-10),(117,-33)],[(4,204),(46,148),(58,-86),(72,-117),(85,-135),(92,-94),(99,-88),(105,3),(119,-21)],[(34,-149),(49,321),(75,161),(91,-134),(116,66)],[(11,143),(32,-152),(37,-259),(50,21),(68,295),(104,49),(136,15)],[(27,104),(43,466)]],[[(6,316),(10,173),(29,513)],[(9,603)],[(1,98),(8,163),(12,205),(24,60),(41,35),(70,36),(78,49),(90,269)],[(2,379),(7,57),(13,355),(42,-327),(71,261),(86,72),(95,40),(109,-67),(141,12)],[(4,156),(46,328),(58,16),(72,267),(85,69),(92,-43),(99,20),(105,-27),(119,58)],[(34,109),(49,420),(75,-14),(91,4),(116,62),(135,-17)],[(25,71),(61,-11),(69,365)]],[[(1,259),(8,-60),(12,590)],[(6,647)],[(3,-70),(17,205),(28,165),(65,-108),(76,8),(80,294),(107,-7),(115,26),(123,-30),(137,28)],[(5,649)],[(2,33),(7,239),(13,587)],[(4,82),(46,102),(58,338),(72,43),(85,-91),(92,-27),(99,-16),(119,-16),(127,-3)],[(45,7),(53,-120),(64,391)]],[[(44,158),(51,-136),(62,400)],[(21,-49),(47,183),(55,413)],[(0,315),(77,149),(88,-131),(97,-6),(114,72)],[(9,96),(16,103),(19,169),(31,243),(54,432)],[(26,35),(36,-30),(39,483)],[(3,264),(17,74),(28,520)],[(4,241),(46,45),(58,96),(72,-108),(85,304)]]],[[[(0,395),(77,-115),(88,-94),(97,70),(114,18),(120,57)],[(44,217),(51,65),(62,-150),(96,-96),(129,-7)],[(14,-153),(20,144),(22,-75),(33,434),(73,59),(110,35)],[(6,11),(10,17),(29,-16),(48,27),(56,7),(83,-62),(98,12),(101,101)],[(9,-133),(16,-69),(19,334),(31,9),(54,-180),(84,-26),(122,-35),(124,6)],[(26,-68),(36,3),(39,-164),(66,255),(81,-81),(130,11),(131,-29)],[(2,107),(7,50),(13,186),(42,281),(71,320),(86,33),(95,23),(106,11),(109,-42),(112,35),(141,-8)]],[[(14,76),(20,-45),(22,-25),(33,502)],[(0,731)],[(18,-151),(23,526)],[(1,-12),(8,278),(12,-67),(24,79),(41,174),(70,-90),(78,-170),(90,-154),(100,-53),(103,-12),(138,-8)],[(6,-41),(10,175),(29,346),(48,-22),(56,145),(83,-92),(98,115)],[(9,-148),(16,-7),(19,377),(31,-33),(54,-256),(84,-15),(122,-22),(124,51)],[(5,252),(15,574)]],[[(18,211),(23,-35),(57,-250),(118,58)],[(14,-164),(20,61),(22,-98),(33,318),(73,346)],[(21,537)],[(3,282),(17,147),(28,174),(65,219),(76,-194),(80,-116),(107,-5),(115,-8),(123,52)],[(1,199),(8,279),(12,258),(24,4),(41,471)],[(6,256),(10,194),(29,-24),(48,38),(56,49),(83,-93),(98,45),(113,60)],[(11,597)]],[[(35,322),(134,33)],[(60,407)],[(59,408)],[(0,303),(77,-150),(88,-127),(97,126)],[(44,465)],[(21,91),(47,463)],[(6,82),(10,192),(29,-39),(48,59),(56,-173),(83,187),(98,-57),(101,-24),(113,-31),(117,-27)]]],[[[(18,-61),(23,326),(57,-27),(118,31),(132,37)],[(14,279),(20,-124),(22,-110),(33,152),(73,-37),(110,83)],[(21,-128),(47,-186),(55,64),(94,224)],[(3,375),(17,-188),(28,36),(65,-35),(76,-18),(80,110),(115,70)],[(8,21),(12,33),(41,16),(70,27),(78,32),(90,37),(103,97)],[(6,25),(10,217),(29,346),(56,167),(83,-109),(98,80),(101,13),(113,74)],[(11,122),(32,-172),(37,-77),(50,446)]],[[(21,236),(47,-297),(55,140),(94,140),(139,17)],[(18,129),(23,457),(57,-80),(118,-16),(132,13)],[(44,-22),(51,440)],[(26,-100),(36,348),(39,29),(66,-122),(81,175),(130,43)],[(3,300),(17,-202),(28,-8),(65,-85),(76,27),(80,145),(107,89)],[(1,243),(8,-118),(12,150),(24,-61),(41,199),(70,-86),(78,-63),(90,-94),(100,-15),(103,-37),(138,-5)],[(34,502)]],[[(59,336)],[(35,245),(134,-15)],[(82,242)],[(14,583)],[(0,289),(77,70),(88,-21),(97,-50),(114,25),(120,3),(126,50)],[(44,322),(51,134),(62,212),(96,184)],[(1,105),(8,67),(12,192),(24,126),(41,30),(70,-84),(78,324)]]],[[[(44,-146),(51,344),(62,36),(96,-124),(129,14)],[(21,397),(47,-196),(55,137),(94,-51),(139,6)],[(0,313),(77,325)],[(9,-320),(16,-125),(19,31),(31,-34),(54,119),(84,170),(122,-11),(124,30)],[(26,-200),(36,341),(39,42),(66,-60),(81,222),(130,26),(131,-25)],[(3,21),(17,-6),(28,59),(65,24),(76,-71),(80,-54),(107,-31),(137,-9)],[(4,227),(46,97),(58,409)]],[[(82,312)],[(59,357)],[(63,331)],[(18,548)],[(14,70),(20,240),(22,159),(33,-201),(73,301),(110,-74)],[(0,276),(77,290),(88,-10),(97,25),(114,-18),(126,-21)],[(3,192),(17,-5),(28,92),(65,44),(76,330)]]],[[[],[],[],[(35,501)],[(60,361)],[(63,397)],[(0,91),(77,33),(88,73),(97,-81),(114,20),(120,4),(126,14)]]]]
private def bG0 : L2M := [[[[(24,1459)],[(43,812)],[(44,801)],[(7,2064),(42,352),(79,56),(82,404)],[(5,4411),(25,1428)],[(8,1409),(26,530),(40,839)],[(4,632),(18,4870)]],[[(58,693)],[(24,-253),(61,677)],[(5,6939)],[(8,5545),(26,1391)],[(23,3567)],[(0,8223)]],[[(59,691)],[(21,4022)],[(7,6541)],[(5,6804),(25,893),(72,452),(83,360)],[(2,7394)]],[[(4,173),(18,252),(19,736),(35,-196),(70,632)],[(0,2521),(17,4485),(32,1020)],[(1,653),(13,-4160),(28,53),(30,1100)],[(9,4281),(29,-372),(46,-290),(65,650)]],[[(1,-1579),(13,5477),(28,1311)],[(6,713),(15,5159)],[(3,3588),(16,-1130),(37,-203),(50,-151),(56,703)]],[[(2,4093),(31,1045)],[(14,2722),(36,-657),(69,436),(81,419)]],[[(22,3965)]]],[[[(59,-50),(63,656)],[(43,-189),(60,691)],[(8,6472)],[(23,1884),(47,765)],[(21,3666),(34,966)],[(1,8216)]],[[(44,-33),(73,615)],[(7,5427),(42,819)],[(5,1975),(25,388),(72,629)],[(8,4305),(26,101),(40,253),(71,629)],[(4,7297)]],[[(0,-1239),(17,5094)],[(1,2237),(13,5477),(28,411),(30,-758),(49,746)],[(6,-690),(15,4988),(33,999)],[(3,7319)]],[[(6,-125),(15,1818),(33,452),(38,873)],[(2,2702),(31,224),(45,-24),(80,513)],[(14,5244)]],[[(4,1089),(18,633),(19,-1523),(35,930)],[(12,6184)]],[[(11,6242)]]],[[[(58,4),(75,605)],[(23,1162),(47,-76),(57,701)],[(21,2973),(34,410),(55,704)],[(7,4757),(42,452),(79,574)],[(6,6706)]],[[(2,1805),(31,-92),(45,782)],[(4,2573),(18,-808),(19,4190)],[(0,-733),(17,4224),(32,93),(39,854)],[(20,4144)]],[[(0,1316),(17,727),(32,-244),(39,334),(54,708)],[(1,-2602),(13,6064)],[(9,6434)]],[[(6,1790),(15,3218),(33,63),(38,263),(48,757)],[(3,2840),(16,5126)]],[[(10,6248)]]],[[[(9,840),(29,1138)],[(3,1827),(16,-703),(37,906)],[(14,-1630),(36,192),(69,633)],[(22,1922),(77,593)]],[[(14,16),(36,928)],[(12,5237),(27,748),(41,838)],[(11,4738),(64,651)]],[[(20,1432),(51,741)],[(52,723)]],[[(74,612)]]],[[[(12,735),(27,1341)],[(20,372),(51,189),(68,633)],[(52,-30),(78,577)]],[[(9,2104),(29,-257),(46,780)],[(53,709)]],[[(67,635)]]],[[[(3,-139),(16,1397),(37,-123),(50,744)],[(10,1741),(62,660)]],[[(76,600)]]],[[[(66,636)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 27 200 16 16 bH0 bG0 0 7 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 27 200 16 16 bH0 bG0 7 7 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 27 200 16 16 bH0 bG0 14 7 = true := by decide
private theorem ok2_0_3 : h2cSlice bP0 27 200 16 16 bH0 bG0 21 7 = true := by decide
private def bP1 : List Nat := [1,2,5,6,7,10]
private def bH1 : L2M := [[[[(0,62),(55,59),(58,27),(74,21),(81,10)],[(21,239),(43,-282),(56,108),(70,44)],[(22,239),(44,-282),(57,108),(71,44)],[(35,295)],[],[]],[[(4,149),(13,-92),(29,235),(45,144),(52,-16),(60,-14),(65,61)],[(0,206),(7,-153),(12,210),(55,-57),(58,-47),(74,40)],[(34,384)],[(22,432)],[(35,382)],[]],[[(5,149),(14,-92),(30,235),(46,144),(51,-16),(59,-14),(64,61)],[(33,384)],[(0,206),(7,132),(12,-224),(55,-73),(58,-14),(74,40)],[(21,432)],[],[(35,382)]],[[(1,110),(6,165),(8,40),(10,-100),(11,-78),(47,121),(50,204)],[(5,555)],[(4,555)],[(0,-72),(7,307),(12,202),(55,-15),(58,-7),(74,-9)],[(21,208),(43,-302),(56,165)],[(22,208),(44,-302),(57,165)]],[[(3,270),(16,121),(41,351)],[(1,577)],[(19,118),(23,421)],[(4,334),(13,147),(29,396)],[(0,284),(7,82),(12,-3),(55,115),(58,138)],[(34,-15),(36,371)]],[[(2,270),(17,121),(40,351)],[(18,118),(24,421)],[(1,253),(6,90),(8,510)],[(5,334),(14,147),(30,396)],[(33,-15),(37,371)],[(0,284),(7,30),(12,77),(55,179)]]],[[[(19,320),(23,-240),(68,3)],[(4,35),(13,33),(29,16),(45,-28),(52,50),(60,-44),(65,9),(67,55)],[(32,167),(77,19)],[(34,312),(36,-105),(72,42)],[(22,316),(44,235),(57,-135),(71,4)],[]],[[(1,151),(6,543)],[(5,162),(14,105),(30,-13),(46,-52),(51,203)],[(4,162),(13,105),(29,-13),(45,-52),(52,203)],[(0,597)],[(21,181),(43,346)],[(22,181),(44,346)]],[[(3,574)],[(1,265),(6,64),(8,-55),(10,-137),(11,163),(47,-146),(50,-111),(63,68)],[(19,240),(23,-250),(68,51)],[(4,268),(13,30),(29,-178),(45,-128),(52,-78),(60,44),(65,27),(67,-8)],[(0,238),(7,210),(12,487)],[(34,312),(36,-105),(72,42)]],[[(38,370)],[(3,133),(16,154),(41,-196),(49,-129),(53,-63),(61,-22)],[(25,193),(79,14)],[(19,461)],[(4,21),(13,230),(29,178),(45,-25),(52,-92),(60,85)],[(32,389)]],[[(9,131),(15,465)],[(2,195),(17,90),(40,-120),(48,248)],[(3,325),(16,465)],[(1,98),(6,152),(8,52),(10,124),(11,489)],[(5,227),(14,471)],[(4,230),(13,57),(29,-83),(45,316)]]],[[[(18,320),(24,-240),(69,3)],[(31,167),(78,19)],[(5,35),(14,33),(30,16),(46,-28),(51,50),(59,-44),(64,9),(66,55)],[(33,312),(37,-105),(73,42)],[],[(21,316),(43,235),(56,-135),(70,4)]],[[(2,574)],[(18,240),(24,-250),(69,51)],[(1,78),(6,116),(8,240),(10,124),(11,-173),(47,-146),(50,-111),(63,68)],[(5,268),(14,30),(30,-178),(46,-128),(51,-78),(59,44),(64,27),(66,-8)],[(33,312),(37,-105),(73,42)],[(0,238),(7,530)]],[[(9,-200),(15,43),(20,438)],[(2,325),(17,465)],[(3,195),(16,90),(41,-120),(49,248)],[(1,113),(6,148),(8,29),(10,504)],[(5,230),(14,57),(30,-83),(46,316)],[(4,227),(13,471)]],[[(39,370)],[(26,193),(80,14)],[(2,133),(17,154),(40,-196),(48,-129),(54,-63),(62,-22)],[(18,461)],[(31,389)],[(5,21),(14,230),(30,178),(46,-25),(51,-92),(59,85)]]],[[[(9,311),(15,-161),(20,80),(42,-155)],[(2,340),(17,-160),(40,17),(48,135),(54,20),(62,42)],[(3,340),(16,-160),(41,17),(49,135),(53,20),(61,42)],[(1,-32),(6,-3),(8,-20),(10,44),(11,34),(47,-24),(50,22),(63,-13)],[(5,320),(14,48),(30,-191),(46,-71),(51,-68),(59,35),(64,28),(66,2)],[(4,320),(13,48),(29,-191),(45,-71),(52,-68),(60,35),(65,28),(67,2)]],[[(27,323),(76,10)],[(9,275),(15,-295),(20,306)],[(38,351)],[(3,294),(16,-183),(41,40),(49,93),(53,10),(61,28)],[(1,197),(6,46),(8,-111),(10,156),(47,267)],[(19,185),(23,296),(68,-34)]],[[(28,323),(75,10)],[(39,351)],[(9,506)],[(2,294),(17,-183),(40,40),(48,93),(54,10),(62,28)],[(18,185),(24,296),(69,-34)],[(1,-4),(6,103),(8,207),(10,37),(11,152),(47,267)]]],[[[],[(27,403)],[],[(38,351)],[(3,35),(16,28),(49,-35),(53,52),(61,71)],[(25,410)]],[[],[(28,349),(75,23)],[(27,349),(76,23)],[(9,24),(15,199),(20,210),(42,351)],[(2,191),(17,42),(40,46),(48,84),(54,190)],[(3,191),(16,42),(41,46),(49,84),(53,190)]]],[[[],[],[(28,403)],[(39,351)],[(26,410)],[(2,35),(17,28),(48,-35),(54,52),(62,71)]]]]
private def bG1 : L2M := [[[[(22,1939)],[(23,1919)],[(21,1947)],[(0,9309),(15,3058)],[(8,3138),(17,2480)],[(9,3142),(16,1261),(20,2104)]],[[(46,1034)],[(0,15428)],[(8,8062),(17,1140),(19,2142)],[(11,11002)],[(12,10636),(24,1841)]],[[(48,953)],[(9,8062),(16,2528)],[(12,10799)],[(10,11048)]],[[(12,2850),(24,394),(34,1207)],[(1,3372),(13,-3605),(25,1637)],[(2,3346),(14,-3588),(26,1565)]],[[(7,11856)],[(5,-6002),(18,-977),(47,1016)]],[[(6,11862)]]],[[[(38,1184)],[(8,11623)],[(11,3),(37,1187)],[(42,1153)],[(1,9618),(13,8510)]],[[(9,11623)],[(12,5815),(24,553),(34,516),(49,935)],[(1,13001)],[(2,13001)]],[[(1,1826),(13,1728),(25,562),(52,637)],[(7,5778),(53,522)],[(5,11949),(18,2255)]],[[(32,1266)],[(3,12826)]],[[(4,10972),(27,186),(51,897)]]],[[[(39,1184)],[(10,51),(31,1285)],[(2,9618),(14,8510)],[(43,1153)]],[[(2,1845),(14,1721),(26,786),(55,291)],[(5,12213)],[(6,5749),(29,1341)]],[[(3,10972),(28,810),(54,428)],[(4,12826)]],[[(33,1266)]]],[[[(5,2383),(18,319),(47,-149),(50,930)],[(3,2093),(28,1408)],[(4,2128),(27,1475)]],[[(30,1316)],[(40,1182)]],[[(41,1165)]]],[[[(44,1147)],[(35,1190)]],[[(36,1190)]]],[[[(45,1147)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 7 40 32 32 bH1 bG1 0 7 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 7 40 32 32 bH1 bG1 7 7 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 7 40 32 32 bH1 bG1 14 7 = true := by decide
private def bP2 : List Nat := [2,3,5,6,10]
private def bH2 : L2M := [[[[(2,22),(26,10),(27,-6),(33,-3),(36,46)],[(7,210)],[(8,210)],[(16,-15),(21,171)],[]],[[(1,121),(29,-40),(35,-64)],[(2,104),(26,-15),(27,57),(33,98)],[(20,164)],[(8,153),(18,93)],[]],[[(0,121),(28,-40),(34,-64)],[(19,164)],[(2,104),(26,-15),(27,57),(33,-97),(36,-15)],[(7,153),(17,93)],[]],[[(3,92),(6,24),(25,159)],[(0,289)],[(1,289)],[(2,92),(26,143),(27,-25),(36,-9)],[(16,-15),(21,171)]],[[(11,120),(32,101)],[(5,39),(10,-27),(13,202)],[(4,39),(9,-27),(12,202)],[(3,109),(6,210)],[(2,77),(26,64),(27,134)]]],[[[(15,195)],[(1,16)],[],[(20,182)],[]],[[(3,259)],[(0,85),(28,113)],[(1,85),(29,113)],[(2,262)],[(16,192)]],[[(4,9),(9,210)],[(3,95),(6,24),(25,-74),(30,-4),(31,-105)],[(15,149)],[(1,125),(29,-11),(35,67)],[(8,-50),(18,183)]],[[(23,170)],[(11,123),(32,28),(37,-7),(40,28)],[],[(4,217)],[(1,104),(29,25),(35,-20),(39,32)]]],[[[(14,195)],[],[(0,16)],[(19,182)],[]],[[(5,9),(10,210)],[(14,149)],[(3,95),(6,24),(25,-74),(30,-4),(31,105)],[(0,125),(28,-11),(34,67)],[(7,-50),(17,183)]],[[(22,170)],[],[(11,123),(32,28),(37,-7),(40,28)],[(5,217)],[(0,104),(28,25),(34,-20),(38,32)]]],[[[(11,207)],[(5,-69),(10,165),(13,67),(42,26)],[(4,-69),(9,165),(12,67),(41,26)],[(3,-7),(6,20),(25,-11),(30,-22)],[(2,111),(26,158)]],[[(24,159)],[(22,156),(43,12)],[(23,156),(44,12)],[(11,177),(32,-18),(37,-7)],[(3,51),(6,85),(25,-102),(30,111)]]],[[[],[],[],[(24,159)],[(11,36),(32,-8),(37,37)]]]]
private def bG2 : L2M := [[[[(30,131)],[(21,449)],[(20,464)],[(5,2),(28,166)],[(9,240),(10,1640)]],[[(18,555)],[(5,1774)],[(6,874),(26,295)],[(11,1609)]],[[(19,553)],[(7,874),(27,264)],[(12,1609)]],[[(9,47),(10,326),(31,130)],[(0,89),(8,1719)]],[[(13,1509)]]],[[[(22,420)],[(6,1751)],[(14,686)],[(1,1798)]],[[(7,1751)],[(9,1678)],[(0,2342)]],[[(11,564),(16,660)],[(24,335)]],[[(3,1786)]]],[[[(23,420)],[(15,686)],[(2,1798)]],[[(12,564),(17,660)],[(25,335)]],[[(4,1786)]]],[[[(0,24),(8,335),(33,112)],[(13,302),(34,95)]],[[(32,127)]]],[[[(29,135)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 7 40 16 8 bH2 bG2 0 7 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 7 40 16 8 bH2 bG2 7 7 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 7 40 16 8 bH2 bG2 14 7 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,5,7,8,9,10,11,13,15,16]
private def cSh0 : LNN := [[11,0,1,1,0,2,4,5,6,7,8,10,7,11],[0,11,0,1,1,6,3,4,5,11,7,9,8,7],[1,0,11,0,1,5,2,3,4,10,11,8,9,8],[1,1,0,11,0,4,6,2,3,9,10,7,10,9],[0,1,1,0,11,3,5,6,2,8,9,11,11,10],[2,6,5,4,3,11,1,1,0,2,3,5,7,8],[4,3,2,6,5,1,11,0,1,5,6,3,10,11],[5,4,3,2,6,1,0,11,0,4,5,2,9,10],[6,5,4,3,2,0,1,0,11,3,4,6,8,9],[7,11,10,9,8,2,5,4,3,11,0,1,2,3],[8,7,11,10,9,3,6,5,4,0,11,1,6,2],[10,9,8,7,11,5,3,2,6,1,1,11,4,5],[7,8,9,10,11,7,10,9,8,2,6,4,11,0],[11,7,8,9,10,8,11,10,9,3,2,5,0,11]]
private def cU0 : LU1 := [[(5,9,12,20000),(5,9,12,20000),(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(8,10,12,20000),(8,10,12,20000),(5,9,12,20000),(3,11,12,20000),(1,9,13,20000),(1,9,13,20000),(3,11,12,20000),(5,9,12,20000),(8,10,12,20000),(8,10,12,20000),(6,11,12,20000),(7,11,13,20000),(3,11,12,20000),(3,11,12,20000),(7,11,13,20000),(6,11,12,20000),(1,9,13,20000),(1,9,13,20000)],[(6,9,13,20000),(6,9,13,20000),(7,11,12,20000),(7,11,12,20000),(8,11,13,20000),(8,11,13,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(3,11,13,20000),(3,11,13,20000),(5,10,12,20000),(7,11,12,20000),(8,11,13,20000),(3,11,13,20000),(3,11,13,20000),(8,11,13,20000),(7,11,12,20000),(6,9,13,20000),(6,9,13,20000)],[(6,10,13,20000),(6,10,13,20000),(7,9,13,20000),(7,9,13,20000),(8,11,12,20000),(8,11,12,20000),(5,11,13,20000),(5,11,13,20000),(8,11,12,20000),(5,11,13,20000),(4,9,13,20000),(4,9,13,20000),(5,11,13,20000),(8,11,12,20000),(4,10,12,20000),(4,10,12,20000),(7,9,13,20000),(4,9,13,20000),(4,9,13,20000),(7,9,13,20000),(6,10,13,20000),(4,10,12,20000),(4,10,12,20000),(6,10,13,20000)],[(8,9,13,20000),(8,9,13,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000),(8,9,13,20000),(8,9,13,20000),(6,10,12,20000),(6,10,12,20000)],[(7,8,11,20000),(7,8,11,20000),(5,9,13,20000),(5,9,13,20000),(6,11,13,20000),(6,11,13,20000),(7,8,11,20000),(7,10,12,20000),(7,10,12,20000),(7,8,11,20000),(5,9,13,20000),(5,9,13,20000),(7,10,12,20000),(7,10,12,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(67422,[3076,2845,3164,2326,2519,2535,2163,2088,2576,2456,3184,2869,2559,2542,2500,3077,2271,2691,2832,2720,1800,2811,1919,2606,2423,2870]),(72675,[2520,2295,2139,3001,2506,3004,2866,3379,3333,1678,2927,3253,3044,3747,3074,4241,4433,2978,1424,3273,2387,3096,2639,3079,1161,1198]),(72600,[3427,3428,1422,1716,4024,2361,1085,3230,2964,3785,2387,3690,2573,1617,3380,2090,3446,3301,3311,3887,3346,2458,2818,1502,2649,2703]),(75381,[3214,3365,1781,1695,3841,2869,1294,3330,3499,3752,2566,3688,2605,1658,3464,2488,3315,4235,2672,3696,3425,2770,2651,1523,2776,3209]),(71517,[2717,2410,2105,2629,2649,3012,3024,3321,2435,1947,2505,3642,2993,3677,3060,4204,4190,2335,1753,3643,2666,3051,2346,3155,1523,525]),(67462,[2335,1479,2507,2054,3506,2149,2922,1756,2572,2718,1468,2784,3848,2183,3858,2604,2587,1181,2039,1606,2884,4249,3483,2594,2164,3932]),(71887,[2922,1704,1919,2230,3826,3131,2989,2745,3062,2872,1604,2209,4702,3576,1579,2716,1670,3784,3520,3272,1165,1888,3377,3214,4002,2209]),(65223,[1785,4068,2067,2404,1176,2677,2678,1858,2892,1677,2045,1318,2964,2476,3200,842,2049,3046,2508,3800,3556,3212,2530,3792,2375,2228]),(79232,[4243,3088,4188,2108,3499,2873,3423,3089,4058,2810,4251,1747,2392,4013,3851,1612,2824,2225,2358,2661,2617,3448,3125,2686,4137,1906]),(74410,[2906,3422,3897,3662,2862,1825,4262,2743,3637,2416,1124,3015,1302,2337,3632,3447,2276,3506,4853,2303,2765,2267,3313,2488,1721,2429]),(71633,[3720,2076,1537,3245,2956,3195,3589,3028,2853,2875,3737,820,1953,748,1995,4384,2385,1919,3135,3046,3770,2570,2660,3357,3045,3035]),(82072,[2968,4501,3105,2996,1729,3025,3796,3630,1937,3630,3786,3528,4770,3805,1626,2840,2902,2356,3421,3110,3399,3476,3064,2160,2026,4486]),(72749,[2228,3104,4356,2865,2265,1834,2605,2872,3187,2963,1240,2004,1117,3391,2792,4194,2456,3670,4270,2349,3139,2880,4361,2214,2025,2368]),(68222,[964,3712,897,3717,2685,3706,2583,2670,3033,3412,3291,3104,1724,3568,2907,2934,1999,2056,2573,1067,2124,2623,2524,2048,3655,2646])]
private def n0_1 : LNR := [(67742,[3267,2938,3154,2567,2387,2780,2482,1966,2543,2964,3072,2864,2713,2224,2562,2809,2567,2724,2867,2464,1708,2668,2020,2708,2314,2410]),(72839,[2510,2313,1938,2989,2747,2700,2782,3038,2875,1486,2844,3539,2883,3644,2967,4709,3943,3406,1213,3420,2225,3942,2688,2754,1862,1422]),(74487,[3652,3200,1515,2190,3502,2464,940,3334,3391,3737,2526,3643,2599,1772,3718,2127,3648,3990,3232,3349,3496,2426,2686,1803,2637,2910]),(74740,[3472,3326,1401,1669,3767,2432,1188,3159,3203,3741,2632,4024,2531,1538,3400,2496,3380,3982,2846,3690,3133,2974,3048,1496,3062,3150]),(77462,[3755,2928,4039,2475,3657,2755,3015,3526,4307,2676,4313,1410,2760,3746,3828,1629,2320,2259,2172,2606,2345,3619,3082,2386,3745,2109]),(70680,[1794,1286,2976,3005,2358,2426,2621,2607,902,3079,3433,1847,1837,3392,4315,2035,3734,3424,2813,3831,1706,1936,2936,3163,3089,4135]),(74529,[2974,1902,2564,1815,3303,3615,3011,3184,3186,2855,1502,2189,4724,3475,2397,3363,1411,3933,3316,2868,1725,1852,2976,3935,3784,2670]),(65566,[1748,4022,1740,2268,1360,2148,2886,1865,2865,1797,1998,1621,3064,2276,2887,882,2243,2602,2882,4180,3363,3508,2592,4100,2596,2073]),(70509,[1133,4339,1214,3157,2741,4314,2556,3107,2945,3009,2815,3171,1633,3825,2910,2962,2426,1446,3470,1410,2125,2421,1997,2529,3943,2911]),(72139,[1691,3060,4465,3606,2990,1527,3506,3329,3554,2709,1464,2348,1353,2547,2896,3815,1940,2867,4683,3421,2662,2536,3198,1744,1776,2452]),(68653,[2070,2767,3874,3153,4360,1790,2202,4530,1514,2790,3027,3142,2320,2135,973,1935,2419,3009,1373,1874,3365,2592,2007,4401,2553,2478]),(68473,[3508,2266,1356,3068,2664,2987,4127,2392,2700,3511,3877,1602,2416,2130,2624,3795,1707,1768,2205,2704,4524,789,2621,2431,2224,2477]),(74086,[2226,3622,4450,3871,2283,1697,3836,2747,3784,2637,1093,2760,1581,2160,3084,3848,2459,3580,3252,3003,2716,2385,3466,1843,2746,2957])]
private def n0_2 : LNR := [(67300,[3271,3144,3195,2476,2159,2550,2140,2519,2300,2763,3054,2412,2682,2578,2842,3050,2607,2659,2796,2294,2058,2351,1924,2604,2377,2495]),(72393,[2530,2646,1822,2880,3004,2436,3493,3343,2052,1949,2430,3576,3127,3547,3159,4620,3685,2474,1566,3870,2464,3702,2297,2811,2006,904]),(75957,[3165,3193,1700,1904,3381,2264,641,4072,3534,3423,2891,3551,2746,2040,3945,2618,3381,3630,3061,3529,3890,2271,2541,2035,3378,3173]),(66179,[2328,4045,2000,2932,1577,2744,2766,1162,2287,1947,1828,1583,2858,2442,3050,785,2283,3071,2584,3867,3758,3377,2920,3791,2598,1596]),(65468,[2380,1403,2657,2565,3407,2431,2591,1882,2421,3346,1022,2109,4248,2156,3994,2320,3123,1005,2293,1066,3021,3485,3124,2255,2037,3127]),(71687,[1761,1129,2972,3214,2552,2676,2889,2382,1636,3256,3727,2488,1932,3779,4158,1700,3617,2906,2741,4079,1932,1432,3159,3519,2293,3758]),(73242,[2961,1934,2338,1928,3601,3849,2807,2721,3405,2925,1815,1912,4696,3517,2069,3173,1449,4439,3050,2665,1253,1649,3287,3422,3611,2766]),(82518,[3083,3584,3302,3441,1788,3721,3535,2792,2326,4349,3686,3528,4315,3590,1447,2539,3321,3242,3756,2787,3885,3719,2656,2859,1390,3877]),(70633,[1548,3954,1278,3231,2540,4459,3018,3186,3600,2965,2305,3583,1301,3422,2855,2466,2973,1473,3079,1294,1352,2599,2278,2816,3683,3375]),(67338,[3580,1656,1454,2450,2772,2604,4023,3069,3437,2637,3819,854,1591,1480,1069,3929,2545,1399,2979,3343,3499,1983,2908,2555,2526,3177]),(69591,[1941,2258,4158,2466,3036,1854,3622,3500,2705,3588,2665,3818,2243,1133,1132,1828,3056,3707,1363,1852,3078,2933,1658,4045,3394,2558]),(67936,[4228,912,1514,3336,2412,3064,3512,3182,2885,1670,3147,1652,1914,2058,1907,3293,2018,1987,3220,3287,4123,2309,1822,2192,3032,3260])]
private def n0_3 : LNR := [(67338,[3253,2810,3150,2268,2298,2599,2461,2043,2669,2584,3020,2965,2457,2514,2430,2848,2734,2860,2790,2453,1648,2714,1966,2505,2643,2656]),(72222,[2527,2488,1942,2763,2670,2439,3089,3380,2268,1821,2585,3555,3074,3704,3161,4551,4001,2388,1730,3729,2639,3535,2342,3023,1983,835]),(74370,[2890,1813,2208,2393,3447,3276,3111,2628,3295,2960,1704,2355,4817,3562,2347,3198,1358,4259,3227,2898,1634,1985,3132,3567,3686,2620]),(78936,[4117,2720,4091,2567,3740,2551,3370,3182,3998,2848,4023,1936,2420,4270,3642,1573,2610,1978,2156,3043,2506,3637,3490,2308,4206,1954]),(65249,[2090,1513,2783,1873,3292,2769,2645,2057,2726,3018,1384,2433,4008,1699,3908,2314,2590,1157,2182,1335,2663,4014,3087,2537,1595,3577]),(72143,[1869,1618,3252,2903,2292,2635,2862,2577,1039,3476,3612,1749,2000,3521,4458,2090,3987,3137,2811,3755,2221,1382,2935,3464,2635,3863]),(69929,[2568,2538,3397,2976,3629,1658,2876,4505,1675,3183,3209,3436,2000,1885,1474,2027,2161,3174,1805,1478,3462,2786,2072,4772,2712,2471]),(80738,[2975,4005,3346,2965,1865,3771,3037,3429,2349,3454,3692,3093,4657,3608,1137,2546,3396,2745,3646,2821,3313,3663,2909,2406,1618,4292]),(72766,[1956,3710,4139,3791,3106,1724,4108,2773,3963,2590,1083,2901,1386,2305,2978,3552,2323,3435,3936,2667,2412,2063,3912,1798,1333,2822]),(80170,[4086,2875,3445,4155,1527,3947,2911,3587,2297,2553,3033,3360,4136,3683,2274,2042,3036,3033,3908,2541,3800,3569,2126,2234,1710,4302]),(70890,[2136,2885,3453,3161,4225,2191,2651,4251,1827,1893,3070,3691,2353,1264,1306,1867,2915,2840,2204,2043,2373,2611,3119,4548,3201,2812])]
private def n0_4 : LNR := [(66660,[3277,2648,3015,2285,2014,2337,2178,2499,2688,2347,3108,2949,2517,2705,2511,2831,2489,2535,2791,2430,1706,2528,2183,2515,2776,2798]),(73673,[2239,1905,3523,3253,2956,2746,2639,2022,892,2902,3463,1892,2327,3342,4397,2378,4175,3289,3094,3488,2558,1322,2809,3442,2959,3661]),(64818,[1865,4268,2288,2341,1063,2646,2391,1910,3102,1560,1875,1189,3099,2515,3229,943,2308,2963,2052,3619,3661,2896,2413,3554,2573,2495]),(79843,[4200,2801,4090,2989,3697,3135,3512,2845,4136,3368,4092,2136,2502,3849,3819,1738,2160,2533,1874,2899,2496,3860,3217,2628,3517,1750]),(67960,[2461,1604,2777,2070,3344,2607,3022,2266,2804,2828,1450,2533,4209,1704,4291,2675,2512,1312,2237,1195,2665,4005,2767,2605,2096,3921]),(68030,[3466,1745,2109,3067,2918,3127,3420,3006,3347,2399,3579,798,2130,1076,1781,3902,2658,1821,3124,3147,4267,1692,1856,2249,2502,2844]),(69110,[2438,2484,3119,2744,3972,1808,3550,3760,1835,3061,3361,3622,2104,1730,1119,1614,2516,3814,1562,1715,2839,2828,2308,4529,2137,2541]),(69987,[910,3623,1582,3211,3038,4303,2960,2395,2787,3866,2358,3385,1114,4003,2502,2839,2475,1887,3128,1755,2292,3394,1394,2099,4012,2675]),(72129,[1649,4445,1559,3521,3343,4650,2991,2169,2843,2740,2602,3234,1757,2397,2757,2584,3555,1757,3510,1469,1685,2891,2395,2897,4236,2493]),(79129,[2871,2596,3423,3289,1743,3494,2226,2879,2554,3158,3353,2999,3289,3857,970,2616,3494,2918,4173,3022,3470,4961,3427,2463,1751,4133])]
private def n0_5 : LNR := [(67545,[3218,2623,3176,2186,2033,2659,2602,2145,2291,2452,3144,3404,2378,2601,2457,2758,2192,2603,2820,2520,1943,2656,2754,2607,2763,2560]),(74528,[2645,2342,2123,2049,3402,3090,1131,2927,3116,4015,2923,4208,2206,1605,3436,2200,2562,3404,3903,4021,4107,2823,3110,1808,3043,2329]),(76478,[2864,2831,2018,1728,2723,2754,1144,3773,3346,3254,2860,4381,2598,1493,3822,2557,2755,3719,3333,3519,4006,2748,3399,1958,3692,3203]),(69048,[1462,1920,2977,2411,2623,3477,2709,3567,2431,1135,3120,2960,3520,3113,2635,3974,3908,2767,2393,3100,3097,3144,1863,1921,2142,679]),(66916,[2536,1159,2986,1882,3481,2346,1834,1196,2820,2953,1301,2248,2723,3161,2792,3116,3386,1560,2225,1212,3639,4341,3627,2762,1950,3680]),(71931,[1923,2402,2948,3331,2717,2548,2956,2515,757,3452,3692,2079,2397,3497,4585,2986,2954,3133,1511,3519,2532,911,3026,2577,2732,4251]),(64366,[3232,3366,1470,3404,1081,2062,2479,3013,2751,724,1433,2096,2786,3338,2949,342,2053,2743,2824,3774,3402,2872,1933,3110,2311,2818]),(72980,[1806,3745,4433,3420,2816,1650,3973,3371,3847,2434,1383,2554,1511,2389,3165,3849,2097,3106,4218,2734,2551,2125,3413,1924,1678,2788]),(68452,[3988,1743,1416,2748,2404,2909,4099,2905,3133,2782,3456,1232,1928,1083,1491,3707,2814,1545,2730,3439,3668,1904,2584,2609,2979,3156])]
private def n0_6 : LNR := [(68901,[3224,2737,3302,2383,1886,2618,2724,2217,2328,2721,2943,3498,2781,2593,2670,2878,2406,2201,2805,2484,2530,2007,2775,2938,2917,2335]),(69681,[1663,1840,2314,1996,2512,3277,3774,3130,2824,893,3495,3583,3131,3061,2629,3585,4004,3420,1980,2859,2864,3335,2504,1842,2030,1136]),(75543,[2991,2820,2103,2385,3373,3592,692,3507,3070,3256,2891,4078,2564,1236,4018,2488,2318,3551,3239,3417,4118,2393,3509,1964,3176,2794]),(64303,[1705,4297,2879,3169,1220,2251,2155,1748,2864,2508,1155,1706,2708,2493,2324,1900,1903,3026,964,4713,3489,3221,2261,2604,2860,2180]),(77872,[5484,2181,3606,3168,3305,2790,3685,3632,3832,1824,2942,2723,2130,4196,3610,1211,2620,2277,2364,2952,2866,3578,2268,2162,3609,2857]),(73589,[2399,1813,3276,2053,2165,2914,2109,2181,1291,3093,3054,1612,1229,3849,3445,2956,4705,3907,3177,2974,2347,2451,3886,3801,2657,4245]),(82401,[3198,4405,3243,3078,2161,3783,3417,3441,1952,3583,3761,3219,4601,3262,1311,2620,3291,2623,3740,3144,3190,3950,2871,2463,1793,4301]),(71364,[984,3874,1413,3300,2169,4211,2480,3254,3660,3397,2589,2982,1653,3675,2736,3320,2845,1430,3330,1393,1931,2795,1940,3239,3895,2869])]
private def n0_7 : LNR := [(68844,[3115,2809,3388,2914,1959,2529,2384,2158,2245,2446,3133,3286,2840,2279,2787,3074,2192,2591,2809,2415,2197,2498,2706,2777,2892,2421]),(70977,[1727,1961,2666,2128,2542,3516,3719,3050,2275,1500,2863,3560,3022,3477,2827,3937,4120,2897,2324,2978,3486,3156,2091,2222,2377,556]),(72234,[3941,1549,1646,2542,3046,3424,3128,3055,2420,2799,1141,2506,4144,3877,1991,2841,1551,4295,3040,2686,1746,1892,3051,2864,4220,2839]),(66361,[1759,4479,2193,2896,2489,3023,2495,1303,2703,1164,2111,1811,2871,2292,2207,806,2538,2504,2814,4314,3154,3141,2901,3514,2747,2132]),(66216,[2274,2187,2378,2478,4197,2066,2572,1303,2641,3015,2023,2610,4006,2682,4099,2800,2407,1144,1562,1052,3460,2706,3130,2167,1670,3587]),(67169,[2242,2890,3557,2896,4181,1700,2274,4401,1538,2848,3074,2691,2157,2249,624,1641,2622,3399,1959,1179,3446,2417,2636,3837,2428,2283]),(81154,[3210,3939,2729,3304,1529,2961,3767,3091,2205,3973,3840,3415,4164,3660,1372,2747,3308,2982,3250,2914,3430,3836,2890,2252,1912,4474])]
private def n0_8 : LNR := [(68289,[3066,2431,2856,2936,2026,2224,2593,2125,2472,2373,3376,3557,2790,2591,2643,2724,2096,2610,2793,2473,2098,2580,2976,2615,2786,2479]),(73553,[1832,2413,3233,3442,3314,2389,2838,2654,546,2525,3131,2166,2833,2567,3768,2415,4345,2717,2817,4060,1771,1697,3274,2940,3512,4354]),(71513,[2962,1784,2458,1616,2757,3523,2445,2509,2779,3476,1423,1816,3347,4094,1378,3341,1877,4379,2950,2605,1922,2522,4207,3378,3583,2382]),(79297,[3820,2837,4610,2997,2800,2722,3211,2783,4404,3932,3335,2119,2679,3087,3453,2217,2729,2335,1382,3466,2682,3985,2814,2354,4592,1952]),(69372,[3908,1951,1495,3278,2626,3072,3751,2671,2996,3047,3857,846,1974,1093,1732,4256,2457,1762,2877,2583,4072,2036,2962,2872,2513,2685]),(69169,[2138,2808,3733,2919,3719,1898,2626,4572,2489,2705,2802,3679,2002,1910,1153,2032,2191,3343,867,1822,3310,2399,2062,4514,2379,3097])]
private def n0_9 : LNR := [(68376,[2629,2439,2863,2991,2042,2109,2310,2420,3124,2689,3436,2711,3001,2318,2560,2447,2815,3034,2944,2103,2046,2859,2702,2196,3060,2528]),(71815,[2567,2418,2411,2664,1895,3369,3376,3463,2144,1416,2660,3667,3439,2917,3501,4296,4137,2824,1535,2467,2894,2941,3444,2592,2164,614]),(70843,[3340,2668,2234,1227,2444,3633,911,3552,3257,3398,2656,4527,2295,1464,3552,2345,2229,2882,2924,3593,3132,2042,3375,2151,2062,2950]),(69138,[2287,1893,2449,2020,3635,1646,2394,905,3561,1358,1983,3673,3032,3312,2866,3055,2445,1268,2078,1695,3838,3694,3248,3019,2939,4845]),(72522,[1682,1143,3344,3128,2624,2563,2643,2351,1583,3407,3785,2216,1951,3920,4504,2032,4066,3105,2364,4301,1821,1170,2613,3540,2415,4251])]
private def n0_10 : LNR := [(69257,[2807,2772,2660,2949,2279,2281,2353,2164,2485,2397,3376,3055,2843,2510,2705,2892,2208,3315,3060,2177,2609,2953,2344,2078,3368,2617]),(73308,[3037,2729,2947,606,2962,3658,1287,3265,3416,2970,2396,4334,2189,1708,3257,2563,3184,2980,3304,3845,3947,1950,2402,2063,3084,3225]),(81057,[4226,2958,4206,2684,4048,2415,2627,3222,4484,2845,4530,1634,2609,4350,4205,1782,2752,2177,2379,2895,2608,3689,3019,2957,3979,1777]),(65684,[2962,2021,2864,2619,3248,1191,2048,1337,2734,3037,1179,2752,4250,3279,2884,2468,3907,1074,2702,631,3975,1697,3042,2609,2331,2843])]
private def n0_11 : LNR := [(70084,[2371,2601,2838,3312,2291,2340,2110,2265,2844,2391,3563,2872,3134,2397,2606,2782,2852,2939,3257,2279,2805,2372,2825,2404,3274,2360]),(72843,[2897,1674,2178,1965,3851,3628,2994,2913,2815,2689,1549,1864,5085,3349,2077,3184,1364,4642,3490,3141,1112,1915,2965,3322,3710,2470]),(66786,[2543,4304,1368,2973,1535,2739,2817,1416,2795,1990,1919,1328,2917,2004,3418,810,1960,3184,2554,3772,3678,3608,2722,4653,2303,1476])]
private def n0_12 : LNR := [(68438,[3277,2578,2756,3141,2584,2485,2103,2553,2735,3179,2525,3191,2432,2898,2242,2831,2545,2112,2391,3270,1752,2544,2606,2655,2384,2669]),(68225,[2886,2608,1468,1985,2525,2477,3297,3713,2287,1469,2564,2950,3109,3174,3373,3739,4577,3728,1229,2643,2083,3306,2312,1576,1721,1426])]
private def n0_13 : LNR := [(69358,[3513,3063,3226,2692,2934,3317,2428,2048,2168,2884,2623,3017,2508,2508,2726,3040,2363,2413,2617,2764,2066,2742,2172,2689,2244,2593])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2742 195482664 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2742 195482664 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2742 195482664 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,5,6,7,9,10,11,13,15,16]
private def cSh1 : LNN := [[11,0,1,1,0,2,3,4,6,7,8,10,7,11],[0,11,0,1,1,6,2,3,5,11,7,9,8,7],[1,0,11,0,1,5,6,2,4,10,11,8,9,8],[1,1,0,11,0,4,5,6,3,9,10,7,10,9],[0,1,1,0,11,3,4,5,2,8,9,11,11,10],[2,6,5,4,3,11,0,1,0,2,3,5,7,8],[3,2,6,5,4,0,11,0,1,6,2,4,11,7],[4,3,2,6,5,1,0,11,1,5,6,3,10,11],[6,5,4,3,2,0,1,1,11,3,4,6,8,9],[7,11,10,9,8,2,6,5,3,11,0,1,2,3],[8,7,11,10,9,3,2,6,4,0,11,1,6,2],[10,9,8,7,11,5,4,3,6,1,1,11,4,5],[7,8,9,10,11,7,11,10,8,2,6,4,11,0],[11,7,8,9,10,8,7,11,9,3,2,5,0,11]]
private def cU1 : LU1 := [[(6,9,13,20000),(6,9,13,20000),(7,11,12,20000),(7,11,12,20000),(8,10,12,20000),(8,10,12,20000),(6,9,13,20000),(3,11,12,20000),(3,11,12,20000),(6,9,13,20000),(8,10,12,20000),(8,10,12,20000),(7,11,12,20000),(3,11,12,20000),(3,11,12,20000),(7,11,12,20000)],[(7,9,13,20000),(7,9,13,20000),(8,11,13,20000),(8,11,13,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(3,11,13,20000),(3,11,13,20000),(5,10,12,20000),(8,11,13,20000),(3,11,13,20000),(3,11,13,20000),(8,11,13,20000),(7,9,13,20000),(7,9,13,20000)],[(5,7,9,20000),(7,9,12,20000),(7,9,12,20000),(5,7,9,20000),(8,11,12,20000),(8,11,12,20000),(5,7,9,20000),(5,11,13,20000),(5,11,13,20000),(5,7,9,20000),(6,10,12,20000),(6,10,12,20000),(8,11,12,20000),(5,11,13,20000),(4,9,13,20000),(4,9,13,20000),(5,11,13,20000),(8,11,12,20000),(4,10,12,20000),(4,10,12,20000),(7,9,12,20000),(4,9,13,20000),(4,9,13,20000),(7,9,12,20000),(6,10,12,20000),(4,10,12,20000),(4,10,12,20000),(6,10,12,20000)],[(8,9,13,20000),(8,9,13,20000),(5,6,11,20000),(5,11,12,20000),(5,11,12,20000),(5,6,11,20000),(5,6,11,20000),(6,11,13,20000),(6,11,13,20000),(5,6,11,20000),(7,10,12,20000),(7,10,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000),(8,9,13,20000),(8,9,13,20000),(7,10,12,20000),(7,10,12,20000)],[(6,8,10,20000),(8,10,13,20000),(8,10,13,20000),(6,8,10,20000),(5,9,13,20000),(5,9,13,20000),(6,8,10,20000),(6,11,12,20000),(6,11,12,20000),(6,8,10,20000),(7,11,13,20000),(7,11,13,20000),(5,9,13,20000),(5,9,13,20000),(8,10,13,20000),(8,10,13,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(27207,[1246,955,1150,1071,857,1270,1118,1207,1074,921,916,1151,783,832,1034,881,1053,856,982,1310,1155,1085,1080,1229,1006,985]),(28500,[620,904,1401,577,1207,833,1140,816,1535,861,1142,976,1357,1139,1427,1447,652,979,1172,1322,1489,1338,1327,1176,470,1193]),(26694,[1244,1433,1042,1407,863,694,1099,420,898,653,709,1296,1521,872,1134,1133,1358,544,1129,639,1367,1180,569,1110,1308,1072]),(26351,[1206,1295,1069,1420,794,753,1029,335,680,531,438,1152,1591,1037,1067,1159,1105,755,1363,775,1102,1150,953,1416,1307,869]),(28763,[442,966,1550,548,1067,1047,1272,676,1466,1053,1141,1087,1337,1237,1337,1293,821,948,1025,1291,1512,1373,1336,991,630,1317]),(28886,[1023,1359,1138,847,1044,804,642,1628,441,1056,1262,1414,759,1399,1419,1221,1412,1071,1198,822,736,1533,1072,1199,948,1439]),(25033,[1517,708,971,561,1310,1040,628,768,439,947,1079,614,761,1307,746,1400,904,813,853,1131,1576,542,923,836,1297,1362]),(26048,[686,1353,628,1272,1271,880,1564,1083,765,1188,955,1007,544,1224,1507,759,753,874,1451,805,1288,203,1188,1124,721,955]),(26479,[807,728,1044,1127,1544,1182,1128,1089,416,1309,1456,884,1482,133,924,926,976,1132,710,699,980,1149,1337,1361,1093,863]),(27390,[1489,1609,977,1028,747,630,936,1425,1018,1662,732,939,1651,968,1007,986,844,1190,826,1588,911,689,1074,589,827,1048]),(25832,[631,1010,1717,720,913,628,1164,1592,1317,814,850,929,858,735,644,1040,910,1282,1268,595,882,629,843,1006,1604,1251]),(26725,[1160,1331,1032,915,1113,1231,1202,726,1040,723,1801,1342,940,1106,331,890,1083,1281,1547,1121,870,1246,1040,563,797,294]),(27494,[1473,1422,850,996,801,727,1099,1464,1179,1678,788,818,1603,992,849,1401,1203,1253,772,1483,959,740,649,921,562,812]),(25771,[1267,933,608,964,939,979,1226,969,1326,1389,1068,788,764,1300,1215,677,140,1248,645,751,797,1773,625,1095,1358,927])]
private def n1_1 : LNR := [(27214,[1174,935,1093,1087,732,1303,1160,1201,1039,1043,872,1233,831,1004,913,879,1001,895,988,1085,1156,1129,1289,1102,926,1144]),(28251,[650,1011,1408,427,1160,856,1266,744,1487,760,1210,809,1347,1062,1470,1164,650,979,1117,1375,1489,1393,1356,1082,711,1268]),(27179,[1244,1379,1138,1502,812,867,875,524,844,828,513,1289,1567,1050,1131,1245,1151,643,1358,522,1338,1261,756,1138,1231,973]),(25922,[1173,1423,1077,1509,685,671,1114,386,740,541,611,1154,1481,949,1078,986,1132,656,1188,657,1186,1254,868,1022,1337,1044]),(26013,[891,900,992,1178,1281,1261,1082,1041,511,1381,1652,673,1457,171,890,799,980,1009,703,521,1031,1109,1231,1324,880,1065]),(29391,[1060,1459,1141,820,1197,664,705,1697,621,909,1346,1232,824,1523,1398,1075,1615,1199,907,827,868,1534,1110,1373,1043,1244]),(24191,[1482,680,955,532,1192,1101,445,731,418,1072,911,487,742,1422,691,1327,862,900,883,875,1458,665,1091,777,1178,1314]),(27926,[1111,353,754,1300,554,1324,410,994,1312,911,1484,1103,1406,1171,1556,837,1269,1511,1302,1170,1078,747,863,970,1215,1221]),(27550,[999,1102,403,1141,1086,984,1161,969,1456,1543,1142,950,680,1202,887,1106,549,1139,725,1058,1167,1718,499,1247,1588,1049]),(27617,[1577,1464,982,1079,844,597,901,1415,1016,1664,650,950,1653,887,1050,1079,767,1358,994,1578,800,766,1170,561,843,972]),(22658,[474,1039,712,798,1104,1175,296,1069,1548,944,701,836,961,990,917,865,1390,240,753,892,532,951,1223,773,879,596]),(26160,[808,778,1638,821,1027,775,1416,1558,1329,742,873,1076,1024,868,705,1252,771,1247,1177,447,820,596,872,876,1567,1097]),(26976,[1254,1288,1035,1435,598,529,1259,1296,858,1362,974,815,1597,1197,741,1356,984,1050,672,1822,580,689,1053,871,790,871])]
private def n1_2 : LNR := [(26460,[1191,884,1009,1021,692,1149,1210,1223,1029,887,1054,1168,913,1033,855,898,1065,781,888,1113,1107,1060,1151,1242,858,979]),(28027,[620,1067,1577,685,989,878,1199,702,1457,854,1213,679,1186,1104,1409,1170,636,993,1149,1367,1440,1425,1299,1018,590,1321]),(26147,[1022,1292,1030,1316,759,906,972,325,646,735,476,1286,1611,991,982,1059,1249,633,1289,791,1303,1202,747,1164,1353,1008]),(27580,[982,333,762,1373,453,1211,497,999,1277,1063,1438,1106,1307,1341,1557,959,1230,1520,1236,963,1187,730,1013,890,1247,906]),(26083,[813,967,1022,1454,1232,1111,914,1046,519,1270,1689,626,1381,185,836,913,905,1134,652,506,1041,1083,1481,1208,986,1109]),(29979,[1057,1580,1098,873,1190,990,867,1662,591,879,1160,1004,891,1573,1522,1027,1634,1382,863,899,770,1572,1143,1243,1102,1407]),(25831,[538,1392,562,1223,1243,958,1498,1015,798,1183,875,929,623,1142,1587,547,1008,1087,1285,998,1186,261,980,1325,718,870]),(28185,[1333,1546,959,994,1403,1356,1085,741,1169,656,1703,1294,1025,1178,323,906,1031,1325,1582,1202,962,1077,1189,606,1046,494]),(27000,[862,1156,360,979,899,832,1159,936,1324,1572,1260,1182,639,1084,1010,1034,431,950,781,1167,940,1637,685,1158,1732,1231]),(25206,[546,749,1712,885,794,900,1127,1606,1278,822,560,895,830,719,469,1270,847,1525,1401,507,887,709,656,1044,1391,1077]),(24398,[845,652,848,1016,1447,1094,529,956,1429,1005,828,766,1221,1138,918,886,1284,251,1226,1092,60,1027,1080,950,742,1108]),(28259,[936,1048,2056,968,1001,1542,1194,1402,1404,1201,845,1143,1016,1047,815,1059,874,1151,1143,603,801,473,692,1111,1648,1086])]
private def n1_3 : LNR := [(27215,[1210,942,985,1057,803,1268,1157,1275,1045,907,1000,1204,992,1042,817,885,1054,857,931,1094,1256,1056,1235,1204,873,1066]),(27836,[517,1083,1596,595,914,821,1211,761,1482,910,1222,883,1086,1125,1512,1293,751,945,966,1246,1541,1397,1334,918,673,1054]),(25314,[593,1506,674,1175,1049,944,1479,915,803,1292,1020,963,434,1135,1402,610,996,1001,1298,851,1139,181,955,1211,653,1035]),(27576,[1031,335,642,1225,555,1078,653,927,1400,945,1547,1168,1402,1214,1620,780,1391,1483,1153,1100,1052,555,1034,887,1321,1078]),(26257,[866,805,1071,1173,1358,1086,943,1132,446,1451,1692,709,1532,150,976,744,914,986,880,576,977,1156,1283,1272,1055,1024]),(24021,[1389,458,1021,491,1375,930,666,677,367,1113,1106,818,743,1339,743,1261,799,716,871,1127,1482,553,709,847,1115,1305]),(23358,[624,967,769,745,1335,1325,256,1112,1584,965,532,848,1017,1027,1018,816,1323,445,903,813,502,1051,1112,951,756,562]),(28258,[1393,1448,929,1016,1426,1298,997,699,1187,741,1748,1197,871,918,525,1043,1025,1216,1793,1304,969,1191,1077,672,1067,508]),(27464,[1325,1548,965,963,730,560,919,1485,1018,1705,653,1133,1668,842,968,1248,853,1304,803,1809,841,661,961,672,750,1080]),(28434,[1128,1327,1456,1129,1183,1425,1190,677,1177,1160,1577,1128,892,1243,525,940,1311,1277,1376,1317,1112,1144,828,624,1102,186]),(22107,[548,1039,781,1199,1190,1234,231,1112,1224,541,605,652,702,907,1056,815,967,495,638,1247,474,1123,979,922,833,593])]
private def n1_4 : LNR := [(26621,[1256,929,1009,1033,762,1250,1112,1261,981,888,902,1131,895,910,910,872,928,880,1017,1158,1126,1129,1194,1207,820,1061]),(24817,[1587,629,1114,688,1405,1153,547,844,428,1032,958,574,780,1428,994,1367,696,864,782,945,1507,645,900,797,1147,1006]),(25781,[564,1475,787,1299,1201,852,1343,963,840,1330,999,891,471,1262,1397,541,868,918,1312,944,1262,194,1049,1377,707,935]),(27407,[922,410,720,1600,448,1271,569,1089,1363,781,1537,1142,1302,1455,1490,989,1202,1475,912,984,1165,609,886,1026,1100,960]),(29969,[1005,1540,1002,826,1177,985,737,1692,489,936,1138,1329,838,1614,1535,1337,1519,1237,1040,826,833,1456,1242,1294,1179,1163]),(26788,[882,973,1716,971,970,1093,1263,1639,1416,780,852,905,1027,755,722,1245,720,1193,1315,517,799,521,681,994,1581,1258]),(23189,[753,972,651,611,1357,1151,350,1092,1585,900,747,1134,1151,1029,1037,693,1196,297,845,694,518,899,1198,665,833,831]),(26798,[970,1031,231,1156,1063,1042,1251,969,1290,1554,1120,1019,739,1207,797,1193,296,1041,690,1002,1045,1763,547,1141,1550,1091]),(25470,[761,841,417,1098,1035,673,1111,874,1147,1139,1105,1160,441,695,1090,1221,479,1040,1058,1424,804,1609,503,1108,1495,1142]),(28243,[1497,1283,909,871,1467,1385,1283,760,1271,710,1535,1010,1057,975,503,1314,1416,1387,1641,1200,868,1088,583,1038,619,573])]
private def n1_5 : LNR := [(27288,[1398,890,1157,1002,968,1020,1174,1165,1200,937,1027,1172,775,874,1050,864,1164,956,897,1142,1086,997,1253,1184,1013,923]),(27755,[553,1062,1535,761,1158,885,896,490,1542,953,1024,1211,1087,1038,1296,1559,684,1390,731,1292,1206,1188,1303,1237,480,1194]),(26060,[1345,1363,1001,1468,1038,489,973,399,1013,661,747,1395,1432,891,907,788,1308,833,919,639,1321,1114,515,1053,1190,1258]),(28492,[614,1328,1524,901,1059,1014,952,452,1602,931,1269,961,1019,947,1371,1641,806,1053,776,1333,1225,1063,1389,1104,743,1415]),(29704,[1073,1316,964,861,1325,954,998,1678,632,907,1239,1191,911,1352,1359,1426,1796,1205,1022,882,733,1542,810,1178,843,1507]),(25072,[1363,530,1019,753,1384,955,856,746,568,1185,869,834,764,1525,539,1487,959,998,683,850,1465,654,1212,550,1178,1146]),(28883,[903,529,1278,1299,626,1607,726,889,1279,1346,1417,1100,1363,1460,1588,719,1360,1452,1047,1148,1154,778,714,860,1444,797]),(26864,[1438,1382,840,1145,808,733,961,1460,882,1422,374,832,1637,857,1130,1230,748,1475,889,1666,720,915,1128,691,747,754]),(26960,[781,981,1553,928,1180,1095,1219,1645,1356,652,610,903,1056,714,618,1164,764,1401,1459,623,709,574,856,1005,1629,1485])]
private def n1_6 : LNR := [(27760,[1338,831,1049,1169,1031,1075,1192,1137,1117,1134,895,1229,761,864,1042,1146,1142,932,1095,1100,1029,1051,1367,1044,983,1007]),(26988,[676,1055,1548,648,1044,747,1137,376,1580,995,1206,1197,1028,1054,1288,1393,740,1291,665,1084,1004,1130,1268,1109,398,1327]),(26534,[1272,1258,1101,1463,1152,678,1163,380,984,711,427,1431,1529,988,1059,835,1416,860,852,537,1227,1161,719,1023,1262,1046]),(25266,[1013,707,1170,1279,1287,980,1052,1002,480,1193,1387,492,1320,373,1052,714,739,1280,809,607,819,1342,1281,1160,989,739]),(28994,[998,1326,1170,920,1212,1168,1018,1443,366,997,1145,1075,856,1575,1368,1120,1528,1175,1044,960,326,1482,1001,1111,1022,1588]),(25275,[358,1378,690,1421,1336,949,1239,1121,755,875,891,928,369,930,1504,764,790,959,1330,1353,1231,473,840,1145,730,916]),(26655,[905,989,328,973,835,942,1346,877,1234,1613,1147,1189,773,1192,892,1171,415,904,892,985,852,1708,602,1144,1731,1016]),(26850,[1351,1487,835,741,774,734,1003,1453,828,1481,669,1104,1787,781,918,935,829,1221,783,1925,845,695,1003,769,968,931])]
private def n1_7 : LNR := [(26854,[1216,910,1015,1006,860,872,1097,1132,1203,986,1059,1123,747,821,958,1024,1268,833,986,1095,1044,1009,1386,1058,1153,993]),(26703,[1247,1258,1361,1625,1224,355,749,543,1093,775,575,1038,1272,909,1099,587,1291,858,1242,824,1456,1334,616,1006,1192,1174]),(27121,[856,157,728,1536,653,1075,836,888,1253,948,1336,952,1346,1522,1126,956,1374,1368,1326,1329,697,688,900,1020,979,1272]),(26488,[651,706,1240,1227,1303,1191,1140,809,648,1751,1303,580,1325,362,751,829,1404,1256,875,819,1016,1361,1199,1034,911,797]),(25536,[1594,595,1047,502,1412,1080,844,973,640,1088,1135,794,894,1237,847,1756,1179,773,739,1033,1519,677,361,1126,786,905]),(27753,[1333,1523,1067,1002,1322,1500,1236,685,958,505,1711,1374,1004,1048,470,1001,955,1261,1608,1300,733,1058,1074,625,968,432]),(28276,[1043,955,270,1162,1176,1094,1428,933,1379,1530,1015,1179,722,1362,839,1083,348,1273,834,1091,1007,1665,867,1357,1643,1021])]
private def n1_8 : LNR := [(26766,[1305,748,1180,1150,940,933,1201,1171,1131,995,1048,1252,718,974,1133,981,975,908,913,1038,1019,1091,1179,1025,890,868]),(23204,[1125,637,939,712,1259,993,576,901,355,603,813,760,652,1264,590,1263,820,1002,580,1403,1503,568,881,885,1093,1027]),(26627,[859,1218,432,1271,1392,980,1645,1065,1178,1223,947,658,691,1161,1291,995,1185,1275,1444,719,1281,458,679,1300,359,921]),(27641,[896,592,1036,1610,1390,1028,1281,1164,501,1333,1529,542,1649,588,777,1242,1118,698,1011,884,601,1145,1483,1297,988,1258]),(24701,[558,936,1646,714,622,856,1212,1412,1227,806,664,925,772,729,382,1058,1004,1437,1207,667,687,586,791,1209,1409,1185]),(22943,[739,1099,682,688,1205,1226,317,975,1595,964,682,1052,1030,1129,790,860,1232,252,901,779,290,948,1295,752,752,709])]
private def n1_9 : LNR := [(27416,[1308,890,1023,1148,880,1184,1119,1017,1097,1049,801,1151,732,827,1082,1200,1092,1051,1076,1088,1036,1114,1372,1043,1007,1029]),(27381,[634,1208,1632,805,982,1030,1375,499,1405,731,1215,1016,1216,1264,1375,1358,511,1043,559,1251,986,1080,1323,1074,531,1278]),(26155,[1229,1016,1213,1494,1049,602,1215,641,964,583,605,1530,1453,984,1059,671,1260,628,891,796,1299,1340,574,891,1079,1089]),(28985,[959,1456,955,495,1132,1332,1289,1303,506,824,1006,919,983,1400,1463,873,1780,1332,860,1011,730,1515,1111,857,1305,1589]),(24383,[1391,599,1165,454,1317,1075,570,659,261,1284,962,768,730,1398,833,1486,859,720,933,939,1560,614,837,706,1187,1076])]
private def n1_10 : LNR := [(27529,[1162,901,985,1073,917,1152,1207,1085,1131,948,833,1078,888,977,1007,1108,1240,998,941,1249,965,989,1346,1324,1174,851]),(26512,[1125,1208,1195,1421,1051,611,977,447,923,629,552,1466,1448,1129,643,507,1303,860,1031,895,1354,1317,694,1384,1062,1280]),(25841,[824,835,1145,1100,1181,1339,928,1112,290,1391,1619,745,1579,89,1026,840,910,932,667,626,1082,1144,1230,1512,1010,685]),(26948,[777,1194,1105,738,762,1121,1327,1475,149,590,1002,1467,791,1280,1659,1348,1521,1085,992,882,673,1537,836,572,940,1125])]
private def n1_11 : LNR := [(27078,[1286,972,1019,1004,1029,1270,1206,775,1069,1015,727,1037,830,828,1119,1107,1137,1162,1007,1131,857,1033,1242,1098,1094,1024]),(25737,[803,1496,682,1335,1158,756,1378,1013,814,1166,958,850,463,1456,1343,572,762,941,1444,803,1134,150,1251,1522,662,825]),(27528,[1157,376,499,1334,375,1178,442,995,1364,747,1501,1043,1405,1132,1632,803,1249,1580,1256,990,1307,610,1152,983,1289,1129])]
private def n1_12 : LNR := [(26943,[1150,1003,1103,1144,939,1310,1088,1212,1157,1071,937,1197,857,894,984,805,915,895,970,1008,1220,1134,1042,873,775,1260]),(29298,[319,1085,1247,797,1208,977,1262,821,1471,687,1122,1024,1423,1276,1263,1520,699,1068,905,1387,1631,1233,1542,1247,832,1252])]
private def n1_13 : LNR := [(26921,[987,866,1104,1056,885,1030,1078,1183,1135,1243,1003,922,872,899,863,842,1275,902,1098,1128,1265,1242,965,981,846,1251])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 768 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 589824 1028 27476384 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 589824 1028 27476384 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 589824 1028 27476384 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,5,6,8,10,11,12,13,14,15,16]
private def cSh2 : LNN := [[11,0,1,1,2,3,5,7,8,9,10,11,7,11],[0,11,0,1,6,2,4,11,7,8,9,10,8,7],[1,0,11,0,5,6,3,10,11,7,8,9,9,8],[1,1,0,11,4,5,2,9,10,11,7,8,10,9],[2,6,5,4,11,0,1,2,3,4,5,6,7,8],[3,2,6,5,0,11,1,6,2,3,4,5,11,7],[5,4,3,2,1,1,11,4,5,6,2,3,9,10],[7,11,10,9,2,6,4,11,0,1,1,0,2,3],[8,7,11,10,3,2,5,0,11,0,1,1,6,2],[9,8,7,11,4,3,6,1,0,11,0,1,5,6],[10,9,8,7,5,4,2,1,1,0,11,0,4,5],[11,10,9,8,6,5,3,0,1,1,0,11,3,4],[7,8,9,10,7,11,9,2,6,5,4,3,11,0],[11,7,8,9,8,7,10,3,2,6,5,4,0,11]]
private def cU2 : LU1 := [[(4,8,13,20000),(4,8,13,20000),(5,7,13,20000),(5,11,12,20000),(5,7,13,20000),(5,11,12,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(5,7,13,20000),(3,10,12,20000),(3,10,12,20000),(5,7,13,20000),(4,8,13,20000),(2,8,13,20000),(2,8,13,20000),(4,8,13,20000),(6,9,12,20000),(3,9,13,20000),(3,9,13,20000),(6,9,12,20000),(6,10,13,20000),(3,10,12,20000),(3,10,12,20000),(6,10,13,20000),(5,11,12,20000),(2,8,13,20000),(3,9,13,20000),(0,11,13,20000),(0,11,13,20000),(3,9,13,20000),(2,8,13,20000),(5,11,12,20000)],[(5,7,12,20000),(5,7,12,20000),(6,10,12,20000),(6,11,13,20000),(6,11,13,20000),(6,10,12,20000),(4,9,13,20000),(4,9,13,20000),(4,9,13,20000),(3,11,12,20000),(3,11,12,20000),(4,9,13,20000),(6,10,12,20000),(6,10,12,20000),(6,11,13,20000),(3,11,12,20000),(3,11,12,20000),(6,11,13,20000),(5,7,12,20000),(5,7,12,20000)],[(6,11,12,20000),(6,7,13,20000),(6,7,13,20000),(6,11,12,20000),(4,10,13,20000),(4,10,13,20000),(5,8,12,20000),(5,8,12,20000),(4,10,13,20000),(4,10,13,20000),(6,11,12,20000),(6,11,12,20000),(6,7,13,20000),(6,7,13,20000),(5,8,12,20000),(5,8,12,20000)],[(6,7,12,20000),(6,8,13,20000),(6,8,13,20000),(6,7,12,20000),(4,10,12,20000),(4,11,13,20000),(4,10,12,20000),(4,11,13,20000),(5,9,12,20000),(5,9,12,20000),(4,10,12,20000),(4,10,12,20000),(4,11,13,20000),(4,11,13,20000),(6,7,12,20000),(6,7,12,20000),(6,8,13,20000),(3,8,12,20000),(3,8,12,20000),(6,8,13,20000),(5,9,12,20000),(5,9,12,20000)],[],[],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(20194,[1052,879,1057,746,833,744,986,970,1003,591,1045,911,1004,1228,968,776,895,1099,860,728,924,895]),(21742,[530,1127,757,637,958,1096,1162,713,521,1152,1169,660,1085,1287,1299,1506,1440,536,1151,500,1458,998]),(23647,[1266,1529,1243,1522,1459,524,1093,736,1343,1113,837,566,1194,1195,627,1125,1500,1123,1266,840,610,936]),(23553,[1141,1408,1155,1460,1577,641,979,648,1493,1257,880,518,1232,1153,618,1255,1412,1332,1037,791,666,900]),(21894,[617,1562,1530,351,982,714,1315,999,1151,1458,1236,1290,750,626,978,555,674,704,990,1093,696,1623]),(21074,[844,1087,689,707,511,1764,227,831,1330,1057,664,881,1147,1317,943,377,1529,862,1078,1419,674,1136]),(21722,[911,353,890,1014,1194,935,1447,1534,518,1282,669,1328,1402,1024,825,897,1537,941,92,1158,510,1261]),(24033,[1065,735,728,910,1173,626,729,1039,966,1376,1400,1826,811,1671,1030,1418,701,1346,1562,1351,895,675]),(21067,[1749,661,1220,919,1181,1527,1064,830,485,1077,1688,301,721,818,657,1012,577,713,1023,1346,800,698]),(21709,[887,1141,716,1211,1550,727,1064,594,925,905,768,879,1333,822,1690,377,574,1012,762,1580,1623,569]),(21730,[1079,746,1070,1004,1356,950,517,731,1130,51,1195,1490,846,218,1018,1390,1389,782,1200,1076,1116,1376]),(23967,[1918,1252,847,1175,556,1191,950,1018,987,1087,525,1173,1447,1076,1067,1338,364,1100,950,768,1437,1741]),(21689,[1023,853,341,760,1108,645,646,1464,1029,1398,1132,1629,901,1164,1034,1254,566,1123,1471,1052,612,484]),(22576,[1777,1270,936,1124,412,1150,996,927,726,1122,343,1181,1237,762,1221,1322,519,1265,1031,641,1211,1403])]
private def n2_1 : LNR := [(20280,[1060,1032,976,819,889,777,1008,1064,999,584,1043,951,895,1287,953,725,912,979,802,740,899,886]),(22327,[607,1090,700,645,864,1135,1423,837,779,1108,1119,666,1044,1363,1253,1450,1450,313,1252,677,1447,1105]),(24175,[1250,1499,1082,1309,1644,727,1090,849,1599,1208,833,545,1223,1216,614,1235,1555,1209,1035,874,630,949]),(20829,[575,601,776,1310,969,1486,1529,957,1066,980,878,1198,854,614,359,465,884,1378,1445,379,1204,922]),(22089,[600,1556,1523,357,949,787,1235,1021,1109,1453,1341,1211,789,483,1244,607,606,912,1061,1047,620,1578]),(21529,[293,1184,1578,1189,475,1134,763,1591,1155,712,1028,833,1475,781,661,1546,618,1003,810,1234,1055,411]),(23563,[1801,1297,700,1209,591,1156,958,1011,1011,1062,677,1139,1488,1017,1038,1287,408,1043,879,683,1359,1749]),(23645,[1065,812,643,901,1090,604,783,1014,953,1420,1357,1894,879,1668,874,1393,734,1274,1485,1306,893,603]),(20748,[1726,635,1203,910,1200,1493,1072,773,563,1081,1585,346,717,845,586,1063,619,673,967,1274,733,684]),(21784,[874,1173,772,1118,1517,777,1157,610,877,910,749,927,1421,812,1527,391,680,950,789,1606,1629,518]),(21787,[1061,761,1085,945,1391,940,476,739,1157,42,1282,1517,892,273,973,1323,1398,818,1132,1011,1191,1380]),(20597,[1753,488,1383,610,938,1375,986,665,668,1109,1322,394,822,756,856,1096,707,1033,1067,1191,794,584]),(20785,[851,580,830,1011,1265,445,424,977,744,1528,849,1552,722,1545,698,1208,539,885,1355,1075,1010,692])]
private def n2_2 : LNR := [(20548,[1017,931,870,789,1004,859,1048,1077,1171,592,1088,867,868,1265,981,830,852,1059,747,782,887,964]),(21991,[616,1052,571,443,994,1200,1298,746,797,1246,1173,639,1180,1150,1363,1657,1409,632,1062,554,1325,884]),(21938,[945,331,1004,992,1150,923,1298,1615,460,1215,569,1179,1380,1003,891,929,1572,1074,335,1198,571,1304]),(20596,[603,688,716,1174,883,1436,1555,844,1047,1033,771,1249,850,600,328,463,920,1460,1506,422,1205,843]),(19914,[793,1135,638,751,507,1614,13,807,1083,1070,748,816,1136,1218,906,229,1485,873,1123,1311,635,1023]),(21812,[1087,704,1090,881,1429,1067,539,706,1251,125,1078,1470,870,255,989,1472,1379,777,1088,1106,1126,1323]),(23620,[1839,1291,794,1110,614,1183,903,1088,993,1082,568,1153,1436,1018,1047,1328,359,1109,868,710,1404,1723]),(23511,[1066,786,670,795,1063,573,751,1031,961,1406,1406,1907,897,1595,803,1392,794,1315,1391,1334,1002,573]),(21145,[1707,743,1289,940,1233,1601,1040,849,473,1103,1589,436,720,863,622,982,621,622,976,1233,816,687]),(22070,[925,1269,724,1196,1479,741,1212,600,864,820,789,1022,1411,853,1485,370,707,967,758,1698,1636,544]),(20765,[674,952,1129,1268,1332,489,764,438,583,975,993,967,1198,1013,1361,324,724,1024,712,1279,1782,784]),(21030,[1610,737,1168,1453,814,1239,1169,836,501,911,1765,533,842,813,818,923,711,462,1069,1184,649,823])]
private def n2_3 : LNR := [(19880,[1102,834,822,695,919,842,890,988,1158,747,1017,906,979,1072,1000,852,830,1137,674,743,843,830]),(21374,[342,1362,1585,1130,465,1068,720,1725,956,681,996,778,1517,798,600,1369,726,1054,890,1111,1039,462]),(22174,[860,352,1196,1033,1108,871,1387,1545,436,1271,711,1323,1264,1150,805,846,1581,941,210,1151,736,1397]),(21229,[657,1545,1493,254,911,689,1371,1051,1309,1463,1179,1131,774,451,1011,533,565,622,1019,1150,474,1577]),(22361,[942,1290,678,1206,1459,851,1164,633,845,882,907,1024,1391,697,1619,427,717,1092,723,1727,1591,496]),(21746,[1115,664,1090,993,1369,906,509,680,1194,47,1183,1520,869,229,988,1362,1377,771,1158,1119,1223,1380]),(23863,[1854,1382,773,1275,556,1261,795,1145,781,1055,630,1154,1415,958,1155,1317,416,1205,987,714,1313,1722]),(23360,[1145,774,687,870,1000,490,851,1044,890,1333,1290,1873,900,1600,816,1364,748,1191,1612,1401,915,566]),(21593,[1692,662,1319,924,1278,1582,1029,867,469,996,1667,306,676,1000,618,989,604,745,1055,1378,924,813]),(21930,[985,688,991,1316,960,931,756,761,1276,54,1463,1520,859,437,1254,1157,1414,578,1188,968,983,1391]),(22482,[824,874,942,1142,1390,882,1306,785,1144,620,522,759,1265,1112,1720,497,710,929,1188,1562,1505,804])]
private def n2_4 : LNR := [(20752,[1013,1103,1048,1017,877,946,1040,978,824,664,833,987,500,1154,1108,987,938,1166,834,915,867,953]),(21473,[748,950,504,641,592,798,1240,1143,812,1219,1194,633,682,1068,1171,1335,1441,529,1177,917,1664,1015]),(25048,[1519,1298,1453,1487,1347,807,902,1332,1483,1443,928,844,838,985,1138,874,1608,1059,1201,721,1095,686]),(21685,[596,1475,1374,458,1086,766,1018,810,972,1469,1442,1037,920,572,1115,750,763,1181,915,813,597,1556]),(19662,[948,1014,763,952,321,1418,445,403,1260,1100,680,1034,1134,1183,950,572,1348,647,969,1160,507,854]),(22201,[223,1021,1655,1374,760,1062,735,1284,1133,858,1068,692,1306,1235,719,1459,632,953,805,1182,1192,853]),(22191,[934,455,710,1324,1001,866,1424,1459,598,1038,1048,1051,1410,930,1153,900,1437,1053,511,1201,369,1319]),(21598,[604,421,935,970,1062,1484,1602,821,1341,964,617,1003,922,812,683,762,851,1450,1555,643,1164,932]),(20756,[870,736,523,951,1508,826,581,1379,967,1287,809,1363,869,1281,1342,1204,266,562,1484,793,509,646]),(20569,[1731,582,1180,818,1249,1470,1014,744,499,1069,1581,173,818,820,618,957,563,866,960,1411,810,636])]
private def n2_5 : LNR := [(20955,[992,1121,946,1045,971,1117,1035,946,903,766,893,988,508,1119,1186,999,900,1138,676,903,900,903]),(25772,[1464,1250,1559,1458,1372,925,923,1193,1525,1467,1052,1020,927,1068,1246,917,1634,1090,1161,640,1162,719]),(20387,[710,391,935,938,856,1259,1494,684,1195,1010,567,975,945,702,714,728,803,1546,1534,513,1084,804]),(20986,[563,1393,1453,460,1022,576,898,742,954,1457,1379,953,884,638,1100,692,659,1167,905,841,717,1533]),(19842,[878,984,716,1184,256,1227,460,334,1206,1074,873,981,1175,1199,993,554,1366,690,1008,1192,511,981]),(21938,[293,910,1490,1325,734,1070,762,1332,1373,874,1060,706,1262,1041,706,1535,626,1032,680,1226,1144,757]),(21984,[926,419,799,1162,1156,915,1299,1417,502,1179,916,1004,1467,856,1240,1026,1379,1155,492,1046,361,1268]),(23206,[1835,1287,737,1130,600,1078,868,1060,1002,1014,500,1032,1455,1015,889,1325,346,1140,868,819,1403,1803]),(19705,[831,719,712,980,1478,578,322,1391,766,1204,769,1420,783,1328,1038,1119,367,514,1546,610,526,704])]
private def n2_6 : LNR := [(21636,[990,1197,1114,1057,960,1172,1099,960,721,722,827,1080,584,1118,1135,1028,962,1144,938,998,852,978]),(21108,[410,1084,1302,1636,409,880,934,1221,1075,661,1290,828,1485,879,961,1384,690,789,937,1005,701,547]),(22601,[927,71,1116,968,1118,868,1371,1358,886,1027,642,811,1329,1284,1198,1057,1337,1173,627,1326,675,1432]),(20864,[551,566,606,1191,1054,1304,1221,905,1000,1045,1196,911,971,615,822,643,844,1726,1357,286,1049,1001]),(20607,[938,1113,1519,356,585,546,1297,504,1237,1432,1034,1034,923,463,1230,909,680,1071,1011,984,529,1212]),(19888,[634,858,972,1110,647,1231,17,331,927,1304,808,818,1022,1400,904,585,1228,975,953,1124,847,1193]),(21576,[945,1208,644,1163,1451,771,1248,497,848,906,701,941,1402,713,1526,446,725,968,689,1686,1615,483]),(21251,[1123,777,1009,863,1382,747,418,653,1276,0,1240,1382,811,234,688,1502,1406,893,1040,1118,1235,1454])]
private def n2_7 : LNR := [(20971,[1006,1157,1066,1014,897,1053,1031,983,861,741,844,1044,518,1164,1102,999,954,1146,709,874,921,887]),(20811,[694,1138,430,722,560,646,1261,1058,635,1105,1028,524,691,971,1026,1334,1448,587,1290,1044,1537,1082]),(24472,[1550,1233,1397,1398,1268,706,971,1328,1584,1343,940,729,901,969,992,878,1637,1012,1211,713,1015,697]),(24511,[1452,1312,1301,1461,1365,729,889,1313,1548,1434,922,722,926,974,1108,857,1575,1030,1172,625,1065,731]),(20131,[721,1073,358,646,588,593,1154,1077,700,1183,991,478,633,814,947,1409,1396,653,1170,1008,1489,1050]),(21762,[631,1442,1513,404,865,642,1297,836,1296,1510,1320,1198,739,554,1193,704,602,834,969,1116,535,1562]),(20172,[897,1162,693,892,368,1586,131,681,1089,1002,746,881,1172,1221,907,253,1515,880,1146,1302,567,1081])]
private def n2_8 : LNR := [(21161,[951,1172,1038,1034,988,1085,1041,1007,900,747,818,1026,488,1160,1096,1043,943,1135,740,935,892,922]),(20304,[725,1130,354,643,645,604,1164,1127,610,1117,977,437,705,932,974,1321,1393,634,1223,968,1524,1097]),(24356,[1497,1181,1470,1366,1263,710,929,1287,1544,1377,910,816,902,1011,1054,873,1652,938,1213,618,1086,659]),(24423,[1479,1244,1413,1435,1240,713,855,1349,1486,1442,1008,758,875,982,1038,769,1625,1052,1127,661,1145,727]),(20726,[605,478,614,1304,961,1387,1509,834,1275,1061,977,1038,783,656,306,512,785,1608,1292,466,1263,1012]),(22448,[608,1597,1715,404,969,631,1436,797,1170,1340,1101,1214,881,793,921,616,684,808,1248,1189,589,1737])]
private def n2_9 : LNR := [(21078,[960,1193,1020,1004,952,1069,1066,982,872,711,855,1046,538,1160,1170,1028,969,1120,818,878,819,848]),(20327,[748,1086,420,594,675,630,1218,1034,728,1123,977,382,678,1018,897,1370,1366,595,1118,946,1566,1158]),(24237,[1442,1234,1338,1487,1308,710,881,1285,1532,1463,975,808,886,958,1059,849,1618,940,1115,597,1083,669]),(21730,[919,283,959,1147,1106,877,1348,1332,345,1264,685,1296,1368,861,1128,1061,1618,992,319,1147,485,1190]),(21582,[505,621,536,1349,1160,1542,1615,862,1375,1000,988,1028,789,762,280,689,797,1566,1344,481,1161,1132])]
private def n2_10 : LNR := [(20986,[974,1183,985,994,936,1044,1074,974,912,721,877,1071,549,1166,1139,1010,976,1125,714,886,856,820]),(20433,[739,1053,389,629,624,673,1203,1094,782,1087,1011,415,647,934,956,1370,1405,584,1151,1012,1559,1116]),(21964,[308,1135,1598,1199,563,1102,774,1608,1216,683,1046,704,1477,935,739,1530,613,1015,848,1213,1124,534]),(22232,[1019,273,931,935,1157,991,1412,1560,502,1321,658,1206,1395,882,1105,1014,1558,1073,258,1213,536,1233])]
private def n2_11 : LNR := [(21258,[958,1164,992,1020,939,1121,1034,1002,933,799,859,1061,505,1110,1179,1061,954,1169,707,926,881,884]),(20436,[831,1174,554,842,616,1621,62,614,1219,1100,748,794,1210,1271,875,420,1454,972,1032,1369,529,1129]),(21419,[258,1146,1653,1090,553,1028,617,1686,949,636,1069,761,1549,847,712,1351,684,1208,900,1107,1199,416])]
private def n2_12 : LNR := [(19980,[1069,1095,1005,842,901,728,1148,924,974,646,788,967,908,1212,748,837,1004,831,883,809,833,828]),(22522,[577,1399,593,639,1067,1130,1249,810,580,1169,1299,558,1007,1259,1229,1638,1522,747,1158,558,1346,988])]
private def n2_13 : LNR := [(20503,[1105,911,949,744,823,863,1085,905,1288,865,1038,1041,983,1159,951,893,913,836,634,735,1005,777])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 768 22 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 589824 983 21258358 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 589824 983 21258358 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 589824 983 21258358 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,4,5,6,8,10,11,12,13,14,15,16]
private def cSh3 : LNN := [[11,0,1,0,2,3,5,7,8,9,10,11,7,11],[0,11,0,1,6,2,4,11,7,8,9,10,8,7],[1,0,11,1,5,6,3,10,11,7,8,9,9,8],[0,1,1,11,3,4,6,8,9,10,11,7,11,10],[2,6,5,3,11,0,1,2,3,4,5,6,7,8],[3,2,6,4,0,11,1,6,2,3,4,5,11,7],[5,4,3,6,1,1,11,4,5,6,2,3,9,10],[7,11,10,8,2,6,4,11,0,1,1,0,2,3],[8,7,11,9,3,2,5,0,11,0,1,1,6,2],[9,8,7,10,4,3,6,1,0,11,0,1,5,6],[10,9,8,11,5,4,2,1,1,0,11,0,4,5],[11,10,9,7,6,5,3,0,1,1,0,11,3,4],[7,8,9,11,7,11,9,2,6,5,4,3,11,0],[11,7,8,10,8,7,10,3,2,6,5,4,0,11]]
private def cU3 : LU1 := [[(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(2,9,12,20000),(2,9,12,20000),(4,8,13,20000),(4,8,13,20000),(6,9,12,20000),(2,9,12,20000),(2,9,12,20000),(6,9,12,20000),(6,10,13,20000),(3,10,13,20000),(3,10,13,20000),(6,10,13,20000),(5,11,12,20000),(3,10,13,20000),(3,10,13,20000),(5,11,12,20000)],[(5,7,12,20000),(5,7,12,20000),(6,10,12,20000),(6,11,13,20000),(6,11,13,20000),(6,10,12,20000),(4,9,13,20000),(4,9,13,20000),(3,11,13,20000),(3,11,13,20000),(4,9,13,20000),(2,10,12,20000),(2,10,12,20000),(4,9,13,20000),(6,10,12,20000),(2,10,12,20000),(2,10,12,20000),(6,10,12,20000),(6,11,13,20000),(3,11,13,20000),(3,11,13,20000),(6,11,13,20000),(5,7,12,20000),(5,7,12,20000)],[(6,11,12,20000),(6,7,13,20000),(6,7,13,20000),(6,11,12,20000),(4,9,12,20000),(4,10,13,20000),(4,9,12,20000),(4,10,13,20000),(5,8,12,20000),(5,8,12,20000),(4,9,12,20000),(4,9,12,20000),(4,10,13,20000),(3,7,13,20000),(3,7,13,20000),(4,10,13,20000),(6,11,12,20000),(3,8,12,20000),(3,8,12,20000),(6,11,12,20000),(6,7,13,20000),(3,7,13,20000),(3,7,13,20000),(6,7,13,20000),(5,8,12,20000),(3,8,12,20000),(3,8,12,20000),(5,8,12,20000)],[(4,7,13,20000),(4,7,13,20000),(5,11,13,20000),(5,10,12,20000),(5,11,13,20000),(5,10,12,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(5,11,13,20000),(5,11,13,20000),(4,7,13,20000),(4,7,13,20000),(6,8,12,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(5,10,12,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(43203,[1840,1777,1362,1723,2087,1778,2381,2328,2082,1851,2021,1629,2185,2782,1556,1927,2182,1899,2157,1978,1576,2102]),(42235,[1188,1798,2754,2064,1587,3437,1459,1043,2317,2206,1765,1682,1972,2490,2835,1174,2314,1968,2011,1146,790,2235]),(47681,[1565,1711,2652,2286,2528,2117,2190,2305,1695,2464,2809,3340,2277,2646,1669,2711,1719,3357,972,2074,1555,1039]),(43385,[1229,1740,2728,2138,1585,3451,1589,1237,2585,2116,1912,1774,1909,2516,2921,1097,2472,2015,2176,957,1101,2137]),(43205,[1021,1487,1716,2265,1070,1114,2167,1767,2111,2765,2138,3051,2128,1439,1646,239,2087,2356,2088,3055,2729,2766]),(46993,[2640,2016,1518,2377,2967,2214,1057,1304,2480,504,2560,1706,3814,1809,2443,1839,2475,2411,1562,2432,2652,2213]),(45778,[1889,1373,2698,1693,2208,2550,1205,3625,2740,1368,293,3059,2153,1313,1504,2732,1822,1999,2878,2457,1610,2609]),(43605,[1715,1630,2747,1473,2424,2589,1626,1770,992,2201,3392,1230,1934,1730,885,2377,1063,1598,3224,1610,3021,2374]),(47522,[3427,2370,2835,2156,913,1267,2456,2051,2487,1361,2397,1583,1039,2777,2819,2047,1043,2902,2692,2627,1890,2383]),(46224,[1911,2020,2124,872,2718,1695,1463,2693,2744,3002,1785,1489,1502,2637,3343,2260,1990,1117,938,2451,3341,2129]),(44175,[2744,2170,1779,2203,3175,1935,3612,2464,1488,2686,1464,1864,2597,832,2809,1055,766,1671,1980,1256,1600,2025]),(39713,[1225,2119,1463,2036,1171,2690,2979,2514,1528,501,2397,1522,912,752,2258,2550,2258,1673,761,2136,2231,2037]),(43228,[2392,1844,2805,1568,2158,2579,1521,2257,244,2215,2612,972,2020,1890,947,1905,1798,1926,2929,1409,3205,2032]),(40875,[1205,2655,1294,2386,1281,2623,2797,2469,1927,727,2240,1636,891,917,2016,2399,2435,1862,1200,1800,2418,1697])]
private def n3_1 : LNR := [(42969,[1681,2166,1535,1742,2183,1524,2298,2304,1975,1745,1911,1575,2237,2667,1591,1910,2320,1874,2176,1814,1609,2132]),(42037,[1188,1778,3004,1920,1688,3225,1538,946,2176,2045,1780,1736,2001,2401,2988,1106,2522,1834,1970,1168,768,2255]),(48245,[1359,1909,3030,2175,2394,1767,2456,2226,1624,2487,2683,3031,2618,2510,1763,2986,2016,3346,1003,1983,1614,1265]),(41763,[2341,1364,992,1461,2110,1536,1634,985,1424,2649,1481,2029,1263,1373,2585,2931,2938,2697,3136,2252,1564,1018]),(43143,[1129,1816,1794,2184,1064,1006,1852,1740,1511,2665,2063,2744,2231,1471,1843,429,2231,2369,1921,3165,2670,3245]),(42183,[2385,2472,2512,2984,2605,1577,2378,145,2370,1652,768,2597,1403,2235,800,2675,1751,1035,1374,1767,2347,2351]),(40034,[1463,2268,1399,2114,1298,2943,2961,2557,1765,750,2580,1667,672,893,1881,2127,2370,1779,790,2043,2129,1585]),(43622,[1868,1489,2570,1534,2486,2844,1613,1861,1115,2131,3408,1248,1727,1925,779,2133,1162,1789,3224,1594,2932,2190]),(48326,[3456,2363,2671,2121,1044,1501,2388,2186,2608,1487,2438,1711,954,3059,2585,1886,1157,3105,2763,2423,1932,2488]),(46151,[1998,1868,2079,970,2918,1755,1432,2675,2988,3077,1870,1493,1202,2765,3162,2019,2051,1309,941,2380,3283,1916]),(44580,[2858,2023,1488,2250,3097,2261,3486,2553,1722,2862,1462,1974,2457,1130,2591,985,708,2052,1883,1199,1705,1834]),(48131,[3093,2125,2485,2112,543,1371,2753,2127,3056,1352,2364,2078,1529,2817,2736,2262,1187,2757,2886,1818,2320,2360]),(44644,[1949,1865,2708,1487,2404,3012,1916,1801,884,2149,2890,1334,2078,2136,1029,1856,1285,1415,3198,2563,3132,1553])]
private def n3_2 : LNR := [(42892,[2025,1777,1440,1689,2070,1823,2307,2349,1642,1765,1655,1693,2252,2741,1671,1965,2356,2046,1950,1730,1753,2193]),(48148,[1344,2185,2497,2118,2412,2035,2166,2115,1823,2613,2778,3131,2504,2576,1720,3032,1673,3637,963,1727,1801,1298]),(45291,[2176,1550,2567,1962,1797,2625,1023,3793,2598,1389,651,3154,2126,1146,1449,2732,1823,1818,2748,2155,1608,2401]),(41560,[2153,1445,975,1513,2165,1264,1452,940,1506,2696,1901,1980,1189,1017,2603,2898,2969,2666,3288,2078,1619,1243]),(46526,[2840,1980,1365,2898,3083,2214,715,1375,2305,361,2344,1619,3670,1763,2718,1671,2215,2428,1470,2673,2658,2161]),(45020,[2790,2052,1895,2184,3090,1911,3667,2528,1767,2964,1816,1857,2747,771,2775,1201,704,1611,1945,1439,1395,1911]),(39702,[1320,2085,1324,1956,1295,2941,3064,2447,1758,502,2682,1888,635,886,2127,2185,2183,1601,876,2276,2092,1579]),(43160,[1861,1101,2896,1382,2261,2494,1783,1846,1136,2006,3630,1204,1995,1910,782,2217,1387,1343,3257,1551,2995,2123]),(48400,[3491,2283,2861,1789,885,1395,2651,2061,2586,1181,2364,1680,1187,3039,2919,2049,1020,3016,2890,2558,1929,2566]),(46768,[1881,1749,1911,1041,2670,1578,1532,2739,3289,3053,2174,1679,1377,2768,3183,2299,2033,1029,1025,2155,3417,2186]),(48920,[2018,2558,2170,1099,2657,2280,1927,2257,3102,3506,1907,936,1689,2580,2484,2554,2470,1296,1192,3100,2801,2337]),(48672,[3612,2758,2421,2610,1419,1482,2087,2322,2395,1594,2748,2168,681,2938,2418,1641,2067,2350,2747,2417,1369,2428])]
private def n3_3 : LNR := [(43751,[1814,1962,1375,1734,2180,1769,2347,2220,1982,1952,2034,1648,2223,2787,1591,2030,2247,1858,2226,1998,1513,2261]),(47816,[3031,2137,1019,2254,2614,2551,1181,1443,2581,826,2749,1888,3710,1735,2399,1724,2478,2625,1576,2347,2754,2194]),(43484,[2533,2641,2566,2713,2417,1735,2537,248,2264,1694,871,2737,1630,2391,1022,2631,1925,824,1562,1738,2375,2430]),(41484,[2197,1104,992,1304,2036,1648,1837,844,1650,2551,1238,2106,1341,1176,2734,3037,2886,2808,3232,2217,1806,740]),(47768,[3469,2334,2963,2244,996,1193,2389,2266,2451,1407,2411,1357,974,2739,2547,2085,1318,3178,2570,2478,1838,2561]),(45834,[1980,2293,1942,1073,2905,1800,1114,2817,2638,2990,1803,1617,1178,2847,3149,1972,1973,1349,1071,2237,3285,1801]),(43885,[2549,1815,1719,2664,3109,1778,3536,2563,1824,2700,1465,1881,2434,942,2798,1107,772,1599,1992,1198,1607,1833]),(39670,[1223,2259,1332,2105,1608,2943,2896,2566,1403,517,2387,1465,702,844,2057,2330,2310,1797,750,2397,1924,1855]),(41645,[1881,1175,2601,1916,2412,2544,1355,1962,702,1801,3269,1553,1588,2033,954,1857,1027,1465,3263,1409,3023,1855]),(40094,[1739,1577,1546,2062,1266,2290,2900,2502,1889,900,3047,2204,805,958,2068,2177,2664,910,792,2237,1755,1806]),(42360,[2866,2369,1949,2055,2663,1731,2701,2484,627,2439,1386,1973,2628,1073,2921,1281,1150,1649,1817,940,1319,2339])]
private def n3_4 : LNR := [(40986,[1517,2468,1466,1746,1829,1503,1769,2069,2035,1716,2095,1889,2286,2325,1764,2027,1549,1732,2106,1822,1513,1760]),(42746,[1403,1345,2466,2998,1226,3244,1374,1453,2257,2623,1868,1072,2186,2485,2503,1582,2522,1856,1871,1031,1018,2363]),(52227,[1437,2655,3010,2742,2141,1940,2719,2552,1450,2470,2496,3167,2807,2922,2512,2763,2705,2498,1887,2181,2170,1003]),(43774,[1053,2128,1704,2134,1553,1414,2088,1864,1882,2562,1621,2587,1954,1654,1483,392,2343,2789,2193,2533,2824,3019]),(47560,[2545,2150,1759,2530,2904,2192,1522,1332,3091,802,2515,1543,3454,1562,2210,1685,2510,2486,1990,2413,2644,1721]),(43929,[2728,2467,2210,2467,2432,2124,2360,495,1928,2225,1270,2603,1745,2416,890,2502,1846,887,1303,2758,1807,2466]),(45247,[2500,1986,2821,1745,2366,2129,949,3423,2545,1606,1439,3113,1799,1111,1451,2027,2566,1616,2635,2010,1124,2286]),(42408,[2031,1463,1398,1607,2220,1329,1887,1108,1323,2392,1255,1648,1612,1301,2847,2995,2873,2397,3171,2395,1693,1463]),(40432,[2675,1023,2891,1189,1509,2411,1836,2310,611,1936,2111,1179,2448,2458,776,1416,1527,1450,2407,2150,3257,862]),(49196,[3470,2919,2888,2046,927,1434,2611,2142,2701,1506,2308,1393,985,2835,2771,2149,1187,3054,2771,2693,1750,2656])]
private def n3_5 : LNR := [(41270,[1810,2440,1473,1648,1545,1579,1774,2170,1944,1989,1912,1671,2412,2355,1551,2262,1664,1935,1805,1854,1661,1816]),(52094,[1226,2426,2703,2835,2211,2045,2754,2689,1398,2499,2635,3112,2896,2851,2284,2948,2817,2329,1942,2145,2250,1099]),(41097,[2230,1309,1185,1371,1970,1439,1757,1073,1500,2302,1401,2118,1415,1320,2763,2760,2887,2635,2922,1612,1976,1152]),(43940,[812,1443,1745,2309,1428,1304,2329,1911,2096,2721,1707,2292,2188,1629,1439,857,2075,2689,1907,3151,2790,3118]),(46975,[2722,2526,1733,1959,2661,2367,1445,1328,3155,966,2515,1931,3506,1331,2109,1520,2504,2542,1770,2184,2584,1617]),(42290,[2616,1483,2050,2794,2221,1618,2414,563,2245,1845,1535,2951,1625,2457,1109,2648,1902,569,1324,2101,1938,2282]),(45257,[2329,2096,2864,1701,2337,2129,1056,3624,2289,1721,1048,2715,1954,1129,1307,2146,2646,1820,2436,1966,1261,2683]),(40817,[1379,2808,1221,1759,1351,3263,3061,2416,1474,373,2201,1882,556,1022,2411,2183,2233,1662,1129,2335,2250,1848]),(40463,[1903,1572,2758,2183,2456,2427,1428,2145,940,1964,2391,1312,1620,2156,1078,1043,1077,1227,3025,2723,2769,266])]
private def n3_6 : LNR := [(41636,[1779,2599,1629,1807,1514,1443,1659,2095,2060,1997,2143,1893,2351,1933,1869,2274,1400,1701,2035,2002,1712,1741]),(43395,[3066,2344,2080,2389,2153,2062,2315,498,2157,2018,1682,3275,1433,2631,884,2159,1965,902,1519,1758,1839,2266]),(44174,[2376,1426,3292,1480,2247,1715,1282,3460,2395,1536,1441,2472,2039,1108,1450,2281,2753,1477,2135,2312,1091,2406]),(42294,[2540,2081,1235,1273,2226,1684,1514,1205,674,2575,1435,1976,1384,1313,2606,2610,2957,2823,2904,1659,1860,1760]),(43430,[1207,1666,1775,2141,1080,1013,2326,1904,2336,2413,2162,2695,2013,1412,1596,469,2524,2511,2128,2242,2977,2840]),(48774,[2676,2519,1663,1823,2912,2808,1569,1270,2674,1357,2734,1399,3607,1517,1846,1934,2544,2468,1843,2892,2462,2257]),(46414,[1926,1821,1491,899,2781,2184,1098,2783,2884,3363,1958,1918,1115,3093,3235,2217,1738,1300,846,2071,3431,2262]),(45634,[2907,1640,1587,2730,3264,1935,3659,2645,2034,3130,2141,1641,2525,702,2574,1457,618,1758,2033,948,1408,2298])]
private def n3_7 : LNR := [(41649,[1555,2630,1488,1797,1781,1465,1777,2110,2127,1782,2036,1825,2314,2273,1839,2105,1637,1711,2179,1868,1542,1808]),(42748,[1658,1500,2535,2877,826,3208,1361,1543,2420,2932,1860,1135,2312,2295,2472,1552,2436,1713,1758,1303,1142,1910]),(53225,[1323,2627,2723,2808,2318,2170,2802,2573,1461,2441,2730,3157,2737,2869,2394,2979,2693,2615,2084,2095,2108,1518]),(53303,[1271,2784,2738,2779,2281,2167,2743,2550,1672,2494,2747,3120,2610,2734,2376,3114,2831,2605,2073,1939,2270,1405]),(42600,[1554,1542,2560,3020,1016,3185,1272,1527,2444,2865,1881,1105,2169,2313,2535,1518,2277,1786,1765,1281,1085,1900]),(44296,[1000,2044,1595,2346,1408,1226,1834,1822,1424,2796,2130,2974,1950,1428,1749,342,2206,2460,2265,3109,2479,3709]),(46943,[3109,1616,699,2798,2684,2592,956,1666,2397,712,2804,2098,3618,2121,2331,1726,2082,2672,1326,2371,2659,1906])]
private def n3_8 : LNR := [(41909,[1622,2533,1513,1639,1717,1522,1951,2139,2119,1906,2033,1717,2512,2233,1720,2234,1635,1707,2070,1860,1571,1956]),(42815,[1780,1766,2615,2625,832,3307,1242,1440,2249,2939,2040,1297,2250,2175,2570,1530,2422,1728,1655,1316,958,2079]),(53187,[1377,2456,2788,2669,2222,2051,2893,2582,1515,2555,2935,3131,2818,2704,2393,3117,2739,2431,2070,1928,2221,1592]),(53368,[1418,2726,2664,2599,2226,2340,2675,2573,1361,2604,2747,3230,2773,2747,2440,3137,2602,2718,1953,2035,2166,1634]),(40678,[2187,1390,1108,1738,2060,975,1496,1006,1408,2642,1462,1696,1225,1150,2523,3137,3033,2916,2854,1929,1668,1075]),(44272,[1165,2002,1475,1885,914,1410,2092,1783,2152,2910,2331,3238,2037,1374,1361,267,2463,2515,2122,2640,2819,3317])]
private def n3_9 : LNR := [(41487,[1611,2492,1475,1753,1721,1437,1760,2157,2074,1935,2044,1819,2370,2253,1717,2258,1551,1827,2037,1785,1561,1850]),(43012,[1754,1875,2687,2811,880,3184,1243,1555,2291,3019,1914,1005,2176,2046,2454,1681,2355,2037,1531,1250,1098,2166]),(52640,[1255,2635,2608,2931,2376,2181,2595,2497,1519,2442,2818,3341,2470,2807,2491,2969,2496,2660,2040,1885,2237,1387]),(45794,[1991,1253,2770,1934,2282,2521,997,3653,2652,1568,381,2831,2285,1137,1422,2933,1808,2064,2729,2408,1644,2531]),(41626,[2686,975,897,1060,1770,1581,1900,850,1537,2836,1580,2265,1428,1473,2439,2980,2933,2935,3012,1915,1780,794])]
private def n3_10 : LNR := [(41860,[1653,2543,1508,1568,1659,1535,1797,2055,2224,2025,2187,1879,2406,2045,1752,2355,1532,1774,2020,1777,1676,1890]),(43025,[1655,1738,2632,2978,995,3167,1210,1565,2269,3127,1985,977,2127,2060,2430,1742,2199,1958,1604,1478,977,2152]),(41670,[2385,2878,2690,2995,2572,1535,2169,114,2027,1626,619,2651,1381,2335,859,2497,1781,1151,1160,1712,2204,2329]),(45454,[2031,1222,2396,2023,1948,2725,1006,3866,2930,1496,359,3334,1965,1566,1444,2600,1604,2091,2748,2165,1657,2278])]
private def n3_11 : LNR := [(41693,[1619,2650,1362,1663,1695,1691,1717,2087,2069,1884,1955,1956,2331,2308,1787,2125,1521,1871,2139,1740,1680,1843]),(45612,[2706,1838,1446,2873,3152,1861,627,1504,2303,586,2805,1535,3559,1693,2326,1757,2304,2466,1314,2721,2433,1803]),(41885,[2635,2508,2681,2360,2274,1685,2380,0,2244,1890,633,2821,1764,2268,746,2585,1907,1273,970,1390,2642,2229])]
private def n3_12 : LNR := [(43560,[1769,1996,1676,1880,2461,1904,2328,2268,2458,1823,1913,1794,1902,2402,1493,1458,2413,2220,2220,1517,1778,1887]),(41938,[799,1213,3030,1957,1313,3082,1791,972,2168,1933,1985,1666,2768,2459,3081,1557,2024,1692,2044,1476,858,2070])]
private def n3_13 : LNR := [(43827,[1809,1931,1815,1827,2442,1843,2237,2292,1995,1966,1624,1303,2063,2576,1536,1802,2526,2301,1932,1995,1783,2229])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 22 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2010 88882200 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2010 88882200 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2010 88882200 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,3,4,6,7,8,10,11,12,13,15,20]
private def cSh4 : LNN := [[11,0,1,1,0,3,4,5,7,8,9,10,7,2],[0,11,0,1,1,2,3,4,11,7,8,9,8,3],[1,0,11,0,1,6,2,3,10,11,7,8,9,4],[1,1,0,11,0,5,6,2,9,10,11,7,10,5],[0,1,1,0,11,4,5,6,8,9,10,11,11,6],[3,2,6,5,4,11,0,1,6,2,3,4,11,8],[4,3,2,6,5,0,11,0,5,6,2,3,10,9],[5,4,3,2,6,1,0,11,4,5,6,2,9,10],[7,11,10,9,8,6,5,4,11,0,1,1,2,7],[8,7,11,10,9,2,6,5,0,11,0,1,6,11],[9,8,7,11,10,3,2,6,1,0,11,0,5,10],[10,9,8,7,11,4,3,2,1,1,0,11,4,9],[7,8,9,10,11,11,10,9,2,6,5,4,11,2],[2,3,4,5,6,8,9,10,7,11,10,9,2,11]]
private def cU4 : LU1 := [[(2,5,7,20000),(3,5,7,20000),(3,5,7,20000),(2,5,7,20000),(8,12,13,20000),(8,12,13,20000),(2,5,7,20000),(2,5,7,20000),(6,7,8,20000),(6,7,8,20000),(3,5,7,20000),(3,5,7,20000),(6,7,8,20000),(6,7,8,20000),(8,12,13,20000),(1,9,12,20000),(1,9,12,20000),(8,12,13,20000),(1,9,12,20000),(1,9,12,20000)],[(5,10,13,20000),(6,11,13,20000),(6,11,13,20000),(5,10,13,20000),(8,9,13,20000),(8,9,13,20000),(5,10,13,20000),(1,10,12,20000),(2,11,12,20000),(4,8,12,20000),(4,8,12,20000),(2,11,12,20000),(1,10,12,20000),(5,10,13,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(8,9,13,20000),(4,8,12,20000),(8,9,13,20000),(4,8,12,20000)],[(5,7,10,20000),(5,7,10,20000),(5,11,13,20000),(5,11,13,20000),(5,7,10,20000),(5,7,10,20000),(5,11,13,20000),(5,11,13,20000)],[(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000)],[(5,11,12,20000),(5,11,12,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(107013,[4400,3961,5398,4490,3450,3780,2959,3287,5008,4035,4203,3900,4637,4383,3575,5057,3718,4028,4061,3612,4589,4339,3332,3797,4631,4383]),(108044,[3775,5250,4497,1211,5541,4421,3413,4007,2465,3082,6469,3862,6254,4085,6939,3952,3874,4455,2392,3677,2731,3768,2931,4411,4502,6080]),(102757,[2366,5753,2620,4800,5190,6769,3239,3074,3279,3785,3882,3963,2997,3109,2298,3874,3125,2553,2715,4976,4699,5908,5294,2923,6150,3416]),(99964,[3403,4824,2619,3717,4939,6286,3453,3265,3091,2111,4220,4012,3144,3089,1685,3484,3293,2751,3166,4948,4156,6495,5211,2670,5591,4341]),(112098,[3016,6453,4833,1987,4589,4045,3836,3203,3190,4480,5571,3469,6237,3905,6318,4290,4344,4823,2698,6207,2622,4165,3448,4353,3762,6254]),(118723,[4173,2518,4471,6391,4460,6230,4922,5379,5710,4189,3695,5824,3213,6053,3656,3617,4642,5117,3269,4237,2351,5284,3626,5198,3169,7329]),(106273,[4848,7365,3578,3839,4646,3577,3895,6182,4383,4513,3796,4578,3335,5109,1687,4639,4216,5435,3147,4330,4530,3477,2469,4600,2084,2015]),(106897,[3298,3998,5747,2470,4025,3880,3949,4639,3526,3382,3030,5359,2910,4472,3068,5032,4702,3613,6955,5472,2575,851,5817,3647,5221,5259]),(103040,[6636,2714,4348,3228,4487,5451,2146,3707,3333,4364,1419,4422,2632,2149,6600,3467,4622,5903,5220,3816,3834,4777,3323,4058,3310,3074]),(109464,[6104,3098,5054,5299,2532,5231,5036,6425,3310,5530,5121,2628,5667,3100,3781,4081,4663,3725,2385,3432,2931,3124,6149,3168,4648,3242]),(115450,[4806,2857,5478,5775,7293,2302,5098,4066,3672,4154,3514,4900,5260,3633,4390,3794,4642,2779,3619,7063,5710,4243,3372,5652,4908,2470]),(120853,[5209,4327,4061,4134,4537,4847,5471,4410,5764,2520,4527,2978,3775,6992,6877,5357,4684,4320,4836,5352,6410,4494,5901,1929,3397,3744]),(104801,[5196,4177,2904,4794,2138,4363,2577,4138,4812,3961,1765,4513,3654,420,6665,2047,5346,7044,5234,4326,4285,4366,3277,3571,5021,4207]),(103588,[3116,2835,2514,4068,2940,4500,5020,2254,2663,4689,4238,4302,5660,3398,3272,4692,1719,6388,4405,3186,5718,3295,5825,6139,2635,4117])]
private def n4_1 : LNR := [(101701,[2820,4103,4745,3875,3938,3856,3187,4293,4356,3928,3513,2983,4573,4110,3525,4303,2993,4454,4877,4180,3901,3960,3972,3477,4040,3739]),(111652,[4057,6966,5836,2677,4035,4933,4068,2538,2619,5006,6558,4192,5027,3822,5895,4223,3149,4939,2696,5410,2547,4367,2603,4676,3317,5496]),(103073,[3147,5117,2912,4482,4550,6597,3995,2913,3578,3489,3122,4501,3832,2365,2604,3007,4754,827,3502,5499,4945,5738,5889,2317,3683,5708]),(100675,[3427,5078,2655,3716,3677,5347,3044,2753,2626,3561,3567,5209,2970,3198,2105,3802,4355,2647,2162,4911,4451,7164,6040,2533,5451,4226]),(110514,[3351,2459,2873,3634,4946,3769,4012,2498,5018,3825,5388,2967,3601,3630,3950,5895,3907,6494,2889,4061,6861,2718,5648,7114,3917,5089]),(117072,[4454,2638,4623,7136,5738,5685,4956,4616,5646,3872,4009,5821,4444,5553,2670,4196,3874,6229,3730,4851,2711,3740,2627,2607,3921,6725]),(107555,[6046,6721,3030,3408,4575,4133,3250,4886,4284,6456,1713,4583,4878,6040,2152,5087,5650,3548,3109,4525,3636,3085,3469,4651,2390,2250]),(94214,[2584,1302,3126,2679,1877,3662,5341,4304,4464,4529,6144,3397,2390,4593,4251,1827,5579,2276,4085,4484,4625,4128,1949,4923,3002,2693]),(106872,[5869,4106,3453,5061,3516,5056,2977,3821,4684,3489,1484,3749,3411,1231,7265,1835,5175,6284,5634,3732,3912,4697,3266,4373,4699,4093]),(108494,[5484,3479,5023,6252,2522,3938,4793,5887,3147,5539,5204,1713,5660,3888,4333,3673,5029,4114,1603,2186,4050,2646,6407,2591,5663,3670]),(113564,[5001,3134,6151,5186,6109,1886,5084,4099,2610,3329,3085,5377,5931,4418,4394,2695,2940,3157,4297,6113,4619,5830,4316,6501,4857,2445]),(109733,[6367,3563,5776,5763,3450,4425,5837,6403,3569,5550,5092,1105,4961,1884,3533,4686,5423,3966,2263,3112,3557,2613,5897,2209,5157,3572]),(119912,[2667,2417,4072,5620,5034,5305,5779,6171,5449,6130,3385,6530,4114,5738,3009,4270,3804,6642,3600,4086,2961,5720,3057,3008,4561,6783])]
private def n4_2 : LNR := [(105200,[3134,3944,4776,4774,2865,4117,3033,4273,4087,3920,3837,3322,4667,4443,4096,5014,4349,3826,4706,4057,4564,4502,3571,3699,3408,4216]),(114070,[3523,6378,3852,1954,4420,4957,4307,4084,2198,4922,6071,3020,6490,4270,6475,4124,4174,5106,3250,4944,3214,4225,2776,4586,4668,6082]),(105916,[3609,5141,3081,4098,4844,6577,3712,2846,3582,2944,3956,3986,2807,3118,2318,4308,5413,1904,3100,5018,4271,6438,5622,3436,5472,4315]),(105088,[4902,4647,2320,6511,6060,2059,4910,3257,4051,3722,5412,4415,2991,3316,4357,6169,3433,2953,6481,2094,2659,3246,3122,2993,4219,4789]),(107362,[3512,3136,2266,4164,3488,4320,4876,1582,3849,4969,3380,4474,5051,3061,3495,4730,4184,6131,4198,4124,5268,3065,6719,6528,2005,4787]),(119234,[4222,2446,3896,6067,4495,5625,3806,6048,5905,4619,3948,5499,4391,6185,3254,3088,3776,5706,3349,4300,2677,5275,3455,5008,4666,7528]),(117057,[5837,3936,3687,2817,4826,4422,4705,4040,7212,3122,4455,3822,5368,6019,6195,4612,2614,3703,4837,5187,6411,4015,5630,1523,4296,3766]),(91827,[2730,1908,3546,2700,3312,3122,5508,2111,4294,5020,4546,3451,2478,6089,4305,1472,5172,3325,3376,2949,3039,4059,2825,3627,4091,2772]),(103975,[5485,2743,3088,3543,4194,5966,2988,5033,4178,3395,2414,3339,2785,1372,6306,4638,4477,6741,4913,4484,2938,4614,2988,4276,5109,1968]),(105062,[6355,3280,6499,4956,2925,3956,4518,5894,3743,5170,5437,3130,4438,2307,3652,3530,4891,3274,1600,2918,3010,2621,6711,2425,3660,4162]),(111561,[4896,3290,5517,5919,6092,1200,4491,3525,2396,3409,2925,4526,7086,4430,3895,2173,3414,3022,5139,5835,4268,5533,4327,5901,4809,3543]),(105288,[5723,7390,2875,3042,4219,2690,4218,6740,4942,3883,3159,3697,4037,4490,1291,3477,4828,5104,3343,4493,4885,3874,2966,4649,1874,3399])]
private def n4_3 : LNR := [(105928,[3745,4150,5210,4363,3088,4504,3335,3921,5013,3166,3983,3780,4761,4284,4189,4996,4239,3373,4071,3203,4259,4259,3328,4429,4190,4089]),(113580,[3043,5890,5601,2557,5099,4854,4286,3102,2713,4942,6550,3067,4478,3609,6333,4712,4500,4954,3419,5975,2726,4626,2703,4805,3171,5865]),(110027,[2505,4518,5892,3535,3323,4668,3333,5690,2197,4498,3669,5015,2074,5484,4102,4818,4189,3655,6926,5233,4119,868,5668,3959,5730,4359]),(106402,[4477,4440,771,5022,4726,1697,4061,4528,4387,4927,4966,4686,3401,3423,5342,6449,3321,2271,5165,2743,3067,4521,3791,4442,4708,5070]),(107250,[3198,2711,2879,3750,4330,4486,4917,1910,4215,3865,4047,4236,4045,3713,3530,5397,4289,6228,2774,3577,5570,2730,6459,7145,2784,4465]),(113096,[4640,3062,5590,5925,6469,1906,4644,3919,2288,2825,3639,5034,5891,4919,4407,3471,4575,3322,4012,5651,5077,4787,3659,5524,5401,2459]),(120915,[5797,4487,4210,3300,4238,4252,4538,4219,6194,3253,5320,4181,3785,6771,6311,4744,4281,4621,4960,5253,5646,5473,6292,2587,3144,3058]),(91124,[3662,1886,3662,2293,2770,3316,5618,2764,4439,5259,4719,3928,2337,5316,3875,1666,2889,3065,3244,3881,3700,3523,2107,3581,4557,3067]),(103782,[5441,3136,3643,3876,3497,4266,2568,4115,4309,4819,1166,4203,3028,1051,6444,4057,5173,5811,4318,5212,4544,4467,3145,3617,4701,3175]),(125845,[5945,4067,3584,3520,4981,5525,4092,3796,6499,3955,5809,4605,5609,6541,5535,4335,4990,4958,6907,4500,5112,5538,5999,2556,3995,2892]),(111128,[5241,4438,4994,2262,2624,4331,4226,4810,3059,3540,3824,5946,3652,4104,2775,4344,5178,3489,7317,5159,2882,1578,5387,4794,5809,5365])]
private def n4_4 : LNR := [(104103,[3655,4117,5078,4886,3151,3921,3355,3547,4166,3472,3550,3462,4450,4507,4011,4885,4392,3925,4543,3629,4648,4091,3302,3216,3638,4506]),(105271,[5861,7496,3610,3956,4937,3450,2245,5474,4006,5811,2857,4475,4071,5525,2319,3044,3492,4680,3473,3886,4717,3534,2942,4740,2439,2231]),(110237,[3433,4101,6074,2574,4228,4254,3843,5362,3323,3494,3951,5184,2173,5127,3486,4900,4084,3405,6320,5057,3684,846,5521,4898,6142,4773]),(106311,[4953,4278,1264,5902,4756,1935,4554,4670,3770,4650,5256,4687,2604,3535,5542,6570,3784,2100,5576,3287,2260,4545,4180,4060,2843,4750]),(110202,[6141,3478,5742,5330,2920,4391,4495,5970,3271,6061,6014,1762,5341,2827,3580,3439,4349,4360,2909,2335,3646,3560,6231,3356,4992,3702]),(113090,[4510,3035,5696,5680,6580,1548,5504,4412,3122,3096,3470,4526,6129,3828,3805,3576,3389,3281,4263,6429,5490,4941,3515,5188,5042,3035]),(119232,[5416,5163,4477,3805,5404,5309,4826,3103,6559,2922,5044,4373,4513,6665,6695,3284,3681,4465,5196,4248,5144,4051,6712,2031,3316,2830]),(92417,[3582,1414,2940,2508,3158,3453,5925,3007,3875,5281,3868,3643,2591,6504,4503,1925,5024,2961,2827,3222,3284,3820,2097,3792,4642,2571]),(92548,[2963,1785,2761,2337,2213,3792,5319,4864,5256,4284,6258,3631,3113,4054,2962,1315,4673,2286,3781,5079,4909,3122,1283,4254,3263,2991]),(106537,[3502,5484,1340,6558,3511,2146,4805,4460,4782,4234,5742,5304,3078,2890,5619,6519,2918,2772,4822,3279,2332,3730,4148,4166,4446,3950])]
private def n4_5 : LNR := [(102697,[3642,4182,4633,3946,3010,2732,3713,3520,4646,3673,3111,4065,4262,4119,3617,4651,4281,4528,3603,4328,3785,4515,4151,3168,4191,4625]),(114492,[4026,6482,4081,2165,3983,4746,4358,3493,2017,3904,5987,2753,7349,5104,5848,3636,4995,5291,4425,4414,2594,4425,2776,4476,4719,6445]),(97421,[3421,4166,2285,3581,5154,6803,2827,3867,1989,2565,4226,2358,3416,3007,1617,4152,2760,2607,3806,5514,3974,7046,4896,2843,5134,3407]),(106452,[4192,5303,965,6784,3925,2113,4820,4612,4255,4159,5926,6030,2723,3204,5474,6245,3250,2939,4087,2786,2767,3751,4101,3773,4832,3436]),(109947,[2042,3768,2980,3563,4774,4142,5588,2720,4749,4761,3450,3416,5106,3896,3869,4807,3375,5905,3580,2875,6126,2881,6966,7021,2860,4727]),(122805,[4084,2250,3879,5251,5251,5641,4637,6016,5545,5789,3828,6131,4736,6746,2451,4253,4008,6279,4471,3537,2465,6461,3447,4478,4704,6467]),(105702,[5682,6565,2326,2869,4358,3472,3408,6543,5725,4486,3459,3255,4424,4297,1420,3447,5231,4181,4446,5183,4257,3673,2737,5783,1666,2809]),(92734,[2774,2344,4212,1938,4036,3569,6600,2465,4674,5639,4366,3339,2522,5851,4480,1220,3996,2097,2885,3121,4193,2832,2083,3812,5657,2029]),(106209,[5478,2917,6441,5317,4063,4484,3573,6387,4010,5057,5461,1687,5790,2436,4241,3072,4825,3015,1783,2248,3041,3239,6989,2827,4140,3688])]
private def n4_6 : LNR := [(107553,[3791,4422,5297,4579,3200,4416,3545,3592,5142,4218,3565,3283,4424,4076,3706,4748,4053,3392,4684,3587,4510,4668,3429,4662,4074,4490]),(112548,[4167,5816,5255,1725,5510,4550,3294,3246,1790,5173,5847,3594,5397,4716,5994,3865,4034,5012,3804,3749,3836,4596,2667,4421,4039,6451]),(106527,[2852,3835,5317,1981,3165,3031,3708,5732,3277,3424,3065,4570,3348,4683,3064,5194,3881,4698,6477,5312,2594,2235,5846,4188,6378,4672]),(107786,[3981,4801,1484,5123,5578,1768,3925,4277,4997,5149,5502,5017,3700,3109,5011,6217,3962,2332,5477,2159,2410,4468,4266,4131,4765,4177]),(105855,[3930,2949,2850,4246,3973,5028,5164,2263,3386,3844,4625,3818,4229,2957,3005,4563,3553,6013,4205,3340,5427,2476,6122,7183,1990,4716]),(117570,[3166,2283,3959,6473,5325,5887,3323,5979,5637,5696,4503,5749,3976,5390,3153,2719,3989,5624,4136,4780,3652,4377,3381,3526,3814,7073]),(124717,[6151,4409,5072,2792,4346,3647,5034,3431,7109,3869,6482,4672,3650,5541,5286,4735,4396,5324,5247,4426,5568,6559,6372,2802,4509,3288]),(114900,[5340,3276,6037,6360,6017,1434,4324,4024,2320,3362,3925,4711,4681,4363,4387,2611,4751,3487,4141,5667,5093,5874,4123,6546,4612,3434])]
private def n4_7 : LNR := [(109173,[3590,4337,5276,4490,3585,4810,4371,3897,4991,4241,3764,3371,3998,4293,4200,5140,3702,3421,4808,3466,4710,4450,3139,4846,4286,3991]),(105696,[4424,7358,3284,3661,5109,3697,4035,6233,4909,4234,3305,3524,4245,4661,1851,4255,5477,5570,3544,4111,3944,3152,2756,4219,1956,2182]),(108120,[3641,4502,5646,2073,2973,2613,4108,5782,3463,3607,3524,5168,2409,4023,2726,4245,4271,4012,6533,5181,3905,1866,5712,4535,6234,5368]),(106946,[3777,4911,2006,6501,5392,1620,3834,3454,4509,5326,5558,5564,3404,3319,5216,5404,4207,2777,5570,2072,2571,4309,4130,3447,3841,4227]),(107864,[3889,2249,1695,4164,3789,4954,4960,2725,3270,4115,4523,3625,5662,4028,3371,4966,3547,6265,3936,3285,6218,2281,5510,6928,3364,4545]),(113236,[5432,4095,5948,5570,5447,2391,6104,4150,3039,1305,2998,6420,5940,4181,4520,3701,3574,3576,3349,5722,5131,4221,3177,5109,4701,3435]),(121702,[5488,4486,4158,3545,4645,5278,3367,4001,6295,3495,6030,4913,4199,6933,6114,4241,3104,5172,5093,4634,5393,4962,6435,3023,4663,2035])]
private def n4_8 : LNR := [(107804,[3931,4528,5352,4662,3010,4577,4534,3665,4706,3181,3469,3880,4316,4682,4324,4900,3960,3798,4039,3205,3735,4751,3788,4727,3813,4271]),(114096,[2878,5975,5202,2275,4262,4251,4812,3880,2322,5748,5679,4494,5918,3818,6294,4705,3901,5471,3020,5469,3213,4617,2445,3469,3625,6353]),(102451,[3186,4805,3282,2910,5646,6034,4061,4175,2765,2903,2993,4665,3159,2681,2505,3725,4783,2035,3013,3353,5544,6615,5467,2646,4510,4990]),(107663,[2937,5734,2834,3717,4219,5962,4762,3878,2510,3531,3488,4726,3504,3321,2043,3672,4643,3033,3928,4083,5644,7230,5203,2662,6283,4116]),(104518,[3185,2498,3068,3789,3995,3999,4278,1281,3687,5225,4335,4921,5664,3184,3073,4849,2663,5789,3614,3394,5552,3174,6487,6229,2217,4368]),(104846,[4592,4451,3368,4289,4077,4731,2541,3442,5048,4874,737,3775,3742,1521,7490,1805,4896,5515,5221,4007,3688,4289,3568,4565,5238,3376])]
private def n4_9 : LNR := [(107739,[3740,4106,5158,4259,3157,4128,3425,3855,5110,3664,3709,4048,4434,4181,3952,5529,4709,3838,3483,3625,4623,4580,3330,4385,4591,4120]),(114234,[4369,5465,5410,1524,5086,4617,5288,3436,2450,5081,5684,2804,5641,3488,5952,5301,4241,3749,4511,5312,3236,4697,2367,4317,3558,6650]),(103337,[3826,5611,3014,3950,4660,6718,4882,3205,2135,3117,4066,4897,2736,2447,2450,3668,3680,2162,3798,3357,6217,5834,4461,2764,5211,4471]),(104159,[2996,3940,1675,5402,5974,2059,2179,5588,4050,3157,6603,5584,3165,3717,6297,5369,4266,2642,3567,2124,2734,3898,4476,4574,3951,4172]),(94824,[1793,2108,3317,2951,2576,3833,5463,3809,4066,4598,5668,3864,3458,4946,4110,1644,6120,3094,4792,3829,3963,3829,2334,3762,3309,1588])]
private def n4_10 : LNR := [(108952,[3840,4735,5184,4499,3464,4202,3739,4051,5163,3380,3965,3868,4305,4172,4302,4161,4178,3729,4263,3123,4646,4496,3402,5253,4548,4284]),(113766,[2029,6304,5625,2528,5459,4841,5553,4235,2345,5393,5650,2979,4948,3416,6576,4553,3727,5219,4123,4930,3435,4082,2634,4130,3387,5665]),(107605,[3268,3730,5299,3111,2485,4014,2509,5538,2905,4012,3128,4932,3271,5188,3206,5561,3901,3167,6865,5570,4736,1265,5587,3274,5838,5245]),(122097,[5035,4784,4731,3479,3843,3508,4415,3665,7164,3674,6113,4238,3719,5842,5798,4585,4035,5597,4706,5841,6403,5018,6395,1923,4087,3499])]
private def n4_11 : LNR := [(106931,[3468,4287,4907,4077,3838,4443,4318,4161,5666,3431,3515,4378,5034,3949,4109,4805,3542,4013,3955,2809,3950,4269,3557,4221,4417,3812]),(102633,[5760,8330,3920,4237,3967,3588,2093,4613,3936,4756,3552,3634,3724,6211,2320,3168,3465,5385,2912,4078,3984,3551,2855,4427,1955,2212]),(109476,[5306,3434,6108,6790,7418,1894,4976,2079,3696,2559,3948,4547,4908,3517,2837,3516,3434,4596,4357,6317,3901,4014,2995,4065,4806,3458])]
private def n4_12 : LNR := [(112694,[3563,4662,5024,4907,3521,5245,4674,4323,4345,4506,4002,4242,3585,4131,4542,4416,4652,3463,4668,3953,3836,4847,4303,5669,3685,3930]),(100714,[5022,1877,3112,2980,4221,4497,5010,2943,1364,4467,2781,3828,3645,4440,3889,5353,2344,6324,4200,2642,5451,3370,5577,5849,1183,4345])]
private def n4_13 : LNR := [(108244,[4250,4008,4835,4690,3918,4860,3290,4002,4773,4234,4220,4268,3750,4184,4007,4577,3909,3188,4124,3590,5698,3578,3001,4444,4112,4734])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 9437184 4165 451027850 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 9437184 4165 451027850 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 9437184 4165 451027850 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,2,3,5,6,7,8,9,12,13,15,16,20]
private def cB5 : List Nat := [0,0,0,0,0,0,0,0,135,0,175,175]
private def cA5 : List Nat := [0,0,0,0,0,0,0,0,2,0,2,2]
private def cWK5 : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,41350,40000,41750,41750]
private def cBK5 : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,17500,20000,17500,17500]
private def cSh5 : LNN := [[11,0,1,1,2,3,4,5,6,9,10,7,11,2],[0,11,0,1,6,2,3,4,5,8,9,8,7,3],[1,0,11,0,5,6,2,3,4,7,8,9,8,4],[1,1,0,11,4,5,6,2,3,11,7,10,9,5],[2,6,5,4,11,0,1,1,0,4,5,7,8,7],[3,2,6,5,0,11,0,1,1,3,4,11,7,8],[4,3,2,6,1,0,11,0,1,2,3,10,11,9],[5,4,3,2,1,1,0,11,0,6,2,9,10,10],[6,5,4,3,0,1,1,0,11,5,6,8,9,11],[9,8,7,11,4,3,2,6,5,11,0,5,6,10],[10,9,8,7,5,4,3,2,6,0,11,4,5,9],[7,8,9,10,7,11,10,9,8,5,4,11,0,2],[11,7,8,9,8,7,11,10,9,6,5,0,11,6],[2,3,4,5,7,8,9,10,11,10,9,2,6,11]]
private def cU5 : LU1 := [[(4,11,13,20000),(4,11,13,20000),(6,10,11,20000),(6,10,11,20000),(4,11,13,20000),(3,10,11,20000),(5,11,12,20000),(5,11,12,20000),(3,10,11,20000),(4,11,13,20000),(6,10,11,10000),(3,10,11,10000),(3,10,11,10000),(6,10,11,10000),(5,11,12,10000),(6,12,12,10000),(5,11,12,10000),(6,12,12,10000)],[(5,11,13,20000),(5,11,13,20000),(5,9,13,20000),(6,10,13,20000),(6,10,13,20000),(5,9,13,20000),(5,11,13,10000),(5,9,13,10000),(5,11,13,10000),(5,9,13,10000),(6,10,13,20000),(6,10,13,20000)],[],[(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000)],[],[(6,11,12,20000),(6,11,12,20000),(8,11,13,10000),(8,11,13,10000),(6,11,12,10000),(6,11,12,10000),(8,11,13,10000),(8,11,13,10000)],[(7,11,12,20000),(7,11,12,20000),(7,11,12,10000),(7,11,12,10000)],[(9,12,13,20000),(9,12,13,20000),(9,12,13,10000),(9,12,13,10000)],[],[],[],[],[],[]]
private def n5_0 : LNR := [(761267,[17890,17711,19961,19249,21576,18442,21393,16092,16253,16717,18071,14133,19180,20084,17004,19635,18576,19617,16215,22735,24993,18583,22139,21140,16895,23646,19736,19759,21310,16871,22612,16282,19250,19850,19327,18788,14303,14573,19292,21384]),(745634,[19877,13610,20601,29856,19455,12126,28581,29534,9376,20195,24173,19805,18948,19713,12045,18402,18852,23187,25117,10614,19755,14538,12400,14822,9623,18897,23848,18987,18704,16950,9549,21099,25792,15036,9581,13940,19794,20097,24601,23554]),(844189,[18884,20925,17298,9756,23010,11955,22622,18467,22271,16608,26502,21258,25865,18857,17686,24412,14076,28816,19027,25104,22556,17328,23257,18870,28117,11836,29401,16157,16579,27598,21021,23741,25136,28334,16207,22011,17205,26369,34790,14277]),(828812,[14408,26604,20725,11988,20079,15134,21206,22086,23544,19909,21859,17436,26717,19363,12779,28970,19608,22773,16866,24275,19728,20505,27949,21828,24310,12350,17881,15608,16009,25307,17441,20846,19865,31948,14305,16617,14592,34158,30427,20809]),(744356,[18062,24582,14498,27079,26048,11948,18756,11137,21035,21666,20586,17972,25027,9885,13506,20135,26739,26302,19917,17818,15080,24931,22679,12645,28123,15625,15977,8683,22825,21814,18056,25918,16661,2268,21694,20612,14990,13976,11225,17876]),(747968,[13145,18975,24941,13158,17344,22449,17841,22426,26428,17864,21384,25015,25497,20277,25619,15671,14831,22536,2121,15110,15531,19313,16554,18302,11871,21504,18835,17203,23203,17591,25528,23157,11679,11447,23211,4767,26290,17058,24725,17567]),(737754,[21803,19584,16041,10969,11469,25636,18791,20459,19248,28609,18220,9891,23673,16676,20641,18830,19350,9527,25611,8757,23854,11351,20870,21061,28619,25291,18391,16947,24010,13564,10927,8857,16168,14756,30073,10426,20507,22879,22138,13280]),(769343,[16063,16011,15420,18880,11724,23557,12837,26252,21346,29080,23975,22022,10971,23918,19737,10688,14600,21830,21091,18378,21838,29005,18423,22693,28999,24361,17111,17672,6017,17266,30688,22683,19450,17226,12238,20834,9681,20323,11187,23268]),(733025,[11124,15577,19335,15765,31009,27309,9886,20881,13769,16045,16780,14296,13278,13728,18152,18972,13242,23829,15128,5560,14863,22373,21438,23519,14079,7077,18657,28799,24454,20290,13845,19326,23532,21749,22540,30196,22036,17736,14696,18155]),(751487,[19130,21505,28986,20845,20576,17408,7891,11973,13410,13092,16361,28203,11604,13151,11162,16825,15103,10654,32006,23260,15199,23763,13503,17812,24075,22043,10679,19992,26915,22484,26205,16595,21911,22721,13832,15367,27000,15600,22645,20001]),(743092,[19919,30353,11277,19051,13329,28742,21336,22750,14215,14161,21122,26941,19170,14396,23369,17608,29394,14775,14462,23196,14673,12174,22769,13138,15315,12693,14522,10509,16019,14162,21028,12670,31038,30008,19563,21836,20540,9934,13502,17433]),(745714,[26273,24972,9332,15892,13110,16232,11949,12512,17511,17639,12879,14538,15560,20579,22204,17353,18339,23597,24675,25230,20129,17168,11821,21748,6060,20229,29675,19588,16908,28675,14255,21184,9338,23840,18548,16791,24187,26794,7094,31306]),(789632,[22468,6738,20318,32145,27497,24251,18184,16271,20594,21334,12024,17785,13521,31000,26422,23526,19904,13107,17874,29303,10906,18880,17458,17886,22253,13402,23041,19702,12454,22597,18949,12716,23944,16691,25833,17095,19644,23318,23962,14635]),(739766,[18103,20935,18097,31252,23963,11651,25724,11243,28747,19682,18541,17418,21402,11656,14215,13349,20850,18857,15887,18836,19749,11779,23204,17080,28879,19721,12487,10430,18767,27738,13223,30089,11579,11579,19240,24212,17969,16948,8775,15910])]
private def n5_1 : LNR := [(760148,[18598,15284,18677,16715,18401,14636,21524,22365,19238,16653,20649,14495,18519,21596,16723,16889,19324,17760,16869,24703,23235,20845,21568,18087,19133,18337,16446,19790,20636,19503,22162,14321,18761,18713,20529,20864,20511,15177,19508,22404]),(723335,[20172,21066,23594,28269,18656,8451,25695,33529,13034,19315,22294,16950,15794,20913,16461,16531,24961,15162,21657,14140,18331,17342,18458,13725,9254,15829,20913,16620,15670,11727,9848,23201,17625,18309,5765,10622,18076,26487,20779,18110]),(833601,[13879,21990,20765,15120,20833,15177,14777,20154,25448,23249,17541,25411,22088,17451,16447,23099,16452,24903,17434,26050,25973,13381,27643,24093,25306,14629,25405,14974,19445,24902,15899,19078,21292,28738,13989,22984,15076,28901,35249,18376]),(755751,[21339,20026,17612,17250,27170,23441,13310,21882,20817,11380,19986,9692,11765,17708,15035,23356,15612,28257,12073,9374,9807,17796,19427,14991,17376,12803,17528,34087,27054,17028,17343,24834,15372,22852,22322,26970,24113,21271,18121,17571]),(716229,[17560,21232,22237,27300,16401,14494,21684,9712,19150,22643,9359,16105,26714,11733,15914,16066,17759,27368,19341,14101,22288,19975,23777,6503,33742,13893,18384,12407,22952,22492,17232,18794,14582,11650,19829,18226,13789,14390,8779,15672]),(755565,[7220,16570,12042,16812,14775,24417,21658,21907,21444,26099,14055,30839,21875,18163,22945,11662,14466,19327,6355,18526,23069,27794,19731,15501,14324,28534,24222,21387,22505,19711,18991,24123,12979,23555,16098,8685,23967,13778,20917,14537]),(758613,[20437,17069,9719,9891,25295,26677,18421,19083,21018,22873,19000,9638,20603,14630,22734,18275,22931,11159,30637,12392,24098,13902,27819,27355,22346,24393,18931,21206,23543,21846,14406,12894,24475,13344,21149,8854,16626,18963,19424,10557]),(797763,[22959,17174,15258,24761,18291,23345,15072,25323,23103,21926,30127,17432,12250,17525,22768,17917,21403,29312,22107,17365,13452,34236,14205,27389,24822,20732,14783,14804,8713,14661,28694,17204,19119,16206,18164,18701,9800,24415,18471,23774]),(807995,[26185,21602,25324,11742,17831,11653,31569,8128,25355,25798,20797,26052,19470,21725,23839,15335,25023,20771,24548,18683,14670,23943,16303,26988,9632,16887,14144,31483,22949,17968,16878,22571,22977,20680,24642,25141,15328,14361,16790,12230]),(745707,[20559,22179,26367,18271,21084,19320,12607,8887,3143,13130,23365,28031,15910,9331,13015,24297,10922,7980,23708,26641,13693,27500,19657,23756,24141,23726,12252,20967,24596,17253,22074,18690,17889,14175,11814,17965,26228,20658,21130,18796]),(826203,[23470,21298,32198,11692,4075,14698,25796,15793,24962,21041,18968,23505,24734,24331,19571,20763,28055,17863,25377,16077,10043,24324,22386,25387,15426,21439,22047,27549,19189,17234,17446,24712,25128,18060,23552,28074,16882,14051,21231,17776]),(754024,[23581,19825,18338,16218,15329,21324,10017,15225,25823,15388,21177,15864,18928,21497,27337,16054,13793,17945,27675,26588,19464,12475,11532,16881,4909,25122,25549,9310,22262,23623,14303,18636,11390,19228,21286,25183,19487,26609,10951,27898]),(736602,[2949,18760,14549,18717,11946,24020,18188,16819,22239,17559,19964,25315,25889,18150,25864,14052,16764,19700,8116,16095,19363,19798,16692,19329,10400,21277,21856,24380,17721,23452,26969,25325,10857,12801,18813,5669,28670,13797,26084,17694])]
private def n5_2 : LNR := [(780859,[18140,17580,20036,19783,18395,18675,18806,21256,22118,16478,15367,19352,18782,20951,15698,18597,22905,16085,16075,20195,24668,22137,17212,18743,21589,20181,23393,22281,21125,21107,18442,16891,21013,19745,18495,18934,18870,14929,20134,25696]),(698537,[18477,11562,17153,28210,18499,6043,22337,26624,14219,12992,16710,19220,18836,23079,18864,9966,18172,17453,23712,13433,20382,13635,15865,19906,9401,22760,25089,15124,21135,9449,14690,20169,22715,17896,7168,13830,14538,26732,20475,12017]),(767078,[27434,14994,26221,20453,7603,25017,13791,24245,21637,23634,16662,13436,12962,15855,21290,11937,16329,33521,16663,16200,20437,28538,18302,22042,28855,22716,14912,17384,5239,17642,24599,17754,16026,18554,17564,17297,13309,25421,20260,20343]),(755430,[7441,18176,18154,17228,27282,20114,9645,28078,20642,22896,17680,16798,10938,17499,14760,15661,12295,25080,22959,17540,13236,17876,25612,16844,17795,15161,20222,33846,20931,12872,14490,21413,16411,27371,28846,25020,21459,14024,15383,15752]),(729902,[9980,18537,20013,21056,29343,18965,22985,5701,18665,17156,18515,16518,23303,14987,11796,11554,24195,26221,21225,16897,21940,17227,19991,18820,23328,22528,15846,10882,20332,27887,15560,29197,22861,11122,20516,19236,11231,12999,6239,14548]),(753865,[13806,17523,13403,21056,22342,17864,15547,18461,20137,20572,24779,23411,24853,16612,26629,14831,17628,19150,6675,15239,17040,30773,20869,21197,6603,22488,13302,12667,23212,21233,21989,21104,14220,17417,24242,10379,23802,12625,28680,19505]),(772425,[27944,20493,15028,13660,21060,26553,17229,18839,23751,28525,24404,14428,22037,15478,13146,26848,21648,16303,19892,10903,20082,9616,22308,19433,22450,28898,19350,24943,21645,17084,14963,9879,21495,14784,22294,4397,18930,24272,21070,16363]),(746873,[23440,26983,18909,15903,14914,18171,12058,10224,17821,23516,22344,8675,14723,19100,23746,21719,14152,17164,24036,25196,20441,13819,18283,16343,5830,21591,25466,12278,17534,22408,12749,18699,12624,18375,18405,28302,22238,19744,14479,34471]),(814927,[25086,26151,25582,13285,10608,10659,33473,16073,24719,23837,14814,24505,17172,24720,23814,22142,22739,22895,20104,16057,11299,22831,23438,24493,15506,19690,17057,28518,31189,14860,22957,17446,18427,13152,19754,27750,12908,19715,18380,17122]),(765158,[24517,18649,28789,15778,22658,19061,13344,11186,5759,9060,17414,29287,17327,11665,21604,26031,13477,8090,29559,21196,25126,25273,19375,20208,27515,21717,16256,18164,21534,11954,25332,21232,12327,20429,18002,16032,24368,20862,15330,19671]),(854603,[21748,24116,25372,21573,9911,17704,34389,13845,24807,24195,27626,30333,24597,30814,23587,23674,20374,19558,25721,13553,20370,25331,15538,26400,12921,17321,13641,28888,22215,18052,18698,16835,18993,20990,23621,26497,20890,17834,13823,18248]),(742503,[21975,18552,11044,7506,17938,23631,17685,19641,21741,25485,25309,4183,25984,16271,19939,22570,22303,5964,24204,11691,19082,17011,16024,24849,25055,22782,19828,20248,21937,19749,14847,10005,24254,12578,23442,12349,20814,22400,20130,11503])]
private def n5_3 : LNR := [(777689,[18029,15685,21782,15600,24615,18875,20922,19632,17032,15972,21602,17774,21230,23246,17307,15368,21612,19191,19118,22571,22807,19355,18088,16035,19214,19884,19143,21500,20736,20224,21268,14663,20537,20400,20536,18765,19015,14579,20850,22927]),(758961,[24674,15997,3549,9867,16152,25104,23033,26096,21175,27381,20759,12748,21406,14931,15316,18402,16515,9637,26981,11612,24251,16610,27279,19724,25568,26049,22195,19958,23036,15893,14508,13666,18981,18130,26250,9838,19688,21515,17620,16867]),(791105,[20825,14892,18803,17475,17065,27034,12604,22467,16609,25137,24220,19625,8831,15337,20810,12917,23639,31426,16310,17136,25555,30718,12141,27145,24928,25225,16282,14547,8479,20619,22894,20852,26009,13071,16826,22229,15247,24183,17123,23870]),(773790,[12954,22894,18954,22360,33210,20068,8603,21097,15843,12933,22619,12444,15019,16695,25426,26271,14450,27392,17488,7514,5933,23020,19419,20930,20311,18179,21407,28563,22929,15462,12830,22671,17926,23113,27280,24354,17061,15652,21519,20997]),(714089,[14847,20428,21316,21721,24128,13727,19161,3011,25968,22531,19504,19384,25319,17572,9677,19015,21877,27773,16506,11935,13725,16608,23655,7827,26152,19123,16842,12508,21608,19807,17948,19136,15547,9276,17886,18873,16448,19672,6338,19710]),(719313,[9100,16721,22130,16233,7848,23685,18470,17978,24718,21305,12073,17186,22871,12791,28623,12061,12066,23654,9459,20156,20715,22776,19703,15938,8511,19734,16969,16739,21486,20478,22241,21253,13461,14730,23415,7267,24394,14375,28494,17506]),(785608,[17202,11492,13666,29699,19699,16166,26799,17059,17506,24276,9679,18149,8972,25537,24005,33779,18368,13423,14640,26844,18846,17243,18411,13092,22193,15638,23569,21304,15870,20548,28021,18939,26579,11189,27940,17264,23856,21141,19601,17404]),(757751,[28012,22264,16168,14298,14295,18514,12789,16577,16635,21008,21333,14145,11205,24850,20097,15791,16492,25112,27310,28114,18501,12604,13836,17990,9130,17733,28643,12822,19801,26818,15485,22107,8125,22886,25791,18563,23438,24707,8736,25026]),(763208,[23551,32819,11805,21475,14887,28735,22162,23932,14124,14003,17489,27674,21981,21486,23068,19433,27960,16159,11149,18583,17747,9342,23360,18091,19185,15558,15834,12567,12437,15081,20726,16732,24062,29740,16772,21337,21983,9115,13871,17193]),(733055,[25497,17848,24321,19227,16191,20679,9618,14822,8400,21510,13205,24381,20604,15312,8961,27840,13191,10357,25536,23423,20521,21169,11207,21270,22401,17256,12602,23037,26863,21547,25833,25153,14699,17784,5988,18941,21892,9586,20826,13557]),(784461,[21024,8745,20623,23059,17088,30652,16188,25782,17481,22774,24959,21019,15710,18499,19990,17084,23206,24667,19193,12699,21073,28145,18093,29179,23813,17575,12103,15060,6358,19516,28797,14706,16463,19664,14235,21224,12556,26123,13707,25629])]
private def n5_4 : LNR := [(776356,[18590,21206,21872,19186,21588,19325,24297,20504,21989,17929,18946,18072,18321,21495,20158,16522,17977,17892,16026,23513,21220,18799,17024,21690,22392,15804,18289,19932,23092,18698,19792,11097,17486,16429,19728,19916,19609,18553,18631,22767]),(712077,[17943,17037,25873,26364,12255,7906,20845,31101,8812,18970,27213,22614,12669,21994,14680,14966,22223,16596,19695,13027,22940,6337,13874,17891,13376,17726,25631,19159,19568,11932,17717,21125,19003,11557,11836,13638,17122,23952,20367,14543]),(794989,[10599,14716,12198,13819,17815,13573,18835,18542,22561,19431,25945,21786,17424,19644,10096,24157,16261,28262,23282,22901,23840,15176,15578,19072,25880,13848,20505,12399,21579,24078,19574,19791,25337,31921,16172,21362,16509,23221,35253,22047]),(784227,[15819,19111,14230,13549,20409,12423,17807,17414,24084,23510,23542,24716,20856,16904,15047,23931,13897,25244,20774,22918,27947,20032,19360,18213,18715,1247,16503,14270,17164,26840,13423,20844,26037,31236,18423,18920,12196,24949,31579,20144]),(703626,[17685,19972,25764,24492,17688,10898,24011,21720,8709,19129,26601,14291,18734,18019,21390,13579,18547,14137,20072,13930,18341,14430,19597,18016,11450,12670,23199,17864,14453,7596,10962,21901,21723,12080,5133,15347,20728,26790,23517,18461]),(773008,[21161,23366,14202,16028,19857,25878,14032,21873,30116,22780,19100,15160,23598,13801,24214,22597,18396,6366,32446,10732,26120,14253,22345,15230,24892,23508,23838,24001,20714,16312,14819,11957,20453,17295,22077,8416,16148,22526,19920,12481]),(797772,[22376,22108,19129,21695,11461,28403,19309,19174,24192,20660,27234,15677,12294,18441,22748,16189,15326,24464,19725,11876,25142,29752,17427,26883,20570,22001,19191,17690,3318,21524,32212,18080,22562,15902,12383,27080,18207,23322,15200,16845]),(766984,[23841,19175,20328,19748,23397,15019,14505,13838,20701,20436,15275,11871,15500,19733,23269,17298,17494,18087,18940,24292,21806,9342,16130,28973,10266,30659,19515,7975,18854,30296,11119,27229,6851,25185,23304,24179,23418,22493,10529,26114]),(813325,[20511,17227,26253,14211,15008,16089,34851,12143,25323,18308,18057,26538,23728,24024,18234,17771,26347,14382,28088,14686,13903,24193,23085,24614,9680,24350,23390,30819,15773,16731,17253,21843,17378,22957,24567,26772,12404,14076,19818,17940]),(761909,[23729,22715,12053,17727,17403,14697,10311,12475,21708,19717,13795,14187,19888,21451,21415,19914,17153,22130,23631,28614,17695,14496,12398,23991,4451,24715,29210,14547,19243,25459,16775,18611,15849,22163,16696,21571,23080,28110,7692,30444])]
private def n5_5 : LNR := [(767392,[18773,19230,20871,20043,20783,20950,21308,18110,22487,16870,17276,15128,16088,21562,20431,17501,18968,18188,17664,21695,24101,17486,15335,15890,19104,21214,16996,21990,22717,19128,21043,16502,21350,23521,14060,18583,16926,15749,20602,21169]),(710965,[24425,13711,21796,28482,21656,8474,24750,28009,18150,14550,23041,21722,16041,14406,16118,13178,19978,17647,23914,8952,20985,16159,11352,17505,7317,11571,21496,16376,14906,12399,8933,24177,24967,17106,10488,12882,22337,24107,21513,15389]),(841395,[14531,29258,19588,14985,23292,17720,20249,13235,21478,20911,28090,20897,21898,15766,16104,22094,14337,24100,16575,25872,25355,15952,25360,20919,24692,12041,28036,15586,16837,23044,14816,22112,22582,27291,18911,21651,16256,31571,35281,22122]),(803969,[14318,22488,15203,9193,18628,9522,26424,21924,26228,20822,20580,23625,15047,17780,16697,33477,11640,23894,19037,23370,21024,14612,24344,20325,26512,9397,21273,11209,20730,24479,23245,20294,19476,22929,15832,22638,16315,27326,30705,21407]),(773889,[8069,17006,15336,17074,14632,23175,22851,16241,21339,17972,26175,24304,28659,20684,29932,20437,14927,20177,10725,13602,25608,26336,23895,20357,7224,21319,20600,16261,20472,21295,27689,23785,11587,20535,18908,9895,29900,11215,18647,15044]),(754182,[25099,15984,5156,17852,11663,27530,19355,18766,21329,25192,21939,9003,25108,13498,18838,25550,16274,10475,23439,16641,27049,11785,21144,25457,24440,22780,11535,23338,22202,14096,7936,18176,21144,14626,25848,10815,18355,23559,20280,20926]),(780498,[18878,5827,17153,32392,22635,22454,21081,12844,14102,23544,9278,17989,19499,33685,21907,25063,18042,12734,12557,26586,11624,18555,19763,19055,20704,17227,27348,21956,11758,24681,21795,16079,22331,12270,26791,24008,19206,18768,25176,13153]),(722811,[21828,25409,11330,12728,16433,7776,9934,14168,16818,18181,19329,6508,20729,26561,18615,18125,21773,14404,22652,20665,12424,21159,15216,18804,6889,18807,26158,14854,20321,27322,21464,16806,15217,22023,19171,18703,23071,22913,6189,31334]),(839591,[23910,15788,28619,14617,12401,13114,28856,14104,24352,23431,15272,25776,25442,22295,19525,18949,32208,26414,26160,19233,10949,24554,21379,27773,13536,22526,15732,29737,25714,16753,16813,19905,22284,17746,21480,26041,15642,16598,22906,21057])]
private def n5_6 : LNR := [(788516,[19043,21066,22720,21328,21514,19260,20198,19081,25064,17799,22496,16350,22423,16042,21042,17193,17512,14897,16003,24194,23607,22109,19075,17802,18863,17909,19482,19512,20420,18343,18167,15975,20069,17568,20129,23070,19621,18235,20951,22384]),(722946,[15373,20525,24557,26145,17317,9382,29673,28527,12321,18547,17887,13390,13936,18053,19539,23434,16781,15909,18178,13973,20099,14473,19340,15633,10976,19005,25695,14784,19712,4647,18789,24984,19632,10102,7641,15434,20179,30606,19358,18410]),(805883,[11050,18907,20697,13373,16638,13035,20521,24089,19596,26040,21810,20940,18835,18193,9626,26332,15537,24595,18615,23611,26234,11222,22576,25638,23957,10185,19167,15217,20951,29249,24241,20586,23190,28356,17297,21335,12969,23024,31517,16932]),(713886,[14004,19880,21411,23304,23184,20447,19476,9260,20566,22691,14467,17898,28269,22643,10963,18584,18913,27646,21473,14050,20474,17129,23543,10977,26872,14502,12817,15797,20625,20320,17406,21065,15373,6662,9089,20027,11781,13627,5737,20934]),(751147,[8326,19353,13960,20274,13466,21042,17686,19392,21504,20739,15062,24269,25906,15914,25545,13005,18161,24315,8546,20084,16039,25110,19666,19729,12095,18784,19485,24915,18563,24170,25488,23885,10513,17296,21249,0,27851,13751,24840,21169]),(708298,[20031,31395,10759,15127,17194,20712,18881,19451,12280,15130,18317,18302,17373,16102,23234,17673,33126,12115,9302,21459,13266,9054,15791,14170,17052,14303,13275,16165,17050,12252,26069,13508,28300,29931,19572,19768,18449,12430,13671,16259]),(761967,[24304,4472,19920,26343,26331,18927,21568,15615,16668,20343,11701,21611,15702,31353,26588,26744,17417,11693,16434,22773,8535,19488,19300,15440,23306,10465,25870,15193,13261,27426,23533,9577,24277,15123,23638,16619,19052,17627,19709,18021]),(764741,[27903,21665,23209,20033,18347,19030,12730,13255,5832,10637,20586,28219,16302,11544,10725,23931,13819,12036,25954,28551,12186,28374,26617,18102,23818,24081,12322,21650,25552,20578,19452,19842,16877,17432,9734,16072,27779,19447,21444,19074])]
private def n5_7 : LNR := [(763312,[14767,16211,19094,18859,16970,20758,20882,20483,22342,13978,20411,17885,17916,21696,15956,20371,22429,15373,16860,22042,23020,17614,15463,17291,21607,19103,21243,21235,22805,20546,20006,19435,17730,17002,19306,19596,17662,14374,21042,21949]),(714234,[16773,14565,25644,33163,17330,7139,22861,24475,13428,15782,21739,12782,14978,19715,21583,14288,17632,17402,26178,9694,24705,12386,19336,18581,10186,17460,21267,17811,17461,12998,17237,21716,24057,20945,4798,10993,18183,19095,21379,16489]),(779076,[14265,20864,16145,22542,27905,24160,13543,29489,13408,15197,14441,13756,16036,15646,23150,23399,12824,29073,18689,11138,9850,20134,14687,22367,22224,15800,21173,36081,23000,21026,12026,24637,17430,25811,23570,23903,20832,14383,15918,18554]),(737798,[16994,19859,24628,28201,21986,16979,19041,10693,26397,21188,10678,17963,27821,13156,4142,15513,21041,26273,20451,12124,17859,21180,26621,14790,24575,12732,17221,9257,24198,25084,20218,21067,17716,12770,21729,20545,17215,15045,6333,16515]),(737347,[27436,11775,28490,14874,23527,16805,13615,16809,8718,16922,16848,30435,12262,11081,19572,22031,13830,8313,23655,23360,7964,24756,16816,16180,27094,16769,16236,18226,25947,22853,22195,14126,18368,21715,11390,15348,20864,16712,19752,23678]),(738940,[22999,33414,13678,20223,16456,25740,22895,23817,16034,12454,19570,25363,20412,13231,21488,14697,30822,17299,13526,25955,10338,6487,15959,19005,19836,17912,12326,11273,12536,10207,22088,13169,25953,28537,20057,22725,19120,11253,16694,13392]),(716511,[21228,32404,17939,11888,17210,25976,18879,22731,17344,8460,11777,20083,22811,22157,16349,24799,27419,19428,15029,21049,14912,16573,15480,8850,17044,19094,8546,10462,5277,10053,18462,17079,22751,27409,17970,22639,21841,15424,18420,13265])]
private def n5_8 : LNR := [(774932,[21908,21386,19813,19415,21832,18157,18175,20155,23856,14420,20401,20595,20608,21565,18190,16237,17743,17009,15810,23251,24424,19843,16733,21440,20264,17408,20541,22420,19060,17998,18112,14449,20768,17239,17896,19893,19454,14107,20459,21898]),(808848,[24595,15972,20977,23817,13358,28249,16916,26275,27463,19052,26600,18474,10126,16408,20816,14864,23320,26032,20651,19880,19625,29270,20448,22454,24923,22241,14767,19542,2752,23845,26274,24106,15937,17760,14204,20507,16120,25112,14790,20326]),(748854,[12782,16915,21234,19311,23394,20811,6958,24026,21177,8647,20312,13971,15369,15697,24189,25633,12207,23121,18118,10409,12482,19103,22212,18457,18127,15549,19628,31400,22117,18748,10425,20352,15954,27051,25300,28360,22176,18501,15770,12861]),(846084,[24189,18455,28342,14335,15670,12764,30954,13944,22299,25731,18309,28289,22352,24373,26509,14890,30946,23374,24347,15272,13527,21421,17288,23417,17280,24785,17956,27229,29509,14425,14866,19481,19956,22101,22950,31881,16418,19140,19916,17194]),(771938,[22538,18829,22109,18171,19784,22156,14100,12780,12240,12893,15124,28085,16266,14806,9555,16122,12751,7932,28650,26651,17750,26643,11738,14365,27073,25603,13920,19397,25922,16945,26733,27142,17332,20275,16462,20388,29506,26339,22280,14583]),(805018,[20306,5113,18028,31152,21509,22470,20210,13559,14434,24514,13600,19671,15895,29389,23031,29426,22399,11055,13776,27119,19418,20305,22144,13437,17849,18232,26270,18986,13000,19671,20280,20484,25024,15223,31631,23062,21131,19662,23462,19091])]
private def n5_9 : LNR := [(779877,[21182,17078,21440,20120,21727,21592,18590,20193,23998,14151,19358,19368,22299,21803,18649,17641,19237,16296,14035,23492,18723,18220,19354,22263,19995,18447,19480,19789,21623,13347,18690,18857,20493,19773,19738,18108,17682,18445,19226,25375]),(717118,[23027,12787,22752,29780,19218,6450,26162,29966,12112,15027,23234,19350,20361,17097,21393,11648,19448,10695,18690,8729,20929,11574,12380,12713,13333,18031,20725,16454,18114,18271,11358,25223,19460,16108,13712,18076,15854,27848,22316,16713]),(811841,[26478,21447,20889,21470,14053,24890,19154,30651,22427,20276,28403,16938,13895,14545,21260,8414,13386,27006,18450,24223,20116,25903,20694,25386,25531,25201,12353,17881,8538,23105,30041,14183,20336,12624,16590,25870,16397,27091,19406,16340]),(758541,[12330,21631,17599,12259,27205,21854,14114,31370,16492,10891,12044,13409,15749,20793,15746,29735,15238,24872,12848,12833,13316,23863,20887,18711,17744,20969,14793,23169,18976,16641,8068,26163,16375,22817,27643,29826,25238,23908,18018,12404]),(693393,[21198,27348,13528,15772,13055,23561,19066,20593,9368,17516,13228,22209,20613,17044,19296,10819,27959,22039,14295,21560,14550,8038,16821,13169,20370,16921,16080,8744,11790,9296,21327,9177,20440,27561,23097,24452,18147,11378,20826,11142])]
private def n5_10 : LNR := [(780674,[16763,21520,19491,19835,24505,20350,19367,18146,22151,17255,17282,21901,23095,22467,17620,15270,19441,17439,20948,22377,22755,15461,15550,20833,20630,18607,21096,24593,16409,16273,19344,16276,17843,18345,18152,21657,19245,19318,19085,21979]),(776403,[20317,22944,15330,10125,19808,28079,22786,22536,20529,25526,15340,8551,25706,19898,13634,23452,19741,8915,26002,10942,23423,19386,21689,21997,26711,27990,15286,17964,20587,22323,11854,12572,21241,20154,25601,5470,15551,28117,22583,15743]),(807727,[25914,9647,20059,16665,16318,25464,13847,27814,22633,20296,21026,19452,9278,13797,19581,17055,31685,24974,18324,14492,27495,28349,18562,22537,25871,27751,20187,19415,2975,21226,26928,22932,17774,15245,13593,24849,16725,21798,20564,24630]),(745518,[21187,14887,18698,15158,23623,23243,14976,15398,9129,23672,18564,30611,16270,14561,13641,19453,11101,10762,24055,28920,15278,30667,18023,16057,21159,29949,20122,19443,27559,15477,17398,22258,13015,21709,6141,18653,19056,13972,20007,11666])]
private def n5_11 : LNR := [(768324,[17965,15192,16922,18418,22316,20985,16396,22443,24106,16117,21948,20036,21998,22823,14459,19868,21580,18649,22106,21499,19789,21104,16903,16352,15753,18318,14714,18498,20181,16823,19272,18074,17776,17601,20382,21056,21574,17083,19060,22185]),(678025,[19886,12881,26125,26884,20475,7844,26085,26356,13558,17889,22174,17836,15686,18029,11497,13442,16186,22073,15973,8591,20795,8822,15250,16961,6308,13924,23253,13871,17192,6058,14873,22134,20870,15190,9984,5236,21617,24734,24261,17222]),(732505,[14773,26954,14058,24043,20853,7617,21578,13724,27394,20784,13934,17541,19412,12281,14669,20443,20530,27749,21567,15606,21636,20907,23385,8765,30686,11732,19601,11645,22809,22415,21574,26215,19184,2720,22729,18834,14392,15569,6026,16171])]
private def n5_12 : LNR := [(773403,[21966,20296,22188,16988,17147,16488,19851,17334,16314,19804,13977,16227,21892,20550,21484,17000,16929,21588,16385,22048,24256,17414,23452,18512,23143,21048,17495,20733,19829,15531,18263,17119,19560,17494,21337,19390,20124,18510,20475,23262]),(760060,[12924,17508,19659,17090,27364,22676,14169,28232,13844,17749,15904,17406,7426,10994,24556,26162,11810,27173,17611,9850,19455,16135,18326,18690,18483,15206,20211,30333,25450,18426,15395,21574,12881,25764,29730,29177,20827,13626,13734,16530])]
private def n5_13 : LNR := [(801735,[21277,23155,20851,19298,22668,20015,20620,21821,17528,17630,19339,19098,22213,25757,20558,14875,17661,18069,17930,19348,22165,19961,20897,18479,22518,19819,20701,21630,21420,23530,19912,18676,21569,22612,19675,16292,16388,16007,17126,22647])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cB5 cA5 cSh5 cWK5 cBK5 cU5 16384 40 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWK5 cBK5 cU5 268435456 19160 14684224000 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWK5 cBK5 cU5 268435456 19160 14684224000 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWK5 cBK5 cU5 268435456 19160 14684224000 cN5 5 9 = true := by decide
private def cW5 : List (Nat × Nat × Nat) := [(8,1,2632),(10,3,7410),(11,5,7892)]
private def cP6 : List Nat := [0,1,2,4,5,6,7,8,9,11,13,15,16,20]
private def cSh6 : LNN := [[11,0,1,0,2,3,4,5,6,8,10,7,11,2],[0,11,0,1,6,2,3,4,5,7,9,8,7,3],[1,0,11,1,5,6,2,3,4,11,8,9,8,4],[0,1,1,11,3,4,5,6,2,9,11,11,10,6],[2,6,5,3,11,0,1,1,0,3,5,7,8,7],[3,2,6,4,0,11,0,1,1,2,4,11,7,8],[4,3,2,5,1,0,11,0,1,6,3,10,11,9],[5,4,3,6,1,1,0,11,0,5,2,9,10,10],[6,5,4,2,0,1,1,0,11,4,6,8,9,11],[8,7,11,9,3,2,6,5,4,11,1,6,2,11],[10,9,8,11,5,4,3,2,6,1,11,4,5,9],[7,8,9,11,7,11,10,9,8,6,4,11,0,2],[11,7,8,10,8,7,11,10,9,2,5,0,11,6],[2,3,4,6,7,8,9,10,11,11,9,2,6,11]]
private def cU6 : LU1 := [[(2,9,10,20000),(2,9,10,20000),(7,10,13,20000),(7,10,13,20000),(6,10,11,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(5,11,12,20000),(5,11,12,20000),(2,9,10,20000),(2,9,10,20000),(7,10,13,20000),(6,10,11,20000),(7,10,12,20000),(7,10,13,20000),(7,10,12,20000),(6,10,11,20000),(5,11,12,20000),(5,11,12,20000)],[(3,9,10,20000),(3,9,10,20000),(4,9,13,20000),(6,10,13,20000),(4,9,13,20000),(6,10,13,20000),(7,8,9,20000),(7,8,9,20000),(7,8,9,20000),(8,10,12,20000),(8,10,12,20000),(7,8,9,20000),(4,9,13,20000),(4,9,13,20000),(3,9,10,20000),(3,9,10,20000),(6,10,13,20000),(8,10,12,20000),(8,10,12,20000),(6,10,13,20000)],[(3,9,10,20000),(3,9,10,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(3,9,10,20000),(3,9,10,20000)],[(6,10,12,20000),(6,10,12,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(7,11,13,20000),(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(7,11,13,20000)],[(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000)],[],[],[],[],[],[]]
private def n6_0 : LNR := [(106565,[3295,3181,3296,2868,3729,3545,2693,3703,3547,3893,3320,4531,2877,2631,3441,3224,3996,2978,3720,3386,3225,3894,2654,3342,3138,2828,3563,2510,4357,3097,3441,2662]),(117475,[4219,1876,3584,2470,4328,3292,3470,3780,5308,4578,3979,1255,3468,3407,3702,3944,2547,5253,5020,3304,3895,4345,3399,3988,3650,3910,5001,3766,2590,444,6409,3294]),(118477,[4174,613,4701,4464,4124,1579,3128,3976,3249,2186,3907,3121,2888,5040,3504,3878,3821,1938,2137,5272,4529,3376,4721,5302,3424,2930,4952,3824,5746,4590,3510,3873]),(114760,[4184,2438,4319,3212,4539,3819,2576,3317,4577,4319,3014,509,3242,2585,3199,4543,2683,5275,4058,2347,3073,5768,4166,3167,2693,4148,3979,4967,3672,1835,5864,2673]),(109670,[4754,4516,730,3418,2135,4909,4254,4601,3185,1231,2711,1804,4123,4302,3304,1330,5073,3308,5037,3427,3479,3415,3782,2351,3597,4907,4584,3791,4116,3048,2474,1974]),(116822,[1674,4490,3678,4681,5587,3173,5928,4331,4505,3389,3891,3123,3870,2658,4231,1478,4851,4900,1656,4129,3713,3908,2699,3223,2308,3377,951,4386,4500,3534,3769,4231]),(103724,[2731,2429,3508,2332,4398,5144,1775,1734,2625,3337,2889,3728,4707,2757,2977,1537,3385,4356,1510,3379,2511,1587,6243,3803,5099,2002,2962,3263,2356,4212,4352,4096]),(117068,[4716,6390,5487,3590,5080,2781,2605,1432,4003,959,2727,3922,5039,2279,4684,5175,3960,3763,5200,4443,3656,1825,2739,4124,2891,3128,4313,3022,2648,3907,3072,3508]),(117592,[943,3805,3062,3833,4198,3769,5252,2671,957,3874,5952,3869,2030,4105,3759,4897,2253,3767,5592,3498,2576,3566,4478,2647,3085,4410,4680,2972,4128,5340,4697,2927]),(115731,[850,3293,5280,2208,1270,3520,4207,4270,4138,3495,1387,5097,4748,3684,4567,5219,3102,3299,3476,2882,3004,3096,4985,4985,3776,5001,2057,4729,5139,2086,3036,3845]),(103016,[4298,5491,2240,4969,1812,4226,4875,2454,3888,4612,2723,1814,2756,5224,3117,4364,1028,2071,1411,3043,2784,2946,1534,4252,3350,334,4022,3227,3839,3327,3811,3174]),(117561,[5185,2397,4326,3623,1983,5131,3128,3319,3483,5597,5968,3040,3733,2199,5797,2696,3664,2719,3879,2487,3520,4802,2638,4114,3051,4203,2459,4240,2484,5200,1163,5333]),(111196,[4694,1896,3189,2016,4525,2861,4934,3560,3480,3209,1767,4698,3638,5910,1420,3545,3276,4734,4213,2710,4697,4535,1630,2879,5104,3926,2017,2342,2128,4431,2271,4961]),(110506,[4055,4073,2081,2842,2271,5246,2999,4741,3882,1951,3447,2457,3349,6102,3510,1582,4012,2983,4427,3608,3471,3060,4418,3307,2500,6262,4168,3365,3557,3874,2263,643])]
private def n6_1 : LNR := [(109540,[3293,3401,4237,2731,3784,3739,3046,3995,4206,3399,3822,3845,3436,3120,3110,2824,2762,3230,3082,3896,2952,4374,3630,3662,3449,2297,3866,2837,4184,3463,2671,3197]),(120332,[4098,2391,3624,4191,6000,5156,2863,2407,5892,4227,2995,1793,2702,2626,2226,4648,3536,4846,4155,2592,3240,4482,3855,4299,3037,3996,4691,5448,3631,1850,5650,3185]),(114804,[4889,1557,3513,4996,3334,786,2779,2541,1832,2780,3770,3375,2779,4894,3601,3462,4691,2727,3212,4874,4728,3471,4789,4725,2379,3032,4296,3513,6356,3548,3898,3677]),(117899,[2087,3263,3667,4390,3584,4746,5617,3625,1525,2449,6717,4249,3184,3653,3178,4259,2335,3148,5444,4352,3608,4634,3976,2128,2410,3766,3245,1985,2853,4402,5240,4180]),(111270,[3620,4446,2220,2174,2344,5452,2766,4856,3308,617,2147,2949,3968,5461,3485,2039,5745,3756,3764,2136,3759,4230,3064,3320,3310,4668,4212,3795,4332,3868,3726,1733]),(113610,[936,5074,3809,3688,4666,3356,4629,3625,3007,4519,2529,2140,3350,1870,4377,1762,5194,4788,1880,6274,3142,3103,1153,2662,2999,4807,3267,4573,4718,3980,3296,4437]),(97786,[1984,1712,1938,3191,3755,4396,1932,1695,2132,4145,3298,3264,5226,1967,3958,2482,2767,4737,2107,2156,4496,1299,5477,2461,4247,2588,3008,2994,2562,3941,3408,2463]),(123226,[5439,6488,3023,3089,3767,2562,3701,2723,4507,1119,4420,5503,4669,1794,5411,4509,2587,4955,4408,3915,5182,2353,2616,5042,3657,2930,4559,3842,3184,3928,3559,3785]),(118663,[5775,3117,2787,2590,2476,3916,2443,3288,3155,5811,3824,2531,4097,2726,6273,4119,4444,2483,3525,2093,2261,5525,3948,1896,2784,4022,3966,4064,4016,5696,2658,6354]),(115493,[3853,5003,4851,5546,1238,2026,2854,4562,4763,4803,3797,4435,2710,3431,985,3622,6041,4255,3161,3921,4493,3780,4688,1903,3612,2609,3934,3841,760,4640,3639,1737]),(112107,[2018,3429,3202,2832,2269,3610,4470,4010,3696,3795,1612,6177,2728,4294,5141,5579,3812,2769,3936,3421,2197,3308,5300,4426,3665,3622,1431,5024,4073,444,2321,3496]),(118242,[3843,2793,3621,4176,3658,3507,985,4253,3586,4734,4983,2636,4276,3930,5943,3900,3759,2173,4574,2563,1897,4563,2648,3891,4602,4367,3316,4493,1771,5234,1857,5710]),(114091,[3410,3071,3361,3642,5797,3123,5627,5520,4195,3573,3826,3452,2519,2919,4668,1891,5024,4720,991,5587,2302,1616,1741,3360,2015,4600,2387,4057,3206,3762,3593,4536])]
private def n6_2 : LNR := [(105943,[3334,3715,3118,2856,3776,2901,3112,3532,3154,4145,3441,3504,3917,2192,2403,3524,3326,2704,3802,3897,2737,3852,3389,3804,3021,3149,3711,3019,3753,3689,2877,2589]),(116213,[4926,843,3530,4686,2809,1502,3012,3020,2659,1873,4052,2961,2984,3838,3673,3792,4173,2776,3052,5252,5177,4040,3873,5366,4064,3485,3307,3388,6050,4341,4005,3704]),(116573,[5198,5370,4390,2001,4676,3569,2832,2410,4363,961,4282,5297,3030,2784,5994,4792,2795,5288,4289,3801,4508,2553,2166,4466,2981,2963,4038,2671,3280,4043,2644,2138]),(116015,[1287,3703,4534,4827,4209,4968,4206,2854,1015,2148,4970,4265,2453,3844,3066,4603,3171,3169,5122,4046,2181,4199,3665,1597,3001,4351,5130,2549,3331,4232,4757,4562]),(107788,[3807,4703,1364,3730,2998,4411,3898,4437,3823,950,2490,1350,4046,4863,3696,1292,4287,3212,3863,2476,3245,3808,5291,2922,3509,5622,3857,2197,3856,3447,2320,2018]),(107628,[2408,4933,2577,3687,4070,1430,5096,3644,2486,3563,3872,3265,2406,2440,4651,667,4554,4923,1346,4944,3197,4009,2025,3296,2913,3778,2500,5457,3063,2285,3979,4164]),(104416,[2556,2035,3627,2698,3111,4854,2246,2391,2466,2682,3860,3428,5896,2557,3275,1274,2641,4388,3184,3440,3667,1604,5187,2799,5167,2353,1892,4432,2719,3919,4910,3158]),(109119,[4058,3633,4019,2286,5303,2615,3581,3215,1843,3701,1550,3690,4616,5790,1663,3893,2124,4030,3137,2718,5762,4766,2952,2765,3116,4170,2987,2769,2051,2681,1848,5787]),(116098,[1089,3675,4097,2599,543,3739,4825,5129,4492,3755,2203,4880,3738,3136,4032,5341,2365,3718,4302,3690,3630,3399,5366,5122,2940,4517,920,5226,4547,2327,2905,3851]),(121673,[3149,4824,5228,4360,2993,2433,3085,5240,4319,5384,4525,3556,2952,3497,2796,4534,6644,4146,3243,2664,4659,3481,4351,2695,6483,2661,4146,2481,2452,2774,3043,2875]),(115132,[2065,2928,4287,4743,1549,2857,4896,4422,4834,4030,1374,6006,3647,3251,4259,4465,2369,4696,4254,2586,2008,2062,5172,5780,2787,4533,3396,3009,3890,2459,2584,3934]),(101824,[2812,1793,3404,3761,3716,4917,1522,1711,2487,3689,3112,3860,4929,2497,3484,1912,2733,3822,2086,3466,3648,442,4915,2562,5106,3127,2623,4370,2014,4229,3958,3117])]
private def n6_3 : LNR := [(108244,[2844,3730,2923,2866,4074,3000,3280,4019,4013,3725,3714,3759,3766,2463,2566,3218,3422,3260,4206,3629,3071,3749,3490,3814,3214,2440,3245,2726,4315,3641,3094,2968]),(110715,[922,4260,3307,3797,5484,1811,5121,4472,3624,3610,3464,2695,3369,3230,5215,1711,4675,4165,799,3445,3610,3153,1296,2943,2938,4359,3047,4474,3440,3892,4042,4345]),(102862,[3129,1975,2364,2471,2911,4007,2853,1727,2051,3500,3096,3991,5050,2644,3555,1646,3456,4539,2495,4312,3041,1427,5176,3115,4684,2074,3286,4340,1482,4622,4418,3425]),(119498,[5245,5685,5023,3092,4983,3016,2650,2744,4880,1077,3924,5100,5064,3025,5549,5121,2226,4401,3867,4311,3903,1814,2864,3584,2909,3851,3920,2999,2911,3589,3248,2923]),(111630,[1554,3146,4349,3528,3107,5485,4994,3046,1457,1788,6193,4459,914,3189,3099,4800,2574,3822,4714,3156,2956,3686,3364,1742,3611,3751,3964,3062,3852,4472,3905,3891]),(108705,[4015,4889,1605,2362,2535,5250,4050,4023,4433,1208,3064,1087,3294,4738,3438,1891,4764,2903,4037,3005,3315,2309,4473,3263,3884,5514,4562,2070,3967,2996,2375,3386]),(120538,[3928,5650,4867,5478,1524,2311,2641,4022,3805,5105,3816,3684,3685,3318,1625,5070,6307,5208,2905,4365,4226,3521,4663,2469,4379,3962,2460,3006,2226,4853,3278,2181]),(113767,[4319,3531,2737,2747,5777,4271,4082,3040,3209,4783,0,4376,2293,4233,1856,3914,2512,2960,4191,3326,6670,4088,3319,2386,3526,3886,3035,3191,2710,4218,2376,6205]),(115630,[4725,4349,3122,1601,5448,3464,3930,3400,1376,4559,2261,4751,3603,4720,1045,3411,2580,3675,3534,2577,5693,4996,3105,4455,4137,4913,3203,2878,2284,2829,3565,5441]),(107457,[5072,4696,3773,4473,2288,5150,3596,3838,2046,5711,2854,2898,3324,5283,3866,3532,1788,2862,2308,3063,2215,1905,1147,3984,3768,626,3697,2990,4741,2931,4590,2442]),(109534,[2014,3022,3201,4437,4148,4498,5796,2208,2477,2182,6606,3539,1914,3877,3310,5454,2503,1511,3901,3907,2426,4268,3895,1564,3806,4039,3059,1992,2711,3409,4871,2989])]
private def n6_4 : LNR := [(108087,[3256,3732,3234,3596,3013,3032,2163,4490,3977,3557,3810,4269,3753,3004,2871,2594,2521,3169,3581,3352,3447,3966,3100,3486,3186,2869,3031,3516,4144,3368,3696,3304]),(111078,[3981,1867,4823,2365,3393,4231,3393,2602,5506,3713,3804,1139,2704,2754,2990,4268,2281,5443,2970,3463,3183,4935,3259,2986,3094,3643,4734,5132,3253,1395,5133,2641]),(112772,[4138,911,3874,3798,3851,2053,2637,3475,2162,2662,3199,3015,2197,3779,3663,5011,4012,1782,2765,4615,5425,2737,4169,3220,2806,3059,5406,3896,6836,3906,3644,4069]),(107240,[4348,1474,3877,5414,3425,1130,3168,3649,2696,1996,3401,1624,2510,3747,3103,4048,4283,2669,2645,3728,5157,2638,4861,4730,1717,2938,4323,2554,5560,2916,2297,4614]),(107571,[3299,2064,2914,2828,3122,2313,3237,1506,5051,4393,3163,1513,3996,2574,3282,4171,3444,4773,4316,3304,3404,5448,2979,2194,2483,3862,5380,5170,2404,439,5302,3243]),(113803,[2203,2967,2933,3354,6321,2846,4248,5417,4174,4341,3675,4082,2766,3740,4746,2404,5545,4542,1225,5520,2169,2418,1383,2516,2031,4723,2807,3651,3392,3464,4062,4138]),(121064,[5064,4862,4439,4255,4139,1826,3677,2988,3667,1956,2936,5774,5375,2209,5051,5288,1899,5417,3552,2786,3187,2529,2671,5116,3164,4793,5684,3818,3296,4504,2713,2429]),(118138,[4771,3536,4540,2542,2809,4567,3347,1713,5241,5707,5330,3533,3389,3426,4552,2482,4510,1962,3482,1699,1948,4356,3910,3450,2844,4450,3586,3843,3915,5486,2117,5095]),(122620,[1501,3644,3750,3596,2265,4350,4653,4795,4699,3552,2013,4891,3323,4143,4325,5199,3554,3712,5149,4065,2603,2370,6021,5570,4596,4026,1523,5155,4833,1796,2524,4424]),(119509,[4478,3681,2647,2798,3075,3267,2610,3007,3492,5733,4645,2994,3693,3256,6469,3637,4556,2202,4272,1727,1646,5600,4224,3792,2991,3764,3316,4627,2806,6099,2857,5548])]
private def n6_5 : LNR := [(105588,[3214,3307,3228,2930,3561,2885,2389,4239,4095,3334,3620,3738,3880,2747,2554,3412,3003,2953,3900,3484,2579,3516,2869,3092,3281,2775,3180,2962,4240,3659,3262,3700]),(113740,[3752,2051,3036,3112,3862,3628,3750,3389,5119,4287,3344,135,2950,2424,3033,4823,3187,6007,4643,2304,2936,4026,3497,3753,3639,4037,5360,4096,3097,1149,5281,4033]),(113230,[4537,1413,3324,4545,4130,700,3535,2183,2397,3042,4552,3737,3428,5105,3052,3582,4403,1949,2383,3410,4526,3039,4781,4385,2436,3490,5119,3845,6124,3195,3370,3513]),(114663,[4926,625,3419,4952,2420,1190,3762,3215,2753,2709,3772,3177,3124,4160,2920,3307,4495,2838,3403,4575,5983,3188,4698,4676,2267,3365,3567,3245,6075,3649,4080,4128]),(112072,[4302,4256,1408,3234,2603,5195,3600,5583,4222,205,3005,1732,4714,5038,3410,2189,4758,2002,3562,3495,3332,3265,4178,2826,4282,5541,4480,4024,3048,3104,2408,3071]),(99882,[2668,1730,2435,2761,3204,4047,2843,2283,1262,3898,2555,3502,5623,1095,3731,2682,3501,4069,1647,2738,3592,1538,4800,3726,5036,3100,3124,2863,1607,4290,5243,2689]),(115116,[4501,3235,3831,1616,5498,2649,4916,2992,2672,4337,1605,3948,3577,5456,1457,3647,2770,3203,4688,3350,4972,4526,2405,3445,4626,4386,2311,3957,2197,4631,2971,4741]),(119971,[4482,3377,4428,3932,2440,5167,1718,2842,3806,5418,6154,2699,4357,2606,5476,2898,3592,2036,3732,2233,3917,5024,2802,5055,3068,4729,3447,4069,2583,4793,1407,5684]),(115456,[2633,2563,3038,4479,2047,3935,4140,3952,4319,3839,1537,6464,2482,3176,4885,3443,3655,2978,5126,4319,2180,4319,5037,5524,4448,4056,1972,3650,3642,637,3480,3501])]
private def n6_6 : LNR := [(104183,[3371,3765,2482,3401,3382,2259,3060,3264,3508,3440,3552,3868,2764,2409,3048,2854,3067,3356,4427,3101,3415,3495,3180,3483,3327,2654,3151,4018,3420,3688,2995,2979]),(119552,[4937,1300,3716,3716,3085,4044,3613,3635,5230,3426,4097,1926,4737,2823,1976,4700,3290,6317,4389,3045,2931,5373,2588,3752,3650,3184,3825,5891,3575,1651,5667,3463]),(113577,[4070,5,5418,3621,3243,1601,3847,2648,4063,1654,3824,3549,2330,4842,3839,3791,5369,2446,3221,2958,5253,2467,3532,4805,2876,2987,3931,3868,5810,4701,3649,3359]),(109229,[1386,4006,3623,4767,2883,4738,4683,2818,2011,2389,5707,4314,1053,3376,2646,4530,2081,3288,3633,2854,2712,2714,4444,2506,2598,4941,4272,2594,2428,3779,4233,5222]),(119329,[3891,3496,3480,3428,5328,4162,6260,6066,2389,4942,4740,3219,2510,2033,5496,1516,4788,5038,1834,5052,3414,3281,2000,3959,2239,3836,2050,4386,3778,4190,3448,3080]),(106499,[3848,4788,3106,5269,2436,4576,4668,2745,3729,4383,2882,2047,3916,5651,3659,3800,1792,1706,1977,2999,3104,2973,1089,4971,3579,441,3450,2748,3910,3542,4403,2312]),(118734,[5013,3483,2695,2496,4588,4267,4708,2756,4341,5109,2236,5112,3463,5059,937,3146,2090,3916,3843,3753,6574,4117,2622,2455,4421,4464,3232,2869,3414,3513,2560,5482]),(118373,[3719,5254,6220,4583,1821,2856,2702,5135,4139,5105,3737,4408,2866,3567,2652,3477,6492,3998,3000,3882,4842,3971,4733,1387,4130,2121,4033,3087,1404,3191,3894,1967])]
private def n6_7 : LNR := [(107427,[2685,3339,3864,2409,3227,2660,3100,3810,4732,3611,3607,3433,3332,2989,2700,3085,2713,2731,3594,3807,2859,3073,3378,3891,3463,3668,3220,3229,3830,4083,3881,3424]),(121436,[4945,1892,3689,2834,4252,4488,3020,3549,5783,4467,2603,2021,3625,2518,4186,4702,3321,4885,4072,2991,2776,4942,4114,1493,3539,3500,5628,4813,4276,1820,5984,4708]),(121980,[5662,5948,1937,2815,4356,2470,4156,2865,4928,1627,4488,5726,4009,2261,5534,4857,2565,4498,4484,3562,4774,1375,3305,4399,3780,2845,4264,3963,3070,4270,3747,3440]),(109336,[4195,2500,2057,3029,2929,4896,4050,4902,4422,1175,1803,2551,3712,6099,3534,1665,5015,4013,5412,2964,2021,3206,3478,2428,3324,4779,4388,2767,3444,4631,2122,1825]),(121926,[3560,5212,5227,4410,1765,3360,3229,4519,4782,5207,4361,5240,3330,3606,2151,3364,5543,3831,2943,4178,6211,3739,3742,1533,4996,3416,4302,2573,2734,3179,3716,1967]),(105344,[4097,4398,2021,4490,2907,5450,4742,2113,3519,4517,3027,1906,3978,5194,3680,5824,2749,429,1800,4391,2270,3593,1669,3454,3603,1848,2108,2367,3571,3176,4754,1699]),(112435,[4632,5450,3473,4879,3077,5321,3849,3907,3241,5026,2401,2346,2831,5285,3768,3628,1773,2892,2412,2685,2956,2560,1203,4405,4773,301,3288,2788,5644,3669,4867,3105])]
private def n6_8 : LNR := [(105888,[3542,3424,3433,3087,3937,2829,3822,4567,3176,3549,2852,3292,4071,2460,2640,3689,3292,2485,3791,2751,3054,3330,2891,3558,3217,2855,3577,2682,3370,3731,3717,3217]),(102766,[2228,1484,2008,3013,4159,5593,3009,1943,3005,3971,4111,2854,4852,1755,3688,3043,3269,4427,1613,2602,4747,1436,5160,3455,5114,1734,2283,3887,2803,4183,2683,2654]),(111888,[662,3004,3470,5685,4671,3941,3612,4134,1643,1688,5726,4049,1582,4412,4509,5222,2078,3608,4419,3055,2734,4215,3406,1886,4608,3189,4311,2347,2174,3869,3922,4057]),(116891,[3011,3175,3167,3822,2356,4615,4726,3651,3647,3400,1663,5864,4266,3469,4384,6280,3136,2322,3136,5007,1414,4777,4491,4975,4103,4474,2258,4770,3095,2234,3114,2089]),(116920,[3602,5068,4491,4489,1349,1644,1971,4755,4463,5861,5107,5072,3496,4101,2182,3863,6355,4116,2605,3500,4822,3711,4075,2066,4250,3271,3520,2648,1806,3359,3790,1512]),(114122,[4670,4084,4595,2216,5659,3198,3841,2556,1878,4322,1970,2890,2666,6112,2287,3535,2431,4016,4777,3863,5491,4461,3657,4026,3963,3842,1453,3342,1576,3457,2908,4380])]
private def n6_9 : LNR := [(104614,[3662,3171,3598,3585,3102,2885,3246,3754,3166,3919,3329,3339,2890,2558,3349,2829,3196,2605,4788,3679,3238,2907,2619,3642,3735,3457,2871,3641,2776,3049,2772,3257]),(114304,[4625,631,3524,4193,4175,1466,2411,3052,3308,2569,4156,3354,1471,4646,3526,3738,4332,2013,3166,5242,5042,3692,5363,4972,3360,2874,3776,2897,6336,3102,4123,3169]),(112778,[1188,3314,3204,5987,3658,4552,4522,3107,1395,1963,5210,4406,1845,3165,3356,4183,1890,4334,4980,3633,2310,4763,3623,2479,3777,3638,4801,1492,2936,4485,4339,4243]),(114216,[3513,4530,3030,2572,3490,6013,3448,5058,3980,1522,2284,2730,3224,4955,3236,849,3931,2066,4153,3786,3890,4261,4642,4886,2984,4575,5230,3429,2193,5056,3807,893]),(119763,[4253,3446,4394,2450,5311,3692,5328,2582,2545,4049,2472,4305,4430,5861,1404,2882,3036,4638,5689,3754,5572,5355,3331,3607,2223,2633,1957,3580,2877,4025,3124,4958])]
private def n6_10 : LNR := [(111821,[3663,3759,3789,3707,4037,3052,3084,3826,3525,3552,3979,3918,4170,3777,2888,3040,3796,2188,3788,3318,2562,2403,3023,3430,3684,3840,3111,4210,3482,3081,3706,4433]),(101026,[2900,2461,3934,2163,3228,5151,1236,1617,2018,2923,3086,3220,4337,3131,3497,1594,3181,5296,2082,4159,2999,1762,5187,3944,5196,2149,2003,2652,2757,3573,4137,3453]),(116128,[5583,6174,4423,1948,5038,2655,3270,1847,4572,471,4590,3963,4655,2422,5771,5588,3068,4377,4409,3700,4688,1835,2979,3965,2608,3285,3461,2648,3850,3179,2566,2540]),(122585,[1936,6047,5391,4832,2846,2927,3043,2905,4627,5405,3840,2705,4207,3558,2322,3461,6643,4422,3578,5638,4608,3568,3475,2516,5183,3350,4343,1674,3617,3818,3098,3002])]
private def n6_11 : LNR := [(108423,[3423,3622,2914,3292,3587,2523,2451,4630,3593,3965,3743,3574,4502,3283,3333,3169,2726,2821,4048,3814,2572,3124,3184,2794,3385,3682,3418,3141,3573,3264,3682,3591]),(117560,[4031,1536,4715,3672,3539,3969,4443,2994,5473,3561,3806,833,4759,2320,2720,3366,3224,5806,4869,2682,3455,5379,3096,2730,2589,3256,3847,5082,4037,1355,6876,3540]),(108058,[3406,3730,451,4250,2220,5247,2673,5090,4188,998,1756,1934,3845,4427,1884,3389,4726,4719,3466,2821,3708,4035,3912,3456,2439,4735,4200,3478,3644,4796,1561,2874])]
private def n6_12 : LNR := [(106542,[3244,3838,3871,3831,4016,3260,3363,2938,3177,3288,2929,3771,2733,2766,3400,2932,3329,3347,3191,3553,2879,4791,3613,2850,3542,2874,3484,3910,3680,2824,2254,3064]),(110737,[1142,3791,3521,2908,2473,3785,4580,3779,566,1705,5627,4009,1995,3307,2857,5493,2011,4141,3706,3016,2504,4153,4012,1405,3658,4312,4386,2834,3869,5535,5183,4474])]
private def n6_13 : LNR := [(108318,[3739,3490,3689,3170,3536,3595,3051,4041,2461,3809,3845,3888,4307,2390,2838,3747,3442,2599,3291,3309,3648,3666,2406,4107,3157,3953,3733,3038,3441,2851,2831,3250])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 32 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 9437184 3511 394467872 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 9437184 3511 394467872 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 9437184 3511 394467872 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,2,3,4,5,7,8,10,11,12,13,15,16]
private def cSh7 : LNN := [[11,0,1,1,0,2,4,5,7,8,9,10,7,11],[0,11,0,1,1,6,3,4,11,7,8,9,8,7],[1,0,11,0,1,5,2,3,10,11,7,8,9,8],[1,1,0,11,0,4,6,2,9,10,11,7,10,9],[0,1,1,0,11,3,5,6,8,9,10,11,11,10],[2,6,5,4,3,11,1,1,2,3,4,5,7,8],[4,3,2,6,5,1,11,0,5,6,2,3,10,11],[5,4,3,2,6,1,0,11,4,5,6,2,9,10],[7,11,10,9,8,2,5,4,11,0,1,1,2,3],[8,7,11,10,9,3,6,5,0,11,0,1,6,2],[9,8,7,11,10,4,2,6,1,0,11,0,5,6],[10,9,8,7,11,5,3,2,1,1,0,11,4,5],[7,8,9,10,11,7,10,9,2,6,5,4,11,0],[11,7,8,9,10,8,11,10,3,2,6,5,0,11]]
private def cU7 : LU1 := [[(1,6,7,20000),(1,6,7,20000),(5,8,12,20000),(5,9,13,20000),(5,8,12,20000),(5,9,13,20000),(1,6,7,20000),(1,6,7,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(5,8,12,20000),(3,11,12,20000),(1,8,13,20000),(1,8,13,20000),(3,11,12,20000),(5,8,12,20000),(5,9,13,20000),(5,9,13,20000),(7,10,12,20000),(7,10,12,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000),(1,8,13,20000),(1,8,13,20000)],[(2,6,7,20000),(2,6,7,20000),(2,6,7,20000),(2,6,7,20000),(5,6,9,20000),(6,8,13,20000),(6,8,13,20000),(5,6,9,20000),(5,7,10,20000),(7,11,12,20000),(7,11,12,20000),(5,7,10,20000),(5,6,9,20000),(5,7,10,20000),(5,9,12,20000),(5,10,13,20000),(5,9,12,20000),(5,10,13,20000),(5,7,10,20000),(5,6,9,20000),(5,9,12,20000),(5,9,12,20000),(5,10,13,20000),(2,11,12,20000),(2,11,12,20000),(5,10,13,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000),(6,8,13,20000),(6,8,13,20000)],[(6,9,13,20000),(6,9,13,20000),(7,8,13,20000),(7,8,13,20000),(5,10,12,20000),(5,11,13,20000),(5,10,12,20000),(5,11,13,20000),(5,10,12,20000),(5,10,12,20000),(5,11,13,20000),(4,8,13,20000),(4,8,13,20000),(5,11,13,20000),(7,8,13,20000),(4,8,13,20000),(4,8,13,20000),(7,8,13,20000),(6,9,13,20000),(6,9,13,20000)],[(7,8,12,20000),(7,8,12,20000),(5,11,12,20000),(5,11,12,20000),(6,10,13,20000),(6,10,13,20000),(5,11,12,20000),(5,11,12,20000),(7,8,12,20000),(7,8,12,20000),(6,10,13,20000),(6,10,13,20000)],[(5,8,13,20000),(5,8,13,20000),(6,11,13,20000),(6,11,13,20000),(7,9,12,20000),(7,9,12,20000),(5,8,13,20000),(5,8,13,20000),(7,9,12,20000),(7,9,12,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(59227,[3002,3631,2746,2837,2637,2728,2647,2087,2594,3100,2715,2683,2907,2410,2527,2246,3346,2368,2014,2071,2970,2961]),(59510,[3199,4176,2267,2124,1627,1469,1940,3846,2071,1929,2846,2643,1465,3576,1878,2472,2363,4163,3143,3740,3341,3232]),(63941,[3793,1584,2823,4385,1677,3228,2773,3805,4275,3630,2783,2104,3536,1329,2083,2071,2022,3557,2736,3046,2992,3709]),(64114,[3660,1691,3430,3959,1931,3204,3000,3695,4211,3608,2741,2012,3287,1109,2174,1949,2173,3691,2741,3185,2486,4177]),(59441,[2640,4384,2355,2019,1821,1108,1957,4123,1822,1973,3136,2591,2055,3369,1975,2142,2365,4161,3372,3712,2837,3524]),(57589,[1587,1380,3129,1554,4410,1661,1551,2826,3875,3488,1815,2982,2506,2138,2544,1902,2986,2136,2433,4279,4790,1617]),(57715,[4331,2297,2013,3221,4054,2734,1706,2806,1017,4096,2254,3323,2290,2280,3940,2941,1064,2932,2884,2511,1207,1814]),(61021,[981,1490,2658,2956,2253,4097,1722,3897,1618,2945,3486,2379,2399,3245,4221,3771,3481,2681,1776,1912,2999,4054]),(67440,[2646,3212,3333,2353,1876,2411,4831,3676,3310,3869,2970,5372,2544,2112,3233,3984,2889,3591,2526,1803,3340,1559]),(63611,[2347,3770,3805,4197,3765,3478,4180,3837,2160,1706,2211,1660,2296,2731,2861,3029,1664,1662,3782,1890,4017,2563]),(77462,[3915,4211,3122,3311,3896,3777,3071,2784,2727,3048,3547,3601,4241,3398,4192,3036,3348,2896,2602,4897,3800,4042]),(58765,[2415,1602,3335,3815,2251,2408,3878,1170,1886,982,1850,2541,3980,3561,2969,2578,3508,4329,2222,3461,2079,1945]),(66316,[1678,3738,3576,2603,1641,1616,3597,3675,3277,4119,3137,4824,4090,2638,3224,3636,2852,2947,3571,1960,2436,1481]),(60369,[2559,2211,1730,2279,3420,2445,3279,1773,2864,2030,2494,3931,2909,2312,1705,4270,2751,1596,4036,2754,2265,4756])]
private def n7_1 : LNR := [(59832,[2868,3399,2952,2471,2902,3072,2654,2266,2458,2995,2641,2963,2829,2344,2522,1963,3388,2650,2148,2026,3132,3189]),(59564,[3276,4083,2069,2172,1855,1720,1825,3900,2045,1640,2771,2928,1414,3388,2118,2424,2293,4328,3246,3593,3348,3128]),(64030,[3784,1506,3058,4313,1793,3215,2843,3703,4387,3336,2996,2257,3202,1372,2265,1925,2123,3531,2650,2910,2864,3997]),(65028,[3663,1604,3372,4566,2173,3207,2469,3583,4172,3220,2802,2729,3069,892,2189,2027,2425,3873,3271,3057,2530,4135]),(61495,[1924,4025,2176,1227,3337,5459,2676,2463,4661,2132,3198,1519,2820,2019,2885,3417,2817,3680,2983,3271,1113,1693]),(62201,[4102,2131,5305,2060,1375,3586,1872,1952,3003,2963,3422,3277,2473,4519,2252,3288,2369,1295,3471,2615,2383,2488]),(57948,[4127,2346,1941,3110,4109,2961,2308,3125,719,4009,2875,3488,2643,2685,3757,2146,1059,2619,2906,2466,899,1650]),(57489,[2532,1750,677,1710,3115,2289,3704,1888,2957,2103,2531,3564,3670,2771,1437,4347,1954,1631,3071,2499,2628,4661]),(66859,[2531,3186,3296,2459,1950,2072,4786,3820,3175,3826,3146,5053,2657,2145,3098,4005,3114,3570,2599,1808,3028,1535]),(63480,[2639,3864,3708,4002,3848,3129,4092,4162,2473,1648,1894,1356,2640,2711,3011,3172,1896,1512,3674,1664,4035,2350]),(78003,[4071,4273,2879,3460,3496,3742,3098,2483,2811,3427,3015,3420,4012,3555,4548,3317,3581,2829,2719,5160,4130,3977]),(62092,[1951,3794,4483,4508,3689,2785,3919,3185,2193,2202,1762,1838,1446,2184,2095,3431,2555,1405,3751,3068,3088,2760]),(66248,[2609,3101,2984,2653,2154,2311,4658,4488,3412,3436,2727,4875,3170,2712,2487,3579,3646,3094,1964,2264,2489,1435])]
private def n7_2 : LNR := [(60541,[3122,3419,2753,2594,3006,3169,2602,2289,2712,2858,3114,2822,2878,2483,2390,2104,3356,2714,2145,1849,3289,2873]),(58859,[2908,4081,2429,1676,1891,1508,2054,4116,2101,1790,2951,2487,1629,3260,2265,2235,2067,4261,2779,3729,3240,3402]),(63943,[3854,1556,2878,4385,1856,3311,2828,4069,3985,3403,3060,2318,3360,1249,1743,1917,2550,3462,2928,3176,2303,3752]),(65123,[807,1797,2858,3033,3050,3811,1678,4236,1844,4051,2640,2298,2872,4379,3844,3929,3652,3533,2021,1454,2971,4365]),(59783,[1864,1291,2928,2331,4047,2312,1987,2778,3768,3383,1948,3433,2223,2676,2530,1990,3213,2021,2683,4295,4658,1424]),(62082,[4138,2121,4836,2036,1194,3158,1827,1926,3260,2998,3528,3059,2532,4716,2670,3174,2159,1215,3743,2508,2791,2493]),(60503,[2486,1530,3498,3252,2592,2904,4077,835,1722,1535,2115,2415,3848,3859,3009,2219,2972,4956,2567,3138,2692,2282]),(59950,[2813,1817,1284,1542,3693,2307,3783,2037,2844,2063,3089,3538,3618,2718,1653,4081,1857,2089,3390,2430,2686,4618]),(67176,[2265,3181,3751,2274,2186,1821,4554,3823,3019,3545,3733,4956,3053,1838,3274,3829,3175,3537,2916,1832,2762,1852]),(63338,[2519,3878,3872,4314,3655,3291,4048,4017,2394,1570,1675,1660,2456,2607,2839,3298,1786,1484,3669,1906,3965,2435]),(74502,[4234,4275,2240,3420,3197,3718,3442,3379,2953,3437,2592,3567,3882,3779,3231,3203,3877,2281,2083,5190,3279,3243]),(62162,[3077,3727,3417,3402,3589,2328,4564,3422,2776,2574,1313,775,2272,2699,3484,3153,2232,1559,3559,1891,3557,2792])]
private def n7_3 : LNR := [(60274,[2843,3549,2940,2719,3011,2860,2561,2111,2700,2847,2941,2899,2813,2383,2557,2109,3459,2667,2188,1912,2988,3217]),(58749,[3221,3995,2150,1949,1815,1119,2006,4117,2104,1655,2730,2539,1375,3326,2478,2416,2486,4137,2980,3507,3183,3461]),(59313,[4665,2254,2777,2549,5054,2666,1518,3110,1126,3682,2307,3506,2461,1911,3952,3088,1496,3075,2772,2333,1080,1931]),(60887,[2121,3969,1901,2114,2940,4952,2248,2221,4747,2327,2234,2027,2274,2249,2722,3717,2880,3696,2982,3392,1632,1542]),(57172,[1576,1277,2696,2457,3614,2546,2204,2482,3617,3258,2337,3604,1686,2898,2685,1377,2602,1723,2022,4401,4517,1593]),(77107,[3911,4398,2872,3455,3536,3716,3271,2533,2761,3411,3531,3448,4101,3654,4448,2983,3045,2628,2605,5097,3761,3942]),(59034,[2574,1457,3270,3372,2335,2628,3793,1179,1752,1161,2419,2346,4057,3554,3040,2348,3220,4394,2470,3162,2584,1919]),(59702,[2614,1965,1109,1900,3472,2518,3488,1876,2921,2101,3030,3931,3664,2864,1459,3965,1675,2036,3654,2430,2605,4425]),(67636,[2389,3295,3658,2379,2066,2037,4801,3537,3186,3940,3271,4878,2717,1941,2930,3991,3198,3817,2911,1986,3196,1512]),(56656,[2832,1674,2925,3030,1950,1903,3698,1232,1695,1881,1700,1208,4014,2976,3174,3202,3651,4124,2163,3164,2674,1786]),(73491,[3952,3990,2425,3666,3044,3327,2857,2818,2789,2525,3996,3489,4158,3127,4420,3331,3321,2056,2264,4820,3736,3380])]
private def n7_4 : LNR := [(60413,[3072,3194,2634,2833,3150,2698,2586,2202,2703,2694,3734,2752,2733,2458,2693,2081,3402,2562,2365,1938,3058,2871]),(62489,[4197,2307,5154,1781,1707,3553,1451,2808,3420,2609,3244,2861,3429,4920,1910,2957,2267,1197,3079,2510,2666,2462]),(64208,[1450,2026,2361,3271,2555,3572,1801,3733,2180,4026,2909,1977,2494,3816,3428,4476,3698,3523,1951,1648,3460,3853]),(59229,[1786,3983,1896,1727,2161,4841,3295,1920,4522,2773,3093,1734,2145,2540,3363,2959,1899,3393,2471,3159,1664,1905]),(62339,[2086,4169,3911,4105,3599,3186,4071,3899,2326,1832,1870,1592,2639,2468,2507,2990,1906,1443,3457,1982,3735,2566]),(76141,[4015,4319,3026,3307,3435,3659,2845,2506,2666,2982,3293,3326,4107,2974,4315,3527,3580,2820,2886,4962,3887,3704]),(58986,[2480,1524,3468,3302,2467,2859,3835,1327,1770,975,2074,2669,3897,3569,3071,2111,3315,4229,2340,3266,2321,2117]),(59954,[2817,2113,1224,1797,3562,2283,3348,2037,3164,2126,2560,3528,3732,2640,1282,4428,2115,2175,3409,2475,2731,4408]),(61447,[2668,1709,1373,2207,3780,2213,3865,1892,2867,2451,3586,3279,3103,3037,1506,4143,1723,2250,3782,2925,2465,4623]),(59617,[2261,1682,3423,3563,2533,2394,3486,1361,2124,1440,1957,2490,4473,3633,3017,2300,3248,4486,2530,2943,2324,1949])]
private def n7_5 : LNR := [(63022,[2912,2932,2024,3785,2856,2905,2297,2270,3182,2611,3134,3409,2308,3142,2841,3357,3091,2478,3094,2755,3095,2544]),(64009,[3830,1706,1829,3273,1164,3571,3381,3485,2873,3732,2755,2409,3121,1503,2705,1151,3615,3165,5224,2785,3317,3415]),(61999,[3513,2018,2385,3943,902,3414,2746,3540,3392,3554,2994,2297,3243,975,2775,1499,2556,3006,3717,2903,3185,3442]),(59619,[681,2553,2922,2769,3545,947,2196,2607,3831,4673,2245,2846,3649,3301,2224,1631,2404,2448,3080,3923,3397,1747]),(62791,[3634,2846,5640,2157,1896,2974,2321,1646,2634,3620,2548,2842,2058,3481,1458,3652,3623,1617,3969,3148,1844,3183]),(57960,[4140,2542,1616,3063,3556,3065,3080,4119,1133,3848,2074,3349,2815,3139,2701,2482,2391,1809,1679,3286,604,1469]),(60423,[2048,1886,2325,2791,2171,2273,2649,3113,2244,4344,2243,719,2198,3573,4052,4539,3655,3014,1764,1855,3081,3886]),(67326,[3030,3026,3685,1922,2046,1983,5044,3640,3829,3021,3084,5660,2278,1948,3932,3675,3102,3767,2179,1441,3231,1803]),(64493,[1811,4244,4137,4580,3708,3558,4599,3887,2487,1551,2209,1721,2342,3054,2901,2546,1224,1617,3726,1840,3923,2828])]
private def n7_6 : LNR := [(63670,[3183,3131,2724,3312,3616,2594,2637,2478,3319,2626,3720,2876,2859,2959,2717,2372,3343,2886,2835,1859,2943,2681]),(59550,[3031,4059,2425,2486,2006,931,1662,4133,2316,1520,3085,2611,1561,3387,2170,2685,2405,4180,3378,3580,2632,3307]),(64690,[1231,1774,2802,3063,2949,3807,2045,4179,1791,3725,3255,2408,2517,3997,3127,3808,4288,3139,2165,2150,2568,3902]),(61286,[2135,3845,2114,1275,2969,4718,3516,2711,4466,2845,2817,1487,2444,2807,2968,2757,2795,3321,2916,3194,1376,1810]),(57355,[1454,1749,2534,1854,3512,1945,2178,2911,3118,3338,3242,2505,2896,2168,2848,1795,2839,1603,2499,4253,4650,1464]),(62225,[2946,3067,4691,2260,1307,3005,1636,2295,3030,3540,3156,2920,3981,4352,2502,2792,2170,1453,4039,2431,2206,2446]),(56922,[2747,1264,2983,3599,2073,1707,3390,1849,2471,750,2194,2059,4195,2949,3610,3257,3956,3201,2015,3330,1678,1645]),(60440,[2696,2098,1318,1413,3963,2551,3829,2017,2812,2066,2766,3793,3767,2909,1372,3963,1679,1943,3121,2597,2753,5014])]
private def n7_7 : LNR := [(61642,[2869,3328,2463,3868,2913,2455,2608,1916,2960,2857,3180,2955,2418,2710,2695,2959,3593,2440,2637,2390,2667,2761]),(58511,[4567,2398,2451,2472,4176,2420,1900,2904,1673,3941,1345,2638,2625,2071,4298,3246,2073,2849,2878,2264,1462,1860]),(65573,[1471,1489,2854,2826,3402,3452,1777,4185,2229,3537,3746,1874,2426,3809,3524,4336,3951,3400,2409,2037,2988,3851]),(62391,[1476,4341,2460,1997,2976,4519,2385,2540,4801,2884,2774,2137,3042,2821,3102,2862,2436,3497,3242,3070,1197,1832]),(58712,[1368,1857,3656,2252,4360,1948,2193,2754,3525,3623,2364,2855,1947,2353,2005,1722,3160,2045,2471,4637,3513,2104]),(76862,[4078,4467,3003,2661,3570,3683,3292,2669,2680,2984,2966,3387,4430,2959,4520,3177,3870,2506,2582,5098,4039,4241]),(61505,[2803,1884,3189,3068,2642,2504,3637,1143,1371,2106,2593,1759,4462,3247,2254,3156,3289,5095,3324,3106,3406,1467])]
private def n7_8 : LNR := [(62387,[3290,2986,2404,3414,3306,2433,2891,2368,3406,2779,3637,2662,2453,3074,2766,2390,3296,2772,2528,1963,2834,2735]),(59343,[2689,3889,2869,2046,2136,960,1865,4139,2929,1130,2752,3047,1655,3348,3194,2190,2233,3705,2785,3416,2594,3772]),(63934,[3605,1793,2582,3729,1488,3658,2792,3745,3518,3368,2427,2665,3299,1295,2445,1176,3324,3201,4400,2857,2791,3776]),(62456,[3499,1549,2711,3796,1455,3632,3041,3678,3358,3272,2199,2982,3008,1216,2652,1088,3328,2805,3571,3007,2435,4174]),(57593,[1519,1698,2056,2176,3605,2337,1987,2335,3484,3912,1864,3247,2382,2717,2753,1506,2803,2127,2566,4071,5099,1349]),(61442,[4356,2132,4973,1732,1283,3089,1805,2594,3173,2889,3727,2527,2894,4394,2034,3459,2432,1186,3398,2629,2689,2047])]
private def n7_9 : LNR := [(61988,[2979,3335,2604,3354,3363,2612,2715,2246,3212,2861,3176,3048,2568,2844,2575,2090,3589,2658,2360,2002,2752,3045]),(59545,[3229,3787,2324,2158,1893,1023,2162,3906,2869,1432,2513,2884,1101,3610,3106,2285,2540,3765,3035,3677,2675,3571]),(62343,[3759,1343,2302,3464,1111,3787,3382,3760,3370,3431,2722,2479,2961,1366,2750,1067,3053,2677,3757,3040,2860,3902]),(59906,[1822,4056,1996,2030,2476,4795,3103,1681,4359,2998,3468,1526,2076,2477,3274,2991,1667,3632,2863,3168,1541,1907]),(58826,[1334,1653,3185,2248,4312,1479,1554,2776,3909,3508,2304,2895,2777,2066,2787,2190,2789,2141,2822,4298,4182,1617])]
private def n7_10 : LNR := [(61471,[3127,3212,2481,3330,3165,2515,2840,2114,3199,2948,3392,2754,2437,2885,2614,2250,3517,2686,2280,1992,2849,2884]),(58779,[3266,3669,2356,1668,1945,998,2039,3963,2748,1469,2845,2653,1641,3407,3544,2148,2002,3883,2729,3147,3070,3589]),(63184,[699,2047,2745,3194,2500,3972,1900,3661,1809,3957,2960,2409,2513,3891,3594,3638,3002,3444,1643,1802,3270,4534]),(61046,[1869,4021,2038,1963,2617,4898,2563,2326,4417,2408,3085,1834,2203,2152,2876,3574,3061,3362,3221,3641,1315,1602])]
private def n7_11 : LNR := [(61752,[2801,3189,2605,3506,3104,2488,2602,1931,2989,2778,3871,2760,2503,2598,2955,2378,3164,2717,2886,2106,2934,2887]),(58010,[4013,2604,2461,3406,4305,3082,1636,3057,768,3681,2140,3810,2383,2029,3542,2911,1226,2967,2670,2598,1191,1530]),(65305,[1498,1856,2577,3161,3090,3581,1717,4022,2465,3863,2512,2125,2574,4304,3710,4006,4443,3168,2101,1579,2849,4104])]
private def n7_12 : LNR := [(60300,[2901,3225,2941,2351,3310,2686,2733,2965,2571,2801,3633,2452,3115,2422,2098,2369,3417,2518,2070,2308,2728,2686]),(61067,[3285,4144,2246,2252,2273,839,1976,3909,2810,1864,2583,2725,1885,3937,2697,1673,2508,4426,3528,3069,2634,3804])]
private def n7_13 : LNR := [(58593,[2565,3472,2907,2615,2652,2664,2740,2199,2253,3035,3300,2669,2754,2277,2495,2117,3308,2404,2083,2276,2824,2984])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 22 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2830 176195800 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2830 176195800 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2830 176195800 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [110527,110335,130415,130423,1097183,1160175,1158135,114111]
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
private def l2P1000 : List Nat := [135,175,175]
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
  if 1415 <= ssq && ssq <= 1422 then
    let scb := gridSumCube G
    if 0 <= scb && scb <= 11366 then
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
private def lw_0 : List Nat := [312832,10432,408833,304833,416832,406432,413633,15232,308032]
private def lw_1 : List Nat := [44098,344899,58498]
private def lw_2 : List Nat := [218432,104832,116833,307232,16032,205633,148098,454498,448899]
private def lw_3 : List Nat := []
private def lw_4 : List Nat := [8033,213632,109632,355298,48099,251298]
private def lw_5 : List Nat := [245699,157698,444898]
private def lw_6 : List Nat := [414468,117668,24133,28134,324934,4068,211268,137733,231333,434533,438534,235334]
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [114432,208832,12833,5632,404033,317632,459298,147298,444099]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [17633,119232,204032,52899,252098,350498]
private def lw_11 : List Nat := [453699,449698,152898]
private def lw_12 : List Nat := [212068,230534,107268,429733,339334,18468,424134,409668,232133,32934,127333,38533]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [411232,309633,412032,356098,246498,156899]
private def lw_15 : List Nat := [48898,53698,349699]
private def lw_16 : List Nat := [206468,108068,439333,13668,128133,419268,33733,226533,236134,334534,428934,27334]
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [57699,256898,345698]
private def lw_19 : List Nat := [316068,126534,310468,335333,132134,315268,325733,131334,305668,336133,330533,136934]
private def lw_20 : List Nat := []
private def lw_21 : List Nat := [404868,37734,8868,433734,236933,112868,329734,28933,216868,225734,132933,424933]
private def lw_22 : List Nat := []
private def lw_23 : List Nat := [212071,316071,409671,4071,117671,310471,108071,206471,305671]
private def lw_24 : List Nat := [13671]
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
    exact l2_bound_core (gridOfPts bP0) bP0 27 200 16 16 7 4 135 bH0 bG0 rfl (by decide) ok2s_0
      (fun j hj => match j with
      | 0 => ok2_0_0
      | 1 => ok2_0_1
      | 2 => ok2_0_2
      | 3 => ok2_0_3
      | _ + 4 => by omega) g hg
  | 1 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP1) bP1 7 40 32 32 7 3 175 bH1 bG1 rfl (by decide) ok2s_1
      (fun j hj => match j with
      | 0 => ok2_1_0
      | 1 => ok2_1_1
      | 2 => ok2_1_2
      | _ + 3 => by omega) g hg
  | 2 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP2) bP2 7 40 16 8 7 3 175 bH2 bG2 rfl (by decide) ok2s_2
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2742 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 768 1028 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 768 983 22 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 2010 22 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 4165 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cB5 cA5 cSh5 cWK5 cBK5 cU5 16384 19160 40 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 3511 32 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2830 22 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
    (hlo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1422)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11366)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 →
      1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422 →
      0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11366 →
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
  have hφ_lo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11366 := by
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
    (hlo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1422)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11366)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1415 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1422) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (0 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11366) = true := by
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
    (hssq_lo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422)
    (hscb_lo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11366)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hssq_lo : 1415 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1422 := by rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 0 <= gridSumCube (gridOfSet S0) := Nat.zero_le _
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11366 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B3S2T1Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  Support14H2B3S2T1Proof.solution_aux
