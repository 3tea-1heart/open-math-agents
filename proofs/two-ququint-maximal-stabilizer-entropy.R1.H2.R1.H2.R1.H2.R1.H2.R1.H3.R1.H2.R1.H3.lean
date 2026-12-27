import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
namespace Support14H2B3S2T3Proof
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
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,8,10,11,13,15,16]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,4,5,7,8,10,7,11],[0,11,0,1,1,6,2,3,4,11,7,9,8,7],[1,0,11,0,1,5,6,2,3,10,11,8,9,8],[1,1,0,11,0,4,5,6,2,9,10,7,10,9],[0,1,1,0,11,3,4,5,6,8,9,11,11,10],[2,6,5,4,3,11,0,1,1,2,3,5,7,8],[3,2,6,5,4,0,11,0,1,6,2,4,11,7],[4,3,2,6,5,1,0,11,0,5,6,3,10,11],[5,4,3,2,6,1,1,0,11,4,5,2,9,10],[7,11,10,9,8,2,6,5,4,11,0,1,2,3],[8,7,11,10,9,3,2,6,5,0,11,1,6,2],[10,9,8,7,11,5,4,3,2,1,1,11,4,5],[7,8,9,10,11,7,11,10,9,2,6,4,11,0],[11,7,8,9,10,8,7,11,10,3,2,5,0,11]]
private def cU0 : LU1 := [[(5,10,13,20000),(5,10,13,20000),(6,7,11,20000),(6,9,13,20000),(6,9,13,20000),(6,7,11,20000),(6,7,11,20000),(7,11,12,20000),(7,11,12,20000),(6,7,11,20000),(8,11,13,20000),(8,11,13,20000),(6,9,13,20000),(3,11,12,20000),(3,11,12,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000),(7,11,12,20000),(8,11,13,20000),(3,11,12,20000),(3,11,12,20000),(8,11,13,20000),(7,11,12,20000)],[(5,7,10,20000),(7,9,13,20000),(7,9,13,20000),(5,7,10,20000),(8,11,12,20000),(8,11,12,20000),(5,7,10,20000),(5,10,12,20000),(5,10,12,20000),(5,7,10,20000),(5,10,12,20000),(3,11,13,20000),(3,11,13,20000),(5,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,11,12,20000),(3,11,13,20000),(2,11,12,20000),(3,11,13,20000),(2,11,12,20000),(8,11,12,20000),(7,9,13,20000),(7,9,13,20000)],[(8,9,13,20000),(8,9,13,20000),(5,11,13,20000),(5,11,13,20000),(6,10,12,20000),(6,10,12,20000),(5,11,13,20000),(4,9,13,20000),(4,9,13,20000),(5,11,13,20000),(4,10,12,20000),(4,10,12,20000),(8,9,13,20000),(4,9,13,20000),(4,9,13,20000),(8,9,13,20000),(6,10,12,20000),(4,10,12,20000),(4,10,12,20000),(6,10,12,20000)],[(8,9,12,20000),(8,9,12,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(7,10,12,20000),(7,10,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000),(8,9,12,20000),(8,9,12,20000),(7,10,12,20000),(7,10,12,20000)],[(5,9,13,20000),(5,9,13,20000),(6,8,9,20000),(6,11,12,20000),(6,11,12,20000),(6,8,9,20000),(7,11,13,20000),(7,11,13,20000),(6,8,9,20000),(8,10,12,20000),(8,10,12,20000),(6,8,9,20000),(5,9,13,20000),(5,9,13,20000),(8,10,12,20000),(8,10,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(68328,[3035,2326,3402,2519,3134,2810,2684,3487,2704,2822,2458,3036,3593,3359,3675,3077,3342,3537,3208,3099,3796,3225]),(64460,[4118,2663,1372,4145,2183,4157,3577,2842,3228,2184,1460,2508,2988,2069,2430,3316,3622,2862,3910,1693,3239,3894]),(60899,[1519,1318,3102,4364,1337,1963,3338,2013,2750,3762,3547,3781,3297,3391,3164,2162,2556,1901,3016,2310,3124,3184]),(61585,[1527,1298,3254,4363,1116,2129,3487,2204,2950,3425,3358,3803,3119,3842,3202,2305,2333,1868,3194,2750,3027,3031]),(65172,[4083,2667,1672,4211,2005,4179,3384,3082,3441,2153,1310,2621,2901,2133,2218,3662,3589,2677,3842,2153,3181,4008]),(67928,[1597,3194,2567,2652,4059,4466,2872,2776,2646,4682,3056,1817,2682,3590,2171,3713,2626,2350,1899,3854,3537,5122]),(67448,[3557,3791,2803,3591,1367,3940,1733,2486,1698,2569,5236,2009,2730,2548,3341,3642,3299,3770,3141,4235,3951,2011]),(72216,[4140,2775,3204,2996,3516,3178,3449,5257,2853,4305,4936,3861,2607,3219,2053,2902,2418,3845,3559,1415,2322,3406]),(57977,[2737,2453,3769,2837,2348,2652,1437,2921,3042,3971,2048,2271,3269,1768,1786,1903,3783,4360,1782,3245,1063,2532]),(67054,[2074,3839,3385,2855,3081,3646,2392,4414,4751,1829,3619,3055,2915,1786,5143,2580,3076,1476,2634,2983,2191,3330]),(62371,[3232,2798,1258,4227,4683,1078,2031,3625,2661,2794,2833,2836,1536,3755,3342,3782,3723,2360,2082,2940,2876,1919]),(68457,[2947,3791,3399,4062,4643,3826,2975,2609,2916,2018,2909,3974,5176,3103,1277,1823,2022,2666,3342,3734,3690,1555]),(68022,[2533,3557,3467,2709,2632,3539,2131,4156,5109,1445,3573,3855,2380,2418,4423,2449,2856,2020,3200,3990,1960,3620]),(73290,[3593,4700,3764,3007,2410,2504,4814,2697,3625,4009,2110,2906,3822,4295,3722,4601,3352,2736,2974,3574,1680,2395])]
private def n0_1 : LNR := [(68119,[2953,2287,3599,2607,3294,3043,2811,3291,2735,2961,2584,2874,3421,3096,3684,2933,3655,3425,3109,2898,3973,2886]),(65094,[4263,2751,2094,4326,2472,4182,3376,2892,3344,2181,1615,2475,2626,2096,2275,3227,3734,2524,4078,1432,3180,3951]),(61433,[1418,1525,3448,4559,1120,1918,3678,2430,3059,3492,3398,3289,3235,3759,3081,2291,2468,1892,2978,2406,3183,2806]),(61775,[1374,1407,2973,4353,1173,2194,3623,2376,2958,3780,3379,3705,3144,3674,3351,2347,2327,1919,2948,2542,3285,2943]),(56341,[2829,3240,2962,903,2383,4112,2453,1904,2363,1877,2868,2942,2148,4542,3406,2992,1755,3165,2435,771,2286,2005]),(69144,[1682,3017,3280,3141,4013,4767,2841,2854,2656,4316,2790,1858,2413,3743,2293,4002,2307,2381,1985,4345,3259,5201]),(66285,[3830,4043,2383,3150,918,3490,1913,2693,2113,2780,5062,1993,2760,2308,3254,3476,2996,3702,3060,4214,4198,1949]),(73207,[3999,2301,3220,2967,3625,3448,3170,4983,2540,4236,4913,4206,2727,3581,2170,3080,2468,3967,3904,1921,2078,3703]),(74531,[3901,4644,3434,2859,2869,2678,3452,1762,3789,4967,1966,4061,3985,3551,4238,4398,3292,2801,3633,3489,2085,2677]),(65753,[2213,3461,2654,2402,3198,3603,2474,4257,4577,1949,3818,3083,3230,1576,5053,2526,3091,1431,2811,3115,1970,3261]),(62302,[1981,2600,3612,2009,3744,1499,3946,2527,3186,2244,3081,3209,1768,956,1911,4910,1881,3307,4235,3433,3587,2676]),(64339,[3347,3238,1377,4342,3976,799,2712,4044,2855,2458,2296,2455,2250,4153,3375,3798,3168,3193,1483,3416,2980,2624]),(63699,[2221,3027,1982,2052,2848,3540,2829,4402,4509,2111,3077,3175,3666,1502,4926,2165,2482,2206,2729,3579,1757,2914])]
private def n0_2 : LNR := [(68798,[3010,2455,3607,2477,3109,2881,2497,3226,2980,2864,2758,3085,3442,3349,3480,3047,3721,3425,3323,2917,3991,3154]),(65272,[4115,2708,1796,4073,2270,4213,3521,3015,3455,2164,1520,2419,2963,2385,1975,3443,3817,2456,4055,1737,3217,3955]),(59989,[1464,1415,3252,4215,1071,2124,3461,2303,2782,3700,3299,3516,3223,3369,3274,2331,2272,1733,2844,2213,3377,2751]),(58326,[2814,2756,3505,2847,2217,2558,933,2891,3495,4206,1764,2573,3228,1559,1819,2232,3478,4575,1548,3153,1308,2867]),(57188,[2616,2849,2518,1195,2761,4306,2771,1890,2117,1685,2561,2648,2240,4780,3539,2989,1856,3704,2741,1470,1814,2138]),(68634,[1935,3053,3296,3024,4269,4692,2865,2607,2906,4865,2949,1666,2119,3316,2719,3467,2254,2268,1849,3894,3955,4666]),(66611,[3771,3896,2608,3343,999,3687,1928,2375,1870,2408,5315,2407,2597,2777,2820,3571,3447,3461,3060,4482,3587,2202]),(68209,[2570,3799,3294,4267,4505,3827,3244,2723,2840,1753,2380,4204,4864,3199,1806,2011,1814,3234,2693,3860,3703,1619]),(73523,[3892,5001,3382,2889,2799,2652,3731,1695,3447,4948,2068,3976,3857,3487,4299,4124,3369,2479,3571,3092,2115,2650]),(61255,[3298,2468,1023,3814,4689,954,1953,3495,2651,2438,3069,2749,1950,3933,3115,4105,4153,2001,1917,2968,2735,1777]),(61271,[2524,2342,2942,1703,3560,1831,3702,2674,2617,2595,2734,2986,2394,1081,2529,4384,1348,3114,4556,3586,3282,2787]),(65167,[3102,2970,844,4401,4565,1127,2663,3414,2555,3141,2800,3193,1768,3402,3814,2973,3618,3811,2396,2978,3070,2562])]
private def n0_3 : LNR := [(68897,[2825,2543,3629,2643,3165,2819,2758,3372,2733,2551,2653,3111,3408,3464,3481,3086,3836,3490,3236,3065,3784,3245]),(65015,[3943,2903,1972,4179,2251,4073,3224,3030,3490,2062,1347,2529,2898,2328,2036,3582,3662,2416,4156,1777,3075,4082]),(72865,[3930,2542,3237,2871,3346,3546,3414,5423,2617,4467,4618,4120,2597,3678,2182,3017,2293,3856,3901,1735,2128,3347]),(58173,[2596,2447,3669,3209,2457,2734,1498,3043,2518,3834,1782,2080,3292,1722,1925,1984,3685,4619,1926,3479,846,2828]),(56463,[2973,3110,2908,1115,2298,3943,2711,2284,2617,1941,2219,2556,2099,4518,3476,2866,1282,3481,2333,1069,2663,2001]),(67887,[1856,2907,3039,2811,3894,4622,2609,2586,2653,4661,2862,2115,2192,3484,2410,3688,2494,2389,1772,4051,3701,5091]),(61580,[2031,2558,3348,1907,3562,1579,4024,2501,3426,2585,2984,3087,1826,700,2228,4355,2001,3708,3909,3232,3780,2249]),(66990,[2939,3631,3154,3971,4601,3817,3112,2834,2672,2266,2590,3784,5284,2855,1732,2094,1764,2693,2723,3367,3675,1432]),(65975,[1908,3723,2842,2698,3292,3579,2449,4373,4582,1969,3636,3354,3158,1263,5343,2409,3174,1495,2301,2877,2051,3499]),(66747,[2897,4090,2820,3981,4697,3326,2880,1482,3000,1705,3329,4418,4109,2776,1898,1339,2649,3639,2573,3034,3457,2648]),(62562,[2448,2572,4318,2219,3861,1993,4037,2333,3088,2530,3552,2529,1375,1084,2347,3975,2417,2932,4389,3064,3457,2042])]
private def n0_4 : LNR := [(68705,[2888,2446,3658,2709,3068,2900,2672,3535,2820,2663,2519,2958,3448,3442,3618,3117,3550,3536,3368,3073,3755,2962]),(65733,[3719,4097,2371,3144,675,3660,1720,2728,1972,2698,5032,2199,2626,2444,2957,3396,3159,3630,3205,4310,4035,1956]),(73408,[3836,2368,3284,3116,3545,3720,3387,5124,2703,4265,4964,4191,2295,3683,2187,3041,2439,4058,3936,2020,1804,3442]),(57937,[2842,2445,3570,2959,2133,2486,1675,3049,3023,4055,1670,2498,3256,1613,1937,2068,3538,4652,1185,3407,1217,2659]),(56701,[2956,3076,2665,1120,2608,4077,2580,1871,2247,1769,2666,2667,2364,4509,3463,3092,1465,3553,2407,1069,1999,2478]),(62560,[3394,2850,1441,4130,4814,969,1571,3138,3014,2739,3123,2822,1439,3909,3112,3650,3871,2367,2236,2886,3007,2078]),(61736,[2092,2334,3168,1785,3609,1728,4096,2714,3421,2666,2804,3400,1898,975,2022,4404,1798,3588,4179,3618,3402,2035]),(74122,[3928,5159,3356,2899,3128,2667,3791,1607,3234,5185,2230,3794,4151,3078,4766,3982,3407,2688,3661,2658,2330,2423]),(71054,[4219,4756,4803,3215,3407,2262,3759,2241,2787,4445,2261,2728,3255,3479,3658,3623,3478,1748,3762,2749,1807,2612]),(68510,[3064,4255,3587,3624,3851,3427,2876,2472,3907,1933,2682,4608,3688,3543,1273,1604,2360,2774,2454,4074,4199,2255])]
private def n0_5 : LNR := [(66078,[3832,2792,3332,2290,3035,2660,3093,3159,2358,2426,2587,3366,3066,2801,3256,2708,2976,2988,2723,3505,3314,3811]),(67367,[4577,2173,2447,3523,2680,4159,4626,2447,4478,2683,2571,1778,2561,2548,2361,2760,4437,3033,2792,2112,3611,3010]),(62090,[2541,1835,3298,4309,1855,1459,3198,1780,3511,3192,3853,2706,3581,3491,3451,1872,1410,2135,3171,2726,2739,3977]),(62793,[2467,1831,3321,4194,1973,1320,3379,1677,3570,3154,4023,2784,3456,3732,3346,1868,1785,2364,2986,2884,2828,3851]),(67930,[1282,3583,2669,2533,3603,4185,3003,2692,3004,4250,2634,2384,1778,4111,2267,2852,3042,2544,2690,4276,4055,4493]),(68999,[3094,4285,2483,3844,1060,3066,3132,3180,2031,2306,4680,2225,3451,2635,3243,4656,3049,4202,2291,3922,3474,2690]),(60511,[1965,3204,3428,3733,3219,2520,2018,2364,2146,3242,2224,2578,2919,1631,2430,1566,4340,5076,2460,2611,1667,3170]),(69679,[1754,2776,3286,3005,3609,4278,3030,4322,4340,1732,3623,2763,3191,2192,5886,2246,3586,2288,3440,3925,1734,2673]),(60479,[3639,2171,741,3887,4610,1137,1686,3332,2408,2892,2681,3320,1802,3971,3076,3902,3841,1493,2288,3399,2249,1954])]
private def n0_6 : LNR := [(66278,[3914,2649,3516,2112,3197,2580,2747,2947,2580,2505,2916,3447,3192,3025,3025,2876,3292,2680,2791,3457,3250,3580]),(67464,[4722,1750,2179,3958,2728,4407,4485,2636,4236,2281,2000,1939,2928,2656,2557,2990,3929,2982,3225,2636,3229,3011]),(60757,[2875,1969,2772,3858,1822,990,3157,1822,3563,3526,3954,2439,3490,3427,3381,1825,1255,2206,3072,2592,3009,3753]),(57088,[2212,3455,2696,1383,2331,3236,3311,2328,2346,1362,2897,2516,3107,4563,2800,3593,2427,3092,2024,1070,1945,2394]),(65273,[1569,3239,2153,2062,3863,4216,2885,2800,2523,4864,2907,1918,2706,3217,2038,3072,3062,1569,2606,3643,3999,4362]),(68931,[3947,3454,3910,3037,3081,2825,3437,5420,2502,4264,4220,3184,2078,3269,1845,2428,2507,2643,4096,1359,2513,2912]),(73362,[3820,5282,3532,3144,2792,2564,3971,1749,3465,5059,2006,4035,3806,3040,4344,4276,3379,2458,3052,2841,2193,2554]),(66863,[1814,3749,3228,2893,3317,3846,2536,4533,4226,1618,3104,3106,2932,1428,5960,2207,2852,2146,2603,2965,2470,3330])]
private def n0_7 : LNR := [(66038,[3658,2632,3528,2373,3106,2683,3014,3061,2183,2489,2802,3512,3130,2782,3280,2783,3306,2709,2623,3214,3524,3646]),(67560,[4482,2022,2048,3567,2606,4205,4412,2304,4477,2377,2444,2322,3020,2756,2103,3031,4605,2738,3264,2362,3120,3295]),(58182,[2723,2341,3328,2650,2605,2918,1511,2723,2589,3777,2023,2380,3242,1669,2276,1747,3722,4041,2744,3531,833,2809]),(59066,[2265,3597,3149,1816,2805,3926,3063,1544,2715,1560,3012,3374,1745,4259,3233,2744,2263,3823,2083,1134,2305,2651]),(69728,[3493,3795,2923,3510,965,3628,1557,2627,3147,2388,4667,3375,2114,3543,2678,3569,3639,3658,3299,4789,3737,2627]),(67184,[2592,3680,3071,3959,4500,3794,2994,2657,2629,1853,2982,4116,5482,3271,1261,2246,2163,2550,3027,3749,3318,1290]),(74468,[4285,5434,3348,2731,3174,2364,3246,1779,3382,5108,1938,3823,3910,3157,4194,4304,3219,2735,4226,2710,2418,2983])]
private def n0_8 : LNR := [(66496,[3661,2787,3460,2256,3030,2546,3291,3306,2312,2545,2658,3162,3333,2887,3373,2618,3245,3013,2580,3344,3575,3514]),(73674,[3368,3171,3150,3653,3645,3264,3688,4850,2443,3784,4425,3961,2613,3508,2728,2610,2860,4518,3798,1580,2272,3785]),(58305,[2443,2861,3857,2710,2302,2199,1624,3282,2921,3704,1956,1943,3576,2009,1545,2377,4249,3745,2418,2780,1247,2557]),(67710,[1327,3653,2226,2896,3177,4022,3888,3593,2675,4145,2424,1459,3045,3719,2343,3802,2574,2598,1989,4124,3543,4488]),(62533,[1808,2371,3719,2096,3778,1861,4382,2416,3566,2605,3054,2920,1717,600,2494,4562,2084,3825,3772,3062,3848,1993]),(68503,[2838,3422,3964,4551,4627,4106,2815,2872,3032,1975,2382,3829,4258,3601,1687,1710,1810,2751,3174,3985,3952,1162])]
private def n0_9 : LNR := [(66481,[3571,2419,3668,2567,3022,2667,3362,3243,2197,2688,2683,3331,3057,3010,3398,2907,3350,2778,2347,3372,3397,3447]),(66753,[4528,2245,1704,3725,2509,4215,4100,2240,4219,1872,2195,2757,2634,2537,2102,3036,4270,2924,3644,2593,2949,3755]),(63298,[2547,1418,3205,3984,2243,1509,3185,1850,3462,3148,3799,1799,3885,3869,3596,1910,1770,2346,4014,2933,2940,3886]),(64515,[1331,3963,1583,1330,3123,3622,3985,3403,2719,4631,2955,2191,2238,3552,1835,1476,3497,1948,2943,4200,4055,3935]),(66963,[4004,3710,2061,3465,934,3969,2170,2649,1432,3144,5363,2466,3026,2172,3438,3700,2910,3596,2732,4319,3855,1848])]
private def n0_10 : LNR := [(66923,[3468,2648,3776,2401,3017,2613,3608,3343,2440,2742,2889,3137,3052,3053,3314,2656,3623,2806,2451,3070,3682,3134]),(63685,[2438,1888,3196,4080,2046,1071,3256,2109,4388,3172,3631,2056,3658,3967,3380,1891,1686,3050,3067,2370,3560,3725]),(55944,[2762,3019,2921,1282,2466,4336,2536,1988,1914,1868,2329,2456,1886,4949,3728,2696,1631,3282,2549,1480,2239,1627]),(66098,[1581,4172,1960,1996,3824,3364,3282,2579,1805,3660,3306,1716,2783,3633,2121,2336,3173,2303,3680,4038,3179,5607])]
private def n0_11 : LNR := [(64686,[3495,2636,3123,2380,2690,2643,3699,3137,2374,2857,2629,3469,2798,2952,3296,2228,3086,2890,2380,3587,3364,2973]),(74786,[4124,2150,3002,3270,3554,3929,3746,5406,3067,4691,4920,4514,2634,3310,2235,3178,2459,4540,2926,1611,2209,3311]),(57200,[2746,2380,4588,3010,2340,2679,833,2733,2905,3737,1614,2312,3147,1799,1594,2339,3673,4217,1511,3274,762,3007])]
private def n0_12 : LNR := [(67407,[2858,2806,3155,2414,3137,2691,2142,3148,3256,2978,2896,2945,3661,3287,3111,3227,3670,3211,3444,2346,3809,3215]),(64632,[3664,2780,2262,4376,1886,3887,4046,3009,3480,2058,1511,2528,2220,2337,2312,2742,3895,2652,3838,1896,3409,3844])]
private def n0_13 : LNR := [(67716,[2766,2598,3172,2484,2934,2709,2645,3429,3370,3039,3206,2666,3727,3394,2952,3055,3952,3157,3288,2612,3806,2755])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 22 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2980 195368800 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2980 195368800 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2980 195368800 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,5,6,8,9,10,11,12,15,16]
private def cSh1 : LNN := [[11,0,1,1,0,2,3,5,6,7,8,9,7,11],[0,11,0,1,1,6,2,4,5,11,7,8,8,7],[1,0,11,0,1,5,6,3,4,10,11,7,9,8],[1,1,0,11,0,4,5,2,3,9,10,11,10,9],[0,1,1,0,11,3,4,6,2,8,9,10,11,10],[2,6,5,4,3,11,0,1,0,2,3,4,7,8],[3,2,6,5,4,0,11,1,1,6,2,3,11,7],[5,4,3,2,6,1,1,11,0,4,5,6,9,10],[6,5,4,3,2,0,1,0,11,3,4,5,8,9],[7,11,10,9,8,2,6,4,3,11,0,1,2,3],[8,7,11,10,9,3,2,5,4,0,11,0,6,2],[9,8,7,11,10,4,3,6,5,1,0,11,5,6],[7,8,9,10,11,7,11,9,8,2,6,5,11,0],[11,7,8,9,10,8,7,10,9,3,2,6,0,11]]
private def cU1 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000),(7,11,12,20000),(7,11,12,20000),(2,9,11,20000),(2,9,11,20000),(6,9,13,20000),(2,11,12,20000),(2,11,12,20000),(6,9,13,20000),(3,9,11,20000),(3,9,11,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(6,9,12,20000),(6,9,12,20000),(8,11,12,20000),(8,11,12,20000),(4,9,11,20000),(4,9,11,20000),(8,11,12,20000),(8,11,12,20000),(3,9,11,20000),(3,9,11,20000),(6,9,12,20000),(6,9,12,20000)],[(4,9,11,20000),(4,9,11,20000),(7,9,13,20000),(7,9,13,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000),(8,12,13,20000),(4,9,13,20000),(4,9,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(4,9,11,20000),(4,9,11,20000),(7,9,13,20000),(4,9,13,20000),(4,9,13,20000),(7,9,13,20000),(6,10,12,20000),(6,10,12,20000)],[(6,7,10,20000),(7,10,13,20000),(7,10,13,20000),(6,7,10,20000),(8,9,13,20000),(8,9,13,20000),(6,7,10,20000),(6,11,12,20000),(6,11,12,20000),(6,7,10,20000),(8,9,13,20000),(8,9,13,20000),(7,10,13,20000),(4,11,12,20000),(4,11,12,20000),(7,10,13,20000),(6,11,12,20000),(4,11,12,20000),(4,11,12,20000),(6,11,12,20000)],[(5,9,13,20000),(5,9,13,20000),(7,11,13,20000),(7,11,13,20000),(5,9,13,20000),(5,9,13,20000),(7,11,13,20000),(7,11,13,20000),(6,12,12,20000),(6,12,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(551986,[23052,16283,19126,19147,17152,23579,22372,24322,26593,18865,18058,22095,15982,22655,22206,20217,21435,19405,20842,26090,21063,21662,26711,24561,16994,21519]),(605365,[13569,31044,26026,23102,24697,14825,29438,14239,22695,18186,12955,19386,30893,17757,29195,29518,14153,23813,29288,26921,28776,19887,26719,29730,19047,29506]),(547821,[27702,19950,25057,19846,13277,21496,15917,8639,26625,15045,15338,26838,29432,28109,26050,16564,27707,13572,21231,13675,31823,31647,15355,12387,22791,21748]),(523237,[24179,17005,26694,17277,13079,16767,16339,9673,24525,14452,19644,29076,32177,27146,23787,15259,24513,9915,19090,16398,30989,28560,16075,11949,18970,19699]),(597654,[13392,32218,28269,24183,24402,12615,31078,15539,21844,16648,13472,20407,26176,15058,27810,28325,13905,21369,29151,26557,30994,20621,28479,28216,22094,24832]),(541952,[17644,30941,27767,19255,17661,22011,9583,20015,15841,18915,32866,19614,10892,14211,30332,24191,23763,21407,15109,17289,14319,30401,21563,23774,13329,29259]),(517611,[21748,11934,22525,8681,30863,24520,19844,22050,10362,18119,20530,13966,14205,25733,26164,26837,22344,18347,11342,17025,31970,6684,19459,21269,30174,20916]),(538428,[12108,22104,12472,27177,10592,15645,16727,22242,20477,18786,26962,15896,17214,25056,30619,13708,27942,26409,33014,27364,18818,13281,16791,16645,34385,15994]),(573164,[25252,9069,10909,36833,24478,23225,19695,20760,16841,20069,31864,19814,33652,11927,20016,22446,25962,25976,15302,20627,27697,19921,26976,23831,17392,22630]),(571945,[39441,30892,23409,21537,13967,14138,19414,30922,11690,34866,12081,26078,26182,20018,19856,27367,22996,21167,18375,28428,17652,17437,20511,15613,20670,17238]),(582545,[19049,18213,37107,21305,17822,25253,21935,29819,36314,21076,24804,20151,26293,20598,12574,27083,19573,27081,25606,9149,15668,14746,22796,15604,25832,27094]),(537424,[16544,29039,14284,12431,37688,20235,13268,28484,20239,8462,14660,31131,25335,21136,12220,12745,23354,29205,19262,21914,17147,26422,25882,17451,23082,15804]),(555354,[34057,25416,25858,14412,10906,14672,21716,24010,10471,33009,14261,24985,23900,11195,11220,24683,32962,27366,19286,29256,21492,18241,18839,23955,23255,15931]),(518025,[23079,17204,16485,18456,20012,20538,34995,25421,21115,24636,17282,9574,23793,17946,27289,14771,10384,25455,16628,14099,16003,35426,7962,24764,21189,13519])]
private def n1_1 : LNR := [(565185,[23830,16391,21217,19180,17109,23385,22568,23583,24999,19695,19817,25267,17833,21544,21628,16804,22101,20788,21049,28531,20408,21783,26468,26536,20545,22126]),(608216,[18834,34086,25314,24620,23461,13460,34157,15338,21770,14402,17189,20451,29255,17368,26474,25637,12183,25300,30776,26145,30029,19474,24893,28442,21542,27616]),(519921,[23346,19039,25253,19871,10940,23277,17100,8581,24748,14865,16256,32253,31819,25141,21976,15977,26660,10088,17538,13171,30617,24124,11458,15618,19453,20752]),(503002,[25617,16234,25269,17164,13758,14907,17913,5858,21727,12447,15448,30135,30198,23804,22051,15598,25956,10046,17109,13008,26820,29349,16109,14233,22309,19935]),(551717,[26171,9738,14442,35094,24179,22140,14530,19177,18220,18791,29378,13525,30803,7046,18907,19440,26320,27663,17489,22453,30878,20564,24914,20110,17318,22427]),(559109,[19752,30893,16726,10545,14584,21908,18689,19693,18108,21504,35324,17346,13479,19445,31114,27957,25921,23110,14370,13949,16837,32199,27887,20449,14014,33306]),(550798,[18229,22678,17544,23437,30075,18069,31779,21460,17245,30801,26588,16021,14333,29944,9987,9413,28841,10284,31148,18446,25298,20469,20861,19783,11116,26949]),(553511,[9557,25603,9607,26275,10362,16901,15844,23417,23461,22309,27360,22614,19808,26583,28526,19121,31504,26475,31152,21303,20170,12310,16228,21323,32231,13467]),(540269,[15743,15779,17587,26039,16855,21435,24500,30738,14738,23012,16485,17108,18861,24897,18562,19608,8318,28074,17634,20256,23273,41387,6586,25560,27278,19956]),(571486,[35190,30081,28127,21486,14854,13759,19386,30917,13571,35653,15302,21049,26710,12554,21315,25808,27507,18156,21834,28203,18661,20371,19312,16534,22673,12473]),(546190,[15661,14844,32521,13965,16826,22433,22682,32138,36155,21379,24158,18650,24895,15014,8512,25412,19811,26337,24752,7976,17831,14688,24503,12221,25203,27623]),(531405,[18323,12274,33563,17658,13722,18318,28417,23672,31885,21487,25606,10750,25471,26454,12409,24098,17001,27767,18609,10535,7755,16335,28388,13033,27890,19985]),(536893,[32424,28034,21980,24099,14242,13336,18257,29624,11010,34606,12356,23799,27509,18367,21030,26378,16943,15119,17572,32002,13774,17575,20187,10571,17481,18618])]
private def n1_2 : LNR := [(560173,[23919,17644,18829,18267,17392,24230,26889,25059,26614,20129,21707,24470,19722,21483,23442,16215,20444,18507,19323,26204,20456,20608,25480,23764,19269,20107]),(586161,[14300,34303,29384,25915,20312,16009,29228,14429,21324,17751,15685,15263,30083,17506,25258,22742,10636,20290,27786,25340,27729,17505,28340,33979,21071,23993]),(533384,[27251,19180,27223,22731,12462,22711,15257,9261,24011,11662,17583,25517,31725,27031,22469,18285,26907,7592,17870,16906,29458,28511,11712,17368,23426,19275]),(544189,[13598,25056,8112,24480,12353,13511,15413,21688,27120,22517,27830,15535,20002,25542,31439,17209,30048,26490,30698,19140,20188,12088,17750,20995,31831,13556]),(564518,[24479,8633,11580,33645,23795,20187,12449,21766,18048,25491,27851,21003,35202,17071,20469,21791,21134,30176,14137,16974,28904,19273,30876,22569,11888,25127]),(541178,[24725,14641,24335,11937,32444,25421,20107,24109,8861,22760,21676,18018,15049,24370,31240,21910,19879,13720,13962,13548,31616,5724,20087,25155,31863,24021]),(530726,[18367,23066,17622,23702,25695,16042,27568,21408,15024,26941,26181,18085,14388,31181,4181,11031,28226,13514,28386,19435,26346,17676,15774,23511,9951,27425]),(538244,[25004,25416,14981,23351,26583,28137,17111,6715,27889,25806,31304,25358,12126,20203,11043,26948,5655,20459,22817,27728,21743,20352,19475,14621,25735,11684]),(543189,[17155,18948,16184,25354,18594,21914,28278,30434,17096,25458,18249,15847,19007,20300,19220,18772,12323,26420,16708,13687,21963,39910,8566,28449,28752,15601]),(551748,[32696,25036,22567,10707,15144,11928,14493,29734,13218,40051,12468,22484,26925,11405,18681,24889,24262,18194,26680,28581,17825,21710,20818,17851,24240,19161]),(583093,[15677,26785,19294,19074,38471,26609,12762,25851,17367,12910,13692,31445,28440,31700,16135,17577,27090,25026,21033,25736,6485,27303,28361,22206,25261,20803]),(554811,[13861,14798,41841,23415,18353,23409,27484,28142,30038,18359,28350,18358,25302,16194,9601,25952,23130,24835,18566,19780,12681,14130,16371,12182,26096,23583])]
private def n1_3 : LNR := [(559143,[25735,19224,18208,22261,17018,23868,24946,26116,25924,15544,19856,22190,16380,24020,21766,20660,20913,18717,19416,25167,21599,21254,25549,23669,18140,21003]),(586092,[12928,35100,25744,23032,21083,17633,33463,11979,22698,15273,15360,17260,27027,15315,25746,28223,15751,24672,27772,24108,30742,17291,26850,27162,19288,24592]),(538336,[16849,25300,20127,27283,29318,15304,26414,22896,18310,30546,23903,17464,11828,29109,9645,10084,27638,14013,28171,14762,26741,19433,19723,18870,8905,25700]),(575607,[12443,21684,17026,28126,12557,12255,13428,25954,23808,22521,30292,20832,19655,31086,32345,16164,29167,29924,29096,28585,19798,14303,15899,21111,32764,14784]),(556535,[15941,29937,23330,17323,15680,24224,14782,19004,12508,21364,37404,23566,14055,16532,32006,25729,24444,15921,16539,15850,9628,31245,26909,25791,15018,31805]),(540390,[24889,14977,21559,12349,31832,26062,22358,23927,10383,21274,22155,17695,16311,25833,30058,27035,20896,13593,15007,11915,28671,5887,19956,25391,30999,19378]),(540700,[18189,32543,15037,12088,36598,26473,15526,23808,22452,8911,12808,23331,28310,21028,15157,10773,27116,30311,18315,21124,12076,23782,26542,19011,24004,15387]),(537508,[27408,26179,17675,25920,25443,24772,15125,5173,30225,26939,29133,24663,9988,18522,13009,24763,7842,21571,17455,28799,20906,20940,14461,19228,26383,14986]),(550293,[20565,18325,19874,20416,17706,23949,28043,32014,16490,24577,17575,14334,22419,20687,21996,16479,9557,27058,22021,13225,24158,39967,6188,29777,26723,16170]),(563950,[27480,20001,20945,21654,29343,29751,19931,6795,26060,26343,31335,25541,10655,15056,17206,21592,8934,18381,26789,31744,23498,24475,20268,15180,31335,13658]),(486422,[14000,26522,13440,16201,34177,24416,11462,23165,17657,6933,12179,19898,27598,19516,14061,13854,20900,19164,18616,23442,8129,20337,23078,21041,22138,14498])]
private def n1_4 : LNR := [(544772,[24424,17244,16681,20511,16413,25070,24018,24958,24747,16867,17971,21916,16710,20919,21816,19672,19834,17509,22284,22555,20654,21256,27764,23163,18130,21686]),(537009,[22866,17471,23287,14947,32830,26568,19266,23421,13083,23499,19414,16148,16213,25829,32271,22179,18210,14589,10407,14585,30001,5414,22263,20854,28779,22615]),(551495,[18191,27573,24157,26065,26574,18649,27334,22068,18647,29158,22353,16178,11956,34375,7639,10072,27645,18792,26154,20772,29881,19330,19624,17628,6597,24083]),(591846,[26801,7442,20053,42272,26286,24639,15014,19162,12190,23760,26575,21876,30810,16243,22735,20119,23408,32059,19672,20970,25071,21382,28556,24793,15525,24433]),(562175,[22475,29101,24756,13587,16055,19134,14203,18957,14929,18917,37140,21086,12258,19642,28758,22995,26234,24262,15061,17221,14365,30085,23397,29194,15364,32999]),(568988,[16331,13438,36776,17292,18456,22801,20026,31954,32138,21232,27157,20845,28923,16774,9247,28080,19323,22376,27138,12340,16094,16939,24379,13806,27614,27509]),(527237,[16431,32808,15145,18855,36662,26084,15455,22542,23537,9805,13011,22143,25183,16900,15813,12597,29279,25930,15732,19469,12615,22665,25329,18318,22830,12099]),(560311,[26604,25637,14260,21840,25896,26610,15610,9847,30483,27719,34972,22696,14117,20090,13122,21620,3694,18815,23691,30486,24794,25170,19255,16610,29075,17598]),(542780,[13236,18681,19168,21665,17637,24253,26953,32760,17966,27052,15702,19817,19481,19124,22422,19168,9446,26522,19267,13076,23511,39428,5766,29995,25048,15636]),(533987,[31931,21229,16948,21053,27205,21227,14217,11393,27002,19843,32530,24852,11953,18846,14397,32088,9204,19455,28988,24502,20543,19524,12684,22295,21170,8908])]
private def n1_5 : LNR := [(550185,[21903,15527,20018,19638,18713,23140,20964,25366,27623,20652,16684,22905,14527,20288,21622,20864,23356,19801,20273,23897,21536,22397,26392,25076,18368,18655]),(578504,[13036,28245,25019,21685,26564,7994,29605,14123,25828,17808,11288,17539,25278,15775,25076,30829,13936,23432,26226,28760,28031,20226,23377,30499,19957,28368]),(522484,[24599,16278,25168,21439,15282,13357,15148,7133,28885,17979,14110,29156,27419,29494,21237,18797,26217,14331,12258,13653,25467,28083,12730,16724,22990,24550]),(575645,[11051,29765,22744,20540,25512,8050,29013,14418,24775,18240,13420,18407,27246,15807,24605,32683,15891,20188,24988,27375,28743,20611,27480,27202,20266,26625]),(541348,[23387,28536,22561,14893,18222,23036,15081,17011,14724,14292,34776,20718,9984,15162,31346,30271,26529,19348,21129,16486,10584,30031,19388,23061,11397,29395]),(537261,[24966,13991,23767,12797,30827,25321,20430,23560,10263,20719,18452,14361,14080,30101,25171,30389,20196,22202,11751,16708,29042,7520,17244,22739,28538,22126]),(574190,[18325,24208,19467,28173,31206,24926,28019,20145,16642,33140,18023,16356,15235,32736,10905,15797,30785,13080,32977,17237,19989,23583,20534,20614,12712,29376]),(543446,[38482,27316,20158,17730,11002,8821,22500,29963,8494,32563,14221,22323,26850,16205,17164,23379,21736,14853,20733,28768,13385,21003,26230,15420,25090,19057]),(582762,[19332,16940,31248,17935,19345,22370,24095,35534,35729,21192,30761,19260,30649,19722,13389,26196,17888,20949,23426,16914,13486,15669,21363,11562,26332,31476])]
private def n1_6 : LNR := [(544083,[18534,17247,19912,21091,19942,21862,23662,24342,26240,21109,19656,23869,16969,17104,20863,21380,25852,15786,19023,22136,20301,21759,25778,25223,19345,15098]),(505512,[22137,17517,25996,24125,15899,15002,14929,7822,24054,15723,13489,27921,27566,26952,22500,17776,22576,7527,15405,15318,25686,30172,15642,9982,22923,20873]),(530806,[29065,19570,26688,28710,17700,14535,19013,9867,24582,15288,13193,31594,23693,25021,26153,16134,24755,10808,18968,8117,24093,28611,14738,13191,24680,22039]),(537836,[30311,7286,12593,33509,24917,18865,21428,15367,19913,23760,24292,13428,30160,16024,23299,17934,19091,34757,17469,12036,16827,17946,29806,24330,12060,20428]),(575406,[18563,25394,24603,13279,22151,22829,17148,15736,16434,22751,33441,19077,17006,18773,30855,26050,28724,19972,15859,24172,7464,34128,22023,26134,17506,35334]),(543446,[23490,17009,29471,14093,34795,27103,17840,25532,15411,24983,22022,16831,16993,24492,33396,22964,17161,13421,13047,19539,29332,6272,14757,21071,24428,17993]),(537547,[13823,20074,15813,26917,16344,29426,26002,35906,14785,24083,13493,16988,20972,17408,18801,18535,8147,24446,19012,12816,23781,39778,4726,27494,28507,19470]),(552905,[32960,29284,18261,17974,10066,22066,25728,26732,11630,33947,8775,30747,23966,13890,19582,27290,25659,21469,18050,29767,16596,13902,16406,12930,20482,24746])]
private def n1_7 : LNR := [(533848,[19444,15880,21771,18897,20673,21108,18061,24284,26686,22187,16719,21254,14049,16373,22503,19089,22796,20481,20472,23212,22813,23152,24563,23003,17266,17112]),(568780,[11938,29252,25775,23558,27422,4556,31834,14126,19996,15029,14855,20602,22000,14166,24590,30489,15594,23457,24516,25532,27504,20367,26975,27397,22516,24734]),(543779,[15772,24501,27743,25182,25656,21028,32218,21883,18443,24766,26418,17349,16551,31681,9291,10769,29800,14870,24951,23951,22310,15200,13047,24258,5780,20361]),(495647,[8731,19269,9743,22355,7206,17067,14277,19193,21688,18748,22267,15753,22133,25514,25894,17338,25108,24015,28987,28186,13844,7751,13847,20480,28179,18074]),(563945,[30391,7110,14900,32401,24574,22554,12708,19904,17485,16052,28660,19498,34088,16894,17915,31481,24484,29755,24024,21632,24246,19112,20191,26398,7941,19547]),(546254,[23218,26027,12798,9022,39381,22484,21051,25297,22024,7742,15264,35534,24643,21169,17194,12899,23900,32092,23702,16939,10011,21863,20843,17232,22487,21438]),(554036,[27649,26115,15854,21706,27107,29128,20121,4672,31359,28597,30505,30700,11949,19575,13340,23234,4041,22456,21850,25563,21704,17395,19294,19237,26085,14800])]
private def n1_8 : LNR := [(534904,[22202,16963,18673,20525,18842,21537,21999,23778,28133,20560,16079,21658,13429,17604,20944,18189,22377,19670,18438,22452,20129,20447,25395,25294,19668,19919]),(512204,[19999,15742,23940,15095,25876,28646,14435,23678,9776,14851,18076,9732,16936,29858,24273,27221,17424,13906,11640,18883,29052,7600,21960,23099,29765,20741]),(537842,[17958,24282,18136,27854,28702,21755,25660,23721,18496,26443,20276,11516,14422,30048,9201,18359,28212,10032,33055,19512,22411,23142,17247,16319,7269,23814]),(516697,[9013,17812,12621,21196,10513,13268,18280,16711,21795,25283,24164,17234,19051,30435,33874,16591,24730,30859,29983,21439,16309,13775,22466,12018,25030,12247]),(539692,[18444,17075,37804,17267,16665,23699,23019,27309,32215,21524,25280,14752,27665,13196,8384,20680,17902,25306,25645,12419,12651,10631,20494,11460,27277,30929]),(555388,[19118,27962,17113,13915,37922,27008,11741,21162,23864,14216,11354,23809,32306,26999,17111,11647,24357,28992,21959,23558,7310,21697,21247,25151,21981,21889])]
private def n1_9 : LNR := [(525696,[19508,17428,20126,22453,18948,23321,21991,23038,24174,20304,15966,23432,15507,13929,23395,16017,20469,17309,18860,24856,21074,19723,22838,18256,19245,23529]),(589062,[16631,30218,21046,24328,22798,13133,34918,12447,22217,14125,11296,21469,24005,17433,25766,34696,16083,23058,28670,24509,25907,18909,25667,29344,22307,28082]),(523118,[25647,20418,28410,19073,12191,16682,17239,5468,27209,14887,19337,26842,32943,27169,21617,12165,27301,7739,13234,13976,27533,29039,17228,20456,21843,17472]),(575595,[17029,29039,17784,13548,20027,22313,18349,22613,24323,23677,37665,15402,17492,18934,33487,34007,27273,20110,10709,24547,17672,34230,19246,15827,9802,30490]),(569039,[19813,13893,24031,11735,33537,32455,20639,25840,11870,23362,20524,16597,18165,25227,31967,30688,25678,13662,15368,15768,37203,8901,20133,20866,31257,19860])]
private def n1_10 : LNR := [(547065,[20228,14497,19611,18805,19926,23739,24366,24576,26230,21252,17273,23713,15930,18091,24188,19711,21487,18105,19732,26428,22273,22494,25194,18253,19912,21051]),(554224,[9632,30046,23423,25537,19926,11649,30450,13837,17158,11761,11495,25200,23006,16171,21850,32013,11164,22022,25175,25671,28777,16335,26947,27901,19456,27622]),(555891,[19871,4988,16652,34683,24101,26004,16843,19348,13496,27595,27278,24416,36689,16187,25232,22039,18535,28258,19652,16035,22110,18449,30143,25809,5063,16415]),(540814,[14322,31746,22353,8580,11826,29105,13421,16613,11582,21976,33895,20267,13276,20379,26746,25245,23641,23886,18698,17528,17041,33257,30337,17842,9940,27312])]
private def n1_11 : LNR := [(539825,[21349,14564,19931,21778,21408,20531,26594,21130,22991,19360,19374,21976,14559,18386,20759,24386,25417,18201,16880,24864,17161,23865,22868,21230,22644,17619]),(579249,[12520,26630,12997,34734,11137,16685,16989,22209,25439,21527,25597,22208,18365,25644,37490,17914,33910,30640,30647,24129,18469,8827,16361,18457,35110,14614]),(566398,[28182,3189,19749,36241,20917,27546,18833,15152,10942,20837,26147,24869,30035,14346,22048,17770,21430,34995,22880,19839,22670,16835,28525,24590,13029,24802])]
private def n1_12 : LNR := [(544246,[25315,22431,22213,20375,16539,25031,18062,21984,23228,19484,17721,20365,17552,27558,21881,18557,16475,23674,21531,24267,21928,17909,20250,22428,14502,22986]),(600673,[14738,33189,23029,18966,22522,13694,32458,11350,19080,13533,18826,15056,31469,22439,22322,26802,15423,19178,26449,29684,32936,20970,29735,33102,24030,29693])]
private def n1_13 : LNR := [(569781,[24529,21178,22253,24491,17065,23061,22498,26475,22921,18303,19008,23020,15461,27548,19566,20930,21629,20830,19520,21269,20548,22528,26741,26744,22961,18704])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 16384 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 268435456 21136 11614992896 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 268435456 21136 11614992896 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 268435456 21136 11614992896 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,4,5,6,7,9,11,12,13,15,20]
private def cSh2 : LNN := [[11,0,1,1,0,2,3,4,6,8,9,10,7,2],[0,11,0,1,1,6,2,3,5,7,8,9,8,3],[1,0,11,0,1,5,6,2,4,11,7,8,9,4],[1,1,0,11,0,4,5,6,3,10,11,7,10,5],[0,1,1,0,11,3,4,5,2,9,10,11,11,6],[2,6,5,4,3,11,0,1,0,3,4,5,7,7],[3,2,6,5,4,0,11,0,1,2,3,4,11,8],[4,3,2,6,5,1,0,11,1,6,2,3,10,9],[6,5,4,3,2,0,1,1,11,4,5,6,8,11],[8,7,11,10,9,3,2,6,4,11,0,1,6,11],[9,8,7,11,10,4,3,2,5,0,11,0,5,10],[10,9,8,7,11,5,4,3,6,1,0,11,4,9],[7,8,9,10,11,7,11,10,8,6,5,4,11,2],[2,3,4,5,6,7,8,9,11,11,10,9,2,11]]
private def cU2 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(3,9,11,20000),(2,9,11,20000),(5,12,13,20000),(5,12,13,20000),(7,11,12,20000),(7,11,12,20000),(8,9,12,20000),(8,9,12,20000),(5,12,13,20000),(1,9,12,20000),(2,10,12,20000),(3,11,12,20000),(3,11,12,20000),(2,10,12,20000),(1,9,12,20000),(5,12,13,20000),(2,9,11,20000),(2,9,11,20000),(8,9,12,20000),(1,9,12,20000),(1,9,12,20000),(8,9,12,20000),(2,10,12,20000),(10,11,13,20000),(2,10,12,20000),(10,11,13,20000),(3,9,11,20000),(3,9,11,20000),(7,11,12,20000),(3,11,12,20000),(10,11,13,20000),(3,11,12,20000),(10,11,13,20000),(7,11,12,20000)],[(3,9,11,20000),(4,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,9,13,20000),(6,10,13,20000),(7,11,13,20000),(5,9,13,20000),(7,11,13,20000),(6,10,13,20000),(8,10,12,20000),(8,10,12,20000),(5,9,12,20000),(5,9,12,20000),(3,9,11,20000),(3,9,11,20000),(5,9,13,20000),(5,9,12,20000),(5,9,12,20000),(5,9,13,20000),(6,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(6,10,13,20000),(4,9,11,20000),(4,9,11,20000),(7,11,13,20000),(2,11,12,20000),(2,11,12,20000),(7,11,13,20000)],[(4,9,11,20000),(4,9,11,20000),(11,12,13,20000),(11,12,13,20000),(11,12,13,20000),(11,12,13,20000),(4,9,11,20000),(4,9,11,20000)],[(7,9,12,20000),(7,9,12,20000),(7,9,12,20000),(7,9,12,20000)],[(7,8,10,20000),(7,8,10,20000),(7,8,10,20000),(7,8,10,20000),(7,9,13,20000),(7,9,13,20000),(7,9,13,20000),(7,9,13,20000)],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[(10,12,13,20000),(10,12,13,20000),(10,12,13,20000),(10,12,13,20000)],[],[],[],[],[],[]]
private def n2_0 : LNR := [(69109,[2837,2674,2471,2134,2964,2903,2821,3254,2286,2668,2186,2534,2164,2461,2417,2532,3755,2495,2524,2501,2439,3114,2758,2815,2193,3209]),(65572,[4334,2655,1647,2155,2813,1401,2460,3057,3709,2687,2132,2182,2397,3335,1538,3042,1394,2624,4138,3423,1406,2325,2053,3221,1514,1930]),(62411,[4116,1489,1649,2872,1840,2471,2990,2296,3772,1362,3507,2363,2562,1756,3791,2298,2416,1983,839,2223,2590,2322,2083,1202,1966,3653]),(64068,[3870,714,1840,2990,1768,2603,3016,3024,2933,1664,3624,1681,2201,2483,4175,2845,2375,2709,1276,2783,2494,2561,1451,1106,2484,3398]),(61752,[4205,2384,2014,2217,2688,1201,2263,3277,3113,2477,1578,2566,1936,2904,1307,3154,1340,3546,3326,2802,1382,2018,2235,3219,1294,1306]),(72699,[1581,4277,2882,2577,3301,2434,1650,2539,4309,3849,2188,2041,2599,2923,3627,3180,2772,2750,1226,4567,2029,2731,2562,1946,3365,2794]),(72207,[3497,2522,3133,2925,3509,3480,2748,1489,3256,2743,3471,2176,1827,3997,1610,3030,3146,3011,2329,1566,3753,3533,3434,1977,3329,716]),(70406,[2523,1646,2435,2321,3313,3532,1889,2332,1453,3095,3056,3797,2159,3934,3128,3670,897,1328,2333,3178,2490,2569,3550,4166,2468,3144]),(62477,[1562,1749,3251,1610,2185,2310,2924,721,3289,2442,1729,2066,2562,1071,4002,3323,3064,1918,3510,1841,2475,3151,2456,3665,2154,1447]),(71027,[2847,3487,2759,4032,3187,2431,2823,2764,2196,4084,4216,3206,972,713,3255,1092,1814,2895,3889,2078,2346,2524,1965,3089,3311,3052]),(62743,[984,3235,3825,4508,1661,2193,2496,3506,2348,960,2018,632,1972,3537,2035,2352,1975,1074,2915,2065,3098,2952,2137,2801,2264,3200]),(66086,[2714,3135,1810,1675,2699,2725,2251,3966,1575,3673,1553,2129,5013,2045,3501,1445,1644,2113,2611,1935,4543,2892,2789,1712,2498,1440]),(66349,[1075,3300,3404,1834,2824,3187,2769,3202,2141,1476,4448,4095,4097,2818,2498,2727,3569,2663,2945,2159,1089,1207,1519,1664,1805,1834]),(65225,[931,4120,1865,2696,2510,2128,2178,2380,3382,3597,1517,2482,1644,3235,3458,2490,3109,3802,880,4010,2123,1371,3244,1344,2533,2196])]
private def n2_1 : LNR := [(68448,[2308,2626,2404,2115,2534,2579,2285,3514,2336,2327,2613,2315,2073,2723,2468,2716,3330,2697,2679,2625,2368,3625,2804,2629,2643,3112]),(60504,[3924,2197,1645,2107,3166,1277,2131,2898,3050,2968,1877,1494,2427,3154,1252,3227,1251,2700,3508,2710,840,2034,1965,3016,1649,2037]),(61467,[3860,1616,2087,2615,1511,2492,3038,2854,2927,1625,2940,2402,1758,2038,3620,3807,1876,2588,722,1546,3100,2311,1325,1062,2486,3261]),(68452,[3847,934,2648,3135,1836,2863,3541,3153,3597,1888,3161,2880,2400,2806,4112,2908,1786,2738,990,2876,3022,3256,1206,1377,2188,3304]),(58733,[1087,1565,2514,1822,2012,2524,2434,417,2950,2024,2269,1946,2450,690,3239,3235,3245,1608,3110,2522,2374,3385,2099,3626,2397,1189]),(71159,[1230,4126,1985,3257,3539,2313,2230,2330,4079,3472,1416,2433,2588,2583,3399,3466,2688,3442,932,3807,2566,2111,3367,2345,2709,2746]),(73697,[2675,2447,3514,3488,2895,2254,2810,2155,3697,2255,3639,2664,2429,4298,2147,2838,2704,3059,2763,1422,3511,3520,4180,2029,3753,551]),(68933,[2459,2649,3436,1342,2366,3380,4094,1918,2746,2333,2884,2278,3279,1584,1248,2141,1341,3236,3185,3508,2394,2484,4098,1597,3012,3941]),(65201,[1587,3852,2338,2163,2997,3514,2131,2379,1908,1380,4162,3549,3350,3525,3141,2776,3455,3072,3661,1851,1255,1048,1844,1045,1182,2036]),(67178,[2103,2572,3406,3455,3704,2620,2513,3257,2706,3754,2975,2837,1329,839,3365,584,2004,3708,3132,784,1654,2200,1674,3293,3894,2816]),(64569,[2540,3625,4670,3533,2084,2938,2901,3368,2159,1041,1444,579,2365,3074,2189,1939,2628,775,2558,2819,3309,1144,2104,3510,2346,2927]),(69826,[3499,3691,2760,3425,3562,2560,3012,2528,1804,4001,4051,3363,190,494,2870,1282,2505,2610,3191,2490,2633,2465,1767,3163,3221,2689]),(71071,[3508,2186,2384,3199,3848,2988,3667,1347,2952,3153,3587,2229,2742,4187,1293,2095,3663,2510,1445,1428,2788,3873,3617,2385,3133,864])]
private def n2_2 : LNR := [(69676,[2558,2210,2377,2193,2713,2734,2159,3386,2654,2518,2668,2011,2153,2349,2619,2812,3630,2940,3055,2904,2963,2756,2679,2785,2872,2978]),(62490,[4020,2228,2264,2233,2586,2081,2247,3491,3433,2726,1359,2223,2349,2874,1220,3115,1148,3102,3553,2765,1031,1985,1678,3180,2177,1422]),(65113,[3961,1416,2283,2645,1831,2158,3239,3296,3407,1520,3388,2916,2220,2308,3787,3075,2091,1910,813,2448,2277,3209,1426,1269,2770,3450]),(69572,[2216,2040,3976,2020,2923,3068,4049,1991,2006,1878,2302,2769,3063,1456,1413,2546,1337,3691,3161,3914,2404,2955,4035,1571,3291,3497]),(65076,[1611,2260,2623,1909,1651,2785,3695,1097,3007,3029,1977,2611,2267,1247,3809,3476,2956,1670,3596,2251,2119,3721,2693,3566,1996,1454]),(72045,[1296,4043,3055,2708,4002,1967,1977,2409,4231,3367,1755,2606,3149,2837,3490,3018,2909,3406,911,3008,1797,3160,3106,2548,1631,3659]),(67244,[2260,1298,3202,2223,2421,3229,1305,2758,1609,3173,3544,3463,2609,3152,2811,3207,1816,1605,1628,2807,2241,1461,4290,3976,2476,2680]),(67592,[3271,2102,2314,3644,1363,2467,1808,764,799,3124,1421,2570,3824,3837,3003,2268,3414,3931,2820,2811,2505,2880,1512,2810,2951,3379]),(69398,[1685,3489,2965,1825,2550,3220,3489,3331,2101,1783,3977,3807,3505,3431,3334,2594,3664,2893,3651,2686,1097,1039,1715,1553,2155,1859]),(70796,[3509,3791,3430,3969,3145,2155,2456,2557,2374,4088,3847,3277,698,1032,3250,535,2079,2961,3530,2392,2782,2426,2079,3146,2672,2616]),(64862,[1628,3918,3069,4703,1934,3133,3040,3291,2461,189,2289,1030,2087,3282,1661,2236,2154,896,2614,2540,3342,2273,2346,3371,2496,2879]),(68206,[2501,1409,2625,2095,3015,3721,1399,2540,1531,3110,3140,3407,2329,3550,3179,3351,1256,1662,1967,2540,2678,1439,4019,4063,2455,3225])]
private def n2_3 : LNR := [(68467,[2630,2462,2091,2207,2603,2695,2290,3347,2710,2270,2326,2831,2051,2170,2299,2571,3691,2621,2947,2672,2969,2439,2878,2725,3031,2941]),(58998,[3395,2090,1931,2574,2192,1677,2150,3389,3171,2962,1438,2379,2312,2738,684,3144,1625,2862,3058,2482,684,2258,1793,2808,1660,1542]),(67888,[2709,1679,2471,2209,2583,2752,1419,2608,1875,3020,3556,3274,2677,3308,3174,3199,1595,1459,1862,2673,2162,1509,4805,4058,2197,3055]),(66955,[2716,2623,3709,1582,2502,2612,3719,1770,2278,2426,2646,2053,3107,1547,1326,2320,1690,3017,3128,3372,2066,2457,4173,1093,3012,4011]),(63094,[1962,2172,2617,691,1420,2417,3191,926,3108,2744,2445,1360,2482,1793,4002,3125,3163,2117,3559,2306,2314,3193,2347,3743,2194,1703]),(72104,[3425,2574,2826,2924,3257,2586,3581,2152,2835,2883,3522,2009,2142,3973,1953,2618,3532,3247,2015,1574,2818,3476,4088,2145,3226,723]),(67122,[2624,2789,2233,1902,2879,2714,2626,4022,1324,3904,1624,2556,4065,2486,3219,2176,1591,1590,3099,2556,4294,3003,2441,1294,2723,1388]),(68386,[3209,2753,2432,3703,1636,2016,1236,1036,944,1947,1732,3448,3723,3036,3066,2616,3136,3500,2668,3344,2040,3376,2405,2780,3928,2676]),(70295,[2142,3821,2985,2195,3169,3659,2687,2833,2545,1842,4406,3595,4029,2753,2941,2898,3623,2877,3612,1762,1286,1374,1821,1673,1396,2371]),(69778,[2343,2136,1696,2568,4155,2132,2894,3825,2207,2779,1851,2937,5086,2123,3313,1347,1845,2436,2834,2805,4717,3561,2360,2398,1623,1807]),(66004,[1922,2615,3450,1068,2760,2346,3468,1863,2431,1937,3138,2493,3120,1519,522,2551,1036,3469,2461,3260,2964,3252,3031,1898,3189,4241])]
private def n2_4 : LNR := [(69827,[2517,2441,2207,2493,2399,2565,2627,3289,2624,2809,2400,2931,1998,2440,2217,2828,3646,2729,3033,2682,3312,2654,2726,2579,2440,3241]),(70587,[3383,2616,3071,2460,3251,3693,2959,1899,3020,2935,3410,2031,1661,4152,1489,2540,3350,2839,1920,1330,2839,4021,3184,2334,3156,1044]),(64256,[2133,1245,2475,2003,2437,2990,919,2370,1664,3431,3819,2689,2355,3194,2497,3147,1635,1723,1432,2553,2841,1533,3810,4028,2212,3121]),(64711,[2250,2136,4294,1928,2494,2462,3346,1475,1787,1979,2318,2539,2635,1333,730,2983,1432,3564,2349,3796,3107,2400,3117,1567,3366,3324]),(72188,[2381,5004,2808,2865,3178,2258,1506,2165,4307,3477,2143,2238,2527,2376,3188,3587,2601,2764,1332,3788,2594,2389,2813,2298,2615,2986]),(65330,[2026,3250,3893,4303,1922,2614,2554,3452,2151,996,2300,539,2021,3349,2623,1507,2560,1263,2937,3212,2992,2461,2726,2946,2145,2588]),(64881,[2606,2749,2011,2346,3464,2905,2159,3794,1130,3546,1582,2755,4325,1737,2868,2036,1746,1447,2536,2247,3633,3757,2829,1270,1880,1523]),(68851,[3782,2716,2231,2842,1621,2858,1714,986,905,2576,1219,2349,3682,3502,3416,2505,3326,3964,3108,2406,1953,2945,1780,3154,3544,3767]),(69998,[4282,3404,2255,2990,1450,2351,1802,1284,1419,1710,1241,3595,3669,3057,3539,1941,3588,3013,3121,2434,1658,2944,3299,3165,3598,3189]),(62554,[1077,1312,2869,1109,1775,2128,3014,703,4121,2486,2042,2719,2655,2086,3737,2644,2963,1525,3647,2310,2828,3148,2110,3544,2245,1757])]
private def n2_5 : LNR := [(69312,[2439,2124,2483,2556,2485,2448,2693,3245,2815,2729,1937,3051,2219,2677,2370,2921,3634,2258,3117,2427,2910,2458,2803,2466,2960,3087]),(60195,[3371,2153,1659,2670,2376,1552,2180,3114,3383,3100,1727,2430,2715,3117,827,2631,1460,2741,3347,2725,593,2458,1779,2717,1672,1698]),(65248,[3534,1183,1443,3302,1380,3117,3420,2754,3288,1958,3393,2646,2343,2433,3923,2794,2017,2613,1294,2410,2394,2963,1836,933,2445,3432]),(58298,[3031,2093,1624,2517,2210,1472,2540,3340,3050,3059,1656,2750,1947,2816,695,2523,1403,2825,2811,3078,1054,2657,1862,2748,1239,1298]),(68988,[3381,2544,2826,2460,3566,2450,3255,1379,2887,2807,3906,1908,1938,4039,1196,2344,3548,2489,1835,1758,3177,3089,2894,2332,4090,890]),(66740,[1998,1407,2842,2875,2267,2453,2321,2756,1176,3830,3900,3246,2568,3220,2495,3104,1989,1595,1259,2618,2481,1423,4144,4278,1673,2822]),(71302,[2613,2537,3457,2477,2964,2599,3939,1991,2194,2117,2392,2082,3054,1557,1758,3545,1326,4166,3421,3334,2761,2615,4491,1457,2875,3580]),(62888,[1247,3677,2167,1978,2815,2693,2787,2823,1591,1434,3470,3439,2513,2893,3114,2787,3548,3718,2855,2338,2091,419,2272,1366,1441,1412]),(67712,[2094,4010,2168,2116,3781,3072,2476,2314,2057,1120,4276,4081,3458,2868,2839,2991,3464,2098,3991,2398,1398,1328,1742,1479,1569,2524])]
private def n2_6 : LNR := [(68500,[2382,2167,2523,2315,2732,2459,2174,3437,2732,2570,2166,2846,2249,2516,2303,2672,3683,2204,2992,2580,2754,2901,2686,2366,3018,3073]),(58880,[3405,1866,1799,2978,2694,2064,1949,3019,3195,3212,1663,1951,2696,2646,545,3186,1444,2618,3234,2647,892,1969,1446,2441,1867,1454]),(65344,[3482,932,2436,3385,1664,2537,3046,2749,3492,1941,3391,2721,2345,2557,4051,2602,2226,2314,1173,2838,2411,2945,1566,972,2293,3275]),(72383,[1413,4438,2435,2622,4062,1775,2879,2278,3663,3579,1540,2427,2510,3196,3279,3749,2554,3152,759,3835,2745,2660,2008,2883,2822,3120]),(71996,[3546,2617,2401,2995,3399,1850,3868,1604,3299,2730,4036,2441,2616,4447,1737,1770,3752,2284,2000,1799,2897,3526,3478,2388,3437,1079]),(68561,[2230,1440,2987,2279,2498,2500,1828,2869,1384,3955,3570,3413,2468,3805,2879,3378,1414,1687,1992,2049,2311,2264,4130,3989,1663,3579]),(75245,[3987,3065,2620,3340,680,2919,2129,2068,1717,2431,2155,3384,3928,3042,2693,2092,3860,4638,2546,3399,2521,3316,2380,4239,3019,3077]),(67435,[2446,3055,2975,3420,3959,3190,2294,2954,2757,2928,2999,3047,1327,790,3329,682,1598,3497,2902,957,1682,2468,1933,3363,4007,2876])]
private def n2_7 : LNR := [(68507,[2490,2319,2256,2554,2942,2433,3127,3253,2382,2578,1998,2753,2069,2408,2441,2985,3607,2258,2798,2414,2390,2479,2945,2529,3170,2929]),(65443,[3987,1075,2596,3412,2039,3094,3101,3200,3249,1526,3109,2836,2506,1821,4030,2820,2210,2312,860,2684,2329,2943,1704,925,2287,2788]),(60877,[1180,1307,2954,1096,2134,1789,3238,1037,3674,2311,1747,2828,2448,1649,4029,1860,2946,1898,3451,2623,2804,2995,2089,3684,2011,1095]),(73256,[1746,4686,2953,2754,2787,2678,2150,2269,4517,4101,1964,2626,2980,2794,3178,2990,3242,2280,781,4318,2330,2320,2232,2417,3046,3117]),(71080,[3416,2506,3063,2615,4058,2314,2834,1670,2979,2434,4103,1899,2584,4201,1532,2359,3602,2700,1911,1531,3216,3933,3113,2373,3126,1008]),(65094,[2405,3259,1397,1367,2778,2945,1757,4243,1317,3728,1801,1723,4229,2004,2961,2001,1894,1989,2352,2434,4440,3400,2315,1783,3008,1564]),(59809,[2199,3623,3519,3494,1945,3351,2657,2559,1990,1199,1540,549,1681,3431,2248,954,2670,962,2445,1974,3114,1897,2761,2635,1136,3276])]
private def n2_8 : LNR := [(69501,[2416,2199,2378,2505,2660,2703,2277,3401,2856,2391,2330,2786,2062,2414,2212,2694,3682,2418,3050,2920,2905,2878,2770,2589,2933,3072]),(69162,[2255,1063,3166,1881,2871,2933,1902,3065,1681,3580,4073,3222,3157,3248,2576,3195,1943,1458,1483,3001,1999,1664,3519,4434,2855,2938]),(63771,[2040,2953,2897,1454,2006,2340,3980,1478,1714,2225,3167,2549,2111,1431,1039,2055,1070,3494,2432,3705,3112,2622,3478,1592,3071,3756]),(62257,[1143,1616,2780,2749,1531,2674,2883,656,3064,3247,2401,1630,2734,823,3248,3675,3478,1936,3343,2132,2735,3114,2287,3277,1821,1280]),(66443,[2178,2751,2479,3748,3847,3218,2101,2762,2458,3740,3066,2465,1349,1186,2902,663,1710,3627,3153,1083,1934,2416,1333,3378,4075,2821]),(72566,[4252,3168,2774,2921,975,2374,2646,1682,1585,2443,1445,4077,4009,3219,2923,1612,3709,3783,2623,2839,2079,2869,2411,3854,2981,3313])]
private def n2_9 : LNR := [(69790,[2597,2352,2173,2946,2753,3006,2222,2683,3287,2369,2346,3083,2694,2310,2168,2719,3237,2432,2918,2530,3532,2123,2840,2702,2680,3088]),(63949,[3464,2491,1053,2680,2299,2928,2759,3386,3335,2791,2022,2011,2869,2803,774,2923,1464,3023,3330,3153,1002,2371,1673,3555,2088,1702]),(62932,[4102,1304,1900,2447,1623,2573,3249,2930,3418,1706,3130,2294,1769,2302,3940,2880,2187,2127,857,2566,2575,2685,1265,1090,2376,3637]),(61957,[1814,2070,2750,1293,1951,2089,2242,878,3591,2203,2559,1510,2435,725,3961,3609,3057,1981,3611,1569,2256,3442,3080,3642,2059,1580]),(67471,[3628,2744,3509,3598,1222,2630,1795,1475,463,2551,1300,3938,3088,2090,2337,3186,3525,3851,1945,2649,2522,3544,1812,3081,2480,2508])]
private def n2_10 : LNR := [(68126,[2534,2284,2073,2689,2886,2635,2322,2866,3001,1965,2474,3089,2601,2179,2217,2822,3082,2507,2711,2559,3621,1896,2594,2771,2999,2749]),(59633,[3114,1900,774,2871,2432,2318,2582,3225,3132,3145,1455,2286,1930,3115,718,2422,2000,3185,2953,3596,1075,2116,1952,2464,1567,1306]),(64717,[3203,2516,3668,966,2545,3299,3209,1343,2937,2031,2427,1795,2656,1908,1172,1298,1300,3560,2820,3093,3093,2186,4055,1363,2097,4177]),(69131,[2750,3619,1709,1712,2720,2137,2415,3673,1950,4228,1691,2082,4125,2431,3371,2366,1680,2249,3641,1652,4330,3441,2908,1710,2262,2279])]
private def n2_11 : LNR := [(67346,[2027,2166,2230,2940,2835,2060,2743,2681,2698,2499,2305,3408,2633,2562,2203,2568,3060,2126,2813,2381,2952,2185,2463,2370,3453,2985]),(65700,[2089,1133,1907,2066,3174,3141,1699,2466,1363,3086,3757,3058,1999,3830,2949,3012,1148,1323,1796,3351,2181,2060,3837,3967,2083,3225]),(65764,[1391,3810,3376,4169,1341,2890,2076,3912,2836,73,2301,1439,1874,3706,2278,2192,1773,1487,3004,2532,3033,3556,2431,3236,2664,2384])]
private def n2_12 : LNR := [(68033,[2339,2597,2626,2415,2344,2035,2729,2497,2721,3078,2304,3118,2394,3130,2253,3195,2556,2531,3011,1871,3221,2512,2102,2520,2589,3345]),(73648,[1658,3694,3565,3586,2445,1868,1809,2595,4469,4781,2438,2160,2822,3052,3545,3080,3027,2375,1575,5168,2066,2075,2410,1844,2974,2567])]
private def n2_13 : LNR := [(68835,[2727,2247,2338,2499,2793,2471,2472,3091,2589,2334,3045,1987,2589,2174,2506,2653,3366,3173,2633,3007,3416,2117,2404,3221,2506,2477])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2584 173603456 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2584 173603456 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2584 173603456 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,3,5,6,7,10,11,12,13,14,15,16]
private def cSh3 : LNN := [[11,0,1,1,2,3,4,7,8,9,10,11,7,11],[0,11,0,1,6,2,3,11,7,8,9,10,8,7],[1,0,11,0,5,6,2,10,11,7,8,9,9,8],[1,1,0,11,4,5,6,9,10,11,7,8,10,9],[2,6,5,4,11,0,1,2,3,4,5,6,7,8],[3,2,6,5,0,11,0,6,2,3,4,5,11,7],[4,3,2,6,1,0,11,5,6,2,3,4,10,11],[7,11,10,9,2,6,5,11,0,1,1,0,2,3],[8,7,11,10,3,2,6,0,11,0,1,1,6,2],[9,8,7,11,4,3,2,1,0,11,0,1,5,6],[10,9,8,7,5,4,3,1,1,0,11,0,4,5],[11,10,9,8,6,5,4,0,1,1,0,11,3,4],[7,8,9,10,7,11,10,2,6,5,4,3,11,0],[11,7,8,9,8,7,11,3,2,6,5,4,0,11]]
private def cU3 : LU1 := [[(4,6,9,20000),(4,8,13,20000),(4,8,13,20000),(4,6,9,20000),(5,7,13,20000),(5,7,13,20000),(4,6,9,20000),(6,10,12,20000),(6,11,13,20000),(6,11,13,20000),(6,10,12,20000),(4,6,9,20000),(5,7,13,20000),(3,10,12,20000),(3,10,12,20000),(5,7,13,20000),(4,8,13,20000),(2,8,13,20000),(2,8,13,20000),(4,8,13,20000),(3,9,13,20000),(3,9,13,20000),(6,10,12,20000),(3,10,12,20000),(3,10,12,20000),(6,10,12,20000),(6,11,13,20000),(2,8,13,20000),(3,9,13,20000),(3,9,13,20000),(2,8,13,20000),(6,11,13,20000)],[(6,11,12,20000),(6,11,12,20000),(4,9,13,20000),(4,9,13,20000),(4,9,13,20000),(3,11,12,20000),(3,11,12,20000),(4,9,13,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000)],[(6,7,12,20000),(6,7,12,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(3,7,12,20000),(3,7,12,20000),(6,7,12,20000),(3,7,12,20000),(3,7,12,20000),(6,7,12,20000)],[(4,10,12,20000),(4,11,13,20000),(4,10,12,20000),(4,11,13,20000),(5,9,12,20000),(5,9,12,20000),(6,8,12,20000),(6,8,12,20000),(4,10,12,20000),(4,10,12,20000),(4,11,13,20000),(4,11,13,20000),(6,8,12,20000),(6,8,12,20000),(5,9,12,20000),(5,9,12,20000)],[(6,8,10,20000),(6,7,10,20000),(6,7,10,20000),(6,8,10,20000),(6,8,10,20000),(6,8,10,20000),(6,7,10,20000),(6,7,10,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(284580,[11568,10782,11591,13507,9951,14187,12944,8824,11577,10394,11725,11143,9706,9649,9535,9156,10292,11248,12321,13368,9893,10345,8200,9962,10036,12676]),(266666,[15744,6085,5545,4492,9724,8862,5055,5548,11193,9588,13583,13661,8987,12245,7346,11635,16718,13324,8295,15333,11409,11199,9544,10939,10388,10224]),(283433,[14998,16292,14400,12337,4879,8690,8940,7867,8913,10738,3700,15182,11460,13569,13821,11744,9917,10832,13144,10215,14274,14447,8235,11506,8774,4559]),(287179,[11279,15733,13506,10694,6385,8997,14084,8539,11632,8754,8328,16177,13968,16330,11215,9765,11258,11271,11756,8471,13301,15504,7414,13746,7230,1842]),(235413,[5213,14653,7166,9882,5697,11389,4704,14364,7663,8898,12993,6387,9073,8193,9014,5853,9074,13055,13784,11835,6061,7699,13082,7060,7133,5488]),(269501,[5528,12739,12693,5559,6934,4966,13907,11269,7994,11271,11619,11220,13651,10653,7644,12960,9456,8239,10503,9997,12088,13521,8439,5439,11501,19711]),(300532,[11313,8322,8397,4666,15390,9783,16130,15951,12634,14713,10489,10082,7979,14942,18875,9004,6602,18318,11813,14653,8080,12214,10955,8176,11151,9900]),(301652,[3574,10634,10261,12054,13427,15033,6715,11038,15701,13272,7538,10935,11440,4848,10541,10958,14270,15453,11553,6910,16589,14923,13502,15552,11290,13641]),(274822,[10946,7113,5700,11744,4745,14225,13400,11435,13112,7273,4368,5760,13260,14449,13806,12847,13483,7089,12379,9413,11129,4965,14688,11217,14107,12169]),(282768,[15238,12564,7304,13709,9154,5222,11767,12256,15502,14235,14275,8161,17716,3033,9709,13697,7672,10841,8346,9642,8469,8649,8516,13549,14706,8836]),(287610,[14063,10496,9714,13992,10513,12408,7995,12890,6386,18060,12781,7677,11359,17952,6528,10001,8190,8805,8701,6641,10166,12629,12650,15789,6142,15082]),(261877,[7018,3104,15551,16520,11776,6702,8551,10232,5568,13377,8770,12626,13504,10372,13902,4950,13935,12256,5989,10236,9475,6709,9041,9238,12570,9905]),(291132,[364,10482,14525,10275,15163,16635,6694,7326,15865,11510,9225,11554,12456,7599,9013,15975,9203,13599,10619,8224,8418,13974,13876,16011,12550,9997]),(252739,[5381,8571,10328,17338,15259,4350,6796,11862,8782,9517,8895,13608,9939,11998,12888,5025,13189,9425,6089,9764,9714,4258,4196,9825,13423,12319])]
private def n3_1 : LNR := [(284758,[11462,11206,10012,13438,11799,13475,13765,9062,10035,10908,11270,11999,11178,8967,8720,10199,12296,10860,13057,11932,8991,11013,10548,8350,9061,11155]),(274025,[15560,6918,7609,3810,10550,10895,5426,6388,11575,8758,15808,11566,11143,13815,8575,13074,16874,14843,9590,13257,10786,10644,9174,10270,9866,7251]),(284238,[12844,18528,15236,8286,7451,10577,13766,10737,11777,10754,4584,14948,14256,12983,10364,7320,13123,8877,6632,10598,13130,13754,8258,12115,9863,3477]),(240576,[12282,5139,9781,8299,15604,11669,10099,9814,10935,3780,10025,8972,9996,7826,12150,5861,5549,3232,12957,5435,13948,13352,7751,10502,6989,8629]),(235685,[6156,12715,10342,9016,2278,11233,5505,13601,7445,9269,11395,8128,7509,6050,9476,7072,8010,12215,13493,13027,5183,8255,13097,9749,8842,6624]),(248070,[4651,11505,10907,3364,7833,6199,14520,6443,7869,14891,12251,8749,13554,12526,6977,11878,8498,6797,9484,7088,10178,11731,8140,4467,11428,16142]),(255996,[8886,5943,14471,18003,11892,6606,7507,11593,8432,9400,8003,11929,8910,11641,14016,7246,13430,14530,6219,7479,10459,5770,6205,5445,10060,11921]),(285863,[3267,11261,10922,11478,12179,15121,7543,7171,15874,10506,8647,11944,8969,6937,9939,13515,10216,17116,9236,6015,15166,13327,12791,13998,9629,13096]),(276321,[9211,7186,4001,13682,5628,13795,11963,13775,12382,7013,4125,6019,12449,14519,12442,14127,14116,6600,12454,11227,12284,8199,11661,10689,14760,12014]),(276564,[15239,9198,9604,15066,8941,3110,12708,11738,16697,12987,12686,8003,13166,4462,7436,14793,6762,12547,9982,8541,10759,9340,10105,12108,12622,7964]),(289761,[14269,11809,11097,13741,10092,12565,6787,13802,10619,17323,11755,9041,11265,16029,8154,9210,11342,7422,7595,6663,8729,10650,14181,15808,3823,15990]),(284384,[11968,9554,6321,13660,5841,15744,12630,9321,14473,6020,6164,7125,10321,16348,12379,10916,10376,8706,11592,10401,9435,7663,11119,11789,20849,13669]),(287556,[2680,9735,9387,10633,13557,12392,8979,7200,11316,11287,6415,10087,9607,7132,10126,13657,11064,17476,12001,9007,16145,14666,12952,16875,9015,14165])]
private def n3_2 : LNR := [(280258,[11412,11822,11478,12067,12065,13936,14120,8819,11067,9864,10803,12104,9472,10258,8048,10575,11229,11174,12496,9938,8032,10243,9706,8417,10630,10483]),(279232,[14867,7841,7530,5979,10411,10571,4767,9112,13200,6408,15336,13113,8747,14249,4710,10348,16290,13614,8439,15913,13099,10915,8225,11059,13298,11191]),(307835,[8691,14711,16193,14103,12099,10439,12472,10440,10392,9033,18877,8231,6734,10279,16421,12754,14730,6058,6457,13135,13038,14423,15569,10002,13086,9468]),(247407,[13784,6850,8779,7376,14356,12589,7956,10677,10136,3586,10003,10478,11194,5969,14511,7522,5214,3833,11649,7984,10580,13938,7231,10435,8742,12035]),(233376,[7216,12095,11739,10429,5487,11513,6935,13782,7164,9505,8706,2668,6560,7757,4954,5114,8127,12235,10132,16104,6262,10907,11342,11250,8132,7261]),(294200,[14432,10343,11649,13666,9537,13270,7535,13571,9098,14799,13081,12506,11998,17113,9717,10882,7654,9439,9250,7709,6980,10540,15408,14366,2750,16907]),(253017,[7006,6968,13141,17061,13889,4913,6718,9725,9213,10607,8761,13944,11375,12311,13069,5553,13070,12083,6777,7717,8522,3443,8645,7193,10888,10425]),(293302,[3041,10864,11825,11440,12412,14922,7247,8110,14666,10810,9293,10279,12177,5600,12174,14616,11923,17346,12520,7263,16093,12579,11820,13871,7316,13095]),(275538,[10217,8077,4540,11972,3843,13410,15110,11641,10143,6725,7475,7313,12970,14219,14329,13231,14407,7842,11234,7345,11703,6928,13413,11053,14931,11467]),(281745,[16405,10793,10190,14139,10516,1706,12626,11415,14906,10664,11477,7478,14917,4763,8596,14766,8998,12872,10518,10099,5979,11433,10805,14075,12256,9353]),(280086,[13389,8707,8121,16895,9002,3800,14630,12271,14562,12356,14756,10313,12064,4818,5684,16096,4775,10187,10126,12464,11612,7149,6936,16653,12655,10065]),(269796,[11987,6424,6225,11086,3143,14132,14542,7683,13350,10021,4616,4731,10324,12526,15307,10468,14618,8035,10724,10849,11412,6306,12764,11205,14149,13169])]
private def n3_3 : LNR := [(268430,[10802,9582,9658,12132,10012,13623,13428,8989,11894,11651,10857,12113,7936,9496,9061,10897,9466,10108,9937,10492,10590,10011,9655,6585,9566,9889]),(318176,[11207,8044,8477,7923,15013,9910,15037,16672,13019,15564,10610,13346,7294,14731,17266,6302,6177,15964,14873,15208,9466,14453,13800,10999,15206,11615]),(291170,[10663,15892,12575,12824,14905,8560,11382,8335,5068,9220,17549,6571,7404,10043,15375,15870,12426,7349,8808,12457,15206,10146,15143,8616,11325,7458]),(253300,[13295,3437,11325,8643,13810,11945,7124,10709,8171,7692,9966,8699,9262,5785,14875,8600,8036,2057,14517,8022,13748,15179,5876,12624,10054,9849]),(278646,[16674,10892,8442,13940,11007,3405,14511,11161,15048,10578,12538,6627,14226,5255,6716,17373,6509,14043,10129,9687,6873,9365,7525,15193,11467,9462]),(296047,[16279,10308,12572,15026,9614,13792,7133,12374,8990,16986,12173,8516,11502,17792,7002,10637,7385,9289,9000,7514,8638,12685,15279,13684,5514,16363]),(261657,[7958,7407,12682,18278,14714,6892,7548,10517,7915,9168,10509,13156,12081,12190,15112,6122,15652,14302,6088,5984,5842,6201,5659,8022,10607,11051]),(282154,[1431,10245,9139,11000,14767,14513,8005,6203,13231,9379,6239,11744,12969,7386,9209,14219,9868,16839,9232,8712,12904,14154,15214,14842,8170,12540]),(281440,[10634,9128,6657,11539,3534,15341,14685,9196,12650,5458,6673,5253,12735,15485,14116,11656,13006,9142,10308,8621,11251,6380,12898,13075,18886,13133]),(285473,[13510,11950,8272,11474,8071,10741,6986,14838,10483,16744,11378,14907,7223,13530,10780,13577,12054,5428,11355,6685,7220,9860,15735,15609,891,16172]),(286954,[15756,12679,7316,14295,9613,6561,13030,10858,14265,11910,13900,8347,19653,2812,11598,12705,7104,12087,8796,13592,7847,10778,9218,12300,9034,10900])]
private def n3_4 : LNR := [(280989,[11054,11093,11929,10573,11774,12727,13156,7486,9376,12565,10471,8591,11257,9601,10043,11005,11595,10339,13839,12554,8721,9727,8833,12350,10362,9968]),(276241,[14893,5600,8679,4207,10544,13555,4796,10159,14280,9762,14151,12329,9370,12665,6647,13982,18536,11636,8636,15187,10202,11863,8222,7099,10264,8977]),(284200,[16860,21274,13177,9554,7141,10576,8185,9752,10737,12102,2410,16330,12304,11613,11602,9919,9714,10797,9119,8537,13463,12103,7999,12085,12610,4237]),(230618,[4206,13434,12395,7366,6015,13393,7016,14676,10537,8220,13108,5543,7766,8837,6165,5873,5922,11849,8617,11737,6957,7092,11137,9730,8132,4895]),(270437,[4772,14023,13281,5188,9791,3807,11988,11139,11195,11569,10864,9317,12848,12387,7616,10622,12383,6944,12856,8105,10873,13877,6782,6246,12895,19069]),(294057,[10627,8018,6701,7086,14545,8933,15795,15891,11235,16532,9238,9833,6037,13405,15501,9276,6489,16800,10276,14273,13578,12190,9368,10396,11536,10498]),(293437,[10529,14533,13267,12213,12372,8298,11095,9690,10972,9998,15504,10159,3298,8833,16468,14394,14479,4021,7470,14769,13793,8715,17061,11654,8339,11513]),(254605,[14652,8001,9294,6105,16323,12763,10622,12700,8245,2929,9604,10532,14804,5802,14195,7442,7049,5007,10485,7416,11689,11633,9168,11110,5863,11172]),(280344,[5618,10513,10667,11373,16209,11805,7002,4268,12155,8530,4129,11805,10430,7471,9059,14846,8197,18707,8031,9336,10952,13856,16277,13779,10834,14495]),(271873,[10066,8405,4271,11549,4797,14568,13823,12854,9575,5940,5623,6242,13450,16421,13025,17300,12512,8538,11505,7056,10699,3458,13554,10259,15499,10884])]
private def n3_5 : LNR := [(279051,[11554,13021,10340,11995,12810,13592,12678,8021,11062,11806,10567,11153,9827,9675,8155,8884,9934,10986,12266,11669,9518,8899,9320,8487,11251,11581]),(280875,[15584,7673,9639,3818,12699,9452,5748,8145,9570,6446,14232,11072,10957,16085,5767,12539,16984,15774,11160,15509,12602,7369,8494,12505,10207,10845]),(251796,[12629,7220,9523,8040,15287,10842,8808,11603,10606,3156,11182,12809,11543,7735,12274,4254,5387,2528,11714,8689,12345,12141,8511,13134,8335,11501]),(242568,[6643,11389,13307,8589,3892,10847,9586,15909,8404,7223,12409,7449,7360,7520,6214,4849,8142,13662,12006,12282,8292,8299,13791,10052,8639,5813]),(269561,[4697,14013,12590,2761,7896,5147,13557,11932,11239,13050,12096,12311,12445,11590,9540,11522,11746,6588,12687,7462,10665,9542,8964,7620,9757,18144]),(293857,[11785,7667,6681,7548,14459,8474,13772,15507,12051,15675,8551,11582,7913,13625,16271,8267,7177,14206,12329,12833,9122,15018,14581,6612,12986,9165]),(295948,[10422,15401,14833,12295,13393,9527,11125,8716,10517,9486,18209,8163,8323,9447,16142,13524,11544,6287,7095,13763,13642,10560,16754,8009,10227,8544]),(255901,[7001,6544,11898,16565,13766,7466,11900,11216,6062,12001,8769,8397,7284,11291,14288,6881,18127,13340,5083,6407,8379,8297,2676,11229,9789,11245]),(297483,[4653,10705,11689,10222,15049,15158,5919,11389,14806,12392,6371,10255,13629,4481,10001,12425,13458,16717,12190,6365,15906,12558,16187,12779,9563,12616])]
private def n3_6 : LNR := [(275394,[10624,9998,11047,11775,12099,11298,11956,9768,12413,11048,10459,11537,9430,11258,8498,9057,11335,9482,13873,9369,11462,8486,13358,7730,9863,8171]),(304879,[11969,15056,13307,13629,10857,9122,12996,11612,9077,10088,17467,8908,4941,6234,14517,15856,12019,6772,7810,16334,17083,11008,14998,9644,11614,11961]),(248825,[13852,7723,8428,6475,13250,12499,9709,9748,8672,6512,11290,13774,8232,4392,15503,8529,8628,1873,12163,5304,9185,12171,8662,15007,5513,11731]),(238752,[7947,12819,11700,10144,4652,9238,6719,13746,7394,4508,10250,6951,6886,6814,8458,8029,7470,14606,13321,13309,2606,12648,12981,8384,9684,7488]),(268844,[3028,14572,13785,4593,9041,9132,12296,9504,14118,12882,13582,10098,10905,11803,8143,13701,8440,7022,13182,7099,8533,11145,5123,7300,13206,16611]),(291630,[8814,9964,1807,8873,15314,9096,13560,16492,12558,15783,7597,12367,6438,14741,14331,8206,7066,11393,10470,16429,9692,13287,10847,10931,15019,10555]),(308318,[16084,10646,13225,15101,8556,15555,6555,15518,10230,16376,14572,9710,13521,18109,9215,9221,9875,10849,9256,5867,9974,13144,13771,13227,3279,16882]),(266696,[5851,5747,15213,16074,12341,9629,6970,9978,7156,13514,11376,14767,13778,9032,15912,6813,10857,10728,6025,10829,9592,2879,7316,9248,14005,11066])]
private def n3_7 : LNR := [(281695,[10295,12042,10545,12430,12930,11586,13731,8597,7963,11542,10583,12174,11246,10626,7163,8278,10931,11097,12618,11745,10746,9395,11288,10570,11323,10251]),(281281,[14240,6068,9583,3209,9673,10404,5158,9602,8510,11318,15587,13176,11014,12055,7176,11778,17368,13948,8772,13889,13745,9266,8902,12114,14933,9793]),(280579,[12082,14793,15391,10244,6462,10022,9953,11069,9688,13208,3405,17179,10841,12470,12542,13393,9960,8559,10443,10469,13847,12475,7160,12824,8681,3419]),(283004,[13781,17161,15207,9453,7693,11158,9067,11657,9664,11844,3023,15415,12602,13596,12481,13389,9583,8816,9904,11375,13780,11566,7256,11102,8927,3504]),(277388,[14205,7341,8652,4477,11712,10739,4616,9219,8294,9166,17211,14106,11002,14864,6360,13556,14488,13993,8958,11251,11187,11398,8281,10155,14238,7919]),(231628,[10032,12574,11355,7776,3027,9965,6643,11431,10434,9439,9171,3324,5465,5358,6825,4406,10169,12987,11230,13788,5993,8349,14191,10434,9390,7872]),(266152,[5556,14328,12692,4933,8187,5737,11951,8936,11144,12203,11770,9414,14714,13462,8310,12123,9826,6905,12630,7336,8275,14566,8211,3434,12035,17474])]
private def n3_8 : LNR := [(281931,[11721,12024,9546,12377,12974,12672,12793,9978,8922,11839,9462,11243,9493,8775,7889,10505,12119,11138,13658,12286,10608,9097,9602,9351,10281,11578]),(275011,[14349,4737,8195,3807,9743,11547,6123,8117,7725,9667,15122,14050,10991,13044,7026,13937,16756,13674,9204,12811,10969,11532,10833,9776,13399,7877]),(283764,[13024,16853,15129,10101,7994,10163,9324,11934,10660,10815,2848,15963,11627,13577,11781,13335,9133,9306,9787,12342,13266,11742,6053,12481,10027,4499]),(287733,[12311,14287,15925,11200,6944,10249,8897,12172,10693,12073,3653,15757,11674,14589,10924,12733,8528,8677,12410,12577,16446,12497,7135,11629,9895,3858]),(242354,[15405,7626,8792,6989,13860,14584,7536,9224,7996,5161,10753,9284,10022,5084,14864,8862,3352,4044,10861,6829,12199,11492,5408,10559,9490,12078]),(243121,[6946,14248,9030,10700,3118,9570,6378,14021,5814,7341,12246,7045,7625,8281,8494,5703,10355,13551,14400,11660,4229,12999,11585,11926,10538,5318])]
private def n3_9 : LNR := [(283679,[11950,11444,12123,11271,12604,12479,13768,8623,9152,11912,9302,10642,10378,9036,8630,9708,12076,11016,13885,11569,9871,8206,11463,10114,11788,10669]),(284249,[16411,7721,8712,3563,11397,12213,4378,9853,9972,9239,15133,14194,9816,12552,7385,14978,16402,13566,10002,11749,9975,10580,9378,10771,14383,9926]),(285070,[13514,14860,15942,11265,6933,10276,9864,11881,9971,11445,3744,16771,10947,14383,11737,13994,9141,8684,11450,10951,13075,12948,7144,11909,8721,3520]),(291434,[9409,16325,11289,15184,14009,8155,11299,9212,6963,6821,19385,9050,7198,12212,13843,14026,11014,7421,8266,12273,15242,10402,17338,6909,10556,7633]),(242177,[14079,4843,11149,6932,15519,10053,11252,7921,9943,4694,10218,8387,10709,9778,10416,5281,5054,3623,11104,4212,12614,12518,10031,14901,9273,7673])]
private def n3_10 : LNR := [(283521,[12178,12342,10498,12446,13628,12722,13589,9934,10424,10341,9697,11327,9971,10254,7514,9781,11858,11001,13346,11355,10118,8415,10584,8918,10144,11136]),(280743,[15683,7729,9057,3582,11646,11325,4466,9285,10470,8628,15586,12838,12679,13996,7144,14621,15634,14613,9109,12882,10066,9394,10501,8962,11759,9088]),(312466,[9854,9598,8424,6467,14344,9393,16176,14612,13194,13975,12754,12785,9356,16354,18034,5277,5985,16777,14546,14302,11064,13377,12416,12199,11796,9407]),(301607,[10002,14116,17893,14218,14002,9040,12709,9851,9896,6578,15895,7071,5088,11563,14146,15152,13545,7214,6020,14266,11048,13538,15008,11242,12591,9915])]
private def n3_11 : LNR := [(284708,[11399,13302,11617,12094,13874,12553,12895,9115,9288,10535,10610,11109,10524,11000,7867,9569,10499,11593,13320,11276,9698,8050,9750,10238,11479,11454]),(251543,[4975,11078,10856,3810,6093,5083,16204,7609,12453,13815,11200,10137,12330,11649,5998,9326,10729,6996,11973,6540,13232,12410,8688,2583,10464,15312]),(311345,[11267,8608,9312,7631,14214,10383,15167,17728,15821,14014,11963,11324,6740,15445,18080,8604,5500,16964,13626,13205,8377,13664,10534,9850,11749,11575])]
private def n3_12 : LNR := [(284125,[10613,11611,10042,10687,11548,12561,12954,12328,7848,11496,8782,11560,14082,8639,9771,9920,12056,9011,9483,13830,10172,11172,11605,10534,10894,10926]),(283232,[12395,7027,8623,5128,10109,12101,4933,7284,11174,7463,16938,14495,12057,13539,6557,11800,17927,13227,11477,16881,14222,10227,6394,10127,11710,9417])]
private def n3_13 : LNR := [(276683,[10925,10028,9651,11793,10561,11252,14554,10586,9467,9944,10094,15123,9429,8897,8506,9893,11414,10368,10840,10749,10312,10903,12688,8362,9573,10771])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10637 2941789994 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10637 2941789994 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10637 2941789994 cN3 5 9 = true := by decide
private def cP4 : List Nat := [3,4,5,6,7,8,9,10,11,13,14,15,16,20]
private def cSh4 : LNN := [[11,0,4,5,6,2,3,9,10,7,8,10,9,5],[0,11,3,4,5,6,2,8,9,11,7,11,10,6],[4,3,11,0,1,1,0,2,3,5,6,7,8,7],[5,4,0,11,0,1,1,6,2,4,5,11,7,8],[6,5,1,0,11,0,1,5,6,3,4,10,11,9],[2,6,1,1,0,11,0,4,5,2,3,9,10,10],[3,2,0,1,1,0,11,3,4,6,2,8,9,11],[9,8,2,6,5,4,3,11,0,1,0,2,3,7],[10,9,3,2,6,5,4,0,11,1,1,6,2,11],[7,11,5,4,3,2,6,1,1,11,0,4,5,9],[8,7,6,5,4,3,2,0,1,0,11,3,4,8],[10,11,7,11,10,9,8,2,6,4,3,11,0,2],[9,10,8,7,11,10,9,3,2,5,4,0,11,6],[5,6,7,8,9,10,11,7,11,9,8,2,6,11]]
private def cU4 : LU1 := [[(6,7,12,20000),(6,7,12,20000),(2,10,12,20000),(2,10,12,20000),(3,10,13,20000),(5,8,13,20000),(5,8,13,20000),(3,10,13,20000),(7,9,13,20000),(7,9,13,20000),(2,10,12,20000),(3,10,13,20000),(3,10,13,20000),(2,10,12,20000),(6,7,12,20000),(7,9,13,20000),(7,9,13,20000),(6,7,12,20000),(5,8,13,20000),(5,8,13,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,12,20000),(4,9,12,20000),(2,10,11,20000),(2,10,11,20000),(4,11,12,20000),(4,11,12,20000),(3,9,11,20000),(4,9,12,20000),(4,11,12,20000),(4,11,12,20000),(4,9,12,20000),(3,9,11,20000)],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[(4,11,12,20000),(4,11,12,20000),(6,11,13,20000),(6,11,13,20000),(4,11,12,20000),(4,11,12,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(712415,[19006,13935,19092,18715,20472,16829,14163,22394,12983,17104,17090,20023,16965,16481,17513,14963,23376,17722,16361,19241,19649,17923,20168,17717,18084,15402,16501,14130,15689,17853,14877,20003,16692,19734,22299,20816,19080,13159,19403,18808]),(686678,[14156,16610,19319,18054,25439,984,12577,10646,16311,23169,19380,11813,8527,21941,7925,19624,19119,11985,16352,20325,24190,30683,7993,18519,19303,22399,15551,13800,27634,19950,19901,19505,18975,14511,11292,19544,11018,19762,21657,16235]),(721157,[12989,24998,9017,17602,12519,21565,17312,24101,16694,22022,22244,31005,26660,18671,7989,5553,15278,16302,13815,14027,21575,15867,19178,29611,14867,16920,9279,18660,21283,18942,21283,17087,22046,19888,16518,23870,15286,27642,11256,9736]),(699900,[21056,13864,9738,20283,21963,12994,22154,14073,15691,11637,18030,10832,34169,25714,16129,11897,16400,23398,9310,25308,11178,13866,22368,22068,19162,20099,26921,14466,21024,18181,10603,20143,9927,8904,6580,15675,26229,18417,15582,23867]),(666947,[13471,21388,11029,12053,25089,27868,22234,11379,4852,13943,11399,10854,21610,23302,21544,17158,26146,13619,24642,17043,23095,7282,10219,12765,17722,19606,6946,18745,17954,8254,24986,25049,20427,16437,17186,10828,16307,16953,13260,12303]),(726028,[10366,18841,18488,17261,21117,31210,21573,23628,28793,20779,20949,19980,12482,8229,13235,23945,18570,19192,14461,26573,17634,22953,13351,10666,24788,18757,8066,17513,16186,18616,12110,9245,18998,12840,9390,22120,32954,16887,13594,19688]),(663025,[16255,8498,22610,8181,9126,18378,9829,16552,17389,16097,17404,14078,14293,19022,25989,20627,15021,22836,16406,26397,8390,19521,24760,25435,20892,26341,10960,20944,6486,10322,22776,11909,21072,6711,18470,21000,7994,16145,18163,9746]),(752679,[21841,23879,14298,13738,10806,10542,29229,11070,27120,19667,17216,20341,23201,19097,21281,22804,24737,17303,21890,12816,21985,19252,11713,26534,16611,22303,13639,20824,11800,18419,15037,5731,13435,25977,30409,20469,19084,11380,19679,25522]),(688758,[20568,10121,18782,17277,20791,21154,13119,14788,29389,4734,17454,16042,19935,7637,13407,30540,14208,12905,19404,16210,17025,3555,20048,11192,10821,17719,29763,13904,24011,15594,13850,16050,25503,22825,21651,22986,12399,19538,22776,9083]),(674176,[14828,19269,16695,31551,12571,16601,22281,10638,22378,28848,20640,21997,10423,19308,20002,13010,21795,13731,18044,14595,11131,12389,18751,14912,18830,10379,23855,13225,19548,15682,14854,18514,9138,6572,27825,1770,17277,17242,21972,11105]),(733019,[20551,26520,15075,25204,8488,15565,14922,18993,5271,9310,12743,20252,12917,20298,24833,23181,6703,28189,23837,23987,26194,23241,17578,16308,16581,6794,28771,23112,21313,13843,16209,13667,15451,21321,17893,17940,21848,22759,16780,18577]),(667300,[18283,12211,24692,17323,19942,23504,11165,16661,25456,10690,9441,14711,29019,5998,14363,26206,9736,13085,20264,11538,15654,10307,15971,11968,15790,14802,20611,13401,26235,21816,15978,11248,17359,12915,22317,22705,9188,14862,22500,17385]),(754197,[13507,20962,15590,13141,11450,11010,26037,16269,25711,18015,21809,9812,17665,17128,32296,16102,26727,19250,13534,17369,22464,14774,10676,16629,16890,21065,15876,19068,14416,28657,22076,10559,17449,27534,29416,22882,11809,22895,15223,30455]),(664238,[19757,11766,12187,13369,26492,9503,24585,12672,17048,12572,21052,15081,17879,20330,11699,5737,10622,24504,18448,20294,6443,7041,24468,20983,21473,15693,25327,23161,18743,23694,10587,18521,10960,17785,4690,15931,19448,11130,14691,27872])]
private def n4_1 : LNR := [(729303,[17121,20726,25318,15248,22181,18291,16276,19233,15587,17241,17166,19203,19221,17753,19543,16613,22533,18170,17211,15376,19272,18819,21726,16161,17232,12973,20593,18827,18752,17795,20584,14372,16882,15698,18015,19411,19290,15993,21148,15749]),(728511,[20119,14528,18726,9222,11963,18515,10360,23049,12974,12713,24634,14869,14406,22825,19070,20673,13755,23819,17170,28876,12260,19967,23593,19497,17728,30430,13933,21387,12660,12566,22230,14511,24255,7473,24588,13901,17302,21165,25171,21628]),(663538,[14028,21296,2694,20733,13732,17767,12883,19597,16293,21976,21929,22203,22072,21974,12948,4885,17085,11924,18505,8919,15556,17887,24322,16129,10528,11217,6350,20683,18662,16628,16770,10773,27942,18891,16333,23843,12628,23736,18171,13046]),(658677,[17367,17586,17086,14346,22528,4198,25257,17749,20888,10919,12374,15662,23197,22096,14901,12196,12613,21226,16563,22232,9256,6808,25918,16214,27885,17035,22390,10001,13336,15020,7976,13947,13488,14905,5356,22292,20129,20708,12971,22058]),(711272,[18743,17256,10341,11049,26982,27391,25141,13250,8745,14933,10117,11537,20585,21903,28115,19842,21174,5521,25210,24133,20376,14394,11950,19382,24651,16851,12801,19662,16836,9994,24926,23362,22228,18820,20571,16924,15481,16768,10393,12934]),(741802,[12681,20256,10422,22947,23347,29960,23201,21356,27765,26049,19099,21322,12417,11240,10188,23581,19907,22938,8726,23528,18082,18075,11545,14250,18344,17776,20039,19163,11341,20468,23390,17433,19105,10002,15008,25745,23810,9891,14300,23105]),(729504,[17083,25579,12793,31825,6248,14968,16591,20938,7118,9335,10900,19358,14841,18890,23819,26037,10961,20072,21507,23016,27345,19324,22433,15014,12615,17710,22241,20651,23784,21909,14778,22826,9148,16566,18538,26552,17839,16895,16139,15318]),(750977,[15894,16443,17926,13872,13587,12674,22779,18932,22888,22859,17898,20622,28112,15732,21164,19666,23993,21946,26454,13198,18536,20845,8779,30292,16207,21575,16878,12654,20274,19162,13294,8973,12669,24565,31840,20360,19180,11585,12429,24241]),(686276,[27902,15724,22785,6659,12691,17148,10981,17685,22209,25640,13445,19146,13531,14094,23698,20034,11036,19699,16857,3875,22497,15613,15896,10061,10310,20999,9467,22188,17566,11194,14360,29471,16803,17760,11481,17488,29507,20915,15198,22663]),(678147,[22292,19970,14880,30584,11992,20348,18412,14538,21923,18337,25513,23645,7547,21969,27219,12888,23669,14036,13586,10783,9966,11508,14012,11708,23836,16662,22142,7269,17267,16193,10460,19670,15431,10110,23835,7552,14933,14206,24832,12424]),(733793,[26337,14742,24849,13254,12789,16820,13199,17454,18612,25067,18910,19367,21388,8128,30366,4211,10549,19749,13747,10361,24949,16827,13541,15471,17736,18634,13122,22541,16153,22846,19334,31936,17867,20405,14294,18881,25505,25348,11438,27066]),(680208,[13748,8403,20551,17845,15152,21443,11599,12481,33752,5870,14193,15814,24168,7817,6662,18991,16192,15694,17306,21279,21948,8588,17276,16675,13134,16439,23752,16914,23732,12533,19354,19428,18296,26625,19515,13318,13669,20587,26550,12915]),(747164,[20125,16312,15467,17712,27351,28777,29166,10359,9449,14614,17304,6116,17210,21863,18428,21049,24789,15615,22983,18776,27906,11457,17255,19958,25582,19456,10357,22251,21882,12439,17293,22158,23998,20593,21308,12721,20297,20591,11504,14693])]
private def n4_2 : LNR := [(739836,[18615,16832,21112,15840,23012,16733,16728,21544,19384,15191,16564,17780,19541,17869,21002,17574,21440,17794,17616,15550,16733,24119,21670,19197,18870,13755,19230,17683,20558,22592,20124,18309,16930,15164,19260,17959,19629,18034,17521,14778]),(669547,[17506,19399,16598,16029,26946,9511,7773,8406,12614,28462,22244,14459,10476,15404,10148,20094,20343,16719,19510,20977,11914,28778,8027,15438,13301,22323,19056,16963,26439,13188,17900,20119,9349,18763,12298,19129,7763,20597,20602,13982]),(713490,[15676,16399,23020,17948,13036,22881,24616,23632,12401,20539,18561,16216,19046,21406,16252,22708,17242,13548,14000,11533,13623,22122,12526,22658,16683,16351,27977,23584,8160,21356,15697,18442,24727,26829,4404,5635,11881,21842,20086,18247]),(697800,[19035,12722,20108,20469,8034,21003,23356,18626,12394,16502,17354,15166,21216,19871,14631,22952,23619,17134,14394,8614,12574,20743,14894,13795,15959,23419,24525,27953,8791,29643,12539,18473,23273,27351,7988,7285,13626,17774,16618,13377]),(699747,[19531,20885,22925,17140,20141,7282,11520,12532,14034,22190,20104,13657,9555,25064,7589,16082,21459,13192,20052,22155,18226,24247,10135,11323,14561,27570,20000,17921,29694,21394,16665,19336,16906,19579,13744,28004,8791,12909,15894,15759]),(761287,[11446,20163,16411,24612,21336,26197,23893,21023,34489,27712,23520,15436,14664,15210,13638,22426,18110,26664,19355,27155,15855,21225,15913,13339,16443,15904,19173,13686,10136,13979,25619,16955,20241,16379,10031,22994,26639,13333,11655,18328]),(710432,[17177,9850,22783,9340,9430,20808,12638,23032,8871,21269,20026,16071,16080,19572,17508,20489,17717,24820,16313,27899,9620,15347,26787,19667,17876,20687,13140,21610,8566,11090,20333,18613,19259,9518,27439,22824,12700,18417,28723,16523]),(643193,[19229,11943,13827,15130,23746,2458,22316,19274,13944,13099,15358,9348,19805,23204,8516,10852,9490,20576,19400,18284,16375,7122,23120,20953,24793,16916,22615,9563,13340,21285,9540,16950,15708,13785,11147,17875,21565,17399,11602,21741]),(723361,[16614,17172,10407,13177,27615,25067,19090,12872,12260,15619,18867,6054,22068,15472,29727,10074,24756,15387,19324,23384,26858,9058,8291,9746,24151,18095,13861,19531,18006,18539,25739,23663,22014,21407,20886,15855,14213,24257,12477,21708]),(658014,[21121,18544,20226,30375,12412,20851,16708,17027,19017,22730,22648,25544,9098,23158,26241,11621,25731,15392,13349,14275,12689,10638,15553,11504,21150,11897,18764,8837,16002,13753,9401,18076,11287,7500,23593,5652,13085,13063,16687,12815]),(715861,[21513,29029,13681,27452,6135,17632,14617,14745,7508,10610,13283,16031,16186,14784,21901,23043,7418,24114,19531,24579,23654,24628,19836,17208,15769,4267,24221,23013,20866,16400,13902,17987,13223,18796,20119,21466,20367,18661,16402,21284]),(715699,[13447,20834,21969,34535,12675,20746,13111,13709,19164,18921,24722,25118,7569,20198,24065,15128,18077,11169,17108,11741,13022,11604,19304,19257,27627,20249,19271,5099,19355,19797,17376,22636,12861,14122,23835,9521,18158,18703,20324,19572])]
private def n4_3 : LNR := [(719647,[17694,17901,19897,16961,22513,17794,15916,19398,19557,18224,13769,20605,18551,21169,17573,20513,18250,20752,13642,13062,23322,18781,20879,17589,20897,14058,17100,18194,19637,18122,19925,15438,15792,16732,16853,14600,13817,16453,18740,18977]),(707550,[26053,23228,22064,18077,24030,8528,12179,8808,13587,20979,22904,14198,8193,20349,11026,17241,18157,12239,14031,25006,16248,26402,6082,13169,25134,25918,14139,23692,25335,19894,14601,11884,12149,21695,12942,23394,13914,20519,25193,14369]),(700812,[3288,13071,20676,19651,11264,20864,23052,29480,12020,16016,18316,12383,16294,21591,15187,22787,18986,10474,15994,7464,13208,23054,16330,18251,18344,22200,30031,26241,10963,24486,9751,24397,19670,25164,10691,14853,12315,16086,20139,15780]),(756247,[10420,12290,28434,22663,15287,17691,18924,24803,14315,20666,19418,20143,23694,20610,17757,21707,23989,18693,20739,15916,9295,25043,16155,15405,17600,18158,26631,27722,11156,21843,12861,21201,24809,33503,11184,9179,18956,18911,10554,17922]),(716855,[22415,15216,7923,11375,18227,25083,19481,17913,2987,18731,19900,15902,19961,16030,17184,26055,28126,14270,22266,18763,18652,8029,14297,14359,27198,14300,14477,15677,17713,11538,30413,23466,18425,24110,20163,14453,21187,18797,12262,19531]),(693062,[11792,22598,15702,17604,24999,28146,25204,20863,18998,23841,21931,18405,15410,9918,15438,20853,12538,23839,13115,21878,18257,19976,10634,11443,16401,17595,14019,3514,9539,21964,19104,13288,23034,13554,9882,24455,23259,5455,18799,15818]),(721860,[14635,21060,10117,19949,15654,18504,14467,20954,19784,20216,28011,23723,27489,12089,20012,0,11358,12426,16945,11107,18801,18543,19046,19556,21344,16219,9776,23278,26644,23610,22126,16345,28475,17511,15324,23190,10848,26962,11806,13956]),(694801,[19071,15787,12209,18344,19059,10516,26056,7661,26827,16190,16119,13180,21538,21871,8694,10512,16029,22463,22173,22395,11293,8922,31585,17185,21236,19262,23540,20116,18571,20236,12095,23131,10328,13374,5790,15640,19490,16961,13585,25767]),(684733,[28002,17231,20974,4706,11475,14418,16397,16206,23180,23419,10119,18677,11371,14619,21414,16031,9747,13289,18226,4606,23431,19013,18927,15115,11212,21205,9729,18546,14630,10037,15103,32740,19006,18632,14679,17013,33607,17967,15795,24239]),(660799,[24792,16485,21974,24095,10832,16273,17286,17888,17592,23929,20677,25112,12356,20398,18916,8482,18400,9786,17298,17516,15663,11252,14818,14025,21925,15424,26803,4552,15267,18217,15215,15545,11860,11797,29863,6827,16324,12029,12270,11036]),(734186,[20277,28502,17158,25592,7328,16450,16068,17182,8675,10892,11276,20989,13656,15976,25328,24171,8691,22569,26493,31313,28103,20930,19321,20563,11661,5092,23009,21135,18493,16555,13753,18796,14979,17282,17064,21486,17593,21209,20228,18348])]
private def n4_4 : LNR := [(711800,[18585,16922,19087,16631,18692,16137,18511,22630,20571,11837,20187,16981,17332,19163,17713,19632,20578,14606,17303,16079,16791,21184,20331,18052,17530,15210,17255,16031,24652,19776,20027,19284,16594,15235,16940,14835,18472,12936,16505,14983]),(741207,[24792,18000,19988,16761,24319,13556,14631,15596,13206,29547,17755,17854,9187,18503,11032,16655,22351,20865,21023,17881,14327,27451,12605,13340,23242,26555,21467,16942,32272,11500,14420,18348,13943,24064,16469,25876,7175,21200,21270,15239]),(685341,[10634,14459,20312,12817,17576,19330,25604,23958,8812,21274,18359,16499,23032,13286,14389,22727,18358,15997,14659,10784,9397,25844,17334,11999,14313,16978,25515,27398,8396,23771,14110,18220,15787,25008,13031,5957,10720,23462,15654,19581]),(635473,[15955,18652,7927,8923,21569,8058,18224,12023,12769,13545,14711,23960,22615,18559,12685,11948,14432,23940,16960,17150,14579,6292,24196,21136,22378,19686,23647,11617,15942,19457,10131,16576,12972,11705,2157,16970,19868,8792,19740,23027]),(745249,[17706,24268,14395,14042,29782,25178,16286,14905,12038,16509,18557,2875,14568,20364,20687,17907,24555,14503,26367,19364,23607,8348,19074,23730,24677,17292,13758,23439,16930,11628,19081,23405,25628,25160,21414,11291,23523,19766,10264,18378]),(739598,[13309,12871,22401,13909,6970,18982,16141,22661,21917,14011,24841,13243,13512,16235,18165,14650,18164,28581,20786,26622,13786,17438,27911,19424,17540,26650,15661,24746,13837,6931,26676,17931,19745,11309,20315,19340,13052,22233,28242,18860]),(726504,[19499,13823,5737,16847,13013,24981,14081,16054,16172,23152,23976,27208,26117,26688,10660,12544,15684,13155,20418,13106,13799,18232,22833,24163,16541,7015,5472,17119,17814,27097,19873,16857,22574,21441,17768,27058,16920,25134,23214,12665]),(642097,[21817,8814,21850,16208,20191,20662,6108,13507,29119,10927,11550,18194,26029,6367,7805,18323,9900,11607,15208,19314,24174,8515,17474,11939,14006,15647,26207,16137,17284,14981,14048,11296,17521,22996,26222,16431,9926,16805,16618,10370]),(697171,[25050,13221,24263,10404,12667,15766,15579,14900,22537,25184,15241,21522,15788,13100,24856,11766,5812,15285,14999,7467,24787,18351,15071,14526,11089,20943,11560,22393,18854,15036,16806,34302,19997,14872,12272,17120,30386,17330,12115,23954]),(705847,[9683,17623,20234,15571,9689,9557,20548,19184,19582,17685,15650,14557,19869,21310,17863,20432,26168,16049,21662,13441,20561,14699,7831,21381,10124,19203,15737,17254,14392,22182,17035,7290,6588,24960,30607,24208,25762,12504,19428,27744])]
private def n4_5 : LNR := [(704529,[20023,19159,17413,16280,23036,17899,18398,22373,19266,14135,15558,19876,13126,17209,19138,16175,20378,17435,17252,15138,16217,17651,20180,20487,11435,19208,17936,15293,18885,19637,19908,16442,15865,14994,17015,13905,18754,18077,19755,13618]),(706392,[22530,24410,21288,10695,21723,11445,13711,14162,13657,29169,18289,18055,7621,27022,8802,20934,15175,17589,14409,21514,18793,21766,5649,15941,19839,22636,21101,15257,26459,14384,14069,16965,15544,22049,11834,22578,8897,23595,24244,12592]),(686976,[15191,22087,8534,17828,13460,19649,13111,23825,16583,20589,22802,17067,28009,24188,8954,11520,11680,14524,18886,8575,17002,18712,21513,23186,18258,9303,5218,15825,18696,24244,17244,14299,22397,14365,17723,25912,14051,27271,14722,9973]),(679657,[20843,14335,8060,12365,23491,7787,22379,11083,18768,15222,15626,14802,23799,20661,19688,6158,12456,23991,16909,22054,7665,8212,23309,19339,26052,16471,25477,17834,18421,25254,13100,19366,12867,14077,6617,19959,20216,11775,17834,25335]),(749629,[13193,16532,13382,19336,21520,28233,28017,21972,22085,28107,22114,21357,11185,10620,13188,23284,21046,25014,11682,25743,20882,19435,16273,12867,17019,10391,19169,11133,8436,20602,21021,14125,22025,17308,13447,27210,24977,15599,18126,21974]),(700326,[13976,12001,21805,8797,7244,17675,7058,16879,14112,13463,24158,14372,13771,17338,17362,16739,21960,31209,16783,26981,16805,22010,26583,19997,17440,24320,13480,23025,12101,15733,19977,16141,24839,9475,24766,16584,12405,12567,21935,16460]),(704647,[11654,21976,19990,16139,17386,9119,29438,12526,22616,16637,22165,18363,16146,20123,22894,21372,13882,19360,19299,11746,16147,12496,11526,25035,13610,17275,11354,23936,19668,13972,21545,4782,7885,25312,27282,20305,15256,12693,14654,27083]),(706778,[25608,10528,26515,20943,21901,25039,9843,10285,28909,11028,17810,13175,29817,8102,10040,26477,16001,12867,17314,16764,17673,7985,20823,17304,11780,15407,21820,17835,22000,14818,14447,13887,21229,21963,20451,19984,14000,17432,20693,16281]),(686321,[15596,10021,18593,14299,21838,19373,9376,14323,26787,6898,18402,18738,23977,7698,13698,25598,10365,14430,17893,16832,20782,9957,15812,12052,16469,14505,29125,12608,23684,15306,16184,17152,23922,22079,27222,18974,12865,15688,22406,14794])]
private def n4_6 : LNR := [(719015,[21901,20470,20431,19633,19812,16105,19404,19517,17504,13419,16853,16990,17872,19975,18266,17949,20343,16458,11632,13895,16964,19627,19147,18819,19051,15696,15915,18929,19327,20405,21815,16322,18358,16234,18129,15664,20864,15204,21563,12553]),(717515,[11823,12897,25616,10546,7301,15022,14873,20027,18792,15218,25202,5721,17455,14010,26606,13711,17330,23825,12955,28807,14946,13233,21255,21090,21355,25195,15895,22247,13290,21278,24744,18446,23631,10181,23991,21542,8237,20441,21234,17547]),(725457,[12706,20292,5921,20682,15950,19894,15329,22142,24298,18015,25494,26025,24275,26401,14156,7937,15202,16809,19258,11288,19681,20786,24127,17902,14185,12016,10155,19287,18590,15096,24792,19945,18357,19921,15538,26210,10426,27920,13966,14483]),(702639,[16415,27150,9468,8639,20430,28452,18306,14766,4358,15052,19823,13755,23122,19871,17036,20009,25598,13429,22568,23211,26532,8427,16069,13811,22208,22978,11282,14011,16420,13753,19330,24606,18165,23504,18806,9272,20571,10913,15399,15124]),(711923,[13508,17797,18673,26169,25350,22434,25348,27009,24106,20697,19772,14315,9105,9629,9080,18673,12875,26429,18051,23495,19352,20435,10035,17442,18300,15845,11352,9358,9876,21314,17089,16735,27682,13880,13439,23772,22600,11098,12104,17700]),(756753,[17322,24512,14486,30248,13166,18487,19301,11301,11919,13787,14639,18611,17408,13440,26739,27475,7188,21548,22384,27956,29469,27960,24073,18984,14662,9157,24765,24041,20835,17019,14711,20004,12748,12757,16220,16981,19120,23854,20301,17175]),(741441,[21185,25197,16339,11777,12913,15407,27346,15487,24681,16754,18721,18351,19301,15970,24555,18533,22954,19759,25167,12297,17674,20603,11447,29521,13013,21851,14989,15479,18489,19912,16151,1495,12529,23057,26922,18364,15225,13345,17147,31534]),(701293,[27523,13396,20708,10643,14242,14138,10860,14462,22899,25399,10360,19178,14411,10399,23683,14151,9325,13407,16671,6499,22577,22550,20763,15881,15421,18775,13500,20414,13233,10719,15896,30340,20648,21623,14879,19123,29374,18735,20082,24406])]
private def n4_7 : LNR := [(708906,[21594,20443,19994,17212,20645,17899,15468,23686,18234,15084,14667,17844,16731,17174,17549,17780,19669,18302,15680,17733,18726,20121,21345,16158,14251,15363,14259,15810,16510,20021,20477,15662,17566,17973,16861,11381,15346,16126,20103,21459]),(690199,[22861,27822,24951,14545,19965,7126,12592,14274,15858,24338,22140,12789,9490,19018,9714,15461,24260,10057,15487,25716,13429,24962,9532,16489,19132,19502,15127,14440,28660,14970,10201,19852,11373,22616,12705,25059,11027,20038,17725,14896]),(704245,[12631,8286,21775,18804,18008,26602,25487,19064,12711,14271,22767,16578,15782,25239,16564,17553,14456,15970,17229,11011,7393,24330,12795,21685,15582,15034,25145,33753,14436,22328,15718,18721,13292,27206,11169,9331,14683,16425,13376,21055]),(715684,[20956,17020,15259,17517,28468,9360,8486,10416,14804,27964,17051,19895,6985,18352,11563,25896,18578,12955,13415,24426,19194,28220,13337,20929,23204,25888,21087,17362,21383,13970,16697,15093,16530,22533,12048,19755,6837,26389,18844,17018]),(737595,[7124,27574,20866,26500,22559,29211,23292,18742,23982,16923,23586,20317,10647,10072,13186,18508,12450,28165,17467,21881,11522,21571,13157,12706,21418,21054,15633,7403,12199,20150,17995,15734,26169,20948,15722,20231,28342,14508,13629,14452]),(707513,[13923,8070,24880,10805,13368,16527,11669,20300,10126,18652,19617,17149,13848,15417,25834,15897,12573,23079,24315,27968,10585,20810,23862,23749,21127,25235,14715,21520,10531,11056,19544,14745,28343,8794,25759,21382,10310,11883,23443,16103]),(676348,[19704,15798,16968,33414,12319,15485,19702,11978,21117,27852,19041,25281,12207,21760,23200,7029,21297,9378,15566,15524,16095,10789,16851,12489,20075,11599,22761,12101,17797,19348,14972,18800,17397,7804,26206,5686,15156,14550,18255,12997])]
private def n4_8 : LNR := [(715602,[18564,19599,21453,16214,18866,15555,16824,16941,19327,15850,15311,18560,17598,19081,17479,17952,18278,17681,14678,16854,16102,20872,20234,16473,19429,15358,18222,19320,19198,19467,26427,12152,16917,19017,18806,13859,21869,16284,18512,14419]),(708236,[17606,9693,24513,23195,18254,24980,25073,18546,9383,15779,21125,18450,23486,18087,14657,19662,20378,12406,17912,8578,10062,27641,18296,17870,16398,21769,22399,24619,4009,20623,14671,19758,13505,27731,7954,10899,10518,18099,18618,21034]),(698531,[11195,18262,22452,13714,16426,21860,19276,28066,13964,20702,20536,15680,22304,24221,18366,25788,18682,13898,14682,11315,13284,23606,18339,12744,12884,16236,23542,22422,5686,27023,8895,19894,14408,24208,10818,4815,10510,21914,14873,21041]),(696457,[14524,17037,8638,13330,16827,27290,21096,15244,7725,16466,12258,8173,19853,20125,16507,21237,24972,10404,26541,23710,26765,12696,14471,17623,27472,17935,10702,16873,22673,10894,26216,23243,25332,20737,18439,5998,15227,13554,9738,17912]),(713783,[12227,19084,20591,29519,27372,19948,19933,23783,25750,22098,19089,15701,12763,12003,11234,18946,12749,20450,16363,27443,21345,18348,6215,18198,13058,17427,11630,16451,5903,20717,21280,16181,25295,11207,9752,21799,24889,9030,18416,19596]),(697162,[19364,8524,21784,10490,11059,18676,16379,21039,22027,22620,9910,25088,13406,10994,22854,18297,12830,15152,16152,9380,22968,18844,17549,10997,20185,22156,8530,22073,25513,14717,9748,20671,20479,13322,11386,18547,32565,23958,14590,22339])]
private def n4_9 : LNR := [(696305,[15078,17371,17545,15108,18445,15024,15867,20417,17534,14945,14219,15964,17001,16094,20713,18799,19286,15777,12376,18205,16977,22955,19811,21765,13889,16671,17972,12801,19486,20318,21125,18618,19326,17964,17211,13302,19650,17707,17980,15009]),(707353,[22948,25428,27007,14526,19286,11338,12536,13999,18526,26277,14069,15053,7880,21152,6468,13673,17778,9290,13569,28041,17408,22278,10712,15110,22826,24962,19189,20929,28113,18159,17511,17197,16837,21125,12797,24529,9852,18741,19154,11080]),(710926,[14243,19367,1227,21500,18097,17890,12097,19560,19458,19970,24502,23464,23105,24531,13419,8728,14938,11152,18055,6417,19194,22028,25630,17545,14388,13549,13763,21043,19997,16379,19423,13323,29793,17209,18955,27804,16345,22026,15882,14930]),(674016,[18500,19153,10659,12408,21390,3938,25849,17220,15384,11879,9206,20672,21035,20855,12388,11502,13542,20332,19211,18073,7524,7385,27364,18230,24368,17818,25639,11444,17345,19566,13088,18898,18361,14180,8771,22673,19976,13847,16743,27600]),(710221,[18412,22486,16925,12891,12699,7689,22634,12121,29612,16540,17762,19376,21955,20145,22045,22963,23473,19584,17786,10915,21394,17941,7527,30036,18598,17972,7899,21620,11511,21557,16316,7137,9108,18619,27133,19905,14726,12143,18094,22972])]
private def n4_10 : LNR := [(690182,[16995,14740,19160,20413,20392,17420,17386,19523,16116,13991,11634,18327,16070,18883,17445,15709,18593,18873,12886,15125,15311,17463,17677,20155,14122,18000,15640,18021,17809,17251,25551,18698,12479,18101,16813,16435,18518,17118,18715,16624]),(724986,[21776,14526,21708,8072,11169,16792,18948,23505,9752,17592,26326,14539,15517,16190,16706,18459,17564,19930,17427,26716,11297,19927,26474,20885,13275,27965,17349,21201,10786,11467,23989,16694,24757,3867,28234,18749,14205,18890,21656,20105]),(714340,[12704,21418,9439,18291,16041,17528,10203,18365,13359,19900,30301,28155,26000,19932,9608,10390,16538,16835,19402,11055,16199,15384,20623,25966,18430,11812,12369,16579,19949,21928,22737,15175,20219,18901,19119,26215,20700,27971,7867,10733]),(731402,[21677,26721,14359,29892,11152,17729,16391,17521,7432,13945,11431,13871,27986,17974,24239,20153,7785,23772,16582,25469,23391,28156,17236,18050,14583,13974,22454,19228,25040,16120,10532,14576,13026,11151,19036,17902,20972,17178,20957,21759])]
private def n4_11 : LNR := [(702954,[18662,15134,15076,18794,20307,14300,15974,19485,13271,14445,13564,20188,16420,15348,18541,16635,21956,18514,16822,19209,13917,17342,16070,21847,13183,16433,17069,14132,19766,19833,18869,18147,17888,21366,19091,16944,21465,19265,20807,16875]),(697277,[21325,22910,25134,13921,25185,11931,11891,13449,13722,22288,18898,15708,10871,21328,6364,15368,21703,11649,19599,24466,17865,23844,6916,10347,25672,24939,13482,23003,24054,15185,12392,14414,7364,20944,9512,24431,14996,23261,25250,11696]),(787875,[11866,17047,18971,23792,25224,25433,22295,23339,29294,31469,19434,20627,17912,14518,18398,24024,19620,29953,20921,27721,13437,21819,13429,15744,18385,17968,17611,10344,11408,20105,21522,17916,27113,20686,10413,25133,24497,10670,10981,16836])]
private def n4_12 : LNR := [(696248,[15754,15998,16969,17528,21541,18937,17839,17424,18219,14825,11695,21059,16975,17663,20128,20999,18269,18656,13287,13502,18092,22198,20498,15540,16874,18715,16245,15266,15638,18806,19646,15261,13809,13429,18902,18161,17675,20987,18458,14781]),(689533,[16780,18843,7251,15641,26027,24486,21743,17203,10217,17483,14186,7047,16919,21077,25402,18621,25312,19188,22892,19619,20735,6234,18484,13034,18350,18958,6581,18293,21380,9114,19123,24533,16952,24501,21827,8129,18254,15789,12567,10758])]
private def n4_13 : LNR := [(712039,[18791,20636,20225,16907,20251,17480,20490,19073,20042,11724,16625,19234,17688,17442,17365,15551,22124,17886,15546,15644,17645,19839,21168,16839,13279,17897,19978,16101,17851,14949,24128,17255,15175,13618,16208,18195,19395,20210,15709,15876])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 40 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 268435456 17664 12480675840 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 268435456 17664 12480675840 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 268435456 17664 12480675840 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,2,3,4,5,6,7,10,11,12,13,15,16]
private def cSh5 : LNN := [[11,0,1,1,0,2,3,4,7,8,9,10,7,11],[0,11,0,1,1,6,2,3,11,7,8,9,8,7],[1,0,11,0,1,5,6,2,10,11,7,8,9,8],[1,1,0,11,0,4,5,6,9,10,11,7,10,9],[0,1,1,0,11,3,4,5,8,9,10,11,11,10],[2,6,5,4,3,11,0,1,2,3,4,5,7,8],[3,2,6,5,4,0,11,0,6,2,3,4,11,7],[4,3,2,6,5,1,0,11,5,6,2,3,10,11],[7,11,10,9,8,2,6,5,11,0,1,1,2,3],[8,7,11,10,9,3,2,6,0,11,0,1,6,2],[9,8,7,11,10,4,3,2,1,0,11,0,5,6],[10,9,8,7,11,5,4,3,1,1,0,11,4,5],[7,8,9,10,11,7,11,10,2,6,5,4,11,0],[11,7,8,9,10,8,7,11,3,2,6,5,0,11]]
private def cU5 : LU1 := [[(3,5,7,20000),(3,5,7,20000),(5,7,10,20000),(5,9,13,20000),(5,9,13,20000),(5,7,10,20000),(6,8,13,20000),(6,8,13,20000),(3,5,7,20000),(3,5,7,20000),(5,7,10,20000),(7,11,12,20000),(7,11,12,20000),(5,7,10,20000),(6,8,13,20000),(3,11,12,20000),(3,11,12,20000),(6,8,13,20000),(5,9,13,20000),(5,9,13,20000),(7,11,12,20000),(3,11,12,20000),(3,11,12,20000),(7,11,12,20000)],[(3,5,7,20000),(3,5,7,20000),(7,8,13,20000),(7,8,13,20000),(3,5,7,20000),(3,5,7,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(2,11,12,20000),(2,11,12,20000),(5,10,13,20000),(2,11,12,20000),(2,11,12,20000),(7,8,13,20000),(7,8,13,20000)],[(7,8,12,20000),(7,8,12,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(4,8,13,20000),(4,8,13,20000),(5,11,13,20000),(7,8,12,20000),(4,8,13,20000),(4,8,13,20000),(7,8,12,20000)],[(5,11,12,20000),(5,11,12,20000),(6,7,8,20000),(6,7,8,20000),(6,7,8,20000),(7,9,12,20000),(7,9,12,20000),(6,7,8,20000),(5,11,12,20000),(5,11,12,20000),(3,8,13,20000),(3,8,13,20000),(7,9,12,20000),(7,9,12,20000)],[(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(5,8,13,20000),(5,8,13,20000),(7,10,12,20000),(7,10,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(320525,[14617,11141,11811,13344,10703,11249,10216,14337,12052,12204,12142,11371,12174,9737,15306,12811,12654,12752,11301,13915,13335,11110,11354,11536,14952,12401]),(267141,[12823,7114,10878,9611,10372,5871,6213,7883,14824,8638,15260,9341,9796,11895,8884,8094,13151,17556,12375,10361,10283,9096,10336,10835,11453,4198]),(311386,[9715,11522,11955,9336,15514,6740,14192,9399,14737,15981,14009,3929,12405,14118,11871,15431,12211,8665,10722,7182,17387,15799,10244,9560,13413,15349]),(319599,[9431,11875,13195,9686,18548,7580,15835,8480,16036,13902,13503,5185,12565,14941,12843,16847,10863,10566,11901,8098,16266,14969,7731,9956,15098,13699]),(270958,[11096,8792,8687,11530,9833,5527,4882,5568,15520,7536,15965,11480,11148,11895,9613,9056,13939,15847,10894,10436,8090,9600,10736,13132,12958,7198]),(292977,[13393,9935,6865,12685,13461,13859,7641,14729,8881,5377,11339,11247,7305,16854,8908,11798,10903,2992,17807,14403,13655,14282,9724,10024,11048,13862]),(306034,[7431,9652,11104,18894,13479,11289,14215,13079,10921,11198,13140,14311,8620,15911,18014,9606,7358,12394,9571,7805,14247,5412,15682,12564,7023,13114]),(338960,[6553,11707,12285,6326,13291,14305,15225,15174,10827,9134,15668,11036,10033,15474,12700,7193,17397,18721,14754,16812,9260,14675,13537,15921,12029,18923]),(290752,[19581,16491,6496,10129,15075,13655,13284,12601,11070,12288,9860,14144,8041,7589,10347,8092,12173,13832,7702,4754,8713,13662,9339,8300,9850,13684]),(283418,[5660,10340,10408,10043,8368,15504,10858,15306,9095,12948,5131,11278,14495,12205,6384,16457,12211,15771,9991,9571,13467,5187,8089,9019,12499,13133]),(324299,[11572,18315,13917,13713,16816,14897,13340,12427,6582,15504,16482,12054,11000,14005,7730,13466,13147,11184,11391,12633,9040,9794,15058,11648,15880,2704]),(309321,[15338,9574,14060,15350,14515,8537,14212,10731,8874,11631,2635,11691,18382,11332,11442,9326,17265,8818,16258,8191,7666,10177,13397,16903,11224,11792]),(292699,[17933,16781,8803,11213,12471,13690,12633,12008,9893,10248,10632,13841,10224,8809,12193,9410,8937,15861,6584,5625,9104,17049,6414,10260,8435,13648]),(316676,[10569,9362,9834,17541,7020,14864,11393,8718,17642,19491,11326,12309,10228,7573,7702,12105,8760,13042,14976,15334,10501,18247,14971,12409,8234,12525])]
private def n5_1 : LNR := [(317751,[14729,11612,11605,12199,10402,11037,12301,14490,11688,10743,12277,11854,13988,10895,14237,13405,10784,11961,10903,13543,14266,10885,10277,13283,14279,10108]),(277999,[14304,10062,10117,8527,8967,6143,5843,7123,16754,8978,14823,10553,10542,13941,10514,9362,14915,15419,13521,9805,7786,9165,10059,12228,12332,6216]),(320627,[9250,13282,13338,11687,14404,7294,15359,7367,15166,14093,14193,7445,13354,15403,12173,17634,11774,9286,11859,5916,15686,15991,10070,8513,15467,14623]),(318906,[9442,11954,13940,12083,13989,7202,13432,8980,14978,14802,15500,5370,14411,14406,10060,13906,12086,10421,10065,6999,17680,16345,10539,9902,14084,16330]),(270368,[10548,10341,13598,8926,8323,11567,14687,5465,8530,13990,12223,9729,10707,5440,16165,8180,5480,7022,14922,13644,6893,7264,9012,6998,15901,14813]),(294966,[12926,9000,7276,13847,15610,13350,6120,15226,9937,6089,12415,9224,7920,14116,7751,11638,11510,4303,15968,14695,14208,12810,11624,9737,12384,15282]),(299518,[6574,8589,10634,14008,15053,6981,13339,16097,12055,11471,12836,16065,8399,13973,20384,11608,7736,12477,11442,7955,12734,7542,16601,8189,6001,10775]),(311521,[8049,8124,8557,15869,11100,16191,15627,11797,19019,15962,13437,15761,11281,5212,6320,8747,10350,10765,12807,14595,14048,15093,10149,14576,9475,8610]),(297812,[18715,13004,6777,8186,15722,16394,12316,13139,9027,12501,10291,13335,9799,9039,12375,8789,10581,14244,9178,3349,10309,14822,10130,10371,11989,13430]),(279937,[4618,15277,8994,9933,4616,14328,10823,15541,11386,11684,5193,11223,12162,14273,7693,13593,13553,11964,11024,7750,11637,5922,8631,11498,14195,12426]),(319511,[11827,18019,11877,15130,16490,13326,12394,13883,9171,16055,17875,12096,13360,11974,8951,10261,16978,8732,7924,14662,7404,7406,14404,7861,13384,8067]),(287887,[6569,12543,8689,10805,7358,13823,8372,15074,10182,14538,4475,10720,14000,13430,5112,18708,10841,17114,9850,10981,10601,6792,10093,10143,12613,14461]),(291709,[19296,11478,9549,8466,12893,13485,13429,14553,10084,11216,8425,12342,10351,9344,8987,6038,8186,16158,4988,5216,9089,17104,13441,11303,11886,14402])]
private def n5_2 : LNR := [(319734,[14177,11707,11924,11964,12011,10343,11533,14303,12889,11630,12351,13456,14327,10482,14655,12643,10800,12679,9923,14040,14067,10591,10014,12279,13673,11273]),(280060,[12482,10287,9488,9335,9943,5635,6173,7137,17191,7067,15842,12888,13059,13382,7556,9280,13853,15160,13404,9896,8205,9391,11536,12773,12442,6655]),(316626,[9817,13553,13545,12169,14983,7292,14704,7337,15083,15231,13534,4174,13223,13410,9999,13359,10527,11143,11344,7808,18023,14755,10854,9778,15021,15960]),(283516,[8394,12302,12181,7827,11944,13120,8906,7010,10418,6222,11251,11388,13665,7734,15080,17666,14223,7220,3299,13318,9816,15168,14758,14015,5646,10945]),(277602,[11371,11209,15288,8528,9527,12533,14695,7302,9803,11459,12635,9896,11204,8139,13187,9736,3683,7085,16133,14021,6747,5223,10404,8948,15441,13405]),(301143,[13220,10866,9099,13956,14791,14024,6370,15311,10645,3027,12709,12232,11455,15048,5679,11307,9682,3825,14712,13821,16009,13130,11759,10756,11618,16092]),(304989,[14429,8530,10277,14355,13260,10131,16244,8579,5590,11776,4074,11163,17710,10875,12817,9471,17240,9366,16805,9055,13824,9369,12812,17412,10028,9797]),(310493,[8998,5714,11788,15578,11926,16987,14205,14270,19395,15254,12244,12964,11076,6831,9064,13341,9762,9427,14668,11866,8425,15567,9715,13763,10538,7127]),(302495,[18569,15033,10546,9637,15223,15525,10417,14041,11529,11374,10559,13333,10227,7079,12690,7427,13093,14551,9592,2905,8255,15849,11019,7610,11351,15061]),(289649,[5967,11423,9024,10910,5296,14724,10493,15498,11684,13922,5434,9225,15253,11909,7799,15459,13795,16589,10185,10978,12211,5530,11934,7285,11900,15222]),(314771,[12239,16933,12250,15630,12367,12545,14127,13394,7355,17723,17238,12041,10684,14561,7505,9417,15990,7770,6281,14068,7819,8145,14936,11393,15600,6760]),(271976,[3725,12544,9639,7160,7668,14398,8816,16787,9042,15330,6099,10605,9683,12926,8086,13674,12902,13692,9160,10530,14520,7148,4623,9951,12054,11214])]
private def n5_3 : LNR := [(321164,[14059,12624,11347,11441,9683,11300,12233,13307,12525,11978,13083,12735,14734,10862,13566,11659,11101,12135,10777,13638,15287,9830,11739,13324,13723,12474]),(273240,[14583,8800,10455,8878,9616,6414,6305,6767,15637,7906,15193,8855,9151,12104,9971,9548,14089,16881,13410,11085,11053,8208,10670,11979,10639,5043]),(341790,[7530,14893,10639,7551,13520,13245,15101,13111,11403,11069,14509,11436,10311,16124,13618,9299,14724,19768,15994,18242,7347,15288,12603,15098,10840,18527]),(284123,[9982,11886,13065,7896,9595,12789,10972,7916,10311,7176,11955,11566,10495,7613,14378,17359,15509,6107,3409,13714,10806,12428,16154,11503,6761,12778]),(273085,[9943,10315,13230,9006,8833,13617,13071,4201,8616,14590,11731,11388,11244,8605,14156,5967,3145,8043,15255,13724,6389,8388,10569,7934,16071,15054]),(315504,[13581,13852,13189,14067,16711,15558,12438,15214,4275,15604,18437,6168,13211,13875,8857,12859,11994,12250,9326,14300,8029,9950,12762,11866,12774,4357]),(303877,[13280,10776,12734,16098,12500,8558,13540,9713,8138,11540,6284,11982,16453,11170,12550,8998,20329,6694,15710,8965,10449,9835,10166,16584,8469,12362]),(314029,[9632,7603,11113,15436,12056,15764,16458,12237,21539,15772,11740,14297,11775,5817,6102,11707,10358,10380,12940,14399,10519,13359,11229,13430,8257,10110]),(290690,[17398,12964,8724,10231,14525,15587,14150,11912,8173,8955,11248,12904,8561,5226,10750,8244,11375,17402,7753,4348,12991,14583,8396,9119,11225,13946]),(299836,[14055,10758,14837,11113,13565,5087,12905,10578,6427,16589,2971,10717,14791,10407,11244,7501,18271,8867,14754,11776,14282,12612,13828,15211,6999,9691]),(315942,[12482,16890,15068,17661,16429,13081,10758,15123,6519,15193,17294,8341,12308,13138,10864,12460,13184,10817,7917,13956,6803,9642,10905,11071,14470,3568])]
private def n5_4 : LNR := [(320455,[14251,12744,10097,12157,10697,10304,11625,13966,12053,11532,12198,12099,14090,10297,14594,13750,10816,12701,11067,14450,13307,11558,10606,13728,14045,11723]),(310127,[8151,7822,14208,17720,15605,9633,12033,13921,10409,10571,14147,16813,9656,14542,15183,13947,3560,15183,10477,8269,12996,5983,16039,13370,6524,13365]),(336431,[6945,13261,13187,8332,12092,13973,15236,13602,11739,8808,14713,11153,8609,13694,14250,8238,16904,17775,15816,15463,8126,14438,13220,15317,13234,18306]),(292745,[9774,13804,15068,7935,8994,16006,11379,8172,11586,4653,11672,8275,13222,6555,14104,17610,12797,9064,7234,11927,12198,11597,19698,11333,7325,10763]),(272431,[3900,12390,8861,9594,8087,12285,8857,18346,10739,14563,5821,10120,12041,11619,8420,15957,14567,11655,10100,8220,9742,5555,6174,10802,11680,12336]),(323122,[12059,16289,13847,14834,17213,13255,13041,14324,9188,15346,16542,10877,13468,11720,10296,11647,15794,12460,10746,14703,7193,8362,14395,4872,14002,6649]),(312564,[14755,7842,12542,14212,14067,10089,14838,7139,5790,12662,5744,13174,16602,11481,11755,10846,19626,10717,15498,10585,13667,9433,12433,15166,9553,12348]),(314365,[9981,5554,8604,14950,10562,16696,15546,12761,17168,17499,13673,12638,9466,6337,9288,14976,11824,9543,15591,11149,10013,15532,12253,15150,10407,7204]),(319741,[11266,10032,13021,16073,12248,17444,14631,10625,21305,15791,9470,12979,7663,8689,9271,12724,11259,10817,13662,16685,11368,15645,6784,14406,7773,8110]),(304089,[12611,10976,12703,17544,12773,7931,13903,6660,6552,11194,3260,14278,19104,13051,12105,9091,16798,10110,14912,12252,10884,13343,9561,12972,7883,11638])]
private def n5_5 : LNR := [(316264,[11649,11193,11510,12298,10096,11784,9564,13831,12431,12545,13861,14967,12875,9232,13998,10867,13426,12159,12284,10723,13559,14208,11949,9876,13086,12293]),(275094,[13437,5960,5042,6936,11063,9769,8293,5956,16997,8792,12998,12327,15168,15407,10566,6408,12947,15105,9299,12929,11572,7609,12024,10845,11750,5895]),(322320,[8464,13032,12579,7634,18053,7528,15328,6813,11616,15120,14025,10758,11332,15671,8765,17941,12075,11643,13876,3076,15767,17212,12465,12655,18990,9902]),(301132,[12048,13058,8852,15402,13278,12480,6804,11622,9499,4583,8197,14090,10447,17318,7356,13467,8638,8453,15446,15941,12123,17286,10578,8609,13126,12431]),(320632,[11215,12521,10800,17080,13311,11834,8866,12621,13604,16154,12066,15049,6628,15634,14931,11927,6959,11820,11680,8302,13409,5009,20271,15991,8490,14460]),(327090,[9889,8828,15166,7200,10622,9252,17695,17946,10803,11606,12042,10133,8035,17415,12236,5845,14027,15709,12114,16441,7534,16235,15298,14368,14080,16571]),(278758,[9000,12198,16019,5648,12819,12421,5974,9396,9442,11945,7784,10049,9698,7687,12953,11897,14375,6600,4184,16512,16174,14203,13704,13976,4659,9441]),(294927,[18512,19037,11111,11725,11107,13852,16857,11838,7860,7045,10909,11448,6425,6977,10836,9062,9543,16903,7515,6699,13466,13164,8876,11668,11261,11231]),(289606,[5997,12613,11173,9923,4790,16717,10821,18072,12350,12340,4896,10066,15497,12070,7348,17989,14159,16347,10768,8455,11015,4069,8068,8583,11207,14273])]
private def n5_6 : LNR := [(320275,[13745,10808,11644,10770,10885,12727,11054,13531,9836,11907,12700,13959,12871,10010,13278,13787,10839,13405,11851,12570,15295,11385,11975,13707,14619,11117]),(281267,[15340,5772,9363,5567,8334,11765,6146,9441,14160,13375,19181,9822,13276,16631,11159,9144,14848,13828,12452,9507,9919,8302,9965,12207,6249,5514]),(285056,[12239,11628,13030,10822,7595,12785,10399,5004,9242,16502,9902,11467,12153,10222,14820,8452,2607,9288,15279,14434,6256,10289,10310,10048,14604,15679]),(294910,[12936,10577,10675,12252,12953,11110,6884,15075,8329,6593,11633,15156,7947,16000,3560,12030,10527,5373,14696,14342,12361,15421,12619,9507,12075,14279]),(309464,[8123,12184,12721,13633,16330,8099,11230,14783,13192,14473,9700,18144,7617,16140,18052,10849,7361,10839,11118,10153,13991,6790,16431,10927,6090,10494]),(337543,[7551,12089,13658,9199,15939,14708,13342,12783,11678,11386,12093,13192,9374,16509,12263,9474,13381,18430,13788,18521,7436,15173,10009,17459,11456,16652]),(304409,[8071,7576,12518,16921,6303,13969,16105,11666,17063,14571,11879,12505,6796,5663,9579,12303,11877,11325,15274,12570,11799,18465,11541,11921,10626,5523]),(296434,[20935,18404,8242,11127,10298,14185,16153,14349,10551,8359,10319,8726,8274,9614,12538,7744,9168,16222,9225,5341,10728,15982,10667,9045,8551,11687])]
private def n5_7 : LNR := [(312497,[13941,12366,12381,9640,11538,10070,12040,13326,13882,11728,9849,14412,13340,12471,11470,14659,9428,12088,11353,13494,9237,11696,10803,13416,11763,12106]),(281710,[12060,9821,14325,10156,7179,11224,13199,7308,9148,7457,10973,10085,6826,8784,12671,14906,14332,6126,0,15011,11780,12771,18572,13672,11341,11983]),(278241,[10668,13591,16695,5538,9929,11164,11942,7388,7577,16722,9296,11428,10247,6015,13040,5607,5510,7627,17143,14609,13364,8987,9996,9590,12230,12338]),(301117,[13885,10770,10429,14842,13869,15552,9321,13806,10348,3529,9773,11156,7751,16538,7489,12685,9410,7827,15670,16276,16248,15261,9048,8216,10151,11267]),(308284,[7430,11995,12791,19402,14046,9257,8627,13030,10518,11681,11827,18347,8182,14180,19910,11423,6628,14206,10726,5943,10935,9681,15249,11391,8636,12243]),(311485,[17063,6439,13710,17477,13116,9186,16023,8021,8194,11267,5108,11496,19924,11039,10875,8222,18765,9325,15403,9137,12380,9369,10392,16658,10325,12571]),(308935,[8306,12032,6753,17265,5705,13305,14246,12908,17937,15979,12321,12099,11701,6626,9351,8834,10549,9246,13348,14317,12220,18569,12086,15439,10128,7665])]
private def n5_8 : LNR := [(323560,[12985,12209,11977,12041,9290,12345,10859,13618,11008,12163,13954,14309,12838,9842,14695,14542,13269,12239,13748,11315,13171,12717,12788,10478,13221,11939]),(283004,[15289,6128,13479,8021,7672,10353,6586,7309,15581,8269,15099,11336,12727,15417,9781,7585,13888,17955,11887,10268,11533,8716,11579,9329,10570,6647]),(321074,[10399,12683,14758,11700,12499,9869,15188,7055,14112,13946,16989,8727,15158,18082,10040,15608,10429,9688,8774,6483,17540,15862,6784,10647,12344,15710]),(331119,[11565,13846,16888,10376,15096,10844,15080,7351,17375,15411,13303,8740,13437,18219,10980,15235,10858,8729,12646,5088,14984,16653,10209,9396,13989,14821]),(296084,[12722,12422,9199,15027,13321,12389,8434,15933,10916,2310,9982,11585,11850,15497,6265,11844,10210,5311,15198,15863,13837,13569,12043,6493,11009,12855]),(304809,[5877,9724,11588,18218,17006,6477,11363,14852,12173,11666,12677,14764,10111,12440,16105,10219,5056,15400,10549,8322,14439,5503,19002,10950,6899,13429])]
private def n5_9 : LNR := [(324113,[14312,13231,12073,11860,9147,11490,11477,14151,11318,11437,12625,13659,13541,11644,14201,13851,11221,12108,12386,12995,13999,12315,10871,13646,14267,10288]),(274133,[14685,8145,11438,9168,8306,7141,4556,6559,15542,11180,14675,10974,10391,15163,10188,8995,14112,15111,11240,10561,8695,9832,9220,12803,10455,4998]),(321443,[11785,15765,16016,11147,11194,7553,14533,10064,17835,15587,14774,8214,13579,16241,8913,14551,11487,8960,9481,6334,14452,15316,9111,10115,11347,17089]),(273947,[7335,12076,10986,9553,8517,11319,11350,4992,7218,14176,12765,11337,14354,8583,15992,5282,4191,7344,15041,14223,9682,10892,9223,8314,15686,13516]),(291275,[14251,5136,7314,13678,13275,11346,9302,14029,7544,6066,11849,10280,8175,16831,7863,13345,9605,6346,14204,15497,15453,15439,12966,5330,13022,13129])]
private def n5_10 : LNR := [(320696,[15053,13777,11916,11194,9845,9486,11180,14396,12438,11910,12083,12589,13902,10495,12916,14562,10223,11980,13841,12970,12300,11937,11628,13553,12606,11916]),(271231,[12791,9145,11069,6715,8397,5620,8477,7824,16861,8346,14275,12381,12184,13315,9183,7409,14244,16588,11845,12828,10907,8954,10175,7009,8839,5850]),(294024,[9253,11102,16080,8565,12406,15524,5743,9480,11745,7138,9505,6442,14622,7236,15622,15012,11462,9399,4224,13155,11345,13984,19015,15165,9143,11657]),(274851,[9774,10267,15150,9164,9956,12018,11241,5804,7728,12313,14252,12647,9365,4749,14444,7005,5789,7441,14317,12541,10734,8047,6913,10728,17737,14727])]
private def n5_11 : LNR := [(322967,[14083,13605,12006,11712,10834,10978,12681,11706,10574,11201,12297,14686,12882,11241,12077,15196,11238,12807,13370,14027,15356,10988,11280,12823,12433,10886]),(333053,[7563,13484,10646,7300,11245,10488,15983,15269,11855,7991,15832,9326,10870,14720,14664,9122,14726,17638,15073,17188,6704,15387,12239,18314,11618,17808]),(296460,[8184,13654,14375,7353,12448,15037,7129,8320,12479,6482,9554,10665,14863,7708,16494,15155,14103,7566,2759,13800,11490,15176,16272,14083,12191,9120])]
private def n5_12 : LNR := [(322830,[14264,10762,11668,12517,12212,12790,10286,13165,11441,13425,11625,11429,10668,11873,16126,13331,13437,13051,12866,12765,13341,11817,11835,9477,14318,12341]),(280338,[16296,8702,8286,9608,9045,9909,4344,5062,16833,9466,16760,11064,8252,14670,9038,10489,15361,14631,13771,8626,10430,5758,11583,13803,9191,9360])]
private def n5_13 : LNR := [(320490,[14422,12563,12815,11295,11836,10171,12834,12778,14367,12963,9021,11169,10364,13686,13240,12769,11073,11218,11846,13948,12629,10458,11913,14232,14452,12428])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 11721 3571927866 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 11721 3571927866 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 11721 3571927866 cN5 5 9 = true := by decide
private def leafMasks : List Nat := [110079,106367,1096447,130287,1175544,113919]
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
  if 1415 <= ssq && ssq <= 1422 then
    let scb := gridSumCube G
    if 11403 <= scb && scb <= 999999 then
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
          if detNat a b c d != 0 && oid < 6 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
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
private def lw_0 : List Nat := [108032,414432,16833,205634,105633,116834,4032,308833,413634,313633,18432,408834,116033,409632,106434,6433,112832,216034]
private def lw_1 : List Nat := [44099,136036,58499,125636]
private def lw_2 : List Nat := [206432,412833,209633,316032,309634,12834,12033,110433,117632,210434,404832,112034,148099,32036,454499,229636]
private def lw_3 : List Nat := []
private def lw_4 : List Nat := [315232,407233,319234,211232,219233,7234,355299,251299,432836,328836]
private def lw_5 : List Nat := [157699,444899,26436,239236]
private def lw_6 : List Nat := []
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [204833,417633,212032,17634,310432,304834,419232,115233,111234,107232,11233,215234,459299,224836,147299,36836]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [214433,216832,8034,305632,408033,314434,252099,350499,333636,428036]
private def lw_11 : List Nat := [449699,152899,234436,31236]
private def lw_12 : List Nat := []
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [13632,318433,8832,404034,304033,418434,246499,437636,356099,324036]
private def lw_15 : List Nat := [53699,130436,48899,135236]
private def lw_16 : List Nat := []
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [256899,345699,338436,427236]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := []
private def lw_21 : List Nat := []
private def lw_22 : List Nat := []
private def lw_23 : List Nat := [4069,117669,212069,409669,419269,206469,108069,13669,310469,315269,216869,404869,305669,316069,112869,8869,414469,211269]
private def lw_24 : List Nat := [18469,107269]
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 6)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2980 22 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 16384 21136 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2584 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 10637 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 17664 40 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 11721 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 6 => omega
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
    (hlo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1422)
    (hclo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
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
      1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422 →
      11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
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
  have hφ_lo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1422 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 6, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1422)
    (hclo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1415 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1422) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11403 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 999999) = true := by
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
    (hscb_lo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have hssq_lo : 1415 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1422 := by rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 11403 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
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
end Support14H2B3S2T3Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  Support14H2B3S2T3Proof.solution_aux
