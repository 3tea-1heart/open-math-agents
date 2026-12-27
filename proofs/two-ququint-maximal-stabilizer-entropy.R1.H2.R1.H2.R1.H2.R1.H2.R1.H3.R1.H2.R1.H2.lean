import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
namespace Support14H2B3S2T2Proof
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
private def cP0 : List Nat := [0,1,2,3,4,6,7,8,9,11,13,15,16,20]
private def cSh0 : LNN := [[11,0,1,1,0,3,4,5,6,8,10,7,11,2],[0,11,0,1,1,2,3,4,5,7,9,8,7,3],[1,0,11,0,1,6,2,3,4,11,8,9,8,4],[1,1,0,11,0,5,6,2,3,10,7,10,9,5],[0,1,1,0,11,4,5,6,2,9,11,11,10,6],[3,2,6,5,4,11,0,1,1,2,4,11,7,8],[4,3,2,6,5,0,11,0,1,6,3,10,11,9],[5,4,3,2,6,1,0,11,0,5,2,9,10,10],[6,5,4,3,2,1,1,0,11,4,6,8,9,11],[8,7,11,10,9,2,6,5,4,11,1,6,2,11],[10,9,8,7,11,4,3,2,6,1,11,4,5,9],[7,8,9,10,11,11,10,9,8,6,4,11,0,2],[11,7,8,9,10,7,11,10,9,2,5,0,11,6],[2,3,4,5,6,8,9,10,11,11,9,2,6,11]]
private def cU0 : LU1 := [[(1,11,12,20000),(1,11,12,20000),(2,9,10,20000),(3,9,10,20000),(3,9,10,20000),(2,9,10,20000),(6,10,11,20000),(6,10,11,20000),(1,11,12,20000),(1,11,12,20000),(1,9,11,20000),(3,10,11,20000),(5,11,12,20000),(5,11,12,20000),(3,10,11,20000),(1,9,11,20000),(2,9,10,20000),(2,9,10,20000),(1,9,11,20000),(1,9,11,20000),(3,9,10,20000),(3,9,10,20000),(6,10,11,20000),(3,10,11,20000),(3,10,11,20000),(6,10,11,20000),(5,11,12,20000),(5,11,12,20000)],[(2,11,12,20000),(2,11,12,20000),(3,9,10,20000),(4,9,10,20000),(3,9,10,20000),(4,9,10,20000),(5,9,12,20000),(5,9,12,20000),(3,8,13,20000),(6,10,13,20000),(6,10,13,20000),(3,8,13,20000),(7,8,9,20000),(7,8,9,20000),(3,8,13,20000),(7,8,9,20000),(7,8,9,20000),(3,8,13,20000),(3,9,10,20000),(3,9,10,20000),(5,9,12,20000),(3,10,12,20000),(3,10,12,20000),(5,9,12,20000),(2,11,12,20000),(2,11,12,20000),(4,9,10,20000),(4,9,10,20000),(6,10,13,20000),(3,10,12,20000),(3,10,12,20000),(6,10,13,20000)],[(4,9,10,20000),(4,9,10,20000),(4,9,10,20000),(4,9,10,20000)],[(6,8,10,20000),(6,8,10,20000),(5,10,12,20000),(5,10,12,20000),(6,8,10,20000),(6,8,10,20000),(5,10,12,20000),(5,10,12,20000)],[(6,10,12,20000),(6,10,12,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(702473,[22117,27415,19553,21731,19418,26441,20732,21764,26316,20092,19984,20575,22601,16162,18318,21307,20410,22966,24376,25747,21886,25660,18815,24200,24543,19653,19800,22405,26510,22219,18003,20754]),(693977,[9152,16815,25981,22148,32307,15769,19932,21214,28301,13855,14243,28040,16740,19445,21269,23587,20934,35254,24376,22184,14139,23412,27795,23090,31358,24243,21483,12927,21245,12209,31987,18543]),(650632,[17886,20621,17303,28233,20094,16271,13089,26032,18834,23512,31278,33096,19081,17379,27129,9561,26890,21631,20955,22464,14165,12975,21968,16988,16888,21574,25818,13958,25319,23421,6763,19456]),(635383,[20635,18895,11752,24418,18980,10986,9447,20246,20379,14585,25434,32005,17794,23850,32234,10953,21442,22496,17698,21536,15616,13549,21416,22334,15201,17664,25063,19197,29848,26969,8530,24231]),(687146,[9007,19248,24820,18944,24126,10887,27886,14747,28316,17195,16781,29582,14362,23102,21706,22340,23681,29860,28305,24358,12886,26795,21077,27596,29021,23308,24512,17623,14806,16923,30095,13251]),(744026,[31371,30141,16388,20900,19558,28841,25097,23137,15808,19009,14756,33674,32896,23698,27580,34583,27468,19932,13406,18779,12799,25029,26987,21742,27674,29986,25657,19205,16202,17760,19019,24944]),(725114,[10482,24014,21093,21852,24217,20258,20479,15009,15945,22341,30257,15118,31237,31529,27567,31084,19439,28864,31188,22663,33734,29785,23565,9259,20979,22494,20677,14055,23370,26572,13667,22321]),(732388,[25210,26064,29867,18937,13242,23883,30172,30853,31175,19734,24261,30893,20886,31197,21232,23253,21494,30560,21406,21480,30181,11595,21286,20760,17593,14643,9000,25804,14247,20738,21647,29095]),(685456,[33138,9267,14486,16954,28281,20519,15537,26298,23145,26804,18195,17428,20950,28940,11298,26011,25960,17842,29130,29696,25715,22190,19023,24441,15721,33105,20451,24238,15860,12418,15245,17170]),(702871,[15258,20872,16365,20361,10958,26387,28514,17669,19589,24224,25417,12279,27153,24301,25200,17933,24247,16210,31626,12628,13365,10018,20965,23376,24121,31325,23601,29404,35104,13148,31236,30017]),(667430,[24435,18298,26733,18442,17139,26161,22779,19813,8482,21586,31813,17039,513,15071,26309,22137,16088,15313,17572,22019,24788,26844,32471,31438,26411,20778,14142,18353,20789,20476,23820,19378]),(727035,[21501,16631,13292,34429,27103,19580,32243,28882,21188,15453,25163,26521,31759,14184,18600,19645,20359,12204,16124,22837,37578,19795,25281,24263,21441,12637,31156,27263,23515,19842,32362,14204]),(710966,[22223,15408,30254,19738,16065,25305,21679,25290,27250,29890,19433,16426,21536,22415,24922,17443,24691,30110,12472,8845,21394,37543,18633,20079,14465,20246,34096,24581,25526,20501,21774,20733]),(697403,[22914,32472,35476,17901,19370,20824,14806,19420,15321,22561,16814,22608,18796,26621,13431,14025,11476,13366,24440,26292,25520,18729,22047,12473,27254,25552,33936,27905,16096,28813,26216,23928])]
private def n0_1 : LNR := [(728288,[23320,24857,21821,21524,20037,22735,21555,17280,26595,24287,20906,22058,24286,18490,20548,21488,22572,23331,25262,22294,27485,23372,26453,23648,27400,25896,20465,21434,23298,26274,17284,20033]),(667742,[10529,11767,25947,17052,31347,17795,26935,9133,25655,10495,14183,29792,20816,21013,21041,22337,23267,31556,16701,26877,12137,22784,21837,23209,25292,28794,19490,19424,23028,17083,29545,10881]),(658073,[13009,18247,18587,22439,20476,16041,15779,31543,21872,22346,17149,32287,19751,22515,28748,14532,26743,20591,21865,19688,16017,11483,22261,22421,16023,16781,26355,16889,26162,33244,5922,20307]),(619205,[13433,22649,14873,22301,14333,14776,9479,26406,14987,23357,21224,30743,23165,18108,28387,9889,19457,24999,19422,25081,20235,12554,18472,19841,12883,22024,25179,16966,23069,25550,10185,15178]),(709981,[22650,34733,28782,19743,26020,13760,24066,18963,19249,19977,19314,18580,10792,34822,10343,21264,16147,19783,17580,21141,21561,16433,27419,12581,24492,20197,33163,34979,26290,27997,20833,26327]),(723690,[28684,29156,15777,30966,22395,32814,31720,20264,19020,23123,19107,35148,25743,23794,29428,32712,22643,18122,9338,18586,16756,20126,17894,15193,26647,28699,21307,25762,10457,15561,12576,24172]),(727272,[21212,29162,23608,28528,27104,25011,26442,21493,17600,21034,37147,10849,20906,23640,27710,30717,18396,29626,36526,24821,24592,22607,16932,13987,13346,19772,26706,9382,20918,22803,19317,15378]),(758459,[32080,27158,29299,13270,12058,19888,30094,31266,26251,19399,29954,34173,24671,33772,19532,18708,21859,32320,21026,27032,25683,20056,22449,27985,17623,16212,6287,21792,25185,17257,24111,30009]),(711362,[21344,17683,15742,29682,21672,14065,28240,26784,25088,10104,26473,23292,32301,10640,21431,21513,21806,14019,19017,23389,35937,20670,22225,21399,21914,11736,30378,30622,24548,19628,33451,14569]),(704817,[18588,28200,20693,13717,36226,16403,15418,26767,18077,29090,28047,16955,32474,19542,25456,12919,26751,17155,17373,14654,16423,29621,14011,27665,25942,23547,10345,24658,9354,33653,29492,25601]),(691838,[12093,19781,14090,22654,11254,33282,23132,17343,21152,25117,19671,10983,25716,28539,21563,14676,24677,18295,32283,12611,16618,12736,25505,24935,20394,28828,23091,27856,31131,11763,31403,28666]),(765377,[23291,19344,16793,36517,26017,17669,18505,24331,24041,26086,25815,34858,25658,17863,22661,25501,20609,13345,24283,22361,36010,22067,19524,22428,22687,12766,27460,28320,27838,22214,38770,19745]),(697832,[31493,30631,9753,28138,17587,29475,32568,25001,16345,16516,15180,28703,25281,21310,23153,26485,28343,15080,18490,19829,12210,30939,22551,10812,28644,21027,22076,15173,13916,18450,17619,25054])]
private def n0_2 : LNR := [(733242,[20638,23964,21220,25507,21408,25232,21151,24654,25422,23459,20957,17970,22270,16670,21476,23505,23651,26065,20684,30085,19686,23901,21053,24231,25042,21474,22287,25124,23917,25804,20624,24111]),(685094,[11317,16749,29636,19962,25756,14426,23211,15521,22674,20792,13014,33928,23995,18833,22604,20904,18577,31589,24746,28569,13387,25471,23537,19727,29221,23027,21209,15774,17531,11302,31233,16872]),(627054,[15796,22283,13793,24650,19516,16422,7708,26597,17096,20439,22843,27477,22823,20847,25683,7620,24607,25167,19915,22598,17822,10852,20615,20545,14677,23158,23469,13859,23536,23306,10225,21110]),(673946,[30220,10865,22114,20001,27830,17621,18281,24355,31358,26949,17698,17083,21454,22647,15530,28930,20677,14304,29401,26235,21490,18760,23520,21982,13669,25988,20576,29136,11731,13192,11956,18393]),(732781,[29934,31310,33034,22209,26229,20821,19701,20045,11793,21807,21434,24321,13930,28202,12691,19883,18177,21198,24301,25471,19346,17285,20478,13040,19839,28940,31191,28288,23089,32546,28579,23669]),(730059,[31802,31843,12236,29177,15910,24392,30920,22638,20811,18733,10955,28565,23055,25308,28991,29152,26109,14014,21826,17631,18078,23691,27364,24989,28145,28797,20632,15880,16634,24904,18873,18004]),(751434,[16990,28913,23807,18706,30387,25177,24546,14770,17913,21227,28507,16550,26755,29659,34837,33984,25264,29011,30059,23644,30959,27628,21071,16103,15136,15534,27035,16675,26904,21616,14216,17851]),(667248,[27714,15138,26878,21016,12441,22156,20160,27508,24933,29619,21587,14580,17505,23382,24973,23313,11396,24432,6146,12865,19775,33101,16661,20210,22423,20846,31519,12900,25608,16196,22122,18145]),(737362,[21664,16927,12637,15504,17687,23671,31539,17193,25221,29231,26971,17858,22154,22677,27969,17124,20420,19836,34938,13500,13955,12809,21016,27279,28160,26273,31663,27819,32073,17868,29251,34475]),(714379,[22186,27799,18700,17039,32703,16703,11331,19911,28767,29872,28621,22932,29960,25361,23380,19993,27613,12555,17661,16835,18859,25633,14734,20759,28556,16801,12540,21755,19777,27858,34383,22802]),(688855,[17080,17363,18563,22056,9791,28848,24296,10091,23806,27259,21861,12642,30731,22926,20664,17626,19488,21179,28282,12713,18096,6410,26786,20958,27164,26424,25007,27392,27478,17232,27328,31315]),(735824,[11693,27394,21960,27985,28033,24929,26232,18077,17340,24104,26230,13645,25055,34577,31110,27305,16699,25172,34397,25302,31249,27313,19771,16789,18034,21595,19495,14001,25570,22598,15095,17075])]
private def n0_3 : LNR := [(734326,[21083,22675,19524,23341,20166,21931,21261,22022,25809,24635,22702,20950,20945,16545,20109,21825,25562,26065,20019,27484,25131,23756,24196,21688,25879,28217,21508,24197,23545,25406,20265,25885]),(672232,[14458,16664,27103,19373,28962,15696,26154,9360,27335,18096,17535,29068,17730,20962,18635,17005,25313,32475,24857,23734,14757,22716,24443,22612,31624,19899,21863,14611,16533,12266,26898,13495]),(722737,[30747,18837,25182,15055,15023,27094,35193,26788,27552,17247,27700,29175,21667,30082,18726,20206,23476,30219,18992,28595,28034,11899,15526,20064,16336,14704,10451,21269,20564,23770,27584,24980]),(691455,[32398,12675,18315,16403,23613,15980,14757,26497,23359,27317,20104,13843,22932,29785,16441,32907,26423,14611,28863,31429,17862,18235,26049,26970,16684,28074,20892,24140,18616,11686,17888,15707]),(724423,[25298,35781,33368,21567,26386,19419,17209,18145,11955,19695,17745,21861,20926,27558,5793,20682,22508,23144,24624,19928,18433,20163,28163,19006,20417,19960,31785,29964,24280,32010,22702,23948]),(711624,[28077,31850,9327,31429,15158,27317,31531,26949,15941,16006,13495,28982,25475,25018,25197,27719,26430,13764,21718,16893,12608,33010,23447,15059,30655,24796,19883,17291,13025,19241,19515,24818]),(647750,[21231,17312,31285,22149,18389,24713,22877,18018,7545,19096,23129,18830,11024,9111,25020,21590,19391,14744,20711,17413,26133,25204,33135,29561,19013,20222,9558,16258,15820,22910,20736,25622]),(728540,[17671,20522,16582,34685,25293,14745,25839,32066,23638,12332,25133,22733,30543,16395,19896,22489,20321,11303,15889,23006,40332,19354,22557,28768,21763,15863,32622,28946,23077,17332,33666,13179]),(678281,[14752,17524,26947,15951,18093,31645,19610,18247,12401,20589,30086,28468,5740,15933,22669,27304,17349,11442,19788,17785,27303,27712,32577,30834,21889,20570,14178,23792,22791,23417,22635,18260]),(666512,[20601,26580,15001,9303,34843,16953,20394,21664,20912,31039,29865,15801,32405,17876,23570,20468,20111,18378,14154,13369,19125,23541,11869,17710,26949,19327,11492,25279,16542,29205,23859,18327]),(747821,[28547,28677,25916,13908,15060,22739,28319,33098,26979,18228,27168,31030,25466,32671,17030,18321,19701,32697,23083,23188,26899,17785,18350,31397,17030,20321,9042,16716,21454,19886,27089,30026])]
private def n0_4 : LNR := [(737168,[20963,24519,20840,24590,19667,24381,19878,20399,27881,24941,24090,21396,22696,16148,19519,23487,24279,25004,22843,27415,22097,25313,24029,24283,24937,20585,22684,24589,24505,25829,18915,24466]),(737645,[18882,22460,24980,28043,29733,24142,26854,14003,18118,20933,21745,13305,26653,31483,33393,29864,21087,23394,30072,27534,28107,26343,22265,16144,15272,19594,20300,10426,29626,27996,17586,17308]),(732275,[28471,24502,26791,6744,13447,25226,30533,29738,26345,18158,24706,26315,29840,26566,21849,22285,27295,29853,18958,26490,25516,11506,26424,23832,15950,15310,14182,15387,21987,23697,27780,26592]),(665238,[28075,9794,15301,16244,21708,15584,12202,28716,21101,23454,17842,15332,22204,28913,14882,33696,25082,16224,29683,28744,17344,24105,23717,18878,18413,19639,18311,31186,19276,12533,17318,19737]),(697350,[23399,37328,31721,18693,27666,16378,22845,20050,19193,23286,9299,21205,12058,25495,8961,21344,19027,15452,20085,25681,23638,14874,23015,12933,20354,22296,31148,26529,23427,28924,24300,26746]),(704266,[24436,25924,17011,12867,40031,20043,16879,20887,25175,28166,25249,19568,28114,19224,29645,13094,18655,16667,23097,14661,13125,28336,14954,24851,21672,18513,13826,26704,15281,28744,29411,29456]),(698989,[27545,13575,29808,23478,14535,21292,23753,28323,29739,29841,19743,13909,16686,22448,23545,20928,21978,31743,4698,10616,25089,34014,15267,17548,16514,27140,34785,17909,21174,18226,21368,21772]),(688049,[22669,13825,36471,23260,11933,22585,19847,28152,32691,25655,20677,17666,25623,26290,19394,16893,13171,18306,13929,11148,21912,34822,13636,20259,21940,24310,27413,17400,27387,19457,19008,20320]),(648368,[18722,11240,24308,19139,22984,32323,26143,16195,14276,14235,30472,25014,8148,11857,19299,25737,18358,9000,14048,19676,25508,24535,28615,25805,18687,22210,18148,15956,15939,24194,18142,29455]),(660051,[32619,9511,15456,12747,20251,16515,13640,22206,21228,26235,18961,15171,24000,26930,13019,33084,23548,18325,30900,23226,21786,21092,24472,24974,20719,22888,21902,25810,12598,16966,13135,16137])]
private def n0_5 : LNR := [(730215,[22997,25254,20449,26205,19264,24506,19428,22856,26182,21235,23906,18914,19172,16582,22346,24289,19729,28205,23468,27359,19586,23515,23067,25630,22777,22522,23654,23550,22242,24823,21850,24653]),(663926,[11739,19038,23397,18764,28310,16900,26542,14822,21932,20965,19398,27153,20461,20235,17595,16927,17385,33551,20226,27086,11270,26418,23632,19483,29374,23497,19748,18383,20212,10790,29882,8811]),(647855,[16921,20595,17434,24511,16980,12796,11565,27464,16597,24807,22292,32219,18911,16176,29282,9910,28834,23237,20415,23699,20762,13559,20083,18421,11982,28015,23180,14056,23783,28232,12766,18371]),(667385,[14405,16063,15396,18014,19734,15002,18032,30475,14111,25526,23297,31084,23362,21229,31073,8272,22213,22131,20523,29784,15688,13644,22079,22105,16022,24010,29759,17386,24420,27941,8864,25741]),(739020,[26535,31610,28681,26218,27101,15105,14991,17678,14943,30167,19220,29805,11346,29957,9238,28805,20827,19685,20847,21458,23485,17911,21880,13959,24593,19980,29220,29610,30108,30094,30808,23155]),(697438,[19452,24495,17657,22732,27851,14852,32076,15272,14342,20877,28633,10253,31326,23352,23721,31574,17875,27290,31371,20428,26401,27757,19196,13771,19491,14849,18844,11591,32088,28379,10433,19209]),(711418,[23227,17023,33286,21095,17875,23963,23403,26479,27728,28038,14608,18027,18804,20070,28231,20396,26957,28413,14601,8153,26057,36080,11855,19720,14873,22362,32037,24537,22259,17849,21096,22316]),(742796,[21097,20585,14127,35330,25582,18583,26531,31040,22403,13792,26864,25109,31976,17300,21439,18926,19650,16292,19603,19400,40060,20735,26504,25977,22092,13939,30045,27836,22220,17562,33079,17118]),(680677,[17404,19115,24199,24770,15607,27343,24366,16307,22109,26278,20572,13030,24929,16501,23263,19242,24404,16297,28581,15069,16098,5996,24871,19052,28820,25112,20793,19573,34240,10065,26545,30126])]
private def n0_6 : LNR := [(725161,[19189,23939,18250,25641,21982,22936,22781,24684,24912,24890,21522,18559,19273,18312,22234,23796,19570,24479,19578,29582,19944,24470,23226,25181,20991,22386,21108,22869,23255,26515,22477,26630]),(692550,[9602,15287,24418,16796,26181,13537,31032,14007,24020,19440,20044,31777,21939,20879,18230,21019,20889,31718,27023,25169,9059,25583,23008,27308,30032,23928,24706,20066,17255,18003,27531,13064]),(636980,[13745,21517,14666,25453,18074,11228,14034,30179,12834,19512,21537,29356,16262,20108,25185,10437,30179,22923,25343,21319,22253,11410,12973,25743,20834,19910,27668,16165,18320,25091,8418,24304]),(718610,[27620,6611,22661,20907,30087,25164,14379,31955,25536,28925,16712,19087,19520,28319,15983,29238,26925,18054,31820,26339,22307,21951,28099,22419,20137,27553,15073,30307,22229,14182,12252,16259]),(682348,[27976,23685,8888,26291,20786,31761,30915,24130,22141,11402,13516,32798,21215,22102,17819,29331,23837,8676,17911,17416,15541,30008,24327,13492,30148,19697,25172,14974,11585,22202,16299,26307]),(648309,[26510,18656,26107,14089,17400,27300,22379,10730,8601,19067,28996,21812,9881,10644,22344,20451,19452,15122,17631,21537,28350,27470,23764,31217,23040,20801,12789,18877,23825,19996,17449,22022]),(696302,[30438,15176,31385,23301,15942,19926,20126,25999,31609,30794,19275,12803,14443,20599,25937,21281,21692,27403,13674,7957,24140,35474,16037,16401,17630,21517,32808,15418,21695,18080,25089,22253]),(698927,[21603,27721,18343,14614,37441,18874,13158,23228,26547,24736,28451,15040,29061,22353,30859,13845,26787,15476,16989,12065,17380,22329,21597,21770,27161,18864,10709,25023,14912,29162,29977,22852])]
private def n0_7 : LNR := [(722101,[20747,23652,20048,24199,19148,25000,20340,19699,22121,22373,19633,18283,23532,19413,22444,21666,22490,27373,21029,29527,22286,25376,18146,25006,24168,24040,19536,24935,23832,24578,20871,26610]),(667683,[16039,13699,24211,13673,26297,13260,30537,12728,26672,10344,15176,27639,17545,15424,23283,19138,21470,34696,24362,24467,17472,25273,23398,20335,29265,21066,25614,24103,17185,16191,26213,10908]),(741451,[29048,29588,28606,12756,17853,22039,32461,33863,28137,20938,27859,30199,23641,30448,18408,14889,22825,26493,21156,29032,26025,16707,20360,26923,16182,16714,10747,17094,21336,17512,24932,26680]),(704918,[29566,35183,29397,20634,26479,19194,16283,11405,16145,20667,20232,26851,21131,26800,0,19286,14573,23575,19837,19166,20355,18874,26445,19491,19952,27324,30966,27318,24649,25747,20799,26594]),(671062,[21935,26911,19093,15674,36156,18455,15004,18768,29994,24412,21328,13562,27143,20628,26477,20027,23971,17490,15080,11363,19939,19799,18399,20744,23316,15670,8395,23949,14997,32901,28325,21157]),(657268,[16161,16088,28247,22298,17012,27610,21968,16746,14106,22327,32560,23073,9288,13682,17747,22823,21180,9018,17470,25087,20652,30919,31366,26647,14264,18628,11356,17830,21316,22346,24070,23383]),(673960,[17191,14485,25689,15992,23562,27126,21904,13727,12284,15501,31684,27118,6074,16645,26446,28831,20718,11492,17016,20176,25079,28134,24865,29315,18300,19358,16755,23794,22982,20511,20553,30653])]
private def n0_8 : LNR := [(710379,[22302,22394,20822,26862,21398,30017,18941,19327,23397,23937,20206,22442,20872,19390,21295,18094,21679,24658,22941,26680,20328,24908,18643,23716,19230,17060,22240,25946,21984,22459,23668,22543]),(730162,[18576,27709,23250,25353,28274,26395,22365,18292,21532,13531,33442,12529,25581,27568,30419,31558,14404,28829,35090,25052,28124,24803,18050,16323,13694,22779,25442,6573,20617,26209,19274,18525]),(674038,[32868,9631,22925,16468,23221,20362,12299,26372,20294,25697,20068,15416,23088,26499,16750,28926,25719,11947,27853,33901,15545,21976,20068,21760,21300,27364,17660,25092,22961,12874,14168,12966]),(680519,[23302,22773,18072,21746,10965,26063,26298,13636,22781,25393,25764,7913,23165,16234,22264,20094,27498,22323,28823,11833,15759,6122,24555,21360,21956,27723,24487,19299,30894,16001,32655,22768]),(694076,[17511,29831,18092,19623,31334,19681,13764,26330,25740,23116,25428,10210,27427,25052,29763,21440,17715,16409,14594,17190,13153,19662,17736,27420,30759,22044,10620,26956,17099,33987,28951,15439]),(696850,[17189,14750,32284,23476,18277,23813,22201,31091,31976,27469,19176,19122,22617,24749,15240,23498,22693,23006,11934,5305,19215,31247,17240,22080,19684,19899,30979,17213,26610,24693,17358,20766])]
private def n0_9 : LNR := [(720926,[23184,18621,19050,25043,22413,25230,23956,20086,20862,23854,22801,20382,23096,21212,20718,21295,22423,26390,17077,26615,24187,18629,18942,25429,25118,25343,22903,23235,20388,27891,19077,25476]),(626477,[12726,20782,12626,26440,14204,13672,7770,23084,22383,22971,25077,35052,18976,20031,26848,7744,27467,24759,24097,20709,14623,12495,26266,17175,14359,19766,25976,14373,22625,26870,7687,16844]),(674536,[27455,11028,15750,20832,30842,12121,13214,30327,24756,25481,16936,13771,20055,23884,13133,30156,20709,20130,29315,25114,25265,20258,27526,22914,22353,23593,19226,23136,16927,8382,13094,26853]),(730034,[25736,34197,35039,22797,28928,14586,24445,18641,18373,17910,20520,18858,12067,32506,10703,19870,22485,17396,19474,23022,21572,16812,29680,10558,27522,22926,30992,33142,26337,29116,20057,23767]),(718049,[21599,18124,31726,18644,15566,25752,18830,28729,26506,28710,16015,16865,23333,25267,25929,22802,20926,26400,8365,11080,25100,36197,16546,24739,15064,24895,35976,20076,25705,18363,22754,21466])]
private def n0_10 : LNR := [(698043,[22674,23563,25850,26149,19304,26688,20356,21311,18556,19855,16651,21555,24218,18918,26324,20130,20725,23179,24094,21943,19265,23295,19664,19990,18300,18346,19130,27329,23670,20570,23551,22890]),(750411,[21471,25380,19220,24788,28832,25119,17848,14266,21604,15085,33632,20029,23699,35494,33987,30417,15997,31979,34825,19816,34139,25113,19529,17162,21306,19197,24278,14366,23937,22389,14589,20918]),(722601,[25262,20508,29669,9151,14286,24570,28841,34384,28212,16623,19831,28629,26417,30571,19806,24109,25227,28799,16500,27906,29154,7216,20939,22591,16921,13832,12599,15730,23572,28735,25387,26624]),(683401,[21762,29274,19905,22300,35971,22123,20008,17106,30597,31770,26434,16392,24426,22413,28920,21370,24564,17189,7299,16913,18674,13516,14356,17945,21971,24961,9800,28202,7990,23166,25232,20852])]
private def n0_11 : LNR := [(739498,[22944,19529,24404,29682,21217,24554,22197,20354,22411,24938,20925,18826,22363,21818,23610,24519,22287,24129,21152,29784,19725,23691,23159,24616,22616,22937,21063,22777,20310,27384,24284,25293]),(703270,[6948,18063,30106,12594,29993,18331,24114,15406,22769,14406,15243,34779,27089,17304,24581,26454,20689,32749,18850,29510,13549,23039,26103,22581,28858,29886,26356,17706,19816,10991,28521,15886]),(726386,[29715,32385,29465,16154,27102,20181,24109,25894,11298,21072,17492,20565,14839,24206,12385,17426,12757,20036,26798,22279,20593,17901,22303,15460,25165,26269,33583,32101,25639,33995,22452,24767])]
private def n0_12 : LNR := [(698097,[21775,27086,18564,20205,21031,25522,20394,21387,22196,21304,15144,19909,18516,17308,18858,18797,25270,22912,23417,25153,26388,24226,17968,24596,24678,23309,20775,21930,23513,21383,22012,22571]),(682862,[35824,6681,22239,20781,23747,12209,15081,23414,21965,19049,15368,13653,26619,27446,15798,28606,21730,16684,30538,27416,20497,22158,21683,32861,16949,28939,16930,27765,17356,18058,14143,20675])]
private def n0_13 : LNR := [(731683,[24835,20621,20823,26106,22369,28528,17438,19665,26493,21420,21321,21641,20277,20393,22252,21968,23943,26973,22333,27006,23322,22042,21192,23598,26107,17398,23470,23777,23355,25869,21890,23258])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 16384 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 268435456 21966 15440164992 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 268435456 21966 15440164992 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 268435456 21966 15440164992 cN0 5 9 = true := by decide
private def cP1 : List Nat := [1,2,3,4,5,6,7,10,11,12,13,14,15,16]
private def cSh1 : LNN := [[11,0,1,1,6,2,3,11,7,8,9,10,8,7],[0,11,0,1,5,6,2,10,11,7,8,9,9,8],[1,0,11,0,4,5,6,9,10,11,7,8,10,9],[1,1,0,11,3,4,5,8,9,10,11,7,11,10],[6,5,4,3,11,0,1,2,3,4,5,6,7,8],[2,6,5,4,0,11,0,6,2,3,4,5,11,7],[3,2,6,5,1,0,11,5,6,2,3,4,10,11],[11,10,9,8,2,6,5,11,0,1,1,0,2,3],[7,11,10,9,3,2,6,0,11,0,1,1,6,2],[8,7,11,10,4,3,2,1,0,11,0,1,5,6],[9,8,7,11,5,4,3,1,1,0,11,0,4,5],[10,9,8,7,6,5,4,0,1,1,0,11,3,4],[8,9,10,11,7,11,10,2,6,5,4,3,11,0],[7,8,9,10,8,7,11,3,2,6,5,4,0,11]]
private def cU1 : LU1 := [[(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,7,13,20000),(6,7,13,20000),(6,11,12,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(2,10,13,20000),(3,11,13,20000),(3,11,13,20000),(2,10,13,20000),(5,8,13,20000),(4,9,13,20000),(3,7,12,20000),(3,7,12,20000),(4,9,13,20000),(2,10,13,20000),(2,10,13,20000),(6,11,12,20000),(3,11,13,20000),(3,11,13,20000),(6,11,12,20000),(6,7,13,20000),(3,7,12,20000),(3,7,12,20000),(6,7,13,20000)],[(6,7,12,20000),(6,7,12,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(3,8,12,20000),(3,8,12,20000),(6,7,12,20000),(6,7,12,20000),(3,8,12,20000),(3,8,12,20000)],[(4,11,13,20000),(4,11,13,20000),(6,8,12,20000),(6,8,12,20000),(4,11,13,20000),(4,11,13,20000),(6,8,12,20000),(6,8,12,20000)],[(4,11,12,20000),(4,7,13,20000),(4,11,12,20000),(4,7,13,20000),(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,9,12,20000),(4,11,12,20000),(4,11,12,20000),(4,7,13,20000),(4,7,13,20000),(6,9,12,20000),(6,9,12,20000),(5,10,12,20000),(5,10,12,20000)],[(6,7,9,20000),(6,9,11,20000),(6,7,9,20000),(6,9,11,20000),(6,7,9,20000),(6,7,9,20000),(6,9,11,20000),(6,9,11,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(151302,[4098,4181,4932,3665,5733,4512,4117,3971,4635,4571,4295,5110,4031,4288,5006,5256,5128,5013,4269,4938,5694,5334,4772,6468,4953,4180,3561,6124,4853,5520,4214,3880]),(160548,[3110,2704,7797,5478,4293,8018,3830,4529,6087,5712,4772,4694,4849,2534,6737,6800,1799,5849,2827,6457,6112,5699,3992,3971,5631,6934,7081,4484,3782,2449,5577,5960]),(145564,[6638,5326,3832,5514,7176,4323,3821,1966,2046,2436,3174,3838,6949,4117,5163,5867,5114,5637,4411,3483,4299,6535,4183,2807,5417,4201,7960,2930,7227,3947,2731,2496]),(150874,[6257,7015,3055,4211,4561,5675,3700,1633,2835,4375,3941,4244,8254,4949,4425,3186,5550,5431,3600,3297,4114,8643,5829,3237,5924,3139,7716,4107,4801,6463,2184,4523]),(141655,[2511,5985,4304,4247,2727,3964,6731,5931,2323,4196,4311,5513,3799,2630,710,5954,3113,3349,3789,4467,3376,5534,4583,2788,5196,6252,3440,5080,6950,7169,7410,3323]),(125942,[3159,5862,2609,4884,3518,5048,4633,4392,6646,4304,6787,1634,4529,2343,4646,2730,5527,2263,2282,5452,3066,5083,1493,5101,3966,3786,2605,4285,2706,2595,3192,4816]),(165301,[6151,4751,4082,7995,8160,6457,3791,7411,6860,5264,3261,4830,1931,6202,3368,5641,5867,2433,6153,7686,2037,4403,4931,4140,6712,5558,4064,5702,6014,4747,2666,6033]),(140728,[3950,4144,4367,5409,3601,2734,2893,7904,3079,4496,4089,7318,4937,5690,5778,1445,2255,8028,6082,3574,4276,5436,4499,4245,5395,4571,1775,3645,5053,2717,2848,4495]),(149403,[3644,4195,5567,4669,2381,5222,6093,6036,3643,6182,6196,3461,2301,7002,3368,4068,7097,4690,4272,4482,7996,3384,5301,3972,2365,4199,8066,5217,5595,4440,1057,3242]),(147346,[4951,4170,6668,2026,2661,3817,4116,5414,5620,5098,2647,3411,4603,6310,4911,5064,4925,5983,4812,4148,1384,1576,2096,5832,7173,3077,6609,4625,4505,6980,6399,5735]),(157431,[3687,7362,5036,4100,5535,5948,5432,5801,4213,3941,6464,6609,5294,5125,5498,7405,5127,2766,6377,1946,4218,4055,5921,8114,3332,6393,5038,917,1793,5017,5071,3896]),(151807,[4791,4446,5283,7845,6493,5456,3789,5000,4358,2590,4406,5369,5286,4607,4747,976,3508,3691,5765,3662,7513,2629,5915,3845,3188,1766,5596,6486,3419,5977,8708,4697]),(147837,[5919,2446,6547,5891,1626,3842,4099,2465,6638,4935,3148,4453,6324,6685,4657,6002,5269,5933,5460,3530,2912,1450,1924,6231,5891,3536,4643,3429,4522,7322,5116,4992]),(145399,[2586,2633,1954,3901,2341,2742,5971,5995,4470,5842,5175,4983,3390,6198,7056,6077,7188,4435,3818,5667,6820,2198,6434,2180,2960,4608,7743,5747,4076,4023,3360,2828])]
private def n1_1 : LNR := [(150271,[5933,4433,5338,3931,6419,4809,3995,4134,4529,5872,5225,5204,4948,5057,3519,5671,5194,4687,4345,4241,5233,4649,3173,4317,4436,4559,3746,4630,4507,4688,4488,4361]),(169106,[4524,3092,6039,5702,3631,7582,4067,5656,4824,6965,5056,5634,6144,3891,5373,5606,5004,6046,975,5973,5361,7822,6089,5004,5754,5727,6934,4198,3608,3893,5540,7392]),(154386,[3246,7303,1833,4961,6017,6693,6368,2079,4572,3847,2565,4698,6420,3628,4922,5323,5130,8303,5580,2977,5460,7077,5090,3885,6127,4360,5604,4924,4825,6220,2403,1946]),(152159,[5272,3389,6012,3453,5819,1655,7530,2367,4389,6462,3261,3863,4569,5244,5302,2091,4615,3332,5956,4558,5166,6270,5745,7643,5078,6184,5628,3806,6552,1109,6829,3010]),(144331,[4863,5104,4969,5110,1774,3556,6647,5116,2178,4502,4925,6754,2955,1934,2669,5325,4268,3356,4699,5474,2661,5085,3003,2565,5623,6019,4461,5215,6544,6710,6977,3290]),(128497,[3308,4470,1434,2810,3693,5441,5542,5185,6134,4765,5943,1875,6204,3539,3792,2949,3828,1279,2344,6191,3150,5761,3071,5075,2692,2578,3209,3877,3801,4886,3444,6227]),(146790,[4241,3249,5510,6644,7291,5900,3549,4460,3328,3813,4200,5233,3018,3864,5937,1970,4269,3393,5951,3756,5637,3575,5587,3811,2738,914,5833,6034,2815,6481,8353,5436]),(138505,[4211,4229,5471,3970,3340,4270,3204,7869,3202,5334,3836,7332,3795,4649,5941,2627,2331,6567,6026,2359,4246,5078,5747,3619,4825,3473,1328,3474,4652,3507,2041,5952]),(146346,[3484,4527,4992,6321,2620,3619,5384,6141,4673,5649,4927,4596,3593,6884,3546,4889,6226,4567,3826,4482,6278,3500,4682,3908,1313,4758,7854,6287,4754,4039,1223,2804]),(149824,[5686,3580,5986,4264,3209,3470,3319,5824,6909,2769,4001,3632,4708,6062,3093,3344,5531,7614,4285,4729,2403,2300,2067,7437,7009,4128,6983,3612,4744,7118,4520,5488]),(154298,[3356,7594,4581,3269,5210,6246,3194,5498,3556,2734,6912,5897,4092,5913,6466,6320,4741,2643,6761,3892,3723,4562,4692,7650,3302,6831,6022,2385,3146,4744,4905,3461]),(157252,[4862,6957,3638,3954,5307,5993,4200,6049,4170,2737,6517,7101,6741,4760,6516,5408,6225,2444,5415,4036,4411,2931,6382,7259,4565,7129,4790,1553,2459,4973,5416,2354]),(152070,[5556,5290,6262,4352,3893,3993,5933,4022,7367,4539,3517,3828,4269,7835,5143,4551,3236,7275,2544,4336,2521,1076,3688,5511,7445,3338,6083,3611,3715,6631,5604,5106])]
private def n1_2 : LNR := [(155988,[5994,5241,4871,4488,5820,5376,5087,4315,4709,5845,5121,5508,5063,4714,4888,4825,4878,5271,4101,4629,6195,3689,3458,4631,4998,4669,3361,5404,4613,5618,4091,4517]),(161453,[3818,3228,6257,5967,4170,7671,4750,4642,5664,3326,4473,5790,4145,4063,5218,7054,5041,6678,1282,4335,6545,6124,5009,6162,6556,5985,5547,5050,3242,394,6018,7249]),(162068,[6915,6029,3782,4265,4343,979,2784,3096,4188,5945,8859,3841,4602,3040,3785,5309,5486,5572,6660,5563,4693,5123,7410,4830,5388,4860,5334,6089,5361,4569,5337,8031]),(152706,[4898,3333,5914,1885,6169,4228,6882,2711,6432,6922,3993,5222,3194,4835,4295,1514,5774,3581,5290,2938,4325,5977,6765,6608,4730,6209,5380,5235,6138,2968,5103,3258]),(154299,[2913,5442,4634,4278,2355,4854,8636,6347,4226,3649,5705,5681,3531,1443,2460,5773,3918,5501,5014,5818,4702,6145,3610,3137,6235,5508,4591,5091,6501,7043,7542,2016]),(160955,[3286,8136,4380,2929,5111,6241,3826,6327,3865,5114,6179,5852,5772,5657,6895,6742,4020,3069,7194,3164,4018,4235,4102,7632,2901,6377,6068,2721,3966,5081,5783,4312]),(153172,[3658,3362,4410,8209,6371,5601,3704,5000,5405,4205,4640,4948,5144,4600,5418,2090,4022,3828,7219,2611,6194,4092,4446,3741,2444,2200,6057,6767,3899,5325,8082,5480]),(137541,[3085,4444,5072,4101,5059,3519,2674,7524,3756,4087,3959,7814,5102,3370,4998,2646,2751,7240,4702,4325,3297,4171,6589,4796,4038,2982,2202,3819,5150,3450,2269,4550]),(145042,[3336,3316,5211,4946,2405,3995,5202,5520,3171,4916,6113,4053,2401,8504,4322,5016,6258,4583,3720,6245,6853,2908,5579,3838,2149,4505,7368,5329,4340,4957,1359,2624]),(143292,[5273,2958,6084,2908,3748,3533,3426,5209,5629,5114,2373,3582,3662,6277,2549,4321,4263,6301,4475,4346,2938,2979,2258,6661,6813,3551,6705,2735,3444,7647,5585,5945]),(149145,[3711,4891,5260,7873,6196,5040,3909,3722,4293,3811,4885,4133,3977,7273,5193,2067,3966,4673,5558,3820,5206,5637,5002,2658,3558,3238,3636,5502,1454,5593,9426,3984]),(158288,[4770,8525,5659,5548,4300,4948,4690,5109,4593,3184,4622,5980,4565,4596,6967,7562,4545,2166,6907,3498,5143,4485,5680,7856,2453,6498,4656,1197,2636,6383,3938,4629])]
private def n1_3 : LNR := [(147126,[5091,5133,4706,4793,5528,4467,4056,3492,4133,4975,4707,5762,4460,4475,4279,5640,2698,4176,4110,6052,4298,3451,4211,4706,4878,4698,5098,5446,4543,4596,4291,4177]),(171862,[4630,5101,4337,7504,7652,6166,4690,7577,5556,6887,3630,4522,4237,5535,4031,4767,7657,3391,6149,7123,2318,4531,5216,4674,7758,5140,3235,5884,6927,5439,4006,5592]),(166807,[4688,5948,4760,3006,4654,846,3663,5035,7959,4678,8334,4511,6504,4406,4161,6433,3861,6524,6803,4998,5267,5431,6515,3525,3964,5102,5352,6060,5257,4316,5832,8414]),(147779,[5223,3223,5690,2383,7617,2306,5944,2181,6751,5771,2819,4330,2765,4478,4620,2141,5382,3736,4825,3757,5314,5657,6341,7150,2765,7063,4749,4853,6525,2870,5746,2804]),(145713,[5150,3194,7613,4603,2995,3350,4246,3824,6958,5206,2278,3759,6086,6325,2994,5105,6096,6923,5035,3894,2492,1796,1943,6799,5303,3077,5681,2496,3678,7008,4702,5104]),(158109,[4588,7229,5700,4119,4851,7005,4121,6143,3521,2861,7998,6506,6343,4582,5210,5013,5803,2771,6447,2737,3971,2721,6118,6928,4349,7689,5723,1531,2598,5178,4985,2770]),(154770,[2940,3595,5634,7600,7113,5312,4516,3936,3156,3987,5694,3445,4261,6102,7756,2132,3699,4611,6770,5071,5953,4738,3745,4370,3207,1747,5420,5007,4236,5795,8405,4817]),(135971,[5334,2459,3069,3009,4288,3819,3570,7062,2844,6149,3923,8871,3179,4782,5219,3180,3304,7225,5328,3007,3459,4934,6155,3660,4718,3061,1616,2212,3562,4271,3456,5246]),(148820,[3493,4151,3982,5553,2695,2778,4976,7921,4761,7601,4791,3653,2987,5937,6987,6429,6166,3889,2356,3229,6403,2407,5808,3266,2918,3864,8001,6497,5277,4926,2542,2576]),(132359,[4347,4975,4456,5240,2347,2770,2823,6321,2459,3664,2430,5952,2682,4279,6233,1989,1746,6942,5603,4527,5221,5216,4588,4467,4335,5291,1214,1972,5602,3615,2415,6638]),(148925,[4693,3988,5324,5256,5200,6044,2454,5227,4320,1254,4002,4207,5077,5488,5400,1692,3789,2251,7115,4225,7735,4457,4068,4242,4651,1416,4637,7793,5098,5064,8276,4482])]
private def n1_4 : LNR := [(148737,[5271,4331,4783,4098,5545,5151,4578,3906,4929,3726,4723,4971,5161,4096,4346,4281,4037,4781,5140,5926,5167,3057,4294,5395,3816,5898,3747,5560,4641,5358,3890,4134]),(157894,[3941,2737,5747,4286,3551,9022,3368,5009,2890,4809,4186,4968,3810,4395,5685,6157,4266,6417,2645,7919,5025,5992,5196,4532,4497,6998,6911,4566,3844,1541,5980,7004]),(144180,[5956,4623,2094,3064,5966,5976,5027,1782,3281,4391,1889,3870,5767,4248,6353,6123,4898,7457,6202,3181,3267,7188,4002,1461,3517,3775,6848,4591,4685,5746,2758,4194]),(132554,[4383,5054,2023,4122,2575,5704,4527,4513,7260,2442,6313,3120,4705,4105,4310,2954,5120,2087,3364,5158,5060,5578,1262,4645,5007,1928,3531,4331,5162,2212,4559,5440]),(161829,[6285,2914,3940,6764,5926,6013,3602,5529,7607,5539,3472,4910,4125,7292,3544,7162,5937,2238,6765,6543,2690,5662,6609,3828,6962,4357,2978,4173,6692,4859,3707,3205]),(161583,[5010,4735,3698,4139,4185,1111,3703,4185,6357,5550,7702,3754,7094,4087,4232,6172,6125,5610,5202,5590,6379,3257,8132,2405,4323,5208,4943,4177,5322,5085,6206,7905]),(151042,[6650,5889,6988,2857,6719,3073,8128,3763,5761,6254,3571,3699,4142,6655,5111,1180,3864,4524,2959,4445,3880,5139,5364,4181,5065,6124,4553,3811,5311,1492,6106,3784]),(153216,[4148,7826,6711,5999,3241,3743,7652,6005,4310,2985,3693,5728,1853,1835,2779,5198,5038,3905,4437,4353,5646,6860,3667,3198,4283,6545,3091,3751,6139,7815,5372,5410]),(147522,[5422,5097,4938,5848,2898,3759,5007,6606,4211,5824,5630,3359,1456,4738,7204,6811,5224,3962,2481,4107,5550,2581,5664,5266,2367,3047,7173,7598,4826,5010,1879,1979]),(146430,[4444,2589,7354,3933,2082,3833,4517,4276,5093,4277,2710,3901,5020,6483,3142,4426,4510,6880,3676,2334,2980,1722,2788,7825,7100,3523,7100,3677,4338,8120,4757,7020])]
private def n1_5 : LNR := [(153944,[5155,4607,3856,4517,5789,5041,4252,3821,3899,5982,5409,5399,5228,5625,4178,4875,4611,5242,4107,4908,6065,4499,3243,5199,4623,4834,3555,5461,5118,5368,4843,4635]),(163475,[3971,3858,6576,6160,3166,8929,3771,5525,4234,7718,3500,4323,6503,2828,5111,5519,4839,6808,2448,5068,5216,6047,6161,4771,5155,6265,5354,3601,4232,2375,6852,6591]),(150456,[3382,4206,5509,4702,2433,4670,6868,5277,4064,3913,5307,5215,3220,2506,3337,6199,4680,4611,4588,5471,3640,6289,3794,2232,4853,5716,3292,3853,7955,8678,7295,2701]),(130812,[3232,3591,1360,3416,3532,4200,4804,4906,7110,5392,5864,2808,5866,3385,6491,3065,4774,1797,3030,7002,2957,5006,2330,4034,3346,3758,3932,3496,2552,4951,3945,4880]),(164526,[5710,6441,2707,7672,6782,5594,4604,6472,5985,4952,2754,3902,3396,6865,3898,5731,6416,3696,5681,7450,2333,4958,7236,5476,5570,4913,2885,5608,5013,4899,5019,3908]),(160918,[5871,7401,5432,5009,2772,1303,2691,2655,5763,4782,7101,4013,3872,3969,5141,5116,4999,5170,6711,5983,6362,5401,6661,4196,3758,4933,4265,4811,6171,4563,4832,9211]),(148758,[5255,3538,5853,1371,5717,4174,6921,2516,5733,5167,2581,4893,3855,4830,4316,2027,4942,3418,5462,4617,4401,5529,5977,7019,2502,5667,5022,4988,8330,2182,5702,4253]),(135280,[5847,2629,3378,3681,5234,3389,4563,7774,2285,2894,4216,6796,3293,4569,5236,4297,2556,6329,4321,2939,4210,4355,6306,4648,5469,2544,1702,2566,4673,3346,2876,6359]),(150011,[5083,3811,5267,5178,3417,4156,6941,7029,3906,6485,5945,3041,2860,5528,3577,5276,6609,4160,4712,5030,8268,2126,5990,3349,4303,3926,6896,5378,3406,4265,1388,2705])]
private def n1_6 : LNR := [(149683,[4832,5045,4520,5560,5150,4487,4521,4092,4604,3941,4997,5411,6291,5536,3288,5276,4366,4996,4103,4076,4861,3883,3683,4430,3887,5261,4005,5932,5224,3723,5041,4661]),(150306,[5463,2794,4524,2144,6854,2903,7590,3945,6872,4647,3691,5670,5010,5756,6318,2399,5227,3195,2873,4740,5328,3787,7217,4619,4821,7248,4969,2366,5864,2218,6518,2736]),(152829,[3687,6993,4783,6063,4133,3618,7819,4997,3211,5565,4546,5519,2520,4083,3279,5469,4093,4838,2780,5964,4397,6497,5139,2108,4418,6076,2741,3971,4047,8540,7739,3196]),(127548,[5460,6392,1854,4763,2086,5364,3939,4568,6544,3352,4451,2723,3515,2565,4556,1684,4717,2142,2674,4419,5545,5089,2189,5224,3793,3656,2390,3006,4666,3946,3383,6893]),(166463,[5029,4520,4466,6454,5578,7872,5688,4819,5299,4968,4136,4869,2952,6352,4687,5676,6425,1967,6772,4911,2149,4555,6763,5674,7325,4411,2891,7147,8240,4844,2997,6027]),(156857,[4294,3561,3975,4509,3231,2277,3443,1910,6746,4770,8744,2958,5025,3094,5119,6552,5397,6638,7615,5691,5343,3264,7249,4481,5166,4485,3856,4500,5785,5232,5296,6651]),(148883,[3659,2599,5446,7217,6959,5119,3397,4534,2721,3696,4805,4581,4864,4981,5810,771,3934,3153,6543,4070,7491,4855,4469,3696,4385,1193,7060,6202,2260,5684,8006,4723]),(150581,[5090,3818,4732,3552,4143,2446,3618,9137,3083,5071,4125,7376,6229,5043,5942,3892,4090,7077,6435,5368,4051,6643,4650,5556,5513,4023,1176,4447,3437,3501,3290,4027])]
private def n1_7 : LNR := [(152242,[6420,4272,5018,4520,4944,5515,4797,4177,4234,4808,5599,4310,5522,4127,4838,4612,4136,4848,4374,4602,5178,3782,4481,5702,4553,5430,3130,6189,4645,5302,4155,4022]),(159848,[4015,2782,5770,5414,2888,7589,5174,4993,3470,4511,3204,4427,3797,3580,6152,6463,4599,6206,3072,6460,5509,7111,5377,6143,5811,6790,5474,4950,2742,1961,6122,7292]),(140341,[6225,4907,1848,3219,5252,5215,4011,2662,3356,2799,1365,2764,6587,3908,4386,5579,4700,5724,7165,2790,4564,6765,5182,1887,5338,4584,6606,4945,4148,5112,3114,3634]),(145661,[5542,6021,3189,3132,6341,4596,3960,3857,2332,3151,2210,2907,7347,3295,5778,5738,7185,6125,4581,2941,3431,6664,5035,2248,4732,3821,6365,5346,5433,5364,2542,4452]),(163481,[3912,4462,6916,6162,2726,8752,5410,4841,3492,5574,4014,4644,6472,3253,5050,5667,6376,6426,3890,7518,5260,5158,5143,4578,4778,5708,5718,4218,3021,1407,5895,7040]),(132156,[2730,4720,1375,4347,3253,5811,5915,4197,7168,5014,5863,3745,6524,4180,3343,3122,3857,1227,1821,5544,3961,6673,3087,5516,3365,2397,3724,3522,3071,4634,2506,5944]),(168857,[4530,5214,2687,8430,7818,6183,3066,6197,6799,6137,4232,5079,3101,5974,4390,4016,5964,3391,6652,6817,2020,4152,5374,4866,7822,6393,4797,6426,7166,5436,2356,5372])]
private def n1_8 : LNR := [(154022,[6315,4674,4704,4015,5008,4752,4864,5554,4122,4903,4970,4201,5468,5071,4457,5468,4462,4676,4812,4587,5691,4389,2868,5388,4532,5199,3399,6246,4866,4875,4910,4576]),(159292,[4593,2117,5624,6631,3375,6887,2701,5418,3966,5451,2724,5520,5563,2438,6140,6275,6031,6298,2445,6043,5392,6166,4824,5407,5570,6969,6269,4911,3400,2009,6586,5549]),(148892,[5304,6546,2276,3822,6117,6064,5168,3039,2693,3155,2638,2245,8378,4558,5470,5511,5712,6872,4317,3628,4311,5239,6461,2795,4234,3353,5790,4230,5556,5342,3414,4654]),(141618,[5849,6428,1634,4107,5343,5938,4866,2182,2600,2276,1927,2608,6812,4711,5101,4955,4228,6331,4220,3360,4468,5091,6049,2218,5038,5117,5905,4814,4927,5350,2749,4416]),(156000,[3182,6709,4376,5948,4461,4639,9065,4699,4636,4865,5097,7608,3069,816,3090,5465,3658,5662,4821,4794,4573,6145,3088,2646,6609,5201,4516,5184,5086,7470,5971,2851]),(125523,[4020,3999,3270,4642,4075,5552,4526,3388,7379,2759,6410,2734,3793,1719,4895,2668,5716,3085,2406,6438,3141,5468,1889,5574,2301,2501,2636,4072,3882,3564,1749,5272])]
private def n1_9 : LNR := [(148879,[5108,4996,5248,4113,6343,4957,4108,3840,4021,5644,4716,4626,4882,4817,4107,5544,4524,4829,3948,4735,5731,3683,3481,4730,4433,5180,3149,5482,4146,4974,4283,4501]),(164119,[4685,3605,5411,6046,2899,8341,5141,4554,5270,5191,3040,5290,4171,3062,5930,6240,3747,7843,2789,7119,5928,5894,5082,5960,4417,6792,6306,5211,3277,2565,5828,6485]),(145149,[5164,4762,2501,4209,5483,5257,6118,2185,2327,2418,2277,1735,6928,4743,5337,5452,3798,5921,5752,2967,4929,6573,6128,3924,6090,4538,6244,4626,4431,5915,1547,4870]),(156012,[5742,4022,6280,3020,6751,2334,8513,2965,7076,5015,3619,5441,4565,5304,5794,2285,5485,3869,5173,3972,5323,6245,4622,5793,5453,6164,4704,4690,5987,985,5194,3627]),(144576,[3260,4680,6223,4535,3249,4163,7486,5085,2871,2710,5711,5845,3040,2243,3621,6485,3444,3018,3898,5595,2920,5523,3564,952,5402,5953,3788,5376,6823,6962,6296,3855])]
private def n1_10 : LNR := [(147182,[5429,4107,4459,4007,5231,4874,4089,4858,4104,4500,5089,3414,4712,4800,4483,5317,3286,4654,5097,4032,5780,3993,3588,4902,4753,5918,3360,5964,4522,4732,4690,4438]),(160769,[4783,2613,6820,4930,3264,7144,3571,5488,4981,5842,2766,4948,4818,2564,5782,5828,5673,5851,5340,6570,5629,7435,4657,4243,5878,6404,6728,5710,1740,1459,5931,5379]),(165831,[5676,6108,5158,4188,4079,961,3642,4518,6883,5216,6381,5920,7491,3391,3229,5771,4300,4740,6836,6314,5419,4332,7197,3939,2987,4942,5690,7013,5438,4593,5193,8286]),(150053,[5808,4048,6796,4285,8007,1526,7228,2843,4034,5287,4017,4038,4796,5394,4628,2986,3509,3472,3816,5130,4194,5833,4427,6312,4834,6376,6808,2690,7207,1300,5802,2622])]
private def n1_11 : LNR := [(157028,[5801,4326,5410,4232,5789,5024,5080,5105,4793,5233,5482,4619,6019,5341,5010,5640,4812,5213,4640,4010,4806,4818,3117,4513,3850,5186,3468,5996,4739,5272,4822,4862]),(164920,[4464,4720,3844,8485,7052,6386,3347,6451,6361,5334,4235,5015,4132,6687,3972,5969,5792,2902,5395,6755,1189,4540,5568,4247,6861,4669,4116,5231,8936,4208,2948,5109]),(163000,[7692,6433,4754,4821,3595,768,2135,1909,4305,6062,8819,5077,5185,3495,3876,4684,5816,5670,5657,5757,5195,4817,7041,4822,5346,4649,5831,5648,5287,4769,5644,7441])]
private def n1_12 : LNR := [(151142,[3923,4909,4563,3303,5735,4703,3870,4290,4662,5851,5783,3699,4337,5162,4415,4767,4852,5267,4741,5021,6127,3971,4370,4548,6137,5057,3716,4885,4551,5248,4177,4502]),(160024,[4171,3897,7530,4327,3592,8319,2774,5668,6273,5423,3037,4176,4889,2847,4642,6117,4955,7548,1903,5195,5916,6824,5289,4392,4327,6867,5699,5105,3659,2031,7244,5388])]
private def n1_13 : LNR := [(146086,[3776,4903,3987,4772,5125,4769,4243,3782,4596,5583,4911,5048,5204,6169,3428,5878,4156,4083,3983,3282,5349,5037,4217,4186,4829,4363,3518,4642,4630,4081,4515,5041])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 4096 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 16777216 4713 710795808 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 16777216 4713 710795808 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 16777216 4713 710795808 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,3,4,6,7,8,10,11,12,13,15,16,20]
private def cSh2 : LNN := [[11,0,1,0,3,4,5,7,8,9,10,7,11,2],[0,11,1,1,2,3,4,11,7,8,9,8,7,3],[1,1,11,0,5,6,2,9,10,11,7,10,9,5],[0,1,0,11,4,5,6,8,9,10,11,11,10,6],[3,2,5,4,11,0,1,6,2,3,4,11,7,8],[4,3,6,5,0,11,0,5,6,2,3,10,11,9],[5,4,2,6,1,0,11,4,5,6,2,9,10,10],[7,11,9,8,6,5,4,11,0,1,1,2,3,7],[8,7,10,9,2,6,5,0,11,0,1,6,2,11],[9,8,11,10,3,2,6,1,0,11,0,5,6,10],[10,9,7,11,4,3,2,1,1,0,11,4,5,9],[7,8,10,11,11,10,9,2,6,5,4,11,0,2],[11,7,9,10,7,11,10,3,2,6,5,0,11,6],[2,3,5,6,8,9,10,7,11,10,9,2,6,11]]
private def cU2 : LU1 := [[(2,4,6,20000),(2,8,10,20000),(2,8,10,20000),(2,4,6,20000),(4,5,10,20000),(4,5,10,20000),(4,5,10,20000),(5,6,7,20000),(5,10,11,20000),(5,10,11,20000),(5,6,7,20000),(4,5,10,20000),(2,4,6,20000),(2,4,6,20000),(5,6,7,20000),(5,6,7,20000),(1,8,11,20000),(2,10,11,20000),(2,10,11,20000),(1,8,11,20000),(1,8,11,20000),(1,8,11,20000),(2,8,10,20000),(2,8,10,20000),(5,10,11,20000),(2,10,11,20000),(2,10,11,20000),(5,10,11,20000)],[(3,7,9,20000),(3,7,9,20000),(4,9,13,20000),(5,10,13,20000),(5,7,12,20000),(5,7,12,20000),(5,10,13,20000),(4,9,13,20000),(6,10,11,20000),(6,10,11,20000),(3,7,9,20000),(3,7,9,20000),(4,9,13,20000),(1,9,11,20000),(3,7,11,20000),(3,7,11,20000),(1,9,11,20000),(4,9,13,20000),(5,10,13,20000),(6,10,11,20000),(6,10,11,20000),(5,10,13,20000),(5,7,12,20000),(3,7,11,20000),(3,7,11,20000),(5,7,12,20000)],[(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000)],[(4,6,7,20000),(4,10,11,20000),(4,10,11,20000),(4,6,7,20000),(4,6,7,20000),(4,7,13,20000),(4,7,13,20000),(4,6,7,20000),(4,7,13,20000),(4,7,13,20000),(4,10,11,20000),(4,10,11,20000)],[(6,7,9,20000),(6,7,9,20000),(7,9,12,20000),(7,9,12,20000),(6,7,9,20000),(6,7,9,20000),(7,9,12,20000),(7,12,13,20000),(7,12,13,20000),(7,9,12,20000),(7,12,13,20000),(7,12,13,20000)],[(7,10,12,20000),(7,10,12,20000),(7,10,12,20000),(7,10,12,20000)],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(77394,[3137,2557,2673,3443,2377,2779,3421,3365,3297,3154,2360,2808,2344,2630,2885,2795,3605,2914,2638,3094,3633,3044,2902,2909,3132,3498]),(75047,[3249,2381,3917,3869,4029,3587,2742,3833,3737,3390,2883,3552,2026,3179,1473,1629,1860,3871,2033,1847,1912,2449,4258,3027,1619,2695]),(67999,[3583,2972,1781,1465,3564,3273,3238,3332,1897,1878,1518,1816,2706,3293,2811,2919,2625,3349,1607,3412,1957,3264,2780,751,3494,2714]),(77606,[3675,2954,3777,3717,3768,3165,3386,2992,4374,3158,4124,2981,2086,3645,1737,1489,2159,3558,1539,2991,1774,2134,4276,3255,2186,2706]),(65968,[2554,2142,3012,2777,3525,1478,1624,1620,1752,2389,3176,3405,2334,1611,776,4352,4037,2567,1618,2852,3601,2409,2561,3408,2149,2239]),(74294,[3682,3750,3286,3704,2185,1882,2180,2069,3311,5072,2583,2937,2298,3813,3539,3496,2757,3176,3678,3340,2624,2626,1520,1216,2224,1346]),(77378,[4112,1147,1703,2718,2545,2713,2331,1893,2840,3166,3785,3451,3328,2888,5117,4030,1661,3275,2958,2552,2751,2779,3941,2863,2638,4193]),(70894,[2071,3719,1589,1436,3827,1594,2583,3248,2915,3147,2923,2760,2107,3338,3449,1345,2128,3119,2837,2388,3236,2460,1042,4509,3557,3567]),(69639,[3205,2942,2628,2175,2204,3680,1712,2659,3815,3132,3394,1495,3858,1742,2260,1775,3847,1452,4130,1373,2504,2126,2943,2066,3246,3276]),(78938,[2728,4973,3135,4788,3668,2913,2724,2737,2245,1948,3501,2957,3958,1932,4405,2014,3366,2013,2587,3122,2759,3704,2586,2522,2003,3650]),(82302,[3014,4425,3068,2645,2517,3490,2938,4039,1770,3667,3020,2604,2886,3033,3350,4121,3411,2758,2809,1976,2694,3048,4715,4452,4186,1666]),(71063,[1733,3385,2645,1230,3291,2863,2382,2567,2895,3155,3023,2788,1469,3920,3940,2037,2629,3292,2308,2466,3326,1785,546,4515,2937,3936]),(74420,[1220,2181,2354,2756,1515,3097,3789,3356,2148,2062,3923,3361,4041,3820,2640,2088,4177,4129,3760,3160,2942,2567,2946,2759,1485,2144]),(73815,[2010,1451,4373,2940,2074,2603,2411,3640,3709,2054,3235,2317,3727,3065,3012,2924,1464,2355,2534,2801,3261,4551,2092,2989,4239,1984])]
private def n2_1 : LNR := [(76744,[3050,2937,2387,3685,2891,3003,2813,3126,3282,2288,2177,2729,2837,2987,2378,3016,2942,3031,3241,2953,3328,2636,2865,2922,3765,3475]),(67234,[3763,2714,1523,1186,3241,2367,3290,3740,2603,1831,1914,2094,2441,3010,3046,2532,3421,2673,1787,3432,1066,3890,2531,1572,3209,2358]),(70106,[3063,2548,2271,1366,3463,3560,2606,3818,2483,2121,2479,2266,2524,3367,3177,2892,3214,3355,2018,3436,1679,3594,2690,47,3302,2767]),(76364,[3133,2192,4516,2513,2585,2872,3439,2453,3066,1873,3744,4026,2941,3678,2666,2482,1363,2201,2672,3052,4355,3903,2162,2643,4172,1662]),(68992,[2258,2680,2098,2840,3845,2056,2439,2236,2498,3269,3314,3774,2819,554,1341,3968,3305,3425,1467,2443,3575,2740,2109,2977,2843,2119]),(72063,[3616,3106,2643,4321,2170,2497,2469,3194,2838,4828,2117,2100,2270,3404,3293,3920,2279,2569,3712,3073,2836,2391,1441,1942,1754,1280]),(78542,[1874,1899,1906,3439,1421,3842,3635,3260,2517,2637,3590,3383,4828,3533,2625,1923,4509,4121,3102,4528,2776,2804,2502,3913,1715,2260]),(72060,[1936,3668,2490,1351,3241,3040,2365,2203,3322,3041,2617,2627,1552,3540,4096,1871,3030,3546,2333,2422,3309,2026,1075,4749,2920,3690]),(72749,[3738,2686,3848,1845,2296,3444,2575,2012,4230,3281,3363,1727,3908,2130,2617,1503,4627,1437,3794,1276,3380,1946,2914,2097,2762,3313]),(77368,[3111,4638,3969,4941,3812,2534,3039,2467,1654,1192,3581,2772,3488,1689,4503,1978,2838,2283,2627,2992,2797,3564,2685,2594,2106,3514]),(70686,[3836,2566,3223,1836,2033,3382,2796,2208,3636,3841,3059,2085,4168,1748,2270,1133,3999,1545,3393,1068,3174,2471,2879,1760,3147,3430]),(70671,[1813,2480,2160,1790,3799,3651,2513,2605,2022,3406,3462,2367,1176,3578,3643,1723,2291,3230,3115,2309,3349,1899,1387,3888,3022,3993]),(68814,[2208,2240,2384,3217,3408,2293,2356,1056,2172,2880,3876,2318,2043,1814,1016,4868,3989,3015,1700,2495,3199,3398,2702,3077,2643,2447])]
private def n2_2 : LNR := [(77979,[2933,2652,2844,3282,2864,2785,3011,3250,3330,2459,2582,3173,2119,3277,2782,3091,3765,2839,3318,2871,3534,2728,3065,2590,3291,3544]),(76480,[2851,3161,3308,3903,3736,3181,3755,3401,4488,3601,3193,3016,2505,3582,1593,1901,1666,3493,1367,2246,1896,1971,3948,3082,2493,3143]),(76283,[4426,1431,1559,2820,2495,2787,2419,3214,3645,2299,3060,3278,3920,2119,4878,4035,1569,3064,2800,2407,3299,1795,3759,3621,2220,3364]),(76115,[1863,3168,3678,1795,3552,2695,3659,1716,3476,3264,1403,2447,2864,2071,2778,3764,2719,2317,4194,4295,2176,3137,4139,3538,2065,3342]),(71648,[2283,1982,4569,2665,1704,2763,2502,2230,3312,1474,2821,3054,2838,3726,2892,2545,1544,1905,2150,3080,3870,4434,2823,3112,3662,1708]),(75880,[2596,4574,3455,4666,3884,2555,3058,2691,1578,1231,3278,3794,3526,1703,4370,2181,3056,2107,3171,2566,2345,3010,2374,2310,2730,3071]),(83554,[3086,4046,3312,2624,2393,3446,3043,3928,1305,4055,3614,2784,2880,3300,3496,3827,3559,2528,2920,2552,2677,3002,4554,4120,4418,2085]),(76566,[1675,1554,2304,3951,2173,3918,3315,2471,1734,3017,2311,2753,4334,3826,2581,2231,3762,4968,3599,3081,2632,3284,3261,3285,2096,2450]),(68145,[1428,3590,2042,1512,2539,3163,1138,2988,2961,3301,2646,2736,1556,2917,3454,1387,2248,3492,2617,2517,3037,2178,1355,4196,3137,4010]),(78154,[2660,4066,3024,2331,2114,3140,3069,4147,1689,3657,3643,2654,2652,3093,3393,3706,3578,1897,2453,2673,2994,1652,4631,4059,3722,1457]),(79085,[2576,4366,3469,5177,3838,2832,3231,2678,2385,2146,3128,2785,3503,1910,4714,2345,3304,2046,2245,3372,2844,3519,2403,2671,2238,3360]),(77068,[3888,1956,2053,2440,1876,2902,2407,2109,3500,2608,4251,3587,3475,2558,4785,4047,1709,3559,2560,2878,2809,2184,3611,2401,2829,4086])]
private def n2_3 : LNR := [(76126,[2865,2850,2751,3521,2449,2708,2401,3370,3496,2287,2489,2722,2276,2809,2603,3147,3726,2847,3207,2937,2956,2866,3138,3080,3272,3353]),(70604,[3745,4343,2954,3156,1238,1540,2646,3097,2747,4040,2165,2486,2309,3525,2634,3457,1967,3486,3903,2671,3161,2833,1721,1408,1375,1997]),(77865,[4530,1818,1510,2742,2857,2866,2330,2213,3707,2260,3682,2843,3757,2826,4823,4208,1804,3023,2813,2776,3303,2392,3845,3196,2309,3432]),(78443,[2313,2630,4148,1875,3616,3116,4019,1994,2885,3285,2175,2268,2169,2196,2582,3828,2288,2691,4369,4704,2607,3573,3849,3378,2035,3850]),(73983,[4488,2543,3724,1963,3046,3127,3253,1781,3437,3162,2749,1896,4378,2635,2309,1542,4162,1850,3924,1019,3177,2213,2445,2550,3355,3255]),(77714,[2068,4519,2463,4728,4029,2306,3778,2411,2114,2297,2968,2834,3399,1930,4566,2085,2881,2340,3246,2310,3058,3844,2989,2156,2881,3514]),(82423,[3352,4045,2533,2886,3047,3500,2527,3939,800,4466,3318,2504,3581,3555,2785,3606,3416,1776,2826,2968,2995,2722,4659,4141,4131,2345]),(77425,[1950,2034,2307,3350,1848,3751,3467,2485,2056,2672,2641,3196,4773,3216,2386,2321,3793,5420,3723,3283,1974,3498,2386,3884,2731,2280]),(74358,[1773,1770,2451,3306,1305,3520,4024,3264,2585,2313,3458,3247,4039,3381,3227,2246,3973,3932,3473,3526,1881,2774,2003,3717,1424,1746]),(84506,[2901,4259,3377,2348,2687,3135,3004,4672,1486,4026,4311,2227,3421,3460,3353,4171,3577,2654,2560,2799,3256,2869,4117,3617,4008,2211]),(78748,[1949,3225,4100,1722,3105,3057,4098,2213,3506,3599,1814,2930,3215,1796,2529,3798,2419,2321,3916,5032,2463,2632,3218,3401,2636,4054])]
private def n2_4 : LNR := [(73996,[2854,2935,1956,3682,2738,2994,3083,2498,2991,2208,2659,2737,2654,3279,2342,2771,2859,2475,3474,3135,2750,2597,2763,2960,3389,3213]),(76443,[3580,2528,3611,3341,3963,1551,2904,3418,3656,3383,3757,2862,2128,4125,1769,1371,2221,3520,2037,2645,1540,2759,4534,3476,2544,3220]),(67960,[3197,2341,2337,1615,3398,3167,3550,4199,2058,2218,1409,2041,3054,2791,2963,2856,3221,2976,981,3676,1964,2270,2625,568,3769,2716]),(82033,[1595,3200,4055,1849,3806,3654,3705,2507,3341,3929,2119,1978,3171,1717,2393,4026,2119,2652,4754,5216,2908,3480,4020,3258,2318,4263]),(75381,[2508,1839,3767,2862,2295,3810,2433,2739,4048,2142,2901,3735,2787,3228,3031,1942,1217,2203,2330,3375,4421,4684,2975,2956,3955,1198]),(67086,[1883,2424,1933,2997,2825,2562,2435,1787,2584,3200,3857,3378,1452,252,1286,4271,3478,3477,1841,1875,2875,3837,2654,2447,3255,2221]),(72872,[3620,3018,3382,4143,2365,2168,2493,2663,3379,4630,2558,2579,1530,3533,3923,3820,3177,2580,3791,3701,1901,2325,1288,2003,1586,716]),(82865,[2828,2472,2478,3165,2870,3032,3189,2556,2378,2853,3412,3494,5772,3675,2856,1952,4335,5195,3451,3963,2640,3517,2464,3963,2253,2102]),(70088,[1529,4037,2327,1312,2754,3500,1819,2569,2537,3327,2586,3038,1512,3375,3772,1890,2226,3790,2476,2125,3134,2207,1171,3975,2937,4163]),(72249,[4247,2518,3518,1814,2979,3880,2891,2071,3630,3692,2561,1955,4140,1897,2098,1662,4431,1697,3718,681,2908,2229,2468,2238,3063,3263])]
private def n2_5 : LNR := [(78488,[3123,3007,2498,3284,2933,2935,2887,3116,3367,2271,2837,3588,2456,3063,2428,2972,3456,2916,3810,3100,3189,2892,2968,2707,3563,3122]),(75394,[3043,2920,3042,3700,4451,2103,3171,3659,3973,3495,3468,3476,2448,3961,1734,1853,1792,2876,2061,1960,1212,2716,4049,3246,2231,2754]),(74825,[4092,910,1816,2942,2144,3213,3362,2146,2366,2808,4345,3159,2433,2507,4661,4019,1069,2916,3184,2570,2948,2089,3503,2437,2943,4243]),(76423,[2327,2703,3973,1402,3370,3139,3877,2443,2799,3477,1738,3237,2763,1614,2463,3681,2164,2161,4430,4290,2201,3485,3234,3712,2013,3727]),(70161,[2122,2111,3795,2986,1622,3001,2246,2210,3285,1958,2538,3116,3571,3605,2422,2333,846,1315,2177,3368,3842,3981,2431,3196,4322,1762]),(68036,[2262,2759,2663,2906,3052,1802,2515,1396,2262,2721,3832,2969,2106,1725,652,4617,3906,3079,1316,2123,3878,2855,2421,3226,2165,2828]),(83926,[2895,4576,3150,2489,2653,3857,2944,3969,1713,4033,3962,2322,3263,3239,3231,4466,3504,2692,2850,2562,2548,2836,4127,3620,4414,2011]),(73953,[1813,1781,1719,3095,1590,3226,3313,2951,2223,2887,2995,3156,4447,3120,2688,1406,3829,4575,3322,3643,2718,2865,3325,3482,1646,2138]),(76978,[2201,4657,3787,5071,3565,2258,3251,2627,1692,1673,2978,2383,3214,2032,4453,2320,2956,2999,2839,2199,3112,3215,2964,2158,2566,3808])]
private def n2_6 : LNR := [(78150,[3294,2989,2600,3071,2905,2393,2444,3401,3173,2494,2209,3415,2855,3370,2606,3141,3648,2757,3317,3043,3264,3237,2910,3080,3049,3485]),(70920,[3855,4015,3043,3867,1398,1824,2166,2456,3276,4530,2618,2807,1855,2978,2448,2860,2101,3481,3866,3466,2267,2389,1831,1164,2728,1631]),(76784,[4468,1971,2022,2825,2070,2779,2922,2135,3077,2417,3743,3854,3645,2399,4082,4004,1314,3534,2861,2671,2712,1944,3282,2744,3186,4123]),(78988,[1964,2778,4337,1958,4120,2695,3797,2632,3516,3550,1816,2849,3072,1581,2713,3620,2141,2856,4306,4685,2496,2390,3163,3383,3096,3474]),(73968,[1979,1880,3665,2820,2350,3008,2525,2732,3875,2312,3048,2629,3878,3774,2653,2526,1421,1620,2181,3346,4631,4144,2503,2828,3854,1786]),(75522,[2429,4894,3244,4792,3510,2906,2724,2500,1742,1494,3314,2765,3115,2137,4205,2014,2676,2104,2900,3011,3014,3185,3018,2298,1918,3613]),(82292,[3429,4266,2595,2767,2187,3502,3324,3684,1774,4092,3636,2572,2983,3015,3111,3413,3343,2032,2589,3238,3057,2631,4335,4350,4479,1888]),(82167,[3208,4449,2985,2011,2614,3175,3010,3688,2009,3668,3292,2651,3120,3084,3620,3576,3431,2943,2734,2516,3564,2563,4843,4250,3933,1230])]
private def n2_7 : LNR := [(75682,[2817,2205,3196,2942,3038,2704,2436,3897,3219,3041,2539,3246,2391,2560,3260,3128,3597,2670,2950,2737,3405,2840,2763,2719,2475,2907]),(74222,[2926,2837,3403,4001,3768,3660,3632,3677,3911,3661,3074,3496,2734,3630,1325,2360,1699,2417,1407,1715,1172,2510,3314,3069,1675,3149]),(68191,[3265,2560,2206,1340,3941,3814,3709,3037,1970,1671,1753,2085,2299,3711,3173,3285,3231,2827,1495,3364,1889,2850,2379,718,3305,2314]),(69193,[3491,3028,1663,1377,3624,3607,3011,2296,2487,2004,1211,2844,2570,3998,3135,2294,3653,3057,1403,3368,2808,2648,3688,984,2771,2173]),(73809,[1877,1756,4572,2732,2416,3334,1337,2401,3185,2112,3420,2825,3202,3725,2674,2724,1478,2533,2563,3282,3542,4301,2726,2479,4447,2166]),(70083,[2477,2524,2124,3235,3410,2151,2598,913,2711,3160,3549,3161,2357,1088,1023,4549,3659,3434,1594,2347,3323,3573,2518,3379,3010,2216]),(71812,[2635,4233,2526,1193,2866,2921,2405,3441,2392,2522,2897,3020,2029,3534,2834,2152,1841,3935,2829,2037,3581,2379,1086,4251,2216,4057])]
private def n2_8 : LNR := [(78062,[3403,2920,2795,3309,2644,2756,2770,3453,3159,2411,2522,3441,2513,3328,2588,3202,3757,2502,3121,3066,3325,3105,2666,2982,2805,3519]),(77757,[3122,3403,3510,3040,3953,2941,3264,3356,4087,3161,4048,3603,2789,4241,1757,2724,1995,3170,1803,1862,1184,3405,3728,2849,1597,3165]),(66550,[3318,2496,2530,1690,3533,2755,2876,3007,1551,1460,1373,2102,2521,3707,3105,2657,3219,3086,1813,3163,1703,2595,3392,863,3537,2498]),(75761,[2364,2248,4358,2051,3667,2764,3866,2524,2999,3201,1705,2368,2405,1266,2357,3174,2287,2706,4310,4439,2207,2903,3696,3943,2498,3455]),(73357,[1995,2418,3761,2479,2172,3018,2852,2344,3934,1792,2806,2882,3451,3918,2831,2893,1199,2000,2514,2651,4204,4547,2419,2934,3704,1639]),(75003,[1800,2206,2459,3226,1880,2975,3370,2848,1953,2157,3389,3712,4396,3677,2335,1699,3672,4544,4239,3452,2315,2187,2813,3268,2380,2051])]
private def n2_9 : LNR := [(77435,[3126,2688,2883,2755,2418,2038,3119,3242,2975,2917,2514,3675,2769,3315,2922,3149,3687,2721,2830,3019,3121,3357,2671,2929,2964,3631]),(79384,[2918,2949,3480,3445,4007,2496,3252,3418,4324,3627,4546,3185,2475,4268,1850,1953,2224,3614,2029,2479,1742,2739,3949,2423,2474,3518]),(77560,[3981,2027,1596,3481,2259,2860,3090,2647,4021,1770,3332,1998,3793,2874,3886,4768,1534,3521,2945,2680,2693,1613,3257,3279,3533,4122]),(76902,[1757,3058,3777,1222,3786,2462,3468,2454,3279,3422,2004,3021,3001,1753,2815,3429,1937,2941,4735,4318,2939,2832,4076,2792,2224,3400]),(84817,[3821,4269,3562,2661,2645,3521,3789,3833,1419,3817,3790,3273,2504,2984,3010,3187,3144,2991,3103,2643,3757,2476,4274,3869,4734,1741])]
private def n2_10 : LNR := [(77604,[3450,2499,2745,2965,2572,2578,2903,3850,2784,3196,2508,3428,2837,2866,2823,2897,3401,2585,2778,3130,3152,3558,2727,2927,2734,3711]),(71993,[4080,3890,2713,3805,1770,2391,2716,2832,3040,4428,2066,1671,1848,3277,2632,3198,1700,3744,3809,2944,3639,2890,2141,1766,1567,1436]),(75017,[4001,1492,2219,3273,2133,3248,2950,2430,3195,2158,3317,3981,3067,2389,4509,4171,1383,3128,2626,2581,2812,998,3651,2831,2893,3581]),(74828,[2059,4247,2487,4627,4441,1767,3311,2735,1961,2316,3072,2813,4061,1545,4203,1884,2647,2046,2699,2793,3063,3339,2572,2401,2632,3107])]
private def n2_11 : LNR := [(78082,[3090,2894,3053,2927,3018,3087,2394,3470,3345,2516,2318,3929,2584,3006,2991,3346,3571,2929,3488,2632,3181,2891,2885,2694,2810,3033]),(78161,[3296,2963,3210,3969,3888,2938,3461,3114,3999,3533,4286,3976,2058,3962,1570,1789,2335,2542,2260,2268,837,3151,3688,3093,2734,3241]),(72805,[1377,1687,4013,2932,1878,2777,2297,2896,2749,2788,2279,2862,3587,3978,2934,2910,1192,2098,2495,2243,4283,4727,2925,2610,3744,2544])]
private def n2_12 : LNR := [(79112,[3182,2688,2547,3216,2969,2604,3104,3392,3202,2711,2176,3179,2750,3339,2768,3326,3533,2966,3394,2908,3160,3289,2597,3155,3361,3596]),(75112,[2170,2891,4047,1808,3421,3249,2992,2796,2697,3078,1913,3437,2511,1555,2341,3337,2137,1865,4635,4834,2450,2719,3708,3270,1895,3356])]
private def n2_13 : LNR := [(79500,[3089,2495,2730,3224,3135,2611,2551,3475,3449,2942,2626,3147,2571,3134,3084,2801,3914,2976,2995,3330,3650,3138,2969,3087,2961,3416])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2886 216553896 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2886 216553896 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2886 216553896 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,4,5,6,7,10,11,13,14,15,16,20]
private def cSh3 : LNN := [[11,0,1,0,2,3,4,7,8,10,11,7,11,2],[0,11,0,1,6,2,3,11,7,9,10,8,7,3],[1,0,11,1,5,6,2,10,11,8,9,9,8,4],[0,1,1,11,3,4,5,8,9,11,7,11,10,6],[2,6,5,3,11,0,1,2,3,5,6,7,8,7],[3,2,6,4,0,11,0,6,2,4,5,11,7,8],[4,3,2,5,1,0,11,5,6,3,4,10,11,9],[7,11,10,8,2,6,5,11,0,1,0,2,3,7],[8,7,11,9,3,2,6,0,11,1,1,6,2,11],[10,9,8,11,5,4,3,1,1,11,0,4,5,9],[11,10,9,7,6,5,4,0,1,0,11,3,4,8],[7,8,9,11,7,11,10,2,6,4,3,11,0,2],[11,7,8,10,8,7,11,3,2,5,4,0,11,6],[2,3,4,6,7,8,9,7,11,9,8,2,6,11]]
private def cU3 : LU1 := [[(2,4,6,20000),(2,7,9,20000),(2,7,9,20000),(2,4,6,20000),(2,4,6,20000),(2,4,6,20000),(2,6,13,20000),(2,6,13,20000),(2,6,13,20000),(6,9,11,20000),(6,9,11,20000),(2,6,13,20000),(2,7,9,20000),(2,7,9,20000),(6,9,11,20000),(6,9,11,20000)],[(2,9,10,20000),(2,9,10,20000),(3,8,10,20000),(3,8,10,20000),(6,9,13,20000),(6,10,11,20000),(6,10,11,20000),(6,9,13,20000),(3,8,10,20000),(3,8,10,20000),(3,10,12,20000),(3,10,12,20000),(2,9,10,20000),(2,9,10,20000),(6,9,13,20000),(6,9,13,20000),(6,10,11,20000),(3,10,12,20000),(3,10,12,20000),(6,10,11,20000)],[(4,6,7,20000),(6,11,13,20000),(6,7,11,20000),(6,7,11,20000),(6,11,13,20000),(4,6,7,20000),(3,5,13,20000),(3,5,13,20000),(4,6,7,20000),(4,5,10,20000),(4,9,12,20000),(4,9,12,20000),(4,6,7,20000),(4,5,10,20000),(3,5,13,20000),(4,5,10,20000),(4,5,10,20000),(3,5,13,20000),(4,9,12,20000),(3,7,12,20000),(3,7,12,20000),(4,9,12,20000),(6,11,13,20000),(6,11,13,20000),(6,7,11,20000),(3,7,12,20000),(3,7,12,20000),(6,7,11,20000)],[(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,9,12,20000),(6,8,13,20000),(6,8,13,20000),(5,10,12,20000),(5,10,12,20000),(6,8,13,20000),(6,8,13,20000),(6,9,12,20000),(6,9,12,20000)],[(6,8,10,20000),(6,8,10,20000),(6,8,10,20000),(6,8,10,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(266898,[10866,12150,11730,11477,9007,10877,14416,8604,8263,10879,9309,11241,9935,9012,7361,10309,9659,10900,11118,12490,10187,8785,9300,8413,9289,11321]),(253422,[11552,4931,10129,6658,6266,10688,7020,5812,11966,9527,14210,8927,8740,11417,7027,16005,17597,10590,11289,12422,10023,5530,9610,13348,7032,5106]),(295467,[15390,14740,6909,13671,13843,10061,6613,8372,13585,13178,7925,15823,12976,12465,7335,11406,4555,8223,7564,18050,12501,15200,10852,15807,12720,5703]),(263444,[12658,5557,9409,6365,6526,9101,9539,7229,10738,10980,14645,11637,8121,16236,9250,15881,16920,8686,8879,13903,9195,6752,10733,11519,7367,5618]),(260119,[7649,11930,14342,4489,13105,9720,11873,10983,6361,9935,11661,5214,7841,10365,13059,4876,7313,8655,8798,14098,11325,10021,9217,13795,17504,5990]),(271104,[3433,6141,6038,11769,6844,11409,7130,12033,8429,9720,14407,14105,11588,7081,11241,9853,10795,16532,9290,15231,10601,14740,13119,5451,12489,11635]),(286602,[20297,7364,10251,13501,11129,12152,13140,12126,12444,13407,12901,8847,10137,5052,13228,10076,14053,10842,2953,6707,12101,8086,12186,6209,16653,10760]),(271329,[5142,8354,16527,13712,9031,11272,11821,4516,12094,10819,11053,10732,16015,11517,13011,11483,7922,5383,9199,3437,14613,9297,13630,10185,10636,9928]),(281779,[6287,13438,2884,10325,11421,10105,15575,13396,13167,11151,8163,10955,5641,12343,10098,8765,15606,13039,12910,6110,17719,10157,10958,12456,9606,9504]),(289436,[10962,8707,12187,15223,5503,11322,9985,14797,7462,12810,3315,5684,9154,11839,15482,14606,11096,10424,14338,12967,6761,13257,14432,14701,9900,12522]),(287338,[9535,7913,13181,10684,13347,15692,7393,15791,9627,15507,14110,10238,13976,13105,7229,6462,11949,12364,10970,9581,11069,11391,2944,13384,4918,14978]),(258242,[3600,6604,16033,13951,10552,10104,11393,6181,15766,10809,9148,9617,13655,13805,9796,9704,5674,6131,7372,5732,11904,9885,14740,7795,9001,9290]),(300031,[10518,12633,15745,13674,11001,13547,8083,14791,10180,12002,16938,10216,10171,17451,9574,5079,13553,10921,11175,9622,9996,14014,3898,11337,7601,16311]),(255404,[5917,11677,14871,3615,12451,8350,11458,11511,8354,10135,10066,5383,8594,9269,13201,5038,8222,11625,6494,14642,10543,7700,8884,14300,16307,6797])]
private def n3_1 : LNR := [(276538,[10465,10301,9796,11275,10828,13318,13778,7463,9483,11617,9031,9741,12465,8908,9215,9857,10793,11523,13007,12831,9593,10278,9086,9351,10954,11581]),(264144,[12183,9583,12538,3298,3587,12009,9771,5977,12696,12266,14355,12740,4519,14877,8241,15344,16552,8800,12391,12214,8638,7588,11244,9209,7594,5930]),(271347,[14019,14876,8370,15477,12663,12591,4265,7061,13228,9055,7174,14427,10341,11855,6796,10693,5312,13880,7721,11556,11184,12880,7596,14072,11377,2878]),(246303,[14264,9846,11210,5902,9051,4620,9225,15261,10726,7483,6010,12407,15370,6120,10295,5996,9975,5205,14624,11700,11966,10134,8842,6283,4955,8833]),(245883,[6573,12674,10431,4958,10760,8919,10268,9355,6406,13030,10389,5532,8024,12133,15852,3924,7222,8544,8113,12757,8772,9273,8088,12612,15836,5438]),(274454,[5033,7193,6512,8837,5900,10323,7241,13985,4148,8788,15510,13704,14114,8453,9193,13395,8987,13812,8369,13938,11233,16351,16186,5952,14921,12376]),(292695,[11348,10284,14158,11747,13050,13422,7877,13530,8273,12955,15247,8926,11459,15380,9173,7505,13307,8266,7792,11353,13092,14952,4584,12634,5234,17147]),(274670,[5020,6482,16336,14769,11786,10416,13112,6409,13245,10050,10798,11013,16305,14501,11029,8176,8147,7269,9205,4962,11961,9267,17036,10530,9259,7587]),(265930,[13989,8640,6634,6812,11487,6697,11765,8525,9984,4301,8175,12844,10187,17970,9986,9715,6958,14414,10224,6660,6685,6644,10551,12829,14367,18887]),(291527,[11277,6785,13915,16348,6303,6484,7985,13521,12033,16427,3497,7553,7245,11024,16118,13914,9733,11650,14806,11583,6942,14836,12153,14232,10874,14289]),(279589,[6296,14260,4935,8122,9504,9696,16262,12967,13309,11154,7990,11142,6440,8645,8556,11341,14119,11388,11609,5516,18629,12340,10732,14485,9286,10866]),(262181,[3998,9923,15813,17299,9226,6981,13776,5682,13766,10138,11135,9260,14591,14049,7408,9734,8441,7023,6869,6488,11586,9896,14883,7394,10108,6714]),(270758,[4372,7421,7489,9851,5153,12344,5868,12628,9682,9039,15944,15801,9809,6790,11413,10389,7737,14049,9300,15052,13053,13007,13290,5329,11483,14465])]
private def n3_2 : LNR := [(267367,[10859,7112,10120,10280,10884,13555,11547,11060,9835,9043,8494,9520,11762,9628,8765,13528,10271,12383,9418,9865,9118,12435,8314,9715,10417,9439]),(283846,[13296,15673,3024,15605,8309,15036,6409,6902,10148,11560,8442,17674,15768,12862,14339,9741,6755,9471,8524,10979,9699,10203,8152,17153,11829,6293]),(294033,[10675,11933,7006,9102,20874,11141,10649,11900,12567,12822,17394,8259,10106,9552,17735,15159,7244,11880,13453,11877,5843,9959,14732,7640,4882,9649]),(248776,[12163,10823,13513,8380,11509,7800,8955,12232,14629,1476,5589,14561,10271,8343,11994,3812,14997,4680,13329,9593,6054,13167,9542,4208,8068,9088]),(236276,[2875,10208,14968,4994,14192,8788,11054,9954,4783,9118,9096,4073,7395,8533,13766,4394,8304,11297,5600,15534,10603,6727,6452,12607,15797,5164]),(282023,[10230,10847,15243,14666,4851,10723,7659,14387,11403,13406,2392,6069,7082,8445,13250,11972,9158,11940,12991,13389,4739,9889,16626,16173,9094,15399]),(302223,[12356,14963,16110,13944,11335,9936,10694,7640,8688,11069,17204,7262,10912,14119,10197,8300,15506,12509,7197,11274,13397,19537,4411,10485,6739,16439]),(281401,[5816,6950,7767,9734,11145,7695,14825,9649,12797,14688,7507,13942,6452,5656,13238,10563,13282,12086,14387,5228,20753,13142,7996,15745,8162,12196]),(277017,[12186,9872,8855,6437,13043,5232,10966,7618,10654,6319,9799,12655,12173,16197,7639,8872,8600,19527,13650,6351,8258,5661,11850,11487,15638,17478]),(241102,[14771,9276,5849,8041,9718,6145,6848,8826,8747,3581,11095,6865,7375,16731,6700,10213,3094,10984,12971,5804,10767,7518,9539,10626,12249,16769]),(278376,[6526,15206,3356,8826,8969,8731,18697,14397,15039,10955,8791,10066,6623,8978,10783,14869,11397,5627,10962,6846,17522,11840,6692,13223,10994,12461]),(277592,[18691,9057,8994,14099,11690,9940,9863,15693,11162,14067,12566,9678,8885,5948,8880,8948,14966,8764,4242,7176,9667,5137,14153,7774,17704,9848])]
private def n3_3 : LNR := [(272458,[10839,12544,12888,10463,10160,10358,12706,7435,7624,12540,9193,12200,10946,7887,9712,11843,10887,11792,10930,10861,10901,8868,9430,8538,9824,11089]),(289121,[6345,9742,8929,9335,3632,13415,9021,11550,12174,7486,16062,14259,11580,8499,10361,9284,9444,15474,12471,15728,11671,13907,14414,5986,14876,13476]),(277704,[19958,7075,8577,13087,10112,11780,12246,16726,8582,12670,13005,7967,11384,5404,10573,10354,11788,10541,4938,5141,12896,9121,12283,8376,15260,7860]),(284420,[9955,12028,8103,7874,19268,14458,13312,9381,15192,9548,14903,7430,10101,6445,14017,18466,6430,8503,13541,8925,4247,15053,9774,8976,7221,11269]),(280474,[5060,14187,4154,9212,10968,10743,14615,12771,14944,11839,6166,10548,5256,10298,8150,10783,14455,10835,14221,6578,18461,12056,9624,12276,11161,11113]),(266898,[14400,5235,9849,6030,12313,3525,10794,8898,10842,6707,7570,11182,10594,15710,10618,11748,5601,16567,11253,6682,10133,8351,8122,11751,14304,18119]),(298643,[11028,12324,16097,12517,14615,12928,5555,16189,7376,11910,15731,9522,12028,14153,7358,8243,14984,11981,10229,10069,11744,13362,5837,12166,5878,14819]),(268905,[4617,6070,16944,14472,11204,11277,12951,6586,14690,9323,8852,9052,16036,14653,9483,8249,8291,6800,8158,6484,13462,8040,15543,8790,10665,8213]),(282933,[7310,12992,12191,14331,11477,11120,6774,14473,8409,14445,15314,8698,14430,14299,7115,8104,14309,8896,7831,10230,8411,11213,3209,12717,7782,16853]),(269088,[11259,10483,12792,13384,3022,7539,7451,14767,9842,16016,3989,8019,4144,10647,14204,12928,7487,10411,10559,11329,6173,12465,17281,13451,5691,13755]),(248572,[13357,8359,10469,9812,11258,5134,8752,11305,13619,5785,5934,13288,13389,6388,12272,3983,14341,5016,14146,12412,7043,12582,6832,5718,8114,9264])]
private def n3_4 : LNR := [(266094,[9376,11318,10915,12638,11344,10838,12345,8190,7444,12327,8467,11755,9098,9507,8619,10019,10827,11236,11809,12199,9322,8149,9465,7766,10170,10951]),(259230,[11105,6752,11404,5091,5132,10287,9892,6711,14438,10532,14301,10621,8609,12777,6819,15135,17280,10472,10068,12982,7260,4183,10255,13076,7526,6522]),(294780,[14262,16610,9047,13634,12396,9084,4807,7542,15199,10893,5343,15931,13858,12561,8044,12444,7578,13574,8103,15754,12052,13794,8718,15011,13767,4774]),(241689,[6270,10710,11588,5421,11358,10199,10786,11314,5766,9330,10229,5178,7568,10103,13558,4796,8164,8248,5923,13835,9194,10158,7573,13834,15688,4898]),(262623,[5051,9224,7721,9006,3984,12048,6134,10411,11264,8799,16484,14210,9616,5068,8606,8494,8559,13283,9932,12177,10474,15111,14501,4957,13668,13841]),(283657,[7996,13698,8204,10396,16537,9418,13704,13002,15715,9983,15411,7848,11138,6056,14051,18096,7690,9730,10826,12004,5692,9203,8567,9463,7132,12097]),(242834,[13551,11092,12511,7982,9861,6613,8000,12526,13553,3671,5786,12095,12968,5945,11660,3805,13411,6932,13280,9808,8529,10508,8612,5902,5701,8532]),(264101,[4960,9004,15638,13181,10338,11648,10242,6783,12283,10505,9106,8454,15571,14118,11600,12595,7415,6294,7878,4815,14779,8849,15073,6230,8874,7868]),(292800,[7336,9695,5317,8956,14845,12392,16065,9721,13868,9879,7212,12446,4838,8976,12169,10391,16916,10110,12518,7475,19787,13013,11727,14784,9951,12413]),(257410,[3527,8725,13159,16138,9682,8200,9181,6059,12667,11155,10388,6810,16827,13353,10919,10671,8728,6471,7859,4988,13259,9016,13757,7666,10309,7896])]
private def n3_5 : LNR := [(270207,[11770,11049,10088,11507,10178,14114,13009,7548,8371,9649,9617,10171,10933,9473,9115,9478,9091,9862,12378,12714,10736,8163,10351,8951,10228,11663]),(270436,[11131,6475,11740,3381,6207,11634,6274,8556,13398,14223,13746,12866,9301,13183,7911,15974,16236,7982,15137,11522,9479,3049,9685,11614,12104,7628]),(248693,[13617,11132,11177,8085,8275,4360,10331,13375,11481,5958,6335,12898,15795,7134,12091,5317,12312,7214,14495,10153,8901,12073,6997,6770,5154,7263]),(248112,[5732,10528,12680,4861,12185,10559,10351,11202,5244,8698,9386,5602,8107,9779,15801,5886,8639,9696,7019,13144,10821,8665,7580,14599,15625,5723]),(271540,[19977,9142,9301,13105,9786,13313,8940,13991,14102,11956,12994,5778,7836,5020,8837,8204,11584,11881,6696,4313,10043,9705,13123,7570,15494,8849]),(278646,[10438,14284,7990,6764,18269,10069,9782,9998,13181,12555,14397,5726,10859,8573,16751,15405,5748,11368,11958,10974,8508,10606,14316,7357,2956,9814]),(294637,[11175,14165,12753,11268,11196,12934,6833,12245,7203,14394,14226,7611,14164,15385,9694,8358,16204,8595,7302,10768,11654,13705,5304,11188,8141,18172]),(268440,[4053,5500,15240,14028,12532,10389,12031,9098,12600,11136,9229,10218,16618,14002,8328,10777,7949,5929,7514,5727,13327,8880,15625,8558,11033,8119]),(281852,[6162,12724,2811,9600,10794,12098,15179,9507,14013,12019,6773,13966,7255,8768,11907,8825,15927,9990,11023,5612,16244,11189,11152,16075,9303,12936])]
private def n3_6 : LNR := [(280469,[11455,10955,10520,12298,11208,11147,12633,10970,8957,8756,12777,13100,10182,9776,9451,7757,9821,9904,12965,10935,9147,8676,12094,13486,10808,10691]),(283124,[11130,15470,5439,10038,17254,12048,9460,10989,12624,10147,16046,5117,10088,11908,17471,14372,7380,10730,14493,10641,6734,10636,12425,6229,5999,8256]),(234450,[12499,6760,10388,7991,12154,5561,6697,10692,10839,6095,4701,11670,13674,5352,11320,4042,13683,5368,14248,9937,10235,12533,9381,5985,4212,8433]),(268844,[3978,7366,10019,10229,4957,11993,8922,14095,13974,10695,13021,16034,6456,10359,9061,8320,6258,14478,6488,15551,9151,13764,15877,3736,10550,13512]),(262950,[18032,13404,9788,9522,6146,11434,10657,10842,12468,16093,13117,5140,10624,1919,5007,8676,10379,9305,5304,4263,12052,9730,14143,9259,14330,11316]),(302460,[12189,8866,16082,16013,6650,9662,9255,13656,9341,12714,2400,6183,7632,10633,15666,15937,12946,11287,14361,13235,8209,13099,15275,15878,11341,13950]),(287380,[10576,11489,15992,9362,15191,13317,8125,15456,6327,13664,14322,11074,11426,14591,5484,9835,12884,11021,6823,9981,13677,12969,4282,11622,2536,15354]),(244758,[14340,7784,5189,9198,8996,2817,9745,6034,9418,5694,8601,10347,8021,17307,11376,10478,4589,15768,10168,4372,8692,9097,6426,11295,11671,17335])]
private def n3_7 : LNR := [(275863,[11162,11413,11018,13332,11128,11907,14137,8228,7755,11052,9984,10919,10004,10572,8446,9269,11285,10673,12350,12413,9231,9436,10230,8202,11323,10394]),(251807,[11213,4217,10115,6263,6290,10173,9541,8383,12343,11154,13907,10108,7039,13049,4995,16880,13203,8181,13507,12534,9654,7479,8331,12030,7603,3615]),(284808,[13319,15090,6234,13735,13069,10320,4330,7295,12095,13112,6524,16205,14602,11161,8750,11434,6760,11258,6563,16117,12134,10306,10398,15996,11173,6828]),(266024,[12655,6042,11994,6330,6661,7489,10673,9190,10236,10761,16827,11842,7835,12652,5914,16113,15329,6948,12919,12742,9143,7949,11825,14726,6945,4284]),(250284,[6133,10548,14751,3344,12762,10538,12148,12102,5683,10031,9733,7392,7036,9602,14140,6068,6820,10332,6914,12883,9979,8334,7638,13707,15403,6263]),(277692,[2996,8435,6517,11316,4460,13264,7583,14164,10348,7139,13659,15762,12620,8697,12348,11051,10983,17608,10049,14367,10148,10604,11406,6196,13806,12166]),(269352,[5582,10811,16134,13920,9292,9327,11684,6162,12731,9027,11017,9298,15891,14823,12576,11780,8367,4799,6581,5891,14751,7684,14580,7695,9805,9144])]
private def n3_8 : LNR := [(269926,[11026,11217,10816,12192,9714,12472,13570,9228,10500,9414,9173,9811,9745,9511,8319,8494,9856,10258,11338,13673,9093,7314,10370,10268,9852,12702]),(302390,[16598,17187,9937,13053,12155,11161,4900,8655,11851,10999,8597,17127,11491,12283,10033,12955,5511,6754,10671,15547,15827,12232,9314,14352,14742,8458]),(293427,[12570,16152,9521,13643,13734,11333,4267,10672,15040,9079,6418,15374,14415,10449,7099,13018,7116,11618,7319,15812,12084,11508,9989,17149,13132,4916]),(251908,[12766,12778,10093,7435,6578,5993,10727,13900,11265,6832,6370,14132,17349,7898,13153,5380,13021,7501,13867,9422,6599,12316,7385,5968,6513,6667]),(233664,[5790,11133,11144,6927,12785,10015,8754,9481,5682,10225,9360,5425,4943,10383,13866,5272,8650,7406,4999,12417,7533,10176,7056,12044,16656,5542]),(285442,[10138,10765,13855,11100,10790,16466,8398,13266,9188,12161,14911,7897,13112,14420,6425,7983,12792,8184,9737,8034,10043,17582,2464,12227,7732,15772])]
private def n3_9 : LNR := [(254772,[10207,12845,11090,11659,10167,11134,10846,7809,6739,9928,9188,11840,7803,7950,8880,10199,10131,10530,11225,9268,8565,9369,9634,8603,8841,10322]),(277987,[14427,8261,11906,5419,6764,9004,9289,5895,10215,11176,14904,11718,6839,15549,10477,15172,19064,10612,11263,13429,10326,7899,12121,11658,8743,5857]),(273433,[19292,7422,9186,13138,8839,12456,13281,15779,10970,15092,11823,9412,10697,6755,10267,9860,11654,11457,4156,4520,9643,7505,11067,7447,14004,7711]),(285662,[10021,13208,9030,7740,16537,12534,12834,8750,16623,11256,15363,6603,12527,6536,17028,15764,4620,14062,13785,9565,4993,11461,10202,9936,5631,9053]),(258065,[12546,6701,6064,6034,12485,5183,11319,8894,6712,6629,8295,9936,13398,14090,4941,14567,6456,11539,10578,6257,8669,11530,11583,11624,14148,17887])]
private def n3_10 : LNR := [(266771,[10094,11947,11770,11691,12105,11120,11278,11017,6087,10879,8053,11825,8780,10139,8145,12424,10823,9539,9945,10922,9606,8891,10759,7676,10143,11113]),(286170,[6080,7362,8444,11306,4973,11891,9289,14543,7488,6891,16351,15863,11984,7775,12406,11170,8042,14877,10050,15368,13492,16125,13261,5543,13602,11994]),(270132,[20017,9238,6991,14618,8225,10570,13640,12016,8943,14492,13423,9770,10100,7514,11401,7734,12069,15388,5178,3598,10643,10300,9803,7113,12919,4429]),(279425,[6547,12671,5562,11666,12014,12289,15039,11619,13310,7694,9065,10996,4081,7337,11956,11081,13339,7245,12375,6748,19176,10836,9239,15402,8992,13146])]
private def n3_11 : LNR := [(262787,[10361,10051,9797,12467,11091,11233,12803,6859,7472,11472,9074,9290,9930,9135,8440,9167,10531,12432,12062,11896,10170,10116,9490,8210,9027,10211]),(257839,[11339,6127,11436,5396,6258,9995,6748,5258,12800,11922,16987,10925,7788,10547,7173,11382,16571,7374,13357,12849,7911,4550,12787,13829,8564,7966]),(251569,[6808,10904,13322,3326,13708,10009,10981,11145,5944,10928,9671,6890,7311,10365,13723,5553,7643,9791,6798,13021,9705,11212,8568,13577,15835,4831])]
private def n3_12 : LNR := [(268642,[12330,10005,8721,11384,10411,12750,12286,9920,8757,9051,10147,7846,10202,10845,8281,9367,8544,9170,12320,13715,11373,10056,11575,8328,9888,11370]),(268220,[12667,9100,11914,7019,12050,5581,10452,15038,9767,9121,5160,16540,15454,9211,12450,6306,14078,5500,17241,10965,8282,12300,8920,5806,9772,7526])]
private def n3_13 : LNR := [(268456,[10584,11059,10705,11989,11135,11885,12959,8704,7423,10641,7966,9380,9636,10679,8852,10440,11721,12855,10332,12456,11096,9550,9997,6949,9016,10447])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10437 2832205194 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10437 2832205194 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10437 2832205194 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,4,5,6,8,9,10,11,13,15,16,20]
private def cSh4 : LNN := [[11,0,1,0,2,3,5,6,7,8,10,7,11,2],[0,11,0,1,6,2,4,5,11,7,9,8,7,3],[1,0,11,1,5,6,3,4,10,11,8,9,8,4],[0,1,1,11,3,4,6,2,8,9,11,11,10,6],[2,6,5,3,11,0,1,0,2,3,5,7,8,7],[3,2,6,4,0,11,1,1,6,2,4,11,7,8],[5,4,3,6,1,1,11,0,4,5,2,9,10,10],[6,5,4,2,0,1,0,11,3,4,6,8,9,11],[7,11,10,8,2,6,4,3,11,0,1,2,3,7],[8,7,11,9,3,2,5,4,0,11,1,6,2,11],[10,9,8,11,5,4,2,6,1,1,11,4,5,9],[7,8,9,11,7,11,9,8,2,6,4,11,0,2],[11,7,8,10,8,7,10,9,3,2,5,0,11,6],[2,3,4,6,7,8,10,11,7,11,9,2,6,11]]
private def cU4 : LU1 := [[(2,8,10,20000),(2,8,10,20000),(6,10,13,20000),(6,10,13,20000),(6,10,12,20000),(6,10,12,20000),(2,8,10,20000),(2,8,10,20000),(6,10,13,20000),(6,10,12,20000),(3,10,12,20000),(3,10,12,20000),(6,10,13,20000),(6,10,12,20000),(3,10,12,20000),(3,10,12,20000)],[(3,9,10,20000),(3,9,10,20000),(7,8,13,20000),(7,8,13,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(4,7,10,20000),(7,10,12,20000),(7,10,12,20000),(4,7,10,20000),(6,7,9,20000),(4,7,10,20000),(4,7,10,20000),(3,9,10,20000),(3,9,10,20000),(7,10,12,20000),(7,10,12,20000),(7,8,13,20000),(7,8,13,20000)],[(4,6,9,20000),(6,8,12,20000),(6,8,12,20000),(4,6,9,20000),(6,8,13,20000),(6,8,13,20000),(4,6,9,20000),(4,10,12,20000),(4,10,12,20000),(4,6,9,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(6,8,12,20000),(6,8,13,20000),(3,8,12,20000),(3,8,12,20000),(6,8,13,20000),(6,8,12,20000)],[(4,8,12,20000),(4,8,12,20000),(6,12,13,20000),(6,12,13,20000),(4,8,12,20000),(4,8,12,20000),(6,12,13,20000),(6,12,13,20000)],[],[],[(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(285640,[8907,11792,13716,13214,11590,10688,9366,10767,11981,8992,10737,7855,12067,12803,12516,13948,10398,9331,10608,11807,8807,11305,9713,10660,10727,11345]),(292296,[10759,16162,11750,8414,4304,15523,7114,9003,13473,14301,11340,14071,9885,13391,16987,8911,7628,12213,9510,6798,10263,10503,15819,10497,8471,15206]),(264747,[12037,12370,8735,6143,13136,12560,9269,6716,2253,11978,14753,8880,14145,12522,5903,10548,13285,5145,8684,5997,10184,12223,9202,9438,13643,14998]),(291880,[12537,16216,11968,10496,3301,17081,6008,9958,11870,12784,14324,14545,9627,13042,14329,9540,7463,14012,9954,9721,8071,8796,17017,8454,8204,12562]),(284054,[8180,14593,3561,12249,14340,13283,11313,13404,6856,5807,6129,12357,11025,13650,9660,10637,6858,15789,13262,10227,10826,14217,10125,18303,8768,8635]),(288311,[9751,9090,9197,12846,6448,11847,12703,14398,12554,12249,10407,13197,16323,8121,8904,15142,14164,12554,2384,10949,13315,16991,12312,7966,8735,5764]),(305956,[11522,16073,10494,16829,16375,10173,7934,8860,10745,16171,12324,12938,11555,5590,10395,12849,9766,7853,14293,15741,19495,7590,12579,10827,7484,9501]),(253690,[8798,3763,4748,18244,10886,10045,12493,6039,10158,10123,8800,12337,9730,8772,10209,6623,8917,10133,8458,13957,6978,6833,12638,7777,9391,16840]),(292549,[13993,10167,10894,7400,11733,11065,11653,13808,7867,16133,3071,8535,11400,15984,14503,6466,13152,9339,11334,18981,8664,12018,13705,9307,14566,6811]),(259983,[11390,11217,16031,8652,13946,5692,10467,11167,15023,13712,11485,8157,11979,8126,5202,5912,7102,13090,8064,5203,7182,7117,11959,14781,11081,6246]),(295836,[17675,12485,11737,9425,13163,9118,12011,10017,17370,8183,14354,8682,8966,10228,11586,4824,13368,13696,13822,11020,11938,20193,5275,5625,6301,14774]),(285186,[11391,10094,8737,6173,12817,7591,10764,14647,10217,16701,8508,10742,9548,18372,12616,8223,11859,8327,13861,17700,8164,10215,12656,6510,13758,4995]),(266622,[11303,6146,13055,10040,4858,9373,12368,4717,8759,7210,11483,11334,10879,13205,10928,12804,10274,14904,16673,10898,16605,4989,6504,9968,12190,5155]),(291982,[8695,14417,3321,15228,11498,13773,11426,14734,8034,8541,13291,11120,7371,14266,9321,10423,6730,15481,14224,9708,9497,14331,8169,17818,13264,7301])]
private def n4_1 : LNR := [(284986,[10176,12758,13235,13479,9810,11151,11675,9783,12224,9423,11612,7349,9652,12343,11822,14379,11383,8713,10188,11074,9920,10955,9643,10731,11343,10165]),(291266,[10637,14621,8723,5758,5937,15317,5035,6802,13775,16156,14448,12948,6986,13636,16285,12339,9250,14064,12887,8692,7618,10663,17104,10032,9462,12091]),(270619,[14556,13224,7782,6356,11746,12629,9123,10710,3984,11744,12995,5651,16808,10048,4673,13862,11725,9689,8146,6581,13107,8270,8805,8795,12866,16744]),(272939,[10442,5608,5269,18774,13665,10843,12730,6952,13333,7890,8963,10976,10872,9647,13353,5589,10289,9470,9403,7825,8849,9206,14128,6794,15275,16794]),(281616,[5498,14456,4970,12991,13880,15057,14046,12549,5869,6955,8394,12579,8682,14635,9158,9814,7388,13250,12151,9476,11776,13999,7982,17670,9304,9087]),(315817,[11844,10298,13849,9328,10490,10544,11218,15274,15472,8209,6175,16527,10067,11813,4347,17100,12976,10828,15480,12102,10947,12290,14519,12133,14947,17040]),(305130,[9456,16732,11165,14697,16964,12672,9142,10461,10920,14039,12226,12148,12798,4833,11930,10150,12057,5119,16309,12915,19450,8466,13955,10360,6481,9685]),(276805,[8271,5426,14062,12111,5675,11171,9917,7840,9454,8303,10818,12014,14163,13103,12740,8540,15896,16473,16045,8595,16352,4972,6633,10063,9581,8587]),(298240,[14929,13164,9648,9046,11224,9050,12872,9665,9855,17172,3104,9559,12525,17498,12959,7926,12941,11063,8405,20286,11105,11166,11080,9328,14275,8395]),(296438,[12805,11088,12769,7045,14221,8279,15523,16282,7060,10024,15627,17131,6250,5224,20178,14529,11838,12311,6482,11357,9938,7879,8104,10551,14335,9608]),(271559,[13866,11682,17687,11483,13310,7812,10583,10018,12388,13179,7762,9763,13850,7019,6818,8567,6676,15369,10141,7114,2926,8721,13501,15207,10161,5956]),(286944,[9782,10940,10377,8692,12927,12859,9899,16123,11516,15717,5662,7850,12507,16174,10919,6831,11090,10282,9950,21966,8426,8044,9439,6402,13713,8857]),(286255,[6591,5741,9407,11822,6426,10286,11530,15689,13016,11396,15160,9776,16912,8696,8410,13274,10519,13885,4052,12726,13786,17107,15723,7976,9579,6770])]
private def n4_2 : LNR := [(290064,[10689,10778,12806,11895,13026,10962,11101,9305,12253,8450,11840,11684,13247,12877,10948,14414,8631,10477,11005,12891,8427,10755,11069,9027,11351,10156]),(286837,[14581,14753,6363,7708,9956,7816,11669,9218,2586,12337,15103,8587,17097,13847,8474,15197,14751,7469,8575,8249,10686,10463,9552,12889,11874,17037]),(300125,[8593,18232,10936,16000,16471,13134,10788,12246,11826,15116,12988,13752,10942,3743,10439,11269,14297,5292,15497,13126,15017,7876,10101,8382,5890,8172]),(256972,[9182,6842,3623,20067,9099,7007,12830,6108,9565,9436,8215,7912,6699,8138,12742,10259,11917,11523,9946,11171,8756,6968,14599,7193,11513,15662]),(283098,[4691,9597,11854,11191,6260,6575,11893,14209,11561,11404,10631,11382,17942,6073,14729,10918,10197,10629,6379,8212,15803,21255,12802,6725,13245,6941]),(307615,[13333,9894,14656,11832,5537,6615,11171,17091,9956,12098,8838,17266,6633,10522,4920,17865,10868,9757,16786,10924,11872,11994,13751,12973,14616,15847]),(286468,[17567,11865,10715,9704,13332,9632,10169,9850,16007,10233,12737,9316,7599,9566,10256,7092,11108,14769,12835,13093,11355,18811,2127,6115,4728,15887]),(280977,[12750,4258,12243,11023,4795,17102,10692,6303,11203,5479,10561,10935,16550,11301,11706,6097,14358,12345,16594,11676,15835,6533,9052,12824,11463,7299]),(270286,[15343,10189,18520,12559,11695,7792,13061,6862,9021,15629,9296,9314,11817,7373,7550,3975,8138,12201,8680,9983,3905,11109,14623,18016,8218,5417]),(295052,[11557,8346,14897,7376,15179,13750,10702,15081,8522,7742,13114,12651,6414,6554,14220,12364,14548,16879,1957,16046,12515,7040,8662,13468,13040,12428]),(266795,[11683,13861,15856,7441,13571,5305,14219,11521,13667,10633,6747,4309,14171,7213,9145,8416,7699,12539,10496,6067,9245,5983,15331,16651,6081,8945]),(306288,[7095,9310,16592,9179,9524,10442,13780,14580,13721,11280,8981,12400,6052,12011,3228,13022,9718,9265,15511,11861,14967,12410,13832,12552,16342,18633])]
private def n4_3 : LNR := [(272166,[9332,11235,12317,12224,11006,9752,6678,9566,12312,8983,10031,11100,10298,11716,10932,13274,10283,9046,8520,11561,10336,10679,7973,11360,11081,10571]),(292841,[4850,7584,8836,10782,10066,10104,11530,13065,14219,12818,12379,10312,16528,8271,10195,14435,14417,14722,5569,10764,12309,18662,15849,8126,9249,7200]),(305564,[11084,11030,15390,9519,5936,9378,12455,14115,12265,9676,6069,14961,7027,7642,4704,13477,12477,10747,15811,13299,12964,13599,13606,14494,17418,16421]),(244871,[8129,2199,3579,15234,12034,8419,13884,7009,9645,11323,7525,11438,7088,8227,12107,8910,9591,9404,10926,10483,5438,6711,13201,6801,9735,15831]),(279801,[6139,12826,4519,12106,13330,14057,11458,15014,7908,8935,8178,10574,7150,13321,8761,8638,9124,16022,10802,8952,13496,12748,9003,18779,8367,9594]),(275409,[11387,12329,17518,11075,14289,5866,12186,8508,12367,13675,12815,9424,12398,9567,6264,5158,8329,14093,8534,7462,5679,8369,14638,16483,10099,6897]),(306481,[13963,9174,16407,8849,17186,11892,15737,14404,6501,8088,13942,15099,8530,6857,18307,13910,10525,12424,5474,12372,11974,9111,10312,11290,12715,11438]),(290861,[10493,7688,14376,9822,6823,13157,15154,3174,10704,10897,9270,13118,15711,14409,12862,12198,15593,16095,15741,10800,13970,5654,5551,10044,10469,7088]),(278203,[8078,5955,14193,9191,7542,12647,12766,6065,11089,7978,11544,12399,13443,15107,12200,8599,14850,14652,16958,7321,14602,7437,6864,8177,11295,7251]),(286200,[17816,11013,11487,9660,12542,8116,11713,9224,13246,10594,13330,9241,7153,10634,10891,6044,11830,11820,13451,13613,10879,21694,4377,7388,3663,14781]),(261279,[10875,5655,2652,15973,11550,7761,13912,9622,13887,9856,11630,14466,9444,9317,10169,7416,8988,8185,10665,9713,7527,6538,11871,5574,13444,14589])]
private def n4_4 : LNR := [(269743,[9188,9303,11061,9871,10532,11281,8701,10730,13003,9334,11111,8694,9834,10569,12317,13146,9753,7012,10688,11415,9044,10621,9172,12679,10744,9940]),(291073,[11508,16583,9495,8659,4290,15102,5836,11822,15286,14907,11218,14133,10317,12908,14213,11645,6121,14692,9191,7858,10596,7367,14314,9437,9142,14433]),(279348,[13915,13893,7641,6478,8869,12685,9674,6132,2462,9026,15202,8147,18301,9302,6526,10498,15238,7429,10337,12659,10863,10223,10196,13459,15162,15031]),(297492,[9584,16891,9462,6530,5235,15548,10854,9888,13337,15383,14655,13785,10080,12337,17625,10048,5972,12995,11183,9264,9171,9414,14437,9083,10201,14530]),(284914,[8350,12530,4910,12482,13276,16201,13415,14877,7400,9356,7288,12311,8782,14570,9354,7744,9366,12541,12370,6601,10752,15784,8928,18512,8337,8877]),(285724,[6700,7797,10422,12191,6705,8481,12469,13500,11431,11734,13187,11573,16545,6863,11405,12843,9392,11695,5937,10444,14363,20437,13736,6319,13463,6092]),(299668,[11098,17051,11683,15803,14960,9015,10304,13512,10995,11581,10233,10346,13943,5138,12508,13389,11524,6664,15207,12265,17418,6604,14123,9615,5226,9463]),(291641,[14761,11050,9713,8774,12348,8697,10547,12073,10381,15438,6397,8283,8955,18466,13105,8533,13075,9158,11124,17723,11032,10739,14315,7429,14238,5287]),(261225,[13149,11121,18424,12332,9521,7348,11018,9971,10840,14229,10909,7106,10660,6730,5371,4162,8932,14217,7863,8094,4841,8097,14128,16743,8862,6557]),(284794,[13608,12213,11005,8385,11643,10151,9085,14676,9355,13195,6690,9586,10073,18166,12298,5684,13170,8071,10369,17391,9570,11121,13148,5815,14408,5918])]
private def n4_5 : LNR := [(285950,[10485,9813,12574,12894,10061,11953,10170,11644,13004,10334,12480,8168,10835,12193,12373,12897,8701,6835,10789,11477,10738,11706,8955,11809,12029,11033]),(246028,[11603,12656,7332,2431,9752,12482,7212,10797,3790,8400,16834,7717,12128,9058,3614,12138,12664,7095,9838,10395,7659,8033,9471,7704,13223,12002]),(264384,[13740,10822,8446,4460,10405,13041,7306,11636,2518,10063,12470,5432,17789,7283,7151,11605,13115,9906,12481,8509,7226,10049,10141,10525,12945,15320]),(264632,[10005,7384,3966,17529,10049,7425,14503,7657,11627,9751,9323,13449,10084,8607,11211,8012,9992,9034,8782,11780,8464,6859,11996,8217,12546,16380]),(283152,[6273,14445,6182,11962,14306,15639,14423,13212,7681,5833,9027,10400,8360,14906,9515,7812,10004,12301,11348,8235,10460,15168,10186,17799,9726,7949]),(312754,[10831,9487,16775,11415,11007,11067,11545,10959,10792,13294,6201,15712,4712,10763,4597,16246,13562,10129,14780,10665,11604,15223,15450,13196,16388,16354]),(286644,[7516,5709,14428,11063,6671,13308,11647,6378,11899,8036,11014,11753,14874,14775,12236,9320,16393,15463,17198,10385,13624,6489,7577,11307,9272,8309]),(298181,[11571,12775,9594,8635,14473,7636,10096,14440,11890,15663,6091,6213,11314,18424,13139,8119,12550,13374,10151,17106,11989,9419,11285,6584,17242,8408]),(277324,[12440,13569,17685,11747,13185,4928,14108,10638,13396,14286,12568,8999,12506,10107,7063,6274,10086,12173,8761,4736,5470,7546,11309,14976,11466,7302])]
private def n4_6 : LNR := [(288611,[11240,11620,11392,13903,9870,10792,9992,11450,11510,11194,11697,8089,8918,11948,12093,13866,15067,10097,9380,9322,9959,11164,11005,12233,10195,10615]),(291245,[13145,16987,8709,5267,5157,18437,13679,4410,16313,15749,9449,13144,8734,12260,13519,12565,7359,12056,6066,9426,12071,9461,14843,10667,9647,12125]),(298019,[9425,10823,16553,7867,8270,6659,14116,14168,12611,7700,5999,11806,7741,11202,4872,15887,10484,9687,15639,12662,14193,11224,15950,13477,11704,17300]),(301951,[7378,17118,10581,14139,16891,14117,10516,10617,11090,17065,10003,13622,12254,2704,11174,13002,12885,7030,18123,13072,13722,9711,10100,9797,7224,8016]),(283865,[12155,13657,3222,16416,9194,12540,11330,14146,6822,6435,9534,9506,8943,13820,10823,12537,2481,17255,15896,9751,10790,13840,8505,15501,12864,5902]),(313859,[16529,4469,15586,9887,17982,15353,12410,15468,6780,8509,16073,14430,8607,8979,18223,12376,8878,11775,7958,10765,12649,9702,12168,13605,12868,11830]),(297398,[16813,11467,8960,9105,13831,6562,10678,10843,19099,10072,16701,10186,8210,9148,11059,6283,12611,14644,14617,10976,11334,16210,4788,8891,9772,14538]),(288292,[15671,10407,13239,9436,12472,9502,11905,8292,12743,10357,12419,9075,8853,10747,10956,5423,12338,13729,12404,14282,9716,21280,5757,8526,1949,16814])]
private def n4_7 : LNR := [(269291,[8087,11365,11670,9668,10491,9267,8196,9512,11966,9740,11085,11345,10192,10712,11712,12050,10144,7173,9354,11723,9706,11512,8335,12688,11891,9707]),(305149,[8064,5647,8402,11537,8729,10051,12998,13497,14104,12623,16232,12810,18763,9853,10111,12689,12074,11901,8182,12285,12800,19158,15651,9713,10840,6435]),(317681,[9703,11840,16209,10207,10975,9655,12348,13795,14181,8324,7393,15549,8287,12050,3607,16711,11726,11661,16702,13098,11034,12566,15788,11580,16288,16404]),(270311,[10175,6808,5248,18176,11131,10241,12565,10285,14322,8962,8468,12902,11734,10637,10394,7448,11624,9333,6053,11915,6671,4859,10923,9371,10442,19624]),(278142,[14000,13178,15432,12199,13746,6359,11772,10645,15650,14264,12821,6763,10643,8311,7315,7760,9357,15395,9804,5328,6452,7347,12056,13548,11552,6445]),(303352,[16530,5501,14568,8211,17950,15099,13427,13731,7062,8051,14011,14791,5535,6550,18895,14627,12472,13345,5871,11923,11017,9373,10149,11996,13340,9327]),(272428,[8572,8605,15094,10778,6268,12669,12408,7283,11101,7236,8556,12445,12050,12592,11433,9835,15485,15417,14922,8132,15562,6423,5080,6565,11244,6673])]
private def n4_8 : LNR := [(281422,[11974,9938,12142,12225,9272,10834,8995,10320,12862,11181,10971,9278,10493,12212,12380,12475,10671,6668,9194,9800,11150,11537,8674,13598,11974,10604]),(299059,[8970,16192,9803,6152,6312,15420,11842,10922,16334,12911,13918,11370,11387,13967,16746,12135,7488,12563,10364,8633,9419,7312,16411,9693,7953,14842]),(258717,[10896,12200,7943,3947,12567,12974,9256,7430,3595,8807,12904,4446,14691,8470,7055,13768,14469,8906,11626,6187,8163,10757,10631,8982,14274,13773]),(276079,[8332,15017,4331,13642,11406,14357,12694,15196,8157,5959,9606,10127,6065,13122,9712,8477,8645,13120,12577,8681,11447,13760,8992,16443,10436,5778]),(289938,[6931,9617,9111,11784,7790,7062,12198,13446,12050,13046,11057,11376,18952,7474,11403,16260,10517,14516,5341,9076,13958,18927,12550,6858,11058,7580]),(286752,[12278,11375,11255,8169,14334,7767,6397,14780,9416,12884,4858,8077,11396,17080,15285,5686,11701,9646,12058,15011,12160,11531,15135,6276,14666,7531])]
private def n4_9 : LNR := [(287913,[10725,10334,13130,13516,10184,10609,9087,11662,11142,11914,11473,10655,11882,13563,12329,12271,9292,7219,10801,10306,10461,11565,7771,12731,11053,12238]),(263367,[12390,13337,7868,6311,9130,12976,10252,10198,2054,13343,16065,4572,12430,10250,3708,13003,12268,10178,8036,9652,12448,7702,7992,7820,13054,16330]),(267429,[11206,7703,3907,17892,10242,7876,11739,8961,13077,8843,8071,14953,10060,8184,12686,7207,13945,9468,8492,7865,6810,7220,12377,8603,14143,15899]),(282379,[6368,15258,5077,13081,12239,14615,14418,12915,7439,5465,13162,13021,7714,16056,7667,7448,8286,11749,11942,10945,9717,14026,10116,16158,11112,6385]),(277256,[11486,6672,13983,11004,6250,10720,12086,5726,9113,7405,9483,12839,13189,14531,12114,12171,14474,15537,16268,8179,16312,5589,7554,8705,9819,6047])]
private def n4_10 : LNR := [(273113,[11380,8106,9893,8437,9654,12346,8568,11150,13165,10961,10569,10909,10183,9842,10720,12001,9765,7927,10179,12091,12156,11049,9164,13620,9478,9800]),(315810,[7301,9799,15853,9244,9907,8348,16276,15303,13067,13349,7860,13281,8618,12053,5678,14751,10714,10320,15746,11789,13068,13009,12215,13800,15474,18987]),(299188,[7186,16402,11479,17111,18203,13418,7152,7213,9806,13342,13485,12293,11384,4281,10510,11924,9847,6600,15609,15496,17615,9215,14955,7965,8509,8188]),(314036,[13642,9426,13025,9081,17071,8940,9820,11829,8421,6445,17951,15360,8019,11693,16694,14888,14021,14782,6802,13403,11421,8737,12963,14846,12931,11825])]
private def n4_11 : LNR := [(271890,[9361,10215,11602,10971,10837,10186,8036,9785,12352,10764,10369,9282,10967,11206,12222,12923,9050,6905,9526,10574,11322,10837,7729,12576,11804,10489]),(287649,[13741,16841,10793,5556,3780,17553,10964,8771,14996,11214,10161,15844,11135,14232,13871,10172,6295,9558,6235,8398,12433,8344,16228,9524,6911,14099]),(286731,[10212,14984,2989,12244,13193,14002,14403,14294,8068,7104,7721,10605,9763,13632,10687,10290,6932,14167,12830,8472,12653,13162,8090,17352,10963,7919])]
private def n4_12 : LNR := [(304922,[12005,10332,12909,14049,10378,12199,10568,12980,11669,11890,12654,9689,13002,13761,13122,12743,11366,9292,13516,9648,9677,11425,11097,12505,10819,11627]),(258112,[10336,4917,3376,17261,10826,6315,14288,9406,8990,12879,6387,15239,9039,9291,13193,8188,12464,7565,10419,8246,6333,6959,12256,8177,8480,17282])]
private def n4_13 : LNR := [(274067,[9423,9036,12112,11143,11468,11391,8585,9800,12471,10846,9713,10415,11448,11147,11785,12954,8275,7827,9940,12724,9890,10514,7833,12928,10228,10171])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 67108864 10983 3136283514 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 67108864 10983 3136283514 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 67108864 10983 3136283514 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,2,3,4,5,6,7,8,9,11,13,15,16,20]
private def cSh5 : LNN := [[11,1,1,0,2,3,4,5,6,8,10,7,11,2],[1,11,0,1,5,6,2,3,4,11,8,9,8,4],[1,0,11,0,4,5,6,2,3,10,7,10,9,5],[0,1,0,11,3,4,5,6,2,9,11,11,10,6],[2,5,4,3,11,0,1,1,0,3,5,7,8,7],[3,6,5,4,0,11,0,1,1,2,4,11,7,8],[4,2,6,5,1,0,11,0,1,6,3,10,11,9],[5,3,2,6,1,1,0,11,0,5,2,9,10,10],[6,4,3,2,0,1,1,0,11,4,6,8,9,11],[8,11,10,9,3,2,6,5,4,11,1,6,2,11],[10,8,7,11,5,4,3,2,6,1,11,4,5,9],[7,9,10,11,7,11,10,9,8,6,4,11,0,2],[11,8,9,10,8,7,11,10,9,2,5,0,11,6],[2,4,5,6,7,8,9,10,11,11,9,2,6,11]]
private def cU5 : LU1 := [[(1,9,10,20000),(2,9,10,20000),(2,9,10,20000),(1,9,10,20000),(4,11,13,20000),(4,11,13,20000),(6,10,11,20000),(6,10,11,20000),(4,11,13,20000),(2,10,11,20000),(5,11,12,20000),(5,11,12,20000),(2,10,11,20000),(4,11,13,20000),(1,9,10,20000),(1,9,10,20000),(2,9,10,20000),(2,9,10,20000),(6,10,11,20000),(2,10,11,20000),(2,10,11,20000),(6,10,11,20000),(5,11,12,20000),(5,11,12,20000)],[(3,9,10,20000),(3,9,10,20000),(10,11,13,20000),(10,11,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(8,11,12,20000),(8,11,12,20000),(4,10,12,20000),(10,11,13,20000),(8,11,12,20000),(8,11,12,20000),(10,11,13,20000),(3,9,10,20000),(3,9,10,20000)],[(6,8,10,20000),(6,8,10,20000),(4,10,11,20000),(4,10,11,20000),(10,12,13,20000),(10,12,13,20000),(6,8,10,20000),(6,8,10,20000),(4,10,11,20000),(4,10,11,20000),(10,12,13,20000),(10,12,13,20000)],[(4,4,9,20000),(4,4,9,20000),(6,10,12,20000),(6,10,12,20000),(6,10,12,20000),(6,10,12,20000)],[(5,11,12,20000),(8,11,12,20000),(5,11,12,20000),(8,11,12,20000),(5,11,12,20000),(5,11,12,20000),(5,12,13,20000),(5,12,13,20000),(8,11,12,20000),(8,11,12,20000),(5,12,13,20000),(5,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(271913,[11218,8509,10458,12019,10432,7777,13121,11041,9954,11258,9947,10689,10652,8996,11638,11963,8986,13360,9411,11031,9354,10287,7471,11990,11795,8556]),(250196,[9613,5339,11623,4268,12140,14398,5783,7778,10366,12801,8804,10303,9438,7927,13430,17207,8363,8816,16693,4995,10147,7921,7663,9143,8066,7171]),(245947,[10130,4883,8994,4149,11743,13694,5059,7326,14369,11795,5541,6836,9633,8553,15199,16723,6954,6737,11690,6132,9207,10663,6263,8757,12542,12375]),(259831,[9679,17091,13211,5009,11843,4634,12073,9154,15576,12468,14517,6188,14028,9552,10159,9082,10611,7155,8304,8757,3088,7667,13857,9629,10651,5848]),(275285,[9145,9671,10239,15655,14811,13850,8250,7900,13529,9169,12998,5256,10396,13088,8596,11009,6000,8239,9825,16897,12167,17046,10744,13936,1333,5536]),(246777,[10236,7942,2233,10349,6857,6304,12069,6863,7678,11313,10694,9318,13705,10680,13941,11281,16366,5592,6255,11568,13783,6741,8637,9284,4143,12945]),(291360,[8445,6575,7820,4789,6598,10897,10053,10833,13557,14110,14686,9383,9852,13154,12056,5111,9608,17037,11626,10613,14882,13386,15715,10569,14832,15173]),(238108,[1661,13665,6306,8758,13151,6000,9634,14044,2509,7240,10918,8828,9665,5651,11862,9821,3789,9782,11602,8083,10418,13012,11777,7537,10404,11991]),(245995,[15811,6192,9641,11340,15383,11583,10554,3980,7106,7966,14109,11004,10336,7797,6282,2933,7102,9595,13050,11201,6798,6426,7380,7150,11051,14225]),(250366,[7437,12933,10379,7622,3681,13832,8947,12814,8227,14177,5300,8257,13206,13155,2789,9897,9194,12130,10072,16308,5674,6598,5649,9726,9528,12834]),(254414,[7467,5249,11914,8470,7820,14672,11067,7439,6611,2457,7820,14329,9069,6552,12145,9018,16383,8503,8216,13278,4184,12619,15633,14021,12594,6884]),(276505,[5612,11474,10695,15767,15456,9773,8055,13242,16091,11727,7293,19219,10296,6973,2648,10319,15418,11597,7409,3591,12678,9369,10219,9402,9774,12408]),(262788,[16340,17729,9670,12244,7880,11384,4967,6383,7673,9497,8287,10565,2460,10609,11385,11957,12086,16395,6367,9748,11202,9340,11605,8272,9479,9264]),(272738,[8700,7970,11591,17349,11747,11813,6456,9274,12710,16328,11989,7468,7476,14844,8798,10544,7476,4577,7812,16169,12618,15134,11520,8922,8728,4725])]
private def n5_1 : LNR := [(271179,[12771,8446,12837,10672,9669,7532,11122,12007,8367,12238,9819,11459,11990,9511,11047,10646,8674,11757,8732,10715,10503,11619,7772,10430,11611,9233]),(248069,[10311,13714,11039,6515,10941,6195,13058,8797,18697,8987,13488,5980,12834,6637,10621,8651,7764,10144,6245,8161,5653,6471,12046,11032,9985,4103]),(246778,[9355,3552,11868,5649,12226,12785,6015,7581,13228,13043,6884,7392,7798,9301,13560,17449,9752,8836,13723,4081,8826,8675,6845,8601,9352,10401]),(231628,[368,13476,8692,9967,12311,4899,10732,13523,3061,8589,12021,7306,6858,9601,11056,8201,7767,11293,12416,5721,11383,13597,6757,3582,7672,10779]),(263523,[13919,9601,9932,9602,16301,12665,16049,3466,8068,9566,12700,11544,8915,9337,8003,4953,5611,7909,13463,12436,8040,6308,7866,8772,13189,15308]),(273763,[8013,6712,9774,16285,13778,10998,8356,8677,12037,8623,11414,7040,10880,17073,8964,13264,4673,7635,8368,16140,12177,12332,13531,13044,8366,5609]),(243366,[11017,4795,6590,9753,9419,7345,9726,9346,6458,10542,11074,7968,12141,7467,11106,9922,16617,5875,4817,11632,16277,3721,12940,8259,7232,11327]),(292752,[9872,7380,10153,5253,5425,10752,11939,9882,13926,11710,17330,9596,9082,14429,9131,7808,12734,16188,13116,9160,14368,15710,14610,8394,11011,13793]),(265997,[15838,16901,7782,12591,10643,9357,8532,6170,10391,7150,5115,10927,6102,11121,13096,13344,7984,16550,8053,11084,9642,9208,13664,3918,10477,10357]),(262179,[9117,13970,10753,7220,5949,14638,9234,13091,10407,10182,5383,5587,16611,11403,2138,11262,13074,11901,13836,17365,9490,8223,4165,9125,7364,10691]),(267386,[14648,11075,4694,14406,5822,9524,11014,14305,9679,9451,5496,9830,10747,12143,10870,6101,9330,6745,17058,3922,11036,9131,13375,17822,11455,7707]),(253763,[6896,12933,9354,7501,5152,13846,10202,10612,7977,9920,5113,6690,14662,13056,2595,12578,11262,13921,9661,12834,9255,5593,5774,12854,11557,11965]),(289567,[9720,6594,6611,6127,7383,13443,9175,12664,14907,11662,15888,9971,8079,13083,12646,6073,9589,18068,9418,10365,13515,13464,13226,11485,11317,15094])]
private def n5_2 : LNR := [(262261,[11893,7834,12535,10980,8016,7665,9968,10935,9407,9007,8515,12203,12650,11028,11191,9429,9054,11866,7774,10389,10338,10087,7645,10197,11586,10069]),(248090,[9829,16267,12014,7297,8784,5766,10402,8460,16919,7763,15382,5921,12621,7936,10244,10492,8574,7948,5576,6500,5278,5942,12104,11415,12257,6399]),(288244,[10357,8187,9900,5612,5072,11457,12466,6704,11935,15350,15046,6632,11421,5869,9584,7248,9750,16172,10801,10271,15763,17017,14645,9866,14845,16274]),(230155,[1039,12448,8644,8087,8385,6971,10277,16070,6996,2914,9672,10796,7070,6492,11130,8426,2765,8997,11596,10611,12597,11102,10723,7582,7043,11722]),(251007,[13270,7929,9815,11122,17117,12723,10859,4424,7637,6731,14331,10881,10004,12307,7346,2355,9145,8248,12537,11042,6577,6054,7306,5485,11585,14177]),(270112,[8210,9748,9810,17335,11242,13127,4154,6126,10568,10193,11814,8090,12907,14074,8899,11752,4623,5781,7960,14144,13929,15645,12229,13776,8207,5769]),(257858,[9120,8200,5212,10701,9125,6313,10987,9626,6362,13369,11681,9185,14553,6972,14019,11948,16480,6068,7772,13715,15729,1857,12854,7681,6232,12097]),(262161,[6584,7962,11497,10849,5593,14380,11550,7564,6980,3048,11081,14162,8360,6392,10917,11890,17352,9813,10257,11033,3007,12815,14190,14057,10796,10032]),(261168,[6220,9419,11000,13714,13129,10359,7607,13631,14115,19883,6035,18682,5663,7221,2245,7876,11067,10109,6418,8312,7546,7788,11567,9972,9155,12435]),(262268,[5591,6926,8720,9936,11009,12157,12106,8460,6211,7679,9429,12356,7783,9240,13564,9157,18286,10691,10645,12505,3089,15640,11263,11980,13979,3866]),(270967,[16229,10673,6451,16945,7200,10012,11683,16203,9284,11375,7679,7438,7593,11710,11820,7371,11174,6196,16168,4428,8676,9455,10765,13989,10432,10018]),(222111,[1839,12603,9047,7539,11208,5086,11264,12851,5448,6665,8480,6735,5701,10486,11501,5928,6782,9112,9715,7312,10772,15123,5949,6526,6611,11828])]
private def n5_3 : LNR := [(275924,[12516,9269,14389,9556,10645,7308,9565,12665,9423,9738,9515,12206,10813,10490,10741,10340,10525,11389,9837,10738,11474,10782,8475,12502,11419,9604]),(246829,[9712,6119,5803,8658,11985,6458,9390,11656,7070,12577,9826,7210,8473,8039,13035,9718,17147,6938,5311,14905,15602,600,13154,8762,8495,10186]),(293364,[10725,6688,8647,5747,9944,11318,13505,11789,15002,11910,14529,4772,9189,12597,9591,8236,11377,16332,10445,10155,14489,16925,15229,8011,13032,13180]),(222059,[2651,11076,7762,9256,10510,3737,9605,13938,4545,4651,10851,8050,7737,6833,9223,9623,4738,10296,11122,6910,11256,12535,8523,7128,7977,11526]),(252302,[14370,8408,11112,8998,13934,10852,11117,3479,10038,7048,13887,12293,9095,9177,5332,4034,7567,6538,15716,12383,9748,6812,6963,7956,11925,13520]),(272035,[6817,8717,11298,17097,12546,10620,7473,8475,11243,10345,12975,7184,8375,17891,8522,13339,5423,6652,8371,15377,12255,12552,12543,12022,8926,4997]),(281985,[15780,13310,7446,14126,6828,12982,12870,16203,9472,10833,7104,6936,11713,10129,10939,9566,10650,2770,15660,5547,11548,10644,12733,12161,11880,12155]),(265920,[15537,16582,7889,12620,7934,7558,8547,6323,10688,7477,4360,14185,5967,13485,14786,12500,8715,16450,10382,11912,9494,9824,13194,2643,7128,9740]),(257761,[17832,15708,6897,11571,8486,9215,8190,3288,6140,8723,7005,13603,7870,10439,10775,13409,8972,16059,7143,9095,10111,12257,12627,6621,6791,8934]),(265844,[5258,7935,9715,11558,5266,12081,11246,6849,8375,6032,9675,14689,10451,6273,13845,11083,16506,9374,12492,14410,3470,14450,11461,12354,12336,8660]),(249946,[14020,8600,9582,8262,14908,12117,11731,3691,8445,6797,12882,12544,9083,9329,5570,3909,6491,7686,14529,12083,9387,6403,6698,8970,14477,11752])]
private def n5_4 : LNR := [(282396,[11154,12608,11370,9313,11489,10190,10957,12391,8352,10934,10593,10933,13352,10624,11637,12485,9437,7309,10055,11208,9506,10864,10326,11291,11114,12904]),(228752,[11326,13360,11132,5418,6243,5001,9877,9983,15438,12058,14837,10075,11843,7346,5857,7068,8150,6418,5504,8199,2270,6460,11685,9807,8058,5339]),(243754,[11261,2859,9717,5450,9623,15104,10942,7154,10430,14495,8203,11272,9799,9685,16944,14785,4933,9000,11018,4174,8927,8767,6744,8983,6093,7392]),(251479,[9666,2872,11695,5407,10358,14377,5552,9206,10027,10412,10738,12148,9805,9551,13572,18509,7724,11201,14021,2997,9055,6317,10010,9092,8690,8477]),(246731,[7944,15807,12055,7807,9900,7656,10239,9460,16919,8358,15991,5617,10680,10712,9921,7964,11553,7528,6058,4056,4594,6194,9927,12949,10986,5856]),(256294,[9858,7454,5410,9342,14193,7015,9750,11743,8654,11650,9659,6766,9284,5310,14886,9037,16652,8951,7676,15876,15984,376,12914,8900,8858,10096]),(221303,[2532,10995,5756,6527,10927,4318,10807,10684,3401,5935,8133,10061,8356,11322,7157,9443,5338,8524,7393,7272,14911,14887,7948,8690,12058,7928]),(276665,[7570,10325,9354,15314,12312,10680,11050,13537,16877,18042,6023,17302,6280,6732,5536,9668,11075,7111,7096,9908,12471,12615,7309,9178,13869,9431]),(257241,[7691,12194,12924,7770,2653,16183,10354,12688,10511,9785,4422,8168,15512,14575,4623,9764,10583,13503,12322,15468,12084,5308,3622,8307,8297,7930]),(279888,[5652,11322,11204,15775,16316,12343,10628,11682,15128,12614,6338,17610,10663,5568,4666,9366,13522,11837,6305,5448,12503,10444,10528,9826,9523,13077])]
private def n5_5 : LNR := [(279063,[11483,10196,10220,9015,11970,8521,10129,13395,9262,11293,10767,12384,11881,10293,12885,11158,9470,12064,9377,12253,10072,9554,8279,12018,12129,8995]),(243198,[8268,14262,14086,8278,6662,7796,11396,8695,15522,9093,14115,8225,13995,9998,10507,6542,8040,8914,5187,6201,6192,5056,12906,7872,12194,3196]),(253005,[9867,5070,12912,3479,11924,13996,7910,6875,12484,11622,7148,9912,10220,8621,14538,16758,6338,8545,14621,3930,11307,10415,9447,9362,7559,8145]),(246070,[9786,4270,10268,5186,12358,14142,6764,8824,10897,14163,7386,8353,9377,9012,13702,18916,7501,6579,11673,4565,5993,9540,9127,6209,10178,11301]),(279860,[5779,11346,10258,16951,14297,14867,5589,8301,9362,10094,14566,7144,10114,16124,8636,11811,5830,9840,7677,13427,12737,10609,13454,16764,6500,7783]),(291381,[12049,5631,8109,6471,6280,10848,11704,13496,13425,9769,16454,9622,9165,14206,6463,12230,11688,13143,9118,8767,13674,14843,15592,6790,15999,15845]),(265335,[17277,17917,10557,11641,7258,10626,8330,4698,8009,9937,7461,11322,2071,9793,12129,12971,9751,17293,7402,9114,13165,9994,11049,9096,7803,8671]),(276056,[7272,10785,10886,14806,15766,11427,8505,12556,16460,11775,7133,17691,9742,7022,5171,8332,14721,9356,6498,4859,15048,10606,7785,9472,9943,12439]),(260811,[6798,13665,13232,6906,4110,15744,11019,12070,10161,10311,5599,7467,12946,14251,4615,10650,13338,12708,12064,14279,10485,7946,2827,9265,8674,9681])]
private def n5_6 : LNR := [(276769,[12623,9856,14179,9717,11604,8721,8926,12598,7550,10646,10465,10855,11786,9932,11437,10926,10649,11126,8299,10769,10674,11033,8688,12007,10873,10830]),(241595,[9258,16282,12857,6028,6929,7539,8137,8873,15829,8633,13995,8050,13065,8544,9871,7394,8827,6672,4927,6582,5340,7194,12087,11295,10892,6495]),(246081,[8869,4134,9994,4917,10994,14102,5607,8808,10610,15011,7923,12887,10636,10741,14462,16287,6970,8628,12878,5118,6116,8655,9272,7565,6148,8749]),(255925,[14524,9173,9934,8166,15517,11467,11911,4962,8285,5951,15073,12122,6939,13026,4849,5990,9187,6741,13695,10565,7998,6851,5743,10198,13596,13462]),(258559,[9621,7228,6308,11499,9152,4251,12857,8155,8900,12294,12237,9603,12772,6167,11165,13348,18113,6694,9297,12795,15768,2845,12193,8193,4942,12162]),(270828,[6642,8083,10474,8879,9931,14433,14893,8387,9757,4953,8809,12513,7826,4850,12280,11048,16218,10032,11172,15650,4083,15526,12995,13258,10395,7741]),(262160,[16996,17861,7453,9721,11230,8019,7020,5881,9611,9295,4385,10935,4797,9696,12898,12243,9859,14902,10053,12870,10607,11252,13155,4688,8584,8149]),(273378,[14296,12107,8140,14666,8636,10998,12477,15824,10135,11008,5710,5646,10360,10431,9475,7380,9860,6689,17165,5405,7598,8715,14594,14512,9255,12296])]
private def n5_7 : LNR := [(279516,[12687,10755,13632,9460,11292,8675,11154,11812,7512,11604,10540,11847,11477,9684,10746,11664,9842,10879,8504,11231,10643,10888,8514,12795,11505,10174]),(242649,[9942,14028,12585,5988,8064,6797,9817,10483,16370,7893,15122,8589,13241,8274,9511,7204,9122,8788,5235,6732,5387,6768,13049,10323,9775,3562]),(221230,[3484,10352,5906,8092,9113,5113,11588,15172,3719,7181,10976,10383,6381,7718,8453,9922,3769,8666,9751,8880,10965,14002,7013,6167,9091,9373]),(282753,[6085,9188,14321,19512,11655,11489,5982,10151,13642,9215,13281,8994,10166,16312,11835,12227,5867,5618,9937,16188,13023,11137,10135,10385,8150,8258]),(275549,[15955,11421,8780,16865,7159,11965,13605,17433,8736,10961,8106,6088,9498,13490,11467,7921,11184,5264,13773,4211,6542,10253,11900,12214,6874,13884]),(265143,[6862,8405,10863,12096,8137,12677,11953,7636,9840,6020,10602,12345,8757,6185,13583,9730,18565,10611,11833,14020,2586,15834,8084,12204,7649,8066]),(258666,[7052,6479,8589,11811,6253,11626,13580,6323,10135,6622,8415,11440,9116,5509,13299,11917,14582,8413,8971,15303,1854,14759,10850,13024,12054,10690])]
private def n5_8 : LNR := [(284192,[11831,11153,12915,10346,12053,7953,12380,10929,9498,11571,10499,11318,12207,9629,11054,12352,8924,11688,9928,10315,10126,11089,9237,13485,9789,11923]),(303687,[9379,8976,9520,7004,8776,12225,8709,14010,12393,12335,18653,9781,10530,14606,13516,6722,14373,16454,12098,10150,12723,14583,12197,6649,13206,14119]),(251722,[15038,8729,13419,9995,15911,13915,14664,3151,6359,7432,13562,10922,8293,11249,6979,3425,8133,7132,11706,11041,8277,6712,7242,5493,9843,13100]),(257170,[7478,13906,8829,5640,6105,16171,12428,11915,8144,11407,4445,7295,14996,13317,2565,11081,11102,14068,11371,14605,11578,5368,3235,11093,10522,8506]),(273892,[16247,11169,5245,13866,8824,11448,12130,15682,10643,11676,5400,8993,10210,12452,11404,4833,10026,5336,16728,5641,10511,10617,12618,14751,10295,7147]),(263950,[17923,15345,7103,13465,9092,6851,7024,9657,11090,5736,7857,10399,5771,10075,10695,15509,10781,15522,9560,11939,9456,10332,10465,2932,9258,10113])]
private def n5_9 : LNR := [(273030,[13629,9028,14073,10004,10107,9708,11172,12032,9791,9746,10540,10489,10189,8091,9976,11434,9424,11565,8249,11224,11939,11383,7985,11975,9275,10002]),(242076,[10303,2597,10726,5289,11824,11317,2654,7765,10232,13785,7964,6614,10739,8655,14776,17552,8070,8666,14131,4594,6324,8662,7543,10469,11427,9398]),(253723,[12002,6712,14801,10786,12582,6912,15380,1526,9280,6442,11509,11459,7345,13360,7424,5438,8247,8032,15477,10596,8881,6018,7104,7750,13339,15321]),(281266,[6641,9850,13692,17780,11129,10133,4215,6318,9306,10430,13656,8670,12457,14284,7922,13172,7177,7101,12703,13382,15363,12813,14551,11914,9754,6853]),(252696,[17314,16197,5095,8820,7905,8119,5514,4477,10833,6472,4266,13931,5670,12961,10601,13158,10631,13053,7177,9413,11573,12546,11544,7315,8700,9411])]
private def n5_10 : LNR := [(284443,[10329,13890,11070,9569,11956,12333,11878,11704,9133,11448,11409,10983,9198,8942,12856,12216,11413,10086,9712,9960,11570,10863,8294,11496,11685,10450]),(286466,[9770,6491,6632,7320,6156,13314,7852,9834,15825,12915,16271,6328,11188,8289,13012,4705,8437,18771,10994,11982,12964,14382,12507,9238,15013,16276]),(218958,[0,12910,7817,7549,11880,4042,10296,11835,2132,8302,9165,5138,7699,8359,9599,7035,4919,11035,11295,6074,10209,15373,8701,8930,6119,12545]),(269389,[15199,9614,7746,18104,5412,10565,12286,15879,7590,10862,8427,8052,10336,8870,11670,4413,9887,9408,18722,4019,10434,8958,12232,13668,11125,5911])]
private def n5_11 : LNR := [(265161,[11522,9591,13386,8937,10112,9361,6854,12329,9357,8632,8172,11566,11499,11019,11920,8231,10003,8899,7980,12418,10901,10086,10368,10441,10654,10923]),(239114,[9989,14927,9731,3296,8115,6525,10605,9414,16390,10185,17203,8046,12028,12467,9380,6757,10444,6768,4144,6179,4287,8051,11491,10045,8170,4477]),(279186,[8356,9952,11424,16788,14422,11036,5414,7628,11224,11398,14200,4417,12506,12399,6919,12669,7164,7688,12663,16389,12961,14492,13125,12207,5520,6225])]
private def n5_12 : LNR := [(268294,[12215,7723,13313,10163,10251,7074,13290,10699,8707,9912,9319,11208,10676,10948,9808,10280,9172,12256,7983,10097,10645,11246,9909,11454,11232,8714]),(250132,[14291,9270,12174,8670,13459,11635,10678,6049,7911,9928,14295,14153,6889,7955,4210,4788,5366,6633,13988,13365,6214,5699,8579,7726,12114,14093])]
private def n5_13 : LNR := [(273623,[11739,9131,12901,10040,11145,6155,9082,11082,8472,11036,10039,10852,11653,12087,10570,10954,10927,10859,9217,10110,9731,10944,8332,12905,12299,11361])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10103 2653835834 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10103 2653835834 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10103 2653835834 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,1,2,3,4,5,6,9,10,11,12,13,15,16]
private def cSh6 : LNN := [[11,0,1,1,0,2,3,6,7,8,9,10,7,11],[0,11,0,1,1,6,2,5,11,7,8,9,8,7],[1,0,11,0,1,5,6,4,10,11,7,8,9,8],[1,1,0,11,0,4,5,3,9,10,11,7,10,9],[0,1,1,0,11,3,4,2,8,9,10,11,11,10],[2,6,5,4,3,11,0,0,2,3,4,5,7,8],[3,2,6,5,4,0,11,1,6,2,3,4,11,7],[6,5,4,3,2,0,1,11,3,4,5,6,8,9],[7,11,10,9,8,2,6,3,11,0,1,1,2,3],[8,7,11,10,9,3,2,4,0,11,0,1,6,2],[9,8,7,11,10,4,3,5,1,0,11,0,5,6],[10,9,8,7,11,5,4,6,1,1,0,11,4,5],[7,8,9,10,11,7,11,8,2,6,5,4,11,0],[11,7,8,9,10,8,7,9,3,2,6,5,0,11]]
private def cU6 : LU1 := [[(6,8,13,20000),(6,8,13,20000),(7,10,13,20000),(7,10,13,20000),(6,8,13,20000),(3,11,12,20000),(3,11,12,20000),(6,8,13,20000),(7,10,13,20000),(7,10,13,20000),(3,11,12,20000),(3,11,12,20000)],[(4,6,7,20000),(3,6,7,20000),(4,6,7,20000),(3,6,7,20000),(4,6,7,20000),(4,6,7,20000),(6,8,12,20000),(6,8,12,20000),(3,6,7,20000),(3,6,7,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(6,8,12,20000),(6,8,12,20000)],[(7,11,12,20000),(7,11,12,20000),(6,9,12,20000),(6,9,12,20000),(7,11,12,20000),(4,8,13,20000),(4,8,13,20000),(7,11,12,20000),(4,8,13,20000),(4,8,13,20000),(6,9,12,20000),(6,9,12,20000)],[(6,7,10,20000),(7,8,13,20000),(7,8,13,20000),(6,7,10,20000),(5,11,12,20000),(5,11,12,20000),(6,7,10,20000),(6,10,12,20000),(6,10,12,20000),(6,7,10,20000),(5,11,12,20000),(5,11,12,20000),(7,8,13,20000),(7,8,13,20000),(6,10,12,20000),(6,10,12,20000)],[(6,7,9,20000),(7,9,13,20000),(7,9,13,20000),(6,7,9,20000),(5,8,13,20000),(5,8,13,20000),(6,7,9,20000),(6,11,12,20000),(6,11,12,20000),(6,7,9,20000),(5,8,13,20000),(5,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(281948,[14415,10861,7090,10785,9616,11146,9021,10793,11884,12323,12165,11261,10033,9984,10182,13358,10703,10780,13445,12112,10271,10706,9789,11090,9509,8626]),(276150,[8668,14951,8726,14620,9511,4701,14359,11332,8317,9238,14156,5316,10637,15565,12220,13737,7580,10016,11974,6311,7215,6865,11437,13544,15304,9850]),(271185,[6327,8790,12427,5578,10324,11386,11455,12845,11184,6190,14915,8270,10199,9761,14311,7219,10819,17129,11175,14662,11707,11338,3578,12977,10810,5809]),(259528,[5302,8826,12752,6597,10598,10371,11255,11978,12379,6414,12603,6471,5918,7368,13610,8591,8433,18020,10649,15411,9449,14033,5817,10512,10378,5793]),(272514,[8081,12663,10089,14061,8920,6559,14272,11638,6195,9194,15767,5533,8354,15238,11959,14626,8263,9108,12622,5581,8884,5666,11433,14157,13092,10559]),(248896,[10133,3893,5003,12919,10597,6840,12738,11737,12879,10037,12382,10637,13682,5966,8189,7319,11561,9015,7151,5272,13092,11092,7077,3928,14163,11594]),(280610,[15657,11626,15429,14296,9953,13567,6495,10214,10435,739,11974,11188,8593,7339,16151,11914,15078,5549,8703,11289,11739,7796,8861,12152,7704,16169]),(282783,[8159,10674,14829,13703,4702,5848,6498,15686,11132,9437,6967,14403,16605,15500,6018,10601,7509,14931,14455,14072,10005,10611,10846,8719,6731,14142]),(286359,[12452,12006,11003,11613,12817,14304,15538,14473,10900,12584,5394,17696,7140,8399,14659,3895,9333,12394,15239,6592,6730,6697,13301,11289,11086,8825]),(273145,[7862,13411,13180,13003,15781,8310,5583,8744,6342,15805,10077,9556,11617,4217,7363,8338,13951,9406,12177,8668,6992,16353,9596,15016,11130,10667]),(275735,[8029,8711,10951,3545,6440,10311,11808,4593,10154,15822,12796,12149,12966,9771,15459,9091,7894,5982,13037,13683,11189,10218,14078,9752,11386,15920]),(296340,[12899,11483,14960,11350,12774,8462,19333,12650,10363,12913,6874,12715,11721,10601,10384,15523,7052,6864,7396,12519,16603,14516,8875,13702,5811,7997]),(305945,[11764,8591,11835,15302,13693,15073,16451,9520,14435,12052,8542,15630,8570,6845,12462,4954,11715,15170,15820,8268,10330,6244,16807,15354,10799,9719]),(274627,[8684,15126,9830,3961,15401,10200,6149,10800,9540,10491,7066,11326,11090,9715,9845,16185,12785,15057,8598,7702,16860,5114,14504,6199,12811,9588])]
private def n6_1 : LNR := [(287009,[15507,12310,8307,10541,8753,10305,10248,10351,9540,11601,11828,12831,9000,10895,10129,12610,10747,12657,11890,12226,10657,12446,10447,11409,9945,9829]),(284133,[8388,14432,7623,13465,9340,5660,16983,13407,9850,10030,14212,4591,9522,15028,13198,15169,10682,11594,9800,5339,6406,7676,12766,14060,13077,11835]),(272643,[6756,7705,12936,6546,11235,10605,11523,12129,11894,8573,11681,6234,8819,10429,15678,8597,12267,17992,11594,15177,9391,12530,4142,12346,10273,5591]),(270368,[6386,9127,12281,5546,11801,9177,10569,12551,13072,6039,13130,8203,8675,10319,15962,8030,10693,17803,11324,14734,10312,12660,4099,12174,8584,7117]),(281163,[4441,12795,13885,14690,2683,7367,10986,13470,10977,8404,6926,13266,14358,12890,6270,10870,12046,13856,15928,10933,12855,12385,13609,6335,6786,12152]),(241275,[13237,3422,4146,12412,11122,6446,10211,11850,13977,9871,14484,9924,10959,6053,7575,6689,9173,8497,5585,7345,11926,11756,8235,2190,13287,10903]),(307555,[12602,11111,12596,12120,9747,18329,7042,11691,13473,15207,9383,4691,9139,16393,11058,6989,9356,11811,10201,7961,17142,16489,9206,12755,15933,15130]),(293334,[9078,9884,12701,5971,14931,9720,4241,12113,11492,10453,10430,14257,10960,10533,11088,16688,11307,14814,8002,9055,15991,7352,18114,10758,14987,8414]),(290807,[12322,10818,11011,10881,13699,15261,16654,13434,10310,9578,8168,16592,9054,7620,11331,4074,8825,11300,17590,7226,10833,6460,13265,12589,12584,9328]),(275973,[7498,14331,10802,11674,15229,8924,4773,12993,7313,13546,13914,9679,13144,4516,6440,6934,13943,7730,10835,11416,7877,14230,12124,17183,9087,9838]),(262389,[6778,8706,9201,2753,5459,11733,12273,7423,7684,15361,10313,10260,8468,8754,16541,10568,9456,5030,12667,13318,10673,10549,15005,8627,8451,16338]),(271100,[8669,14410,11493,11460,15740,10539,6229,9512,6552,14146,14709,8928,16964,4558,6275,8480,12339,9347,11905,8068,7251,13660,10212,14124,5686,9844]),(289745,[15074,11905,12567,11349,14909,15829,16466,13611,12628,11096,8009,12995,9467,8028,11180,3837,6949,14113,15122,7516,6442,6059,15946,9376,9668,9604])]
private def n6_2 : LNR := [(287789,[12992,12575,7151,11487,8319,11785,9956,10803,12153,12140,11474,12360,11285,10594,10614,12313,12081,10942,13030,11444,11400,11418,10902,11899,9329,7343]),(280624,[6528,11638,6785,14176,10610,6617,14293,11544,9512,10687,13666,5399,10878,15074,11905,14773,8076,10974,12746,5814,8071,5634,11018,17438,14847,11921]),(275277,[5750,10986,12720,7340,10066,11646,11502,12014,10771,6408,12099,7324,11344,8491,17853,7576,9721,17982,10610,15342,11110,13149,5373,12148,10386,5566]),(301546,[10358,8648,12039,10994,10025,17642,6868,14720,11021,11538,9746,6398,9241,18085,10318,7304,10417,7035,13016,8331,18141,17126,11822,13276,14401,13036]),(287034,[6866,11731,14323,14138,4429,5479,9436,14651,12250,7735,5771,12713,13278,13646,6727,10673,11617,16017,15709,15036,10203,11556,12282,6145,9037,15586]),(302085,[6555,12896,7225,15766,15792,17438,12844,8842,10032,10961,12414,16598,11092,15132,9037,12209,10021,10409,4518,17831,6391,12332,10107,8665,15084,11894]),(279085,[12282,8238,11930,11334,14348,6356,17023,10457,10841,14567,3241,10317,9458,9834,10588,13915,8061,6448,6577,14594,16288,12156,8639,15798,6269,9526]),(277638,[9894,10927,10858,5826,16511,9778,4006,11864,8356,8705,8525,11980,10341,10067,11950,17322,9057,13646,9910,8789,16526,7635,16692,7978,12195,8300]),(275147,[14205,9611,12882,10614,12018,15064,15412,13119,9505,8986,7310,14703,7291,7126,8905,4044,7010,11088,15842,8520,6902,7144,14476,11561,13279,8530]),(296515,[10614,14701,15530,12015,17264,9028,7824,11417,8870,16110,13273,6958,14010,3630,9250,10050,14575,10147,12985,10774,5632,16070,12811,12542,8938,11497]),(265538,[9244,10508,10437,3156,5489,9666,12492,249,10563,12806,13861,10196,12197,9728,11910,8977,8784,6298,12465,14005,11890,10418,16347,8530,9290,16032]),(268753,[8712,11268,12827,11425,15645,9633,5124,12169,5905,15959,14329,8466,16238,7749,5663,7287,13160,8303,8342,9222,5710,13087,11702,15094,6190,9544])]
private def n6_3 : LNR := [(283099,[13132,12065,6352,10165,8966,10597,8798,10283,10726,9748,10037,13646,10681,10382,11206,12093,10870,10962,11980,11926,11183,12835,10103,13120,11663,9580]),(276160,[6030,13514,8367,13475,10326,6398,15170,11354,9234,7293,14956,5983,7580,13426,10999,16240,7940,8219,15131,4874,9571,9141,12062,13301,14561,11015]),(294317,[7512,11000,8545,15793,14518,17860,12482,10701,4630,11614,11576,14456,8726,15242,9691,12587,11971,10488,5455,18549,7696,10715,9595,5821,14777,12317]),(314948,[14957,13083,11106,10240,12950,18731,8663,14377,14090,12649,12267,5421,7992,17038,9575,7726,9912,11522,12814,7591,17467,15312,10617,11585,11233,16030]),(271413,[12946,13818,15336,14530,8321,12884,6991,11411,15212,5679,8926,11090,9232,5448,15207,11325,15548,5098,6568,10497,8154,4643,5504,11022,10865,15158]),(269637,[7945,9166,12769,3528,4539,10275,10739,4539,8914,17765,13134,12952,11051,10003,15105,9149,6744,6114,12145,12835,10631,10116,13288,9397,10863,15931]),(280744,[11859,9597,14551,11877,12493,6344,16225,11942,10808,13175,4650,11991,9969,12313,9260,11955,7696,4836,5691,13868,16532,13821,10171,14154,7283,7683]),(280633,[9371,9506,13645,6370,14614,10077,3564,12357,11938,10970,9282,13111,10744,10981,11026,17897,10152,12913,8951,7673,14122,6439,17936,7564,12521,6909]),(293092,[13067,8551,11662,13881,13477,16080,15880,11194,12684,11601,6952,16079,9240,6715,12052,4593,7746,14245,15934,7058,8890,5966,14825,13452,11976,9292]),(289604,[12968,11749,13066,10058,11732,9842,20342,12055,13545,11462,5893,8472,13319,9473,8087,16072,8618,5139,5246,15226,14610,13486,10628,13561,7405,7550]),(301874,[11341,7833,12486,3495,8346,9891,14552,5835,8997,15055,13318,10038,15243,9784,16980,11626,11201,8709,14531,15615,11256,10485,13596,10594,13190,17877])]
private def n6_4 : LNR := [(284056,[14230,11425,7160,11594,9111,11059,9212,11352,10704,12132,11611,12081,10326,9409,9872,13157,9425,11726,12363,12996,10468,11046,9191,11918,11078,9410]),(295528,[13817,13484,13970,15650,9319,11599,8090,11211,13479,4818,12261,13084,9815,6973,17755,11135,17060,5437,7783,12922,12374,7077,8353,11428,10362,16272]),(279610,[6408,9545,8141,14331,16050,19638,12430,5533,4659,9294,10045,12717,10805,15639,7993,13427,9770,11923,7177,15817,5868,11158,9695,6020,11891,13636]),(251242,[12202,0,4591,13312,9273,6814,11296,8623,12483,7700,12533,11190,11471,8189,8721,7190,12970,11791,5831,5446,12828,14460,12120,6717,12788,10703]),(275648,[8131,12007,12965,10837,16750,7757,5559,12336,7350,14407,12466,10369,13614,5584,6774,8122,14786,6766,11887,9207,4937,15882,11325,16661,8821,10348]),(272671,[9337,9692,10682,3262,7720,8064,10010,6087,11166,15748,11990,11663,9947,10323,15609,8491,7379,4410,13469,15042,9712,11677,14230,7999,13018,15944]),(286262,[12155,7771,14176,13135,14129,7647,17152,10866,11787,13775,5630,8780,11942,10965,9249,13366,8401,4973,7591,14900,16385,11892,10294,14297,8130,6874]),(290875,[10040,9418,14345,4248,15296,9295,4985,13509,9801,11205,8838,15103,13040,9797,10896,18603,10393,15592,7990,7365,14622,7354,14814,9346,14946,10034]),(278717,[9348,13223,14522,7128,11354,11675,6502,10837,10834,15579,7801,11391,10067,9442,12335,17853,13484,13923,6444,7164,12562,6873,14321,5352,14328,4375]),(289069,[11927,11493,11905,12622,14742,6702,18104,10451,11138,15025,7075,12402,11521,12357,12759,12729,7978,6091,7422,11261,18836,13044,6510,11754,4570,8651])]
private def n6_5 : LNR := [(276754,[15270,9422,8899,10224,9808,11550,8619,8965,10187,11107,10373,9063,12417,11791,10909,11918,10986,11887,12613,12551,10356,10305,9797,9113,8479,10145]),(281055,[11943,12011,11363,16454,8755,4582,11865,7531,11330,13164,14505,5008,6319,15515,11151,14524,6860,14148,9989,6082,4850,8961,11293,16355,13798,12699]),(277561,[11743,10645,9999,13129,10104,4604,13646,12449,7575,10118,16484,5716,5531,19170,11807,13684,10268,9269,12293,6498,6198,5991,14795,14087,11740,10018]),(264192,[11954,5377,6650,12395,12815,5733,13040,12101,13546,10533,14337,14552,13817,8422,11093,8403,9343,8689,7972,3578,13781,14751,5538,2526,11954,11292]),(264283,[12922,15743,16947,12256,10095,11216,7661,8857,13283,4012,8900,11472,6464,7866,10338,11036,15281,5567,8408,10302,11407,5573,5336,8297,9806,15238]),(290104,[6638,13062,8506,14465,16537,15891,11629,5506,10980,7999,10598,14394,9144,15586,6925,12132,9902,10583,8185,17119,7338,13572,11955,6404,12757,12297]),(304358,[10841,9617,11379,10460,8768,20156,7561,14783,16484,12940,11975,6216,12600,13796,7321,9407,8228,6825,11197,10266,15183,13861,10985,14877,16002,12630]),(285325,[11886,7438,9528,14177,13498,16715,15201,11243,13407,13370,6110,13664,9083,5926,11672,4539,8406,16475,13767,8535,8373,3723,13694,14163,9233,11499]),(283582,[11217,11529,13169,8497,15785,9055,7574,14051,7220,11658,10588,9252,15785,7051,9036,9974,16077,11653,7507,7424,3663,17647,13722,15745,6052,12651])]
private def n6_6 : LNR := [(284236,[12561,10281,7923,9069,10229,10453,11933,9430,12096,10510,9447,12806,13422,13417,11124,11685,14099,11231,10803,8922,10237,10930,9750,12411,9267,10200]),(273039,[7598,11715,13536,4997,16070,6779,9810,10990,16035,6056,13171,9562,6482,13186,15301,7334,10772,11829,15045,15261,9244,13715,4175,9631,12806,1939]),(267244,[5537,17030,8312,14665,6706,6927,6745,11624,9856,9585,4609,9419,14898,10065,7074,8167,10892,14779,16132,12669,14620,8873,10024,6729,7757,13550]),(261525,[13131,4193,7394,12525,8801,8333,13827,8129,11555,6606,17128,10118,12322,5390,6046,8264,10222,10873,7423,7881,12927,14585,15003,5430,11996,11423]),(273096,[13091,12537,15410,11577,7054,14432,9977,12493,14698,5884,9124,10435,8362,3929,14385,16949,12833,5129,8168,9296,7067,9742,5864,9877,8435,16348]),(298534,[7584,11234,11382,15938,13071,16230,13843,9142,7292,14333,12519,13566,8188,15844,9157,14200,16149,11787,7713,15478,8558,9230,8773,3931,14388,9004]),(278959,[8151,10394,13098,3511,14667,9216,3056,14143,8421,10769,10933,15407,12628,11611,11364,18146,7583,13363,6178,6513,14643,5395,17614,9798,14210,8147]),(286191,[13209,13062,11946,13853,10199,14842,13482,13893,12000,13687,7905,17039,12661,7481,13085,2323,7204,10419,14453,8522,7830,4456,12932,10900,12996,5812])]
private def n6_7 : LNR := [(269586,[12265,10904,10799,10664,8375,12919,10653,9997,6916,9415,10887,10032,10802,9562,8731,12450,10088,8494,12652,11410,11582,11546,9677,9638,11276,7852]),(313578,[15872,8776,16501,15948,11084,12339,8495,8719,14142,5073,12253,11475,14403,8435,16451,14340,16722,7697,12973,12621,11118,6476,8723,13892,12241,16809]),(297285,[6462,12078,5058,14323,16857,17513,13862,7154,7797,12266,12488,16549,14192,16671,13512,13841,11917,10142,8380,11825,9613,11360,7639,6549,6371,12866]),(289858,[13160,14894,9268,6542,12181,16876,8999,11788,11852,12027,8647,5800,8255,16227,7401,7128,11112,12298,11138,6472,18860,11410,8315,11804,10296,17108]),(275461,[9579,16676,12005,14267,4992,7923,11484,12564,13373,5461,7041,8120,16601,11702,8399,6495,7205,15107,11106,14865,10604,10694,17004,3953,5618,12623]),(293116,[11646,12588,12273,9300,16517,7435,8144,14106,8201,16898,15816,7679,12585,7006,4173,10824,17930,11370,13244,11861,7007,13940,11653,11874,6321,12725]),(260807,[6975,9256,10649,1496,4642,8782,10642,3432,10837,16624,11261,12484,8668,8687,14213,9420,6251,5821,12822,12823,7287,10754,14615,10748,13778,17840])]
private def n6_8 : LNR := [(284586,[14834,13251,9835,8070,8862,10204,11765,10553,11588,10627,11315,12578,10273,11443,7610,12499,12572,10943,11577,11624,9639,11452,9797,10626,11151,9898]),(268962,[10764,13360,9777,13306,9879,5759,14281,8442,9666,8877,11556,3549,9717,16378,12325,12998,8049,10994,9331,4893,5514,6898,13408,14705,13663,10873]),(260511,[4428,6953,13486,5595,9656,12604,12300,9859,11285,7238,13590,8090,9294,13091,13358,7420,15335,13987,11402,13083,10287,10585,5580,11404,8947,1654]),(261961,[6940,7394,15079,6139,11053,12381,10810,4561,11568,5079,13709,9509,8385,11934,11393,7155,9414,17722,11513,11685,12247,13427,4388,13812,8996,5668]),(246546,[14586,4458,3609,11648,10437,6852,11406,13952,11238,7870,12923,10356,12089,5288,10792,5878,9983,12291,4595,5704,11625,13393,9459,2533,12405,11176]),(282462,[14694,14870,16164,15243,8869,12099,6835,12252,11481,3034,12686,10865,8339,5017,16602,12280,12972,5784,5766,13868,11420,7462,7398,11077,9889,15496])]
private def n6_9 : LNR := [(287922,[15525,11848,8976,9724,8847,10191,9624,9502,11549,11312,11428,13289,11099,12111,10029,12239,12289,11655,12148,11212,10173,11748,9789,12376,10680,8559]),(271691,[7487,15912,7954,13774,10225,4500,14017,9678,12880,10711,14126,6208,7418,15245,11340,13024,8099,10265,10219,5231,6773,6412,12564,13965,13602,10062]),(253824,[5045,7557,11332,3719,11998,12313,11183,11875,11570,3865,14070,8978,9765,11370,11412,7784,9375,13767,11222,14325,8848,11691,4727,13572,7350,5111]),(286191,[7070,11109,14568,14506,3842,6116,9455,14911,9875,7989,5702,12189,16983,13738,7904,10155,10788,17011,15515,13340,9817,11515,10939,7184,9364,14606]),(255237,[12591,3757,5601,12757,8405,7352,14129,10626,8836,8146,12168,9401,10908,6860,10548,7532,15958,11200,7187,6217,13091,14443,11565,2905,13655,9399])]
private def n6_10 : LNR := [(282306,[14669,11832,7757,11418,8364,11515,9417,8779,11306,12023,10474,10425,11789,10256,10202,12579,11364,11540,12823,11928,10543,11283,9974,10845,11440,7761]),(273819,[10254,14178,10193,13018,9119,4365,13940,10278,9114,11595,15183,5118,7557,16798,12059,13379,7814,10312,9179,6082,5222,7052,12403,15602,13459,10546]),(318411,[12620,13005,11182,8570,10313,18315,9159,15540,16259,13014,10862,7668,11900,17722,11316,8312,10255,12085,10960,5635,14905,17532,9354,13031,12952,15945]),(279994,[7290,11080,13354,13976,4544,4960,9126,15439,10515,7966,6921,14121,14822,14749,4948,9156,10716,14120,16336,15014,11817,9777,10059,8121,6982,14085])]
private def n6_11 : LNR := [(284839,[13905,9859,7224,10227,11049,9682,9979,9160,13470,10809,9529,10574,10060,12014,10432,12349,13553,11110,12421,12344,10461,11804,12251,11539,9944,9090]),(291894,[5036,12865,5813,15057,15348,16375,12058,7872,7106,11039,11208,16606,8409,15113,8755,13507,11996,10711,6536,17495,6447,12468,8466,6787,15252,13569]),(292108,[11983,12897,12030,10343,7574,18442,6100,12654,14522,16759,9620,5492,8869,15454,7726,7657,9422,10845,10020,7044,14964,15653,8829,10903,13818,12488])]
private def n6_12 : LNR := [(281399,[14607,10903,11405,12246,8541,11303,8659,11263,7938,11480,11741,11480,8074,11061,11622,10564,8563,11087,10865,12879,10962,12212,11273,11700,9990,8981]),(281222,[7954,9411,10218,17131,9434,7689,15218,11129,9646,10546,15285,2797,8468,15223,13462,16274,9553,7993,16319,5449,8413,6667,11600,13511,12476,9356])]
private def n6_13 : LNR := [(285378,[12833,9123,7110,11580,10265,10995,9073,9231,11968,11009,11909,12531,9576,11739,11198,10985,11566,13207,10551,11771,11653,9809,11665,14413,8854,10764])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 67108864 10805 3035448650 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 67108864 10805 3035448650 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 67108864 10805 3035448650 cN6 5 9 = true := by decide
private def leafMasks : List Nat := [1158111,130302,1162715,1174775,1159031,1158141,114303]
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
    if 11367 <= scb && scb <= 11402 then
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
private def lw_1 : List Nat := [311232,257697,312032,84770,963,98594]
private def lw_2 : List Nat := [153697,104032,168610,19232,414754,21123]
private def lw_3 : List Nat := []
private def lw_4 : List Nat := [405632,450497,251682,217632,335522,41251]
private def lw_5 : List Nat := [144097,80995,108832,177826,14432,405538]
private def lw_6 : List Nat := [21508,332933,36133,964,81380,41252,426533,129733]
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [9632,346497,419362,113632,167842]
private def lw_9 : List Nat := [21091]
private def lw_10 : List Nat := [49697,41283,207232,330914,416032,252450]
private def lw_11 : List Nat := [118432,352097,21315,4832,410146,173218]
private def lw_12 : List Nat := [134533,41284,25733,436933,81188,328133,1540,21092]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [445697,415232,247074,61443,208032,336290]
private def lw_15 : List Nat := [316832,248097,93986,1155,306432,89378]
private def lw_16 : List Nat := [41060,1348,21124,81572,124933,30533,432133,337733]
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [212832,410432,456097,326306,41475,257058]
private def lw_19 : List Nat := [238533,61220,228933,61444,233733,61028,61412,224133]
private def lw_20 : List Nat := []
private def lw_21 : List Nat := [327333,431333,80996,35333,21316,139333,1156,41476]
private def lw_22 : List Nat := []
private def lw_23 : List Nat := [305670,13670,4070,409670,108070,206470,117670,310470,212070]
private def lw_24 : List Nat := [316070]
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 16384 21966 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 4096 4713 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2886 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 10437 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 10983 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 10103 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 10805 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    (hclo : 11367 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11402)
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
      11367 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11402 →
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
  have hφ_clo : 11367 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11402 := by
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1422)
    (hclo : 11367 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11402)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1415 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1422) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11367 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11402) = true := by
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
    (hscb_lo : 11367 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11402)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hssq_lo : 1415 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1422 := by rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 11367 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11402 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B3S2T2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Support14H2B3S2T2Proof.solution_aux
