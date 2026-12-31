import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
namespace Support14H2B3S4T1Proof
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
private def cP0 : List Nat := [0,1,3,5,6,7,8,10,11,12,13,14,15,16]
private def cSh0 : LNN := [[11,0,1,2,3,4,5,7,8,9,10,11,7,11],[0,11,1,6,2,3,4,11,7,8,9,10,8,7],[1,1,11,4,5,6,2,9,10,11,7,8,10,9],[2,6,4,11,0,1,1,2,3,4,5,6,7,8],[3,2,5,0,11,0,1,6,2,3,4,5,11,7],[4,3,6,1,0,11,0,5,6,2,3,4,10,11],[5,4,2,1,1,0,11,4,5,6,2,3,9,10],[7,11,9,2,6,5,4,11,0,1,1,0,2,3],[8,7,10,3,2,6,5,0,11,0,1,1,6,2],[9,8,11,4,3,2,6,1,0,11,0,1,5,6],[10,9,7,5,4,3,2,1,1,0,11,0,4,5],[11,10,8,6,5,4,3,0,1,1,0,11,3,4],[7,8,10,7,11,10,9,2,6,5,4,3,11,0],[11,7,9,8,7,11,10,3,2,6,5,4,0,11]]
private def cU0 : LU1 := [[(1,8,9,20000),(1,9,10,20000),(1,9,10,20000),(1,8,9,20000),(3,8,13,20000),(3,8,13,20000),(4,7,13,20000),(4,7,13,20000),(5,11,13,20000),(5,11,13,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(4,7,13,20000),(2,10,12,20000),(2,10,12,20000),(4,7,13,20000),(1,8,9,20000),(1,8,9,20000),(3,8,13,20000),(3,8,13,20000),(1,9,10,20000),(1,9,10,20000),(6,9,12,20000),(2,9,13,20000),(2,9,13,20000),(6,9,12,20000),(6,10,13,20000),(2,10,12,20000),(2,10,12,20000),(6,10,13,20000),(5,11,13,20000),(2,9,13,20000),(2,9,13,20000),(5,11,13,20000)],[(4,7,12,20000),(4,7,12,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(3,8,12,20000),(3,9,13,20000),(3,8,12,20000),(3,9,13,20000),(3,8,12,20000),(2,10,13,20000),(2,10,13,20000),(3,8,12,20000),(3,9,13,20000),(1,9,12,20000),(2,11,12,20000),(2,11,12,20000),(1,9,12,20000),(3,9,13,20000),(6,10,12,20000),(2,10,13,20000),(2,10,13,20000),(6,10,12,20000),(5,11,12,20000),(2,11,12,20000),(2,11,12,20000),(5,11,12,20000),(4,7,12,20000),(4,7,12,20000)],[(6,7,12,20000),(6,8,13,20000),(6,8,13,20000),(6,7,12,20000),(3,10,12,20000),(3,11,13,20000),(3,10,12,20000),(3,11,13,20000),(4,10,13,20000),(4,9,12,20000),(4,10,13,20000),(4,9,12,20000),(5,8,12,20000),(5,9,13,20000),(5,9,13,20000),(5,8,12,20000),(3,10,12,20000),(4,10,13,20000),(4,10,13,20000),(3,10,12,20000),(3,11,13,20000),(3,11,13,20000),(6,7,12,20000),(2,7,13,20000),(6,12,13,20000),(6,12,13,20000),(2,7,13,20000),(6,7,12,20000),(6,8,13,20000),(5,8,12,20000),(6,12,13,20000),(6,12,13,20000),(6,8,13,20000),(5,8,12,20000),(4,9,12,20000),(5,9,13,20000),(5,9,13,20000),(4,9,12,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(23022,[1179,868,1276,947,996,724,891,900,1137,881,1175,952,1310,1142,1258,1080,1221,1110,999,905,1161,910]),(25072,[1714,1405,1094,1772,808,1376,1216,837,1306,1018,1124,895,972,749,1206,427,1415,916,1291,1227,1087,1217]),(19700,[1014,1136,462,930,656,660,793,1163,978,1038,630,1117,885,1606,731,435,1069,868,847,371,947,1364]),(22501,[382,648,1478,971,1175,1459,677,1014,1290,1226,1222,1034,960,1391,1021,706,1140,220,1020,1423,918,1126]),(23614,[553,1065,809,969,907,1126,917,1014,1014,1685,1171,1420,701,482,1600,1418,1561,1207,1193,548,1089,1165]),(22480,[1145,943,1261,1241,767,1539,1167,1147,1169,1003,983,958,1548,694,845,1463,229,731,1015,273,1145,1214]),(22284,[608,1561,1228,791,433,867,929,1121,720,673,1717,857,934,779,462,1127,991,1295,1366,1380,1206,1239]),(23979,[1213,1003,1385,658,1292,1501,1410,1714,837,614,1117,1572,810,1155,1269,567,937,1454,1055,864,918,634]),(23923,[1269,1221,822,1002,1063,1002,1090,1140,1564,930,910,712,417,1633,1374,1854,753,1079,1433,1256,610,789]),(20850,[781,1133,1101,1369,1607,214,1165,1171,1204,640,456,1289,1060,334,811,1025,1081,758,1109,1165,460,917]),(21205,[1629,995,598,645,1504,796,506,915,909,1301,1244,1164,627,613,1023,938,436,699,743,1413,1670,837]),(23923,[1171,960,293,1213,1168,1347,1086,864,614,1016,1315,1542,1788,1353,676,1403,1306,1059,992,1278,755,724]),(23815,[977,1355,1397,903,1437,1635,1060,1669,446,428,718,1321,789,1179,1616,704,1085,1507,773,948,1224,644]),(24888,[946,644,321,1817,1256,1114,1224,1174,602,1049,1478,1404,1598,1465,836,1584,1211,1144,662,1365,1018,976])]
private def n0_1 : LNR := [(22674,[1154,836,1231,1012,902,768,853,858,1065,802,1284,937,1217,1094,1274,1142,1159,1179,957,925,1060,965]),(19381,[920,1149,343,1005,656,604,737,1190,775,1102,751,800,894,1478,975,410,940,949,1121,424,900,1258]),(21577,[744,722,1065,1035,594,1025,1493,397,1164,1347,481,1133,1067,1052,1067,725,523,1669,777,1532,1141,824]),(22528,[437,592,1494,979,1213,1423,739,994,1317,1272,1372,1025,959,1468,1024,753,1082,216,910,1417,751,1091]),(23302,[657,962,1038,1015,1023,1182,980,995,911,1825,1067,1285,459,476,1377,1479,1708,1253,1046,533,1008,1023]),(22204,[979,1139,1383,1297,1016,1557,1063,1007,955,988,790,744,1378,863,919,1616,243,691,790,323,1230,1233]),(23545,[1194,971,303,1336,1023,1417,756,1020,415,1201,1197,1276,1784,1228,755,1354,1134,1134,1219,1451,879,498]),(24264,[986,1109,1278,618,1510,1403,1486,1670,968,548,1172,1491,1118,1208,1176,511,1105,1501,1138,734,909,625]),(24698,[1375,1289,724,920,861,1109,984,1420,1678,840,827,952,395,1594,1541,1798,738,1070,1442,1421,805,915]),(20701,[717,1121,1068,1465,1690,239,1011,1018,1104,509,438,1179,1089,412,883,1141,1038,759,1338,1169,355,958]),(21152,[1411,877,466,352,1590,1004,732,1005,1317,1017,1183,788,864,389,798,908,888,918,737,1221,1693,994]),(26459,[1174,1006,573,1307,1078,984,1171,1516,1834,847,970,1129,578,1787,1432,1855,843,1162,1318,1398,1143,1354]),(24389,[1098,1098,1491,836,1693,1162,1586,1463,955,905,1392,1398,779,1465,919,571,922,1374,1307,455,1266,254])]
private def n0_2 : LNR := [(23035,[1150,904,1227,1094,921,847,691,914,1198,838,1233,1151,1216,1096,1264,1092,1116,1211,996,900,1084,892]),(22896,[1102,1176,1380,1239,761,1599,1104,1246,1064,1120,800,861,1646,745,958,1542,162,678,967,350,1155,1241]),(22858,[473,1494,1326,877,630,825,1097,1136,796,680,1765,821,893,897,283,1265,1005,1377,1286,1321,1256,1355]),(21334,[722,520,1045,1083,526,1073,1448,475,1221,1296,516,1028,965,856,1077,741,542,1794,781,1605,1080,940]),(22068,[315,561,1449,926,1209,1472,656,1007,1093,1216,1313,750,1012,1427,1230,763,1045,278,1052,1465,664,1165]),(21617,[845,1323,1227,1441,1565,280,1004,1269,1179,709,323,1272,1185,327,894,1061,1054,757,1215,1327,517,843]),(21436,[1314,1080,541,536,1666,939,772,1149,1285,1020,1227,708,774,553,951,999,887,845,320,1294,1833,743]),(23733,[1179,890,242,1486,1103,1419,990,1011,472,1134,1100,1473,1617,1379,524,1564,1482,1033,838,1423,925,449]),(24280,[1014,1090,1415,870,1661,1472,1557,1752,553,640,1162,1514,729,1312,1318,544,866,1487,1139,641,1095,449]),(24564,[1390,1155,673,849,1042,1091,1198,1261,1721,867,940,825,433,1592,1299,1827,752,1159,1579,1305,649,957]),(22450,[1607,956,674,432,1976,938,582,524,883,1214,1255,1184,896,626,866,908,560,920,1085,1275,1751,1338]),(20592,[754,1216,1314,1393,1696,213,1101,964,1042,638,319,1133,1007,270,824,1182,1264,810,1084,1115,366,887])]
private def n0_3 : LNR := [(23164,[1242,759,1255,871,928,771,1169,970,887,929,1027,957,1243,1130,1241,1164,1279,947,1086,1023,1160,1126]),(24696,[1616,1456,1005,1661,976,1457,1350,777,1230,1000,1296,550,962,760,1212,514,1444,954,1185,1136,938,1217]),(20872,[1161,985,764,996,997,727,600,1279,845,1227,757,827,951,1530,692,569,1045,1335,753,549,626,1657]),(20353,[1199,885,665,1031,868,691,676,1289,824,1296,760,823,819,1574,566,574,1053,1234,814,502,656,1554]),(22991,[479,758,1480,860,1140,1452,738,1118,1440,1347,1114,981,1039,1407,905,754,1221,293,1031,1449,967,1018]),(24679,[546,1020,837,1251,989,976,955,1242,1040,1798,1323,1349,827,639,1664,1367,1397,1297,1104,653,1229,1176]),(22398,[1257,1046,1477,1295,846,1427,1141,954,1191,1009,902,1186,1179,895,660,1488,381,683,835,209,1274,1063]),(22258,[599,1779,1189,626,534,983,960,878,668,549,1506,1094,874,983,616,1216,997,1175,1158,1291,1173,1410]),(21621,[610,953,967,991,737,961,1542,430,1309,1200,516,989,1178,1104,1152,740,704,1577,696,1340,1157,768]),(23237,[917,817,1343,894,1430,1486,1238,1669,739,440,1076,1171,768,1080,1191,560,1027,1601,1278,749,1158,605]),(23694,[1359,1089,734,977,978,1034,973,1112,1600,804,891,885,363,1605,1402,1818,761,1115,1427,1257,617,893])]
private def n0_4 : LNR := [(23302,[1257,778,1309,946,908,780,1041,961,912,935,1013,968,1255,1155,1237,1157,1285,989,1084,1015,1239,1078]),(24850,[1544,1472,987,1751,1028,1443,1323,738,1166,1006,1245,575,965,800,1208,535,1426,953,1223,1186,995,1281]),(21170,[1279,1099,755,981,916,753,587,1337,810,1355,578,866,870,1566,636,574,1062,1244,876,654,748,1624]),(22693,[542,782,883,1216,837,900,1583,555,1308,1145,709,1159,1197,1164,1236,780,633,1645,662,1433,1264,1060]),(21913,[455,537,1377,946,1097,1470,742,996,1242,1090,1259,1090,870,1310,1016,761,1151,288,875,1404,764,1173]),(24273,[633,1085,846,882,1137,1117,939,841,975,1766,1221,1519,821,628,1560,1371,1452,1245,1389,539,991,1316]),(21833,[1127,998,1307,1215,808,1466,1182,1041,1214,971,875,953,1333,800,736,1453,370,696,876,253,1101,1058]),(23350,[676,1726,1355,841,665,640,1150,1094,854,941,1711,1014,893,1056,411,1226,962,1167,1183,1334,1272,1179]),(22926,[1174,920,353,1438,1053,1393,913,807,495,1080,1035,1457,1433,1379,443,1421,1434,1001,1068,1276,977,376]),(24165,[1086,1084,1532,925,1556,1448,1299,1749,323,859,1080,1235,849,1199,1414,575,764,1476,1212,899,1024,577])]
private def n0_5 : LNR := [(23300,[1269,764,1286,869,957,802,1147,962,945,897,983,976,1245,1105,1179,1156,1330,982,1080,1035,1200,1131]),(25006,[1662,1422,1012,1784,1059,1394,1360,666,1204,968,1335,872,854,823,1132,470,1421,920,1207,1132,980,1329]),(22298,[686,1751,1279,723,491,815,1077,1041,652,765,1621,1047,835,904,641,1293,990,1093,878,1377,1063,1276]),(21812,[727,855,993,953,880,992,1413,156,1109,1274,659,1161,1127,1134,1223,743,447,1604,891,1340,1129,1002]),(22265,[507,631,1485,948,1138,1355,737,988,1366,1278,1334,991,970,1381,963,716,1129,297,976,1337,816,922]),(25119,[671,1132,1043,1020,1010,1125,785,1073,1253,1857,1126,1559,897,540,1360,1348,1566,1403,1322,633,1224,1172]),(23112,[1080,926,1181,1456,837,1348,1378,1315,1210,1039,967,1061,1353,858,861,1498,322,637,753,426,1305,1301]),(21342,[1272,996,393,452,1668,930,772,983,1450,952,1293,691,943,560,872,981,924,935,583,1112,1722,858]),(23479,[1193,916,348,1343,1131,1403,990,872,529,1091,1095,1508,1563,1393,432,1434,1425,1017,1043,1308,885,560])]
private def n0_6 : LNR := [(23152,[1272,744,1375,1009,948,832,970,918,919,891,981,1053,1053,1126,1136,1213,1322,1041,1017,1022,1254,1056]),(23094,[1099,1136,1294,1140,1038,1580,984,903,1090,931,860,1046,1548,857,949,1496,270,787,1054,317,1243,1472]),(22864,[716,1582,1374,779,590,725,1041,1098,865,866,1805,886,1084,902,436,1221,898,1322,1177,1295,1062,1140]),(22103,[624,1205,1114,898,654,1133,1238,370,1298,1152,370,1223,1208,1146,1228,660,762,1620,657,1440,1314,789]),(24133,[334,582,1234,1145,1269,1408,669,1339,1462,1037,1279,1140,1109,1540,1209,813,1082,423,952,1589,1097,1421]),(23066,[569,1116,797,917,839,1108,1058,1013,965,1731,1141,1320,718,472,1539,1406,1622,1110,997,573,901,1154]),(21475,[771,1177,1169,1424,1634,202,1074,1136,1347,572,489,1372,1205,392,866,1102,1076,815,1133,1184,379,956]),(21009,[1537,1020,569,652,1576,700,518,973,1093,1304,1303,1017,703,510,1029,859,538,730,670,1303,1745,660])]
private def n0_7 : LNR := [(23186,[1262,771,1236,898,922,774,1183,999,840,967,974,952,1223,1131,1222,1129,1268,913,1137,1057,1210,1118]),(25345,[1622,1445,1030,1661,1155,1456,1415,774,1241,1031,1329,657,1013,775,1155,538,1442,1005,1127,1205,914,1355]),(21336,[1176,1057,806,955,976,782,599,1410,862,1327,664,698,1032,1514,697,648,1074,1398,761,669,613,1618]),(21459,[1225,1141,888,940,1030,658,679,1402,860,1474,761,731,1059,1522,731,635,1049,1352,582,672,554,1514]),(25188,[1634,1451,1112,1788,1146,1414,1290,679,1137,1083,1304,700,852,853,1170,543,1383,985,1161,1202,1014,1287]),(22101,[441,490,1505,929,1152,1487,689,999,1232,1259,1347,1029,976,1325,976,776,1136,240,885,1422,655,1151]),(24137,[635,1214,896,1038,784,1008,647,1051,1175,1763,1153,1449,898,591,1677,1187,1566,1271,1384,477,1243,1030])]
private def n0_8 : LNR := [(23268,[1329,772,1267,873,848,802,1150,1018,901,1006,963,1014,1129,1118,1189,1136,1282,931,1103,1085,1253,1099]),(25566,[1601,1478,1102,1755,1115,1457,1357,728,1279,1046,1219,678,894,825,1077,583,1447,1018,1275,1235,1028,1369]),(21092,[1213,1035,761,1038,909,688,696,1441,900,1314,658,925,868,1553,615,509,1072,1290,707,613,701,1586]),(20942,[1153,1058,777,1054,1068,662,647,1265,830,1333,693,707,888,1621,624,648,1109,1283,740,512,757,1513]),(21132,[708,612,1049,1041,634,1033,1424,342,1205,1314,631,953,1041,942,1052,671,508,1797,893,1425,1050,807]),(23309,[409,617,1508,841,1232,1582,585,1135,1382,1247,1078,991,1166,1389,993,809,1146,382,1044,1634,852,1287])]
private def n0_9 : LNR := [(23130,[1212,845,1195,814,901,856,1253,1073,862,1041,863,895,1182,1068,1136,1143,1293,858,1139,1104,1275,1122]),(25453,[1689,1503,1084,1711,1045,1452,1345,784,1215,1105,1252,752,929,812,1115,541,1432,987,1175,1287,972,1266]),(21468,[1253,1029,831,998,987,681,671,1404,853,1404,754,760,1054,1557,642,583,1029,1388,785,625,618,1562]),(22216,[546,1645,1301,802,566,797,1019,1016,676,678,1736,841,883,865,463,1292,962,1309,1185,1301,1108,1225]),(20792,[677,722,928,1023,542,1027,1379,286,1147,1136,484,1178,992,1043,1163,648,478,1607,985,1407,1128,812])]
private def n0_10 : LNR := [(23257,[1203,883,1169,839,938,854,1314,1059,803,1096,835,966,1159,1118,1164,1141,1250,830,1179,1086,1240,1131]),(25128,[1622,1535,1036,1719,1103,1356,1406,758,1191,1087,1356,583,987,833,1249,517,1347,934,1122,1186,958,1243]),(22588,[1106,1153,1307,1238,777,1500,1068,1201,1312,1009,756,997,1583,765,727,1441,351,708,828,331,1307,1123]),(22349,[495,1697,1185,851,642,831,852,1075,625,579,1581,693,956,995,496,1220,1019,1289,1309,1317,1418,1224])]
private def n0_11 : LNR := [(23423,[1271,846,1283,887,938,797,1131,1026,884,972,947,935,1226,1156,1259,1184,1301,933,1050,1084,1239,1074]),(23769,[597,1076,951,1061,963,964,956,1135,1031,2080,1271,1126,837,557,1555,1344,1485,1212,1244,494,984,846]),(22907,[1305,1092,1433,1203,597,1653,998,1234,1294,999,722,1134,1489,662,739,1478,409,762,830,407,1190,1277])]
private def n0_12 : LNR := [(22629,[1228,980,976,663,827,921,1329,1139,892,1024,950,979,1236,1037,1214,1021,1100,796,1195,1118,969,1035]),(25005,[1446,1605,1079,1768,1151,1287,1223,694,1151,1033,1265,497,1169,1042,1436,520,1236,882,1137,1133,989,1262])]
private def n0_13 : LNR := [(23017,[1191,960,948,692,825,878,1394,1217,1052,974,1067,1048,1248,971,1174,981,1212,856,1071,1128,1019,1111])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 768 22 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 589824 1040 23795200 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 589824 1040 23795200 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 589824 1040 23795200 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,2,3,5,6,7,8,10,11,12,13,14,15,16]
private def cSh1 : LNN := [[11,1,1,2,3,4,5,7,8,9,10,11,7,11],[1,11,0,5,6,2,3,10,11,7,8,9,9,8],[1,0,11,4,5,6,2,9,10,11,7,8,10,9],[2,5,4,11,0,1,1,2,3,4,5,6,7,8],[3,6,5,0,11,0,1,6,2,3,4,5,11,7],[4,2,6,1,0,11,0,5,6,2,3,4,10,11],[5,3,2,1,1,0,11,4,5,6,2,3,9,10],[7,10,9,2,6,5,4,11,0,1,1,0,2,3],[8,11,10,3,2,6,5,0,11,0,1,1,6,2],[9,7,11,4,3,2,6,1,0,11,0,1,5,6],[10,8,7,5,4,3,2,1,1,0,11,0,4,5],[11,9,8,6,5,4,3,0,1,1,0,11,3,4],[7,9,10,7,11,10,9,2,6,5,4,3,11,0],[11,8,9,8,7,11,10,3,2,6,5,4,0,11]]
private def cU1 : LU1 := [[(3,7,12,20000),(3,8,13,20000),(3,7,12,20000),(3,8,13,20000),(4,7,13,20000),(4,11,12,20000),(4,7,13,20000),(4,11,12,20000),(5,10,12,20000),(5,11,13,20000),(5,11,13,20000),(5,10,12,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(3,7,12,20000),(4,7,13,20000),(1,9,12,20000),(2,10,12,20000),(4,12,13,20000),(4,12,13,20000),(2,10,12,20000),(1,9,12,20000),(3,7,12,20000),(4,7,13,20000),(3,8,13,20000),(1,8,13,20000),(1,8,13,20000),(3,8,13,20000),(6,9,12,20000),(1,9,12,20000),(2,9,13,20000),(1,9,12,20000),(2,9,13,20000),(6,9,12,20000),(5,10,12,20000),(6,10,13,20000),(2,10,12,20000),(2,10,12,20000),(6,10,13,20000),(5,10,12,20000),(4,11,12,20000),(5,11,13,20000),(4,12,13,20000),(1,8,13,20000),(2,9,13,20000),(4,12,13,20000),(2,9,13,20000),(1,8,13,20000),(5,11,13,20000),(4,11,12,20000)],[(2,10,11,20000),(2,10,11,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,7,13,20000),(6,7,13,20000),(6,11,12,20000),(3,10,13,20000),(3,10,13,20000),(4,9,13,20000),(4,9,13,20000),(4,9,13,20000),(4,9,13,20000),(2,10,11,20000),(2,10,11,20000),(3,10,13,20000),(2,11,13,20000),(2,11,13,20000),(3,10,13,20000),(6,11,12,20000),(2,11,13,20000),(2,11,13,20000),(6,11,12,20000),(6,7,13,20000),(6,7,13,20000),(5,8,13,20000),(5,8,13,20000)],[(6,7,12,20000),(6,7,12,20000),(3,10,12,20000),(3,11,13,20000),(3,10,12,20000),(3,11,13,20000),(4,9,12,20000),(4,9,12,20000),(5,8,12,20000),(5,8,12,20000),(3,10,12,20000),(3,10,12,20000),(3,11,13,20000),(3,11,13,20000),(6,7,12,20000),(6,7,12,20000),(5,8,12,20000),(5,8,12,20000),(4,9,12,20000),(4,9,12,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(91190,[3877,4183,5135,3956,5126,3417,5265,4886,4120,3110,3685,3680,3787,4388,3674,4353,4238,4399,4835,3155,4502,3419]),(93461,[2837,5722,3964,2523,4157,3773,4240,4456,6774,5317,4967,5798,5092,4234,4902,3295,4994,4476,660,2561,5633,3086]),(93757,[2869,4142,3703,2471,4527,3972,4632,4180,6417,5311,5324,5884,5069,4374,5203,3705,5438,3929,811,2497,6054,3245]),(87820,[3146,4998,4905,5528,5062,2075,4864,4152,6260,5426,2857,3793,3339,2312,3898,1998,1328,4125,3292,6181,2356,5925]),(93399,[5163,4835,1424,2292,5370,6401,4067,4106,5159,4167,3896,3342,4789,4100,5260,6146,781,4473,5909,2486,3814,5419]),(96612,[3469,3151,3640,5064,2822,4791,6102,6212,2037,5733,2740,4508,4766,1222,4862,5861,5905,5504,3938,3333,4245,6707]),(84570,[3064,4345,4675,5538,3402,6229,1447,4873,3690,6025,4458,1240,2295,2707,5134,3368,4027,3187,4881,3677,4991,1317]),(103055,[6529,4090,5432,5565,3895,2230,4829,3886,2577,7006,4521,3722,5206,7637,5204,5164,2730,2797,4659,4435,6212,4729]),(91528,[5213,5088,7304,2317,2090,4175,2757,3721,3473,1483,4732,5030,3823,2495,4657,5186,2827,4300,3257,6281,6272,5047]),(106580,[3824,4635,3640,6581,6349,5854,3616,3097,5364,2584,4428,2890,5162,5105,3347,3784,6822,4093,5388,5492,7296,7229]),(85338,[3778,2316,2599,2160,5378,1567,2203,2594,3048,5128,3811,6311,2009,3716,4667,3583,6098,3492,6856,5038,4440,4546]),(94332,[6424,6475,1635,4883,4765,5664,6648,4837,2101,3483,5612,5331,2109,4189,2844,3286,4622,3395,3297,6025,3866,2841]),(104499,[4384,3962,5319,6101,2453,3353,4137,6036,4118,6977,4735,6858,5423,7985,2269,5484,2366,3482,5610,4215,5312,3920]),(94032,[5878,5188,3326,5760,5044,5796,5274,2929,1275,2840,5880,6184,1037,6399,4471,3720,4493,6696,2211,4283,1968,3380])]
private def n1_1 : LNR := [(90727,[3653,4708,5211,3338,4739,3857,4393,5176,3811,3129,4517,3197,3623,5141,4217,4435,4447,3697,4307,3737,3434,3960]),(99407,[5579,3140,6716,4786,4539,5560,3594,3902,4454,4489,5214,6340,6409,3382,5141,3253,5333,4298,4869,4149,944,3316]),(82662,[2674,4608,4158,5019,2429,6736,887,4932,3210,5758,3705,2572,3224,3005,4299,2884,3507,2910,4706,4021,5123,2295]),(80807,[4461,2762,2873,5198,3569,3194,3584,3082,5135,3082,2523,3172,5315,3883,1283,7074,4620,3354,2383,4695,2917,2648]),(87687,[3164,3977,4557,5470,4962,2987,5481,5034,6728,4431,3539,4299,2832,2851,3022,1652,1217,4108,3517,5674,2734,5451]),(93861,[5284,4634,1429,2912,5055,6161,3445,4815,5143,3733,4196,4415,4686,4308,4710,6080,783,4756,5984,2243,3615,5474]),(85538,[3186,2616,2417,2167,6079,1949,3757,3127,3235,4575,2807,6178,2800,3303,5370,3768,5515,3245,6743,4704,5005,2992]),(91680,[5952,4813,1424,5361,3848,5494,6393,4043,1511,2820,6191,5307,2437,4988,4031,2658,4559,3777,2854,5420,4050,3749]),(101190,[5065,4109,5560,6051,4480,2147,5098,4456,2708,6538,3931,5373,5718,7432,4171,5113,2076,3022,4759,3317,6532,3534]),(94690,[4995,3690,7041,2421,2561,4498,4532,3891,3851,1795,3599,5031,4099,2751,4695,5012,2647,6084,4114,6282,7263,3838]),(103187,[4077,4879,4587,5895,6896,4919,2520,3462,4811,3049,4609,3465,5367,4929,2072,3308,6349,4572,4928,4809,6696,6988]),(113163,[2900,5999,4616,7161,6887,5825,3587,3319,6126,2947,5278,4159,4667,4792,5407,5322,6688,3894,5202,6324,6207,5856]),(91418,[7555,5396,6369,2932,1897,2405,4223,2175,3761,2030,4471,3104,3862,1609,5532,4667,3577,5406,4483,4549,6065,5350])]
private def n1_2 : LNR := [(90557,[3718,3421,4795,4015,4418,3507,4706,5493,4008,2805,4396,3904,3742,5166,4007,4202,4304,4189,4801,3304,4090,3566]),(95637,[2670,3189,4748,4468,3726,4723,6181,5569,2031,6294,2767,4239,4209,1985,4663,6154,5880,5212,3502,2760,3898,6769]),(85848,[2256,5299,4576,5952,3371,6101,2552,3932,4079,5825,3966,1845,3043,2852,4711,3246,3579,4052,5182,3061,5398,970]),(79443,[4028,2431,2727,5228,3121,2890,3843,1137,4554,3030,3189,2321,4893,4354,3944,6991,4330,4194,2168,4750,2630,2690]),(87374,[2633,4078,5194,5314,5011,2630,5547,4196,6407,4988,3567,3483,2675,3335,4325,2116,1367,2976,3274,5692,2365,6201]),(107030,[3523,4664,4894,5655,6218,5644,3938,2519,5907,3087,4921,3171,3745,5624,3077,4239,6782,5165,5525,5395,6486,6851]),(83488,[2943,4077,2638,1342,5247,2335,2326,2684,2896,5019,3321,6425,2594,3668,3468,3935,5410,3089,6661,5094,3876,4440]),(94517,[5668,6500,2033,4866,5103,5503,7039,3856,1855,3510,6113,5252,1830,4541,3049,3791,4468,4724,2681,5484,4081,2570]),(105200,[5688,4798,5460,5423,3780,2478,4377,4842,3059,7905,5254,4513,4998,7538,3239,5681,2823,3328,4804,4964,5692,4556]),(95041,[5532,4842,7082,2234,2896,4262,3842,4374,3950,2071,3834,4832,4097,2194,4888,5455,2618,4857,3653,6803,6908,3817]),(89057,[5843,3563,1873,3027,4311,1193,2513,3961,4366,5033,4709,5080,2646,2084,4819,3592,6091,3189,7750,4771,4243,4400]),(104243,[5327,4387,4221,5853,8444,5217,2066,4109,4600,2465,2878,3254,6110,5097,3069,3274,6249,5157,4562,5098,6621,6185])]
private def n1_3 : LNR := [(91695,[3423,4697,4125,3612,3732,3745,4471,5210,3758,3156,3890,3262,4940,5368,4581,3668,4398,4871,4739,4392,3517,4140]),(98950,[6069,3183,6415,4467,4372,6288,4989,3296,4685,4304,4145,5510,6188,3702,4829,3216,5311,3314,5823,4232,1498,3114]),(95668,[5455,5179,3699,3331,3760,4300,3548,4822,7114,4908,3032,5422,3461,5643,5474,3212,6156,4637,1331,2428,4791,3965]),(95709,[4972,5550,3340,3257,3008,4050,4248,4473,7279,4880,3323,5731,4201,4960,5421,3083,5888,4692,1547,2620,5295,3891]),(90715,[3391,3404,4263,5691,4777,3066,5501,5393,6293,4890,4162,4453,3220,3190,3607,1812,1605,3893,3775,5760,3133,5436]),(96540,[4808,4726,2285,3256,5272,5989,3626,3705,5157,4163,5444,3919,4070,4805,5564,6412,1325,5020,4981,2814,3413,5786]),(93646,[3583,3054,4766,4189,3736,4631,5521,6213,2140,5536,4060,4201,4206,2168,3375,5425,5623,4980,3344,2184,3929,6782]),(82882,[3876,4947,4091,6169,2292,5150,2050,3943,3191,4975,4201,1770,3198,2247,5036,2690,3950,3495,4935,2985,5271,2420]),(80905,[3979,2147,2937,5008,3281,3420,3690,2710,5065,2914,3219,3084,4900,4290,2023,6796,4648,3475,2352,4952,3101,2914]),(102394,[5857,4273,5507,5710,4407,2350,4371,4888,2350,7199,3551,4841,5074,7589,4703,5471,2660,2793,4763,4402,5778,3857]),(95171,[5278,4019,7953,2138,3418,4032,3925,4723,4023,1640,4484,4995,3394,2688,4825,5697,2838,5153,3554,6052,6802,3540])]
private def n1_4 : LNR := [(91689,[3284,5069,4357,3724,3938,3381,4254,4981,3721,3179,4000,3587,4759,5326,4423,3933,4527,4964,4855,4153,3272,4002]),(97849,[5917,3191,6246,4107,4161,6034,4586,2570,4394,4779,4460,5693,6901,3567,4359,2717,5160,4062,5581,4198,1603,3563]),(95320,[5341,5303,3666,2797,2926,4106,4082,4418,7203,5070,2929,5232,3693,5290,5673,3241,5998,4665,1884,2569,5155,4079]),(82061,[3960,2496,3062,4864,4056,3597,3248,2030,4485,3340,3650,3023,4627,4619,3073,7166,4557,3876,1657,5142,2636,2897]),(85764,[3613,3053,4837,4814,5256,2928,4668,5432,5636,4645,3858,4018,3115,3279,3095,1430,1532,3936,3042,5040,2600,5937]),(93392,[5375,5088,1859,3442,4781,4902,3821,4050,5075,3420,5212,3893,4715,3248,5732,6040,1380,4205,5570,2218,3796,5570]),(94771,[2205,3585,4871,4374,3003,4917,6576,4805,2569,5709,3889,4545,3628,2470,4292,6156,5755,4762,3676,2553,3808,6623]),(85698,[2659,3975,4401,5598,2869,6291,1793,4277,3648,5916,4108,2831,3076,3548,3870,2995,3492,5014,5038,3288,5354,1657]),(95625,[6154,6797,2387,4963,5126,5455,6757,4538,2017,3724,5831,5104,1514,4624,2452,3822,4633,4393,3240,5572,3806,2716]),(100244,[5384,4306,5915,5899,4065,2315,4702,4342,2297,6299,4303,5180,5569,7688,4125,5138,2357,1939,4291,3538,6388,4204])]
private def n1_5 : LNR := [(93107,[3288,5033,4337,4151,4302,3329,4164,5420,3894,3225,4429,3540,5333,5075,4373,3871,4750,4338,4573,4044,3504,4134]),(100595,[5890,3252,5970,3956,4732,6259,5634,3093,4994,5054,4395,5139,6904,3445,4383,3048,5147,4183,5835,4515,2007,2760]),(79487,[2835,4161,4582,4646,3380,5936,1719,4436,2703,5644,3828,2415,3393,3512,2848,2354,3201,3990,4263,2337,5224,2080]),(83877,[5318,2635,2600,5601,3309,2092,3859,2874,5452,3537,4161,2317,4737,3142,3242,6987,4859,3728,3037,4879,3128,2383]),(86644,[2342,3867,5204,4866,3836,3278,5492,3711,5912,4889,4612,3754,2818,3993,3958,2161,1690,2505,2997,5581,2638,6540]),(94588,[4366,3351,1761,4164,4388,6142,3426,5273,5435,2931,5014,5375,4799,4455,5283,5641,1135,3953,5856,2367,4159,5314]),(96461,[3541,2525,4636,4772,3713,4703,5491,5088,1873,5739,4109,4288,3794,2686,5025,5878,5771,6047,3127,2976,3744,6935]),(84050,[2499,3890,3135,2074,5113,1700,2322,2146,2897,4646,4150,6902,1986,3766,4716,4063,5668,3330,6656,4455,3844,4092]),(91750,[6159,5737,1931,4515,4155,5880,7101,5036,1899,2515,5001,5418,1946,4649,2644,3020,4652,3372,3403,5425,4450,2842])]
private def n1_6 : LNR := [(93196,[3255,4883,4193,3842,3867,3496,4317,5359,3810,3379,4312,3491,5015,5176,4839,3982,4557,4913,4697,4520,3423,3870]),(95273,[3988,3972,4549,5356,3084,3865,5621,5041,2110,5143,4075,4124,4344,1444,5082,5561,6038,4523,3726,2595,4012,7020]),(84370,[2191,5049,4655,5635,2336,6199,2113,3648,3729,5569,4604,2782,2643,3451,3565,3099,3674,4515,4937,2909,4955,2112]),(85487,[4162,1588,2802,5361,3125,3310,3831,3757,5746,3296,4121,3496,4666,4300,1910,7005,4659,4115,2932,5391,3456,2458]),(88575,[3314,3541,4990,4902,5758,3316,4205,4410,5491,5040,3908,3764,3081,3474,4193,2173,1721,4327,2397,6012,2535,6023]),(96596,[4740,5137,2383,3702,5524,5786,3213,4695,5499,3473,5385,4686,4414,4061,5245,6656,1520,4091,5453,2320,3399,5214]),(103857,[4010,4886,4632,5751,6140,5459,3718,2916,5336,2892,3892,2525,4249,5974,2683,3819,6715,3954,5848,4782,6395,7281]),(83890,[2498,1743,2599,2432,5377,2032,4057,2468,3214,3828,3626,6680,2894,3916,5352,3149,4984,3474,6710,3855,5461,3541])]
private def n1_7 : LNR := [(91897,[3329,4721,3976,3883,3887,3483,4409,5001,3713,3188,4095,3474,5291,5276,4658,3593,4450,5065,4561,4219,3527,4098]),(98492,[5829,3488,6254,3840,4385,6087,4978,2578,4681,5040,5228,5118,6881,3555,4430,2828,5087,3676,5461,4075,1786,3207]),(95768,[5125,5539,3605,3392,2931,4055,3431,4692,7154,5081,3259,6221,4021,5167,5038,3226,5953,4607,1654,2470,5025,4122]),(96025,[5646,5065,3520,3069,2929,4236,3624,4865,7092,5263,2796,5503,3701,5469,5433,3338,5989,4729,1777,2823,5046,4112]),(98634,[6207,3156,6585,3747,4626,6370,4927,3086,4673,4710,4558,4630,6296,3913,4506,3101,5380,3482,5597,4154,1568,3362]),(87957,[2966,3707,4965,4828,5592,2702,5805,4113,6512,5381,3350,3408,2739,3141,3763,1822,1212,4409,3137,5651,2928,5826]),(93946,[4746,5224,1571,2762,4559,6452,3771,4870,5516,3721,3762,4270,4283,4226,4773,6745,842,3820,6363,2621,3340,5709])]
private def n1_8 : LNR := [(93037,[3593,4655,4215,3519,3734,3510,4472,5061,3819,3577,4276,3176,4941,5306,4430,3837,4514,5463,4793,4548,3586,4012]),(99159,[6046,3437,6530,3721,4404,6023,5002,2835,4929,4799,5091,5073,6503,3591,4369,3066,5297,3466,5827,4179,1759,3212]),(94673,[5387,5237,3995,2595,3555,3782,3767,4829,7185,4898,3510,4999,3775,5233,5374,3407,6160,4074,1516,2231,5113,4051]),(93661,[5125,5313,3856,2713,2709,4174,4301,4484,7222,4734,2969,5140,3332,5443,5115,3178,6036,4050,2087,2234,5226,4220]),(77649,[4754,1921,2740,5448,3613,2323,3796,1587,4476,2597,2987,3050,5226,4039,2069,6361,4423,4364,2276,3748,3100,2751]),(86800,[2654,4372,4661,5754,4991,2521,5205,4789,6199,4877,2924,4534,3640,2786,4176,1461,1142,3924,2893,5616,2253,5428])]
private def n1_9 : LNR := [(92838,[3276,4949,3920,3599,3484,3521,4051,4830,3672,3799,4568,3596,5254,5151,4415,3786,4419,5343,4610,4764,3598,4233]),(98241,[5747,3315,5978,3401,4229,6220,4908,2629,4842,5110,5048,5134,7037,3368,4120,2943,5174,3428,5602,4534,2188,3286]),(95361,[5333,5050,3469,2833,3076,4227,3817,4526,7124,5175,3129,5432,3820,5493,5241,3042,6188,4621,1707,2662,5189,4207]),(83666,[2772,4765,5065,6111,3456,5796,2188,3719,3689,5288,3890,1979,2611,3004,4799,2896,3543,5174,4776,2091,4906,1148]),(82486,[4037,3170,3382,5232,3544,2490,3997,2843,5648,3313,3279,2708,4599,3927,1709,7704,4892,3685,2849,4464,2574,2440])]
private def n1_10 : LNR := [(92809,[3381,4675,3868,3675,3624,3438,4207,5130,3857,3590,4768,3458,5090,5006,4693,3801,4617,5260,4627,4642,3363,4039]),(98494,[6124,3326,6278,3481,4437,6093,5270,3014,4828,5061,4673,4916,6428,3669,4005,3114,5283,3562,5896,4238,1809,2989]),(94670,[3466,3426,4420,4422,3879,4759,5941,6155,1850,5868,2847,4349,4655,1423,4021,5774,5925,5177,3227,2611,3831,6644]),(84443,[2556,5129,4998,5850,2117,6206,1789,4607,3688,5570,3883,2040,2430,3154,4644,3119,3869,3191,5225,3408,4898,2072])]
private def n1_11 : LNR := [(93106,[3343,4949,4096,3835,3712,3573,4401,5141,3885,3345,4360,3406,5049,5185,4661,3827,4503,5177,4651,4617,3424,3966]),(91084,[5061,4478,1773,2735,5190,6470,3841,4157,4633,3043,3615,3749,4939,4597,5141,5858,500,4182,5336,1975,3926,5885]),(95737,[2439,3996,4460,4867,3996,4793,5389,6084,1808,5724,2955,5252,5238,1272,4637,6065,5908,4748,3054,2856,3694,6502])]
private def n1_12 : LNR := [(92801,[3735,3025,3625,3730,3988,4183,4140,4664,3486,3870,5340,3789,4880,4844,4891,3351,4212,5227,3841,4961,4768,4251]),(95851,[4345,3904,5960,2540,5504,5785,5983,2653,5293,5801,6042,3903,6748,3098,4309,3604,4800,3088,4389,3485,2400,2217])]
private def n1_13 : LNR := [(94842,[3835,4088,3400,3710,3570,3869,3570,4721,3952,4793,5737,3778,4850,4597,4302,4166,4381,4725,4248,5756,4082,4712])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 3072 22 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 9437184 4222 392156248 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 9437184 4222 392156248 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 9437184 4222 392156248 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,2,4,5,6,7,8,10,11,12,13,14,15,16]
private def cSh2 : LNN := [[11,1,0,2,3,4,5,7,8,9,10,11,7,11],[1,11,1,5,6,2,3,10,11,7,8,9,9,8],[0,1,11,3,4,5,6,8,9,10,11,7,11,10],[2,5,3,11,0,1,1,2,3,4,5,6,7,8],[3,6,4,0,11,0,1,6,2,3,4,5,11,7],[4,2,5,1,0,11,0,5,6,2,3,4,10,11],[5,3,6,1,1,0,11,4,5,6,2,3,9,10],[7,10,8,2,6,5,4,11,0,1,1,0,2,3],[8,11,9,3,2,6,5,0,11,0,1,1,6,2],[9,7,10,4,3,2,6,1,0,11,0,1,5,6],[10,8,11,5,4,3,2,1,1,0,11,0,4,5],[11,9,7,6,5,4,3,0,1,1,0,11,3,4],[7,9,11,7,11,10,9,2,6,5,4,3,11,0],[11,8,10,8,7,11,10,3,2,6,5,4,0,11]]
private def cU2 : LU1 := [[(2,7,8,20000),(2,8,9,20000),(2,8,9,20000),(2,7,8,20000),(3,7,12,20000),(3,8,13,20000),(3,7,12,20000),(3,8,13,20000),(4,11,12,20000),(4,11,12,20000),(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,9,12,20000),(3,7,12,20000),(1,9,12,20000),(1,9,12,20000),(3,7,12,20000),(2,7,8,20000),(2,7,8,20000),(3,8,13,20000),(1,8,13,20000),(1,8,13,20000),(3,8,13,20000),(2,8,9,20000),(2,8,9,20000),(6,9,12,20000),(1,9,12,20000),(1,9,12,20000),(6,9,12,20000),(5,10,12,20000),(5,10,12,20000),(4,11,12,20000),(1,8,13,20000),(1,8,13,20000),(4,11,12,20000)],[(5,7,12,20000),(5,8,13,20000),(5,8,13,20000),(5,7,12,20000),(6,11,12,20000),(6,7,13,20000),(6,7,13,20000),(6,11,12,20000),(3,9,12,20000),(3,10,13,20000),(3,9,12,20000),(3,10,13,20000),(4,9,13,20000),(4,8,12,20000),(4,9,13,20000),(4,8,12,20000),(3,9,12,20000),(4,9,13,20000),(4,9,13,20000),(3,9,12,20000),(3,10,13,20000),(2,7,13,20000),(2,7,13,20000),(3,10,13,20000),(6,11,12,20000),(2,8,12,20000),(2,8,12,20000),(6,11,12,20000),(5,7,12,20000),(6,7,13,20000),(2,7,13,20000),(2,7,13,20000),(5,7,12,20000),(6,7,13,20000),(5,8,13,20000),(4,8,12,20000),(2,8,12,20000),(2,8,12,20000),(5,8,13,20000),(4,8,12,20000)],[(3,7,13,20000),(3,7,13,20000),(4,11,13,20000),(4,11,13,20000),(5,10,13,20000),(5,10,13,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(4,11,13,20000),(4,11,13,20000),(3,7,13,20000),(3,7,13,20000),(6,8,12,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(40678,[1722,2092,1784,1839,1879,1816,1805,1886,1417,1248,1683,2126,1814,2323,2400,1353,2012,2175,2201,1558,1753,1792]),(38102,[1550,1561,1267,1222,2946,1768,1212,1837,2549,3036,1917,1219,888,2176,668,1428,2661,1718,2232,1418,1859,970]),(47135,[2091,2853,1298,2245,2036,2004,3571,1629,2225,1348,2544,837,2984,2162,1755,2503,3264,1715,2338,1440,2520,1773]),(43392,[2273,2481,2229,1274,1163,1080,2408,887,3015,3303,1966,3140,2655,1660,2731,1286,1835,1572,1580,1190,1794,1870]),(43552,[777,2989,3037,3305,1348,1656,717,1958,2361,2458,1915,1119,2403,2066,2187,2218,1678,2181,2080,2749,1101,1249]),(42664,[1886,1487,1901,2174,797,3661,876,2356,1568,2127,2243,2318,2160,888,1989,2117,3037,1780,1524,1178,2099,2498]),(45800,[1921,794,1639,2691,2315,2114,2947,2100,684,3232,2139,2414,2689,2390,2124,1438,2287,2142,1787,3111,1172,1670]),(42416,[2577,838,1053,2839,1939,2173,1653,1589,2430,1765,2188,1723,1505,2194,2920,2629,154,1499,2492,1822,3228,1206]),(43905,[2670,1980,1701,1829,2973,2040,1850,3117,2931,1508,1656,1415,2376,1594,2292,1393,1121,760,2394,1881,764,3660]),(44646,[1905,2724,2490,1781,3243,2935,1994,1844,2375,1280,1279,2232,2391,1224,1582,876,1539,2131,1042,3050,3389,1340]),(41405,[2251,1823,1500,387,2032,1921,1375,1490,1816,1259,1985,2183,2700,1482,1523,3518,1410,2977,2079,2707,1139,1848]),(46102,[2841,2449,2759,2785,1913,2197,2667,2322,2202,1529,1991,3550,702,2301,824,2526,1884,1759,2146,1675,1354,1726]),(38319,[1929,612,1623,2242,1251,1143,2281,2715,1678,1798,2002,1701,1837,1785,2487,2786,224,897,1776,1412,3360,780]),(48615,[3405,2270,3063,3148,2596,1601,1758,1992,1700,1641,2374,3413,1256,2754,658,2479,2020,2205,2398,1547,2136,2201])]
private def n2_1 : LNR := [(42274,[2006,1620,2128,1721,1840,1978,1983,1877,2199,1109,1492,1962,1971,2385,2252,1584,2005,2409,2364,1618,1998,1773]),(38508,[1450,1357,833,1083,2653,1594,1183,1930,2577,2352,1920,1785,1263,2506,276,1813,2667,1331,1995,1853,2445,1642]),(46762,[2454,452,1907,2414,2443,2376,3163,1760,808,3151,1300,2284,3160,3040,1946,1771,2524,1746,2037,2799,1355,1872]),(42148,[1036,2213,2939,1081,1281,2571,3400,921,1525,2647,1813,962,808,1997,1646,1853,1446,2010,2343,2185,2141,3330]),(43376,[1719,2309,1916,1277,1318,805,2133,878,3154,3138,2142,3442,2632,1702,2828,1401,2131,1755,1382,1261,1893,2160]),(45071,[862,2745,3071,2858,1321,1834,691,2184,2481,2565,2381,1042,2857,3159,1943,2134,1534,2189,2104,2514,1469,1133]),(42799,[2613,2191,2113,280,2630,1541,1151,1304,1152,1399,2259,2355,2642,1158,1886,3930,1530,2841,2230,2606,1085,1903]),(47465,[3005,2570,3167,3311,2289,2046,2356,2229,1690,1616,2318,3805,623,2298,774,2662,1891,1847,2430,1227,1459,1852]),(40307,[2753,862,1045,2824,1455,2067,1897,1069,2023,1566,2620,1646,1311,1805,2639,2624,358,590,2391,2386,3073,1303]),(43734,[1865,2017,1483,2074,2763,1944,1875,3579,2665,1860,1232,1703,2144,1559,2688,1756,1064,815,2258,1804,975,3611]),(46710,[1890,2962,2574,1481,3065,2779,1951,2535,1813,1690,1794,2521,2479,1446,1794,847,1529,2090,1172,3123,3781,1394]),(44859,[2730,3273,1478,2673,2470,2268,1393,1865,1678,2041,566,2166,2124,916,1721,864,1639,3009,1435,3086,3575,1889]),(45682,[2172,1994,1414,2108,2414,2131,1862,3370,3132,1563,2825,1704,2092,1257,2315,1000,1505,1609,2741,2698,361,3415])]
private def n2_2 : LNR := [(41908,[2175,1762,1658,1850,1582,1930,1786,1944,1973,1077,1458,2014,1859,2533,2281,1690,1956,2438,2030,1921,1991,2000]),(45336,[972,2518,3252,3005,1457,1444,646,1857,2464,1954,2167,1358,3023,3049,1785,2355,2050,1611,1874,2731,1743,2021]),(42895,[1617,1501,2197,2059,1290,3800,709,1927,1355,2037,2427,2248,2356,1317,2195,1906,3223,1563,1907,663,2128,2470]),(46644,[1978,425,1544,2700,2626,1968,2757,2106,778,3044,1888,2644,2908,2837,2130,1599,2412,2111,1810,2808,1453,2118]),(43679,[1085,1990,2748,1268,1604,2473,3003,1221,1554,2743,1891,1020,1119,2554,1661,1932,1145,2581,2287,1865,2499,3436]),(42517,[2095,1943,1809,2116,3045,1792,1765,3333,2830,1559,1620,1522,2125,1096,2474,1142,1060,897,2489,1722,671,3412]),(45562,[2212,2707,2649,1785,3279,2937,1841,2135,2282,1521,1570,2146,2475,1067,1568,705,1294,2459,1245,2907,3520,1258]),(43548,[2731,2516,1899,175,2275,2011,1314,1733,1075,1761,2161,2117,2727,1281,1987,3656,1544,2467,2174,2867,1130,1947]),(47810,[2755,2593,2880,2943,2329,1913,2159,2359,1831,1864,2163,3718,761,2318,1027,2676,1872,2399,2447,1400,1565,1838]),(39712,[2192,1395,1154,2916,1708,1754,1681,1031,1556,1751,2766,1820,1139,1330,2731,2282,602,793,2656,2296,2862,1297]),(46713,[2080,2895,2600,2578,2175,2985,2924,2337,2469,1756,1555,3577,472,2352,1701,3011,1741,1770,2092,1763,735,1145]),(39796,[1862,1631,2271,83,1809,1311,1916,2871,843,1633,2279,1907,2904,1171,1678,3361,1092,2616,2114,1905,1493,1046])]
private def n2_3 : LNR := [(42589,[2022,2210,1477,1793,1673,1882,1839,2200,1645,1597,1921,2076,1607,2682,2568,1840,2025,2212,1423,1971,1835,2091]),(47261,[1963,3123,886,2607,2271,1679,3358,2070,1984,1864,2789,1071,2735,1659,1870,2744,2825,1981,2190,1333,2296,1963]),(41093,[1664,1543,1497,1142,2539,1228,1259,2494,2512,2741,1557,1639,570,1756,1638,1957,3396,1563,2488,2329,2258,1323]),(43784,[2093,1538,1683,1170,2586,1521,1152,2844,2609,3146,1944,1508,705,2237,1640,1880,3044,1985,2670,2089,2557,1183]),(39675,[1991,2024,2062,856,778,673,2260,1861,2465,2662,1958,3054,3057,1617,1939,1450,1383,1372,1532,1051,2199,1431]),(44647,[1103,2437,2925,3103,1639,1516,480,1595,2388,1924,2053,1551,2862,3000,1551,2349,2046,1678,1869,2716,1765,2097]),(40907,[1727,1703,1666,2421,945,3781,1011,1816,1606,2358,1518,2101,2005,822,2004,2151,2732,1886,1618,981,1948,2107]),(44741,[1530,415,1582,2797,2413,1961,2885,2039,1283,2490,2107,2527,2570,1919,2049,1274,2491,2468,2016,3185,948,1792]),(42922,[1281,1754,2502,1551,1163,1958,2917,1456,1808,2269,1766,1267,1083,1970,1216,1859,1434,2685,2155,2337,2789,3702]),(41685,[2556,572,1230,2696,1813,2226,1751,1259,2510,1624,2774,1551,1377,1857,2948,2599,408,1259,2345,2089,3009,1232]),(43420,[2435,1934,1880,2069,3080,1787,1672,3214,2647,1620,1069,1498,2389,1382,2595,1483,985,1227,2489,1450,997,3518])]
private def n2_4 : LNR := [(41199,[2066,2076,1753,1848,1867,1838,1888,2040,1629,1543,1993,1786,1528,2505,2413,1746,1953,2186,1031,1810,1766,1934]),(47111,[2127,3139,804,2611,2017,1798,3351,2203,2158,1711,2558,1000,2794,1695,1775,2578,2703,2275,2158,1373,2483,1800]),(43090,[1856,1543,1528,1102,2492,1468,1373,2656,2720,2850,1459,1585,633,2296,1611,2290,3329,1760,2364,2333,2572,1270]),(43353,[984,1957,2514,1214,1712,2347,2731,1383,1661,2601,2069,1383,1278,2385,1519,1773,1146,2769,2530,1731,2419,3247]),(42471,[2544,2585,1676,1566,974,990,2010,915,2690,3030,1492,3151,2596,1676,2405,1069,1912,1870,1799,1428,2052,2041]),(43413,[899,2407,2702,2838,1120,1813,947,2125,2766,1959,2534,1182,2630,2644,1486,2059,1687,2021,1988,2900,1236,1470]),(42121,[2242,1107,2135,2165,924,3202,941,2206,1517,1875,2451,1964,2277,875,1679,1970,3041,1844,1580,1157,2272,2697]),(43050,[1587,320,1887,2505,2254,1748,3006,2438,764,2573,1353,2355,2886,2126,1897,1746,2110,2059,1823,2676,1397,1540]),(46698,[3051,2330,3110,2733,1905,1963,2502,2495,1947,1378,2172,3450,990,2672,772,2298,1828,1974,2584,1311,1625,1608]),(40281,[2328,1121,1324,2735,1780,2016,1735,988,1808,1642,2526,1739,1205,1759,2799,2320,593,922,2671,2133,3004,1133])]
private def n2_5 : LNR := [(41094,[1966,2072,1897,1828,1836,1721,1846,1952,1511,1259,2003,1821,1513,2413,2574,1593,2120,2194,1467,1813,1745,1950]),(46989,[1956,3134,913,2605,2133,1804,3336,2069,2082,1648,2519,1096,2682,1708,1874,2667,2842,2239,2123,1309,2529,1721]),(43232,[2117,856,1381,2843,2509,2061,2548,1566,647,3014,1066,2251,2738,2332,1737,1371,2331,2240,1944,2620,1228,1832]),(44110,[931,1693,2224,1302,980,2257,2959,1792,1953,2195,2063,1684,1195,2278,1377,1733,1371,2964,2736,2415,2534,3474]),(42372,[2581,1879,2266,1399,1232,673,2007,954,3014,2655,2323,2825,2793,1570,2204,884,1983,2126,1829,1129,1978,2068]),(41977,[835,2326,3247,2990,1125,1139,1002,2102,2176,1882,1912,1174,2725,2310,1638,2402,1706,1580,1888,2540,1815,1463]),(41677,[1822,1196,2041,2027,988,3923,1206,2124,2027,1941,1966,1953,2163,1040,2002,2236,2762,1855,1299,1044,1953,2109]),(43001,[2405,2160,1782,217,2605,1846,1114,1387,1138,1460,2085,2356,2838,1577,1922,3664,1463,2678,2580,2409,1400,1915]),(45661,[2479,2630,2755,2903,2043,1946,2405,2468,1922,1778,1959,3721,719,2249,848,2525,1708,2076,2290,1300,1238,1699])]
private def n2_6 : LNR := [(41832,[1874,2129,1826,1921,1881,1649,1791,2147,1590,1300,1994,1942,1483,2257,2681,1584,2131,2320,1578,1927,1731,2096]),(43787,[1903,1378,1695,1974,888,3701,896,2298,1714,1686,2686,2463,2397,1380,1685,1813,3096,1865,2183,1434,2130,2522]),(43369,[1500,765,1653,2472,2546,2554,3013,1616,1025,2618,1343,2398,2544,2423,2070,1590,2433,1946,1935,2733,836,1356]),(42091,[885,1686,2737,1131,1192,2028,3006,2187,1274,2473,1786,1392,1397,2228,1551,2012,887,2497,2426,1544,2830,2942]),(41237,[2073,2225,1943,1333,926,902,2443,1025,3021,2748,1550,3093,2449,1338,2479,1242,2017,1728,1594,1435,1795,1878]),(42463,[1289,2906,2658,3250,1242,1438,591,1835,2112,2299,1338,1109,2720,2534,1486,2152,1843,1854,1856,2614,1620,1717]),(46270,[2150,2439,2759,1811,3170,2742,2054,2259,2202,1211,1773,2295,2438,1147,1634,634,1587,2209,1260,3213,3757,1526]),(41895,[2434,2345,1772,141,2208,1771,1478,1445,1008,1576,2033,2243,2582,1221,1955,3695,1572,2086,2174,2925,1236,1995])]
private def n2_7 : LNR := [(40594,[1906,2033,1712,1950,1942,1632,1750,2009,1510,1685,2447,1835,1406,2162,2214,1641,1970,2047,1052,1923,1779,1989]),(48390,[1785,2957,1081,2790,2453,1799,3383,1942,2271,1908,2515,1184,2658,1564,2162,2951,2887,2151,1932,1449,2430,2138]),(42122,[2008,1598,1728,1118,2155,1327,1541,2673,2575,2763,1347,1366,681,1834,1728,2060,3322,1562,2489,2529,2467,1251]),(44611,[2215,1542,1902,986,2360,1447,1521,2840,2732,2680,1527,1413,769,2227,2181,2158,3478,1903,2576,2484,2441,1229]),(48079,[1598,3028,1046,2715,2313,1645,3350,2139,2154,1699,2559,1346,2674,1815,2114,2841,2973,2382,2124,1215,2523,1826]),(44398,[2205,2146,2316,1306,1240,970,2231,1075,3189,3205,2215,3321,2837,1691,2760,1188,1995,1744,1430,1356,1932,2046]),(44421,[1264,2324,3092,2946,1011,1517,1111,1930,2638,1747,1842,1202,2947,2982,1513,2494,1968,1407,1681,3167,1774,1864])]
private def n2_8 : LNR := [(40977,[1926,2092,1718,1894,1886,1663,1877,2149,1617,1752,2244,1863,1411,2175,2210,1755,1949,2092,891,2005,1744,2064]),(47684,[1741,2901,971,2578,2421,1657,3306,2058,2187,1736,2808,1259,2753,1629,1858,2820,2866,2218,2051,1354,2552,1960]),(42864,[2193,1384,1850,1015,2635,1491,1327,2674,2778,2918,1579,1176,773,2279,1576,2099,3214,1992,2504,1952,2319,1136]),(43375,[2173,1441,1967,1178,2565,1338,1424,2556,2647,2893,1579,1309,668,2068,1987,2089,3290,1790,2600,2151,2467,1195]),(43634,[770,2229,2443,1146,1500,2486,2666,1275,1466,2688,2030,1417,1066,2497,1596,1735,1181,2698,2788,1945,2538,3474]),(42365,[1910,2290,1880,1307,1276,1122,2070,975,3254,3154,1985,3337,2663,1807,2498,1182,1777,1676,1583,983,1836,1800])]
private def n2_9 : LNR := [(41023,[2027,2067,1671,1931,1866,1662,1819,2064,1556,1653,2151,1836,1452,2292,2277,1715,2021,2164,971,1936,1789,2103]),(47982,[1958,2814,1185,2655,2575,1584,3304,2060,2222,1652,2556,1161,2809,1808,1892,2921,2866,2281,1996,1111,2581,1991]),(43121,[2044,1470,1996,1231,2603,1213,1400,2457,2533,2625,1333,1409,686,2049,1967,2169,3458,1657,2610,2279,2523,1409]),(43660,[2036,651,2037,2568,2637,2067,2937,1800,568,3051,2035,1913,2723,2081,1961,1034,2384,2182,2212,2628,817,1338]),(45063,[1239,2039,2735,1168,1347,2628,3079,1509,1701,2807,1926,1151,1173,2455,1816,1917,1182,2614,2420,2087,2593,3477])]
private def n2_10 : LNR := [(39928,[1852,1991,1721,1842,1899,1717,1820,1886,1573,1290,1869,1836,1517,2525,2225,1608,2034,2103,1287,1649,1742,1942]),(47224,[1990,2981,1069,2589,2412,1809,3282,2116,2161,1466,2473,1014,2871,1809,1903,2515,2770,2325,2375,1043,2481,1770]),(43873,[1648,1329,2466,2239,1082,3677,1098,1993,1651,1876,2092,2209,2036,823,2780,2381,3298,1811,1695,1069,2210,2410]),(44449,[1910,409,1545,2767,2516,1911,2857,1963,850,3040,1398,2418,2854,2498,1879,1582,2377,2168,1853,2714,1140,1800])]
private def n2_11 : LNR := [(40613,[2121,1991,1760,1869,1911,1626,1791,1961,1552,1400,2125,1782,1556,2380,2287,1554,2039,2240,1190,1775,1725,1978]),(43399,[1216,2908,2941,2942,669,1723,906,2092,2406,2122,2246,915,2650,2698,1746,1849,1831,1887,2295,2852,1275,1230]),(43650,[1763,1307,2451,2129,1088,3613,992,2117,1576,1832,1968,2238,2228,1069,2529,2364,3224,1748,1649,959,2312,2494])]
private def n2_12 : LNR := [(40132,[2291,2069,1836,1781,2045,2079,1896,1606,1792,1787,1890,1484,1848,2309,1631,1864,1904,1547,1005,1668,1684,2116]),(43742,[1113,2559,938,2776,2544,1339,3057,1602,2450,1006,2031,1405,2557,1522,1526,2522,2897,2482,2317,1023,2169,1907])]
private def n2_13 : LNR := [(39977,[2229,2164,2009,1685,1967,1975,2126,1766,1533,1521,2154,1534,1737,2226,1875,1374,2087,1573,1284,1736,1638,1784])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 22 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 2359296 1965 84946950 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 2359296 1965 84946950 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 2359296 1965 84946950 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,3,4,5,6,7,8,9,11,12,13,15,20]
private def cSh3 : LNN := [[11,0,1,0,2,3,4,5,6,8,9,10,7,2],[0,11,1,1,6,2,3,4,5,7,8,9,8,3],[1,1,11,0,4,5,6,2,3,10,11,7,10,5],[0,1,0,11,3,4,5,6,2,9,10,11,11,6],[2,6,4,3,11,0,1,1,0,3,4,5,7,7],[3,2,5,4,0,11,0,1,1,2,3,4,11,8],[4,3,6,5,1,0,11,0,1,6,2,3,10,9],[5,4,2,6,1,1,0,11,0,5,6,2,9,10],[6,5,3,2,0,1,1,0,11,4,5,6,8,11],[8,7,10,9,3,2,6,5,4,11,0,1,6,11],[9,8,11,10,4,3,2,6,5,0,11,0,5,10],[10,9,7,11,5,4,3,2,6,1,0,11,4,9],[7,8,10,11,7,11,10,9,8,6,5,4,11,2],[2,3,5,6,7,8,9,10,11,11,10,9,2,11]]
private def cU3 : LU1 := [[(1,9,10,20000),(1,9,10,20000),(2,9,11,20000),(2,9,11,20000),(4,12,13,20000),(4,12,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(8,9,12,20000),(8,9,12,20000),(4,12,13,20000),(1,9,12,20000),(2,11,12,20000),(2,11,12,20000),(1,9,12,20000),(4,12,13,20000),(1,9,10,20000),(1,9,10,20000),(8,9,12,20000),(1,9,12,20000),(1,9,12,20000),(8,9,12,20000),(7,10,12,20000),(7,10,12,20000),(2,9,11,20000),(2,9,11,20000),(6,11,12,20000),(2,11,12,20000),(2,11,12,20000),(6,11,12,20000)],[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(4,9,13,20000),(5,10,13,20000),(6,11,13,20000),(4,9,13,20000),(6,11,13,20000),(5,10,13,20000),(7,11,12,20000),(7,11,12,20000),(8,10,12,20000),(8,10,12,20000),(4,9,12,20000),(4,9,12,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(4,9,12,20000),(4,9,12,20000),(4,9,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(5,10,13,20000),(3,9,11,20000),(3,9,11,20000),(6,11,13,20000),(7,11,12,20000),(7,11,12,20000),(6,11,13,20000)],[(3,10,11,20000),(3,10,11,20000),(4,11,12,20000),(4,11,12,20000),(4,11,13,20000),(4,11,13,20000),(4,11,12,20000),(4,11,13,20000),(4,11,13,20000),(4,11,12,20000),(3,10,11,20000),(3,10,11,20000)],[(5,11,12,20000),(5,11,12,20000),(9,11,13,20000),(9,11,13,20000),(5,11,12,20000),(9,11,13,20000),(9,11,13,20000),(5,11,12,20000)],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(48664,[1924,2125,1678,2369,1841,1688,2082,1511,1683,1813,2075,2075,2334,1842,1576,1743,1884,2212,2230,2170,1785,1493,1395,1470,1462,2204]),(43878,[2062,1476,1433,165,1647,1739,849,1387,1664,1789,1523,1263,1397,2043,1395,2123,2971,2378,1663,2165,1562,1392,1647,2767,902,2476]),(43193,[783,2544,2576,1891,767,1759,1757,1969,2717,1967,1489,1236,1161,1845,1187,2001,985,1873,1703,2399,1260,1719,650,1954,2334,667]),(43664,[2441,1273,1666,0,1468,1418,1302,1460,2109,1263,1991,1070,1106,1836,1465,2314,3094,2540,1739,2085,1707,1271,1814,2041,965,2226]),(49947,[751,2813,2074,1090,2357,2221,964,1767,1416,2398,1939,1913,2647,1445,2384,925,1819,2837,1797,1300,2161,1447,2418,1648,3189,2227]),(53480,[1441,1823,562,2006,2417,2425,2788,2600,2389,1602,1903,1907,687,1480,1811,2488,1374,2785,2427,2611,1916,2509,2316,2329,2256,2628]),(49252,[1696,1718,1479,1943,2738,1930,1798,2133,2110,2982,2605,1534,1448,2580,2540,2559,2183,692,1266,2487,1802,1253,1857,372,2037,1510]),(51840,[3253,2075,1995,2240,3314,1880,1409,1179,2800,1756,1962,1455,2150,1682,1838,1567,1293,1358,2327,1644,2983,1701,1493,3081,2128,1277]),(47934,[1852,1784,2005,2156,2004,1055,2327,2164,1372,1554,602,1410,2189,2210,3296,1275,2079,1965,2893,1941,1026,2060,2889,1994,1087,745]),(51068,[1533,763,1809,2718,1199,1614,2427,1893,2279,2318,2292,1808,3147,313,2312,2688,3115,1431,1197,1797,1826,1975,1591,2995,2422,1606]),(49670,[2812,2482,1663,1414,597,1143,2242,2750,1082,3127,2032,2980,1204,2079,1954,901,1897,837,2222,1325,2626,2118,1600,2185,2045,2353]),(47376,[1052,1586,3089,1458,2637,1760,2512,1275,2522,2030,699,2993,1985,1668,1383,1857,1530,1356,1252,665,1823,2666,2145,1605,769,3059]),(45207,[2015,122,1111,2340,1124,2149,1443,1634,1062,1802,1607,2069,2363,3392,1156,2606,740,2257,1859,854,2314,1867,2231,1411,2539,1140]),(48488,[1030,2424,1797,685,1980,2341,1505,1504,1518,1763,3019,2316,2764,1441,2576,621,975,2706,882,2047,1655,1462,2823,1853,2811,1990])]
private def n3_1 : LNR := [(47320,[1977,1964,1507,2439,1881,1805,1986,1158,1732,1626,1726,1897,2024,1782,1928,1739,2093,2082,2075,1903,1679,1793,1172,1353,1859,2140]),(43406,[854,1909,2907,1700,1246,1769,1590,2209,2059,1323,1455,2278,1126,1763,1262,1793,1075,1878,1529,2986,1547,1921,521,1882,2271,553]),(46041,[662,2420,3061,1845,1064,2093,1958,1553,2191,1807,1541,2069,783,2179,1307,2286,1628,2289,1572,2244,2019,2160,778,2024,2205,303]),(48225,[2434,1974,2014,1850,1664,1086,2243,2013,1704,1930,787,1070,2149,2019,3080,1875,1650,2054,3115,1746,410,2086,2990,1948,1570,764]),(48566,[1218,2228,2108,899,2344,2513,1077,2178,1783,2319,2329,2190,2150,1044,2796,1212,1631,2949,1779,797,1955,1044,1908,1150,2952,2013]),(52645,[1597,1836,1188,2205,1879,1658,2250,2603,1927,1765,2215,1381,1012,1261,2066,2233,811,2842,2570,3086,3027,2574,2342,1843,1588,2886]),(48472,[1357,1626,1435,1684,2754,1644,1816,2110,2440,2897,2884,1054,1863,2736,1771,2234,2269,314,1904,2499,1534,1565,2070,405,1965,1642]),(50379,[3197,2057,1735,2081,3420,1708,1835,1298,3059,1170,2268,2254,2052,1515,1375,1329,1625,1528,1708,1622,2749,1473,2079,2735,1746,761]),(47180,[2277,593,1267,1514,831,2403,2497,1517,1205,1901,1538,2021,2819,3477,1678,2389,458,1988,1526,1245,2843,1120,2120,1712,2546,1695]),(50131,[1331,782,2104,3007,944,1469,2128,2091,2414,2407,2077,1197,2890,388,2054,1958,3031,1431,1293,2021,1948,1280,2225,3085,2342,2234]),(50607,[2998,2012,1576,1942,848,1569,1573,2125,1568,3165,2312,2975,942,2234,1507,150,2370,1107,2555,1382,1525,2996,1995,2301,2685,2195]),(51965,[1533,1075,1664,2324,1407,1361,2771,2992,1668,2139,2339,1965,3455,475,1802,2736,3089,1857,1604,1891,2333,2171,1445,2575,1852,1442]),(54591,[1100,1894,638,2167,2575,2115,2376,2732,2344,1512,1432,1973,597,1744,1874,2520,1514,2954,2330,2942,2429,2651,2497,2219,2321,3141])]
private def n3_2 : LNR := [(47701,[1965,2149,1543,2231,1815,2314,2395,1427,1499,1673,1765,1993,2002,1453,1424,1697,2278,1937,2099,1988,1594,1758,1627,1580,1629,1866]),(44311,[2220,1403,1355,650,1479,1922,570,1136,2001,1883,2107,1730,937,1991,1773,2291,2837,2305,1487,2033,1547,1278,1692,2727,671,2286]),(48934,[1793,1690,1642,1590,3052,1592,2069,1903,1956,2761,2935,1188,1410,2648,2353,2222,2199,898,1349,2344,1620,1925,1601,307,2248,1639]),(48332,[2946,2171,1344,2229,3324,1926,1255,1820,2009,1284,1663,1837,1852,1461,1631,1620,1312,1256,1622,1651,3302,1670,1577,2759,1915,896]),(48161,[2301,1983,1859,1968,1962,1346,2412,1996,1450,2024,945,1638,1832,2178,3372,1436,1536,2163,2078,1998,614,1855,2913,2300,1345,657]),(48899,[949,2596,1955,1143,2238,2115,838,1808,1859,1854,2280,2324,2626,1005,2297,1314,1831,2964,1934,1142,1872,1487,2310,1162,3109,1887]),(54195,[1426,1465,1040,2133,2399,2298,2515,2577,2498,1763,1688,1623,777,1835,2089,1837,1295,2970,2584,2722,2433,2350,2195,2159,2184,3340]),(45271,[984,1377,2685,1620,2317,1874,1899,1403,2313,1998,544,2617,1874,1462,2053,1595,1590,939,1173,1077,2178,2812,1872,1345,670,3000]),(52796,[2166,3053,2593,2271,1545,1960,1718,2423,1664,112,2450,1280,2455,2952,2522,2568,2223,1471,1934,1366,1614,2308,1584,1978,1941,2645]),(45308,[1871,358,773,1562,1050,2021,2511,1382,1367,1681,1646,1933,3101,3486,1340,2083,737,2002,1483,1291,2358,1252,1808,1897,2493,1822]),(47356,[1647,2169,2693,1664,2276,1714,2400,1222,2494,2723,828,2162,1894,1331,1646,2738,1028,1327,1133,580,1847,2323,2104,1622,895,2896]),(49206,[3171,2206,1477,1997,2864,2235,1001,1874,2760,1622,2047,1323,2483,1313,1420,1386,918,1049,2637,1744,2971,2030,1585,2610,1510,973])]
private def n3_3 : LNR := [(47981,[2048,2357,1641,2209,1611,2129,2258,1292,1527,1862,1832,1868,1757,1437,1756,1886,2005,1606,2308,2040,1966,1397,1669,1535,1841,2144]),(52961,[1507,1431,926,2540,2136,1847,2002,2553,2361,1700,2057,1962,1149,1413,1966,2280,1053,3249,2413,3027,2452,2846,2206,1629,1666,2590]),(49005,[1252,1732,1340,1783,2884,2189,1618,1869,1677,2825,2557,994,1816,2804,2054,2155,2276,631,1349,2759,1687,2130,2209,685,2306,1424]),(47731,[2762,1931,1481,2341,3382,1928,1279,1568,2919,1131,2223,1738,1866,1428,1483,919,1336,1187,1988,1403,2532,1755,1578,2737,1756,1080]),(47582,[1995,1944,1582,2274,1918,1140,2213,1643,1556,1921,910,1796,2095,2256,3373,1298,1774,2375,2537,1927,730,1833,2751,2025,1069,647]),(46385,[1021,2405,1858,1004,2146,2062,894,1898,1602,2027,2331,1816,2418,1050,2482,935,1560,2962,1753,866,1857,1317,2005,1093,3056,1967]),(48049,[2257,2027,2062,1955,1217,237,1472,2058,840,2475,2706,2244,1327,2136,1072,787,1843,1308,2421,1405,1790,3057,1836,2552,2487,2478]),(48858,[2014,2064,2552,1908,3029,1580,2354,1483,2066,2802,658,2448,2300,1548,1919,2502,1296,1835,781,1030,1210,2407,1339,1559,1170,3004]),(55177,[2338,3201,2240,2095,1376,2779,1780,2775,2133,261,2381,1482,2548,3151,2812,2195,2370,1771,1806,1443,1294,2436,1541,2156,1937,2876]),(51236,[2531,2736,2707,2941,1314,1726,1375,3064,2616,394,2173,1646,2024,2873,1654,1878,2256,1699,1101,1686,1945,1420,2206,1050,1622,2599]),(45695,[2199,1718,2092,2024,1794,905,2663,2590,1023,2044,898,1494,1775,2152,3349,1216,1410,2251,2074,2021,1255,1017,2421,1841,689,780])]
private def n3_4 : LNR := [(48833,[2011,2146,2098,1966,1945,2253,2350,1400,1339,1708,2019,1959,2052,1504,1468,1919,1997,1848,2375,2209,1729,1559,1709,1574,1610,2086]),(45472,[2644,1477,1271,369,1426,1602,512,1189,1935,1922,1803,1721,1569,1984,1730,2610,2898,2565,1699,2237,1619,1675,1428,2264,1185,2138]),(46424,[964,2264,3017,1805,1208,1778,1992,2016,2237,1997,1493,1600,1185,2174,1452,1896,1503,2282,1659,2626,2142,1828,281,2168,2292,565]),(47542,[974,2194,3055,1665,1148,2011,1973,2107,2669,1869,1600,2156,1250,2314,1280,1733,1553,2112,1871,2678,1671,1897,639,2225,2306,592]),(45127,[2416,1643,1178,472,1486,1492,617,1218,1517,1871,1515,2053,1327,1949,1884,2836,2775,2368,1431,2414,1798,1436,1601,2428,1262,2140]),(55901,[1629,1879,971,2266,2329,1934,2522,2726,2300,2104,1925,2076,1098,1627,1968,2658,1053,3183,2291,2949,2361,2636,2198,2240,2084,2894]),(50426,[1436,1610,1812,1642,2949,1555,2016,1957,2410,2442,2331,1661,1578,2821,2045,2185,2692,392,1689,2774,1878,1472,2444,553,2411,1671]),(48184,[2985,2592,1379,1782,2977,2104,1337,1895,2604,1562,1655,1415,2106,1141,1312,1910,917,799,2090,1551,3055,1657,1963,2930,1541,925]),(45085,[1702,507,1169,1268,700,2222,2442,1131,1429,1297,2113,2035,2970,3066,1794,1532,376,1664,1376,1848,2450,1513,2346,1837,2339,1959]),(45660,[1919,379,1131,1843,1191,2198,2470,1430,1401,1520,1266,1541,2707,3296,907,2184,1229,2104,1823,1000,2522,1625,2122,1494,2660,1698])]
private def n3_5 : LNR := [(49619,[2119,2086,1887,2208,1956,2327,2150,1447,1573,1899,1781,2200,2224,1782,1539,1635,2067,1893,2355,2284,1746,1473,1549,1537,1721,2181]),(45424,[2500,1515,1380,333,1388,1749,573,1210,2121,1858,1475,1493,1309,2051,1876,2075,3024,2358,1854,2297,2103,1651,1716,2272,903,2340]),(43984,[799,2238,2927,1653,969,1764,1811,2209,2700,1748,1302,1841,1248,1876,1326,1639,1332,1755,1801,2640,1722,1810,414,1830,1895,735]),(45742,[722,2383,2847,1725,1388,1655,2074,1831,2497,1863,1343,1565,1492,2477,1003,1548,1447,2327,1439,2619,1469,1864,461,2456,2365,882]),(49294,[888,2914,1871,920,1964,2461,1598,2543,1899,2730,2239,1403,2424,1144,2114,1278,2075,2945,2068,631,2564,1010,2193,1407,2186,1825]),(52393,[1547,1585,1149,1977,2259,1437,2408,2833,2524,1141,2038,2022,893,1236,1890,2056,1119,2916,2527,3144,2188,2432,2401,1700,1982,2989]),(48738,[1402,2221,1483,2029,2581,1084,1545,2059,2558,2364,2463,1592,1855,2815,1336,2549,2415,605,1166,2698,1554,1185,2917,285,2247,1730]),(56629,[2317,2958,2668,2606,1524,2634,2127,2382,1798,449,2831,1823,1988,3269,3084,2446,2546,2128,1240,1380,2039,2350,1608,2266,1716,2452]),(51558,[1514,482,2298,2965,1187,1796,2119,2109,2379,2275,1961,1562,2778,432,2408,2329,3032,1272,1579,2046,1808,1495,2007,2912,2751,2062])]
private def n3_6 : LNR := [(47845,[1868,2123,1681,2042,1928,2051,2432,1310,1369,1564,1859,2287,2102,1682,1611,1714,2117,1841,2087,2225,1829,1573,1584,1533,1507,1926]),(44505,[2836,1373,1682,358,1318,1281,391,1409,1889,1551,1560,1787,1544,1716,1732,2603,2711,2369,1607,2517,1665,1492,1744,1957,1219,2194]),(46338,[989,2160,2646,1906,1088,2081,1877,1917,3067,1810,1414,1951,1419,2199,1390,1542,1476,2382,1716,2567,1211,2303,238,1926,2268,795]),(46573,[2378,1340,2186,2164,2082,927,2746,1985,1754,1872,941,1172,1438,2103,2596,837,2213,2753,1965,1645,916,1844,3119,1689,1306,602]),(48194,[655,2678,2022,934,2080,1923,871,1949,1421,1742,1982,2413,2567,792,2457,1705,1958,2665,2156,969,2472,1807,2610,966,2855,1545]),(53702,[1147,1927,597,2814,2654,1482,2041,2669,2139,1909,1651,1485,1048,1829,1510,2552,1125,3338,2567,2633,2145,2381,2072,2445,2186,3356]),(49250,[1465,1294,3102,1465,2734,2834,1966,1859,2132,2657,1228,2921,1941,1615,1535,2137,1170,1353,1054,1210,1377,2813,2113,1886,635,2754]),(52890,[2710,2230,1887,1833,868,1330,1996,2174,1471,3237,2186,3047,1253,2294,1537,769,2444,1096,2687,1566,2032,2873,2119,2207,2655,2389])]
private def n3_7 : LNR := [(48459,[2053,2191,1976,2273,1945,2316,2115,1438,1225,1721,1915,1983,1931,1573,1329,2068,1971,1881,2266,2129,1649,1592,1755,1553,1676,1935]),(46324,[2672,1538,1589,316,1582,1841,447,1645,1699,1884,1683,1791,1515,1969,1928,2299,2949,2440,1644,2546,1718,1464,1653,2336,952,2224]),(47807,[3176,2206,1509,1908,3088,2109,1172,1454,2561,1321,1724,1496,1689,1189,1798,1578,1184,984,2182,1372,2824,2157,1651,2528,2120,827]),(48290,[1939,1528,1943,2477,1914,1386,2027,2458,1393,2390,1181,1578,1817,2397,2953,1941,1547,2493,2769,1405,953,1624,2756,1967,878,576]),(49107,[815,2704,1699,708,2185,2059,1921,2447,1670,2045,2543,1819,2945,873,2207,888,2361,3005,1501,1052,2582,1756,2114,1247,2398,1563]),(49132,[2634,1980,1646,1655,1219,1175,2175,2581,1065,2772,2258,3235,753,2105,1812,747,2001,1036,2530,1157,1733,1865,1440,2351,2573,2634]),(48303,[1341,2220,2373,1616,2178,1423,2441,913,2469,2853,1646,2488,2181,1705,1785,2672,1159,1674,1110,732,1649,2465,1742,2097,561,2810])]
private def n3_8 : LNR := [(48113,[2151,1913,2199,2035,1982,2153,2269,1538,1291,1520,1850,1869,1900,1484,1504,2119,1948,1909,2339,2060,1737,1548,1556,1361,1876,2002]),(48794,[1186,1274,1578,1978,3154,1407,1501,2121,2161,2703,2733,1410,1601,2943,1685,2527,2405,887,1827,2187,1373,1755,1947,488,2322,1641]),(49064,[2858,1903,1256,1846,3253,1875,1957,2200,2583,1042,2109,2372,2311,1292,1586,1546,1815,1348,1735,1529,2963,1782,1469,2543,1404,487]),(52572,[2550,2122,2455,2385,1922,1045,2051,1849,1665,2343,411,1783,2184,2338,2836,1997,1932,2715,2590,2153,1474,2079,3353,1860,1811,669]),(51029,[1543,590,2275,2935,982,1715,1973,2276,2212,2530,2314,1476,2732,355,2439,2534,2750,1202,1525,2094,1875,1335,1808,3003,2491,2065]),(54464,[2126,2911,2612,2817,1211,2442,1625,2274,2120,540,2680,1494,2243,3115,2776,1969,2631,1968,1498,1294,2460,2302,1675,1843,1327,2511])]
private def n3_9 : LNR := [(50490,[2141,1958,2511,1917,2015,2602,2131,1763,1187,1939,2025,1862,1930,1700,1506,1925,2063,1781,2030,2360,1886,1904,2021,1771,1714,1848]),(45092,[2675,1629,1275,478,1476,1650,649,1252,1794,1722,1550,1841,1309,1955,1727,2537,3108,2458,1716,2164,1638,1099,1671,2235,1193,2291]),(41518,[833,2162,2360,1903,1192,1957,1866,2488,1964,1528,982,1902,1034,1795,1499,1350,1224,1923,1125,2572,1433,1566,185,1881,2110,684]),(49242,[1540,2045,1698,1862,1977,1135,2356,1944,1647,1581,831,1494,2554,2444,3040,1551,1985,1799,3155,2380,772,1971,3002,2702,906,871]),(51019,[2755,2941,2014,2304,879,2395,1652,2703,2393,143,2252,1413,2214,2309,2458,2482,1896,1575,1693,1225,998,2387,1985,1211,2057,2685])]
private def n3_10 : LNR := [(48179,[2046,1873,2158,2139,1959,2679,1956,1812,1213,1818,1914,1875,1700,1518,1238,1780,1896,1727,2123,2048,1611,1657,2023,1682,1798,1936]),(46227,[2354,1581,1688,521,1556,1856,1078,966,1440,1537,1946,2126,764,1889,2149,3062,2882,2535,1309,2169,1861,1710,1865,2593,1021,1769]),(50457,[3379,1883,1539,2065,3323,1932,1722,1274,3224,1233,2288,1841,1867,1582,1479,1238,1542,1490,2212,1364,2479,1629,1709,3025,2095,1043]),(46149,[1389,1289,2447,2009,2716,1943,1607,1675,2230,2407,968,2797,2143,1785,1986,1909,945,1504,799,1074,1242,2382,1421,1829,675,2978])]
private def n3_11 : LNR := [(48322,[2072,1384,2453,1915,1837,2291,1747,2336,1344,1858,2141,1687,1853,1502,1506,2041,1710,1828,2275,1920,1702,1617,2037,1574,1713,1979]),(47621,[1477,1860,1222,1741,2814,2003,1802,1469,2441,3108,2957,1408,1385,2681,2612,2571,2126,542,1641,2460,1417,1197,1400,148,1720,1419]),(48431,[2575,1897,1875,1714,1416,476,2277,1745,706,2502,2742,2068,1106,1837,1944,752,2028,1238,2289,1560,2389,3460,1455,1843,2381,2156])]
private def n3_12 : LNR := [(46456,[1814,2099,1599,2214,1683,2214,1883,1394,1434,1673,1762,1566,1616,1457,1583,1479,2175,1584,1634,1948,1836,2444,2123,1609,1930,1703]),(48124,[1052,2898,1966,1148,2631,1852,1053,2247,1431,2097,1858,1396,2608,1422,1739,874,1895,3189,1528,943,1757,986,2201,1905,3256,2192])]
private def n3_13 : LNR := [(46613,[1559,1915,1891,2383,1945,2185,1694,1551,1313,1647,2240,2111,1351,1615,1492,2048,1859,1723,2175,1649,1567,1543,2044,1818,1678,1617])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 2359296 1870 90919400 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 2359296 1870 90919400 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 2359296 1870 90919400 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,4,5,6,7,8,9,11,12,13,15,20]
private def cSh4 : LNN := [[11,0,1,0,2,3,4,5,6,8,9,10,7,2],[0,11,0,1,6,2,3,4,5,7,8,9,8,3],[1,0,11,1,5,6,2,3,4,11,7,8,9,4],[0,1,1,11,3,4,5,6,2,9,10,11,11,6],[2,6,5,3,11,0,1,1,0,3,4,5,7,7],[3,2,6,4,0,11,0,1,1,2,3,4,11,8],[4,3,2,5,1,0,11,0,1,6,2,3,10,9],[5,4,3,6,1,1,0,11,0,5,6,2,9,10],[6,5,4,2,0,1,1,0,11,4,5,6,8,11],[8,7,11,9,3,2,6,5,4,11,0,1,6,11],[9,8,7,10,4,3,2,6,5,0,11,0,5,10],[10,9,8,11,5,4,3,2,6,1,0,11,4,9],[7,8,9,11,7,11,10,9,8,6,5,4,11,2],[2,3,4,6,7,8,9,10,11,11,10,9,2,11]]
private def cU4 : LU1 := [[(3,10,11,20000),(3,10,11,20000),(2,9,11,20000),(2,9,11,20000),(4,12,13,20000),(4,12,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(8,9,12,20000),(8,9,12,20000),(4,12,13,20000),(1,9,12,20000),(2,10,12,20000),(2,10,12,20000),(1,9,12,20000),(4,12,13,20000),(2,9,11,20000),(2,9,11,20000),(8,9,12,20000),(1,9,12,20000),(1,9,12,20000),(8,9,12,20000),(7,10,12,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(3,10,11,20000),(3,10,11,20000),(6,11,12,20000),(6,11,12,20000)],[(2,9,10,20000),(2,9,10,20000),(3,9,11,20000),(3,9,11,20000),(4,9,13,20000),(5,10,13,20000),(6,11,13,20000),(4,9,13,20000),(6,11,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(4,9,12,20000),(4,9,12,20000),(2,9,10,20000),(2,9,10,20000),(4,9,13,20000),(4,9,12,20000),(4,9,12,20000),(4,9,13,20000),(5,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(5,10,13,20000),(3,9,11,20000),(3,9,11,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000)],[(3,9,11,20000),(3,9,11,20000),(4,10,13,20000),(4,10,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,13,20000),(3,9,11,20000),(3,9,11,20000)],[(6,10,12,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(6,10,12,20000)],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(57891,[2103,2543,2876,2710,1988,2430,1341,1645,2333,2110,2055,1997,2703,2321,1882,3219,1986,1874,2481,2216,1957,2402,2168,2171,2112,2268]),(57522,[2765,3912,1120,2245,3904,3311,1880,2361,2340,1966,2883,1005,2128,979,2626,1084,2567,1080,2128,2083,581,2516,2817,1956,2816,2469]),(55871,[2788,1293,766,1948,2200,683,1829,2854,291,2854,2545,2206,2082,3402,3295,3279,1754,1367,2060,2724,1471,3096,1945,2349,2893,1897]),(60667,[2168,4339,1855,2460,3847,3225,2046,2683,1893,2413,1844,1534,1400,603,3257,1294,2232,1436,2602,2510,1322,3240,3059,2279,2400,2726]),(53707,[2439,2833,1520,2281,1649,1770,2247,1104,841,2759,988,2580,3249,2459,975,710,1456,3054,1766,1682,2618,1309,3757,3212,1707,2742]),(63880,[1747,1751,1817,3812,3165,2432,2745,3123,3130,2630,1670,3130,2406,3019,1130,2158,3062,2817,1350,1272,1993,3613,1632,1919,2538,3819]),(61717,[2530,3884,2782,615,2066,3015,2146,3669,2621,2065,1817,3021,2783,3091,3200,2803,1680,2046,1206,1308,4093,1511,1713,2017,2179,1856]),(55252,[1241,1445,2192,1059,1851,3307,3355,1752,1488,1807,2416,2767,871,2394,849,2567,2258,824,3145,2912,2841,1624,2582,1484,3239,2982]),(52519,[3265,1624,1371,1410,2698,1508,1130,1966,2988,2104,1110,2448,1300,716,1653,2569,3159,3861,3237,2015,2352,1973,1590,1345,2186,941]),(53438,[2086,1070,3701,2649,1481,2561,2420,3138,1000,2919,3150,888,1658,754,2803,2662,2944,2890,256,2015,2033,1104,2568,1364,1141,2183]),(61582,[2392,2307,3810,2817,3003,1559,3344,1912,1339,184,2060,2890,3449,2024,2588,1512,2701,3124,2345,3685,1958,1594,544,3327,3341,1773]),(70326,[3405,3200,2359,3158,2558,1826,2932,1122,2871,2758,3791,1496,1226,3688,2606,2635,2745,3750,2933,3454,3620,2092,2825,2135,2180,2961]),(59558,[2364,864,1451,1699,1265,2308,1888,2911,3889,2626,2984,2049,3704,1176,2518,1408,1324,1545,2743,4074,3040,3001,1734,2678,1062,3253]),(54957,[1665,3095,1290,1363,766,2162,1837,1777,1222,3086,2449,2881,3058,2469,1156,1064,1950,3530,2242,1318,977,1535,3320,4492,1608,2645])]
private def n4_1 : LNR := [(57910,[1804,2671,2337,2540,1578,2563,1735,2197,2130,1359,2181,1674,2507,2649,2346,2862,2175,2642,2789,2016,1956,2601,2009,2291,2140,2158]),(57335,[2255,4211,1688,2660,3451,3806,2082,2888,1960,2181,2076,1922,1434,806,3136,808,1356,917,2263,2224,1424,2972,2591,1970,2411,1843]),(53297,[2245,1647,704,2362,2975,190,2258,2188,494,2329,1812,2529,2060,3027,3531,3443,2069,1169,1857,2961,1684,2473,1397,1903,1972,2018]),(52766,[3572,1570,1584,1415,2555,1082,1764,2040,3667,1707,1420,2916,1389,778,1239,2866,2316,3215,3178,1592,1707,2528,2516,1514,1887,749]),(51558,[1394,2737,1332,2086,2053,1565,1954,1274,889,2817,1324,1718,2392,2154,967,959,2024,3188,1718,1224,3283,1435,3185,3883,1601,2402]),(63053,[2092,1799,2736,3677,3568,3030,2122,3047,2927,2631,952,3496,2190,3309,868,2267,2252,2880,1368,2052,1660,3083,1348,1720,1872,4107]),(63689,[2485,3734,2247,755,2309,2662,2462,3109,3280,2399,2024,2915,3683,3016,3051,3306,2474,1759,1281,1539,3400,752,2203,1800,2871,2173]),(55804,[1710,1513,1911,1009,1156,3719,2822,2254,1081,1748,2571,3148,899,2537,1088,2269,2467,946,3392,3258,2551,1290,2475,1737,3336,2917]),(59291,[2157,1743,1406,1172,1030,2211,1839,2549,3705,3024,2646,2150,3551,1501,2855,1409,2116,2031,2837,4490,2219,2549,1442,2702,416,3541]),(59449,[3321,970,3578,3341,1030,3376,3155,3162,1076,3386,3190,1605,2721,1346,2311,3280,2750,2863,1069,2138,1394,1218,3506,1649,797,1217]),(62753,[2837,2296,4111,2582,2593,1505,2557,2435,1855,1405,2439,2898,3212,2067,1570,1592,1774,2570,1836,3791,1873,2239,1605,3821,4284,1006]),(53918,[1964,744,3199,2559,1451,2579,2572,2754,1189,2313,3908,954,2077,561,2191,2792,2732,2689,37,1669,2574,2439,2806,1067,1790,2308]),(64947,[1299,1656,1835,3913,3228,2608,2905,4076,2979,2832,2140,3483,2090,3176,801,1859,1939,2988,1774,1207,2511,4345,1500,2048,2342,3413])]
private def n4_2 : LNR := [(56220,[2032,2307,2853,2835,1848,2108,1403,2286,2473,1860,1455,1486,2322,2585,2066,2673,2036,1861,2528,2066,2132,2213,2308,1969,2140,2375]),(56784,[3086,1614,822,2285,2201,1101,2469,2324,538,2538,1793,3044,2143,3505,3456,3602,1564,1650,1871,3160,1109,2782,2256,1748,2178,1945]),(56126,[1496,1735,2053,740,1884,3644,3181,1564,1772,1104,2643,2240,993,2770,310,2865,2789,1033,2707,3231,2950,2176,2745,1909,2928,2664]),(54584,[2851,1763,1489,1393,3117,1917,1272,2016,2981,2135,1453,3019,1456,789,1662,2935,2594,4031,3625,2005,1957,1878,1824,1246,2087,1089]),(55606,[1902,2678,1637,1995,1948,1563,2111,865,827,2948,1399,2453,3635,1904,893,1542,1861,3164,1820,1526,2973,1964,3919,3258,1916,2905]),(64585,[1678,1636,1493,3765,2698,3161,2621,3293,2975,3056,1663,3130,1987,3174,1502,2093,3141,3169,1355,1631,1700,3034,1500,2477,2899,3754]),(62990,[3125,3436,2941,457,2472,2725,2399,3293,3100,2842,1868,3096,3047,2999,3042,3137,1837,1691,1398,1185,3391,1047,1767,2258,2185,2252]),(62411,[2412,912,3290,2132,2645,3203,2931,920,3022,2517,1970,2364,2704,3841,3783,892,3046,2236,2655,1816,1862,2957,3242,2632,1702,725]),(59351,[1908,1915,1415,1422,471,1954,1914,3067,3490,2493,3244,2184,3959,1360,2577,1350,2170,2008,3304,3808,2143,3123,1465,2471,504,3632]),(55056,[2474,903,3505,2602,1682,2640,2085,2766,1458,2166,3993,1401,1687,594,2800,2787,2495,2985,104,1674,1864,1830,2917,1681,1581,2382]),(61549,[2048,2111,3357,2999,2495,1558,3057,3087,2044,451,2023,2507,3144,1886,2189,1450,2084,2883,1771,3852,2372,1552,1310,3812,4109,1398]),(61958,[2689,4165,2398,439,1542,1367,2425,3382,3478,3189,1982,2636,2884,2820,2677,2755,2964,1569,749,1607,3527,1782,2296,1367,3346,1923])]
private def n4_3 : LNR := [(55947,[2167,2432,2484,2969,1309,2350,1243,2203,2327,1758,1800,1782,1975,2405,2240,2661,2166,2014,2423,1840,2111,2243,2032,2484,2273,2256]),(63967,[1610,1838,1803,3753,3184,2580,2493,3450,3350,3141,2115,3427,2330,3372,706,2101,2628,2589,1407,1534,1485,2846,1798,2143,2863,3421]),(62616,[2562,3513,2670,603,2018,2797,2860,3415,2981,2125,1775,3205,2521,2705,3307,3134,1810,2106,1287,845,3860,2050,1937,2414,2126,1990]),(54949,[1611,1710,2442,567,1639,3429,2905,2070,1315,1595,2429,2646,804,2649,580,2517,2921,1019,3058,2877,2431,1596,2557,1761,2897,2924]),(55038,[2340,1529,1002,1775,3237,2298,1485,1706,3504,2306,1617,2671,1393,673,1704,3167,2526,3756,2961,2383,2390,1832,1923,2148,2159,553]),(53645,[2331,2342,1250,1846,1559,1640,2387,1095,704,3031,1478,2142,3463,1798,1095,1372,1740,3135,1989,921,2849,1902,3578,3313,1934,2751]),(58347,[3111,2076,3765,2427,2137,1423,2925,1491,2067,1099,2076,2933,2484,1406,1893,1349,1484,2729,967,3597,1987,2548,1114,3612,3974,1673]),(67261,[3510,3758,2635,2924,2651,1261,2792,1028,2791,2312,3873,1146,923,3880,2167,2344,2260,3803,2973,2986,3587,2478,2628,1734,1614,3203]),(59324,[1588,1054,3142,2093,2888,2901,1752,737,2695,2387,2169,2546,2670,3488,3793,646,4050,1757,2356,1772,2203,2679,2651,2284,1839,1184]),(60803,[1382,789,3341,1603,3231,2237,1610,1400,2992,1931,2943,2595,2504,3498,3685,1298,2795,1836,2883,1106,1857,3000,3708,2822,2530,1227]),(54746,[3052,1479,962,1636,2797,2371,1345,2065,2962,2669,2036,2527,2089,952,1927,2769,2416,4142,3691,1591,1828,1302,1273,755,3274,836])]
private def n4_4 : LNR := [(56606,[2084,2358,2154,3023,1387,2515,1714,1855,2320,1937,2108,1993,2492,2175,2387,2827,2257,1842,2776,1596,2087,1841,1772,2304,2459,2343]),(60955,[2727,3978,1558,2292,3379,3394,2686,2812,2148,2577,2096,845,1830,824,3010,1508,1825,1593,2690,2261,992,2947,2939,2342,3092,2610]),(53770,[2716,1531,323,2093,2846,1089,2616,2179,593,2501,1890,1950,1844,3198,3282,3469,2150,1401,1546,2678,1853,2865,1198,2556,1424,1979]),(53565,[1968,1746,559,2291,2952,961,2542,2451,481,2105,2082,2139,1932,3535,3602,3330,1431,1696,1844,2889,1567,2587,1494,1920,1603,1858]),(62422,[2746,4153,1902,2416,3644,3816,2266,3067,1631,2243,1767,910,2153,1032,2906,1536,2237,1712,2931,2542,1352,3272,2671,2440,2745,2332]),(63335,[1422,1401,2027,3679,2866,3107,2496,3315,2984,3408,2180,3212,2294,2992,695,2384,2141,2841,1312,1236,2157,4011,1509,1646,2648,3372]),(61175,[2143,3557,2343,638,1851,2034,1998,3830,3318,2327,1489,2127,3163,2485,3195,2830,2826,2203,285,1624,3896,1347,2179,1923,3538,2026]),(55602,[2058,1471,2450,1094,1687,3127,3498,2311,1494,1128,1590,2453,962,2509,927,2384,2944,1028,3066,3058,2844,1668,2807,1207,2582,3255]),(58918,[1254,2263,2099,758,1249,2190,1953,2455,3729,3244,2837,2247,3125,1729,2485,1746,2321,2309,3073,3881,1130,2269,1462,3239,428,3443]),(60080,[2247,1233,1504,1405,1311,2052,1766,2580,3615,2311,3160,1989,4260,1007,2571,1735,2021,1649,2818,4155,2783,3211,1952,2466,924,3355])]
private def n4_5 : LNR := [(55826,[1996,2339,2568,2847,1428,2413,1661,1843,2596,2015,1877,1701,2347,2383,2216,2903,1852,1861,2557,1755,1821,2091,1859,2395,2249,2253]),(61272,[2335,4175,1966,2036,3639,3567,2554,2404,2044,2546,2131,1033,2324,760,2753,1865,2170,1520,2468,2363,906,3298,3000,2246,2905,2264]),(55833,[2394,1677,801,2104,2770,855,2273,2338,517,2490,1951,2247,2133,3548,3402,3645,1845,1659,1767,3027,1501,3047,1909,2289,1935,1709]),(54283,[2561,1382,721,1906,2923,1097,2271,2103,602,2398,1961,2366,2325,3376,3535,3493,1532,1562,1502,3002,1295,2692,1648,2198,1701,2131]),(56208,[1906,1971,1841,2163,2621,1835,1796,1597,452,2011,1679,2211,4059,1898,1175,1644,1412,2818,2619,1093,3369,1903,4063,3567,1869,2636]),(61616,[1714,1652,1696,3749,3221,3219,2188,3569,3065,1980,2630,3314,2380,3431,755,1704,1713,3044,949,1345,1565,3588,1692,1632,2375,3446]),(62183,[2936,3583,2554,683,2441,2244,2473,3927,3120,2054,1871,2384,2942,3049,3055,2895,2428,1995,1191,938,3495,1280,1750,2456,2378,2061]),(57357,[825,1597,3570,1776,2816,1706,2010,1317,3037,3187,2319,2372,2549,3828,3346,334,2490,1924,2828,1850,1871,2308,3125,892,2562,918]),(56240,[2358,1607,3594,3151,1271,2838,2843,3537,1073,3290,2907,1675,1858,953,1982,2802,3065,2672,1010,2528,1774,1503,3031,1195,528,1195])]
private def n4_6 : LNR := [(57361,[2122,2093,2416,3034,1526,2492,1809,2044,2595,2293,1748,1505,2412,2447,2196,2822,2112,1677,2603,1835,2237,1999,2094,2628,2580,2042]),(59739,[2848,4053,1624,2350,3343,3495,2473,2545,2079,2364,2259,1222,1657,695,2902,1392,1731,1319,2444,2122,1055,3297,2833,2329,2860,2448]),(55039,[2059,1413,1066,1665,3153,883,2163,2150,646,2374,2172,1873,2140,3262,3405,3952,1643,1624,1573,2860,1730,3146,1586,2519,1981,2001]),(54990,[2931,1061,1299,1499,2959,2255,799,2657,3215,2323,1823,2310,1266,1259,1925,2367,2229,4076,3111,2207,2213,1482,2044,1841,2655,1184]),(57184,[1780,2512,1898,1753,2202,1408,2026,1770,641,2331,2159,2952,3229,2155,1553,1566,1847,3129,2968,360,2418,1439,3951,4202,1867,3068]),(66302,[1755,1427,1979,3886,3231,2562,2463,3373,3244,2629,2155,3636,2542,2556,1131,2611,2764,2642,1500,1704,2239,3730,1945,2081,2643,3874]),(69213,[3309,3550,2351,3543,2789,1628,3033,1332,2968,2580,3870,1301,1126,3614,2714,2658,2299,3482,3292,3205,3419,1558,2760,1827,1833,3172]),(59559,[3519,2467,3678,2963,2657,1128,2142,2599,1560,1704,2870,2944,2926,2129,1035,868,2213,1692,1864,3575,2277,2291,847,3473,3473,665])]
private def n4_7 : LNR := [(56428,[1872,2459,2731,2983,1617,2184,1765,1924,2545,2051,1755,1659,2336,2323,2138,2912,2049,1732,2735,1793,2068,2216,1845,2353,2182,2201]),(61076,[2837,4078,1866,2651,3671,3217,2157,2465,1894,2889,1792,1380,2180,695,2666,1500,2203,972,2274,2624,1419,3099,3167,2052,3166,2162]),(57012,[1816,1515,2626,698,2408,3298,2906,2185,1278,1948,2835,2839,963,2354,581,2680,3223,363,3529,2606,2433,1784,2111,2449,2769,2815]),(53812,[3568,954,921,1668,2893,2448,891,1769,2941,2406,1427,2797,1815,886,1966,2626,1799,3707,3583,1733,2763,2111,1493,1222,2660,765]),(52850,[1798,2441,1521,1959,2236,1435,2738,1559,773,2826,1619,1805,3274,2093,769,1179,1699,2985,2229,649,2774,1609,3319,3360,1611,2590]),(62113,[2524,2441,3756,2342,1918,1552,3606,1878,1371,1119,2359,2681,3440,1531,2613,1671,2586,3640,2518,3220,1730,2080,670,2780,4147,1940]),(68079,[3632,3685,2240,3467,2232,2401,2543,690,2578,2062,3816,1834,1170,3642,2392,2549,2450,3637,2593,3243,3758,2285,2690,1825,1672,2993])]
private def n4_8 : LNR := [(55181,[2249,2212,2347,2960,1527,2352,1823,1981,2635,2038,1993,1317,2481,2567,1964,2595,1816,1703,2451,1822,1996,1975,1850,2021,2348,2158]),(64429,[3214,2966,2259,999,2259,2653,2572,3179,3243,2347,2523,3132,3548,2468,3398,3109,1799,1506,1282,1057,4355,1543,2282,1774,2985,1977]),(55410,[1939,832,2748,446,1701,2890,3526,2140,1694,984,2274,1755,754,2062,966,2802,3213,1085,2502,2328,2741,2691,2683,1903,3408,3343]),(52217,[2884,1266,1223,1810,3437,1779,958,2465,3136,2105,1545,2442,787,1205,1406,2317,2262,3390,3191,1864,2722,1661,1836,1777,2107,642]),(58036,[1866,1621,3844,3221,1403,2410,3001,3842,1352,3450,3248,1788,1652,1008,2496,2900,2556,2953,1086,2148,1354,1170,3454,1799,1042,1372]),(57526,[790,1588,3733,1374,2666,2860,1566,761,2306,2644,2428,2484,2921,3669,3466,600,3175,2274,3006,1843,2035,3106,2531,975,1751,974])]
private def n4_9 : LNR := [(57936,[1736,2297,2230,2937,1659,1559,2202,2278,2975,2354,2121,1487,2061,2277,2189,2490,2407,1713,2566,2036,2382,2008,2458,2645,2771,2098]),(59665,[1746,3937,1998,2926,4007,3586,2460,2926,2053,1753,1499,1819,1558,704,3284,1734,1340,1248,2691,2792,1410,2108,3293,2336,1837,2620]),(55880,[2456,1744,578,2029,2350,530,2368,2623,594,2012,2248,2507,2126,3912,3546,3523,1758,1923,2059,2647,894,3087,2102,1958,2415,1891]),(51737,[3254,2089,573,1970,2979,1858,1373,2449,3353,1444,2613,2409,1863,1157,825,2498,2725,3397,3221,1969,1337,1561,1870,929,1881,140]),(54394,[1851,1303,3546,1726,1999,1792,2477,914,2808,1467,1303,3004,2280,2977,3595,908,3070,1868,2635,1037,2034,3360,2700,1078,1258,1404])]
private def n4_10 : LNR := [(57144,[2090,2166,2160,2667,2354,1782,2687,1762,2981,2827,2570,2068,2334,2126,1869,2444,1972,1307,2278,1919,2039,1754,1902,2575,2552,1959]),(60658,[2363,3976,1596,3054,3031,3224,2589,3175,1865,2525,1602,1467,1294,790,3746,749,1965,1211,2866,2503,1679,2694,2900,2123,2970,2701]),(57238,[2206,1557,2248,872,1431,3635,2010,2055,739,2433,2532,2793,968,3009,617,2674,3340,516,3192,3637,2310,1590,2575,1495,3780,3024]),(64688,[2151,3508,1604,2996,2078,2826,2854,531,3068,2026,3056,1538,721,3021,2068,3091,2378,3846,1740,3569,3736,3037,2740,2837,1868,1800])]
private def n4_11 : LNR := [(56822,[2111,2148,2368,2895,1539,2337,2377,1789,2879,1943,2277,1902,2222,2266,2297,2781,1720,1764,2801,1525,1895,1991,1913,2528,2390,2164]),(61164,[2830,4155,2361,727,1678,3350,2264,3630,2642,2300,2451,2839,3023,3005,2768,2620,1492,1988,1202,1027,4077,2128,1390,1545,2498,1174]),(58308,[3185,2432,4453,2693,2963,1604,2331,1901,1587,960,1528,3036,2805,1651,1819,1584,1479,2746,1634,3699,1895,1694,347,3202,2811,2269])]
private def n4_12 : LNR := [(56077,[2026,2583,2518,2821,1393,1932,2033,1847,2378,1591,1585,2749,1753,1983,2237,2252,2553,1905,2333,2045,2581,2601,2247,2173,1702,2256]),(53387,[2809,1862,1313,1981,2066,2074,2321,970,1155,2570,1035,2171,2960,2632,1844,1040,1023,2872,1318,894,2532,846,3742,4052,1767,3538])]
private def n4_13 : LNR := [(57134,[1426,2065,2536,2650,2267,1627,1701,2399,2702,2166,2748,2187,1550,2034,2626,2356,1907,1871,2449,2018,2273,1598,2423,2574,2518,2463])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2246 131157416 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2246 131157416 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2246 131157416 cN4 5 9 = true := by decide
private def cP5 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,15,20]
private def cSh5 : LNN := [[11,0,1,1,6,2,3,4,5,11,7,8,8,3],[0,11,0,1,5,6,2,3,4,10,11,7,9,4],[1,0,11,0,4,5,6,2,3,9,10,11,10,5],[1,1,0,11,3,4,5,6,2,8,9,10,11,6],[6,5,4,3,11,0,1,1,0,2,3,4,7,7],[2,6,5,4,0,11,0,1,1,6,2,3,11,8],[3,2,6,5,1,0,11,0,1,5,6,2,10,9],[4,3,2,6,1,1,0,11,0,4,5,6,9,10],[5,4,3,2,0,1,1,0,11,3,4,5,8,11],[11,10,9,8,2,6,5,4,3,11,0,1,2,7],[7,11,10,9,3,2,6,5,4,0,11,0,6,11],[8,7,11,10,4,3,2,6,5,1,0,11,5,10],[8,9,10,11,7,11,10,9,8,2,6,5,11,2],[3,4,5,6,7,8,9,10,11,7,11,10,2,11]]
private def cU5 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(3,9,11,20000),(2,9,11,20000),(2,9,11,20000),(3,9,11,20000),(4,10,13,20000),(5,11,13,20000),(8,9,13,20000),(4,10,13,20000),(8,9,13,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(4,10,12,20000),(4,10,12,20000),(1,10,11,20000),(1,10,11,20000),(4,10,13,20000),(4,10,12,20000),(9,10,13,20000),(9,10,13,20000),(4,10,12,20000),(4,10,13,20000),(3,9,11,20000),(3,9,11,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(5,11,13,20000),(2,9,11,20000),(2,9,11,20000),(8,9,13,20000),(9,10,13,20000),(9,10,13,20000),(8,9,13,20000)],[(3,9,11,20000),(3,9,11,20000),(4,11,13,20000),(7,9,13,20000),(8,10,13,20000),(4,11,13,20000),(8,10,13,20000),(7,9,13,20000),(4,11,12,20000),(4,11,12,20000),(4,11,13,20000),(4,11,12,20000),(9,11,13,20000),(9,11,13,20000),(4,11,12,20000),(4,11,13,20000),(7,12,12,20000),(3,10,12,20000),(3,10,12,20000),(7,12,12,20000),(3,9,11,20000),(3,9,11,20000),(7,9,13,20000),(9,11,13,20000),(9,11,13,20000),(7,9,13,20000),(8,10,13,20000),(3,10,12,20000),(3,10,12,20000),(8,10,13,20000)],[(3,9,10,20000),(3,9,10,20000),(6,9,13,20000),(6,9,13,20000),(3,9,10,20000),(3,9,10,20000),(6,9,13,20000),(6,9,13,20000)],[(5,9,13,20000),(5,9,13,20000),(5,9,13,20000),(5,9,13,20000)],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(67094,[2696,2420,2852,2351,2220,2512,2322,2437,1812,2290,2449,2947,3113,2000,3123,2632,2546,2209,2424,2635,2711,2794,3084,3427,3042,2046]),(59209,[2620,2676,3134,1411,1474,876,2843,1685,3660,2511,3600,2303,2917,2303,2190,2161,1296,3033,3312,2265,1058,2012,1886,1737,3181,1065]),(61389,[1960,1045,2950,930,2254,3431,2416,2116,3446,2643,1194,1697,1453,2986,3192,3881,1909,1992,2610,646,3251,2943,2725,2508,2185,3026]),(65354,[1706,1894,2876,1140,2868,2764,3051,1747,3271,3001,1353,1131,2348,3315,2722,5114,1925,2156,2600,1319,2806,2521,3416,2771,2498,3041]),(62074,[1385,2977,1949,3218,3749,3018,2587,1545,1859,2140,3549,2103,1096,1591,4525,1551,2475,2236,2308,2495,2355,958,1247,3498,2036,3624]),(68087,[2533,2190,1656,3327,2684,2134,2677,618,2646,1457,3416,3750,2346,3154,1427,3842,3475,1837,3936,3423,3425,3331,2370,2267,1902,2264]),(59416,[2853,1290,975,2541,2188,2100,2376,2761,1358,2500,1828,1685,2823,3349,2148,1022,3122,3476,2437,2181,4062,672,3630,1634,2390,2015]),(72242,[2745,2279,2127,2538,2450,2709,3150,3392,3274,2910,3889,2499,3222,1266,1858,2614,386,3373,2160,3456,4212,3250,3377,2290,2653,4163]),(61262,[2309,3731,3300,1865,3969,2904,1306,3278,1671,1389,2712,1188,3189,2915,1334,1552,2525,960,2159,3008,2048,3562,2545,1703,1640,2500]),(67728,[1807,2088,1791,2002,2801,2545,993,3277,1830,4418,2390,2918,3054,1248,1947,3437,4493,3679,3042,2718,1058,3011,2321,2249,2659,3952]),(72514,[1024,2630,3599,3265,2410,3394,4542,2526,2581,2751,1341,3931,4209,4428,2288,1063,2445,3077,3026,2312,1576,2667,2731,3147,2198,3353]),(68113,[3894,3103,3081,4591,1683,3958,2113,3313,4404,2032,1445,2069,3324,649,2156,2820,3368,2750,3046,1736,2720,1508,1726,2580,2094,1950]),(70606,[2931,4462,3376,3917,1931,4404,2692,2312,3397,2563,2015,1710,2544,1713,2163,3073,3445,3729,1711,2280,3509,2909,1264,2474,2959,1123]),(60838,[2335,1385,2059,3384,2112,1032,1863,2527,1284,2851,1985,1665,2776,3962,2671,2313,2800,4046,1639,2791,3928,1654,2688,1418,2284,1386])]
private def n5_1 : LNR := [(66449,[2964,2030,2816,2155,2035,2647,2573,2923,2065,2290,2232,2383,2640,2275,2863,2068,2591,2472,3108,2441,2800,2814,2850,3663,2553,2198]),(64873,[2453,2823,3256,1033,2694,1635,1964,2046,4381,1259,3766,2566,3126,2990,2327,2424,2006,4142,2802,2588,1189,1786,2548,2737,3040,1292]),(65619,[2689,2268,4027,1548,3182,3303,1845,1369,2895,3738,1664,1400,1501,3673,2842,4218,1924,2214,2614,552,2851,2424,2815,2587,2183,3293]),(58564,[1389,3188,2556,1685,4053,2569,2067,3268,1674,1521,2221,1951,3794,1702,1290,2263,2510,248,1811,3002,2511,3368,2555,1610,2315,1443]),(63112,[1569,2355,2090,2703,3553,3123,3530,1639,2612,2638,2567,1811,906,1270,3843,1148,2876,2178,3083,3533,2471,878,2041,2316,3434,2945]),(69211,[2820,2511,2066,2908,2096,3030,2341,1048,2130,596,3436,3416,2033,2911,995,4060,3087,2282,3827,3974,3025,2211,3393,2916,2312,3787]),(60618,[3569,2432,1891,2437,2344,754,1862,1778,1532,2381,912,1887,2860,3588,2456,1519,3010,3638,1619,2735,3673,1768,2780,1341,2490,3362]),(71325,[3000,1675,1966,2861,2438,2677,2649,2154,3692,3280,4026,2033,3852,1510,3040,2377,1250,2869,1456,3661,3754,4365,2321,2666,1901,3852]),(65983,[3665,2827,1949,3074,2545,2241,3795,2201,2249,2034,3239,3676,1325,2129,3073,2375,2938,2124,832,964,1378,3891,4134,2119,2800,2406]),(69199,[1221,2585,2254,2391,2334,2749,653,3615,1680,3666,2807,2995,2150,1786,2933,3374,3983,4285,3837,2686,1454,3715,3046,1596,2357,3047]),(72513,[696,3280,2647,3097,2322,3464,4295,2104,2753,2921,1526,3991,4778,4299,2526,1461,2479,3109,2983,1718,2261,2553,2637,3109,1853,3651]),(68078,[3689,2884,498,3282,2720,2794,1842,3962,2433,3681,2303,3249,2249,4145,3057,3283,1122,1748,2379,3208,1452,2050,1428,3458,3364,1798]),(74588,[2885,1745,2836,2889,3659,2468,3015,3574,3588,4014,4150,2288,2716,2071,1685,1978,673,3666,2033,3135,4430,3577,2712,2861,2433,3507])]
private def n5_2 : LNR := [(69301,[3131,2437,2755,2062,2397,2180,2883,3016,2092,2385,2826,2466,3258,2529,3241,2596,3105,2055,2911,2503,3001,2649,2305,3173,2888,2457]),(62573,[2421,2652,3026,703,2113,1473,2261,1929,4421,2191,3692,2894,3095,2578,2413,2109,2217,3599,2533,2687,1108,1538,2516,2470,2475,1459]),(70657,[3165,1984,2391,3306,2910,2133,2710,2821,3280,3871,3926,1977,3371,1557,2432,2278,324,2684,2414,3134,3736,3922,3009,2346,1703,3273]),(59660,[1377,3264,3030,1682,3009,3568,1996,3647,1707,1403,2569,1790,2774,2256,1100,1871,2502,1068,1761,3408,2381,2989,2480,2000,1975,2053]),(63241,[1817,2869,2233,3283,4134,2471,3442,1501,1991,2082,2929,1685,1821,1639,4360,1966,2097,2232,3124,2926,1867,1172,1840,1944,2550,3266]),(66687,[3188,2129,2155,2990,2208,2619,2414,669,2509,1843,3205,3631,1613,2863,1061,3139,3421,1643,4086,3393,3277,2680,2706,2694,1766,2785]),(61216,[2847,1783,1743,2951,2214,1531,1630,2178,1582,2743,1415,1872,3156,3130,2787,1984,3118,3360,1312,3167,3507,1060,4035,1842,1982,2287]),(68186,[3509,2829,670,3328,1865,3966,1604,3724,3343,3403,2345,2819,2206,3805,3316,2488,1533,1507,2776,3165,1527,2098,2507,2949,3292,1612]),(67662,[3307,3359,1943,3020,3212,1668,3474,3484,2558,1638,3172,3718,1315,2144,2284,2817,2908,2599,1171,639,1935,2917,4104,2671,2607,2998]),(69445,[2084,2414,1629,2103,3265,3051,1087,2936,1823,4291,2751,2354,2625,1730,2500,2718,4380,4072,3716,2325,1396,3504,2611,2032,3014,3034]),(66082,[3427,3330,2660,2737,2142,1592,3888,3252,2405,2701,3027,2841,252,2092,2039,2141,3038,2262,1109,1264,1789,2842,4010,2745,3429,3068]),(60032,[1363,3604,3168,1678,3306,2945,2058,3268,2093,1945,2498,1410,2673,2828,1179,1867,2825,868,1077,3487,2439,3609,2038,2125,1855,1826])]
private def n5_3 : LNR := [(71006,[3261,2528,2994,2317,2779,2472,2705,2825,2197,2460,2772,2549,3520,2498,3276,2712,3213,2046,2872,2686,2792,2513,2755,2687,3158,2419]),(59544,[2619,980,1294,2924,2438,1620,1983,2386,1585,2230,1111,1707,3029,3052,2415,1852,2943,3949,1272,3072,3782,1471,3511,2686,2174,1459]),(71327,[3074,1992,2437,3044,2891,2559,2757,2863,3295,2622,3960,1552,3104,2010,2327,1576,614,3414,3109,2632,3968,4052,3072,2002,2651,3750]),(58056,[1835,3083,2808,1984,3360,3607,1964,3495,1341,1745,2862,1428,2867,2301,1225,1978,2226,1024,1750,2811,1924,3274,2376,1877,1399,1512]),(61875,[1627,2793,2081,2991,3942,2024,3806,1806,1998,2248,2644,2273,1461,1343,4259,2457,1990,2100,2824,3254,2221,1141,1158,2127,2313,2994]),(67058,[3424,1655,2495,3256,1934,3291,2232,898,2136,1439,3022,3507,1768,2672,1199,3008,3054,2067,4048,3891,2652,2554,2964,2975,1874,3043]),(66882,[2982,3545,2863,4399,1968,3293,2595,3619,4065,1509,1513,2538,3150,817,1708,3252,3269,3055,2692,1060,3100,1671,1669,2324,2017,2209]),(68950,[3688,3779,351,3112,2258,3166,1722,3342,3467,3866,1903,2819,2360,3944,2773,2640,1386,1471,2671,3310,1836,2086,2380,2912,3485,2223]),(65515,[3500,2705,2258,3153,2418,2070,3097,2627,2152,2254,3082,3968,1415,1843,2411,2536,2983,2114,0,1174,1609,3311,3867,2616,3017,3335]),(69360,[1126,2797,2169,2119,2084,2423,1114,3657,2036,3903,2468,3065,2034,1475,3332,3108,3732,3924,3798,3048,2032,3829,3098,1754,2367,2868]),(64740,[2097,2938,2603,2988,4174,2525,3432,1645,2338,2388,2082,1872,1228,1551,4388,1967,2296,2630,2444,3833,1925,1449,1561,2709,2465,3212])]
private def n5_4 : LNR := [(67799,[2777,2065,2732,2289,1804,2517,3400,3275,2109,2770,3037,2276,2732,2625,2944,2880,3002,2085,2613,2790,2675,2330,2151,2630,2851,2440]),(62294,[2592,2597,3188,942,2391,1295,2259,2218,3460,1519,3917,3223,3025,2703,2293,2738,1418,4153,2696,2602,1074,1291,2021,2757,2526,1396]),(64248,[2487,1016,3285,1108,3336,4069,2353,2335,2842,2889,1151,2500,1941,3137,2750,4255,1454,2431,2555,933,2848,2449,2459,1960,2641,3064]),(64478,[2375,1992,3481,1323,2595,3692,2073,1491,2714,2615,1678,1772,2275,3002,3204,4701,1491,2007,2475,987,2971,2597,3145,2220,2657,2945]),(61227,[2635,2831,2867,1070,2188,2100,2398,1715,3526,2807,4383,2591,3095,2387,1563,1944,2149,3570,2564,1839,1055,856,2626,2723,2371,1374]),(70882,[2675,1994,2679,3359,2568,3194,2529,916,3153,1684,3102,3992,1579,3136,1411,3431,3909,2117,3491,3965,3273,2849,3075,2699,1828,2274]),(62748,[2372,2214,1826,3422,2480,1822,1861,2226,1359,2826,2039,1341,2701,3921,2526,2022,2911,3988,1597,2415,4375,1744,3154,1875,2585,1146]),(73900,[3243,1979,2531,3044,3460,2882,3079,2972,3115,3734,3940,2478,3033,1648,1781,1815,549,3308,2370,3089,4277,3897,2560,3058,2890,3168]),(74560,[1204,3376,2935,2850,2348,3628,4451,2630,2596,2515,1691,3613,4119,4666,2851,977,2656,3466,2934,2169,2138,3108,2959,3092,2112,3476]),(68380,[887,2933,3534,3470,1607,2435,3863,2036,2081,3331,1013,4180,3963,3502,2086,1461,2056,2572,2970,2475,1957,2800,2503,3157,2294,3214])]
private def n5_5 : LNR := [(68332,[3268,2352,3051,1995,2215,2187,2598,2838,2059,2776,2463,2804,3106,2316,3102,2424,2837,1882,2837,2746,2947,2611,2270,3091,3000,2557]),(61185,[2413,2913,3071,1081,1789,2072,1715,1750,3623,1845,4249,3186,2815,2708,2031,1945,1828,3742,2088,2110,1853,1209,1639,2625,3200,1685]),(66211,[2226,2527,3163,1303,3117,3484,2452,2013,3077,3081,1579,2352,2130,3188,3203,4602,1571,1902,2623,692,3368,2437,3014,1826,2640,2641]),(61794,[2397,1627,2752,915,2830,3433,2664,2036,2567,2823,1526,1985,1847,3119,3028,4587,1435,2097,2543,653,2917,2312,2513,2443,1649,3096]),(65458,[2031,2762,2469,2830,4373,2826,3345,1908,2277,2323,2109,2070,961,1145,4331,1801,2228,2988,2662,3628,2303,1063,1899,3193,2667,3266]),(70971,[2945,2486,2360,2834,2180,2984,3045,1166,2345,1452,3389,3547,1579,3062,1074,3808,3544,2230,4223,4152,3271,2696,3260,2882,2033,2424]),(60167,[2765,1873,1756,3044,2196,1661,1943,2186,1124,3190,1954,1603,2897,3540,2568,1653,3038,3508,1317,2483,4164,952,3655,2040,1501,1556]),(65728,[1229,2496,2169,2726,2254,2005,1046,3330,1178,3736,2975,2608,2210,1951,2535,3150,3696,3862,3730,1753,1490,3645,1924,2597,2185,3248]),(66934,[3356,3309,3219,4175,1849,2819,2775,3158,4303,2467,1148,1764,3059,1038,1890,2965,3502,2806,3114,1842,2826,2003,1705,2145,1800,1897])]
private def n5_6 : LNR := [(70696,[3452,2822,3089,2236,2523,2403,2789,3112,1777,2606,2904,2603,3116,2721,3083,2834,2920,2320,2705,2536,2922,2511,2188,2838,2972,2714]),(61759,[2686,2821,3124,836,2102,1469,2145,1677,3823,2831,4184,2823,2882,2941,2164,2070,2154,3480,2542,2206,1155,1413,1854,2513,2303,1561]),(62366,[2361,1394,3240,1415,2503,3479,2537,1778,2776,3376,1342,2490,2163,2827,2846,4663,1491,1699,2297,1039,2652,2312,2600,1660,2611,2815]),(58760,[1538,3677,2688,1465,3580,3110,2240,3459,1618,1730,2112,1871,2262,2419,735,1794,2259,1272,1711,3351,2490,3752,1899,1773,2349,1606]),(64926,[1460,3127,2476,3029,3785,2477,3455,1947,2171,2398,2707,2520,1206,1576,4592,2093,2175,2324,2895,3538,2511,1233,1843,1849,2538,3001]),(69078,[3159,2702,2246,2848,2602,2648,2756,1135,2562,2090,2812,3642,1478,2777,641,3614,3341,2081,3758,4024,2927,2227,3017,3203,1832,2956]),(65628,[3642,2449,3225,3244,2373,1591,3340,3044,2533,2074,2421,3711,787,1846,2790,1838,2670,2411,1285,1386,1540,3697,4328,2453,2752,2198]),(67909,[3068,2880,1245,3362,1983,2699,1355,3782,3650,2559,1920,2092,2015,4028,3483,2570,1245,1541,3033,3275,1596,2525,2734,3756,3388,2125])]
private def n5_7 : LNR := [(69776,[3000,2307,3002,2109,2168,2466,3124,3159,2033,2738,2791,2621,3063,2535,2996,2689,3156,2177,2804,2625,3079,2402,2244,3166,2944,2378]),(62430,[2528,2619,3255,746,1974,1829,2238,1757,4139,2112,3838,2996,3034,2433,2217,2059,2067,3643,2449,2748,1378,1454,2301,2278,2997,1341]),(73699,[3112,2005,2624,2764,3298,2468,2374,3075,3554,3261,4241,2474,3230,2049,2773,2345,964,3234,1799,3232,4119,3855,2744,2766,1452,3887]),(58545,[2349,2932,3388,1863,3910,2882,2225,2815,1460,2472,1973,1643,2872,1872,424,1949,2567,988,1320,3327,1842,3149,2124,2497,1956,1746]),(62323,[1405,1557,2645,3337,3940,2348,3035,2017,2404,2169,2786,2469,1492,1389,4585,1906,2299,1906,2759,3542,1964,1212,1375,1938,2824,3020]),(66358,[3737,2397,487,3401,2171,2958,1853,3642,3067,3525,1838,2582,2510,3790,2918,2880,1107,1574,2821,3545,1095,2607,1986,3104,3194,1569]),(66443,[3149,2226,1975,3055,2669,1702,4059,3085,2684,1504,3302,2942,1161,2698,2850,2518,3348,2436,1070,1198,1220,3769,3821,2677,2712,2613])]
private def n5_8 : LNR := [(70697,[3058,2563,2727,2133,2453,2819,3012,3035,1922,2539,3109,2634,3188,2571,3141,2702,3156,2270,2958,2468,3156,2441,2562,2685,3125,2270]),(61705,[3031,1551,1711,3343,2506,1558,1920,2353,1168,2672,1809,1963,2799,4347,2596,2507,2890,4161,1083,3017,3386,1481,2616,1309,2171,1757]),(72506,[2842,977,2414,3087,3632,2294,2626,3103,3741,3272,3758,2478,3202,1679,1947,1948,782,3154,2281,3228,4148,3879,2775,2454,3243,3562]),(60210,[1720,3807,3476,2172,2969,3704,2193,2958,1105,1648,2409,1972,2580,2268,1269,2206,2104,1685,1452,3408,2228,3969,2147,1278,2222,1261]),(67803,[2537,2909,3074,4401,2098,3154,2474,3417,4438,1142,1197,1802,3257,1458,2035,3266,3470,3332,2675,1583,3238,2078,1386,2662,2743,1977]),(66907,[1349,2311,1911,2200,2388,2267,1189,3223,1683,3907,2480,2767,2458,1279,2560,3366,3879,3801,3664,2598,1161,3441,2650,2470,2578,3327])]
private def n5_9 : LNR := [(67095,[2969,2277,3229,2406,1625,2524,3164,3016,1815,2665,2814,2532,2337,2628,2840,2522,2692,2477,2940,2667,2627,2772,1762,2739,2505,2551]),(60989,[2129,2817,3053,987,1742,1462,1734,2063,4111,2169,3915,3352,2927,2613,2674,1927,2189,3267,2599,2214,1894,1305,2239,2476,2266,865]),(63595,[1895,1800,3267,1177,2436,3259,2844,1925,3496,3541,1292,1125,1123,3273,2414,4100,1759,2240,2734,787,3131,2477,3142,2545,2900,2913]),(71072,[1752,2575,3232,4059,2368,1547,2354,982,2575,2503,2977,3930,1937,3569,1065,3763,3107,1194,3709,3647,3610,2456,3383,3328,2612,2838]),(70666,[1482,3261,2617,2803,2472,3116,3769,1902,2536,2351,1449,2848,4603,4137,2726,610,2127,3029,3981,1711,1974,3251,3065,2307,2768,3771])]
private def n5_10 : LNR := [(68258,[3256,2434,3111,2384,2210,1872,2875,3258,2152,2676,2830,2295,2626,3032,2950,2792,2836,2286,2798,2553,2707,2706,1731,2645,2395,2848]),(60358,[2439,2669,2935,622,1697,1625,1620,2109,4039,1661,3313,3810,2532,2562,2488,1411,2014,3433,2779,2201,2125,1940,1829,2033,3027,1445]),(63522,[1688,2855,2772,3339,4005,2578,2774,1171,2281,2210,2563,1862,1040,1792,4899,1323,2047,2048,3100,2665,2489,1557,1532,3039,2749,3144]),(65747,[1368,2310,1085,2224,1873,3238,855,2399,1906,3779,3553,2199,2794,1622,2897,2756,4321,3707,2626,1958,1564,3545,1855,3408,2203,3702])]
private def n5_11 : LNR := [(71271,[2930,3004,2990,2318,2476,2186,2933,3079,2542,2615,3008,2385,2807,3165,3026,3178,3257,2499,2346,2827,3033,2567,1913,2475,2867,2845]),(59626,[1448,3094,3133,1599,3904,2691,1465,3729,1918,926,2295,1486,3004,2708,981,2045,2391,777,1778,3479,2059,3191,2713,2508,2085,2219]),(63987,[2907,2963,1598,3408,2687,972,3509,2443,2260,1455,3124,3082,1873,1916,2468,2960,2550,1988,1322,397,1946,3787,3671,2670,3313,2718])]
private def n5_12 : LNR := [(67676,[3615,2915,2802,2132,2310,2050,2365,2264,2216,2561,2167,2610,3326,2359,2851,2485,2831,2239,2659,2692,2750,2697,2278,2402,2856,3244]),(69932,[3364,2273,1632,3184,2799,3202,2472,1157,3051,1973,3501,4299,1486,3018,1060,2794,3813,1633,3984,3609,3497,2474,2844,2391,1807,2615])]
private def n5_13 : LNR := [(72084,[2833,2694,3120,2337,2445,2757,2649,2793,2397,2642,2741,2762,3160,2501,3305,2871,3287,2182,2373,2876,3189,2456,2918,2715,3429,2652])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2558 170127464 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2558 170127464 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2558 170127464 cN5 5 9 = true := by decide
private def cP6 : List Nat := [1,2,3,4,5,6,7,8,9,11,12,13,15,20]
private def cSh6 : LNN := [[11,0,1,1,6,2,3,4,5,7,8,9,8,3],[0,11,0,1,5,6,2,3,4,11,7,8,9,4],[1,0,11,0,4,5,6,2,3,10,11,7,10,5],[1,1,0,11,3,4,5,6,2,9,10,11,11,6],[6,5,4,3,11,0,1,1,0,3,4,5,7,7],[2,6,5,4,0,11,0,1,1,2,3,4,11,8],[3,2,6,5,1,0,11,0,1,6,2,3,10,9],[4,3,2,6,1,1,0,11,0,5,6,2,9,10],[5,4,3,2,0,1,1,0,11,4,5,6,8,11],[7,11,10,9,3,2,6,5,4,11,0,1,6,11],[8,7,11,10,4,3,2,6,5,0,11,0,5,10],[9,8,7,11,5,4,3,2,6,1,0,11,4,9],[8,9,10,11,7,11,10,9,8,6,5,4,11,2],[3,4,5,6,7,8,9,10,11,11,10,9,2,11]]
private def cU6 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(5,12,13,20000),(5,12,13,20000),(4,9,13,20000),(5,10,13,20000),(6,11,13,20000),(4,9,13,20000),(6,11,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(4,9,12,20000),(4,9,12,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(4,9,12,20000),(4,9,12,20000),(4,9,13,20000),(1,10,11,20000),(1,10,11,20000),(5,12,13,20000),(5,10,13,20000),(8,10,12,20000),(1,11,12,20000),(1,11,12,20000),(5,12,13,20000),(8,10,12,20000),(5,10,13,20000),(3,9,11,20000),(3,9,11,20000),(6,11,13,20000),(1,11,12,20000),(1,11,12,20000),(6,11,13,20000)],[(3,9,11,20000),(3,9,11,20000),(3,9,11,20000),(3,9,11,20000)],[(3,9,10,20000),(3,9,10,20000),(3,9,10,20000),(3,9,10,20000)],[],[(4,12,13,20000),(4,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(286956,[14152,13500,9322,10830,10690,10406,10770,11140,15220,10812,11602,10163,9169,11810,10498,10893,10044,9296,8268,10817,11323,11238,11828,13080,10656,9429]),(268129,[7957,9678,14142,16808,19837,7721,10804,7879,9000,5664,11752,6261,11939,8340,7508,13044,8528,13408,6995,12089,4424,8576,12482,13124,11027,9142]),(276121,[9700,5774,10918,10015,6524,9469,17838,6447,13278,3971,7758,16435,7493,10604,11936,12226,14229,12970,10009,16023,13469,12710,6015,10556,11882,7872]),(268449,[9064,6432,9257,11138,5014,10011,16831,7047,14043,6734,7857,10109,8897,7742,7525,12141,15402,11882,12352,15752,15078,10647,4398,10776,13766,8554]),(289780,[9148,9104,16753,10207,9180,14729,8819,12284,12618,14710,12962,8081,13581,17417,16851,4581,13736,15126,4146,12491,12125,6384,8194,7449,10698,8406]),(286578,[11773,8865,7214,13540,8995,8712,13093,8187,9604,9672,9944,8866,10486,14804,13082,6397,9732,9311,14683,12066,11553,3455,16209,13898,11063,21374]),(303425,[12134,13759,14514,11195,13673,12749,16159,15778,7189,8382,7375,13404,10629,18990,8518,17446,11894,8383,10790,5326,15914,11190,11742,7092,7596,11604]),(312918,[15861,15082,9682,12315,12572,7517,8594,13269,8829,6663,14572,8518,15356,12189,13132,9627,16327,13573,19951,13961,10722,14895,11646,9944,11934,6187]),(295816,[10910,4453,11514,11530,15658,10813,6836,17273,11393,12475,15710,13044,10167,11859,7813,8854,7610,8405,10880,14884,11928,17072,5052,12882,10694,16107]),(314752,[10901,14304,9846,9187,12212,10064,17053,10451,5723,21092,8988,14229,15003,7982,12066,11587,11827,8887,7300,18228,11282,14058,17140,12117,12182,11043]),(236597,[10522,9200,9748,9559,8362,5025,10403,9858,9892,10667,12383,10879,8499,5023,11411,5631,6902,11933,10453,4860,11142,14633,15187,0,5438,8987]),(268085,[6187,19274,10924,9953,4306,9308,6907,12219,5186,11041,8659,11343,10013,12195,10488,10713,8439,14710,9624,7387,7087,14681,3905,16886,13466,13184]),(251434,[6844,9720,4639,8981,14350,7637,11815,13427,11628,13877,9328,13649,10352,2252,12925,4244,10371,10806,12967,886,14074,10380,12286,8689,7203,8104]),(301606,[9882,15623,12676,8032,18706,17975,15460,14127,8459,8779,11398,8835,4232,12332,9157,17260,11376,7979,12092,8337,17526,9314,11099,4798,11773,14379])]
private def n6_1 : LNR := [(281824,[15274,9832,7381,11650,10030,11749,10796,9906,9253,11150,12833,11689,10545,11109,9842,12583,10599,10503,8900,9933,12212,10126,11190,12409,11426,8904]),(278969,[6085,10037,17143,17433,15332,7123,11147,7236,11193,8544,13770,8365,12084,9252,9261,13333,7836,10799,8066,8864,8841,9568,13787,14502,12276,7092]),(265652,[7922,6685,10670,10818,4759,10071,17582,8290,14492,6901,8273,9491,8600,10724,11123,10506,12717,9875,11090,16333,12849,13606,4317,9820,12044,6094]),(295025,[11258,6652,10309,14219,15164,8822,6530,17745,14218,14105,13277,13447,10618,9005,9937,11653,7887,8080,11016,14580,12626,13777,4727,12776,6839,15758]),(277474,[10645,10129,15266,9570,11037,11763,6405,10737,10678,14754,9631,11125,13891,13986,13838,6694,14398,14970,6577,11908,14836,2122,7696,7644,8851,8323]),(291682,[10778,12649,8716,13558,7923,12130,13119,10394,12153,8218,11126,8919,12101,13141,10853,3743,5118,9669,16304,12497,14488,5341,15891,14151,12102,16600]),(292361,[10366,12641,14828,9731,13840,15243,14621,15975,4749,9482,7674,8033,8030,15057,8814,15220,9676,8812,12144,8109,17031,13245,11773,6895,9236,11136]),(320656,[13713,13515,9710,14818,13479,7137,8296,12607,9219,10010,13995,12750,11437,12728,15649,11012,15708,14386,19317,12552,10264,14364,11422,7055,17187,8326]),(303672,[17064,9426,17226,10039,11029,17587,9854,8645,14742,8013,6684,13773,11358,5278,16650,10691,13141,9059,11997,7127,9365,12422,13156,13442,12406,13498]),(304644,[10270,16593,11078,10174,11080,10480,14418,10237,7528,18648,7442,14523,16717,5344,9492,12061,9677,9064,9771,17972,11300,13691,12795,11022,12892,10375]),(244513,[7650,9348,7260,7203,10358,6141,13534,14354,11162,12368,12358,13016,8483,3790,11558,5470,10878,11688,10813,2496,10000,10539,13127,5121,6650,9148]),(274155,[8665,19922,11895,7735,6232,9551,8692,8159,7295,8429,9834,13078,7081,13359,12679,11290,11984,14724,9241,7826,7760,14676,5568,18399,7349,12732]),(323348,[13827,14009,8668,14381,12871,7828,8482,14776,9779,8238,14429,9951,12039,12397,16066,9204,17919,14663,17429,13949,10920,14926,13473,8020,17065,8039])]
private def n6_2 : LNR := [(282878,[15097,10298,7172,11679,10508,12958,10987,10243,10077,11545,12289,10320,11192,11576,10094,12144,10037,10777,8905,9507,11282,10562,10194,12784,12090,8561]),(281008,[5205,8457,16170,16828,15954,8468,11803,9183,9816,8223,15235,5656,11288,7272,10396,14586,8745,12177,7601,10228,8262,9123,13681,14136,13681,8834]),(318887,[12429,15349,8089,15600,14527,8810,8445,11409,9929,9503,14818,11331,10906,13032,17006,11169,16362,13643,18796,12736,9980,14281,11471,7585,13948,7733]),(296057,[10488,5777,11025,13131,13543,9125,6375,16817,12913,12116,15471,13266,11282,11501,11432,10350,9190,7112,10142,14638,12653,16143,5002,14106,6903,15556]),(281805,[11292,9925,15387,9553,11182,12122,8050,12032,9923,14165,9978,8259,15861,14334,12055,6836,14374,17204,6154,13256,12770,4016,7456,7604,8480,9537]),(288218,[12059,11860,8909,14435,8838,11325,14033,10977,9218,8764,10171,10774,10420,13370,11711,5270,4953,10165,15966,14705,10993,3408,14360,13490,10910,17134]),(299930,[10797,14313,13619,11146,14868,13777,14120,15910,7854,8298,6643,9721,7519,15210,8700,15498,12637,7491,10293,6924,18405,11966,13245,8246,10231,12499]),(278257,[6274,8585,8136,5363,7647,9419,4204,12220,14992,13084,5525,11339,13405,13536,10454,17493,8566,11389,13488,11299,10860,9897,15466,12248,12864,10504]),(294343,[15174,8099,17150,12581,8434,16100,10431,13384,12039,11782,7605,13925,10244,5200,14505,11147,15979,6820,14061,7262,5483,9436,11862,12595,11746,11299]),(308776,[11082,13674,11723,9451,13035,9469,15460,7663,6912,21067,9020,13354,12517,9964,13507,8485,9789,8920,7863,17040,11224,17207,16472,12336,11380,10162]),(287274,[5589,8581,9729,2949,6194,13225,6927,12849,16864,13141,11712,10493,10290,15287,8162,17614,9439,11085,15127,12877,9704,9770,18069,12966,10827,7804]),(289383,[12263,5436,11723,12506,12687,9240,4280,14650,11760,9722,16256,13425,11328,10929,8298,10912,11267,5503,8660,14712,13729,16322,7813,12230,6372,17360])]
private def n6_3 : LNR := [(282633,[14505,11135,7308,12736,9254,11600,10285,10886,11350,12707,11594,9956,9142,10188,12484,12876,10240,10979,7980,9872,11297,10933,11587,11633,10655,9451]),(297949,[10625,15560,14948,11524,13226,14992,12463,15014,7842,8461,7933,11120,5760,13763,8189,14999,11833,6369,10117,8634,19588,11666,14023,5726,11079,12495]),(312077,[12140,15940,8246,16079,13026,9247,5216,12035,9841,7071,13835,12240,11783,12136,14282,10138,17094,12682,17058,15447,10102,15027,12573,6194,14386,8259]),(301529,[10905,6026,10844,11419,15270,9259,7565,16646,14310,11952,15481,13321,7718,11292,9482,10444,12504,8452,11233,15029,13301,13936,7216,16852,5400,15672]),(280873,[9484,10187,15259,8899,12144,13987,6842,10286,11114,15116,11251,9943,10606,14778,14041,6331,14428,16110,7242,12465,13677,2341,7355,8777,9904,8306]),(285349,[9548,12376,8021,16293,7594,11749,12208,9518,10695,8424,10847,11095,10040,13816,12143,4775,6840,7624,15270,12996,13174,3801,14747,13537,11078,17140]),(257604,[8880,18320,10358,6880,8101,7644,8371,12960,6054,8657,10482,13353,8415,12179,9347,7583,13691,9247,8230,6114,4719,11101,6049,16430,12745,11694]),(280516,[4183,8096,8041,5612,9222,11757,4535,12281,15883,13245,6988,12885,11755,17151,10612,15229,9028,9745,13330,10708,8724,11105,17103,11892,13100,8306]),(312979,[16553,8396,18138,12350,11626,18008,10855,9990,14564,10583,5177,17550,11501,7025,15092,9213,12966,10235,13174,5863,8465,12473,12523,13859,14209,12591]),(298775,[15900,10920,16155,9334,13659,18416,12437,6630,17716,12506,8156,11971,11847,8102,13533,12319,10589,9005,13722,6799,2445,11703,8932,9161,12068,14750]),(286598,[15245,11780,18649,7590,9228,10211,8265,9378,11181,16048,11744,7282,11842,14111,9511,8068,12402,19227,7978,15284,11822,4242,9300,7894,7675,10641])]
private def n6_4 : LNR := [(275630,[13443,9498,7789,13055,10071,13172,9896,9387,8851,12269,11464,10478,9491,12630,8385,10366,11276,9824,9993,9998,10230,10775,10845,12474,10970,9000]),(274891,[5444,9722,16037,14969,17370,5782,10942,6160,10381,8254,14146,7297,13074,8698,7137,13630,10263,9987,8803,8608,9283,8050,13352,14442,13418,9642]),(274821,[10910,5166,9940,10403,7477,7884,18754,8693,14683,6785,7095,9708,9129,10263,9573,12217,13748,12302,11728,14321,12996,12179,5351,9577,15159,8780]),(264119,[11291,6340,11100,9354,7232,8180,16739,6598,13823,4703,5233,10241,8670,9924,10707,10206,12625,10925,10714,16911,13121,14051,5337,10535,11509,8050]),(279244,[5922,9755,16481,15384,18051,9160,10506,6731,9886,6370,11708,12745,15256,8682,8522,13236,7682,11758,9288,10409,8332,8705,12807,15697,10564,5607]),(295372,[9428,13752,10184,9138,16868,15525,15717,17721,7569,7708,8379,11440,8500,13871,10814,15283,11968,9254,10010,7129,17331,9807,11710,9033,7498,9735]),(303926,[12925,15607,8230,12947,17015,8446,6785,9963,9864,9063,10355,7757,12318,14590,16521,9455,15519,11875,18448,13595,8306,15866,10920,8590,10093,8873]),(295339,[10151,6780,12271,13374,13801,8297,6838,17638,13775,14652,13776,14774,13355,11108,5107,10763,7922,8175,12964,13372,11769,15205,3824,10741,9552,15355]),(317474,[14188,15582,11630,6706,11527,8504,18778,11590,8317,20009,12514,11691,16017,8249,11874,10245,12143,5619,8399,16191,12459,13033,14769,14665,13888,8887]),(307324,[12065,15399,10815,7234,11979,8402,17443,11939,7851,20302,10373,12370,15053,7838,11727,9493,11819,6050,7214,17606,11376,12755,14617,13892,12838,8874])]
private def n6_5 : LNR := [(277347,[15387,11204,9524,11510,9777,10698,9334,8548,9886,12333,11206,11269,9466,11752,8603,11025,10559,9463,10985,8760,11906,11328,10063,12676,11348,8737]),(277031,[7755,9701,18235,15127,15790,5761,10383,8066,9514,6392,13144,7013,12186,8481,11113,14347,6975,10947,8363,10319,9785,9803,13772,15620,11799,6640]),(261024,[8944,7337,9452,10279,8171,10010,16524,7945,14283,7152,6351,10278,5653,9702,9204,10977,11509,11513,10586,18371,10639,11892,4798,8781,13097,7576]),(267578,[9366,6053,9013,8519,9618,11673,17751,8147,14104,5834,6420,11293,9054,11136,8572,8925,13303,10563,10891,16165,10596,12406,5820,10248,14455,7653]),(285907,[10478,10773,9093,10836,9002,11693,15452,8396,8269,9759,12071,9008,11451,13633,13442,6468,5752,8528,18704,11800,11603,4717,13231,14716,9156,17876]),(295758,[11604,15495,14101,9036,17169,16704,14224,14377,7503,6947,8252,13134,6284,15771,7404,14848,10101,7759,9859,10321,14373,10697,13259,6207,8212,12117]),(319910,[12307,17595,9550,15215,15334,8800,10314,13374,14242,11771,13402,8536,9946,13093,16243,9845,14651,13106,19896,12516,9569,13289,10768,7901,13338,5309]),(300974,[16031,10044,16979,11983,7337,19142,11779,11984,13123,11773,11890,8339,10041,1094,15894,15452,13261,8130,14379,8271,6467,10720,10141,10380,11697,14643]),(245746,[8589,9418,7092,8826,11007,7962,11740,10960,12183,11003,10974,13228,8508,4629,9708,4344,6914,14351,9380,4605,11745,13978,16264,2719,5463,10156])]
private def n6_6 : LNR := [(277417,[14340,10006,8068,12805,10304,12904,9795,10114,9733,13034,10842,9266,8825,11698,8809,11688,9661,11285,9946,10306,10380,11169,11179,12019,10831,8410]),(268495,[5986,9710,17418,15346,14148,6517,11141,7641,9523,8587,15509,7996,10770,9027,9039,15347,9406,7840,8871,9693,5546,6778,12756,12743,12696,8461]),(265458,[9784,6733,10017,8809,8145,9443,17877,6989,14858,6588,7085,10223,8825,9605,6887,10211,13923,9629,11673,15429,13351,11854,4991,9388,15218,7923]),(274663,[11595,10049,17226,7001,11154,12693,7203,9547,10770,14484,11497,7050,13733,15127,12483,5047,12438,13485,6817,13133,12919,5531,6993,7138,9993,9557]),(280730,[10219,12096,8101,14963,7439,13830,13713,8130,11350,7560,11797,9937,14394,12502,10541,5821,5068,7394,16043,12736,11478,4345,12748,11852,9589,17084]),(306409,[8935,14566,13045,11736,16035,16517,15324,15020,8302,9767,9986,11885,4974,13840,10867,16019,10559,8492,9483,8234,18997,10692,12291,5580,12405,12858]),(271439,[8044,7151,6703,3215,6012,9554,3996,12517,12450,9941,11168,12063,13307,14510,14807,18525,8304,7631,9843,11654,8731,10263,15228,9106,14708,12008]),(284841,[8169,19540,11245,9198,7337,10311,10440,10649,8041,9840,10226,11656,7857,12302,10217,9048,10763,17325,7051,6775,7117,15668,6023,15845,15263,16935])]
private def n6_7 : LNR := [(281525,[15611,10778,8066,11926,10259,11483,10578,9080,11767,12637,11318,9913,9918,11519,9107,12726,11193,9982,10240,8488,11729,9715,10698,12135,11117,9542]),(277674,[6602,9423,16884,15853,16363,6211,11286,7278,10427,7456,13278,7405,14914,7783,9370,14653,7965,10462,9264,8618,10543,9020,11850,14551,13142,7073]),(300248,[10083,5481,10962,13394,14121,10001,7957,15158,14869,13685,16410,16016,12500,13259,7891,9877,9866,6547,11262,11826,11698,15264,4406,11787,9921,16007]),(287269,[8974,10178,15694,5866,11621,14812,8299,7149,11756,14655,13974,8035,14398,13057,13295,6678,15761,13883,8890,11282,17234,4614,7111,8431,11183,10439]),(298092,[12068,10293,9662,16016,7138,10365,15233,9677,10601,9322,10154,9821,12682,14396,11434,6193,5945,12070,16297,13053,12060,5623,15695,12094,10629,19571]),(289234,[6005,19556,8702,9870,5800,9894,11909,10444,9613,9014,11873,12453,11912,12719,8678,11073,15173,14960,7217,4298,9119,14445,6977,14992,14008,18530]),(275566,[8660,7459,8465,2182,7997,10482,4871,13684,14058,9882,8683,10125,12752,15479,13542,16304,5688,9462,10427,12189,8373,11807,17141,10886,14948,10020])]
private def n6_8 : LNR := [(287022,[14355,11615,8173,12368,10720,12990,9924,8868,11786,13054,11458,11102,10152,10957,10910,11564,9265,10996,9805,9433,13075,11878,10374,12901,11191,8108]),(315469,[13494,16805,7561,12278,14624,8511,8049,11946,12596,7154,14843,10376,13538,12031,13179,10355,17710,13349,18263,14164,9812,13105,12544,7457,12919,8806]),(303573,[10392,6024,10572,10619,15408,8978,9404,19325,15932,13346,13692,13787,12470,10001,9652,8942,9661,10127,12190,11962,13842,14437,4971,15686,6714,15439]),(277816,[13621,9734,16047,5517,12034,9725,7400,9052,9460,14833,10907,9621,15142,14132,14556,9014,11545,16977,8110,10947,13324,2319,5262,7202,10466,10869]),(236041,[9995,7792,7777,7833,9525,5420,12185,9521,10410,11108,12575,7970,8739,5570,10392,5355,10237,12172,9981,3314,10242,14128,15809,3517,4059,10415]),(289108,[13523,8928,17996,14300,7864,17710,8375,11486,13250,13632,6313,9122,9984,2716,14663,11292,13912,7692,14123,8273,6279,11830,10506,9938,11224,14177])]
private def n6_9 : LNR := [(281308,[14842,10159,8401,12131,10422,13028,10864,9964,9699,12699,10930,8513,11408,11283,8327,11875,9857,12163,11387,9335,10259,12176,9868,11928,10746,9044]),(290197,[6623,10041,17461,14882,14646,7278,12832,8362,11372,7711,17152,8015,14335,9423,9056,15392,9132,12277,9017,9694,7808,9602,13387,16124,10724,7851]),(265172,[8232,6209,9590,9701,7957,10978,15978,6392,13991,5930,7450,10718,5271,9027,8704,10157,14687,12468,10527,17649,13272,12084,5302,11095,13277,8526]),(284275,[9866,10181,17462,11118,8848,13873,8148,11392,10589,15520,11237,6075,15044,16476,16243,7007,10936,15782,4809,12007,12169,7387,6973,3958,11172,10003]),(312585,[14920,9837,18205,13011,8638,19331,10378,12497,14706,10878,7958,17750,10567,4656,15553,11626,11957,11331,13969,9491,8320,10720,12256,13990,10233,9807])]
private def n6_10 : LNR := [(282843,[14006,8834,7697,10129,11142,13449,11223,9511,8104,12056,12443,10853,10391,10947,9909,12312,9949,13014,11431,10027,10705,11328,10410,12856,10729,9388]),(269564,[9299,10001,15317,12787,18625,6178,11173,7972,10976,5718,10914,4770,14369,8305,7034,13200,9596,11339,6774,9678,7904,7485,14109,16236,11434,8371]),(316423,[12175,5097,12385,12866,14497,9377,8591,16732,14793,13203,17957,12851,10252,12648,6227,6987,10734,10751,9768,13294,13171,17835,8785,12957,14076,18414]),(282694,[5237,6630,6015,8843,9180,9234,6905,12774,14947,15337,5737,9713,9867,14686,11696,17890,12300,12135,10609,11293,9387,8471,17758,11258,11198,13594])]
private def n6_11 : LNR := [(277647,[13050,11354,8398,11214,10485,12863,10922,7347,10476,12237,10888,10085,12094,11556,8602,13474,11652,9412,12194,9218,9770,11217,9985,9817,8626,10711]),(297759,[13047,16215,5565,13551,16463,12356,6300,14792,9132,4427,13942,6764,12043,8660,13902,9020,14582,13650,15383,18311,7793,13531,11466,7923,11354,7587]),(290898,[9977,20011,11283,10114,5041,8488,12971,12650,12433,8329,12668,14235,8821,14496,10409,11930,11486,13925,5350,7398,6393,14545,8028,14523,10387,15007])]
private def n6_12 : LNR := [(293020,[12647,10400,9793,13952,10151,11497,11376,11505,10116,11963,8870,14573,11690,10306,9778,13053,9714,14498,9776,12284,10684,10858,12357,10264,9570,11345]),(267660,[10084,9773,8086,15768,8210,8835,13981,8818,6414,9058,10675,12260,10303,16088,9812,5924,9611,4943,18116,11190,8649,965,12018,13566,9836,14677])]
private def n6_13 : LNR := [(284736,[11204,10217,7936,11155,10044,13674,11244,8736,9590,11470,13857,10561,14717,10266,11251,13281,11645,11783,10437,9303,11096,10483,9348,10752,10509,10177])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 67108864 11015 3154585850 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 67108864 11015 3154585850 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 67108864 11015 3154585850 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,2,3,5,6,7,8,9,10,11,12,15,16]
private def cSh7 : LNN := [[11,0,1,1,2,3,4,5,6,7,8,9,7,11],[0,11,0,1,6,2,3,4,5,11,7,8,8,7],[1,0,11,0,5,6,2,3,4,10,11,7,9,8],[1,1,0,11,4,5,6,2,3,9,10,11,10,9],[2,6,5,4,11,0,1,1,0,2,3,4,7,8],[3,2,6,5,0,11,0,1,1,6,2,3,11,7],[4,3,2,6,1,0,11,0,1,5,6,2,10,11],[5,4,3,2,1,1,0,11,0,4,5,6,9,10],[6,5,4,3,0,1,1,0,11,3,4,5,8,9],[7,11,10,9,2,6,5,4,3,11,0,1,2,3],[8,7,11,10,3,2,6,5,4,0,11,0,6,2],[9,8,7,11,4,3,2,6,5,1,0,11,5,6],[7,8,9,10,7,11,10,9,8,2,6,5,11,0],[11,7,8,9,8,7,11,10,9,3,2,6,0,11]]
private def cU7 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(4,10,13,20000),(4,10,13,20000),(5,9,13,20000),(5,9,13,20000),(7,11,12,20000),(7,11,12,20000),(8,11,13,20000),(8,11,13,20000),(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(2,11,12,20000),(2,11,12,20000),(5,9,13,20000),(4,10,13,20000),(2,10,13,20000),(2,10,13,20000),(4,10,13,20000),(3,9,11,20000),(3,9,11,20000),(7,11,12,20000),(8,11,13,20000),(2,11,12,20000),(3,11,13,20000),(2,11,12,20000),(3,11,13,20000),(8,11,13,20000),(7,11,12,20000),(2,10,13,20000),(3,11,13,20000),(6,13,13,20000),(6,13,13,20000),(3,11,13,20000),(2,10,13,20000)],[(3,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(3,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000)],[(7,9,13,20000),(7,9,13,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(7,9,13,20000),(7,9,13,20000)],[(7,9,12,20000),(7,9,12,20000),(8,9,13,20000),(8,9,13,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(7,9,12,20000),(8,9,13,20000),(7,9,12,20000),(8,9,13,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(115751,[4058,5259,4364,4196,5121,3733,5376,4786,3873,4616,4466,5235,4356,3784,4438,3639,4572,4283,3988,5084,4837,4021,4180,4447,4508,4531]),(104767,[4520,4206,4425,2697,2544,5522,2677,2949,3609,4502,2804,5290,5132,3674,5553,1915,3691,2941,5297,5768,4001,4723,5770,5343,3864,1350]),(107620,[3975,3102,3812,5106,4374,5766,4144,5919,2442,4153,6791,3081,3810,6283,3520,4267,2297,3609,5731,5719,4132,2053,3132,4575,2691,3136]),(111810,[3949,2343,4865,6647,4200,6144,4488,6169,2634,3283,6277,3789,4311,5941,3653,4382,2532,2595,6174,4700,4859,2867,3226,4502,3290,3990]),(108745,[2149,2943,2678,3847,4970,5082,3400,5929,3479,4948,2417,3191,4986,5195,5769,5513,5827,5407,1502,3117,4027,4344,4044,6025,3902,4054]),(92737,[4109,3090,5287,4302,4076,3687,3610,5500,3653,3033,1854,3645,3174,2448,1328,2790,5987,4099,2593,5270,2760,1902,4699,2477,3429,3935]),(106334,[5751,4653,2487,4914,4462,5339,3706,4110,4958,5881,3883,5702,2741,3724,2857,2333,3920,6288,5599,1415,3536,4240,2716,4067,3476,3576]),(103218,[4544,1491,1723,2141,3969,3847,4834,2468,3442,3095,6633,5898,2769,3762,4474,4898,4634,4006,4001,3487,4569,3452,6033,3021,3962,6065]),(111764,[2867,5183,3724,4162,2698,4795,4724,5280,5791,2270,5707,3757,5098,2817,2224,5507,3622,5365,4180,3269,4594,6132,5626,3496,6303,2573]),(114106,[5347,3510,6418,4015,4542,3378,2723,4425,6370,4475,3449,6451,4280,5370,4398,6567,2352,4243,3308,5091,1754,3735,3869,4812,4678,4546]),(102628,[4505,4624,2835,3966,2421,1460,3632,4681,3885,6753,4505,2924,5213,4042,3126,4294,5371,501,4911,3033,3330,4280,3513,4179,5538,5106]),(101308,[2067,4281,6857,4767,2049,3140,5032,3157,5976,4713,5831,3263,2583,5010,6355,2371,4641,4155,2171,2396,4957,3664,2787,2498,2773,3814]),(116650,[4948,3981,6082,3537,4401,3373,3274,3642,6338,4364,3796,6049,4864,5322,4685,7386,3789,4999,5490,5206,1679,3118,3819,3631,4273,4604]),(107794,[5170,5678,3723,4576,6689,5786,4676,2581,4061,2528,3265,748,3684,4101,6192,2966,2563,3832,4107,4125,2068,5152,4266,2867,6452,5938])]
private def n7_1 : LNR := [(111659,[3763,5066,4101,3946,5766,3992,5117,3819,3818,4847,4431,5223,4130,4411,3627,4288,4428,3598,4039,4724,4721,3758,3954,4070,4406,3616]),(104802,[2340,3201,3888,3060,3151,5831,2458,2670,4615,3881,2941,5564,5073,3935,5604,2251,4237,2414,6281,5178,4122,5165,4990,4678,4696,2578]),(108945,[3801,2438,3633,6187,4404,5430,4741,6494,3498,3693,6659,2938,4700,3606,4311,4316,2197,3163,6196,4910,4236,1934,3588,4795,3244,3833]),(114042,[3531,5989,3910,3492,2442,4639,5272,4862,5339,2105,5700,2850,4652,3919,2345,5085,4503,5899,3974,4825,4234,6076,4848,4617,6249,2685]),(106525,[2498,3284,2775,4274,5046,4432,3204,5189,2498,5013,3286,3379,5133,5660,5473,5009,5364,5535,1631,3050,3020,4627,3875,6268,3599,3403]),(91888,[3047,2430,4908,3838,4330,3068,3926,4495,3165,3011,2406,3334,3456,3521,1620,2631,6115,4661,4249,5248,2207,2701,3935,1668,3887,4031]),(115599,[5520,4668,3018,6057,3731,5903,4194,4460,5252,5662,3594,5828,2355,3377,3609,2817,5687,5989,5746,2670,3656,4783,2736,4833,4082,5372]),(104330,[5603,2017,2219,2325,3539,3863,5064,2301,3369,3501,6421,5428,3132,3174,4487,4542,4385,4516,2811,4135,4107,3617,6406,4157,3216,5995]),(106435,[4501,5439,3499,4538,6466,5747,3518,3015,3509,4259,3520,1169,2986,4687,5364,3818,1591,4446,4493,4451,3061,5547,4590,1832,5061,5328]),(114812,[4793,2945,5908,4264,4373,2755,3025,3981,6637,4027,3924,6147,5453,4980,4629,6458,3194,4653,4122,5921,2031,4580,3117,3682,4053,5160]),(109442,[4985,4087,4133,4182,2269,1626,4389,6212,3404,6916,4254,3448,4622,3828,3506,3558,4207,1177,4089,3506,4071,5934,4653,4605,6158,5623]),(100388,[3862,4685,3566,4372,2548,2129,3800,4471,3783,5108,4017,3578,4463,4635,2887,3449,3556,359,3782,2497,2941,3797,3731,5643,6432,6297]),(119075,[5782,4472,6174,4569,4200,2680,3496,4160,5170,4026,4088,6385,6418,5259,5606,6758,4056,4927,5494,4437,1489,4268,4625,2620,2915,5001])]
private def n7_2 : LNR := [(112213,[3807,5002,4404,4501,5830,3713,4984,3446,4040,4815,4457,4600,3455,4017,3796,4230,4685,3581,4056,4801,4308,4336,4526,4787,4328,3708]),(103395,[2489,3276,3974,3506,2829,5514,2256,2357,4408,4144,2681,5448,5036,4428,5255,1885,3899,3027,5652,5476,4140,4777,5460,4963,4243,2272]),(104868,[5381,2622,2634,1982,3426,4726,5572,2449,3593,2737,5589,5189,3079,4040,4290,4750,4491,3749,3245,3344,4599,2934,6492,4463,2961,6531]),(112778,[3836,6158,3386,3840,2514,4702,5123,4579,5221,1679,5723,3038,5193,4098,2213,5502,4884,5592,4373,4225,4150,5728,4908,3810,5798,2505]),(104838,[2355,3237,2533,4655,5119,4358,2372,5361,3566,4071,3563,3604,4646,4842,5628,5286,5599,4972,1292,2365,3268,4423,3827,6508,3884,3504]),(91605,[3808,2174,5337,4484,4183,3360,3868,4646,3444,3217,2117,3316,2943,2672,1380,2655,5135,4633,2949,5431,2487,3022,4586,2117,3846,3795]),(112381,[5559,4597,2291,5793,4032,5999,4798,4757,6136,5588,3254,6187,2923,3828,3135,2272,3849,6146,4902,2678,4077,3788,2625,4225,4067,4875]),(100004,[3152,4767,3506,5522,3361,1353,4081,2918,4037,1749,2070,3851,3874,4363,3951,5411,3149,4177,4815,4508,6626,5140,2511,4492,1164,5456]),(107867,[4604,5478,3446,4642,6123,4479,2938,4417,4030,3446,4191,1817,3807,3290,6540,2687,1692,4536,3441,4348,3414,5180,4774,2675,5957,5915]),(115261,[5688,3534,6008,3150,3950,2947,3814,4286,6603,5175,2827,5290,4584,4922,5081,7285,2305,5320,3991,6097,1767,3168,4069,4331,4906,4163]),(108574,[3580,4094,6779,4669,3085,2901,4655,2906,5728,5697,5599,2138,4356,5255,5601,2659,5196,4961,4341,1549,5338,3306,4951,2721,2985,3524]),(107924,[4890,3760,3624,3609,2010,1755,3460,4884,2871,7266,4700,3610,5044,3726,2976,3932,4650,2032,4774,4116,4270,5444,2823,4670,6715,6313])]
private def n7_3 : LNR := [(112167,[3478,4733,4337,4810,5855,3749,4545,4009,4082,4370,4479,4876,3365,3599,3985,4579,4525,3572,4044,4291,4539,4585,4885,4538,4730,3607]),(112626,[6445,4738,3365,5082,3985,5887,4535,4631,5100,6094,3151,5733,2419,3732,3135,2281,4765,6183,5295,2087,3785,4974,2944,4982,3228,4070]),(108509,[6001,2038,3067,2579,3688,4174,5539,1946,2889,3214,6081,5207,3329,4401,4169,4476,4857,4406,3048,4389,4407,4209,6124,4706,3040,6525]),(110756,[4205,5400,3628,3812,2446,5184,5250,4387,5228,2110,5753,2986,5874,3771,1632,5149,4027,5857,3191,4198,4684,5545,4413,3689,6069,2268]),(106709,[2467,2713,2126,3870,5298,4770,3284,5896,3381,4708,2591,3339,5191,5430,5851,5544,6034,5289,1649,3344,3880,4623,3349,4820,3419,3843]),(92131,[3997,3384,4863,4325,4389,2758,4042,5357,3795,2749,1799,3322,3506,2486,1736,2251,5637,4174,3333,5172,2322,2550,5040,2076,3096,3972]),(107261,[3847,3239,7208,4183,3073,2807,5046,3365,6426,4950,5547,2172,3190,4741,6954,2917,5222,4071,3139,1748,5578,4079,3621,3441,3756,2941]),(100852,[3883,5936,3516,4640,3163,1783,3376,3006,3403,2999,2175,3190,3016,4058,3959,5697,2825,5261,4786,4828,7140,2766,3206,4881,2693,4666]),(106986,[5001,6173,4429,2947,6681,5922,2345,3914,3548,3002,3369,1742,2963,5071,5747,2962,2273,3572,4526,4165,3195,5356,3852,2391,5286,6554]),(101948,[3447,3946,4531,4533,3219,1806,2549,2909,2541,3043,2554,3914,3082,2993,4080,5380,3207,6571,5640,4241,6919,4117,2256,5254,4204,5012]),(101790,[1685,4901,6481,3750,2198,3958,4716,3142,5835,5365,6135,3624,2253,3670,6323,3281,4810,4133,2589,3421,4353,2089,2667,2768,3674,3969])]
private def n7_4 : LNR := [(111650,[3447,4794,4419,3916,6024,3987,4567,3666,4011,4738,4753,4904,4733,3297,3726,3960,4486,3966,4239,4385,4681,3729,4040,4457,4557,4168]),(101152,[3205,3648,3329,3007,2525,5765,2489,2338,4539,4365,2627,5132,5073,3397,5368,2671,3835,2401,5326,5878,4222,4634,5173,4505,3913,1787]),(110881,[4152,2657,4533,5737,4407,5401,4360,7055,3778,3836,6391,3232,3717,4158,4005,4267,2309,2818,5571,5668,4709,3306,3656,5017,2302,3839]),(110176,[4109,2423,4214,5641,4470,5117,5226,6766,3837,4100,6455,3010,4154,4601,4074,3712,1835,3079,5710,5356,4171,3134,3773,5200,2305,3704]),(107578,[3859,3486,3201,3508,2735,5311,3235,2852,4197,4278,2555,5495,5844,4432,6014,2161,4050,2692,5926,6137,4771,4865,5194,4185,4498,2097]),(99669,[2422,3352,2639,2234,4809,5025,3101,5824,3079,4102,2884,3476,5274,4557,5050,4765,5277,4449,1566,2484,2897,4419,2883,6365,3150,3586]),(96468,[4556,2571,5184,4745,4897,2918,5240,4774,2922,2431,1839,3128,3252,3072,2719,2914,6150,3943,4486,4949,2052,3056,4565,2609,4326,3170]),(116608,[5827,4743,3349,6433,4030,5819,3802,3678,6402,5984,3468,4465,3759,4147,2741,2806,5432,6126,5886,1901,3179,4354,4651,5428,3018,5180]),(114771,[6041,3755,5161,3991,4345,2547,4038,4279,6535,3806,3995,6329,5703,4998,5548,6312,3008,5060,3926,5506,1505,3155,2988,3788,4211,4241]),(106409,[5655,5418,2650,4147,2875,2205,3603,5125,4065,6546,4196,2890,4854,5028,3052,4938,5140,0,4229,3442,4262,4284,3931,3542,5622,4710])]
private def n7_5 : LNR := [(110842,[3525,4754,4616,3700,6104,4253,5031,3588,4100,4730,4265,4893,4137,4163,3344,4156,4199,3610,4195,4164,4509,3984,4117,4441,4546,3718]),(103389,[3284,3972,3312,3617,2651,5343,3136,2653,4085,3585,2832,5526,5222,3765,5989,2102,3972,2443,5698,5452,3909,4880,5293,4478,4097,2093]),(112676,[4374,2361,4440,5253,4797,4893,4427,6626,4371,3672,6393,2464,4084,4577,4049,4044,2799,3292,6298,5546,4646,3040,3955,5896,2578,3801]),(115483,[3944,2629,4797,5271,4581,5809,4289,6968,3857,4261,6224,2575,3441,4835,4541,4658,3152,3321,6580,5440,4840,2701,4545,5411,2779,4034]),(108798,[4678,5692,3815,3630,2306,5106,5660,4402,4533,1178,5654,3178,4481,5032,2073,4997,4050,5154,4271,3415,3280,6000,4428,3994,6105,1686]),(108454,[3073,3093,2555,4391,5268,4541,3562,5132,2898,4638,2967,3177,6199,5985,5306,5378,5888,5322,1934,2661,3618,4450,4121,5538,3384,3375]),(94657,[4090,2132,5275,5584,4675,2964,2464,4465,3292,2555,2508,3701,3279,3319,1544,2708,5983,4541,3119,5263,3496,2286,4300,2458,5099,3557]),(108109,[5382,5918,4122,3389,6541,5676,2191,3619,4145,2662,4174,1686,3994,4271,5776,2792,2971,3820,3687,4505,3909,5541,3808,2436,4529,6565]),(118764,[5623,4126,5650,3945,4318,2196,3425,4969,6333,4667,3546,6171,4304,5033,5523,6563,2787,5590,4595,5498,1877,3820,4643,4476,4908,4178])]
private def n7_6 : LNR := [(113384,[3605,4833,4588,3819,5958,4233,4902,3701,4439,4371,4414,4628,4428,3782,3744,4062,5112,3563,4376,4424,4885,4024,3937,4781,4403,4372]),(104675,[4072,3807,3884,4151,2644,5501,2874,2284,4313,3340,2586,5525,4683,4052,5647,2555,4186,2332,5012,5663,4095,4849,5345,5583,4223,1469]),(110042,[4112,2448,4622,5314,4405,5718,4315,6014,3653,4174,6565,2250,3508,4682,3481,4567,2638,3288,6033,5575,4275,3314,3834,5438,2074,3745]),(108136,[5718,2366,2843,3644,3889,4279,4264,2449,2429,2427,6418,6217,4396,3450,4752,4925,4982,4082,3886,3363,4024,4376,5805,2980,3280,6892]),(113927,[3776,4754,5028,3205,2268,5146,4797,5219,4438,1567,5419,3458,5209,3815,2598,5196,4255,6233,4456,3325,4794,6021,4692,4274,6953,3031]),(106157,[1984,2928,2374,4685,5725,4425,3081,5963,2811,4676,2635,4199,5010,4906,5745,6149,5325,5000,1794,2246,3704,4839,4430,4968,3794,2761]),(102048,[4722,4893,3839,4873,3356,1268,3903,2893,3143,3456,1699,2774,3905,3072,3713,6012,2983,5073,5033,4487,7238,4465,3381,5259,2193,4415]),(108551,[4564,5170,3514,3941,6310,5705,4275,3180,3602,3901,3062,876,2543,4132,6457,3743,2309,4459,4143,5141,3010,5589,4548,2332,5944,6101])]
private def n7_7 : LNR := [(110055,[3944,4628,4521,3986,6159,4224,4912,3438,4109,4542,4377,4635,4414,3541,3364,4351,4369,3466,3829,4127,4624,4486,3842,4439,4101,3627]),(103455,[3774,3358,3383,4279,2520,5555,3117,2334,4720,3191,2437,5382,5651,4208,5363,2393,4164,1949,5113,5655,4647,5326,4477,4621,3776,2062]),(114011,[7030,3547,3523,4962,3702,5129,3734,3993,4289,5949,3246,5288,2914,3036,3766,3066,4864,7001,5804,3159,5137,4639,1458,5110,5001,4664]),(104032,[6139,2358,2389,2417,4008,4783,4730,2768,3651,2317,5173,5518,2547,4730,4119,5237,4063,3457,2794,3173,4728,3035,5985,3925,4166,5822]),(110303,[3212,4960,4601,2606,2319,5088,5211,5841,4718,1737,5305,4070,5441,3379,2433,5188,4038,5715,4813,2978,4229,6469,4230,3106,5569,3047]),(99758,[3149,4023,6308,4238,2553,3469,5218,2789,5533,5153,5419,2488,2270,4670,6361,3364,4755,3767,2765,2185,5111,3612,2289,2322,3311,2636]),(103868,[3102,6179,3782,5080,3469,2066,3334,3484,4174,2580,2089,3378,3631,3174,3994,5130,3258,4923,4630,4461,7084,4149,4260,5004,1418,6035])]
private def n7_8 : LNR := [(114114,[4232,4645,5034,4310,5907,4195,4834,3834,3787,4567,4535,4707,4861,3670,3731,3852,4913,3721,3832,4297,4928,4669,4147,4560,4168,4178]),(97536,[4217,3151,4700,4340,4505,3943,4145,5625,3213,3277,1629,3738,2380,2857,2597,3938,6487,3821,3753,4940,3960,1674,5204,1279,4887,3276]),(108289,[6513,5048,2613,5013,4082,5941,3878,4401,5238,4631,3153,5567,3141,3436,3065,2686,4610,5965,5467,1756,3351,4401,2189,4686,2935,4523]),(105326,[4534,1771,2720,2816,3568,4731,6105,2148,3986,2243,5170,5349,3611,4349,4313,4230,4392,3476,3154,3240,3883,2662,5417,4998,4878,7582]),(101330,[4563,3425,3368,3491,2552,1679,3725,5686,3414,6913,4207,3836,4216,4250,2995,4089,3648,716,3820,3341,3433,6473,3184,3589,5482,5235]),(103511,[4092,4023,7022,4051,2706,2256,4349,3354,5846,4694,5564,2363,2669,5215,6314,2093,5001,4347,3306,1822,5675,3434,3899,3370,3432,2614])]
private def n7_9 : LNR := [(112176,[4002,5363,4510,3420,5069,4519,4798,4539,4642,4126,4614,4719,5213,3614,3933,3501,4165,4120,3753,4852,4978,3748,3630,3810,3959,4579]),(102941,[4881,4719,3968,3878,2313,4920,2954,2306,3137,4339,2710,5599,5127,3566,5868,1731,3338,2904,3974,5822,4084,4330,5629,5649,4236,959]),(107263,[3402,3251,3913,6198,4275,5513,4423,6179,2178,3516,7155,3435,3921,4208,4510,4819,2576,2516,6324,4679,3693,1647,3310,5220,2972,3430]),(111696,[2572,3693,2416,3836,4978,5322,3604,5499,2881,5190,2852,3148,5517,6098,6161,5760,6277,5668,1903,3106,4290,3313,4015,5193,3794,4610]),(92134,[3421,1973,4268,4103,4241,2299,3891,5460,3740,3213,2689,3177,2834,3017,1172,2028,5848,5221,3052,6683,2567,2918,5010,1859,3765,3685])]
private def n7_10 : LNR := [(109815,[3823,4716,4494,3804,5984,3940,4663,3397,3400,4924,4739,4944,4448,3762,3451,4402,3921,4127,4382,3953,4550,4206,4090,3875,4276,3544]),(104750,[4381,3363,3065,4011,2449,6056,3716,2144,4332,4865,2456,4956,6193,2339,6261,3426,3827,2748,5407,5537,4551,4100,4892,3767,4264,1644]),(111426,[4091,6143,5442,3910,1860,6121,4998,4576,4370,2118,4929,3505,4933,3814,1541,5715,4225,4687,2374,4430,4162,6377,4139,4034,5724,3208]),(107474,[3228,3718,2630,3257,4755,4779,4281,5693,1985,4833,3027,3649,6001,6297,5552,4562,5513,5681,1452,3555,3722,3909,2995,5402,3229,3769])]
private def n7_11 : LNR := [(105365,[4176,4024,4332,3425,5248,4114,4442,3127,4249,4694,4169,3775,4805,4370,2746,4466,3875,3529,3920,3930,4969,4166,3091,4349,3626,3748]),(105452,[6619,2497,1932,2259,3562,3530,4882,1883,2824,3006,7249,5663,2422,4777,4066,3835,4756,4809,2699,4917,4075,4339,6141,4451,2765,5494]),(113723,[4349,5619,5874,4400,2274,5818,4848,5364,3076,1380,5053,4652,5091,4442,2375,5164,3890,5107,3099,3296,5247,6015,4407,3804,6243,2836])]
private def n7_12 : LNR := [(110070,[3362,5299,4481,3453,4853,3907,5178,4626,3627,4917,4268,4921,3926,2951,4497,3927,3664,4306,4008,4476,4274,3692,4815,4103,4325,4214]),(106501,[2818,3836,2021,4147,2787,5514,3870,2733,5836,4660,2304,6197,5794,5793,4406,1569,2864,3215,4812,5881,5287,4656,5242,3604,4501,2154])]
private def n7_13 : LNR := [(103023,[3431,4174,4455,3597,5356,4013,3770,3388,3546,4851,4381,4365,4020,4187,2876,4321,3012,4142,4357,3050,3897,3853,4304,4153,3942,3582])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 3072 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 9437184 4131 443694186 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 9437184 4131 443694186 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 9437184 4131 443694186 cN7 5 9 = true := by decide
private def cP8 : List Nat := [0,1,2,4,5,6,7,8,9,10,11,12,15,16]
private def cSh8 : LNN := [[11,0,1,0,2,3,4,5,6,7,8,9,7,11],[0,11,0,1,6,2,3,4,5,11,7,8,8,7],[1,0,11,1,5,6,2,3,4,10,11,7,9,8],[0,1,1,11,3,4,5,6,2,8,9,10,11,10],[2,6,5,3,11,0,1,1,0,2,3,4,7,8],[3,2,6,4,0,11,0,1,1,6,2,3,11,7],[4,3,2,5,1,0,11,0,1,5,6,2,10,11],[5,4,3,6,1,1,0,11,0,4,5,6,9,10],[6,5,4,2,0,1,1,0,11,3,4,5,8,9],[7,11,10,8,2,6,5,4,3,11,0,1,2,3],[8,7,11,9,3,2,6,5,4,0,11,0,6,2],[9,8,7,10,4,3,2,6,5,1,0,11,5,6],[7,8,9,11,7,11,10,9,8,2,6,5,11,0],[11,7,8,10,8,7,11,10,9,3,2,6,0,11]]
private def cU8 : LU1 := [[(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(5,9,13,20000),(7,11,12,20000),(7,11,12,20000),(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(2,11,12,20000),(2,11,12,20000),(5,9,13,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000)],[(3,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000),(8,11,12,20000),(8,11,12,20000),(3,9,11,20000),(3,9,11,20000),(8,11,12,20000),(8,11,12,20000),(6,9,13,20000),(6,9,13,20000)],[(3,9,11,20000),(3,9,11,20000),(6,9,12,20000),(6,9,12,20000),(7,9,13,20000),(7,9,13,20000),(4,11,12,20000),(4,11,12,20000),(5,10,12,20000),(5,10,12,20000),(4,11,12,20000),(4,11,12,20000),(8,12,13,20000),(3,9,13,20000),(3,9,13,20000),(8,12,13,20000),(8,12,13,20000),(7,12,12,20000),(3,10,12,20000),(3,10,12,20000),(7,12,12,20000),(8,12,13,20000),(3,9,11,20000),(3,9,11,20000),(6,9,12,20000),(7,9,13,20000),(3,9,13,20000),(3,9,13,20000),(6,9,12,20000),(7,9,13,20000),(5,10,12,20000),(3,10,12,20000),(3,10,12,20000),(5,10,12,20000)],[(8,10,13,20000),(8,10,13,20000),(4,9,13,20000),(4,9,13,20000),(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(4,9,13,20000),(4,9,13,20000),(8,10,13,20000),(8,10,13,20000),(6,11,12,20000),(7,11,13,20000),(6,12,13,20000),(6,12,13,20000),(7,11,13,20000),(6,11,12,20000),(6,12,13,20000),(6,12,13,20000)],[],[],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[]]
private def n8_0 : LNR := [(73242,[2592,3031,3136,2737,2882,2767,3220,2774,3004,2673,2778,2748,3137,2680,3483,2242,3096,2847,3633,2495,3078,2139,3177,2125,2112,2656]),(71556,[4006,2959,3630,2016,2014,3598,3094,3360,1473,2493,4094,2424,3377,3329,3655,2531,2539,3106,1662,1566,2319,2619,1175,2305,3643,2569]),(76922,[2289,849,3612,1465,3286,3302,3355,2592,2570,1914,3385,3738,1327,3580,3031,3211,4846,3440,2667,3825,3079,2931,3419,3411,3127,2671]),(71539,[4187,3240,3908,2118,1939,4141,3239,3389,1844,2772,3489,1663,3201,3122,3472,2923,2570,3294,1557,1982,2000,2381,1430,2491,3392,1795]),(72391,[1152,2923,2397,4341,1354,2654,2753,2851,2455,3046,3637,2808,2642,1728,4117,2395,2962,2642,2071,3526,3138,2737,2293,4622,2397,2750]),(70703,[2161,2265,2547,2223,2941,2458,2551,2209,4476,4007,2498,4043,2803,3728,2839,2391,1991,3520,2394,3376,1704,3790,1416,1943,1825,2604]),(68919,[3875,1981,2932,3708,3314,1963,1719,4520,2929,2273,2840,1948,1749,3963,2229,1898,2497,1114,3059,2692,2059,3006,3151,3156,1897,2447]),(73892,[2548,3185,2423,2785,4015,1643,2748,2355,2545,1866,2189,1654,3737,2832,3138,5174,3112,3310,3620,2063,2770,4075,2319,3448,2608,1730]),(70806,[2124,3895,2110,2254,2902,3080,2506,1448,1616,4090,2835,1431,1444,3513,2520,2352,2442,2865,2996,2082,3293,3368,3528,2416,3357,4339]),(78574,[3189,3078,1729,2852,1275,2631,2955,3869,4209,2111,3055,3583,2553,3344,3572,3859,1664,3473,3104,2473,2490,3114,4813,2315,4236,3028]),(83461,[2565,3144,3150,4032,3414,3914,2126,2910,2977,3866,3325,3026,4732,3869,1889,2717,3335,2462,4142,3827,2885,2451,2790,2967,4623,2323]),(76062,[3760,3590,3616,2098,3610,2511,2510,3805,3795,3638,1448,3202,1942,838,3082,2820,3586,2155,2672,2607,3748,2726,1728,3074,4033,3468]),(80445,[3214,3346,2078,3740,2092,2334,3228,4283,3440,2532,2923,3569,2370,2550,3364,2653,2379,4525,2739,2312,2405,4195,5027,2237,4354,2556]),(66894,[2497,902,2712,3348,3116,3597,4398,2293,2432,3090,2916,3365,2768,1240,969,3562,1490,1785,2624,1869,3107,2476,2994,2123,2880,2341])]
private def n8_1 : LNR := [(72134,[2424,2714,2950,2625,3077,2651,2655,2998,2946,2757,2763,2486,3320,2491,3609,2492,2854,2878,3384,2461,3104,2116,3347,2002,2362,2668]),(70474,[4106,3009,3399,1945,1741,3330,3189,3001,1281,2008,3975,2731,3579,3511,3430,2343,2399,2855,2057,1894,2057,2792,1058,2266,3734,2784]),(78248,[2618,990,3808,1241,3218,3602,3084,2730,2342,2364,3103,3753,1828,3568,3471,3506,4397,2864,2615,3746,3464,3358,3865,3510,2555,2648]),(70042,[1599,3714,2796,2469,3046,3363,2554,1308,2352,3629,2876,1015,936,3435,2247,2359,2250,3062,2784,2065,3533,3717,3418,2388,3569,3558]),(73061,[1144,3046,2345,4128,1251,2786,2967,2664,2469,2950,4007,2663,2776,1940,4037,2526,2663,2142,2721,4207,3565,2747,1881,4236,2505,2695]),(71114,[2012,2210,2307,2924,2895,2551,2586,2543,4210,4260,2208,4063,2884,3644,3043,2424,2019,3740,2116,3637,2001,3945,1195,1342,1842,2513]),(68003,[3932,2129,2523,3336,2608,1755,2260,4173,3088,2372,2917,1788,1699,4264,1547,1988,2990,1105,3498,2912,2573,2839,2853,3038,1586,2230]),(74807,[2638,3337,2161,3368,4249,1903,2581,2152,2583,1961,2387,2077,3327,3268,3329,5405,3084,3281,3279,1868,2448,3431,2152,3895,2579,2064]),(66784,[3129,1470,2411,3948,2760,2420,4096,1650,2573,3657,3088,3360,2620,1347,1047,4221,2481,1888,1966,2016,2805,1499,3209,2024,2796,2303]),(82371,[2775,4000,2173,3350,1568,3117,4057,4852,4024,2641,3047,3328,2357,3016,3147,3970,2455,3359,2494,2621,2646,3635,4810,2322,3696,2911]),(79689,[1849,2914,3436,3349,3109,3549,1674,3146,2776,4007,2850,2973,4958,3436,1579,2454,4055,2589,3452,3513,1432,2656,3223,3266,4434,3010]),(79846,[2429,2610,3389,2333,2986,3282,2401,2554,3598,3855,3580,2616,4648,2965,1190,2350,2971,3034,4997,3415,2283,2775,2806,3876,4810,2093]),(79549,[3289,3578,1347,2634,1955,2914,4194,4397,3828,2154,2640,3074,2508,2666,3518,3773,2132,2939,3194,3470,1533,3266,4191,2228,4036,4091])]
private def n8_2 : LNR := [(72654,[2421,2646,2810,2771,3122,2561,2299,2766,2953,2612,3311,3287,3113,2918,3351,2541,2396,2571,3368,2384,3638,2342,3122,2244,2680,2427]),(78200,[2691,564,3253,1974,3514,4185,3236,2872,2527,2062,2631,3242,1844,3628,3645,3203,4838,3281,2536,3837,3363,3087,3562,3030,2926,2669]),(72111,[2110,3457,1798,2698,4079,1645,2751,2796,1868,2208,2085,2137,3407,3197,3263,5658,3083,2809,3389,2249,2052,3355,2203,3289,2319,2206]),(71205,[1819,4010,2760,3148,3073,3422,1993,1387,2174,3641,2609,1316,954,4092,2287,2954,2268,2899,2350,2071,3530,3050,3403,2423,3228,4344]),(75317,[1650,2999,2169,4374,2084,2842,3246,2935,2778,3338,4004,2265,2604,1656,4562,2445,2608,2295,2126,3589,3171,2506,2297,4979,2362,3433]),(71856,[2458,1807,2645,2602,2860,2723,2570,2458,4959,4362,2526,3524,3077,3214,2989,2580,2236,3683,2100,3059,1817,4241,1357,1824,1305,2880]),(67228,[3956,2326,2221,3136,2568,2141,2366,4439,2788,2487,2985,1617,1792,3555,1412,1812,3253,1501,3688,2638,2162,3404,3078,2954,1103,1846]),(74827,[4068,3745,2911,2236,4254,3095,1946,2868,3002,1764,3074,2194,4265,1449,2090,2439,2089,3302,1030,4729,3431,2801,3882,2832,1815,3516]),(68783,[3486,1096,3655,3817,2257,2462,4453,1563,2124,3470,2232,2662,3115,1494,1746,4003,1542,1831,2947,2714,2736,2145,3347,1911,2759,3216]),(80789,[2996,3831,2350,3342,1626,1973,3824,3882,3967,2181,3119,3792,2356,2774,3465,3178,2303,3838,2660,2546,2038,3787,4898,2523,4534,3006]),(71182,[3925,3842,2736,2308,2449,2195,2010,3490,3341,3411,554,3765,1152,1176,2701,2636,3621,2316,3393,3066,4224,2210,1083,2759,4197,2622]),(82783,[2839,3350,3432,3496,3263,3469,1934,2817,2373,4377,2793,4214,5020,3510,2142,2300,3704,1720,3633,2886,1615,2847,3355,4007,4260,3427])]
private def n8_3 : LNR := [(74176,[2863,2891,3157,2904,3100,2532,2804,2603,3488,2982,3086,2654,3208,2736,3509,2483,3181,2731,3149,2025,3382,2323,3219,2330,2275,2561]),(71391,[2017,2313,2837,2921,2984,2981,2611,2337,4254,4200,2249,4009,2768,3467,2902,2502,2028,3579,2333,3592,1596,3918,1312,1641,1713,2327]),(69486,[4184,2466,2642,3372,2896,1810,2417,4267,2532,2075,3052,2087,1590,3783,2064,1620,2613,1245,3960,3401,2261,3327,2814,2795,1801,2412]),(75134,[2374,3365,1911,2949,4417,1211,2881,2951,1704,2218,2228,2474,3750,3384,3653,5310,2904,2828,3503,2508,2588,3323,1990,3199,2808,2703]),(72140,[1918,3856,2876,2796,2738,3066,2029,1401,2300,3549,2829,1285,1378,4028,1840,2523,2524,3463,2816,2014,3811,3387,3104,2702,3103,4804]),(71392,[1518,2760,2176,4071,1367,2477,2967,2550,2804,3084,3960,2349,2181,1231,4055,2207,2957,2937,2578,3704,2973,2388,1920,4831,2474,2873]),(78510,[2199,2629,2716,2864,2318,2708,2077,3269,2360,4649,3040,2589,5282,3100,1825,2202,4103,2567,4082,3554,2012,2800,3307,3060,4414,2784]),(73389,[3825,3584,2798,1951,2717,3149,1714,3266,3487,3089,1007,4099,1982,1359,2943,3069,2966,1695,3466,2571,4053,2716,1579,2987,4117,3200]),(73391,[3545,3754,1631,2237,4027,2709,2054,2532,3065,1774,3921,3217,4039,2104,1612,2908,2719,2862,619,4301,3630,2518,3641,2535,2227,3210]),(67081,[3448,914,3693,4294,2630,2380,3780,1010,1701,2369,2377,3337,3132,1356,1953,3426,1693,1741,2821,2594,2537,2680,3106,1942,3123,3044]),(69384,[3692,3470,1910,1358,3880,2933,1791,2279,2580,1557,2624,2897,3957,1908,2107,1624,1815,3395,1363,3632,3155,3195,4369,3680,2048,2165])]
private def n8_4 : LNR := [(72761,[2465,3321,3017,2789,2982,2806,2952,2586,3158,2384,2921,3115,3041,2733,3194,2303,3266,2731,3452,2179,2949,2075,3042,2264,2132,2904]),(72455,[4318,3499,3749,2038,1732,3929,3452,2968,1980,2727,3539,1969,3426,3625,3412,2806,2716,3075,1698,2010,2071,2098,1378,2715,3274,2251]),(79828,[3569,1368,3184,1882,2740,3722,2974,2206,2497,3090,3418,3506,1598,3382,3536,3907,4778,3068,3262,4002,3307,2960,3717,3032,2393,2730]),(81624,[3584,1610,3746,2026,3074,3542,3056,2453,1908,3197,3430,3944,1611,3327,3659,3732,4580,3365,3294,4024,3305,3012,3860,3176,2454,2655]),(72653,[4357,3494,3595,2237,1842,3948,3473,3068,1909,2337,3313,2003,3308,3770,3340,2606,2770,3415,1631,2313,2371,2172,1185,2519,3483,2194]),(71461,[1475,2997,2248,3821,1310,2608,2863,2432,2375,2700,3174,2814,2781,2017,4258,2291,2221,2195,2574,4175,3726,2548,2208,4775,2410,2465]),(72202,[2158,2687,2807,2288,3094,2419,3452,2652,4188,4447,2060,3987,2645,3782,2470,2444,2054,3777,2086,3539,2048,3338,1577,2360,1542,2301]),(68974,[4058,2035,2453,3597,3063,2360,1937,4502,3098,2714,3123,1537,1562,3628,1897,1909,2536,1648,3478,2767,1965,2661,3219,3346,1520,2361]),(79383,[3102,3694,1601,3237,1535,2484,3446,3716,4398,1993,3386,4120,2153,3423,3139,3515,2048,3514,2591,2364,2199,3246,4711,2569,4538,2661]),(79035,[2056,2610,3117,2427,2276,2676,2713,2857,3229,4410,2984,2195,5523,3504,1674,2235,4024,1893,3880,3250,2483,3142,3460,3330,4319,2768])]
private def n8_5 : LNR := [(73403,[2441,3150,3153,3109,2997,2820,2986,2740,2987,2500,2838,2991,3045,2663,3384,2223,3317,3092,3364,2182,2869,2227,3212,2132,2200,2781]),(70272,[4196,3226,3608,1995,1393,3487,3365,2941,1661,2374,3564,2352,3122,3564,3002,2533,2800,3523,1710,1624,2305,2538,1150,2755,3443,2041]),(78377,[3283,1103,3135,1643,2872,3196,2535,2519,1828,3338,3636,3889,1637,3211,3574,3815,4280,3612,3138,3690,3203,2700,4058,3314,2527,2641]),(80603,[3327,1232,3552,1765,3167,4019,2836,2525,2241,3033,3387,3903,1762,3349,3599,3829,4216,3196,3027,3855,3464,2944,3964,3412,2383,2616]),(73160,[2117,3195,1978,3183,3740,3581,2630,1919,1985,3625,2992,1559,1331,3640,2490,1893,2347,3181,2539,2048,3871,3513,3138,2301,3895,4469]),(72406,[1658,2878,2934,4191,1276,2303,2894,2426,2797,2720,3126,2352,2570,1933,4033,2265,2704,2715,2507,4055,2928,2579,2243,5129,2335,2855]),(73158,[2427,2276,2846,2270,2959,2842,3309,2571,4420,4258,2242,4003,2921,3696,2898,2359,1747,3375,2494,3170,2278,4302,1424,2171,1299,2601]),(68491,[2550,1807,3724,3716,2478,2837,4448,2644,1722,3294,2758,3687,2730,1302,343,3946,1780,2201,2686,2343,3024,1916,2858,2221,2417,3059]),(80040,[2870,3171,1912,3543,1339,3269,3247,4308,3969,1789,2383,3609,2844,3715,3516,3936,1761,3267,2850,3298,2434,2904,4490,2084,4337,3195])]
private def n8_6 : LNR := [(72525,[2451,3445,2969,2953,3035,3012,2753,2466,2930,2372,3163,3387,2794,2668,3127,2381,3055,2737,3505,2090,2794,2293,2988,2322,2160,2675]),(69431,[3841,2930,3412,1790,1792,3697,2890,3361,1785,2687,3723,2201,3219,3506,3355,2736,2394,3550,1443,1600,2408,1853,1344,2713,3383,1818]),(81119,[3463,1210,3510,1853,3109,3709,2751,2451,2339,3145,3680,3644,1877,3347,3628,3722,4474,3285,3265,4000,3883,3107,3752,3002,2543,2370]),(75810,[2614,3582,1565,2806,4120,1698,3371,3404,1971,2217,2359,2452,3448,2857,2776,5296,3370,3251,3794,2381,2244,3361,1749,3512,2491,3121]),(70906,[2079,3321,2050,2711,2998,3441,2552,1751,2062,3326,2229,1358,1316,3927,2014,2177,2052,3861,2921,2304,4020,2937,3218,2849,3155,4277]),(74051,[1850,2871,3008,4633,1547,2919,3261,2261,2781,2418,3654,2211,2530,1595,3854,2476,2434,2325,2986,4207,2913,3295,1760,4508,2424,3330]),(69766,[3539,3743,2060,1752,3699,2868,1455,2420,2462,1300,3146,2995,4012,1628,1800,2264,2246,3226,910,4754,3336,2767,3646,2672,1977,3089]),(67025,[3500,1523,2452,4470,2367,2378,4440,1217,2391,3428,2162,3237,2899,1845,1144,3716,2901,1923,1825,2290,2796,1773,3279,1798,2903,2368])]
private def n8_7 : LNR := [(72155,[2344,3223,2721,3088,3217,3158,2588,2906,2944,2533,3024,3008,2795,2441,3039,2602,3238,2994,3416,2355,2620,1919,2949,2025,2252,2756]),(71615,[4015,3618,3700,1723,1844,3890,3238,3747,1618,2926,3401,2032,3149,3276,3291,2981,2439,3430,1692,2131,2218,1963,1385,2614,3201,2093]),(70382,[4037,2687,3081,4069,3263,2405,2073,4098,2369,2507,2291,2649,1616,3886,2331,1884,2703,975,2879,2400,1581,3480,3533,3592,1666,2327]),(76672,[2725,2868,2136,2676,4650,1930,3261,2905,2504,2092,2276,2259,3611,3027,3238,4734,2649,3715,3837,2013,2290,3342,2026,4609,2431,2868]),(69441,[2320,3312,1934,2174,2815,3247,2140,1500,1718,3540,2425,1790,1839,3230,2486,1484,2200,3672,2903,1529,3452,3931,3580,2835,3204,4181]),(73523,[3699,3483,3084,2700,3593,1871,2199,3140,3791,3513,828,3775,1748,1677,2943,2743,3794,1926,2129,2567,4408,1951,1589,2973,4518,2881]),(76257,[3935,4131,2539,2246,3970,2981,2550,2183,2994,1561,3597,3090,4209,2604,2025,2272,2378,2842,1107,4885,3972,2785,3648,2712,1827,3214])]
private def n8_8 : LNR := [(72296,[2371,3110,3017,2927,3026,3104,2740,2704,3037,2347,2640,3060,2981,2800,3303,2406,3011,2877,3525,2372,2661,1760,3052,2267,2274,2924]),(72494,[2171,2887,3009,2731,3074,2518,2929,2301,3848,3811,2599,4596,2335,3513,2280,2253,2058,4305,2444,3355,1785,4126,1405,2153,1655,2353]),(67756,[4056,2146,2219,3356,3224,2506,2109,4072,2733,2321,2224,2012,1894,3548,2065,1205,2541,1849,3125,2674,2053,3252,3593,3683,1954,1342]),(75584,[2467,3032,1815,2305,4519,1785,3411,2394,2845,2252,3198,2387,3457,3313,3000,4861,2537,2931,4110,1954,2837,3013,1820,4259,2938,2144]),(81354,[2370,3098,3956,3361,2531,3478,1320,2904,3048,4054,3253,2737,5196,2995,1589,2745,4056,2436,3832,3352,1620,3275,3111,3420,4291,3326]),(72919,[3699,3508,3144,2239,2326,2931,1883,2963,3972,2811,799,3493,2284,1473,2962,2813,3204,1662,3215,2432,4848,3305,1412,2825,3858,2858])]
private def n8_9 : LNR := [(72513,[2655,3083,2917,2828,2790,3124,3179,2206,3317,2066,2830,2759,2880,2553,2962,2205,3483,2950,3449,2380,2318,2305,2980,2724,2448,3122]),(70158,[3989,3216,3716,1984,1301,3489,3127,2861,1591,2367,3529,2461,3775,3780,3119,2781,2560,3174,1388,1597,2570,2226,1381,2792,3277,2107]),(79156,[2488,917,3954,1318,2877,3217,3323,3091,2137,2578,3362,3528,1665,3720,3251,3435,4878,3225,2799,4043,4026,3052,3895,2861,2639,2877]),(76583,[935,2998,3003,4015,2454,2815,3777,3407,2989,2656,3777,2887,3042,2376,4362,2300,1781,1851,2293,3530,3666,2593,2329,5088,2626,3033]),(71238,[1761,1827,2487,2743,3449,3047,2585,2292,4905,4062,2341,3344,2941,3770,3487,2547,2166,3608,1915,3495,1408,4048,1383,1577,1698,2352])]
private def n8_10 : LNR := [(71969,[2250,3069,2869,2886,2752,2887,3074,2721,3058,2166,2866,3201,3230,2681,2830,2198,3346,2630,3424,2089,2816,2482,2879,2328,2134,3103]),(69353,[4205,2554,3402,2282,1391,3103,2749,2990,2031,1845,3441,2087,3497,3805,3463,2605,2623,3766,1918,2065,2600,2251,917,1898,3762,2103]),(71023,[1339,2167,2318,2807,3452,4148,2240,2636,1862,3245,1812,1061,2030,3701,2750,2278,2095,3848,2429,2215,3812,3261,3209,2135,3346,4827]),(69265,[1313,2610,2052,4052,1523,2492,2392,2774,3065,2831,4149,2256,2103,686,3808,2313,3162,3173,2081,3709,2617,1966,1958,4595,2957,2628])]
private def n8_11 : LNR := [(73197,[2260,3507,2991,3259,3003,2965,2922,3204,2422,2406,2636,3314,2906,2749,2897,2547,2963,3020,3459,2557,3178,2288,2797,2093,2170,2684]),(71673,[2275,3118,1479,2551,4547,1943,2587,2265,1945,2009,1705,1839,3389,3164,3720,5485,3365,2779,3427,2206,1740,3088,2463,4053,2672,1859]),(72583,[2527,3331,2715,2876,2450,2887,1867,1724,2398,3629,2418,1030,1735,3754,1824,2731,2390,4507,2906,2090,3841,2837,3480,2853,2793,4990])]
private def n8_12 : LNR := [(74672,[3183,2919,2938,2427,2798,3013,3740,2860,3718,2947,2364,2286,3220,2567,3136,2616,3079,2743,3018,2804,2474,2755,2982,2622,2155,3308]),(68187,[3934,2838,2708,1698,1386,2541,3218,3562,670,2643,4004,2307,3448,3502,3578,2306,3650,3023,1876,1485,2521,3044,862,1542,3067,2774])]
private def n8_13 : LNR := [(73321,[2443,2934,3946,2900,3245,1944,3054,3091,2567,2584,2488,2903,2893,2480,3126,2464,2651,3265,3187,2928,2696,2462,3020,2370,2854,2826])]
private def cN8 : List (List (Nat × List Nat)) := [n8_0,n8_1,n8_2,n8_3,n8_4,n8_5,n8_6,n8_7,n8_8,n8_9,n8_10,n8_11,n8_12,n8_13]
private theorem okm_8 : s105Meta cP8 cZ12 cZ12 cSh8 cWKz cBKz cU8 2048 26 cN8 = true := by decide
private theorem okc_8_0 : s105Hoist cSh8 cWKz cBKz cU8 4194304 2829 208084266 cN8 0 2 = true := by decide
private theorem okc_8_1 : s105Hoist cSh8 cWKz cBKz cU8 4194304 2829 208084266 cN8 2 3 = true := by decide
private theorem okc_8_2 : s105Hoist cSh8 cWKz cBKz cU8 4194304 2829 208084266 cN8 5 9 = true := by decide
private def leafMasks : List Nat := [130539,130541,130549,1096699,1096695,1089534,1096702,106479,106487]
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
  if 1443 <= ssq && ssq <= 99999 then
    let scb := gridSumCube G
    if 0 <= scb && scb <= 12074 then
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
          if detNat a b c d != 0 && oid < 9 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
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
private def lw_0 : List Nat := [148128,454528,252129,53730,449729,44128,345729,58528,356129,157730,152928,454529,252130,251329,449728]
private def lw_1 : List Nat := []
private def lw_2 : List Nat := [44129,345730,246528,356128,157729,44130,459329,246529,444928,157728]
private def lw_3 : List Nat := []
private def lw_4 : List Nat := [152929,350530,48929,251328,355328]
private def lw_5 : List Nat := []
private def lw_6 : List Nat := [32131,28132,336933,430534,336934,430533,227334,133733,133734,227333,235332,328931,438532,125731]
private def lw_7 : List Nat := [239331,324932]
private def lw_8 : List Nat := [148129,350528,252128,53729,449730,256929,459328,246530,444929,147328]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [256928,345728,58529,356130,147329]
private def lw_11 : List Nat := []
private def lw_12 : List Nat := [224931,339332,136131,424132,333731,230532,326533,128933,435333,237733,326534,435334,128934,237734]
private def lw_13 : List Nat := [31331,32932]
private def lw_14 : List Nat := [148130,350529,48928,53728,355329]
private def lw_15 : List Nat := []
private def lw_16 : List Nat := [138534,425734,232933,232934,425733,138533,331334,331333,334532,229731,236132,324131,27332,36931]
private def lw_17 : List Nat := [135331,428932]
private def lw_18 : List Nat := []
private def lw_19 : List Nat := [437731,126532,432931,131332,34533,39333,34534,29734,39334,24933,29733,24934,132132,428131]
private def lw_20 : List Nat := [427331,136932]
private def lw_21 : List Nat := [433732,130531,37732,26531,225732,338531,329732,234531]
private def lw_22 : List Nat := [124134,332134,124133,228134,228133,436134,332133,436133]
private def lw_23 : List Nat := [24135,439335,37736,126536,433736,128135,335335,230536,28136,132136,429735,33735,236935,324936,226535,339336,236136,325735,424136,137735,232135,329736,334536,231335,434535,131336,32936,28935]
private def lw_24 : List Nat := [225736,438536,127335,336135,330535,132935,428936,235336,38535,27336,136936,424935]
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 9)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 768 1040 22 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 3072 4222 22 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 1965 22 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 1870 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 2246 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 2558 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 11015 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 3072 4131 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 8 =>
    have hlt : ∀ p ∈ cP8, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 8) = gridOfPts cP8 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP8 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP8 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP8 cZ12 cZ12 cSh8 cWKz cBKz cU8 2048 2829 26 cN8 okm_8 okc_8_0 okc_8_1 okc_8_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 9 => omega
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
private lemma gridSumSq_le_99999 (G : Grid5) : gridSumSq G <= 99999 := by
  have hpop : ∀ G' : Grid5, gridPop G' <= 25 := fun G' => by
    rw [← card_setOfGrid]; exact (Finset.card_le_univ _).trans (by decide)
  unfold gridSumSq; simp only [halfShifts2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h0 := hpop (gridShiftAnd G 0 1); have h1 := hpop (gridShiftAnd G 0 2)
  have h2 := hpop (gridShiftAnd G 1 0); have h3 := hpop (gridShiftAnd G 1 1)
  have h4 := hpop (gridShiftAnd G 1 2); have h5 := hpop (gridShiftAnd G 1 3)
  have h6 := hpop (gridShiftAnd G 1 4); have h7 := hpop (gridShiftAnd G 2 0)
  have h8 := hpop (gridShiftAnd G 2 1); have h9 := hpop (gridShiftAnd G 2 2)
  have h10 := hpop (gridShiftAnd G 2 3); have h11 := hpop (gridShiftAnd G 2 4)
  nlinarith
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
    (hlo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 12074)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 →
      1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 →
      0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 12074 →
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
  have hφ_lo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 12074 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 9, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 12074)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1443 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (0 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 12074) = true := by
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
    (hssq_lo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999)
    (hscb_lo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 12074)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hnopar5 hpar4 hSsqLo hScbHi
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
  have hssq_lo : 1443 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 99999 := gridSumSq_le_99999 (gridOfSet S0)
  have hscb_lo : 0 <= gridSumCube (gridOfSet S0) := Nat.zero_le _
  have hscb_hi : gridSumCube (gridOfSet S0) <= 12074 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B3S4T1Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  Support14H2B3S4T1Proof.solution_aux
