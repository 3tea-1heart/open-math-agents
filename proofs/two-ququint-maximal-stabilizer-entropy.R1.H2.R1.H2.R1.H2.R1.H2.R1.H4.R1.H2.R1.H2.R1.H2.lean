import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
namespace Support14H2B4S2T2U2Proof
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
private def baseH4 : Grid5 :=
  ((true,true,true,true,true), (true,true,true,false,false), rowEmpty, rowEmpty, rowEmpty)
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
private def bP1 : List Nat := [0,1,2,5,6,7,10]
private def bH1 : L2M := [[[[(1,156),(17,93),(38,54),(54,-78),(67,144),(81,-18)],[(41,889)],[],[(24,535),(50,654)],[(70,196)],[],[]],[[(5,-95),(8,358),(14,364),(22,295),(43,-427),(72,-410),(80,-55)],[(1,391),(17,-317),(38,206),(54,615),(67,-204),(81,17)],[(41,895)],[(27,806),(40,553),(47,-277)],[(24,387),(50,630)],[(70,526)],[]],[[(7,473),(18,421),(28,138),(42,136),(56,736)],[(5,346),(8,1331)],[(1,834),(17,128),(38,-144),(54,-152),(67,550)],[(26,56),(32,991)],[(27,55),(40,139),(47,831)],[(24,1113)],[(74,458)]],[[(9,308),(10,110),(25,-182),(37,186),(52,638),(65,29),(69,-413)],[(29,1021)],[(57,59)],[(1,-104),(17,610),(38,-12),(54,624),(67,-61),(81,26)],[(41,758)],[],[(24,434),(50,808)]],[[(0,117),(3,314),(4,136),(12,393),(16,127),(20,496),(46,229),(68,548)],[(9,592),(10,443),(25,646),(37,-48),(52,794)],[(29,136),(34,185),(61,-485)],[(5,485),(8,422),(14,297),(22,1139)],[(1,873),(17,254),(38,-235),(54,-570),(67,233),(81,-38)],[(41,782)],[(27,-316),(40,898)]],[[(2,56),(11,518),(13,259),(49,-284),(73,174),(77,-164)],[(0,427),(3,258),(4,405),(12,1263)],[(9,1321)],[(7,690),(18,99),(28,1046)],[(5,116),(8,430),(14,1242)],[(1,293),(17,181),(38,14),(54,-188),(67,-477),(81,44)],[(26,1090)]],[[(6,805),(35,-72),(60,685)],[(33,203),(51,767)],[(66,181),(78,324)],[(9,595),(10,435),(25,-287),(37,918)],[(29,107),(34,934)],[(57,733)],[(1,408),(17,426),(38,903)]]],[[[(7,72),(18,642),(28,-191),(42,587),(56,36),(76,136)],[(8,129),(14,-26),(22,10),(43,65),(72,161),(80,21)],[(1,563),(17,-282),(38,193),(54,573),(67,-84),(81,14)],[(26,-222),(32,-309),(55,543),(75,-10)],[(27,702),(40,139),(47,-335)],[(24,-304),(50,468)],[(74,-78)]],[[(30,728),(59,-585)],[(7,-42),(18,553),(28,-210),(42,586),(56,-116),(76,127)],[(5,466),(8,261),(14,-167),(22,-351),(43,100),(72,-465),(80,-59)],[(44,710)],[(26,-362),(32,390),(55,668),(75,180)],[(27,1050)],[]],[[(0,351),(3,508),(4,354),(12,-296),(16,-173),(20,1156)],[(9,537),(10,-61),(25,318),(37,-155),(52,-97),(65,469),(69,357)],[(29,770),(34,-179),(61,424)],[(5,-188),(8,350),(14,192),(22,362),(43,732),(72,52),(80,-57)],[(1,825),(17,462),(38,188),(54,744)],[(41,-195)],[(27,775),(40,214),(47,-196)]],[[(2,606),(11,164),(13,1244)],[(0,327),(3,-442),(4,333),(12,100),(16,-24),(20,501),(46,-234),(68,-276)],[(9,365),(10,418),(25,1091)],[(7,542),(18,1170)],[(5,574),(8,-529),(14,228),(22,302),(43,-110),(72,-94),(80,19)],[(1,1445)],[(26,-43),(32,-389),(55,742)]],[[(36,883)],[(2,713),(11,-112),(13,411),(49,-52),(73,-418),(77,40)],[(0,1457)],[(30,232),(59,695)],[(7,532),(18,525),(28,131),(42,892)],[(5,319),(8,342),(14,506),(22,-232),(43,183),(72,483)],[(44,-288)]],[[(15,84),(21,241),(23,1120)],[(6,694),(35,-118),(60,-113),(64,-620),(79,-111)],[(33,359),(51,806)],[(0,615),(3,-117),(4,20),(12,85),(16,338),(20,761),(46,837)],[(9,407),(10,476),(25,377),(37,509),(52,-498),(65,530),(69,226)],[(29,-331),(34,418),(61,667)],[(5,393),(8,395),(14,48),(22,122),(43,308),(72,208),(80,276)]]],[[[(63,150)],[(30,730),(59,-537)],[(7,160),(18,14),(28,-43),(42,-60),(56,146),(76,102)],[(62,145)],[(44,780)],[(26,-221),(32,758),(55,326),(75,257)],[]],[[(2,577),(11,1271)],[(0,207),(3,99),(4,1378)],[(9,295),(10,328),(25,244),(37,-179),(52,-385),(65,26),(69,-432)],[(7,267),(18,301),(28,370),(42,-361),(56,103),(76,236)],[(5,405),(8,627),(14,341),(22,-330),(43,884)],[(1,598),(17,1180)],[(26,245),(32,737),(55,339),(75,443)]],[[(36,-67)],[(2,502),(11,285),(13,589),(49,814)],[(0,512),(3,-150),(4,395),(12,-37),(16,350),(20,-206),(46,94),(68,357)],[(30,598),(59,-505)],[(7,336),(18,566),(28,66),(42,-357),(56,-48),(76,-336)],[(5,1376)],[(44,862)]],[[],[(36,927)],[(2,324),(11,308),(13,-381),(49,560),(73,205),(77,-130)],[(63,282)],[(30,1006)],[(7,369),(18,-351),(28,374),(42,578),(56,-209),(76,-137)],[(62,658)]],[[(19,1162)],[(15,236),(21,1153)],[(6,395),(35,508),(60,80),(64,-627),(79,40)],[(2,1437)],[(0,122),(3,561),(4,286),(12,172),(16,1193)],[(9,145),(10,1291)],[(7,564),(18,265),(28,-386),(42,-126),(56,-236),(76,381)]]],[[[(6,538),(35,352),(60,-34),(64,645)],[(33,568),(51,-533)],[(66,15),(78,-53)],[(9,51),(10,41),(25,-11),(37,56),(52,-152),(65,-156),(69,50)],[(29,701),(34,-278),(61,241)],[(57,-50)],[(1,37),(17,727),(38,131),(54,557),(67,15),(81,-16)]],[[(15,471),(21,-143),(23,-58),(31,-624),(53,716)],[(6,1358)],[(33,567),(51,-598)],[(0,82),(3,406),(4,262),(12,-301),(16,-333),(20,214),(46,530),(68,182)],[(9,-217),(10,367),(25,643),(37,75),(52,318),(65,-207),(69,-170)],[(29,734),(34,-313),(61,265)],[(5,530),(8,-161),(14,425),(22,834),(43,744),(72,35),(80,31)]],[[(19,163),(39,902)],[(15,-583),(21,338),(23,-95),(31,270),(53,752)],[(6,966),(35,930)],[(2,625),(11,-162),(13,478),(49,-443),(73,472)],[(0,212),(3,1431)],[(9,473),(10,380),(25,142),(37,-356),(52,214),(65,-132),(69,528)],[(7,1337)]],[[(45,810)],[(48,710)],[(58,84)],[(6,342),(35,456),(60,-61),(64,624),(79,-15)],[(33,983)],[(66,576)],[(9,-50),(10,355),(25,-162),(37,323),(52,41),(65,637)]]],[[[(19,-196),(39,7)],[(15,632),(21,-287),(23,-223),(31,-266),(53,304)],[(6,777),(35,-330),(60,37),(64,-338),(79,71)],[(2,128),(11,-37),(13,776),(49,323),(73,23),(77,3)],[(0,-69),(3,131),(4,-16),(12,-5),(16,100),(20,36),(46,-127)],[(9,-118),(10,454),(25,674),(37,-10),(52,352),(65,-242),(69,-78)],[(7,481),(18,599),(42,-433),(56,-61),(76,-236)]],[[(71,497)],[(19,-274),(39,658)],[(15,701),(21,-511),(23,-288),(31,216),(53,671)],[(36,834)],[(2,-27),(11,-14),(13,684),(49,428),(73,-24),(77,-26)],[(0,532),(3,331),(4,-209),(12,306),(16,-185),(20,-425),(46,195),(68,-129)],[(30,416),(59,667)]],[[],[(45,692)],[(48,808)],[(15,1198)],[(6,662),(35,-422),(60,52),(64,-199),(79,28)],[(33,422),(51,621)],[(3,38),(4,-9),(12,244),(16,284),(20,29),(46,571),(68,-367)]]],[[[],[(71,447)],[(19,-99),(39,857)],[],[(36,845)],[(2,126),(11,88),(13,36),(49,-140),(73,-74),(77,114)],[(63,647)]],[[],[],[(45,838)],[(19,60),(39,871)],[(15,209),(21,331),(23,233),(31,991)],[(6,623),(35,-50),(60,-272),(64,-360),(79,282)],[(2,417),(11,210),(13,388),(49,-158),(73,-269),(77,374)]]],[[[],[],[],[(45,833)],[(48,815)],[(58,722)],[(6,163),(35,129),(60,17),(64,-125),(79,60)]]]]
private def bG1 : L2M := [[[[(78,577)],[(67,612)],[(31,-12),(71,595)],[(73,586)],[(16,1718)],[(5,7769)],[(41,793)]],[[(31,901)],[(22,-87),(45,767)],[(16,597),(37,846)],[(5,4404),(21,-296),(36,850)],[(2,8167)],[(7,7598)]],[[(32,-57),(70,599)],[(5,7154),(21,149),(36,192),(47,746)],[(2,485),(24,210),(33,-125),(62,654)],[(1,8372)],[(0,788),(6,7694)]],[[(41,-18),(49,714)],[(7,3785),(27,-487),(48,722)],[(0,8434)],[(39,178),(64,639)]],[[(0,-1890),(6,796),(18,-334),(20,24),(40,-42),(58,672)],[(9,7282)],[(13,5190),(19,692),(46,750)]],[[(3,5679),(14,5113)],[(4,7930)]],[[(50,91),(69,603)]]],[[[(22,1138)],[(32,896)],[(5,544),(21,1155)],[(2,3336),(24,1086)],[(1,-933),(35,71),(44,-44),(68,604)],[(0,-277),(6,-4248),(18,-159),(20,1165)]],[[(57,676)],[(2,7954),(24,-356),(33,872)],[(1,2755),(35,850)],[(61,39),(65,637)],[(9,746),(17,1465)]],[[(7,249),(27,1037)],[(0,2292),(6,-1375),(18,1447)],[(9,2610),(17,333),(26,-106),(30,194),(52,698)],[(13,5901)]],[[(9,1444),(17,-36),(26,1046)],[(3,1625),(14,2234),(29,-335),(38,-94),(43,782)],[(4,804),(11,4229),(25,-712),(42,788)]],[[(15,3260)],[(23,-91),(51,211),(55,-21),(83,490)]],[[(12,5990)]]],[[[(76,581)],[(1,6199),(35,-62),(44,776)],[(61,654)],[(75,582)],[(3,3618),(14,-3177),(29,941)]],[[(0,7224),(6,-882),(18,-382),(20,-116),(40,824)],[(9,3406),(17,263),(26,-434),(30,914)],[(3,8009)],[(4,2497),(11,6556)]],[[(3,400),(14,-101),(29,40),(38,840)],[(15,2281),(53,690)],[(23,-164),(51,701)]],[[(81,545)],[(8,7583)]],[[(10,4006),(34,-19),(54,687)]]],[[[(39,830)],[(13,1421),(19,1223)],[(4,-2005),(11,3871),(25,-168),(42,302),(74,583)],[(50,704)]],[[(4,-288),(11,971),(25,1070)],[(23,-2),(51,-53),(55,683)],[(12,2214),(28,967)]],[[(8,4768),(60,196),(66,614)],[(10,6970)]],[[(63,650)]]],[[[(23,1091)],[(8,925),(60,667)],[(10,644),(34,864)]],[[(79,571)],[(56,678)]],[[(59,668)]]],[[[(77,580)],[(80,546)]],[[(82,537)]]],[[[(72,594)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 33 200 32 8 bH1 bG1 0 7 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 33 200 32 8 bH1 bG1 7 7 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 33 200 32 8 bH1 bG1 14 7 = true := by decide
private theorem ok2_1_3 : h2cSlice bP1 33 200 32 8 bH1 bG1 21 7 = true := by decide
private def bP2 : List Nat := [1,2,3,5,6,10]
private def bH2 : L2M := [[[[(3,38),(22,46),(44,-5),(46,50),(59,-13),(64,69)],[(21,-43),(34,377)],[],[(32,389)],[(28,247),(80,17)],[]],[[(5,-12),(10,205),(16,157),(40,11),(49,4),(56,210),(65,11)],[(3,21),(22,371),(44,17),(46,-72),(59,3),(64,-13)],[(21,-43),(34,377)],[(15,89),(17,-157),(39,359)],[(32,321),(38,204),(72,35)],[]],[[(0,348),(48,307)],[(5,287),(10,90),(16,444)],[(3,179),(22,213),(44,-79),(46,314)],[(23,-4),(27,409)],[(15,444)],[(62,147)]],[[(4,-36),(11,241),(45,67),(47,212),(51,79),(67,49)],[(20,430)],[],[(3,218),(22,-5),(44,-228),(46,-54),(59,-27),(64,-29),(69,45)],[(21,221),(34,297),(74,32)],[(28,409)]],[[(2,130),(6,97),(29,87),(43,68),(52,43),(54,248)],[(4,397),(11,202),(45,49),(47,308)],[(20,37),(25,414)],[(5,241),(10,484)],[(3,242),(22,-26),(44,335)],[(32,362),(38,19),(72,25),(87,3)]],[[(1,163),(50,91),(55,243)],[(9,49),(12,113),(14,455)],[(19,-9),(36,368)],[(2,248),(6,187),(29,406)],[(4,230),(11,484)],[(3,169),(22,112),(46,90),(59,167)]]],[[[(0,324),(48,-116),(53,-10),(57,-204),(77,22)],[(5,15),(10,-2),(16,52),(40,-19),(49,8),(56,-89),(65,-2)],[(3,64),(22,421)],[(23,251),(27,-198),(78,-12)],[(15,-82),(17,-46),(39,349),(71,36)],[]],[[(33,377)],[(0,246),(48,-189),(53,-21),(57,-198),(77,21)],[(5,223),(10,-103),(16,22),(40,86),(49,-42),(56,242)],[(31,216)],[(23,420)],[]],[[(2,260),(6,297),(29,-85),(43,347)],[(4,225),(11,-40),(45,316)],[(20,349),(25,-79),(73,8)],[(5,171),(10,112),(16,-56),(40,11),(49,285)],[(3,389),(22,376),(44,-7),(46,-7),(59,-10),(64,-3),(69,-16)],[(32,-116),(38,361)]],[[(7,171),(8,10),(13,456)],[(2,139),(6,100),(29,-161),(43,-122),(52,271)],[(4,558)],[(0,625)],[(5,164),(10,200),(16,-154),(40,-93),(49,-239),(56,-104),(65,56)],[(15,-82),(17,-46),(39,349),(71,36)]],[[(24,57),(37,366)],[(1,315),(50,278)],[(9,45),(12,483)],[(7,-199),(8,-61),(13,231),(35,321),(75,26)],[(2,105),(6,534)],[(5,196),(10,218),(16,14),(40,355)]]],[[[],[(33,377)],[(0,47),(48,63),(53,59),(57,-34),(77,2),(85,6)],[],[(31,402)],[]],[[(7,-23),(8,501)],[(2,567)],[(4,183),(11,22),(45,30),(47,65),(51,276)],[(0,196),(48,-66),(53,24),(57,216)],[(5,549)],[(15,46),(17,441)]],[[(42,210),(83,7)],[(7,506)],[(2,181),(6,100),(29,7),(43,-52),(52,-217),(54,113),(66,-25)],[(33,304)],[(0,237),(48,51),(53,-79),(57,84),(77,-6)],[(23,232),(27,286),(78,21)]],[[],[(24,206),(37,276),(61,156)],[(1,251),(50,13),(55,92),(58,170)],[(42,352)],[(7,91),(8,135),(13,-201),(35,374)],[(0,266),(48,25),(53,252)]]],[[[(9,297),(12,-156),(14,-125),(18,168),(70,37)],[(19,182),(36,-61),(82,13)],[],[(4,62),(11,45),(45,16),(51,-29),(67,-21),(76,30)],[(20,313),(25,-116),(73,32)],[(21,422)]],[[(1,621)],[(9,105),(12,-107),(14,-39),(18,438)],[(19,432)],[(2,196),(6,-54),(29,83),(43,189),(52,-71),(54,-170),(60,-10),(66,50)],[(4,214),(11,-10),(45,-257),(47,-8),(51,-96),(67,31)],[(3,566)]],[[(41,355)],[(26,183)],[],[(1,210),(50,-40),(55,-83),(58,-100),(63,80)],[(9,494)],[(4,147),(11,167),(45,147),(47,-137),(51,121),(67,-40),(76,15),(86,4)]]],[[[(24,207),(37,-165),(61,-24),(79,18)],[(1,363),(50,-46),(55,-51),(58,51),(63,-33),(68,45)],[(9,-173),(12,86),(14,-39),(18,379),(70,10)],[(7,295),(8,-126),(13,153),(35,-59),(75,31)],[(2,-11),(6,49),(29,-2),(43,61),(52,-52),(54,7),(60,-32)],[(5,206),(10,243),(16,-141),(40,-27),(49,-237),(56,-121),(65,56)]],[[(30,248),(84,6)],[(41,346),(81,15)],[(26,413)],[(24,416)],[(1,288),(50,-110),(55,-51),(58,38),(63,-33),(68,45)],[(2,25),(6,183),(29,173),(43,-187),(52,-7),(54,-37),(60,165)]]],[[[],[],[],[(30,403)],[(41,346),(81,15)],[(1,68),(50,47),(58,64),(63,2)]]]]
private def bG2 : L2M := [[[[(49,260)],[(51,221)],[(35,326)],[(26,502)],[(9,2516),(21,701)],[(5,3207)]],[[(35,10),(54,207)],[(33,332)],[(9,3007)],[(8,2499),(18,965)],[(1,1024),(12,2612)]],[[(17,1357)],[(8,3051)],[(7,2212),(29,465)],[(6,3196)]],[[(24,613)],[(5,1930),(15,1854),(20,790)],[(10,2937)]],[[(1,-563),(12,-783),(19,627),(25,604)],[(2,3368)]],[[(3,3343)]]],[[[(33,46),(52,219)],[(17,265),(40,286)],[(8,822),(18,724),(23,631)],[(7,8),(29,17),(50,225)],[(6,-1255),(14,2377)]],[[(37,294)],[(7,3114)],[(4,1896),(34,326)],[(16,1827)]],[[(5,753),(15,2203)],[(1,1796),(12,132),(19,933)],[(2,1847),(30,113),(32,338)]],[[(6,-249),(14,451),(28,61),(38,293)],[(0,1395),(43,281)]],[[(41,285)]]],[[[(44,279)],[(4,3288)],[(45,272)],[(11,2817)]],[[(1,3420)],[(6,139),(14,2082),(28,484)],[(0,3606)]],[[(16,-442),(48,261)],[(47,266)]],[[(13,2405)]]],[[[(27,491)],[(10,1162),(22,654)],[(31,340)]],[[(2,687),(30,461)],[(3,1329),(36,316)]],[[(39,290)]]],[[[(0,272),(43,114),(53,209)],[(41,-27),(55,199)]],[[(42,283)]]],[[[(46,270)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 7 40 32 8 bH2 bG2 0 7 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 7 40 32 8 bH2 bG2 7 7 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 7 40 32 8 bH2 bG2 14 7 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,6,7,9,10,11,13,15,16,20]
private def cB0 : List Nat := [0,0,0,135,165,0,0,0,0,0,0,0]
private def cA0 : List Nat := [0,0,0,4,4,0,0,0,0,0,0,0]
private def cWK0 : List Nat := [40000,40000,40000,42700,43300,40000,40000,40000,40000,40000,40000,40000]
private def cBK0 : List Nat := [20000,20000,20000,15000,15000,20000,20000,20000,20000,20000,20000,20000]
private def cSh0 : LNN := [[11,0,1,1,0,3,4,6,7,8,10,7,11,2],[0,11,0,1,1,2,3,5,11,7,9,8,7,3],[1,0,11,0,1,6,2,4,10,11,8,9,8,4],[1,1,0,11,0,5,6,3,9,10,7,10,9,5],[0,1,1,0,11,4,5,2,8,9,11,11,10,6],[3,2,6,5,4,11,0,1,6,2,4,11,7,8],[4,3,2,6,5,0,11,1,5,6,3,10,11,9],[6,5,4,3,2,1,1,11,3,4,6,8,9,11],[7,11,10,9,8,6,5,3,11,0,1,2,3,7],[8,7,11,10,9,2,6,4,0,11,1,6,2,11],[10,9,8,7,11,4,3,6,1,1,11,4,5,9],[7,8,9,10,11,11,10,8,2,6,4,11,0,2],[11,7,8,9,10,7,11,9,3,2,5,0,11,6],[2,3,4,5,6,8,9,11,7,11,9,2,6,11]]
private def cU0 : LU1 := [[(1,5,6,20000),(4,5,6,20000),(4,5,6,20000),(1,5,6,20000),(1,5,13,20000),(1,5,13,20000),(1,9,11,20000),(3,10,11,20000),(3,10,11,20000),(1,9,11,20000),(1,9,11,20000),(1,9,11,20000),(6,10,11,20000),(3,10,11,20000),(3,10,11,20000),(6,10,11,20000)],[],[(6,8,11,20000),(6,8,11,20000),(4,8,12,20000),(4,8,12,20000),(10,11,13,20000),(10,11,13,20000),(6,8,11,20000),(4,8,12,20000),(4,8,12,20000),(6,8,11,20000)],[(4,5,6,20000),(4,5,6,20000),(4,5,6,20000),(4,5,6,20000),(5,10,12,20000),(5,10,12,20000),(6,9,11,20000),(6,9,11,20000),(5,10,12,20000),(5,10,12,20000),(6,9,11,20000),(6,9,11,20000)],[(6,10,12,20000),(6,10,12,20000),(6,10,12,20000),(6,10,12,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(647591,[19601,22934,18450,24433,12952,21484,17124,18860,22619,20814,17273,18642,16753,17960,18362,20243,18998,23433,19444,24970,17858,21711,19023,24057,22212,17376,18329,24412,22737,18917,22551,23059]),(595728,[6262,12550,22222,23403,25907,12284,21678,17582,23756,15417,11598,17592,29304,18627,22007,17298,13066,18124,17114,22454,18573,11975,19959,18151,30924,22452,22750,8070,21288,4009,20604,28728]),(651010,[17850,31006,21086,18414,21570,12756,8253,18087,17954,17078,31151,31831,26343,19432,26176,17945,25976,15679,24380,28869,17527,19050,22646,28724,10889,15327,24428,18733,21482,15615,6568,18185]),(592827,[12685,25880,9570,15106,21918,9755,5653,19380,22584,18342,22932,32376,20656,24363,25591,16754,16577,20746,20257,27940,20291,21244,19023,17836,4272,14287,20186,17362,18150,24423,10491,16197]),(624690,[10308,16076,24220,22814,31076,15239,25055,8879,27438,16662,10185,26860,21833,24592,20067,15362,20220,18674,11591,25299,14620,10904,21014,20442,33603,21938,19350,12347,23444,15739,21952,16887]),(673321,[17358,32653,18656,20908,24500,23940,22240,25465,10516,18553,15527,25533,16656,19903,17557,39080,25559,25444,13365,17738,15349,24805,25941,17698,22045,23592,25111,17802,6418,19603,24796,19010]),(652868,[10843,23605,21611,19373,19848,18302,29208,7991,18857,24539,14060,9209,16508,31400,26107,24374,17422,21807,36165,14173,25218,32934,19249,20362,17688,17379,19151,17347,25071,23892,15098,14077]),(592924,[28766,5705,17180,24886,11693,25131,18116,16560,10473,23345,11150,22956,28851,20711,11740,18769,19828,16956,24535,16379,13017,12621,21535,19912,13565,22758,26017,23062,17763,20648,13987,14309]),(683659,[21746,12678,10747,26162,23449,13592,32575,26892,24717,18941,28636,26102,11733,13703,21970,17225,22954,12960,23920,22397,26981,26374,11416,25559,21893,24289,32606,27706,15635,16531,27077,14493]),(677497,[23954,28030,23882,15915,30125,20182,11942,20099,17611,24082,15102,20950,23410,23378,17252,11529,20674,22972,28259,12982,30885,11983,16531,23899,15995,28848,12014,26668,21109,17267,37869,22099]),(623083,[18011,10714,25138,14353,18550,29579,12628,21508,6306,19625,25298,14441,6002,15896,30212,11148,21060,21830,15037,21768,24746,18264,35453,21682,22901,22886,16985,12328,23613,23862,22154,19105]),(659799,[18824,10667,9781,24885,25286,19368,29751,25944,24836,10528,23909,22171,16132,13855,19534,20868,19382,8349,22098,21965,30103,25064,22637,24117,18261,14937,27728,28279,19742,18322,31639,10837]),(695861,[24054,17769,28116,16462,16039,24450,24075,28224,29228,23642,29827,26859,26596,25316,17133,16268,24280,35211,6821,11621,22610,29786,17658,21282,19256,23307,19311,19998,26544,11781,16630,15707]),(651215,[24412,28763,24913,20889,11717,13459,22548,23969,25055,11250,21214,26021,17200,20542,10908,23314,12433,12878,24905,12640,26295,13794,25347,12879,28928,24714,19980,18599,24449,30008,11000,26192])]
private def n0_1 : LNR := [(667760,[17050,24460,20825,24111,21196,27875,17772,18691,23769,21457,23944,19996,21541,16318,20205,20722,15652,21285,20507,23163,22684,19552,20801,21363,21667,18288,20240,22557,19470,22711,15165,22723]),(642000,[10096,12749,15326,19513,28473,16032,22983,6271,25234,9911,16826,26505,25472,29223,19092,15772,17426,27450,13917,29515,18549,18643,25926,18016,30905,23641,20027,10902,23033,15948,23831,24793]),(624176,[23840,22754,13979,14495,23066,12514,7071,27010,25106,19562,16517,32301,16514,25844,24729,17013,25905,20394,23053,33863,14909,12638,17683,28630,12518,17027,19324,20410,16779,18181,8440,12107]),(585767,[21007,27781,14846,20721,14453,11663,5797,25725,18732,15474,16997,27563,17794,21651,28557,10519,23613,18977,20098,30525,17293,20245,11729,20678,10195,15717,22349,16450,20628,14854,9233,13903]),(652390,[24783,32135,24143,22174,8741,6504,22314,26034,24097,11956,17379,20509,13393,22564,10374,20383,15384,15190,25937,14065,25440,18945,27652,12279,31208,25680,20355,21531,27578,28411,14080,21172]),(636310,[19361,29900,15454,21399,21165,25796,26936,22438,9852,18749,13705,27296,12711,19313,21179,36313,21363,24534,15438,17199,14546,22662,22105,17536,22252,24975,18527,18122,4533,13529,19841,17581]),(681572,[19718,22344,25038,19647,19007,17239,31403,29000,19075,22866,32626,13227,28729,20322,20329,21708,18885,24726,27016,29619,6607,14631,18363,13854,11956,19408,18171,14995,22616,25368,29723,23356]),(679190,[30666,13280,34333,20461,19059,16782,21588,24216,24115,14355,22378,22843,29056,20475,18772,22781,17995,31005,7909,13255,25965,32153,18833,26058,13991,16309,18832,23686,20747,13418,18619,25255]),(690460,[18895,13675,12466,28177,22879,19157,30829,25971,26187,15536,23533,28767,16451,14897,23653,18124,20368,9055,19818,18746,29010,24216,18326,25116,20507,18339,35194,25446,20094,21142,31696,14190]),(624560,[23625,21718,12644,17256,24655,16596,17453,20538,19955,24215,21356,5357,26208,26484,18942,11445,25293,9350,11502,18530,16909,28799,15830,22439,28192,19869,14165,23450,6292,30130,21030,24333]),(658962,[18554,29564,20483,14864,28357,24043,17107,17176,16165,20396,16906,22872,24971,19091,16615,11352,25508,26231,27546,10175,30620,8320,14252,20032,14208,26540,12586,29644,23765,15415,34165,21439]),(668454,[15804,10303,12920,30304,14992,21985,22934,24451,30129,20429,24999,28448,14951,17970,23916,24612,24186,5221,20101,20776,28513,23996,19306,16947,19976,17902,23682,25572,19079,17749,34605,11696]),(647148,[19421,30985,16511,22699,27209,24404,22622,23779,5988,20335,14659,25526,15755,16210,19646,35145,28402,24974,12753,18319,19365,25405,23458,10100,19964,20945,22529,15356,9588,18885,19805,16406])]
private def n0_2 : LNR := [(658910,[17087,22752,18250,19918,18886,21170,19644,21029,26483,22740,15571,16403,20115,15675,20504,19016,20955,23418,17457,24052,21864,17728,20410,24542,20325,20447,21779,24387,21637,26039,19106,19521]),(613743,[9975,17575,24342,31905,21852,14974,25509,9793,25917,16804,10959,22154,22495,23331,21335,13091,20455,21138,14019,26848,12366,16245,17519,18847,28124,26206,16370,9925,21896,6499,26530,18745]),(601696,[16302,25037,12869,16233,22388,12268,2388,29621,22046,18323,23265,26807,20618,21827,23147,22545,22885,13408,22818,27868,20203,16842,18473,25185,6714,18221,19310,15365,16535,9900,10057,22228]),(606129,[24091,4857,14205,28154,16675,22335,16900,15604,16160,27268,14996,24458,26176,22072,10714,26252,17980,18873,22720,11866,14503,10126,25753,18814,10616,20128,23067,26122,17435,22917,10436,23856]),(645695,[34875,25824,19017,15825,12304,13270,25196,17361,21979,19950,18410,27058,15311,13180,9911,20576,20099,13685,23968,21217,29213,18602,22104,15184,31292,22535,12434,10201,30577,25255,15474,23808]),(651638,[13989,20930,19715,16393,16016,20150,26209,9992,19884,24580,21715,9032,17916,31763,28722,31063,17706,20409,30552,14265,25445,26935,11742,25925,20918,19814,24970,14812,23485,19342,15555,11694]),(649413,[14945,9113,26354,20805,17668,25747,10883,30596,9281,19984,24862,17276,6058,22300,27849,13546,28702,22806,18505,17180,21575,18580,26837,24224,26890,22313,20992,8036,21309,29449,22735,22013]),(635298,[29683,17786,32108,21455,17135,16942,22315,23890,20908,15818,19734,16490,20936,21496,20428,18021,18054,31617,3621,9893,24697,27395,16316,22859,14483,16189,20893,22900,24373,10722,15249,20892]),(664882,[25761,27878,26727,11908,29808,16112,11462,14833,18817,28737,18079,25680,13010,18537,21984,14954,13629,23190,29302,11322,18859,11651,14624,13490,21223,26055,27853,32567,20425,17163,33070,26172]),(606252,[19561,23393,10726,20819,20264,19043,13248,18823,19675,24167,23734,10452,29687,21189,19895,15544,22867,5922,12663,11610,6339,31841,16235,14923,23733,15935,11984,22543,19946,28207,26393,24891]),(663578,[22885,28491,28899,15485,28128,25625,12413,14666,17564,17920,15504,21410,21283,22907,22155,11670,22356,22133,27378,9839,31532,9606,19365,18229,16037,25798,16076,28624,16276,16680,32547,24097]),(635304,[13423,18838,19437,17856,23480,19638,26024,8120,18349,24429,16962,9028,15396,30450,27360,28229,13037,21090,33879,17343,27961,28996,17817,19584,13873,16844,16899,16622,26814,22700,13019,11807])]
private def n0_3 : LNR := [(658662,[18628,21851,20809,21563,18336,19798,17069,18842,22936,22199,18083,17789,22528,12634,18052,20931,24952,22063,21799,22277,23339,22049,20967,24263,22421,15099,22416,18004,18940,22256,20630,25139]),(608925,[5205,19236,23078,27370,27386,10172,25377,10821,24852,11364,18228,14658,23711,27492,17376,13538,21111,24204,10642,21345,17590,9366,21127,19746,29415,22284,23127,14675,23726,13780,18513,18410]),(678231,[17765,21417,24882,14862,14313,26697,36996,31118,21597,23463,24829,15616,27533,24187,23348,20541,19243,22080,21559,30847,17116,6743,12043,15057,11767,14072,18979,18399,20441,27157,27239,26325]),(608112,[28805,8328,12025,21357,18278,22741,15786,23269,11958,26697,11385,16159,34983,15855,16287,22254,13776,19147,25291,9868,12701,11705,28747,21142,13293,24983,29727,16563,25495,18075,14175,17257]),(654173,[21051,31910,17360,23875,26055,27938,25313,20669,12274,18245,13861,25305,11148,18334,15649,34935,26519,26024,13710,20942,18559,23324,28970,9336,16792,21954,20711,19771,9948,17033,18214,18444]),(619958,[23945,27179,13155,16442,26703,27284,21214,17772,17262,17692,20583,14613,24962,21697,30237,10696,18108,5832,11474,11291,5938,25378,15468,21937,29138,9944,17754,27663,14758,27354,19141,27344]),(638033,[16747,7973,27312,22533,21173,22902,14471,20835,6974,26601,31672,20097,1778,18449,23799,14057,20148,19879,17983,22023,17782,19958,29952,22887,20179,22397,17002,14288,23558,24665,21665,26294]),(670458,[15744,13737,12602,26445,19189,16424,31131,25980,23366,13528,27189,25712,19184,13332,20139,20940,14561,6298,18823,23357,33100,26215,23780,27441,18961,17531,27578,32572,18459,13648,33826,9666]),(612453,[9780,5164,27950,7763,13780,32259,9755,22903,11090,18355,25663,18235,7138,20698,23221,15032,21112,19637,19617,22298,21017,20960,29343,19832,25943,21916,21650,15280,21691,23302,23410,16659]),(589694,[24856,23776,11237,16085,18948,22110,22264,18643,22967,23401,22359,8046,18672,24060,20720,7990,21893,7343,16740,16187,11154,29473,18253,15588,20871,17303,14936,24440,8970,16415,15802,28192]),(694413,[20911,22423,24306,14736,20331,19601,34112,29716,19747,20425,27404,16336,27263,23515,16338,18035,16246,27542,28952,32579,11804,19608,15744,16296,15365,22463,18894,14846,15101,29017,30344,24413])]
private def n0_4 : LNR := [(676705,[17569,23014,17370,23204,18258,23039,19258,16329,22548,23143,21753,20643,22140,14236,21058,20660,21170,25360,21581,22910,18540,23137,19777,25243,21684,22610,18711,22115,23556,21490,19219,25380]),(633883,[19182,15662,17586,19527,20434,24027,22588,9507,18371,19548,16019,10689,18178,31642,24847,27773,17300,19694,36126,17964,20422,32943,15780,17356,15502,13814,20777,9463,29733,17338,19101,14990]),(690166,[19516,21868,28914,13562,15632,19190,36047,29871,15372,26368,26303,15748,29589,21085,26120,21692,23756,24493,24076,33033,16028,9001,17363,17544,15609,10043,19470,17007,17913,27367,26686,23900]),(642299,[24845,25302,18601,17323,9160,11674,23579,20307,25068,13569,19075,27761,18382,18143,17270,24947,16755,14845,23853,12298,31446,12092,26414,14904,28194,19588,11287,19453,26042,31080,14745,24297]),(668187,[24216,26638,30182,19527,28409,23174,9538,16031,17399,20929,15806,22511,18222,22126,18681,13404,19667,24248,30873,12746,27422,11779,13602,14276,16427,27519,18534,30988,17045,15389,34031,26848]),(624646,[28731,23845,9932,11488,27760,20651,20545,17722,20128,24291,20359,8062,22177,22758,26673,15003,22941,6225,10892,15887,12503,25945,16212,18291,25927,17617,21499,25954,14010,25638,16486,28494]),(702689,[32515,16736,31708,24639,24179,19535,23118,27325,33149,20159,21852,24066,23403,24870,22514,20658,17658,30951,5221,11355,21707,28801,22410,21510,9519,17841,21546,18504,24600,17201,19364,24075]),(663719,[21802,14652,37632,15858,21243,19358,23025,24952,31360,22937,23242,25183,23665,18539,19371,18848,19905,26846,10521,9985,21790,33238,21950,18173,19417,14514,15162,25459,22004,13164,12974,16950]),(623662,[14411,11179,23196,18644,20170,26231,12948,26040,6955,16370,26810,18009,1928,18852,23134,14134,23296,22041,17087,13835,19826,20646,24817,27046,20966,21467,24975,9409,21180,30402,23169,24489]),(599081,[27633,8010,20754,19299,13737,19280,17174,16594,17186,24887,12906,18685,31281,14207,13375,19157,18049,20377,26757,16136,9602,15150,25480,22465,17727,29586,25884,20566,11785,22533,13771,9048])]
private def n0_5 : LNR := [(660107,[21263,20107,18828,21190,22195,21795,19081,20021,23828,22522,15506,19812,17420,13573,23623,20569,21869,26130,19747,23263,20440,19268,23256,19705,21892,16431,18014,23650,24967,22834,20045,17263]),(591203,[5787,18644,22981,24817,24797,14070,24323,7547,23454,11613,15192,21415,25086,23574,18910,12699,21729,20755,9346,25948,18475,7506,21984,19318,30871,21066,21972,10589,22427,6127,19381,18800]),(599645,[13834,26830,14161,7197,20141,7042,6025,21542,17516,16251,24293,31046,20333,18141,23967,19541,22989,17892,22979,27291,14416,19902,15588,25025,10517,16807,24976,24758,21436,17400,8344,21465]),(629729,[25846,12218,15523,26860,14022,28650,21800,17932,15293,30501,14462,23140,29782,20982,11214,16929,17889,20097,22142,12203,10375,10624,25358,23896,13640,31738,27501,23177,21262,22311,11617,10745]),(646048,[29848,26741,18485,17783,9269,10170,21794,22981,17358,18092,20557,24662,20720,19399,10867,24618,21667,9452,21340,20293,29063,20029,19962,14627,33521,23791,11852,15370,31166,27629,15052,17890]),(621640,[19424,23660,21964,18099,18097,20347,30629,8776,23224,25545,16276,6841,12263,26116,27445,21471,17653,16895,36379,16220,21657,31688,18704,20064,12741,18175,17284,14131,21510,11683,11275,15404]),(659201,[29979,11355,35126,22820,19000,18032,22836,22506,22846,17994,24015,27969,26130,17307,23111,16168,13644,29597,9209,12678,25422,33314,14558,22623,16448,19693,13511,21238,15537,17433,15489,21613]),(681984,[22564,12156,12227,27725,24718,16500,28301,26048,21651,15877,31629,18992,18451,15088,24313,23603,16988,5727,18924,24017,30192,22091,22329,24789,15709,20877,28314,29467,21525,16054,32395,12743]),(663814,[20710,25589,24274,19366,31959,23115,10290,27654,19285,26444,15941,19966,24903,20608,20147,17576,19933,19326,31849,10406,29334,9474,14168,22008,24133,23071,11291,19553,17417,8346,32949,22729])]
private def n0_6 : LNR := [(659378,[20810,22364,18170,22091,20082,26110,15940,19075,22667,20706,22520,14367,22791,19989,17712,22431,17666,22404,17284,26185,25062,19961,18010,20529,20955,23560,19865,20861,19251,22889,20053,17018]),(607498,[18263,30823,18596,18459,20813,10642,8941,23286,18815,12948,20215,26732,19584,24813,20957,14171,22806,15520,21228,30621,20729,20418,20323,26797,2411,13656,22037,21206,17821,16766,8426,18675]),(660614,[13486,22324,24292,19722,14734,18940,28652,25495,17049,25729,27537,23557,30503,18702,21299,24483,15155,20167,21763,26678,8484,15898,14807,11133,12853,13619,14870,15075,24908,31607,34801,22292]),(602954,[22227,4664,18253,14086,11343,30587,15317,20831,14205,22170,10057,22768,29753,16138,13684,19224,16376,17919,26298,15840,13805,15447,29091,17003,16814,24347,30110,23259,20878,18907,14783,16770]),(618926,[20753,26622,16605,19138,25608,27335,25549,24376,13214,13498,16014,26784,10306,13084,11084,32625,23741,27562,16744,16182,16379,24047,19341,20234,23518,12516,25600,11589,6373,17014,20665,14826]),(636290,[15637,5021,24392,21811,22273,23580,13234,22792,7554,24027,31899,16003,0,20753,28173,14887,24524,23284,15903,19773,21849,16103,26231,21668,21545,24942,17123,15552,23762,25924,19542,26529]),(690199,[27532,12932,32401,16500,15914,16295,18147,30814,31792,23099,20703,21154,22123,27406,19558,26205,19535,31497,8719,13977,20781,30358,18759,25124,20116,16617,19318,24481,25271,11020,19072,22979]),(637954,[26000,22559,17953,16327,30035,24647,19658,16311,24356,19650,25006,9909,23222,25333,19501,12099,28553,5491,15346,12128,8606,26391,17657,20646,27511,15474,18538,26773,10711,25351,16549,29663])]
private def n0_7 : LNR := [(658636,[20892,22697,20835,25222,15430,25042,16547,18392,23009,21421,19029,18268,18969,15370,20949,20983,18308,23433,18421,25943,19490,20373,15618,23460,23328,20270,19557,22322,21142,21692,18968,23256]),(589607,[20451,27929,11023,19021,24553,24187,21923,21238,14901,18456,16761,21566,10717,11327,10416,34052,23257,28647,13194,16920,17072,23637,22364,11958,19712,17927,18816,12279,7527,13865,21210,12701]),(658089,[14860,22114,20490,19988,19474,25245,24274,9648,20627,20103,21710,12503,15824,33016,22759,26540,15245,22032,38545,14487,23182,28468,13882,23910,18765,17849,23683,16012,24286,19090,16181,13297]),(646184,[25649,8080,19510,22151,18239,25968,15397,20699,13622,29142,4460,23576,32202,20845,13235,25269,19888,13635,25968,17436,11338,16966,27197,23769,16243,24867,27875,21960,23241,24579,14855,18323]),(657027,[29286,24161,28222,18524,31195,17696,8680,16373,17027,23885,16364,15183,21572,19343,19201,17517,23864,23997,26792,14274,29465,8215,13725,16232,19067,22913,17817,26653,19453,17137,34818,18376]),(621111,[20042,23138,12685,11198,22796,24926,22122,18013,20667,18752,22549,10892,23673,23838,24388,11725,20712,11083,15264,14195,7272,28249,24387,20276,31019,12910,13563,33839,12612,24902,19034,20390]),(676872,[23842,16092,32232,15762,22095,19874,26433,26344,24896,20752,23432,25171,28218,19960,20053,21067,19859,30992,4809,10679,23244,27695,16091,22887,16526,15936,20847,24731,28495,16475,14504,16879])]
private def n0_8 : LNR := [(669206,[16055,20321,19822,22213,21883,23957,20944,21323,20664,20467,21404,19574,18835,21281,17703,22413,16929,22210,21719,25837,21955,21059,22713,23472,23261,20788,13306,27211,20832,21731,16891,20433]),(639693,[12867,13878,22122,28544,24140,14919,24761,10653,21486,12558,12297,19156,26674,25459,21823,11246,26849,21521,16292,32095,18778,21599,22987,9316,24960,28562,19715,12298,23252,11538,20259,27089]),(580903,[13843,24995,18455,16765,9531,11172,1937,24555,21925,16589,22101,23547,16990,28482,20570,16761,26248,20951,19676,29546,15800,14997,15079,17643,11629,13335,23984,24844,18323,14203,11486,14941]),(669107,[36592,29368,16284,12077,14167,13820,22720,17729,25075,20455,22208,25865,16293,21978,13110,21707,19950,11966,20325,21416,30321,15068,29825,20288,28625,25637,14129,8769,27517,23896,16343,25584]),(630447,[19583,29813,15168,21347,29818,23474,19229,31520,14638,24202,14870,18946,19601,12355,21459,38733,22578,20830,18882,16085,21067,20192,18952,13289,22083,21432,18464,9319,8683,9190,14439,20206]),(687943,[23804,15721,12025,28702,19281,19573,25167,20776,30347,15644,31436,18157,18311,14580,23996,21652,22866,7660,21930,23668,28815,21855,24784,20909,17049,22139,28874,28471,20633,12195,35731,11192])]
private def n0_9 : LNR := [(650608,[16815,19528,20351,20319,20263,21926,19529,17444,24054,21567,18547,16465,19439,12945,18835,22885,19255,23886,19025,25473,24611,19310,18252,22585,21161,21126,18623,24672,18893,24464,17098,21262]),(614162,[15878,25061,20810,15785,22135,8248,5118,20715,17156,8287,26535,26378,26795,18324,31743,22757,29949,18643,23021,23947,15865,17540,17555,22125,9355,15640,21439,22220,18637,22142,10401,13958]),(581245,[19422,7053,10926,23655,16173,19418,15835,27361,15713,28536,9595,17249,33366,14953,11431,19078,12636,20977,24319,11869,13915,12492,27196,23833,16273,21054,26538,16434,20115,14055,10842,18933]),(630333,[32825,22370,18820,16850,15383,10769,23478,15286,19852,12706,25317,30049,19333,18730,11062,22227,11136,14859,22737,16304,27152,16519,23139,16376,31298,21445,10378,13730,23846,29504,15015,21838]),(674533,[28068,14643,34333,16288,15796,22431,19409,24388,30707,20782,22698,22921,24349,25086,21274,26765,19259,26198,2318,12848,23180,27418,17132,23842,15775,21469,19820,18526,25972,12946,18829,19063])]
private def n0_10 : LNR := [(650859,[19077,20482,19626,23053,21445,26973,20471,18687,20483,17876,19929,23144,19160,17642,20103,20029,18458,19720,18912,25122,19492,22676,14420,16860,20000,24874,15376,24095,22740,21265,16613,22056]),(654378,[11086,22480,14965,18563,20683,18973,25079,6821,18476,24533,18815,15332,18321,33725,26568,25256,14246,25149,32649,16360,27215,31217,18707,24831,13559,18978,20552,15202,26334,22179,13616,13908]),(668096,[18512,21734,23501,14104,17135,20571,40093,29919,18636,22705,24694,16836,26195,21723,20037,20081,18214,25274,25246,31524,14023,5134,15976,15578,12008,11131,17230,14388,21026,29434,28186,27248]),(585372,[20071,17048,3589,17989,18660,15826,17649,17830,24488,24772,23851,11415,21850,23385,21223,17753,21884,14903,10882,7326,10319,25545,19176,18223,23503,14929,7119,25612,11639,25721,22714,28478])]
private def n0_11 : LNR := [(689673,[22605,20401,18692,24173,17565,25073,19135,21221,24812,20739,17354,21717,20043,18197,25020,21132,22491,23936,25724,24026,17228,22068,20105,20561,25032,22283,19442,24095,21634,20698,19865,22606]),(613718,[9784,22098,30619,27174,22983,16074,24690,6019,29784,13222,13741,19091,20537,17357,22037,17180,15332,15077,11118,23345,8547,14611,20455,26196,23824,27683,26198,9741,22516,10624,23990,22071]),(646443,[29072,29054,17881,14036,8999,7189,23567,20844,18198,21097,17148,24946,15027,18179,16970,19379,13053,13211,19815,16867,30286,17141,23160,10083,30236,25840,25885,20935,29093,27338,15069,26845])]
private def n0_12 : LNR := [(666311,[20390,22218,19800,22915,19780,20819,17578,17061,22533,24681,19755,17094,21326,15967,15225,18875,20615,24993,19983,25456,24118,22268,23885,20372,22453,17893,24623,21039,17476,23773,20552,20795]),(636883,[25034,7895,15071,26666,15888,23724,21086,18249,9511,24276,13075,24502,30954,24598,9854,23510,17374,20647,27225,16179,10073,13433,26559,25724,13998,27541,23227,29725,21146,19375,13404,17360])]
private def n0_13 : LNR := [(649525,[21028,19163,19834,22052,18838,22864,17040,17776,19928,19042,19826,18883,18151,11891,18018,22885,18541,23319,21785,24310,21066,23182,15934,25310,22928,17995,19999,21416,20854,20861,19393,25413])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 16384 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWK0 cBK0 cU0 268435456 20181 13032728352 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWK0 cBK0 cU0 268435456 20181 13032728352 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWK0 cBK0 cU0 268435456 20181 13032728352 cN0 5 9 = true := by decide
private def cW0 : List (Nat × Nat × Nat) := [(3,1,1292),(4,3,1711)]
private def cP1 : List Nat := [0,1,2,3,4,6,7,9,11,12,13,15,16,20]
private def cB1 : List Nat := [0,0,0,0,165,0,0,0,0,0,165,0]
private def cA1 : List Nat := [0,0,0,0,4,0,0,0,0,0,4,0]
private def cWK1 : List Nat := [40000,40000,40000,40000,43300,40000,40000,40000,40000,40000,43300,40000]
private def cBK1 : List Nat := [20000,20000,20000,20000,15000,20000,20000,20000,20000,20000,15000,20000]
private def cSh1 : LNN := [[11,0,1,1,0,3,4,6,8,9,10,7,11,2],[0,11,0,1,1,2,3,5,7,8,9,8,7,3],[1,0,11,0,1,6,2,4,11,7,8,9,8,4],[1,1,0,11,0,5,6,3,10,11,7,10,9,5],[0,1,1,0,11,4,5,2,9,10,11,11,10,6],[3,2,6,5,4,11,0,1,2,3,4,11,7,8],[4,3,2,6,5,0,11,1,6,2,3,10,11,9],[6,5,4,3,2,1,1,11,4,5,6,8,9,11],[8,7,11,10,9,2,6,4,11,0,1,6,2,11],[9,8,7,11,10,3,2,5,0,11,0,5,6,10],[10,9,8,7,11,4,3,6,1,0,11,4,5,9],[7,8,9,10,11,11,10,8,6,5,4,11,0,2],[11,7,8,9,10,7,11,9,2,6,5,0,11,6],[2,3,4,5,6,8,9,11,11,10,9,2,6,11]]
private def cU1 : LU1 := [[(4,5,6,20000),(4,5,6,20000),(2,8,10,20000),(3,8,10,20000),(3,8,10,20000),(2,8,10,20000),(5,6,10,20000),(5,6,10,20000),(3,10,11,20000),(5,11,12,20000),(5,11,12,20000),(3,10,11,20000),(2,8,10,20000),(2,8,10,20000),(5,11,12,20000),(5,11,12,20000)],[(3,8,10,20000),(4,8,10,20000),(3,8,10,20000),(4,8,10,20000),(5,8,12,20000),(5,8,12,20000),(5,9,13,20000),(6,10,13,20000),(6,10,13,20000),(5,9,13,20000),(7,9,11,20000),(7,9,11,20000),(3,8,10,20000),(3,8,10,20000),(5,8,12,20000),(5,8,12,20000),(5,9,13,20000),(7,9,11,20000),(7,9,11,20000),(5,9,13,20000),(4,8,10,20000),(4,8,10,20000),(6,10,13,20000),(6,10,13,20000)],[(4,8,10,20000),(4,8,10,20000),(5,9,12,20000),(5,9,12,20000),(5,9,12,20000),(5,9,12,20000),(10,11,13,20000),(10,11,13,20000),(4,8,10,20000),(4,8,10,20000)],[(6,7,10,20000),(6,7,10,20000),(5,10,12,20000),(5,10,12,20000),(6,7,10,20000),(6,7,10,20000),(5,10,12,20000),(5,10,12,20000)],[(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000)],[],[(9,11,13,20000),(9,11,13,20000)],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(566803,[20143,21279,24057,22838,19550,18235,22572,27540,24306,17966,20532,22739,15495,18954,21123,21422,27158,22536,23561,19550,22560,16465,23356,22814,23361,26691]),(560056,[28912,12163,16060,27788,32868,20554,29542,22953,26277,22752,23024,20009,25180,29976,11547,14124,14135,17461,16569,20165,9290,22658,23200,25655,10682,36512]),(491101,[35474,12460,15942,19522,13342,19390,11015,20772,24969,17170,25032,17365,9229,19031,26811,17155,21263,16454,18446,29980,19276,23559,15509,4746,15567,21622]),(474682,[29779,10604,14364,16858,6459,15098,16347,22779,24009,15819,27413,22936,13737,16649,28054,19013,19948,17691,17775,24414,19674,24879,7952,8710,13276,20445]),(540706,[22132,4887,20707,28353,28202,15283,30438,24684,22538,21845,19089,23855,27733,33731,9382,8708,20132,22447,21485,25598,10903,19440,15405,28462,14321,20946]),(582405,[18806,18923,32338,19149,20675,23722,28088,17413,27983,39861,26153,16614,21820,29335,24753,24608,25731,17295,25873,7750,21712,23991,16299,12609,22245,18659]),(551468,[29855,26322,24537,17317,20362,18763,17012,34612,15478,28230,24096,18608,13577,25814,17029,32573,12021,26930,9288,20822,23900,18062,20293,29301,17697,8969]),(571443,[17865,17691,29452,15982,25047,17939,19809,15429,32114,18092,20660,20009,27990,19033,31246,23504,8218,22256,31052,30434,29191,14569,31297,22386,13579,16599]),(502810,[19059,25976,19488,34724,21481,30324,11918,18463,19778,8293,17951,19514,23716,24627,19724,19559,11182,19837,27503,9670,18982,8668,14525,16118,25798,15932]),(613858,[21943,21525,18187,37406,26030,27296,15300,23121,19968,28267,20968,34284,28470,8958,32161,19889,28649,23145,16020,20297,30435,32858,20248,25823,15580,17030]),(539396,[7958,28899,23472,13562,25940,20202,25121,30330,6130,18364,24665,16335,14884,24674,30537,13027,18301,12482,29536,24477,9667,33787,24588,20812,22066,19580]),(495224,[9715,17098,9539,14209,14944,22620,14824,15437,20285,29171,24437,9723,18977,17965,15948,5498,17715,34773,20554,15632,26355,18489,24923,25362,26578,24453]),(567780,[34211,32156,21102,10504,17206,22077,17979,16569,15790,13608,27932,27797,35940,21596,9628,16524,32231,21270,25509,21179,23374,18810,25093,19060,22708,17927]),(525883,[8890,22248,27296,25011,18281,25158,17044,12941,20245,24002,15674,26283,19103,15935,6162,30770,21269,16931,13538,33663,13732,23806,24650,13456,23909,25886])]
private def n1_1 : LNR := [(568784,[21378,20937,17469,23152,25178,20353,14674,23639,25031,20301,20594,18479,17352,23110,23468,26314,27182,19711,25875,23088,23070,20776,19145,22493,21968,24047]),(548207,[25905,3980,18016,30870,25249,24136,24097,22087,15862,27780,21717,20771,25882,31264,10006,14721,17955,17895,27764,24140,9811,19757,23507,28616,14529,21890]),(491851,[28544,5473,23071,18522,7581,23514,15328,23670,20762,13365,24297,20082,10426,24415,29389,12786,19461,20590,14628,27210,23826,24457,17620,4967,17824,20043]),(481676,[28233,4792,24350,17631,8836,18761,15507,25499,22503,15325,26510,19215,15981,15667,28143,14819,19961,16288,14442,25170,21071,20500,15063,5169,16944,25296]),(515871,[9685,24633,26718,19956,19024,23221,19854,14033,11965,25833,9811,24287,19465,17835,6590,35816,18885,14889,17528,33459,20051,22731,20976,13036,17822,27768]),(609509,[20870,22915,25209,24695,20677,22266,36141,17797,24138,37439,28704,19455,20056,25471,24982,28689,25161,22888,24047,10430,20087,25044,20949,10083,31970,19346]),(512072,[29973,14200,24662,12986,20443,19452,26719,8646,16168,16583,7402,12031,22680,12267,28124,23560,26872,18651,15191,18528,15062,15445,17026,35655,32299,21447]),(517690,[12086,18017,14062,19604,19146,20948,13116,12896,16508,28390,29270,11658,18793,10962,13708,11899,19376,38237,21921,16724,29423,20151,24720,24271,24522,27282]),(490993,[16032,27015,22123,34874,25913,27634,19929,20559,18886,4981,25706,21671,19325,16773,18995,22618,12434,19218,23489,7527,18799,4733,11950,14408,23762,11639]),(555170,[20881,24096,13864,34901,22296,25372,20819,24044,19043,26158,12257,27510,26291,12425,30815,14335,32366,17063,9646,18647,26129,24550,31246,20251,9160,11005]),(530891,[18095,24967,27182,27757,27279,37139,20661,21119,19017,9222,24285,23186,22153,21559,21355,21875,9202,14889,21397,8758,28637,10472,7971,20670,21608,20436]),(505025,[6711,23087,8415,13164,22851,21120,19153,16204,19145,28061,30363,23679,11739,13792,17435,10218,20881,37497,17477,18851,21951,14792,14701,23684,20867,29187]),(583484,[16728,20958,26385,22065,17134,24540,34823,16437,31078,33893,24480,10018,23696,29105,20339,26156,28429,23219,22912,9152,19918,33123,17005,10780,26369,14742])]
private def n1_2 : LNR := [(560596,[18716,18940,21353,19808,23216,19843,18123,28005,21781,17991,17568,18848,18557,22313,19575,25592,27280,20693,26552,19709,24674,20294,21236,21721,22017,26191]),(566425,[29922,7097,19724,31613,28109,19932,28218,23251,21086,23308,20949,21666,27491,30872,9929,13436,15682,21814,23686,23876,11031,21140,22428,26255,15138,28772]),(493144,[35968,8524,20566,17397,9026,20266,16309,24175,19854,17956,28138,21679,11949,14619,25309,17509,16578,16620,18101,21708,23276,20871,17140,4115,19482,26009]),(570001,[18620,19835,25223,13892,24026,18045,29808,17578,29029,15946,21286,21381,25175,14017,28800,27361,9347,26393,31803,28076,25662,16761,35591,18382,12869,15095]),(528638,[7023,21901,24719,26819,17854,20894,15449,11345,21244,23124,17567,23334,21489,18696,10311,32395,16727,14816,10330,31166,18547,28102,26333,16387,23723,28343]),(539385,[28782,26603,26093,18175,26466,15200,15397,32392,18634,26388,19905,14344,15846,24237,16376,28854,9994,29872,7185,17067,21850,21299,21469,27143,19552,10262]),(571644,[27410,29598,23476,8761,21051,23937,15672,16190,17840,10982,32875,33350,27877,26388,10904,19698,31589,20137,20984,18840,20724,26262,29109,22264,20806,14920]),(533946,[9813,22608,11593,14892,22327,28111,16417,11632,19604,28845,25762,14922,12136,25925,23560,5012,18733,35415,20106,23033,31489,15030,20875,25065,21297,29744]),(507094,[15838,24386,17246,32438,12313,33431,17454,28312,21936,7023,20093,22012,30186,21438,19046,19474,10214,19418,23444,12130,17019,6260,13869,16525,31625,13964]),(566529,[22791,24697,11190,30096,24734,23121,20099,25696,18355,29611,11922,34288,27378,12221,30007,17306,28755,19881,13568,15199,29171,21784,26638,17849,11200,18972]),(506744,[15651,27909,16548,34821,17370,30866,19820,16318,23043,6435,25647,17307,21837,23581,21276,28575,14158,17576,22302,10834,20864,12498,7359,23079,14116,16954]),(530519,[23952,24484,26303,15752,19736,15742,14780,34461,20245,26539,21866,13485,18985,24589,16707,29359,12318,29126,6192,19730,19753,21008,19525,29559,17318,9005])]
private def n1_3 : LNR := [(555765,[21661,22310,21167,17913,19718,22316,19448,29060,23634,20433,17026,18152,19648,20321,19227,22771,25346,18830,25442,19437,22687,16599,21948,20568,21702,28401]),(518678,[26351,9969,16566,26801,22016,18539,32630,18336,20207,25128,21243,24539,20121,26554,6294,14548,15404,13178,25249,17062,13798,19698,22994,30121,5299,26033]),(523308,[28160,14591,17982,11995,26236,25195,22511,5745,19529,15650,9454,16923,16275,17856,29973,27674,25418,19837,16261,16783,11234,20709,20182,34694,30353,22088]),(588699,[21970,16936,24277,14524,29395,21214,23015,17910,30636,19709,24732,15487,31894,14044,33472,27396,9923,20352,29862,35494,25726,15878,31006,21518,15899,16430]),(600923,[23471,26156,30220,23591,23081,20978,29173,14984,31555,41928,25269,19876,17047,27398,24687,19681,29096,21977,28169,13643,18271,22985,13230,11860,27112,15485]),(561425,[14318,32392,27613,23478,25734,19332,23906,28915,5493,17000,24206,16228,16530,19233,30131,13563,18572,18653,28466,25292,11552,34137,18884,23452,20970,23375]),(553069,[25854,27858,18933,7015,27087,18151,19830,16728,18897,9943,32171,24497,35815,25594,10757,16999,39027,18716,15845,24927,24195,23098,18271,16497,20417,15947]),(483391,[9977,19820,14930,19212,15598,18276,11542,8808,20196,26358,25597,10213,15564,9731,13654,6755,16829,38083,20625,13478,28209,19108,28668,22760,21971,27429]),(540221,[13285,33013,25683,21690,22121,17753,23653,27748,7407,17771,23295,15551,15168,16807,25616,11955,17968,13800,30182,24070,11785,36303,22025,25188,20692,19692]),(583324,[17342,19585,13948,29107,21440,24114,18686,27298,15438,32309,12289,33860,31510,23162,34227,16547,27499,17673,14128,15363,31055,22672,26045,22678,17930,17419]),(526090,[27194,15324,21368,15608,17393,17457,27997,7513,13713,14284,11137,19063,18216,20362,32662,27072,23331,22488,13275,14968,15933,15865,22416,34234,30483,26734])]
private def n1_4 : LNR := [(550224,[21112,24476,18118,20211,22849,19894,21207,25389,23336,19392,16702,19459,15300,21916,20113,24108,27336,20506,25311,23888,24737,19179,15710,20958,17161,21856]),(548089,[28803,25313,23848,19267,22392,17009,10236,30824,23074,28557,23061,16050,14885,27368,14740,27425,8124,21295,7615,20110,26668,21376,23531,33069,24240,9209]),(529534,[26881,14728,22080,4727,27655,24876,19680,11069,21677,19316,12146,25411,18364,16440,29507,27388,21708,15436,15474,13781,13785,20621,15149,33286,29415,28934]),(553246,[9661,21806,28516,25132,12936,29958,19177,17403,16300,24430,13815,31018,19397,18467,8614,32983,19705,25228,17693,37002,12706,25085,20743,14316,26356,24799]),(562089,[21174,19675,7371,27626,25395,30931,22682,30838,18089,25045,11713,26118,32654,12437,29483,16477,29290,19272,9896,16330,24784,24334,29432,15289,18139,17615]),(541378,[17935,36851,28422,20418,23438,14466,17461,28451,13294,17814,15763,17551,17500,19165,27324,6934,15471,18868,30924,21053,5112,34053,24466,18836,24962,24846]),(572172,[31701,35586,16669,17301,10900,12704,21720,10916,17068,17060,34218,26322,35739,25846,16877,22990,31258,17247,19799,23912,20415,18730,21694,22650,19623,23227]),(563875,[27937,31985,26301,15595,20559,17277,16864,10901,17253,7823,28785,21991,34112,30893,14339,17369,33243,23475,16231,24063,24474,22407,26152,19306,16201,18339]),(551706,[12652,31559,28628,21696,22942,17568,21545,26368,10606,18121,23349,15142,15379,22002,28342,9844,16895,10953,27632,22476,15689,37590,23441,26342,23310,21635]),(580792,[16590,14506,20433,17171,24862,15910,27253,17926,27283,17284,24936,24067,27830,17537,31067,29210,10849,21041,34013,31009,28162,16348,33202,22038,17201,13064])]
private def n1_5 : LNR := [(566568,[19229,19858,19180,22021,21104,16522,20733,26690,24117,17906,20502,25683,16562,20800,19654,24987,24771,23569,24193,17426,23916,21816,22012,21249,25674,26394]),(538357,[23076,4951,15109,28184,30431,17498,27577,21562,17936,20887,26156,24015,23819,29148,10728,14919,21872,22603,24316,22137,4012,23915,23428,26845,14162,19071]),(478343,[32860,9949,14185,13738,11804,19841,18129,20955,18517,19586,22227,22668,13561,18968,25511,16588,15878,16923,18089,24612,24476,22953,12902,2206,18592,22625]),(508434,[9144,30643,22007,22152,18064,18585,20102,12740,22063,28646,13700,27638,14240,20425,11542,27274,22099,18853,10869,34628,10475,13373,20143,12598,19668,26763]),(587349,[17468,23665,23708,26235,13557,25921,32927,15456,33567,32462,25346,9910,22001,31907,25646,28823,25506,20804,23294,10193,20245,30081,14683,15576,19499,18869]),(529883,[23995,21781,20349,14351,21714,13447,11840,34598,15974,28172,20243,15600,19754,31543,17299,29416,9643,23793,9661,21525,26908,20288,19125,29222,21756,7886]),(577412,[34593,35017,18456,13594,14877,20149,15418,12068,21149,16051,27903,24943,35111,26293,8880,18157,30246,21362,24053,20616,22671,23845,25500,21473,24021,20966]),(533997,[10127,19376,18052,19974,19126,29550,13909,17388,19301,27298,28901,9964,19526,14250,17934,6829,22276,39587,18781,18507,25447,16002,26646,25240,20826,29180]),(489977,[14594,26340,21976,35157,24878,24960,21030,18387,17380,5402,25340,19354,21593,18657,20081,21723,13637,18278,21647,10223,20438,8075,10532,15168,21896,13231])]
private def n1_6 : LNR := [(560361,[18167,20167,21037,22740,23898,15720,16854,24426,22510,16376,18875,19608,17602,26425,23475,24211,27380,21604,24554,19610,24823,20832,23074,21150,21937,23306]),(474851,[34006,11533,18261,17774,11949,15188,11841,20972,20574,18631,21925,21954,14052,15960,25782,16728,15132,19842,22624,17948,15415,24740,18455,739,16046,26780]),(570368,[14930,21278,20660,12257,21970,15676,31258,21524,36367,15625,19586,24646,30126,17318,30717,22433,8529,28871,28400,29361,20290,16452,29152,20326,15782,16834]),(518769,[6159,19176,32073,23347,13799,19894,16307,14274,14830,24576,10074,30476,24753,22564,8711,28867,21223,19254,14137,36318,19931,20388,19611,11900,22690,23437]),(558220,[14772,17817,31079,18139,18490,22855,30784,15674,32193,39344,26760,13004,21091,23015,20264,23233,29141,14341,25744,7238,24063,24214,15440,10754,24852,13919]),(547706,[15766,34306,26645,21238,17165,15545,26720,27085,6247,20354,21403,17169,16793,16260,26377,11896,18095,15923,32737,27624,16022,32519,14579,26488,20947,21803]),(603312,[32742,37303,20212,14393,14061,28936,21928,15029,22777,12416,27689,26333,28527,34206,13245,13865,30809,23594,20099,25865,22484,23419,28319,21365,23734,19962]),(543367,[22382,24386,14964,33377,20840,22456,21631,25282,22130,26643,8492,26664,25805,8779,29096,12683,31448,19013,7991,15745,25750,22606,29031,21487,12423,12263])]
private def n1_7 : LNR := [(548700,[16217,17630,21370,19681,21570,13681,23499,26751,23559,16908,21052,23199,17337,21081,18742,22800,25912,21073,21994,18737,24578,19915,22509,20552,24899,23454]),(523971,[23310,25599,22678,16081,18670,14420,15169,33568,22623,27913,19099,16622,18001,27668,16971,28617,10384,27040,7093,19270,21288,22453,18490,29303,15873,5768]),(538286,[22520,12972,24896,9621,25684,24433,20337,9950,16116,17738,14908,23520,23257,19384,33335,28214,19766,14701,13226,14721,17581,22031,13564,35950,30365,29496]),(602428,[22858,19766,23924,13884,31914,27253,30065,20839,34764,15181,21960,16996,28975,13246,25334,24413,11461,22726,29372,35728,25710,18579,33795,18680,19946,15059]),(482298,[15808,23650,18128,31905,21048,30685,18976,19913,18989,7280,21665,20148,20965,18051,16586,19542,12763,15441,25847,9434,21667,10341,10350,17102,28104,7910]),(587406,[25299,22562,11601,38836,26512,19848,16412,21658,21067,24965,11825,34193,25397,14727,30135,18965,26484,22207,13588,18081,29375,29761,29551,20761,17169,16427]),(570069,[30562,34828,21793,7755,20357,24559,17289,17792,21638,12772,31151,28650,30741,24372,11809,19701,31260,16546,19281,16801,21730,21411,26015,22285,14295,24676])]
private def n1_8 : LNR := [(569733,[19214,20881,20645,23378,17472,21844,21426,26270,25224,19369,21061,18488,15412,22696,20668,23847,26755,17698,24405,22046,24585,18806,25743,25451,23404,22945]),(545284,[23315,3065,19535,26441,25945,18508,27630,26883,13310,26021,23145,20997,29692,28340,11530,19166,21788,21559,29108,21565,9917,15595,19018,29183,10803,23225]),(494585,[33589,6443,22257,18297,12202,19972,16277,23399,20208,13948,29673,20406,10679,18091,29890,14789,21054,16044,15530,28268,23348,20142,14044,3364,15390,27281]),(565230,[19663,20489,11347,10640,28701,18772,26620,16864,28905,20043,24848,23731,25641,14718,30927,29224,7212,20642,32932,31301,23383,15484,29977,19255,18028,15883]),(509916,[8784,23451,22065,25250,14445,22910,15294,8920,17411,25336,11412,22638,21914,18535,9133,35977,19179,14451,17256,34894,18356,24721,19039,13990,17095,27460]),(583900,[28700,33114,27288,11366,17626,19870,19702,15351,18271,15516,34011,30887,33640,29605,12824,14724,30459,15278,18232,23503,29228,18551,21934,22932,21096,20192])]
private def n1_9 : LNR := [(548353,[20477,18842,15062,22924,18006,20106,22411,22738,22612,19125,19340,23315,16379,22900,17586,20433,23366,16309,22757,20251,23093,22465,26370,23811,28657,19018]),(553935,[30042,7018,22929,27363,26824,18897,30579,27964,19814,24960,19369,21310,25715,23196,6556,15156,20276,21761,24634,19806,11375,16962,19398,29512,10774,31745]),(519566,[29570,16970,26984,14267,20734,20644,28023,10064,17501,16652,8281,17098,19981,11592,31119,23369,26125,24015,11502,17381,10686,11545,20135,30692,31266,23370]),(555179,[19918,18582,19378,10517,21938,20024,33968,18430,27404,17149,19242,21268,24715,12271,27692,26836,7757,24854,33655,24739,30093,18410,36292,16232,10472,13343]),(523829,[18927,36852,21189,19880,20616,14906,22221,25500,7146,22566,18566,9082,16346,16790,26275,12831,15444,8626,32584,25975,16114,31465,17270,22970,18758,24930])]
private def n1_10 : LNR := [(548913,[20093,21995,15783,23510,22438,18220,22963,19993,25388,18930,19704,25975,14791,20516,17332,20167,21828,20103,22866,24018,23917,25390,15567,23341,24714,19371]),(550268,[23825,25611,24484,19139,20652,11845,11498,34343,22838,26913,25410,17484,20583,27577,20584,31373,10923,28459,6919,21486,20685,23676,14417,31452,14669,13423]),(521985,[27595,15310,25295,8029,20515,21506,16604,10788,18551,19317,3586,21544,15786,22407,31786,23680,26797,24423,21143,14664,10592,16449,17752,35646,30245,21975]),(610766,[25860,21958,14950,34289,25285,29566,21619,24233,11655,31027,16068,34011,27679,12372,32403,21673,26374,28812,17602,17313,29014,26602,27469,16289,19670,16973])]
private def n1_11 : LNR := [(562367,[20769,20625,17301,22057,24042,20126,23966,26806,24331,15990,16956,17024,18982,21716,17313,23814,24762,20956,20753,23754,25628,23024,20675,20565,24584,25848]),(526367,[25577,6891,22332,26132,29968,17489,24235,22590,22696,25929,20273,20822,27113,26773,8305,12029,17669,14411,24277,18010,8008,18719,21427,26574,10382,27736]),(539687,[6078,23448,26567,24910,15030,21533,13408,17022,18483,27184,14207,31959,21344,24351,12980,31822,18958,18216,18645,33207,13186,15258,25437,13129,26109,27216])]
private def n1_12 : LNR := [(561346,[22447,23020,20800,23771,21740,17273,25087,26986,22322,19425,16121,17335,20204,21032,20255,20553,23729,21620,23003,24474,25340,16111,18162,19195,25236,26105]),(573926,[18101,20612,20316,15020,24458,12943,22535,16132,38763,17772,25464,23161,29209,13589,32495,24755,11437,21106,27999,33720,22822,17706,26525,25225,17179,14882])]
private def n1_13 : LNR := [(562080,[20031,19729,23181,19248,20450,20642,23460,28887,24041,17627,18104,23778,17144,17641,18481,20696,25820,23796,25057,21696,24580,20361,17108,22476,24551,23495])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cB1 cA1 cSh1 cWK1 cBK1 cU1 16384 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWK1 cBK1 cU1 268435456 20964 11426721696 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWK1 cBK1 cU1 268435456 20964 11426721696 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWK1 cBK1 cU1 268435456 20964 11426721696 cN1 5 9 = true := by decide
private def cW1 : List (Nat × Nat × Nat) := [(4,3,1711),(10,3,1806)]
private def cP2 : List Nat := [0,1,2,3,5,8,9,10,11,12,13,15,16,20]
private def cB2 : List Nat := [0,0,0,0,0,0,135,0,165,0,0,0]
private def cA2 : List Nat := [0,0,0,0,0,0,2,0,2,0,0,0]
private def cWK2 : List Nat := [40000,40000,40000,40000,40000,40000,41350,40000,41650,40000,40000,40000]
private def cBK2 : List Nat := [20000,20000,20000,20000,20000,20000,17500,20000,17500,20000,20000,20000]
private def cSh2 : LNN := [[11,0,1,1,2,5,6,7,8,9,10,7,11,2],[0,11,0,1,6,4,5,11,7,8,9,8,7,3],[1,0,11,0,5,3,4,10,11,7,8,9,8,4],[1,1,0,11,4,2,3,9,10,11,7,10,9,5],[2,6,5,4,11,1,0,2,3,4,5,7,8,7],[5,4,3,2,1,11,0,4,5,6,2,9,10,10],[6,5,4,3,0,0,11,3,4,5,6,8,9,11],[7,11,10,9,2,4,3,11,0,1,1,2,3,7],[8,7,11,10,3,5,4,0,11,0,1,6,2,11],[9,8,7,11,4,6,5,1,0,11,0,5,6,10],[10,9,8,7,5,2,6,1,1,0,11,4,5,9],[7,8,9,10,7,9,8,2,6,5,4,11,0,2],[11,7,8,9,8,10,9,3,2,6,5,0,11,6],[2,3,4,5,7,10,11,7,11,10,9,2,6,11]]
private def cU2 : LU1 := [[(2,8,10,20000),(2,8,10,20000),(4,8,12,20000),(8,12,13,20000),(8,12,13,20000),(4,8,12,20000),(6,12,13,10000),(6,12,13,10000),(2,8,10,10000),(2,8,10,10000),(4,8,12,10000),(2,8,12,10000),(2,8,12,10000),(4,8,12,10000),(3,9,12,20000),(3,9,12,20000),(8,12,13,20000),(6,12,13,20000),(2,8,12,20000),(3,9,12,20000),(3,9,12,20000),(2,8,12,20000),(8,12,13,20000),(6,12,13,20000)],[(3,7,9,20000),(3,7,9,20000),(6,7,13,20000),(6,7,13,20000),(3,7,9,20000),(3,7,9,20000),(6,7,13,20000),(6,7,13,20000)],[(3,7,8,20000),(3,7,8,20000),(5,7,12,20000),(5,7,12,20000),(6,10,11,20000),(5,7,13,20000),(6,8,13,20000),(6,8,13,20000),(5,7,13,20000),(6,10,11,20000),(6,10,11,10000),(6,10,11,10000),(3,7,8,20000),(3,7,8,20000),(5,7,12,20000),(5,7,13,20000),(5,7,13,20000),(5,7,12,20000),(6,8,13,20000),(6,8,13,20000)],[(6,7,12,20000),(6,7,12,20000),(6,9,13,20000),(6,9,13,20000),(6,7,12,20000),(6,7,12,20000),(8,9,13,20000),(8,9,13,20000),(6,9,13,20000),(8,9,13,20000),(8,9,13,20000),(6,9,13,20000)],[(7,8,12,20000),(7,8,12,20000),(7,8,12,20000),(7,8,12,20000)],[(9,12,13,10000),(9,12,13,10000),(9,12,13,20000),(9,12,13,20000)],[],[(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000)],[(11,12,13,20000),(11,12,13,20000),(11,12,13,10000),(11,12,13,10000)],[],[],[],[],[]]
private def n2_0 : LNR := [(108527,[4328,5055,4506,5025,4560,5401,5203,3335,3221,3961,4254,4015,3986,4252,3671,3616,4288,4261,4465,4820,3875,3378,3509,3791,3832,3919]),(110077,[6166,3311,4710,2931,3188,5164,1695,2094,4354,4353,5236,3718,4205,5724,3107,5194,5936,2298,4832,4723,4179,3784,4609,5529,6119,2918]),(101177,[4569,4385,3604,5104,4823,2048,3786,4524,4950,3527,1651,5848,2940,3568,4516,5571,5597,4131,3988,3581,3754,3593,2124,4974,2981,1040]),(102365,[3765,4052,3775,4586,4773,2181,4347,4844,5312,3294,2111,5068,2867,3786,4345,5302,5717,4423,4434,4433,4612,3942,2520,5363,1473,1040]),(100978,[4602,5871,4754,1939,5317,3430,4247,5551,3594,5028,4789,1808,2533,3961,5384,3004,2861,2679,2078,3070,4960,3475,3481,4015,4957,3590]),(103664,[2552,2538,3385,4411,5020,4914,4494,4842,5577,4475,5115,2561,4804,1726,1783,5154,3208,5911,3690,4067,2744,4334,4363,3675,5882,2439]),(110990,[5458,2446,5174,2842,3944,3837,5048,5673,4993,4823,3501,4687,5256,3601,5624,1454,5646,4937,5845,4155,3334,2555,5836,2367,4063,3891]),(101489,[1939,3516,5459,4316,3578,2883,5081,1804,4880,3488,2122,4557,6139,5700,4004,4588,2849,2733,3858,2482,5875,3327,4141,2427,5114,4629]),(120893,[3694,4757,1826,4960,4966,5549,5553,4843,4956,3799,3142,3499,1881,6262,4958,4412,5742,5261,5294,2594,5360,5680,6206,5063,5352,5284]),(115554,[6545,4087,5277,7070,2260,4331,3237,6371,4739,5703,4411,4156,3775,5284,3547,4766,2160,4037,3847,4781,4691,5508,4764,3003,3071,4133]),(118065,[5056,5640,4515,3379,4523,4181,3675,4985,4755,2732,5161,5124,6422,4585,4712,5988,2982,5986,3739,3846,3602,2023,3874,6450,3631,6499]),(103479,[1746,3458,5171,4716,4225,4334,3931,2035,4710,4749,2073,3931,6478,5815,4712,4838,2930,2615,3481,2692,5334,3743,4825,2810,3689,4438]),(100820,[2485,4192,3904,5314,2807,243,3804,4454,1583,4856,5429,2916,4693,4525,2554,2712,5720,4398,4594,3838,2603,4764,3741,5029,3540,6122]),(104883,[4299,4912,4445,2239,5328,4110,4399,6120,2869,5959,5042,2017,3949,3790,5227,2908,4275,3429,860,3393,6685,3656,2907,4425,4685,2955])]
private def n2_1 : LNR := [(108701,[4845,4936,3953,4646,4373,4925,5230,3181,3833,4362,3832,4850,4206,3224,3316,3551,4476,4225,3876,4846,4270,3444,3849,3515,4572,4365]),(111837,[5480,1966,5130,2610,3548,5120,3423,2649,4604,4871,6196,4923,3797,5483,3045,4360,5794,1940,3905,5188,4596,3670,5165,6827,4925,2622]),(97272,[4571,3763,4487,4932,4843,2749,3276,3643,4788,3374,899,4311,2139,4344,4248,5447,5336,4840,3950,4789,2529,3459,1879,4961,1691,2024]),(110577,[5460,3355,4017,2394,4175,4025,4786,5586,5281,4249,4032,3767,6309,4461,5944,1608,5602,4556,6664,3815,2882,3549,4861,2096,3653,3450]),(109159,[1723,3787,4002,3262,2360,5396,4086,4509,2535,4539,4363,6669,3179,4491,6671,5271,4138,5028,3052,6155,3243,5580,4041,2852,4747,3480]),(98678,[2835,2653,3645,3615,4303,4993,5036,5081,4195,2821,4259,2038,4847,2502,1300,4782,2109,5576,3330,4258,2852,4615,5837,4508,4414,2274]),(101446,[2579,3364,2049,6572,3751,755,3388,3969,2971,4732,5048,3328,5392,4147,3597,1623,5401,3660,3465,5030,3182,4558,3535,5756,4325,5269]),(100783,[1820,2797,5965,5763,3532,3608,4403,1889,5040,3477,2945,4909,4585,4402,5160,4480,2883,2005,4104,1923,5170,2598,5649,2939,4419,4318]),(112979,[4935,3927,1677,3814,4249,4582,5527,4045,4667,4865,2547,3255,1092,5662,4211,4332,4005,5424,5452,2512,4739,4312,6141,5652,4870,6485]),(123714,[6542,4702,6020,6700,3336,2861,4327,5263,5369,6657,5380,3997,4162,5018,3791,5348,2672,4719,4519,5066,5407,6381,4270,3001,3665,4541]),(118666,[4298,5334,1579,3962,4360,4736,5756,4270,4607,4047,2414,2988,2713,5278,4431,4848,5661,4807,5429,2771,5708,6171,5948,5648,4876,6026]),(104601,[1983,3304,5238,6447,3253,4595,4572,2502,3832,3894,2574,3838,6017,4979,5445,5203,2832,2740,4781,1812,5594,2823,4275,3328,5270,3470]),(100342,[3011,3759,4420,3642,4448,5857,656,4058,4560,2317,5140,4454,2429,2025,3373,2501,3944,4915,5436,3167,6532,5261,2716,3158,2808,5755])]
private def n2_2 : LNR := [(108883,[4571,4651,4672,4832,4613,4580,4860,2927,3018,3984,4549,3861,3846,3961,4161,3954,4211,5371,4221,4570,4568,3145,4439,3798,3865,3655]),(111002,[6149,2360,5060,2181,2766,4312,3276,2946,3996,3678,5024,3901,4315,5134,2682,5374,5693,2552,5023,5271,6179,3787,3957,5741,5944,3701]),(105711,[2450,2890,4383,3858,5123,4875,5048,4153,6108,4238,4790,1973,4486,2106,1975,5379,2910,5758,4462,4291,2250,5407,3753,4470,5565,3010]),(92948,[3999,2565,4176,3452,4197,5238,1543,3686,3522,1363,4290,4781,2836,1908,3990,2342,2850,3455,4721,3075,5072,5024,4053,3788,1387,5635]),(102616,[2823,4243,3453,2419,1993,3568,4219,3650,2130,3976,3782,4286,3337,4201,6004,6363,3605,3913,4819,6588,2508,5178,4082,2208,3934,5334]),(122658,[4871,4961,5521,3940,5585,4537,3321,5747,4575,2576,4432,5429,7124,4352,5453,5726,3823,5629,2059,4783,3288,2967,4537,6858,3911,6653]),(100126,[2724,3692,2236,5396,3308,312,2956,4772,3247,4868,6485,3482,4855,5594,2439,2229,4710,5026,4833,3630,3723,2462,2888,4540,3890,5829]),(102811,[1940,4036,4710,4725,4267,3433,4430,1206,4682,5622,2243,4012,6524,5247,4664,4720,1944,2116,4930,1994,5087,3529,4656,3587,4381,4126]),(122369,[3925,4902,1623,5266,4615,6399,5036,5004,3858,4781,2556,3565,2959,5303,5065,4549,5673,5009,5186,2760,5460,5984,6021,5827,5682,5361]),(116580,[7524,4252,4484,6797,2644,3853,5005,4831,5693,5231,5734,4563,4081,4852,3948,4702,2780,3669,3224,3858,4357,6260,4013,2386,3510,4329]),(116902,[3882,4777,1167,4786,4636,5834,6078,4610,4698,3239,3523,3708,1970,5850,4249,5472,6529,4591,3702,2278,5269,5000,5067,4205,5199,6583]),(104968,[3147,3551,1962,2459,3199,3652,4490,4007,2019,5267,4049,6537,2458,3727,6067,4981,2267,3971,4263,7519,3036,4808,4357,2604,5836,4735])]
private def n2_3 : LNR := [(109618,[4733,5028,4234,4531,4959,4516,5255,3076,3030,3499,4830,4545,3955,4746,4036,3550,3635,4590,4434,4461,4342,3927,4205,4019,3997,3485]),(105291,[2121,4954,2889,2650,1072,4854,4068,3543,3208,4533,4498,5223,3324,3776,6231,5779,3396,4610,4434,6754,3477,4586,3313,2689,4938,4371]),(101889,[3786,6322,4044,1958,5701,3382,3350,5773,3929,5150,4459,1041,3135,4141,5581,2596,3441,2484,2193,4452,5745,3743,3270,4263,4159,3791]),(99390,[4266,3792,3540,3485,4768,5295,1504,3182,4238,2782,5009,4814,3827,1472,4257,2711,3466,3705,5806,1885,5214,5995,2577,3707,2612,5481]),(114343,[6877,2767,4514,6226,2384,4492,5042,5596,5332,6643,5438,3169,3816,5826,3771,5035,1670,4696,4196,3608,4390,5241,3253,3525,2049,4787]),(125994,[5282,5856,4968,4073,6276,3850,2521,5282,4979,3899,3833,5673,7143,4141,5764,5457,2860,5259,3731,5563,3624,2715,5071,7128,4589,6457]),(102818,[2435,4052,2861,6625,2738,865,3351,4176,2538,4218,5595,3560,5153,4613,3506,1576,5951,4434,3817,3943,3399,4484,3304,5476,4958,5190]),(101211,[1271,3565,5105,4391,3748,4704,4832,1987,3999,5232,2077,4927,6385,5564,3157,4810,3304,2545,2701,2180,4734,3757,5102,3273,3557,4304]),(119303,[4285,5884,4892,4900,4463,4643,3948,6088,5812,2154,4998,5915,6208,3829,4585,4928,3843,4725,2975,4318,3278,1756,4171,6279,4313,6113]),(118550,[6163,4050,5524,7332,3360,4083,3224,6428,4660,6400,5194,5611,3243,4712,2706,4829,2922,3763,3867,4679,5248,6386,4970,2049,3019,4128]),(104261,[3817,3505,3363,4007,6845,3517,4180,3992,5096,3689,4906,2021,4777,2292,2051,6165,3372,4021,4118,4239,1493,5777,6108,2727,5415,2768])]
private def n2_4 : LNR := [(109395,[4220,4626,4521,5202,4706,5233,5487,3826,2963,4048,4455,4239,3785,3559,3876,3799,4449,3963,4468,4647,4108,3295,4383,4022,3651,3864]),(100160,[4785,4600,2858,3909,4895,1922,3153,4252,4411,4935,1756,5038,2659,3884,3200,6370,5431,5104,4759,4227,4327,2578,2740,4350,1886,2131]),(115445,[5258,2796,4893,3171,3557,5265,2600,3353,4082,4588,5799,5509,4564,5189,2783,5424,6514,2595,3892,4886,5450,3928,5007,5713,6557,2072]),(98492,[4448,6061,4782,1940,5090,4033,3368,5520,3374,5109,4543,2534,2287,3795,5127,2540,2284,3030,2117,2450,4438,3188,3213,4245,5786,3190]),(103886,[3996,4587,5498,2959,3658,4495,2430,2782,2947,3121,4213,5234,4163,1862,3238,2931,3931,5385,5090,2433,5943,7348,3203,4289,2856,5294]),(105578,[2474,3761,2601,2645,2018,4384,5198,4289,2782,3773,4843,5564,3645,3908,6545,5981,3550,3623,4005,6266,3300,5525,2991,3047,4386,4474]),(99362,[3324,2758,3743,3955,4699,4365,4829,4736,5448,2506,3802,1990,4231,2641,1556,4657,2918,5587,2953,4574,1853,5178,5118,3701,5405,2835]),(103160,[2023,2946,4783,4612,5247,3568,4662,2101,4447,3857,2453,3985,6586,6097,4644,4726,2404,2400,3594,3072,5727,3684,4260,2757,3918,4607]),(118923,[3510,4222,2092,4574,4703,5463,5491,3594,5568,4459,2714,3981,1516,6852,4573,3338,5884,5996,3717,3218,5697,5185,5798,5717,5070,5991]),(103075,[1666,3754,4333,4384,4655,3048,5109,2594,4466,3525,3100,4921,6601,6204,3186,4607,2073,2660,4317,2997,6507,3291,4722,2258,4075,4022])]
private def n2_5 : LNR := [(110500,[4577,5194,4101,4957,4736,5354,5191,3560,3603,4183,4103,4309,4667,3767,3817,3454,4983,4026,3983,4364,3899,4697,3341,4190,3615,3829]),(107436,[5317,2485,4431,3009,2617,5378,2462,2187,5202,3744,5180,3988,4113,4894,3059,5459,6163,1215,3895,5468,3641,3721,4303,6366,5256,3883]),(107540,[2550,3501,1796,3228,3544,4567,5013,4520,2707,3844,5436,6210,3371,4353,6197,6227,3967,3825,3538,6475,3589,4687,2784,1755,5063,4793]),(100089,[2388,1578,4770,4577,4535,5833,4200,5910,5021,2727,3577,1368,4519,2878,2482,4493,3198,5529,3064,4605,2146,4629,3542,4249,5596,2675]),(109195,[4998,3154,5228,2361,3085,3808,4951,4654,5939,5038,3168,4906,5306,3401,5280,1219,6176,5289,5096,4325,3079,2518,5805,2098,3922,4391]),(102509,[4228,7046,4717,2156,4452,3366,4235,4132,4248,5664,5849,2277,2529,3750,5381,3014,3066,3563,1735,2936,5212,2963,4312,4245,4759,2674]),(116081,[7094,3832,5456,6462,2768,3544,4975,5157,5054,6291,4967,4168,3380,4567,3251,5157,2139,3686,3630,4898,4904,4936,4726,2809,3455,4775]),(123221,[4792,5832,6002,4074,6445,3918,3219,4910,4052,2880,5257,5420,6522,5319,5414,5994,3069,6140,3689,3517,2501,3298,4522,6149,4426,5860]),(120831,[5240,5324,4295,3798,4849,4179,4024,6248,4125,2144,4550,5272,6996,3532,5362,6541,3952,5155,3076,3888,4223,3022,4947,6330,3286,6473])]
private def n2_6 : LNR := [(110747,[4269,5073,4320,4637,4234,4801,5224,2813,4265,4305,4716,3844,3932,3562,3990,4011,4531,5185,4515,4853,4455,3334,3333,4065,4361,4119]),(104613,[3606,3897,4757,4228,5025,4654,393,4205,3988,2721,5656,4761,2795,2040,3139,3326,3880,4691,5858,3715,6572,5360,4365,2560,2681,5740]),(103475,[2855,2846,2437,2303,3110,3850,5190,3702,1847,5294,4908,6197,2563,3816,6371,5994,2025,3967,4390,6084,2959,4808,3801,3056,4467,4635]),(106764,[2326,2971,4686,3507,5786,4449,5225,5248,5394,3995,4153,2466,4701,2221,2228,4564,3045,5537,4208,4385,1559,6489,5035,4558,5636,2392]),(108537,[5812,3647,4080,3151,3331,4212,5239,5320,5857,2902,4210,5291,5319,4499,5480,1141,5981,4715,4456,3593,3107,3459,5604,982,3814,3335]),(119730,[4542,3889,2225,4658,4918,5630,5328,5173,3836,4164,2321,3505,1991,6184,4481,4275,4992,5059,5240,3245,5813,4866,6001,5343,5770,6281]),(115215,[6813,2911,4994,5994,2675,4989,4275,5516,5527,7289,4817,2984,4468,5075,4340,4413,2165,4418,3110,4159,4877,6036,2429,3681,2508,4752]),(101133,[2720,3460,2960,6597,2653,0,3556,3930,2269,4990,5913,4435,4516,4292,2797,2454,5785,4656,3948,2917,2833,3872,3662,5692,4681,5545])]
private def n2_7 : LNR := [(109854,[4077,5231,4849,4542,4066,4705,5174,4814,3352,4041,3913,3985,4480,3681,3548,4113,4544,3242,5450,4633,3991,3646,3571,4182,3801,4223]),(115833,[5723,3222,4764,2984,3814,4915,2585,2736,4878,4036,5698,4482,4219,6766,2673,4492,5790,2711,5079,5909,5284,4187,3981,5779,6329,2797]),(98076,[4472,4656,3684,4537,5177,2563,3078,3117,4340,4073,1613,4882,2361,4480,3784,5429,5301,4899,3498,4551,3333,3512,2981,4747,1265,1743]),(101620,[4674,5128,3183,4015,5020,2721,2773,4080,4688,4486,1551,5833,3146,4338,4125,5721,5155,4999,4339,3367,3454,4389,2085,4671,2386,1293]),(101620,[3285,6369,5697,2166,5257,3673,4034,5522,3543,5162,5123,2385,2155,4580,4796,2643,4158,3036,960,2831,4479,3564,4461,3591,4688,3462]),(99186,[3906,3097,4472,3120,4266,5512,2113,3457,3795,2170,5292,6125,2505,1151,3928,2481,2641,3961,5506,2353,5155,5761,3480,5079,2444,5416]),(98844,[2228,2454,5451,5258,3508,4098,4573,2565,3025,3462,1608,3953,5618,5322,3519,4722,2290,3325,2868,3014,6430,2509,5642,3021,4168,4213])]
private def n2_8 : LNR := [(107921,[3737,5013,4240,4704,4344,4884,4380,4389,4235,4762,3766,4452,3362,3029,3416,3546,4759,3112,4419,5186,4043,3458,3968,4164,3945,4608]),(108007,[5937,3485,4403,2458,4192,4665,2468,2332,4399,3624,6489,4533,3966,5956,2412,5317,6165,1286,4300,4159,2656,4598,4815,4657,5091,3644]),(103422,[4718,4398,3010,5292,5255,3016,3304,3122,4527,4390,2413,4957,3120,3564,5239,6339,5900,5577,4111,3461,4322,3389,2300,4591,2233,874]),(106295,[5767,3801,3627,2108,2528,4833,4680,5094,4922,5351,3251,5045,5937,3778,4911,1399,5481,5054,5713,2499,2322,3542,5753,2356,3383,3160]),(98274,[4908,5521,5450,1730,4984,2678,5513,5811,3095,3868,4405,2298,2516,3509,4896,3784,3333,2430,1703,1865,4669,3301,2920,4211,5698,3178]),(98944,[3656,4192,3091,5423,2383,1258,2768,3817,2009,3641,4099,1495,5204,5367,4020,2037,5201,4202,4482,5372,2527,4703,3771,5020,3620,5586])]
private def n2_9 : LNR := [(109499,[4180,4739,4596,5003,4756,4999,5157,4529,3088,4094,4410,3995,3975,3592,3730,4480,4640,3691,5184,3956,3861,3084,3623,3712,4060,4365]),(111987,[4906,2217,5051,2607,3821,5029,3229,2996,4834,4153,6222,4188,3778,5589,2671,5241,6351,1987,4497,5384,4566,3720,4637,5898,4826,3589]),(102631,[4127,2947,3423,3861,4407,4713,3898,4573,4614,3528,3328,1120,5657,1339,2421,6076,3219,5771,3647,4351,3045,5192,4834,3814,6037,2689]),(114149,[5414,2235,4720,2689,4364,3547,6038,5099,4840,4082,4299,4047,6364,3119,6945,2377,7029,4959,4583,4516,4858,4109,6028,2397,2334,3157]),(121955,[5206,5751,4077,4414,6110,4843,2681,4700,5163,2500,5118,5581,6711,4525,6453,5132,2553,5506,3778,4345,3276,2677,4284,6611,4567,5393])]
private def n2_10 : LNR := [(108481,[4587,4979,4677,4527,5094,4625,5342,3669,3148,3942,4032,4144,3849,3620,3716,3759,3998,3406,5194,4697,3485,3868,4060,4187,3577,4299]),(107318,[2209,3536,3573,2580,2363,4030,4904,4629,2214,3731,4703,5576,3105,4208,6529,6307,3443,4290,4377,6728,3495,4813,3629,2803,4998,4545]),(103078,[2823,2443,2833,4628,5454,4074,4756,5269,6070,2680,4209,1754,4834,2563,2143,3993,2090,5395,3945,5827,3004,4832,5855,4332,5176,2096]),(118169,[6208,4749,5345,6633,1798,3891,5005,5908,6383,5639,4668,4024,4059,4549,3341,4888,2790,3764,4156,5296,5257,5538,2541,3353,3638,4748])]
private def n2_11 : LNR := [(110558,[4419,4946,4799,4902,4720,5312,5048,3327,2784,4192,4055,3949,4499,3831,4190,3673,4478,4465,4387,4804,4046,4283,3668,4408,3565,3808]),(108408,[5260,3569,4292,2614,3187,5333,2384,3039,4947,2860,5560,4197,4386,6890,2521,3867,5596,1310,5099,6047,3742,4551,3498,5569,5373,2717]),(105662,[4735,5632,5724,2004,5630,2868,4627,5152,3969,4476,4914,2747,2759,4698,5861,2458,3182,3680,1994,2781,5076,4169,2402,4726,6344,3054])]
private def n2_12 : LNR := [(107555,[5364,5248,3618,4412,4016,4242,3870,3250,3611,4245,2914,4029,4707,3136,4041,3743,4077,4042,3875,4991,4308,4130,4338,4061,4672,4615]),(110913,[4310,4197,4703,2139,2376,4730,4455,5078,6582,5912,3945,4985,5710,3690,5539,1453,6191,5186,6218,3420,2594,2484,5762,1818,3725,3711])]
private def n2_13 : LNR := [(109023,[3764,4240,4951,4426,5027,4976,4979,4439,3527,4422,3970,4801,3796,4360,3800,3450,4122,3200,4413,4321,3260,4546,4224,4915,2986,4108])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cB2 cA2 cSh2 cWK2 cBK2 cU2 3072 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWK2 cBK2 cU2 9437184 4155 448864650 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWK2 cBK2 cU2 9437184 4155 448864650 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWK2 cBK2 cU2 9437184 4155 448864650 cN2 5 9 = true := by decide
private def cW2 : List (Nat × Nat × Nat) := [(6,1,3282),(8,3,1323)]
private def cP3 : List Nat := [0,1,3,4,5,6,7,9,10,12,13,15,16,20]
private def cB3 : List Nat := [0,0,0,0,175,0,0,0,0,135,175,0]
private def cA3 : List Nat := [0,0,0,0,3,0,0,0,0,3,3,0]
private def cWK3 : List Nat := [40000,40000,40000,40000,42625,40000,40000,40000,40000,42025,42625,40000]
private def cBK3 : List Nat := [20000,20000,20000,20000,16250,20000,20000,20000,20000,16250,16250,20000]
private def cSh3 : LNN := [[11,0,1,0,2,3,4,6,7,9,10,7,11,2],[0,11,1,1,6,2,3,5,11,8,9,8,7,3],[1,1,11,0,4,5,6,3,9,11,7,10,9,5],[0,1,0,11,3,4,5,2,8,10,11,11,10,6],[2,6,4,3,11,0,1,0,2,4,5,7,8,7],[3,2,5,4,0,11,0,1,6,3,4,11,7,8],[4,3,6,5,1,0,11,1,5,2,3,10,11,9],[6,5,3,2,0,1,1,11,3,5,6,8,9,11],[7,11,9,8,2,6,5,3,11,1,1,2,3,7],[9,8,11,10,4,3,2,5,1,11,0,5,6,10],[10,9,7,11,5,4,3,6,1,0,11,4,5,9],[7,8,10,11,7,11,10,8,2,5,4,11,0,2],[11,7,9,10,8,7,11,9,3,6,5,0,11,6],[2,3,5,6,7,8,9,11,7,10,9,2,6,11]]
private def cU3 : LU1 := [[(1,4,7,20000),(1,9,10,20000),(1,9,10,20000),(1,4,7,20000),(2,4,6,20000),(2,8,10,20000),(2,8,10,20000),(2,4,6,20000),(4,6,9,20000),(6,9,13,20000),(6,9,13,20000),(4,6,9,20000),(2,4,6,5000),(2,4,6,5000),(4,6,9,5000),(6,10,11,5000),(6,10,11,5000),(4,6,9,5000),(1,4,7,20000),(1,4,7,20000),(2,8,10,20000),(2,8,10,20000),(2,10,11,20000),(2,10,11,20000),(1,9,10,5000),(1,9,10,5000),(6,9,13,5000),(9,10,13,5000),(9,10,13,5000),(6,9,13,5000),(6,10,11,5000),(2,10,11,5000),(9,10,13,5000),(2,10,11,5000),(9,10,13,5000),(6,10,11,5000)],[(3,8,9,20000),(3,8,9,20000),(7,9,11,20000),(7,9,11,20000),(3,8,9,20000),(3,8,9,20000),(7,9,11,20000),(7,9,11,20000)],[(4,10,11,5000),(4,10,11,5000),(4,10,11,20000),(4,10,11,20000)],[(5,10,11,5000),(5,10,11,5000),(9,12,13,20000),(9,12,13,20000),(9,12,13,5000),(9,12,13,5000),(5,10,11,20000),(5,10,11,20000)],[(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[(9,11,13,20000),(9,11,13,20000),(9,11,13,5000),(9,11,13,5000)],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(691564,[21070,25791,23775,24013,23323,23301,20963,17953,21364,20829,24156,18645,20955,19999,24366,19178,20753,21972,23089,27057,21352,20086,25334,19268,23220,23999,19386,23332,12829,19279,22683,18244]),(636954,[18678,32021,11847,21659,15082,21889,28442,16039,22084,21782,22007,14101,12644,24671,26623,24713,10236,17120,14536,26374,6668,18050,12021,20294,19555,12887,31594,18889,25556,22409,19993,26490]),(686930,[11782,28182,17729,18391,25435,6573,15444,22988,29090,18181,20754,33988,16527,13838,17642,31686,19525,25051,26953,25653,24512,24766,19006,18336,16748,20305,16936,21092,24084,30155,31409,14169]),(650994,[17036,30937,15686,22609,15271,21843,22162,22821,18233,13878,23985,11330,7919,27052,25333,22582,20126,12929,14824,28944,14423,21512,9686,23373,22739,13769,31659,24221,26978,20394,20841,25899]),(690494,[27521,31362,26157,10812,11527,28638,16372,13128,10333,16067,15114,23910,20346,23775,19182,25320,14337,29582,25556,17420,31211,25047,29333,23786,26144,22545,19966,21639,31847,18906,15110,18501]),(743645,[26839,17942,25358,18522,26384,24812,21547,20205,30207,33534,29706,15200,22546,32205,12519,22159,21023,26686,19658,19023,31015,14721,16256,16636,22718,22300,31159,33234,26285,20574,27024,15648]),(714171,[19978,20384,19140,20787,25578,14579,42156,24272,20716,30904,15000,22499,19977,21580,34561,15306,22701,16639,22421,17489,30021,31143,23037,17109,19187,19369,10379,33947,26111,20041,16153,21007]),(706665,[30240,16245,10329,24323,24257,23330,25975,25915,21706,19252,10106,30837,28244,30656,20152,21057,18161,22491,18656,26321,25454,18246,30711,23662,24403,6557,29874,16202,12995,27276,28043,14989]),(680693,[33075,23082,25529,31275,26818,10922,12392,25955,20115,22791,17213,12309,22543,25820,28013,26886,25747,24462,15364,11828,18783,27824,25492,17217,10360,21948,18879,14117,24962,8456,27738,22778]),(682001,[30648,12302,24951,29190,23172,27111,27629,18476,20957,20705,29769,27481,15733,11604,13510,20571,24707,34842,13579,20051,20405,24904,10538,16544,25615,18785,14894,15325,17918,29748,15752,24585]),(683901,[19728,18996,21486,28662,17395,20653,21314,28988,33250,17317,20992,14517,31459,28339,13464,15700,11515,19597,34317,17602,15020,27712,17641,32089,26122,26717,13284,19511,23301,23453,10872,12888]),(664835,[26374,10507,28971,27807,24173,10406,5311,20725,20743,22458,17839,16400,23741,28731,26004,26832,29728,20560,14310,25121,18999,30502,20503,12366,20360,21410,18989,12792,23303,11294,20144,27432]),(747013,[16131,23131,23717,18186,22508,23817,19631,28709,8553,23024,27920,23977,36758,15430,21098,18452,25578,23831,18962,19722,7437,26453,23747,30861,27542,25169,22731,30897,24412,24826,35257,28546]),(695698,[26571,30356,33050,14979,12150,26947,19746,16619,9419,22544,20874,31676,19761,20464,22129,35878,14373,15909,24690,17291,22609,20113,28473,21606,24213,21863,23983,20042,26857,21514,10335,18664])]
private def n3_1 : LNR := [(696790,[20589,19195,21290,22065,22062,25353,21782,20008,23855,16249,27209,17694,20899,18931,25827,25643,23408,21357,23043,19838,19534,21349,28338,16744,19805,23969,20781,22896,19814,22938,23156,21169]),(678852,[10504,27364,21051,17605,28891,9522,14530,23268,30415,16402,19032,31404,20584,14107,18947,31565,22736,26263,22128,26118,23486,15906,17700,23609,20735,15824,13939,24674,24411,27511,23528,15093]),(698033,[13554,26140,19460,17536,31133,15972,17082,15163,26926,9411,15096,34831,18473,20122,14231,33127,24887,28755,25882,29469,19662,22317,11432,23973,16024,25972,17787,24060,27751,25410,31071,15324]),(723777,[31806,15285,11479,25559,22664,22809,25569,24181,17029,20160,15168,31964,23361,31753,25177,22690,17086,22627,21309,20294,26247,17617,31235,25542,27038,11907,29983,17502,11125,27243,35261,15107]),(699447,[24845,33597,31458,18166,11802,24534,17370,17440,15993,18029,15158,27469,20493,20977,17036,26465,16595,21928,25838,16089,27780,28614,32419,19140,25551,17953,28173,24992,24541,19438,8660,20904]),(709727,[17282,21972,22960,16862,28974,25782,19004,24242,27073,36006,27018,15717,15418,28913,7995,25901,26871,16896,12569,18705,30736,19075,19549,15508,24752,22823,31353,30363,19218,21607,23098,15485]),(665340,[26254,10306,12740,13146,21507,23267,17309,20548,14318,29447,13537,15157,11160,12080,24070,18999,27263,27668,30167,26718,21425,14150,25027,27509,22323,25281,23402,14500,34195,19494,17941,24432]),(711525,[18726,18827,29513,14892,24154,14746,22498,29848,15934,15116,22932,15396,34031,12655,17381,15178,18192,19500,12755,26678,17867,30260,25512,34996,21814,28838,30256,28975,19918,22745,25424,25968]),(724659,[20462,31897,22928,15728,21888,26208,23093,30866,26757,17599,21642,15577,35605,24093,26814,19520,25576,23562,32430,17005,32185,15253,8268,19044,22180,23347,20209,11765,16975,20763,23279,32141]),(640406,[27529,12150,29323,24371,19309,28072,30757,18485,18838,19188,28102,28827,13506,10993,12569,14790,20217,25602,16053,20667,19848,25814,8213,16958,24203,17031,10809,13803,13311,25405,20556,25107]),(693165,[17902,33463,18723,13379,22991,18627,21533,17711,17099,20222,28036,21553,32985,27130,24148,15171,28773,24484,33562,14582,29056,11635,15457,20198,22219,25211,21769,14256,11999,19244,16985,33062]),(663568,[30108,22080,27704,31869,25266,15195,12237,21428,20455,27440,15850,19345,26751,24064,30759,24520,21152,19813,16187,12743,18411,23510,16962,18596,13540,24789,16668,16830,22652,4760,26835,15049]),(739857,[25068,15654,25796,19576,26838,25705,23300,21883,29140,32187,28736,21521,21398,31063,10176,24223,27315,21019,16044,13548,27417,14173,18243,19044,18369,25054,35231,30078,29868,21539,21673,18978])]
private def n3_2 : LNR := [(687606,[21392,21413,19799,25333,20795,24145,20428,17206,24374,16383,23431,17348,21405,17386,23394,22993,26508,19862,23048,20005,20208,20922,26761,17375,21230,23619,21698,25352,16985,23535,21338,21935]),(638768,[20007,27690,18154,17147,9901,17521,28921,29287,20095,14336,24267,9809,11589,24854,30111,19995,15721,23110,15678,28065,10092,13974,14761,16321,21193,14342,30882,23594,27710,19654,21876,18111]),(734174,[19243,20492,16921,18424,29462,18730,38782,26290,20536,30997,19184,22178,19490,21848,33758,19926,23159,17478,17990,19103,28252,33427,26200,17653,22452,22354,9495,31339,25933,22976,17527,22575]),(672527,[23836,15133,16193,21068,24554,22262,17287,22038,21196,31097,11955,20953,13294,10748,21323,13198,15975,23596,28513,26123,21618,12030,29208,21069,24688,33552,24037,12311,27586,18530,22061,25495]),(700616,[25820,18658,12471,24461,16389,21817,24983,16033,14283,18470,10597,24194,28258,28617,21685,14684,29538,27800,18312,22295,30134,20928,26640,25627,29001,11560,27242,14773,21678,29771,31667,12230]),(706042,[26058,16081,25818,8598,23448,22942,24242,22049,31170,34044,28130,17467,20583,25842,7149,26568,24096,17457,20575,12951,24569,18508,21346,17316,21629,17297,31992,31206,22757,19906,27512,16736]),(636563,[27999,20122,23639,29750,23651,27753,29237,25474,18675,19943,28373,24263,19681,9383,11689,17325,17438,24966,11742,12915,19758,21370,10752,18774,21606,16934,13564,11482,17632,25331,15420,19922]),(761471,[19129,26231,26187,25248,26630,26650,12797,31744,16351,20953,21486,24768,30045,14707,21218,11927,24833,21270,16685,25040,14209,31589,22855,34255,21618,21823,32106,31498,24761,25609,26288,30961]),(665742,[32531,17073,27721,26754,24338,8799,9105,23188,19797,21666,17380,13082,26952,27747,26510,31144,25195,20040,14035,22667,19757,29024,21864,16697,13872,20428,16721,12841,23391,6794,24280,24349]),(716116,[18093,15005,20370,33570,17825,22600,22445,21703,34736,21519,22738,18295,24978,31857,18866,18319,14054,21501,36929,22735,15647,30301,18955,34768,22156,25493,20720,19373,23340,20609,11466,15150]),(658893,[24434,14537,30209,28738,25356,27640,26869,20722,16370,17689,34224,28438,11705,17187,12056,14545,22491,28557,15350,17330,20570,22261,12813,18231,19531,15562,14587,14160,19888,26992,16909,22942]),(659408,[15396,10615,18942,16393,24161,25211,20393,19503,18482,31728,14597,19966,12804,12006,21487,18700,21168,21998,27581,25803,17110,11456,30152,25203,17766,29210,22132,10826,30588,21520,19496,27015])]
private def n3_3 : LNR := [(697638,[19056,25545,22162,25890,19964,23858,23198,21300,21853,21571,23391,18351,22237,19289,17993,21050,25781,23212,23524,27916,25301,20051,26918,21275,19824,18795,18293,23735,18139,18299,20368,19499]),(683631,[16834,16534,24408,15373,25602,23377,14507,15658,30498,33232,30611,22254,24089,28320,11472,20413,19561,19992,15572,15361,28624,11179,17893,11005,24144,22015,29367,32912,24034,19567,21580,17643]),(718841,[16438,17169,20372,18838,29229,16242,36184,21280,19673,28278,18876,20576,21439,20605,33672,16652,24328,18369,23188,18639,25757,34867,22002,14011,26304,17903,11027,32790,28084,24872,17656,23521]),(687201,[26448,16741,11550,17619,27419,25190,19629,20693,21191,31932,20316,20837,9068,10874,24723,13928,18876,19732,26145,26122,25473,12194,27939,29472,26475,32704,19710,9913,28810,16127,23614,25737]),(738932,[30092,33754,32380,18289,16038,26281,18490,16116,13346,17860,21639,30554,18814,25390,24374,20638,13229,27193,25099,18233,31750,27969,28777,18977,28635,26851,27149,21097,31053,18970,14374,15521]),(728378,[18030,29218,23271,11877,20629,27622,25570,27804,25269,21198,22070,18868,28944,24478,28908,23022,26825,24252,32882,14687,32089,17195,9344,24261,22257,23821,20477,11094,13650,19284,23865,35617]),(654713,[21583,13756,24317,19948,21571,12839,23482,22895,24890,13122,19823,9175,25878,29171,11827,14916,14112,18165,27744,20310,16332,30447,22171,34161,29044,31518,20331,19498,11360,24642,13459,12226]),(735371,[25866,24674,22179,15077,19920,21801,16075,25620,16167,26516,27930,26832,38352,10874,25600,15594,18280,23811,14541,28131,12907,27074,22185,33600,19064,24257,25413,33431,19055,22349,25563,26633]),(724135,[18792,24016,22710,19347,19309,21543,15878,28890,23993,21929,23741,25437,29123,16042,19337,12428,18001,21414,10748,19624,13942,27653,32654,33572,11608,22105,22869,31691,22186,27652,27000,38901]),(670179,[17395,14328,13897,23978,14270,23485,17202,26431,27692,20847,22563,19970,26927,33181,16725,19947,18237,15419,30929,22311,11344,29592,18854,30458,25775,29670,11370,19570,20202,24350,9335,13925]),(697191,[20148,9192,16149,31283,15456,23727,25885,23828,14155,17983,12010,32851,27549,31132,23323,25288,22987,15990,15436,23753,30284,15669,25024,20595,23798,15546,29331,15054,16071,27566,31946,18182])]
private def n3_4 : LNR := [(689713,[24031,22206,22869,22626,18012,24509,22256,21485,25497,17402,20558,22544,21772,18121,20292,19071,25282,18063,25106,26555,20699,22959,23999,16289,20888,21921,20512,25406,18644,16516,24108,19515]),(644085,[23665,24895,11845,21491,16944,17468,26465,20723,14578,12419,23959,9238,13725,26912,22091,24903,18112,14485,14841,32588,14524,14841,9623,21661,25185,18376,27118,25738,29253,19152,18345,28922]),(715298,[19145,28498,16568,23782,23908,4634,17680,22708,28286,22745,20338,32159,21688,8131,17015,37791,18880,30263,25694,29038,23065,22985,14800,19523,19295,23402,20377,24762,22410,32662,25467,17599]),(662412,[19085,31357,12207,26599,10460,19629,27600,22886,18651,19635,26406,16260,11273,28572,25606,21633,8763,20297,15676,25852,8775,19997,12025,15961,20308,19474,29240,21260,29262,16980,30298,30385]),(737308,[24204,30045,33075,20676,17684,33842,16305,20460,7021,17169,21021,27109,22901,26065,21983,34852,11947,21279,25300,21466,28978,25334,28464,17289,22556,24453,21365,22680,34744,20967,15367,20707]),(715637,[15380,17795,21890,20033,26783,14093,43330,20601,18616,27219,21502,21210,16927,22348,35035,16701,22848,27103,24297,17285,27069,26935,24831,20988,18181,20643,13623,35013,23713,19198,16116,18331]),(683095,[17172,10774,18992,23579,27630,24644,20026,18407,25259,30199,15113,21729,12539,11883,24425,14439,21345,22279,33551,26756,16210,17578,27668,28671,13214,24158,33999,12143,32329,17658,13217,25509]),(628189,[27038,15883,30723,23912,23208,5680,8117,15285,18297,26219,23051,11082,22703,20571,28791,26070,26066,16834,16910,17208,21415,25716,22252,22690,20125,11597,14250,11572,17343,10617,27199,19765]),(766346,[19084,35039,26948,18195,19214,23850,25565,24315,28995,23465,22026,22651,24699,30477,24859,20697,34640,21168,29522,19775,32227,17574,15434,23495,23005,26398,21402,9504,14325,25076,22533,40189]),(655433,[28817,25214,26683,21449,28800,15477,9563,21808,21953,27459,14010,19117,22002,28794,30418,23902,29839,24137,8609,19930,13777,25341,20545,21848,19011,21420,16984,11852,16142,7894,18817,13821])]
private def n3_5 : LNR := [(706324,[20826,21757,19635,25278,20294,25039,22907,19100,25376,19292,24426,18944,22455,19287,24833,25796,22661,23735,23048,24622,18660,20441,28152,18945,22254,22808,20791,25405,15232,20324,23322,20679]),(659948,[17212,31031,17362,21653,18906,20247,34488,18628,21555,15343,18708,11269,17880,26166,18833,21880,15910,19983,17166,30115,8940,20500,13444,18576,22981,14956,31136,16394,31768,16396,23141,27381]),(691523,[13150,26705,19411,21803,28228,11754,14588,19544,32457,13604,17156,34786,23804,9628,17556,33149,23822,20286,20057,22009,23503,19420,15249,20197,22474,23048,17706,24075,30159,29327,24267,18601]),(688460,[22119,14768,11536,26188,24909,20352,23717,21197,14016,18274,13919,31015,32955,29320,24291,18313,23760,18687,18632,20089,24836,14559,27578,20889,29316,9804,30821,14195,18097,27795,25936,16577]),(758433,[25953,17187,23770,16893,21808,21415,24015,19710,34323,36377,36869,23150,25060,28278,10580,24924,24224,19947,19112,19725,28103,20838,22086,13594,19715,26920,35586,24811,28992,20923,24077,19468]),(720304,[18146,17827,21272,17399,26501,20062,32066,22772,22550,24539,18911,22029,17550,28269,34797,13561,18134,18455,19252,17880,26379,30137,29387,17794,18972,19017,7464,33386,29614,26236,19753,30193]),(756779,[23050,24499,23469,20552,20244,24339,16901,29820,16579,26377,28280,31187,32657,15135,23902,14448,22793,24345,12418,23939,14309,28794,18929,37856,21978,26503,28512,33451,18880,17593,25487,29553]),(651847,[34727,22678,29420,25953,25055,11559,11761,18791,19419,25978,14228,16973,20443,27745,23700,26531,27151,13939,15082,16268,12529,23107,22091,16960,16942,24832,12921,14425,17583,16353,25517,21186]),(696168,[19449,32906,22014,15824,22733,22779,21477,24304,25794,19961,18674,19962,25429,24515,25625,17666,24459,20851,33804,19261,31592,16231,11595,21090,12750,21898,22860,17555,8212,21634,19265,33999])]
private def n3_6 : LNR := [(697156,[20368,20651,16627,21741,20051,23658,23606,19223,23450,18792,27666,21077,26934,19441,20869,26218,26281,22906,20528,19390,20013,19745,26892,22415,22197,21665,18936,23612,21155,17415,20014,23620]),(708283,[16349,24018,18682,19791,33326,8359,19790,18619,24696,12828,23814,31227,18020,11818,21322,34358,18838,25133,25527,21727,26182,24699,13806,23392,18358,29171,20177,22204,23816,28703,32284,17249]),(642779,[19972,6715,14110,19237,20764,25817,14298,20493,22530,28719,10989,26499,13373,10420,23026,16104,20144,20357,24413,19485,17595,11926,21285,24164,22944,32970,24016,16840,30459,16478,19681,26956]),(719506,[24997,31368,35155,14606,9600,30890,14888,15189,13450,19466,20950,28837,19143,25553,22653,29636,9008,24245,22739,18983,32550,25229,32821,21932,21991,22788,20247,21709,29860,19727,16387,22909]),(687839,[21122,16595,19640,12475,24253,29504,16025,23745,29470,34056,24647,14657,19809,29761,10094,26529,21535,19038,18303,16550,24298,20188,18487,11482,16964,20767,29916,32093,22861,25134,25120,12721]),(682621,[19190,13221,24046,27004,14856,20089,18980,26196,28834,17109,21779,14609,22386,33136,21003,20067,13448,21356,35183,18818,13877,22763,17947,34984,28677,25267,12877,25359,14738,27778,13735,13309]),(746565,[17540,22807,32890,17399,25413,25111,16725,28561,15026,22053,23706,23267,31245,16363,21820,12579,24947,23855,15180,27508,7369,29040,25632,30782,22169,27058,29350,29393,21099,27399,27826,25453]),(623465,[25655,17319,27561,24927,20704,25652,26140,27147,18057,15631,32739,26828,13948,12125,13416,11203,21734,26689,17703,16987,18251,21575,14951,13203,16847,14111,14363,11232,16971,25495,16864,17437])]
private def n3_7 : LNR := [(699007,[21996,21790,22107,28385,21980,21643,26649,19060,19854,18719,22312,16861,22395,19078,20435,26798,23297,23421,20831,20427,22263,17017,26032,22507,23978,22854,20407,25938,19116,19001,19273,22583]),(715247,[21814,16427,30729,17967,28210,24647,18448,16778,26564,33438,32179,15111,19920,30595,14738,20519,21463,17770,19986,16043,31275,12250,16315,18767,16489,21392,29515,31246,24342,27819,25747,16744]),(625077,[19657,11662,15566,13425,29412,22693,13342,16950,13550,25438,16061,20894,15867,11932,18447,11876,25901,18655,36534,19152,14829,8017,27462,21518,20737,24510,21875,16379,28859,18391,16561,28925]),(680621,[23004,13826,11808,25648,16867,26222,26012,14626,17423,18661,13754,29542,31521,25648,27021,20560,17422,19566,13434,21165,27776,18587,26287,26580,17438,16187,31493,13765,15339,29519,31845,12075]),(726713,[19097,36377,23722,18439,15681,22400,23934,26221,31332,20711,17827,19292,27805,26285,22945,18298,34024,21690,31653,18382,33204,15642,16622,20482,19692,24828,22921,8383,12380,20966,20336,35142]),(655904,[23302,15305,30447,27027,23146,27512,22076,23216,20499,21009,36081,23819,14770,11681,19881,18202,16107,24780,18228,20957,23796,26106,13295,21740,22668,8562,14035,9406,16379,22556,17657,21659]),(730185,[20256,26251,30386,19944,19465,20541,17096,36714,13310,21514,21405,22810,26081,14854,20459,12361,27861,19274,13100,24405,13964,24550,24188,33231,20129,28102,24647,33120,18747,26832,28721,25867])]
private def n3_8 : LNR := [(729543,[24066,20902,20334,27155,23041,25008,23732,20137,23182,20213,25156,23548,21617,19856,23004,26175,28295,23299,23161,24698,19967,19871,24657,23161,20398,22847,23037,27325,17912,20370,18959,24460]),(666148,[10122,28223,18762,10473,30655,13704,16229,13981,30403,13052,15837,32208,17453,17274,15365,31790,24606,26355,20730,28349,20698,21076,13299,23890,21437,23274,14705,23673,20617,22017,30921,14970]),(698121,[18189,30049,21816,21730,28141,5639,19329,18965,32930,12915,18726,33944,15218,13924,18485,26124,21865,26761,25435,23753,23020,19700,20134,19779,17591,24642,20437,20947,25478,29659,30358,12438]),(673294,[24565,27301,28839,12730,12701,28872,15348,16283,7835,18027,17084,30335,20013,24298,17521,30791,10947,23894,27613,22068,25002,29958,27477,12620,15359,24941,21873,26824,22913,19077,10463,19722]),(708764,[25371,19039,23414,13662,27090,24746,16871,15407,30933,35109,29328,12339,23292,24466,14707,21631,23487,15263,23117,17778,27379,22879,17313,15730,18608,18097,35784,29318,21186,29942,22287,13191]),(667256,[30874,20535,28227,27746,20543,12389,9241,15356,19404,28126,15427,15494,23174,28741,24291,25637,29877,25389,17505,20680,12544,30522,19445,16505,18297,20481,14699,13605,20167,12431,26072,23832])]
private def n3_9 : LNR := [(700130,[23843,24412,17535,24637,20999,24926,22772,20097,22182,21909,23038,22892,21653,18596,25183,23022,23006,12485,20682,22337,21595,21558,24342,20374,21727,27198,18685,21427,18640,25603,22955,19820]),(666331,[20902,32494,15857,25524,14372,17742,27616,18694,18077,22600,22624,10332,12815,23980,28200,30209,12115,20019,15884,23438,9043,15408,11272,23215,29586,11391,32604,25742,24458,23467,19605,27046]),(633977,[23151,12044,15705,10649,18956,25790,22965,26879,20815,24866,14340,20571,13766,8752,20286,14081,24003,22205,25441,21044,15892,11764,26971,26585,16522,24858,21564,9716,34882,17404,20416,21094]),(647828,[17340,11894,13834,29934,15683,21788,20359,20356,12631,20100,9997,30153,31355,29220,18629,16302,20105,20774,15934,28306,31472,12756,27304,19371,17538,5587,26059,19675,13129,24240,27978,18025]),(673904,[15719,15013,18520,27292,10694,20886,16862,26291,30542,18894,23954,15035,24366,33348,15104,18239,14384,20625,33245,21357,16145,27792,18359,33373,26563,25877,10801,22886,21706,21487,16939,11606])]
private def n3_10 : LNR := [(714351,[18281,22041,19871,23890,21114,24194,23814,25698,26004,22117,23139,23600,21629,22239,19954,26439,27647,22327,18867,23582,20724,17508,27420,23899,24368,21081,18822,21437,18138,19122,20833,24552]),(730612,[15723,22691,17870,21258,32515,13257,37147,27060,15692,27707,18980,21808,15723,24022,33033,16161,27144,17722,25205,21726,27111,34660,26709,14473,24345,20065,11914,31356,28215,23297,17979,18044]),(638458,[20987,9709,14119,18526,16357,19013,15495,23694,19820,24366,15118,18126,9279,6656,24229,13646,24129,23242,27013,18169,25067,12968,25666,21289,23897,33905,25436,15863,28136,17886,21463,25189]),(640099,[22908,20961,22871,27694,26717,28579,22737,20558,13607,16979,35668,21638,11648,14098,8942,13256,22799,27045,16759,17053,22892,28651,15809,16722,21105,12599,13959,11847,17203,25816,18931,22048])]
private def n3_11 : LNR := [(705391,[21562,21970,22850,23332,21545,28584,21701,16564,23869,20675,24444,20748,25327,20661,27426,22701,22873,18719,18650,26739,22062,17511,21589,20577,20394,22645,17101,22574,24044,24509,21682,19763]),(677861,[20794,32365,11344,26045,14214,17103,25928,21343,18054,17561,27704,13755,6612,29841,25739,22780,10944,18967,19251,30206,12942,17181,14728,16369,27212,17654,30175,24894,27649,16619,32961,28927]),(713900,[27754,31643,31982,11245,13010,30803,18165,18669,14593,18889,16805,27088,19700,23200,17035,28361,10665,21685,25532,21235,31806,29641,30649,20340,29497,21053,20490,23108,26813,14894,19567,17983])]
private def n3_12 : LNR := [(698639,[21054,22496,20879,23098,21340,22938,23820,21512,26256,18587,23592,19529,20810,20549,20840,26337,21342,26805,21859,17995,19408,19773,30163,22262,19405,21283,22443,24278,15933,19317,20802,21934]),(694563,[26094,9299,14750,24944,24068,18706,30252,17233,13607,15384,12415,24568,28361,28977,20548,21186,18773,19589,17999,27116,33114,22305,25412,31309,23443,16129,31075,14928,13170,25227,27119,17463])]
private def n3_13 : LNR := [(717905,[23132,19885,22476,25324,23239,26555,22205,20402,25298,18820,24447,17469,25830,17923,25275,24397,23255,23199,22175,24374,20530,20420,26760,18066,25489,23333,22402,24324,17903,21404,19208,22386])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cB3 cA3 cSh3 cWK3 cBK3 cU3 16384 32 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWK3 cBK3 cU3 268435456 21665 15019911200 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWK3 cBK3 cU3 268435456 21665 15019911200 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWK3 cBK3 cU3 268435456 21665 15019911200 cN3 5 9 = true := by decide
private def cW3 : List (Nat × Nat × Nat) := [(4,5,9551),(9,1,1867),(10,5,9747)]
private def cP4 : List Nat := [1,2,3,5,6,7,8,9,10,11,13,15,16,20]
private def cSh4 : LNN := [[11,0,1,6,2,3,4,5,11,7,9,8,7,3],[0,11,0,5,6,2,3,4,10,11,8,9,8,4],[1,0,11,4,5,6,2,3,9,10,7,10,9,5],[6,5,4,11,0,1,1,0,2,3,5,7,8,7],[2,6,5,0,11,0,1,1,6,2,4,11,7,8],[3,2,6,1,0,11,0,1,5,6,3,10,11,9],[4,3,2,1,1,0,11,0,4,5,2,9,10,10],[5,4,3,0,1,1,0,11,3,4,6,8,9,11],[11,10,9,2,6,5,4,3,11,0,1,2,3,7],[7,11,10,3,2,6,5,4,0,11,1,6,2,11],[9,8,7,5,4,3,2,6,1,1,11,4,5,9],[8,9,10,7,11,10,9,8,2,6,4,11,0,2],[7,8,9,8,7,11,10,9,3,2,5,0,11,6],[3,4,5,7,8,9,10,11,7,11,9,2,6,11]]
private def cU4 : LU1 := [[(2,9,10,20000),(2,8,10,20000),(2,9,10,20000),(2,8,10,20000),(4,11,13,20000),(4,11,13,20000),(2,9,10,20000),(2,9,10,20000),(8,9,13,20000),(8,9,13,20000),(4,11,13,20000),(4,11,13,20000),(2,8,10,20000),(2,8,10,20000),(8,9,13,20000),(8,9,13,20000)],[(6,8,12,20000),(6,8,12,20000),(6,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,8,13,20000),(3,10,12,20000),(3,10,12,20000),(4,12,13,20000),(4,12,13,20000),(3,10,12,20000),(4,12,13,20000),(4,12,13,20000),(3,10,12,20000),(6,8,12,20000),(6,8,13,20000),(6,8,13,20000),(6,8,12,20000),(7,9,13,20000),(7,9,13,20000)],[(3,10,11,20000),(3,10,11,20000),(6,9,13,20000),(6,9,13,20000),(5,9,11,20000),(5,9,11,20000),(3,10,11,20000),(3,10,11,20000),(6,9,13,20000),(5,9,11,20000),(5,9,11,20000),(6,9,13,20000)],[(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000)],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(750205,[18803,15391,17754,16925,21148,19131,16176,17157,17368,17379,15444,16278,22612,16012,22755,20310,17704,19973,23744,20247,21758,16196,19572,23426,20325,15430,16091,21981,17327,20175,22081,16541,20254,20216,14922,16991,20890,15986,18776,18956]),(746924,[21610,6049,21476,17561,22564,15837,19858,17110,14416,22474,26790,19565,11750,20959,11122,21460,22071,13091,25065,15372,23616,4572,17891,14677,19148,22926,25269,18391,22523,23069,7346,19293,26043,15757,15061,22987,16642,15883,30887,18743]),(759991,[23135,16702,16188,21251,27744,24567,21405,15967,12256,18275,21882,21239,15619,17973,12971,24934,18833,13961,20681,33500,23827,29849,22192,21351,19551,16622,18753,8956,12501,8363,26172,17200,23492,4980,19650,21444,8885,27599,17054,12467]),(764590,[23168,21608,13437,14326,9407,17220,25287,22116,19104,22901,24214,18680,20999,15380,28461,10220,17805,12493,22946,24782,11381,21978,16129,26355,8518,21076,22257,17793,26260,18433,10739,15626,28718,22460,19650,13855,16547,21250,10259,30752]),(755568,[11724,21946,15844,22758,21030,13987,21714,20264,16848,15516,15726,28339,18498,30367,31721,22636,22423,12314,6935,7874,27044,22316,21630,26632,11030,23021,12767,21219,18395,14707,13870,16845,17204,17519,20528,15858,25326,17554,20473,13166]),(695212,[21854,19674,15603,21525,6908,25552,11271,17396,29920,19964,13738,11447,9770,19735,10571,25267,6360,15000,18210,14015,21331,20786,21399,21724,19736,22398,19435,18487,5543,20648,14223,16787,11007,18493,19135,12187,18978,17586,14665,26884]),(703611,[17911,17687,22917,16310,21930,24479,14256,13276,16682,15870,30697,21087,18533,16112,22226,15395,9853,25529,25223,4104,10069,27886,19854,17397,18917,20589,14815,14085,25308,9806,19859,16700,17440,15474,16153,19715,7254,8053,20117,14043]),(741239,[17990,18616,11088,23979,17971,18028,15219,19879,19300,16065,5739,26357,20096,16892,13955,21114,16819,10663,16927,21937,10343,9742,17595,14033,25431,20005,9928,21554,30239,9229,22969,23251,14416,23767,25437,21404,13848,20814,28874,29726]),(754906,[19180,15917,18357,21519,8074,29480,18292,19830,16410,17371,14343,21677,18111,11520,25895,11400,29670,27610,20113,16005,20360,16155,25249,8269,18755,14525,26708,21143,13275,10141,13262,22898,14705,25674,13169,24948,21993,30701,19804,12398]),(743531,[26539,24855,22935,20212,26741,15591,29406,13076,30172,9307,17197,11293,27354,15703,15408,14695,18359,6719,23197,15830,14972,23685,18034,8281,17875,14306,17012,16064,17781,26240,18166,26702,14600,25833,16343,15552,18808,21077,19674,7937]),(755308,[12742,19280,27040,3260,7280,23668,25144,17307,21758,13276,24035,20226,11662,20440,20062,24888,22976,25303,5498,25827,23899,19294,8249,22680,20902,12606,11476,17394,18045,25750,22203,23802,19905,22706,24601,24420,18781,13083,17661,16179]),(713770,[10777,24543,18952,17996,16054,11448,10671,18621,12927,15952,20178,14854,23086,24977,16818,19217,28864,20954,21264,16564,10764,18423,10643,11241,16053,16103,28848,24245,15424,24042,27748,16656,13618,7559,18693,10854,18293,21778,13401,24667]),(776181,[17081,22190,28270,25864,29330,15154,28716,18227,33409,19541,18565,13797,18342,18631,18554,12150,22845,11866,19055,23534,11906,23350,22929,11821,25794,13756,19791,21500,22796,24476,17622,22699,11575,22439,14575,12020,25129,13317,14516,9049]),(734564,[21181,12650,16550,23027,12431,24653,18071,21280,25297,30507,10139,14699,15085,19011,8677,21112,5320,17653,22518,12875,24279,25160,15809,18861,16189,29731,18876,25876,7585,26744,17459,14682,14675,18409,23925,17845,15548,20884,9645,19646])]
private def n4_1 : LNR := [(737900,[21332,17397,17430,19762,20139,15454,19972,16914,15115,17687,18814,21071,22212,17136,19459,22067,15263,16551,23541,20734,17588,19085,15709,24930,18554,14502,15610,15839,18309,20848,19312,17408,15180,21046,16657,17274,19798,15033,18626,18542]),(779487,[29459,16258,27678,28798,20420,11930,19721,22323,16160,21961,24183,14078,6194,25004,11583,25815,24078,18395,24150,20579,22363,4144,17256,15482,13581,19617,20722,21993,19642,18646,13413,16377,26028,15606,18686,25289,20540,13907,27247,20181]),(675666,[19957,18982,14930,19879,18589,19843,10361,14194,18179,18508,11365,23357,13234,12623,13024,15132,26927,6607,6430,20923,16791,10086,15878,17671,27750,15769,9693,26047,23377,3402,22622,16542,12171,28851,18701,15658,13260,18113,15326,24914]),(722397,[28083,13450,15393,18307,7635,21908,18289,17734,19996,17157,22129,9853,31516,11865,27916,9607,16599,16384,16344,22512,19848,17280,16965,19503,14705,19757,17629,21472,24751,17090,6959,15183,26421,10508,24897,17673,21820,19540,6133,21586]),(781841,[11090,21624,19031,20189,19706,12826,17903,18702,24425,15402,14921,27226,26430,25164,30166,27307,21682,18982,12471,6990,26291,20773,28409,24161,19522,26775,15236,16562,14966,12249,15500,12206,24422,17100,20523,14018,24994,17652,27898,10347]),(756726,[24344,23160,17128,25147,4743,21531,17928,27152,28359,20719,13687,18550,13247,18920,7719,16891,3573,18036,23768,17942,30103,24054,18860,16902,18347,22617,19807,20724,9233,25301,24842,15954,11811,18389,27181,15352,10073,18179,25370,21083]),(714403,[20699,22670,20176,11408,23160,15876,17503,10968,16885,21581,28696,20719,10362,4375,28931,14014,16755,29343,22978,8168,10138,26005,16448,15221,12278,27208,14568,16880,18696,12385,22289,21795,14068,16659,24619,22160,8262,13748,19831,15878]),(704007,[12067,16387,18200,16203,24132,9976,17644,23245,9320,14744,17871,20339,20587,11526,6713,19928,8576,31774,2965,20663,16867,15053,29926,15764,19943,15347,30174,13413,24496,25786,14417,20368,21322,22237,16367,13248,15430,17190,16149,17650]),(768142,[17667,16714,17035,23663,9285,23269,13516,19454,12783,21842,10662,18673,15144,25385,21823,12725,30690,30587,29644,19471,14772,26156,28586,15618,12848,10980,22412,13021,19182,15926,13162,20415,13041,32404,12796,22218,24731,27058,16962,15822]),(725103,[14621,29080,19024,19073,20280,21651,9909,11384,14024,20809,10888,7531,24951,26315,16963,21931,26098,15736,16727,14200,16117,20784,9448,17832,20502,19428,26582,20619,20502,29835,24419,13684,13119,976,11028,19884,18193,17167,18252,25537]),(795529,[7008,19735,25384,12944,15422,28278,20060,20132,24475,11537,21865,18122,11457,22509,26960,17370,19631,22559,18465,25285,23041,13596,8866,24710,29136,14570,16448,16946,17455,25552,19432,32191,23803,24141,25593,20892,17025,13980,17226,21728]),(706262,[9715,27284,7757,9579,18112,13481,18436,14945,16475,19297,14903,12703,22176,25891,17927,23965,20274,17749,23026,12447,22761,16561,8241,12746,19584,15890,29491,25061,22475,12317,26362,23110,10626,4780,10638,20609,26480,17117,11838,23433]),(756925,[20125,24997,21303,11867,29002,30087,16864,19790,15281,20680,31620,21106,14871,15902,24995,12895,11556,27509,27703,10292,6897,18623,21763,13486,12712,27393,8379,20705,22921,16419,19862,16382,14043,16677,18484,18552,17046,17755,18276,22105])]
private def n4_2 : LNR := [(740188,[16572,20537,20747,22593,18705,18722,17636,16546,19116,17987,22628,19485,19873,16328,18055,18103,20497,17934,16599,16779,17152,20567,15723,23227,16825,13862,21691,14755,19078,16142,20341,14022,17728,23154,15469,20659,21489,15828,16352,20682]),(699157,[10566,16877,16867,14071,24055,17957,12802,14773,11995,18014,32959,12589,17474,13534,27933,15558,10663,25250,29367,6774,12605,18918,25064,10260,21273,23884,6626,17080,20738,13882,18131,16861,9644,16737,23169,22991,19318,15434,17948,18516]),(698754,[14957,13600,16053,22365,12169,13736,15469,16309,20872,20068,9761,25066,21193,8681,11843,20494,21953,8653,16408,22658,7581,10801,22479,17834,29284,22640,9356,24942,26757,7307,21682,20533,14477,19066,14733,14675,17203,16768,23441,24887]),(746434,[26414,14575,18668,19904,9376,17060,17992,27511,21272,20321,22271,19398,25784,14839,30226,6551,11790,16454,21008,23308,24619,22194,13257,14719,12031,16058,17498,13816,32114,22147,15175,11865,29961,13171,24370,5742,15812,19420,14459,23284]),(756224,[12446,22844,19092,24098,19732,5366,18746,19673,23919,13395,13936,31210,7366,25098,27654,10751,22033,17253,9770,12081,22937,18484,23028,26669,12039,35297,19691,20062,17550,16239,12165,20579,21448,19244,23118,19813,21327,23465,14640,11966]),(709209,[25874,19685,16539,21411,6585,21477,18199,20571,20763,19802,17331,8916,13205,24908,14397,24930,5944,13947,18496,16529,24388,25249,17772,23364,21563,25818,18235,20364,11154,20635,21318,15445,6670,26995,13053,8626,9125,16704,15392,17830]),(757438,[13005,15861,30117,1125,10004,23231,24442,14387,19059,14071,18569,20764,13426,23343,20753,19056,20512,18505,14304,25483,23955,19870,7774,19271,25191,15541,9982,15809,16553,25730,19913,25486,20743,23041,25041,26336,20216,15937,17286,23746]),(685383,[9590,15973,11315,13864,16756,13219,22431,21567,15826,17077,20569,16269,20332,10538,13265,27232,12657,31415,160,16798,16614,14871,26747,18457,18377,8243,22667,14131,22443,28972,12272,26117,21330,14881,12241,15656,12142,18895,19224,14250]),(758393,[26062,22731,23821,22624,25267,25941,28586,17011,32861,7553,16041,14737,25093,12005,21094,10730,18011,11601,18224,13094,20806,18666,19430,5156,21806,14397,21490,20798,15101,21617,18550,26132,12948,21390,13667,16963,26928,22466,24136,2859]),(695212,[24864,19814,4251,8565,24617,12808,16872,23343,17484,21112,13982,18435,20239,11764,13550,18165,14845,29177,2566,20148,17187,14464,25531,18249,20273,16155,25223,13354,13181,23684,11809,23444,23070,16166,14355,21078,23078,5193,14881,18236]),(822730,[10445,22371,27871,3712,15353,23263,20114,20496,22055,19537,23972,24652,25659,23317,18421,22206,25954,24863,20264,28837,21898,16215,10719,21447,24507,19356,9266,19076,13167,28363,22417,25738,18397,25559,25269,24390,18445,13459,21333,20347]),(737106,[20837,16640,18654,19912,17712,23119,14255,18280,14557,23398,6182,25834,23046,16706,14743,22915,16610,8000,10889,19907,4776,13040,17928,17636,21768,18269,15480,21452,26068,3553,22339,23975,17138,22527,28384,20019,16092,21471,26761,26234])]
private def n4_3 : LNR := [(741842,[17057,16403,18518,19174,21106,19549,19036,18500,20971,19972,18534,17519,23437,21622,18298,17456,18150,19620,19583,18665,16754,12409,22136,21172,14428,15373,19672,21796,13445,17378,23668,15724,21171,18078,17117,20472,15752,17027,17505,17595]),(755811,[28523,11711,23412,18416,22198,20712,21376,21619,9054,20650,26986,19204,14434,22983,12139,19873,25225,13374,24951,13682,26177,2475,14310,13313,18260,23368,26262,15966,22223,22376,8091,19996,21315,21147,16878,18267,15839,15261,28036,15729]),(787256,[21617,20341,11414,22706,27629,20774,23518,13487,12120,15334,23765,16439,20869,20489,9553,26485,16133,16350,22630,29707,21408,27177,23186,20123,23856,20109,16010,5732,17223,10774,23402,22251,27069,12714,21722,22485,17531,30063,15775,17286]),(785036,[21309,11864,16416,21025,28098,20875,24051,10147,13305,21408,25659,24470,18279,23812,9726,24698,20203,14639,18592,25203,22048,29168,23515,13689,22020,18093,13586,9128,14231,17695,23400,21012,24055,12587,16107,21558,22289,28895,12129,26052]),(746159,[22976,16260,18193,20631,17812,16415,17523,19861,13441,24061,30093,15746,6526,20209,6359,21071,29282,16441,26135,12873,23825,7683,13935,21231,16673,14831,17127,21976,25532,25102,11094,15610,25551,20122,17543,19770,21490,17620,25027,12509]),(752385,[14451,22623,16896,21999,22309,13799,18644,21941,20740,20092,15575,26783,22380,28206,23784,16813,16562,21844,10527,5866,22132,18917,17086,28429,16713,22764,7972,16341,15714,14750,11752,19803,19426,16543,17809,10579,30769,26635,23093,13324]),(741412,[23855,18404,14039,20546,8057,23136,12506,29913,29900,14418,20216,14779,11069,15875,11000,24247,13453,16274,22234,19172,22215,23470,22084,23743,21249,25525,20062,18013,5461,23369,22316,14172,9336,16589,18286,13742,20952,15680,18069,23986]),(708830,[21318,22670,6149,14944,15899,10285,14870,17855,21642,22209,12752,23642,18081,18041,16262,19387,18470,9841,14530,22656,18527,9726,14139,13611,25137,18048,20101,24337,29109,0,25164,25059,12652,20976,19264,19885,17757,9513,21326,22996]),(788773,[23845,23621,29593,22362,26989,17883,24779,16540,35273,15995,18149,9917,23203,15431,19414,13905,21539,9057,14594,17835,17349,25874,23471,9848,20640,16673,25219,21213,23757,24645,19482,19685,10955,22269,17600,17646,23987,18794,19946,9796]),(710255,[11467,23710,17090,13394,21489,20570,13549,13552,13338,19326,2861,11378,22496,22294,16559,19191,25857,20090,22711,12665,18409,24533,7156,16046,19657,19672,27087,23821,21995,25711,18433,12485,16734,2805,17255,16225,15540,22753,16766,23585]),(691553,[21627,22813,22292,24085,19667,10185,30937,15982,27579,12785,16208,6586,18878,13373,19061,20076,15697,8823,15406,20644,8233,24200,12953,8243,13719,13589,16133,18926,15960,21911,19460,22229,14345,21912,14230,17960,23120,16134,21691,3901])]
private def n4_4 : LNR := [(740976,[16180,15434,18441,19868,21691,18432,18190,18614,14384,22968,18583,16056,20234,15110,20543,18418,15089,15851,18534,18703,16821,17931,19734,21340,19128,15930,21699,17223,14199,19850,23392,14667,20897,22760,21060,17689,21948,16377,19461,17547]),(788594,[26524,19984,22675,16631,21629,15957,24203,18819,14636,23535,26545,12650,10198,23255,7732,20828,25931,17858,26277,15404,26633,5974,17937,24940,15130,20341,20286,18021,25842,17428,10057,15478,24994,25755,14169,20793,22966,16759,27627,26193]),(753064,[23600,10314,10460,18069,25611,21326,19585,12707,18363,22124,26904,24733,13298,14847,13503,30930,21523,15819,16864,28097,20937,29415,19500,16274,19558,19061,11178,11870,17640,16497,23064,15121,22314,9542,13173,20315,18011,31544,14301,15072]),(756906,[19312,15994,15838,20975,30044,21154,13206,13278,16254,22244,25663,20807,17016,24249,16867,22358,17507,13651,15728,30864,22338,26802,23331,12648,17707,16702,13482,16317,10198,13857,16186,19233,25068,12587,11278,21622,12333,32445,17218,22545]),(749751,[23114,15205,9509,18801,7366,19002,23800,22386,23406,18672,29594,19774,30574,21003,24499,13143,23009,20701,19754,26135,11069,18585,16790,20023,14083,17107,19853,16756,21009,17886,10516,16297,25239,16524,23505,6683,20248,14887,9949,23295]),(773864,[14206,27139,16513,27874,23798,16732,15566,25785,21646,18170,10677,30859,18596,25719,30911,20081,20583,13570,15560,9896,27750,14786,23827,26327,13199,19337,9836,18897,16243,20568,15651,20642,23750,12199,21013,14635,21759,18067,18658,12839]),(711483,[14951,17038,26749,16553,21225,21975,19387,14935,11893,17606,29599,16775,12160,19107,18140,14406,15768,22371,22943,4987,12682,26787,26435,11428,17010,20928,11291,13408,29071,12634,23884,18253,10399,14530,30505,17312,11935,11428,13550,19445]),(757340,[15455,12593,13664,24271,16766,25775,17428,13883,20082,20268,4772,22029,15353,17302,14758,16079,21530,30963,30930,15919,17504,29026,12786,17896,12677,17448,24921,24154,15592,16836,10019,21118,18047,25509,19881,23430,23204,25639,18530,13303]),(790034,[27268,27897,27384,21409,29186,16813,23197,18848,33729,10479,16827,9999,23805,20037,18967,16900,14510,10496,18328,18530,10012,21473,23811,11403,20743,19007,23718,21616,23456,23977,17177,20260,16129,25937,15013,18250,21481,21825,18642,11495]),(721148,[12612,32422,22694,13971,14497,13684,11612,18167,13242,19066,12106,11850,21950,24779,18256,21795,22582,21939,23356,14975,17784,16778,7747,12774,18192,15159,32094,22194,18115,18581,29506,16255,20171,3389,12412,14049,20674,21727,13526,24466])]
private def n4_5 : LNR := [(734804,[18338,13738,19509,12250,20013,15791,16213,20199,19040,19260,18918,15304,19504,16665,19530,21341,18468,17150,19996,20330,15917,18322,20600,22932,13548,13435,17121,22490,16521,19460,22269,18949,17979,18436,20090,18569,19897,21019,19182,16511]),(726447,[23422,13333,16335,23799,19721,14772,14060,19775,10833,22180,26523,10457,10420,26036,14563,23740,23686,15146,25431,13416,25116,489,17558,16385,19546,19245,16489,16168,24857,23714,8656,15087,21759,21493,20061,17921,18799,16509,24620,14327]),(726896,[17691,15521,11978,19566,25116,24096,22507,9167,16531,17188,24119,20569,16334,13036,12092,18712,22256,13190,15526,33722,28532,22107,25246,13710,19678,18281,14709,7225,11042,15568,17805,15984,20352,9708,20625,21628,12976,30787,15881,16135]),(704772,[16101,22751,12791,22734,15792,21841,11998,24389,15692,16739,6708,23792,13311,13068,13367,16223,23991,6704,15041,24061,6719,12280,21193,19047,25861,20083,8766,25751,26646,9249,23269,21193,20911,17043,17994,18421,16910,11522,22907,21913]),(729830,[31076,15561,11178,9955,15477,16432,19841,22767,21319,25075,20332,17621,23992,16680,27991,7428,18590,18081,12737,26874,17127,21218,15356,16510,17659,19575,24670,15795,21663,15761,7482,15841,28788,14137,25059,14748,24847,6673,7697,20217]),(728817,[22719,22998,15042,21861,4348,17699,21829,23646,25624,27664,16545,14075,14542,18371,10822,17180,8175,17718,21368,8372,24098,27535,19367,24827,25971,16212,13235,21437,4710,19756,17810,16293,13567,18062,18962,20735,14625,20832,16794,23391]),(719850,[15917,20164,15136,18020,22854,12801,23432,23202,14031,18103,15992,23624,26530,9893,11605,23108,12080,33125,3241,17185,12629,14013,23779,17948,15357,17111,23283,16856,22601,28446,12042,22557,18761,22679,8448,19252,10542,18364,15231,19908]),(785787,[22274,17531,18739,30943,13202,27363,8567,19781,12544,16536,13504,22653,14986,20341,24574,14327,28673,32456,26828,22740,15908,27601,21056,17036,13641,10913,27054,21336,14142,13499,14825,24184,14475,25285,11770,23809,19799,22141,24190,14561]),(777861,[11981,11384,26480,8184,10144,28671,19809,12552,21568,14524,23830,27518,19086,23148,22125,17595,19920,17912,14229,23442,20641,16766,4912,21512,26605,23517,17858,15102,16267,29711,24220,27746,20327,27877,16698,24683,19760,15053,18741,15763])]
private def n4_6 : LNR := [(723242,[17881,12662,19447,14758,20624,17163,20493,19189,18403,16232,16698,14349,19730,14988,19353,16324,18070,18589,19847,16959,17714,13833,22041,20703,20304,17815,19672,21313,13387,15193,22005,15493,19043,18831,20312,18634,16677,22341,17116,19056]),(761897,[27065,22044,20521,17291,21841,15383,15882,17291,10528,24185,27913,11791,12505,16602,10681,23098,25636,13440,22946,11225,27244,7753,17784,18598,19407,21479,21111,18965,18914,18078,11316,20152,28269,25057,16844,16373,24724,14292,28536,19133]),(712886,[16786,22106,14450,10293,25329,21000,17869,11475,16686,20542,25744,18026,14195,15221,26049,17762,7321,26855,27832,9153,16732,19914,17446,11896,16678,24561,15409,17556,25954,8027,19694,24143,9704,13885,19735,24504,19242,7740,12451,22921]),(727765,[19553,23146,16082,22716,13604,18971,14579,18827,17676,25935,12610,25879,23419,15366,14608,26223,20667,7627,11641,23023,5444,11962,15638,15905,26740,18727,13176,22938,24555,4794,22266,19107,10212,23877,26010,19840,17388,18053,21623,17358]),(767383,[14632,19113,20154,20459,16968,9703,14922,21134,24408,12293,15862,32857,20659,29114,25940,20172,22155,19056,15067,11542,22534,19466,26132,26001,8419,25604,13510,22648,12893,16442,20826,21575,25071,11248,19825,12123,23664,15816,21319,16057]),(799549,[12938,22569,26034,4112,18340,29661,18164,18397,23767,16646,16512,14283,19252,27396,24701,21745,20412,23534,12492,29409,23105,16123,10781,22648,23273,16837,14428,14465,19165,21216,17134,25315,22443,21004,25473,29300,13152,20141,25390,17792]),(710065,[12497,21069,13779,17598,23262,12036,19277,24423,7726,10095,20447,22715,18776,10399,10303,21716,8632,30067,6483,24403,17476,16484,23536,19680,17070,12191,27748,15941,22728,25985,12175,15226,16948,20786,18207,19018,20764,12773,20357,19269]),(727004,[11000,18503,16298,21527,22209,12061,19902,25063,13727,23840,17824,17838,22125,9201,13950,20132,11897,31018,3997,21445,16744,11482,24651,21256,17775,12405,20768,12503,21398,30451,19277,27070,18531,16270,10329,16108,18161,14507,22513,21248])]
private def n4_7 : LNR := [(749493,[16405,11010,20660,18308,21715,18859,20576,19407,18607,19644,20056,16634,17960,18928,19937,17231,16993,19269,17258,17810,18101,16446,20288,21826,18330,15213,23787,19316,17912,16419,23318,13432,19309,20937,21859,18415,18800,18107,17414,22997]),(760187,[23727,17888,13828,21037,4372,21619,16761,28517,22155,24419,18284,13103,14941,20902,9241,24809,12802,14751,18359,18218,27164,26882,24525,23260,20386,26709,17885,19850,14277,24159,23330,16202,5055,22517,21435,22217,17532,16631,13256,17182]),(745176,[18681,24827,21858,14755,27639,24998,15856,16689,18517,19037,31560,19365,16098,13550,20842,12726,11179,29744,26746,9285,10247,21411,20956,14679,17469,25307,6777,20410,21599,13786,16634,19286,9553,14687,19951,23167,15157,13474,19397,27277]),(734425,[28903,18015,9500,18473,9020,19266,23086,21528,15472,17523,18633,14884,28275,15397,32586,13909,17468,12817,23353,21530,16105,17146,16681,20861,16772,20993,15368,15821,25632,22618,13183,14939,31704,16272,23477,9859,16102,15548,6739,18967]),(726762,[10879,33970,22409,13478,15160,17226,15400,15386,11932,15492,13066,15733,23350,20802,15721,21353,24184,16446,23939,15220,17826,17058,13573,16632,17658,16189,31719,21116,19886,21812,27132,13645,15919,4239,12217,17904,18566,23971,13808,24746]),(773255,[14268,16488,24786,10334,13188,26298,11927,14038,25265,13772,21616,20737,19213,25591,22338,17017,19765,22452,12073,26892,18719,17951,3769,23789,25931,21598,14118,14314,16564,28428,21178,21973,22660,23796,20317,29426,19686,15588,18813,16579]),(772769,[18598,13991,14599,26200,12679,25343,15782,18773,14897,19829,8682,25977,15175,22494,22583,14523,28298,33055,31488,22401,16511,23864,23906,15727,14474,11749,27678,16424,16556,15195,12737,21821,13847,25509,13905,18735,26924,19667,19909,12264])]
private def n4_8 : LNR := [(746557,[15616,16619,19621,20866,20062,16322,17881,19688,22230,22536,19473,14624,19910,17940,17850,18078,17267,20418,18701,18532,17144,17026,16772,17329,16217,15050,18037,19057,16262,16647,25966,14089,23267,20856,19977,22421,21380,18166,19164,17496]),(750519,[20176,10543,19776,21540,20597,21206,21351,15649,18176,25976,25112,19421,10363,22152,7335,24034,22401,11838,25325,12000,22039,6127,11352,17530,14902,22231,25187,25521,22486,24105,5002,18750,24948,17633,20806,19248,17320,17743,25932,16686]),(756617,[20833,16843,20009,20741,27846,19762,19155,14349,19573,19967,25233,22710,17953,16325,15615,26268,16884,11976,19564,34648,27131,24924,21119,22824,18894,20646,19496,8764,11156,5520,18672,20292,23171,7932,13406,20601,9674,27488,14235,14418]),(761701,[17770,23202,19659,25825,24837,13594,25594,20355,12363,13239,13168,27770,16838,28829,25719,16018,18990,18776,7070,10551,25201,20649,20088,27772,9430,20155,11268,22361,17484,17069,18778,14673,15407,12526,26557,16253,29041,20630,21885,14307]),(733846,[27946,25220,16492,22706,3158,19486,14145,22511,24546,24175,16439,21002,13058,17521,10721,18106,4313,17637,22929,15196,25532,22679,20124,20370,19986,25025,19024,16476,9360,25550,24290,13333,10989,18098,19474,14500,12689,17105,22548,19387]),(778895,[25884,22686,21139,22403,28899,11540,27248,15948,32110,8622,11501,9677,21215,16325,22917,17873,20490,9444,22791,16317,15950,25599,22673,11289,20023,15027,21738,21167,19755,30768,21462,26750,14392,23188,18341,15124,12854,15784,25875,16107])]
private def n4_9 : LNR := [(727111,[15669,17064,19034,19263,20587,17643,19855,17104,15761,19515,15803,15065,19574,20783,18628,16743,14504,19295,16832,20610,16281,15480,20137,17063,15248,24216,18194,20853,13454,19245,22304,13405,21720,22272,17742,19510,17543,18630,17087,17395]),(785441,[20984,14223,11161,15825,31902,24743,22200,17947,11002,18903,25494,25690,17455,17126,14002,25493,21179,12195,21188,26002,28724,31782,24010,16517,23098,15140,19562,14553,15563,13922,26376,15352,24947,14704,17360,17599,12530,26635,14592,17761]),(738342,[24177,17380,18619,20241,4827,20319,24674,23353,17757,22572,19722,15196,28296,14136,22881,7309,15043,18458,16867,27036,21587,23205,11439,16992,13311,19624,15544,13869,28832,15391,12729,11265,26998,12096,19954,11560,26347,18584,14500,25652]),(754860,[17859,18074,25297,17615,21741,12336,18223,24111,18695,14202,8647,32291,16717,24765,25007,15727,17351,15596,15095,6126,19746,20653,22978,30183,14216,21253,11920,19566,16604,17275,18021,25222,24992,11093,19572,13993,28749,22977,16875,13497]),(788286,[21483,17099,18209,27609,11670,14879,17931,12529,14566,19273,14105,21016,6619,13463,27616,12127,28101,34569,23191,20317,21596,25223,21191,21275,13625,18717,31725,23102,19543,9693,18488,23808,16080,27371,18573,24155,14158,23906,23419,16266])]
private def n4_10 : LNR := [(739744,[17187,11806,19340,17069,19650,13555,21620,21016,17004,17529,17142,15534,20058,19972,17961,17174,18826,21129,20301,22150,13598,18390,16608,19000,19195,20724,20849,23213,15852,18455,20088,17382,15945,18760,21627,17695,16745,22374,20155,17066]),(705497,[11087,15779,17478,15701,26237,24337,11712,19349,12088,22292,31614,16372,16343,13089,26703,14077,8909,22114,27411,9750,8720,18616,23158,12371,16523,25433,9018,13478,20491,16011,20011,23545,9760,13461,17060,23210,21038,13674,19627,17850]),(665685,[18573,21792,8365,18816,19183,20781,13431,14172,18804,15956,7504,24257,15408,15341,11023,17035,23618,6715,13063,24299,10002,6806,17038,19170,20738,17158,7594,17617,22709,6077,19553,17157,10994,27030,19578,14104,14734,19636,23057,26797]),(791774,[5306,19615,26143,9947,15282,21201,13546,15093,25793,14197,21046,18107,15576,18325,24962,23886,23067,21438,18615,27245,19575,18294,12322,18948,26150,17708,10403,16079,15805,27852,15419,20855,21861,29504,24972,29834,26707,19246,15366,26484])]
private def n4_11 : LNR := [(741298,[20918,13223,21578,18371,19564,14756,17054,17118,17364,18321,14773,18942,19892,19373,22776,18691,14676,20539,21586,19834,19359,17272,19950,19622,20973,16646,19782,18315,18333,17313,25405,13920,20745,21294,17182,17413,16089,15989,19449,16898]),(744075,[22136,13744,20074,18192,19206,7887,20607,20710,13079,23042,27634,15470,9351,17588,10766,19411,28082,11592,25910,12234,25898,6555,13183,16825,18791,23870,24098,16867,25297,20853,11440,19197,24852,22163,21422,22760,16258,15608,27162,14261]),(738307,[10608,19873,20439,26550,24522,11392,14336,20297,23015,16389,19630,31039,15711,30426,29737,22016,20263,12635,9186,9777,26545,19485,22001,23737,13342,20289,9903,23920,12341,13977,10556,16158,22565,12743,15352,15929,21258,18740,17510,14115])]
private def n4_12 : LNR := [(750321,[17294,14106,22680,19704,18589,19206,21424,17173,17654,22414,17867,18884,20876,14997,21372,19226,17182,20042,15512,15651,20034,16597,17721,17180,18486,19595,20647,22303,17351,16228,23547,14493,20886,23899,15905,17737,17935,20085,16527,21312]),(714080,[26539,16489,12315,17822,4542,25422,24353,17368,15859,14860,24913,11735,29704,16133,31647,8778,19535,10793,17371,24994,24082,15008,24039,19178,13932,16814,17897,13873,23575,18627,11166,13037,22311,9052,23357,16759,13041,16505,8832,21823])]
private def n4_13 : LNR := [(724180,[19035,18027,20466,15323,20238,16177,18310,22019,18589,15056,17889,17911,22032,17813,13490,13071,19026,20358,19661,17573,19072,19486,16981,24788,21744,15299,17056,19551,16892,15380,17815,13191,17006,20094,18394,19796,16554,17637,18924,16456])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 40 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 268435456 18568 13790824960 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 268435456 18568 13790824960 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 268435456 18568 13790824960 cN4 5 9 = true := by decide
private def leafMasks : List Nat := [1158879,1161951,1163055,1160955,1159150]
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
private def l2P1000 : List Nat := [135,165,175]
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
  if 1399 <= ssq && ssq <= 1406 then
    let scb := gridSumCube G
    if 11031 <= scb && scb <= 11054 then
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
          if detNat a b c d != 0 && oid < 5 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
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
private def lw_0 : List Nat := [311232,215232]
private def lw_1 : List Nat := [413633,311233,62626,23074]
private def lw_2 : List Nat := [413632,108832]
private def lw_3 : List Nat := [41282,21186]
private def lw_4 : List Nat := []
private def lw_5 : List Nat := [12833,2562,208033,83138]
private def lw_6 : List Nat := [112033,42658,108833,43042]
private def lw_7 : List Nat := [81315,32036,1155,128036]
private def lw_8 : List Nat := []
private def lw_9 : List Nat := [112032,410432]
private def lw_10 : List Nat := [61347,432836,21123,231236]
private def lw_11 : List Nat := []
private def lw_12 : List Nat := [81250,81378]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [117665,211264,207265,227332,137732]
private def lw_15 : List Nat := [12064]
private def lw_16 : List Nat := [9632,12832]
private def lw_17 : List Nat := [9633,3106,215233,82594]
private def lw_18 : List Nat := [1346,61122]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := [314433,410433,22690,63170]
private def lw_21 : List Nat := [41379,333636,41251]
private def lw_22 : List Nat := [330436]
private def lw_23 : List Nat := [61219,429636,21411,234436]
private def lw_24 : List Nat := []
private def lw_25 : List Nat := [313664,18465,306465,409664]
private def lw_26 : List Nat := [326532,38532]
private def lw_27 : List Nat := [314432,208032]
private def lw_28 : List Nat := [61410,1218]
private def lw_29 : List Nat := []
private def lw_30 : List Nat := [81187,1283,28836]
private def lw_31 : List Nat := [135236]
private def lw_32 : List Nat := [439332,425732,419265,108064,115264,405665]
private def lw_33 : List Nat := []
private def lw_34 : List Nat := [41154,21314]
private def lw_35 : List Nat := []
private def lw_36 : List Nat := [310464,412864,316065,4865]
private def lw_37 : List Nat := [336132,24932]
private def lw_38 : List Nat := [214464,104065,236932,124132,216865]
private def lw_39 : List Nat := [8864]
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
    exact l2_bound_core (gridOfPts bP1) bP1 33 200 32 8 7 4 165 bH1 bG1 rfl (by decide) ok2s_1
      (fun j hj => match j with
      | 0 => ok2_1_0
      | 1 => ok2_1_1
      | 2 => ok2_1_2
      | 3 => ok2_1_3
      | _ + 4 => by omega) g hg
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
    refine sos105_sound_slices3 cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 16384 20181 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP0) cB0 cA0 cW0 = true := by decide
    exact shiftWits_sound cP0 cB0 cA0 cW0 hsh_ok ψ (by rwa [hGeq] at hG)
  | 1 =>
    have hlt : ∀ p ∈ cP1, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 1) = gridOfPts cP1 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP1 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP1 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP1 cB1 cA1 cSh1 cWK1 cBK1 cU1 16384 20964 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP1) cB1 cA1 cW1 = true := by decide
    exact shiftWits_sound cP1 cB1 cA1 cW1 hsh_ok ψ (by rwa [hGeq] at hG)
  | 2 =>
    have hlt : ∀ p ∈ cP2, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 2) = gridOfPts cP2 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP2 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP2 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP2 cB2 cA2 cSh2 cWK2 cBK2 cU2 3072 4155 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cB3 cA3 cSh3 cWK3 cBK3 cU3 16384 21665 32 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 18568 40 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    (hclo : 11031 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11054)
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
      11031 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11054 →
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
  have hφ_clo : 11031 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11054 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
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
    (hclo : 11031 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11054)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1399 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1406) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11031 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11054) = true := by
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
    (hssq_lo : 1399 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1406)
    (hscb_lo : 11031 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11054)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hline5 hle3 hm0 hm1 hm2 hm3 hm4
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
  have hscb_lo : 11031 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hm4
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11054 := by rw [gridSumCube_ofSet]; exact hm3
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
end Support14H2B4S2T2U2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 :=
  Support14H2B4S2T2U2Proof.solution_aux
