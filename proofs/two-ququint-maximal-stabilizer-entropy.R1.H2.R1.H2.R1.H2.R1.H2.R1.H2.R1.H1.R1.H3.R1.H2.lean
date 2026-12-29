import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
namespace Support14H2B2S1T3U2Proof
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
private def all25 : List (Nat × Nat) :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),
   (3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
private def nz24 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),
   (3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
private def gridVw2 (G : Grid5) : Nat :=
  let eu := nz24.map fun u => (u, gridPop (gridShiftAnd G u.1 u.2))
  (all25.map fun x =>
    if gridGet G x.1 x.2 then
      ((eu.map fun e => if gridGet G ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum) ^ 2
    else 0).sum
private def pt16 (i : Nat) : Nat := (i / 4 + 1) * 5 + (i % 4 + 1)
private def baseH2 : Grid5 :=
  ((true,true,true,true,true), (true,false,false,false,false),
   (true,false,false,false,false), (true,false,false,false,false), (true,false,false,false,false))
private abbrev LNR := List (Nat × List Nat)
private abbrev L2M := List (List (List (List (Nat × Int))))
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def h2cSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : L2M) (lo len : Nat) : Bool :=
  (((pairsList pts.length).drop lo).take len).all fun p => h2c pts p_num q_den S T LH LG p.1 p.2
private def bP0 : List Nat := [1,2,4,5,7,10,11]
private def bH0 : L2M := [[[[(5,57),(19,156),(57,55),(80,-132),(90,-71),(97,-86),(103,-34)],[(51,473)],[(20,119),(59,879)],[(64,574)],[(38,813),(96,269)],[(54,622)],[]],[[(4,501),(18,294),(56,-516),(79,-402),(89,-431),(98,22),(102,46)],[(5,501),(19,294),(57,-516),(80,-402),(90,-431),(97,22),(103,46)],[(8,1243)],[(29,595),(34,-409),(71,-623)],[(28,595),(35,-409),(70,-623)],[(53,903)],[(54,903)]],[[(8,350),(31,294),(48,-391),(78,-310),(81,-380),(82,302),(94,106),(99,-4)],[(20,-67),(59,859),(100,96)],[(5,621),(19,-114),(57,-297),(80,-10),(90,469)],[(38,664),(96,279)],[(29,454),(34,-575),(71,517)],[(91,467)],[]],[[(2,405),(7,171),(27,216),(40,395),(72,396),(77,136),(83,-433)],[(11,1218)],[(3,669),(6,501),(26,493),(41,-285),(73,763)],[(5,410),(19,155),(57,881)],[(8,639),(31,1030)],[(28,164),(35,1021)],[(38,1009)]],[[(3,319),(6,435),(26,-219),(41,-245),(73,534),(76,-16),(84,80)],[(37,520)],[(11,98),(13,61),(15,165),(22,466),(45,967)],[(20,-269),(59,714),(100,41)],[(5,483),(19,-94),(57,-227),(80,170),(90,-313),(97,-15),(103,16)],[(29,1053)],[(64,826)]],[[(1,409),(24,125),(62,856)],[(49,529)],[(33,1021)],[(37,41)],[(11,288),(13,1179)],[(5,555),(19,199),(57,341),(80,-173),(90,352),(97,176)],[(51,940)]],[[(0,116),(25,360),(63,144),(68,268),(86,505)],[(1,645),(24,1064)],[(9,67),(14,1145)],[(3,178),(6,1252)],[(2,505),(7,506),(40,991)],[(4,443),(18,1111)],[(5,177),(19,311),(57,-18),(80,689)]]],[[[(52,473)],[(4,57),(18,156),(56,55),(79,-132),(89,-71),(98,-86),(102,-34)],[(21,119),(58,879)],[(39,813),(95,269)],[(65,574)],[],[(53,622)]],[[(21,-67),(58,859),(101,96)],[(8,350),(31,-242),(48,425),(78,-11),(81,21),(82,585)],[(4,621),(18,-114),(56,-297),(79,-10),(89,469)],[(28,454),(35,-575),(70,517)],[(39,664),(95,279)],[],[(91,467)]],[[(36,520)],[(2,319),(7,435),(27,-219),(40,-245),(72,534),(77,-16),(83,80)],[(10,98),(12,61),(16,165),(23,466),(44,967)],[(4,483),(18,-94),(56,-227),(79,170),(89,-313),(98,-15),(102,16)],[(21,-269),(58,714),(101,41)],[(65,826)],[(28,1053)]],[[(10,1218)],[(3,405),(6,171),(26,216),(41,395),(73,396),(76,136),(84,-433)],[(2,669),(7,501),(27,493),(40,-285),(72,763)],[(8,639),(31,409),(48,945)],[(4,410),(18,155),(56,881)],[(39,1009)],[(29,164),(34,1021)]],[[(0,645),(25,1064)],[(1,116),(24,360),(62,144),(69,268),(85,505)],[(9,67),(14,708),(17,-597),(30,609),(55,-286)],[(3,505),(6,506),(41,991)],[(2,178),(7,1252)],[(4,177),(18,311),(56,-18),(79,689)],[(5,443),(19,1111)]],[[(50,529)],[(0,409),(25,125),(63,856)],[(32,1021)],[(10,288),(12,1179)],[(36,41)],[(52,940)],[(4,555),(18,199),(56,341),(79,-173),(89,352),(98,176)]]],[[[(4,740),(18,-66),(56,-413),(79,-106),(89,342),(98,52),(102,-17)],[(5,740),(19,-66),(57,-413),(80,-106),(90,342),(97,52),(103,-17)],[(8,109),(31,-12),(48,-8),(78,65),(81,71),(82,-177),(94,-19),(99,96)],[(29,-16),(34,-370),(71,641)],[(28,-16),(35,-370),(70,641)],[(53,76)],[(54,76)]],[[(10,-13),(12,-269),(16,-103),(23,1094)],[(3,621),(6,280),(26,1059)],[(2,369),(7,-195),(27,351),(40,-32),(72,87),(77,708)],[(8,128),(31,626),(48,79),(78,-211),(81,649),(82,30),(94,9),(99,-18)],[(4,1299)],[(39,-124),(95,-277)],[(29,7),(34,-267),(71,781)]],[[(2,621),(7,280),(27,1059)],[(11,-13),(13,-269),(15,-103),(22,1094)],[(3,369),(6,-195),(26,351),(41,-32),(73,87),(76,708)],[(5,1299)],[(8,128),(31,321),(48,543),(78,282),(81,-555),(82,-266),(94,-89),(99,-27)],[(28,7),(35,-267),(70,781)],[(38,-124),(96,-277)]],[[(9,-263),(14,-444),(17,109),(30,1037)],[(33,466),(93,448)],[(1,675),(24,255),(62,-38),(69,808)],[(11,-223),(13,400),(15,-102),(22,544),(45,-829)],[(3,1305)],[(8,444),(31,355),(48,445),(78,-441),(81,170),(82,-381),(94,331)],[(20,1104)]],[[(32,466),(92,448)],[(9,-263),(14,221),(17,1112)],[(0,675),(25,255),(63,-38),(68,808)],[(2,1305)],[(10,-223),(12,400),(16,-102),(23,544),(44,-829)],[(21,1104)],[(8,444),(31,549),(48,149),(78,692)]]],[[[(32,99),(92,-82)],[(9,634),(14,-145),(17,375),(30,-221),(55,-507)],[(0,799),(25,-106),(63,186),(68,-25),(86,-32),(88,23)],[(2,116),(7,30),(27,-43),(40,-62),(77,-139),(83,-108)],[(10,-228),(12,-196),(16,174),(23,544),(44,532)],[(21,-354),(101,37)],[(8,218),(31,746),(48,103),(78,-70),(81,657)]],[[(0,1490)],[(1,1490)],[(9,1242)],[(3,-145),(6,324),(26,554),(41,131),(73,-165),(76,-298),(84,257)],[(2,-145),(7,324),(27,554),(40,131),(72,-165),(77,-298),(83,257)],[(4,953),(18,233),(56,346),(79,436),(89,-403),(98,-146),(102,-14)],[(5,953),(19,233),(57,346),(80,436),(90,-403),(97,-146),(103,-14)]],[[(43,-28),(47,955)],[(60,761)],[(42,491),(46,-422)],[(1,843),(24,-90),(62,-390),(69,-375),(85,-281),(87,-56)],[(9,216),(14,-261),(17,418),(30,246),(55,-875)],[(2,468),(7,443),(27,80),(40,-24),(72,-94),(77,228),(83,-535)],[(11,-150),(13,152),(15,1140)]],[[(74,496)],[(43,655),(47,188)],[(61,715)],[(0,604),(25,-171),(63,220),(68,-174),(86,16),(88,20)],[(32,612),(92,174)],[(36,1018)],[(2,348),(7,61),(27,-128),(40,393),(72,-56),(77,91),(83,548)]]],[[[(9,634),(14,-276),(17,-57),(30,259),(55,567)],[(33,99),(93,-82)],[(1,799),(24,-106),(62,186),(69,-25),(85,-32),(87,23)],[(11,-228),(13,-196),(15,174),(22,544),(45,532)],[(3,116),(6,30),(26,-43),(41,-62),(76,-139),(84,-108)],[(8,218),(31,391),(48,643),(78,206),(81,-508),(82,-367),(94,-34),(99,-10)],[(20,-354),(100,37)]],[[(42,655),(46,188)],[(75,496)],[(60,715)],[(33,612),(93,174)],[(1,604),(24,-171),(62,220),(69,-174),(85,16),(87,20)],[(3,348),(6,61),(26,-128),(41,393),(73,-56),(76,91),(84,548)],[(37,1018)]],[[(61,761)],[(42,-28),(46,955)],[(43,491),(47,-422)],[(9,216),(14,-30),(17,381),(30,339),(55,898)],[(0,843),(25,-90),(63,-390),(68,-375),(86,-281),(88,-56)],[(10,-150),(12,152),(16,1140)],[(3,468),(6,443),(26,80),(41,-24),(73,-94),(76,228),(84,-535)]]],[[[(66,816)],[],[],[(75,719)],[(60,873)],[(1,115),(24,72),(62,3),(69,148),(85,-145),(87,38)],[(49,945)]],[[(67,582)],[(66,582)],[],[(42,976)],[(43,976)],[(0,327),(25,276),(63,60),(68,-221),(86,59),(88,479)],[(1,327),(24,276),(62,60),(69,-221),(85,59),(87,479)]]],[[[],[(67,816)],[],[(61,873)],[(74,719)],[(50,945)],[(0,115),(25,72),(63,3),(68,148),(86,-145),(88,38)]]]]
private def bG0 : L2M := [[[[(52,645)],[(56,635)],[(58,621)],[(15,3159)],[(31,810)],[(71,587)],[(2,5250),(9,6101)]],[[(57,635)],[(39,757)],[(11,6100)],[(12,6100)],[(2,8152)],[(3,8152)]],[[(56,127),(61,608)],[(12,2042),(34,782)],[(15,2776),(20,1171)],[(41,-141),(51,650)],[(0,4020),(1,8468)]],[[(0,2295),(1,-4125),(23,-293),(35,781)],[(2,1893),(9,2901),(27,1020)],[(25,121),(43,-82),(79,533)],[(5,6055),(13,4994)]],[[(41,748)],[(66,597)],[(4,7968)]],[[(80,532)],[(8,6673),(28,884)]],[[(7,7248)]]],[[[(53,645)],[(55,636)],[(32,810)],[(16,3159)],[(3,5250),(10,6101)],[(72,587)]],[[(57,127),(68,596)],[(16,2779),(19,1179)],[(11,2042),(40,-297),(48,658)],[(0,9376)],[(38,-98),(77,570)]],[[(38,768)],[(3,1893),(10,2901),(26,1038)],[(5,7968)],[(67,597)]],[[(0,-2741),(1,3845),(23,-281),(35,-430),(54,641)],[(4,6055),(14,4994)],[(24,63),(50,-119),(78,536)]],[[(8,7248)],[(7,6673),(29,884)]],[[(81,532)]]],[[[(39,46),(60,611)],[(11,-805),(40,754)],[(12,-805),(34,-295),(45,703)],[(2,-1114),(9,1932),(27,193),(30,108),(49,656)],[(3,-1121),(10,1928),(26,214),(33,110),(65,600)]],[[(3,-122),(10,480),(26,-464),(33,808)],[(0,2246),(1,1420),(23,1061)],[(4,-1549),(14,4042),(17,1251)],[(24,-191),(50,651)]],[[(2,-123),(9,481),(27,-466),(30,817)],[(25,-149),(43,723)],[(5,-1554),(13,4051),(18,1217)]],[[(36,28),(59,619)],[(6,7664)]],[[(42,16),(64,603)]]],[[[(24,1046)],[(5,2910),(13,303),(18,-174),(21,1156)],[(6,1281),(46,662)],[(42,742)]],[[(4,2913),(14,311),(17,-211),(22,1142)],[(8,2783),(28,243),(44,706)],[(7,2783),(29,243),(37,775)]],[[(75,572)],[(82,488)]],[[(62,604)]]],[[[(25,1046)],[(36,780)],[(6,1283),(46,12),(47,659)]],[[(63,604)],[(83,488)]],[[(76,572)]]],[[[(73,585)],[(69,594)]],[[(70,594)]]],[[[(74,585)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 33 200 32 8 bH0 bG0 0 7 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 33 200 32 8 bH0 bG0 7 7 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 33 200 32 8 bH0 bG0 14 7 = true := by decide
private theorem ok2_0_3 : h2cSlice bP0 33 200 32 8 bH0 bG0 21 7 = true := by decide
private def bP1 : List Nat := [1,4,5,6,7,10,11]
private def bH1 : L2M := [[[[(4,73),(13,59),(54,-50),(62,73),(84,24),(86,-15)],[(32,139),(42,83),(60,16),(70,354)],[(50,341)],[(48,371),(69,-55)],[(29,319),(64,-293)],[],[]],[[(0,299),(47,-223),(73,-112),(87,105)],[(4,310),(13,-76),(54,-68),(62,-16),(84,175)],[(29,518)],[(67,294)],[(53,385)],[],[]],[[(5,-60),(10,226),(17,234),(25,-26),(39,63),(68,369)],[(3,694)],[(4,121),(13,171),(54,416)],[(16,-277),(26,24),(31,510)],[(0,777)],[(48,444)],[(29,225),(64,-357)]],[[(9,17),(11,188),(21,135),(44,-133),(51,-242),(71,149),(79,114)],[(1,730)],[(8,-292),(20,418),(33,242),(40,113)],[(4,136),(13,311),(54,-209),(62,-117),(84,-35),(86,46)],[(16,200),(26,259),(31,269),(52,-317),(78,-6)],[(50,340)],[(48,388),(69,54)]],[[(3,157),(15,29),(28,-15),(35,257),(63,-109),(72,200)],[(14,-21),(23,-240),(38,-66),(65,-157)],[(32,32),(42,362),(60,-6),(70,259)],[(8,261),(20,152),(33,499)],[(4,267),(13,-119),(54,-61),(62,36),(84,-95),(86,16)],[(53,13)],[(50,442)]],[[(2,256),(18,75),(55,415)],[(12,115),(27,74),(37,-147),(85,163)],[(9,498),(11,96),(21,-83),(44,-6),(51,-249),(71,189),(79,253)],[(5,288),(10,72),(17,597)],[(14,606)],[(4,177),(13,256),(54,-254),(62,198),(84,105),(86,-137)],[(16,-133),(26,526)]],[[(6,131),(22,159),(34,157),(57,147),(83,203)],[(19,-58),(43,-29),(49,442)],[(3,270),(15,202),(28,104),(35,496)],[(9,71),(11,636)],[(5,262),(10,155),(17,93),(25,98),(39,479)],[(8,-94),(20,-231),(33,466),(40,75)],[(4,122),(13,261),(54,-118),(62,182),(84,-60),(86,156)]]],[[[(8,18),(20,-141),(33,50),(40,472)],[(0,58),(47,49),(73,86),(87,-64),(90,21)],[(53,416)],[(50,-75)],[(48,-65),(69,275)],[],[]],[[(1,-33),(36,-206),(46,217),(77,296)],[(5,204),(10,138),(17,2),(25,21),(39,-274),(68,6),(81,152)],[(0,226),(47,60),(73,-40),(87,-45),(90,4)],[(32,232),(42,-179),(60,184),(70,77)],[(8,179),(20,-92),(33,-151),(40,355)],[(67,375)],[(53,354)]],[[(14,-96),(23,-49),(38,374),(65,-205)],[(9,124),(11,271),(21,126),(44,58),(51,426)],[(16,599)],[(0,425),(47,-61),(73,148)],[(32,153),(42,-214),(60,398)],[(29,186),(64,371)],[(67,340)]],[[(5,176),(10,654)],[(3,144),(15,-41),(28,139),(35,118),(63,391)],[(4,685)],[(16,141),(26,-193),(31,33),(52,220),(78,256)],[(0,329),(47,-68),(73,265),(87,9),(90,-17)],[(48,-95),(69,357)],[(29,137),(64,389)]],[[(19,-157),(43,-112),(49,-109),(56,414)],[(2,183),(18,222),(55,166),(76,172),(82,217)],[(14,188),(23,80),(38,481)],[(1,62),(36,-98),(46,403),(77,-174)],[(3,266),(15,236),(28,521)],[(0,278),(47,450)],[(32,508)]],[[(7,245),(30,-281),(59,79),(66,379)],[(6,245),(22,136),(34,-43),(57,406)],[(5,678)],[(14,-67),(23,-123),(38,171),(65,385)],[(1,-5),(36,-23),(46,453)],[(16,103),(26,176),(31,-151),(52,425)],[(0,362),(47,60),(73,288),(87,-69),(90,31)]]],[[[(7,208),(30,249),(59,259),(66,-146)],[(6,24),(22,548)],[(5,74),(10,-74),(17,51),(25,-30),(39,17),(68,-46),(81,13)],[(14,-156),(23,366),(38,-103),(65,80)],[(1,248),(36,-63),(46,-59),(77,235)],[(16,-142),(26,-144),(31,322),(52,160),(78,-198)],[(0,462),(47,147),(73,64),(87,-52),(90,11)]],[[(2,321),(18,298),(55,258),(76,309)],[(12,-186),(27,523)],[(9,208),(11,-33),(21,126),(44,154),(51,-132),(71,-144),(79,133)],[(5,102),(10,-52),(17,92),(25,333),(39,59),(68,10),(81,235)],[(14,-177),(23,378),(38,-80),(65,-51)],[(4,274),(13,607)],[(16,-9),(26,-104),(31,285),(52,121),(78,-249)]],[[(6,318),(22,468),(34,10),(57,106),(83,-43),(88,71)],[(19,105),(43,468)],[(3,381),(15,2),(28,86),(35,-195),(63,-50),(72,-264)],[(9,242),(11,247),(21,551)],[(5,-2),(10,301),(17,-68),(25,47),(39,218),(68,-214),(81,-53)],[(8,667)],[(4,382),(13,169),(54,82),(62,392)]],[[(58,328)],[(45,189),(61,392)],[(2,296),(18,-119),(55,-26),(76,170),(82,-66),(89,-4)],[(7,-16),(30,517)],[(19,-220),(43,32),(49,62),(56,-43),(80,250)],[(5,127),(10,145),(17,226),(25,73),(39,-120),(68,-110),(81,-160)],[(14,10),(23,542)]],[[(24,200),(74,315)],[(41,471)],[(6,-17),(22,449),(34,39),(57,-75),(83,-24)],[(2,697)],[(7,-58),(30,172),(59,399)],[(9,255),(11,240),(21,230),(44,464)],[(5,64),(10,307),(17,-228),(25,167),(39,84),(68,189),(81,-155)]]],[[[(6,9),(22,148),(34,387),(57,83),(83,-44),(88,59)],[(19,-136),(43,60),(49,33),(56,65),(80,-107)],[(3,200),(15,337),(28,-22),(35,-219),(63,-69),(72,-33)],[(9,-32),(11,80),(21,37),(44,-3),(51,79),(71,6),(79,-15)],[(5,73),(10,39),(17,39),(25,375),(39,131),(68,-24),(81,211)],[(8,-177),(20,337),(33,-119),(40,39)],[(4,166),(13,321),(54,-279),(62,-87),(84,-77),(86,82)]],[[(12,286),(27,395),(37,59),(85,-64)],[(7,673)],[(1,133),(36,394),(46,-47),(77,-28)],[(3,123),(15,342),(28,-50),(35,-198),(63,-41),(72,6)],[(9,194),(11,-34),(21,192),(44,-179),(51,-194),(71,22),(79,-72)],[(32,-120),(42,347),(60,150),(70,24)],[(8,114),(20,565)]],[[(24,253),(74,-243)],[],[(6,331),(22,231),(34,496)],[(2,-90),(18,353),(55,84),(76,168),(82,16),(89,-9)],[(7,246),(30,257),(59,-313),(66,170)],[(9,171),(11,45),(21,69),(44,169),(51,183),(71,352)],[(5,114),(10,332),(17,165),(25,533)]],[[(45,386),(61,-210)],[(75,-235)],[(12,-210),(27,119),(37,372),(85,87)],[(6,49),(22,-14),(34,378),(57,111),(83,-55),(88,68)],[(2,265),(18,585)],[(3,167),(15,601)],[(9,264),(11,106),(21,-254),(44,183),(51,-91),(71,-263),(79,-31)]]],[[[(19,361),(43,245),(49,-153),(56,151),(80,-117)],[(2,316),(18,149),(55,315),(76,-44),(82,14),(89,33)],[(14,-202),(23,-65),(38,14),(65,-143)],[(1,90),(36,419),(46,-44),(77,-6)],[(15,25),(28,34),(35,-21),(63,-64),(72,-36)],[(0,349),(47,5),(73,343)],[(32,-12),(42,470)]],[[(45,146),(61,343)],[(75,315)],[(12,608)],[(6,678)],[(2,259),(18,97),(55,200),(76,-68),(82,-39),(89,43)],[(3,87),(15,208),(28,172),(35,-24),(63,-4),(72,345)],[(9,657)]],[[(41,363)],[(58,-29)],[(19,578)],[(12,230),(27,67),(37,484)],[(6,264),(22,-59),(34,-61),(57,-35),(83,-154),(88,98)],[(1,39),(36,488)],[(3,14),(15,213),(28,41),(35,257),(63,74),(72,-156)]]],[[[],[],[(24,317),(74,-307)],[(58,362)],[(75,291)],[(2,81),(18,22),(55,84),(76,-20),(82,56),(89,11)],[(30,282),(59,-318),(66,180)]],[[],[],[(45,459)],[(24,542)],[(58,406)],[(6,270),(22,12),(34,134),(57,-136),(83,87),(88,-88)],[(2,285),(18,103),(55,-167),(76,-169),(82,-29),(89,-11)]]],[[[],[],[(41,266)],[(45,319),(61,-204)],[(24,312),(74,311)],[(12,-153),(27,-38),(37,419),(85,79)],[(6,67),(22,72),(34,-68),(57,55),(83,15),(88,-2)]]]]
private def bG1 : L2M := [[[[(55,1426)],[(58,1396)],[(27,-375),(37,1644)],[(48,1519)],[(31,1761)],[(13,-395),(16,-215),(41,1583)],[(6,12647)]],[[(39,1614)],[(52,1474)],[(66,1344)],[(27,1793)],[(0,19852)],[(4,14335)]],[[(4,1231),(19,-516),(57,1397)],[(13,1168),(16,2295)],[(6,5050),(15,2296)],[(3,15028)],[(7,6629),(21,-883),(29,475),(46,71),(76,1208)]],[[(6,1905),(15,-465),(25,-379),(60,-171),(69,1325)],[(12,199),(20,-540),(65,1344)],[(7,3976),(21,-197),(29,1768)],[(11,5887)]],[[(0,4841),(22,1887)],[(11,798),(17,-1061),(24,-57),(61,1356)],[(1,17421)]],[[(10,4259),(18,23),(32,1738)],[(9,8511)]],[[(5,13045)]]],[[[(67,1331)],[(48,560),(70,1324)],[(31,-73),(73,1279)],[(52,-467),(68,1327)],[(6,-10069),(15,133),(25,1798)],[(12,3619)]],[[(12,157),(20,1899)],[(0,4272),(22,577),(33,1737)],[(4,5841),(19,1976)],[(1,8106),(23,-125),(30,1764)],[(42,294),(43,462),(63,-595),(79,1001)]],[[(4,2637),(19,-244),(57,287),(62,1355)],[(13,3581)],[(42,1573)],[(3,13787),(8,-3339),(14,2827)]],[[(6,-1529),(15,-992),(25,369),(60,1358)],[(3,-390),(8,8579)],[(7,8741)]],[[(35,-326),(44,-683),(81,693)],[(2,15757)]],[[(10,6344)]]],[[[(42,76),(43,1566)],[(3,5220),(8,-855),(14,903),(34,1734)],[(7,-2015),(21,1891)],[(2,289),(26,64),(40,1585)],[(10,231),(18,-171),(32,-311),(74,1272)]],[[(7,1),(21,-708),(29,-615),(46,1540)],[(11,1388),(17,2007)],[(10,1933),(18,1984)],[(9,1),(36,102),(53,2),(82,580)]],[[(1,8064),(23,1824)],[(9,1740),(36,1668)],[(5,5670),(28,1793)]],[[(78,1049)],[(38,-617),(80,700)]],[[(71,341),(75,1258)]]],[[[(11,579),(17,-760),(24,1819)],[(1,2609),(23,-865),(30,121),(50,1494)],[(9,1032),(36,-58),(53,1468)],[(5,2371),(28,-187),(45,-293),(47,1520)]],[[(42,-121),(43,532),(63,1351)],[(5,378),(28,-139),(45,1548)],[(35,-101),(44,1560)]],[[(38,1624)],[(71,265),(75,-1015),(83,359)]],[[(49,21),(77,1190)]]],[[[(3,-2177),(8,1984),(14,-974),(34,-505),(51,1490)],[(35,1695)],[(2,5111),(26,1793)]],[[(71,1319)],[(49,1499)]],[[(54,1450)]]],[[[(72,1307)],[(64,1345)]],[[(56,1414)]]],[[[(59,1386)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 31 200 16 32 bH1 bG1 0 7 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 31 200 16 32 bH1 bG1 7 7 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 31 200 16 32 bH1 bG1 14 7 = true := by decide
private theorem ok2_1_3 : h2cSlice bP1 31 200 16 32 bH1 bG1 21 7 = true := by decide
private def bP2 : List Nat := [0,3,4,5,6,10]
private def bH2 : L2M := [[[[(3,61),(42,44),(45,61),(56,-22),(61,-34)],[(48,3)],[(27,397)],[(49,-268),(78,36)],[(13,428)],[]],[[(1,300),(44,324)],[(3,280),(42,-17),(45,322)],[(2,263),(6,468)],[(9,123),(32,384)],[(10,114),(43,331)],[(53,274)]],[[(2,235),(6,18),(11,-115),(52,30),(57,124),(64,163)],[(27,397)],[(3,253),(42,-168),(45,-80),(56,-198),(61,41),(71,57)],[(13,295),(20,-94),(21,189)],[(9,444)],[]],[[(4,189),(23,125),(31,-168),(47,-73),(51,181),(55,-203),(77,23)],[(15,427)],[(0,581)],[(3,189),(42,308),(45,-29),(56,3),(61,-35)],[(2,567)],[(49,-268),(78,36)]],[[(0,236),(22,-51),(46,57),(60,34),(62,163),(67,-53),(72,-3),(79,36)],[],[(15,41),(19,413)],[(27,309),(30,184),(81,28)],[(3,187),(42,-75),(56,253)],[]],[[(17,178),(54,138),(63,179)],[(16,22),(29,33),(40,340)],[(5,133),(7,10),(25,179),(39,349)],[(4,240),(23,401)],[(8,-8),(12,108),(14,-55),(33,377)],[(3,219),(42,88),(45,89),(56,5),(61,213)]]],[[[],[(1,46),(44,67),(58,39),(65,-31),(68,-16),(76,39)],[(35,368)],[(26,399)],[],[]],[[(35,368)],[(2,51),(6,129),(11,165),(52,123),(57,245)],[(1,255),(44,-125),(58,235),(65,6),(68,3),(76,-8)],[(10,435)],[(26,287)],[]],[[(18,121),(37,-234),(84,19)],[(4,126),(23,53),(31,137),(47,42),(51,286)],[(8,284),(12,-210),(14,42),(33,100),(66,124)],[(1,207),(44,-46),(58,-192),(65,-84),(68,78)],[(35,319),(87,17)],[(9,-51),(32,63),(34,376)]],[[(8,-6),(12,9),(14,427)],[(0,126),(22,149),(46,152),(60,-96),(62,190)],[(4,324),(23,112),(31,384)],[(2,225),(6,158),(11,431)],[(1,180),(44,45),(58,-150),(65,141)],[(13,20),(20,410)]],[[],[(17,206),(54,138),(63,96),(88,6)],[(28,176),(41,337)],[(18,417)],[],[(1,218),(44,16),(58,-70),(65,138),(68,-11),(76,-10)]]],[[[(1,324),(44,-48),(58,243)],[(3,321),(42,-163),(45,-4),(56,-202),(61,34),(71,57)],[(2,-5),(6,63),(11,-10),(52,-30),(57,-72),(64,-32)],[(9,245),(32,-174),(34,88),(75,41)],[(10,246),(43,-163),(83,21)],[(53,-124)]],[[(8,451)],[(0,374),(22,402)],[(4,144),(23,35),(31,51),(47,315)],[(2,229),(6,-62),(11,106),(52,-100),(57,-4),(64,-105),(69,66)],[(1,577)],[(13,-45),(20,27),(21,403)]],[[(4,545)],[(15,-30),(19,301),(59,231)],[(0,89),(22,104),(46,169),(60,220)],[(3,555)],[(2,157),(6,-54),(11,163),(52,104),(57,-74),(64,102),(69,-18),(73,45)],[(49,295)]],[[(28,395)],[(5,53),(7,-88),(25,400)],[(17,251),(54,269)],[(8,17),(12,430)],[(18,95),(37,356)],[(2,231),(6,37),(11,48),(52,281)]]],[[[(17,383),(54,137),(63,51)],[(16,425)],[(5,-141),(7,319),(25,76),(39,64),(70,58)],[(4,-10),(23,21),(31,35),(51,-55),(55,-13),(77,-5)],[(8,327),(12,-158),(14,-102),(33,109),(66,45),(74,41)],[(3,244),(42,333)]],[[(5,-9),(7,454)],[(24,400)],[(16,255),(29,277),(40,-73)],[(0,229),(22,58),(46,-147),(60,-86),(62,-81),(67,86)],[(4,215),(23,-17),(31,109),(47,-206),(51,-105),(55,107),(77,36)],[(27,-73),(30,386)]],[[(50,291)],[(38,353)],[(36,273),(85,18)],[(17,328),(54,105),(63,19)],[(28,275),(41,92),(86,18)],[(4,103),(23,169),(31,-11),(47,70),(51,100),(55,268)]]],[[[(16,-46),(29,388)],[],[(24,279),(82,21)],[(15,-145),(19,318),(59,75),(80,28)],[(0,48),(22,35),(46,-20),(60,-10),(62,4),(67,-56),(72,51)],[(48,302)]],[[(36,364)],[],[(38,255),(89,6)],[(5,479)],[(17,423)],[(0,234),(22,28),(46,317)]]],[[[],[],[],[(50,291)],[],[(17,101),(54,24),(63,-16),(88,4)]]]]
private def bG2 : L2M := [[[[(44,269)],[(22,998)],[(47,254)],[(32,-104),(49,243)],[(51,231)],[(2,22),(4,3290)]],[[(21,1365)],[(35,436)],[(1,494),(17,2642)],[(11,3040)],[(10,3146)]],[[(22,176),(52,223)],[(11,1188),(16,2214),(28,674)],[(32,487)],[(8,1384),(18,2419)]],[[(2,15),(4,648),(27,-16),(55,148)],[(15,2260),(23,896)],[(7,3231)]],[[(37,372)],[(9,3159)]],[[(13,2957)]]],[[[(43,287)],[(42,309)],[(40,325)],[(3,3336)],[(0,3613)]],[[(21,279),(53,207)],[(3,1680),(39,327)],[(1,3570)],[(14,2817)]],[[(10,673),(12,1102),(34,437)],[(8,3223)],[(38,354)]],[[(2,3448)],[(6,3245)]],[[(5,3253)]]],[[[(35,34),(48,244)],[(1,1314),(17,-1302),(30,532)],[(11,-62),(16,2689)],[(10,440),(12,3038)]],[[(8,1596),(18,460),(24,776)],[(2,1556),(4,-74),(27,733)],[(6,1176),(33,456)]],[[(15,2729)],[(7,-559),(26,739)]],[[(19,2303)]]],[[[(7,634),(26,3),(50,238)],[(9,589),(25,775)],[(13,576),(41,320)]],[[(29,618)],[(31,526)]],[[(45,265)]]],[[[(36,389)],[(54,197)]],[[(20,1620)]]],[[[(46,265)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 7 40 32 8 bH2 bG2 0 7 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 7 40 32 8 bH2 bG2 7 7 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 7 40 32 8 bH2 bG2 14 7 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,2,3,5,8,9,10,11,12,13,14,15,16,20]
private def cB0 : List Nat := [0,0,0,0,0,0,165,0,0,0,155,175]
private def cA0 : List Nat := [0,0,0,0,0,0,4,0,0,0,4,4]
private def cWK0 : List Nat := [40000,40000,40000,40000,40000,40000,43300,40000,40000,40000,43100,43500]
private def cBK0 : List Nat := [20000,20000,20000,20000,20000,20000,15000,20000,20000,20000,15000,15000]
private def cSh0 : LNN := [[11,1,1,2,5,6,7,8,9,10,11,7,11,2],[1,11,0,5,3,4,10,11,7,8,9,9,8,4],[1,0,11,4,2,3,9,10,11,7,8,10,9,5],[2,5,4,11,1,0,2,3,4,5,6,7,8,7],[5,3,2,1,11,0,4,5,6,2,3,9,10,10],[6,4,3,0,0,11,3,4,5,6,2,8,9,11],[7,10,9,2,4,3,11,0,1,1,0,2,3,7],[8,11,10,3,5,4,0,11,0,1,1,6,2,11],[9,7,11,4,6,5,1,0,11,0,1,5,6,10],[10,8,7,5,2,6,1,1,0,11,0,4,5,9],[11,9,8,6,3,2,0,1,1,0,11,3,4,8],[7,9,10,7,9,8,2,6,5,4,3,11,0,2],[11,8,9,8,10,9,3,2,6,5,4,0,11,6],[2,4,5,7,10,11,7,11,10,9,8,2,6,11]]
private def cU0 : LU1 := [[(2,8,12,20000),(2,8,12,20000)],[(2,8,9,20000),(2,6,7,20000),(2,7,8,20000),(2,8,9,20000),(2,7,8,20000),(2,6,7,20000),(3,4,7,20000),(4,6,12,20000),(4,6,12,20000),(3,4,7,20000),(4,6,13,20000),(5,7,13,20000),(5,7,13,20000),(4,6,13,20000),(3,4,7,20000),(3,9,12,20000),(3,9,12,20000),(3,4,7,20000),(2,8,9,20000),(2,8,9,20000),(3,9,12,20000),(3,9,12,20000)],[(5,10,11,20000),(5,10,11,20000),(5,8,13,20000),(5,8,13,20000),(5,10,11,20000),(5,10,11,20000)],[(4,7,10,20000),(4,6,8,20000),(4,8,10,20000),(4,8,10,20000),(4,6,8,20000),(4,7,10,20000),(4,7,10,20000),(4,7,10,20000),(7,10,11,20000),(7,10,11,20000),(4,6,8,20000),(4,6,8,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(285164,[9456,5823,10063,9319,9394,8745,11627,7870,8005,7585,8011,8496,8024,9701,8688,8773,8474,8011,10662,11508,9501,10384,8734,9224,8762,12379,8702,8246,7561,7705,9349,6382]),(311051,[9645,10923,9247,11417,11632,7224,6531,10881,7493,14534,5951,9250,8323,6988,15069,5484,5208,11990,13238,14541,9796,7166,15544,12528,10511,7445,10527,5605,6341,11369,7501,11149]),(311038,[9457,11366,6732,10361,8827,10822,9104,8855,8429,13543,2931,8704,8261,5432,13232,6343,5132,11531,11587,13587,13859,7438,15718,14284,12823,6259,10686,5873,8106,10065,10834,10857]),(272630,[6282,8274,12371,4672,5981,7493,8152,13687,5897,4441,10148,5469,9208,5711,10826,7301,8504,16500,9525,3122,7662,10448,9973,7799,8374,9260,12422,12699,5647,12696,6617,5469]),(297936,[6950,9569,8755,7315,6322,13961,8321,8094,9823,15205,9929,7556,9894,13807,3051,7132,14290,14173,4762,15625,10079,11175,10391,4963,7517,9021,8235,9540,11452,9223,3892,7914]),(280931,[9731,4909,11514,7584,8955,5935,6029,3133,11981,10064,8738,8920,11728,8119,14052,6631,9722,11909,7344,7394,5350,8018,9248,7648,11329,8877,2112,11194,15010,6336,12429,8988]),(288969,[7541,12376,12375,9346,13640,11067,3303,6428,7784,3902,7667,8421,7470,4754,7573,12093,14984,7200,12921,10096,3981,12370,10162,7836,6634,7216,12914,4324,10687,9477,11545,10882]),(297150,[15479,10147,9618,13829,12312,14885,7792,13562,8825,8168,5869,8215,9418,5221,12079,12194,9452,8154,3787,9296,11903,8764,2123,9655,9878,8641,5637,10145,9557,10912,5215,6418]),(275002,[5525,9281,6357,8096,14510,10522,10170,9721,12864,12054,7247,11409,8074,10412,6491,7547,4155,4135,10541,6528,6319,3657,8667,6165,7207,6631,12997,11781,13858,10796,9808,1477]),(297891,[4407,9621,8091,9625,15265,1981,12146,8131,2817,9372,12366,10159,12444,8406,6111,11032,9165,10287,3854,9297,11162,7516,7351,12470,9798,10857,11984,10200,12033,7963,9280,12700]),(318416,[16758,8928,10407,8620,9122,11531,12780,8246,5566,9348,13503,8326,9593,14328,11251,6602,7483,5070,6783,7002,8330,13078,11488,7121,10855,6005,14173,11682,8232,9667,12453,14085]),(277620,[7544,11283,10106,13391,8592,10333,4038,4945,6451,7910,5610,7819,10363,3859,5210,12657,15486,6615,13385,7857,6300,12315,10291,3731,7830,6773,12200,5719,7879,7677,12609,10842]),(318903,[14617,9866,11731,12895,5112,12468,16262,8289,7130,8055,10608,10610,9167,13718,10727,5298,9109,6304,6130,7353,4847,10488,12657,7638,9326,6928,12534,13065,9096,10826,11727,14322]),(287253,[5890,11256,11293,7593,6399,8194,10408,11043,8612,7178,10403,8460,8450,5927,8841,3909,13365,15428,9565,1170,14323,10749,9454,9567,9262,8588,10647,13475,3900,11222,9936,2746])]
private def n0_1 : LNR := [(280089,[9232,6295,8641,8117,10405,10448,10539,6768,7569,8202,8935,9723,10516,8338,8853,8535,9044,8386,8136,11095,9201,9424,9707,8962,6393,11531,7707,8731,6404,9331,8117,6804]),(299772,[6861,11867,5552,5084,7963,14945,6014,12800,8683,6831,7965,11467,9283,14263,12724,10707,10872,9464,12482,6042,9619,5490,8674,13131,7490,14704,8777,8095,7607,979,10574,12763]),(295358,[7415,11480,7255,7169,4310,13000,6858,5047,9036,12817,12657,5766,7328,14982,5998,6620,13712,12649,8032,14376,9512,10295,7246,8067,10160,8545,9372,7998,14560,12220,2918,7958]),(239013,[7249,7207,8314,10541,5282,7161,4237,7355,13356,4857,13531,7627,6008,8294,6168,8376,2806,6973,4412,11291,7322,10851,2786,11472,11066,3274,9465,6403,3726,5263,7835,8505]),(311144,[13803,10815,4797,6173,7058,6802,14602,12223,10970,6564,11693,13820,8186,6820,5753,14774,5692,11856,14327,10624,8804,13542,11840,7191,7967,6580,3075,11266,11183,11441,9612,11291]),(297306,[5886,14771,7828,11216,14812,266,10472,8203,4565,9492,12002,8725,13998,9847,5094,11541,7863,12352,1488,8118,10025,8255,9047,11098,9010,12343,10136,8481,11836,7290,9730,11516]),(320402,[10185,8229,10733,12131,7689,13713,14300,7541,6824,7943,11973,9903,9376,13666,12305,5103,6332,4151,5289,7174,7122,12748,11130,8108,9936,8083,14862,15123,9792,10709,12940,15289]),(275612,[9715,13560,13331,4693,12758,9245,7581,5049,7724,4728,5685,5254,8818,4817,7041,11282,13427,8928,12695,8910,4388,10888,6789,4477,8658,7373,13798,3994,8907,8871,9923,12305]),(312394,[13835,11236,16547,14962,11219,14834,9677,14018,9050,7666,9652,9148,8065,5656,11071,12493,10275,7892,6811,9437,10916,5903,2410,11661,8564,8355,3942,9103,11952,11033,7913,7098]),(267686,[7879,9842,4164,6824,14033,9647,8904,11468,9449,13581,3056,9302,7412,10983,5908,8542,5091,2860,9650,6522,7172,7293,6215,8153,8071,5563,13092,12780,12262,11821,7788,2359]),(285524,[6627,6261,6140,6034,14776,9412,9285,10773,14851,17508,9892,8959,6357,9085,6189,8620,7272,3802,10679,6751,8170,5876,7392,8293,8579,7401,13154,11247,10826,9949,12512,2852]),(300703,[13195,9213,12744,15951,7590,13383,8428,13675,10607,10001,10428,8671,7280,791,9751,10452,9148,4511,8223,7397,14774,6444,5924,5928,9775,14677,6909,8166,12022,9339,3948,11358]),(316879,[11486,6729,5640,7503,7321,2698,15507,13313,14161,6268,11905,13964,9870,9686,10691,15262,12151,7974,14450,11727,11330,11148,9663,6338,8771,5778,5801,8939,8449,11475,9110,11771])]
private def n0_2 : LNR := [(292060,[8090,5209,9574,10593,8216,10460,11601,7206,8742,6821,7718,8713,11253,9838,7679,10640,8303,9435,10572,8483,10120,9622,8582,9838,10328,10700,9640,8213,9656,9727,8847,7641]),(316333,[10224,10324,6830,6619,9874,2474,14485,12018,15720,4927,10883,13898,8267,9877,13277,11499,12313,6220,11975,12214,10509,14417,10773,8402,8200,8359,5689,8286,11378,10550,7412,8440]),(277250,[7873,7003,12198,5428,7857,7113,7127,13313,6189,6444,12200,8294,9928,5790,10362,6200,12068,12704,8931,5347,9911,7546,13914,7936,12022,8252,11466,14171,1589,9842,5063,3169]),(252940,[9779,7654,5623,11635,5508,6637,2744,6307,13228,5277,14137,8483,6840,9326,4238,6125,6312,4843,6018,10777,6898,8340,6771,16859,7937,7177,7187,6456,5067,10804,9310,8643]),(286539,[5400,9255,8045,4787,12066,10703,8838,11430,11034,15002,7505,13523,7718,8078,5114,6562,3838,2713,10893,7364,8231,7964,7413,7000,6571,11172,13975,12085,14188,11951,11501,4620]),(297681,[6622,14014,8292,9425,15267,1661,12429,8190,5539,10170,12266,8114,13179,8725,5294,11084,7072,13219,2682,8382,10496,9680,7377,9743,10770,10794,11675,7453,11149,6079,8496,12343]),(322721,[14194,11284,12335,11845,7107,13581,15553,9465,5372,7931,12963,7369,9318,14073,12365,4617,7102,5450,6987,7007,4886,12926,11006,8603,8321,7311,11549,14174,9402,11420,13177,14028]),(288525,[7691,12713,11182,11230,12392,7959,4711,6015,9054,9110,5139,5989,10205,5147,7490,12966,14973,6032,14904,10982,3128,13980,6377,5759,8455,8238,12582,8056,6026,8782,10516,10742]),(297712,[13882,7504,9573,13137,13248,14350,8146,8852,11902,11420,9380,10645,5754,3140,12494,10663,10020,10048,5190,5375,14944,7922,2310,6584,9202,10817,6169,10721,7109,10491,6052,10668]),(277976,[5940,11767,7204,10805,15087,2349,14110,8912,4325,9307,13505,5299,12962,8471,6559,7941,9819,10586,3627,6106,12450,5649,8632,9303,6323,9683,9370,5413,10175,5277,8823,12197]),(268584,[7156,8098,6935,10029,13231,8277,7723,12348,9878,11828,5299,12903,8048,10980,4790,9100,4488,3449,9607,7096,6479,2681,10643,4673,7160,6019,12637,13464,13277,8950,8103,3235]),(291113,[5779,8927,9728,6331,4464,10925,8243,7987,6808,14312,10104,8031,6161,14361,5375,9594,14029,12038,5957,14948,6290,8434,9481,6953,10803,9710,7638,8065,12368,13681,2897,10691])]
private def n0_3 : LNR := [(290225,[9503,6356,8155,9613,10228,10598,10720,8144,8663,6999,9061,7403,8959,8125,6894,8804,9429,8935,9282,9365,8407,9044,12116,10854,10499,12244,8235,7223,9677,8960,10041,7689]),(322333,[7854,10840,11445,10759,7140,10464,9716,8880,8591,12219,4888,8925,5545,7143,13640,7336,2631,12278,12696,14033,16423,9079,14282,14707,10593,5563,14603,7130,10959,8449,10742,12780]),(295619,[13138,12799,6669,2055,7528,13532,5950,9551,8459,7119,8312,10862,12976,14411,9260,11342,10507,7648,10107,6435,12787,3637,9353,10035,7950,13299,10216,9944,4889,1707,10781,12361]),(279190,[7100,5642,9122,7527,5510,6615,5388,13399,8069,7961,12911,8910,8626,5678,10758,7948,14049,14109,5962,1435,12035,11696,12478,9005,10549,6102,12273,12193,4398,9525,9417,2800]),(251057,[8240,7831,9521,10944,4695,7141,5123,10192,16433,4693,10103,11257,6516,8948,3622,5050,3757,8290,4258,11381,5432,6842,4829,11179,9181,7593,8147,5881,2641,9474,9517,12346]),(322380,[10778,9189,4146,6031,7838,2948,14467,12678,18152,6279,11698,9335,7065,7761,9982,15831,11717,9912,10359,12791,11530,13276,8877,5680,8263,9770,8801,11938,11461,9887,12886,11054]),(291627,[6550,12535,7644,10890,4206,11726,6713,7942,7638,13662,12937,8129,6397,11001,6846,7866,13410,9596,7031,14284,11153,8233,11245,2512,9792,12562,8127,8284,13251,10306,729,8430]),(259652,[8150,3978,9551,10077,7111,4179,5398,5924,6395,8145,3970,9662,8360,10450,12558,5265,11301,10638,9997,5508,7848,6601,7560,6731,10526,6782,375,10704,16045,6742,11500,11621]),(295312,[8786,14973,13493,13036,11322,11291,6183,4925,8459,8603,5052,8905,10622,5621,4407,13328,14157,8808,16527,10638,3716,11073,9955,8286,7537,3814,10024,9638,6233,6096,10931,8873]),(310871,[14296,9693,14147,12462,11144,15385,9701,14859,9324,10640,10755,8779,10622,4506,12730,12198,8799,7095,6779,7694,11592,7275,2239,12937,7135,9629,5369,6489,11850,11011,6217,7520]),(274256,[7894,11249,11712,9315,10347,10164,7414,2928,5170,7490,8431,10523,11421,3116,8344,10982,14931,5585,13284,12448,3810,10738,6599,6819,7382,4786,12845,6445,5903,7839,10327,8015])]
private def n0_4 : LNR := [(293892,[9515,7097,10987,10792,9786,7520,7319,9130,8951,7225,6938,8484,11168,12005,9337,10469,7513,7968,9718,10117,9583,10556,9271,7807,8159,11108,9879,8660,9367,11127,8715,7621]),(282940,[5499,13125,2447,5214,8149,15191,5745,9267,10297,4377,6843,10564,10599,12267,12775,11027,8097,9377,10124,6114,9128,5642,8219,9766,7452,15031,10221,8124,6751,5153,7537,12818]),(311832,[12030,8280,5495,6244,6973,6285,14924,13779,13437,5954,12341,10709,9598,4858,6986,14622,8967,6198,14545,10433,13978,12699,11014,5116,10271,8602,5375,9208,11862,9331,8711,13007]),(290359,[7750,8920,8060,9577,3154,11034,8775,9078,6520,11156,11457,5645,6005,13421,4751,8766,15490,12448,8855,14064,8369,7177,8202,8153,7447,7965,8907,9458,15849,12421,2474,9011]),(269791,[9657,3157,9360,8135,7079,5275,4535,4115,8514,10579,5899,9420,8595,8602,13525,5917,11399,12168,9351,5246,6914,7570,8729,8572,10730,7759,939,11112,14580,7125,14309,10924]),(295226,[8882,10265,11103,7427,3010,5640,9949,13481,8856,8787,11473,7558,10053,6869,10194,6103,11535,16178,11341,1738,8266,10784,9707,10398,10723,10973,13049,10594,5627,12830,8687,3146]),(264576,[9449,10758,10675,9600,4904,5312,5900,7272,17503,3081,11885,8825,7064,8109,4488,5109,8006,5875,4915,13864,7697,3680,5833,11322,12005,9238,8444,7587,4381,9750,11260,10785]),(266183,[6657,10503,8607,2761,12126,7856,9120,9338,9516,14159,5599,11959,4374,10296,5947,10751,5799,934,9408,3341,8612,6258,7884,8043,11786,6319,10599,11294,12016,11563,7670,5088]),(290743,[5033,14822,8331,11342,16887,180,13254,8831,5044,10373,9977,9328,10769,10489,7840,9847,9907,11305,3707,7259,9529,8383,7528,10544,6501,10220,9074,6065,8823,7320,8466,13765]),(298951,[5399,12627,5032,14608,14086,2453,10195,11036,2832,11590,11980,10577,13721,7599,5353,10900,8077,12205,3565,8324,9103,9140,11111,11764,8288,11347,8025,9142,11045,6767,10167,10893])]
private def n0_5 : LNR := [(285091,[9402,6937,10798,9762,9258,8172,10037,9556,8991,8275,7038,7099,7364,11494,8047,9079,6505,10034,9210,10499,9838,10448,8453,8017,7032,12287,9248,8132,9066,7899,9575,7539]),(262570,[9401,6882,8632,12277,5080,6823,5837,7620,15361,5492,11631,9967,9641,8619,3041,4365,6627,7309,7574,10480,9288,5367,4323,10559,10569,5631,9813,7693,3110,9900,11638,12020]),(308419,[9909,5557,5009,6891,9223,4940,13421,13236,12091,6137,11074,14003,9071,9003,9458,13692,10635,8401,13982,10470,12149,13497,11075,6200,5066,5238,4811,8462,10919,12828,8476,13495]),(303222,[5987,9666,8753,9595,2082,11781,7107,9204,5908,13190,9732,11548,8739,13156,5122,8178,14790,10391,6418,14774,8894,9340,10136,6016,10769,11169,10296,9485,14285,13527,3801,9383]),(280204,[10082,6031,10917,7925,7161,6027,4563,4119,11822,9370,7643,8158,11818,7565,14772,7012,9715,12018,7063,7288,5522,9194,9516,7633,12151,9167,3119,11050,16228,5012,11653,8890]),(267156,[7097,9727,9801,9632,6541,6259,11192,12117,6387,5578,13476,3510,8580,6173,10428,4965,12640,14313,11377,2402,9740,5972,11017,8910,7238,7352,9950,11010,5714,8818,6289,2951]),(304205,[15295,8778,12647,12459,11851,14763,9136,11354,10394,11521,8662,10641,7110,2613,12476,11693,10333,9905,5472,8230,12379,6200,134,8939,8621,11395,6136,9618,7572,11481,6336,10061]),(273472,[4566,8154,7687,6313,12800,10296,11923,10120,12310,16755,4960,11100,6652,10767,4678,9359,7347,4558,9087,3078,9019,6313,8384,9678,9038,4293,10207,11665,10912,8542,9547,3364]),(327417,[13167,10402,9559,10856,10898,13910,13985,8144,7387,9559,13770,6891,8584,14117,13681,4164,7700,4089,7660,8831,6235,13512,10339,7707,10642,8873,12097,15076,7774,11126,12679,14003])]
private def n0_6 : LNR := [(281760,[8304,7262,10975,10323,8657,7775,11448,8777,9390,9012,7030,8701,6314,11973,8482,9579,8273,9413,9420,7258,8757,10585,9119,8691,8428,10387,7865,5792,8338,8598,9177,7657]),(300104,[5380,12612,4406,7815,9389,14718,6177,13235,8244,6884,10722,10485,10856,15234,14028,11288,8389,9843,14424,7455,8043,4982,6940,11404,9321,12941,7836,7783,7179,2106,9295,10690]),(315805,[6192,10048,11851,11604,8999,7826,8161,11086,9441,13269,3503,8609,8754,8676,15023,8034,4739,12805,11894,15769,13527,7085,13686,11592,10057,4524,12817,8732,7673,9981,7695,12153]),(305328,[7489,9084,9848,8864,8092,8920,8973,9229,10095,14596,4104,6720,9642,6432,14234,8263,7700,10158,8880,13870,13480,7706,14930,15899,4558,5595,11041,6182,7642,11269,9835,11998]),(285831,[9321,13668,6072,3871,4531,12202,6184,7788,6725,8792,9177,11474,10222,13730,13428,12787,8577,6202,13505,5476,9582,5157,6826,13188,7947,13621,8937,8197,6588,2084,8310,11662]),(277100,[7876,6984,8927,6467,6163,8475,11517,12610,5665,4895,9724,10160,9657,4218,10003,5821,13105,14880,8350,3169,8082,7878,11057,11304,11695,7487,13251,11079,4949,12370,6585,2697]),(246339,[7173,8386,7014,10103,7466,7287,4950,4660,12743,3608,11892,6785,7727,9272,6207,5759,3004,4377,6249,11447,8077,7406,6531,13376,10961,6388,6713,9572,2821,12311,7305,8769]),(272338,[8044,10245,10830,8716,12970,11055,6129,6718,7230,6175,6505,9931,7481,3094,7766,11027,14145,7903,10766,12429,3790,14935,7136,5060,9249,5507,13597,6094,6101,3254,8275,10181])]
private def n0_7 : LNR := [(289634,[10894,6310,10830,10563,7255,7357,9421,8574,7347,9882,9316,9103,10008,10515,9242,11452,7318,7893,9955,10417,9198,8284,9555,8389,9528,10632,9644,7016,8788,8362,10415,6171]),(293909,[7637,9206,6610,2088,7279,13840,6363,9294,9435,10320,9320,9732,13111,13904,12341,13408,10649,8935,10663,6882,10005,4647,6981,12341,6931,12419,9501,11005,4568,2349,9012,13133]),(301156,[8966,10993,9634,7028,7903,10061,11121,8995,8656,14634,2734,6975,4570,4376,11938,7473,6384,11768,10362,13016,12646,8788,14547,16314,8325,8419,10374,6543,7395,8340,10338,11540]),(320415,[7752,12723,13485,10039,8391,10070,9088,8985,10258,11692,5320,8454,8335,4203,9828,6726,3961,13220,13926,14214,15603,9904,15358,14014,9440,5869,12109,9103,10743,7450,9171,10981]),(272581,[9365,6338,9614,6917,9857,5108,6531,2780,10103,8292,6343,8150,9189,9036,13594,4077,8453,12411,10982,7351,6488,8794,7021,7947,12843,8886,1230,11388,14870,7304,11713,9606]),(289656,[8568,9069,11860,7636,7763,5900,7073,13751,6641,7525,11383,5950,8828,7544,9710,4140,13634,13053,13491,2961,11845,8951,9831,7767,10018,9996,11069,11568,3151,14198,9773,5009]),(309614,[14798,11425,8019,12102,9759,13647,13284,7804,5072,8420,12744,7885,6826,12989,12336,7478,5570,7355,5932,7851,4444,11431,13611,6705,7474,7144,9559,15604,7139,10544,12236,12427])]
private def n0_8 : LNR := [(282872,[9853,8841,10194,9697,9019,9044,9459,7965,7643,10217,8186,10239,7741,9727,9366,11204,7077,9173,7478,8857,9957,10924,10507,6456,7308,11075,7488,7192,6778,8111,9512,6584]),(306670,[6594,11753,5488,8355,9990,15713,6875,10353,11689,8531,7964,12656,10710,15976,10230,11699,10222,11026,11661,3774,9099,7637,7705,13143,8686,12410,8630,8450,6921,2603,7244,12883]),(307077,[9288,6942,9451,9494,7073,9540,8941,9411,9910,13034,4135,7637,7082,5882,12800,7648,7220,12707,10196,14462,14456,7747,14100,15812,7436,5054,14761,3966,10847,8152,11721,10172]),(294882,[7812,10414,9391,5958,6050,12706,8020,10149,6110,13300,12264,5464,6677,12529,4027,6964,14603,10099,8890,16960,9943,8153,10397,7635,10747,10353,5200,8291,11807,11290,4754,7925]),(274312,[11270,6697,6919,9340,8410,6541,5387,4452,9078,8652,3126,7543,13131,8037,11682,3580,9898,11257,7924,7260,10158,7818,9682,7607,13162,9458,1522,12410,13391,6854,13558,8508]),(286773,[6025,12385,5389,12757,14779,1557,10017,7494,2827,9282,14485,7565,10675,7419,5119,9498,7706,8311,5676,8087,10104,9830,9604,14174,9706,11705,9199,8174,11688,7065,6962,11509])]
private def n0_9 : LNR := [(289048,[8660,5195,10350,9993,9887,9175,9913,9639,8426,9724,8391,8530,9067,11531,8868,10299,7718,9030,8548,9560,9739,10364,9679,7123,10430,10873,8349,5934,7082,9008,10581,7382]),(301605,[8861,12485,5270,5436,6127,14635,4390,11140,9131,7616,8099,12231,11856,14152,11120,16077,8621,11435,10826,6505,8809,3875,9913,11122,7257,12673,9194,9198,6801,4094,11602,11054]),(300323,[9361,8711,2249,8431,7120,6533,14156,11659,12990,5512,11116,11820,10542,5140,9423,13045,7011,7276,13417,10387,12434,14003,12074,5710,7905,7874,4069,10308,10476,11054,7688,10829]),(289318,[8118,12614,7347,5627,4943,12823,6585,7496,5595,11340,11445,6737,9027,14557,5476,6188,11940,10270,7654,16866,11387,11007,7598,6132,9029,9510,8337,8750,12956,11950,3565,6449]),(264432,[6942,9085,7673,5168,12553,9202,11953,11505,12355,13166,6361,11078,8202,9288,5325,5706,6066,3386,10010,4876,6952,4248,9333,5784,7037,5948,11958,8753,13793,8366,8105,4255])]
private def n0_10 : LNR := [(279845,[7749,6913,9520,9215,7806,10138,11488,8324,7658,8986,8800,7601,9409,8772,9145,10058,5328,10489,8645,11115,7154,10497,7005,7870,9172,10857,8325,8636,8077,8010,9508,7575]),(257606,[9812,9139,9273,11461,5973,6087,4992,8157,15467,5819,10778,10598,7734,11461,3026,3506,5412,6533,5863,9666,5726,8447,5538,14672,7319,6469,6368,6768,2730,11825,9467,11520]),(318446,[10002,7286,3492,5280,12271,5765,15596,12519,15232,5504,12046,11718,9499,6930,11497,11460,10765,8573,15895,13577,9785,12236,11122,7775,9267,8459,5091,10200,10044,11840,7076,10644]),(316059,[16967,5025,14747,13889,12874,13660,8896,11675,11309,10681,7876,9454,11518,5760,9449,13144,11847,8950,5850,7321,11271,6976,3632,11312,6053,11926,8164,10460,9690,11231,4819,9633])]
private def n0_11 : LNR := [(291696,[9501,7614,10653,9876,10054,8893,9457,7239,9123,8732,9870,10618,9071,11805,11144,10857,8347,8670,8004,9864,9298,10469,10524,8116,9650,9811,8901,6077,7295,8142,8379,5642]),(290472,[6122,8362,3987,5496,8361,14545,4527,11556,8756,9575,10562,8994,9505,13071,12352,12670,8229,10694,10804,6280,5456,6436,9381,11221,7784,14833,8739,10497,6060,2738,8869,14010]),(290588,[5582,9530,13378,6648,4605,7379,5598,13840,7587,3542,13420,7490,10931,5672,11997,7686,11201,11418,9317,3895,10004,9593,11472,9739,10086,10592,13236,13313,7618,13066,7451,3702])]
private def n0_12 : LNR := [(290908,[11481,7155,9091,10637,8860,7951,9472,7396,9048,9069,10180,8716,6846,10622,8139,11840,7793,10992,9425,8488,8640,10490,9471,8755,10136,10634,9582,6725,9298,8023,9861,6092]),(276484,[9984,7469,10493,6759,6639,5850,4867,5838,9530,9196,3983,7858,11157,8963,12279,5961,10196,10113,7803,7170,7303,10689,7194,8621,10207,9055,946,11794,16884,7125,14985,9573])]
private def n0_13 : LNR := [(289082,[8488,7335,8864,9600,9656,10814,10019,7782,8927,7893,8282,8226,9435,9531,9021,10450,7462,9123,8732,8039,9801,9627,10656,8038,11583,11058,8438,4676,8359,10799,10800,7568])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 8192 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWK0 cBK0 cU0 67108864 9076 2635960832 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWK0 cBK0 cU0 67108864 9076 2635960832 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWK0 cBK0 cU0 67108864 9076 2635960832 cN0 5 9 = true := by decide
private def cW0 : List (Nat × Nat × Nat) := [(6,1,6482),(10,3,7035),(11,5,686)]
private def cP1 : List Nat := [0,1,2,3,4,6,7,8,10,12,13,15,16,20]
private def cSh1 : LNN := [[11,0,1,1,0,3,4,5,7,9,10,7,11,2],[0,11,0,1,1,2,3,4,11,8,9,8,7,3],[1,0,11,0,1,6,2,3,10,7,8,9,8,4],[1,1,0,11,0,5,6,2,9,11,7,10,9,5],[0,1,1,0,11,4,5,6,8,10,11,11,10,6],[3,2,6,5,4,11,0,1,6,3,4,11,7,8],[4,3,2,6,5,0,11,0,5,2,3,10,11,9],[5,4,3,2,6,1,0,11,4,6,2,9,10,10],[7,11,10,9,8,6,5,4,11,1,1,2,3,7],[9,8,7,11,10,3,2,6,1,11,0,5,6,10],[10,9,8,7,11,4,3,2,1,0,11,4,5,9],[7,8,9,10,11,11,10,9,2,5,4,11,0,2],[11,7,8,9,10,7,11,10,3,6,5,0,11,6],[2,3,4,5,6,8,9,10,7,10,9,2,6,11]]
private def cU1 : LU1 := [[(2,5,7,20000),(3,5,7,20000),(3,5,7,20000),(2,5,7,20000),(8,11,13,20000),(8,11,13,20000),(2,5,7,20000),(2,5,7,20000),(6,7,8,20000),(6,7,8,20000),(3,5,7,20000),(3,5,7,20000),(6,7,8,20000),(6,7,8,20000),(8,11,13,20000),(8,11,13,20000),(3,9,12,20000),(3,9,12,20000),(3,9,12,20000),(3,9,12,20000)],[(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(5,11,13,20000),(5,8,11,20000),(5,8,11,20000),(5,11,13,20000),(5,9,13,20000),(6,10,13,20000),(6,8,12,20000),(6,8,12,20000),(6,10,13,20000),(5,9,13,20000),(2,9,12,20000),(2,9,12,20000),(5,11,13,20000),(5,9,13,20000),(2,9,12,20000),(2,10,11,20000),(4,8,11,20000),(2,9,12,20000),(4,8,11,20000),(2,10,11,20000),(5,11,13,20000),(5,9,13,20000),(6,10,13,20000),(2,10,11,20000),(2,10,11,20000),(6,10,13,20000),(5,8,11,20000),(6,8,12,20000),(4,8,11,20000),(4,8,11,20000),(5,8,11,20000),(6,8,12,20000)],[(7,8,12,20000),(7,8,12,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(4,8,12,20000),(4,8,12,20000),(5,10,13,20000),(7,8,12,20000),(4,8,12,20000),(4,8,12,20000),(7,8,12,20000)],[(6,7,9,20000),(6,7,9,20000),(5,10,12,20000),(5,10,12,20000),(6,7,9,20000),(6,12,13,20000),(6,9,12,20000),(6,9,12,20000),(6,12,13,20000),(6,7,9,20000),(5,10,12,20000),(5,10,12,20000),(6,12,13,20000),(6,12,13,20000),(6,9,12,20000),(6,9,12,20000)],[(5,10,11,20000),(5,10,11,20000),(5,10,11,20000),(5,10,11,20000)],[],[(8,10,12,20000),(8,10,12,20000),(8,10,12,20000),(8,10,12,20000)],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(289502,[10380,13271,13334,12760,11211,10026,10219,11917,12686,10495,10623,9298,10330,13606,9927,14269,9804,9029,12012,9755,10622,12898,9280,9261,10953,11536]),(292904,[12629,19304,11832,10810,6247,14845,9815,7407,9681,10412,14988,11276,11216,8991,14565,11993,13318,15669,7497,16672,3916,10722,10586,8067,8041,12405]),(281858,[12180,11174,8253,6353,11283,18395,10327,7838,5326,14625,11222,8852,13856,8747,8776,11765,9034,4461,8705,8443,15357,15026,14240,10282,13857,13481]),(290861,[6528,11808,8753,6281,14951,17488,10187,9800,5941,10064,13964,7855,13887,9654,10225,12045,9249,6956,9023,9685,14963,17283,17675,11657,13312,11627]),(308993,[9367,20087,12064,10331,6328,15415,7589,11713,9829,14382,15008,13322,12561,10629,17670,13223,13363,15178,7106,15477,8097,10892,9192,9566,9363,11241]),(305345,[10634,10419,11235,16460,12168,15100,8893,13415,17058,7970,9122,14510,8344,12689,7131,7468,11693,14482,5821,6240,8947,14850,15262,20156,10264,15014]),(328155,[16018,18646,10782,6888,16587,6650,11004,15594,13413,13149,12617,13912,13726,11674,7961,11664,8508,13561,12373,12907,18612,8314,10474,15407,10141,17573]),(294174,[8132,11680,13892,7779,9913,12410,12144,16608,9487,10809,8408,14538,7937,11245,8979,15102,10295,11313,17474,11757,7875,1120,19750,11405,14665,9457]),(305323,[12197,9838,14318,7849,15985,14445,16983,8630,9072,15001,2054,9308,8821,16628,14972,7092,10690,15675,14731,15899,9957,14809,7942,9252,12266,10909]),(281557,[10143,8702,15379,15409,17397,5704,9095,10395,6140,15637,16012,9504,8839,9062,12639,9256,15070,13280,7228,6531,12716,8067,14105,8606,7926,8715]),(328058,[14973,8732,17235,15192,15574,14680,13842,7122,14940,5370,14380,15335,12886,6513,15381,14277,15471,5548,14662,16721,14370,13122,11450,10498,8982,10802]),(308207,[12608,8895,12346,8640,16349,11842,12551,14064,10349,16121,3737,11941,10418,19612,15519,5861,14627,9913,8568,14866,9614,14018,10652,8853,13516,12727]),(271180,[9460,6363,10926,6121,5577,9885,8936,15979,14772,6804,15934,12135,6429,8854,12902,6023,9224,13300,10478,12209,16082,12906,7394,8293,14399,9795]),(308991,[8526,8978,5979,17161,12717,11979,12692,10779,8158,8643,15061,7123,12568,14415,8203,15193,15078,16132,12482,16725,13459,8391,5716,14539,17413,10881])]
private def n1_1 : LNR := [(289881,[9131,12370,12826,12803,12056,9776,8323,12922,9400,11305,10509,12975,10332,12229,11236,12709,11978,8891,13191,10072,9163,12766,8909,11701,10728,11580]),(302269,[10475,20428,10517,9761,12100,16206,8952,11390,13299,10787,17416,9699,9937,9960,16633,11940,11926,14862,5551,16755,4894,9114,7974,8926,11260,11507]),(275165,[9107,10680,8399,4735,13735,17556,10674,10800,7218,10982,11298,10312,14545,8834,4064,12581,10800,6262,9703,9873,12877,15693,17013,5949,9187,12288]),(285781,[10024,11037,8684,6969,14753,16568,9614,11875,5971,10819,11642,9190,15390,7207,9814,12066,10722,5055,6257,9457,15914,15379,14008,8277,14724,14365]),(331487,[11515,9774,9996,18843,8507,15406,15635,11060,5459,12200,15256,11081,14037,21543,8867,17329,9390,16063,12475,13849,16217,12289,7327,14223,14769,8377]),(314865,[8640,11048,15864,18714,10699,13702,14172,10272,18751,11768,10810,15266,6617,12237,7277,9267,7313,13949,7407,8429,8565,14006,15722,11402,14640,18328]),(314574,[16491,15859,10045,10008,12713,9672,8677,13385,13044,11274,4082,13580,12664,8442,10778,14470,6975,16881,14751,11620,19066,10906,9826,13420,8664,17281]),(268230,[10537,5898,9002,4847,3453,9592,11181,14168,13294,8769,16664,13101,7627,8476,11843,5559,14780,13187,13444,9389,16286,13404,3700,7075,12518,10436]),(308703,[11460,13441,10396,13267,11747,10008,10915,14745,16489,16066,9757,7394,18020,4747,9769,9191,13109,12738,15624,10278,9018,14163,12552,13260,17122,3427]),(277109,[13251,8494,9538,15039,18299,8392,13379,11463,5530,14225,13391,9447,7615,6996,12429,9773,16108,15533,7620,5206,13267,6371,11992,10097,5310,8344]),(305230,[15480,14073,11310,15292,12324,11320,13902,16768,15825,13189,11581,7000,17680,9436,7487,7385,8443,9683,14668,11102,7143,14417,11894,11681,13181,2966]),(311941,[14225,9436,15201,8044,13140,7972,14688,12799,9485,9516,3175,7668,9339,16250,14647,9660,15195,12340,9877,17855,8863,16762,15172,11361,15523,13748]),(308219,[5551,12748,11852,15768,9771,13107,14074,10475,16800,10671,10429,14538,9258,11728,6537,6204,12618,13860,7471,7968,10256,13798,15740,18430,11603,16964])]
private def n1_2 : LNR := [(282737,[9944,10959,14927,12909,9578,9722,10032,10793,12035,9561,9918,8654,12904,11547,10002,12155,10400,9354,10959,11590,9605,11100,11034,9613,10251,13191]),(305064,[13601,21014,12837,10042,7645,13790,10524,10590,8362,11309,13108,14938,10476,9230,15100,13744,13646,15640,6721,13547,5010,13200,9410,7429,12979,11172]),(281848,[8941,10351,7893,7171,14662,19252,8396,9297,7562,12929,10454,10133,13729,7659,8577,11285,9972,7600,9858,9166,15312,16096,16402,5771,11545,11835]),(292287,[8527,7782,5888,9241,14957,5704,11336,7714,13831,15482,14855,15090,13873,15047,15307,15629,6344,12499,13878,7830,5041,10877,13868,7485,12082,12120]),(309240,[12043,7777,6534,18338,7770,11432,11977,9289,6786,12031,10070,11092,12829,12334,6579,16497,13511,16938,11992,16593,14845,12185,9106,11245,17239,12208]),(308558,[10816,11474,10513,16042,12548,16368,10719,10976,15636,8172,9620,16748,6289,14747,7352,9207,12175,13848,8929,5181,6055,16761,13348,17378,11047,16609]),(315556,[14620,10108,15592,12185,16339,13396,15406,4698,14570,5384,13018,15937,12608,9275,16331,13068,12661,4824,12094,13344,14258,8863,8195,16234,12396,10152]),(318525,[13065,10964,14135,7881,14455,10651,14593,13870,10014,12583,4673,7119,8408,19088,15487,6664,16006,12979,12881,16935,11356,16433,12977,9452,13999,11857]),(309464,[14080,12964,11558,15435,12377,11682,11735,16378,15681,14299,12894,7727,16591,6567,10191,6631,6612,12310,15351,12504,7931,15146,11235,14718,13925,2942]),(289236,[15566,7082,13387,16162,15697,7998,14532,13039,5205,13849,14474,8492,8822,4543,14285,10555,11334,14932,9021,6525,12815,8422,12561,10883,6251,12804]),(294168,[12546,14157,8866,13013,10991,9720,12581,14796,14221,12454,8051,8322,17839,7544,8749,9081,14393,10978,14035,8477,8673,14970,11093,15044,12533,1041]),(324400,[14434,18572,13120,6366,15382,6406,9437,13938,14835,14919,8988,11885,12040,10909,6388,17076,10921,13459,13114,12334,18126,10381,11810,15461,8709,15390])]
private def n1_3 : LNR := [(275125,[10552,11353,12957,13325,11164,9575,8754,9589,11598,10061,8875,9424,10703,10090,10362,12240,9584,8623,10846,11769,10591,10825,8724,10691,12158,10692]),(303738,[11902,20153,11634,10579,5696,14509,9469,8316,10123,11677,11502,12423,10247,8753,17902,12135,15343,15170,6656,15111,8494,14833,10171,9899,9131,11910]),(301695,[10830,10553,10101,11249,9040,14445,7631,19104,7284,8595,7246,16013,8064,8623,15039,13096,11488,9095,19383,13243,11170,3801,16801,12071,13206,14524]),(288355,[12642,8981,1186,10592,10224,5030,11113,5339,12594,13448,14543,13076,11122,15781,16274,13770,7272,8826,15133,11774,7111,15140,13700,14090,9135,10459]),(317399,[9003,8760,5831,18264,11035,13524,13727,12588,6197,10880,11441,13121,12828,17750,6994,15839,13774,17315,11043,17261,15256,12350,7893,12770,13807,8148]),(278225,[14292,10169,12879,15745,16760,10208,15061,11979,7610,9741,15671,5186,6888,11154,12040,8564,12063,13614,8754,7027,12340,6945,12633,9820,1181,9901]),(266404,[10323,5493,10941,3347,5659,8276,12452,16032,11685,9310,14925,13795,7480,8354,11463,5894,10291,14079,9951,10411,13434,11997,4756,11804,14836,9416]),(305717,[11608,8110,13111,9170,16956,11960,13095,13342,13687,18143,6019,10403,11296,17522,13221,3904,13447,9623,8684,18745,8598,10236,12015,8277,12839,11706]),(337256,[15777,8577,18488,13070,13540,14367,13034,8513,16316,6982,15123,16656,16170,11668,16295,14695,11360,8434,12159,12930,15789,10722,12640,11500,12169,10282]),(283599,[14378,7635,16053,12570,15198,5821,11299,9783,6115,15566,13417,9065,6949,8088,12216,12067,13685,16569,10005,5349,13732,8226,15370,11372,4715,8356]),(292814,[12498,13216,10616,11640,5431,14671,11564,12340,10813,11341,10008,10283,5268,11674,10226,10102,12768,9740,19738,11119,11178,2659,18283,10215,13816,11607])]
private def n1_4 : LNR := [(281679,[9326,11304,13827,12310,11771,10180,8224,10400,11328,10261,9724,9158,11074,12077,12439,11721,9965,9317,13469,9924,10162,12016,8407,11074,10249,11972]),(319412,[15522,21443,10422,9490,19224,6520,10543,13417,13878,14270,12977,13673,7869,10379,5347,11931,10901,10199,13076,13308,16845,9437,7516,13697,10735,16793]),(291945,[6573,13442,10204,9947,8244,15246,15213,16640,8142,10481,9339,13935,7128,9636,12613,12413,11765,7296,19004,11082,10271,3214,16145,12341,11570,10061]),(290159,[11301,11021,2771,11742,9213,4034,13766,7301,13600,12956,13650,11314,10718,13564,17153,12618,5553,8094,11110,13848,9973,14280,16388,13249,9486,11456]),(310464,[17272,13245,12701,16458,7941,10720,14645,14742,13858,12800,12071,6406,20051,7229,8655,5950,10415,10623,15457,10253,7715,14691,12170,13019,14951,6426]),(325403,[12797,8607,17104,10110,14762,13185,15519,7253,16192,6513,11683,16825,14902,10393,14962,16210,14960,8557,12391,13220,15008,11165,11413,14213,10092,7367]),(267448,[11288,7444,10415,6641,5356,7536,13975,14107,14591,6569,14312,12832,8676,10406,10642,5785,10644,12809,9911,10788,16409,12387,5655,5287,13058,9925]),(268583,[11140,6525,11818,4367,5324,8326,11162,12904,11688,8780,15576,14771,7150,9094,7045,7159,13005,13965,13277,10800,13542,13538,6339,9178,13068,9042]),(313265,[13479,9619,17032,10614,15477,14587,12958,2788,15041,7695,13963,17258,14187,12800,13470,11548,13312,8065,11220,12575,13251,7226,11230,14509,13859,5502]),(283833,[12801,7210,3479,8964,9517,4535,10695,8317,12357,14075,13431,14416,12965,11902,14392,15546,8244,7190,10239,12518,5716,12258,14864,14662,10170,13370])]
private def n1_5 : LNR := [(295916,[13668,10053,12555,11264,9948,13173,14831,11627,12545,11916,10652,9314,12001,10263,10147,13001,10929,10046,10682,10009,10452,10558,10616,9320,11348,14998]),(285072,[12438,20741,11134,10394,6984,15625,8109,4750,9537,9840,10504,12560,12542,7389,15984,9130,12973,17381,8460,12934,6155,7816,10082,8921,10861,11828]),(288885,[9391,14655,7183,5652,15073,18423,7762,10597,5081,10377,12592,7778,13316,10383,10958,11032,10222,3916,8931,8163,16983,18102,17556,8844,14525,11390]),(269916,[10553,10704,1428,12535,10219,3105,11807,8478,15592,11633,8604,12459,12324,14422,16956,14590,6769,9036,10006,7243,8053,12531,11775,7863,12210,9021]),(312547,[6213,11765,13454,16532,11661,12980,13572,11712,13147,6974,10700,16725,13328,12973,6685,6230,11132,14297,10914,9259,6961,17185,16026,17770,6716,17636]),(305441,[13422,15581,13382,4977,11686,6060,9719,10926,13761,17408,8906,14460,10585,10237,3804,17272,9827,14953,14127,14158,17858,11542,10606,13759,4359,12066]),(272264,[6044,7347,9112,5625,5691,8743,15228,15435,15500,7834,16597,11366,7739,9289,11835,4637,14173,13930,10542,10925,18394,11505,5906,9224,10341,9302]),(302103,[13235,5993,15138,9934,15302,10137,9089,13292,11298,18139,7648,11094,9969,17544,10980,5470,14761,10509,8237,20807,7322,11457,11618,9133,12065,11932]),(306579,[14582,12878,11547,13976,12565,10853,11146,16363,15462,13060,11563,6405,18466,4714,8419,9291,10926,12106,17147,10586,7200,15806,11370,13173,14878,2097])]
private def n1_6 : LNR := [(294987,[10663,10476,12723,12316,9622,11931,9500,11436,12601,10473,10204,8960,14054,12258,11299,12831,12748,10254,12669,10570,12201,11708,11636,10648,7228,13978]),(301960,[10857,17612,14942,4158,7661,15385,11314,6184,7539,11043,15590,11674,13394,9352,13620,12505,12619,19090,10721,14423,5157,12313,10076,13636,9209,11886]),(287766,[8714,13889,13503,11168,7745,8068,12827,19240,6589,6701,7321,12872,6887,11857,11189,12673,11736,8896,15597,13501,8921,5488,17387,11956,12974,10067]),(316142,[11008,7498,7805,17711,10652,13490,9932,10569,6858,14563,14260,13332,12591,16661,4934,16715,13046,15426,12920,16344,13931,11681,8540,10604,14765,10306]),(307286,[8511,9877,12208,17616,11159,14794,12660,11694,15211,11865,9672,15999,3545,11639,8415,10181,11808,11825,8251,6807,8437,17118,12085,17951,11562,16396]),(325578,[16520,8910,16332,11445,12495,13440,14605,10730,16046,7575,10822,18181,14652,11521,17237,18189,14326,8213,7854,9369,14710,8188,10355,12493,14401,6969]),(276725,[13892,7510,9055,5164,5059,12305,10050,14539,15740,8991,17380,9505,7209,12795,9772,4535,14153,13003,12544,7909,14625,10117,7275,7685,14773,11140]),(279385,[14338,10053,13324,16357,16662,7134,15487,11464,5234,13366,14781,7585,8463,9800,12715,9394,12689,13665,6063,5750,12359,6913,13411,10581,4211,7586])]
private def n1_7 : LNR := [(288929,[8084,9480,13304,12014,9409,11605,7717,11669,11257,13615,11120,11822,12005,11710,12914,10305,10727,9997,12292,10685,12496,11310,9335,13357,10043,10657]),(304195,[14423,20205,7180,9034,15345,7279,9262,13274,13280,14707,7743,14823,17078,11670,6649,9897,11168,11474,9733,11567,16067,5403,7912,14757,8578,15687]),(286881,[15266,6305,3491,10236,11523,7388,12158,8813,14649,14308,15750,11765,10231,12681,15538,12987,6444,7166,11504,13997,6090,12124,13454,12020,7049,13944]),(327391,[10450,10542,7953,18093,8584,14899,14492,13173,9627,14849,15096,10499,16085,18833,7293,17667,12383,13993,13346,13120,14420,9858,7636,7201,14180,13119]),(289227,[14294,9020,15303,16734,16452,6616,12194,9309,5150,12871,13838,9397,10650,9808,12909,10314,13404,15851,11323,3933,11123,8564,12061,7491,8167,12451]),(320154,[17986,8067,17010,12464,14912,14478,16459,6302,15037,8280,10289,15675,13023,9185,16830,14657,11792,6332,11529,11874,14728,10567,6777,12814,13878,9209]),(326133,[14431,10148,17865,13248,14559,11663,10160,5471,16812,5067,14972,16028,13264,11873,14174,14175,15865,8929,12066,13401,15338,10302,13482,11310,13415,8115])]
private def n1_8 : LNR := [(299016,[10812,9103,12560,11246,11322,11831,9239,11905,15112,11306,9963,8490,12257,9977,11121,14909,12321,13075,11996,13060,11563,10373,11784,10887,10368,12436]),(270897,[8552,11388,10172,4340,12864,18104,11194,9704,7500,10922,11496,6938,13339,12142,7707,14057,6995,5032,4735,8773,13524,14141,15444,9585,12040,10209]),(285416,[11248,10781,10773,3402,13954,16513,9293,9747,7854,8096,14596,8372,13158,10989,5176,11594,11012,8388,8096,8808,12129,14255,18709,10135,15967,12371]),(324558,[8731,9664,6516,18692,11800,12126,12997,11246,5120,13020,15993,10919,13383,16675,7243,17689,14136,14073,12475,16646,13855,13811,5927,13787,16099,11935]),(311953,[9099,10771,13273,17941,10235,16265,12665,13415,16260,12253,8097,18419,5448,9310,6635,10441,10565,12670,7258,6106,8978,18166,13254,16103,10976,17350]),(323917,[13840,7683,15772,8466,16255,13672,7965,16523,10881,17730,8760,11601,9685,20935,17027,4582,12979,13093,10888,16235,8049,13385,12130,9016,15048,11717])]
private def n1_9 : LNR := [(292244,[10281,10660,12801,12217,9193,11862,7971,11037,12210,10985,10247,8501,10975,12383,13255,13186,11401,10875,13980,8898,12182,11541,9675,12449,10433,13046]),(313062,[9647,19803,14081,9166,6671,14220,12222,10129,9180,13652,15073,11389,11777,8105,18109,13511,13103,15228,5875,14874,7054,11672,9223,12726,13681,12891]),(276052,[9445,13066,10079,12323,6766,10916,12354,11009,9057,8686,7779,11908,10323,9773,9845,8685,13135,8404,15088,13810,11126,0,17903,10445,13263,10864]),(293780,[9825,10752,1114,9423,14065,5524,15284,6960,15633,11832,14316,12067,11564,13646,16941,13536,8167,10159,15237,10592,6161,11976,14050,11154,10039,13763]),(331475,[14995,9583,15274,14459,13010,15050,12643,8109,17253,7179,11276,19352,15313,13057,16767,14483,13169,8299,9815,11369,17638,10838,12424,11245,12321,6554])]
private def n1_10 : LNR := [(285347,[7652,10273,11330,10788,11886,11459,9140,10221,13114,9649,10098,8161,12571,11185,11899,11717,12268,11957,13117,10836,10872,9122,9415,13212,11002,12403]),(323190,[16778,20598,9455,10147,17747,6723,6970,11725,15858,12729,11308,13551,9423,12581,7313,11204,10773,12788,14548,12724,17800,11081,9992,13297,10165,15912]),(287146,[11023,13469,10758,11866,8469,12370,9371,19760,6023,6708,7534,15779,8086,12950,11168,12381,9633,8108,15240,13338,10445,2294,17726,11954,11007,9686]),(290634,[10066,8837,15609,14494,16292,7234,11665,9869,4962,14187,12601,11143,10564,9211,15296,10233,8699,19959,10071,2493,12227,9291,15380,7317,10977,11957])]
private def n1_11 : LNR := [(284710,[9994,11646,14011,12352,9382,11359,8032,11102,11022,12051,10324,8729,9702,12321,12457,12256,9223,8915,11103,10519,12572,11666,9578,13142,10738,10514]),(288913,[12457,20439,11216,8968,6751,16697,11389,9713,9237,10938,14023,11214,11112,9192,14229,13356,11860,15263,7095,15683,4903,9774,9420,7175,6938,9871]),(300885,[9396,9914,7186,15051,13797,14255,16352,9548,6856,7572,10959,8856,10544,16750,6942,16615,8141,16304,12235,15515,12984,11305,6592,12460,14649,10107])]
private def n1_12 : LNR := [(292852,[9062,11439,14696,11917,9315,10049,12339,11739,9762,11865,12917,9795,13747,13935,11241,11853,9541,9180,11192,9611,10393,11525,9673,12015,11419,12632]),(295239,[11595,6461,1579,10525,10231,7830,14439,8264,14411,15593,12335,13650,13386,12817,16754,13481,7627,9969,14469,11639,9288,13018,13830,12579,6119,13350])]
private def n1_13 : LNR := [(288968,[9682,11853,14232,13115,9348,9973,10932,9986,9839,13099,10687,11287,11034,11161,12095,10485,10180,8160,12925,11561,12336,12297,7643,12072,11055,11931])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 67108864 11451 3409260426 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 67108864 11451 3409260426 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 67108864 11451 3409260426 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,3,5,7,9,10,11,12,13,14,15,16,20]
private def cSh2 : LNN := [[11,0,1,2,4,6,7,8,9,10,11,7,11,2],[0,11,1,6,3,5,11,7,8,9,10,8,7,3],[1,1,11,4,6,3,9,10,11,7,8,10,9,5],[2,6,4,11,1,0,2,3,4,5,6,7,8,7],[4,3,6,1,11,1,5,6,2,3,4,10,11,9],[6,5,3,0,1,11,3,4,5,6,2,8,9,11],[7,11,9,2,5,3,11,0,1,1,0,2,3,7],[8,7,10,3,6,4,0,11,0,1,1,6,2,11],[9,8,11,4,2,5,1,0,11,0,1,5,6,10],[10,9,7,5,3,6,1,1,0,11,0,4,5,9],[11,10,8,6,4,2,0,1,1,0,11,3,4,8],[7,8,10,7,10,8,2,6,5,4,3,11,0,2],[11,7,9,8,11,9,3,2,6,5,4,0,11,6],[2,3,5,7,9,11,7,11,10,9,8,2,6,11]]
private def cU2 : LU1 := [[(1,8,9,20000),(1,9,10,20000),(1,6,10,20000),(1,6,10,20000),(1,9,10,20000),(1,8,9,20000),(4,8,13,20000),(4,8,13,20000),(4,9,11,20000),(4,10,12,20000),(4,10,12,20000),(4,9,11,20000),(2,9,11,20000),(2,9,11,20000),(7,10,13,20000),(7,10,13,20000),(1,8,9,20000),(1,8,9,20000),(4,8,13,20000),(8,9,13,20000),(8,9,13,20000),(4,8,13,20000),(1,9,10,20000),(1,9,10,20000),(4,9,11,20000),(2,9,11,20000),(8,9,13,20000),(2,9,11,20000),(8,9,13,20000),(4,9,11,20000),(1,6,10,20000),(1,6,10,20000),(4,10,12,20000),(7,10,13,20000),(7,10,13,20000),(4,10,12,20000)],[(4,10,11,20000),(4,10,11,20000),(5,8,11,20000),(5,8,11,20000),(5,8,11,20000),(5,8,11,20000),(4,10,11,20000),(4,10,11,20000)],[(3,9,11,20000),(3,10,12,20000),(3,9,11,20000),(3,10,12,20000),(3,9,13,20000),(8,11,13,20000),(5,8,13,20000),(3,9,13,20000),(5,8,13,20000),(8,11,13,20000),(4,7,11,20000),(4,7,11,20000),(3,9,11,20000),(3,9,13,20000),(3,9,13,20000),(3,9,11,20000),(3,10,12,20000),(3,10,12,20000),(8,11,13,20000),(4,7,11,20000),(7,8,13,20000),(7,8,13,20000),(4,7,11,20000),(8,11,13,20000),(5,8,13,20000),(7,8,13,20000),(7,8,13,20000),(5,8,13,20000)],[(8,9,11,20000),(8,9,11,20000),(8,9,11,20000),(8,9,11,20000)],[(6,8,11,20000),(8,11,13,20000),(8,11,13,20000),(6,8,11,20000),(6,8,11,20000),(6,8,11,20000),(8,11,13,20000),(8,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(318856,[7302,9781,8651,10568,9345,12284,10946,10881,8621,7195,10535,8685,10809,11854,8885,10343,11577,9416,9931,12023,9789,8789,12000,11315,10590,11229,9489,10115,9557,9463,10076,6812]),(324200,[10825,11614,6275,5927,13114,8539,9795,4028,12050,7825,7803,8635,9615,12519,12952,16486,5818,11175,13874,14432,3046,7666,5092,8803,12307,10491,14264,11249,11048,16076,11496,9361]),(281741,[8351,8431,10055,12843,10386,9347,7967,11891,11797,7713,8831,11098,10768,4926,12755,6608,5140,6415,7537,8462,7306,6760,9976,8800,8923,0,10718,15400,8934,11844,5132,6627]),(347885,[11700,11391,18318,6910,4107,7786,11087,13869,4605,10932,14379,7528,12196,11976,15742,10523,6661,6536,13854,13683,12513,11049,11172,7685,12191,10859,11923,12010,12873,6266,13312,12249]),(302407,[6911,8638,10092,7689,4298,10016,11623,6409,14288,8486,5564,13634,2950,9070,13182,3904,11321,10596,11690,11243,13584,7154,6434,14909,6094,11989,14154,5424,15197,6820,7966,11078]),(319454,[10966,11410,5736,10691,8544,10073,15200,6541,12838,17396,14956,6993,7449,10731,6127,10682,8188,8467,4412,11405,14361,10751,10811,4941,8940,11025,13288,10012,11138,8910,7577,8895]),(331415,[8905,7450,8530,6712,10526,14660,8376,11104,8863,13347,8304,13053,10646,5123,4826,10405,9949,10287,12820,12612,11066,17663,12587,9530,8942,5552,6752,7133,17159,13110,15840,9583]),(321388,[6547,10510,7181,4179,9720,7825,8661,7090,10848,7530,15202,9706,16821,11266,12924,7976,14538,14137,5146,5836,11666,13018,7957,11361,9043,8088,8046,12290,7505,11766,12621,14384]),(300931,[15254,13163,10519,7143,9880,8925,12468,15560,8826,8396,3479,11600,4696,13519,11963,12406,12618,10097,4288,7193,3260,11871,11186,7603,8094,8126,6487,7591,6075,6813,11492,10340]),(324304,[13007,8690,11490,11738,7450,5967,13202,7853,16038,10206,8861,6809,10933,13302,4070,7807,9135,13686,18237,3776,8992,13957,10447,13858,10933,9996,4799,14926,8041,7080,10934,8084]),(362483,[10761,13473,15457,12711,16710,12520,9746,16058,15616,8593,10581,9234,9905,10657,8127,17784,12936,7551,6970,8527,16861,9177,4557,14431,11473,10190,8201,9710,9286,13159,9586,11935]),(326308,[10102,8619,8238,11210,11139,13243,8205,13554,9236,11831,8529,12756,10839,6589,4311,7574,6925,6886,9277,10415,8156,11907,12645,8768,10300,11336,5156,5539,15480,14615,19106,13822]),(368833,[10480,16793,15911,14844,16345,16003,11283,11486,7920,11902,10214,12712,11315,9839,7112,13156,13745,10984,9545,8473,13505,8307,4164,13887,10510,10837,11706,12247,14000,8862,8987,11759]),(315638,[11429,14381,17433,9187,3241,8024,4134,8127,4898,12843,16071,9107,9608,8975,13136,10591,4997,9116,11484,11839,11936,6571,10766,10399,14275,9549,9999,6474,6637,8121,14335,7955])]
private def n2_1 : LNR := [(330039,[10419,11162,9397,9670,12579,12277,11011,9821,8585,10260,9052,8011,10159,7586,12454,9886,11539,9486,10058,10878,9184,9787,12418,12417,8999,10959,10729,10934,9568,7623,11602,11529]),(281134,[11283,5117,10181,11865,12217,7610,8277,15197,14494,9141,11338,6528,11470,4941,11381,8647,6853,6762,7370,7745,5635,5811,7894,6092,7953,3355,9302,12744,10133,8290,5318,10190]),(333430,[10443,14226,5124,12772,11573,11044,16261,11445,10160,14796,18233,8884,5513,10883,8988,7600,7356,10804,7035,11675,13215,12575,10683,6624,7845,9897,13119,8700,7102,12090,9261,7504]),(360880,[16592,8686,12990,10296,13735,12223,6058,12781,13890,10337,7921,12648,15964,13883,13042,5323,10465,14530,11667,14328,12203,11931,15287,5780,10058,11521,11365,7471,10112,11273,7176,9344]),(322840,[7925,6600,11551,12587,10118,3729,9174,9710,6013,8594,10982,12543,7125,8755,9728,15373,10557,5690,13533,8416,9752,13197,15504,12057,8011,14379,10974,10309,8453,14625,3245,13631]),(364029,[9192,13116,17898,12909,15883,14015,12364,12798,11347,8277,10108,10538,10276,13931,4781,14707,11445,9052,7361,9067,15029,8008,6400,14413,12614,8425,11019,11609,11805,12204,10151,13287]),(319151,[8566,8830,5984,9590,9789,11658,5611,12284,9182,13090,6582,11773,9645,6144,4961,11278,8096,10274,7725,9977,11930,13677,13018,6504,9386,8385,7074,8309,17079,13337,18812,10601]),(322243,[7132,9888,7439,5991,8081,7477,9314,8979,9701,7334,14889,14971,17374,10053,7754,7643,10387,14486,7119,8062,8598,15435,6576,10986,11999,12466,8181,14800,7114,4708,10284,17022]),(309512,[14286,13101,9327,10523,6287,9061,13681,13810,5782,9344,3461,11683,7788,12800,13354,14069,15738,11250,4982,8578,5874,12109,5703,7881,10508,10430,5573,8513,9549,9512,6847,8108]),(325555,[12719,8415,10545,11038,8222,8894,13062,7596,15231,13368,9152,7008,9943,11417,5318,9235,8549,12050,18016,6166,9819,12777,10400,16979,10322,8495,4552,12249,8163,7935,13187,4733]),(299311,[6064,13162,6504,5048,14466,6445,6122,5806,7627,7970,15958,12004,15593,13883,6610,6263,11503,11041,6652,3576,8558,10518,10433,10630,13284,10891,7916,8686,9849,5813,9141,11295]),(323972,[5970,10762,5891,13696,7020,14714,5392,13845,10286,9902,7181,13017,11986,7801,5293,10867,10837,7117,12980,11260,10700,15333,11412,6495,7543,6911,9253,8498,13644,11114,16936,10316]),(335120,[17766,6080,12644,8578,14633,11315,8553,9899,10467,6634,9069,11469,13221,10249,9924,4824,11703,15065,12450,10843,13543,11301,11682,5090,8664,13866,12695,5561,7188,12620,9752,7772])]
private def n2_2 : LNR := [(323238,[9827,10751,9026,8927,9394,13650,10731,10799,9536,7699,9413,7785,11064,7123,10044,11754,11659,10685,10831,10287,10334,11284,10422,11700,10967,11305,10998,10371,8697,8720,7695,9760]),(307030,[5951,8900,7728,5528,7995,7739,11523,13497,12498,8615,7228,12919,5290,11771,11121,6416,9557,13040,10052,9667,13625,2514,9836,14785,9914,11589,11574,4687,16721,7493,7246,10011]),(325402,[5572,13148,8689,7941,11080,11157,17927,10558,13283,18314,13647,8494,7553,11812,8004,10016,4463,10140,7002,9755,11544,14246,9062,4665,8209,13262,13899,9422,6476,11530,7192,7340]),(348684,[14500,4988,14594,12849,11488,12783,7832,8289,13772,10284,6115,15323,15693,12514,11902,4993,11532,10627,10003,12607,13134,10852,14786,6652,12380,14378,12869,8006,6693,10414,8567,7265]),(307271,[13001,12431,10038,8998,7748,6928,15994,12382,4227,9742,2191,11373,6831,13287,12200,9983,16348,12943,7878,10497,4518,10226,7599,6055,10647,8032,7085,9622,7764,10179,11009,9515]),(331824,[15121,10560,8840,13339,6964,5685,12269,9948,14661,12766,9594,4017,11878,12412,6459,6950,11182,7516,18998,5833,9606,12781,9336,15677,7909,10055,8089,12681,9355,10083,12693,8567]),(376765,[12107,16679,18192,13225,16521,11705,9844,11117,12068,10831,12520,11756,9672,10251,6506,14131,14673,9972,8850,11999,17405,10237,5490,14514,11046,6066,8581,12959,13284,13145,10635,10784]),(320783,[7075,9994,8861,10393,8477,14888,8366,12302,8747,10364,7022,12482,11288,6445,1383,9449,7970,6487,11744,10184,8600,14786,12504,6724,10433,8626,9149,5758,15250,14895,17239,12898]),(306813,[8112,11991,4904,5155,10845,3634,8012,4535,9784,5470,15302,10501,17068,10537,9337,7219,14281,11450,3605,7853,13562,13269,10148,9264,8905,9810,7580,10585,10782,7080,12867,13366]),(318656,[10339,11387,7872,16507,6913,7602,10187,7472,13224,10354,7004,4090,7020,13312,7565,7077,6441,12618,15756,7139,9983,10903,11339,14266,12257,10247,5037,16126,8189,8647,12406,9377]),(312495,[13456,11098,12413,12911,7134,8228,11953,13205,7086,7781,7520,8910,6472,14589,12628,10279,14649,13177,3751,13627,3577,13997,7271,11064,6781,9981,6738,4759,8346,10858,10940,7316]),(316737,[9324,5310,9188,11484,13867,6729,7255,5853,2334,10302,11980,13016,5813,12176,8641,14709,7213,8179,12704,7593,8070,11497,14606,14423,8464,12347,11191,10451,9530,14376,2502,15610])]
private def n2_3 : LNR := [(328013,[10647,10392,9837,10684,10166,11553,11927,8133,10486,9115,11166,8816,10213,6351,11449,10310,11818,11063,10494,12052,9003,8321,12781,11503,9196,10615,7517,10625,10279,9555,10530,11416]),(269993,[10134,6327,9739,12065,12530,6720,6104,11359,8343,12391,9815,5478,12387,4118,8544,7508,7895,7300,5583,8500,8425,5706,8657,7934,11139,3115,9836,11150,14180,7985,4092,4934]),(338291,[10368,9366,6001,8318,14209,8785,7501,8826,14931,7558,10862,7861,7802,11019,14290,15718,8814,11674,13928,10747,4218,10290,6313,7413,14293,13840,14108,11380,12686,12333,13754,9085]),(325750,[11727,10651,14577,9761,4002,8918,8282,10658,5139,13945,12822,11157,11224,11109,13031,12925,3183,6772,10385,13577,14183,6794,10094,8648,13551,11360,7818,10062,8201,5897,14301,10996]),(339087,[15857,8930,12403,8990,13351,13748,8549,8898,10305,8886,7525,13397,16273,10505,8141,6376,10751,15273,13170,11936,12956,9657,12031,5452,13217,12183,11675,6281,6487,11866,6483,7535]),(311674,[4223,9817,9409,7023,8650,13023,8039,12111,12748,11669,8773,13233,6176,9102,13351,6156,11315,12503,13588,8723,12056,7839,5720,12890,5373,14716,12880,4223,15003,4121,6568,10653]),(311373,[7210,5249,9145,10638,12282,7121,6865,8549,3656,9545,9745,11315,4240,11233,8970,13191,7022,8894,12792,10170,10188,14876,13887,14300,9241,12450,9137,12139,6974,13230,2961,14158]),(334023,[8928,10770,8478,15403,9918,11782,16652,8143,11281,13639,14727,7596,7485,14779,9287,8872,7138,12442,4277,16107,10491,14432,9815,8879,7075,8052,14717,8058,8117,8762,9958,7963]),(321328,[7423,13480,8167,10479,6023,12698,7066,11174,10540,10757,7141,11599,11858,5668,4231,10486,9343,7750,11765,11213,8902,14796,11394,9970,9761,6004,10741,3459,11970,16712,17698,11060]),(310263,[6963,10186,6199,6432,11119,4216,9166,5051,9410,6713,14307,11850,16127,11200,11096,6490,14510,11952,5869,6413,12618,14400,6253,9294,10469,9259,8021,11922,9107,8006,12874,12771]),(317498,[4902,8689,8152,12958,6342,14225,7844,13126,9829,7679,7763,12086,9805,8742,4714,9119,9695,8041,10856,11165,9612,13838,11821,5375,11164,7063,7067,7381,14018,15442,16122,12863])]
private def n2_4 : LNR := [(334253,[9434,11727,9728,10161,12606,8541,11213,10319,11084,10355,9488,8907,9190,8028,13337,10395,12215,9343,11702,8579,11027,9200,11851,9295,12833,11139,9975,11157,9821,9042,11608,10953]),(287499,[11270,5406,10848,12743,12516,9562,10569,10601,13461,9986,9598,9472,12400,3431,11438,6781,5458,4546,3462,8502,3952,7446,8054,13185,11870,3464,11077,8994,7442,10717,7015,12233]),(334187,[10400,3593,8211,14545,8943,5710,7071,10888,4856,13477,11697,13756,7713,10426,9458,13861,14135,8385,12382,9542,10127,11725,12239,14195,8771,12095,15214,9885,6606,13146,6092,15043]),(325617,[6952,14083,8551,14014,10688,9333,15610,8712,11941,10917,15112,2957,5796,14338,6264,8730,2792,13661,8395,12796,11872,14399,12226,5536,11132,10138,12145,9364,9853,8236,7377,11697]),(328006,[13092,10634,14727,9147,3021,14656,9505,7969,3510,10431,14891,9731,11619,11192,15732,13298,5036,6977,14418,10505,14942,9350,10341,9357,13394,5254,9599,7853,8091,8073,13040,8621]),(355679,[15055,7944,12007,14124,14258,11058,7536,11375,11539,11518,7447,14747,16733,10408,13662,5113,6614,12760,9767,13694,12801,11526,12561,7804,8643,17515,9441,9872,9856,12250,9378,6673]),(299525,[4923,13502,8953,8781,10449,10251,10039,10870,9046,7118,8694,13852,8587,10949,7267,6153,10562,12149,12699,8696,10217,3408,8931,14155,7566,11236,13581,2765,14902,2264,7763,9197]),(317619,[13229,7369,10313,11281,6935,6211,12900,8876,14781,11102,7226,3526,12800,13930,5115,8499,10269,10681,16574,6334,7739,10800,10588,17710,8363,9362,5301,13409,8719,9548,12464,5665]),(361036,[10397,13710,16394,9099,14343,15034,9635,13091,11962,10990,12969,11686,9280,13132,7313,14148,13696,9619,7419,8241,14337,7445,4366,12524,11038,11167,7254,11375,12776,16201,7831,12564]),(292058,[14907,13166,9194,9008,8527,10391,9381,12913,6546,10235,4163,12469,3305,12279,11102,13676,12052,10836,4469,8455,5886,11176,10033,6174,6879,9708,3701,10250,7641,6301,8894,8341])]
private def n2_5 : LNR := [(329329,[8255,11271,9224,10735,10070,11847,11944,9340,8970,8826,10286,9678,11285,9113,10032,10992,11492,10379,9922,12929,9028,7209,13144,11536,12000,10747,8516,11677,10664,8665,10018,9535]),(332390,[17278,10101,13164,12876,10767,13483,7212,5736,11971,7986,9132,14318,15784,9215,10280,5964,9671,16034,11175,11676,10443,8858,13450,5152,7382,11639,11458,6314,7672,11713,6845,7641]),(311444,[4924,10770,8865,7433,9715,11171,12044,10890,12055,10052,5420,13477,6555,9732,14439,4652,8239,10645,12510,7900,13917,6581,7682,13251,6144,13981,11784,6489,15280,6751,7098,10998]),(301353,[7743,7994,6374,10742,13431,4613,5834,9650,2761,9830,11796,9686,9397,12749,6997,12715,12432,4579,14722,6643,10136,10731,14112,9885,10194,11633,10856,7183,9218,12104,2697,11916]),(336695,[8756,13305,5294,14103,5403,10768,14278,9038,15508,17809,16541,8391,7515,13778,9256,12465,9671,10329,6261,12474,12222,11169,11497,7005,9115,8810,15522,6726,7126,8429,7523,10608]),(323860,[13304,9822,15895,5449,6773,11576,10143,13791,3981,10311,16359,5061,9577,10312,13636,8494,5627,7202,14731,12431,12868,10258,8830,6811,12384,11494,6932,8110,9509,6970,12585,12634]),(311472,[7078,9898,5879,4999,9769,7476,8499,9801,8950,6113,13933,13453,17144,10836,7458,8731,10622,14098,6789,7964,10988,14251,4686,10243,8737,12280,8318,15023,6238,5317,11370,14531]),(309939,[14795,14745,10822,8388,8038,7460,10203,13146,6816,10944,3208,12974,2772,13737,11677,9464,13599,12032,5770,10387,4342,12185,10052,8766,12165,7697,7548,11815,6382,9652,10151,8207]),(360232,[9215,15526,19707,11139,14282,10663,9760,10091,12359,9611,8917,8643,12332,11584,8141,15656,15766,8529,8132,10434,14516,11357,5575,13310,9432,7542,10723,10937,13024,13721,8403,11205])]
private def n2_6 : LNR := [(323090,[8431,10944,10683,8079,10049,10942,10412,10230,11947,8580,10276,8501,9620,7499,11331,11457,12411,9055,10560,11003,9968,8246,13762,10287,8946,10494,8833,10866,7902,10351,10417,11008]),(332098,[11935,6756,8934,9204,13093,8743,8385,4842,14151,7030,10154,9921,7240,10527,13982,16550,9085,9776,10713,9556,5027,9403,5871,8748,14260,14980,14853,11637,12662,11012,15280,7788]),(289442,[8858,4589,11803,12631,10832,8443,12640,13191,10861,11244,9919,7003,14494,2563,10504,8094,6709,7678,5418,7823,4309,6910,7089,13089,12864,7637,10309,10612,10319,10114,6036,4857]),(291685,[9963,6790,13144,8360,9684,7679,8057,12169,11097,13555,9702,6508,12350,4437,9328,5784,8914,7228,5913,9713,5884,8250,7166,11859,13795,4488,12679,12617,9988,13975,4401,6208]),(323097,[10789,9782,5218,7682,11970,9336,6558,6675,13669,7251,9346,9545,10226,13038,11136,17790,6388,7379,12785,13819,4715,7314,5176,7273,12004,12956,15282,13798,12508,11440,12063,8186]),(312783,[9577,8298,14165,11151,4899,12397,9095,9214,4626,9992,13563,8583,11527,13863,16162,11358,4869,5279,14431,11440,14856,7740,8300,6197,11877,5329,7187,7448,8003,7001,13170,11186]),(344992,[18931,10581,10044,11147,12265,11167,10136,9758,11502,6772,6805,13275,17478,8651,10823,8589,8227,14328,11323,12491,14493,10501,13158,6038,8837,12607,10845,7916,8864,11990,6108,9342]),(334195,[4107,10765,8623,10932,8850,16521,8614,14594,7728,9060,6958,13323,10187,5802,8620,8942,7503,10159,12707,9065,8947,18898,12050,9114,11892,8868,9816,9144,13578,13378,15965,9485])]
private def n2_7 : LNR := [(323339,[10133,8433,8705,10562,9657,12113,9934,10232,9838,9633,11845,8078,8742,8909,10306,9350,12916,10121,10042,13256,9576,6815,12425,10856,9900,11377,8415,11006,9688,9433,10409,10634]),(337521,[13241,7410,9530,7893,12926,10755,8837,3599,9982,8411,12011,10814,8014,14641,11690,13256,6547,10275,10609,10718,3630,8302,7058,11829,10922,12436,15861,13846,15313,14184,14214,8767]),(297263,[9662,9559,11433,15294,12939,6736,7794,11659,10463,12524,10515,7065,14185,3205,12579,7237,7403,8790,7124,7432,4572,5453,8508,8181,9783,3263,11546,11863,12135,12104,5947,10310]),(287499,[9919,10474,13818,12404,7698,6545,5482,10383,9718,12818,11967,8202,10761,2197,10911,6627,7879,10078,5174,9143,4057,8111,8134,12099,12535,4456,11580,10056,10604,12380,5440,5849]),(312666,[7219,12622,8121,6866,10456,12594,16378,8761,13473,16659,12942,5905,6526,10679,5756,10489,5389,10016,4941,11984,11890,12703,11154,5405,8699,12083,13913,9216,6110,10547,6976,6194]),(328825,[7987,9885,13988,8483,7200,11892,9212,10714,6033,12687,11860,10664,13111,13393,16136,13860,4095,7092,13429,11183,13298,7745,10750,10317,14128,7908,7218,7260,5874,6737,14550,10136]),(354519,[9775,14404,14988,14022,16046,11935,10763,13995,13054,7316,11010,13662,7853,9618,6290,14341,12018,8298,8289,11422,16481,7861,2430,13944,10735,10199,7655,13514,10252,10989,10321,11039])]
private def n2_8 : LNR := [(322715,[9010,8025,10385,8742,8559,10048,9560,9822,11008,10753,9067,9824,10083,10651,9901,9368,13479,10398,9949,12415,10596,6820,12594,8860,10333,8089,10774,12862,9849,9922,10260,10709]),(323217,[12087,12499,7733,6003,10885,5810,4710,4734,13382,6510,9485,10056,8155,10805,11956,15996,5930,10956,10886,14798,5986,8114,5714,9200,12088,12728,15155,10792,13274,12621,14755,9414]),(276624,[7125,6854,11779,11864,12126,5722,10806,11150,9180,12234,10275,8093,10146,1794,13668,7349,7992,9913,8264,6971,5191,8210,3499,6741,11828,4477,8095,10730,9174,11755,6773,6846]),(327106,[10276,5213,9957,11997,13118,4699,8333,10091,3294,13074,8491,13257,7001,8710,9774,15292,9437,8013,12753,8562,11172,12150,15662,14025,7258,12808,11677,9652,7223,13256,3132,17749]),(325189,[8194,12325,6805,13317,10086,11545,15469,7439,16018,15327,14935,11343,6915,11646,5710,13486,6737,9409,4899,10306,12241,10482,13246,6094,8928,10637,12851,8113,6241,7371,10539,6535]),(318949,[13976,9928,9965,13740,4996,7765,12048,7025,15016,9197,5103,3832,10588,13923,6474,5472,9362,8380,16059,6915,10790,13131,10304,16384,9340,12093,6536,13552,9097,9699,11275,6984])]
private def n2_9 : LNR := [(318917,[11603,8916,8101,8118,11921,12467,10010,9230,12143,9860,9960,9682,9023,8532,11050,9772,12157,7963,9900,9300,10309,8213,11236,8876,10732,10608,8376,10976,7552,9552,10744,12035]),(337654,[10888,8287,4408,8529,15593,7775,9632,6284,9564,9028,8125,7439,11280,12924,14615,16661,7703,12425,14488,13999,6262,7889,5929,10438,10281,11155,15664,11215,13779,12356,13582,9457]),(305655,[5031,10304,9184,5226,8549,10414,13515,11642,12830,6761,6043,13615,5816,9838,13767,3574,7768,10400,12545,11505,14318,5422,10358,15163,5187,8852,10789,6120,16495,7110,6491,11023]),(307958,[9037,3867,9384,14046,9899,5446,8179,10514,2945,7808,11220,12306,6000,7632,6082,14901,10336,9724,10836,7033,11234,9856,14094,14332,7838,13592,12349,8881,5693,11757,8210,12927]),(321607,[13196,13770,12702,8741,7980,9413,12410,16192,8559,8691,5886,12140,4090,16158,11440,9900,13686,12535,5439,8010,878,11224,13573,8960,12125,8542,9658,8436,8675,9466,10484,8648])]
private def n2_10 : LNR := [(331665,[10357,9893,10545,12635,8999,12931,10501,8587,10973,10188,10512,9332,9808,9940,11890,9967,12547,10135,10217,8618,9185,7244,12014,9093,9411,9231,10020,12454,11125,9379,11115,12819]),(359339,[13944,10500,14693,11461,13654,13510,6865,10136,12786,11431,7722,12887,15589,11505,13634,4753,11236,15394,14453,11964,10345,14833,12478,6480,11964,12204,11714,8369,8686,11629,4219,8301]),(300851,[6167,8506,7494,6909,5265,9626,12209,9954,12574,7086,7982,14555,5315,11401,11512,4942,9155,10048,11207,10247,14361,4430,8241,12936,10090,11636,12139,4484,16278,7988,6170,9944]),(322496,[6942,10541,4726,3132,8974,9130,7110,9248,10245,9481,14877,12909,16814,12731,9516,6542,13374,11686,5394,8711,12414,11460,8399,12769,11258,9716,7351,16378,7460,9977,11762,11469])]
private def n2_11 : LNR := [(335142,[9805,10187,10148,11909,8493,12768,10991,10620,10126,7271,13167,8875,10441,9273,11485,11883,11553,10657,9638,7913,9773,10171,11984,10533,9157,12211,11015,10709,12107,10960,9812,9507]),(331176,[11042,10132,6634,6809,14443,9196,8739,5920,10068,8979,10742,11224,7619,9427,12293,14780,9647,12016,15214,13964,4358,7373,5045,6203,9671,10543,17411,15505,11177,11216,14995,8791]),(340724,[13628,5777,15343,8450,5433,10077,11243,9207,6151,15214,17022,12769,10044,10541,12301,12762,9525,8340,12963,11714,15809,9497,9721,9776,16112,6297,8234,8934,12217,5045,12951,7627])]
private def n2_12 : LNR := [(325853,[9029,10267,10874,10614,10355,11557,9513,8959,11282,9143,9631,6940,9263,8935,11910,8796,13784,8098,10466,11425,10850,9265,12782,10011,10421,12059,9686,11656,8989,9493,10189,9611]),(319835,[7971,11605,7676,8370,9088,11508,17766,8968,10724,15085,12084,3020,8620,11956,6654,11944,5936,11281,4655,12761,13560,12857,10793,5714,6143,9884,15768,9575,7260,10210,7853,12546])]
private def n2_13 : LNR := [(335552,[10214,11085,9392,11081,11652,9911,12664,9758,9960,10646,9916,10246,11779,8625,12509,10689,10824,9998,10407,9741,9983,7037,13467,10933,7883,10443,9160,10242,10947,10039,13038,11283])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 67108864 10108 3269493248 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 67108864 10108 3269493248 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 67108864 10108 3269493248 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,2,4,5,6,8,10,11,12,13,14,15,16,20]
private def cSh3 : LNN := [[11,1,0,2,3,5,7,8,9,10,11,7,11,2],[1,11,1,5,6,3,10,11,7,8,9,9,8,4],[0,1,11,3,4,6,8,9,10,11,7,11,10,6],[2,5,3,11,0,1,2,3,4,5,6,7,8,7],[3,6,4,0,11,1,6,2,3,4,5,11,7,8],[5,3,6,1,1,11,4,5,6,2,3,9,10,10],[7,10,8,2,6,4,11,0,1,1,0,2,3,7],[8,11,9,3,2,5,0,11,0,1,1,6,2,11],[9,7,10,4,3,6,1,0,11,0,1,5,6,10],[10,8,11,5,4,2,1,1,0,11,0,4,5,9],[11,9,7,6,5,3,0,1,1,0,11,3,4,8],[7,9,11,7,11,9,2,6,5,4,3,11,0,2],[11,8,10,8,7,10,3,2,6,5,4,0,11,6],[2,4,6,7,8,10,7,11,10,9,8,2,6,11]]
private def cU3 : LU1 := [[(2,6,7,20000),(2,7,8,20000),(2,8,9,20000),(2,8,9,20000),(2,7,8,20000),(2,6,7,20000),(5,9,13,20000),(5,9,13,20000),(4,10,11,20000),(4,10,11,20000),(5,8,11,20000),(5,9,12,20000),(5,9,12,20000),(5,8,11,20000),(1,8,11,20000),(1,8,11,20000),(2,6,7,20000),(2,6,7,20000),(2,7,8,20000),(2,7,8,20000),(5,8,11,20000),(1,8,11,20000),(8,9,13,20000),(1,8,11,20000),(8,9,13,20000),(5,8,11,20000),(2,8,9,20000),(2,8,9,20000),(5,9,13,20000),(5,9,12,20000),(8,9,13,20000),(2,9,12,20000),(2,9,12,20000),(8,9,13,20000),(5,9,13,20000),(5,9,12,20000),(4,10,11,20000),(2,9,12,20000),(2,9,12,20000),(4,10,11,20000)],[(5,10,11,20000),(5,6,12,20000),(5,6,12,20000),(5,10,11,20000),(9,11,13,20000),(5,6,13,20000),(5,6,13,20000),(9,11,13,20000),(3,8,11,20000),(3,9,12,20000),(3,8,11,20000),(3,9,12,20000),(3,8,11,20000),(6,8,13,20000),(6,8,13,20000),(3,8,11,20000),(3,9,12,20000),(9,10,13,20000),(2,6,12,20000),(2,6,12,20000),(9,10,13,20000),(3,9,12,20000),(5,10,11,20000),(9,11,13,20000),(9,10,13,20000),(9,10,13,20000),(9,11,13,20000),(5,10,11,20000),(5,6,12,20000),(5,6,13,20000),(6,8,13,20000),(2,6,12,20000),(6,8,13,20000),(2,6,12,20000),(5,6,13,20000),(5,6,12,20000)],[(3,6,12,20000),(3,6,12,20000),(4,9,11,20000),(4,9,11,20000),(5,7,11,20000),(5,7,11,20000),(3,6,12,20000),(3,6,12,20000),(5,7,11,20000),(5,7,11,20000),(4,9,11,20000),(4,9,11,20000)],[],[],[(6,9,11,20000),(9,11,13,20000),(9,11,13,20000),(6,9,11,20000),(6,9,11,20000),(6,9,11,20000),(9,11,13,20000),(9,11,13,20000)],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(285305,[10207,10930,8036,11701,11013,13814,12945,10624,9565,11826,10275,8889,10869,12498,8877,11768,11628,9012,10514,11728,12439,13654,10572,12823,10665,8433]),(248227,[9037,10476,6916,12839,16108,7386,4808,7053,11085,6626,9438,9086,11252,13201,8812,8131,10261,14203,14509,5475,13320,6002,7260,11223,7447,6273]),(280760,[8574,12159,11490,9365,6480,10444,14376,8458,12616,2291,17648,11336,16702,7832,12819,17409,13642,9199,11530,9002,5882,13215,5808,8429,15331,8723]),(319412,[12074,17314,9816,11309,8383,10677,11293,10683,11605,14734,8495,12250,5880,14053,10747,12669,15824,16946,14271,13023,17120,7660,6288,10720,18056,17522]),(277084,[5111,11662,14436,12690,10744,13375,13152,15641,15404,13440,12395,9760,10380,6823,12553,7201,5418,9411,11045,15607,10279,3005,7511,13364,11140,5537]),(262184,[10580,5767,16669,10085,5855,6112,5763,10555,6191,4817,7954,6773,4506,14252,16754,11584,9063,10742,11273,16769,11342,16601,11023,11074,12003,8077]),(274889,[8614,12576,10982,7880,13704,13726,10964,12635,7681,8636,17623,11569,6125,10904,9752,9554,13581,17705,0,10025,10621,8468,16385,8670,7309,9200]),(331028,[15238,11885,20019,15930,13164,12350,11414,14509,9284,9489,13138,12920,16795,13573,7938,11515,8304,12074,14565,8076,11793,14679,12453,15268,9489,15166]),(288024,[13046,10463,10329,11322,12268,11583,10189,11518,9114,10534,9621,20397,11963,6011,17464,5688,18393,3754,10901,11323,15575,11612,10689,9217,5306,9744]),(280978,[10657,12292,7979,15133,17391,11382,2428,11510,8963,18028,10629,7348,11315,5772,14007,19023,8285,9368,7647,12286,4205,13102,9667,7747,9813,15001]),(256067,[10788,9041,10209,6268,4867,11077,11275,5812,12085,13779,11438,13638,11715,9322,2611,8483,4432,9032,15480,14020,12791,11792,14051,2447,6253,13361]),(285171,[10005,12030,13561,8898,13396,10614,11345,12809,10846,11258,11221,13958,8342,9165,7706,9590,11104,18088,752,8589,14760,14149,15236,6336,14011,7402]),(264111,[9368,10660,8008,4581,6035,11616,12460,9096,7440,15434,13529,12917,12614,13832,10643,9245,4289,11201,15561,9796,9690,11940,10464,3631,6573,13488]),(315020,[10080,11410,10319,9883,8517,15119,11051,10766,11257,11987,7573,11097,7101,11469,11707,15737,17877,17282,17018,12495,15052,5824,12295,10955,14125,17024])]
private def n3_1 : LNR := [(287919,[10457,9085,8974,13586,12810,13712,13621,10856,11206,12334,9986,9907,8852,11484,10400,11483,12186,9810,11547,11560,10407,13154,11538,10689,10350,7925]),(259220,[7861,10206,5321,12467,13261,8546,5069,6852,12582,8764,9601,5834,17279,12885,10159,8256,10382,15462,13515,5261,17365,7982,9761,10419,8844,5286]),(264623,[11801,4819,17295,7788,9113,5513,7696,10551,8384,5863,8923,7888,3654,14341,17487,14342,9538,9624,8707,14756,14096,14383,8772,11718,9552,8019]),(269580,[14593,5046,4942,13336,8330,4258,14797,18233,9302,12246,11185,10624,9428,9739,10489,10782,8277,9065,8394,5567,10769,6727,13460,9293,16017,14681]),(286052,[3644,12724,12767,13727,11203,11865,11820,13455,13896,11818,12243,11779,15610,11392,13636,6803,5972,8392,8122,20547,8994,2041,10787,13186,12758,6871]),(275943,[10133,15143,8959,12850,15089,9788,1666,10981,11304,16595,8039,7150,10678,5246,11785,17862,9395,8871,9268,11647,4585,13265,11217,7035,10946,16446]),(251323,[9946,9930,11025,7081,3670,13068,11504,7131,6361,16183,14423,10933,10186,14340,8399,7300,6392,9532,14630,9801,8774,11458,8217,4980,3823,12236]),(282050,[6920,11438,13686,5272,13007,14654,10653,13265,9138,12014,14757,13426,8931,9352,7901,8898,13119,20605,529,8354,11001,12175,14719,7898,11893,8445]),(329861,[13005,13385,16286,17526,8764,15185,9475,17340,15907,4699,10895,14584,15712,15548,9047,12859,6652,11466,13227,8231,11636,16400,16090,14278,6210,15454]),(293180,[11102,12347,8223,10918,11799,8826,9407,13246,2834,10338,11957,18674,13262,3124,14159,5172,17766,8310,15114,13074,14822,14944,9342,13317,9739,11364]),(276881,[11716,8165,10030,6411,12738,14289,8118,11133,5815,9281,9842,17847,11618,5003,14095,7594,15841,2407,11133,9403,14826,10332,12904,14061,9738,12541]),(317230,[18222,13864,20039,14976,12156,14245,10718,16248,13248,8886,7835,12019,14941,16392,7684,11738,8608,11020,11550,7924,11718,11495,10648,12110,7129,11817]),(290196,[12375,15364,12435,7565,15019,6061,17863,3533,11429,10142,6810,8381,10448,11416,13454,6464,10027,11281,11321,10692,6809,13828,13961,15574,12270,15674])]
private def n3_2 : LNR := [(286429,[13956,10458,12222,13663,9314,11972,11225,8198,8993,13517,10345,11240,10616,9505,10494,10994,12618,12623,11642,10931,9247,10108,11334,11612,11447,8155]),(284950,[2092,10572,12646,12512,12769,13923,12573,13743,8619,13172,11138,8645,13550,9624,11859,10952,5983,7789,9786,17662,11066,2809,14012,15689,13765,8000]),(276872,[12544,14034,10246,7572,13897,11501,16798,6285,13232,8381,3639,7307,11094,11456,16205,3548,9809,11556,10373,10169,5964,12539,12897,10033,11691,14102]),(259151,[11610,5654,7835,13951,5871,3385,12108,17676,11622,12354,8758,10003,11743,9576,8612,9411,12899,9393,6996,6260,8304,6358,11352,10917,11101,15402]),(325882,[15448,11629,17895,15603,12878,15103,11417,18199,13476,6611,10289,12693,14217,14405,9161,12827,6499,12735,14188,7644,11713,15306,12364,14760,6399,12423]),(289851,[14376,12943,10210,8642,14091,11369,8925,13205,8515,9470,11229,20391,10562,8072,16086,6993,17109,4641,9997,12070,15792,7880,10733,9680,6728,10142]),(289098,[11725,15946,9424,11496,17995,7739,5169,11263,7436,16725,11753,6797,11584,5608,10678,17985,9028,8052,10195,11865,9213,13387,11519,10334,10435,15747]),(261429,[8593,12255,9124,7103,4173,11174,13937,10364,9065,17008,11343,15439,9412,11798,10937,8877,1462,11213,15478,7875,12920,14109,10898,1578,6224,9070]),(285327,[8644,15019,12871,9641,10968,13524,7883,13088,8342,10378,14314,11628,9345,15356,7331,6637,14281,13866,282,11561,10139,14255,14366,7816,14020,9772]),(274005,[9211,9394,10084,6210,9540,8975,14553,8296,11324,15835,9565,14930,13368,13922,3497,10351,8194,9060,16962,15018,10285,13936,11771,2579,6306,10839]),(279367,[10881,10459,8962,12802,18366,9933,3643,8310,10748,15221,13449,9079,9562,4991,11839,18084,7642,10136,7580,12773,6860,12499,9329,8789,10252,17178]),(257713,[11453,4460,6423,16191,5550,5368,14307,17177,12510,12445,10217,6675,8525,10345,8525,8234,13558,9176,6338,8932,8848,9988,9441,11173,6846,15008])]
private def n3_3 : LNR := [(282447,[15103,10790,7375,10707,9733,11968,10699,9950,12046,9514,11346,11744,10768,10161,11019,11607,9796,12157,10945,13471,9051,9930,11276,11892,11296,8103]),(276037,[8777,13970,13237,10360,6767,11026,15695,7451,13090,5933,14511,9880,12385,6453,9999,17621,15384,5524,11712,4871,8714,10784,10331,9407,13292,8863]),(278654,[8611,8620,7995,12182,16184,7420,4779,8340,15734,10941,13476,8623,12226,14835,7881,8221,11656,10384,16586,5278,13976,9603,14771,10498,13819,6015]),(328625,[9300,10844,10043,11053,9209,14978,11335,9432,13686,14917,10588,14368,8175,15632,12418,14557,16275,14947,12996,13189,14801,10931,8789,13151,15730,17281]),(267366,[5663,11058,15141,14603,11981,12073,11653,10599,11227,11556,10141,9751,10915,7930,8619,7668,5151,7297,9103,17380,11800,2143,7106,13078,13806,9924]),(290919,[11859,13167,9726,4571,15458,11718,16610,8364,12218,8711,7332,7441,12844,12753,14826,4507,8629,8342,10585,10801,9534,15655,13480,12164,14476,15148]),(264148,[14426,4956,17603,6379,8613,10658,7251,11047,6188,10738,4605,6799,8413,17316,14208,13723,12945,9144,10678,11751,12885,9905,9705,10399,8262,5551]),(262865,[11516,4237,5576,12531,7828,4697,14591,17054,10540,12431,11226,8485,12247,13994,8354,8661,13344,8811,6372,8888,7643,8166,9318,12503,8913,14939]),(267962,[8737,9904,15256,5702,11600,13646,8661,11214,8734,8986,12428,12444,9609,6980,6497,8184,12935,20585,2960,8813,9220,10561,13457,8343,12211,10295]),(318899,[13559,15582,16400,15502,11052,13060,10231,17609,13573,5277,11203,13268,14069,14166,8712,13525,4737,12656,13730,7953,12584,13977,12835,12955,7278,13406]),(280943,[10269,12776,15488,7207,9942,12127,8178,9636,11081,11271,16420,9998,9763,9426,4534,8253,14449,15858,1653,11501,11037,12075,16776,10374,10032,10819])]
private def n3_4 : LNR := [(284591,[15088,10400,8915,10499,9543,13320,11195,10059,9854,12834,10574,10459,11714,11625,9557,11722,11283,11384,10781,11745,9028,11067,10279,13235,10989,7442]),(260275,[9020,12487,8307,12060,15390,7896,6331,8421,9269,10096,12022,6656,9888,16160,9655,6241,12882,10878,16357,4249,14497,6820,9987,9139,10701,4866]),(263877,[11776,3631,7247,14371,7957,2442,14191,15546,9095,11833,9264,12631,11717,10677,7767,9402,11040,10693,7087,7838,9441,7120,9656,12752,13222,15481]),(314406,[7412,12936,7969,10316,7886,15088,10514,10986,14797,11267,7443,13477,6160,14178,11327,15249,16096,15769,15692,13578,13818,9369,9325,12889,13928,16937]),(271788,[4197,10738,16117,12790,10510,13138,11100,13521,11951,13426,7934,11830,11335,7899,10575,8111,6646,7678,11084,15892,8618,3175,8830,12767,15189,6737]),(295500,[14098,15068,10030,6727,17568,6158,19794,9610,11529,7503,5430,8387,12414,13134,11921,5574,9988,12803,13050,16906,6983,12742,12937,9569,11610,13967]),(267618,[10559,5096,14403,5612,8633,6213,7626,11313,9947,7726,6891,8180,7562,12419,16524,15968,8566,12169,9787,14280,14979,14052,10728,11019,10675,6691]),(265109,[8754,12324,9928,6070,3628,10746,10249,8996,10176,15169,13427,12872,12592,12725,6592,8783,3379,8261,15638,12120,12414,14205,11111,4494,7321,13135]),(288762,[6363,12336,14597,10100,11076,11806,11423,9736,9958,13807,14432,13590,8251,12927,8481,8821,14581,16018,928,9838,9697,13629,17166,9845,10506,8850]),(315925,[13616,11713,17037,16682,13842,14307,11789,14500,10254,7887,8582,12339,15600,14324,9069,12794,5875,11751,11285,6700,15603,13734,11501,13790,8113,13238])]
private def n3_5 : LNR := [(289963,[14764,11753,10668,11349,9456,10879,10680,8941,10183,12306,11179,13517,10769,11641,12070,12643,10870,12337,11488,10261,7947,9365,11844,13071,11306,8676]),(289214,[13444,14083,12064,7531,15752,9491,20522,5418,11483,9782,5932,6657,10486,9346,13432,5161,9022,10826,10927,10306,9705,13130,14159,12781,12651,15123]),(278145,[11879,3457,17238,4494,12258,4605,9880,12102,12451,10035,8426,9565,7350,13069,11561,15881,12092,10149,12749,17404,11544,14761,9336,10338,9303,6218]),(257551,[10372,3252,5848,13543,7601,4024,13064,14544,7896,11808,8552,11366,14086,11591,7792,10213,11287,9210,4987,6684,10830,8500,10117,11769,13890,14725]),(328842,[11508,11115,10627,9271,10326,15912,12105,12595,11613,15179,12750,9745,8729,13192,13049,12513,16314,19184,13939,13850,17487,7270,6565,10577,14692,18735]),(276250,[4020,11492,14869,11444,11281,14167,11094,14198,12118,12743,9830,12269,8823,9514,10012,7927,6027,5683,11803,15205,8985,4276,10485,16550,13249,8186]),(287191,[13597,9045,8969,12237,13598,11120,8265,11482,8479,8288,13383,19476,11334,4098,15559,4340,18002,5631,12126,13165,14001,13077,10097,9946,6482,11394]),(265076,[9953,13613,9708,10476,16177,13815,1929,9319,9493,15270,6744,8382,11878,7884,11542,15503,8665,7002,6995,8768,5080,14109,6249,9291,11661,15570]),(276124,[9710,14811,8025,11484,16342,10598,4498,11976,10648,16910,8646,6217,10768,6505,14683,17859,8893,9513,8270,9288,7382,12583,10701,7713,7444,14657])]
private def n3_6 : LNR := [(279744,[15368,10990,7184,10294,9239,12284,9928,9869,11765,9781,10740,11182,11379,10181,10176,11073,9098,11991,10867,13035,10266,10129,10921,11567,11939,8498]),(279078,[7442,14332,10344,11277,8538,11039,16670,8959,8625,4649,15755,8845,15869,10247,11937,17568,13755,9396,10615,8642,8126,11983,5695,7887,12655,8228]),(269076,[6493,11330,8266,14376,14886,6544,5381,7256,14265,8807,13390,8435,9785,12981,11134,6364,12723,13059,17335,4599,11104,8326,12423,11319,10727,7768]),(282538,[10344,9722,10819,11112,15645,7175,4577,8980,16439,11107,17554,7301,10888,14646,10147,5485,12546,9384,16300,5910,12601,10115,12712,8535,15641,6853]),(274226,[8040,13435,12695,10953,8409,11346,15099,7818,12755,3593,13173,10217,14897,9081,8427,16513,15185,6368,10929,8753,8030,12746,5058,8065,14073,8568]),(322529,[9511,11911,9544,7965,9587,16063,11538,10639,15291,17075,12050,11209,8778,14864,13182,13268,16275,15825,12899,11916,15568,9473,4590,13885,13012,16611]),(279479,[3881,9491,14919,14912,10149,14073,12056,13086,10567,13868,7539,10069,14209,7702,13808,8533,6395,10291,10869,15609,11168,1958,11611,12360,13461,6895]),(276426,[8033,15783,13520,7122,12159,10771,10236,13612,10204,10127,11832,14736,8049,9488,4554,8724,11489,17455,1885,9495,11542,11249,14957,8267,12439,8698])]
private def n3_7 : LNR := [(286001,[14491,10685,7961,12355,9186,12691,12091,10373,12080,11508,11127,10845,9996,9736,10204,11091,9321,10755,10552,11698,12059,12761,10813,13083,11177,7362]),(276239,[8805,14944,11737,10172,7683,9911,16468,8248,12714,4126,16395,10344,13190,8876,14149,17894,12659,7758,10105,6689,8813,10152,5938,7396,12180,8893]),(274079,[6820,6293,6477,12964,17857,7621,4335,4446,16038,9144,14509,11419,14015,14875,9722,7314,11009,12909,15148,6293,11247,11182,9212,12494,13096,7640]),(266933,[7111,11020,7124,9409,16389,7121,6180,8376,16304,9614,14291,7072,11868,12376,10298,8058,10312,11340,15084,3601,15287,8001,12360,12334,9455,6548]),(259888,[11575,3999,5555,15158,8480,3515,15053,15237,10553,11992,7830,10080,12130,10727,8599,10364,12056,10684,6414,7337,10840,5928,11050,10299,9241,15192]),(324064,[10245,13789,9522,9659,8770,13044,10492,11530,13131,13762,10094,12349,7007,12870,12100,14018,16632,17207,16271,13737,15015,10232,7172,12443,15699,17274]),(266175,[10366,7999,11110,9064,6221,12622,12447,7199,7955,15442,14718,11737,10607,11695,7948,8770,6207,10010,16116,11954,9757,11827,12660,1880,6868,12996])]
private def n3_8 : LNR := [(275135,[14510,10037,9045,9757,9071,12478,9300,7985,12323,11075,10087,11511,10835,9207,10367,11655,10206,11541,10167,10628,8562,10135,11281,13830,10545,8997]),(272618,[9439,11137,11604,11060,8686,13739,16121,9971,6460,3297,14800,8770,11209,6434,9655,18324,13732,8190,14425,6293,8564,8974,9672,7310,15564,9188]),(272821,[8342,9126,9566,11023,17900,7081,4876,8687,12375,9433,13964,9690,11270,15198,9148,7935,12136,13236,17578,4745,10010,9061,11063,10881,11544,6953]),(259676,[12643,6259,16527,8138,10107,4400,8180,10603,7728,7079,9795,7987,2202,13318,14283,13413,8333,10749,10103,15077,14508,12614,6689,12751,7587,8603]),(270257,[9266,4642,5888,12316,6126,4869,13706,19572,14226,12341,9001,9721,12113,12061,11036,9845,13271,10105,7556,7800,6130,10632,11166,12553,9639,14676]),(284338,[12032,16230,8940,15726,15297,10232,3540,12821,9305,15633,9200,7678,9082,7779,12629,16534,9655,8338,8908,12448,6954,13262,10018,6324,12080,13693])]
private def n3_9 : LNR := [(270574,[12961,12316,10871,8031,10254,10450,9209,11178,13048,9142,11448,12617,8426,9250,9947,10692,8859,10348,9720,10855,9805,8767,7948,12818,10658,10956]),(279693,[6994,13962,13237,11864,9664,9452,17493,5810,7493,5501,14426,12197,9816,10039,8939,20045,13804,4983,11359,7325,10299,12060,9515,10301,13611,9504]),(277860,[11190,15285,10980,8501,14063,10192,18559,4571,13057,11709,3649,6553,11956,10047,16534,3194,9883,11293,9313,7611,6406,13217,11705,13061,10175,15156]),(257895,[11893,7648,17312,9495,3725,4480,4097,7349,5479,6839,7506,4865,10033,12745,14150,11758,11126,12393,10684,16911,11376,13616,11477,12017,11009,7912]),(289508,[10055,10510,7952,10436,14726,11953,9340,11996,4593,8879,11304,20182,13904,4369,15873,5824,16637,6931,11301,13492,15342,13189,10720,12541,7052,10407])]
private def n3_10 : LNR := [(281211,[16108,11299,9678,10544,9104,11743,10112,8325,11014,12079,11927,11859,10545,10609,11681,10862,10178,10761,9823,10303,9518,9383,10438,12866,11978,8474]),(285676,[4185,12912,15184,14225,11152,10827,11809,12721,12189,13070,12611,10820,12381,10285,13412,8415,7487,9280,10096,20308,8829,802,12362,12090,11745,6479]),(283738,[14239,7848,9764,10461,17686,14085,18045,7734,12434,5324,7579,5919,8458,9711,14469,4628,9989,11254,11821,12358,6879,13361,13790,9175,12350,14377]),(325014,[14542,11947,17007,16551,9541,14058,9691,15280,13741,6785,10731,13596,16685,14451,12327,12976,6356,10805,12116,7779,13322,13832,15605,13123,7948,14219])]
private def n3_11 : LNR := [(279148,[12514,12250,7573,11438,9561,12680,12027,11263,9951,10331,10351,8103,9269,8323,8661,11369,11303,11598,12281,12392,11243,11366,11895,12610,10470,8326]),(272905,[8997,10214,13281,11671,7676,12270,15551,7280,13488,5294,14838,11509,11611,8482,10698,16163,12862,5567,10369,6544,9090,13529,5799,7201,15439,7482]),(324186,[10108,12126,8185,11482,7874,15833,10036,9721,13238,12020,12319,11081,8566,16511,14646,12748,15604,15042,13650,14482,15170,7683,9886,10934,15784,19457])]
private def n3_12 : LNR := [(279525,[12536,10762,7216,10927,10091,12893,12141,9562,10269,11679,10124,9224,10937,10240,9195,12998,10274,11511,10251,10864,12219,11286,11285,14071,9056,7914]),(261049,[11555,5375,7420,12943,5972,4275,13077,18725,11659,11869,9552,9218,11066,7959,7347,7123,13248,9469,8624,7440,8677,10235,8369,13155,11705,14992])]
private def n3_13 : LNR := [(284847,[12984,10877,7727,10850,9091,13867,11407,10178,11600,12439,10297,11097,10698,10668,10659,11364,10376,12252,10939,10533,9641,13326,10308,13352,11228,7089])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10856 3064171136 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10856 3064171136 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 67108864 10856 3064171136 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,4,5,7,8,9,10,12,13,15,16,20]
private def cSh4 : LNN := [[11,0,1,0,2,4,5,6,7,9,10,7,11,2],[0,11,0,1,6,3,4,5,11,8,9,8,7,3],[1,0,11,1,5,2,3,4,10,7,8,9,8,4],[0,1,1,11,3,5,6,2,8,10,11,11,10,6],[2,6,5,3,11,1,1,0,2,4,5,7,8,7],[4,3,2,5,1,11,0,1,5,2,3,10,11,9],[5,4,3,6,1,0,11,0,4,6,2,9,10,10],[6,5,4,2,0,1,0,11,3,5,6,8,9,11],[7,11,10,8,2,5,4,3,11,1,1,2,3,7],[9,8,7,10,4,2,6,5,1,11,0,5,6,10],[10,9,8,11,5,3,2,6,1,0,11,4,5,9],[7,8,9,11,7,10,9,8,2,5,4,11,0,2],[11,7,8,10,8,11,10,9,3,6,5,0,11,6],[2,3,4,6,7,9,10,11,7,10,9,2,6,11]]
private def cU4 : LU1 := [[(1,11,12,20000),(3,11,12,20000),(1,11,12,20000),(3,11,12,20000),(2,8,9,20000),(2,8,9,20000),(1,11,12,20000),(2,8,9,20000),(2,8,9,20000),(1,11,12,20000),(2,9,11,20000),(1,8,12,20000),(1,8,12,20000),(2,9,11,20000),(2,9,11,20000),(2,9,11,20000),(3,11,12,20000),(3,11,12,20000),(1,8,12,20000),(1,8,12,20000)],[(2,5,6,20000),(2,5,6,20000),(3,4,6,20000),(3,8,10,20000),(3,8,10,20000),(3,4,6,20000),(2,5,6,20000),(2,5,6,20000),(3,4,13,20000),(8,12,13,20000),(5,10,13,20000),(8,12,13,20000),(5,10,13,20000),(3,4,13,20000),(4,6,9,20000),(4,6,9,20000),(3,4,6,20000),(3,4,6,20000),(3,4,13,20000),(4,6,9,20000),(4,12,13,20000),(4,9,12,20000),(4,12,13,20000),(4,9,12,20000),(4,6,9,20000),(3,4,13,20000),(8,12,13,20000),(4,12,13,20000),(4,12,13,20000),(8,12,13,20000),(4,9,12,20000),(3,8,11,20000),(3,8,11,20000),(4,9,12,20000),(5,10,13,20000),(5,10,13,20000),(3,8,10,20000),(3,8,10,20000),(3,8,11,20000),(3,8,11,20000)],[(6,8,12,20000),(6,8,12,20000),(4,9,13,20000),(7,10,11,20000),(4,9,13,20000),(7,10,11,20000),(4,9,11,20000),(4,9,11,20000),(4,9,13,20000),(4,9,11,20000),(8,9,13,20000),(8,9,13,20000),(4,9,11,20000),(4,9,13,20000),(7,10,11,20000),(3,8,12,20000),(3,8,12,20000),(7,10,11,20000),(6,8,12,20000),(8,9,13,20000),(3,8,12,20000),(8,9,13,20000),(3,8,12,20000),(6,8,12,20000)],[(7,8,11,20000),(7,11,13,20000),(7,11,13,20000),(7,8,11,20000),(4,8,12,20000),(4,8,12,20000),(5,10,12,20000),(5,10,12,20000),(7,8,11,20000),(4,8,12,20000),(7,8,11,20000),(4,8,12,20000),(7,11,13,20000),(5,10,12,20000),(7,11,13,20000),(5,10,12,20000)],[],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(102037,[2919,4597,3414,3407,5519,3318,4560,3534,3520,4060,4245,4256,4202,3505,3218,3418,3381,4352,4222,3709,4695,3742,4434,4142,4186,3482]),(99749,[4954,2546,4074,5027,2464,5286,3823,3351,6772,5528,3416,6386,3677,2467,3597,2677,1470,2460,3491,4075,4760,2885,4407,5142,3699,1315]),(95766,[4225,3592,1705,4102,5762,4475,2054,3323,2236,3165,4876,3598,2253,4392,6199,4126,3613,352,4267,4346,3464,4898,4668,4091,1924,4060]),(108834,[4842,2118,4479,5565,2805,6197,4702,4397,5351,5335,3804,6000,4259,3293,2884,3665,2857,2684,5337,4485,5687,3408,3818,4870,4399,1593]),(95019,[3192,2450,2261,4440,3727,3269,5006,5655,4614,2160,3359,2125,4812,4011,4401,4040,3235,2581,1298,2244,4913,5219,2560,2911,6455,4081]),(103847,[4381,4108,4121,3808,3656,5118,4818,6012,3375,4039,7059,3081,4149,1814,5220,3215,4754,5445,5910,3048,1413,3135,2575,2677,4318,2598]),(99144,[4178,3022,3991,3965,4725,5409,5290,2501,2709,4432,2254,2410,4297,3958,3902,2658,6052,5018,1336,4654,3405,3349,2642,6418,2246,4323]),(107668,[4744,4093,2130,2334,2122,3858,4451,3532,5774,1897,5854,6582,3346,4456,2623,4973,4985,5237,3434,4123,4627,4826,3808,4480,3601,5778]),(99805,[3431,3102,4827,5534,3782,2885,3490,3829,5056,3788,3939,3438,4870,5782,1565,778,5029,2678,6436,3264,1985,3962,4618,2597,3689,5451]),(103882,[2669,4323,4301,4354,3678,2275,4920,3328,5219,3675,4086,2914,2574,4676,3908,6677,4369,3595,3504,6847,1628,3086,4835,4636,5255,2550]),(99813,[3749,3419,3544,5065,3525,2812,578,4737,3275,5137,4191,4018,2968,3657,4061,3783,3977,5772,3253,5749,6404,2196,2975,2114,3975,4879]),(98777,[3147,3115,3372,5107,3682,1974,3445,3720,5232,4567,3147,3945,5941,6645,2837,2105,4235,3115,6361,3324,1839,2865,4114,3253,2035,5655]),(93209,[3473,3753,4249,941,2813,4122,3108,2489,3270,4245,643,4410,3152,2275,5253,3546,2292,3601,5509,3959,3204,4629,2684,4019,5707,5863]),(97277,[3590,3106,2198,4861,3994,4288,5473,5980,4076,2946,3473,2394,4410,5326,3658,4674,2627,3104,1528,1616,4143,4210,2425,2487,6518,4172])]
private def n4_1 : LNR := [(104764,[3896,4355,4787,4984,4427,4021,5233,3856,3336,3436,3722,4405,2831,4143,2874,3744,4475,3823,4503,3713,4391,4325,3927,3726,4293,3538]),(114771,[5270,2895,4105,4816,3264,6328,4412,4311,6165,5263,3778,5346,6207,3118,4242,2905,2502,2476,4461,5345,5872,4410,5341,5374,4858,1707]),(99841,[3740,2746,4070,4229,4730,4784,2747,5156,2030,2308,6190,3024,2766,3746,5199,5119,4090,666,4731,2820,4022,1181,5933,4411,3431,5972]),(114938,[3324,5257,2250,3021,2683,5278,3667,3249,5743,2405,6192,7136,3112,6072,3691,4580,4462,6533,2704,3696,4372,4960,4940,5412,3922,6277]),(96603,[1384,2960,4783,4956,3975,2402,2114,3479,1987,4821,2845,5030,5297,3349,4811,4958,5023,4635,2475,1173,2333,5912,6137,4353,3370,2041]),(96139,[5304,3323,3338,2020,2981,4969,3219,4122,3501,4002,6512,1076,3063,2122,3058,2092,4676,5899,5838,3069,2743,4715,4051,3490,5037,1919]),(104464,[4887,4380,3055,4764,4559,6994,5907,1985,2834,4683,3318,3300,5802,4209,4904,4248,6003,4774,2738,4959,2494,1360,2095,4115,2244,3853]),(100611,[3923,4572,4070,1760,2455,3695,3818,2784,1739,4000,1425,4723,3548,3879,6006,2763,2170,4455,6436,4239,3594,5031,2664,4188,6464,6210]),(111492,[5102,5868,4644,4189,4052,3678,3216,3939,5363,6395,3920,865,3674,4836,3481,6445,2909,3972,5136,2464,5934,5256,3347,4990,2557,5260]),(96399,[3041,3318,6637,2449,4392,1978,3783,1626,5424,2959,5187,3123,2722,4686,4890,5474,3491,2538,2270,7112,2308,3812,3026,2863,5147,2143]),(103216,[3808,4712,6449,3597,4793,2693,3906,4353,6246,5298,2569,1829,2469,2482,4588,4631,3055,4918,3233,2594,5195,4606,3066,4553,1567,6006]),(91780,[3198,3027,3366,4833,2029,1832,3893,5492,5155,3607,3276,3734,5433,4985,1120,1890,3913,1718,5691,4627,1060,3381,3319,3163,2252,5786]),(101528,[5946,4348,4769,2498,3989,2191,2904,4047,1287,5327,3111,5660,6257,3690,2924,4940,5250,3428,1479,1540,3516,5323,6710,3491,3673,3230])]
private def n4_2 : LNR := [(97319,[3163,4397,4142,3561,4568,4578,3223,3358,3189,3709,3354,3980,3669,4086,2382,3869,3176,3977,4426,3746,4831,3616,3451,3360,4152,3356]),(98602,[3502,4678,2882,4428,5013,4820,4483,4837,1650,3608,5728,4848,494,3698,5492,2865,3177,1000,3244,3836,4119,2804,5639,5157,2457,4143]),(101435,[6095,2767,3173,3702,5459,5976,5088,2890,2893,4308,1754,2819,4549,4873,3593,2780,5530,5485,1997,5435,2586,2368,3157,4932,2950,4276]),(97940,[4060,4775,1457,4331,3411,3628,5646,4339,4553,2840,4474,2219,3895,4095,4042,3477,4703,2644,1336,2050,5636,5925,2555,2227,6087,3535]),(92850,[3653,3721,5233,3738,1931,2349,2078,3597,1244,4983,3191,5270,5688,2253,3235,5118,4985,3295,1941,1798,2437,4917,5735,4004,3439,3017]),(96286,[3291,2733,2939,1842,3801,4405,4163,5929,3645,3269,5167,2007,3585,1739,4586,3278,3425,6262,6001,3987,2356,5351,2796,4680,3296,1753]),(106114,[4269,3000,3110,6055,3640,1602,2381,5046,3414,5425,3844,4945,2129,3019,4495,3915,5968,6104,3737,6249,6663,2438,3881,1672,4208,4905]),(92901,[2738,2397,3682,3871,3074,2389,3734,4556,5360,4512,3945,2954,5527,5812,1525,1224,4484,1875,5598,3850,1659,3123,4465,2326,2316,5905]),(110731,[5646,5395,6254,3741,4571,3714,4946,4946,6106,4356,2290,1456,3333,3644,4214,6342,3167,4943,4503,2336,5267,4439,5191,3254,1692,4985]),(103013,[4801,2568,5468,4881,4325,2677,3971,2272,5764,2686,4821,3887,2094,4290,2652,6812,4541,3229,4456,5075,1638,3990,3202,4635,5918,2360]),(111795,[4327,5743,7794,5798,4354,4855,3985,5111,5229,4079,4211,1709,4076,3909,4892,5356,1727,5214,3641,2849,3818,3426,4976,3406,2132,5178]),(100928,[4587,5132,4140,1589,3472,4676,4242,6471,3307,4516,6556,3368,4157,2893,4695,2972,4916,5143,5575,3241,2413,3090,1505,4009,3040,1223])]
private def n4_3 : LNR := [(103297,[3811,4138,3984,2947,5583,3541,4270,3435,4543,4245,4264,3775,4252,3353,3188,3083,3826,4165,3852,3714,4551,3449,4650,3798,4796,4084]),(97686,[3933,3587,4787,3790,3105,3092,2618,2920,1489,5287,4238,5422,5701,3118,3588,4825,5973,3845,2050,1689,3315,5668,5887,2296,3406,2057]),(104898,[4749,3611,4367,4880,3499,6219,4653,1088,2941,4029,3074,1472,5454,4112,4442,3204,6285,4875,2633,5456,3695,2537,3586,5864,3262,4911]),(108821,[3465,5130,2625,2904,2659,4493,3199,2922,5316,2671,6089,7009,3629,6157,3150,4195,3938,6222,3323,3513,4100,4832,4224,5236,2767,5053]),(95377,[2664,3804,2420,4669,2742,4428,4768,5036,4686,3025,3605,1790,4581,5764,5064,2958,3564,2827,1665,1409,5134,4307,2510,2286,6142,3529]),(111488,[5299,5702,7698,4921,4629,3072,4523,4178,5856,3867,3291,1741,3280,4161,5476,5082,2577,3899,3731,2923,5189,6129,3855,3759,1689,4961]),(102155,[3051,2880,3995,4810,3888,2109,1621,4840,2970,4746,3679,4056,3437,3754,4895,4036,3967,6136,3501,6662,6829,2929,2649,2553,3663,4499]),(99139,[4604,5301,4161,2335,2803,4844,2960,2586,2462,4352,779,4737,3252,3235,5186,3646,2716,3674,5659,3790,2971,4258,2809,3686,6657,5676]),(94915,[4224,5023,4037,1953,2260,4507,4448,3112,2428,2629,171,4912,3037,2457,4438,3558,1494,4198,5562,4900,2863,4104,3998,3402,5595,5605]),(99078,[4792,1785,1802,5119,4515,854,2478,4760,3233,4975,3004,4561,3403,3900,5723,4250,3313,6463,4197,4803,5325,2106,3414,2618,3052,4633]),(114260,[3237,4732,2495,2713,3235,5175,4600,4058,6625,2978,5432,7276,3874,4768,4125,5402,5222,5603,2985,3637,3634,4952,3581,4559,3113,6249])]
private def n4_4 : LNR := [(97328,[3058,4952,3781,3420,4936,3887,3569,3628,3881,3594,3949,3997,4785,3496,3008,4036,2375,3670,3580,3952,3560,3344,3771,4093,3392,3614]),(93971,[3920,2314,3007,2807,5624,4975,2461,4540,2392,3377,4586,3742,847,3555,4655,3967,4513,646,4102,3671,4466,4177,4577,4657,2161,4232]),(100150,[4584,3658,2456,4462,4704,5288,2084,4024,1950,2878,4721,3322,1513,4734,4301,5312,4086,423,5331,3390,5222,3433,4946,5625,3276,4427]),(108722,[3933,2139,5262,4542,2274,6188,4632,4788,5881,5793,3995,5601,4903,2622,4362,2938,2403,2245,3812,5413,5019,4672,4304,5031,3706,2264]),(88986,[3848,2090,975,3769,3594,2968,5563,5050,4886,2595,2451,2331,3847,4618,5013,3431,2659,4189,1131,1361,4560,3472,3661,2501,4719,3704]),(101962,[4944,4128,4302,2578,2818,4489,3521,5945,3698,3309,7030,2459,4035,1821,4556,2808,4762,5711,6286,3155,1747,3869,2635,4560,4766,2030]),(106333,[5558,3654,4691,4759,5068,5498,5409,2824,2254,2699,2586,2018,5555,4113,3587,2713,5977,4907,2540,5625,3900,3349,3474,5925,3396,4254]),(99277,[2763,3028,3869,3218,3057,1812,5000,4270,5186,5173,4251,2763,4650,5323,1233,1436,5357,2726,6190,4245,3523,2690,5232,3357,3288,5637]),(111873,[6334,6038,6406,4969,4364,3759,3619,3812,4890,5486,3782,1939,3372,4352,3854,5299,3006,3944,4778,2317,5515,5871,3342,3388,2404,5033]),(100438,[3698,3478,3986,5247,2537,2698,3305,4024,5216,4304,4460,3159,5670,5068,2324,2192,5054,1699,6269,3740,1934,3138,4533,3047,3161,6497])]
private def n4_5 : LNR := [(100883,[3326,4984,4929,3139,4734,3842,3647,4280,3552,3951,4116,4153,4876,3141,3122,3788,3378,3431,3172,4217,4539,3255,3425,3943,3933,4010]),(108985,[3851,1395,4237,4942,3252,5543,4738,3863,5821,4275,3711,5597,5599,3092,4090,3277,2575,3155,5390,5165,6423,4698,4878,5234,3303,881]),(102199,[4099,3318,4153,3447,5038,4316,4125,3682,1292,3423,6043,4589,1268,4864,6170,3171,4191,813,4425,3709,4977,3894,4633,4651,2965,4943]),(103440,[6665,2438,3915,4911,5304,6251,4453,3300,2606,3451,2202,2767,4978,3700,2693,3623,5878,4962,1889,4972,2284,4300,2386,5750,3189,4573]),(85966,[3337,4627,2238,4159,1991,3281,5284,4698,4435,782,2567,2526,2952,4039,4479,3009,3692,3270,1704,2151,5544,4042,2317,2068,4607,2167]),(97250,[5312,4124,3953,4119,2092,1409,2916,3556,1045,4374,3289,5651,5635,4689,3917,4646,4253,4160,2864,2348,3221,4341,6058,4077,3186,2015]),(102747,[4223,3671,1835,5747,3562,2885,2859,4574,2822,4977,4573,3865,3110,3185,4394,4851,2506,5719,3318,6903,5184,3132,4443,1168,4201,5040]),(102561,[2944,5279,4435,2140,2841,5019,3941,3062,2876,3530,523,4227,2866,3774,4868,3026,3193,4720,6436,4227,3760,3990,5175,3637,6686,5386]),(101100,[4760,3660,5497,2610,3416,2210,3932,2541,5774,3618,4409,3466,1969,5156,3484,6981,4440,2743,3794,6282,2074,2210,3943,4189,5987,1955])]
private def n4_6 : LNR := [(101744,[3889,4485,3155,3915,5045,3164,4934,3651,4020,3790,3685,4051,4386,2824,2748,4411,3650,4163,4553,3276,4263,3267,4051,4057,4000,4311]),(111101,[3944,2351,3762,4973,3601,6541,4031,4413,5998,5603,3289,5951,4843,3636,3564,3688,2513,3110,4627,5008,5432,3539,5985,4798,4360,1541]),(103430,[3884,4132,3616,2429,3802,5522,3804,5507,3088,5099,7107,1426,4331,2612,4592,3601,2929,6387,5463,3930,1963,3941,4276,3388,3874,2727]),(110146,[4155,4185,3308,3235,3541,4866,3151,3560,6010,1826,6344,6957,4074,5075,3942,4813,3645,5517,2557,3214,3458,4842,3241,5059,3447,6124]),(94246,[3026,3578,1989,4272,3398,3931,5011,4060,4901,2740,3813,2032,4531,5819,5033,2720,3716,3408,1979,1251,5193,3736,2843,2298,6129,2839]),(103022,[2165,3995,6193,4090,5104,2598,4592,1991,5779,2595,4519,3763,3124,4173,5294,6274,4966,3209,4025,5970,1785,3357,3132,2555,5297,2477]),(107418,[3979,3587,3585,5648,3334,2511,2678,6298,3379,5356,3996,4748,2651,2644,4435,3939,5685,5637,3229,6631,6410,2242,3475,1698,4474,5169]),(105890,[4191,2703,3851,6683,4080,1966,2464,4855,2400,4647,4987,5167,3836,3159,5494,3657,4198,5863,4002,5570,5766,2760,2214,2053,4409,4915])]
private def n4_7 : LNR := [(100675,[2896,4942,3919,4063,4699,3211,4093,2989,3934,4139,4384,3882,4435,2988,3167,3928,3337,3706,4229,3611,4936,3662,3163,4511,3946,3905]),(89455,[2813,3181,6003,3743,1938,3582,3617,3191,568,3368,3385,5573,4133,3324,2842,4802,3344,4604,2312,1987,3281,4270,5557,3126,2373,2538]),(104637,[4766,2809,4922,4124,4912,5778,3926,2818,3472,3368,1618,2930,4954,4155,3562,3330,7539,4793,3284,4359,4088,3092,2193,6532,3005,4308]),(109902,[5498,4211,2695,4099,3359,4793,3235,3173,5213,1718,6122,6292,3615,4413,2775,5154,3833,5061,2677,3900,3674,6284,3297,4848,4097,5866]),(112505,[5883,5813,6433,4486,5024,3504,4466,4894,6123,4059,2845,1880,2441,3885,4669,4680,3371,5374,3961,2087,4991,4929,5774,3717,2094,5122]),(104868,[3475,3771,5190,3518,4846,1840,3479,2645,5060,4984,4171,3702,2323,6485,4290,6587,4968,3601,3855,5051,2098,3577,3400,4327,6296,1329]),(101350,[3426,5714,3915,2745,2198,4637,4236,2925,2820,4000,104,4551,2859,2654,5264,3539,3555,3732,5504,4647,2953,4479,4024,3979,6523,6367])]
private def n4_8 : LNR := [(102770,[3397,4981,3243,4443,3997,2517,4494,4360,3519,3844,4081,3692,4441,3439,3186,4267,3643,3632,3892,4344,3867,3977,4056,5415,4148,3895]),(97237,[3796,4500,2447,3537,5725,5697,2915,4737,2710,3082,4568,4900,2558,2763,5930,4786,4076,0,4196,3793,4042,2822,4272,3918,1666,3801]),(104329,[4390,3546,3082,3889,5483,4821,2532,4124,2944,1847,5073,4133,2802,3885,6164,4509,4453,1117,5764,3579,4741,2908,6374,4791,2982,4396]),(93247,[3374,3447,3382,3320,2127,4363,4958,5760,4402,2582,3621,1860,4894,4616,4532,4471,4165,2317,1908,1269,5276,1506,2377,2825,6106,3789]),(89565,[4793,4279,5079,3457,2598,2635,2340,1895,2083,5740,3945,5339,5094,3038,2836,3646,3973,3320,1168,1926,3065,3856,5946,2682,2910,1922]),(94651,[2325,3960,3785,3415,3344,3598,3826,5027,5058,4948,3308,3615,4276,6440,1350,1432,4232,1726,5073,5601,2364,4306,3891,1787,1315,4649])]
private def n4_9 : LNR := [(104446,[3891,4848,3845,3690,5302,2412,4843,3613,3875,4110,4022,4632,4168,3355,3798,3111,4248,4152,4029,3517,4395,4038,4425,4323,4033,3771]),(112529,[4784,1956,3766,5378,3398,5569,5408,5029,4871,6040,3375,6109,4126,4802,3437,3288,1928,3512,4687,5185,5113,4750,4399,5750,4347,1522]),(100263,[5134,2853,3443,4899,5605,6317,5377,1519,2235,4155,3015,2580,3499,5044,3980,1984,5804,4442,2115,5168,3191,4231,2427,4563,2445,4238]),(109878,[3397,2751,3103,2431,3490,5000,4805,3354,4964,1589,5729,6001,3733,5205,2320,5652,3797,6304,3702,3463,4221,5960,4971,4004,3533,6399]),(101866,[4494,2815,3483,5389,4241,3001,1378,5550,3958,4634,3478,4407,2562,2218,4749,3330,4726,6345,2586,6209,5068,2230,4890,1201,4278,4646])]
private def n4_10 : LNR := [(103146,[2849,4705,3268,3436,5260,3176,4026,4029,3824,4447,4182,3829,5147,3440,3217,4134,3224,3692,3960,4106,4150,4038,3980,4547,4188,4292]),(100498,[3165,3587,2788,2062,2847,5409,3687,6099,3985,4342,5605,2680,4059,2499,4989,4399,4614,5630,6196,3521,2078,5526,2420,3945,2646,1720]),(103052,[4023,3339,3847,4696,3387,5795,5743,2587,2432,3412,2962,1937,5266,3519,3766,4014,6316,5095,2547,4839,3739,1907,3309,6615,3135,4825]),(100971,[2252,2989,5844,4948,5023,2296,3739,2481,5243,4295,4091,3659,1569,4734,3743,5913,4671,4268,3526,4143,1259,3557,3879,5119,5874,1856])]
private def n4_11 : LNR := [(103533,[4063,4966,4226,3906,5322,3670,3834,5066,3320,3856,3749,4853,4284,3800,2789,3792,4073,3482,3900,4006,4214,4134,3025,3674,4038,3491]),(110094,[4630,3649,3322,5698,2642,5767,5414,3867,6010,6402,3469,6258,4663,3915,4609,3240,1892,3049,4066,4470,4670,4116,4145,5039,3644,1448]),(92542,[3001,4593,1999,4490,2105,3483,4203,5342,4359,1382,3237,1534,4235,5453,4387,1968,3501,3185,1555,2549,5486,5177,4360,3002,6121,1835])]
private def n4_12 : LNR := [(104473,[3736,5188,3407,3839,5733,4136,3041,3985,3936,3647,3953,4304,4878,3787,3849,3365,3829,4044,3653,4702,3615,4402,3621,4164,3831,3828]),(113299,[3062,3409,4609,2858,2798,4042,4651,2438,4496,2678,6937,6313,3565,6062,4554,2808,4743,5685,3792,3579,5107,6156,3834,5009,3977,6137])]
private def n4_13 : LNR := [(100005,[3596,3534,3162,3316,5127,3532,4075,3196,3906,2955,3859,3757,4967,3627,3864,4081,2805,4658,4767,4160,3768,3804,4507,3617,3732,3633])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 9437184 3921 399730266 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 9437184 3921 399730266 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 9437184 3921 399730266 cN4 5 9 = true := by decide
private def leafMasks : List Nat := [1179437,1160671,1179307,1178997,1161143]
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
private def l1Pts : List (List Nat) := []
private def l1P1000 : List Nat := []
private def l2Pts : List (List Nat) := [bP0,bP1,bP2]
private def l2P1000 : List Nat := [165,155,175]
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
  if 0 <= ssq && ssq <= 1402 then
    let scb := gridSumCube G
    if 10863 <= scb && scb <= 10874 then
      if gridClassifyH2 G == 2 && gridNoTwoEmpty G && gridFullDiff G then
      let vw := gridVw2 G
      if 139656 <= vw && vw <= 9999999 then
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
private def lw_0 : List Nat := []
private def lw_1 : List Nat := [56128,419233,411681,418561,52098,247043,81571,52131,48130,253699,41282,84739,48099,43040,96196,82340,414465]
private def lw_2 : List Nat := [415233,419361,52128,44098,250883,81411,414721,44131,56130,42880,82180,92356]
private def lw_3 : List Nat := [245699,56099,88579,40962,406465]
private def lw_4 : List Nat := [252931,52096,41443,248931,48096,40963]
private def lw_5 : List Nat := []
private def lw_6 : List Nat := [43840,42882,84771,417697,43043,42083,42242,83396,88612]
private def lw_7 : List Nat := [88580,81252,43842,82628,84708]
private def lw_8 : List Nat := [82627,259363,249283,43683,92355,42080,40960,83555,82179,246243,96227,44034,413121,44032,44035,259235]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [244931,44096,41283,256931]
private def lw_11 : List Nat := [56096,41123]
private def lw_12 : List Nat := [44130,56131,48128,44099,257699,41442,92419,411233,407841,88516,82020,42720,410881,56098,81251,254723,418465]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [251683,82947,245443,41280,43843,96195,83395,42240]
private def lw_15 : List Nat := [42723,43042,92451,43520,409697,83716,42243,84772,41922]
private def lw_16 : List Nat := [81092,84740,82339,88547,253923,92388,82948,43522,416961,52034,52032]
private def lw_17 : List Nat := [52035,251235]
private def lw_18 : List Nat := [52130,48131,407233,415521,81860,84676,42560,44128,52099,249699,96259,41122,48098,81091,258563,407041,410465]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := [96260,81572,43680,88611,42562,413697,88548,43682,82788]
private def lw_21 : List Nat := [42883,82787,255523,250083,92387,81859]
private def lw_22 : List Nat := [42082,41763,83556,96292,84675,41760,41120,83875,256963,43363,255235,48035,48032]
private def lw_23 : List Nat := [48034,405441]
private def lw_24 : List Nat := [247843,83107,81412,92420,42563,82019,84707,257763]
private def lw_25 : List Nat := [41440,88515,83715,253123,41920,43523]
private def lw_26 : List Nat := [96291,42722,43360,405697,96228,83108,43362,83876,41762,41923,92452,247235,56035,56032,409281,56034]
private def lw_27 : List Nat := []
private def lw_28 : List Nat := [52067,48066,56064,410081]
private def lw_29 : List Nat := [44067,417761,52064,56066,250467,254467,416929]
private def lw_30 : List Nat := []
private def lw_31 : List Nat := [258467,246467,44066,48064,406241,56067]
private def lw_32 : List Nat := [408929]
private def lw_33 : List Nat := [413921,44064,52066,48067,412929,404929]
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
    exact l2_bound_core (gridOfPts bP0) bP0 33 200 32 8 7 4 165 bH0 bG0 rfl (by decide) ok2s_0
      (fun j hj => match j with
      | 0 => ok2_0_0
      | 1 => ok2_0_1
      | 2 => ok2_0_2
      | 3 => ok2_0_3
      | _ + 4 => by omega) g hg
  | 1 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP1) bP1 31 200 16 32 7 4 155 bH1 bG1 rfl (by decide) ok2s_1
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
    refine sos105_sound_slices3 cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 8192 9076 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 11451 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 10108 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 10856 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 3921 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
private lemma all25_sum (f : F2 -> Nat) :
    (all25.map fun p => f (pair (p.1 : ZMod 5) (p.2 : ZMod 5))).sum = ∑ x : F2, f x := by
  rw [Fintype.sum_equiv f2Equiv f (fun p => f (pair p.1 p.2)) (fun x => by simp [f2Equiv, pair_eta]),
    Fintype.sum_prod_type]
  simp only [all25, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sum_zmod5_eq]
  have h0 : ((0 : Nat) : ZMod 5) = 0 := rfl; have h1 : ((1 : Nat) : ZMod 5) = 1 := rfl
  have h2 : ((2 : Nat) : ZMod 5) = 2 := rfl; have h3 : ((3 : Nat) : ZMod 5) = 3 := rfl
  have h4 : ((4 : Nat) : ZMod 5) = 4 := rfl
  simp only [h0, h1, h2, h3, h4]; ring
private lemma nz24_sum (f : F2 -> Nat) :
    (nz24.map fun p => f (pair (p.1 : ZMod 5) (p.2 : ZMod 5))).sum = ∑ u ∈ Finset.univ.erase (0 : F2), f u := by
  have h := all25_sum f
  have h0 : ∑ x : F2, f x = f 0 + ∑ u ∈ Finset.univ.erase (0 : F2), f u :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
  have h00 : pair ((0 : Nat) : ZMod 5) ((0 : Nat) : ZMod 5) = (0 : F2) := by
    funext i; fin_cases i <;> rfl
  have hcons : all25 = (0, 0) :: nz24 := rfl
  rw [hcons, List.map_cons, List.sum_cons, h00, h0] at h
  exact Nat.add_left_cancel h
private lemma gridVw2_ofSet (ψ : F2 -> ℂ) :
    gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) =
      ∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0),
        (∑ u ∈ Finset.univ.erase (0 : F2),
          if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0) ^ 2 := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hmod5 : ∀ n : Nat, ((n % 5 : Nat) : ZMod 5) = (n : ZMod 5) := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n 5]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, zero_mul, add_zero]
  have hpair_add : ∀ a b c d : Nat,
      pair (((a + c) % 5 : Nat) : ZMod 5) (((b + d) % 5 : Nat) : ZMod 5) =
        pair (a : ZMod 5) (b : ZMod 5) + pair (c : ZMod 5) (d : ZMod 5) := fun a b c d => by
    funext i; fin_cases i
    . change (((a + c) % 5 : Nat) : ZMod 5) = (a : ZMod 5) + (c : ZMod 5)
      rw [hmod5, Nat.cast_add]
    . change (((b + d) % 5 : Nat) : ZMod 5) = (b : ZMod 5) + (d : ZMod 5)
      rw [hmod5, Nat.cast_add]
  have hall25_lt : ∀ p ∈ all25, p.1 < 5 /\ p.2 < 5 := by decide
  have hnz24_lt : ∀ p ∈ nz24, p.1 < 5 /\ p.2 < 5 := by decide
  have hsh_eq : ∀ u : F2, (shiftSet S u).card = (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card := fun u => by
    congr 1; ext y; simp [S, shiftSet]
  have hinner_gen : ∀ (x : Nat × Nat) (l : List (Nat × Nat)), (∀ u ∈ l, u.1 < 5 /\ u.2 < 5) →
      ((l.map fun u => (u, gridPop (gridShiftAnd (gridOfSet S) u.1 u.2))).map fun e =>
        if gridGet (gridOfSet S) ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0) =
      l.map fun u =>
        if ψ (pair (x.1 : ZMod 5) (x.2 : ZMod 5) + pair (u.1 : ZMod 5) (u.2 : ZMod 5)) ≠ 0 then
          (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + pair (u.1 : ZMod 5) (u.2 : ZMod 5)) ≠ 0).card else 0 := by
    intro x l hl
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    rcases hl u hu with ⟨hu1, hu2⟩
    dsimp only [Function.comp]
    rw [gridGet_gridOfSet S _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hpair_add, gridShiftAnd_ofSet S u.1 u.2 hu1 hu2, gridPop_ofSet, hsh_eq]
    simp [S]
  have houter_gen : ∀ (l : List (Nat × Nat)), (∀ x ∈ l, x.1 < 5 /\ x.2 < 5) →
      (l.map fun x =>
        if gridGet (gridOfSet S) x.1 x.2 then
          (((nz24.map fun u => (u, gridPop (gridShiftAnd (gridOfSet S) u.1 u.2))).map fun e =>
            if gridGet (gridOfSet S) ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum) ^ 2
        else 0) =
      l.map fun x =>
        if pair (x.1 : ZMod 5) (x.2 : ZMod 5) ∈ S then
          (∑ u ∈ Finset.univ.erase (0 : F2),
            if ψ (pair (x.1 : ZMod 5) (x.2 : ZMod 5) + u) ≠ 0 then
              (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0) ^ 2
        else 0 := by
    intro l hl
    refine List.map_congr_left fun x hx => ?_
    rcases hl x hx with ⟨hx1, hx2⟩
    rw [gridGet_gridOfSet S x.1 x.2 hx1 hx2]
    by_cases hmem : pair (x.1 : ZMod 5) (x.2 : ZMod 5) ∈ S
    . simp only [hmem, decide_true, ↓reduceIte]
      refine congrArg (· ^ 2) ?_
      rw [hinner_gen x nz24 hnz24_lt]
      exact nz24_sum fun u => if ψ (pair (x.1 : ZMod 5) (x.2 : ZMod 5) + u) ≠ 0 then
        (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0
    . simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold gridVw2; dsimp only
  rw [houter_gen all25 hall25_lt]
  rw [all25_sum fun x => if x ∈ S then (∑ u ∈ Finset.univ.erase (0 : F2),
    if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 /\ ψ (y + u) ≠ 0).card else 0) ^ 2 else 0]
  rw [← Finset.sum_filter]
  congr 1; ext x; simp [S]
private lemma gridVw2_le_9999999 (G : Grid5) : gridVw2 G <= 9999999 := by
  have hpop : ∀ G' : Grid5, gridPop G' <= 25 := fun G' => by
    rw [← card_setOfGrid]; exact (Finset.card_le_univ _).trans (by decide)
  unfold gridVw2; dsimp only
  have hinner : ∀ (x : Nat × Nat) (l : List (Nat × Nat)),
      ((l.map fun u => (u, gridPop (gridShiftAnd G u.1 u.2))).map fun e =>
        if gridGet G ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum <= l.length * 25 := by
    intro x l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (tl.length * 25) 25]
      have hhd : (if gridGet G ((x.1 + hd.1) % 5) ((x.2 + hd.2) % 5) then gridPop (gridShiftAnd G hd.1 hd.2) else 0) <= 25 := by
        split_ifs; · exact hpop _
        . exact Nat.zero_le _
      exact Nat.add_le_add hhd ih
  have hterm : ∀ x : Nat × Nat,
      (if gridGet G x.1 x.2 then
        (((nz24.map fun u => (u, gridPop (gridShiftAnd G u.1 u.2))).map fun e =>
          if gridGet G ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum) ^ 2
      else 0) <= 360000 := by
    intro x; split_ifs
    . have h600 : (((nz24.map fun u => (u, gridPop (gridShiftAnd G u.1 u.2))).map fun e =>
          if gridGet G ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum) <= 600 :=
        le_trans (hinner x nz24) (by change nz24.length * 25 <= 600; decide)
      have := Nat.mul_le_mul h600 h600
      simpa [sq] using this
    . exact Nat.zero_le _
  have houter : ∀ l : List (Nat × Nat),
      (l.map fun x => if gridGet G x.1 x.2 then
        (((nz24.map fun u => (u, gridPop (gridShiftAnd G u.1 u.2))).map fun e =>
          if gridGet G ((x.1 + e.1.1) % 5) ((x.2 + e.1.2) % 5) then e.2 else 0).sum) ^ 2
      else 0).sum <= l.length * 360000 := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (tl.length * 360000) 360000]
      exact Nat.add_le_add (hterm hd) ih
  exact le_trans (houter all25) (by change all25.length * 360000 <= 9999999; decide)
private lemma gridVw2_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridVw2 (gridOfSet (affImage a b c d tx ty S)) = gridVw2 (gridOfSet S) := by
  let χ : F2 -> ℂ := fun x => if x ∈ S then 1 else 0
  let χ' : F2 -> ℂ := fun x => if x ∈ affImage a b c d tx ty S then 1 else 0
  have hS : (Finset.univ.filter fun x : F2 => χ x ≠ 0) = S := by ext x; simp [χ]
  have hS' : (Finset.univ.filter fun x : F2 => χ' x ≠ 0) = affImage a b c d tx ty S := by ext x; simp [χ']
  rw [← hS', gridVw2_ofSet, ← hS, gridVw2_ofSet, hS', hS]
  have hlin_inj : Function.Injective (fun u : F2 => affMap a b c d 0 0 u) := (affEquiv a b c d 0 0 hdet).injective
  have hlin_zero : affMap a b c d 0 0 0 = 0 := by funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply]
  have hlin_add : ∀ x u : F2, affMap a b c d tx ty (x + u) = affMap a b c d tx ty x + affMap a b c d 0 0 u := fun x u => by
    funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply] <;> ring
  have hmem_aff : ∀ z : F2, χ' z ≠ 0 ↔ z ∈ affImage a b c d tx ty S := fun z => by simp [χ']
  have hmem_S : ∀ z : F2, χ z ≠ 0 ↔ z ∈ S := fun z => by simp [χ]
  refine Finset.sum_bij (fun y _ => (affEquiv a b c d tx ty hdet).symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
    (fun x hx => ⟨affMap a b c d tx ty x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, (affEquiv a b c d tx ty hdet).symm_apply_apply x⟩)
    (fun y hy => ?_)
  . rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    change (affEquiv a b c d tx ty hdet).symm (affEquiv a b c d tx ty hdet x) ∈ S
    rwa [(affEquiv a b c d tx ty hdet).symm_apply_apply]
  . refine congrArg (· ^ 2) ?_
    let x0 := (affEquiv a b c d tx ty hdet).symm y
    have hyx0 : affMap a b c d tx ty x0 = y := (affEquiv a b c d tx ty hdet).apply_symm_apply y
    refine Finset.sum_bij (fun u _ => (affEquiv a b c d 0 0 hdet).symm u) (fun u hu => ?_)
      (fun u1 _ u2 _ h => (affEquiv a b c d 0 0 hdet).symm.injective h)
      (fun v hv => ⟨affMap a b c d 0 0 v, ?_, (affEquiv a b c d 0 0 hdet).symm_apply_apply v⟩)
      (fun u _ => ?_)
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
      have := congrArg (affEquiv a b c d 0 0 hdet) h0
      rw [(affEquiv a b c d 0 0 hdet).apply_symm_apply] at this; exact this.trans hlin_zero
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hv).1 (hlin_inj (h0.trans hlin_zero.symm)), Finset.mem_univ _⟩
    . let v := (affEquiv a b c d 0 0 hdet).symm u
      have huv : affMap a b c d 0 0 v = u := (affEquiv a b c d 0 0 hdet).apply_symm_apply u
      have hiff : χ' (y + u) ≠ 0 ↔ χ (x0 + v) ≠ 0 := by
        rw [hmem_aff, hmem_S, ← hyx0, ← huv, ← hlin_add]
        simp only [affImage, Finset.mem_image]
        exact ⟨fun ⟨z, hz, heq⟩ => by rwa [← (affEquiv a b c d tx ty hdet).injective heq], fun h => ⟨x0 + v, h, rfl⟩⟩
      by_cases hc : χ (x0 + v) ≠ 0
      . rw [if_pos (hiff.mpr hc), if_pos hc]
        refine Finset.card_bij (fun z _ => (affEquiv a b c d tx ty hdet).symm z) (fun z hz => ?_)
          (fun z1 _ z2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
          (fun z hz => ⟨affMap a b c d tx ty z, ?_, (affEquiv a b c d tx ty hdet).symm_apply_apply z⟩)
        . simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_aff, hmem_S, affImage, Finset.mem_image] at hz ⊢
          rcases hz with ⟨⟨x1, hx1, he1⟩, ⟨x2, hx2, he2⟩⟩
          have hs1 : (affEquiv a b c d tx ty hdet).symm z = x1 := by rw [← he1]; exact (affEquiv a b c d tx ty hdet).symm_apply_apply x1
          rw [hs1]; refine ⟨hx1, ?_⟩
          have heq : affMap a b c d tx ty (x1 + v) = affMap a b c d tx ty x2 := by rw [hlin_add, he1, huv, he2]
          rwa [(affEquiv a b c d tx ty hdet).injective heq]
        . simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_aff, hmem_S, affImage, Finset.mem_image] at hz ⊢
          exact ⟨⟨z, hz.1, rfl⟩, ⟨z + v, hz.2, by rw [hlin_add, huv]⟩⟩
      . rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
private lemma purity_of_affImage_14_h2 (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1402)
    (hclo : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 10874)
    (hvlo : 139656 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hvhi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 9999999)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2 →
      0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1402 →
      10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10874 →
      139656 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 9999999 →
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
  have hφ_lo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1402 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10874 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  have hφ_vlo : 139656 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridVw2_affImage a b c d tx ty hdet]; exact hvlo
  have hφ_vhi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 9999999 := by
    rw [hφ_supp, gridVw2_affImage a b c d tx ty hdet]; exact hvhi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi hφ_vlo hφ_vhi
private lemma orbPop_eq_14 : ∀ oid : Fin 5, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1402)
    (hclo : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 10874)
    (hvlo : 139656 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hvhi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 9999999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (0 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1402) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (10863 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 10874) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hclo, hchi⟩
  have hc3 : ((gridClassifyH2 (gridOfSet S) == 2) && gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hcls, gridNoTwoEmpty_ofSet S hNo2⟩, gridFullDiff_ofSet ψ hDiff⟩
  have hc4 : (139656 <= gridVw2 (gridOfSet S) && gridVw2 (gridOfSet S) <= 9999999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hvlo, hvhi⟩
  unfold stepGridLeaf at hstep; dsimp only at hstep; rw [if_pos hc1, if_pos hc2, if_pos hc3, if_pos hc4] at hstep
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
      (txN : ZMod 5) (tyN : ZMod 5) hdet h14 hDiff hNo2 hcls hlo hhi hclo hchi hvlo hvhi ?_
    intro φ hφ hSφ _ _ _ _ _ _ _ _ _ _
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
    (hssq_lo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1402)
    (hscb_lo : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10874)
    (hvw_lo : 139656 <= gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hvw_hi : gridVw2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 9999999)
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
    exact purity_of_stepGridLeaf φ hφ h14f hDf hN2f hclsf hssq_lo hssq_hi hscb_lo hscb_hi hvw_lo hvw_hi w1 w2 hst
  . omega
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnopar5 hint5 hm0 hm1 hm2 hm3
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
  have hssq_lo : 0 <= gridSumSq (gridOfSet S0) := Nat.zero_le _
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1402 := by rw [gridSumSq_ofSet]; exact hm0
  have hscb_lo : 10863 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hm1
  have hscb_hi : gridSumCube (gridOfSet S0) <= 10874 := by rw [gridSumCube_ofSet]; exact hm2
  have hvw_lo : 139656 <= gridVw2 (gridOfSet S0) := by rw [gridVw2_ofSet]; exact hm3
  have hvw_hi : gridVw2 (gridOfSet S0) <= 9999999 := gridVw2_le_9999999 (gridOfSet S0)
  refine purity_of_affImage_14_h2 ψ hψ a1 b1 a2 b2 (-r1) (-r2) hdet h14 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi hvw_lo hvw_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 hvlo1 hvhi1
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
  exact disp_H2 ψ1 hψ1 h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 hvlo1 hvhi1 hsub1
end Support14H2B2S1T3U2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  Support14H2B2S1T3U2Proof.solution_aux
