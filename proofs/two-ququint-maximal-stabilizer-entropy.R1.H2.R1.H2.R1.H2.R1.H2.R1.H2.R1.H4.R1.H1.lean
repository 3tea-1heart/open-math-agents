import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
namespace Support14H2B2S4T1Proof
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
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,9,10,12,13,15,20]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,4,6,7,9,10,7,2],[0,11,0,1,1,6,2,3,5,11,8,9,8,3],[1,0,11,0,1,5,6,2,4,10,7,8,9,4],[1,1,0,11,0,4,5,6,3,9,11,7,10,5],[0,1,1,0,11,3,4,5,2,8,10,11,11,6],[2,6,5,4,3,11,0,1,0,2,4,5,7,7],[3,2,6,5,4,0,11,0,1,6,3,4,11,8],[4,3,2,6,5,1,0,11,1,5,2,3,10,9],[6,5,4,3,2,0,1,1,11,3,5,6,8,11],[7,11,10,9,8,2,6,5,3,11,1,1,2,7],[9,8,7,11,10,4,3,2,5,1,11,0,5,10],[10,9,8,7,11,5,4,3,6,1,0,11,4,9],[7,8,9,10,11,7,11,10,8,2,5,4,11,2],[2,3,4,5,6,7,8,9,11,7,10,9,2,11]]
private def cU0 : LU1 := [[(1,10,11,20000),(4,10,11,20000),(4,10,11,20000),(1,10,11,20000),(7,11,12,20000),(7,11,12,20000),(1,10,11,20000),(1,10,11,20000),(4,10,11,20000),(4,10,11,20000),(7,11,12,20000),(7,11,12,20000)],[(2,10,11,20000),(2,10,11,20000),(6,10,13,20000),(7,11,13,20000),(8,9,13,20000),(8,9,13,20000),(7,11,13,20000),(6,10,13,20000),(8,10,12,20000),(8,10,12,20000),(2,10,11,20000),(2,10,11,20000),(6,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(6,10,13,20000),(7,11,13,20000),(2,11,12,20000),(2,11,12,20000),(7,11,13,20000),(8,9,13,20000),(8,9,13,20000)],[(3,10,11,20000),(3,10,11,20000),(11,12,13,20000),(11,12,13,20000),(3,10,11,20000),(3,10,11,20000),(11,12,13,20000),(11,12,13,20000)],[(4,10,11,20000),(4,10,11,20000),(7,9,13,20000),(7,9,13,20000),(7,9,13,20000),(7,9,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,11,20000),(4,10,11,20000),(4,10,12,20000),(4,10,12,20000)],[(6,11,12,20000),(6,11,12,20000),(6,9,13,20000),(8,11,13,20000),(8,11,13,20000),(6,9,13,20000),(6,9,13,20000),(6,9,13,20000),(6,11,12,20000),(8,11,13,20000),(8,11,13,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(614186,[18894,20300,16966,18979,16672,18421,18127,18208,24114,20371,17692,17313,20902,15445,18725,18692,17168,20008,21217,25353,18137,16851,15940,22338,19480,20053,16574,16207,18026,23197,17282,26534]),(616788,[9551,20732,17567,25003,26379,13560,27925,17455,22847,12096,13265,28103,15852,22652,18555,5388,16360,30777,23150,15924,19165,19469,16921,22638,26851,18127,18984,15769,31803,7227,18836,17857]),(493378,[11429,13369,13334,20299,13534,9154,3621,20160,16881,12056,12771,22546,13224,10213,26824,11522,23788,17546,16738,15689,21636,9972,19099,15634,13777,20207,19975,15213,14467,19649,5460,13591]),(495846,[18875,7305,18190,17780,10102,14657,5487,19222,15702,11478,8856,24243,9285,9559,25154,9498,24855,14082,15747,23412,21249,13404,18568,9707,13793,19071,21076,11280,17110,21616,11457,14026]),(618206,[8244,21513,21793,17868,20168,16483,29931,14716,20700,12317,11704,36434,19098,22439,20812,11247,16651,23344,23547,23750,17466,26258,14540,22024,24554,13042,19689,14064,27016,9079,22958,14757]),(609531,[28371,30167,26110,21449,12312,15724,27829,23817,14589,20087,9846,20023,13295,25642,16211,24355,14832,14432,15957,11454,14407,8304,20688,19590,25147,29528,22071,20682,18057,16966,8372,19217]),(575844,[10573,30523,10303,20295,26610,20935,17804,20321,16775,12415,15120,5704,20311,25581,19476,18916,12848,10902,20304,19871,24748,28659,21483,2746,24867,19137,13957,13253,14345,24806,16768,15488]),(591260,[19557,4491,14248,17982,12616,26453,30446,5275,13518,19397,26598,14342,19928,22597,24879,27467,18900,19868,24904,15856,24214,8254,23935,18229,20001,12260,25145,7533,16922,19489,18701,17255]),(620216,[27078,18834,8209,23208,20413,17694,10031,11745,14368,23551,23236,21523,9664,27074,7396,18071,24381,16107,29802,23397,13538,28901,22102,22949,12334,28762,24955,19988,16994,16852,21564,15495]),(624316,[21514,27863,13199,6453,25654,18068,9004,17311,22903,19402,19266,17425,30358,13526,20088,21945,22900,15441,12145,17051,26460,12516,21092,21121,22794,16071,32347,25694,22489,7017,25649,19550]),(585641,[13352,24294,24665,12350,17823,17494,21898,18177,3463,23180,22181,12283,10017,6599,23849,17448,14856,24776,18608,22309,17710,17626,28157,19854,12849,24043,11918,19808,13553,18198,34108,18195]),(564502,[20342,10247,10862,20808,7423,13226,26772,22937,15201,14298,14357,12779,24296,19502,20301,19536,18633,18252,2855,17061,12480,34657,5623,26887,9894,12729,25069,22217,18369,24733,26383,15773]),(588188,[24105,22337,17507,11425,20338,23952,9914,18696,24424,24808,11949,13024,34300,9359,13130,19968,17487,12708,17702,13837,25826,14079,17277,18168,25306,15145,28679,15889,20749,4427,28712,12961]),(606154,[28654,35542,31675,20561,9654,13285,25576,13156,18477,21526,13609,22055,12446,23703,18244,24823,15651,13921,13857,10824,20174,14467,17832,20929,20525,22301,19045,24718,18611,15420,5476,19417])]
private def n0_1 : LNR := [(618296,[21760,20026,18160,18233,17693,20203,17587,16329,20122,17207,21931,17350,18375,15099,19862,20184,13942,21468,18724,24057,22382,23464,19216,21271,23780,18842,16544,18759,20049,23617,14021,18039]),(600126,[9015,19156,20327,22517,23723,15790,29219,3707,24028,11379,10819,34160,20181,20731,21674,10341,15029,29401,23283,16881,19368,19671,17047,17702,22375,16264,19633,18802,23547,10624,22391,11341]),(511448,[11672,13235,14283,19859,10436,10215,5196,25034,16025,20799,7548,21321,13335,12645,25455,8954,18737,13246,19432,25442,21515,13522,23425,18223,15574,19940,21543,7893,14494,20006,10077,12367]),(519470,[17673,15399,18100,21116,9833,7596,4651,20690,19795,18799,14019,19724,6629,19603,27677,8717,24326,12008,15584,26461,23772,13574,19703,13942,16714,17635,18427,11132,15068,17832,12913,10358]),(587082,[20860,22460,12349,20390,18631,16702,6155,12986,10482,19564,22000,23041,13095,21106,2141,24005,25062,27683,24663,15738,8210,26444,22939,15486,14885,21448,26381,17960,20021,20668,20646,12881]),(589544,[24760,26143,21484,21273,14310,15319,30297,15763,11540,17270,16316,23991,10283,23780,18664,29994,18062,10745,8308,17917,15080,11677,16973,19724,24104,25755,24537,24296,5773,13405,6674,25327]),(586496,[19231,29984,8717,20448,21744,31393,25757,29570,17406,13200,11013,16280,19780,16772,20130,18108,12936,10412,31299,19690,18847,20877,17922,4510,13345,14130,14556,13902,12182,21821,21545,18989]),(593367,[26734,8390,24768,10815,20219,12933,12071,30037,21779,10267,22371,15369,31847,28557,17347,21215,16847,26565,22018,16993,20026,19301,20414,19688,11041,18504,12888,20906,11793,7495,10925,23244]),(589567,[17707,13722,32068,15299,30284,19811,24006,18946,28811,19771,28992,21734,11056,13072,10204,15231,17557,12580,8751,15988,19688,18588,19184,12393,10640,15737,24948,11052,19269,24238,18819,19421]),(635406,[10943,15579,19858,29453,24479,17475,10172,18928,18729,31592,23787,25879,23870,24936,28286,19153,15513,10045,21761,8630,18634,18286,11594,27894,19681,20742,8690,24008,13857,28115,24364,20473]),(582437,[13801,23161,26380,5886,16565,18115,23008,14295,4805,16718,17457,9578,13659,9342,23042,9521,22914,23287,19168,23407,16411,13425,23280,23163,15369,28234,8006,23721,16094,20648,33612,26365]),(601211,[12638,14356,17258,23600,30473,17477,10343,27690,13094,27234,21440,25213,18041,25880,22177,25129,16347,12252,14806,15410,18038,11141,9132,25507,25191,10760,1315,21922,21104,26190,24229,15824]),(604701,[20692,26192,14631,23680,26451,30282,23955,23636,14197,12309,11183,12844,21927,21592,21557,18587,25426,11149,22875,11657,24401,31749,19789,2810,18932,12257,15683,10177,10192,22640,18673,22576])]
private def n0_2 : LNR := [(602677,[16070,20055,20661,20259,16145,20739,15427,15673,23601,18615,17086,17227,19602,15766,16233,21124,19249,18238,20581,27137,17824,18937,13517,20972,19894,15354,18731,17889,17787,22874,17890,21520]),(630151,[12618,15601,20281,23146,24328,14026,29087,14017,17224,8216,11693,30362,16553,23365,22521,9754,14631,22084,24280,25604,17096,26212,20843,24688,26099,18483,22883,16645,28718,6566,20585,21942]),(518916,[15495,17376,10605,15336,8731,7252,6181,23401,19520,19016,10798,24033,11989,15494,24613,12022,24022,17736,14101,20691,26323,17402,21688,21094,12473,23654,13802,6783,18218,17845,6332,14890]),(561913,[21507,8848,26004,12207,23663,14089,15200,24775,23428,12703,23401,13428,21989,22557,20688,26439,19497,27343,23470,18476,9109,14147,18952,12421,17852,12101,8743,21012,7898,6046,13785,20135]),(568741,[26941,16012,7663,17066,20195,25569,8775,11498,9575,26666,19404,25010,10890,18003,6101,19185,13036,21993,27107,19535,7723,24546,16916,15019,16077,27023,19739,20131,21458,16696,18689,14500]),(618633,[27381,30966,27730,13715,12370,16422,28067,19676,17796,17765,16817,22988,16584,25238,21482,22107,19960,11167,13891,17125,12034,13646,13116,20143,22906,31854,27522,19620,11374,20708,9457,17006]),(620883,[16973,12608,10164,10907,15498,23727,27047,10451,15722,21809,28676,16002,20320,21292,27007,33955,20861,24726,23488,13754,27619,14880,20257,18199,18316,14542,23784,9248,24749,22562,13087,18653]),(513519,[18557,14760,7770,16020,9941,11573,23365,20880,21768,17126,15591,7839,18011,23454,17496,13281,11258,14871,2568,13935,8326,23165,10569,22910,14247,7785,20318,23725,22062,21820,25059,13469]),(641358,[21119,22523,13894,10769,20285,23173,10793,25194,25666,23132,19093,21102,27600,11955,22491,19191,17764,12741,17064,19473,25099,11791,24631,17788,20020,19424,32684,28771,21483,7565,25934,21146]),(628406,[24512,16204,19467,24894,34154,9982,15762,21377,13174,26323,17923,27558,25408,25415,13452,18948,19659,10019,15876,14250,24997,8905,15177,29257,20706,14822,5211,18506,21893,31150,25611,17814]),(579615,[15041,22696,24933,7812,10892,23817,23277,19592,6454,16434,20313,11100,13800,8178,22084,8398,16192,20688,21982,22062,16982,13481,28035,22906,21917,22774,5530,21810,14692,23408,32989,19346]),(609545,[14803,7316,16703,21884,12726,21024,28254,11846,12198,27483,26500,6038,22771,21907,25411,25319,20084,18261,28191,16163,23397,8985,22226,17679,20700,15844,27706,10222,28061,21721,15065,13057])]
private def n0_3 : LNR := [(611670,[20687,19850,17003,19141,15950,20016,15905,17676,21283,20612,19620,17225,16271,17759,15238,17348,17739,22545,18941,24156,22440,19504,18916,19421,22732,14410,16012,23028,19631,21542,14633,24436]),(631075,[11013,20470,21890,16970,28489,12244,26582,15178,23380,7117,14417,31574,17164,22978,26512,8665,17390,27857,26631,18554,18394,20817,16458,19400,20544,13308,21347,19966,29152,15491,20998,20125]),(605800,[16483,11142,12550,18657,10050,26360,28953,9325,11204,27780,25526,17562,25502,22272,26831,26015,20501,22483,21482,21401,22444,9499,16231,13298,10007,14024,24409,12653,24194,17740,18172,21050]),(602765,[30048,11774,27420,8686,21485,10446,18917,24254,22965,24202,25302,12283,27341,26916,24579,18674,21022,25045,21867,24535,13642,22663,16007,14828,16122,19786,7227,15322,13159,10970,13192,12086]),(613819,[21207,18500,12732,15128,19559,23271,7112,14589,18299,21320,14382,26375,14051,31337,4151,22986,26635,21454,22363,17957,10354,26150,27196,20599,9608,26850,21901,18016,20623,17862,24011,17241]),(575613,[12215,29698,9570,21551,24579,28537,24072,19370,19117,12350,14266,15383,22596,20633,18905,22351,21062,10693,20282,19946,20997,25566,20994,2930,20675,12114,11770,15632,5765,17517,18574,15903]),(575995,[13436,29107,26097,8094,14153,12752,18733,14436,8195,15177,18516,15094,15648,6019,20704,20203,15487,24227,20307,15583,19980,20353,24219,26404,13314,22266,9394,15370,13737,21792,31898,25300]),(560422,[17003,13941,27807,19385,31487,18257,24142,19652,24075,23030,25400,20442,15908,12327,449,10484,14770,9795,13582,12470,22316,16269,21668,20654,5096,12075,21335,12261,19857,21629,13154,19702]),(613482,[20113,20108,17688,9418,19411,19945,6019,23043,23622,14807,23577,19484,26921,11162,17302,24344,19839,11314,17505,17128,28025,13388,14277,18045,23418,19626,32586,27696,24253,5075,27819,16524]),(573730,[21052,12043,5360,20976,5689,12776,30090,28014,31083,15286,15867,16401,17622,12351,16497,17234,21413,19091,10389,6034,8848,24386,13213,20492,22704,16916,21639,23608,16245,26425,27183,16803]),(563964,[22313,7678,24795,12779,21345,9161,17726,25219,24056,17767,20385,6910,28558,24459,17336,22040,14777,26967,21650,20742,11352,21245,15623,15231,23068,24343,6216,10887,11008,8143,11804,18381])]
private def n0_4 : LNR := [(600879,[21586,16719,17788,20107,19163,20919,18371,14636,22947,19524,15206,17556,19042,16357,17329,19267,13247,21904,15714,24056,21451,18536,17890,19170,23011,16208,15094,19499,17746,24380,16142,20314]),(593379,[15381,26744,14615,22831,23118,24290,23155,24849,17352,15989,10360,7118,20318,21694,17869,16134,23669,11131,29095,17440,25873,28392,14983,6583,19276,16841,18607,13680,8812,20803,16956,19421]),(636347,[15698,7072,15036,20980,12177,28564,23347,13467,15192,20004,22057,13413,22943,29218,25242,29279,22397,23922,22354,19027,29268,5520,27575,18396,10731,17412,25873,13175,24098,18053,23360,21497]),(587804,[23304,13078,23206,12372,21436,10005,17209,24772,17352,17202,28708,17279,32734,22311,20862,21233,19951,31179,22016,20712,8677,19387,20973,11099,15245,16798,7686,22027,13161,14770,8126,12934]),(608721,[29041,33101,27150,21349,6378,19313,29043,21036,13412,19869,16610,27005,16450,24248,17239,21367,9117,10893,16097,18342,13551,9198,17631,11621,19082,26855,21713,21672,19594,17809,11668,21267]),(632419,[19859,15320,17039,27064,28126,19761,15717,25512,12119,29511,23118,28860,19806,19298,26008,23408,19536,16091,18147,7550,21186,14785,6372,27132,22899,17201,11917,17421,13546,23396,28586,16128]),(568920,[18174,10729,9917,21541,3062,10489,27386,26371,27519,15362,17197,14546,21949,13428,17853,18265,18093,18065,9294,10080,7409,27237,16233,21760,16601,16088,24491,23874,18504,23497,27620,16286]),(577141,[14198,17850,30288,19977,32720,21603,19749,18407,22435,16658,33281,18538,6262,16557,9235,16237,13873,16843,4021,15951,20333,21715,21514,13579,7502,14896,26458,12524,17867,19881,17137,19052]),(535026,[10819,6337,27747,15146,27065,25391,22021,16123,21215,23911,26874,20268,16537,12813,0,6562,19033,9360,12025,10569,15901,18665,17746,20238,11648,16590,22323,13103,17037,19237,8483,24239]),(587115,[25629,18132,11973,18113,21812,21154,6770,7876,16385,19375,17181,22989,8163,21083,4610,29224,21784,18965,32735,18901,11444,25031,19328,20361,11497,24535,17466,24373,21905,20245,20438,7638])]
private def n0_5 : LNR := [(618720,[20884,17609,17788,20774,19505,21758,17541,17957,22922,17098,16416,16936,17687,15179,17608,19879,16674,23820,17165,26452,19664,16741,18336,19268,21384,19168,19101,21250,18059,25649,17405,21043]),(602497,[10443,18684,22509,21399,23740,17020,27847,13042,19620,4558,13805,33305,20913,19767,21142,11382,15503,23797,18358,25064,15504,23488,10327,18386,24798,18999,22083,11519,29818,8395,22486,14796]),(490631,[19396,14041,12405,19684,10830,12922,5989,17030,15760,17098,10272,23851,9977,9046,26486,13709,20794,12218,13573,23205,25534,15400,21078,18158,14201,15645,15142,9700,14704,12116,7409,13258]),(587123,[8379,18420,16194,19462,27074,13411,26688,11074,18991,8211,14728,25339,15811,21995,23534,4585,14025,31077,21197,16770,18625,21854,10746,20101,21919,25118,23370,19438,25707,9846,16197,17237]),(595425,[24571,32406,29733,18366,8422,19604,26751,20416,16174,18723,13418,21551,12958,26218,12946,23472,19158,13339,15926,15687,19102,8335,10811,22418,19184,24304,18861,25825,16616,15485,6558,18087]),(608209,[14765,12698,9917,11962,10504,22383,29231,8202,13696,26549,27515,15552,22145,25305,22911,30405,20529,23367,20987,18734,29421,12198,20461,14332,15920,17471,19221,12771,27718,21220,14690,15429]),(586409,[21898,14365,24927,8774,26484,15024,18445,22417,27690,17623,21721,17595,30747,14945,24192,28007,19706,22389,25747,20027,3305,21994,17601,19699,12124,15741,6700,18315,14534,10346,4243,19084]),(632949,[25761,23226,14355,14100,20767,15036,10763,18367,22894,22040,24314,12107,31783,13853,15881,14237,14878,10168,20647,18691,31325,17908,24437,24094,28018,20306,30940,27382,20796,6213,22582,15080]),(615821,[17425,19266,19217,14140,19301,22599,5265,19503,18702,22418,16218,18938,33621,15170,14779,18909,16555,9574,14487,18501,23685,15222,24519,15645,29126,18520,27298,29023,25551,5773,25056,21815])]
private def n0_6 : LNR := [(608433,[13601,21391,19871,19312,15254,22100,17652,21304,22484,22641,15030,17304,17200,16491,17795,20925,19270,23568,17943,23185,19357,22495,15356,21171,15958,16059,19034,21334,18705,19336,14812,20495]),(608000,[5538,15216,17862,22977,23265,12684,29448,13204,18372,12031,12991,27216,21458,23515,18626,7106,14348,17555,25322,25866,21028,22325,16070,23409,24298,25228,15997,19203,29231,9505,19214,17892]),(505729,[17456,13989,14069,21288,14290,8777,5808,21524,14293,14470,11079,24872,14421,10625,23378,11263,23128,16084,14485,19518,25548,11019,23745,15903,12406,15723,18811,12903,17546,21431,6266,9611]),(588904,[25355,19132,7689,19389,20804,17610,11640,8796,19260,21122,16250,21023,8454,22202,4523,25440,24488,18211,34146,16287,9442,22934,20486,17967,10673,26100,19615,23398,22185,19099,21168,14016]),(616124,[19567,25154,14017,22427,27512,23898,22998,25757,10882,11904,9075,12285,24358,23159,18922,14559,23521,13269,23755,16497,22783,32119,23127,3752,22706,12438,18121,19114,10891,29291,18692,19574]),(569332,[14328,5198,13348,16279,10683,30791,25203,8227,14458,25076,28200,14579,26920,19793,17321,18132,21517,20412,24981,8601,22940,9225,16367,16769,15634,16210,23298,10825,22597,18873,7234,25313]),(602798,[19971,15147,29476,16580,31436,22648,20743,15920,26691,19675,31518,21947,3568,16715,10844,12826,16314,16990,8003,14444,21710,21589,24979,13284,14990,8335,23214,16404,20296,23127,20487,22927]),(634345,[13528,21069,16346,28891,23649,18521,13542,23940,18226,31071,26154,32910,21929,20397,24557,21793,18498,17388,18779,7689,17068,15341,10680,27625,24124,15502,9786,13707,10338,24211,29486,17600])]
private def n0_7 : LNR := [(611600,[15954,16371,21778,20351,17482,25749,16673,18184,21062,19312,17667,15314,15946,16749,18155,19193,21075,21684,18031,25823,19303,18586,15479,18606,20600,18760,18160,24097,18327,22177,16179,18773]),(513404,[20347,12139,12416,19225,12221,13728,7946,23359,12341,15560,13210,28199,12941,4755,24375,14374,24873,13307,16066,21071,22932,16821,18597,18216,17438,18354,15969,9353,17360,17065,8100,10746]),(580546,[24911,8060,27046,11020,24358,10384,16041,27189,22010,15141,22627,10458,27596,25252,18579,25204,18291,26321,24110,20078,9636,20331,17889,14670,20042,18377,7411,15012,14286,9048,11787,17381]),(584069,[21620,29886,27448,17744,14827,18054,23944,20089,9308,11850,17146,20582,14529,25677,17559,27106,10774,12708,8876,13722,12991,11802,16435,20704,19661,29806,26416,23577,17201,21065,5789,15173]),(573463,[18915,31627,16890,21353,25236,28287,17678,20010,17052,15032,6545,5548,28712,22251,18819,11700,20061,12165,22773,13230,22507,24043,15642,5177,21572,15911,17660,8606,10497,22472,21012,14480]),(524925,[19903,13405,9535,19801,4877,12562,23062,18558,16814,16855,14615,6202,15792,20891,17953,18454,13581,19029,6494,11988,13812,30458,10987,23987,11415,5951,21710,27405,20856,17099,25587,15287]),(572772,[9954,24263,29581,10968,12721,13192,17930,14121,7198,15040,19054,12013,12059,9238,18985,15614,16345,20943,24013,15371,17941,18536,27537,24077,17759,20204,12393,20826,12223,19273,33172,30228])]
private def n0_8 : LNR := [(607229,[14302,19149,19246,19351,13292,23915,17425,20595,22679,21648,19550,15778,17991,17487,16078,16210,19836,22946,18612,24718,20037,18489,15618,20022,18964,19376,16218,22496,19198,21760,15248,18995]),(585248,[18762,25941,14921,24146,24659,26844,25063,21670,13616,12707,9818,11104,24181,21524,15722,15865,21488,6504,27550,19736,27079,27458,16698,6543,17592,11458,13817,15398,7935,22992,18007,18450]),(595592,[25906,8483,23472,15896,24580,9968,15043,34454,14521,14409,28439,17204,25667,27914,16912,23925,18701,26363,19026,25246,12189,16344,17812,15723,20957,10352,8898,21610,15209,9978,15476,14915]),(582226,[26008,20438,13318,16368,17178,22258,7395,5608,14440,15634,19046,20763,6516,24522,5988,26991,24793,20055,29376,16374,6324,27883,19643,19887,17455,24351,12950,18809,24950,21712,22320,12873]),(622656,[11283,13428,24901,31784,26350,13649,9761,14454,17883,29665,17883,25194,23283,21957,28417,22333,14276,12001,19318,11270,18084,18705,10077,24799,17652,20578,9932,26146,14092,26651,25999,20851]),(604454,[15184,8023,31668,17660,32882,22525,24036,22794,30874,17578,24490,21080,7727,13228,12717,19045,16557,9534,11746,17690,17850,18753,23503,18535,10339,21367,24602,13784,16459,22588,17393,22243])]
private def n0_9 : LNR := [(625756,[19803,18661,17574,22418,19304,23740,18213,17626,21663,20084,20194,15799,17901,16484,19357,19761,17074,20722,16763,24129,17976,21976,22620,25983,21572,18415,18550,20361,15977,20838,14468,19750]),(490119,[18017,15547,14202,23470,8954,15742,2251,16969,16128,12059,15814,18537,11106,9159,27044,9292,30530,12394,14147,15812,19398,14292,19744,16827,19940,19042,13472,6343,20014,14570,5360,13943]),(526200,[22700,13685,13443,25221,7591,11208,5079,21988,24437,16932,16390,18141,11290,10810,29228,10776,18585,11078,14513,18052,26548,18367,24809,13630,12239,26734,9897,9609,20517,11866,13286,17551]),(612827,[25014,28074,31785,24341,11358,17520,22828,20077,6293,19961,12812,21716,16688,23089,18113,23737,16601,13144,10603,16454,11141,12127,17791,12878,27014,26311,26212,24869,22686,16556,7799,27235]),(633779,[15008,16856,18453,10929,18360,26057,5948,21815,21815,15489,14732,22670,32889,25568,13422,21498,20326,19683,10015,19113,29552,14628,26206,20427,17141,23185,33235,24654,18105,6602,28924,20474])]
private def n0_10 : LNR := [(595771,[20499,20249,19814,19421,19625,20780,16867,14846,18837,16313,17920,14913,21008,14346,16976,20129,19818,18970,18499,25691,17481,18330,9061,20375,17829,17585,18575,18847,20978,21402,19552,20235]),(603617,[6006,20435,21411,21165,23412,12534,26478,13347,26830,9838,3903,30208,13907,21942,23339,9035,16383,31523,24852,18296,20467,21999,13605,21518,28662,15400,21592,14663,28526,7299,18198,16844]),(597422,[29853,11144,28140,11282,19214,10703,17016,24666,25365,7070,24368,18756,26716,26968,21117,20844,21003,27829,28249,17136,15074,16782,18394,14628,11882,14034,8609,18866,11727,10423,14745,24819]),(532233,[20282,10390,1639,19572,12354,14705,28591,16174,23120,17279,13938,11495,14680,19262,18442,16054,15943,14038,1961,16839,7494,24964,19159,25052,19164,13265,15941,24568,14104,15119,23434,23211])]
private def n0_11 : LNR := [(595446,[18153,17082,17788,20947,18382,18795,18760,18594,17489,26511,16369,17301,16378,16383,18087,17414,19276,17705,16820,19800,15754,20188,23612,15434,23994,13428,19074,25045,18098,17200,16713,18872]),(628650,[13782,7440,11868,18244,12969,23476,32299,7909,17662,21451,24105,17236,19725,28960,29695,29302,18024,23513,26228,21000,23811,3482,28321,18185,18831,14748,29547,9988,20227,24378,18718,13526]),(575722,[16396,24575,22060,9966,6589,21175,24043,25839,6459,15749,25155,16624,15019,7608,15099,9227,4170,20259,28705,23272,18219,11573,26463,20940,15981,20496,12917,21732,14894,23460,31813,19245])]
private def n0_12 : LNR := [(613720,[15266,22881,18112,23599,19472,20550,15368,21263,20560,16333,21458,13782,20450,18412,17186,20335,20611,24164,15735,20643,17654,18111,18833,21413,14526,23326,19035,15689,22033,19653,18290,18977]),(606190,[34405,33880,24505,15867,18721,14457,28704,15589,10205,15869,10534,24978,18730,22338,15788,25450,18015,12356,11567,15786,17888,8792,14579,23188,14731,23238,21004,19038,23280,21148,10786,20774])]
private def n0_13 : LNR := [(617835,[20199,22414,17272,18124,18224,18376,16382,19221,24457,19369,20179,15078,16806,16894,21258,16262,22175,24356,17291,20595,17734,17001,14248,14989,19588,21495,20371,20228,22087,23602,20569,20991])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 16384 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 268435456 18493 10943713568 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 268435456 18493 10943713568 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 268435456 18493 10943713568 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,6,7,8,11,12,13,15,16,20]
private def cSh1 : LNN := [[11,0,1,1,0,3,4,5,8,9,10,7,11,2],[0,11,0,1,1,2,3,4,7,8,9,8,7,3],[1,0,11,0,1,6,2,3,11,7,8,9,8,4],[1,1,0,11,0,5,6,2,10,11,7,10,9,5],[0,1,1,0,11,4,5,6,9,10,11,11,10,6],[3,2,6,5,4,11,0,1,2,3,4,11,7,8],[4,3,2,6,5,0,11,0,6,2,3,10,11,9],[5,4,3,2,6,1,0,11,5,6,2,9,10,10],[8,7,11,10,9,2,6,5,11,0,1,6,2,11],[9,8,7,11,10,3,2,6,0,11,0,5,6,10],[10,9,8,7,11,4,3,2,1,0,11,4,5,9],[7,8,9,10,11,11,10,9,6,5,4,11,0,2],[11,7,8,9,10,7,11,10,2,6,5,0,11,6],[2,3,4,5,6,8,9,10,11,10,9,2,6,11]]
private def cU1 : LU1 := [[(2,5,7,20000),(3,5,7,20000),(2,8,10,20000),(3,8,10,20000),(3,8,10,20000),(2,8,10,20000),(3,5,7,20000),(2,5,7,20000),(2,5,7,20000),(2,5,7,20000),(6,10,11,20000),(6,10,11,20000),(3,5,7,20000),(3,5,7,20000),(3,10,11,20000),(5,11,12,20000),(5,11,12,20000),(3,10,11,20000),(2,8,10,20000),(2,8,10,20000),(2,8,12,20000),(2,8,12,20000),(3,8,10,20000),(3,8,10,20000),(6,10,11,20000),(3,10,11,20000),(3,10,11,20000),(6,10,11,20000),(5,11,12,20000),(2,8,12,20000),(5,11,12,20000),(2,8,12,20000)],[(4,5,7,20000),(3,8,10,20000),(4,8,10,20000),(3,8,10,20000),(4,8,10,20000),(4,5,7,20000),(5,8,12,20000),(5,8,12,20000),(5,9,13,20000),(6,10,13,20000),(6,10,13,20000),(5,9,13,20000),(4,5,7,20000),(4,5,7,20000),(3,8,10,20000),(3,8,10,20000),(5,8,12,20000),(5,8,12,20000),(5,9,13,20000),(2,10,11,20000),(2,10,11,20000),(5,9,13,20000),(4,8,10,20000),(4,8,10,20000),(6,10,13,20000),(2,10,11,20000),(2,10,11,20000),(6,10,13,20000)],[(4,5,7,20000),(4,8,10,20000),(4,8,10,20000),(4,5,7,20000),(5,7,9,20000),(5,7,9,20000),(4,5,13,20000),(5,10,13,20000),(5,10,13,20000),(4,5,13,20000),(4,5,7,20000),(4,5,7,20000),(5,7,9,20000),(4,5,13,20000),(5,9,12,20000),(5,12,13,20000),(5,9,12,20000),(5,12,13,20000),(4,5,13,20000),(5,7,9,20000),(5,9,12,20000),(5,9,12,20000),(5,10,13,20000),(5,12,13,20000),(5,12,13,20000),(5,10,13,20000),(4,8,10,20000),(4,8,10,20000)],[(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000)],[(5,10,11,20000),(5,10,11,20000),(5,10,11,20000),(5,10,11,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(301151,[13293,10864,9375,12578,9804,12691,12074,13131,13007,9766,9629,11586,10977,11700,9029,11900,12527,10395,11400,13550,10382,11618,15466,10728,10186,13495]),(300569,[7530,10864,15665,6355,10080,6867,15522,6747,13939,8817,8541,13199,7743,13633,13756,15094,8288,15788,8113,12603,14751,17528,13072,13090,8446,14538]),(323261,[16749,18568,14308,14301,11870,10075,15018,5340,9890,7241,11210,15256,17881,11044,9523,8339,16847,9898,11810,11813,15748,15772,9556,8173,14972,12059]),(320221,[15358,17608,14480,13857,11279,6410,13683,6268,10301,10062,9522,12441,19376,13408,7456,9530,13602,8446,13346,10648,17008,15532,12151,12461,14443,11545]),(290721,[5657,11439,14759,7287,9851,9816,12774,6889,14358,4765,11330,13758,9187,12761,12389,14310,5006,15588,7422,12346,12391,16441,11883,12752,10689,14873]),(329495,[11208,13244,17549,12116,16541,13113,5851,16240,7970,13856,15010,10785,13534,10319,13383,12304,12786,11677,11785,9952,1913,20657,14849,13709,12224,16920]),(310214,[16471,9070,16687,5595,7539,13807,13216,10847,11696,10473,16153,5870,9125,16858,9998,11343,13240,10225,14801,11466,11476,6630,10355,14720,19010,13543]),(272069,[8988,10756,12773,13157,9692,11274,12391,14519,4925,10539,9554,11183,9533,10650,13850,10403,7792,4312,14947,7294,14557,9404,7215,8270,7657,16434]),(324064,[6048,14153,7259,17596,11585,11127,14954,12554,22252,15773,15596,8526,11532,8353,13701,9667,12196,11542,11904,10597,11777,10570,8944,12816,16260,16782]),(302713,[9701,15744,11258,14951,8538,15094,7720,15104,11229,14557,13927,9315,7648,13975,6706,16409,13656,14906,9253,7923,16529,13796,10322,8006,11051,5395]),(272383,[5340,9584,13817,9396,16611,10213,5428,11984,12435,10905,7006,11909,9662,6142,5567,5896,14875,13190,12261,15304,13095,7134,9195,14251,11569,9614]),(319671,[11506,12055,16928,15331,9927,12772,11108,10199,13187,13180,8470,13958,13497,9313,20290,15750,13305,11752,11702,11683,11148,3931,17351,11126,13105,7097]),(299183,[14752,16523,3340,10885,16084,11125,10126,12299,10671,9718,8667,13502,6980,14333,15664,11613,7369,10820,14052,12185,9791,12045,10913,13644,16430,5652]),(271469,[14245,6422,5536,9333,7256,12364,10841,5427,7086,13970,14081,13383,14161,6530,11122,9335,10862,16153,9748,6646,9137,10468,11817,13385,11045,11116])]
private def n1_1 : LNR := [(312373,[13271,11028,10612,11232,10657,14790,12291,12888,13221,10819,12711,11959,10438,10247,11838,9975,12500,9848,12800,13093,12199,14432,15659,10714,10677,12474]),(301715,[7144,9528,12838,7058,6823,8008,10084,6509,14657,8678,9439,8869,10399,14524,15884,16573,8224,15811,14044,14043,15278,18883,11197,14939,10248,12033]),(320589,[13674,16565,14602,13764,12694,14080,14331,5193,10047,10219,10108,12759,19433,12952,11949,8120,14174,6645,10669,7574,17111,15515,9515,16145,13894,8857]),(311135,[14904,17096,14089,15167,12677,9462,12924,4083,11474,6982,11028,13388,17153,13254,8409,7532,17354,7799,11892,8797,15272,14398,9606,11630,13618,11147]),(274521,[15662,10165,3333,10103,6278,9056,6614,6434,7688,12023,19660,12939,13811,6807,11818,11912,10617,12793,6613,13099,10462,8185,10991,14279,10919,12260]),(328465,[9164,12061,13457,16126,13634,12963,9914,15380,4706,13699,10916,7084,13908,14087,14249,13536,17212,14709,10511,12064,6148,16274,13220,15316,11607,16520]),(293236,[15989,7418,16082,5965,13144,10439,15543,11157,11398,10651,15001,5253,8263,13516,9157,11393,13546,9880,10554,11846,9259,8496,9781,8163,19552,11790]),(314596,[13633,13251,16436,15805,5898,11957,10468,11226,13679,11784,6911,13301,15127,10043,19236,14959,11923,13284,12039,13956,9751,4127,16644,9091,13246,6821]),(322206,[8739,12698,6496,14928,10564,10163,16626,15702,19942,13487,11746,12844,14897,6998,12258,14802,11101,11567,11022,9708,11230,11432,7236,11727,17167,17126]),(317605,[12503,17350,14588,14549,9410,11847,10014,16292,11299,16578,15575,15597,6293,11354,3324,17757,11774,15340,9041,9162,16142,13302,10976,7932,11245,8361]),(316614,[8087,15440,7179,12690,11921,12687,17772,12296,20039,16531,11673,9261,14167,8350,12199,12654,11283,11565,11838,10184,8304,11332,6854,12314,13727,16267]),(302954,[10668,10288,15773,15671,8173,13618,11142,8741,13744,8790,9402,14305,11460,11076,16601,16430,13521,11500,13968,8626,7802,3461,16535,11081,12141,8437]),(321015,[11086,10507,14958,15072,14875,11181,5817,15652,6752,12557,10726,10311,12043,14072,14764,12274,17726,13733,8217,10150,4261,17943,12202,13060,13884,17192])]
private def n1_2 : LNR := [(309309,[12540,9397,12846,11621,9691,12883,15251,14294,11351,13036,9046,13172,12095,10299,11513,10200,11555,11061,11424,12669,10755,13863,13680,12946,10800,11321]),(294143,[10533,13294,16060,8046,9759,8723,10936,7582,14821,5737,9512,9382,8848,10007,15577,15562,5547,16677,9188,12175,12755,16868,10431,15202,7827,13094]),(320494,[14673,15983,13029,14120,12914,12853,12786,5152,10720,9051,10151,11866,20417,13132,9286,10184,13209,6847,11995,7469,18210,16646,12486,11988,14368,10959]),(319850,[12330,5813,9853,13226,15331,8743,12418,16398,13723,9416,17267,14021,17479,18887,9623,10999,9538,16777,15955,15570,13571,9098,9005,10861,4048,9900]),(273509,[16450,9330,6641,11925,9449,6834,11329,6070,5505,15649,17496,9885,12445,4647,11190,10825,10236,13496,7053,11970,9241,8885,11852,14904,10076,10126]),(335918,[11519,11257,14643,14915,16515,13762,5014,12733,8195,14909,15330,10247,10705,14894,14812,11733,15928,11244,10506,11863,6508,17561,13801,15907,13056,18361]),(290276,[13284,16982,5081,10618,14999,10155,11950,15509,9094,6625,8355,14389,9147,14000,12932,9872,5810,11175,10420,12571,7778,10259,10553,14466,18006,6246]),(302036,[12504,11830,17131,15071,10691,12233,8375,9455,14746,10937,9957,13000,14410,8959,19094,15214,12246,9201,11354,11144,7389,5830,15307,7073,12683,6202]),(320260,[8156,12376,3949,13979,11168,11900,15023,15699,21471,11965,14202,10698,12713,6165,13571,12914,13518,12061,12194,8314,12930,12337,9305,10370,17020,16262]),(305957,[10681,15207,14134,15287,8182,16696,9439,14480,11727,15082,15014,13879,6323,12769,4198,16684,9471,13320,9873,7329,13969,12985,9458,11632,11143,6995]),(314088,[6470,15004,8078,15210,11379,10982,17575,10674,20340,16194,12363,9208,12802,8938,12227,10068,12722,12561,13202,9463,7441,10138,6754,11751,14621,17923]),(301215,[16263,10731,16622,2201,11940,12427,14690,13764,12260,11768,14344,3298,10889,15033,11029,11855,13677,9113,10645,9887,10770,5868,11914,12337,16896,10994])]
private def n1_3 : LNR := [(300633,[12899,11016,11093,11666,10017,12526,14142,12860,13352,11942,9670,12152,10654,11915,9775,10670,12250,9300,10738,13935,10265,11733,13923,13437,8186,10517]),(292596,[9663,10045,15038,8805,10871,9154,11910,5955,15166,5610,9686,12065,7346,11475,14669,15937,6283,14983,8465,12765,13487,17114,9731,13545,9344,13484]),(269770,[8545,7886,11397,12410,8725,10429,9715,12375,5810,13435,8267,11376,9825,12546,14151,11677,7465,1889,18084,7330,15599,10449,9663,7013,7061,16648]),(327031,[13528,7047,12560,14321,17427,9592,12217,15636,14246,10563,18757,12831,17221,17098,13269,10647,9163,14333,12977,14738,13904,8701,7642,12244,7150,9219]),(275279,[14968,10827,6778,7715,8817,9439,9778,7459,7259,14728,18301,10088,14100,3662,12196,10510,11795,12744,11199,9475,8560,12216,12228,12510,8245,9682]),(289705,[7310,12482,14180,8747,17780,12712,4396,11717,12060,12423,8098,13945,12398,5975,4463,9328,12610,13110,11667,15902,12970,6574,11096,12248,11928,13586]),(287429,[12881,16190,5362,9591,17041,9346,10516,12923,10394,8789,9639,13735,7583,15647,13571,8111,6622,10378,12122,10758,7411,11929,12509,10909,16847,6625]),(327931,[11043,12795,15910,15364,8698,13379,10191,10898,14079,12138,11062,13685,14116,8692,21693,14425,13015,12787,12638,15703,12733,5328,18328,7481,13776,7974]),(279684,[6236,11232,12338,8777,15247,13470,5165,11910,12190,10683,6270,12445,11695,6471,5496,7597,15197,15012,13264,14980,12961,6604,8109,12882,12261,11192]),(307659,[13716,14236,14339,14080,10601,14376,10809,14474,11705,18673,12144,9901,6712,12968,5423,14379,9672,16931,8837,5714,15132,12613,12411,8042,11695,8076]),(275108,[9365,10964,11262,14087,10161,10942,12155,16081,4422,9054,10198,9937,9356,11006,14293,10804,8542,4207,13020,7611,16265,8208,8899,9815,8190,16264])]
private def n1_4 : LNR := [(299883,[13568,10623,11211,11344,9544,13033,11986,12988,14642,11738,10264,12682,11206,11925,9665,9803,11158,8466,11384,13612,9672,12931,13548,12049,9398,11443]),(306196,[14443,7027,17707,2626,10078,10800,15177,12771,10948,12554,15288,5768,9107,16281,10187,12596,15348,8817,14074,12590,10290,8344,9858,12376,20755,10386]),(271289,[10055,12056,12232,13083,6609,10795,11689,15034,4962,9687,9305,10060,9207,11012,15437,6205,9221,7134,14599,8287,16232,8225,7292,9029,7130,16712]),(321786,[13239,8255,11590,15008,16456,9196,13542,13581,12339,11006,17432,11856,17794,17748,11149,12330,8218,15008,13133,14600,12627,7580,10002,12191,5172,10734]),(308827,[10726,15224,13232,13602,8219,12523,10216,17786,13291,15159,14152,13204,5677,12664,5631,15112,13000,15453,9442,5913,17086,12837,11231,10920,11456,5071]),(290331,[7576,12551,11790,6665,17253,14485,5275,12529,11320,10866,8656,13240,12980,5890,5607,10452,12503,13098,13093,15717,14028,6636,10702,11872,11908,13639]),(297552,[13490,18069,5104,10336,15247,11145,11264,13260,7108,10320,8446,13796,8435,14553,16209,9980,7482,11344,14004,14651,7652,13814,9334,11030,15925,5554]),(289306,[12232,16294,3867,12082,16037,10371,12697,11471,8912,9265,7070,9938,6858,14751,12099,10417,7038,13859,15014,10347,7383,10718,15541,12896,15098,7051]),(295293,[8215,10367,12871,8293,18569,13970,7096,12423,10707,12293,6536,12961,12080,4891,6123,12130,13576,12422,12822,15556,14562,7992,10230,15339,11653,11616]),(323294,[12980,7981,12175,13777,16421,10633,14101,14340,13584,9797,16711,13019,17194,17085,12285,10134,9934,16969,15187,13676,12486,9093,8185,10535,5031,9981])]
private def n1_5 : LNR := [(317226,[12704,13362,11280,10908,14258,10718,13691,12544,12879,12957,12947,13913,10137,10976,14907,11432,14281,10009,9869,12087,13860,11537,12601,10591,10817,11961]),(288713,[7250,12251,14107,6759,9704,10208,11823,5206,14431,9206,10375,7495,8749,13010,13351,12615,7776,16040,7190,17122,12576,18838,12597,9210,7727,13097]),(315889,[14721,17860,14332,13682,10448,10467,13382,5027,10667,6012,9621,14811,20879,13982,7534,8358,15368,8630,12860,7298,15412,15618,11064,12340,14630,10886]),(266609,[12768,7375,8229,12860,7982,8483,13598,4089,5580,10015,17106,14725,9427,4386,10589,12106,12834,13825,9042,9249,8467,7508,11612,14736,8873,11145]),(324219,[8696,11303,15388,15761,13588,11473,8488,14395,7912,17698,9607,10999,11790,16558,12816,9200,17197,15035,7356,9907,3708,14761,13142,16883,11701,18857]),(307669,[23292,9802,16237,7362,15374,12311,14868,13368,12517,12248,10019,1664,8934,12183,9063,13337,9811,13263,10185,6790,12291,6773,12469,13537,17302,12669]),(299788,[13590,14098,3460,11688,16617,14766,14347,7336,8098,11935,5936,13440,7346,17698,13089,11166,7734,12382,16634,14556,7651,12717,10877,10225,15110,7292]),(307613,[8836,13007,16417,15372,5325,12872,9917,11508,12643,11020,7883,10218,16176,9586,19183,14721,13775,14199,12646,13388,10108,4138,18198,8590,12164,5723]),(325348,[7667,11832,5541,15403,10662,12061,16228,15417,21320,14163,12391,9220,15614,6085,11655,14325,8423,11660,13412,9833,11203,15549,7480,12856,19194,16154])]
private def n1_6 : LNR := [(308373,[13164,10321,10462,10429,12766,13393,13730,13574,12727,12353,11831,11799,9641,10228,12226,11884,13673,7954,11648,12981,12112,13353,14062,11830,9484,10748]),(287280,[5457,13267,14516,6419,10557,6627,11239,6621,15634,7437,11711,9279,6194,12810,14721,12152,8939,15543,9477,12483,13805,16624,14105,12170,7277,12216]),(317604,[14355,5453,9748,14215,17379,12305,11179,13122,14524,10575,16471,11528,17760,18141,12157,11194,9462,15377,13242,12332,12705,10733,7965,8910,6313,10459]),(267471,[13338,6301,3789,9786,7258,9073,9635,5026,5916,13122,16757,12921,14368,7556,11539,11919,12636,12609,7717,10011,10115,10986,12303,11192,11374,10224]),(337620,[11543,10631,13299,12794,14107,10693,6354,16504,7767,12767,10990,14326,12669,15639,16616,12862,19730,15320,7994,8304,6975,16502,14931,13917,14478,19908]),(283587,[7630,9110,14628,8047,17130,11472,4935,13159,12346,11759,6537,13215,12428,4896,6068,9526,11948,11984,13718,14348,12703,8685,8744,15783,12525,10263]),(285996,[10246,14943,5455,12253,16467,13814,12775,10620,8167,10115,9215,13410,7814,15969,12100,9403,4256,10810,12288,13404,5248,11572,11895,11490,15959,6308]),(308815,[9863,17224,13783,11392,7858,12730,10100,14633,10044,17602,14899,14451,7603,13846,5809,18793,13614,13665,13432,7316,13824,13068,9325,6626,10387,6928])]
private def n1_7 : LNR := [(303941,[12862,11283,10471,12045,9130,13324,13334,13236,12844,10639,11227,12094,10275,11748,9480,10386,13455,9409,11195,14906,10817,12322,14184,11968,9184,12123]),(268524,[8637,6397,11877,14771,10081,9565,10984,13576,5799,11705,8277,10503,8609,10956,14053,8880,6472,3887,16018,6803,15548,12125,11118,8378,9405,14100]),(323336,[12276,6226,10978,13838,17496,8748,13506,14747,13011,10184,17524,13570,16765,16940,11728,11502,10605,15783,15673,13120,12368,10160,11102,9944,5938,9604]),(265973,[13452,9435,6245,6685,5879,8129,8533,8848,7476,16068,15919,12442,17654,6717,13390,8105,10565,12444,5442,8849,8973,11320,13569,11133,9444,9257]),(301503,[12583,14759,13359,14389,8443,13485,8374,13686,11788,16796,11843,11616,7616,13712,4885,18850,10205,14129,10230,7997,14219,13731,9951,7979,10293,6585]),(289311,[7862,10981,12091,6545,17022,12786,4367,12275,12146,11715,7581,14460,12600,6394,5587,11084,13361,12425,14467,15688,13826,7615,9479,12550,11769,12635]),(287314,[7010,12055,13136,8654,17279,11571,6865,10699,10754,13674,6100,12247,12406,7142,5229,9336,13937,12888,12046,16497,14473,6250,9968,12927,11755,12416])]
private def n1_8 : LNR := [(305152,[12807,12057,11771,11033,12205,12495,14955,13623,11554,12925,11056,10942,10766,9986,11906,10703,13753,9379,10781,15052,10696,13091,11372,11530,8484,10230]),(287384,[7557,12808,15432,6833,9086,9668,11355,6851,14182,8972,10240,9441,9290,14899,15088,11805,6088,15508,3982,15272,14310,15480,9185,11300,8968,13784]),(315700,[14373,17742,13993,14189,13944,12154,13309,3192,11225,5533,9864,11732,19322,12882,9768,10052,17191,6866,12909,7526,16616,16307,9387,13244,12870,9510]),(328191,[10707,6392,10371,10944,16758,13964,13032,15910,11914,9035,19951,14291,17868,17407,12831,11848,10399,14397,15759,12762,14146,9489,9791,10191,8429,9605]),(285087,[15391,9135,6702,11840,4987,11202,10344,6916,4843,13384,17641,13630,13691,3391,11845,10087,10852,16271,10729,13231,10235,12096,10177,11817,12390,12260]),(307280,[13943,18765,2427,10651,17071,10782,12602,9720,9801,11823,10241,15597,5671,17309,14467,10077,8197,11736,13091,13123,8839,9656,13849,12246,15049,10547])]
private def n1_9 : LNR := [(303432,[12651,9721,10721,11670,9561,13740,13186,14016,12306,11447,9679,12257,11882,11958,10364,10648,11980,8645,10381,14890,11543,13331,13883,11934,10367,10671]),(281771,[5976,11084,14189,5285,8303,9911,14353,6236,14462,6588,7890,12070,8862,15079,14324,16137,9233,15580,6609,12485,11369,13976,8079,13938,6995,12758]),(275552,[10812,10957,12516,13732,9793,10404,12474,14483,5294,9711,10793,10529,6640,9114,15283,9524,9801,5723,16079,8876,14576,9850,6378,8687,7466,16057]),(323585,[13696,6561,13374,16139,16004,9241,11516,14787,14274,10317,16883,12396,17115,15837,12804,9570,7908,15695,15846,14039,13072,11243,8363,11854,6880,8171]),(294996,[7470,11170,10474,8510,16535,13543,4372,10335,11800,11680,9403,12565,11299,6943,7291,10612,15175,12847,13148,18596,15923,6178,10438,11778,12904,14007])]
private def n1_10 : LNR := [(299006,[11706,10027,12100,12334,9881,13829,12562,10906,12921,12548,9252,13721,12513,13299,8602,10579,10127,10183,12462,11560,8272,11717,12811,9930,12456,12708]),(309556,[16318,8493,15730,5571,7930,7434,12479,10588,11868,12493,15700,3689,9042,16365,10267,13015,13725,8895,17185,14413,12145,9405,11253,14614,18173,12766]),(272394,[9310,8328,10985,14600,11234,11205,11922,11395,5226,12636,9946,9403,7026,12405,14998,9815,7655,2483,14530,9002,17604,9185,9535,10423,5780,15763]),(316489,[6323,16553,12518,14591,7143,14909,12689,15264,8190,16925,15034,10179,9618,14732,5793,16596,11937,15430,11529,9750,15539,13668,13070,11444,10725,6340])]
private def n1_11 : LNR := [(308633,[12837,10073,10837,11891,10332,13139,13331,14446,13147,11689,10720,11597,10759,10402,10779,9556,12678,10457,11173,14408,12504,14089,15222,10605,10774,11188]),(308980,[8342,14081,16008,5233,10856,10044,12566,9000,14372,8587,12065,14017,8061,11778,16380,13308,6199,16878,7870,13622,13733,16568,12192,13469,8888,14863]),(268302,[14486,6469,4958,8216,8533,9952,8826,6555,8860,16263,16087,13653,13450,5934,12250,9051,11609,13061,8502,5918,9661,10733,13560,13430,8631,9654])]
private def n1_12 : LNR := [(305418,[14780,11427,10984,11236,10391,14627,12058,12809,14520,10515,11368,10779,11147,10860,10415,9766,11916,9424,11402,13554,10800,13059,14274,11385,9679,12243]),(315647,[12712,4839,10982,14721,17559,10064,13397,15773,13448,8889,18270,15205,15598,16187,11611,10581,9295,14725,11500,13211,13535,8489,9647,9325,7403,8681])]
private def n1_13 : LNR := [(296216,[12530,10618,10321,11967,8653,12076,12573,12387,13318,9784,9984,12455,11270,12687,8473,11351,13524,9149,11919,13543,9158,12203,13027,11948,9519,11779])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 67108864 11646 3526362216 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 67108864 11646 3526362216 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 67108864 11646 3526362216 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,4,5,6,8,9,10,11,12,15,20]
private def cSh2 : LNN := [[11,0,1,1,0,2,3,5,6,7,8,9,7,2],[0,11,0,1,1,6,2,4,5,11,7,8,8,3],[1,0,11,0,1,5,6,3,4,10,11,7,9,4],[1,1,0,11,0,4,5,2,3,9,10,11,10,5],[0,1,1,0,11,3,4,6,2,8,9,10,11,6],[2,6,5,4,3,11,0,1,0,2,3,4,7,7],[3,2,6,5,4,0,11,1,1,6,2,3,11,8],[5,4,3,2,6,1,1,11,0,4,5,6,9,10],[6,5,4,3,2,0,1,0,11,3,4,5,8,11],[7,11,10,9,8,2,6,4,3,11,0,1,2,7],[8,7,11,10,9,3,2,5,4,0,11,0,6,11],[9,8,7,11,10,4,3,6,5,1,0,11,5,10],[7,8,9,10,11,7,11,9,8,2,6,5,11,2],[2,3,4,5,6,7,8,10,11,7,11,10,2,11]]
private def cU2 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(7,11,12,20000),(7,11,12,20000),(2,9,11,20000),(2,9,11,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(1,10,12,20000),(1,10,12,20000),(3,9,11,20000),(3,9,11,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,10,13,20000),(6,11,13,20000),(8,9,13,20000),(5,10,13,20000),(8,9,13,20000),(6,11,13,20000),(8,11,12,20000),(8,11,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,13,20000),(5,10,12,20000),(9,10,13,20000),(9,10,13,20000),(5,10,12,20000),(5,10,13,20000),(4,9,11,20000),(4,9,11,20000),(6,11,13,20000),(8,11,12,20000),(8,11,12,20000),(6,11,13,20000),(3,9,11,20000),(3,9,11,20000),(8,9,13,20000),(9,10,13,20000),(9,10,13,20000),(8,9,13,20000)],[(4,9,11,20000),(4,9,11,20000),(5,11,13,20000),(7,9,13,20000),(8,10,13,20000),(5,11,13,20000),(8,10,13,20000),(7,9,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(5,11,12,20000),(9,11,13,20000),(9,11,13,20000),(5,11,12,20000),(5,11,13,20000),(7,12,12,20000),(3,9,12,20000),(4,10,12,20000),(4,10,12,20000),(3,9,12,20000),(7,12,12,20000),(4,9,11,20000),(4,9,11,20000),(7,9,13,20000),(9,11,13,20000),(3,9,12,20000),(9,11,13,20000),(3,9,12,20000),(7,9,13,20000),(8,10,13,20000),(4,10,12,20000),(4,10,12,20000),(8,10,13,20000)],[(7,9,12,20000),(7,12,13,20000),(7,12,13,20000),(7,9,12,20000),(7,9,12,20000),(7,9,12,20000),(7,12,13,20000),(7,12,13,20000)],[(7,10,12,20000),(7,11,13,20000),(7,11,13,20000),(7,10,12,20000),(7,10,12,20000),(7,10,12,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(55646,[2336,1849,2023,1989,2103,1935,1869,2620,2189,2034,2053,2091,1832,2171,1792,2382,2990,1954,2361,2051,2153,1729,2253,2041,2373,2473]),(52347,[3437,1886,1500,2245,2027,1753,2779,3004,2364,1884,1920,1824,2135,2326,993,2071,1089,2696,2186,1993,819,2220,1891,2495,1096,1714]),(50334,[2701,1193,1775,2591,1558,2151,1973,1625,2797,1324,2025,1850,1199,2090,3168,2386,1666,1946,1233,2365,2772,1961,1209,574,1641,2561]),(50561,[2776,1272,1936,2471,1295,1873,1652,1671,2688,1304,1962,1851,1502,1751,3131,2564,1608,2483,1398,2241,2605,2163,1019,683,2298,2364]),(51936,[2957,1685,1819,1907,1564,1934,2486,3161,2401,2121,2051,2099,2001,2693,659,1893,1015,2812,2395,2105,684,2643,1625,2071,1548,1607]),(56975,[1693,2721,2314,2545,1499,2498,2252,2537,2680,3521,2444,1688,1331,1938,2588,2934,2233,1582,2175,1698,2628,2705,2321,2186,1627,637]),(54534,[2601,1975,2676,1979,3269,1286,1852,1412,1897,2701,2032,2043,1785,2989,2229,1438,2087,2421,791,1035,1994,2643,3267,1745,2232,2155]),(53417,[944,1997,1649,0,2732,2212,2388,1668,2350,2711,2155,1754,2224,2109,2090,2803,1875,2826,2110,2994,2128,1858,1905,2004,1194,2737]),(48886,[1369,1633,2703,2130,939,1998,1493,1079,2305,1739,1221,2832,2830,1163,731,2614,2629,2012,1416,2005,1833,2381,2215,2430,1421,1765]),(59542,[1827,2433,3081,2937,2300,2499,1861,2556,1290,2489,2816,3465,2454,1384,2963,1901,1796,2503,2701,2007,1365,2355,1793,1844,1387,3535]),(49722,[1354,2109,2841,2442,2950,1627,2018,1932,2180,1525,2551,1399,562,1096,1663,660,2240,2418,2061,2860,2161,1367,1354,2817,2088,1447]),(48121,[2681,2009,983,1397,2849,2387,1349,2008,1559,2721,1696,1573,3048,676,1527,1119,1877,1085,2128,998,2867,2203,920,1925,2497,2039]),(58234,[2309,2443,2831,2669,1775,3302,2924,1227,1293,2110,2983,2588,2203,1639,2564,2003,2189,2667,3172,1046,1442,1887,1756,2044,1758,3410]),(57765,[2036,3196,2030,2491,1160,2536,2278,2319,2927,3210,2658,1281,1541,1486,2719,2856,2308,1448,2085,1901,2273,3027,2691,2277,1964,1067])]
private def n2_1 : LNR := [(54478,[2214,1813,2077,1758,2346,2298,1648,2523,2340,1936,2085,2156,1891,2095,1661,2223,2921,2035,2300,1988,1960,1760,2331,1740,2256,2123]),(52588,[3410,2003,1641,2448,1758,1980,2495,3164,2574,2161,1698,1918,2121,2027,1071,1940,894,2440,2012,2217,759,1996,2150,2527,1205,1979]),(49549,[2631,1174,1899,2179,1149,1486,1920,1855,2808,998,2504,1857,1561,1709,3175,2392,1666,2170,1471,2086,2514,1811,1270,807,1813,2644]),(49369,[2526,924,1950,2184,1594,1862,1362,1874,2681,1332,2000,1887,1449,1958,3377,2579,1436,2380,1580,1902,2630,1908,825,833,1912,2424]),(50641,[1720,1362,2075,2632,1318,1906,1875,732,1791,1919,899,2737,2677,1450,1150,2971,2973,1929,1422,2324,2015,2665,2124,2752,1446,1777]),(58707,[1646,3195,2488,2819,2047,2566,2374,2553,3064,3061,2334,1917,1451,2041,2282,3092,1915,1506,2064,1859,2850,2884,2279,1835,2013,572]),(54303,[2160,1082,2681,1827,2528,3003,1629,2418,1022,1332,2007,1402,2089,2315,2844,2430,1008,1065,1923,2637,2213,2011,3026,3080,2605,1966]),(53769,[734,2224,1987,194,2413,2063,2407,1737,2459,3000,1937,1662,2299,2037,2028,2805,1430,2676,2150,2984,1920,1851,1728,2014,1924,3106]),(54067,[2179,2966,1769,1810,1796,1921,2529,2363,1327,2010,2125,2778,3274,2993,3255,1927,2963,1853,1048,2388,1321,738,1390,2245,2207,892]),(60447,[2219,2682,3215,2955,1934,3575,2371,1855,1050,2382,2868,2976,2105,1375,2674,1852,2322,2801,2901,1760,1210,2593,1856,1854,1760,3302]),(46786,[1354,2858,2578,2564,2358,1267,1625,1713,1658,1929,2447,613,438,1175,1463,604,2296,1915,1753,2959,1465,1456,1557,2315,2402,2024]),(48948,[1161,1858,2106,2576,2744,1695,2522,1863,1811,1542,2399,1861,460,1080,1664,717,2331,3147,1875,2117,2663,999,1551,3063,2001,1142]),(54435,[2281,1722,2257,2052,2420,970,2213,939,2188,3116,2743,2698,1726,3353,1839,1482,1938,2527,1110,747,2169,2053,3206,1998,2320,2368])]
private def n2_2 : LNR := [(54390,[2276,2017,2381,1649,2402,2179,1960,2425,2308,1822,1914,2351,1847,1999,1617,2254,2785,1964,2265,1961,2188,1742,2441,1619,1972,2052]),(53258,[3370,1677,1818,2211,2139,2058,2556,3198,2423,2104,1343,1876,1741,2532,1203,1916,826,2817,2494,2157,1336,2609,1627,2573,1146,1508]),(50663,[2761,859,1793,2578,1651,1781,2093,1795,2961,1380,2207,1394,1738,1705,3346,2546,2148,2160,1348,1927,1986,1841,1182,742,2274,2467]),(55946,[904,2174,2210,690,2716,2024,3127,1630,2469,3079,1711,1708,2679,2213,1993,2931,1355,2486,2198,3243,2265,1654,1675,1931,1942,2939]),(47157,[616,1247,2102,2738,1692,1930,1955,1073,1667,1986,1083,2415,2591,1444,1234,2856,2810,1189,1515,1792,1077,2724,1843,2321,1497,1760]),(53652,[2472,2407,2411,1921,2886,1272,1734,1036,2094,2918,1921,2024,1631,2962,2126,1721,1763,2285,959,596,1681,2277,3050,2359,2523,2623]),(54217,[2292,982,2142,1552,2087,2144,1721,2376,733,1461,2810,1886,2117,1633,2662,2849,1280,1809,2065,2538,2013,1851,3483,2885,3196,1650]),(51245,[1046,2882,1340,2659,1363,1847,1431,2055,2263,1206,1205,1108,3284,2813,2253,1320,1675,2633,3255,1583,2540,1376,3031,1237,1814,2026]),(52374,[2065,3037,2139,1211,1468,1545,1908,2557,1482,1565,2411,3266,3038,3173,3330,1793,2583,1588,1329,2022,1357,1241,1100,2428,1610,1128]),(60326,[2475,2647,2995,2769,1767,2903,2229,1810,959,2414,2721,2887,1822,1253,2944,1828,2430,3058,3521,1924,1327,2622,1905,2086,1646,3384]),(50025,[2840,2024,899,1594,2605,2497,1331,1816,1631,2578,2394,2147,3266,1054,965,1074,1711,1098,2191,1469,3328,2550,792,1683,2597,1891]),(53166,[1733,1176,1956,1808,2162,3401,1702,1781,1399,966,3137,2185,2036,2243,1954,2474,729,1232,2118,2773,2204,1689,3270,2607,2827,1604])]
private def n2_3 : LNR := [(55599,[2230,2014,2224,1760,2032,2195,1792,2739,2339,1858,1942,1984,2060,2168,1698,2190,2956,2154,2094,1962,2071,2084,2230,1955,2482,2386]),(49894,[2964,1642,1661,2146,1307,1955,2886,3187,2012,2421,1774,1824,1662,2791,790,1663,991,2103,2226,1918,940,2052,1778,2152,1019,2030]),(54520,[2209,1060,2519,1842,2432,3030,1467,2231,1385,1423,2534,1840,2133,1699,2420,2742,814,1527,2001,2471,1935,1850,3103,3038,3068,1747]),(54570,[1362,1905,1739,436,2992,2426,3010,1489,2803,2813,1724,2024,2137,1693,2156,2462,1948,2579,2217,3245,1975,1386,2267,1706,1579,2497]),(58009,[1998,2811,1943,2748,1588,2214,2125,2550,2880,3521,3000,1412,1744,1692,2582,3058,2396,1147,2197,1935,2662,2577,2664,2112,1412,1041]),(53421,[2206,2079,2614,2059,3022,1410,2007,1497,1836,2565,2310,1997,1945,3294,1965,1614,1832,2344,619,649,2420,1985,3162,1905,1608,2477]),(48522,[2576,2174,1175,1506,2633,2381,1702,1911,1552,2508,2170,1858,3123,648,1181,1241,1769,970,2065,1212,3032,2201,992,1650,2325,1967]),(52355,[892,2347,1764,2726,1817,1873,1809,1992,2395,1531,1047,2155,2919,2677,2053,1723,1370,2548,3595,1561,2564,1087,2823,1108,2526,1453]),(55975,[1903,2696,2322,2244,2576,1360,1768,2943,1935,1971,2097,3375,3473,2749,3527,1612,2456,1504,1277,2772,952,1753,1274,2185,1883,1368]),(51689,[1264,2538,1146,2423,1711,1547,1496,1843,1929,960,1245,1151,2926,2502,2633,1256,1806,2240,3627,2143,2408,2370,3203,1449,1898,1975]),(53647,[1624,2276,1786,113,2521,2202,3351,1407,2526,2397,1258,1691,2198,1337,2344,2316,1904,2750,1961,3084,1999,1790,2394,2090,1738,2590])]
private def n2_4 : LNR := [(54581,[2281,2030,1816,1763,2273,2011,1859,2559,2233,1546,1827,2328,1676,2037,1825,2060,2760,1918,2297,2119,2357,2132,2546,1984,1991,2353]),(55066,[2398,1731,2946,1858,2814,1478,2036,1372,2324,2453,2556,1527,2342,3185,2034,1131,2342,2549,757,1100,1986,2735,3172,1884,2181,2175]),(54192,[2477,1494,2476,1754,2055,2975,1657,2122,1517,1397,2488,1773,2230,1626,2292,2692,814,1183,1763,2484,1794,1629,3155,2941,3301,2103]),(49281,[1502,1912,2599,2699,1155,1393,2239,1121,1733,1352,1132,2191,3062,1258,926,2942,2386,1764,1183,2191,2300,2376,2255,2339,1281,1990]),(57221,[1894,2775,1728,2446,1497,2932,2100,2198,2867,2920,2501,1999,1553,2031,2685,2589,1929,1765,2237,1769,3264,2816,2453,2402,1308,563]),(46756,[1042,2410,2571,2105,2241,2079,913,1696,1718,2103,2455,1454,336,1596,1502,627,2325,2372,1883,3051,1535,1749,1329,2052,2111,1501]),(50563,[2883,1763,1468,1608,2653,1944,1445,1895,1620,3060,1961,1821,3118,811,1473,1188,2000,1121,2470,1566,2890,2314,1020,1803,2720,1948]),(51752,[1132,2659,1390,2919,1717,2080,1502,2038,1840,1866,1210,1189,2979,2978,2039,2173,1780,2495,3328,1387,2100,765,2735,1150,2396,1905]),(57436,[2578,3578,2409,1248,2005,1520,2342,2087,2120,1371,2091,3199,2834,3008,2973,2117,2643,2021,1827,2729,1479,1848,931,2553,2876,1049]),(51003,[1697,1462,2988,2652,1855,1834,1580,647,2240,1647,1147,2670,2427,1901,986,3193,2724,1809,1989,1887,1882,2310,1483,2980,1413,1600])]
private def n2_5 : LNR := [(55141,[1955,1874,1928,1964,2272,1922,1958,2590,2112,1858,1939,2196,1607,2401,1851,2278,2816,1834,2366,1927,2167,2205,1939,2145,2607,2430]),(51491,[3008,1531,1112,2283,1988,1950,2256,2875,2279,2236,1951,1927,1921,2663,1024,1781,984,2560,2470,2219,594,2682,1710,2345,1436,1706]),(48949,[2689,1135,2115,2137,1214,2000,2314,1215,2751,1285,2170,1435,1277,1940,3147,2335,1887,2058,1709,1930,1948,1852,1244,593,2383,2186]),(50095,[2883,1425,1307,1865,1925,2176,3012,3046,2044,1983,1853,1920,1662,2304,962,1716,1238,2438,2111,2008,709,2868,1992,1891,1357,1400]),(56873,[1800,2537,2235,2140,1165,1995,2279,2528,2816,3428,2679,1623,1536,1727,2841,2951,2127,1675,2522,1344,2777,2561,2255,2849,1464,1019]),(55297,[2392,1907,2710,2037,2792,1331,2326,1061,2541,2608,2436,2753,1924,3134,1772,1239,1766,2324,948,725,2415,1997,3122,2350,2218,2469]),(55535,[2384,1297,1951,1880,1924,3264,1146,2097,1485,1341,3647,2344,2359,2213,1931,2545,1301,1529,2104,2878,2110,1427,3245,2681,2813,1639]),(58859,[2467,2928,2907,2859,1893,2865,2453,2022,502,2400,2325,3027,1811,1550,2484,2132,2037,2784,2950,1772,1805,2344,2186,1271,1807,3278]),(60199,[1824,2427,2652,3106,2251,3507,2407,2064,1425,2290,2316,3010,2037,1494,3135,1515,2177,2656,2714,1940,1444,2617,2002,2039,1679,3471])]
private def n2_6 : LNR := [(55495,[2030,1760,1805,1949,2077,2208,1872,2600,2179,1926,1872,2133,1702,2304,1794,2040,2794,1974,2175,2134,2526,2290,2096,2264,2395,2596]),(48735,[2522,749,2185,2092,819,1430,1897,1454,3172,1522,2265,2101,1590,1989,2981,2207,1669,1956,1805,2062,1971,1824,1074,556,2628,2215]),(50742,[2807,920,2288,2503,1549,1488,2129,1806,3032,1228,2319,1834,1467,1682,3260,2487,1964,2021,1758,2029,2079,1766,1189,797,1895,2445]),(49749,[1555,1909,1889,2628,1929,1675,1719,599,1830,1361,1154,2549,2420,1399,1298,3252,2854,1833,1684,1970,1598,2963,2088,2502,1459,1632]),(57530,[1433,2661,1819,2774,1919,2498,2430,2455,2949,3516,2636,1804,1451,2129,2649,3027,2007,1379,2363,1391,2704,2390,2058,2478,1716,894]),(53110,[2081,1926,2250,1562,2213,1843,1993,1241,2591,2825,2482,2303,2161,2883,2003,1060,2029,2379,597,510,2081,2021,3534,2171,1839,2532]),(55537,[2676,2843,1680,2044,2163,2195,2364,2281,1440,1718,1473,2510,2725,3304,3424,1755,2869,1944,1419,2470,1626,1089,1304,2743,2330,1148]),(48277,[1285,2664,1831,2745,2247,1279,2029,1841,1704,1637,2741,1552,513,1181,1621,1204,2229,2708,1609,2440,2022,873,1805,2590,2268,1659])]
private def n2_7 : LNR := [(54873,[1898,1882,2189,2022,2565,1843,2355,2697,2017,1769,1830,2433,1667,1964,1873,2380,2579,2071,2308,1788,2266,2080,2228,1720,2372,2077]),(52478,[2749,1456,1145,2609,2127,2455,3057,3252,2420,1940,1758,1957,2396,2488,1048,1775,959,2702,1838,2022,854,2404,1889,2332,1295,1551]),(53509,[2523,1834,2425,1463,2097,2683,1612,1839,1289,959,2161,2255,1586,1937,2381,2382,599,835,2393,2869,2375,2163,3473,2910,2766,1700]),(57996,[1325,2923,1912,510,2670,2357,2372,1839,2870,2396,1639,1958,2396,2156,2037,2873,1536,3386,1569,3405,2376,2417,1482,2292,2637,2663]),(50018,[1475,1240,2897,2610,1656,2022,1996,564,1636,1646,1411,2080,2830,1886,944,3144,2946,1638,1970,1828,1697,2881,1293,2671,1425,1632]),(50394,[3042,1982,1294,1316,2707,1978,1425,2026,1852,3022,1869,2391,3171,453,1450,792,1776,1344,2319,1514,3050,2278,1206,1690,2482,1965]),(52623,[1359,2783,1563,2376,2029,2147,855,1936,2525,1297,1390,1220,3180,2795,2261,1321,2143,2742,3600,1626,2098,1442,3075,1267,1859,1734])]
private def n2_8 : LNR := [(54565,[2040,1993,1742,1931,2218,2257,1915,2622,2297,1927,1504,2341,1636,2230,1843,2058,2598,1725,2011,2045,2396,2052,2183,2031,2536,2434]),(55285,[2060,1668,3101,1757,2773,1341,2483,1146,2480,2781,2511,2615,2024,2988,1990,1000,2181,2048,1360,1013,1937,2620,3441,1586,2203,2178]),(54087,[2082,1236,2613,1758,1992,2466,1547,1958,1275,1436,2934,1917,2045,2072,2199,2601,848,891,2290,2966,1717,1926,3185,2856,3153,2124]),(56208,[1021,1516,1824,831,2967,1932,2675,1947,2230,2820,1888,1653,2249,2260,2500,2507,1561,3043,2102,3458,2585,1940,1464,2717,1601,2917]),(48660,[1371,2839,2854,2477,2109,1974,1449,1937,1796,2037,2568,1332,683,1370,1085,652,2495,2356,1591,3096,1657,1607,1662,1960,2311,1392]),(52840,[2088,3049,2497,1015,1541,1853,2235,2330,1586,1561,2091,3115,2682,3183,3067,1618,2561,1648,1605,2152,1355,1646,860,2254,2306,942])]
private def n2_9 : LNR := [(55642,[1767,1914,1787,2157,2292,2110,2179,2458,1929,1735,2153,1893,1869,2647,2077,2109,2508,1954,1947,2038,2525,2486,1780,2408,2321,2599]),(51632,[2893,1389,932,2490,1848,1928,2744,2954,1851,2452,2190,1691,2018,2395,941,1850,1196,2882,2120,2027,635,2472,1878,2143,2067,1646]),(49088,[2976,1172,1915,2271,1342,1761,1559,2070,2955,1012,2000,1792,1270,1502,3161,2692,1779,2482,1212,1813,2339,1554,1211,702,2152,2394]),(59239,[2559,2072,2453,2642,1736,1525,1993,2602,2725,3760,2478,1371,1649,2036,2874,2753,2202,1575,3006,2224,2992,2446,2311,2738,1505,1012]),(59154,[2553,2804,2756,2995,2016,2863,2198,1658,966,2498,2456,2857,1987,1577,2582,2289,1765,2589,3090,1782,1448,2012,1582,1855,2257,3719])]
private def n2_10 : LNR := [(55411,[2012,2071,1660,2319,1938,1867,2386,2569,1990,1589,1953,1947,1959,2246,2210,1913,2517,1827,2012,2102,2558,2429,2125,2252,2243,2717]),(51676,[3196,2163,1215,2019,2175,1603,3168,2516,1726,1706,2293,1916,1580,2646,801,2270,1087,2721,2459,1936,1075,2912,1822,1722,1629,1320]),(50007,[2068,1752,2189,2540,1869,1625,1741,768,1987,1260,1290,1866,2727,1215,1165,3485,2926,1849,1479,2107,1491,2444,2102,2968,1094,2000]),(52874,[2443,2373,2014,1465,1629,1751,2370,2502,686,2301,1803,2771,2694,2450,3278,1800,2991,1971,1429,2637,1796,1030,1715,1975,2160,840])]
private def n2_11 : LNR := [(53903,[1655,1867,1650,2264,1810,2194,2592,2143,2112,1840,1818,2534,1707,2190,2089,1664,2268,1574,2138,2247,2447,2411,2190,1924,2356,2219]),(53191,[1182,2216,1543,192,2822,2298,2738,1681,2267,2651,1777,1973,1924,1941,1874,3254,1670,2446,2074,3234,2372,1586,1958,1466,1116,2936]),(54156,[1396,2824,2834,2741,1559,1607,1805,2621,2210,1587,712,1381,3254,2543,1564,1994,1450,2778,2962,1867,3023,1340,2808,1163,2273,1860])]
private def n2_12 : LNR := [(53868,[1674,1980,1759,2123,1593,1734,1722,2382,2238,2299,1970,2305,1870,2277,2009,2006,2189,2049,1863,1920,2077,2109,1911,2495,2416,2898]),(57034,[1565,2876,2176,2724,2032,1676,2632,2489,2733,3336,3020,813,2179,1793,2840,2868,2026,774,2132,1602,2352,2938,2099,2274,1663,1422])]
private def n2_13 : LNR := [(55824,[2404,2001,2003,1901,1784,1848,2014,2446,2145,1810,2367,1958,2179,2225,1694,1881,2748,1854,2172,2431,2414,2259,2167,2328,2080,2711])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 2359296 2056 109905536 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 2359296 2056 109905536 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 2359296 2056 109905536 cN2 5 9 = true := by decide
private def cP3 : List Nat := [1,4,5,6,7,8,9,10,11,12,13,15,16,20]
private def cSh3 : LNN := [[11,1,6,2,3,4,5,11,7,8,9,8,7,3],[1,11,3,4,5,6,2,8,9,10,11,11,10,6],[6,3,11,0,1,1,0,2,3,4,5,7,8,7],[2,4,0,11,0,1,1,6,2,3,4,11,7,8],[3,5,1,0,11,0,1,5,6,2,3,10,11,9],[4,6,1,1,0,11,0,4,5,6,2,9,10,10],[5,2,0,1,1,0,11,3,4,5,6,8,9,11],[11,8,2,6,5,4,3,11,0,1,1,2,3,7],[7,9,3,2,6,5,4,0,11,0,1,6,2,11],[8,10,4,3,2,6,5,1,0,11,0,5,6,10],[9,11,5,4,3,2,6,1,1,0,11,4,5,9],[8,11,7,11,10,9,8,2,6,5,4,11,0,2],[7,10,8,7,11,10,9,3,2,6,5,0,11,6],[3,6,7,8,9,10,11,7,11,10,9,2,6,11]]
private def cU3 : LU1 := [[(1,7,9,20000),(1,8,10,20000),(1,7,10,20000),(1,7,10,20000),(1,8,10,20000),(1,7,9,20000),(4,10,13,20000),(4,10,13,20000),(5,10,11,20000),(5,10,11,20000),(6,9,11,20000),(6,10,12,20000),(6,10,12,20000),(6,9,11,20000),(7,8,13,20000),(7,8,13,20000),(1,7,9,20000),(1,7,9,20000),(6,9,11,20000),(6,9,11,20000),(1,8,10,20000),(1,8,10,20000),(4,10,13,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000),(4,10,13,20000),(1,7,10,20000),(1,7,10,20000),(7,8,13,20000),(7,8,13,20000)],[(2,3,9,20000),(2,3,9,20000),(2,3,9,20000),(3,10,11,20000),(3,10,11,20000),(2,3,9,20000),(4,9,11,20000),(4,10,12,20000),(4,10,12,20000),(4,9,11,20000),(4,9,11,20000),(4,11,12,20000),(4,11,12,20000),(4,9,11,20000),(3,10,11,20000),(4,10,12,20000),(4,11,12,20000),(4,11,12,20000),(4,10,12,20000),(3,10,11,20000)],[(3,11,12,20000),(6,11,12,20000),(3,11,12,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000)],[(5,11,12,20000),(5,11,12,20000),(9,11,13,20000),(9,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,12,20000),(5,11,12,20000),(9,11,13,20000),(5,11,13,20000),(5,11,13,20000),(9,11,13,20000)],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(587211,[23781,13665,18629,20610,15518,16354,18192,15449,20075,17205,16556,19947,19686,15927,13028,19083,16780,14316,20947,16025,17940,20517,20099,17528,19213,23383,21466,17674,21635,19651,22316,14016]),(585389,[21687,16414,27122,19133,10428,22924,7465,16260,9754,16072,24913,21532,14020,22559,17071,16842,4300,18536,24489,16875,28544,23110,23324,29508,27209,15503,17555,12737,5624,15859,11555,26465]),(618718,[23327,12459,15871,18610,11138,17994,16163,16449,22613,15263,19479,11913,27688,12930,28019,26162,23183,22331,12247,24744,17152,19422,25187,24039,20585,17528,8589,29686,24841,3895,22108,27103]),(556373,[11911,28939,20951,18102,18688,1743,15461,25306,18535,8315,15548,14447,18329,10933,19588,13947,8650,28435,24116,21770,20997,14895,11623,8598,24707,23718,15342,15684,20224,17597,21329,17945]),(654534,[18532,11167,23969,12925,28353,21551,29314,23852,14613,23976,19317,20905,23225,20615,11456,12894,34623,30197,28178,16321,27213,22685,23025,13799,16890,25915,15436,18584,8305,12208,21939,22552]),(498829,[9420,3095,15864,4940,15323,16405,4635,11525,23404,18589,19114,20553,10566,18009,11706,19187,23072,20818,14353,23901,21198,19479,13371,6305,14092,4513,23910,12600,20061,19414,17822,21585]),(615218,[14355,20352,9455,11898,15627,27707,29677,22835,31903,6405,8198,28300,20025,21466,23971,20372,13403,21192,24870,15119,13485,25216,20015,24285,15422,8527,15674,18899,19102,29311,19099,19053]),(551670,[5374,13922,26464,24628,33332,18433,11092,17183,19617,23055,11048,13554,26970,10043,19546,26239,18108,7658,20069,18789,2009,21522,13073,22608,20511,18543,13163,15120,13188,18220,11474,17115]),(620405,[22415,12742,15856,33427,27254,18195,26617,12451,19093,23373,23866,21949,20313,33504,19852,8817,10495,18697,19598,22444,14471,3271,21806,14634,19524,13331,15563,16419,26915,21275,16049,26189]),(602925,[3533,17191,17012,23299,16425,15228,25848,22195,7423,11448,28827,19047,18676,22277,21559,21139,22140,6958,10188,14921,22554,18912,6322,21597,19254,22247,30593,31539,19825,21124,23518,20106]),(591858,[34388,31688,20973,10708,27678,18022,22343,17666,20686,13695,17901,7736,11965,18786,11906,18823,17296,15349,12341,22889,11323,19578,14504,18459,17650,12996,29856,19390,9078,15271,25224,25690]),(538229,[6739,21559,16154,24596,8306,12896,34451,14884,7232,14968,23482,19102,13629,9535,19051,15845,19089,7061,13542,17214,22854,19115,11362,21114,6809,18171,24540,23710,14836,19650,15656,21077]),(595354,[24678,13527,12669,18738,27169,14394,27057,15846,15017,19036,22277,15073,14376,32380,23178,10125,15680,14755,17318,23595,16936,11794,18680,14699,16904,24553,17918,12849,35295,22536,2577,23725]),(606695,[17301,17075,19789,15335,21895,19623,23925,13381,23788,27147,12760,19186,15367,23367,20070,4991,33687,21780,27093,12396,29422,19835,17481,20320,21809,24435,8814,21626,9707,9010,20704,13576])]
private def n3_1 : LNR := [(584979,[18263,16582,17363,18546,18860,17444,21578,20724,13640,16630,19211,12612,20271,20981,13582,21005,18446,17368,14079,21538,20225,22227,20864,18576,17656,22393,18340,15364,18403,22221,17018,12969]),(612614,[14584,19355,24585,14069,21714,22166,24499,18488,25731,19646,18672,24749,18408,24561,16295,5439,32193,18752,23524,17407,24499,21710,20977,10547,21204,30201,11759,18980,6116,8118,18686,14980]),(564523,[11691,13274,19477,15363,12139,14935,8824,14926,27839,20475,14081,20516,7651,21069,19307,19317,26946,16151,13432,30153,23029,23436,24372,4116,15324,3529,27698,16162,18416,24856,15441,20578]),(567462,[15671,17093,3419,15247,16651,24788,24728,29947,29940,7676,9694,18183,19558,13342,21264,20078,19484,20756,25187,9990,14740,20304,13503,27917,14658,14270,14838,13916,17637,25047,8007,19929]),(606760,[26587,18970,13945,17835,11001,18123,15853,15887,14911,13386,25040,19069,26986,17975,31783,16817,24839,21330,15926,30534,7707,22704,24421,22717,16609,15898,5052,18396,21230,9976,23913,21340]),(571737,[21582,26273,24112,16812,18543,2196,16057,24024,19189,14191,15680,24503,23883,11356,20373,11313,5524,26799,21280,22774,26873,15072,12862,14449,9511,22976,16589,17744,21373,16305,18583,12936]),(564112,[6952,17590,18904,19501,12328,16051,28271,13061,10205,11528,23588,22045,13650,17771,25389,12162,18338,7577,9879,10060,19862,22152,7985,21128,15881,19777,28827,28197,20632,17850,26315,20656]),(610328,[34643,26579,25974,7796,27432,22605,23073,22879,18781,14183,16894,5853,13062,15634,15550,19573,20036,18390,16180,18649,13330,15922,15616,19725,19335,9406,30173,21198,14251,16539,24382,26685]),(551564,[17337,18189,20093,13839,24369,25513,8489,23231,9933,20285,13577,22074,21120,5341,11933,14709,20435,14366,11879,3896,11937,17736,24330,10663,18214,17348,5500,24679,26683,30099,21478,22289]),(556553,[8418,19921,27102,29115,27308,16222,17648,14735,20114,26815,20819,14295,28475,16379,18245,21668,20313,9872,21789,16733,3091,16073,13890,23932,16834,8649,19527,12542,20439,8340,7510,9740]),(582900,[6050,10984,34236,21352,19828,8725,18102,19169,23187,32398,16599,16443,25321,21092,22468,30976,21565,15657,19016,14411,2164,13511,12683,23034,22009,15058,20414,14991,13101,18222,17603,12531]),(563722,[27271,21927,14726,18728,21308,15590,15951,22194,15120,27496,20057,25208,14324,9343,9851,22740,21428,13848,9121,0,17205,18768,23514,11103,19315,13148,7440,27773,22892,22536,17343,16454]),(619955,[22730,12234,8781,15268,17201,15430,13204,15222,17383,15621,28291,18124,27609,14607,30308,27978,22541,19432,12339,31152,19584,18272,18062,22038,24839,18310,11020,25271,18162,8742,25505,24695])]
private def n3_2 : LNR := [(609696,[21306,12549,18380,17696,20865,19753,19148,19252,20837,17993,21634,15600,17788,16999,17953,21607,14369,19910,18244,19554,19435,22739,20172,17987,21447,22973,21420,18460,18069,22823,20875,11859]),(597276,[11951,24997,13267,17334,18684,29182,7200,15179,13056,29642,7316,19991,15162,14984,21310,12111,15763,23838,21402,18639,10582,12372,27920,22940,10887,29397,21571,23115,22307,24226,23287,17664]),(612568,[22586,19261,29003,19051,7305,26634,8687,27804,9162,19905,20229,18563,23909,27581,20002,11310,10939,15057,21252,19744,28358,19805,18291,26765,27276,11304,19675,11993,14744,22056,12521,21796]),(593499,[20728,17776,26839,19322,11024,23694,7460,19028,13136,18474,27036,25812,17925,21366,10829,11664,6728,21371,22817,10805,25615,25438,22844,30198,23861,12259,19096,15487,14886,13619,11079,25283]),(582698,[13247,27955,7983,15188,17393,29763,9877,18028,13826,32061,14960,19445,16660,17332,21125,17967,10722,21621,20491,18089,11932,10141,24995,16896,12463,25201,31767,23222,16275,12140,18130,15803]),(570427,[11801,28623,15173,21330,24891,1603,11698,22691,20097,16070,17160,16913,22165,9996,20939,15744,9074,28901,21790,19333,30671,16135,9232,11918,19385,20073,14556,16421,17279,18408,20745,19612]),(626853,[12077,19618,24973,16377,17265,24383,27317,16983,22047,24987,16141,13475,20637,28837,9154,12034,30754,18038,25722,20334,26328,21365,14336,9550,23696,27694,12821,28493,14175,12372,16666,18204]),(556370,[11372,13394,15326,10860,15113,14182,6669,18693,18091,15236,16978,19344,7455,22420,17236,24607,29322,14938,19478,28776,23148,23743,23929,2905,14454,7783,27317,10924,22470,19953,17970,22284]),(552272,[13170,22701,5659,15683,11803,30604,27275,18520,27341,4450,10698,19978,24968,20161,16866,18735,14231,21071,19866,9642,15227,26604,14303,16681,17251,12884,16216,9593,16911,21193,13069,18918]),(567063,[23021,6363,16285,27113,25466,19438,24124,10338,22887,17542,21401,13226,16653,24602,18153,10224,10768,13018,17073,17743,18065,1596,23608,13999,13611,21881,14808,11895,28760,19475,13577,30350]),(560888,[7813,12877,13774,16768,15588,15346,27427,21274,8926,10951,24470,20292,10693,14689,22592,10520,22442,3319,17793,14451,20297,18598,9270,31204,15025,19312,27201,24396,23028,16548,27043,16961]),(603182,[22265,12622,14514,29807,26647,12799,29582,18709,17607,17506,18515,16748,11132,28976,22094,12563,14261,22753,16778,24384,15509,4385,25066,17044,21386,15314,17446,19111,24174,22169,7247,24069])]
private def n3_3 : LNR := [(566895,[22151,11916,18828,22090,16673,22409,18608,15256,15367,16044,16504,18531,17840,15973,15695,20361,15547,19155,18761,17939,18363,19123,17563,13960,19757,19163,19975,16568,19554,15192,21298,10731]),(566862,[9761,23800,6985,12773,14884,21153,9667,14086,10816,29364,10206,17438,16371,18613,16427,17405,15272,22523,18248,24792,17365,7074,29256,28114,13152,26549,26016,21625,18662,18520,18746,11199]),(608427,[22742,23025,29432,18158,12932,26742,6166,18779,14939,14959,18527,15145,24970,30732,20401,16245,7316,12244,17916,11654,33150,24446,22007,26834,20497,12987,16942,15497,18232,15925,15250,23636]),(625245,[15187,21052,28716,23833,11680,22853,10970,23445,11904,20589,27108,14387,20256,25582,7714,17663,7980,17807,27589,15427,28955,25545,23090,28528,22917,11820,19198,13985,19234,18163,16502,25566]),(601685,[22375,18022,12738,15988,6037,20384,19534,11848,18951,25690,28479,15689,24167,9014,26337,16872,21773,21922,14529,31112,13538,25464,16485,22404,20490,19182,3690,18803,22594,12230,21396,23948]),(591925,[18076,30081,18532,24636,18996,6255,13477,25999,23094,14924,15087,18777,18498,6047,23128,16817,12713,20221,24845,21872,28685,13762,5971,9644,22862,26793,18988,12584,23271,20212,17288,19790]),(618448,[9998,17650,18885,14338,26789,26500,22867,18852,25472,17423,20783,19328,20422,22689,14070,12145,31973,18825,24606,16361,29203,20922,20597,12819,22533,28831,10762,22860,8237,7782,17320,16606]),(571473,[6607,6400,21154,14763,15677,16956,10999,23480,25410,22888,16411,17155,13053,23929,17421,26529,23841,23115,8370,27918,19846,18064,17782,8603,17493,10088,23988,10472,13686,22827,21659,24889]),(549997,[10275,17659,28729,14131,30931,11226,18108,14555,17101,24239,14016,18786,20805,13888,25539,24516,18540,9401,24738,15111,5210,23086,14897,23562,18645,8898,18433,16435,22081,3516,9216,13724]),(574631,[21518,10556,19240,16844,21196,19411,26476,15456,19206,14152,28205,17004,13002,28907,17969,17508,11193,18545,20837,17942,12216,101,22737,11062,15587,23595,15087,16784,25992,19353,7809,29141]),(570388,[11459,18569,17602,21681,12838,14502,22329,14071,11045,11639,29414,23728,14031,23583,26688,10141,20077,11592,12829,9680,14838,19221,5910,21530,13654,20918,30108,24773,14526,23370,26381,17661])]
private def n3_4 : LNR := [(565024,[16680,14193,17997,18629,17054,21115,21536,16595,17532,18004,18040,12718,18671,18713,16518,18561,11764,21289,14801,18335,18381,22167,15419,12541,19714,20533,20731,21112,18624,17428,14545,15084]),(609716,[13207,30682,9249,15634,19461,29864,9060,21028,17251,28426,15577,14549,10266,17240,21271,22163,13862,22681,27674,22881,11973,12184,27620,22257,14126,24601,27859,19787,20227,15364,21473,10219]),(627159,[21210,20413,31518,20303,9187,24019,9274,20257,11585,20953,16928,21394,16847,21454,15312,18698,12574,16268,18110,11989,29552,26833,18486,29529,25664,20283,19620,13039,22498,19308,12371,31683]),(606738,[15714,22052,6533,15260,9767,19628,30540,17489,27496,8035,8382,26781,24593,24987,17419,30440,17870,18337,26229,13579,17371,22579,17638,22252,16904,15239,15177,17179,17216,29411,14401,20240]),(593039,[20589,19020,14515,20880,9164,17551,18409,8143,19306,10772,21527,13254,22511,12768,30299,21531,26177,25484,13954,23955,14417,20719,24051,21063,22976,17349,8302,18769,26689,2168,23245,23482]),(542807,[15977,27680,22486,18041,14645,5160,11373,22183,24156,11494,17936,17963,19214,13616,17853,16591,7827,24388,27424,17705,23299,4663,1831,9815,17555,23346,12880,14461,19672,16163,28664,16746]),(607296,[15652,17646,19962,20432,24979,16712,24050,18803,23347,30130,11886,16974,13761,23408,18936,7934,34854,19789,22063,8697,28253,24813,17431,14031,18747,25260,9031,25536,7253,7810,20507,18609]),(549462,[24882,24058,17063,12556,18820,18490,12009,20033,14810,18019,27810,25134,19011,12968,8774,19968,21377,17997,5646,1500,11039,13803,28306,11444,23443,14340,3793,27581,24424,25733,15080,9551]),(585724,[7841,16163,32572,25385,26383,13716,19181,18296,25369,30349,18600,19888,27452,17322,19424,25320,17911,8790,20218,18577,2513,19738,11435,25338,18292,10327,19912,13457,18974,12097,13604,11280]),(569791,[31807,28683,14764,16952,24452,15481,24474,19358,18412,15363,11901,10989,15577,14723,2637,15555,18834,11297,10851,23618,12020,21874,14330,21255,18841,13431,27283,14755,12730,12990,27246,27308])]
private def n3_5 : LNR := [(570376,[16361,14910,19027,20641,19962,20534,19733,16433,13443,17370,18013,15971,17819,16751,16687,20543,13871,20809,14691,18936,17497,22033,18780,16592,17530,23235,14638,13537,14407,23473,20537,15612]),(563392,[12826,27719,6412,20001,15098,28288,9986,15123,11952,31006,8700,16992,15466,17126,19692,16307,16618,25356,19119,16124,12905,11873,21081,19660,11218,24236,27516,21369,20099,12323,16045,15156]),(533636,[15230,11431,18394,20147,11203,16527,8387,23107,25278,14602,13097,16513,5077,16967,18506,18842,31191,18702,8577,23242,21471,21087,20077,8040,13766,11410,24570,10235,17970,18340,11679,19971]),(612925,[17109,20669,8887,16459,10959,27548,26164,26471,31403,10430,11027,30065,29467,20843,15699,19655,18123,21150,23603,14234,13034,22634,13627,19382,16691,15323,18771,13883,17865,25810,18777,17163]),(656776,[23039,16465,10138,23105,13759,13807,14908,14790,24369,26042,28886,15576,28611,11370,25350,27214,23258,22549,14422,26336,15585,26574,22431,24975,23134,19174,9575,19920,23229,10892,27502,29791]),(524037,[14271,29039,19657,21959,7615,3490,22181,19983,15653,16048,16397,16828,16263,6247,23302,12457,5949,20128,24444,25592,25974,8290,7283,8401,18110,14708,14635,17450,19564,15919,21525,14675]),(603282,[34452,31306,23769,14238,27472,17062,25802,14302,21945,18008,11071,10899,15865,21389,5578,15975,17952,15527,8218,23839,12955,21457,10827,20763,19821,15162,28544,19788,9765,15090,27072,27369]),(583728,[23434,23866,15446,17448,24037,21786,15751,26324,10438,19319,22460,26413,19048,10315,9357,27427,23247,12875,10378,13225,21112,12082,21234,13588,19244,10920,9557,31526,20165,24070,13318,14318]),(555458,[24253,19777,18821,8217,17039,17405,15552,26022,16162,23239,26127,17077,20159,11345,9868,17737,24033,11425,8946,10991,17333,8430,24181,15610,21387,16465,8457,27064,21946,28241,13297,8852])]
private def n3_6 : LNR := [(570449,[17679,13067,18949,16788,17937,19638,20634,19155,13752,15696,15384,13203,20339,21440,17102,22987,14643,20663,12836,18326,18365,18987,18787,15789,19446,22308,18222,15948,16838,20104,21210,14227]),(627810,[15341,17535,21980,16851,19553,21725,23150,20427,23332,20272,17620,21659,24212,29675,15063,10147,33559,17423,27744,19622,24836,16762,18871,11602,25256,27113,14956,21218,6301,7977,20249,15779]),(568024,[11693,12193,16292,17982,13941,11431,11930,21386,27223,24465,18403,17119,11198,19773,18832,20817,27374,18158,10318,23146,27155,23194,24294,7040,12283,2992,25827,10943,19160,19741,20892,20829]),(546749,[14741,19057,7387,13561,3217,24654,34974,15239,28269,13281,12567,21389,23298,11647,12166,22559,16040,15165,23274,13825,19754,16522,16425,21503,10379,12649,15974,14281,12309,27252,10468,22923]),(607622,[27328,16677,10006,12584,10268,15588,13030,15121,18841,17226,23825,13931,24930,19775,28079,22840,27078,19432,15225,32782,14390,25056,11810,24532,16212,25202,7507,20901,30088,11181,13658,22519]),(588055,[4526,15670,10689,28303,25421,18001,22051,24075,7283,7346,27560,23191,13832,15333,18279,16303,22469,4875,11041,20521,24564,19507,11081,27318,17970,16838,23782,33108,17731,17515,24232,17640]),(595191,[33815,31867,24367,15627,25352,17534,22531,11311,24182,14498,16331,9256,13286,18979,10433,17034,21266,17355,11048,20991,13011,15985,8720,22500,17593,15408,30615,17022,10729,18968,22975,24602]),(568479,[13918,16019,27873,18902,27940,11801,17394,13407,13767,23171,12393,18677,25148,14472,28210,25294,21606,9904,27407,17533,6883,22137,19025,20255,22802,9391,19040,13638,12481,19452,8362,10177])]
private def n3_7 : LNR := [(583299,[20054,15887,19459,19981,20989,22889,19577,14615,16634,15172,21523,17140,17200,20170,17785,20781,14866,22148,14313,20932,19990,18444,17563,17564,17732,20108,17511,15987,14886,21527,19755,10117]),(576028,[12461,19414,8912,10656,14688,19935,11784,11518,16525,31725,10241,17751,9661,18052,17463,16773,17295,26074,24168,21383,17003,8774,25069,29764,12983,25146,26219,23887,17147,18005,21293,14259]),(575014,[22798,17804,27212,20267,9264,21216,8966,23120,9155,14793,19718,17432,13871,24243,24767,16725,6406,13880,22965,12034,26427,19814,24253,25877,22155,15210,16493,14916,6390,16505,11703,28635]),(579427,[23987,17469,28616,18223,7318,22767,7849,19494,14907,19793,20242,16448,15360,28620,9241,17921,7278,16073,22185,11578,26640,23347,14431,27110,22448,13758,17041,23274,14692,18483,7298,25536]),(594652,[15939,29913,24981,15697,19714,7377,18265,24708,25756,20272,17411,19382,17088,5607,26152,15640,6522,17975,22108,22334,33281,11218,8824,15261,22833,24911,13188,9659,26559,20199,20951,14927]),(658945,[16816,16298,28120,19677,18751,21548,22259,18399,26708,20358,18510,16690,25816,22886,19241,9056,32254,24119,28874,10005,23106,18948,23209,10432,22966,28118,18855,26612,12147,18032,23710,16425]),(611200,[23144,11448,16912,31401,27334,16197,25257,12710,20360,19876,20168,21944,14285,29586,18607,11345,12851,17877,23914,20658,10381,5568,23782,12952,18609,14428,17458,15936,31824,20114,16656,27618])]
private def n3_8 : LNR := [(564147,[20782,14603,17192,19733,15454,20689,21337,18598,15382,18699,19399,15133,12414,17825,19836,20405,14344,18520,16863,20375,15212,20971,17049,14336,19351,21319,15605,15410,14321,21314,19085,12591]),(615310,[14299,27500,15254,22964,16961,23829,9682,16025,15501,27090,11261,24193,7585,17242,17185,20750,19711,31961,23154,21203,10038,13421,23985,26130,10000,27586,28639,23424,18578,17529,15548,17082]),(579374,[23359,17686,27660,17308,9683,18714,9677,20610,7378,15327,17283,23014,15639,24158,13951,19533,7349,13645,23428,15076,27774,24808,26997,29752,23807,13723,14575,12704,11583,12767,12937,27469]),(622164,[28570,21466,8424,22395,10674,18514,9489,6934,16602,15296,27642,9862,29442,16446,28597,27098,32821,21558,19787,21847,18318,23836,16047,22780,16486,21732,10405,16492,24183,14221,21332,22868]),(530738,[16458,24827,15333,14507,19419,990,10852,22554,22062,13629,13504,17219,15414,14418,19389,17404,5226,21331,26182,15059,26665,13016,4860,11387,22740,19805,11758,19329,23847,13164,24071,14319]),(530282,[6940,12246,27443,21153,29220,16070,15746,15586,23984,22716,15984,14426,22936,11644,21106,24414,16829,6103,20970,15220,5613,15407,15800,27042,18186,13192,15102,13460,12081,11577,9264,12822])]
private def n3_9 : LNR := [(579383,[22609,15623,15448,22040,20358,23194,19978,18529,16295,20573,18791,21775,14100,16638,19738,20501,16834,17275,15361,19100,21838,17428,14865,18055,19013,16791,16609,13558,18736,16805,19622,11303]),(605978,[12556,30534,15281,18386,13487,24739,12560,14423,16514,26933,12403,22495,15245,22386,21301,14867,14697,26509,12650,22888,15269,12406,26379,25092,8686,31214,27875,20785,19015,18114,16404,13885]),(583191,[14414,14379,4602,11592,11601,17897,31302,24682,28882,12111,2720,25348,22776,21398,13220,18810,15949,24416,19268,13290,15546,24314,16373,29068,24452,10677,16687,17300,21519,24925,15416,18257]),(600373,[28601,19909,11862,21661,8412,15449,14989,17871,17332,16596,28065,14538,26330,16169,29933,14818,23799,22836,16219,32192,11840,26854,17579,21815,14496,16177,4843,25738,14588,12446,16495,19921]),(557468,[24399,24786,24959,16029,15649,17611,13189,23314,15358,14371,19730,23207,20926,13526,7541,17012,23452,15098,8737,7768,9645,16728,28047,13947,19794,13920,6235,27778,24870,24484,17181,8177])]
private def n3_10 : LNR := [(603911,[23534,16432,20683,18552,18145,22324,19347,17668,17718,19223,19332,18640,14935,17240,21456,21736,19496,20063,18337,16011,21317,18735,17688,18321,22278,17797,20126,15196,21779,19545,21149,9108]),(535676,[9139,9982,18209,8450,18355,18837,5563,13652,23739,18500,19820,23617,13404,18622,17044,16504,23939,16230,11075,30076,20207,20343,18245,3495,14060,7046,24575,8485,17857,22905,21892,21809]),(621748,[16082,21971,9732,14928,19112,24653,29589,19800,29454,8338,973,25956,25316,21641,22492,22375,18012,23778,25058,15648,17544,22304,19177,23644,15730,10959,15637,15809,17959,31474,15309,21294]),(612860,[35241,21490,18648,11009,29712,15036,26172,17969,17838,19503,18275,17260,24409,13099,3045,20443,20197,23448,17874,18652,16715,17812,14133,21960,14096,15492,28733,16592,10366,16873,24823,25945])]
private def n3_11 : LNR := [(621578,[25510,16305,20426,18846,18936,17593,19640,20651,18337,17799,17470,23909,15536,18578,21360,20322,20959,18059,24158,20086,18713,18196,22072,17749,14682,19840,22586,20781,17815,21483,18319,14862]),(575981,[13261,26712,4706,19195,13032,33820,8291,23186,13454,31276,12475,12463,16086,17881,19014,16303,14353,24141,19261,20122,13289,8637,27304,22375,16736,25637,27374,22416,15792,9563,14661,13165]),(556667,[15238,28678,19361,15895,16143,6369,12193,26020,21813,9247,20615,8297,16779,12370,18845,19233,5966,25638,33555,18047,19674,12931,9607,9252,20089,23996,12195,19337,18892,19556,27176,13660])]
private def n3_12 : LNR := [(553632,[17271,15928,16598,21988,21238,18406,16516,12556,15378,13468,19349,17740,16800,16505,16584,19053,19118,20244,17280,17424,18485,18618,19896,17989,16268,20917,16049,11485,14545,19807,18856,11273]),(620259,[19838,14479,14662,18266,12951,12887,13728,12268,16097,18098,23287,16648,29136,9954,25929,22266,22640,22556,14465,31229,9588,27931,23843,22026,15573,23055,7594,25145,20968,17424,25101,30627])]
private def n3_13 : LNR := [(590438,[20216,12794,19015,20767,21028,20419,19681,19570,15479,17281,17641,15188,15582,16493,19001,22164,17146,17238,15869,15758,22201,23324,20050,16492,17377,24320,18908,13804,21761,18521,20274,15076])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 32 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 268435456 18274 10686050432 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 268435456 18274 10686050432 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 268435456 18274 10686050432 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,3,4,5,7,8,10,11,12,13,15,20]
private def cSh4 : LNN := [[11,0,1,1,0,2,4,5,7,8,9,10,7,2],[0,11,0,1,1,6,3,4,11,7,8,9,8,3],[1,0,11,0,1,5,2,3,10,11,7,8,9,4],[1,1,0,11,0,4,6,2,9,10,11,7,10,5],[0,1,1,0,11,3,5,6,8,9,10,11,11,6],[2,6,5,4,3,11,1,1,2,3,4,5,7,7],[4,3,2,6,5,1,11,0,5,6,2,3,10,9],[5,4,3,2,6,1,0,11,4,5,6,2,9,10],[7,11,10,9,8,2,5,4,11,0,1,1,2,7],[8,7,11,10,9,3,6,5,0,11,0,1,6,11],[9,8,7,11,10,4,2,6,1,0,11,0,5,10],[10,9,8,7,11,5,3,2,1,1,0,11,4,9],[7,8,9,10,11,7,10,9,2,6,5,4,11,2],[2,3,4,5,6,7,9,10,7,11,10,9,2,11]]
private def cU4 : LU1 := [[(1,6,7,20000),(1,6,7,20000),(1,6,7,20000),(1,6,7,20000),(1,9,12,20000),(1,9,12,20000),(1,9,12,20000),(1,9,12,20000)],[(2,6,7,20000),(2,6,7,20000),(2,6,7,20000),(2,6,7,20000),(2,7,13,20000),(5,9,13,20000),(6,11,13,20000),(5,9,13,20000),(6,11,13,20000),(2,7,13,20000),(2,7,13,20000),(5,7,10,20000),(5,7,10,20000),(2,7,13,20000),(5,7,10,20000),(5,9,12,20000),(5,9,12,20000),(5,7,10,20000),(5,9,13,20000),(5,9,12,20000),(8,9,13,20000),(8,9,13,20000),(5,9,12,20000),(5,9,13,20000),(1,10,12,20000),(2,11,12,20000),(4,8,12,20000),(4,8,12,20000),(2,11,12,20000),(1,10,12,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(8,9,13,20000),(4,8,12,20000),(8,9,13,20000),(4,8,12,20000)],[(6,7,11,20000),(6,7,11,20000),(6,7,11,20000),(6,7,11,20000)],[(6,7,10,20000),(6,7,10,20000),(6,7,10,20000),(6,7,10,20000)],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(300293,[10033,9891,7949,9639,9578,10748,9442,9904,9693,9929,9677,10362,8360,9716,11632,9432,7867,12160,7512,11365,9139,10916,9098,9320,8603,8373,7675,9010,8051,5221,10318,9680]),(335632,[15776,6227,10339,8062,12492,7198,14305,12413,14701,12717,11882,11567,14965,12720,9891,4372,10463,8919,5405,12247,6456,12703,11618,13665,8700,7510,14691,9964,10307,11004,3358,8995]),(280736,[8767,9626,5077,12350,6674,6216,8729,6248,8541,6922,12362,6658,10826,6775,9979,7014,9615,3423,5232,7560,12124,11082,12371,10951,15154,8487,9323,5566,7999,11307,12927,4851]),(283438,[8250,6811,5447,9481,7239,6570,9706,8066,8637,7353,8768,6395,11821,7763,11190,8316,9812,4187,5448,8773,13241,11550,11240,12345,14281,9330,7048,6416,8520,12732,13542,3160]),(323765,[11767,6084,11780,8847,11431,5151,12157,13737,12271,12454,13994,7992,12193,12503,9903,6632,12622,5529,7047,15037,5613,12476,8084,10682,11267,7780,13366,12199,10721,7743,4071,10632]),(310082,[12721,7382,13835,9344,10386,9576,8240,12525,7063,10729,10751,10822,11276,14517,12071,9415,6382,3271,11519,2755,10877,9634,11209,6506,3701,11746,11918,8496,12575,5484,13605,9751]),(322989,[8972,10080,7748,5996,7753,14296,2597,11398,11185,12647,8510,5718,8147,12673,12327,10717,7533,13005,9746,8436,8476,11182,5837,9801,15404,11346,16628,6335,11632,13729,10579,12556]),(326260,[6209,10040,7467,11606,5752,8719,13373,15691,16915,12769,9799,10046,9173,6528,5967,11448,10936,10103,10545,7143,15555,10806,12374,4581,12188,9296,7400,8709,11505,9027,8489,16101]),(329118,[6534,12609,13055,8122,8241,8894,10685,5828,9021,15475,11607,13748,7722,4829,8250,9701,5568,10222,14199,12523,5935,11338,14374,10381,11504,9704,12868,12759,12842,9359,15125,6096]),(313387,[11631,8138,10374,9977,4728,9813,9969,3031,11565,11694,15265,7827,14992,11704,8126,13837,9394,13430,11860,7875,13764,6291,3830,10199,6764,9304,8684,14457,5899,10787,9288,8890]),(304505,[10148,10768,8826,11615,10832,11763,7012,12917,10821,6529,4837,8441,10712,10337,3123,12666,10553,8391,7502,8976,4371,11464,11379,6235,9267,10175,9242,17927,4280,11959,11948,9489]),(331029,[14112,12787,8854,14329,11601,9320,11644,6994,8477,7462,6529,7823,13515,6171,13009,8396,16631,12916,13092,11689,7932,10131,6811,4812,9547,9792,11392,7486,15076,9536,13320,9843]),(319807,[5223,9011,12873,6372,5534,8649,12337,4074,9194,12094,8289,15368,7635,9680,7265,9831,6786,10933,14623,15906,7298,11678,13482,10981,9737,11779,11311,9924,14117,9933,12658,5232]),(318936,[9548,5303,11953,9688,11763,10511,11491,11906,5224,8837,9154,12646,8229,16007,10049,8685,9577,4658,10795,4720,14636,11482,9814,10099,3099,11932,14838,7973,9579,6632,15166,12942])]
private def n4_1 : LNR := [(311587,[8302,10938,7738,10091,10688,7336,10816,9324,11381,9433,8924,10104,7095,8198,11176,10727,11056,11556,7833,8967,12111,10659,8721,10216,8295,10039,11276,11776,10060,8020,9594,9137]),(319496,[14677,4775,12676,7229,11871,5388,10704,11189,12334,15106,10982,2935,10803,13480,7420,5572,10895,6602,5506,16376,9951,11997,9170,14017,7781,9122,11676,10769,12055,8641,4987,12810]),(278266,[6676,7325,5535,10325,11257,10687,8878,6392,8896,8347,13285,3892,11577,4677,8505,9435,10739,872,5371,7856,11925,11881,12304,12181,11775,8008,7705,5650,7029,12004,13420,3857]),(270205,[6692,8083,7251,9996,9736,3734,5912,6739,7556,6074,9986,9780,14267,6898,12829,8343,9548,2846,5539,10764,11406,10881,10784,9046,12488,7931,5724,4697,7921,11763,11399,3592]),(340588,[7191,9888,13298,10489,11874,15024,12563,13599,1365,10296,12008,13039,10868,11629,11862,13485,12888,12375,9514,9999,15925,6453,14111,8601,11999,8325,9102,12134,11708,13045,1868,4063]),(336960,[11031,16398,4004,11580,14300,12359,10255,11807,13490,9130,12345,10094,9115,14424,6015,8240,7918,4958,15555,8976,10992,10814,7809,12108,15275,10039,4519,13243,12920,6545,8365,12337]),(326034,[6802,8928,10320,5325,10840,13719,2662,8675,14126,12126,8582,6208,8512,14318,14025,13326,7194,13459,7415,9416,8305,9065,5629,7985,17232,9482,14572,6697,13557,12744,14350,10438]),(278911,[7635,3327,10481,13363,7225,11429,7338,9144,5878,5610,9879,11200,6780,4789,11323,6486,8768,12243,8335,5196,2876,4520,8472,16247,8398,8101,6399,12038,14384,10132,6250,14665]),(320012,[7395,10590,10892,4605,5216,8771,12839,5604,7568,14322,7156,15883,8190,5424,7264,7419,6315,8618,17191,16516,7933,10601,13590,10929,11030,11175,13119,12473,11467,7411,14870,7636]),(313676,[14419,12542,12528,10602,3104,10206,7212,2281,13225,11392,15367,10597,15147,10470,10207,13290,9160,9871,11309,8104,12093,6039,2808,10488,7664,12362,9712,11201,4183,7948,7884,10261]),(292505,[10082,12946,12914,9544,10042,10474,7008,12606,9657,5752,4663,9244,9037,11985,236,10510,10007,10232,3995,7918,3156,10492,10638,5495,9665,12144,9377,15950,5006,9999,13521,8210]),(317431,[12303,10119,10279,12088,2101,7063,11394,2982,11096,11769,16731,7256,15928,10990,9487,14881,6561,14632,11889,7519,10793,5945,6223,10565,6995,11099,9026,13215,3973,13330,9256,9943]),(328219,[13019,15303,6055,8751,13855,5774,10008,14117,10716,7315,8930,10184,6000,13651,8412,10424,6214,10003,19425,7624,10773,11736,7707,15813,11790,10163,2355,9301,8772,15509,8421,10099])]
private def n4_2 : LNR := [(305487,[9458,9345,8778,8445,10811,12169,11002,8861,11043,8790,10933,9962,9350,10147,12815,9897,7634,10058,8049,11297,9531,10334,9913,7895,8942,8509,7604,10175,7283,6793,9615,10049]),(321250,[13005,6760,11438,9434,10114,4785,10943,15463,10877,14111,13763,8849,12133,12442,10260,6766,10783,6571,7612,15893,4103,12233,6718,11595,9794,7231,11705,9977,11555,10125,5416,8796]),(296095,[8247,5237,4824,12683,9246,7576,11138,7909,8539,6722,11193,10190,12145,7758,8357,9912,9782,5531,3919,8756,14190,12530,8556,11957,15752,9264,7576,5359,8454,13743,14286,4764]),(310554,[5918,10204,10213,10427,5924,5252,12130,15583,16909,10868,10471,11256,6974,7157,8063,8237,9537,12901,9398,8296,13698,8335,10220,2196,9192,10688,7651,7496,12355,12116,7961,12928]),(310181,[10714,5550,14182,10892,10061,9391,6823,12514,4913,7527,12843,11702,10492,13923,10498,11169,9002,4948,13252,2279,11302,11246,10546,6856,6416,10427,12577,7174,10357,4883,13378,12344]),(330301,[11600,16231,7888,6530,14111,8703,12816,12189,10163,5336,11557,9866,6530,14161,7911,7754,7902,8036,17658,8903,10666,8781,7265,14359,13040,9930,4274,11929,11278,11712,11637,9585]),(323843,[13808,11157,9508,11291,11053,10351,12789,6923,8005,7184,5373,6561,13444,5305,14436,5174,15977,9803,15291,11359,8656,10208,8939,4116,9896,11156,13108,10730,10617,10230,10081,11314]),(285782,[8736,9256,9594,8948,9654,10339,10352,7377,4710,9313,7840,12051,8577,4027,10261,10181,6199,8758,5800,6416,6306,6932,5168,12797,7994,9123,6659,12726,15457,12597,6177,15457]),(336625,[8054,8068,13865,10254,9218,10166,9541,7047,11408,13514,8111,14963,10595,5649,8534,9644,3513,11522,13996,14339,8460,11018,14534,11396,9974,8557,12097,12755,12880,10347,16535,6071]),(326658,[10173,12966,9948,10033,4685,6063,9098,3305,12495,10984,15606,9533,16989,11492,10382,13732,10703,13638,11439,6864,10399,6508,8472,13073,6747,10347,11548,12819,4530,11419,8772,11896]),(288550,[7313,12827,10716,11631,9320,10449,6638,10955,9660,4941,5414,8176,8654,13465,547,10410,10942,10374,5146,9868,3948,11302,10185,5675,9487,11275,10523,15197,5056,10266,10212,7978]),(306331,[8429,9010,7613,4124,11089,13248,928,9168,13510,12048,7265,6968,5973,13395,12938,11803,10381,11959,9189,9075,9429,6794,5380,9044,13500,8937,14892,6443,14530,10937,10756,7576])]
private def n4_3 : LNR := [(304456,[8302,9887,8993,9172,9589,11299,10763,9572,9106,9148,9409,9817,8772,10202,11486,9755,8698,12033,8127,11616,9980,12087,9871,10141,8982,7867,7680,9128,7617,5577,9206,10574]),(323821,[13898,6846,10747,8028,11202,4509,11852,14593,12406,11686,15010,9748,10421,12298,9066,7097,11665,8805,6541,13199,5499,13317,8167,12966,7470,5805,14141,10426,11649,10919,5366,8479]),(310045,[10659,9690,7237,3394,7917,13874,2164,9936,10703,15242,5437,6263,6373,13084,10548,10153,10584,11690,10105,7504,11885,10373,6543,10862,14193,7821,14537,8607,10741,11821,9055,11050]),(340808,[9608,12163,11397,8967,10402,14809,8423,16022,5191,8470,11814,13435,13772,9007,11388,9992,11378,12113,8601,12839,15124,4624,14662,9216,11056,12243,10819,10975,10588,11154,5813,4743]),(298885,[9282,7144,13327,9406,10903,5905,7715,11080,3409,9492,10734,12791,9308,15665,10668,9959,9496,4508,11463,3841,12471,9048,10786,6036,4738,9001,11813,6482,11391,5432,12500,13091]),(297594,[10361,12444,11264,11147,9746,9708,7884,10825,8539,8911,3237,11206,10811,11149,2250,11401,9073,8906,3991,8189,6218,14153,7473,5012,10633,13065,8441,16308,7358,10910,8936,8045]),(334966,[14848,9578,10794,16466,14060,8411,10560,6676,8175,7058,7507,6773,11095,5412,12608,7941,14662,14307,12245,11717,11573,11207,7386,4622,12848,7189,12031,9946,12958,9512,13022,11779]),(304822,[8927,8651,10030,7155,8368,9174,10373,9291,6782,9025,10243,11028,9316,3669,12316,9442,10890,10084,5651,5567,5551,5593,10123,14367,9890,9908,5824,14039,14458,11801,9763,17523]),(340166,[9739,9491,11990,9694,8148,9663,14209,4511,9677,17292,9530,12444,7341,8349,8645,9228,4637,9445,13211,13155,9497,12328,16152,9673,11673,11939,11704,13336,12933,9524,13861,7147]),(323037,[13278,9227,9491,13458,12123,12910,13167,5675,9467,6114,6100,5886,14636,6130,11237,7281,14814,11720,16022,10603,10550,12319,7708,4081,8518,6447,12484,8986,13203,10045,9251,10106]),(303523,[3113,9400,9680,14134,6251,8545,13055,16586,17394,12577,7959,8268,7895,5967,7098,11515,10856,9766,11832,9758,10623,4290,10004,6932,7246,9545,8976,4781,8598,10092,9082,11705])]
private def n4_4 : LNR := [(309869,[8436,11803,9243,9801,9535,9883,11524,9940,9515,8893,9836,8080,7991,10236,12310,10993,8574,12431,7185,11018,9470,10802,9311,10615,9423,9568,8616,9895,9460,5792,10616,9074]),(313720,[7855,16639,8216,7771,15119,11119,9771,7930,11559,5165,14835,8782,8399,12128,4287,7987,8184,6548,16528,8863,10256,10141,5800,12501,11686,11478,6926,8780,12583,9036,6803,10045]),(310100,[5000,10603,11511,10838,6465,7817,13502,13362,17179,13180,8266,13194,6841,7481,7707,9828,12078,11096,8537,6567,13202,7441,9840,4464,10333,7974,6661,5670,12513,10985,7913,12052]),(321947,[11758,7376,11123,7293,11174,12021,11161,15421,4630,8938,11613,9470,9548,8879,10141,9453,8786,15734,10238,8800,12874,3903,15423,8434,12395,15239,11727,9973,9189,11639,3550,4044]),(316700,[12595,8546,10594,11242,5600,9334,8969,2530,13936,10143,15308,10177,15161,11965,9733,13150,8361,13708,11787,8927,12436,5402,3619,8846,7710,8539,8449,14413,5124,10762,10344,9290]),(294802,[10678,11699,10162,8601,12627,8772,6199,10046,9826,7778,2927,8928,12314,11266,0,10805,10686,11481,3664,7673,5935,9087,13057,7657,9736,10389,11560,14117,3811,8624,12319,12378]),(328198,[12725,12745,11419,14431,12331,11316,13585,7771,6318,11505,7432,4212,12827,6086,12994,3951,13146,12703,12162,9254,9363,12497,7134,3238,9552,9633,12356,8206,9991,13318,12525,11472]),(302424,[10912,4975,8418,9799,10320,12040,8540,8320,7930,8434,9944,8373,6786,3069,12869,11797,10013,9248,7977,5233,6234,9524,10725,12538,8200,10441,3811,15954,13572,13349,6978,16101]),(286418,[7927,5540,8234,11842,8663,12044,8147,8720,7038,6746,8716,12499,7448,4942,12212,8126,9833,9590,8335,5995,3383,3434,9170,16439,6734,6805,7147,13182,14533,11085,7401,14508]),(342338,[9578,12319,12170,12070,14047,14471,8549,13319,4730,11392,11270,14147,10498,8304,12475,10150,11101,11111,8622,11946,15093,4132,15405,12624,11354,12452,12537,9876,6142,10816,2834,6804])]
private def n4_5 : LNR := [(312545,[9589,11071,8575,8278,9214,12023,11205,10060,8956,9968,11347,9621,9666,11611,11324,10004,9204,11504,7788,11224,7441,9952,10474,8502,10264,9552,7000,8399,8094,7698,11746,11191]),(292393,[10388,6655,7438,8680,6934,6586,9242,7368,10576,2845,9630,9581,11533,6256,11442,8203,10836,6229,5981,6996,11633,13602,12844,11751,16836,11987,7883,5938,7729,11793,12011,4987]),(285768,[10680,12048,4203,9875,5730,5449,6767,5336,9453,6039,9142,10292,11924,6374,11305,10914,11611,3101,3542,9479,13475,11637,11791,11684,12514,11843,7863,5288,9066,10644,11955,4744]),(331731,[10681,6521,14008,11344,10732,11085,6745,12501,8948,8492,10114,11734,11396,15603,12367,10475,8723,4835,12395,4998,11834,11928,12728,8152,2933,12223,10971,8032,11528,9879,15749,12077]),(326597,[9038,17273,6110,10508,14673,6615,10435,10551,11229,7082,10153,7786,7725,13737,8431,9851,7314,9620,18376,6967,10837,10757,8271,15680,11389,12560,5029,10487,10001,9319,8247,10546]),(325567,[8371,8398,6955,7388,9880,13095,5458,10180,12224,10860,5797,7652,4489,13758,13439,13707,8156,12222,8662,9868,11307,8993,5509,11006,14023,9508,18335,8573,11282,13157,10854,12461]),(304155,[6392,12581,12330,9814,5030,6849,13767,15474,18037,9889,7987,9156,6242,5265,7544,10669,11142,9652,10279,8823,12994,5964,11395,6248,7093,8062,9611,4517,8460,10276,8457,14156]),(326458,[8470,10050,13879,8724,7163,10218,11905,4208,9410,15335,8043,14421,5163,6866,6948,8027,7009,9307,14721,14695,8859,9713,13706,12834,11781,9720,12257,11185,10268,8913,15376,7284]),(314110,[5827,8491,10601,7366,6201,6736,9523,5545,7338,14288,8799,16324,9973,7241,7462,9513,5847,11299,16646,15101,7041,12379,13324,10674,11120,10012,12323,10270,11589,6975,11837,6445])]
private def n4_6 : LNR := [(316766,[8594,9706,10294,9080,10616,11812,13386,9257,9025,9616,10657,9231,8458,10528,11630,11873,9666,11696,7981,10935,9323,10712,8266,10008,10025,10917,8300,9254,7524,7149,11102,10145]),(345400,[11888,7642,13014,5625,12312,4444,11316,13718,13007,12802,14299,9375,13099,11575,10457,8071,14821,7923,6021,14837,5562,13210,12650,15089,8208,7083,12851,10684,9400,12580,9070,12767]),(306719,[6470,11225,10645,11682,6493,6362,14870,13688,16501,8145,8639,10920,7732,6673,4904,12373,8526,10965,9782,8830,11673,6627,11152,4839,9333,9334,10344,3571,10975,11116,8235,14095]),(336635,[13520,13361,13424,9459,10628,13520,8178,13914,5548,8311,10433,10293,9271,8485,11762,14320,9596,10326,8147,13868,15444,5922,16682,9506,8993,11012,8867,11108,11999,11513,3311,5914]),(304972,[7880,5358,12663,11616,10457,7686,5774,9871,4792,8142,10691,10932,9440,16210,11387,12064,8824,4816,12450,5975,10317,8587,12937,6384,4059,11845,10771,7230,11317,6579,14253,13665]),(326060,[10701,14622,5800,9183,13625,8389,12090,11938,10315,6516,9919,10473,7613,15485,7194,7188,7085,8609,19215,9756,10281,10517,7314,14777,10960,10962,3097,9663,9870,13363,9089,10451]),(318521,[13639,11395,5067,12889,14945,10003,12541,5196,7612,9166,6546,9145,11176,6905,12855,5693,17112,13169,12923,10180,10022,9805,8948,3701,6067,8044,12796,7410,10556,11715,10764,10536]),(284791,[10595,13167,12645,9494,10909,8564,7183,10468,9682,8045,5179,7135,7430,11013,2613,10400,12353,8964,6544,6607,5844,10363,8757,4957,8863,10071,10155,18146,3838,9695,10363,4749])]
private def n4_7 : LNR := [(302877,[8687,10898,11059,9071,9654,12049,9548,8037,10178,9068,11169,9008,8234,10245,10535,7741,9641,11653,8498,9590,8999,12664,10037,9087,7609,10264,6897,7747,8429,8638,7933,10010]),(318932,[9322,11719,7464,5547,6488,15834,5974,10353,10564,11917,6165,5499,6049,12881,12343,13394,9342,10615,9679,9167,10507,11401,5518,11700,11948,6986,17806,7993,12677,12087,8685,11308]),(320378,[5415,10164,11218,15226,5567,7924,12361,15894,17187,10803,8436,12012,8911,7712,6451,10563,10808,12709,9997,7396,12886,6704,9995,7224,10958,7573,8070,4518,10180,11706,9813,13997]),(342584,[9691,12255,11165,9414,10282,15070,11367,12964,3917,8810,12191,13380,11213,10806,10710,12181,11805,10533,8943,13682,14170,5121,15174,7522,11817,12919,10393,10475,10460,14124,4212,5818]),(320529,[11489,5427,13166,13678,10386,9854,8403,11025,5216,8424,10179,14141,9888,15577,11150,13193,8850,4883,13874,3625,10749,12538,10958,8282,6130,9962,12742,6307,8908,5581,12679,13265]),(283648,[9660,10802,9879,10498,12542,11467,4361,12155,9704,11443,5330,9600,10640,7773,145,13284,13582,8357,8521,9353,3715,9324,6792,7439,9002,11532,8986,12671,4015,5119,10444,5513]),(325637,[13008,11310,9690,14337,12050,8942,11106,8557,6911,10705,4298,511,13946,7270,14090,7401,13770,11009,13378,12785,11848,11028,8094,6554,7806,10758,9341,11136,13378,8798,11632,10190])]
private def n4_8 : LNR := [(304211,[10200,9046,9391,8272,10658,12810,11512,8582,9486,10612,10593,9415,7803,10027,10900,10601,9638,10239,8559,10620,7813,10668,10682,8366,9025,9865,7236,7725,6809,7184,9511,10363]),(329295,[13051,6695,7978,10465,11826,3310,10281,14343,11773,14268,13386,9737,8788,11781,10882,8991,11913,8256,8405,15146,6051,14977,9116,11919,5845,7940,12498,11437,9514,13208,5467,10048]),(285573,[10219,6357,5582,10749,8696,7231,8173,6623,9936,7240,7210,9547,11140,5802,11006,9478,11188,4546,7104,8053,13193,12077,11524,13479,13181,8727,7980,4555,6123,12889,12787,3178]),(269950,[5637,8304,4878,9469,7052,5772,8766,6884,8432,9381,8636,6334,12009,6485,11073,8670,11661,1527,7364,8802,11402,8735,11704,11738,12373,10226,7113,4644,6747,12563,11972,3597]),(307752,[7951,7894,14210,11950,12690,5941,4692,10152,5957,10323,8343,11833,12911,17084,13401,9946,6973,5843,11604,5315,11718,10150,12108,7234,4465,9581,9299,6416,11054,6027,13272,11415]),(326508,[8942,8835,12896,6259,6543,9470,12255,7986,9283,11961,8179,14095,8278,6433,7860,8591,4224,9952,13923,16121,8608,11276,13145,13143,11667,8175,12241,13668,13131,6061,15637,7670])]
private def n4_9 : LNR := [(310730,[9030,9761,10419,8487,11968,13257,9896,8579,12021,9949,9790,10834,9386,9188,12288,9814,9050,10612,9366,10874,8045,11111,9547,9089,9481,8419,7376,8365,6757,8798,9340,9833]),(328998,[12917,6258,10848,9841,10905,4058,11890,12849,13782,11095,13515,8438,10733,12262,10287,10125,14519,7144,8118,15853,3556,11547,10115,13488,8308,8816,13245,9340,11091,10245,3853,9957]),(282664,[10447,8127,7108,12415,8773,7130,10351,8215,6594,11963,9214,8013,10119,5692,10502,9754,9221,2289,5427,7666,12263,10236,8646,13144,14456,9842,8026,3676,4724,12911,12914,2806]),(338829,[8897,11104,10594,10018,12388,14818,10506,14391,3458,10145,12508,13463,12356,9830,11303,8439,11087,12140,7766,11422,15257,5568,14964,10639,12257,12578,12483,12154,8948,9873,2375,5100]),(275202,[5713,4937,8671,10273,7227,11494,7839,7790,5210,7154,9748,10457,7618,5780,10413,6642,10534,10722,8277,5768,5396,6007,9171,14869,6791,5803,4871,13482,15657,11130,6149,13609])]
private def n4_10 : LNR := [(302493,[10075,10080,9166,8387,11186,11648,11183,8299,9476,10364,8850,10228,8404,10407,9965,10757,8301,11862,7244,11131,8991,11258,9962,9505,7130,8715,7146,7210,8408,7951,9145,10059]),(334735,[12711,3559,11788,10353,10885,5638,9859,14345,13249,11295,13721,10433,9220,11335,10602,7856,15506,8432,9130,16260,6626,14844,8635,13602,6895,9726,11229,10727,10212,10834,6617,8611]),(296189,[5185,12538,8804,11447,3977,4468,12301,16799,15989,12227,8688,10315,6324,5491,9652,8473,9400,11448,9542,6168,15152,9813,10060,5462,7830,7933,9578,9254,9961,5723,5978,10209]),(316037,[12437,11357,6579,12612,13343,9342,11182,7218,5908,8902,8649,5045,13480,5778,10569,3916,14709,14477,13265,12959,9848,8359,6983,3927,8849,10217,12329,7781,11614,9403,13276,11724])]
private def n4_11 : LNR := [(296406,[10092,9738,8060,8145,9202,11996,9997,8704,9692,9856,8904,9603,9615,9306,9088,9861,8910,11907,8909,10204,8729,10838,9507,11364,7960,9206,8474,7282,9215,5046,8277,8719]),(307105,[8614,9157,9684,4451,9232,12497,3252,8406,11203,11340,6141,2463,7685,14585,10058,8977,6592,9598,7356,12595,15004,7931,4433,10663,13364,8715,16079,10408,13199,11569,9648,12206]),(304186,[8230,12968,9984,12212,13304,12433,6994,10266,11499,9068,6921,11404,10572,12681,2647,9140,12294,7035,5905,8980,4696,10574,9350,4792,13222,8673,8668,17763,6044,6548,10251,9068])]
private def n4_12 : LNR := [(312333,[10321,8139,8607,8388,8700,11537,10163,12310,8017,9003,10652,10144,9068,9840,11320,8931,8607,11546,10224,11692,9321,11850,8251,8869,10459,10221,7224,9298,7530,8801,11796,11504]),(322404,[12483,5864,13339,8399,14171,7806,9138,10556,7604,9133,8408,12054,13998,14361,7363,10135,7707,7282,8202,3624,11997,9724,15981,8515,6351,10608,11445,6135,11320,7149,14389,17163])]
private def n4_13 : LNR := [(306818,[12018,9991,9995,9618,6820,12462,11272,8242,9967,8459,8693,10274,8682,11788,10359,9595,9850,11039,8431,10824,8464,10522,10397,9101,9251,10963,7272,6827,8804,8635,8945,9258])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 32 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9758 3046994048 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9758 3046994048 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9758 3046994048 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,4,5,6,7,8,9,10,11,13,15,16,20]
private def cSh5 : LNN := [[11,0,0,2,3,4,5,6,7,8,10,7,11,2],[0,11,1,6,2,3,4,5,11,7,9,8,7,3],[0,1,11,3,4,5,6,2,8,9,11,11,10,6],[2,6,3,11,0,1,1,0,2,3,5,7,8,7],[3,2,4,0,11,0,1,1,6,2,4,11,7,8],[4,3,5,1,0,11,0,1,5,6,3,10,11,9],[5,4,6,1,1,0,11,0,4,5,2,9,10,10],[6,5,2,0,1,1,0,11,3,4,6,8,9,11],[7,11,8,2,6,5,4,3,11,0,1,2,3,7],[8,7,9,3,2,6,5,4,0,11,1,6,2,11],[10,9,11,5,4,3,2,6,1,1,11,4,5,9],[7,8,11,7,11,10,9,8,2,6,4,11,0,2],[11,7,10,8,7,11,10,9,3,2,5,0,11,6],[2,3,6,7,8,9,10,11,7,11,9,2,6,11]]
private def cU5 : LU1 := [[(6,10,13,20000),(6,10,13,20000),(4,5,10,20000),(4,5,10,20000),(4,5,10,20000),(5,10,11,20000),(5,10,11,20000),(4,5,10,20000),(6,10,12,20000),(6,10,12,20000),(6,10,13,20000),(5,10,11,20000),(6,10,12,20000),(6,10,13,20000),(6,10,12,20000),(5,10,11,20000)],[(2,9,10,20000),(2,8,10,20000),(2,8,10,20000),(2,9,10,20000),(5,10,13,20000),(5,10,13,20000),(6,10,11,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(7,11,11,20000),(7,11,11,20000),(2,9,10,20000),(2,9,10,20000),(5,10,13,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(6,10,11,20000),(5,10,13,20000),(2,8,10,20000),(2,8,10,20000)],[(3,8,12,20000),(3,8,12,20000),(4,10,11,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(6,12,13,20000),(6,12,13,20000),(3,8,12,20000),(3,8,12,20000),(6,12,13,20000),(6,12,13,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000)],[],[],[(6,11,12,20000),(6,11,12,20000),(6,11,13,20000),(6,11,13,20000),(6,11,12,20000),(6,11,12,20000),(6,11,13,20000),(6,11,13,20000)],[(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(148381,[6580,6263,5238,4776,4782,5711,5043,6366,5137,5339,5237,5275,7181,5446,5333,7019,5275,5515,5673,6622,5988,4890,5178,4871,6710,6933]),(115663,[5057,3128,4999,2620,5381,4116,4662,5041,3210,4403,7683,5598,5540,5837,5326,5305,3152,3296,3365,6224,2565,4460,3510,3383,5059,2743]),(113377,[5347,3558,4988,3021,4524,3909,4290,5810,2555,5016,7558,3215,5368,5772,5724,5980,3097,3092,3018,4768,3070,3915,4448,4399,4005,2930]),(151038,[2830,7058,6810,7460,4800,2429,7898,4093,6221,6239,5664,6901,7254,7080,6767,7736,6270,1970,4493,5032,6808,5699,6349,6765,5108,5304]),(139684,[8038,4243,5657,3532,4530,5457,5770,3424,10177,5419,4538,5290,7104,3618,3960,4469,6277,5691,5223,2919,4849,5305,7160,6089,7458,3487]),(140230,[5272,5921,5072,5573,4036,2735,5119,6073,5064,5429,4806,4246,3725,7220,5169,4196,6494,8989,5953,5292,10102,6153,4134,4010,6781,2666]),(138806,[3125,2542,2744,5211,6137,5038,3928,6303,7004,4248,5775,5006,5439,4778,6569,4281,5297,3793,8743,5112,7128,7522,6956,3707,3978,8442]),(138950,[3371,6855,5947,7284,7952,5608,4233,3549,8476,5694,5829,5782,3617,5920,3490,5888,2269,7821,4185,6304,4505,2948,5709,3374,5332,7008]),(151477,[6016,7185,5545,7538,8495,8762,6165,5348,4598,4177,6617,4939,7896,6063,5556,6445,7083,6543,6904,3139,4361,7457,3248,3660,4598,3139]),(140017,[6554,3139,4066,7318,7002,3626,5538,3688,2858,6526,2553,6586,7133,6083,5334,3125,5547,7081,7157,6095,4423,3972,4383,8251,5052,6927]),(135346,[5891,8836,4358,4591,4399,7873,5179,6366,4982,7937,1805,5203,2657,5441,5118,4144,7921,2217,7015,7428,3707,4529,6542,4005,3391,3811]),(152997,[6627,6740,3875,8501,8828,7568,5552,7669,4765,6644,7217,4699,7179,5938,5869,6936,6108,5847,6606,492,4436,6499,3828,4938,6184,3452]),(140511,[6891,5945,4621,7408,3347,5170,5314,5642,5044,5740,8675,4841,3454,2965,5311,4194,8466,5949,1751,4833,4964,6367,3897,6377,4365,8980]),(154046,[3663,5726,6534,8780,4802,2910,7193,3610,6704,6070,5744,6760,7227,7401,8925,7678,6768,2207,3772,6284,7105,5243,6605,6140,5038,5157])]
private def n5_1 : LNR := [(146752,[7274,5855,5509,4682,5634,5873,5243,6024,4991,5064,4353,5762,6386,5655,4548,6986,4700,4638,5806,6502,6403,5546,4957,5826,5933,6602]),(155685,[4848,5881,7036,2731,7078,5789,3750,4168,5555,7917,6875,5287,3444,4383,9084,7228,5205,7639,5764,7178,5498,7318,5042,9718,6683,4586]),(141664,[3848,7684,6928,6855,7860,5171,4508,3812,7578,5175,6429,4981,4234,5666,2882,6267,2694,8291,4707,5986,5100,2631,6494,3503,5125,7255]),(146842,[2748,7680,7088,6569,3748,3514,7435,2960,6313,6605,5455,7334,8065,6917,7114,6305,6122,2085,4362,4370,7513,5849,4761,5633,4386,5911]),(141048,[8071,2955,4754,5104,2867,6428,6071,2499,9365,6444,5343,5735,7165,3738,5566,4228,4904,5027,6484,3666,5074,5357,7032,3922,8701,4548]),(141723,[5810,5046,4427,6088,3782,3432,7024,5962,5384,5007,5353,1957,2273,9777,4924,5265,5799,7201,6587,5567,7978,6413,4199,4240,7873,4355]),(142887,[3298,2228,5231,3836,8597,4913,5054,6726,7130,4453,6894,5143,6073,4694,5332,2822,5815,3951,8963,5316,7824,7590,5304,4599,3306,7795]),(140924,[6569,6025,3631,6682,4114,5799,7720,5218,3740,5703,8110,6796,2940,2682,2799,4282,7394,5487,2508,5302,5251,7750,4948,6039,4943,8492]),(154246,[6451,7066,4017,8593,8760,8447,5913,6112,4868,4057,6290,4777,7658,5401,6983,6967,6540,6441,6190,3193,4924,7363,4583,4323,5212,3117]),(136596,[953,2850,7024,6480,2133,8628,5493,8198,5405,4336,2983,6237,4303,5458,4472,6894,5208,6198,5338,3516,4667,4920,4360,7811,6543,6188]),(142786,[6973,4690,5464,5885,5566,2982,6744,4954,2941,5697,2972,5804,8064,6512,7906,2779,6098,9093,6058,6016,2222,4027,5021,7169,3299,7850]),(147698,[6281,6887,3750,8385,7844,7040,3065,5473,4915,4127,5636,5757,7917,5361,6481,6936,6207,7053,6194,3945,3940,8696,4236,3843,5401,2328]),(143060,[8156,3938,5583,2953,4222,5107,6555,4342,10607,6295,4523,5514,7035,4299,4209,5461,6372,6605,5315,3266,3049,5801,7698,4571,7428,4156])]
private def n5_2 : LNR := [(151143,[6265,6171,5011,4636,5967,5833,6067,7504,5706,5183,5641,5462,6641,5795,6026,6446,5607,5383,5458,6106,5874,3816,6159,5486,6781,6119]),(139185,[8591,3297,6053,4805,3656,4852,6810,2825,9252,4636,5020,5426,6823,2522,4007,5173,6303,5786,7087,3715,4091,4847,7253,6019,7087,3249]),(142298,[5910,5774,4044,5413,4306,3739,6350,5191,5595,4284,4590,3471,3322,8910,4608,5335,6157,8256,5709,6889,9265,7004,4018,3937,7009,3212]),(138178,[4444,3046,4131,3912,7627,4276,2384,6560,6636,4928,5328,4673,5309,4993,5605,5028,6328,3522,7531,4292,8143,7038,6161,4364,2783,9136]),(138658,[4572,7413,6827,8279,6916,5671,4005,4409,7504,5539,6460,5277,3181,4386,4005,5947,1377,6561,5349,6213,5455,2557,5054,3486,4894,7321]),(151952,[2848,6799,8250,7132,3985,3191,7604,3292,6237,6008,6121,6412,7501,7437,6998,7491,6999,2031,4369,5902,5896,6550,5786,5297,5903,5913]),(143208,[6738,3029,5316,6431,7163,3708,7087,5013,3275,7636,2254,7308,7497,5849,6639,3790,4262,8545,5429,6648,4193,4533,3869,6323,3712,6961]),(135994,[1995,2901,7058,6315,2295,9583,3842,6196,4294,2800,2721,5486,5657,5918,5214,6030,5744,6666,4484,5389,4377,5736,6909,5359,6738,6287]),(145512,[5711,6749,3796,5574,5999,6391,9112,6631,4640,5322,8297,6959,3549,3269,3408,3083,6524,5610,1688,5569,4506,8350,4801,6155,5871,7948]),(148035,[6711,5012,4271,7564,6221,6288,6483,4710,3471,4499,8773,7166,3826,4284,4028,1829,7451,5710,1305,6323,6772,6564,7550,6424,7292,7508]),(143347,[6092,7095,5206,5983,4559,7284,4207,7209,5222,10976,4197,4813,3398,6860,4315,2911,7716,2982,7152,5909,3513,4608,7723,5648,4362,3407]),(135631,[4801,9709,6861,6989,6639,4136,3846,4176,7306,3925,4422,5197,2256,6364,4397,4663,2290,6097,5778,4678,2996,3503,6313,3883,6129,8277])]
private def n5_3 : LNR := [(148093,[7080,6365,5999,5256,5076,5462,4422,6816,5033,5381,5499,5581,7026,4828,5236,6261,4719,4830,5830,6338,6293,5221,4895,5647,6468,6531]),(116787,[5246,3387,3395,2805,4383,4993,4911,4497,2637,4698,7845,5915,5316,5872,5133,6408,3519,3525,3852,5846,3839,2795,4514,4269,4403,2784]),(160293,[6723,5952,6766,1780,6925,6519,6437,5214,5152,7285,7009,6266,2489,6682,9687,7416,4353,7268,6166,5127,5411,6670,6445,8372,6143,6036]),(156325,[4806,7498,6507,1578,6291,5466,4381,6025,6341,7701,6675,6320,3813,5218,9640,6900,4715,8524,5624,5890,4541,7289,6597,8019,5397,4569]),(111630,[4370,4291,4263,2118,4420,4182,5631,4552,1940,5216,7316,4038,5216,4804,4924,6392,3061,3386,3720,4353,4405,3291,3977,4288,4329,3147]),(151862,[3064,7085,6293,7430,3989,3158,7347,4190,6205,7516,5358,6943,7810,7516,6414,7632,5826,2363,4052,5422,6430,6639,7624,5503,5015,5038]),(136936,[8729,3772,5789,4163,3608,5002,6182,2778,10153,5190,4535,5014,6150,3455,5620,4810,6104,5231,5869,2744,4521,5436,5843,4559,6672,5007]),(145219,[3753,1631,3821,4639,6982,3933,4411,8321,7456,4822,7028,4497,5534,5177,4968,6494,7116,4651,8532,7213,6195,6435,7523,4494,2457,7136]),(148519,[7049,5913,5336,7818,9145,8038,5853,6237,4117,3769,5207,5940,6416,5319,6347,7823,6653,6040,5943,1924,4258,7979,4415,2693,4557,3730]),(139274,[5780,3273,5523,6316,6743,3771,6994,4555,3184,7545,2017,5169,8337,5279,7268,2396,4977,8220,5582,6206,3994,4587,3841,6350,4528,6839]),(151979,[5355,6610,5081,7948,9920,7682,5583,6780,5524,4797,6817,6081,7284,5525,6410,5833,6937,5639,6314,3413,3753,7098,2909,4057,6148,2481])]
private def n5_4 : LNR := [(148806,[6756,6466,5943,4976,5494,5172,4881,7051,4994,4277,5439,5764,6785,5342,5476,6144,5535,5057,5640,6277,6089,4568,5140,6180,6854,6506]),(113021,[4342,4517,4004,3107,4516,4113,5316,5417,2914,3547,7518,4717,5291,5271,6396,4423,2518,2858,3570,5241,3068,3597,4991,4412,5053,2304]),(155631,[5898,6579,7867,1426,6300,7372,5963,4136,5075,7105,6734,4446,4201,5456,9153,6551,3659,7206,6000,5908,5513,7748,6467,7966,5112,5790]),(154904,[5376,6141,6933,2780,5925,7671,3561,2983,4988,6458,7153,6578,4059,5369,9967,5366,4522,7347,6162,5977,5969,7153,6664,8115,6545,5142]),(138927,[4247,7863,6709,6751,7580,4897,4314,4308,7474,5831,6714,5040,3218,6221,3138,5750,2655,7036,5694,4043,4962,1892,5460,4544,4987,7599]),(151354,[3170,6733,6960,7356,4306,2491,7143,4390,5960,7397,5352,8778,7371,7196,6681,7696,5327,2687,4369,5004,6645,6429,6324,5510,5020,5059]),(138728,[4294,5886,5383,4206,4886,2972,6289,5876,4426,4957,4620,3545,3755,7043,4509,4820,7384,9562,5011,5401,9682,5778,4808,3223,7288,3124]),(142684,[6170,5873,4223,7569,5982,4213,6705,6456,4550,6757,7360,7284,2811,1835,3027,4271,6159,5312,1168,7086,4463,8316,5292,6685,6507,6610]),(150972,[7136,6931,2118,8495,8117,8124,6720,6390,5109,4311,5982,5196,6924,5059,6457,8268,5397,6184,6766,2414,5848,7073,3935,4888,3727,3403]),(140965,[6192,4132,4555,6571,6114,4252,7544,3460,2405,7259,2454,4724,8721,4986,5776,3532,4801,8192,7064,6440,3945,4552,5293,6688,4067,7246])]
private def n5_5 : LNR := [(147326,[5754,6845,3947,4707,5396,5492,5192,6361,5868,4410,5005,5396,6914,5520,5219,6625,5488,5839,5674,7045,5193,5414,5348,5836,6693,6145]),(111032,[4114,4306,4155,3163,4402,4405,4002,4486,2240,4052,7581,3149,6014,4477,4496,5511,3909,3557,3806,5143,3286,4109,5196,5217,3982,2274]),(158417,[5312,5526,5826,3264,5665,7174,5252,4272,4368,7389,7721,5457,3163,5671,9312,7666,4479,7693,7304,5766,5364,6372,8742,8278,5904,5477]),(142816,[3208,2685,4893,3647,8094,4485,4664,7560,7791,5268,6445,4563,6311,5044,5639,3118,5377,3039,7825,5955,7110,8090,5914,4721,3403,7967]),(139067,[4551,8438,6886,7215,7143,5463,6049,4721,8159,4447,5386,5888,3433,4845,3381,5695,1028,7606,5367,5298,5009,2803,6139,4705,3100,6312]),(142254,[8353,3654,6248,3841,4719,5363,5104,3896,10564,8190,5506,4042,8424,5273,2916,4248,6224,5004,4023,2574,4223,4727,6911,6214,7964,4049]),(137561,[5990,7971,5087,4290,5863,9094,5405,5392,5319,7665,1345,5919,2254,6008,4891,3953,8505,1919,6425,7886,5162,4057,5648,4258,3693,3562]),(145002,[5799,6884,4592,5371,5020,5863,7370,6325,3553,4962,8315,7598,3812,2657,3132,3551,9013,6897,2364,4175,5663,7037,5649,5435,5168,8797]),(136931,[2158,2354,7481,6997,2169,8441,4378,8218,5642,4219,3107,6218,4473,5668,4269,6945,5590,6769,5063,4108,4366,4950,3131,8595,5872,5750])]
private def n5_6 : LNR := [(147832,[5701,6406,4273,4784,5590,5635,5870,6171,5060,5033,5115,5267,6958,5162,4943,6650,5478,5546,5418,6097,6457,4184,6254,6350,6889,6541]),(114216,[5368,4135,4016,2393,5338,4495,4769,5315,2891,3506,7720,4883,5297,6701,5711,4325,3192,2784,3359,4152,3755,2890,4228,5196,4550,3247]),(140125,[5422,4777,6290,5591,4399,2810,5744,5182,4344,5239,4831,1926,3274,7513,4535,5943,7830,8226,5741,6333,9197,6261,4986,2879,6759,4093]),(143666,[3006,3777,4434,4036,7758,4400,4561,7529,7659,3787,6511,6228,5934,4484,4378,2612,5528,3550,9294,5452,7348,8144,6680,5891,4296,6389]),(149287,[3574,6824,6768,7954,3398,2908,7010,3109,7066,6151,6472,6487,7933,6819,8746,6468,8383,3008,3596,4643,7482,4227,4350,6588,2963,6360]),(135040,[2693,3153,8374,4938,1902,8089,4165,7813,5710,3003,2803,7300,4239,4511,3681,7048,6731,6781,5356,3436,4377,5686,3331,8044,6027,5849]),(137489,[5910,8639,4909,5960,5485,7063,5326,5750,4360,6787,1486,5756,1639,5345,6250,3360,7865,1841,7181,6950,3208,3999,6774,4306,6038,5302]),(140445,[6132,6935,3624,5554,5668,8091,4569,6999,5293,9469,2652,6760,2770,5911,5221,3696,8134,3109,5661,7395,5692,2897,7050,4909,3482,2772])]
private def n5_7 : LNR := [(148379,[5747,6122,5164,5576,5900,5633,4784,7051,5182,5410,5577,4898,7232,4573,5817,5886,5326,5194,5385,7027,6199,4403,5848,5562,7131,5752]),(143066,[8068,4294,5495,3821,4977,5523,7483,3533,10042,4336,4914,5806,7250,3447,4810,4388,7108,6271,5502,3042,5707,3902,7086,5917,6534,3810]),(137051,[5509,7041,5126,6465,3162,2050,5313,6547,4277,5660,4042,3107,3011,6692,5487,4220,4701,8342,6516,4511,9161,6776,4752,4697,6812,3074]),(141259,[4905,8762,6617,6721,5848,5714,4249,3805,8193,3401,6754,5333,4591,7184,3059,4884,2302,7511,5562,7420,3134,3786,6795,3161,3821,7747]),(137209,[6570,5105,5058,6306,5742,2236,6504,4797,2216,6344,2276,6598,6507,5103,6785,3154,6091,7314,8126,5436,1992,3535,4707,6537,4663,7507]),(139617,[2320,2322,7875,6068,3103,7955,5847,8841,6222,2974,2955,5577,3698,5758,4447,7330,6164,6994,4749,5200,4065,5204,4106,8154,6604,5085]),(147804,[8424,4899,4175,8241,4401,5460,7362,6411,5981,5995,8514,4042,2804,3345,5162,4920,6174,4606,2675,6988,4733,8196,3900,7223,4992,8181])]
private def n5_8 : LNR := [(149648,[6363,6295,5899,5381,4848,5440,5091,7085,4714,5072,6315,5912,7117,5097,4932,5716,5243,5315,6426,6614,6212,4493,5445,5795,6818,6010]),(113489,[4412,4145,2972,3142,4682,4362,5295,4915,3536,4670,7086,3358,6031,4710,5616,6334,2639,2868,3234,5789,3618,3700,4186,5247,4443,2499]),(158144,[5104,5060,6957,3982,5870,7415,4125,3594,5327,8111,8459,5791,3357,4192,8979,7189,5487,7723,7059,7429,5935,6618,6072,8640,5617,4052]),(149498,[3230,8000,7105,7218,2929,2527,5926,4564,6171,6903,5432,6556,8309,7218,7118,7332,5202,2831,4033,4404,5592,7650,7952,5531,4007,5758]),(138381,[9245,3215,7210,4176,4606,4969,7396,2994,8973,5009,4181,5623,6191,2097,3977,6418,5743,4920,6359,3663,4866,4648,7008,4711,6385,3798]),(150239,[5936,6580,4837,7324,9734,7532,5621,5845,4050,4394,5716,5290,7306,5297,5659,7877,7075,6033,5913,3043,3669,8235,3740,3482,6454,3597])]
private def n5_9 : LNR := [(147559,[7047,6309,6262,4820,5026,5586,5195,6313,5122,4639,5362,5606,6785,5077,4616,6593,5639,5094,5922,7082,6521,5014,4606,5397,5742,6184]),(157700,[5401,6128,6707,1748,7576,7541,5047,3073,4405,6826,6984,5507,3473,4878,8694,7740,4559,7150,6056,6536,6367,6530,7596,9048,6841,5289]),(142173,[4822,6490,6518,8011,6195,6440,5375,2776,8177,5103,7340,4479,3595,8386,2608,6013,2260,7118,6022,6589,4550,3301,4609,4758,3439,7199]),(153026,[3652,6297,6850,6359,4658,3326,7041,4118,6628,5798,4533,8827,7531,8716,6633,7312,7191,3511,2938,5104,7018,6681,7218,5678,4136,5272]),(145002,[7151,5045,5148,6942,5534,6145,6537,5980,4502,6201,7642,5711,3915,3285,3490,3600,6236,5275,539,5475,5789,8489,5907,6908,5610,7946])]
private def n5_10 : LNR := [(147220,[7238,5595,6727,5724,5462,5601,5371,7109,5325,4361,5762,6378,5629,5218,6354,4121,4913,5070,6138,5340,6620,4597,5673,5750,5741,5403]),(141720,[6313,5685,3731,5410,3915,2533,5630,5076,4274,5688,4827,3812,3177,9052,4643,5594,5791,8427,6203,5569,9341,6527,4771,4654,7779,3298]),(137898,[3134,3322,3718,3903,8223,3846,3438,6810,6628,4440,4839,3070,6008,4406,5080,4715,5282,2807,8281,5063,7373,8225,6778,5433,4089,8987]),(136229,[2636,2474,5358,6867,1843,8882,3541,5742,5281,4625,3059,7419,4437,5774,5930,6002,4888,6079,5342,4144,5146,5779,4761,5019,8180,7021])]
private def n5_11 : LNR := [(146150,[6338,4600,6988,6223,5132,5593,5251,6634,5619,6091,5769,5655,6419,4701,6125,4986,4702,5035,5779,6594,6863,4901,4566,4217,5829,5540]),(111992,[4668,4813,3760,2778,5073,4509,4448,5112,3927,3455,7495,4608,5959,4897,5250,4131,3367,3121,3229,5467,4251,2641,3266,6703,3779,1285]),(150245,[2297,7313,7431,7517,3889,3658,6797,3463,5584,5362,5818,5467,8564,6361,6988,7129,7237,2743,4058,5553,6830,6100,7987,6382,4338,5379])]
private def n5_12 : LNR := [(148038,[6676,5868,6133,4829,4762,6694,5300,5361,5217,5562,5832,6096,6429,6279,4702,5519,4913,4769,6322,6813,6404,5978,3765,5517,5965,6333]),(138326,[4468,7314,6454,8556,6574,5055,3858,3073,7563,5126,6806,5672,3775,6774,2646,4951,1815,7668,5718,6162,4340,2976,6202,4107,4057,6616])]
private def n5_13 : LNR := [(146903,[7401,5323,7437,5342,4981,5253,4408,6437,4635,4818,5936,5973,6408,5746,5290,5410,5670,5118,6017,6569,5994,5037,5382,4692,5906,5720])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 4096 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 16777216 5488 783071744 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 16777216 5488 783071744 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 16777216 5488 783071744 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,3,4,5,6,7,8,9,10,12,13,15,16,20]
private def cSh6 : LNN := [[11,1,0,2,3,4,5,6,7,9,10,7,11,2],[1,11,0,4,5,6,2,3,9,11,7,10,9,5],[0,0,11,3,4,5,6,2,8,10,11,11,10,6],[2,4,3,11,0,1,1,0,2,4,5,7,8,7],[3,5,4,0,11,0,1,1,6,3,4,11,7,8],[4,6,5,1,0,11,0,1,5,2,3,10,11,9],[5,2,6,1,1,0,11,0,4,6,2,9,10,10],[6,3,2,0,1,1,0,11,3,5,6,8,9,11],[7,9,8,2,6,5,4,3,11,1,1,2,3,7],[9,11,10,4,3,2,6,5,1,11,0,5,6,10],[10,7,11,5,4,3,2,6,1,0,11,4,5,9],[7,10,11,7,11,10,9,8,2,5,4,11,0,2],[11,9,10,8,7,11,10,9,3,6,5,0,11,6],[2,5,6,7,8,9,10,11,7,10,9,2,6,11]]
private def cU6 : LU1 := [[(1,8,10,20000),(1,8,9,20000),(1,8,10,20000),(1,8,9,20000),(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000),(1,8,10,20000),(1,8,10,20000),(4,8,12,20000),(1,10,11,20000),(4,11,12,20000),(4,11,12,20000),(1,10,11,20000),(4,8,12,20000),(1,8,9,20000),(1,8,9,20000),(5,10,11,20000),(1,10,11,20000),(1,10,11,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(7,8,12,20000),(7,8,12,20000),(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(8,10,13,20000),(8,10,13,20000),(3,10,11,20000),(7,8,12,20000),(8,10,13,20000),(8,10,13,20000),(7,8,12,20000)],[(3,7,8,20000),(7,8,11,20000),(7,11,13,20000),(7,11,13,20000),(7,8,11,20000),(3,7,8,20000),(3,7,8,20000),(3,8,12,20000),(3,8,12,20000),(3,7,8,20000),(4,6,8,20000),(4,10,11,20000),(4,10,11,20000),(4,6,8,20000),(4,6,8,20000),(4,8,13,20000),(4,8,13,20000),(4,6,8,20000),(7,8,11,20000),(3,8,12,20000),(4,8,13,20000),(7,8,11,20000),(4,8,13,20000),(3,8,12,20000),(7,11,13,20000),(4,10,11,20000),(7,11,13,20000),(4,10,11,20000)],[(4,11,12,20000),(7,11,12,20000),(4,11,12,20000),(7,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,12,13,20000),(4,12,13,20000),(7,11,12,20000),(7,11,12,20000),(4,12,13,20000),(4,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(68392,[3119,2198,1952,3187,2051,3341,2688,2554,2567,2858,2487,2719,2606,2510,2298,2539,2404,2754,2965,2729,2662,2888,2893,3033,2761,1629]),(63721,[2564,1782,801,2574,3679,845,1036,3606,2464,1822,3085,3452,2826,3870,2741,2478,2738,2550,3137,2498,1553,2114,1353,3145,2841,2167]),(68095,[1950,2765,2465,2689,2023,2173,2898,788,2922,997,4447,2029,2921,2517,2766,4023,3744,3145,1961,1069,2900,3112,3066,2954,3436,2335]),(69680,[1714,4554,2851,2106,1751,3845,1011,1773,3097,2905,2712,2551,2250,3395,2852,2517,3039,3330,3113,4155,3494,2376,1361,2781,1396,2751]),(65619,[3043,2659,3716,2563,2546,2814,3112,3514,2081,2583,2962,3566,732,1568,1890,2134,2974,2800,1860,2512,3477,2610,547,1109,4182,2065]),(72275,[3064,2985,2554,3279,4396,1984,3832,2296,2111,2884,2254,982,1573,3827,4083,2267,2007,3168,2657,3246,3201,1858,3422,2689,3194,2462]),(67108,[1766,1090,2823,2922,2672,3898,3888,3326,3224,658,2569,2790,2675,2951,2847,2360,2545,1292,1600,3797,2360,2708,2700,2588,1628,3431]),(66261,[2738,2751,4181,2690,1095,1632,2248,3088,2132,1859,2907,1185,4260,2579,1758,1737,2193,2888,4378,2976,2461,2266,3203,1613,2642,2801]),(68149,[3719,2537,3348,999,2615,1796,2573,2861,3168,2523,1349,2870,3527,1455,4231,1710,2359,4135,1351,2422,2122,3772,2999,3678,1799,2231]),(68763,[1167,3108,3192,3999,3373,2654,1387,3438,3427,3212,1964,3029,1704,2308,1614,3121,2671,3337,1999,2382,1042,2962,4243,2032,2495,2903]),(58428,[1888,2828,1672,1622,1873,1737,1985,1242,2301,3092,1738,3473,2456,2483,2637,2038,1618,760,2066,2523,3462,2833,3780,931,3018,2372]),(68011,[3269,3127,3135,923,2635,2004,2987,3112,2871,2905,2677,3152,3823,1330,3738,1388,2016,3910,604,2429,2133,3015,2964,3853,2155,1856]),(67446,[3302,2477,2323,2005,3802,3749,2580,2521,2543,3783,3788,2861,2810,1153,3493,3240,2532,1763,3802,1665,1525,1025,2603,1634,1592,2875]),(72491,[1917,4470,3014,2311,2114,4209,1458,2018,2025,2725,2869,3097,2442,4147,3059,2004,2854,3304,3104,3231,3607,2620,1840,3211,1503,3338])]
private def n6_1 : LNR := [(67558,[3655,2632,2193,2975,2206,2882,2316,2340,2254,2615,2512,2502,2703,2397,2056,3086,2169,2404,2434,3383,2339,3008,2776,2718,2775,2228]),(64402,[1887,3046,2899,2865,2101,2511,2819,807,2536,1068,3541,2045,2767,2875,2899,4318,3287,2842,1843,837,2342,2771,2311,2666,2956,1563]),(72343,[3288,3658,2002,3010,4303,1922,4387,2515,2472,2541,2490,712,1759,3310,3528,1713,2543,3161,3386,3057,3271,2555,3624,2454,2708,1974]),(67932,[1609,661,2974,2811,3293,4045,3038,3049,3598,919,2603,2543,2673,2856,2992,2245,1976,1452,2039,3767,3111,2949,3041,2703,2049,2936]),(61711,[2401,2268,3920,3092,1130,1642,1930,3231,1980,2482,2303,556,3839,2160,2057,1610,2830,1861,3333,2299,2180,1274,2804,2591,2881,3057]),(68482,[2135,4921,2005,2796,1868,4171,1166,2234,2648,2535,2820,2555,2235,3276,3264,1598,2862,2620,2770,2813,3408,2585,1649,3039,1263,3246]),(68085,[3171,2449,3515,2417,2366,3057,2872,4739,2065,2799,3369,2670,749,1640,2509,2231,2631,2621,2038,1575,3590,3654,1365,1779,4111,2103]),(71500,[1371,3344,2913,4117,3899,3002,1400,3052,3493,3043,1720,3600,2319,2328,1314,2556,2889,3669,2320,2128,1687,3036,4702,1286,3179,3133]),(70590,[3745,2226,2727,1247,3493,3484,2627,2146,3456,3782,3953,2612,2690,1421,3616,3182,2368,2005,3756,1961,1396,1947,2731,2111,2188,3720]),(69033,[2838,3036,3117,1316,2566,2422,2836,3261,2866,2891,1392,3261,4335,1390,4109,2150,2322,4211,990,2567,2435,2901,2885,3528,1901,1507]),(57092,[1968,2123,1239,1063,1862,1794,2368,1270,1642,2742,1619,3355,2076,2663,2446,1827,2334,1286,2370,2006,4062,2757,3936,1534,2239,2511]),(69650,[1219,3082,3212,3206,3316,2132,1687,3456,2367,2562,2047,3277,1321,1644,1474,3501,2728,3599,2658,2369,1647,3412,4369,2913,2454,3998]),(65674,[1186,1198,3116,3146,2779,3312,4068,2828,3028,454,2533,3064,2453,2325,2980,2190,2054,1337,2885,4084,2112,3419,2231,2719,1532,2641])]
private def n6_2 : LNR := [(67061,[3566,2483,2416,2919,2139,2836,2408,2097,2477,2671,2913,2608,2304,2580,2045,2664,2091,2812,2573,3371,2067,3068,2846,2408,2534,2165]),(67577,[2938,2355,3436,2727,2531,2804,2773,4414,2180,2831,2650,2506,1086,1232,2501,2670,2986,2736,2259,2272,3950,3718,844,1105,3844,2229]),(69511,[3029,3694,1870,3755,4019,1936,4143,2235,2343,2786,1631,603,1526,2822,4137,1969,2422,2864,2970,3176,2964,2044,2719,2699,2895,2260]),(65983,[1667,1641,2637,2852,2819,3915,4087,3449,3305,605,2516,2478,2924,3068,2672,2079,2275,1126,1685,3422,1970,3301,2364,2734,1402,2990]),(63497,[2539,2521,4022,3057,985,1679,2626,2951,1966,1929,2374,1866,3915,2460,1735,943,2903,2806,4131,2192,2138,1415,2712,1993,2821,2818]),(71394,[2234,4322,3410,2603,1972,3896,717,2353,2571,2655,2827,3226,1843,3871,3370,2392,2399,2698,2477,3460,3860,1670,1885,3478,1791,3414]),(72785,[3102,1818,3056,4329,2572,1175,3551,2127,3077,4774,2622,3559,3329,3332,1569,3375,2751,1661,2166,2159,3875,2651,1727,3349,1337,3742]),(57747,[1646,2522,878,1256,1279,2022,2619,1939,1784,3119,1195,2957,2129,2492,3121,2565,1376,1689,2421,2336,3486,2653,3502,1236,2645,2880]),(71042,[3255,2286,2772,1761,3822,4158,3067,2511,1933,3506,3422,3444,3102,1950,3490,3836,2757,2247,4020,2064,1606,1050,2459,1270,2263,2991]),(71703,[3202,2300,3479,1005,3414,3423,2665,2536,2069,3804,3238,2550,2589,1723,3991,3580,4031,1422,4467,2461,1316,2863,2962,1958,1765,2890]),(60891,[719,2184,1261,1096,1191,2438,2726,1915,2514,3993,1946,2712,2344,2896,3220,2740,1093,1701,2298,2888,3130,2444,3542,1881,3623,2396]),(61875,[2110,1501,4015,2776,735,2107,1962,2791,2649,2803,2251,636,3919,2325,1991,1129,2863,2773,3454,2580,1938,1442,2333,2421,3414,2957])]
private def n6_3 : LNR := [(69108,[3462,2387,2350,2998,2491,2795,2470,2083,2626,2341,2512,3200,2351,2114,2140,2586,2573,2542,2820,3225,2699,2472,2785,3357,3243,2486]),(69193,[2786,3042,2920,2460,1358,2175,3273,2160,3272,776,2561,2516,2516,3435,3301,5170,3388,2851,2203,498,2387,2335,2768,3125,3305,2612]),(65714,[2785,1464,596,2465,3519,1313,862,3517,2882,2255,3362,3002,3172,4110,2651,1860,3579,2557,3038,2523,2147,3154,1776,2217,2866,2042]),(65198,[2235,1240,1510,2686,3868,982,917,3281,2955,1929,3027,3298,3030,3870,3027,2243,2153,2987,3769,2281,2113,3179,1354,2859,2619,1786]),(65356,[2295,3223,2918,2760,1835,1632,3042,537,3556,1216,3353,2255,2589,2986,3014,3650,3691,2639,1487,1107,2059,2878,2058,2608,3401,2567]),(74276,[1292,4396,3193,2197,1598,3946,1233,2492,3428,3601,3401,2470,2321,3665,3680,2780,1998,2585,3008,3647,3621,2371,2169,3852,2611,2721]),(67884,[2715,3426,2608,2488,4692,1834,3971,2290,1900,2767,1918,768,1521,3540,2953,2192,2396,2783,2901,3307,3052,1491,2714,2762,3122,1773]),(66806,[1833,1266,2894,2257,3257,3981,3669,3410,3096,600,2705,2534,2804,3273,2133,2429,2658,932,1584,3572,3228,2477,2920,2640,1587,3067]),(70339,[2562,2711,2774,1906,2959,2890,2983,2970,2832,2979,612,3609,4501,1649,3842,1844,2976,4550,1030,2280,2388,2948,2670,3056,2702,2116]),(72082,[3074,2155,2987,4012,2444,1302,3706,2342,2966,4923,2641,2964,3502,3199,1548,3580,1949,2530,2153,2438,3450,2826,1466,2928,1278,3719]),(64445,[2881,2277,3391,933,3211,2280,2344,2699,2330,2592,2060,2924,3766,1150,3210,1943,2224,4293,683,2226,2836,2409,2661,3762,1628,1732])]
private def n6_4 : LNR := [(68757,[3142,2911,2309,2485,2653,2652,2674,2520,2686,2425,2538,2731,3103,2439,2010,3220,1905,2641,3209,3236,2374,3193,2671,2300,2791,1939]),(68540,[2125,2498,3122,3566,2079,2439,2023,614,3016,1196,3115,2437,2978,2718,3540,4614,3647,2542,1826,1252,3239,2760,2932,2588,3853,1821]),(62314,[2717,1061,1023,2843,3760,1251,824,2899,2947,2310,2659,2895,2887,3868,2620,1954,3565,2622,2703,2727,1462,2456,944,2303,2779,2235]),(65639,[3145,1407,180,2966,3095,1705,1277,3065,2729,1924,2353,3272,2761,3576,3603,1606,2408,3318,3634,1713,1756,3206,1423,3053,2877,3587]),(61327,[1949,1880,4345,3376,661,2533,2772,2604,1855,2468,1924,1543,3796,2586,1991,926,2224,3028,4637,1751,1469,1316,2561,2286,2699,2147]),(67029,[2881,3176,2993,2232,2973,2683,2702,4005,2464,2627,3003,2934,1891,943,1707,1797,3403,1719,2148,1508,4056,3397,1180,1937,4347,2323]),(72546,[3066,3426,2995,1717,4215,1951,3786,2398,2131,3622,1785,402,1517,4228,3764,2349,3309,2213,3013,3445,2345,2996,2904,3380,3286,2303]),(69256,[2936,1972,2342,1576,3446,3807,3355,2501,2340,3816,4438,3067,2773,1904,3255,3312,3249,2326,3724,2053,1273,889,2844,1521,1461,3076]),(66692,[2949,2595,3116,850,2772,1780,2424,2965,2609,2755,2159,3161,4131,1078,3633,1741,2420,4474,741,2719,3011,2582,2991,3820,1656,1560]),(72849,[3226,2057,2951,4099,2406,1235,3813,2634,3035,4706,3043,2811,3122,2805,1616,3684,2269,2707,1962,2471,3869,2743,1617,3239,913,3816])]
private def n6_5 : LNR := [(67343,[3204,2287,2074,2596,2053,3080,2594,2352,2367,3091,2548,2318,2372,2481,2061,2920,2442,2538,2673,3044,2243,2937,2807,3441,2845,1975]),(67417,[2317,3024,2880,3237,2003,2534,2684,915,2836,1434,3794,2091,3007,3247,3147,3884,3448,2616,1252,967,2196,3100,2777,2389,3429,2209]),(63948,[2725,1207,1174,2312,3485,1453,783,3834,2637,2018,2822,3031,2781,4435,2860,2866,2443,2920,3171,2301,1729,2515,1280,2432,2710,2024]),(65447,[2141,1585,3553,2255,3727,3642,3541,2672,3578,638,1936,2615,2927,2713,1571,2316,2207,548,1676,3750,2178,2614,2002,3171,2631,3260]),(68903,[2531,4352,3217,2557,2099,4258,753,1734,2918,2796,2278,2631,1863,3749,3073,1849,2477,2897,2913,2735,3283,2682,1213,3035,1783,3227]),(68277,[3014,3266,3252,2345,2651,2731,2983,4541,1882,2733,3805,2582,1597,1625,2318,2188,1734,2530,2148,1844,3405,4043,1278,1701,3890,2191]),(58715,[1325,3158,1592,1257,1749,1362,2970,1191,2455,3322,1618,3902,2517,2592,2323,2074,1416,966,2637,2789,2874,2508,3023,1296,3398,2401]),(67312,[4010,2244,3121,1421,3606,3438,2449,2178,2937,3223,3258,3095,2128,1293,3523,3143,2590,1787,4045,1484,1640,1424,2722,1850,1868,2835]),(71443,[1447,3622,2396,3119,3320,2203,2006,3512,3088,2555,2127,3160,1799,1860,1345,3292,2893,3619,2743,2862,1345,2758,4431,2682,3064,4195])]
private def n6_6 : LNR := [(67853,[3485,2292,2244,2525,2114,3121,2676,2225,2458,2676,2527,2577,2486,2699,1772,2691,2524,2853,2862,2993,2310,3193,2902,3100,2513,2035]),(64440,[2294,3319,2796,3526,1930,2447,2936,1019,2572,1077,3453,2436,3026,2883,3013,4146,2484,2918,1572,561,2118,2582,2249,2358,3269,1456]),(71004,[3636,3898,2413,2883,4292,1580,4206,2779,2461,2379,1861,1071,1089,3859,3472,2250,2136,2696,3074,2722,3391,1689,3397,2890,2905,1975]),(61609,[2708,2192,4071,2767,1188,1577,1984,3070,1684,1839,2584,903,3644,2266,1816,1267,2874,2668,3697,2560,2304,1622,2877,1957,2426,3064]),(69274,[2087,4182,2963,2936,1950,4254,961,1900,3292,2626,2282,2682,1829,3099,3295,1858,2670,2819,3154,2752,3844,2425,1431,3130,1782,3071]),(69069,[722,2906,3011,3576,3491,2818,1833,3372,3484,3709,1949,2988,1171,2374,1263,2833,2983,3505,2364,1792,1259,2723,4487,2684,2785,2987]),(56601,[1266,1848,1075,1561,1504,2083,2703,1251,1883,3254,1610,2544,2136,2617,2685,2329,1302,1902,2262,2768,3508,2564,3309,893,2937,2807]),(56317,[1704,2240,1737,843,1206,1485,2318,1801,2064,3355,1606,3264,1882,3073,2437,2636,1412,1248,1930,2303,3436,2382,3572,1397,2569,2417])]
private def n6_7 : LNR := [(67104,[3070,2062,2626,2834,2256,2598,2677,1937,2630,2646,2578,3208,1969,2387,2154,2501,2659,2622,3152,3122,2522,2597,2833,3125,2622,1717]),(71192,[2189,2143,3825,2177,2657,2493,3023,4272,931,2795,2716,2557,1127,1409,3079,3525,3813,2336,2900,2336,3683,4561,1743,2324,3838,2740]),(65114,[1603,1495,2969,2412,3381,4298,4080,2776,2778,493,1938,2892,2996,2782,1975,2245,1882,1641,2470,3002,2441,2951,1861,2744,1771,3238]),(64205,[3030,2338,4144,2440,1486,1802,2035,3155,2672,1846,2182,1432,3887,2510,1461,1493,2504,2454,3822,2303,2448,982,2865,2226,3567,3121]),(69826,[2840,1717,2717,4200,2348,1459,3760,2141,3157,4950,2330,2271,3481,2599,1700,3513,2368,2660,1938,2663,3586,2823,1173,2616,1013,3803]),(72379,[677,3707,2516,3440,3481,3063,2456,3371,3646,3323,1891,3419,2225,2340,1284,2481,3518,3772,3078,1762,1709,3159,4455,2210,2461,2935]),(69098,[3417,2351,2552,1281,3438,3573,2560,2006,2372,3702,3914,2856,3080,1461,3469,3559,3529,1807,3527,2527,1242,1415,2782,1499,1777,3402])]
private def n6_8 : LNR := [(67756,[2809,2336,1684,2319,2646,3146,2647,2271,2480,2741,2484,2357,2764,2215,1982,2502,3224,3151,2670,2570,2892,2188,2501,3246,3147,2784]),(64983,[2608,2330,479,2395,3118,1020,1667,4235,2480,1957,3206,3295,2956,4005,2841,2525,2367,2839,3055,2647,855,3118,916,2814,2677,2578]),(61074,[1659,1401,1203,2356,3655,699,766,3474,3198,1698,3629,2739,2672,2760,2574,2505,2336,2643,3450,2900,1964,2612,1612,3250,2029,1290]),(69697,[2446,3720,3869,1912,2198,3538,710,1906,2012,2471,3496,3372,1585,3828,3056,2479,2028,3379,2141,3760,3442,1463,1665,3060,2066,4095]),(67552,[2832,2236,3018,2959,1992,3123,2890,4710,2576,2721,3417,2057,1230,1332,2460,2532,2806,2950,1920,2534,4068,3780,923,868,3493,2125]),(67237,[3321,3539,2856,2501,2996,2117,2339,2752,2106,2341,996,3278,4581,971,4133,2286,2701,3663,1012,3016,2603,2497,2908,2642,1706,1376])]
private def n6_9 : LNR := [(68032,[3342,2721,2143,2736,2066,2832,2755,2306,2483,2440,2873,2920,2194,2359,1768,2694,2662,2537,2990,3310,2462,2766,3036,3054,2561,2022]),(66739,[2126,3277,2562,2454,2017,2045,3232,894,3261,1166,3726,1944,3006,2908,2646,4342,3355,3158,2192,763,2748,3061,2577,2326,2714,2239]),(66226,[1386,1427,2955,2718,3927,4177,3628,2587,2243,936,2358,2276,3561,2979,1771,2427,1198,1167,2063,3230,2481,3361,2525,3316,2368,3161]),(65469,[2717,2765,4086,3318,749,1600,2555,3222,1664,2079,2615,1845,3939,2687,2312,1028,2766,2144,3500,2596,1862,1236,3143,2202,3317,3522]),(55589,[1315,2043,936,1504,1341,2013,2603,1680,1150,3338,1677,2971,1887,2535,2903,2532,1397,1850,1795,2637,2985,2223,3176,1336,2976,2786])]
private def n6_10 : LNR := [(67310,[3410,2296,2295,2658,2275,2927,2873,2232,2354,2683,2686,3065,2162,2600,1791,2255,2740,2713,2875,2482,2588,2665,2997,3312,2469,1907]),(72417,[2823,3352,2249,3717,4540,1592,3980,2022,1814,2442,2874,912,1588,3375,3931,1765,2654,3198,2939,4003,3080,1778,3455,2616,3443,2275]),(68713,[1729,1919,2317,2407,2671,3585,4526,3022,3683,608,2583,3279,2869,2730,2482,2052,3012,1363,2282,4036,2257,2948,2317,2608,1843,3585]),(67749,[1336,2905,2661,3604,3130,2954,1965,3431,3263,3092,1881,2561,1493,2224,1405,3105,2529,3966,2267,2278,888,2973,4246,1784,2507,3301])]
private def n6_11 : LNR := [(69267,[3138,2949,2013,2784,1988,2965,2463,3296,2447,2611,2462,2505,2779,2368,2349,3354,2706,2189,2364,3236,2779,2264,3069,2892,2896,2401]),(63428,[2218,3329,2842,2901,1857,2117,2996,843,3628,851,3221,2049,2633,2816,2600,4510,3649,2709,1477,1010,2167,2525,1954,2159,2996,1371]),(69089,[2851,4104,2488,2938,2088,4147,535,1996,3028,2304,2336,2688,2003,2999,3857,1670,2103,2905,3185,2303,3638,2278,1676,3361,1580,4028])]
private def n6_12 : LNR := [(66034,[3273,2437,2210,2720,2252,3217,2559,2458,1836,2882,2499,2629,2431,2759,2066,2383,2894,2192,2172,2534,1964,3107,2798,3087,2603,2072]),(64386,[2391,1871,3935,2833,847,2181,2526,3685,1975,2038,1710,1092,3509,2774,2457,2135,3093,2368,3793,1750,2467,933,3003,3207,3015,2798])]
private def n6_13 : LNR := [(68146,[3110,2571,2044,3007,2289,3106,2534,2525,2533,2887,3110,2672,2528,2417,2135,2113,2687,2127,2471,2745,2557,2727,3268,3341,2791,1851])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2585 173737850 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2585 173737850 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2585 173737850 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,2,3,4,5,7,8,9,10,12,13,15,16,20]
private def cSh7 : LNN := [[11,1,1,0,2,4,5,6,7,9,10,7,11,2],[1,11,0,1,5,2,3,4,10,7,8,9,8,4],[1,0,11,0,4,6,2,3,9,11,7,10,9,5],[0,1,0,11,3,5,6,2,8,10,11,11,10,6],[2,5,4,3,11,1,1,0,2,4,5,7,8,7],[4,2,6,5,1,11,0,1,5,2,3,10,11,9],[5,3,2,6,1,0,11,0,4,6,2,9,10,10],[6,4,3,2,0,1,0,11,3,5,6,8,9,11],[7,10,9,8,2,5,4,3,11,1,1,2,3,7],[9,7,11,10,4,2,6,5,1,11,0,5,6,10],[10,8,7,11,5,3,2,6,1,0,11,4,5,9],[7,9,10,11,7,10,9,8,2,5,4,11,0,2],[11,8,9,10,8,11,10,9,3,6,5,0,11,6],[2,4,5,6,7,9,10,11,7,10,9,2,6,11]]
private def cU7 : LU1 := [[(2,5,7,20000),(2,8,9,20000),(2,8,9,20000),(2,5,7,20000),(2,5,7,20000),(2,5,7,20000),(2,8,9,20000),(2,8,9,20000)],[(2,4,7,20000),(2,9,10,20000),(2,9,10,20000),(2,4,7,20000),(3,8,10,20000),(3,8,10,20000),(6,7,8,20000),(6,8,12,20000),(6,8,12,20000),(6,7,8,20000),(2,4,7,20000),(2,4,7,20000),(6,7,8,20000),(7,10,11,20000),(10,11,13,20000),(10,11,13,20000),(7,10,11,20000),(6,7,8,20000),(4,10,12,20000),(4,10,12,20000),(2,9,10,20000),(2,9,10,20000),(3,8,10,20000),(3,8,10,20000),(7,10,11,20000),(4,10,12,20000),(7,11,12,20000),(3,8,12,20000),(3,8,12,20000),(7,11,12,20000),(4,10,12,20000),(7,10,11,20000),(10,11,13,20000),(7,11,12,20000),(7,11,12,20000),(10,11,13,20000),(6,8,12,20000),(3,8,12,20000),(3,8,12,20000),(6,8,12,20000)],[(5,7,10,20000),(7,8,12,20000),(7,8,12,20000),(5,7,10,20000),(5,7,10,20000),(5,7,10,20000),(7,8,12,20000),(7,8,12,20000)],[(7,8,11,20000),(7,11,13,20000),(7,11,13,20000),(7,8,11,20000),(4,8,12,20000),(4,8,12,20000),(7,8,11,20000),(4,8,12,20000),(7,8,11,20000),(4,8,12,20000),(7,11,13,20000),(7,11,13,20000)],[(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(61716,[1714,3120,2220,2259,3264,2129,2621,2286,2614,2941,2187,2830,2597,1826,1847,2310,2499,2505,1927,2227,2726,2044,2108,2518,2189,2208]),(59385,[2425,2510,1670,2939,3044,2066,1583,3757,991,1951,3222,2687,559,3025,2163,1381,3297,656,2964,2607,2354,2558,2848,3754,784,1590]),(61663,[2830,1609,2287,3064,2911,2866,1514,3841,1836,2526,3512,2818,1237,2758,1739,1742,3925,123,2214,2617,2422,1277,2984,3072,1913,2026]),(64167,[1658,1909,2722,3345,1136,3762,2397,1711,2970,2778,2219,3324,3166,2104,3547,2342,1465,1872,3748,2367,3453,2044,2471,3335,1561,761]),(57322,[1675,2065,913,2636,1780,2193,3057,3583,2733,1455,1861,1282,3030,3007,2812,2191,1777,1305,701,1397,2957,2866,1848,2047,3895,2256]),(65677,[3099,2891,1788,3230,1341,1763,3096,3335,2702,2296,3975,2110,3646,824,1975,2695,2303,2491,3414,1950,1515,2623,2045,2776,1834,3960]),(67841,[3446,2207,2033,2787,3518,3859,2588,2012,1526,2193,2474,1415,3594,2755,2531,2471,2859,3762,1570,3736,1463,2487,2200,3623,3297,1435]),(69108,[2769,3074,1418,471,1606,3613,2386,2339,2890,2068,2873,4305,1745,3538,2911,2696,3663,3714,2111,1955,2894,3283,2480,2117,2629,3560]),(62986,[1879,2562,2223,1675,3190,2137,2540,1994,4169,1630,3190,1057,3089,3731,1777,1918,2291,2746,3465,2536,2220,2710,4297,777,1621,1562]),(63855,[2129,3351,3509,2422,1390,1209,2571,1695,1446,3392,3071,1374,1152,2495,2536,4107,2723,2198,2443,2256,2767,2322,3168,2763,3754,1612]),(61871,[3255,1363,1537,2821,2822,735,1642,2511,2126,3550,1632,3019,2406,2713,3919,2972,2487,2894,2562,3619,2758,2496,1628,437,1688,2279]),(57617,[2492,2982,2676,1619,2016,2217,2307,2307,4047,2232,3274,1215,2286,3831,1717,1340,1425,3077,2370,2337,1605,1010,3606,814,1070,1745]),(54450,[2079,2662,2093,1769,1780,2516,1448,1217,3081,1616,1496,2031,1389,1748,1634,1581,1911,1408,3778,3830,1922,1972,487,2414,3518,3070]),(54918,[1408,1983,1536,2607,2213,2278,1707,3441,2618,1291,1828,1239,2972,2615,3180,2540,1918,1427,630,595,2381,3170,1623,2155,3711,1852])]
private def n7_1 : LNR := [(63817,[2195,2098,1925,2894,3259,2130,3065,2054,2566,2182,2222,2671,2677,2716,1760,1978,2362,2511,2967,2441,2746,2102,2681,2205,2803,2607]),(67589,[2429,2254,2132,2969,915,4016,2583,2197,3514,3763,1914,3996,3117,2033,3234,2640,1199,1347,3322,2608,3043,2813,3437,2819,2214,1081]),(58182,[2880,1414,2199,2537,2781,2261,1534,3230,892,1583,4405,2957,1156,2512,2057,1565,2559,306,2217,2987,2295,2007,2709,2994,2021,2124]),(63479,[3422,2146,2119,1733,2540,2875,2097,2744,2279,2221,1995,1883,3582,1926,1987,1716,3201,4526,1722,3463,1191,1507,2064,4464,3368,708]),(57093,[1345,2452,773,2640,2493,2148,1959,3216,2718,1319,2013,1655,3141,3427,3530,2794,1244,1660,558,429,1356,2885,2939,2478,3597,2324]),(51840,[1984,1496,3255,1730,1182,2530,2649,1097,968,2166,856,2348,3097,1312,910,1779,3356,1672,1176,2165,2294,2983,3655,1322,1674,2184]),(61167,[3714,2311,1444,2909,2546,1957,3304,2071,2927,2614,3411,1286,3609,816,2815,2829,2846,1826,2842,1328,1360,2330,1248,2651,695,3478]),(62397,[1910,459,2248,1270,3170,1688,1127,2694,1869,3037,1476,2580,2646,2110,4566,3638,2013,3188,2183,4129,3698,1282,2356,1413,2159,3488]),(58770,[2279,3072,3162,187,2364,1938,1965,2717,3123,2284,3006,880,2884,4308,2177,1345,1548,2619,3630,2043,1762,2304,2989,1155,1193,1836]),(65982,[3859,3019,4408,3345,2967,2348,3092,3580,3234,583,1625,2467,1133,1373,2020,3021,930,3130,1957,2694,2944,3694,2364,1814,2093,2288]),(65474,[1771,1605,3953,2691,1904,1031,2843,1213,2926,4271,3211,693,805,2946,2004,3495,3202,2868,2331,1539,3208,3128,2582,3451,3222,2581]),(67331,[3033,2730,4441,3413,2402,2941,2233,3783,2812,1854,1396,2830,2042,2171,1039,3273,963,3144,2280,2718,1990,2930,2536,2710,1839,3828]),(62038,[3424,3016,1196,2852,2094,2780,3094,2777,1783,2317,3418,916,3036,624,2220,3763,2613,2303,3483,1359,2269,1491,1908,2417,1376,3509])]
private def n7_2 : LNR := [(63270,[1961,2675,2683,2183,3590,2451,2645,2099,2252,2517,2490,3039,2756,2496,2199,2635,2032,2239,2492,1736,2527,1863,2097,2385,2782,2446]),(67846,[1690,2051,2449,3309,1075,3686,2276,2048,2883,2932,2697,3189,3231,2122,3263,1918,761,2032,3845,2679,3790,3064,3318,3317,2394,1827]),(63360,[3840,2106,1034,2640,2021,1888,3310,2413,2982,2408,3608,1610,3502,1033,1818,3711,2647,2147,3738,1371,1658,2508,1714,2685,1451,3517]),(66033,[1772,2359,2011,1768,1656,3538,1663,1590,2835,1687,3636,3570,1918,3492,2418,2403,3879,3563,1594,2201,2861,3290,1918,2231,2263,3917]),(54059,[1879,1907,1249,1971,1605,1989,2798,3349,2757,1588,1156,1476,2625,3240,3511,2652,1918,1301,775,961,2573,2647,1157,2513,2932,1530]),(49743,[2023,772,2899,1282,1149,1648,2487,1589,1203,2423,1724,3215,2824,770,381,1102,1854,2611,1210,2016,1332,2370,3490,2075,2615,2679]),(66323,[2518,2988,3340,2465,1600,258,2527,1461,2715,3670,2678,1607,1330,2933,2035,3958,3380,2845,2119,2337,3020,2572,2979,3522,3796,1670]),(56868,[2138,2713,1945,2177,2676,2583,1786,1165,3246,1079,1765,1913,609,1118,2953,1525,2086,1858,3813,3086,1253,2251,2125,2251,3791,2963]),(60976,[2166,3239,3317,973,2456,2223,2131,2822,3857,3009,2871,898,2743,3602,2325,1080,2241,2658,3056,1960,1881,1874,3329,1405,769,2091]),(61969,[2104,1024,1750,3135,2783,1397,1708,3102,1564,3600,1753,2520,2120,2564,3788,2604,2637,3424,3382,3032,2906,1798,2041,213,2267,2753]),(64265,[2185,3715,4035,2804,1300,789,2667,1268,1488,3014,2673,1122,1917,2783,2478,3861,3276,1811,2299,2477,3079,2608,2917,2758,3274,1667]),(67082,[3790,2383,1910,2486,3272,3582,2736,2009,1352,2749,2125,1519,3347,2837,2851,1658,2822,3904,1865,3338,1322,2625,2328,3497,3294,1481])]
private def n7_3 : LNR := [(62950,[2281,2700,2153,2308,3491,2212,2906,1996,2346,2636,2347,2817,2561,2328,1804,2077,2265,2406,2419,2131,3291,1864,2132,2410,2522,2547]),(50672,[1704,1188,2461,2016,1501,2482,2859,1449,683,2586,990,2813,2550,1213,716,2025,2483,2430,1821,1449,1296,2899,3627,1362,1848,2221]),(62879,[3257,2227,1811,2212,2750,3590,3096,1954,1081,2784,2837,1351,2712,2813,2641,1676,1994,3957,1780,3779,1202,2462,1255,3467,2932,1259]),(67223,[2388,3291,2098,1647,1253,3053,1977,1968,2558,1702,3385,4633,2270,3489,2817,2420,3561,3454,1880,1745,2448,3251,2005,1949,2517,3464]),(55847,[838,2665,1372,3051,2014,2696,2303,4002,2546,1754,1342,991,2742,2834,2915,2029,2062,1588,373,957,2756,2351,1745,2366,3112,2443]),(67271,[3958,2405,4640,3171,3213,2897,2848,4080,2807,1164,1084,3013,1194,2028,1730,3403,1157,3272,2336,2008,2379,3193,2545,2127,2134,2485]),(59948,[2343,1194,2210,2966,2337,929,1455,2673,1698,3278,1951,2254,2159,2270,4217,2194,2064,3623,2317,3499,2929,1343,1959,1131,1699,3256]),(58067,[2198,3438,1589,966,2004,2775,1527,1790,2954,1343,659,2063,1265,1800,2380,2470,2644,1449,3977,3623,1836,1517,2426,2527,3577,3270]),(58185,[2256,3269,2277,2668,2485,2301,2166,801,3454,1202,703,2196,1055,1579,3136,1260,2962,1323,3303,3447,1148,2191,1914,2406,3380,3303]),(62014,[2448,790,1962,2456,2917,736,1206,2338,1751,2612,1646,2526,2881,3047,4231,2888,1970,3150,2403,3427,2925,2179,2543,1369,2030,3583]),(66664,[1980,2675,2260,1949,1231,3606,2409,2052,3003,1911,3250,4215,1710,3097,2727,2855,4207,3862,1439,1768,2673,2455,1948,2134,2026,3222])]
private def n7_4 : LNR := [(62381,[1951,3055,2489,2097,3398,2013,2340,1985,2580,2672,2408,2796,2962,2170,2045,2336,2467,2053,1938,2502,2691,2824,1880,2452,2049,2228]),(62001,[2831,1582,2263,2125,2964,2426,1769,3988,1158,2253,3732,3214,1266,2802,1892,1882,2967,242,2323,3066,2297,2138,3149,3275,2204,2193]),(60103,[3224,1752,2101,2722,2979,2613,1248,3138,1455,2346,3366,2844,1172,3305,2066,2138,2893,119,2206,2733,2222,1777,2855,3192,1540,2097]),(66977,[2151,1965,2483,3508,1271,3927,2722,1667,3367,3584,2590,3742,2905,1893,3962,2430,459,1709,2792,2896,2904,2687,3025,3055,1928,1355]),(54467,[837,1750,1157,3009,1824,1566,2122,3211,2603,858,1852,1460,2873,3291,3272,2293,1233,1939,823,1304,2114,3113,1907,2890,2827,2339]),(63120,[3408,2590,1474,2814,1810,2118,2777,2751,2271,2351,3559,1237,3511,805,1955,2904,2809,2294,3675,1277,2296,2657,1801,2708,1382,3886]),(67210,[3026,2518,2245,3144,2888,3554,2230,2766,1246,2950,1656,1373,3526,3078,1779,1952,2773,4173,2207,3833,1519,2286,2158,3850,2779,1701]),(62927,[1640,2801,2619,1080,2310,2317,3837,3108,4000,2360,3355,1486,2460,3792,1861,2170,1897,2637,2859,3313,1462,1628,3599,998,1443,1895]),(66258,[4002,2451,4502,3014,3383,2681,2771,3593,2978,806,1210,2626,1058,1832,2200,2958,1295,3242,2157,2048,2916,3495,2534,2276,1938,2292]),(59294,[2450,3277,2809,1160,2446,2642,1624,2483,3743,2550,3050,819,2753,3733,1990,1832,1707,2767,2741,2125,1667,1417,3742,757,1361,1649])]
private def n7_5 : LNR := [(61829,[1744,3058,2760,2012,3403,2065,2532,2236,2260,2587,2643,2976,2711,1993,2194,2332,2080,2374,2163,2107,2677,2115,1792,2405,2361,2249]),(68790,[1619,1858,2232,3177,2023,4094,2400,1998,3439,2987,2264,3176,3151,1574,3414,2511,1614,1704,3263,2752,3867,2984,3648,3195,2238,1608]),(63199,[3605,2047,2798,2211,3133,1990,1584,4076,1848,2978,2995,3139,1348,2847,2952,839,3860,308,2256,2002,2184,1761,3282,3584,1360,2212]),(66402,[3831,2800,2057,2594,2982,3483,2317,2245,922,2901,2495,1040,3258,2548,2566,898,2356,3932,2095,3294,2515,2802,1919,3676,3262,1614]),(53133,[1401,2158,1432,2391,1681,2349,1938,3611,2684,1414,1705,1058,2704,2446,2918,2537,1941,1418,314,1172,2459,2685,1560,2144,3118,1895]),(50274,[2687,980,2230,1549,1371,1969,3031,1194,1043,2583,1296,3010,2366,1107,942,1347,2131,2502,1691,1482,1987,2507,3410,1798,1919,2142]),(61937,[2249,683,1994,3308,2931,1028,1271,2853,1874,2909,2006,2822,2649,2353,3678,2965,2352,3602,2662,3470,2535,1597,2081,760,2432,2873]),(58814,[2674,2808,2234,1280,2551,2694,2054,1478,2871,1994,737,2272,1597,1959,2610,1932,2713,1228,4417,2677,1119,2289,1400,1917,4218,3091]),(66101,[1903,2884,3328,3130,1822,879,2862,1258,2336,3925,2682,1205,1365,3217,1996,3665,3042,2110,2165,2467,2944,3307,2962,3136,3214,2297])]
private def n7_6 : LNR := [(60798,[1997,2808,2481,2344,3427,2090,2287,1949,2251,2722,2224,2830,2649,2346,1800,2154,2015,2442,2318,2070,2924,2202,1579,2506,2107,2276]),(67034,[1345,1400,2425,2522,1735,4102,1808,1956,3037,2920,2551,2597,3230,1676,3412,2622,1110,2180,3647,2480,4100,2132,3579,3798,2472,2198]),(62540,[3360,1792,1861,2662,1538,2214,2866,2495,3192,2450,3614,1111,3544,1313,1211,3445,2482,2053,3191,2228,2037,2076,1041,2920,1383,4461]),(66071,[2406,2770,1803,1798,1699,3441,2543,1470,2572,1473,3508,4033,1517,3379,3104,2754,3852,3839,1901,1491,2887,2839,1985,2125,2005,2877]),(55224,[1137,1768,1222,2655,1725,1798,2261,4190,2719,1481,1749,1672,2938,2774,2833,2185,2220,1973,1381,415,2289,2660,1382,2460,3483,1854]),(64647,[2013,3453,2995,3523,1424,977,1867,1833,2571,3995,3106,1728,1249,2605,1617,3977,2991,2590,1951,2184,2350,2432,3009,2934,3740,1533]),(60938,[1938,1641,2298,2608,2594,877,1330,3285,1923,3243,1794,2677,2200,1378,4577,2879,2594,3486,2175,3742,2540,1504,2169,892,1659,2935]),(62430,[3034,1000,1981,2607,2510,1197,1509,2861,1544,3254,1888,2827,2818,2456,3670,2882,2375,3040,2936,3581,2997,1792,2033,105,2744,2789])]
private def n7_7 : LNR := [(61436,[2386,2435,1817,2718,2685,2037,2514,2109,2451,2684,1715,2661,2332,2800,1358,2359,2430,2234,2678,2617,3194,2548,1935,2516,1962,2261]),(56957,[2517,1803,3408,2627,742,2282,3793,1018,187,1720,1603,2930,3743,2090,1462,1939,3137,1275,1972,2057,2083,2336,3904,849,2711,2769]),(67653,[2967,2473,2729,2059,2570,3017,2874,3072,1881,2212,2121,1856,3771,1976,2468,1543,3764,4031,2175,4141,1769,2793,1415,4083,3147,746]),(64599,[2424,1428,2196,2181,2419,4042,1258,987,3006,1912,3703,3234,1340,3300,2138,2379,3737,3597,1850,1430,2513,3727,1590,1737,2932,3539]),(66996,[3857,2787,4764,3123,3302,3023,2694,3458,2322,459,1223,2688,1408,2368,2064,3995,1008,3450,2136,2077,2411,2970,2626,2612,1564,2607]),(65093,[1302,2125,3641,2608,1908,754,3465,1847,2610,3840,3392,1050,726,3114,2205,3925,2735,2728,2773,2008,2209,2326,2836,3412,3550,2004]),(58002,[2008,4346,1678,2530,2039,2063,1612,1261,3383,1360,1292,2552,1035,1214,2799,1806,2065,1662,3183,3743,875,2073,2101,2433,3643,3246])]
private def n7_8 : LNR := [(62205,[1708,3209,2857,2033,3075,2272,2388,2383,1944,2786,2597,2527,2749,1960,2697,2609,2285,1938,2505,2214,1915,2865,1998,2391,2039,2261]),(60623,[2960,1713,2473,3322,3172,2456,1109,3513,1876,2214,3537,3178,1317,2708,1773,1736,3771,561,2235,2387,2136,1039,2726,3442,1502,1767]),(62607,[3175,1445,1889,2692,3447,2224,2273,3485,1634,2221,3760,3120,1191,2857,2142,1346,2953,85,1843,3306,2162,2193,3436,3279,1863,2586]),(57165,[1347,2797,1125,2491,1773,1710,2462,4054,2698,1174,1477,1168,3050,2915,3177,2031,2144,1879,1102,965,3088,2767,1906,2415,3306,2144]),(46192,[2076,865,2186,1547,1302,2341,2529,1129,656,2540,1366,2890,2043,575,735,1505,2028,2463,1471,1239,1763,2600,3710,1316,1468,1849]),(58431,[2217,2762,2309,1356,2242,2529,2868,2689,3904,2331,2860,1231,2384,3938,1411,2359,2014,2686,2756,3275,1543,1759,2719,579,1022,688])]
private def n7_9 : LNR := [(62204,[2026,3213,2385,1949,3457,2050,2696,2068,2386,2624,2283,2845,2692,1991,2192,2336,2119,2156,2005,2396,2974,2182,2017,2396,2277,2489]),(69268,[2051,1892,2494,2766,1438,4398,2361,2383,3639,3537,1997,3179,3349,1952,3351,2497,1659,1750,3518,2481,3938,2575,3079,3166,2207,1611]),(65677,[3412,2889,1716,1914,3084,3511,2453,2503,1092,3045,2353,1628,3234,2379,2668,1765,2626,3803,1716,3633,850,3372,2170,3483,3161,1217]),(67893,[1705,2739,2779,2184,1805,4206,2399,1701,2517,2101,2805,3452,1769,3728,2561,2210,4423,3513,1820,1847,3030,3097,1715,1772,2180,3835]),(62137,[2381,978,2342,3490,2710,789,1038,2248,2153,3162,2530,2695,2749,2261,4149,2479,2261,3289,2292,3531,2719,2118,2083,671,2018,3001])]
private def n7_10 : LNR := [(60825,[1936,2846,2696,2032,2971,2277,2276,2037,2440,2547,2492,3049,2909,2407,1789,2865,2019,1968,1888,2462,2353,2018,1599,2500,2214,2235]),(64608,[3734,3085,1495,2486,1660,2057,3240,2356,2377,2182,3846,1281,3763,938,2425,3210,2540,2115,2959,1991,2232,2284,2126,2666,1259,4301]),(63862,[2730,1827,2159,2519,2859,3400,2509,2205,1566,1619,2168,1218,3361,2740,2332,2413,3286,4312,1996,3786,1317,1640,2211,4268,2688,733]),(65016,[2077,2786,3728,2829,1405,1119,3365,1697,2307,4224,2900,1179,868,2852,2473,3503,2771,2311,2211,1878,2946,2087,2554,3137,3794,2015])]
private def n7_11 : LNR := [(59771,[1718,2807,3038,1751,2994,2255,2148,2187,1857,2485,2827,2657,2688,1941,2304,2244,1899,2109,2545,1973,2397,2167,1755,2176,2589,2260]),(69067,[1712,2112,2623,3126,1307,4385,3015,1863,3253,3742,2264,3506,3270,2071,4139,2710,1162,1216,3079,2650,2949,2658,3062,3657,1716,1820]),(55912,[1705,2131,1154,2692,2212,2031,2807,4013,3214,1805,1441,1490,2552,2137,2963,1901,2197,1509,512,987,2970,2941,1403,1951,3331,1863])]
private def n7_12 : LNR := [(63574,[2360,2833,2188,2590,2893,1931,3138,2215,2537,2296,2411,3226,2754,2340,2073,2037,2227,2505,2146,2308,2833,1478,2483,2402,2898,2472]),(64443,[2470,3236,2070,1353,1145,3635,1808,2240,2045,2060,3232,3882,1370,3535,2502,2288,3626,3893,2151,1369,3217,2878,1308,1989,2166,2975])]
private def n7_13 : LNR := [(63252,[1468,2744,2470,2336,3586,2282,2862,2219,2096,2482,2592,2967,2795,2464,2104,2285,2159,2388,2658,2112,2552,2087,2173,2320,2600,2451])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2382 147522024 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2382 147522024 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2382 147522024 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [1095423,1161695,1089407,1163250,1097151,1159155,1161209,1161149]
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
  if 1423 <= ssq && ssq <= 99999 then
    let scb := gridSumCube G
    if 0 <= scb && scb <= 11522 then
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
private def lw_0 : List Nat := [8032,419361,12034,335235,4068,21125,339235,4032,411681,16034,12068,20965,419233,1760,339363]
private def lw_1 : List Nat := [962,2564,32037,335526,82343,4066,1764,96199,96198]
private def lw_2 : List Nat := [4034,16032,415521,327235,8068,21445,1122,2724,24037,415233,82183]
private def lw_3 : List Nat := [335523,1920,327846,1924,8066,92358,92359]
private def lw_4 : List Nat := [12036,8036,88615,22566,32038,23046,28038,92455,8064,418465,24133,336966,82631,12064]
private def lw_5 : List Nat := [406465,83111,325446,36133]
private def lw_6 : List Nat := [22565,2562,960,417697,1124,24069,338566,83399,23846,338563,3362]
private def lw_7 : List Nat := [88583,418561,3360]
private def lw_8 : List Nat := [24070,326243,338467,1922,21126,2720,336963,21766,23845,328931]
private def lw_9 : List Nat := [413121]
private def lw_10 : List Nat := [8034,12032,331235,407841,16068,21285,4036,22726,24038,16036,84775]
private def lw_11 : List Nat := [96295,22886,36038,4064,16064,414465,410465,32133,82951,329286,333126,82791,28133]
private def lw_12 : List Nat := [339366,411233,2080,331683,82023,1282,36037,2884,12066,88519]
private def lw_13 : List Nat := [88518,2084]
private def lw_14 : List Nat := [964,32070,333923,1762,20966,2560,330467]
private def lw_15 : List Nat := [22885,32069,83719,330886,23526,2882,1280,409697,330883,3682]
private def lw_16 : List Nat := [84743,329283,22086,23525,410881,3680,416961]
private def lw_17 : List Nat := [324931]
private def lw_18 : List Nat := [407233,81863,331686,1442,28037,3044,327843,2240,16066,84678,84679]
private def lw_19 : List Nat := [2244]
private def lw_20 : List Nat := [22725,96263,1120,2722,413697,414721,3520]
private def lw_21 : List Nat := [334726,83559,23686,28069,28070,330083,21926,333123,23685]
private def lw_22 : List Nat := [1444,334723,3522,334467,21446,2242,3040,336931]
private def lw_23 : List Nat := [405441]
private def lw_24 : List Nat := [337763,36070,23045,92423,83879,327046,23366,36069,22246,325443,23365]
private def lw_25 : List Nat := [1284,326467,21286,2082,2880]
private def lw_26 : List Nat := [1440,3042,405697,407041,3840,327043,3842,409281]
private def lw_27 : List Nat := [332931]
private def lw_28 : List Nat := [417761,333699,8096,12098,337699,410081,4096,16098,3364,81575,32101,333926]
private def lw_29 : List Nat := [413921,325699,4098,16096,3524,24101,326246,81415,92390,92391,88551,88550,12100,8100,22245,416929]
private def lw_30 : List Nat := []
private def lw_31 : List Nat := [329699,406241,8098,12096,96231,96230,84710,84711,4100,16100,337766,36101,81255,3684,21925,408929]
private def lw_32 : List Nat := []
private def lw_33 : List Nat := [81095,330086,28101,3844,22085,412929,21765,404929]
private def lw_34 : List Nat := [4132,12132,4130,8132,8130,8128,12128,16132,4128,16128,12130,16130]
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 16384 18493 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 8192 11646 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1536 2056 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 18274 32 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 9758 32 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 4096 5488 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 2585 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2382 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11522)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2 →
      1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 →
      0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11522 →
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
  have hφ_lo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11522 := by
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11522)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1423 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (0 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11522) = true := by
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
    (hssq_lo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999)
    (hscb_lo : 0 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11522)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnopar5 hint5 hSsqLo hScbHi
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
  have hssq_lo : 1423 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 99999 := gridSumSq_le_99999 (gridOfSet S0)
  have hscb_lo : 0 <= gridSumCube (gridOfSet S0) := Nat.zero_le _
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11522 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B2S4T1Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  Support14H2B2S4T1Proof.solution_aux
