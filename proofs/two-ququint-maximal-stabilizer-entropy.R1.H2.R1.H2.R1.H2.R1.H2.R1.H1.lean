import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace Support14Par55Proof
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
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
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
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro v
      simp only [f2Equiv, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, omega_pow_add]
  rw [hsplit, sum_omega_zmod, sum_omega_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · simp only [hz, ↓reduceIte]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz; funext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]
private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring
private lemma parseval_F2 (g : F2 → ℂ) :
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
        · simp [mul_comm]
        · intro y _ hne
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        · intro hx; exact absurd (Finset.mem_univ x) hx
private noncomputable def W (ψ : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x
private noncomputable def P2 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2
private noncomputable def P4 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 4
private noncomputable def autocorr (ψ : F2 → ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
private noncomputable def Q (ψ : F2 → ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2
private noncomputable def gShift (ψ : F2 → ℂ) (u : F2) : F2 → ℂ :=
  fun x => star (ψ (x + u)) * ψ x
private noncomputable def ac (g : F2 → ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)
private noncomputable def Aval (g : F2 → ℂ) : ℝ := ∑ x : F2, ‖g x‖ ^ 2
private noncomputable def Bval (g : F2 → ℂ) : ℝ := ∑ x : F2, (‖g x‖ ^ 2) ^ 2
private noncomputable def extraG (g : F2 → ℂ) : ℝ :=
  ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2
private lemma Aval_gShift (ψ : F2 → ℂ) (u : F2) : Aval (gShift ψ u) = autocorr ψ u := by
  unfold Aval gShift autocorr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_star, mul_pow]
private lemma autocorr_neg (ψ : F2 → ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  exact Fintype.sum_equiv (Equiv.addRight (-u))
    (fun x => ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2)
    (fun y => ‖ψ (y + u)‖ ^ 2 * ‖ψ y‖ ^ 2) fun x => by
      change ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ (x + -u + u)‖ ^ 2 * ‖ψ (x + -u)‖ ^ 2
      rw [neg_add_cancel_right]; ring
private lemma sum_Bval_gShift (ψ : F2 → ℂ) :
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
private lemma fourier_fourth_eq_sum_ac_sq (g : F2 → ℂ) :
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
private lemma ac_zero (g : F2 → ℂ) : ‖ac g 0‖ ^ 2 = Aval g ^ 2 := by
  have hsum : ac g 0 = ((Aval g : ℝ) : ℂ) := by
    unfold ac Aval
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ Aval g from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
private lemma ac_gShift_zero (ψ : F2 → ℂ) (h : F2) :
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
    Real.norm_of_nonneg (show 0 ≤ autocorr ψ h from Finset.sum_nonneg fun _ _ => by positivity)]
private lemma purity_eq_Q_add_extra (ψ : F2 → ℂ) :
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
  · have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    · change d * detInv * (a * x 0 + b * x 1 + tx) + -b * detInv * (c * x 0 + d * x 1 + ty) +
          -(d * detInv * tx + -b * detInv * ty) = x 0
      linear_combination x 0 * hinv
    · change -c * detInv * (a * x 0 + b * x 1 + tx) + a * detInv * (c * x 0 + d * x 1 + ty) +
          -(-c * detInv * tx + a * detInv * ty) = x 1
      linear_combination x 1 * hinv
  · have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    · change a * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          b * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          tx = y 0
      linear_combination (y 0 - tx) * hinv
    · change c * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          d * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          ty = y 1
      linear_combination (y 1 - ty) * hinv
private lemma isNormalized_comp_aff (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    IsNormalized (fun x => ψ (affMap a b c d tx ty x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
private lemma ac_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h : F2) :
    ac (fun x => g (affMap a b c d tx ty x)) h = ac g (affMap a b c d 0 0 h) := by
  unfold ac
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => g (affMap a b c d tx ty (x + h)) * star (g (affMap a b c d tx ty x)))
    (fun y => g (y + affMap a b c d 0 0 h) * star (g y))
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Aval_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Aval (fun x => g (affMap a b c d tx ty x)) = Aval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖g (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖g y‖ ^ 2) fun _ => rfl
private lemma Bval_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Bval (fun x => g (affMap a b c d tx ty x)) = Bval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖g (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖g y‖ ^ 2) ^ 2) fun _ => rfl
private lemma affMap_lin_zero (a b c d : ZMod 5) : affMap a b c d 0 0 0 = 0 := by
  funext i; fin_cases i <;> simp [affMap, pair]
private lemma extraG_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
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
private lemma P2_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    P2 (fun x => ψ (affMap a b c d tx ty x)) = P2 ψ :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖ψ (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
private lemma autocorr_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (u : F2) :
    autocorr (fun x => ψ (affMap a b c d tx ty x)) u = autocorr ψ (affMap a b c d 0 0 u) := by
  unfold autocorr
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty (x + u))‖ ^ 2 * ‖ψ (affMap a b c d tx ty x)‖ ^ 2)
    (fun y => ‖ψ (y + affMap a b c d 0 0 u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Q_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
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
private lemma purity_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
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
private lemma full_diff_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    ∀ u : F2, u ≠ 0 → ∃ x : F2,
      ψ (affMap a b c d tx ty (x + u)) ≠ 0 ∧ ψ (affMap a b c d tx ty x) ≠ 0 := by
  intro u hu
  let eL := affEquiv a b c d 0 0 hdet
  let e := affEquiv a b c d tx ty hdet
  have hu' : affMap a b c d 0 0 u ≠ 0 := by
    intro h0; apply hu; apply eL.injective
    change affMap a b c d 0 0 u = affMap a b c d 0 0 0
    rw [h0, affMap_lin_zero]
  rcases hDiff (affMap a b c d 0 0 u) hu' with ⟨y, hy1, hy2⟩
  refine ⟨e.symm y, ?_, ?_⟩
  · rw [affMap_add_sub]
    change ψ (e (e.symm y) + affMap a b c d 0 0 u) ≠ 0
    rwa [e.apply_symm_apply]
  · change ψ (e (e.symm y)) ≠ 0
    rwa [e.apply_symm_apply]
private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)
private lemma extraG_of_affImage_subset (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E T : Finset F2) (hsub : affImage a b c d tx ty E ⊆ T) (mu : ℝ)
    (hT : ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ T → g' x = 0) →
      extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  let e := affEquiv a b c d tx ty hdet
  let g' : F2 → ℂ := fun y => g (e.symm y)
  have hg_eq : g = fun x => g' (affMap a b c d tx ty x) := by
    funext x; dsimp only [g']; change g x = g (e.symm (e x)); rw [e.symm_apply_apply]
  have hg'_supp : ∀ y : F2, y ∉ T → g' y = 0 := by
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
  · rintro ⟨p, hp, rfl⟩
    rwa [natOfF2_f2OfNat p (hvalid p hp)]
  · intro hx
    exact ⟨natOfF2 x, hx, f2OfNat_natOfF2 x⟩
private def getDNat : List Nat → Nat → Nat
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
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25) (f : F2 → M) :
    ∑ x ∈ setOfPts pts, f x = ∑ i ∈ Finset.range pts.length, f (f2OfNat (getDNat pts i)) := by
  have hnd_map : (pts.map f2OfNat).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    have := congrArg natOfF2 hab
    rwa [natOfF2_f2OfNat a (hlt a ha), natOfF2_f2OfNat b (hlt b hb)] at this
  unfold setOfPts
  rw [List.sum_toFinset _ hnd_map, List.map_map]
  have hsum : ∀ (l : List Nat) (g : Nat → M),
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
    (∀ p ∈ pts, p < 25) ∧ pts.Nodup := by
  simp only [ptsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h
private def pairsList (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun d => (i, i + d)
private lemma mem_pairsList_iff (m : Nat) (p : Nat × Nat) :
    p ∈ pairsList m ↔ p.1 ≤ p.2 ∧ p.2 < m := by
  unfold pairsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, d, hd, heq⟩
    cases heq; omega
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2 - p.1, by omega, Prod.ext rfl (by dsimp; omega)⟩
private lemma nodup_pairsList (m : Nat) : (pairsList m).Nodup := by
  unfold pairsList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => List.Nodup.map (fun d1 d2 h => by injection h with _ h2; omega)
    List.nodup_range, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun i _ j _ hij => ?_
  intro p hp1 hp2
  simp only [List.mem_map, List.mem_range] at hp1 hp2
  rcases hp1 with ⟨d1, _, rfl⟩
  rcases hp2 with ⟨d2, _, h⟩
  injection h with h1 _; exact hij h1.symm
private lemma mem_zipIdx_iff {α : Type*} (l : List α) (a : α) (i : Nat) :
    (a, i) ∈ l.zipIdx ↔ ∃ hi : i < l.length, l[i] = a := by
  have h : ∀ (l : List α) (n : Nat) (a : α) (i : Nat),
      (a, i) ∈ l.zipIdx n ↔ n ≤ i ∧ ∃ hi : i - n < l.length, l[i - n] = a := by
    intro l
    induction l with
    | nil => intro n a i; simp
    | cons x xs ih =>
      intro n a i
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, ih (n + 1) a i]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hge, hi, hget⟩)
        · exact ⟨le_refl _, ⟨by simp, by simp⟩⟩
        · refine ⟨by omega, ⟨by simp; omega, ?_⟩⟩
          have hsub : i - n = (i - (n + 1)) + 1 := by omega
          simp [hsub, hget]
      · rintro ⟨hge, hi, hget⟩
        by_cases hni : i = n
        · left; subst hni; simp at hget; exact ⟨hget.symm, rfl⟩
        · right
          have hge' : n + 1 ≤ i := by omega
          have hsub : i - n = (i - (n + 1)) + 1 := by omega
          have hi' : i - (n + 1) < xs.length := by simp at hi; omega
          refine ⟨hge', hi', ?_⟩
          simp [hsub] at hget; exact hget
  simpa using h l 0 a i
private lemma nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  have h : ∀ (l : List α) (n : Nat), (l.zipIdx n).Nodup := by
    intro l; induction l with
    | nil => intro n; simp
    | cons x xs ih =>
      intro n
      simp only [List.zipIdx_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (n + 1)⟩
      have hge := (List.mem_zipIdx hmem).1
      omega
  exact h l 0
private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring
private def getDSp2H (L : List (List (List (Nat × Int)))) (i j : Nat) : List (Nat × Int) :=
  (L.getD i []).getD j []
private def getDSp2G (L : List (List (List (Nat × Int)))) (p : Nat) : List (Nat × Int) :=
  (L.getD (p / 8) []).getD (p % 8) []
private def evalSp (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0
private def dotSp (xs ys : List (Nat × Int)) : Int :=
  xs.foldl (fun acc p => acc + p.2 * evalSp ys p.1) 0
private lemma evalSp_foldl_shift (xs : List (Nat × Int)) (k : Nat) (init : Int) :
    xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) init =
      init + evalSp xs k := by
  unfold evalSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : a.1 = k
    · simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
      rw [ih (init + a.2), ih a.2]; ring
    · have hb : (a.1 == k) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih init
private lemma evalSp_cons (a : Nat × Int) (xs : List (Nat × Int)) (k : Nat) :
    evalSp (a :: xs) k = (if a.1 = k then a.2 else 0) + evalSp xs k := by
  unfold evalSp; simp only [List.foldl_cons]
  by_cases h : a.1 = k
  · simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
    exact evalSp_foldl_shift xs k a.2
  · have hb : (a.1 == k) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h, zero_add]
private lemma dotSp_foldl_shift (xs ys : List (Nat × Int)) (init : Int) :
    xs.foldl (fun acc p => acc + p.2 * evalSp ys p.1) init = init + dotSp xs ys := by
  unfold dotSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + a.2 * evalSp ys a.1), ih (a.2 * evalSp ys a.1)]; ring
private lemma dotSp_cons (a : Nat × Int) (xs ys : List (Nat × Int)) :
    dotSp (a :: xs) ys = a.2 * evalSp ys a.1 + dotSp xs ys := by
  unfold dotSp; simp only [List.foldl_cons, zero_add]
  exact dotSp_foldl_shift xs ys (a.2 * evalSp ys a.1)
private lemma dotSp_eq_sum_range (xs ys : List (Nat × Int)) (K : Nat)
    (hx : ∀ p ∈ xs, p.1 < K) :
    dotSp xs ys = ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  induction xs with
  | nil => simp [dotSp, evalSp]
  | cons a xs ih =>
    rw [dotSp_cons, ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]
    have ha : a.1 < K := hx a (List.mem_cons_self ..)
    have hsplit : (∑ r ∈ Finset.range K, evalSp (a :: xs) r * evalSp ys r) =
        (∑ r ∈ Finset.range K, (if a.1 = r then a.2 * evalSp ys r else 0)) +
        ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evalSp_cons]; split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq (Finset.range K) a.1 (fun r => a.2 * evalSp ys r),
      if_pos (Finset.mem_range.mpr ha)]
private lemma maxKeySp_spec (xs : List (Nat × Int)) :
    ∀ p ∈ xs, p.1 < xs.foldl (fun acc q => max acc (q.1 + 1)) 0 := by
  have hgen : ∀ (l : List (Nat × Int)) (init : Nat),
      init ≤ l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have h1 := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) h1.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h1.1)
      · exact h1.2 p hm
  exact (hgen xs 0).2
private lemma dotSp_comm (xs ys : List (Nat × Int)) : dotSp xs ys = dotSp ys xs := by
  let K := max (xs.foldl (fun acc q => max acc (q.1 + 1)) 0)
               (ys.foldl (fun acc q => max acc (q.1 + 1)) 0)
  have hx : ∀ p ∈ xs, p.1 < K := fun p hp =>
    Nat.lt_of_lt_of_le (maxKeySp_spec xs p hp) (le_max_left _ _)
  have hy : ∀ p ∈ ys, p.1 < K := fun p hp =>
    Nat.lt_of_lt_of_le (maxKeySp_spec ys p hp) (le_max_right _ _)
  rw [dotSp_eq_sum_range xs ys K hx, dotSp_eq_sum_range ys xs K hy]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private def maxKeySp3 (L : List (List (List (Nat × Int)))) : Nat :=
  L.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) 0
private lemma maxKeySp3_spec (L : List (List (List (Nat × Int)))) (i j : Nat) :
    ∀ p ∈ (L.getD i []).getD j [], p.1 < maxKeySp3 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init ≤ l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have hr := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      · exact hr.2 p hm
  have h2 : ∀ (b : List (List (Nat × Int))) (init : Nat),
      init ≤ b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ c ∈ b, ∀ p ∈ c, p.1 < b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro b; induction b with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons c cs ih =>
      intro init
      let mid := c.foldl (fun a3 q => max a3 (q.1 + 1)) init
      have hc := h1 c init; have hcs := ih mid
      refine ⟨le_trans hc.1 hcs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      · exact Nat.lt_of_lt_of_le (hc.2 p hp) hcs.1
      · exact hcs.2 d hm p hp
  have h3 : ∀ (L' : List (List (List (Nat × Int)))) (init : Nat),
      init ≤ L'.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ b ∈ L', ∀ c ∈ b, ∀ p ∈ c,
        p.1 < L'.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro L'; induction L' with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons b bs ih =>
      intro init
      let mid := b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init
      have hb := h2 b init; have hbs := ih mid
      refine ⟨le_trans hb.1 hbs.1, fun b' hb' c hc p hp => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hm
      · exact Nat.lt_of_lt_of_le (hb.2 c hc p hp) hbs.1
      · exact hbs.2 b' hm c hc p hp
  have hgetD_mem : ∀ {α : Type} (l : List α) (k : Nat) (d : α), l.getD k d = d ∨ l.getD k d ∈ l := by
    intro α l k d; rw [List.getD_eq_getElem?_getD]
    cases h : l[k]? with
    | none => left; rfl
    | some x => right; exact List.mem_of_getElem? h
  rcases hgetD_mem L i [] with hi0 | him
  · rw [hi0]; intro p hp; simp at hp
  · rcases hgetD_mem (L.getD i []) j [] with hj0 | hjm
    · rw [hj0]; intro p hp; simp at hp
    · exact (h3 L 0).2 _ him _ hjm
private def spHContribPQ (LH : List (List (List (Nat × Int)))) (p0 p1 q0 q1 : Nat) : Int :=
  let term (i j k l : Nat) : Int :=
    dotSp (getDSp2H LH i j) (getDSp2H LH k l)
  if p0 == p1 then
    if q0 == q1 then term p0 q0 q0 p0
    else term p0 q0 q1 p0 + term p0 q1 q0 p0
  else
    if q0 == q1 then term p0 q0 q0 p1 + term p1 q0 q0 p0
    else term p0 q0 q1 p1 + term p0 q1 q0 p1 + term p1 q0 q1 p0 + term p1 q1 q0 p0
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
private def spHermCheckRow (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int)))) (psIdx : List ((Nat × Nat) × Nat))
    (p0 p1 p : Nat) : Bool :=
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let lgp := getDSp2G LG p
  let rPP : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 p0 p1 - spHContribPQ LH p0 p1 p0 p1) -
    dotSp lgp lgp
  let offSum : Int := psIdx.foldl (fun acc ((q0, q1), q) =>
    if p == q then acc
    else
      let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 q0 q1 - spHContribPQ LH p0 p1 q0 q1) -
        dotSp lgp (getDSp2G LG q)
      acc + (if rPQ < 0 then -rPQ else rPQ)) 0
  rPP >= offSum
private def spHermCheckSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int)))) (lo len : Nat) : Bool :=
  ptsValid pts && q_den > 0 && S > 0 && T > 0 &&
  let psIdx := (pairsList pts.length).zipIdx
  ((psIdx.drop lo).take len).all fun ((p0, p1), p) =>
    spHermCheckRow pts p_num q_den S T LH LG psIdx p0 p1 p
private lemma sum_4tuple_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat → Nat → Nat → Nat → M) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      F i j k l) =
    ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
      if p.1 = p.2 then
        if q.1 = q.2 then F p.1 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
      else
        if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by
  have h2 : ∀ (G : Nat → Nat → M),
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        ∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1 := by
    intro G
    have hsplit : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        G a b = (if a = b then G a a else 0) + (if a < b then G a b else 0) +
          (if b < a then G a b else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp
      · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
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
          if a ≤ b then (if a = b then G a a else G a b + G b a) else 0 := by
      have hset : (pairsList m).toFinset =
          (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 ≤ p.2 := by
        ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega
      rw [hset, Finset.sum_filter, Finset.sum_product]
    rw [hL, hR]
    have hsplitR : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (if a ≤ b then (if a = b then G a a else G a b + G b a) else 0) =
          (if a = b then G a a else 0) + (if a < b then G a b + G b a else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [le_of_lt hlt, ne_of_lt hlt, hlt]
      · simp
      · simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hR2 : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a ≤ b then (if a = b then G a a else G a b + G b a) else 0) =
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
        · simp only [hp, ↓reduceIte]
          exact h2 (fun j k => F p.2 j k p.2)
        · simp only [hp, ↓reduceIte]
          rw [h2 (fun j k => F p.1 j k p.2), h2 (fun j k => F p.2 j k p.1),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by
            split_ifs <;> abel
private lemma diag_dom_herm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (R : ι → ι → ℝ) (hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p)
    (hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| ≤ R p p)
    (u : ι → ℂ) :
    0 ≤ (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re := by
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
    · subst hpq
      have h1 : (u p * star (u p)).re = ‖u p‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [if_pos rfl, h1]
    · simp only [hpq, ↓reduceIte]
      have h1 : |(u p * star (u q)).re| ≤ ‖u p‖ * ‖u q‖ := by
        calc |(u p * star (u q)).re| ≤ ‖u p * star (u q)‖ := Complex.abs_re_le_norm _
          _ = ‖u p‖ * ‖u q‖ := by rw [norm_mul, norm_star]
      have h2 : ‖u p‖ * ‖u q‖ ≤ (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖u p‖ - ‖u q‖)]
      have h3 : |R p q * (u p * star (u q)).re| ≤ |R p q| * ((‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2) := by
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
  have hnn : 0 ≤ ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sub_nonneg.mpr (hdd p hp)) (sq_nonneg _)
  linarith
private lemma spHContribPQ_symm (LH : List (List (List (Nat × Int)))) (p0 p1 q0 q1 : Nat) :
    spHContribPQ LH p0 p1 q0 q1 = spHContribPQ LH q0 q1 p0 p1 := by
  unfold spHContribPQ
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  · simp only [hp, hq, beq_self_eq_true, ↓reduceIte]; exact dotSp_comm _ _
  · simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
  · simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
  · simp only [hp, hq, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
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
    · rw [h1]
    · have h2 : subF2Nat (getDNat pts k) (getDNat pts l) ≠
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
    · subst h0
      by_cases h1 : p1 = q1
      · subst h1; rfl
      · have h1' : q1 ≠ p1 := Ne.symm h1; simp [h1, h1']
    · have h0' : q0 ≠ p0 := Ne.symm h0; simp [h0, h0']
  rw [hdiag]
  congr 1
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  · subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; rw [hhit]
  · subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p0, hhit p0 q1 q0 p0]; ring
  · subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte]
    rw [hhit p0 q0 q0 p1, hhit p1 q0 q0 p0]; ring
  · simp only [beq_iff_eq, hp, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p1, hhit p0 q1 q0 p1, hhit p1 q0 q1 p0, hhit p1 q1 q0 p0]; ring
private lemma phi_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (hvalid : ptsValid pts = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (pairsList pts.length).toFinset, ∑ q ∈ (pairsList pts.length).toFinset,
        ((cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) *
          (g (f2OfNat (getDNat pts p.1)) * g (f2OfNat (getDNat pts p.2))) *
          star (g (f2OfNat (getDNat pts q.1)) * g (f2OfNat (getDNat pts q.2))) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat → ℂ := fun p => z p.1 * z p.2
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
        · rw [Finset.sum_eq_single (x + h)]
          · rw [if_pos (by abel)]
          · intro y _ hy; have hne : y - x ≠ h := fun heq => hy (by rw [← heq]; abel); rw [if_neg hne]
          · intro hn; exact absurd hxh hn
        · rw [hsupp _ hxh, zero_mul]; symm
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
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        dsimp only [u]; rw [star_mul, star_mul, star_star]; ring
      · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 hc.2), star_zero, mul_zero]
      · rw [if_neg h1, if_pos h2, if_neg (fun hc => h1 hc.1), zero_mul]
      · rw [if_neg h1, if_neg h2, if_neg (fun hc => h1 hc.1), zero_mul]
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
      · intro h; rw [h, hnat0]
      · intro h; apply natOfF2_inj; rw [h, hnat0]
    have heq12 : d1F = d2F ↔ subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l) := by
      rw [← hd1, ← hd2]; exact ⟨congrArg natOfF2, fun h => natOfF2_inj h⟩
    by_cases hnz : d1F = 0
    · have hnz' := h0eq.mp hnz
      rw [if_neg (fun hc => hc.1 hnz')]
      refine Finset.sum_eq_zero fun h hh => ?_
      have hne0 := (Finset.mem_erase.mp hh).1
      rw [if_neg (fun ⟨hc, _⟩ => hne0 (hc.symm.trans hnz))]
    · have hnz' : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 := fun hc => hnz (h0eq.mpr hc)
      rw [Finset.sum_eq_single d1F]
      · by_cases he : d1F = d2F
        · have he' := heq12.mp he
          rw [if_pos ⟨rfl, he.symm⟩, if_pos ⟨hnz', he'⟩]
        · have he' : subF2Nat (getDNat pts i) (getDNat pts j) ≠
              subF2Nat (getDNat pts k) (getDNat pts l) := fun hc => he (heq12.mpr hc)
          rw [if_neg (fun hc => he hc.2.symm), if_neg (fun hc => he' hc.2)]
      · intro h _ hne; rw [if_neg (fun hc => hne hc.1.symm)]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩) hnot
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
      · have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hc
        rw [if_pos hc, if_pos hb]; dsimp only [L]; push_cast; ring
      · have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = false := by
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
          tauto
        rw [if_neg hc, if_neg (by rw [hb]; decide)]; simp
    rw [hmul4, sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    · subst hp; subst hq; rw [if_pos rfl, if_pos rfl, if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _)]; ring
    · subst hp
      rw [if_pos rfl, if_neg hq, if_pos (beq_self_eq_true _), if_neg (by simp [hq])]
      push_cast; rw [hu_comm q1 q0]; ring
    · subst hq
      rw [if_neg hp, if_pos rfl, if_neg (by simp [hp]), if_pos (beq_self_eq_true _)]
      push_cast; rw [hu_comm p1 p0]; ring
    · rw [if_neg hp, if_neg hq, if_neg (by simp [hp]), if_neg (by simp [hq])]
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
      · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_assoc]
        congr 1; dsimp only [u]
        rw [Complex.ofReal_mul, hnorm, hnorm, star_mul]; ring
      · intro q _ hqp
        have hne : (p.1 == q.1 && p.2 == q.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra h; push Not at h; exact hqp (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      · intro hnot; exact absurd hp hnot
    rw [hdiag_sum]
    have hA : Aval g = ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 := by
      have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hB : Bval g = ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := by
      have hsub : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hset : Pset = (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 ≤ p.2 := by
      ext p; simp only [Pset, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product]
    have hreal : (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i ≤ j then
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
          · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
          · simp; ring
          · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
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
          if i ≤ j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0) =
          (∑ i ∈ Finset.range m, ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            (if i ≤ j then
              ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
            else 0) =
            (if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
            (if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp only [le_of_lt hlt, ↓reduceIte, beq_iff_eq, ne_of_lt hlt, hlt, zero_add]
            push_cast; ring
          · simp only [le_refl, ↓reduceIte, beq_self_eq_true, lt_self_iff_false, add_zero]
            push_cast; ring
          · simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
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
    by_cases hij : i ≤ j <;> by_cases heq : i = j <;> simp [hij, heq]
  have hadd : ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) + (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hadd, hex_reg, hdiag_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold cIntPQ; dsimp only [hit, L]; push_cast; ring
private lemma spHerm_of_allRows (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hvalid : ptsValid pts = true) (hq_pos : 0 < q_den) (hS_pos : 0 < S) (hT_pos : 0 < T)
    (hall : ∀ x ∈ (pairsList pts.length).zipIdx,
      spHermCheckRow pts p_num q_den S T LH LG ((pairsList pts.length).zipIdx) x.1.1 x.1.2 x.2 = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let v : Nat × Nat → ℂ := fun ij => z ij.1 * star (z ij.2)
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let L : Int := 4 * (q_den : Int)
  have hPhi_eq := phi_eq_cIntPQ pts p_num q_den hvalid g hsupp
  have hLH_nn : 0 ≤ (∑ p ∈ Pset, ∑ q ∈ Pset,
      ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
    let KH := maxKeySp3 LH
    have hKH_get : ∀ i j, ∀ p ∈ getDSp2H LH i j, p.1 < KH := maxKeySp3_spec LH
    have hreg :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l))) := by
      rw [sum_4tuple_regroup m]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hv_eq : ∀ i j k l, v (i, j) * star (v (k, l)) = u (i, l) * star (u (j, k)) := by
        intro i j k l; dsimp only [v, u]; rw [star_mul, star_mul, star_star]; ring
      have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
      simp_rw [hv_eq]
      unfold spHContribPQ
      rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
      by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
      · subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; ring
      · subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte, Int.cast_add,
          Complex.ofReal_add, hu_comm]; ring
      · subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte, Int.cast_add,
          Complex.ofReal_add, hu_comm]; ring
      · simp only [beq_iff_eq, hp, hq, ↓reduceIte, Int.cast_add, Complex.ofReal_add, hu_comm]; ring
    rw [hreg]
    have hgram :
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l)))) =
        ∑ r ∈ Finset.range KH,
          ((‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) * v (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ i j k l,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KH,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) := by
        intro i j k l
        rw [dotSp_eq_sum_range _ _ KH (hKH_get i j)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      have hswap :
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ∑ r ∈ Finset.range KH,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l)))) =
          ∑ r ∈ Finset.range KH,
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l))) := by
        calc _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ => ?_
      symm
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  let psIdx := (pairsList m).zipIdx
  have hpsIdx_uniq : ∀ p i1 i2, (p, i1) ∈ psIdx → (p, i2) ∈ psIdx → i1 = i2 := by
    intro p i1 i2 h1 h2
    rcases (mem_zipIdx_iff (pairsList m) p i1).mp h1 with ⟨hi1, he1⟩
    rcases (mem_zipIdx_iff (pairsList m) p i2).mp h2 with ⟨hi2, he2⟩
    have hnd_p := nodup_pairsList m
    exact (List.Nodup.getElem_inj_iff hnd_p).mp (he1.trans he2.symm)
  let pIdx : Nat × Nat → Nat := fun p => (pairsList m).idxOf p
  have hpIdx_mem : ∀ p ∈ Pset, (p, pIdx p) ∈ psIdx := by
    intro p hp
    have hmem : p ∈ pairsList m := List.mem_toFinset.mp hp
    have hlt_i : pIdx p < (pairsList m).length := List.idxOf_lt_length_iff.mpr hmem
    exact (mem_zipIdx_iff (pairsList m) p (pIdx p)).mpr ⟨hlt_i, List.getElem_idxOf hlt_i⟩
  have hpIdx_inj : Set.InjOn pIdx Pset := by
    intro p1 hp1 p2 hp2 heq
    rcases (mem_zipIdx_iff (pairsList m) p1 (pIdx p1)).mp (hpIdx_mem p1 hp1) with ⟨h1, he1⟩
    rcases (mem_zipIdx_iff (pairsList m) p2 (pIdx p2)).mp (hpIdx_mem p2 hp2) with ⟨h2, he2⟩
    rw [← he1, ← he2]; congr 1
  have hLG_nn : 0 ≤ (∑ p ∈ Pset, ∑ q ∈ Pset,
      ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re := by
    let KG := maxKeySp3 LG
    have hKG_get : ∀ a, ∀ p ∈ getDSp2G LG a, p.1 < KG := fun a => maxKeySp3_spec LG (a / 8) (a % 8)
    have hgram :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ r ∈ Finset.range KG,
          ((‖∑ p ∈ Pset, ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) * u p‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ p q,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KG,
              ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
              ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) := by
        intro p q
        rw [dotSp_eq_sum_range _ _ KG (hKG_get _)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ p ∈ Pset, ∑ r ∈ Finset.range KG, ∑ q ∈ Pset,
                ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
                ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KG, ∑ p ∈ Pset, ∑ q ∈ Pset,
              ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
              ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
              star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let Rint : Nat × Nat → Nat × Nat → Int := fun p q =>
    T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 - spHContribPQ LH p.1 p.2 q.1 q.2) -
      dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q))
  have hR_nn : 0 ≤ (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    refine diag_dom_herm_nonneg Pset (fun p q => (Rint p q : ℝ)) ?_ ?_ u
    · intro p _ q _
      congr 1; dsimp only [Rint]
      rw [cIntPQ_symm pts p_num q_den p.1 p.2 q.1 q.2,
        spHContribPQ_symm LH p.1 p.2 q.1 q.2, dotSp_comm]
    · intro p hp
      have hchk_p := hall (p, pIdx p) (hpIdx_mem p hp)
      simp only [spHermCheckRow, decide_eq_true_eq] at hchk_p
      have hfold_eq :
          psIdx.foldl (fun acc ((q0, q1), q) =>
            if pIdx p == q then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                spHContribPQ LH p.1 p.2 q0 q1) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG q)
              acc + (if rPQ < 0 then -rPQ else rPQ)) 0 =
          ∑ q ∈ Pset.erase p, |Rint p q| := by
        have hstep : ∀ acc (x : (Nat × Nat) × Nat),
            (if pIdx p == x.2 then acc
             else
               let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
               acc + (if rPQ < 0 then -rPQ else rPQ)) =
            acc + (if pIdx p == x.2 then 0
             else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
               spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|) := by
          intro acc ⟨⟨q0, q1⟩, q⟩
          by_cases hEq : pIdx p == q
          · simp [hEq]
          · simp only [hEq]
            by_cases hlt0 : T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                spHContribPQ LH p.1 p.2 q0 q1) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG q) < 0
            · simp [hlt0, abs_of_neg hlt0]
            · simp [hlt0, abs_of_nonneg (not_lt.mp hlt0)]
        have hfeq : (fun acc (x : (Nat × Nat) × Nat) =>
            if pIdx p == x.2 then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
              acc + (if rPQ < 0 then -rPQ else rPQ)) =
            (fun acc (x : (Nat × Nat) × Nat) =>
              acc + (if pIdx p == x.2 then 0
               else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|)) :=
          funext fun a => funext fun b => hstep a b
        change psIdx.foldl (fun acc (x : (Nat × Nat) × Nat) =>
          if pIdx p == x.2 then acc
          else
            let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
              spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
            acc + (if rPQ < 0 then -rPQ else rPQ)) 0 = _
        rw [hfeq, foldl_add_eq_sum, zero_add]
        have hnd_z : psIdx.Nodup := nodup_zipIdx (pairsList m)
        rw [← List.sum_toFinset _ hnd_z]
        have hbij :
            (∑ x ∈ psIdx.toFinset,
              if pIdx p == x.2 then (0 : Int)
              else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|) =
            ∑ q ∈ Pset, if p = q then (0 : Int) else |Rint p q| := by
          refine Finset.sum_bij (fun x _ => x.1) (fun x hx => ?_) (fun x1 hx1 x2 hx2 h => ?_)
            (fun q hq => ⟨(q, pIdx q), List.mem_toFinset.mpr (hpIdx_mem q hq), rfl⟩)
            (fun x hx => ?_)
          · rw [List.mem_toFinset] at hx ⊢
            rcases (mem_zipIdx_iff (pairsList m) x.1 x.2).mp hx with ⟨hlt_i, heq⟩
            rw [← heq]; exact List.getElem_mem hlt_i
          · rw [List.mem_toFinset] at hx1 hx2
            have heq2 := hpsIdx_uniq x1.1 x1.2 x2.2 hx1 (h ▸ hx2)
            exact Prod.ext h heq2
          · rw [List.mem_toFinset] at hx
            have hq_mem : x.1 ∈ Pset := by
              rw [List.mem_toFinset]
              rcases (mem_zipIdx_iff (pairsList m) x.1 x.2).mp hx with ⟨hlt_i, heq⟩
              rw [← heq]; exact List.getElem_mem hlt_i
            have hx2 : x.2 = pIdx x.1 := hpsIdx_uniq x.1 x.2 (pIdx x.1) hx (hpIdx_mem x.1 hq_mem)
            rw [hx2]
            by_cases hpq : p = x.1
            · subst hpq; simp
            · have hne : pIdx p ≠ pIdx x.1 := fun h => hpq (hpIdx_inj hp hq_mem h)
              simp [hpq, hne, Rint]
        rw [hbij, ← Finset.add_sum_erase Pset _ hp]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
      have hint : (∑ q ∈ Pset.erase p, |Rint p q|) ≤ Rint p p := by
        dsimp only [m, S2, T2, psIdx, Rint] at hfold_eq hchk_p ⊢
        rwa [hfold_eq] at hchk_p
      have hreal : ((∑ q ∈ Pset.erase p, |Rint p q| : Int) : ℝ) ≤ (Rint p p : ℝ) := by
        exact_mod_cast hint
      simpa only [Int.cast_sum, Int.cast_abs] using hreal
  have hident :
      (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) =
      (T : ℝ) ^ 2 * (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    have hC :
        (((T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
          (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) : ℝ) : ℂ) =
        ((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) +
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) +
        (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)) := by
      rw [Complex.ofReal_mul, hPhi_eq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [Rint, S2, T2]; push_cast; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re] at hre
    have hTre : (((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q))).re =
        (T : ℝ) ^ 2 * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
      have : ((T : ℝ) ^ 2 : ℂ) = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hTre] at hre
    exact hre
  have hTS_pos : (0 : ℝ) < (T : ℝ) ^ 2 * (S : ℝ) ^ 2 := by positivity
  have hT2_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi_nn : 0 ≤ 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    have hprod_nn : 0 ≤ (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) := by
      rw [hident]; nlinarith
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (p_num : ℝ) * Aval g ^ 2 ≤ (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by
    linarith
  calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
      = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
    _ ≤ ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hq_posR)
    _ = extraG g + (1 / 4 : ℝ) * Bval g := by field_simp [ne_of_gt hq_posR]
private lemma spHerm_of_slices3 (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hlen : (pairsList pts.length).length ≤ 45)
    (h0 : spHermCheckSlice pts p_num q_den S T LH LG 0 15 = true)
    (h1 : spHermCheckSlice pts p_num q_den S T LH LG 15 15 = true)
    (h2 : spHermCheckSlice pts p_num q_den S T LH LG 30 15 = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  simp only [spHermCheckSlice, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0 h1 h2
  rcases h0 with ⟨⟨⟨⟨hv, hq⟩, hS⟩, hT⟩, hall0⟩
  have hall1 := h1.2; have hall2 := h2.2
  have hall : ∀ x ∈ (pairsList pts.length).zipIdx,
      spHermCheckRow pts p_num q_den S T LH LG ((pairsList pts.length).zipIdx) x.1.1 x.1.2 x.2 = true := by
    intro x hx
    let L := (pairsList pts.length).zipIdx
    rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
    have hkL : k < (pairsList pts.length).length := by simpa [L] using hk
    have hLle : L.length ≤ 45 := by simp [L, hlen]
    by_cases hk15 : k < 15
    · apply hall0
      simp only [List.drop_zero]
      have hk' : k < (L.take 15).length := by simp [L]; omega
      have heq : (L.take 15)[k]'hk' = L[k]'hk := List.getElem_take
      rw [← heq]; exact List.getElem_mem hk'
    by_cases hk30 : k < 30
    · apply hall1
      have hk' : k - 15 < ((L.drop 15).take 15).length := by simp [L]; omega
      have heq : ((L.drop 15).take 15)[k - 15]'hk' = L[k]'hk := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk'
    · apply hall2
      have hk' : k - 30 < ((L.drop 30).take 15).length := by simp [L]; omega
      have heq : ((L.drop 30).take 15)[k - 30]'hk' = L[k]'hk := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk'
  exact spHerm_of_allRows pts p_num q_den S T LH LG hv hq hS hT hall g hsupp
private abbrev h1c := @spHermCheckSlice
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
      y = x + f2OfNat (getDNat halfShiftsNat k) ∨ x = y + f2OfNat (getDNat halfShiftsNat k) := by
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
private lemma sum_erase_zero_eq_two_halfShifts (f : F2 → ℝ) (hneg : ∀ u : F2, f (-u) = f u) :
    (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      2 * ∑ k ∈ Finset.range 12, f (f2OfNat (getDNat halfShiftsNat k)) := by
  have hsub25 : ∀ a : Fin 25, subF2Nat 0 a.val < 25 := by decide
  have hhs25 : ∀ k : Nat, k < 12 → getDNat halfShiftsNat k < 25 := fun k hk =>
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk⟩
  have hfin : ∀ g : Fin 25 → ℝ, (∀ i : Fin 25, g ⟨subF2Nat 0 i.val, hsub25 i⟩ = g i) →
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
    have hpair : ∀ a b : Fin 25, subF2Nat 0 a.val = b.val → g b = g a := fun a b hab => by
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
    · refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
      apply natOfF2_inj; have h0' := Fin.mk.inj h0; exact h0'.trans (by decide : (0 : Nat) = natOfF2 0)
    · exact natOfF2_inj (Fin.mk.inj h)
    · refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hi).1 ?_, Finset.mem_univ _⟩
      apply Fin.ext; rw [← natOfF2_f2OfNat i.val i.isLt, h0]; decide
    · apply Fin.ext; exact natOfF2_f2OfNat i.val i.isLt
  rw [hbij, ← Fin.sum_univ_eq_sum_range (fun k => f (f2OfNat (getDNat halfShiftsNat k))) 12]
  refine hfin (fun i => f (f2OfNat i.val)) fun i => ?_
  have hsub : f2OfNat (subF2Nat 0 i.val) = -(f2OfNat i.val) := by
    have : ∀ a : Fin 25, f2OfNat (subF2Nat 0 a.val) = -(f2OfNat a.val) := by decide
    exact this i
  rw [hsub, hneg]
private lemma Bval_gShift_neg (ψ : F2 → ℂ) (u : F2) :
    Bval (gShift ψ (-u)) = Bval (gShift ψ u) := by
  unfold Bval gShift
  exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
    change (‖star (ψ (x + -u)) * ψ x‖ ^ 2) ^ 2 = (‖star (ψ (x + -u + u)) * ψ (x + -u)‖ ^ 2) ^ 2
    rw [neg_add_cancel_right, norm_mul, norm_mul, norm_star, norm_star]; ring
private lemma extraG_gShift_neg (ψ : F2 → ℂ) (u : F2) :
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
private lemma purity_eq_halfShifts (ψ : F2 → ℂ) :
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
  if u0 ≤ v0 then
    if u1 ≤ v0 then (u0, u1, v0, v1)
    else if u1 ≤ v1 then (u0, v0, u1, v1)
    else (u0, v0, v1, u1)
  else
    if v1 ≤ u0 then (v0, v1, u0, u1)
    else if v1 ≤ u1 then (v0, u0, v1, u1)
    else (v0, u0, u1, v1)
private def quadsSet (m : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter
    fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2
private lemma mem_quadsSet_iff (m : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet m ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 < m := by
  unfold quadsSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma normP_eq_iff (u0 u1 v0 v1 p0 p1 q0 q1 : Nat) :
    normP u0 u1 v0 v1 = normP p0 p1 q0 q1 ↔
      ((u0 = p0 ∧ u1 = p1 ∧ v0 = q0 ∧ v1 = q1) ∨ (u0 = q0 ∧ u1 = q1 ∧ v0 = p0 ∧ v1 = p1)) := by
  unfold normP
  by_cases h1 : u0 < v0 ∨ (u0 = v0 ∧ u1 ≤ v1) <;> by_cases h2 : p0 < q0 ∨ (p0 = q0 ∧ p1 ≤ q1)
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_pos hb1, if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    · intro h; left; omega
    · rintro (h | h) <;> omega
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_pos hb1, if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    · intro h; right; omega
    · rintro (h | h) <;> omega
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_neg (by rw [hb1]; decide), if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    · intro h; right; omega
    · rintro (h | h) <;> omega
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_neg (by rw [hb1]; decide), if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    · intro h; left; omega
    · rintro (h | h) <;> omega
private lemma merge22_m2_fiber_mem (a b c d x0 x1 y0 y1 : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) :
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
    ((normP u0 u1 v0 v1).1.1 = (normP u0 u1 v0 v1).2.1 ∧ (normP u0 u1 v0 v1).1.2 ≤ (normP u0 u1 v0 v1).2.2) := by
  unfold normP
  by_cases h : u0 < v0 ∨ (u0 = v0 ∧ u1 ≤ v1)
  · have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h]
    rw [if_pos hb]; exact h
  · have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    rw [if_neg (by rw [hb]; decide)]; dsimp only; omega
private lemma mem_mkPairs2_iff (P : (Nat × Nat) × (Nat × Nat)) (u v : Nat × Nat)
    (hord : P.1.1 < P.2.1 ∨ (P.1.1 = P.2.1 ∧ P.1.2 ≤ P.2.2)) :
    (u, v) ∈ mkPairs2 P ↔ normP u.1 u.2 v.1 v.2 = P := by
  rcases P with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩; rcases u with ⟨x0, x1⟩; rcases v with ⟨y0, y1⟩
  dsimp only at hord ⊢
  have hnormP : normP a0 a1 b0 b1 = ((a0, a1), (b0, b1)) := by
    unfold normP; have hb : (a0 < b0 || (a0 == b0 && a1 <= b1)) = true := by simp [hord]
    rw [if_pos hb]
  simp only [mkPairs2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact hnormP
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨e1, e2⟩; rcases Prod.mk.inj h2 with ⟨e3, e4⟩
      subst x0; subst x1; subst y0; subst y1
      unfold normP
      by_cases h1 : b0 < a0 ∨ (b0 = a0 ∧ b1 ≤ a1)
      · have e0 : a0 = b0 := by omega
        have e1 : a1 = b1 := by omega
        subst e0; subst e1; simp
      · have hb : (b0 < a0 || (b0 == a0 && b1 <= a1)) = false := by simp; omega
        rw [if_neg (by rw [hb]; decide)]
  · intro h
    unfold normP at h
    split_ifs at h
    · exact Or.inl h
    · rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Or.inr (Prod.ext h2 h1)
private lemma sum_mkPairs2 (F : (Nat × Nat) → (Nat × Nat) → ℝ)
    (hsym : ∀ u v, F u v = F v u) (P : (Nat × Nat) × (Nat × Nat)) :
    ∑ uv ∈ mkPairs2 P, F uv.1 uv.2 = (if P.1 = P.2 then 1 else 2) * F P.1 P.2 := by
  rcases P with ⟨u, v⟩
  by_cases huv : u = v
  · subst huv; simp [mkPairs2]
  · have hne : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    dsimp only [mkPairs2]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, if_neg huv, hsym v u]; ring
private lemma disjoint_mkPairs2 (P Q : (Nat × Nat) × (Nat × Nat))
    (hP : P.1.1 < P.2.1 ∨ (P.1.1 = P.2.1 ∧ P.1.2 ≤ P.2.2))
    (hQ : Q.1.1 < Q.2.1 ∨ (Q.1.1 = Q.2.1 ∧ Q.1.2 ≤ Q.2.2))
    (hne : P ≠ Q) : Disjoint (mkPairs2 P) (mkPairs2 Q) := by
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ hu hv
  rw [mem_mkPairs2_iff P u v hP] at hu; rw [mem_mkPairs2_iff Q u v hQ] at hv
  exact hne (hu.symm.trans hv)
private lemma normP_eq_bounds (m u0 u1 v0 v1 x0 x1 y0 y1 : Nat)
    (h : normP u0 u1 v0 v1 = normP x0 x1 y0 y1)
    (hx : x0 ≤ x1 ∧ x1 < m) (hy : y0 ≤ y1 ∧ y1 < m) :
    u0 ≤ u1 ∧ u1 < m ∧ v0 ≤ v1 ∧ v1 < m := by
  rw [normP_eq_iff] at h; rcases h with h | h <;> omega
private lemma sum_union3_mkPairs2 (F : (Nat × Nat) → (Nat × Nat) → ℝ)
    (hsym : ∀ u v, F u v = F v u)
    (p1 p2 p3 : (Nat × Nat) × (Nat × Nat))
    (hp1o : p1.1.1 < p1.2.1 ∨ (p1.1.1 = p1.2.1 ∧ p1.1.2 ≤ p1.2.2))
    (hp2o : p2.1.1 < p2.2.1 ∨ (p2.1.1 = p2.2.1 ∧ p2.1.2 ≤ p2.2.2))
    (hp3o : p3.1.1 < p3.2.1 ∨ (p3.1.1 = p3.2.1 ∧ p3.1.2 ≤ p3.2.2)) :
    ∑ x ∈ mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3, F x.1 x.2 =
      (if p1.1 = p1.2 then 1 else 2) * F p1.1 p1.2 +
      (if p2 = p1 then 0 else (if p2.1 = p2.2 then 1 else 2) * F p2.1 p2.2) +
      (if p3 = p1 ∨ p3 = p2 then 0 else (if p3.1 = p3.2 then 1 else 2) * F p3.1 p3.2) := by
  by_cases h21 : p2 = p1 <;> by_cases h31 : p3 = p1 <;> by_cases h32 : p3 = p2
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 := by rw [h21, h31]; ext x; simp
    rw [hu, sum_mkPairs2 F hsym]; simp [h21, h31]
  · exact absurd (h31.trans h21.symm) h32
  · exact absurd (h32.trans h21) h31
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p3 := by rw [h21]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  · exact absurd (h32.symm.trans h31) h21
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h31]; ext x; simp; tauto
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h32]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h32]
  · have hd12 := disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)
    have hd13 := disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)
    have hd23 := disjoint_mkPairs2 p2 p3 hp2o hp3o (Ne.symm h32)
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]
    simp [h21, h31, h32]
private lemma sum_m2_pair_regroup_gen (m : Nat) (F : (Nat × Nat) → (Nat × Nat) → ℝ)
    (hsym : ∀ u v, F u v = F v u) :
    (∑ u ∈ (pairsList m).toFinset, ∑ v ∈ (pairsList m).toFinset, F u v) =
    ∑ t ∈ quadsSet m,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let ev (P : (Nat × Nat) × (Nat × Nat)) : ℝ :=
        (if P.1 = P.2 then 1 else 2) * F P.1 P.2
      ev p1 + (if p2 = p1 then 0 else ev p2) + (if p3 = p1 ∨ p3 = p2 then 0 else ev p3) := by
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
    · rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hm⟩
      have hm' := (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd hu1 hv1).mp hm
      tauto
    · intro hor
      have huv_in : u0 ≤ u1 ∧ u1 < m ∧ v0 ≤ v1 ∧ v1 < m := by
        rcases hor with (h | h) | h
        · exact normP_eq_bounds m u0 u1 v0 v1 a b c d h ⟨hab, by omega⟩ ⟨hcd, hdm⟩
        · exact normP_eq_bounds m u0 u1 v0 v1 a c b d h ⟨by omega, by omega⟩ ⟨by omega, hdm⟩
        · exact normP_eq_bounds m u0 u1 v0 v1 a d b c h ⟨by omega, hdm⟩ ⟨hbc, by omega⟩
      refine ⟨⟨⟨huv_in.1, huv_in.2.1⟩, ⟨huv_in.2.2.1, huv_in.2.2.2⟩⟩, ?_⟩
      exact (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd huv_in.1 huv_in.2.2.1).mpr (by tauto)
  rw [hfib_eq]
  exact sum_union3_mkPairs2 F hsym p1 p2 p3 (normP_ord a b c d) (normP_ord a c b d) (normP_ord a d b c)
private lemma normP_ordered_1 (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    normP a b c d = ((a, b), (c, d)) := by
  unfold normP; have hb : (a < c || (a == c && b <= d)) = true := by
    by_cases h : a < c <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_2 (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) :
    normP a c b d = ((a, c), (b, d)) := by
  unfold normP; have hb : (a < b || (a == b && c <= d)) = true := by
    by_cases h : a < b <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_3 (a b c d : Nat) (hab : a ≤ b) :
    normP a d b c = if a = b ∧ c < d then ((b, c), (a, d)) else ((a, d), (b, c)) := by
  unfold normP
  by_cases h : a = b ∧ c < d
  · have hb : (a < b || (a == b && d <= c)) = false := by simp; omega
    rw [if_pos h, if_neg (by rw [hb]; decide)]
  · have hb : (a < b || (a == b && d <= c)) = true := by
      by_cases hlt : a < b <;> simp [hlt]; omega
    rw [if_neg h, if_pos hb]
private lemma multinom_coeff_eq (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
    let w (P : (Nat × Nat) × (Nat × Nat)) : Int :=
      (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
    w p1 + (if p2 = p1 then 0 else w p2) + (if p3 = p1 ∨ p3 = p2 then 0 else w p3) =
      if a = b then
        if b = c then (if c = d then 1 else 4) else (if c = d then 6 else 12)
      else
        if b = c then (if c = d then 4 else 12) else (if c = d then 12 else 24) := by
  dsimp only
  rw [normP_ordered_1 a b c d hab hbc hcd, normP_ordered_2 a b c d hab hcd, normP_ordered_3 a b c d hab]
  by_cases eab : a = b <;> by_cases ebc : b = c <;> by_cases ecd : c = d
  · subst eab; subst ebc; subst ecd; simp
  · subst eab; subst ebc
    have hlt : a < d := by omega
    simp [hlt, ne_of_lt hlt]
  · subst eab; subst ecd
    have hlt : a < c := by omega
    simp [ne_of_lt hlt, ne_of_gt hlt]
  · subst eab
    have h1 : a < c := by omega
    have h2 : c < d := by omega
    have h3 : a < d := by omega
    simp [h2, ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h1]
  · subst ebc; subst ecd
    have h1 : a < b := by omega
    simp [ne_of_lt h1]
  · subst ebc
    have h1 : a < b := by omega
    have h2 : b < d := by omega
    have h3 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  · subst ecd
    have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : a < c := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  · have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : c < d := by omega
    have h4 : a < c := by omega
    have h5 : b < d := by omega
    have h6 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4, ne_of_lt h5, ne_of_lt h6,
      ne_of_gt h2, ne_of_gt h3]
private lemma normP_prod4 (p : Nat → ℝ) (u0 u1 v0 v1 : Nat) :
    p (normP u0 u1 v0 v1).1.1 * p (normP u0 u1 v0 v1).1.2 *
    p (normP u0 u1 v0 v1).2.1 * p (normP u0 u1 v0 v1).2.2 = p u0 * p u1 * p v0 * p v1 := by
  unfold normP; split_ifs <;> ring
private def allRangeBool : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (Nat.add i 1) f
private lemma allRangeBool_iff (k i : Nat) (f : Nat → Bool) :
    allRangeBool k i f = true ↔ ∀ x, i ≤ x → x < i + k → f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Nat.add_eq, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ x h1 h2
      by_cases hxi : x = i
      · subst hxi; exact h0
      · exact hrest x (by omega) (by omega)
    · intro hall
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
private lemma sum_map_range_nat (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
private def getDList {α : Type} : List (List α) → Nat → List α
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDList xs n
private lemma getDList_eq_getD {α : Type} (l : List (List α)) (i : Nat) :
    getDList l i = l.getD i [] := by
  induction l generalizing i with
  | nil => simp [getDList]
  | cons x xs ih => cases i <;> simp [getDList, ih]
private def getPairRow : List (Nat × List Nat) → Nat → Nat × List Nat
  | [], _ => (0, [])
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getPairRow xs n
private lemma getPairRow_eq_getD (l : List (Nat × List Nat)) (i : Nat) :
    getPairRow l i = l.getD i (0, []) := by
  induction l generalizing i with
  | nil => simp [getPairRow]
  | cons x xs ih => cases i <;> simp [getPairRow, ih]
private def forceList {α : Type} (xs : List α) (k : List α → Bool) : Bool :=
  match xs with
  | [] => k []
  | h :: t => k (h :: t)
private lemma forceList_eq {α : Type} (xs : List α) (k : List α → Bool) :
    forceList xs k = k xs := by
  cases xs <;> rfl
private def dotNatAux : List Nat → List Nat → Nat → Nat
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
    t ∈ quadsSet14 ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 < 14 :=
  mem_quadsSet_iff 14 t
private def mkPosTbl (pts : List Nat) : List Nat :=
  (List.range 25).map fun x => pts.idxOf x
private lemma getDNat_mkPosTbl (pts : List Nat) (x : Nat) (hx : x < 25) :
    getDNat (mkPosTbl pts) x = pts.idxOf x := by
  unfold mkPosTbl
  rw [getDNat_eq_getElem _ x (by simp [hx]), List.getElem_map, List.getElem_range]
private def sort4 (i j l m : Nat) : Nat × Nat × Nat × Nat :=
  merge22 (min i j) (max i j) (min l m) (max l m)
private lemma sort4_prod (p : Nat → ℝ) (i j l m : Nat) :
    let t := sort4 i j l m
    p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 = p i * p j * p l * p m := by
  unfold sort4 merge22
  dsimp only
  by_cases hij : i ≤ j <;> by_cases hlm : l ≤ m
  · simp only [min_eq_left hij, max_eq_right hij, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  · have hml : m ≤ l := Nat.le_of_not_le hlm
    simp only [min_eq_left hij, max_eq_right hij, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
  · have hji : j ≤ i := Nat.le_of_not_le hij
    simp only [min_eq_right hji, max_eq_left hji, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  · have hji : j ≤ i := Nat.le_of_not_le hij
    have hml : m ≤ l := Nat.le_of_not_le hlm
    simp only [min_eq_right hji, max_eq_left hji, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
private lemma sort4_mem_quadsSet14 (i j l m : Nat)
    (hi : i < 14) (hj : j < 14) (hl : l < 14) (hm : m < 14) :
    sort4 i j l m ∈ quadsSet14 := by
  rw [mem_quadsSet14_iff]
  unfold sort4 merge22
  split_ifs <;> dsimp only <;> omega
private def u1HitAux (pts pos : List Nat) (u h : Nat) :
    Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat)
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
      (cnt = 0 ∧ ∃ i0, i ≤ i0 ∧ i0 < 14 ∧ pred i0 ∧
        (∀ i1, i ≤ i1 → i1 < 14 → pred i1 → i1 = i0) ∧
        t = sort4 i0
              (getDNat pos (addF2Nat (getDNat pts i0) u))
              (getDNat pos (addF2Nat (getDNat pts i0) h))
              (getDNat pos (addF2Nat (addF2Nat (getDNat pts i0) u) h))) ∨
      (cnt = 1 ∧ res = some t ∧ ∀ i1, i ≤ i1 → i1 < 14 → ¬pred i1) := by
  intro pos pred rem
  induction rem with
  | zero =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    by_cases hc1 : cnt = 1
    · subst hc1; simp only [beq_self_eq_true, ↓reduceIte] at hres
      exact Or.inr ⟨rfl, hres, fun i1 h1 h2 => by omega⟩
    · have hbf : (cnt == 1) = false := beq_false_of_ne hc1
      simp [hbf] at hres
  | succ rem ih =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    dsimp only at hres
    by_cases hp : pred i
    · rcases hp with ⟨hj, hl, hm⟩
      rw [if_pos hj, if_pos hl, if_pos hm] at hres
      by_cases hc0 : cnt = 0
      · subst hc0
        simp only [beq_self_eq_true, ↓reduceIte] at hres
        rcases ih (i + 1) 1 (some (sort4 i _ _ _)) t (by omega) hres with hleft | ⟨_, hreq, hnone⟩
        · omega
        · injection hreq with ht
          refine Or.inl ⟨rfl, i, le_refl _, by omega, ⟨hj, hl, hm⟩, ?_, ht.symm⟩
          intro i1 h1 h2 hp1
          by_cases heq : i1 = i
          · exact heq
          · exfalso; exact hnone i1 (by omega) h2 hp1
      · have hbf : (cnt == 0) = false := beq_false_of_ne hc0
        simp [hbf] at hres
    · have hskip : u1HitAux pts pos u h rem (i + 1) cnt res = some t := by
        by_cases hj : getDNat pos (addF2Nat (getDNat pts i) u) < 14
        · rw [if_pos hj] at hres
          by_cases hl : getDNat pos (addF2Nat (getDNat pts i) h) < 14
          · rw [if_pos hl] at hres
            have hm : ¬(getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 14) := fun h' => hp ⟨hj, hl, h'⟩
            rwa [if_neg hm] at hres
          · rwa [if_neg hl] at hres
        · rwa [if_neg hj] at hres
      rcases ih (i + 1) cnt res t (by omega) hskip with ⟨rfl, i0, hi01, hi02, hp0, huniq, ht⟩ | ⟨rfl, hreq, hnone⟩
      · refine Or.inl ⟨rfl, i0, by omega, hi02, hp0, ?_, ht⟩
        intro i1 h1 h2 hp1
        by_cases heq : i1 = i
        · subst heq; exact absurd hp1 hp
        · exact huniq i1 (by omega) h2 hp1
      · refine Or.inr ⟨rfl, hreq, fun i1 h1 h2 hp1 => ?_⟩
        by_cases heq : i1 = i
        · subst heq; exact hp hp1
        · exact hnone i1 (by omega) h2 hp1
private lemma idxOf_lt_iff_mem (pts : List Nat) (hlen : pts.length = 14) (x : Nat) :
    pts.idxOf x < 14 ↔ x ∈ pts := by
  rw [← hlen]; exact List.idxOf_lt_length_iff
private lemma getDNat_idxOf (pts : List Nat) (x : Nat) (hx : x ∈ pts) :
    getDNat pts (pts.idxOf x) = x := by
  have hlt : pts.idxOf x < pts.length := List.idxOf_lt_length_iff.mpr hx
  rw [getDNat_eq_getElem pts _ hlt, List.getElem_idxOf]
private lemma u1Hit_le_ac_sq (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0)
    (u h : Nat) (hu : u < 25) (hh : h < 25) :
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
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
    · let uF := f2OfNat u; let hF := f2OfNat h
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
        · intro x _ hne
          by_cases hxS : x ∈ setOfPts pts
          · by_cases hxuS : x + uF ∈ setOfPts pts
            · by_cases hxhS : x + hF ∈ setOfPts pts
              · by_cases hxuhS : x + hF + uF ∈ setOfPts pts
                · exfalso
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
                · simp [gShift, hsupp _ hxuhS]
              · simp [gShift, hsupp _ hxhS]
            · simp [gShift, hsupp _ hxuS]
          · simp [gShift, hsupp _ hxS]
        · intro hx0; exact absurd (Finset.mem_univ x0) hx0
      have hnorm : ‖ac (gShift ψ uF) hF‖ ^ 2 =
          ‖ψ (x0 + hF + uF)‖ ^ 2 * ‖ψ (x0 + hF)‖ ^ 2 * ‖ψ (x0 + uF)‖ ^ 2 * ‖ψ x0‖ ^ 2 := by
        rw [hac_eq]; unfold gShift; simp only [norm_mul, norm_star]; ring
      have hadd_f2 : ∀ a b : Nat, a < 25 → b < 25 → f2OfNat (addF2Nat a b) = f2OfNat a + f2OfNat b := fun a b ha hb => by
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
    · omega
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
private def evalU1N (b c d : Nat) : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (b', c', d', w) :: rest =>
    Nat.add (if Nat.beq b' b && Nat.beq c' c && Nat.beq d' d then w else 0) (evalU1N b c d rest)
private def evalU1HitsNat (a b c d : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (a', b', c', d', w) :: rest =>
    (if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then w else 0) + evalU1HitsNat a b c d rest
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
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte, evalU1N, Nat.add_eq, ih]
      congr 1
      by_cases e2 : b' = b <;> by_cases e3 : c' = c <;> by_cases e4 : d' = d <;> simp [e2, e3, e4]
    · have hbf : (a' == a) = false := beq_false_of_ne ha
      simp only [hbf, ha, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
      exact ih
private lemma evalU1HitsNat_filterMap_dh (pts pos : List Nat) (u w a b c d : Nat) (l : List Nat) :
    evalU1HitsNat a b c d (l.filterMap fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => some (a', b', c', d', w)
      | none => none) =
    (l.map fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then w else 0
      | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons dh rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases u1Hit pts pos u (dh + 1) with
    | none => simp [ih]
    | some q => rcases q with ⟨a', b', c', d'⟩; simp [evalU1HitsNat, ih]
private lemma evalU1HitsNat_flatMap_k (pts pos : List Nat) (wf : Nat → Nat) (M a b c d : Nat) (ks : List Nat) :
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
        | some (a', b', c', d') => if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then wf k else 0
        | none => 0).sum := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.flatMap_cons, evalU1HitsNat_append, ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases hw : wf k = 0
    · have hbt : (wf k == 0) = true := beq_iff_eq.mpr hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_pos hbt]; simp only [evalU1HitsNat]; symm
      exact Finset.sum_eq_zero fun dh _ => by cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) <;> simp [hw]
    · have hbf : (wf k == 0) = false := beq_false_of_ne hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_neg (by rw [hbf]; decide), evalU1HitsNat_filterMap_dh, sum_map_range_nat]
private lemma evalU1N_mkU1BucketsNat (pts pos a4 : List Nat) (a b c d : Nat) (ha : a < 14) :
    evalU1N b c d (getDList (mkU1BucketsNat pts pos a4) a) =
      ∑ k ∈ Finset.range 12,
        ∑ dh ∈ Finset.range 24,
          let w : Nat := 5000 * (4 - getDNat a4 k)
          match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
          | some (a', b', c', d') => if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then w else 0
          | none => 0 := by
  rw [getDList_eq_getD]; unfold mkU1BucketsNat
  have ha' : a < ((List.range 14).map fun a => (mkU1HitsNat pts pos a4).filterMap fun e =>
      if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none).length := by simp [ha]
  rw [List.getD_eq_getElem _ _ ha', List.getElem_map, List.getElem_range,
    evalU1N_filterMap, mkU1HitsNat,
    evalU1HitsNat_flatMap_k pts pos (fun k => 5000 * (4 - getDNat a4 k)) 24, sum_map_range_nat]
private lemma sum_U1_reg (pts a4 : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (ha4 : ∀ k < 12, getDNat a4 k ≤ 4)
    (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let pos := mkPosTbl pts
    let bks := mkU1BucketsNat pts pos a4
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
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
      have h4le : getDNat a4 k ≤ 4 := ha4 k hk12
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun dh _ => ?_
      cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
      | none => simp
      | some q =>
        rcases q with ⟨a', b', c', d'⟩
        by_cases heq : a' = a ∧ b' = b ∧ c' = c ∧ d' = d
        · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h4le]
        · have hne : (a', b', c', d') ≠ (a, b, c, d) := fun h => by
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
        · exact sort4_mem_quadsSet14 _ _ _ _ hi0 hj hl hm
        · omega
      rcases q with ⟨a, b, c, d⟩
      rw [Finset.sum_eq_single (a, b, c, d)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hq_mem hn
  rw [hrew]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk12 := Finset.mem_range.mp hk
  have hw_nn : 0 ≤ (5000 * (4 - (getDNat a4 k : ℝ))) := by
    have : (getDNat a4 k : ℝ) ≤ 4 := by exact_mod_cast ha4 k hk12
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
    · have hlt25 : dh + 1 < 25 := by have := Finset.mem_range.mp hdh; omega
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
      have := congrArg natOfF2 h0
      rw [natOfF2_f2OfNat _ hlt25, show natOfF2 0 = 0 by decide] at this; omega
    · have ha' : a + 1 < 25 := by have := Finset.mem_range.mp ha; omega
      have hb' : b + 1 < 25 := by have := Finset.mem_range.mp hb; omega
      have := congrArg natOfF2 h
      rw [natOfF2_f2OfNat _ ha', natOfF2_f2OfNat _ hb'] at this; omega
    · have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
      have hv25 := natOfF2_lt v
      exact Finset.mem_range.mpr (by omega)
    · have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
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
    (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0)
    (k : Nat) (hk : k < 12) :
    (autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
        if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts j))‖ ^ 2 else 0) ∧
    (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
        if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          (‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) ^ 2 * (‖ψ (f2OfNat (getDNat pts j))‖ ^ 2) ^ 2 else 0) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let u := f2OfNat (getDNat halfShiftsNat k)
  have hu_ne : u ≠ 0 := (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ 0) ⟨k, hk⟩
  have h2u_ne : u ≠ -u :=
    (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ -(f2OfNat (getDNat halfShiftsNat c.val))) ⟨k, hk⟩
  have hgen : ∀ (f : F2 → ℝ), (∀ x : F2, x ∉ setOfPts pts → f x = 0) →
      (∑ x : F2, f (x + u) * f x) =
        ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
    intro f hf
    let E := setOfPts pts
    have h1 : (∑ x : F2, f (x + u) * f x) = ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by
      have hsub : ∑ x : F2, f (x + u) * f x = ∑ x ∈ E, f (x + u) * f x := by
        symm; exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hf x hx]
      rw [hsub]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxu : x + u ∈ E
      · rw [Finset.sum_eq_single (x + u)]
        · simp
        · intro y _ hy; rw [if_neg hy]
        · intro hn; exact absurd hxu hn
      · rw [hf _ hxu, zero_mul]; symm
        exact Finset.sum_eq_zero fun y hy => by rw [if_neg (fun heq => hxu (by rw [← heq]; exact hy))]
    have h2 : 2 * (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
        ∑ x ∈ E, ∑ y ∈ E, if y = x + u ∨ x = y + u then f x * f y else 0 := by
      have hswap : (∑ x ∈ E, ∑ y ∈ E, if x = y + u then f x * f y else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by rw [Finset.sum_comm]
      have hcomm : (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f x * f y else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hdisj : ∀ x y : F2, (if y = x + u ∨ x = y + u then f x * f y else 0) =
          (if y = x + u then f x * f y else 0) + (if x = y + u then f x * f y else 0) := by
        intro x y
        by_cases h1' : y = x + u <;> by_cases h2' : x = y + u
        · exfalso; apply h2u_ne
          have : u + u = 0 := by have := congrArg (· - x) h2'; rw [h1'] at this; simpa [add_assoc] using this.symm
          exact eq_neg_of_add_eq_zero_left this
        · rw [if_pos (Or.inl h1'), if_pos h1', if_neg h2', add_zero]
        · rw [if_pos (Or.inr h2'), if_neg h1', if_pos h2', zero_add]
        · simp only [h1', h2', or_self, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hdisj x y]
      simp_rw [Finset.sum_add_distrib, hswap, hcomm]; ring
    have h3 : (∑ x ∈ E, ∑ y ∈ E, if y = x + u ∨ x = y + u then f x * f y else 0) =
        2 * ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
      dsimp only [E]; rw [sum_setOfPts pts hnd hlt]; simp_rw [sum_setOfPts pts hnd hlt, hlen]
      have hiff : ∀ i ∈ Finset.range 14, ∀ j ∈ Finset.range 14,
          (if f2OfNat (getDNat pts j) = f2OfNat (getDNat pts i) + u ∨
              f2OfNat (getDNat pts i) = f2OfNat (getDNat pts j) + u
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          (if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) +
          (if j < i ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) := by
        intro i hi j hj
        have hi14 := Finset.mem_range.mp hi; have hj14 := Finset.mem_range.mp hj
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by omega))
        by_cases hij : i = j
        · subst hij
          have hno : ¬(f2OfNat (getDNat pts i) = f2OfNat (getDNat pts i) + u) := fun h =>
            hu_ne (by have := congrArg (· - f2OfNat (getDNat pts i)) h; simpa using this.symm)
          simp [hno]
        · have hneF : f2OfNat (getDNat pts i) ≠ f2OfNat (getDNat pts j) := fun heq => by
            have := congrArg natOfF2 heq
            rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj, getDNat_eq_getElem pts i (by omega),
              getDNat_eq_getElem pts j (by omega)] at this
            exact hij ((List.Nodup.getElem_inj_iff hnd).mp this)
          have hsp := hshiftOfDiff_spec (f2OfNat (getDNat pts i)) (f2OfNat (getDNat pts j)) hneF k hk
          rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj] at hsp
          rcases lt_trichotomy i j with hlt' | rfl | hgt'
          · rw [if_neg (by omega : ¬(j < i ∧ _)), add_zero]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            · rw [if_pos (hsp.mp hsh), if_pos ⟨hlt', hsh⟩]
            · rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
          · exact absurd rfl hij
          · rw [if_neg (by omega : ¬(i < j ∧ _)), zero_add]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            · rw [if_pos (hsp.mp hsh), if_pos ⟨hgt', hsh⟩]
            · rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hiff i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hsw2 : (∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if j < i ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by have := Finset.mem_range.mp hi; omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by have := Finset.mem_range.mp hj; omega))
        rw [hshiftOfDiff_symm _ _ hlj hli]; split_ifs <;> ring
      rw [hsw2]; ring
    linarith
  refine ⟨?_, ?_⟩
  · exact hgen (fun x => ‖ψ x‖ ^ 2) fun x hx => by simp [hsupp x hx]
  · have hB : Bval (gShift ψ u) = ∑ x : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      unfold Bval gShift; refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]; ring
    rw [hB]; exact hgen (fun x => (‖ψ x‖ ^ 2) ^ 2) fun x hx => by simp [hsupp x hx]
private lemma pow4_sum_eq_quadsSet14 (p : Nat → ℝ) :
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
    have hset : (pairsList 14).toFinset = (Finset.range 14 ×ˢ Finset.range 14).filter fun u : Nat × Nat => u.1 ≤ u.2 := by
      ext u; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsp : ∀ i ∈ Finset.range 14, ∀ j ∈ Finset.range 14,
        p i * p j = (if i = j then p i * p j else 0) + (if i < j then p i * p j else 0) + (if j < i then p i * p j else 0) := by
      intro i _ j _; rcases lt_trichotomy i j with h | rfl | h
      · simp [h, ne_of_lt h, not_lt_of_gt h]
      · simp
      · simp [h, ne_of_gt h, not_lt_of_gt h]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]; simp_rw [Finset.sum_add_distrib]
    have hsw : (∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14, if j < i then p i * p j else 0) =
        ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14, if i < j then p i * p j else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [le_of_lt h, ne_of_lt h, h]; ring
    · simp
    · simp [not_le_of_gt h, ne_of_gt h, not_lt_of_gt h]
  have h4 : (∑ i ∈ Finset.range 14, p i) ^ 4 = ((∑ i ∈ Finset.range 14, p i) ^ 2) ^ 2 := by ring
  rw [h4, hsq, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [sum_m2_pair_regroup_gen 14 (fun u v => ((if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2)) *
      ((if v.1 = v.2 then (1 : ℝ) else 2) * (p v.1 * p v.2))) (fun u v => by ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet14_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let w : (Nat × Nat) × (Nat × Nat) → Int := fun P =>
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
      (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0 else w (normP a d b c)) : Int) : ℝ) =
      ((if Nat.beq a b then if Nat.beq b c then if Nat.beq c d then 1 else 4 else if Nat.beq c d then 6 else 12
        else if Nat.beq b c then if Nat.beq c d then 4 else 12 else if Nat.beq c d then 12 else 24 : Nat) : ℝ) := by
    rw [hmc]
    by_cases e1 : a = b <;> by_cases e2 : b = c <;> by_cases e3 : c = d <;> simp [e1, e2, e3]
  dsimp only; rw [← hc_real, hw_term a b c d]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h31 : normP a d b c = normP a b c d <;>
    by_cases h32 : normP a d b c = normP a c b d
  · simp [h21, h31]
  · exact absurd (h31.trans h21.symm) h32
  · exact absurd (h32.trans h21) h31
  · rw [hw_term a d b c]; simp only [h21, h31, or_self, ↓reduceIte, add_zero]; push_cast; ring
  · exact absurd (h32.symm.trans h31) h21
  · rw [hw_term a c b d]; simp only [h21, h31, true_or, ↓reduceIte, add_zero]; push_cast; ring
  · rw [hw_term a c b d]; simp only [h21, h32, or_true, ↓reduceIte, add_zero]; push_cast; ring
  · rw [hw_term a c b d, hw_term a d b c]; simp only [h21, h31, h32, or_self, ↓reduceIte]; push_cast; ring
private lemma ordered_pairings_sum {α : Type} [AddCommMonoid α]
    (F : (Nat × Nat) → (Nat × Nat) → α)
    (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
    (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
    (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
    (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) +
      (if b = c then 0 else if a = b ∧ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) +
      (if a = b ∨ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
  have hp1 : normP a b c d = ((a, b), (c, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have hp2 : normP a c b d = ((a, c), (b, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have h1_diag : ((a, b) = (c, d)) ↔ a = d := by simp; omega
  have h21_iff : normP a c b d = normP a b c d ↔ b = c := by rw [hp1, hp2]; simp; omega
  have h2_diag : ((a, c) = (b, d)) ↔ a = b ∧ c = d := by simp
  have h3_dup : (normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d) ↔ a = b ∨ c = d := by
    rw [normP_eq_iff, normP_eq_iff]; omega
  have ht1_eq : (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) =
      (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) := by
    rw [hp1]; simp only [h1_diag]
  have ht2_eq : (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) =
      (if b = c then 0 else if a = b ∧ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) := by
    by_cases h : b = c
    · rw [if_pos (h21_iff.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (h21_iff.mp hc)), if_neg h, hp2]; simp only [h2_diag]
  have ht3_eq : (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
      (if a = b ∨ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
    by_cases h : a = b ∨ c = d
    · rw [if_pos (h3_dup.mpr h), if_pos h]
    · have hab' : a < b := by omega
      have hp3 : normP a d b c = ((a, d), (b, c)) := by unfold normP; rw [if_pos (by simp; omega)]
      have hne3 : (a, d) ≠ (b, c) := by intro heq; have := (Prod.mk.inj heq).1; omega
      rw [if_neg (fun hc => h (h3_dup.mp hc)), if_neg h, hp3, if_neg hne3]
  rw [ht1_eq, ht2_eq, ht3_eq]
private lemma sos105_Ak2_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (wK : List Nat) (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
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
  have hP14 : P14 = (Finset.range 14 ×ˢ Finset.range 14).filter fun u : Nat × Nat => u.1 ≤ u.2 := by
    ext u; simp only [P14, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hsh_get : ∀ i j, getDNat (getDList shTbl i) j = (shTbl.getD i []).getD j 0 := fun i j => by
    rw [getDList_eq_getD, getDNat_eq_getD]
  have hAk_P14 : ∀ k < 12, autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ u ∈ P14, if u.1 ≠ u.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = k then p u.1 * p u.2 else 0 := by
    intro k hk
    rw [(autocorr_and_Bval_on_pts14 pts hvalid hlen ψ hsupp k hk).1, hP14, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi14 := Finset.mem_range.mp hi; have hj14 := Finset.mem_range.mp hj
    dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · by_cases h4 : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
      · simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4, p]
      · simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4]
    · simp
    · simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  have hstep : ∀ k ∈ Finset.range 12,
      (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 =
      ∑ u ∈ P14, ∑ v ∈ P14,
        if u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = k ∧ (shTbl.getD v.1 []).getD v.2 0 = k
        then (getDNat wK k : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) else 0 := by
    intro k hk
    rw [hAk_P14 k (Finset.mem_range.mp hk), sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u.1 ≠ u.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = k <;>
      by_cases hv : v.1 ≠ v.2 ∧ (shTbl.getD v.1 []).getD v.2 0 = k
    · rw [if_pos hu, if_pos hv, if_pos ⟨hu.1, hv.1, hu.2, hv.2⟩]; ring
    · rw [if_pos hu, if_neg hv, mul_zero, mul_zero, if_neg (fun hc => hv ⟨hc.2.1, hc.2.2.2⟩)]
    · rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
    · rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
  have hAk2_sum :
      (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
      ∑ u ∈ P14, ∑ v ∈ P14,
        (if u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
         then (getDNat wK ((shTbl.getD u.1 []).getD u.2 0) : ℝ) else 0) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu14 : u.1 < 14 ∧ u.2 < 14 := by simp only [P14, List.mem_toFinset, mem_pairsList_iff] at hu; omega
    have hsh_lt : (shTbl.getD u.1 []).getD u.2 0 < 12 := by
      dsimp only [shTbl]; rw [getSh_mkShTbl pts u.1 u.2 (by omega) (by omega)]; exact hshiftOfDiff_lt _
    rw [Finset.sum_eq_single ((shTbl.getD u.1 []).getD u.2 0)]
    · by_cases hc : u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
      · rw [if_pos ⟨hc.1, hc.2.1, rfl, hc.2.2.symm⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.symm⟩), if_neg hc, zero_mul]
    · intro k _ hkne; rw [if_neg (fun h => hkne h.2.2.1.symm)]
    · intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
  rw [hAk2_sum, sum_m2_pair_regroup_gen 14 _ (fun u v => by
    by_cases h1 : u.1 = u.2 <;> by_cases h2 : v.1 = v.2 <;>
      by_cases h3 : (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · rw [h3]; simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
    · rw [if_neg (fun hc => h3 hc.2.2), if_neg (fun hc => h3 hc.2.2.symm)]; ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet14_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let F : (Nat × Nat) → (Nat × Nat) → Nat := fun u v =>
    if u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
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
        ((if P.1.1 ≠ P.1.2 ∧ P.2.1 ≠ P.2.2 ∧ (shTbl.getD P.1.1 []).getD P.1.2 0 = (shTbl.getD P.2.1 []).getD P.2.2 0
          then (getDNat wK ((shTbl.getD P.1.1 []).getD P.1.2 0) : ℝ) else 0) *
          (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
      ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Nat) : ℝ) *
        (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
    intro ⟨u, v⟩; dsimp only [F]
    by_cases h1 : u = v <;> by_cases h2 : u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    · rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; ring
    · rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
    · rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; push_cast; ring
    · rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
  dsimp only at hord ⊢
  rw [hcoef (normP a b c d), normP_prod4 p a b c d]
  have hrhs :
      ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
         else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
        (if normP a c b d = normP a b c d then 0
         else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
         else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
        (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0
         else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
         else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Nat) =
      Nat.add (Nat.add (pairGRow (getDList shTbl a) (getDList shTbl c) wK (if Nat.beq a d then 1 else 2) a b c d)
        (if Nat.beq b c then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d))
        (if Nat.beq a b || Nat.beq c d then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK 2 a d b c) := by
    rw [hord, hpair_eq, hpair_eq, hpair_eq]
    simp only [Nat.add_eq, natBeq_eq_beq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    split_ifs <;> omega
  rw [← hrhs]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d
  · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
  · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
  · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
private lemma sos105_Diag_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 14)
    (bK : List Nat) (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    10000 * P4 ψ + ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
    ∑ t ∈ quadsSet14,
      ((if Nat.beq t.1 t.2.2.2 then 10000
        else if Nat.beq t.1 t.2.1 && Nat.beq t.2.2.1 t.2.2.2 then getDNat bK (getDNat (getDList shTbl t.1) t.2.2.1)
        else 0 : Nat) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  intro shTbl p
  have hP4_q : 10000 * P4 ψ =
      ∑ t ∈ quadsSet14, (if t.1 = t.2.1 ∧ t.2.1 = t.2.2.1 ∧ t.2.2.1 = t.2.2.2 then (10000 : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0) := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 4 = P4 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen, Finset.mul_sum]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun i hi => ⟨(i, i, i, i), ?_, rfl⟩) (fun t ht => ?_)
    · simp only [Finset.mem_filter, mem_quadsSet14_iff, Finset.mem_range] at ht ⊢; omega
    · simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; dsimp only at h ht1 ht2; subst h; simp_all
    · simp only [Finset.mem_range] at hi; simp only [Finset.mem_filter, mem_quadsSet14_iff]
      exact ⟨⟨le_refl i, le_refl i, le_refl i, hi⟩, trivial, trivial, trivial⟩
    · simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, e2, e3⟩; rw [← e3, ← e2, ← e1]; dsimp only [p]; ring
  have hBk_q : ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ t ∈ quadsSet14,
        if t.1 = t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 = t.2.2.2 then
          (getDNat bK ((shTbl.getD t.1 []).getD t.2.2.1 0) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0 := by
    have h1 : (∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) =
        ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
          if i < j then (getDNat bK ((shTbl.getD i []).getD j 0) : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
      have hk_e : ∀ k ∈ Finset.range 12,
          (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
          ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
            if i < j ∧ (shTbl.getD i []).getD j 0 = k then (getDNat bK k : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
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
      · by_cases hij : i < j <;> simp [hij]
      · intro k _ hkne; rw [if_neg (fun h => hkne h.2.symm)]
      · intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
    rw [h1, ← Finset.sum_product', ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2.1)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun ij hij => ⟨(ij.1, ij.1, ij.2, ij.2), ?_, rfl⟩) (fun t ht => ?_)
    · simp only [Finset.mem_filter, mem_quadsSet14_iff, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
    · simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp_all
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rw [mem_quadsSet14_iff]; exact ⟨⟨le_refl ij.1, le_of_lt hij.2, le_refl ij.2, hij.1.2⟩, trivial, hij.2, trivial⟩
    · simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, _, e3⟩; rw [← e1, ← e3]; ring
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
private lemma sos105_Q_nonneg_and_reg (L : List (List (Nat × List Nat))) (R H : Nat) (p : Nat → ℝ) :
    0 ≤ ∑ t ∈ quadsSet14,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b ∨ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
  let P14 := (pairsList 14).toFinset
  have hQ_nn : 0 ≤ ∑ u ∈ P14, ∑ v ∈ P14,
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
        let q2 : Int := if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b ∨ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
    rw [sum_m2_pair_regroup_gen 14 _ (fun u v => by rw [signedDot_comm]; ring)]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet14_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
    let F : (Nat × Nat) → (Nat × Nat) → Int := fun u v => signedDot L R H u.1 u.2 v.1 v.2
    have hord := ordered_pairings_sum F a b c d hab hbc hcd
    have hcoef : ∀ P : (Nat × Nat) × (Nat × Nat),
        (if P.1 = P.2 then (1 : ℝ) else 2) * (((F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
        ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
      intro ⟨u, v⟩; by_cases h1 : u = v <;> (simp [h1]; try ring)
    dsimp only at hord ⊢
    change (if (normP a b c d).1 = (normP a b c d).2 then (1 : ℝ) else 2) * (((F (normP a b c d).1 (normP a b c d).2 : Int) : ℝ) * (p (normP a b c d).1.1 * p (normP a b c d).1.2 * p (normP a b c d).2.1 * p (normP a b c d).2.2)) +
      (if normP a c b d = normP a b c d then 0 else (if (normP a c b d).1 = (normP a c b d).2 then (1 : ℝ) else 2) * (((F (normP a c b d).1 (normP a c b d).2 : Int) : ℝ) * (p (normP a c b d).1.1 * p (normP a c b d).1.2 * p (normP a c b d).2.1 * p (normP a c b d).2.2))) +
      (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0 else (if (normP a d b c).1 = (normP a d b c).2 then (1 : ℝ) else 2) * (((F (normP a d b c).1 (normP a d b c).2 : Int) : ℝ) * (p (normP a d b c).1.1 * p (normP a d b c).1.2 * p (normP a d b c).2.1 * p (normP a d b c).2.2))) = _
    rw [hcoef (normP a b c d), normP_prod4 p a b c d]
    have hrhs :
        ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
           else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
          (if normP a c b d = normP a b c d then 0
           else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
           else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
          (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0
           else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
           else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Int) =
        ((if a = d then 1 else 2) * signedDot L R H a b c d +
          (if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * signedDot L R H a c b d) +
          (if a = b ∨ c = d then 0 else 2 * signedDot L R H a d b c)) := by
      rw [hord]
      by_cases ead : a = d <;> by_cases ebc : b = c <;> by_cases eab : a = b <;> by_cases ecd : c = d <;>
        simp [ead, ebc, eab, ecd, F] <;> omega
    rw [← hrhs]
    by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d
    · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
    · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
    · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
    · simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  rwa [← hQ_reg]
private lemma sos105D_spec (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (L : List (List (Nat × List Nat))) (S2 H R a b c d : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd14 : d < 14)
    (hL : ∀ x0 < 14, ∀ x1, x0 ≤ x1 → x1 < 14 →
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
    let q2 : Int := if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * signedDot L R H a c b d
    let q3 : Int := if a = b ∨ c = d then 0 else 2 * signedDot L R H a d b c
    10000 * (q1 + q2 + q3) ≤ (S2 : Int) * (((g1 + g2 + g3 + gDiag + gU1 : Nat) : Int) - 784 * (multinom : Int)) := by
  have hsd : ∀ x0 x1 y0 y1, x0 ≤ x1 → x1 < 14 → y0 ≤ y1 → y1 < 14 →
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
      (if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * signedDot L R H a c b d) +
      (if a = b ∨ c = d then 0 else 2 * signedDot L R H a d b c)) ≤
    (S2 : Int) * ((gPos : Int) - 784 * (multinom : Int))
  simp only [natBeq_eq_beq] at hchk
  by_cases hbc_eq : b = c
  · have hbc_b : (b == c) = true := beq_iff_eq.mpr hbc_eq
    rw [if_pos hbc_b] at hchk
    by_cases h3_eq : a = b ∨ c = d
    · have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) ≤ ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      rw [if_pos hbc_eq, if_pos h3_eq, h1]
      by_cases ead : a = d
      · rw [if_pos (beq_iff_eq.mpr ead)] at hleI; rw [if_pos ead]; push_cast at hleI ⊢; linarith
      · rw [if_neg (by rw [beq_false_of_ne ead]; decide)] at hleI; rw [if_neg ead]; push_cast at hleI ⊢; linarith
    · have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) ≤ ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_pos hbc_eq, if_neg h3_eq, if_neg hne_ad, h1, h3]
      push_cast at hleI ⊢; linarith
  · have hbc_b : (b == c) = false := beq_false_of_ne hbc_eq
    rw [if_neg (by rw [hbc_b]; decide)] at hchk
    by_cases h3_eq : a = b ∨ c = d
    · have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) ≤ ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_neg hbc_eq, if_pos h3_eq, if_neg hne_ad, h1, h2]
      by_cases eab : a = b ∧ c = d
      · have h12b : (a == b && c == d) = true := by simp [eab.1, eab.2]
        rw [if_pos h12b] at hleI; rw [if_pos eab]; push_cast at hleI ⊢; linarith
      · have h12b : (a == b && c == d) = false := by
          by_cases e1 : a = b
          · have e2 : c ≠ d := fun h => eab ⟨e1, h⟩; simp [e1, beq_false_of_ne e2]
          · simp [beq_false_of_ne e1]
        rw [if_neg (by rw [h12b]; decide)] at hleI; rw [if_neg eab]; push_cast at hleI ⊢; linarith
    · have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) ≤ ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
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
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0)
    (hshift : ∀ k < 12, getDNat a4 k > 0 →
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat p1000 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  simp only [s105Meta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvalid, hlen⟩, hS_pos⟩, ha4_len⟩, ha4_le⟩, hSh⟩, hWK⟩, hBK⟩, hU1⟩, hLlen⟩, hLrows⟩
  subst hSh; subst hU1
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  have ha4_bound : ∀ k < 12, getDNat a4 k ≤ 4 := fun k hk => by
    have hk' : k < a4.length := by omega
    rw [getDNat_eq_getElem a4 k hk']; exact ha4_le a4[k] (List.getElem_mem hk')
  have hWK_at : ∀ k < 12, getDNat wK k = 40000 + 5 * getDNat a4 k * getDNat p1000 k := fun k hk => by
    rw [hWK, getDNat_eq_getElem _ k (by simp [hk]), List.getElem_map, List.getElem_range]
  have hBK_at : ∀ k < 12, getDNat bK k = 20000 - 1250 * getDNat a4 k := fun k hk => by
    rw [hBK, getDNat_eq_getElem _ k (by simp [hk]), List.getElem_map, List.getElem_range]
  have hL_ok : ∀ x0 < 14, ∀ x1, x0 ≤ x1 → x1 < 14 →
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
  let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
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
      have h1250 : 1250 * getDNat a4 k ≤ 20000 := by omega
      rw [hBK_at k hk12, hWK_at k hk12, Nat.cast_sub h1250]; push_cast
      by_cases ha0 : getDNat a4 k = 0
      · rw [ha0]; push_cast; linarith
      · have hpos : getDNat a4 k > 0 := by omega
        have hsh := hshift k hk12 hpos
        have ha_nn : (0 : ℝ) ≤ (getDNat a4 k : ℝ) := Nat.cast_nonneg _
        nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_k
    dsimp only [u1Bks, pos, p] at hU1_le ⊢
    linarith
  have hQ_nn := sos105_Q_nonneg_and_reg L R H p
  have hall_d : ∀ a < 14, ∀ b, a ≤ b → b < 14 → ∀ c, b ≤ c → c < 14 → ∀ d, c ≤ d → d < 14 →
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
      · exact (allRangeBool_iff 2 0 _).mp h0 a (Nat.zero_le _) hlt2
      · by_cases hlt5 : a < 5
        · exact (allRangeBool_iff 3 2 _).mp h1 a (by omega) hlt5
        · exact (allRangeBool_iff 9 5 _).mp h2 a (by omega) (by omega)
    simp only [forceList_eq, Nat.sub_eq] at ha_ok
    have hb_ok := (allRangeBool_iff (14 - a) a _).mp ha_ok b hab (by omega)
    have hc_ok := (allRangeBool_iff (14 - b) b _).mp hb_ok c hbc (by omega)
    exact (allRangeBool_iff (14 - c) c _).mp hc_ok d hcd (by omega)
  have hterm_le :
      10000 * (∑ t ∈ quadsSet14,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b ∨ c = d then 0 else 2 * signedDot L R H a d b c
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
    have hreal : ((_ : Int) : ℝ) ≤ ((_ : Int) : ℝ) := Int.cast_le.mpr hint
    have hp4_nn : 0 ≤ p a * p b * p c * p d := by dsimp only [p]; positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hp4_nn
    dsimp only [shTbl, u1Bks, pos] at hmul ⊢
    simp only [Nat.add_eq] at hmul ⊢
    push_cast at hmul ⊢; linarith
  have hS2_pos : (0 : ℝ) < ((S * S : Nat) : ℝ) := by positivity
  have h10Q_nn : 0 ≤ 10000 * (∑ t ∈ quadsSet14,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b ∧ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b ∨ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) := by linarith
  have hG_nn : 0 ≤ 10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet14, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 14, p i) ^ 4 :=
    nonneg_of_mul_nonneg_right (le_trans h10Q_nn hterm_le) hS2_pos
  linarith
private abbrev Row5 := Bool × Bool × Bool × Bool × Bool
private abbrev Grid5 := Row5 × Row5 × Row5 × Row5 × Row5
private def pop5 : Bool → Bool → Bool → Bool → Bool → Nat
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
private def rowRot (r : Row5) : Nat → Row5
  | 0 => r
  | 1 => (r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1)
  | 2 => (r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1, r.2.1)
  | 3 => (r.2.2.2.1, r.2.2.2.2, r.1, r.2.1, r.2.2.1)
  | _ => (r.2.2.2.2, r.1, r.2.1, r.2.2.1, r.2.2.2.1)
private def gridRotRows (G : Grid5) : Nat → Grid5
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
private def dirCounts (G : Grid5) : Nat → Counts5
  | 0 => rowCounts G
  | 1 => colCounts G
  | 2 => colCounts (G.1, rowRot G.2.1 4, rowRot G.2.2.1 3, rowRot G.2.2.2.1 2, rowRot G.2.2.2.2 1)
  | 3 => colCounts (G.1, rowRot G.2.1 3, rowRot G.2.2.1 1, rowRot G.2.2.2.1 4, rowRot G.2.2.2.2 2)
  | 4 => colCounts (G.1, rowRot G.2.1 2, rowRot G.2.2.1 4, rowRot G.2.2.2.1 1, rowRot G.2.2.2.2 3)
  | _ => colCounts (G.1, rowRot G.2.1 1, rowRot G.2.2.1 2, rowRot G.2.2.2.1 3, rowRot G.2.2.2.2 4)
private def nz5 (c : Counts5) : Nat := pop5 (c.1 > 0) (c.2.1 > 0) (c.2.2.1 > 0) (c.2.2.2.1 > 0) (c.2.2.2.2 > 0)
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
private def rowGet (r : Row5) : Nat → Bool
  | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2.1 | _ => r.2.2.2.2
private def gridGet (G : Grid5) (x y : Nat) : Bool :=
  match x with
  | 0 => rowGet G.1 y | 1 => rowGet G.2.1 y | 2 => rowGet G.2.2.1 y
  | 3 => rowGet G.2.2.2.1 y | _ => rowGet G.2.2.2.2 y
private def rowSet (r : Row5) : Nat → Row5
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
private def row0 : Row5 := (true, false, false, false, false)
private def gridOfPts (pts : List Nat) : Grid5 := pts.foldl gridSet gridEmpty
private def runList {α : Type} (f : α → List Nat → Option (List Nat)) : List α → List Nat → Option (List Nat)
  | [], ws => some ws
  | x :: xs, ws => match f x ws with | none => none | some ws' => runList f xs ws'
private def rowFull : Row5 := (true, true, true, true, true)
private def basePar55A : Grid5 := (rowFull, rowFull, row0, row0, rowEmpty)
private def basePar55B : Grid5 := (rowFull, rowFull, row0, rowEmpty, row0)
private def poolA : List Nat := [11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24]
private def poolB : List Nat := [11, 12, 13, 14, 21, 22, 23, 24]
private def rowOfMask (m : Nat) : Row5 :=
  (m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1, m / 16 % 2 == 1)
private def gridOfMask (m : Nat) : Grid5 :=
  (rowOfMask m, rowOfMask (m / 32), rowOfMask (m / 1024), rowOfMask (m / 32768), rowOfMask (m / 1048576))
private def halfShifts2 : List (Nat × Nat) :=
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)]
private def aP0 : List Nat := [1,2,5,6,7,10,11]
private def aH0 : List (List (List (Nat × Int))) := [[[(6,-108)],[(2,317)],[(4,317)],[(0,280),(17,7)],[(11,63)],[(9,63)],[]],[[(3,317)],[(6,108)],[(7,63),(23,5)],[(4,280),(15,7)],[(0,317),(35,4)],[],[(9,63),(21,5)]],[[(5,317)],[(8,63),(24,5)],[(6,108)],[(2,280),(13,7)],[],[(0,317)],[(11,63),(19,5)]],[[(1,280),(18,7)],[(5,280),(16,7)],[(3,280),(14,7)],[],[(2,280),(13,6),(27,4)],[(4,280),(15,6),(29,4)],[(0,280),(17,6),(25,4)]],[[(12,63)],[(1,317),(36,4)],[],[(3,280),(14,6),(28,4)],[(6,-108)],[(7,63)],[(4,317),(31,4)]],[[(10,63)],[],[(1,317)],[(5,280),(16,6),(30,4)],[(8,63)],[(6,-108)],[(2,317),(33,4)]],[[],[(10,63),(22,5)],[(12,63),(20,5)],[(1,280),(18,6),(26,4)],[(5,317),(32,4)],[(3,317),(34,4)],[(6,108)]]]
private def aG0 : List (List (List (Nat × Int))) := [[[(16,175)],[(22,155)],[(23,155)],[(4,1140),(12,232)],[(1,3065)],[(2,3065)],[(0,3590)],[(17,175)]],[[(4,3064)],[(1,1139),(9,233)],[(25,149)],[(0,3578),(7,293)],[(5,3064)],[(18,175)],[(2,1139),(10,233)],[(0,3578),(7,146),(8,254)]],[[(24,155)],[(6,3064)],[(0,854),(7,35),(8,20),(15,213)],[(5,1140),(13,231)],[(6,1140),(14,231)],[(3,1139),(11,232)],[(19,175)],[(3,3065)]],[[(26,149)],[(20,175)],[(27,149)],[(21,175)]]]
private theorem ok1_0_0 : h1c aP0 13 100 16 8 aH0 aG0 0 15 = true := by decide
private theorem ok1_0_1 : h1c aP0 13 100 16 8 aH0 aG0 15 15 = true := by decide
private theorem ok1_0_2 : h1c aP0 13 100 16 8 aH0 aG0 30 15 = true := by decide
private def aP1 : List Nat := [0,1,2,5,6,7]
private def aH1 : List (List (List (Nat × Int))) := [[[(8,145),(27,5)],[(2,441),(13,13),(21,11)],[(9,130)],[(0,443)],[(6,279),(17,17)],[]],[[(3,441),(14,13),(22,11)],[(8,-135)],[(2,441),(13,17)],[(4,279)],[(0,311),(19,14)],[(6,279)]],[[(10,130)],[(3,441),(14,17)],[(8,145)],[],[(4,279),(15,17)],[(0,443)]],[[(1,443)],[(5,279)],[],[(8,-145),(25,8)],[(2,441),(13,4),(23,11)],[(9,128),(11,21)]],[[(7,279),(18,17)],[(1,311),(20,14)],[(5,279),(16,17)],[(3,441),(14,4),(24,11)],[(8,135),(25,-7)],[(2,441)]],[[],[(7,279)],[(1,443)],[(10,128),(12,21)],[(3,441)],[(8,-145),(25,6),(26,5)]]]
private def aG1 : List (List (List (Nat × Int))) := [[[(17,279)],[(13,320)],[(2,4204)],[(14,314)],[(3,3120),(5,538)],[(0,5022)],[(2,307),(8,405)],[(12,320)]],[[(3,3171)],[(0,3499),(7,460)],[(4,3171)],[(16,282)],[(0,5014),(7,41),(18,279)],[(4,3122),(6,526)],[(15,314)],[(20,274)]],[[(11,359)],[(1,4204)],[(1,314),(9,396)],[(10,381)],[(19,275)]]]
private theorem ok1_1_0 : h1c aP1 7 50 32 8 aH1 aG1 0 15 = true := by decide
private theorem ok1_1_1 : h1c aP1 7 50 32 8 aH1 aG1 15 15 = true := by decide
private theorem ok1_1_2 : h1c aP1 7 50 32 8 aH1 aG1 30 15 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,15]
private def cSh0 : List (List Nat) := [[11,0,1,1,0,2,3,4,5,6,7,8,9,7],[0,11,0,1,1,6,2,3,4,5,11,7,8,8],[1,0,11,0,1,5,6,2,3,4,10,11,7,9],[1,1,0,11,0,4,5,6,2,3,9,10,11,10],[0,1,1,0,11,3,4,5,6,2,8,9,10,11],[2,6,5,4,3,11,0,1,1,0,2,3,4,7],[3,2,6,5,4,0,11,0,1,1,6,2,3,11],[4,3,2,6,5,1,0,11,0,1,5,6,2,10],[5,4,3,2,6,1,1,0,11,0,4,5,6,9],[6,5,4,3,2,0,1,1,0,11,3,4,5,8],[7,11,10,9,8,2,6,5,4,3,11,0,1,2],[8,7,11,10,9,3,2,6,5,4,0,11,0,6],[9,8,7,11,10,4,3,2,6,5,1,0,11,5],[7,8,9,10,11,7,11,10,9,8,2,6,5,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(2,10,12,20000),(3,10,12,20000),(2,10,12,20000),(3,10,12,20000),(5,10,13,20000),(5,10,13,20000),(8,12,13,20000),(8,12,13,20000),(9,11,13,20000),(9,11,13,20000),(2,10,12,20000),(2,10,12,20000),(5,10,13,20000),(1,11,13,20000),(2,12,13,20000),(2,12,13,20000),(1,11,13,20000),(5,10,13,20000),(9,11,13,20000),(1,11,13,20000),(1,11,13,20000),(9,11,13,20000),(3,10,12,20000),(3,10,12,20000),(8,12,13,20000),(2,12,13,20000),(2,12,13,20000),(8,12,13,20000)],[(4,10,12,20000),(3,10,12,20000),(3,10,12,20000),(4,10,12,20000),(6,10,13,20000),(6,10,13,20000),(9,12,13,20000),(9,12,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(4,10,12,20000),(4,10,12,20000),(9,12,13,20000),(4,10,13,20000),(4,10,13,20000),(9,12,13,20000),(3,10,12,20000),(3,10,12,20000),(6,10,13,20000),(4,10,13,20000),(4,10,13,20000),(6,10,13,20000)],[(4,10,12,20000),(4,10,12,20000),(7,10,13,20000),(7,10,13,20000),(5,12,13,20000),(5,12,13,20000),(6,11,13,20000),(6,11,13,20000),(5,12,13,20000),(5,12,13,20000),(8,13,13,20000),(3,10,13,20000),(4,11,13,20000),(4,11,13,20000),(3,10,13,20000),(8,13,13,20000),(4,10,12,20000),(4,10,12,20000),(7,10,13,20000),(3,10,13,20000),(3,10,13,20000),(7,10,13,20000),(6,11,13,20000),(4,11,13,20000),(4,11,13,20000),(6,11,13,20000)],[(8,10,13,20000),(8,10,13,20000),(6,12,13,20000),(6,12,13,20000),(7,11,13,20000),(7,11,13,20000),(8,10,13,20000),(8,10,13,20000),(7,11,13,20000),(4,12,13,20000),(4,12,13,20000),(7,11,13,20000),(6,12,13,20000),(4,12,13,20000),(4,12,13,20000),(6,12,13,20000)],[(9,10,13,20000),(9,10,13,20000),(7,12,13,20000),(7,12,13,20000),(8,11,13,20000),(8,11,13,20000),(9,10,13,20000),(9,10,13,20000),(8,11,13,20000),(8,11,13,20000),(7,12,13,20000),(7,12,13,20000),(6,13,13,20000),(6,13,13,20000)],[],[],[],[],[],[],[],[],[]]
private def cN0 : List (List (Nat × List Nat)) := [[(36556,[2671,1948,2343,2401,1647,2121,2032,2260,1927,2311,2945,1987,1770,2592,2734,2867]),(37928,[2416,2912,2478,2647,3785,769,1591,3860,1545,2856,2834,2017,2274,2182,1747,2015]),(36410,[1221,2368,3530,1531,1256,1650,1779,2515,3486,1652,3231,2952,3153,2052,2358,1676]),(36357,[1230,2330,3491,1604,1286,1657,1726,2471,3469,1612,3266,2963,3217,2024,2376,1635]),(38010,[2506,2939,2548,2584,3724,814,1601,3938,1459,2801,2720,2038,2316,2198,1893,1931]),(40885,[1786,2991,2621,3553,1881,3220,2110,3042,2694,2537,1444,1493,3489,1726,2367,3931]),(32267,[2095,529,2092,2294,2712,2778,2283,2738,3133,2365,1828,978,1551,1180,2487,1224]),(44140,[3171,2225,1313,1787,2719,3426,2933,3668,3351,2527,3059,3697,2296,2652,2545,2771]),(36139,[3987,2140,1829,2450,1623,981,2596,1339,2902,3196,1487,2645,3176,1845,1789,2154]),(41887,[3044,3551,3715,2409,3201,3117,3289,1176,2431,2568,3203,1851,1907,1790,2711,1924]),(36312,[1998,2066,2331,3684,2636,1556,3406,2188,2054,428,1642,3349,1672,2311,2552,2439]),(30632,[2741,2837,2128,937,2379,3131,915,1861,1525,1120,1562,2672,1647,1440,1032,2705]),(36119,[1314,1045,2371,1939,2392,2909,3303,1929,332,3279,2760,2988,3411,2027,1796,2324]),(36285,[2047,2078,2313,3909,2483,1708,3291,2180,1966,390,1659,3442,1716,2385,2530,2188])],[(36768,[2618,1986,2373,2561,1622,2181,1901,2255,1921,2496,2853,2210,1720,2379,2833,2859]),(38478,[2563,2880,2625,2463,3835,827,1659,3967,1504,2820,2692,2094,2345,2114,1992,2098]),(36486,[1217,2286,3465,1635,1351,1640,1729,2437,3516,1624,3280,2983,3240,1983,2384,1716]),(36744,[1268,2329,3525,1646,1322,1727,1713,2514,3480,1610,3201,3003,3283,2017,2416,1690]),(41514,[2896,3592,3476,2597,3119,3240,3238,990,2587,2589,3428,1782,1808,1875,2450,1847]),(40760,[1877,2898,2564,3441,2046,3196,2205,2974,2714,2356,1490,1287,3649,1850,2317,3896]),(31875,[2045,591,1937,2462,2604,2869,2227,2620,3132,2421,1865,949,1491,1276,2369,1017]),(43998,[3172,2212,1301,1847,2728,3463,2911,3629,3357,2507,2991,3732,2239,2652,2538,2719]),(36109,[4036,2185,1822,2427,1627,1037,2626,1362,2874,3136,1444,2572,3222,1904,1791,2044]),(34548,[1055,3361,416,1566,2761,1854,2141,1422,2169,2523,1999,2117,2495,2315,4140,2214]),(35925,[1998,1943,2276,3913,2704,1521,3425,2091,2017,165,1608,3436,1638,2277,2524,2389]),(30737,[2922,2835,2099,1082,2371,3398,577,1789,1348,1032,1544,2744,1910,1549,1075,2462]),(29798,[2079,3209,2246,452,1791,2602,2008,2215,1816,1671,1293,2470,749,1452,591,3154])],[(36658,[2574,1989,2402,2526,1612,2191,1939,2303,1958,2541,2805,2221,1617,2299,2835,2846]),(38193,[2420,2937,2566,2563,3761,775,1680,3930,1540,2936,2676,2051,2287,2099,1890,2082]),(36744,[1292,2411,3575,1537,1335,1735,1840,2465,3490,1627,3208,2931,3199,2049,2413,1637]),(36005,[4029,2240,1761,2532,1467,1073,2648,1373,2864,3237,1398,2561,3159,1929,1714,2020]),(41796,[3026,3565,3576,2470,3248,3149,3313,1069,2542,2565,3225,1757,1896,1849,2568,1978]),(40661,[1835,2983,2499,3539,1831,3254,2207,2985,2711,2368,1478,1266,3636,2010,2203,3856]),(31922,[2091,649,2003,2286,2605,2827,2384,2743,3078,2277,1742,855,1610,1373,2367,1032]),(43795,[3127,2246,1222,1850,2641,3470,2968,3624,3373,2500,3022,3650,2251,2715,2436,2700]),(38942,[1817,1735,3388,2261,3158,2540,1404,1610,2789,3239,991,2803,1876,4507,2350,2474]),(34506,[1075,3292,420,1534,2893,1845,2077,1377,2209,2356,2089,2066,2515,2238,4226,2294]),(36050,[2038,2086,2358,3994,2531,1613,3425,2242,1836,98,1478,3542,1671,2328,2604,2206]),(35746,[1115,1049,2269,2087,2184,3018,3422,1853,147,3425,2835,3026,3469,2109,1618,2120])],[(36693,[2633,1950,2410,2476,1641,2142,1945,2266,1934,2460,2852,2163,1710,2384,2808,2919]),(38204,[2543,2865,2589,2554,3810,810,1598,3891,1499,2856,2668,2108,2355,2093,1936,2029]),(44083,[3162,2275,1220,1852,2690,3481,2981,3649,3389,2520,3093,3677,2213,2665,2453,2763]),(36147,[3984,2212,1809,2416,1599,1029,2728,1374,2938,3207,1451,2594,3129,1846,1712,2119]),(41772,[2900,3578,3546,2591,3191,3179,3239,1005,2589,2665,3403,1841,1809,1816,2500,1920]),(40871,[1889,2964,2576,3508,1958,3254,2157,2997,2646,2394,1455,1341,3653,1935,2357,3787]),(32128,[2103,617,1997,2341,2602,2862,2313,2719,3092,2348,1865,887,1568,1336,2385,1093]),(36161,[1404,1065,2385,2051,2351,3000,3233,1898,240,3212,2670,3081,3507,2083,1816,2165]),(38568,[1668,1535,3161,2143,3460,2314,1544,1386,3083,3094,1314,2692,1838,4351,2040,2945]),(34403,[1109,3342,314,1700,2806,1867,1987,1338,2187,2408,2102,2128,2492,2224,4222,2177]),(39287,[1978,2298,3479,2278,2408,2822,1568,2192,2521,3514,635,3003,1641,4583,2664,1703])],[(36971,[2617,1989,2424,2538,1638,2219,1914,2305,1942,2525,2832,2305,1680,2310,2855,2878]),(31891,[2121,594,1958,2416,2508,2922,2261,2654,3124,2357,1857,911,1535,1315,2378,980]),(43888,[3268,2169,1279,1706,2815,3393,3015,3640,3376,2384,2960,3614,2357,2680,2507,2725]),(35905,[4012,2165,1725,2584,1480,1066,2580,1280,2922,3188,1526,2578,3210,1944,1634,2011]),(41664,[2993,3546,3578,2479,3218,3115,3316,1047,2507,2582,3264,1798,1857,1868,2565,1931]),(40732,[1884,2977,2561,3494,1904,3262,2234,3033,2646,2391,1434,1277,3606,1969,2275,3785]),(30324,[2748,3062,2116,926,2101,3255,969,1976,1353,1138,1300,2758,1613,1504,1020,2485]),(36032,[1338,1031,2379,1831,2415,2926,3367,1871,248,3265,2696,3036,3494,2063,1796,2276]),(39094,[1754,1727,3319,2155,3228,2432,1497,1560,2956,3245,1056,2805,1796,4632,2233,2699]),(34041,[935,3531,144,1593,2603,1787,2089,1355,2246,2596,2124,2032,2407,2273,4190,2136])],[(36507,[2774,2015,2334,2144,1699,2097,2304,2399,1861,2099,2793,1730,1959,2882,2685,2732]),(37320,[2225,3208,2071,2966,3354,1050,1583,3798,1585,2944,2987,1963,2130,2514,1286,1656]),(36436,[1252,2457,3368,1587,1290,1773,1789,2512,3427,1588,3227,2868,3300,2214,2290,1494]),(36343,[1188,2426,3380,1676,1242,1741,1763,2496,3476,1580,3291,2882,3197,2176,2273,1556]),(37497,[2294,3117,2232,2902,3492,928,1572,3835,1543,2949,2892,2028,2139,2330,1464,1780]),(40541,[1812,2906,2569,3396,1993,3100,2251,3055,2698,2325,1502,1281,3515,1927,2303,3908]),(31545,[1880,740,2086,2125,2393,2662,2558,2873,3174,2532,1715,980,1131,1102,2232,1362]),(43800,[3167,2174,1336,1728,2724,3363,2945,3656,3301,2534,3018,3716,2271,2555,2540,2772]),(36236,[2009,2023,2319,3851,2594,1650,3324,2209,2010,361,1680,3394,1659,2321,2509,2323])],[(36656,[2598,2019,2271,2652,1562,2275,1916,2199,1998,2426,2922,2151,1680,2503,2679,2805]),(37433,[2166,3173,2053,3042,3404,1064,1593,3722,1670,3019,3020,1982,2073,2476,1263,1713]),(36198,[1092,2403,3287,1699,1193,1779,1736,2387,3583,1690,3362,2917,3121,2212,2103,1634]),(36412,[1204,2416,3395,1775,1108,1813,1784,2515,3488,1667,3272,2937,3146,2193,2187,1512]),(41525,[2871,3626,3597,2405,3117,3065,3382,1158,2504,2618,3219,1823,1765,1883,2541,1951]),(40596,[1853,2951,2537,3387,1962,3178,2260,3005,2625,2303,1431,1335,3614,2007,2291,3857]),(32037,[2095,734,2175,2338,2416,2916,2255,2884,2932,2498,1567,1076,1443,1284,2610,814]),(34424,[1019,3450,400,1467,2663,1712,2098,1456,2183,2552,2040,2118,2452,2169,4399,2246])],[(36613,[2759,1966,2327,2304,1660,2143,2109,2333,1848,2216,2894,1851,1925,2756,2748,2774]),(37623,[2284,3083,2181,2968,3525,1008,1487,3736,1608,2978,3028,2008,2193,2391,1392,1753]),(36393,[1218,2441,3418,1651,1213,1719,1792,2510,3462,1637,3234,2922,3210,2133,2290,1543]),(36210,[3959,2139,1793,2392,1668,1030,2640,1352,2903,3168,1553,2564,3236,1918,1760,2135]),(41476,[2912,3500,3515,2411,3255,3003,3385,1033,2643,2449,3416,1653,1890,1935,2380,2096]),(40557,[1897,2934,2599,3394,1996,3169,2168,3007,2627,2370,1430,1266,3641,1878,2408,3773]),(39010,[1808,1539,3205,2178,3404,2382,1364,1441,3054,3159,1385,2737,1944,4323,2218,2869])],[(36657,[2647,1987,2361,2545,1566,2234,1923,2278,1912,2421,2884,2126,1722,2488,2769,2794]),(37447,[2237,3117,2138,2983,3467,977,1550,3742,1647,2973,2962,2033,2102,2358,1378,1783]),(44174,[3261,2220,1298,1891,2701,3569,2818,3696,3279,2486,2949,3810,2316,2685,2642,2553]),(35924,[3872,2199,1753,2433,1562,1060,2670,1351,2947,3167,1494,2556,3119,1933,1660,2148]),(41524,[2953,3502,3586,2507,3234,3126,3191,1012,2514,2548,3321,1790,1894,1837,2570,1939]),(36016,[1275,1030,2424,1910,2291,2982,3346,1967,118,3359,2699,3115,3487,2004,1866,2143])],[(36720,[2655,1989,2357,2512,1555,2189,1986,2284,1908,2442,2885,2103,1747,2514,2793,2801]),(32097,[2112,617,2007,2423,2639,2839,2199,2694,3075,2303,1817,997,1574,1211,2506,1084]),(44090,[3252,2206,1336,1792,2729,3441,2963,3713,3351,2460,2984,3715,2285,2619,2537,2707]),(35057,[3681,2305,1830,2047,1444,763,3053,1449,3005,3290,1320,2514,2754,1743,1420,2439]),(30633,[2947,2840,2033,1067,2390,3335,480,1752,1361,979,1656,2759,1911,1420,1143,2560])],[(36339,[2726,2067,2177,2132,1745,2250,2371,2333,1930,1906,2774,1625,2203,3122,2476,2502]),(36850,[1988,3246,1736,3293,3131,1342,1658,3488,1738,2990,3054,1995,1971,2661,962,1597]),(36073,[1104,2401,3374,1692,1136,1693,1715,2422,3493,1678,3372,2948,3099,2074,2217,1655]),(40836,[1808,3076,2547,3466,1818,3273,2283,3055,2700,2388,1437,1305,3649,1987,2265,3779])],[(36300,[2732,2171,2241,2126,1652,2301,2436,2433,1853,1994,2557,1682,2113,3126,2544,2339]),(36652,[1985,3218,1609,3327,3052,1420,1629,3341,1804,2998,3152,2032,1922,2685,891,1587]),(41767,[2976,3743,3700,2486,3034,3103,3373,1222,2448,2609,3260,1820,1844,1765,2651,1733])],[(36380,[2727,2180,2233,2023,1765,2238,2519,2416,1929,1890,2633,1569,2291,3145,2464,2358]),(36201,[4022,2188,1893,2464,1535,1008,2588,1391,2849,3258,1465,2617,3174,1821,1805,2123])],[(36589,[2760,2118,2236,1866,2089,2199,2613,2489,2018,1783,2545,1539,2472,3130,2401,2331])]]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1600 16 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 2560000 2316 85821696 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 2560000 2316 85821696 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 2560000 2316 85821696 cN0 5 9 = true := by decide
private def cW0 : List (Nat × Nat × Nat) := []
private def cP1 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,15,16]
private def cSh1 : List (List Nat) := [[11,0,1,1,0,2,3,4,5,6,7,8,7,11],[0,11,0,1,1,6,2,3,4,5,11,7,8,7],[1,0,11,0,1,5,6,2,3,4,10,11,9,8],[1,1,0,11,0,4,5,6,2,3,9,10,10,9],[0,1,1,0,11,3,4,5,6,2,8,9,11,10],[2,6,5,4,3,11,0,1,1,0,2,3,7,8],[3,2,6,5,4,0,11,0,1,1,6,2,11,7],[4,3,2,6,5,1,0,11,0,1,5,6,10,11],[5,4,3,2,6,1,1,0,11,0,4,5,9,10],[6,5,4,3,2,0,1,1,0,11,3,4,8,9],[7,11,10,9,8,2,6,5,4,3,11,0,2,3],[8,7,11,10,9,3,2,6,5,4,0,11,6,2],[7,8,9,10,11,7,11,10,9,8,2,6,11,0],[11,7,8,9,10,8,7,11,10,9,3,2,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(6,10,13,20000),(6,10,13,20000),(9,11,12,20000),(9,11,12,20000),(6,10,13,20000),(6,10,13,20000),(9,11,12,20000),(9,11,12,20000)],[(7,10,13,20000),(7,10,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,12,20000),(5,11,12,20000),(7,10,13,20000),(7,10,13,20000)],[(8,10,13,20000),(8,10,13,20000),(6,11,12,20000),(6,11,12,20000),(9,12,13,20000),(4,10,13,20000),(4,10,13,20000),(9,12,13,20000),(9,12,13,20000),(4,11,12,20000),(4,11,12,20000),(9,12,13,20000),(8,10,13,20000),(4,10,13,20000),(4,10,13,20000),(8,10,13,20000),(6,11,12,20000),(4,11,12,20000),(4,11,12,20000),(6,11,12,20000)],[(9,10,13,20000),(9,10,13,20000),(7,11,12,20000),(7,11,12,20000),(9,10,13,20000),(9,10,13,20000),(7,11,12,20000),(7,11,12,20000)],[(5,10,13,20000),(5,10,13,20000),(8,11,12,20000),(8,11,12,20000),(5,10,13,20000),(5,10,13,20000),(8,11,12,20000),(8,11,12,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : List (Nat × List Nat) := [(208639,[8815,8472,8089,9575,9704,7176,8745,7415,10037,7744,10594,10988,8476,8825,6507,10054,5622,7483,9117,8289,8864,8945,9937,9166]),(188346,[5957,7093,2463,11952,4111,9245,7741,4405,4641,13189,8855,9986,8626,5974,8119,7979,9886,9991,7634,6272,9149,7839,8171,9068]),(221127,[6864,10630,10214,8118,8162,7520,12589,10744,3900,5582,11729,10588,6983,12770,11259,10562,10419,10955,6806,6964,14263,7902,8106,7498]),(221105,[6669,10421,10205,8368,7699,7649,13079,10698,5149,5720,11825,10224,6921,12482,11607,10252,9804,10783,5499,7884,14700,7883,7363,8221]),(190462,[6536,5866,2193,12340,3524,8224,8780,5309,6169,12812,9586,8533,9181,6075,8355,8064,10050,10330,7590,5721,9200,8178,7454,10392]),(195284,[10222,7838,11333,4837,5952,4195,7493,5277,7686,5151,5338,10528,11384,5033,12877,11747,9753,9172,6730,8430,5181,10976,9897,8254]),(200924,[8268,11844,11407,9958,6695,9604,9216,9149,7527,10698,2529,4718,12110,12634,5808,9645,3417,8577,6136,6194,7933,9505,8354,8998]),(198345,[13597,5988,9895,11135,8041,8763,3907,5883,9699,6834,8265,3215,4997,9814,10141,6967,8463,7835,9410,8466,12793,8672,10993,4572]),(204098,[8308,7116,11825,4096,8014,8089,10180,5803,10687,11535,7529,8347,5593,9150,1302,9771,13111,10265,9863,11207,9471,9592,5623,7621]),(206757,[3124,12761,9060,5075,7812,6010,4070,10242,13139,10355,11696,5977,12149,7665,10236,6293,8219,10210,10826,8096,9922,7054,9888,6878]),(189466,[5732,8155,7421,5891,12751,12077,4974,11286,6888,5480,8832,7013,5246,5656,7475,7195,9297,5828,4858,5231,7995,12891,7429,13865]),(194229,[6226,8449,5012,7511,4881,11389,12374,10656,9971,3425,5057,7555,5994,9437,9048,9170,9291,4794,13814,10247,6043,2734,10786,10365]),(192901,[7347,6366,6114,6343,12765,10968,7062,13104,8940,4467,6743,8410,7053,6141,5757,4458,9846,8959,5677,4190,9421,13834,8979,9957]),(225962,[10487,8041,8668,13057,8886,8754,4803,14879,11977,10601,6836,12010,8928,7295,10459,12290,8712,9775,8932,12261,9883,8731,1711,7986])]
private def n1_1 : List (Nat × List Nat) := [(211439,[8536,8387,8350,9448,9351,8279,8651,7651,10036,7396,10972,11414,8596,8868,6539,9931,6077,8258,9963,7909,8507,9415,10256,8649]),(191035,[5527,6461,1860,12093,4040,9292,8055,4758,7148,12630,9520,10013,9185,6834,8527,7635,10758,10444,6892,6055,9212,8710,6758,8628]),(224977,[7714,10673,9660,7514,7309,7860,13748,11077,5288,6377,11811,10091,6537,11715,12110,11038,9294,11163,5845,8100,14895,8228,7873,9057]),(218409,[7834,11544,9548,7963,8083,6883,13120,10510,3635,6158,11856,9538,6479,11996,11805,10922,8913,9853,6464,7607,14407,7651,7336,8304]),(206490,[3911,13236,8979,4239,8884,6183,3814,9902,12331,11536,10180,6564,11282,7070,10832,7480,7684,9890,10953,7591,11022,5502,10004,7421]),(194544,[9242,7024,11645,5311,6780,3772,6326,4802,5778,5235,5194,10537,11384,6460,12565,11731,9999,9642,8501,8813,4998,10844,9848,8113]),(201780,[6928,11307,12383,10598,6351,10520,9116,7785,7887,9820,3092,5927,12680,13111,5241,7686,3617,8605,5644,7880,8261,10438,8840,8063]),(205349,[13935,5989,9505,11035,6319,9643,5194,6797,10994,7005,8730,3106,5393,8719,10453,6884,8261,8628,9678,8789,13040,10723,11379,5150]),(203684,[10000,8533,11129,3440,7551,6909,11448,5691,11697,11839,7612,7408,5647,8066,2009,10371,11936,10191,9562,10578,9663,9438,4858,8108]),(225796,[10638,9714,10348,14274,8009,9162,4253,16510,8093,9850,8444,11271,9439,5801,8108,12532,10419,8790,10267,11241,7863,8993,3640,8137]),(182899,[6074,7791,6370,4101,12433,12104,4003,11888,6485,4678,9406,7470,5549,6890,6920,6688,8790,5669,4923,5676,7814,12782,5874,12521]),(192611,[5156,6761,4922,10505,7751,8390,11620,9869,13545,4334,3194,6968,5830,10401,10164,10213,8432,6443,9522,10610,6357,3442,8782,9400]),(189566,[6472,4811,6450,6018,13156,7908,8188,11719,5750,7405,7160,5630,5811,5679,7724,5162,5476,7610,9171,7954,9619,14741,6575,13377])]
private def n1_2 : List (Nat × List Nat) := [(214211,[8942,8104,7910,9347,9430,7958,9388,7949,10759,8163,10919,10802,8416,8811,6991,10335,5753,8206,9804,8309,8930,9839,9881,9265]),(190354,[7396,7913,1362,12514,4769,7661,9207,5295,6003,13187,9327,8827,8502,5201,8687,8035,10224,10467,7851,5157,8600,8275,7080,8814]),(219231,[7280,11366,10047,8022,8802,7958,13419,10995,3857,6357,10354,10968,6481,11022,11458,10757,9214,10500,6434,6638,14781,7034,8394,7093]),(199585,[8710,6773,11756,3530,8732,7028,9832,6125,9305,11847,6588,7506,5258,9066,1784,10391,12147,11031,11410,9848,9894,8360,5115,7549]),(205528,[2542,13156,9041,4856,9025,6458,3443,8658,11803,10775,10854,7065,11219,8447,10586,6159,7605,9999,10992,9677,10503,7307,9630,5728]),(201944,[8704,7174,12599,5960,4861,5169,7692,4562,8080,5508,6523,10174,11312,5117,12714,11803,10180,9591,7086,9703,5508,12096,11083,8745]),(200433,[8600,12372,11134,10310,5436,9122,10403,9528,8189,10004,4135,4306,12638,11917,5460,8809,3416,8642,6199,6023,6821,11341,7881,7747]),(197043,[15214,7053,8768,9766,7351,8297,4786,7147,10070,7374,7982,2797,4898,8045,9988,8347,7881,7870,8843,7250,13204,8400,11519,4193]),(215456,[8856,4863,7451,8884,15038,11038,12210,8698,7415,9253,10244,5853,15627,7849,8354,9879,11446,4538,8162,10401,8802,7243,8521,4831]),(232487,[10842,8974,10279,13161,6967,10807,3751,15578,8428,10044,7745,13232,10736,6437,8072,10814,10342,7891,9041,14893,10633,9367,4891,9562]),(210127,[10697,5011,10218,6743,9490,7228,9539,10822,6967,15156,8601,10781,5599,12611,13205,4393,6591,6469,8950,8842,4419,8768,9780,9247]),(193412,[5841,11754,4621,10224,7316,9667,11744,7957,9031,3739,5146,6436,3607,9765,9277,8403,8742,5027,11938,14140,4483,6055,10101,8398])]
private def n1_3 : List (Nat × List Nat) := [(209911,[9095,8663,8205,9670,10608,7810,9041,7221,10234,7891,10096,11399,8481,8648,6811,9949,5627,8128,9136,7687,8814,8495,9531,8671]),(188224,[5455,5377,2730,13137,5097,8804,8134,5209,5539,12096,8497,10029,9006,6099,8015,7210,10556,11596,7464,5440,8961,7831,7884,8058]),(198955,[13881,6961,9120,10890,7444,8484,4912,5972,10656,6741,8232,3386,4596,9315,10307,6914,8367,7571,8724,8556,13129,9576,10986,4235]),(207761,[8446,7586,11932,3992,7927,8699,10934,6050,10597,11865,7063,7947,5182,8141,1899,10299,12709,10955,11072,10077,10019,9803,6379,8188]),(203980,[3397,13080,9168,4843,7949,6141,3672,9631,12318,10743,11992,6469,11677,7826,10138,6922,8157,9037,11241,7235,10025,6286,9110,6923]),(195181,[9257,7242,11574,4921,6220,5215,7184,5017,7260,5772,5580,11169,10912,4951,13095,12689,9425,8678,6520,8861,5408,11004,9938,7289]),(199347,[7809,12277,11418,10740,6544,8865,9635,9157,6647,10504,2899,4802,12537,12562,4997,8622,3680,8662,6083,6877,7599,10217,8714,7500]),(214176,[9570,4938,9803,7571,9382,8041,10617,12512,9653,14249,8586,12387,5440,12081,11584,3210,9053,7434,6624,8766,4440,8250,13188,6797]),(226645,[8674,4706,6890,9638,14224,10247,13381,8684,8776,9640,12477,3372,15270,8476,9746,10542,10537,7822,9099,12384,7669,10129,7541,6721]),(224492,[8868,9743,6182,8743,14547,11415,11163,6663,5715,9175,11932,5237,13650,9030,8738,9687,11830,6876,9701,13438,6598,9843,10180,5538]),(222907,[10593,8956,12239,8148,8070,11661,11885,10896,9726,13927,9281,12787,6566,8961,12220,2798,9274,6244,9384,6035,4806,10011,11241,7198])]
private def n1_4 : List (Nat × List Nat) := [(211736,[8348,7734,8444,9651,9330,8327,8671,7618,10871,7588,10988,11276,8534,9439,6753,9854,6087,8042,8853,8157,8793,9197,10004,9177]),(204494,[7848,11896,11864,10753,5590,9761,10484,9171,8129,10318,3284,4664,12702,11837,5362,8684,3827,8576,5941,6598,8026,10967,9444,8768]),(199292,[14727,6853,8768,10751,7256,7818,4790,6804,11121,6684,8314,3071,5017,9644,10084,7279,9250,7391,8851,7016,13096,9387,10362,4958]),(199448,[9553,7127,11050,2516,8092,8136,9849,6070,9403,12064,7000,8439,5420,8775,1592,10818,11420,10154,10704,10408,9861,7988,5498,7511]),(204591,[2295,12092,9058,4906,8915,6285,3612,9914,11200,10594,11018,6607,11797,7866,9995,6400,8295,9612,12150,8271,10534,6458,10389,6328]),(195026,[8384,6833,12795,5710,5753,5136,6893,4791,7319,4919,5763,11336,11137,5048,12646,11651,9835,9020,6627,9127,5422,11566,10023,7292]),(194179,[5667,8789,5281,8741,5528,11019,11348,9418,10080,3125,4919,7946,5902,11479,9703,8241,9721,4756,12501,11884,5214,3827,9109,9981]),(214078,[10936,7786,9366,7284,8841,8015,11570,11479,9883,15290,9912,11217,4044,11391,12615,3210,8363,7266,6654,8762,2716,9060,11111,7307]),(225493,[10039,10968,12228,14713,8181,10594,5775,13770,8342,9873,8354,12641,8645,4238,7293,9670,11054,6527,11452,11307,8961,9224,4454,7190]),(225314,[11277,7330,5097,7011,13509,10972,11606,9852,9113,7850,11216,6731,17250,8554,7712,10371,13854,6984,7529,9454,8171,9120,9252,5499])]
private def n1_5 : List (Nat × List Nat) := [(208048,[9939,8030,8897,9319,10323,7902,8164,8253,9735,7345,10586,10389,8859,8502,6030,9623,6051,9083,8597,7955,7739,7101,10271,9355]),(183897,[7965,6168,3086,11471,4761,9435,7426,4646,6344,11582,8675,8658,9325,5934,8097,5841,9377,11691,6227,7515,8091,4600,6270,10712]),(213473,[6934,9289,11979,7921,7959,7615,12473,10606,3752,5042,12592,8944,6575,11237,11223,7907,8244,11247,5688,10348,13107,6026,7001,9764]),(218359,[7142,10474,12522,8437,7192,7927,13126,10581,4256,5902,13051,8780,6056,10044,11211,8540,8737,11435,5364,10087,12879,6380,8424,9812]),(182418,[8215,7583,3916,11902,4701,9384,8748,4535,6418,11054,9711,8884,10207,4357,7358,4292,10424,10158,5845,6358,7567,4992,6600,9209]),(214463,[11470,8182,9910,6032,6280,4459,6901,5996,8028,5145,6014,11507,13837,8575,12042,11735,13881,9160,6477,8177,6454,11535,11155,11511]),(207835,[8304,12582,8828,10674,6710,9543,10492,9010,9866,10307,3172,4577,11192,14045,6778,11088,3574,9551,4553,7288,7510,10755,7279,10157]),(183086,[4625,7421,7557,6365,12703,11083,4557,10786,6275,5566,8760,6763,4726,6760,6520,5996,8963,5389,5749,5880,7354,13735,7053,12500]),(192930,[5510,7973,5628,8572,5052,9772,12307,10512,11824,2958,5348,8319,6348,8933,8395,7910,9862,4911,13399,10416,6341,4379,9852,8409])]
private def n1_6 : List (Nat × List Nat) := [(206716,[9452,7994,8889,9229,10325,7665,8160,7737,9356,7783,11097,9775,8308,8243,6389,10053,5271,8730,8972,8651,7808,7567,9740,9522]),(185175,[7402,6918,3736,11932,4759,10036,8044,4028,4838,12098,9647,9285,9582,4749,7807,5079,9081,11390,6483,8260,7771,5808,7502,8940]),(216662,[7695,11087,12156,8532,7391,7619,13523,10621,3974,4470,12907,8791,7401,10377,10234,7956,9736,11263,5810,8903,13025,6268,8049,8874]),(216746,[8001,9570,12328,7653,7271,8734,12744,11808,5941,4875,12065,9195,6748,10378,11112,8783,9540,12212,4250,8073,13008,5141,7550,9766]),(213142,[3448,10777,8051,5062,10524,6777,3883,10042,14036,11450,9250,8095,11382,8474,12405,7992,7960,10495,11221,7848,12649,4938,8258,8125]),(207840,[9939,6603,12428,5946,6565,4786,6508,3905,5506,7658,6699,10594,11080,8073,15260,11663,9421,6953,10211,8901,6359,11278,8868,12636]),(227080,[10682,9412,9869,13526,7404,10309,4412,14824,7826,8755,7479,12662,9714,7044,7808,9833,9105,8556,9424,15585,9729,10392,5127,7603]),(189237,[5683,7847,6815,5156,11903,12296,6152,11057,8481,5435,8352,6707,5506,4910,7240,6183,8592,6947,4654,6312,8546,14229,7245,12989])]
private def n1_7 : List (Nat × List Nat) := [(209934,[9634,8428,9018,9998,10057,7677,9165,8253,10468,7423,10994,10112,8501,7830,6238,9265,6038,9275,8575,8358,7420,7916,10164,9127]),(184332,[8741,7206,3019,11130,4493,9789,8302,4710,6885,11990,9082,9351,9730,4796,8033,5975,9482,10855,5124,6228,8566,4667,6421,9757]),(213703,[8286,9302,11366,7577,8180,6968,12182,11504,3711,5052,12160,8127,7002,11558,11210,8984,8696,12200,6324,8562,12570,5037,6461,10684]),(199593,[8849,5677,10231,3226,9199,6999,10760,6436,7253,12015,6846,8896,4913,8397,1959,9003,10068,10767,14135,10346,10043,10144,5233,8198]),(212520,[3332,15710,7252,6004,10139,6863,3218,8229,9271,10523,11617,8115,11513,9018,9468,6646,9663,9793,11435,10408,9238,6986,12170,5909]),(226477,[9494,6293,7133,8947,13855,10783,13902,9740,8332,10142,11562,3189,14992,7085,10500,11417,11183,6870,8336,10795,7653,9819,8214,6241]),(223427,[11604,10726,8974,13133,6359,10230,4214,15473,7573,9578,8399,10984,8974,6203,8830,12542,8623,8642,10433,12060,7905,10325,3435,8208])]
private def n1_8 : List (Nat × List Nat) := [(209106,[9744,7613,8724,9265,10029,7973,8416,8369,9512,7532,10413,10556,8707,8415,6358,9791,5510,10004,9613,7937,7897,7564,10066,9098]),(177165,[7169,6266,2769,11196,5571,8770,7488,3567,5323,11727,9652,8686,9229,5909,8076,5532,8155,10372,5286,8830,7902,5105,5719,8866]),(202054,[11903,9034,8680,12721,9061,8653,4824,5164,9033,7575,9336,2183,2261,9419,9978,8667,8912,7930,9234,10037,10485,10124,12759,4081]),(208331,[8045,8829,13889,5386,8399,11557,11127,4983,10905,11197,8631,9752,5577,6910,1900,9246,13265,8082,10966,8598,9669,9322,5510,6586]),(212738,[12322,8423,9313,6134,9574,8333,10228,11896,10222,13967,9075,12434,5630,11510,12457,3473,8781,7080,6260,7404,3587,7629,10293,6713]),(222127,[10537,5688,7452,7979,14962,11433,12612,9026,6597,9980,9791,4350,15286,8126,10237,11127,9969,6563,9049,10970,8240,7164,8374,6615])]
private def n1_9 : List (Nat × List Nat) := [(210388,[9004,8173,9710,10136,10056,8187,8897,8227,9241,7983,10867,9916,8231,7430,6300,9261,5892,9135,9338,9141,7335,7770,10870,9288]),(213412,[7554,12466,13748,11444,5468,13775,10620,7362,8003,10140,4204,7729,12630,12007,6769,7094,5079,7074,7765,4332,8867,10610,9386,9286]),(208136,[15167,5403,7218,10753,6289,10249,5727,8525,12003,5189,9061,4770,5912,10078,8643,6567,9852,10532,9303,6575,12452,11183,11660,5025]),(192396,[5322,8140,4241,7905,6267,10563,10969,10273,9706,4191,3725,8012,5736,10152,8728,9655,9728,5483,14527,10323,6089,2897,10445,9319]),(214325,[9545,6511,9984,7206,10337,7409,10066,11694,8573,14770,8563,12630,5394,12273,12231,3335,10019,7005,7364,8647,4186,9108,11494,5981])]
private def n1_10 : List (Nat × List Nat) := [(213615,[10428,8018,8882,8562,8651,9046,9222,7788,10134,8416,11512,8778,8771,9155,8574,9200,5301,8792,8097,10374,8537,8253,7964,11160]),(181993,[9500,10527,2794,12489,6869,6874,10647,3910,5513,10835,7468,9289,8064,1567,8709,3038,8161,11161,6842,7732,9384,6650,4828,9142]),(220919,[11543,11275,10545,8052,9099,4734,7269,4317,8709,6798,5589,10823,11595,7595,10959,10218,13690,9131,8486,8375,4931,10648,11943,14595]),(198101,[6149,11979,11461,10199,5576,8606,9725,9080,9400,10413,3102,4870,13781,14248,3772,8943,3522,8642,4681,6308,6640,10932,8808,7264])]
private def n1_11 : List (Nat × List Nat) := [(214467,[8849,7974,10170,10091,11563,8717,8547,8713,8735,8210,8636,9558,8271,8288,7863,9356,8163,11017,8399,7401,8492,6178,10627,10649]),(207717,[2078,11386,10522,5899,8348,5488,3252,10494,13163,11658,10781,6481,13345,8168,10982,6021,7398,9160,12517,6024,11509,6766,10305,5972]),(213340,[11073,8732,10634,8001,7776,6058,6012,1739,9807,6697,7031,11427,11914,9341,12992,9040,9825,5253,8736,10266,6948,11145,9299,13594])]
private def n1_12 : List (Nat × List Nat) := [(208810,[9987,9347,7310,8249,9450,8594,9181,7515,9518,7116,10602,10528,8898,8625,9022,9580,5084,8767,10185,7571,8483,9126,6944,9128]),(192533,[8601,9251,1841,9034,3967,11018,8056,5220,3912,13934,8825,10458,7819,3734,8296,9820,8655,8695,5969,7476,11019,5577,10834,10522])]
private def n1_13 : List (Nat × List Nat) := [(209044,[9005,9518,8800,9818,11614,7905,8372,8419,8138,7492,8679,10449,8011,8709,7455,10106,7846,10021,9553,5791,7486,6968,9639,9250])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 6400 24 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 40960000 8625 1785375000 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 40960000 8625 1785375000 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 40960000 8625 1785375000 cN1 5 9 = true := by decide
private def cW1 : List (Nat × Nat × Nat) := []
private def cP2 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,12,15,16]
private def cSh2 : List (List Nat) := [[11,0,1,1,0,2,3,4,5,6,7,9,7,11],[0,11,0,1,1,6,2,3,4,5,11,8,8,7],[1,0,11,0,1,5,6,2,3,4,10,7,9,8],[1,1,0,11,0,4,5,6,2,3,9,11,10,9],[0,1,1,0,11,3,4,5,6,2,8,10,11,10],[2,6,5,4,3,11,0,1,1,0,2,4,7,8],[3,2,6,5,4,0,11,0,1,1,6,3,11,7],[4,3,2,6,5,1,0,11,0,1,5,2,10,11],[5,4,3,2,6,1,1,0,11,0,4,6,9,10],[6,5,4,3,2,0,1,1,0,11,3,5,8,9],[7,11,10,9,8,2,6,5,4,3,11,1,2,3],[9,8,7,11,10,4,3,2,6,5,1,11,5,6],[7,8,9,10,11,7,11,10,9,8,2,5,11,0],[11,7,8,9,10,8,7,11,10,9,3,6,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(2,10,11,20000),(3,10,11,20000),(2,10,11,20000),(3,10,11,20000),(5,10,12,20000),(5,10,12,20000),(6,10,13,20000),(6,10,13,20000),(8,11,12,20000),(8,11,12,20000),(9,11,13,20000),(9,11,13,20000),(2,10,11,20000),(2,10,11,20000),(5,10,12,20000),(6,10,13,20000),(2,11,12,20000),(2,11,12,20000),(5,10,12,20000),(6,10,13,20000),(3,10,11,20000),(3,10,11,20000),(8,11,12,20000),(9,11,13,20000),(2,11,12,20000),(3,11,13,20000),(2,11,12,20000),(3,11,13,20000),(9,11,13,20000),(8,11,12,20000),(3,11,13,20000),(3,11,13,20000)],[(4,10,11,20000),(3,10,11,20000),(3,10,11,20000),(4,10,11,20000),(6,10,12,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(9,11,12,20000),(9,11,12,20000),(5,11,13,20000),(5,11,13,20000),(4,10,11,20000),(4,10,11,20000),(9,11,12,20000),(5,11,13,20000),(4,10,12,20000),(4,10,12,20000),(5,11,13,20000),(9,11,12,20000),(3,10,11,20000),(3,10,11,20000),(6,10,12,20000),(7,10,13,20000),(4,10,12,20000),(4,10,12,20000),(6,10,12,20000),(7,10,13,20000)],[(4,10,11,20000),(4,10,11,20000),(7,10,12,20000),(7,10,12,20000),(8,10,13,20000),(8,10,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000),(9,12,13,20000),(4,10,13,20000),(4,10,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(4,10,11,20000),(4,10,11,20000),(7,10,12,20000),(8,10,13,20000),(4,10,13,20000),(4,10,13,20000),(7,10,12,20000),(8,10,13,20000)],[(8,10,12,20000),(8,10,12,20000),(9,10,13,20000),(9,10,13,20000),(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(8,10,12,20000),(9,10,13,20000),(8,10,12,20000),(9,10,13,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(6,11,12,20000)],[(9,10,12,20000),(9,10,12,20000),(5,10,13,20000),(5,10,13,20000),(7,11,12,20000),(7,11,12,20000),(8,11,13,20000),(8,11,13,20000),(9,10,12,20000),(5,10,13,20000),(9,10,12,20000),(5,10,13,20000),(7,11,12,20000),(8,11,13,20000),(8,11,13,20000),(7,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def cN2 : List (List (Nat × List Nat)) := [[(16309,[916,922,967,847,614,850,814,872,919,705,770,699,1025,509,767,904,673,782,927,827]),(14467,[529,493,699,768,894,741,397,999,864,695,1090,545,904,455,461,470,1328,590,609,936]),(18204,[791,765,1023,1202,1361,1046,1227,946,814,683,716,690,497,686,1152,811,1095,1157,727,815]),(18332,[778,775,1050,1155,1354,1058,1194,970,841,701,681,658,517,745,1132,839,1133,1214,747,790]),(14480,[601,446,721,717,886,797,403,977,863,704,1079,572,850,434,423,515,1337,605,595,955]),(16924,[959,747,802,1129,548,1286,512,776,891,879,1213,803,490,1337,557,502,634,867,1343,649]),(14835,[395,949,994,329,275,715,1028,829,685,897,528,1178,399,614,775,316,855,1121,895,1058]),(15253,[512,958,775,986,548,372,1425,438,754,906,1088,543,608,928,603,1094,999,258,835,623]),(14942,[706,722,628,555,959,954,1183,1226,576,412,438,587,1169,1285,666,488,445,425,681,837]),(16687,[1113,1003,1269,747,1292,211,394,931,347,948,726,1113,793,956,621,905,791,638,997,892]),(14174,[747,201,1212,1158,475,531,468,484,1053,892,380,665,775,1033,1024,792,457,818,178,831]),(13372,[644,945,243,778,1058,758,627,967,861,853,780,736,200,331,453,1093,48,927,503,567]),(14163,[539,373,1091,1057,749,449,512,398,1219,655,518,831,812,955,1079,579,452,700,576,619]),(15608,[789,590,268,909,528,528,680,789,348,369,997,908,894,838,1255,1019,815,1035,986,1063])],[(16203,[936,932,942,878,590,858,814,845,854,748,737,653,1016,501,772,899,690,769,905,864]),(14310,[524,430,757,667,869,814,406,1007,863,694,1096,497,848,469,427,541,1333,628,587,853]),(18498,[816,824,986,1219,1357,1025,1190,967,866,752,677,632,511,773,1110,846,1138,1195,702,912]),(18320,[816,773,1026,1187,1387,1048,1195,970,886,682,698,660,491,731,1145,799,1088,1169,743,826]),(16216,[1055,1006,1328,659,1301,216,367,900,326,865,771,1028,740,903,656,893,741,633,1059,769]),(16986,[1009,753,797,1194,476,1289,515,786,792,937,1204,826,515,1323,544,500,674,883,1285,684]),(14437,[482,940,984,246,312,716,998,699,659,935,447,987,323,626,745,330,870,1127,915,1096]),(15647,[511,932,786,946,564,363,1492,489,840,883,1140,666,621,954,612,1111,1012,283,813,629]),(14809,[767,736,605,600,972,1017,1182,1131,453,427,431,587,1145,1252,665,470,442,367,631,929]),(15904,[1044,465,307,576,562,482,666,790,664,86,1051,897,837,965,1185,1300,880,1187,913,1047]),(16675,[988,979,689,456,910,748,965,524,847,1210,1400,877,1344,745,1062,402,611,1164,327,427]),(16470,[703,906,529,780,812,656,866,738,475,1342,1176,853,1309,742,1191,473,669,1062,609,579]),(13371,[835,129,1089,994,610,569,586,362,861,819,385,572,689,853,1034,674,532,699,552,527])],[(16326,[937,927,965,849,583,873,806,869,870,742,768,667,1016,527,743,945,696,818,876,849]),(14422,[618,409,732,661,910,776,432,969,930,685,1039,569,866,457,369,534,1352,625,576,913]),(18622,[774,771,1006,1186,1374,1032,1225,1021,894,713,729,733,539,765,1123,882,1117,1187,716,835]),(14788,[785,713,620,532,958,924,1179,1215,613,380,400,519,1155,1276,638,470,433,458,698,822]),(16499,[1050,996,1299,729,1276,216,364,975,304,947,743,1069,787,927,673,902,785,632,1037,788]),(16983,[1055,755,766,1136,539,1272,498,798,902,951,1152,717,458,1356,556,491,670,894,1298,719]),(14633,[477,878,1038,255,277,753,1048,782,658,913,507,1102,338,584,788,328,872,1121,917,997]),(15507,[543,940,750,957,554,371,1466,453,830,962,1063,566,621,952,566,1128,1051,266,798,670]),(16014,[1022,1188,506,646,681,1266,498,730,959,780,416,1244,701,812,1181,966,1199,174,510,535]),(14242,[580,315,1233,1117,527,547,429,401,1084,875,457,644,742,1067,1107,794,398,782,176,967]),(12819,[838,819,324,791,1013,743,672,696,670,848,615,497,246,320,607,848,242,816,725,489]),(16868,[879,857,552,524,815,647,868,853,797,1440,1070,718,1264,903,1073,615,794,1177,574,448])],[(16411,[888,944,952,867,597,879,818,863,918,731,768,703,1045,533,743,918,682,802,888,872]),(14417,[604,438,719,718,895,792,435,957,883,664,1100,606,861,422,393,492,1343,594,563,938]),(15547,[563,932,783,964,579,328,1477,474,854,887,1101,611,604,939,619,1096,1018,268,831,619]),(14845,[777,666,569,577,915,972,1169,1240,477,506,395,530,1178,1254,661,504,502,417,689,847]),(16586,[1154,1042,1267,710,1272,176,389,952,427,915,709,1059,772,928,608,913,770,653,1013,857]),(17074,[1021,717,766,1107,522,1241,500,838,925,952,1169,792,516,1363,509,540,702,937,1316,641]),(14854,[467,920,967,301,312,751,1045,756,697,933,503,1141,351,605,777,328,861,1114,886,1139]),(13463,[561,954,287,782,1039,814,661,1005,830,809,786,797,251,382,411,1111,57,926,495,505]),(15611,[1009,501,376,524,545,567,682,670,587,0,1139,909,773,924,1200,1264,854,1157,919,1011]),(15927,[743,1158,522,561,663,937,450,913,1054,928,381,871,784,919,1181,970,1232,534,790,336]),(13982,[1002,800,136,925,974,629,789,883,926,908,620,801,316,381,518,858,280,819,676,741])],[(16324,[884,920,974,874,585,872,814,864,909,715,775,704,1028,526,755,927,675,801,894,828]),(14694,[429,940,1032,290,321,733,1045,784,706,875,529,1111,320,583,826,295,814,1086,901,1074]),(15558,[551,904,734,939,583,323,1488,492,877,939,1074,607,627,949,576,1101,1041,287,851,615]),(14734,[792,720,604,593,946,935,1175,1195,539,390,406,557,1160,1217,683,420,450,393,696,863]),(16627,[1155,997,1289,690,1271,190,398,969,443,887,727,1107,785,938,599,922,777,643,1018,822]),(17111,[991,767,745,1182,544,1269,491,788,906,937,1177,827,507,1349,523,477,683,898,1313,737]),(16750,[1068,912,648,515,903,741,987,585,755,1293,1377,893,1328,766,1038,416,605,1147,334,439]),(15999,[932,1325,515,691,685,1279,418,649,865,819,457,1138,692,818,1238,985,1201,190,504,598]),(15830,[1085,648,186,721,655,433,735,655,743,300,914,859,796,850,1122,988,858,1063,1015,1204]),(15768,[701,1071,586,716,751,984,504,797,1106,682,487,1248,800,813,1200,802,1083,374,780,283])],[(16445,[727,699,867,768,833,955,848,687,891,903,701,826,1049,584,740,963,700,753,1048,903]),(14872,[594,495,791,670,883,852,435,996,863,711,1143,561,806,535,515,647,1229,614,511,1021]),(17413,[801,913,961,1255,1248,1037,1126,685,734,479,567,841,720,760,721,777,1204,1329,613,642]),(17477,[756,965,981,1291,1175,1035,1087,728,700,525,555,797,756,774,706,839,1211,1359,589,648]),(14930,[607,491,769,698,871,859,469,1018,881,719,1166,629,809,490,511,606,1215,603,483,1036]),(16764,[751,989,793,1143,722,1021,463,758,1171,683,1169,747,583,1241,763,374,601,821,1341,630]),(14628,[674,799,856,936,506,440,1364,495,644,869,1041,421,532,739,754,983,984,278,905,408]),(14230,[729,221,1117,1134,529,510,487,376,1047,917,338,727,790,1101,985,769,510,776,263,904]),(16709,[997,899,673,449,943,804,968,536,750,1295,1355,881,1270,822,1043,460,620,1118,387,439])],[(16517,[750,735,856,754,835,971,826,686,894,918,693,775,1012,599,753,987,704,771,1051,947]),(14931,[544,561,775,695,916,834,455,972,906,688,1193,599,812,505,531,592,1188,594,510,1061]),(17508,[761,948,974,1286,1199,1044,1113,723,706,522,564,797,741,776,728,823,1200,1348,583,672]),(17342,[797,961,977,1288,1175,1034,1087,685,687,504,561,754,739,750,703,843,1183,1364,564,686]),(16436,[861,968,1033,1067,1091,197,462,1065,208,1024,777,1101,859,747,883,792,765,584,1031,921]),(14952,[550,858,845,320,262,607,891,1047,792,1079,348,822,487,678,780,502,1057,1261,967,799]),(15609,[929,456,373,524,584,570,706,679,573,89,1033,951,764,958,1151,1303,845,1146,996,979]),(14135,[609,296,1126,1115,571,504,463,348,1064,894,412,663,786,1104,997,754,424,788,284,933])],[(16381,[782,681,886,752,819,980,849,685,860,891,710,785,1018,577,740,982,696,756,1040,892]),(14923,[564,520,781,619,921,846,435,985,915,725,1153,539,812,554,501,635,1247,634,504,1033]),(17690,[834,977,959,1262,1193,1017,1130,711,790,505,569,799,752,790,704,837,1206,1370,564,721]),(13753,[870,752,626,589,915,897,1009,967,397,425,371,224,1047,1024,783,354,532,474,814,683]),(17328,[1176,860,547,1188,632,982,621,790,1187,972,1034,714,528,1238,624,399,728,846,1274,988]),(16049,[898,1212,472,637,700,1219,465,687,880,912,407,1227,741,868,1152,978,1209,246,565,574]),(15693,[935,501,383,531,632,573,714,594,572,93,1113,893,800,996,1195,1234,835,1102,979,1018])],[(16581,[756,725,862,761,840,959,851,699,921,908,707,790,1027,595,758,980,693,768,1042,939]),(14975,[557,528,790,682,926,839,442,975,939,668,1189,623,817,521,523,602,1195,592,478,1089]),(15822,[563,976,678,877,517,261,1294,730,986,1032,903,457,722,1033,589,1151,1125,498,881,549]),(16539,[935,825,1207,879,1213,173,526,1059,721,736,787,1396,813,791,754,704,749,596,1097,578]),(13415,[615,856,292,821,1016,799,673,951,775,907,723,798,212,403,434,1097,83,900,540,520]),(15956,[830,1249,526,647,716,1237,418,662,883,839,428,1122,701,899,1235,977,1172,228,585,602])],[(16516,[732,694,861,752,849,979,839,695,879,889,722,806,1020,593,777,1004,690,767,1051,917]),(15041,[715,964,803,402,508,624,992,676,834,904,481,977,416,606,776,291,873,1035,940,1224]),(14784,[517,742,471,980,808,868,1038,1213,258,569,508,675,1222,1021,832,394,514,489,790,875]),(16876,[1012,810,668,444,897,740,999,651,720,1381,1338,849,1279,824,1091,514,636,1164,416,443]),(13334,[704,916,242,785,1037,773,657,913,766,869,732,718,181,382,462,1075,99,887,583,553])],[(16216,[612,652,839,646,929,959,780,627,828,944,711,787,963,739,816,988,719,785,1042,850]),(17948,[864,870,1064,1243,1317,1062,1183,807,744,602,639,608,553,716,959,848,1190,1289,669,721]),(17127,[1097,594,774,1189,450,1346,587,872,851,970,1224,901,496,1336,442,490,715,855,1364,574]),(14838,[461,946,1153,131,282,756,1090,861,727,842,559,1173,254,649,757,358,750,1132,839,1118])],[(16001,[762,571,743,714,898,936,851,557,786,957,645,891,955,717,670,952,764,784,996,852]),(15070,[770,687,729,408,944,1078,1273,1317,571,349,473,621,1104,1354,649,507,349,386,620,881]),(16527,[1056,1170,1352,652,1382,145,317,903,327,904,740,956,757,947,656,905,749,617,1064,928])],[(16044,[899,1009,981,851,559,858,747,812,857,671,828,697,1006,570,739,910,641,782,803,824]),(14446,[561,435,751,656,878,835,417,966,810,724,1094,552,853,425,528,570,1250,584,599,958])],[(16081,[948,942,959,836,524,853,777,847,874,705,788,702,1017,573,699,950,682,798,817,790])]]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 600 20 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 360000 787 12387380 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 360000 787 12387380 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 360000 787 12387380 cN2 5 9 = true := by decide
private def cW2 : List (Nat × Nat × Nat) := []
private def cP3 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,15,20]
private def cSh3 : List (List Nat) := [[11,0,1,1,0,2,3,4,5,6,7,8,7,2],[0,11,0,1,1,6,2,3,4,5,11,7,8,3],[1,0,11,0,1,5,6,2,3,4,10,11,9,4],[1,1,0,11,0,4,5,6,2,3,9,10,10,5],[0,1,1,0,11,3,4,5,6,2,8,9,11,6],[2,6,5,4,3,11,0,1,1,0,2,3,7,7],[3,2,6,5,4,0,11,0,1,1,6,2,11,8],[4,3,2,6,5,1,0,11,0,1,5,6,10,9],[5,4,3,2,6,1,1,0,11,0,4,5,9,10],[6,5,4,3,2,0,1,1,0,11,3,4,8,11],[7,11,10,9,8,2,6,5,4,3,11,0,2,7],[8,7,11,10,9,3,2,6,5,4,0,11,6,11],[7,8,9,10,11,7,11,10,9,8,2,6,11,2],[2,3,4,5,6,7,8,9,10,11,7,11,2,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(4,10,11,20000),(1,10,11,20000),(4,10,11,20000),(1,10,11,20000),(1,10,11,20000),(1,11,12,20000),(1,11,12,20000),(4,10,11,20000),(4,10,11,20000),(1,11,12,20000),(1,11,12,20000)],[(2,10,11,20000),(2,10,11,20000),(5,11,13,20000),(9,10,13,20000),(5,11,13,20000),(9,10,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(5,11,12,20000),(10,11,13,20000),(10,11,13,20000),(5,11,12,20000),(5,11,13,20000),(9,12,12,20000),(9,12,12,20000),(2,10,11,20000),(2,10,11,20000),(9,10,13,20000),(10,11,13,20000),(10,11,13,20000),(9,10,13,20000)],[(3,10,11,20000),(3,10,11,20000),(8,10,13,20000),(9,11,13,20000),(9,11,13,20000),(8,10,13,20000),(8,12,12,20000),(4,11,12,20000),(4,11,12,20000),(8,12,12,20000),(3,10,11,20000),(3,10,11,20000),(8,10,13,20000),(8,10,13,20000),(9,11,13,20000),(4,11,12,20000),(4,11,12,20000),(9,11,13,20000)],[(4,10,11,20000),(4,10,11,20000),(7,10,13,20000),(8,11,13,20000),(8,11,13,20000),(7,10,13,20000),(7,11,12,20000),(7,11,12,20000),(4,10,11,20000),(4,10,11,20000),(7,10,13,20000),(7,10,13,20000),(8,11,13,20000),(7,11,12,20000),(7,11,12,20000),(8,11,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : List (Nat × List Nat) := [(194965,[6976,10886,7829,6401,8518,8500,7203,8590,6413,8407,5809,9836,10116,7551,7575,8498,7316,8745,8030,9473,8756,7404,6834,9299]),(209643,[10201,6377,12828,5319,7594,9609,7404,12428,6715,8052,5980,5888,10507,12190,7058,6602,7988,6842,8398,8924,12408,9363,15177,5791]),(192715,[6154,6196,4900,10699,11209,9855,11626,10418,3854,8277,6932,4817,4786,5838,7738,3733,11472,8252,9728,11104,5941,9934,8714,10538]),(192008,[6305,7121,5016,11531,10519,9544,11479,11420,5854,8341,5881,4098,4611,5339,9020,3827,9488,6315,8385,12141,6130,10832,8399,10412]),(202717,[12035,5564,11445,5806,8201,8497,7426,11295,6171,8667,5689,4947,10911,11170,7037,7109,6258,5946,9154,8080,11796,7545,15014,6954]),(189503,[4737,7052,7592,10323,10122,5754,7439,5030,9202,5825,12266,9503,7599,4830,8275,7983,8398,5107,7272,10165,14394,5499,9740,5396]),(201327,[7143,8282,11015,10857,7057,10464,9156,6337,8064,8054,10037,6563,10953,11035,5735,8009,9017,3393,8834,3727,10195,11279,3465,12656]),(221574,[7964,9454,7833,12594,6139,5491,6303,11365,13082,11702,8345,12800,7620,9312,6282,5220,9133,12035,10801,7787,9317,8105,10882,12008]),(208121,[9524,9066,2508,3749,2937,8276,11506,5876,10174,12147,10432,8034,9692,9041,8786,10976,11586,6729,9057,11048,8460,11048,9705,7764]),(196040,[10423,4666,8696,5200,10786,3852,8963,9293,9600,3045,9928,9501,6069,10283,5759,12649,5457,9159,8760,10563,5312,9974,6734,11368]),(217897,[7985,10627,9686,8506,15845,11596,10924,6709,9683,14179,10321,11441,7150,11351,7320,8619,6585,6087,7339,8593,5054,7600,9407,5290]),(182745,[11380,12293,8864,9902,2585,8290,8258,6702,3838,6711,8611,8542,172,9771,10643,9144,6384,7769,8759,5662,7551,5262,8186,7466]),(206947,[7228,10330,9823,7324,13628,13052,8125,4964,10424,12704,11325,9783,6935,12523,7153,6261,5628,8091,4765,8935,3175,7195,10464,7112]),(179285,[3299,6993,6155,10318,9497,3607,8053,4184,8899,4925,11732,9503,8769,5794,8246,6666,6825,5597,6712,9507,13657,7051,9836,3460])]
private def n3_1 : List (Nat × List Nat) := [(191567,[6768,10061,9042,5535,7599,8103,8453,7585,7695,9172,5544,9266,8679,6957,6524,8903,8190,8487,6743,9109,7991,7621,7640,9900]),(206352,[12402,5452,10968,6725,7202,10588,6635,11714,5872,8712,6506,6155,10390,11409,5793,7084,7370,7109,7671,9661,12320,7662,14627,6325]),(189952,[4869,6473,3405,10771,11286,10208,10527,11512,4668,7603,5815,4908,4827,5934,8869,5524,10250,6209,9110,9602,6371,11330,9297,10584]),(194432,[5455,7817,4829,10534,10804,9051,12351,12636,5621,7220,6754,4142,5055,5765,8960,4052,10885,7001,8869,10934,5684,10526,9098,10389]),(207597,[8812,4938,9899,5569,10603,5128,9776,10174,9349,3563,10219,10205,6047,11592,6468,13265,5962,9997,11092,12093,6394,11369,5909,9174]),(185451,[4819,8518,7817,10389,9334,4095,8569,5065,9083,4795,12408,8322,8668,4755,6019,7892,9597,6702,7144,9121,13024,4703,9980,4632]),(200820,[8038,7634,10601,10197,7269,12114,8193,4650,9868,7639,9274,5146,10651,12125,4801,7333,10571,4793,10858,5130,10115,9578,2426,11816]),(217244,[8263,7285,6450,12251,7877,5550,5992,8465,10960,12516,8184,12646,6914,8669,6586,7952,6876,11387,12843,5543,9215,7666,12309,14845]),(224681,[12120,12341,2053,6530,5385,7704,11161,7538,8762,11500,11955,7482,11480,8362,10667,11576,10345,7999,8075,11467,10649,12007,8947,8576]),(207374,[7618,6194,8209,6119,9765,10145,14967,6852,10525,6215,7260,7168,9956,9205,13936,6934,6655,15458,8529,4083,9822,4475,7708,9576]),(214413,[9171,12189,10049,8783,15117,11828,9994,7611,11019,14180,12743,9804,7489,10004,7318,7665,3693,5493,5312,9143,4100,7044,9486,5178]),(182673,[12644,12333,9065,10305,3543,8126,8050,5020,5257,5161,7047,9834,0,10356,11555,8142,6998,6281,7097,5716,7407,7597,8129,7010]),(196278,[8954,9262,10207,9151,6714,9192,9000,9022,9643,5745,10815,8275,12729,10224,5890,3790,11053,2643,7891,2375,8823,10391,2889,11600])]
private def n3_2 : List (Nat × List Nat) := [(191952,[6568,9982,8466,6210,8110,8010,8089,6716,6802,8703,4862,9184,9155,8031,7134,9175,7432,9063,7725,9097,8474,7730,7421,9813]),(213272,[12229,7157,12569,6643,8828,8336,8249,11356,5509,8526,5957,6310,11028,10801,7143,6699,7608,6836,8263,8733,12418,9500,15711,6863]),(192165,[5018,6336,4559,10232,10690,11641,9026,10643,4782,7544,7362,4422,5075,5527,8733,3873,9871,8072,9086,11611,6025,11585,9397,11055]),(218377,[12095,9941,3243,4610,5569,7329,11244,5005,8026,11647,13016,8148,11331,7706,10595,10176,11692,8852,8394,10480,8015,10807,10356,10100]),(207136,[9866,5268,8748,5641,10954,7098,8634,11182,10589,2681,10435,10795,5552,10144,5414,13865,6430,9109,9181,11426,6804,11172,6530,9618]),(184083,[5326,8139,8233,9451,10560,2808,8069,4565,8910,5155,12069,7472,7725,4018,8203,7994,8483,5403,8648,8984,13423,3843,9912,6690]),(211937,[10056,11022,10148,13267,8124,11311,9283,6806,9698,7947,9785,5091,11624,9638,5232,9788,9163,4102,7679,4921,11107,10954,3080,12111]),(221067,[6803,10579,8512,11338,5565,8066,5548,9506,14167,9409,8518,11034,7947,8779,6545,5855,7087,12621,14357,7745,8262,8765,12138,11921]),(185408,[10443,8108,10063,6861,10062,5811,4017,8348,9521,11433,7990,5239,6209,2360,7061,9802,11054,12113,5575,2309,6558,11842,7415,5214]),(210435,[8037,5365,8465,6811,8310,13257,14483,8907,12292,5415,6855,9328,10322,7068,14464,7555,5694,13179,7107,4766,10869,6918,7032,7936]),(203783,[5415,6157,9929,12766,5817,7933,7393,10354,8744,7905,6610,8852,12464,8347,12025,14640,12303,6251,7438,8784,1806,4826,10041,6983]),(214912,[7594,7958,6343,12326,6107,5472,5170,11332,13640,12011,6652,13596,6712,9518,6722,5506,7600,9936,11179,6804,9110,8655,11709,13260])]
private def n3_3 : List (Nat × List Nat) := [(189972,[6815,9422,8849,5674,7357,8547,7519,7185,6842,8519,5765,9726,9242,7097,7855,8151,6400,8434,7516,9185,8290,8284,7173,10125]),(200630,[13446,5419,9948,6334,8301,9158,6984,10944,5721,7272,5099,7568,11023,11042,5920,6153,7888,5926,8374,7572,10747,7922,15510,6359]),(221165,[7872,7981,8261,12924,5016,7788,6829,9533,13226,12418,8102,12661,6112,8683,5714,6380,7511,12211,11499,8620,9579,8550,11226,12469]),(210198,[9828,8441,1996,3600,5023,6735,11037,5114,8358,11713,10999,8041,10641,9579,10360,11400,12414,7423,10277,9052,7949,10745,10493,8980]),(212340,[9612,6567,9586,6785,10400,5494,7892,12560,10444,3890,11716,8169,6960,11077,6590,13352,5916,9929,6621,13417,7287,11734,5799,10543]),(191100,[2988,8926,7990,10034,9471,7388,7124,2695,10305,3160,12121,7261,8957,5694,7304,8029,7040,8286,9788,10738,12435,6995,11509,4862]),(204839,[8141,8564,10430,10320,8036,10738,9575,6990,6188,6378,12282,9079,12670,10765,4157,5847,11612,5806,9935,3531,8813,9981,3725,11276]),(215687,[7881,6532,14390,12135,5851,10975,7332,7901,9595,8124,6721,8137,11160,6090,13101,12831,12447,7701,8761,11431,2820,5701,9580,8490]),(175684,[9209,7007,8285,6570,8265,6940,4204,8790,8349,10721,8401,5731,6806,3060,4708,9101,10991,13134,5911,2108,5821,11655,6841,3076]),(188904,[8480,7776,9718,9759,9806,2947,4766,6452,7791,11874,5862,4233,9229,7799,8552,8518,9038,14270,7646,5245,7813,13607,4997,2726]),(214807,[11155,9600,3965,3995,4140,6863,11437,6263,10092,12551,10840,8502,10244,7196,12842,10447,10210,5137,12751,10424,8410,12036,8747,6960])]
private def n3_4 : List (Nat × List Nat) := [(191992,[6798,9898,8145,5876,7784,8286,7987,8792,6751,9280,5648,10033,9115,7997,7239,8049,7888,8439,7512,9591,9072,7003,6077,8732]),(203831,[7564,7986,10270,10567,7289,11147,9359,7351,7996,7275,10503,7913,11344,10872,5115,7970,10377,3408,10374,2916,9935,10523,3585,12192]),(216976,[7287,8616,7133,12773,5315,5611,5848,10711,13579,11696,7695,11357,6793,10458,6496,5875,8313,12048,10783,8210,9572,7703,10730,12374]),(210549,[10167,10596,3271,3189,4203,7731,9631,5018,10047,10327,11014,8089,11401,7950,11312,9424,10842,7109,10310,10252,7022,11959,10793,8892]),(200087,[12015,5601,8671,6133,9655,5645,9040,10030,9697,1901,10813,11334,6714,8944,4305,11042,6657,9847,6507,11808,5068,10831,6842,10987]),(184802,[4047,6634,6537,10113,8944,7082,7265,4901,9742,5500,12331,8392,7125,5588,6588,8583,8244,5690,7310,10689,14402,5158,9569,4368]),(192146,[10975,11687,8154,9952,3529,10780,8235,7551,2556,6214,9933,10772,1348,9428,10351,9496,6245,8997,10031,5374,7742,7487,8797,6512]),(210848,[6173,5272,11701,13251,6582,9031,7602,8376,8065,9196,6663,9646,11872,8252,11526,13992,12895,7178,7279,11529,2832,4839,9675,7421]),(215247,[8402,6552,8740,7154,9390,14135,12965,7911,12912,5153,5642,8863,9967,6492,13361,8517,7083,13969,5507,5595,11557,9086,7952,8342]),(198542,[11368,3951,9153,6766,9296,4940,8392,10798,9225,3803,11751,11123,8131,9696,6999,9982,2958,9249,8971,13254,4867,11321,4556,7992])]
private def n3_5 : List (Nat × List Nat) := [(196907,[7322,10541,8770,6411,8327,8747,7626,8489,6588,9144,6319,9304,9595,6672,7366,8787,7266,9156,8127,9822,9332,7202,6342,9652]),(205705,[12571,5915,12543,6119,7505,9087,8395,10020,6669,8794,5618,4437,10426,10163,5633,7597,7015,6908,9283,8768,11714,7937,15265,7323]),(192366,[5443,6532,5510,10450,10690,10459,9791,11137,4648,8006,7205,4371,4975,6342,9278,2932,10659,7343,9015,12165,5589,11266,8481,10079]),(189008,[7059,6538,4783,11180,10576,9992,11165,10986,5790,8460,6551,3435,4966,5254,8433,3355,9200,6956,10950,12048,5333,9497,7334,9167]),(203956,[13777,6402,11317,6456,8737,8052,7891,10207,6443,7883,4970,5217,11440,10195,6495,6596,7135,6125,9633,8174,11374,6700,15132,7605]),(190559,[4764,7263,9000,9971,10230,6382,6609,4198,10028,6124,13097,7008,6480,4109,8680,8325,8498,6043,8538,10500,14794,4927,9263,5728]),(197007,[9686,9660,10956,11057,6732,9135,8901,6373,10110,6045,9485,6699,12070,10564,4905,5181,12045,3564,8124,3347,8581,9721,2383,11683]),(207973,[9519,11883,9341,7187,15331,10262,9463,6765,10041,12397,11120,11331,8041,10203,7717,6202,4272,5696,7623,7830,3154,7481,9698,5416]),(203227,[7508,10214,9555,7835,13479,9926,11981,6473,10078,15062,9827,9038,5566,12213,6157,8817,5570,5771,4560,8042,4733,5497,9037,6288])]
private def n3_6 : List (Nat × List Nat) := [(194668,[7385,10815,7973,5805,8615,8440,7344,8604,6821,8611,6047,9232,9545,7572,7089,8462,8122,9258,7983,9243,8851,6613,6564,9674]),(208482,[12202,6037,12467,5840,7707,9934,7815,10971,5711,8457,6617,5858,11140,9883,6383,6692,6555,7103,9623,9125,11627,8326,15443,6966]),(185702,[6226,7183,5021,9763,10263,9693,11873,10669,5461,7170,6589,3709,4361,3574,7771,4250,9774,7423,10887,9576,4369,9936,9487,10674]),(194819,[7198,7728,4322,11373,10945,10382,10735,11703,5695,7405,6486,4027,4837,5690,8592,3613,10708,7337,9517,11907,5828,10227,8343,10221]),(204183,[9948,4945,10921,4393,10852,4010,8496,10718,10640,3779,9593,9163,4835,11121,7557,12555,7410,8153,11322,11662,6515,10201,5365,10029]),(194215,[6480,7963,8222,10687,10546,5243,6881,4859,9406,5865,13173,7832,7366,3446,8799,7583,9504,6645,6406,10782,15075,4621,9524,7307]),(208974,[9176,6165,8368,7464,8478,10771,16577,10442,12918,7391,5893,9792,9342,6897,12077,7439,7451,11316,7853,5218,11156,5998,5184,5608]),(184061,[9470,11260,6772,9587,3137,9066,7112,9442,2661,6221,10283,8536,2044,12628,11390,9716,6099,7998,8082,4665,7727,5210,8291,6664])]
private def n3_7 : List (Nat × List Nat) := [(198053,[7259,10863,7744,6386,9269,8770,7191,8704,6371,8328,5887,10084,9705,7987,7401,8748,8904,9010,7463,9150,9441,7344,6849,9195]),(216605,[12538,6285,12939,7210,8314,9479,8687,10915,4729,8931,6509,5797,11082,10966,6144,7679,8229,7524,9689,9659,12471,8906,15300,6623]),(186036,[5236,7552,5465,10799,9922,8344,12179,10601,5156,7680,5859,4578,5509,4929,8185,3006,8851,7135,10455,11063,4327,10917,8803,9485]),(218255,[12174,10155,2200,4843,5771,7113,8752,6936,8452,12083,11968,7607,11518,8431,12996,10112,10943,5998,10045,10775,9315,12362,9028,8678]),(210551,[10207,7820,10687,6544,10657,4686,9549,9626,11301,2925,8458,7889,5682,10811,6019,13118,6859,10727,9608,12834,6765,11710,6304,9765]),(182912,[8827,5482,7279,6980,9996,6812,4114,8670,6456,11769,8881,4677,6895,5711,6744,11281,9202,13490,10478,2035,7246,9598,6248,4041]),(202807,[6733,7482,12044,12701,4880,8823,6903,9109,8924,7687,6532,8741,11735,5452,10953,13885,11158,5649,5411,9462,2526,6535,10409,9073])]
private def n3_8 : List (Nat × List Nat) := [(200710,[7633,10266,8856,6455,9078,9648,7193,8539,7158,8766,5800,10662,9132,6370,8041,9302,7825,8273,9750,9475,9094,8336,6629,8429]),(206487,[13640,6895,12146,7279,8454,7381,9589,10079,5819,8303,4998,7102,11120,9851,5291,6031,8836,6894,8897,8446,11163,8254,14861,5158]),(222951,[8508,7955,7592,13131,7148,5394,5326,10553,13381,12029,7304,13223,7658,10087,9259,4766,7241,11088,13059,7246,9484,8535,10451,12533]),(209320,[11542,8931,4362,2784,3046,7306,10038,4819,9751,12457,11985,7505,9869,7385,12530,8103,11637,7666,10053,11622,7817,10744,8526,8842]),(204901,[6125,6924,10627,13080,6418,6716,7060,9831,8752,8214,6593,9199,12868,7358,13250,13997,11586,5820,6966,8579,2132,5143,10156,7507]),(175230,[8470,5074,7829,7624,8391,6648,3753,7143,9131,11395,5435,5453,6026,6824,6621,9031,9696,12022,5705,3283,7118,12993,6242,3323])]
private def n3_9 : List (Nat × List Nat) := [(190647,[7411,9046,7669,6194,7661,9338,6380,8452,7123,9219,5649,9167,9302,7340,7355,8679,7372,8622,8456,9527,8939,6948,5738,9060]),(199773,[8825,8597,10070,10884,8243,9848,9565,6377,8080,6520,10389,8156,12117,9986,5130,6624,9678,3213,8028,2679,9418,10672,3630,13044]),(227102,[7932,8374,6078,13876,6910,7305,5579,11703,13769,11876,7148,14038,7209,9033,7713,7399,7118,10479,12594,7563,10147,9406,11609,12244]),(186001,[11910,12475,8205,8623,3715,10038,5964,6470,5627,4617,7348,9725,426,11149,12037,9087,7874,6302,7676,5198,7824,7644,8900,7167]),(205652,[8564,4238,7478,7845,9085,12672,13893,7121,10366,6565,7856,8059,10630,7774,13511,7318,4336,14327,4557,4959,9927,6061,8026,10484])]
private def n3_10 : List (Nat × List Nat) := [(193231,[8243,9774,7582,7160,8104,9242,6177,9291,7796,8586,7130,8461,9978,8395,7425,7458,7835,9136,8950,9757,8403,6125,4990,7233]),(195896,[9052,6249,10813,4205,6986,7621,7601,12774,6645,7667,5038,6096,11561,11901,6102,6064,7950,5233,7530,6838,11508,8650,15624,6188]),(179368,[4472,6778,9095,10251,7308,2977,9113,5550,8624,6791,13810,9612,7975,4004,7461,6041,6008,6720,5601,9950,12889,4149,9010,5179]),(227428,[7903,14217,9175,10476,15342,12396,10106,8549,11521,13564,10321,6221,6839,12666,7175,10318,6522,6866,4905,10315,6521,8613,9712,7185])]
private def n3_11 : List (Nat × List Nat) := [(202731,[8940,9125,7835,7233,10974,8098,6530,8009,5727,8569,7197,10035,9699,9477,9353,7640,9041,9644,9854,8647,8952,7254,6577,8321]),(209806,[6890,4935,10837,4682,9346,5288,7859,14200,8547,4816,13101,8381,6011,11871,9450,12951,5258,8503,7740,12317,8467,12010,5051,11295]),(201951,[7547,8354,7298,6941,8599,11793,13164,6834,13008,4313,6117,5323,10882,8436,10888,8187,5225,14593,9524,4855,8235,4616,8851,8368])]
private def n3_12 : List (Nat × List Nat) := [(205200,[9136,11538,7448,9308,8033,9483,8193,9882,6838,9305,8366,8196,9645,7460,6789,9477,8123,9237,6667,9553,9420,7357,6378,9368]),(189507,[4561,7536,6530,9344,11273,6694,2453,5199,10590,5315,11806,7899,8330,7432,10698,5317,11139,7120,6209,12211,14426,3592,8109,5724])]
private def n3_13 : List (Nat × List Nat) := [(207493,[6479,10568,10164,7071,9293,8526,8466,8004,6164,8553,7693,11420,9106,7948,8811,8084,9328,10451,9220,8708,8488,9227,7468,8253])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 6400 24 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 40960000 8369 1680963864 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 40960000 8369 1680963864 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 40960000 8369 1680963864 cN3 5 9 = true := by decide
private def cW3 : List (Nat × Nat × Nat) := []
private def cP4 : List Nat := [0,1,2,3,4,5,6,7,8,9,11,12,15,20]
private def cSh4 : List (List Nat) := [[11,0,1,1,0,2,3,4,5,6,8,9,7,2],[0,11,0,1,1,6,2,3,4,5,7,8,8,3],[1,0,11,0,1,5,6,2,3,4,11,7,9,4],[1,1,0,11,0,4,5,6,2,3,10,11,10,5],[0,1,1,0,11,3,4,5,6,2,9,10,11,6],[2,6,5,4,3,11,0,1,1,0,3,4,7,7],[3,2,6,5,4,0,11,0,1,1,2,3,11,8],[4,3,2,6,5,1,0,11,0,1,6,2,10,9],[5,4,3,2,6,1,1,0,11,0,5,6,9,10],[6,5,4,3,2,0,1,1,0,11,4,5,8,11],[8,7,11,10,9,3,2,6,5,4,11,0,6,11],[9,8,7,11,10,4,3,2,6,5,0,11,5,10],[7,8,9,10,11,7,11,10,9,8,6,5,11,2],[2,3,4,5,6,7,8,9,10,11,11,10,2,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(4,10,11,20000),(4,10,11,20000),(1,10,11,20000),(5,12,13,20000),(5,12,13,20000),(8,11,12,20000),(8,11,12,20000),(9,10,12,20000),(9,10,12,20000),(5,12,13,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(5,12,13,20000),(1,10,11,20000),(1,10,11,20000),(9,10,12,20000),(1,10,12,20000),(1,10,12,20000),(9,10,12,20000),(4,10,11,20000),(4,10,11,20000),(8,11,12,20000),(2,11,12,20000),(2,11,12,20000),(8,11,12,20000)],[(2,10,11,20000),(2,10,11,20000),(5,10,13,20000),(6,11,13,20000),(5,10,13,20000),(6,11,13,20000),(9,11,12,20000),(9,11,12,20000),(5,10,12,20000),(5,10,12,20000),(2,10,11,20000),(2,10,11,20000),(5,10,13,20000),(5,10,12,20000),(5,10,12,20000),(5,10,13,20000),(6,11,13,20000),(9,11,12,20000),(9,11,12,20000),(6,11,13,20000)],[(3,10,11,20000),(3,10,11,20000),(5,11,13,20000),(9,10,13,20000),(5,11,13,20000),(9,10,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(8,12,12,20000),(4,10,12,20000),(4,10,12,20000),(8,12,12,20000),(3,10,11,20000),(3,10,11,20000),(9,10,13,20000),(4,10,12,20000),(4,10,12,20000),(9,10,13,20000)],[(4,10,11,20000),(4,10,11,20000),(4,10,11,20000),(4,10,11,20000)],[],[],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[]]
private def n4_0 : List (Nat × List Nat) := [(50368,[2506,1735,1718,2234,2371,2120,1719,2054,2287,2623,1355,2222,1785,2310,1560,2246,2186,2122,1923,2517,2042,2202,2405,2126]),(44679,[2188,2170,1950,969,736,1387,1895,1991,2735,1400,1588,1490,1704,2434,1696,1586,1368,2363,2819,2069,3366,826,1974,1975]),(49503,[2803,3369,1817,2161,2227,2428,2801,1379,938,1350,1465,2003,2480,2505,1646,1436,3155,2853,1128,1134,2348,2075,2177,1825]),(50375,[2949,2868,2179,2294,2320,2733,2764,1414,1001,1236,1713,2115,2382,3349,1811,1870,3184,2529,1080,1243,2145,1638,1712,1846]),(43875,[2410,1929,1765,1098,911,1585,1376,2019,2500,1045,1817,1234,1873,2855,1762,1458,1318,1860,3096,1993,2941,1289,1846,1895]),(50639,[1588,1713,1717,1183,2907,1829,2765,3195,2590,1550,2243,1888,1696,1691,1939,1609,3183,3024,2335,2849,1606,2785,482,2272]),(51403,[1631,1526,3104,2638,1404,1797,2956,839,2045,1663,2058,1502,2620,1884,1735,2468,2639,2231,2930,2916,871,2019,2942,2985]),(49069,[1497,781,2420,1802,2671,2342,2360,2465,2134,1990,2437,1998,2070,2015,1714,2647,1601,2630,2581,409,2081,2822,3017,585]),(58366,[3136,2783,2345,2872,1576,2073,2606,2825,1196,2839,3402,2758,1666,2283,2106,1927,1408,2980,3012,3043,2566,2660,2423,1881]),(55863,[3210,1506,1947,2263,2526,2367,2349,1798,2708,2396,2198,2665,2625,1036,2980,2290,2226,2028,2680,1040,3266,2073,1938,3748]),(53416,[1216,3106,2174,2982,2893,4034,838,2236,2801,646,1938,2587,1879,1860,2763,2369,1674,2238,2362,2723,2117,1606,2540,1834]),(51032,[1230,2740,1669,1468,3074,886,1156,2039,1424,2720,2676,948,1974,2940,3505,2391,2450,1856,1742,2015,2209,2215,3066,2639]),(45076,[2275,2063,2518,2039,1693,1123,1545,1021,1616,2260,1600,3413,1968,1237,3414,2170,2366,775,1981,2477,1751,2482,966,323]),(50545,[1929,1822,1587,1538,2449,1904,2685,3427,2517,1142,2091,1534,1221,1704,2494,2082,2901,2788,1981,2681,1505,3366,846,2351])]
private def n4_1 : List (Nat × List Nat) := [(50885,[2723,1593,1870,2133,2240,2135,1935,2248,2390,2176,1788,2385,1986,2180,1674,2242,2115,2025,1425,2686,2077,2019,2610,2230]),(45349,[2465,1856,2206,1381,868,1382,1615,2128,2783,1017,2094,1253,2096,2841,1865,1590,1361,2142,2695,2047,3174,923,1779,1788]),(50973,[2888,2938,2191,2017,2217,2833,2428,1489,797,1549,1873,1927,2729,3162,1417,2334,3597,2284,1473,1364,2406,1902,1659,1499]),(51083,[2703,3071,2334,1821,2255,2782,2849,1467,938,1587,1526,2295,2354,3300,1448,2178,3393,2342,1403,1185,2410,1890,1756,1796]),(55980,[3056,1441,1998,2412,2340,2363,2149,1397,2863,2776,2344,2293,2923,1273,3161,2509,2364,2316,2421,1189,3426,2265,1463,3238]),(51249,[1465,1281,2205,1359,3050,2034,2718,2981,2332,1814,2169,1674,2144,2012,2224,1753,2824,2822,2111,3313,2057,2663,294,1950]),(52508,[1835,1783,2895,1913,1478,2026,2976,1010,2176,2013,1873,1703,2601,1892,1848,2299,2707,2297,3417,2756,692,2166,3095,3057]),(47125,[1395,727,1701,1965,2684,2225,2588,2234,1851,1909,2485,2343,1825,1625,2053,2548,1510,2872,2370,760,1748,2021,3042,644]),(57115,[2843,2555,2295,3652,1358,2106,2476,2946,1091,2627,3355,2245,1626,1983,2518,1770,1562,3269,2595,2986,2510,2416,2423,1908]),(43999,[2694,2287,2085,2147,1411,1230,1816,1288,1967,1873,1161,2727,1283,1517,3576,1498,2181,815,1812,2058,1214,3121,1560,678]),(52551,[792,3240,1999,2745,2652,3803,897,1677,3120,1028,1868,2853,1631,2108,2408,2041,1874,2319,2351,2621,2309,1838,2364,2013]),(53865,[1629,3501,2609,2531,3435,3811,1625,2152,2685,1229,1145,1890,1626,1765,2267,2232,1389,1590,2865,2588,2595,2148,2705,1853]),(50858,[1300,1779,2465,2716,1533,1736,3159,412,2183,1829,1918,1457,2241,1791,1463,2571,2592,2100,3088,2898,1087,2516,2876,3148])]
private def n4_2 : List (Nat × List Nat) := [(51595,[2726,1711,1960,1947,2248,2283,1909,2129,2589,2570,1599,2362,1994,2519,1934,2163,2096,2178,1572,2581,1949,2059,2459,2058]),(45202,[2372,2187,2074,842,1002,1445,1420,2087,2416,1372,1666,1402,2009,2765,1671,2130,1226,2274,3193,2104,3058,881,1644,1962]),(50437,[2929,3150,2210,1957,2558,2663,2746,1665,637,1245,1229,1932,2394,2949,1731,2017,3057,2663,1543,1045,2095,2049,1960,2013]),(57651,[2557,2590,2678,2939,1715,2218,2752,2528,1110,3062,3215,3023,1468,2638,2216,1630,1216,2852,2857,2982,2788,2620,2077,1920]),(55047,[2764,1764,1946,2230,2142,2353,2236,1512,2573,2885,1872,2393,2587,994,3086,2717,2280,2437,2470,1165,3474,2237,1499,3431]),(50083,[1696,1453,1782,1805,3198,1678,2799,2984,2317,1551,2000,1478,2128,1434,2078,1458,2539,3171,2038,3205,1918,2720,591,2062]),(51552,[1621,1528,2834,2636,1062,2069,2889,876,2418,1835,2345,1521,2568,1849,1941,2083,2845,2232,2692,2850,908,2142,3060,2748]),(49133,[1651,959,2013,2289,2516,2174,2412,1832,2575,1987,2957,2143,2298,1916,1509,3068,1440,2629,2119,749,2225,2720,2647,305]),(44124,[2489,2212,2187,2078,2374,2909,1644,1756,1830,3040,3483,1299,1426,1475,959,1720,1551,1245,1563,1536,643,1250,857,2598]),(45253,[2578,2305,2448,1783,1650,1476,2073,1477,1835,1793,1512,2757,1595,1171,3529,1950,2133,485,1912,2326,1527,2922,1392,624]),(49776,[1334,2492,1427,1146,3184,701,1086,2075,1089,2666,2869,1042,2149,2572,3187,2298,2351,1732,1756,2274,2096,2005,3592,2653]),(47575,[1440,534,1843,2181,2688,2007,2773,2124,2157,1308,2919,2699,1722,1811,1730,2677,1385,2475,1746,772,2323,2158,3235,868])]
private def n4_3 : List (Nat × List Nat) := [(51041,[2366,1738,2242,2180,2343,2034,1513,2258,2261,2557,1325,2525,2087,2239,1758,2144,2201,2359,1721,2565,2037,2038,2382,2168]),(43811,[2175,1896,1956,1504,1030,1307,1273,1881,2443,1108,1614,1274,2011,2942,2035,1609,1088,2459,2911,1965,2820,970,1537,2003]),(49088,[1466,724,2318,1906,2751,2275,2798,2337,2191,2072,2262,2038,1816,2131,2106,2771,1423,2813,2312,625,2034,2296,3031,592]),(57214,[2649,2689,2606,3220,1630,2004,2495,2844,1096,2585,3036,2580,1293,2445,2203,1671,1324,3049,2802,2764,2756,2881,2331,2261]),(54422,[2997,1241,1461,2742,2277,2515,2124,1380,2749,2751,2171,2096,2669,1444,3192,2084,2386,2148,2440,1133,3285,2218,1641,3278]),(51189,[1779,1532,1553,1530,2937,1910,2815,3186,2735,1506,2462,1572,1563,1924,1836,1605,3310,2508,2238,3080,2097,2644,804,2063]),(52240,[1687,1668,2843,2056,1196,2131,3161,790,2488,1998,2174,1857,2239,2195,1490,2349,2826,1985,3043,2833,1096,2170,3061,2904]),(52407,[1682,2266,1260,1723,1710,2568,2975,3670,1865,2667,1703,2814,4037,2446,2423,2179,1350,1101,2514,2066,1369,1755,1967,2297]),(46579,[2343,2568,2678,1591,2339,2715,1993,1843,2139,2911,2801,1493,1372,1504,1606,2623,647,2013,1110,1589,906,1666,1188,2941]),(50982,[1634,2826,1139,3367,1758,1151,2775,3830,2203,2323,1439,2322,3685,2213,1770,2461,1503,1089,2323,1479,1384,2058,1884,2366]),(57624,[2993,2649,2365,2664,1313,2347,2742,2550,1646,3149,3511,2786,1447,2764,2024,1240,1572,2696,2623,3010,2871,2600,2448,1614])]
private def n4_4 : List (Nat × List Nat) := [(50453,[2553,1601,1941,2332,2218,2119,1591,2285,2199,2461,1401,2238,2001,2233,1810,2053,2339,2134,1756,2653,1992,1958,2568,2017]),(52574,[1739,1735,2930,2074,1529,2036,3172,677,2597,1877,2187,1778,2633,2274,1747,1990,2527,2233,3033,2691,736,2249,3141,2989]),(47485,[1422,705,2045,2171,2483,2031,2577,2239,1930,1999,2390,2093,1926,1668,1761,2734,1503,3045,2126,640,2102,2309,2958,628]),(57872,[2947,2414,2475,2930,1619,2422,2243,2796,1110,2661,3610,2500,1775,2722,2337,1485,1558,2650,2960,2990,2601,2814,2339,1914]),(55599,[3109,1418,1560,2202,2161,2522,2189,1553,2862,2756,2428,2598,2373,1370,3047,2564,2726,1992,2587,1188,3374,1988,1761,3271]),(51369,[2180,1750,1570,1070,3090,1853,3154,3147,2671,1277,2433,1739,1843,1436,1671,1990,2671,2671,1985,3245,2037,2660,986,2240]),(51075,[1377,2701,1839,819,2809,1132,1137,2202,1057,2643,2835,1438,1970,2307,3538,2943,2243,2381,1601,2341,1813,1949,3145,2855]),(52006,[1410,2216,1486,2766,1681,2037,2862,3637,1998,2132,1430,2876,3647,2740,2625,2460,1234,1269,2255,1902,1343,1655,1720,2625]),(43685,[1977,2272,2342,2341,2318,2862,1443,1948,2047,3699,2964,955,1705,1339,1395,1165,1588,1645,1428,1237,844,1164,948,2059]),(55335,[3258,1489,2147,1786,2461,2563,2139,1975,2363,2712,2128,2518,2361,1009,3127,2455,2610,1767,2884,1174,3326,1745,1844,3494])]
private def n4_5 : List (Nat × List Nat) := [(50641,[2439,1732,2309,1917,2242,2262,1885,2362,2198,2484,1464,2184,2155,1955,1748,1867,2000,2106,1401,2605,2261,2206,2622,2237]),(42560,[1760,1902,1777,1200,677,1382,1469,1914,2095,1219,1381,1464,1792,2605,1872,1529,1020,2422,2719,1990,3092,1305,1701,2273]),(49199,[2726,2753,2186,2350,2151,2785,2384,1673,482,1000,1546,1828,2767,2877,1818,1995,2951,2606,1139,1137,1988,2221,1714,2122]),(49710,[2922,2773,1815,2026,2041,2994,2334,1387,542,1234,1664,1953,2806,2901,1654,2245,3073,2636,1323,1372,2115,2329,1719,1852]),(43194,[1925,2053,1785,1003,767,1707,1544,1708,1992,1580,1384,1249,1866,2446,1752,1946,956,2256,2872,2287,3419,1352,1466,1879]),(52918,[1668,2010,2780,1940,1740,2360,3117,717,2246,1862,2009,1682,2105,1921,1400,2645,2703,1186,3561,3034,1480,2630,3162,2960]),(47661,[1625,929,1398,1644,2939,2036,2612,2047,2100,1651,2875,2646,1918,1708,1403,2502,1302,2356,2249,748,2181,2626,3273,893]),(46294,[2877,2137,2144,1965,1130,1337,1983,1911,2267,1560,1560,2651,1045,1846,3858,2228,2329,887,1551,2184,1092,2975,1886,891]),(44629,[2602,2281,2498,2325,1986,1191,1873,1133,1934,1749,1565,2979,1960,871,3142,1374,2190,598,2033,2352,1640,2480,1463,410])]
private def n4_6 : List (Nat × List Nat) := [(50126,[2384,1729,2173,2222,2135,2021,1486,2347,2231,2396,1543,2328,2067,1958,1573,2007,2243,2144,1430,2501,2164,2232,2545,2267]),(42714,[2004,1652,1752,1491,852,1518,1148,1725,2167,1168,1800,1366,2256,2725,1672,1522,1064,2172,2767,2225,3082,1169,1552,1865]),(51010,[2835,2991,2337,1878,2066,2917,2466,1560,820,1489,1723,1791,2716,3196,1714,2189,3379,2563,1315,1288,2315,2126,1699,1637]),(50113,[2580,3242,2209,1743,2182,2728,2212,1479,691,1266,1650,2403,2615,2873,1440,2036,3283,2679,1452,1098,2214,2295,1665,2078]),(51154,[1383,1966,1669,1269,3218,1618,3149,2656,2828,1800,2109,2197,1658,1871,1750,1466,2702,3016,2094,3198,2084,2644,601,2208]),(50663,[1369,1641,2683,2332,1278,2084,3273,824,2065,1985,1953,1671,2123,1670,1718,2284,2847,1881,2855,2841,1178,2010,3154,2944]),(46462,[2419,2204,2344,2152,2294,2806,1835,1794,2761,2716,3231,1229,1025,2565,1154,2110,1078,1164,1432,1255,863,2136,1043,2852]),(54109,[1129,3276,2129,2465,2568,4168,1412,2067,3057,1431,1768,2121,1797,1721,2748,2365,2021,2340,2477,2831,2317,1610,2734,1557])]
private def n4_7 : List (Nat × List Nat) := [(51105,[2416,1617,2284,1990,2105,2286,1486,2374,2276,2404,1602,2363,2157,2260,1869,2122,2234,2092,1452,2624,2111,2205,2551,2225]),(44664,[2313,2037,2233,798,881,1333,1300,2191,2394,1086,1745,1773,2139,2635,1783,1797,1174,2367,2962,1918,2836,1093,1701,2175]),(49339,[2687,2802,2254,2044,2481,2723,2649,1494,372,1130,1396,2224,2659,2893,1811,1903,2794,2767,1241,1283,2034,1820,1735,2143]),(51952,[2264,1346,1553,2458,1847,2499,2670,1434,2316,2432,1979,2431,2236,702,3250,1930,2017,2129,1687,1259,3733,2032,1972,3776]),(50928,[1821,1902,1836,1773,2892,1614,2796,3253,2625,1174,2454,1360,2149,1195,1578,1941,2850,2692,1788,3166,2394,2823,690,2162]),(52136,[922,2623,599,2257,1211,2252,3005,3192,2413,3297,1794,2607,3387,2925,1982,2453,2086,914,2150,2020,2051,2185,1822,1989]),(51918,[1496,3061,2128,1574,3221,393,1638,1926,1905,2588,2899,1219,2382,2519,3260,2164,2307,2341,1383,2001,2075,1712,3248,2478])]
private def n4_8 : List (Nat × List Nat) := [(50856,[2505,1589,2318,1958,2175,2207,1670,2432,2204,2635,1416,2256,2124,2206,1957,2089,2094,2319,1532,2527,1933,2082,2460,2168]),(43857,[2186,1773,2083,1300,627,1497,1259,2057,2239,1267,1829,1131,2330,2558,2183,1880,1103,2629,2746,2171,2726,993,1414,1876]),(55558,[2342,2517,2252,3150,1279,2090,1867,2626,746,2583,3111,2703,1560,2538,1927,1546,1235,2787,2774,2827,2848,3650,2357,2243]),(53038,[2446,1510,1371,2557,2260,2200,1891,1095,2409,3013,1864,2753,2596,1091,2824,2206,2393,2521,2588,1118,3446,2063,1439,3384]),(51943,[1311,2833,1809,1466,3643,386,1326,1808,1450,2454,2894,1409,1983,3038,3144,2565,2314,1859,1730,2388,2271,1948,3168,2746]),(50626,[1169,2514,984,2570,1304,2004,3072,3672,2072,2611,1596,2360,3683,2441,2138,2254,1684,964,1978,1630,1565,1945,2114,2302])]
private def n4_9 : List (Nat × List Nat) := [(51066,[2415,1688,2448,2167,2260,2117,1526,2228,2222,2732,1432,2283,2354,2125,1695,2144,2125,2297,1709,2584,2099,2186,2205,2025]),(47240,[1254,649,2126,2028,2874,1909,2547,1885,1626,1836,2692,2887,1775,1785,1513,3237,1483,2242,2161,1056,2523,1922,2717,513]),(56399,[2757,3067,2250,3447,1676,1946,2636,2749,1200,2662,2836,2419,1034,2086,1858,1773,1468,2565,2672,2799,3173,2773,2602,1951]),(53124,[764,2719,1937,2651,2650,4206,939,2070,3136,980,1789,2630,1646,2511,2992,1846,1963,2339,2348,2664,2035,1745,2666,1898]),(44333,[2376,2265,2202,2404,2395,2824,1627,1854,1987,2945,3074,1081,1360,1578,1320,1700,1172,1375,1590,1236,698,1582,1025,2663])]
private def n4_10 : List (Nat × List Nat) := [(50547,[1820,2180,2680,2325,2014,1908,1789,2340,2295,2606,1817,1910,2498,1786,1686,1824,2495,1985,1611,2291,2474,2030,2381,1802]),(44317,[2595,2279,1786,1110,735,1209,1589,2393,2502,1114,1728,1143,1807,2484,1521,1968,1513,2050,3095,1997,2864,783,2078,1974]),(55895,[2976,1501,2256,2810,3053,1837,2454,1498,3037,2413,2026,2396,2459,1616,2875,1593,2356,2134,2809,748,3482,2195,1861,3510]),(49554,[2682,2676,2717,2070,2169,2694,1446,1483,3185,2838,3737,1685,2166,2233,1476,2789,1191,1857,1144,1374,868,2048,843,2183])]
private def n4_11 : List (Nat × List Nat) := [(50500,[2216,1821,2620,2076,2076,1963,1397,2423,2338,2485,1754,2321,2363,2114,1523,1656,2264,1942,1820,2140,2084,2446,2453,2205]),(57645,[3144,2862,2264,3204,1518,2091,2283,2510,1080,2950,3482,2659,1923,2061,2348,1381,1631,3616,2632,3148,2512,2342,2631,1373]),(53151,[784,2134,2097,2327,2032,2108,3238,3335,2055,2914,1941,3153,3217,3182,2398,2324,1919,953,2236,2245,1947,1049,1483,2080])]
private def n4_12 : List (Nat × List Nat) := [(50979,[2055,2095,2537,2154,1735,2038,2207,2129,2400,1924,2395,2280,2193,1573,1684,2399,2467,1853,1440,2398,2398,1735,2578,2312]),(49998,[1276,2111,2173,848,2473,1463,1920,3383,2166,1434,2053,2907,1563,1443,1448,1984,3178,3570,2393,2564,1676,2897,383,2692])]
private def n4_13 : List (Nat × List Nat) := [(50904,[2364,1757,1841,2611,2283,1947,1382,2214,2287,2401,1671,2210,1823,2673,1715,2320,2592,1935,2080,2161,2094,2237,2263,2043])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1600 24 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 2560000 2103 106142616 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 2560000 2103 106142616 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 2560000 2103 106142616 cN4 5 9 = true := by decide
private def cW4 : List (Nat × Nat × Nat) := []
private def cP5 : List Nat := [0,1,2,3,4,5,6,7,8,9,12,13,15,20]
private def cSh5 : List (List Nat) := [[11,0,1,1,0,2,3,4,5,6,9,10,7,2],[0,11,0,1,1,6,2,3,4,5,8,9,8,3],[1,0,11,0,1,5,6,2,3,4,7,8,9,4],[1,1,0,11,0,4,5,6,2,3,11,7,10,5],[0,1,1,0,11,3,4,5,6,2,10,11,11,6],[2,6,5,4,3,11,0,1,1,0,4,5,7,7],[3,2,6,5,4,0,11,0,1,1,3,4,11,8],[4,3,2,6,5,1,0,11,0,1,2,3,10,9],[5,4,3,2,6,1,1,0,11,0,6,2,9,10],[6,5,4,3,2,0,1,1,0,11,5,6,8,11],[9,8,7,11,10,4,3,2,6,5,11,0,5,10],[10,9,8,7,11,5,4,3,2,6,0,11,4,9],[7,8,9,10,11,7,11,10,9,8,5,4,11,2],[2,3,4,5,6,7,8,9,10,11,10,9,2,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(4,10,11,20000),(4,10,11,20000),(1,10,11,20000),(5,12,13,20000),(5,12,13,20000),(7,11,12,20000),(7,11,12,20000),(8,10,12,20000),(8,10,12,20000),(5,12,13,20000),(2,10,12,20000),(3,11,12,20000),(3,11,12,20000),(2,10,12,20000),(5,12,13,20000),(1,10,11,20000),(1,10,11,20000),(8,10,12,20000),(2,10,12,20000),(2,10,12,20000),(8,10,12,20000),(4,10,11,20000),(4,10,11,20000),(7,11,12,20000),(3,11,12,20000),(3,11,12,20000),(7,11,12,20000)],[(2,10,11,20000),(2,10,11,20000),(6,12,13,20000),(6,12,13,20000),(6,10,13,20000),(7,11,13,20000),(7,11,13,20000),(6,10,13,20000),(9,10,12,20000),(9,10,12,20000),(2,10,11,20000),(2,10,11,20000),(6,12,13,20000),(6,10,13,20000),(9,10,12,20000),(2,11,12,20000),(2,11,12,20000),(6,12,13,20000),(9,10,12,20000),(6,10,13,20000),(7,11,13,20000),(2,11,12,20000),(2,11,12,20000),(7,11,13,20000)],[(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(3,10,11,20000)],[(4,10,11,20000),(4,10,11,20000),(4,10,12,20000),(4,10,12,20000),(4,10,11,20000),(4,10,11,20000),(4,10,12,20000),(4,10,12,20000)],[(9,12,13,20000),(9,12,13,20000),(6,11,12,20000),(6,11,12,20000),(8,10,13,20000),(9,11,13,20000),(9,11,13,20000),(8,10,13,20000),(8,10,13,20000),(8,10,13,20000),(9,12,13,20000),(6,11,12,20000),(9,11,13,20000),(9,12,13,20000),(9,11,13,20000),(6,11,12,20000)],[],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[]]
private def n5_0 : List (Nat × List Nat) := [(187012,[8379,8707,6247,7780,6165,7521,9447,7407,9826,9126,5578,7137,6617,7581,8816,6434,8624,7513,8552,6439,6592,8415,8379,9730]),(194904,[11715,7598,4829,6743,11281,11081,10754,3568,7264,4142,11154,12109,4537,8882,10993,6761,4716,8717,8295,8441,8143,6837,9994,6350]),(193401,[7193,5103,10200,12460,4060,11216,9596,6385,8566,6286,10854,9477,10941,11177,3351,7002,6144,8116,8559,6247,6810,10366,3442,9850]),(197505,[8282,5352,12046,11234,4122,10823,10583,6475,8988,6746,11662,8464,10126,11765,3576,7153,5874,7429,8366,6369,7006,10709,3500,10855]),(193434,[11870,7612,5820,5577,11509,11944,9981,3537,8055,4328,11092,10158,4136,9740,10215,7854,3836,8330,8506,8222,7892,6098,10131,6991]),(190843,[3790,4336,9425,4957,13174,5797,8919,6922,11178,11043,5835,8876,11120,8040,6753,4618,7912,7669,11515,11223,10637,4362,6016,6726]),(191303,[7183,11719,9022,8461,8101,7645,8879,9027,4464,8207,7051,4927,11075,5372,12440,7131,3714,12128,6663,12995,4509,8397,4501,7692]),(201915,[11299,10042,6807,10739,10150,8684,3741,7941,8063,4169,8603,3747,13822,8816,10265,5863,12993,6795,10263,6149,10568,5339,7993,9064]),(197509,[6318,10692,11248,10986,13102,9930,7260,9710,6094,9152,7176,9733,4026,9270,5148,6281,14050,8542,5377,8109,3099,6539,8780,6887]),(205894,[10824,6186,7215,5010,3883,13280,7078,13262,7791,10305,5363,13574,12294,7450,9540,8315,10105,6740,4990,10942,8840,5993,9648,7266]),(198975,[10906,5171,6677,13161,8361,7862,8396,14806,7966,12922,10513,3972,2819,7166,9085,9366,6174,7881,8963,6375,13002,7170,6759,3502]),(219890,[5868,6339,10170,12760,9151,3986,9507,6832,9240,8977,4968,9252,9637,15090,14085,15137,8369,9273,5944,8221,7891,7294,12035,9864]),(178469,[10616,9596,7949,6265,4163,1818,7841,6571,5484,5499,8606,7762,4483,7068,1854,11076,9714,9077,6002,12190,11927,5278,7700,9930]),(185262,[3814,6520,7495,4973,11890,3326,8899,7618,10757,10830,9154,11932,10784,6171,7014,8804,6737,4043,13917,8747,7187,4230,4304,6116])]
private def n5_1 : List (Nat × List Nat) := [(192172,[8237,8818,7499,7946,6142,8130,9347,7071,10009,9336,5507,6601,6039,8042,9026,7102,8267,7307,9559,7462,6869,8721,9325,9810]),(192371,[12261,6723,4805,6004,11905,11216,11176,4108,7460,3480,10829,10704,3968,9283,9958,8076,4633,9205,8057,7379,8086,6168,9438,7449]),(192161,[8900,4510,11085,12523,3645,9843,8680,5453,10173,7975,11130,9150,10875,11580,3855,6081,5378,8199,6883,6217,6144,11206,4208,8468]),(191745,[8174,5424,12294,11620,4627,10986,10138,6033,8169,6803,9495,8957,10570,11676,4269,7364,5476,6532,7815,5506,7034,10547,2549,9687]),(208324,[11021,6315,8538,5669,4993,13746,8004,11513,8879,9952,5469,12914,11576,4754,9084,8725,10274,5992,4462,11269,9642,6684,9586,9263]),(187434,[3031,3332,9277,5891,13529,6319,9495,6177,8275,11002,6578,8256,10164,6922,7443,4317,7812,6319,11153,10875,11238,4716,6263,9050]),(196865,[9027,11655,8587,8596,9436,7117,10652,9018,6409,7722,7416,5431,11312,3041,12056,7250,5791,12541,6658,12330,3996,9364,3557,7903]),(199851,[11611,10576,7460,10680,10040,8965,4506,6779,8652,4333,9029,2477,13427,7385,9306,6261,12018,5375,9138,6406,10847,6372,9361,8847]),(193029,[4892,10470,10520,11689,12765,10605,7589,9866,5420,7013,6441,10200,4004,8345,5824,5954,14097,8080,5335,8266,3503,6674,8627,6850]),(197839,[7576,10468,10047,6622,10705,5319,3667,13000,9070,6315,5002,11658,9796,8622,7897,4587,2705,9491,8483,3620,10366,12787,11770,8266]),(200936,[9520,6374,5411,13686,8299,9417,6563,14893,9171,12917,9633,5086,2991,8070,9614,9214,6826,9762,9218,6599,12839,5433,4257,5143]),(207920,[7446,12336,8587,5851,9429,5786,6760,14372,7187,7900,10370,10504,8156,9857,6319,4723,3722,6885,8084,5249,11339,13413,12297,11348]),(196787,[8725,12266,12302,5102,7551,8032,10964,9180,4386,8858,9468,3846,10499,4961,11135,9292,3623,13696,7570,10629,3506,6840,5820,8536])]
private def n5_2 : List (Nat × List Nat) := [(185062,[7457,7396,6404,7224,6287,7388,8883,7769,9782,8437,6434,6196,5976,7572,9012,7004,8679,7011,8160,7167,6577,9457,8718,10072]),(196090,[12017,6541,6156,5253,11609,11930,8620,3784,8425,4177,11084,9974,3308,10193,10696,8597,4488,8916,9095,8969,8390,7151,9218,7499]),(194635,[7813,5018,11635,12536,4967,11349,9425,6094,9843,6429,9979,8614,10474,10880,3654,6408,5895,8362,6594,6326,7730,10591,3791,10228]),(201396,[6882,11355,9300,11950,12216,10672,7386,9092,7307,9050,7648,10253,4606,8900,4964,5692,13527,7252,7267,9615,2508,8280,9900,5774]),(205784,[10812,5923,7978,5554,4535,13745,7636,11916,7603,10082,5534,13202,11124,6365,9637,8199,9761,5558,5145,11468,8801,6632,9390,9184]),(188115,[3135,4305,7711,6919,12597,6050,9370,6561,9643,10140,6698,9532,10848,6887,6349,4121,6841,5628,12453,12005,10223,5930,7417,6752]),(197418,[8391,12142,7896,8113,9123,7840,10148,9148,5065,8033,7509,4959,11181,5307,10710,7962,4493,12033,7844,13346,3656,9034,4272,9213]),(200880,[10572,9804,7050,10710,8412,8331,4759,6893,8231,4442,11253,4934,14093,6728,10711,4553,12593,6264,9685,6059,9574,5686,10304,9239]),(174761,[10067,11567,6927,8241,3097,1798,5410,5369,6355,6630,5979,9665,5087,8369,2084,9001,8085,9435,7333,12190,11822,4008,8048,8194]),(214531,[7679,13029,10191,6128,10840,6106,7315,14664,9661,6047,6526,12512,8138,10158,8575,3757,5407,10397,9117,4628,11761,12081,8723,11091]),(198276,[10016,7482,6120,12157,7083,8564,7822,14466,8352,12974,10007,4274,3871,8778,9717,9914,6625,8028,9841,6044,12163,5460,5057,3461]),(191952,[10476,9091,8976,9760,8920,7614,5178,6804,6633,3167,10912,5241,12770,4634,11709,7241,12488,3762,9494,3763,9838,6778,8275,8428])]
private def n5_3 : List (Nat × List Nat) := [(185094,[8512,6743,7091,7105,6955,6871,8698,8110,9287,8553,6278,6532,5926,6921,9508,7164,8928,6988,7867,6739,6584,9939,7969,9826]),(191954,[11546,6223,5483,6153,11785,11569,7351,3434,7584,4437,11270,10685,3190,9672,10768,7736,4301,9207,7880,9252,8049,6658,9253,8468]),(193113,[9761,10857,7936,9573,7371,9118,5174,6634,7016,3584,9422,4773,12985,8152,11710,4756,12432,5196,10264,4537,10378,4520,8292,8672]),(196886,[6822,11075,10797,11496,11427,10387,6809,8214,5316,9553,6877,10069,3911,9085,5616,5810,13423,7527,7404,8512,3321,7188,9454,6793]),(211797,[10878,7857,7731,6418,4563,14449,10489,11531,7663,9608,5630,13382,10583,5792,9443,9692,9917,4349,6227,10777,10131,5917,8730,10040]),(180626,[4086,4957,7780,6313,12316,5816,10452,6617,10117,9868,5682,9475,11083,6465,5720,4686,6371,4637,12179,9393,9638,4817,6815,5343]),(189276,[7193,13370,8008,9229,6838,8649,8658,7481,3773,8427,5626,6757,10250,5898,12269,7518,2908,11543,9415,11783,3812,7265,3584,9022]),(209343,[4921,11755,3913,3972,7960,10576,9301,5342,9104,10998,8827,9547,9215,8879,8563,10424,12937,13459,7575,5587,12593,14035,5343,4517]),(173650,[9557,10144,7884,7625,3966,1404,6899,5612,6456,5257,7639,9297,5002,6235,2697,8898,9757,9593,5359,11144,12452,4028,7611,9134]),(217348,[5120,6052,9460,10852,9829,4055,11665,8483,8574,8097,7421,8348,10222,13960,12597,15003,9142,9897,4250,7197,7856,6917,12233,10118]),(190411,[7481,11282,10812,10179,12332,9622,7259,8309,4114,11057,7651,8721,4400,9768,3382,7055,12210,6107,6514,6871,1806,6746,10062,6671])]
private def n5_4 : List (Nat × List Nat) := [(184276,[7643,7627,6249,7197,5995,7513,8658,7871,9590,8789,6248,7035,6279,7585,9067,6534,8653,7776,8614,6447,6061,8364,8328,10153]),(195385,[7044,13636,8184,8714,8337,7626,11355,8621,5836,8416,8535,5638,11258,3572,11205,7396,4072,11692,6103,12245,4839,8122,4809,8130]),(201768,[9911,11925,6781,9220,8334,8561,5300,7384,7287,5977,11239,4123,13796,9298,10971,5700,12691,5405,9998,5492,10293,4764,8316,9002]),(198412,[6278,12164,11234,10520,12406,9911,9120,9155,6949,8930,7726,9685,4365,8996,5302,5659,13675,7543,5109,8114,3289,7064,9607,5611]),(202578,[11319,8108,7936,5254,5555,12741,7744,10993,7960,11270,4760,11954,10463,6742,8934,9646,9069,3539,2923,11030,10379,7266,8123,8870]),(198854,[2652,5367,9098,6052,13071,7307,12020,7364,9695,10636,7030,8950,10612,6664,6140,5649,8456,6912,13296,10923,11814,3844,6750,8552]),(211040,[5635,5941,8581,11959,8308,2389,11370,6964,10331,7368,6632,10143,10829,13319,13594,13855,8530,8607,4081,8134,7165,7374,12712,7219]),(206698,[6494,11216,6807,4907,6763,10859,6512,2715,7252,14042,8128,9930,9754,7793,7663,11944,10872,13890,9356,4150,10601,12069,8261,4720]),(190232,[3306,8648,3972,5527,7307,10542,6450,4539,5917,9203,8444,7207,8516,7998,7119,11609,10704,9977,8380,6632,11074,15402,8413,3346]),(203003,[11042,6076,6317,4676,6945,14438,6014,13579,8429,8758,4823,11065,12501,5809,5990,13053,8193,5153,5530,9561,7613,6720,10012,10706])]
private def n5_5 : List (Nat × List Nat) := [(190935,[6544,8413,7120,7042,6542,8078,8427,8758,10487,7763,6877,6219,5556,7907,8847,7758,8452,7124,8792,8299,7409,9029,8516,10976]),(195375,[11528,8504,5900,5781,12339,11301,8017,4667,10235,3762,10721,10607,3311,10119,10679,9128,3905,9173,6940,8989,9358,5774,7621,7016]),(204125,[7388,7085,12433,10671,5236,11146,9743,6940,11158,7108,11428,7933,10481,12923,3241,8361,6427,8327,6394,7885,8666,10161,3038,9952]),(197001,[7811,6043,12847,10806,4447,10523,9179,6800,10690,6609,10989,8604,10084,12488,4158,7041,6008,7677,6489,7299,7866,10470,2707,9366]),(200376,[11826,7887,4400,5939,11951,11610,6837,4828,9957,5011,11674,9809,3960,11295,9938,8074,4073,9397,7514,11373,9644,7184,9315,6880]),(195972,[11647,11346,9502,8657,10823,8289,6390,6716,8413,4852,9628,2038,12297,7143,9586,7861,12695,4608,7875,3301,10910,4424,7052,9919]),(200386,[5414,13068,13075,9183,10072,8894,8110,9416,7208,11076,11921,9852,3853,9608,6499,6686,11413,5602,6283,8765,2267,5667,11219,5235]),(170945,[10394,9055,7663,8089,4186,0,6374,5460,5470,5539,8280,12081,5634,5093,4264,12533,8397,5429,10501,9019,7222,6865,6130,7267]),(178296,[11683,7589,5424,7348,2878,1450,6961,5954,4483,6184,8754,9834,6904,7743,1849,7324,11039,11040,9185,12056,8601,5911,8877,9225])]
private def n5_6 : List (Nat × List Nat) := [(184080,[6895,8922,6764,7299,6351,7537,7976,8309,11315,8002,6461,6597,6178,6808,8464,7451,8224,7530,7297,6754,6945,8029,8277,9695]),(188435,[12213,7524,4771,4915,12344,11685,7716,4502,9469,4775,9979,9706,4403,10991,9510,8031,3910,10012,5773,8055,8196,5566,8295,6094]),(190660,[8441,5580,12503,11222,4801,10333,9573,5939,9875,6902,9721,8665,10245,11560,4429,7749,6078,7394,5709,5110,7507,10671,1817,8836]),(205808,[8043,7682,12329,11201,5352,9256,9930,7389,12287,7393,11457,9845,10120,12194,4893,7390,7498,8599,5793,7255,8877,10525,1020,9480]),(185842,[10240,10432,6890,6725,9642,6826,9775,9686,4375,9057,7283,2643,12611,6123,8017,8312,3751,13392,5994,10717,1449,9261,5283,7358]),(185164,[8422,11144,7997,6430,6931,8604,5784,8529,5826,3327,10548,1023,13147,10778,10011,7469,10816,3474,9126,4608,11185,5796,9391,4798]),(207441,[6671,10315,8584,4819,7484,10791,9278,2200,7921,12724,10225,8025,9209,3900,7507,12566,10657,10399,9601,5218,10061,14023,10492,4771]),(214721,[8242,11058,11316,7353,9876,6657,5874,13066,7388,6828,7260,11855,8583,9124,6705,4628,2846,9889,11785,5005,10881,13119,13114,12269])]
private def n5_7 : List (Nat × List Nat) := [(190792,[7550,7599,6676,6612,6399,7948,8191,8535,11104,8280,6822,6061,6280,7960,7869,7189,9106,8816,8196,8373,6859,8828,9165,10374]),(189309,[11805,5856,6163,4391,11870,11507,7598,4640,9071,3099,10665,10342,4419,9813,10068,9098,4798,10400,7046,8419,7425,5803,8553,6460]),(198846,[7534,6165,10993,11266,3831,10045,9044,7628,11751,6433,11519,9703,11190,12009,4360,6050,6933,8408,5958,7644,8162,11849,2821,7550]),(202752,[7691,3341,10831,5541,13695,5716,9333,5952,10848,12895,6533,8807,11471,7897,5161,7271,8279,7457,14840,11035,7949,5683,7759,6767]),(189183,[9284,11017,10993,5952,7555,7984,9314,9331,3464,7844,5433,3033,11540,6795,9959,7841,3779,14334,7360,12347,3751,7878,5749,6646]),(212532,[5837,7889,10300,12353,7671,4654,9959,5774,9624,8474,4790,8896,9106,13131,13603,13437,5837,6909,6599,9345,8118,8671,13202,8353]),(187226,[7117,3559,3773,15662,6492,8862,8302,13847,6666,9774,8817,7315,4650,5169,9056,7948,6192,10579,10638,4839,10368,5447,7224,4930])]
private def n5_8 : List (Nat × List Nat) := [(188299,[7418,7294,8078,6648,6575,7877,8486,8457,10621,7481,6411,6082,5788,7198,8888,7898,8859,7423,8747,7570,6511,9066,8700,10223]),(190151,[11496,6824,5202,4044,12120,11244,7791,4504,9396,4753,11312,10557,4110,11143,10721,7139,4767,10029,6611,8094,7435,5674,7669,7516]),(201259,[11865,5461,6323,3869,6156,11950,10414,13948,5073,9378,6011,11714,11788,7112,7413,11100,10614,3202,4871,9969,8209,7741,8308,8770]),(182484,[2973,3535,11612,6098,13081,6415,8534,5147,9560,10296,5576,8327,10413,4699,6910,6708,6264,5338,10123,10434,12022,5476,7273,5670]),(206321,[11139,3764,6536,13718,8297,6583,7816,12563,9069,13170,11919,6150,4163,4896,10780,8417,8015,9169,8925,8860,11219,9906,6405,4842]),(210123,[5419,7263,6747,11322,6861,4180,11261,6078,9393,10028,8642,8553,11948,14056,12056,10959,7171,9181,5085,8157,6208,6875,15404,7276])]
private def n5_9 : List (Nat × List Nat) := [(192745,[6877,8560,9379,6728,5858,8057,8606,8187,10985,7665,7785,6450,5706,6631,9253,7473,8439,7780,7829,8789,7761,8761,9696,9490]),(193176,[4792,10307,9368,9140,11852,9534,5353,11483,6150,8813,8963,9115,4179,11876,5809,6414,13044,6454,7299,9154,1294,8432,7704,6647]),(200966,[10337,6706,7357,4373,6428,12800,8398,13170,8794,10330,5758,11922,11977,5607,6553,13401,9097,4843,4101,7959,7565,4683,8700,10107]),(203685,[9522,9780,9881,6907,12836,6520,4814,11777,7377,8843,6870,9705,9121,6685,5720,7411,2287,7394,9823,3249,9172,13247,11765,12979]),(196675,[5180,9680,6567,5274,5786,11763,7075,1969,6000,10969,7648,9165,9364,5956,8322,11344,10959,11398,10704,4692,11068,13972,8689,3131])]
private def n5_10 : List (Nat × List Nat) := [(202753,[6599,9155,8033,7929,6766,9699,8538,8752,9665,7358,9362,6342,7893,6955,7552,9595,7741,7829,10067,9608,7869,8891,11372,9183]),(189536,[12219,7398,6071,4812,10488,11562,9547,4035,7700,2850,10090,12244,2609,9597,11668,8764,3413,7601,10297,7925,7630,6940,7985,6091]),(202229,[4344,9588,11037,12594,11573,11748,6459,9860,3942,6781,8245,11989,3088,7269,7054,7068,14989,9374,8208,8798,4494,6417,7530,9780]),(205778,[4145,3144,9075,10462,8927,4632,7752,4529,7475,12172,10333,7529,8272,9898,13654,9143,9257,9611,1157,9540,10630,8206,12448,13787])]
private def n5_11 : List (Nat × List Nat) := [(197369,[7823,6664,9038,7203,7518,7155,6532,8902,8807,7457,9870,7155,7015,6238,9211,9749,9223,7547,9343,9025,7116,11096,8041,9641]),(208092,[13437,10022,4886,10965,10582,7351,8868,7059,6440,4364,10784,4025,14715,8421,9845,4662,14064,5988,10355,6241,9299,7536,8299,9884]),(207398,[9165,6901,4732,16157,8829,10386,8908,11757,10781,10020,8455,3667,5592,4767,5287,9001,6297,10729,10757,10196,11441,7337,10934,5302])]
private def n5_12 : List (Nat × List Nat) := [(192084,[8167,6584,8177,6388,5847,7777,6962,8973,9003,8327,7367,7078,8033,8716,8566,6732,8982,10267,10317,8067,5933,7496,10175,8150]),(195084,[2949,5635,9895,3544,14442,7133,10464,7233,11958,10296,4829,8021,9901,9241,6985,4892,8839,7092,11740,11358,12954,3913,3278,8492])]
private def n5_13 : List (Nat × List Nat) := [(197563,[10060,7926,7731,7886,8504,6347,10285,9048,8340,8233,6320,7467,6480,8415,9517,9152,8878,6350,7980,8434,7983,11303,6880,8044])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 6400 24 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 40960000 8178 1605112416 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 40960000 8178 1605112416 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 40960000 8178 1605112416 cN5 5 9 = true := by decide
private def cW5 : List (Nat × Nat × Nat) := []
private def cP6 : List Nat := [0,1,2,3,4,5,6,7,10,11,12,13,14,15]
private def cSh6 : List (List Nat) := [[11,0,1,1,0,2,3,4,7,8,9,10,11,7],[0,11,0,1,1,6,2,3,11,7,8,9,10,8],[1,0,11,0,1,5,6,2,10,11,7,8,9,9],[1,1,0,11,0,4,5,6,9,10,11,7,8,10],[0,1,1,0,11,3,4,5,8,9,10,11,7,11],[2,6,5,4,3,11,0,1,2,3,4,5,6,7],[3,2,6,5,4,0,11,0,6,2,3,4,5,11],[4,3,2,6,5,1,0,11,5,6,2,3,4,10],[7,11,10,9,8,2,6,5,11,0,1,1,0,2],[8,7,11,10,9,3,2,6,0,11,0,1,1,6],[9,8,7,11,10,4,3,2,1,0,11,0,1,5],[10,9,8,7,11,5,4,3,1,1,0,11,0,4],[11,10,9,8,7,6,5,4,0,1,1,0,11,3],[7,8,9,10,11,7,11,10,2,6,5,4,3,11]]
private def cU6 : List (List (Nat × Nat × Nat × Nat)) := [[(5,7,10,20000),(5,8,13,20000),(5,8,13,20000),(5,7,10,20000),(6,12,13,20000),(6,12,13,20000),(5,7,10,20000),(7,11,13,20000),(7,11,13,20000),(5,7,10,20000),(5,8,13,20000),(1,9,13,20000),(2,10,13,20000),(3,11,13,20000),(4,12,13,20000),(4,12,13,20000),(3,11,13,20000),(2,10,13,20000),(1,9,13,20000),(5,8,13,20000),(1,9,13,20000),(1,9,13,20000),(2,10,13,20000),(2,10,13,20000),(7,11,13,20000),(3,11,13,20000),(3,11,13,20000),(7,11,13,20000),(6,12,13,20000),(4,12,13,20000),(4,12,13,20000),(6,12,13,20000)],[(6,8,13,20000),(6,8,13,20000),(7,12,13,20000),(7,12,13,20000),(5,9,13,20000),(5,9,13,20000),(5,9,13,20000),(5,9,13,20000),(1,10,13,20000),(2,11,13,20000),(3,12,13,20000),(4,8,13,20000),(4,8,13,20000),(3,12,13,20000),(2,11,13,20000),(1,10,13,20000),(2,11,13,20000),(2,11,13,20000),(7,12,13,20000),(3,12,13,20000),(3,12,13,20000),(7,12,13,20000),(6,8,13,20000),(4,8,13,20000),(4,8,13,20000),(6,8,13,20000)],[(7,8,13,20000),(7,8,13,20000),(5,10,13,20000),(5,10,13,20000),(6,9,13,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000),(2,12,13,20000),(3,8,13,20000),(4,9,13,20000),(4,9,13,20000),(3,8,13,20000),(2,12,13,20000),(7,8,13,20000),(3,8,13,20000),(3,8,13,20000),(7,8,13,20000),(6,9,13,20000),(4,9,13,20000),(4,9,13,20000),(6,9,13,20000)],[(5,7,12,20000),(5,11,13,20000),(5,11,13,20000),(5,7,12,20000),(6,10,13,20000),(6,10,13,20000),(5,7,12,20000),(7,9,13,20000),(7,9,13,20000),(5,7,12,20000),(5,11,13,20000),(5,11,13,20000),(7,9,13,20000),(4,10,13,20000),(4,10,13,20000),(7,9,13,20000),(6,10,13,20000),(4,10,13,20000),(4,10,13,20000),(6,10,13,20000)],[(5,12,13,20000),(5,12,13,20000),(6,11,13,20000),(6,11,13,20000),(7,10,13,20000),(7,10,13,20000),(5,12,13,20000),(5,12,13,20000),(7,10,13,20000),(7,10,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def cN6 : List (List (Nat × List Nat)) := [[(10719,[581,604,614,610,500,524,484,412,442,630,671,606,550,396,576,569,456,625,479,390]),(10736,[646,883,407,406,436,715,646,453,446,269,254,829,542,552,667,655,637,355,354,584]),(11744,[581,494,776,616,877,630,622,829,596,662,303,458,661,362,777,679,205,434,574,608]),(11596,[597,507,722,643,878,623,591,854,576,739,290,473,613,378,769,636,218,364,520,605]),(10771,[607,873,463,374,450,731,652,390,456,250,257,785,544,513,698,707,670,356,396,599]),(10406,[756,386,349,299,626,631,701,295,693,520,632,482,442,540,563,185,282,729,464,831]),(12055,[532,207,521,507,673,665,537,477,370,567,899,673,415,785,782,935,669,463,665,713]),(10956,[498,586,472,444,479,357,432,520,816,919,609,386,724,575,440,704,754,367,159,715]),(10879,[472,716,474,544,960,375,256,614,579,491,398,570,212,694,389,610,669,841,539,476]),(11942,[340,629,369,858,391,685,991,556,739,714,464,457,400,508,511,700,648,812,659,511]),(11276,[265,654,656,465,499,457,616,766,175,632,599,644,646,413,532,262,727,706,659,903]),(10337,[584,612,756,449,287,456,680,731,390,534,593,226,281,940,655,410,483,438,487,345]),(11504,[591,510,453,702,739,682,545,674,656,255,762,329,822,492,748,307,872,570,470,325]),(11149,[605,791,679,403,1102,503,376,415,581,470,423,436,320,612,102,703,702,756,722,448])],[(10865,[585,573,695,674,482,488,494,431,508,579,648,655,501,400,572,564,495,629,450,442]),(10647,[583,925,389,378,446,661,629,377,435,305,268,742,601,547,718,696,640,372,343,592]),(11785,[587,480,754,657,883,684,608,869,561,661,338,467,594,373,775,701,228,399,533,633]),(11784,[636,505,778,606,898,681,629,842,622,690,320,474,584,351,762,612,215,401,546,632]),(10580,[385,436,459,558,579,410,702,735,651,433,702,915,695,701,165,458,321,323,582,370]),(10351,[767,383,353,328,606,603,738,224,647,563,639,478,436,583,572,164,293,722,449,803]),(11988,[563,204,508,470,683,616,563,438,325,572,885,704,432,770,749,928,730,479,658,711]),(11207,[480,512,444,757,675,681,512,688,711,192,775,310,761,447,733,308,838,545,458,380]),(10901,[398,778,525,456,1023,368,317,536,582,459,456,482,288,690,360,618,637,851,624,453]),(11972,[392,640,292,887,437,685,1012,539,647,768,465,431,437,560,484,690,653,770,703,480]),(11420,[342,633,690,444,493,452,637,785,190,635,581,633,644,390,500,263,809,736,652,911]),(10663,[693,665,755,468,267,438,647,788,395,508,620,222,302,924,602,481,496,485,541,366]),(12251,[491,699,206,977,324,793,951,554,754,790,461,449,393,433,442,787,585,776,862,524])],[(10917,[575,568,684,621,493,598,483,464,493,598,690,646,481,402,549,585,500,619,455,413]),(10950,[676,948,475,418,453,665,668,371,520,269,264,798,517,533,723,606,645,365,403,633]),(11667,[590,528,743,669,861,548,641,868,617,613,347,477,614,327,753,694,169,392,565,651]),(11327,[532,330,780,721,334,548,339,357,622,489,244,616,875,848,568,537,525,815,633,614]),(10509,[431,434,409,545,587,379,745,707,593,437,673,944,694,728,156,462,343,330,548,364]),(10412,[768,362,326,322,635,673,676,300,680,569,648,475,454,554,562,190,246,753,456,763]),(10564,[613,696,749,446,272,403,659,737,420,491,635,192,314,914,660,458,443,497,594,371]),(11005,[487,492,404,821,715,610,524,640,617,208,764,305,729,490,753,276,842,497,429,402]),(10869,[462,717,518,465,1022,400,315,563,551,499,399,505,265,708,353,606,689,857,540,435]),(12022,[385,636,271,896,430,663,969,548,633,798,459,473,452,574,538,692,652,790,703,460]),(11390,[347,648,686,457,443,483,602,827,270,614,591,658,591,360,480,257,775,722,650,929]),(11446,[372,655,761,379,381,468,574,852,264,630,604,694,602,215,426,240,840,664,810,1015])],[(10623,[531,589,638,628,506,505,488,423,452,588,682,619,529,381,561,575,457,601,474,396]),(10462,[580,868,464,408,458,692,662,325,412,236,200,720,591,539,681,666,637,341,394,588]),(11063,[570,599,495,433,477,351,466,545,789,908,630,394,742,562,416,708,777,382,128,691]),(11483,[536,316,804,741,345,509,355,395,659,476,265,635,880,825,569,570,504,844,607,648]),(10784,[417,459,446,576,566,449,731,741,665,447,655,963,655,738,168,457,342,314,575,420]),(10988,[254,640,583,475,481,490,579,771,166,652,578,615,609,401,502,244,734,656,648,910]),(10332,[594,568,738,344,305,440,721,735,355,546,573,214,351,912,664,448,501,549,485,289]),(11564,[599,530,396,776,699,638,503,728,651,263,772,379,804,525,771,299,863,564,455,349]),(10659,[426,654,532,499,957,382,298,601,639,429,387,544,192,658,352,599,689,862,488,471]),(12069,[356,654,352,875,465,569,994,471,733,744,467,465,441,545,573,686,644,757,788,490]),(10407,[590,829,718,404,143,433,463,772,459,430,724,108,354,879,615,569,277,402,750,488])],[(10679,[581,577,655,627,506,513,491,421,446,637,648,618,523,380,554,556,506,597,454,389]),(12272,[612,218,544,509,684,662,558,507,368,548,902,695,438,757,760,942,707,500,658,703]),(11117,[484,599,493,396,456,392,434,583,857,906,608,395,730,593,457,742,740,392,143,717]),(11537,[505,361,790,715,340,560,323,410,653,499,279,639,896,831,586,560,473,839,635,643]),(12098,[401,625,365,835,458,697,1006,505,673,799,438,442,449,545,517,682,688,782,730,461]),(11587,[346,690,606,513,479,493,559,834,192,698,592,699,624,467,557,238,753,688,655,904]),(10472,[599,628,789,412,257,450,673,765,450,496,603,230,280,911,657,442,464,515,489,362]),(11388,[491,530,384,690,718,616,511,676,677,246,787,383,832,520,837,311,795,592,479,313]),(10384,[365,663,468,505,986,417,275,556,552,454,393,490,224,670,339,618,640,800,503,466]),(10645,[475,463,531,919,698,760,471,482,643,178,749,170,730,394,550,254,873,255,541,509])],[(10954,[607,633,661,628,496,568,437,415,543,648,679,640,480,422,562,514,490,544,562,425]),(10466,[586,773,452,353,348,708,594,435,550,216,254,796,471,415,646,714,681,376,486,612]),(11275,[591,471,678,585,834,436,613,734,616,711,280,454,620,326,814,627,268,302,712,603]),(10469,[800,424,426,202,699,633,740,251,650,498,656,397,538,502,414,296,334,756,520,733]),(12204,[766,261,367,621,618,643,518,530,328,617,832,675,453,776,678,910,704,497,709,701]),(11198,[579,532,536,385,408,427,431,634,892,919,594,459,657,527,391,650,821,401,229,726]),(11485,[498,441,719,604,295,538,276,440,690,479,364,550,903,852,582,611,429,811,791,612]),(9952,[348,364,427,674,554,462,645,625,580,398,651,797,630,669,126,404,372,198,585,443]),(10221,[343,689,384,622,966,351,113,680,568,417,348,559,74,658,440,605,605,880,433,486])],[(10895,[513,635,647,587,491,526,446,405,602,637,694,626,499,401,584,534,483,547,617,421]),(10080,[554,795,367,336,408,741,491,358,489,283,213,707,524,528,673,610,651,272,536,544]),(10654,[542,475,361,734,490,449,653,755,601,430,674,874,622,694,123,485,323,313,585,471]),(10237,[779,338,446,270,547,472,736,331,702,417,656,434,459,377,458,307,365,796,504,843]),(11990,[636,313,456,534,643,506,511,455,330,533,896,581,493,780,736,952,662,446,794,733]),(10651,[488,479,512,511,472,526,404,507,807,903,571,336,629,570,354,566,846,252,208,710]),(11973,[639,426,825,560,454,682,357,419,665,560,303,599,925,860,452,553,554,820,766,554]),(11872,[637,605,369,685,747,654,494,815,723,156,844,384,895,422,887,338,843,664,450,260])],[(10698,[551,575,636,572,507,591,435,430,518,641,667,608,533,386,532,539,501,557,560,359]),(11905,[605,373,856,619,324,570,348,497,732,478,319,659,881,752,531,558,565,858,719,661]),(10512,[383,573,410,635,459,367,587,721,686,360,753,782,612,729,224,522,229,274,678,528]),(9819,[654,309,400,339,606,624,711,214,671,422,650,329,476,446,472,254,309,671,473,789]),(12242,[712,326,524,469,772,604,563,420,291,595,862,612,527,797,610,897,746,464,782,669]),(11194,[680,552,398,527,413,513,407,637,778,951,576,424,653,581,361,690,774,410,172,697]),(10437,[689,535,949,397,266,419,823,735,461,513,533,256,181,887,666,409,565,483,437,233])],[(10558,[581,555,602,579,447,538,423,442,499,641,663,611,490,355,544,544,510,586,566,382]),(10366,[648,817,391,310,362,646,561,392,532,285,210,724,499,477,669,637,741,285,627,553]),(10815,[615,378,597,565,778,594,506,876,563,673,250,353,587,269,687,647,263,345,699,570]),(10900,[650,393,616,581,811,535,535,840,543,667,251,360,611,265,687,644,276,345,730,560]),(10291,[643,828,350,386,367,635,559,391,509,227,218,727,501,432,653,683,703,302,585,592]),(11310,[894,517,391,355,709,791,678,288,783,696,632,650,372,620,664,59,264,673,449,825])],[(10599,[585,572,590,579,446,553,414,468,505,639,667,604,505,361,531,536,517,588,578,361]),(10286,[629,786,396,314,357,627,563,405,552,235,204,728,489,441,680,629,757,318,621,555]),(10747,[583,375,590,565,774,556,512,857,577,668,257,343,560,264,699,656,262,342,740,567]),(10787,[607,356,641,584,788,559,564,817,534,690,246,361,586,251,695,626,287,305,713,577]),(11162,[570,505,511,589,618,413,829,804,657,419,648,1093,753,685,136,495,310,305,507,315])],[(10533,[561,574,588,602,451,549,411,447,500,640,663,599,478,365,545,528,505,567,575,385]),(10263,[642,780,449,325,393,667,625,359,510,248,201,677,516,430,606,637,787,275,601,535]),(11163,[689,428,651,572,823,583,548,839,518,705,268,346,632,288,680,653,292,341,746,561]),(11349,[613,342,883,909,308,405,309,344,641,385,195,705,856,764,612,594,416,812,535,721])],[(10789,[632,610,629,596,474,576,423,462,496,645,664,596,509,377,497,528,527,582,587,379]),(10502,[701,858,379,379,359,695,536,452,537,220,230,711,494,451,631,665,709,320,575,600]),(10945,[490,712,491,390,460,316,437,471,809,872,674,368,827,465,503,889,608,385,16,762])],[(10734,[596,594,653,597,466,543,434,452,547,612,667,618,487,350,527,544,505,587,567,388]),(12377,[439,196,672,434,668,877,559,477,422,524,970,769,353,709,804,1052,640,466,586,760])],[(10643,[503,473,408,516,604,536,562,503,319,668,489,484,682,658,566,512,543,552,577,488])]]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 400 20 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 160000 551 6072020 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 160000 551 6072020 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 160000 551 6072020 cN6 5 9 = true := by decide
private def cW6 : List (Nat × Nat × Nat) := []
private def cP7 : List Nat := [0,1,2,3,4,5,6,10,11,12,13,14,15,20]
private def cSh7 : List (List Nat) := [[11,0,1,1,0,2,3,7,8,9,10,11,7,2],[0,11,0,1,1,6,2,11,7,8,9,10,8,3],[1,0,11,0,1,5,6,10,11,7,8,9,9,4],[1,1,0,11,0,4,5,9,10,11,7,8,10,5],[0,1,1,0,11,3,4,8,9,10,11,7,11,6],[2,6,5,4,3,11,0,2,3,4,5,6,7,7],[3,2,6,5,4,0,11,6,2,3,4,5,11,8],[7,11,10,9,8,2,6,11,0,1,1,0,2,7],[8,7,11,10,9,3,2,0,11,0,1,1,6,11],[9,8,7,11,10,4,3,1,0,11,0,1,5,10],[10,9,8,7,11,5,4,1,1,0,11,0,4,9],[11,10,9,8,7,6,5,0,1,1,0,11,3,8],[7,8,9,10,11,7,11,2,6,5,4,3,11,2],[2,3,4,5,6,7,8,7,11,10,9,8,2,11]]
private def cU7 : List (List (Nat × Nat × Nat × Nat)) := [[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[(4,6,13,20000),(6,10,13,20000),(10,12,13,20000),(10,12,13,20000),(6,10,13,20000),(4,6,13,20000),(5,6,11,20000),(5,6,11,20000),(4,6,13,20000),(5,6,11,20000),(5,6,11,20000),(4,6,13,20000),(6,10,13,20000),(6,10,13,20000),(10,12,13,20000),(10,12,13,20000)],[(6,11,13,20000),(9,12,13,20000),(6,9,12,20000),(6,9,12,20000),(9,12,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(9,12,13,20000),(9,12,13,20000),(6,9,12,20000),(6,9,12,20000)],[(5,6,9,20000),(5,6,9,20000),(5,6,9,20000),(6,10,12,20000),(6,10,12,20000),(5,6,9,20000),(6,7,13,20000),(6,7,13,20000),(6,7,13,20000),(6,7,13,20000),(6,10,12,20000),(6,10,12,20000)],[],[(9,11,12,20000),(9,11,12,20000),(9,11,12,20000),(9,11,12,20000)],[],[],[],[],[],[],[]]
private def n7_0 : List (Nat × List Nat) := [(329182,[10338,8520,10515,8512,11418,9568,7417,9008,7842,7837,10403,8459,9361,8460,9587,8550,9257,8590,8801,9707,8361,9045,9444,8522,7553,9587,9430,10081,8905,10368,10723,9184,10497,6491,9285,9556]),(307123,[7948,9138,12179,11357,8502,9037,7413,11348,10189,8581,4418,8750,13536,8200,4726,7329,9506,10274,10316,10185,7894,6814,8045,8987,9803,8029,4104,9114,6189,7008,7506,8733,10778,7559,9669,3959]),(318419,[7449,5766,5989,7675,9756,12060,8991,8955,7472,7031,4587,11452,10331,10768,6661,9447,3856,11565,7289,10472,9661,11679,10720,9834,9493,6515,12907,5768,12063,10498,8585,7324,7786,7322,9906,10786]),(324542,[8839,5401,5154,10219,9988,10678,6428,9291,9126,6979,5570,12424,10498,11403,6035,10417,5591,9596,7923,10818,6735,9622,9018,12198,10986,5854,12392,8260,11719,11858,7474,9091,8176,8439,8857,11485]),(300513,[10406,6607,11539,9767,8039,8869,9682,10585,9365,10240,3074,8097,14048,6718,5890,8512,7741,7433,10420,7489,8159,6407,9285,7289,8228,7511,6150,10201,6763,6412,7392,9660,11137,8430,9294,3674]),(320691,[8232,12243,7228,8935,11622,10913,11806,6549,10607,9226,8356,12246,5403,7278,7693,10074,7296,8636,10788,7685,8288,12180,5981,8944,7420,13075,9854,9994,6992,6195,6849,14107,7720,5812,7252,7212]),(353998,[9528,9981,11217,8161,11892,9450,13804,6198,8041,8249,8665,10155,9511,8628,9079,6910,13191,7981,10108,11078,6413,12169,12768,11530,13297,7495,12356,9322,7707,4531,11741,7187,10854,13567,10840,10394]),(326590,[6416,8365,10368,6589,7073,10430,8333,5633,12075,7438,10761,8008,8969,9191,7465,8359,10330,7893,9827,9429,11326,9066,14493,12030,7380,9254,6606,9376,10469,12255,10779,10580,5245,12297,5584,6898]),(307728,[11984,11563,4937,7131,6650,10349,9428,9357,6159,7889,10572,7327,8006,11652,6676,9469,10826,10950,3921,4165,9232,9077,5934,9368,6189,9401,9645,7660,7634,8502,11123,7875,10221,11420,9821,5615]),(323970,[10784,7155,14493,11380,10127,9566,8746,6681,9896,9636,5989,9152,6856,8460,13262,8737,9335,11221,7411,7104,9332,5421,5148,9215,8864,8405,7856,5618,11474,7293,10522,9360,6558,11579,8089,13245]),(329783,[8428,8607,9094,8861,7363,10931,9910,8043,7511,10537,9367,8790,8807,10123,10284,11839,9231,9315,10513,7750,12020,10202,8511,6989,11163,8662,6254,16181,6519,10126,6543,3443,8237,8487,7802,13340]),(365254,[11842,13441,8479,9561,9563,12779,9565,9615,9487,12650,9017,8302,11724,9788,12712,9402,10419,6820,10627,10440,11811,9686,8134,9297,13193,11424,9605,6741,13960,12164,7763,9667,10207,8443,11399,5527]),(326448,[8137,6239,11308,6337,6093,8359,7940,6022,12898,9094,11273,7361,7248,11559,6133,5367,9816,7004,7332,8861,14421,8189,13364,12957,8620,8458,7788,10769,10908,10874,8591,13855,7970,9880,7723,7700]),(312423,[7757,11200,8859,11824,8707,10424,11418,4733,8826,10390,11784,10802,5100,7968,9281,9993,3910,8074,12968,9695,7063,10770,5795,8135,7688,8059,10223,8626,5200,8088,6907,14164,9028,6837,5528,6599])]
private def n7_1 : List (Nat × List Nat) := [(334332,[9616,9524,10029,8119,11278,8445,9304,9766,7651,9658,8267,9083,9666,9644,10877,8010,9888,9309,8734,8994,8086,9454,10115,8835,8024,8384,9255,9739,9019,10449,11419,9721,9655,6447,10281,9587]),(299644,[10399,7649,11936,9797,7491,8009,7371,9074,9788,10140,4888,5658,14602,8229,5047,8318,6837,7758,11497,8983,6813,6253,9192,9809,8314,8761,6857,8710,4773,6744,7505,7798,11299,7874,9893,5578]),(323308,[8948,6166,5431,10753,8461,11650,8158,8569,9378,6544,4123,12719,10763,7952,7915,8715,4440,10946,6766,10392,9087,11056,10750,10826,10813,5097,13797,7408,10310,11402,8665,8624,8243,8789,8876,10776]),(324606,[9352,5645,4767,9185,11977,9059,4901,7768,8787,8057,5438,11368,8825,10273,7297,12150,4553,12722,8037,10019,9924,11041,9841,12305,11084,5936,13302,8733,11138,10529,8247,7532,10734,8172,7352,8556]),(322741,[9549,7335,7256,11453,9904,4160,14164,10587,9202,9304,10898,9127,8379,7734,7159,6897,9859,7031,10432,9576,6289,11177,7527,9847,9935,9379,5268,5863,13323,10776,7884,7348,11447,8994,5943,11735]),(311163,[8616,10814,9193,10013,10175,9778,11464,5020,8885,11176,9769,13278,3213,7292,8983,8912,4850,6479,14126,6720,7788,11028,7603,9078,5079,11557,10910,10557,7794,7295,6493,8921,8044,5377,8371,6512]),(342199,[8710,10731,6421,8210,8070,15507,8172,11068,8105,12806,8806,4821,9630,8102,11401,7417,12372,8306,9844,10963,9682,10222,6203,10691,12647,11897,10389,7472,12391,10378,8434,8798,10155,8923,8937,5518]),(317921,[6927,9843,11289,6024,8921,9186,8007,3160,13371,9108,10029,8662,9104,10235,8144,6036,9113,7758,5804,8349,8424,7789,12146,10288,9726,9600,7640,10090,10397,12174,9528,10983,6080,10780,5590,7616]),(314962,[13813,10958,8227,7665,7957,9251,9205,9278,8088,8982,9559,7484,5477,10470,7261,10642,9964,10047,2640,6487,9952,12264,7736,8857,6204,6778,7357,9137,5584,10037,6638,7022,11399,12148,11326,9068]),(335152,[9629,10311,10691,9952,9397,11124,5293,7657,8984,10255,7688,11464,9527,7008,11193,10222,7679,10791,9757,8143,10624,5287,4953,8384,6900,10314,5772,6559,11670,7687,12198,10282,9482,13213,10632,14430]),(325099,[6618,5082,9848,8090,6300,8481,10370,5915,6925,9153,9376,7599,11916,10751,10526,14402,11688,8399,11136,8160,11977,11452,7146,7690,11290,8819,8034,12334,6990,11190,8792,5656,4761,7644,9298,11291]),(314377,[11590,14471,7008,7930,6024,11119,8487,12632,6690,5050,9514,9434,6202,11754,7680,9212,11512,8613,5315,4523,9887,11183,7586,10752,6163,5754,7299,9133,5539,9834,8368,7970,10914,11933,8559,8743]),(354762,[6709,8899,12018,10257,9901,9525,10323,8040,10097,5963,12855,8857,8090,11224,9474,7047,10192,10729,11511,10012,7378,11736,9292,9385,15005,7656,11249,10647,8071,4735,11492,8868,11236,13184,14528,8577])]
private def n7_2 : List (Nat × List Nat) := [(326765,[10209,9954,8776,8268,11847,8966,8898,9390,7498,8671,8454,9464,9058,8087,9549,8223,9874,9316,9657,9487,7998,8862,9556,7199,8809,8140,8668,10147,7992,11026,11275,8739,9557,8239,7494,9418]),(306581,[9917,8578,11943,9310,10479,8051,6817,9298,10375,9093,4784,7743,13943,7152,4717,9193,7007,8664,10669,7872,8069,7371,8581,8415,8400,10694,5881,10302,8805,5881,6779,6940,11680,7859,11269,4050]),(316875,[7796,5435,5354,11620,9488,11425,7092,8471,9111,6284,5892,11339,7127,10682,5120,8594,6461,10084,8064,10103,11319,10047,10557,9908,11056,3924,12895,8080,12385,10345,8947,6647,9680,6497,9865,9181]),(317225,[7921,9529,9038,9950,9266,6224,7833,13325,4799,10373,10130,10717,5264,7405,10231,9554,6735,5258,5076,11560,12120,8286,11308,8524,13524,11367,7403,8316,7489,5410,10349,9653,6257,8978,10599,7454]),(322335,[6593,6521,5029,12109,9028,4606,12278,11050,11227,10757,13484,9616,9208,6117,8120,6629,10472,7981,10018,6959,7734,9707,8197,10534,8561,9069,4800,4629,10069,11412,8115,8030,12475,9691,8387,13123]),(316828,[8483,6405,10129,7596,7340,8630,10628,7432,8315,9541,9332,10064,10579,10273,11289,10812,11661,9241,8612,5362,11406,8440,5736,9837,11397,8996,9186,13709,6249,10011,6188,4300,3840,5969,8430,11410]),(351102,[10107,12909,8132,9933,9412,13336,7672,9985,9294,13705,8360,5563,8510,9246,13668,7214,10352,9623,10902,10987,10387,11030,8772,8811,12514,10892,9552,7451,10543,12086,3563,7148,11179,10564,9467,8233]),(334445,[8816,10117,10008,5237,6552,7938,7756,4000,9921,8944,10922,11708,11218,10243,6904,6567,8806,7801,8677,9723,11467,7943,12816,8404,10033,9173,5362,11075,12342,13256,8456,13656,7631,12838,9798,8337]),(329015,[11810,9743,7975,10268,8620,9633,8416,8554,6503,8561,10966,8376,8714,11820,7789,13916,15089,8728,4932,7772,10067,12322,8819,11194,4093,6071,8498,7522,7201,9001,9374,9248,9741,12550,9584,5545]),(323093,[7827,6606,12868,9861,7807,10712,7388,8946,6579,9457,7586,10039,7661,8356,11843,9381,8059,10554,11147,4371,9962,4469,5347,8285,7573,10705,9771,5722,12633,7596,12218,9936,10710,13921,6218,10979]),(321905,[8787,9296,12047,9917,8344,10687,7841,7332,10438,8260,6017,8048,7151,8254,13379,9505,6987,12574,8409,8026,10952,5771,4803,8560,6664,7255,6024,5000,12504,5910,14560,10161,8091,10514,10039,13798]),(336228,[11109,8364,8890,6116,6065,7280,7525,13034,14379,8241,9966,10369,7121,9867,10193,13898,12110,10356,11691,13296,4510,4769,10577,6720,6897,9955,12889,8430,9510,8997,7465,9458,8092,7689,10608,9792])]
private def n7_3 : List (Nat × List Nat) := [(329581,[9907,8602,10803,9064,11517,8922,8890,9581,8231,7475,9884,8395,9112,9231,10172,8108,8704,8213,9579,9692,8157,8784,9031,8136,8936,8435,9468,9146,7729,11544,11786,8569,9838,8065,8885,8990]),(304924,[7808,8763,12260,8617,9278,7976,8257,11358,10767,9748,2658,7466,13476,9106,5646,7874,7708,9474,9499,8536,8733,8541,9134,8674,7791,10310,4618,7821,6413,6980,7090,6801,10601,7157,12201,5784]),(319463,[10645,8182,7155,6230,7074,9726,9497,11737,12577,8112,11298,9122,6526,8694,10990,14084,9777,8402,11769,7657,3871,4652,13544,7440,7516,9224,9093,6456,9598,8347,7115,8480,7569,7142,9782,10380]),(311592,[9682,8491,4467,10558,13037,5239,5957,10978,6477,10166,10408,9840,8579,8598,11077,7659,9382,8348,5046,10065,12039,9504,11969,5413,9760,11165,8992,7613,6550,3698,9498,9893,4515,10538,9052,7339]),(333975,[11237,6597,11120,9997,9782,11238,7995,8408,8014,10779,6123,9641,6883,9044,13533,7860,7578,11589,10987,7238,11806,5663,6548,8868,6860,8910,5936,7817,11504,7732,9158,10702,10492,13987,9062,13287]),(327061,[7959,8179,9534,8695,5071,10133,8001,5926,5948,7078,11465,10608,12893,10720,10351,12544,10382,8148,10044,9563,12210,10615,6762,6547,11353,10658,6892,13350,7768,8914,7947,5223,7348,6624,9145,12463]),(361594,[10577,10832,8720,10188,9035,12511,9492,10717,10715,12836,8376,5349,10522,6413,12693,11507,11904,7009,10458,12073,11160,12161,8167,10828,11622,12113,10845,6525,13050,12879,8518,8357,8656,10054,10051,4681]),(313863,[8741,8671,10370,3758,6624,10174,7193,5963,10451,10160,10655,8288,8253,8937,5715,4351,9316,8752,7475,9135,9749,7995,11733,9179,9498,9267,7979,11574,12504,11138,10793,11371,5668,11309,4828,6296]),(305186,[12789,10634,7951,10248,6944,8979,9314,6874,6359,9158,11769,8081,7041,10888,7385,9859,11757,8889,2700,5896,8406,8809,5884,10321,4728,5082,9473,7496,6716,9537,7576,7697,9955,10886,11757,7348]),(342505,[6338,7731,8865,6804,8213,11602,12676,9870,7272,9827,10120,9876,13430,10947,9473,13786,9640,9910,10284,8987,13225,7842,7138,8748,11046,9933,7593,15407,4609,10948,7857,6356,5707,8744,8555,13146]),(313104,[7398,9850,7086,12261,9995,3336,6440,13168,5035,10380,8327,6431,5966,9755,8729,9426,8364,4503,5841,11690,12901,6408,10905,7792,10480,10822,10230,10403,8271,5084,9706,11423,6210,9415,9199,9874])]
private def n7_4 : List (Nat × List Nat) := [(334324,[8879,8707,9135,9638,11278,10027,8113,9596,8892,9617,10070,9430,9755,9254,9078,8716,9058,7298,10034,10335,7284,9708,8996,8378,7707,8589,8619,9924,7539,11528,11159,9088,10221,8992,9312,10370]),(343495,[7560,8105,9676,7950,11456,10065,13797,8015,9218,7608,9809,8628,8806,9903,9530,6165,11752,9065,9163,8988,6277,10343,10385,9427,12956,8288,13129,9861,7815,3441,10010,8568,10730,14197,13366,9443]),(327704,[12460,9250,9347,2414,6208,8228,7892,11899,13975,7864,11607,10320,6783,8833,7926,13151,10888,10031,11478,12961,5245,5940,13352,7264,7997,10701,10417,5304,8196,8766,6642,9087,7088,8529,9241,10420]),(323361,[13602,11887,6326,10758,6238,10141,8593,8388,6873,6853,11882,9662,7416,11040,7559,10651,11232,10890,4600,6590,10195,10513,7910,9796,4721,7511,6690,9238,7256,10230,8679,8662,10372,11305,12897,6205]),(321195,[9871,7617,10921,11454,8544,9720,8102,7021,7484,8835,5149,7190,7357,8187,12536,10525,9258,10867,11155,9473,10038,6420,6326,8139,5082,6979,6115,6071,12994,7497,11280,11615,6868,13432,8136,12937]),(318985,[6884,6152,8856,6910,6081,10785,10351,8447,6203,8694,10575,10021,10660,10804,8585,12870,10329,7967,10384,7030,10021,8690,5280,8098,12299,12032,7792,14739,8647,8038,10352,3475,6780,8264,6095,9795]),(340937,[9987,12841,8988,9823,9487,12138,10199,9302,10852,12103,9207,4602,10146,8412,13416,8249,10470,6465,9713,10081,10273,8361,5565,10814,12480,10600,11967,5382,11009,12907,8097,5922,7891,7992,9729,5467]),(327901,[9065,9450,11150,5926,8842,8332,8458,5623,13345,8872,9187,9091,7187,11018,7012,4532,9464,8468,7313,8737,12771,8112,11992,8397,10062,10016,7389,11396,9355,13711,7938,11275,7957,12272,6004,8182]),(359433,[10400,12379,6473,11067,8002,14319,8447,11271,13558,14243,9700,6581,11246,7925,14224,9783,11354,7017,9157,8793,9802,8660,7940,8847,13510,8456,10820,9590,13579,10040,8391,9944,10694,7224,10068,5929]),(333462,[7067,9306,6307,12242,9495,2636,14491,12155,9376,9080,11496,9979,11105,7532,7194,6626,10229,13036,9124,7302,6258,10100,6928,10080,9544,10406,6783,7356,12842,12064,7680,10340,9071,8544,7921,11767])]
private def n7_5 : List (Nat × List Nat) := [(344086,[10298,8848,9901,9771,10995,8565,8294,9916,8274,9500,9582,9011,9610,10029,10173,9410,10246,9224,10660,9219,8687,10487,9656,9023,7403,10087,8840,10116,8531,10296,12486,9814,9145,8360,10110,9519]),(297566,[7164,6077,11968,8896,6144,9323,5795,10336,6732,10090,6307,7561,14107,8027,3397,9213,9057,9538,11661,7280,6877,5854,6402,8231,8542,12379,8083,9733,8338,5484,11065,6170,10681,10870,6338,3846]),(323424,[8233,12040,10505,9384,8737,9932,10385,5579,9877,10017,10092,11654,6083,8408,6549,9099,6943,7686,11994,8140,11149,12289,5857,7345,7653,11503,12190,7173,5751,8317,6966,14150,9278,5621,7327,9518]),(344777,[4881,11748,11289,8839,9851,9040,12928,9829,9999,7898,8523,8467,8359,9221,8437,8048,11258,7094,9937,9289,6518,10493,9219,11016,11310,6051,13232,11252,7003,6484,10013,8041,10197,14660,12327,12026]),(331202,[10230,9623,10451,5360,5811,8574,8389,12473,11351,8449,12944,10382,6836,8315,9522,12206,10534,12188,11790,10622,6876,6119,11854,4965,6713,10543,11599,6188,10959,8610,6004,7550,8079,7600,11143,10350]),(321946,[6395,10539,9185,9855,10776,5831,6801,13462,4722,8968,11562,8002,10910,8576,11747,10397,6565,6399,6214,9135,12352,7887,12569,8479,12012,9399,9549,7771,6574,6596,7241,12538,6493,9603,7601,9241]),(327235,[7836,7670,6766,9559,8382,2792,11849,12586,11532,11667,12215,8929,10655,8149,8796,6348,10505,10033,8934,8269,7717,12287,6245,9352,10177,7636,7092,6648,12195,9299,8572,8653,12143,8319,5972,11456]),(327931,[9660,8770,10123,8282,5453,7953,10159,4021,10353,8974,11528,8724,8936,8486,8786,4772,8026,10768,7151,11947,8633,8047,13865,12623,6656,7840,8462,13445,11541,10818,9674,13284,6366,10272,6702,6831]),(329442,[6995,9503,10685,6586,7364,7727,8939,4017,14002,7056,9452,8576,7919,7403,8262,6798,10154,9756,5623,9422,11657,8930,15095,10301,8327,10389,8774,12651,10286,13179,11214,10591,8942,10117,6003,6747])]
private def n7_6 : List (Nat × List Nat) := [(320828,[9551,9398,9509,8432,8278,9916,9893,9028,7853,7326,10102,7498,8112,6962,10640,8332,8061,11509,8151,9047,8586,8748,8155,8317,10589,9031,8330,9532,8458,9139,10221,9322,9539,7412,8596,9255]),(336383,[6717,10780,7603,11141,8143,0,11785,11891,9916,11150,10605,8920,9714,9245,7011,7190,10778,12002,9831,6919,6633,12546,7308,10509,9976,8834,8466,7449,13648,12316,9851,8753,10128,9054,7483,12088]),(336067,[8613,11194,13867,11362,8310,10745,10930,9810,11168,10816,10075,13041,5866,7027,9125,9016,4386,6957,11002,7415,11310,12858,6450,8286,4271,11726,12681,10823,7972,6999,7108,11363,10420,7599,6817,8659]),(356685,[4815,10617,10286,8506,12923,10463,15965,9750,9283,6989,11221,7469,12120,10997,10785,8773,10427,8766,10124,9128,7360,9265,10207,9784,10750,7451,12209,11729,7533,4919,7692,10504,11179,15016,11746,9934]),(340836,[9757,7871,8053,7003,4846,8377,8338,12844,15390,11036,10889,10554,8901,9085,12213,13995,12846,8992,10297,10155,5276,6329,10837,5478,9421,7039,12163,9820,9885,8483,8175,11569,10170,6642,8972,9135]),(312539,[6746,8245,8066,10076,8410,4319,6611,12719,5043,10311,8497,7518,5678,9091,9458,9975,7815,5131,4494,11801,13164,9231,12709,10645,11444,10768,8906,9243,9565,3044,9164,13009,4920,8031,9914,8778]),(363664,[11848,13359,8386,11030,10345,12991,8605,9138,10387,11238,8308,4625,11269,10399,12842,8551,10065,7720,11017,13132,11538,9116,7257,11617,12384,12611,11439,6674,12614,13293,8589,6894,8313,8720,12626,4724]),(316878,[13461,11063,7531,11089,7691,10182,8615,8599,6306,7152,10066,8897,6411,12020,4967,12472,12914,8453,2378,6009,9629,10401,7483,9006,5146,5455,7191,8185,8077,12356,9191,8629,11272,9871,12870,5840])]
private def n7_7 : List (Nat × List Nat) := [(333060,[10328,9186,8934,9165,11887,9031,8424,9557,8057,8307,10609,8086,10119,9821,9746,8004,9204,8842,10083,10183,8390,8331,9010,9074,7066,9454,9998,10292,8585,9835,11373,9142,8864,7370,8815,9888]),(303578,[8300,7606,11182,10409,7741,6564,8251,8215,10306,8794,4643,5889,13475,7543,5533,7013,8017,11640,12211,8634,8785,5968,8789,8697,8876,9709,8525,9269,5845,7398,7798,7681,11070,7601,11777,3824]),(324316,[6672,6153,6426,9456,9870,12618,7763,9223,8885,7194,5422,14134,9605,13850,8092,8854,6835,11873,6656,12277,8932,8697,9550,10651,10078,5086,11805,7126,10960,11047,7507,7989,10005,6380,7567,9078]),(333387,[7995,6610,6731,11324,11507,11651,6027,8739,10077,8577,6310,12499,10099,13446,6480,10828,4928,11460,6094,10735,7958,10044,11178,11276,10969,7536,12926,7138,10571,9987,8127,6866,9093,8913,7959,10729]),(315820,[9092,9569,10986,11447,7639,7855,7350,11128,9708,9283,4448,7333,15368,6093,4550,8484,9141,11698,11087,7612,9617,6169,10195,8978,7406,10256,8631,10416,6562,7171,6994,9027,10825,8453,9463,5786]),(312022,[6526,11961,7872,10071,10985,9835,9651,3719,11273,8353,8228,11044,4730,5872,9138,10756,7629,7768,9013,8341,9583,12442,6864,7422,6295,14581,10046,9128,6467,7062,7669,11551,11379,5637,5384,7747]),(325704,[10118,10472,9768,3983,8937,9290,9150,6472,14771,6780,10186,7088,9879,9891,6465,7653,6873,6689,8517,9799,10582,10055,13298,11826,9712,8937,4742,9994,11898,10606,10241,11790,4655,11327,5874,7386])]
private def n7_8 : List (Nat × List Nat) := [(337506,[10362,9667,9498,8847,10159,9366,9364,9571,8122,9089,8653,9318,9859,9956,11362,7830,9386,9519,9497,9149,7660,9542,10481,9325,7933,8674,9169,10231,8440,10430,11720,9809,9653,6490,9847,9528]),(302297,[8311,9100,12375,10724,8266,7955,4991,10372,10449,10464,4632,5841,13816,9410,3569,7936,8552,9007,11454,9142,7356,8182,8391,8837,7906,8350,5546,7672,5373,7452,8005,8341,9807,7711,10491,6511]),(328370,[8847,5817,6063,9865,11347,10439,5956,9412,9527,5455,6039,11677,10165,10957,6041,9551,6849,11407,8083,9421,11040,10410,10248,11384,10461,5830,14357,7158,10661,11641,7364,7992,9523,7837,7894,11652]),(331379,[8742,7164,5499,12522,10934,12590,7126,8245,9116,7842,6797,12038,10176,11481,6391,10239,3336,11812,8929,10190,8501,10424,10075,10309,11043,4412,13319,9612,12524,9850,7673,8509,8076,8347,8242,9294]),(330173,[7458,7840,7384,10978,9466,3115,13906,12141,9961,9305,11710,11811,8995,8684,6603,7471,10353,11506,7632,11070,8101,10376,4955,8321,11327,9581,3810,6559,11649,12754,9688,9516,11946,7267,7763,9171]),(346791,[11744,11966,8221,7730,9938,11733,8571,9049,7239,12684,10151,4219,9837,5955,11551,7655,9747,9553,10955,12395,10229,10923,7886,12542,12311,12074,10368,7797,13721,10509,5700,6160,10178,8761,9000,7739])]
private def n7_9 : List (Nat × List Nat) := [(335270,[9170,9328,9437,8160,9858,9219,7892,10123,7746,9491,8461,9177,10065,7519,9958,7740,9319,9431,8991,9119,9351,9735,9528,9100,6950,9543,10270,11201,9478,9952,11368,9313,10830,8047,9434,10966]),(305452,[9949,9162,11187,12177,7258,8147,7733,9075,7815,10145,5042,8175,14016,8096,4232,7550,8378,8705,13580,7905,9212,5297,9097,8951,7738,7651,8391,9837,8075,5675,6888,8298,10173,7138,10526,4178]),(319317,[7757,6376,5958,8737,9907,10291,7934,9314,11517,5282,6286,9620,9425,12292,8379,8988,2961,11079,7711,12581,10509,9925,7223,9999,10024,5393,13780,7759,10599,10999,9910,6072,9322,8668,8715,8025]),(307813,[7594,8828,6787,12543,11080,4221,7073,13609,5545,9477,8612,9537,7680,7723,10031,9284,7584,3836,4836,10512,11041,8131,12444,7570,11004,10035,9878,8354,6910,5155,9461,10431,3787,9206,8860,9154]),(324763,[8222,7414,8189,8253,6553,10556,11918,6736,6999,9020,9141,9674,10989,10334,11014,12650,10036,9401,8918,9626,11219,7924,5758,9053,12479,10374,6399,14201,4823,10211,9407,5467,5201,5841,8245,12518])]
private def n7_10 : List (Nat × List Nat) := [(330135,[9657,8464,9451,10008,10187,8679,9012,8727,7758,7784,9153,7890,9521,9590,11061,8297,8206,8856,8847,9677,7395,8976,9816,8539,6895,9851,9509,11069,9527,10917,10829,9585,9980,7603,9746,9073]),(304052,[8889,10688,12884,8785,8164,8553,8462,11792,9742,8465,3884,8359,13409,8851,5864,7196,8887,10224,10243,10598,8563,5681,9993,9056,6767,8354,5273,8359,6343,6617,5722,6769,11033,6392,9911,5280]),(325361,[13606,7509,8608,4899,6294,7275,7887,10762,13009,8503,9658,8587,4747,8164,8066,13265,10993,8664,12229,12765,4704,5488,10081,5212,9870,9628,11519,8176,8167,9537,7991,8968,9234,9161,11331,10804]),(322509,[7821,5386,9956,9725,9746,11212,8948,7360,9439,10528,6061,9692,6274,8265,12825,9150,8407,11297,10368,7467,11905,4334,7388,8999,6157,8885,4345,3667,11820,6972,12521,9703,10112,11933,10488,13353])]
private def n7_11 : List (Nat × List Nat) := [(337152,[8390,8997,9329,9989,11122,9719,7064,9569,8673,9303,9626,8766,9937,10032,9283,8313,10335,7872,9360,10708,8186,9411,9322,9073,6826,9643,9370,9935,8434,10479,10832,9809,10089,8473,9742,11141]),(348188,[7590,9035,11184,8236,12759,11552,14703,7028,9083,7424,9507,10285,9070,7414,8789,6700,13062,8852,9487,8706,6927,10309,13048,9992,14754,7698,12461,8495,6006,4516,11096,7369,11529,12154,11315,10053]),(318580,[15342,9550,3787,10719,8753,11348,7384,9424,8754,7127,12722,9494,8890,9416,7936,9188,11677,10251,4426,6048,10740,10747,7056,8341,5864,8832,7487,8825,6090,7705,8787,6944,8619,12670,11110,6527])]
private def n7_12 : List (Nat × List Nat) := [(335809,[9810,8783,9576,8157,11428,8864,8622,9959,8000,8982,10154,9082,9092,10435,9318,9960,7557,9088,10807,6966,7814,10357,10006,9100,8742,10142,8199,10472,11477,8599,9244,9671,9329,9481,9698,8838]),(318197,[6504,9499,11746,9185,9911,10353,10853,5121,8008,12347,9341,10931,7523,6885,9465,12510,8755,8015,10898,9719,8987,14081,7501,7842,4328,11095,11233,4784,5971,8502,6776,12707,6606,7464,6587,6164])]
private def n7_13 : List (Nat × List Nat) := [(340581,[9816,10053,9234,8218,8813,9831,8492,10677,8555,10005,9347,10647,9843,10831,9783,7950,9139,8135,10069,7140,9559,10101,10664,10307,8439,9749,9854,9389,8324,9284,10047,9945,10856,7808,8662,11015])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 6400 36 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 40960000 9105 2984436900 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 40960000 9105 2984436900 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 40960000 9105 2984436900 cN7 5 9 = true := by decide
private def cW7 : List (Nat × Nat × Nat) := []
private def cP8 : List Nat := [0,1,2,3,4,7,8,10,11,12,13,14,15,20]
private def cB8 : List Nat := [0,0,130,140,0,0,140,0,0,0,0,0]
private def cA8 : List Nat := [0,0,3,3,0,0,3,0,0,0,0,0]
private def cSh8 : List (List Nat) := [[11,0,1,1,0,4,5,7,8,9,10,11,7,2],[0,11,0,1,1,3,4,11,7,8,9,10,8,3],[1,0,11,0,1,2,3,10,11,7,8,9,9,4],[1,1,0,11,0,6,2,9,10,11,7,8,10,5],[0,1,1,0,11,5,6,8,9,10,11,7,11,6],[4,3,2,6,5,11,0,5,6,2,3,4,10,9],[5,4,3,2,6,0,11,4,5,6,2,3,9,10],[7,11,10,9,8,5,4,11,0,1,1,0,2,7],[8,7,11,10,9,6,5,0,11,0,1,1,6,11],[9,8,7,11,10,2,6,1,0,11,0,1,5,10],[10,9,8,7,11,3,2,1,1,0,11,0,4,9],[11,10,9,8,7,4,3,0,1,1,0,11,3,8],[7,8,9,10,11,10,9,2,6,5,4,3,11,2],[2,3,4,5,6,9,10,7,11,10,9,8,2,11]]
private def cWK8 : List Nat := [40000,40000,41950,42100,40000,40000,42100,40000,40000,40000,40000,40000]
private def cBK8 : List Nat := [20000,20000,16250,16250,20000,20000,16250,20000,20000,20000,20000,20000]
private def cU8 : List (List (Nat × Nat × Nat × Nat)) := [[(7,12,13,5000),(7,12,13,5000),(5,6,7,20000),(5,6,7,20000),(5,6,7,20000),(5,6,7,20000),(7,12,13,20000),(7,12,13,20000)],[(11,12,13,5000),(11,12,13,5000),(11,12,13,20000),(11,12,13,20000)],[(5,6,10,5000),(5,6,10,5000),(5,6,10,5000),(5,6,10,5000)],[(5,6,9,5000),(5,6,9,5000),(5,6,9,5000),(5,6,9,5000)],[(8,12,13,5000),(8,12,13,5000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n8_0 : List (Nat × List Nat) := [(720407,[14463,16503,14905,16154,13675,16916,12688,12337,16347,13028,11880,15053,16890,17239,14180,15909,14929,13529,14592,18242,11543,11550,16628,14155,13053,17304,14455,15032,16362,13647,14040,16574,14722,14991,17787,17408,18060,12634,16504,14363,13121,14737,13190,14638,15440,14883,17210,16917]),(676221,[14043,18961,20175,11180,6619,12995,13937,11982,14214,14221,24492,10608,15222,19019,15887,16233,15370,13308,16477,15636,13978,16105,21392,9780,7500,11526,13348,14544,11271,12005,11440,6756,16224,10097,13868,11102,7021,17958,16634,15526,14407,7217,18864,19421,13270,10219,15324,18845]),(708287,[12065,14666,20208,20048,16378,14166,8416,14380,16473,8902,14181,14862,7827,15499,16252,19683,17401,8344,19614,4401,18102,14757,11261,21158,16366,23571,13947,13612,17409,15344,16328,8345,13835,17037,15913,8000,13601,10494,15622,16741,12426,16949,17547,13800,15082,19449,10860,16965]),(721554,[12659,12626,18247,20477,9547,15257,10561,14270,19115,12242,12125,15712,13114,17122,22199,19467,15181,9790,22585,11268,19003,16458,12613,23037,18968,18348,11809,16143,18532,18849,18158,5926,9775,12390,17412,7439,12610,11104,16592,14937,12079,18692,18088,10262,16762,17221,10819,13964]),(683863,[14643,16399,22486,9427,11073,17619,11279,7752,12838,12680,18409,14182,17785,20372,13889,15061,17687,17074,17301,15311,13430,19540,22056,9884,7493,8124,18971,10711,14349,13297,12623,7595,17256,11219,11043,11814,10763,17575,17727,18409,16730,10469,18495,15804,11961,9324,12221,11713]),(726290,[18712,15748,18563,17991,16352,13169,17540,11760,6010,13474,17559,17836,15420,14874,18252,17579,10756,20600,12298,17445,13680,16246,8903,13348,16484,24238,14802,18563,8401,17478,14467,11945,13657,9624,15110,19188,18934,16221,9972,6161,24145,16295,16444,13439,19808,8997,12344,15458]),(737089,[12987,15346,7710,24153,17454,18109,19946,14243,25309,8573,15870,17830,11239,10488,14922,15148,14268,20680,7566,11444,12097,20333,18009,10287,17035,11592,17133,16791,15838,8986,16354,18398,11771,15897,15411,17018,14507,16504,15380,16193,14688,14660,21145,21987,15047,15715,6255,18773]),(685926,[12920,13902,6800,12642,16122,9597,12366,13619,14068,20093,10875,13641,14710,7089,16773,11925,18261,14540,22136,10222,10248,10618,18620,13391,12016,11692,14021,28154,11943,12092,14315,11891,18031,14527,10825,17496,19619,18606,12269,16078,20300,17072,13150,9464,7355,19961,15286,14585]),(739336,[8497,16063,20009,9944,16816,14808,13675,17185,22903,14636,13691,10657,13037,17378,18069,11317,13622,23951,9574,18764,12690,16727,10361,18164,19040,15844,14630,16378,14353,17331,15103,17586,18444,18318,8056,10049,13237,15825,18149,21231,19076,19071,6796,12306,19044,11697,20464,14770]),(701779,[16504,13039,14306,15437,16576,19049,11584,12520,14255,24613,20472,17107,20027,10756,13675,13178,5660,6925,7910,15970,13612,11727,10967,17404,16343,11403,18980,10927,12661,20643,15666,9453,17542,17122,13956,16250,15643,17420,16119,17448,8550,15841,9920,20597,12322,18653,11049,13998]),(730859,[19406,12427,20770,16674,11062,14057,12962,16087,9104,16605,24151,14616,21000,16143,11386,19338,13676,16166,13232,12001,16502,10245,17495,16982,20112,12355,11532,15064,15734,6587,18768,22996,13294,24109,14446,14720,10917,13612,13217,12823,15168,13994,18424,8304,14725,18896,18205,10770]),(751086,[17869,15819,11442,8408,20244,16073,7440,25763,12965,17087,14693,12780,11959,20050,14962,11662,21980,20783,17716,19137,14798,11787,9540,15846,12136,16127,14255,10248,16551,15454,16239,15752,13388,13240,16550,17937,14722,22913,15056,14061,10685,15871,21962,19559,18923,19835,13598,15221]),(687790,[15181,13650,9834,16894,15328,14767,11529,19116,10265,18823,12809,14893,9394,4710,11546,11348,14627,13014,23453,16803,8457,14751,15437,15916,8653,9795,14331,24296,12746,10483,15838,14397,16808,13763,15129,14500,16110,12783,8486,23102,18717,20124,17366,10223,11436,12281,18002,15876]),(722933,[11162,13429,15296,10593,18920,13072,22274,25329,10546,10488,13562,7456,18491,14339,13270,17067,12028,7045,17438,13919,16604,19915,20530,10611,22211,16710,18568,15164,16741,14705,15706,17233,18682,9087,16769,22806,10080,10613,16696,15166,11673,14791,10578,17033,16126,16819,15862,9730])]
private def n8_1 : List (Nat × List Nat) := [(724868,[13203,15329,13872,16812,15578,15115,12913,12761,16612,12199,14677,15917,14712,16778,10686,16501,16315,13939,13327,19542,16185,14134,16998,14535,16293,15820,12962,16043,16203,12913,11866,16018,17162,14200,16453,12885,17185,14104,12367,15165,14638,17171,14989,17120,16478,16812,16147,15234]),(701023,[13988,16461,21261,9593,10180,16158,12464,7082,12996,16213,18193,6847,16133,20276,16201,18773,15983,19006,17692,13924,16705,20815,19363,10328,8277,9922,17180,14349,13987,10624,11946,4848,13729,11791,13865,14476,11244,17637,16311,16699,15724,16414,19907,20177,14155,10099,15336,15691]),(713407,[11602,9614,17285,19215,14649,14720,10765,14726,16750,9629,14896,16970,13381,17800,19089,17664,14725,12619,24267,6928,16736,15249,15222,20594,15398,22020,11180,10037,16635,21123,17201,10382,15499,13921,8603,9808,13949,9818,14915,17470,12642,20475,20373,10706,16876,16089,9118,14074]),(719799,[11345,13270,18674,18287,12590,15005,12084,16791,21023,9424,13897,15765,14300,13628,24004,18922,18921,10672,20266,9653,13610,13234,15456,20203,13656,23899,17095,12452,18677,20044,15756,12109,10346,14076,12533,6620,13619,9321,14849,14896,9464,19043,19140,11641,12530,18764,13365,14880]),(766218,[15584,18091,9467,12495,18655,11148,21181,6354,13391,17558,15870,19958,13718,19393,15900,13997,17265,16776,17211,17421,23259,19487,16001,11951,13758,15014,18058,11870,9243,22208,21682,19012,13979,20269,20098,14144,17292,14092,13875,25816,13548,10773,16363,12459,14718,14225,15077,16514]),(712940,[21087,14525,20246,10864,18677,16446,17005,12158,10222,12346,13414,19573,12419,13443,18087,10211,15253,15899,12109,21964,11747,19836,6819,13528,18455,22636,16682,18151,6998,12070,17585,11585,15248,10574,14936,17063,18287,11962,12887,4220,20884,14643,17474,10826,16222,18157,10958,16559]),(787818,[19881,18109,15215,13540,16824,16370,10775,22619,13782,13494,11954,10490,12714,16170,14542,12400,15217,17564,17428,19730,11550,14354,12435,20599,14772,14368,13513,15975,20132,24239,14739,14641,18160,17671,16331,16818,14752,29944,20077,14627,14141,16330,19349,17983,20717,14153,17486,19144]),(674765,[14068,19597,8686,21197,17964,18705,10577,14748,10189,22574,13443,10651,11993,6738,12525,11969,10946,13381,19905,14876,5619,13258,14613,14888,9078,11895,15073,18975,10902,12880,12386,16301,15019,15870,15144,14595,14047,11092,11077,20930,15350,20626,15801,7620,11581,12631,16155,16627]),(705883,[9339,18253,18240,9727,15930,14841,12279,23599,21602,14240,18293,14798,12500,17516,14626,16747,9500,20907,12849,19397,17621,15560,8401,15184,15924,13954,15790,16892,12331,11073,15333,17285,13404,22159,9495,8688,15842,12287,18943,17949,17182,11856,6369,10085,14274,10439,14739,11641]),(684151,[15162,13213,10500,14365,15845,15774,8587,15118,14587,18825,15499,21272,19609,7728,19772,17146,10380,9816,7905,14971,21939,10319,9069,18884,17388,10167,17012,7819,9300,13869,15590,11164,14939,7944,12001,17380,13797,20859,14985,16246,11590,16659,11263,21427,11898,18672,15617,10280]),(737794,[17642,14973,16115,15734,11482,11866,14205,13665,10406,18757,14594,11820,25276,15916,11294,16116,16782,19070,17440,9495,16809,9670,21885,17261,20984,15828,14553,15382,15595,9130,20409,22103,16147,20500,11154,12993,9669,20601,14195,9262,18970,14180,13232,9284,11984,23297,17648,12421]),(706190,[8305,14325,21689,7413,11679,18219,10803,20106,18298,19308,12595,15376,8628,16100,16095,16972,12327,25250,9867,15062,12606,13521,10494,14020,21260,15379,11953,19813,16059,17498,17775,17982,16468,16888,11953,10868,16055,8516,15582,20436,16383,10783,7984,17516,14313,9474,15106,11088]),(758115,[16724,23315,14463,11516,22864,8903,22554,8180,13481,18011,11932,18512,14788,12670,18473,19502,16059,17950,14635,15081,25710,17672,17625,11401,14293,12071,12809,12865,15613,23478,19677,17372,13889,14621,18244,12940,17362,11738,13385,19538,10775,10217,14766,9956,16746,14878,18878,19983])]
private def n8_2 : List (Nat × List Nat) := [(715164,[13878,15124,13031,14128,14360,17365,12164,11538,14648,11088,13892,16354,17069,16215,11422,14215,16117,15220,14182,18806,15781,13478,17156,14449,16355,15507,12390,17397,17895,16987,14275,15153,14790,13037,16206,14822,17989,12494,15775,13733,13577,16113,15566,13929,15315,14212,15387,14580]),(685125,[12799,17521,20953,9568,11777,17724,16287,8416,13397,11562,18947,9944,14964,19812,20297,19173,14871,16587,16010,15386,9885,14091,23036,10748,6506,8996,19018,12931,12572,13328,13070,8712,14084,12475,10320,12830,11129,16975,17775,14147,14270,10749,21225,18171,10980,9964,17719,13424]),(712735,[13683,15805,16199,20328,12557,13811,10518,16474,22473,8544,16981,15177,12279,16173,19975,18031,14377,9495,21504,8467,17139,12325,14833,22806,16068,24390,17899,9964,16284,17053,14004,9250,15120,13797,14236,9165,13650,11323,14548,16678,11617,14318,15594,9346,16086,14868,9625,17898]),(737430,[13698,9504,17544,12455,16852,11730,21752,19646,9801,9270,16953,9220,16263,12139,18812,16296,16232,10268,20101,17216,12577,20354,16363,13996,22577,17189,18429,17527,17159,13398,14914,19132,17479,13260,16367,24938,13751,11306,21342,16381,11197,12786,8590,17721,14330,13500,15023,10092]),(766481,[18469,20129,15023,13665,21510,6674,21974,7322,16465,20413,13988,21144,11608,14342,19775,17724,21792,16674,17362,17084,21947,15802,15778,10063,13722,13205,14010,14579,12698,22300,16122,21741,17034,15579,17435,13024,16608,13831,9628,22365,8847,12544,16179,13446,14841,18340,16178,15498]),(738910,[23700,17087,20955,18710,10788,17051,13648,11568,10307,21313,18504,12295,19462,14991,9632,12966,12134,14866,11734,12997,12573,10992,21674,19296,20815,16575,17706,13695,17308,14261,18452,22458,12364,23131,10383,15267,7724,13455,14340,14767,15961,16589,13860,9706,11868,16442,16794,15746]),(756303,[16200,15244,14002,12130,17594,13299,9762,24858,13093,15724,17796,14443,13890,17745,11950,18875,15185,18423,20052,22859,12102,14596,9094,18945,8951,13832,16698,10715,18530,18721,13884,17906,12833,22399,17294,17590,16614,24617,16062,11422,10037,15864,21568,13586,15779,16090,13233,14217]),(670820,[18619,16854,6311,17406,16251,15157,7390,20327,10501,16961,11862,11100,9943,7881,13738,14181,15936,14513,19733,15419,12015,12918,15782,18465,11487,9384,16806,21144,8825,7015,17996,12907,14533,8398,14265,15772,15957,12285,7297,20536,15795,16834,13568,11208,15889,12825,16023,14808]),(726302,[4539,13207,14463,8149,16164,15741,10216,19015,23037,19933,15248,14790,12699,17173,13018,13389,13130,25537,16367,13892,15799,16090,14241,14802,19511,17055,14664,19628,12321,15395,15213,15946,14326,17665,6409,10784,15941,14413,17093,17203,20905,9977,7771,18356,15682,17398,18209,13798]),(704379,[14946,8369,14880,12052,16224,14017,14493,12678,17229,15551,13112,17150,23847,5797,16002,13451,9675,10702,5729,15448,15685,11158,13090,21605,15184,12425,15981,9206,10327,19416,16346,7774,19875,13232,11703,13895,16587,21579,15656,17061,13888,21197,13179,21684,13804,17782,17213,16495]),(673538,[13900,7775,11971,12684,16282,18570,12667,10021,13804,21145,11010,17956,20801,6441,17297,14890,5974,8304,7677,15614,18749,11669,10485,19121,15283,13728,15982,7601,11047,15120,14281,13031,18189,12721,17527,13368,17397,18442,17289,15527,13159,11202,16705,21125,7462,17292,13574,11679]),(727073,[14190,17943,16998,19385,15318,19310,20888,18739,4258,14055,12468,21690,17592,17747,20222,13138,11756,16627,11151,17022,13967,19028,11405,8980,11767,24892,16699,17268,7025,15939,14759,13965,14858,10377,14421,11716,15121,15327,13399,5694,22166,15924,14339,10790,17508,17321,13373,18548])]
private def n8_3 : List (Nat × List Nat) := [(721068,[13564,15995,12943,14769,13849,16573,14309,14033,16905,10715,15302,15164,17120,14098,11556,14477,16714,13620,15999,20101,14060,12098,14435,13914,15214,15288,13555,15864,17273,14461,14151,15964,16386,15698,15526,13728,14927,11026,15015,15818,15916,13487,15895,17849,17657,15770,15129,17158]),(691713,[12994,20696,20893,13449,13372,14368,11705,6285,10935,12751,22640,10677,11959,18885,17034,18855,17445,15115,13809,13289,12343,20741,21045,13082,10842,7826,15444,13068,13029,9464,9429,7061,16532,14188,13254,13620,12019,17228,15830,15320,14291,10602,19675,21319,13222,12675,17806,13602]),(648217,[14815,13934,11891,18239,11768,11522,21002,12700,16093,15873,9120,13470,13344,17507,14012,9113,20229,10831,18256,9015,17038,17009,7227,17410,9740,7762,11357,10502,16623,16650,6513,20070,11652,15674,15888,13697,12839,13543,12329,6688,20120,12915,7752,15685,12826,9015,15033,11926]),(706799,[11483,7464,16201,12418,16436,10620,18240,21738,10477,11292,15237,6825,18542,15755,13718,15243,17066,11390,15762,13195,13704,19806,17884,10790,20256,21096,20595,12847,16649,12266,14287,20114,15096,6561,18258,23051,14302,12150,14708,16341,6518,14776,9605,18208,12185,14734,17153,13757]),(687297,[12952,8769,15208,12524,14937,16350,12684,14520,14995,16410,15261,17359,23153,11725,15581,18551,6549,10132,6535,19267,17557,12125,7682,20836,7845,13759,16949,11439,11307,11942,21614,11456,16777,19829,18745,16205,16818,18186,13903,17240,10081,14148,12318,18638,7565,17010,9646,12215]),(740408,[27434,17594,16231,15943,10445,17084,9780,15383,12787,15074,16603,12715,21806,15464,18460,12956,17426,17243,11675,9638,17538,10453,17231,16515,22113,13814,15223,11848,12357,8609,17242,26362,14155,15790,12484,13893,10357,16490,13429,15346,16355,13920,17479,13387,14394,21792,15158,14933]),(765277,[15426,16418,12594,10648,17972,10597,8442,21219,12841,21028,14688,16583,12590,15644,12200,17473,19581,19431,18676,19432,10239,13272,17716,19548,14427,19022,13510,17465,19125,19812,14087,14310,13467,17674,19779,17562,14665,27294,18525,7216,16543,12573,18879,17600,16761,17025,10409,13289]),(693478,[16497,12913,8715,17450,17156,10651,10834,16549,12456,15411,13785,7637,11327,6094,14534,10740,12919,16701,17150,12761,7161,11826,15177,17110,11322,10551,17523,22901,12294,14869,14749,12326,19807,14236,15507,13678,18571,16592,12244,22880,19881,23212,15677,6753,18192,12296,18282,15581]),(711998,[10882,19851,20677,12331,17834,18370,11484,19819,20470,22025,15685,10646,10065,16670,15911,12735,5891,21705,11644,17777,10861,16227,15482,16039,18354,17665,9464,15595,11304,18850,12639,19358,15762,18952,10446,11634,14539,8397,18029,18577,14863,13143,5745,14471,12989,12587,13539,14015]),(749892,[24637,15091,19539,14944,9199,17772,15623,11909,12506,17147,16464,12089,20284,10111,11557,14757,15965,17179,15038,8366,19914,8776,22936,18487,19901,16353,20335,14839,16892,8136,16284,23788,8425,22578,9434,12434,14054,17223,14685,14298,18915,15448,13722,11634,17055,18618,18580,15971]),(757392,[15790,12562,8972,23960,19693,19534,22516,17988,27592,16768,15175,22999,12001,16390,13420,14221,13762,18958,11466,9078,13561,14202,17560,10379,14176,15139,18985,16932,18711,8373,16347,11892,16797,13250,13307,20813,12660,17350,21103,12163,12394,13377,19886,12599,16911,12686,15934,17060])]
private def n8_4 : List (Nat × List Nat) := [(715028,[13100,14821,13144,14662,12310,16761,12819,10307,17097,13008,14133,13573,16323,16879,13096,15565,14187,14774,15692,19943,15483,12252,13370,13358,16150,14954,11796,15948,17094,15018,13882,15912,15310,14262,16110,16511,16514,13691,13686,14350,14458,17094,16909,14667,18065,15282,15727,14981]),(725362,[13868,11120,10758,20688,20166,18328,19646,14704,24128,12152,13956,18791,11626,14309,10640,14949,13603,19445,11158,6733,10721,18290,19312,8120,15858,17685,14198,19513,16182,10472,15719,16852,12216,14788,18895,15168,12156,25111,14227,15139,7953,17008,14119,17632,18198,10798,11269,16995]),(660262,[16642,13165,13070,16856,12767,7558,17150,14363,18365,17427,16359,12287,12833,15483,10767,5778,19152,14358,13359,8917,15416,14240,15578,15415,8531,11247,10623,8675,14699,18088,12169,15992,13715,18655,19931,14084,19734,8375,11710,3456,20192,16117,9159,16597,12597,10582,15577,12452]),(706856,[14921,16225,17697,8384,16870,19896,6970,23972,18961,17566,13827,16481,9564,19430,16287,15521,15224,20805,14379,16442,16237,13781,9807,14163,19857,15536,9053,14562,7446,8726,16362,17276,14059,13262,8864,11618,15679,10752,18186,18892,16658,11586,5895,17251,16572,12653,18758,13943]),(684760,[9593,9714,8932,13737,14326,13319,13063,10799,16065,20218,13207,17998,21966,9394,16765,17047,9845,9646,10656,16306,16222,12831,12100,19610,16830,11619,14984,13209,10411,16296,18554,10079,18383,16193,11345,17121,13247,20934,15795,10845,14503,13202,9129,22522,6751,22984,12945,13520]),(747307,[24036,14446,21183,15819,9972,12925,16182,14302,12693,13852,15740,12411,21058,15470,15097,14582,14345,15184,8927,7971,14329,8232,17717,18718,20704,14327,13105,14631,15197,12217,19395,25246,17183,17406,11650,12266,10613,20522,14786,17512,20754,16559,19086,12357,18003,17948,17329,13320]),(749927,[19707,18737,12389,11665,19793,15295,9866,24967,11782,20268,14041,12482,10635,14900,12403,12665,13837,16693,13854,22153,11596,13835,16009,19420,12888,18143,13857,11694,20190,23784,13747,15339,13644,19949,18625,16706,9142,19693,14024,12426,14002,12887,24585,19143,15378,14952,11005,15132]),(693058,[17912,15230,9446,21497,16205,10726,11884,19704,10529,16133,14615,13375,12423,8523,15548,17457,13034,14376,18267,18709,11537,15822,11217,17743,5597,8417,15558,25389,14807,9644,13903,14596,16159,16720,11214,15718,14882,11176,11422,20862,16889,18715,15609,8113,12808,14252,14812,13884]),(774814,[16490,19805,13555,10445,17951,14065,11556,24292,9346,17348,14673,13678,11861,16077,11824,12865,18469,17182,20061,18762,11491,14108,11959,21145,15307,15212,15300,11407,22929,18237,14554,13540,13624,18638,18699,18000,16237,27549,21461,12927,12802,17479,19790,19364,17381,14245,12855,18269]),(673440,[14167,16584,14904,19394,14529,13763,21755,15994,18379,14155,11621,12669,15407,17166,12479,7069,20129,13696,14426,8834,16241,13815,10130,19205,7524,5159,12702,9152,18183,16996,9019,15381,10764,14444,21575,14484,15174,9831,15046,7893,21438,11502,8422,14661,16644,15144,14144,11647])]
private def n8_5 : List (Nat × List Nat) := [(722624,[16109,15688,12190,13956,14967,17412,10853,14247,16075,15128,14936,17072,15298,18550,14299,14264,17224,16215,14254,17645,16300,13174,15520,12951,17072,14051,13873,14673,15107,14423,12834,15738,16196,12276,14997,17984,16209,11257,15597,12724,12567,17164,13278,15500,15084,16371,15749,17573]),(681853,[7598,15778,19062,8227,10780,12232,8272,5624,14905,17088,18546,12325,18273,17374,19291,16572,17280,14347,19716,11483,10999,15602,26504,10967,8511,10059,16991,19411,11932,11025,11113,5838,16915,10653,8578,15613,11376,20777,16638,14547,20342,10373,18356,17195,10111,16616,13697,16341]),(719276,[14743,12514,9104,23207,20446,15943,21577,12971,26354,11225,11319,17803,10961,9083,13236,15077,10879,19118,10202,13713,12086,18187,16912,12636,17352,10596,15956,14196,16069,5507,15464,17699,13651,14537,13346,17322,12349,16427,18454,12855,15573,11239,24016,17812,16834,14259,8695,19772]),(679035,[18531,13798,14634,14749,11395,15109,25297,13498,18813,19316,12804,9524,13108,15192,11855,9973,19257,14095,16490,10896,19489,11279,12069,16490,9401,7566,15471,11434,20732,17247,8037,14997,7540,17010,14726,15133,19382,12099,10705,7850,18951,14243,8799,16501,17415,14450,13017,8668]),(728170,[12801,9173,15753,10680,16998,10345,22099,23922,11027,10711,13674,7348,22050,12876,15547,11315,14480,9461,19582,14185,13657,18842,17285,10588,19609,20089,18662,14147,16927,13061,15578,16916,14306,11622,16593,23533,16230,11507,21167,17973,9852,14601,13092,17365,15858,14812,16758,13513]),(758005,[15974,19973,15936,12432,19430,8491,23819,10497,15488,17544,10745,20923,13228,13412,16923,14745,21288,15755,19531,18441,22946,15898,16272,10055,13562,13734,12906,11906,9728,20376,21903,17509,16695,18457,15942,12931,18211,14031,8501,21119,10546,12273,18616,12910,13783,14227,19237,19156]),(725899,[15494,14571,17960,11947,9085,19645,25054,15663,10225,12140,14061,17698,11062,14206,15203,15181,11980,18348,11121,18386,13108,15747,8406,10344,17481,25061,17391,21551,9996,18274,12663,10214,11651,9629,18283,14473,17511,15502,9955,9560,22271,17213,19197,12011,14857,20280,17027,17213]),(751032,[20475,15694,18710,20152,10386,17371,15223,17861,5801,16087,18084,19144,21969,15679,13470,16217,15230,13166,9461,9611,15689,13926,22308,17135,19733,13267,13138,14582,18522,11809,19306,24469,17248,22310,10720,10209,11431,15835,16453,10267,17964,15589,15068,7061,14607,16879,19095,16621]),(695906,[16117,10363,16579,19241,15074,13479,9728,11816,15791,17492,15978,17390,20174,9808,13102,14881,9113,5775,5047,16866,15504,13913,10466,17980,13404,14003,15414,13247,9973,15706,18047,8477,20368,18785,16501,13149,21590,17118,15067,15292,8805,16907,13335,25792,9282,18464,16808,8695])]
private def n8_6 : List (Nat × List Nat) := [(728794,[10959,13829,15782,14410,13792,14809,17780,13662,15454,12711,12302,15109,15416,16249,13500,13087,13534,12395,14252,19519,13737,14932,15887,14957,14979,16409,12837,16420,16783,15938,14306,16000,15799,17938,14566,14067,17285,17912,15798,16748,16685,15471,15532,15457,18525,13421,17644,14210]),(728002,[17569,15756,18250,18077,17118,18023,21078,11650,5586,14205,16122,17617,14349,14969,17685,19209,12849,22435,13824,17797,15390,12964,10232,13552,14727,23218,18349,19976,9214,16883,11575,12631,11651,8307,15082,15927,16226,16422,9575,4817,21672,18161,13962,13567,20575,11885,11561,15733]),(732809,[18822,11575,9585,21975,17864,14371,17100,18507,22265,13859,11104,22208,9220,20279,10374,16233,14117,16728,10077,6300,13808,18577,16083,9677,17719,14354,17110,16893,17411,6929,16099,12954,14490,13989,10613,22413,17101,20317,19282,14898,12520,14330,17312,15612,16557,11366,12963,18869]),(670366,[15980,15823,9975,17943,11586,13084,21554,13758,16047,16951,12385,14015,16222,16013,15515,6340,20352,14962,18157,6738,16255,14161,9460,14146,9827,8012,9631,11865,17593,18726,7859,17291,12999,15995,19957,11158,15993,9360,16708,6801,19797,15118,7555,17589,13105,10344,15039,14622]),(728472,[15068,12005,19711,11861,15050,16012,20576,24918,8766,7942,12661,8048,18299,10720,16887,16456,14489,12303,18690,14276,13479,17448,19907,9208,22456,15277,17519,16800,16432,15400,17131,16825,18079,10876,18020,21768,16203,9065,17766,13112,8692,14734,7510,20738,11956,14535,15640,17158]),(767321,[19571,20755,11528,12471,21415,11186,18812,9615,14899,19642,12949,19643,14296,14847,13019,21064,14761,14263,15501,16052,24432,19110,17489,12621,13897,12429,15103,14727,9709,23366,16350,22306,15799,14720,18888,12634,18429,13136,14701,18428,11733,8608,18859,12179,14139,15742,20026,21472]),(695903,[12454,8402,10256,13534,14078,22093,17659,14245,16985,20561,19507,23939,22769,10419,15227,15721,9557,8905,8391,16958,18462,8729,9148,18976,13610,12424,17369,8498,14109,17424,14946,7393,18310,15285,13036,19538,10413,17388,14235,17796,8988,15635,11321,15222,11110,17391,15399,12088]),(738185,[25192,14520,17209,19891,5456,18142,15115,9421,10587,18446,17984,9467,20537,16396,12689,13002,13088,16859,17598,12544,17897,11661,15746,14753,24624,15637,13790,15095,16153,8921,18444,19338,9909,22246,14521,14404,10377,15881,15592,15701,14554,17195,18600,10999,15131,19021,18485,9367])]
private def n8_7 : List (Nat × List Nat) := [(705789,[12613,14799,13812,13824,15519,15537,14522,14696,14957,12106,15929,15858,13597,17411,10298,14812,13107,11364,13951,18385,17143,13482,17955,12517,16067,15663,12423,16284,18595,15005,12922,14604,15551,14493,15264,15801,15925,14741,13694,15882,14736,16128,13689,12396,16585,14860,13101,13186]),(680436,[12359,16801,23765,7631,10583,12949,10516,10007,14527,16043,18275,11661,16187,17714,17684,18313,14401,14263,12393,13183,15083,18465,20750,10175,4043,10066,15051,15893,16220,11820,13580,9750,13801,8213,14781,14083,7546,17282,16301,16607,13991,8991,19636,18664,14217,11646,19311,15215]),(720858,[11329,11184,18440,20109,14241,16089,8156,15548,16123,12216,15998,20335,10259,15306,20179,18551,15695,8834,21270,5819,15415,16611,13993,20139,13550,23291,16598,11735,18165,19178,17100,11675,15214,12327,12467,7736,14312,8168,17184,13943,14359,16332,17251,10701,17196,20959,12852,16726]),(766281,[16419,12950,17177,19060,12195,18552,13235,16157,23631,11085,16481,18441,15382,16630,21433,21004,15228,9621,25189,8964,16636,15597,14734,24100,16067,21151,16221,14434,19971,19208,14771,9954,15695,12358,16260,9312,14305,9625,16164,18404,15179,15326,18911,11072,15040,17726,12227,16999]),(686528,[12099,19277,22205,10594,13237,16360,10967,6565,10352,14764,19142,11063,13194,20058,18007,17302,18990,14025,14016,13469,11576,19983,19093,12361,11814,5980,20379,10654,16891,10341,8447,6515,13088,11890,14717,14953,11112,19539,15632,17665,17178,9264,16730,15641,12631,13506,17081,16181]),(742143,[11944,11735,14753,14093,16538,12416,20407,21256,14122,9891,13788,4910,22291,15102,16986,13164,17325,11272,18823,16356,10024,19395,18868,10910,19808,21006,22868,12411,12686,14948,19336,18759,16477,12529,19293,23533,13965,9338,16474,16100,11622,13973,11086,19986,14807,16050,18566,10153]),(676179,[12728,18749,6571,17448,11603,12694,12174,18626,9184,18997,13791,13243,12010,7484,14808,13822,17079,16499,19307,14954,7645,11429,11827,14455,9324,11239,16767,23755,13799,11387,10671,15102,19130,14196,12135,14870,15811,9246,8745,23504,13882,21090,19715,10716,10088,13283,15347,15250])]
private def n8_8 : List (Nat × List Nat) := [(720428,[13539,15983,13690,15194,13405,17070,13435,14120,14497,11038,11810,18593,15275,16567,13159,13284,15185,12102,13238,20009,14564,12152,18586,14573,13675,16007,14438,16358,17255,16166,15406,17047,15469,14288,15065,14714,15917,13407,14275,13988,16959,14984,15239,15863,16891,15302,15106,15541]),(712844,[11777,16940,19814,10580,12827,17145,17366,8872,14988,15263,21663,14330,15129,19049,19298,18763,17067,16870,16533,15246,12888,15376,23055,13916,5167,10057,17266,12250,15526,10849,9825,7834,16803,11236,11671,15232,6707,16231,18694,17703,18529,12069,20990,16938,12344,10801,17722,15645]),(727185,[11513,17029,19898,16228,14054,15982,10281,15504,22251,9393,13783,17033,13417,14666,19526,20424,18766,8587,20222,5909,13447,15067,13410,21930,16757,21425,13720,11342,14553,17189,14994,9322,10620,16392,20795,10835,14412,10517,15135,18959,17295,18455,17864,10525,16249,17483,7973,16054]),(713812,[11343,14501,16857,16336,13958,17367,7856,15852,19045,11297,15056,17133,11450,12322,21030,19645,14818,5384,21562,5863,18385,19379,12755,18984,19413,21404,13495,13309,20550,18928,15674,12744,15267,13551,17170,7788,10835,12092,15141,15365,15655,16398,18905,10920,15199,14286,10143,11402]),(665116,[19785,15346,12554,20272,12883,9275,20098,15963,19797,13888,18235,9812,14499,17824,11337,6210,16410,14531,16402,10160,16223,13724,10321,17486,8154,7783,11083,10202,17250,17571,10387,13902,14181,14045,20221,11589,17444,7563,14410,5607,18447,10465,7470,17963,16828,13626,13395,12495]),(757869,[16596,15897,12607,12059,18884,14495,11856,25257,9827,16253,17647,13921,11316,14107,12855,16555,20524,22124,17072,19457,10730,11433,13461,21894,15410,17574,10177,11750,22538,18177,13394,13474,14005,15759,22215,15874,14610,25544,15972,11561,9938,14275,20005,19597,14199,12684,14622,17688])]
private def n8_9 : List (Nat × List Nat) := [(721845,[11698,16044,13997,15406,14901,16483,14085,13043,17051,12291,15283,14105,15354,18574,12311,15645,17005,12911,13057,18927,13941,12151,15217,14775,15246,14882,13289,14034,17528,15619,13875,16989,15958,14141,15078,18071,17438,12876,11783,15968,15982,15508,14840,14293,16551,17007,14230,16404]),(683430,[13606,19316,19172,6903,14379,15973,12185,8950,14005,14026,22684,8658,14005,20714,17423,15978,16616,13189,11485,12603,14314,23923,20699,10055,7071,10657,16098,12321,14275,10134,13910,8432,16320,10432,12336,14505,11411,17810,16397,13412,18997,12930,19621,16205,11465,9892,12763,15175]),(736016,[11577,15969,22180,18780,13676,17002,9660,14836,21319,10053,14216,14714,10137,12678,22769,18105,13175,11496,23686,6661,20473,15560,15463,20321,14757,19773,15093,14016,19477,19855,19921,11250,12499,12871,14705,10683,15058,11097,13432,13586,12652,17834,18174,12177,17082,18149,11396,15973]),(744394,[18320,11950,13927,25744,18909,16369,15251,15842,23192,9870,12644,19951,10329,13618,10529,16938,14200,18442,9428,10962,13647,22836,18496,7975,15740,13094,14344,19651,15556,8522,14753,14468,10116,18180,17265,17526,15449,19971,14776,16736,11598,16903,15988,24404,14954,17419,14154,13458]),(733820,[20408,13806,17745,15882,4242,15062,13958,15788,9298,16571,19151,13554,20257,14335,11819,14330,17426,18521,10770,7441,16876,11695,21907,18026,26057,13026,10954,10934,15262,10905,20231,19458,12005,22305,14544,15600,13178,15903,11928,15332,20062,17103,18493,9286,13601,14822,18584,15379])]
private def n8_10 : List (Nat × List Nat) := [(710285,[13984,15915,13249,14771,14236,12092,12119,12117,14829,14293,14296,16756,15243,17125,12909,15433,13522,12297,14029,18294,15309,13011,15276,12985,13542,16630,12366,15653,19058,15114,15503,17250,13809,12551,14334,16969,16962,12840,18050,14833,15241,16032,13222,13818,17057,14552,14200,16609]),(698315,[12485,19457,21249,11685,11587,16392,14223,10486,10848,13385,17735,14655,15012,20989,18622,16931,13961,15185,13599,12474,13560,18968,24604,13170,3029,10633,18276,11465,15082,10929,12199,9248,17594,10881,9902,13497,14627,19599,17681,18587,18103,8334,18591,16484,12414,11304,15723,12871]),(745344,[17369,12842,20668,18675,14893,19808,21411,10918,9055,19646,16790,13729,14156,18799,15661,13975,11537,17848,16061,19323,15708,18902,3899,10495,18360,23121,16823,22172,8850,16270,11513,12282,12267,7838,18038,15189,18463,18438,14639,9029,18681,16947,17620,11447,18708,18888,14842,12751]),(696883,[10182,10019,9897,12860,12435,17787,14432,10288,12184,17738,20983,18535,21273,8348,15835,13983,11715,10036,5669,14367,20263,15050,9603,20469,14793,11465,17838,10738,12719,19980,19061,8767,16437,16831,14689,16064,16146,18489,15927,16692,9464,20326,10560,21390,11039,16674,11394,15449])]
private def n8_11 : List (Nat × List Nat) := [(710684,[12371,14927,12364,14966,13640,17429,14991,11074,15681,12914,13881,16198,14617,18180,14864,15205,13915,12744,15418,19150,14275,9843,14400,14101,15232,15445,13374,13266,17774,12972,16346,16234,16320,16147,15144,16058,15793,14485,13733,15654,14596,15530,14188,13274,16796,12638,15861,16676]),(757222,[18772,19623,13142,14923,21630,6157,19305,8212,12470,17851,13045,21329,14863,15627,14526,17071,19012,17830,17735,19104,24918,19587,18121,10821,16609,13956,15223,12502,11181,22401,20308,14517,13576,14888,17759,10256,17114,10972,14088,22593,12197,11891,14300,13228,17786,13913,14602,15688]),(728108,[9254,16854,20832,7906,16472,17097,11396,19575,20438,18042,17483,16728,12448,13907,15527,12980,17107,25446,9292,17663,13804,15711,10225,16237,20350,17648,16141,18200,14167,15162,15723,18421,16457,19392,7058,10377,15501,7751,19630,19500,16479,12692,6491,16000,14443,9205,15132,13764])]
private def n8_12 : List (Nat × List Nat) := [(698201,[13683,16246,12259,14735,14097,13586,15554,11646,14751,12145,12345,12784,13979,16474,15402,15834,16210,14415,12596,17229,15576,12387,13596,15353,16165,15714,12418,15706,14945,13821,10885,16954,15599,16801,12888,17063,16170,13277,14309,14019,11158,17693,16379,13675,13831,13815,15335,16699]),(708521,[9354,10924,11823,10500,17493,6164,15620,18052,15961,12927,12108,6681,21364,14283,16389,19174,16538,11022,23049,13880,12341,18716,21006,12032,19762,18410,18632,19914,14234,15065,19018,16165,17816,11813,14253,22328,10924,16326,16044,8423,14156,9650,8373,14263,8091,22572,13238,11650])]
private def n8_13 : List (Nat × List Nat) := [(731671,[16594,10603,13624,13474,14455,15902,13937,13709,15811,14388,15125,18502,13925,16404,12675,13822,14878,11473,18254,19049,14168,15992,15535,14032,14746,14470,13861,15644,15422,15515,15618,18839,14633,15554,15483,16495,18129,15780,14648,16459,17637,15842,13139,14790,17042,13690,14839,17065])]
private def cN8 : List (List (Nat × List Nat)) := [n8_0,n8_1,n8_2,n8_3,n8_4,n8_5,n8_6,n8_7,n8_8,n8_9,n8_10,n8_11,n8_12,n8_13]
private theorem okm_8 : s105Meta cP8 cB8 cA8 cSh8 cWK8 cBK8 cU8 12800 48 cN8 = true := by decide
private theorem okc_8_0 : s105Hoist cSh8 cWK8 cBK8 cU8 163840000 14972 10759717632 cN8 0 2 = true := by decide
private theorem okc_8_1 : s105Hoist cSh8 cWK8 cBK8 cU8 163840000 14972 10759717632 cN8 2 3 = true := by decide
private theorem okc_8_2 : s105Hoist cSh8 cWK8 cBK8 cU8 163840000 14972 10759717632 cN8 5 9 = true := by decide
private def cW8 : List (Nat × Nat × Nat) := [(2,0,10535),(3,1,8071),(6,1,7681)]
private def cP9 : List Nat := [0,1,2,3,4,6,7,10,11,12,13,14,15,20]
private def cSh9 : List (List Nat) := [[11,0,1,1,0,3,4,7,8,9,10,11,7,2],[0,11,0,1,1,2,3,11,7,8,9,10,8,3],[1,0,11,0,1,6,2,10,11,7,8,9,9,4],[1,1,0,11,0,5,6,9,10,11,7,8,10,5],[0,1,1,0,11,4,5,8,9,10,11,7,11,6],[3,2,6,5,4,11,0,6,2,3,4,5,11,8],[4,3,2,6,5,0,11,5,6,2,3,4,10,9],[7,11,10,9,8,6,5,11,0,1,1,0,2,7],[8,7,11,10,9,2,6,0,11,0,1,1,6,11],[9,8,7,11,10,3,2,1,0,11,0,1,5,10],[10,9,8,7,11,4,3,1,1,0,11,0,4,9],[11,10,9,8,7,5,4,0,1,1,0,11,3,8],[7,8,9,10,11,11,10,2,6,5,4,3,11,2],[2,3,4,5,6,8,9,7,11,10,9,8,2,11]]
private def cU9 : List (List (Nat × Nat × Nat × Nat)) := [[(2,6,13,20000),(7,12,13,20000),(7,12,13,20000),(2,6,13,20000),(5,11,12,20000),(5,11,12,20000),(2,6,13,20000),(6,10,12,20000),(6,10,12,20000),(2,6,13,20000),(7,12,13,20000),(7,12,13,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000)],[(6,10,13,20000),(6,11,12,20000),(6,11,12,20000),(6,10,13,20000),(6,10,13,20000),(6,10,13,20000),(6,11,12,20000),(6,11,12,20000)],[(4,5,13,20000),(5,10,13,20000),(5,10,13,20000),(4,5,13,20000),(4,5,13,20000),(4,5,13,20000),(5,10,13,20000),(5,10,13,20000)],[(5,11,13,20000),(6,7,13,20000),(5,9,12,20000),(5,9,12,20000),(6,7,13,20000),(5,11,13,20000),(6,8,12,20000),(6,8,12,20000),(5,11,13,20000),(5,11,13,20000),(6,7,13,20000),(6,7,13,20000),(6,8,12,20000),(6,8,12,20000),(5,9,12,20000),(5,9,12,20000)],[(5,6,11,20000),(5,10,12,20000),(5,10,12,20000),(5,6,11,20000),(5,6,11,20000),(5,6,11,20000),(5,7,13,20000),(6,8,13,20000),(6,8,13,20000),(5,7,13,20000),(5,7,13,20000),(5,7,13,20000),(6,8,13,20000),(6,8,13,20000),(5,10,12,20000),(5,10,12,20000)],[(9,11,12,20000),(9,11,12,20000),(9,11,12,20000),(9,11,12,20000)],[(7,9,12,20000),(7,9,12,20000),(7,9,12,20000),(7,9,12,20000)],[],[],[],[],[],[],[]]
private def n9_0 : List (Nat × List Nat) := [(42707,[1291,1638,1650,1390,1169,1343,1715,1526,1654,1601,1206,1163,1661,1587,1304,1426,1662,1256,1752,1853,1715,1394,1617,1402,1579,1431,2081,1641]),(40139,[1859,1719,1406,1648,2192,768,858,808,1196,1139,1626,1634,1376,1959,1104,598,1471,1000,1065,1947,1036,1546,943,2305,1813,1835,1856,1432]),(45479,[1522,1027,2282,1959,1425,1464,2281,1943,1219,1861,1838,1849,1838,2675,1896,818,1860,1963,1503,1235,1201,1348,1892,1669,1887,874,1186,964]),(43836,[1370,911,2261,2263,1250,1558,2017,1609,1390,1848,1963,1812,1690,2471,1730,902,1341,1551,1642,1258,1071,1429,1939,1418,2134,715,1071,1222]),(40316,[1875,1874,1163,1522,2092,668,868,898,940,1127,1906,2155,1478,2120,1104,512,1111,1017,1154,1834,1198,1515,1342,1784,1518,1767,2093,1681]),(39904,[2042,841,1563,1630,962,1762,831,1494,892,945,1606,1441,1622,1920,1179,1966,1701,1882,1822,421,2215,1121,587,826,1490,1653,1978,1512]),(41138,[2134,1278,2323,1465,1511,266,2115,1391,1318,1139,1966,1911,1651,454,1500,2152,1267,1153,1894,2120,2135,1481,1165,1333,788,1308,716,1204]),(45553,[700,2039,1349,2578,1290,1722,941,1411,1352,1783,2008,1294,1807,1525,2281,1959,1180,1699,1003,1896,2165,1479,2066,1430,1668,2522,1428,978]),(42271,[1098,1899,874,1489,2211,1404,2050,2249,2624,1535,2091,1267,1150,1654,945,1535,1142,1990,1511,1186,1718,1199,754,1741,1057,1287,1614,997]),(41994,[2197,1699,1393,480,1043,1339,483,1843,1731,2430,1244,1144,1418,1885,1692,1946,1272,1725,1542,1696,1334,1594,1263,1844,2040,1185,749,1783]),(40361,[1076,1494,690,1132,1115,1532,1484,994,1465,1010,1822,1567,974,1412,2614,1352,2489,1383,1770,1451,1492,2374,1597,1654,801,698,1476,1443]),(41364,[1782,1044,1010,1776,1486,1891,2313,1981,784,2198,1229,1372,532,908,1906,1431,1167,850,1028,1282,1279,1481,1396,1443,1804,2017,1679,2295]),(38680,[693,2145,986,2245,1192,1073,651,1439,1013,1378,1069,1123,2044,1257,2524,1816,527,1531,1345,1211,1449,927,2385,1122,1492,1981,1408,654]),(42132,[1709,1345,1714,1743,1182,1997,1131,2389,2026,291,1142,1403,1391,1409,743,1014,1553,1453,1304,1638,1562,1802,2346,1849,906,2023,608,2459])]
private def n9_1 : List (Nat × List Nat) := [(41914,[1302,1410,1546,1283,1057,1571,1809,1380,1630,1599,1406,1214,1629,1453,1130,1335,1538,1228,1496,1917,1801,1533,1652,1434,1662,1416,1943,1540]),(40076,[1872,1533,1089,1723,2236,499,911,779,1086,1106,1682,1691,1353,1998,892,783,1191,1269,1118,1920,1196,1738,1341,2214,1679,1750,1927,1500]),(44276,[1351,451,2280,2139,1405,1349,1961,1888,1482,1782,1908,1762,1794,2469,1844,911,1485,1908,1484,1249,1083,1571,1940,1457,1900,821,1239,1363]),(46150,[1417,992,2340,2056,1602,1474,2024,2053,1436,1642,1869,1678,1925,2483,1976,846,1448,1978,1694,1223,1166,1428,2024,1620,2246,807,1418,1285]),(45486,[1888,1786,1642,1867,1954,2206,1312,2423,1570,523,1167,1070,1676,1681,1208,1184,2006,1514,1844,1973,1683,1525,2294,1892,606,1825,1038,2129]),(36752,[1448,962,1595,1207,865,1621,504,1862,562,786,1789,1384,1073,2105,1235,1988,1895,1579,1627,1300,1696,929,590,307,1290,1495,1742,1316]),(42125,[1924,1273,1268,1852,1782,1315,1977,2378,1096,2434,1204,1278,609,784,2000,1206,1753,1007,1003,926,1326,1574,1504,1218,1544,1902,2020,1968]),(40713,[802,2039,1523,2281,1138,1416,584,1610,1590,1436,1574,1261,1809,930,2064,1978,903,1368,544,1524,1987,1162,1958,1739,1896,1517,1238,842]),(41300,[975,1739,576,1428,1675,1769,2031,1912,2552,1467,2319,1615,1673,1524,1049,1251,1110,1698,1489,1073,1582,1064,488,1676,1275,1589,1143,1558]),(42446,[2242,1884,1202,299,1327,1193,843,1659,1631,2494,977,1216,1449,2169,1775,1590,1054,2081,1705,1743,1868,1763,1450,1368,1722,1364,756,1622]),(42592,[1176,1569,711,1605,1177,1500,1596,827,1306,1235,1632,1587,933,1380,2545,1542,2169,1922,2209,1411,1673,2453,1519,1815,1027,782,1807,1484]),(40664,[831,1966,616,1855,2008,1447,1718,1623,2667,2042,2249,845,1779,1529,882,1365,1309,1319,2417,992,1027,876,483,1439,1291,1469,1242,1378]),(36202,[1700,484,1191,1385,1077,1952,1062,1664,290,470,1045,1046,1463,1551,1362,1733,1437,1982,1971,1084,1561,1038,582,638,1819,1840,1740,1035])]
private def n9_2 : List (Nat × List Nat) := [(42629,[1155,1364,1828,1323,1234,1641,1570,1446,1617,1707,1501,1152,1730,1387,1187,1322,1463,1473,1512,1882,1848,1661,1376,1534,1711,1500,1954,1551]),(41753,[1964,1721,1215,1550,2281,874,877,876,1308,1105,1804,1740,1574,2082,1413,517,1337,998,1286,1829,923,1587,1268,1906,1619,2128,2299,1672]),(44602,[1542,863,2200,2011,1781,1704,2157,1971,1318,1614,1853,1795,1698,2456,1956,814,1420,1707,1591,1448,1274,1395,2085,1207,2006,628,1245,863]),(44241,[1308,1815,1461,1240,2293,1716,1398,1687,1279,1545,1277,2116,2171,1668,1021,2833,2108,1251,840,1517,1142,2486,1273,865,1790,1130,1512,1499]),(42452,[1819,1892,1911,2243,830,2032,1094,2363,1777,746,1133,1385,1344,1409,652,1154,1729,1464,1405,1870,1369,1675,2059,1891,694,1479,607,2426]),(41111,[1014,1452,441,1065,1324,1734,1313,1276,1354,906,1836,1819,1226,810,2346,1148,1910,1595,2129,1483,1763,2309,1711,1950,1497,533,1553,1614]),(42222,[1883,769,1331,1969,1700,1752,1921,1988,1341,2394,1400,1329,645,728,2030,1577,1624,853,758,1205,1279,1440,1110,1634,1801,1842,1619,2300]),(42410,[806,2158,1403,2202,1193,1701,1111,1112,1493,1197,1753,1084,1627,1649,2515,2068,1084,1251,726,1774,1921,891,2073,1488,1745,2000,1191,1194]),(41182,[833,1848,944,1727,1734,1758,1949,2114,2570,1678,1900,1815,977,1894,908,1648,791,1754,1581,1327,1538,1008,561,1768,879,1363,1338,977]),(43732,[2014,1651,1344,261,1420,1014,680,1941,1691,2319,1048,1424,1110,2168,1907,1910,1184,2077,1921,1903,1724,1423,1711,1575,1876,1616,1014,1806]),(45001,[2649,2525,1417,640,1080,1071,1045,1750,2049,2191,888,1410,1476,1977,2065,1293,1638,2298,1803,1597,1873,1630,1038,1249,2194,1567,973,1615]),(40567,[1932,1176,2424,1120,1324,367,2059,1411,1264,1369,1774,1939,2164,787,1896,2077,1166,713,2098,2129,1460,1000,1147,1345,390,1602,1028,1406])]
private def n9_3 : List (Nat × List Nat) := [(42265,[1334,1436,1496,1392,1369,1521,1721,1478,1610,1617,1112,1202,1799,1501,1177,1274,1638,1365,1548,1902,1989,1447,1537,1429,1667,1322,1926,1456]),(39635,[2099,1781,1375,1755,2042,1086,944,772,983,1101,1688,1586,1426,1836,1105,559,1101,1218,803,2049,939,1744,922,2271,1475,1629,1969,1377]),(40293,[1373,1808,2115,1096,1797,2178,1617,315,1329,2126,1472,1615,1198,1317,1163,1474,2035,2037,1052,1218,1323,450,1731,1571,462,1435,1430,1556]),(46857,[909,2257,2444,1178,2115,1828,1936,1844,1130,1281,1094,2103,1974,1742,1357,2584,1790,1357,1167,1174,1259,2671,869,1578,2042,1744,1671,1759]),(42507,[2217,1812,1286,422,1508,1535,659,1682,1871,2400,1154,1535,1519,1866,1905,1299,1146,2075,1547,1771,1800,1760,1243,1145,1863,1374,508,1605]),(41872,[1122,1574,746,1150,1115,1484,1415,1062,1418,919,1847,1508,1165,1296,2564,1402,2141,1470,2148,1217,1735,2223,1673,2019,1137,594,1796,1932]),(42349,[1702,1030,1056,2060,1630,1579,2155,1938,692,2399,1235,1635,418,869,1798,1491,1483,958,1363,1378,1635,1396,1296,1513,1814,2072,1614,2140]),(42076,[582,1967,1575,2065,1000,1467,893,1259,1520,1473,1868,1137,1956,1401,2305,1940,921,1100,782,1395,2159,1064,1920,1872,1740,2252,1217,1246]),(41438,[727,1937,566,1485,2068,1553,1933,2309,2496,1544,2140,1466,1290,1698,888,1507,981,1981,1705,1226,1333,953,886,1617,1277,1408,1426,1038]),(39960,[1077,1260,772,1257,823,1921,1453,764,1926,1118,1350,2414,682,1351,2260,1441,2161,1001,1902,1444,1736,2412,1390,1988,1182,852,1401,622]),(40487,[1170,1708,2196,846,2170,1912,1227,484,1314,1919,925,1583,1044,950,1183,1629,1414,2146,1982,899,990,390,2475,1884,1300,1280,1772,1695])]
private def n9_4 : List (Nat × List Nat) := [(42353,[1391,1221,1600,1223,1178,1728,1627,1399,1546,1822,1456,1226,1835,1543,1249,1454,1364,1166,1596,1806,1706,1529,1651,1518,1399,1534,2026,1560]),(42576,[1812,1398,2490,1518,1750,490,1675,1451,1356,1479,2162,1672,2041,543,1549,2234,1217,1164,2614,1872,1438,1499,1212,1449,910,1724,737,1120]),(40452,[1512,2089,2043,794,1589,2040,1635,847,1235,1674,2042,1612,680,746,724,1589,1915,1837,1122,1087,1297,463,2204,1639,1908,1171,1465,1493]),(41474,[904,1894,692,1939,2102,1838,2043,1970,2498,1565,1860,1297,1439,1846,1153,1896,557,1678,1526,1479,1290,1004,572,1450,823,1082,1536,1541]),(45267,[2312,2136,1319,515,1381,1340,1122,1446,1695,2361,1076,1485,1318,2261,1960,1685,1085,2350,1666,1821,2073,1813,1367,1411,1925,1629,897,1818]),(42754,[1195,1517,823,1195,1196,1302,1613,1232,1523,1183,1773,1523,990,1511,2496,1685,2352,1567,1956,1281,1700,2374,1703,2266,873,717,1877,1331]),(42529,[1746,883,983,1840,2005,1457,2149,2072,892,2262,1321,1466,427,1102,2085,1349,1934,633,1183,1230,1795,1314,1425,1241,1769,2236,1495,2235]),(41482,[916,1838,1377,2016,1208,1692,922,1478,1507,1119,1357,924,2191,1201,2761,1737,1352,1346,622,1554,1885,727,1577,1896,1888,2059,1361,971]),(38545,[1123,817,1250,1674,1865,1232,1974,1864,914,2420,1264,1585,699,406,1835,752,1144,1240,742,1183,1543,2044,1401,717,1604,1798,1262,2193]),(45144,[1245,1652,1323,1216,1746,1658,1860,1401,1870,1251,875,2636,2542,1549,946,2734,2024,1197,861,1049,1016,2185,1350,1543,2459,1873,1436,1647])]
private def n9_5 : List (Nat × List Nat) := [(40716,[1294,1709,1537,1363,1419,1260,1657,1398,1833,1476,1411,976,1528,1143,1152,1186,1707,1307,1544,1378,1739,1599,1417,1290,1747,1306,1656,1684]),(40445,[2144,1597,1154,1368,1981,1485,668,1255,1288,1047,1737,1565,2120,1225,1701,390,1491,1143,643,2050,891,1129,706,2570,2072,1774,2066,1185]),(46352,[1488,1896,1487,1287,1429,1633,1898,1513,2011,1298,1196,2554,2326,1581,1359,2607,2122,1654,826,1120,805,2231,1424,1157,2009,1809,1841,1791]),(42956,[2074,1348,1282,1342,1533,2176,1590,2397,1547,531,1114,882,1486,1381,967,1309,1684,1426,1570,1808,1365,1840,2610,2011,1135,2292,714,1542]),(37176,[1745,588,1572,1536,892,2141,731,1140,1285,600,1268,1620,1194,1600,1308,1673,1408,1698,1765,695,1952,1517,505,777,1642,1669,1662,993]),(40843,[2024,978,1982,983,1319,588,1792,1853,1611,1350,1948,2081,2092,131,1908,1777,1006,1305,1840,2041,1212,1225,1545,1089,694,1453,1524,1492]),(39284,[1095,2133,1987,1074,1717,2068,1036,629,1000,2104,1196,2077,1020,1010,1088,1429,1553,1620,1703,866,1036,625,2598,1271,1101,1333,1720,1195]),(42122,[1803,798,878,2288,1467,1567,2549,1432,612,2418,1303,1510,303,1018,1664,1733,1120,1082,1128,1285,1577,1455,1348,1530,2092,2120,1539,2503]),(42458,[1131,1966,754,1831,2103,2000,2159,2409,2495,1751,1693,1687,1235,1856,1178,1583,387,1620,1798,1503,1393,1004,611,1537,1046,1034,1755,939])]
private def n9_6 : List (Nat × List Nat) := [(43781,[1778,1321,1336,1502,1411,1855,1509,1276,1667,1628,1789,1298,1755,1489,1635,1803,1346,1334,1291,1405,1937,1641,1659,1485,1362,1521,1861,1887]),(40401,[1015,1748,1955,701,1827,1870,1257,510,1250,2144,1042,2117,1069,1158,937,1538,1502,1788,1877,735,1338,331,2533,1986,1073,1666,1891,1543]),(43776,[1003,1440,964,1248,1751,1945,1980,1193,1598,1610,706,2884,2242,1557,1195,2458,2218,1174,1153,1384,1172,2359,1211,1368,1850,1863,1166,1084]),(43494,[1721,1068,1519,1432,1432,2080,1393,2367,2281,578,964,1315,1405,1401,1311,1361,1687,1544,1913,1925,746,1658,2597,1563,726,2601,1089,1817]),(36134,[1912,965,880,2171,878,1773,773,1621,500,738,1064,1318,1664,1483,1140,1831,1181,2127,2049,576,1249,1128,1085,348,1374,1610,1838,858]),(43758,[2010,1484,2152,1931,1980,837,1540,1484,1797,1850,1839,1624,2545,361,1521,1725,1577,918,2998,1496,1298,1235,979,1250,1158,1528,1216,1425]),(40697,[820,1656,880,1336,1051,1281,1736,936,1599,835,1646,1458,844,1485,2415,1259,2135,1830,2086,1490,1265,2455,1680,1672,1054,513,1704,1576]),(43554,[2464,2111,1496,678,1425,1314,925,1646,1585,2684,918,1463,1515,2152,2022,1055,1167,2308,1593,1494,1879,1894,1235,1100,1878,1288,596,1669])]
private def n9_7 : List (Nat × List Nat) := [(41045,[1337,1331,1552,1237,1289,1401,1813,1559,1660,1485,1267,1081,1476,1367,1043,1454,1520,1553,1274,1781,1823,1610,1638,1546,1759,1373,1707,1109]),(37773,[1858,1433,1175,1416,1810,826,941,642,1196,980,1450,1515,1411,1943,1283,564,1192,896,1269,2089,722,1436,690,2257,1818,1895,1730,1336]),(43683,[1243,804,2009,2000,1345,1368,2316,1572,1273,1631,1536,1778,1815,2629,2088,820,1582,1729,1818,1581,1045,1032,1981,1217,2057,778,1103,1533]),(45167,[1374,480,2119,2279,1378,1482,2050,1502,1409,1978,1766,1794,2028,2447,1782,1179,1273,1853,1894,1232,1176,1253,1815,1890,2197,823,1236,1478]),(40492,[1879,1297,1323,1563,2247,272,962,752,1529,1055,1801,1796,1132,1931,1182,941,1146,1379,1154,1715,883,1860,1452,2071,1525,2157,2188,1300]),(44031,[1697,1329,1804,1716,1291,2176,1177,2378,2059,503,1329,799,1312,1743,1018,1285,2049,1349,1838,1651,1078,1743,2438,1949,843,2416,734,2327]),(43656,[367,2661,2398,1980,1447,1539,1025,1417,899,1410,1832,948,1763,1399,2455,1740,905,1405,1255,1329,2030,1865,1635,1761,1822,2115,1257,997])]
private def n9_8 : List (Nat × List Nat) := [(42175,[1342,1330,1779,1400,1330,1526,1686,1362,1885,1560,1178,1229,1531,1443,1499,1277,1560,1354,1576,1888,1737,1587,1585,1115,1516,1553,2020,1327]),(40401,[1867,1761,1280,1949,2102,362,742,987,1412,1075,1525,1904,1125,1872,1049,748,1122,1148,1318,1766,1054,1676,1364,2027,1758,1740,2224,1444]),(44848,[1355,900,2150,1996,1240,1385,2146,1638,1706,1668,2025,1855,1968,2544,1853,980,1448,1665,1563,1012,893,1273,2038,1507,2385,948,1160,1547]),(43337,[1496,1072,1962,1753,1222,1090,2104,1822,1486,1740,1908,1486,2123,2402,1614,817,1849,1496,1504,851,982,1167,2197,1546,2316,656,1197,1479]),(44523,[634,2125,1925,1556,2090,1696,1952,1813,878,1155,350,2132,2278,1941,1012,2439,2119,1241,1201,1469,1407,1921,930,1651,1663,1520,1592,1833]),(42401,[1659,1652,1362,1598,1355,1379,2422,1923,884,2316,1965,1744,41,823,1682,1226,1850,1077,719,1404,1396,1475,1467,1131,2026,2143,1578,2104])]
private def n9_9 : List (Nat × List Nat) := [(41636,[1331,1474,1635,1394,1034,1393,1755,1398,1744,1791,1316,1118,1727,1431,1152,1356,1604,1263,1406,1699,1657,1673,1529,1374,1561,1562,1944,1315]),(37970,[1648,1647,1151,1173,2166,280,1024,788,1218,755,1623,1592,1204,2028,1042,741,1233,1014,1125,1800,828,1659,1489,1818,1767,1901,1755,1501]),(43476,[1569,716,1736,2160,1423,1570,2283,1481,1214,1605,1753,1500,1968,2449,1559,773,1797,1903,1549,1274,1286,1243,2055,1505,2329,826,708,1242]),(39488,[1237,1930,2593,652,1811,2263,1398,537,1025,2140,1405,1875,1056,1035,1010,1146,1671,1935,1424,1037,1149,405,1951,1906,709,1378,1545,1265]),(40425,[1132,1196,183,1220,1122,1652,1486,1135,844,1393,1981,1331,1535,974,2010,1478,1649,1966,1873,1390,1382,2699,2065,2001,860,611,1735,1522])]
private def n9_10 : List (Nat × List Nat) := [(42206,[1293,1486,1622,1526,1352,1446,1867,1417,1628,1504,1249,1116,1438,1461,1305,1464,1752,1699,1393,2102,1636,1517,1561,1163,1706,1523,1775,1205]),(38899,[2012,1599,1392,1847,1883,750,1009,913,1082,1040,1392,1611,1444,1749,1218,600,1181,1275,1019,2061,668,1819,793,2324,1501,1813,1754,1150]),(42791,[2270,1557,2426,1253,1877,576,2140,1604,1060,1192,2208,1663,1910,358,1481,1999,1056,1139,2263,1837,2064,1652,1512,1533,978,1281,930,972]),(41184,[1751,1734,1256,865,1446,1338,71,1809,1361,2683,1406,1394,1439,2080,1392,2066,1514,1509,1427,2260,1489,1638,1231,941,1714,816,737,1817])]
private def n9_11 : List (Nat × List Nat) := [(42018,[1419,1412,1779,1573,992,1480,1725,1317,1850,1526,1409,1341,1346,1463,1240,1558,1377,1467,1474,2095,1649,1408,1521,1333,1554,1345,1904,1461]),(37626,[1980,840,1651,1201,863,1715,794,1774,670,630,1926,1162,1316,1994,1131,1943,1713,1366,1534,395,2026,1158,633,744,1464,1522,2123,1358]),(39471,[719,1679,780,1845,2396,1392,2186,1563,2396,1496,1818,1171,1276,1881,1056,1631,1000,1791,1249,1168,1792,798,694,1498,584,1191,947,1474])]
private def n9_12 : List (Nat × List Nat) := [(44085,[1717,1238,1571,1641,1844,2094,1385,1340,1798,1506,1563,1403,1783,1390,1776,1711,1278,1732,1365,1751,1541,1627,1467,1367,1535,1294,1760,1608]),(47735,[1497,1642,1335,1862,1200,1904,1161,2589,1952,1029,1583,2090,1607,1504,749,1246,2066,2005,1892,2067,1772,1763,2512,1433,995,2712,1575,1993])]
private def n9_13 : List (Nat × List Nat) := [(42865,[2018,1677,1633,1932,1298,1475,1543,1265,1851,1443,1495,1107,1367,1522,1497,1807,1817,1538,1390,1493,1449,1549,1613,1379,1445,1318,1727,1217])]
private def cN9 : List (List (Nat × List Nat)) := [n9_0,n9_1,n9_2,n9_3,n9_4,n9_5,n9_6,n9_7,n9_8,n9_9,n9_10,n9_11,n9_12,n9_13]
private theorem okm_9 : s105Meta cP9 cZ12 cZ12 cSh9 cWKz cBKz cU9 1200 28 cN9 = true := by decide
private theorem okc_9_0 : s105Hoist cSh9 cWKz cBKz cU9 1440000 1499 62916028 cN9 0 2 = true := by decide
private theorem okc_9_1 : s105Hoist cSh9 cWKz cBKz cU9 1440000 1499 62916028 cN9 2 3 = true := by decide
private theorem okc_9_2 : s105Hoist cSh9 cWKz cBKz cU9 1440000 1499 62916028 cN9 5 9 = true := by decide
private def cW9 : List (Nat × Nat × Nat) := []
private def cP10 : List Nat := [0,1,2,5,6,7,8,9,10,11,12,13,14,15]
private def cSh10 : List (List Nat) := [[11,0,1,2,3,4,5,6,7,8,9,10,11,7],[0,11,0,6,2,3,4,5,11,7,8,9,10,8],[1,0,11,5,6,2,3,4,10,11,7,8,9,9],[2,6,5,11,0,1,1,0,2,3,4,5,6,7],[3,2,6,0,11,0,1,1,6,2,3,4,5,11],[4,3,2,1,0,11,0,1,5,6,2,3,4,10],[5,4,3,1,1,0,11,0,4,5,6,2,3,9],[6,5,4,0,1,1,0,11,3,4,5,6,2,8],[7,11,10,2,6,5,4,3,11,0,1,1,0,2],[8,7,11,3,2,6,5,4,0,11,0,1,1,6],[9,8,7,4,3,2,6,5,1,0,11,0,1,5],[10,9,8,5,4,3,2,6,1,1,0,11,0,4],[11,10,9,6,5,4,3,2,0,1,1,0,11,3],[7,8,9,7,11,10,9,8,2,6,5,4,3,11]]
private def cU10 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,10,20000),(2,9,11,20000),(2,10,12,20000),(2,8,11,20000),(2,9,12,20000),(2,8,10,20000),(2,9,12,20000),(2,8,11,20000),(2,10,12,20000),(2,9,11,20000),(3,8,13,20000),(3,8,13,20000),(4,12,13,20000),(4,12,13,20000),(5,11,13,20000),(5,11,13,20000),(6,10,13,20000),(6,10,13,20000),(7,9,13,20000),(7,9,13,20000),(2,8,10,20000),(2,8,10,20000),(3,8,13,20000),(1,9,13,20000),(2,10,13,20000),(2,10,13,20000),(1,9,13,20000),(3,8,13,20000),(2,9,11,20000),(2,9,11,20000),(7,9,13,20000),(1,9,13,20000),(1,9,13,20000),(7,9,13,20000),(2,10,12,20000),(2,10,12,20000),(6,10,13,20000),(2,10,13,20000),(2,10,13,20000),(6,10,13,20000),(2,8,11,20000),(2,8,11,20000),(5,11,13,20000),(5,11,13,20000),(2,9,12,20000),(2,9,12,20000),(4,12,13,20000),(4,12,13,20000)],[(4,8,13,20000),(4,8,13,20000),(5,12,13,20000),(5,12,13,20000),(6,11,13,20000),(6,11,13,20000),(7,10,13,20000),(7,10,13,20000),(3,9,13,20000),(3,9,13,20000),(3,9,13,20000),(3,9,13,20000),(7,10,13,20000),(2,11,13,20000),(2,11,13,20000),(7,10,13,20000),(6,11,13,20000),(2,11,13,20000),(2,11,13,20000),(6,11,13,20000),(5,12,13,20000),(5,12,13,20000),(4,8,13,20000),(4,8,13,20000)],[(5,8,13,20000),(5,8,13,20000),(6,12,13,20000),(6,12,13,20000),(7,11,13,20000),(7,11,13,20000),(3,10,13,20000),(3,10,13,20000),(4,9,13,20000),(4,9,13,20000),(3,10,13,20000),(3,10,13,20000),(7,11,13,20000),(7,11,13,20000),(6,12,13,20000),(6,12,13,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def cN10 : List (List (Nat × List Nat)) := [[(16656,[1060,934,927,949,901,1031,653,850,1006,1111,812,997,775,1002,875,695,1074,1004]),(15466,[1059,671,728,869,871,592,966,588,567,1109,839,635,701,882,1050,1377,1492,470]),(17221,[317,927,948,950,1151,1224,1111,494,1325,877,1012,1136,694,1020,890,1405,768,972]),(15280,[770,886,606,465,1141,1198,1095,1142,868,1272,545,838,891,246,1296,651,659,711]),(16372,[1372,1016,1139,1148,1146,513,1146,1168,1154,707,491,1135,827,945,508,976,559,422]),(15064,[620,677,645,413,926,852,548,1284,915,717,443,546,1231,1460,713,1086,890,1098]),(17406,[880,699,1146,885,408,1063,1177,1469,801,953,1471,929,789,1286,1251,787,769,643]),(15259,[578,1667,1179,1036,602,529,621,945,580,876,725,648,615,707,1000,1045,744,1162]),(17888,[1070,1284,959,707,1259,634,1326,672,1051,681,1272,615,1526,926,1055,538,1160,1153]),(14568,[1084,741,530,787,1189,802,934,575,96,601,989,1297,555,1137,951,640,452,1208]),(15622,[973,411,1180,1351,443,1079,824,612,795,460,444,990,1392,581,1245,892,820,1130]),(14014,[732,845,789,1025,502,1275,1329,701,644,1020,806,430,846,807,0,535,867,861]),(16148,[650,620,852,1186,1262,803,491,1372,718,778,1392,1083,1040,342,449,1007,1149,954]),(16412,[1192,963,592,766,928,358,1233,692,1435,671,1342,468,1104,738,1056,522,998,1354])],[(16526,[1078,910,891,942,859,1011,657,846,1073,1092,846,950,740,976,870,692,1070,1023]),(15284,[1083,632,723,857,849,620,938,585,592,1075,858,574,683,874,1033,1387,1466,455]),(15277,[600,1659,1180,1053,614,539,590,935,616,899,733,604,610,693,1015,1054,720,1163]),(15211,[762,839,636,494,1178,1177,1090,1168,868,1268,507,820,844,237,1310,616,689,708]),(16350,[1368,985,1107,1157,1105,502,1149,1209,1163,714,460,1143,789,952,499,995,594,459]),(15208,[645,696,626,405,881,872,546,1274,927,751,448,601,1257,1460,701,1134,871,1113]),(17454,[896,726,1077,856,345,1041,1195,1453,805,977,1476,1018,783,1232,1239,883,761,691]),(16269,[612,650,853,1195,1258,835,476,1352,688,828,1378,1124,1087,363,452,1003,1144,971]),(18120,[1078,1334,797,802,1239,636,1378,731,1081,640,1270,624,1510,920,1081,605,1211,1183]),(14979,[1073,828,450,821,1164,791,984,614,119,665,920,1406,558,1173,943,671,559,1240]),(15711,[1013,402,1231,1292,468,1084,817,597,754,493,438,1020,1387,614,1253,901,822,1125]),(13975,[724,852,759,1023,464,1246,1342,690,643,986,798,461,852,816,27,568,871,853]),(14716,[1197,695,744,848,1411,1034,668,545,303,607,1195,771,536,1175,951,727,218,1091])],[(16336,[1062,882,827,993,866,1019,635,859,1094,1022,847,887,702,999,901,690,1039,1012]),(17471,[902,766,1042,835,315,1029,1187,1430,817,1004,1473,1091,813,1205,1236,877,765,684]),(15350,[586,1689,1139,1054,609,513,629,947,610,927,725,634,581,699,1009,1054,767,1178]),(15189,[776,845,588,529,1187,1189,1118,1176,886,1234,494,753,818,272,1310,605,698,711]),(16311,[1366,978,1095,1187,1112,521,1141,1182,1181,703,451,1127,792,976,535,970,546,448]),(14995,[657,734,592,330,828,838,569,1211,919,733,465,658,1258,1427,682,1148,842,1104]),(14230,[725,879,773,1039,464,1290,1352,671,652,1024,794,496,896,832,42,573,870,858]),(16169,[638,627,848,1197,1229,791,510,1382,693,825,1361,1133,1022,326,407,989,1197,994]),(18181,[1081,1292,894,775,1244,610,1351,741,1094,693,1259,626,1527,903,1056,568,1266,1201]),(14850,[1111,793,509,779,1249,813,970,590,111,621,999,1262,543,1186,940,653,517,1204]),(15490,[970,426,1074,1359,484,1066,817,626,804,350,471,973,1318,624,1303,931,804,1090]),(15483,[1043,321,1655,918,538,940,670,505,706,835,574,1075,1392,593,1080,776,738,1124])],[(15729,[1013,963,931,803,852,1042,589,814,1005,821,855,953,711,935,885,656,1121,780]),(15267,[953,625,697,1058,913,482,776,497,639,1398,884,618,905,1027,1065,1160,1189,381]),(16418,[250,721,1141,823,1159,1019,1177,524,1336,794,907,1078,496,990,894,1210,895,1004]),(16450,[265,725,1129,804,1144,1001,1181,524,1345,803,924,1089,496,973,875,1230,908,1034]),(15571,[996,664,629,1089,907,521,805,492,680,1414,911,611,929,1020,1079,1236,1177,411]),(14938,[847,833,509,535,1032,1045,1079,1132,995,1154,621,773,788,212,1253,706,630,794]),(16135,[1427,957,1123,1026,1132,605,1034,1110,1159,721,608,954,797,905,544,1048,470,515]),(15156,[702,696,717,396,847,813,562,1208,933,812,532,665,1221,1381,707,1069,804,1091]),(17185,[870,784,1063,851,404,1032,1144,1413,797,919,1398,964,804,1201,1204,895,777,665]),(15341,[592,1594,1111,1050,616,546,632,963,656,937,759,665,634,715,1014,1007,724,1126]),(18033,[1028,1275,907,819,1281,648,1401,752,1023,628,1200,613,1487,946,1051,529,1311,1134])],[(15469,[964,965,896,810,817,1013,608,797,1006,791,837,966,717,928,873,616,1117,748]),(15184,[922,618,646,1091,900,467,789,474,684,1377,878,616,909,1033,1088,1148,1167,377]),(16342,[282,685,1164,796,1162,993,1163,507,1352,811,928,1050,489,975,888,1185,876,1036]),(16374,[280,691,1195,789,1170,1007,1162,516,1329,805,924,1043,488,965,892,1203,892,1023]),(15071,[668,1520,1171,1050,719,633,572,940,651,836,833,444,583,720,1013,1008,627,1083]),(15267,[821,866,711,499,1116,1140,1029,1120,877,1240,561,833,873,285,1237,677,641,741]),(16320,[1325,1014,1063,1076,1078,582,1099,1147,1130,752,533,1108,846,937,555,1002,575,498]),(15082,[705,692,641,420,837,814,582,1215,944,766,530,662,1185,1359,705,1105,826,1094]),(16539,[949,664,928,781,266,838,1149,1366,981,906,1483,928,702,1070,1175,840,710,803]),(16218,[632,589,783,1292,1271,819,513,1375,710,803,1335,1087,1000,368,457,944,1224,1016])],[(15457,[969,956,871,817,827,1008,594,798,1032,784,864,953,719,933,882,615,1092,743]),(15033,[930,592,674,1053,896,460,766,459,669,1358,921,614,949,996,1065,1151,1127,353]),(16334,[242,704,1149,821,1155,1011,1173,509,1343,798,914,1070,509,989,894,1178,872,1003]),(17000,[902,718,1218,723,393,960,1129,1340,755,991,1408,1017,838,1147,1157,839,765,700]),(15382,[571,1587,1101,1130,659,561,623,984,653,943,725,647,636,768,1038,916,710,1130]),(15300,[801,884,639,547,1116,1161,1071,1137,851,1184,534,841,856,307,1244,705,709,713]),(15787,[1378,915,1000,1034,997,444,1116,1121,1243,702,577,1055,763,852,532,969,530,559]),(14904,[720,661,689,442,918,866,511,1175,954,730,612,522,1197,1371,715,1065,703,1053]),(14331,[786,853,784,1072,486,1288,1331,657,644,1055,802,473,827,822,16,565,928,942])],[(15566,[967,991,862,814,829,1038,601,800,1020,778,850,979,730,937,885,637,1100,748]),(15294,[929,634,660,1082,918,485,799,491,645,1372,886,624,939,1027,1079,1166,1193,365]),(15115,[675,727,606,425,833,810,624,1225,927,742,516,682,1199,1362,709,1111,873,1069]),(17256,[894,774,1080,831,415,1017,1144,1402,804,946,1392,977,790,1198,1193,883,811,705]),(14803,[635,1471,1024,1025,555,390,651,971,762,887,779,606,528,660,1022,906,725,1206]),(15083,[875,839,701,547,1195,1224,960,1094,889,1134,642,635,823,304,1259,726,537,699]),(16042,[1332,962,1165,984,1060,527,1084,1087,1116,772,546,1133,880,889,515,978,520,492]),(15787,[994,433,1084,1385,463,1102,853,621,790,414,478,1000,1322,611,1273,938,887,1139])],[(15739,[972,988,867,838,826,1043,611,832,1013,809,847,980,718,945,884,647,1144,775]),(16259,[1351,998,1058,1050,1075,553,1105,1137,1152,739,553,1103,827,892,532,1036,583,515]),(14616,[740,606,559,388,758,642,593,1232,1069,748,576,606,1101,1302,715,1008,803,1170]),(16987,[944,714,1162,826,502,1076,1052,1369,814,896,1488,770,774,1200,1223,871,633,673]),(15147,[611,1542,1183,985,617,541,618,936,626,928,767,647,649,703,1001,985,692,1116]),(15213,[758,902,606,569,1102,1144,1052,1128,898,1206,558,839,867,322,1238,664,652,708]),(15052,[1053,816,438,877,1181,822,990,632,114,657,931,1368,559,1198,930,668,590,1228])],[(15216,[953,1012,813,746,760,1005,600,753,1027,719,923,998,776,865,849,694,1025,698]),(14776,[854,654,594,1058,839,442,731,413,732,1337,1004,663,1032,968,1043,1129,969,314]),(16353,[266,739,1103,818,1133,1007,1119,454,1398,854,992,1091,567,972,865,1188,753,1034]),(16573,[256,766,1113,836,1151,1050,1114,469,1368,873,963,1133,594,994,871,1217,786,1019]),(14924,[877,646,598,1054,841,452,744,406,730,1368,977,684,1018,976,1045,1137,1031,340]),(15075,[732,860,623,509,1163,1193,1077,1175,880,1246,487,793,823,246,1306,621,690,651])],[(15099,[915,1023,829,743,775,1018,605,748,1002,680,926,977,811,861,845,690,989,662]),(14801,[829,684,594,1024,816,440,753,409,695,1358,1006,739,1094,951,1012,1127,957,313]),(16456,[258,737,1127,857,1152,1026,1102,468,1396,862,977,1083,580,983,869,1172,765,1042]),(16492,[281,750,1076,848,1127,1044,1114,458,1407,874,980,1092,569,980,866,1216,762,1048]),(15048,[639,1613,1149,962,579,473,657,938,582,869,700,597,471,647,1011,1123,864,1174])],[(15119,[954,1012,869,686,758,1003,610,729,979,698,935,998,813,835,830,721,1004,685]),(14866,[836,684,575,1061,830,464,744,410,708,1357,992,715,1071,965,1019,1153,964,318]),(16358,[239,732,1102,829,1135,1002,1129,470,1387,850,966,1118,577,972,866,1175,794,1015]),(17466,[918,714,1067,883,349,1069,1200,1461,841,934,1444,959,700,1257,1276,895,831,668])],[(15244,[941,1029,845,716,771,1020,610,741,985,710,920,1022,827,856,837,715,1022,677]),(15079,[862,701,567,1066,828,478,768,410,713,1355,990,730,1066,978,1032,1181,1025,329]),(14810,[668,625,637,346,842,779,534,1224,950,752,453,566,1175,1436,700,1101,904,1118])],[(15351,[964,1031,845,730,774,1034,596,739,1001,739,916,1014,804,873,841,717,1032,701]),(16158,[1367,960,1156,1144,1123,497,1084,1158,1205,751,484,1095,764,967,518,933,535,417])],[(16063,[1008,1132,753,747,753,1076,683,769,990,858,991,1076,1006,823,801,965,837,795])]]
private theorem okm_10 : s105Meta cP10 cZ12 cZ12 cSh10 cWKz cBKz cU10 600 18 cN10 = true := by decide
private theorem okc_10_0 : s105Hoist cSh10 cWKz cBKz cU10 360000 876 13812768 cN10 0 2 = true := by decide
private theorem okc_10_1 : s105Hoist cSh10 cWKz cBKz cU10 360000 876 13812768 cN10 2 3 = true := by decide
private theorem okc_10_2 : s105Hoist cSh10 cWKz cBKz cU10 360000 876 13812768 cN10 5 9 = true := by decide
private def cW10 : List (Nat × Nat × Nat) := []
private def cP11 : List Nat := [0,1,5,6,7,8,9,10,11,12,13,14,15,16]
private def cSh11 : List (List Nat) := [[11,0,2,3,4,5,6,7,8,9,10,11,7,11],[0,11,6,2,3,4,5,11,7,8,9,10,8,7],[2,6,11,0,1,1,0,2,3,4,5,6,7,8],[3,2,0,11,0,1,1,6,2,3,4,5,11,7],[4,3,1,0,11,0,1,5,6,2,3,4,10,11],[5,4,1,1,0,11,0,4,5,6,2,3,9,10],[6,5,0,1,1,0,11,3,4,5,6,2,8,9],[7,11,2,6,5,4,3,11,0,1,1,0,2,3],[8,7,3,2,6,5,4,0,11,0,1,1,6,2],[9,8,4,3,2,6,5,1,0,11,0,1,5,6],[10,9,5,4,3,2,6,1,1,0,11,0,4,5],[11,10,6,5,4,3,2,0,1,1,0,11,3,4],[7,8,7,11,10,9,8,2,6,5,4,3,11,0],[11,7,8,7,11,10,9,3,2,6,5,4,0,11]]
private def cU11 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,13,20000),(2,8,13,20000),(3,7,13,20000),(3,7,13,20000),(4,11,13,20000),(4,11,13,20000),(5,10,13,20000),(5,10,13,20000),(6,9,13,20000),(6,9,13,20000),(3,7,13,20000),(3,7,13,20000),(2,8,13,20000),(2,8,13,20000),(6,9,13,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000),(4,11,13,20000),(4,11,13,20000)],[(3,7,12,20000),(3,7,12,20000),(4,11,12,20000),(4,11,12,20000),(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,9,12,20000),(2,8,12,20000),(2,8,12,20000),(2,8,12,20000),(2,8,12,20000),(6,9,12,20000),(6,9,12,20000),(5,10,12,20000),(5,10,12,20000),(4,11,12,20000),(4,11,12,20000),(3,7,12,20000),(3,7,12,20000)],[],[],[],[],[],[],[],[],[],[],[],[]]
private def n11_0 : List (Nat × List Nat) := [(47416,[2294,1756,1936,2265,2084,1860,2314,2161,2342,1801,1667,2025,1130,2274,1892,1959,2161,1649,1833,1763,1660,1727,2324,2539]),(44081,[2085,1124,1825,2244,955,1150,999,1245,2571,1387,1689,2893,1961,2768,1755,1103,2095,3159,1641,1331,2948,1931,1859,1363]),(41493,[2074,2712,1302,1397,2545,1487,2932,603,1967,1235,1436,1679,2403,2659,1106,980,1505,1382,1822,2884,1404,1173,1803,1003]),(45675,[2480,1036,1604,1494,2793,2770,1855,436,1858,2882,1489,1921,2115,1171,3019,2380,1270,2898,1309,1774,1417,1463,1800,2441]),(47724,[1758,2934,2333,1433,1201,640,1988,1041,1664,2134,1911,829,2124,1717,2553,2269,3132,2338,3197,1570,1671,2386,2174,2727]),(50406,[2693,1139,1778,3019,2028,2641,2528,2588,945,1184,2612,949,2140,2549,2007,2710,1110,2544,3264,2187,2169,2324,2066,1232]),(41318,[681,894,2035,2758,1617,1847,1919,1509,1386,2025,2898,1497,2514,1698,1139,1902,1710,542,1430,1507,2373,1338,998,3101]),(47035,[3001,2470,1428,805,2212,1507,1124,2578,642,2139,2835,2185,1578,1549,1814,2218,2007,1605,1138,2620,3065,1494,2865,2156]),(43414,[1111,1834,1581,2245,2393,2198,423,2317,2009,263,930,1688,2139,1191,2261,1754,2652,1934,1481,3030,1239,2678,2014,2049]),(50828,[2086,1739,3232,1627,2716,2838,2358,1935,2754,2579,1694,1459,1929,1571,1507,1674,2664,1425,1504,1950,3295,3350,1713,1229]),(46346,[1812,2891,1330,1634,963,1974,2663,2491,1877,1663,1377,2657,1411,2116,2628,3046,1677,1742,1440,2347,2401,2382,0,1824]),(46213,[595,2063,2580,766,1125,2717,1736,1988,2520,1799,2623,2188,1916,2518,2512,2871,1183,1357,1473,1659,1381,1981,3346,1316]),(46855,[2329,2699,891,1239,2043,1754,1477,3001,486,2527,2981,1770,1446,1960,1435,1145,2187,2577,700,2488,2833,1726,2950,2211]),(48224,[449,1700,1806,1379,967,2405,2170,2298,3265,2810,2464,2296,2119,1955,2393,2826,1901,1707,2019,2538,1394,1239,3448,676])]
private def n11_1 : List (Nat × List Nat) := [(46293,[2367,1516,2145,2174,2098,1785,2202,2081,1999,1600,1884,2158,1082,2071,1645,2088,2302,1680,1956,1815,1425,1712,2253,2255]),(41029,[1173,986,2492,2715,1188,1615,1714,1436,1579,2180,2666,1404,2793,1540,970,2111,1592,554,1071,2026,2134,1283,948,2859]),(42349,[2000,2673,1273,1457,2562,1655,3188,556,2125,1256,1778,1680,2171,2612,1309,883,1589,1364,1907,2891,1555,1360,1558,947]),(45696,[2190,831,1745,1310,2844,2794,2159,683,1536,2863,1312,2167,2124,1255,2818,2383,1357,3053,1458,1512,1480,1506,1789,2527]),(48598,[1690,3120,1805,1599,1416,846,2211,1135,1556,2293,1712,972,2375,2060,2429,2305,3142,1919,3203,1016,1840,2464,2506,2984]),(49343,[2818,1558,1590,3014,1886,2604,2245,2914,1502,1216,1855,529,2668,2691,1959,2632,716,2351,2868,1752,2339,1923,2277,1436]),(48862,[769,2222,2353,1591,1163,2564,1889,1918,3046,1619,3033,2022,1656,2240,3260,2474,1208,1447,1579,2330,1475,2158,3350,1496]),(49340,[3198,2088,1499,827,2468,1491,1232,2528,967,2218,3358,2296,2103,1357,1709,2051,2175,1678,1407,2849,3077,2101,2607,2056]),(45154,[1074,1720,821,2266,2668,1935,1290,2761,2134,526,1316,2100,2654,1160,2509,1774,2979,1874,1585,2440,1325,2768,1472,2003]),(48190,[1482,1882,3110,1393,2758,2617,2129,1997,2243,2621,1688,1457,1745,2312,1034,2107,2744,1867,1035,1361,2495,3479,1779,855]),(46719,[1972,3248,1941,1401,903,2613,2441,2404,1896,1441,1126,2783,1028,1582,2125,3050,1775,2073,1625,2322,2765,1640,443,2122]),(42636,[790,1266,948,2365,1997,2235,770,2625,1920,1429,612,1725,2258,671,2080,1789,3422,1779,2188,3261,1398,1865,2020,1223]),(49662,[2316,2105,1643,940,2002,1138,2273,3014,762,2354,2706,2192,1992,1718,1655,1238,1783,2637,965,3305,2905,2132,3139,2748])]
private def n11_2 : List (Nat × List Nat) := [(46141,[2554,1494,1756,1818,1935,1881,2137,2375,2363,2083,1683,1953,1508,2102,1695,1686,2006,1454,2124,1699,1393,2121,1908,2413]),(43782,[2039,1225,1615,2608,1071,869,1495,1282,2117,1585,1566,3240,2203,1884,1886,1102,1631,2550,1887,988,2809,2624,2310,1196]),(52010,[1822,2739,3188,2473,2793,2007,1135,2608,1555,2623,2036,3092,2583,2804,2566,1246,1939,1976,2600,2021,1438,1305,1451,2010]),(52407,[1868,2728,3168,2668,2838,2098,1311,2483,1531,2691,2304,3276,2272,2654,2486,1350,2110,1958,2740,1956,1405,1208,1487,1817]),(43822,[1867,1214,1540,2630,1055,1210,1549,1160,1828,1508,1549,3306,1833,2174,1927,1131,1817,2452,2096,841,3021,2372,2488,1254]),(41565,[2374,2455,1496,1364,2453,1608,2789,560,2170,1065,1720,1640,2268,2381,1593,1184,1784,1132,1929,2707,1603,851,1618,821]),(44579,[1963,826,1289,1306,2530,2513,1858,993,1926,3222,1402,1904,2078,1136,2678,2443,1543,3164,1550,1921,1333,1308,1703,1990]),(47720,[1804,3124,2363,1721,1687,663,2111,1289,1978,1939,1783,869,1951,1219,2324,2558,2757,2222,3241,1122,1982,2119,2147,2747]),(49405,[2378,1630,1478,2929,1921,2854,2258,2616,1463,1209,2647,820,2433,2411,1452,2657,1095,2855,3144,1747,1989,2178,1885,1356]),(42592,[861,1198,2332,2919,1492,1868,1900,1343,1500,2273,2382,1448,2235,1859,816,1975,1436,839,1463,2156,2479,1237,1348,3233]),(49154,[3037,2350,1346,747,2529,1361,1301,2797,1463,2080,2907,2216,2433,1485,1488,1913,1907,2005,1068,2568,3168,1724,2880,2381]),(44692,[994,2056,1553,2251,2546,2442,539,2208,2072,563,892,1949,2450,1024,1798,1821,2638,1892,1678,2899,1085,2969,2117,2256])]
private def n11_3 : List (Nat × List Nat) := [(46278,[2518,1422,1852,1832,1852,1953,2225,2302,2316,1952,1912,2111,1351,1957,1693,1641,2091,1562,2207,1787,1344,2001,1994,2403]),(44498,[2032,1237,1707,2534,1018,1234,1360,1032,2093,1462,1678,3387,1781,2082,1880,1185,1711,2552,2214,1139,3116,2280,2459,1325]),(51253,[1747,2968,2919,2636,2618,2238,1305,2624,1492,2796,2166,3032,2308,2820,2534,1224,1986,1934,2571,1638,1362,1161,1388,1786]),(51310,[1775,2730,3006,2690,2630,1946,1442,2716,1461,2886,2072,2965,2514,2682,2632,1123,2007,1983,2496,1892,1311,1234,1367,1750]),(41845,[769,624,2100,2562,1275,1621,1777,1755,1731,2491,2548,1499,2553,1445,1116,2165,2027,807,1612,2316,2368,942,1254,2488]),(41698,[1926,2411,1553,1394,3078,1281,2881,659,2105,1162,1782,1654,1837,2205,1379,1324,1578,1231,2336,2618,1711,1338,1525,730]),(44804,[1885,1129,1424,1427,2917,2891,2170,833,1563,2771,1713,1967,2001,1173,2554,2259,1441,3141,1500,1080,1372,1568,1736,2289]),(49773,[1745,3374,2096,1879,1448,1228,2231,1050,2070,2433,1592,808,2096,1657,2121,2082,2660,2315,3188,1562,2169,2414,2379,3176]),(49700,[3001,1605,1461,2884,1686,2710,1707,2431,1923,1308,2325,756,2808,2601,1718,2850,1035,2470,2974,2093,2056,1989,1877,1432]),(47833,[737,2065,2490,1332,1324,2028,1876,2078,3331,1541,2948,2006,1661,2236,3140,2533,1059,1621,1431,2276,1361,1939,3300,1520]),(49215,[2674,2637,971,898,2632,1405,1273,2734,1310,2187,3366,2546,1948,1453,1318,2010,1798,2250,1413,2574,2928,1883,2545,2462])]
private def n11_4 : List (Nat × List Nat) := [(45674,[2342,1362,1805,1662,1855,1923,2091,2366,2213,1865,1816,2072,1272,2269,1722,1780,2163,1565,2207,1661,1386,1939,1970,2368]),(42901,[1978,1426,1579,2714,1016,1263,1182,1197,2068,1493,1313,3014,1504,2201,1928,1120,1771,2415,1861,887,3206,2139,2427,1199]),(51316,[1894,2895,3096,2758,2675,2164,1190,2691,1665,2747,2089,2852,2273,2610,2528,1108,2159,1987,2387,1801,1483,886,1594,1784]),(48650,[2803,1433,2236,2835,2240,2359,1913,2536,1593,1174,2142,625,2134,2081,1737,2923,908,2481,3177,1915,2201,1953,2095,1156]),(41396,[674,917,2119,2517,1645,1542,1874,1752,1615,1838,2892,1477,2427,1538,1087,1951,1767,1203,1622,1700,2367,1121,821,2930]),(42024,[1453,2677,1225,1623,2923,1675,2913,613,1937,1376,1621,1563,1640,2712,1288,933,1325,1328,2246,2627,1688,1476,1942,1220]),(44763,[2458,1288,1184,1351,2751,2987,1442,388,1940,2908,1598,1926,2006,1548,2557,2502,1464,2801,1558,1328,1554,1359,1484,2381]),(47706,[1541,2759,1638,1678,1070,1158,1963,1230,1945,2646,1642,921,2269,1457,2213,2488,3445,2187,3410,1711,1798,1733,2494,2310]),(46727,[1740,3011,2198,1506,1036,1874,2560,2442,1981,1667,1046,2799,886,1837,1801,3341,1441,2409,1598,2769,2491,1857,371,2066]),(47795,[642,2290,2320,1011,1298,2674,2084,2073,2926,1446,3064,2340,2109,2224,2756,2832,1248,1495,1458,1487,1461,1840,3289,1428])]
private def n11_5 : List (Nat × List Nat) := [(45151,[2503,1428,2047,1568,1709,2032,1839,2355,2387,1805,1779,1841,1343,2067,1763,1613,2109,1596,2184,1689,1470,1954,1771,2299]),(43703,[1990,1364,1825,2675,814,1215,1263,1140,2260,1491,1630,3171,1643,1823,1855,1078,1730,2709,2097,1196,2995,2336,2262,1141]),(48482,[1726,2874,1916,1527,1449,1150,2514,1191,1672,1991,2356,1184,2411,1292,2261,2146,3260,2361,3279,1048,1776,2220,2151,2727]),(50540,[2661,1572,1964,2874,1976,2830,2375,2566,1315,1286,1659,967,2712,2642,1426,2617,837,2487,2984,2062,2356,2002,2463,1907]),(41576,[1303,1484,1742,2935,1416,1903,1239,1461,2042,2238,2772,1295,2477,1802,941,2213,1815,703,1211,1615,2383,961,923,2702]),(40886,[1584,2200,1294,1319,2325,1531,2672,953,2149,1704,1445,1517,1936,2226,1259,1246,2018,1521,2372,3150,1599,572,1911,383]),(43984,[2100,852,1943,1375,3298,1882,1607,758,1974,2601,1338,1806,1557,1201,2816,2833,1204,2980,1663,1542,1581,1263,1635,2175]),(49092,[1703,1686,2996,1629,2848,2431,2418,1748,2021,2565,2083,1747,1839,2251,915,2383,2986,1841,1050,1565,2302,3605,1729,751]),(46024,[1644,2776,1513,1536,1032,1996,2734,2403,1450,1553,1026,2689,1252,2434,2526,3222,1765,1772,1453,2302,2451,2224,201,2070])]
private def n11_6 : List (Nat × List Nat) := [(46073,[2462,1393,1805,1699,1863,1990,2050,2306,2374,2003,1889,2025,1289,2033,1751,1635,2118,1535,2381,1781,1497,2088,1790,2316]),(45728,[2020,1155,1335,1532,2763,2634,1920,774,1887,2961,1217,1744,1897,1693,2865,2145,1152,3027,1468,1786,1768,1563,1709,2713]),(48571,[2296,3050,2178,1763,1142,1092,1824,847,2043,2092,1858,996,2668,1849,2184,2572,3179,1992,2788,1356,1570,2115,2343,2774]),(48888,[2403,1305,1657,2825,1665,2554,2113,2894,1547,1769,1757,794,2532,2223,1379,2933,1360,2670,3183,2345,2078,1633,2334,935]),(41295,[764,844,2727,2635,1921,1172,1690,1499,1745,1816,2669,1554,1980,1395,1074,2553,1380,827,1843,1951,2346,1228,973,2709]),(40785,[1836,2430,1553,1040,2636,1735,3076,825,1942,760,2194,1668,2045,2225,1121,861,1786,1844,2092,2148,1591,866,1546,965]),(45978,[1103,1765,1052,2390,2805,2167,1364,2629,1882,259,1139,2214,2665,1080,2433,1782,3126,1932,1508,2467,1384,2702,1806,2324]),(50514,[2055,2042,2952,2054,2922,2510,2425,2123,2604,2645,1492,1298,1978,2261,1160,2022,2950,1706,688,1398,3018,3037,2014,1160])]
private def n11_7 : List (Nat × List Nat) := [(45256,[2467,1502,1760,1764,1726,1872,2139,2420,2249,2011,1837,1884,1233,2099,1869,1631,2013,1429,2106,1676,1409,2004,1860,2296]),(42883,[2178,1236,1857,2651,939,1165,1661,1203,1728,1536,1491,3091,1760,1540,2118,888,1543,2255,1895,1055,2928,2513,2510,1142]),(51237,[1867,2808,3068,2539,2655,2042,1374,2885,1737,2785,2059,2925,2691,2361,2548,895,1856,1988,2535,1786,1453,1116,1400,1864]),(50752,[1843,2698,3029,2432,2649,1897,1447,2746,1538,2931,2094,2910,2841,2252,2646,928,1627,1812,2684,1950,1190,1626,1273,1709]),(41598,[2004,1395,1529,2298,854,1161,1264,1141,1728,1690,1493,3212,2000,1691,1786,1112,1272,2131,2227,894,2786,2717,2220,993]),(40596,[1851,2602,1327,1127,2462,2001,2841,581,1915,992,1876,1489,1804,2741,1497,781,1773,1333,2102,2521,1822,861,1478,819]),(44711,[2271,824,1398,1285,2972,2372,1529,786,2297,2911,1353,1611,1987,1615,3076,2258,1252,3079,1275,1545,1666,1265,1679,2405])]
private def n11_8 : List (Nat × List Nat) := [(45246,[2495,1463,1795,1696,1773,1872,2058,2394,2305,1972,1819,1984,1369,2004,1656,1619,1980,1558,2168,1745,1273,2048,1876,2324]),(42365,[1989,1269,1551,2444,898,905,1516,1327,1982,1608,1423,3248,2172,1846,1846,1139,1502,2343,1940,844,2713,2525,2335,1000]),(48792,[1816,2824,2912,2331,2591,1966,1081,2761,1234,2923,1855,2651,2597,2493,2710,1001,1725,1622,2563,1614,1311,1332,1294,1585]),(48857,[1884,2762,3236,2353,2509,2110,1166,2800,1262,2766,1815,2633,2511,2209,2734,921,1820,1721,2470,1697,1347,1102,1402,1627]),(40479,[825,897,2592,2700,1260,1511,1581,1539,1741,1997,2802,1150,2099,1605,1054,1886,1439,955,1347,2145,2386,1136,913,2919]),(40176,[2025,2388,1599,1093,2653,1454,3031,761,1789,740,1659,1667,1969,2345,1376,1141,1908,1405,2025,2495,1630,622,1622,779])]
private def n11_9 : List (Nat × List Nat) := [(44602,[2439,1516,1952,1847,1831,1905,2041,2314,2111,1935,1623,1963,1209,2039,1598,1795,2072,1488,2004,1579,1208,1918,1992,2223]),(41083,[2094,1572,1707,2578,745,1095,1458,1340,1795,1669,1371,2844,1768,1586,1828,841,1443,2556,1722,743,2797,2308,2259,964]),(49536,[1857,2739,3140,2302,2368,1934,1345,2872,1339,2918,2196,2580,2519,2403,2661,690,1744,2142,2442,1905,1236,1361,1158,1685]),(51217,[2926,1410,2074,3138,2016,2519,2646,2797,1800,1032,2229,945,2588,1921,1565,2717,844,2812,3133,2183,2196,1926,2282,1518]),(39641,[488,847,2164,2674,1599,1699,1793,1645,1296,2017,2874,1168,2327,1627,1114,1853,1658,745,1276,1545,2266,1268,871,2827])]
private def n11_10 : List (Nat × List Nat) := [(44995,[2470,1645,1830,2063,1775,1781,2090,2305,2177,2142,1884,1812,1074,1943,1681,1722,2021,1666,1924,1767,1140,1964,1954,2165]),(42712,[2177,1590,1896,2836,716,1091,1570,980,1806,1822,1712,3104,1842,1339,1817,1116,1304,2493,1779,1303,2454,2767,2285,913]),(49531,[1585,3010,1764,1592,1624,727,2474,1227,1948,2201,1983,1338,2733,1640,1865,2430,3026,2144,3327,1107,1646,2650,2404,3086]),(49264,[2824,1639,1664,2873,1898,3266,2216,2568,1121,1309,2156,758,2223,2210,1618,2588,997,2365,3219,1850,2422,2018,2140,1322])]
private def n11_11 : List (Nat × List Nat) := [(45346,[2434,1741,1717,1925,1887,1939,2102,2245,2364,2132,1893,2038,1300,1764,1590,1781,1858,1384,2150,1665,1185,2122,1932,2198]),(44527,[1794,903,1135,1259,3099,2620,1996,932,1574,2990,1235,2084,2002,1746,2637,2549,1305,3042,1371,1060,1551,1471,1643,2529]),(48376,[1719,3331,1896,1695,1256,955,1895,1106,2199,2236,1718,663,1992,1661,2655,2022,2914,2144,3249,1506,2115,2179,2329,2941])]
private def n11_12 : List (Nat × List Nat) := [(45677,[2663,1884,1833,1793,1431,2220,1929,2196,2360,2198,1617,1655,1958,2026,1899,1468,1870,1563,1690,1872,1360,2197,1743,2252]),(41229,[2101,2055,1995,3176,1110,984,1544,1118,1796,1885,1213,2873,1320,917,1667,1170,871,2072,1629,1103,2287,2420,2822,1101])]
private def n11_13 : List (Nat × List Nat) := [(45547,[2435,1713,1894,1798,1578,2066,2164,2081,2232,2032,2411,1867,1460,1701,1811,1505,2079,1912,1938,1917,1115,2338,1531,1969])]
private def cN11 : List (List (Nat × List Nat)) := [n11_0,n11_1,n11_2,n11_3,n11_4,n11_5,n11_6,n11_7,n11_8,n11_9,n11_10,n11_11,n11_12,n11_13]
private theorem okm_11 : s105Meta cP11 cZ12 cZ12 cSh11 cWKz cBKz cU11 1600 24 cN11 = true := by decide
private theorem okc_11_0 : s105Hoist cSh11 cWKz cBKz cU11 2560000 1924 88842624 cN11 0 2 = true := by decide
private theorem okc_11_1 : s105Hoist cSh11 cWKz cBKz cU11 2560000 1924 88842624 cN11 2 3 = true := by decide
private theorem okc_11_2 : s105Hoist cSh11 cWKz cBKz cU11 2560000 1924 88842624 cN11 5 9 = true := by decide
private def cW11 : List (Nat × Nat × Nat) := []
private def cP12 : List Nat := [0,2,5,6,7,8,9,10,11,12,13,14,15,16]
private def cSh12 : List (List Nat) := [[11,1,2,3,4,5,6,7,8,9,10,11,7,11],[1,11,5,6,2,3,4,10,11,7,8,9,9,8],[2,5,11,0,1,1,0,2,3,4,5,6,7,8],[3,6,0,11,0,1,1,6,2,3,4,5,11,7],[4,2,1,0,11,0,1,5,6,2,3,4,10,11],[5,3,1,1,0,11,0,4,5,6,2,3,9,10],[6,4,0,1,1,0,11,3,4,5,6,2,8,9],[7,10,2,6,5,4,3,11,0,1,1,0,2,3],[8,11,3,2,6,5,4,0,11,0,1,1,6,2],[9,7,4,3,2,6,5,1,0,11,0,1,5,6],[10,8,5,4,3,2,6,1,1,0,11,0,4,5],[11,9,6,5,4,3,2,0,1,1,0,11,3,4],[7,9,7,11,10,9,8,2,6,5,4,3,11,0],[11,8,8,7,11,10,9,3,2,6,5,4,0,11]]
private def cU12 : List (List (Nat × Nat × Nat × Nat)) := [[(1,7,9,20000),(1,8,10,20000),(1,9,11,20000),(1,7,10,20000),(1,8,11,20000),(1,7,9,20000),(1,8,11,20000),(1,7,10,20000),(1,9,11,20000),(1,8,10,20000),(2,7,12,20000),(2,8,13,20000),(2,7,12,20000),(2,8,13,20000),(3,7,13,20000),(3,11,12,20000),(3,7,13,20000),(3,11,12,20000),(4,10,12,20000),(4,11,13,20000),(4,11,13,20000),(4,10,12,20000),(5,9,12,20000),(5,10,13,20000),(5,10,13,20000),(5,9,12,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(1,7,9,20000),(1,7,9,20000),(2,7,12,20000),(3,7,13,20000),(1,9,12,20000),(3,12,13,20000),(3,12,13,20000),(1,9,12,20000),(2,7,12,20000),(3,7,13,20000),(1,8,10,20000),(1,8,10,20000),(2,8,13,20000),(6,8,12,20000),(1,8,13,20000),(1,8,13,20000),(2,8,13,20000),(6,8,12,20000),(1,9,11,20000),(1,9,11,20000),(5,9,12,20000),(6,9,13,20000),(1,9,12,20000),(1,9,12,20000),(6,9,13,20000),(5,9,12,20000),(1,7,10,20000),(1,7,10,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(1,8,11,20000),(1,8,11,20000),(3,11,12,20000),(4,11,13,20000),(3,12,13,20000),(1,8,13,20000),(3,12,13,20000),(1,8,13,20000),(4,11,13,20000),(3,11,12,20000)],[(4,7,12,20000),(4,8,13,20000),(4,8,13,20000),(4,7,12,20000),(5,11,12,20000),(5,7,13,20000),(5,7,13,20000),(5,11,12,20000),(6,10,12,20000),(6,11,13,20000),(6,11,13,20000),(6,10,12,20000),(2,9,12,20000),(2,10,13,20000),(2,9,12,20000),(2,10,13,20000),(3,9,13,20000),(3,8,12,20000),(3,9,13,20000),(3,8,12,20000),(2,9,12,20000),(3,9,13,20000),(3,9,13,20000),(2,9,12,20000),(6,10,12,20000),(2,10,13,20000),(6,12,13,20000),(6,12,13,20000),(2,10,13,20000),(6,10,12,20000),(5,11,12,20000),(6,11,13,20000),(6,12,13,20000),(6,12,13,20000),(6,11,13,20000),(5,11,12,20000),(4,7,12,20000),(5,7,13,20000),(4,7,12,20000),(5,7,13,20000),(4,8,13,20000),(3,8,12,20000),(4,8,13,20000),(3,8,12,20000)],[(3,12,13,20000),(6,12,13,20000),(3,12,13,20000),(6,12,13,20000),(3,12,13,20000),(3,12,13,20000),(6,12,13,20000),(6,12,13,20000)],[(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[(5,12,13,20000),(5,12,13,20000),(5,12,13,20000),(5,12,13,20000)],[(6,12,13,20000),(6,12,13,20000),(6,12,13,20000),(6,12,13,20000)],[],[],[],[],[],[],[],[]]
private def cN12 : List (List (Nat × List Nat)) := [[(35315,[2332,2432,2661,1909,1928,2112,1595,2417,2184,2563,2221,2473,2148,1994,2246,2100]),(32349,[2389,2344,2711,1631,2485,2510,2204,2329,2932,1426,1251,947,1196,1923,2293,1778]),(35662,[1320,2637,1616,2578,2670,3357,1709,2278,1651,1846,2959,1763,2166,1777,2761,2574]),(31585,[2037,1574,1376,1296,2387,1711,2022,2553,1928,1361,1766,3353,1331,1839,2241,2810]),(37058,[2138,1803,1383,3103,1696,1940,2268,2395,3491,2641,2163,2197,1895,3062,2558,2325]),(37013,[2589,2315,2124,2397,2603,2602,3441,2427,1536,2209,1656,2855,2609,2274,2347,1029]),(33237,[873,1636,3316,2460,1571,1912,3040,1768,1866,2321,2025,2160,1810,1836,1902,2741]),(31944,[1942,1761,1833,1615,1287,2838,1582,2518,1671,1917,954,1635,3442,2944,1335,2670]),(30227,[2137,2336,1585,1780,1617,991,1929,1093,1329,2466,1537,1441,2430,1854,3754,1948]),(31923,[2735,1830,2350,3499,2546,2156,1030,663,2019,1584,1579,2650,2085,1787,1415,1995]),(28717,[858,2209,1778,1648,1532,1701,1657,1962,2636,1436,2723,2339,2346,2009,1561,322]),(33648,[2778,852,2104,1008,2429,2676,2294,1192,2087,2772,3249,1785,1958,2555,1903,2006]),(34317,[2306,1369,2325,1828,1892,2060,1837,2797,2181,1224,1743,1575,4198,2371,1812,2799]),(31180,[2870,303,1824,1757,2001,2440,2012,2137,1479,3032,3126,1427,1615,1834,1694,1629])],[(35473,[2404,2381,2681,1931,1891,2084,1638,2450,2231,2455,2289,2448,2249,1920,2290,2131]),(37009,[2602,2301,2124,2400,2595,2594,3434,2443,1536,2195,1648,2844,2630,2267,2349,1047]),(33347,[927,1593,3330,2465,1538,1899,3076,1802,1896,2246,2079,2140,1883,1785,1926,2762]),(35700,[1326,2636,1624,2586,2660,3368,1719,2279,1663,1814,2981,1772,2180,1763,2755,2574]),(31489,[2064,1556,1365,1329,2341,1720,2012,2561,1913,1344,1763,3359,1311,1799,2246,2806]),(37149,[2124,1821,1399,3088,1743,1911,2277,2385,3510,2617,2168,2192,1939,3066,2568,2341]),(28789,[905,2192,1791,1691,1525,1636,1676,1959,2665,1362,2760,2322,2407,1937,1626,335]),(32757,[2975,625,1994,1207,2075,2808,2254,1300,1935,2763,3343,1743,1766,2286,1836,1847]),(31879,[1905,1639,1856,1626,1377,2746,1544,2661,1660,1948,1026,1567,3503,2919,1282,2620]),(30435,[2212,2376,1569,1719,1486,1137,2008,1031,1371,2396,1536,1467,2444,1879,3771,2033]),(33013,[2635,1958,2473,3233,2831,2024,1167,616,2222,1493,1623,2643,2384,1981,1541,2189]),(30439,[2659,1413,2144,3835,2451,1789,924,1511,1558,1999,1554,2241,1873,1361,1391,1736]),(31073,[1461,2535,1789,1478,2537,1196,1632,1159,1311,3300,1371,1695,1914,2690,3165,1840])],[(35256,[2399,2494,2567,1908,1828,2160,1696,2379,2273,2558,2234,2464,2176,1805,2171,2144]),(33874,[2696,3109,2065,2267,1928,1257,2402,2288,1401,1618,2879,1653,1686,2880,1312,2433]),(32027,[2407,2214,2727,1733,2458,2477,2117,2427,2812,1437,1242,890,1152,1911,2322,1701]),(32010,[2404,2207,2725,1716,2455,2485,2120,2433,2806,1442,1246,891,1147,1915,2318,1700]),(33857,[2684,3114,2065,2261,1933,1264,2398,2287,1393,1632,2871,1657,1674,2891,1304,2429]),(35882,[1369,2535,1681,2594,2772,3221,1716,2363,1690,1730,3027,1712,2343,1711,2810,2608]),(31632,[2059,1533,1400,1326,2408,1688,1982,2584,1926,1359,1777,3333,1367,1835,2256,2799]),(37082,[2120,1794,1415,3074,1779,1898,2230,2400,3472,2655,2160,2190,1921,3086,2574,2314]),(36973,[2479,2307,2134,2363,2774,2534,3356,2455,1494,2364,1597,2814,2580,2395,2315,1012]),(33382,[931,1618,3320,2464,1522,1966,3056,1760,1880,2247,2050,2186,1828,1845,1955,2754]),(31863,[1961,1720,1841,1669,1239,2834,1556,2590,1663,1918,1017,1637,3416,2898,1288,2616]),(30243,[2205,2377,1566,1761,1457,1121,1973,1051,1339,2422,1570,1499,2359,1839,3739,1965])],[(35241,[2404,2468,2591,1917,1818,2162,1668,2380,2246,2539,2233,2474,2171,1844,2196,2130]),(33849,[2694,3111,2064,2272,1915,1276,2397,2286,1394,1626,2874,1650,1664,2885,1303,2438]),(32023,[2408,2192,2744,1721,2472,2478,2102,2414,2801,1428,1252,897,1143,1951,2329,1691]),(32091,[2391,2165,2762,1715,2557,2435,2086,2427,2809,1446,1259,875,1183,1955,2327,1699]),(33297,[907,1573,3336,2476,1580,1906,3017,1823,1844,2305,2057,2147,1834,1832,1932,2728]),(35733,[1303,2584,1666,2591,2761,3269,1663,2350,1636,1858,2968,1749,2215,1789,2777,2554]),(31703,[1971,1578,1422,1265,2514,1664,1983,2543,1925,1449,1749,3339,1348,1922,2242,2789]),(37053,[2143,1789,1397,3104,1692,1933,2280,2422,3493,2591,2181,2182,1928,3017,2566,2335]),(37141,[2643,2196,2173,2426,2656,2459,3428,2543,1574,2117,1728,2778,2766,2193,2394,1067]),(32925,[2962,570,2004,1207,2174,2734,2264,1382,1927,2777,3364,1697,1852,2276,1850,1885]),(32166,[1967,1688,1905,1648,1383,2745,1541,2582,1679,1865,996,1630,3556,2939,1357,2685])],[(35224,[2418,2486,2561,1915,1800,2163,1693,2374,2266,2531,2234,2462,2187,1801,2189,2144]),(33865,[2685,3114,2066,2259,1928,1257,2402,2289,1396,1626,2869,1655,1680,2891,1311,2437]),(32040,[2411,2191,2745,1725,2473,2476,2100,2419,2805,1419,1256,895,1150,1947,2332,1696]),(36796,[2593,2242,2104,2438,2595,2566,3388,2503,1500,2228,1654,2806,2595,2237,2330,1017]),(33219,[812,1613,3345,2445,1661,1915,2952,1788,1800,2456,1990,2164,1737,1946,1896,2699]),(35843,[1308,2665,1662,2556,2714,3337,1713,2263,1682,1799,2958,1800,2205,1815,2782,2584]),(31813,[2054,1531,1442,1312,2450,1642,2009,2586,1968,1292,1803,3327,1454,1828,2281,2834]),(36989,[2171,1750,1389,3136,1682,1936,2274,2436,3491,2569,2194,2173,1930,2985,2541,2332]),(28781,[777,2212,1831,1643,1682,1561,1564,2011,2565,1544,2682,2311,2368,2086,1633,311]),(33700,[2950,838,2134,1056,2191,2833,2366,1026,2165,2521,3366,1884,1970,2447,1950,2003])],[(35191,[2396,2495,2555,1904,1807,2179,1684,2370,2256,2565,2217,2467,2161,1828,2170,2137]),(33842,[2703,3107,2066,2265,1915,1266,2409,2285,1389,1624,2872,1658,1663,2881,1310,2429]),(37136,[2055,1825,1432,3032,1845,1883,2229,2382,3474,2711,2141,2191,1908,3152,2562,2314]),(37217,[2568,2322,2155,2351,2640,2593,3439,2431,1572,2195,1681,2851,2648,2329,2381,1061]),(33564,[996,1497,3404,2509,1579,1828,3046,1867,1906,2157,2135,2127,1994,1740,1999,2780]),(35463,[1334,2571,1607,2628,2668,3308,1683,2337,1617,1859,2954,1736,2149,1735,2747,2530]),(31326,[2033,1558,1343,1350,2351,1730,2001,2549,1880,1433,1739,3347,1225,1817,2220,2750]),(32766,[2633,2032,2445,3200,2668,2284,1156,399,2202,1539,1612,2766,2161,2088,1467,2114]),(29071,[901,2107,1873,1674,1619,1540,1632,2104,2645,1354,2783,2276,2559,1980,1656,368])],[(35254,[2404,2467,2591,1915,1817,2163,1668,2380,2249,2541,2242,2470,2170,1846,2201,2130]),(31478,[2028,1578,1368,1333,2358,1725,2011,2559,1906,1399,1739,3351,1281,1827,2238,2777]),(37311,[2123,1781,1464,3067,1831,1850,2258,2412,3528,2568,2203,2175,2038,3058,2591,2364]),(37069,[2561,2251,2161,2401,2694,2522,3378,2512,1517,2245,1668,2814,2653,2299,2365,1028]),(33335,[920,1571,3344,2495,1580,1890,3019,1824,1856,2280,2061,2147,1855,1817,1945,2731]),(35494,[1222,2638,1624,2559,2782,3300,1628,2308,1603,1980,2898,1753,2100,1862,2709,2528]),(30524,[2155,2351,1607,1692,1610,1083,1944,1049,1333,2506,1551,1462,2420,1970,3782,2009]),(32003,[2680,1825,2353,3513,2677,2078,1010,703,1987,1664,1544,2630,2105,1816,1415,2003])],[(34054,[2235,2522,1941,1899,2133,2053,2204,2094,2457,2593,2059,2107,2298,1433,1724,2302]),(33774,[2682,3067,2063,2286,1934,1248,2392,2333,1367,1637,2871,1638,1661,2881,1304,2410]),(32057,[2393,2196,2754,1706,2508,2466,2096,2414,2817,1444,1249,896,1158,1946,2316,1698]),(32243,[2391,2213,2778,1686,2552,2451,2108,2403,2840,1435,1258,902,1192,1973,2337,1724]),(33873,[2711,3084,2080,2278,1917,1272,2391,2301,1393,1615,2879,1656,1666,2873,1320,2437]),(35595,[1342,2614,1612,2611,2622,3357,1710,2334,1643,1818,2972,1760,2150,1723,2782,2545]),(31529,[2015,1563,1392,1305,2379,1736,2000,2576,1920,1386,1746,3373,1295,1847,2212,2784])],[(33977,[2214,2500,1919,1906,2153,2055,2205,2098,2444,2608,2042,2094,2293,1443,1706,2297]),(33942,[2681,3062,2118,2280,1949,1236,2359,2336,1362,1623,2879,1663,1676,2935,1358,2425]),(32097,[2406,2191,2758,1712,2503,2456,2104,2417,2827,1431,1262,889,1176,1934,2331,1700]),(32136,[2398,2194,2775,1703,2542,2441,2077,2437,2828,1444,1262,888,1172,1947,2317,1711]),(33327,[891,1602,3350,2463,1549,1941,3020,1807,1843,2331,2034,2177,1798,1860,1938,2723]),(35688,[1312,2638,1636,2573,2648,3370,1718,2285,1657,1818,2970,1781,2164,1778,2777,2563])],[(33980,[2218,2502,1921,1913,2155,2044,2204,2092,2447,2602,2046,2094,2295,1434,1717,2296]),(33772,[2679,3076,2062,2299,1937,1241,2385,2324,1370,1630,2871,1637,1660,2873,1314,2414]),(32175,[2410,2191,2780,1705,2544,2425,2093,2433,2833,1453,1264,888,1176,1949,2332,1699]),(37035,[2578,2313,2139,2404,2583,2609,3432,2446,1541,2190,1650,2858,2615,2279,2365,1033]),(33403,[933,1578,3363,2495,1532,1911,3033,1821,1874,2238,2074,2164,1868,1792,1973,2754])],[(34027,[2217,2532,1937,1899,2139,2064,2191,2092,2450,2616,2044,2109,2279,1452,1708,2298]),(33849,[2696,3098,2076,2275,1923,1276,2385,2290,1385,1645,2861,1665,1644,2897,1311,2422]),(37138,[2134,1795,1418,3108,1719,1903,2273,2400,3519,2600,2199,2190,1929,3027,2600,2324]),(36897,[2585,2299,2109,2427,2564,2619,3411,2491,1513,2226,1632,2845,2571,2256,2341,1008])],[(34481,[2276,2535,2071,1902,2102,2045,2064,2200,2430,2678,2118,2220,2303,1462,1791,2284]),(31375,[2019,1588,1348,1275,2319,1773,2020,2533,1933,1365,1720,3371,1250,1849,2210,2802]),(37071,[2160,1816,1387,3108,1655,1927,2304,2365,3552,2559,2168,2192,1919,3024,2598,2337])],[(33976,[2105,2483,1894,1886,2358,1975,2208,2065,2417,2665,2018,2056,2307,1562,1676,2301]),(34420,[2679,3232,2180,2164,1891,1332,2400,2232,1490,1586,2899,1782,1718,2968,1398,2469])],[(34135,[2195,2421,1919,1917,2318,1931,2256,2106,2467,2521,2094,2031,2431,1459,1730,2339])]]
private theorem okm_12 : s105Meta cP12 cZ12 cZ12 cSh12 cWKz cBKz cU12 1200 16 cN12 = true := by decide
private theorem okc_12_0 : s105Hoist cSh12 cWKz cBKz cU12 1440000 2099 70492816 cN12 0 2 = true := by decide
private theorem okc_12_1 : s105Hoist cSh12 cWKz cBKz cU12 1440000 2099 70492816 cN12 2 3 = true := by decide
private theorem okc_12_2 : s105Hoist cSh12 cWKz cBKz cU12 1440000 2099 70492816 cN12 5 9 = true := by decide
private def cW12 : List (Nat × Nat × Nat) := []
private def par55Masks : List Nat := [40959,102399,104447,1085439,1088511,1094655,64767,1113215,1113503,1113311,65511,131043,131045]
private def witsA : List Nat := [2016,4016,153616,2017,154418,4018,152417,2019,153620,208821,59220,159619,155616,6016,2018,54017,156417,152418,6019,55220,157620,155619,204821,8016,158418,154417,4017,8018,4019,206821,157619,155620,57220,158417,6018,156418,52017,8019,153619,53220,202821,159620,22054,24054,172454,2039,52840,158439,152441,58841,174454,26054,6039,156441,56840,54841,154439,28054,4039,156439,56841,54840,154441,8039,52841,158441,152439,58840,12067,16067,14067,18067,12068,14068,14069,12069,16068,18068]
private def witsB : List Nat := [22074,24074,122874,12027,12028,162428,118827,124874,26074,166428,64027,114827,16028,28074,14028,116827,14027,164428,112827,168428,18028,62027,12026,14026,213226,215226,16026,18026]
private def b2n (b : Bool) : Nat := if b then 1 else 0
private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  · exact ⟨0, 1, by simp [ha]⟩
  · exact ⟨1, 0, by simp [hb]⟩
private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 ∨ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
private def lineCount (E : Finset F2) (a b r : ZMod 5) : Nat :=
  (E.filter fun x => a * x 0 + b * x 1 = r).card
private lemma normalize_dir (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ s : ZMod 5, s ≠ 0 ∧ (s * a, s * b) ∈ dirListF2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    refine ⟨b⁻¹, inv_ne_zero hb, ?_⟩
    rw [mul_zero, inv_mul_cancel₀ hb]
    exact dirListF2_mem_01
  · refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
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
  · rintro ⟨hx, heq⟩
    refine ⟨hx, ?_⟩
    have h1 : s * (a * x 0 + b * x 1) = s * r := by linear_combination heq
    exact mul_left_cancel₀ hs h1
  · rintro ⟨hx, heq⟩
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
  have hne' : d'.1 ≠ 0 ∨ d'.2 ≠ 0 := dirListF2_ne_zero d' hd'
  let u0 := d'.1 * a + d'.2 * c
  let u1 := d'.1 * b + d'.2 * d
  let t0 := d'.1 * tx + d'.2 * ty
  have hu : u0 ≠ 0 ∨ u1 ≠ 0 := by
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
    · exact (mul_eq_zero.mp h1).resolve_left hne1 |> hdet
    · exact (mul_eq_zero.mp h2).resolve_left hne2 |> hdet
  rcases normalize_dir u0 u1 hu with ⟨s, hs, hmem⟩
  let σ : ZMod 5 ≃ ZMod 5 :=
    (Equiv.addRight (-t0)).trans (Equiv.mulLeft₀ s hs)
  refine ⟨(s * u0, s * u1), hmem, σ, fun E r => ?_⟩
  let e := affEquiv a b c d tx ty hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ h => e.symm.injective h) (fun x hx => ?_)
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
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
  · simp only [Finset.mem_filter] at hx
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
private lemma sum_zmod5_eq (f : ZMod 5 → Nat) :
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
private lemma sum_zmod5_ite (P : ZMod 5 → Prop) [DecidablePred P] :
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
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx0 : x 0 = i := by simpa using hx.2
    rw [← hx0, pair_eta]; exact hx.1
  · simp only [Finset.mem_filter] at hx hy
    have hx0 : x 0 = i := by simpa using hx.2
    have hy0 : y 0 = i := by simpa using hy.2
    funext k; fin_cases k
    · exact hx0.trans hy0.symm
    · exact hxy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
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
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx1 : j - m * x 0 = x 1 := by linear_combination -hx.2
    rw [hx1, pair_eta]; exact hx.1
  · simp only [Finset.mem_filter] at hx hy
    funext k; fin_cases k
    · exact hxy
    · change x 1 = y 1; linear_combination hx.2 - hy.2 - m * hxy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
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
  have hm0 : (0 : ZMod 5) - 1 = 4 ∧ (0 : ZMod 5) - 2 * 1 = 3 ∧ (0 : ZMod 5) - 3 * 1 = 2 ∧ (0 : ZMod 5) - 4 * 1 = 1 := by decide
  have hm1 : (1 : ZMod 5) - 1 = 0 ∧ (1 : ZMod 5) - 2 * 1 = 4 ∧ (1 : ZMod 5) - 3 * 1 = 3 ∧ (1 : ZMod 5) - 4 * 1 = 2 := by decide
  have hm2 : (2 : ZMod 5) - 1 = 1 ∧ (2 : ZMod 5) - 2 * 1 = 0 ∧ (2 : ZMod 5) - 3 * 1 = 4 ∧ (2 : ZMod 5) - 4 * 1 = 3 := by decide
  have hm3 : (3 : ZMod 5) - 1 = 2 ∧ (3 : ZMod 5) - 2 * 1 = 1 ∧ (3 : ZMod 5) - 3 * 1 = 0 ∧ (3 : ZMod 5) - 4 * 1 = 4 := by decide
  have hm4 : (4 : ZMod 5) - 1 = 3 ∧ (4 : ZMod 5) - 2 * 1 = 2 ∧ (4 : ZMod 5) - 3 * 1 = 1 ∧ (4 : ZMod 5) - 4 * 1 = 0 := by decide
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
  have hm0 : (0 : ZMod 5) - 2 = 3 ∧ (0 : ZMod 5) - 2 * 2 = 1 ∧ (0 : ZMod 5) - 3 * 2 = 4 ∧ (0 : ZMod 5) - 4 * 2 = 2 := by decide
  have hm1 : (1 : ZMod 5) - 2 = 4 ∧ (1 : ZMod 5) - 2 * 2 = 2 ∧ (1 : ZMod 5) - 3 * 2 = 0 ∧ (1 : ZMod 5) - 4 * 2 = 3 := by decide
  have hm2 : (2 : ZMod 5) - 2 = 0 ∧ (2 : ZMod 5) - 2 * 2 = 3 ∧ (2 : ZMod 5) - 3 * 2 = 1 ∧ (2 : ZMod 5) - 4 * 2 = 4 := by decide
  have hm3 : (3 : ZMod 5) - 2 = 1 ∧ (3 : ZMod 5) - 2 * 2 = 4 ∧ (3 : ZMod 5) - 3 * 2 = 2 ∧ (3 : ZMod 5) - 4 * 2 = 0 := by decide
  have hm4 : (4 : ZMod 5) - 2 = 2 ∧ (4 : ZMod 5) - 2 * 2 = 0 ∧ (4 : ZMod 5) - 3 * 2 = 3 ∧ (4 : ZMod 5) - 4 * 2 = 1 := by decide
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
  have hm0 : (0 : ZMod 5) - 3 = 2 ∧ (0 : ZMod 5) - 2 * 3 = 4 ∧ (0 : ZMod 5) - 3 * 3 = 1 ∧ (0 : ZMod 5) - 4 * 3 = 3 := by decide
  have hm1 : (1 : ZMod 5) - 3 = 3 ∧ (1 : ZMod 5) - 2 * 3 = 0 ∧ (1 : ZMod 5) - 3 * 3 = 2 ∧ (1 : ZMod 5) - 4 * 3 = 4 := by decide
  have hm2 : (2 : ZMod 5) - 3 = 4 ∧ (2 : ZMod 5) - 2 * 3 = 1 ∧ (2 : ZMod 5) - 3 * 3 = 3 ∧ (2 : ZMod 5) - 4 * 3 = 0 := by decide
  have hm3 : (3 : ZMod 5) - 3 = 0 ∧ (3 : ZMod 5) - 2 * 3 = 2 ∧ (3 : ZMod 5) - 3 * 3 = 4 ∧ (3 : ZMod 5) - 4 * 3 = 1 := by decide
  have hm4 : (4 : ZMod 5) - 3 = 1 ∧ (4 : ZMod 5) - 2 * 3 = 3 ∧ (4 : ZMod 5) - 3 * 3 = 0 ∧ (4 : ZMod 5) - 4 * 3 = 2 := by decide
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
  have hm0 : (0 : ZMod 5) - 4 = 1 ∧ (0 : ZMod 5) - 2 * 4 = 2 ∧ (0 : ZMod 5) - 3 * 4 = 3 ∧ (0 : ZMod 5) - 4 * 4 = 4 := by decide
  have hm1 : (1 : ZMod 5) - 4 = 2 ∧ (1 : ZMod 5) - 2 * 4 = 3 ∧ (1 : ZMod 5) - 3 * 4 = 4 ∧ (1 : ZMod 5) - 4 * 4 = 0 := by decide
  have hm2 : (2 : ZMod 5) - 4 = 3 ∧ (2 : ZMod 5) - 2 * 4 = 4 ∧ (2 : ZMod 5) - 3 * 4 = 0 ∧ (2 : ZMod 5) - 4 * 4 = 1 := by decide
  have hm3 : (3 : ZMod 5) - 4 = 4 ∧ (3 : ZMod 5) - 2 * 4 = 0 ∧ (3 : ZMod 5) - 3 * 4 = 1 ∧ (3 : ZMod 5) - 4 * 4 = 2 := by decide
  have hm4 : (4 : ZMod 5) - 4 = 0 ∧ (4 : ZMod 5) - 2 * 4 = 1 ∧ (4 : ZMod 5) - 3 * 4 = 2 ∧ (4 : ZMod 5) - 4 * 4 = 3 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]
private lemma lineCount_sum_univ (S : Finset F2) (a b : ZMod 5) :
    ∑ r : ZMod 5, lineCount S a b r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp
  · intro r1 _ r2 _ hne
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
private lemma nz5_lineCount (S : Finset F2) (a b : ZMod 5) :
    nz5 (lineCount S a b 0, lineCount S a b 1, lineCount S a b 2, lineCount S a b 3, lineCount S a b 4) =
      (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S a b r).card := by
  rw [sum_zmod5_ite (fun r : ZMod 5 => 0 < lineCount S a b r)]
  rfl
private lemma gridNoTwoEmpty_ofSet (S : Finset F2)
    (hNo2 : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S a b r).card) :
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
  have ha0 : (0 : ZMod 5) + 0 = 0 ∧ (1 : ZMod 5) + 0 = 1 ∧ (2 : ZMod 5) + 0 = 2 ∧ (3 : ZMod 5) + 0 = 3 ∧ (4 : ZMod 5) + 0 = 4 := by decide
  have ha1 : (0 : ZMod 5) + 1 = 1 ∧ (1 : ZMod 5) + 1 = 2 ∧ (2 : ZMod 5) + 1 = 3 ∧ (3 : ZMod 5) + 1 = 4 ∧ (4 : ZMod 5) + 1 = 0 := by decide
  have ha2 : (0 : ZMod 5) + 2 = 2 ∧ (1 : ZMod 5) + 2 = 3 ∧ (2 : ZMod 5) + 2 = 4 ∧ (3 : ZMod 5) + 2 = 0 ∧ (4 : ZMod 5) + 2 = 1 := by decide
  have ha3 : (0 : ZMod 5) + 3 = 3 ∧ (1 : ZMod 5) + 3 = 4 ∧ (2 : ZMod 5) + 3 = 0 ∧ (3 : ZMod 5) + 3 = 1 ∧ (4 : ZMod 5) + 3 = 2 := by decide
  have ha4 : (0 : ZMod 5) + 4 = 4 ∧ (1 : ZMod 5) + 4 = 0 ∧ (2 : ZMod 5) + 4 = 1 ∧ (3 : ZMod 5) + 4 = 2 ∧ (4 : ZMod 5) + 4 = 3 := by decide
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
  · rw [rowAnd_shift_ofSet S 0 0 0 dy (by decide), rowAnd_shift_ofSet S 1 1 0 dy (by decide),
      rowAnd_shift_ofSet S 2 2 0 dy (by decide), rowAnd_shift_ofSet S 3 3 0 dy (by decide),
      rowAnd_shift_ofSet S 4 4 0 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 1 1 dy (by decide), rowAnd_shift_ofSet S 1 2 1 dy (by decide),
      rowAnd_shift_ofSet S 2 3 1 dy (by decide), rowAnd_shift_ofSet S 3 4 1 dy (by decide),
      rowAnd_shift_ofSet S 4 0 1 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 2 2 dy (by decide), rowAnd_shift_ofSet S 1 3 2 dy (by decide),
      rowAnd_shift_ofSet S 2 4 2 dy (by decide), rowAnd_shift_ofSet S 3 0 2 dy (by decide),
      rowAnd_shift_ofSet S 4 1 2 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 3 3 dy (by decide), rowAnd_shift_ofSet S 1 4 3 dy (by decide),
      rowAnd_shift_ofSet S 2 0 3 dy (by decide), rowAnd_shift_ofSet S 3 1 3 dy (by decide),
      rowAnd_shift_ofSet S 4 2 3 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 4 4 dy (by decide), rowAnd_shift_ofSet S 1 0 4 dy (by decide),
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
    · rintro (heq | hm)
      · left; have := congrFun heq 1; simpa [pair] using this
      · exact Or.inr hm
    · rintro (rfl | hm)
      · exact Or.inl rfl
      · exact Or.inr hm
  have hne : ∀ a b : ZMod 5, a ≠ b → decide (a = b) = false := fun a b h => decide_eq_false h
  interval_cases j <;>
    simp only [rowSet, rowOfSet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hmem]
  · rw [hne 1 0 (by decide), hne 2 0 (by decide), hne 3 0 (by decide), hne 4 0 (by decide)]; simp
  · rw [hne 0 1 (by decide), hne 2 1 (by decide), hne 3 1 (by decide), hne 4 1 (by decide)]; simp
  · rw [hne 0 2 (by decide), hne 1 2 (by decide), hne 3 2 (by decide), hne 4 2 (by decide)]; simp
  · rw [hne 0 3 (by decide), hne 1 3 (by decide), hne 2 3 (by decide), hne 4 3 (by decide)]; simp
  · rw [hne 0 4 (by decide), hne 1 4 (by decide), hne 2 4 (by decide), hne 3 4 (by decide)]; simp
private lemma rowOfSet_insert_ne (S : Finset F2) (i i' j : ZMod 5) (hne : i ≠ i') :
    rowOfSet (insert (pair i' j) S) i = rowOfSet S i := by
  have hmem : ∀ a : ZMod 5,
      decide (pair i a ∈ insert (pair i' j) S) = decide (pair i a ∈ S) := by
    intro a
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Finset.mem_insert]
    constructor
    · rintro (heq | hm)
      · exfalso; apply hne; have := congrFun heq 0; simpa [pair] using this
      · exact hm
    · exact Or.inr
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
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
    have hs' : e.symm (affMap (s * a) (s * b) c d (-s * r0) 0 x) = x := e.symm_apply_apply x
    rw [hs']; refine ⟨hx, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0) at hlin
    have hmul : s * (a * x 0 + b * x 1) = s * r := by linear_combination hlin
    exact mul_left_cancel₀ hs hmul
  · simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0)
    linear_combination s * hx.2
private lemma filter_nonempty_of_hDiff (ψ : F2 → ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    let G := gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)
    gridNonempty (gridShiftAnd G 0 1) = true ∧ gridNonempty (gridShiftAnd G 0 2) = true ∧
    gridNonempty (gridShiftAnd G 1 0) = true ∧ gridNonempty (gridShiftAnd G 1 1) = true ∧
    gridNonempty (gridShiftAnd G 1 2) = true ∧ gridNonempty (gridShiftAnd G 1 3) = true ∧
    gridNonempty (gridShiftAnd G 1 4) = true ∧ gridNonempty (gridShiftAnd G 2 0) = true ∧
    gridNonempty (gridShiftAnd G 2 1) = true ∧ gridNonempty (gridShiftAnd G 2 2) = true ∧
    gridNonempty (gridShiftAnd G 2 3) = true ∧ gridNonempty (gridShiftAnd G 2 4) = true := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hne : ∀ dx dy : Nat, dx < 5 → dy < 5 → pair (dx : ZMod 5) (dy : ZMod 5) ≠ 0 →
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
private def l1Pts : List (List Nat) := [aP0,aP1]
private def l1P1000 : List Nat := [130,140]
private def checkOneShiftWit (G : Grid5) (p1000 : List Nat) (k : Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  match ws.find? (fun e => e.1 == k) with
  | none => false
  | some (_, lid, pack) =>
    let a := pack % 5; let m := pack / 5
    let b := m % 5; let m := m / 5
    let c := m % 5; let m := m / 5
    let d := m % 5; let m := m / 5
    let tx := m % 5; let ty := m / 5
    let hs := halfShifts2.getD k (0, 0)
    detNat a b c d != 0 && lid < 2 &&
    getDNat p1000 k <= getDNat l1P1000 lid &&
    gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l1Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat par55Masks oid)
private def stepGridH (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridNoTwoEmpty G && gridFullDiff G then
    match ws with
    | [] => none
    | w :: rest =>
      let oid := w % 16
      let m := w / 16
      let a := m % 5; let m := m / 5
      let b := m % 5; let m := m / 5
      let c := m % 5; let m := m / 5
      let d := m % 5; let m := m / 5
      let tx := m % 5; let ty := m / 5
      if detNat a b c d != 0 && oid < 13 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
        some rest
      else none
  else some ws
private def runPairs (f : Nat → Nat → List Nat → Option (List Nat)) : List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | a :: rest, ws =>
    match runList (fun b => f a b) rest ws with
    | none => none
    | some ws1 => runPairs f rest ws1
private def checkCaseA (ws : List Nat) : Bool :=
  (runPairs (fun a b => stepGridH (gridSet (gridSet basePar55A a) b)) poolA ws).isSome
private def checkCaseB (ws : List Nat) : Bool :=
  (runPairs (fun a b => stepGridH (gridSet (gridSet basePar55B a) b)) poolB ws).isSome
private theorem ok_CaseA : checkCaseA witsA = true := by decide
private theorem ok_CaseB : checkCaseB witsB = true := by decide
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
  · simpa [Nat.mul_zero, Nat.add_zero] using h.1.1.1.1.resolve_left (by simp [hg])
  · simpa [Nat.mul_one] using h.1.1.1.2.resolve_left (by simp [hg])
  · simpa [Nat.mul_comm] using h.1.1.2.resolve_left (by simp [hg])
  · simpa [Nat.mul_comm] using h.1.2.resolve_left (by simp [hg])
  · simpa [Nat.mul_comm] using h.2.resolve_left (by simp [hg])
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
  have hcheck : ∀ (G : Grid5) (ix iy : Nat), ix < 5 → iy < 5 →
      gridAffSubset a b c d tx ty G T = true →
      gridGet G ix iy = true →
      gridGet T ((a * ix + b * iy + tx) % 5) ((c * ix + d * iy + ty) % 5) = true := by
    intro G ix iy hix hiy hab hget
    unfold gridAffSubset at hab; simp only [Bool.and_eq_true] at hab
    interval_cases ix <;> simp only [gridGet] at hget
    · exact rowAffSub_spec a b c d tx ty 0 G.1 T hab.1.1.1.1 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 1 G.2.1 T hab.1.1.1.2 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 2 G.2.2.1 T hab.1.1.2 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 3 G.2.2.2.1 T hab.1.2 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 4 G.2.2.2.2 T hab.2 iy hiy hget
  exact hcheck (gridOfSet E) (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)) h hx_mem
private lemma halfShifts2_spec : ∀ k : Fin 12,
    (halfShifts2.getD k.val (0, 0)).1 < 5 ∧ (halfShifts2.getD k.val (0, 0)).2 < 5 ∧
    f2OfNat (getDNat halfShiftsNat k.val) =
      pair ((halfShifts2.getD k.val (0, 0)).1 : ZMod 5) ((halfShifts2.getD k.val (0, 0)).2 : ZMod 5) := by decide
private lemma l1_bound_of_idx (lid : Nat) (hlid : lid < 2)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l1Pts.getD lid [])) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((getDNat l1P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    have hlt : ∀ p ∈ aP0, p < 25 := by decide
    have hlen : (pairsList aP0.length).length ≤ 45 := by decide
    have hrat : ((130 : ℝ) / 1000) ≤ ((13 : ℝ) / (100 : ℝ)) := by norm_num
    have hb := spHerm_of_slices3 aP0 13 100 16 8 aH0 aG0 hlen ok1_0_0 ok1_0_1 ok1_0_2 g
      (fun x hx => hg x (by rwa [setOfGrid_gridOfPts aP0 hlt]))
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    push_cast at hb ⊢; nlinarith
  | 1 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    have hlt : ∀ p ∈ aP1, p < 25 := by decide
    have hlen : (pairsList aP1.length).length ≤ 45 := by decide
    have hrat : ((140 : ℝ) / 1000) ≤ ((7 : ℝ) / (50 : ℝ)) := by norm_num
    have hb := spHerm_of_slices3 aP1 7 50 32 8 aH1 aG1 hlen ok1_1_0 ok1_1_1 ok1_1_2 g
      (fun x hx => hg x (by rwa [setOfGrid_gridOfPts aP1 hlt]))
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    push_cast at hb ⊢; nlinarith
  | n + 2 => omega
private lemma shiftWits_sound (pts p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat))
    (hlt : ∀ p ∈ pts, p < 25)
    (hchk : checkShiftWits (gridOfPts pts) p1000 a4 ws = true)
    (ψ : F2 → ℂ)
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
    rcases e with ⟨k', lid, pack⟩
    rw [hfind] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨⟨hdet_nat, hlid⟩, hple⟩, hsub_g⟩
    have hdet := detNat_ne_zero _ _ _ _ hdet_nat
    rcases halfShifts2_spec ⟨k, hk⟩ with ⟨hdx, hdy, hu⟩
    rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
    have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
    have hsupp : ∀ x : F2, x ∉ shiftSet S (f2OfNat (getDNat halfShiftsNat k)) →
        gShift ψ (f2OfNat (getDNat halfShiftsNat k)) x = 0 := by
      intro x hx; unfold gShift
      simp only [shiftSet, S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
      by_cases hx0 : ψ x = 0
      · simp [hx0]
      · have hx1 : ψ (x + f2OfNat (getDNat halfShiftsNat k)) = 0 := by by_contra hne; exact hx hx0 hne
        simp [hx1]
    have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
      (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
      (setOfGrid (gridOfPts (l1Pts.getD lid []))) hsub ((getDNat l1P1000 lid : ℝ) / 1000)
      (l1_bound_of_idx lid hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
    rw [Aval_gShift] at hb
    have hleR : ((getDNat p1000 k : ℝ) / 1000) ≤ ((getDNat l1P1000 lid : ℝ) / 1000) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
    have hA2 : 0 ≤ autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
    nlinarith
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 13)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = getOrbGrid oid) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  unfold getOrbGrid at hG
  match oid with
  | 0 =>
    have hlt : ∀ p ∈ cP0, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 0) = gridOfPts cP0 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP0 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP0 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP0) cZ12 cZ12 cW0 = true := by decide
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1600 2316 16 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP0 cZ12 cZ12 cW0 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 1 =>
    have hlt : ∀ p ∈ cP1, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 1) = gridOfPts cP1 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP1 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP1 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP1) cZ12 cZ12 cW1 = true := by decide
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 6400 8625 24 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP1 cZ12 cZ12 cW1 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 2 =>
    have hlt : ∀ p ∈ cP2, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 2) = gridOfPts cP2 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP2 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP2 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP2) cZ12 cZ12 cW2 = true := by decide
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 600 787 20 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP2 cZ12 cZ12 cW2 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 3 =>
    have hlt : ∀ p ∈ cP3, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 3) = gridOfPts cP3 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP3 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP3 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP3) cZ12 cZ12 cW3 = true := by decide
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 6400 8369 24 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP3 cZ12 cZ12 cW3 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 4 =>
    have hlt : ∀ p ∈ cP4, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 4) = gridOfPts cP4 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP4 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP4 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP4) cZ12 cZ12 cW4 = true := by decide
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1600 2103 24 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP4 cZ12 cZ12 cW4 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 5 =>
    have hlt : ∀ p ∈ cP5, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 5) = gridOfPts cP5 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP5 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP5 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP5) cZ12 cZ12 cW5 = true := by decide
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 6400 8178 24 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP5 cZ12 cZ12 cW5 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 6 =>
    have hlt : ∀ p ∈ cP6, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 6) = gridOfPts cP6 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP6 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP6 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP6) cZ12 cZ12 cW6 = true := by decide
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 400 551 20 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP6 cZ12 cZ12 cW6 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 7 =>
    have hlt : ∀ p ∈ cP7, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 7) = gridOfPts cP7 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP7 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP7 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP7) cZ12 cZ12 cW7 = true := by decide
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 6400 9105 36 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP7 cZ12 cZ12 cW7 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 8 =>
    have hlt : ∀ p ∈ cP8, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 8) = gridOfPts cP8 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP8 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP8 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP8) cB8 cA8 cW8 = true := by decide
    refine sos105_sound_slices3 cP8 cB8 cA8 cSh8 cWK8 cBK8 cU8 12800 14972 48 cN8 okm_8 okc_8_0 okc_8_1 okc_8_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP8 cB8 cA8 cW8 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 9 =>
    have hlt : ∀ p ∈ cP9, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 9) = gridOfPts cP9 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP9 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP9 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP9) cZ12 cZ12 cW9 = true := by decide
    refine sos105_sound_slices3 cP9 cZ12 cZ12 cSh9 cWKz cBKz cU9 1200 1499 28 cN9 okm_9 okc_9_0 okc_9_1 okc_9_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP9 cZ12 cZ12 cW9 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 10 =>
    have hlt : ∀ p ∈ cP10, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 10) = gridOfPts cP10 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP10 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP10 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP10) cZ12 cZ12 cW10 = true := by decide
    refine sos105_sound_slices3 cP10 cZ12 cZ12 cSh10 cWKz cBKz cU10 600 876 18 cN10 okm_10 okc_10_0 okc_10_1 okc_10_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP10 cZ12 cZ12 cW10 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 11 =>
    have hlt : ∀ p ∈ cP11, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 11) = gridOfPts cP11 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP11 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP11 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP11) cZ12 cZ12 cW11 = true := by decide
    refine sos105_sound_slices3 cP11 cZ12 cZ12 cSh11 cWKz cBKz cU11 1600 1924 24 cN11 okm_11 okc_11_0 okc_11_1 okc_11_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP11 cZ12 cZ12 cW11 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | 12 =>
    have hlt : ∀ p ∈ cP12, p < 25 := by decide
    have hGeq : gridOfMask (getDNat par55Masks 12) = gridOfPts cP12 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP12 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP12 hlt] at hm
      exact hx hm
    have hsh_ok : checkShiftWits (gridOfPts cP12) cZ12 cZ12 cW12 = true := by decide
    refine sos105_sound_slices3 cP12 cZ12 cZ12 cSh12 cWKz cBKz cU12 1200 2099 16 cN12 okm_12 okc_12_0 okc_12_1 okc_12_2 ψ hψ hsupp ?_
    exact shiftWits_sound cP12 cZ12 cZ12 cW12 hlt hsh_ok ψ (by rwa [hGeq] at hG)
  | n + 13 => omega
private lemma gridFullDiff_ofSet (ψ : F2 → ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    gridFullDiff (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = true := by
  have h := filter_nonempty_of_hDiff ψ hDiff
  unfold gridFullDiff; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2⟩
private lemma runList_elim {α : Type} (f : α → List Nat → Option (List Nat))
    (l : List α) (ws ws' : List Nat) (h : runList f l ws = some ws') :
    ∀ x ∈ l, ∃ w1 w2, f x w1 = some w2 := by
  induction l generalizing ws with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    simp only [runList] at h
    cases ha : f a ws with
    | none => rw [ha] at h; cases h
    | some wmid =>
      rw [ha] at h; intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨ws, wmid, ha⟩
      · exact ih wmid h x hm
private lemma runPairs_elim (f : Nat → Nat → List Nat → Option (List Nat))
    (l : List Nat) (ws ws' : List Nat) (h : runPairs f l ws = some ws') :
    ∀ a b, l.Pairwise (· < ·) → a ∈ l → b ∈ l → a < b → ∃ w1 w2, f a b w1 = some w2 := by
  induction l generalizing ws with
  | nil => intro a _ _ ha; cases ha
  | cons x rest ih =>
    simp only [runPairs] at h
    cases h1 : runList (fun b => f x b) rest ws with
    | none => rw [h1] at h; cases h
    | some ws1 =>
      rw [h1] at h
      intro a b hpw ha hb hab
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact runList_elim (fun b => f a b) rest ws ws1 h1 b hb'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := hpw.1 a ha'; omega
        · exact ih ws1 h a b hpw.2 ha' hb' hab
private lemma purity_of_affImage_14 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hgoal : ∀ φ : F2 → ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
        4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      (49 / 625 : ℝ) ≤ purity φ) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv; let b' := -b * detInv; let c' := -c * detInv; let d' := a * detInv
  let tx' := -(a' * tx + b' * ty); let ty' := -(c' * tx + d' * ty)
  have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      dsimp only [a', b', c', d']; linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  let e := affEquiv a b c d tx ty hdet
  let φ : F2 → ℂ := fun y => ψ (e.symm y)
  have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a' b' c' d' tx' ty' hdet'
  have hφ_pur : purity φ = purity ψ := purity_comp_aff ψ a' b' c' d' tx' ty' hdet'
  have hφ_supp : (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
      affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) := by
    ext y; simp only [φ, affImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; change ψ (e.symm (e x)) ≠ 0; rw [e.symm_apply_apply]; exact hx
  have hφ_14 : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 := by
    rw [hφ_supp, card_affImage a b c d tx ty hdet, h14]
  have hφ_diff : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0 :=
    full_diff_comp_aff ψ a' b' c' d' tx' ty' hdet' hDiff
  have hφ_no2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card := by
    intro la lb hab
    rcases normalize_dir la lb hab with ⟨s, hs, hmem⟩
    rcases line_pullback a b c d tx ty hdet (s * la, s * lb) hmem with ⟨d0, hd0, σ, hlc⟩
    have hd0_nz : d0.1 ≠ 0 ∨ d0.2 ≠ 0 := dirListF2_ne_zero d0 hd0
    have h4 := hNo2 d0.1 d0.2 hd0_nz
    have hcard_eq :
        (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card =
        (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) d0.1 d0.2 r).card := by
      refine Finset.card_bij (fun r _ => σ (s * r)) (fun r hr => ?_)
        (fun r1 _ r2 _ h => mul_left_cancel₀ hs (σ.injective h))
        (fun r hr => ⟨s⁻¹ * σ.symm r, ?_, by rw [mul_inv_cancel_left₀ hs, σ.apply_symm_apply]⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← hlc _ (s * r), ← hφ_supp, lineCount_scale _ s la lb r hs]; exact hr
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← lineCount_scale _ s la lb (s⁻¹ * σ.symm r) hs, mul_inv_cancel_left₀ hs,
          hφ_supp, hlc, σ.apply_symm_apply]; exact hr
    omega
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2
private lemma orbPop_eq_14 : ∀ oid : Fin 13, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridH (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (w1 w2 : List Nat)
    (hstep : stepGridH (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true]; exact ⟨gridNoTwoEmpty_ofSet S hNo2, gridFullDiff_ofSet ψ hDiff⟩
  unfold stepGridH at hstep; rw [if_pos hcond] at hstep
  cases w1 with
  | nil => simp at hstep
  | cons w rest =>
    dsimp only at hstep; split_ifs at hstep with hok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hdet_nat, hoid⟩, hsub_g⟩
    let aN := w / 16 % 5; let bN := w / 16 / 5 % 5
    let cN := w / 16 / 5 / 5 % 5; let dN := w / 16 / 5 / 5 / 5 % 5
    let txN := w / 16 / 5 / 5 / 5 / 5 % 5; let tyN := w / 16 / 5 / 5 / 5 / 5 / 5
    have hdet : (aN : ZMod 5) * (dN : ZMod 5) - (bN : ZMod 5) * (cN : ZMod 5) ≠ 0 :=
      detNat_ne_zero aN bN cN dN hdet_nat
    have hsub := gridAffSubset_spec aN bN cN dN txN tyN S (getOrbGrid (w % 16)) hsub_g
    have hpop14 : gridPop (getOrbGrid (w % 16)) = 14 := orbPop_eq_14 ⟨w % 16, hoid⟩
    have hcard_eq : (affImage (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
        (txN : ZMod 5) (tyN : ZMod 5) S).card =
        (setOfGrid (getOrbGrid (w % 16))).card := by
      rw [card_affImage _ _ _ _ _ _ hdet, card_setOfGrid, h14, hpop14]
    have hEq : affImage (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
        (txN : ZMod 5) (tyN : ZMod 5) S = setOfGrid (getOrbGrid (w % 16)) :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    refine purity_of_affImage_14 ψ hψ (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
      (txN : ZMod 5) (tyN : ZMod 5) hdet h14 hDiff hNo2 ?_
    intro φ hφ hSφ _ _ _
    have hGφ : gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0) = getOrbGrid (w % 16) := by
      rw [hSφ, show (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = S from rfl, hEq, gridOfSet_setOfGrid]
    exact purity_of_orb_idx (w % 16) hoid φ hφ hGφ
private lemma hNo2_conv (ψ : F2 → ℂ)
    (hNo2 : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) :
    ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card := by
  intro la lb hab
  have heq : (Finset.univ.filter fun r : ZMod 5 =>
      0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r) =
      (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = r) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineCount, Finset.card_pos]
    constructor
    · rintro ⟨x, hx⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by simp [hx]⟩
  rw [heq]; exact hNo2 la lb hab
private lemma lineCount_filter_eq (ψ : F2 → ℂ) (a b r : ZMod 5) :
    lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) a b r =
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card := by
  unfold lineCount; congr 1; ext x; simp [Finset.mem_filter]
private lemma rowPop_eq_5_iff (r : Row5) : rowPop r = 5 ↔ r = rowFull := by revert r; decide
private def setBaseA : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 ∨ x 0 = 1 ∨ (x 0 = 2 ∧ x 1 = 0) ∨ (x 0 = 3 ∧ x 1 = 0)
private def setBaseB : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 ∨ x 0 = 1 ∨ (x 0 = 2 ∧ x 1 = 0) ∨ (x 0 = 4 ∧ x 1 = 0)
private lemma gridOfSet_setBaseA : gridOfSet setBaseA = basePar55A := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseA ↔ (a = 0 ∨ a = 1 ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 0)) := fun a b => by
    simp [setBaseA, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet basePar55A rowFull row0 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma gridOfSet_setBaseB : gridOfSet setBaseB = basePar55B := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseB ↔ (a = 0 ∨ a = 1 ∨ (a = 2 ∧ b = 0) ∨ (a = 4 ∧ b = 0)) := fun a b => by
    simp [setBaseB, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet basePar55B rowFull row0 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseA : setBaseA.card = 12 := by decide
private lemma card_setBaseB : setBaseB.card = 12 := by decide
private lemma gridOfSet_eq_base_plus_2 (S B : Finset F2) (hsub : B ⊆ S) (hS14 : S.card = 14) (hB12 : B.card = 12) :
    ∃ a b : Nat, a < b ∧ a < 25 ∧ b < 25 ∧ f2OfNat a ∈ S \ B ∧ f2OfNat b ∈ S \ B ∧
      gridOfSet S = gridSet (gridSet (gridOfSet B) a) b := by
  have hcard2 : (S \ B).card = 2 := by rw [Finset.card_sdiff_of_subset hsub, hS14, hB12]
  rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, hdiff⟩
  let nx := natOfF2 x; let ny := natOfF2 y
  have hnx : nx < 25 := natOfF2_lt x
  have hny : ny < 25 := natOfF2_lt y
  have hne : nx ≠ ny := fun h => hxy (natOfF2_inj h)
  have hSeq : S = insert x (insert y B) := by
    ext z
    have hmem : z ∈ S \ B ↔ z = x ∨ z = y := by rw [hdiff]; simp
    simp only [Finset.mem_sdiff] at hmem
    simp only [Finset.mem_insert]
    by_cases hzB : z ∈ B
    · exact ⟨fun _ => Or.inr (Or.inr hzB), fun _ => hsub hzB⟩
    · constructor
      · intro hzS; rcases hmem.mp ⟨hzS, hzB⟩ with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | hzB')
        · exact (hmem.mpr (Or.inl rfl)).1
        · exact (hmem.mpr (Or.inr rfl)).1
        · exact absurd hzB' hzB
  have hxSB : x ∈ S \ B := by rw [hdiff]; simp
  have hySB : y ∈ S \ B := by rw [hdiff]; simp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨nx, ny, hlt, hnx, hny, by rwa [f2OfNat_natOfF2], by rwa [f2OfNat_natOfF2], ?_⟩
    rw [gridSet_ofSet B nx hnx, gridSet_ofSet _ ny hny, f2OfNat_natOfF2, f2OfNat_natOfF2]
    congr 1; rw [hSeq]; ext z; simp only [Finset.mem_insert]; exact or_left_comm
  · refine ⟨ny, nx, hgt, hny, hnx, by rwa [f2OfNat_natOfF2], by rwa [f2OfNat_natOfF2], ?_⟩
    rw [gridSet_ofSet B ny hny, gridSet_ofSet _ nx hnx, f2OfNat_natOfF2, f2OfNat_natOfF2, hSeq]
private lemma mem_poolA_of_not_baseA (n : Nat) (hn : n < 25) (hnot : f2OfNat n ∉ setBaseA) : n ∈ poolA := by
  have h : ∀ i : Fin 25, f2OfNat i.val ∉ setBaseA → i.val ∈ poolA := by decide
  exact h ⟨n, hn⟩ hnot
private lemma mem_poolB_of_not_baseB (n : Nat) (hn : n < 25) (hnot : f2OfNat n ∉ setBaseB)
    (hno3 : (f2OfNat n) 0 ≠ 3) : n ∈ poolB := by
  have h : ∀ i : Fin 25, f2OfNat i.val ∉ setBaseB → (f2OfNat i.val) 0 ≠ 3 → i.val ∈ poolB := by decide
  exact h ⟨n, hn⟩ hnot hno3
private lemma solution_aux_row2_nonempty (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hr0 : ∀ y : ZMod 5, pair 0 y ∈ Finset.univ.filter fun x : F2 => ψ x ≠ 0)
    (hr1 : ∀ y : ZMod 5, pair 1 y ∈ Finset.univ.filter fun x : F2 => ψ x ≠ 0)
    (hy2 : ∃ y2 : ZMod 5, pair 2 y2 ∈ Finset.univ.filter fun x : F2 => ψ x ≠ 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  classical
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases hy2 with ⟨y2, hy2_mem⟩
  by_cases h3 : ∃ y3 : ZMod 5, pair 3 y3 ∈ S
  · rcases h3 with ⟨y3, hy3_mem⟩
    let sh : ZMod 5 := y2 - y3
    let ty : ZMod 5 := 2 * y3 - 3 * y2
    have hdet : (1 : ZMod 5) * 1 - 0 * sh ≠ 0 := by simp; decide
    refine purity_of_affImage_14 ψ hψ 1 0 sh 1 0 ty hdet h14 hDiff hNo2 ?_
    intro φ hφ hSφ h14φ hDiffφ hNo2φ
    let Sφ := Finset.univ.filter fun x : F2 => φ x ≠ 0
    have hBsub : setBaseA ⊆ Sφ := by
      intro x hx
      simp only [setBaseA, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      dsimp only [Sφ]; rw [hSφ]; simp only [affImage, Finset.mem_image]
      rcases hx with h0 | h1 | ⟨h20, h21⟩ | ⟨h30, h31⟩
      · refine ⟨pair 0 (x 1 - ty), hr0 _, ?_⟩
        funext i; fin_cases i
        · change 1 * 0 + 0 * _ + 0 = x 0; rw [h0]; ring
        · change sh * 0 + 1 * (x 1 - ty) + ty = x 1; ring
      · refine ⟨pair 1 (x 1 - sh - ty), hr1 _, ?_⟩
        funext i; fin_cases i
        · change 1 * 1 + 0 * _ + 0 = x 0; rw [h1]; ring
        · change sh * 1 + 1 * (x 1 - sh - ty) + ty = x 1; ring
      · refine ⟨pair 2 y2, hy2_mem, ?_⟩
        funext i; fin_cases i
        · change 1 * 2 + 0 * y2 + 0 = x 0; rw [h20]; ring
        · change sh * 2 + 1 * y2 + ty = x 1; rw [h21]; dsimp only [sh, ty]; ring
      · refine ⟨pair 3 y3, hy3_mem, ?_⟩
        funext i; fin_cases i
        · change 1 * 3 + 0 * y3 + 0 = x 0; rw [h30]; ring
        · change sh * 3 + 1 * y3 + ty = x 1; rw [h31]; dsimp only [sh, ty]; ring
    rcases gridOfSet_eq_base_plus_2 Sφ setBaseA hBsub h14φ card_setBaseA with
      ⟨a, b, hab, ha25, hb25, haSB, hbSB, hGeq⟩
    rw [gridOfSet_setBaseA] at hGeq
    have haA : a ∈ poolA := mem_poolA_of_not_baseA a ha25 (Finset.mem_sdiff.mp haSB).2
    have hbA : b ∈ poolA := mem_poolA_of_not_baseA b hb25 (Finset.mem_sdiff.mp hbSB).2
    have hchk := ok_CaseA; unfold checkCaseA at hchk
    rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
    rcases runPairs_elim _ poolA witsA ws' hsome a b (by decide) haA hbA hab with ⟨w1, w2, hstep⟩
    rw [← hGeq] at hstep
    exact purity_of_stepGridH φ hφ h14φ hDiffφ hNo2φ w1 w2 hstep
  · push Not at h3
    have h4_ex : ∃ y4 : ZMod 5, pair 4 y4 ∈ S := by
      have h4 := hNo2 1 0 (Or.inl (by decide))
      have h3_zero : lineCount S 1 0 3 = 0 := by
        unfold lineCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hrow
        have hx0 : x 0 = 3 := by linear_combination hrow
        exact h3 (x 1) (by rwa [← hx0, pair_eta])
      have h4_pos : 0 < lineCount S 1 0 4 := by
        by_contra hnot
        have h4z : lineCount S 1 0 4 = 0 := by omega
        have hsub3 : (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 0 r) ⊆ ({0, 1, 2} : Finset (ZMod 5)) := by
          intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hall : ∀ v : ZMod 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
          rcases hall r with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · omega
          · omega
        have hc3 : ({0, 1, 2} : Finset (ZMod 5)).card = 3 := by decide
        have hle := (Finset.card_le_card hsub3).trans_eq hc3
        dsimp only [S] at hle; omega
      unfold lineCount at h4_pos
      rcases Finset.card_pos.mp h4_pos with ⟨x, hx⟩
      simp only [Finset.mem_filter] at hx
      have hx0 : x 0 = 4 := by linear_combination hx.2
      exact ⟨x 1, by rw [← hx0, pair_eta]; exact hx.1⟩
    rcases h4_ex with ⟨y4, hy4_mem⟩
    let sh : ZMod 5 := 3 * (y2 - y4)
    let ty : ZMod 5 := y4 - 2 * y2
    have hdet : (1 : ZMod 5) * 1 - 0 * sh ≠ 0 := by simp; decide
    refine purity_of_affImage_14 ψ hψ 1 0 sh 1 0 ty hdet h14 hDiff hNo2 ?_
    intro φ hφ hSφ h14φ hDiffφ hNo2φ
    let Sφ := Finset.univ.filter fun x : F2 => φ x ≠ 0
    have hBsub : setBaseB ⊆ Sφ := by
      intro x hx
      simp only [setBaseB, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      dsimp only [Sφ]; rw [hSφ]; simp only [affImage, Finset.mem_image]
      rcases hx with h0 | h1 | ⟨h20, h21⟩ | ⟨h40, h41⟩
      · refine ⟨pair 0 (x 1 - ty), hr0 _, ?_⟩
        funext i; fin_cases i
        · change 1 * 0 + 0 * _ + 0 = x 0; rw [h0]; ring
        · change sh * 0 + 1 * (x 1 - ty) + ty = x 1; ring
      · refine ⟨pair 1 (x 1 - sh - ty), hr1 _, ?_⟩
        funext i; fin_cases i
        · change 1 * 1 + 0 * _ + 0 = x 0; rw [h1]; ring
        · change sh * 1 + 1 * (x 1 - sh - ty) + ty = x 1; ring
      · refine ⟨pair 2 y2, hy2_mem, ?_⟩
        funext i; fin_cases i
        · change 1 * 2 + 0 * y2 + 0 = x 0; rw [h20]; ring
        · change sh * 2 + 1 * y2 + ty = x 1; rw [h21]; dsimp only [sh, ty]
          have h5 : (5 : ZMod 5) = 0 := by decide
          linear_combination (y2 - y4) * h5
      · refine ⟨pair 4 y4, hy4_mem, ?_⟩
        funext i; fin_cases i
        · change 1 * 4 + 0 * y4 + 0 = x 0; rw [h40]; ring
        · change sh * 4 + 1 * y4 + ty = x 1; rw [h41]; dsimp only [sh, ty]
          have h5 : (5 : ZMod 5) = 0 := by decide
          linear_combination 2 * (y2 - y4) * h5
    have hno3φ : ∀ x ∈ Sφ, x 0 ≠ 3 := by
      intro x hx hx0
      dsimp only [Sφ] at hx; rw [hSφ] at hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      have hz0 : z 0 = 3 := by change 1 * z 0 + 0 * z 1 + 0 = 3 at hx0; linear_combination hx0
      exact h3 (z 1) (by rwa [← hz0, pair_eta])
    rcases gridOfSet_eq_base_plus_2 Sφ setBaseB hBsub h14φ card_setBaseB with
      ⟨a, b, hab, ha25, hb25, haSB, hbSB, hGeq⟩
    rw [gridOfSet_setBaseB] at hGeq
    have haB : a ∈ poolB := mem_poolB_of_not_baseB a ha25 (Finset.mem_sdiff.mp haSB).2 (hno3φ _ (Finset.mem_sdiff.mp haSB).1)
    have hbB : b ∈ poolB := mem_poolB_of_not_baseB b hb25 (Finset.mem_sdiff.mp hbSB).2 (hno3φ _ (Finset.mem_sdiff.mp hbSB).1)
    have hchk := ok_CaseB; unfold checkCaseB at hchk
    rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
    rcases runPairs_elim _ poolB witsB ws' hsome a b (by decide) haB hbB hab with ⟨w1, w2, hstep⟩
    rw [← hGeq] at hstep
    exact purity_of_stepGridH φ hφ h14φ hDiffφ hNo2φ w1 w2 hstep
private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw ⟨a, b, r0, r1, hab, hr10, hc0, hc1⟩
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rw [← lineCount_filter_eq] at hc0 hc1
  rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
  let s : ZMod 5 := (r1 - r0)⁻¹
  have hs : s ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hr10)
  have hdet1 : (s * a) * ld - (s * b) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * a) * ld - (s * b) * lc = s * (a * ld - b * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_14 ψ hψ (s * a) (s * b) lc ld (-s * r0) 0 hdet1 h14 hDiff hNo2 ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r0)) = lineCount S0 a b r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 a b lc ld r0 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 5 := by
    have := hrow_map r0; rw [sub_self, mul_zero] at this; exact this.trans hc0
  have h1_c1 : lineCount S1 1 0 1 = 5 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map r1
    rw [show s * (r1 - r0) = 1 from inv_mul_cancel₀ (sub_ne_zero.mpr hr10)] at this
    exact this.trans hc1
  have h1_r0 : ∀ y : ZMod 5, pair 0 y ∈ S1 := by
    have hr := (rowPop_eq_5_iff (rowOfSet S1 0)).mp (by rw [← lineCount_row]; exact h1_c0)
    intro y; have hy : rowGet (rowOfSet S1 0) y.val = true := by rw [hr]; fin_cases y <;> rfl
    rw [rowGet_rowOfSet S1 0 y.val (ZMod.val_lt y), ZMod.natCast_zmod_val, decide_eq_true_eq] at hy; exact hy
  have h1_r1 : ∀ y : ZMod 5, pair 1 y ∈ S1 := by
    have hr := (rowPop_eq_5_iff (rowOfSet S1 1)).mp (by rw [← lineCount_row]; exact h1_c1)
    intro y; have hy : rowGet (rowOfSet S1 1) y.val = true := by rw [hr]; fin_cases y <;> rfl
    rw [rowGet_rowOfSet S1 1 y.val (ZMod.val_lt y), ZMod.natCast_zmod_val, decide_eq_true_eq] at hy; exact hy
  by_cases h2_ex : ∃ y2 : ZMod 5, pair 2 y2 ∈ S1
  · exact solution_aux_row2_nonempty ψ1 hψ1 h14_1 hDiff1 hNo2_1 h1_r0 h1_r1 h2_ex
  · push Not at h2_ex
    have h4_ex : ∃ y4 : ZMod 5, pair 4 y4 ∈ S1 := by
      have h4 := hNo2_1 1 0 (Or.inl (by decide))
      have h2_zero : lineCount S1 1 0 2 = 0 := by
        unfold lineCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hrow
        have hx0 : x 0 = 2 := by linear_combination hrow
        exact h2_ex (x 1) (by rwa [← hx0, pair_eta])
      have h4_pos : 0 < lineCount S1 1 0 4 := by
        by_contra hnot
        have h4z : lineCount S1 1 0 4 = 0 := by omega
        have hsub3 : (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S1 1 0 r) ⊆ ({0, 1, 3} : Finset (ZMod 5)) := by
          intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hall : ∀ v : ZMod 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
          rcases hall r with rfl | rfl | rfl | rfl | rfl <;> [simp; simp; omega; simp; omega]
        have hc3 : ({0, 1, 3} : Finset (ZMod 5)).card = 3 := by decide
        have hle := (Finset.card_le_card hsub3).trans_eq hc3
        dsimp only [S1] at hle; omega
      unfold lineCount at h4_pos
      rcases Finset.card_pos.mp h4_pos with ⟨x, hx⟩
      simp only [Finset.mem_filter] at hx
      have hx0 : x 0 = 4 := by linear_combination hx.2
      exact ⟨x 1, by rw [← hx0, pair_eta]; exact hx.1⟩
    rcases h4_ex with ⟨y4, hy4_mem⟩
    have hdet2 : (-1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
    refine purity_of_affImage_14 ψ1 hψ1 (-1) 0 0 1 1 0 hdet2 h14_1 hDiff1 hNo2_1 ?_
    intro ψ2 hψ2 hS2_eq h14_2 hDiff2 hNo2_2
    let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
    have h2_r0 : ∀ y : ZMod 5, pair 0 y ∈ S2 := fun y => by
      dsimp only [S2]; rw [hS2_eq]; simp only [affImage, Finset.mem_image]
      refine ⟨pair 1 y, h1_r1 y, ?_⟩; funext i; fin_cases i <;> [change (-1 : ZMod 5) * 1 + 0 * y + 1 = 0; change (0 : ZMod 5) * 1 + 1 * y + 0 = y] <;> ring
    have h2_r1 : ∀ y : ZMod 5, pair 1 y ∈ S2 := fun y => by
      dsimp only [S2]; rw [hS2_eq]; simp only [affImage, Finset.mem_image]
      refine ⟨pair 0 y, h1_r0 y, ?_⟩; funext i; fin_cases i <;> [change (-1 : ZMod 5) * 0 + 0 * y + 1 = 1; change (0 : ZMod 5) * 0 + 1 * y + 0 = y] <;> ring
    have h2_y2 : ∃ y2 : ZMod 5, pair 2 y2 ∈ S2 := by
      refine ⟨y4, ?_⟩; dsimp only [S2]; rw [hS2_eq]; simp only [affImage, Finset.mem_image]
      refine ⟨pair 4 y4, hy4_mem, ?_⟩; funext i; fin_cases i
      · change (-1 : ZMod 5) * 4 + 0 * y4 + 1 = 2; rw [zero_mul, add_zero]; decide
      · change (0 : ZMod 5) * 4 + 1 * y4 + 0 = y4; ring
    exact solution_aux_row2_nonempty ψ2 hψ2 h14_2 hDiff2 hNo2_2 h2_r0 h2_r1 h2_y2
end Support14Par55Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Support14Par55Proof.solution_aux
