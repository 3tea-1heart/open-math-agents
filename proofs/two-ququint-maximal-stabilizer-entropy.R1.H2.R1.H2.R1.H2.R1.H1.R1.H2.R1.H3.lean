import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
namespace Support14H1L2S3Proof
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
private def max5 (c : Counts5) : Nat := max c.1 (max c.2.1 (max c.2.2.1 (max c.2.2.2.1 c.2.2.2.2)))
private def nz5 (c : Counts5) : Nat := pop5 (c.1 > 0) (c.2.1 > 0) (c.2.2.1 > 0) (c.2.2.2.1 > 0) (c.2.2.2.2 > 0)
private def cntEq5 (k : Nat) (c : Counts5) : Nat :=
  pop5 (c.1 == k) (c.2.1 == k) (c.2.2.1 == k) (c.2.2.2.1 == k) (c.2.2.2.2 == k)
private def gridMaxLine (G : Grid5) : Nat :=
  max (max5 (dirCounts G 0)) (max (max5 (dirCounts G 1)) (max (max5 (dirCounts G 2))
    (max (max5 (dirCounts G 3)) (max (max5 (dirCounts G 4)) (max5 (dirCounts G 5))))))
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
private def rowRef3 (r : Row5) : Row5 := (r.2.2.2.1, r.2.2.1, r.2.1, r.1, r.2.2.2.2)
private def gridRef3 (G : Grid5) : Grid5 :=
  (rowRef3 G.1, rowRef3 G.2.1, rowRef3 G.2.2.1, rowRef3 G.2.2.2.1, rowRef3 G.2.2.2.2)
private def rowCmp (a b : Row5) : Ordering :=
  compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2.1 b.2.2.1)
    |>.then (compare a.2.2.2.1 b.2.2.2.1) |>.then (compare a.2.2.2.2 b.2.2.2.2)
private def gridLe (A B : Grid5) : Bool :=
  (rowCmp A.1 B.1 |>.then (rowCmp A.2.1 B.2.1) |>.then (rowCmp A.2.2.1 B.2.2.1)
    |>.then (rowCmp A.2.2.2.1 B.2.2.2.1) |>.then (rowCmp A.2.2.2.2 B.2.2.2.2)) != Ordering.gt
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
private def row0123 : Row5 := (true, true, true, true, false)
private def baseC1 : Grid5 := (row0123, row0123, rowEmpty, rowEmpty, rowEmpty)
private def gridOfPts (pts : List Nat) : Grid5 := pts.foldl gridSet gridEmpty
private def runRange (f : Nat → List Nat → Option (List Nat)) : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, ws => some ws
  | i, k + 1, ws => match f i ws with | none => none | some ws' => runRange f (i + 1) k ws'
private def rowOfMask (m : Nat) : Row5 :=
  (m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1, m / 16 % 2 == 1)
private def gridOfMask (m : Nat) : Grid5 :=
  (rowOfMask m, rowOfMask (m / 32), rowOfMask (m / 1024), rowOfMask (m / 32768), rowOfMask (m / 1048576))
private def halfShifts2 : List (Nat × Nat) :=
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)]
private def gridMaxC4 (G : Grid5) : Nat :=
  max (cntEq5 4 (dirCounts G 0)) (max (cntEq5 4 (dirCounts G 1))
    (max (cntEq5 4 (dirCounts G 2)) (max (cntEq5 4 (dirCounts G 3))
      (max (cntEq5 4 (dirCounts G 4)) (cntEq5 4 (dirCounts G 5))))))
private def gridNd2 (G : Grid5) : Nat :=
  (if 2 ≤ cntEq5 4 (dirCounts G 0) then 1 else 0) +
  (if 2 ≤ cntEq5 4 (dirCounts G 1) then 1 else 0) +
  (if 2 ≤ cntEq5 4 (dirCounts G 2) then 1 else 0) +
  (if 2 ≤ cntEq5 4 (dirCounts G 3) then 1 else 0) +
  (if 2 ≤ cntEq5 4 (dirCounts G 4) then 1 else 0) +
  (if 2 ≤ cntEq5 4 (dirCounts G 5) then 1 else 0)
private def gridHasEmp (G : Grid5) : Bool :=
  cntEq5 0 (dirCounts G 0) > 0 || cntEq5 0 (dirCounts G 1) > 0 ||
  cntEq5 0 (dirCounts G 2) > 0 || cntEq5 0 (dirCounts G 3) > 0 ||
  cntEq5 0 (dirCounts G 4) > 0 || cntEq5 0 (dirCounts G 5) > 0
private def gridClassifyH1 (G : Grid5) : Nat :=
  if 3 ≤ gridMaxC4 G then 1
  else if gridNd2 G ≤ 2 then 2
  else if gridHasEmp G then 3
  else 4
private def gridSumSq (G : Grid5) : Nat :=
  2 * (halfShifts2.map fun hs => (gridPop (gridShiftAnd G hs.1 hs.2)) ^ 2).sum
private abbrev LNR := List (Nat × List Nat)
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,4,6,7,8,9,10,11,13,15,16,17]
private def cSh0 : List (List Nat) := [[11,0,1,0,3,4,5,6,7,8,10,7,11,10],[0,11,0,1,2,3,4,5,11,7,9,8,7,11],[1,0,11,1,6,2,3,4,10,11,8,9,8,7],[0,1,1,11,4,5,6,2,8,9,11,11,10,9],[3,2,6,4,11,0,1,1,6,2,4,11,7,8],[4,3,2,5,0,11,0,1,5,6,3,10,11,7],[5,4,3,6,1,0,11,0,4,5,2,9,10,11],[6,5,4,2,1,1,0,11,3,4,6,8,9,10],[7,11,10,8,6,5,4,3,11,0,1,2,3,4],[8,7,11,9,2,6,5,4,0,11,1,6,2,3],[10,9,8,11,4,3,2,6,1,1,11,4,5,6],[7,8,9,11,11,10,9,8,2,6,4,11,0,1],[11,7,8,10,7,11,10,9,3,2,5,0,11,0],[10,11,7,9,8,7,11,10,4,3,6,1,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(2,11,13,20000),(2,11,13,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(2,11,13,20000),(2,11,13,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(6,10,12,20000)],[(3,5,7,20000),(3,5,7,20000),(4,9,12,20000),(4,9,12,20000),(6,10,11,20000),(6,10,11,20000),(3,5,7,20000),(3,5,7,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(4,9,12,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(6,10,11,20000)],[(5,6,10,20000),(5,8,11,20000),(5,8,11,20000),(5,6,10,20000),(5,6,10,20000),(6,8,12,20000),(6,8,12,20000),(5,6,10,20000),(3,8,12,20000),(3,8,12,20000),(5,8,11,20000),(6,8,12,20000),(3,8,12,20000),(3,8,12,20000),(5,8,11,20000),(6,8,12,20000)],[(7,8,11,20000),(7,9,12,20000),(7,9,12,20000),(7,8,11,20000),(5,6,9,20000),(5,10,12,20000),(5,10,12,20000),(5,6,9,20000),(5,6,9,20000),(6,9,11,20000),(6,9,11,20000),(5,6,9,20000),(7,8,11,20000),(7,8,11,20000),(7,9,12,20000),(6,9,11,20000),(7,12,13,20000),(7,12,13,20000),(7,9,12,20000),(6,9,11,20000),(7,12,13,20000),(7,12,13,20000),(5,10,12,20000),(5,10,12,20000)],[],[],[(7,11,12,20000),(7,11,12,20000),(9,10,12,20000),(9,10,12,20000),(9,10,12,20000),(9,10,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(66251,[3215,2164,2919,2871,2283,2204,1927,2288,2170,2788,2929,2324,2388,2872,3133,2611,1869,3033,2716,2989,2228,2673,2330,2723,2412,2192]),(70125,[1508,3479,2455,2351,2640,2947,1572,3989,1854,2530,2876,2007,4240,3235,2920,4040,3620,2595,3857,1616,2384,3700,1922,2366,1523,1899]),(63859,[3270,2454,2450,1148,3049,2750,3480,1456,1881,4646,1277,2828,3664,1563,2231,3037,2793,1977,2929,2524,1361,856,2875,2659,2163,2538]),(70244,[2079,2807,2299,2017,3044,3394,784,3712,2373,2089,2879,2881,3777,3036,2948,3796,4628,3478,3713,1640,1891,2809,2254,2459,1602,1855]),(69406,[2613,1638,2521,2921,3602,3629,4219,4218,2849,2098,2836,3301,1910,2959,3682,1453,2539,2723,1712,2660,2274,2664,3786,1918,2017,664]),(77408,[2782,2421,2877,1671,3371,1329,2891,1964,2790,3689,3865,3330,4400,2646,2440,1381,3287,3567,2167,3349,3745,4069,3571,3511,3702,2593]),(63461,[976,3321,3261,2298,3210,2414,2152,2897,2248,1088,1687,2003,3050,3295,2811,2598,2019,2499,917,2388,2707,1265,1853,4012,4380,2112]),(61559,[1145,1092,1619,2922,3323,2677,1327,2485,2983,2345,2477,2539,2067,983,2226,3028,1454,1452,2674,2512,2865,3185,3663,2599,2023,3894]),(76389,[3167,2358,2750,2130,1865,3866,2271,3535,3192,4001,3369,3814,1653,4316,1887,4137,2172,2335,2730,2588,4073,1940,2509,2978,3899,2854]),(68249,[2136,4237,1152,3994,2808,2751,2773,1774,1968,3772,3194,2072,1134,3389,2852,2248,3076,3333,1555,1668,3390,2888,2380,2104,1627,3974]),(77084,[3850,2810,2748,4112,2760,4184,3152,2622,3505,2107,3372,1656,3517,3635,1999,1869,3115,2072,3288,3620,1158,2129,3143,3889,2702,4070]),(77446,[2921,1862,2986,2758,1188,3160,2890,3546,3382,3833,2887,4314,2108,4018,3685,3833,2432,1399,3072,2519,4261,1800,2377,3470,3242,3503]),(71794,[2965,3462,3850,3281,3056,1759,3080,3911,3047,3590,1895,1808,1059,906,2805,2297,3170,3225,3729,1673,1955,3361,2843,2198,4572,2297]),(68626,[3209,2132,1705,4243,1586,3465,3261,2858,3143,2087,2809,354,4121,3629,901,1304,2660,1904,3850,3095,2263,2166,2702,2613,3424,3142])]
private def n0_1 : LNR := [(63580,[2602,2262,2984,2650,1963,2517,1976,1914,2182,2624,3081,2840,2427,2790,2647,2423,2287,2268,2183,2596,1881,2826,2125,2629,2702,2201]),(73099,[1982,2759,2802,2999,2212,2545,993,4368,1724,2424,2620,2661,4550,2582,3844,3798,4468,3213,3270,2224,1927,3256,2807,2386,1965,2720]),(63381,[3593,3370,2674,726,2066,2459,3132,2384,1885,3787,1412,2113,3179,1739,2867,1915,3012,1536,2692,2472,2770,856,3275,3872,1679,1916]),(70933,[4609,2577,2925,2345,2353,2530,2647,1803,4270,1848,771,2591,3173,3750,2606,3372,2324,2662,2389,2727,3136,4098,2657,2208,2085,2477]),(67059,[2708,1610,2240,2360,3386,2170,3857,4689,2145,2085,2750,2472,1590,3623,3499,1455,2609,2224,2216,3704,2164,3039,3142,1539,2166,1617]),(72817,[2185,1928,2094,1682,2911,1099,3414,1875,2652,3250,3345,3659,4078,2426,1829,1659,3726,3885,1996,3293,3509,3813,2926,3190,3597,2796]),(66404,[1344,3325,2787,2631,3253,2997,1932,2781,2767,1614,1254,1974,3475,3171,3265,2728,1761,3491,757,3125,2903,1077,2402,2440,4262,2888]),(70485,[1936,3324,4369,2392,2405,1669,3340,2532,3624,3433,2277,2150,1278,1756,2554,3061,2927,3712,3972,2034,1474,2780,3010,1748,4048,2680]),(73712,[2755,2068,1899,2444,1580,2856,2721,3907,3769,3917,3472,4282,2112,3503,2498,4458,2399,1720,2358,2365,3702,1340,2136,2830,3532,3089]),(69751,[3914,3516,3449,3221,3090,1699,2693,3024,1587,1006,3377,3899,2827,2050,2167,2101,1667,2499,4082,2585,4027,2008,1646,1783,2629,3205]),(68654,[2962,3876,1613,3939,2998,2046,3064,2065,1806,3398,2917,1682,1030,2885,3138,2379,3194,3180,1441,1062,3217,3152,2288,3470,1866,3986]),(69758,[2929,1871,1481,2535,1324,3396,1986,3814,3773,3420,3259,2846,1456,3231,1886,3507,3081,2283,2881,2630,4677,1666,1832,3037,3491,1466]),(71656,[1676,4184,4601,2793,2338,2057,3010,2711,3399,3071,2373,2555,891,2322,1511,3472,3344,3078,3268,2805,1534,2812,3834,1923,3372,2722])]
private def n0_2 : LNR := [(66643,[2703,2377,3340,2869,2597,2476,2369,2510,2618,2801,2684,2693,2602,2496,2990,1895,2477,2337,2675,2656,2701,2790,1488,3237,2227,2035]),(61856,[2489,2923,2966,905,2521,2231,3782,1751,1098,4029,1801,1658,2877,2109,1646,3501,2879,864,2922,2886,2472,1176,2712,2818,1848,2992]),(60783,[1583,1482,1220,1399,3454,2494,321,2240,3681,1969,2816,2327,1488,1995,2833,2284,1485,2136,3598,2823,3052,2655,3244,2637,1631,3936]),(69469,[4303,3227,2178,2385,2620,2837,3252,2091,5007,1544,1830,1565,3258,2250,3258,3804,2529,1403,1561,2152,3040,4348,2321,1936,2327,2443]),(67804,[3088,1224,2221,2755,3388,2727,4365,4389,1674,2014,2531,2244,1402,3600,3738,1429,3102,2220,1763,3749,2369,2891,3805,1396,2155,1565]),(77378,[2530,1741,2872,2296,3590,1665,3450,1265,2566,2685,3821,3120,4329,2953,2752,2299,3405,3597,3036,2381,4550,3094,3950,3602,3564,2265]),(74599,[3616,2458,2580,3410,2336,3850,3455,2917,3417,1748,3710,1499,3639,3185,1558,2117,2565,3198,3382,3152,840,1997,2599,4455,2644,4272]),(71238,[2947,2770,4145,3417,3216,1062,2459,2819,3406,3279,2638,2096,1008,2134,1926,3361,3098,3930,4034,2077,1588,2613,3576,2317,3888,1434]),(65498,[1763,4263,255,4058,2793,2612,3338,1692,2088,3404,2517,2946,1223,3046,2121,2427,2990,3403,2025,1468,2706,3080,2059,3021,1608,2592]),(65095,[3214,4005,2402,3583,2591,2397,2327,2767,1288,1425,2688,3435,3174,2400,1334,1919,1546,1985,3690,2484,3511,2069,1901,526,3820,2614]),(63003,[1307,3502,1798,3531,1562,2858,3240,2117,2813,3732,3366,2335,1951,2596,1892,1780,2625,4040,952,914,2764,2759,2316,1739,899,3615]),(76732,[3002,1892,1940,2738,1400,3051,2581,4122,3964,4337,2718,4711,2231,3605,3222,3886,2336,2890,2666,2877,3461,1930,1861,2776,3353,3182])]
private def n0_3 : LNR := [(66411,[3095,1965,2781,2968,2436,2028,2575,2714,2273,2987,3041,2856,2747,2034,3021,2855,2252,2805,2064,2325,1996,2792,1932,2770,2525,2574]),(76439,[2049,2226,2430,2732,3290,1808,3262,1001,2450,3151,3655,3187,4241,1801,2914,2477,3939,3134,2656,4017,4180,3589,3553,2937,3613,2147]),(67957,[1153,2853,3254,2942,3756,2718,2235,2392,2756,2106,795,2131,3480,3698,3751,2688,1699,3764,1157,3250,2638,973,1735,2793,4100,3140]),(66738,[2006,1648,1858,2563,4725,2904,901,3040,3419,2630,1895,3058,1485,1139,2450,2373,1603,1607,3154,2991,2947,3412,3247,3317,2064,4302]),(67782,[4096,3023,2702,2446,2337,1438,2983,2224,4277,1698,1404,1766,3093,3478,2684,3365,2614,1488,1738,2351,3330,4465,2821,1770,1949,2242]),(65338,[1888,3532,1480,3626,2475,2914,3241,1478,2148,3128,2869,2349,1224,3745,2357,1861,3229,3873,1610,491,3305,2691,2456,2760,1359,3249]),(69321,[3277,4146,2745,2993,2655,2307,2973,2824,1504,1123,3041,4050,2833,2058,2574,1893,1515,2931,4229,2890,3657,2398,1792,1240,2714,2959]),(69674,[1634,3670,4364,2976,2254,1676,2965,2626,4362,2653,3231,2043,1307,1725,2613,3053,3025,3267,3535,2020,1460,2296,3658,1971,3230,2060]),(73365,[1881,3833,3677,3213,1961,1796,3431,2980,3401,2909,2544,2302,1025,1810,2205,4192,2344,4253,3718,3545,1521,2948,3926,2726,3116,2108]),(76964,[4094,2058,2362,4115,1911,3489,3082,3196,3655,2592,3057,1599,3979,3302,2542,1051,3074,2771,3658,3822,1397,1883,2944,3475,2886,4970]),(67596,[4184,4142,3367,2679,3303,2469,2009,2509,1918,320,3494,4086,2262,2140,2074,1823,1916,2639,3687,2582,3632,1681,1821,2385,2230,2244])]
private def n0_4 : LNR := [(64263,[2765,2034,2767,2315,1946,2839,2463,1842,2058,2633,3205,2680,2580,2613,2615,2750,2161,2708,2242,2216,1922,2817,2327,2574,2920,2271]),(71555,[1769,3255,2462,2472,2153,3096,1216,4126,1678,2307,2609,2948,4249,3085,2509,4122,3812,3411,3370,2068,2214,3380,3042,2513,1539,2150]),(63161,[2904,3556,2377,1536,2273,2948,3372,1851,2216,3911,1738,1881,3631,734,2844,2547,2850,1728,3005,2608,2788,888,2804,3008,1109,2054]),(68177,[3517,3519,2801,1051,2929,3227,3678,2166,1260,4501,1552,2049,3144,2122,2895,2516,1984,1602,3460,2806,2860,1403,3303,3436,1753,2643]),(60580,[1872,596,1726,2369,3191,2075,1310,3302,2636,2144,1719,2409,1760,1086,1818,2335,1815,1932,3272,2385,2791,3162,3236,3347,2361,3931]),(67713,[4319,2434,2895,2570,1728,2759,2355,2344,4317,2199,1241,1250,2923,3339,1659,2682,2780,2332,2383,2337,4232,4204,2364,2039,2509,1519]),(76930,[1940,2459,2436,1881,3091,1484,3477,1791,2636,3024,3671,3636,3985,2587,2481,2313,3210,3919,2236,3935,3747,3848,3636,3826,3068,2613]),(68394,[1579,3746,3584,2946,2167,1575,3101,2234,3847,2675,1543,2625,799,2015,3003,2341,3675,2765,4374,2737,1149,2684,2700,2461,4110,1959]),(78223,[2732,2008,2770,2836,2265,3931,2978,3458,3977,4070,3646,4374,2249,3287,2375,4801,3115,1661,2446,2512,3939,1355,2103,2744,3750,2841]),(69477,[3251,3368,1491,4452,3117,2625,2532,1615,1592,3732,2345,2330,1149,3423,2992,2064,3545,3676,1713,1434,3052,2793,2837,2421,1903,4025])]
private def n0_5 : LNR := [(64886,[2510,2220,2947,2304,1774,3215,2256,1649,2196,2453,3075,2571,2428,2658,2785,2483,2580,2605,2383,2989,2274,2831,2441,2181,2712,2366]),(75408,[2009,3409,2228,3078,3144,3631,1418,3345,1843,2793,2033,3451,4015,3569,2865,4201,3794,3463,3784,2847,1995,3682,2701,2425,1648,2037]),(63803,[3486,3547,1684,1141,1645,2144,3402,2303,1441,3840,1288,2066,2975,1600,3677,2682,2239,2050,3160,2794,2393,1134,3069,3875,1877,2291]),(63359,[1521,3287,2368,3547,3364,2466,1538,2684,2646,1919,1650,1861,4035,3071,2276,2104,2077,2574,1395,2634,2780,774,2360,1579,4405,2444]),(63484,[1068,1366,2314,2305,4010,2660,1324,2715,2970,2568,2640,2043,1700,1347,2281,2709,845,1411,3596,2924,3496,3705,2729,3264,1900,3594]),(68930,[2840,1823,2670,2475,3642,2829,3802,4592,2277,2469,2635,2821,1611,3103,3713,1371,3313,2213,1662,3614,2208,2765,3577,1090,1609,2206]),(71549,[3236,2098,2285,3213,2730,3907,3725,2905,3374,2340,3554,1846,3412,4029,1109,1589,1953,2924,3554,2239,757,2324,2327,4019,2738,3362]),(73979,[1687,3516,5286,2713,1821,2225,3454,2830,3605,2973,1809,2723,1314,1982,2640,2478,2869,3629,3942,2049,2346,3158,4258,2773,3563,2336]),(76400,[3522,2425,2381,2714,1623,3712,2161,4222,3312,3734,3902,3160,1548,3000,2952,4043,2651,2141,2262,2572,3871,1877,2139,3619,4298,2559])]
private def n0_6 : LNR := [(67757,[2941,2752,2997,1836,2301,3045,2008,2048,2551,2696,3450,3065,2492,2876,3126,2576,2227,2388,2223,2796,2178,2810,2747,2356,2660,2612]),(72696,[2023,2649,2774,2472,2365,3784,1412,3995,1209,2585,1800,2517,4104,3360,3497,3309,4066,3468,3812,1530,2038,4187,2317,2417,2125,2881]),(75120,[1590,2090,2577,2439,3075,1792,3379,2553,3273,4235,3928,3336,4695,1875,2356,1400,2893,3833,1968,3213,3819,3931,3003,2706,2721,2440]),(66277,[1181,2996,2993,2776,3408,2581,2252,2515,2815,1431,1664,1250,3323,3016,3839,3311,1592,3957,1062,3917,2748,623,2058,2347,3791,2831]),(69678,[4764,2883,2828,2439,2628,1836,3283,2305,4070,1982,1350,1188,2865,3036,2739,3961,2493,1734,1776,1794,3144,4771,2372,2145,2838,2454]),(68163,[3550,3693,3070,2738,2572,2037,3162,3271,1315,730,3363,4089,2611,1573,1596,2451,1896,2934,3851,3020,3960,2167,1499,1325,2166,3524]),(74225,[3340,2665,2347,3215,3228,4172,3454,2283,3446,1755,3747,1493,2987,3597,1484,1933,2962,2560,3616,3244,1166,2464,2117,4484,3101,3365]),(66202,[1256,3551,4291,2226,1041,1917,3031,2822,3911,2649,1777,2767,901,2312,2200,1932,2974,3410,3786,1646,1841,2598,3578,2525,3345,1915])]
private def n0_7 : LNR := [(68308,[3339,2260,3223,3088,2522,2975,2074,2295,2299,2836,2987,2470,2505,2215,2747,2706,2260,2810,2233,3024,2316,3021,2289,3051,2826,1937]),(66342,[2312,1572,1981,2387,3243,2834,4343,3688,2102,1767,2620,2611,1385,3363,2987,2518,3046,2897,2442,4387,2032,2525,3207,1398,1703,992]),(74840,[2934,1962,1661,1808,3132,2024,3080,1666,2942,2616,3906,3328,4132,1700,2830,2210,4097,3462,2235,3079,3183,3233,3833,2435,4408,2944]),(60816,[1266,1291,1153,2678,3030,2409,934,2412,3356,2575,2375,1836,1891,1615,1961,1854,1586,1578,4134,2923,3573,3061,2983,2851,2721,2770]),(67872,[2250,3721,1649,3138,3324,3390,3135,1171,2065,3284,3292,1908,532,3014,2836,2270,3419,3544,1979,1390,3312,3137,1471,2668,2196,3777]),(67067,[3612,3820,3120,2776,2802,1779,3009,2878,1737,665,3121,4603,2851,1604,1509,2070,1727,3230,3788,2771,3526,2046,1263,1796,2039,2925]),(76383,[3065,2234,3186,3730,2522,3405,3348,3174,3760,2125,3592,1848,3784,3672,2019,1638,2960,2306,3327,3630,1113,2082,2462,4000,2420,4981])]
private def n0_8 : LNR := [(67166,[2642,2419,2964,3204,1818,2691,2504,2072,1937,2523,3005,2751,2634,2525,3175,2634,1959,2289,2449,2625,2353,3025,2977,2914,2935,2142]),(72875,[1561,3390,3005,2511,2429,3671,1393,4020,1663,2696,2543,2770,3775,2662,3297,3924,4563,2128,3148,2393,1898,4000,2177,2239,1974,3045]),(64577,[3296,3856,3052,830,2479,3546,2882,2321,2069,3627,2048,2109,3223,1133,2631,2313,2994,1440,2246,2539,2792,926,3470,3196,1522,2037]),(68482,[4091,2975,2220,2398,2546,2087,3276,2189,5122,1640,1545,1918,3289,2688,3284,3459,2265,1524,1872,2258,3233,4292,2032,2245,2196,1838]),(62835,[2219,795,2562,1648,3266,2211,4476,3490,1765,2056,3929,2060,1719,3565,2538,2856,3018,1959,2050,3306,1699,2213,2902,771,1736,2026]),(74941,[2489,2956,1378,1788,3054,1354,2891,1574,2924,3536,3421,3699,3739,2370,1973,1702,3638,3630,2388,4493,3097,4295,2849,3625,3784,2294])]
private def n0_9 : LNR := [(66777,[2921,2151,2662,3420,1864,2727,2803,2476,2204,2867,2684,2767,2775,1791,2721,2732,2253,2794,2134,2919,2155,2869,2273,3041,2459,2315]),(64008,[3276,3102,2337,335,2807,3071,3778,2013,1991,3772,1793,2011,3137,1769,2247,2697,2586,2309,3338,2478,2275,1063,2650,3035,1597,2541]),(62994,[1798,1433,2219,2460,3477,3114,838,2282,2970,1971,1531,3083,1678,1645,1591,2269,1644,2012,2736,2616,2723,3109,4392,3389,2086,3928]),(67201,[3683,2844,2871,2327,2169,1474,3382,1475,4551,1459,525,2429,3034,3741,2303,3466,2927,1331,1696,2747,3275,4632,1806,2685,1816,2553]),(69254,[2324,1274,2919,2567,3506,3294,4612,4140,2292,2205,2606,3481,2100,3967,3634,1675,2273,2337,1872,2819,2375,2579,3965,1603,1574,1261])]
private def n0_10 : LNR := [(66353,[2679,1971,2818,2986,1577,2921,2834,2335,2207,2587,2700,2828,2639,1904,3122,2746,2489,2759,2436,2877,2157,2955,2033,2724,2589,2480]),(72772,[2773,2064,1644,1240,2958,1528,2835,1737,2766,2521,3598,3962,3847,2134,2227,1867,4154,4048,1812,3088,3104,3243,3477,3053,4143,2949]),(66617,[1269,2833,2972,2874,3870,2672,2304,2821,2741,1788,1045,1799,3589,3371,3834,3103,1059,3798,885,3334,2722,777,1422,2878,4095,2762]),(63827,[1768,537,2033,2674,3776,3017,1148,1781,2744,2036,2125,2586,1694,1471,2293,2933,1765,1739,3619,2337,3324,2941,4071,2874,2775,3766])]
private def n0_11 : LNR := [(66976,[2601,2188,3149,3569,2341,2613,2274,1925,2648,2693,3052,2932,2856,2449,2563,2686,3051,2445,2160,3008,2299,2343,2414,2490,2018,2209]),(73152,[2554,2075,2936,2211,2606,3036,1116,3544,1284,1949,2551,2447,3950,3850,4167,3965,4122,3610,4173,1405,2082,3367,2653,2817,1946,2736]),(65771,[4155,2880,2891,970,3686,2507,2987,2356,1810,4408,2145,1951,3377,1593,2294,2898,2726,2017,3312,2103,2524,729,3064,2922,1731,1735])]
private def n0_12 : LNR := [(68237,[2918,3190,2852,2762,2877,2703,1764,2279,2285,3040,2699,2991,2352,3486,2651,1984,2554,2065,2448,2804,2430,2658,2947,2263,2854,2381]),(68201,[1887,3776,2153,2151,2022,2629,1127,4254,1197,1368,3259,2148,4171,2644,3121,4046,2927,2383,2858,1091,1893,3673,3412,3329,2284,2398])]
private def n0_13 : LNR := [(64911,[2138,2404,2980,2592,2381,2986,2618,2123,2393,2883,2892,2911,2754,2375,2515,2456,2937,1787,2252,2370,2312,2923,1597,2160,2597,2575])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2643 181621674 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2643 181621674 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2643 181621674 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,2,3,4,5,6,8,9,10,11,12,15,16,17]
private def cSh1 : List (List Nat) := [[11,1,1,0,2,3,5,6,7,8,9,7,11,10],[1,11,0,1,5,6,3,4,10,11,7,9,8,7],[1,0,11,0,4,5,2,3,9,10,11,10,9,8],[0,1,0,11,3,4,6,2,8,9,10,11,10,9],[2,5,4,3,11,0,1,0,2,3,4,7,8,9],[3,6,5,4,0,11,1,1,6,2,3,11,7,8],[5,3,2,6,1,1,11,0,4,5,6,9,10,11],[6,4,3,2,0,1,0,11,3,4,5,8,9,10],[7,10,9,8,2,6,4,3,11,0,1,2,3,4],[8,11,10,9,3,2,5,4,0,11,0,6,2,3],[9,7,11,10,4,3,6,5,1,0,11,5,6,2],[7,9,10,11,7,11,9,8,2,6,5,11,0,1],[11,8,9,10,8,7,10,9,3,2,6,0,11,0],[10,7,8,9,9,8,11,10,4,3,2,1,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(4,8,11,20000),(4,8,11,20000),(5,8,12,20000),(5,8,12,20000),(6,10,11,20000),(6,10,11,20000),(7,9,11,20000),(7,9,11,20000),(4,8,11,20000),(5,8,12,20000),(1,8,13,20000),(5,11,12,20000),(5,11,12,20000),(1,8,13,20000),(4,8,11,20000),(5,8,12,20000),(7,9,11,20000),(1,9,12,20000),(1,9,12,20000),(7,9,11,20000),(6,10,11,20000),(6,10,11,20000),(1,8,13,20000),(1,8,13,20000),(5,11,12,20000),(1,9,12,20000),(5,11,12,20000),(1,9,12,20000)],[(6,9,13,20000),(6,9,13,20000),(4,7,10,20000),(7,8,13,20000),(7,8,13,20000),(4,7,10,20000),(4,7,10,20000),(4,10,11,20000),(4,10,11,20000),(4,7,10,20000),(5,10,12,20000),(5,9,11,20000),(5,10,12,20000),(5,9,11,20000),(4,10,11,20000),(5,10,12,20000),(5,12,13,20000),(5,12,13,20000),(5,10,12,20000),(4,10,11,20000),(5,12,13,20000),(5,12,13,20000),(7,8,13,20000),(7,8,13,20000),(6,9,13,20000),(5,9,11,20000),(5,9,11,20000),(6,9,13,20000)],[(5,6,9,20000),(6,10,13,20000),(6,10,13,20000),(5,6,9,20000),(4,8,13,20000),(4,8,13,20000),(5,6,9,20000),(5,10,11,20000),(5,10,11,20000),(5,6,9,20000),(4,8,13,20000),(4,8,13,20000),(6,10,13,20000),(5,10,11,20000),(6,10,13,20000),(5,10,11,20000)],[(5,6,8,20000),(5,8,13,20000),(5,8,13,20000),(5,6,8,20000),(5,6,8,20000),(6,10,12,20000),(6,10,12,20000),(5,6,8,20000),(5,8,13,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000),(5,11,11,20000),(5,11,11,20000)],[(5,11,12,20000),(5,11,12,20000),(5,11,12,20000),(5,11,12,20000)],[(7,11,13,20000),(6,11,13,20000),(6,11,13,20000),(7,11,13,20000),(8,9,11,20000),(8,9,11,20000),(8,9,11,20000),(8,9,11,20000),(7,11,13,20000),(7,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(33811,[1358,1030,1358,1073,987,1449,1363,1457,1456,1535,1348,1383,880,1222,1115,1177,1428,1132,1426,1202,1546,1399,1565,1517,1000,1405]),(34876,[1662,1675,1255,1708,538,1296,2202,1000,1203,1373,895,1120,2127,1506,1602,1336,1471,1434,1442,870,1530,1371,514,1718,661,1367]),(35202,[1659,1639,1045,1685,983,1284,2207,967,861,1546,1203,1509,2032,1392,1703,1244,1331,1334,1654,780,1782,1315,647,1333,609,1458]),(31156,[1537,707,1658,950,1409,837,1661,698,816,589,1147,870,593,1800,1637,1246,790,1348,1107,1843,1655,846,1103,1328,1435,1546]),(34188,[796,1897,1049,539,1016,1306,743,1259,1537,815,2441,1158,1395,1463,1778,1576,1095,1795,858,1003,1534,1564,1184,1663,1270,1454]),(33991,[1964,1662,1211,1759,1886,1242,1158,1093,541,759,1661,1281,658,867,947,995,1981,1680,1653,958,544,1925,1300,1584,1285,1397]),(36884,[1147,1033,1290,2037,1036,275,541,1153,1618,1474,1046,1763,1621,1724,1824,1164,1870,1333,1771,1442,1523,1470,1643,1874,1985,1227]),(33807,[1370,662,1637,1340,1320,1931,758,1861,341,1247,1711,1382,2040,1131,1396,1473,1779,678,1148,1373,1175,789,1170,930,1377,1788]),(37023,[1659,1415,1112,1415,1514,1496,1888,2056,1530,1663,1158,798,1631,357,1663,1183,910,2141,1110,1379,1283,741,2148,1205,1894,1674]),(35419,[999,1034,1989,1644,1794,760,1759,1063,1740,1603,2029,909,1853,1328,464,1814,645,767,1497,1014,1246,1888,1509,1189,1593,1289]),(31600,[654,1245,1202,1257,1941,1045,1446,1669,2152,1070,1139,1528,1328,574,1590,629,1632,743,1022,1959,966,1286,590,1090,726,1117]),(38514,[1348,1713,1466,896,1571,1543,1990,2019,1359,1647,918,1199,1526,679,1693,1791,1664,2134,1324,1590,1481,834,2074,1204,1990,861]),(29611,[1598,1369,579,831,1153,598,718,1704,660,2027,1112,1051,1448,1483,470,1187,852,1523,1135,1697,1553,1395,1023,650,1106,689]),(31556,[1278,1403,1351,1189,385,1987,1235,408,1548,1744,1140,1461,1017,851,1431,1492,853,1138,1528,1346,399,1368,810,1188,2087,919])]
private def n1_1 : LNR := [(34495,[1474,1258,1359,1191,1206,1272,1394,1486,1291,1614,1449,1661,967,1184,1343,1271,1333,1084,1064,1313,1327,1474,1563,1708,997,1212]),(30760,[1426,748,1729,926,1266,774,1758,806,597,529,1169,1064,674,1697,1528,1006,663,1341,1316,1861,1425,793,1366,1461,1409,1428]),(34348,[1295,1707,1243,1585,474,1146,2488,893,970,1207,847,1543,2237,1232,1430,1126,1617,1271,1325,857,1625,1512,858,1400,973,1487]),(36292,[1180,1281,1336,2146,1042,346,483,962,1832,1376,1282,1502,1573,1752,1746,983,1956,1037,1723,1628,1627,1107,1940,1462,1876,1114]),(32121,[584,719,1575,977,1225,1825,687,1480,0,1518,1096,1257,1975,966,1332,1902,1775,613,1113,1386,1292,890,1372,1348,1467,1747]),(33412,[1200,1921,1245,1982,1974,1293,1105,963,444,1052,1152,1108,400,1014,1009,1545,2080,1954,1296,1043,743,1806,1262,1225,1170,1426]),(34369,[1929,1914,1640,652,1917,1667,579,1076,1637,1186,368,1514,1609,1713,771,941,1078,1104,1311,750,1624,1336,1514,1438,1392,1709]),(30782,[1596,1306,1098,1485,514,2050,937,501,1480,1639,1350,1641,751,679,1341,1292,551,1049,1376,1071,799,1234,703,1063,2258,1018]),(30041,[1485,1111,687,929,994,641,883,1893,798,2082,1159,1186,1410,1604,364,931,1103,1972,1073,1647,1498,1540,715,603,1243,490]),(38204,[1849,1038,909,1173,1865,1380,1768,1672,1720,1833,1310,1096,1488,524,1759,1682,1327,2442,1543,1418,1410,538,2066,995,1588,1811]),(30224,[476,1115,1217,1168,1705,1171,1186,1635,2086,902,1090,1512,1385,626,1456,530,1249,1038,1596,1618,712,1135,748,1142,570,1156]),(35201,[1005,701,1935,1514,1756,1030,1749,1158,1959,1610,1980,772,1700,1486,527,1713,787,956,1450,902,1121,2062,1398,1105,1418,1407]),(37102,[1759,1647,1113,1769,1488,1432,1834,2332,1483,1346,1082,823,1742,667,1881,1244,700,1805,840,1656,904,939,2014,1151,1968,1483])]
private def n1_2 : LNR := [(34537,[1418,1188,1340,1286,987,1443,1391,1546,1438,1459,1369,1475,860,1333,1216,1293,1425,1077,1316,1353,1394,1485,1661,1533,912,1339]),(30933,[1376,751,1551,948,1432,880,1709,535,753,711,1060,866,740,1761,1774,1112,736,1228,1322,2003,1327,1023,1399,1345,1143,1448]),(34218,[1624,1903,1623,866,1776,1775,841,995,1786,1230,400,1315,1685,1974,816,910,1033,1166,992,774,1320,1236,1622,1484,1291,1781]),(37153,[867,968,1109,2294,1215,779,556,1555,1496,1226,1055,1695,1437,2123,1997,1192,1664,1428,1806,1384,1618,1294,1606,1532,2093,1164]),(33216,[605,1940,1191,485,943,974,744,1430,1584,1000,2287,1049,1231,1419,1981,1652,1015,1723,1079,836,1349,1391,1103,1395,1219,1591]),(32779,[1399,1779,1301,2028,1745,1153,1078,1284,447,925,1255,1158,616,921,1056,1146,1853,1699,1075,844,581,1896,1157,1458,1373,1552]),(33381,[631,1447,1036,1330,1902,1306,1696,1940,1940,803,1150,1774,1308,844,921,926,1237,920,1593,1997,1054,967,348,1675,1183,1453]),(32266,[1531,1689,1500,1567,604,1942,1132,471,1482,1762,1538,1844,810,890,1397,1173,713,869,1348,1513,799,1074,813,773,2052,980]),(30267,[1548,1120,499,887,812,899,1082,1694,989,1852,1471,1050,1589,1676,320,652,1336,1869,750,1658,1233,1154,1096,974,1342,715]),(31350,[1734,1091,1332,1512,826,2009,964,421,1728,1625,1323,1560,692,989,1312,1672,1109,1054,1112,999,982,798,503,1342,1913,748]),(32720,[744,1030,1042,1236,1967,1553,1295,1732,1719,799,1058,2104,1613,701,1377,827,1185,1278,1236,1989,870,1393,563,1475,718,1216]),(34207,[847,864,2360,1589,1816,1286,1821,1464,1536,1417,1847,848,1555,1705,814,1595,980,1199,1533,686,1011,1420,1328,1062,1190,434])]
private def n1_3 : LNR := [(34078,[1383,1156,1330,1326,969,1571,1268,1535,1457,1287,1128,1310,877,1216,1170,1405,1374,1132,1312,1338,1577,1524,1567,1566,966,1334]),(33092,[1523,1752,1206,1790,1824,1071,1079,1066,775,1189,1293,838,619,1059,954,1457,2210,1693,1230,901,557,1826,1032,1302,1216,1630]),(33316,[1816,1740,1490,799,1704,1718,871,1261,1854,857,589,1464,1740,2087,826,752,1022,1211,1293,624,974,938,1830,1083,1251,1522]),(31837,[1318,698,1665,839,1200,1678,711,1668,264,1195,1495,1112,2063,876,1474,1556,1891,454,1227,1377,894,958,1477,1066,1283,1398]),(34171,[542,2123,972,876,1078,1514,929,1475,1343,978,2390,1198,1120,1648,1835,1502,890,1600,1317,933,1490,1150,1279,1354,1068,1567]),(33502,[746,869,2134,1905,1791,930,1521,1032,1606,1847,1824,1115,1436,1294,599,1775,607,1089,1254,725,1511,1502,1407,827,979,1177]),(31759,[587,1157,1010,1097,1942,1129,1495,1530,1866,999,987,1849,1277,687,950,1043,1412,1004,1327,1753,1189,694,462,1751,1118,1444]),(33906,[1590,1446,1150,1034,846,1958,1600,659,1504,2044,1532,1713,798,1132,1508,1257,999,741,1451,1512,701,1496,1015,963,2204,1053]),(30696,[1203,1020,527,1007,904,1181,1019,1553,745,2017,1507,904,1460,1763,269,498,1272,1977,1112,1549,1554,1263,1101,1353,1350,588]),(33831,[1619,1740,1394,1581,869,2309,1335,761,1486,1777,1456,1457,833,1400,1426,1502,991,745,1363,1516,956,923,562,1149,2097,584]),(31135,[659,1450,1032,1011,1820,1005,1414,1513,1875,801,1224,1498,1366,359,855,646,1362,837,1810,1955,1257,1011,678,1414,1036,1247])]
private def n1_4 : LNR := [(33469,[1292,1095,1284,1272,898,1541,1423,1597,1622,1154,1208,1223,934,1284,1175,1325,1555,1127,1210,1257,1457,1511,1537,1143,1088,1257]),(32332,[1697,1096,1670,1161,1555,1011,1640,698,936,758,1215,690,647,1695,1820,1253,811,1229,860,2346,1666,918,1330,1261,1029,1340]),(34273,[1715,1717,667,1522,1141,1199,2435,962,990,1171,1465,1430,2031,1400,1703,899,1500,881,1347,640,1752,1384,1073,1320,941,988]),(32307,[1393,672,1539,1033,1509,1034,1740,543,920,810,1145,780,661,1732,1689,1120,851,1393,1265,1991,1694,1138,1277,1121,1384,1873]),(35153,[725,1824,1696,460,1051,1265,1023,1454,1488,818,2299,1498,1194,1573,1812,1678,1359,2116,1261,829,1521,1100,1088,1592,1303,1126]),(31502,[1376,1747,1039,1815,1780,957,1053,1006,564,940,1188,1133,373,824,929,1454,1914,1515,1145,669,738,1693,1307,1420,1397,1526]),(34326,[1517,1909,1914,780,1860,1642,862,1359,1462,1291,289,1712,1447,1749,910,690,890,1287,1387,867,1577,1394,1542,1026,1390,1573]),(36552,[1766,1264,877,1147,1477,1207,1833,1911,1600,1725,1003,833,1627,260,1620,1509,941,2305,1513,1373,1200,826,2080,1054,1856,1745]),(33694,[735,755,1840,2001,1781,1298,1508,1306,1351,1355,1704,767,1565,1210,624,1770,297,1232,1408,787,1427,1773,1501,1611,1372,716]),(32124,[943,1237,1047,1435,1871,1247,1283,1599,2025,637,1164,1708,1384,617,1101,1040,1259,1078,1549,1928,1135,877,304,1712,824,1120])]
private def n1_5 : LNR := [(34990,[1367,1221,1430,1078,1078,1389,1329,1269,1642,1367,1098,1174,1284,1257,1220,1401,1682,1262,1414,1497,1536,1862,1286,1233,1177,1437]),(32255,[1102,1959,1014,1951,807,1235,1985,516,961,1276,1023,1461,1940,986,1593,1056,1256,1181,1373,600,2178,1119,1055,795,682,1151]),(33052,[1661,1226,611,1754,967,1209,2235,875,1216,865,1229,1568,2143,1378,1519,1203,1669,1397,911,457,1786,1166,852,1181,895,1079]),(31189,[1565,962,1499,874,1171,1277,575,1838,280,1133,1431,898,2021,678,1435,1582,1586,12,1553,1328,1262,934,1366,1146,1398,1385]),(33045,[635,1962,1242,512,792,1013,772,1583,1533,1011,2351,1080,1197,1579,2067,1492,1003,1745,1226,946,1144,1357,1171,1325,841,1466]),(31417,[1257,1613,1270,1774,1722,869,1174,1130,791,1346,1047,1045,127,1068,924,1520,2049,1647,1526,507,599,1409,877,1399,1090,1637]),(30078,[1295,1168,653,994,1051,1000,857,1709,819,2301,1426,1008,1232,1753,221,396,1123,1769,816,1719,1606,1377,987,925,1411,462]),(37319,[1925,1233,1216,1081,1669,1102,1932,1972,1811,1942,1152,925,1335,218,1882,1341,1180,2151,1381,1228,1346,611,2062,1131,1875,1618]),(36771,[953,668,1753,1853,2270,1318,1626,1044,1555,1851,2021,1365,1772,1518,777,2128,642,1250,1263,1133,1300,1720,1473,1266,1094,1158])]
private def n1_6 : LNR := [(33760,[1472,1204,1325,1384,975,1257,1413,1439,1635,1119,1342,1549,1012,1402,1114,1479,1522,1139,970,1358,1295,1276,1550,1056,1028,1445]),(32366,[1572,524,1665,956,1585,1127,1646,882,901,670,1110,767,652,1605,1864,944,935,1493,981,1994,1873,1225,1055,1374,1429,1537]),(32842,[1427,1732,1388,707,1758,1618,902,1219,1604,1479,147,1326,1313,2042,1022,985,1095,1226,1473,559,1203,917,1635,1404,1094,1567]),(36695,[1009,1187,1175,2449,1018,692,855,1832,1441,1342,835,1414,1537,1847,2060,1017,1324,1237,1653,1597,1084,1455,1653,1532,2013,1437]),(33684,[934,1081,2139,1003,1211,1936,1258,1792,517,1260,1397,990,1929,1372,1296,1646,2100,735,1317,1306,1056,509,1406,1128,1461,905]),(32558,[645,1115,997,1314,2108,1580,1133,1221,2042,1104,1198,1732,1659,632,1563,700,1382,1068,1268,2159,902,1404,923,1342,458,909]),(33889,[1430,1310,1004,1013,959,2007,1462,642,1468,1990,1269,1906,864,1251,1594,1602,1109,810,1246,1371,884,1547,752,1166,2285,948]),(31050,[1565,1207,848,1051,937,842,808,1784,726,1976,1345,1388,1502,1643,396,1034,1049,1914,837,1740,1598,1435,728,898,1265,534])]
private def n1_7 : LNR := [(33296,[1222,1208,1305,1278,872,1453,1336,1501,1494,1177,1148,1326,1003,1243,1115,1459,1450,1028,1040,1398,1435,1613,1621,1288,1015,1268]),(33561,[1490,1789,1340,1852,1769,1208,1115,1149,904,1073,1276,892,668,1159,1110,1177,2264,1771,1208,1178,338,1897,1043,1002,1284,1605]),(36399,[1451,1934,1926,797,1994,1978,1023,1181,1391,1272,413,1880,1580,1995,1034,1101,1216,1530,1250,922,1581,1309,1720,1257,1477,1187]),(35459,[1550,1512,1328,1974,941,227,539,1036,1667,1137,1288,1347,1619,1597,1603,1243,1573,990,1727,1606,1486,1054,1920,1748,1827,920]),(36302,[1124,889,1791,1683,2098,1086,1692,933,1605,1630,2057,928,1881,1396,661,2159,555,1124,1299,1187,1152,2070,1543,1346,1289,1124]),(31549,[381,1039,814,931,1933,1271,1516,1247,1895,650,1218,1925,1586,880,897,969,1575,1291,1457,1957,687,1002,871,1513,1019,1025]),(30686,[1352,990,935,1127,850,1837,1259,633,1628,1883,1311,1551,675,1031,1517,1163,977,749,1141,785,715,1208,841,1192,2335,1001])]
private def n1_8 : LNR := [(33425,[1368,1282,1055,1400,1029,1425,1317,1358,1455,998,1244,1513,1055,1368,1153,1659,1367,1206,1104,1501,1373,1242,1679,1033,987,1254]),(31653,[1436,582,1340,1186,1722,1375,1688,806,987,758,1186,438,809,1851,1829,969,841,1216,619,1770,1703,1177,1127,1458,1503,1277]),(33705,[1400,1728,1108,1408,847,1165,2185,880,776,1256,825,1511,2070,1001,1780,1251,1320,1373,1533,886,1716,1816,1027,1470,559,814]),(34471,[1139,1900,1298,640,960,1024,802,1896,1601,997,2287,952,1077,1713,2092,1842,912,1710,1240,801,1535,1567,643,1273,1102,1468]),(33617,[1824,1519,1020,1791,2002,1338,1059,1009,633,899,1704,1111,633,1000,921,1288,2071,1775,1624,785,752,1638,1180,1414,1162,1465]),(34229,[1756,1968,1549,752,1677,1453,895,946,1843,1171,373,1322,1836,1933,637,1107,1125,1131,1255,828,1219,1151,1525,1506,1317,1954])]
private def n1_9 : LNR := [(33513,[1405,1103,1192,1358,951,1557,1265,1438,1575,783,1213,1288,1175,1223,1062,1546,1385,1283,1415,1418,1448,1473,1505,1123,1135,1194]),(31466,[1594,883,1497,1039,1620,991,1701,891,814,778,1200,658,549,1816,1824,1181,722,1055,1002,1905,1731,1015,1113,1291,1179,1417]),(33259,[1334,641,1805,966,1274,1873,568,1833,191,1394,1714,1149,1950,911,1465,1448,1918,552,1519,1151,1520,718,1134,983,1257,1991]),(35491,[960,2142,1154,876,794,1271,811,1341,1650,1151,2141,788,1604,1768,1672,1926,1045,1957,1214,1403,1084,1142,944,1925,876,1852]),(33694,[1303,1989,1152,1724,1944,1305,1183,915,802,1241,1322,776,665,1157,1162,1390,2359,1491,1307,1266,557,1803,1420,1171,1063,1227])]
private def n1_10 : LNR := [(33661,[1352,1090,1110,1502,967,1699,1154,1435,1550,1036,1223,1280,1059,1337,1113,1508,1382,1234,1451,1344,1593,1420,1371,1101,1034,1316]),(37591,[907,994,1369,2207,1178,265,794,1304,1546,1315,1188,2073,1417,1818,1802,1023,1881,1115,1806,1461,1830,1366,1659,1633,2315,1325]),(31214,[841,702,1807,1035,1071,1572,707,1516,220,1467,1196,1032,1875,827,1380,1714,1964,513,1066,1121,1210,744,1375,1181,1384,1694]),(34200,[598,1879,1237,463,925,1236,818,1398,1512,1060,2328,1223,1194,1368,1907,1628,1122,1872,1045,934,1487,1466,1212,1551,1204,1533])]
private def n1_11 : LNR := [(33945,[1475,1360,1347,1284,1115,1226,1369,1473,1208,1524,1227,1723,1230,1489,1299,1350,1114,1165,1137,1221,1013,1135,1594,1613,881,1373]),(31521,[1464,742,1671,931,1337,907,1901,742,730,820,852,672,784,1863,1916,1075,846,1472,1466,1981,1096,1300,1107,1250,1204,1392]),(31887,[1241,1426,874,1781,773,1246,2414,619,809,966,1154,1464,2141,982,1418,997,1564,1311,897,375,2009,1303,1078,988,869,1188])]
private def n1_12 : LNR := [(33409,[1404,1183,1068,1480,1019,1307,1470,1543,1313,1204,1331,1601,1040,1544,1207,1407,1180,1048,1191,1221,1120,1127,1715,1287,991,1408]),(32466,[1120,1014,1636,983,1608,1391,1659,561,537,1112,1240,829,544,1734,1753,823,692,1331,1310,2224,1786,1074,1432,1345,1104,1624])]
private def n1_13 : LNR := [(34043,[1317,1036,1003,1246,1067,1555,1389,1584,1360,997,1147,1428,1053,1432,1159,1475,1303,1272,1614,1283,1392,1622,1594,1202,1202,1311])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 1024 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 1048576 1293 43468074 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 1048576 1293 43468074 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 1048576 1293 43468074 cN1 5 9 = true := by decide
private def cP2 : List Nat := [2,3,4,5,6,7,8,10,11,12,13,15,16,17]
private def cSh2 : List (List Nat) := [[11,0,1,5,6,2,3,10,11,7,8,9,8,7],[0,11,0,4,5,6,2,9,10,11,7,10,9,8],[1,0,11,3,4,5,6,8,9,10,11,11,10,9],[5,4,3,11,0,1,1,2,3,4,5,7,8,9],[6,5,4,0,11,0,1,6,2,3,4,11,7,8],[2,6,5,1,0,11,0,5,6,2,3,10,11,7],[3,2,6,1,1,0,11,4,5,6,2,9,10,11],[10,9,8,2,6,5,4,11,0,1,1,2,3,4],[11,10,9,3,2,6,5,0,11,0,1,6,2,3],[7,11,10,4,3,2,6,1,0,11,0,5,6,2],[8,7,11,5,4,3,2,1,1,0,11,4,5,6],[9,10,11,7,11,10,9,2,6,5,4,11,0,1],[8,9,10,8,7,11,10,3,2,6,5,0,11,0],[7,8,9,9,8,7,11,4,3,2,6,1,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(2,7,10,20000),(2,7,9,20000),(2,7,9,20000),(2,7,10,20000),(5,9,13,20000),(5,9,13,20000),(6,7,12,20000),(6,8,13,20000),(6,8,13,20000),(6,7,12,20000),(3,10,12,20000),(3,10,12,20000),(4,10,13,20000),(4,10,13,20000),(5,9,13,20000),(3,11,13,20000),(3,11,13,20000),(5,9,13,20000),(2,7,10,20000),(2,7,10,20000),(3,10,12,20000),(4,10,13,20000),(2,7,12,20000),(2,7,12,20000),(4,10,13,20000),(3,10,12,20000),(3,11,13,20000),(3,11,13,20000),(2,7,9,20000),(2,7,9,20000),(6,7,12,20000),(2,7,12,20000),(2,7,12,20000),(6,7,12,20000),(6,8,13,20000),(6,8,13,20000)],[(6,7,11,20000),(6,7,11,20000),(3,10,11,20000),(3,7,13,20000),(3,10,11,20000),(3,7,13,20000),(3,10,11,20000),(3,10,11,20000),(6,7,11,20000),(3,7,13,20000),(6,7,11,20000),(3,7,13,20000)],[(3,4,9,20000),(3,7,12,20000),(3,8,13,20000),(3,8,13,20000),(3,7,12,20000),(3,4,9,20000),(3,4,9,20000),(4,7,13,20000),(4,10,11,20000),(4,10,11,20000),(4,7,13,20000),(3,4,9,20000),(5,9,11,20000),(5,9,11,20000),(6,8,11,20000),(6,8,11,20000),(3,7,12,20000),(4,7,13,20000),(4,7,13,20000),(3,7,12,20000),(3,8,13,20000),(6,8,11,20000),(6,8,11,20000),(3,8,13,20000),(5,9,11,20000),(5,9,11,20000),(4,10,11,20000),(4,10,11,20000)],[(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(70950,[2990,2528,2896,2678,2986,2089,2205,2803,2286,2388,2485,2763,1995,3008,3237,2537,3617,3042,2505,2686,3507,2616,2675,2952,2568,2908]),(72907,[3924,3473,2974,4138,3522,2443,2634,2718,3823,2173,4111,2218,2372,3965,1302,2271,2044,1439,2003,1908,2714,2870,4239,2932,1338,3359]),(72695,[2770,1831,2428,712,3910,4016,2835,3273,3243,3442,1939,1552,2729,4214,3747,2875,2285,2403,2926,4588,2583,2263,3975,1031,2033,3092]),(67388,[1719,1468,2848,4583,1512,1858,3196,1747,4172,939,2437,3170,2749,3141,3752,1998,1907,3332,2975,2475,2203,2609,2180,1396,3871,3151]),(73377,[2333,2025,2642,2990,3026,1988,2691,1530,1747,1671,2958,3136,4172,2810,2206,4081,2535,2453,3360,4275,2939,3735,3701,4248,2621,1504]),(77605,[1873,4147,3556,2770,2258,2200,3139,2360,2064,5070,3458,2092,3275,4504,2339,3030,3356,2839,2974,2024,3352,4162,2069,2226,3753,2715]),(71461,[1545,1464,2784,2574,3208,3427,2231,4283,3330,3655,2892,4175,2838,1949,1184,2211,2774,4500,1992,2011,3440,3094,3946,2004,2512,1438]),(71052,[2669,1789,1475,3413,2257,3731,3155,3004,2402,3369,2961,1564,2107,2278,3738,3513,802,3422,2791,1733,3734,2208,2460,4685,2852,2940]),(69066,[1908,4386,720,2875,2806,3730,1201,2589,1996,2108,3184,3865,2889,3062,2826,2707,3237,3449,3924,1990,1336,2384,2309,2539,2022,3024]),(72993,[2728,2505,4796,2763,2727,4007,2258,2723,1999,2859,3357,2831,3413,331,3586,3767,3812,2027,2281,2217,1960,2802,2530,1947,2705,4062]),(65042,[3061,2340,2675,2120,2894,2874,4363,2278,2838,2577,2791,1643,3638,1902,3145,1071,4163,1851,2925,1430,1995,1582,2445,3653,2314,474]),(70566,[1870,4189,2814,2314,3252,2003,2649,3326,2972,2982,2262,1824,2630,1960,2134,1213,2271,3116,2113,4816,1681,2437,2199,4019,3546,3974]),(67174,[3847,1818,3798,1974,2820,3078,2822,2137,3197,3106,1587,2949,3973,3009,2419,1137,3314,1852,4045,1941,1908,1414,988,3901,2657,1483]),(76577,[3534,2876,4792,3868,2512,3244,2778,3145,2251,3650,4028,3392,2229,305,4139,3835,3204,1917,3210,3961,2254,2650,2566,1410,2026,2801])]
private def n2_1 : LNR := [(72549,[2633,2350,2581,2849,2646,2369,2707,3222,3435,2396,2550,2870,2031,2484,2724,3221,3669,2592,2834,2423,2976,2546,2963,3013,3471,2994]),(73187,[4276,3228,2738,3412,4063,2275,2115,2786,3732,2183,3628,2421,2712,4154,1691,2661,1958,1893,1945,1783,1648,3456,3719,3461,1941,3308]),(65335,[4472,3620,2159,1900,2501,1271,1908,2656,3289,2873,1915,2256,3485,1788,2260,4087,2043,3100,2452,3002,3136,2132,1372,1208,2963,1487]),(68232,[2797,1270,2646,4101,2365,2123,4211,1564,2824,2236,2206,2773,3402,2948,2954,2158,2455,3895,2055,2405,1398,2662,2382,1281,3124,3997]),(70621,[1866,2017,2700,2824,2959,2155,3058,949,2413,2507,2342,3250,3164,2411,1293,4369,2698,2376,3696,4280,2949,3372,3443,3732,1669,2129]),(78115,[1899,4094,3612,2889,2797,3153,3384,1984,2812,4538,2749,2478,2274,4270,2898,3380,3295,2993,2428,2357,2908,4548,1677,2564,4066,2068]),(63418,[1565,3619,2382,2023,2707,2047,2514,2936,2426,2977,3143,2060,1565,1521,1922,489,2402,2577,1491,4450,1629,2677,2045,3533,3663,3055]),(69249,[3136,1634,1335,2937,1988,3652,2665,2439,1922,4079,3161,1518,2457,1876,3100,3108,1323,3119,2293,1748,3711,2701,2857,3997,2794,3699]),(65879,[1740,3643,1658,2705,2615,2837,1462,2507,1549,2436,3330,3779,2113,3709,3235,3345,3277,3492,3066,2067,1768,814,2060,2569,1712,2391]),(72129,[2399,2774,4556,3672,2311,3825,1599,3777,2318,3134,3162,2311,3078,872,3657,3232,3468,2016,2478,3251,1768,3097,2425,1867,1755,3327]),(68333,[3547,1058,2092,3405,1890,4204,1839,2219,2133,3795,2680,2201,1955,2531,2881,2490,848,2673,3289,1764,3798,2454,1882,4281,3253,3171]),(69710,[2374,3880,2715,2547,4575,2317,3149,2703,1711,2283,3514,2620,1288,1112,2401,1066,2111,2908,2682,4169,3194,2230,2216,3161,3601,3183]),(71139,[3285,2530,2792,1452,3030,3568,4124,2655,3582,1958,3156,1435,3773,2594,3395,1556,4317,2986,3441,2097,2771,2307,1678,3733,1424,1500])]
private def n2_2 : LNR := [(72421,[2481,2180,2340,2349,2720,2690,2852,3208,3820,2527,3114,3213,2418,2232,2922,3210,3066,2465,2769,2450,2871,3049,2509,2755,3206,3005]),(74564,[2633,2702,3590,2209,3037,2721,2365,3386,2451,3000,2104,4736,2964,2009,2042,1521,2862,5100,2201,1877,4172,3456,4291,2995,2166,1974]),(62251,[4295,3961,1834,1672,2416,1701,1770,2877,2358,1876,1295,2525,3808,1829,2664,3540,1797,2356,1758,2467,3676,2737,1299,1155,2709,1876]),(68435,[2779,1199,2734,4011,2577,2283,4423,1891,2346,1374,2163,2674,2752,3031,3611,2080,2458,4433,2040,2726,1561,3549,2097,1286,2564,3793]),(68498,[1612,2144,2923,2921,1532,2702,3192,1204,2012,1428,2727,3342,3287,2684,1418,4113,2492,1583,3235,4022,2857,3528,3672,3923,2407,1538]),(66644,[2653,2342,3519,2462,2856,2332,3719,2599,3170,2854,2692,2235,4211,2498,3446,778,4145,1057,3569,1296,2368,1251,2103,3591,2085,813]),(64340,[1623,3805,2784,1953,3362,2163,2310,2666,2392,2786,2846,2328,1342,1457,2696,659,2351,2650,1410,4445,1844,2679,1736,3639,3415,2999]),(69902,[3133,2053,1959,3815,1894,3539,2543,2059,2721,3970,2309,1510,1901,2116,3059,2903,1087,2969,3210,1732,4251,2379,2545,4478,2173,3594]),(69878,[1606,4063,1610,2775,2772,2723,1919,2576,2296,2664,3192,3593,2270,3520,2843,3866,3282,4012,3748,1990,1766,368,2661,2505,2372,2886]),(71199,[2643,4628,544,3578,2608,3469,2819,2689,2175,3581,3704,4011,1719,2456,3092,3406,2898,3082,3931,2709,1173,1566,3145,1600,2310,1663]),(68889,[2987,1601,1853,3090,1655,3983,2670,2687,2117,3780,3053,287,1852,2531,2782,3183,1682,3866,2562,1645,3287,2513,2780,4214,3116,3113]),(67368,[1681,3709,3026,2488,3110,2994,3185,3177,2252,2212,3133,2759,2193,1739,1343,1111,1813,2420,1853,4128,2624,1404,1986,3312,4128,3588])]
private def n2_3 : LNR := [(74691,[3273,2793,2456,2517,2467,2931,3177,2642,3181,2745,2574,2840,2570,2938,3113,3048,3682,2786,2032,3167,2577,2504,3359,3110,3359,2850]),(70570,[3827,3924,3826,3334,2502,2004,2858,2490,3689,2617,3122,2960,1859,3645,1824,2706,1656,1384,2265,1601,2139,2637,3959,3327,825,3590]),(71942,[2430,2558,2929,1247,4002,3184,2001,2581,2488,2868,1889,2331,2561,4088,4516,2331,1898,1801,3763,3554,3487,2387,3956,1304,2656,3132]),(70922,[2622,2123,2556,889,3812,2567,2227,2071,1952,2878,2763,1849,2855,3367,3480,1961,2226,1955,4393,2928,2705,3249,4716,1281,3840,3657]),(78343,[1526,4027,3489,2502,2296,3263,3596,1962,3323,3903,3455,1249,2959,4033,1653,3332,3285,3766,3467,2028,3551,4142,1997,2768,3537,3234]),(76204,[2217,2607,3506,3317,3122,3481,2900,4395,2712,2734,2367,4177,3994,2612,1251,1865,1978,4290,2074,2473,4093,1867,4119,2649,3447,1957]),(63512,[4806,3634,1676,1796,1604,2157,1777,2684,2193,1878,2263,2475,3601,2132,2276,3101,2012,2403,1686,2862,3860,3314,1485,1273,2872,1692]),(66876,[3412,388,3163,4322,1735,2007,3064,1524,2513,3022,2093,3990,2381,3266,3148,1877,1903,3209,2824,2933,1740,2262,1752,1810,3331,3207]),(78021,[2955,2630,5474,3339,2737,3637,1756,3546,2671,3017,3678,2455,3288,660,3874,3971,3745,2562,3224,3705,2264,2621,2262,2230,2163,3557]),(66512,[2915,2034,2572,2071,2761,2820,4306,3689,3033,2485,2936,1722,3914,2082,3587,1006,3887,1889,3719,1633,1666,2333,1909,3233,1904,406]),(64177,[1293,3771,2448,2378,3198,2605,2345,3304,2425,2590,2464,1679,1610,1453,2048,656,2078,2848,1310,4521,1641,3197,1746,3766,3337,3466])]
private def n2_4 : LNR := [(72970,[2960,2699,2637,3157,2645,2219,2543,3222,2672,2379,2321,2473,2135,2924,2781,2895,3859,2693,2712,2746,3247,2557,3187,2893,3347,3067]),(68634,[3650,3053,3565,2686,3235,2206,2462,2826,3356,2086,4139,2359,1886,4122,1385,3095,1811,1809,1625,1410,1824,2761,3540,2867,1703,3173]),(70814,[2733,1734,2314,1274,4004,3789,1821,2370,3032,3307,1953,2488,2445,3736,3794,2374,2097,1499,3440,3570,2555,2806,4147,1305,3200,3027]),(69250,[1735,2147,2541,3338,3086,2494,2783,1036,1626,1843,2572,3261,3458,2355,1173,3954,2512,2019,3445,3986,3128,3170,3686,3550,2672,1680]),(78561,[2348,4111,3087,3181,2821,3466,3647,2048,2211,4239,3176,2561,2940,4173,2829,2675,3514,2513,2497,2459,3541,4803,1903,2181,3452,2185]),(73677,[2729,2507,3633,1867,2495,3086,2610,3709,2609,3290,2328,4556,2426,1970,2238,1798,2496,4944,2248,2170,3190,3400,4230,2707,2709,1732]),(67790,[4662,4058,1861,2758,2668,1865,2869,2792,3104,2772,2487,2406,2621,1105,2121,3477,1720,2910,3109,3399,3326,2371,2234,784,3044,1267]),(71608,[2110,4006,920,2765,2615,3578,1727,2891,2006,2640,3579,3462,3083,3842,2765,3329,3391,4126,3572,2297,1524,1196,2426,2577,2024,3157]),(80299,[3077,3199,4948,2328,2024,3820,2082,2402,3338,2842,4075,3032,4026,1142,3523,3938,3685,2670,3102,3142,2732,2362,2680,2944,2949,4237]),(65506,[2661,1985,3173,2282,2468,2432,3821,3101,3273,3193,2366,1572,3971,2478,3256,1086,4126,1712,2933,1817,1896,1535,2404,3492,2092,381])]
private def n2_5 : LNR := [(73472,[3135,2469,2450,2775,2698,2779,2859,3316,3049,2879,1980,2757,1958,2969,2476,3143,3782,2760,2629,2832,2963,2656,2877,2994,3073,3214]),(73672,[4140,3454,3529,2942,3691,2654,2922,3654,3342,1806,3683,3058,1797,3862,2449,2955,1444,1934,2045,1816,1481,3734,3473,3400,1662,2745]),(67856,[2898,835,2367,3654,2261,1855,3727,1318,3040,1539,3128,3398,2785,3113,3389,2073,2900,3595,2013,2557,1834,3505,1849,1382,3295,3546]),(70062,[1678,1837,2535,2899,2820,1830,2746,1927,1842,2386,2322,2755,3431,2855,1852,4514,2584,2528,2983,4406,2238,3600,3596,3982,2398,1518]),(79796,[1711,4379,3365,3380,2829,2876,3695,2519,2596,4402,3602,2961,2712,3851,2958,3007,3368,2413,3049,2422,3833,4139,1720,2271,3565,2173]),(71947,[2119,2249,3379,2301,1775,2838,2365,3673,2867,2912,3031,4419,2910,2153,2064,1577,2709,4096,2289,2018,4002,3095,4576,2351,2595,1584]),(67777,[2323,1788,1480,3367,2501,3785,2897,2660,2426,3830,2496,1766,2409,1605,3624,3128,814,2494,2220,1167,3697,2580,2612,4190,2738,3180]),(67477,[1908,4619,873,3343,2357,3845,1359,1735,2270,2534,2679,3533,2532,3097,2994,2841,3513,3255,3135,1953,1668,1351,3132,2484,1980,2487]),(76135,[3114,2641,5046,3482,2544,3435,1344,2786,2512,3377,3338,2436,3972,950,3711,3843,3739,2421,2033,3241,1983,2321,2819,2461,2592,3994])]
private def n2_6 : LNR := [(73580,[2709,2882,2450,2864,2280,2580,2963,3872,3042,2357,2039,2829,2599,2879,2683,2845,3346,2360,3025,2775,3100,2818,2794,2945,3218,3326]),(63149,[4921,2810,2743,2234,1893,2661,1436,2742,2877,2411,1786,2149,3115,2429,1374,3003,1602,2721,3076,2873,2861,2494,850,1402,3083,1603]),(70821,[2860,1543,2557,4250,1971,2297,4598,2008,3395,2349,2492,3622,2630,2703,3909,2429,2209,3652,2338,3233,1317,2705,2338,1361,2877,3178]),(70656,[1551,2206,2805,2860,2861,2081,2877,1649,2421,2058,1823,2711,3599,2772,1762,4741,2449,2585,3063,4377,2762,3296,3303,4075,2100,1869]),(78151,[1825,3651,3515,3086,3472,2688,2985,2121,2670,4311,3382,3097,3418,4178,2737,3347,3219,2298,2552,1925,3654,3864,1179,2335,4270,2372]),(65100,[1994,3763,2673,1710,2955,2038,2996,2409,2401,2722,3110,3000,884,1676,2615,678,2289,2342,1802,4696,2656,2185,1749,3799,3053,2905]),(69967,[3128,1650,1571,3339,1852,3571,2588,2708,1820,3620,3260,1660,1616,2286,3892,3151,1418,3084,2622,1654,4037,2693,2718,4444,2658,2927]),(68674,[2004,4395,1140,3253,3153,3822,1929,2104,2042,2253,2411,3597,2571,3000,2758,3204,3485,3733,3388,1338,1333,1298,2776,2560,2075,3052])]
private def n2_7 : LNR := [(73094,[3328,2624,2439,2914,2518,2694,3008,3370,1972,2705,2567,2600,2460,3142,2508,2713,3825,2776,2540,3023,3320,2431,3031,2722,2854,3010]),(71984,[4209,3320,3742,2786,3469,2534,3215,3540,2689,1902,3393,3092,1997,4001,2205,2658,1283,1465,2245,1658,1664,3335,3509,3281,1397,3395]),(70883,[2740,2077,2660,1083,3154,3388,2001,2494,3101,3012,2325,2280,1889,3841,4807,2593,2048,1808,3384,3905,2959,2627,4232,1354,2783,2338]),(72755,[2567,2230,2190,705,3690,4171,2817,2574,3128,3498,2295,2002,3198,3733,3946,2609,2002,2051,3131,4306,2610,2440,4075,1048,2632,3107]),(79077,[1824,3914,3841,2772,3381,3133,3506,2413,2810,4160,2931,2176,2458,4119,2746,3375,3401,3126,2843,2076,3290,4644,1213,2441,3879,2605]),(76244,[2167,2109,3315,2284,3204,3530,2325,3840,3779,3189,2175,4860,3100,2303,2184,2261,2660,4944,1561,2212,3655,3194,4064,2955,2875,1499]),(63949,[4369,4182,2512,1792,2245,690,2080,2600,3071,2045,1272,2072,3138,1925,2455,3793,1686,3161,2514,2246,3857,2387,1505,1470,2985,1897])]
private def n2_8 : LNR := [(71928,[2893,2511,2430,2993,2490,2188,2680,3345,2789,2654,2215,3015,1893,2775,2549,2878,3705,2397,2958,2566,3130,2792,2870,2872,3190,3150]),(72402,[3586,3561,3702,2736,3096,2231,2942,3113,3894,1978,3834,2602,2007,3787,1701,3127,1513,2062,2257,1572,1800,3160,3646,3200,1618,3677]),(69628,[2094,2223,2999,558,3136,3314,2731,2733,2450,2379,2211,2282,2417,3602,4080,2455,1809,1814,4258,2961,3282,2500,3912,1128,2845,3455]),(69405,[1790,1952,2621,2761,2817,2733,3235,1287,2020,1676,2468,2853,3138,2701,1129,4525,2788,2126,3231,4333,2694,3168,3337,3951,2430,1641]),(78231,[1723,4031,3173,3016,2897,3590,3734,2196,2549,4135,3321,2813,3041,4568,2599,3064,3470,2190,2128,2511,4016,4096,1375,2264,3376,2355]),(72488,[2259,1869,3528,2231,2592,2864,1879,3408,2837,3262,2926,4694,3163,2349,1849,1679,2402,4801,1853,1986,3946,3105,4005,2605,2768,1628])]
private def n2_9 : LNR := [(72563,[2875,2247,2256,2855,2961,2541,2871,3753,2933,2552,2080,2972,2352,2915,2610,3112,3582,2348,2769,2502,3007,2734,2646,2854,3119,3117]),(73926,[3995,3414,3565,3204,3511,2438,2912,3595,3434,2356,3776,3250,2720,4019,2271,2866,1146,1491,1902,1905,1333,3026,3500,3390,1897,3010]),(70519,[2632,1514,2267,4307,1914,2315,4161,1516,3268,1791,2520,3253,3130,3180,3471,2028,2710,3906,1838,3355,2325,3161,2369,1440,2217,3931]),(72325,[1666,2418,2527,2617,2509,1572,3317,2318,1530,2497,2446,3512,3802,2326,2061,4180,2448,2368,3845,4219,2400,3817,3524,4293,1926,2187]),(77629,[1755,4121,3574,2668,2575,3028,3564,2164,2659,4615,2912,2509,2985,4362,2699,3090,3351,2554,2903,1934,3385,4437,1282,2266,3606,2631])]
private def n2_10 : LNR := [(75709,[3293,2511,2384,2742,2687,3112,2886,3411,3597,2451,2487,3013,2449,2830,2657,2898,3605,2748,3255,2822,2908,3033,2537,3083,3095,3215]),(62953,[4139,3869,2044,1534,1538,1349,2079,2826,3111,1637,1880,2089,3512,1762,2317,3957,1853,2913,1977,2293,3521,2867,1515,1256,3178,1937]),(70834,[2577,1808,3149,4607,1530,1668,3434,1936,3038,1606,1933,3169,3356,3649,4215,1713,2080,4026,2349,3246,2003,2996,2163,2101,2864,3618]),(73068,[2656,2285,2686,2140,2659,1861,3344,1651,1065,2276,2393,3622,3416,2832,1766,4150,2972,2476,3635,4551,2590,3445,3513,4352,2478,2254])]
private def n2_11 : LNR := [(70132,[2955,2297,2335,3142,3250,2164,2452,3317,2324,3088,2203,2637,2382,2901,2403,2720,3585,2199,2562,2727,3135,2618,2787,2445,2507,2997]),(70172,[3207,2971,3651,2443,3274,2238,2958,3745,3225,2074,4397,2798,2225,4295,1726,3292,1084,2050,1871,1703,1825,2465,3104,2665,1489,3397]),(70321,[2057,2764,2980,2237,3046,3306,1660,2441,2941,1491,1708,2184,2280,3489,4225,1692,1918,1795,4471,3033,3205,3113,4637,1462,3480,2706])]
private def n2_12 : LNR := [(70881,[2351,2509,2360,3155,2713,2336,2584,3447,3437,3039,2205,2651,2500,2490,2314,2745,3217,2215,3059,2694,3159,2612,2613,2511,2491,3474]),(74726,[3800,2933,3512,3499,3779,1898,2235,3425,3401,1851,4532,2549,2381,4839,2177,2883,1953,2205,2179,2663,2397,2423,3297,3336,1652,2927])]
private def n2_13 : LNR := [(73144,[2763,2376,1829,3014,2842,2533,2663,3385,3492,2921,2729,3127,3131,2391,2443,2753,3020,2184,3189,2663,2956,3105,2611,2772,2876,3376])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2737 194770394 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2737 194770394 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2737 194770394 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,3,4,5,6,7,8,10,11,12,13,15,16,17]
private def cSh3 : List (List Nat) := [[11,1,0,2,3,4,5,7,8,9,10,7,11,10],[1,11,0,4,5,6,2,9,10,11,7,10,9,8],[0,0,11,3,4,5,6,8,9,10,11,11,10,9],[2,4,3,11,0,1,1,2,3,4,5,7,8,9],[3,5,4,0,11,0,1,6,2,3,4,11,7,8],[4,6,5,1,0,11,0,5,6,2,3,10,11,7],[5,2,6,1,1,0,11,4,5,6,2,9,10,11],[7,9,8,2,6,5,4,11,0,1,1,2,3,4],[8,10,9,3,2,6,5,0,11,0,1,6,2,3],[9,11,10,4,3,2,6,1,0,11,0,5,6,2],[10,7,11,5,4,3,2,1,1,0,11,4,5,6],[7,10,11,7,11,10,9,2,6,5,4,11,0,1],[11,9,10,8,7,11,10,3,2,6,5,0,11,0],[10,8,9,9,8,7,11,4,3,2,6,1,0,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(3,7,11,20000),(3,8,12,20000),(3,7,11,20000),(3,8,12,20000),(4,7,12,20000),(4,7,12,20000),(5,10,11,20000),(5,10,11,20000),(6,9,11,20000),(6,9,11,20000),(3,7,11,20000),(4,7,12,20000),(4,11,12,20000),(4,11,12,20000),(3,7,11,20000),(4,7,12,20000),(3,8,12,20000),(1,8,13,20000),(1,8,13,20000),(3,8,12,20000),(6,9,11,20000),(6,9,11,20000),(5,10,11,20000),(1,8,13,20000),(1,8,13,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(3,7,13,20000),(3,7,13,20000),(4,10,12,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(4,13,13,20000),(4,13,13,20000),(3,7,13,20000),(3,7,13,20000),(6,8,12,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000)],[(3,8,13,20000),(3,8,13,20000),(4,7,13,20000),(4,10,11,20000),(4,10,11,20000),(4,7,13,20000),(6,8,11,20000),(6,8,11,20000),(4,7,13,20000),(4,7,13,20000),(3,8,13,20000),(6,8,11,20000),(6,8,11,20000),(3,8,13,20000),(4,10,11,20000),(4,10,11,20000)],[(5,8,10,20000),(5,8,10,20000),(5,8,10,20000),(5,8,10,20000)],[(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(61793,[2054,1398,2015,2102,2113,2218,2133,1637,1823,2073,2235,1935,1690,1746,1915,2185,1463,1967,1715,2449,1798,1967,1960,1778,2106,2306,1739,1377,2051,1888,2127,1830]),(61388,[2597,1715,3326,1668,1490,2159,831,1801,1265,2083,2061,1682,2530,2366,2267,1164,1469,1334,2540,1340,2436,1912,2651,2703,2272,1581,1291,1306,1698,2072,1141,2637]),(60909,[1493,2029,734,1931,2396,2294,913,2134,2112,1967,991,1867,2654,1060,2685,1975,1873,2008,1992,2355,824,1483,2744,2841,1944,1688,2544,2065,1867,1162,2547,1737]),(52083,[1875,2451,1528,1505,1603,550,1685,2008,1700,2054,1126,1632,982,943,2318,1196,959,2724,2025,2018,2836,1347,1205,972,1988,2044,697,1663,1519,734,2322,1874]),(60818,[747,1967,2847,2196,1663,2486,785,2385,2163,2086,1966,1508,901,1296,1658,1278,2724,2776,2456,1892,1661,2293,1705,1225,1153,2949,2671,1991,2361,2051,1077,1901]),(54157,[1758,1632,1957,1752,1593,1866,1116,1217,2595,354,2853,1845,1461,1662,1918,1690,2774,1236,675,2097,2325,2005,2199,1980,1334,1337,1519,1559,756,1592,2137,1363]),(57595,[1038,1000,1213,1930,1419,1511,2883,2454,2053,2093,848,2591,1469,2047,1694,1916,1947,1732,2750,1631,1232,3036,2514,1728,1673,808,1094,1213,1387,2715,1976,2000]),(61071,[2001,2843,1650,3647,2157,2291,1943,1653,1937,2230,1736,1795,3091,1368,1949,2112,1266,1285,1601,1251,2534,2688,1015,1323,1585,1772,2099,2129,1402,2054,1417,1247]),(62148,[2406,1488,1935,2925,2782,535,1631,2483,1990,1372,1615,2544,2185,3046,728,2003,2311,1675,1768,2014,2145,1279,2317,1533,2022,1840,2486,1878,2756,1051,1497,1908]),(60667,[849,1635,1243,1876,2182,1363,2429,2012,924,2068,2990,1814,1505,1808,2095,2335,1938,1287,1639,1696,1821,1789,846,2844,2449,1685,1887,3066,2140,1873,1510,3069]),(57190,[2719,1956,2330,624,2465,1960,2765,1783,1885,2540,1161,789,1484,2289,1453,1307,1780,697,1763,1938,1399,1497,1399,1388,1837,1828,3311,1991,855,1974,2398,1625]),(63858,[1823,2640,2462,2965,1384,1892,3031,1490,1958,2522,2036,2482,3131,849,1963,2101,1840,1265,1936,1417,2933,2219,1634,2241,995,1578,2374,2136,2072,1950,1850,689]),(60847,[1764,2230,2406,1023,2096,2530,2529,1855,2005,918,1234,2411,2161,2548,2971,2213,1558,2955,637,789,1370,1416,1857,1212,2050,1674,1886,2060,2792,2303,1634,1760]),(58809,[2767,2447,2021,871,2608,2015,2659,877,1931,2917,1579,761,1223,2481,1325,868,2530,1150,1935,1917,1137,2393,1858,1367,2118,1646,2419,2166,1665,1551,1860,1747])]
private def n3_1 : LNR := [(60627,[2186,1453,2070,1892,2355,2015,1958,2212,1690,1787,1986,1645,1652,1814,1809,2618,1727,2097,2045,2103,1862,1980,1867,1711,1936,2300,1753,1666,1648,1705,1557,1528]),(62096,[1664,1980,748,1629,2182,2688,1351,1697,1918,2147,1491,2890,2808,1324,2481,2026,1892,1309,2460,2260,980,1311,2683,2216,2143,2613,2237,1971,1578,785,2357,2277]),(60753,[1540,2142,1998,2275,1721,2191,1660,1267,2238,835,3049,2879,768,2351,2349,1596,2883,1662,1103,2662,2473,2214,2158,1934,2152,1439,1288,2053,569,1776,2330,1198]),(54651,[1362,604,473,1972,1217,2106,2377,2494,2004,2073,604,1918,1453,1524,1418,2015,2127,1335,2105,1318,1614,3145,2141,1740,1806,873,1139,1479,1835,2608,1742,2030]),(58809,[2885,2208,743,1109,857,1726,1656,2023,1859,1815,2995,1876,2529,2228,1429,1749,1573,3134,2148,2308,1431,1464,1550,2027,1076,1203,1998,2180,2031,2437,1156,1406]),(52970,[1659,1643,1895,875,1864,336,1441,1574,2100,1979,1024,1575,1670,834,2802,1216,1205,2340,1905,2127,2880,1171,1279,1284,2040,2160,1074,1613,2009,1287,2584,1525]),(59058,[1077,1814,1873,1964,1582,803,2722,1719,726,1736,2580,1154,1563,1884,2294,2386,1921,1388,1314,1807,1418,2257,1141,2705,1737,2183,2082,2820,1688,1697,1785,3238]),(58592,[2872,2509,1789,1124,2720,2257,2694,1284,2215,2318,1724,996,1145,2087,1295,959,2454,1070,2517,1840,1084,2021,1042,1290,2265,1299,2633,1964,1616,1571,2148,1790]),(60836,[1818,2258,2494,1361,2779,2614,2385,1949,1399,927,1419,2128,2693,2119,2044,2110,1759,2551,930,1076,1398,1140,1564,1253,1552,1619,1093,1817,2414,2859,2921,2393]),(62084,[1358,3056,2145,3380,2262,1727,1814,1817,2185,2488,2225,2141,3035,1535,2262,1891,1087,1388,1770,1303,1899,3068,1007,1716,1400,1853,2318,1738,1790,1997,1934,495]),(58692,[2427,2282,2166,747,2824,1588,2583,1293,2563,2581,1473,633,1434,2218,1501,984,2190,490,2130,2195,1355,1570,2246,1505,1890,1820,2627,2165,1597,2618,1674,1323]),(60673,[1405,1157,1566,2432,1781,778,2070,2074,1277,2729,3112,988,1773,1330,2729,2683,2583,1347,1323,1414,1456,1284,1446,2132,2194,1596,2236,2512,2261,1820,1947,3238]),(64758,[2160,1941,2397,2568,2183,664,2343,2386,2041,1706,1171,3229,2178,2580,233,1980,2355,2197,1750,2266,2817,1420,2576,1948,1815,1440,2681,1999,2757,915,1693,2369])]
private def n3_2 : LNR := [(58553,[1993,1371,1954,1916,2198,1986,2041,2092,1746,1761,2253,1794,1615,1637,1734,1834,1346,1905,1718,2192,1576,1750,2094,2079,1924,2203,1727,1398,1801,2041,1353,1521]),(61174,[939,1457,3039,2152,1233,2723,1334,1200,2347,1915,1671,1336,1954,1138,1590,1230,2766,3012,2378,2314,1800,1962,1945,1116,2323,2169,2335,2702,2326,1958,790,2020]),(58653,[1631,1944,2129,1836,1666,2017,1594,1778,2227,555,3240,2757,1133,1842,2184,1622,2871,1547,1097,2452,2309,2248,2051,1738,1991,834,1460,2345,353,1504,2391,1307]),(57039,[1095,930,1813,1951,1245,1728,2494,2332,2054,2620,944,2144,1470,2769,1727,2130,1709,1821,2344,1650,1308,3063,2459,1444,815,1090,924,1909,1506,1900,1935,1716]),(60940,[2429,2795,416,1063,277,1547,1614,2145,2270,2080,3026,1959,2226,2328,1144,2226,1776,2725,2218,2174,1692,1633,1481,1869,1533,2213,2001,2085,2083,2728,1585,1599]),(62481,[2120,1772,1839,2714,3038,451,1459,1811,1861,1356,1396,2397,2429,2949,431,1882,2497,2422,1797,2073,2084,1869,2274,1913,2271,1876,2086,1847,2239,1462,1526,2340]),(59535,[800,1547,2007,2239,2049,891,2511,1929,945,1870,2905,1498,1840,1684,2214,2287,1850,1098,2025,1832,1493,1163,914,2420,1536,1856,2144,2938,1568,2123,1917,3442]),(56171,[2138,2247,2173,951,2725,2081,2491,920,2379,2126,1310,979,1442,2303,1232,1574,1840,654,2553,2172,1207,1347,1056,1312,2219,1223,2624,1847,1690,1935,2006,1415]),(59703,[1534,2669,1849,1064,2429,3063,2519,2485,2034,879,1520,1843,2283,2097,1631,1712,1322,2278,234,746,1628,2074,1725,1164,1888,2299,1219,2208,2618,1982,2227,2480]),(60176,[1880,2326,2162,1348,2547,2406,2123,2218,2076,2039,1887,1513,2344,1863,2131,2499,2099,2697,164,239,1453,1322,2354,1147,1988,1573,1083,1702,2387,2238,2226,2142]),(57191,[2515,2544,2079,1031,2456,2038,2238,1776,1596,2439,1587,1733,1162,1714,1245,1039,2446,295,2015,2122,1097,1820,1042,1537,1936,1233,2758,1829,2401,2099,2098,1271]),(62276,[1205,1746,1595,2299,1773,1017,2436,1674,908,2223,2375,1576,1550,2415,3732,2385,2027,1495,1542,2458,1634,1727,1224,2004,1858,1851,2456,1956,2302,2096,1300,3437])]
private def n3_3 : LNR := [(57404,[1853,1472,1408,2161,1791,2027,1985,1924,924,1428,1733,1525,1805,1773,1581,1805,1848,1993,1707,1809,1980,1901,1942,2009,1906,1992,1948,1778,1985,2064,1902,1445]),(60255,[1220,2596,1538,1543,2077,2033,775,2256,1593,2538,992,1743,2448,1512,2269,3112,1737,1767,2359,2280,742,1488,2563,2714,2352,1477,2436,2163,1717,928,2136,1151]),(63246,[2436,2082,2940,1203,1881,2540,744,2289,1356,1821,1994,1218,2062,2543,1928,1686,975,1473,2366,1446,2985,2780,2395,2736,2020,1460,1690,1592,1970,1907,1826,2902]),(66335,[2618,1707,2667,1278,1837,2176,1060,2550,1496,1813,2419,1579,1966,2618,2632,1667,933,1932,2910,1493,2830,2725,2822,2355,1741,1293,2307,2376,1875,2162,2276,2222]),(57831,[1758,1948,2090,1143,1444,570,2539,2168,1885,2278,1094,2360,2131,740,2000,1343,1594,2034,2102,1966,3590,1251,1411,1744,1909,2153,1598,1634,2110,1123,2679,1442]),(62350,[775,1641,2862,1946,1307,2575,1802,1837,2338,1300,1259,1766,1404,1820,2698,1338,2356,2685,1874,2797,1803,1980,1839,1128,1765,2181,3191,1842,2945,2103,933,2260]),(61842,[1920,1635,1631,1429,1581,2089,1385,1609,2510,967,2516,2169,1859,1810,2269,2576,3597,1332,1052,2514,2873,2451,2228,1690,2247,1756,1761,1825,1019,1552,2453,1537]),(56635,[1724,514,1726,1968,528,1844,2160,2596,2331,2329,868,2975,1904,2082,1944,1749,2027,1630,2274,1296,1063,2112,1518,2003,2296,956,1272,970,1381,2376,2146,2073]),(62861,[2249,2678,2025,3670,2102,2158,2359,1205,2146,2272,2123,2116,2955,1459,2334,2217,1327,1544,2016,1297,2323,2574,1049,1563,1364,2133,2037,1514,1254,2081,1386,1331]),(62263,[2600,1716,2087,3017,2471,665,1674,2075,2471,1444,1608,2165,2015,3338,863,2059,1934,1716,1818,1880,1784,1273,2361,1547,2007,2450,2022,2198,2650,1010,1458,1887]),(59183,[893,1711,2146,2194,1740,555,2609,1785,1228,2094,3118,1157,1653,1772,2225,2490,1948,1264,1540,1728,1320,1663,1106,2374,1594,2241,1875,2706,1713,1726,1725,3290])]
private def n3_4 : LNR := [(60440,[1974,1370,1947,1929,1749,2180,2354,1705,1776,1517,1998,1333,2260,2089,1841,1769,1856,2184,2147,1915,2006,2056,1966,2038,1851,2034,1915,1818,2049,1277,2049,1488]),(61598,[1365,2846,1106,1592,1483,2592,1607,2093,2047,2367,910,2339,2598,1787,2286,2542,1619,1653,2177,2034,1172,1052,2973,2210,2229,2922,2413,1963,483,722,2214,2202]),(67975,[2916,2054,2813,1086,2090,2385,997,2497,2038,1961,2430,1948,1974,2268,1787,2124,1364,1370,2424,1332,3116,2931,2132,2796,2157,2157,1533,1522,1963,2207,2169,3434]),(62176,[2847,2391,609,1174,1100,1582,2013,1900,1885,1975,2335,2206,2227,2914,2846,1822,1987,3190,1729,2644,1643,1588,1535,1465,1292,1489,2195,1717,2459,2701,886,1830]),(52901,[2151,1761,1865,1404,1549,379,1173,866,1716,1514,1068,1817,1652,896,2348,1393,1411,2126,2304,1930,2837,1193,1569,1040,1732,2216,972,1720,1858,1707,2918,1816]),(58930,[1016,1268,2788,2533,836,2732,643,2214,2570,1755,1932,2250,1232,1674,1555,1520,2237,2300,2260,2054,1365,1583,721,1217,1845,2729,2481,1577,2684,1848,1314,2197]),(58813,[1975,1612,1874,1977,1932,2144,1367,1548,2721,1956,3218,1295,1269,1445,2432,2530,3286,1831,153,2133,2294,1714,1922,1710,2260,763,1319,1923,1126,1426,2170,1488]),(59754,[1225,2296,2429,1263,2797,3023,2676,2065,1511,712,1522,2487,2166,1945,2009,2110,1506,2202,992,609,1446,906,1561,1571,2136,1722,1058,2061,2656,2627,2370,2095]),(60262,[1834,2774,2049,3594,1949,1903,2210,1214,2309,2147,1875,2197,3003,1399,2044,1677,750,1270,1632,1188,2401,2802,1070,1550,1363,1528,2370,1943,1202,2268,1516,1231]),(63699,[2062,1919,1900,2959,3103,206,2054,2309,2207,1409,1632,2759,1859,2852,192,1887,2243,2283,1748,2109,2182,1525,2404,2684,2122,1534,2213,2065,2329,1473,1285,2191])]
private def n3_5 : LNR := [(60706,[1878,1462,1800,1829,2172,1770,1893,2200,1487,1880,1950,1834,1651,1712,1732,2072,1756,2107,1623,2150,1792,2059,2063,1967,2025,2432,2155,1335,1786,2445,2096,1593]),(61555,[2233,2450,1118,2055,2171,2665,1399,2630,1795,2096,1030,2121,2672,847,2427,2328,1783,1307,1867,2765,698,1542,2459,2271,1738,2167,1966,2139,1825,558,2241,2192]),(57926,[1444,1132,1469,2246,1031,1806,2603,2549,2601,1981,937,1502,1496,2112,1616,2412,2450,1454,2780,1755,1481,2495,2375,1616,1338,1063,518,1347,1874,2337,2152,1954]),(60585,[2577,2086,593,1148,588,1914,1741,2027,1970,2474,2905,2589,2509,2352,1646,1763,1832,2982,2009,2384,1723,1561,995,2236,1847,1223,1871,1675,2094,2261,1377,1633]),(55813,[1836,1315,1464,1726,1869,978,1597,1865,2358,2801,1608,1520,1365,1047,2438,752,1299,2398,1862,1867,2941,1220,1610,1230,2085,2124,944,1965,2116,1156,2726,1731]),(64037,[870,1762,3295,2181,1063,2699,2438,1912,1968,2011,1710,1908,1872,838,1403,1619,2896,2943,2438,2425,2581,1487,2220,1297,1914,1711,3031,2017,2516,1754,1125,2133]),(55720,[3048,2355,1916,974,2373,2205,2622,1177,1680,2097,1127,1206,814,1888,1244,1205,2480,841,1976,1724,1398,1954,832,1507,1680,1655,2837,1712,1354,1778,2080,1981]),(59408,[1274,2432,1756,1173,2825,3017,2690,1829,1973,1029,1808,2471,1839,1986,1975,2163,1262,2421,959,539,1699,1397,1864,1363,2351,1702,1181,2047,2463,2133,1806,1981]),(62413,[1841,2740,2224,3714,1941,1763,2015,1540,2245,2126,2194,1736,3258,1883,2078,1835,1504,1579,1949,994,2042,2491,957,2016,1781,1765,2314,1238,1839,2080,2145,586])]
private def n3_6 : LNR := [(57097,[1805,1396,1687,1893,1993,1974,1485,1581,1112,2097,1835,1752,1807,2133,1572,2049,1823,1495,1763,1918,1921,1874,1809,1874,1650,2311,1957,1461,1793,1951,1918,1408]),(60579,[2250,1471,2420,2363,1311,2616,1850,1959,2293,1069,2694,2385,1579,2304,2548,1517,3079,1756,1257,2300,2196,1511,1334,2204,1936,1463,1449,1676,551,1343,2502,1393]),(58856,[1251,853,1580,2050,1477,1873,2243,2619,2397,3287,1562,1773,1870,2228,2213,2198,2179,1935,2057,1035,1040,2502,2675,878,1950,933,651,1546,1890,2219,2065,1827]),(60195,[2323,2583,1572,1075,530,1556,2425,1931,2119,2654,2736,2607,2932,1811,1131,1677,1707,2193,1632,2628,2123,1070,1956,2015,662,1729,1859,1705,2316,2398,1124,1416]),(58561,[2072,1994,1466,1821,1396,1028,1684,2418,2488,2238,839,1317,982,1515,3058,1637,1723,2318,1897,2015,3149,1176,1132,1930,2023,2697,1697,1350,2418,1267,2314,1502]),(59469,[640,1532,1591,2123,2055,1142,2280,1706,1345,2388,2661,1706,1241,2149,1738,1953,1702,1774,1351,1778,1669,1519,849,3266,2179,1655,2001,3142,1766,1821,1476,3271]),(59618,[2522,3027,1871,1359,2742,2180,2982,1416,1584,2157,1657,931,1062,1682,1453,565,2626,933,2352,2136,1227,2044,1831,1442,2426,1542,2065,1795,1705,2161,2297,1846]),(57744,[1673,2375,2166,1332,2628,2676,2201,1558,1590,967,1414,2097,1824,1998,1935,2844,1346,2515,928,355,1780,465,1850,1389,1645,1507,1647,1981,1953,2762,2242,2101])]
private def n3_7 : LNR := [(58459,[1894,1423,1803,1927,1778,1872,1852,1650,1634,1940,2084,1714,1491,1962,1656,2389,1572,1866,1794,1810,1915,1765,2023,2043,1926,2443,2053,1422,1908,1967,1756,1127]),(60904,[1986,2342,1155,1674,1691,2111,1190,1880,1678,1861,901,2582,2291,1352,2358,2134,2073,1721,1824,1978,758,1600,3142,2718,1744,2691,1943,2889,1570,1041,2257,1769]),(60564,[2726,2327,2867,1442,1254,1831,532,1800,1582,1759,2467,1651,1676,2011,2018,1966,905,1141,2487,1039,2464,2466,2622,2363,2009,1265,1744,1545,2070,1844,1772,2919]),(64599,[2618,1918,2697,1397,1723,1846,819,1664,2678,1835,2313,1823,1607,2032,1755,2049,765,1761,2804,1275,2847,2197,2687,2729,2264,1289,1937,2262,1985,2443,1770,2810]),(56276,[1768,1873,1905,1617,1940,860,1811,1498,1995,2481,910,1760,1248,1199,2738,1220,1312,2577,1912,2404,3118,1364,1173,1356,2169,2214,998,1356,2135,955,2446,1964]),(62367,[874,1771,2752,2336,1681,2821,1420,2155,2283,1836,2045,1780,1242,1335,1631,1038,2712,2961,2511,1878,1809,2051,1703,1373,1159,2930,2539,2136,2144,2015,1124,2322]),(58858,[1480,2014,2118,1705,1836,2073,1402,1771,1947,625,3031,2803,1301,2024,2177,1919,2826,1602,1115,2696,2437,2043,1760,1495,2450,1195,1500,2293,229,1650,2284,1057])]
private def n3_8 : LNR := [(59885,[1770,1469,2036,1623,1633,1737,2138,1732,1737,1713,2023,1631,1840,1959,1546,2368,1665,1991,1844,1802,1817,2311,1891,2106,2232,2453,2164,1523,1712,1816,2120,1483]),(62316,[1657,2807,1470,1910,2042,2443,1123,1560,1933,2708,828,2247,2148,1722,1895,2463,2021,2294,2170,2027,727,1526,2515,3138,1679,2241,1878,2568,1485,808,2486,1797]),(63022,[2284,2647,2643,1564,1587,2329,1021,2268,1403,1990,2463,1538,1253,2250,2166,1371,886,1164,2523,1406,2965,2552,2894,2979,1995,1472,1480,1452,2216,2028,1646,2587]),(59962,[2720,2565,570,1191,596,1811,1742,2341,1711,1928,2745,1655,2657,2433,1360,1845,1918,2524,2041,2695,1601,1359,1455,1600,1154,2370,1465,1729,2077,2919,1279,1906]),(55005,[1746,1933,1847,1322,1709,490,1450,2253,2043,2265,991,1520,1337,1359,2572,1263,1302,2377,2059,1951,3063,1026,1028,1344,2064,2367,1090,1874,1676,1325,2830,1529]),(59095,[918,1347,3405,2048,1242,2903,1345,1806,2092,1584,1305,1409,2265,983,1688,1268,2626,2323,2760,2134,1796,1566,1508,1589,2529,2157,2000,1917,2359,1703,342,2178])]
private def n3_9 : LNR := [(59616,[2062,1536,1994,2040,1774,1866,2004,1783,1363,1756,1942,1614,1526,1623,1443,1977,1537,2208,1667,2326,1659,2117,2180,2051,2246,2026,1914,1791,1875,2213,2052,1451]),(59551,[1462,2665,1084,2037,1929,2362,1645,1021,1899,1743,1339,2312,2198,1138,2255,2306,1683,2211,2585,2228,533,1221,2887,2570,1421,2297,2157,1680,1081,878,2312,2412]),(55553,[949,928,1366,1929,1191,1902,2486,2754,2334,2243,780,2018,1768,2251,1878,2238,1728,1217,2200,1624,1488,2582,2221,1676,1864,1016,874,1188,1139,2428,1314,1979]),(60526,[2581,2588,603,1356,1065,2008,1757,1904,1694,2544,2699,1855,2678,2740,1386,1945,1846,2496,1951,2728,2113,1293,1394,1713,1299,2150,1336,1459,2091,2376,1047,1831]),(54554,[1530,1420,1579,1164,2119,765,1678,1811,2125,2026,983,1202,1594,1120,2859,758,1335,2414,1993,2159,3247,987,1495,2062,1855,2246,1222,1572,1853,1515,2367,1499])]
private def n3_10 : LNR := [(56571,[1931,1654,1984,1937,1506,1907,1641,1192,1381,1752,1608,1908,1527,2095,1468,2218,1624,1829,1557,1903,1751,1845,1720,1992,1937,2093,1749,2009,2084,1828,1548,1393]),(56209,[1555,1623,1687,1614,2135,2176,1068,1605,2467,548,2906,2264,1503,1850,1887,1601,2835,1682,879,2527,2496,1989,1764,1865,1607,1029,1569,1807,489,1593,2416,1173]),(58127,[1273,713,910,2270,1661,2308,2390,2441,2280,2195,471,1851,1754,2161,1832,2406,2280,1280,2731,1716,1879,2835,1645,2040,1620,655,819,1561,1968,2492,1790,1900]),(57411,[2925,1976,679,1115,1538,1872,1767,2009,1517,1792,3019,1830,2976,2121,1324,1479,2046,2870,2567,2103,1765,1155,1504,1395,732,1720,1427,1578,1819,2375,956,1460])]
private def n3_11 : LNR := [(57931,[2163,1436,1681,2013,1691,1669,1877,1799,1289,1725,1961,1984,1445,1750,1911,1792,1380,2061,1683,1648,1643,2003,2287,1748,2096,2042,2121,2100,1796,1978,1879,1280]),(57084,[1483,2307,1377,1459,2391,1999,901,1656,2076,1862,1176,2248,2366,1096,2105,2142,1432,1997,1995,2497,229,1949,2582,2713,1238,1857,2003,1692,1724,634,1864,2034]),(67541,[2643,2428,2156,1379,1706,2518,1249,2705,2308,1753,2969,1717,1393,2028,2030,2104,1060,1323,2939,1348,2855,2605,2582,2352,2318,1914,2068,1631,2330,2011,2350,2769])]
private def n3_12 : LNR := [(58413,[1984,1174,1839,1916,1880,1757,1886,1715,1495,1740,1958,1777,1820,1736,1618,1598,1426,2069,1851,1772,1653,1725,2126,2316,1996,2116,2047,1689,1789,2488,2008,1449]),(61149,[2213,2220,1487,1524,2027,2114,966,1624,2056,2166,1246,2755,2221,769,2593,2540,1973,1833,2219,2061,411,1798,2532,2700,1561,2498,2210,2355,1694,780,2241,1762])]
private def n3_13 : LNR := [(58466,[1969,1281,1567,2102,1748,1909,1731,1586,1579,1833,1889,2142,1874,1569,1584,1472,1580,1616,1449,1875,1754,2185,2119,1621,2075,2199,1768,1951,2119,2365,2009,1946])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 32 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 2359296 1866 111422592 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 2359296 1866 111422592 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 2359296 1866 111422592 cN3 5 9 = true := by decide
private def cP4 : List Nat := [1,2,3,5,6,7,8,10,11,12,13,15,16,17]
private def cSh4 : List (List Nat) := [[11,0,1,6,2,3,4,11,7,8,9,8,7,11],[0,11,0,5,6,2,3,10,11,7,8,9,8,7],[1,0,11,4,5,6,2,9,10,11,7,10,9,8],[6,5,4,11,0,1,1,2,3,4,5,7,8,9],[2,6,5,0,11,0,1,6,2,3,4,11,7,8],[3,2,6,1,0,11,0,5,6,2,3,10,11,7],[4,3,2,1,1,0,11,4,5,6,2,9,10,11],[11,10,9,2,6,5,4,11,0,1,1,2,3,4],[7,11,10,3,2,6,5,0,11,0,1,6,2,3],[8,7,11,4,3,2,6,1,0,11,0,5,6,2],[9,8,7,5,4,3,2,1,1,0,11,4,5,6],[8,9,10,7,11,10,9,2,6,5,4,11,0,1],[7,8,9,8,7,11,10,3,2,6,5,0,11,0],[11,7,8,9,8,7,11,4,3,2,6,1,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(2,11,13,20000),(2,11,13,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,7,13,20000),(6,7,13,20000),(3,10,13,20000),(3,10,13,20000),(5,8,13,20000),(5,8,13,20000),(2,11,13,20000),(2,11,13,20000),(4,9,13,20000),(4,9,13,20000),(3,10,13,20000),(3,10,13,20000),(6,7,13,20000),(6,7,13,20000)],[(2,11,12,20000),(2,11,12,20000),(6,7,12,20000),(6,7,12,20000),(3,10,12,20000),(3,10,12,20000),(3,10,12,20000),(3,10,12,20000),(2,11,12,20000),(2,11,12,20000),(6,7,12,20000),(6,7,12,20000)],[(6,7,11,20000),(6,7,11,20000),(3,10,11,20000),(3,10,11,20000),(4,9,11,20000),(4,9,11,20000),(5,8,11,20000),(5,8,11,20000),(3,10,11,20000),(3,10,11,20000),(6,7,11,20000),(6,7,11,20000),(5,8,11,20000),(5,8,11,20000),(4,9,11,20000),(4,9,11,20000)],[(4,9,10,20000),(4,9,10,20000),(5,8,10,20000),(5,8,10,20000),(5,8,10,20000),(5,8,10,20000),(4,9,10,20000),(4,9,10,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(388251,[9362,8610,10587,9832,11268,8793,8330,11333,8031,9396,7323,11235,9023,8376,9247,9190,10959,11614,8479,9623,9523,12008,12136,9832,9544,9857,9256,9107,10944,12135,8841,8721,11169,8241,10921,8595,8609,9768,10075,8358]),(360876,[7401,12260,9277,12776,9475,5344,6637,6411,7211,10954,10090,5528,7767,9663,5426,5517,14343,7681,4963,13057,11309,13892,6137,6951,10536,10827,5125,13563,13244,5184,9467,9030,3543,9410,10428,13929,10248,9396,7791,9085]),(382786,[5838,9582,9363,10314,11018,661,12146,14164,11720,14329,9494,10933,12407,12364,10404,14704,6218,6874,9205,6542,10618,11190,7770,10387,8925,7740,10141,12048,5431,10389,11022,7023,11043,8462,7989,5632,13482,5955,7936,11323]),(372295,[12039,11100,3458,8215,11193,10458,9666,9374,3903,6854,9698,10158,17831,9464,9021,7311,5809,11858,7377,14134,3357,6637,10387,9815,11856,10238,11627,10060,7691,9685,6480,10422,8073,11430,9799,9324,6625,7342,9374,13152]),(391116,[7337,13005,10832,6990,14796,12111,14645,4011,4507,6219,10928,7595,8624,13294,7447,12285,13683,9171,10933,10643,12314,8660,5906,14145,10315,12158,9536,9305,6850,9581,11856,7694,15564,5697,8770,9914,8178,9924,6481,9212]),(392627,[6110,7761,8378,7339,6999,14585,5970,11926,12637,11193,11211,10738,7065,9169,8022,9890,5115,12107,10906,15175,12508,6610,11366,6569,11459,14474,8396,10268,10391,8523,10000,3418,11830,8554,8920,12703,17161,8036,10196,8949]),(373847,[5787,7400,13416,6116,7357,8869,10038,7080,13934,13514,11545,10746,9843,7163,11696,9811,10418,7849,12036,13552,4797,11652,7732,7041,9605,9290,9833,8149,8547,10147,6551,14641,11600,9512,3948,13074,4095,9963,11781,3719]),(391130,[15177,8009,13432,12232,8404,10977,10263,4276,11329,7418,5867,9782,11907,5868,13089,11667,13195,7597,8951,8352,10936,7764,13224,8998,10985,8141,5843,12788,5786,7856,9695,6807,10734,17031,10710,8774,9859,5166,11376,10865]),(396986,[11808,6951,8200,3957,8153,8136,6252,10700,9073,7085,10502,9563,5777,10131,13081,13467,7077,5364,9198,6263,10613,8338,11849,11651,9628,10706,14535,15430,14336,9240,7361,14246,12760,11469,10232,12330,10800,12658,7130,10936]),(394431,[8887,7260,7914,11709,12465,10785,9476,3967,12790,12311,12094,8638,11547,7296,8531,9822,10619,6934,11957,8112,11017,6652,10006,7932,10104,10755,13161,3920,17461,7327,12129,13328,9271,6915,15333,4444,10533,8385,13219,9425]),(407357,[12906,12716,11678,7532,5756,9220,12952,12247,8129,10698,10900,9521,10457,8649,12699,5634,7732,17974,12467,9448,17092,10970,8240,9246,6935,7635,12368,10850,7991,6856,9569,11120,6401,7517,10410,7635,8951,11754,13677,12825]),(380516,[8805,7172,11878,10597,12899,9924,6563,6530,12636,12230,9131,7151,14217,9384,8411,12946,7076,5562,11084,8876,10736,4427,9834,11226,11275,6668,9968,3149,14710,10391,10209,11286,4612,2974,14515,7715,10677,10935,11213,10924]),(384206,[10928,5540,9316,6499,9957,8466,9485,11093,9209,5945,9794,10423,5506,11677,16224,7935,4927,6099,6682,7964,11510,9856,8748,11380,9031,10668,10760,12286,13515,6741,9625,14264,12446,12577,12274,9661,9594,13540,2403,9658]),(386422,[12943,3469,14916,14650,7465,9315,11818,7396,15023,5907,8815,4488,8943,8261,7598,6666,13828,10467,8714,8077,9394,4773,14007,11079,8878,11193,9367,13089,3919,10852,9219,9365,10652,13993,11319,8529,8349,6661,9523,13502])]
private def n4_1 : LNR := [(381971,[10632,10887,10887,6923,10311,8527,9494,12268,9670,7591,9414,9790,9137,9776,8493,10671,10120,9679,9054,8935,11134,8314,11430,9396,8643,8080,8554,7725,11241,10703,12122,8971,7236,9987,8328,9845,9301,9319,9938,9445]),(359912,[9973,13943,13658,11695,11222,7918,3495,9924,6527,9491,8274,8747,7956,11171,5665,5942,11614,6698,4939,8831,9763,14970,4442,8040,10245,12968,5732,13714,10696,5754,6618,9401,5452,10390,10626,6371,8606,9662,9972,8807]),(368511,[11671,10491,5115,9586,12458,10374,6674,6271,11195,10599,12060,12160,10806,11557,10418,2220,11569,9258,11587,2985,7053,10922,8842,11493,5090,9055,6390,8896,7496,14058,9384,6534,11168,9639,4902,10947,14138,11349,6341,5760]),(368946,[9571,11645,4840,7774,12892,8607,10957,12692,6275,8473,8057,10541,16592,7924,9687,8125,6214,7881,7722,11321,4221,1688,7990,7627,10941,12007,12536,11065,8768,7730,6259,9413,9174,10227,9215,14401,9139,7345,11190,10220]),(391365,[8328,11358,11616,7270,14182,14565,14260,5800,9139,5404,7399,5539,11397,14395,7229,13557,11915,10033,12257,11401,8477,11524,7559,12868,12293,11961,6452,7812,5064,5843,12397,10330,13544,7961,7349,8990,7247,11182,6410,9058]),(386716,[11321,7461,7842,8859,5567,16107,4368,10693,13754,12498,11687,11919,6666,9161,5475,10890,5321,13401,6181,13267,10835,8138,8734,7584,10754,11236,7790,10914,8323,9223,12332,6703,12405,6041,8986,13357,12879,5577,9283,13184]),(368052,[8549,9750,3757,15554,1636,11884,9383,13544,5993,9340,6933,10781,5394,12531,11084,11661,11668,7573,12582,8978,8814,7834,9858,11249,5007,7807,10182,8243,9446,7013,9739,9107,9842,9188,11005,9908,5396,8518,11118,10203]),(413997,[13459,5343,14222,11268,10722,9622,12779,7031,11865,10100,5286,11131,12613,4289,10303,9137,14547,10730,14348,10930,10172,9364,13919,7602,10284,11856,8652,11915,11201,7930,10082,5847,11190,17321,12704,5989,9864,7841,8492,12047]),(374474,[9770,3834,5920,3775,8210,5293,6046,9142,9067,7848,12202,9293,8330,10093,15647,12546,6115,9852,10309,5705,11371,11197,11061,12070,11241,10601,10061,14495,9298,5300,10249,11969,9086,10408,12095,10720,7714,12320,5679,8542]),(396776,[9120,9014,9769,12008,11877,10581,4808,6516,10947,11534,11072,9719,12732,9411,8346,10546,9946,7488,11004,8424,10439,3632,10060,11703,11971,7743,13490,6681,14858,8349,9616,12168,9481,4373,14866,3916,13250,12887,15016,7415]),(402057,[13619,13941,12928,10648,10129,10392,13251,7533,10066,10322,8092,8732,7663,10242,16000,3813,4876,16352,12017,9604,12420,12746,8409,7286,7703,6330,15086,7635,9943,8006,8615,11267,8612,7487,8695,8767,8592,10163,12113,11962]),(383574,[6917,6907,10408,12520,7779,8374,6438,6542,16277,8790,13169,5917,12823,10044,8037,9724,12744,9206,9378,8464,11281,3587,9329,11239,10880,12075,14914,4000,12163,12109,7195,12062,7241,5620,14409,6343,8792,10560,10886,8431]),(409490,[11800,6063,5736,5684,9894,9934,8791,9827,9228,7298,12061,9275,5805,11908,13800,14024,7093,8040,10169,8814,11782,12873,14156,12978,12137,9370,12228,15701,13226,8538,5246,13461,7965,11159,12617,11736,9950,12846,6418,9859])]
private def n4_2 : LNR := [(373078,[8020,9524,10389,9448,7882,8829,9545,11773,8642,5746,8040,9446,11614,8125,10348,8274,9764,9225,9638,9881,9021,10265,12001,9996,7844,8613,8556,7925,10897,10278,10309,8769,9539,9719,9603,8555,10030,10162,8966,7877]),(402096,[7036,5404,14896,7619,7943,9458,10621,10657,12472,13684,14159,13039,10107,6480,8547,10874,9757,8192,12144,13081,4350,13608,8218,9949,7938,9880,8698,8442,7408,12445,6084,14427,11719,9500,9510,14644,4150,13927,13922,7107]),(382814,[13971,10372,3093,8319,9970,11879,8978,7685,15005,9065,11080,13861,12419,11988,5734,6811,11110,10323,12103,2511,7681,12055,7466,9050,7666,7813,6711,7500,9247,11370,8874,11034,11971,11057,5019,9908,13040,11607,8940,8528]),(379933,[9616,10440,2960,11295,13841,7598,8759,10852,4120,6930,8835,11141,15413,8709,8884,7000,8582,12333,8555,13237,5465,4206,6986,8035,11312,10302,12529,10950,7365,10593,7189,13354,8779,14176,10480,14580,9406,5213,7851,12062]),(386986,[7657,10847,11630,9173,12479,12861,12993,8025,2947,6368,9782,5070,9370,11804,4763,15458,13888,11358,11476,8746,13245,10572,6330,13285,9445,13605,8150,6806,7558,9522,9288,10955,13756,7879,7223,9377,8044,9269,6522,9460]),(398390,[13826,14115,12630,7846,9172,8300,15658,8068,10111,12981,9871,7637,6939,9132,12209,5026,5458,16612,11531,12684,11262,11856,11277,9066,6878,7690,16091,6338,10171,5297,9198,8820,8604,9410,9744,8078,8349,10133,10607,9715]),(371869,[10626,10038,3648,14560,5067,11379,9831,12270,9295,12136,9510,7429,4961,13379,15739,12445,11993,11070,12084,9514,6465,6356,8845,8489,6570,6703,5973,9901,8417,7482,12286,6710,6691,7062,11435,11049,4196,10678,10491,9096]),(386120,[15000,5421,12356,10433,10668,10814,9149,7477,11083,13593,4503,10805,11300,7382,9451,10281,12768,9545,8727,10749,12287,3330,14897,11534,9587,9274,7168,11843,8256,7787,5303,5179,12054,15328,7818,7396,8978,6714,10558,9324]),(397269,[10516,7051,7494,4495,9147,7777,7462,6740,8733,7779,7293,8908,5493,11291,18209,10892,7394,6490,9654,7696,10314,10948,12345,14794,11697,15948,10367,11731,10730,6560,9982,13642,10450,12163,9126,13113,11922,12124,8610,10189]),(366881,[7856,10169,9009,14184,2349,8858,9234,10511,14948,5738,11868,5373,3756,13988,10347,9684,14461,11029,9516,8344,6597,3836,9008,8419,7883,10919,12101,11243,5436,10549,10361,7298,6253,5987,11592,10629,5399,10704,9312,12133]),(402751,[12880,15135,12931,9603,8197,11796,14213,8078,10036,10049,8567,8208,9045,10638,11954,6367,4724,14956,11226,9643,14097,12864,10861,8726,8471,3320,16342,9527,9384,6152,8430,11230,5697,7023,8320,10597,9294,10934,13072,10164]),(394782,[9101,7392,10371,11386,11023,10686,6346,6095,10126,13523,10716,9546,13325,11624,9109,8355,11024,5975,9382,9164,13187,4453,10168,10650,12884,8495,11979,3839,15954,9918,11603,13531,7998,3939,15735,5109,10802,8829,12542,8898])]
private def n4_3 : LNR := [(388771,[8781,8928,9110,10575,12461,8775,9384,10478,9312,8720,8345,10580,7982,11053,9575,10598,10392,10759,7594,10379,8869,9481,11867,10510,10631,7473,9443,9069,10995,10044,10230,10643,9444,8100,8424,8732,10680,9758,12706,7891]),(384140,[13022,14917,10515,11301,10245,6626,7141,9191,9542,9458,9430,6474,6380,12503,6877,6191,11330,1727,7755,12421,10756,14645,5322,8053,13802,13772,6412,15116,9587,9011,9447,8927,5274,11318,10322,8813,8268,9852,13370,9027]),(385965,[5690,8438,5816,11847,6130,4710,13349,13128,9809,11498,8839,10336,12875,9161,8837,15331,8285,5640,8154,7680,11964,15140,8588,10141,8618,9375,15395,10397,6096,13230,10388,6254,11685,9157,8734,5898,12327,7077,8756,11192]),(391909,[4993,9954,10471,9857,10814,5740,14091,13273,9335,14853,12971,8851,9310,9746,10638,12328,9342,7842,9711,6816,7371,15246,10274,8646,11040,7464,14200,8682,7757,11027,8409,5878,11377,12601,9881,3581,13449,4260,6466,13364]),(392682,[7074,13359,11950,6833,11673,13959,12847,7009,5869,7142,11542,9299,9612,10808,6741,16008,13724,12511,9400,9251,9494,6924,4302,9002,9432,13078,7600,8490,5243,8723,14474,14084,11786,10810,9749,5202,11082,11324,6789,8483]),(374116,[9421,7656,10121,6760,6142,15087,4926,9992,10162,9064,10606,10234,5614,10069,6874,9022,3769,11083,8909,12677,11491,9017,10549,3977,11353,12319,7922,7693,8799,11149,12994,5220,12661,8675,7429,13083,14815,5080,10758,10944]),(395323,[7137,7845,15201,7028,5219,9442,13810,9168,10846,13724,11224,10606,11076,7365,11643,6570,10379,7397,8977,13155,7698,10694,7076,7860,12786,6128,7271,8247,12350,14030,7687,12960,15088,9550,6931,14165,5879,13843,10619,6649]),(376512,[10761,5811,7444,11782,8876,8353,11324,6450,17480,6447,11964,8630,11583,14264,5479,2368,12895,13016,9549,3628,7961,7368,8837,12415,9371,9875,9856,9778,8317,13313,8446,8080,7118,8332,6266,12157,11396,11778,6350,11394]),(395827,[9251,7667,8373,7483,8360,8810,8708,10094,9850,10234,6711,9755,4478,8378,14068,10350,5254,6884,7575,5218,11373,10092,12552,15901,11468,15234,10029,13462,11189,6012,10348,15421,10574,10824,10894,14049,10640,11869,5971,10424]),(389797,[9937,10476,9548,9913,10861,9622,5427,6473,12491,11960,8895,9410,13763,7467,9262,10080,9068,6586,11514,8305,12602,5936,8469,9913,12726,9344,13769,2879,13245,10706,11092,10194,6711,5494,17488,7510,10136,11825,9184,9516]),(368694,[12200,13266,12011,7366,6012,8550,11957,8490,8370,8731,7242,7538,7012,6764,12372,6072,6082,16292,13892,10380,13922,9625,7485,10545,6118,5436,13734,10904,10884,8158,7725,11254,6347,7077,5877,4956,9250,7995,10582,10221])]
private def n4_4 : LNR := [(378153,[9997,8600,9808,8998,9298,10319,10138,13239,9370,6909,9288,10527,8539,7873,8599,9955,10795,7656,9180,10180,10408,10765,10333,9529,8215,8971,11428,7940,10693,10044,11045,8813,8623,8832,9287,9934,9669,8645,9009,6702]),(387151,[10436,12457,8965,9213,11432,7258,8703,10556,10727,12661,9960,4738,7916,10201,3319,7989,12519,9245,8927,9441,7444,13948,6678,6848,11903,13916,8293,14506,17011,6022,9963,9510,6877,14072,11761,6525,7378,8247,11176,8410]),(385794,[7890,4992,8358,9823,8462,4248,12718,12728,6561,16391,12703,7518,10143,10186,13381,12253,11695,8190,7110,6795,7782,12923,10737,7207,10289,8517,12883,10318,4652,9374,11167,5212,10425,8717,8815,6151,14989,11341,9223,12927]),(354348,[7530,8985,5100,9512,13168,8187,8629,9887,3532,4157,7612,10278,13858,5978,9034,4332,6675,10002,9957,11956,4261,6372,7863,8554,12443,8541,12848,10212,6678,10774,7929,10643,8509,11409,8936,10650,7955,7826,10105,13471]),(393033,[7147,13810,12585,8826,14109,14300,14142,9692,6301,7340,8451,4009,9628,10622,7481,13740,11492,12361,10712,8223,11385,7112,6083,9049,12010,10015,8218,9569,8363,11319,11372,10853,14967,8721,9522,7451,7909,12832,2636,8676]),(383440,[8957,5959,10896,12769,4028,9477,7825,8624,15198,5644,13121,8361,6311,12150,5369,6544,6910,14024,8744,10525,9157,6447,13577,6028,12004,14591,11948,11174,7000,10904,12060,7118,11935,6146,9010,12789,11016,7134,8859,13107]),(407444,[5968,6872,13830,8567,6062,10556,12875,9000,10324,14932,13333,11226,11865,9587,10062,7463,9948,8256,10542,14078,8168,12032,9420,10314,11253,5893,7172,10594,9662,13622,6948,13222,12839,9871,9323,15399,5681,12723,13259,4703]),(377666,[13604,7309,13983,8858,8825,11791,8875,5965,12209,11258,3268,10123,13342,4612,9652,10660,13080,7419,9929,11191,11942,5485,13763,11626,8332,8894,6635,11190,6725,7288,8899,5107,9523,15921,8485,6986,8170,7040,7893,11809]),(375875,[7696,6054,9423,6445,8116,10700,10476,8192,10366,6924,9146,11847,2903,10218,14866,11372,4630,8046,7761,6446,9000,8469,9702,13176,9481,11038,9100,14359,13703,9823,6087,15445,6162,11159,10703,9160,11752,10363,3616,11950]),(370940,[7329,6650,9927,13266,13374,8790,6892,4229,10286,10871,13623,7684,12155,6761,8351,8946,6794,5411,11344,8378,13592,6041,10215,9282,9176,7832,8877,3051,13905,9337,10285,11194,7643,5250,14681,6119,9858,10743,12101,10697])]
private def n4_5 : LNR := [(389250,[10755,9220,9752,8398,12419,9662,8280,11787,9289,8571,10244,8510,8131,8944,12195,9389,12701,9703,8420,11303,9355,11224,10932,8977,8863,7265,10447,9892,8994,10188,11006,9140,8807,8501,9098,9586,10705,9515,10082,9000]),(359447,[11640,11984,11659,10801,9884,7094,7950,10783,8781,11252,8213,7660,9306,15216,3696,6674,9982,4751,5362,10392,8757,10170,6562,7650,11819,10862,6629,15390,12672,6253,6685,8845,3087,9604,7923,7351,9776,10036,10728,5568]),(376412,[13573,11778,5530,8684,8246,12509,12047,10257,10293,10730,11464,10714,11179,8257,8921,4026,11099,9892,9012,610,7870,9835,9616,10250,11543,7817,7022,6864,12118,13352,8658,7467,12667,7785,4486,10474,11322,13603,6951,7891]),(374669,[8316,9418,6692,12071,9509,7609,11067,9054,9021,4394,12809,7708,13310,8163,8873,4174,10526,9199,8310,11354,1766,2678,10539,10330,12526,12352,12989,12222,6101,11046,7873,12897,7361,8018,10668,11385,9517,6811,10768,15245]),(402086,[6430,8851,11396,8217,13072,15772,16205,7636,4727,7510,11325,7887,8261,12575,4704,14794,12792,10476,10946,10271,10334,9592,7423,13899,12022,10248,9893,9890,6264,6497,11816,8193,11641,9736,10635,11689,7676,12358,10164,8269]),(380498,[9666,9328,9274,7313,3842,13091,5456,7404,10532,9358,11746,11662,5094,10611,5551,10759,4554,12241,7459,15109,11022,8514,11567,2400,10846,12607,8558,8516,8839,11639,17007,8196,12526,9934,7338,9139,13811,7279,9709,11001]),(367769,[6693,12050,5411,14734,3758,11522,8639,11457,9019,10438,9076,10480,4991,12500,14373,11761,11449,11038,14051,7231,7287,7054,7706,9930,4917,6795,5803,10246,9996,9050,11286,5692,6500,8003,13434,10582,4159,8040,9707,10911]),(371135,[12860,6430,13034,11370,10512,10567,9843,6462,12117,8770,6400,7371,13159,2330,7784,11158,9818,6380,9263,7704,12702,6439,13774,9290,5422,6975,5606,12992,7945,7784,9248,7211,11931,14684,8767,7975,7517,9178,11447,10916]),(395587,[11012,7200,10635,4714,8047,7477,5383,8529,7708,4908,11383,11075,5875,10776,14773,11867,5289,8143,8841,5938,8572,10239,11713,13794,11236,12063,11755,11998,13608,9953,6844,11830,11636,15343,12165,9809,9514,15148,7928,10866])]
private def n4_6 : LNR := [(387640,[10117,10949,10212,9464,10207,8976,7887,10797,9422,6821,8721,10079,10763,9794,11467,9146,10844,10143,7108,9684,9876,10937,9566,8954,9070,8396,9749,9236,9947,10365,12852,8358,11892,10837,9576,9682,9347,8575,10720,7104]),(385217,[4573,6493,15467,10336,4258,7408,7977,9102,16239,9386,13508,7973,12030,8412,10454,7331,13569,10560,9258,12031,7924,7644,8311,10398,10563,10863,12290,8423,6778,14152,4614,12885,10739,8534,10379,12771,4457,11643,9063,6421]),(393781,[8111,7939,5431,7982,10088,13139,13356,9273,13082,9542,9486,13101,12983,11295,6312,5322,9691,11198,11293,3017,10958,10627,7099,12470,8197,6623,7246,9320,10053,12883,11634,10324,5261,14137,7765,12412,12718,15114,9448,7851]),(398165,[10225,13827,4147,9140,12467,9306,11357,10957,5994,8582,11880,12248,16523,7384,10838,9181,8510,10368,8347,13849,4696,3775,11495,8163,10998,14071,10410,11511,7172,10275,9735,14035,7350,10987,8905,9833,8979,9425,9465,11755]),(380169,[5645,9317,13658,9063,15609,13723,11085,8556,2079,5712,10050,6153,6690,11596,5761,11496,11190,11713,13161,7289,10520,9930,7350,9729,13150,10454,7316,7660,4895,10095,9442,9559,14012,6577,9031,11448,7772,9748,10249,11686]),(399573,[14562,14201,12832,11656,9438,7719,13472,7993,8937,10283,9573,7801,6149,9303,10105,8898,2681,16239,12537,13059,13334,11539,11263,10723,6921,5809,16631,8514,8680,7099,8155,10190,7866,9058,7478,8916,8414,11248,12471,7826]),(369373,[9105,10917,3810,13014,3363,11024,9390,12896,8213,10532,7662,11064,5672,13374,12377,10293,12243,8612,11970,8468,6423,8267,10526,11054,5248,8280,6930,5880,9221,7099,9165,7226,9867,8779,12252,8443,4256,10454,12537,13467]),(392106,[15477,6365,13838,10859,9524,11414,11179,6333,11806,10948,3988,9950,9832,3786,9992,11122,14518,6183,11426,8367,10956,7511,14992,9670,8079,10673,5819,12544,5517,8833,8823,8626,10310,12790,11161,9026,10902,5853,11100,12014])]
private def n4_7 : LNR := [(387292,[10218,9566,10477,7728,11684,9576,9386,13726,10609,8111,8624,10583,8376,8445,8793,9788,10860,9352,10315,10923,10197,10448,11818,10065,7825,8848,8539,9264,9019,11621,10428,9945,7791,8862,9222,9752,10180,8487,9337,8504]),(364643,[13392,14328,9590,9002,10565,4165,7498,8670,10308,11209,8451,6337,7158,11566,3673,9133,11059,5632,6774,11122,9278,13556,3449,7558,11533,11161,5157,10211,13910,8615,7150,6812,4835,11222,9827,11090,6583,10649,10226,12189]),(407992,[4611,9564,10529,14057,10534,7596,13053,10977,10039,15021,10350,8427,10746,10979,14064,12892,7370,7659,9153,7035,8188,13755,7196,12266,9833,8303,10910,13395,6923,16236,11348,6878,7712,10577,8183,6417,14254,7165,9524,14273]),(386252,[6135,6710,8158,13574,10679,4330,13073,11144,7954,14393,10165,8131,11901,9878,10711,16599,7291,7020,6250,8182,11019,13914,9571,10508,7815,9211,14787,10761,6121,12531,9780,6332,8500,9572,4259,6443,12184,10621,9537,10508]),(389528,[7317,13254,12678,9379,13432,12614,12667,8362,3904,7596,9821,6808,7939,13671,4474,13417,13579,13039,9908,9078,10963,9370,6805,11424,9860,12335,6755,7701,5928,7368,7922,11752,15859,8896,12248,6953,11110,9659,6810,6873]),(391742,[10035,6854,9830,9819,5169,14647,2463,9619,11879,10359,11632,10591,7795,9114,6792,10933,4278,15389,9599,13997,9266,9925,8843,8879,10932,12549,7688,10727,9246,8960,13914,5554,13086,6482,8782,12375,13312,6848,10457,13123]),(380929,[4216,8156,14285,6858,7572,7114,9338,8132,12655,15035,8455,14048,10728,8162,10671,9079,9418,9824,11103,11504,6528,10667,8344,6951,11043,7439,8516,9571,7735,12579,5225,13133,14352,9066,8939,13590,2745,11776,11045,5332])]
private def n4_8 : LNR := [(385884,[8514,10618,10953,11289,10849,9156,8815,10931,9576,7450,9527,12169,8683,8019,9852,10309,9700,9958,8052,8352,7934,11618,10557,11322,10040,9545,8915,10036,11439,10492,11676,9621,9155,8419,9561,9041,8973,7518,9840,7410]),(355247,[12534,11736,10370,14249,10612,7161,7787,9067,7536,8039,10513,6473,7518,10423,4029,7830,8203,1676,8075,11103,11400,13083,6670,4021,9251,12165,6848,12731,9403,7589,7691,7730,3480,10590,9843,8013,8564,13907,9853,7481]),(385583,[5860,10074,7132,9239,8572,7268,11156,13625,9418,16177,10531,10079,10970,12021,10902,12517,9373,6061,5155,6932,10804,12225,10534,9623,8767,9306,14729,9753,5448,12696,9038,6614,11823,11107,6363,3044,11059,6608,9302,13678]),(366203,[9921,9855,3433,9155,9722,8070,9288,11964,3911,5068,9521,7907,19232,7358,9600,5764,6811,11843,8354,14502,2775,5930,8521,11568,11900,10780,10079,10821,7853,7900,8558,10719,9274,11350,11157,10618,8681,8133,8188,10119]),(388758,[6712,11920,11901,8647,15942,12655,11393,7619,4871,7996,8049,10771,5925,10791,6488,13286,13400,11901,11287,9815,11900,6100,5909,11235,10226,10298,8721,10382,3447,10579,9447,9454,14517,7479,10904,9854,7710,12250,6365,10612]),(388986,[6650,9965,8007,9799,4963,12726,6410,7723,11620,8646,11654,10223,7064,7770,7299,11301,5487,13654,7469,14371,12804,9383,11551,5671,11231,12022,7169,9400,9981,9531,11343,5225,12885,9411,8306,14270,17102,8978,9766,10156])]
private def n4_9 : LNR := [(391780,[9485,11380,11160,8847,11075,9414,7163,11082,8885,7586,11280,8784,9866,10392,10698,8829,10363,10333,9479,10084,9510,10492,12252,9626,8927,6878,8850,8494,10351,10580,11993,8209,9535,11112,10385,9695,9123,9044,11357,9182]),(366036,[13509,13935,11128,10788,10663,7540,6222,11472,9733,11477,7274,3437,6018,10514,4497,5192,8500,2621,7369,11060,9994,12937,4606,8707,12026,12932,7048,15938,10878,9480,8765,10145,7488,10711,9637,7680,8208,8885,10524,6498]),(369590,[10062,11287,4109,6334,8751,12178,9446,8435,13516,7499,8521,14732,11255,10419,5518,2619,10835,9325,11127,2514,9268,11984,7465,12410,5337,7573,6804,7690,9184,13482,6700,8975,12086,10232,7020,9598,14249,12856,9222,8973]),(372950,[7888,13548,4060,10286,10873,5447,10600,8899,5478,4817,8726,9758,15560,5116,7958,8627,9237,10415,8314,12574,4050,6645,11145,7472,12517,10513,9723,10264,8995,9032,7551,14186,8819,10157,10100,13106,10317,6990,8119,15068]),(382198,[7910,13350,11809,4740,14577,11661,12923,5914,6595,6545,10063,6833,9119,12342,5402,16063,13271,10239,10860,9677,10878,7855,4487,12667,10987,9748,8631,9196,6946,9208,11193,7576,13999,6135,10010,9161,8200,9721,4708,10999])]
private def n4_10 : LNR := [(390962,[9548,9464,9808,10177,10591,10270,9681,12665,11496,8156,7549,10671,11113,8765,10352,10368,9036,10038,8280,8521,10402,11839,9485,9399,9997,10603,8437,6734,11195,10829,11499,10141,9154,9052,11086,10114,7802,8840,9003,8802]),(383466,[5255,8349,15063,5651,6321,7495,11205,7954,11902,12572,13194,13090,8178,5198,10047,10087,12056,7112,10891,13659,3145,12707,8013,10774,11106,7237,9432,6561,9115,11754,5801,13073,11865,10629,8026,13156,5807,11619,11889,6478]),(376530,[13151,10384,4684,8403,11547,9560,8761,8733,12231,10948,13400,13439,10638,11817,6762,4056,11776,8899,14000,2191,7920,10935,10127,9906,6512,7885,6505,8326,7543,12288,10438,8000,8521,10475,6777,12263,14627,11581,3416,7105]),(379587,[11800,13219,4478,10581,13012,9967,12435,10126,6553,5851,11140,11490,15824,5798,8721,6537,5338,10247,6972,13649,3324,5897,10698,8309,11310,10623,11540,12139,7174,9403,6763,11704,8593,8829,11321,10517,9172,6674,8656,13203])]
private def n4_11 : LNR := [(395016,[11022,8972,8575,10519,11485,8874,10785,11623,9050,9296,9473,11861,8877,9954,9733,10336,11943,9912,8144,9125,9923,8385,11827,6863,9172,9566,10154,7862,10310,10416,10504,11717,8749,11329,9652,10875,10162,8611,10896,8484]),(373764,[12249,10220,11802,10905,10781,7662,4440,10525,5569,10492,9192,7744,9850,12684,5843,7887,13320,7163,8231,10310,12459,16135,4839,6581,12208,14143,7422,13170,12338,6953,6878,8864,2581,9822,7627,8977,6620,9670,9678,9930]),(398002,[4640,8371,7207,9962,10937,1886,12368,12614,10195,15300,9132,9813,14109,12493,12654,11774,9502,7826,7980,8205,12152,13683,7817,10559,6652,10527,11482,11610,7201,12227,12502,6646,12934,9273,7583,6861,13194,7716,7508,12907])]
private def n4_12 : LNR := [(387426,[9737,10374,9041,10258,11726,8894,8675,9468,9623,8020,7943,10013,8280,9087,11986,10008,11728,11035,8157,10685,8807,10119,10778,10684,9520,8996,9718,9685,11510,10804,11440,8442,9350,9461,8977,9063,10612,7852,10701,6169]),(371923,[11036,11180,11106,10892,11803,7965,8010,13236,9744,11497,8292,7231,8803,12147,6014,7749,9663,7516,9780,11728,9615,10160,4384,5856,11021,16178,6328,14132,13193,5395,4281,6470,4164,10496,7871,8943,9918,10674,10568,6884])]
private def n4_13 : LNR := [(381918,[9232,9110,10937,10528,11538,9559,9337,10963,10667,7630,8829,10043,8904,9698,10995,11470,9539,9328,7734,10156,8192,9890,9845,9671,8919,8037,9820,8241,11058,8388,12622,10143,7792,10172,7350,11154,8614,7643,9796,8374])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 40 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9616 3698698240 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9616 3698698240 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 67108864 9616 3698698240 cN4 5 9 = true := by decide
private def leafMasks : List Nat := [241623,237437,245244,245241,245230]
private def leafWits_10 : List Nat := [338720,412833,335522,316963,429121,121124,279841,128035,128034,356131]
private def leafWits_11 : List Nat := [204833,275040,233123,167842,203364,155681,336034,177441,336035,148131,148130]
private def leafWits_12 : List Nat := [44130]
private def leafWits_13 : List Nat := []
private def b2n (b : Bool) : Nat := if b then 1 else 0
private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  · exact ⟨0, 1, by simp [ha]⟩
  · exact ⟨1, 0, by simp [hb]⟩
private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
private def zmod5List : List (ZMod 5) := [0, 1, 2, 3, 4]
private lemma zmod5List_mem : ∀ r : ZMod 5, r ∈ zmod5List := by decide
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 ∨ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
private def lineCount (E : Finset F2) (a b r : ZMod 5) : Nat :=
  (E.filter fun x => a * x 0 + b * x 1 = r).card
private def maxLineF (E : Finset F2) : Nat :=
  dirListF2.foldl (fun best d =>
    zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) 0
private lemma foldl_max_le_iff {α : Type*} (l : List α) (f : α → Nat) (init k : Nat) :
    l.foldl (fun b x => max b (f x)) init ≤ k ↔ init ≤ k ∧ ∀ x ∈ l, f x ≤ k := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto
private lemma maxLineF_le_iff (E : Finset F2) (k : Nat) :
    maxLineF E ≤ k ↔ ∀ d ∈ dirListF2, ∀ r : ZMod 5, lineCount E d.1 d.2 r ≤ k := by
  have hgen : ∀ (ds : List (ZMod 5 × ZMod 5)) (init : Nat),
      ds.foldl (fun best d => zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) init ≤ k ↔
        init ≤ k ∧ ∀ d ∈ ds, ∀ r : ZMod 5, lineCount E d.1 d.2 r ≤ k := by
    intro ds
    induction ds with
    | nil => intro init; simp
    | cons d ds ih =>
      intro init
      simp only [List.foldl_cons, ih, foldl_max_le_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨hi, hd⟩, hds⟩
        exact ⟨hi, fun r => hd r (zmod5List_mem r), hds⟩
      · rintro ⟨hi, hd, hds⟩
        exact ⟨⟨hi, fun r _ => hd r⟩, hds⟩
  unfold maxLineF
  rw [hgen]
  simp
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
private lemma lineCount_le_maxLineF (E : Finset F2) (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0)
    (r : ZMod 5) : lineCount E a b r ≤ maxLineF E := by
  rcases normalize_dir a b hab with ⟨s, hs, hmem⟩
  rw [← lineCount_scale E s a b r hs]
  exact ((maxLineF_le_iff E (maxLineF E)).mp (le_refl _)) (s * a, s * b) hmem (s * r)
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
private lemma maxLineF_affImage_le (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : maxLineF (affImage a b c d tx ty E) ≤ maxLineF E := by
  rw [maxLineF_le_iff]
  intro d' hd' r
  rcases line_pullback a b c d tx ty hdet d' hd' with ⟨d0, hd0, σ, hlc⟩
  rw [hlc]
  exact ((maxLineF_le_iff E (maxLineF E)).mp (le_refl _)) d0 hd0 (σ r)
private lemma affImage_inv (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (E : Finset F2) :
    ∃ a' b' c' d' tx' ty' : ZMod 5, a' * d' - b' * c' ≠ 0 ∧
      affImage a' b' c' d' tx' ty' (affImage a b c d tx ty E) = E := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv; let b' := -b * detInv; let c' := -c * detInv; let d' := a * detInv
  let tx' := -(a' * tx + b' * ty); let ty' := -(c' * tx + d' * ty)
  have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      dsimp only [a', b', c', d']
      linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  refine ⟨a', b', c', d', tx', ty', hdet', ?_⟩
  let e := affEquiv a b c d tx ty hdet
  have hcomp : ∀ x : F2, affMap a' b' c' d' tx' ty' (affMap a b c d tx ty x) = x :=
    e.left_inv
  ext x
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [hcomp y]
  · intro hx
    exact ⟨affMap a b c d tx ty x, ⟨x, hx, rfl⟩, hcomp x⟩
private lemma maxLineF_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : maxLineF (affImage a b c d tx ty E) = maxLineF E := by
  have h1 := maxLineF_affImage_le a b c d tx ty hdet E
  rcases affImage_inv a b c d tx ty hdet E with ⟨a', b', c', d', tx', ty', hdet', hinv⟩
  have h2 := maxLineF_affImage_le a' b' c' d' tx' ty' hdet' (affImage a b c d tx ty E)
  rw [hinv] at h2
  omega
private def sortedPtsOfSet (E : Finset F2) : List Nat :=
  (List.range 25).filter fun p => decide (f2OfNat p ∈ E)
private lemma mem_sortedPtsOfSet (E : Finset F2) (p : Nat) :
    p ∈ sortedPtsOfSet E ↔ p < 25 ∧ f2OfNat p ∈ E := by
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
private lemma max5_perm_3 (a b c d e : Nat) :
    max5 (a, d, b, e, c) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega
private lemma max5_perm_2 (a b c d e : Nat) :
    max5 (a, c, e, b, d) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega
private lemma max5_perm_4 (a b c d e : Nat) :
    max5 (a, e, d, c, b) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega
private lemma foldl_max_zmod5 (f : ZMod 5 → Nat) (init : Nat) :
    zmod5List.foldl (fun b r => max b (f r)) init = max init (max5 (f 0, f 1, f 2, f 3, f 4)) := by
  unfold zmod5List max5; dsimp only
  simp only [List.foldl_cons, List.foldl_nil, max_assoc]
private lemma gridMaxLine_ofSet (S : Finset F2) : gridMaxLine (gridOfSet S) = maxLineF S := by
  have hm0 : max5 (dirCounts (gridOfSet S) 0) = max5 (lineCount S 1 0 0, lineCount S 1 0 1, lineCount S 1 0 2, lineCount S 1 0 3, lineCount S 1 0 4) := by rw [dirCounts_0_ofSet]
  have hm1 : max5 (dirCounts (gridOfSet S) 1) = max5 (lineCount S 0 1 0, lineCount S 0 1 1, lineCount S 0 1 2, lineCount S 0 1 3, lineCount S 0 1 4) := by rw [dirCounts_1_ofSet]
  have hm2 : max5 (dirCounts (gridOfSet S) 2) = max5 (lineCount S 1 1 0, lineCount S 1 1 1, lineCount S 1 1 2, lineCount S 1 1 3, lineCount S 1 1 4) := by rw [dirCounts_2_ofSet]
  have hm3 : max5 (dirCounts (gridOfSet S) 3) = max5 (lineCount S 1 3 0, lineCount S 1 3 1, lineCount S 1 3 2, lineCount S 1 3 3, lineCount S 1 3 4) := by rw [dirCounts_3_ofSet, max5_perm_3]
  have hm4 : max5 (dirCounts (gridOfSet S) 4) = max5 (lineCount S 1 2 0, lineCount S 1 2 1, lineCount S 1 2 2, lineCount S 1 2 3, lineCount S 1 2 4) := by rw [dirCounts_4_ofSet, max5_perm_2]
  have hm5 : max5 (dirCounts (gridOfSet S) 5) = max5 (lineCount S 1 4 0, lineCount S 1 4 1, lineCount S 1 4 2, lineCount S 1 4 3, lineCount S 1 4 4) := by rw [dirCounts_5_ofSet, max5_perm_4]
  unfold gridMaxLine maxLineF dirListF2
  rw [hm0, hm1, hm2, hm3, hm4, hm5]
  simp only [List.foldl_cons, List.foldl_nil, foldl_max_zmod5, Nat.zero_max]
  omega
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
private lemma mem_affImage_ref3 (S : Finset F2) (x : F2) :
    x ∈ affImage 1 0 0 4 0 3 S ↔ pair (x 0) (4 * x 1 + 3) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h0 : y 0 = x 0 := by
      have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
    have h1 : y 1 = 4 * x 1 + 3 := by
      have := congrFun heq 1; change 0 * y 0 + 4 * y 1 + 3 = x 1 at this
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h15 : (15 : ZMod 5) = 0 := by decide
      linear_combination 4 * this - y 1 * h16 - h15
    rwa [← h0, ← h1, pair_eta]
  · intro hm
    refine ⟨pair (x 0) (4 * x 1 + 3), hm, ?_⟩
    funext k; fin_cases k
    · change 1 * x 0 + 0 * (4 * x 1 + 3) + 0 = x 0; ring
    · change 0 * x 0 + 4 * (4 * x 1 + 3) + 3 = x 1
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h15 : (15 : ZMod 5) = 0 := by decide
      linear_combination x 1 * h16 + h15
private lemma mem_affImage_swap01 (S : Finset F2) (x : F2) :
    x ∈ affImage 4 0 0 1 1 0 S ↔ pair (4 * x 0 + 1) (x 1) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h0 : y 0 = 4 * x 0 + 1 := by
      have := congrFun heq 0; change 4 * y 0 + 0 * y 1 + 1 = x 0 at this
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination 4 * this - y 0 * h16 - h5
    have h1 : y 1 = x 1 := by
      have := congrFun heq 1; change 0 * y 0 + 1 * y 1 + 0 = x 1 at this; linear_combination this
    rwa [← h0, ← h1, pair_eta]
  · intro hm
    refine ⟨pair (4 * x 0 + 1) (x 1), hm, ?_⟩
    funext k; fin_cases k
    · change 4 * (4 * x 0 + 1) + 0 * x 1 + 1 = x 0
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination x 0 * h16 + h5
    · change 0 * (4 * x 0 + 1) + 1 * x 1 + 0 = x 1; ring
private lemma gridRef3_ofSet (S : Finset F2) :
    gridRef3 (gridOfSet S) = gridOfSet (affImage 1 0 0 4 0 3 S) := by
  have hmem : ∀ i y : ZMod 5,
      decide (pair i y ∈ affImage 1 0 0 4 0 3 S) = decide (pair i (4 * y + 3) ∈ S) := fun i y => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simpa [pair] using mem_affImage_ref3 S (pair i y)
  have h0 : (4 : ZMod 5) * 0 + 3 = 3 := by decide
  have h1 : (4 : ZMod 5) * 1 + 3 = 2 := by decide
  have h2 : (4 : ZMod 5) * 2 + 3 = 1 := by decide
  have h3 : (4 : ZMod 5) * 3 + 3 = 0 := by decide
  have h4 : (4 : ZMod 5) * 4 + 3 = 4 := by decide
  simp only [gridRef3, rowRef3, gridOfSet, rowOfSet, hmem, h0, h1, h2, h3, h4]
private lemma gridRef3_invol (G : Grid5) : gridRef3 (gridRef3 G) = G := by
  rcases G with ⟨⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩⟩; rfl
private lemma ordering_then_swap : ∀ a b : Ordering, (a.then b).swap = a.swap.then b.swap := by decide
private lemma compare_bool_swap : ∀ a b : Bool, compare b a = (compare a b).swap := by decide
private lemma ordering_ne_gt_or_swap : ∀ o : Ordering, (o != Ordering.gt) = true ∨ (o.swap != Ordering.gt) = true := by decide
private lemma zmod5_det_ref : (1 : ZMod 5) * 4 - 0 * 0 ≠ 0 := by decide
private lemma zmod5_det_swap : (4 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
private lemma zmod5_ref3_ne4 : ∀ y : ZMod 5, (4 * y + 3 ≠ 4) ↔ (y ≠ 4) := by decide
private lemma zmod5_swap_01 : ∀ x : ZMod 5, (x = 0 ∨ x = 1) → (4 * x + 1 = 0 ∨ 4 * x + 1 = 1) := by decide
private lemma zmod5_swap_4 : (4 : ZMod 5) * 4 + 1 = 2 := by decide
private lemma zmod5_swap_2 : (4 : ZMod 5) * 2 + 1 = 4 := by decide
private lemma rowCmp_swap (a b : Row5) : rowCmp b a = (rowCmp a b).swap := by
  unfold rowCmp
  rw [compare_bool_swap a.1 b.1, compare_bool_swap a.2.1 b.2.1, compare_bool_swap a.2.2.1 b.2.2.1,
    compare_bool_swap a.2.2.2.1 b.2.2.2.1, compare_bool_swap a.2.2.2.2 b.2.2.2.2]
  simp only [ordering_then_swap]
private lemma gridLe_total (A B : Grid5) : gridLe A B = true ∨ gridLe B A = true := by
  unfold gridLe
  have hsw : (rowCmp B.1 A.1 |>.then (rowCmp B.2.1 A.2.1) |>.then (rowCmp B.2.2.1 A.2.2.1)
      |>.then (rowCmp B.2.2.2.1 A.2.2.2.1) |>.then (rowCmp B.2.2.2.2 A.2.2.2.2)) =
      (rowCmp A.1 B.1 |>.then (rowCmp A.2.1 B.2.1) |>.then (rowCmp A.2.2.1 B.2.2.1)
      |>.then (rowCmp A.2.2.2.1 B.2.2.2.1) |>.then (rowCmp A.2.2.2.2 B.2.2.2.2)).swap := by
    rw [rowCmp_swap A.1 B.1, rowCmp_swap A.2.1 B.2.1, rowCmp_swap A.2.2.1 B.2.2.1,
      rowCmp_swap A.2.2.2.1 B.2.2.2.1, rowCmp_swap A.2.2.2.2 B.2.2.2.2]
    simp only [ordering_then_swap]
  rw [hsw]
  exact ordering_ne_gt_or_swap _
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
private lemma gridOfSet_eq_base_plus_rest (S B : Finset F2)
    (hB_sub : ∀ x ∈ B, x 0 = 0 ∨ x 0 = 1)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S ↔ x ∈ B)) :
    ∃ rest : List Nat,
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, 10 ≤ p ∧ p < 25) ∧
      rest.length + B.card = S.card ∧
      gridOfSet S = rest.foldl gridSet (gridOfSet B) := by
  let rest := (sortedPtsOfSet S).filter (fun p => !(p < 10))
  have hrest_pw : rest.Pairwise (· < ·) := (sortedPtsOfSet_pairwise_lt S).filter _
  have hrest_bd : ∀ p ∈ rest, 10 ≤ p ∧ p < 25 := by
    intro p hp
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    exact ⟨by omega, hp.1.1⟩
  have hB_eq : B = S.filter (fun x => x 0 = 0 ∨ x 0 = 1) := by
    ext x; simp only [Finset.mem_filter]
    constructor
    · intro hx; exact ⟨(hmatch x (hB_sub x hx)).mpr hx, hB_sub x hx⟩
    · rintro ⟨hxS, hx01⟩; exact (hmatch x hx01).mp hxS
  have hR_set : setOfPts rest = S.filter (fun x => ¬(x 0 = 0 ∨ x 0 = 1)) := by
    ext x
    rw [mem_setOfPts_iff rest (fun p hp => (hrest_bd p hp).2) x]
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, f2OfNat_natOfF2, natOfF2_lt, true_and,
      Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_filter]
    have hlt10 : natOfF2 x < 10 ↔ x 0 = 0 ∨ x 0 = 1 := by
      have h : ∀ a b : ZMod 5, 5 * a.val + b.val < 10 ↔ a = 0 ∨ a = 1 := by decide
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
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridMaxLine G <= 4 && gridNoTwoEmpty G && gridFullDiff G &&
     gridClassifyH1 G == 2 && 1407 <= gridSumSq G && gridSumSq G <= 99999 then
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
private def checkLeafRange (aLo aLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun a =>
    runRange (fun b =>
      runRange (fun c =>
        runRange (fun d =>
          runRange (fun e =>
            runRange (fun f =>
              let G := gridSet (gridSet (gridSet (gridSet (gridSet (gridSet baseC1 a) b) c) d) e) f
              if rowPop G.2.2.2.2 <= rowPop G.2.2.1 && gridLe G (gridRef3 G) then stepGridLeaf G else fun w => some w
            ) (e + 1) (24 - e)
          ) (d + 1) (24 - d)
        ) (c + 1) (24 - c)
      ) (b + 1) (24 - b)
    ) (a + 1) (24 - a)
  ) aLo aLen ws).isSome
private theorem ok_leaf_10 : checkLeafRange 10 1 leafWits_10 = true := by decide
private theorem ok_leaf_11 : checkLeafRange 11 1 leafWits_11 = true := by decide
private theorem ok_leaf_12 : checkLeafRange 12 1 leafWits_12 = true := by decide
private theorem ok_leaf_13 : checkLeafRange 13 12 leafWits_13 = true := by decide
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 5)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = getOrbGrid oid) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  unfold getOrbGrid at hG
  match oid with
  | 0 =>
    have hlt : ∀ p ∈ cP0, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 0) = gridOfPts cP0 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP0 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP0 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2643 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 1 =>
    have hlt : ∀ p ∈ cP1, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 1) = gridOfPts cP1 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP1 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP1 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 1024 1293 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 2 =>
    have hlt : ∀ p ∈ cP2, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 2) = gridOfPts cP2 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP2 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP2 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2737 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 3 =>
    have hlt : ∀ p ∈ cP3, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 3) = gridOfPts cP3 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP3 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP3 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 1866 32 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 4 =>
    have hlt : ∀ p ∈ cP4, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 4) = gridOfPts cP4 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP4 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP4 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 8192 9616 40 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 5 => omega
private lemma gridFullDiff_ofSet (ψ : F2 → ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    gridFullDiff (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = true := by
  have h := filter_nonempty_of_hDiff ψ hDiff
  unfold gridFullDiff; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2⟩
private lemma runRange_elim (f : Nat → List Nat → Option (List Nat))
    (i k : Nat) (ws ws' : List Nat) (h : runRange f i k ws = some ws') :
    ∀ x, i ≤ x → x < i + k → ∃ w1 w2, f x w1 = some w2 := by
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
      · subst hxi; exact ⟨ws, wmid, hi⟩
      · exact ih (i + 1) wmid h x (by omega) (by omega)
private lemma cntEq5_dirCounts_ofSet (S : Finset F2) (v : Nat) :
    cntEq5 v (dirCounts (gridOfSet S) 0) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 0 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 1) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 0 1 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 2) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 1 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 3) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 3 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 4) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 2 r = v).card ∧
    cntEq5 v (dirCounts (gridOfSet S) 5) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 4 r = v).card := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dirCounts_0_ofSet, cntEq5_lineCount]
  · rw [dirCounts_1_ofSet, cntEq5_lineCount]
  · rw [dirCounts_2_ofSet, cntEq5_lineCount]
  · rw [dirCounts_3_ofSet, cntEq5_perm_3, cntEq5_lineCount]
  · rw [dirCounts_4_ofSet, cntEq5_perm_2, cntEq5_lineCount]
  · rw [dirCounts_5_ofSet, cntEq5_perm_4, cntEq5_lineCount]
private lemma card_eq4_le_gridMaxC4 (S : Finset F2) (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2) :
    (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card ≤ gridMaxC4 (gridOfSet S) := by
  have hc := cntEq5_dirCounts_ofSet S 4
  unfold gridMaxC4; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  simp only [dirListF2, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
private lemma gridMaxC4_le_two (S : Finset F2)
    (h : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card ≤ 2) :
    gridMaxC4 (gridOfSet S) ≤ 2 := by
  have hc := cntEq5_dirCounts_ofSet S 4
  unfold gridMaxC4; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have h0 := h (1, 0) (by decide); have h1 := h (0, 1) (by decide); have h2 := h (1, 1) (by decide)
  have h3 := h (1, 3) (by decide); have h4 := h (1, 2) (by decide); have h5 := h (1, 4) (by decide)
  dsimp only at h0 h1 h2 h3 h4 h5; omega
private lemma gridNd2_ofSet (S : Finset F2) :
    gridNd2 (gridOfSet S) =
      (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
        2 ≤ (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card).card := by
  have hc := cntEq5_dirCounts_ofSet S 4
  unfold gridNd2; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  let P : (ZMod 5 × ZMod 5) → Prop := fun d => 2 ≤ (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card
  have hcard : ∀ (p : (ZMod 5 × ZMod 5) → Prop) [DecidablePred p],
      (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter p).card =
      (if p (1, 0) then 1 else 0) + (if p (0, 1) then 1 else 0) + (if p (1, 1) then 1 else 0) +
      (if p (1, 3) then 1 else 0) + (if p (1, 2) then 1 else 0) + (if p (1, 4) then 1 else 0) := by
    intro p _; rw [Finset.card_filter]
    have hnd : ([(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)] : List (ZMod 5 × ZMod 5)).Nodup := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      show (1 : ZMod 5) ≠ 0 by decide, show (0 : ZMod 5) ≠ 1 by decide, show (1 : ZMod 5) ≠ 2 by decide,
      show (1 : ZMod 5) ≠ 3 by decide, show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
      show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide, show (0 : ZMod 5) ≠ 2 by decide,
      show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
      and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton]
    omega
  exact (hcard P).symm
private lemma gridHasEmp_of_exists (S : Finset F2) (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (r : ZMod 5) (hr0 : lineCount S d.1 d.2 r = 0) :
    gridHasEmp (gridOfSet S) = true := by
  have hpos : 0 < (Finset.univ.filter fun r' : ZMod 5 => lineCount S d.1 d.2 r' = 0).card :=
    Finset.card_pos.mpr ⟨r, by simp [hr0]⟩
  have hc := cntEq5_dirCounts_ofSet S 0
  unfold gridHasEmp; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  simp only [dirListF2, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
private lemma gridHasEmp_false_of_forall (S : Finset F2)
    (h : ∀ d ∈ dirListF2, ∀ r : ZMod 5, 0 < lineCount S d.1 d.2 r) :
    gridHasEmp (gridOfSet S) = false := by
  have hz : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 0).card = 0 := by
    intro d hd; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr0; have := h d hd r; omega
  have hc := cntEq5_dirCounts_ofSet S 0
  unfold gridHasEmp; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
    hz (1, 0) (by decide), hz (0, 1) (by decide), hz (1, 1) (by decide),
    hz (1, 3) (by decide), hz (1, 2) (by decide), hz (1, 4) (by decide)]
  decide
private lemma gridClassifyH1_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridClassifyH1 (gridOfSet (affImage a b c d tx ty S)) = gridClassifyH1 (gridOfSet S) := by
  have hpull : ∀ (v : Nat) (dir : ZMod 5 × ZMod 5), dir ∈ dirListF2 →
      ∃ d0 ∈ dirListF2,
        (Finset.univ.filter fun r : ZMod 5 => lineCount (affImage a b c d tx ty S) dir.1 dir.2 r = v).card =
        (Finset.univ.filter fun r : ZMod 5 => lineCount S d0.1 d0.2 r = v).card := by
    intro v dir hdir
    rcases line_pullback a b c d tx ty hdet dir hdir with ⟨d0, hd0, σ, hlc⟩
    refine ⟨d0, hd0, Finset.card_bij (fun r _ => σ r) (fun r hr => ?_) (fun _ _ _ _ h => σ.injective h)
      (fun r hr => ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [← hlc S r]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [hlc S (σ.symm r), σ.apply_symm_apply]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv; let b' := -b * detInv; let c' := -c * detInv; let d' := a * detInv
  let tx' := -(a' * tx + b' * ty); let ty' := -(c' * tx + d' * ty)
  have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      dsimp only [a', b', c', d']; linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  have hS_back : affImage a' b' c' d' tx' ty' (affImage a b c d tx ty S) = S := by
    let e := affEquiv a b c d tx ty hdet
    ext x; simp only [affImage, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have : affMap a' b' c' d' tx' ty' (affMap a b c d tx ty z) = z := e.symm_apply_apply z
      rwa [this]
    · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hmax_le : ∀ (A B : Finset F2) (pa pb pc pd ptx pty : ZMod 5), pa * pd - pb * pc ≠ 0 →
      B = affImage pa pb pc pd ptx pty A → gridMaxC4 (gridOfSet B) ≤ gridMaxC4 (gridOfSet A) := by
    intro A B pa pb pc pd ptx pty hdt hBA
    subst hBA
    have hc := cntEq5_dirCounts_ofSet (affImage pa pb pc pd ptx pty A) 4
    have hdir_le : ∀ dir ∈ dirListF2,
        (Finset.univ.filter fun r : ZMod 5 => lineCount (affImage pa pb pc pd ptx pty A) dir.1 dir.2 r = 4).card ≤
          gridMaxC4 (gridOfSet A) := by
      intro dir hdir
      rcases line_pullback pa pb pc pd ptx pty hdt dir hdir with ⟨d0, hd0, σ, hlc⟩
      have hcard :
          (Finset.univ.filter fun r : ZMod 5 => lineCount (affImage pa pb pc pd ptx pty A) dir.1 dir.2 r = 4).card =
          (Finset.univ.filter fun r : ZMod 5 => lineCount A d0.1 d0.2 r = 4).card := by
        refine Finset.card_bij (fun r _ => σ r) (fun r hr => ?_) (fun _ _ _ _ h => σ.injective h)
          (fun r hr => ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [← hlc A r]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [hlc A (σ.symm r), σ.apply_symm_apply]
      rw [hcard]; exact card_eq4_le_gridMaxC4 A d0 hd0
    conv_lhs => unfold gridMaxC4
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    have h0 := hdir_le (1, 0) (by simp [dirListF2]); have h1 := hdir_le (0, 1) (by simp [dirListF2]); have h2 := hdir_le (1, 1) (by simp [dirListF2])
    have h3 := hdir_le (1, 3) (by simp [dirListF2]); have h4 := hdir_le (1, 2) (by simp [dirListF2]); have h5 := hdir_le (1, 4) (by simp [dirListF2])
    dsimp only at h0 h1 h2 h3 h4 h5; omega
  have hmax_eq : gridMaxC4 (gridOfSet (affImage a b c d tx ty S)) = gridMaxC4 (gridOfSet S) := by
    have h1 := hmax_le S (affImage a b c d tx ty S) a b c d tx ty hdet rfl
    have h2 := hmax_le (affImage a b c d tx ty S) S a' b' c' d' tx' ty' hdet' hS_back.symm
    omega
  have hemp_eq : gridHasEmp (gridOfSet (affImage a b c d tx ty S)) = gridHasEmp (gridOfSet S) := by
    have himp : ∀ (A B : Finset F2) (pa pb pc pd ptx pty : ZMod 5), pa * pd - pb * pc ≠ 0 →
        B = affImage pa pb pc pd ptx pty A → gridHasEmp (gridOfSet B) = true → gridHasEmp (gridOfSet A) = true := by
      intro A B pa pb pc pd ptx pty hdt hBA hB
      subst hBA
      by_contra hAf
      have hAfalse : gridHasEmp (gridOfSet A) = false := Bool.eq_false_iff.mpr hAf
      have hallA : ∀ dir ∈ dirListF2, ∀ r : ZMod 5, 0 < lineCount A dir.1 dir.2 r := by
        intro dir hdir r; by_contra hle0
        have hr0 : lineCount A dir.1 dir.2 r = 0 := by omega
        have := gridHasEmp_of_exists A dir hdir r hr0; rw [hAfalse] at this; cases this
      have hallB : ∀ dir ∈ dirListF2, ∀ r : ZMod 5, 0 < lineCount (affImage pa pb pc pd ptx pty A) dir.1 dir.2 r := by
        intro dir hdir r
        rcases line_pullback pa pb pc pd ptx pty hdt dir hdir with ⟨d0, hd0, σ, hlc⟩
        rw [hlc A r]; exact hallA d0 hd0 (σ r)
      have := gridHasEmp_false_of_forall _ hallB; rw [this] at hB; cases hB
    cases h1 : gridHasEmp (gridOfSet (affImage a b c d tx ty S)) <;> cases h2 : gridHasEmp (gridOfSet S)
    · rfl
    · have := himp _ _ a' b' c' d' tx' ty' hdet' hS_back.symm h2; rw [h1] at this; cases this
    · have := himp _ _ a b c d tx ty hdet rfl h1; rw [h2] at this; cases this
    · rfl
  
  have hnd2_eq : gridNd2 (gridOfSet (affImage a b c d tx ty S)) = gridNd2 (gridOfSet S) := by
    rw [gridNd2_ofSet, gridNd2_ofSet]
    
    let dirs : Finset (ZMod 5 × ZMod 5) := {(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)}
    have hdir_mem : ∀ x, x ∈ dirs ↔ x ∈ dirListF2 := fun x => by simp [dirs, dirListF2]
    let pullDir : (ZMod 5 × ZMod 5) → (ZMod 5 × ZMod 5) := fun dir =>
      let la := dir.1 * a + dir.2 * c
      let lb := dir.1 * b + dir.2 * d
      if la = 0 then (0, 1) else (1, lb * la⁻¹)
    have hpull_mem : ∀ dir ∈ dirs, pullDir dir ∈ dirs ∧
        (Finset.univ.filter fun r : ZMod 5 => lineCount (affImage a b c d tx ty S) dir.1 dir.2 r = 4).card =
        (Finset.univ.filter fun r : ZMod 5 => lineCount S (pullDir dir).1 (pullDir dir).2 r = 4).card := by
      intro dir hdir
      have hnz : dir.1 * a + dir.2 * c ≠ 0 ∨ dir.1 * b + dir.2 * d ≠ 0 := by
        have hdnz : dir.1 ≠ 0 ∨ dir.2 ≠ 0 := dirListF2_ne_zero dir ((hdir_mem dir).mp hdir)
        by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
        have hdet_d1 : (a * d - b * c) * dir.1 = 0 := by linear_combination d * h1 - c * h2
        have hdet_d2 : (a * d - b * c) * dir.2 = 0 := by linear_combination -b * h1 + a * h2
        rcases hdnz with hd1 | hd2
        · exact mul_ne_zero hdet hd1 hdet_d1
        · exact mul_ne_zero hdet hd2 hdet_d2
      have hsc_ex : ∃ s : ZMod 5, s ≠ 0 ∧ s * (dir.1 * a + dir.2 * c) = (pullDir dir).1 ∧
          s * (dir.1 * b + dir.2 * d) = (pullDir dir).2 := by
        unfold pullDir; dsimp only
        by_cases h1 : dir.1 * a + dir.2 * c = 0
        · rw [if_pos h1]
          have h2 : dir.1 * b + dir.2 * d ≠ 0 := hnz.resolve_left (not_not.mpr h1)
          exact ⟨(dir.1 * b + dir.2 * d)⁻¹, inv_ne_zero h2, by simp [h1], inv_mul_cancel₀ h2⟩
        · rw [if_neg h1]
          exact ⟨(dir.1 * a + dir.2 * c)⁻¹, inv_ne_zero h1, inv_mul_cancel₀ h1, by ring⟩
      rcases hsc_ex with ⟨s, hs, hs1, hs2⟩
      have hpmem : pullDir dir ∈ dirs := by
        unfold pullDir; dsimp only; split_ifs
        · exact (hdir_mem _).mpr dirListF2_mem_01
        · exact (hdir_mem _).mpr (dirListF2_mem_1 _)
      refine ⟨hpmem, ?_⟩
      let c0 : ZMod 5 := dir.1 * tx + dir.2 * ty
      refine Finset.card_bij (fun r _ => s * (r - c0)) (fun r hr => ?_)
        (fun r1 _ r2 _ h => sub_left_inj.mp (mul_left_cancel₀ hs h))
        (fun r hr => ⟨s⁻¹ * r + c0, ?_, by rw [add_sub_cancel_right, mul_inv_cancel_left₀ hs]⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← hr]; unfold lineCount
        refine Finset.card_bij (fun x _ => affMap a b c d tx ty x) (fun x hx => ?_)
          (fun x1 _ x2 _ h => (affEquiv a b c d tx ty hdet).injective h)
          (fun y hy => ?_)
        · simp only [Finset.mem_filter, affImage, Finset.mem_image] at hx ⊢
          refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
          change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = r
          have hlin : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) = s * (r - c0) := by
            have : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) =
                (s * (dir.1 * a + dir.2 * c)) * x 0 + (s * (dir.1 * b + dir.2 * d)) * x 1 := by dsimp only [c0]; ring
            rw [this, hs1, hs2, hx.2]
          exact sub_left_inj.mp (mul_left_cancel₀ hs hlin)
        · simp only [Finset.mem_filter, affImage, Finset.mem_image] at hy
          rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
          refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
          change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = r at hlin
          have : (pullDir dir).1 * x 0 + (pullDir dir).2 * x 1 =
              s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) := by
            rw [← hs1, ← hs2]; dsimp only [c0]; ring
          rw [this, hlin]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← hr]; unfold lineCount
        refine Finset.card_bij (fun y _ => (affEquiv a b c d tx ty hdet).symm y) (fun y hy => ?_)
          (fun y1 _ y2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
          (fun x hx => ⟨affMap a b c d tx ty x, ?_, (affEquiv a b c d tx ty hdet).symm_apply_apply x⟩)
        · simp only [Finset.mem_filter, affImage, Finset.mem_image] at hy ⊢
          rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
          have hsym : (affEquiv a b c d tx ty hdet).symm (affMap a b c d tx ty x) = x :=
            (affEquiv a b c d tx ty hdet).symm_apply_apply x
          rw [hsym]; refine ⟨hx, ?_⟩
          change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = s⁻¹ * r + c0 at hlin
          have : (pullDir dir).1 * x 0 + (pullDir dir).2 * x 1 =
              s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) := by
            rw [← hs1, ← hs2]; dsimp only [c0]; ring
          rw [this, hlin, add_sub_cancel_right, mul_inv_cancel_left₀ hs]
        · simp only [Finset.mem_filter, affImage, Finset.mem_image] at hx ⊢
          refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
          change dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) = s⁻¹ * r + c0
          have hlin : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) = r := by
            have : s * (dir.1 * (a * x 0 + b * x 1 + tx) + dir.2 * (c * x 0 + d * x 1 + ty) - c0) =
                (s * (dir.1 * a + dir.2 * c)) * x 0 + (s * (dir.1 * b + dir.2 * d)) * x 1 := by dsimp only [c0]; ring
            rw [this, hs1, hs2, hx.2]
          have hsub := congrArg (s⁻¹ * ·) hlin
          rw [inv_mul_cancel_left₀ hs] at hsub
          linear_combination hsub
    have hpull_inj : ∀ d1 ∈ dirs, ∀ d2 ∈ dirs, pullDir d1 = pullDir d2 → d1 = d2 := by
      intro d1 hd1 d2 hd2 heq
      have hsc : ∀ dir ∈ dirs, ∃ s : ZMod 5, s ≠ 0 ∧ s * (dir.1 * a + dir.2 * c) = (pullDir dir).1 ∧
          s * (dir.1 * b + dir.2 * d) = (pullDir dir).2 := by
        intro dir hdir
        have hnz : dir.1 * a + dir.2 * c ≠ 0 ∨ dir.1 * b + dir.2 * d ≠ 0 := by
          have hdnz : dir.1 ≠ 0 ∨ dir.2 ≠ 0 := dirListF2_ne_zero dir ((hdir_mem dir).mp hdir)
          by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
          have hdet_d1 : (a * d - b * c) * dir.1 = 0 := by linear_combination d * h1 - c * h2
          have hdet_d2 : (a * d - b * c) * dir.2 = 0 := by linear_combination -b * h1 + a * h2
          rcases hdnz with hd1' | hd2'
          · exact mul_ne_zero hdet hd1' hdet_d1
          · exact mul_ne_zero hdet hd2' hdet_d2
        unfold pullDir; dsimp only
        by_cases h1 : dir.1 * a + dir.2 * c = 0
        · rw [if_pos h1]
          have h2 : dir.1 * b + dir.2 * d ≠ 0 := hnz.resolve_left (not_not.mpr h1)
          exact ⟨(dir.1 * b + dir.2 * d)⁻¹, inv_ne_zero h2, by simp [h1], inv_mul_cancel₀ h2⟩
        · rw [if_neg h1]
          exact ⟨(dir.1 * a + dir.2 * c)⁻¹, inv_ne_zero h1, inv_mul_cancel₀ h1, by ring⟩
      rcases hsc d1 hd1 with ⟨s1, hs1, h1a, h1b⟩
      rcases hsc d2 hd2 with ⟨s2, hs2, h2a, h2b⟩
      rw [heq] at h1a h1b
      have hA : (s1 * d1.1 - s2 * d2.1) * a + (s1 * d1.2 - s2 * d2.2) * c = 0 := by linear_combination h1a - h2a
      have hB : (s1 * d1.1 - s2 * d2.1) * b + (s1 * d1.2 - s2 * d2.2) * d = 0 := by linear_combination h1b - h2b
      have hX : (a * d - b * c) * (s1 * d1.1 - s2 * d2.1) = 0 := by linear_combination d * hA - c * hB
      have hY : (a * d - b * c) * (s1 * d1.2 - s2 * d2.2) = 0 := by linear_combination -b * hA + a * hB
      have hx0 : s1 * d1.1 = s2 * d2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left hdet)
      have hy0 : s1 * d1.2 = s2 * d2.2 := sub_eq_zero.mp ((mul_eq_zero.mp hY).resolve_left hdet)
      have hd1_cases : d1 = (0, 1) ∨ d1.1 = 1 := by
        have := (hdir_mem d1).mp hd1; simp [dirListF2] at this; rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      have hd2_cases : d2 = (0, 1) ∨ d2.1 = 1 := by
        have := (hdir_mem d2).mp hd2; simp [dirListF2] at this; rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      rcases hd1_cases with rfl | h11 <;> rcases hd2_cases with rfl | h21
      · rfl
      · simp [h21] at hx0; exact (hs2 hx0.symm).elim
      · simp [h11] at hx0; exact (hs1 hx0).elim
      · rw [h11, h21, mul_one, mul_one] at hx0; subst hx0
        exact Prod.ext (h11.trans h21.symm) (mul_left_cancel₀ hs1 hy0)
    have hsurj : ∀ d0 ∈ dirs, ∃ dir ∈ dirs, pullDir dir = d0 := by
      have himg_sub : dirs.image pullDir ⊆ dirs := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨dir, hdir, rfl⟩; exact (hpull_mem dir hdir).1
      have himg_card : (dirs.image pullDir).card = dirs.card :=
        Finset.card_image_of_injOn (fun x hx y hy h => hpull_inj x hx y hy h)
      have himg_eq : dirs.image pullDir = dirs := Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
      intro d0 hd0; rw [← himg_eq] at hd0; exact Finset.mem_image.mp hd0
    refine Finset.card_bij (fun dir _ => pullDir dir) (fun dir hdir => ?_)
      (fun d1 h1 d2 h2 h => hpull_inj d1 (Finset.mem_filter.mp h1).1 d2 (Finset.mem_filter.mp h2).1 h)
      (fun d0 hd0 => ?_)
    · rcases Finset.mem_filter.mp hdir with ⟨hd, h2⟩
      rcases hpull_mem dir hd with ⟨hpm, hce⟩
      exact Finset.mem_filter.mpr ⟨hpm, by rwa [← hce]⟩
    · rcases Finset.mem_filter.mp hd0 with ⟨hd0', h2⟩
      rcases hsurj d0 hd0' with ⟨dir, hdir, heq⟩
      refine ⟨dir, Finset.mem_filter.mpr ⟨hdir, ?_⟩, heq⟩
      rw [(hpull_mem dir hdir).2, heq]; exact h2
  unfold gridClassifyH1; rw [hmax_eq, hnd2_eq, hemp_eq]
private lemma gridSumSq_ofSet (ψ : F2 → ℂ) :
    gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) =
      ∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2 := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hsh : ∀ u : F2, (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card = (shiftSet S u).card := fun u => by
    congr 1; ext x; simp [S, shiftSet]
  have hneg : ∀ u : F2, (shiftSet S (-u)).card = (shiftSet S u).card := fun u => by
    refine Finset.card_bij (fun x _ => x - u) (fun x hx => ?_) (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun y hy => ⟨y + u, ?_, add_sub_cancel_right y u⟩)
    · simp only [shiftSet, Finset.mem_filter] at hx ⊢
      exact ⟨by simpa [sub_eq_add_neg] using hx.2, by simpa [sub_add_cancel] using hx.1⟩
    · simp only [shiftSet, Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, by simpa [add_neg_cancel_right] using hy.1⟩
  have hreal := sum_erase_zero_eq_two_halfShifts (fun u => ((shiftSet S u).card ^ 2 : ℝ)) (fun u => by rw [hneg u])
  have h12 : (∑ k ∈ Finset.range 12, ((shiftSet S (f2OfNat (getDNat halfShiftsNat k))).card ^ 2 : ℝ)) =
      ((halfShifts2.map fun hs => (gridPop (gridShiftAnd (gridOfSet S) hs.1 hs.2)) ^ 2).sum : ℝ) := by
    have hterm : ∀ k dx dy : Nat, dx < 5 → dy < 5 →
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
      ((∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2 : Nat) : ℝ) := by
    unfold gridSumSq; rw [Nat.cast_mul, Nat.cast_ofNat, ← h12, ← hreal]
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hsh u]; push_cast; rfl
  exact_mod_cast heqR
private lemma gridSumSq_le_99999 (G : Grid5) : gridSumSq G ≤ 99999 := by
  have hpop : ∀ G' : Grid5, gridPop G' ≤ 25 := fun G' => by
    rw [← card_setOfGrid]; exact (Finset.card_le_univ _).trans (by decide)
  unfold gridSumSq; simp only [halfShifts2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h0 := hpop (gridShiftAnd G 0 1); have h1 := hpop (gridShiftAnd G 0 2)
  have h2 := hpop (gridShiftAnd G 1 0); have h3 := hpop (gridShiftAnd G 1 1)
  have h4 := hpop (gridShiftAnd G 1 2); have h5 := hpop (gridShiftAnd G 1 3)
  have h6 := hpop (gridShiftAnd G 1 4); have h7 := hpop (gridShiftAnd G 2 0)
  have h8 := hpop (gridShiftAnd G 2 1); have h9 := hpop (gridShiftAnd G 2 2)
  have h10 := hpop (gridShiftAnd G 2 3); have h11 := hpop (gridShiftAnd G 2 4)
  nlinarith
private lemma gridSumSq_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridSumSq (gridOfSet (affImage a b c d tx ty S)) = gridSumSq (gridOfSet S) := by
  let χ : F2 → ℂ := fun x => if x ∈ S then 1 else 0
  let χ' : F2 → ℂ := fun x => if x ∈ affImage a b c d tx ty S then 1 else 0
  have hS : (Finset.univ.filter fun x : F2 => χ x ≠ 0) = S := by ext x; simp [χ]
  have hS' : (Finset.univ.filter fun x : F2 => χ' x ≠ 0) = affImage a b c d tx ty S := by ext x; simp [χ']
  rw [← hS', gridSumSq_ofSet, ← hS, gridSumSq_ofSet]
  have hlin_inj : Function.Injective (fun u : F2 => affMap a b c d 0 0 u) := (affEquiv a b c d 0 0 hdet).injective
  have hlin_zero : affMap a b c d 0 0 0 = 0 := by funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply]
  have hlin_add : ∀ x u : F2, affMap a b c d tx ty (x + u) = affMap a b c d tx ty x + affMap a b c d 0 0 u := fun x u => by
    funext i; fin_cases i <;> simp [affMap, pair_zero_apply, pair_one_apply] <;> ring
  refine Finset.sum_bij (fun u _ => (affEquiv a b c d 0 0 hdet).symm u) (fun u hu => ?_)
    (fun u1 _ u2 _ h => (affEquiv a b c d 0 0 hdet).symm.injective h)
    (fun v hv => ⟨affMap a b c d 0 0 v, ?_, (affEquiv a b c d 0 0 hdet).symm_apply_apply v⟩)
    (fun u _ => ?_)
  · refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
    have := congrArg (affEquiv a b c d 0 0 hdet) h0
    rw [(affEquiv a b c d 0 0 hdet).apply_symm_apply] at this; exact this.trans hlin_zero
  · refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hv).1 (hlin_inj (h0.trans hlin_zero.symm)), Finset.mem_univ _⟩
  · congr 1
    let v := (affEquiv a b c d 0 0 hdet).symm u
    have huv : affMap a b c d 0 0 v = u := (affEquiv a b c d 0 0 hdet).apply_symm_apply u
    refine Finset.card_bij (fun y _ => (affEquiv a b c d tx ty hdet).symm y) (fun y hy => ?_)
      (fun y1 _ y2 _ h => (affEquiv a b c d tx ty hdet).symm.injective h)
      (fun x hx => ⟨affMap a b c d tx ty x, ?_, (affEquiv a b c d tx ty hdet).symm_apply_apply x⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ', χ, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not, affImage, Finset.mem_image] at hy ⊢
      rcases hy with ⟨⟨x1, hx1, he1⟩, ⟨x2, hx2, he2⟩⟩
      have hs1 : (affEquiv a b c d tx ty hdet).symm y = x1 := by rw [← he1]; exact (affEquiv a b c d tx ty hdet).symm_apply_apply x1
      rw [hs1]; refine ⟨hx1, ?_⟩
      have heq : affMap a b c d tx ty (x1 + v) = affMap a b c d tx ty x2 := by rw [hlin_add, he1, huv, he2]
      rwa [(affEquiv a b c d tx ty hdet).injective heq]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ', χ, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not, affImage, Finset.mem_image] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x + v, hx.2, by rw [hlin_add, huv]⟩⟩
private lemma purity_of_affImage_14_h1 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 1407 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 99999)
    (hgoal : ∀ φ : F2 → ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4 →
      (∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
        4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2 →
      1407 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 99999 →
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
  have hφ_ml4 : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4 := by
    rw [hφ_supp, maxLineF_affImage a b c d tx ty hdet]; exact hml4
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
  have hφ_cls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2 := by
    rw [hφ_supp, gridClassifyH1_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1407 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 99999 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_ml4 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi
private lemma orbPop_eq_14 : ∀ oid : Fin 5, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 1407 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 99999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 2) &&
      1407 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨by rw [gridMaxLine_ofSet]; exact hml4, gridNoTwoEmpty_ofSet S hNo2⟩, gridFullDiff_ofSet ψ hDiff⟩, hcls⟩, hlo⟩, hhi⟩
  unfold stepGridLeaf at hstep; rw [if_pos hcond] at hstep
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
    refine purity_of_affImage_14_h1 ψ hψ (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
      (txN : ZMod 5) (tyN : ZMod 5) hdet h14 hml4 hDiff hNo2 hcls hlo hhi ?_
    intro φ hφ hSφ _ _ _ _ _ _ _
    have hGφ : gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0) = getOrbGrid (w % 32) := by
      rw [hSφ, show (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = S from rfl, hEq, gridOfSet_setOfGrid]
    exact purity_of_orb_idx (w % 32) hoid φ hφ hGφ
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
private lemma unique_dir_through_pair (x y : F2) (hxy : x ≠ y) :
    ∃! d : ZMod 5 × ZMod 5, d ∈ dirListF2 ∧ d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1 := by
  have hdec : ∀ a b c d : ZMod 5, pair a b ≠ pair c d →
      ∃! dir : ZMod 5 × ZMod 5, dir ∈ dirListF2 ∧
        dir.1 * a + dir.2 * b = dir.1 * c + dir.2 * d := by decide
  exact hdec (x 0) (x 1) (y 0) (y 1) (by rwa [pair_eta, pair_eta])
private lemma sum_lineCount_dir (S : Finset F2) (d : ZMod 5 × ZMod 5) :
    ∑ r : ZMod 5, lineCount S d.1 d.2 r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨d.1 * x 0 + d.2 * x 1, hx, rfl⟩⟩
  · intro r1 _ r2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
private lemma card_distinct_pairs (A : Finset F2) :
    ((A ×ˢ A).filter fun p : F2 × F2 => p.1 ≠ p.2).card = A.card * (A.card - 1) := by
  have heq : ((A ×ˢ A).filter fun p : F2 × F2 => p.1 ≠ p.2) =
      A.biUnion (fun x => (A.erase x).image (fun y => (x, y))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hne⟩; exact ⟨x, hx, y, ⟨Ne.symm hne, hy⟩, rfl, rfl⟩
    · rintro ⟨a, ha, b, ⟨hba, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, Ne.symm hba⟩
  rw [heq, Finset.card_biUnion]
  · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hsum : ∑ x ∈ A, (A.erase x).card = ∑ _x ∈ A, (A.card - 1) :=
      Finset.sum_congr rfl fun x hx => Finset.card_erase_of_mem hx
    rw [hsum, Finset.sum_const, smul_eq_mul]
  · intro x _ y _ hxy
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, he⟩
    exact hxy (Prod.mk.inj he).1.symm
private lemma sum_all_lineCount_pairs (S : Finset F2) :
    ∑ d ∈ dirListF2.toFinset, ∑ r : ZMod 5, lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) =
      S.card * (S.card - 1) := by
  let P : Finset (F2 × F2) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  have hP_card : P.card = S.card * (S.card - 1) := card_distinct_pairs S
  have hline_pairs : ∀ d : ZMod 5 × ZMod 5, ∀ r : ZMod 5,
      lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) =
      (P.filter fun p => d.1 * p.1 0 + d.2 * p.1 1 = r ∧ d.1 * p.2 0 + d.2 * p.2 1 = r).card := by
    intro d r
    let L := S.filter fun x : F2 => d.1 * x 0 + d.2 * x 1 = r
    have hfilt : (P.filter fun p => d.1 * p.1 0 + d.2 * p.1 1 = r ∧ d.1 * p.2 0 + d.2 * p.2 1 = r) =
        (L ×ˢ L).filter fun p => p.1 ≠ p.2 := by
      ext ⟨x, y⟩; simp only [P, L, Finset.mem_filter, Finset.mem_product]; tauto
    rw [hfilt, card_distinct_pairs L]; rfl
  simp_rw [hline_pairs]
  rw [← hP_card, ← Finset.sum_product']
  rw [← Finset.card_biUnion]
  · congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
      and_true, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp
      rcases unique_dir_through_pair x y (Finset.mem_filter.mp hp).2 with ⟨d, ⟨hd, heq⟩, _⟩
      exact ⟨(d, d.1 * x 0 + d.2 * x 1), hd, hp, rfl, heq.symm⟩
  · rintro ⟨d1, r1⟩ h1 ⟨d2, r2⟩ h2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨x, y⟩ hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    simp only [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, Finset.mem_univ, and_true] at h1 h2
    have hxy : x ≠ y := (Finset.mem_filter.mp hp1.1).2
    rcases unique_dir_through_pair x y hxy with ⟨d0, _, huniq⟩
    have hd1 : d1 = d0 := huniq d1 ⟨h1, hp1.2.1.trans hp1.2.2.symm⟩
    have hd2 : d2 = d0 := huniq d2 ⟨h2, hp2.2.1.trans hp2.2.2.symm⟩
    have hdeq : d1 = d2 := hd1.trans hd2.symm
    subst hdeq
    have hreq : r1 = r2 := hp1.2.1.symm.trans hp2.2.1
    exact hne (Prod.ext rfl hreq)
private lemma dir_pair_sum_le_30 :
    ∀ c0 c1 c2 c3 c4 : Fin 5,
      c0.val + c1.val + c2.val + c3.val + c4.val = 14 →
      (if c0.val = 4 then 1 else 0) + (if c1.val = 4 then 1 else 0) +
        (if c2.val = 4 then 1 else 0) + (if c3.val = 4 then 1 else 0) +
        (if c4.val = 4 then 1 else 0) ≤ 1 →
      c0.val * (c0.val - 1) + c1.val * (c1.val - 1) + c2.val * (c2.val - 1) +
        c3.val * (c3.val - 1) + c4.val * (c4.val - 1) ≤ 30 := by decide
private lemma exists_two_par4_of_card14 (S : Finset F2) (h14 : S.card = 14) (hml4 : maxLineF S ≤ 4) :
    ∃ d ∈ dirListF2, 2 ≤ (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card := by
  by_contra hno
  push Not at hno
  have hle30 : ∀ d ∈ dirListF2.toFinset,
      ∑ r : ZMod 5, lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) ≤ 30 := by
    intro d hd_fs
    have hd : d ∈ dirListF2 := List.mem_toFinset.mp hd_fs
    have hle4 : ∀ r : ZMod 5, lineCount S d.1 d.2 r < 5 := fun r => by
      have := lineCount_le_maxLineF S d.1 d.2 (dirListF2_ne_zero d hd) r; omega
    let c0 : Fin 5 := ⟨lineCount S d.1 d.2 0, hle4 0⟩
    let c1 : Fin 5 := ⟨lineCount S d.1 d.2 1, hle4 1⟩
    let c2 : Fin 5 := ⟨lineCount S d.1 d.2 2, hle4 2⟩
    let c3 : Fin 5 := ⟨lineCount S d.1 d.2 3, hle4 3⟩
    let c4 : Fin 5 := ⟨lineCount S d.1 d.2 4, hle4 4⟩
    have hsum14 : c0.val + c1.val + c2.val + c3.val + c4.val = 14 := by
      have := sum_lineCount_dir S d; rw [sum_zmod5_eq, h14] at this; exact this
    have hpop5_ite : ∀ a b c d e : Bool, pop5 a b c d e =
        (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
        (if d then 1 else 0) + (if e then 1 else 0) := by decide
    have hc4_le1 : (if c0.val = 4 then 1 else 0) + (if c1.val = 4 then 1 else 0) +
        (if c2.val = 4 then 1 else 0) + (if c3.val = 4 then 1 else 0) +
        (if c4.val = 4 then 1 else 0) ≤ 1 := by
      have := hno d hd
      rw [sum_zmod5_ite (fun r : ZMod 5 => lineCount S d.1 d.2 r = 4), hpop5_ite] at this
      have h' : (if lineCount S d.1 d.2 0 = 4 then 1 else 0) +
          (if lineCount S d.1 d.2 1 = 4 then 1 else 0) +
          (if lineCount S d.1 d.2 2 = 4 then 1 else 0) +
          (if lineCount S d.1 d.2 3 = 4 then 1 else 0) +
          (if lineCount S d.1 d.2 4 = 4 then 1 else 0) < 2 := by
        simpa only [decide_eq_true_eq] using this
      dsimp only [c0, c1, c2, c3, c4]; omega
    rw [sum_zmod5_eq]
    exact dir_pair_sum_le_30 c0 c1 c2 c3 c4 hsum14 hc4_le1
  have hsum_le : ∑ d ∈ dirListF2.toFinset, ∑ r : ZMod 5, lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) ≤
      ∑ _d ∈ dirListF2.toFinset, 30 := Finset.sum_le_sum hle30
  have h182 := sum_all_lineCount_pairs S
  rw [h14] at h182
  have hcard6 : dirListF2.toFinset.card = 6 := by decide
  rw [h182, Finset.sum_const, smul_eq_mul, hcard6] at hsum_le
  omega
private def setBaseC1 : Finset F2 :=
  Finset.univ.filter fun x : F2 => (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ≠ 4
private lemma gridOfSet_setBaseC1 : gridOfSet setBaseC1 = baseC1 := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseC1 ↔ (a = 0 ∨ a = 1) ∧ b ≠ 4 := fun a b => by
    simp [setBaseC1, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet baseC1 row0123 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseC1 : setBaseC1.card = 8 := by decide
private lemma disp_C1 (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hml4f : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2)
    (hlof : 1407 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 99999)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseC1))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.2.2 ≤
           rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.1)
    (hle_ref : gridLe (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))
      (gridRef3 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))) = true) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  have hBsub : ∀ x ∈ setBaseC1, x 0 = 0 ∨ x 0 = 1 := fun x hx => (Finset.mem_filter.mp hx).2.1
  rcases gridOfSet_eq_base_plus_rest Sf setBaseC1 hBsub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseC1, h14f] at hlen
  have hlen6 : rest.length = 6 := by omega
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen6
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    have ha := hbd a (by simp); have hb := hbd b (by simp); have hc := hbd c (by simp)
    have hd' := hbd d (by simp); have he := hbd e (by simp); have hf := hbd f (by simp)
    simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseC1] at hgrid
    have hrun : ∀ aLo aLen ws, checkLeafRange aLo aLen ws = true → aLo ≤ a → a < aLo + aLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aLo aLen ws hchk ha1 ha2
      unfold checkLeafRange at hchk
      rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
      rcases runRange_elim _ (a + 1) (24 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rcases runRange_elim _ (e + 1) (24 - e) we1 we2 he_ok f (by omega) (by omega) with ⟨wf1, wf2, hf_ok⟩
      rw [← hgrid] at hf_ok
      have hcond : (rowPop (gridOfSet Sf).2.2.2.2 <= rowPop (gridOfSet Sf).2.2.1 &&
          gridLe (gridOfSet Sf) (gridRef3 (gridOfSet Sf))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h42, hle_ref⟩
      rw [if_pos hcond] at hf_ok
      exact ⟨wf1, wf2, hf_ok⟩
    have hex : ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      by_cases ha10 : a = 10
      · exact hrun 10 1 leafWits_10 ok_leaf_10 (by omega) (by omega)
      by_cases ha11 : a = 11
      · exact hrun 11 1 leafWits_11 ok_leaf_11 (by omega) (by omega)
      by_cases ha12 : a = 12
      · exact hrun 12 1 leafWits_12 ok_leaf_12 (by omega) (by omega)
      · exact hrun 13 12 leafWits_13 ok_leaf_13 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGridLeaf φ hφ h14f hml4f hDf hN2f hclsf hlof hhif w1 w2 hst
  · omega
private lemma disp_C1_preRef (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hml4f : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2)
    (hlof : 1407 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 99999)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseC1))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.2.2 ≤
           rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.1) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  rcases gridLe_total (gridOfSet Sf) (gridRef3 (gridOfSet Sf)) with hle | hge
  · exact disp_C1 φ hφ h14f hml4f hDf hN2f hclsf hlof hhif hmatch h42 hle
  · refine purity_of_affImage_14_h1 φ hφ 1 0 0 4 0 3 zmod5_det_ref h14f hml4f hDf hN2f hclsf hlof hhif ?_
    intro ψ' hψ' hS' h14' hml4' hD' hN2' hcls' hlo' hhi'
    refine disp_C1 ψ' hψ' h14' hml4' hD' hN2' hcls' hlo' hhi' ?_ ?_ ?_
    · intro x hx01
      rw [hS', mem_affImage_ref3, hmatch (pair (x 0) (4 * x 1 + 3)) (by simpa [pair] using hx01)]
      simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and,
        pair_zero_apply, pair_one_apply, hx01, zmod5_ref3_ne4]
    · rw [hS', ← gridRef3_ofSet]
      have hpr : ∀ r : Row5, rowPop (rowRef3 r) = rowPop r := by decide
      simpa only [gridRef3, hpr] using h42
    · rw [hS', ← gridRef3_ofSet, gridRef3_invol]; exact hge
private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hMax2 hNd2 hSsqLo
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hml4 : maxLineF S0 ≤ 4 := (maxLineF_le_iff S0 4).mpr fun d hd r => by
    rw [lineCount_filter_eq]; exact hml4_raw d.1 d.2 r (dirListF2_ne_zero d hd)
  have hcls : gridClassifyH1 (gridOfSet S0) = 2 := by
    unfold gridClassifyH1
    have hle2 : gridMaxC4 (gridOfSet S0) ≤ 2 := gridMaxC4_le_two S0 (fun d hd => by
      simpa only [S0, lineCount_filter_eq] using hMax2 d (by simpa [dirListF2] using hd))
    have hnd : gridNd2 (gridOfSet S0) ≤ 2 := by
      rw [gridNd2_ofSet]; simpa only [S0, lineCount_filter_eq] using hNd2
    rw [if_neg (by omega), if_pos hnd]
  have hssq_lo : 1407 ≤ gridSumSq (gridOfSet S0) := by
    rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) ≤ 99999 := gridSumSq_le_99999 (gridOfSet S0)
  rcases exists_two_par4_of_card14 S0 h14 hml4 with ⟨d, hd, hpar4⟩
  let R4 := Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 4
  have hR4 : 2 ≤ R4.card := hpar4
  rcases Finset.card_pos.mp (by omega : 0 < R4.card) with ⟨r1, hr1⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1]; omega :
      0 < (R4.erase r1).card) with ⟨r2, hr2⟩
  rcases Finset.mem_erase.mp hr2 with ⟨hr21, hr2'⟩
  have hlc1 : lineCount S0 d.1 d.2 r1 = 4 := (Finset.mem_filter.mp hr1).2
  have hlc2 : lineCount S0 d.1 d.2 r2 = 4 := (Finset.mem_filter.mp hr2').2
  rcases exists_line_basis d.1 d.2 (dirListF2_ne_zero d hd) with ⟨lc, ld, hdet0⟩
  let s := (r2 - r1)⁻¹
  have hs : s ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hr21)
  have hdet1 : (s * d.1) * ld - (s * d.2) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * d.1) * ld - (s * d.2) * lc = s * (d.1 * ld - d.2 * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_14_h1 ψ hψ (s * d.1) (s * d.2) lc ld (-s * r1) 0 hdet1 h14 hml4 hDiff hNo2 hcls hssq_lo hssq_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hml4_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r1)) = lineCount S0 d.1 d.2 r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 d.1 d.2 lc ld r1 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 4 := by
    have := hrow_map r1; rw [sub_self, mul_zero] at this; exact this.trans hlc1
  have h1_c1 : lineCount S1 1 0 1 = 4 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map r2; rw [inv_mul_cancel₀ (sub_ne_zero.mpr hr21)] at this; exact this.trans hlc2
  have hex_miss : ∀ i : ZMod 5, lineCount S1 1 0 i = 4 →
      ∃ m : ZMod 5, ∀ y : ZMod 5, pair i y ∈ S1 ↔ y ≠ m := by
    intro i hi4
    let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S1
    have hY4 : Y.card = 4 := by
      rw [lineCount_row] at hi4; unfold rowPop rowOfSet at hi4
      rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S1)]; exact hi4
    have hcomp : (Finset.univ \ Y).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY4]
      have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
      omega
    rcases Finset.card_eq_one.mp hcomp with ⟨m, hm⟩
    refine ⟨m, fun y => ?_⟩
    have hy_in : y ∈ Finset.univ \ Y ↔ y = m := by rw [hm, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
    constructor
    · intro h heq; exact (hy_in.mpr heq) h
    · intro hne; by_contra hnot; exact hne (hy_in.mp hnot)
  rcases hex_miss 0 h1_c0 with ⟨m0, hm0⟩
  rcases hex_miss 1 h1_c1 with ⟨m1, hm1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * (m0 - m1) ≠ 0 := by simp [show (1 : ZMod 5) ≠ 0 by decide]
  refine purity_of_affImage_14_h1 ψ1 hψ1 1 0 (m0 - m1) 1 0 (4 - m0) hdet2 h14_1 hml4_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 ?_
  intro ψ2 hψ2 hS2_eq h14_2 hml4_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hmatch2 : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S2 ↔ x ∈ setBaseC1) := by
    intro x hx01; dsimp only [S2]; rw [hS2_eq]
    have haff_mem : x ∈ affImage 1 0 (m0 - m1) 1 0 (4 - m0) S1 ↔
        pair (x 0) (x 1 - (m0 - m1) * x 0 - (4 - m0)) ∈ S1 := by
      simp only [affImage, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, heq⟩
        have h0 : y 0 = x 0 := by
          have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
        have h1 : y 1 = x 1 - (m0 - m1) * x 0 - (4 - m0) := by
          have := congrFun heq 1; change (m0 - m1) * y 0 + 1 * y 1 + (4 - m0) = x 1 at this
          rw [h0] at this; linear_combination this
        rwa [← h1, ← h0, pair_eta]
      · intro hm
        refine ⟨pair (x 0) (x 1 - (m0 - m1) * x 0 - (4 - m0)), hm, ?_⟩
        funext i; fin_cases i
        · change 1 * x 0 + 0 * _ + 0 = x 0; ring
        · change (m0 - m1) * x 0 + 1 * (x 1 - (m0 - m1) * x 0 - (4 - m0)) + (4 - m0) = x 1; ring
    rw [haff_mem]
    simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and, hx01, true_and]
    rcases hx01 with h0 | h1
    · rw [h0, hm0]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
    · rw [h1, hm1]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
  by_cases h42 : rowPop (gridOfSet S2).2.2.2.2 ≤ rowPop (gridOfSet S2).2.2.1
  · exact disp_C1_preRef ψ2 hψ2 h14_2 hml4_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hmatch2 h42
  · refine purity_of_affImage_14_h1 ψ2 hψ2 4 0 0 1 1 0 zmod5_det_swap h14_2 hml4_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 ?_
    intro ψ3 hψ3 hS3_eq h14_3 hml4_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3
    refine disp_C1_preRef ψ3 hψ3 h14_3 hml4_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 ?_ ?_
    · intro x hx01
      rw [hS3_eq, mem_affImage_swap01]
      have h01 : 4 * x 0 + 1 = 0 ∨ 4 * x 0 + 1 = 1 := zmod5_swap_01 (x 0) hx01
      rw [hmatch2 (pair (4 * x 0 + 1) (x 1)) (by simpa [pair] using h01)]
      simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and,
        pair_zero_apply, pair_one_apply, hx01, h01]
    · have hr4 : rowOfSet (affImage 4 0 0 1 1 0 S2) 4 = rowOfSet S2 2 := by
        have hmem : ∀ y : ZMod 5, pair 4 y ∈ affImage 4 0 0 1 1 0 S2 ↔ pair 2 y ∈ S2 := fun y => by
          rw [mem_affImage_swap01]; simp [pair_zero_apply, pair_one_apply, zmod5_swap_4]
        simp only [rowOfSet, hmem]
      have hr2 : rowOfSet (affImage 4 0 0 1 1 0 S2) 2 = rowOfSet S2 4 := by
        have hmem : ∀ y : ZMod 5, pair 2 y ∈ affImage 4 0 0 1 1 0 S2 ↔ pair 4 y ∈ S2 := fun y => by
          rw [mem_affImage_swap01]; simp [pair_zero_apply, pair_one_apply, zmod5_swap_2]
        simp only [rowOfSet, hmem]
      rw [hS3_eq]
      change rowPop (rowOfSet (affImage 4 0 0 1 1 0 S2) 4) ≤
        rowPop (rowOfSet (affImage 4 0 0 1 1 0 S2) 2)
      rw [hr4, hr2]
      change rowPop (gridOfSet S2).2.2.1 ≤ rowPop (gridOfSet S2).2.2.2.2; omega
end Support14H1L2S3Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 :=
  Support14H1L2S3Proof.solution_aux
