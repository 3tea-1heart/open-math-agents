import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
namespace Support14H1L1S3Proof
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
private def cP0 : List Nat := [0,2,3,4,6,7,8,9,10,11,12,13,15,16]
private def cSh0 : List (List Nat) := [[11,1,1,0,3,4,5,6,7,8,9,10,7,11],[1,11,0,1,6,2,3,4,10,11,7,8,9,8],[1,0,11,0,5,6,2,3,9,10,11,7,10,9],[0,1,0,11,4,5,6,2,8,9,10,11,11,10],[3,6,5,4,11,0,1,1,6,2,3,4,11,7],[4,2,6,5,0,11,0,1,5,6,2,3,10,11],[5,3,2,6,1,0,11,0,4,5,6,2,9,10],[6,4,3,2,1,1,0,11,3,4,5,6,8,9],[7,10,9,8,6,5,4,3,11,0,1,1,2,3],[8,11,10,9,2,6,5,4,0,11,0,1,6,2],[9,7,11,10,3,2,6,5,1,0,11,0,5,6],[10,8,7,11,4,3,2,6,1,1,0,11,4,5],[7,9,10,11,11,10,9,8,2,6,5,4,11,0],[11,8,9,10,7,11,10,9,3,2,6,5,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(3,8,9,20000),(3,8,9,20000),(2,8,10,20000),(2,8,10,20000),(4,8,13,20000),(4,8,13,20000),(5,6,8,20000),(5,11,12,20000),(5,11,12,20000),(5,6,8,20000),(5,6,8,20000),(6,10,12,20000),(6,10,12,20000),(5,6,8,20000),(7,9,12,20000),(7,9,12,20000),(4,8,13,20000),(0,8,12,20000),(1,10,12,20000),(2,11,12,20000),(4,12,13,20000),(0,8,12,20000),(4,12,13,20000),(2,11,12,20000),(1,10,12,20000),(4,8,13,20000),(3,8,9,20000),(3,8,9,20000),(7,9,12,20000),(1,9,13,20000),(1,9,13,20000),(7,9,12,20000),(2,8,10,20000),(2,8,10,20000),(6,10,12,20000),(1,10,12,20000),(1,10,12,20000),(6,10,12,20000),(5,11,12,20000),(2,11,12,20000),(2,11,12,20000),(5,11,12,20000),(4,12,13,20000),(1,9,13,20000),(4,12,13,20000),(1,9,13,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,11,20000),(3,9,11,20000),(5,6,11,20000),(5,9,13,20000),(5,9,13,20000),(5,6,11,20000),(5,6,11,20000),(6,8,13,20000),(6,8,13,20000),(5,6,11,20000),(7,11,12,20000),(7,11,12,20000),(4,10,13,20000),(4,10,13,20000),(2,10,11,20000),(2,10,11,20000),(4,10,13,20000),(4,10,13,20000),(7,11,12,20000),(1,11,13,20000),(7,12,13,20000),(3,8,13,20000),(3,8,13,20000),(7,12,13,20000),(1,11,13,20000),(7,11,12,20000),(7,12,13,20000),(7,12,13,20000),(6,8,13,20000),(3,8,13,20000),(3,8,13,20000),(6,8,13,20000),(3,9,11,20000),(3,9,11,20000),(5,9,13,20000),(5,9,13,20000)],[(7,8,13,20000),(7,8,13,20000),(4,11,13,20000),(4,11,13,20000),(4,11,13,20000),(4,11,13,20000),(7,8,13,20000),(7,8,13,20000)],[(7,8,12,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,12,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(16422,[671,576,709,567,602,576,642,494,690,616,679,775,646,710,789,702,648,429,744,647,454,679,454,588,671,664]),(16641,[594,618,772,457,633,624,636,827,28,966,818,445,931,850,488,476,747,408,675,748,819,236,444,991,702,708]),(17234,[865,371,827,485,757,490,479,655,275,974,776,499,852,693,853,425,968,685,725,596,1054,159,511,861,825,574]),(17399,[943,915,519,521,599,679,648,680,461,398,528,628,991,489,746,814,1128,939,633,581,593,1042,552,642,389,341]),(18179,[273,138,653,718,994,618,1015,920,834,573,703,1012,641,953,490,612,864,1061,755,642,644,668,537,622,676,563]),(18895,[435,930,501,607,701,761,336,488,1149,913,766,738,1022,782,909,332,729,722,491,756,585,865,890,977,819,691]),(14878,[138,753,431,717,587,660,512,427,460,244,252,607,524,622,658,811,658,731,343,853,713,313,618,591,888,767]),(16056,[736,384,253,545,927,384,230,856,616,715,449,676,691,718,563,796,244,484,705,452,843,941,897,537,556,858]),(18464,[981,1062,523,970,628,771,868,706,839,506,651,444,765,728,491,388,487,695,1149,783,847,606,372,347,1061,796]),(16797,[440,1049,818,572,648,612,836,727,849,645,702,837,732,242,854,765,359,621,778,308,859,205,697,771,179,692]),(17424,[927,352,464,678,747,965,871,767,939,835,672,232,559,391,577,1130,617,722,626,786,290,424,627,892,756,578]),(17016,[693,861,1205,843,319,463,309,964,758,863,373,615,270,556,464,584,754,699,732,737,446,828,729,753,595,603]),(18237,[926,897,541,916,487,710,758,679,837,514,828,484,856,623,424,434,582,853,1212,750,749,462,522,166,1025,1002]),(18630,[748,867,552,990,552,815,867,438,508,870,893,829,233,986,620,840,784,556,393,330,822,918,778,801,678,962])]
private def n0_1 : LNR := [(16841,[577,605,858,675,609,591,688,561,630,751,696,621,676,714,670,891,529,665,590,696,614,707,512,429,645,641]),(17692,[783,980,497,480,460,694,624,721,327,452,576,629,1035,607,854,897,1060,806,800,633,500,1049,672,662,328,566]),(17069,[560,570,808,474,703,714,522,412,226,1072,592,693,699,920,474,601,1015,392,965,727,849,301,560,942,685,593]),(15851,[778,305,452,482,1005,525,317,734,707,695,296,597,707,509,509,616,505,409,671,377,950,1045,599,506,620,935]),(16154,[842,528,718,752,758,677,802,699,580,362,934,536,698,748,713,263,502,204,442,1040,498,586,1055,403,344,470]),(18389,[356,252,572,716,752,421,889,1068,877,480,832,1000,606,1020,596,580,753,1049,786,750,843,688,691,676,567,569]),(19483,[584,742,812,707,852,934,352,562,1112,777,650,822,1181,962,904,529,687,672,345,653,536,739,751,906,1001,711]),(16315,[694,760,1172,566,629,378,463,842,605,567,498,413,199,542,432,441,590,921,839,602,229,799,807,899,741,687]),(18577,[961,1020,450,906,560,774,795,619,525,875,944,909,167,978,687,769,679,648,290,327,823,787,762,754,700,868]),(17904,[858,989,534,853,622,837,640,567,865,446,928,539,786,577,370,505,690,858,1155,606,698,429,465,244,850,993]),(17131,[357,1080,712,640,846,609,1125,688,968,688,477,632,582,411,927,712,364,395,976,342,885,402,709,787,486,331]),(17252,[958,240,347,670,623,899,760,828,924,873,758,442,544,285,669,1076,681,791,635,733,352,406,600,935,602,621]),(16947,[235,1046,788,610,792,585,1136,631,867,769,448,849,713,221,899,603,412,495,787,277,817,381,802,754,482,548])]
private def n0_2 : LNR := [(16447,[594,575,764,747,648,545,724,544,532,745,756,674,729,600,655,663,457,737,611,626,489,750,455,561,658,608]),(17986,[803,926,574,639,432,639,800,837,306,370,569,603,1065,453,763,847,1085,704,635,744,667,1103,663,757,502,500]),(15207,[177,778,445,831,661,871,406,551,412,292,370,620,439,489,690,675,615,779,348,953,731,434,509,654,712,765]),(15774,[644,318,388,477,871,560,388,774,757,762,478,405,677,515,549,699,417,481,727,369,983,994,729,451,598,763]),(16001,[822,595,780,664,846,656,813,568,732,573,709,437,596,787,756,361,744,351,356,903,538,531,977,191,272,443]),(18569,[386,309,604,744,834,415,873,788,924,479,790,1010,539,995,588,666,913,944,923,875,839,749,602,716,443,621]),(17161,[848,323,415,717,639,978,820,818,882,812,689,362,562,405,530,1089,589,588,679,798,279,402,673,1007,726,531]),(16489,[706,789,1191,693,451,517,469,765,767,608,370,456,298,667,318,409,828,837,724,486,449,791,739,822,673,666]),(17958,[811,1014,415,859,573,735,952,703,575,807,840,595,188,992,832,536,533,501,602,314,860,882,582,878,756,623]),(18028,[954,1002,555,842,562,696,718,516,875,501,755,619,854,680,337,651,682,668,1082,739,726,380,472,185,899,1078]),(16058,[589,814,1078,788,265,496,428,916,827,782,309,647,308,543,242,434,838,751,651,489,407,731,777,713,636,599]),(17077,[910,300,418,346,361,791,995,674,950,874,452,426,487,620,783,991,536,652,628,995,351,501,620,938,749,729])]
private def n0_3 : LNR := [(16314,[587,548,729,754,480,687,637,601,623,698,678,694,725,677,800,658,538,567,709,549,481,693,434,507,651,609]),(19105,[464,758,704,604,541,665,276,471,1249,858,880,736,1059,691,928,576,766,655,470,798,767,783,953,837,906,710]),(14974,[217,759,540,773,824,705,528,432,382,278,295,326,479,723,765,776,511,936,327,815,688,391,582,548,711,663]),(16636,[730,434,430,544,1034,582,235,807,626,838,339,727,712,578,553,840,379,391,729,652,817,1030,707,502,449,971]),(15448,[869,511,713,644,761,620,832,599,667,399,738,539,688,682,623,135,675,264,369,871,530,538,966,381,318,516]),(17114,[415,1014,879,535,753,612,982,702,785,644,655,950,736,190,698,732,407,597,798,262,837,271,727,810,316,807]),(17696,[988,565,409,833,596,820,916,816,934,795,359,400,633,723,544,1017,416,508,732,911,446,456,680,1009,848,342]),(16589,[708,850,1086,588,415,327,207,1133,779,631,644,521,250,675,571,630,669,817,711,630,489,585,786,637,675,575]),(18115,[820,847,361,942,605,726,886,542,498,838,921,656,241,1085,743,682,632,764,397,198,682,819,815,813,635,967]),(18358,[920,843,516,442,400,797,963,687,629,889,802,849,122,1073,862,752,596,618,220,512,954,897,586,678,858,893]),(16822,[756,772,1165,640,739,346,349,946,629,533,592,493,181,531,681,545,690,815,860,601,174,672,836,792,768,716])]
private def n0_4 : LNR := [(16703,[720,587,764,779,640,532,653,425,595,676,754,726,680,593,655,757,472,689,630,720,620,770,493,633,616,524]),(17839,[609,714,656,664,364,848,786,840,258,481,525,597,1089,613,815,971,1007,756,782,508,482,1023,800,541,601,509]),(16873,[752,557,785,291,753,730,511,541,165,988,726,500,808,904,604,503,699,800,808,629,921,242,623,840,628,565]),(17086,[679,586,701,508,795,739,523,581,184,1146,718,489,654,757,793,336,797,619,975,668,949,361,582,823,765,358]),(15483,[635,361,288,582,781,545,485,460,691,732,294,499,681,710,374,673,568,329,744,346,854,1056,731,664,464,936]),(16334,[655,706,839,582,817,795,814,743,596,508,853,565,626,791,550,377,663,92,503,1013,554,646,863,245,443,495]),(18030,[315,505,520,691,936,241,1073,926,829,754,712,887,722,770,480,549,919,1044,599,772,777,672,576,622,534,605]),(18926,[478,661,712,309,481,690,589,482,1079,855,728,648,884,797,1076,551,637,595,524,1034,650,922,786,837,1072,849]),(19171,[940,910,537,935,812,718,804,615,524,800,893,844,114,887,918,808,860,677,373,433,767,775,795,685,776,971]),(18144,[960,1023,517,905,544,732,710,647,874,554,730,547,875,708,396,516,518,847,1133,701,721,423,454,200,881,1028])]
private def n0_5 : LNR := [(15914,[677,579,670,640,564,565,672,458,599,714,710,779,694,589,606,581,500,732,572,577,485,735,433,601,604,578]),(18325,[834,981,494,644,666,736,821,826,306,391,486,643,952,532,868,790,982,683,913,638,651,1051,702,693,710,332]),(17512,[806,488,746,539,552,624,490,587,194,1103,746,585,808,760,646,527,785,732,874,822,1046,248,705,812,695,592]),(14930,[260,723,465,747,616,857,319,563,540,231,305,612,443,523,823,649,697,722,314,861,852,361,388,543,779,737]),(16001,[590,329,446,530,1037,523,540,716,654,791,357,464,701,469,465,719,439,461,679,352,888,1037,829,487,615,883]),(16292,[859,676,679,538,678,732,865,578,672,652,612,637,529,735,609,389,610,243,439,1163,497,643,1026,288,336,607]),(18669,[442,227,758,670,744,465,941,975,802,354,817,1052,674,875,555,551,719,1050,771,796,921,700,661,785,605,759]),(16817,[574,749,1308,819,357,585,358,798,762,670,499,422,248,633,401,539,789,639,871,685,459,868,679,874,563,668]),(18555,[1022,889,709,822,646,799,836,669,620,715,903,772,285,804,660,851,744,726,106,300,950,743,740,677,754,813])]
private def n0_6 : LNR := [(16035,[652,568,709,659,553,487,610,486,590,668,818,757,638,611,647,702,542,612,619,614,552,723,442,557,691,528]),(18151,[918,780,578,601,550,770,695,713,380,322,515,772,907,465,903,880,1016,870,790,573,705,1039,839,654,637,279]),(18811,[392,900,659,579,760,723,435,513,1063,886,845,651,1140,684,835,448,706,665,388,771,532,846,835,909,905,741]),(15149,[226,755,353,834,602,691,454,550,407,440,304,609,345,438,787,636,711,739,360,1021,791,442,526,640,748,740]),(16377,[845,357,481,612,922,365,453,847,619,731,326,571,840,537,542,646,453,405,635,410,829,959,692,585,610,1105]),(15549,[769,460,641,704,691,786,845,525,634,429,726,507,601,777,613,170,656,285,555,905,447,635,1034,341,317,496]),(16416,[1015,346,342,628,520,842,810,743,948,580,664,264,607,513,622,939,466,750,530,741,425,437,490,1136,519,539]),(16733,[695,760,1250,613,594,585,320,827,826,557,418,522,172,600,489,481,734,844,837,544,426,779,733,843,716,568])]
private def n0_7 : LNR := [(16252,[624,542,669,729,496,686,616,516,573,682,746,858,675,564,633,609,483,628,708,647,492,730,477,583,671,615]),(18323,[362,278,688,457,749,513,1135,895,864,658,625,890,483,1065,729,683,836,920,737,906,770,843,404,626,564,643]),(19041,[488,714,694,566,623,764,436,538,1117,712,880,635,1140,696,891,386,715,736,553,715,594,754,894,878,1001,921]),(14519,[188,666,412,629,659,576,582,337,405,175,360,411,448,637,797,652,608,711,505,791,699,408,595,681,884,703]),(16385,[694,262,501,543,961,733,258,1050,661,674,592,525,706,514,621,899,408,291,642,442,888,871,634,452,631,932]),(17239,[425,1072,913,598,727,667,949,742,872,673,580,848,698,297,974,729,416,448,892,285,841,255,657,673,328,680]),(16873,[903,391,364,689,544,879,885,595,930,845,500,409,641,434,451,1024,594,770,576,814,360,384,729,1081,509,572])]
private def n0_8 : LNR := [(16333,[678,542,738,676,560,565,664,526,616,589,781,743,684,599,565,697,456,637,543,612,723,735,599,612,774,419]),(18165,[756,825,638,647,452,802,676,874,341,452,577,692,1069,546,855,993,1004,808,776,612,496,1038,755,476,522,483]),(17271,[854,471,852,484,767,735,518,466,212,1110,584,548,789,735,675,402,879,826,792,631,973,264,651,768,734,551]),(17410,[752,589,707,411,818,798,471,581,130,1241,649,781,695,796,610,567,728,682,941,730,822,277,704,667,777,486]),(15676,[806,486,732,658,815,613,826,546,622,398,727,676,566,741,747,259,801,53,574,890,333,487,917,327,453,623]),(18595,[231,277,573,760,863,388,945,909,870,567,957,896,583,916,478,666,957,913,909,875,842,758,560,782,469,651])]
private def n0_9 : LNR := [(16383,[740,545,741,722,675,621,636,462,594,641,714,815,691,521,651,589,482,704,574,623,578,728,509,637,719,471]),(17827,[789,798,508,515,403,728,775,723,397,297,550,765,903,508,780,910,1058,699,833,599,705,1025,906,667,642,344]),(17088,[673,486,797,357,679,771,491,581,199,1052,654,663,791,973,548,590,765,752,832,572,869,157,796,748,808,484]),(16060,[676,436,390,391,934,641,399,601,716,664,376,594,683,602,336,703,308,409,796,477,1003,1115,781,655,479,895]),(15953,[771,658,831,555,741,731,919,836,423,404,942,449,738,671,487,282,613,214,353,989,414,553,887,455,344,693])]
private def n0_10 : LNR := [(16146,[687,509,666,829,533,571,607,542,622,687,705,828,675,545,691,639,505,648,615,606,571,666,516,543,670,470]),(17561,[720,867,489,409,371,788,746,825,308,424,540,737,953,497,804,796,984,874,855,628,525,1107,747,645,516,406]),(14798,[137,820,316,778,475,651,466,683,273,272,355,621,577,605,562,742,579,628,286,965,728,303,574,802,822,778]),(15935,[759,281,507,495,868,559,327,831,697,657,415,512,676,490,465,723,514,232,709,413,1056,1060,592,537,648,912])]
private def n0_11 : LNR := [(15816,[709,636,595,613,586,519,512,535,665,548,767,820,636,630,632,587,562,578,586,552,589,642,445,694,704,474]),(19272,[445,786,775,647,735,715,362,520,1154,888,844,567,1134,624,1077,407,775,721,399,800,666,794,796,900,919,822]),(15658,[179,807,503,870,690,755,457,535,390,399,399,549,447,599,719,880,560,793,347,1015,801,430,566,494,808,666])]
private def n0_12 : LNR := [(16603,[630,733,780,551,745,651,693,460,578,631,828,652,687,569,472,756,566,761,529,631,567,694,642,572,694,531]),(17828,[808,771,620,674,560,772,711,964,361,449,266,836,1184,914,819,955,973,738,620,460,373,847,656,470,634,393])]
private def n0_13 : LNR := [(15466,[614,615,521,526,539,604,543,524,660,619,808,741,599,577,646,586,685,648,608,499,511,612,460,569,604,548])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 512 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 262144 654 11120616 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 262144 654 11120616 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 262144 654 11120616 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,5,6,7,8,10,11,12,13,15,16]
private def cSh1 : List (List Nat) := [[11,0,1,1,2,3,4,5,7,8,9,10,7,11],[0,11,0,1,6,2,3,4,11,7,8,9,8,7],[1,0,11,0,5,6,2,3,10,11,7,8,9,8],[1,1,0,11,4,5,6,2,9,10,11,7,10,9],[2,6,5,4,11,0,1,1,2,3,4,5,7,8],[3,2,6,5,0,11,0,1,6,2,3,4,11,7],[4,3,2,6,1,0,11,0,5,6,2,3,10,11],[5,4,3,2,1,1,0,11,4,5,6,2,9,10],[7,11,10,9,2,6,5,4,11,0,1,1,2,3],[8,7,11,10,3,2,6,5,0,11,0,1,6,2],[9,8,7,11,4,3,2,6,1,0,11,0,5,6],[10,9,8,7,5,4,3,2,1,1,0,11,4,5],[7,8,9,10,7,11,10,9,2,6,5,4,11,0],[11,7,8,9,8,7,11,10,3,2,6,5,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(4,9,13,20000),(5,6,11,20000),(5,8,13,20000),(5,8,13,20000),(5,6,11,20000),(5,6,11,20000),(6,11,12,20000),(6,11,12,20000),(5,6,11,20000),(7,10,12,20000),(7,11,13,20000),(7,11,13,20000),(7,10,12,20000),(5,8,13,20000),(3,11,12,20000),(3,11,12,20000),(5,8,13,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(2,9,13,20000),(2,9,13,20000),(4,9,13,20000),(7,10,12,20000),(3,10,13,20000),(3,10,13,20000),(7,10,12,20000),(6,11,12,20000),(7,11,13,20000),(3,11,12,20000),(3,11,12,20000),(7,11,13,20000),(6,11,12,20000),(2,9,13,20000),(3,10,13,20000),(6,13,13,20000),(6,13,13,20000),(3,10,13,20000),(2,9,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(6,8,13,20000),(4,7,10,20000),(7,11,12,20000),(7,11,12,20000),(4,7,10,20000),(4,7,10,20000),(4,10,13,20000),(4,10,13,20000),(4,7,10,20000),(4,10,13,20000),(2,11,12,20000),(2,11,12,20000),(4,10,13,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000),(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(6,8,13,20000)],[(7,8,13,20000),(7,8,13,20000),(4,11,13,20000),(4,11,13,20000),(4,11,13,20000),(4,11,13,20000),(7,8,13,20000),(7,8,13,20000)],[(7,8,12,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000),(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,9,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,12,20000),(7,8,12,20000),(6,9,12,20000),(6,9,12,20000),(5,10,12,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(51888,[2663,2143,1719,1686,1634,2066,2117,1892,2374,1912,1998,1703,1873,2265,1569,1881,2116,1649,1723,2288,1803,2230,2462,2321,1709,2092]),(51704,[1539,2389,3334,1933,2314,1557,2511,1304,1451,1454,1243,1873,1695,2673,2420,2527,679,1895,1035,3094,2867,1580,2131,1970,1820,2416]),(53615,[2694,2282,1660,2320,2067,2382,2736,1184,593,1964,2579,2018,2843,2440,2020,1282,2553,1833,2654,1699,3016,2800,904,1448,1625,2019]),(50126,[2293,2440,1070,1955,1341,1618,2854,1482,455,2087,2071,2522,3271,2506,1696,1221,1992,2324,2352,1473,2323,2292,983,1823,1462,2220]),(48690,[1917,3068,1937,1408,2483,2026,662,1618,1375,2295,2756,2180,751,1605,1267,2525,1961,2580,1788,1069,1542,1834,1377,2303,1378,2985]),(54136,[1851,1627,2103,2319,1996,2707,856,2750,759,2227,915,1840,2260,2642,2640,1871,2450,2007,1516,1550,1512,2911,2802,2335,3346,2344]),(52075,[927,1188,1626,997,2851,1702,2466,1514,2242,1700,2013,1647,1657,2123,2353,1911,2729,3380,3168,2381,1256,2765,2615,1826,1501,1537]),(50409,[1593,913,1838,1942,2022,2730,1484,1610,2834,2042,1587,2286,2432,2199,1859,2217,1252,1383,2742,435,3137,1674,2814,1559,1144,2681]),(58702,[1787,2617,1472,3376,2179,1071,2742,2904,3024,2528,2368,2205,1884,1055,1989,2080,1484,2744,2088,2012,2423,2657,2148,2198,2804,2863]),(47892,[2515,809,3020,771,1416,1780,2484,3288,1647,2546,2251,1345,1244,1522,1345,2303,1580,1866,1901,1261,2544,2439,1274,1544,2293,904]),(51090,[1269,1908,3210,1546,2013,2528,1705,2623,2180,1854,1834,2408,3401,1141,684,1423,2326,1394,2554,2975,1053,1084,1525,1887,1904,2661]),(48984,[1829,2248,932,1608,3133,2436,2650,791,2450,2503,1243,2334,1665,1221,1578,2176,2033,1314,1550,1891,2053,993,1699,2384,3541,729]),(57277,[1074,2199,1424,3664,1885,1602,2589,2908,2368,2366,3071,1566,2074,1379,2196,2125,1276,1967,2422,2468,2507,2164,2296,3208,2317,2162]),(47217,[2873,1798,1484,2600,424,2185,655,1072,2602,1251,2093,1687,2115,1369,2654,2815,1624,2722,2162,2832,1276,1625,1186,577,2404,1132])]
private def n1_1 : LNR := [(50316,[2118,2037,1615,1749,1806,2370,2144,2048,1897,1772,2278,1771,1541,1841,1748,1895,1897,1225,2030,2402,1930,2418,2408,1880,1558,1938]),(52758,[2632,2415,2905,1450,2556,1150,2583,1649,1265,1503,951,1896,1312,2151,2983,1866,776,2096,2290,2913,3036,1484,2054,2636,1919,2287]),(50368,[2237,2829,1537,2448,948,2099,3378,1269,599,1618,1917,2211,2987,2605,1625,1555,2519,2515,2027,1272,2066,2281,1154,1617,1194,1861]),(49277,[2222,2466,1498,1864,2548,0,722,2489,2017,2016,2267,2308,2785,2741,2280,1914,2230,1134,2113,1957,2062,1467,2567,1184,1456,970]),(49827,[2541,2186,2060,1846,2709,1983,942,1484,890,2513,2893,2419,1197,1044,1430,2436,2009,2729,1228,1442,1869,1697,1789,2522,1261,2708]),(53727,[2427,1994,2259,2549,1887,2510,1282,2466,1043,1975,1423,1091,2306,2508,2468,1920,1995,2151,1830,1356,652,2483,3239,2712,3214,1987]),(50333,[917,775,1662,1088,2554,1386,2324,1208,2143,1920,1643,1450,2132,1750,2328,2286,2594,3494,2634,2371,1200,3097,2486,1875,1421,1595]),(50271,[2321,1769,1838,2399,424,2413,852,897,2489,2152,2597,2274,1885,1901,2680,1842,1395,2623,2216,3040,1794,1580,1720,1033,2738,1399]),(54256,[1820,2199,1147,3145,2093,945,2612,2790,3085,2779,2329,1494,1873,1321,2428,1748,1116,2057,2044,1858,1661,2647,1407,2423,2327,2908]),(49495,[1848,1747,3205,426,765,1531,2857,2954,1949,2577,2373,1762,1390,1666,1817,2463,2274,1793,1850,763,2290,1909,1704,1650,2648,1284]),(50809,[1346,1471,2857,1450,2170,2381,2098,2610,2283,1082,2437,3099,3020,1765,1588,1111,2153,1382,1993,2556,622,1170,1283,1895,2208,2779]),(44816,[1900,986,2678,1198,697,1348,2217,3102,1392,2327,1761,1669,895,1782,849,2561,1859,1812,2343,1134,2123,1840,919,1788,2383,1253]),(59642,[2142,2025,1446,2991,2326,1988,3097,3177,3370,2951,2811,1327,2313,1588,3137,2050,1956,2309,1091,2208,2316,1993,1639,2474,2053,2864])]
private def n1_2 : LNR := [(50709,[2626,1918,1845,2265,1597,1926,1978,1986,2078,2036,1694,1987,1441,1765,1501,1552,2305,1641,2063,2128,1721,2129,2443,2061,1781,2242]),(49919,[2583,1960,3035,1644,2244,1162,2293,915,1708,1009,883,1609,1906,1658,2862,2364,794,1627,1272,2696,2561,2321,1884,2777,1821,2331]),(50884,[1723,919,2011,2256,1631,2766,1635,1793,2608,2172,1413,2272,2633,2039,2050,2225,1417,2005,2493,564,2854,1142,2618,2674,980,1991]),(47894,[2159,1805,1859,2676,2531,203,860,2396,2078,1574,2406,1807,2496,2284,2337,1889,2659,1428,1511,1729,1804,1268,2238,1765,1540,592]),(46010,[1760,2230,2139,1699,2394,2138,883,1126,1227,2061,2975,1897,1185,1121,1472,2227,2040,2514,683,1141,1633,1829,1447,2273,1205,2711]),(51302,[1469,1697,1845,2392,1920,2772,1028,2851,510,1884,1374,1598,1969,2540,2666,1475,1589,2151,1609,1660,1491,2509,2678,2261,3346,2018]),(47950,[1539,2411,579,1307,2709,2070,2228,1168,2504,2061,1443,2984,1633,2003,1363,1981,1692,997,1961,1577,1578,1568,1656,2663,3247,1028]),(52395,[2425,2332,2072,2128,837,2232,1413,845,2474,2501,2495,2637,2180,1062,2848,2629,1637,2495,2458,2365,1500,1625,2265,570,2950,1420]),(56118,[1109,2501,1328,2878,1511,1315,2737,2634,2903,2818,2353,1564,2582,1701,1915,1820,1207,2525,1195,2334,2613,2484,2044,2607,2522,2918]),(47483,[2075,1231,2692,400,841,1589,2598,3054,1844,2742,2416,1270,1248,2061,1440,2565,1847,1192,2118,1441,2314,2227,1232,1555,2379,1112]),(52769,[1840,1586,2834,1478,2106,2400,2754,2839,2241,1299,2492,2736,3015,1685,2254,1466,2476,1439,1898,2560,322,989,1171,2122,1998,2769]),(49470,[2277,1308,3334,1694,1775,2017,2913,2965,2293,2125,2364,1439,975,2919,363,2104,1172,2796,1796,1292,1949,2012,1372,990,2328,898])]
private def n1_3 : LNR := [(53725,[2664,2031,1794,1786,1896,2023,2095,1868,2167,2169,2245,2225,1642,2450,1994,2102,2290,1597,2183,2222,1500,2066,2347,2358,1858,2153]),(50302,[819,887,1592,1206,2880,1708,2186,1536,2211,1239,1884,1565,1475,1591,2436,1881,2779,3127,3166,2246,1506,2986,2241,1844,1624,1687]),(50874,[1711,1379,2293,1849,1755,2811,1342,1625,3026,2352,1585,1776,2288,2309,2398,1723,1578,1559,2744,58,3070,1370,2702,2157,1086,2328]),(48697,[1694,2052,1758,2027,2724,547,937,2541,2607,1235,2489,1918,2556,2861,2505,1983,2693,750,959,1859,2296,1934,1817,981,1742,1232]),(48337,[1865,2643,2159,1523,2651,2217,665,1473,1417,2062,2968,2155,1090,1381,1376,2111,2050,2776,733,1069,1857,1839,1457,2490,1415,2895]),(53812,[1736,2433,3244,796,2051,2542,2219,3118,1989,1657,2154,2624,3077,687,1648,1320,2723,1790,2456,2577,1595,700,2169,1624,2232,2651]),(44222,[1293,1734,744,1674,2454,2264,2356,709,1742,2313,2002,1855,1571,1662,933,1146,1812,1086,1229,2216,1996,870,1950,2401,3273,937]),(50374,[2399,1881,1732,1936,433,2747,686,1221,2603,2046,2129,2605,2129,1941,2819,2272,1091,3111,2063,3071,1723,1737,1142,1245,2616,996]),(59095,[1592,2460,1159,3247,1693,1484,2724,3179,3003,2041,2748,1131,2185,1452,1672,2305,1942,2909,1971,2726,3015,1797,2140,3069,2678,2773]),(49038,[1829,2529,1303,2277,3286,2347,2642,1165,2389,2187,1229,2211,1629,2220,695,1538,1489,2142,1763,1398,1545,1137,2218,1951,3331,588]),(51060,[1699,1837,3187,2038,2254,2150,1763,2592,2525,2028,1422,2161,3372,1020,621,1322,1901,1055,2623,3126,853,2165,1433,1560,1589,2764])]
private def n1_4 : LNR := [(51978,[2508,1865,1925,2242,1581,2025,1972,2025,2190,2226,1608,2089,1397,2145,1718,1729,2542,1883,1783,2323,1983,2287,2289,1948,1588,2107]),(50267,[1688,1951,3175,2336,2239,1337,2487,1016,1398,1474,1275,1264,1356,2379,2639,2594,1008,1452,1621,3140,2641,1526,1872,2357,1825,2217]),(53090,[2526,2456,1728,2500,1752,2280,2751,1241,857,1632,2245,2219,3044,2430,2063,1268,2404,2090,2424,1456,2591,2912,584,2169,1730,1738]),(54740,[2325,2572,2040,2622,1695,2372,2970,1255,671,1973,2527,2029,3022,2325,2061,1748,2894,2005,2698,1481,2565,2491,1111,1787,1804,1697]),(48415,[1147,2256,2339,1894,2088,1929,753,1233,1496,2021,3217,1982,1007,1685,1601,2464,2692,2608,773,1148,2038,1559,1658,2502,1582,2743]),(52405,[2090,1293,1276,2429,1940,2680,1234,2964,794,1102,1279,1702,2327,2500,2425,2951,2117,2108,1461,1882,1309,2258,2414,2051,3328,2491]),(50793,[1213,1337,1711,1022,2986,1638,2574,1590,2014,2358,1567,1322,2132,1442,2624,2084,2421,3178,2568,2145,921,2937,2456,1611,1192,1750]),(49992,[2118,1289,2134,2331,2167,2671,2018,1752,2982,1706,1802,2417,2143,2669,1274,1866,553,2191,2534,244,2443,1234,2852,1384,1146,2072]),(56374,[1658,2864,1313,3124,1739,1533,2489,2982,3049,2011,2850,839,2192,990,1623,2080,1669,2422,2506,2225,2500,2092,2116,2936,2306,2266]),(46255,[2196,1186,2818,384,620,1495,2890,3035,1551,2436,2521,1399,1194,1488,1566,2208,1675,1492,1667,1137,2443,2211,1495,1512,2578,1058])]
private def n1_5 : LNR := [(50001,[2064,2093,1834,2182,1657,2173,2021,2188,2170,1756,1791,2227,1218,1847,1675,1837,2158,1442,1928,2210,1715,2423,2261,1808,1442,1881]),(51476,[1881,2426,3295,2177,2183,1282,2636,1008,1596,1166,755,1945,1591,2140,2509,2979,1309,1791,1446,2705,2751,1656,1993,2088,1923,2245]),(52021,[2064,2889,1895,2824,1611,2345,2928,1356,998,1364,2323,1726,2805,2047,1964,1260,2808,2140,2342,1241,2631,2654,844,1750,1646,1566]),(45524,[2237,2011,1104,1923,2450,169,942,2532,1885,1487,2226,1462,2720,1999,2627,2132,2101,1021,1692,1768,1859,1575,1971,1034,1321,1276]),(50160,[1922,2654,1972,1719,2761,2293,933,1488,1375,2503,2965,1867,1085,1700,1558,3008,2271,2360,1769,1501,1301,1502,1231,2374,1288,2760]),(53712,[2518,2064,2191,2483,2556,2721,1269,2595,1054,1712,1401,1300,1930,2280,2339,1634,1747,1970,2000,1475,1291,2532,3015,1792,3751,2092]),(51349,[1168,1539,1284,716,2316,1579,2416,1317,1944,1958,1779,1490,1772,2320,2226,1896,2901,3416,2894,2420,1532,2282,2957,1522,1570,2135]),(49980,[2436,2382,1940,1720,477,2405,1019,1335,2925,2035,2083,2268,1882,1675,3176,1728,1299,3035,1951,2611,1549,1804,1327,1233,2492,1193]),(58449,[1775,2444,1039,2931,1926,963,3077,2832,2985,2271,2756,2296,2417,1572,1949,2569,1114,2556,1784,1903,1961,2687,2310,2583,2674,3075])]
private def n1_6 : LNR := [(49954,[2372,1830,1530,1971,1511,2060,2084,2165,1803,1780,1648,2211,1411,1781,1703,1750,2440,1675,1753,2302,2067,2163,2366,1803,1642,2133]),(50804,[2099,2362,3048,1904,2257,996,2675,1397,1543,1086,784,1709,1189,2270,2918,2301,1377,1957,1898,2476,2515,1177,1756,2168,2181,2761]),(51636,[2048,1165,1892,2452,2098,3008,2187,2050,2901,2387,1466,2165,2072,2348,2696,1865,1556,1876,2399,439,2434,794,2304,1835,736,2463]),(48744,[2052,2604,1821,2462,2672,192,957,2583,2129,1849,2022,2099,2699,2306,1875,2046,2351,1604,1492,1560,2079,1322,2619,1246,1310,793]),(48760,[2069,2165,2238,1660,2628,1838,859,1244,1337,2332,3200,2152,869,1673,1385,2206,2144,2356,1164,1299,1645,1995,1335,2141,1694,3132]),(54491,[1976,1632,2315,2793,2413,2868,818,2773,856,2168,1515,1643,1883,2627,2509,1581,1676,1886,2095,1807,1350,2877,2769,2517,3285,1859]),(48126,[1491,1823,862,1935,3048,2484,2538,680,2305,2856,1486,1975,1720,1550,1491,1926,2376,830,1676,2092,1872,1149,1537,2091,3249,1084]),(49122,[2676,2257,1812,1899,484,2443,662,1212,2979,1712,2166,1944,2018,1238,2906,1822,1186,2982,2053,2845,1751,1522,1603,1014,2567,1369])]
private def n1_7 : LNR := [(51905,[2326,1810,1830,2176,1694,2116,1998,2179,2118,1889,1691,2415,1242,2348,1601,1823,2551,1878,1932,2300,1947,2194,2132,2009,1665,2041]),(48914,[1203,1323,2146,1597,2852,1856,2685,1437,2473,1539,1928,963,1885,2143,1339,1533,2102,3828,2230,1954,1012,2311,2582,1498,1456,1039]),(45750,[1031,863,1732,2310,1057,2404,1466,1669,2529,2078,1231,1836,2270,2163,2120,1777,1519,1662,2285,432,2595,1003,2337,2155,849,2377]),(50789,[1639,2219,1627,2038,2858,608,918,2826,1845,2223,2639,2359,2541,2675,2684,1805,2499,1290,1750,2160,2329,1453,2190,1542,1351,721]),(45840,[2669,2087,1496,1691,2629,2195,481,1707,1102,2149,2363,1605,1417,1040,1060,2909,1606,2429,1333,1686,1493,1729,961,2352,941,2710]),(52429,[1508,2111,2810,1210,2138,2589,1926,2710,2173,1339,1948,2787,3341,1173,1169,1165,2412,1582,2424,2939,1423,1018,1689,1586,2361,2898]),(48352,[1855,2453,739,1144,2737,2196,2429,646,2867,2226,1254,2233,1800,1937,1476,1907,2059,839,1930,1756,1664,1649,1334,2751,3342,1129])]
private def n1_8 : LNR := [(48870,[1921,2221,1711,1952,1388,2189,1832,2132,2076,1948,1470,1677,1626,1601,1752,1627,2143,1676,1745,2260,2018,2315,2161,2270,1367,1792]),(51352,[1516,2671,2973,1430,2023,1410,2607,1414,1726,1501,902,1711,1504,3039,2673,2896,958,1493,1542,2820,2505,1578,1715,2244,1965,2536]),(53839,[2550,2627,1602,2559,1584,2566,3204,1231,952,1394,2509,1816,3133,2612,1894,1872,2948,1958,2197,1596,2526,2408,1177,1588,1519,1817]),(51787,[1794,2443,1790,2668,1513,2255,2556,1184,983,1919,1929,2205,2991,2567,1764,1423,2833,2040,2037,1537,2796,2900,405,1201,1860,2194]),(51522,[2525,2681,2028,1242,2857,2714,632,1672,1788,1783,2933,1813,1321,1647,1105,3109,2090,2690,1469,1485,2135,1795,1255,2717,1448,2588]),(52528,[2257,1702,1858,2419,2052,2603,1112,2586,574,1607,1415,1295,2278,2639,2719,1746,1780,1750,2012,1199,741,2854,2911,2721,3512,2186])]
private def n1_9 : LNR := [(50684,[1887,2216,1702,2051,1750,2427,2051,2288,1959,1953,1750,2482,1433,1992,1886,1746,1967,1585,1934,2324,1781,2435,2174,1784,1397,1730]),(50685,[1952,2624,3321,2580,2347,1337,2859,1256,1545,1002,1122,1362,1143,2122,2486,2540,1018,1665,1847,2778,2531,1440,1986,1677,1781,2364]),(52839,[2397,2350,1783,2480,1638,2518,3173,1205,659,2107,2474,1703,3215,2481,1970,1257,2590,2096,1878,1554,2698,2438,1064,1525,1584,2002]),(48931,[2232,2359,1676,1941,2632,504,919,2603,2580,1417,2384,1551,2405,3114,2297,1536,2632,1365,1388,2018,2120,1489,2128,817,1641,1183]),(51323,[2427,2809,1973,1537,2778,2409,583,1600,1481,2595,2659,1834,985,1566,1551,2623,2424,2376,1712,1405,2151,1923,1233,2195,1249,3245])]
private def n1_10 : LNR := [(48411,[2049,1737,1586,2130,1609,2048,1943,2209,2009,1705,1499,2123,1335,1512,1879,1469,2435,1779,1609,2150,2125,2094,2006,1787,1614,1970]),(50786,[1993,2045,3489,2489,2164,951,2397,1035,1828,1533,856,1374,1139,2412,2620,2460,1577,1693,2130,2780,2167,1444,1619,2684,1723,2184]),(49780,[1837,768,1651,2183,1840,2681,1490,1343,2928,2109,1481,2005,2569,2453,2061,1938,1277,1593,2858,434,2975,1322,2520,1523,1108,2833]),(49541,[2265,2810,1202,1787,2331,271,1120,3021,1515,2165,2117,2105,2443,3296,2161,1158,1989,2025,2084,1954,2317,801,2538,1363,1368,1335])]
private def n1_11 : LNR := [(49729,[1823,2109,1906,2129,1717,2158,2241,2212,1893,1519,1800,2363,1454,1394,2113,1847,2137,1821,1573,1911,1947,2335,2289,1996,1420,1622]),(49999,[1103,847,1420,770,2649,1357,2070,1589,1668,2088,1602,1733,1995,2166,2150,1309,2121,3754,2737,2723,1933,2734,2246,2300,1287,1648]),(49207,[1818,633,1990,2592,1592,2216,1543,1530,2358,2022,1573,2259,2318,1827,1535,2086,1702,1511,3180,352,2959,1096,2626,2477,1180,2232])]
private def n1_12 : LNR := [(52113,[2293,1976,1992,1853,1923,2124,2117,2198,2326,2254,1581,2296,2059,1903,1737,2013,1821,1656,1382,2138,1964,2811,2170,2012,1615,1899]),(49457,[1504,2388,2558,1461,1912,1720,2724,835,930,1803,1959,846,1578,2516,2496,2636,947,970,1625,3170,2470,1602,2830,1644,1458,2875])]
private def n1_13 : LNR := [(51722,[1416,1831,1857,2055,2035,2423,2008,2295,1649,2070,1948,2860,1624,1938,2213,2230,1926,1947,1920,2311,1921,1979,1995,1945,1741,1585])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 1536 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 2359296 1955 99372650 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 2359296 1955 99372650 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 2359296 1955 99372650 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,5,6,7,9,10,11,12,13,15,16,17]
private def cSh2 : List (List Nat) := [[11,0,1,2,3,4,6,7,8,9,10,7,11,10],[0,11,0,6,2,3,5,11,7,8,9,8,7,11],[1,0,11,5,6,2,4,10,11,7,8,9,8,7],[2,6,5,11,0,1,0,2,3,4,5,7,8,9],[3,2,6,0,11,0,1,6,2,3,4,11,7,8],[4,3,2,1,0,11,1,5,6,2,3,10,11,7],[6,5,4,0,1,1,11,3,4,5,6,8,9,10],[7,11,10,2,6,5,3,11,0,1,1,2,3,4],[8,7,11,3,2,6,4,0,11,0,1,6,2,3],[9,8,7,4,3,2,5,1,0,11,0,5,6,2],[10,9,8,5,4,3,6,1,1,0,11,4,5,6],[7,8,9,7,11,10,8,2,6,5,4,11,0,1],[11,7,8,8,7,11,9,3,2,6,5,0,11,0],[10,11,7,9,8,7,10,4,3,2,6,1,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(3,9,13,20000),(3,9,13,20000),(4,8,13,20000),(4,8,13,20000),(5,7,13,20000),(5,7,13,20000),(6,10,13,20000),(6,10,13,20000),(5,7,13,20000),(5,7,13,20000),(4,8,13,20000),(4,8,13,20000),(3,9,13,20000),(3,9,13,20000),(6,10,13,20000),(6,10,13,20000)],[(5,7,12,20000),(5,7,12,20000),(6,10,12,20000),(6,10,12,20000),(6,10,12,20000),(6,10,12,20000),(5,7,12,20000),(5,7,12,20000)],[(5,7,11,20000),(5,7,11,20000),(6,10,11,20000),(6,10,11,20000),(3,9,11,20000),(3,9,11,20000),(4,8,11,20000),(4,8,11,20000),(3,9,11,20000),(3,9,11,20000),(6,10,11,20000),(6,10,11,20000),(5,7,11,20000),(5,7,11,20000),(4,8,11,20000),(4,8,11,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(769048,[18439,20432,20538,22421,21157,20663,21205,21358,19692,20361,19583,22612,16086,19894,15540,21469,20827,22267,20630,16830,19204,16936,15747,16182,18485,21748,14755,13936,17548,15579,15050,20329,17625,20120,17445,22733,19582,21666,23233,19141]),(758425,[19448,24458,19381,17502,16450,23838,14452,24212,18679,16850,25867,18272,25657,21130,28272,10594,22719,25522,25374,17175,3641,26534,24902,11699,18033,14805,12522,6435,18748,23854,29081,13127,17389,19133,18584,21068,8765,20072,12547,21634]),(801871,[30975,24299,22724,23324,14016,21859,20680,16022,23243,20788,16532,12584,10706,11972,24224,25549,22677,15207,18734,22222,18205,16727,13126,15518,13408,10532,30898,10838,18998,30728,23101,23304,25892,11246,26678,21896,25608,19387,26287,21157]),(783480,[15882,13305,13216,33848,17014,24407,12240,18681,14750,18668,19109,26559,19034,28586,17753,25806,26397,12677,27962,18218,15901,23267,23877,16652,18632,15790,21326,26404,16905,18314,12018,18397,28430,22264,19959,12415,24561,4008,16418,23830]),(770072,[20790,16909,23207,16186,20683,8930,16131,13343,19503,17485,31087,18298,6261,14595,20264,19851,19919,19553,21007,22515,8396,19533,21124,18193,23864,28890,20204,32207,15247,21167,19071,23460,9255,21702,27022,29511,22992,14190,15910,11617]),(725276,[26690,20193,18815,22121,19707,20591,15788,14603,17688,10735,17300,25749,20825,26992,22078,15870,16387,13676,5278,26965,20647,15161,19460,17048,20429,14737,20791,22216,22877,19260,16654,5525,2176,20095,8900,18830,21773,19696,23961,16989]),(795468,[25733,9435,17722,11270,32836,17378,12635,20391,20038,23196,11109,21745,23404,15451,14466,21544,25115,25385,16332,23907,25602,22667,21456,27468,21527,12661,23418,14113,12893,7797,26731,18388,16980,20588,31362,24676,17911,20055,15409,24674]),(753200,[9809,10302,20688,20416,9438,10908,20939,21126,23416,21687,24426,21366,14774,12144,21153,10074,23907,12968,16329,10435,26991,15586,28920,21712,16488,21019,26339,17192,28108,14762,16298,16573,17867,23714,17196,15641,20446,35770,13662,22611]),(774529,[28383,20244,5674,14541,18427,26723,14058,16889,16452,15798,24868,20731,19658,20617,16200,19507,10481,20063,31916,14155,23180,14508,17159,24382,13132,20148,12727,24648,23100,21667,25197,25921,16461,16297,20587,7221,25969,26441,23324,17075]),(802957,[19886,20450,18979,21516,20749,13023,29699,26871,16070,18752,18868,6883,26356,27148,11229,18718,16398,22079,19442,26286,25773,9774,27091,23719,12405,22573,19257,14525,21079,23792,26241,21600,21902,28485,17488,24079,22782,12079,14678,14233]),(745148,[9768,14977,19061,18053,18371,17553,16445,15307,20599,26088,934,8118,22629,21080,20638,9209,14955,16804,21591,17903,24936,23927,13361,12767,25225,29681,17270,21784,15724,25622,17832,22475,13365,22475,21927,17099,20841,16824,25816,26114]),(772647,[6869,11758,16725,26299,8139,11924,22053,22859,26962,23290,23654,27615,16054,7961,28743,17516,17797,21956,14488,10114,24701,19235,23093,30323,20559,17484,22351,14974,22026,23635,17728,25482,18038,22843,14558,13929,21536,23218,14146,20012]),(730477,[15599,16889,25561,10767,28974,25293,22078,18372,15348,19767,20463,17857,23496,16716,21634,16695,9862,9802,18420,17984,12130,12829,19998,29378,22921,17847,14037,21634,16810,25662,3845,18276,27929,11645,13224,25203,13127,22555,13526,16324]),(717091,[8078,20031,15674,19127,24508,23146,26051,15297,24284,13186,1831,11506,6971,22027,20825,4530,15295,21700,15868,17347,21027,28588,12150,14635,19168,26126,19836,24348,23685,19823,19427,22732,19409,12795,18980,13173,15189,13057,22737,22924])]
private def n2_1 : LNR := [(795803,[20704,21173,19477,22732,21095,20089,20568,17284,18223,21811,18221,18966,23031,15317,22467,16069,17811,22532,21776,22052,20213,18621,19708,16905,16492,25674,21801,18503,18881,16831,14582,18997,22494,20315,20702,23212,22024,20318,19329,18803]),(781232,[18600,21860,22985,13272,8071,27403,20646,13412,23951,15019,24347,20054,20971,18085,20780,15706,24990,30854,24273,26442,12981,26752,28530,13186,27146,19798,11823,10310,15278,27567,23021,15276,19056,23106,19670,15322,8697,20400,13233,18359]),(783856,[23416,12609,27613,12869,28772,17767,9756,24722,25725,22776,11585,25997,19499,19578,14723,18942,18142,22735,19936,25591,23149,26729,16300,28520,20875,10952,20899,14732,12374,10761,19854,18960,14803,18120,25717,21816,25275,17159,10227,23881]),(779154,[6995,16656,15318,26835,27739,17339,16314,17910,11565,17545,23108,22144,18841,25581,14256,31307,24007,17738,23087,22811,19571,26627,31822,12676,18304,14020,17521,23514,22623,19587,8937,15783,23026,17630,22936,10057,23892,15520,19031,18981]),(807490,[18637,22229,24555,16692,22673,8091,18426,16992,17443,19818,29653,24331,7359,26838,21880,18577,20972,17674,21675,22154,11343,15599,24617,16911,24386,26593,26088,28810,16927,16493,28001,28269,9992,14367,25835,27567,19736,19331,17420,12536]),(753135,[15084,26574,24255,17239,10437,16489,19052,28548,13285,15361,14154,19429,17305,9165,18650,24827,15485,17507,17732,19725,20447,28239,19595,14423,22332,18448,23206,28379,15331,3833,27842,22186,28770,16762,9817,14268,14476,21676,26001,16801]),(707930,[16503,11028,19474,11504,25657,32236,20206,21010,16968,25794,18678,23828,16466,20215,22928,20225,7202,6892,15293,17229,10607,6751,21685,20538,19924,18215,12638,19654,13213,21354,11222,23323,28700,12536,13084,16781,18623,20920,14200,14626]),(783002,[11015,15428,20263,25434,13161,9638,10849,22160,25373,21549,23580,27130,13957,11081,26860,16623,26639,19556,12338,11407,27933,13356,27309,30809,14275,17742,17716,15783,20795,28159,21205,17232,23734,24641,11477,22712,23361,23482,18461,18779]),(793082,[25800,21510,8604,7732,18965,21994,6280,12807,13149,17024,27558,15606,21621,21031,15329,22446,14580,22995,29160,16510,28583,18933,12619,25721,19179,16728,15233,22658,23531,24074,17273,27535,22710,27791,15665,16640,23066,25483,25415,23544]),(780413,[20458,19521,18127,19232,16831,11491,38366,28114,14639,17603,13318,14946,17580,26575,16401,29576,15026,18878,25161,23940,22741,10977,16014,26625,12771,21480,14446,16639,15163,21728,23716,16273,19192,32333,17898,20821,15986,15305,17090,17432]),(794399,[24500,25574,16465,12208,20736,20670,15255,17283,21437,8544,29594,14498,28356,18202,11431,17077,18452,20820,33286,12599,27679,18914,13810,30094,19091,21369,12049,23338,19747,24169,16612,21714,19974,13729,18717,12474,21551,24183,25859,22339]),(740533,[11205,13345,11728,20547,13133,17309,16941,19140,29190,17251,20000,18054,5764,16311,24519,12235,27211,24694,10977,12626,26135,15728,21122,31140,14915,22454,26882,17527,26692,15936,19727,14500,25150,19222,12416,17357,18528,22694,11639,18589]),(700513,[25291,14214,22279,15249,23990,26521,22405,21137,19822,27014,27052,15022,17698,18189,17951,17116,9334,11046,8342,11600,19138,7985,20931,16734,19552,21585,7596,18464,12007,22115,10590,16852,24421,13691,20576,11691,15565,17165,17201,15382])]
private def n2_2 : LNR := [(768954,[17751,19449,22753,16593,19724,18743,22746,17338,15929,19040,19405,20608,23986,20650,22914,18516,22264,20779,19094,17757,16923,16192,17820,21763,18563,22338,20403,14841,16537,14530,16670,21729,19763,19001,18768,20060,20708,16808,24072,15426]),(733257,[14267,26027,19041,17385,12590,24415,15810,24875,10185,22376,17708,14579,20432,13188,22102,30878,9951,20697,20461,24036,26624,24856,21611,11071,17089,16026,21870,26276,17167,4914,25670,14363,19695,7730,8971,17343,14945,21913,22263,11857]),(758405,[28179,11902,23490,19024,23181,19085,10789,19582,18799,19681,12683,28456,19460,20882,17379,16708,14857,20003,20679,22291,24875,21702,18913,28758,22438,10123,22275,14526,10930,5935,23303,17806,14218,19107,33523,15413,13566,18967,10993,23924]),(818732,[12707,12260,16640,29195,26742,22897,12240,24071,12685,21144,19451,23271,18598,25236,15547,26172,35611,14163,20875,20767,15918,29405,26304,16996,14824,13743,20053,25892,20164,19906,13020,22020,28417,23858,17587,17158,20392,14666,24555,23582]),(724401,[29937,15830,14910,19815,14809,20162,21231,19205,19546,9354,18565,22175,22422,20858,23930,10846,20493,12658,6170,27682,14970,21496,15901,14594,20542,11636,17340,26205,26019,14778,10663,12534,5232,22895,10746,21837,27579,18865,20158,19813]),(748437,[10311,16452,23900,31697,18707,17942,15446,18541,18399,22040,4863,14483,19243,19797,21343,6745,10138,12256,23243,13331,25879,22014,13458,13662,21917,23730,7705,16557,22403,25158,22193,21957,14985,25433,27133,23638,18954,15077,28373,19334]),(728996,[17944,17222,27233,8421,33719,22727,17143,20704,15935,24327,20931,12609,18995,16311,20998,16865,6744,9827,10907,20880,19962,12164,21218,17107,22313,17899,17100,19527,11513,30156,10999,21152,28159,20450,14672,9126,13988,20689,16776,23584]),(767310,[9085,8873,15511,20834,11712,11465,23126,22958,25725,25265,28970,20830,14689,10888,25727,15263,26533,17064,23283,13942,30211,16312,20802,28552,16785,20215,23856,17847,21351,19866,20803,13524,16837,22727,9503,17034,18917,23221,15190,22014]),(798471,[23140,26750,9744,8738,21704,18515,13039,19016,21424,4229,25199,16968,27497,19036,14936,21427,16859,22055,27573,10240,24822,20868,16711,23588,11598,21894,14102,25518,22887,20339,18170,26966,17484,18341,22785,18959,27806,31105,22317,24122]),(733981,[19036,22758,10015,18412,22246,14410,34043,23792,22720,8854,9908,8910,8915,29417,13414,22303,16003,23933,15974,21645,16918,14442,19744,27747,13943,23279,18648,18659,24248,15614,25691,20020,24396,19613,15071,16341,11206,5282,13519,22892]),(741595,[27887,20546,9332,10578,18569,17059,13810,15147,20480,14107,26826,27518,22993,17695,11279,22036,11513,27504,27731,2236,26522,17180,18384,16831,12801,18413,9131,23734,18888,23458,15098,26247,19648,18189,17921,17170,21194,17906,21031,17003]),(779309,[11916,9796,20459,22742,10969,8647,19640,17358,24611,25250,28334,18593,16567,22020,25355,13589,23889,13158,18543,12714,29679,14991,20692,26283,20377,21390,25024,14256,25082,18447,21284,12980,24872,17866,13577,19827,20803,29495,12491,25743])]
private def n2_3 : LNR := [(778381,[19565,24123,17999,19979,19612,19086,18521,17234,19342,22134,16702,19481,21733,16801,16892,19544,21306,19932,19137,23093,18551,15130,17910,18970,21695,25900,19417,17188,22549,16635,13707,16496,22604,19475,20202,18899,19663,22795,17197,21182]),(795731,[22089,23954,20719,15037,19705,26927,17223,18088,21927,22283,20885,18438,20303,20407,31916,19786,22399,22897,24901,14517,7011,24054,26993,12610,19728,18616,8596,11125,23918,21658,31514,15024,18855,25566,18318,16797,11769,19571,13407,26200]),(703803,[21129,22585,23650,23767,16757,12876,17022,16600,23078,14920,12630,10044,15897,12062,18128,25584,28439,8302,18521,20086,18634,11601,10463,13389,11410,7478,19544,12512,18872,26551,23851,22927,17555,13590,23717,15707,24973,21104,15373,12475]),(747603,[17847,22119,16443,16352,15605,18055,24132,17091,25401,21469,26815,19110,18966,18142,24765,13749,16934,26552,30314,23635,10549,25565,23484,11213,18247,11257,5763,5233,20621,18137,22760,15561,18692,26409,20970,13970,11230,18902,15775,19769]),(789369,[7977,21639,14306,27030,24053,23602,19245,18539,10710,21169,21829,21159,18072,22165,16049,27245,33836,19897,22375,14371,15149,21182,25615,22807,18225,12208,16991,24954,17773,15742,11310,21838,19983,20353,23463,12037,25047,6861,28416,24147]),(798874,[21839,23415,22518,22713,20279,7739,19314,14390,19948,21494,25415,17916,14339,20327,17871,20217,16600,16397,21483,20465,5891,24418,18185,26362,32113,22732,23175,33988,19884,22516,22912,22865,14347,21361,20793,25204,14362,18769,14453,9865]),(736856,[24324,21945,11898,21101,23018,19700,22776,13804,24387,5629,12722,18632,8147,28109,27766,12995,16957,22232,7093,25065,19517,17772,20630,17981,18345,17566,21236,22096,24315,14395,15255,16441,9332,19028,8546,18943,17532,17148,25291,27187]),(741147,[18818,24193,20747,15628,9577,20038,20392,23392,16582,22692,20798,16921,19342,7699,17333,28476,9684,19048,8344,22408,19545,31735,15892,14806,13596,19413,18848,27484,18908,8577,24260,18014,25276,12630,14967,18625,16796,16648,24870,18145]),(779550,[10487,10580,15680,20706,7036,10627,19235,20630,22727,26548,30008,21069,15239,17520,26638,14999,27439,21975,16157,12602,30424,17175,21844,28086,17530,19884,26281,16953,21796,22218,21072,15146,21932,19376,11820,20804,19309,24006,13789,22203]),(810168,[21985,22620,12616,9947,23441,22254,20788,16358,26520,12422,25898,27361,26849,16304,6856,19225,19832,19984,29477,11750,29510,17149,19801,20107,14099,21500,17998,27217,17421,24873,24441,20739,18005,19367,17494,15958,16021,27385,28886,19710]),(823315,[18544,16574,22413,20208,19350,18404,31672,30621,10903,12640,18026,11905,29513,27007,13106,22775,14406,23710,16838,20709,20882,15459,23375,23965,12740,26235,21710,15328,25864,25947,26974,22085,21605,29079,17958,26417,23246,13332,13054,18736])]
private def n2_4 : LNR := [(790195,[18218,21756,18531,20253,20160,20916,21162,18146,18707,22430,15948,25614,21592,16901,20004,18490,22164,21237,16893,22592,17647,16437,15606,18683,19205,23402,19570,18181,19998,17764,18762,20474,22856,23827,20833,17643,22559,21209,19279,14546]),(750417,[20122,22201,26347,9925,14227,25475,14679,10344,20430,19595,19176,11803,21157,23521,21483,14681,27730,24279,23375,16839,7742,27095,23631,13919,22569,20041,10305,12990,19676,23292,26900,13727,20447,26890,12897,10501,13839,21180,12984,22403]),(705335,[19430,25721,15776,19237,15910,13676,16367,14896,24423,13673,13356,10023,18845,11014,17308,27820,29258,7732,15430,21725,17439,10971,11143,15734,13364,12952,25591,8734,21872,27664,19284,21941,17100,10524,25601,18818,13691,22815,17308,21169]),(801152,[25198,13186,24187,18410,23605,21638,15513,26182,24995,24510,11092,18976,21906,19599,8528,20059,21850,22040,19192,22576,21421,28625,15143,37206,25955,8915,18555,19257,12845,12749,23671,15330,14454,19541,29213,21434,18804,22638,11980,20174]),(774020,[10142,14506,11238,29326,26569,19989,24229,16979,18221,10920,17117,19237,8157,29171,17022,21108,27089,17638,26940,18728,18199,27521,27954,19388,13908,18571,21542,23799,20242,17533,11591,18681,26747,16806,21558,8355,20280,10083,20486,26450]),(788982,[20325,21855,22188,16406,17381,11216,17957,17084,21250,28172,30690,21616,11636,21404,16230,22180,20129,18243,15188,19006,10339,16109,21806,15982,23032,26527,21122,30371,16755,18849,26592,29332,8204,16007,27002,22445,18291,10786,21749,17526]),(763915,[27977,20453,15685,26094,21600,15811,21902,13600,16250,13835,19485,21339,25277,24414,23464,8595,21101,19316,8543,26993,16918,16378,17766,18971,24557,9397,18072,26179,22643,15440,18017,13942,12680,16807,6212,25066,19199,21709,26059,26169]),(729713,[16961,20998,25037,9219,30505,24374,22618,24822,19122,24607,22743,23088,18080,22652,18489,14443,5335,10022,12425,17270,17754,10256,22374,17313,17696,16035,20053,19203,8917,30996,10710,16305,27925,14653,16966,14819,13479,18189,14384,18876]),(784864,[11323,10794,18715,24674,13284,20992,16311,19027,26008,21841,33159,16562,20329,15373,25791,13176,19538,15722,15809,10924,31944,16957,20594,26518,16294,21863,29097,16964,27735,15500,20176,14719,20999,24583,15714,21783,22602,21552,10035,19883]),(790961,[27309,22171,7090,12567,14759,24067,15555,19574,17379,12795,25708,22638,19238,21952,13838,16121,10882,24913,34189,14440,25176,14848,17006,20418,15644,13662,16493,25231,20994,23190,21586,28821,21821,16632,20812,15280,26783,27658,25592,16129])]
private def n2_5 : LNR := [(783162,[19066,21693,22364,18687,19093,18469,27112,20606,17463,22669,18960,19749,18014,17952,17964,19551,21137,22819,19011,22125,17734,17653,17751,19510,18270,22600,18806,17041,22961,17055,13343,18369,18356,19395,21406,14701,21153,20440,22412,19702]),(732260,[20094,20426,26718,27417,18925,19776,17095,15042,25847,11155,12836,18793,16304,9573,19839,33846,16720,13692,21397,12349,10963,11282,9351,16552,15393,10011,23564,13372,27546,25441,24237,23214,17001,12132,21317,15704,21968,17541,16167,21660]),(725450,[11309,24326,15284,12911,16774,20656,16283,23011,21147,12779,12405,14647,7038,13511,20502,21945,13795,27668,18661,20089,26992,27034,19945,21512,16308,25239,21050,27228,21381,10753,25439,15478,29731,9176,7733,17105,14285,9471,21790,13059]),(763549,[26439,13714,21103,12353,25313,13077,15622,14824,23720,29833,15560,23256,20838,18445,9789,19513,17937,22496,10631,21063,27473,27622,20869,27083,16133,12003,16853,15136,14495,10068,24129,14270,16573,14213,34546,24115,19092,14756,14054,24540]),(820582,[18769,14978,14795,35213,25712,19739,18306,15780,14031,16772,23087,23953,21860,23300,12848,21448,27583,16594,26525,21438,14096,25766,24279,13406,16204,16801,24802,30319,17582,17459,14293,17456,33275,16988,19996,17808,21864,17869,18936,28652]),(808376,[18675,29110,16521,20002,26483,13837,15796,18428,19623,23779,32560,14443,13172,16398,19555,22190,20565,24477,16945,15926,8955,15502,22247,21778,30170,21265,26584,26657,17169,21931,22473,26053,10504,23949,24790,26718,14028,11047,22632,15439]),(734438,[9564,14725,19091,25532,15542,23690,19665,17114,14537,20746,12308,16818,20059,18483,15782,4370,11862,11477,23522,14311,26383,23642,11392,10662,22898,29450,14634,11064,22631,24173,21425,20807,13890,18808,28678,29303,15525,12591,26275,21009]),(714897,[22088,13053,15469,10286,23869,29437,20033,21687,13636,28517,20184,17626,16155,20466,22829,13725,13429,6661,14491,20516,14499,9253,22174,19494,23929,19278,16749,17253,9836,24595,11400,22883,31306,11048,14799,15152,16275,21160,15665,13992]),(788867,[10712,13194,16370,25425,6512,18840,20860,16615,26888,26384,24766,18568,17603,15462,26240,11005,18956,18917,15111,7401,27048,21101,24046,26987,20253,17345,31165,17727,20993,17470,14388,21431,21250,30738,16552,19235,21449,31964,12444,19452])]
private def n2_6 : LNR := [(782023,[21018,25071,20833,21525,20634,17706,16037,17501,18653,23079,16584,17233,21691,23392,18072,19716,19076,24249,17391,18716,18469,20177,16822,18770,21986,22265,20557,15243,18208,19855,16180,17918,20413,20108,16763,15704,24052,20851,20681,18824]),(806613,[22962,21126,27716,20582,27347,9392,20067,11939,15903,23041,29577,19097,11723,21586,10181,17117,21978,19329,20081,23971,10433,14819,23907,18164,23694,26913,21823,29613,21726,19373,30589,25346,14855,16818,18663,25959,16131,18753,17939,16380]),(750034,[25469,20517,13993,22704,17852,26215,22699,19923,19777,10610,21768,19881,22077,16676,20738,10517,19269,20670,3008,24029,13954,12862,20899,18061,23715,14130,19650,22443,22857,14193,13393,21530,7343,23284,14421,21916,18888,13105,30236,24762]),(740687,[20779,26772,20179,18670,10360,20818,17467,22551,14864,25470,15638,12621,23110,11432,22647,24674,13561,13305,17146,22664,21579,30777,16576,22230,20269,16069,17852,29651,18067,11201,23035,13936,24720,10475,10750,21697,10241,15735,23297,7802]),(749437,[20972,13105,16697,13490,22715,22708,12320,20602,28207,15919,7655,24780,7616,22854,14806,12553,18963,26924,15043,21078,25649,23440,20262,34943,19255,16777,21994,15193,19978,8818,23576,16181,23089,16656,25763,17253,16952,14765,8457,21429]),(808369,[27695,25246,10159,9635,22020,20864,20369,17236,20802,8559,26459,21726,23742,20130,14308,18892,20077,25520,29654,5405,29742,20132,16734,22176,15454,16886,12258,25786,23481,22051,17107,28672,18218,17680,22087,21677,25097,27216,23055,14362]),(774363,[21515,15165,20287,17014,13017,14377,31683,33710,9627,14254,17202,15232,19013,29593,17001,28473,15290,21221,17795,20994,21910,12778,14084,23110,14462,24057,16500,14512,16892,24773,22735,15963,19274,29105,22396,21753,15730,15777,16642,19447]),(748937,[6409,12589,21920,16807,18932,22635,25327,18253,21565,24552,2003,20365,20171,17993,18379,9581,16137,18527,24213,15106,25425,21767,13501,6989,20700,29087,17816,23338,19521,26217,15607,18994,11265,17639,23234,24833,16325,17319,25525,22371])]
private def n2_7 : LNR := [(758492,[20623,17835,17000,21147,17441,14718,16307,18142,20144,18825,17086,19267,23322,21784,17032,22154,17586,24158,16438,17009,14930,18860,17471,15430,23481,22583,20580,19290,17968,18536,14729,16779,22434,21458,18639,18506,20883,21197,18803,17917]),(793041,[14710,22513,14423,13517,15002,24533,22321,21664,30298,24108,23250,25904,21311,19157,26613,17851,24515,24682,25734,24943,13567,23248,21011,6570,21553,15320,11601,14595,18671,24926,28238,13245,19679,23190,21305,16720,6368,22050,13791,20344]),(719707,[21958,19538,25267,25321,15020,20874,20661,11950,17268,10998,19509,14096,20010,10354,16229,25538,23375,15482,16179,15120,17148,17458,7067,14249,14898,9909,27058,7516,26737,28979,21392,24977,19872,11226,25720,18706,19466,16409,12686,13487]),(711086,[29854,21899,17434,19740,13455,16278,15861,13390,21210,19818,17574,9312,18180,20791,19636,19559,28998,10797,20837,21226,18404,15881,10851,12699,14765,9735,29100,7282,21201,24995,18503,26173,20519,7234,19542,16075,17879,14991,19325,10083]),(829931,[12259,15944,16394,27741,26360,29975,18817,14762,13262,20732,22308,21711,18563,21022,17488,28702,34259,13515,20156,15981,19352,30036,27414,17021,15221,18042,23930,23919,16715,17035,14153,19659,28194,27733,23086,19193,19527,10456,24034,25260]),(805285,[19275,24320,20905,21204,22192,11610,17233,16397,15730,23209,29458,20400,6127,23298,20639,19077,16131,20726,19375,22366,6990,20717,21187,22592,22325,28281,28560,27159,12497,20570,27381,30929,8181,16951,21940,24293,19029,21033,15587,19411]),(784284,[27225,28706,18347,22585,20713,22824,21401,21248,23212,12208,18126,26176,15271,20319,25642,14014,15703,15309,8058,28802,20218,16091,19497,17916,20423,12161,24982,23990,21236,22673,12962,6177,5582,21942,13293,23734,27558,19522,25582,22856])]
private def n2_8 : LNR := [(772742,[21999,22870,21217,23259,21897,18454,15830,20580,19417,19719,19995,20233,21714,21313,16008,20170,20711,21190,19527,16117,19065,15731,15290,17175,22452,24500,20237,15190,20685,15697,18413,13954,21131,18312,16949,17854,18788,20485,18848,19766]),(789902,[11465,24113,20628,4835,14553,23373,20271,22014,27103,16459,23675,20726,25692,27192,26591,14794,26861,23756,23077,21476,6805,23487,24597,11603,22792,12364,12644,13459,24227,18565,26321,17086,24711,22646,19957,16416,15409,22977,15472,19710]),(727128,[22930,19250,26631,24306,16744,22728,21235,12600,20273,16157,14405,11645,18797,17815,20986,22272,24868,19547,18552,13458,18757,15437,4652,14367,10633,5819,26917,14412,21941,26780,20197,28433,18548,13261,19980,21648,20113,16960,12536,10538]),(749694,[27277,13805,19490,17075,22893,18802,11832,19937,16616,21393,9495,26076,17683,22063,14600,12783,16215,22093,21235,24659,23461,21143,21369,28967,20383,8063,22894,13041,7663,6344,22727,19915,14095,17760,32415,20776,14599,23315,11482,23260]),(820807,[15728,19959,16071,29850,19478,25638,19757,19558,14586,21248,22963,20160,17017,24649,16505,25243,26876,14331,28040,19422,18148,26163,29765,15324,13620,15450,25032,25789,16813,20543,7157,12663,25801,21526,29282,16390,24082,12032,22066,26082]),(769947,[21021,20014,23043,18789,20575,11408,17949,13003,12934,19453,34041,18722,5423,16311,14059,20150,21045,19031,22904,22486,10514,24500,20775,18846,29471,29895,20752,27455,17218,21596,21381,23196,4624,17921,21640,24125,21888,16715,11874,13200])]
private def n2_9 : LNR := [(757204,[17258,20446,18644,20640,23373,18264,21514,17006,18082,23331,16624,22841,21469,19250,19454,21166,20780,23493,18575,16525,18025,16754,13430,17960,18469,20907,17245,17668,18653,14733,16213,17335,18256,23239,19145,16512,19404,19255,20914,14352]),(792706,[16245,20233,23277,14092,11393,23016,19799,19871,21575,16440,21248,20902,25519,27409,32714,18937,21731,27167,19649,16562,8012,27281,22372,15732,17508,21592,10732,14652,20403,25447,28705,9171,20679,19643,25113,15995,12545,24266,12003,23076]),(770039,[17370,32196,24759,16970,10761,20855,18081,27065,11535,22917,17980,13190,14875,11507,23590,29782,11436,23012,18029,24642,29687,27724,21653,12563,16900,15988,21775,23790,14306,7093,24292,12322,23330,11573,14156,17010,19920,20411,27535,17459]),(802828,[25062,12356,20146,15555,22161,22213,17733,15115,27394,19971,12742,27283,22531,16536,10873,22562,18043,22121,13280,26736,27560,27743,22168,26157,29052,16231,20287,11738,11473,11558,22484,23107,18786,19107,30608,19904,20995,17878,11274,24305]),(775359,[15208,18144,13810,32843,20047,22732,14274,23292,13938,16278,20140,27455,16617,25049,12520,23679,30686,11822,29683,17359,13880,22013,28193,15334,18779,17071,21638,20747,18309,15797,11554,17826,24799,18009,17848,13996,22607,6157,17217,28009])]
private def n2_10 : LNR := [(769226,[17674,20233,20013,20299,20982,18929,20132,17973,19835,19150,17887,27361,22182,17128,15204,20430,17852,20724,20067,20765,16795,14818,16206,15943,20669,24084,20259,16607,23930,18692,15920,17045,20377,17501,21359,18465,18720,19096,20219,17701]),(766913,[31780,17903,19876,20461,12458,25090,25835,16888,21278,7137,17731,23755,21951,22886,23962,12605,22217,11051,4652,25478,20362,19855,17669,16199,26103,14167,17920,27845,22383,16897,13575,10361,8116,24507,14151,22051,25633,21646,21622,20857]),(752511,[19826,23563,24287,18011,12027,18337,20383,28665,7161,16885,16362,18452,16110,8116,20777,23516,15840,18518,21541,18620,22665,29333,20352,13226,23282,17769,23784,24333,21083,3535,25932,19071,27496,14685,10724,17809,13393,18063,25611,13368]),(775712,[23926,11397,22724,11947,30665,20154,11653,22591,21278,23394,11463,22533,17408,16807,7523,21695,25495,27752,14294,20277,25332,21965,24432,24942,23450,10360,17790,9152,12662,7647,24731,21440,13787,18790,27974,26070,17762,21990,17330,23130])]
private def n2_11 : LNR := [(783891,[22826,20868,15396,23189,18057,20440,17821,21878,21579,24324,15450,18215,21051,17457,17099,20815,20054,19025,20462,21236,14792,17719,20724,19154,17146,24309,17722,19672,18646,20474,16604,19498,19759,18277,16796,23299,19430,24594,17930,20104]),(760758,[20345,16266,23930,9425,18545,19259,15224,19369,25667,17046,26237,19577,21495,21471,30090,13367,18722,25601,30097,25846,5415,22914,22715,6806,12972,17217,10293,15313,20861,17580,27035,15168,20557,27327,13981,16378,20956,16237,13692,19762]),(690272,[16524,9013,23289,23426,18316,15881,12160,11676,20226,12593,12235,15111,23417,19943,18812,31641,20349,14659,18931,20070,12250,14283,10274,14536,14632,6412,26326,13349,24948,24571,20735,25575,16009,11142,13877,15538,14192,22799,20784,9768])]
private def n2_12 : LNR := [(762942,[15802,23772,20187,23914,19376,17737,15945,20404,18125,21196,18883,19372,23576,18792,17908,18775,19983,23379,17982,21722,19172,16325,18120,18861,19302,22656,16455,16596,16652,17615,16693,16843,17979,17792,19720,15260,22370,23504,19484,14713]),(796436,[17297,23636,26175,13324,16038,24260,18222,11745,26236,15684,22613,17447,23059,22401,34944,17280,23714,22280,27965,23414,11797,17768,28427,15104,18015,15426,4636,12539,21452,18034,29788,16884,22369,23786,23377,22843,13275,16712,18521,17949])]
private def n2_13 : LNR := [(773270,[21670,19496,14517,20666,20941,16747,16617,16924,15728,20378,17951,18933,23595,17834,24396,18230,20683,19614,18539,21599,17173,19544,15253,23290,18063,24881,20661,16890,15106,18586,17145,19281,21640,19231,22079,19959,19669,18934,22148,18679])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 16384 40 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 268435456 19183 14719499560 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 268435456 19183 14719499560 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 268435456 19183 14719499560 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,4,5,6,7,9,10,11,12,13,15,16]
private def cSh3 : List (List Nat) := [[11,0,1,0,2,3,4,6,7,8,9,10,7,11],[0,11,0,1,6,2,3,5,11,7,8,9,8,7],[1,0,11,1,5,6,2,4,10,11,7,8,9,8],[0,1,1,11,3,4,5,2,8,9,10,11,11,10],[2,6,5,3,11,0,1,0,2,3,4,5,7,8],[3,2,6,4,0,11,0,1,6,2,3,4,11,7],[4,3,2,5,1,0,11,1,5,6,2,3,10,11],[6,5,4,2,0,1,1,11,3,4,5,6,8,9],[7,11,10,8,2,6,5,3,11,0,1,1,2,3],[8,7,11,9,3,2,6,4,0,11,0,1,6,2],[9,8,7,10,4,3,2,5,1,0,11,0,5,6],[10,9,8,11,5,4,3,6,1,1,0,11,4,5],[7,8,9,11,7,11,10,8,2,6,5,4,11,0],[11,7,8,10,8,7,11,9,3,2,6,5,0,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(3,10,11,20000),(3,10,11,20000),(2,8,10,20000),(2,8,10,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,13,20000),(7,10,13,20000),(2,8,10,20000),(2,8,10,20000),(5,8,13,20000),(2,10,12,20000),(2,10,12,20000),(5,8,13,20000),(7,10,13,20000),(2,10,12,20000),(2,10,12,20000),(7,10,13,20000),(3,10,11,20000),(3,10,11,20000),(6,11,12,20000),(6,11,12,20000)],[(3,9,11,20000),(3,9,11,20000),(6,8,13,20000),(6,8,13,20000),(7,11,13,20000),(7,11,13,20000),(3,9,11,20000),(3,9,11,20000),(7,11,13,20000),(7,11,13,20000),(6,8,13,20000),(6,8,13,20000)],[(6,8,12,20000),(6,8,12,20000),(7,11,12,20000),(7,11,12,20000),(4,10,12,20000),(4,10,12,20000),(5,9,12,20000),(5,9,12,20000),(4,10,12,20000),(4,10,12,20000),(7,11,12,20000),(3,8,13,20000),(3,8,13,20000),(7,11,12,20000),(3,9,12,20000),(3,9,12,20000),(6,8,12,20000),(3,8,13,20000),(3,8,13,20000),(6,8,12,20000),(5,9,12,20000),(3,9,12,20000),(3,9,12,20000),(5,9,12,20000)],[(7,9,13,20000),(7,9,13,20000),(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,11,13,20000),(6,11,13,20000),(6,10,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,10,12,20000),(3,10,13,20000),(3,10,13,20000),(6,10,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(27060,[1089,1129,898,1243,1040,1220,1378,861,1145,1018,1000,1084,1130,915,1007,803,1030,875,1158,1257,1155,937,921,923,823,1021]),(26107,[1355,812,773,526,602,1062,681,752,1251,825,1541,1012,911,1173,848,1364,1573,1309,1189,1456,617,571,920,1056,834,1094]),(27689,[1596,1510,1397,838,838,1314,702,974,1419,922,272,1370,1361,1336,949,888,761,1382,1008,888,935,1202,561,1153,1333,780]),(26524,[1192,607,733,507,745,870,953,1041,1032,567,1721,1638,954,1298,781,1395,1490,1062,922,1542,841,902,1016,1051,899,765]),(25696,[371,1673,1055,882,1195,785,1033,1181,952,885,1435,682,673,666,921,456,1151,1161,1156,965,873,806,772,1377,1660,930]),(29232,[1081,1052,930,1253,950,1306,800,1687,1217,1174,1348,755,417,1404,775,1004,892,1099,1423,1390,1306,1809,790,800,1032,1538]),(27666,[927,1078,781,902,1408,1076,934,1135,1162,1689,1043,1255,1218,1082,1360,1219,811,997,541,1221,853,674,1205,0,1578,1517]),(26203,[802,705,1810,655,1279,707,1155,1157,1045,600,922,619,1328,652,1182,858,856,1641,1017,1160,1259,1304,1430,644,483,933]),(28889,[770,858,580,959,1380,1028,1022,1036,762,765,397,1019,1162,1707,1447,830,1531,1000,1264,1146,1547,996,1455,1532,1261,1435]),(28606,[1038,734,792,1524,455,790,1227,1289,1051,1468,1159,786,1637,880,598,1064,1026,1276,811,1252,1292,1209,1529,1403,1560,756]),(27549,[1381,1595,898,850,655,611,1367,923,363,1415,1261,1231,1255,1069,1053,1481,689,1120,870,576,1344,992,823,1382,624,1721]),(27960,[939,698,1468,1339,1718,1412,704,930,1125,1499,1236,1277,1005,1122,853,1081,707,805,632,1097,676,896,1093,1903,469,1276]),(30161,[733,1045,827,766,1548,1042,1262,795,1231,953,434,1225,869,1554,1333,1008,1574,1229,1293,1090,1580,1153,1555,1484,1219,1359]),(28607,[909,1461,1349,1452,746,1545,1222,1297,1146,455,1086,765,988,1075,1352,1854,1142,646,898,869,981,970,1492,990,1125,792])]
private def n3_1 : LNR := [(27287,[1008,1170,1030,1101,1183,1301,1350,777,1110,1055,920,960,1193,950,861,973,1039,996,1373,1110,1041,985,1030,866,918,987]),(26791,[1243,853,911,321,892,1015,949,987,1420,809,1638,1041,865,1433,716,1273,1574,1268,1013,1402,1021,514,1040,962,913,718]),(26349,[1361,1443,899,1292,587,1239,658,1101,1049,840,404,1572,1326,1131,1064,811,888,1503,695,1254,895,1166,343,997,1050,781]),(25495,[1055,613,1509,852,1218,724,1003,1355,655,743,799,678,1128,348,1122,919,1166,1500,814,1140,1112,1363,1365,765,487,1062]),(25196,[263,1425,1291,790,1062,863,904,1091,729,803,1344,1025,743,672,1145,507,915,1114,1306,936,613,835,908,1411,1539,962]),(29580,[1110,1173,1156,1088,1001,941,893,1608,1275,1156,1221,858,506,1355,869,1095,813,790,1712,1552,1200,1872,873,908,1068,1487]),(28492,[1529,621,749,1147,1400,957,1144,1049,1031,1236,1605,1062,1251,818,1825,1000,1018,840,1372,628,1379,1314,701,1155,1187,474]),(28129,[1237,1384,1172,1244,630,1801,1103,1055,1111,667,1186,909,735,782,1465,1516,827,566,606,1093,1304,968,1577,1176,1127,888]),(29645,[995,770,678,811,1021,1372,1420,1006,983,1047,484,1134,836,1478,1602,825,1334,1363,1149,1139,1430,940,1267,1573,1237,1751]),(28959,[1049,740,1328,1507,338,887,1270,825,1467,1526,1123,760,1439,1319,721,765,1102,1310,896,1013,792,1256,1486,1330,1648,1062]),(27483,[1019,1826,983,962,707,560,1294,874,881,1205,1354,1197,1353,1465,1033,1241,1119,1003,812,251,1156,1110,1152,991,464,1471]),(27881,[667,521,1082,1750,447,712,1204,906,1075,1210,1354,994,1522,1336,732,828,851,1114,956,1332,1372,1119,1441,1181,1451,724]),(28951,[531,661,692,827,1190,1309,1125,1006,972,990,407,1328,1036,1180,1353,1126,1730,1142,1095,1014,1735,1213,1076,1537,1159,1517])]
private def n3_2 : LNR := [(26816,[960,1075,936,1244,1208,1100,1370,752,1000,1014,909,1058,950,1122,875,1074,1126,1012,1087,1215,891,1205,888,817,937,991]),(27934,[1524,1594,1201,1106,587,1258,619,1032,1323,775,388,1323,1574,867,1062,820,1068,1146,1048,1417,964,1182,445,1270,1215,1126]),(28342,[1486,789,611,1195,1387,1063,1120,1051,1296,1205,1511,811,1315,755,1767,1180,1049,1089,1354,543,994,1357,637,1179,997,601]),(25080,[1021,521,1510,736,1190,554,1176,1384,1020,563,730,730,1159,436,1111,940,1002,1373,814,1085,1333,1185,1106,739,461,1201]),(23804,[523,1346,923,754,1125,934,1025,1049,670,882,1288,713,697,523,972,327,907,862,992,837,827,860,646,1368,1647,1107]),(28339,[839,1011,866,883,1511,1104,876,1273,1193,1402,1120,1581,1535,992,1298,1213,867,849,819,1201,893,617,1178,204,1548,1466]),(28964,[1129,1068,1385,1276,1796,936,1050,1065,1167,1330,1283,1157,1118,1194,839,1207,597,952,725,1363,851,689,1066,2007,563,1151]),(26429,[1206,1213,1417,1284,616,1401,1089,844,992,554,914,961,440,1043,1565,1574,661,438,764,1034,1410,773,1438,930,1113,755]),(29715,[760,818,792,857,1377,1286,1113,815,778,891,512,1174,854,1728,1593,772,1475,1426,1313,983,1609,1038,1440,1608,1265,1438]),(27458,[878,511,946,1781,239,618,1176,1068,1372,1377,1087,1027,1420,1201,651,906,920,1230,1036,997,1009,1032,1456,1231,1382,907]),(28780,[797,1552,1442,910,586,763,1149,778,637,1616,1420,1551,1170,912,1133,1618,1474,1061,1093,491,1408,1289,806,1009,662,1453]),(26896,[1200,718,715,1495,570,599,1118,738,1518,1403,1006,673,1227,786,434,1051,834,1227,838,840,1233,1200,1725,1133,1572,1043])]
private def n3_3 : LNR := [(27826,[1007,1060,1184,1020,1205,1269,1503,821,1005,1052,1084,1063,1145,1124,855,1005,1000,961,962,1172,1251,1147,879,907,1093,1052]),(28522,[1090,1125,995,1178,857,1157,674,1631,1306,1374,1300,897,472,1394,816,807,751,874,1641,1438,1414,1600,944,674,761,1352]),(28340,[833,1087,798,852,1314,1218,937,1546,962,1819,919,1182,1482,900,1435,1316,1000,954,737,1367,734,748,1319,241,1439,1201]),(28102,[1507,605,890,977,1290,1133,1098,918,1122,1227,1485,949,1489,1099,1896,949,571,998,1681,453,944,1310,737,1111,1125,538]),(22923,[142,1433,850,722,1068,1000,890,1054,1019,825,1286,753,732,598,730,581,788,1066,1224,505,886,649,692,1199,1342,889]),(27907,[921,693,885,1657,468,507,1163,649,1575,1413,1191,921,1136,990,620,851,967,1360,911,1075,1125,1328,1664,1167,1611,1059]),(28354,[955,1787,1084,1093,879,396,1065,779,578,1260,1361,1301,1409,1181,1050,1476,1302,1112,1018,325,1361,1194,1134,1066,608,1580]),(28202,[1101,924,1279,1492,2084,922,725,868,1312,1313,1169,1078,1040,1179,1002,1032,791,894,442,1271,548,952,1067,1853,573,1291]),(28420,[1411,1311,1153,1212,661,1458,1362,1003,921,643,926,803,371,738,1536,1937,565,1006,898,1171,1183,888,1468,1366,1235,1194]),(26842,[1056,1308,1521,1552,867,1176,965,887,1201,593,971,725,351,1091,1556,1641,1021,590,789,961,1379,447,1312,827,1265,790]),(27821,[888,999,1431,1174,1750,928,721,943,1340,1558,984,1033,1037,1377,918,1203,778,629,741,1340,586,1028,1027,1925,469,1014])]
private def n3_4 : LNR := [(27288,[1199,1051,1069,1305,1185,1192,1325,837,855,975,936,1082,1004,1037,809,971,1231,904,1258,1064,909,1020,1021,850,1084,1115]),(25959,[1488,699,867,262,800,1033,735,898,1131,925,1546,1081,810,1362,735,1268,1615,1091,888,1230,872,754,1066,1022,983,798]),(27662,[1520,1503,1236,1141,864,1095,497,1207,1119,869,404,1686,1422,1120,975,765,948,1208,994,1180,1235,1001,635,1153,1238,647]),(26602,[1400,860,951,277,837,1039,967,1027,1195,876,1483,1087,872,1423,759,1294,1592,1212,1017,1383,828,587,1035,992,873,736]),(24067,[330,1356,972,643,896,920,946,1213,900,1011,1015,911,673,553,1062,646,930,969,1374,748,553,818,766,1426,1437,999]),(29192,[823,1156,1169,1040,1080,1208,921,1759,1262,1198,1206,749,742,1638,582,1296,788,1016,1585,1169,1258,1733,872,774,960,1208]),(28152,[539,1218,903,804,1415,958,1034,1107,1180,1695,948,1466,1387,800,1248,1412,1038,799,926,1357,1213,715,1197,282,1363,1148]),(28945,[1469,712,833,1119,1450,956,1390,1045,1132,1159,1524,1095,1204,905,1846,1076,821,1170,1534,811,1163,1173,627,1147,1079,505]),(30793,[796,822,804,820,1316,1678,1087,934,1156,843,732,1257,1134,1512,1449,801,1471,1568,1217,810,1478,1178,1548,1473,1282,1627]),(26510,[953,311,860,1764,324,588,1093,1072,1336,1240,1088,1163,1161,1060,715,919,733,1264,889,913,1154,852,1385,1220,1393,1060])]
private def n3_5 : LNR := [(27149,[1211,1033,1004,1222,1206,1239,1280,869,760,1018,942,1125,1000,960,818,1024,1085,1068,1354,1117,927,928,1052,895,956,1056]),(26427,[1414,839,956,430,802,1114,607,798,1216,768,1669,957,1057,1312,816,1187,1691,1068,979,1314,824,711,1051,980,972,895]),(28084,[1425,1589,1266,1188,1008,1209,658,1171,1158,803,510,1564,1406,1145,829,860,956,1388,727,1167,1271,1257,560,1054,1360,555]),(26758,[1246,790,1813,799,1196,754,1234,1417,1113,667,746,469,1316,576,1094,883,1224,1267,822,1045,1018,1238,1283,790,762,1196]),(25452,[393,1347,1318,605,947,1147,1148,1172,862,1209,1228,1049,481,448,922,604,1065,1041,1129,789,863,966,773,1402,1610,934]),(30154,[1118,1315,1186,1304,965,881,907,1793,1166,1092,1449,1046,689,1497,1009,842,1099,708,1666,1508,1211,1583,948,831,960,1381]),(27225,[651,1007,1044,1097,1385,999,824,1108,1202,1432,956,1142,1270,1151,1434,1373,814,1025,855,1208,1013,376,896,149,1444,1370]),(27502,[1142,1299,1230,1207,734,1386,1154,1005,1016,532,1034,1127,494,856,1476,1789,544,629,795,1108,1164,1048,1700,1129,1138,766]),(28369,[733,860,603,773,1255,1350,872,1018,828,870,441,962,1236,1538,1348,765,1502,963,1227,959,1667,1003,1551,1489,1171,1385])]
private def n3_6 : LNR := [(27460,[1066,1067,1040,1353,1287,1080,1170,903,924,953,962,1129,998,985,789,1163,1220,1103,1369,978,847,999,1127,878,1095,975]),(28116,[1568,1677,1139,1237,851,1003,503,972,1150,1201,481,1537,1067,884,1058,828,1019,1569,927,1347,1408,1090,702,1100,1201,597]),(29793,[1348,787,898,1055,1349,1046,1304,1015,1357,1433,1379,977,1169,884,1757,1372,1267,1076,1402,551,1440,1361,507,1187,1214,658]),(25934,[1296,561,1697,986,1100,617,1301,1442,798,816,741,670,1000,661,1275,785,1254,1392,658,1145,886,1284,1040,718,578,1233]),(23541,[357,1237,1115,851,969,1124,860,1228,913,1023,1196,677,440,722,929,570,878,1123,964,506,940,630,659,1140,1484,1006]),(28782,[892,1286,1071,928,1124,950,864,1425,1212,1316,1069,727,639,1512,838,1088,715,843,1685,1632,1263,1700,1105,894,869,1135]),(28763,[1018,876,1395,1399,1903,1262,940,1073,1216,1325,1244,1028,1210,1172,659,1287,788,949,415,1240,809,975,787,1945,588,1260]),(28384,[949,1465,1154,1254,692,1642,1137,1027,1250,474,1172,1079,698,738,1627,1714,815,737,841,1157,987,1169,1647,1236,1002,721])]
private def n3_7 : LNR := [(26914,[1106,954,1206,1236,1097,1341,1120,726,749,1140,929,1008,968,1117,940,989,1153,1024,1231,982,901,1032,1055,830,1064,1016]),(28573,[881,1027,1116,1345,859,1222,579,1764,1147,1253,1381,947,669,1488,984,826,1017,852,1362,1371,1273,1472,731,756,741,1510]),(26649,[618,1106,717,751,1301,912,833,1298,1028,1566,713,1261,1491,1098,1518,1236,784,726,914,1384,363,967,1377,472,1168,1047]),(28805,[1158,805,711,1315,1248,1317,1479,1357,1261,1198,1367,635,1407,1027,1701,1262,1137,1126,1264,751,1147,1267,485,1122,947,311]),(26754,[936,560,1789,617,975,791,1241,980,1257,940,885,1064,1073,191,1150,990,1257,1297,945,1081,1289,1521,1052,816,665,1392]),(27012,[1042,401,975,1519,333,402,1233,1262,1026,1444,778,1057,1298,1153,534,1181,840,1111,1056,929,1047,1048,1577,1373,1482,911]),(28118,[1204,1834,943,1006,805,583,1292,839,414,1268,1448,1149,1336,1377,1117,1406,1028,1272,803,459,1145,1097,953,1108,556,1676])]
private def n3_8 : LNR := [(26811,[1184,983,988,1268,1184,1316,1055,836,783,1067,967,994,1096,879,720,1056,1147,976,1288,1026,998,999,1008,922,1003,1068]),(25951,[1358,969,699,484,886,900,692,932,1226,756,1611,1022,864,1331,761,1294,1752,1052,799,1268,729,866,1061,988,854,797]),(26664,[1355,1462,1039,1086,938,1086,574,1204,1408,753,281,1543,1235,1169,797,1039,708,1503,883,895,1252,1109,665,1048,1046,586]),(28062,[1473,1655,1269,1126,912,1022,681,1225,1074,995,541,1823,1094,956,868,850,1002,1430,830,1110,1383,1222,753,1063,1184,521]),(23393,[469,1323,997,686,1036,1013,1074,1109,662,975,1040,659,452,801,971,405,955,987,835,704,536,1120,674,1455,1585,870]),(30010,[1149,1128,1026,1059,866,1277,921,1697,1271,1167,1305,881,612,1452,879,1092,642,1063,1706,1529,1209,1789,766,835,1047,1642])]
private def n3_9 : LNR := [(27712,[1146,1095,944,1253,1242,1455,1161,1052,948,967,989,1118,1156,833,822,1035,1231,967,1203,952,935,1050,1181,977,928,1072]),(27011,[1489,711,891,323,807,1140,852,1058,1090,831,1591,1215,922,1330,735,1349,1759,1114,770,1293,874,794,990,1096,1114,873]),(27181,[1424,1490,1296,1291,778,1181,635,1017,1236,889,446,1699,1072,1288,1030,648,951,1510,869,1035,984,1120,419,977,1140,756]),(25461,[1186,668,1488,719,971,605,1054,1153,1317,413,796,686,1403,377,1242,699,1041,1041,851,1207,1046,1261,1133,818,641,1645]),(23709,[481,1292,1089,673,1181,842,1019,1119,938,718,1160,889,638,766,710,762,731,981,1257,471,627,605,705,1273,1678,1104])]
private def n3_10 : LNR := [(27679,[1226,1084,1034,1200,1192,1289,1051,1040,905,1068,1033,1054,1052,866,842,1079,1129,1186,1374,885,871,968,1333,911,937,1070]),(25565,[1156,634,861,391,812,1061,698,827,863,857,1613,1175,765,1487,672,1437,1559,1249,837,1370,802,1017,948,892,955,627]),(27804,[1418,630,874,1072,1119,1111,1227,929,1306,1116,1228,890,1501,1081,1871,1175,907,879,1601,593,729,1205,395,1189,1167,591]),(25697,[921,589,1801,671,1154,697,1415,955,1090,525,903,913,1233,663,1210,759,953,1267,766,1128,948,1623,1200,539,611,1163])]
private def n3_11 : LNR := [(27586,[1154,1100,998,1329,1288,1035,1106,907,824,933,901,1030,1144,935,842,1186,1306,979,1282,1053,841,1145,1071,958,1115,1124]),(27533,[925,1112,699,700,1361,1174,1129,1493,1147,1677,845,1299,1426,924,1306,1347,754,882,558,1148,661,723,1159,142,1611,1331]),(27888,[1629,711,902,1036,1473,848,1284,1007,909,1214,1341,777,1267,1127,1846,904,899,728,1289,686,1358,1324,738,1115,1226,250])]
private def n3_12 : LNR := [(26972,[1280,1168,965,1037,1029,1219,1225,980,982,1250,1061,991,1041,1025,944,728,1002,883,1200,1021,1109,810,1235,1005,767,1015]),(26044,[1195,796,569,535,865,983,803,713,1100,804,1606,898,932,1276,844,1278,1604,1306,942,1673,871,840,898,1029,891,793])]
private def n3_13 : LNR := [(28067,[1272,1199,981,1175,1116,1093,1412,1115,1172,1063,1006,1256,1004,932,935,803,1268,923,1234,1122,958,889,1126,1031,906,1076])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 768 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 589824 1056 28993536 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 589824 1056 28993536 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 589824 1056 28993536 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,2,3,4,5,6,7,8,10,11,12,13,15,16]
private def cSh4 : List (List Nat) := [[11,1,1,0,2,3,4,5,7,8,9,10,7,11],[1,11,0,1,5,6,2,3,10,11,7,8,9,8],[1,0,11,0,4,5,6,2,9,10,11,7,10,9],[0,1,0,11,3,4,5,6,8,9,10,11,11,10],[2,5,4,3,11,0,1,1,2,3,4,5,7,8],[3,6,5,4,0,11,0,1,6,2,3,4,11,7],[4,2,6,5,1,0,11,0,5,6,2,3,10,11],[5,3,2,6,1,1,0,11,4,5,6,2,9,10],[7,10,9,8,2,6,5,4,11,0,1,1,2,3],[8,11,10,9,3,2,6,5,0,11,0,1,6,2],[9,7,11,10,4,3,2,6,1,0,11,0,5,6],[10,8,7,11,5,4,3,2,1,1,0,11,4,5],[7,9,10,11,7,11,10,9,2,6,5,4,11,0],[11,8,9,10,8,7,11,10,3,2,6,5,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(3,8,9,20000),(3,8,9,20000),(2,8,10,20000),(2,8,10,20000),(4,8,12,20000),(4,9,13,20000),(4,8,12,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(4,8,12,20000),(5,8,13,20000),(1,10,12,20000),(2,11,12,20000),(5,12,13,20000),(5,12,13,20000),(2,11,12,20000),(1,10,12,20000),(4,8,12,20000),(5,8,13,20000),(3,8,9,20000),(3,8,9,20000),(4,9,13,20000),(1,9,13,20000),(1,9,13,20000),(4,9,13,20000),(2,8,10,20000),(2,8,10,20000),(7,10,12,20000),(1,10,12,20000),(1,10,12,20000),(7,10,12,20000),(6,11,12,20000),(2,11,12,20000),(2,11,12,20000),(6,11,12,20000),(5,12,13,20000),(1,9,13,20000),(5,12,13,20000),(1,9,13,20000)],[(3,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000),(7,8,13,20000),(7,8,13,20000),(4,11,13,20000),(4,11,13,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(4,11,13,20000),(3,8,13,20000),(3,8,13,20000),(4,11,13,20000),(7,8,13,20000),(3,8,13,20000),(3,8,13,20000),(7,8,13,20000),(3,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000)],[(7,8,12,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,12,20000),(7,8,12,20000)],[(4,8,13,20000),(4,8,13,20000),(5,7,8,20000),(5,11,12,20000),(5,11,12,20000),(5,7,8,20000),(5,7,8,20000),(7,9,12,20000),(7,9,12,20000),(5,7,8,20000),(4,8,13,20000),(4,8,13,20000),(7,9,12,20000),(7,9,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(66161,[2325,2832,2521,3206,2200,2245,2192,2474,2805,2768,2990,2836,2301,3015,3328,2739,1910,2413,2575,2791,1925,2571,1789,2456,2530,2424]),(70735,[2870,3192,2660,2786,3819,2774,3144,3043,641,1125,2644,2388,2180,4194,2828,2588,3016,2886,1859,2444,1255,2345,3118,2685,3924,4327]),(69788,[2077,2644,2524,2345,2852,3862,2395,3412,561,1582,2926,2907,2482,4050,2327,3197,2816,2738,2147,2538,1559,1877,3148,2467,4489,3866]),(63341,[2463,2574,2518,1018,3025,2800,1683,499,1624,3820,3089,2513,3626,1829,3306,1396,2508,2071,2444,2210,3042,1992,2249,3327,2100,3615]),(65896,[2238,3317,2345,3773,1149,3404,2669,2435,2205,2308,1524,3533,1500,2215,1439,2008,2694,2745,3104,617,2788,3707,2572,4475,2106,3026]),(69926,[1886,2360,2968,2505,3951,3415,2006,3280,4002,2635,1234,3676,3767,2844,3214,3036,2546,3390,1137,1671,3421,2806,2197,748,1714,3517]),(68143,[2682,4774,2432,1766,3901,3023,2347,4300,2596,2741,2544,2333,1993,2696,1889,1472,2698,1513,2235,3813,3163,2776,2079,3409,1878,1090]),(66640,[2969,1302,3528,3304,3836,2891,2699,602,2741,2037,2341,3661,1108,3129,1964,2914,1814,1036,2895,3698,3633,2410,4035,1932,1867,2294]),(65625,[4629,1293,3891,2035,1725,3085,2073,4017,3118,2772,3574,2065,1210,1151,2277,2265,1911,3289,2041,2472,1544,2568,3425,2448,2067,2680]),(61738,[2348,501,1518,3299,2564,1023,2369,2468,2145,2980,2056,2366,3518,2198,1944,891,2876,3175,1516,2860,3016,4031,2310,2663,4106,997]),(72315,[2681,3616,3101,1820,1176,2308,3867,2154,3283,1858,1589,4342,3656,821,3157,3462,3328,1902,2218,4661,2029,2879,2933,2807,3634,3033]),(69673,[3823,2745,2226,1898,1109,3331,2599,2409,3580,2797,2161,1531,2747,3943,1422,2533,3261,3897,4507,3522,3273,2338,1247,1115,2602,3057]),(64880,[3999,995,3526,3099,1831,2755,2679,4767,2255,2401,3746,1901,2028,625,2989,2070,2735,1901,2831,2000,2008,2385,3059,1407,1725,3163]),(77033,[2540,2388,3138,2663,3071,2949,3925,2525,4190,4696,2546,1917,2680,3486,3771,3413,3101,3088,2924,1375,2531,1734,3681,3547,3967,1187])]
private def n4_1 : LNR := [(64962,[2363,2776,2810,3142,2579,2602,2022,2422,2977,2434,2379,1858,2407,2353,2934,3089,2032,2514,2234,2855,2212,1937,1935,2967,2694,2435]),(63093,[2319,2699,2578,649,2959,2688,1727,1079,1691,4015,2864,2130,3436,2184,3142,1402,1646,2022,2955,1961,2880,2473,2530,2917,2120,4027]),(67571,[2379,2459,1582,2051,3327,3371,2301,2983,1786,1058,2316,3295,2184,4300,3057,2449,3147,1755,1949,2789,919,2064,3458,2803,3756,4033]),(69692,[2874,1478,3538,3661,3893,2756,3110,1226,2120,2720,2605,3278,1345,3227,1227,3323,2233,1735,2792,4087,3948,2640,3114,2547,1680,2535]),(67672,[1894,3068,269,1674,2768,1363,2513,3074,2752,2031,3405,2269,1873,2046,3105,4088,2463,4333,3046,2854,3377,2648,3816,2760,1644,2539]),(65976,[2063,3089,2275,3663,1517,3805,3230,2264,2686,1961,1718,3150,1875,1596,1634,2027,2511,2434,3762,975,2285,3828,2517,4072,2358,2681]),(72297,[2341,2147,3014,2646,4384,3667,1877,3477,3770,2260,1650,4146,3290,2443,3529,3225,2778,3678,2028,1580,3387,3091,1755,1157,1701,3276]),(66751,[2561,2331,2318,2259,1272,3132,3116,1864,3694,2308,2619,1940,3141,3936,1808,1701,3796,3283,4086,3510,2464,1671,1393,1327,2298,2923]),(79598,[2930,3315,3554,3775,3229,2771,2300,2401,3002,4854,3405,3057,2554,2936,4142,2460,3527,3280,4123,2127,1685,2233,3903,2640,3864,1531]),(63589,[3634,1022,3622,2602,940,2823,2891,4318,2610,2850,3410,1893,1872,1417,2952,2083,2353,2285,1769,2271,1825,2427,3789,1228,1646,3057]),(62903,[2533,1277,1837,2918,2482,1381,2514,2170,2153,2212,2656,2951,3010,2709,2506,1090,1668,3969,1900,3103,2402,4183,2037,2293,4127,822]),(74093,[2573,3500,2877,1963,1477,1524,3653,2846,3346,2836,1944,4019,3433,930,2904,3572,3774,1641,2267,4233,2336,3079,2407,3165,3906,3888]),(63469,[1977,817,1443,3851,2872,1110,2455,3581,2190,3235,2565,3553,4200,2637,1463,837,1767,2974,1930,2771,2391,2548,2296,3201,3430,1375])]
private def n4_2 : LNR := [(65901,[2677,2942,2839,2923,2487,2473,1617,2454,2943,2126,2632,2161,2470,2769,3161,3192,2015,2266,2791,2626,2271,2555,1946,2674,2714,2177]),(63991,[2996,2666,2376,917,2801,2808,2274,1038,1287,3515,3099,2760,3065,2180,3913,1315,1879,1961,3147,1567,3279,2371,2192,2797,2270,3518]),(64199,[1834,4358,2693,1631,3361,2962,3078,4087,2242,2647,2467,2058,2492,2614,2046,1462,2964,1615,1859,3078,3130,1735,2496,2711,1919,660]),(68031,[2417,1753,3468,3143,3699,3227,3234,845,2891,2052,2797,3557,1187,2571,1510,3089,1802,1553,3229,3866,3768,2427,3476,1635,2373,2462]),(67551,[2019,3309,118,2695,2440,1529,2914,2600,2436,2502,3084,2350,1898,2210,3430,3853,2446,3940,2746,2835,3299,2603,3785,2302,1450,2758]),(66945,[2204,3451,2257,4363,1181,3878,3118,1989,2185,2114,1985,3431,2168,1942,1688,1860,2275,2810,3121,1237,2527,3940,2600,4157,1983,2481]),(71549,[3691,3823,3032,1737,1388,1513,3693,2110,2596,2784,1766,4116,3834,1498,2698,3870,3205,1963,2135,3652,2074,3266,2485,2548,3390,2682]),(68260,[2476,1837,2317,2276,1189,3166,3157,2750,2721,2817,2705,2484,2496,4277,2276,2279,3936,3545,3892,4016,2230,2598,602,1845,1453,2920]),(80068,[2874,2765,4043,2681,3811,3259,2492,2269,3341,4078,3084,2347,2586,2770,3396,2553,3366,4604,3618,3025,1445,3017,4082,3666,3164,1732]),(63832,[4445,1557,3113,2989,1799,2591,2086,3683,2974,2837,3869,2072,1546,1117,2403,1908,3253,1995,1039,2457,1866,2221,3247,1913,1928,2924]),(67488,[3864,2453,2028,2543,1896,2893,2971,2448,3158,3109,1296,1460,2915,3993,1247,2148,3273,3636,4357,3542,2544,1543,1242,1471,2084,3374]),(70793,[2474,3535,3311,1276,1353,1191,3902,2502,3785,2272,2064,3758,3521,1553,2677,3336,2562,1912,2277,3960,1575,2892,2864,3111,3376,3754])]
private def n4_3 : LNR := [(65742,[2269,2725,2690,2975,2043,2474,2154,2450,2796,2411,3171,2620,2313,2864,3277,3168,2462,2398,2095,2541,2634,2217,1673,2493,2732,2097]),(70874,[1837,2175,2709,3356,4417,3366,2284,3334,3920,2825,1215,3218,3389,2138,3361,2609,3220,3042,1483,2018,3156,3489,1851,1290,1595,3577]),(68358,[2780,5018,2296,1881,2875,3135,3269,4294,2281,2919,2234,2274,2862,2820,2223,1490,2246,1399,1812,3634,3911,2138,3110,2475,2368,614]),(69061,[1969,1301,3317,3457,3758,2999,3392,1205,2650,2286,2872,3371,1527,2994,1496,3172,2008,1652,3052,4074,3793,2266,3315,2382,2236,2517]),(67665,[1997,2656,59,1772,2164,1793,2165,2822,2614,2500,3106,2173,2138,2247,2818,4103,2802,4219,2661,2711,4052,2949,4398,2674,1570,2502]),(63470,[2328,702,2100,3217,2613,494,2289,2778,1865,2950,2118,2877,3125,2669,2269,986,2449,3883,1910,2957,2457,4199,2123,2688,3786,1638]),(72239,[3778,3397,3628,1291,2344,2914,3469,1890,2750,1641,2289,3691,3435,404,2378,4130,3091,3712,2307,4079,1595,3160,2206,2792,3768,2100]),(67202,[3389,2544,2303,2064,1403,3320,2810,2265,3721,2300,1951,1338,1737,3191,2112,1395,3261,3460,4688,3320,3486,1638,1567,1223,3523,3193]),(82343,[3006,3054,3798,3868,3273,2978,2666,2647,3476,5033,3299,2333,2796,3629,3764,2559,3356,3625,3232,2621,1828,2688,3960,3603,3384,1867]),(76919,[2626,3481,3253,2284,3771,1996,2864,2744,3868,4631,4000,3178,2384,3846,2692,2702,3343,2658,3944,1104,1423,3178,3353,2714,3309,1573]),(66572,[3584,2525,2305,3085,1410,2980,3480,2330,2579,1949,2127,1315,3140,3402,2482,1737,4300,3246,4553,3232,1947,1948,1422,1280,1490,2724])]
private def n4_4 : LNR := [(65450,[2272,2602,2979,2798,2457,2560,1982,2498,2486,2279,2661,2124,2973,2571,2740,3754,2129,2400,2759,2378,2194,2654,2024,2707,2460,2009]),(65017,[2612,2774,2074,1590,3367,3070,2521,1100,2144,3784,4293,2238,3351,1813,3021,1403,1524,2210,2251,2111,2572,2434,1330,3104,2333,3993]),(69702,[2564,2356,1337,2294,3401,3910,2030,3244,1702,2015,2743,2399,2565,3775,1909,3169,3192,2018,2105,2502,1459,2626,3378,2607,4637,3765]),(71765,[2992,2848,1312,2583,3279,3552,2711,3433,1442,2142,2718,2437,2463,4205,2486,3322,2958,1676,2275,2453,1595,3102,2859,2297,4725,3900]),(67314,[2979,2874,2390,4110,1763,3484,2894,2668,1908,1782,1101,2575,2072,1597,2576,1617,2970,2192,4564,1158,2787,3353,2948,3941,2094,2917]),(72511,[2675,1656,2805,2661,3937,3221,3149,3352,4198,2529,763,3296,3233,3046,3880,3151,2704,3421,1444,1354,3772,2208,2001,2604,2434,3017]),(67929,[2262,5167,3093,2402,3136,3255,2992,3899,2040,2548,2807,2191,2506,2730,2329,1609,2769,2081,1428,3123,3633,2251,2281,2258,2136,1003]),(67494,[1977,1353,3265,3842,3372,2435,3261,1936,1949,3290,2539,3947,2208,2867,944,3009,1705,1682,3108,4068,3372,1356,2987,2237,2056,2729]),(64922,[4016,1370,3760,2482,1776,2733,2492,4077,3561,2524,3854,1735,1450,1391,1983,2350,2148,2659,1111,2561,1612,2186,3459,2533,1966,3133]),(63198,[2702,955,2362,2779,2615,1174,2404,2484,2095,2102,2143,2587,3099,2600,2636,667,1613,3674,2183,3238,2788,4361,2391,2437,4229,880])]
private def n4_5 : LNR := [(66220,[2501,2811,2860,3113,2662,2133,2227,2645,2449,2616,2324,1844,3067,2335,2739,3401,2338,1867,3006,2709,2111,2983,2295,2409,2303,2472]),(67329,[3062,2395,1931,1676,3208,3233,3252,1021,2362,3289,3805,1725,3749,2072,3919,1349,1864,1856,2291,2449,2786,2341,2007,3639,2130,3918]),(69984,[2584,2188,1493,2453,3445,3822,2893,3512,682,1934,2314,2436,2247,3578,2588,2982,3344,2013,2243,2634,1529,3224,3356,2479,4331,3680]),(68352,[2027,2370,514,2365,2178,1760,2767,3226,2345,2826,3003,2757,1932,2673,3539,4624,2890,3981,2664,2678,3313,1734,3186,3609,1059,2332]),(65877,[1546,3655,3037,3924,1733,3612,3348,2081,2371,2036,1916,2498,2007,2250,1484,1991,1945,3702,2755,815,2342,3352,2556,3921,2141,2859]),(74045,[2860,2017,2466,3450,4319,2998,2425,4276,4199,2859,1347,3945,3925,2396,2704,2570,2082,3118,2475,1991,3529,2333,1946,2032,2484,3299]),(66072,[2380,3924,3016,808,3436,2503,2813,4179,2546,2512,2563,2769,2609,3531,1757,1427,2951,1390,2401,2912,2876,2726,2661,3260,1477,645]),(79312,[2797,3019,3919,3350,3265,2022,3072,2192,3665,4927,3211,2079,2831,3487,3199,2316,3674,3254,3545,1791,2128,2295,4261,3216,3708,2089]),(63904,[3556,957,3981,2350,940,3046,1690,4413,2621,2910,3510,1724,1581,1050,2362,2236,2563,2851,1718,2025,2294,2374,3630,2232,2044,3246])]
private def n4_6 : LNR := [(65522,[2277,2511,2970,3072,2308,2406,1988,2705,2633,2333,2456,1699,2831,2689,3075,3332,2029,2189,2759,2554,2522,2360,2130,2804,2723,2167]),(66117,[2739,1985,2155,1197,3117,3367,3484,1331,1803,3930,3530,1927,3634,2015,3523,1755,1634,2180,2438,2114,2835,2102,1938,3793,2107,3484]),(67489,[2426,1816,3701,3381,3620,2741,3277,1134,1738,2533,3079,3328,1246,2707,1469,3336,2023,1792,2945,3238,4280,2363,3060,1496,2472,2288]),(68598,[1762,3038,465,2686,2642,941,2791,3276,2367,2508,3315,2715,2305,1867,2863,3814,2541,4164,3179,2892,3425,1711,3682,2827,1756,3066]),(66722,[2936,3482,2525,3712,1714,3332,3128,2162,2810,2186,1736,3064,2095,2276,1118,2447,2340,2822,3232,748,1996,3399,2732,4273,1625,2832]),(71614,[2888,2038,2992,2819,4367,2815,2446,3647,3708,2162,1578,3631,3331,2542,3887,2727,2768,2976,2252,1231,3454,3214,1847,1305,1756,3233]),(68436,[2668,2266,2381,2007,531,3084,3315,2583,3717,2173,2995,2173,3041,4525,1914,1737,3416,3218,4198,3343,2981,2226,1509,1309,2205,2921]),(78064,[1831,3571,3959,3646,2680,2634,2915,2248,3233,4898,4028,2901,3146,2799,3448,2717,4018,3077,3140,1762,1898,2467,4075,2068,3453,1452])]
private def n4_7 : LNR := [(65817,[2097,2395,3080,2615,2520,2301,1988,2767,2666,2582,2429,1769,2857,2523,2591,3401,2742,1849,3102,2285,2543,2829,2209,2865,2490,2322]),(64275,[2186,4113,2745,1911,3277,2733,2357,4192,2071,2878,1736,2730,3585,2880,1202,1296,2170,2194,2122,3421,2699,1221,3326,2708,1566,956]),(68355,[2557,1895,3493,3124,4109,2091,3940,1231,2799,2843,3326,3419,855,3298,1190,3302,2042,1780,2685,3330,3133,2396,2638,2192,2228,2459]),(69734,[2641,3106,221,2922,2833,1458,2128,2626,2862,2023,3596,2197,2635,1866,2960,3440,3171,3382,3127,2841,3622,2559,4297,2686,1894,2641]),(66419,[2714,3794,2186,4087,1243,3461,3148,2118,3112,2089,2284,3543,2225,2603,1559,2458,2051,2639,2469,382,2475,3286,2294,3675,2012,2512]),(71349,[3585,3976,3473,1468,1912,1898,3436,1919,2672,1846,2310,3915,3332,611,2684,3835,3152,2735,2786,3666,2208,2430,2043,2721,4019,2717]),(71652,[2851,2669,2913,2912,1200,3333,2393,1920,3214,1960,3168,2074,3931,4259,1827,2174,4024,3839,3670,3969,2691,1643,1560,1808,2184,3466])]
private def n4_8 : LNR := [(66459,[2038,2887,3019,2908,2582,2252,2657,2661,2974,2119,2394,1496,2626,2573,2994,3030,1765,2429,2539,2818,2430,2498,2393,2708,2981,2688]),(66015,[2654,2828,2050,1051,2751,3128,2199,1225,2270,4073,3800,2079,3864,1827,2786,1609,1580,1924,2384,2103,3248,2802,1965,3192,2488,4135]),(70393,[2410,2601,1546,2552,2743,3956,1954,3444,1093,2077,3098,3130,2692,4208,2263,3553,2681,2033,2244,2355,1453,2380,3328,2191,4677,3731]),(68439,[3254,2251,1307,1922,3714,3453,2928,3232,1280,1854,2433,2338,2566,3774,1703,3744,2989,2177,2390,1832,1214,2402,3261,2542,4469,3410]),(69978,[2253,3424,2973,4619,1222,3836,2869,2187,2044,1375,2295,3035,2890,2296,1558,2176,2666,3171,2720,1140,2930,4330,2822,4406,1744,2997]),(70590,[1561,2120,2709,2745,4887,3956,2442,3073,4400,1863,1504,3675,3195,2044,3655,2531,3206,3512,1349,1864,3191,3158,1806,1102,1713,3329])]
private def n4_9 : LNR := [(66514,[2377,2625,3195,2517,2658,1964,2379,2613,2689,2217,2186,1638,3264,2863,2620,3137,2292,2114,3269,2486,2448,2736,2714,2492,2519,2502]),(69176,[3191,2373,2340,1242,2930,3106,2635,1691,1690,3991,3739,2305,3625,2257,3527,1907,1420,1988,2714,2279,3307,2938,1924,3964,2147,3946]),(71378,[2987,2380,1261,2932,3243,3905,3029,3164,1542,1368,3411,2783,2840,4374,2900,3337,2840,1613,2110,2680,972,2884,3182,2398,3722,3521]),(68021,[2480,3088,356,2124,2061,1609,1464,2173,3258,1650,3284,2874,2184,2714,3083,3733,2842,3491,2740,2726,4127,1880,4549,3105,1944,2482]),(64074,[1592,3604,2730,3246,1408,3513,2499,2211,2442,1373,1992,3157,1386,1988,1490,1392,2714,2678,3791,0,2841,3133,2968,3622,3062,3242])]
private def n4_10 : LNR := [(66298,[2348,2375,3240,2515,2669,2188,2254,2703,2578,2302,2459,1679,3057,2425,2493,3526,2654,2159,2953,2215,2726,2731,2238,2719,2887,2205]),(67982,[3210,2248,2328,1389,2853,3476,2655,1243,1673,3396,3954,2168,3792,1930,3789,1750,1871,2294,2531,2431,3539,2365,1681,3785,2137,3494]),(68226,[2737,1925,4422,3245,3676,1380,3277,1170,1515,2324,2885,3946,1045,3845,2061,2978,2331,2137,2687,3027,3577,1727,2824,2428,1958,3099]),(68355,[2146,3196,467,2525,2567,271,2827,3093,2342,1943,3834,2386,1850,2626,3314,3841,2429,4208,3036,2386,3542,2411,3700,2552,1825,3038])]
private def n4_11 : LNR := [(67165,[2074,2597,3139,2941,2350,2290,1642,2750,2786,2225,2716,1870,3032,2655,2546,3198,2561,2060,2603,2550,2984,2664,2396,2893,3035,2608]),(66528,[2138,4901,3194,1716,3193,3430,2848,4463,1736,2505,2363,2114,1578,2841,2827,1433,2565,2193,1865,3389,3550,1901,2297,2695,2024,769]),(69553,[2837,1971,3983,4010,4091,2013,3560,1434,1226,3002,1993,2971,868,2872,1596,3383,2254,2348,2823,3943,3801,1974,2377,2723,2373,3127])]
private def n4_12 : LNR := [(62343,[2286,2210,2685,2330,2172,2256,2325,2108,2259,2638,1951,2137,2750,2811,2896,2982,2965,2238,2105,2293,2004,2821,2523,2421,2273,1904]),(69313,[3344,2799,2144,1729,2399,4031,2182,1194,1560,4229,3034,3197,3403,2654,4503,2047,701,2495,2262,2754,3277,2757,2205,2786,2136,3491])]
private def n4_13 : LNR := [(66155,[2986,2510,2436,2405,2592,2152,1437,2491,2787,2693,2391,2963,2292,3081,2767,2945,3204,1757,2649,2407,2578,2713,2277,2702,2589,2351])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2618 178202024 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2618 178202024 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2618 178202024 cN4 5 9 = true := by decide
private def cP5 : List Nat := [1,2,3,4,6,7,8,9,10,11,12,13,15,20]
private def cSh5 : List (List Nat) := [[11,0,1,1,2,3,4,5,11,7,8,9,8,3],[0,11,0,1,6,2,3,4,10,11,7,8,9,4],[1,0,11,0,5,6,2,3,9,10,11,7,10,5],[1,1,0,11,4,5,6,2,8,9,10,11,11,6],[2,6,5,4,11,0,1,1,6,2,3,4,11,8],[3,2,6,5,0,11,0,1,5,6,2,3,10,9],[4,3,2,6,1,0,11,0,4,5,6,2,9,10],[5,4,3,2,1,1,0,11,3,4,5,6,8,11],[11,10,9,8,6,5,4,3,11,0,1,1,2,7],[7,11,10,9,2,6,5,4,0,11,0,1,6,11],[8,7,11,10,3,2,6,5,1,0,11,0,5,10],[9,8,7,11,4,3,2,6,1,1,0,11,4,9],[8,9,10,11,11,10,9,8,2,6,5,4,11,2],[3,4,5,6,8,9,10,11,7,11,10,9,2,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(4,10,13,20000),(5,11,13,20000),(7,8,13,20000),(7,8,13,20000),(5,11,13,20000),(4,10,13,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(7,10,12,20000),(7,10,12,20000),(6,7,9,20000),(2,9,11,20000),(2,9,11,20000),(8,9,13,20000),(8,9,13,20000),(1,10,11,20000),(1,10,11,20000),(4,10,13,20000),(7,10,12,20000),(1,11,12,20000),(1,11,12,20000),(7,10,12,20000),(4,10,13,20000),(5,11,13,20000),(1,11,12,20000),(1,11,12,20000),(5,11,13,20000),(7,8,13,20000),(8,9,13,20000),(8,9,13,20000),(7,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(6,8,13,20000),(8,10,13,20000),(8,10,13,20000),(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(8,10,13,20000),(8,10,13,20000),(6,8,13,20000)],[(3,8,9,20000),(3,8,9,20000),(5,8,13,20000),(5,8,13,20000),(8,11,13,20000),(8,11,13,20000),(3,8,9,20000),(3,8,9,20000),(5,8,13,20000),(8,11,13,20000),(8,11,13,20000),(5,8,13,20000)],[(4,8,13,20000),(4,8,13,20000),(4,8,13,20000),(4,8,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(77902,[2528,3040,1778,2441,1908,2808,2636,2142,2930,2072,2743,2382,2885,1982,2715,2468,2348,1654,2335,2711,2205,2549,2591,2371,2299,2656,1958,2498,2061,2752,2811,2645]),(76001,[1731,3558,1707,1801,2049,1928,2776,2518,1993,2841,2377,1154,1919,2281,2327,3750,2077,2761,3952,3285,937,2355,2275,2124,2025,1096,4196,1806,3323,3234,1832,2013]),(69648,[714,3304,2226,2817,2033,1900,1664,3254,2654,2259,799,3051,1554,1618,2398,1182,827,3190,2434,2976,2481,2259,1514,2500,2140,1355,1341,3281,2533,1901,2352,3137]),(71198,[828,3479,2403,2708,1796,2048,2316,3602,2033,1814,749,3053,1669,2289,2577,1318,1596,2752,2237,2857,2611,1614,1401,3425,1998,1894,1528,2400,2510,1349,2540,3804]),(74035,[3286,1975,2014,2644,2659,2209,2291,2080,1775,1612,2271,2250,3171,3460,2429,1862,1563,1860,2225,2538,3094,2803,1093,1261,1356,4209,4114,3024,1660,2242,738,2267]),(78077,[3662,3500,2551,1232,2828,2309,1885,1674,2415,3545,3185,2158,1596,1780,1026,2937,913,2827,1778,2016,3465,2032,3355,2492,2350,3445,2456,3271,2965,768,2781,2880]),(73185,[3126,616,1656,2665,1966,3023,2556,2250,2365,2424,1291,2459,1925,924,3113,3286,2218,1441,2204,1369,3028,2400,2080,4384,2569,1635,3081,2986,2845,2185,2285,830]),(70353,[2113,1583,1552,1844,1691,2803,1815,1189,2378,2424,2671,2453,1160,3761,3659,1048,3163,2514,1116,1183,1464,1201,3731,2171,3426,2083,2420,1670,2789,2686,1873,2719]),(85124,[1885,1763,3385,1414,2783,1310,2602,3602,3119,1856,2996,1979,3651,3143,3137,2578,3719,2050,2258,2023,3024,4536,2694,2380,2134,1483,1946,3645,3847,2716,1939,3527]),(81706,[3447,2613,4091,1724,2129,1748,2004,1258,1968,2068,1534,2986,3334,2742,2956,2144,3291,3153,4194,2211,1417,2435,2487,2572,3113,2218,2954,3777,983,1923,3909,2323]),(82829,[2945,3525,2031,3348,3174,2920,3038,2663,1802,3579,3063,3402,3599,2688,2528,3595,3590,4218,918,2266,2412,2419,1594,2914,3070,1881,1471,1695,1151,2279,1212,1839]),(74736,[3231,1333,4183,3630,1249,2362,1684,2799,2293,2635,3374,2770,2595,904,1728,1963,2435,2454,3260,1815,2334,2485,3110,1987,1175,2438,2159,97,2437,3003,1656,3158]),(79522,[1680,3178,2424,3169,2005,2788,2124,2876,748,2845,3525,2667,3994,3112,2216,3472,2872,3853,997,2277,2350,2179,2105,3287,2988,2702,1178,2732,2108,2497,1949,625]),(81984,[2312,3271,3258,1115,2673,1949,3103,1464,2602,3840,3145,3689,1430,1870,1186,3451,2136,2019,1919,2221,3798,1267,2890,2380,2391,3975,2626,3040,3366,2031,2616,2951])]
private def n5_1 : LNR := [(78594,[2621,2769,2401,2635,3017,3015,2365,2222,2230,2038,2484,2352,2220,1942,2510,2496,2680,1843,2675,3022,2180,2192,2515,2467,2568,2458,1784,3245,2252,2741,2020,2635]),(73905,[2349,3427,3100,1633,2843,1588,2913,2991,2659,1956,2195,1441,1471,2260,2534,3909,1749,3213,2849,2619,969,2019,2626,1423,2166,1215,3768,1904,2420,2663,1338,1695]),(71430,[1198,3257,2448,2682,1776,1952,2290,2546,2784,1871,1036,3071,1108,2675,2414,1628,1622,3727,1960,2915,2875,1918,670,2321,1579,2051,726,2573,3106,2432,3157,3062]),(83967,[3117,2392,1247,3097,3487,2369,1661,2900,3071,2474,1796,2469,2706,3629,1978,2978,2009,2531,3340,3709,4075,2487,3254,1464,3705,2377,2366,1639,2077,1754,3783,2026]),(78339,[3036,2710,2431,3066,2560,2188,4093,2634,2712,2690,1926,2254,3204,3090,3619,1626,763,1423,2896,1608,2421,2632,1466,2183,2330,4412,2909,2267,2234,2183,812,1961]),(77022,[3077,3838,3156,365,2065,2582,2024,1987,2655,4326,1911,2353,1538,2427,1132,2090,2371,2113,1456,2031,3848,1512,3036,2663,2525,2814,3032,2983,2012,2082,2079,2939]),(72504,[3300,706,854,1549,1727,3028,2565,2679,1740,1707,1671,2248,2270,1195,2991,4091,2696,1922,2269,1358,3397,2285,1178,3312,2813,2144,2438,2123,2878,2220,2799,2351]),(74300,[2230,1426,2834,1845,3500,2909,2458,3001,2112,2247,3554,2498,1419,2413,750,1079,1950,1827,1434,2823,1089,4306,1261,2239,2832,2535,3329,1998,1255,3055,3871,2221]),(88605,[2707,2079,3101,3186,2494,1340,2911,4016,3561,2251,2285,1470,3143,2806,2005,2573,3618,2502,1691,1958,2557,3482,3204,2622,2903,2770,2623,3699,4259,2637,2588,3564]),(80631,[3227,2429,3652,1153,1478,1773,1347,1961,2684,2262,1693,3576,3299,2162,3084,2249,3216,3126,4210,2356,1368,2750,2756,3515,2120,3629,2041,2169,1498,2371,3130,2347]),(76416,[1781,3238,1986,3634,2127,2607,2160,2158,1125,3437,2510,2457,3761,2867,1944,3541,3457,3546,579,2347,2233,2763,2464,3663,2471,2273,1644,1790,1307,2086,1119,1341]),(75754,[2840,2411,3583,3986,1204,2376,2463,2590,1454,2178,3818,2674,3274,930,1981,1671,2369,2084,3390,1647,3344,2276,2931,1346,1988,1119,2226,1284,2576,1830,2298,3613]),(71029,[3063,837,1061,2978,2522,2370,1821,2079,3035,1769,1860,2225,2145,693,3200,2822,2933,1653,1892,1240,3142,1540,1070,3750,1800,1831,3344,2330,2632,2600,3247,1545])]
private def n5_2 : LNR := [(76686,[2449,2398,2460,2410,2895,2692,2666,2294,2765,1958,2513,2182,2467,1688,2706,2374,2693,1985,2451,2915,2568,2000,2741,2635,2252,2707,1719,2614,1640,2695,1938,2216]),(71925,[2295,2891,2630,1186,2609,1403,3229,2437,2192,1631,2093,1616,1887,2815,1861,3919,1900,2679,3092,3186,949,2276,2962,2177,1605,817,3449,1614,2836,2799,1114,1776]),(76123,[2834,2200,1360,2820,1443,2231,2876,1883,2885,2428,2819,3458,1799,3224,3347,1435,2786,2261,1408,1678,1261,1155,3493,1197,3726,2339,2101,2757,3065,3260,2303,2291]),(79566,[1959,1522,2133,2608,2653,2815,1461,3186,2930,3344,679,2520,2679,3643,1789,2771,2583,2146,2683,3651,3696,2013,3255,1785,3543,2901,2459,1046,2135,2354,3207,1417]),(76655,[2922,2311,1730,2230,2799,2207,3523,2042,1795,1557,2150,2648,3534,3394,3043,1256,1603,2608,3037,1564,3670,2853,1383,1093,1489,3834,3426,2361,2311,2717,1404,2161]),(78704,[2974,3596,1401,1122,2442,2126,2294,2387,2604,4030,3268,2475,2116,2245,221,2603,2221,1845,2547,2036,3119,1594,2878,2287,2087,3186,2534,3814,2731,2262,2387,3272]),(73025,[3360,1879,4055,3725,1310,2559,1169,1989,2038,2856,3734,1184,2869,997,2211,1895,1610,2546,2984,1878,3057,2348,2551,1215,2773,1743,1843,891,2716,1950,2140,2950]),(76898,[3000,2476,3264,2429,3287,3137,2017,2970,2168,2577,2698,3155,1391,2120,1739,1317,2388,2401,1368,2318,934,3901,2306,2505,1055,3083,2709,1400,2047,3274,3648,1816]),(86721,[1914,2651,2486,2302,2590,1781,2283,3009,3322,1671,2999,1553,2486,3474,3031,3305,3453,1921,1783,2172,3173,4828,3288,2877,2494,2761,1769,2771,3701,2547,2277,4049]),(77253,[2804,2368,3218,1499,1523,1684,1798,645,1873,1834,1370,2915,3208,2564,2674,2608,3565,2666,3959,2239,1477,3052,2631,2789,2751,2625,2661,3061,859,1502,4025,2806]),(75030,[2687,2573,2775,2817,3483,2736,3097,3139,1537,2354,2587,2261,1185,2549,1657,1132,3093,1425,1574,2411,1075,3660,1846,2016,1677,2818,2218,1920,2463,2587,4281,1397]),(75515,[1969,1603,1730,1908,2114,3348,1746,1123,2196,1778,3337,3192,1947,3586,3402,1410,2821,2794,1966,2195,832,840,2861,2171,3401,2741,1782,2448,4099,3159,2019,2997])]
private def n5_3 : LNR := [(79677,[2541,2703,2209,2525,2335,3154,2976,2400,2608,1996,2658,2096,2339,1736,2893,2452,2572,2530,2210,3326,2475,2466,2851,2180,2297,2558,2391,2960,2189,2123,2674,2254]),(71739,[2769,1703,776,2262,2082,2652,2149,2556,2618,2876,1175,1923,1996,736,3607,3054,2570,1274,2251,869,2988,2841,1721,3405,2806,1739,2782,1873,2390,3095,2763,1438]),(70699,[1923,1051,1353,1706,2087,2045,1673,1833,2167,1947,3531,3338,1477,2926,3401,1387,2596,2214,1735,2099,1587,1362,3508,1673,3203,2780,1955,2681,3332,2717,1392,2020]),(81555,[2510,1319,1410,2820,3054,2134,2261,3110,3256,3405,2159,2596,2884,4001,2007,2839,1495,2161,3053,3782,3474,2128,3016,1606,3274,1872,2216,1698,1597,2528,3704,2186]),(80510,[3022,2998,2408,2634,2781,3121,3339,2460,2200,1378,2113,3089,3248,3420,2605,1422,878,2324,3406,1650,3300,3198,1629,1980,2811,3782,3422,2514,2515,2096,847,1920]),(81874,[2816,3178,2359,3158,2630,2568,1736,2821,2347,3673,2910,3472,2996,2695,2874,3514,3157,3912,1583,2568,1439,3099,2388,3620,2108,3147,1324,1414,1161,2236,972,1999]),(72752,[3352,1649,3140,3711,1424,2298,1588,1499,906,2495,3349,1113,2520,1371,2299,2200,1732,2167,3245,2486,3081,2917,2488,1621,2524,1946,1688,948,2926,2152,2331,3586]),(74066,[2049,1872,2946,1925,3585,2750,2733,2725,2482,2451,3852,2549,1828,1994,994,862,2072,1937,1590,2141,949,3640,1357,2709,2659,2356,2700,1881,1999,2603,4041,1835]),(88561,[1979,2710,3215,2688,1780,1748,1772,4146,3160,1595,3209,1416,2357,3839,3028,3364,3631,1687,2465,2156,2990,3461,2522,3271,2781,3072,2645,3406,3216,3021,2633,3598]),(85810,[2148,2003,3432,2953,2914,1134,1868,3128,3531,2186,2332,1628,2894,2960,2850,2446,3500,1979,1396,2271,3330,4518,3012,2706,2720,2208,2492,3690,3275,2894,2016,3396]),(80145,[2031,974,2161,2663,3308,2586,1785,3096,2903,2586,1588,3475,3433,3574,2058,3414,2002,1956,2310,3589,3495,1765,3189,1271,3030,1914,2629,1559,1477,2385,3593,2346])]
private def n5_4 : LNR := [(79567,[2155,2511,2715,2610,2527,2876,2805,2709,2644,1950,2554,2070,2563,1717,2560,2341,2275,2345,2456,2817,2495,1839,2793,2853,2758,2930,2312,2982,1676,2703,2459,2567]),(75149,[2357,3045,2716,1389,3081,1623,3199,3159,2096,1962,1711,1470,2829,1982,1589,3434,2215,2941,2972,2963,666,1648,2126,2036,2951,1162,3572,1916,3678,3185,1323,2153]),(73009,[1015,2741,2040,3248,1855,1333,2036,2737,2422,2625,748,3285,2048,1893,2540,1351,1555,3387,1921,3289,2142,2172,1320,2948,1665,2662,1585,2464,3350,2110,2967,3555]),(70297,[692,2935,1681,2726,1194,1755,2456,2218,2284,1521,1459,2956,2022,2374,2370,1672,895,2999,1635,3388,2587,2879,1970,3201,1556,1706,1672,2214,2895,1604,3099,3682]),(81518,[2386,1704,2317,2571,3622,3434,1559,3577,3254,2818,1101,3076,3634,3929,2259,3085,1815,2013,2825,3324,3350,1720,3200,1196,2640,1993,2112,1651,2242,1914,3520,1677]),(75649,[2473,2201,1940,3177,2986,2337,3641,1804,2255,1631,1677,2872,3689,3047,2171,1552,1952,2390,2563,1047,3102,2408,1896,2196,1371,3802,3921,1978,2309,2109,706,2446]),(78290,[2694,3408,2976,541,2489,2000,3118,1390,2249,4189,2839,3197,1538,2016,1031,3025,2089,1580,1907,2015,3687,1653,2694,2633,2093,3529,2074,2860,3149,2188,2614,2825]),(77100,[2909,623,1316,1949,2351,2908,1916,2591,2019,3097,2249,2967,1757,1164,3875,3092,2185,1729,2650,2196,3451,2971,1857,4036,2661,1252,3120,2514,2690,3095,1951,1959]),(91452,[1767,2586,3409,3000,2595,1614,2418,3106,3740,2646,3023,2122,2547,3552,3160,3253,3967,2040,2606,1844,2589,3839,2375,3149,2626,2811,2780,3229,3709,2898,2551,3901]),(76893,[2426,3047,2349,2837,2794,2059,2630,2762,1951,3112,3474,3255,2815,2822,2723,3841,3145,3912,1386,2139,1700,2676,1495,3087,2665,2373,621,1650,747,1548,1201,1651])]
private def n5_5 : LNR := [(76785,[2330,2227,2243,2458,2410,2999,2758,2212,2678,2473,2233,1782,2587,1717,2717,2399,2941,2655,1966,3062,2312,2276,2580,2009,2181,2533,2361,2861,1704,2255,2138,2728]),(74771,[2078,3130,2625,1433,2861,1420,2572,2059,2673,1569,2120,1384,2241,1990,1924,3915,2114,3044,3042,3172,1098,2062,2599,2030,1972,1963,3472,1197,3451,3795,1692,2074]),(71734,[431,3131,2010,2751,2291,1219,1406,2377,3004,1857,1852,3271,2423,2024,2787,1214,1271,3034,2100,3427,2767,1548,871,2945,1640,2006,1988,2731,2715,2337,3004,3302]),(73822,[2093,2438,795,2626,1918,3006,1776,1501,2364,2291,3160,3095,2484,2971,3344,1659,2646,1917,1700,1014,538,1106,4082,1710,3439,2462,2202,2198,3384,2717,2458,2728]),(80334,[2188,1519,2125,2925,3354,2510,2177,2679,3458,3391,1151,2740,2865,3978,1941,2997,2669,1731,2895,3447,3272,1718,3261,1355,2560,2188,2211,1331,2383,1996,3703,1616]),(77896,[2938,2167,2298,2586,2495,2366,3935,1834,2256,1637,1867,2222,3693,4081,2754,1101,1322,2236,2749,2100,2979,2643,1301,2302,1907,4026,3179,2201,2373,2834,966,2548]),(79752,[2773,3341,2814,356,2185,2633,2734,1488,2238,3565,3114,3393,1636,2408,812,3275,1849,2013,1727,2224,3681,1600,2938,2498,2211,2918,3013,3227,2699,1875,2514,4000]),(74787,[2657,2351,2863,2386,3452,3206,2628,3325,2348,2285,2607,2736,971,2371,1098,1512,3071,2136,2025,1330,940,3648,1572,1524,2235,2709,2853,2018,1509,2677,3736,2008]),(72513,[3129,2385,4021,3675,966,2244,1474,2331,1929,2757,3705,1822,2333,1512,1963,1777,2214,2050,3117,2117,3554,2134,2588,1377,1602,1254,1753,1091,2031,3206,1902,2500])]
private def n5_6 : LNR := [(76949,[1889,2415,2274,2463,2638,3087,2702,2401,2730,2058,2872,1804,2358,1665,2742,2400,2468,2438,2351,2906,2424,1890,2420,2120,2553,2825,2487,2695,1964,1830,2470,2610]),(74877,[2739,3571,2762,2259,3212,976,2297,2865,2026,1421,1992,1688,1914,1878,1921,4024,1286,3308,3193,2285,791,1731,2749,1760,3006,1660,3650,2444,2609,3062,2018,1780]),(74014,[3469,1204,732,2611,1889,2377,2561,2999,1951,2283,1963,2536,1881,1394,3089,3300,2915,866,2319,1920,2770,2154,1605,4495,2379,1451,3668,2161,2510,1862,2689,2011]),(69875,[2144,1595,1422,1839,2104,2328,1536,1363,2344,1667,3362,2721,1621,3594,3394,1326,2554,2910,1214,1036,1641,1231,3552,2044,3054,1924,1866,2268,2945,2852,1971,2453]),(76573,[2015,1450,1840,2487,2931,2521,1392,2799,4412,2809,1755,2662,2997,3873,1337,3031,1469,2207,3073,2807,3258,2168,3195,1551,2120,2050,1970,1786,1688,1932,3495,1493]),(76150,[2664,2590,2925,2282,2237,2756,3811,2450,1417,1703,1833,2581,3962,4011,3143,1599,1003,1763,2295,2015,3068,2167,1122,2049,1605,3598,3424,2353,2246,2246,1463,1769]),(74973,[3202,1548,3280,3825,1504,3027,1631,2322,1348,3467,3288,1498,2149,1967,2000,2290,1871,2162,3704,2324,2541,2670,2360,1492,1982,1830,1426,1816,3240,2214,1556,3439]),(75555,[2566,2550,2727,2281,3918,3498,2507,2637,1889,1938,3192,3128,1173,2242,841,1269,2386,1631,2206,2380,864,4286,1316,2372,2874,1867,2525,2013,2106,2712,3295,2366])]
private def n5_7 : LNR := [(78222,[2818,2513,2587,2732,2646,2707,2966,2811,2662,2256,2127,2141,2458,1634,2670,1960,2720,2252,2202,2958,2121,1879,2926,2833,2327,2725,2065,2649,2463,2024,2124,2266]),(78654,[3011,2798,2731,606,2181,2157,3137,1363,2536,4249,3147,3058,1609,2223,927,3162,1825,1605,1831,2484,3633,1557,2901,2619,2053,2945,2058,3478,2584,2595,2216,3375]),(69777,[2925,399,1218,2423,2022,2614,1754,2177,2815,2600,2207,2334,2324,1062,2933,3293,1707,1278,2650,1399,2634,2733,1367,3679,2184,1174,3016,3072,2513,2174,2208,889]),(74401,[1859,2090,1871,2558,1206,2732,1431,2350,1688,1996,3528,2603,1950,3791,3128,1744,2366,3113,1398,1341,1555,1123,3899,2005,3231,2919,1973,3032,3563,2871,2493,994]),(80672,[1902,1652,1917,3381,3743,2386,1994,3057,3271,3006,1571,2925,2953,3601,1877,3082,2138,1877,3325,3160,3829,1721,3703,1398,2916,2038,1961,1336,1887,1631,3487,1947]),(79948,[1809,2654,2378,2915,2821,2926,2566,2313,1987,3879,3012,2706,3990,2607,2358,3433,2825,4265,1018,2583,1737,3139,1693,3101,2850,1916,1763,1968,1083,2247,1179,2227]),(87120,[2559,3050,3942,2116,2897,2103,1836,3426,3547,1502,2601,2488,3113,3156,3217,2620,3528,2191,1678,1472,3258,4035,3079,2561,1994,1212,2426,3912,3172,3188,2211,3030])]
private def n5_8 : LNR := [(78429,[2434,2359,2298,2578,2674,2509,3360,2481,2372,2331,2600,1722,2644,2297,2657,2030,2125,3109,2392,2259,2451,2161,2836,2772,1886,2637,2209,2713,2282,2019,3036,2196]),(78915,[1516,4000,2950,2333,3003,1521,3544,2016,2174,1998,2122,2163,893,1880,2481,4093,2185,3264,3178,2878,1765,2400,3133,1852,2801,1685,4023,1428,3505,2954,1763,1414]),(72011,[1269,2918,2526,3276,2033,1482,1850,2563,3276,1401,995,2905,1557,1522,2750,1881,1888,3108,1598,3119,2849,1493,265,2341,2202,2550,1270,2636,2968,3030,3253,3237]),(72361,[1556,2393,2243,2422,2529,2723,1481,2309,2116,1445,906,3096,1546,2397,2379,1892,1400,3548,2617,2977,2267,2196,1261,2905,1834,2255,560,2623,3603,2874,2387,3621]),(79067,[2696,2888,2226,3452,2894,2703,2878,1999,2305,1273,2317,3085,2880,3814,2270,1251,2013,1875,3388,2096,3344,1992,1297,2483,2129,3877,3731,2810,2080,2547,426,2048]),(76782,[3033,2678,3233,867,946,1659,1751,1273,1872,2714,690,2549,3125,2018,3001,2069,3788,2871,3946,2211,1600,2675,2501,2549,3204,3060,2640,2765,1229,2275,3695,2295])]
private def n5_9 : LNR := [(77653,[2172,1997,2445,2320,2539,2990,2669,2422,2458,2161,2571,2073,2071,1859,2512,2638,3270,2490,2506,2921,2618,1766,2395,2333,1989,2826,2283,2755,1906,2781,2200,2717]),(73078,[1927,3584,1688,1544,2615,1651,2555,2150,2490,2187,1898,958,1876,2401,1897,3141,2004,2502,3387,3410,804,2364,3060,2704,2282,1127,3493,1394,2940,3362,1368,2315]),(68631,[656,3117,1924,2646,1351,1935,1923,3398,2918,1940,1081,3219,1501,2008,2164,1336,995,3116,2429,2770,2405,2127,1094,2051,1777,1658,1125,3448,2531,2081,2565,3342]),(81055,[2332,1295,1772,2473,3103,1965,2316,3258,3595,3076,1986,3197,2795,3586,2109,2618,2484,2184,3403,3623,3418,1992,3040,2115,3155,2604,1784,502,1846,2113,3361,1955]),(87090,[1558,2189,3038,1307,2947,2128,2529,3905,3422,2009,3218,1952,3542,2686,3440,2739,3344,2146,2275,1846,3145,4454,2603,2551,2781,2212,1902,3062,4099,2444,2110,3507])]
private def n5_10 : LNR := [(78338,[1709,1886,2756,2621,2678,3185,2919,1892,2368,2148,2569,2317,2441,2065,2418,2633,2717,2620,2794,2864,2353,2217,2633,2442,2082,2324,2359,3191,2363,2077,2254,2443]),(73915,[2096,3925,2169,1322,3156,1110,2929,2711,1916,2479,2114,1127,2862,1830,2740,2849,1724,2911,2952,3143,1200,2184,3064,1690,1714,749,3612,2114,2821,3068,2163,1471]),(70128,[2183,1289,1852,2000,1522,2404,1966,1443,2017,2363,2562,2960,1086,3632,3845,1320,2527,2382,879,1710,1299,1442,3850,1737,3513,1889,2674,2457,2572,2359,1744,2650]),(72301,[2259,1739,2575,2489,3050,2383,2060,3009,1525,2476,3114,2500,1664,1969,853,1488,2599,1797,1477,2427,914,3940,1341,1396,2187,3180,3692,2741,1291,2639,3523,2004])]
private def n5_11 : LNR := [(81716,[2330,2190,2607,3088,2827,2534,3562,2305,2628,2408,2824,2280,2293,1953,2561,2238,2298,3035,2469,2503,2334,2181,2624,2846,2592,2671,2453,2891,2317,2472,2882,2520]),(77716,[3090,1539,1009,2236,1562,3652,2044,2316,3444,2935,2664,2727,2522,1196,3208,2813,2630,1828,2744,2408,2987,2503,656,3359,2490,1220,3642,2696,3544,2456,2623,973]),(75377,[3834,2400,4133,3353,1350,2617,1374,2591,1660,3141,3544,934,2489,1122,2142,2003,1573,2464,3352,2233,2891,2422,2252,1254,3139,2417,1354,1363,3153,1690,2143,2990])]
private def n5_12 : LNR := [(77188,[2215,2536,2356,2180,2405,2793,2544,2419,2682,2417,2594,1325,2187,1847,2711,2161,2998,2653,2536,2636,2716,1874,2745,2504,2230,2970,2381,2612,1792,2267,2455,2447]),(76957,[2900,2418,1699,2744,3018,2538,3336,1587,1559,2221,1467,1813,2764,3921,2874,1685,1023,2230,3032,1768,3379,3364,2252,2776,1238,3603,3232,2029,2029,3217,790,2451])]
private def n5_13 : LNR := [(78920,[2287,2673,2084,2872,1924,3079,2746,2259,2632,2232,2517,1803,2114,2590,2149,2564,3127,2166,2504,3150,2564,2557,2881,2582,2466,2503,2556,2710,2392,1918,2295,2024])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 32 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2414 186476672 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2414 186476672 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2414 186476672 cN5 5 9 = true := by decide
private def leafMasks : List Nat := [114653,114159,245479,114423,114173,1097694]
private def leafWits_10 : List Nat := [311232,207232,212033,316033,962,21122,148928,44928,252129,356129,112035,206436,148933,208037,44132,255331,21121,335524,21123,233120,149696,149700]
private def leafWits_11 : List Nat := [404035,356933,310436,416037,148132,47331,61441,61443,167844,65440,45696,357700,427717,330917,132834,252097,151299,171843,112962]
private def leafWits_12 : List Nat := [155877,247077,236834,356097,47299,27523,27522,202562,419269,252901]
private def leafWits_13 : List Nat := [222722,44901,315269]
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
     gridClassifyH1 G == 1 && 1427 <= gridSumSq G && gridSumSq G <= 99999 then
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 6)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 512 654 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 1536 1955 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 16384 19183 40 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 768 1056 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 2618 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 5 =>
    have hlt : ∀ p ∈ cP5, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 5) = gridOfPts cP5 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP5 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP5 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 2414 32 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 6 => omega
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
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 1)
    (hlo : 1427 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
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
      gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 1 →
      1427 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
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
  have hφ_cls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 1 := by
    rw [hφ_supp, gridClassifyH1_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1427 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 99999 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_ml4 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi
private lemma orbPop_eq_14 : ∀ oid : Fin 6, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 1)
    (hlo : 1427 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 99999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 1) &&
      1427 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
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
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 1)
    (hlof : 1427 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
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
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 1)
    (hlof : 1427 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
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
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hL1 hSsqLo
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hml4 : maxLineF S0 ≤ 4 := (maxLineF_le_iff S0 4).mpr fun d hd r => by
    rw [lineCount_filter_eq]; exact hml4_raw d.1 d.2 r (dirListF2_ne_zero d hd)
  have hcls : gridClassifyH1 (gridOfSet S0) = 1 := by
    unfold gridClassifyH1
    have h3 : 3 ≤ gridMaxC4 (gridOfSet S0) := by
      rcases hL1 with ⟨d, hd, h3d⟩
      have h3' : 3 ≤ (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 4).card := by
        simpa only [S0, lineCount_filter_eq] using h3d
      have hle := card_eq4_le_gridMaxC4 S0 d (by simpa [dirListF2] using hd)
      omega
    rw [if_pos h3]
  have hssq_lo : 1427 ≤ gridSumSq (gridOfSet S0) := by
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
end Support14H1L1S3Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 :=
  Support14H1L1S3Proof.solution_aux
