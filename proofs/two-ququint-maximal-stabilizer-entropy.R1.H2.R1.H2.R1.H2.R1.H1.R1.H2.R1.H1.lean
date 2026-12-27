import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
namespace Support14H1L2S1Proof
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
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,2,3,4,5,6,7,8,10,11,13,15,16,17]
private def cSh0 : List (List Nat) := [[11,1,1,0,2,3,4,5,7,8,10,7,11,10],[1,11,0,1,5,6,2,3,10,11,8,9,8,7],[1,0,11,0,4,5,6,2,9,10,7,10,9,8],[0,1,0,11,3,4,5,6,8,9,11,11,10,9],[2,5,4,3,11,0,1,1,2,3,5,7,8,9],[3,6,5,4,0,11,0,1,6,2,4,11,7,8],[4,2,6,5,1,0,11,0,5,6,3,10,11,7],[5,3,2,6,1,1,0,11,4,5,2,9,10,11],[7,10,9,8,2,6,5,4,11,0,1,2,3,4],[8,11,10,9,3,2,6,5,0,11,1,6,2,3],[10,8,7,11,5,4,3,2,1,1,11,4,5,6],[7,9,10,11,7,11,10,9,2,6,4,11,0,1],[11,8,9,10,8,7,11,10,3,2,5,0,11,0],[10,7,8,9,9,8,7,11,4,3,6,1,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(4,8,11,20000),(4,9,12,20000),(4,8,11,20000),(4,9,12,20000),(5,6,10,20000),(5,8,12,20000),(5,8,12,20000),(5,6,10,20000),(5,6,10,20000),(6,10,11,20000),(6,10,11,20000),(5,6,10,20000),(7,10,12,20000),(7,10,12,20000),(4,8,11,20000),(5,8,12,20000),(5,11,12,20000),(5,11,12,20000),(4,8,11,20000),(5,8,12,20000),(4,9,12,20000),(1,9,12,20000),(1,9,12,20000),(4,9,12,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(6,10,11,20000),(5,11,12,20000),(1,9,12,20000),(5,11,12,20000),(1,9,12,20000)],[(6,9,12,20000),(6,9,12,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(7,8,12,20000),(4,10,12,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,11,13,20000),(4,11,13,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(4,11,13,20000),(4,11,13,20000),(7,8,12,20000),(7,8,12,20000),(6,9,12,20000),(7,9,13,20000),(6,9,12,20000),(7,9,13,20000)],[(7,8,11,20000),(7,8,11,20000),(4,8,13,20000),(4,8,13,20000),(5,10,12,20000),(5,10,12,20000),(6,10,13,20000),(6,9,11,20000),(6,10,13,20000),(6,9,11,20000),(5,10,12,20000),(6,10,13,20000),(6,10,13,20000),(5,10,12,20000),(7,8,11,20000),(4,8,13,20000),(7,8,11,20000),(4,8,13,20000),(6,9,11,20000),(6,9,11,20000)],[(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,10,11,20000),(5,10,11,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000),(7,9,11,20000),(7,9,11,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(7,9,11,20000),(7,9,11,20000),(4,9,13,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[],[],[(9,10,13,20000),(9,10,13,20000),(9,10,13,20000),(9,10,13,20000)],[],[],[],[],[],[],[]]
private def n0_0 : List (Nat × List Nat) := [(50156,[2322,1962,1960,2162,1231,1596,1587,1251,1693,2227,1938,2050,2216,2312,2161,1921,1928,1952,2106,1998,2008,1863,1844,1802,2315,1751]),(47865,[2518,2225,1926,1007,2568,1603,2648,2454,925,3220,1440,1511,2327,1944,1604,1861,2254,759,1971,1584,1606,1283,1488,2840,1120,1179]),(50256,[2833,2346,2293,562,1853,2309,2062,2813,1262,2645,1734,1757,2232,1947,1476,2044,2289,1428,2153,1367,1748,887,1821,3374,1665,1356]),(52984,[1401,2001,1976,2147,2153,2066,926,2518,1453,1153,2563,1949,3258,1921,2359,2674,3101,2455,2603,1825,1095,3015,1648,1826,1140,1758]),(54670,[2081,734,1954,1894,2455,2709,2375,1423,3607,1765,1228,1277,2962,2996,2176,2143,2791,1108,1801,1579,2790,2157,2602,1981,2116,1966]),(59952,[1592,2916,3125,2453,2379,1888,2811,2361,1624,2061,1996,2814,3401,1599,1638,3372,1553,1810,2055,2666,3077,1906,1681,1686,2931,2557]),(56486,[3158,2104,2294,1195,2330,1609,2476,2228,1947,1964,2586,1264,1361,2112,3250,2214,1695,2092,1435,3697,2039,3232,2265,2132,2054,1753]),(51395,[1648,2336,1463,1705,2882,1914,968,1564,2814,2909,1511,2958,2391,1631,1375,467,1078,2357,1886,2244,1796,2842,2487,2571,1722,1876]),(52673,[921,2375,2502,1884,1080,2521,2716,2333,2929,1896,1607,2945,1004,2193,2785,1531,1677,1237,3017,1612,855,2183,2065,2089,2685,2031]),(50413,[1507,662,1663,2579,2433,1404,1264,2367,2194,2680,1329,1565,966,1303,2691,2461,1960,3192,3023,1920,2692,1073,1564,2233,1466,2222]),(52013,[3126,1746,2054,2515,2788,2815,2382,793,1387,1170,2394,2417,1051,2057,1186,2599,1255,1652,3043,1614,1613,2282,2216,1832,1303,2723]),(52154,[1568,2340,1839,2323,759,1608,2898,2897,3383,1670,1701,2928,1041,1856,2003,1668,2433,1104,3045,2027,1181,2449,1249,1995,2356,1833]),(48994,[2016,2372,2060,2511,1445,1897,2171,2248,2106,1535,3073,426,2516,585,2323,571,1679,1493,1890,1888,2128,1176,2865,1430,1778,2812]),(50716,[3093,1263,2666,2550,2985,2328,1934,1775,1348,1613,2554,2104,819,2250,813,2340,1485,1898,2667,415,1838,2498,2063,1294,2147,1976])]
private def n0_1 : List (Nat × List Nat) := [(48239,[2178,1704,2260,1684,1183,1717,1682,1686,1846,2045,2010,2037,2069,1684,1884,1829,1905,2199,1678,1666,1700,2006,1389,1811,2299,2088]),(52771,[1589,2372,1251,1951,1837,2046,986,2330,1464,1230,2007,2073,3298,2129,2578,3010,2775,2325,2605,1903,1021,3022,2259,1531,1242,1937]),(50223,[2571,2155,1804,509,1891,1932,2200,2850,1209,3249,2077,1776,2145,2298,899,1965,2575,1169,2604,1976,2096,902,2106,2451,1628,1186]),(51674,[2182,2818,1676,1550,3180,1460,1157,1446,3046,2076,1483,2649,2337,1599,1242,488,1346,2390,2062,2456,1986,2741,1800,2904,1754,1846]),(42550,[889,1858,1567,1227,2485,1597,1655,1529,1194,529,1568,1900,1171,1876,1911,1325,2486,1507,1313,2578,2448,1233,2334,943,2076,1351]),(53796,[1532,122,1531,1513,2526,2333,2545,1585,3025,2247,2414,1821,2705,2455,1718,2268,2968,1264,1413,1228,2455,2506,2403,2203,2411,2605]),(57817,[1670,2549,2655,2304,2639,1495,3130,2532,1563,1391,1994,3099,3435,1177,1959,3066,1290,2174,1906,2202,2855,1725,1543,2096,2903,2465]),(52018,[3424,1681,2011,3214,2456,2165,1897,1011,1427,1196,2673,2429,1072,2197,1127,2731,1191,1308,2778,1564,1387,2227,2231,2328,2068,2225]),(51257,[2179,2785,1203,2225,1482,2078,2801,2321,2133,1886,3367,1238,2343,1825,2779,585,1043,1958,2058,1259,2419,1200,2434,1316,1305,3035]),(48882,[1292,897,1584,2720,2461,1345,1299,1901,2114,2644,1375,1503,1155,1205,3068,2826,1505,2818,2839,2118,2264,1175,1330,2320,1007,2117]),(57092,[2125,2775,1968,3175,2415,2706,1075,2535,1687,3160,1926,1982,1281,2862,1687,2323,3169,2446,1120,1952,2008,1576,1729,1577,2761,3072]),(50003,[1665,1344,1165,1983,1927,1610,1551,2444,2884,2054,1913,907,958,1354,2011,3432,1271,2952,2535,2813,2672,1580,1142,2554,1627,1655]),(53400,[1061,2730,3151,2012,1329,2128,2960,1962,3339,2206,958,2320,1046,1729,2537,2056,2047,1550,2716,1794,642,2024,2870,1920,2464,1849])]
private def n0_2 : List (Nat × List Nat) := [(48376,[2220,1910,2001,1833,1403,1561,1796,1235,1988,2187,2029,1888,2131,2156,2150,2041,1653,1859,1640,1950,1801,2014,1353,1742,2106,1729]),(51576,[1540,2120,1999,1925,1485,1475,1162,2595,1458,1197,2374,2099,2974,1939,2169,2879,2921,2326,2102,1747,802,3117,2422,1886,816,2047]),(55912,[2510,487,2445,1603,1727,2177,1788,3180,1498,2454,2721,2081,1533,2371,2768,1735,1355,2118,1625,3433,2122,2969,2669,2136,2483,1924]),(50914,[1761,2508,1669,2313,2844,1421,785,1646,2921,2256,1697,2180,2271,1626,774,926,1159,2519,1984,2330,1982,2533,2592,3049,2040,1128]),(43928,[1045,1922,1889,1650,2263,1719,1779,1704,1344,553,901,2204,1206,1964,2047,1624,2349,1637,822,2322,2589,1287,2763,1151,1939,1255]),(55407,[2534,735,1117,2040,2738,2085,2185,1436,3088,1370,2153,1693,2670,2353,2591,2079,3119,1156,1831,1374,2938,2079,2293,2697,2767,2286]),(54945,[1748,2913,1722,3252,2105,3091,1685,2278,1879,3146,1798,1990,1399,2914,1784,1981,2627,2077,401,2046,1627,1690,1516,2057,2098,3121]),(51391,[3079,1899,1995,1877,2273,2293,2433,1176,929,1419,2417,2483,593,1974,864,1915,2129,1815,3139,1438,2075,3038,1634,1828,1762,2914]),(53490,[857,2912,2560,2701,1256,2058,2750,2516,2823,1906,1640,1948,936,3004,2675,1778,1837,994,3274,1226,1975,2380,1812,2199,2382,1091]),(51017,[2431,1911,2179,1921,2386,2604,2494,568,1174,1127,2362,1964,1011,2533,552,2457,1726,1905,3009,2466,1550,2333,2146,1949,1434,2825]),(54814,[2121,2531,1636,3305,2019,2105,2107,2353,1947,3172,2252,1652,1220,2631,1406,2471,2973,2560,410,2083,1159,1564,2386,1963,2427,2361]),(49305,[2070,907,1050,2176,1790,1465,2021,2891,2730,2541,982,2266,1315,1175,2152,2694,1583,2822,2752,2077,2543,1333,1068,1635,802,2465])]
private def n0_3 : List (Nat × List Nat) := [(49497,[2251,1961,1944,2035,1692,1516,1568,1515,1853,2368,1972,2396,2209,1777,2378,1647,1806,1638,1903,2103,1606,1877,1587,1665,2298,1932]),(59462,[1638,2704,2697,2463,2546,1790,2836,1923,1159,1639,2117,3008,2733,1114,2452,2497,2187,2352,2183,1599,3451,2298,1635,3037,3280,2124]),(58027,[3017,1453,2193,1228,2718,2616,2660,2764,2097,2032,2647,1868,1572,2470,3341,1811,1284,2401,1325,3515,1839,3204,2195,2041,2387,1349]),(52143,[1785,2688,1380,1829,2722,1323,938,1765,3257,2182,2089,2277,2082,1944,782,1315,1171,2576,1969,2263,2323,2580,2833,2812,2022,1236]),(44688,[1538,2311,1930,609,1792,2146,1845,1302,1881,809,1062,2817,1125,2013,1983,2129,2222,2168,564,1591,2784,1437,2605,723,1645,1657]),(48116,[1490,1137,1766,2049,1651,1512,1436,1947,1578,2536,593,1202,1216,1724,2884,2976,965,2841,2390,1650,2551,1371,1897,2566,1422,2766]),(54284,[1647,2868,1901,3181,2436,2517,2197,2395,1645,2643,1298,1862,1518,2937,1489,1833,2769,2429,621,2615,834,1582,1224,2400,2134,3309]),(50319,[2079,2610,2362,1644,2056,1439,2445,2398,2489,1180,3374,696,2575,2143,2369,1140,1199,2560,1973,886,2010,869,1706,1139,1793,3185]),(52887,[1722,2313,2178,2599,1673,1595,2908,2192,2313,2296,3069,1303,2499,1774,2381,909,1395,2372,1915,1811,1722,1035,3681,1190,1143,2899]),(52633,[3478,1565,1995,2988,2170,2410,2024,2006,1359,1587,2261,3101,1198,1987,720,2334,1215,1317,2747,1796,2313,2329,2327,1576,1243,2587]),(50829,[1764,2658,2042,3283,1759,2672,1479,2503,1647,2452,1837,999,1084,1645,1330,1523,3021,1837,536,2543,1972,2288,939,2373,2141,2502])]
private def n0_4 : List (Nat × List Nat) := [(48582,[2126,1899,2109,2092,1749,1745,1897,1894,1782,1545,1375,1607,2169,2092,2194,1898,1704,2355,1793,1897,1585,1937,1501,1660,2418,1559]),(51129,[808,2379,1482,2312,1499,2632,1191,2343,1567,1382,2636,2159,3015,2185,2653,2818,2284,1836,2125,1700,1083,2756,2270,1997,607,1410]),(49404,[2883,2355,2192,627,1970,1869,2653,2406,1593,2251,2101,1873,2380,1750,1079,1812,2495,1722,2036,1755,1516,315,1796,3206,1587,1182]),(48669,[2537,2124,1313,1155,2121,2836,2451,2784,783,3119,1096,1317,2402,1640,1452,1923,1860,758,2296,1910,1426,1026,2301,2618,1906,1515]),(52412,[2589,568,610,2074,1931,1928,3161,2323,3605,1588,1484,1774,2453,2521,1757,1847,2863,950,1958,1551,2594,2633,1552,1687,2090,2321]),(56012,[1703,2797,3132,2771,2291,2099,1817,2453,1365,2286,2165,1674,2925,555,1769,2576,1438,1362,1841,2000,3843,2523,1570,2072,2904,2081]),(49233,[1350,2371,1035,1404,2520,1512,1772,1056,3079,2570,1667,1742,2305,1420,356,1739,882,2578,2103,2715,1874,3261,2241,2362,1859,1460]),(51452,[902,2031,2796,1472,1569,1945,2248,2094,3033,2116,2164,2981,729,1698,2632,1701,2300,1064,2915,1583,627,1924,1709,2041,3082,2096]),(52489,[1746,944,1846,2629,2533,1523,1818,2015,2267,2959,1372,1718,1004,1075,3074,2631,2333,3541,3261,1795,2679,914,1782,2163,943,1924]),(56298,[1749,2905,2080,3147,2313,2650,1545,2441,1807,2538,1790,1910,1611,3209,1308,2282,3070,2425,612,2765,1315,1370,1449,1963,2302,3742])]
private def n0_5 : List (Nat × List Nat) := [(47998,[1884,1709,2262,1814,1692,1929,2147,1761,1660,2134,1761,1663,2053,2026,1809,1953,1438,2106,1687,1249,1832,2290,1509,1791,2195,1644]),(52743,[1571,2385,1490,2153,1870,2916,1695,2180,1650,785,1999,1734,3259,1651,2460,2999,2564,2539,2358,1780,482,2678,2265,2239,1321,1720]),(51285,[2752,2167,2175,676,1426,2229,1855,2426,1107,3108,1502,1872,2391,2191,1412,1962,2355,1840,2794,2114,1791,363,2569,2981,1891,1336]),(41420,[1719,1871,2031,1681,1664,1977,973,2121,1386,665,1121,1929,1192,418,1695,1365,2393,740,810,2524,2368,1542,2350,875,2029,1981]),(54723,[2448,828,1460,1927,1755,1948,2646,862,2933,1962,1154,1219,3250,2819,2261,2050,3146,1532,1789,1995,2731,2249,2572,2265,2343,2579]),(55702,[2741,1589,2563,1679,2177,901,3186,2491,1868,2746,2460,1746,1087,1873,3000,2322,2029,2175,943,2872,1253,2901,3446,1894,1932,1828]),(51436,[2120,2381,2216,1943,1727,1753,2122,2492,2434,1630,3817,638,2389,1848,1992,829,1405,2417,2147,1767,2353,990,2232,1181,1724,2889]),(54276,[1085,2762,2541,2501,856,2151,2821,2760,3213,1486,1569,2759,843,2701,2342,1168,2206,1416,3185,1796,1617,2256,1684,2233,2723,1602]),(49540,[1664,1317,984,2092,1726,1714,1060,2164,2107,2541,1526,1928,693,1258,3366,2973,1251,2880,2410,1605,2985,1436,1631,2668,1103,2458])]
private def n0_6 : List (Nat × List Nat) := [(49309,[2288,1826,1904,1955,1854,1865,2011,1481,1974,2372,1751,2065,2282,2026,2219,1940,1392,2094,1784,1644,1481,1865,1823,1394,2346,1673]),(54234,[1512,1929,2040,2636,1827,2531,1611,2611,1490,1471,1853,2158,3421,1968,2102,2510,3377,3145,2715,2020,1191,2846,2046,1183,1029,1012]),(51900,[1882,2363,1488,1943,2361,2226,569,1782,2332,2047,1232,2543,2609,2100,1250,215,1175,2592,2344,2286,2476,2939,2076,3267,2070,1733]),(42559,[1173,1731,1503,1353,1947,1737,1404,1345,1410,490,1636,2496,1297,1852,1676,1949,2241,1281,1368,3227,2524,871,2139,746,1784,1379]),(56109,[2121,2312,2594,2260,1781,1552,2440,3360,1711,1882,1191,3436,2868,963,1689,2973,1298,1612,1900,2018,3245,2410,1451,1533,2520,2989]),(50366,[2968,1824,2056,2581,2554,2259,2561,897,890,1515,1809,1762,648,2163,1121,1873,1848,1641,3214,1206,2040,2766,2444,1705,1370,2651]),(51788,[1576,2497,2173,2065,2021,2118,2518,2204,2296,1134,3730,1192,2357,2019,2390,632,1250,2742,1787,1252,2209,1222,2044,1466,1539,3355]),(53700,[1248,2831,2588,2075,797,2378,1996,2258,3345,1686,2138,2497,765,2617,2369,2097,2041,1399,3071,1470,1614,1745,1733,2590,3174,1178])]
private def n0_7 : List (Nat × List Nat) := [(49171,[2108,1987,2056,2538,1498,1752,2026,1575,1515,1808,2070,1810,2003,2097,2003,1616,1739,1922,1582,1865,2139,2084,1662,2362,2012,1342]),(53895,[1785,1667,2068,832,2235,2200,2421,2386,2148,2535,3196,899,967,2244,2150,2586,1386,2010,1461,3470,2182,3390,2170,2060,2037,1410]),(51267,[1225,2547,2107,1934,2887,1028,1177,1510,3214,2442,1828,2546,2130,1573,1053,734,1536,2052,2081,2345,1627,2676,2829,2760,1613,1813]),(54939,[2205,879,2838,1991,2248,2916,1522,1183,3100,1561,1850,1054,3058,1900,2164,2087,2929,1140,1765,1780,2787,2227,2444,2540,2381,2390]),(54129,[1734,2705,1488,2626,2186,2927,1689,2067,2030,2533,1938,1983,1719,3100,1702,2576,2323,2375,471,2434,1068,1338,1003,2386,2492,3236]),(51076,[3181,2149,1972,2395,2853,2206,2577,682,1370,1121,2124,2097,842,2190,1084,2760,1325,1823,3348,1718,897,2347,2024,1723,1704,2564]),(52716,[2195,2533,1287,2367,1493,1356,2819,2246,2156,1984,3241,1064,2879,2171,2647,781,1435,2010,2423,1733,1945,1142,2838,970,1781,3220])]
private def n0_8 : List (Nat × List Nat) := [(50889,[1935,1827,1565,2142,1439,1945,2180,1408,1759,2252,2479,2149,2095,1581,2091,1755,2192,2388,2113,2229,2056,1718,1647,1846,2302,1796]),(52443,[1460,2565,1842,1740,1980,2221,1415,1982,1624,1524,1682,1154,3208,2182,2105,3233,3027,2917,2577,1613,1181,2956,2234,830,1682,1509]),(50643,[2554,2364,1926,626,2031,2880,2423,2618,1458,2962,1808,1985,2254,1752,1363,1890,2446,1446,2171,1796,1686,704,2244,2890,1193,1173]),(56298,[2084,354,1978,2097,2811,2301,2311,1279,3407,1870,1904,1477,3089,2624,2308,1955,3362,1184,1986,1683,2781,1958,2301,2436,2527,2231]),(57538,[1463,2381,3329,2032,2582,1489,2605,2542,1339,2160,1848,2587,3412,1855,1506,3103,1537,1896,2118,2539,3263,1589,1746,1608,2855,2154]),(57262,[2916,1123,2900,1571,1800,1732,2533,2848,1761,1664,2749,1868,1517,2650,2975,1839,1822,2505,1483,3713,1632,3076,2262,2463,2066,1794])]
private def n0_9 : List (Nat × List Nat) := [(50570,[1714,1780,1813,2248,1754,1810,2161,1530,1843,2148,2647,2011,1962,2290,1798,2252,1754,2155,1777,1670,1832,1833,1810,2302,2336,1340]),(52303,[2858,2531,2317,657,1774,2702,1994,2480,2222,2458,1909,2589,2426,1631,1395,2150,2791,1785,2261,1990,1741,178,2187,2729,1463,1085]),(44489,[1566,1788,1788,1710,1574,1891,1744,2376,1691,0,1090,2694,1172,2290,1652,1908,1878,2101,503,1954,2952,1149,2609,1124,1903,1382]),(50478,[1980,40,1801,2121,2194,2034,2162,1861,2898,1709,1130,1437,3031,2531,2398,2370,2329,230,1440,1358,1981,2163,1977,2561,2066,2676]),(57709,[1762,2492,2458,1908,2650,2229,3036,2358,1473,1996,1965,2969,3236,425,2034,2634,1368,2084,1605,1938,3002,2643,1401,2300,3136,2607])]
private def n0_10 : List (Nat × List Nat) := [(51776,[2100,1786,1681,2379,1181,2074,2207,1752,1530,1947,2261,1961,2039,1885,1889,1767,2000,2474,1980,2033,2254,1884,2041,2368,2483,1820]),(57378,[3486,2069,1979,1249,2673,2163,2214,2636,1885,2132,2302,1721,1449,2021,3759,1563,1532,2308,1636,3586,1834,3266,2243,1898,2435,1339]),(49639,[1886,2241,1872,2081,2912,867,679,1774,2953,1994,1680,2717,2545,1984,684,411,1178,2645,1573,1972,1771,2545,2574,2972,1966,1163]),(42317,[979,1630,915,1560,2702,1535,1693,1676,1068,420,1169,2143,1151,2049,1978,1591,2380,1306,1569,2740,2084,1133,2098,739,2725,1284])]
private def n0_11 : List (Nat × List Nat) := [(50740,[1996,1940,2695,2139,1662,2249,2054,1555,1943,2332,1899,2106,2265,2062,2064,1858,1903,2118,1832,1929,2084,2037,1386,1596,1570,1466]),(52820,[1420,2513,1553,1402,1101,2237,831,2673,1509,1664,2236,2105,2847,2492,2333,2935,2368,2093,2259,1399,1676,3453,2516,2016,925,2264]),(48796,[3235,2745,1831,698,2516,1442,1943,2269,1622,2445,1826,1878,2276,1963,1719,2067,2152,1264,1992,1565,1408,544,1694,2924,1597,1181])]
private def n0_12 : List (Nat × List Nat) := [(50323,[1841,2089,2090,1764,1819,2088,1905,1239,2235,2495,2384,2291,1958,1728,2018,1927,2141,1631,1769,2161,2044,2112,1379,1684,1671,1860]),(51183,[1588,2884,1830,1733,1387,1525,1200,2252,1485,1674,1706,1567,2952,1895,2266,2827,2781,2384,2500,1236,1415,3387,2470,1199,1304,1736])]
private def n0_13 : List (Nat × List Nat) := [(51179,[1810,1757,2367,2055,1752,2130,1862,1487,1907,2513,2317,2626,2173,2032,2137,1763,2202,1868,1733,2001,2203,1807,1892,1602,1544,1639])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 2359296 1985 102445850 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 2359296 1985 102445850 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 2359296 1985 102445850 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,5,6,8,9,10,11,12,15,16,17]
private def cSh1 : List (List Nat) := [[11,0,1,1,2,3,5,6,7,8,9,7,11,10],[0,11,0,1,6,2,4,5,11,7,8,8,7,11],[1,0,11,0,5,6,3,4,10,11,7,9,8,7],[1,1,0,11,4,5,2,3,9,10,11,10,9,8],[2,6,5,4,11,0,1,0,2,3,4,7,8,9],[3,2,6,5,0,11,1,1,6,2,3,11,7,8],[5,4,3,2,1,1,11,0,4,5,6,9,10,11],[6,5,4,3,0,1,0,11,3,4,5,8,9,10],[7,11,10,9,2,6,4,3,11,0,1,2,3,4],[8,7,11,10,3,2,5,4,0,11,0,6,2,3],[9,8,7,11,4,3,6,5,1,0,11,5,6,2],[7,8,9,10,7,11,9,8,2,6,5,11,0,1],[11,7,8,9,8,7,10,9,3,2,6,0,11,0],[10,11,7,8,9,8,11,10,4,3,2,1,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(3,11,13,20000),(3,11,13,20000),(5,8,12,20000),(5,9,13,20000),(5,8,12,20000),(5,9,13,20000),(6,10,11,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(5,8,12,20000),(2,8,13,20000),(2,8,13,20000),(5,8,12,20000),(5,9,13,20000),(5,9,13,20000),(6,10,11,20000),(7,10,12,20000),(3,10,12,20000),(3,10,12,20000),(7,10,12,20000),(6,10,11,20000),(3,11,13,20000),(3,11,13,20000),(2,8,13,20000),(6,12,13,20000),(2,8,13,20000),(6,12,13,20000),(3,10,12,20000),(6,12,13,20000),(6,12,13,20000),(3,10,12,20000)],[(4,6,10,20000),(6,8,13,20000),(6,8,13,20000),(4,6,10,20000),(7,10,11,20000),(7,10,11,20000),(4,6,10,20000),(4,6,10,20000),(7,10,11,20000),(7,10,11,20000),(6,8,13,20000),(6,8,13,20000)],[(6,9,13,20000),(6,9,13,20000),(7,8,13,20000),(7,8,13,20000),(4,10,11,20000),(4,10,11,20000),(5,9,11,20000),(5,9,11,20000),(4,10,11,20000),(4,10,11,20000),(7,8,13,20000),(7,8,13,20000),(6,9,13,20000),(5,9,11,20000),(5,9,11,20000),(6,9,13,20000)],[(5,6,9,20000),(6,9,12,20000),(6,9,12,20000),(5,6,9,20000),(7,8,12,20000),(7,8,12,20000),(4,8,13,20000),(4,8,13,20000),(5,6,9,20000),(5,10,11,20000),(5,10,11,20000),(5,6,9,20000),(7,8,12,20000),(4,8,13,20000),(4,8,13,20000),(7,8,12,20000),(6,9,12,20000),(6,9,12,20000),(5,10,11,20000),(5,10,11,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : List (Nat × List Nat) := [(56069,[1975,1456,1938,1619,2224,1831,1309,1391,1966,1793,1682,1609,1883,1803,1912,1706,2209,1913,1260,1663,1669,1573,1716,2020,1345,2022,1889,2308,1669,1681,1587,1448]),(57525,[1705,1525,1611,2016,1738,3090,1949,2338,2613,1535,1064,1717,445,1421,2011,1981,1403,1447,1409,2454,2038,2278,2005,2378,1984,2290,2274,1153,988,434,2353,1878]),(56844,[1476,1773,2894,930,1032,1485,1325,1290,2052,1628,1721,2052,2106,1759,2408,2906,2237,1963,1548,2259,1274,2369,2075,387,2194,1622,2170,698,2373,1889,1926,1023]),(53476,[1491,2022,2962,919,592,1494,1109,509,2243,2013,1670,2097,2074,2042,1629,1744,1530,1261,1354,1549,1499,1962,3022,953,1998,2148,1778,595,1867,1902,1983,1465]),(65265,[2420,2606,1544,1780,2881,1828,1941,1804,1682,1899,2538,2176,1380,1994,1234,1629,1587,3221,2229,1595,2162,2435,2244,1332,2252,1782,2826,1856,2004,2657,2024,1723]),(56728,[938,1459,1699,2823,2267,946,2465,841,1074,1818,2179,1467,2129,655,1693,2480,1210,855,1042,1829,1833,1554,2351,1892,2560,2089,2456,2179,1627,2506,1015,2797]),(52900,[1214,2569,1817,1606,2003,534,1350,2017,1263,2516,511,1788,2050,1379,740,1196,2654,1951,2239,2318,1032,1988,1467,1764,1908,1506,1620,1823,996,855,1614,2612]),(52192,[1361,1730,795,1075,2001,1166,2362,2043,2076,1135,1622,2768,2458,1544,2586,805,910,1542,1744,1017,1559,1561,1709,1605,2261,1718,1883,1945,2353,650,1361,847]),(57480,[1610,2382,2307,1494,783,1470,3203,1902,1801,1531,2365,2117,737,2616,1689,1396,2316,1510,2236,2402,2031,1340,1214,2277,1280,2707,1138,2116,1675,2134,475,1226]),(52048,[2115,1529,2936,1437,1375,1452,1317,2294,1027,2645,1439,1109,1247,1518,1551,1242,262,1386,1655,1618,2392,1674,1339,1580,1390,469,2167,2462,2103,1840,2082,1396]),(49221,[1622,1277,796,1506,1406,743,953,1756,1874,982,1645,1748,1761,1516,1530,2438,1465,2151,1868,537,2464,2185,1033,2785,1241,1571,985,583,559,2920,1836,1485]),(61910,[1606,2719,2144,2258,895,1090,2139,2167,1871,1358,2910,2476,1532,2017,2038,1847,2488,1275,2715,2870,2125,1565,1614,2785,1176,2134,1347,2346,1984,1997,1510,912]),(57633,[2159,1543,2122,2684,1075,2981,1691,1700,965,1137,418,1941,2168,2710,1176,2395,1806,2046,2362,633,1348,1153,1865,2030,2002,1844,1651,1831,2931,1544,1419,2303]),(56807,[1974,1028,1372,2472,1680,1888,1509,2455,1711,2467,2584,938,1104,2258,2812,887,2683,1401,2064,1282,1475,807,1722,521,2472,2184,1253,1500,1428,2009,2685,2182])]
private def n1_1 : List (Nat × List Nat) := [(55364,[2393,1850,2100,1711,2095,1788,1606,1471,1741,1555,1818,1600,2164,1949,1846,1880,1957,1526,1534,1600,1754,1771,1505,1465,1358,1792,1900,1824,1039,1560,1708,1504]),(57283,[1804,1368,2153,2120,2036,2983,1234,2385,2329,1520,1663,2738,906,1099,1236,1469,1453,992,1030,2273,2132,2758,1545,2749,2326,2302,1631,981,1339,1169,1996,1564]),(53929,[405,1990,2345,1339,768,2025,1136,651,1765,1823,1385,1888,2014,2474,1882,2071,2063,1707,1233,1894,1775,2480,2262,529,1897,2127,1836,921,2447,2222,1622,953]),(52774,[1441,1819,817,1296,2185,1208,1685,2516,2090,1070,1527,2020,2577,1427,2497,828,1260,1126,1968,655,1247,1525,2251,1941,2363,2054,2623,1807,2261,1206,689,795]),(59371,[2658,2345,1555,1891,2568,1073,1655,1025,2477,987,2080,1813,742,1657,1033,823,1999,3051,1615,1952,2210,1653,1629,1244,2004,1672,2991,2012,3016,1616,2169,2156]),(54520,[1658,1613,1181,1122,2427,2170,2335,1720,2781,1905,2531,720,2077,1522,810,2364,1669,1403,2009,2074,493,2606,1664,1795,1128,686,294,1900,2510,1639,2018,1696]),(50168,[1127,2281,1435,1340,1559,1509,1088,1848,793,2261,1017,2084,1738,754,1324,843,2391,2594,2606,2008,837,2245,1579,1206,1739,1838,1231,1913,743,729,1053,2455]),(61395,[2102,1552,1778,2576,1028,2585,1998,1146,1609,2626,1239,2136,2539,2977,1517,2217,2000,1983,2760,831,1396,1457,1355,2836,1769,1226,2638,1550,2516,1297,1767,2389]),(58847,[1180,2296,2660,1977,1050,1315,2979,2602,1801,1877,2630,2220,1345,1579,1649,1506,2267,1882,2287,2021,1829,1193,1171,2503,635,2623,1911,2005,1751,2178,1335,590]),(52895,[2435,1050,2328,1688,1389,1874,1230,1427,1255,2568,963,1061,1455,1223,2008,744,569,1243,2330,2461,2235,1576,2338,1913,1460,939,1404,2509,1852,2777,1531,1060]),(53503,[2172,1451,3028,1414,1719,1469,1184,2231,751,1682,799,973,1257,1490,1908,1429,948,1643,1744,2373,2252,1099,2241,2276,2362,157,1302,2942,1842,1923,2203,1239]),(58425,[2250,2551,2071,1586,621,1080,2925,2411,1438,1882,2430,1677,969,2012,2385,1819,2231,1502,1998,2421,1538,1121,1128,2394,952,2952,1513,1756,2231,1874,1352,1355]),(59951,[2682,1332,1216,2352,747,2750,2068,2034,1205,2064,1427,2582,2693,2781,806,2805,1843,1921,2065,1490,1288,825,1765,1859,2083,1441,2350,1593,2466,1621,1706,2091])]
private def n1_2 : List (Nat × List Nat) := [(56181,[1673,1966,1790,1576,1646,2341,1567,1644,2010,1646,1715,1404,2227,1696,1782,1781,2275,1886,1435,1348,2141,1642,1656,1897,1507,1619,1959,2113,1351,1781,1565,1542]),(55179,[1657,624,1473,2237,1914,2553,1368,1909,2615,1686,1050,2257,433,1220,1784,1993,1939,1400,1143,2338,1530,2603,1487,2447,1565,2436,2040,1626,1434,595,2103,1720]),(52916,[1098,2743,1589,1820,1505,1205,1412,1782,1330,2820,654,2024,1921,948,1320,1151,1973,2532,2609,1999,1234,2112,1441,1188,1865,1668,1556,1675,655,1215,1221,2651]),(54860,[1892,2511,852,1121,2059,1039,1651,2182,2321,2079,1403,2517,2212,1722,2565,1248,927,1108,1976,887,1062,1361,1656,2000,2699,2217,2361,2136,1999,1297,1314,486]),(58855,[1216,773,1846,1948,2088,1252,3009,1371,1253,1821,2456,1552,2505,567,1975,1783,1747,1196,1012,1797,1259,2017,1831,1947,2511,1975,3042,2298,1625,2422,1813,2948]),(53801,[1591,2344,750,1251,2643,2320,2008,1605,2790,1881,2541,1110,1663,1435,1005,2484,1495,1083,2147,2047,770,1932,1621,1475,1194,768,732,1551,2522,1743,1236,2064]),(55000,[1347,1137,2015,2700,2687,1811,1544,1763,2113,2046,2055,1548,1450,2170,2574,1182,2356,1386,2242,1455,1778,0,2061,696,1679,1769,885,1059,1052,1988,2541,1911]),(59120,[2402,864,2285,2119,856,2923,2084,1377,1221,1848,1190,2328,2031,2573,1276,2154,1595,2258,3009,716,830,1118,2095,2288,2268,1885,1767,2107,2479,1370,1549,2255]),(55194,[1370,2270,2148,1146,979,1322,2175,2213,690,1666,3043,2029,855,2119,1233,1619,2380,1528,1994,2824,1836,662,1188,2642,692,2583,1860,2107,1913,1545,1253,1310]),(50923,[1887,1430,408,1407,803,682,1465,1705,1636,1345,1286,1237,1797,2525,1070,1872,1674,2174,1181,1369,1924,2090,1331,2320,1784,2102,845,993,1313,2744,2998,1526]),(55470,[2180,1302,2225,1458,2002,1718,1649,2042,313,2293,1252,1110,1588,2458,2284,1064,1305,659,2204,1868,2735,2800,1765,1962,1581,389,1628,2294,1917,1852,2251,1322]),(56873,[2107,2369,2321,2413,855,1230,3140,2529,1283,1469,2279,1638,1165,1863,2664,1985,2117,1738,1557,2080,1657,1755,1528,2251,286,2551,1073,1494,1892,1851,459,1274])]
private def n1_3 : List (Nat × List Nat) := [(57561,[2126,1883,2048,1263,2047,2108,1618,1660,1825,1518,1840,1369,2070,2044,2078,1898,2154,1889,1294,1760,2041,1634,1556,1946,2040,1617,1871,1935,1530,1508,1507,1884]),(53611,[1554,2123,1329,1109,2549,1872,1904,1936,2899,1637,2147,1394,1685,1468,779,2641,1528,1371,1543,2244,485,1637,1522,1443,882,803,905,2005,2641,1795,1788,1993]),(53551,[1417,2409,1848,1858,1665,1104,1892,1924,1456,2638,836,2008,2576,1177,1012,941,2226,2633,2401,2341,1227,2107,1731,1096,2043,1534,960,1939,420,405,1106,2621]),(59844,[2681,2465,1206,2184,2817,1622,2249,1349,1430,1749,2484,1346,599,1904,610,1475,1647,3004,1859,1563,2278,2227,2751,1031,2275,2056,2561,1493,1821,1855,1993,1260]),(57121,[991,1414,1425,2531,1689,1300,2712,742,1063,1751,2267,1163,2164,694,2131,2469,1529,921,1304,2234,1411,1710,1849,2011,2676,1879,2695,2171,1494,2519,1702,2510]),(50687,[1467,696,613,847,1370,530,1109,1847,1948,895,1743,1740,1764,1936,1609,2094,1544,2571,2062,1042,2230,1929,1296,2774,1578,1499,1174,947,1037,2783,1925,2088]),(55488,[587,1361,1736,2175,2489,2250,1739,2245,1761,2121,2417,1599,1296,2777,2637,897,1997,1172,2281,1399,1710,877,1397,665,1952,1391,1332,1099,1218,1731,2771,2409]),(57525,[2369,978,2322,2116,1453,2746,2063,1715,943,1688,1305,2531,2320,1990,674,1880,2122,1593,2630,547,1569,1315,1043,2142,1935,1582,2281,1225,3273,1711,1506,1958]),(56750,[2022,1189,1998,2473,2315,1387,1548,2175,2071,2178,2173,1584,1175,2426,2374,1396,2547,598,2340,1003,2113,900,1863,577,1300,2172,1114,1753,1221,1729,2415,2621]),(51864,[1860,1797,1263,2334,1242,667,1418,2326,1876,858,1523,1853,1945,1691,2248,2046,1557,2696,1244,705,2025,2346,979,2230,1283,1011,1053,455,1012,2838,1540,1943]),(59015,[2245,1532,2527,2210,1109,1453,954,2032,1522,2501,1640,1693,1178,1677,2359,1866,1023,1628,2374,2562,2607,2070,2057,2181,1996,96,1652,3068,2016,2185,2032,970])]
private def n1_4 : List (Nat × List Nat) := [(55955,[1823,1896,1808,1753,2009,1953,1250,1280,1811,1926,1846,1430,1971,2081,1784,1610,1956,2031,1212,1736,1970,1455,1545,2073,1649,2041,1588,2215,1666,1546,1375,1666]),(59732,[2117,1661,1772,2591,1587,2821,1484,2619,2443,1942,1557,1681,1025,1764,1956,1573,287,1582,1409,2824,1979,2161,1886,2923,1653,2795,1852,547,1577,960,2347,2357]),(52728,[1500,1291,2785,1082,868,1946,1370,435,1920,1191,1292,1398,2019,2292,2303,1613,1263,1955,2115,2498,1324,2235,2312,503,1275,2105,2174,823,2110,1979,1274,1478]),(60339,[1624,1496,1241,2211,1777,2681,1320,2522,2626,1701,1241,2271,693,1813,2104,1856,1492,1570,1293,2882,2114,2079,2306,2692,1590,2249,2276,1124,1622,1237,2013,2623]),(63756,[2471,1969,1501,2592,2052,1436,1526,1742,1847,1454,2836,2204,1120,2098,1184,1749,1695,3281,2118,1764,2048,2529,3005,1194,2132,1292,2347,2764,1990,2012,2386,1418]),(57277,[1141,1643,1463,2446,1735,1341,3004,603,1435,1345,1770,1624,1733,783,2254,2339,1175,1221,1247,1603,2100,1849,1792,1878,2316,2216,1564,2522,2022,2499,1677,2937]),(56173,[1838,1646,1207,1109,2372,2652,2589,2148,2596,1840,2464,836,2436,1679,724,2153,1515,1465,1788,2185,247,2197,1907,1663,1429,1308,187,2089,2276,1918,2045,1665]),(56400,[1621,2789,2216,1417,1079,1582,2519,2220,576,1095,2633,2088,1164,1769,1495,1858,2643,1118,2084,2603,1989,1345,1623,2194,1008,2620,1583,1611,1696,1544,1562,1056]),(53497,[2530,1416,1999,1305,1357,1780,1191,1996,1217,3070,1176,1285,984,1123,2036,1740,1299,718,1998,1894,2712,1697,1900,2074,1802,46,1763,2473,1943,2313,1589,1071]),(49000,[1430,629,991,1030,1299,433,1103,2072,1680,859,1907,1594,1739,1784,1199,2541,1810,2589,1406,996,2789,1812,1096,2158,1886,1419,1165,602,1172,2270,1817,1723])]
private def n1_5 : List (Nat × List Nat) := [(56701,[1509,2018,1634,1740,1626,2090,2086,1907,1725,1852,1639,1814,2238,1603,1860,1500,1770,1902,1334,1757,1777,1638,1713,1697,1024,1545,2091,1964,1626,2131,2258,1633]),(57111,[431,2015,2764,1459,1403,2248,830,1087,1493,1352,1790,1984,1747,2594,2406,1793,1711,1426,2523,2171,1552,3084,1986,179,1681,2223,2124,1198,1999,2270,1681,1907]),(57595,[1144,1375,2919,564,1523,1307,1512,1696,2290,1781,886,1612,2024,2458,2395,2630,1603,2039,1972,2457,1669,2312,1672,454,1671,2338,2219,840,2480,2618,1433,1702]),(53713,[1967,2610,712,1187,2211,1749,1687,2533,1676,1228,922,1679,2190,1447,2900,1244,1283,1206,1640,395,1381,1441,2662,1857,2328,2293,1381,2177,2510,1084,1020,1113]),(59209,[3025,2356,579,2154,1923,1185,1907,1319,1673,1742,2120,1477,735,2581,615,1294,2079,2728,1675,1442,1877,2522,2360,1013,2348,2351,2035,1858,1859,2509,2748,1120]),(59378,[1717,1194,1911,1763,1790,1266,2839,1111,1908,1585,2190,1597,1780,1496,2196,2520,1963,672,1583,1566,1676,1536,2698,1810,2467,1747,2740,2233,564,2392,1433,3435]),(56986,[2276,224,2198,2244,1044,2644,2346,1396,1039,1521,1448,2504,2352,1854,932,2225,2133,2227,2782,516,843,1371,1648,2354,1682,1717,2009,1798,2667,1092,1985,1915]),(55024,[1343,2062,2125,1783,818,1267,2847,2013,1302,1340,2568,2181,589,1964,1637,2460,2525,1617,1849,2432,2230,1010,1931,2029,756,2408,1393,1921,1872,1306,805,641]),(52053,[2316,981,2717,1574,1397,1980,1169,2133,813,2623,1715,879,1382,1491,1378,1361,612,1199,1499,1679,2894,2043,1605,1493,1841,623,1312,2818,2240,1458,1661,1167])]
private def n1_6 : List (Nat × List Nat) := [(57460,[1902,1688,1778,1264,2066,1883,1249,1716,1700,2145,1782,1805,1968,1582,2015,1641,1650,2184,1633,1449,2115,1659,1858,1914,1310,2127,1511,2108,1954,1910,1779,2115]),(57966,[1319,1116,1436,2128,1808,2865,2002,2715,2608,2185,1208,2291,1208,1899,1191,1992,1060,1481,1169,2449,2368,1940,2571,2434,1467,2547,2152,1111,561,1274,1632,1779]),(56143,[1940,2185,1202,1311,1972,2586,1877,2225,2538,1491,2162,1795,2488,1705,827,2601,1639,1651,1204,2756,586,1357,1690,1514,1365,550,791,2065,2462,1919,1691,1998]),(55127,[1962,2791,1830,2279,1689,857,2093,2124,1455,2478,605,1966,2179,1557,1907,1271,2294,2512,1745,1817,1338,2708,1357,1542,1802,1225,1062,1280,1065,948,781,2608]),(56926,[1681,2562,1003,1951,1651,1340,1243,2639,2484,1084,2024,2164,2484,1648,2648,928,1131,1102,2195,1146,1437,1572,2425,2100,2732,2275,2046,2112,2299,1525,596,699]),(47588,[1267,1288,871,1360,804,841,1028,1800,1774,378,1574,1528,1738,1635,1349,1830,1948,2328,1778,1048,2080,1396,960,2082,1478,1221,1658,1063,804,3068,2016,1595]),(53305,[1371,1486,1452,2548,1981,1888,1244,1908,2112,2163,2382,1231,1136,2122,2679,1497,2519,1301,1403,1416,1883,147,1052,373,2193,1439,1162,1089,1822,1214,2809,2283]),(60741,[2273,1304,1848,2793,1355,2743,2145,1154,1194,1860,866,2250,2159,2372,1749,2757,2078,2303,2553,602,885,1439,1386,2868,2037,1539,2062,1921,2705,1203,2550,1788])]
private def n1_7 : List (Nat × List Nat) := [(56957,[1782,1736,1711,1683,2147,1933,1550,1288,1618,1925,1729,1666,2244,2311,1853,1348,1998,2071,1234,1828,1723,1667,1891,2209,1470,1748,1672,1921,1775,1997,1488,1741]),(57585,[1444,1708,2610,2995,1840,1274,3083,1463,987,1425,2488,1458,1835,795,2799,2270,1003,1595,659,1266,1140,2225,1490,2059,1945,1672,1918,1761,1424,2387,1662,2905]),(55784,[1825,2349,1404,1857,2069,2505,1506,2445,2751,1006,2454,804,2442,978,1221,2008,1490,1404,2116,2042,624,1787,2339,1516,1156,1045,749,1970,2436,2106,1643,1737]),(51480,[1170,2601,2224,1863,1901,1138,1388,2396,846,1845,46,1232,1624,1337,880,1953,2100,2913,1770,2025,849,1085,1982,1594,2687,1419,1142,2155,1137,776,1364,2038]),(54493,[2544,1448,2258,1225,1165,2203,1622,1926,1004,2487,1019,1329,1614,977,1938,936,1226,906,1775,2210,3061,2077,1666,2016,2090,348,1502,2068,2188,2160,2186,1319]),(52383,[1996,820,913,1057,1121,604,838,1945,1929,919,2083,1525,1776,1690,1596,2554,2073,2468,2114,815,2290,2144,1491,2858,1794,1647,1171,978,592,2572,2293,1717]),(57012,[1540,1219,1722,2905,2649,1361,1415,1693,1883,2054,1976,2102,1853,1834,2513,1493,2831,913,2044,1471,2514,778,1618,488,1453,2050,869,1442,1773,1643,2974,1939])]
private def n1_8 : List (Nat × List Nat) := [(58242,[1884,1923,1875,1652,1823,1780,1522,1959,1767,2049,2045,1548,2331,1494,1561,1969,1784,1903,1561,1729,2380,1625,1413,1671,1570,2488,1841,1879,1811,1603,1964,1838]),(53131,[2073,720,1573,2348,1450,2495,1151,2256,2327,1187,1299,2074,587,1132,1555,1337,1688,1253,679,2576,1934,1950,2176,2315,1373,2230,2072,895,1649,907,1936,1934]),(55864,[749,1903,2293,1043,1145,2064,1230,1189,1496,1805,1063,1641,1845,2437,2462,2715,1975,1591,1569,1776,1377,3131,1907,468,1611,2037,2168,1397,2380,2275,1923,1199]),(58224,[2672,2581,961,2330,2868,1800,1952,822,1539,1497,2150,2159,675,2045,1145,2114,1278,2745,1846,1419,2464,2127,2077,864,1639,1245,2639,2021,1899,1686,1695,1270]),(57383,[899,1105,1978,2339,2003,959,3328,804,1516,1370,1805,1225,2182,823,1904,2231,1511,1196,1058,1988,2062,1694,2492,1826,2678,1778,2264,2311,1501,2421,1528,2604]),(52967,[1511,1993,1105,1018,2494,1884,1934,1790,2930,2084,2768,936,2091,1127,444,2431,1954,1086,2078,2556,587,2073,1413,1782,1392,513,802,1307,2338,1192,1532,1822])]
private def n1_9 : List (Nat × List Nat) := [(57174,[1829,1559,1766,1849,2337,1727,1337,1664,1569,1874,2010,1781,2344,2122,1617,1926,1700,1955,1380,1897,2102,1604,1582,1715,1432,2200,1650,2046,1853,1482,1497,1768]),(59593,[1956,1362,1519,2442,1606,2629,1446,2785,2290,1557,1062,1628,918,1322,2007,2064,1505,1719,1018,3031,1774,2431,1850,2464,1561,2642,2820,1138,1512,1027,2590,1918]),(54619,[2112,2325,672,961,2113,1347,1926,2270,2141,1590,1094,1954,2637,1417,2866,1435,1414,982,1957,859,1368,1441,1735,1813,2343,2120,2588,1834,2145,1213,1336,611]),(59898,[2460,2463,1251,2026,2747,1943,2268,641,1664,1645,2785,1849,777,1326,1009,1160,1785,3054,2309,1479,2565,2122,2506,1316,2101,1689,2315,1265,1988,1780,2244,1366]),(56848,[1022,1389,1828,1705,2069,1194,3073,970,1088,1757,2343,1720,1849,1140,1701,2278,1739,407,763,1285,1687,2197,2351,2006,2435,1714,2669,2540,1221,1913,1654,3141])]
private def n1_10 : List (Nat × List Nat) := [(58184,[2012,2070,1923,1633,2019,1843,1930,1713,1743,1729,1743,2012,2390,1727,1985,1894,1454,1836,1814,1988,2314,1389,1371,1354,1822,2018,1568,1751,1525,1664,2195,1755]),(53603,[1372,2323,1843,1809,1551,730,1796,1770,1570,2570,941,2170,2135,1100,1392,928,2504,2784,2409,2165,1246,2414,1784,1360,2017,1239,1338,1754,729,452,804,2604]),(50342,[1795,2031,893,722,1660,1212,1376,1647,1905,1482,1984,2598,2173,1257,2309,908,1042,1113,1047,775,1046,1410,2524,2035,2341,1978,1838,1747,2202,602,1511,1179]),(59088,[2265,2966,1265,1932,2180,1868,1989,790,2177,1135,2264,1396,1150,2089,1092,785,2141,2493,1631,1155,2492,2500,2292,1417,961,1467,2847,2222,2200,1748,2471,1708])]
private def n1_11 : List (Nat × List Nat) := [(57573,[1708,1536,1689,1650,1848,2094,1466,1839,1555,2159,2202,1620,1955,1890,2024,1793,2000,2301,1250,1802,1962,1519,1337,1795,2080,2036,1696,2014,1806,1839,1363,1745]),(56218,[2031,916,1748,2651,2426,2395,1079,2415,2442,1780,1254,1858,845,1954,1354,1555,1243,1147,1165,2896,1137,2686,1588,2713,1780,2601,2381,929,1087,1113,1566,1483]),(54167,[1327,2111,3132,925,1084,1838,889,354,2437,2339,1428,1680,1528,1806,2003,2317,1244,1810,1807,1726,1231,2042,2442,511,1977,2431,2041,699,1871,2384,1296,1457])]
private def n1_12 : List (Nat × List Nat) := [(55745,[1750,1944,1924,1559,1894,2031,1768,1464,1899,1640,1812,2102,2006,1823,1657,1852,1317,1758,1779,1681,1920,1530,932,1633,1579,1810,1973,2271,1200,1724,1834,1679]),(57961,[1261,1228,2176,2114,2141,2619,1719,2830,2644,1753,740,1966,1030,1756,804,990,1645,1179,1368,2226,2064,2308,1721,2660,2203,2611,2049,1117,1411,1740,1977,1911])]
private def n1_13 : List (Nat × List Nat) := [(54667,[1879,1725,1837,1376,1921,2062,1908,1387,1667,1389,1723,2095,1969,2005,1935,1286,1509,1814,1596,2035,1470,1544,1163,1738,1712,1584,1505,1964,1279,2068,1810,1712])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 1536 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 2359296 1749 97888032 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 2359296 1749 97888032 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 2359296 1749 97888032 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,6,7,8,9,10,11,13,15,16,17]
private def cSh2 : List (List Nat) := [[11,0,1,1,3,4,5,6,7,8,10,7,11,10],[0,11,0,1,2,3,4,5,11,7,9,8,7,11],[1,0,11,0,6,2,3,4,10,11,8,9,8,7],[1,1,0,11,5,6,2,3,9,10,7,10,9,8],[3,2,6,5,11,0,1,1,6,2,4,11,7,8],[4,3,2,6,0,11,0,1,5,6,3,10,11,7],[5,4,3,2,1,0,11,0,4,5,2,9,10,11],[6,5,4,3,1,1,0,11,3,4,6,8,9,10],[7,11,10,9,6,5,4,3,11,0,1,2,3,4],[8,7,11,10,2,6,5,4,0,11,1,6,2,3],[10,9,8,7,4,3,2,6,1,1,11,4,5,6],[7,8,9,10,11,10,9,8,2,6,4,11,0,1],[11,7,8,9,7,11,10,9,3,2,5,0,11,0],[10,11,7,8,8,7,11,10,4,3,6,1,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,6,9,20000),(6,10,12,20000),(6,10,12,20000),(6,6,9,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(6,10,12,20000),(6,12,13,20000),(6,12,13,20000),(6,10,12,20000),(6,12,13,20000),(6,12,13,20000)],[(3,8,10,20000),(3,8,10,20000),(4,9,12,20000),(4,9,12,20000),(6,10,11,20000),(6,8,13,20000),(6,8,13,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(3,10,12,20000),(3,10,12,20000),(4,9,12,20000),(3,8,10,20000),(3,8,10,20000),(6,10,11,20000),(7,10,12,20000),(3,10,12,20000),(3,10,12,20000),(7,10,12,20000),(6,10,11,20000),(6,8,13,20000),(6,8,13,20000)],[(5,6,10,20000),(5,6,10,20000),(5,6,10,20000),(5,6,10,20000),(7,10,11,20000),(7,10,11,20000),(4,9,11,20000),(4,9,11,20000),(7,10,11,20000),(7,10,11,20000),(4,9,11,20000),(4,9,11,20000)],[(6,8,11,20000),(6,8,11,20000),(7,8,12,20000),(7,8,12,20000),(4,5,8,20000),(4,10,12,20000),(4,10,12,20000),(4,5,8,20000),(4,5,8,20000),(5,10,13,20000),(5,10,13,20000),(4,5,8,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(6,8,11,20000),(7,8,12,20000),(6,8,11,20000),(7,8,12,20000)],[(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n2_0 : List (Nat × List Nat) := [(114018,[3344,4200,3268,2879,3860,3032,3480,4103,3286,3523,4071,3850,2698,4210,3213,3020,2972,4205,2884,3860,2874,3467,3080,2865,4870,4046,3745,3663,3729,4105,3785,3831]),(107204,[4522,2924,4683,2507,5509,3538,4570,2280,2154,3235,3500,4611,4675,2714,3405,3258,5085,1849,3182,1086,1981,4065,3690,2362,5266,2053,3178,4308,2139,1872,2827,4176]),(118426,[5907,4116,4646,3975,3341,5087,2843,2538,1497,6115,4551,1551,3032,3168,4970,3137,2241,3775,3593,5053,4101,3348,5082,3845,3221,4569,2481,3290,1304,4610,3673,3766]),(109651,[6377,3644,3484,2782,2347,3379,2544,1151,1928,5596,3409,3185,2681,2673,3669,2776,2912,3303,4346,5801,3433,3970,3815,3922,2504,4097,3382,3635,0,5249,3957,3700]),(111533,[2460,4213,3103,3293,2528,4574,2976,1622,4127,3145,1701,5303,5426,3939,4663,1401,3479,5416,2348,5190,3017,4540,5033,2839,2801,4337,3221,3184,4311,1435,4009,1899]),(114150,[2949,3416,3169,4465,3406,3490,4435,5617,2893,3579,2208,4626,4152,4322,4629,4745,3127,2956,5139,5360,4306,968,3499,1428,3174,3246,4104,2692,2493,2136,2196,5225]),(107506,[2576,3570,2004,4011,2987,4160,2161,3425,3538,1627,5436,4530,3214,1908,3118,1828,3237,1016,6435,1602,2622,3169,4292,3428,2641,5712,4085,2467,5130,4587,2910,4080]),(103598,[1964,3104,2682,2989,5260,2200,2150,3305,3468,2991,1840,2654,3681,4311,4117,4930,2294,5528,2794,1401,2618,3896,5263,4905,2325,2197,3874,1731,2578,4663,2629,3256]),(115503,[4834,3922,3686,2107,3506,3045,4308,3376,5249,2642,3098,2260,2357,1983,5271,4504,4405,4552,4728,5054,2007,3052,1595,5141,2854,3686,4511,4917,4949,2742,1480,3682]),(120357,[2374,2003,3480,2807,3243,5580,1901,1854,4842,3324,4423,2831,2579,5944,4632,5808,4678,2740,4006,3899,5447,4523,3061,3086,4915,3036,3848,2604,4362,3326,5068,4133]),(118703,[4056,3248,5118,4693,4918,5448,4156,4994,4188,2731,3332,2707,3723,3464,436,2732,3209,4199,3224,2581,3380,4207,2559,5175,2150,5104,4737,3756,2094,2389,5448,4547]),(116834,[3958,4181,3274,2739,4435,3513,5723,2905,4559,3950,3922,1091,3045,2845,5395,3009,2948,3874,5079,4165,2397,2939,2135,5730,3539,2780,4100,5367,5498,2256,2061,3422]),(119579,[3615,5102,3450,4909,2594,1807,4168,4014,2495,2764,5411,4277,4256,3061,2496,4538,2871,4758,4457,3317,6157,6990,3116,4276,3692,2637,2327,4137,3654,3312,2137,2784]),(116498,[2688,2595,4652,5345,4549,4448,3323,4951,4125,4291,2978,3150,4579,3464,1517,3727,2595,2878,2616,2681,3011,4141,1031,4409,1906,5685,4862,5072,2941,2431,5519,4338])]
private def n2_1 : List (Nat × List Nat) := [(116620,[3767,3711,2651,3671,3545,3032,3805,3544,2825,3706,3858,3543,3341,3540,3066,3368,3959,3641,2823,4196,3748,3542,3347,3880,5253,4430,4414,3223,3680,4181,3460,3870]),(105745,[2584,3380,5304,1808,4795,2526,5474,1852,2157,4532,3345,3321,4961,2844,2001,2752,5335,2979,4323,2163,1548,4276,3158,1486,4503,2253,2591,3538,2788,3149,3460,4559]),(116148,[5280,4636,5035,4707,2338,3770,1593,3600,2986,5450,4086,2303,3095,2770,5474,2415,3426,3561,4431,4538,3567,4095,4065,3325,3059,4697,1607,3399,835,5387,2479,4139]),(122171,[4150,2353,2857,3126,4233,3122,6071,4696,3750,3496,4607,5595,3271,4706,4563,3120,5133,3494,1923,2533,4618,2289,3748,4412,1463,3780,1173,5013,4243,5777,5169,3687]),(116273,[3090,4752,2509,3947,2513,4330,3173,1641,4189,2378,991,4604,5567,3338,5019,1780,3714,4750,2943,4485,3074,4902,5363,3088,3304,4469,3146,4190,4779,2814,3962,3469]),(110434,[1923,2965,3376,5250,3465,4982,5184,5355,1785,3700,2307,4821,3595,5421,3281,4061,3654,3733,4517,5911,3567,1149,3343,2260,2524,2534,3972,2476,2869,2294,636,3524]),(104939,[1567,2860,3011,4002,2830,4529,2163,2561,2714,1938,5689,4534,2008,2163,3437,2554,3306,1641,5068,2210,2467,2340,5149,4744,2953,5076,3393,3110,4393,3192,3719,3618]),(116438,[3960,4500,3331,3350,2937,2662,3434,3339,3532,2005,6915,4234,3944,4074,1164,4462,2557,5333,4035,3825,5544,5744,4138,3658,2850,2536,2667,4544,3329,2277,2401,3157]),(112336,[4115,3588,3115,1949,2988,3253,5277,3374,5114,2821,4782,617,3144,3304,5646,2725,3026,4026,4504,4797,1756,2832,1867,4811,3448,2437,4688,4809,4773,2208,2906,3636]),(96756,[4568,3630,4439,3566,2282,2676,2782,2784,5297,3319,1855,1579,3059,2016,1608,2847,3530,1888,1460,2677,6226,952,3576,2276,3398,2464,3190,2783,5012,3416,2744,2857]),(116408,[3331,2156,3383,3509,3851,4934,3349,2274,4241,3794,2904,3537,2321,4097,5255,4966,3393,2631,5078,3001,5673,5794,1196,3367,4586,2799,3281,1366,4264,3845,5130,3102]),(111358,[3880,2461,2973,1988,3236,3238,2728,3213,3810,3707,4581,1359,4729,3052,5279,4718,3427,5243,3752,3661,1613,2500,756,5132,2428,3782,4661,5849,5125,3256,1707,3514]),(119146,[4209,3755,3793,2552,2353,2520,3098,5255,3038,3395,5880,4443,4457,2381,2181,4273,2925,4914,4798,4277,6223,5471,4827,3544,3612,1986,3864,4190,3147,1557,4001,2227])]
private def n2_2 : List (Nat × List Nat) := [(114426,[3889,3888,3877,3658,3157,2739,3060,3927,3178,3356,3248,4140,2811,3160,4067,3194,4158,3778,3590,3549,3002,3090,3369,3564,4979,4158,4328,3583,3459,3365,4371,2734]),(112156,[4941,2423,3883,3918,5171,3210,4760,1966,2767,3999,2724,3140,4644,3465,1177,3608,6368,3011,4321,2482,935,4107,4360,2511,4889,2715,1989,5006,3764,2876,2681,4345]),(108312,[2962,3678,1928,2809,5719,1251,2771,3836,3706,3864,1667,3397,3781,2556,4075,5394,2402,4649,3213,2499,2980,3419,5007,4801,2567,1107,4907,1970,2935,5169,3703,3590]),(120709,[4246,2051,3679,2855,3244,2830,5944,4350,3519,3664,3642,5699,3516,5450,4697,2889,4729,2740,3036,2428,5057,3661,3456,5239,1796,4442,2300,4228,3722,5775,3629,2196]),(108891,[1975,4664,3442,2361,3041,3440,2193,2159,4560,3268,1973,5561,5138,4206,5142,1022,2222,4689,640,4995,2855,5169,4201,2846,3097,4015,2392,3585,4262,2019,3274,4485]),(113120,[3096,2926,2701,5328,1826,4050,4959,5470,2649,3439,3905,4744,3445,5439,3993,4764,3499,3315,4070,5235,3453,1644,3531,1810,2971,2489,4816,1981,1646,2411,2443,5072]),(109963,[2529,2916,3635,4124,4683,4291,3891,3877,5124,2746,2853,2419,4028,3453,1346,3510,2480,4592,3075,1380,3826,2698,1293,3861,3345,6083,3326,4272,1207,2675,5650,4775]),(117340,[3685,5021,3744,3122,3858,3747,2854,4284,2581,1301,5937,4544,4081,2208,1906,4411,3728,4640,4292,4525,5886,4830,4275,3596,2886,1950,3326,5445,2858,2662,3382,1775]),(120154,[2993,1546,3822,3571,5643,5473,2125,3542,4517,3489,3756,3028,3150,3490,5021,5028,4943,2940,4740,4678,4554,5760,2631,2517,4057,3515,3137,320,5284,3434,4655,2795]),(100432,[3382,2635,5580,4103,877,3866,1968,2894,3245,3327,3249,2265,4587,2688,2226,3720,3618,2881,1122,3193,4204,1632,1988,3552,2986,2051,4089,2960,5451,5181,2380,2532]),(116169,[2520,2135,2804,2618,3883,5352,1695,2831,4484,4621,3448,2846,1529,4954,3890,4443,5451,2017,4521,4923,5027,5938,2449,3566,4573,2404,3619,2815,3809,3084,4390,3530]),(115729,[4835,3476,2856,1713,2628,3936,5141,3830,5549,3233,4129,1637,3101,2594,4915,3786,3152,5589,4040,4213,1691,3570,2281,4646,3448,3646,4098,4390,5042,2793,1571,4200])]
private def n2_3 : List (Nat × List Nat) := [(115045,[2653,4645,3615,3687,3205,2994,3973,3398,2882,2863,3244,3646,3130,3668,3887,3316,4554,2795,2797,3837,4131,4196,3634,4099,4314,3476,4089,4049,3325,3850,3591,3502]),(108325,[1716,3147,2501,3569,2201,4303,3144,2217,2901,3430,5346,4742,3963,1398,3250,3383,1947,914,5679,1429,2353,3112,5056,4878,3804,5591,4284,2777,5433,3727,3024,3106]),(108494,[2909,4211,2257,4154,4729,1691,1946,3709,3234,4009,2659,3045,2935,5440,3899,5097,2101,4825,3135,2267,2014,3387,5173,5163,1966,653,4741,2402,3263,3968,4792,2720]),(120418,[4821,1657,3113,3231,4584,1791,5352,5194,4048,3425,3984,6023,3536,3491,5452,3083,3928,3412,2604,2846,4850,1060,3798,3955,2847,4177,1888,4122,3652,5582,5951,2961]),(113170,[3317,4097,3436,3075,3158,4606,2101,2196,4096,2695,1203,5432,6701,4479,4728,1507,1994,4484,3011,5110,2816,3493,4411,2803,4312,4112,3106,4119,4391,1951,4377,1853]),(96485,[4391,2745,5364,3347,2292,2496,2582,2581,4230,3019,2618,1364,3619,3136,1188,3532,3901,2003,858,3968,5407,1214,3435,2464,2572,2477,3204,1378,5535,3873,2475,3217]),(116737,[3488,4152,4434,4027,4642,5283,3800,4802,4622,3380,3347,2824,4159,3919,1962,2419,2413,4024,2553,1204,4144,3927,1356,4619,3327,5630,5073,3306,1434,2454,5075,4938]),(116188,[5125,3332,3848,1574,2943,3064,4756,2363,5340,2058,5262,1443,3353,3156,5572,4858,3187,4386,3870,4039,2395,3581,2484,4849,3315,4168,5222,5321,4204,1602,1328,4190]),(120987,[2906,3066,5555,3725,4497,4281,3317,5635,5414,4184,2739,3621,3931,3501,1231,2303,3846,4054,3543,2922,3873,4340,1930,3769,2167,5346,6483,4351,1874,2846,4996,4741]),(94295,[3352,3286,3180,4032,1139,3549,3538,4456,6149,2851,2741,1501,3276,2063,2325,2566,3481,3045,1203,3072,4769,2286,3203,1275,3500,2208,2666,2002,3928,4436,1557,1660]),(115963,[2356,2588,3458,2550,4952,5971,2406,2384,4921,3449,3315,3923,1243,4507,3392,4676,3397,2660,5065,4817,3967,4816,1598,3283,4919,2016,1955,2972,4491,4690,4654,4572])]
private def n2_4 : List (Nat × List Nat) := [(113394,[3699,3100,3968,3433,3595,2996,2901,4769,3362,3803,3677,3665,2496,3331,4351,3870,3396,3683,2845,3532,3137,3722,3940,3239,4634,4237,3008,3294,3775,2648,3438,3850]),(111289,[4940,3005,5879,1950,4722,2882,4221,2135,3185,2598,4087,3881,5553,3655,1462,4276,5768,1535,2965,2941,1592,3433,4499,2743,4439,2046,3583,3464,2663,2554,3677,4956]),(116891,[4531,5670,4437,3983,3024,3826,2771,2121,2534,5576,4926,1450,2803,3751,5096,3963,3051,2883,3443,5103,3731,4446,3994,1288,1548,5070,3268,4174,1614,5478,4000,3338]),(117928,[5568,4983,4973,5519,3589,4178,2822,2351,3020,5581,3523,1624,3627,2964,4549,3930,3616,3651,5399,3980,3228,3410,4125,3028,2402,5165,1465,3194,1333,4942,3264,2925]),(106548,[2697,4584,2674,4520,5115,1298,2392,3916,3145,3479,2290,2974,2499,4719,3838,4005,2436,3937,3275,2225,1694,3773,5071,5953,2015,848,4548,2597,2728,4456,3866,2981]),(116494,[3586,807,3184,3377,3848,3329,3585,4196,1776,4482,3720,4945,4768,3384,4739,3917,5206,3849,1631,3070,4237,2279,1486,5128,1504,4093,2453,6015,5163,5670,3747,3320]),(100951,[2916,2595,1576,4038,1863,4724,4594,5856,3801,3643,3791,3988,4017,5168,2431,3533,3295,2980,3884,4750,2526,2414,2077,1537,2922,3192,2980,1911,921,3265,1084,2679]),(120994,[3398,5460,3553,3265,3366,3373,3085,5381,2057,1367,4850,4079,4858,2321,2287,4630,2312,4403,4706,4095,6627,5065,4418,2903,4159,1783,3356,5962,3919,2980,3850,3126]),(117609,[3827,4058,3416,2678,3283,3277,5506,3161,5535,2483,4744,366,3320,3922,6091,3068,3899,4132,4625,4019,2529,2428,2593,4820,3834,2920,5143,5621,4418,1878,2648,3367]),(120227,[2571,1025,3615,3279,3867,5230,2437,2386,4551,4073,3728,2569,2441,5774,3480,3806,3513,3305,5130,5132,5146,5093,2427,3455,5164,2338,3788,2851,4984,4531,4801,3737])]
private def n2_5 : List (Nat × List Nat) := [(118448,[3712,4200,3328,3630,4401,3229,3297,3795,2986,3925,3959,4089,2984,3309,3527,3336,3944,3789,2876,3966,3382,2921,3506,3329,4895,4356,4356,3482,4315,4325,3837,3462]),(111111,[4345,710,5448,3749,5100,2765,5075,2730,3028,3121,3957,3331,4991,2530,2509,3541,5839,3470,3794,3136,386,5607,3981,1879,4552,3115,2484,1834,3419,3302,3235,4148]),(116617,[4374,5012,6122,3372,3297,3801,2335,2404,3306,5339,4671,2603,2955,3403,4665,3869,2124,3362,4425,4515,3387,3606,4423,2523,2426,4797,2303,4274,857,5522,2934,3611]),(105426,[1411,2903,2688,4037,1957,4501,2723,2630,2261,3624,4889,4244,3461,2274,2863,3847,3079,1238,5303,2282,1716,3098,4515,5120,2765,5637,3639,3090,4695,2972,2898,3066]),(104784,[2228,4199,1660,3083,5272,1459,2021,4440,3223,4516,1813,1733,3485,3475,4384,4628,3739,4450,3132,1449,3209,3761,5233,4666,2173,2215,3577,1821,2974,4110,3571,3085]),(114493,[2975,5209,3215,3654,2298,4283,2564,1884,5011,2960,1803,5943,5102,4952,4248,1247,3274,4693,1456,4969,2437,4739,4418,3375,3721,3479,2485,3583,4088,1912,3738,4778]),(117608,[3131,3496,4590,5695,5139,5003,3965,4940,4790,2286,2684,1675,3446,3495,1777,1464,2775,3416,2560,2796,4958,3842,3172,4611,2971,4614,4785,4116,2242,3190,4873,5111]),(113804,[2619,4105,3509,4127,3712,1342,3928,3864,2958,1743,5792,4279,4240,2923,1908,4249,1732,4088,4610,4611,5692,5050,3666,2606,4069,2232,2896,5448,3733,2706,3676,1691]),(116672,[5113,2988,3176,2890,3888,2519,4402,2825,5693,3076,4225,1721,2611,2872,5579,3827,4147,4803,4027,4380,2678,3388,2083,5412,3218,3688,4778,5108,4709,1768,995,4085])]
private def n2_6 : List (Nat × List Nat) := [(115561,[3203,4078,3805,2933,3238,4816,3710,3624,4082,3593,4168,3363,2810,3656,3480,4114,4274,3679,3008,3119,3307,3045,4545,4375,4283,3673,2850,3442,3126,3144,3456,3562]),(108160,[4285,2492,4131,3716,3690,2055,5207,925,3270,4363,3820,4666,4008,2728,2623,4226,4914,4051,3570,922,1239,4347,3592,977,4815,2109,3694,3769,3183,2746,4133,3894]),(118331,[2571,2895,3969,2790,1345,3863,4044,5945,3314,4559,2555,5020,4611,5363,3435,4657,3851,3748,5765,4784,4599,2010,3765,2103,3059,3139,5938,2624,1573,2687,2722,5028]),(103591,[2859,3857,1765,4192,2151,3422,1497,3586,2626,2298,5324,4654,3053,2811,3216,2325,2781,200,6098,1486,2352,3744,4411,3864,2706,5384,3550,2833,4504,3728,2530,3784]),(124066,[3957,2549,3230,4428,2840,1787,6321,3074,3655,4484,3663,5079,3576,5748,5790,2874,5350,3443,3322,1807,5864,3748,2472,5885,2550,3919,2209,4064,4179,5083,4073,3043]),(99872,[4079,2257,4821,3042,2366,2334,2572,2259,4944,3881,2950,1526,3856,3601,1037,3035,2994,1627,1352,4284,5602,1182,3623,2872,4207,3093,4001,2837,5139,3964,2484,2051]),(119751,[3492,2578,4805,5748,5085,5032,4156,4294,4361,3548,2215,3144,3311,2513,441,3100,2526,3783,3328,3410,3375,4144,2492,5319,2723,5525,5283,4993,2550,2463,5309,4705]),(118791,[3205,4694,2866,4125,3538,3179,3616,4368,2253,2285,5260,3367,5204,1368,1804,4983,2789,5264,4834,3275,6987,5576,4258,3363,3836,2246,2336,5199,3883,2703,3060,3067])]
private def n2_7 : List (Nat × List Nat) := [(117163,[3139,3837,3470,3506,3628,3235,3508,4188,3713,4457,3866,3427,3160,3836,2922,3984,4034,3734,2855,4107,3047,3304,3862,4096,5288,4345,3501,3405,3803,3661,3341,2904]),(108026,[3418,4927,1874,4036,1762,5410,2885,3273,5572,2748,2173,4476,5537,3297,4181,1060,2975,3832,1791,4195,2379,4268,4303,2490,3590,2989,2904,4298,3443,2693,3684,1563]),(120430,[3240,4064,3097,5540,2358,4281,5073,5127,3858,4185,2706,6022,3169,3696,4221,5423,3621,3740,4444,5003,3564,1658,3964,2556,2736,2422,4719,2678,3262,2265,2227,5511]),(105885,[1900,2645,2635,3005,4198,2636,1048,3748,2175,3148,1837,2710,4880,3030,4048,5095,3731,4908,2838,2730,2218,3117,3096,4843,2104,1643,5315,3667,3335,6647,3406,3549]),(116490,[3268,2131,3589,2856,4619,5572,1986,3697,4201,3459,3540,2975,1548,3966,4841,4033,4139,2460,4336,5231,4373,6435,2012,2889,4006,2588,2734,1523,4742,3763,5110,3868]),(96404,[4442,3409,5082,2567,1342,2414,2598,3025,4222,3858,2476,1852,3112,2594,1408,2519,3219,2638,1660,2981,6060,1618,2810,3246,3019,2445,2432,1598,5429,3235,3021,4073]),(115142,[4038,3175,4444,4450,4879,4119,4554,4683,4001,3767,1455,3431,2044,3391,1044,3320,1820,2934,2128,2608,3799,4866,2996,3566,2004,5834,5369,4950,3450,2339,5108,4576])]
private def n2_8 : List (Nat × List Nat) := [(115830,[4349,4277,2735,3099,3724,3743,3373,4138,2982,4342,3552,3440,2912,3846,3319,4017,3559,4133,3128,2908,3416,3641,3591,2828,4531,4379,3977,3075,4373,3648,3622,3173]),(112740,[4151,3095,5474,3805,3946,2620,5380,2754,2377,3713,3218,3385,4289,3375,3145,2728,5530,3217,4043,1426,1454,5328,3778,1462,4884,1460,2774,4630,3385,2597,4218,5099]),(118793,[4434,4062,5353,4709,2059,3358,3047,2729,3030,6120,4686,2496,2814,1646,5046,3892,2396,3648,3436,5622,3311,4079,4316,2765,2988,4414,3166,3927,1435,5690,4576,3543]),(118831,[4241,1759,2615,2470,4058,2015,5389,4995,3780,3828,4042,5701,3309,3585,4233,2461,4676,2738,3124,3465,4519,2225,4129,4515,2058,4736,1726,4482,4298,5596,4918,3145]),(115864,[4325,4885,3298,3678,2668,4704,2959,2207,4816,3338,1962,5634,6614,4129,4768,1895,1432,3767,2770,4651,2481,3376,4236,3592,3896,3291,3795,3611,4357,2128,4642,1959]),(116252,[2557,3209,3468,5047,4052,4327,5107,5544,2514,3982,2794,5460,3593,4347,4287,4537,3322,3380,4572,5187,4389,1281,3708,1934,3430,2910,4526,2377,2233,2358,939,4881])]
private def n2_9 : List (Nat × List Nat) := [(117591,[3054,4481,3805,3513,3348,3334,3974,3867,3149,3556,2851,3423,3216,4141,3188,3688,3858,3715,3851,3783,3339,3236,3640,3433,4823,4470,4149,4051,3911,4621,3529,2594]),(115721,[4174,4197,5208,4408,4670,3857,1882,2291,3638,6318,5367,2563,2610,3263,4653,2612,2144,3630,3166,5026,3560,3072,4261,2227,2887,3851,3054,4270,1257,5057,3203,3345]),(105441,[2869,3587,2197,2376,4867,1530,2648,4263,4480,3320,2129,3194,3466,3534,3592,5858,2023,4730,2882,2306,1561,3423,5144,4971,3050,1140,3673,1904,2198,5232,3857,3437]),(121974,[4834,1865,2775,2649,4273,3648,6214,5003,2655,4266,4977,5307,3659,4568,4106,3711,3882,2129,1413,3748,4007,2665,3837,4844,1895,3929,2199,4376,4635,5414,5146,3345]),(109890,[3713,4433,2331,3154,3415,3914,3271,1319,3190,2642,1572,4691,5812,4650,4835,1497,2553,4643,2660,5147,2946,4409,4324,3071,2721,4784,2710,2504,4533,1489,4726,2231])]
private def n2_10 : List (Nat × List Nat) := [(114701,[3633,4223,4033,3061,3570,3517,3586,3971,3092,3424,2709,3808,2531,4371,3116,3991,2851,3355,3956,3109,3154,4034,3616,2998,4089,4437,3459,4012,4367,4280,3062,3286]),(107322,[2154,2408,4057,4054,2190,4434,5391,5458,1759,3925,2724,4788,2723,4954,3971,4347,3665,3753,4417,5343,3322,966,3399,2180,2618,2447,4036,1878,2150,1489,1764,4558]),(105544,[1780,3339,2091,3414,2576,3862,2773,3031,3056,2562,5434,4143,3697,1415,3904,1895,2769,1120,5549,1717,2789,2195,5240,4911,4208,5353,3359,2263,3870,3931,2887,4411]),(109745,[2713,4788,1989,4321,4605,1349,2175,4029,3930,4270,2060,2183,3778,4673,3311,5214,3060,3421,3248,2932,1630,3313,5355,5814,2815,638,4231,2555,3273,4334,4604,3134])]
private def n2_11 : List (Nat × List Nat) := [(111929,[3487,4739,2215,3697,3264,3338,3209,3510,2902,4236,3809,3574,2544,3706,2957,3294,4101,4237,2873,3421,3527,3215,2824,3602,4289,3976,3614,3336,3637,3382,3882,3532]),(108404,[5696,1754,2812,3882,4549,3353,4376,1683,2099,3092,2526,3810,4003,3108,2367,3340,5927,2792,3474,1544,2410,4656,4583,1663,4672,2371,3563,4988,2726,2972,2803,4810]),(119181,[4648,5394,4717,3827,3493,3885,2271,1917,3131,5426,4096,2200,4070,4010,5346,4460,3118,2847,4162,4107,4096,3045,3946,2472,2554,5145,2077,5066,638,5459,3298,4260])]
private def n2_12 : List (Nat × List Nat) := [(115109,[3760,4433,3572,3181,4131,3705,3324,3869,3349,2992,3288,4057,2889,3317,3848,3555,4328,4654,3695,3089,3815,2835,2811,2956,4284,4583,2983,3350,3625,3551,4053,3227]),(107038,[4554,2830,4218,2443,4637,3134,4192,1980,1570,2984,3702,3623,4997,3589,2449,1110,5543,3345,4423,1696,1888,4635,3587,1665,4037,1837,4680,3627,2793,3985,2638,4647])]
private def n2_13 : List (Nat × List Nat) := [(112153,[3779,3948,3874,4007,2992,3083,3039,4235,2574,2971,3351,3400,2875,3443,4280,3518,3638,3703,3013,3083,3388,3665,2797,3622,5203,4042,3509,3058,3455,3530,3793,3285])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3535 399879200 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3535 399879200 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3535 399879200 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,3,5,7,8,9,10,11,12,15,16,17]
private def cSh3 : List (List Nat) := [[11,0,1,1,2,4,5,6,7,8,9,7,11,10],[0,11,0,1,6,3,4,5,11,7,8,8,7,11],[1,0,11,0,5,2,3,4,10,11,7,9,8,7],[1,1,0,11,4,6,2,3,9,10,11,10,9,8],[2,6,5,4,11,1,1,0,2,3,4,7,8,9],[4,3,2,6,1,11,0,1,5,6,2,10,11,7],[5,4,3,2,1,0,11,0,4,5,6,9,10,11],[6,5,4,3,0,1,0,11,3,4,5,8,9,10],[7,11,10,9,2,5,4,3,11,0,1,2,3,4],[8,7,11,10,3,6,5,4,0,11,0,6,2,3],[9,8,7,11,4,2,6,5,1,0,11,5,6,2],[7,8,9,10,7,10,9,8,2,6,5,11,0,1],[11,7,8,9,8,11,10,9,3,2,6,0,11,0],[10,11,7,8,9,7,11,10,4,3,2,1,0,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(4,9,12,20000),(4,9,12,20000),(5,8,13,20000),(5,8,13,20000),(6,10,11,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(5,8,13,20000),(5,8,13,20000),(4,9,12,20000),(4,9,12,20000),(6,10,11,20000),(7,10,12,20000),(3,10,12,20000),(3,10,12,20000),(7,10,12,20000),(6,10,11,20000),(6,12,13,20000),(6,12,13,20000),(3,10,12,20000),(6,12,13,20000),(6,12,13,20000),(3,10,12,20000)],[(3,5,7,20000),(3,11,13,20000),(3,8,10,20000),(3,8,10,20000),(3,11,13,20000),(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(4,5,9,20000),(5,9,13,20000),(5,9,13,20000),(4,5,9,20000),(6,8,13,20000),(6,8,13,20000),(7,10,11,20000),(7,10,11,20000),(4,5,9,20000),(4,9,11,20000),(4,9,11,20000),(4,5,9,20000),(5,9,13,20000),(4,9,11,20000),(4,9,11,20000),(5,9,13,20000),(3,11,13,20000),(3,11,13,20000),(7,10,11,20000),(7,10,11,20000),(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(6,8,13,20000)],[(7,8,13,20000),(7,8,13,20000),(4,10,11,20000),(4,10,11,20000),(4,10,11,20000),(4,10,11,20000),(7,8,13,20000),(7,8,13,20000)],[(7,8,12,20000),(7,8,12,20000),(4,8,13,20000),(4,8,13,20000),(5,9,11,20000),(5,10,12,20000),(5,10,12,20000),(5,9,11,20000),(7,8,12,20000),(4,8,13,20000),(4,8,13,20000),(7,8,12,20000),(5,9,11,20000),(5,9,11,20000),(5,10,12,20000),(5,10,12,20000)],[(8,9,12,20000),(8,9,12,20000),(8,9,12,20000),(8,9,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : List (Nat × List Nat) := [(351227,[11403,7997,8553,7995,9298,9645,8410,10088,9062,8609,8033,8050,9099,8008,8053,7372,6552,10246,10479,8451,7964,12475,8352,10650,9233,8159,7121,10727,9376,8701,8317,7240,7092,9722,8250,7171,9285,9008,8682,8299]),(356653,[9399,7745,6543,10349,9426,6312,12000,12386,12030,9240,11539,11988,9152,10122,11468,8989,8187,11744,3189,12454,7630,9076,7429,2369,12296,7830,10052,11072,9949,3597,9276,7559,10695,8617,5748,5622,4528,6603,7855,14588]),(361012,[5210,11273,14581,11933,9160,11299,9945,13960,10871,6640,10746,12096,9461,9571,8455,9401,9318,5162,9801,6544,7145,8167,4176,8261,4976,8872,5026,8600,6205,3919,6507,5294,10301,10039,9073,14030,12195,11223,12620,8956]),(357889,[4293,9801,12867,11414,9165,11295,8876,12548,11388,6507,8388,13242,11382,11577,9825,7003,7884,5056,9778,8098,8873,7904,6817,12067,5030,10160,7270,4472,6342,5466,4809,4859,9189,9900,7293,13030,15546,7447,11059,9969]),(303280,[8455,7664,6829,4550,4450,10682,4633,9033,10195,11541,12662,2896,9922,4873,7509,5796,8060,5132,10661,5505,5501,5668,6740,3675,6638,5793,13840,5236,8591,9837,9266,6446,6653,6872,3525,6400,13405,8604,7467,12075]),(359542,[8091,11063,4873,5963,12137,11534,7163,7878,8894,9339,5638,7354,11066,8927,8668,10429,10947,11707,6984,8234,11161,6942,3377,5397,11137,7608,11977,10568,8301,12079,12686,7831,10743,14991,8380,13523,11113,5200,9211,428]),(352891,[9003,6036,10853,9153,9176,12051,10199,9441,8441,5680,7134,8873,10025,11698,6743,12025,3527,9087,7383,9786,9233,5880,4587,12332,5710,4136,10633,6202,11769,13116,13883,11807,10838,5321,14880,6485,5968,7773,5554,10470]),(358946,[7345,11877,3599,6752,4822,10876,8916,11232,4600,7272,11090,11232,3609,8853,8217,5254,7999,11548,8985,14322,5334,9782,13586,10892,5649,9371,10519,4947,10012,7939,12744,14114,7049,8365,8530,12822,8896,10942,11810,7243]),(347942,[11067,4752,6606,5254,8510,9730,8874,6810,5710,9453,8338,8067,15079,14460,9568,9327,14598,7277,11319,12624,8488,2915,9631,8617,6977,9748,2734,10440,10290,9271,2662,11632,5289,9068,10041,8008,7701,7635,9676,9696]),(355953,[13848,15751,9226,7834,11513,7802,8475,4908,10548,7283,7743,5335,6746,7865,6579,6902,11297,11507,8482,7690,13448,7825,12879,6495,11413,8288,8149,5119,9426,3280,5205,12718,9023,6531,14493,7458,13521,8522,4449,10377]),(337173,[9205,10700,13158,10965,6119,5938,6470,5812,9221,9658,4316,3175,2069,11118,8908,11241,9831,7417,10166,16223,9510,14402,5180,6073,7972,11729,9175,8443,2199,10845,8124,10452,11535,5803,5608,6264,6345,10304,8461,7039]),(332182,[12169,1001,8002,6721,7228,7882,9593,6643,3473,11371,9389,11124,12003,8161,8334,9552,13084,8348,12117,10691,7360,5656,8109,7851,3287,10219,3121,11417,8280,6463,4854,12885,10524,9539,7884,10571,6019,5430,6576,9251]),(312818,[8330,6755,5313,15445,9319,9796,12639,2116,7858,6876,3028,8879,6837,5482,9285,7873,6422,4404,7331,6942,1758,4814,12545,10853,10505,6785,9273,9914,8170,6970,8482,5332,7479,7410,8211,9624,8276,11870,6740,6877]),(346999,[2083,7258,10135,4389,12417,3415,9804,6209,7294,7082,11166,4884,10869,6995,9839,11670,8581,11051,4981,4566,12071,9909,12412,12781,7081,10902,9360,13271,7044,10313,10531,8287,4662,5592,6002,10893,7355,11187,10407,12251])]
private def n3_1 : List (Nat × List Nat) := [(349107,[7125,9076,8845,7809,10751,10762,9763,9644,9238,7148,8268,10019,8297,7855,7982,9151,9004,10956,10602,8441,8114,11458,8439,9874,7168,7600,8917,9529,10012,8469,6992,7709,7831,8400,7858,6026,9935,8843,7793,7404]),(333509,[9420,8512,7820,8441,9989,4953,12428,12106,9738,9303,8156,12867,7709,12940,13735,5577,8705,9991,2799,10346,7401,7073,6499,5666,11181,6092,9153,7263,5438,5768,10583,8468,9023,8000,4080,2480,9232,3982,8002,12590]),(374912,[9571,11674,11893,12422,9861,12584,4790,16664,8124,8436,8389,10090,11782,9989,12458,7684,7428,4365,9838,8399,10145,7180,5684,11690,6872,10440,4379,9572,6355,5913,7996,4462,9997,6534,11564,13416,12316,11634,13022,9300]),(359946,[7925,8067,4300,6452,4846,7762,4588,10352,5965,8001,10849,15893,4016,8626,8415,7401,6806,8437,8593,15663,6703,11135,13737,9763,6117,12289,11568,5837,10140,9832,10248,12748,5685,10439,9672,13202,9351,11292,8144,9087]),(327163,[4992,13358,10887,4105,3207,8775,9522,7719,5045,12596,8174,11881,10526,6087,9441,4769,4595,7928,8326,5038,8063,8307,7483,9736,15489,7981,4626,5771,9949,12632,7697,6377,11781,9451,8691,5224,4567,11092,8409,6866]),(367156,[7312,10329,4674,8141,11819,10291,7776,11358,6148,11028,5595,5603,10878,8099,7416,9681,11503,11514,7387,8977,10352,4979,6672,4957,13004,8675,11714,12326,7836,14878,12156,8703,9783,12375,7849,11921,13909,6371,9926,3241]),(347189,[7857,7898,10996,10960,9940,11730,9394,10292,10186,8534,8350,7692,9963,10077,3555,8064,1823,5872,7523,7890,8695,7267,4990,10658,5583,4061,12302,9414,7460,13138,11579,14456,6598,10139,14949,8407,4428,6953,6191,11325]),(342243,[9203,3888,10216,17246,8265,11577,7867,4430,8109,2373,9164,5997,6931,5434,10360,7853,9532,10698,9220,9298,3711,4627,15946,10206,12447,7141,8087,9635,6949,7365,10820,5635,11000,11103,9609,8660,8881,8218,7708,6834]),(324654,[11901,4621,11768,5786,6748,8971,10675,7264,7576,9807,9764,7383,11133,11769,6237,9582,14828,9623,9824,13559,6898,2831,6872,9351,5486,8282,2129,8242,10550,7851,2959,10522,3942,7980,6859,11264,3956,6353,8481,5027]),(353884,[13644,13645,11178,7010,11232,5835,7920,2200,15151,7118,11364,11554,7298,7345,5070,4683,9619,9921,8812,6251,13570,7137,11434,7082,11945,10236,7286,7952,8720,4807,9594,12435,8944,1876,11128,9382,12778,7261,6467,7000]),(337138,[10487,13811,2588,8697,11160,4076,11201,3877,13534,10301,8231,8313,4373,7530,8309,10356,8717,7239,8231,7434,11114,7957,8110,8736,9564,5846,5276,7053,8580,5187,6454,11594,10098,3887,15176,10977,12185,9817,2872,8190]),(336934,[9646,4226,7184,5525,10339,7403,11516,7976,6474,9463,9137,5642,13815,10931,4835,8072,13704,5690,13291,12820,6448,5856,8086,9586,7841,8268,1498,9047,9221,6129,3644,12006,8770,11733,9005,8912,5173,8050,10826,9146]),(320559,[4889,2393,6900,15794,5075,8520,6934,3781,5948,6653,6897,7452,9083,10654,8695,6159,11171,9027,8986,6225,3620,8139,12051,12143,12063,8551,12169,10550,7037,2957,9632,4379,7834,9019,11808,8653,8163,8690,7208,4657])]
private def n3_2 : List (Nat × List Nat) := [(353416,[10444,7740,9124,9967,9678,10175,8163,8846,7831,9228,7973,10597,8437,10048,7323,9296,7689,10402,10546,8678,10970,11092,9642,9392,7929,7553,8720,7435,10391,8760,8729,5787,8153,8822,7278,7005,9070,9194,7552,7757]),(339808,[7777,8933,3779,8544,11614,8964,11986,12963,10550,8426,9415,11261,6205,8276,11866,7011,9919,8155,4878,14025,11752,6071,6863,7230,11223,7906,10237,11066,5843,5245,10438,7127,8990,7601,4525,1464,6174,3573,9623,12310]),(351452,[8001,10391,11000,11209,10563,12554,9363,10053,7700,7608,9039,9451,11072,10262,3115,10038,4608,6086,7382,6859,5351,8036,4117,11041,5166,6396,13580,10098,9267,12285,12551,15008,7409,7920,14495,6286,3275,7392,5117,10308]),(311163,[10714,7120,3779,8927,3159,9313,4075,9879,11152,10001,9740,5177,11725,5855,4332,7552,6372,6014,10006,3927,7930,3926,8280,3998,6503,11505,11179,6687,9940,9630,9451,6811,7700,5211,4103,7140,11842,8751,9573,12184]),(346330,[7484,11732,9396,5010,3643,8514,7105,7356,8797,10977,8552,10960,11947,4620,10401,5838,5737,9234,6555,7323,10928,8659,8997,10268,14769,7864,6858,6882,8352,13648,4011,8361,12703,11730,9599,5367,5529,12488,9551,8585]),(346862,[6434,6922,5743,5046,11612,9747,8325,10793,8165,10707,4042,7436,10914,5997,8646,12119,9255,10922,6203,9210,9889,9828,6327,2739,11601,5917,9027,9957,7376,12802,11873,7772,10064,11460,10288,14147,12746,4361,9236,1214]),(336534,[3942,7975,13574,3949,10504,4414,10738,10277,8383,8871,10565,3996,6296,10039,6444,8745,7004,10396,3105,5143,11329,7486,13474,11844,6084,12210,7602,14234,10851,9755,9083,7187,6638,6931,5337,9720,7373,10791,7100,7145]),(320501,[9746,7129,8930,15496,8407,7889,6641,4818,7391,4242,6845,7886,7170,5264,9351,5595,9004,7348,7813,7261,1067,7685,13433,12766,11638,6923,6930,12925,7785,8441,9046,7154,8462,9404,8091,6828,9636,5544,9223,3294]),(328209,[15275,3734,9385,3108,8703,5989,7994,5413,7641,10798,11278,7417,14082,11742,7200,8408,14073,6880,9589,13350,8147,3988,6680,10069,5984,6760,5548,8185,8028,6818,3589,8966,4202,11027,9487,10232,5704,8204,8540,5992]),(360362,[8049,6990,10889,10877,9894,6141,9646,3602,8113,9219,9582,2612,6336,10509,10746,15884,7756,7971,11234,13526,7065,13889,5242,7925,10822,14151,9517,3281,4909,10998,7971,9883,11414,6965,7749,6978,10027,8205,12731,11064]),(356127,[6823,14609,6813,9825,8748,5403,8065,5742,10923,9484,8479,7466,7929,8570,7709,6492,13898,11328,11615,4926,13089,10609,9186,11384,10616,7318,5164,7272,8160,3974,9940,14179,9458,5476,13464,7533,13490,6559,4607,9802]),(345027,[10661,5630,8789,5493,7697,8411,13286,5994,6268,8679,9155,10089,12302,11766,6471,9116,11886,8428,16020,11720,8589,4017,7308,6893,9098,8088,6111,13794,10361,6261,2501,11783,4103,8481,8767,9481,5011,7390,11376,7753])]
private def n3_3 : List (Nat × List Nat) := [(349254,[10811,8653,8090,9637,8895,7879,8989,7860,9158,9069,8851,9741,8578,7285,7059,9113,7968,9432,7786,9184,8537,12999,8559,8909,8052,7428,6003,8890,11097,9770,9012,6537,9325,7954,8141,9051,9365,7276,8421,9890]),(361693,[7649,7953,5875,5876,12321,9988,9415,7788,8175,9055,6371,9038,9512,9214,10945,11760,8794,10784,7402,7980,11282,7162,5541,4315,10618,5660,12982,8698,9441,12590,11939,8134,13160,13331,8143,15488,12188,5108,9347,671]),(345738,[6930,8298,3788,5742,6568,8377,3855,11055,7655,7643,10439,12500,3992,9988,6665,3343,3844,10472,7091,15361,5874,9296,12612,10420,6992,9302,10739,5818,10043,9596,10162,14534,4395,10528,10750,14454,7304,10284,9600,9429]),(326466,[11358,5470,7482,5955,2266,11982,8133,11286,11219,9778,8976,2876,10224,5522,5161,9653,6305,3182,11441,4818,9664,8586,11725,1402,6983,10185,11319,6995,10405,5812,10624,8448,9107,6885,7728,6790,9418,9523,11260,10520]),(325197,[4372,12525,10890,5549,3664,6649,8387,7674,4506,10928,9953,11813,10616,4799,7155,6318,6641,8740,8248,5865,8077,6353,7766,9847,15463,10710,5377,4220,8726,11443,5751,6046,13044,10168,11490,5219,4377,9982,7707,8139]),(339485,[7683,11534,14570,10625,10353,7573,4474,3479,10450,9582,5688,5646,5368,13032,7658,8871,9530,6314,10352,12879,8119,12377,7437,6183,9053,11562,8967,5037,3936,12190,7446,12186,11849,3233,4320,5662,7113,8832,12073,6249]),(338397,[9033,7728,10958,5246,8349,3603,9336,9408,6110,7571,12260,6845,9512,10996,8158,10167,7794,11149,1715,878,12520,11438,11231,11083,6082,11389,10503,13089,4071,9712,7401,8020,5098,7253,5179,9255,7487,13255,9210,8305]),(332760,[9491,4744,9388,16290,7956,12317,7875,3235,9347,5327,6875,6141,7225,6407,11351,6965,8158,9719,7975,9894,1269,5804,14844,11932,12927,7229,8991,11949,7613,6678,9000,4724,6476,12791,6626,7071,8640,9968,5612,5936]),(340046,[1720,4341,8188,6433,8291,3687,10223,8669,7357,10228,11599,4138,10841,13268,6574,8345,11017,12486,4335,3589,8668,11048,10518,12093,7984,11429,10682,13872,8771,6856,11699,6592,6183,4835,6621,10973,9220,11781,6349,8543]),(352923,[8432,11088,12455,11073,3854,4551,5428,4255,9404,6959,6307,5411,7533,11746,13199,13515,9607,6752,13440,14230,9189,12485,4066,7293,10147,10504,11979,8294,7349,12574,6896,10316,6904,5557,5650,8622,6757,9926,9865,9311]),(354179,[13320,13446,8291,6042,11744,5158,8481,6464,11449,8870,9797,7747,5934,6883,9898,5410,10028,11304,12435,5750,10342,7692,8761,8374,9278,8884,6930,8916,4461,2663,10109,13293,9688,7992,14730,8417,13939,7330,3703,10226])]
private def n3_4 : List (Nat × List Nat) := [(358521,[9705,8492,8730,8951,9336,9970,9990,7874,8998,7771,8190,7704,8535,7662,10064,7228,11490,8862,7953,8605,9640,9841,9354,8668,6542,10019,8575,9446,12148,11216,8383,6780,8493,9806,9640,7110,8307,9791,9093,9559]),(364549,[6183,12781,15287,13768,4680,11679,11112,13693,9694,9751,10961,7953,8168,9140,9715,8806,9792,9895,7888,9807,9453,6655,7521,8036,4850,7029,6619,9033,7055,6478,3721,6797,7160,7700,11180,16388,11687,7603,11266,7565]),(348952,[7299,10122,12434,12530,7612,10965,5346,15101,11572,5313,8853,9398,9184,10458,6950,7178,9164,6039,6146,7729,9979,8462,6366,13936,6785,8974,5491,7015,7182,7186,3577,4030,9621,6289,9371,13557,13142,7419,13724,7453]),(343020,[12105,6480,8477,10949,9407,2957,8134,15058,9372,10687,9885,11816,9144,8282,11798,7666,11089,8808,3245,10243,9964,9113,10150,7399,10015,5954,12301,7349,8743,5522,9230,8767,11097,7513,5572,4074,2935,2220,9792,9708]),(302501,[10037,4600,4615,5304,3137,8918,6769,8817,13371,9342,7870,6518,5752,6623,9774,9600,6527,8457,13688,125,5380,6622,7222,3029,3583,8417,8512,7676,7731,8047,10348,7038,9271,5933,6349,7003,11324,7305,10178,11689]),(325396,[5075,13313,5228,8079,7022,7122,15578,6976,7822,12009,5863,11415,7934,6157,8482,8353,4824,5377,9437,7234,6457,7307,7020,8217,14237,7912,3545,5948,9277,9817,4378,4438,11532,7814,9869,9494,5025,15009,5466,9334]),(360816,[7817,8156,5857,7527,13479,8408,8931,8036,7414,12399,7094,7602,8460,8877,10991,13896,5416,10408,10017,8996,9058,7988,6315,5947,11597,12665,9480,8278,8249,14096,11439,5696,7117,12766,10507,11621,13371,716,10099,4030]),(324798,[14602,2737,8646,3586,8591,5534,9995,5329,5607,9792,9379,10977,13390,11996,4304,10463,13770,7943,11338,12526,7664,3667,6541,9202,6945,5943,4350,9389,7547,7555,4280,9067,3645,9373,9201,8536,6143,9426,9526,6293]),(362771,[13615,15733,9659,5139,13488,7403,8112,6399,10932,7632,8061,7620,5468,6641,7524,11016,12236,10823,8438,7111,11259,7210,9538,8777,12353,9385,8609,6426,9421,805,8684,12815,8879,6619,14125,7442,13708,9590,3328,10748]),(350454,[7847,9672,12133,7985,8953,8239,6108,4652,10843,6952,6986,3929,6911,11995,9737,10155,8893,5763,10292,13444,9471,15204,6945,5523,9069,11518,7298,8085,2398,9633,9387,11806,14063,9071,5549,7883,4406,10988,12155,8513])]
private def n3_5 : List (Nat × List Nat) := [(352532,[10048,8262,10192,9873,8996,7391,8565,9989,8563,8984,6804,9552,8524,8086,7125,8201,10464,9312,10261,8462,9584,9100,9832,9186,6265,8778,10295,7747,10027,8820,8230,7234,8089,11941,9461,6039,7803,10159,8363,7925]),(350109,[7968,9903,6038,9863,8834,6790,11896,10166,10321,9542,11791,10290,6780,9458,14558,6807,11664,4631,3345,13363,9951,7171,9095,6575,9420,6392,9686,12221,10201,6142,11385,6433,9425,8687,7854,2105,6391,3989,11361,11617]),(375169,[8307,11869,12607,12909,10119,11379,6174,14690,8442,6210,8233,7307,11120,10932,11529,5945,8316,6898,9137,9823,12432,5957,7410,11186,6315,10251,5716,8315,7125,7264,5413,3046,12435,5818,12177,15349,12709,10482,12558,11265]),(372644,[8339,6780,11055,9861,12649,10937,12160,7337,10706,7556,12227,8891,10710,8494,8364,13787,4285,9217,8900,5997,6251,8407,5016,12674,6707,8059,14427,8144,12278,11856,8959,12979,9678,5369,14518,7964,5301,6432,7904,11469]),(345227,[3433,5792,3575,6374,4738,6667,6826,9031,6588,8477,11969,13117,4416,14045,6613,5088,8743,11595,10845,13184,3775,13103,11292,8436,6928,11777,11405,8197,8429,7425,10207,9096,8224,7554,12376,12873,9856,9947,5358,7853]),(323811,[8738,8244,6828,6206,2579,8108,5483,9210,12516,8635,8813,4935,10883,5978,11378,10666,7701,6996,16414,4525,6043,6455,9103,3624,7353,5811,13182,6901,9865,9406,9475,5805,6532,5516,4407,9006,9846,8138,9525,12982]),(346196,[7168,7109,9063,4259,10605,5871,10462,11326,7080,7396,9530,6890,10496,11532,8683,9468,7063,10518,2407,114,13029,11670,13017,11588,7029,11380,8729,12275,4554,8703,9761,11479,7206,7586,3302,9077,6611,13718,8960,9482]),(331090,[10905,5496,8780,14135,6007,12599,8198,2599,6225,4517,6310,7805,9818,5218,10565,9368,7312,7473,6436,10766,4512,6988,14398,13647,11603,7822,9044,11873,5264,5357,10439,6142,7729,10993,6285,8762,10805,7962,3342,7591]),(334543,[12726,3244,8165,3758,10856,12298,10173,7571,5683,9891,8885,7231,11784,12218,8349,10125,14433,8029,10930,11832,7318,4502,6476,8729,8301,8446,1674,8532,11094,5897,5995,10885,4362,7396,7552,9535,5136,8917,8574,7041])]
private def n3_6 : List (Nat × List Nat) := [(355351,[10745,9207,9575,10685,10633,8540,8920,8896,8609,9305,9434,9228,7278,7994,8249,8261,8545,10454,11065,8399,10447,10279,9974,7898,7592,7270,9060,8425,10992,9663,7851,5653,7021,9459,8670,7861,8173,9569,7687,7785]),(339041,[8291,8816,7355,10897,7199,3293,12403,12765,12012,10405,9525,11297,6127,9784,11330,8931,7737,10361,3295,14169,9316,4357,8713,4180,9900,7550,9204,11375,8375,4869,9123,7604,8351,7713,7208,2723,5965,4458,11081,10984]),(351988,[6705,5955,5552,9039,9611,6653,9908,9221,7981,11721,4069,6695,9603,9518,10122,8057,10920,9215,8143,6825,9837,8438,4952,5330,11369,9374,11286,8593,9631,12289,13545,7894,9377,11247,11224,14833,11183,5644,10196,233]),(349777,[6841,10517,11141,10841,10120,12317,9431,8942,9169,7145,6257,9613,10903,10063,7245,8553,5431,7087,10126,5376,6492,6796,3459,11695,6423,7411,12235,9989,9590,12565,12427,13120,3567,7823,14405,7093,3013,5318,6524,12714]),(346023,[6853,7763,3495,5176,7010,9693,7831,8787,5706,7671,9892,15421,2505,6693,9409,4166,7733,12591,9384,12082,4300,11892,10273,8371,2856,11947,9591,7071,10656,9139,8215,13545,9735,9468,9396,14683,7872,7871,9199,10082]),(342838,[8407,10961,12820,8502,7432,8875,6891,5685,8471,7069,6071,2538,5514,10849,10597,11267,11162,6050,10467,15805,9501,14431,5009,7887,6249,11027,11438,7506,4570,10020,6836,10649,12540,8600,3833,6394,6113,10884,6278,7640]),(344900,[2098,6284,11400,4891,13161,6138,8744,6963,6572,8335,11303,5527,9350,8567,9476,11416,8617,11965,4416,4308,11557,8271,13869,9626,5776,10351,7928,13463,6412,9607,10843,7909,6615,6281,4981,11584,6118,12240,9181,12757]),(323489,[9221,3723,9065,16790,8717,11399,8754,2498,6914,5718,4282,8007,7958,6916,9949,6896,7568,7701,6763,8078,1676,5070,13183,11406,12506,5781,9696,9527,6556,6303,8613,6602,9034,8127,5675,8970,11260,10757,7195,8635])]
private def n3_7 : List (Nat × List Nat) := [(349375,[8912,9046,8544,10315,9343,10230,8192,8716,10020,8103,11358,8283,6548,7713,8505,9318,9972,9287,8894,7668,9570,10359,9057,9179,8273,8933,6238,8486,10217,11360,7583,7477,5935,9380,8433,6964,8841,7099,9121,7903]),(328137,[4255,11552,10799,6264,1767,6887,11802,6397,4832,8478,7602,12742,11281,4315,12072,6376,6564,7469,12460,6863,10746,8099,5519,8774,15404,8399,9155,7408,10215,11500,3497,6924,6924,8197,7474,6631,3780,12293,9390,7031]),(357633,[9380,6047,7076,5908,11429,9403,8931,8251,9131,8410,3787,10334,8554,6755,13434,7609,13433,12310,5826,5259,9385,6719,3558,3976,8916,10401,13893,9610,10849,13243,10547,7002,10074,12083,10136,13353,11063,8219,9969,3370]),(332337,[7743,9457,4409,11068,12777,11417,14736,7674,12138,7183,5759,10133,8243,10515,5908,7801,6031,3795,7480,6964,6954,7319,4003,9545,4488,3319,10312,7984,7249,13360,9102,11157,7261,5430,14002,8768,4578,11136,4186,10953]),(369667,[13580,13955,11132,8729,10930,5457,6190,3672,14282,9232,10606,10130,8177,5212,7492,8097,10588,8302,9249,8148,11514,7962,10691,8236,11727,10202,6977,8009,8885,1828,12054,14752,9216,7294,12849,9688,12807,9634,4034,8148]),(348487,[8569,10570,14016,9889,8878,8160,4613,3514,9446,11845,6034,4061,3384,13416,8295,10937,10765,7041,9034,14385,5346,13570,6392,7670,7878,11182,11624,6317,3771,12214,7706,9731,12781,6954,4472,6819,7572,10988,9532,9116]),(328237,[4451,7572,12578,3460,11619,4072,8657,8295,5111,10372,7996,5733,4226,10250,5517,11617,6103,8941,4222,3138,12323,7866,11266,12950,7453,9498,9674,13509,10555,6794,9500,8161,7017,7070,3657,9268,9372,10184,8442,9748])]
private def n3_8 : List (Nat × List Nat) := [(342850,[9977,8716,9369,9048,11542,8178,7719,8501,7522,9220,7978,7946,7791,9430,9873,8183,7840,8018,9635,8104,9387,10782,8329,7375,7205,6597,8982,7755,9182,8032,8261,7003,6593,12065,8986,7511,7884,10193,6749,9389]),(345348,[8656,9192,8109,8486,10967,5596,9713,13933,5827,9683,10185,11340,6196,6402,10872,9611,13031,8224,3441,12386,8852,5375,7210,7002,10659,4931,12175,9819,9647,1643,13270,7765,11812,5831,6582,2775,6475,7035,12109,12531]),(361688,[9967,11104,10512,14471,8222,12207,4449,15304,9281,6788,10243,8316,12520,8434,7882,8383,5639,6106,6677,7826,9600,9029,3067,10753,9154,10402,5743,10968,4649,3445,6699,6405,9676,10075,9113,15617,11391,9327,11910,10334]),(309465,[9965,10268,3872,4085,3985,14612,6938,7402,11927,8063,9127,6613,6608,8371,6345,11341,7914,6246,12889,3837,7815,8871,10365,6164,5279,7241,7832,7307,8439,8998,11107,2477,6142,5071,3979,7600,8112,4172,10460,11626]),(333762,[8808,10685,8487,7039,5594,6495,8901,10676,6810,10624,8247,14207,8883,3319,7852,7422,7995,9000,6990,4718,8415,9229,8931,8910,16644,10379,6080,5498,7347,13641,1669,5389,10573,9446,10659,7962,2325,10991,7625,9297]),(362925,[6215,9474,5000,5116,11717,10898,11562,9307,9392,10735,5710,9186,10373,9082,7407,11939,10354,10787,6334,9206,9586,7625,6861,4003,11387,6196,11407,10713,6873,14092,10929,7540,11472,14945,8790,13343,13460,5334,8197,378])]
private def n3_9 : List (Nat × List Nat) := [(360231,[9813,7933,7377,10276,9090,10464,9469,7978,9931,9411,10032,9588,7284,9861,8689,10123,8997,8451,10537,7338,11649,9989,9759,10442,8018,8008,8093,7355,10079,8401,10794,8035,9961,9795,7015,8684,7257,8317,8469,7469]),(345165,[7099,7638,8313,9703,7640,5495,11436,8408,6337,8757,10912,12483,10958,7578,9127,8637,8723,7351,2428,14718,11248,8004,8966,5873,10362,4842,12990,9547,11983,4219,10724,7669,10639,7566,7019,2852,8265,3707,12352,12597]),(362437,[7323,8223,4047,5267,6830,8028,3622,11739,11272,7016,10767,14773,5599,10507,9616,6802,3219,10169,8504,15342,5373,11447,15109,9533,8792,10496,10647,5580,10684,10871,7578,11242,3748,10899,8954,13468,9627,11283,8009,10432]),(300872,[9180,5106,5653,4394,5028,10447,6649,11450,13420,9597,12531,4856,8096,4128,6810,10036,7446,5599,12595,2917,5038,5087,8107,3531,4679,4640,10055,5564,4817,8678,7576,7399,8752,7724,5662,7017,12334,7674,8550,12050]),(332234,[5611,11034,9141,6477,5677,9160,10300,11416,5825,13673,7931,9284,10633,5521,11641,5766,5947,8032,8586,5025,7163,9659,8857,8649,16725,10818,3342,3277,8291,10526,5621,7457,10905,11598,9064,5730,3735,11028,4987,8122])]
private def n3_10 : List (Nat × List Nat) := [(361454,[8607,7432,8380,10199,9269,8537,8185,9811,8084,10194,8856,8886,9306,7048,10330,9637,11391,6599,9397,7407,10830,10196,9879,9210,8510,10133,8245,7119,10418,8299,10683,9542,9147,9583,9696,8131,7754,10816,7482,8226]),(368422,[6836,7871,14105,10308,11402,14154,9877,12233,10969,8708,8906,8268,9280,11806,4715,10596,5645,9447,8236,7225,5646,4705,4295,12030,5702,5216,12114,8855,10574,12835,11096,15123,9322,8351,16135,4783,6818,7205,6242,10788]),(367963,[7024,11243,3659,5276,3675,12473,10548,12001,6880,5854,9005,13528,6025,14023,9603,5051,6468,10908,8995,13285,5823,12044,14559,10545,6191,10881,10053,4820,10179,8577,10775,13726,6201,9002,7011,10296,11223,11702,11184,7647]),(315868,[10100,8786,3803,6339,3794,9239,2431,11593,11118,7742,11537,6195,8347,8354,6524,13512,8965,8381,13838,3139,5916,6229,9727,5489,4189,5628,8467,8618,10585,10429,7120,5526,10289,6221,4729,6769,9725,8685,7630,10160])]
private def n3_11 : List (Nat × List Nat) := [(340751,[7734,9232,7775,10467,8845,8471,7318,7983,7639,9218,8507,6703,9497,7236,7337,5991,6687,10153,10321,8334,10694,10316,7518,8061,9137,7290,8008,9903,9933,7986,6588,9115,7290,10223,8812,7603,8093,8784,10383,9566]),(324231,[8874,6780,10861,8839,10058,4588,11028,14509,8777,9231,8104,11978,5330,8488,10685,4053,8753,5042,3497,12107,8648,7850,6906,4140,11337,5331,7625,9730,9345,5148,13304,9283,7579,7966,4842,3301,6805,4185,9836,9488]),(351304,[9354,14864,11155,11356,9913,11449,8131,13770,6333,5444,9221,11027,12577,9251,8875,5706,8401,5252,6889,8511,8282,7796,4423,9671,3739,11417,6504,8880,5669,5719,7231,1741,10473,6928,10183,13533,12135,9858,11888,7755])]
private def n3_12 : List (Nat × List Nat) := [(339051,[8445,8367,8278,9257,10170,7716,8396,7777,6936,7891,10020,9408,9437,7007,6551,8410,6231,9412,9685,8203,9371,11564,6383,8580,7247,9242,9777,8949,9809,6754,8104,7507,9050,9627,7748,7103,9567,9330,9404,6338]),(329160,[8047,5855,8279,8645,6282,4884,11925,11110,8056,8503,8341,9119,9952,8232,12898,6422,6511,10515,2311,14436,10908,6042,5490,6327,8827,5203,8271,7715,11387,6224,13880,6043,12631,5828,7557,3413,8014,4621,7527,12929])]
private def n3_13 : List (Nat × List Nat) := [(358628,[9660,7989,7983,11426,8370,8354,8369,8639,8088,8447,7238,9581,9052,6923,7523,9253,9456,9407,8893,8392,10929,10639,9107,9094,7580,10689,7039,8267,11506,9587,9178,9955,8214,10131,8871,6588,10507,9176,10247,8281])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 40 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 67108864 8623 2974245160 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 67108864 8623 2974245160 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 67108864 8623 2974245160 cN3 5 9 = true := by decide
private def cP4 : List Nat := [1,2,3,4,5,6,7,8,10,11,13,15,16,17]
private def cSh4 : List (List Nat) := [[11,0,1,1,6,2,3,4,11,7,9,8,7,11],[0,11,0,1,5,6,2,3,10,11,8,9,8,7],[1,0,11,0,4,5,6,2,9,10,7,10,9,8],[1,1,0,11,3,4,5,6,8,9,11,11,10,9],[6,5,4,3,11,0,1,1,2,3,5,7,8,9],[2,6,5,4,0,11,0,1,6,2,4,11,7,8],[3,2,6,5,1,0,11,0,5,6,3,10,11,7],[4,3,2,6,1,1,0,11,4,5,2,9,10,11],[11,10,9,8,2,6,5,4,11,0,1,2,3,4],[7,11,10,9,3,2,6,5,0,11,1,6,2,3],[9,8,7,11,5,4,3,2,1,1,11,4,5,6],[8,9,10,11,7,11,10,9,2,6,4,11,0,1],[7,8,9,10,8,7,11,10,3,2,5,0,11,0],[11,7,8,9,9,8,7,11,4,3,6,1,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(5,9,12,20000),(5,9,12,20000),(6,9,13,20000),(6,9,13,20000),(5,9,12,20000),(6,9,13,20000),(5,9,12,20000),(6,9,13,20000)],[(7,8,12,20000),(7,8,12,20000),(4,10,12,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(5,10,13,20000),(3,8,12,20000),(3,8,12,20000),(5,10,13,20000),(4,10,12,20000),(7,8,12,20000),(3,8,12,20000),(3,8,12,20000),(7,8,12,20000)],[(3,4,5,20000),(3,4,5,20000),(7,8,11,20000),(7,8,11,20000),(3,4,5,20000),(3,4,5,20000),(4,5,10,20000),(4,10,11,20000),(4,10,11,20000),(4,5,10,20000),(4,5,10,20000),(5,10,12,20000),(5,10,12,20000),(4,5,10,20000),(6,9,11,20000),(6,9,11,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000),(7,8,11,20000),(7,8,11,20000),(6,9,11,20000),(6,9,11,20000)],[(4,8,12,20000),(4,9,13,20000),(4,9,13,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(4,8,12,20000),(4,9,13,20000),(4,9,13,20000),(6,11,12,20000),(6,11,12,20000),(6,10,12,20000),(6,11,12,20000),(6,11,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : List (Nat × List Nat) := [(752428,[21659,22144,21109,17919,20472,17565,14525,21783,16751,16084,15082,22946,17729,17745,19398,19637,22406,19751,14969,20309,16627,20586,20199,18909,17723,15966,22856,14905,23050,18168,21382,17953,20420,18698,16373,16369,20685,19423,17321,14832]),(738330,[13189,15543,21096,20653,21046,11448,12172,19949,15391,23663,21893,16618,22622,17794,5726,21722,26621,28817,17715,15555,24923,24073,13655,10197,19110,24423,14836,24410,17732,15585,16953,25250,7764,18527,14555,17066,14025,30302,22956,12755]),(727116,[22691,23164,9774,17241,22606,9453,16062,21690,25638,29288,20505,16890,28127,24970,22334,15788,18073,14266,18929,15410,18832,13719,15656,23148,14572,22569,12631,25921,21455,22623,18275,10573,19890,16324,5999,7116,17052,14076,12852,20934]),(697741,[20870,20087,10788,18605,23150,14907,17405,22570,18846,27861,16157,10645,23939,26033,25438,11653,17459,15955,15681,8137,12555,16742,15540,21770,16670,23702,10776,20253,24701,20111,15806,11052,18726,13636,8768,7516,20268,11742,16472,24749]),(769085,[15103,25793,11451,15613,28905,30325,24283,9651,7347,12894,20658,20816,21708,23100,13738,14235,24605,17666,21609,19627,19737,13126,29591,12661,27079,24713,17281,13558,15137,16363,29182,21049,18774,11641,16279,18122,17822,17843,23694,26306]),(802038,[18801,21619,7702,27726,25296,17857,27237,20025,26944,27778,21510,8423,17300,10875,14344,29006,14914,19918,15958,29319,19976,17652,13481,19817,23555,16244,28887,13273,22056,12592,16703,21467,22331,21790,15357,28235,28091,21798,14699,21482]),(686034,[19301,15869,20389,21008,18314,17836,20971,14214,18936,5182,13896,15995,7309,20007,16994,23077,14747,14060,21511,24843,9547,19785,13225,22886,23167,25078,13754,27318,8292,22005,15335,15865,26498,8957,11201,21428,15300,17804,14981,9149]),(773111,[11726,18646,26838,7227,11761,23764,24985,18386,20935,19310,16680,25364,25524,15314,17501,26419,15976,16823,11375,19321,14465,25864,17810,11968,18241,27528,16863,24027,20141,21203,14791,17630,20483,26276,15552,23078,28668,7959,22634,24055]),(736889,[23245,10644,15716,14796,6898,10485,24180,22726,19437,19147,19144,20159,6451,23228,12757,17064,19285,19542,25600,13424,14264,11832,31379,25889,10673,17909,21170,16570,24706,20459,19974,29431,13459,19794,16299,27853,17088,16456,14182,23574]),(712978,[23548,14660,22032,18577,15781,27670,17728,6589,23971,19912,15248,13493,6471,8387,23046,20957,20772,12872,16929,10625,30112,16652,18459,13120,20059,17219,24343,25201,21580,13005,21919,9065,13649,26052,24616,9651,13789,20142,14953,20124]),(772388,[15580,25292,18695,22007,9706,14026,22727,22323,8597,16548,22018,20521,13163,20764,31405,8302,8887,28263,27685,20134,30159,23401,17048,13200,20900,17731,19566,19231,25153,16393,13815,18082,26418,15655,21842,15235,17759,19667,24440,20050]),(774171,[14560,12960,25135,27714,24200,17918,10870,12660,27920,13864,18912,22246,31215,19812,20868,21728,13560,9510,23548,13816,18434,16616,15517,25969,18978,15228,18388,12906,29872,20191,16348,22752,14045,11715,28464,21974,19856,17688,28154,18060]),(739852,[27205,8404,19146,12020,19042,25513,22950,11056,22253,20841,14467,16709,10776,9385,25815,17895,20245,9020,11053,17928,26586,21655,13687,17047,16309,17039,20325,26057,21439,17414,26860,22366,19148,21371,26346,12146,7218,26399,16968,21749]),(707564,[16281,20466,15309,14713,6933,13774,28309,19488,21242,14103,15685,17094,12798,19995,13495,22003,23026,27969,18304,10719,14097,11081,29568,27441,12903,9898,18443,16964,19035,13579,17247,28220,13992,16571,23156,20955,10454,11466,17842,22946])]
private def n4_1 : List (Nat × List Nat) := [(729664,[19395,19717,21083,16293,24824,17356,17588,22490,15487,16508,13869,20273,15911,17645,18933,21427,17846,18360,19689,17532,16229,21414,15699,19585,17803,13534,17346,14980,19898,19334,23449,17313,18424,16196,17760,16198,16449,18697,17727,19403]),(722927,[14311,16639,21723,24466,21925,17037,11637,21906,15267,26932,14959,11581,18155,22509,5094,16886,18885,25805,14258,18576,25174,21280,15207,9600,18285,25063,8102,18888,22566,16796,13151,28347,6695,19306,19566,19959,15890,24157,20743,15601]),(717861,[21741,23282,11854,15370,23838,10669,13535,16694,21602,25868,23230,12516,21721,25705,23200,6220,17409,14303,16361,16606,10433,16884,19220,29278,13026,27273,16310,22718,24317,17367,20975,11996,14548,17226,9114,15269,25469,14546,10650,19518]),(758487,[12125,17482,13272,19514,22224,25184,13436,22454,22732,21432,26093,30199,18744,19922,17810,10682,21306,10570,17302,14314,18221,20663,18616,17389,21819,8673,16342,21850,14164,26425,12807,10375,24159,22950,25503,32498,13294,28118,7987,19837]),(769212,[14364,28169,9677,12800,24244,34514,21098,11860,11441,8910,18257,19088,28416,19438,15477,14802,26420,18786,24233,20394,21143,14241,21420,18185,25139,31267,19220,15700,18581,16679,27364,22732,15637,14778,22016,18890,12285,13301,19058,19188]),(794012,[25108,24173,13024,29108,22252,28253,22038,17917,23439,27113,24032,14609,15358,10885,17630,23470,11006,25889,11261,25914,15480,23415,11990,16626,14808,16249,29994,12404,18629,17035,19893,26936,24521,23775,11694,27902,18451,14481,13774,23476]),(737054,[18458,22835,20490,32068,9161,14321,16639,21204,20717,8137,17251,16747,12971,21757,13271,27570,19485,12106,24768,27706,10921,17311,19289,15117,19639,24871,11308,29481,11159,16718,21304,18366,30627,12476,16047,20468,16862,18787,15379,13262]),(809605,[25595,9351,15280,20298,24081,16970,11600,19761,24820,18830,19949,19656,21230,19396,24063,19216,22314,25342,29792,31356,15169,26801,30395,18195,19100,21963,19568,8367,10788,17046,14350,14397,17983,24837,28199,10860,24130,21897,23724,22936]),(748436,[27371,12190,17841,12623,7519,13088,29462,22751,21019,19318,14956,26902,12883,20555,14452,18650,14360,28354,25400,9789,20949,10555,26851,21134,12694,17864,19477,20574,18828,18220,21838,29802,14598,17060,18288,24190,21381,15048,9271,20331]),(814005,[16399,10996,27296,28960,22102,20999,17170,8686,25059,15500,24318,23838,28422,26587,26143,24865,16919,16230,18231,6544,18434,15187,16871,31677,26159,14342,19406,14661,26496,14375,20931,25273,20735,12542,18791,21930,23421,22154,29795,15561]),(764642,[14534,21568,20010,17452,17656,9697,29666,21468,11232,14229,16137,20528,16243,22682,32321,7747,9594,17054,16111,26479,33814,20825,14608,17043,16069,15925,22983,23247,16808,19532,11377,26393,25359,19958,20387,13677,18887,21785,25282,18275]),(737437,[16014,12615,24207,24583,14758,20785,15983,15232,20210,12259,23581,13982,32950,21052,28168,27581,16007,16370,13483,12954,16255,7229,17611,25217,21595,8888,7055,11185,29723,17761,11472,23644,19572,21231,22513,18313,19055,16732,23250,16362]),(731856,[26914,11372,21567,16563,16246,24674,17737,7695,14398,26961,12481,13136,8589,16714,21593,22593,24881,6691,13398,13768,25934,21083,21955,17490,24746,15962,29634,28834,22198,15067,17581,8256,12107,21408,25081,16498,15226,15411,19393,20021])]
private def n4_2 : List (Nat × List Nat) := [(734776,[16292,20558,18582,14896,22394,18832,14230,20155,16960,14540,16599,18741,18575,16632,16594,17594,18665,15664,17130,19950,19051,24495,20609,24540,17832,14834,18374,16308,21735,17754,22011,18353,19197,17992,20020,15652,18571,20085,17488,16292]),(763782,[14058,20644,21615,21062,23483,17573,9854,20405,20437,21120,16417,13748,19887,25813,9275,22122,23488,27487,20631,14486,22880,25571,10916,11888,15535,21228,20309,23394,20861,16190,11547,26783,5700,25664,15411,21079,14196,28216,24087,18722]),(750233,[10545,23368,26389,6489,6924,27517,17873,16329,15166,21862,17163,28083,22030,14028,24707,28477,17680,15105,18372,20082,11011,27099,13319,10153,13038,25609,16778,13765,21394,23764,16782,18924,18981,20819,12373,21318,26814,13663,20517,25923]),(799665,[17860,17347,8814,23689,21047,20401,14840,18777,16022,19519,21585,30003,21050,18988,20332,15706,24550,16159,18092,14882,20018,20160,22083,18047,19329,8005,13230,27069,14690,32625,16347,13118,26069,29805,21059,37271,18991,27394,12292,22400]),(764141,[15688,22183,10537,18872,25465,26854,26168,11408,5646,11515,23842,18420,26909,18828,10994,18195,26711,22740,20739,15894,17721,12953,24832,15010,20263,32996,18301,18236,13936,16427,28743,19758,21750,19242,21544,17182,15361,13188,21459,17631]),(795333,[24411,22990,14505,28966,20170,23555,30017,20330,22109,29292,23978,9145,27076,7681,13955,21103,14013,17269,17689,28115,18334,22550,18016,18818,17133,12256,25478,12581,22688,13678,25065,21133,19070,19793,13678,26958,20344,16087,15880,19424]),(758115,[11100,21940,22686,14850,18468,6179,23198,21631,5028,19617,21105,20189,19866,21423,33353,9055,10831,27387,21343,23200,30081,17708,15318,17148,16650,13678,28183,23548,16657,13889,13457,21903,25763,15539,22680,18752,18942,16117,19614,20039]),(770244,[26547,5481,21787,18683,23124,21381,13856,21524,25753,20203,20380,22752,17335,22424,16959,13724,16128,26711,24655,34473,16555,21474,30161,16842,23842,20814,17281,7303,8924,17139,8779,11399,17287,24070,19162,10551,22836,18530,22906,20509]),(720219,[26135,8408,21887,18158,21462,18887,18545,13581,22699,19267,10863,16094,9588,7251,25814,20615,21871,7135,17156,11172,23158,13427,16079,11562,18877,21477,25201,22474,26006,10438,19755,15940,21964,29080,21057,13843,5480,22851,20484,24478]),(749358,[26651,17772,21416,12176,18172,23275,13954,25523,24854,13128,27526,10464,18693,18916,26683,22585,21629,26072,18629,30253,10673,14524,25994,17332,24360,12607,11872,10344,7314,17523,6533,17285,15724,23694,28660,14294,14871,15828,21344,20211]),(748571,[18914,26895,25672,16502,12795,7789,21022,10089,2199,21481,22703,15963,16437,24451,25564,10362,12104,20584,17202,22275,25603,20593,17929,18507,25767,15593,33671,22054,18338,20159,9192,17860,19976,15411,26983,18746,21992,14845,19066,15283]),(814919,[21859,19983,24911,31353,17540,22288,16627,15297,26220,17162,21176,27587,20919,21816,29691,21803,24271,18333,20382,9997,23043,14163,13346,26289,23960,15135,15668,12086,19280,15943,24563,29008,15379,13806,18807,15519,32007,20198,25608,11896])]
private def n4_3 : List (Nat × List Nat) := [(745716,[18963,21435,18385,15627,21487,15102,14781,19414,18397,19314,13356,20750,18238,15878,18290,19588,20993,17488,17296,19839,20221,24989,22656,18369,20300,15441,17743,16794,20203,20043,20910,21700,20838,14200,19455,17329,19327,17987,17995,14595]),(725700,[19300,18028,18567,28527,14411,15903,18921,13310,19015,5375,17655,14640,10189,23922,14775,30493,14520,17554,17200,28053,14106,20206,19521,18586,21318,25210,8529,33158,11837,18461,18352,13270,27553,12017,13830,23283,15689,17521,17785,15110]),(727796,[12320,19172,27591,8687,3729,26325,16732,21486,17740,23249,17142,27501,26377,14915,13938,22778,15939,9216,15327,21749,15058,19543,12782,9645,14033,25116,19302,15358,19948,19433,15290,19569,22789,25115,12841,20918,29197,8289,20461,21196]),(777831,[17768,19928,16066,24317,23318,17951,20413,18901,18866,23329,25090,28628,22336,19935,14115,10119,28158,11933,24281,13773,16895,21347,17479,20295,23173,3908,15962,22238,12588,23128,14333,9471,25387,28868,20164,31104,15987,25214,12463,18602]),(740856,[10437,24186,7414,14306,29374,28559,22059,11676,11916,9760,19764,22968,22145,9221,15801,16737,22535,22423,21487,17207,20468,8733,19462,18088,23059,28655,18507,15039,11274,23266,26494,23300,16583,18437,16058,14456,14585,18513,22324,23580]),(805992,[20548,14254,27888,26369,19328,25123,13790,10894,24153,13422,22414,23926,28604,24540,29930,27222,9585,11778,20807,7461,25076,12591,19677,25779,27121,15405,15048,14131,25961,17161,19650,26132,18458,14783,19942,21101,25202,21160,24607,14971]),(748878,[8426,21363,22810,22353,11075,6278,24368,20511,10741,15815,27168,18760,15978,18394,30673,3954,15533,28020,15674,22791,31604,21038,10318,16083,22755,18440,24966,16055,19292,17208,16917,19358,24777,14527,19992,15633,17974,20803,19872,20581]),(708028,[20375,11170,16111,12434,8354,12672,35264,15962,24533,18332,15707,21761,9809,21453,13530,19257,20808,25289,25882,11257,13297,15341,27880,21856,13787,17726,18963,15835,18986,20082,11457,26265,9935,12949,22311,21155,14987,17975,8560,18721]),(714348,[14108,17440,17380,15404,5716,16830,26573,21702,20392,24080,13378,27022,6818,24679,8807,20656,9349,26238,19106,13185,19243,12738,26627,29656,14342,12299,16762,16662,17379,15474,23187,22637,10065,17450,23142,19421,12936,15112,17526,22827]),(836883,[24546,14032,29851,19236,21139,23044,14899,26485,24695,22053,17508,16135,24688,21662,23288,19926,20173,23967,26433,37128,16945,18069,29097,24367,21031,20445,19060,15448,6216,19625,19933,13837,17267,23793,23331,8867,24263,24886,14987,24528]),(745741,[20450,25644,19859,23598,9686,9392,21220,18893,3856,15805,19605,18652,16742,11739,27272,8466,12881,23721,27279,25870,26347,15203,12806,18525,12988,18813,24955,20455,22874,21077,9872,18032,24365,11755,23626,18432,17634,23035,24604,19713])]
private def n4_4 : List (Nat × List Nat) := [(765037,[15439,20045,22747,18415,21656,16100,19003,23178,21704,17632,20762,17480,14409,16587,19631,18338,21268,18974,17120,18587,19424,18073,19108,18809,18828,19614,19408,16618,19455,21490,26302,18743,19067,20577,20951,21088,19619,14318,20836,13634]),(760751,[21821,20358,23796,17039,20988,13779,11794,22102,18921,23098,20031,15934,21979,24818,11302,19630,23306,20390,22071,16988,17908,25987,14356,8361,19384,21104,23566,23354,21140,16045,15171,27349,8666,22664,10474,20754,6083,27662,27191,13387]),(753569,[19306,25415,6757,19833,20726,11704,21370,18129,29607,26007,19762,11847,22922,19701,26802,13597,19168,16704,19669,9594,12478,18751,23484,20540,18455,23846,14884,29157,22636,25608,19310,16583,17168,20496,11405,4162,24027,18280,14856,18823]),(718872,[23795,23857,7999,11594,17176,13320,10034,23577,24501,26418,19494,10475,24019,19616,24923,10778,12176,21317,15743,10898,18227,10278,18330,21379,20048,21430,15154,27274,18606,23903,21420,16556,19211,16381,8082,10981,25431,17150,17865,19456]),(823643,[22880,25370,21188,26301,21433,27520,26912,25056,22770,29998,17182,8222,24105,14827,13080,25011,13922,19816,18172,31607,21545,17333,16211,23549,19545,16455,28585,14631,17863,16196,19999,20296,23183,21161,15357,22152,23290,23962,7133,19825]),(725794,[18461,22932,23707,27096,15902,18263,17058,14848,17756,9255,11154,15877,12977,13533,14050,20024,12979,21991,28268,20506,6472,20902,16156,24374,17515,23990,16360,28917,18827,19909,15114,12210,29259,5180,17580,24465,15419,20799,22444,13265]),(730839,[15364,17423,8883,15914,20617,23311,14608,24006,14168,17369,26187,19114,21999,21801,24920,17425,24857,15563,17869,17434,16150,14370,19979,19364,21165,5277,6954,16783,13262,21276,7817,14449,22416,32166,22844,32572,12530,22893,15059,14681]),(702249,[27635,7161,24074,20691,16822,22209,18887,11253,14523,22645,8261,16739,14109,7556,23470,17213,21828,11256,14268,11729,19977,14095,19806,16577,19399,21934,26173,22489,19532,11116,21059,12239,20158,28867,22491,11825,8980,17367,15934,19902]),(808431,[22975,14145,27092,29429,19689,20085,16625,10289,24580,13414,24797,26572,30796,25414,26244,26748,17107,14600,17634,7796,19221,12213,12899,26695,23188,17377,17437,13869,24405,15628,19677,26942,18780,14651,24226,18035,26780,23312,22425,14640]),(766150,[14461,18574,22717,21259,12246,4496,25693,19519,9103,13974,26641,16030,19205,23073,23301,6800,16723,20311,19900,26379,34976,18295,12266,20515,18968,20249,21663,19149,21427,21167,10501,18807,21920,17631,24524,16642,19995,21452,20044,25554])]
private def n4_5 : List (Nat × List Nat) := [(767115,[15886,18254,23616,20494,22093,16922,21949,22853,18719,17795,20755,17865,16961,15791,20053,20396,21544,23104,16207,14216,18577,21285,20072,15546,20202,19832,18722,17055,18082,23825,23194,18673,16811,18209,20807,17941,21458,16125,17903,17323]),(713205,[19171,24553,23482,14309,20484,15804,14079,21711,16656,26361,17732,15792,21926,21437,11393,22481,15456,23089,16004,16857,22653,18025,14037,9904,18373,17223,14872,24696,11583,11399,15901,25165,4621,18183,12162,21541,11549,31214,25245,6082]),(769502,[29084,24237,12170,12978,17460,14043,18785,24784,23975,26458,25056,14359,23472,22965,24044,13398,14374,18761,18579,9240,17513,19734,23596,28059,24715,26401,13858,25369,27732,25012,16426,8730,21701,11956,9781,12214,15022,12335,19282,21844]),(735346,[15468,24841,9991,18546,24229,30924,16494,12404,8168,13299,21979,18738,19259,12604,13236,10467,21073,20624,23549,18909,13365,3232,17956,17371,20227,28572,26451,15407,18504,23703,23317,22704,16106,11247,21551,18953,14508,18188,25976,23206]),(795029,[23493,14739,9151,21419,27901,24926,31018,20099,20513,28713,24074,7916,19116,12520,18431,27183,13850,16778,14325,28464,17002,27815,13838,19173,14152,11102,21849,17474,22602,13042,23289,25298,23826,14784,19554,22373,19421,24482,17888,21436]),(745692,[17492,23249,27649,9630,5796,19330,13538,9844,7931,29466,17171,22281,19936,20787,18345,25153,22645,12648,10898,24351,12190,25530,15715,16019,21260,18854,20780,21901,23353,20059,13811,18641,15815,22270,20801,22057,29310,6160,19100,23926]),(716082,[18881,16085,10628,16758,10205,14365,28917,21988,23851,13106,11649,26401,11926,26686,11510,19834,13759,21695,25600,11622,12868,19765,20666,24209,9156,15431,22156,15971,16507,13229,23781,22483,7885,18878,22382,18399,18204,18215,14371,26060]),(693107,[24080,14704,20247,18207,17982,27316,16785,8124,25075,17171,12081,13217,4403,6381,22310,19304,21200,12852,14792,12059,27817,15750,19087,14204,16067,17691,21230,22844,20412,12927,17071,11716,19025,29270,23512,8726,11119,19792,16343,20214]),(774679,[15045,15226,28178,28268,20570,20718,13392,6915,26628,14998,21221,21512,31831,28011,26715,24027,10083,13233,19281,7925,19826,16850,18944,25377,22385,12038,19733,11672,24198,14609,18997,24156,21944,14233,21020,16031,21887,17683,25265,14054])]
private def n4_6 : List (Nat × List Nat) := [(757538,[17688,16928,18103,17510,18036,20146,16653,25406,19207,14612,18982,18882,17596,19054,18026,15773,17468,21214,14079,17248,17305,22792,20035,19482,22617,16155,22079,17709,21542,21334,22805,17797,19857,19512,20752,17248,19151,18833,23203,14719]),(761832,[16196,16916,26491,19318,18515,16020,13742,20075,19068,28832,18229,10950,21810,26617,15762,22636,24634,23815,17558,16943,27672,23390,12719,10110,23501,23984,15398,17753,15457,22424,18920,27079,7936,20890,11963,23485,4963,25104,22229,12728]),(790475,[12975,16754,12223,20130,21312,24052,18253,23315,24053,23381,20454,31087,25000,17987,19881,13750,29671,14355,22597,15285,19718,23573,13958,20814,14493,13859,12975,22297,13690,26956,16897,10162,20221,18084,24663,33147,20269,27119,12284,18781]),(732266,[12643,27271,4550,12835,21254,30468,19359,17346,10214,8158,19290,16184,22647,15710,18496,17682,31482,21238,19060,21073,16640,4620,27891,22096,18414,23364,20240,17527,18400,11855,16202,26008,17925,16726,20078,20140,9647,10014,24883,22636]),(753479,[14687,15973,29391,25538,16527,18502,15423,21930,18224,8334,14617,11456,13164,22697,11940,25625,16218,15982,26876,28883,15883,12829,20204,24886,20138,19775,19505,32403,10245,22032,22501,15038,27993,15552,11447,18828,21530,22530,12333,15840]),(803410,[29458,14293,24168,16148,24553,15637,11407,19155,25868,19670,18728,21023,20069,20399,21229,19045,20838,30539,22152,34341,16423,21275,27589,20333,18858,21669,13484,11886,10525,16096,12729,12478,17506,20990,28357,9288,23340,23615,21206,27043]),(705716,[15167,17041,17907,15405,6902,14315,26879,20336,20746,22627,14114,29201,9582,20448,7721,19233,9691,26507,23416,9360,17471,13957,24776,29506,13176,16029,17306,12997,17334,17766,19619,20785,10784,15694,22912,17560,13918,16416,13885,27227]),(713857,[27971,12553,21982,15342,18075,23179,15281,11109,24508,15772,14447,12335,6950,9145,19641,17808,21741,8093,17119,12028,30921,16342,16946,10152,19667,17600,20117,23253,24704,12516,23112,13472,17639,23495,27184,16128,14616,19389,15857,25668])]
private def n4_7 : List (Nat × List Nat) := [(752446,[20865,22334,21776,16326,20619,17939,16288,24435,20800,13717,18449,20169,16068,18555,17909,14956,20350,14943,16421,18523,19032,20110,21497,19678,15581,19504,21620,13884,20570,20608,21002,20746,17481,19942,19317,20146,19548,18283,18188,14267]),(703099,[12817,23810,25562,4295,11119,24293,17852,16789,16939,17071,22147,17819,24034,12897,21494,26863,20464,18475,10674,24845,10628,19472,15877,12827,16060,15720,6294,17018,24077,14616,6318,19705,16374,25964,20547,17582,23895,8798,18275,22793]),(810620,[13962,19135,11576,22297,19177,26822,18762,22639,13950,29172,24640,28585,14216,21476,20005,14476,24911,18133,19381,13372,11442,21198,18703,23890,22052,12282,15167,24119,18704,29975,16031,11360,19659,25364,26768,29290,24894,30135,17900,15000]),(739209,[22434,18169,11551,27315,21841,20989,22453,21187,21753,25929,20037,12522,25060,9589,10518,25318,9338,19214,15206,26557,17806,21681,14815,15386,13811,14573,32826,8373,20962,18575,16324,13672,21991,9962,12827,26954,17498,16662,16826,20705]),(738996,[9320,22557,21281,18750,21744,8317,24136,18049,2946,17279,24417,17378,16864,24695,31326,10472,8469,21842,22845,20648,25883,19677,18028,13127,17216,13458,27439,21222,17912,12931,11909,21851,24373,19714,23503,15448,20049,17426,19941,14554]),(826463,[26918,11067,18610,19591,21569,18011,8632,23590,23451,20786,22562,18228,19905,21313,22298,23010,20031,27510,26206,29568,16713,26252,26894,19646,20366,20957,17728,13136,8142,15321,21415,16133,17307,22954,31805,11323,25133,18915,26071,27396]),(699480,[17463,14150,17350,12662,10762,13404,27824,18939,20696,22394,8524,26551,10391,29015,11949,19436,16775,22752,21021,16495,13936,6016,21153,24232,13366,9232,17363,12737,18073,15866,23111,19457,17863,16999,18894,19644,12087,17872,16098,26928])]
private def n4_8 : List (Nat × List Nat) := [(768055,[20030,18524,22460,15331,20730,19024,21069,21240,18505,16972,15652,16645,18492,23499,16068,18911,20469,22289,16463,18211,18981,18708,18809,19568,18901,17967,19027,18403,22079,21269,23994,12065,20762,19439,19613,19881,20299,17683,24184,15839]),(733640,[20394,20964,20451,21439,21338,7398,9498,19003,19321,16068,22443,18793,24410,22017,8613,21036,21361,23153,16191,14740,17210,22870,10359,11196,21406,15231,21518,24101,17689,15494,20705,24196,2823,23243,14622,17515,10880,31767,22529,19655]),(733265,[19995,30077,12084,17425,20586,13619,18706,25120,23604,28879,22700,11699,23020,24085,23213,18794,13914,10439,14145,7457,18968,20528,25637,21497,17914,25758,14758,19860,15574,25889,18194,17216,21085,14254,14294,4180,14121,9949,16629,17399]),(774644,[27606,20943,11122,28451,21025,22712,30159,21762,17788,27837,19984,9372,26420,11111,12929,20970,10136,19018,15320,28298,19297,22671,16340,17208,21524,11757,23427,11393,23220,13874,22417,19217,21085,20786,11474,25163,22145,16425,12605,19653]),(708515,[16333,17032,19301,31601,12928,15317,14928,17025,18430,9483,17132,17179,10472,25061,16777,23604,14981,16302,19597,27358,7581,20069,15094,14650,18696,28691,10158,28183,10289,12329,22822,16389,31466,10733,15345,23705,15156,17514,14785,14019]),(728288,[9497,20033,24918,5227,9233,21884,23209,16790,16698,19734,21043,26728,21219,10168,13993,25711,16236,13658,17366,19423,10868,23954,14676,10336,20062,20749,16610,17503,22515,21689,12745,22707,23499,24457,11978,12291,31075,16264,21533,20009])]
private def n4_9 : List (Nat × List Nat) := [(761339,[20371,22016,23853,16791,23504,17383,22230,20214,18323,17574,15170,17550,19853,21716,19280,19553,23603,17325,19063,19222,20262,18062,16855,16408,13040,18519,19053,15674,14917,23108,21740,15938,19207,18615,21241,19899,19511,17888,18850,17958]),(737530,[23115,24676,16757,12672,21652,15514,12108,28081,29712,28090,22449,6550,18725,20091,23330,8042,11905,15081,16493,12208,17423,15970,18667,25579,21429,23984,11034,24922,21331,24320,23228,16982,16765,17039,13587,13023,20554,8500,16456,19486]),(749146,[13734,21063,7995,15820,17104,30692,14852,12630,10736,11914,21402,18219,28330,19537,8486,15254,27673,22139,16130,20739,20513,12083,15695,23505,22533,30465,22678,15905,14570,16742,27116,24978,24140,18291,23305,12153,16840,15730,17797,19658]),(789006,[22855,22595,5940,19751,27484,17577,28301,20405,23455,24975,16392,9326,19686,12155,12622,30962,13620,15595,20689,26862,21597,19435,15408,17301,22995,13645,26207,11861,25137,12359,18233,21433,23994,18078,11974,29456,26700,23583,15310,23053]),(714010,[18248,16001,18202,24117,16203,14787,19626,14949,21180,2590,16826,14307,11147,21020,18448,29376,14692,18103,18506,21854,10709,24028,17615,20737,21466,27611,11950,31878,10456,21021,18163,14424,28689,10220,13711,20092,14036,20747,14193,12082])]
private def n4_10 : List (Nat × List Nat) := [(762636,[23802,20971,18000,16676,17096,16907,21169,20528,19887,15144,14808,19858,21815,18608,20633,16378,21924,20188,13542,18467,18172,19403,17282,18108,18249,20593,21344,18214,16096,19852,22004,17510,19898,19211,20572,19357,23449,23346,19833,13742]),(736828,[9655,24195,28913,6356,6884,20878,19873,11489,14535,23537,22782,24502,17603,9098,21134,26353,20897,11493,18498,22819,12753,27008,16837,10899,15016,24766,12526,12412,22485,22244,17575,18841,17702,20197,15195,20456,29526,17459,17453,23984]),(782502,[13388,23196,13803,20309,26931,23692,14334,15768,19449,23091,24562,30983,21907,20108,15564,13257,23348,16250,21981,11560,17081,21207,21232,17567,20703,4547,13976,26865,16544,27247,17769,9702,26999,27775,20608,30284,17981,26149,7320,17465]),(779416,[12397,23751,9166,17548,23616,37682,20121,13221,9315,12403,20031,22735,27201,19067,16274,12715,20659,20087,20866,26112,18177,11936,20538,18852,22939,29403,22767,21361,19991,20392,27088,24382,12255,13094,24051,16527,14024,15884,17933,22855])]
private def n4_11 : List (Nat × List Nat) := [(770492,[22686,17195,19630,19508,21452,18857,18836,23464,16147,17742,19655,21246,16070,20281,19464,21528,25343,21143,17001,16599,22980,18414,18659,16670,16720,17040,19065,17725,21492,23044,21413,18005,18241,16909,18658,19341,22587,14015,19457,16210]),(751049,[19316,23818,26551,21721,21026,14809,16076,16837,19296,23612,18006,15623,22266,23058,7317,14582,29500,22999,22003,16823,23627,23569,15748,15727,21850,17371,16725,20196,13070,13053,13203,25419,7096,21840,4141,24210,10841,24328,26489,17307]),(728780,[14946,24575,9404,15951,22569,9905,10134,24933,26274,30181,22531,15471,21233,20192,27370,13775,16240,17316,17641,11828,15203,13111,15909,25468,16489,29640,16905,23978,22057,19921,22818,13329,16754,17516,6730,12939,21193,13330,11189,21832])]
private def n4_12 : List (Nat × List Nat) := [(755971,[17638,15728,17926,23183,22385,17883,19726,23948,19601,16269,17855,23006,18213,18143,18912,17967,21651,17592,17623,21777,18411,18824,20521,17468,14267,17786,23896,19971,23229,21669,16616,18245,15794,16729,18258,17820,17814,15193,20525,15909]),(718716,[17563,16055,23020,18728,23575,20192,11529,21176,13792,21999,13262,11706,17370,25835,10093,16634,22143,25605,22003,12683,22572,28838,10570,15326,18696,23042,14015,17267,17456,14411,9766,28296,7314,22514,8732,21427,12755,24497,22037,14222])]
private def n4_13 : List (Nat × List Nat) := [(770686,[19094,19346,21029,19645,22876,18056,17604,22319,19272,16655,15049,22547,18275,17589,16890,17569,17123,18837,13134,21420,21463,20335,23769,21464,14167,20336,18589,18878,21072,21266,20522,17071,18767,21974,19132,21692,20436,16708,22627,16089])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 40 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 268435456 18841 14199331240 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 268435456 18841 14199331240 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 268435456 18841 14199331240 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,2,3,6,7,8,9,11,12,13,15,16,20]
private def cSh5 : List (List Nat) := [[11,0,1,1,3,4,5,6,8,9,10,7,11,2],[0,11,0,1,2,3,4,5,7,8,9,8,7,3],[1,0,11,0,6,2,3,4,11,7,8,9,8,4],[1,1,0,11,5,6,2,3,10,11,7,10,9,5],[3,2,6,5,11,0,1,1,2,3,4,11,7,8],[4,3,2,6,0,11,0,1,6,2,3,10,11,9],[5,4,3,2,1,0,11,0,5,6,2,9,10,10],[6,5,4,3,1,1,0,11,4,5,6,8,9,11],[8,7,11,10,2,6,5,4,11,0,1,6,2,11],[9,8,7,11,3,2,6,5,0,11,0,5,6,10],[10,9,8,7,4,3,2,6,1,0,11,4,5,9],[7,8,9,10,11,10,9,8,6,5,4,11,0,2],[11,7,8,9,7,11,10,9,2,6,5,0,11,6],[2,3,4,5,8,9,10,11,11,10,9,2,6,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,10,20000),(3,8,10,20000),(3,8,10,20000),(2,8,10,20000),(5,10,11,20000),(5,10,11,20000),(3,10,11,20000),(4,11,12,20000),(4,11,12,20000),(3,10,11,20000),(2,8,10,20000),(2,8,10,20000),(3,8,10,20000),(3,8,10,20000),(5,10,11,20000),(3,10,11,20000),(3,10,11,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(3,8,10,20000),(3,8,10,20000),(4,8,12,20000),(4,8,12,20000),(4,9,13,20000),(5,10,13,20000),(5,10,13,20000),(4,9,13,20000),(6,7,8,20000),(6,7,8,20000),(6,7,8,20000),(7,9,11,20000),(7,9,11,20000),(6,7,8,20000),(3,8,10,20000),(3,8,10,20000),(4,8,12,20000),(4,8,12,20000),(4,9,13,20000),(7,9,11,20000),(7,9,11,20000),(4,9,13,20000),(5,10,13,20000),(5,10,13,20000)],[(7,8,13,20000),(7,8,13,20000),(4,9,12,20000),(4,9,12,20000),(4,9,12,20000),(4,9,12,20000),(7,8,13,20000),(7,8,13,20000)],[(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(8,9,13,20000),(8,9,13,20000),(8,9,13,20000),(8,9,13,20000)],[],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[]]
private def n5_0 : List (Nat × List Nat) := [(362557,[8435,8851,10099,10958,8127,8653,8219,10022,8740,6520,8723,7848,9264,9551,10592,9546,7396,8466,9195,9309,10676,9844,9730,8279,9680,10308,9098,11137,8395,8468,11320,8056,10777,9377,8955,7236,7395,6135,8174,11003]),(327632,[8133,10365,9514,15704,8800,5620,11292,13800,8504,6989,7582,8329,8340,7661,2866,4264,7237,7685,6945,5009,8790,5088,3586,6333,5296,10787,10331,10040,9523,5975,4225,10186,12241,7362,5810,7031,11156,12244,10480,6509]),(367617,[4526,6535,5081,6249,7931,8892,10767,10251,10949,6186,13665,10664,8482,9909,7655,10366,5225,12589,7659,11135,8962,13678,8973,8211,7696,9540,10216,10751,5016,10753,5327,3673,9633,13879,9282,13146,9261,10573,16309,8022]),(378311,[6648,8333,6422,6825,6495,9093,9390,11824,6726,6633,11748,9507,12329,7340,8521,11972,9894,10240,12315,10838,12967,12403,11933,10804,3845,8231,5784,8211,6265,12198,4088,5586,10179,17104,9376,10462,9283,11531,15621,9347]),(361360,[7596,12968,8622,11194,11929,7534,7154,8220,7128,13086,11429,7266,13673,8306,7464,7513,8378,11974,11393,6564,9629,16468,10963,5240,10503,9559,8783,8045,5922,4610,3126,14417,6133,3608,10118,10804,8711,6502,7981,10847]),(344484,[7794,10825,11693,3800,12045,9563,6215,6855,8640,9133,13811,7649,11674,9780,8119,11795,9975,9841,5389,5036,5221,7256,7204,7635,6107,12414,5842,7260,6569,10105,12464,5903,5796,10018,8011,1782,12777,11826,8784,11878]),(364119,[12463,8830,5684,7072,7015,10533,4859,10516,13215,10688,8141,6613,8427,7933,10262,9075,10329,7640,10386,3163,9894,6001,16534,5808,14775,10367,9086,5820,12239,7943,10802,4400,10383,8034,10533,11207,6709,12106,12583,6051]),(360835,[7753,8532,8284,6483,14929,9247,7395,9783,8425,10882,4116,9819,8211,10177,2330,11981,5737,8463,9825,11571,15360,5945,8673,14536,12652,6501,12807,8556,5767,13468,10229,10832,8170,6409,8599,6403,4319,12230,7116,8320]),(371206,[11728,8432,13119,7538,14009,8169,9666,5751,8332,4035,9339,14968,8772,10771,13278,5322,9017,12184,13123,2520,5493,6120,8391,11612,3630,8691,10454,8105,11540,13906,8381,9751,10538,8363,13235,12083,8204,4641,8599,9396]),(361377,[8369,9249,8271,7663,8809,11142,10701,7902,9439,7602,5736,15844,6170,4857,10754,9450,10293,6733,11298,11877,6560,9431,4691,12021,14453,11833,2902,7037,11354,5165,8475,8200,9674,6698,5300,9969,11313,8680,11102,14360]),(333564,[7946,7563,8751,9493,8223,15252,8429,5584,3635,11885,9369,10660,9971,9541,11154,7538,10333,2225,3715,13661,9745,8109,9409,6259,5675,1911,8312,8012,8411,7972,12519,7961,9960,5895,8345,10054,8094,6025,12249,3719]),(372412,[12816,6538,9930,8550,1782,9272,7458,4610,9792,9316,7578,6427,9228,12746,11762,7536,12482,12137,13757,12325,9707,6426,5288,6281,9793,5513,12353,12062,10592,10644,8715,14537,4260,13147,5489,8744,8107,12522,9464,12726]),(373482,[11567,7240,11214,11830,5787,9696,13635,8300,12145,13224,7953,5678,5289,9290,9522,9063,12479,12485,4675,11891,5105,7527,9544,14475,11676,10779,7114,7933,7023,11067,5641,9934,9320,9874,16130,7485,10483,2705,8571,8133]),(378502,[7030,11458,5455,11336,11088,4200,9850,12405,7541,10338,10778,7181,7750,5940,11910,11567,7210,3856,8915,11152,3220,10672,10843,11678,8805,10833,9589,9056,13614,9432,13006,14060,6946,13437,9995,13442,10341,11436,3860,7277])]
private def n5_1 : List (Nat × List Nat) := [(363740,[12571,8681,9561,7383,10317,7510,8716,9800,10606,8305,8758,6357,11484,8751,8112,9781,8688,8293,10090,10539,10038,9601,9085,7790,8383,11327,8864,10061,8231,7353,9548,7870,8651,9091,10446,8856,9462,7660,8292,8828]),(328956,[10396,11448,9222,13471,8627,7136,13182,15127,6134,7357,5152,7997,6052,9107,5708,6930,13253,9441,8653,5829,7864,8165,6432,7814,2686,9294,9858,10990,7278,6207,4061,7468,7525,6937,3382,5262,8482,12956,9217,6856]),(375312,[5775,4793,5016,6667,9556,11516,7808,14798,8564,5596,9764,10726,9849,9950,9823,9367,7981,13883,8495,10274,10644,12326,8069,7771,7788,7116,8717,8161,2779,9788,6527,6972,11633,16164,10923,13609,8309,10444,14994,12377]),(372056,[9269,8569,3340,10029,12252,4461,9849,7343,8796,11156,9168,8877,7764,7195,9474,13511,8696,10135,4197,9537,1828,8297,14194,11705,7384,7807,9447,10176,9425,7186,16544,12587,6909,9092,9705,13915,14256,14361,5857,7763]),(366109,[4895,7857,5787,13030,13173,11711,11259,3857,5767,13931,6112,10051,15246,8055,11243,8443,8369,16126,13153,6899,10271,13173,11308,4177,11194,11371,7228,8008,10150,8629,6133,7307,6382,8501,7924,8957,9090,8663,4603,8076]),(322786,[2356,5383,11148,4333,10009,9218,6549,7904,10697,7997,13507,7962,9654,11410,9775,12183,9088,6702,7037,6102,5182,6862,7081,7491,8284,9683,2215,9589,7607,13125,11903,6200,6300,8803,5175,780,11007,7209,9052,10224]),(352655,[12340,2113,4586,8220,3458,12147,5660,11208,13215,10721,10474,10358,7666,6022,9758,4904,10529,6185,8479,4283,12496,8098,14739,9174,13866,10214,7398,5979,14062,8753,10694,7607,10773,5295,10503,7536,7110,11607,9132,5293]),(380569,[13186,7249,11014,8573,3569,8621,11596,5665,8732,8909,12336,8355,7305,13255,11863,7377,7766,12263,12428,13419,8033,8521,5628,7026,9824,10687,16081,9432,8763,8777,10740,14898,4092,8802,4401,6951,5633,13722,13425,11652]),(354255,[7906,8667,10459,6367,12266,7795,6438,5467,10404,6580,10949,11515,9911,8579,11836,3765,8764,12577,14945,7074,4902,7071,6089,13257,2907,7140,10878,9576,12380,11285,9254,9673,14351,7425,11151,10033,7373,3110,9875,4261]),(336372,[8259,12749,9769,5094,6161,7574,8746,6030,4691,5676,6344,10568,3591,4777,6547,10608,7640,7130,9745,12771,7778,11606,6038,9016,11508,11729,4397,6426,13937,6239,7243,8628,13596,8297,5136,11952,9722,7075,7037,14542]),(365428,[10678,11536,14901,8234,9912,9657,2414,9737,10038,4185,8430,10244,9770,6982,12786,5174,8863,13863,7370,4748,5211,10439,10693,12880,6577,7022,11411,12071,11889,13349,6627,9908,11358,10094,11387,10261,7644,3832,7647,5606]),(398440,[10833,10997,14410,7973,4283,5677,12803,6777,7997,9121,11644,8312,7389,11890,16449,8358,8389,9494,11618,10063,12579,7542,10648,7598,10924,7244,13160,11971,11574,6799,8151,12874,6399,14368,9094,5510,9605,14298,11125,12500]),(364175,[3144,12738,5278,12339,10303,11049,6509,4529,10241,13065,10694,7814,12037,10916,10648,9331,6570,13540,12809,7130,13823,10787,9221,6465,11516,10383,6610,10721,7230,7979,3796,10386,5476,3820,9573,12539,10826,8790,4950,8600])]
private def n5_2 : List (Nat × List Nat) := [(373076,[9072,8070,9010,9139,10431,8744,8748,11050,9511,8438,8557,10082,9764,10936,8640,9044,10181,9250,7242,11458,11655,9816,8439,7056,8685,10719,10787,9582,10691,8230,9760,9380,9972,9365,9968,8593,7631,7028,7238,11114]),(315173,[7557,6080,10359,14507,5702,6385,10523,13442,6298,5770,7002,8228,7802,10724,6087,2899,8584,8318,9755,6843,6288,7893,8317,8823,5124,11097,11388,8934,3337,4899,7359,7244,9596,7616,6495,5059,9880,11162,6383,5414]),(367623,[9407,8451,12248,5871,13171,10200,9428,10345,6583,8006,4156,5481,8923,8524,3006,13892,8621,10762,11817,11735,12765,8807,8705,15168,13679,4304,11153,9733,6672,13060,10280,8881,9190,4644,8674,9081,5570,11898,8054,6678]),(375131,[6666,9356,4368,9180,12330,6964,9352,12680,9249,13586,11299,9754,4006,7999,8776,10320,6679,5586,12871,11331,3553,10660,13697,9766,5266,8183,8948,10016,11017,9104,14033,11845,7273,10240,10757,12971,10969,11937,3675,8869]),(353526,[5113,8821,5013,11352,13593,10569,9792,3877,7906,10612,9521,7162,14468,5629,11687,6318,9280,11298,11932,7583,11081,13815,10416,7055,9888,11170,8134,8473,8262,7888,2505,10321,4603,5598,10491,7633,9517,9454,6542,9154]),(349063,[9328,7072,12343,8263,14053,7827,2486,7750,11629,11796,10746,5744,9680,9861,9246,10668,10103,7834,6966,7748,5473,9828,3398,7975,7435,10487,0,9651,8614,9226,12176,8438,9794,10544,8482,1708,13079,9725,11131,10756]),(373395,[4882,12043,10887,11044,5235,12311,14411,7409,9748,15636,8587,9429,8571,8937,8366,10866,12155,9480,4220,10181,4899,7151,13498,10422,9842,8750,7067,8264,4959,12216,8135,13680,13983,8981,12082,5562,4587,3830,11653,9436]),(376625,[12992,5958,14614,8081,5411,10388,9818,3788,11168,10712,10084,3036,6748,9489,12815,7872,9671,8889,12965,10824,10769,6744,8507,4847,6998,7878,13594,11791,9637,7806,8630,13166,5411,14217,6078,11315,8996,12276,10820,11822]),(370470,[10342,9849,13494,7430,13478,5379,9759,7352,11315,4002,8575,13781,9270,10055,14516,4679,8280,12588,12691,3711,6695,6726,7617,11116,5000,6398,9287,7301,12386,12351,9519,9096,12426,7432,13805,11363,7830,6249,9934,7393]),(360111,[10031,12008,11952,6509,7524,10038,10812,6277,6273,5127,8488,14330,7435,6162,9142,10016,9932,8390,11654,9428,7652,10208,7325,12527,15010,11738,5252,7491,9388,979,8648,7170,9988,11904,5543,11017,10546,7406,6292,12499]),(392635,[8644,14406,13048,8440,8760,9557,5696,10568,12394,8610,9527,14178,12801,10818,14595,9290,7349,13756,11745,5022,7384,6230,8506,14057,4636,7466,13418,9369,12552,11513,8510,9660,11969,7722,8940,11141,9611,6020,8659,6068]),(334453,[9101,9148,7859,3835,10776,8011,4919,7827,9310,9062,15161,5297,10554,11576,8464,12969,10647,7046,7843,4581,8538,7231,4351,8883,6581,9767,3683,8685,7042,13052,11006,7353,9082,8469,5791,2837,11166,7446,7352,12152])]
private def n5_3 : List (Nat × List Nat) := [(370624,[8165,8445,9745,9613,10664,9464,8374,8960,9676,8968,9908,8671,9396,11077,8195,9096,9413,6594,8979,10501,10876,7665,9099,9564,8699,12571,10492,9715,10905,7952,8143,8895,9797,10293,8659,11273,7362,7224,7839,9697]),(346078,[14658,8120,3453,6315,8808,9075,4080,11824,12333,10850,6227,9286,7133,6158,4903,3594,8449,8570,9921,3558,13382,6156,14571,4207,12778,9760,7940,7158,10548,9962,11719,11464,9296,11081,8546,7101,5001,9742,11122,7229]),(360309,[5566,8993,13051,5122,13817,9901,9631,7955,8170,7418,7997,7312,7041,6320,6363,11208,9915,8053,9833,10730,13398,10310,8304,13695,11659,5918,12268,3965,6862,13671,8158,12310,8775,4706,9518,7985,5153,15109,7343,6806]),(368206,[10869,6895,4852,12165,11597,6762,7136,8797,8511,11460,12258,8424,5604,7069,9431,13562,7344,8408,7329,7895,2524,12121,12177,13933,5641,6243,10360,8510,10623,4885,12637,13245,6947,12184,11401,11448,9443,11634,5552,10330]),(352551,[4896,12883,4656,13465,10608,8186,6427,5370,6177,9816,8991,4742,13555,10139,9650,10686,8183,14731,11777,6362,7833,10904,9294,3286,12797,12241,10029,6687,9099,7294,5716,7071,4633,4263,14409,9660,10336,8413,7052,10234]),(320257,[8529,9951,7158,7621,5754,11352,5986,5852,2988,9553,6474,8151,8712,7309,10979,3976,5090,4182,2657,15124,11422,9476,8150,6479,5036,5575,6591,5908,10573,7613,12514,9442,9411,4699,10080,12820,12293,6981,10247,7549]),(389560,[7829,13149,11882,12332,5805,8035,12841,7814,15045,17581,5986,9506,6534,10962,8348,11923,10125,9381,6113,10765,5898,9348,11685,10204,9177,10185,7149,8759,5660,12649,7406,9182,13031,7434,16114,7646,8459,5420,11576,10622]),(372380,[12205,5800,11800,7403,2831,6925,10019,3218,10075,9651,8651,7261,6348,11761,12182,9561,9932,11089,14475,12484,9620,5623,5113,5325,9149,7836,13869,13946,11160,9028,9290,13538,3473,11379,7609,7143,9921,12517,12800,10370]),(349061,[10236,12944,7591,9745,8323,13333,9135,7425,5248,10697,9830,12723,12880,10899,13413,7520,9586,2801,3926,13380,9748,5121,7366,8555,9224,1487,9257,6913,8020,7730,11020,6163,6496,6892,7954,11012,9918,6787,12759,5004]),(361472,[12454,10809,9486,7748,4908,9370,10955,7515,7542,8724,9980,13389,9297,3909,7986,10779,11742,12416,9632,10862,8395,9936,5754,10770,14203,10906,5320,7806,7983,6503,11258,6969,11423,9438,1732,9872,8820,6143,4712,14026]),(366366,[12421,7401,5832,9775,4200,10919,7866,12949,14246,8284,7834,9181,8456,8056,6715,6120,13372,5832,5777,2099,10385,11707,12947,6166,13663,7907,8932,9146,15850,9963,11350,9196,8516,7777,8728,9611,8039,10444,10285,8419])]
private def n5_4 : List (Nat × List Nat) := [(380159,[8227,8027,8281,10911,10623,10179,10411,10761,10855,8086,10255,8979,9358,9599,10945,8899,9718,9041,8326,9872,9176,9810,9113,9992,11137,8665,9496,9237,11943,8432,10160,9351,9572,7436,9112,6429,9292,8276,11320,10857]),(310476,[5890,7870,10536,12212,7492,7594,13390,14925,7694,8240,6965,9631,7001,7590,5482,5914,9133,10709,5607,6736,7231,4873,6109,8402,3172,8356,7601,11824,8243,3542,4952,8644,9545,6728,4709,4775,6866,11879,7150,5264]),(352265,[4432,7446,4224,7516,7876,7130,10183,12044,9244,4380,12481,7588,5342,8197,9374,9588,8309,12005,8485,11844,10998,11134,7710,6778,6965,7436,9942,8513,4968,11149,4844,4670,9632,15425,10567,13498,8718,7675,15295,8660]),(356719,[5626,4910,6385,8864,7660,5847,9811,10473,13174,6784,11008,10413,9909,8697,9041,9338,5883,10002,6624,11196,9926,12132,7900,5875,7477,6123,9701,7662,6556,13978,1364,5316,11526,15354,11797,11356,6696,11388,9684,13263]),(368208,[8922,12193,6028,9214,9442,1361,10401,7678,8327,9631,12127,11229,8269,8019,11810,11988,5251,5771,9644,9252,7634,8768,13982,11711,8025,6099,11422,9312,8834,3864,14212,12425,9353,13512,10630,5960,12242,13095,4193,6378]),(378932,[4878,16596,5324,10710,11471,11710,6268,7486,10097,12598,8232,8515,12503,10323,12285,11983,7235,11964,13618,6533,12598,12254,7518,5457,10815,12312,11510,12068,8117,6351,5220,9019,7436,4867,9500,11250,10440,8842,5328,7701]),(362619,[7796,9818,11308,5946,7484,9429,4798,10119,10473,11287,15045,9910,12005,10130,9220,11315,10691,9848,8439,5160,9226,9068,5374,10306,5746,11698,4976,7103,5488,13376,15067,6679,7497,9560,4171,5591,10134,10210,6600,14528]),(368181,[8776,9846,11922,13450,5598,8794,11768,8138,9670,13391,6675,5268,6200,10083,8172,9586,10989,7035,7234,9980,7190,5837,9588,13068,10930,15614,7265,6815,4973,12047,7639,9869,7160,11411,17252,7382,10317,3300,9572,8377]),(375235,[13661,5700,10976,9190,2940,11977,9049,3834,8494,8673,7964,5458,7788,11820,14790,9512,11136,10061,14927,12274,9491,6775,6082,6317,7313,8416,11904,12034,9584,7667,7728,14731,5890,12843,6669,7939,8225,13664,10997,10742]),(379231,[8873,9128,13913,9286,11310,8115,7249,5893,9227,6987,10910,10820,11414,10090,10392,3760,9723,14206,11623,6073,6529,8202,7864,14709,2544,10755,11780,9428,14908,12389,9298,7310,11405,8517,10322,14342,9448,5653,10579,4257])]
private def n5_5 : List (Nat × List Nat) := [(364421,[6803,8869,9347,9362,9197,8848,9319,9059,10640,8845,8636,6669,9011,9444,11024,7860,9468,8209,6658,10554,11284,7929,9578,8936,9708,9417,9709,10934,10054,9364,10742,7540,8847,8928,7198,10203,7974,7986,8339,11929]),(318127,[8492,8030,12281,11401,8002,3859,11242,16259,7810,8571,5974,7816,7897,10105,8633,5768,10324,6655,8738,3487,8729,6786,7911,7674,4571,7540,9388,6828,4640,4023,3877,10616,10203,4187,3206,9915,10728,9938,7748,8275]),(356745,[5866,4370,4267,9914,7510,8566,8779,10422,8739,6309,11092,10529,8293,6312,7217,11153,6418,7957,8649,8689,10063,10868,7456,7188,8669,10443,11004,8596,2101,13526,4705,7626,9511,14738,9726,13763,9575,8602,16305,11229]),(358425,[9909,10844,11261,4329,12827,9317,9903,8431,9002,9634,6601,8594,8326,7885,3754,16576,8646,11252,9826,12053,14750,3880,7560,13559,11347,2114,11710,7897,7834,10759,7356,6613,6957,5267,11143,8134,7995,10978,5995,7607]),(383807,[11290,7852,1801,13194,11409,5136,12285,8470,7958,11025,11639,8998,7356,8969,10743,15334,6596,8168,7497,6583,6004,10253,12065,13840,6767,6555,10021,8998,12805,7374,14321,13323,9297,11914,8969,11865,9775,12002,5739,9617]),(365879,[5830,10595,5323,15733,11254,10013,3753,5323,10877,11858,9904,7898,13964,9976,11162,9565,8489,12514,13366,7893,10597,12478,7899,5126,13060,8937,4819,12475,7320,8160,3540,12604,6919,4492,9200,10761,11057,8091,5364,7690]),(345367,[12035,7753,6980,10519,8026,13097,8221,7021,3173,10885,9055,11432,11084,10526,11252,7450,9341,2553,6790,13027,10656,10958,7613,6016,6271,5494,9634,8634,6688,6444,14615,6798,9525,5228,10127,9880,8535,5602,13700,2729]),(359890,[9604,11532,10412,11537,3972,9626,10839,5892,13235,13763,5928,4155,5912,12583,5019,11256,9784,5899,7411,9401,3814,11109,10815,11504,11634,10285,10689,8239,8055,9500,6845,6990,12017,11244,13636,5884,8807,4195,9747,7121]),(350591,[11291,12166,9633,4805,5916,7628,7990,5526,5351,3937,6730,13562,5646,7579,5895,9480,10246,8849,11097,12789,7748,10392,7271,10680,12872,11802,3068,9422,12744,3420,6653,9165,12162,9313,4725,12513,10834,7595,8418,13678])]
private def n5_6 : List (Nat × List Nat) := [(382263,[8872,8901,9902,10320,11373,10930,8840,10513,10036,8371,8616,11030,8001,10079,9922,10661,8544,8418,7334,9657,12577,9384,8851,8782,9110,11823,10292,8738,9821,7729,9685,9527,10255,9215,9490,7996,10231,8626,9097,10714]),(335127,[8595,8795,10395,13999,6174,6988,12453,14738,10140,8716,7623,7823,8630,10103,7133,6120,8537,11770,8169,8258,4178,8011,4136,8769,6056,10799,13574,7309,5919,3243,8683,10428,9403,3811,1042,6689,8277,12615,11272,5754]),(350767,[12030,5914,4181,6543,4182,8851,5621,13692,11146,10836,9241,8753,8066,4806,8287,5780,6069,8883,9661,2735,12616,6241,12358,6401,15160,10726,7595,8818,13505,10378,12037,8470,8618,6573,11840,8532,5397,11025,10790,8410]),(364653,[7491,6445,11469,10044,11923,8914,9467,7020,5893,8872,6193,7825,7472,9841,3211,11635,8515,12354,11207,12362,14017,6737,9120,14388,14507,2758,9114,7856,7726,15650,10836,10734,9431,5123,6057,7254,7274,12352,6591,8975]),(381998,[9374,6276,6348,12743,10743,6705,7729,11741,8085,8546,12246,10367,7518,5204,9071,14183,11460,5989,8729,10497,2630,11646,13630,12358,7759,6530,10676,12854,12063,7152,11667,13626,6883,11256,9719,11476,11156,12952,4486,7925]),(342227,[9384,12501,9660,5475,4630,10880,10078,3667,10043,7850,5795,11575,5552,8850,5350,10110,9690,5795,11151,9610,5412,13621,6283,11105,13611,10065,6757,7829,11834,3992,7421,4945,13355,10717,5173,10190,8749,7011,6207,10304]),(331241,[14017,9425,6471,9109,7932,11735,8530,6479,3218,11058,8303,9890,9724,10475,10097,6212,7705,2355,4473,12789,12294,9657,7416,6840,5239,2696,9494,10570,9776,8984,11997,5142,7685,5491,8965,10689,9881,3750,10307,4371]),(349925,[11987,13912,8224,10398,7202,13400,6616,9164,1816,10495,8485,11968,13056,8903,9604,6005,6672,4392,5267,14889,9598,9018,10439,6073,6622,3939,6204,5933,7426,10502,10887,6584,9035,9766,9732,8923,11919,8824,9947,6099])]
private def n5_7 : List (Nat × List Nat) := [(370309,[6810,8377,9628,9354,9855,7727,10471,10390,8561,9797,9795,9705,7943,8673,10047,8561,10878,10239,10144,10324,10491,7885,9649,9522,9391,7560,8238,12136,10421,7310,10496,6769,7778,8577,9140,9822,8623,8060,10770,10392]),(325001,[6947,8819,9468,5963,11981,9556,7062,7805,10526,7700,13404,4514,8849,11487,8332,11575,9436,6921,8060,5048,7823,7259,7331,5080,6234,9023,963,9105,9450,13845,12565,6836,6468,10173,1953,1452,11161,7462,6998,10367]),(355622,[13688,6568,9786,6831,4042,11245,2965,14795,10274,7925,7468,9433,7541,3241,12880,8274,8364,12385,6926,4784,9118,8222,15937,6760,14288,7180,8286,9128,13229,9615,7725,9912,8862,9363,9020,8119,9073,8206,9441,4723]),(380759,[10252,9019,14793,4458,13228,8628,9427,9461,5959,7889,9158,6143,11803,9136,3738,10804,8976,9578,11056,11134,13418,9876,11016,15697,15149,5656,10106,8665,4784,12806,8356,9359,11344,7049,8360,9846,7329,13469,7830,6004]),(360071,[9096,10113,10802,5470,10840,9443,8236,5774,9477,3855,10882,12346,7613,11444,10853,4003,6515,11524,11384,4099,5720,8165,6903,13367,2712,8700,13308,11593,14375,12789,8161,9403,12679,6927,12483,10322,7961,5916,10099,4719]),(366840,[15320,14918,8375,7870,10335,8925,9821,9580,4652,5455,6015,15469,6681,5029,7262,8967,10589,6333,11496,11423,5265,10922,7032,8815,13750,12597,6540,7620,10012,8397,7901,7431,11472,11273,5242,10741,7930,6250,7442,15693]),(383893,[6366,13286,12930,8878,6011,13922,15106,6663,12800,13804,7123,8352,8399,9462,7811,12054,14976,9391,5630,9460,8051,8234,14286,8760,6615,11599,8244,8631,4147,7371,8298,13987,12983,9680,14029,4898,6376,5324,10736,9220])]
private def n5_8 : List (Nat × List Nat) := [(386031,[8660,10974,9142,9484,8611,11216,9615,10282,9798,10335,8794,8443,10644,10603,11766,8829,10874,7163,9934,7635,11399,11156,7738,10548,9737,9255,10250,9617,9172,10122,9083,8101,9632,9491,9177,9500,11130,10163,9235,8723]),(320394,[9337,5505,9727,13234,6188,8750,11071,15375,8248,8152,5159,8244,7484,12172,1758,7650,14643,8358,6886,3127,6020,8723,4841,5377,5095,6995,11251,9918,8032,4015,6513,8012,7651,6192,6726,11522,7873,10217,5731,8622]),(352369,[6146,5730,4648,8393,8677,8494,7549,12488,9793,5765,11301,7948,6999,10217,11237,9565,5217,12483,7012,12088,8360,11689,8925,6655,7692,9485,10629,8535,3342,10454,3389,2356,10892,15775,10184,12122,6423,10496,14462,8754]),(377789,[9804,4302,14745,7871,14943,6504,10215,7450,10031,7664,8176,4878,12535,5126,3454,16455,10995,9129,7715,11908,13615,8053,6962,12896,13193,7999,11216,8288,9359,11226,9481,9842,10312,6594,9297,11634,7570,10930,9532,5890]),(381348,[8382,7526,4712,8603,12802,5674,9718,7646,12728,10341,10019,11462,6955,5822,8388,12531,7701,6248,10262,10786,3825,12524,14481,11494,4953,9669,8080,14151,10192,7041,12966,12076,8389,12069,8407,13348,14695,14660,6010,4012]),(384732,[9858,12110,13564,14100,8363,7709,7868,9666,15556,15782,5422,7661,5866,9803,5965,9603,11935,11044,7212,12346,4152,8428,10453,12318,9500,9560,5036,7419,5790,9542,8189,9204,13149,9440,15501,4424,9410,6468,14092,11224])]
private def n5_9 : List (Nat × List Nat) := [(364886,[9191,9593,10428,10004,8598,9145,11360,9430,8441,6347,10304,8955,8655,9467,8946,7776,6397,9399,7734,9744,9037,11005,9049,9077,10122,10339,11123,10104,10016,9417,10815,6313,7170,8601,9955,8271,8377,7593,8868,9720]),(323641,[10563,9637,7566,12184,8131,6170,13510,15201,6158,7800,5813,7740,9696,11280,6603,6769,8003,7131,6431,5257,5966,3093,5539,8831,6756,8692,9835,10479,8617,7280,1825,9056,10334,7360,5372,8288,8488,11184,6169,8834]),(353865,[13452,7536,5453,7418,5079,7052,5934,11912,13680,7367,9969,10275,9415,6851,8319,4375,9325,7642,8385,6437,10825,7068,16424,5334,14042,13246,7374,5985,11678,10619,9064,8696,10605,5668,8244,6611,8326,13358,10060,4762]),(375007,[11278,11720,11593,3741,12348,10641,10220,10088,7052,6305,6820,5678,11793,9639,1533,12859,10644,9309,9737,11559,13961,10491,8470,13926,11583,6577,9313,8523,6634,12518,8428,12042,7860,5552,8936,10401,4748,13918,9679,6890]),(329736,[8765,9054,7449,8455,8213,10167,5848,5338,2856,11070,8318,10554,12159,8258,10306,4778,10197,5852,1897,12930,10113,5634,8241,5785,7694,3639,10168,5660,7130,5221,13358,8516,7110,7878,12650,11513,10537,8291,12236,5898])]
private def n5_10 : List (Nat × List Nat) := [(379217,[10115,10924,8429,8980,10686,10546,12449,11361,8064,8802,10624,9868,9032,8317,9166,8671,7649,9368,9218,9787,10514,9843,9089,8317,10067,10530,9521,10499,9785,9070,10087,8521,7062,8568,10515,7475,10597,7345,9995,9761]),(353833,[6041,10143,9129,5937,9448,10789,6615,9373,9104,8961,11376,8467,13361,9379,6137,13753,11414,6756,9252,5151,8514,9404,8771,9680,1139,9888,3424,8098,8583,11984,11634,7612,8309,12043,4473,3687,11551,10216,11990,12247]),(349416,[10887,9153,2858,7902,5430,9801,4968,10982,14076,8285,6770,10628,7167,8223,4047,1776,11374,10584,7607,3098,14344,7095,15272,4878,11241,10079,7707,5607,9667,8977,12772,12372,8670,11347,9844,8448,7345,9566,10100,8469]),(333720,[9786,8091,8175,5245,7260,11308,11051,3411,5263,7704,3000,11961,8084,4298,9511,9584,8465,11829,11392,9314,5566,11630,7625,9943,12384,13766,6432,6003,10628,3838,8510,4245,11420,10923,3757,10044,9423,6044,5467,11340])]
private def n5_11 : List (Nat × List Nat) := [(377001,[10882,8304,10089,8265,11237,11094,10949,10928,9374,10915,9664,8962,8800,10102,9022,7668,8044,9435,7670,10275,10341,10046,9111,7276,8710,9447,8946,9830,11040,9737,8516,8072,9479,8801,9451,8785,10407,8502,6932,11893]),(309593,[7118,6401,12487,12078,10206,3269,9690,14924,5000,10960,8503,6225,7862,9212,5266,4967,9165,9748,8060,5031,5735,8308,7672,7518,5897,7372,10340,5398,5487,1173,4407,10694,7420,4254,5479,8216,8859,9880,9711,9601]),(353086,[8706,7973,3368,10233,9772,2451,10912,9874,9565,10273,6848,8692,5084,5870,13207,13783,6659,7917,10076,10563,6168,7541,13813,9115,4849,6720,9281,10513,9831,9109,15140,10905,8662,10077,9247,10758,10369,9722,1189,8251])]
private def n5_12 : List (Nat × List Nat) := [(357157,[7128,7250,10370,8850,10000,9437,8710,8004,10041,7092,9465,8575,11001,9852,8949,8316,8416,7311,7673,9711,8310,7252,8105,8929,9510,10886,9463,8586,10295,7293,10995,8119,8251,9135,11170,10548,7056,9141,7286,10676]),(370759,[7537,6454,13025,4553,13037,8030,11314,9569,8012,10264,5072,9669,7785,6797,4178,13465,7471,7041,12979,8896,13632,7909,8565,10721,14107,5162,11423,9359,7216,15328,11533,8585,9044,3862,10044,9351,8451,12728,10363,8228])]
private def n5_13 : List (Nat × List Nat) := [(364272,[10427,6699,8530,10409,11391,10530,9708,8621,10500,6741,8681,9499,8835,12030,7914,8627,6710,8658,8126,10574,9746,8464,8115,8191,9963,9980,9496,9533,8696,9157,9354,10304,8573,10976,9445,8840,7871,7054,8089,9215])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 40 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9023 3256581160 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9023 3256581160 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9023 3256581160 cN5 5 9 = true := by decide
private def cP6 : List Nat := [1,2,3,4,5,6,7,9,10,11,13,15,16,17]
private def cSh6 : List (List Nat) := [[11,0,1,1,6,2,3,5,11,7,9,8,7,11],[0,11,0,1,5,6,2,4,10,11,8,9,8,7],[1,0,11,0,4,5,6,3,9,10,7,10,9,8],[1,1,0,11,3,4,5,2,8,9,11,11,10,9],[6,5,4,3,11,0,1,0,2,3,5,7,8,9],[2,6,5,4,0,11,0,1,6,2,4,11,7,8],[3,2,6,5,1,0,11,1,5,6,3,10,11,7],[5,4,3,2,0,1,1,11,3,4,6,8,9,10],[11,10,9,8,2,6,5,3,11,0,1,2,3,4],[7,11,10,9,3,2,6,4,0,11,1,6,2,3],[9,8,7,11,5,4,3,6,1,1,11,4,5,6],[8,9,10,11,7,11,10,8,2,6,4,11,0,1],[7,8,9,10,8,7,11,9,3,2,5,0,11,0],[11,7,8,9,9,8,7,10,4,3,6,1,0,11]]
private def cU6 : List (List (Nat × Nat × Nat × Nat)) := [[(5,9,12,20000),(5,9,12,20000),(6,9,13,20000),(6,8,12,20000),(6,9,13,20000),(6,8,12,20000),(7,10,12,20000),(7,10,12,20000),(4,10,13,20000),(4,10,13,20000),(5,9,12,20000),(6,9,13,20000),(5,9,12,20000),(6,9,13,20000),(7,10,12,20000),(4,10,13,20000),(4,10,13,20000),(7,10,12,20000),(6,8,12,20000),(6,8,12,20000)],[(4,6,8,20000),(6,8,11,20000),(6,8,11,20000),(4,6,8,20000),(7,8,13,20000),(7,8,13,20000),(4,6,8,20000),(4,10,12,20000),(4,10,12,20000),(4,6,8,20000),(5,10,13,20000),(5,9,11,20000),(5,9,11,20000),(5,10,13,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(6,8,11,20000),(7,8,13,20000),(6,8,11,20000),(7,8,13,20000),(5,9,11,20000),(5,9,11,20000)],[(7,9,13,20000),(7,9,13,20000),(4,5,10,20000),(4,10,11,20000),(4,8,13,20000),(4,10,11,20000),(4,8,13,20000),(4,5,10,20000),(4,5,10,20000),(5,10,12,20000),(5,10,12,20000),(4,5,10,20000),(6,9,11,20000),(6,9,11,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(6,9,11,20000),(6,9,11,20000),(7,9,13,20000)],[(5,7,9,20000),(7,8,11,20000),(7,9,12,20000),(7,9,12,20000),(7,8,11,20000),(5,7,9,20000),(4,8,12,20000),(4,8,12,20000),(5,7,9,20000),(5,10,11,20000),(5,10,11,20000),(5,7,9,20000),(6,10,12,20000),(6,10,12,20000),(7,8,11,20000),(4,8,12,20000),(7,8,11,20000),(4,8,12,20000),(7,9,12,20000),(7,9,12,20000),(6,11,12,20000),(6,11,12,20000),(5,10,11,20000),(6,10,12,20000),(6,11,12,20000),(6,11,12,20000),(6,10,12,20000),(5,10,11,20000)],[],[],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[]]
private def n6_0 : List (Nat × List Nat) := [(71524,[3742,3029,2291,3109,2717,2760,2960,2572,2517,2908,2399,2797,2506,2306,2106,2918,2245,2989,2462,3319,2794,2708,2987,3219,3005,2159]),(69244,[2718,2861,1895,2874,3174,2892,2749,2489,2103,1274,3641,1620,3612,3049,4349,4545,2519,2707,2096,1733,1638,1753,2931,3235,2785,2002]),(69836,[1319,2891,3842,2733,701,2622,3457,2138,3749,1031,2918,2527,2443,2649,2190,2697,3179,3964,2563,2867,3512,3887,2356,3227,2803,1571]),(68378,[1019,2920,3614,2836,1042,2759,3223,1903,3761,1566,2104,2826,1720,2609,2054,3816,2840,4172,2861,2511,3091,3065,1706,3433,2553,2374]),(65790,[2518,1719,2417,1997,2869,2322,3677,4300,3491,3624,1660,1604,3160,3748,1401,2440,2557,3070,2152,2714,2268,1078,1108,1940,3147,2809]),(68673,[2920,2820,4020,3686,2197,3664,925,1796,1982,2703,2645,2472,2622,3731,2979,1566,1998,2357,1556,2488,3392,1176,2496,3611,2858,4013]),(73594,[3316,3058,3351,4190,2793,2033,4259,4214,2774,1201,2290,3870,1612,2074,3200,2785,3314,1808,2090,2152,3395,2380,3660,1338,2288,4149]),(79451,[3790,1823,2538,2528,2879,1967,2136,4332,2479,3138,3888,1514,2329,3495,2884,3399,3070,3237,4077,2839,4305,4319,2419,3718,2301,4047]),(69514,[2744,1345,2698,1466,4084,2755,1724,2002,3634,2109,753,3524,2703,2757,3637,2405,2118,3534,3924,2128,3276,2407,4003,2324,3397,2063]),(66012,[2540,2938,2911,2270,1930,2808,2477,3726,897,3004,4016,3832,1179,2394,3048,1323,2658,2608,4082,2036,2022,2348,2173,2164,3483,1145]),(63762,[2451,1898,1071,1799,2226,1658,3638,595,1609,3117,2579,2962,2783,3323,3104,3024,2844,1275,2887,3285,4388,2740,2429,2067,1291,2719]),(69604,[2032,3232,2862,2415,2380,1495,2408,2983,3003,4656,2833,2805,3799,802,3689,2084,2055,3284,1182,1634,2012,3850,3049,2974,2834,3252]),(67933,[2403,4188,2444,1622,2575,2775,2974,2900,1790,2751,4319,3395,2145,2040,2048,1070,2414,2674,4882,1479,2676,1885,1766,2736,3872,2110]),(72281,[3128,1782,3435,1627,4600,3117,2443,2063,2981,2513,1434,2573,3189,2650,3133,1115,3698,4171,3181,1715,3295,3161,4105,2760,2680,1732])]
private def n6_1 : List (Nat × List Nat) := [(70468,[3846,2851,1949,2992,2337,3038,2629,2510,2695,2941,2530,2953,2715,2351,1906,2904,2442,2926,2365,2749,2784,2691,3103,2809,3049,2403]),(70140,[2622,2807,2277,2375,3343,2833,3286,2514,1641,1478,3364,1614,3868,2988,4017,4242,2932,3138,1892,1990,1308,1503,3136,3656,3275,2041]),(70523,[1434,2906,3439,2268,445,2878,3097,2680,4340,1225,2810,2712,2064,3125,2235,3431,2972,4008,2557,2878,3332,3252,2719,3187,2613,1916]),(79541,[3722,2210,2855,2508,2898,2102,2223,4173,1846,3033,3474,1517,2384,3319,2737,3422,2694,2977,4188,3049,3956,4086,2497,4117,3222,4332]),(62450,[2211,2454,2256,2077,2394,3365,3359,4295,2948,3014,1366,979,3276,3375,1405,2135,1793,2707,3096,1882,2337,1759,1701,1205,2063,2998]),(67230,[3155,3350,4011,2612,2531,4187,1036,2154,2812,2333,3112,1673,2392,2959,3282,685,2363,1682,1172,3307,4017,1580,2453,3430,2178,2764]),(77080,[2425,4319,1793,4505,2895,3356,2450,2386,2468,2157,2535,2756,3565,3674,3615,1510,3156,3136,3632,4402,1753,4281,2587,1734,2806,3184]),(72162,[2333,2012,4105,2551,2866,2637,1852,2256,3404,3514,3560,2129,2584,2644,1616,4033,3367,1488,3406,3987,1674,2283,4080,1377,3371,3033]),(71648,[3007,2145,3304,1959,4346,2469,2398,1790,3519,2442,670,3178,2337,2788,3962,2173,1977,3864,3750,1969,3076,2845,3802,2274,3541,2063]),(66683,[1851,2698,2098,2218,1794,1233,1554,4059,2865,3965,2491,2804,3491,781,3766,2003,3037,2875,1392,2714,1807,3490,3356,2962,2124,3255]),(69912,[2091,2728,1910,1608,2537,1847,3333,1362,1575,3370,2590,3938,3799,3141,2831,3273,3844,1763,2424,3398,4858,2280,1920,2331,2486,2675]),(64858,[1433,2994,2613,1938,2218,1156,2347,3160,2279,3529,1830,2950,3245,775,2934,2255,1899,2517,2155,2886,1267,3713,3721,4210,1869,2965]),(70016,[1759,2744,2253,2548,2980,3308,3183,3291,1399,3740,4032,4268,736,2377,2875,2240,2281,3365,4049,2586,1859,1598,2242,3098,3025,2180])]
private def n6_2 : List (Nat × List Nat) := [(68697,[3327,2680,2233,3103,2295,2991,2899,2173,2303,2790,2457,2710,2860,2454,2072,2732,1517,2654,2758,2671,2687,2983,3024,2699,3088,2537]),(68500,[2917,2763,2339,2668,3245,2461,3000,2577,1659,1343,2961,1040,3837,2410,3921,4297,3117,2888,2320,2232,1431,1744,2375,3621,3220,2114]),(78968,[2960,4205,1738,4346,2823,2682,3180,2386,3184,2835,2566,2552,2775,3874,3801,1542,3634,3354,3362,4687,1656,3314,2651,2196,3202,3463]),(80538,[4151,3044,3151,2337,3116,2381,1939,4567,2398,3005,3152,1962,2252,3622,2805,3953,2450,2757,3995,2661,3803,4442,2586,3734,2478,3797]),(64631,[2052,3190,2362,2398,2356,3530,2444,4692,2516,3234,1235,1295,3692,3043,1348,2754,2961,3367,2376,2105,2961,1869,1487,833,2355,2176]),(71302,[2577,2146,2350,3789,3815,3162,4062,3895,3041,970,3093,3696,1847,1777,2366,2688,3077,1852,1099,2147,3570,3286,3341,1285,2375,3996]),(68606,[2274,2594,2035,1607,2445,2148,3282,1589,1378,3856,1888,3967,2583,3703,3432,4178,3399,1006,1797,3599,4187,3026,2022,2302,2136,2173]),(72534,[2201,2254,4322,2608,2754,2733,1789,2116,3913,3513,3962,2141,2741,2139,2210,4081,2685,1352,3851,4089,1985,2128,4066,952,3128,2821]),(66906,[2343,2367,2717,3203,3176,2052,2152,3417,989,2836,4567,4976,1425,3264,2497,1780,2285,3215,3718,2144,1755,1632,2106,2657,2369,1264]),(73207,[2066,2356,4459,3218,3558,2577,3091,1895,2488,4324,3076,1619,2633,2080,1089,3177,4245,1784,3776,2540,1886,2622,4476,2456,2948,2768]),(67009,[1880,2355,1498,899,3216,2674,3738,842,1801,3765,2789,2926,2372,3239,3592,2705,2983,1454,2847,3411,3893,3494,1822,2037,1895,2882]),(68876,[2190,2301,2697,2210,1676,1722,2601,3450,3795,3679,3246,3180,4278,1867,3798,1398,1851,1993,2110,2270,1757,3507,3315,3550,1308,3127])]
private def n6_3 : List (Nat × List Nat) := [(70714,[3476,2841,2060,3154,2601,2791,3173,2398,2830,2994,2682,2643,2369,2781,2048,3008,1673,2673,2482,2848,2708,2693,3124,3035,3024,2605]),(70563,[2243,2369,2135,4087,3028,2963,3290,3826,2931,1449,2544,3546,1939,1507,2762,2616,3675,835,2086,1744,3529,2727,3298,1827,3438,4169]),(77687,[2613,3987,1914,4380,3134,3258,3235,2149,3441,3134,2874,2444,2796,3844,3997,1328,3482,3426,3465,3777,1494,3785,2573,1915,2003,3239]),(78865,[3885,1778,3097,2394,3259,2399,2128,4473,3106,3789,4026,1689,1860,3156,3396,3745,2858,2886,3577,2348,3716,4320,1393,3507,2863,3217]),(68951,[3440,3645,4493,2864,2487,4165,799,2141,2508,2661,2995,2385,2549,3013,3189,1387,1946,2430,902,2992,3924,1255,1979,3079,2485,3238]),(66144,[1566,3181,2562,1829,2506,497,2081,2890,3262,3645,2712,3731,3627,1442,3044,2250,1625,2658,1513,2211,1265,3578,3144,3406,2179,3740]),(65748,[2751,2833,2149,1140,2241,2113,3911,866,1361,3355,2085,2834,2716,2803,3279,3094,3342,1251,2571,3824,4190,3231,2006,2175,1301,2326]),(70837,[3346,1131,3228,1809,3756,1951,1932,2114,4065,1844,1303,3115,3143,3248,3989,1931,2086,3284,3369,2269,3536,2585,4397,1974,3930,1502]),(74900,[2254,2089,2322,1177,5167,3867,2541,2498,3785,2314,1576,3584,2434,2655,3437,2109,2709,3743,3112,2769,3297,2727,4086,3351,3358,1939]),(75174,[2287,1886,4750,2710,3133,4097,3047,1819,2910,2956,3551,2775,4175,2325,1292,3197,2920,1343,3593,3638,1505,3206,3338,2347,3085,3289]),(70495,[2509,2433,2275,2213,2227,2569,4092,896,1148,4235,2158,3075,3367,2097,3393,3211,3741,2769,2227,3272,4446,2958,2155,2227,2131,2671])]
private def n6_4 : List (Nat × List Nat) := [(68246,[3184,2300,1972,3405,2947,2715,2528,2178,2898,2680,2513,2793,2793,2170,1883,2845,2156,2770,2912,2948,2896,2903,2514,2850,2185,2308]),(68015,[2824,2944,1871,2816,3314,2444,3102,2350,2068,1475,3808,1819,3481,3179,3536,3969,3353,2465,2198,1485,1116,1767,2430,3967,2456,1778]),(68180,[1594,1946,3290,2805,0,2365,2877,2619,3297,993,2671,3030,2517,3582,2084,3090,2917,3531,2422,3021,3040,3378,2640,3286,3328,1857]),(63989,[2725,2713,1887,2740,3076,2549,2818,2248,2119,1063,3379,1111,2954,2950,4359,4177,2333,1956,2549,1435,1179,1748,2709,3085,2174,1953]),(69638,[2355,2854,4764,3437,2614,4289,1860,2006,2491,2700,2812,2175,3303,2849,3068,714,1759,1338,2344,2896,3301,1899,2189,4266,2446,2909]),(72071,[3309,3119,2963,2990,3771,2776,4100,4106,3407,827,2321,4035,1634,2324,1990,2742,3121,1310,1379,2226,2874,2887,3212,2244,2386,4018]),(77226,[3194,2623,3584,2490,3647,2294,2328,3753,1306,3388,2815,807,2194,3077,2255,3114,3291,2628,4586,2083,3646,4863,3641,3907,2575,3137]),(67048,[2522,2626,3032,2703,2721,2402,2236,3705,1355,3026,4587,4510,1225,2424,2901,1657,1953,3523,3830,2399,2182,1933,1790,1583,3067,1156]),(69458,[1585,4110,2744,2012,2671,1134,1657,3671,3347,4381,2736,3129,3949,1278,3148,2492,2578,3122,1095,2108,1998,3569,2923,3231,1668,3122]),(68459,[2487,2836,2837,1907,2420,1387,3721,959,1443,3941,1861,3431,2247,3705,3809,3799,2877,1789,2165,3260,4424,2830,2197,1962,1636,2529])]
private def n6_5 : List (Nat × List Nat) := [(67178,[3340,2458,1971,3042,2998,2275,2424,2127,2522,2411,2762,2657,2476,2289,1879,2656,2053,3099,2682,3191,2866,2724,2788,2552,2475,2461]),(67012,[2823,3269,1834,2785,3553,1939,2549,2230,2161,1148,2947,1262,3217,3087,3860,4164,3323,2259,2569,1477,1210,1669,2857,3361,3161,2298]),(65421,[1517,3449,3072,2456,828,2183,2773,1813,4235,1752,2575,1899,1107,2820,2125,2695,3368,2588,2167,2596,3361,3931,1984,3057,3804,1266]),(66093,[2281,2009,2802,2062,3397,2655,3674,4455,3128,2937,1347,1635,3462,4045,839,2445,2731,3180,2235,2909,1964,1838,689,2029,3002,2343]),(69914,[2260,4218,3787,2870,3205,3436,786,1635,2591,2731,2922,2708,2896,2642,2442,1453,2518,2317,2036,2651,4072,890,1614,4120,3237,3877]),(76613,[1273,3551,807,2945,3905,4742,3522,2411,3010,3098,2844,2560,2090,3403,3783,2007,2772,3043,2708,4718,1667,4024,2887,2126,3667,3050]),(73673,[3572,1239,2850,1377,2982,2878,2126,2568,4148,1744,936,4015,3226,3146,3985,2063,2933,3579,3999,2426,3144,1964,4422,2983,2983,2385]),(69380,[2679,2543,3317,2628,2195,3062,2510,3925,849,3331,4662,4641,1804,2865,2531,1398,2971,3482,3396,1907,2041,2518,2697,1905,2814,709]),(66010,[1516,2560,2153,2218,2016,1692,1076,4086,2962,3926,2584,3186,3741,1005,3269,2322,2223,2251,1337,3011,1784,3914,3122,3575,1766,2715])]
private def n6_6 : List (Nat × List Nat) := [(66790,[2539,2400,1886,3143,2829,2590,2473,2469,2780,2515,3181,2637,2427,2258,2099,2860,1901,2550,3100,2951,2890,2566,2812,2603,1844,2487]),(70775,[654,2929,3522,3470,1543,1876,2464,1765,3997,2138,3162,3321,1877,4177,1613,3227,3452,3207,2078,2041,3153,3926,2540,3715,3247,1681]),(81996,[3445,3168,2374,1924,2684,2184,2641,4202,2667,3146,3566,2027,3066,2837,2782,3854,2602,2723,4684,2754,4844,3179,1938,4474,3789,4442]),(67685,[2002,2081,2474,3150,2966,3018,3403,3642,2380,4002,1941,1115,3816,4616,668,1427,3364,2815,2615,1282,2808,1823,3354,1984,2389,2550]),(70754,[2929,1455,3520,4077,3609,3272,4437,2826,2425,1166,2407,3722,2958,1107,2226,2087,2896,893,2279,1864,2713,3727,1636,2763,3403,4357]),(75256,[2791,3158,5115,2305,3093,2881,2667,2088,3556,3807,3230,2287,2806,2084,2179,4465,2973,1416,3726,4316,1294,2082,3714,1369,3138,2716]),(73013,[3584,1327,2788,1497,4573,2558,2421,1967,4090,1998,1526,3583,3318,2439,3194,1917,1854,4844,3116,2375,3295,2857,3916,2274,3659,2043]),(66110,[3449,3159,2634,1795,1985,2733,2660,2757,674,3217,3586,4494,866,2159,2174,1446,2715,3844,3533,1628,1271,2345,2390,2374,3345,2877])]
private def n6_7 : List (Nat × List Nat) := [(68153,[3168,2011,2390,2974,2624,2864,2145,2581,2766,2534,1908,3316,2466,2344,2283,3128,2671,2500,2865,3158,2252,2654,2158,3164,2561,2668]),(76029,[1720,2570,2715,4524,3350,3249,4753,4135,3098,2429,2586,3787,1629,1486,3187,2828,3067,2356,2044,2634,3441,1424,3706,2880,2909,3522]),(81406,[2687,3527,2786,3456,3316,3774,3467,2653,3584,2846,3014,3383,4483,4056,3525,1672,2836,2493,3093,3967,1271,4644,2072,2815,3154,2832]),(64053,[1684,3393,1959,1849,2331,3250,3418,3952,3497,2978,1406,1765,3183,2902,1610,1603,2251,2343,4409,1220,2462,1047,1344,2231,2520,3446]),(66982,[2442,3292,2486,2016,2444,304,2186,3054,2937,3416,2844,3039,3552,1128,2700,2154,2132,3827,1612,2399,1441,3097,3330,3119,1791,4240]),(68350,[2918,2313,1634,1266,2062,2399,4064,924,1917,3679,2800,3246,2990,2680,3510,3100,4086,2105,2666,3070,4344,2511,2288,2164,1093,2521]),(74105,[2668,2267,4518,1984,2785,3221,2079,2233,3453,3395,3752,2146,3058,2414,1556,4265,3256,1653,3804,3911,1813,2076,4763,977,2756,3302])]
private def n6_8 : List (Nat × List Nat) := [(71778,[4059,2561,2353,2857,2411,2842,2930,2359,3226,3033,2610,3085,2754,2522,2247,2379,3327,2668,2613,2660,2443,2745,2756,3145,2560,2633]),(67614,[3275,2947,2289,2546,3553,3299,2345,2197,1776,1499,3212,2002,3109,2777,3535,4876,2920,3132,2529,1468,1283,1921,2273,2952,1475,2424]),(69010,[1210,2760,3262,3168,807,2749,2998,1848,3793,2180,3152,2283,2235,3480,2321,2728,3587,3790,1916,1257,3488,3729,2530,2538,3355,1846]),(67697,[3306,3182,4316,2683,2643,3893,1056,2012,2386,2020,3352,2132,2830,2693,3159,1111,1589,2107,1388,3429,3789,1586,2313,3451,2067,3204]),(68514,[2952,2730,3092,4023,2947,2378,3689,4349,2607,483,2055,3276,1678,1723,2777,2612,3210,1070,1941,2000,3520,2674,3528,1475,2263,3462]),(76671,[2475,4835,2139,4476,2804,3023,2722,2415,2456,1787,2127,2584,3423,3354,3450,1968,3188,3484,3766,4969,1614,3766,2651,1765,2519,2911])]
private def n6_9 : List (Nat × List Nat) := [(71718,[3785,2476,2122,3083,2184,2883,2685,2740,3472,3258,2518,2949,2731,2244,2618,2797,3131,2751,2775,2733,2773,2300,2516,3053,2764,2377]),(66762,[1551,2845,3351,2538,1368,2718,2980,1515,3771,1731,3419,2484,1488,2584,1099,2819,3133,4183,1520,2448,2624,3788,2718,3316,2655,2116]),(62931,[2022,2165,2053,2221,2223,3498,3280,4106,2535,3102,1150,1330,3909,3397,761,2450,1897,3108,2898,2156,2451,2030,2092,1030,2247,2820]),(66868,[3015,2786,4433,3124,2680,3111,1283,2012,2342,2638,2450,2178,1904,2903,3225,1498,1930,2823,1726,3825,3289,778,1417,3270,2190,4038]),(73509,[2435,2521,2971,4390,3763,2768,4258,4488,2991,844,2767,3876,2557,1524,3052,2999,3021,1789,1664,2189,4012,2548,2623,1597,2629,3233])]
private def n6_10 : List (Nat × List Nat) := [(73441,[3931,2940,2645,2392,2422,3509,2948,2763,3037,3082,2902,3056,3067,2514,2736,2775,3347,2688,2708,2617,2605,2746,2643,2774,2449,2145]),(80248,[2541,4508,2010,4400,3585,2416,3682,2387,3725,2841,2714,2400,3117,3838,3390,1678,2712,3651,3443,4991,2170,3224,2316,2799,2679,3031]),(79952,[3730,2187,3150,2166,2586,2323,1736,4499,2033,2634,3727,1861,2121,3578,2752,4229,2667,3649,3424,2915,4052,4362,2498,4072,2725,4276]),(65154,[2617,2759,2735,1881,2641,2388,3989,4571,3164,3523,861,1324,2319,4030,1074,2559,2467,2987,2239,2765,1792,1141,1583,2211,2638,2896])]
private def n6_11 : List (Nat × List Nat) := [(70930,[3521,3052,2285,2916,2422,3210,2363,2606,2357,3314,2136,3088,2015,3021,2497,3243,2877,2845,2279,2664,2363,2814,2850,3001,2512,2679]),(67922,[2563,2380,1535,3029,3540,3422,2214,2300,2324,1725,3720,1140,3406,1886,4413,4553,3131,2742,2213,1751,1845,1912,2255,2717,3130,2076]),(63768,[861,1772,2416,2997,677,2788,2305,1296,3921,1544,3181,1878,1341,3348,1817,2724,3133,3496,2178,1661,2771,4006,2737,2612,3187,3121])]
private def n6_12 : List (Nat × List Nat) := [(71228,[3042,2689,2165,3250,2280,3028,2280,2636,2826,3338,2120,3419,2788,3088,2641,3138,2274,2137,2758,2299,2787,2548,2753,2927,3246,2771]),(68651,[2817,2509,2438,3045,2999,1908,3146,2399,2437,1677,3490,1249,3343,2744,4890,4117,2991,2282,2836,1867,1334,1253,2095,3059,3716,2010])]
private def n6_13 : List (Nat × List Nat) := [(71414,[3121,2901,2062,3002,2704,2862,2654,2649,2675,2969,3050,2884,3188,3256,2168,2654,2079,2415,2331,2587,3062,2771,3201,2695,3460,2014])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2708 190664864 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2708 190664864 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2708 190664864 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,2,3,6,8,9,10,11,12,13,15,16,20]
private def cSh7 : List (List Nat) := [[11,0,1,1,3,5,6,7,8,9,10,7,11,2],[0,11,0,1,2,4,5,11,7,8,9,8,7,3],[1,0,11,0,6,3,4,10,11,7,8,9,8,4],[1,1,0,11,5,2,3,9,10,11,7,10,9,5],[3,2,6,5,11,1,1,6,2,3,4,11,7,8],[5,4,3,2,1,11,0,4,5,6,2,9,10,10],[6,5,4,3,1,0,11,3,4,5,6,8,9,11],[7,11,10,9,6,4,3,11,0,1,1,2,3,7],[8,7,11,10,2,5,4,0,11,0,1,6,2,11],[9,8,7,11,3,6,5,1,0,11,0,5,6,10],[10,9,8,7,4,2,6,1,1,0,11,4,5,9],[7,8,9,10,11,9,8,2,6,5,4,11,0,2],[11,7,8,9,7,10,9,3,2,6,5,0,11,6],[2,3,4,5,8,10,11,7,11,10,9,2,6,11]]
private def cU7 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,10,20000),(2,8,10,20000),(1,4,13,20000),(1,4,13,20000),(1,4,13,20000),(1,4,13,20000),(2,8,10,20000),(2,8,10,20000),(3,9,12,20000),(3,9,12,20000),(3,9,12,20000),(3,9,12,20000)],[(3,7,9,20000),(3,7,9,20000),(4,9,13,20000),(6,7,13,20000),(6,7,13,20000),(4,9,13,20000),(5,6,8,20000),(5,6,8,20000),(5,6,8,20000),(6,9,11,20000),(6,9,11,20000),(5,6,8,20000),(4,9,13,20000),(6,9,11,20000),(6,9,11,20000),(4,9,13,20000),(3,7,9,20000),(3,7,9,20000),(6,7,13,20000),(6,7,13,20000)],[(3,5,6,20000),(3,7,8,20000),(3,7,8,20000),(3,5,6,20000),(3,5,6,20000),(3,5,6,20000),(5,7,12,20000),(5,7,12,20000),(5,7,13,20000),(6,8,13,20000),(6,8,13,20000),(5,7,13,20000),(3,7,8,20000),(3,7,8,20000),(5,7,12,20000),(5,7,13,20000),(5,7,13,20000),(5,7,12,20000),(6,8,13,20000),(6,8,13,20000)],[(6,7,12,20000),(6,7,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,12,20000),(6,7,12,20000),(6,7,12,20000),(8,9,13,20000),(8,9,13,20000),(8,9,13,20000),(8,9,13,20000)],[],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000)],[],[],[],[],[],[]]
private def n7_0 : List (Nat × List Nat) := [(419108,[10526,10251,10420,11028,9964,12002,9999,12256,9699,12375,9442,10757,10586,10128,10505,8933,11949,9571,11429,9095,12297,11746,10237,8712,10205,12358,9064,10569,10946,9690,10069,9210,8901,10153,11271,7176,12708,11287,9379,12215]),(409778,[12649,11100,11051,7519,12090,12658,8598,7105,9592,14556,7505,7807,5098,2833,4749,12250,12204,13332,12749,9550,9422,13055,7823,8970,13990,11267,12814,5054,7236,9265,15211,14078,8103,11534,10706,12692,9626,9612,15112,9213]),(425856,[6656,8251,7061,11242,10828,11353,15374,8928,10043,11499,9892,11603,5972,9042,12773,9517,6190,11280,11293,12296,14559,6771,5884,16304,16841,8363,15195,12725,12685,7921,8485,8580,11170,13920,14772,9221,9396,7985,10513,13473]),(415710,[3440,8085,7016,10876,8525,12004,12865,10420,9107,10613,8318,14659,10568,13855,11475,13133,9071,11313,12133,13789,9263,9048,5921,16560,16213,7821,11001,12108,9855,6462,9865,11299,9918,11557,11634,7631,10581,3109,10655,13944]),(427224,[13199,9873,10814,13133,4498,11376,12774,14792,10897,13230,11153,7881,13625,8169,12850,14407,7153,5630,10594,9614,4220,13295,12174,10123,6360,4505,14785,8219,15226,10552,12837,11666,11383,12004,8412,9779,11072,11266,12895,10789]),(411366,[11744,5396,12574,13365,11010,8327,11370,10370,13321,9853,14220,11804,11655,12838,8969,5824,10446,12554,6618,13031,9969,9719,9734,8626,10384,8528,13978,5288,6325,6899,9860,14535,11046,10054,9356,12189,14545,12001,2435,10606]),(379442,[4127,12611,5265,9712,11161,10896,10757,8349,11549,11180,10129,9099,8709,14247,10352,11422,13055,8832,4702,10730,12668,9249,10281,4197,4469,7415,10308,8290,10591,12278,9621,7698,8312,12342,11949,10922,11247,5253,10234,5234]),(395233,[7299,12544,9685,10187,12111,11348,9351,10849,9832,12616,6000,14241,13537,6942,8628,14576,4154,9943,7170,10480,13293,6904,11458,10454,8330,7914,6660,11283,6096,10155,5648,9392,12852,5874,5939,11527,8629,14329,12349,14654]),(430431,[14586,14643,12051,10246,8990,4911,10926,10648,3463,7183,13070,15150,9986,9122,13358,8495,13428,9092,8650,9850,11302,11219,13245,5458,17699,8311,8041,12215,14111,10094,8748,11602,14021,11531,7667,13584,10393,7386,13566,12390]),(418953,[10726,13652,11633,9269,7322,6487,11178,9876,7215,8326,9884,11454,9367,9061,7746,6852,9265,12722,8818,9626,9804,8038,16302,14934,6515,11484,12604,12694,8473,16643,16485,13705,10621,7414,15953,5477,10085,9914,10787,10542]),(426625,[13093,6640,12002,10824,11404,12810,5545,9243,13521,9895,12194,11603,9045,14222,5702,8342,9657,9854,15140,8315,13942,10221,8878,12909,6197,9424,6215,17071,11981,11821,13325,10403,13626,11329,7898,15705,11287,5499,10159,9684]),(386236,[9851,11913,13443,7541,10314,11856,9125,8579,12495,9978,2901,11563,13778,7947,8342,11515,6005,8053,4732,11240,14655,7619,9464,11936,8969,11954,9030,9158,9008,7532,4243,7586,13675,6013,6973,10768,9628,14082,13586,9186]),(391001,[11472,1868,8891,8567,11760,6893,10522,15698,7900,6648,10386,8210,5520,10389,11974,13348,10205,11947,9473,15256,8989,10796,8958,12422,6745,13248,3435,8571,10468,11987,7809,9357,8046,12023,11304,8990,6950,14128,12189,7659]),(401752,[6653,12312,10844,12315,8969,12443,7703,6606,5199,11083,11108,5131,16640,9982,13313,9720,13173,14562,12793,8993,7780,9498,7793,11085,11180,13683,10491,10845,12103,10426,12309,9988,11389,10230,6899,9854,3421,13612,4110,5514])]
private def n7_1 : List (Nat × List Nat) := [(425927,[9700,9194,9445,9517,9113,10339,11066,9330,12002,10457,10362,10274,10506,9171,11765,11930,11758,9350,9545,12383,12816,9962,12442,10249,12519,13462,10948,11572,9046,10773,10928,9293,11509,9792,9902,10894,11986,11277,9273,10077]),(398161,[12009,10004,10831,9289,11043,13906,8226,5345,7470,8192,5758,12278,6716,5768,7092,13820,10379,13841,11542,9116,7840,15152,12004,11745,12161,10891,12827,6595,4927,6640,7164,15445,7304,12313,9873,12888,12540,7727,11766,7734]),(413921,[7639,6816,5620,12471,11185,10068,14006,10969,11927,8452,4859,10822,10861,9427,10707,8010,11262,12360,11797,11317,10469,5999,4356,16174,13870,8449,12742,15676,12684,6407,7786,9818,8082,13003,11651,7857,10106,7983,13931,16303]),(390495,[7954,13734,8410,12021,9709,12444,9075,6092,3615,7906,10806,4894,12576,9249,12672,9740,8843,12399,12291,9428,9882,11015,4152,12141,9318,12386,10003,10025,12397,9987,16250,7860,13666,10271,5884,10247,6384,13521,3778,7470]),(402107,[12141,17718,7363,13422,7005,9462,11214,7896,15221,7765,13978,11357,9236,12422,8385,11204,11936,8851,13529,10246,5686,6095,10485,6091,9560,15996,6966,8108,10733,8271,5273,9396,5297,10925,13236,11772,6872,9329,8191,13474]),(411133,[13009,6537,9510,11539,13882,8494,8486,13699,14049,13876,11586,9964,12295,12967,7074,7691,9287,16091,11509,13437,9763,9412,11097,6069,11170,4403,13957,9034,7728,8784,9597,13205,10891,8145,8450,8029,13463,11519,378,11057]),(422052,[14473,3115,13054,11613,9607,11292,6990,13827,9238,7309,9478,12468,7574,12749,11713,10541,12152,9549,11861,18654,8256,12176,10648,11891,8667,8871,4484,8148,10626,13814,10023,8623,9408,16139,8377,6845,7289,16531,13163,10816]),(383555,[7702,15548,11245,9703,9108,10354,11757,7931,9882,16314,7185,14238,10954,8012,6336,10374,6126,8195,8257,9489,13173,5182,11074,12225,7389,5758,5737,10228,8589,11246,5680,8599,10902,7396,8416,9682,11268,14141,10352,7808]),(432682,[14398,12082,10928,9796,11234,3291,10108,9535,5443,9781,12961,16128,13654,9902,15027,9661,11929,11739,9802,8563,14363,11241,9736,6139,13941,6246,6049,14346,10825,9674,10934,13945,13327,11906,11565,15065,8414,6523,13347,9134]),(420871,[11477,10490,11911,9355,11012,7166,8945,11593,7043,7590,13416,11267,10824,10405,5744,9679,12268,12036,6960,5740,10839,9875,15767,14862,6864,13520,16737,12811,11394,12599,15367,9780,10203,5981,14324,6096,5078,9315,10990,13548]),(410571,[9902,12737,12291,6292,11248,2551,10397,11978,7952,4911,11647,12092,9574,10920,13867,7968,13219,10073,9260,6425,13097,12397,12055,6952,15862,5624,5917,8697,17212,8998,9012,12062,12072,9002,11405,12901,13195,10699,11047,7061]),(394032,[8476,13931,14387,7850,9433,12512,13543,11970,11371,12802,8195,15536,11679,10423,7097,9543,7712,10052,8529,9071,14280,6540,8153,11171,8397,8284,9395,9430,6371,10353,5263,7985,12328,4924,6189,7103,8693,14316,15399,5346]),(422372,[10838,6811,10157,12244,4634,11129,15710,14430,12143,15271,13372,6283,13252,7965,16228,17111,4462,7170,8497,6668,3354,13003,10694,9528,8728,7624,12892,8281,14239,11112,10198,11057,9885,9055,8940,12708,10811,10860,13213,11815])]
private def n7_2 : List (Nat × List Nat) := [(404544,[9637,9611,10014,12514,9360,9127,10397,9936,11075,9421,11065,9562,7903,9834,10214,11131,12909,8797,8082,8946,10587,10410,9429,10685,10669,11161,9047,10773,8816,9580,9514,8780,9425,8301,10005,10977,12409,12757,9647,12037]),(386597,[11531,9871,11654,7315,9270,12112,8155,5113,8632,11671,8314,12692,6580,5078,1740,12565,10684,14583,13479,6847,7980,13935,12838,9917,12728,8686,10222,9405,7940,7962,9045,6768,7249,14639,11373,8768,14151,8333,10723,6049]),(405515,[3819,9966,9565,8187,12535,14309,13033,7588,9559,11892,5226,11463,10097,13713,12167,8964,15217,6165,5418,11954,11638,10701,10322,5163,5782,9022,12145,8698,11363,15197,12168,10127,7918,13800,12724,12140,11203,6875,7735,9957]),(404994,[14080,8038,8063,10697,6177,3993,10512,12262,13729,14977,6161,10124,13876,9068,13062,15021,6809,7332,12326,4168,3982,11298,9278,9417,6466,7637,14438,9962,12459,13918,10521,8328,13146,11739,8653,9125,11124,12739,10419,9870]),(437523,[12708,17270,5970,11692,13755,12820,13762,12888,13629,7927,14403,10536,11192,11291,6265,12542,8232,6155,13184,10776,5652,10818,11207,6904,12610,14659,8181,13005,11219,9251,10393,14126,6625,12409,13834,12319,4974,13624,8087,10629]),(411755,[7749,10279,11014,11645,10680,11078,9699,10998,15519,10625,11465,6294,6123,12441,7204,6891,9872,9887,15714,9978,10034,12570,12795,16031,7251,11524,4088,10155,11461,11290,13373,11194,17595,7464,5122,12775,11289,1668,9281,9640]),(418172,[15517,2354,12540,10116,11497,9834,6292,12420,8963,9416,12869,13255,8705,13555,11239,14667,9485,10495,10404,15903,12915,8404,7010,12643,4962,10269,4025,10850,10760,12182,10624,9704,8890,14259,11604,11809,7362,12014,11203,7157]),(413992,[8031,13878,13180,11816,9492,13587,9365,11429,9878,12371,6447,12844,13638,9943,7698,9953,8181,11963,9027,12009,14750,8393,10225,11732,7850,9113,11069,9427,12014,9409,2669,8817,12363,5575,6597,12252,7047,15309,15940,8711]),(428078,[14460,13556,10408,9312,8881,4896,11052,9548,4414,10182,10266,13455,9551,9293,15575,9386,12723,11912,10362,9921,13780,10734,14925,3349,15996,6949,6433,11068,13698,7951,12135,9785,15170,9782,9455,13537,9790,8749,13616,12023]),(413168,[9507,16077,12672,8413,7389,7546,9015,13731,9546,4493,12296,10039,10926,9907,11657,9604,9115,10243,8761,11331,10168,8590,12966,12755,6567,10974,15271,15430,4743,12803,15607,11116,8294,8367,10456,4167,10855,8197,13446,10128]),(407521,[10780,9637,13063,8904,9407,3615,9848,8758,7545,9005,12585,12402,13310,11081,13814,8337,8819,9207,11490,10455,12601,14055,11485,5081,16133,6847,6261,12613,13300,10309,10977,12879,4906,7235,6153,13035,9023,7895,13403,11268]),(422964,[11372,13239,9063,5416,11271,11594,11193,8811,18174,7212,13755,12107,13211,9807,10260,8725,11240,5119,16551,9478,7626,7488,10701,6600,12375,16672,8217,9578,10253,9509,5991,11086,9204,12232,15845,9730,7665,11010,10388,13196])]
private def n7_3 : List (Nat × List Nat) := [(409195,[9146,9893,8953,13784,9223,10453,8740,11873,9349,11633,8694,9555,10462,10761,10391,9763,11495,9296,10291,10954,10214,9890,9607,8757,10772,12767,10350,10702,9903,11589,10531,10853,8109,9627,10591,10922,11592,10249,10585,6876]),(431279,[14744,11095,8794,13887,12904,11327,10088,11568,15351,11130,13037,8947,11299,13260,9317,8496,11359,15028,5984,16036,10545,8072,11199,9145,9538,7920,13246,3327,9412,5583,11796,14551,12731,9563,8395,9175,15630,11456,4711,11633]),(428294,[8190,14250,12124,9429,12817,14887,10413,12545,4994,8081,14618,6452,10921,9277,8977,11824,9805,8558,12798,9191,9888,11533,5473,9992,11286,8852,12561,15315,11994,10095,13732,11751,12997,13980,12705,13107,5767,15449,3232,8434]),(412033,[15061,9575,9900,11210,5513,6910,12677,13072,13719,14425,8535,7021,10900,5930,14765,14760,7202,5697,8844,5897,4453,10853,9627,11727,5941,8402,14982,7745,13155,11587,11198,8689,13730,12547,8760,12849,12140,10179,11068,10788]),(405438,[11857,12789,12254,8501,7842,2595,7310,10088,5266,7885,12658,12589,11880,13245,9122,8946,9685,12352,8882,10413,11184,7581,15317,16027,4787,8609,13504,13923,5096,10563,14783,13079,5853,6548,14248,9610,8305,8241,11793,10228]),(417945,[9454,8385,11790,11122,10813,12197,8476,9183,14742,11260,14102,5950,6840,13651,6109,7003,13005,6242,12858,7325,13121,10453,11977,15288,9257,11013,6809,12471,13446,11520,13249,11330,16449,8303,5756,11573,9011,4441,12535,9436]),(399725,[14760,3082,9166,8206,11195,9419,11051,11641,7574,8405,9262,11039,5989,12025,12989,13298,10267,11158,11355,16231,10745,11679,8368,11816,6333,11242,843,7346,11103,13936,10510,8948,7715,13211,9745,6537,5215,15227,10634,10460]),(394539,[7712,12415,10030,8747,11503,14002,6822,10294,8872,11943,7298,13039,16410,7980,5431,10233,6610,10038,4757,10200,10288,7256,10698,10845,11895,9427,7962,9045,10520,11965,4504,9525,13981,7659,5387,11177,6804,14523,15874,10868]),(420802,[8020,5044,14688,11027,10943,11163,10758,8323,15615,9220,9414,9727,8984,12105,8130,5613,8321,7231,12927,8744,11093,15103,10829,11576,9208,14599,7315,13962,10824,9829,14909,10666,14847,8105,4616,13086,12236,8575,10915,12512]),(430162,[10190,12706,14620,9594,9945,7431,12465,9660,8128,8408,10590,10252,9265,12548,8913,9325,7114,14872,5876,7465,5614,6053,15784,12410,7931,14381,12752,13815,10618,16267,13310,12820,8611,5797,17533,7326,12623,11851,11232,14067]),(408190,[13267,7013,6981,12280,17628,9436,10109,10274,10914,9499,13066,5742,13071,11211,9895,4858,7570,12017,11233,13943,12274,9326,14404,8506,10932,5562,13312,4003,7502,6088,9293,10574,12367,9756,10592,8594,15845,12845,7928,8480])]
private def n7_4 : List (Nat × List Nat) := [(421394,[11430,9866,11196,12249,11418,11981,10380,11530,11099,10312,12255,10186,10681,8091,12606,8644,11902,10299,9436,8218,12293,10927,11509,11714,10081,10495,9929,11218,8941,11997,8905,9031,8204,10028,9508,10949,10135,11642,9934,10175]),(410115,[10024,6583,5519,14103,9358,9986,13780,9506,11125,13247,8593,7512,10408,9080,9147,10289,11134,10864,9090,12517,10973,5771,4561,16277,15590,9343,11065,14027,10969,8383,9142,9077,8628,11899,16106,10508,7213,4721,11752,12245]),(401831,[9995,4870,6358,12606,8737,11961,14556,8004,8228,11263,9049,8720,9686,9451,11117,10878,8033,10427,11462,10727,12704,3864,9390,13613,14549,6805,10576,12734,12232,6517,8182,8851,9325,9842,13688,10611,7758,6574,10370,17518]),(387164,[3031,8366,9318,5231,13882,9891,9835,7598,12583,8418,9725,10060,10221,14658,10647,11259,15280,5385,6095,8579,11739,8258,10950,6074,8477,5931,11898,7321,14357,14796,9097,7581,7891,12520,12397,11876,10031,8479,7466,9963]),(393364,[4883,14737,12071,8727,7511,12559,7718,9530,5579,7743,13612,3609,10975,10830,13288,10520,9558,15388,12122,11127,7165,8617,6779,8564,13648,10420,10316,10427,8456,10982,11625,6018,12936,12009,7379,10285,5322,13309,7218,9802]),(400202,[10105,7061,7237,10781,3635,7006,10996,13760,13828,14002,9900,8882,13860,6507,13673,15768,6231,7715,8654,6723,3505,12954,10683,9920,8115,7966,12186,9904,11558,10738,11325,11309,10416,8249,8676,12499,11388,10428,12190,9869]),(432098,[10361,16882,12192,13207,10959,11870,11886,8306,14238,7685,10875,13535,10298,13383,10183,10072,8032,10399,14692,8057,3861,9196,10647,6733,11508,13878,5905,11944,12401,11483,7271,12596,7469,8792,17781,9895,10582,12303,8878,11863]),(418933,[14505,7052,8550,5208,12960,6681,12479,13230,8011,14779,12859,8952,8603,16213,10143,15602,11486,10565,12739,12586,10390,11314,8583,11264,7346,14622,4880,10573,8558,11252,8901,9635,7982,11656,7810,8539,9089,12273,11955,9108]),(403836,[8130,11646,11273,7464,11402,12461,9492,9298,10419,13351,5542,14327,16084,9131,5388,11364,8341,9064,7402,10212,10754,6284,9689,11085,11770,9743,9297,11258,7371,9418,4819,8364,14828,7320,6939,10060,11525,16137,14856,10528]),(427833,[12269,11877,11600,9148,11798,3827,9611,10358,7091,11063,10494,14809,8983,6287,12414,8819,13278,12671,8454,9381,14641,15414,7813,4807,17348,9151,10361,7847,12893,8193,12665,13740,12057,9636,11451,13875,7152,8848,16765,8944])]
private def n7_5 : List (Nat × List Nat) := [(413409,[10376,8706,10133,9851,10173,13251,8700,12640,9563,11892,11458,10739,9247,9705,10982,8132,10642,9367,10002,9038,9954,11204,12532,9838,11322,11390,11213,11129,11264,10889,6917,9765,9947,9603,11231,8426,10897,10441,10447,10403]),(397264,[9206,11657,10585,8224,11076,10844,10053,5045,9050,11535,8278,11167,5903,3647,5895,12125,10472,10860,15346,9062,9064,11319,15156,12698,13215,6133,9702,8617,4611,9495,10640,11269,7561,12443,10187,11889,15466,11068,11002,5699]),(411347,[12027,14633,10274,9036,8971,8309,11095,6811,15717,7831,14152,13719,13520,10847,9202,8238,10228,4757,14886,11970,6498,12112,8064,5161,12830,15348,7553,13152,11036,8750,10089,10693,4551,7915,9865,10142,7837,10672,10235,12621]),(432379,[12638,8108,11784,12411,13298,8907,12631,12472,15927,11934,12916,10022,13771,13343,6972,5714,11865,18681,8787,14331,8586,8980,11263,9000,10286,3632,11860,7156,12680,8270,10965,13379,9924,9098,9576,7700,14146,12725,5497,11144]),(388396,[5292,12573,9182,4884,12584,13861,9892,7899,11669,12530,6495,8055,8549,15535,12335,11861,9032,7095,3570,10618,13239,10462,11944,4411,6808,7621,10124,7834,10426,9946,12442,7700,7243,11706,12883,12999,10379,6148,9274,11296]),(399382,[3171,11286,12015,7866,10219,10683,6426,8035,5649,8850,13207,4348,11043,7515,13697,9649,10558,13343,13920,9631,9841,10652,5617,9983,10724,11253,11829,10870,12566,12053,11704,10089,13151,11842,9875,11360,7211,14763,4533,8355]),(420560,[13125,12689,9636,10875,10499,8582,10416,12081,5009,3907,9729,8681,12702,11447,9013,9838,8162,10329,11147,11243,11730,7700,14701,12552,7992,13258,16064,9854,7627,12370,16031,11413,9495,7048,12415,4498,11754,8405,13261,13282]),(421279,[9899,10664,10219,10561,11621,11320,9192,10059,15892,9395,9822,7224,7356,11462,7979,6413,8248,10783,13629,9081,12294,12678,10134,13263,8094,15156,5719,11986,13065,12149,13281,9515,18185,8712,4647,12329,14005,4755,11005,9488]),(422324,[4220,9455,11735,12596,10827,10863,7284,14109,14385,8919,9271,11362,8386,15173,8383,8380,10260,10199,14059,10074,10253,13535,12256,15506,8046,11874,6131,11767,9954,8031,13783,11600,16584,9544,6756,11839,10650,2683,11387,10205])]
private def n7_6 : List (Nat × List Nat) := [(415772,[9849,9220,11716,10613,9872,11809,9800,11683,11249,11141,11737,10104,11999,8121,11932,9273,10350,10299,9235,8278,12202,11989,10293,10206,10722,10534,8535,11319,10856,10846,9972,11081,7509,11388,10580,6979,11080,10433,10793,10175]),(413738,[12478,11379,12600,11641,5127,8595,13348,12460,10663,16072,8193,7232,9612,8768,12095,12091,7614,8358,6999,8240,0,10951,8308,10425,8390,10845,12721,9868,15064,13278,10806,10017,11134,8209,11703,12110,13387,10540,12006,10411]),(409052,[13363,16545,7422,8425,9651,9769,8841,9680,16756,5876,12351,12429,13100,10645,8882,8810,9762,8329,16797,8348,6617,8713,10715,6849,8887,15838,6393,8453,11274,7188,6285,10233,7926,10599,16592,11468,7425,9686,8419,13711]),(420377,[8661,6705,12814,10855,11946,5113,7935,15022,14329,8235,10345,8771,10613,14002,6602,9689,12945,14482,9051,12203,10633,9263,11061,8765,13797,7643,13555,6214,13208,6802,9457,15372,10488,9079,10164,9925,14352,15099,5091,10091]),(395632,[4835,12702,6759,7402,12739,13349,11709,7613,13987,8375,7229,8757,7422,13770,13716,11691,14324,11162,3730,11849,10344,11212,9977,4385,4430,5979,11203,12379,8307,12040,11288,8055,8189,11791,12020,10925,9517,8538,11910,10023]),(435223,[14541,13854,9806,9100,12548,4905,10497,9607,4895,8565,11982,17320,10955,9847,16166,7006,13676,13015,8324,9747,12557,14214,10063,8525,15770,7962,9598,10693,13366,8755,9227,10152,14012,11237,8823,14386,10004,7618,12866,9039]),(401023,[11232,10545,11778,6026,7558,5197,9833,7384,6129,6210,9723,9996,10831,13624,9814,7763,8397,10993,8623,9616,10721,9534,14764,14378,5634,13380,16677,13236,7369,9694,14563,13845,8938,7750,12072,4643,9173,9570,12536,11274]),(424213,[14560,3699,14054,12125,8214,8875,7993,10831,9332,9090,11895,14209,5583,15468,10680,14707,12047,9432,12443,16601,10396,9569,10244,12585,7931,11144,4657,6904,9601,14417,10252,5704,8907,14884,9433,9136,8015,15591,13723,9282])]
private def n7_7 : List (Nat × List Nat) := [(413411,[10874,9877,11801,10274,12203,11166,11530,9679,9470,12095,11336,9367,11274,9033,12126,8038,9680,10978,10579,9495,11630,10438,11402,9519,7870,11843,11504,9807,11095,9077,8371,10450,9800,11835,9747,7143,10174,9251,10594,10986]),(410276,[11259,8651,12067,4881,12365,13226,9175,7462,10631,10062,8473,10716,5169,5078,5090,17618,9812,14591,13458,7592,9846,11132,15302,9183,15189,11411,13052,7114,8464,9233,13392,9378,6965,11727,9133,9841,13306,8866,14594,5772]),(415285,[10193,7995,3521,10648,10722,11657,12511,8894,11264,10683,5713,10215,10129,11962,12858,7113,10954,11386,11246,9413,9285,5095,5121,18511,16376,8206,12544,15199,11320,8808,8674,8629,8373,13846,12349,9017,11108,8886,11446,13415]),(420701,[6189,6320,4298,14706,9779,10696,15573,11081,7887,8599,11423,8544,12261,8558,8470,10558,7817,9891,11924,15170,12629,6708,7249,14046,14824,10151,12342,13793,10915,9309,7806,7959,10400,11333,16626,10880,13176,6268,12505,12038]),(405730,[5925,10372,12069,10557,6456,15581,5851,8932,4746,10299,12145,5164,14096,11917,11927,10807,8588,14651,10904,8652,11497,11521,5046,9291,12543,13037,9315,10657,9179,9916,14308,9919,13193,11236,12182,10390,6146,14651,6179,5885]),(421956,[12772,8200,7770,13196,5827,5904,12565,14718,12850,14941,8330,7393,14145,9347,14156,13585,8196,7166,11454,5081,5179,11882,8127,8608,6766,9702,15262,6118,9861,11508,12940,10910,12405,12954,10584,15729,11002,10993,12317,11513]),(395601,[10545,12720,9446,9634,10849,10536,12166,11508,11709,10738,2888,16383,13019,7430,5751,13346,5905,9242,10136,6599,13692,9483,7531,8871,9248,8167,9487,13239,10268,13984,4782,10876,14682,6939,5949,6543,9375,14600,8257,9078])]
private def n7_8 : List (Nat × List Nat) := [(424157,[10924,10187,11464,10114,11975,10216,11214,10558,11733,10860,8948,10197,10082,8971,13016,9138,10934,9365,9679,12024,10843,10653,10180,11648,12315,13130,11049,10638,9428,11837,10844,9621,9780,7400,10849,12287,10622,11352,8666,9416]),(402577,[10989,7781,10692,10993,15727,13731,9628,7129,7368,8060,8105,7482,9435,5587,7857,10294,8327,11203,15873,9583,7330,12656,15521,11291,12054,8032,12361,6928,5454,8042,8525,9967,7951,13967,10440,12367,14725,9406,14883,4833]),(418882,[6055,6876,6072,12202,8278,8868,13516,7392,11860,9985,11816,11716,7918,8944,12322,11000,7144,8797,11088,13557,13315,7871,6524,14513,14372,9761,16081,14174,12929,5742,6618,9630,11695,13317,14973,7481,10887,7618,13193,12782]),(404902,[3826,9200,8161,9878,13836,11460,11176,9202,9819,11505,6878,11283,11882,13180,10282,11439,16060,8006,5278,8976,9581,13195,7718,3973,5487,8688,13229,6082,7745,15447,12634,9404,8894,11805,13443,11749,9168,9246,12851,13236]),(395733,[7634,12659,9192,10795,7754,13695,6566,8428,2259,9995,11305,6129,13748,10034,10754,9322,8303,13753,14537,9960,14145,10815,4908,7588,11952,13121,12498,7246,9465,10612,13780,7407,14054,10990,10063,7557,7038,12637,4064,8971]),(409419,[15822,6285,6015,9221,11203,10879,12547,14864,8363,9110,8093,11314,4734,13376,10299,13033,9168,9719,9448,15327,11346,13343,9645,12157,7009,11353,2165,11108,8535,9422,12024,13423,7164,15339,7708,8659,5371,15977,8980,9871])]
private def n7_9 : List (Nat × List Nat) := [(414738,[10266,11667,11587,11348,10873,10041,10254,9804,11127,10845,13055,10214,8419,9209,12304,9985,11032,9035,9623,9960,11343,13149,9479,11583,10138,9550,10181,10689,9018,10698,7751,8842,10032,9057,10775,8386,12617,10489,9007,11306]),(382722,[11967,9199,13978,8187,12398,10538,12421,4648,9281,10263,7907,9315,8178,4113,6348,11165,12398,13096,13109,9166,8182,11667,13166,10834,9937,11122,10149,9119,8671,6140,8182,11309,4425,13742,7097,8574,10602,6290,12165,3674]),(408458,[13522,6351,7225,10135,11719,8566,8328,13518,13985,12345,11623,10894,10089,10624,5390,7460,10135,14070,8667,14639,12002,7610,11538,5644,12187,6725,14333,7975,10148,5735,12069,10896,12567,10212,10170,7643,14427,13117,3139,11036]),(388400,[606,11756,7129,8641,12147,12692,7970,10122,11729,9791,5623,12960,8433,15461,13248,10108,12297,7706,7014,12293,9290,12877,12001,7966,7445,7107,11211,7454,8710,9718,13073,9194,9432,11286,11611,10542,8221,4903,8818,9815]),(414789,[9905,9326,10633,12099,10625,11570,9116,8450,12676,8823,12506,7863,7879,12720,5672,6889,9955,6364,10677,8372,11506,11565,9602,15087,9333,14429,6696,9694,13046,9597,17319,10121,16780,8853,3700,13510,13368,6107,12482,9874])]
private def n7_10 : List (Nat × List Nat) := [(416694,[11413,10799,9377,9693,11427,11253,9645,12368,9415,11719,11202,9009,9980,12301,13319,9977,10731,9470,9776,9224,11106,11596,10502,11722,11332,12083,10133,11119,9283,10850,7803,10697,9678,8777,9213,8426,12049,9471,10164,8592]),(410675,[11273,13719,12871,9887,7799,13192,8737,10841,15695,7085,12955,15862,9472,11149,11221,10189,8525,7518,13313,9861,5300,9294,8998,8794,14222,15527,9121,5248,7113,9198,7372,9703,6894,11015,13565,12586,6860,7619,7487,13595]),(417089,[13864,10334,9127,14924,12388,8383,9702,10593,13264,9629,12371,9035,12064,14001,7095,8005,13242,13749,5890,14294,6675,8270,9420,11767,12939,6203,11968,5335,9273,4732,11487,13288,9939,10955,6205,9612,15828,13345,4448,13446]),(429468,[11309,11338,14460,8218,7867,7628,12522,12134,8182,7958,9046,10277,10774,10699,8903,6580,10179,11091,8594,8235,11907,7361,15440,12823,8458,13127,16908,12180,4558,14538,16730,13707,7689,8169,12418,8670,10629,11453,11305,15404])]
private def n7_11 : List (Nat × List Nat) := [(409065,[11262,10195,9668,13402,9944,10894,9596,11062,9703,11195,9724,9340,7857,8890,11667,8501,12117,8878,10988,8773,11417,10713,11292,9986,9471,11521,11715,11126,10511,11462,7625,10405,8525,9378,9785,10096,10096,11980,9195,9110]),(421744,[11055,12315,11456,9754,14542,13284,10029,7966,10099,10973,8663,10918,4872,4628,4725,16621,8888,12504,14870,10164,8275,14588,13435,10339,12564,7357,11990,10304,8526,7625,12638,11866,7515,14487,10232,11019,12054,9581,13413,5610]),(406334,[7505,12273,12626,11507,10301,12989,8430,7788,3302,9722,13781,3360,14254,6715,10902,13875,10541,14370,13675,12713,10345,10149,7651,8294,10874,10408,7802,11791,10750,11381,12436,9045,12827,8071,10151,11086,7628,11198,2311,11507])]
private def n7_12 : List (Nat × List Nat) := [(419939,[11278,8713,11849,11405,8898,12606,9549,8791,10205,10759,12191,11644,9525,8516,11747,10959,13950,8774,9021,9227,10580,11964,11078,11793,9838,9690,10425,10949,10596,11263,10613,9060,10923,9670,9839,9532,9875,11135,9824,11685]),(398941,[5803,12858,8312,7689,12525,13609,8274,9158,12558,11439,5473,9192,11595,12568,11897,9073,12136,8770,2994,12568,11444,8600,12784,5776,7964,6101,8557,8616,13571,15411,12838,6574,7531,12873,14960,14300,9953,5844,7540,9213])]
private def n7_13 : List (Nat × List Nat) := [(399490,[12313,11761,9398,10546,9767,10900,8175,11040,7845,10789,10699,10519,8921,11728,10670,9002,11005,9046,10215,9651,9561,10363,7430,10136,7804,9966,12359,11132,9642,8730,7901,9046,9725,9528,10494,10710,10577,8790,10425,11181])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 8192 40 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 67108864 10287 4232894760 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 67108864 10287 4232894760 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 67108864 10287 4232894760 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [241149,237423,241615,237487,241150,1162191,241406,1163087]
private def leafWits_10 : List Nat := [206432,961,233922,213635,211236,316197,279846]
private def leafWits_11 : List Nat := [5635,310432,21121,66242,107236,232357,31526,106438,214433,212837,4834,242883,275044,252103,346084]
private def leafWits_12 : List Nat := [318433,314438,316837,212834,263043,338724,356103,74244,41063]
private def leafWits_13 : List Nat := [61223]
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
     gridClassifyH1 G == 2 && 0 <= gridSumSq G && gridSumSq G <= 1402 then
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 8)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 1985 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 1536 1749 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 3535 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 8192 8623 40 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 16384 18841 40 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 9023 40 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 6 =>
    have hlt : ∀ p ∈ cP6, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 6) = gridOfPts cP6 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP6 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP6 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 2708 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 7 =>
    have hlt : ∀ p ∈ cP7, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 7) = gridOfPts cP7 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP7 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP7 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 8192 10287 40 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 8 => omega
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
    (hlo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1402)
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
      0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1402 →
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
  have hφ_lo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1402 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_ml4 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi
private lemma orbPop_eq_14 : ∀ oid : Fin 8, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1402)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 2) &&
      0 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1402) = true := by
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
    (hlof : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1402)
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
    (hlof : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1402)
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
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hMax2 hNd2 hSsqHi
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
  have hssq_lo : 0 ≤ gridSumSq (gridOfSet S0) := Nat.zero_le _
  have hssq_hi : gridSumSq (gridOfSet S0) ≤ 1402 := by
    rw [gridSumSq_ofSet]; exact hSsqHi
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
end Support14H1L2S1Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  Support14H1L2S1Proof.solution_aux
