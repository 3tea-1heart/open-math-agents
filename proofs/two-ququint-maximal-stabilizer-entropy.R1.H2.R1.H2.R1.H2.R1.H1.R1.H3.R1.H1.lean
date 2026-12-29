import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
namespace Support14H1L3S1Proof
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
private def cP0 : List Nat := [0,2,3,4,5,6,7,8,10,11,12,15,16,17]
private def cSh0 : List (List Nat) := [[11,1,1,0,2,3,4,5,7,8,9,7,11,10],[1,11,0,1,5,6,2,3,10,11,7,9,8,7],[1,0,11,0,4,5,6,2,9,10,11,10,9,8],[0,1,0,11,3,4,5,6,8,9,10,11,10,9],[2,5,4,3,11,0,1,1,2,3,4,7,8,9],[3,6,5,4,0,11,0,1,6,2,3,11,7,8],[4,2,6,5,1,0,11,0,5,6,2,10,11,7],[5,3,2,6,1,1,0,11,4,5,6,9,10,11],[7,10,9,8,2,6,5,4,11,0,1,2,3,4],[8,11,10,9,3,2,6,5,0,11,0,6,2,3],[9,7,11,10,4,3,2,6,1,0,11,5,6,2],[7,9,10,11,7,11,10,9,2,6,5,11,0,1],[11,8,9,10,8,7,11,10,3,2,6,0,11,0],[10,7,8,9,9,8,7,11,4,3,2,1,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(4,9,12,20000),(4,9,12,20000),(5,8,12,20000),(5,8,12,20000),(6,7,8,20000),(6,8,13,20000),(6,8,13,20000),(6,7,8,20000),(6,7,8,20000),(7,10,11,20000),(7,10,11,20000),(6,7,8,20000),(5,8,12,20000),(6,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,8,13,20000),(5,8,12,20000),(4,9,12,20000),(1,9,12,20000),(1,9,12,20000),(4,9,12,20000),(7,10,11,20000),(7,10,11,20000),(5,11,12,20000),(1,9,12,20000),(5,11,12,20000),(1,9,12,20000)],[(4,7,9,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(7,8,12,20000),(4,7,9,20000),(4,7,9,20000),(4,10,11,20000),(4,10,11,20000),(4,7,9,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000),(5,10,12,20000),(5,12,13,20000),(5,12,13,20000),(5,10,12,20000),(4,10,11,20000),(5,12,13,20000),(5,12,13,20000),(7,8,12,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000)],[(4,8,13,20000),(4,8,13,20000),(5,10,11,20000),(5,10,11,20000),(4,8,13,20000),(4,8,13,20000),(5,10,11,20000),(5,10,11,20000)],[(4,5,10,20000),(4,9,13,20000),(4,9,13,20000),(4,5,10,20000),(4,5,10,20000),(5,7,8,20000),(5,8,13,20000),(5,8,13,20000),(5,7,8,20000),(4,5,10,20000),(6,10,11,20000),(6,10,11,20000),(5,7,8,20000),(7,9,11,20000),(7,9,11,20000),(5,7,8,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(7,9,11,20000),(7,9,11,20000),(4,9,13,20000),(6,10,11,20000),(6,10,11,20000)],[],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(42433,[1342,1257,1106,1257,826,1566,1078,1289,1542,1356,1234,1113,1258,1292,1291,1398,1351,1387,1321,1574,1491,1325,1605,1311,1429,1270,1145,1539,1357,1297,1264,1562]),(43393,[828,1539,710,1353,2056,571,1073,1797,1575,1497,1051,1642,1914,1325,1270,1338,1397,1906,1518,1613,1245,1123,1187,1575,2013,957,1267,635,1642,1087,1118,1571]),(44055,[1066,992,950,1498,2177,943,798,1591,1563,1457,1177,1581,2277,1131,1320,1348,1355,1957,1371,1531,1093,1469,1189,1363,1797,1051,1445,783,1344,1735,1133,1570]),(38369,[990,795,2088,1416,1028,690,1178,514,1024,608,1172,1163,1736,1473,1488,1160,1743,604,1620,1734,1551,1332,1286,1142,1142,1545,911,994,1164,1041,663,1374]),(42694,[1894,1717,1187,1571,1653,1762,1885,1667,1406,829,1232,1780,1129,1640,905,1871,1776,1192,927,1718,595,1111,919,1065,1122,1744,461,1387,1049,1400,966,1134]),(41179,[1089,1289,1690,1042,1265,1599,1601,1806,1286,1254,1901,661,1862,1099,2264,1492,797,1516,1537,1261,781,470,1409,1644,756,1169,1575,1417,661,676,1070,1240]),(38018,[792,957,1708,1018,1182,1703,1676,2005,2015,1044,613,921,1088,725,591,756,1235,1412,1593,734,1655,1641,1032,882,1113,1421,1176,985,991,1081,1362,911]),(42306,[2092,792,1330,1898,1035,1602,1587,1107,940,1389,1108,1964,1180,1715,1556,564,1207,2222,1222,886,1861,690,987,1204,1246,1346,1476,1401,1636,1156,1038,869]),(42672,[1039,1431,593,1115,1742,1181,1650,764,1259,1457,2038,1014,1339,1630,1273,1142,1409,1141,719,1485,2110,2124,949,1740,1199,1664,1475,1760,778,1072,1715,665]),(38145,[1014,1052,997,1893,1548,1360,584,1091,1557,1457,1609,1281,416,1639,524,1559,912,624,1849,1113,1025,645,1136,1272,1460,1144,1642,997,1100,630,1622,1393]),(39529,[1633,1811,1490,846,1198,1188,837,728,489,1136,1324,1208,913,770,1594,1460,1029,1958,1610,1153,1265,1350,1451,1436,1350,1414,500,457,1017,1569,2182,1163]),(41431,[1132,1607,445,1515,1267,1352,2137,783,1154,1578,1838,808,1509,1548,1369,1380,917,1152,1073,886,1705,2313,971,1378,1365,1208,1439,1342,694,1285,1189,1092]),(43343,[1227,1277,1374,662,1586,1235,1489,1402,1059,1333,1399,2018,964,619,1389,1714,1686,803,1408,543,1388,1488,1748,1234,1235,1657,1911,1600,1876,1024,1195,1800]),(39404,[1477,1866,1571,1536,631,642,892,1674,1354,1399,1502,1574,1647,1500,1012,555,834,712,313,879,1180,1326,1442,1347,968,1005,1242,1437,1214,1790,1494,1389])]
private def n0_1 : LNR := [(42287,[1414,1325,1279,1462,954,1305,1153,1138,1426,1123,1494,1198,1433,985,1171,1350,1260,1401,1689,1536,1204,1357,1330,1341,1460,1496,1169,1637,1400,1356,1183,1258]),(38437,[619,666,1995,1082,1141,1042,1177,499,878,761,662,1207,1756,1891,1373,1360,1609,729,1200,1338,1383,1408,1660,1764,1213,1339,986,1309,1253,1084,648,1405]),(39912,[1053,921,402,890,1640,676,658,1734,1838,1492,946,1552,2052,1185,1408,1315,1053,1878,1309,1363,1494,1119,1438,1452,1497,1056,1245,807,1167,1385,786,1101]),(43008,[2111,765,1612,1729,1139,1642,1494,1237,716,1367,1366,1866,1051,2165,1618,491,932,1892,1627,917,1815,928,1225,966,1503,1402,1519,1107,1520,1440,763,1083]),(38209,[899,1163,631,1516,1233,755,1677,1033,934,1331,624,385,715,1402,1217,1181,1357,1609,1345,1139,528,1417,1551,1252,511,1164,1935,1570,1667,2149,1040,1279]),(40944,[1865,1748,1081,1372,1518,1465,1983,1264,1777,1097,891,1544,1059,1429,895,1732,1755,1252,498,1705,841,763,1225,837,1316,1502,830,1396,633,1546,853,1272]),(43792,[1082,1320,1727,868,1260,1594,1731,1918,1132,1184,1725,855,1898,1367,2132,1882,866,1449,1422,1565,1079,347,1325,1224,849,1265,1933,1512,854,1034,2016,1377]),(40132,[1974,1730,1324,1203,1172,994,644,1919,1539,1050,1676,1153,1823,1687,838,539,978,607,696,961,1126,1397,1613,1468,703,872,838,1366,1676,1531,1521,1514]),(40912,[1371,1133,1258,825,1879,838,1550,957,1481,854,1684,2280,857,374,1582,1493,1244,715,1407,662,1371,1310,1546,806,1145,1204,1716,1496,1575,1287,1485,1527]),(41098,[1291,1469,721,1559,1611,1353,1739,714,1029,1832,2060,722,1590,1061,1392,1093,1563,1298,737,1168,2008,2221,1081,1136,1269,1384,1438,1355,696,571,1275,662]),(40100,[1117,1564,1408,1234,866,1420,923,1177,510,1661,1291,1634,1047,670,1093,1459,1466,1798,1037,1005,1585,1345,1135,1313,1066,1470,556,723,962,1781,2071,1713]),(37916,[822,952,1227,1901,1384,1371,491,1162,1663,1614,1357,1161,655,1714,869,1652,1213,684,1629,892,980,778,1049,913,1478,1349,1329,1196,1203,703,1853,672]),(43457,[1589,1325,485,1467,1643,1674,1836,1137,1109,1600,1459,810,1453,1476,1834,1102,1570,946,1236,1499,1816,2490,1032,1398,1429,795,1087,1487,1114,961,1673,925])]
private def n0_2 : LNR := [(41716,[1201,1356,1117,1386,793,1589,1064,1262,1592,1390,1367,1332,1171,1158,1338,1171,1282,1385,1298,1665,1354,1343,1369,1528,1235,1224,1292,1456,1305,1259,1029,1405]),(38056,[641,941,1878,1587,1114,583,1617,809,1177,780,664,944,1500,1553,1476,1270,1461,785,1244,1675,1593,1174,1368,1539,1134,1173,777,829,1334,746,903,1787]),(38163,[798,1248,1580,951,1223,1679,1418,1823,1925,733,765,1067,1158,943,571,961,1163,1904,1146,472,1629,1539,1094,1089,1044,1596,1274,944,1101,681,1369,1275]),(41819,[1964,595,1313,1793,1353,1507,1718,1272,883,1648,903,1881,804,1776,1608,323,1155,1588,1073,975,1949,517,1317,1322,1456,1226,1387,1419,1350,1378,1331,1035]),(38128,[922,1209,555,960,1313,1226,1661,992,718,1196,1171,451,966,1318,1011,779,1381,1575,1495,1686,629,959,1606,805,1030,1277,1541,1358,2094,1789,1391,1064]),(42290,[1920,1983,1303,1213,1241,1308,2067,1464,1475,908,867,1901,1083,1559,734,1900,1523,1094,1168,1657,597,1151,1301,1308,1597,1774,1020,1226,690,1502,851,905]),(37720,[1462,1662,1383,1082,731,1232,502,959,416,1279,1301,1398,895,695,1646,1665,1492,1723,1239,1062,1418,1344,1229,1122,1137,1238,503,456,802,1474,1906,1267]),(39610,[1779,1681,1280,1186,923,605,659,1755,1317,1056,1369,987,1762,1618,984,1018,855,744,824,756,1199,1284,1392,1867,1238,1065,809,1719,2004,1341,1593,941]),(42045,[1378,1470,1209,903,1906,886,1317,844,1467,1218,1400,2119,1011,426,1955,1118,1103,792,1394,955,1153,1410,1366,936,1306,1629,1480,1941,1771,1005,1211,1966]),(40335,[1757,1614,1654,1280,641,593,1120,1594,1699,1568,1540,1031,1920,1283,991,570,1398,514,1069,849,964,1021,1268,1483,1560,1040,1006,1533,1560,1656,1789,770]),(40120,[1199,1603,1431,1020,1103,1229,1042,1058,612,1747,1131,1268,836,1108,1810,1348,1261,1720,1813,1033,1093,1872,1267,1415,1098,1078,150,872,876,1807,1838,1382]),(38317,[1621,767,1029,1574,1012,1498,963,986,1508,1407,1374,1393,1019,1836,685,1817,588,673,2031,1036,853,1307,693,846,1404,911,1424,1081,1144,751,1600,1486])]
private def n0_3 : LNR := [(42394,[1305,1382,1214,1544,926,1457,1128,1145,1532,1106,1450,1267,1356,1154,1332,1296,1418,1631,1337,1425,1207,1266,1178,1471,1394,1164,1282,1679,1447,1137,1258,1506]),(45339,[1054,1420,2027,1009,1653,1429,1650,1888,1392,1465,1493,512,1824,1292,2097,1940,1123,1325,1574,1407,1296,487,1122,1169,1127,1438,2003,1578,965,1464,1927,1189]),(38929,[912,992,1731,947,1179,1887,1808,1923,1922,1001,709,1301,1186,899,540,586,1166,1754,1561,804,1282,2076,741,1050,790,1416,1128,950,1305,744,1610,1029]),(42444,[1888,1023,1484,2152,1137,1444,1506,1012,831,1760,902,1908,1141,1736,1491,628,878,1718,1502,1139,1857,848,1493,877,1170,1385,1358,1287,1548,1359,1201,781]),(38630,[916,1018,693,1199,1439,1142,1599,1046,574,1290,851,515,745,1109,784,823,1504,1652,1044,1661,429,1152,1925,1243,1014,1453,1956,1418,1821,1802,1380,1433]),(36940,[1226,1044,934,1416,1394,1474,384,1341,1275,1454,1138,860,542,1939,1126,1444,1446,573,1530,746,949,1102,655,983,1799,883,1831,1228,555,658,1323,1688]),(39169,[1601,1643,1193,802,1055,1115,815,946,617,1440,1307,1330,941,981,1293,1488,1759,1920,1578,889,1391,1224,1276,1497,891,1215,461,769,600,1598,2044,1490]),(40609,[2069,1814,1668,1039,922,688,662,1787,1060,1340,1481,1342,1813,1546,804,578,1137,543,568,1274,1058,1493,1316,1764,1149,1202,1405,1486,1707,1240,1718,936]),(44020,[1421,1289,1209,642,1432,1192,1679,1274,1473,1336,1360,2149,710,886,1750,1569,1431,637,1815,868,1355,1623,1976,1040,1732,1083,1472,1498,1907,1236,1279,1697]),(39676,[1655,1620,1580,1137,1047,877,1073,1653,1098,1327,1681,1150,1917,1345,748,617,665,594,708,986,1079,1227,1410,1318,1641,992,806,1460,1726,1502,1572,1465]),(40150,[951,1793,1336,719,617,1416,1017,1086,253,1445,1412,1647,1071,1145,1451,1749,1307,1681,1495,931,1170,1257,1084,1832,1415,1686,801,650,895,1603,1839,1396])]
private def n0_4 : LNR := [(40349,[1182,1525,1034,1151,1109,1619,1044,1225,1452,1268,1081,1223,1139,1170,1422,1023,1261,1025,1286,1574,1472,1247,1201,1318,1267,1294,1463,1377,1101,1531,978,1287]),(39799,[688,1359,2180,1215,1067,660,1303,549,954,705,883,1371,1618,1753,1126,1278,1739,929,1120,2043,1678,1198,1468,1608,1167,1151,1160,1322,1384,705,1226,1192]),(42817,[1285,924,749,1409,1979,741,1012,1628,1653,1594,1154,1717,1861,749,1171,1320,1459,1875,1500,1816,1126,1288,1355,2023,1667,583,1539,724,1294,1373,1125,1124]),(39230,[1034,996,644,1587,1643,835,976,1655,1268,887,1577,1757,2203,778,1231,1336,1559,1420,1545,1311,1165,1117,1144,1026,1534,410,1402,443,1286,1657,788,1016]),(39997,[2172,1378,968,1064,1237,1212,1975,1158,1759,1272,662,1784,1212,1492,1045,2153,1072,1040,770,1630,620,1439,909,856,1294,1654,868,1059,1094,1272,999,878]),(43976,[1009,1473,1550,822,780,1616,1831,1973,843,1347,1601,1068,1926,1409,2015,1974,932,1241,1615,1181,982,765,1211,1569,1259,1691,2122,1268,902,989,1612,1400]),(40242,[503,945,1692,1164,983,1595,1588,2087,1711,1182,860,1481,1029,887,650,796,1396,1722,1346,1000,1485,1870,840,1036,895,1642,1138,1326,1387,986,1654,1366]),(42006,[1206,1417,980,1530,1568,1170,1636,827,1388,1823,2544,766,1304,1303,1403,1356,1187,1432,737,1323,2009,2452,1104,1005,861,1123,1276,1234,1167,1008,1000,867]),(38540,[1186,1115,991,2114,1373,1309,820,1224,1465,1346,1579,1131,258,1685,589,1800,685,671,1887,1122,1145,723,1146,1348,1308,874,1563,1125,925,716,1664,1653]),(37480,[1307,1430,1364,861,930,1247,705,916,468,1604,1253,1351,808,509,1487,1574,1432,1526,1326,1060,1572,1051,1285,1228,918,1380,358,519,868,1683,2081,1379])]
private def n0_5 : LNR := [(41999,[1228,1680,1428,1464,1390,1628,1070,1223,1337,1404,1241,1278,1160,1124,1197,1327,1071,1215,1333,1496,1585,1313,1407,1251,1201,1346,1498,1000,1192,1553,1062,1297]),(36681,[665,766,1640,1183,1374,1145,1397,481,671,424,838,1214,1710,1412,1166,1554,1446,556,849,1792,1917,888,1011,1302,1148,936,1002,995,1632,965,1090,1512]),(41225,[746,930,647,1087,1765,913,605,1927,1161,1450,1086,1962,2218,1209,1094,1319,1406,1690,1487,1536,1113,1411,1212,1253,1725,864,1444,1302,929,1631,1073,1030]),(40205,[753,1382,757,1189,892,1251,1539,1020,670,1392,1105,836,1069,1393,1131,1126,1659,1551,1202,1223,317,1405,1654,1304,910,1803,1956,1204,1999,1715,1244,1554]),(42007,[1873,1320,1419,1390,1338,1070,1806,2016,1465,1266,1246,1442,580,1470,1302,2050,1820,1168,611,1808,948,1176,742,1039,1501,1887,685,1184,1410,1464,603,908]),(43090,[1134,1252,1749,1314,1191,1474,1635,1646,1676,1560,1448,853,2030,1193,2001,1774,1354,921,1839,1058,1008,336,1173,1275,1031,1470,1557,1355,970,1282,1842,689]),(41250,[1566,1316,1370,844,2103,1222,1356,830,1226,1199,1395,2076,1127,112,1563,1200,1334,614,1378,598,1172,1208,1328,794,1448,1632,1403,2005,1823,1057,1093,1858]),(41369,[1383,1373,170,1236,1468,1210,1738,762,1288,1611,2250,714,1609,1305,1406,1166,1373,1101,879,1298,2045,2226,707,1224,1316,1573,1460,1328,937,937,1538,738]),(37284,[1388,1013,977,1515,1190,1367,300,1317,1372,1184,1546,894,405,2021,740,1692,1322,840,1730,724,1032,1027,1146,915,1748,727,1642,1098,901,652,1501,1358])]
private def n0_6 : LNR := [(41301,[1264,1570,1366,1220,997,1584,953,1210,1296,1195,1339,1336,1287,1121,1247,1367,1181,1405,1430,1551,1314,1400,1020,1214,1362,1061,1394,1720,1340,1272,1064,1221]),(38242,[708,802,1761,986,1094,839,1465,349,1056,1108,1008,1570,1509,1629,1292,1055,1398,592,1463,1991,1714,1237,863,1777,746,1456,1070,1050,1129,1097,921,1507]),(43558,[1682,814,1596,2102,807,1433,1534,1323,1011,1269,1232,1807,1178,1891,1628,784,1223,2150,932,806,1950,759,1303,1323,1426,1229,1657,1304,1537,1507,1168,1193]),(38692,[651,1348,1099,911,1470,1174,1370,753,1059,1283,977,641,849,1651,1273,716,1297,1683,1045,1313,277,1331,1368,1189,1062,1507,1705,1361,1985,2022,1234,1088]),(42481,[1717,1568,1244,1092,1211,1396,2012,1596,1649,913,1073,1835,933,1803,1189,1994,1436,1083,622,1762,773,1447,1421,822,1761,1532,896,1071,855,1667,876,1232]),(38609,[1948,1455,1550,985,935,869,914,2004,946,1098,1734,1237,1583,1563,769,326,1094,490,695,967,844,1258,1469,1657,1302,899,1047,1604,1225,1356,1567,1219]),(42254,[1534,1169,1423,737,2005,1194,1330,918,1255,1050,1681,2003,899,604,1493,1277,1668,778,1539,434,1240,1472,1800,1171,1222,1569,1631,1758,1562,1254,983,1601]),(43308,[1168,1203,508,1671,1638,1500,1380,1087,1353,1368,2051,880,1368,1537,1646,1448,1495,1180,752,1207,1895,2488,1251,1568,1101,1652,1344,1470,934,1042,1484,639])]
private def n0_7 : LNR := [(41249,[1258,1625,1603,1227,1220,1492,959,1272,1330,1558,1299,1233,1126,1180,1229,1341,1305,1244,1135,1502,1410,1289,1377,1139,1313,1010,1518,1295,1445,1158,880,1277]),(39492,[564,1209,1747,1318,1334,1709,1438,1693,2160,876,908,1044,1256,1037,989,721,1449,1546,1538,934,1424,1609,1045,694,1135,1531,731,1090,1505,947,1572,739]),(44738,[2077,838,1183,1786,1351,1894,1848,1257,854,1467,835,1637,1028,1943,1951,681,1157,1451,1450,1230,1952,1232,1668,1357,1678,876,1429,1029,1617,1496,1486,1000]),(35693,[981,912,667,957,974,1402,1231,866,935,1326,919,479,1153,1200,1230,1097,1123,1468,1092,927,279,1418,1245,1187,786,1541,1739,1417,1797,1795,797,753]),(39073,[1716,1808,1655,651,1153,841,461,868,557,1216,1267,963,717,1133,1576,1667,1613,2211,1585,727,1520,1425,1047,1405,1103,1377,530,904,765,1541,1796,1275]),(40111,[1749,1626,1448,1266,1272,917,790,1668,1661,1139,1391,1282,1733,1717,864,554,855,644,458,824,1065,1316,1723,1672,895,867,766,1775,1208,1716,1685,1565]),(41254,[1200,1341,1181,848,1982,1065,1644,854,1312,930,1504,1950,861,442,1644,1381,1338,602,1575,508,1324,1209,1628,944,1457,1390,1401,1908,1669,1008,1300,1854])]
private def n0_8 : LNR := [(41582,[1304,1393,1589,1452,1369,1546,982,1251,1247,1559,1145,1256,1208,954,1138,1321,1047,1274,1249,1561,1293,1508,1366,1393,1301,1182,1499,1429,1287,1377,979,1123]),(37317,[1003,603,1817,1233,1200,816,1422,729,789,824,974,1118,1577,1623,977,1385,1448,673,1462,1911,1700,1222,1369,1102,710,1007,970,1088,1098,928,700,1839]),(41955,[819,1127,404,1338,1517,633,1361,1788,1346,1533,1464,1686,1955,944,916,1425,1351,1591,1970,1407,1506,1036,1151,1556,1782,944,1252,864,1211,1960,800,1318]),(39922,[1439,759,1224,1015,1408,1502,1526,1456,1777,1336,1363,1631,773,1600,1249,2231,1181,1029,301,1585,774,885,1057,1334,1618,1721,416,1027,1471,1557,827,850]),(41001,[983,1332,1379,1084,1264,1536,1555,1942,1161,1189,1664,805,1889,1143,2247,1681,644,1428,1541,1546,793,376,1393,1382,583,1340,1568,1506,763,794,1385,1105]),(38201,[704,1242,1738,940,1260,1740,1758,1767,2023,789,656,1083,1086,755,700,474,1299,1659,1487,907,1339,1679,774,1059,1062,1449,1292,648,1130,840,1617,1245])]
private def n0_9 : LNR := [(40403,[1393,1141,1525,1460,944,1635,1059,1058,1430,1229,1197,1286,1256,875,1276,1407,1162,1394,1142,1368,1078,1398,1289,1415,1259,1053,1359,1508,1172,1333,1114,1188]),(37321,[478,775,1871,1137,1065,880,1391,584,735,895,878,1213,1737,1529,946,1471,1746,822,1059,1621,1898,1042,1542,1240,950,1204,847,1320,1358,709,720,1658]),(36547,[757,1373,520,949,1208,1316,1111,957,872,1387,885,632,871,1237,1487,629,1460,1547,810,1539,224,1144,1738,820,1088,1480,1668,1132,1841,1306,1259,1300]),(42501,[1560,1641,1253,1743,1724,1405,1822,1782,1570,1153,1298,1733,1016,1459,1254,1890,2061,1199,495,1622,537,1068,824,1323,1404,1520,609,909,1276,1231,940,1180]),(45799,[1319,1443,1854,1203,1611,1427,1556,1827,1379,1353,1469,540,2056,1232,2156,1713,1197,1381,1430,1762,1086,557,1352,894,1264,1432,1887,1541,896,1257,2195,1530])]
private def n0_10 : LNR := [(40753,[1291,1540,1347,1272,1373,1689,1039,1172,1424,1481,1170,1162,986,1188,1203,1248,1312,1135,1310,1518,1462,1113,960,1436,1217,987,1208,1426,1275,1440,1068,1301]),(43235,[2128,804,1411,1938,1222,1474,1613,1114,962,1426,882,1975,1108,2176,1807,443,1080,2094,1237,1101,1835,590,1355,1176,1243,1255,1471,1230,1614,1179,1124,1168]),(38727,[1133,1201,762,983,1125,1172,1524,720,1271,1098,1080,275,1055,1495,1341,1150,1444,1615,976,1189,517,1180,1541,992,1120,899,2065,962,2230,2092,1311,1209]),(41045,[1736,1061,1592,1199,1373,1067,1850,1712,1465,1004,1442,1415,511,1445,1194,2128,1433,1384,334,1676,667,1298,1511,1238,1757,1354,781,1211,1028,1489,668,1022])]
private def n0_11 : LNR := [(41853,[1310,1097,1229,1398,1109,1390,1172,1227,1461,1022,1332,1210,1306,1050,1245,1290,999,1524,1450,1639,1255,1376,1500,1456,1397,1445,1179,1675,1217,1147,1516,1230]),(38416,[970,905,1720,1476,938,989,1496,672,655,869,704,920,1795,1514,1289,1106,1827,536,1495,1654,1542,1341,1746,1314,1361,1499,1094,867,932,776,778,1636]),(42416,[828,1206,856,1266,2278,737,831,1737,1251,1521,1057,1822,2156,1243,827,1497,1202,1793,1934,1325,1349,1359,1343,1458,1490,1033,1505,1187,1017,1825,629,854])]
private def n0_12 : LNR := [(42012,[1223,1219,1328,1333,1036,1433,1019,1229,1381,1223,1382,1144,1252,1216,1240,1321,1473,1714,1216,1423,1329,1284,1296,1306,1604,1239,1196,1814,1290,1168,1177,1504]),(40134,[935,914,1844,1669,1113,446,1450,843,1003,1013,486,941,1705,1672,1338,1437,1400,805,1599,1700,1672,1559,1578,1526,931,1653,1007,1199,1384,752,890,1670])]
private def n0_13 : LNR := [(41761,[1337,1371,1189,1197,1094,1291,1231,1202,1522,1608,1469,1035,1194,1150,1122,1220,1196,1529,1290,1443,1584,1099,1124,1422,1448,1364,1228,1450,1496,1247,1005,1604])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1024 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 1048576 1272 51775488 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 1048576 1272 51775488 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 1048576 1272 51775488 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,2,3,4,5,6,7,9,10,11,13,15,16,17]
private def cSh1 : List (List Nat) := [[11,1,1,0,2,3,4,6,7,8,10,7,11,10],[1,11,0,1,5,6,2,4,10,11,8,9,8,7],[1,0,11,0,4,5,6,3,9,10,7,10,9,8],[0,1,0,11,3,4,5,2,8,9,11,11,10,9],[2,5,4,3,11,0,1,0,2,3,5,7,8,9],[3,6,5,4,0,11,0,1,6,2,4,11,7,8],[4,2,6,5,1,0,11,1,5,6,3,10,11,7],[6,4,3,2,0,1,1,11,3,4,6,8,9,10],[7,10,9,8,2,6,5,3,11,0,1,2,3,4],[8,11,10,9,3,2,6,4,0,11,1,6,2,3],[10,8,7,11,5,4,3,6,1,1,11,4,5,6],[7,9,10,11,7,11,10,8,2,6,4,11,0,1],[11,8,9,10,8,7,11,9,3,2,5,0,11,0],[10,7,8,9,9,8,7,10,4,3,6,1,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(4,8,11,20000),(4,8,11,20000),(5,8,12,20000),(5,8,12,20000),(4,8,11,20000),(5,8,12,20000),(5,11,12,20000),(5,11,12,20000),(4,8,11,20000),(5,8,12,20000),(1,9,12,20000),(1,9,12,20000),(5,11,12,20000),(1,9,12,20000),(5,11,12,20000),(1,9,12,20000)],[(3,11,13,20000),(3,9,10,20000),(3,9,10,20000),(3,11,13,20000),(4,6,8,20000),(6,8,11,20000),(6,9,12,20000),(6,9,12,20000),(6,8,11,20000),(4,6,8,20000),(4,6,8,20000),(4,10,12,20000),(4,10,12,20000),(4,6,8,20000),(5,9,11,20000),(5,9,11,20000),(4,11,13,20000),(4,11,13,20000),(4,10,12,20000),(4,10,12,20000),(3,11,13,20000),(3,11,13,20000),(4,11,13,20000),(3,9,11,20000),(4,11,13,20000),(3,9,11,20000),(6,8,11,20000),(6,8,11,20000),(3,9,10,20000),(3,9,10,20000),(6,9,12,20000),(5,9,11,20000),(3,9,11,20000),(3,9,11,20000),(6,9,12,20000),(5,9,11,20000)],[(7,9,13,20000),(7,9,13,20000),(4,5,10,20000),(4,8,13,20000),(4,8,13,20000),(4,5,10,20000),(4,5,10,20000),(5,6,8,20000),(5,10,12,20000),(5,10,12,20000),(5,6,8,20000),(4,5,10,20000),(5,6,8,20000),(6,10,13,20000),(6,10,13,20000),(5,6,8,20000),(5,10,12,20000),(6,10,13,20000),(6,10,13,20000),(5,10,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000)],[(5,7,9,20000),(7,9,12,20000),(7,9,12,20000),(5,7,9,20000),(5,7,9,20000),(5,10,11,20000),(5,10,11,20000),(5,7,9,20000),(6,10,12,20000),(6,10,12,20000),(7,9,12,20000),(7,9,12,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(97136,[2617,2710,2709,2223,2968,2174,1947,2231,2215,2580,2309,2335,1649,2578,2922,2150,2378,2398,2195,2294,1968,3061,2462,2131,2441,2763,2587,2461,2523,2455,2388,3094,2325,2545,2347,2123,2652,2110,2303,2815]),(100345,[2093,2124,2482,2026,3146,2225,3399,2635,3351,2097,1693,2656,3223,2565,1155,1710,2783,1781,1951,3641,3251,2517,3371,1479,2905,3797,3815,3119,2658,1676,1929,1639,2707,2918,3450,1978,2651,2320,1293,2136]),(102603,[1006,2663,1979,1810,3330,3411,2970,2512,1983,3095,1821,3702,3587,2445,1325,1780,3157,1874,2046,3385,3054,2322,4046,2018,2739,3155,3103,2006,3077,2334,2268,2224,2651,3021,3496,2023,2882,2368,1722,2213]),(95583,[1331,2260,2339,3200,2033,1563,2047,957,1906,2474,3215,2011,2930,3382,3121,2017,2482,2701,3630,2966,2740,2198,2890,1478,2395,1157,1284,3640,1474,2255,2024,1839,2655,3303,1806,2650,3428,3090,1742,2970]),(86490,[2062,1008,931,3006,712,2551,1992,2720,3311,1996,3410,2929,1374,2249,1946,2553,1873,3409,1596,2372,1820,2516,1918,1676,2928,1598,3206,1293,1473,1667,1995,2971,2501,2265,2198,2044,2413,1818,1150,3040]),(96001,[2360,1525,3857,2364,2571,3505,1924,2672,2794,1103,1492,1886,1827,1720,2236,2920,2857,2518,2235,2443,3914,1667,1169,2162,1501,2215,2160,1887,2149,3235,1258,2373,3365,2767,2832,1746,3895,2596,3595,2706]),(98484,[3073,2632,2134,2636,2878,2620,3083,2490,1233,2151,2847,1240,1949,2284,1440,3442,2957,3084,3203,2145,3840,2806,2733,3811,3268,1437,2739,2204,3029,2279,2355,2520,1169,1560,2154,2289,1688,2288,1332,3462]),(93883,[1823,3003,1692,1124,2158,3783,2427,2466,2268,1556,3130,2660,2761,2577,3648,3656,1943,1748,3110,1690,1879,3586,2392,2496,1568,2990,3032,2932,1659,2494,1823,1311,2219,1835,2811,2088,863,1858,3085,1739]),(95442,[3882,3321,1775,3597,2787,2695,2439,2493,2837,2514,1036,3643,3123,1683,2533,2196,1990,2502,2392,1583,2443,2393,1909,2329,2765,1322,1050,3938,2189,636,2617,2671,2958,1841,2424,2226,2905,1442,2811,1552]),(92045,[2597,2642,3255,2988,3566,1992,2217,1760,2299,3010,2338,2595,3436,2913,2426,2764,1113,2773,1033,2206,1767,1864,1219,2087,2498,2662,2633,326,2988,1703,2386,932,1865,1850,1723,3398,2099,3113,2423,2586]),(95084,[2162,1934,1811,2301,1471,887,1929,3249,1496,3291,1810,1906,1576,3651,1943,3027,3682,2317,1442,2800,2130,1925,2345,2591,2070,1811,3655,3203,2744,2227,3301,2054,2834,1739,2547,3253,2355,2254,3753,1608]),(99408,[3233,3605,2022,3662,2877,2962,2137,3294,3061,2784,2276,2641,3937,932,2161,2209,2320,2347,3519,1932,1458,1782,1802,2293,2772,2067,2127,3029,1831,987,3030,3569,2859,1701,2115,2220,2648,1497,3553,2157]),(90895,[3036,1706,2408,1685,2346,2431,2445,1504,3369,2402,2219,2867,1040,1258,2525,1316,2684,2705,2578,2689,2584,1266,3684,2088,2854,2940,1372,2662,2994,3854,2353,1808,2872,1587,892,2772,1188,1872,2576,1464]),(97915,[2239,2281,2269,2624,1458,1612,1848,3453,1387,2321,2310,1992,1724,3684,1741,2955,2440,1531,2016,3193,1767,1782,2693,2428,2220,1694,2961,2686,3417,2772,4055,2587,3074,2272,3406,3216,1929,2346,3674,1858])]
private def n1_1 : LNR := [(96547,[2208,1865,2385,2507,2717,2313,1791,2764,1926,2480,2589,2399,2644,2540,3249,2639,2311,2274,1873,2229,2481,2523,2465,2171,2707,2524,2012,2414,3044,2512,2323,2859,2390,2643,2643,2315,2315,2112,1998,2393]),(93492,[1048,3139,2519,2991,2295,1901,1794,903,1849,2947,2835,2031,2541,3654,2825,2564,2210,2107,2822,3598,2990,2149,2860,1433,2075,1370,1388,2746,1299,2182,2301,1794,2499,2231,1418,1839,3450,2389,2771,3735]),(104382,[1186,2501,3061,2403,3080,3057,2755,3326,3520,2442,2067,3251,2684,2548,845,1767,2622,2240,2402,3282,2509,2280,3416,2523,2775,2750,3977,3666,3390,2328,2388,1787,1574,3462,2890,2637,3059,2059,1553,2320]),(92169,[3035,2278,1902,785,1847,2618,1794,2633,2452,2415,2625,1248,2963,1507,2130,1451,1989,1858,1218,2905,2031,2671,2173,3742,2108,1976,2000,3515,1780,2229,2661,3271,1272,3180,1865,2323,2334,4673,2348,2364]),(92291,[1998,3324,1692,1638,1185,3696,2418,1703,1967,907,2875,2974,2768,2761,3071,3491,2866,2102,2462,2075,1980,2815,1881,2817,1677,2701,2962,3057,2040,2772,2267,1292,2397,2450,2483,2482,297,1823,1694,2431]),(87349,[2243,993,777,2798,1701,2355,2452,2311,3440,1964,3823,2961,961,2822,1659,2343,1298,3378,2329,2236,1689,2479,1843,1898,2029,2027,2597,1523,1700,793,1569,3543,2534,2209,3010,1749,1953,2434,1940,2986]),(96539,[2832,2828,2339,2656,2725,2838,3661,2686,1225,2113,2619,1163,1238,2018,1706,2671,1786,2406,3398,1460,4441,3333,2532,2907,3688,1624,2652,1741,3103,2049,2471,2237,1889,2007,1941,2419,1969,2102,2120,2946]),(98180,[2438,3416,1912,1680,1458,963,2087,2561,2300,2662,2277,1915,1714,3506,1585,3468,2895,1240,2361,2834,2157,1903,2173,2610,2860,1343,2790,2156,2779,2683,3147,3200,3629,2756,3329,3629,2695,2484,3239,1346]),(90097,[2481,924,2441,1138,2445,2701,1943,1963,3438,3009,2141,2949,1073,1956,2060,1813,2809,2671,2585,1907,1816,2222,3233,2265,3273,2952,1019,2820,2785,3081,2621,1504,3490,1434,0,3293,1935,2060,2304,1543]),(94251,[3237,2724,3346,2759,3454,1286,2677,1746,2599,2826,2872,3248,3713,2134,2010,2645,1072,3422,1424,1670,2073,2948,2114,2468,1391,1455,2864,938,3012,2477,1976,1181,2647,2267,1925,2730,1998,2922,2496,1505]),(92753,[2262,2188,2848,3002,1482,1334,2266,2674,2834,2960,990,1894,2927,2857,2619,624,2910,1874,3164,1198,1614,2605,2344,3100,2714,3411,2225,991,1356,3657,2015,2145,1743,2876,3327,1629,2005,1826,2967,3296]),(97644,[3119,2061,2956,3512,3005,1668,2955,1193,2193,3367,2205,3419,3568,1725,2342,3392,1469,2801,1702,3470,2176,2447,1925,2396,1878,2638,3058,916,2891,2647,2366,1542,1566,2480,1308,3291,1849,2976,2961,2211]),(91964,[2747,3673,2927,3083,2420,3005,2329,2808,2194,2715,1604,2720,3092,1055,2208,1661,2109,2907,2290,2142,2145,1913,2211,1693,2129,1731,1081,3472,1899,1289,3244,3302,2202,771,3146,1849,2033,1283,3097,1785])]
private def n1_2 : LNR := [(94821,[1956,2210,2800,2451,2513,2083,1674,2712,2441,2326,2355,2765,2106,1823,2712,2731,2360,2244,2312,1905,2173,2266,2543,2457,2140,2096,2671,2769,2784,2720,2426,2820,1996,2742,2147,2171,2576,2224,1901,2720]),(97095,[1896,2346,1977,2860,2791,1283,1629,1464,2451,2155,3060,1825,3360,4183,3385,2276,1947,3071,3109,2949,3327,1393,2533,1837,2459,2160,1699,3665,1043,2352,2844,1968,2531,2320,2493,2298,2858,2814,1343,3141]),(97643,[3923,2528,2905,2502,3034,2737,2966,3192,1069,2929,2714,744,1763,2943,2031,2418,1978,2176,3424,1571,3792,2658,2516,2711,3490,2610,3183,2405,2945,1986,1808,2931,1736,1177,1713,1858,1898,2120,1560,2999]),(89037,[2263,2231,1401,837,2067,2756,2287,2751,2159,2840,3513,1456,2882,1738,1849,1305,953,1851,1037,2678,2121,3025,1543,3246,2292,2586,1337,3164,1743,2528,2310,3129,728,3048,1579,2535,2605,4010,2746,1908]),(95275,[3147,2956,2185,1435,1252,3257,2545,2339,2375,1708,3405,2687,2502,2217,3768,3788,2857,1378,2297,2573,2057,3130,2246,2282,1768,2979,3468,3235,1727,2037,1487,605,2381,2403,2601,2161,1319,1923,2366,2429]),(94763,[2894,1350,2933,2743,3407,3392,2049,2741,2006,987,2244,1521,2108,2232,1699,2785,3665,2659,3024,2922,2839,1741,1179,2365,975,2751,1715,1826,1758,2461,1250,2300,2555,3732,2683,2944,3499,1927,2825,2077]),(93466,[2066,2931,2334,1978,1445,995,2523,2581,3068,2847,1382,2184,3120,2518,2411,1033,3322,3071,2985,1217,1634,2979,2033,3167,3005,2773,2401,1073,1421,4020,1993,1816,2185,2579,2576,1224,2291,2006,3175,3104]),(97975,[2530,2733,1800,2246,1507,1458,1546,3381,1803,2125,2045,2231,1344,4145,2126,2651,2880,1934,2317,2771,1859,1763,3065,2494,2584,1402,3076,2333,3688,2476,3003,2541,2449,2135,3391,3474,2527,3168,3941,1033]),(100683,[3053,3835,2807,3734,1975,3154,2581,2479,2674,2394,2039,3334,3420,1360,2687,2313,2421,2952,2171,2196,1494,2160,1586,2542,3832,2192,952,3599,2732,1098,2652,2852,2530,1520,3036,2821,3246,1420,2818,2022]),(96656,[2707,2872,1717,2411,1295,1346,2185,2514,1613,1975,2235,1946,2096,3163,1756,2383,3296,2095,2089,2809,1835,2355,2060,1136,2096,2026,3623,2667,3612,3448,3191,3224,2679,1628,2490,3947,2559,2481,3460,1636]),(89915,[1372,2849,3415,2164,1524,1397,2862,2739,3012,2977,1493,1879,2096,2434,2057,1376,3154,2238,3515,1015,1895,2705,1724,2056,2421,2502,1508,1460,1753,2852,2687,1532,1670,2486,3776,1744,1168,3219,2458,2731]),(101389,[2981,1995,2550,3190,3166,2195,3319,2514,3578,3071,2026,2379,3473,1934,2476,3560,421,2726,2747,2470,1821,2918,2684,3053,983,1915,3053,662,2732,2177,3189,1772,3178,2090,1970,3122,2676,3009,2823,2791])]
private def n1_3 : LNR := [(92444,[2261,2677,2173,2138,2286,2019,1816,2544,2200,2039,1981,2662,1896,2069,2655,2626,1743,2248,2374,2275,2537,2613,2106,1905,2691,2435,2272,2327,2958,2778,2143,2702,2247,2372,2309,1779,2876,2425,2005,2282]),(91992,[2561,2372,2205,2772,3392,4312,2342,3242,2530,1019,2393,1880,1749,1871,2301,1926,2931,2452,2291,2260,2940,1152,1523,2534,810,2432,1567,1096,1756,2929,1345,1778,2496,2260,2949,2649,3541,2597,2680,2157]),(96527,[3447,2302,2714,2141,2569,3023,3785,3233,850,2395,2439,1325,1623,2581,1929,2999,2454,2418,3240,1780,4078,2636,3052,2971,3648,1307,3108,1690,2356,2197,2704,2443,1326,1468,1717,2345,1692,1933,1529,3080]),(95817,[2653,2004,1425,1604,1762,3650,2243,2431,2138,3119,2797,1345,3223,2141,2605,1926,2105,2228,464,2093,2785,2830,1273,3202,2252,2810,1896,3011,2322,2756,3280,3037,1278,3558,1498,2775,2384,4246,2432,2236]),(91046,[2928,545,1916,2937,1362,2555,2438,1503,2713,2409,4094,2859,1330,2487,1641,1808,1827,2994,2141,2751,1996,2923,2007,1536,2171,3191,3407,1754,1425,1134,2644,3759,2388,1794,2713,1296,2596,1776,2452,2846]),(89698,[3144,2125,3554,2918,3011,1542,2659,1523,2229,2552,2787,2055,3072,2130,1737,2996,923,2959,1137,2332,1614,2033,2578,2543,1610,1343,2617,1231,3383,2561,2613,483,2554,2105,2418,1285,1845,2936,2738,1823]),(93330,[3262,2475,3641,1947,979,1278,1926,2666,3232,3019,1698,2811,3243,3299,2696,810,3240,1426,3181,818,2267,3136,2247,2918,2231,2639,2284,1177,1828,2645,1531,1942,1796,2933,2625,1799,2343,1942,2802,2598]),(91035,[2513,1226,2555,1199,2581,2641,2164,1625,3580,2964,2457,2612,1474,2239,1891,1834,2406,2450,2463,2345,2124,1944,2801,2315,3226,2703,886,2779,2938,3259,2223,2260,3888,2017,324,3365,1419,1338,2254,1753]),(90469,[1387,1676,3481,1230,2929,2141,1808,1781,3053,3438,1929,2530,1117,1129,2115,1635,2880,2859,2972,1997,2680,2690,3125,1709,2385,2667,1242,2847,2543,2505,2416,2651,3357,1109,1846,3610,608,2569,2127,1696]),(103683,[2657,2899,1618,2274,1799,1203,2319,3317,2598,2214,2049,1467,2041,3027,2039,3571,2507,970,2908,3406,1901,2544,3175,2878,1743,2027,2962,2119,2974,2757,3607,3095,3784,1783,3211,4168,3172,2546,3629,2725]),(95748,[1899,2537,2392,2893,1385,1217,2749,2543,3182,3290,1127,2804,3015,2658,3365,1143,3429,2794,2660,1809,2021,2172,2379,3018,2462,2880,1862,922,1847,3937,2256,2634,1528,2792,3255,2042,1729,1503,2521,3097])]
private def n1_4 : LNR := [(95684,[2497,2541,2274,2174,2796,1664,2519,2102,2252,2313,2496,2989,2097,1963,2801,2822,2882,2259,2256,2452,2342,2271,1961,2805,2539,2766,2255,2172,2551,2392,2759,2543,2212,2288,2438,1779,2878,2328,1956,2300]),(97573,[1573,2586,2272,3047,1710,2452,2733,324,1956,2857,2597,2084,2511,3149,3932,1307,1895,3081,3725,2764,2899,1942,2586,2560,2098,1524,2134,3343,2370,1864,2433,1745,2661,2171,1917,2747,4078,2728,2157,3061]),(98457,[1178,2936,2573,952,2826,3057,3585,2410,2817,3001,2341,3037,3400,2818,917,1812,2671,1432,2339,2549,2902,1636,3002,2555,2545,2372,3054,2131,2963,1103,2523,2568,3178,3541,3221,3008,2508,1695,1532,1769]),(96123,[900,2200,2534,2452,2129,2046,1936,1190,2318,2709,2995,1806,2620,4035,3969,1929,1785,2390,3030,2893,3192,1458,2567,1971,2852,1347,2007,2900,2195,1772,2491,1797,2778,2466,2067,1476,3732,2889,3084,3216]),(95797,[2106,1761,1251,3469,1531,2465,2135,3082,3645,2907,3596,2896,1859,2082,1297,2981,1852,3311,2925,3028,1247,2565,1988,1813,1717,2952,3560,1702,1594,1001,3058,3242,2545,2368,1757,2315,2494,1976,2438,3286]),(93467,[2538,2190,2924,2488,2570,3392,2612,2850,2236,1492,1905,1077,1752,1922,2185,2768,2865,3589,2286,2115,2998,924,2076,2356,403,3012,2010,1767,2286,2863,1188,2614,2748,2845,2765,2307,3688,2330,2862,1669]),(89684,[2383,1606,1848,1767,1665,2615,2625,2081,1956,2398,2080,2023,3125,1349,2519,2135,1763,1257,1196,3191,2772,2598,2095,2229,2056,2314,1737,2623,2170,2374,2573,3055,290,3398,1232,2904,2345,4077,2918,2342]),(91993,[3464,3266,1619,3535,2691,2612,1974,2830,2584,2071,969,3001,3086,1823,2255,2472,1715,2424,2510,1402,2315,2603,1941,1842,2716,1524,1372,4037,1754,1296,2655,2799,2694,2000,2736,1886,2260,1387,2949,924]),(94661,[2451,2567,3278,3570,4178,1317,2392,1747,2038,2690,2374,3112,3467,2165,1975,2469,641,3108,1530,2380,1749,3665,2290,2522,1977,1869,2893,1025,2513,2596,1517,1375,2691,2012,2143,3108,1777,3153,2426,1911]),(93717,[2154,2110,3215,2967,1353,1106,2328,2473,3113,2563,1399,1909,3221,2662,1790,1314,3373,2261,3013,1014,1707,2973,1964,2608,3532,2961,2091,1593,1343,3906,2168,1867,1962,3007,3122,1521,1591,2324,2882,3257])]
private def n1_5 : LNR := [(95190,[2082,2524,2106,2540,2775,2021,2633,2231,2119,2368,2330,1789,2446,2031,3102,2517,2653,2131,1918,2460,2466,2438,2508,2294,2889,2843,2086,1962,2441,2187,2481,2548,3034,2727,2621,2091,2239,2484,2015,2060]),(94590,[1206,2816,1407,2243,2469,1550,1586,994,1361,3288,2950,1974,2894,3226,2882,1790,2518,3652,3670,1952,2823,2309,2461,2219,2035,2084,2974,3126,1338,2330,2181,1527,3284,2384,1142,2156,3734,2091,3099,2865]),(97993,[1835,2806,3065,1287,3483,2791,2988,2644,3372,2927,1654,3437,3151,3191,1342,1614,2742,997,1747,2448,2758,2905,3556,2077,2341,2160,3707,2447,2402,1254,1760,1998,2119,2963,2965,2373,3265,1939,1726,1757]),(99444,[3008,3122,2050,1333,1556,3451,2589,2170,2839,1404,3007,2867,2178,2100,4262,3641,2523,2450,2859,3094,1869,2459,3073,2569,1607,3278,2773,3195,2229,2243,1977,831,2007,2449,2936,2570,1068,2174,3060,2574]),(83775,[2333,551,1572,3378,1032,2348,2075,2196,2308,1796,2852,2521,1460,2110,1608,1647,1308,2512,1713,2619,1530,2152,2935,2258,1917,2577,3440,1365,1551,1004,2163,3517,2629,1879,2798,1707,1877,1565,1895,3077]),(96503,[2596,2557,3130,2018,2677,2651,2839,3199,1564,3064,2028,1375,1519,2192,1857,2759,2422,2832,3735,1884,4001,3002,2518,2198,2789,1904,2475,2020,2821,1647,2348,2935,1589,1445,2423,2680,896,2879,1681,3354]),(94107,[3086,1116,2602,1799,2743,2623,1898,2051,3390,3002,2769,3211,1318,2245,1845,1728,2667,1899,2769,2491,2431,1577,3310,2184,2614,3304,589,2825,2891,3472,2625,2300,3659,1806,684,3408,1615,1853,1922,1786]),(99674,[3537,3276,2018,3985,2603,3151,2101,3263,2772,2288,1611,3123,4009,1186,2271,2171,2933,3012,2268,1943,1682,1819,1731,2053,3658,1849,1821,3967,1782,1444,3012,3067,2474,1348,2739,2498,2316,1701,3265,1927]),(96862,[2512,2194,2962,3205,3900,1862,2340,1798,2723,3124,2137,3367,3077,3058,2105,3892,992,3121,1971,2642,1697,3390,1658,2623,1303,1866,2339,1355,2898,3033,2888,1834,2362,1644,2076,1628,1977,3435,2046,1828])]
private def n1_6 : LNR := [(93000,[2040,2419,2780,2225,2740,2244,2405,2144,2364,2225,2419,2201,1498,2026,3028,2257,2513,2418,2099,2035,1876,2133,2604,2390,2363,2312,2745,2264,2636,2202,3159,2464,1961,2453,2290,2028,2514,2118,2398,2010]),(98619,[1242,3132,2561,1941,2540,3659,3548,1896,3216,2764,1262,2936,2910,2864,1291,1732,2796,2193,1704,2627,2196,2188,3041,1977,3354,2963,3521,2384,3247,1568,1487,1789,2699,2473,2961,3114,3389,2188,1084,2182]),(89011,[2649,2386,1800,1020,2313,2630,1716,2845,1577,2179,2218,1708,3039,1485,2165,1086,1467,1491,841,3447,2061,2307,2887,3581,2343,2525,1870,2683,1275,2222,2188,3381,1005,2840,1377,2357,2277,3649,3070,3051]),(97930,[1966,2861,2640,2446,1237,2921,3227,2272,1979,1732,2337,2911,2606,1857,3627,4168,1899,1765,2679,3229,2079,3477,2743,2117,1961,3489,2939,2994,2129,2637,1602,1723,2199,3106,1918,2439,780,1994,3106,2139]),(100600,[2760,1862,2794,2860,2722,2828,2523,3362,3325,1389,1794,1210,2278,1753,2708,3094,2688,2310,3306,2904,2748,1786,2259,2745,721,3001,1899,1120,1567,2802,2772,2238,3635,2812,2804,3076,4100,2725,2650,2670]),(98034,[2266,2830,1759,2541,2034,1093,1709,2845,2066,2279,2512,2130,1623,3608,1725,3067,2897,1136,2210,3552,1907,1973,2564,1848,3326,1574,2798,2544,2905,3660,2360,3039,2672,1753,3369,3098,2603,2988,3557,1614]),(87798,[2317,749,2313,1058,2751,2425,1681,1869,2986,2692,1637,2753,1601,2008,1984,1943,2352,1990,2852,2190,2275,2944,2432,1973,2844,3060,762,2890,2670,3255,2585,2196,4055,1265,1000,2772,1502,2067,1378,1722]),(101229,[3431,3422,2628,3314,2714,2318,3163,3390,2608,1753,2503,3610,3525,1457,2418,2029,2272,2778,2554,1913,1875,2032,1811,2080,3309,2181,1099,4416,2188,1673,2894,2807,2714,1876,2559,2060,3105,1803,3044,1903])]
private def n1_7 : LNR := [(94701,[2154,2182,2512,2502,2342,2042,2413,2752,1760,2581,2354,2515,2061,2598,2867,2643,3029,2483,1966,2112,1826,2602,2591,2788,2498,2709,2159,2347,2697,2191,2412,2524,2458,2639,1693,1978,2479,2186,2010,2046]),(94737,[2073,2117,3810,2999,3288,3282,2552,3127,2165,1248,1855,1922,1259,1787,2849,2617,2552,2798,2285,2427,2885,1240,1737,2445,836,2842,2205,1797,504,2698,2399,2243,2391,3104,2972,3175,3494,2596,2145,2017]),(105691,[3646,2711,2592,2085,2614,2529,3249,3364,2143,3252,2203,766,2354,2303,2495,3604,2025,2514,3729,2516,3738,3064,3776,3209,2466,1934,2746,1603,2454,2711,3708,2943,2321,1443,2105,2911,2572,1988,1512,3793]),(93594,[2553,3675,2248,1560,1590,3301,1991,1607,1711,1183,2348,2558,2131,2110,3092,3150,1960,2204,2699,2357,1492,2100,3982,2877,1659,2964,2931,3075,1951,2160,1845,1283,2372,3051,2948,2244,652,2065,2808,3107]),(91590,[2597,1989,2840,2945,3533,1555,3042,2018,2239,2542,2335,2423,3674,2264,2345,2736,1205,2995,1500,2641,1696,1845,1308,2699,1139,2240,2348,1657,3862,2853,1943,1355,2618,767,2602,1703,1708,2940,2307,2582]),(92306,[2986,2321,2747,2444,887,974,2159,2552,3183,2390,1415,2874,3252,2499,2710,922,2745,1572,3450,1249,2769,2489,1447,2854,2538,2924,2028,1035,2040,3497,2328,2276,1990,3049,3109,1488,1920,2150,2085,2959]),(99855,[2731,3060,1271,3038,1754,901,2076,2801,1825,2017,2655,2496,1507,3492,1577,2610,3152,1637,2705,2797,2227,2043,2055,2362,2136,1724,3260,2937,3660,3143,2409,3041,2644,2079,3089,4223,2379,3434,3447,1461])]
private def n1_8 : LNR := [(94693,[1826,2345,2070,2736,2586,2321,2360,2319,1894,2138,2503,2582,2185,2150,2359,2530,2390,2387,2647,2214,2436,2366,2435,2520,2288,2941,1764,2230,3180,2507,2215,2981,2365,2928,2412,1857,1948,2382,2402,1994]),(96845,[1378,2191,2540,3565,2571,1831,2072,501,1775,3104,3583,2033,2896,2791,3581,1612,2532,2173,3811,2977,3105,1939,2195,2109,2051,1051,2194,3710,1634,2668,1545,2036,3308,2044,2556,2068,3122,3397,1806,2790]),(98713,[1385,1760,2067,1558,3675,3000,2945,2121,3651,1845,1250,2682,3464,3062,1296,1857,2662,1533,1959,2545,3083,2917,3173,2589,2501,2894,3869,3082,3037,2101,2703,2530,2169,2000,3385,2035,2891,1882,1607,1948]),(86574,[2069,732,448,2697,1228,2725,2197,2655,2861,2085,3338,3300,1300,2717,1519,2137,1895,3522,1871,2338,1797,2784,1553,1414,3075,1926,3057,1071,1744,861,1727,2643,2334,2644,2538,2389,2529,2228,1573,3053]),(95201,[1950,1395,4123,2275,2147,3479,2181,3740,2143,1898,2246,1866,2394,1736,2488,3134,2678,3086,1947,1982,3220,1031,1582,1758,1397,2747,2698,2120,1864,2978,1107,2345,2747,2663,2779,2768,3986,2060,2867,1596]),(97605,[3636,3058,2203,2324,2723,2393,2811,3365,1190,2523,2351,1118,2271,3354,2247,3051,2564,2673,3165,1376,4057,2440,2654,2267,3654,3055,3178,1716,2512,2101,2450,2547,1523,1125,1281,2200,2050,2310,1211,2878])]
private def n1_9 : LNR := [(92672,[2320,2920,1959,2041,2986,1948,2574,1950,2711,2296,2185,2459,1830,1633,2777,2396,2919,2008,2123,2196,2140,2182,2119,2288,2273,2026,2693,2190,2260,2422,2646,2682,2192,2358,2404,2057,2243,2286,2455,2525]),(98620,[1294,2925,2124,2235,3674,2760,3588,3007,3002,2136,2309,3191,3053,3202,523,1191,2126,1370,2430,2693,2681,2204,3052,2152,2060,3205,2889,3399,3241,2069,2718,1874,2260,3084,2730,1852,2574,1791,1609,2343]),(99828,[1625,2935,2109,1832,1691,3584,2163,2103,2149,916,3432,3255,2802,2281,3548,3716,2039,2631,2659,2544,2322,3062,2407,3200,2332,3149,3254,3162,1815,3112,2177,1532,2541,2823,2817,2738,648,1485,2649,2589]),(91379,[3029,907,1886,2433,1420,1760,2744,1604,3097,1981,3971,2751,1171,2858,1526,2508,1744,3258,2135,3065,2323,2925,1990,1221,2505,3227,2933,2140,1065,1211,2438,3322,2597,1988,3325,1397,2635,2001,1777,2511]),(95380,[2247,1662,2719,2470,3212,3468,2176,2787,1384,990,1309,2181,1701,1967,1919,3024,3149,3109,2803,2796,2928,1515,1307,2099,1727,3095,1874,1410,1871,2982,1459,2319,2912,3282,2998,2496,4188,2665,2673,2507])]
private def n1_10 : LNR := [(95201,[2093,2588,2053,2624,2980,2137,2532,2228,1966,2448,2688,2190,2120,1909,3011,2422,2888,2052,2227,2181,2066,2258,2094,2321,2774,2912,2776,2066,2602,2442,2148,2797,2700,2563,2239,2005,2289,2583,2096,2133]),(101417,[3462,2521,2782,2109,2700,3315,3661,3253,731,2962,2402,2261,1569,2762,2334,2855,2388,2760,3362,2461,4351,3146,2795,2925,3737,1482,2545,1524,2188,2650,2671,2689,1337,1748,1931,2372,2012,2108,1570,2986]),(93961,[2544,2469,1733,1098,1717,3071,1930,2924,2312,3095,2946,1245,2984,1767,2297,1517,1475,2292,794,2701,2418,2694,2046,3668,2400,2391,1670,3321,1551,2731,2717,3304,1212,3483,1918,2813,2646,4334,1770,1963]),(95967,[2740,3322,2864,899,1379,2993,2305,2364,1804,1564,3499,3339,2444,2052,3176,4009,2653,1927,2678,2701,1577,3096,3033,2191,1988,3174,2898,2831,1326,2132,1539,771,2334,2027,2770,2433,1655,2090,2825,2565])]
private def n1_11 : LNR := [(93184,[2343,2459,2898,2530,2177,2208,2381,2267,2259,2288,2307,2578,1875,1978,2664,3007,2863,2012,1823,1877,1735,2103,2734,2410,2321,2073,2362,2380,2419,2101,2863,2209,2085,2570,2140,2113,2620,2488,1998,2666]),(99502,[1654,2524,2712,3103,2069,2594,1513,646,2652,2537,2635,1678,2447,3630,3306,1865,1780,2772,3109,2807,3551,2323,2689,2200,2515,1156,2190,3478,2694,1968,2520,1927,3257,2816,1679,1374,3211,3155,3128,3638]),(96518,[1867,2507,2716,1507,3241,2522,2522,2355,3515,2174,1918,2090,3475,2693,681,1622,3080,1740,1815,3589,2752,2610,3093,2688,1816,2521,3487,3248,3355,1127,2137,1752,1818,3508,3193,2441,2721,1541,927,2154])]
private def n1_12 : LNR := [(91924,[2202,2113,2210,2454,2807,2022,2082,2330,2036,2188,2710,2406,2263,2568,2257,2424,2849,2391,2033,2006,1914,2274,2564,2339,1950,2034,1678,2291,2674,2296,2411,2659,1732,2751,2171,2432,2520,1678,2369,2836]),(95605,[1388,2785,2366,3512,2002,3307,1107,1232,2253,3569,3006,1391,2885,3413,3809,1835,2670,2238,3507,2807,2605,1846,2538,1515,1948,1550,2366,2812,2549,1939,1803,2095,2682,2061,1848,1668,2762,3354,1859,2723])]
private def n1_13 : LNR := [(91384,[2366,2361,2057,2039,3008,2068,2269,2056,2165,2375,2546,1895,1687,2242,2842,2227,2090,2047,2180,2008,1907,2907,2157,2085,2586,2325,1906,2361,2842,2248,2188,2447,2279,2739,2488,2341,2397,1812,2392,2449])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 40 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2371 224865640 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2371 224865640 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2371 224865640 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,4,5,6,7,8,10,11,13,15,16,17]
private def cSh2 : List (List Nat) := [[11,0,1,0,2,3,4,5,7,8,10,7,11,10],[0,11,0,1,6,2,3,4,11,7,9,8,7,11],[1,0,11,1,5,6,2,3,10,11,8,9,8,7],[0,1,1,11,3,4,5,6,8,9,11,11,10,9],[2,6,5,3,11,0,1,1,2,3,5,7,8,9],[3,2,6,4,0,11,0,1,6,2,4,11,7,8],[4,3,2,5,1,0,11,0,5,6,3,10,11,7],[5,4,3,6,1,1,0,11,4,5,2,9,10,11],[7,11,10,8,2,6,5,4,11,0,1,2,3,4],[8,7,11,9,3,2,6,5,0,11,1,6,2,3],[10,9,8,11,5,4,3,2,1,1,11,4,5,6],[7,8,9,11,7,11,10,9,2,6,4,11,0,1],[11,7,8,10,8,7,11,10,3,2,5,0,11,0],[10,11,7,9,9,8,7,11,4,3,6,1,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,10,20000),(2,8,10,20000),(4,9,12,20000),(4,9,12,20000),(5,6,10,20000),(5,6,10,20000),(5,6,10,20000),(6,7,8,20000),(6,8,13,20000),(6,10,11,20000),(6,8,13,20000),(6,10,11,20000),(6,7,8,20000),(5,6,10,20000),(6,7,8,20000),(7,10,12,20000),(7,10,12,20000),(6,7,8,20000),(6,8,13,20000),(6,8,13,20000),(4,9,12,20000),(4,9,12,20000),(2,8,10,20000),(2,8,10,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(6,10,11,20000)],[(7,10,11,20000),(7,10,11,20000),(4,9,11,20000),(4,9,11,20000),(4,9,11,20000),(4,9,11,20000),(2,10,11,20000),(2,10,11,20000),(7,10,11,20000),(2,10,11,20000),(2,10,11,20000),(7,10,11,20000)],[(6,8,11,20000),(6,8,11,20000),(7,8,12,20000),(7,8,12,20000),(4,10,12,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,11,13,20000),(4,11,13,20000),(4,10,12,20000),(5,10,13,20000),(3,8,12,20000),(3,8,12,20000),(5,10,13,20000),(4,10,12,20000),(4,11,13,20000),(4,11,13,20000),(6,8,11,20000),(7,8,12,20000),(3,8,12,20000),(3,8,12,20000),(6,8,11,20000),(7,8,12,20000)],[(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,7,9,20000),(6,10,12,20000),(6,10,12,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(77212,[2294,2633,2326,2347,2213,2153,2212,2594,2058,2928,2192,2694,1887,2595,1723,1978,1963,2825,2594,2462,2474,2710,2907,2676,3216,2763,2397,1855,2369,2504,2478,2192]),(74692,[2999,2700,2621,1684,3381,1408,3157,1199,2041,2200,1876,3032,3171,2265,1862,1955,4163,1855,2642,2631,1046,2948,1706,1548,3452,1209,2260,2420,1844,2138,2381,2898]),(83637,[3163,3127,4218,2359,2633,4003,2476,2114,2397,3268,3340,1440,1990,2733,2744,2333,2447,2735,2909,2213,1214,1979,3470,2900,2323,3197,1272,3458,1222,3398,1314,3248]),(74660,[3419,2789,2096,2254,3262,1215,3364,773,1613,1575,1704,2597,2596,2345,1783,2474,3843,1770,3002,3042,1765,2688,2369,1211,2934,1511,2045,2603,1367,2668,3319,2664]),(80764,[2964,2398,2744,3864,2749,164,1341,3113,2020,2084,4035,3020,2930,3172,3284,2266,2219,2673,2918,2943,1940,1062,2395,3594,1501,1902,3136,2288,2509,3147,2969,1420]),(75364,[2827,2821,1735,2092,1533,3260,2621,3069,1247,2928,1400,3116,3057,3398,4235,1586,2018,1852,2083,2026,3259,1394,2254,449,2257,2769,3353,2570,2131,1711,2036,2277]),(87213,[1910,2312,2523,3606,3541,3319,2945,1467,1661,2300,1951,4082,3236,2166,2853,2395,2925,3937,1932,3628,3330,2622,3444,3047,1509,2430,1252,1604,4386,2447,2972,3481]),(81758,[1432,1792,1952,2141,1818,2211,4109,2018,3441,1998,2161,2473,3548,2268,2310,2561,2739,2451,2525,2950,1974,2243,2943,3424,1932,4146,4663,2029,2138,3577,1390,2401]),(76923,[3752,2235,1590,907,1145,2490,2818,3065,2411,1678,2428,1093,1410,1567,2667,3081,2482,3208,3090,3563,2217,2125,2105,3563,2500,2379,2431,3083,3799,735,2005,3301]),(86322,[3386,1485,2655,1993,3401,3764,2740,2575,2912,2347,4437,3157,1490,3005,3138,3137,3124,2082,3110,1878,4504,2775,1851,2931,3665,1876,3031,1210,1815,2505,2430,1913]),(73420,[3143,2415,2682,2973,2034,2267,2091,1220,3657,2261,2634,1596,3032,2496,725,3055,1968,1857,1551,885,3237,950,1585,2236,2196,3983,1508,1901,2733,1637,3528,3384]),(81813,[3093,2879,1635,1861,1167,2296,3129,3731,2859,3185,2207,1627,2415,2758,1949,2983,3198,2651,3508,4198,2563,2103,1301,2827,2504,2042,1783,3263,4359,1637,1739,2363]),(76184,[2010,2539,3162,3329,2088,2957,2700,2531,1107,1500,3051,2150,2996,1747,1561,2452,752,3138,2305,1741,2963,3960,1230,2260,1963,1308,3036,3745,2189,3260,1835,2619]),(74289,[1829,1574,2883,1839,2285,1800,1023,2176,3540,2229,2093,1865,3296,3301,1002,3054,2930,2471,1766,1645,3936,1632,1740,2304,2036,3352,1505,2651,1946,1946,3321,3319])]
private def n2_1 : LNR := [(79241,[2465,2855,2639,2587,2209,2253,2199,2475,2259,2386,2256,2337,2165,2498,2083,2346,2139,2965,2700,2212,2178,2720,2730,2423,3529,3267,2523,1846,2886,2482,2390,2239]),(77012,[3367,2510,3460,2057,2953,1340,3637,1304,1888,2865,2271,2884,3559,2129,2238,2231,3565,2220,2534,3424,1666,2791,2084,1053,3164,1347,2222,1402,1427,1502,3318,2600]),(87102,[3018,3346,3410,2619,2749,3087,1878,2804,1755,4173,3144,2075,2344,2322,2678,1984,3346,2445,2981,2590,2499,2095,3473,2872,2499,3194,1781,3898,1498,3583,1041,3921]),(77526,[2416,1468,1340,2167,3526,2588,3021,3714,3361,3260,1349,2604,3169,1252,3257,1652,1068,1958,2036,1642,1747,2589,3269,3183,3426,2372,1187,3742,2217,2146,3164,1636]),(81865,[3466,2488,2173,3015,2267,24,1614,1710,2711,2048,3518,3200,2557,3352,3924,1784,2107,3631,2411,2343,2221,2092,2359,3764,1896,2014,3048,3321,2812,2919,2988,2088]),(71211,[2782,2290,1930,2149,1788,2514,2123,3407,909,1656,1573,3200,2381,3760,3563,1837,2318,1117,2013,1648,2907,1738,3152,449,1525,2796,2640,2552,2871,2239,963,2421]),(82976,[1701,2585,2730,3420,3069,4209,2906,1837,1522,1978,2082,4100,2905,2219,2702,2072,2628,3191,2244,3301,2634,2272,2690,3494,1366,2688,1038,1266,3577,2160,3295,3095]),(76143,[2527,3898,2417,3250,2576,2592,2839,2953,2134,1377,2932,976,2887,2221,1094,2313,1568,3349,2249,1592,3306,4630,2390,2759,873,1240,2538,2733,1572,2366,2101,1891]),(78747,[2758,2384,1857,944,2249,2321,3291,3631,2475,2355,2885,1664,1568,2493,2153,3566,1499,2817,2735,4773,1933,2047,1735,2743,2483,1898,2221,2698,3661,1237,2085,3588]),(78034,[1998,2703,3590,3022,1824,2761,445,2085,3401,3013,1633,2322,988,1636,3129,2634,2217,706,2114,3880,3090,3500,2598,2037,2040,1650,3346,1953,2775,3173,3138,2633]),(81566,[2223,1437,2003,2720,2609,3580,2757,1609,2228,2472,3353,2722,2242,2333,3745,4138,2329,2590,3421,1300,3759,2393,983,3110,4048,1506,2632,2243,2232,3351,1381,2117]),(78250,[2610,1517,2643,456,1531,2048,2349,3526,2210,1861,3010,1364,2513,3165,2121,3470,2297,2567,3023,4567,2395,2697,2373,3163,2401,2259,2000,3057,3180,940,2422,2515]),(79858,[2613,3485,2335,3695,3264,3028,2416,3167,2158,1782,2795,2009,2522,1583,1116,2238,2078,3292,2897,2086,3098,3658,2047,1883,1378,1882,4105,3391,1931,1378,2396,2152])]
private def n2_2 : LNR := [(78393,[2156,2290,2453,3120,2791,2219,2651,2475,2135,2266,1763,2320,1718,2806,2482,2019,2576,2949,2228,2479,2267,2455,2303,2423,3272,3068,2572,2578,2515,2489,2395,2160]),(84658,[3523,3449,3797,2542,2851,3173,1149,2579,2745,3490,2312,2604,2736,3029,2334,2663,2784,3385,3417,2530,1613,2126,3277,1980,2347,2846,1752,3339,1609,3276,468,2933]),(79045,[2258,2048,1286,2357,1050,1923,3651,1630,3586,2467,2267,2738,3198,1302,2085,2293,2177,2425,2714,3443,2638,2642,2742,2838,1738,4114,4054,1793,1774,4520,1022,2272]),(76380,[2286,1698,1623,2547,2930,1704,2622,4050,3497,3111,1505,3010,3151,1226,2649,2885,1483,1737,2528,1407,2386,2990,3706,2744,2831,2138,365,3246,2252,2192,2693,1188]),(77929,[2440,3062,1355,3479,2966,370,982,2588,2341,2071,4307,2643,2377,3187,3538,2153,1258,2631,3151,2261,1521,1927,2897,3630,1931,2316,2975,1629,2230,1750,2816,3147]),(72514,[2024,2610,1586,1171,1255,2830,2513,2612,1222,2273,1581,3545,2063,3804,3797,2032,2360,1880,1983,1333,3202,1214,3219,843,1725,1830,3046,2961,2351,2233,2175,3241]),(72693,[2596,2007,3020,2679,2039,2648,1624,1662,3646,2105,2578,1488,3383,2671,546,2683,2587,1824,1464,1172,3444,694,856,2161,2432,3861,1433,2174,2676,1781,3594,3165]),(77646,[2483,3023,2660,3112,2779,3434,2424,3057,1546,1647,3024,1336,3313,1908,1617,1706,1713,3750,2086,2446,3048,3469,1846,2489,1205,1434,3518,3475,1334,2096,3144,1524]),(84880,[3075,1474,2189,1698,3751,3514,3210,1970,2895,2403,3201,1729,1482,2163,3772,3513,3243,3096,3718,1142,4237,2430,2264,3041,3386,1692,3451,1341,2551,2268,2389,2592]),(79055,[1216,2358,4076,2253,1542,2552,869,2096,3142,3236,1896,1381,2024,2405,3115,2359,2289,1341,2475,2843,2372,4003,2804,2291,2511,1957,3453,1811,3845,2927,2910,2703]),(86685,[2667,1743,2566,2350,3977,3605,2953,2103,3553,2183,3318,3637,1874,3056,3332,4119,3127,2170,2683,1943,4241,3273,1747,2642,3396,1998,2744,2323,1606,2061,1801,1894]),(78611,[2423,2027,1698,1498,1414,2621,3045,3421,2871,2504,3668,2400,1333,2912,1618,2187,2631,2796,2763,4359,1851,2376,1635,3105,2687,1662,1723,3248,4015,1226,1786,3108])]
private def n2_3 : LNR := [(76761,[2026,2568,2444,2761,2294,2416,2353,2679,2062,2637,2096,2525,2103,2169,2415,1859,2207,2916,2319,3137,2135,2314,2335,2529,3271,3001,2460,1977,2164,1992,2432,2165]),(68154,[1786,3445,1844,1459,442,2566,2710,2814,1530,1661,2543,3383,2367,3408,4100,1945,2318,1548,1452,865,2623,1930,2605,632,1675,2166,2127,2280,2633,1468,1541,2288]),(86935,[1516,2716,2496,3437,3156,3744,2618,2286,1854,2336,2226,3069,3585,2503,2601,2506,3596,3508,2183,2967,3123,2246,4136,3190,1342,2202,1501,1141,4518,2522,3243,2868]),(79608,[1611,1583,1457,2615,1625,2869,4181,2633,3898,1881,2398,2699,2922,2904,2064,2887,2751,1537,1770,3561,2123,2381,2146,3771,1493,3382,3483,1667,1147,4452,1150,2567]),(76174,[3008,854,1478,1605,3800,2390,2390,4468,3628,2663,1731,2855,3284,1029,2739,2467,1151,2318,2453,1381,1265,2966,3243,2195,2580,2264,1464,2439,2339,2939,2855,1933]),(82079,[2609,966,3068,2584,3504,2956,2682,1811,3034,3190,3363,3060,362,2185,3408,3628,3096,2875,2794,1616,4627,2998,2233,2526,3399,2025,2478,1613,1932,1712,1577,2168]),(78174,[2289,2610,3234,2328,2206,2948,1130,1100,3552,3086,1602,1007,1641,3281,3299,1909,1946,957,2488,3050,2212,3967,2782,2025,2112,2138,3442,1993,3135,2558,3717,2430]),(77570,[2176,3279,3531,3215,3904,2966,3293,2827,2688,1602,1969,1882,2532,2237,1303,1450,1724,3535,2265,1592,2612,3257,1105,2313,1188,1628,3754,3921,2147,1744,1979,1952]),(80749,[2044,3002,3269,3165,1937,3147,3235,3049,2146,1947,3285,2247,2560,1613,898,2040,1768,3503,1873,1988,2731,3800,2565,2925,1972,974,3825,4007,1892,2054,2742,2546]),(79355,[3291,2126,2953,2866,925,2477,1684,2265,4187,2817,1894,2931,3322,2283,1077,2716,2872,2484,2947,1849,3698,995,1107,1587,2564,3764,1780,2589,2635,2276,3749,2645]),(76872,[1568,2366,2712,2816,2412,3225,1399,1566,2124,3022,1573,928,1890,2384,3613,2910,1412,783,2770,3172,2073,3273,1763,2146,2350,1848,2813,2856,3544,3666,3537,2358])]
private def n2_4 : LNR := [(83449,[2617,3082,2461,1924,2607,2077,2260,2830,2727,2982,2527,3204,2338,2863,2161,2972,2702,2448,2447,2330,2505,3291,2180,2372,2684,2824,2453,2509,2727,2888,2950,2507]),(70108,[3621,1118,1523,2268,2789,1949,2302,1378,1144,2371,2525,2538,2318,2364,1179,2369,4276,1884,2602,2484,1106,2816,2555,1440,2865,912,2386,2129,1765,2149,2475,2508]),(84111,[2560,3183,3429,2347,2805,3432,2462,2611,1853,3202,3567,1299,1961,2290,3544,2306,3246,3091,3008,2538,1576,2218,3147,2122,1868,3998,1216,3494,1058,3338,2350,2992]),(85197,[3198,2761,3390,2594,3009,3377,1902,2020,1583,3643,3135,1718,2639,2389,3767,2951,2981,3174,2340,3114,1721,2412,2818,2209,2161,4128,1883,3855,900,2637,1981,2807]),(80120,[2686,2682,2630,3601,2789,387,1985,2238,2362,2394,3316,3062,1973,3934,3013,2254,925,3011,3023,2650,1913,937,2968,3494,2094,1718,3064,2406,2109,2906,3262,2334]),(71420,[1585,2886,2188,2262,1205,2734,2575,2180,721,2236,1236,3008,2945,2666,3924,2640,1986,1581,3045,1363,3209,2151,616,1064,2414,1817,2318,3250,2842,3186,1167,2420]),(81278,[1801,2059,1924,2349,1665,2968,3198,1408,3842,1909,2312,3066,3428,3086,2046,3047,2529,2563,2962,2846,1641,2715,3475,2995,2544,3890,3967,1720,2086,3082,627,1528]),(77238,[2289,1838,1770,1015,2157,2334,3161,3642,2714,1923,3151,1345,1628,2782,1704,3316,1878,2782,3252,4630,2029,2269,2157,2445,2182,1925,1579,2873,4017,981,1945,3525]),(87607,[3013,1651,2790,3087,3585,3274,3698,3443,2900,2352,3372,1987,1651,2866,3696,3428,3090,2273,3060,1701,4020,2317,1590,3116,3957,2029,3184,913,1894,2225,2345,3100]),(78209,[1944,2645,3475,2381,2738,3482,1357,1470,3389,3053,1792,753,1753,2858,2900,1445,1854,1093,1946,3073,2264,2812,2769,1679,2617,1847,3911,2158,3831,3088,3486,2346])]
private def n2_5 : LNR := [(79482,[2567,3097,2487,2007,2803,2279,2507,2641,1761,2231,2820,2729,2067,2434,2137,2614,2300,2407,1794,2344,2595,2779,2374,2502,2987,3265,2319,2173,2537,2948,2747,2230]),(73887,[3172,2126,2924,2494,2230,1324,3934,827,1373,3955,2517,2659,2981,2287,1207,2925,3674,1844,2553,2308,1071,2607,2409,1688,2521,1354,2295,1579,1802,1721,2854,2672]),(86839,[3053,2705,4153,3113,2050,3427,2056,2610,2188,3371,2961,1779,2124,2492,3296,2911,2990,2664,2906,2613,1457,2205,3575,2517,2719,3821,1459,3810,1331,2939,1756,3788]),(76318,[1906,2041,1427,2153,3673,2680,3095,2668,2832,3625,1317,2354,2725,1103,3188,2625,1137,1339,3120,1840,1650,2544,2528,2896,2520,2207,1328,3497,2451,2853,3605,1391]),(77940,[2700,2989,2638,3174,2756,288,1632,2423,2450,1875,3401,2674,2528,2517,3714,2723,2264,3451,2214,1444,1032,837,2277,3956,2096,1718,3361,2534,3186,2458,2194,2436]),(84726,[1738,1796,2475,3378,2636,3700,3202,2715,2385,2045,2155,4129,2492,2710,2561,1719,3220,3922,2161,3136,2043,2637,2846,2892,1765,2291,1127,1316,4214,2649,3164,3507]),(80357,[2495,2271,3100,4331,2773,2748,3153,3368,1499,1288,2831,1557,2842,1352,1630,1659,1893,2562,2561,2279,3641,3752,2184,1864,1611,2023,3732,3931,1958,2274,2796,2399]),(78505,[2338,3189,1856,540,2158,2330,3156,2733,2639,2606,3323,1418,2027,2147,1919,2831,2281,2497,2866,4335,2884,2022,2226,3304,2089,1968,2370,3372,3723,777,1891,2690]),(82490,[2858,1367,2583,2416,3326,3111,2687,1942,3419,3114,2992,2638,1021,2181,3586,2913,2925,2774,2943,1438,4534,3251,1895,3138,3222,2025,2763,1103,2152,2166,1446,2561])]
private def n2_6 : LNR := [(82464,[2795,3042,2394,2312,2676,2207,2428,2766,2779,2435,2116,2648,1924,2730,2388,3621,2785,2893,2107,2042,2270,2562,2513,2412,2672,2594,2769,2598,2914,2900,2736,2436]),(74307,[3655,2307,2338,2497,2597,1900,3521,919,1878,2279,2193,1490,3019,2653,1877,2638,3952,1431,3437,2340,1430,3229,3058,1303,2344,1084,2274,1395,2167,2052,3143,1907]),(80316,[828,1840,2230,1903,1376,1785,2967,1654,3559,2479,1213,2106,3721,2928,2619,2413,2797,2809,2886,2822,2445,2986,2450,3392,2369,3806,4358,2332,1806,3277,1339,2821]),(77983,[2290,1800,1258,2052,2841,3002,2261,3701,3804,2376,1903,3055,3702,601,3054,2276,1340,2151,3090,1576,1418,2721,3588,2612,3350,2177,1371,3028,2198,2508,3458,1421]),(75444,[3305,3087,2050,1976,717,2933,2561,3413,1825,2778,1274,3656,3073,3827,3950,1732,2202,2251,2427,2034,3487,1445,1344,637,1909,2123,2310,2307,2150,2296,2269,2096]),(74177,[2529,1827,3646,2514,2585,2399,1611,1627,3866,2281,2861,2082,3252,2603,491,2490,2124,1791,1653,1135,3332,746,1497,2347,2610,3825,1657,2604,2556,1737,2895,3004]),(80754,[2646,2351,3369,3880,3021,2778,3390,3157,2189,1874,2397,2437,2362,2047,905,1348,1684,3402,2364,1809,2814,3693,1525,2189,1568,1899,3912,4400,2641,1930,2345,2428]),(79195,[3416,2188,2116,600,1268,2080,2533,3186,2211,1978,3448,1731,1897,1439,2009,2508,3050,2337,3251,4102,3020,2267,2132,3563,2495,2436,2458,3400,4125,1443,2013,2495])]
private def n2_7 : LNR := [(81928,[2330,3073,2239,2564,2500,2426,2589,2883,2166,3160,2863,2806,2109,2762,2002,2713,2749,2596,2324,2089,2308,2863,2277,2137,2911,2953,2551,2240,3153,2980,2502,2110]),(89049,[1956,3004,2333,3149,3327,4014,2875,1692,2652,1183,1823,3896,3680,2907,2880,2520,3540,3835,2294,3329,2929,2555,3315,3148,2408,2388,1319,2141,3652,2579,3090,2636]),(75148,[1341,1889,1487,2739,1066,2093,3849,2479,3672,2272,1919,2588,2092,2834,1969,2058,3039,2162,1980,2966,2012,2832,2518,3561,1314,3282,3073,1812,756,3614,1686,2194]),(77178,[2624,2423,2311,3165,2142,913,1452,2196,1398,2634,3722,2574,3448,2555,3255,2589,1440,2718,2632,2087,2070,1408,1549,4230,2396,727,2736,2517,2776,3748,2443,2300]),(77020,[1989,3107,3461,2622,2458,2847,0,1998,4022,2626,1791,2261,1250,1595,2895,2777,2456,888,2137,3991,2506,2835,2404,1711,2103,1846,3249,2341,2995,3121,2944,1794]),(72895,[2452,2319,2502,2625,2052,2187,1505,1704,3468,2141,2545,1410,3148,2338,806,2926,2386,2293,1640,1200,3546,938,1380,2339,2345,3760,1449,2030,2593,1900,3432,3536]),(82025,[2452,3011,2919,3661,2647,2643,2667,2510,2058,1419,2972,2847,2941,1951,1102,2467,1018,2578,2583,2089,2942,4510,2521,2254,2142,2024,4063,4229,2135,1394,2407,2869])]
private def n2_8 : LNR := [(82026,[2696,3092,2563,2085,2176,2342,2377,2980,2193,2948,2848,2926,2625,2440,2261,3113,2753,2072,1784,2735,2646,2598,2619,2871,2694,2809,2677,2329,2589,2759,2615,1811]),(78056,[3521,1755,3264,2249,3332,948,3186,1666,1722,2376,2381,2935,3484,2422,1546,2976,3310,1521,2750,2721,1182,3426,2553,891,3338,1385,2736,1810,2111,2250,2686,3623]),(82228,[3117,2241,3571,2561,2482,3344,2226,2076,2449,3514,3896,2040,1922,1649,2923,2336,3121,3366,2684,2514,1265,2061,2749,1301,1931,3878,1481,3878,1758,3618,1658,2618]),(80859,[2252,3299,1495,3560,3145,401,1552,2152,2295,3108,4406,2882,2512,3067,3231,1468,1996,2557,3929,2087,2200,1095,2516,3587,1955,2060,3316,2124,2483,2430,3143,2556]),(72720,[2169,3074,2267,1196,1602,3419,1975,2929,1391,2417,1277,3456,2431,3735,3215,1457,2627,1737,2286,1103,2822,1208,3269,1426,2128,1562,3203,2975,2423,1881,1069,2991]),(85255,[2101,2201,2752,3529,3179,3601,2579,2436,1431,2143,1760,3571,3518,2260,3036,2508,2782,3866,2151,3050,2783,2598,3619,3132,1392,2436,1185,936,4326,2196,3149,3049])]
private def n2_9 : LNR := [(82583,[2267,2751,2475,2918,2560,2697,2686,3078,2134,2578,2318,2128,2767,2953,2347,2388,3002,2438,1974,2682,2365,2149,2482,2425,3415,3032,2647,2380,2967,2668,2827,2085]),(84668,[2955,2365,3212,2407,2879,3088,1514,2599,2456,3924,3296,1511,2312,2831,2495,2442,2988,3327,2976,3154,2043,2473,3316,1760,2108,3201,1332,3878,1527,3970,1111,3218]),(77308,[1916,2706,1932,1426,4144,1947,3219,3361,3187,2866,1553,2699,2837,1664,3062,1733,1206,1413,2486,1503,1967,3198,3332,3148,3022,2571,859,3381,2227,2183,2740,1820]),(82056,[2863,2772,2170,3776,3185,577,1607,2130,2431,2494,3907,3143,2756,3649,3200,2557,1845,2865,3445,2362,1843,751,2771,3695,1835,1883,3091,2659,2756,2457,2846,1735]),(68539,[1890,2765,1913,1881,1127,2599,2735,2968,1542,1816,2252,3447,1836,3161,4045,2208,2179,2039,1834,1455,2614,1425,2380,97,1478,2368,2255,2516,2487,1798,1587,1842])]
private def n2_10 : LNR := [(82996,[2240,3068,2330,2380,2657,2541,2187,3045,2409,2586,2958,2471,2874,2663,2728,2293,3118,2351,1777,2367,2418,3021,2279,2776,3190,3035,2725,2523,2394,2318,2878,2396]),(85325,[1562,3488,2878,3081,3036,3679,2773,1712,1660,1812,2177,4694,2987,2353,2515,3168,2803,3363,2709,3468,2330,2548,3266,3297,1507,2474,1039,1367,3284,1822,3170,3303]),(77867,[1821,2026,1148,2115,1686,2188,3768,2216,3135,1760,1500,2717,2728,2461,2071,2602,2482,2156,2484,3134,1923,2483,2344,3511,1419,4241,3999,2008,801,4110,1866,2964]),(80516,[2202,1767,2208,2603,2822,2303,3819,4027,3347,3298,1334,2509,2718,1584,2683,2853,1976,1451,2425,1772,2353,2097,4268,3150,2957,1853,1198,3962,2106,2356,3167,1348])]
private def n2_11 : LNR := [(79291,[2547,2283,2291,2470,2639,2528,2437,3021,1967,2697,1886,2351,1848,2611,2404,2199,2500,2984,1838,2682,2613,2086,2286,2692,3109,2623,2680,2083,2267,2797,3173,2699]),(71794,[4252,2168,2696,2564,2088,1693,3291,475,1501,2645,1897,2045,3194,2442,2313,1248,3273,1625,2258,2813,1561,3420,1982,2267,3284,1873,2259,1530,1767,1557,2170,1643]),(85691,[3832,2806,3253,1943,2725,3389,1393,2064,2747,3324,3189,1990,3074,1968,3548,2136,2564,3980,2401,3232,1909,2516,3158,1702,2693,3603,1789,3509,1225,3610,1276,3143])]
private def n2_12 : LNR := [(80564,[2501,2758,2276,2281,2617,2079,2548,2551,2288,2125,2516,2423,2018,2676,2133,2226,2514,2922,2138,2715,2999,2528,3120,1971,3258,2683,2470,2414,2779,3227,2773,2037]),(69795,[2931,2078,2434,2139,2977,1056,2787,1043,1660,2752,2191,2584,3381,1382,1705,2199,4164,2000,2704,2592,1128,3030,1849,1229,2973,1471,2006,1465,2148,1906,1768,2063])]
private def n2_13 : LNR := [(80000,[1993,3403,2574,2507,2110,2281,2368,2783,2381,2052,2201,2578,1964,2321,2214,2620,2575,2793,2625,2417,2377,2550,2593,2576,3533,2838,2408,2029,2330,2841,2665,2500])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2479 196654112 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2479 196654112 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2479 196654112 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,3,4,5,6,7,8,10,11,12,15,16,17]
private def cSh3 : List (List Nat) := [[11,0,1,0,2,3,4,5,7,8,9,7,11,10],[0,11,1,1,6,2,3,4,11,7,8,8,7,11],[1,1,11,0,4,5,6,2,9,10,11,10,9,8],[0,1,0,11,3,4,5,6,8,9,10,11,10,9],[2,6,4,3,11,0,1,1,2,3,4,7,8,9],[3,2,5,4,0,11,0,1,6,2,3,11,7,8],[4,3,6,5,1,0,11,0,5,6,2,10,11,7],[5,4,2,6,1,1,0,11,4,5,6,9,10,11],[7,11,9,8,2,6,5,4,11,0,1,2,3,4],[8,7,10,9,3,2,6,5,0,11,0,6,2,3],[9,8,11,10,4,3,2,6,1,0,11,5,6,2],[7,8,10,11,7,11,10,9,2,6,5,11,0,1],[11,7,9,10,8,7,11,10,3,2,6,0,11,0],[10,11,8,9,9,8,7,11,4,3,2,1,0,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(2,5,7,20000),(2,11,13,20000),(2,11,13,20000),(2,5,7,20000),(6,7,8,20000),(6,8,13,20000),(6,8,13,20000),(6,7,8,20000),(2,5,7,20000),(2,5,7,20000),(6,7,8,20000),(7,10,11,20000),(7,10,11,20000),(6,7,8,20000),(6,8,13,20000),(6,11,13,20000),(6,11,13,20000),(6,8,13,20000),(2,9,13,20000),(2,9,13,20000),(7,10,11,20000),(7,10,11,20000),(2,11,13,20000),(2,11,13,20000),(6,11,13,20000),(2,9,13,20000),(6,11,13,20000),(2,9,13,20000)],[(3,4,6,20000),(3,4,6,20000),(3,4,6,20000),(3,4,6,20000),(6,8,12,20000),(6,8,12,20000),(7,8,13,20000),(7,8,13,20000),(4,9,11,20000),(4,10,12,20000),(4,9,11,20000),(4,10,12,20000),(4,9,11,20000),(4,9,11,20000),(4,10,12,20000),(4,10,12,20000),(6,8,12,20000),(7,8,13,20000),(7,8,13,20000),(6,8,12,20000)],[(7,9,12,20000),(7,9,12,20000),(4,8,13,20000),(4,8,13,20000),(5,10,11,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,12,20000),(7,9,12,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[(4,5,10,20000),(4,9,13,20000),(4,9,13,20000),(4,5,10,20000),(4,5,10,20000),(5,8,13,20000),(5,8,13,20000),(4,5,10,20000),(6,10,11,20000),(6,10,11,20000),(7,9,11,20000),(7,9,11,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(7,9,11,20000),(7,9,11,20000),(4,9,13,20000),(6,10,11,20000),(6,10,11,20000)],[(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(71207,[3184,2914,2876,3166,2717,3428,3486,2317,2395,3513,2347,2905,2723,2033,2147,2562,2793,2531,2690,3088,2646,2451,2528,2539,2772,2456]),(61631,[3609,1973,1758,1119,1773,2022,1599,2119,2673,2044,3121,2469,3161,2718,1246,3229,4301,2414,1802,3225,2129,1822,1723,1846,2458,3278]),(77006,[3819,3404,3864,2199,2499,2569,2721,1751,3682,2044,3486,4128,3414,3818,3406,1928,2110,3448,1676,3496,3488,2731,2141,3587,4161,1436]),(62519,[3601,2020,1371,1127,1863,1463,2290,1198,3622,2638,3786,2337,3103,2614,1737,3169,3479,2441,2563,3052,2011,1636,1921,1755,2400,3322]),(65707,[784,4186,4480,1038,1800,3081,2151,3064,1873,2779,2945,2248,2631,1579,3455,2310,2627,2764,2258,2256,1708,2134,3450,2063,3389,2654]),(72426,[1935,2433,2090,1649,3225,3831,3474,3656,3157,1987,3087,2570,3349,2982,1575,2057,1057,2056,3750,3566,3035,4481,2302,2624,2937,3561]),(70386,[3562,3175,1679,3609,3375,3168,1450,3409,3582,3341,4194,1803,1501,2293,4327,659,2980,1487,2584,2704,2834,2626,2591,1989,2550,2914]),(70931,[1509,1966,2281,3325,3323,3071,1836,2295,2477,2713,2683,3587,3615,1421,4536,3696,2457,3967,3281,3299,3121,2841,721,2752,1334,2824]),(73648,[2867,2046,2825,3579,2642,2123,3176,2600,1459,2200,1787,2934,4348,3647,4012,2322,2795,1494,3424,2648,2858,1967,3738,2324,3867,3966]),(75078,[2538,3040,2289,1608,3827,2399,2296,1760,3009,3486,1811,2991,3045,2452,2529,2507,4043,3362,2411,2737,3448,3821,4979,4082,1892,2716]),(68656,[1743,3776,2122,3533,4134,1755,2867,2172,1607,2791,3010,2209,1632,3744,1799,3290,2367,2583,2845,1577,2322,1950,1308,4620,3792,3108]),(72116,[2458,972,3739,3422,2449,2120,2862,3028,1880,2860,1654,3088,4492,4146,3361,1928,2809,1101,3035,2908,2776,1760,3430,2911,2993,3934]),(79383,[2685,2821,3542,3103,2587,3876,3731,2588,2645,3277,3977,2286,2597,4903,2893,4088,3656,3552,2794,1875,3430,3438,3016,1530,1601,2892]),(66018,[1946,1842,1917,3773,1172,1852,2408,2973,3588,3002,1235,3498,836,2726,2713,4687,1685,1854,1829,2871,2575,3600,3402,2240,3586,2208])]
private def n3_1 : LNR := [(69509,[2829,3093,2974,3191,2736,2898,2598,2496,2215,3269,2323,3088,3036,2311,1876,2365,2494,2475,3379,2724,3035,2674,2519,2045,2495,2371]),(71898,[3779,3241,3252,2265,1793,2148,2693,1026,2761,1666,3701,3858,2035,3634,3556,1643,1874,3799,2517,3780,4255,2305,2445,3303,3097,1472]),(75131,[2865,3473,3529,2470,1554,2205,2639,2711,4284,2030,2503,3627,2517,3854,3153,1772,2830,3574,2841,4116,4548,2127,1667,3681,3266,1295]),(67208,[3743,1000,3147,2540,2741,1850,2950,3779,2132,2977,2360,941,2724,2948,2965,2510,1886,4728,3325,2077,1673,3088,3116,2428,2455,1125]),(69579,[1281,3875,3997,1310,1509,3291,3487,3068,2301,2900,3634,2553,2007,1427,3514,2549,3164,2441,3095,1797,1626,2855,3198,2267,3908,2525]),(72933,[2571,2735,1577,1370,3151,3162,3940,4049,2815,2796,3195,2980,2827,2755,1960,1691,672,3118,2393,3368,3316,3721,2490,2470,2946,4865]),(68875,[3168,2634,1977,3065,4286,4522,1113,3942,3357,2725,3147,1722,1414,2773,3756,1167,2928,1414,2270,2765,2962,2314,2865,2434,2359,1796]),(82382,[3030,3063,3885,3667,2970,4059,3633,2266,3577,3129,4387,2041,3295,3966,2696,4582,3323,3123,2615,1753,3843,2813,3156,1825,2188,3497]),(68302,[1768,1051,2338,3211,2249,2585,3833,2312,1729,1762,1875,2736,3975,3730,3976,1792,3010,1422,3184,2351,3179,1695,3498,2556,3039,3446]),(76122,[2445,2930,2165,1814,3303,2677,2103,1799,2488,3987,1727,2687,2791,2238,2447,2607,4319,3870,2767,2548,3972,3397,4682,4707,2691,2961]),(77582,[1786,3063,1964,2147,3255,2246,2430,2164,3235,3529,3023,2898,3775,2389,2469,2412,4097,2840,3287,3237,3003,4688,4925,4278,2061,2381]),(71985,[2469,827,2699,3470,2438,1604,4163,2375,2520,2950,2078,2938,3960,3095,4273,2094,3416,919,3114,2121,3291,2346,2630,2547,3932,3716]),(81943,[2638,3372,3926,4378,2614,3738,2761,2615,3745,2811,3310,1623,2692,4129,2332,3700,4131,4018,2826,2405,3458,3076,2880,1823,2410,4532])]
private def n3_2 : LNR := [(70066,[2721,2436,3250,3478,3308,3140,3061,2200,2628,2424,2665,2935,2545,2125,2028,2335,2762,2570,2643,3194,2247,2589,3126,2360,2743,2553]),(68113,[4476,2503,1505,1794,2117,2131,1393,2003,3061,1839,4047,3225,3123,3029,1420,3473,3985,2535,3635,2396,1657,2542,2624,1694,2683,3223]),(69785,[3715,2731,2111,3399,3542,3257,1101,3400,3323,2945,3544,956,1872,2432,4105,1102,3344,1260,2270,2637,3298,3208,2384,2409,2701,2739]),(71798,[1926,2049,2660,3807,2834,2766,2008,2714,2380,2231,2529,3992,3411,1315,4441,3524,3348,3617,3035,2999,2601,3343,368,2816,1597,3487]),(70114,[4531,1317,3469,3128,2324,1548,3240,4068,2673,3043,2464,1172,3233,2315,2926,2425,1813,3885,3400,2073,1998,2497,3348,4013,1555,1656]),(65197,[1052,3941,3843,878,1805,3439,2897,2533,2992,2568,2992,2102,3194,1195,3341,2498,1802,2393,3061,1271,1686,2243,3026,2373,3367,2705]),(69820,[1486,4626,1960,3788,4034,1332,2941,2998,2135,2421,3043,2189,2397,3449,1877,3279,2537,2501,2847,2474,2394,1630,1979,4372,2539,2592]),(66271,[1812,2309,1886,3599,1398,2526,1721,3004,3883,2733,1367,2976,1835,3132,2643,4717,1463,1908,1624,3157,2425,3529,3672,2492,2849,1611]),(81005,[2670,2607,4083,3217,3022,3862,3473,2889,2519,3263,4448,1982,2205,4428,2875,4390,3484,3695,2176,2293,3905,2888,3145,1540,2269,3677]),(66861,[2591,2812,2425,3466,1401,1624,1909,2838,3762,2566,979,3030,1422,2255,2216,4521,1463,2379,1898,2587,3297,3352,3467,1889,3525,3187]),(69535,[1797,3919,2432,3338,4215,1835,2684,3424,1961,2763,3439,3533,2536,3290,1782,3551,1975,1673,2455,1930,2757,1317,1894,4550,2086,2399]),(70889,[1932,2901,2672,1558,2871,2464,2131,1446,2150,4927,1609,3337,2878,2944,2176,1826,4396,2508,2005,2305,3227,4335,3961,3623,2039,2668])]
private def n3_3 : LNR := [(70778,[3041,2814,2553,3509,2525,3077,3424,2207,2420,2482,2992,2913,3211,1979,2404,2415,2568,2189,2629,3131,2944,3094,2804,2683,2456,2314]),(72743,[2439,2305,1589,604,3369,3787,3791,4054,3010,3385,2820,3153,3186,2976,1548,2317,662,3134,2951,3260,3422,3695,1746,2551,3394,3595]),(68388,[3528,2682,2829,2683,3821,3721,855,3596,2306,3716,3000,1769,1512,3166,3941,1391,3120,611,2045,2760,3493,3258,1918,2417,1971,2279]),(70945,[1071,2002,2397,3582,3784,2535,1372,2792,2188,2496,3194,4007,3204,1771,4653,3248,2360,4252,3313,3422,2334,3115,1489,1949,1423,2992]),(66374,[3947,1493,2950,2922,2696,1815,3409,4107,1666,1819,2345,2039,2439,2925,2592,1916,2360,5080,2036,1946,1836,2771,3318,2603,1654,1690]),(75045,[2409,2911,2545,2028,4303,2857,2031,2436,3362,3433,1328,3061,3851,1804,1925,2591,4424,3349,2197,1878,3530,3480,4239,3848,2636,2589]),(68321,[1803,3952,2261,3837,4154,1585,2345,2294,1578,2618,3537,1733,2201,3055,1632,3478,2155,2354,2625,1892,2366,1883,2042,4777,3479,2685]),(66652,[3034,3105,1234,3501,1130,2681,1982,2264,3415,2807,938,3359,1510,3324,3190,4069,1307,2565,1076,2771,1824,3368,3599,2774,2920,2905]),(81472,[3206,3568,4241,3212,2737,3528,3351,3474,3130,3679,3951,1940,3592,3398,3021,4828,3372,2821,1871,1897,3705,2543,3118,2018,1836,3435]),(68441,[2285,2677,2442,3471,1655,2095,2069,2270,3184,3739,1944,3460,1219,3281,2878,3835,1235,2050,1920,3253,1716,3477,4393,2380,2605,2908]),(72473,[2211,3952,2556,3239,4192,1410,3447,2875,2360,2292,2802,1074,2509,3757,2057,3663,2663,1825,3506,3478,1476,2745,1982,4719,3434,2249])]
private def n3_4 : LNR := [(73010,[3292,3269,2963,3308,3274,2701,2958,2236,2970,2952,2380,2984,2944,2308,2315,2327,2694,2799,3296,2672,2006,2793,2864,2349,3165,3191]),(64782,[4081,2609,799,1344,1370,3431,1795,2070,2920,1902,3232,2798,3158,2918,1747,3498,3770,2999,2538,2858,1646,1409,2247,2219,2165,3259]),(77237,[3377,3858,3577,2755,1505,2316,2471,2722,3993,1971,2235,3973,2973,4462,3190,1487,3205,3847,2844,3820,3853,2568,1628,3486,3509,1612]),(76601,[3614,3161,4267,2078,3061,2956,2777,2055,3886,1648,2428,3447,2298,3380,3394,2540,2258,3640,2430,4288,3672,1732,2704,3916,3502,1469]),(62261,[1124,3554,4622,1143,1319,2566,3041,2553,2623,1831,2773,2791,1709,2380,2763,1754,3020,1718,3286,1121,1926,2795,2746,2342,2023,2738]),(75210,[1923,2775,1932,1638,3491,2933,3968,4403,2958,1938,3372,2234,2933,3141,1840,2172,1827,2165,3407,4804,2903,4779,2589,2626,2984,3475]),(70924,[3953,2843,1993,3157,3285,3374,1803,3756,3572,3519,3131,1584,1958,2398,4033,1322,3334,954,2269,1926,3452,2917,2156,2816,2693,2726]),(71724,[1946,1142,1971,3360,3134,3109,3609,2979,2012,1736,1833,3316,4384,3595,3913,2282,2697,1648,3412,2477,3659,637,4112,2179,3379,3203]),(75476,[1763,2100,2446,2468,2961,3006,1931,1682,2298,3720,2829,3257,2625,1953,1913,2135,4472,3512,2797,2588,3738,4201,4575,4870,3002,2634]),(65905,[1553,4522,1971,3623,3599,1453,2862,2414,1707,2955,2670,1576,2311,3089,1888,3609,2118,2212,2526,2172,2748,1158,1450,4676,2477,2566])]
private def n3_5 : LNR := [(71837,[3091,2967,3118,3249,2781,3399,2799,2410,2326,3560,2235,2957,2628,2502,2118,2492,2301,3100,3175,2933,2753,2126,2517,2575,2958,2767]),(63259,[3586,1038,2340,872,1970,2689,1271,1660,2967,2058,3493,2700,2272,2994,1304,3665,3461,2347,3020,3399,1979,1367,2370,2574,2776,3087]),(74376,[3631,3351,3630,2528,2538,1612,2350,1719,3305,1583,3428,4341,3004,3535,3327,1413,2409,3368,2371,3635,3669,3015,2431,3082,4185,916]),(68934,[4055,1943,3048,2594,2271,1654,3152,3527,2545,2797,2230,559,2833,2909,3039,2360,2383,4344,3414,2684,1443,3189,2979,3749,1566,1667]),(68763,[1710,4224,3688,1349,1525,3522,3256,2933,3282,2397,3011,2828,2271,1309,3776,2195,3038,2516,3185,1318,1263,2489,2817,2551,3509,2801]),(70469,[2310,2904,2132,1018,3482,2996,3733,3993,3379,1915,2034,2129,2931,2290,1757,2495,990,2780,2303,4266,3652,3464,2209,2385,2715,4207]),(79423,[2341,2704,3452,2961,3668,3131,3688,2587,2849,3189,4150,2507,1645,4592,3031,4166,3396,4359,2510,1832,3475,2979,3445,932,2238,3596]),(75145,[3015,2061,1677,2961,2995,2425,3893,2749,1947,2671,1312,2678,3910,3952,4560,2826,3177,1743,3639,1717,2969,1972,3580,2595,4572,3549]),(77075,[1521,2710,2502,2105,4268,3028,1795,2926,3455,3993,1889,2935,4352,1991,2039,2453,4184,3632,1754,3240,3425,3210,4950,3956,2389,2373])]
private def n3_6 : LNR := [(72187,[3363,3082,2934,2885,3070,3599,2722,2665,2131,2457,2267,3260,2122,2568,2529,2943,2481,2650,3553,2393,2824,2838,2903,2585,2829,2534]),(69133,[4185,1947,2555,1167,2967,1944,1450,2602,2877,2363,3368,2808,3266,2925,1825,4040,4267,2145,3130,3180,940,2060,2398,1646,3744,3334]),(69958,[1431,1233,2864,2475,3557,1886,2824,2034,2781,3051,2583,3449,2596,1045,4503,3973,2898,3088,3768,2947,3608,3517,689,2610,2003,2545]),(66146,[4070,1448,2374,2545,2927,1820,4155,3823,2111,3038,1874,1411,2458,2521,3105,2274,2467,4409,2129,1934,1924,2569,2511,3060,2209,980]),(67291,[1252,4066,4110,1328,1453,3298,2852,3641,3073,2459,3099,2896,3438,1101,2790,2935,2980,1992,2228,1458,1890,2208,2931,2631,2994,2188]),(69364,[2406,2654,1378,4290,1491,2465,2543,3151,3861,3341,1353,3557,1512,2480,2654,4161,1948,2376,966,2986,2117,3210,3841,2501,3289,2833]),(81778,[2555,2861,4197,3714,2894,4095,3181,2662,3079,3781,3591,1252,3164,4240,2584,4585,2960,3683,2029,2236,4084,2785,2784,1831,2980,3971]),(71074,[2201,1265,2606,3460,2223,3243,3757,1709,1865,2403,2236,3149,4314,3541,3947,2028,2449,1488,2932,3088,2775,831,4082,2750,3416,3316])]
private def n3_7 : LNR := [(72680,[3173,3442,2544,3637,2611,3080,2926,2268,2997,2512,2620,3120,2559,2233,2357,2366,2819,2935,3103,2935,2197,2724,3097,2592,2502,3331]),(71318,[3713,3202,2894,3034,3651,2652,1244,4075,2633,3650,3239,1408,1273,1925,4059,1357,3519,1519,2046,3330,3576,2739,2546,1773,3053,3208]),(75861,[2400,2258,3120,3281,4204,2742,2876,3452,2969,2935,3237,4576,3578,1816,4412,4441,2665,2650,2932,2469,2160,2583,1141,2980,1103,2881]),(65678,[3097,934,3828,3061,2584,1266,2892,3383,2904,3428,2345,1932,2821,2993,2402,1307,1776,4137,2628,2100,1323,2395,2921,2858,1762,2601]),(68080,[2058,3591,2052,3938,2928,2153,2667,2596,999,2609,3238,2317,1796,3550,1517,3324,2246,2564,2519,1890,2897,1772,1167,5468,3294,2930]),(68231,[1875,2480,2423,3866,1201,2373,1293,3490,3815,3214,1847,2900,2451,3271,2074,4212,1134,1722,2879,3288,2449,3797,3400,2126,3051,1600]),(77654,[3079,2995,3691,3352,2675,3034,3665,1480,3400,3090,3930,1658,2957,3868,2647,4166,3264,3561,2167,1072,4706,3190,2781,1329,2460,3437])]
private def n3_8 : LNR := [(70387,[2760,2600,2726,3210,2769,3205,3612,2233,2601,3433,2732,2809,2558,2143,2113,2346,2677,2416,2913,3179,2388,2538,2811,2488,2959,2168]),(66858,[3781,2177,1597,1257,1628,2058,1728,2504,2643,3080,3633,3357,2985,2881,1475,3459,4098,2653,2333,3615,1824,1173,2190,2261,2713,3755]),(76882,[2865,3310,3410,3045,2290,2402,2604,3022,4490,1279,2852,3942,3106,4018,2812,1769,3275,3629,2907,3881,3731,2678,2132,2785,4067,581]),(67003,[1355,4400,4024,1389,1529,3970,2870,2730,3222,2180,1722,2515,2231,2410,3566,2130,3245,2581,2903,1753,981,2228,2619,2780,2568,3102]),(73538,[2521,2479,1773,1639,2699,3616,3873,3807,2267,1787,2949,2676,2717,2561,1862,2263,1267,3310,2538,3960,3403,4081,2214,3322,3227,4727]),(67839,[3625,2432,1983,3202,3861,4361,554,3475,3300,2781,3994,1510,1701,2881,3832,989,2688,983,2168,2505,2958,2663,2529,2236,2344,2284])]
private def n3_9 : LNR := [(70351,[3004,2994,3023,3067,2508,3471,3066,2182,2382,3055,1942,2652,2502,2439,2141,2745,2819,2481,3338,3191,2903,2641,2221,2695,2318,2571]),(68674,[4243,1311,2059,1295,2320,3108,1530,3038,1674,2460,3905,3676,2701,2649,1407,3844,4209,2347,2594,3368,1749,1862,2598,2437,3654,2636]),(65439,[3382,1269,2827,2691,1988,2398,3377,3659,2614,2863,2236,1078,3044,2884,2457,1645,2133,4790,2605,1465,1672,3264,2278,3082,1985,1753]),(67221,[1728,4501,4040,1309,809,2712,2772,3361,2100,1626,2907,2611,2055,1337,3670,2687,3227,2493,3263,1468,2133,2929,2989,2570,3228,2696]),(76547,[3237,2678,2438,1008,3192,3526,3412,4007,2891,3436,2983,2976,3479,2757,1920,2258,325,2703,2954,3293,3302,4088,2270,3035,3895,4484])]
private def n3_10 : LNR := [(74188,[3351,3400,2885,3344,3128,2955,2857,2717,2791,2656,2655,3292,2609,2279,2484,2657,2537,2763,3771,2727,2436,2575,3249,2361,2616,3093]),(70308,[1708,1693,2660,3492,3094,2500,1663,2153,2115,2918,2931,3898,3407,1060,4569,3745,2933,3641,3137,3679,2511,3096,501,2742,1488,2974]),(65468,[3761,875,3072,2646,2554,1913,3332,3593,2918,3079,2378,1543,2988,2408,2484,2214,1543,4558,3296,1039,2052,2354,2814,3240,1640,1174]),(67822,[1139,3714,4179,1767,1160,2938,3654,3287,2662,1398,3716,3089,2050,1597,3417,2287,3236,2056,2286,1385,1615,3186,2897,3122,2722,3263])]
private def n3_11 : LNR := [(68881,[2846,2881,2987,2987,2849,3278,3070,2253,2017,2602,2495,2464,2515,2764,2387,2639,2544,2131,2719,3376,2793,3150,2682,2208,2415,1829]),(64054,[3392,2065,1132,984,2645,2222,2345,1870,3169,2071,3697,2861,3399,2815,1347,3482,3808,2422,2675,2801,1361,2181,2188,1327,3140,2655]),(77816,[3565,3599,3268,2853,2390,1583,2689,2677,3438,2179,3768,4040,2971,3628,3618,1459,3041,4129,2276,3922,3525,2639,2262,2684,4483,1130])]
private def n3_12 : LNR := [(70677,[3205,3128,2568,3550,2642,3135,3366,2647,2258,2508,2462,2846,2912,2029,2412,2596,2959,2692,2185,3142,2875,2525,2946,2319,2648,2122]),(65758,[3545,2246,1761,1163,1633,1811,2335,2207,2973,2855,3865,2564,2637,2105,1397,3652,3827,2431,3558,3723,2050,706,2892,2027,2372,3423])]
private def n3_13 : LNR := [(69270,[3068,3114,2638,2882,3090,2453,2827,3023,2225,1764,2069,3057,2894,2573,2312,2555,2805,2497,2961,2746,3099,3000,2843,1993,2126,2656])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2734 194343656 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2734 194343656 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2734 194343656 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,3,4,5,6,7,9,10,11,13,15,16,17]
private def cSh4 : List (List Nat) := [[11,0,1,0,2,3,4,6,7,8,10,7,11,10],[0,11,1,1,6,2,3,5,11,7,9,8,7,11],[1,1,11,0,4,5,6,3,9,10,7,10,9,8],[0,1,0,11,3,4,5,2,8,9,11,11,10,9],[2,6,4,3,11,0,1,0,2,3,5,7,8,9],[3,2,5,4,0,11,0,1,6,2,4,11,7,8],[4,3,6,5,1,0,11,1,5,6,3,10,11,7],[6,5,3,2,0,1,1,11,3,4,6,8,9,10],[7,11,9,8,2,6,5,3,11,0,1,2,3,4],[8,7,10,9,3,2,6,4,0,11,1,6,2,3],[10,9,7,11,5,4,3,6,1,1,11,4,5,6],[7,8,10,11,7,11,10,8,2,6,4,11,0,1],[11,7,9,10,8,7,11,9,3,2,5,0,11,0],[10,11,8,9,9,8,7,10,4,3,6,1,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(6,10,11,20000),(6,10,11,20000),(7,9,11,20000),(7,9,11,20000),(7,9,11,20000),(7,9,11,20000),(6,10,11,20000),(6,10,11,20000)],[(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(5,8,11,20000),(5,8,11,20000),(6,8,12,20000),(6,8,12,20000),(7,10,12,20000),(7,10,12,20000),(4,10,13,20000),(4,10,13,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(4,10,13,20000),(2,10,12,20000),(3,10,13,20000),(2,10,12,20000),(3,10,13,20000),(4,10,13,20000),(7,10,12,20000),(5,8,11,20000),(6,8,12,20000),(3,10,13,20000),(3,10,13,20000),(5,8,11,20000),(6,8,12,20000)],[(3,5,6,20000),(3,5,6,20000),(7,9,13,20000),(7,9,13,20000),(4,5,10,20000),(4,8,13,20000),(4,8,13,20000),(4,5,10,20000),(3,5,6,20000),(3,5,6,20000),(4,5,10,20000),(5,10,12,20000),(5,10,12,20000),(4,5,10,20000),(5,10,12,20000),(5,10,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000)],[(5,7,9,20000),(7,9,12,20000),(7,9,12,20000),(5,7,9,20000),(5,7,9,20000),(5,8,13,20000),(5,10,11,20000),(5,10,11,20000),(5,8,13,20000),(5,7,9,20000),(6,10,12,20000),(6,10,12,20000),(5,8,13,20000),(5,8,13,20000),(7,9,12,20000),(7,9,12,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(185647,[5321,4406,4350,4826,5535,4866,4112,4757,3856,2692,4181,5007,5195,4789,5181,4819,4451,4387,4133,5449,4801,4947,5395,4408,4403,5122,3967,4507,4682,5093,6115,5107,3751,4191,4380,4237,5345,4491,4791,3601]),(167414,[3345,3302,3823,5552,4660,3726,2710,4144,2371,5647,4810,4633,6840,5980,1442,3562,4221,5182,3272,2048,4547,3479,3367,6228,4852,5599,5371,4700,6219,3689,3787,6195,2436,3336,441,3134,2853,6192,5097,4622]),(184413,[6239,7444,5534,3169,4066,695,3570,6456,6639,7316,5241,3532,6609,3854,5013,3768,4777,4863,3708,3474,4598,5906,4420,4869,3849,6075,681,5001,3534,5560,5375,3087,4269,4385,4026,4629,5756,2958,3844,5624]),(168643,[5459,3438,3093,5049,5571,4352,2318,5207,3515,5691,3426,4004,6945,6759,3262,4249,5162,5524,3297,2741,4838,4381,1194,4293,4620,5362,6031,5069,5000,3892,2271,4653,1389,4436,1941,3607,2356,4659,5585,4004]),(186812,[3729,5540,2374,2923,6135,4956,7915,3469,2386,5562,3163,3135,5709,5028,3122,5069,5650,4029,6143,5115,5923,3815,2913,4519,5873,3454,4038,5086,5446,2053,6472,4842,7867,5049,4285,5047,6451,5667,2967,3893]),(182073,[3736,5714,5340,6059,5823,4148,6333,4491,7258,1933,4957,2839,2731,4246,3188,6864,3179,3929,4905,6566,3532,4048,2818,5763,5687,6165,5161,6441,5826,3942,3417,1840,3747,3685,4208,6195,3706,3824,3911,3918]),(175899,[3249,2311,6866,2980,1409,4990,4136,4679,4998,6440,3520,5462,4223,3802,4342,6902,4296,3545,4036,6500,3559,7956,3472,3343,4432,4648,6288,4688,3340,5211,4080,5701,5596,3205,2193,3569,6459,3151,3114,3208]),(189920,[2079,7034,4736,2965,4112,6597,5383,4454,3768,4034,6073,6567,7168,1498,5189,3157,3461,5772,3860,5043,4282,4916,4570,5092,4411,6784,6152,4301,1926,4731,3022,5255,5590,4541,5911,7112,3557,4978,6299,3540]),(179452,[6743,2969,6168,2351,4531,5270,2978,4471,6544,3200,4097,3898,3315,2444,5153,6189,5227,3803,4800,2293,5401,1694,6011,4597,3312,4754,4457,2755,7653,4518,3194,6380,6164,4535,4489,5852,2470,6359,4386,4027]),(195753,[4693,4630,5911,6747,8189,4657,5133,1657,5348,5575,5776,6653,4277,4652,6656,2754,5019,4063,5180,3062,3808,6981,4696,2927,4872,5048,4626,3996,6815,3920,2064,4894,5791,6101,6237,1653,5977,4231,5054,5430]),(191206,[5850,4647,4830,3844,4347,4203,6457,5777,5473,5437,3549,5219,3058,6601,2788,4549,2617,8178,5088,7345,8156,3448,7531,4858,4392,3682,5146,3196,2216,4743,2134,5092,4420,4446,5516,2630,4535,4654,5580,4974]),(182347,[7005,3131,7196,3627,5746,7983,1378,3885,5367,5608,3560,2336,4286,1604,4074,6885,4503,4620,5244,3107,4563,2153,5371,4185,4256,4276,3619,2965,5366,5098,4981,3689,5418,3128,6039,5138,3800,6196,4585,6376]),(173661,[4785,2134,2677,3365,2074,3966,6504,3585,6838,4615,3154,6103,4511,3768,5123,1853,6152,3882,3899,5121,2646,3965,3868,5103,4087,2864,5433,5120,5238,5010,6630,3870,1414,3945,6275,4084,3883,6203,3822,6092]),(180899,[2749,2363,4533,6058,5672,3920,5953,5843,4837,5719,3333,5168,2567,5768,4090,3883,2749,7244,4216,6273,7144,2660,7621,5539,4013,3391,2896,3250,1979,5484,2452,4989,4618,5018,4793,3585,4069,4306,4996,5158])]
private def n4_1 : LNR := [(180939,[3933,5673,5496,4316,5434,4079,3690,4996,4387,3222,3812,4113,4553,4309,3989,3677,5464,5518,4637,4645,5289,5451,4544,4631,3765,3606,4320,4133,4640,4482,4343,5018,3810,5342,4895,4754,5179,4194,4402,4198]),(192757,[5226,6085,4039,2392,5491,3085,5010,6515,5478,6748,6065,4025,3812,5536,6953,5388,6308,5549,4116,1872,5608,5146,3956,4951,4453,8072,1349,5498,3413,6464,5097,2371,3908,3751,4837,4766,6091,4909,4235,4189]),(178192,[5532,6989,5042,3363,3889,2005,4774,5349,6370,7965,6311,3472,5759,5053,6489,2776,3520,4368,3922,3381,4435,4230,6100,4291,2738,5273,1803,4763,3354,5416,5872,1890,4184,4182,2859,4792,5446,3993,3367,2875]),(185690,[2175,6221,4088,2629,5064,6702,3614,5417,4165,5864,6515,7136,5763,2743,4838,2633,3516,4238,3555,6177,5131,5016,4641,3232,5650,5954,6747,3645,2732,3913,3166,3726,4766,2859,5751,7884,3158,4490,5929,4247]),(179070,[5442,4142,1647,3212,7315,3522,7047,2899,3276,5855,3500,3283,7687,4272,4231,5708,4888,3835,5276,6474,4437,3709,3059,2996,6240,2364,3002,3782,5597,3458,5403,5760,5845,4343,4030,6444,5586,3300,2399,3805]),(180266,[5428,6475,5673,7351,6328,5119,5782,4080,6391,2782,5557,2689,1181,4070,2634,6024,3650,4138,2349,5981,3402,4536,2840,5403,4454,6096,5440,6239,3635,2647,5146,3423,3824,3223,3093,6122,3273,3788,3226,6774]),(192935,[5036,4496,2080,8503,1446,5453,3069,5302,4310,3914,4061,5417,4407,6698,3143,5329,6401,4204,5852,4374,3666,6220,4633,3376,4094,4592,3170,5618,4185,7914,4157,4591,7000,6167,5538,7512,3809,6532,3251,3415]),(182899,[6102,2268,2354,2861,2291,4680,6340,4615,6125,5601,3503,4833,4026,3902,4501,2571,5450,4698,7014,5598,2477,6896,4080,8240,4311,3394,5551,2980,4978,3691,5707,3547,1531,5504,5883,4149,3982,4917,4467,7281]),(182888,[7074,3053,5738,3192,3911,5768,2271,3733,6782,4323,2759,4697,4596,2412,6538,6792,4493,5400,5061,3229,6473,2739,5438,2591,3116,4645,5190,4414,4951,2246,5884,6144,5811,4964,4672,4647,3101,6959,3081,4000]),(175244,[5608,3295,5391,5659,2860,2125,3320,3898,0,2470,6692,2594,2997,5103,8140,3757,3766,5005,6208,5212,4547,2286,3603,4014,5356,3453,5266,5998,3509,4051,5431,3559,5024,4507,5717,4368,5151,3270,6951,5083]),(191198,[3646,4599,4907,6203,6511,4451,5964,2559,5053,4487,3534,6592,5434,4549,7310,2313,2803,3111,4915,3050,4905,6108,4474,3103,4043,4788,5531,6611,7419,4725,3231,5273,5765,3663,6441,1580,5703,4482,5048,6314]),(178780,[5500,2507,5804,3743,4389,4500,2448,4657,7086,4412,3825,3824,4196,1138,4202,7248,4238,2644,4821,2680,7430,2286,5475,4291,2289,4741,4525,2875,5019,4128,5200,5697,6692,6099,3840,5430,2138,5232,5738,5793]),(174764,[4566,1643,2629,2881,2259,6511,6956,4206,6354,4183,4997,3318,2826,4460,4948,2615,7024,3771,5580,3828,2534,5215,5324,6144,5204,2717,5215,4089,3862,3673,5192,4060,753,5159,5904,3982,5178,5287,4526,5191])]
private def n4_2 : LNR := [(178018,[2960,4109,4519,4985,4571,4077,3449,5876,4605,4088,4345,4649,4407,3591,4172,4556,4730,4393,4553,4362,5146,4796,5239,4824,4020,4527,4868,3482,5564,3915,5085,4336,4262,3793,4978,4280,5470,4721,4475,3240]),(169698,[3133,4965,4510,3381,5829,3691,2756,3529,4063,5340,3345,4510,5528,6233,2341,3130,4133,6381,5202,2732,3358,4029,1930,4467,4522,3576,4986,6437,6178,4860,2546,5335,1409,6012,2022,4205,3716,6071,6105,3202]),(171632,[4305,3905,4773,2440,3026,6935,3294,4183,4457,5388,5168,5372,2589,4211,4342,6206,2694,4051,3773,6894,1607,5763,2809,3339,3349,5079,4503,3943,4193,5814,5141,6788,5439,5362,2204,2035,6273,2178,4174,3633]),(198335,[5653,4482,1886,8030,3076,5404,2490,5941,4590,3828,5339,7088,3620,5017,3505,5207,6849,4017,5628,4884,4566,5828,4960,4968,4870,2711,3795,6100,3827,7769,3399,3608,6617,7874,4566,7208,5168,6148,3409,4410]),(185313,[3016,6370,4401,2932,3301,6611,6586,3715,3027,4376,5926,6523,5763,3169,2788,3061,5791,5892,4400,3105,4085,3388,4975,2811,4244,7098,6834,4333,3525,4829,3367,4178,6466,3328,5762,7519,4254,2882,6761,3921]),(190001,[4716,5627,6447,7223,5374,4222,6353,3726,7046,3682,5817,4126,2519,4349,2709,7768,2949,4977,4781,6448,3309,4907,4286,4828,4916,6077,6308,7700,4556,1896,4802,1894,3371,3135,3281,5859,4511,4893,4059,4554]),(177355,[5585,4363,5449,4925,2685,2621,3989,4824,67,2159,6365,2894,2978,5749,7875,4092,3679,3954,4694,5919,6495,3435,2944,3954,4600,3462,5430,5879,4218,3671,5095,4235,4221,4462,5875,3994,4618,4307,6434,5160]),(175475,[4036,3482,4501,5061,4372,3830,5930,4162,5577,4437,4262,4503,3290,5464,3464,3710,2621,7720,5504,6727,6761,2667,7895,5160,6042,3400,2991,2214,2433,6369,2674,4436,4899,3557,4166,2171,2718,3173,3986,5110]),(186390,[6234,2447,6088,2594,5178,5511,1920,3183,5877,4628,3187,3145,5060,2998,5512,6673,5807,4350,5423,3551,6969,2303,5614,3353,3234,6129,3928,3733,6416,3732,5382,5708,6406,6554,3783,5488,1298,5771,5038,6185]),(175853,[5121,3956,4951,4501,4405,4363,6093,6234,5402,4268,5073,5695,3608,6786,4134,4809,4623,6325,4552,5361,5802,2308,6838,3805,5687,2131,3330,3347,2822,4016,509,5906,3967,2798,5697,2216,3229,3415,3243,4527]),(173567,[4128,4320,6065,4547,1799,2075,2442,2416,381,4279,6026,2639,3006,6580,6731,3371,3317,3871,3599,5390,5505,4771,3912,5536,4992,2547,5839,5345,3769,3988,6185,4545,4958,5287,6538,5834,4093,3323,4984,4634]),(201645,[4245,5770,6978,8797,6000,7606,5734,3398,4306,6037,2982,4300,6298,4951,7118,3086,3784,2325,4926,3025,4564,4755,4082,5746,5889,5308,5015,3891,5971,5445,3694,5969,4934,3571,5151,2428,6754,5848,4511,6453])]
private def n4_3 : LNR := [(180759,[3815,3864,4917,5029,5079,3493,4054,4924,4826,3513,4215,4682,5328,3677,3740,4147,5384,4363,3747,5708,5042,5182,4423,4622,4945,4256,3738,3784,4961,5411,5862,4390,4141,4220,4947,4094,4816,4490,4969,3961]),(194453,[5924,5961,5178,7836,5362,4592,6076,3089,6278,3166,5023,3235,2692,4942,2824,6343,3274,4053,2909,6592,3274,4048,4936,5312,5599,7321,5827,7282,4871,3523,4998,2695,3904,5188,3862,6202,5093,4868,5786,4515]),(174569,[3296,2654,6216,2736,1775,7234,4945,5379,4267,5750,4678,5410,2837,4703,2642,6188,4383,2823,4229,5608,3191,5018,2611,1605,3955,5890,4145,4438,3417,5655,3848,6043,6174,4139,3266,3332,7519,2336,5639,4595]),(189742,[4660,5119,2522,6661,2106,5487,2510,6078,4208,3562,5203,7169,4037,5454,3717,5076,6425,3899,5888,4291,3513,6109,5157,4261,4944,2682,2141,6333,3893,6819,3011,3413,6375,7253,4320,6696,4269,7056,2654,4771]),(190384,[4765,5308,1470,3672,7207,4669,7168,4469,3281,5325,3853,2709,7395,4794,4337,7268,3688,5357,5488,5000,4729,3967,3006,3662,5348,1782,4651,3776,4836,2794,6625,5994,5604,5909,4829,5780,7323,4493,2809,5244]),(184303,[3108,4297,5520,6173,5801,5725,5432,1969,5129,3672,3567,5822,5519,5941,6286,2602,3039,2679,4839,1532,6249,7384,4689,4045,5728,5210,4811,3421,5773,3352,2644,3231,6209,4258,5387,3095,6131,3529,4918,5587]),(177178,[5415,3633,5637,5426,2879,579,3307,5846,488,4094,5665,3990,2698,4757,7566,3551,3933,3899,5774,4979,4372,2524,3821,4550,5952,3969,6511,3755,5602,3465,4802,3955,5508,4362,4894,6513,4951,3070,5558,4928]),(176245,[5102,1524,2303,2601,3800,5573,6555,2866,6113,4480,3906,4592,2523,4871,5710,1594,6427,4583,5654,4386,2955,5713,4732,6632,3704,4998,5521,3713,3205,4235,6460,4840,969,4201,5411,4934,4114,5473,2846,6426]),(176224,[5420,4191,2784,2805,2029,4853,4784,3006,4158,5423,2816,4485,2829,4555,4644,3028,5022,4938,4873,5492,2102,7376,6149,7248,2863,5331,5269,3335,5805,3268,6361,5772,2015,5322,5964,3984,2950,3764,3376,5835]),(195391,[4508,4306,6952,5145,5273,5633,5640,5509,4327,6187,4989,5135,3797,5709,3013,5401,3123,7098,6545,6634,6353,1737,6425,6634,5473,3206,3679,3904,3181,6444,1916,4478,3795,2630,7232,2819,4749,5914,4055,5843]),(176838,[4496,4399,4295,4161,3531,2274,3654,4633,1010,2617,5693,3050,2501,3317,7825,2032,3983,5021,6968,5270,5857,3115,3469,3738,4214,3762,6031,7737,5148,5293,5539,4873,5585,2592,4812,4486,4205,2987,6327,6338])]
private def n4_4 : LNR := [(185801,[4701,4879,5293,4214,5032,4184,4352,5784,4774,3414,4403,4306,5073,4734,3928,4030,5434,3981,3617,4753,4507,4720,5591,4756,4570,3922,5362,4046,6230,5598,5427,5054,4806,3906,4597,4516,4617,4210,4513,3967]),(180252,[5431,3867,4469,5430,4410,4071,2415,4654,3736,6816,4374,3481,6930,5330,2426,4451,5463,5807,5667,3410,4805,5265,2696,4429,5625,5891,6637,5041,5970,3811,3350,5169,2438,5318,2109,1851,1122,6280,5619,4188]),(190849,[6320,6679,4314,4417,4982,3109,4890,6800,6825,8399,5985,2845,4075,4736,7188,3473,5412,4229,3746,2654,5350,4628,4050,3258,3900,6813,2307,5272,3431,6188,6126,3495,4187,3763,4657,3681,5309,5320,3995,4041]),(162072,[3950,2288,3752,4292,5713,4900,2878,3871,2844,4541,3651,3358,6592,5920,2318,2759,5077,4906,4241,2352,4732,3330,3456,4761,6357,4819,6083,5879,3318,5090,2838,3853,2152,6118,631,2903,3473,3385,4950,3741]),(197101,[3910,6423,4841,5540,6831,5448,6816,4489,2176,6446,3002,3403,7015,3798,5556,6131,5108,4146,6062,5857,4738,3029,3516,4093,5843,3740,4546,3482,4690,3211,5569,7264,4412,4942,4154,5875,7540,5996,2202,5261]),(188378,[3933,5793,5927,6537,5979,4012,5424,5174,7132,2203,5154,2646,3212,3918,2999,5411,2604,5998,5066,5924,1992,3652,4252,4423,4315,5833,6112,8486,4628,2568,5113,3106,4218,5190,4258,6066,4734,4226,4261,5899]),(189213,[3958,5057,1780,6983,2141,6637,3754,5739,4358,3273,5740,5395,3292,4838,4356,5211,7415,4559,5422,4709,4315,6520,5336,4764,5706,1914,1420,4988,4562,6277,2842,3682,5180,6298,4127,6710,4128,6134,5540,4153]),(178537,[7691,1939,5982,3739,4068,6129,2489,3691,6324,4084,1750,4635,6176,2317,5988,5862,3782,5665,4294,3195,5274,1963,5031,4060,3677,4699,3367,3097,5205,3637,5163,2863,6668,5699,5239,5329,3011,5075,5298,4382]),(184159,[4473,4296,5346,7137,6286,4299,6039,2138,5745,3168,5668,6564,6348,6013,6025,3152,3064,2336,4028,1630,3854,6053,3758,3686,3778,4312,3284,4231,5865,3618,2093,6266,5730,5440,6510,2737,4616,3383,5476,5714]),(174520,[4161,4164,5400,4272,2920,2043,2886,3722,212,2238,6882,2256,3421,5586,7433,5179,4261,3608,5105,5722,6931,4093,3425,4597,4459,2830,5380,5186,3608,3915,5323,3975,4256,4055,6314,3970,4741,3959,6175,5857])]
private def n4_5 : LNR := [(186925,[5301,5296,4888,3987,5640,4944,4978,4969,4257,3452,3611,4666,4333,5291,4836,4692,5495,4435,3767,5231,4622,5622,5574,4077,4395,4523,5310,4554,3591,4947,5846,4636,4385,4269,4124,4197,4035,4915,5190,4044]),(169212,[4603,5208,3949,4301,4654,5155,2370,4926,3199,5858,3685,5299,5628,7295,2387,3679,2771,6017,4375,1970,5123,3639,2128,3626,4990,4468,5556,5599,5264,3650,3310,4463,1104,5831,1563,3088,3226,5975,5849,3431]),(195583,[5980,6432,6630,3275,3199,2699,5866,6595,6533,7077,6723,2335,5007,4894,5765,2553,5349,4837,3286,1866,4991,4478,5559,6340,5382,5385,2388,5061,5555,5893,6329,4449,5753,4366,2839,4968,6244,4639,4047,4016]),(181827,[2544,6438,2187,3381,4746,6116,3932,3725,5044,5592,6094,5376,5807,867,5382,2346,2721,6171,4015,4367,3856,4000,5472,3059,4041,5044,7843,6466,3636,5684,3787,5271,5473,1754,5730,6335,3454,4184,5494,4393]),(186912,[4004,3920,1707,4318,6739,4849,8345,4663,1784,5773,5269,2410,6515,3887,3432,6755,4446,3858,4428,4866,3979,4035,4607,3604,4980,3612,2660,4660,6019,2790,5739,6321,6215,4978,5284,5120,5726,6276,4090,4249]),(173000,[2977,3977,6706,2746,1108,5138,1940,3205,3476,6464,4430,4776,3492,5567,3843,6187,3890,3512,1953,7491,2738,6713,3489,4256,4273,4529,4005,3819,4575,4969,4539,6945,4953,4477,4100,3667,6498,2818,3857,4902]),(173590,[4469,2395,3071,4038,2025,4501,6970,3759,5803,4564,3141,5317,3983,4317,5665,2931,5751,4423,6498,4051,1982,5248,3145,7015,3280,4321,4385,2731,3625,4102,7147,3871,764,4259,5946,4971,3535,5150,3394,7047]),(176441,[6432,3195,6917,2404,4155,6296,2738,2456,5499,3249,2690,3763,4887,1864,5411,6595,4641,4533,4736,2943,6146,2315,6010,4272,3336,4605,2796,4378,5459,4018,4280,4492,5478,6979,3869,4759,2877,4854,4093,6021]),(190139,[3447,4418,5330,6175,6683,4530,4726,1905,5082,3742,3663,6469,5495,6479,6004,2350,3221,1583,4966,2699,5303,6674,5390,5448,4708,5649,5361,3910,6072,3692,2609,4338,6747,5023,5855,2542,6755,4488,4774,5834])]
private def n4_6 : LNR := [(179438,[4196,4864,4436,4258,5423,4952,4555,4740,4211,3643,5020,4151,4098,5006,4763,4881,4539,4894,4570,3868,4039,4787,6161,4705,4572,3589,4752,4361,5338,4946,5608,4179,4907,4282,4212,3641,3917,3476,3977,2921]),(203265,[3834,6377,5929,3552,4981,1905,4816,5792,8543,8237,5901,1828,5084,5624,6341,3347,7416,4976,4393,4404,4900,4452,4771,4178,4258,6173,4267,5478,4917,6916,5879,5131,5284,5287,4001,4580,4734,4896,4873,5010]),(189907,[3760,4130,1338,7776,3494,4982,3203,5197,4546,3855,5936,5656,3680,4211,3398,6451,4595,2930,5867,3501,6098,6185,5287,4784,2969,4073,2949,4511,3111,7301,5635,4675,4988,7801,4403,7479,3723,5509,4553,5367]),(188365,[2437,7471,3439,2586,3597,6947,5240,4234,4783,3199,6591,5657,7448,2435,5950,4465,5873,5183,3649,5844,4628,3843,4877,4818,4235,6313,5917,3855,3080,4727,3084,4705,3744,3933,6080,6231,2943,4113,6547,3664]),(186896,[4145,5260,7471,7051,6818,5702,4534,4811,4912,4182,4708,2894,3746,4433,1941,6377,4020,5235,4910,6280,2612,3379,3442,5980,5395,5770,4955,5618,5315,4083,4195,1122,4131,1849,4256,5860,4247,5576,2992,6689]),(188888,[5577,4283,5347,4129,4554,3825,6709,5441,5478,4690,4554,4810,3202,6200,3426,4293,1775,7799,4612,7855,7674,3565,6762,5722,4212,2911,4075,3354,2135,5255,1975,4890,4016,4756,6090,2505,4902,5816,5387,4327]),(181557,[5812,2393,1829,2553,2447,5650,6474,4080,6756,5158,3726,5366,3396,4385,5091,2544,5252,3881,6222,4150,3196,5696,4927,7894,4353,3499,6383,3947,5468,3345,5990,3281,1768,4435,5279,4461,5057,4577,4139,6697]),(172114,[7214,2130,6228,2919,4383,4559,1848,3815,5441,3866,2140,3887,4872,2410,3030,6028,5104,3169,4211,2812,5445,2321,5692,3739,6180,5371,2738,4167,4443,2675,5025,5239,5400,5004,7198,5205,2849,4246,5107,4004])]
private def n4_7 : LNR := [(185834,[5051,5258,3998,4150,4689,4876,4899,5703,3999,4560,4360,5878,4596,4427,4849,4867,4793,3433,4534,5514,5278,4511,4802,4675,4361,4445,4864,5125,5953,5027,5476,4124,4066,4681,4588,3522,3622,3696,4907,3677]),(176370,[4905,7584,4632,5219,5507,3314,5031,4092,5521,1658,5914,3289,2853,4807,1610,6918,4723,2929,3049,5378,2249,3322,5133,4567,5969,6363,4670,5646,4733,2546,3422,2714,2995,3605,4533,5424,4737,3950,4298,6561]),(183189,[4290,3313,7705,2470,3204,8621,2404,4655,2912,7184,4142,4486,3916,5083,3245,6389,3451,3787,5203,6503,3450,5349,3106,5228,4359,4345,3967,3918,5149,6829,2810,4520,4055,2263,4382,3615,7465,4348,4492,6576]),(180232,[1633,6583,3044,4335,4337,5108,4517,4720,4575,5226,6870,4807,5466,879,4039,4154,2973,4497,3887,2992,5108,4632,4310,5288,3683,5016,7362,2894,2694,5276,4605,6104,5249,3229,5584,7031,2479,4394,6611,4041]),(187286,[5181,4892,6280,6998,8850,4722,5144,2404,4673,4443,4701,6720,3594,3507,5666,1335,4241,2826,4945,2858,4308,7092,3536,4307,4669,5469,3527,3954,5601,4031,2304,5159,5581,5564,6207,1903,6101,4922,4367,4704]),(173310,[5993,3116,5350,5725,2705,1131,2290,5286,974,3187,5646,3253,3159,4765,8159,3363,3209,4566,6457,5516,3669,2458,3775,3527,5673,4144,6150,4194,4043,3445,5293,3407,4959,4234,5833,5014,5909,2992,5732,5009]),(176626,[3639,4084,5283,5494,3528,3240,6348,4519,5570,4808,3721,6020,3785,6549,4153,4922,2930,8316,3690,5934,5909,2473,6292,5133,5174,3479,2691,2826,2867,4892,2874,5588,5620,2825,5844,1376,2090,4660,3628,3852])]
private def n4_8 : LNR := [(183753,[4268,4269,3974,4879,5220,4226,3654,6061,4181,4650,3859,5592,5163,4821,4401,4523,5140,4683,3787,4783,4001,4169,4881,4619,5180,4633,4023,4181,5489,4266,6074,3849,5219,4104,5581,4078,4251,4158,5006,3857]),(162542,[3792,3753,5042,5240,4446,3211,3469,4616,2550,5538,3419,4962,6393,5700,1830,3466,4596,4523,4623,2499,3305,3107,3088,4388,4031,5427,4769,6289,4056,3609,2955,6155,1332,6183,1281,2279,2120,6142,5011,3347]),(196332,[5454,6480,6231,3135,4446,3313,4949,5959,7757,7030,6049,1779,5347,6453,6123,4870,4928,4617,4081,1555,5094,6044,5039,5685,3938,4087,3257,6857,4102,5529,5978,3724,4521,3595,4467,4693,6125,4704,5183,3154]),(186081,[5472,4849,1796,4207,6540,5085,7534,2296,3541,5028,4490,2138,7883,5134,4074,5304,5840,3574,4364,6285,4898,3796,3588,3305,4690,2271,3972,4615,4863,3899,6264,6772,6415,5120,3737,5346,5928,5044,2080,4044]),(181013,[4258,6722,5527,6917,6659,3932,4872,4913,6571,2441,4597,3091,1832,3559,2976,4938,4636,4918,2878,6867,3507,5315,2952,5655,4927,6802,5002,5561,3593,1968,4622,2828,5660,3350,3116,5803,2779,3979,3066,7424]),(177114,[3569,3437,6360,1404,2334,6716,4457,4978,4515,5817,4560,6097,2496,4891,4035,5848,2866,4227,4314,7027,1874,5963,1582,2586,4457,5485,4311,4107,4996,5626,4715,5395,6298,5290,2377,2589,7007,3598,5174,3736])]
private def n4_9 : LNR := [(179283,[3738,4120,4939,3995,5406,4638,3831,5218,4203,3480,4549,4180,4538,4759,4376,4700,5880,4710,3472,3716,4149,5432,5322,4590,4430,3189,5105,4304,3759,5077,5504,3725,5086,4993,4167,4164,4720,4283,4392,4444]),(190652,[7062,6894,5603,4127,4987,3529,4831,6145,6722,7010,5992,2693,4594,4874,5419,3544,4792,2874,3599,2602,6820,5889,2990,6145,5603,6013,2002,5297,3589,6412,6320,4461,4531,3346,5695,3924,4302,2985,4018,2417]),(189176,[2205,6716,3691,3698,4041,6541,4492,4199,4206,3715,6566,6325,7067,2466,5590,3945,4461,5316,2972,4674,4155,3696,4106,5804,5047,6823,7456,3149,2541,5174,3253,5887,6139,2424,5597,6438,2918,5991,5574,4118]),(182571,[3863,6224,1051,2662,7348,3259,6322,4420,3027,5693,2475,3134,6262,4816,3517,6102,3569,3539,4974,5566,3821,3461,3531,3529,6005,3051,3772,3112,4711,3127,5363,6272,5672,5831,5079,6291,7399,5183,4086,5452]),(177057,[4254,6953,5937,6954,5193,3368,5887,3593,6595,3109,5477,3716,3007,3213,1579,7215,3282,4260,4080,5757,4395,4760,3485,4715,5270,5126,6117,5722,4606,2348,4951,1295,3251,2575,3057,4579,4960,3520,3166,5730])]
private def n4_10 : LNR := [(182232,[3820,5246,4791,4661,4427,4325,5232,5708,4657,3886,3707,5863,4659,4675,5023,4549,4797,4674,3919,4434,3561,3861,4520,4470,4199,4143,4766,4583,4936,4931,6028,4163,5332,5083,4668,2967,3579,4591,4285,4513]),(174426,[3688,1885,6203,2114,1512,3988,4622,5482,4582,5819,4830,6205,4026,3423,2426,7101,3760,1885,4201,6088,3600,6544,4695,2513,4907,5826,5707,5103,4069,5665,3642,5204,5324,3710,2157,3292,7333,3322,3654,4319]),(193544,[5110,5161,1299,6618,2942,5025,2042,4915,3378,3718,5586,6698,4192,4975,3435,5746,7176,5243,6668,3553,4819,6090,5087,4196,4370,5227,3813,5555,4733,7935,3834,3322,5836,7254,5104,7009,5374,5271,1465,3770]),(172780,[3658,7007,3617,4038,3959,5952,3891,4271,4848,5554,6653,5980,6639,1748,5438,1980,2566,3497,3567,5290,2565,2985,6053,2557,3953,5956,5802,3381,2594,3732,2643,3177,4678,3938,5799,7381,3047,4461,4944,2981])]
private def n4_11 : LNR := [(178326,[3530,4905,4631,5215,4518,4509,4381,4874,4374,4289,3410,4923,3758,4422,3618,4250,5434,4607,3409,4043,5326,4347,4387,4879,3903,3407,4363,4117,5160,4680,5366,4732,4473,3738,4383,5132,5400,3812,5775,3846]),(169646,[3258,3308,4151,4809,5036,4086,2686,4344,3019,5342,4212,3482,7440,5465,2294,3524,4520,5591,5626,4462,5413,5953,3096,3736,5356,5875,3387,4826,5282,3093,3338,3149,1087,5198,1704,3547,2458,6321,6520,3652]),(197100,[4799,5746,5927,2653,5343,1739,4432,6564,7899,7152,6010,3441,5119,6642,6909,4596,5506,4801,3788,2424,5173,4948,4958,5531,3501,6622,3415,6805,4272,5206,5370,4753,3948,4545,4183,6294,5817,3983,3355,2931])]
private def n4_12 : LNR := [(183253,[4782,4211,4572,4991,5688,4376,4988,4673,3804,4025,3582,4771,3728,4712,5344,4959,5165,4747,3765,4153,4499,5194,6048,4885,3816,4214,4417,4766,4647,4928,4698,4925,4089,3294,3683,5199,5003,4944,5454,3514]),(172291,[4442,3884,3463,4956,6123,5327,1854,5590,3255,5668,4231,3763,5019,6053,2590,3399,3936,6927,5744,2938,5112,5146,1523,4817,4706,5982,4941,4569,5513,3229,4210,6219,1646,5132,1634,3377,2707,4425,4726,3515])]
private def n4_13 : LNR := [(185543,[5608,5290,4766,4904,5075,4907,4859,4342,3840,3709,4351,5911,4524,4427,4873,5478,5386,5349,4620,3754,4313,4859,5457,4213,3583,3523,4800,3924,4835,5122,5013,4764,4013,4656,4085,4933,5053,3617,5101,3706])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 4096 40 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 16777216 4559 831379240 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 16777216 4559 831379240 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 16777216 4559 831379240 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,3,4,5,7,8,9,10,11,12,15,16,17]
private def cSh5 : List (List Nat) := [[11,0,1,0,2,4,5,6,7,8,9,7,11,10],[0,11,1,1,6,3,4,5,11,7,8,8,7,11],[1,1,11,0,4,6,2,3,9,10,11,10,9,8],[0,1,0,11,3,5,6,2,8,9,10,11,10,9],[2,6,4,3,11,1,1,0,2,3,4,7,8,9],[4,3,6,5,1,11,0,1,5,6,2,10,11,7],[5,4,2,6,1,0,11,0,4,5,6,9,10,11],[6,5,3,2,0,1,0,11,3,4,5,8,9,10],[7,11,9,8,2,5,4,3,11,0,1,2,3,4],[8,7,10,9,3,6,5,4,0,11,0,6,2,3],[9,8,11,10,4,2,6,5,1,0,11,5,6,2],[7,8,10,11,7,10,9,8,2,6,5,11,0,1],[11,7,9,10,8,11,10,9,3,2,6,0,11,0],[10,11,8,9,9,7,11,10,4,3,2,1,0,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(4,8,11,20000),(4,8,11,20000),(5,8,13,20000),(5,8,13,20000),(6,10,11,20000),(6,10,11,20000),(4,8,11,20000),(5,8,13,20000),(5,11,13,20000),(5,11,13,20000),(4,8,11,20000),(5,8,13,20000),(6,10,11,20000),(6,10,11,20000),(5,11,13,20000),(5,11,13,20000)],[(5,7,8,20000),(4,5,9,20000),(5,9,13,20000),(5,8,12,20000),(5,9,13,20000),(5,8,12,20000),(4,5,9,20000),(5,7,8,20000),(6,8,13,20000),(6,8,13,20000),(5,7,8,20000),(7,10,11,20000),(7,10,11,20000),(5,7,8,20000),(4,5,9,20000),(4,9,11,20000),(4,9,11,20000),(4,5,9,20000),(5,9,13,20000),(4,9,11,20000),(4,9,11,20000),(5,9,13,20000),(7,10,11,20000),(7,10,11,20000),(5,8,12,20000),(6,8,13,20000),(6,8,13,20000),(5,8,12,20000)],[(6,10,13,20000),(6,10,13,20000),(7,9,13,20000),(7,9,13,20000),(4,8,13,20000),(4,8,13,20000),(5,10,12,20000),(5,10,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,10,13,20000),(5,10,12,20000),(6,10,13,20000),(5,10,12,20000)],[(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000),(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000)],[(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(403994,[9148,9115,9221,12446,10159,9473,8964,11530,11789,8519,9282,8829,10545,9883,9777,8881,9634,8696,8883,11921,13029,11803,8787,10103,10419,11054,10781,11614,12756,9773,10816,8560,9931,8909,9125,10247,10904,8657,9646,10385]),(395586,[13606,12365,10729,11945,13752,7913,12010,16145,7563,7513,9663,10075,10980,9848,2860,11701,9044,9866,9426,8173,10388,7959,6788,7751,8869,9784,11026,8805,5877,11243,6066,13356,16128,3782,8429,10381,11365,12944,10856,8612]),(393150,[9270,10187,9990,4248,10571,8395,11815,11350,7808,10819,13122,10113,6602,10843,7899,11259,13289,10214,10478,11622,12147,7956,11441,9468,5299,12862,15881,9668,8287,12469,8830,3710,6034,12635,6917,15130,8971,6629,13011,5911]),(375745,[9898,11081,11480,10999,13199,9625,13503,16320,7462,9753,7678,8919,12196,7095,5317,10668,8405,6898,10036,8326,11159,9448,5302,7872,9595,8591,11731,7446,4020,7964,4081,12491,13632,8187,6468,8476,10283,12037,8670,9434]),(409249,[7728,7641,8028,9021,12173,6814,10042,6715,8708,13520,14185,13829,11700,11934,6096,8428,13056,12494,14639,8177,12419,16619,8473,10607,14051,12009,3884,9513,10279,5202,6679,11884,8867,12235,10007,12645,8029,9836,9785,11298]),(384874,[8706,14452,12868,6898,7428,8774,8723,11632,16865,10498,6946,9794,6403,7784,7243,5378,12390,13831,3361,7749,5528,12206,7837,7821,13560,11509,6816,11515,4998,12650,13677,8174,9350,11411,11656,7897,8985,9609,11154,10798]),(396617,[6199,8995,13047,7890,12727,13384,7637,5420,15138,7088,9312,5544,8250,8483,9972,15171,10095,9204,11749,9320,11556,7581,11382,14003,15070,8682,11825,4266,12143,10931,7383,9823,9153,9585,8841,6554,9605,15022,10892,7695]),(389705,[9396,7034,436,9787,10526,7929,7068,12792,11267,11552,13192,5920,7709,11427,10955,9949,4651,10842,9240,11749,8217,6384,14160,11936,7685,11504,9791,11907,7075,9522,10178,12577,10952,12508,10139,8606,7336,14577,8280,12950]),(376320,[11174,6642,11470,9545,10852,10872,7423,7889,10415,6847,6501,10759,8564,7663,12564,6748,14091,12637,14745,8566,5534,6893,10567,10037,5644,10871,9335,15125,11733,10272,2578,10505,11264,9240,11960,7454,10909,3981,4430,12021]),(393844,[8044,5873,13711,6009,4052,8560,10856,8638,8649,10684,13617,13661,8989,9091,13440,5417,7411,5900,12913,9332,8303,10996,7786,12812,8163,10041,11783,8623,9184,12953,13740,9976,13428,4264,9365,8615,11782,11621,11994,13568]),(411526,[6991,12101,10157,13252,11719,13775,18202,8657,9016,10254,9081,16036,7531,7745,12014,10855,10067,9705,5578,12950,7027,8701,12084,9888,8707,8604,8975,7825,13410,4014,15013,8587,14331,13521,8703,10171,9233,10926,7385,8735]),(398348,[12487,9471,8885,8170,9954,11740,10851,7914,5728,5350,5971,10779,11471,5803,12609,8910,14981,15448,12845,13680,7988,9598,11622,12688,9979,8287,8818,14702,10176,13837,6068,10397,9417,10644,9539,5563,13677,6502,4739,11060]),(418074,[11250,13417,10043,15238,7018,14303,10723,11699,10735,13062,7593,9355,12190,12620,15386,12585,10436,6778,11315,10373,9038,13827,10991,13976,6127,10139,6067,10812,6150,10189,6908,9906,4605,8838,11766,11089,10298,12945,12762,5522]),(394151,[17075,9252,10951,8928,8623,12686,3667,6261,7959,6916,8324,10222,10859,10138,9292,12905,9518,8352,9016,14804,8110,8537,6947,5593,9825,9137,11897,7862,9627,6180,14016,15630,6371,10290,11869,14715,7404,8725,11708,13960])]
private def n5_1 : LNR := [(393708,[7944,8282,9732,9948,9909,10600,10459,9333,11291,8242,7716,8898,9757,12397,8890,9799,7969,8281,9438,10911,11266,11705,9427,10916,10441,12908,9947,10066,9183,10726,11652,10298,10498,10108,8583,9274,10976,8599,8758,8581]),(387958,[4493,10427,10317,7164,10492,7974,9093,11051,6022,9968,12456,8765,7525,9930,5350,11040,15728,8504,10672,10614,9646,10215,12781,11221,3827,12966,14611,11732,7281,10017,8180,4905,6356,13777,10908,9005,8760,8943,16412,8830]),(400023,[8014,8494,10499,5778,9969,5232,9464,13138,10714,8847,13845,11238,8849,11085,8494,9128,13337,7224,7927,11791,9047,8090,11397,12501,7505,12949,15732,11130,9020,11612,4693,6699,5978,15805,10752,14362,8961,7720,15587,7416]),(399246,[11051,6355,2369,10393,11810,7199,9026,12723,12373,10803,13253,3612,5040,8968,11194,11124,5985,13944,9930,10104,8263,10457,16210,11176,4691,6927,8303,12363,11350,9663,12519,12658,11273,10980,9244,11284,12216,12274,6756,13383]),(373236,[8946,6875,7045,12636,7229,7113,9177,9014,6082,14030,4270,7635,14017,10336,12329,7118,7507,13920,11170,5603,10035,4354,13740,4322,13543,10165,9354,5058,13288,8387,12948,6051,12148,9536,12282,7498,10621,7406,15851,4597]),(398802,[10414,11909,10818,11026,8343,10907,9090,12005,17471,12592,8933,10315,5246,5475,8823,4030,11838,13005,6900,7338,8639,10492,8558,5661,17651,11126,8864,12158,4906,12771,11580,9611,6833,13253,11083,9223,8086,8998,9885,12946]),(399873,[4878,10694,11595,5677,14059,14505,6882,5187,15881,10687,11574,8966,8788,8558,8205,10669,9817,9144,13450,10103,13625,6409,10124,12292,12243,4757,8115,7627,14098,12810,7602,13616,8255,8348,10171,6549,8049,14810,13191,7863]),(419829,[14034,18722,7143,15404,4249,12209,11243,8175,13244,13863,8513,9189,11377,13922,13987,12869,8593,9057,10904,13039,6081,15480,11083,11038,8044,8953,11943,8574,10269,11003,4128,10185,7307,6371,8038,10554,11742,8493,12269,8538]),(368868,[10447,7707,11243,8286,7168,12562,10118,9130,8820,6158,6283,11513,9653,7610,12741,8615,13943,13476,11870,13661,8091,6395,9154,9822,4385,11703,5011,11286,12439,9137,1213,9492,10455,10402,12226,5383,12262,5653,3440,9915]),(373122,[10869,6654,12132,6703,7733,9305,5982,9041,6737,13087,13636,11950,9526,7457,14868,5033,8153,2490,9453,8350,9344,10897,6552,9589,9569,11800,9459,10800,10881,11445,10413,3759,11667,4588,5890,10151,10842,14388,7883,14046]),(412936,[11798,3610,16555,9319,5727,10064,9178,14209,6657,11554,13207,11862,10167,7613,15271,10808,8923,7550,10978,8069,8031,12547,7926,12711,10592,11851,9711,11629,12941,13201,13980,8510,8761,4891,8728,9672,9111,17074,8142,9808]),(397092,[11838,8012,9502,7211,10977,10770,8577,7890,10738,3302,4040,10880,12612,8877,14114,10698,16111,15045,14819,10301,8879,8007,8022,9222,5938,12774,7885,12677,11711,10428,6971,10025,9915,8868,11123,10664,9373,8283,6372,13641]),(402915,[11940,18587,7517,11917,6285,10370,12924,8894,13286,11252,8891,12026,14655,9719,12662,13363,8286,7318,12504,7419,10517,13155,10788,12189,5827,7419,9069,12273,5662,8819,10252,9044,4960,7206,11322,8056,10347,9102,10379,6714])]
private def n5_2 : LNR := [(411658,[9249,9343,8803,8362,10910,8699,11482,11223,11616,9679,8094,9186,13085,10992,9705,10211,9893,7986,9315,11508,11725,9764,8892,10375,10415,10965,10924,11079,11111,10886,11019,10830,10467,9492,10961,9811,11933,8657,10598,12413]),(373108,[10957,12313,11801,13618,10714,3794,12030,14497,7472,5560,8089,9399,9973,9466,6298,9439,7872,7235,9192,7766,10552,6330,7233,9369,12305,10002,10866,8574,3926,7164,5386,12405,14035,6911,8654,11836,10257,15441,7759,6618]),(393300,[12889,11589,11661,8698,4929,9878,10666,10234,16926,11558,7111,9913,7077,7396,7322,10683,8569,15301,4185,7981,8312,10406,8976,8334,15234,11845,9000,12061,5681,12374,10213,6211,8506,13908,11327,7349,6652,9069,9813,13463]),(387986,[8043,7581,3672,9476,11344,8481,6499,14293,10950,13576,12886,3939,6244,8886,10199,11744,2384,12219,11816,11646,8211,8423,13843,12105,6681,8967,6567,10042,9353,9392,12637,11442,8704,11716,10478,12742,8745,12852,5520,13688]),(409846,[8688,7381,11238,10190,13998,7312,11455,3540,8052,14579,13930,12618,12038,13100,4977,8645,11922,14290,8830,9518,12335,16475,10275,10681,12623,11829,8939,9412,10602,7241,6836,13258,7226,9804,9061,10640,10344,10384,4740,10840]),(380556,[8238,7548,7750,12340,11796,6961,6761,9541,6007,13374,6951,9659,13895,10252,13707,8180,8455,13959,6519,6999,6151,8978,12484,7248,12796,8952,10623,4671,12835,10555,12000,7165,9031,6681,14381,8748,12826,8364,13468,3707]),(417732,[5765,11651,9557,15230,13465,15825,17605,8243,8062,8860,9315,14294,8927,8434,10510,8360,9534,9066,9474,9467,6530,9155,9242,11829,10591,9666,9896,9096,12283,8069,15777,8536,14532,14216,8429,12592,6303,7305,10989,11052]),(386300,[15337,9557,12315,7497,8929,12407,3689,7366,6356,8681,9480,8749,8834,8903,10465,11968,8825,5205,8304,12988,9593,12233,9719,3087,9825,8761,9555,8249,10852,4223,11813,16736,9515,11601,11563,11594,6631,7818,14917,12160]),(410929,[13546,17908,7426,13609,5690,10827,12195,8347,14521,13643,8183,7894,10481,13953,12413,9817,9079,6618,15283,9004,6777,16193,10803,12005,5413,8167,9479,10422,9141,9713,6803,9297,8088,6518,9843,12465,12859,8639,11138,6729]),(386383,[12099,11558,11997,8729,7359,12179,3242,9269,6402,4754,10383,10215,7767,11531,8875,12753,9839,4946,9456,10536,10236,12476,10822,3962,10811,8791,10299,10021,7436,7954,15635,15786,9621,11710,12476,10228,10436,6205,8349,9240]),(411909,[6629,9753,12245,15502,9510,12279,14369,8490,11178,10534,10429,16463,13278,10198,10687,11005,10559,8161,8349,11334,7111,3833,10629,11800,9646,6027,8609,9873,12072,8367,13062,9541,12897,15598,7170,14611,6812,7080,7370,8849]),(401816,[12152,7344,11062,7872,4378,10454,8765,10309,4064,13449,15028,9975,11084,6192,13026,8833,12510,9692,8946,8060,9576,11694,5461,13438,11192,7415,11219,14021,10606,13180,13388,9742,14612,7236,3651,5744,12392,12871,10173,11010])]
private def n5_3 : LNR := [(406685,[10778,9190,9481,10684,10873,10466,10593,11368,10515,8903,9163,7551,9572,10938,11049,10170,9596,10618,9041,11623,13638,10461,9420,11494,11098,11461,10397,9916,11776,8314,10900,8535,10731,8315,9252,11297,9572,7501,9777,10658]),(385039,[9953,8182,7362,9421,11023,9574,9514,9791,5785,13394,5106,9034,13242,13159,11446,5682,6603,12646,10941,6224,8495,7792,14013,3295,12404,11997,10066,6101,12809,10749,12153,7984,10897,9658,9911,6836,12299,9652,15037,4809]),(407267,[4199,10486,12440,6438,13726,16487,7006,5020,15616,7780,10740,6699,10416,9908,10098,13146,10088,10591,11304,11354,11842,8940,9860,10682,13036,6639,14426,6745,11445,13869,8971,10874,10350,8898,8196,7010,10318,15778,8943,6903]),(388893,[7741,10079,3644,9586,11375,9164,7464,13035,8583,11990,13109,3668,8696,10528,12653,10142,5864,14090,6008,9408,4808,8476,13251,14179,6404,7848,7796,9702,9881,10817,8994,14035,8775,11132,11086,11198,9283,12624,7129,14648]),(405340,[8356,7935,6612,10787,10370,7091,11067,5280,8065,11457,12585,12948,11636,10998,5480,10140,14032,12341,12902,9797,11489,16084,11017,9743,15395,12410,9518,5951,8959,7039,7869,8965,5883,11463,12299,10283,10190,11445,5753,13706]),(383023,[10441,5549,12598,5477,4070,10282,12358,8170,6652,12919,12137,9139,9669,7673,12714,3094,10621,4582,11382,9180,11571,11335,7248,11394,4115,10561,9268,10696,11184,10956,13629,8855,12952,5931,9377,7883,7484,14654,11629,13594]),(430734,[6396,10468,11127,14298,14854,10376,14322,8476,11416,12742,7388,16358,8420,6599,11669,12038,12468,6874,10293,9724,7620,8415,13866,10720,8651,7086,11292,11644,11391,6056,14676,9298,16043,14481,9250,11900,10814,8856,9656,12713]),(406477,[15231,9100,14071,10636,9833,11529,5841,6094,7574,7137,12298,10728,7917,10986,11170,14192,7250,9746,10097,15509,6787,10308,5812,4563,9034,9590,12248,9655,8370,7240,13396,15763,8992,10080,13735,11471,9763,8297,13606,10828]),(398705,[12923,15657,8914,16008,3496,12295,10135,8601,13941,11850,10819,10913,11370,16230,8931,12169,10206,8141,13002,8557,8814,11311,11143,11969,6344,7151,7440,9032,7300,11549,8740,9389,5835,6482,4540,11329,10797,6486,11523,7373]),(395145,[14572,9225,13137,7565,8023,10231,5036,8447,2737,9162,8267,10640,9788,10181,7922,12889,8000,10642,11106,15493,8958,13727,9558,8794,12835,5013,10551,12357,7254,7494,14754,15634,9879,12567,11454,9464,6665,6405,11005,7714]),(432566,[5585,9089,11557,17141,12135,14831,14056,11652,9258,8046,9562,15605,10311,9165,9746,8742,12280,6439,8780,7928,5941,9723,13473,13177,9379,9059,9471,11596,13351,8701,16149,10386,12213,13841,9923,13785,10370,11038,10231,8851])]
private def n5_4 : LNR := [(401549,[8183,10538,9280,10153,11047,9126,11247,10627,11319,9895,9742,10637,9543,11391,11315,9078,9865,9809,9746,11344,12741,8655,9135,9734,10729,9091,10465,13477,9586,8946,11058,9721,9836,6682,11298,9426,9429,7829,10264,9562]),(386713,[4368,11777,11537,7590,7704,7953,8954,12433,4203,10427,11947,12044,4494,9482,8576,13143,11121,10483,8294,11397,12385,8724,10403,7930,5162,13499,13475,11179,11277,16366,5352,8138,8717,13024,7249,12075,8525,7745,10543,7018]),(384209,[4697,12391,10432,6523,9677,6511,11251,11903,6715,8383,11950,9060,6501,9398,9000,11137,11389,9265,9647,9828,8742,9389,8508,9280,6260,13396,15184,11547,13638,10622,7179,6909,4885,15434,6298,13100,7627,7716,15421,7416]),(364840,[9328,7294,13176,12217,11494,8047,14486,13894,7914,8262,7233,7555,11718,7866,5033,8263,8841,8503,7841,8360,10619,8603,5930,7396,7865,5871,11957,6174,5313,6277,4581,11881,13123,7728,8785,9163,10734,13258,11128,11129]),(415910,[10689,8083,9805,8140,9178,5270,9227,6457,3304,13522,11888,14584,13150,11315,6192,10200,12404,13398,14001,12793,12796,15459,10696,13802,16694,6667,7144,12345,8953,7196,9655,13432,8750,12711,7930,8454,11477,11172,6553,10424]),(408288,[10476,5328,10670,11959,8936,9851,7217,12277,7769,15192,6808,9614,15583,10141,12408,13505,9805,13012,10223,4084,9571,7898,13926,5505,12570,12536,10840,8885,13613,10877,13016,6086,9940,7442,12347,8802,12139,10957,11900,4580]),(409731,[9037,14302,13292,9445,6849,9906,9688,11307,15227,12849,5775,6831,7196,5403,10592,6728,12423,14989,4828,7330,11097,11702,7844,9146,13800,12065,9567,8609,5846,13570,13450,10743,8849,13663,11444,10014,10250,9452,10075,14548]),(379975,[13032,7361,10138,10295,11164,12567,7791,8440,9960,4863,6721,10563,10862,5473,13881,7269,15381,12183,14059,11472,7585,6354,10449,10227,5888,12778,7911,11178,10710,9721,2681,8798,9529,10349,13389,6166,12431,5779,3953,10624]),(394907,[13198,6677,12177,6723,2115,10228,11388,7769,8434,8642,15302,10965,9050,9948,12416,3200,10876,4299,12006,7808,9883,9073,7499,12457,7746,10061,10430,10636,12365,11734,12605,8355,12518,6879,10948,8398,7755,16368,13096,12880]),(414501,[9371,11807,9886,14804,13628,11763,13655,6938,11765,7548,10940,19178,11665,7212,8991,8339,7374,7875,7467,10986,7071,6293,7879,12055,9325,10580,8818,8330,12200,9480,14734,8675,14792,15358,9532,13497,8616,11059,7946,7069])]
private def n5_5 : LNR := [(408274,[10551,10843,11847,8829,10868,8421,10457,11255,11024,10315,12357,9502,10344,9678,12194,9171,11427,9257,8374,10179,11726,9241,11173,9107,9895,7312,10972,11017,12097,7971,9826,9796,10217,8859,11648,10863,10167,8581,9793,11120]),(376765,[11339,10222,9842,14048,12677,5865,11184,14132,9803,5953,7066,12468,8791,8837,5653,8139,8357,10885,12651,7108,10593,9379,5619,9785,6828,4668,14749,8086,3778,6449,6398,8661,13275,8284,8187,8337,11846,13318,11196,12309]),(401229,[6020,9622,10574,8358,6048,7746,12222,11616,9358,10209,13123,13645,5599,8526,10483,11115,7878,10801,10020,15168,8723,10765,9889,8324,7731,13492,16446,10590,10607,14219,4359,8160,6184,12524,7433,12434,9852,7727,16134,7505]),(404299,[8057,10927,10521,5297,12787,13301,6785,8028,14054,8469,7535,9729,10188,10588,10937,15501,12022,9947,12823,10855,13071,4848,8339,12707,13603,8619,9128,6136,13979,11811,9135,12044,8085,6450,6641,7648,5263,15286,12969,10186]),(381826,[11826,7514,3984,10738,11499,7151,12649,11140,10794,8489,15125,5188,8846,8066,12286,13382,5308,13525,8255,7744,8090,8120,12514,11681,3974,10104,5388,10707,7830,9500,13349,13722,5461,11132,7799,9155,10108,11073,8380,10230]),(403930,[9634,7486,12506,11545,8591,7280,10900,5880,8818,12622,14054,14216,15206,15150,4867,9296,11126,10870,12530,9417,11837,11685,11053,10826,15013,8373,5616,10144,8602,7978,7789,12060,5217,14050,6192,12078,8004,9130,5250,11039]),(393916,[15891,8732,12567,10285,11013,13946,5036,3372,5557,6069,9243,9791,9291,9590,7071,11985,7958,8723,6642,13343,8952,9928,6434,6836,9181,10304,11673,9436,8758,8485,14404,15312,9247,10763,15692,15118,8646,8169,11169,9304]),(413529,[13411,18933,6621,13145,4837,12631,12148,6680,13541,15525,6653,6646,10551,13560,10818,12867,12076,6085,12435,8812,7752,14884,10041,13008,7349,9129,9297,10534,10011,10395,7578,8044,9880,5173,10091,13256,12479,8315,10545,7793]),(378950,[12517,6338,8412,7583,10553,11538,6992,9099,9383,5015,4729,10752,10181,8087,11934,8144,15728,11236,14711,11758,7163,7673,10682,11337,7059,12777,5980,14682,11625,9441,2352,9131,12291,9940,13141,5346,12851,6792,3630,10367])]
private def n5_6 : LNR := [(414827,[9629,10339,12074,10360,9712,10231,10754,11080,11481,9759,11487,9280,10174,11597,10969,10378,7373,10449,9632,12835,12212,10172,7939,9362,9422,10509,9917,11137,11603,9407,10785,9654,10052,9159,11986,8575,11635,9027,10875,11806]),(370798,[11414,11784,11051,12631,11650,9347,13216,15050,6283,9322,6753,10589,8794,6575,5888,10428,7432,12315,10277,9796,11389,7351,5050,6413,6827,7561,11498,5967,6603,6390,7189,12067,11313,5236,6616,10439,9178,15465,7746,9905]),(379686,[10690,13458,11486,6987,8130,8404,11167,9776,16508,9574,6918,9811,8999,3646,9585,9174,7844,12260,5897,4610,12012,11423,10765,7152,14291,10187,6860,16276,5293,8966,12860,9208,5784,10853,9234,9142,7704,8562,9936,8254]),(388514,[6847,11359,11023,7816,11863,13844,7709,5041,13794,8392,9227,5077,9112,12758,8595,13257,10269,8723,13592,8758,14097,4528,9873,11331,12143,4338,8765,8217,11612,15388,8631,9759,11316,8837,5454,9122,8163,11243,9999,8642]),(410015,[11291,7421,4871,8999,8696,9737,7492,14283,8098,10930,15722,5284,9962,7652,10845,12578,10148,14052,8710,11632,7542,8885,13529,15686,8747,5782,11012,14391,7649,11161,13178,13480,12786,11399,6015,8340,13734,9555,7569,11172]),(412401,[7538,11224,7118,11479,9412,11332,16954,8332,10117,9979,8831,15603,8756,10666,11376,12832,12121,6036,6398,10925,7526,5669,10420,12201,11101,9263,8702,10151,13545,5690,14216,7934,16268,14577,12843,10849,8145,11402,6527,8343]),(384079,[16085,8928,9618,5552,11809,12348,4666,7687,6126,8513,8599,11142,6350,12640,9422,13085,8165,6100,7802,12932,8332,15364,10985,5398,11269,5809,12190,6563,7164,8782,13438,10296,11877,10250,13528,12310,6584,5778,10382,10211]),(423569,[14400,18710,6624,14321,6638,12859,11622,8596,11975,13705,8377,10096,10788,12915,12567,10815,10640,7109,12887,10731,8447,16521,12090,13050,6267,9923,8395,9280,7971,11905,6271,8640,8330,8407,9021,10831,11683,9973,12757,7432])]
private def n5_7 : LNR := [(407905,[8418,9851,9787,11312,11113,12246,10734,11427,9664,9715,9629,9298,9503,12462,11892,9155,10188,10260,9203,9959,12732,9908,8436,9934,10242,10222,10781,12393,11788,8152,10299,9029,8894,8606,10659,9977,9498,8321,10109,12109]),(373980,[8865,7636,11076,11259,6536,5722,9614,9294,6724,10821,8414,5385,12601,13352,12292,9806,7944,14156,11757,4188,12909,5481,13744,4640,12283,9416,7178,5579,11764,11123,12499,7673,12174,9226,9039,9809,11527,5322,11819,3333]),(394694,[10670,14072,12054,8224,6208,10382,8249,10143,12114,14034,9439,7752,8774,5371,10047,8488,11516,14865,3719,7838,8724,10945,6505,10793,16003,8679,10329,16130,4097,12173,12017,9140,10379,12757,6968,7361,10101,8678,8893,10063]),(424290,[8379,9503,15931,8255,12810,14250,6590,10175,15724,8869,10274,7818,10052,8804,9625,15414,12459,11008,11914,11028,9749,9479,11069,14718,14000,8248,11505,7437,14852,11440,9373,10906,8191,7606,7391,7845,7116,16161,11079,7243]),(379707,[14442,6431,11620,5430,8612,6847,8458,8102,8040,11110,12582,12197,8403,8520,12329,8255,8063,2935,9686,5341,8196,12743,6289,12088,9550,11942,6827,12832,12901,12063,11284,3658,11673,4749,7748,10723,9809,14042,10503,12684]),(427979,[9087,14009,11005,14866,11576,13321,14794,11294,9544,8985,11286,15786,11227,9079,8796,13473,10410,6309,11384,8738,6112,7682,11631,8140,9827,9942,8662,8087,12630,10020,14738,5916,15672,18131,10489,7604,8590,9143,8371,11623]),(391782,[15144,10326,11979,7199,8938,12300,4069,8883,6136,6759,11243,9250,8279,9399,10382,11913,9617,5631,8543,10979,10368,12292,10778,4603,9380,7388,10382,9107,9031,6015,13315,17713,11063,11812,12715,13136,7949,5490,12635,9641])]
private def n5_8 : LNR := [(417439,[11255,10335,11211,10358,11377,9357,9753,11478,11187,9848,11337,10185,11643,10283,9180,9472,9865,9657,8439,10230,11472,9448,11363,11880,9843,9395,8877,9440,11402,12131,9998,7878,9234,10841,12410,10421,11988,9121,10940,12907]),(393961,[12257,11367,9797,12149,10615,9924,15397,15490,7062,5062,10757,8325,9946,8485,6297,10943,10725,9785,10747,5756,9853,8562,5984,8031,12292,6632,14869,6939,5355,8125,6068,11723,12555,7254,14190,10458,11277,13831,9160,9917]),(377001,[3001,8869,6027,8093,7731,8443,8686,11174,8395,9471,12082,11806,6959,11309,7475,10048,12459,9567,8653,12225,11662,9179,5711,8049,4836,11681,15399,11463,9725,14272,8604,6676,4548,13112,12271,14169,8015,8455,10357,6344]),(418262,[8234,9242,8433,9958,13414,6944,9814,7141,8540,13275,14026,13766,11761,12318,8729,7423,13506,12002,12352,11772,14274,16655,7267,11812,14748,14947,6234,8790,9107,4074,7042,11759,9177,12986,8829,9141,10134,10348,8558,9730]),(392161,[9560,6302,7899,11396,9018,7841,8339,8684,7930,13425,5782,9592,14091,9191,9955,7959,7261,11873,9963,7995,10518,6968,14879,3022,10445,14130,9794,7728,14477,7639,11270,9263,12621,8258,12046,8036,14428,11667,16351,4565]),(389414,[9829,11492,12427,7194,7200,7610,10721,10613,19884,10429,5652,9245,5895,8695,8794,5470,8812,14474,7743,9043,5813,10053,9557,6514,15502,10856,8052,12128,3241,11350,12726,8045,9284,13111,8855,11303,9030,11814,9850,11108])]
private def n5_9 : LNR := [(410199,[10000,11731,11422,11836,11583,8315,8996,10617,10837,8658,11407,8964,10562,10643,9784,8864,9492,10591,8619,11829,12124,11589,9913,10899,9119,9480,10028,10984,12283,10114,11022,8258,10208,8841,12801,8406,9167,9745,10086,10382]),(378882,[13586,10027,8892,13235,11313,5949,15500,14922,7135,6735,7327,10050,9205,8539,4553,10336,8459,7495,8737,6863,9429,8754,5079,9981,11580,8048,10958,6945,9055,11046,4359,13069,13024,7302,11048,10668,8133,13793,9463,8290]),(407672,[12812,6489,3014,8796,10645,7058,8922,12452,13447,10149,14293,5916,7209,8680,7486,11319,6256,14396,10585,9813,10007,8259,15380,12349,4862,12674,6633,12257,9448,9599,12190,13937,12082,10430,7968,13868,11958,12305,9619,12110]),(407801,[9567,11781,8183,8944,11805,5509,9760,5869,6694,11655,13228,13974,11983,14087,9635,6365,10545,9003,11845,10397,14413,11487,10572,8141,16245,11882,7984,9275,10416,6985,7954,12528,5367,11942,8137,12214,14044,12499,3462,11425]),(368987,[6435,7343,7349,10922,9082,7465,8148,10461,5415,12973,7766,7768,15393,10620,11531,7399,8815,13961,8575,8479,7247,5476,13887,6425,14290,9724,10617,5146,10926,7157,12386,6096,9913,6034,11528,9655,11904,6635,14275,3766])]
private def n5_10 : LNR := [(410384,[11166,10718,11051,10561,12473,10071,9522,10214,9858,8159,10804,10215,9129,12731,10968,9702,8933,10965,8726,8990,13413,10486,11339,10388,9869,10071,9512,11503,10541,11376,9723,8106,11757,9406,11511,9449,9587,8023,9552,9816]),(390116,[3021,10991,11546,5934,12594,13845,6809,3274,14468,7432,9405,7458,10000,8106,9864,14350,8293,8667,13287,9908,13629,5590,11915,12159,12435,6910,11304,7589,10536,11303,6560,11735,10878,7392,7691,7168,9415,15931,12792,7932]),(385732,[11087,8916,2543,8991,11484,5726,8585,13610,10511,11634,14104,4846,6692,9796,9616,13759,6982,12546,9904,9466,9701,4676,12808,15335,6231,9939,5513,9849,7063,7323,15620,12187,8295,9378,7051,11626,10669,9402,9451,12817]),(404017,[7829,9574,9357,7840,11431,6780,14580,3936,6827,13389,14313,10095,11151,13537,4057,9878,13198,10833,10181,10941,11567,15539,9721,10569,15302,12408,6889,11341,10984,5195,7772,11982,6661,10176,8885,9784,11078,9061,7440,11936])]
private def n5_11 : LNR := [(402836,[9605,9616,8701,8806,11471,11284,10511,12393,11294,10122,10059,8413,13525,11000,9458,8533,8490,8079,9548,12738,9777,10905,9787,9290,10163,9153,9923,9066,11526,11401,10246,9154,9106,10109,10909,9396,9008,8989,9883,11399]),(379045,[12224,9251,12545,12008,14312,8624,13944,15703,8023,8857,7222,8319,9101,10495,4702,7385,10474,10191,8690,4566,10333,9686,7438,9067,8893,5069,14800,7057,6416,7390,5817,13167,11551,7397,7812,9337,10448,12946,7879,9906]),(383112,[3537,12094,11060,7315,9496,4989,6019,11573,7014,12771,10053,11519,5647,11715,8651,11641,11417,10352,7658,10549,9016,10586,8534,8902,2989,12112,16137,10141,11788,14277,6776,7285,6647,15485,10662,10485,7985,8166,12010,8059])]
private def n5_12 : LNR := [(395512,[8628,9890,9719,10571,11311,10625,9053,10419,10843,8550,9833,8891,12468,10164,9196,8172,8757,8999,7704,10478,9236,11463,8864,12095,10522,11764,10987,9586,11342,11544,11799,10339,8585,8635,9859,7883,9915,7831,9044,9948]),(377644,[11781,7826,10070,13328,9753,9842,13718,15876,7519,8652,6679,8836,10497,5457,3631,11219,7834,10250,7618,6328,10502,9953,8167,10638,10887,8537,14446,5486,6538,9037,2206,10757,12523,7726,11146,11020,9602,12566,7227,11966])]
private def n5_13 : LNR := [(400703,[10241,8866,10920,11024,11678,11910,11946,10422,9526,9014,9649,8749,9311,11426,10988,10099,9023,9788,9740,10550,12750,9631,9332,9251,9924,12292,9852,9137,8830,12382,11450,9529,8979,9519,8852,7495,8933,7620,9771,10304])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 40 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9942 3953734560 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9942 3953734560 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9942 3953734560 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,1,3,4,5,6,8,9,10,11,12,15,16,17]
private def cSh6 : List (List Nat) := [[11,0,1,0,2,3,5,6,7,8,9,7,11,10],[0,11,1,1,6,2,4,5,11,7,8,8,7,11],[1,1,11,0,4,5,2,3,9,10,11,10,9,8],[0,1,0,11,3,4,6,2,8,9,10,11,10,9],[2,6,4,3,11,0,1,0,2,3,4,7,8,9],[3,2,5,4,0,11,1,1,6,2,3,11,7,8],[5,4,2,6,1,1,11,0,4,5,6,9,10,11],[6,5,3,2,0,1,0,11,3,4,5,8,9,10],[7,11,9,8,2,6,4,3,11,0,1,2,3,4],[8,7,10,9,3,2,5,4,0,11,0,6,2,3],[9,8,11,10,4,3,6,5,1,0,11,5,6,2],[7,8,10,11,7,11,9,8,2,6,5,11,0,1],[11,7,9,10,8,7,10,9,3,2,6,0,11,0],[10,11,8,9,9,8,11,10,4,3,2,1,0,11]]
private def cU6 : List (List (Nat × Nat × Nat × Nat)) := [[(2,11,13,20000),(2,11,13,20000),(5,8,12,20000),(5,8,12,20000),(6,10,11,20000),(6,10,11,20000),(5,8,12,20000),(5,8,12,20000),(6,10,11,20000),(6,10,11,20000),(2,11,13,20000),(2,11,13,20000)],[(6,7,9,20000),(6,8,13,20000),(6,8,13,20000),(6,7,9,20000),(6,7,9,20000),(7,10,11,20000),(7,10,11,20000),(6,7,9,20000),(4,9,11,20000),(4,9,11,20000),(4,9,11,20000),(4,9,11,20000),(7,10,11,20000),(7,10,11,20000),(6,8,13,20000),(6,8,13,20000)],[(5,6,9,20000),(5,6,9,20000),(5,7,10,20000),(7,9,13,20000),(7,9,13,20000),(5,7,10,20000),(4,8,13,20000),(4,8,13,20000),(5,6,9,20000),(5,7,10,20000),(5,10,11,20000),(5,10,11,20000),(5,6,9,20000),(5,7,10,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000),(5,10,11,20000),(5,10,11,20000)],[(5,8,13,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000),(5,8,13,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(380117,[9683,9428,9368,9805,8185,11991,9497,11093,8499,7270,8124,8376,8842,10111,9542,10624,8542,10774,9751,11014,7713,10422,8910,7373,10821,9446,9905,8538,11695,8866,10162,11124,11283,10268,9362,7032,9697,8365,8139,10477]),(338826,[7472,10121,6771,2640,11448,5356,6058,10489,6666,5974,13865,6585,10904,8060,2249,8826,8220,7428,4200,8111,8074,10644,12533,4962,12156,9390,7527,7262,13234,10156,5653,8839,7374,10560,9421,12797,8520,10724,8816,8741]),(397258,[7452,5488,10335,5684,12546,5779,14280,9224,10905,13353,10380,7756,13487,14853,9408,9057,11130,10609,10101,18539,9811,11957,8958,7833,5753,6623,8541,12989,7916,8928,14012,13454,6434,7286,9716,9472,11289,9334,8711,7875]),(357571,[8682,11185,8012,3455,10657,5753,6676,10754,7290,7667,13369,5688,11827,7506,4106,11193,10381,11196,7755,7562,10382,7414,5646,4105,10857,8852,6146,9238,12839,13462,5738,9878,7935,10901,8696,12982,10132,8579,13042,10033]),(368566,[13269,8199,9027,9323,8390,12194,4331,6765,12151,14164,4819,13608,8330,10599,4301,12256,15474,5667,7800,9999,9849,6427,10125,7592,10978,8500,8345,10647,9472,4588,8013,7055,8645,7475,11801,8758,13206,8459,7484,10481]),(380677,[11963,6704,13190,8283,10907,15120,14278,12487,8520,12143,7478,10045,10395,11957,5664,4288,7734,12961,6587,4016,7865,8106,3968,12215,10968,12936,9972,10480,8447,11478,6934,9830,7619,6775,11312,11351,5076,13832,7251,9542]),(370794,[7536,11831,5128,7360,4750,9476,2757,5931,10738,8919,10385,11210,12458,6738,9071,7101,9911,13122,14006,6382,7297,16160,9674,15672,6412,7952,13760,6218,11116,9689,10331,10635,6288,7788,8171,7584,8861,11729,10185,10462]),(384540,[9389,11383,16911,8718,8341,5915,12100,11602,9366,9375,9414,12692,9072,7637,7324,9016,10817,5543,15699,5986,11892,8594,12852,8263,8024,9913,7572,10649,8584,11431,13080,8544,11059,13900,8937,6725,4117,4416,9469,10219]),(366676,[4953,1784,4069,9087,10858,12587,9149,12271,4759,9473,6401,6330,5828,5484,12553,10981,15634,9829,13006,7589,13194,9371,11553,13319,9714,7168,6708,10030,8950,8506,9226,9985,10113,10942,9075,11554,7260,12539,9075,5769]),(375380,[16152,8120,8409,11384,5235,5543,8223,10156,15390,8849,12226,8312,4133,8536,11386,10690,5608,14232,9108,10625,7723,7309,9565,11365,9196,11084,4835,9050,5690,9314,11616,6703,10363,13939,5890,14840,9850,8291,6739,9701]),(396282,[1251,11174,10417,10284,9111,8958,7826,11981,15082,12144,7916,11213,6343,13751,12136,9173,5560,7614,6582,11921,10793,6109,10769,13760,9625,8800,12769,12032,12444,13120,4907,7542,11094,11510,6548,7329,11787,9376,14706,10825]),(382745,[7622,7973,9167,8773,13104,11288,8764,12030,7441,6337,8224,4370,6401,3671,14279,11746,12718,10348,11360,4608,9596,8818,13786,13831,8400,6579,9907,12229,5685,8942,6400,13616,11651,8998,13626,11796,12749,10892,8173,6847]),(354457,[6298,11898,5758,14868,9482,8379,10894,5447,9804,6220,10400,4095,10890,7283,8394,7799,8883,3148,8848,10421,7643,9844,4000,8250,7436,13792,9857,12386,3648,6118,10798,9440,12348,9534,11944,7682,5963,10299,12879,11387]),(345789,[12726,8475,11885,15315,10949,6481,9704,8190,5930,7723,4361,9611,11867,6580,7774,9052,3441,7011,8084,12109,14540,8950,7808,8669,7002,5695,7490,2310,10909,7544,7747,9103,8768,5755,7776,10593,11956,10059,10587,5260])]
private def n6_1 : LNR := [(373532,[9483,8473,9132,9710,8782,8813,11471,10408,9884,6755,7705,8493,9758,8889,10749,10597,7820,10780,10737,10931,9921,11258,10397,7686,9972,9515,9511,8471,10023,7503,8274,8770,7547,10029,9740,6463,8886,9141,11452,9603]),(381096,[9252,7248,6237,3869,12391,7653,10685,10351,10397,11861,9612,10580,9682,15266,8953,13107,8446,9698,11109,12316,9752,8889,6601,8716,696,6193,7151,13449,7832,8622,13020,15066,7530,9416,10417,8036,12486,9137,6961,12413]),(373335,[6250,5011,9038,6626,12312,8202,8583,9776,8794,11235,10634,11614,10052,13641,9877,11515,9598,10873,7697,14195,9474,10250,5910,5730,5039,5645,10139,12346,6746,8901,13820,15735,6167,11065,9545,7243,10052,10850,3646,9509]),(358997,[7256,11190,17741,6263,5910,8171,9850,11215,11090,10531,9349,12248,8229,7604,8292,8413,8529,4649,12297,5822,11895,9210,9915,7979,6942,9070,8533,9033,9585,8493,9310,8197,11328,14916,11970,8177,2332,7642,4713,5108]),(380581,[12682,11207,10476,7465,6782,13077,8929,8653,15379,13777,6225,12107,10303,7231,4065,11412,14633,5645,6866,12142,8586,5636,12246,7692,11422,8148,8939,8971,8760,2816,9045,6168,7942,9566,11220,9228,13210,12093,9220,10617]),(395842,[12209,14764,3993,10041,14457,11247,14836,5171,6730,14769,12978,13127,7881,8922,14283,8455,10638,10015,12526,7072,12229,9343,13107,8316,13356,12793,10080,7808,7334,10595,4548,9508,6767,8002,6318,9062,8906,7594,4964,11098]),(377355,[9072,12185,9743,7864,9371,12705,1403,5230,12644,9118,7460,10507,9588,6578,9563,8566,9792,11652,13546,10734,6796,14706,8022,14871,5925,9466,12403,8146,14548,11172,10212,10847,6260,5262,7917,8623,5185,10410,8014,11249]),(374636,[8153,11817,7023,14250,9428,7540,7555,10419,13332,10632,11678,7028,7243,8304,9238,9734,8481,5032,9608,9454,6478,12432,9058,4860,9381,9875,11111,10879,2504,10256,11952,11944,15837,4472,8652,9538,4031,9745,14943,10739]),(389171,[5912,7678,7504,11830,14146,11878,8162,13062,6734,12826,6453,3006,6312,4177,12692,9114,13855,10088,12215,6279,8051,7736,11829,11487,9512,7524,8518,9665,11976,9210,10007,12359,11435,15103,11615,11745,11070,8931,11412,6063]),(382630,[11768,5878,8743,10907,7412,9041,8280,3169,14052,5716,12085,7166,9763,9783,13091,9819,6811,14835,7773,9330,5724,3867,12327,10791,11327,13885,6883,9452,9482,8460,15036,9195,11066,13099,7793,13068,11202,7201,6885,10465]),(371416,[12647,6425,12672,13589,6243,7938,7849,5169,10305,6089,14885,5790,6829,8831,9303,7734,8343,14706,4345,10218,7841,9867,8834,14537,6789,15792,4731,10884,6997,8074,10501,6387,9858,13614,8341,10855,11036,6107,7238,13223]),(356113,[7891,3759,7093,11085,10494,13563,8439,13757,2854,10653,8677,5850,5728,3856,12741,7849,15116,8472,11099,9677,7770,8110,9612,12045,7816,6376,6276,9172,8718,8836,8851,9849,11047,10771,7523,9893,9032,10216,11219,4328]),(343899,[4752,14475,4730,12573,6114,8945,10212,9744,11512,8662,9002,6045,8769,8792,11186,8743,9088,7104,8181,8980,7743,6644,5504,6305,6245,10983,9233,11863,2061,9430,11072,9079,10898,1310,11342,10727,5893,8171,14482,7305])]
private def n6_2 : LNR := [(352005,[9065,9703,9870,8480,9121,8805,9738,10338,9040,8814,8320,7578,7353,8786,9176,7109,6751,11561,10442,9211,7462,9439,9487,8146,9408,7997,8440,6326,7986,8939,8809,8471,8210,9033,11235,6911,9902,9311,8574,8658]),(352921,[7062,9327,5672,3955,13166,7269,7394,11293,10440,8640,13746,7444,11122,5434,4427,10549,6274,9336,4995,9055,10187,10491,6352,3907,10329,13840,7432,8434,13920,10866,5245,6873,8138,9487,7162,14101,10254,9215,11370,8718]),(386003,[11138,12168,6009,9787,9722,7229,13290,3889,6078,13758,12175,11662,10375,7955,15376,8624,12777,10511,13559,9677,9357,8269,10469,4174,10940,14344,16591,8301,8534,9252,4279,10138,7975,9163,8332,8852,9612,8446,5537,7679]),(390945,[10106,13128,8093,8847,7724,9888,1569,5998,10060,11391,9631,14459,10536,4888,8914,7190,9778,13283,13605,9285,6280,17980,9841,15890,5435,6496,11675,9302,14405,11347,12026,8488,8810,8641,8997,9805,6321,9466,9857,11510]),(381015,[13237,8223,10551,8524,7767,15004,8907,12614,15554,10542,4768,14234,9436,5986,6011,9697,15378,4340,5959,12038,6722,6927,11077,7189,10299,8427,9462,6804,10787,4685,7465,7616,7082,10411,11973,9538,13775,8769,9832,13405]),(378526,[11467,9554,13936,9903,9562,11645,15118,9532,6993,10473,5522,10564,11660,13995,4715,7203,11323,15143,5035,969,8543,10902,6012,9282,8298,10447,10481,10906,9184,9532,7588,8585,10518,4734,7561,12168,6032,12035,9289,12117]),(397840,[2661,8058,10838,10229,9089,6937,8626,9586,11478,10487,10191,12080,6430,16040,12150,8136,7907,9251,12172,8814,8658,6215,9910,13882,12950,8308,12763,9661,10655,12698,4925,7878,10465,10768,6736,9769,14107,9363,14926,12043]),(369050,[14083,8345,12217,13128,12235,9052,7335,6247,6470,5096,5324,8619,11100,8690,8403,10819,6432,4983,8641,9568,16288,8455,8665,9151,7919,6917,13465,1308,10350,12125,12275,11542,10848,7943,6952,10110,11084,7814,9970,9082]),(352750,[7359,10376,5850,18690,8726,8240,6980,10157,11858,8637,12656,6222,9981,10190,7653,9182,9466,3012,10629,8561,7205,8517,6526,5890,9466,7997,9854,11962,4369,6852,12462,8898,9458,3969,11555,8733,3351,10447,11151,9663]),(372594,[11363,14032,10916,13362,8563,8687,10113,8528,3106,6000,4153,11543,12933,7881,11058,11392,3788,6053,6581,11783,13849,8023,7395,9489,8963,5448,6349,4919,10280,9382,11367,11708,12520,10490,7009,12584,12025,10616,11227,7116]),(375427,[3545,7960,11113,9011,8118,5108,7554,10527,10012,9169,8054,11862,6068,15048,12696,9320,7973,5748,6876,10727,10498,6433,9727,14834,14660,9674,11973,10747,11122,13677,6200,7801,7563,8282,7720,4092,8958,11885,12571,10521]),(388717,[13959,7676,9786,10893,8307,9976,9143,4144,13835,5800,14786,6759,5122,6238,12130,12476,7909,13814,4591,9387,11871,6664,13032,14794,12722,9772,4763,10617,4551,11727,9853,10706,10015,11129,9918,12767,9953,11309,4832,10991])]
private def n6_3 : LNR := [(373753,[9595,10069,9537,8686,8275,9470,11236,11514,9326,7816,7365,6990,8269,9968,10484,9954,7901,11523,10663,10620,9056,10156,8337,9014,11278,9943,8827,8890,11319,6704,8542,10248,10228,8554,9873,7574,9602,8307,8346,9694]),(415934,[13285,7820,10910,9456,12718,14501,13370,11520,8089,11476,6917,10733,13388,14416,6038,4531,10617,13733,10198,4346,9460,8140,8017,10501,11516,13367,11522,10576,9060,12689,10523,10400,10111,8965,9580,11444,5643,13641,10734,11983]),(364810,[11491,13270,3285,11254,10606,7564,13842,3583,8575,15156,10315,11764,8030,9807,14743,9825,11495,8385,10259,6762,7075,9975,10918,5010,9292,12997,10558,6978,9023,10749,3663,9206,6148,9716,9202,8237,8141,6428,4188,7295]),(382486,[5735,11304,16400,8237,4747,5741,14948,11245,10925,5814,9179,13771,11359,6400,8426,11150,10525,5161,12409,6340,11259,11036,13829,6955,5977,10057,8802,12289,11470,10559,12656,8273,10401,12979,8641,10267,5506,6170,7670,7874]),(378036,[13501,11562,8325,6873,7992,10436,6617,8729,11632,11091,5275,13547,7789,9621,3437,7441,15691,6009,9481,11744,10091,7300,12287,8436,14762,7295,9878,11689,7237,3107,9284,8767,8158,7354,9711,11604,14199,9183,9477,11424]),(387378,[12900,5984,9168,14329,5133,9870,8200,5731,13401,7302,14098,5796,7114,10410,11080,8113,7154,16079,7949,10573,12703,5772,13575,9446,7719,12290,6470,9477,8478,10474,13513,7283,8223,11458,7906,13616,10256,9278,6114,12943]),(366497,[2009,6706,6576,10287,8258,6862,8927,9257,11466,10010,5898,12792,4989,13489,9310,9314,6845,7210,8790,10207,11373,7299,8599,13955,10871,7741,12709,10140,10303,14476,4958,3266,11914,10157,9500,6280,10473,8522,11925,12834]),(365469,[14211,10687,12906,13207,13295,6912,5814,10583,7197,7998,4069,10366,11313,9938,10001,9233,4965,3301,7030,11997,12512,10395,8073,10747,8820,7565,8162,831,8267,11910,9658,10688,12563,7660,6854,11936,11852,8022,9043,4888]),(373237,[8984,9557,9408,13332,6753,8838,7850,8094,7717,10762,14367,6477,8156,9926,10138,13337,5931,3683,12017,10896,4966,9832,9844,7557,11536,9950,11572,11343,4637,6415,10770,10906,10654,4262,11337,10260,3783,12379,15485,9526]),(378778,[12446,12672,13582,10237,13821,8847,7200,7624,8138,5402,7942,8722,12410,8363,10578,12199,4918,5257,9015,7640,13169,10584,9841,11387,8269,5573,10146,5745,7078,12092,9917,9777,14347,4955,9169,8594,16554,10808,7425,6335]),(363462,[2085,6618,9493,11092,8238,5584,9344,7157,9222,6984,9796,11658,6395,12186,10161,4351,8168,4759,6377,8378,12211,9228,6104,15032,11242,11501,10972,10349,9948,9856,5851,7052,10001,12774,10627,3788,12912,10514,11979,13475])]
private def n6_4 : LNR := [(371383,[10058,9521,8398,10393,7595,9432,9004,11115,8011,8567,7944,7566,9362,9615,9848,11105,9884,11374,8751,10047,10295,10349,8863,9681,10780,7969,10130,8428,10036,9829,9414,8773,10691,9500,9081,4955,7777,8052,8501,10689]),(370242,[8021,10816,6008,5152,10932,6761,4004,15207,9862,9769,15425,7550,11479,7954,4586,8229,9363,10289,5770,10056,10561,8517,8877,8584,14545,10608,7914,8876,10648,11884,7075,9966,12659,7935,10593,15303,8956,3798,9319,6391]),(383931,[8447,7132,9499,3877,12115,9072,14809,6140,10548,10199,13045,9244,11929,13085,10718,9336,6839,11643,9311,15302,8384,7311,6408,8496,6555,776,10372,10868,8834,7269,12470,12515,8219,11883,13436,8559,9436,8333,10232,11285]),(372957,[7650,10576,5400,4695,11144,8334,6127,13302,6151,7570,16076,8315,10730,6226,4706,10414,9859,8673,4626,8981,11405,8820,9351,5125,11711,11873,8688,4611,12922,13324,10996,7670,8393,10637,11174,13702,9972,9954,11319,11755]),(386855,[14467,9223,10993,8333,7233,13741,6611,7658,13408,9686,8225,12983,9806,7787,6629,13082,14940,6909,4253,10149,10701,7881,13049,9157,13474,6575,10031,13465,4233,6874,7324,9911,5529,9149,11686,8234,14424,10142,9004,9896]),(389846,[12586,6807,12401,13244,11235,11721,13974,10671,6635,10225,9191,8043,10664,12893,3695,5267,10301,11677,5026,5610,6255,11014,4942,14518,8823,16896,8643,9964,6523,9242,8149,10455,10568,9907,11982,10528,7651,10106,10415,11399]),(371810,[10937,13147,4942,11235,9793,10890,17743,7496,7994,9167,13211,12959,9426,8423,13268,8483,11878,10106,12103,10550,9866,9785,10346,5868,6919,11952,11080,7394,9664,8251,2533,5049,7180,8511,5640,9203,10159,5682,7356,5621]),(371539,[6674,5745,7978,10309,14316,12198,9234,12614,4368,11119,5645,4127,3791,3576,11359,8843,12464,9521,12209,6866,6867,8462,13922,10701,7994,8037,5990,10767,10357,9832,10111,12676,8963,12208,11069,10262,12417,9041,12065,6842]),(360509,[11010,7523,11869,11115,8611,9694,8876,6671,11888,4194,9811,5577,5553,9361,13468,8509,8150,11651,7581,9560,6111,7251,8813,10148,10064,10318,5271,10418,9653,6820,11809,5760,9544,10962,3538,15726,9953,8074,3959,15645]),(374208,[2630,9277,11577,8351,7869,4662,9819,10264,12664,10225,10335,10163,5107,14710,12174,7572,8539,7051,8464,7859,10408,7172,8035,13253,13151,8645,9803,10642,11403,12086,4605,8441,6487,9278,5873,5649,13887,12195,14482,9401])]
private def n6_5 : LNR := [(383723,[10917,10344,9255,8898,9272,11324,10411,11475,9300,8367,9608,8004,11368,11271,11093,10713,9255,9368,9171,9761,10155,8988,11432,10357,8806,9483,9145,10155,11275,8768,9861,9031,8380,9250,7421,7033,7599,7752,11388,8269]),(388976,[9879,5149,10170,5873,14862,8315,11356,7631,7912,10445,12011,9067,7981,12217,8706,11384,10146,10308,8857,13236,12878,7298,6497,9212,5684,4399,14408,6439,7671,9722,16211,14602,8245,10546,11298,8462,9379,6911,8493,15116]),(375434,[6276,5695,7290,10223,12952,4644,11739,9579,10828,11226,11590,10865,8909,12611,10103,12356,12581,11890,6332,14162,11101,7940,4523,7523,5889,2121,12116,10264,9225,8128,14897,12707,8715,10509,9933,8050,6566,8190,5672,9514]),(365923,[7838,9939,12805,8651,7527,4501,12529,7811,9032,3913,10285,10333,11331,7102,5151,6701,10622,2546,11788,6981,12213,10364,9121,11691,5519,13617,9071,13139,8582,7759,8688,8586,13426,16872,12622,5954,7896,7869,7731,7817]),(384798,[13433,7987,9809,8499,8126,13360,8834,11771,12859,8159,6455,14751,11199,6006,8507,8282,16402,5919,7692,14266,6323,5738,10383,7294,9198,9940,11535,9684,8968,6063,6626,6273,8193,7885,11700,9738,16496,9942,10042,10461]),(382122,[10837,12981,11931,11193,8171,11872,15209,9402,3500,8399,4734,10596,9044,12790,5481,6802,9590,16045,3780,3769,7206,8667,6184,8764,8788,8836,11633,11344,8098,11123,9352,10004,9552,8368,9795,12905,7621,13233,12214,12309]),(359662,[4317,11226,10752,15253,8715,11198,8481,7176,10344,8640,12645,4661,12163,7405,9149,8684,8141,4430,12137,11021,8454,11106,5493,3243,10396,10407,7588,12256,4127,9237,11748,7948,7902,2864,10125,7922,6225,11962,13701,10420]),(364078,[5340,3175,5377,8163,12527,12375,9658,10980,5680,8658,4990,4313,4411,4223,13072,9821,15637,10467,13229,8171,12012,9229,10135,12155,10133,8546,5207,10004,9477,8153,7999,11886,10582,9789,9370,10931,10663,12703,9584,5253]),(380720,[16222,6691,8298,12684,5940,7885,8369,5043,12717,6841,11831,6176,5170,11659,11517,6638,6469,14445,10181,9523,10491,7815,11288,8824,8715,12197,4120,10590,8878,9159,12716,7207,9616,12622,7361,13601,11384,9545,7611,12681])]
private def n6_6 : LNR := [(366286,[10776,10785,9112,10310,7572,9587,8148,11413,9168,9090,9527,7375,9843,12221,10192,8509,11320,8424,10071,10498,8960,9239,6664,9214,9458,9039,7507,9170,8965,10096,10066,9020,8503,9251,8242,7640,8382,7446,7252,8231]),(390326,[7078,14032,8049,6845,13763,8748,5433,11351,9257,10094,12848,4275,12111,6320,4716,10206,8903,12064,5358,10750,10876,9566,8208,6001,13655,10375,7324,10404,17525,11912,6819,9019,11353,14314,11245,12933,10123,8015,11367,7091]),(362325,[10286,16408,4983,8615,10819,9131,13088,3896,6669,13471,9617,13002,9194,7421,14891,8804,10652,10586,9981,9824,10629,3457,9398,6525,5318,14901,10371,6163,7688,7946,4949,6726,9239,5760,9768,8758,9441,5974,9788,8188]),(382433,[10064,11722,10218,8033,8673,12077,2452,5579,8031,9950,8013,13849,9455,5669,10239,9816,10356,12391,10753,10719,6364,14954,9577,15181,8130,7215,11074,10984,15427,10603,12176,9602,8089,3384,8941,9580,3221,11438,8459,9975]),(384024,[6903,11405,16872,6345,8876,6593,10173,11924,9456,4473,11445,10354,8992,6823,8285,12806,9073,6172,14750,2070,13736,11838,10551,11804,7924,9502,9170,13708,5063,11386,8754,9513,12897,10682,14510,9240,10039,8057,2683,9177]),(383663,[4332,7628,9807,10467,8013,5718,7546,11405,12821,13781,7665,10664,6699,14892,11701,8771,6036,9015,8779,9686,12209,8942,10620,13091,9502,7401,10070,13796,10819,11279,5540,4681,9160,10103,6839,5202,13194,11385,14620,9784]),(363498,[15209,7368,11966,13245,12619,5984,6439,8199,7217,7913,4938,13164,12701,9682,10255,9474,1988,5931,5737,10085,11594,11003,9989,8955,8889,7251,8923,3649,9278,10908,10858,10668,12506,7759,6973,10992,12929,10792,8512,956]),(351441,[5453,10265,8381,12210,9873,12185,7211,7957,11673,7378,9957,6592,7068,7817,9362,8477,6136,3794,7630,10731,1453,12145,9831,3776,10059,11774,11724,11881,1613,8826,11834,10294,12386,6200,8878,9704,5029,9576,13960,10348])]
private def n6_7 : LNR := [(367088,[10687,8042,8895,8672,6305,10731,9594,9399,7673,9183,9935,8435,9957,10429,11020,10058,8356,8528,8877,8555,7826,10233,9873,8560,10964,8035,10149,7801,11579,6596,9055,10126,10501,9799,10168,7039,8380,8154,9877,9042]),(406370,[12627,10220,12303,10607,9209,13044,13733,12948,6179,12184,7985,9982,12470,13497,6859,7952,9287,15067,8761,4597,8456,8995,3447,11842,11205,11614,12474,12949,8209,9773,10979,6555,9513,6543,12141,12785,7749,13196,9850,8584]),(395070,[11687,14818,4152,7968,13789,11087,14627,5115,8511,12139,14095,12988,8380,8557,15143,11395,9825,8245,9735,7502,12480,10062,12524,9949,12350,12400,10789,9548,4804,12011,4544,11611,7584,8044,9410,7195,8937,7682,6203,7185]),(381222,[10778,11894,9184,10200,7454,9901,4778,5645,10465,11149,11780,10048,10128,4263,6965,7821,10418,12073,11628,11839,6341,16948,7643,18452,3740,8901,9123,8310,10856,8078,9567,10536,7015,11258,8901,9603,7082,8869,10334,11254]),(369219,[10803,3506,10370,10395,7155,7929,6924,3925,13400,6930,11382,8214,8484,8347,14207,8638,6476,13449,6416,8761,6554,4990,11903,9093,8965,15507,5885,12599,9897,10178,14280,7574,11157,12148,6119,11613,10744,9267,5839,9196]),(375186,[4827,7581,8347,12687,7748,4444,10466,11326,8745,9496,8861,13173,6641,13064,10697,8602,5976,5148,9042,8726,6404,8011,9076,14297,11828,6065,8918,11741,11814,15391,4437,6280,7317,9093,11272,7732,14574,10809,11726,12804]),(354300,[10661,9659,13304,12534,12044,10124,7292,8670,5613,5433,5212,10119,13135,10892,9664,9017,4557,7040,7558,12162,12871,10053,9564,9892,8046,6372,9156,1755,7231,10320,9454,8191,10366,8265,3170,11682,12957,9275,6015,4975])]
private def n6_8 : LNR := [(351180,[10509,8331,8578,10234,8066,7550,8670,10255,8120,8810,9574,8363,7797,9330,8678,9076,7663,10297,9128,8223,7134,8794,10050,9164,9758,7907,11258,8402,10229,7680,9508,9240,7253,8918,9949,6149,8875,7652,9232,6776]),(349011,[4817,11420,10609,4873,11396,7726,6688,11115,5714,9223,13642,3461,12670,4823,5056,9862,8866,9299,4716,9843,8500,9050,6901,5342,14711,10244,7758,9634,12262,9020,6820,6620,7495,10110,8085,13549,10018,6948,8050,12075]),(369125,[9276,7727,10867,3355,12803,6869,13585,9282,9969,10063,10076,7208,8787,12573,13037,7805,11759,8597,7857,14513,10772,8070,3649,7445,4942,4978,6085,9980,10126,9232,15314,13866,6714,7342,10627,5720,9858,9198,8211,10988]),(377512,[13808,8678,8737,6966,6458,14228,7187,8225,10683,6620,5120,15095,7184,9747,5666,9938,14263,6147,9250,12819,6458,10477,9780,5869,15208,8530,7648,9632,5880,9493,8646,7937,8555,10602,12835,8330,15556,9140,10320,9797]),(377458,[11643,8825,12122,8770,10727,13373,15573,11111,9506,9980,4554,7875,9631,12841,1783,4960,9828,14191,5588,5360,8083,8899,6587,11228,9743,10649,10202,10482,10030,10089,7295,10603,9273,7183,10705,12713,5076,12711,8188,9478]),(388929,[11422,14361,4542,10370,14073,8950,14843,6407,8348,13694,11771,14389,8610,9468,16379,8760,9647,8182,11504,7061,8816,10700,10745,2960,10258,13740,12019,7011,10518,9389,3955,8458,7406,11022,8420,9427,9857,8152,3357,9938])]
private def n6_9 : LNR := [(372637,[8567,10548,8972,9556,7634,9747,10898,10807,7925,7621,10732,8705,9756,10570,8288,8854,9170,12448,11094,10112,9855,7726,10067,10126,9837,8975,9240,7887,10366,8038,10310,8902,7835,8598,8567,6363,10423,10179,9840,7499]),(350762,[7569,9415,5189,2854,8833,8836,4472,10496,6461,9188,14380,5041,11936,9447,5841,9109,8493,9814,2519,9312,14543,10192,9520,4455,11776,7588,8529,11234,12805,11099,7681,5459,9884,8363,9115,13811,8607,9264,8585,9047]),(352715,[7283,11042,17658,5084,8932,8591,10774,8953,11614,8251,9655,12173,7698,9982,8417,8075,9435,5895,12836,6518,10735,9574,10383,5151,4537,9931,7599,8204,9767,6320,6325,6299,10696,16122,11163,7264,2825,9221,6027,5706]),(404205,[12304,7738,10168,8047,7815,14587,7128,10451,13684,10417,7574,16762,8895,7495,7224,8525,12185,8379,9734,12034,10336,9786,9748,4988,11339,12634,7823,11179,8772,6342,9898,8296,7384,8817,12678,10155,17055,12163,13184,10482]),(396905,[13013,7814,13094,10473,9457,8250,16834,9856,6635,12278,4949,8795,12968,12370,5768,10813,11579,14190,5308,2493,7375,11004,8154,11047,8290,10882,10084,11292,11119,10461,8005,10018,9392,6665,8899,11966,6912,12631,12285,13487])]
private def n6_10 : LNR := [(373403,[9572,8307,8318,9055,9632,9186,9608,9842,7807,11363,9777,10814,10454,9093,8760,10254,6967,11003,8863,8678,9687,9891,11432,9422,10947,9318,8856,8699,8310,7515,10103,9939,9922,9652,10161,4638,9221,10027,9981,8329]),(376879,[8429,11584,6815,7297,8671,9675,2309,5957,13176,9635,7190,12961,11099,4624,9535,7693,11302,15435,13146,8928,6610,16180,7692,14285,6656,7798,12256,7755,14439,9865,11652,9779,7029,6515,7375,9340,5163,11867,8825,10337]),(388806,[8197,10918,16589,6537,4020,7971,14145,9044,9952,8258,8531,12628,10660,8136,9033,10712,9392,5059,14972,6758,12585,11213,13094,6487,6833,11034,8427,12905,11917,10841,11287,7813,11362,13015,10672,9587,5594,7541,7892,7195]),(374518,[14727,8096,10208,6602,7072,12786,4328,7993,9382,8798,5697,12182,8841,10146,6212,11260,13906,8310,13234,12056,5579,5376,7919,6311,11790,9128,10102,11146,6319,8104,6773,6036,6956,10851,13512,8854,15325,10732,11219,10650])]
private def n6_11 : LNR := [(351846,[9487,9880,7022,9434,7566,10182,9307,11333,9735,9199,7328,6850,8944,11461,8718,8765,8312,8382,8893,8410,8132,8670,8844,9668,8532,9304,9775,8243,9514,8401,9736,9200,9715,7372,8997,7716,8996,6986,6007,8830]),(361276,[6386,8921,5327,2078,10888,9574,5498,12185,10202,10142,14864,6022,15236,7026,5350,10106,5449,8706,6338,8626,13043,7897,9116,6869,12134,11225,9740,5950,12155,10146,5330,8428,6574,13007,10077,14270,7563,8288,10079,10461]),(398143,[7858,6342,9077,7001,11674,5494,15788,12106,11802,10059,11270,11825,10124,12002,8808,11458,13000,9136,8868,16472,10057,8862,7574,8113,4426,5050,10510,8974,9118,8982,15957,17427,6533,9282,9534,9843,9394,9307,8314,10722])]
private def n6_12 : LNR := [(371982,[8517,8058,9621,10330,7257,8693,10120,10497,8586,9169,9391,8167,9983,9618,9425,10782,7619,13212,10562,8363,8645,9642,10496,8370,8693,10152,10518,6804,8589,7841,10073,9892,8817,9094,9428,6717,10530,8907,10542,10262]),(353220,[7046,10951,7434,5591,10606,4100,3461,12321,6450,11505,15204,4467,11496,8551,2438,8532,9214,9712,6758,8037,11520,7708,12325,4530,12350,9653,11890,11094,12355,9687,6981,7975,9358,9031,7407,13113,9802,6261,7913,8393])]
private def n6_13 : LNR := [(386299,[9275,9497,7531,8597,8390,11461,8968,9229,9353,10637,9574,8631,12383,10111,9777,10525,8250,9599,11055,10429,10244,9701,10887,10420,11169,10044,7782,8476,10926,9188,10295,10275,11074,7870,9291,6282,9017,9147,10039,10900])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 40 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 67108864 9345 3493161000 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 67108864 9345 3493161000 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 67108864 9345 3493161000 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,3,4,6,7,8,9,10,11,13,15,16,17]
private def cSh7 : List (List Nat) := [[11,0,1,0,3,4,5,6,7,8,10,7,11,10],[0,11,1,1,2,3,4,5,11,7,9,8,7,11],[1,1,11,0,5,6,2,3,9,10,7,10,9,8],[0,1,0,11,4,5,6,2,8,9,11,11,10,9],[3,2,5,4,11,0,1,1,6,2,4,11,7,8],[4,3,6,5,0,11,0,1,5,6,3,10,11,7],[5,4,2,6,1,0,11,0,4,5,2,9,10,11],[6,5,3,2,1,1,0,11,3,4,6,8,9,10],[7,11,9,8,6,5,4,3,11,0,1,2,3,4],[8,7,10,9,2,6,5,4,0,11,1,6,2,3],[10,9,7,11,4,3,2,6,1,1,11,4,5,6],[7,8,10,11,11,10,9,8,2,6,4,11,0,1],[11,7,9,10,7,11,10,9,3,2,5,0,11,0],[10,11,8,9,8,7,11,10,4,3,6,1,0,11]]
private def cU7 : List (List (Nat × Nat × Nat × Nat)) := [[(3,8,9,20000),(3,8,9,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,10,11,20000),(5,8,13,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(7,9,11,20000),(7,9,11,20000),(5,8,13,20000),(1,9,11,20000),(1,9,11,20000),(5,8,13,20000),(3,8,9,20000),(3,8,9,20000),(4,9,13,20000),(7,9,11,20000),(1,9,11,20000),(1,9,11,20000),(7,9,11,20000),(4,9,13,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[(4,9,12,20000),(4,8,11,20000),(4,9,12,20000),(4,8,11,20000),(5,8,12,20000),(5,8,12,20000),(6,10,11,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(2,10,12,20000),(2,10,12,20000),(4,9,12,20000),(6,10,11,20000),(7,10,12,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(6,10,11,20000),(4,8,11,20000),(5,8,12,20000),(4,8,11,20000),(5,8,12,20000)],[(6,9,12,20000),(6,9,12,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(7,8,12,20000),(4,10,12,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(3,8,13,20000),(3,8,13,20000),(7,8,12,20000),(3,8,13,20000),(3,8,13,20000),(7,8,12,20000),(6,9,12,20000),(7,9,13,20000),(6,9,12,20000),(7,9,13,20000)],[(7,8,11,20000),(7,8,11,20000),(4,8,13,20000),(4,8,13,20000),(5,10,12,20000),(5,10,12,20000),(6,9,11,20000),(6,10,13,20000),(6,10,13,20000),(6,9,11,20000),(7,8,11,20000),(4,8,13,20000),(7,8,11,20000),(4,8,13,20000),(6,9,11,20000),(6,9,11,20000),(5,10,12,20000),(6,10,13,20000),(6,10,13,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(65853,[2066,2542,2725,2536,3493,2059,2817,2444,2076,2290,2944,2562,2578,2443,2004,2322,2044,2923,2737,2808,2634,1663,2709,2800,2770,2864]),(65328,[1291,2539,2762,2183,3181,4128,1254,2527,1882,2001,2942,3101,2261,1706,3814,2585,2785,930,2620,3478,3242,2647,3238,3157,2241,833]),(67722,[2963,1657,1790,3936,1616,3174,2393,3456,3458,2782,3509,3179,2387,2864,1406,1190,1507,1198,3815,2077,3216,2860,3102,2131,2366,3690]),(67996,[514,3123,2812,3056,2767,4223,1415,2999,2385,1855,2052,3145,2759,2922,3045,2267,3361,1909,2956,3568,4335,2337,2590,2928,1567,1106]),(59651,[2326,1557,3912,2895,1868,1625,2530,1201,1553,2475,1733,3320,3576,2484,2202,936,3117,2127,497,2794,1563,3561,3261,1814,1874,2850]),(64802,[3307,2377,1097,1575,1990,3034,1984,2924,2475,3630,3735,1411,3360,2361,1403,2945,3163,4039,2298,4195,1566,2302,2935,1744,1339,1613]),(72038,[2952,2825,1926,3327,2803,4085,2780,1692,2774,1952,2504,2988,1846,2880,2995,1402,4832,3767,3269,1923,1234,2354,2648,4042,2438,3800]),(65466,[2780,1391,1913,1996,2967,3732,3527,828,2680,2025,2846,3292,2314,4559,2490,4196,1663,2558,1288,1408,2753,2724,2298,2544,2628,2066]),(73247,[3681,5021,2860,1387,2853,1753,3113,3678,3002,1235,3541,2883,3216,3050,4391,1862,1720,2984,1737,2852,3155,3573,2339,2158,2298,2905]),(61279,[2023,3998,2930,983,1255,819,2296,2252,1956,3001,2796,3195,1075,2207,859,3512,3577,2395,3808,1326,2786,3416,1813,2399,2012,2590]),(65994,[2619,2555,1400,3730,2255,801,2611,2314,3691,1941,1749,3003,2152,2987,3884,3548,3777,2117,2671,3132,2663,896,2637,823,3637,2401]),(71463,[3607,3702,3218,1307,2374,2279,1912,3774,2965,2362,3194,2676,2136,3748,4195,2449,1366,2696,1074,3559,3043,2634,2011,3141,1896,4145]),(69519,[1929,2615,3900,1299,2684,3672,3769,3269,3326,2830,1399,2356,3702,1931,2737,3465,2174,1906,4107,3084,858,2722,1337,2153,3279,3016]),(60832,[3152,1563,1583,3782,2741,626,2023,2884,2716,1602,2244,2080,1840,2532,3838,3447,3462,1492,2629,2911,1779,1548,2007,1262,2971,2118])]
private def n7_1 : LNR := [(66846,[2415,2701,2537,2742,3521,1890,2688,2039,2186,2504,2857,2684,3153,2473,2406,1980,2058,2916,2879,2886,2375,2497,2174,3167,2609,2509]),(63394,[2068,2536,1760,3585,1022,3236,2682,3818,3261,2005,3271,2808,2568,3179,1159,1335,1026,1487,3845,1688,2037,2258,3040,2981,2423,2316]),(66877,[3000,2090,1704,2965,1308,2841,3668,3989,2684,2004,3356,2680,3418,3060,1669,2407,826,574,3715,1907,2475,1757,3751,3431,2645,2953]),(67497,[1508,2149,973,2824,3135,1956,1873,3938,2844,2920,1143,1584,3408,2357,2062,2458,3690,3200,1483,1359,4060,3782,2585,3267,3773,3166]),(59306,[2687,2050,4264,2543,1458,1932,2351,2448,1934,2699,630,3839,3304,2294,1871,1371,2423,2649,555,2394,1699,2076,3532,2105,2121,2077]),(66432,[3241,2141,1648,2126,1803,3338,3082,3184,2429,3678,3765,1416,4038,1724,1747,2964,3687,3645,2092,3882,2515,1105,1907,1884,1353,2038]),(72178,[2927,2297,2240,3596,2495,3840,3344,2736,1538,2041,2429,2850,1420,2100,3797,2490,4217,4094,3025,1976,998,3126,2993,4034,1790,3785]),(74676,[3287,2521,3618,1183,3223,3575,2299,2993,2868,2919,1224,3069,3312,3806,2041,3132,2846,2388,4358,3460,1909,3063,1911,1580,4523,3568]),(70291,[2464,4018,3731,1493,3895,2546,2216,4288,3830,1338,3326,2276,1612,3777,3231,2455,1639,3086,1131,2935,2462,2402,2746,2202,1420,3772]),(71522,[2195,1766,4512,3042,1677,2429,2222,1615,3208,3534,3861,983,1210,2662,3074,2453,2067,3645,3395,2851,3696,2928,3409,2738,4023,2327]),(61144,[1306,3121,3054,1594,1842,1250,2892,1931,2406,3532,3536,2987,1579,2166,1572,3255,3681,1164,2816,1500,1971,3466,1322,2526,1632,3043]),(67129,[4034,3627,3186,1806,2972,2013,2548,4333,2748,796,3434,1592,1999,3182,3649,1595,2483,2595,1283,2648,2684,3555,1550,1864,2231,2722]),(70884,[3237,2998,3083,2232,3123,3712,1580,2743,2555,3703,1257,2711,3067,2114,2400,3182,1852,2109,4031,3046,1488,3505,2243,1318,4014,3581])]
private def n7_2 : LNR := [(66591,[2164,2851,2723,2925,3648,2459,2533,2038,2872,2708,2973,2506,2575,2019,2075,2304,2405,2421,2317,2860,2332,1948,2366,3155,2575,2839]),(69242,[1057,3328,2251,2719,2762,3996,1808,2571,1504,2714,2883,2736,2576,2792,4381,2347,3111,1240,2576,3684,3388,3037,3489,2864,2206,1222]),(69530,[3469,1809,2119,2412,2560,3415,2948,2409,1803,1034,2414,3044,2016,1602,3127,2297,4333,3811,3494,1841,1272,2951,3361,4328,2147,3514]),(66234,[2907,1847,2132,2767,2737,3615,3155,1594,2256,1597,3332,3664,1971,3458,1753,4265,1797,2999,924,1754,3297,2736,1971,2122,3728,1856]),(68829,[2143,2093,1345,2523,2865,1664,2339,3858,2970,3702,1316,1357,3734,2939,2879,2869,3189,2461,1244,1835,2814,3746,2528,4465,3537,2414]),(60522,[2304,1902,3784,2462,1769,2169,1967,2040,2103,2406,1358,4071,3458,2063,2364,888,2332,3079,587,2409,1726,2610,3991,1508,2497,2675]),(68872,[2260,1520,4337,2349,1853,1811,2808,1772,3355,3152,3836,1017,1643,2510,3544,2056,1891,3907,3828,2262,3137,2429,3494,2490,4017,1594]),(63342,[2637,1827,1405,3988,2902,683,1769,2277,3466,2168,1299,2997,1451,2916,3785,3855,2575,2570,3217,3527,2235,1812,2348,1223,1693,2717]),(72234,[3299,4175,3565,1465,2479,1904,2924,3951,3506,816,3595,2467,1765,3608,3055,2311,2430,2466,1215,4031,2964,3462,2460,2406,1937,3978]),(63126,[2786,2290,1383,3363,2431,957,2502,2473,3157,2129,1328,2944,1711,1832,4081,4236,2438,1735,2941,3016,2187,1264,2945,1569,2479,2949]),(67250,[2219,2595,4252,3410,1579,2483,2300,1297,2642,2383,2995,0,2747,2471,2847,2930,1569,4109,3302,1937,3421,2710,3545,2391,3053,2063]),(64015,[2104,3333,2999,1585,660,1398,2203,1908,1777,3977,2881,3598,1800,2650,1950,3435,3171,2297,2937,2035,3161,2239,1126,3369,2018,3404])]
private def n7_3 : LNR := [(67165,[2572,2758,2695,2659,3259,2822,2086,1864,2767,2976,2940,2609,2516,2478,1917,2183,2474,2334,2192,2829,2592,1849,2678,2792,3269,3055]),(64877,[3432,2200,705,1365,2889,2713,2388,2632,2368,3850,3701,1397,3524,1750,1664,2825,2623,3787,2823,3890,2466,2723,3095,1451,888,1728]),(69107,[3721,2358,2356,2817,2955,3446,2596,2572,2365,1034,2306,2928,1486,1912,2921,2143,4361,3948,3278,1587,1433,2171,3090,4026,1988,3309]),(64504,[3007,1413,1750,2374,2281,3882,3551,992,1947,2029,3240,3550,2030,3309,2383,4034,1860,2905,981,1618,2824,3768,1650,2021,3454,1651]),(64827,[2115,1875,1089,1879,3433,1335,1926,3619,2736,2426,1238,1093,3534,2611,2249,2402,2833,2806,2012,1219,3555,3749,2657,3802,3702,2932]),(60933,[1880,4222,3334,1432,1606,834,1547,2346,2062,3371,2882,3480,928,2796,910,3434,3495,1988,3360,1281,2582,2876,1747,2730,1628,2182]),(75019,[1812,3028,4082,3774,1987,2310,3018,2596,3442,3310,4215,2115,2955,2070,3766,2405,2339,4535,3453,1473,3563,2460,3203,1706,3556,1846]),(74865,[2930,2306,3517,1792,3684,3547,2127,3275,2797,3913,885,3835,3399,2923,3342,3356,1718,3010,4329,3484,1013,3581,1554,2044,3541,2963]),(68029,[2582,2496,3936,2729,2820,3792,2306,2946,923,3166,978,1987,3183,2077,3006,3489,1842,2232,3854,2767,1311,3136,1496,1812,3272,3891]),(62801,[2804,2338,1154,3059,1513,888,2500,1018,3662,1566,1619,2330,2606,3708,3865,3127,2404,2128,3220,3887,2896,1172,1690,2043,2655,2949]),(67596,[1095,1512,4331,2392,1852,2420,3093,2542,3966,3009,3432,1331,2058,951,3458,2512,2425,3983,3373,2021,3161,2268,2631,2340,3393,2047])]
private def n7_4 : LNR := [(66922,[2606,2928,2762,2619,3064,2831,3553,2147,2589,3044,1816,2283,2442,2442,2551,2280,2546,2669,2403,2684,2898,1675,2236,2887,2355,2612]),(71220,[1799,2435,3296,2459,3251,3552,1795,2512,1755,2686,3062,3114,2848,2902,3777,3147,3684,462,2854,3451,3501,2322,3674,3336,2541,1005]),(66173,[3820,1658,2271,3421,1262,2949,2698,3578,3566,2912,2742,2722,2937,2887,2088,1709,612,1092,3926,1818,2839,2354,2615,3350,1682,2665]),(68431,[4177,2157,2515,3684,1437,2830,3097,4040,2892,2956,2953,3387,2753,2536,1940,1764,1460,1172,3629,1327,3536,2520,2913,2756,1639,2361]),(62097,[1876,1414,1460,2246,2528,4030,3721,1486,2354,2246,3709,3381,1589,2448,2440,3560,1285,2519,1260,1744,2593,3379,1372,1858,3251,2348]),(60654,[1802,1930,1399,2862,3115,1492,1780,4106,2634,2566,1616,806,2904,2814,2380,1922,3326,2435,1450,1511,2363,3001,1636,3434,3600,1770]),(66144,[2731,2680,1661,2229,2040,3093,2286,2549,3166,2354,3365,1133,4401,2850,1222,2965,3064,3992,3106,3570,2284,2048,2988,1863,839,1665]),(72887,[3241,2795,3627,2324,3003,3597,2458,3069,2049,2642,1889,2313,3366,3344,1797,2650,3009,2099,4273,3458,1919,3210,1326,917,4722,3790]),(68914,[2832,3794,3523,1321,3350,2588,1901,4788,3039,1233,3070,2196,1379,3125,3495,2964,1304,2848,636,3006,2880,2400,2682,2589,1730,4241]),(61468,[1572,4965,2904,1472,1623,1349,1893,1741,2276,3233,2554,3198,1425,2968,1336,3437,3582,1965,3161,1001,2432,3134,1728,2536,1409,2574])]
private def n7_5 : LNR := [(66741,[2535,2900,2345,2701,3294,2625,3136,1700,2754,3169,2359,2316,2192,2419,2145,1963,2364,2246,2370,3146,2571,2376,2517,2959,2753,2886]),(67058,[1466,2283,3048,2184,3608,3733,1730,2431,2294,2038,2787,2945,2711,2408,4075,2113,3481,789,2861,3026,3942,2473,3160,2595,1823,1054]),(67830,[3279,1470,2061,3597,1711,2508,3414,3866,2701,2520,3357,3417,2639,3183,1462,1539,1365,1117,4141,2262,3068,2853,2977,2822,1813,2688]),(64317,[3529,2388,2017,2936,2743,3536,2643,2719,1220,1049,2548,2084,1090,2311,3130,1267,4536,3522,2994,1523,1477,2166,2306,3098,2324,3161]),(67396,[3320,1808,2289,2995,2438,3620,3230,1197,3073,1981,3299,3435,2505,3541,2040,4308,2312,3020,987,1587,2830,2978,1283,2903,2751,1666]),(61894,[2719,2085,3509,2072,637,1280,2240,1447,1189,2669,1605,4034,3832,2663,3065,1577,2094,3090,1314,3119,2370,1987,2871,3333,2364,2729]),(63818,[2600,2826,1126,3835,2100,981,2270,1627,4121,1427,1856,2833,2729,2158,3906,3160,3070,2258,3129,3217,2695,1577,2291,725,2738,2563]),(73369,[2830,2613,3717,2011,3409,4173,2114,3186,1866,3430,1048,3014,3758,3582,2368,2845,2529,2626,4225,2853,1887,2935,1539,922,4155,3734]),(76084,[3828,4537,3279,1277,2491,2225,3095,4085,3579,1601,3416,2306,2317,3490,3887,2432,1883,2738,1563,3687,2777,3476,3060,2826,2811,3418])]
private def n7_6 : LNR := [(68001,[2785,2954,2779,2925,3481,2358,3491,2147,2589,2810,2186,2297,2161,2485,1913,2453,2305,2411,2454,3165,2769,2645,2859,2733,2362,2484]),(67356,[2062,2949,3018,2439,2676,3875,1304,2555,2116,1410,2404,2887,2923,1649,3121,2807,3508,930,2830,3613,3848,2908,3204,3143,2476,701]),(68407,[2806,2266,2027,2513,2920,2935,2524,3232,1925,3367,4393,1817,4350,2803,1598,3161,3373,3424,2435,3172,2145,1709,2654,1579,1090,2189]),(66941,[3008,2666,1762,3313,2472,3722,2423,1685,1104,1380,2747,1704,1762,2045,3359,1887,3173,3417,3646,2022,1316,3250,3076,3876,2131,3995]),(64272,[748,2101,1774,2047,2742,1408,2208,3296,3578,2738,2642,1443,3767,1945,2581,2631,3293,2169,2053,1016,2263,4102,1875,3592,3455,2805]),(75087,[2107,2754,4498,3494,2090,2201,2676,2795,3143,3261,3744,1801,1957,2364,3480,3037,2426,4591,3612,1769,3248,2384,3806,2449,3798,1602]),(63213,[2197,2148,1262,4343,2620,931,2097,1808,3448,1826,1380,2793,2429,2563,3906,4188,2763,2195,2968,3022,2553,1370,2097,739,2153,3414]),(70164,[2809,2590,3661,1810,3369,3615,2192,3159,1975,3292,560,3128,3415,2999,2591,2997,2040,2992,3973,3048,1681,2538,788,1894,4023,3025])]
private def n7_7 : LNR := [(66641,[2628,3264,2264,2773,3102,2421,3579,2031,2285,2714,2413,2412,2286,2124,2153,2189,2633,2361,2427,2775,2937,1943,2787,2509,2975,2656]),(60122,[2058,2620,3688,3147,983,1963,2019,1503,1201,2545,1213,2786,4021,2370,2402,1751,1552,2974,1114,2809,1455,2875,3628,2289,2329,2827]),(67613,[3236,1536,1920,1681,1977,3111,2093,3099,2029,3915,3649,1992,3304,2360,1731,2893,3508,3886,2159,3973,3295,1289,2250,2136,1506,3085]),(59189,[3434,1721,1672,2225,2741,3767,2672,1364,2074,1253,3025,2538,1832,3077,2211,2827,1617,2732,1159,1434,2894,3596,845,2058,3066,1355]),(61582,[1952,4321,2738,919,1716,1593,1788,1424,2921,3399,2274,3194,1438,3013,1351,3070,3725,2228,3400,1271,2437,3180,1460,2713,1449,2608]),(69134,[2322,1208,4948,2786,1762,2025,3251,2180,3037,3523,3558,524,1174,2536,3557,2742,2162,3281,3391,2269,2925,2676,3703,2296,3595,1703]),(61460,[2633,1923,1167,4004,2784,565,1548,2233,3513,2050,1525,2953,1651,2067,4134,3812,2266,2196,2866,3490,2168,1587,2263,1621,1893,2548])]
private def n7_8 : LNR := [(68725,[2799,2805,2675,3349,3250,2273,3593,2684,2452,3021,1985,2483,2165,2381,2152,2500,2525,2648,2538,3040,2771,2888,2513,2622,2437,2176]),(70671,[1034,3060,3122,2844,2658,4398,1874,2420,2262,1514,2102,2722,3007,2417,3203,3169,3605,1279,2816,3660,4445,2681,3632,3043,1899,1805]),(64877,[4010,1879,3032,3387,1824,3487,2885,3230,3368,3083,2848,2447,3110,1631,2289,1562,1588,370,3140,1108,2980,1598,2353,2559,1668,3441]),(65102,[1482,2356,1190,2164,3185,1804,1942,3957,2890,2789,1393,1287,3823,2080,2315,2177,2984,2543,1527,948,3947,3189,2644,3439,3865,3182]),(60392,[2448,1895,3663,2286,1666,2468,2013,2265,2917,2721,1193,4265,2912,2037,2055,1479,2269,3217,401,2371,650,2761,4216,1990,2338,1896]),(66126,[3088,1985,897,1068,2823,3061,2358,2745,2340,4083,3742,1522,3249,2882,1872,3013,2896,3718,2741,3611,2195,2228,3758,1785,665,1801])]
private def n7_9 : LNR := [(65811,[2929,3172,2376,2525,2925,2657,3260,2078,2706,3175,2269,2310,2082,1697,2743,2135,2378,2142,2129,2843,2864,2396,2298,2519,2698,2505]),(65986,[4397,2208,2046,3353,1785,2631,2371,4013,2972,2690,2688,3009,2982,2705,1918,1778,749,1094,3527,944,2852,1773,3337,3395,2324,2445]),(61653,[2693,1307,1647,1488,2886,3743,3180,1116,1755,1661,3147,3119,2425,3409,2702,3987,1005,2821,1467,1144,2817,2619,1953,2367,3567,1628]),(71286,[1830,2777,806,3381,3161,1522,1711,3494,3244,3966,1960,1552,3633,3493,2364,2659,3561,2297,1165,2094,2620,4316,2982,4086,3913,2699]),(58341,[1893,1784,3643,2359,1387,1629,2969,1366,1678,2260,1380,3510,3829,2659,2262,693,2584,2356,841,2585,1465,3052,4029,1383,2019,2726])]
private def n7_10 : LNR := [(66116,[2240,2894,2314,2147,3297,2264,3629,2198,2209,2986,2185,2267,2381,2881,2768,2184,2269,2493,2823,2363,2929,2461,2846,2499,2120,2469]),(64052,[2810,1748,1181,1362,2282,3033,2055,3500,2274,3988,3888,1229,3703,2603,1752,3095,3247,3856,2081,3905,1476,1306,3130,1543,1039,1966]),(73037,[3061,1893,2279,3377,2846,3963,3336,2122,2145,1335,2686,2907,1641,2188,3387,2197,4939,3788,3543,1783,1232,2237,3359,4700,1973,4120]),(65615,[2581,2063,1762,3375,2619,3968,3770,2221,1574,1956,3404,3235,1872,2734,2464,4213,1541,3342,466,1469,2991,3457,1835,1445,3589,1669])]
private def n7_11 : LNR := [(66508,[2914,2614,2791,2676,3307,2359,2431,2238,2923,2404,2644,2711,2535,1629,1888,2497,2272,2834,2463,3117,2378,2344,2113,3332,2728,2366]),(66797,[1050,4039,2450,3092,2492,4018,1913,2419,1652,2413,2673,3099,2467,2486,3220,2152,2940,996,2603,3665,3108,2228,3138,2998,2795,691]),(61785,[3002,1644,1635,3151,874,2821,3289,3915,2826,2097,2536,2716,2100,3142,1268,1157,842,1790,3827,2422,3031,2136,2232,2962,2196,2174])]
private def n7_12 : LNR := [(67205,[2949,2502,2931,2732,2843,1889,1956,2684,2440,2486,3015,2977,2533,1962,1733,2831,2604,2789,2860,3124,2570,2367,2126,3116,2822,2364]),(68983,[1091,3051,2018,2301,3271,3501,1647,2802,1714,2402,3203,3878,2902,2665,4075,1688,3118,1487,3221,3149,3410,2393,3421,3009,2790,776])]
private def n7_13 : LNR := [(68099,[2702,2636,2906,3037,3479,2098,2597,2066,2418,2157,3330,2645,2995,2292,1791,2392,2413,2614,2796,3003,2770,2618,2249,2793,2523,2779])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2567 171326714 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2567 171326714 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2567 171326714 cN7 5 9 = true := by decide
private def cP8 : List Nat := [0,1,3,4,5,6,7,8,10,11,13,15,16,17]
private def cSh8 : List (List Nat) := [[11,0,1,0,2,3,4,5,7,8,10,7,11,10],[0,11,1,1,6,2,3,4,11,7,9,8,7,11],[1,1,11,0,4,5,6,2,9,10,7,10,9,8],[0,1,0,11,3,4,5,6,8,9,11,11,10,9],[2,6,4,3,11,0,1,1,2,3,5,7,8,9],[3,2,5,4,0,11,0,1,6,2,4,11,7,8],[4,3,6,5,1,0,11,0,5,6,3,10,11,7],[5,4,2,6,1,1,0,11,4,5,2,9,10,11],[7,11,9,8,2,6,5,4,11,0,1,2,3,4],[8,7,10,9,3,2,6,5,0,11,1,6,2,3],[10,9,7,11,5,4,3,2,1,1,11,4,5,6],[7,8,10,11,7,11,10,9,2,6,4,11,0,1],[11,7,9,10,8,7,11,10,3,2,5,0,11,0],[10,11,8,9,9,8,7,11,4,3,6,1,0,11]]
private def cU8 : List (List (Nat × Nat × Nat × Nat)) := [[(4,9,12,20000),(4,9,12,20000),(5,6,10,20000),(5,6,10,20000),(5,6,10,20000),(6,10,11,20000),(6,10,11,20000),(5,6,10,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(2,9,13,20000),(2,9,13,20000),(4,9,12,20000),(6,10,11,20000),(7,10,12,20000),(2,9,13,20000),(2,9,13,20000),(7,10,12,20000),(6,10,11,20000)],[(2,11,13,20000),(2,11,13,20000),(5,8,11,20000),(5,8,11,20000),(6,8,12,20000),(6,8,12,20000),(2,10,12,20000),(2,10,12,20000),(2,11,13,20000),(2,11,13,20000),(2,10,12,20000),(2,10,12,20000),(5,8,11,20000),(6,8,12,20000),(5,8,11,20000),(6,8,12,20000)],[(7,8,11,20000),(7,9,12,20000),(7,9,12,20000),(7,8,11,20000),(5,10,12,20000),(5,10,12,20000),(6,9,11,20000),(6,9,11,20000),(5,10,12,20000),(5,10,12,20000),(5,13,13,20000),(5,13,13,20000),(7,8,11,20000),(7,8,11,20000),(7,9,12,20000),(6,9,11,20000),(7,9,12,20000),(6,9,11,20000)],[(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n8_0 : LNR := [(135423,[2767,2510,3835,3375,4025,2835,3586,3035,3410,3512,3635,3511,3411,2741,4149,2992,3072,3498,3535,3240,3769,2587,3813,4128,3339,2624,3352,3192,3166,2627,4175,3060,3378,4068,3256,3909,3981,3424,3681,3220]),(141814,[4539,1924,4534,4157,2378,3642,2705,4761,2820,3752,4499,2662,2780,2891,1571,2608,3804,3167,5965,4640,3925,1028,3749,2968,3249,5123,4791,3233,4426,3886,2120,3863,3547,3599,2934,4097,3406,2150,5001,4920]),(139966,[2979,1533,2787,4912,3433,2529,3907,3638,2898,2180,4363,5181,3106,5031,3381,4779,3823,2172,3693,6014,4742,4487,3287,3656,3829,3107,2717,4587,2319,2909,2873,3330,3501,1662,2888,3567,2088,6062,3314,2702]),(132723,[5369,2673,3600,3447,1508,3204,3918,4091,3271,4172,4995,1890,2828,923,3205,2581,4944,2874,5003,3764,3307,1445,2505,3053,2363,3356,3457,3265,3589,3896,1085,4620,3646,3647,4046,3269,2156,2516,5058,4184]),(143114,[3258,3651,2269,3337,2687,4765,2820,4599,3620,3382,5092,4620,2658,4627,5400,4816,2825,4214,2967,1033,5312,3477,3120,4195,3979,5773,2559,3771,3146,2472,3020,3765,4318,4652,2749,2079,3990,1804,2855,3438]),(148436,[5592,4003,3183,5065,2625,3883,3849,2674,6556,4068,2230,6133,3097,2804,4269,2362,1578,2645,3540,3103,3223,4687,5779,3957,2488,2701,3751,2749,3468,5425,3932,3087,4091,3457,4399,3141,3247,3670,3541,4384]),(133131,[1788,4400,4168,2148,2355,4226,3190,2647,2211,2462,4046,1635,3168,2772,3557,3572,1505,2238,3987,2806,3145,6277,5390,1985,3508,3740,3382,4243,6007,2122,3511,2564,3782,1949,4005,4346,3105,3573,4789,2827]),(150893,[3977,4464,3208,1537,5764,3630,4021,2927,3901,3289,5488,5660,5273,4373,1857,2817,4865,3286,4539,3607,3359,3645,2569,3309,3593,3979,2266,3367,5167,3534,4410,3415,2200,4838,4382,4737,3299,3383,2499,4459]),(138041,[3188,3492,2580,3879,3028,3676,2512,3571,3202,3146,2477,4116,5079,4063,4710,2689,3863,5466,2645,2371,3951,1666,2977,885,4220,3095,5547,1878,5125,4034,3254,4573,2785,2808,3196,3534,3415,5658,3248,2439]),(139802,[2471,3938,4113,2955,2276,4450,5419,2906,4231,2496,3113,1474,4310,4986,2349,3000,3148,3049,3779,3602,1246,3247,3256,5099,4796,3584,4145,3340,1782,3220,2877,5458,3714,5394,2800,1885,3960,5031,3701,3202]),(130097,[3883,2871,4614,1212,3139,3213,1796,3221,4228,3858,1341,2661,2989,3123,2285,4812,2787,3478,985,3942,4533,3475,3281,3605,3418,3633,3490,4538,2643,5174,4016,3822,2165,4222,3122,4748,1065,2476,3534,2699]),(144023,[3135,3926,2622,4076,3466,3439,1845,3460,3172,3507,3157,3990,5111,3326,4178,2618,3875,5887,3465,1889,4098,3077,4558,954,3174,3522,5129,4070,2409,4159,3912,5819,2161,2868,3991,3712,3828,5631,4015,2792]),(142393,[2586,5486,3057,4063,5782,3949,4773,5160,3785,3356,1585,3099,2381,3133,3358,3083,4932,4403,4008,5298,4539,3230,4376,3234,3758,2004,2382,4179,4366,3350,2282,3982,4604,2828,3197,2350,3890,1591,3101,1873]),(122465,[3822,2943,3218,1547,2902,2473,1859,3267,3971,4901,2012,2835,3591,2832,2995,3809,1833,3485,2686,3931,3317,3663,937,4334,3919,3569,3582,4149,2903,4840,3879,3976,1972,2978,1781,4378,944,1666,2158,2608])]
private def n8_1 : LNR := [(137324,[3822,3091,3635,2706,3873,2723,4189,3872,3644,3103,3640,3532,4737,2727,3486,3684,3091,3368,3657,3805,3517,3365,3420,3616,2559,2951,3456,3894,2765,2822,3939,2892,3254,3608,2853,3537,3939,3348,3324,3880]),(135257,[2743,2443,1983,5253,4162,3448,4525,1737,2468,3520,5351,4383,2248,4557,2990,3772,3543,2825,3454,4333,5233,3361,3272,3330,2331,2682,2586,4481,2324,2908,3051,4121,4995,2649,3057,3955,750,5099,1632,3702]),(131210,[3085,1716,2196,4596,2512,1777,3973,2674,3188,3263,3958,4904,2140,4654,2140,3401,3754,3073,3254,4783,4515,3537,3998,3535,4970,2260,2535,2977,2333,1450,3407,2982,5182,2373,2858,4300,1648,5667,2721,2921]),(140165,[4720,3731,3139,5037,3757,1989,3006,2709,3107,4176,3017,1816,3370,3337,4785,3393,3792,1082,1982,4090,2165,2891,2555,2605,3468,5417,3032,4330,3146,3992,2308,2336,4479,5049,5036,5072,5886,4545,2866,2952]),(135075,[3457,3329,3514,2262,2484,4216,2891,4115,3967,2856,4684,4896,2486,4626,5459,4271,2923,2636,3373,1081,5089,2889,4008,3271,4425,4432,3198,3439,3310,2587,2927,2676,4178,3816,1841,1615,5106,1684,3773,1285]),(154072,[4552,3994,3219,4908,1934,3512,5415,3721,5307,4634,3006,4823,3605,5293,4860,2472,2174,2488,3228,4516,4054,3794,5236,4984,2080,3402,3541,3399,3742,5017,4791,4074,2116,2927,5374,2604,3367,2823,5420,3666]),(135774,[3400,3914,3905,1809,1935,4734,3860,2624,2730,3396,3509,2603,3555,2147,3628,3486,2760,3188,1913,2213,2382,6166,4985,2834,3708,3575,2909,3853,5563,1159,3053,3578,4432,2588,4002,3845,2491,4104,4405,4833]),(143579,[3863,5572,3381,3314,5713,3560,3686,4337,4067,2975,2101,3093,2049,2707,1630,2100,4285,5965,3700,4954,5487,4405,4230,4149,3621,3062,3902,3755,3995,3079,1383,2972,4429,3271,3391,2313,4793,2955,3319,2016]),(139808,[3958,3477,2557,4314,3386,3652,2293,3551,2727,3930,2225,3211,5013,3989,5396,4228,3120,5729,4136,3561,3296,2513,4102,994,3347,2392,4007,2832,4091,3912,2965,5395,1113,2613,2870,3699,4339,5538,2532,2805]),(130383,[3611,4796,4576,4895,4000,2463,2781,3366,1682,3512,3846,2558,2994,4166,2891,4279,5077,3044,3052,1254,2631,4274,2738,4556,3267,1768,3593,1638,2752,4909,4176,2050,2598,1287,2318,2161,3174,2901,3912,4837]),(135036,[1223,3889,4602,3448,2760,5392,5435,3726,3586,1684,2391,2761,3622,2833,3163,3191,3683,2965,4971,3182,632,2770,2599,4960,4264,4332,2466,2596,1824,4323,3059,5606,3656,3896,2720,2832,4019,4505,2765,2705]),(146509,[2942,4314,2060,2597,3349,2935,2319,3249,2937,5803,3009,3879,5019,3173,5623,3167,3579,5355,4733,3370,4291,3405,3390,1396,4198,3618,5372,3079,4205,3863,3938,5726,2213,2052,2571,4513,4238,4979,2410,3640]),(137513,[2921,5342,2305,3464,4261,2978,4382,4295,4351,2974,2548,3982,1415,2678,2744,2443,4695,6811,2781,4158,3370,3701,3433,3808,3414,2447,4610,5183,4202,2885,1708,2022,3306,3160,4349,2309,3753,2632,2835,2858])]
private def n8_2 : LNR := [(134993,[3173,2877,3277,3955,3509,2776,3576,3217,3759,2973,3415,3839,4221,3107,3233,2719,2615,3916,3061,3665,3213,2705,3380,3131,4044,2836,3570,3000,3612,3492,3221,2605,3596,4121,3021,3270,3571,3477,3755,4490]),(137857,[4800,1714,5057,3401,2019,4036,2943,4682,2610,2822,4387,2958,2288,1179,2241,3546,4592,2676,5874,3243,4121,1739,4571,4165,3191,3321,4718,3074,3406,2810,1861,4494,2375,3795,3819,4204,4012,2697,4384,4032]),(131068,[2050,2877,3486,2200,1455,3924,3610,2716,3535,3758,3758,2565,2966,1655,3237,3905,3045,2333,3156,2710,2311,6006,4184,2407,4504,2762,2893,4939,6255,2042,4175,2685,3659,2781,3714,2839,3253,4061,3616,3041]),(145351,[4849,3028,3690,492,5913,4497,4516,2883,2765,3338,4412,4974,5219,5589,2874,2214,4876,3325,4874,2350,2696,3916,2472,2889,2840,2567,1175,2771,4670,3565,3949,3989,2772,4510,5041,4586,3409,2958,3627,4271]),(137489,[4488,3598,3259,5227,3480,2332,2420,3177,2781,3528,3265,3493,3762,3061,5337,4387,4551,2041,969,4955,954,3682,1722,2687,1651,5499,3587,2997,4081,2846,3069,3270,3998,4953,5206,4074,4440,3473,2422,2767]),(139887,[4382,3500,1844,3448,2458,4344,3136,4711,3875,3422,4639,4425,3108,4398,4226,4590,1594,3262,2870,405,5675,3427,2898,4289,4119,5654,2684,4063,3325,2927,3254,3197,4178,4624,1712,1887,5133,2275,3074,2855]),(137406,[2929,4613,5251,4118,3249,2391,4217,3492,3423,3986,3515,907,3161,5379,2409,4105,5662,3371,2930,1444,4304,3505,2871,3005,2297,3219,4558,1894,2887,4170,5355,1300,3572,2663,3029,3414,3417,3063,3675,4656]),(120046,[3870,3570,4392,922,3280,3300,903,2765,4200,3634,1497,3057,3082,2497,2210,3240,2380,3256,1554,3865,3693,3543,2529,3626,4204,2969,2765,4140,1634,5750,3251,3771,2654,2994,2647,5040,999,1593,2753,2017]),(147032,[3718,4028,2826,3812,3205,2590,3333,3885,2713,4885,2617,3367,4340,3286,4892,2505,4528,5875,4066,2548,4489,2839,3925,1099,4404,4131,3925,3757,3637,3874,4194,6060,1858,2950,2152,3737,4436,6148,3476,2922]),(131046,[2999,4374,4215,1437,3665,1939,3794,3655,2520,4050,1685,4516,2418,2776,2476,4834,1744,3785,2325,3835,3553,3095,3407,2638,4159,4326,4424,5045,1916,4890,4050,3660,2239,4210,4124,3964,1076,1610,2886,2732]),(146251,[3035,5251,4672,4928,4464,1979,3024,4056,2804,3383,4368,1448,3847,4375,3281,5198,5295,3505,3112,1615,3821,4955,2403,5065,3698,2231,3641,3066,3434,5569,3478,2027,3624,1560,3137,3979,3948,3266,3981,5728]),(139975,[1365,4880,4510,3055,2656,5189,3941,2012,5095,1971,3367,2604,4300,4186,3005,2850,3432,3245,5284,3901,1170,3060,2649,5572,4167,4259,4712,3379,1524,2860,2830,5441,3848,4351,2941,2078,3571,4247,3997,2471])]
private def n8_3 : LNR := [(137649,[2885,3156,3214,4626,3827,3202,3739,3642,4099,2724,3778,3083,3916,3231,4010,3221,2542,3517,3687,4000,3032,3148,3206,3513,3268,3699,3398,3861,3316,3174,3877,2687,2262,3578,3416,3930,3284,3289,3693,3919]),(153685,[4650,3053,4043,3828,2716,3991,4533,3481,4703,4798,2252,5779,3711,3874,6098,2564,2992,2975,2919,4090,3618,4546,5613,5073,2095,2966,3985,2658,3692,4254,4636,4468,3576,3113,5499,2377,3169,2621,4924,3752]),(130776,[1792,4439,3714,1854,2635,4039,2483,2668,1821,2858,2569,2641,2972,2376,3149,4435,1230,2362,3858,2953,3474,5077,4238,2621,2600,4152,2909,2959,5895,1395,3745,3203,4360,2645,3792,3633,2923,4806,4634,4867]),(148291,[3833,3804,4077,1802,6883,3406,4579,3218,3736,3276,5623,5092,3801,4102,2365,2606,3134,4112,3777,1966,2952,3824,3623,2866,3730,2915,893,2931,5382,5089,3134,4202,3062,6286,4019,4312,3118,3586,2438,4737]),(138548,[2877,2408,3062,3979,2950,3176,1961,2694,1095,3389,2598,4090,2773,3977,5476,3278,5028,1766,2775,4424,2370,4224,2678,3186,3564,3574,3957,3947,3634,4893,2549,1683,4250,5185,5234,5206,5665,3568,2691,2714]),(142842,[3178,4084,5450,3245,2050,4333,4146,1525,4948,2394,3806,2608,3121,4435,2726,4224,3326,4327,3807,4079,809,2496,1535,5181,4931,3527,3638,3342,2649,3568,4469,5284,4155,4177,2846,2132,4522,5576,4009,2184]),(135032,[4284,5000,3769,5052,4015,3572,3851,3087,2881,4050,3028,1899,3852,4143,1914,4801,5256,1901,2779,1625,3167,5171,3181,3217,3211,2028,5225,1558,3302,3328,4574,2539,2379,2860,1620,2752,3196,2324,3351,5290]),(137766,[4559,4925,2308,3324,4858,4436,4138,3405,4117,3574,1356,2356,1973,3699,2352,2683,4121,6057,3116,5043,4438,3377,3724,3949,3334,2567,3177,4684,3976,2350,1447,2285,3066,2585,4318,3343,5131,2280,3110,2225]),(140691,[3576,5487,2998,2125,5961,3602,3612,4425,4948,2798,2451,3303,2704,2765,3027,2978,3976,4681,2568,4863,4100,2842,3187,5161,3241,2557,4089,3710,4436,3229,1403,2083,3846,1540,3746,2882,5050,4000,4098,2643]),(122528,[3012,2335,3504,2247,3803,3149,1214,2490,4464,3234,1810,4002,4554,2148,1108,2968,2747,3404,2606,2650,4252,3840,2444,2502,2643,3932,4216,4788,1896,5430,3797,3912,3309,2529,3852,3381,1159,2352,2162,2683]),(147357,[3633,5950,4543,6954,3690,3635,3845,4988,3031,3048,2851,2178,3760,4364,3318,5220,6359,2457,3254,1570,3898,3956,3576,3085,3864,3059,2281,3631,3107,4437,5397,3355,4665,2138,2637,3790,3382,1602,2764,4085])]
private def n8_4 : LNR := [(138791,[3203,2586,3800,4205,3852,3473,3034,3831,3111,3300,3172,3436,4094,3192,3737,3281,2659,4165,3714,3863,3495,3448,3067,3573,4156,2717,3521,2729,3534,3197,4244,2598,3846,4409,3309,3662,3331,3311,3165,3771]),(144372,[5291,1441,3383,3797,2273,3856,3986,4196,3154,2927,4765,1574,2419,1203,2048,3934,4956,3517,5499,4323,4803,2593,3987,3757,3449,3777,4186,2930,3864,4426,2007,4733,2430,4967,3850,3357,3851,3029,5166,4668]),(135583,[3016,1321,1863,4882,4575,4399,4270,1997,2661,4059,4100,3762,3047,5097,2508,4970,3286,2750,3574,4588,4481,3273,3948,3498,3271,3392,1854,3663,1406,2622,2920,3193,4628,814,3326,4131,2501,5369,3000,3568]),(132305,[3560,3048,2910,4081,3685,2859,3691,2073,2652,4285,4322,3949,2871,3876,2266,4728,3793,2503,3721,5615,5051,3566,3562,3049,2578,3549,1627,2467,2111,2968,3219,3495,5165,2283,2573,2510,1363,5805,1816,3060]),(134723,[3529,4700,1193,3218,2422,4235,1870,5435,3389,2663,6086,4431,4602,3913,4463,3452,2853,2526,3089,2202,4279,3472,3756,4025,3705,4611,2474,3618,1915,3053,2965,2570,3411,4226,2054,1480,4026,2240,3483,3089]),(155152,[3930,4783,4258,5659,2756,3477,4319,4641,5943,3818,2385,4621,3286,3970,5313,2003,3615,2287,4093,4226,4017,3726,5119,4478,3105,1738,2629,4175,4078,4837,4832,5320,4871,2754,4846,3198,2613,1883,3948,3602]),(143774,[4060,3589,4243,1364,5033,3911,5156,2795,3543,3649,5510,5643,4037,4131,1658,3760,4075,3607,3610,3490,2504,2331,3068,2166,3781,3793,2119,2450,4447,3576,4999,3465,1760,4044,5377,4124,4125,2597,2664,3520]),(145876,[4022,3648,2221,3348,2627,3526,2220,3699,2348,3677,2237,4236,5276,4164,4617,3538,5066,6192,4001,2375,3328,2759,4434,1916,2736,3700,4120,4124,4369,3694,3842,4548,2812,3375,2793,5005,3059,5731,4283,2210]),(139945,[2106,3666,4791,2648,2274,3905,5173,4368,4876,2182,2585,1972,4082,5713,2693,3497,2765,3746,4486,3298,540,3017,3199,4527,4220,4114,4301,2864,1537,2849,2787,5444,3795,4332,2997,2645,3730,5147,3833,3241]),(137203,[3784,5079,4217,5195,4734,3084,3494,3209,3258,3977,2582,2418,3448,3932,2356,4962,5289,1808,2549,1553,3401,4528,3503,3346,2092,2731,5913,2597,3532,2973,4676,2554,2412,2779,1321,3032,3551,2563,3404,5367])]
private def n8_5 : LNR := [(139274,[3824,3334,3189,3211,3947,3971,3255,4203,4046,3534,3821,2338,3633,3407,4310,3729,2958,3476,3663,4424,3542,3505,3129,3399,2906,3373,3639,3514,2656,2876,4453,3007,3432,3364,4068,3376,3294,3305,2826,3337]),(146520,[4184,2657,4793,4331,1280,3186,2118,4479,4771,3764,4011,2221,2566,1762,1347,3632,4837,4203,5308,3901,5752,1816,3972,3333,4019,4869,2856,3361,4548,3217,3510,4282,3815,5049,4102,4679,2278,3495,4006,4210]),(131179,[3377,2133,2090,3876,4454,2437,4071,2640,3140,4202,4519,4189,2561,4351,2752,4233,4142,2669,3102,4362,2948,2389,4648,2768,5272,3603,2094,2624,2067,3010,2578,2294,4827,1876,2871,2749,1310,5675,2924,3352]),(135520,[2817,4523,3032,5625,3239,3375,3257,3737,1690,2490,1309,3546,2814,2554,5358,3480,5281,1177,2746,3831,1857,3596,2979,3545,3519,4356,1875,3992,3051,4339,2319,3141,4318,4465,4816,5275,4964,2976,1491,2765]),(136517,[3144,3068,2504,2716,1669,3167,3862,4573,3151,4511,4775,4379,4189,3787,4355,4309,2392,3892,2795,1626,5083,3217,3869,4070,3937,4675,2204,2644,3677,3018,3563,4054,5171,3857,1787,2101,5286,1236,2143,2061]),(142425,[1743,3956,4292,2306,2674,3724,3411,3512,2638,3118,4958,1763,4074,3555,3826,3879,1664,2567,3467,2942,3432,5800,5098,2669,4357,3780,3486,5105,6405,3056,2987,2448,2732,1493,4222,4329,3241,4533,4798,4385]),(143557,[3354,5444,2966,3517,5665,4324,4106,4876,3848,3665,2324,3685,2420,3660,2009,2387,3919,5861,3062,5275,4079,3881,3310,3924,3519,3050,4509,4113,4843,3343,785,2374,3654,2968,2918,1818,4572,2971,3302,3257]),(148136,[4414,4196,2896,3575,3811,3562,1973,3151,2186,4109,3480,4066,4159,3201,5134,2364,4615,6064,2585,3250,3553,3876,4112,2063,3346,3649,4373,5302,2408,3146,4420,6064,2346,3023,1776,4205,4357,5710,4237,3379]),(140800,[1960,4045,5566,4115,2095,4625,4628,1253,4525,1678,3987,2937,3575,4348,3051,3443,3074,4119,4051,3751,990,2959,953,5489,4234,3933,4058,3904,1988,2936,3870,5446,3531,3777,3142,2741,4231,4694,4020,3078])]
private def n8_6 : LNR := [(141655,[4564,2561,3768,2676,3368,3547,3515,3722,2773,2789,3582,3311,3958,3364,4112,3353,3804,3662,3312,3893,3527,3456,3492,3952,4583,2896,4031,3459,3653,3830,4185,3282,4134,3126,3794,3063,3382,3528,3061,3587]),(142218,[4628,1887,5291,3798,2522,3822,2567,4731,3909,3894,3895,3499,2329,1504,2635,4174,4313,3216,5951,3748,4412,1708,3463,3108,3581,4906,4129,2469,3175,2455,1602,3449,3015,3625,4108,4517,3707,2664,5018,4794]),(144373,[3476,4533,2632,1485,5558,3074,4257,2723,3695,4997,5262,4371,3763,3749,3646,2608,3545,3428,5830,3486,3369,3457,1881,3067,3796,3318,2242,2592,4417,3465,3827,4964,2042,3588,4704,4579,4050,2415,1101,5381]),(137749,[3023,4135,3403,5272,3270,2161,3750,3089,1047,3981,1800,5095,3184,2606,3464,4739,3465,1765,2157,3556,2278,2617,2272,2365,3995,5124,4111,4362,3567,3900,3801,2099,3745,5716,5884,3870,4748,3637,2203,2493]),(147922,[4775,3482,3260,5285,2151,3611,2294,2983,6284,3420,2932,6613,4381,3902,3909,2648,1573,3686,4169,2515,3124,4721,5836,4288,1651,2821,4777,3619,3082,5243,3582,4256,3637,2861,5009,2270,3193,3104,3397,3578]),(122977,[3190,2738,3765,717,3435,3323,1573,3127,4423,4235,702,2645,3606,4077,2562,4098,2720,2156,1719,3875,3930,3942,2330,3320,3027,2878,3685,4688,1918,5100,3287,4240,2333,4098,1989,4512,1273,1332,3604,2805]),(137961,[4154,5720,2233,3238,5116,3628,4492,3704,4223,2689,1787,3564,1721,2969,1906,2222,4146,6194,3524,5356,4180,4174,3449,4227,3629,2526,3809,4369,3840,1633,1986,2495,3834,3124,3718,2580,4775,2778,3084,1165]),(143546,[2915,3262,2773,3669,4002,4632,3279,4137,3006,4719,3510,2888,3928,2751,5167,1273,3974,5364,2218,3331,3542,2524,3994,1467,3472,4469,4164,3405,2623,4373,3874,4696,2360,2919,1627,4386,4732,5903,4468,3750])]
private def n8_7 : LNR := [(140409,[4035,2650,3660,3225,4160,3303,3759,3918,3023,3345,3493,2575,3751,3102,3707,2948,3012,3637,3992,3910,3493,3797,3558,3959,3828,2934,3699,3917,2716,2837,4786,3192,3534,3960,3623,2901,3826,3672,3475,3497]),(131099,[1925,4780,3433,2256,1765,3120,4357,3080,2595,3142,3941,3165,3226,2445,2484,4095,1699,2961,3285,3150,2046,5365,5801,838,3999,3917,3172,4663,5018,1146,3955,3055,2770,3034,3884,3964,2797,3076,3727,3968]),(150406,[3256,4055,4787,2422,5956,3792,4419,3383,3346,4269,6386,4501,4525,3964,3321,3728,2614,3773,3993,2726,3542,3495,1971,3569,3643,2699,1038,3445,4873,5321,3080,3387,1787,4178,4843,4183,3636,4023,3956,4521]),(139059,[2669,4535,2384,3432,2860,4837,2986,5238,3643,2452,3531,4203,3314,3593,4564,3850,4256,2130,3638,1465,5658,2705,4070,4501,4727,4288,1151,4170,3070,3038,3882,3859,4638,4071,2083,1822,4156,1289,3294,3007]),(139128,[3067,4454,4980,5023,3249,2390,3605,3099,3250,2505,4096,2196,2602,4328,2675,4793,5786,4211,3400,1282,3747,4062,2681,3671,2569,2959,4868,2237,3494,4767,5911,1642,3531,1810,2473,3455,3328,2935,3477,4520]),(129083,[3115,2230,4053,1860,3753,3087,2311,3628,4130,3520,1702,2536,3242,3930,2642,3571,2182,3458,447,3838,4144,3671,2077,4066,4528,3565,4147,4303,3129,5158,3704,4888,2226,3881,3076,5066,615,1650,3456,2498]),(136747,[3753,4948,1703,3288,5048,4289,3862,3219,4499,3064,2102,2280,1994,3792,2134,3003,3415,5347,3459,4900,4168,3135,3023,3396,2514,1552,4038,3785,5022,3073,1796,2975,4937,2713,4223,3356,4806,2325,4045,1766])]
private def n8_8 : LNR := [(142118,[2816,2532,3025,3134,3916,3172,3203,3341,3441,4024,3292,3640,4108,3247,3744,3249,3450,4114,3037,3546,3016,3532,3958,4435,3346,3281,3715,3701,3941,3423,4321,3112,4659,4161,3103,3845,3663,3236,3709,3930]),(142240,[4559,1619,4758,4422,2249,4090,3188,4834,3438,4313,4507,2629,3311,1647,1902,4062,4539,3862,5715,3673,3172,1362,4134,4203,2847,4743,4330,3512,4750,3049,1502,4023,3219,3807,3525,3476,2048,2934,4144,4143]),(146218,[3219,2063,2745,4546,4177,4096,4497,2331,3573,2505,5301,4364,2638,4483,3861,5380,4232,3286,3757,5875,5417,4327,3784,2815,3608,3273,3495,3596,1939,3091,3382,2980,5039,2628,2988,4445,1391,4884,3107,3100]),(133800,[3718,2710,2932,2524,2621,4080,2993,4777,3401,3388,4529,4355,2564,4484,5095,3869,2226,2753,3094,625,5722,3437,3409,3758,4819,4551,2297,3537,2556,2540,2950,2949,4147,3588,1572,1743,5414,2332,3317,2424]),(149271,[5536,3801,3435,5412,2711,3399,4661,3666,4483,5636,2253,5530,3429,4599,3926,2487,743,2217,3378,4465,3757,3437,4846,4695,2303,3655,3513,2481,3653,4891,4575,3643,2433,2175,4399,2888,4057,3461,4973,3669]),(129292,[2169,4113,3854,2516,2400,3405,3227,2991,1954,2378,3257,2607,2280,1345,2913,4277,1188,2844,3498,2984,2548,5764,4110,1847,3576,3912,2055,3710,5591,3061,4220,2993,3438,2258,3636,2446,3703,4614,5069,4541])]
private def n8_9 : LNR := [(142469,[2988,3156,3220,2862,4648,3162,3280,3744,3576,3578,3440,3125,3526,3520,3949,3905,3298,3361,4256,3473,3137,3191,3895,4219,2809,3863,4120,4060,3062,3332,4630,3156,3930,3179,3117,4254,3792,3693,3389,3574]),(137987,[2962,1617,3249,4867,4407,4442,4713,2343,3226,3308,4362,4642,1831,3691,3277,3366,3586,3657,3391,4910,4604,4198,3023,1097,4481,3243,2874,3327,1196,3224,3394,3103,5600,2276,2571,3563,2260,4799,2703,4604]),(137511,[3692,2871,3372,4786,2633,1490,1903,2558,2590,3773,2797,3748,3059,3703,4134,2896,4623,2908,1850,4771,1607,3910,1595,3129,2767,5864,3392,3785,3923,3075,2995,3059,4603,4855,5721,3991,5622,3198,1843,4420]),(132544,[2972,3630,1412,2559,1996,4113,2224,4910,3000,2919,4617,4398,2956,4606,5062,4060,3532,3199,3608,886,5459,2658,2757,3710,3492,5335,1906,3154,2350,2807,3230,2844,4181,4339,2580,1166,4052,2117,4299,3449]),(153490,[4748,2562,3300,4660,2839,3660,3760,4465,5147,3614,3065,5727,3124,4696,5511,2794,3554,2520,2901,5053,3876,4911,5398,5246,2734,3490,3874,2537,3617,4047,4894,4289,1869,3050,5413,2504,2633,2928,5422,3058])]
private def n8_10 : LNR := [(138144,[2189,2744,3034,3815,4374,2543,3604,4011,3753,3847,3146,2974,4059,3223,2791,3550,2839,3723,3753,3562,3417,3312,3701,4143,3102,3625,3441,3158,3459,3134,4173,3124,3783,4054,3457,3208,3661,3806,3369,3483]),(135472,[2141,5009,3710,3257,2076,4028,2863,2855,2327,2914,4459,2660,3594,2874,2737,2924,990,2147,4078,4388,3165,5781,3620,1973,3727,4199,3723,3586,6660,2605,4114,3408,3847,2548,3341,4030,3035,3312,4640,2127]),(145480,[4894,3696,3317,1732,5922,3011,4484,3260,3300,3669,5963,4723,3752,4258,2770,1847,3902,3281,4200,2355,2673,4092,2271,3443,3049,2537,907,3374,5347,3659,3454,4770,3052,5515,4701,4769,2358,3242,3061,4870]),(137554,[3784,3701,2207,3302,2606,2474,1873,3098,2499,3813,1944,3681,3375,3578,5016,2940,4347,1019,2787,3979,2089,3784,2261,3449,4020,3896,3509,3121,2520,3725,2664,1977,5135,4631,6060,5578,5781,4631,2890,3810])]
private def n8_11 : LNR := [(136886,[3234,3271,3321,4358,4064,3757,3297,3541,3764,3712,3671,2705,3924,3035,4112,3466,2894,3823,3274,3348,3020,2828,3650,3763,3436,3046,3765,3029,3250,2355,3686,2720,3367,4564,3599,3547,2738,3021,3703,3228]),(140942,[5317,2666,4002,3281,2008,2930,3853,3572,3768,3018,4648,2613,2769,683,1949,3703,4196,2413,4861,4082,4472,1267,4872,3425,3952,3747,4655,3849,4016,3713,1756,4289,3126,4503,2677,3827,4000,3245,4174,5045]),(131345,[2895,1655,2522,4877,4015,3596,4360,1859,2829,2736,4996,4716,3328,3836,3576,3894,3660,2183,3450,5259,5367,4080,3132,2880,3236,2456,2272,3930,1529,2671,1931,2604,4124,1692,3085,3699,1364,5509,2300,3242])]
private def n8_12 : LNR := [(138573,[2990,3075,4051,3597,3879,4201,3887,2889,3633,4035,4172,3439,3562,3182,4536,3723,3470,3612,3421,3380,2908,2918,3247,3338,2862,2859,4363,3901,3162,3325,3442,2540,3014,3996,3752,3278,3496,2851,3525,3062]),(137907,[4530,1900,5190,4376,1282,3844,2383,3032,3388,2740,3868,3086,2775,1998,1824,3076,4328,3871,5100,4058,4387,843,5903,4040,3346,4183,3058,3213,5068,4042,2060,3304,2316,4097,3408,4213,3604,2753,2915,4505])]
private def n8_13 : LNR := [(139414,[4062,2651,4441,2599,3909,3250,4226,3734,2534,3729,3213,3378,4466,3102,3766,3467,3746,3848,3525,2926,3170,3252,3749,3785,3379,2709,3585,3559,3340,3090,3564,3332,4260,3563,3799,3222,3128,3441,3830,3085])]
private def cN8 : List (List (Nat × List Nat)) := [n8_0,n8_1,n8_2,n8_3,n8_4,n8_5,n8_6,n8_7,n8_8,n8_9,n8_10,n8_11,n8_12,n8_13]
private theorem okm_8 : s105Meta cP8 cZ12 cZ12 cSh8 cWKz cBKz cU8 3072 40 cN8 = true := by decide
private theorem okc_8_0 : s105Hoist cSh8 cWKz cBKz cU8 9437184 3477 483581160 cN8 0 2 = true := by decide
private theorem okc_8_1 : s105Hoist cSh8 cWKz cBKz cU8 9437184 3477 483581160 cN8 2 3 = true := by decide
private theorem okc_8_2 : s105Hoist cSh8 cWKz cBKz cU8 9437184 3477 483581160 cN8 5 9 = true := by decide
private def leafMasks : List Nat := [237053,241405,241143,237051,241403,237499,237435,241627,241147]
private def leafWits_10 : List Nat := [335520,233921,61442,41283,116836,65445,429126,305635,410439,150087,150084,279841,251683,65443]
private def leafWits_11 : List Nat := [963,41282,66241,12836,149285,167840,177446,13635,306439,66247,155681,66244,149283,167843,15237,17633,310432,216834,305640,408038,968,53284,407365,143684,242880,275042,964,21126,53281,346088,350884,143686,177445]
private def leafWits_12 : List Nat := [206432,13640,119237,8834,309633,304038,338722,263040,41288,966,41284,74248,429125,267044,177444,177441,155685,163844,163846]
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
     gridClassifyH1 G == 3 && 0 <= gridSumSq G && gridSumSq G <= 1410 then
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 9)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1024 1272 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 2371 40 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2479 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 2734 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 4096 4559 40 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 9942 40 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 8192 9345 40 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2567 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 8 =>
    have hlt : ∀ p ∈ cP8, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 8) = gridOfPts cP8 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP8 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP8 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP8 cZ12 cZ12 cSh8 cWKz cBKz cU8 3072 3477 40 cN8 okm_8 okc_8_0 okc_8_1 okc_8_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 9 => omega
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
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1410)
    (hgoal : ∀ φ : F2 → ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4 →
      (∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
        4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 →
      0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1410 →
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
  have hφ_cls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 := by
    rw [hφ_supp, gridClassifyH1_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1410 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_ml4 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi
private lemma orbPop_eq_14 : ∀ oid : Fin 9, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1410)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 3) &&
      0 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1410) = true := by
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
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3)
    (hlof : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1410)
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
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3)
    (hlof : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1410)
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
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hMax2 hNd3 hEmp hSsqHi
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hml4 : maxLineF S0 ≤ 4 := (maxLineF_le_iff S0 4).mpr fun d hd r => by
    rw [lineCount_filter_eq]; exact hml4_raw d.1 d.2 r (dirListF2_ne_zero d hd)
  have hcls : gridClassifyH1 (gridOfSet S0) = 3 := by
    unfold gridClassifyH1
    have hle2 : gridMaxC4 (gridOfSet S0) ≤ 2 := gridMaxC4_le_two S0 (fun d hd => by
      simpa only [S0, lineCount_filter_eq] using hMax2 d (by simpa [dirListF2] using hd))
    have hnd : 3 ≤ gridNd2 (gridOfSet S0) := by
      rw [gridNd2_ofSet]; simpa only [S0, lineCount_filter_eq] using hNd3
    have hemp : gridHasEmp (gridOfSet S0) = true := by
      rcases hEmp with ⟨d, hd, r, hr0⟩
      exact gridHasEmp_of_exists S0 d (by simpa [dirListF2] using hd) r (by simpa only [S0, lineCount_filter_eq] using hr0)
    rw [if_neg (by omega), if_neg (by omega), if_pos hemp]
  have hssq_lo : 0 ≤ gridSumSq (gridOfSet S0) := Nat.zero_le _
  have hssq_hi : gridSumSq (gridOfSet S0) ≤ 1410 := by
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
end Support14H1L3S1Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  Support14H1L3S1Proof.solution_aux
