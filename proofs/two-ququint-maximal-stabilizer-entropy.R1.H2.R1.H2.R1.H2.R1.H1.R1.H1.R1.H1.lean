import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
namespace Support14H1L1S1Proof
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
private def aP0 : List Nat := [0,2,5,6,7,10]
private def aH0 : List (List (List (Nat × Int))) := [[[(10,69),(11,248)],[(6,804)],[(0,853),(14,11)],[],[],[]],[[(7,804)],[(10,-169),(11,194)],[(8,332)],[(4,817),(18,6)],[(0,865)],[]],[[(1,853),(15,11)],[(9,332)],[(10,-114),(11,-151)],[(2,830),(12,34)],[(6,313),(16,7)],[(0,844),(20,3)]],[[],[(5,817),(19,6)],[(3,830),(13,34)],[(10,-8),(11,66)],[(2,834)],[(4,827)]],[[],[(1,865)],[(7,313),(17,7)],[(3,834)],[(10,146),(11,-211)],[(8,803)]],[[],[],[(1,844),(21,3)],[(5,827)],[(9,803)],[(10,257)]]]
private def aG0 : List (List (List (Nat × Int))) := [[[(16,422)],[(19,334)],[(17,411)],[(2,9246)],[(1,9640)],[(3,9233)],[(14,427)],[(1,8616),(6,673)]],[[(9,513)],[(18,379)],[(0,9648)],[(3,1376),(11,483)],[(8,592)],[(0,8514),(4,729)],[(20,297)],[(0,1904),(4,53),(5,711)]],[[(7,647)],[(10,488)],[(12,453)],[(15,424)],[(13,438)]]]
private theorem ok1_0_0 : h1c aP0 33 200 32 8 aH0 aG0 0 15 = true := by decide
private theorem ok1_0_1 : h1c aP0 33 200 32 8 aH0 aG0 15 15 = true := by decide
private theorem ok1_0_2 : h1c aP0 33 200 32 8 aH0 aG0 30 15 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,3,4,5,6,7,9,10,11,12,13,15,16]
private def cSh0 : List (List Nat) := [[11,0,1,0,2,3,4,6,7,8,9,10,7,11],[0,11,1,1,6,2,3,5,11,7,8,9,8,7],[1,1,11,0,4,5,6,3,9,10,11,7,10,9],[0,1,0,11,3,4,5,2,8,9,10,11,11,10],[2,6,4,3,11,0,1,0,2,3,4,5,7,8],[3,2,5,4,0,11,0,1,6,2,3,4,11,7],[4,3,6,5,1,0,11,1,5,6,2,3,10,11],[6,5,3,2,0,1,1,11,3,4,5,6,8,9],[7,11,9,8,2,6,5,3,11,0,1,1,2,3],[8,7,10,9,3,2,6,4,0,11,0,1,6,2],[9,8,11,10,4,3,2,5,1,0,11,0,5,6],[10,9,7,11,5,4,3,6,1,1,0,11,4,5],[7,8,10,11,7,11,10,8,2,6,5,4,11,0],[11,7,9,10,8,7,11,9,3,2,6,5,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,13,20000),(7,10,13,20000),(5,8,13,20000),(2,11,12,20000),(2,11,12,20000),(5,8,13,20000),(7,10,13,20000),(2,10,13,20000),(2,10,13,20000),(7,10,13,20000),(2,9,11,20000),(2,9,11,20000),(6,11,12,20000),(2,11,12,20000),(2,11,12,20000),(6,11,12,20000),(2,10,13,20000),(2,10,13,20000)],[(3,8,10,20000),(3,8,10,20000),(5,8,12,20000),(5,8,12,20000),(6,8,13,20000),(6,8,13,20000),(7,10,12,20000),(7,11,13,20000),(7,11,13,20000),(7,10,12,20000),(4,9,12,20000),(4,9,12,20000),(4,9,12,20000),(2,11,13,20000),(2,11,13,20000),(4,9,12,20000),(3,8,10,20000),(3,8,10,20000),(7,10,12,20000),(3,8,12,20000),(3,8,12,20000),(7,10,12,20000),(7,11,13,20000),(2,11,13,20000),(2,11,13,20000),(7,11,13,20000),(5,8,12,20000),(6,8,13,20000),(3,8,12,20000),(3,8,12,20000),(5,8,12,20000),(6,8,13,20000)],[(7,8,13,20000),(7,8,13,20000),(4,11,12,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(4,11,12,20000),(7,8,13,20000),(3,9,13,20000),(3,9,13,20000),(7,8,13,20000),(6,9,12,20000),(3,9,13,20000),(3,9,13,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000)],[(7,9,13,20000),(7,9,13,20000),(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : List (Nat × List Nat) := [(72076,[3409,2943,3009,2286,2906,3095,2727,2759,3134,3154,3354,2962,2960,2740,2684,2909,2285,2591,2306,3038,2235,2908,2001,2575,2793,2313]),(80035,[2771,3907,2826,2565,1864,2906,3259,4205,2207,3294,1989,2741,4379,2260,4377,3807,3921,2353,3959,3186,2427,4350,2454,3878,2273,1877]),(76316,[3862,2494,3046,2292,2766,2882,1422,1219,2966,3243,2620,3439,3798,3565,2456,3630,4005,3320,4335,2719,3903,731,2913,2912,3396,2382]),(86026,[3611,4228,2801,3345,2910,2717,3175,3820,2395,3982,2670,3590,4174,2570,3972,4346,4594,3708,3210,2583,2605,4530,2270,3466,2598,2156]),(77951,[2965,1766,2467,2484,4088,3673,4380,4101,4186,2189,2094,2765,2472,4128,2729,4059,3402,2799,2770,2778,3971,2703,3159,1259,2308,2256]),(80673,[2654,1877,3998,2693,3238,1183,3638,2190,3624,4206,4183,2897,3219,2804,3810,1664,3808,2786,2197,4430,3520,3680,3821,2572,2612,3369]),(80139,[3252,1485,3914,3138,3745,2619,1616,4407,3442,1972,3040,2578,3569,3148,4496,2641,1859,4279,3344,2406,2111,2525,2585,3643,4475,3850]),(68752,[1378,2469,1181,3015,4385,2889,1566,2363,912,2410,2421,3608,3639,2649,3256,2981,2450,2014,1875,2908,3528,3059,3265,2353,3406,2772]),(77539,[2373,4004,3490,2766,2668,2400,3943,3011,3150,3805,2596,4158,1985,1909,3145,3132,1555,879,4331,2514,3009,2539,3316,2356,4351,4154]),(75127,[2051,3707,3847,3456,4324,2908,2828,2869,2213,2762,3479,2423,1785,2126,2207,3081,2018,4351,4519,3327,3338,2661,2382,2940,664,2861]),(79113,[3787,3711,1247,3525,3186,3654,4356,2899,2587,3295,4244,1394,2939,3025,3773,2939,2728,3073,1860,2624,3159,1131,3339,4204,2730,3704]),(74141,[2865,3443,3047,2909,2221,2205,2709,4227,2169,2641,3508,3027,3845,4320,557,1526,4083,2331,2816,1986,2054,2948,2674,2891,2443,4696]),(79676,[2610,3698,3169,3631,2306,2684,2847,3507,3557,4242,3255,3447,1611,1650,3074,4481,2501,1525,3344,2674,2568,2952,3672,1824,4451,4396]),(72846,[4548,2198,2283,4211,1765,2296,2790,2837,2166,2219,3080,2693,1178,3486,2452,1814,2412,2207,3683,3053,3564,3777,3331,4066,3441,1296])]
private def n0_1 : List (Nat × List Nat) := [(70774,[2989,3043,2813,2211,2522,2175,3058,2877,2847,2896,3060,2634,2821,2832,2680,2768,1820,3004,2689,2753,2848,2930,2141,2725,3267,2371]),(74565,[3479,2179,3212,1487,2785,2629,1503,1323,2805,4651,2192,3299,3378,3702,2780,4024,3930,3452,3510,3277,2442,1090,3063,3015,2724,2634]),(75902,[3244,1962,3148,967,1942,3649,1968,2022,2373,4429,2927,3311,2672,3954,2767,4379,3717,2847,3558,3318,3102,1179,3092,3572,2964,2839]),(66195,[1457,2063,1531,2516,4312,3466,1433,2276,1129,2008,2260,3114,2949,1906,3081,2762,3405,1717,1675,3165,3023,3342,2266,2795,3378,3166]),(74377,[3378,2018,2226,1949,3716,3782,4388,4235,4110,2013,1756,2273,2422,3482,2506,3367,3029,2181,2861,3262,3770,2818,3432,1213,1715,2475]),(83426,[2356,2292,3399,2334,3498,1563,4062,2255,3597,3423,5068,3813,3205,3274,4111,1750,3996,3109,2112,4823,3298,3679,3589,2596,3241,2983]),(77128,[1567,4326,3230,3163,2850,3569,1924,2251,5039,3215,1688,2701,2776,3873,2615,2421,2916,3688,1416,2526,2902,3304,3709,4130,3220,2109]),(75535,[4836,2803,2626,4826,2945,2188,2561,1992,1920,2128,2714,2568,567,4291,2578,2662,3077,2548,3686,3098,2584,4049,3582,3342,3098,2266]),(78245,[2616,4302,3282,3449,3025,2431,2333,3077,4293,3300,3466,3754,1612,1939,3415,3840,3170,1045,3637,1933,3129,2318,2569,2131,4024,4155]),(76056,[2668,3305,4323,3796,3947,3773,2974,3016,2489,3066,3348,3590,2667,1328,2008,2035,2093,3762,4096,3303,3881,2128,2112,3356,712,2280]),(80498,[3518,3517,988,4421,3412,3408,5209,2161,2720,2950,3800,2373,3641,3099,3710,3436,2460,3430,2301,2856,2473,1360,2441,4198,2843,3773]),(76255,[1723,2533,4216,4688,3159,3549,2520,3763,2560,3861,3908,1747,2818,1817,2000,2503,2287,3714,3797,3315,4691,2374,2893,2586,1534,1699]),(80472,[2320,4184,2766,3732,3261,3168,2956,2695,3891,3897,3297,4086,1785,2436,2855,3271,2923,2056,4486,1177,3114,3244,2538,1363,4723,4248])]
private def n0_2 : List (Nat × List Nat) := [(73899,[3157,2777,2453,2704,2537,2951,2935,2480,2961,3007,3613,3403,3174,2940,2604,3162,1872,2943,3054,2663,2704,3551,2326,2688,2635,2605]),(80584,[3001,3550,3008,2930,2346,2979,3805,3754,2663,3658,2200,2631,4520,1909,3615,3256,4648,2360,3601,1855,2675,4481,2697,4281,2604,1557]),(79826,[3347,1387,3893,3068,3372,3290,1791,3710,3461,1853,2906,2217,3679,3271,4663,2846,1904,4035,3473,1766,2106,3170,3304,3339,3452,4523]),(78119,[2227,4393,2886,3130,2884,3509,1974,2683,4920,3541,1781,2523,3264,3718,2102,2004,1984,3464,1725,3105,3440,3360,3512,3826,4020,2144]),(67344,[1421,2581,1580,3263,3828,2661,1445,2381,849,1679,1771,3682,3782,1915,3066,3074,2644,1864,1601,2857,3957,3129,3397,2768,2598,3551]),(83364,[2039,1943,3402,3203,3328,2061,3886,1658,3578,3503,4588,3007,3145,3390,3770,2167,4086,3222,2992,4730,3259,4130,4130,2035,2578,3534]),(77147,[3316,3346,770,3825,3270,3629,4865,3062,2485,3108,3563,1531,3432,2459,3022,3137,2624,3416,2544,3752,1784,1024,2822,3443,3559,3359]),(75128,[3182,3542,2758,2336,2755,1959,2821,4242,2368,2745,3429,3208,3151,3792,347,2041,4091,3289,2355,1937,1828,3211,3444,3014,2584,4699]),(74163,[4983,2381,2641,4354,2411,2469,2604,2812,2132,2295,2485,3573,459,3271,3038,1740,3293,2485,2954,3418,2770,3432,2994,3626,3614,1929]),(78093,[2159,4906,3143,2997,3032,2225,2835,3560,3484,3432,3533,3448,941,2258,3514,4078,2296,1043,4334,2479,2984,2182,2883,2284,4093,3970]),(71320,[2616,3291,3172,2517,1802,2525,2294,4401,2195,2415,3328,2644,3159,3841,817,1648,4183,3066,2444,2947,1990,2799,1479,2121,3271,4355]),(77069,[3417,3586,988,3132,1991,2817,5390,2621,2653,2861,3043,1784,2750,2823,4096,3170,2607,3791,1988,3273,3377,1502,2580,3978,2627,4224])]
private def n0_3 : List (Nat × List Nat) := [(72245,[3440,2989,2588,2784,2366,2892,2513,2883,3280,2716,3745,2960,3146,2646,2847,2534,2620,2878,2565,2546,2680,2644,2107,2494,3135,2247]),(83960,[2762,2204,3762,3185,3478,1476,3261,2012,3678,3069,4905,3206,4068,3171,3404,2548,3383,2335,2660,5226,3815,3800,3583,3089,2856,3024]),(79014,[2955,1602,3486,2764,3640,2596,1527,4476,3500,1759,2909,2896,3249,3096,4681,3298,1908,4005,3570,2789,1503,2649,3631,3720,3304,3501]),(76354,[1611,4470,2862,2917,3200,3629,2071,1607,5166,2967,1808,2722,3189,4249,2574,1729,2403,3330,2882,2636,2779,3277,3568,3977,2525,2206]),(78654,[3370,1694,2738,2452,4200,3568,4322,3761,4610,2251,2487,2606,3176,3621,2277,4267,3021,2166,2624,2095,4649,3204,2713,1873,2309,2600]),(74139,[2583,3325,4690,3646,3982,3110,2744,3473,2217,4381,3050,2433,1794,1880,2700,2389,2112,3928,2971,3290,3809,1953,1814,2613,727,2525]),(77611,[3389,3623,1368,4498,3051,3082,4763,2189,2787,2646,2467,2255,3774,2448,3353,3244,2810,3367,2535,3904,1924,1008,2501,3400,2932,4293]),(72675,[2931,3654,2896,2454,2804,1766,2649,3695,1960,2047,3574,1900,3026,4016,226,2514,3412,3343,3217,2536,1902,3243,3634,2676,2447,4153]),(73677,[4436,2121,2465,3769,2644,2839,3452,2035,1869,2473,2507,3341,193,3628,2901,1677,2694,2995,3241,2271,3053,4306,3171,3930,3225,2441]),(77494,[4735,2678,2931,4670,1722,2270,2840,2905,2100,2546,1874,3358,1161,5036,3567,2279,2040,3071,3329,2871,3852,3660,2849,3004,3207,2939]),(71321,[3781,3233,3467,1943,2795,2260,2386,4026,2041,2481,2563,2085,3273,2355,33,1852,3265,2595,2091,3336,1907,3441,3148,3248,2678,5038])]
private def n0_4 : List (Nat × List Nat) := [(72786,[3059,2957,3550,2695,2361,3010,3197,2656,2918,2576,3162,3600,3179,2731,2809,3062,2305,2772,2120,2561,2337,2898,2518,2507,2866,2380]),(82423,[3270,4493,3079,2487,2998,3057,3545,3380,2036,3380,2141,2491,4206,2820,4269,3647,4364,2970,3856,2821,2339,4453,2542,3252,2751,1776]),(78309,[3985,2472,3680,1184,2328,3851,2401,1477,2287,4547,1962,3681,3309,3578,2648,2913,3397,3337,3711,3372,3879,1256,3162,2872,3611,3409]),(83667,[2955,4182,3749,2412,2702,3342,3792,3830,1435,3848,2354,2147,3889,2964,4122,3595,3884,3306,3517,2473,3026,4746,2723,3419,3182,2073]),(73854,[3707,1779,2392,1570,3695,3347,4032,3746,4401,2162,1860,2365,2601,2992,2432,3330,3430,2065,2928,2457,3963,3481,2749,1747,1673,2950]),(81598,[1799,2071,4053,3241,2832,1730,3629,2433,3778,2852,4384,3092,3705,3262,3478,1944,3972,2677,2820,4848,3751,3322,3144,2915,2918,2948]),(79891,[2935,1738,3042,2420,3486,2740,2266,4200,3515,1904,2884,3221,3646,3090,4427,2709,1491,4566,3944,2596,1986,2933,3532,3471,3404,3745]),(77843,[2330,4367,2131,3039,2613,4025,1900,2228,5371,3269,2265,2372,2940,3404,2045,2115,2679,3640,2195,3290,2614,4110,2980,3386,3792,2743]),(77033,[2242,4720,3196,2524,3544,2177,2955,3027,3600,3024,3881,3373,989,1802,3461,3456,2701,1374,4139,2282,3102,2184,2855,2332,4402,3691]),(74733,[2767,2840,4224,4456,3622,3346,2015,3568,2452,4148,2896,2214,2178,1240,2370,3259,2073,4247,2909,3482,3759,2363,2134,2651,857,2663])]
private def n0_5 : List (Nat × List Nat) := [(71527,[2995,2803,3235,2804,2194,2828,2953,2430,2919,2628,3357,3048,3060,2720,2870,3338,2204,3012,2330,2355,2511,3077,2618,2253,2740,2245]),(81769,[3474,4304,3041,2763,2575,2766,3466,3640,1799,3263,1968,2101,4486,2397,3761,3793,3941,2836,4092,3323,2527,4677,2806,3290,3032,1648]),(76372,[3523,2111,2869,1065,2016,3733,2641,1518,2485,3794,2552,3757,3534,3282,2214,3227,3158,3273,4269,3303,3535,1406,3106,3435,3695,2871]),(67683,[1315,2397,1277,3435,3401,3047,1409,2551,1385,2281,2767,2834,3658,2251,3153,2037,2865,1863,2659,2581,4169,2982,3128,2192,3205,2841]),(75242,[3216,1899,2450,2067,4381,2958,4344,4015,4217,1945,1708,2776,2481,3248,2536,3381,3434,2977,2791,2445,4110,2617,2805,1634,2794,2013]),(81548,[2525,2225,3542,2623,3289,1624,3626,1813,3674,3462,4452,3074,3029,2712,3703,2145,3883,3305,2196,4614,3339,3986,3852,2593,2807,3455]),(80204,[3606,2136,3179,3079,2910,2458,1202,4326,3333,2002,2819,3009,3350,3879,5110,2913,1649,4189,3494,3103,2837,2853,2861,2945,2841,4121]),(77778,[4442,2276,3577,4680,3032,3464,3157,1774,1575,1952,2367,3305,680,4196,2753,2721,3305,2402,2872,2862,2819,4057,3408,3881,3609,2612]),(80304,[1857,4284,3348,2731,2673,2884,3627,3964,3444,3322,3763,4216,1796,1839,3048,3896,1819,887,3989,2670,3201,2440,3304,2995,4381,3926])]
private def n0_6 : List (Nat × List Nat) := [(71552,[3360,2958,3088,2729,2505,2671,2743,2605,2968,2966,3103,2607,2801,2415,3193,2898,2817,3193,2236,2093,2453,2721,3362,2116,2517,2434]),(79236,[3958,2251,2934,1466,2246,3548,1931,1564,2523,3878,2748,3040,3337,2789,1881,4124,3250,4279,4003,3447,4374,2027,3547,3245,3457,3389]),(75078,[1540,3429,2344,3033,2808,3443,2322,1922,5119,3533,1557,2761,2116,2447,2274,2488,2707,4039,2345,2649,2590,4317,2849,4266,3547,2633]),(67221,[1069,2794,2010,2820,2973,4087,1584,2771,933,2277,2262,2544,3062,3076,3719,2002,3056,1998,1700,3051,3829,2958,2207,1723,3152,3564]),(76487,[3305,1776,2610,2707,3213,2383,4831,4027,4200,2483,1554,2966,2555,3833,2395,3732,2924,2837,2571,2312,4740,3092,2410,1993,2063,2975]),(81400,[2313,1194,3658,3447,3147,2086,3650,1823,3608,3849,4508,3110,3602,2852,3510,2279,3653,1987,2645,4280,2873,4165,3970,2688,3134,3369]),(74174,[2537,3440,3058,2132,2604,2178,3327,4410,1807,2754,3570,2934,3338,3838,0,2038,3900,2957,2945,1866,1618,3053,3657,3497,2294,4422]),(71839,[4104,2833,2309,4003,2139,2465,2458,2416,2252,1122,2745,3090,205,3499,2976,2535,3453,2622,3706,3989,2481,3273,2724,3308,3675,1457])]
private def n0_7 : List (Nat × List Nat) := [(72553,[3059,2976,3223,2908,2295,2902,3080,2710,2844,2629,3255,2926,2973,2575,2721,3301,2244,3239,2426,3010,2290,2880,2885,1956,3095,2151]),(80813,[1666,2289,3064,2380,2309,1537,3761,2527,3535,2547,4623,3578,2778,3178,4242,2731,3952,3355,2729,4987,3486,3440,2993,3340,2586,3200]),(78700,[3726,1702,3348,2555,3391,3762,1512,4083,3599,1902,3378,2246,3551,2635,4419,2162,2229,3540,3491,2609,1598,3123,3627,3323,3200,3989]),(74695,[1232,3272,2505,4076,2001,3259,1864,2651,4716,3813,2000,2068,2968,3521,2251,2425,2371,3374,2265,2708,3184,3314,3233,4181,3432,2011]),(68904,[1545,2550,835,2515,4177,2968,1788,2752,1352,2559,2702,4144,3184,2087,3122,2519,2923,2697,1727,2425,3588,3404,2674,2200,3525,2942]),(75511,[2289,2754,3964,4135,3433,3768,3219,3559,2619,3111,3109,3828,2572,819,2106,1873,2358,4061,4111,2807,3646,2252,2167,3551,839,2561]),(77566,[3911,4122,1076,4272,3564,3188,4589,2112,3186,2525,3427,1547,3640,2859,3332,2865,3581,2975,2456,3128,1823,769,2520,3571,2928,3600])]
private def n0_8 : List (Nat × List Nat) := [(72478,[2829,2792,3517,2929,2220,3333,3072,2221,2783,2363,3135,2906,3108,2774,3099,3442,2421,2791,2257,2508,2341,2955,2930,2529,2620,2603]),(83573,[3415,4276,3361,2915,2964,3164,3564,3893,1785,3549,2497,2392,4613,2535,3888,3377,4425,2659,3538,2440,2867,4295,2903,3275,3404,1579]),(76323,[3696,2018,3267,1565,2503,3389,2049,1436,2392,3833,2477,3073,3222,3142,1978,3912,3710,3734,3712,3399,3709,1475,2559,3094,4035,2944]),(80749,[4036,2151,3511,1952,2226,4099,2067,2038,2478,3628,2764,3485,3264,2796,2093,4138,3808,3271,3177,3626,4473,1432,3164,3656,4094,3322]),(72246,[3254,1623,2245,1774,3820,2690,4408,4217,4569,1849,1595,2639,2248,3078,2280,3716,3295,2230,2707,2414,3628,2467,3669,2434,1592,1805]),(83885,[1882,2171,3718,3533,3626,1554,3827,1980,3852,3410,4461,3777,3559,3882,3500,2329,3929,2746,2553,5224,3027,3633,3452,2376,2652,3232])]
private def n0_9 : List (Nat × List Nat) := [(71536,[2994,2885,3667,2722,2359,2697,3242,2511,2669,2219,3069,3110,3062,2634,2670,3115,2153,2781,2392,2588,2388,2808,2731,2675,3086,2309]),(80936,[3268,4505,2993,2045,2451,2823,3464,3499,1880,3153,2493,2055,3687,2235,4297,3633,4377,3351,3869,2565,2890,4425,2975,3401,2956,1646]),(77322,[3808,2564,3145,1248,2215,3695,1946,1808,2581,3727,3236,3124,3619,3278,2160,3196,3464,3423,4205,3274,4167,914,3411,2819,3707,2588]),(63694,[1651,2333,1580,2342,3602,2509,917,2317,1094,2898,1966,2663,2974,1897,3380,2916,2793,1387,1128,3296,3534,3235,2656,3046,2363,3217]),(77051,[3053,560,2747,2789,3827,3777,4207,3962,4404,2344,2015,2562,2904,3069,1905,4820,3628,2035,2580,2072,3878,3388,2770,2717,2371,2667])]
private def n0_10 : List (Nat × List Nat) := [(71955,[3015,2768,3277,2754,1862,3315,3043,2513,2973,2466,3408,3029,2972,2584,2956,3087,2476,2870,2329,2358,2477,2976,2753,2283,2772,2639]),(82828,[2899,3915,3500,2670,2734,3753,3535,4024,1515,3982,2147,2200,3909,2665,4097,3296,4487,3231,3366,2662,2728,4709,2699,3006,3084,2015]),(75089,[1055,4432,3027,3070,2253,3534,2156,1835,5116,2786,1034,2899,2841,3853,2545,2426,2984,3355,2170,2962,2623,3214,2985,4513,2737,2684]),(65801,[1271,2492,1559,3281,3666,2095,1620,2314,837,1849,1929,3513,3964,2227,3322,2909,2814,1814,2012,2578,3902,2282,3467,2196,3115,2773])]
private def n0_11 : List (Nat × List Nat) := [(71988,[3262,3104,3336,3081,2041,2794,3028,2489,2943,2285,2698,3073,3059,2003,3014,2829,2870,3047,2442,2787,2472,2702,2918,2141,2777,2793]),(76720,[3302,963,3815,2369,3813,2344,1736,3644,3700,1815,2371,1987,3685,2893,4562,3200,1745,4088,3859,2217,1452,2907,2618,3940,3686,4009]),(77785,[1080,4104,3080,3227,2393,3493,2352,2789,5075,3249,1945,3178,2789,4186,2053,2890,2446,4414,1676,2787,2600,2595,4538,3863,3234,1749])]
private def n0_12 : List (Nat × List Nat) := [(75859,[3031,3051,2889,2980,3302,3573,3154,2812,2916,3120,3240,3221,3510,3562,3011,2718,2065,2193,2874,3121,2249,2669,2719,2535,2725,2619]),(83438,[4075,4981,3128,2577,2750,2508,2466,3806,2398,3623,3206,2669,4305,2928,4284,3723,4146,3137,2956,2057,3032,4634,2781,2905,2571,1792])]
private def n0_13 : List (Nat × List Nat) := [(71825,[2731,2605,2999,2427,2809,3233,3089,2703,2565,3588,2677,2922,2623,3393,3288,2605,2580,2353,2844,2609,1893,2849,2701,2709,2319,2711])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2920 221686400 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2920 221686400 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2920 221686400 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,6,7,8,9,10,11,12,13,15,16]
private def cSh1 : List (List Nat) := [[11,0,1,1,3,4,5,6,7,8,9,10,7,11],[0,11,0,1,2,3,4,5,11,7,8,9,8,7],[1,0,11,0,6,2,3,4,10,11,7,8,9,8],[1,1,0,11,5,6,2,3,9,10,11,7,10,9],[3,2,6,5,11,0,1,1,6,2,3,4,11,7],[4,3,2,6,0,11,0,1,5,6,2,3,10,11],[5,4,3,2,1,0,11,0,4,5,6,2,9,10],[6,5,4,3,1,1,0,11,3,4,5,6,8,9],[7,11,10,9,6,5,4,3,11,0,1,1,2,3],[8,7,11,10,2,6,5,4,0,11,0,1,6,2],[9,8,7,11,3,2,6,5,1,0,11,0,5,6],[10,9,8,7,4,3,2,6,1,1,0,11,4,5],[7,8,9,10,11,10,9,8,2,6,5,4,11,0],[11,7,8,9,7,11,10,9,3,2,6,5,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(7,9,12,20000),(7,10,13,20000),(7,10,13,20000),(7,9,12,20000),(4,8,13,20000),(3,11,12,20000),(3,11,12,20000),(4,8,13,20000),(2,9,11,20000),(2,9,11,20000),(7,9,12,20000),(2,9,13,20000),(2,9,13,20000),(7,9,12,20000),(7,10,13,20000),(3,10,13,20000),(3,10,13,20000),(7,10,13,20000),(5,11,12,20000),(6,11,13,20000),(3,11,12,20000),(3,11,12,20000),(6,11,13,20000),(5,11,12,20000),(2,9,13,20000),(3,10,13,20000),(5,13,13,20000),(5,13,13,20000),(3,10,13,20000),(2,9,13,20000)],[(3,8,10,20000),(3,8,10,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(4,9,13,20000),(4,9,13,20000),(7,10,12,20000),(7,10,12,20000),(6,11,12,20000),(6,11,12,20000),(3,8,10,20000),(3,8,10,20000),(5,8,13,20000),(5,8,13,20000)],[(6,8,13,20000),(6,8,13,20000),(7,11,12,20000),(7,11,12,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(7,11,12,20000),(7,11,12,20000),(6,8,13,20000),(6,8,13,20000)],[(6,8,12,20000),(6,8,12,20000),(7,8,13,20000),(7,8,13,20000),(4,11,13,20000),(4,10,12,20000),(4,11,13,20000),(4,10,12,20000),(5,9,12,20000),(5,9,12,20000),(4,11,13,20000),(4,11,13,20000),(6,8,12,20000),(7,8,13,20000),(6,8,12,20000),(7,8,13,20000),(5,9,12,20000),(5,9,12,20000),(4,10,12,20000),(4,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : List (Nat × List Nat) := [(81302,[3557,2775,3383,3153,2818,3978,3283,3133,3000,3355,3051,3217,2964,3105,2744,3335,2996,3056,2788,3473,2544,3392,3538,3681,2460,2523]),(79368,[2428,3295,4151,3250,3700,2143,4287,2558,2165,1755,2466,1466,2059,3713,3234,4134,2099,2106,3207,4290,3460,2983,3217,3855,3884,3463]),(81695,[3870,4038,2757,4894,2874,3731,4001,2342,1696,2973,3452,2396,4165,3620,2076,2479,2992,3404,4241,2260,3817,3617,1921,2027,2575,3477]),(78976,[3474,3885,2571,3955,2363,3580,4172,2461,667,2833,3587,3180,4081,3673,2692,1595,3189,3379,3819,2260,3629,2917,1715,3306,2627,3366]),(76622,[3320,3814,2326,1923,3890,2398,1979,1845,2296,2332,3753,3630,2409,1566,1882,3201,2633,4223,2554,2069,3012,4489,4148,3741,3774,3415]),(80476,[1628,1628,3085,3169,4278,2950,2336,4370,3311,2294,3270,3741,3536,4270,2937,1589,2010,3505,3998,3305,2298,3887,3490,2846,2522,4223]),(78318,[2305,1946,2605,3074,2284,2399,2804,3105,2371,3895,2490,2173,4928,1959,3932,2669,4370,2132,3431,2496,3377,3092,4918,3288,3233,3042]),(72071,[2023,2379,3294,2161,1792,3552,1336,2492,2488,2845,2076,3409,2537,4463,2768,4357,2929,3207,2915,1872,4503,1865,3026,2818,1683,3281]),(84397,[3720,2201,3071,2689,2333,1500,3358,4350,4454,3648,4199,3413,2550,2513,2875,3582,3138,3855,3062,3135,5187,3384,1655,4352,3269,2904]),(77376,[2521,3261,4567,2214,2766,3184,4687,3146,4447,2969,2324,2822,3175,2493,2331,3131,3763,3620,2513,1224,1130,2605,2232,2512,3834,3905]),(75872,[2891,2562,2428,2393,3170,3517,2768,2011,3548,4489,4913,2754,2789,3461,1513,2541,2868,685,3458,3807,2853,2053,2957,2038,3946,3459]),(74421,[3321,3222,3270,2924,3956,3220,2836,2953,3310,1631,2080,3926,4131,1304,2437,2218,2811,3673,3400,4255,3583,906,2965,2095,3092,902]),(80664,[3078,2790,2178,1625,2813,1775,3583,5048,3608,4735,2857,2675,2523,2881,2843,3467,3491,4101,2557,4131,4199,3835,859,3425,2988,2599]),(79332,[1967,4987,2131,3033,1432,2940,2895,3056,3586,3014,3780,4351,3270,2929,5639,3895,1652,2575,2952,3111,1706,3531,2794,2472,3505,2129])]
private def n1_1 : List (Nat × List Nat) := [(81739,[3514,2883,3435,3243,2808,3671,3345,3306,2849,3238,3033,3636,2422,2944,2616,3217,3189,2966,3418,3422,2977,3830,3586,2832,2748,2611]),(76437,[3146,3090,4463,2991,3921,2313,4133,2462,2176,2202,1715,2168,2202,2716,3913,3293,1117,1883,3143,3671,3857,2634,3215,3088,3407,3518]),(82011,[3803,3535,2309,4101,2726,3359,4513,1870,1597,2808,4233,3165,4034,3743,3123,1903,3294,3606,3693,2115,3889,3214,1848,3415,2307,3808]),(78884,[4001,2821,4009,4682,3566,2120,1317,2969,2745,3634,3912,2572,1847,3382,4395,2693,3756,3758,2678,2173,2494,1873,3418,2746,3195,2128]),(77673,[3297,3711,2342,2251,3763,2822,1548,1897,2171,3344,3197,3252,3070,1821,1838,2851,2073,4537,2081,2674,3329,4278,3857,3410,4375,3884]),(79631,[1587,1377,3075,2839,4638,2891,2964,4037,3143,2918,3246,3493,4259,4457,2985,2238,1562,3908,3393,3471,1999,3519,3218,2873,1895,3646]),(80909,[2396,2051,2593,2586,2858,2811,3343,3975,2488,3298,2904,2186,5028,2264,4051,3416,4464,1646,3036,2086,3724,3740,4525,2997,3681,2762]),(79443,[1892,4218,2604,3752,1160,3723,2627,2718,4176,2918,4060,2991,3584,2289,4692,3387,1287,3421,3306,3588,2688,3152,3176,1923,3534,2577]),(78452,[3986,3027,2799,2415,1489,569,3024,4555,3936,3477,3225,2542,3150,2994,2240,2891,3038,3685,3032,3895,3742,3582,1701,3939,2767,2752]),(77203,[2733,3387,4752,1832,2579,2888,4614,3273,3559,3116,2395,3210,3267,2290,2188,3107,3887,4119,2703,1855,1313,2126,2440,1746,3795,4029]),(68731,[2887,2196,2698,1952,3221,3368,2599,2335,2613,4125,4155,3505,2413,2840,2410,2273,2910,0,1880,3765,1754,2261,1794,2729,2937,3111]),(73979,[1838,3272,4031,2959,2281,2538,4637,2616,4133,3328,2048,3180,2566,2674,2068,2866,3714,3650,2570,759,1011,2920,2671,3227,3608,2814]),(81764,[4154,2338,2333,3848,2284,1679,2833,4675,3700,4278,2377,2992,3279,1866,2552,4203,3096,3391,3156,3815,3775,2857,1081,4472,2803,3927])]
private def n1_2 : List (Nat × List Nat) := [(79886,[3340,2564,3028,3494,2513,3549,3515,3093,3094,3215,2937,3568,2151,2783,2784,2952,3143,3033,2875,3144,3088,3455,3945,3093,2644,2886]),(78821,[3077,2954,4838,3293,3583,2145,3939,2291,1889,1848,2383,1808,2097,3070,3975,3891,1822,2257,3254,4262,3295,3145,2927,3997,3297,3484]),(74167,[2136,3013,3076,1977,2245,3350,1502,2596,2764,2904,1802,3724,2614,4850,2610,4530,3292,2787,3359,1703,3952,2361,2929,3456,1948,2687]),(78964,[3948,3054,4000,4300,3769,2369,1283,3871,2391,3153,3956,2579,2218,3161,4362,2676,3954,3591,2033,2502,2727,2002,3246,2227,3207,2385]),(76926,[3162,3645,2072,1771,3830,3156,2002,2192,1702,3040,3300,3276,2957,1777,2251,2925,2184,4461,1841,2615,3104,3807,3652,4189,4164,3851]),(81963,[1483,1567,3287,3326,4440,2778,2716,3853,3811,2852,3512,3677,4021,4340,3253,1954,1999,3691,3405,3176,2280,3727,3498,3087,2233,3997]),(74724,[3396,2479,2208,2935,3610,3689,3083,2409,3567,968,2658,3904,3720,2152,2594,2702,3190,3613,3385,3721,2761,1262,2578,3867,3241,1032]),(81697,[1951,4759,2685,2960,1724,3472,2808,3469,3216,3076,3768,4075,3187,2673,4686,3765,1981,3024,3797,3994,2279,3323,2924,1810,3693,2598]),(78411,[3594,2617,2776,2915,1699,1098,2889,4724,3975,3505,3195,3070,2791,2293,2443,2435,2745,3231,3201,3398,4841,3074,1468,3832,3530,3072]),(78738,[2602,2913,4362,2409,2477,3431,4680,3224,3959,2967,2740,2896,3092,2277,2521,3425,3993,3962,2601,1589,1464,1759,2312,2484,3831,4768]),(75336,[2865,2292,3266,2621,3111,3630,2229,1750,3065,4096,4889,2468,2830,3358,1281,3219,3507,837,3019,4718,2063,2612,2357,2742,3347,3164]),(77707,[2941,3839,5417,2174,2564,3635,4109,3461,4465,3085,2372,2331,3685,2928,2001,2619,3288,3645,1589,1424,1530,3120,2601,2706,3420,2758])]
private def n1_3 : List (Nat × List Nat) := [(80265,[3842,2880,3469,3159,2494,3203,3221,2961,3132,2971,2978,4044,2856,3207,2721,2990,3072,2829,2655,3153,2727,3407,3666,3331,2872,2425]),(78613,[2847,1494,2260,2734,2754,2672,3019,3631,2922,2916,2451,1966,4868,2075,4033,3245,4575,1791,3316,2147,3453,3677,4526,3106,3577,2558]),(71813,[2920,2890,3640,1411,2064,3527,1202,2518,2989,2548,2332,2906,3276,4254,2843,3741,2569,2807,3041,1822,4447,2072,3125,2216,1393,3260]),(78545,[3655,3205,3254,4021,3800,2179,1559,3721,2457,2891,4299,2555,1777,3798,4572,2481,4461,3722,2064,2454,2273,1915,3097,2452,3395,2488]),(76087,[2970,3884,2479,1946,3667,2529,1505,1970,2299,2438,3482,3088,2842,1487,1569,2770,2812,4174,2200,3009,3121,4506,3870,3390,3719,4361]),(77144,[2656,1871,2927,2419,3645,4106,2561,1983,3509,4709,4959,3526,2823,2792,2566,2598,3136,917,2617,3812,2870,1677,2454,2714,3517,3780]),(73255,[2078,3798,2650,3752,4005,3287,2842,2484,4158,1682,2773,2820,3698,1372,1952,2527,2989,3387,3056,3838,3251,1405,3049,3431,2029,942]),(78955,[2263,4319,2313,3305,934,3805,2299,2883,3727,2832,3455,3358,3189,2630,5148,3373,1587,3312,3693,3762,1953,3692,2553,1846,3870,2854]),(81336,[2849,2554,3272,2558,1812,1337,3330,4877,4021,4186,3622,2537,2443,3005,2010,3487,3237,3518,3288,3666,5034,3722,1513,3495,3706,2257]),(79409,[3050,4429,2611,3027,4869,4375,2994,3372,3845,2539,1487,2872,3703,2329,2230,2336,2882,3236,3797,3502,3580,1720,2732,3557,3668,667]),(67841,[3086,1358,765,2725,3487,3533,3315,1883,3560,3900,3901,2695,2326,3432,1642,2995,1426,1046,1780,2935,2300,2362,2415,2376,3460,3138])]
private def n1_4 : List (Nat × List Nat) := [(80194,[3589,3097,2865,3010,2658,3502,3244,3396,2963,3012,2722,3496,2375,3259,2947,2647,3592,2882,2583,3738,2852,3391,3695,2922,2549,3208]),(79520,[2584,2691,4458,3250,3632,2392,4214,1850,2589,2353,2102,2011,2015,2986,4153,3399,2024,2290,2878,4237,4232,2755,3359,3409,3641,4016]),(79473,[3152,3921,2912,3957,2934,3244,4276,1914,1423,3337,3450,2913,3698,3354,3123,2102,3558,3537,3820,2388,3872,4151,1443,2489,1739,2766]),(82279,[3813,3721,2807,4332,3160,3532,3977,1407,2088,3268,3343,3308,4263,3499,3093,2458,3783,3265,3418,2392,3782,4057,1276,2733,2197,3307]),(71925,[1940,3514,3022,1711,2382,2501,1660,2741,2413,3074,1723,4445,2655,4295,3345,3875,2921,2477,2963,1747,4122,1947,2918,2698,1817,3019]),(79354,[3863,3007,3632,4805,4102,2105,1720,4023,2586,3215,4074,2451,1933,2997,3889,3902,3737,3126,2263,2154,2469,2332,3020,2138,3109,2702]),(78605,[3306,4206,2664,2308,4058,3518,1979,2387,2472,3392,2993,3165,2663,1812,1901,2819,2114,3803,2245,1835,3268,4413,3591,4079,4413,3201]),(76149,[2052,1153,1692,3124,4426,2905,3456,3886,3534,2754,2961,2890,2982,4495,2547,2182,1431,3874,3608,2618,2384,3674,3234,2256,2565,3466]),(79674,[2225,3799,1945,3815,728,4437,2168,2641,4134,2268,3739,2196,3410,2776,4813,3713,2025,3737,3030,3961,2021,3300,2749,3120,3827,3097]),(82511,[3825,2276,3179,2392,2022,1078,2952,4576,4412,3702,4032,3032,3089,2785,2419,3157,2918,3820,2724,4036,5051,3286,1518,4142,2982,3106])]
private def n1_5 : List (Nat × List Nat) := [(80494,[3421,3140,2866,3399,2747,3567,3428,3254,3575,3312,2664,3465,2489,3041,2843,2851,3104,3016,2320,3284,3160,3363,3782,3127,2325,2951]),(79049,[2889,2614,4386,3158,3797,1764,4004,1793,2901,2181,1779,2719,2427,3250,4224,3596,2036,2118,2530,4158,3995,3208,3100,3179,3710,3533]),(78696,[2742,3834,2789,4171,3094,3540,3823,1801,2107,2582,3363,2982,3822,3367,2856,2142,4170,3096,2864,2533,3933,4561,916,2253,2287,3068]),(77002,[2802,1723,2048,3350,2746,3010,2729,3570,2816,3852,1968,1875,4874,1366,3879,3699,3987,1718,3104,2327,2871,3169,3680,3690,2927,3222]),(74507,[2411,3306,3257,1967,2122,3758,1263,2456,3118,2817,1793,3020,2502,4545,2975,3686,3230,2960,3837,1697,4195,2221,2784,3761,2093,2733]),(79943,[4101,3187,3204,4541,4123,1946,1547,3614,3162,3066,3551,2250,2180,3762,3971,3263,4121,3770,2314,2514,2505,2309,3177,1661,3489,2615]),(80094,[3264,4081,2305,1131,4490,2954,2156,2730,1816,3454,3381,3784,2520,1563,2698,3732,2740,4333,2396,2732,3144,4480,3290,3686,3612,3622]),(72044,[2763,2940,2223,2960,3974,3237,3698,2561,2785,1250,2705,3505,3530,1738,2186,2512,3223,3896,3457,4002,3002,806,3149,2786,2584,572]),(80188,[1739,5250,1874,3121,1439,3060,3139,3113,3622,3019,3848,2826,3406,3131,4789,4595,1662,3207,3546,3733,1438,3453,2957,2803,3016,2402])]
private def n1_6 : List (Nat × List Nat) := [(80924,[3565,3038,3079,2958,2675,3838,3471,3232,3322,2970,2913,3202,2734,3116,3061,3008,3371,3121,2264,3486,3064,3172,3688,3290,2160,3126]),(77992,[3077,2617,3876,2747,3634,1898,4439,1798,2996,1823,1713,2282,1900,4039,4134,3056,2223,2310,2742,3743,3747,3252,3062,3415,4400,3069]),(82095,[1497,2511,3595,2760,4987,3687,2538,4375,4408,2772,2758,2606,4188,4321,2991,1941,2168,3646,3429,2972,2380,4193,2805,3006,2460,3101]),(75836,[3251,2489,1944,2819,2424,2293,2912,3254,2424,3720,1802,1701,4835,2372,3552,2969,3929,1821,3491,2386,2463,3756,4736,2922,3194,2377]),(72386,[2451,2784,3105,1761,2220,3248,1284,2245,2710,2539,1920,3287,2101,3953,2864,3863,3316,3232,4201,1845,4160,1879,3040,2963,1824,3591]),(77710,[3286,3811,3441,4920,4059,1628,1844,3548,2680,3391,4103,3083,2086,3148,4341,3397,3420,3091,2060,1768,1931,2019,3158,2835,2604,2058]),(72698,[3242,1966,2537,2641,3261,4194,2445,2034,3137,4577,3870,3808,2515,2995,2290,1980,2869,213,2576,3678,2106,2096,1626,3106,3626,3310]),(76783,[3114,3319,2430,3714,3883,3074,2882,3089,3764,985,2450,4289,4311,2059,1727,3037,3749,2935,3330,4262,3486,1633,3080,1983,3472,726])]
private def n1_7 : List (Nat × List Nat) := [(81393,[3078,3140,2584,3201,2795,3470,3626,3139,3026,3095,3018,3713,2309,3201,2974,3124,3704,3154,2834,3703,2873,3122,3870,2993,2670,2977]),(73472,[3556,3301,1429,1921,3842,2736,2119,1961,2584,2965,2956,2796,2596,2123,1933,3018,2119,4242,1551,2533,3350,4207,3692,2449,4106,3387]),(79743,[1896,1246,2520,2855,4734,3635,2734,4481,2723,3000,2554,3361,3681,3945,3598,2424,2141,4158,3340,3629,2056,3609,2269,3190,2463,3501]),(76423,[2173,2166,2081,3079,2682,1971,3374,3216,2840,3648,2304,2254,4575,2257,3548,3413,4093,1660,3598,1629,2629,3825,4563,3370,3238,2237]),(74033,[3219,2492,3215,2187,2128,3640,921,2347,3096,1785,2125,3085,3098,4548,2359,4887,3509,2608,3513,2654,3352,2218,2927,2744,1916,3460]),(77657,[3161,3208,4729,1966,1941,3210,4614,3536,3255,3249,2248,3208,3338,2313,2415,2943,3637,4151,2918,1788,820,1604,2425,2605,3984,4391]),(79049,[3380,3240,2465,1838,3720,4252,2855,2278,3916,4994,4599,2705,3286,3060,2490,1957,2512,681,3382,3831,3100,1499,2802,2969,3279,3959])]
private def n1_8 : List (Nat × List Nat) := [(79550,[2758,3345,2719,3309,2805,3286,3358,2976,3414,3559,2474,3184,2078,3076,2807,2694,3712,3030,3004,3496,2865,3398,3575,3224,2729,2675]),(78754,[3181,3222,4207,3057,3844,2103,4452,2253,2081,2460,1800,1673,2222,3508,3808,3743,1628,2198,2895,4261,3858,2813,3310,3320,3723,3134]),(81936,[3860,4321,2858,4326,2907,3254,3992,1559,2071,3146,3516,3007,4515,3573,2779,1968,3625,3234,3569,2549,3581,3596,1669,3072,1706,3683]),(79935,[3629,3812,2447,3959,3252,3615,4293,2126,1549,3102,3313,3033,4063,3489,2803,2973,3691,3189,3051,2652,3807,4303,979,2152,2042,2611]),(80941,[5258,4065,2490,4140,3856,2149,2160,4492,2455,2356,3792,2065,2252,4619,3589,3235,3931,2775,2591,2492,1731,2001,3658,2483,3182,3124]),(78677,[3541,3799,2716,1863,3610,2868,957,1919,1567,3471,3282,3426,2998,2082,1636,3210,2447,4563,2746,3059,2772,4530,4041,3567,4426,3581])]
private def n1_9 : List (Nat × List Nat) := [(80230,[3311,2992,2742,3387,2673,3843,3399,3533,3207,3064,2588,3299,2096,2864,2939,2558,3421,2963,2661,3314,3356,3272,3561,3065,2907,3215]),(79341,[3029,2849,3888,3132,3690,2027,4505,1766,2619,2826,1687,2283,2650,3994,3936,3384,1687,2678,2147,4149,3704,2530,3386,3732,3916,3147]),(82005,[3999,3611,2723,4845,2946,3311,3878,1743,1838,2743,2916,3648,4532,3707,2672,2528,3551,3075,3615,2454,3547,4075,1396,2565,2393,3694]),(71605,[2591,2933,2937,1567,1848,3319,1393,2877,2569,2526,1889,4073,2938,4396,2794,4146,2641,2917,2849,1695,4688,1563,3107,2218,1551,3580]),(82168,[4164,2814,3410,4305,4286,2405,2517,3185,2953,3906,4120,2271,1391,3665,3904,3490,4000,4185,4062,1793,2847,1912,3354,1821,3345,2063])]
private def n1_10 : List (Nat × List Nat) := [(78282,[3167,3228,2549,3127,2878,3563,3446,3429,3356,2922,2613,3016,2155,2842,2971,2602,3383,2765,2594,3350,2929,3205,3546,3060,2327,3259]),(83274,[2975,2734,4200,3083,3783,2176,4007,1349,3268,3067,1842,2482,2799,3828,4516,3598,2270,2526,2785,4630,3666,2953,3438,3926,3775,3598]),(77866,[2682,1320,2549,2623,2589,2991,3455,3988,1993,2746,2888,2569,4989,2032,4246,3624,4116,1462,2508,1873,3643,3717,4416,2982,3417,2448]),(75630,[2076,3347,3104,2467,1756,3869,1934,2964,1557,2926,2364,3520,2447,4967,2493,4253,3230,3132,3386,1893,4209,1378,3194,3655,2142,3367])]
private def n1_11 : List (Nat × List Nat) := [(78089,[3044,3638,2591,2998,2735,3147,3226,3026,3333,2564,2854,2820,2121,3181,2859,2169,3765,3021,3007,3366,2941,3170,3489,3317,2612,3095]),(82754,[1433,1601,3628,3388,4348,2991,2533,4232,3317,2774,3360,3403,4333,4857,2862,1449,2023,4009,3295,3539,2274,3590,3958,3122,2363,4072]),(74654,[2502,1315,2323,2346,1973,2589,3207,2994,1628,3607,2720,2204,4417,2344,3826,2430,4488,2394,3780,2089,2803,3304,4412,3586,3569,1804])]
private def n1_12 : List (Nat × List Nat) := [(78203,[3370,3189,3434,2951,3025,2808,2946,3292,3549,2884,3188,3179,2583,2124,3158,2916,2618,2567,3798,2940,2973,3444,3241,2719,2178,3129]),(80594,[3029,3122,4652,3717,3576,2164,4132,2297,2077,2761,1620,2466,2522,3602,3941,3201,1698,1908,2588,4135,4088,3217,3598,2955,4297,3231])]
private def n1_13 : List (Nat × List Nat) := [(75671,[2761,2965,3076,2939,2930,3153,2902,3455,3122,2111,3076,2851,2020,2345,2875,2598,2922,2547,3693,2751,2926,3368,3007,3092,2805,3381])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 3009 235406106 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 3009 235406106 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 3009 235406106 cN1 5 9 = true := by decide
private def cP2 : List Nat := [1,2,3,4,5,6,7,8,10,11,12,13,15,20]
private def cSh2 : List (List Nat) := [[11,0,1,1,6,2,3,4,11,7,8,9,8,3],[0,11,0,1,5,6,2,3,10,11,7,8,9,4],[1,0,11,0,4,5,6,2,9,10,11,7,10,5],[1,1,0,11,3,4,5,6,8,9,10,11,11,6],[6,5,4,3,11,0,1,1,2,3,4,5,7,7],[2,6,5,4,0,11,0,1,6,2,3,4,11,8],[3,2,6,5,1,0,11,0,5,6,2,3,10,9],[4,3,2,6,1,1,0,11,4,5,6,2,9,10],[11,10,9,8,2,6,5,4,11,0,1,1,2,7],[7,11,10,9,3,2,6,5,0,11,0,1,6,11],[8,7,11,10,4,3,2,6,1,0,11,0,5,10],[9,8,7,11,5,4,3,2,1,1,0,11,4,9],[8,9,10,11,7,11,10,9,2,6,5,4,11,2],[3,4,5,6,7,8,9,10,7,11,10,9,2,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(5,12,13,20000),(5,12,13,20000),(4,9,13,20000),(5,10,13,20000),(6,11,13,20000),(4,9,13,20000),(6,11,13,20000),(5,10,13,20000),(4,9,12,20000),(4,9,12,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(4,9,12,20000),(8,9,13,20000),(8,9,13,20000),(4,9,12,20000),(4,9,13,20000),(1,10,11,20000),(1,10,11,20000),(5,12,13,20000),(5,10,13,20000),(0,10,12,20000),(1,11,12,20000),(3,8,12,20000),(3,8,12,20000),(1,11,12,20000),(0,10,12,20000),(5,12,13,20000),(5,10,13,20000),(6,11,13,20000),(1,11,12,20000),(1,11,12,20000),(6,11,13,20000),(8,9,13,20000),(3,8,12,20000),(8,9,13,20000),(3,8,12,20000)],[(3,8,10,20000),(3,8,10,20000),(5,11,13,20000),(7,8,13,20000),(7,8,13,20000),(5,11,13,20000),(8,10,13,20000),(8,10,13,20000),(5,11,13,20000),(5,11,13,20000),(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(8,10,13,20000),(8,10,13,20000),(7,8,13,20000)],[(3,8,9,20000),(3,8,9,20000),(6,8,13,20000),(5,10,12,20000),(5,10,12,20000),(6,8,13,20000),(8,11,13,20000),(8,11,13,20000),(3,8,9,20000),(3,8,9,20000),(6,8,13,20000),(8,11,13,20000),(8,11,13,20000),(6,8,13,20000),(5,10,12,20000),(5,10,12,20000)],[(5,11,12,20000),(5,11,12,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(5,11,12,20000),(5,11,12,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n2_0 : List (Nat × List Nat) := [(301346,[10063,11470,9912,12491,10546,12163,12526,13464,15842,10786,9590,10430,9885,11478,11022,10847,14073,12306,11668,12703,12053,12903,12258,9592,9401,11874]),(275922,[13938,12707,13701,16396,11835,6580,8393,8554,16410,9129,11027,13532,9305,13128,4826,14766,8989,11688,10466,2447,5933,11974,10252,14116,7731,8099]),(249028,[9910,4773,8085,12796,7407,14040,12262,5915,9040,7026,14815,4472,6484,8464,11843,11902,9246,7598,8331,8116,10346,11009,11061,5347,13909,14831]),(277369,[11037,6743,9662,16056,7101,12763,15128,4406,11028,10408,17064,6978,7776,9445,13498,13514,8037,8874,13194,11037,9262,8674,12973,5216,14038,13457]),(275773,[9007,8990,6423,5293,12796,7903,12494,5890,8648,6500,9140,11495,9602,9977,13349,16729,15232,10714,11642,16897,12164,14101,7326,17074,10256,6131]),(325590,[8718,17635,11953,13476,14945,10376,10269,8476,13030,17471,13801,12640,9436,15360,15138,10758,5369,7224,13648,14644,17978,16335,11080,12259,13677,9894]),(293700,[13027,10063,17354,5148,6987,12044,4847,12964,8512,15417,11420,10645,7632,9841,9064,13751,10937,15537,7301,15786,11435,12703,18891,10413,11851,10130]),(303019,[19399,10875,7018,7552,15347,12622,12750,16003,11160,15498,11641,5419,17309,12539,9137,16477,7314,13545,10622,11447,12354,10180,8066,8612,9132,11001]),(268425,[9361,21098,9702,8669,7689,10699,11650,12025,4143,9073,7004,9968,12497,14346,15077,9946,12837,11584,14697,4859,10714,7576,10849,4263,8224,9875]),(291049,[13851,13272,14130,10117,7725,11642,11490,7070,14163,16574,11277,17615,16049,2906,12039,6354,16415,9915,7139,10684,9487,11278,4427,9486,12459,13485]),(295942,[6726,6475,14860,13394,13702,14720,11717,14851,8860,9520,17746,13729,16670,16961,10850,8253,16939,5037,8193,12419,10619,9119,9885,10596,9377,4724]),(291935,[7322,12962,13378,12804,17171,10892,10437,18048,10907,13271,12080,6392,8653,1469,9700,7550,10644,12686,16923,7775,12918,5044,10951,15926,15307,10725]),(289858,[7495,5269,14506,12320,16796,13193,10662,14928,7305,9580,18927,12906,12696,18164,11025,4972,17319,7117,8642,12453,9166,9474,10566,9404,8548,6425]),(300923,[10438,14124,17369,10031,6034,12016,8428,12265,6226,15483,12193,10332,9002,12893,4986,14750,11469,16801,7336,19339,7557,10967,16125,11665,11683,11411])]
private def n2_1 : List (Nat × List Nat) := [(298073,[12305,10694,9265,11514,12883,11975,9980,11838,12043,10435,10556,11458,8334,12366,10563,11616,14871,12039,9753,11016,13188,10657,11138,10983,11001,15602]),(281790,[15771,12239,15088,15764,12774,7854,10951,11274,16297,8395,5432,13014,7563,13645,10964,12867,8976,12610,6371,4955,8921,10192,10838,12085,12819,4131]),(262849,[9066,6118,9749,14608,6204,15128,13620,7554,9226,6715,14068,5314,9992,8429,10449,13703,8736,5864,9995,8511,9261,13199,11540,6323,15919,13558]),(295135,[9273,7620,13800,10807,13848,9176,12405,11330,12346,6934,8187,17513,14079,10111,13934,11757,4537,12965,13829,15351,11941,9835,14825,6961,5839,15932]),(283167,[8594,9445,6202,2365,9556,9290,8046,7251,16637,7238,12281,12529,12592,10029,12700,15280,15116,10951,13016,14137,9395,13268,11030,15898,13710,6611]),(302492,[5212,16480,9425,11057,12770,13708,13037,11440,15765,17896,11716,10521,8097,15050,15091,11255,5861,5671,6994,13669,11363,12967,9631,15056,10502,12258]),(296310,[14451,13133,19925,9012,5175,11411,7898,12032,7754,12245,13795,8725,6106,10083,8831,12517,10881,14793,8217,18408,12320,12310,14185,12005,10068,10030]),(313267,[14682,8409,10321,14662,9478,12821,9726,8336,10597,13311,9286,7087,16154,12122,16544,5271,11309,14558,13347,7703,13598,14775,16658,19556,10768,12188]),(294148,[10392,19627,8348,9320,9666,14753,12908,13061,3707,9140,11654,12856,9458,12953,16724,12600,13152,13438,15637,5729,6342,11661,11245,8536,10710,10531]),(296202,[9695,11916,16806,9844,12876,9791,11888,9993,13135,17165,11583,10816,15215,5504,11554,7006,15369,14473,11334,7987,9169,15224,2946,7775,12859,14279]),(298962,[8512,6345,14802,13544,14419,12851,11306,13594,9380,10281,18843,12414,15885,16475,12401,8612,18096,6369,7583,12399,11750,7521,12022,10873,7525,5160]),(278781,[8537,12343,9705,12629,13517,11662,11759,16556,11413,10928,12816,8568,6807,1239,8090,6321,9803,11774,17199,10743,14329,4513,12322,14742,12225,8241]),(292061,[20816,9898,4535,8262,12605,8787,12648,16087,11018,14179,14569,8152,16453,13630,7725,11821,5664,12280,10790,14143,11887,11875,6782,7634,9342,10479])]
private def n2_2 : List (Nat × List Nat) := [(303957,[11734,10959,10135,12637,10974,10484,10710,12856,12423,10924,10369,12584,10746,11900,8932,13110,14788,10090,12455,10153,15181,12767,11912,10549,10871,13714]),(272513,[15006,11518,14197,13560,16460,7503,8935,8040,15864,10145,7728,11375,6574,13369,8376,11895,10031,12584,8343,3292,6362,10756,11670,10950,11046,6934]),(309471,[20402,11957,5567,9539,16194,11567,11421,16099,10591,12767,16043,8470,16327,10184,10417,15390,7419,12577,10459,12289,9708,12630,8919,10405,10762,11368]),(302823,[7880,11514,13372,10594,13622,14087,14587,11542,16456,4130,8078,15096,14537,10727,10128,9790,5344,15190,13717,15874,10060,10227,13939,7892,7916,16524]),(290882,[9858,11026,9350,5647,9894,7634,10925,6713,13336,4264,11389,11095,12412,11469,14041,15264,14308,11630,14195,15555,11591,12875,7865,16343,15366,6837]),(304948,[5406,15308,11239,7989,13359,11660,11437,11912,15427,17651,11589,10742,9279,15738,15231,11679,5163,4807,9436,10588,13523,15688,12132,12973,12931,12061]),(276662,[7151,11528,8599,10692,13475,10417,11755,15584,9080,12635,11450,12195,9060,2076,7030,7733,9049,11699,14295,9906,13937,4666,14284,15126,15685,7555]),(313894,[11952,8153,11069,15001,11099,11769,10097,8566,10274,13242,10020,6921,17211,14881,14665,4388,11601,18756,12373,8714,14901,14139,14663,15121,12767,11551]),(279338,[10268,18496,7850,11460,6562,12166,5757,12406,6403,11351,9354,12699,11111,15508,15777,11184,13227,11802,16089,8772,6800,5384,10735,7079,9629,11469]),(286799,[12543,11859,14185,8203,9770,10467,10812,7250,15236,16166,12159,15820,14419,4303,11792,4834,15325,12366,8974,11102,11121,12836,4448,6274,12608,11927]),(303432,[13711,9253,9349,15330,9390,15631,9461,5263,7015,12140,8070,9168,16983,14706,11678,5457,10626,15184,11065,9796,14723,12554,13825,19582,10965,12507]),(294254,[7713,7368,13735,9000,14301,14288,13084,12289,13708,5501,8312,16326,12400,8415,14458,14508,4753,13983,12139,12701,10078,10040,13183,11238,3426,17307])]
private def n2_3 : List (Nat × List Nat) := [(302668,[12200,12378,9194,14664,10599,10057,10449,12747,13361,9705,10732,11886,10235,11707,9777,11402,14722,10893,11342,12769,13769,12052,11984,10216,10470,13358]),(294373,[12511,11126,17351,6205,6127,10682,10043,13781,9085,13914,12715,8889,6493,10795,9745,13221,11523,16637,4888,16559,11713,12331,17368,10431,9808,10432]),(300484,[20340,12791,9262,8053,10505,12244,12769,16440,12326,11627,16449,7123,16119,11570,8013,14689,6272,10261,12088,10744,13021,10334,4146,13649,7614,12035]),(300573,[9049,10654,16343,10261,15092,13585,11244,10848,12899,6062,6476,14176,15233,7789,13144,14171,5924,11571,14723,13325,10907,10018,14282,9487,5876,17434]),(286603,[9028,11024,9171,6416,12492,6757,12683,4916,13139,7902,8728,8046,11634,11710,12294,15045,15995,12748,14258,17564,8328,11571,7698,15682,13744,8030]),(305851,[6166,7422,17416,12459,16103,11007,10383,15484,10249,9452,19014,10407,16753,18120,12757,7596,16900,9275,10078,10378,11245,8210,9941,9746,11047,8243]),(265203,[8269,10759,8532,10625,11011,9474,11365,17569,10796,10771,9600,11048,9264,2927,7239,4099,8491,9324,15281,11492,11064,6500,13106,14305,15304,6988]),(312586,[13751,7194,8194,15459,10054,15676,11282,8865,8758,13907,8611,8613,16264,13584,13845,4486,10967,15126,12705,9304,11631,16199,15952,18995,10742,12422]),(291500,[10288,19924,8709,10514,6203,15791,11138,14253,7033,9745,9981,13941,10166,15267,15989,11916,14060,13568,16251,8205,5264,7856,8648,7629,10617,8544]),(276021,[10938,18832,7613,7303,8578,11513,13128,11652,3504,10803,7860,12252,11550,14321,14380,10050,13131,13392,14958,6193,12091,9986,12264,3405,8475,7849]),(281913,[7655,10677,9290,4918,10132,3858,12816,5275,13063,8225,8645,8323,12492,12654,14181,16346,16235,11097,12014,14392,10462,9514,8717,17737,12617,10578])]
private def n2_4 : List (Nat × List Nat) := [(308854,[12623,10860,10616,12688,11757,11401,11110,13190,12111,12306,9330,12048,9414,12788,10175,12859,15178,10591,12713,11847,13592,10222,11266,11610,11787,14772]),(267813,[14730,10005,13755,14802,14777,7102,8231,8513,14007,9412,6247,13409,7760,14611,7431,13536,8363,10687,7068,3982,5696,10919,11908,12170,11203,7489]),(271425,[10171,5505,9901,15617,9298,14245,12378,8071,8896,8637,12824,6242,8201,9694,13253,13475,9392,7638,10214,10846,9519,11689,10797,3788,18339,12795]),(272209,[9544,4171,9477,16539,6823,15600,12405,7890,9747,10460,12326,6604,10675,9570,12386,15033,9245,8069,10004,10016,10049,10567,11280,5030,16692,12007]),(300854,[5328,17082,8711,11587,13487,12821,10417,9176,15175,16820,13821,11481,7271,15679,13105,10037,4711,6943,8202,13450,14614,14099,9513,13005,11266,13053]),(289835,[12356,12229,16755,7215,7465,12288,5853,11691,8582,12979,14214,7697,6375,10253,7527,11879,11966,14943,7979,16706,10092,13547,18077,10877,8420,11870]),(292850,[20444,13087,5336,8556,12859,11202,12847,13243,11171,9702,17913,9567,15212,10899,6503,12445,7145,10883,9544,11608,11898,9962,8141,10863,8766,13054]),(306734,[7979,8579,13593,13150,14470,13387,13205,12765,14912,5037,8677,16206,13746,10579,11871,11025,5039,15020,14557,16018,8546,13036,13346,8169,7114,16708]),(294754,[13534,12074,16786,7425,8749,12295,10519,8213,14192,14859,12212,17123,13569,4967,12189,7480,14864,11343,9752,9503,11301,13952,2221,9056,13636,12940]),(291709,[13893,12966,14690,10207,10863,12918,12942,6057,13145,19456,8843,15379,15824,3798,10623,6957,16085,6966,10648,12831,6599,12505,7625,8439,10077,11373])]
private def n2_5 : List (Nat × List Nat) := [(304907,[11941,9441,10325,11064,11755,11863,13297,13291,11488,12708,10259,12222,7940,12140,10185,12201,14594,12137,13119,10660,11710,14092,11319,11249,10318,13589]),(279659,[13989,11565,14496,15287,12970,4646,12799,9123,16196,10721,10108,12722,7954,13356,8768,13929,8375,14483,8572,4390,5695,10186,12342,11633,9714,5640]),(253546,[8546,4570,7562,15956,4954,9786,13191,7232,9088,9034,14220,5890,7975,8013,12312,13211,7382,8943,9436,10925,9971,11787,9735,5944,13593,14290]),(286079,[9184,11511,9406,5236,11742,7213,12292,6245,12470,6520,8646,8894,12803,10598,13000,15782,15939,10302,14110,16541,8873,11461,8818,16841,13712,7940]),(316607,[6408,18198,11599,12256,14897,11114,14322,11384,13758,17304,12172,11131,7259,14629,16482,11334,5860,8014,8069,14000,16110,13800,8898,13527,12965,11117]),(286297,[11738,13248,19011,8051,8059,11623,6380,10768,5644,12775,9887,7476,8429,11446,6362,11160,11662,15453,6340,17835,12647,13070,15534,10061,10558,11080]),(291495,[20985,11050,4680,5772,12742,9292,14971,16209,9547,12933,14110,8838,16216,12771,9750,11337,6271,12314,10102,12823,11943,10377,8840,8532,10227,8863]),(283742,[7466,18585,7025,12258,6870,15179,6608,12457,5981,12265,9228,12942,12053,14816,14491,13823,13069,15822,16333,7410,7857,6284,9698,6183,9126,9913]),(295075,[7249,5037,16316,13270,15428,12951,9696,14756,9775,9280,20073,10949,14036,18045,11228,5953,17628,7142,10995,12208,9979,8215,9717,9453,8783,6913])]
private def n2_6 : List (Nat × List Nat) := [(302503,[11744,10504,10271,12546,10101,9724,11287,14304,12371,10816,9690,12560,9547,12298,10079,12295,14525,10096,11519,10579,13358,12772,11375,11856,11416,14870]),(266107,[14581,11876,14098,14701,15740,6820,8148,7541,12651,9357,7725,12769,7105,13863,7663,12302,8489,11025,7501,4728,7180,9776,11109,12229,10077,7053]),(299816,[8588,9315,13526,12404,15539,12405,11293,12358,12687,4896,7375,16799,14729,8275,12941,11300,5014,13584,13285,16240,9462,12248,13902,9020,6754,15877]),(291751,[10248,11205,8285,6703,11295,8068,9273,6306,12836,6527,10269,10417,12546,11639,13230,16153,14872,10935,14917,16897,9592,13100,7878,16954,14521,7085]),(312872,[7417,17176,11051,10647,13535,13007,12400,9634,16418,17893,12906,11088,5827,15876,14811,10350,5735,7078,11597,13689,14982,14719,10848,11738,11412,11038]),(291010,[12348,14417,18162,9456,4659,10553,9019,13027,7543,11511,13051,7748,9906,8821,7870,12775,12060,13393,4280,17930,8804,13925,16470,12966,9440,10876]),(317032,[14390,8750,9749,13499,7863,15426,13021,7117,12847,11863,10576,10151,15517,14425,14481,4420,11190,15554,12501,8359,12036,10954,17901,18179,13013,13250]),(291334,[6927,11945,8921,13081,16025,10454,12164,17263,8763,12914,14349,10052,8049,1911,8523,9113,10338,13835,15013,9840,11753,5914,12296,15977,16416,9498])]
private def n2_7 : List (Nat × List Nat) := [(311260,[12587,11780,10163,13431,11433,9361,12248,13803,12495,11527,10241,12908,9377,12840,10546,12104,14623,11494,11760,11929,13011,11599,12387,10180,13234,14199]),(303461,[22401,12610,6276,8586,13812,11944,14069,14164,10072,11439,16179,8449,16775,12335,8446,13882,7186,8463,9775,13180,11368,10274,9118,11667,9257,11734]),(303166,[9688,8759,15204,9270,15483,15495,13415,9675,13583,5976,6914,17381,12981,9581,11844,11465,5738,13859,13954,14528,11469,9545,13816,8673,8117,16753]),(293462,[9255,11014,7430,6923,13266,8745,10505,5167,13213,7345,9118,9259,13070,9947,12519,16518,16509,12798,14124,17513,10737,12841,9530,15108,13750,7258]),(311868,[5857,17444,11540,8860,13810,12430,12440,9435,12527,15147,15592,13332,8486,15862,12754,12140,4482,6855,9594,10867,16487,16696,9809,13090,14481,11851]),(273029,[6695,12627,10092,11552,11077,12395,14823,16511,11956,12043,8394,9366,10501,3163,4368,7947,10407,8240,13492,9816,14866,7092,12867,14480,12176,6083]),(310968,[13836,8770,9921,14416,8769,13149,13424,10284,6546,11624,7831,9136,15355,15047,16294,3561,9864,14631,11652,9106,11867,14642,14977,19881,13574,12811])]
private def n2_8 : List (Nat × List Nat) := [(298746,[11756,9080,10792,10215,11880,10914,11525,13520,9836,12726,9437,13191,8804,13377,9567,12112,13358,10333,13147,10112,11276,12971,10793,12011,11531,14482]),(278637,[12763,12350,13029,16431,14084,6961,12023,7872,13302,10686,8007,13972,8812,13994,5749,14225,9839,15102,6418,5991,6807,10647,11892,11405,11095,5181]),(258803,[9952,4149,10382,14926,3109,11493,13584,9118,9939,9239,12148,6773,9580,9580,11894,13314,6888,6496,10788,10779,10565,12176,8977,5455,15352,12147]),(266220,[8717,2868,9325,15105,7271,15925,12234,9734,7964,10825,9681,7927,10583,7970,15095,16938,7904,8347,8428,9275,10306,11174,9837,6901,15341,10545]),(315922,[6622,17181,10525,12699,13608,10168,11658,6796,13477,19939,16815,13276,8591,12285,14772,12930,6875,5226,12095,13510,11625,15349,14439,12155,10441,12865]),(290917,[15062,12183,17666,8378,8209,13479,10494,7831,15277,14559,12387,16031,11177,3658,12292,5698,14424,13606,10228,9634,11964,13267,0,8927,11775,12711])]
private def n2_9 : List (Nat × List Nat) := [(299266,[12416,10286,11461,11724,10766,8996,11448,13532,10411,10291,10041,12662,9299,13367,9569,11313,13693,9928,11888,10442,13353,12706,10433,11727,12397,15117]),(276325,[13841,10190,14396,15587,13846,8345,8005,8475,13797,11979,8742,14457,8710,12545,7170,15602,7158,12481,9962,3355,6977,10448,10494,14085,9365,6313]),(250596,[8751,4480,7772,14317,8119,12278,13718,5903,7930,10846,11214,4637,7029,10011,12378,12611,9052,9938,8431,11378,9718,8594,8234,4430,15613,13214]),(302711,[8335,9682,9926,5546,11464,8301,13489,7457,13501,7820,10487,11037,12516,11758,13282,18324,16177,12830,14794,15725,11197,12447,8807,17773,13940,6096]),(269966,[9757,17932,5755,8827,10757,11598,7966,10401,3171,10112,9792,12278,9667,10139,16328,11980,15048,12685,14265,5280,12575,12228,12221,4969,5099,9136])]
private def n2_10 : List (Nat × List Nat) := [(310373,[13455,10137,11330,12005,12531,10167,12031,13491,11005,12131,9354,13507,10009,12746,11028,12784,13978,9951,11314,11664,12422,11079,12099,11356,14179,14620]),(268425,[13739,11440,12728,16826,13353,6795,8626,10502,15380,9662,6368,11993,7010,13369,7710,12757,9389,11470,8170,4920,6601,12963,9630,13648,7810,5566]),(297624,[7622,10389,14238,10196,13387,11856,12966,14438,14743,5008,6627,14806,15197,10011,12655,9944,5232,13989,12823,15645,7237,11905,14311,8550,8089,15760]),(318524,[14431,8875,11178,16959,6962,8320,12191,8098,9759,12549,11795,10967,16789,13100,16291,6211,10189,16719,13415,8163,17880,12607,16908,16936,10416,10816])]
private def n2_11 : List (Nat × List Nat) := [(302426,[12489,10690,11275,12204,12266,9153,11224,11197,8630,13472,9852,13923,10685,11692,9288,13429,13556,9508,13745,11955,12111,11737,12837,10218,12202,13088]),(295627,[19077,11526,8663,7577,11821,9756,12521,14381,13078,13236,15361,5332,17790,13165,5860,14797,7559,11331,11963,10481,11781,9995,7109,10946,6590,13931]),(274083,[6733,9079,6752,6599,9419,13875,7970,16255,15494,13488,11762,12190,9342,4027,5654,8524,10273,10239,15095,7183,13897,6850,17347,14671,14908,6457])]
private def n2_12 : List (Nat × List Nat) := [(301739,[12361,10667,10529,12844,10920,7952,10825,14417,9524,11259,10359,13318,11569,11270,12591,12833,12690,9738,10093,10791,12550,10640,12034,12201,13529,14235]),(311713,[7891,17175,11445,11653,14770,12623,8370,7847,13307,16548,15130,12932,6244,16302,13507,12507,4465,5423,11964,13193,16348,13950,9231,12994,12402,13492])]
private def n2_13 : List (Nat × List Nat) := [(304889,[11964,14236,11008,12975,10555,12413,11937,13412,12677,8434,11024,11271,13179,10740,11317,12535,13183,9481,8199,11290,13140,10946,12072,10871,13148,12882])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 67108864 11268 3301163424 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 67108864 11268 3301163424 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 67108864 11268 3301163424 cN2 5 9 = true := by decide
private def cP3 : List Nat := [1,2,3,4,5,6,7,9,10,11,12,13,15,20]
private def cSh3 : List (List Nat) := [[11,0,1,1,6,2,3,5,11,7,8,9,8,3],[0,11,0,1,5,6,2,4,10,11,7,8,9,4],[1,0,11,0,4,5,6,3,9,10,11,7,10,5],[1,1,0,11,3,4,5,2,8,9,10,11,11,6],[6,5,4,3,11,0,1,0,2,3,4,5,7,7],[2,6,5,4,0,11,0,1,6,2,3,4,11,8],[3,2,6,5,1,0,11,1,5,6,2,3,10,9],[5,4,3,2,0,1,1,11,3,4,5,6,8,11],[11,10,9,8,2,6,5,3,11,0,1,1,2,7],[7,11,10,9,3,2,6,4,0,11,0,1,6,11],[8,7,11,10,4,3,2,5,1,0,11,0,5,10],[9,8,7,11,5,4,3,6,1,1,0,11,4,9],[8,9,10,11,7,11,10,8,2,6,5,4,11,2],[3,4,5,6,7,8,9,11,7,11,10,9,2,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(5,10,13,20000),(6,11,13,20000),(7,8,13,20000),(4,9,13,20000),(7,8,13,20000),(6,11,13,20000),(5,10,13,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(4,9,12,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(4,9,12,20000),(8,9,13,20000),(8,9,13,20000),(4,9,12,20000),(4,9,13,20000),(1,10,11,20000),(1,10,11,20000),(5,10,13,20000),(7,10,12,20000),(1,11,12,20000),(1,11,12,20000),(7,10,12,20000),(5,10,13,20000),(6,11,13,20000),(1,11,12,20000),(1,11,12,20000),(6,11,13,20000),(7,8,13,20000),(8,9,13,20000),(8,9,13,20000),(7,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,12,13,20000),(6,12,13,20000),(11,12,13,20000),(11,12,13,20000),(8,10,13,20000),(8,10,13,20000),(6,12,13,20000),(11,12,13,20000),(2,8,12,20000),(2,8,12,20000),(6,12,13,20000),(11,12,13,20000),(3,8,10,20000),(3,8,10,20000),(8,10,13,20000),(2,8,12,20000),(8,10,13,20000),(2,8,12,20000)],[(3,8,9,20000),(3,8,9,20000),(6,8,13,20000),(6,8,13,20000),(6,9,12,20000),(6,9,12,20000),(8,11,13,20000),(8,11,13,20000),(3,8,9,20000),(3,8,9,20000),(6,8,13,20000),(8,11,13,20000),(8,11,13,20000),(6,8,13,20000),(6,9,12,20000),(6,9,12,20000)],[(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(5,8,13,20000),(6,9,13,20000),(6,9,13,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(6,9,13,20000),(6,9,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : List (Nat × List Nat) := [(61395,[2246,2016,2922,3089,2321,2560,2777,2351,1955,2050,2755,2298,2542,2408,1670,2712,1807,2590,1964,3022,2334,2088,2292,1856,1995,2775]),(59968,[2969,1196,859,1238,758,3031,1431,997,3451,1910,3507,2844,2687,3070,1910,3731,3043,2796,2990,3314,726,1741,2571,2245,3160,1793]),(59636,[2579,3497,2975,3145,1329,2852,1572,2580,3540,1552,238,3458,2336,1569,2279,1161,3047,2641,1840,3343,2908,1643,1092,2716,1985,1759]),(64284,[2702,3655,3130,3444,1239,2726,1496,1939,3331,1944,1315,3807,2647,1544,2910,2005,2550,3061,1651,3219,3818,2310,1269,2734,2745,1093]),(54796,[633,2631,2100,2067,2876,2793,2739,2244,1344,1330,1088,78,2698,2053,2618,2533,1676,2475,2414,2677,1004,2186,2440,3800,3322,977]),(59422,[1087,2736,1677,1111,2273,2775,2848,3927,2532,2040,3650,3194,1491,814,1644,2038,2178,2367,2828,1349,3168,1264,1341,2307,3388,3395]),(63215,[3002,2132,1223,2980,4264,1750,1183,3422,2267,3359,1842,2861,612,2875,3696,2835,1035,3909,2316,2693,2349,1970,2942,1184,2531,1983]),(60078,[3713,1265,2670,3234,2497,1133,2789,2158,2693,2343,3328,1474,2454,1006,3379,2485,2294,1918,3948,1366,2516,2888,727,2854,969,1977]),(63237,[3660,3523,2350,2185,2494,2331,2371,2588,1849,757,1240,1334,3179,4020,2885,3310,2244,903,2633,1112,3301,1197,2996,2392,2638,3745]),(59212,[3514,3022,2470,578,1606,1766,1385,2016,1598,3626,3545,2136,3646,2258,1978,170,297,1658,2003,3027,2708,3473,2945,2403,2582,2802]),(65977,[1223,2226,2147,2772,2158,736,2249,3313,2478,3178,2685,2272,2324,3895,1142,2257,3712,3031,3075,2665,3723,2111,3534,4162,1065,1844]),(57625,[1623,733,3450,2812,1894,1531,2342,1162,1997,2906,1529,2732,2576,3024,3354,761,2958,3102,1956,899,1114,2058,2087,1997,3484,3544]),(67581,[1180,2409,2909,2015,1736,2490,2411,3300,1882,3368,2824,2164,2636,4381,1830,2823,3406,3449,2772,1724,3272,2897,3050,3969,893,1791]),(65504,[3427,2521,2453,2098,2608,2730,1616,4527,2160,4403,1421,2293,786,2223,3911,4001,1771,3053,2027,2844,1303,2473,2943,1420,1901,2591])]
private def n3_1 : List (Nat × List Nat) := [(60430,[2480,2568,2083,2200,2856,3023,2586,2227,1961,2450,1556,2336,2511,2656,1712,1815,2200,2652,3156,2427,2041,2117,1902,2123,2167,2625]),(57898,[3212,888,1389,845,2164,3296,1912,1202,3000,1009,3819,2402,2040,3028,1552,2416,2820,3472,1365,2866,2535,1560,2373,2558,2561,1614]),(59839,[2664,4250,2761,3315,788,2175,2324,1901,2797,2012,1088,3942,2632,2133,2455,2394,2550,2886,1360,2575,2803,2514,1033,1886,2342,259]),(57184,[3417,1260,2422,2885,2899,1702,2897,1946,2873,2650,3105,1258,1781,1358,3405,2191,1715,2300,3610,671,2775,2548,1565,1868,951,1132]),(61936,[1022,2928,2999,2123,3097,2763,2760,2943,1464,579,2256,957,3253,1331,3483,2019,2352,3071,2295,3121,1131,2772,3339,3409,3392,1077]),(60537,[1716,2811,1756,1605,2050,1710,2873,3908,2934,1906,3269,2520,1919,262,1614,2238,2726,3013,2236,1842,3044,1486,1489,1905,3347,4358]),(62680,[916,2541,2372,2556,3138,3039,2080,2254,3314,3007,2975,1836,3149,2981,3237,2299,3315,389,1938,3565,2854,2104,1880,635,1750,2556]),(65732,[1906,2138,3100,3150,3643,3593,3021,1949,4034,2592,2341,3103,1769,2431,693,3075,1254,1608,1144,1026,1931,4231,2724,3346,3141,2789]),(62307,[3163,3876,1317,2843,2692,1867,2182,1860,1898,584,1897,1975,1773,3707,3228,3245,1870,1248,2080,1776,3025,1607,3243,3338,2343,3670]),(55436,[2360,2774,2911,910,1247,1341,491,1342,1812,3041,2608,2013,3128,1771,2059,1352,504,2191,2245,2682,2821,3305,3101,2194,1853,3380]),(69475,[1819,2230,2424,2723,1816,1583,2566,3449,1568,3633,3016,2167,2859,3665,1360,2510,4319,3454,3318,1739,3499,3625,3142,3762,1356,1873]),(62590,[2545,608,3301,3267,2553,1103,2301,2104,1924,3520,1847,3526,3276,3344,3557,760,2838,2668,1322,1549,1396,976,2324,2717,4050,3214]),(63218,[897,1957,1653,2364,3093,3448,2494,1852,2775,2990,2434,2307,2883,2314,3515,2134,4128,681,1536,3725,3329,3188,1712,1459,1614,2736])]
private def n3_2 : List (Nat × List Nat) := [(58375,[2040,2428,2170,2767,2347,2909,2524,2412,1367,2263,2361,2446,2478,2599,1670,2231,1880,2637,2637,2229,1784,2053,1859,1888,1832,2564]),(56232,[3337,1184,1625,703,1963,2916,1248,1359,2925,780,2970,2857,1578,2742,1644,2903,3697,2927,2223,2920,1058,1772,2834,2299,2131,1637]),(62521,[1243,2877,1292,2487,2989,2461,2029,1762,2922,3301,3115,1837,2885,3158,3287,2524,3719,1219,1895,2925,2568,3459,1731,147,2230,2459]),(57327,[3278,1020,3015,2713,3160,1356,2694,2092,2496,2011,3140,1938,1835,1496,3521,1928,1931,1985,3816,828,2647,3035,1165,2388,973,866]),(61986,[1272,2854,2608,2649,2777,2286,2988,2704,953,1199,2372,236,2971,858,3299,2701,2757,3432,1618,3373,1638,3368,3050,3485,3058,1480]),(69579,[2881,2713,1876,2274,3518,2381,2193,4048,3071,3518,2283,2772,1300,3094,3458,3427,588,3635,2386,3808,2328,2215,2270,2644,2398,2500]),(63406,[2315,863,2517,3701,2358,1080,2531,1823,2008,3534,2440,3331,2904,3197,3700,1115,2853,2825,1592,1661,1230,1064,2221,2885,4351,3307]),(63494,[1457,1711,3458,3482,3217,3819,1673,1190,3870,2847,1979,2535,2184,1356,1365,3225,1172,2511,1520,883,2753,3317,3793,2647,2414,3116]),(64415,[3155,3726,2763,2397,1572,3007,2619,2393,2112,420,2195,2013,2131,3941,3688,2476,2116,1149,2710,1162,2756,2139,3627,2553,2375,3220]),(57946,[3654,3001,1946,1337,1730,1208,420,2016,1812,3494,2770,1779,3624,1972,1502,1243,1133,1374,2512,2994,1830,3603,2769,2708,2616,2899]),(62046,[2242,2511,3279,2591,3435,2682,3821,1679,3932,2555,1786,2583,1691,2300,436,2800,1656,1896,778,991,1559,4119,2885,2429,2824,2586]),(59353,[3169,878,2759,2415,2226,1537,3877,2017,3144,2115,3017,2451,2853,1452,3391,2867,1613,1480,3632,1787,2337,2297,877,2946,895,1321])]
private def n3_3 : List (Nat × List Nat) := [(63468,[2756,2737,2881,3034,2825,2926,2636,2211,1771,2427,2816,2453,2480,2041,1801,2332,2320,2703,2688,2663,2108,1864,2465,1923,1901,2706]),(67876,[2649,1780,2033,1887,2746,2655,2459,3991,2394,2988,1656,3253,1190,2585,3844,3775,979,3391,2484,4034,2222,2847,2472,2216,2267,3079]),(61239,[681,2984,2439,2271,3058,2430,1472,1898,3009,3014,3057,1721,2572,2960,3278,2441,3653,740,2077,3197,2143,3010,1472,902,1717,3043]),(58635,[3102,1014,2532,2113,3375,1724,2700,2265,2482,1817,2318,1957,3505,1740,2978,3133,1555,1630,4079,1108,2741,2301,471,2826,1570,1599]),(55493,[1188,2756,1582,1572,1673,2323,2744,3509,2212,2736,3257,2079,935,920,1409,2448,2596,2134,2314,1033,3126,1096,1502,1952,3519,2878]),(63795,[517,1664,2695,2500,1026,1925,2455,2823,2705,2740,2302,2098,3345,3433,1510,2445,2950,3871,3019,2071,3292,2730,3731,3019,473,2456]),(62833,[2305,1094,2377,3844,2412,1666,2500,2346,1931,3451,2551,2861,3217,3758,3395,948,2829,2922,1472,1250,964,1303,1860,3013,3838,2726]),(65934,[2131,2454,2368,2902,3874,2959,2880,1398,3978,2827,1703,3235,2008,2154,818,3270,1827,1646,1672,1405,2111,4005,3123,3520,2885,2781]),(66208,[3855,2950,1859,3184,1213,2856,3172,2383,2798,839,2068,793,2297,4007,3027,2323,2422,1879,2784,1796,3604,2116,3251,1935,3342,3455]),(63082,[3394,2671,1700,3416,1088,2988,2901,2703,1863,464,1846,1419,2018,3410,3372,2330,2574,1400,2377,1636,3396,2822,3158,1646,2715,3775]),(57109,[1200,2804,2953,2186,3278,1337,2783,2934,1670,1193,1740,264,2917,1298,2475,2372,1999,2609,1931,3232,1186,2456,3541,2576,3551,624])]
private def n3_4 : List (Nat × List Nat) := [(61924,[2558,2550,2314,2897,2393,3227,2447,2492,1791,2440,2110,2709,2850,2100,1822,2057,2463,2452,3108,2483,1825,2053,2374,1878,1893,2638]),(57443,[3705,935,2076,652,2197,2704,1972,1365,3217,1298,3014,2280,1680,3259,1311,2301,3657,3325,1970,3148,1229,1598,2073,1978,2540,1959]),(60559,[2669,3712,3731,2978,1508,2357,1808,2288,2804,1413,1161,3284,2564,2593,2259,2037,2266,2933,1537,2762,3594,2570,645,1783,2717,586]),(60285,[3499,1236,1770,1121,2135,3237,1123,1517,3124,1267,3889,2113,2717,2922,1686,3066,3084,3496,1684,3033,1681,1547,2362,2489,2368,2119]),(62137,[1557,3653,1917,772,2246,2365,2627,3355,2539,2634,3342,2646,1717,415,2133,2295,3395,3083,2807,680,3035,1602,1893,2336,3726,3367]),(69815,[3110,2313,3273,1842,3363,2555,2370,4578,2216,3583,1963,2238,1121,3401,3096,3719,1334,3691,2457,3429,2381,2748,2207,2039,2054,2734]),(60898,[455,2585,2149,2268,3292,2737,1780,1866,2446,2916,3129,2225,2190,3401,3300,2470,3362,419,2391,3326,2661,2961,1544,798,2238,1989]),(61758,[3386,1228,2974,2437,2921,1683,2816,1573,2875,2583,3118,2322,3082,550,4096,2825,2017,1734,3868,1490,2789,2307,1869,2970,1054,1191]),(58326,[3538,3221,2027,818,1331,1807,1488,2093,2050,4156,2816,1700,2953,2353,1601,526,633,1313,2393,2837,2424,3215,3199,2628,2892,2314]),(54155,[2590,2539,2104,504,1774,1855,1774,1646,1141,2680,2916,2676,2997,1925,2125,611,246,1998,1316,2673,2956,3101,3145,2133,1736,2994])]
private def n3_5 : List (Nat × List Nat) := [(62004,[2681,2640,2563,3039,2334,2818,2776,1688,1452,2616,2453,2240,2027,1967,1943,2466,2424,2446,2821,2862,2336,2084,2678,1978,2047,2625]),(59646,[3338,1520,2232,514,2488,2680,1318,1247,2782,1665,3391,2522,2021,3183,1385,3608,3638,2897,2068,3024,1241,1509,2423,2649,2637,1666]),(57254,[2607,3495,2603,3071,1296,2211,1483,1999,2275,2058,655,3492,2308,2333,2358,2425,2481,2879,1494,2370,3231,2410,1009,1479,2918,314]),(56908,[1312,2120,2306,2229,3080,1961,2983,3179,1714,1017,1448,271,2759,1213,2448,1643,2559,2441,1951,3489,1468,2702,3027,3110,3199,1279]),(59537,[1512,2987,1558,1995,1849,1866,2269,3479,2720,2996,3597,1724,1440,717,1466,2655,2969,2444,2571,1292,3383,1025,1697,2136,4131,3059]),(66346,[3004,2081,2143,1941,2561,2425,2095,4235,2886,3663,1218,2646,975,2420,3725,3698,1272,3212,2602,3415,1649,2654,2871,1886,2095,2974]),(63938,[1158,2616,2483,2535,3501,2885,1974,2775,3064,2877,3004,2323,3458,3123,2632,2375,3578,284,2280,3072,2618,2620,2221,257,2027,2198]),(65214,[3638,2718,1999,2396,1623,2081,3175,2810,1929,22,1754,2149,3084,3580,2826,3184,2223,1240,2925,1774,3400,2906,2860,2179,3100,3639]),(68153,[869,2103,2453,2690,1854,1410,2288,2917,2849,3050,2723,2423,3019,3809,1439,2607,3173,4027,3466,2357,3768,2538,3864,3568,706,2183])]
private def n3_6 : List (Nat × List Nat) := [(63170,[2681,2707,2846,2703,2593,2636,2602,1841,2094,2420,2232,2467,2391,1999,1906,1900,2499,2422,3507,2648,2204,2107,2962,1844,2454,2505]),(60383,[2550,3708,3615,2692,1270,2368,1284,1941,2691,1927,692,3505,2765,1755,2452,2442,2583,3105,1506,2950,3449,2372,921,2436,2251,1153]),(58565,[3404,917,2679,2371,2377,1868,3286,2225,2668,2872,2793,1794,3399,999,3068,3504,1574,1840,3352,999,2277,2527,1037,2152,1032,1551]),(57290,[1064,2513,2997,1709,3235,1703,4009,3113,2019,1527,1535,597,2699,1758,2203,2251,2237,2345,1397,2919,1139,2643,3149,2757,2853,919]),(56447,[1115,3006,1916,1342,1449,1711,3060,2885,2674,2210,3311,2867,430,822,1982,2524,2428,2215,2558,1340,3169,1010,1905,2217,3418,2883]),(67515,[2746,2509,2369,2111,2764,3079,1881,4169,3479,3936,1674,2522,902,2770,4046,2904,876,3401,2823,3083,1672,2118,3131,2132,1865,2553]),(63210,[2089,1337,2248,3572,3234,4208,1949,1826,3416,3053,1792,2620,1993,1478,925,3125,1748,1846,1103,1188,2759,3740,3395,3043,2669,2854]),(61386,[1903,881,3232,3320,1569,1380,2541,2062,1948,3282,1978,3051,2887,3373,3539,804,2824,2831,1722,1726,754,1440,1925,2995,3969,3450])]
private def n3_7 : List (Nat × List Nat) := [(62136,[2504,2364,2530,2738,2683,2977,2652,2006,1450,2391,2146,2648,2397,2359,1684,2217,2283,2522,3287,2821,2233,1961,2246,2051,2267,2719]),(68080,[3028,2443,2789,2169,3139,2581,1775,4009,2970,3663,1789,2224,589,2853,3882,3283,1454,3731,2629,3226,1973,2138,3133,1720,2287,2603]),(63207,[724,3249,2905,1969,3590,2132,1714,1699,3101,2960,2830,2276,2808,3199,3408,2654,3642,742,2490,3044,2226,2733,1593,553,2037,2929]),(59546,[2953,1537,2784,2613,2422,2457,2633,2247,2394,2307,3399,2087,2427,1769,3552,2676,1773,1916,3829,766,2413,3042,753,2946,670,1181]),(57457,[1526,2332,2265,1681,3931,2523,2651,3058,1638,1062,1084,799,2562,1304,2674,1580,2929,2406,1938,2943,1461,2513,3024,3705,2748,1120]),(63586,[875,1782,2119,2527,1909,886,2343,3146,2634,2477,2292,2529,2603,3835,1184,2263,3207,3493,3332,2250,3651,2722,3834,3098,732,1863]),(62109,[3263,3641,1737,2786,1594,2480,3244,1324,2147,941,1628,1210,1454,3718,3557,3000,2127,1474,1995,1635,3273,1599,3072,3069,2232,3909])]
private def n3_8 : List (Nat × List Nat) := [(63273,[2497,2296,2823,2631,2276,2686,2651,1857,1581,2432,2509,3002,2068,1909,2168,2567,2545,1941,3030,2921,2601,2172,3112,2258,2506,2234]),(54734,[3386,1461,1423,1058,1268,2490,1073,2115,3014,1050,3197,2864,2063,2522,1513,3128,3623,2540,1641,2280,380,2136,3151,1915,1775,1668]),(59970,[2908,3504,2629,3449,1514,2588,1121,2388,2351,1849,710,3404,2461,2144,2189,2021,2575,3173,1638,2733,3575,2809,746,2134,2653,704]),(60167,[3090,3748,2775,2817,1250,1564,2533,2175,2860,2558,760,3399,2473,2696,1958,2531,2519,2578,1338,3120,3270,2063,826,2384,2392,490]),(57878,[1295,3113,1177,925,2417,2588,2838,3109,2203,2079,3403,3424,1463,963,2434,1723,2097,2700,1642,1271,3860,1071,1871,2486,2771,2955]),(58227,[3293,3378,2552,1568,1024,1515,540,1488,2324,3413,3711,1293,2875,2063,2179,790,546,1431,2373,3273,2369,3519,2515,2773,2318,3104])]
private def n3_9 : List (Nat × List Nat) := [(63520,[2723,2626,1938,2241,2638,2638,2999,1951,2076,2822,1689,2768,2413,1924,2177,2105,2937,2646,3154,2536,2113,2317,2825,2248,2265,2751]),(56633,[3790,1271,2599,724,2038,2628,1276,1469,2486,1203,3047,2350,1686,2497,1818,3273,3939,2998,1189,2520,1315,2299,2546,1819,1648,2205]),(57538,[2511,3126,2765,2836,539,2884,1607,2278,2934,1975,0,3376,2418,2247,2055,2047,2350,2545,2163,2800,3236,2279,627,2223,3003,714]),(54809,[590,2145,2209,2182,3025,2338,2456,2560,595,816,1771,409,2529,893,3089,1960,2231,2866,2191,3131,1266,3551,2652,3130,3128,1096]),(62890,[3332,3170,1667,2270,1822,2980,2930,2610,2094,556,1490,1817,3732,3642,3310,3690,1679,1447,2289,918,3049,1358,2805,2564,2123,3546])]
private def n3_10 : List (Nat × List Nat) := [(61317,[2719,2215,2565,2442,2254,2784,3157,2221,1465,2744,1969,2839,2379,2126,1790,1937,2638,2053,2907,2634,2171,2202,2581,1928,2127,2470]),(60755,[3434,1495,1752,862,2058,3284,2218,1028,2536,1265,3916,2716,2123,2765,1855,3235,3428,3619,1555,3176,1295,1944,2249,2549,2528,1870]),(60555,[4027,1576,2188,3052,3188,1464,3190,2236,3326,2207,3471,1835,2913,1016,3490,1998,1927,2246,3464,1243,2665,2291,1239,2517,630,1156]),(63975,[2383,1089,2604,3249,3480,3938,2454,2380,3932,2422,1819,2406,2101,2206,324,2626,1561,1802,1470,1357,2649,3855,2630,3239,3073,2926])]
private def n3_11 : List (Nat × List Nat) := [(60112,[2476,2200,2454,2640,2344,2312,2578,2213,1243,2375,1954,2716,1836,1892,1907,2871,2459,2029,2748,2840,2376,1996,2641,1994,2157,2861]),(60620,[385,2163,1317,1993,2401,2722,2417,1855,2974,3166,2726,2318,3408,3016,3307,3144,3514,360,2021,3380,1865,2800,1637,1295,1838,2598]),(61232,[2350,1075,2204,4086,3061,1024,1888,2200,1405,2896,2910,3742,2838,3342,3359,1302,2079,3146,991,1548,1791,1274,2368,1918,4007,2428])]
private def n3_12 : List (Nat × List Nat) := [(62890,[2432,2686,2866,3058,2310,2266,2623,2062,1818,2286,3050,2696,2022,2111,2000,2692,2255,1993,2439,3204,2149,1812,2627,2700,2111,2622]),(63954,[1534,3381,2412,1198,2413,2597,2686,3134,2463,2824,3480,2205,1998,221,2047,2292,3652,3085,3109,1112,3461,1294,1554,2219,3905,3678])]
private def n3_13 : List (Nat × List Nat) := [(59695,[2401,3068,1582,2694,2483,2399,2682,2647,1959,2331,2311,2732,2204,2485,1627,1931,2569,2116,2666,2345,1454,2380,1994,2413,1920,2302])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2363 145177994 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2363 145177994 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2363 145177994 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,2,3,4,5,6,7,9,10,11,12,13,15,16]
private def cSh4 : List (List Nat) := [[11,1,1,0,2,3,4,6,7,8,9,10,7,11],[1,11,0,1,5,6,2,4,10,11,7,8,9,8],[1,0,11,0,4,5,6,3,9,10,11,7,10,9],[0,1,0,11,3,4,5,2,8,9,10,11,11,10],[2,5,4,3,11,0,1,0,2,3,4,5,7,8],[3,6,5,4,0,11,0,1,6,2,3,4,11,7],[4,2,6,5,1,0,11,1,5,6,2,3,10,11],[6,4,3,2,0,1,1,11,3,4,5,6,8,9],[7,10,9,8,2,6,5,3,11,0,1,1,2,3],[8,11,10,9,3,2,6,4,0,11,0,1,6,2],[9,7,11,10,4,3,2,5,1,0,11,0,5,6],[10,8,7,11,5,4,3,6,1,1,0,11,4,5],[7,9,10,11,7,11,10,8,2,6,5,4,11,0],[11,8,9,10,8,7,11,9,3,2,6,5,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,10,20000),(2,8,10,20000),(4,8,12,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,9,12,20000),(7,10,13,20000),(7,10,13,20000),(7,9,12,20000),(4,8,12,20000),(5,8,13,20000),(1,10,12,20000),(2,11,12,20000),(5,12,13,20000),(5,12,13,20000),(2,11,12,20000),(1,10,12,20000),(4,8,12,20000),(5,8,13,20000),(7,9,12,20000),(1,9,13,20000),(1,9,13,20000),(7,9,12,20000),(2,8,10,20000),(2,8,10,20000),(7,10,13,20000),(1,10,12,20000),(1,10,12,20000),(7,10,13,20000),(6,11,12,20000),(2,11,12,20000),(2,11,12,20000),(6,11,12,20000),(5,12,13,20000),(1,9,13,20000),(5,12,13,20000),(1,9,13,20000)],[(3,9,11,20000),(3,9,11,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(7,11,12,20000),(7,11,12,20000),(4,11,13,20000),(4,11,13,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(5,10,13,20000),(7,11,12,20000),(4,11,13,20000),(7,12,13,20000),(3,8,13,20000),(3,8,13,20000),(7,12,13,20000),(4,11,13,20000),(7,11,12,20000),(7,12,13,20000),(7,12,13,20000),(6,8,12,20000),(3,8,13,20000),(3,8,13,20000),(6,8,12,20000),(3,9,11,20000),(3,9,11,20000),(6,9,13,20000),(6,9,13,20000)],[(7,8,13,20000),(7,8,13,20000),(4,11,12,20000),(4,11,12,20000),(6,9,12,20000),(6,9,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,13,20000),(7,8,13,20000),(6,9,12,20000),(6,9,12,20000)],[(7,9,13,20000),(7,9,13,20000),(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : List (Nat × List Nat) := [(62800,[2381,2342,2670,2573,2148,2407,2606,2528,2905,2313,2396,2752,2539,3031,2214,3029,1831,1932,2721,2213,1500,2581,2683,1824,2376,2305]),(72759,[4015,2457,3159,2599,2266,4225,3336,2698,1308,704,3494,3609,1769,3659,2876,2641,3610,2826,2412,1832,2073,2193,2535,2926,3871,3666]),(67758,[2866,3127,2442,2990,2127,4199,2232,3045,756,1508,2891,2716,1890,3391,1997,2748,3006,3141,1103,2457,1953,1951,2657,2185,4667,3713]),(63556,[2350,3651,2664,1294,2153,1916,1561,1329,994,4231,2695,3126,3138,2959,3757,1906,1838,1508,2467,2615,2423,2674,1539,2765,2277,3726]),(63301,[1459,2843,2029,3418,1449,3934,2249,1649,2245,1946,931,2891,2530,1002,2581,2220,2706,2822,3312,1501,2799,3899,3538,3596,1188,2564]),(73212,[2086,1706,2623,2892,3707,3345,2375,3837,3683,2766,1430,2769,3538,3943,3841,3707,2243,3482,1550,2496,3952,2596,2070,2141,1108,3326]),(63158,[2475,4309,1071,1159,3631,3079,2616,4329,3164,2301,3141,2710,2484,2383,1016,1329,2560,1899,2231,1378,3096,2464,2172,2657,2198,1306]),(61150,[2044,2501,1870,1598,3911,1318,2393,1334,1686,2140,2741,2389,2276,1235,2239,3604,2600,3589,2584,2554,2873,869,4360,1334,2045,3063]),(63718,[4319,1974,3691,2580,2317,2490,1849,3967,2373,2654,3775,1641,1434,1071,2668,1740,1640,3570,1651,3699,1163,3030,2417,3114,919,1972]),(63305,[2958,804,2461,3131,2244,2125,3418,2023,2600,2636,1824,3699,4442,1971,2877,1221,2338,2988,1194,2581,2687,1570,2270,2739,3701,803]),(71972,[3137,4153,3212,2216,1505,1216,3199,1615,3734,1463,1699,2620,3714,2811,1250,2937,2649,3094,2193,4645,3382,3659,2769,3053,3147,2900]),(60197,[2583,1338,1585,1369,1486,2116,2907,2655,2774,3115,1356,1354,899,2881,2539,1463,3625,2816,4038,3688,2869,2324,1331,1269,2895,2922]),(69612,[3526,1825,4320,3135,1894,3465,2698,4134,2576,2847,4492,1941,3076,377,2491,2237,2361,1977,2511,3646,2472,2513,2791,2116,1316,2875]),(77729,[3173,3141,2052,2567,3116,2491,2905,2342,4103,4944,3459,1988,2301,2644,3892,3550,3314,3253,3256,1635,1647,3346,3601,3285,3992,1732])]
private def n4_1 : List (Nat × List Nat) := [(63303,[2012,2833,2890,2739,2431,2656,2141,2127,2811,2526,2439,2866,2142,2066,2705,3312,2145,2361,2527,2376,2088,2014,1673,2067,2785,2571]),(63406,[3286,3574,2256,1561,2134,2146,1829,1644,978,4267,2281,2230,3440,3563,3419,1898,1566,1246,2681,2224,2132,2845,2091,2877,1716,3522]),(69507,[2957,2204,1975,2612,2502,4303,1960,2623,1958,583,2805,3073,2771,3750,2895,2673,3218,2358,1642,3534,1086,1945,3387,3045,3612,4036]),(66162,[2944,1847,1899,4773,3550,2368,2907,1220,2118,2977,2736,2897,1256,3057,1561,2884,2195,925,1793,3294,3818,3409,2887,2481,2148,2218]),(61810,[1823,1810,1816,1210,3533,906,3032,2236,1515,1556,3246,2619,2417,2052,2229,3846,2068,3646,2894,2472,2744,1287,4352,2003,1870,2628]),(63068,[1198,2993,2710,3191,1006,3558,2662,2138,1721,1559,1322,2613,2232,1643,2346,2235,2392,3266,3675,863,3157,4350,3348,3264,1473,2153]),(62579,[2516,4406,1121,1467,3063,3891,2824,3742,4037,2436,2746,2828,2494,2878,1211,1470,2012,1779,1769,1746,2937,1623,2694,2008,1719,1162]),(62010,[2878,1012,1357,1499,1490,2639,2485,2350,3446,2639,2320,1737,1693,2696,2537,1556,4510,2822,4007,3701,2936,2445,1091,916,2263,2985]),(77314,[2570,3405,2758,3084,2816,3071,3048,2353,3341,5050,3051,1813,2212,3323,3656,2851,3253,3829,3416,2207,1877,2648,3706,2776,4047,1153]),(64887,[3790,2005,4552,2791,1377,2444,2868,3832,2371,3043,3642,1753,2083,712,2834,1909,2451,2530,1288,3387,1561,2955,3054,1856,1382,2417]),(61836,[2561,1014,1705,2657,2769,1214,3539,2801,2203,2158,1961,3725,4237,1917,3401,1415,2418,2814,2033,2137,1733,2642,1446,2803,3727,806]),(73548,[2493,4159,3681,2436,2050,1456,3573,2019,3255,1762,2110,2131,3892,2805,1013,3344,2697,3284,2336,4441,3735,2593,2184,3612,3267,3220]),(64004,[2556,855,1993,3278,2461,1626,1945,2921,2204,3008,2427,4484,4424,1910,1662,1232,2177,3177,2281,1688,2587,2448,1990,2784,4123,1763])]
private def n4_2 : List (Nat × List Nat) := [(63916,[2118,2596,2658,2644,2164,2312,1831,2517,3104,2036,2864,2583,2622,2553,2854,3332,2628,2137,2915,1948,1943,2297,1953,2260,2575,2472]),(66746,[2667,3533,2947,1541,2114,2038,2673,1597,963,3483,3179,2536,3494,3162,4318,1577,1515,1280,3143,2433,3078,2654,2131,2854,2440,3396]),(62621,[2341,3943,2175,1015,3287,3148,2450,4174,2925,2556,2679,3189,2751,2877,850,1563,2654,1340,2272,2083,2633,1740,2762,2566,1570,1078]),(64951,[2409,1778,2817,3728,4111,2874,3095,1289,2143,2719,3082,2718,1063,2355,1995,3085,2259,474,2377,2909,3489,3651,2042,2068,2612,1809]),(63836,[3097,2287,1419,1230,3762,1150,2148,1929,1911,2037,2708,2724,2089,1329,2946,3872,2904,3478,2444,2564,2984,1373,4533,1915,2046,2957]),(73303,[2112,1769,4168,2810,4328,2542,1801,4099,3067,2554,980,3031,3199,3479,3702,2439,2864,3110,2019,2432,3577,3129,2412,2037,2048,3595]),(73080,[3214,4142,3530,2296,1773,1953,3060,1324,3907,1296,2036,3048,3601,2529,1660,3367,2496,3069,2142,4733,2943,3120,2719,3186,2964,2972]),(63055,[3068,1709,1176,2539,1105,2180,2856,2993,2596,2808,2165,1834,1659,3315,1885,1600,3757,3266,3930,3318,3429,2394,1166,894,2420,2993]),(76266,[2612,3812,2851,3053,3617,2927,2540,2357,3172,4069,3433,1575,2348,3647,2987,2536,2368,4420,3844,2590,1688,3061,3248,2612,3719,1180]),(64773,[3812,1992,3822,2855,1662,2563,2348,3540,3175,2824,4049,1946,1770,939,2526,1836,1764,3167,1275,3201,1525,2926,2601,2540,1248,2867]),(62632,[2351,1176,1839,1794,1531,2151,2832,3105,2626,3560,1554,2582,915,2846,1583,1907,2680,2877,4682,3516,2984,1753,1227,2013,3029,3519]),(66911,[1722,2882,3632,1792,2104,1759,3392,1073,3533,2138,1767,2483,3782,2283,664,3033,2985,2712,1908,4170,1603,4100,2715,2793,2610,3276])]
private def n4_3 : List (Nat × List Nat) := [(61916,[2420,2664,2795,2575,2157,2199,1999,2552,2976,1978,2788,1987,2264,2847,2606,3045,2141,2236,2683,1698,1945,2373,2276,1970,2451,2291]),(72419,[2555,1838,3243,2876,4664,2977,2062,4017,2640,2787,1247,2840,3294,3500,3474,3204,2531,3512,2189,2259,3015,3301,1847,1757,1513,3277]),(65546,[3047,4648,1406,2221,3223,2691,3260,4374,3286,2996,2287,3160,2364,2314,1126,1275,2637,1391,2227,1707,2446,1807,2775,2587,1978,2313]),(68272,[2393,1977,2810,4516,3628,2655,3409,1294,2453,2592,3555,3514,1235,2576,1890,3259,2719,754,2302,2778,3768,3193,1977,2174,2604,2247]),(63320,[1959,3263,2390,3247,1320,3670,2907,1924,1626,1852,767,2662,1792,1619,3215,2468,2822,3276,3106,1498,3036,3456,3083,3501,1287,1574]),(61751,[2106,1174,2070,3086,2306,1599,2780,2585,1997,1862,2781,3614,3939,2460,2752,940,1862,3344,1994,2402,2738,2867,2193,1778,4102,420]),(69265,[2764,3911,3080,1593,2342,1350,3367,2084,3176,2130,1654,2836,3050,2110,1430,3927,2268,3410,2364,3837,1932,3610,1409,3469,3386,2776]),(59842,[3228,1284,1431,1507,2049,3231,2498,1742,3457,3401,1306,1431,1345,2100,1899,1288,2994,2978,3424,2936,2841,2481,1296,1262,3058,3375]),(77000,[2285,2938,2616,3004,3178,3030,1644,1918,3956,4309,3890,2712,2368,3230,3028,2628,3776,4117,3385,2425,2103,2558,3209,3409,3681,1603]),(73951,[2370,2661,3562,2538,2867,2812,2661,1834,3622,4322,2698,2545,1954,3859,3250,2279,3363,3076,3497,3158,1033,2122,4646,3478,2650,1094]),(65463,[2304,1416,1631,1491,1720,3534,2867,2813,3253,2210,2640,1689,2044,2106,2805,1760,3975,2341,4972,3949,3054,2769,1260,1246,2571,3043])]
private def n4_4 : List (Nat × List Nat) := [(61931,[2364,2542,2709,3044,2235,2278,1835,2488,2783,2501,2301,1643,2798,2468,2268,3135,2196,2117,2607,1986,2141,1969,2189,2225,2752,2357]),(64244,[2317,3167,2394,1637,2461,1997,2791,1602,1344,3738,3431,2019,3227,3059,3644,1341,1315,1722,2708,1958,2735,2649,1612,3172,1959,4245]),(68455,[2739,2047,2797,2474,2863,4422,2507,2630,1473,1152,2901,2299,2564,3170,2008,2184,3552,2171,1871,2536,1501,2097,3032,3233,4146,4086]),(65109,[1827,3673,2188,1735,2322,2033,2614,2002,690,3803,3419,1861,3562,3258,3961,1779,1513,1883,2719,2921,2647,2841,1784,2754,2080,3240]),(65801,[1769,2876,2662,3309,1865,4128,3123,2241,1815,1891,1445,2908,2584,873,3014,2442,2517,2452,4685,1931,2522,3318,3062,3004,1443,1922]),(73267,[1990,2227,3151,2632,3813,2903,2139,4456,3024,2618,1137,2886,2968,3337,4088,3590,1987,3210,1844,2785,3501,3246,2370,1819,2211,3335]),(63848,[2376,4563,1547,1571,3153,3100,1983,4181,3120,2803,2637,3140,2023,1958,1559,1631,2744,1702,1606,2096,3222,1617,2418,3052,2400,1646]),(67660,[2292,2169,2516,4519,3241,1616,2922,2206,2048,2978,3102,3704,926,2958,1522,2947,2357,908,2441,2990,3395,3409,2380,2581,2858,2675]),(66368,[4420,2084,3449,3018,1711,2029,1945,4066,2958,2506,4063,1968,1651,997,2887,2066,2195,3195,1637,3602,1426,3041,2534,3214,948,2758]),(62557,[2466,1065,1562,2841,2621,1449,3004,2709,2739,1302,2494,3478,4110,2308,3604,913,1635,3036,2320,2372,2368,2858,2048,2510,4124,621])]
private def n4_5 : List (Nat × List Nat) := [(64139,[2207,2758,2822,3181,2059,2170,2022,2465,3020,2361,2507,2029,2791,2435,2856,3038,2694,1787,2533,2306,2157,1709,2548,2324,2764,2596]),(66369,[2188,3377,1929,1623,2151,2389,2475,1210,1291,3528,3642,2605,4008,3722,3792,2081,1790,1801,2842,2555,2591,2863,1858,3104,1497,3457]),(67682,[3070,2457,1787,2393,3086,4536,2184,3029,1129,1483,2450,2027,2320,2964,2179,2999,2498,2567,1749,3023,1144,2352,2811,3284,4457,3704]),(64730,[2602,2550,1006,1316,2996,979,2596,2690,1979,2424,3084,2690,1841,1764,2607,4622,2040,3554,2857,2095,2913,2156,4188,1792,2411,2978]),(61366,[1921,2891,2544,3086,1967,3597,1876,1839,1611,2272,658,2859,1834,701,2780,2333,3031,3172,3331,1520,2725,2909,2395,3930,1359,2225]),(74559,[2443,1683,3436,3312,3568,3489,2028,3787,3298,3327,1817,3825,3713,3195,2566,3124,2351,3584,1972,1823,3445,2852,2304,1694,1838,4085]),(63261,[2300,4045,1736,1170,3019,2653,2262,4227,3299,2234,2731,3177,2336,3093,1382,1369,3278,1186,1881,1951,2763,2170,2929,2833,1789,1448]),(75045,[2455,2411,3346,2693,3428,2730,2269,1557,3682,4793,3509,2014,2461,3493,2702,2007,3878,3759,3065,1892,1526,3234,4109,3116,3421,1495]),(63955,[4021,1971,4184,2387,1596,2855,2384,3998,2191,2458,3765,1511,2132,609,2965,1724,1688,2962,1448,3365,2162,2984,2984,1785,1639,2187])]
private def n4_6 : List (Nat × List Nat) := [(63340,[2805,2639,2673,2771,2104,2174,1846,2489,2924,2331,2110,1722,2812,2652,2628,2987,2352,1644,2732,2085,2612,2078,2508,2448,2919,2295]),(68535,[2760,2260,2322,2452,2717,4126,2994,3098,1274,1473,2606,2173,2145,3334,2235,2838,3021,2294,1653,2508,1307,2137,2934,3555,4254,4065]),(67144,[2125,2026,2296,4003,3377,2544,3072,1800,2280,3298,3267,3113,622,2480,1841,3039,2441,1111,1871,3084,4369,2853,1878,3235,2826,2293]),(64263,[2904,1771,1849,2000,3643,1060,2405,1965,2131,2025,3065,2932,2538,1850,1793,3491,2104,3744,3454,1946,2790,1159,4172,1985,1942,3545]),(63369,[1308,2894,2417,3226,1415,3150,2813,2165,2137,1441,1052,2815,1727,2074,3325,2016,2479,2943,3884,2080,2398,3197,3615,3589,1170,2039]),(73214,[2258,1909,3645,2543,4117,3351,2077,3924,3120,3245,894,3046,3255,3095,3524,3208,2412,2802,2111,2649,3326,3198,2600,1560,1936,3409]),(60530,[2926,1437,1298,1886,1578,2922,2956,2146,2668,2900,1954,1322,1622,3169,2049,1714,4103,3291,3623,3446,2827,2325,744,479,2189,2956]),(78045,[1790,3464,2871,3919,2474,2138,3080,2974,3253,4864,3810,1949,2717,2752,3347,2690,4172,3668,3255,2294,1789,2375,3983,2897,3583,1937])]
private def n4_7 : List (Nat × List Nat) := [(63582,[2873,2695,2723,3061,2102,1923,1963,2755,2475,2394,2298,1811,2841,2804,2222,3110,2601,1923,2770,1867,2366,2415,2453,2132,2734,2271]),(71556,[1720,1780,3745,2512,4367,2554,2906,3859,2834,2939,1242,2902,3429,3733,2836,3240,3135,3095,1813,2278,2639,3337,2191,1895,1221,3354]),(67377,[2708,3888,1738,1229,3024,3670,2782,4249,3250,2323,3439,3252,3384,1436,1511,1926,3000,1065,2981,2341,3099,2378,2842,2120,2067,1675]),(69573,[2446,1911,2067,4067,3491,2460,3359,2201,2656,2610,3685,2787,928,2222,2572,3594,1801,1020,2306,3100,4266,3712,2119,2906,3121,2166]),(64600,[2911,2093,2438,1378,3173,1396,2980,2051,1929,2117,2977,2846,2040,1601,2492,3764,2274,3769,2591,1640,3819,800,3929,2191,2395,3006]),(62117,[3055,1029,1542,3387,2595,1628,3428,2262,2469,2778,1458,4117,4606,1305,3124,1438,2225,2729,1923,2439,1476,1731,1736,2877,3559,1201]),(73734,[3335,4383,3537,2095,2009,1631,2971,1235,3795,1462,2061,2945,3624,2936,1203,3162,2325,3717,2670,4385,2938,3894,2107,3368,2998,2948])]
private def n4_8 : List (Nat × List Nat) := [(63503,[2579,2838,2645,2920,2507,1861,2283,2712,2565,2126,2290,1430,2787,2459,2732,2844,2928,2060,2497,1988,2532,2051,2096,2872,2668,2233]),(68204,[2895,2867,2638,1855,2132,2662,1912,1307,1663,4030,4040,2669,4385,3182,3435,2058,1715,1664,3015,2037,2925,2688,1729,3080,1752,3869]),(67468,[2907,1937,1932,2420,1870,4222,2940,3390,1015,1491,2560,1955,2421,3781,2010,3034,2657,2489,1629,2666,1865,2224,3504,2737,4191,3621]),(67209,[2813,1704,2715,2157,2605,4696,2786,2572,963,1796,2372,1859,2693,2906,1731,2541,2933,2307,1569,2629,1961,2058,3452,3354,4464,3573]),(64050,[955,2850,2017,4092,1151,3414,2058,2173,2528,1204,1666,3012,2261,1185,2654,2151,2067,3407,3672,1222,2621,4135,3215,3624,1538,3178]),(72774,[2086,2369,3501,2527,4537,2914,1523,3806,3016,1960,866,3122,2920,3843,4488,2880,2719,3292,1739,2673,3505,3357,2316,1504,1925,3386])]
private def n4_9 : List (Nat × List Nat) := [(62336,[2072,2674,2958,2816,2107,2359,2067,2511,2885,1871,2537,1512,2712,2662,2500,2708,1938,2107,2756,2228,2526,2095,2488,2303,2795,2149]),(64531,[1748,3159,2495,1442,2893,1961,2095,1620,686,3484,3734,1931,3516,2911,3884,1458,2174,1851,2564,2415,2948,3122,1285,3557,2110,3488]),(69600,[3018,2182,1552,2782,2808,4446,3157,2869,1658,1142,2665,2114,2540,3249,2571,2846,2750,2373,2203,2782,1092,2174,3044,3398,4029,4156]),(62228,[2440,2742,1920,1503,3980,705,2295,1499,2103,1686,2773,2759,1899,1104,2772,2779,2960,3367,2564,2193,3050,1377,4436,1151,2526,3645]),(65456,[2330,3081,3509,3038,977,3310,3254,1702,1462,1475,1413,3707,1963,2250,3099,2479,3476,3064,3499,640,2975,3105,3065,3547,1154,1882])]
private def n4_10 : List (Nat × List Nat) := [(64105,[2805,2355,2816,2954,2347,2386,2186,2298,2966,2453,2312,1770,2914,2593,2494,3193,2644,2124,2534,1933,2357,1765,2074,3110,2450,2272]),(66527,[2301,3433,2114,1959,2109,2462,2152,1385,1390,3522,3521,2614,3850,3448,4153,1567,1618,1762,2534,3200,3059,2066,2014,3041,1571,3682]),(69909,[3803,2206,3432,3506,3723,2326,3351,1786,1814,1880,3413,3787,599,3493,2360,2884,2651,774,3420,2098,3711,3643,1749,2573,2979,1948]),(61115,[2457,2044,1790,1107,3597,1375,3334,2033,1527,2165,3173,2662,2212,1703,1728,4235,2224,3909,2931,1950,2731,975,3521,1366,1687,2679])]
private def n4_11 : List (Nat × List Nat) := [(63530,[2772,2593,2604,2996,2127,2379,1490,2683,2691,2228,2383,1907,2917,2495,2462,3200,2238,2022,2896,2261,2543,2064,2222,2404,2774,2179]),(62857,[2215,5092,1327,1524,3462,3632,2633,4108,3185,2299,2934,3357,2138,2687,1204,1607,2489,1931,2048,1718,2245,1589,2092,2047,1856,1438]),(67473,[2827,2056,2892,5086,4273,2127,3603,1820,2346,2942,2722,2434,919,2886,1561,2100,1689,1063,2746,3093,3569,2443,2297,3165,2280,2534])]
private def n4_12 : List (Nat × List Nat) := [(62649,[1710,1947,2597,1927,1863,2515,2284,2404,2851,2420,2899,2598,2263,2585,2642,3115,2517,2188,1685,2425,2765,2548,2450,2577,2775,2099]),(65297,[3003,3605,1893,2355,1555,2847,2571,1269,1662,3926,2997,2703,3738,3789,3656,2113,1067,1833,2032,1995,2866,2161,2491,2016,1486,3668])]
private def n4_13 : List (Nat × List Nat) := [(63882,[2153,2110,2576,2404,1927,2639,1858,2462,2820,2561,2584,2680,2048,3009,2642,3158,2468,2445,2098,3034,2460,1799,2318,3111,2493,2025])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2546 168535016 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2546 168535016 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2546 168535016 cN4 5 9 = true := by decide
private def cP5 : List Nat := [1,2,3,4,5,7,8,9,10,11,12,13,15,20]
private def cSh5 : List (List Nat) := [[11,0,1,1,6,3,4,5,11,7,8,9,8,3],[0,11,0,1,5,2,3,4,10,11,7,8,9,4],[1,0,11,0,4,6,2,3,9,10,11,7,10,5],[1,1,0,11,3,5,6,2,8,9,10,11,11,6],[6,5,4,3,11,1,1,0,2,3,4,5,7,7],[3,2,6,5,1,11,0,1,5,6,2,3,10,9],[4,3,2,6,1,0,11,0,4,5,6,2,9,10],[5,4,3,2,0,1,0,11,3,4,5,6,8,11],[11,10,9,8,2,5,4,3,11,0,1,1,2,7],[7,11,10,9,3,6,5,4,0,11,0,1,6,11],[8,7,11,10,4,2,6,5,1,0,11,0,5,10],[9,8,7,11,5,3,2,6,1,1,0,11,4,9],[8,9,10,11,7,10,9,8,2,6,5,4,11,2],[3,4,5,6,7,9,10,11,7,11,10,9,2,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(5,11,13,20000),(7,8,13,20000),(4,9,13,20000),(7,8,13,20000),(5,11,13,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(4,9,12,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(4,9,12,20000),(8,9,13,20000),(8,9,13,20000),(4,9,12,20000),(4,9,13,20000),(1,10,11,20000),(1,10,11,20000),(7,10,12,20000),(1,11,12,20000),(3,8,12,20000),(3,8,12,20000),(1,11,12,20000),(7,10,12,20000),(5,11,13,20000),(1,11,12,20000),(1,11,12,20000),(5,11,13,20000),(7,8,13,20000),(8,9,13,20000),(3,8,12,20000),(8,9,13,20000),(3,8,12,20000),(7,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(7,11,12,20000),(6,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,8,13,20000),(7,11,12,20000),(8,10,13,20000),(8,10,13,20000),(7,11,12,20000),(7,11,12,20000),(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(8,10,13,20000),(8,10,13,20000),(6,8,13,20000),(7,9,13,20000),(7,9,13,20000)],[(3,8,9,20000),(3,8,9,20000),(5,8,13,20000),(7,10,13,20000),(7,10,13,20000),(5,8,13,20000),(8,11,13,20000),(8,11,13,20000),(3,8,9,20000),(3,8,9,20000),(5,8,13,20000),(8,11,13,20000),(8,11,13,20000),(5,8,13,20000),(7,10,13,20000),(7,10,13,20000)],[(7,8,12,20000),(7,12,13,20000),(7,12,13,20000),(7,8,12,20000),(7,8,12,20000),(7,8,12,20000),(7,12,13,20000),(7,12,13,20000)],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n5_0 : List (Nat × List Nat) := [(329758,[9946,12112,11605,11089,10721,11688,9939,9276,13367,9429,10963,8994,10371,8869,11674,10731,9493,7222,6920,11841,9535,9665,11592,11279,10877,11230,9599,10683,9754,11551,9443,8300]),(323819,[4681,16012,8845,6497,7025,10429,10196,11836,6752,8758,10082,6603,7886,11230,10205,16875,6531,12617,14658,13475,4790,9262,11541,8747,7107,11148,12708,7822,14103,12939,12890,9569]),(308904,[3930,11447,13546,11479,15880,5687,8304,11369,8392,7399,4018,11877,6011,8354,10008,6836,9646,10613,11014,12222,14270,8214,5842,12469,11176,7056,8003,15408,10724,8902,5512,13296]),(300479,[6074,13262,11596,7871,12909,7059,10495,15957,8317,7600,5688,12052,9627,7603,10097,3601,8378,11336,7309,12957,12007,6895,4629,13036,7712,8525,10758,10168,10604,7964,3281,15112]),(337656,[7110,3239,11091,13999,9729,10050,13719,12224,13856,12044,7534,13810,13228,16626,9419,13113,9497,8892,11297,16374,15098,8226,13679,5685,9999,8805,9249,6172,8175,6500,11894,7323]),(353944,[14467,12948,10858,6039,9503,10928,11828,8815,14282,18379,12763,8058,7645,10095,8345,9145,6438,11709,8884,10117,17616,11108,12159,7752,12054,9074,12841,16443,15344,3677,13065,11565]),(320035,[11533,4471,5545,10290,10515,11187,13074,11331,5847,11006,5253,14025,11315,3713,9302,13075,12720,5777,11836,6778,9727,8177,11600,13020,13250,13658,9425,11092,16579,9964,9515,5435]),(298363,[11554,6360,3241,8061,5823,11236,5964,6749,10896,7942,11219,8886,5091,16146,12547,5579,12464,10611,7735,7060,10167,6072,10359,13272,13426,5170,13265,8411,9760,12355,9827,11115]),(343740,[6976,8897,10557,8214,6494,5915,6097,13917,12776,8383,13753,15457,14400,9556,14973,10630,13560,11416,8451,8178,9313,18818,14676,5478,8702,8297,6339,14587,11252,12996,10577,14105]),(372753,[14566,14495,19668,7364,12471,9316,8917,9054,10060,10640,6687,12155,11672,15987,12571,12718,18415,13506,11581,9267,6004,7922,12323,15175,13724,15978,9613,9467,8855,6028,13132,13422]),(362877,[6963,14404,6828,14172,12308,10894,14050,10140,8775,12932,18328,10008,16044,11912,8958,13510,11596,14981,9581,7369,13758,12999,6340,17654,13411,10108,8859,6941,10018,11324,8859,8853]),(324309,[16203,9915,15103,16973,6840,10628,7016,9534,10953,9700,14973,9473,8369,5681,6217,7069,6676,11457,16292,7160,11327,10125,14399,8987,6573,11751,7550,2975,11523,12029,6539,14299]),(351998,[10039,13068,7321,14840,8254,8752,14591,11475,9607,12753,14906,8176,18419,13047,12983,8526,8826,13864,13429,8618,10007,11184,4068,16926,11394,9297,7425,12053,10567,11691,11837,4055]),(345885,[14393,13688,10356,4105,9669,7231,17755,8052,15541,14991,10221,8969,9207,8698,8847,11438,6344,7689,11622,7089,16607,10749,9286,9574,10577,8422,12427,14858,7777,10001,14302,15400])]
private def n5_1 : List (Nat × List Nat) := [(332201,[9966,10569,11814,10329,10556,12360,13793,9734,11280,7043,10491,10427,10589,7747,10627,10565,10602,10343,9607,10641,10415,9164,12979,10576,10580,10359,8195,11262,8236,12160,10254,8938]),(314679,[7310,16653,9230,8664,6756,7779,9681,13313,12438,9657,11313,7504,5940,10772,8448,15952,6780,14607,10083,12699,3057,8544,11846,7277,7316,8297,13919,8941,13054,10812,9515,6522]),(311601,[8608,13642,10983,8547,15938,5544,9045,10956,7574,7120,4783,11402,10159,10137,8402,6225,12998,11429,8710,16675,13372,6258,4215,10843,7846,7512,6637,12851,13416,10345,7390,12039]),(325304,[13689,9174,3681,10550,10377,12842,4787,9536,9698,5307,11566,10203,7769,14946,13061,8382,8543,9884,8147,8277,11240,6382,12885,14789,17242,3910,12401,10015,10724,11845,12258,11194]),(337381,[11406,11173,11600,9514,11574,12491,7504,11362,7411,7190,11486,11067,10449,12813,12648,10811,5863,8248,11584,9680,12350,13050,8890,6110,11407,19227,17009,13920,7145,11323,2890,8186]),(341881,[12374,13988,12109,3795,8421,6259,13889,8357,12495,18122,10219,9870,7923,9429,7741,7897,8526,8435,8941,7091,17668,9844,12495,10918,12245,9556,13341,14182,9946,10907,14359,10539]),(325576,[11054,8655,8534,8275,6508,14984,10283,11124,10032,11796,8299,18326,10818,6060,10462,15242,13314,5845,8412,7780,9114,8771,6818,11150,10188,11572,10085,9883,17746,7069,10149,7228]),(322495,[13501,6075,10639,10567,15565,12690,10163,13440,8897,10495,12240,10896,6045,8490,3534,6961,8690,7773,8640,12744,3639,17027,6062,8609,11897,9727,10458,10189,7301,10941,18144,10456]),(355048,[9618,9710,10043,13054,9414,7082,7040,15941,12171,10402,9362,10534,14782,11197,16954,12894,12953,12585,7698,6609,10859,16602,11972,4540,8438,8079,6333,16000,11822,13713,13282,13365]),(351858,[13002,12214,14743,9021,10162,9526,7828,12450,14084,12017,8210,14004,7221,13822,12437,8175,11509,12952,15046,6555,6404,10506,14319,16511,9314,16404,5463,8543,9363,7103,9060,13890]),(354625,[7532,12770,5853,15638,11118,7836,15806,9560,9224,12564,16819,10044,16216,11915,10400,11592,11263,14127,10683,9589,13058,14615,5638,18761,13127,10883,8428,7160,9394,8134,8545,6333]),(316571,[11977,11360,14670,16943,5906,11881,6134,6466,6356,12033,14150,9471,13128,4873,6250,7792,8724,10045,14186,7801,12457,8076,12128,7344,7919,7874,9915,6382,10462,9229,8351,16288]),(324910,[11804,4711,7503,11765,10489,11892,11222,8873,13311,11936,6909,13808,11502,2811,9851,15589,15557,6818,8813,6045,8105,7009,6756,13810,6834,12551,14619,8879,17504,9196,9683,8755])]
private def n5_2 : List (Nat × List Nat) := [(341702,[10374,9612,10109,10303,10470,13873,11459,10906,11938,8611,9858,7652,10034,8398,12427,11786,9874,10477,12076,13009,11973,11336,11458,11396,10339,11198,9292,11807,9066,10393,11043,9155]),(317140,[6702,14893,8008,11165,9931,5067,11819,9850,10107,9667,10456,7350,4261,9821,10518,15407,7227,15506,12718,12449,3776,9214,12910,5352,8191,8570,12996,9525,13852,10430,10826,8576]),(325143,[12860,6839,7280,11090,9687,11464,12051,11471,9169,10558,6740,14357,11823,5394,10712,14079,13453,7096,9348,5402,10630,7934,8925,9201,11330,13282,10460,9805,19611,7378,11185,4529]),(342807,[11245,6564,9274,14930,11186,7804,9311,10903,16000,15507,3916,12401,13868,14621,7013,9462,12033,9431,12429,15579,13855,8095,12717,6667,12484,11569,12263,3772,6410,11905,11233,8360]),(337377,[13178,12276,9969,7950,8896,12806,11329,9157,4780,6157,11695,15352,10318,14766,10791,11277,10060,11280,10372,9773,13260,13882,7227,6183,8150,16323,16427,11786,6579,12271,4976,8131]),(350394,[13141,13964,7159,4362,12782,6611,11682,11742,11941,15295,14513,8756,7477,11444,4622,10940,7106,5865,10022,9667,16591,9541,13673,10790,11177,13085,10169,16191,11589,9706,13385,15406]),(312868,[14213,9134,17763,14900,4938,10596,7941,9612,5378,11336,14079,6145,9246,7082,7361,9827,10501,8161,13230,9754,14781,9712,12120,8218,9059,6121,8350,4405,11712,7861,7339,11993]),(321506,[9916,6597,10780,13022,12165,12743,10520,14219,9224,10993,10940,11928,5105,8835,8346,3149,6120,11296,8400,9383,5422,16384,5603,11088,8013,13483,9391,7213,9082,11966,17766,12414]),(339453,[10124,11187,10113,9295,9975,6833,8648,12283,13915,8468,8973,7920,17020,10540,15076,8879,12595,8413,6453,8714,8879,19317,14106,6855,11036,6074,8621,9868,13516,12001,8965,14791]),(345432,[12924,12222,18297,7136,10360,8449,7676,7412,11714,9873,9389,13217,12651,13983,11427,13173,13107,10222,10257,10152,3378,8077,12285,17116,11665,15355,5539,11665,6442,5740,12749,11780]),(312905,[12186,9314,10827,12086,11840,12287,10263,11865,8680,10858,9898,8504,4172,9792,5549,5688,12752,9518,3343,10106,6778,15027,8199,10808,8795,10173,8700,8057,8130,15205,16697,6808]),(320401,[11948,3395,5644,6206,8936,14245,7257,7282,8496,7336,13100,10494,9644,16388,12446,6604,8399,11940,10985,9729,8235,4452,12715,14154,12144,5048,11317,10992,14591,14483,10183,11613])]
private def n5_3 : List (Nat × List Nat) := [(343632,[10793,11186,9412,11204,11173,13392,12667,8916,9264,10544,10150,10039,11595,7547,11924,9935,9852,10383,10965,14032,9681,11233,12387,10923,11092,11574,9790,11940,8942,9477,10335,11285]),(337967,[10754,14343,10974,5684,10533,9037,14669,9640,12012,17670,12343,9389,7258,12667,8864,12386,6689,3790,8123,7897,14476,8966,9891,9076,10921,9534,8435,16428,10157,10604,12712,12045]),(315707,[14146,4080,4144,8613,10602,11667,8948,7486,12085,4377,13737,11682,7129,14062,14742,10220,6242,10076,9201,8982,10076,6378,12250,12806,14893,4974,9222,10093,10940,11246,8813,11795]),(317824,[7456,5678,8741,13091,9628,8707,7665,12091,12097,15239,6864,12699,12811,14428,6612,12691,9842,8353,10197,15825,12969,7380,12783,7334,11225,10868,7784,5381,3240,9671,11697,6777]),(324583,[14581,10535,11926,8287,14069,12255,8951,9684,4334,7241,9406,10803,12361,13210,10445,10611,7059,13508,7649,5976,13148,13913,9584,4941,7800,15888,16184,10116,7306,10601,4751,7460]),(356080,[7944,13601,6430,16333,10050,8792,14110,12898,12320,13024,17215,10265,12809,12684,11622,7445,9609,13738,13224,6874,10342,11380,5734,17202,11058,14251,6199,7677,11351,13525,9541,6833]),(314199,[16293,8883,15749,11648,5527,8393,7638,8536,6159,12191,14193,4879,10586,6011,9458,9251,11722,8779,11875,11871,13603,11224,10331,7837,12276,8400,6647,3112,13798,10145,6630,10554]),(322226,[11282,7226,11826,11577,14106,10492,10547,12817,8755,7187,13908,11815,6888,8297,4502,6754,13181,6933,9080,10420,5146,15797,7215,10742,10272,8960,13001,10107,7499,10613,17476,7805]),(364795,[6777,9387,12251,10547,6187,11636,7966,16498,13589,6515,10372,7906,16744,12251,13191,11652,11392,8963,10707,10173,11776,16479,11464,8018,10505,8429,12033,13526,12930,15009,13283,16639]),(343263,[5234,7942,11258,10527,9024,6814,8044,10996,13927,7741,9788,11056,17382,10668,13654,9652,12921,10312,7659,6062,8214,18967,16211,7375,9901,7376,7960,15194,13582,12102,10902,14818]),(338588,[5104,8302,9143,10502,12080,10618,10329,11539,12192,14784,7709,16296,11879,14024,9437,10665,11459,9454,13161,14461,15898,9790,14240,5617,12977,8372,11400,2653,7132,10598,10854,5919])]
private def n5_4 : List (Nat × List Nat) := [(340602,[12039,10495,8162,9577,10735,12221,11886,10335,10026,9426,11260,8438,12724,8167,11342,10856,11155,10472,9371,13998,9766,9976,12157,10895,9196,12239,9343,11661,9166,10854,11397,11267]),(328056,[7836,11183,12425,6236,14626,4937,10452,14758,10927,6370,7371,14631,11344,6728,9506,5950,8206,14021,10721,13977,13681,5387,5770,12352,10664,10596,9906,10651,13474,10045,7376,15949]),(308576,[9116,12870,8761,9371,11523,5444,9345,12315,9920,6230,5284,12077,9530,8785,6803,6697,11956,13552,9744,14424,14308,7036,2551,12639,7994,7455,7017,12809,11873,10300,6703,14144]),(318885,[4769,12632,10468,11823,7222,7909,10405,9156,9020,11052,7737,8764,4738,9778,10643,14808,1968,15319,9386,13861,4277,11374,14478,11777,8318,10191,13188,9370,13125,9651,11794,9884]),(333332,[13939,11485,10002,9558,11480,12887,9666,9499,8441,6629,11071,11693,14361,15437,8317,10783,7114,9952,12010,6268,10586,12848,7285,5819,6895,16765,18170,12143,7872,10325,4306,9726]),(332696,[12666,13892,10553,6046,6126,6773,16928,8865,11391,17477,9836,8437,8900,10830,11566,8466,4802,5453,11255,7650,15226,11245,7881,12044,12048,9909,9850,16706,7925,8910,13567,9473]),(321115,[11828,9272,6722,11056,10238,14272,9847,8944,10688,12595,4481,15163,10993,2433,9874,13637,12838,6750,9987,5215,9787,9500,9635,11693,9781,10616,13185,8602,15369,7947,9975,8192]),(309815,[12109,5449,5587,9232,11185,10056,8391,7497,10209,5863,13223,8388,6432,13589,17770,8038,9088,7776,10950,9155,10272,6934,11331,15765,11655,3679,15060,7722,8399,8598,9455,10958]),(377822,[15066,13382,20712,9462,12311,10649,8405,8469,10971,12138,6994,11455,10413,14650,11389,12563,17814,14681,11641,9398,7309,8493,13007,16036,12792,13024,10781,10593,9408,8608,12763,12445]),(325448,[11290,12661,16312,6220,12119,9794,10375,8950,9108,11139,6596,8290,10664,15464,13865,12828,15593,11787,11134,4959,3965,7101,11274,11860,12720,13610,3551,7823,5797,6292,9300,13007])]
private def n5_5 : List (Nat × List Nat) := [(336753,[9761,9026,10223,11052,10242,10533,12331,8719,9945,10941,11454,9135,10116,7099,9767,10337,13206,12677,10223,11832,8841,10070,12521,10870,11989,11219,10843,12346,8415,11032,8781,11207]),(324516,[8022,16462,9428,9405,9674,7981,12569,7085,9902,7860,6724,6605,6912,11578,8630,17893,6469,11402,11839,13799,4914,10897,11621,9452,8653,8730,13061,6343,14641,14705,10633,10627]),(297926,[6702,10289,11215,5908,11765,6880,8252,11663,10756,7291,4787,12409,10778,7089,8463,4959,8441,11196,11832,15212,12712,9766,4109,13756,8499,6270,8563,13180,10187,8871,4479,11647]),(325339,[15001,8004,5159,8890,13578,11184,8171,8687,8192,8394,13600,12654,8728,14367,15036,6360,9026,9512,8912,7919,7734,4028,14700,14116,12595,3878,13416,8373,11552,12973,9385,11215]),(341265,[8248,5892,10085,14199,8512,9520,11580,13745,14674,13388,8452,13757,12274,15889,6776,10559,12653,6592,11419,17312,12604,6321,10706,7405,9464,10552,13332,7332,5479,10957,12243,9344]),(322938,[11204,10054,12418,8139,12414,11625,8920,6365,5499,10292,9673,11508,12979,14029,12517,11212,6465,10046,8449,8190,10271,13542,6689,6282,7150,16307,16214,11938,5204,12828,4212,10303]),(331922,[11608,12877,9716,4019,8578,8531,17758,7509,14286,13951,11082,8935,9617,10751,5455,9449,6668,7646,9807,4844,15925,11390,12056,10224,9736,8282,11815,15375,9167,7678,14529,12658]),(305384,[9493,9708,11556,12079,13865,9699,9871,12329,7830,9681,12886,10695,2023,10269,7751,6058,13838,7787,5948,9984,5989,13545,5204,5201,11951,9826,8144,9846,7802,9003,18343,7180]),(306439,[13500,9564,17035,15290,3363,11755,7466,9351,7464,8747,14521,6013,8937,5954,8838,8558,7654,8390,14473,9521,14051,8447,11477,8565,7114,8439,3758,4972,10517,11661,9331,11713])]
private def n5_6 : List (Nat × List Nat) := [(326001,[9972,10551,9538,10581,10253,10913,11268,7052,12154,8182,11489,8038,10806,7712,10937,10689,11906,9980,10669,11800,9975,9891,11490,10446,9704,11459,9707,12623,7506,8243,10452,10015]),(320370,[8526,15072,9902,8561,7415,4582,10919,9360,7563,9595,9031,8930,9341,8715,10199,15558,2887,14255,14064,14019,2532,8842,11316,9062,9921,10135,12807,8404,12574,12276,15264,8743]),(318517,[12820,5156,6961,10941,8626,11171,9506,10510,9369,10199,6549,13378,9736,3788,10255,16212,11326,5018,5938,7464,11395,10314,9932,15263,9298,14019,11571,8019,16802,8607,10439,7935]),(319657,[11586,6039,6129,5913,10136,12886,6149,7123,12438,8541,14674,12505,7584,13560,15470,8850,10107,11474,9474,8964,8618,5681,10935,10137,14781,2887,13037,10260,9306,15405,8867,10141]),(337374,[9120,3915,9811,11442,12162,8850,8860,13043,15514,14038,8184,12037,12157,15245,8803,13685,8497,9142,14527,16172,14557,9860,12246,7479,7970,9878,9834,7290,6945,8177,10800,7134]),(322844,[11271,8302,12958,11659,10197,14264,11338,9678,5774,9055,7818,8578,12778,14946,14261,8875,4092,11815,6362,6947,11402,10220,5826,6375,9536,18816,13971,13326,6686,11635,5803,8280]),(326825,[14208,9370,14940,14422,7315,12934,10425,9705,4377,15264,14900,8218,10826,6376,11800,9938,10318,8166,15247,10596,10061,9927,8691,5736,6911,5880,8191,7877,11093,10251,7145,15717]),(318785,[11844,10685,11028,9406,13836,16004,9195,14047,12983,9990,12144,12557,8163,8229,4582,5075,10549,8758,6138,10383,3096,15567,7072,6747,9578,9644,10573,7934,7402,10592,16347,8637])]
private def n5_7 : List (Nat × List Nat) := [(330424,[11260,10784,10344,11015,10337,10996,12755,11621,9237,10203,10154,9031,11587,8195,10016,10693,12255,10360,7963,11103,9020,8169,13012,11039,10500,8806,10062,12683,7825,11245,9385,8769]),(357988,[11640,11234,10406,5715,10949,10587,16114,5779,10922,18934,12281,8769,9776,11521,9380,10049,6504,8511,7081,10116,16657,11513,12155,9958,9614,11591,10604,15486,12719,11149,14132,16142]),(324201,[11364,5570,8172,10734,11810,13043,7980,10280,12294,12352,8626,13790,10695,5075,9368,18870,11045,4727,11761,3260,9099,7050,7907,13103,7689,12524,10607,12163,16414,9328,9482,8019]),(316024,[14333,5687,5251,9181,7864,11747,7330,7973,9998,8364,13236,9230,10455,16283,15449,4727,6972,10240,11161,8869,8735,4641,9006,13595,14124,5833,10740,11854,13080,10881,12286,6899]),(326143,[6703,10246,8739,17209,11277,10013,7340,6460,13422,13143,5983,14318,14320,13236,7884,11229,10767,8390,11309,12754,14974,6761,12755,3561,11665,7774,12162,6359,4619,7885,13283,9603]),(366962,[5161,13227,8556,13957,12935,10743,15692,12564,11562,12323,19023,11093,16123,11763,9938,11303,11919,14449,11854,8726,11739,12955,5516,17398,12864,10254,11030,4078,10055,11208,8098,8856]),(351770,[7762,10529,9369,11093,9585,4608,6322,14986,13824,7191,11408,10826,16336,10021,16745,9159,14563,9685,8682,7442,9819,19111,14934,5267,9766,8480,8979,12619,13689,13971,11292,13707])]
private def n5_8 : List (Nat × List Nat) := [(331194,[9736,9317,9368,11241,12842,11177,9420,10804,10463,11401,10547,6738,11743,8258,11465,10800,12631,12108,10779,10421,9980,8623,11152,9898,8485,10454,10771,12738,8875,8581,10771,9607]),(321266,[6501,15541,9199,10968,6561,5117,13119,8188,12068,6351,9724,6997,6086,9367,10121,15944,7192,14404,13250,12135,5722,9887,12185,8737,7862,8614,17118,6555,13509,10510,12303,9431]),(315127,[6871,11425,14241,11371,14803,8722,10602,9326,12179,6195,5196,12907,9416,9781,7280,7127,10480,11783,9063,13084,11466,5764,3097,11145,7969,6316,6906,13411,13512,12240,6812,14637]),(303460,[8274,8152,11409,4833,11868,10506,9713,10443,10977,6840,4095,12075,9337,7827,8292,5985,9014,16132,11537,13639,12612,8674,5165,12620,8867,7230,5125,11707,11583,13004,3974,11951]),(305153,[9890,11805,10852,7969,11102,11814,13664,10031,4508,6040,9187,9130,12110,14205,11078,9994,8688,9149,7188,5943,9986,10439,7423,3974,12518,17011,13323,9832,4992,7542,2758,11008]),(360818,[14132,14891,18028,7202,6219,9317,7189,11060,11100,12104,5563,12056,7967,14740,12381,10200,17235,13834,11514,9228,7736,8770,13006,17531,12738,15127,9833,10143,7352,8183,13893,10546])]
private def n5_9 : List (Nat × List Nat) := [(330532,[9836,8349,8485,11117,11260,10623,12548,9161,8076,9049,11053,10012,8604,9183,9264,11002,12435,11756,12745,10831,10973,11004,11729,10190,10460,10690,9042,12840,8003,9223,9339,11650]),(322191,[5193,15351,6390,9627,8876,8160,10513,8538,9249,10308,6548,5657,7764,11769,7931,13296,6826,11436,16074,12266,3549,10987,12445,8315,9256,10919,13359,9023,16102,13929,12755,9780]),(302345,[5445,10732,13658,6035,17526,8480,7429,11691,10706,7956,4562,9109,11021,6561,7604,5840,8727,12124,8628,14011,13868,8005,6004,12521,10014,6396,8295,11679,12489,9753,4990,10486]),(329686,[9478,6561,8025,14170,12116,11308,11475,11724,12941,12894,4459,12558,13591,16689,9070,9904,8697,6572,11819,16195,14440,7666,15195,8694,8324,9819,7420,4347,7433,6734,12786,6582]),(347645,[7536,8710,11883,12524,5446,8589,10452,15213,12088,7355,9771,14347,14227,10615,13826,12839,12029,13359,4109,7937,11331,16844,12781,6530,11726,5551,8257,14857,14823,9240,9935,12915])]
private def n5_10 : List (Nat × List Nat) := [(332725,[10080,10278,8696,9876,10630,11814,10548,8817,9623,8527,11467,8948,11806,7968,11128,9967,12628,10861,10424,13544,10301,9060,12602,10525,8916,12641,8865,12289,9030,9546,10735,10585]),(309293,[6021,16903,7855,10194,7394,6584,9677,11231,7608,9099,9066,7591,5640,10853,10167,16738,6556,15429,12554,10127,4347,8442,11846,7344,6509,9071,12213,10126,11242,11811,13149,5906]),(321004,[11254,4268,5710,8887,7372,11050,7558,6463,11086,8869,12872,10190,7073,15645,16330,6965,9905,12152,6307,10396,9761,4792,10671,13159,16139,6244,15553,10073,11132,10710,10693,11725]),(318019,[10913,5310,9330,11250,14588,11897,9779,14643,9059,11101,13673,8758,5469,8286,2337,7651,10673,10095,7505,10359,3897,15512,7350,9623,12757,10752,9759,10191,6100,11211,16903,11288])]
private def n5_11 : List (Nat × List Nat) := [(346391,[10925,10561,9870,11175,13247,12422,12999,9918,8777,12631,10579,8872,10268,10162,11860,9635,13002,10924,12040,12141,8974,9579,11003,9068,8853,10427,10243,11539,11352,10018,10712,12615]),(336667,[9560,11628,5207,7192,8099,16182,7489,12035,10547,12448,9134,18030,9798,2853,9406,15218,14690,4454,10712,8195,10157,8157,9795,11938,11626,14197,11385,8841,18023,11354,10157,8160]),(328523,[15113,9694,17665,13087,4996,9666,5507,9545,9031,14358,16235,6034,8669,6226,6930,8479,8201,10287,12663,12701,13549,9822,11185,7225,12749,10121,8910,8446,15238,8515,7373,10303])]
private def n5_12 : List (Nat × List Nat) := [(328918,[10434,9584,10620,8794,9141,11555,9526,10931,14071,8708,11651,7843,8571,8585,10871,10063,11116,11749,12748,11056,11797,10842,10869,9761,9930,11670,9323,10913,8589,10033,9118,8456]),(325717,[14476,9424,9106,9600,13817,11478,8762,7193,4356,7648,8245,10327,12106,14883,9795,12477,5823,12573,7953,7269,14231,15410,9872,7518,5913,17173,16264,11426,7225,10957,3810,8607])]
private def n5_13 : List (Nat × List Nat) := [(337549,[8876,11936,9300,12650,10556,12313,11583,8658,9782,8868,10620,10230,8026,11147,11813,9397,11884,7261,11466,12422,10657,11474,10064,10520,11518,11194,10736,11994,10943,8323,9653,11685])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 32 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10356 3431895552 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10356 3431895552 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10356 3431895552 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,1,2,3,6,7,8,9,10,11,12,13,15,20]
private def cSh6 : List (List Nat) := [[11,0,1,1,3,4,5,6,7,8,9,10,7,2],[0,11,0,1,2,3,4,5,11,7,8,9,8,3],[1,0,11,0,6,2,3,4,10,11,7,8,9,4],[1,1,0,11,5,6,2,3,9,10,11,7,10,5],[3,2,6,5,11,0,1,1,6,2,3,4,11,8],[4,3,2,6,0,11,0,1,5,6,2,3,10,9],[5,4,3,2,1,0,11,0,4,5,6,2,9,10],[6,5,4,3,1,1,0,11,3,4,5,6,8,11],[7,11,10,9,6,5,4,3,11,0,1,1,2,7],[8,7,11,10,2,6,5,4,0,11,0,1,6,11],[9,8,7,11,3,2,6,5,1,0,11,0,5,10],[10,9,8,7,4,3,2,6,1,1,0,11,4,9],[7,8,9,10,11,10,9,8,2,6,5,4,11,2],[2,3,4,5,8,9,10,11,7,11,10,9,2,11]]
private def cU6 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(8,12,13,20000),(8,12,13,20000),(7,9,12,20000),(7,9,12,20000),(8,12,13,20000),(1,9,12,20000),(1,9,12,20000),(8,12,13,20000),(2,9,11,20000),(2,9,11,20000),(7,9,12,20000),(1,9,12,20000),(1,9,12,20000),(7,9,12,20000),(1,10,11,20000),(1,10,11,20000)],[(3,8,10,20000),(3,8,10,20000),(4,10,13,20000),(5,11,13,20000),(7,8,13,20000),(7,8,13,20000),(5,11,13,20000),(4,10,13,20000),(7,10,12,20000),(7,10,12,20000),(8,9,13,20000),(8,9,13,20000),(4,10,13,20000),(7,10,12,20000),(2,11,12,20000),(2,11,12,20000),(7,10,12,20000),(4,10,13,20000),(5,11,13,20000),(2,11,12,20000),(2,11,12,20000),(5,11,13,20000),(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(8,9,13,20000),(8,9,13,20000),(7,8,13,20000)],[(3,8,9,20000),(3,8,9,20000),(7,9,13,20000),(7,9,13,20000),(4,9,12,20000),(4,9,12,20000),(3,8,9,20000),(3,8,9,20000),(7,9,13,20000),(4,9,12,20000),(4,9,12,20000),(7,9,13,20000)],[(5,9,12,20000),(5,9,12,20000),(5,9,12,20000),(9,10,13,20000),(9,10,13,20000),(5,9,12,20000),(9,10,13,20000),(9,10,13,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n6_0 : List (Nat × List Nat) := [(129962,[3228,4113,3153,3727,4288,4374,3645,4546,4474,5028,4292,3831,4907,2996,4122,3799,3105,4428,4334,4577,4389,4399,4085,4127,4339,3786,3860,3787,4445,3603,4206,3969]),(134877,[4787,3198,4517,4663,3176,3728,3664,5438,5979,3172,2865,1411,4401,5864,3626,1540,4213,4303,3794,2719,4540,3802,5513,5522,5026,4655,4846,5341,4563,3596,6751,3664]),(145279,[5525,2348,5272,5012,5650,2981,5470,5548,4131,4554,5389,2915,2723,3997,4580,5505,3812,3341,5507,6884,5054,4776,5215,5392,4212,4878,5557,3418,5469,2591,2657,4916]),(150921,[5641,3710,5280,4680,5104,3201,5185,4459,3600,5754,5588,2427,4639,4347,4099,5417,4930,3130,5246,6077,5320,5626,6286,5132,3584,4774,5051,3546,6415,2914,4289,5470]),(131536,[5336,5790,1974,3706,4157,3958,5011,5730,2077,3360,3506,3474,2645,4111,3227,3879,3652,4122,5832,4296,2312,3836,3098,2738,4586,6424,3635,4418,4308,5616,4665,6057]),(140044,[3917,6164,5507,4432,4960,3331,3609,2643,6242,4962,5242,3993,3580,3494,4140,5485,4905,3572,5513,4568,4701,4378,2499,4855,3212,3850,2934,4934,2115,4892,7165,4250]),(143401,[3261,4443,4350,6133,6233,5325,3666,3807,3666,3931,3632,6260,3914,2864,2556,5671,4733,6212,3583,4047,2474,3884,6613,5146,3926,3523,5200,4328,5814,5644,4906,3656]),(133939,[5450,4036,3980,2732,4216,5844,4096,1933,5448,4238,3561,3901,6031,3331,3694,3091,5333,1998,4548,5319,4055,2967,5807,2912,3999,5187,5411,6029,2413,5100,2735,4544]),(127601,[2949,4593,4561,2177,5797,3534,3865,4146,2794,4807,4248,3926,3519,6409,5271,5507,2825,3049,2117,1597,4471,4852,5873,4036,3821,5835,3608,4418,2602,3909,3932,2553]),(135275,[4444,3617,3256,4954,3356,921,5100,3487,3098,4187,6312,6525,4946,5465,5194,2722,4344,5742,4550,5654,3034,4842,4245,4286,4739,1815,5423,5014,2205,4132,4078,3588]),(129267,[6705,3503,2467,5139,3289,5739,3782,2787,3587,4156,3455,5612,4007,4446,4488,4485,4589,4769,3598,2919,5292,4280,3514,5684,790,4182,3622,3397,3779,1972,4339,4894]),(134552,[4622,5474,6261,4551,2168,5557,3676,5461,3174,4194,2786,2725,3221,3403,5641,4845,5377,5013,3789,4424,5270,4680,4729,4177,5998,1830,3017,2880,3037,5147,2390,5035]),(133275,[4287,3097,3270,1396,6563,3284,5063,4141,3450,4271,4477,4643,4237,5761,6062,5779,3108,3604,2292,1559,5996,4434,4486,4785,4515,4376,3261,4703,3882,6086,3337,3070]),(142370,[3202,4527,5952,4980,3353,5193,4752,3679,3434,4353,7137,4538,4968,3826,5106,2354,4936,5466,3129,3886,5377,3813,2203,3000,4603,6905,4977,3546,6166,5527,4139,3343])]
private def n6_1 : List (Nat × List Nat) := [(132610,[3263,4609,4106,4533,4113,4471,4157,4161,4157,4239,4658,4277,4458,3086,3949,3544,2899,3811,4648,3851,4641,4169,4804,4705,3192,4138,3765,4791,4098,4544,3923,4850]),(136896,[4482,3598,4658,4513,4012,4028,3134,4724,5923,2720,3478,2037,3355,4744,4280,1942,4673,5575,3501,3895,4516,5536,4923,6215,5307,4452,3996,7257,4287,2512,5929,2694]),(145981,[5405,2492,6199,4681,4842,3073,4333,4355,3593,5172,5377,2912,2843,4194,3538,6448,4103,2761,6274,5269,5672,5484,5546,4174,4271,4836,6457,4143,5106,2643,3726,6059]),(139051,[2495,3784,5394,3098,3481,5062,5377,5073,3713,3322,6652,4193,4471,3559,5586,3069,6922,5468,3157,5441,4565,3354,2934,3052,2315,4665,4315,3734,6134,5409,5405,3852]),(130678,[5998,4903,1691,3908,4239,4919,3160,4348,2168,3104,4485,2859,2794,4401,3011,4798,3966,5407,6210,4344,2320,4527,2237,3368,4099,5148,3765,5216,5134,6231,3690,4230]),(144147,[4898,6612,4857,3863,5520,3217,4680,3859,6911,5776,5566,3381,4942,3304,2757,5892,3763,5433,3541,5462,4870,4857,1969,4860,4462,3269,4379,3755,2300,4911,6002,4279]),(133529,[3657,4101,4743,6339,6710,3775,2642,2962,4378,3208,3834,6616,2080,3782,2628,4847,4648,5315,1685,4289,2783,3080,6294,3751,4881,4253,3823,3136,5156,5190,4379,4564]),(141583,[2695,6306,5952,3901,4619,4652,5999,4503,4818,1962,1428,6338,5426,6884,3613,5327,3946,3466,5562,4120,5381,4293,3174,3025,4614,2802,3995,4520,5240,3552,3969,5501]),(130990,[4470,3682,3386,1446,5776,2936,3495,4780,2600,4788,4105,4052,5063,5538,6073,5762,2737,4225,2379,1414,6174,4717,4956,3999,4566,4737,3805,4455,4059,5310,3118,2387]),(133129,[3576,4484,2803,5254,2434,701,5442,4192,3093,5199,3719,5589,4058,4219,5288,3439,5505,6111,4767,4592,4455,4609,4644,3418,4029,3167,6283,5212,1758,4622,2996,3471]),(130489,[5800,2990,2132,4475,2556,6268,4681,2780,4768,4976,4468,5808,3163,5161,4565,4489,5083,5061,3478,2884,4631,3681,3101,5506,2308,4528,2747,3284,4281,1147,4304,5385]),(136806,[4037,2859,3166,5789,4278,1661,5037,3485,2969,4439,5112,6107,6089,5191,6577,2433,3674,4993,5617,5228,1872,4464,4572,4798,5100,2724,5739,3417,2125,4230,4694,4330]),(137901,[4789,5760,1570,4410,4099,4541,4185,5619,2583,4241,3456,2470,3528,4927,4880,5088,3671,3963,5742,5104,1204,4430,3105,3700,4940,6955,3216,4684,5530,5595,4068,5848])]
private def n6_2 : List (Nat × List Nat) := [(132137,[3649,4006,4163,3800,3866,4460,3175,4237,4508,4407,5163,4450,4510,3899,3447,4413,3209,3937,4356,4013,4102,5182,4414,3194,4294,3342,4439,4492,4525,3614,4153,4718]),(125724,[4064,3031,3552,5637,2721,2776,4284,3449,5975,2237,4018,1013,4418,5107,2689,2776,3751,5144,3456,3121,4451,3558,3934,5826,4995,3609,3655,5032,5038,3969,5329,3109]),(138151,[5501,4072,4117,2091,4450,5783,3312,2972,5947,3409,3731,4155,6092,4489,3681,2793,5335,2592,5257,5838,4097,3887,6396,3648,3520,6025,5879,3948,3251,5955,2978,2950]),(132516,[1895,4627,4867,4074,4068,5005,5762,4399,3612,3794,5793,3307,5041,2859,5236,3125,5448,5651,2176,5078,5441,3289,1876,1751,3501,5867,5139,3635,5101,3513,4199,3387]),(127821,[5394,5383,1663,4147,4264,3769,3247,4064,2150,3481,3875,2713,2656,4829,5015,4056,4017,3752,4902,5180,1688,4228,2699,2387,4255,5634,2914,4123,5350,5279,5280,5427]),(142167,[4182,5074,5265,4120,6722,4063,4702,4394,6449,6387,4270,4048,4276,4850,2633,4378,3916,5189,5780,4943,4646,4137,1722,4246,3191,3426,3585,3519,1938,5505,6514,4097]),(131118,[4808,4008,5790,3807,2155,6307,5260,3666,2018,5810,3129,3035,3997,2756,4820,3476,3613,2972,2934,4968,4422,4216,4450,5696,5158,1597,2604,3803,4134,6209,4407,5093]),(146093,[3923,8486,5905,4684,3982,4272,4804,4548,4893,2773,1301,4297,5995,5583,5563,5204,4182,5304,4584,3607,5070,5360,3976,3892,4362,3142,5384,3718,5202,3780,2426,5891]),(131438,[2963,3092,3655,2371,6259,2043,3610,3718,3586,4546,3461,4569,3971,5063,5350,4963,5045,3100,2930,2258,6587,6014,4014,4084,4587,5525,2982,4210,4384,5419,3335,3744]),(135627,[4450,3786,3547,4762,3451,944,5370,4445,1991,4472,5495,6653,5544,5789,5418,2622,5056,5123,5002,4754,2455,4175,5290,3769,4891,3039,5046,4717,1666,3547,4510,3848]),(131797,[5383,3550,2470,3701,1956,5999,4856,3210,4712,5024,3977,6035,2764,4405,4548,5395,4586,5496,4935,2870,4696,3338,3712,6124,1826,4468,3667,3843,3930,1475,3895,4951]),(146220,[4721,5731,4825,5472,5150,4520,4031,3944,6628,5520,5890,4475,4062,3588,4792,6068,2863,4338,5456,5274,5866,2581,3085,4614,4702,3938,2798,5103,1460,4972,6339,3414])]
private def n6_3 : List (Nat × List Nat) := [(131366,[3773,4022,3739,3751,4518,4411,3857,4691,4689,4792,4001,4343,4184,3219,4200,3444,3074,4241,4638,4331,3972,5473,4195,3644,4159,4062,4020,4425,4705,3564,3857,3372]),(139261,[2764,4634,4092,5257,5934,4494,3247,3539,3035,4269,3303,6153,3418,2318,2534,4874,3611,5704,2381,4517,3920,3063,6064,4938,4478,3439,6468,5134,5515,5851,5073,5240]),(134749,[5177,4967,3258,3497,4297,5232,3482,2146,5887,4216,3517,4034,5236,4400,3963,3126,6356,3112,4418,5982,3849,3289,6513,3221,3733,5395,4326,4838,2545,4746,2136,3855]),(138299,[3135,3820,6278,4175,4005,5888,5419,3672,3838,3924,6444,4139,3972,4102,5593,2838,5730,6026,4157,3880,4754,3235,2495,2361,3638,5793,5501,3118,5301,4336,3797,2935]),(129253,[4644,6041,3395,3174,3898,3701,3902,5986,1712,2196,4052,2675,2662,4855,4376,4329,2945,4056,4690,5523,1874,4095,3379,3486,3547,6060,4438,4434,3785,5377,4578,5388]),(130764,[5582,4003,2948,4263,1927,4490,3480,4095,3699,3831,2051,5553,3685,3458,5181,4806,4937,6408,3832,3374,5458,4879,3615,5534,2596,4910,5104,2780,2873,1889,4197,5326]),(134896,[5085,3692,5562,4829,1504,7165,3839,5048,2479,5612,3982,3371,3627,3595,4389,3883,5469,3815,3765,4406,4729,4729,4607,3635,6093,1566,1080,4139,4136,6007,4394,4664]),(142693,[3980,6945,6055,4174,4451,4623,5393,4566,4633,3787,1340,5342,6187,7141,4306,4264,3236,3784,5600,3963,4976,3422,3674,2669,4212,3161,4035,4569,5787,3304,3905,5209]),(136570,[3408,3971,4072,1617,4610,2032,4251,4821,4838,4100,5837,5369,4098,5718,4892,5559,3637,3830,2826,2041,5456,4734,5156,5322,4763,5278,2673,3958,4887,6128,2521,4167]),(126993,[3741,3808,5167,4590,3474,6758,4658,5353,2696,5610,3221,2801,3272,4062,4639,3810,5013,2162,3537,4014,4250,3632,4325,5142,5421,1014,3382,2534,2838,4927,3397,3745]),(140417,[2624,4081,4000,5833,5840,5002,5201,3243,4064,3651,2805,6670,2867,3061,2518,5415,4591,4373,2270,4837,2756,4276,6161,5015,5941,4799,4764,3227,5525,4920,6411,3676])]
private def n6_4 : List (Nat × List Nat) := [(128447,[3765,3731,4403,3847,4457,3631,3922,4330,4828,4573,4160,4557,4811,3317,4211,4086,3322,3797,5004,3673,3479,3298,4075,4052,3815,3629,3252,3655,4662,3957,4094,4054]),(133850,[5032,3558,4209,4172,2893,3315,4074,4155,6228,2620,3777,1099,3997,4699,4431,3302,3939,6334,3553,2848,4058,3922,5616,4981,5484,3543,4811,5310,5194,3687,5758,3251]),(148376,[5624,2797,4968,5307,5040,3690,5413,4943,3852,6772,4074,2434,3805,4098,4472,5970,4246,3395,5477,5933,5680,5062,5516,4206,3550,4333,5283,4137,6702,3105,3555,4937]),(147603,[5522,3709,6353,5776,4561,2519,5539,4778,2911,6878,4622,2772,4471,4403,3706,5880,4377,4013,4617,5623,4948,3949,6087,4563,3820,5634,4193,4904,5802,2426,3328,4919]),(134948,[4767,3049,3854,3539,4217,5920,3508,3910,5447,3843,3617,3582,7409,4246,3252,4914,5178,3173,3718,5031,3049,3507,5528,3143,3664,5256,5980,4786,1350,5409,2719,4383]),(135633,[1558,3415,5165,3677,2725,5738,5886,5132,5338,3855,5863,4666,3640,4076,4948,2880,4469,6019,2458,5499,4390,3707,2334,3897,2406,6265,4433,3937,5031,4628,3298,4300]),(130811,[4740,5528,1977,3564,4759,4514,3347,5778,2556,3455,3626,2410,2814,4626,4954,4657,4381,4464,5492,4775,1165,4154,2032,3939,4475,5949,3864,4541,4443,4757,3805,5270]),(146492,[5379,6444,5087,3939,5362,3405,4976,3553,7022,5696,5264,4448,3710,3277,3712,5484,4824,4200,4631,4307,4120,5546,1961,4463,4988,4590,4584,4177,2278,4204,6814,4047]),(145045,[2996,7142,4297,5496,4099,4704,5145,4650,5714,2650,2970,4788,6687,6610,4183,5150,3206,3833,4186,5018,5632,5177,3604,3547,5189,2968,3598,4249,5674,3273,3275,5335]),(132496,[3515,3634,2539,6098,3550,1194,4946,3346,3304,4790,4907,5983,3408,5346,5974,2476,5023,4293,5642,4286,4020,4724,4385,2752,4316,2472,5544,6013,2644,4122,3825,3425])]
private def n6_5 : List (Nat × List Nat) := [(130331,[4125,4140,4261,3878,4090,3996,3763,4850,4624,4707,3929,4890,4533,2868,4289,3479,3016,4092,4911,4254,4046,3753,4044,4196,4271,3865,3427,4495,4590,3527,3657,3765]),(132860,[4281,3871,3777,4328,3453,3328,4615,4343,5699,2490,3344,1118,3602,4725,4077,2636,4252,5747,4247,2637,5165,3007,5591,5513,5799,4399,4459,5157,4323,3353,5621,3903]),(147306,[6034,2244,5459,4481,5611,2549,5835,4938,3874,4712,4953,3425,2592,3787,4024,5096,5043,3564,5996,6352,6083,4912,5585,4410,3765,4878,4672,4109,6101,3601,3248,5373]),(143151,[3246,4404,4074,6538,4792,4494,3192,4352,4750,4118,3691,6848,2710,2987,3367,5517,3758,4531,2197,4396,3419,3419,6634,4467,3731,4576,5200,4722,6195,6155,5931,4740]),(128349,[5359,3813,4311,4093,4580,5615,3740,4146,5809,4401,2125,3309,5214,4168,3774,3722,6302,1393,2767,5248,2255,2847,4957,3877,3239,5299,5456,4579,2050,4753,2160,2988]),(138377,[2701,3501,6779,4169,3127,5814,6280,4549,3999,3477,5551,4472,4434,3031,5669,4011,5403,5518,3252,4038,4151,2653,1939,2947,3838,6510,4927,4073,5114,4713,3945,3792]),(134607,[5604,4972,2508,3387,4630,4666,3077,5051,2424,3757,4161,2874,3211,5542,4681,4951,2953,4778,4694,5274,1817,4564,2514,3062,5066,5808,3062,5284,4891,5379,4408,5557]),(134683,[3204,4192,5468,4278,1769,6386,4114,4879,1840,5249,4453,3328,3951,3700,4441,4493,5495,2773,3899,4318,4543,5078,5187,5511,6210,1846,2645,3720,3513,5184,4283,4733]),(135071,[5852,3678,2449,4077,2981,6115,3636,2774,4450,4209,4241,6337,3415,5138,5453,4080,4323,4837,4005,3435,4810,5482,3732,6269,2549,4997,4060,2335,3865,1461,4682,5344])]
private def n6_6 : List (Nat × List Nat) := [(129690,[3992,4225,4772,3694,4283,3875,3074,4364,4607,3933,4374,4698,4179,2915,4387,3771,3405,3979,4896,4358,3954,4308,4026,4226,4367,3798,3580,4272,4733,3083,3700,3862]),(129679,[4214,1965,3932,4288,3607,3832,3503,4106,4744,1766,3237,964,4984,5094,3696,2882,3777,5506,4062,3305,5203,3602,4766,5156,4740,3419,5062,5123,4703,3544,7091,3806]),(146373,[5571,5755,4477,4918,5424,3814,4010,4165,6305,6496,4701,4348,4225,3336,3766,5627,4698,3762,5225,4433,5368,3449,1586,5175,4891,3925,4193,4482,2908,5262,7073,3005]),(141896,[3407,4018,4902,4961,5728,4329,3947,3755,4081,4771,3293,6848,3342,2390,2668,5510,4203,5526,3476,2922,2642,2345,6867,3683,5565,5087,5500,4138,4965,5299,5707,6021]),(136064,[5996,3271,4433,3008,4893,5406,4754,3511,6125,3239,3539,4022,6504,4013,3948,4199,5928,2806,3046,6278,2779,3147,5748,3450,4208,5293,3305,5303,2469,4524,2750,4169]),(137902,[2599,4005,6234,4572,3532,5315,5262,3844,3924,4721,5645,3950,4802,4068,5678,1504,4145,5766,2960,5154,4628,3185,2343,3955,2793,6492,4924,3548,5493,5245,3785,3831]),(134823,[5374,3686,1909,4421,2774,6212,3998,3669,3289,4001,4648,6271,4424,4636,3071,5193,4347,5369,4091,3551,5491,4725,3776,6158,3673,5475,3989,2826,3177,1516,4111,4972]),(128316,[4217,4089,5778,4685,2420,6604,5818,4927,2801,4814,4433,3361,2556,3319,3115,3711,4440,2850,4238,3108,3599,5841,4125,4470,4865,1486,3299,3670,2293,5444,3595,4345])]
private def n6_7 : List (Nat × List Nat) := [(131764,[4689,4124,4080,3688,3509,3598,4051,4831,5344,4816,3848,4576,4375,3166,4376,4052,3229,4011,3887,3695,3573,4818,4337,3882,3772,4109,4583,3607,4890,4031,4240,3977]),(126148,[4606,5627,2495,3691,3336,3631,3176,3879,2675,3349,4487,2304,2915,3965,4146,6441,4594,4619,5076,3756,1139,3595,2114,3137,4273,5662,3185,4981,4615,4977,4171,5531]),(147190,[4957,5878,5007,4337,6080,4617,4965,4649,6582,5243,5612,4712,3541,3681,5566,5468,3221,4121,5107,4720,4707,4128,2901,3992,4548,4487,2532,5334,1127,3956,7736,3678]),(145693,[3527,3549,4801,6116,6712,4495,3626,3604,3642,3508,3929,6644,4725,3227,4766,4784,4161,5547,3808,3671,2026,3631,6059,5395,5509,4121,5297,3163,4763,5395,5147,6345]),(137769,[4334,3142,2902,2833,3720,6140,3386,3081,6693,4790,4006,4062,5529,4654,4199,4174,5926,2600,4745,6323,3564,2586,5356,4190,4494,4631,5975,4889,2908,5216,2397,4324]),(134661,[3972,4043,1937,6230,3219,1305,5249,4688,2812,4123,4884,6035,4557,4480,5100,3287,5690,4711,5279,4483,4358,4845,4100,2694,4921,2705,5532,5481,2971,4152,3891,2927]),(140551,[2818,7805,4859,5097,4546,4533,5215,3289,5638,2326,2530,4496,5992,6333,4333,4973,3025,3489,4041,4942,5460,5620,3588,3491,4445,2402,4010,4633,5872,2937,2785,5028])]
private def n6_8 : List (Nat × List Nat) := [(134096,[3831,3987,4509,4145,4778,4221,3568,4736,4955,4566,4262,4511,4533,3703,4633,4063,4584,4232,4549,3821,2986,5187,3939,4696,4309,3498,4027,3548,4914,3887,3294,3624]),(138800,[3647,3196,2543,5723,3758,4013,4083,4635,6003,3428,4023,1083,4711,6685,3607,2340,3957,5609,4389,3548,4617,4015,4493,6356,6072,4726,3692,5654,5245,3735,4972,4242]),(145891,[4816,3105,5536,5204,4637,3609,4922,4532,4221,4822,5692,2473,2426,4679,4238,5951,4056,2735,6601,5850,6145,5009,6210,4426,3717,4690,6097,3241,5481,2512,3339,4919]),(144130,[4914,2353,5023,4596,5177,3486,6343,4231,3735,4668,5490,2875,3270,3039,3537,6636,3726,3907,6227,6529,5526,5408,5863,3689,3787,4458,4948,4391,5732,2700,3552,4314]),(138663,[3737,5012,5931,5242,4057,5656,5262,3477,4180,4704,7050,4005,4497,3973,4679,1450,4905,5513,3278,3490,5224,3029,2557,2619,3901,6609,4245,3805,5404,4612,3162,3398]),(129342,[5009,4100,3746,1422,5930,2331,4435,4587,3013,4596,4217,4311,4320,5978,4883,4398,2907,4201,2242,2131,5729,4218,5959,4275,4431,4937,2390,2891,3813,5691,3493,2758])]
private def n6_9 : List (Nat × List Nat) := [(135223,[3513,4538,4104,4460,4255,3556,3689,4678,4333,4453,4717,4248,4280,3812,4284,4509,5129,3465,5438,3864,4389,3647,3932,5128,3665,3887,4215,3360,4920,4751,4293,3711]),(132691,[3643,3173,3621,4992,2553,3232,5009,3900,5321,2334,2991,2463,3540,5524,2349,4358,4539,4366,3501,3568,4035,4606,4948,5551,6689,5028,4317,4621,5358,3247,6903,2411]),(137819,[5007,2275,5424,5334,5845,2887,6160,4032,3821,4299,4568,2183,4530,2753,3852,5902,3044,3155,4376,6335,4732,6108,5787,4749,3648,4698,4333,2786,4635,2648,2984,4929]),(138223,[5531,4717,3360,1772,3734,5564,3938,2360,5878,3867,4145,3830,5099,4322,3918,2687,5979,2159,5101,5888,4458,3201,7031,3279,3362,5443,6360,5368,3399,5223,3479,3771]),(137999,[3989,5576,6208,4085,4928,4650,3904,4596,4681,2830,1241,5736,5691,6983,3317,3883,3051,3391,5298,4774,5950,3691,2512,2712,3958,2403,4857,4082,5236,3734,4477,5575])]
private def n6_10 : List (Nat × List Nat) := [(130075,[3907,4109,3993,4222,3545,3573,3354,4961,4540,4358,5020,4815,5154,3438,3565,4535,3679,3047,4223,3988,3845,4059,3642,3894,4215,3833,4263,3651,4391,3894,4253,4109]),(130645,[4457,2326,3876,5989,2905,3934,4117,4478,5071,1676,3577,1552,4557,4539,3335,2524,3299,4519,3255,3129,5143,3900,4433,5612,5745,4194,4876,6311,4390,3561,6022,3343]),(137693,[3525,4651,4629,6437,6746,4638,2672,3226,4009,2838,4874,5902,2586,3448,2823,4669,4177,5240,3131,2967,3233,3441,6758,3500,4036,3378,4736,4314,5222,5483,4954,5450]),(133753,[3882,4092,5585,3489,1974,6575,3865,5578,2475,6035,3743,3210,3353,3886,4566,3419,4806,4193,3586,4686,4204,5461,5848,4026,4651,1176,2628,3412,4293,5856,4552,4648])]
private def n6_11 : List (Nat × List Nat) := [(133053,[4268,4456,4084,3945,4583,4283,4131,5482,4266,4682,3599,4706,4293,3188,4840,3682,3672,3209,4915,3569,3865,3733,3931,4518,4254,4000,4512,4190,4888,3586,4063,3660]),(149241,[4962,6225,5421,4512,6298,4323,3371,3342,6157,5763,4879,3989,4085,3085,4757,4368,4876,4919,4552,4962,4832,6478,2729,5679,3795,4142,3969,6146,2416,4307,6832,3070]),(131062,[5739,3900,2510,4613,3059,5857,2699,4039,3740,3238,4403,5659,3902,4820,3184,5021,5280,6114,5476,2527,5244,5029,3506,5506,1393,4694,4171,2395,3609,2512,3565,3658])]
private def n6_12 : List (Nat × List Nat) := [(130210,[4118,3632,5027,3455,3777,3780,3174,4784,4648,4101,3642,5544,3887,3989,3798,3644,3798,3713,4171,4450,3780,4739,3656,3796,4313,4451,3840,4003,4569,4083,4092,3756]),(139613,[2918,3929,7396,4822,3765,4262,5989,4688,3017,5848,5278,3805,5568,4787,4761,3595,5255,6458,2579,4020,3842,2279,2992,3009,3103,6640,4322,4489,5065,3225,3992,3915])]
private def n6_13 : List (Nat × List Nat) := [(133880,[3828,3904,3875,3337,4618,4096,3611,4750,3955,4166,4697,4751,5007,3251,3949,4229,4672,3975,4017,4041,4151,4021,3515,5007,4993,3726,3899,5300,4533,3534,3901,4571])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 32 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4243 576097568 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4243 576097568 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4243 576097568 cN6 5 9 = true := by decide
private def cP7 : List Nat := [1,2,3,4,5,6,7,9,10,11,12,13,15,16]
private def cSh7 : List (List Nat) := [[11,0,1,1,6,2,3,5,11,7,8,9,8,7],[0,11,0,1,5,6,2,4,10,11,7,8,9,8],[1,0,11,0,4,5,6,3,9,10,11,7,10,9],[1,1,0,11,3,4,5,2,8,9,10,11,11,10],[6,5,4,3,11,0,1,0,2,3,4,5,7,8],[2,6,5,4,0,11,0,1,6,2,3,4,11,7],[3,2,6,5,1,0,11,1,5,6,2,3,10,11],[5,4,3,2,0,1,1,11,3,4,5,6,8,9],[11,10,9,8,2,6,5,3,11,0,1,1,2,3],[7,11,10,9,3,2,6,4,0,11,0,1,6,2],[8,7,11,10,4,3,2,5,1,0,11,0,5,6],[9,8,7,11,5,4,3,6,1,1,0,11,4,5],[8,9,10,11,7,11,10,8,2,6,5,4,11,0],[7,8,9,10,8,7,11,9,3,2,6,5,0,11]]
private def cU7 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(5,9,13,20000),(6,8,13,20000),(6,8,13,20000),(7,11,13,20000),(7,11,13,20000),(4,10,13,20000),(4,10,13,20000),(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(2,11,13,20000),(2,11,13,20000),(5,9,13,20000),(4,10,13,20000),(3,8,12,20000),(3,8,12,20000),(4,10,13,20000),(7,11,13,20000),(2,11,13,20000),(2,11,13,20000),(7,11,13,20000),(6,8,13,20000),(3,8,12,20000),(3,8,12,20000),(6,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,8,12,20000),(6,8,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(3,8,13,20000),(3,8,13,20000),(7,11,12,20000),(3,9,12,20000),(3,9,12,20000),(3,8,10,20000),(3,8,10,20000),(6,8,12,20000),(3,8,13,20000),(3,8,13,20000),(6,8,12,20000),(3,9,12,20000),(3,9,12,20000)],[(7,8,13,20000),(7,8,13,20000),(4,11,12,20000),(4,11,12,20000),(6,9,12,20000),(6,9,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,13,20000),(7,8,13,20000),(6,9,12,20000),(6,9,12,20000)],[(5,7,9,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(7,8,12,20000),(5,7,9,20000),(4,8,13,20000),(4,8,13,20000),(5,7,9,20000),(5,11,12,20000),(5,11,12,20000),(5,7,9,20000),(6,10,12,20000),(6,10,12,20000),(7,8,12,20000),(4,8,13,20000),(7,8,12,20000),(4,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : List (Nat × List Nat) := [(66803,[2287,2841,2502,2734,2866,2375,1971,2041,2053,2662,2791,2647,3061,2078,1780,2189,3044,2537,2654,2687,2425,2477,2724,3110,2962,3305]),(69360,[3103,3381,1943,3181,1537,3175,1759,1968,3265,3437,2481,4174,3317,3275,3311,1559,1597,1164,2084,2924,2933,3334,3221,3334,2819,1084]),(62294,[1988,1263,1795,3035,3799,2418,2349,3988,1863,1044,3797,2916,2489,3096,1992,2426,1903,763,3156,1321,3706,1831,2759,2118,2116,2363]),(63365,[1630,981,2899,2982,3123,2914,2468,2536,2673,785,3831,3113,2962,3387,2614,1743,2054,2307,3210,1319,3988,668,2151,2869,2074,2084]),(69477,[1759,2621,2739,1962,3451,3489,1454,4086,2432,2925,2132,3557,2704,3179,3037,4068,2962,3780,1598,2021,680,2986,2581,3641,1069,2564]),(60178,[2842,1073,2867,2426,2646,1726,2409,3675,3064,2132,138,2807,2676,2254,1063,1253,3279,2951,1376,3205,2993,3157,1597,1919,2709,1941]),(58570,[3544,2032,1819,4011,1838,2481,2608,1775,1647,2531,3258,1151,1709,1299,2470,2147,2525,3947,1648,1175,1327,2329,3645,2174,2763,717]),(69955,[1762,2412,1989,1489,637,4373,3554,3408,3164,2227,2986,1629,2950,2952,1107,3503,1968,3503,3431,3379,2901,2843,2249,3235,3516,2788]),(65095,[2739,2753,4186,1886,3710,3699,1007,1014,2951,1751,984,1243,2577,2101,3485,3187,658,3062,3010,2692,3259,2413,3035,1584,2975,3134]),(66266,[2446,4257,2511,2261,2538,876,2579,2056,4045,380,3203,2852,1223,3466,2516,3878,3270,2005,992,3314,1979,2716,2624,2249,3201,2829]),(56116,[2101,2980,2577,2247,1041,1313,2723,1352,2750,3679,1763,2210,2800,2417,1750,3509,2453,568,3512,849,1976,2292,1524,1910,1587,2233]),(70548,[1663,1771,3856,2783,1850,1069,3149,3406,2035,3949,4160,3035,2318,2852,4469,1407,1576,2856,3012,2804,2143,3180,2016,1656,3568,3965]),(59158,[2172,2461,2792,1964,1734,460,3157,1912,2803,3755,1196,2413,3043,2183,1851,3624,1611,2321,3880,1855,1932,1290,2451,2957,1076,2265]),(69320,[2544,4303,2806,3365,3022,1821,3761,2969,4680,806,3039,1756,2431,2143,3130,3138,3556,1656,1266,2921,1510,1855,2557,2413,2864,3008])]
private def n7_1 : List (Nat × List Nat) := [(67591,[2305,3216,2618,2456,3600,2590,2660,2136,2099,2992,2769,2793,2738,2451,1670,2379,2540,2637,2451,2726,2227,2406,2448,2840,3114,2730]),(68999,[2789,3009,1746,2328,1857,2757,1760,2067,3927,3455,2201,3749,3303,2490,3541,1519,1810,1345,2669,3043,3295,2789,3249,3923,3288,1090]),(63078,[1477,1093,3198,2608,3203,2636,2650,3494,1828,1449,3921,2972,2803,3910,2246,2018,1924,1031,2592,1411,3251,1305,3312,2307,2142,2297]),(70298,[1509,2395,1802,2007,1331,3696,3431,2782,3506,1845,3269,1223,2970,3197,1518,3281,2235,3378,3793,3090,2628,3990,2354,2854,3393,2821]),(68316,[1964,2357,2110,1965,3007,3487,1163,3740,2619,2766,2103,3413,2400,2679,3147,3811,3434,3509,1898,1210,1416,3326,2600,3817,1467,2908]),(61492,[2785,1359,3478,2379,2723,1956,1901,2987,3570,2290,1778,2433,3172,2511,1254,1534,3355,3164,996,2980,3103,3483,892,1599,2422,1388]),(62608,[2936,942,1686,2060,2364,3538,3218,1020,2131,2864,3225,2166,2157,2390,3108,2817,2812,1721,1029,3987,2274,2238,1711,3046,1241,3927]),(68151,[1065,3345,2509,3064,2222,2592,2011,2436,1472,3108,2458,2189,1446,3283,3384,2206,4588,3102,3862,3987,3658,1833,2872,1756,1745,1958]),(64889,[2941,2629,2960,1976,3659,3954,1259,1903,2884,1924,999,1980,1692,1987,3400,2895,1632,2015,3275,1958,3576,2710,2609,869,3558,3645]),(67456,[2689,3847,2890,2555,2544,1488,3648,2798,4576,1437,2538,3160,1382,2915,2756,3102,2479,2540,1475,3095,1760,1582,3423,1554,2534,2689]),(56550,[2625,2845,2249,2293,1722,781,2949,2276,2203,3748,1059,1759,2289,2878,1864,3467,2203,654,3660,1452,1343,2344,1452,2471,1680,2284]),(71154,[2685,2432,3617,4249,1975,1468,2332,3936,2279,3488,3576,2002,2358,2282,3880,1784,1562,3226,2706,2639,2417,2530,1342,3080,3370,3939]),(58539,[2690,2648,2354,2099,1578,965,2221,1155,3194,3384,2384,2433,3726,2140,1805,3300,2425,1735,4248,1148,1707,1614,1718,1679,1270,2919])]
private def n7_2 : List (Nat × List Nat) := [(67354,[2439,3172,2876,2631,3223,2858,2090,2093,2544,2908,3096,2951,2837,2783,1636,2376,2263,2883,2485,2760,2210,2048,2288,2453,2699,2752]),(68113,[2359,2944,1514,3212,1969,2279,1823,1936,2967,2969,1716,3313,3710,2821,3439,1409,1461,1805,2607,3633,2632,3013,3861,4207,2978,1536]),(64147,[3437,1037,2170,2334,1908,3861,3622,812,1748,3288,2852,2297,2264,2632,2777,2427,2979,1626,1005,3883,2830,2213,2162,2856,1306,3821]),(69349,[1387,1807,1785,2217,1148,4086,3875,2749,3386,1838,3223,1780,3044,3269,1563,3284,2382,2865,3937,2976,1963,3771,1857,2475,4008,2674]),(70177,[1928,2713,2727,2681,2349,4009,1776,3302,1889,2316,1588,4228,2958,3238,3421,3509,4170,2974,1945,691,1622,3300,2504,2978,2046,3315]),(56437,[2682,1892,2425,3447,1822,3068,2476,1282,1599,2520,3023,1179,1182,1267,2593,1656,2828,3007,1974,927,1200,1653,3268,2330,4223,914]),(72145,[3125,1875,3352,3779,1761,900,2594,3500,2404,3960,3369,3136,1198,1525,3156,1788,1810,3540,3134,2759,2591,3331,2416,2957,3507,4678]),(67332,[869,3083,2743,1536,2523,2619,2410,2828,2462,3091,3173,2048,1826,2440,3731,1215,4076,3484,3952,3830,2741,2352,3697,1379,848,2376]),(65880,[2831,2980,2924,2140,3979,2958,1731,1350,2693,1829,1424,693,2352,3213,3737,2775,883,3181,2750,1736,3450,3895,2766,2053,2149,3408]),(68619,[2595,3726,2246,2368,2616,1077,3132,2321,4942,1213,2678,2412,1604,3211,2973,3969,3517,2227,1071,2773,2784,1296,3025,2197,3604,3042]),(71831,[2898,3253,1911,2541,3003,2100,2112,3215,1611,3480,2476,1694,2577,3347,3131,2302,5072,3330,4158,3721,3046,2056,3617,1521,1825,1834]),(68802,[2721,2241,4770,3148,1571,742,2521,3594,1138,2989,3485,2782,1996,2722,3834,2395,1182,2909,2566,3213,2230,3121,1711,2833,3115,3273])]
private def n7_3 : List (Nat × List Nat) := [(67968,[2675,2724,2521,2712,3201,2812,1959,2386,2433,3372,2960,2869,2887,2388,1679,2868,2514,2753,2424,2940,2561,1982,2370,2318,3076,2584]),(54120,[2488,2196,2061,2216,1704,2339,2199,1825,1415,2208,3341,1891,857,597,1855,1879,2641,3093,1686,1341,1280,2533,3881,2342,3036,1216]),(65856,[4197,1311,2069,1961,2346,3811,3901,1154,1940,2901,3036,2723,2437,2700,3024,2021,2910,1963,1376,3917,2015,2310,2166,2916,826,3925]),(69145,[1558,2973,1929,1840,675,4180,3578,3127,3163,1700,2689,2261,2772,2713,784,3146,1703,3746,3671,3182,2759,3555,2685,2773,2898,3085]),(60621,[2715,1012,3662,2340,2738,1954,2639,3363,3577,2300,601,2475,3387,2731,1212,1050,3374,2930,1111,3126,2130,3646,1320,1404,2252,1572]),(56613,[2970,2362,1902,1916,1635,806,2680,1999,3255,3843,1097,1915,2449,2888,1715,3966,1815,1319,4104,1121,1747,1661,1515,2093,1518,2322]),(69666,[2631,2096,3192,3690,1915,910,2028,3451,2633,3706,3793,2058,1417,2066,3590,1722,1511,3316,2704,2291,2863,3222,1324,3845,3203,4489]),(66462,[1261,3403,2010,2388,1900,2475,1967,2985,1642,3373,2073,1656,1766,3364,3638,1505,4790,2640,3548,3625,3651,1687,2800,1546,2466,2303]),(68137,[3517,2823,4515,1813,4014,3797,1572,2006,2665,1871,1135,1009,1913,3303,3659,2950,992,2605,3038,2471,2525,2799,3049,2120,3130,2846]),(67912,[2861,2759,4571,1661,3209,3610,1695,1819,2416,1823,1632,1355,3059,1028,3810,3616,1676,2311,3126,2446,3761,3290,3101,1431,2767,3079]),(67002,[1617,3183,1626,3455,2781,2123,2293,2474,1220,2924,2213,2200,1452,3103,3189,2160,4500,3414,3837,3719,3778,2636,2293,1830,1223,1759])]
private def n7_4 : List (Nat × List Nat) := [(68335,[2616,2808,2421,2317,3911,2620,2949,2233,2243,2804,2751,2711,2527,2650,2288,2443,2800,2400,2609,2464,2472,2558,2102,2706,3484,2448]),(69598,[3101,3138,1900,2563,2096,3144,1916,2798,3430,3164,2482,3357,3839,1961,3850,1941,1832,983,2773,3321,2682,3357,3351,3000,2929,690]),(62279,[1925,772,2760,2926,3198,2185,1987,3565,1776,713,3493,3223,2128,3060,1794,2274,2137,1115,3304,2315,3352,1716,3211,3175,1874,2301]),(67516,[2606,2853,998,3268,2434,3036,1913,3397,3632,3376,2087,3408,3052,1671,3902,2095,1297,945,2679,3524,2329,2858,3148,2790,3095,1123]),(57513,[2209,1563,2097,2385,2282,1650,2138,3268,2771,1522,1316,3078,3341,1757,1561,1686,3173,2949,1016,2812,3249,3345,621,970,2619,2135]),(58984,[4197,2354,2679,2621,1451,2935,3277,2277,1330,2341,3031,2342,902,1361,2246,1947,2458,3461,2257,1195,1295,2302,3246,1914,2782,783]),(65482,[3150,1798,2005,2890,2571,3171,3435,1350,2268,2361,3023,1571,2901,1612,3206,2633,3147,2035,1474,4039,2048,1903,2058,3668,1122,4043]),(73406,[2448,2568,1600,2925,1423,3723,3076,3185,3073,2045,3179,1425,3711,3230,960,3591,2870,3319,4107,3461,2328,3642,2968,2152,3498,2899]),(69606,[2691,3624,2571,3047,2466,1254,3168,2275,4571,1384,2843,3216,1444,3148,2925,4175,2558,2751,1160,2957,2460,1495,3281,2235,3028,2879]),(57638,[2613,2998,2567,1900,1579,1331,2781,1600,3216,3890,1850,1540,2701,2658,1843,3676,2187,944,3650,861,2072,1791,968,2673,1589,2160])]
private def n7_5 : List (Nat × List Nat) := [(68596,[2458,3125,2794,2335,3675,2346,3085,2079,2061,2629,2675,2922,2820,2163,2181,2443,2856,2565,2836,2446,2555,2840,2228,2972,2992,2515]),(69210,[3151,2801,1313,2901,2036,2943,1890,2461,3347,3416,2075,3927,3360,1835,3739,1455,1687,1292,2819,3103,3041,3322,3587,3096,3232,1381]),(65687,[2935,1135,2839,3165,3431,2121,2483,3723,2649,969,3723,2238,2274,2928,1953,2353,2536,934,3421,1599,3566,2416,3370,3237,1464,2225]),(71826,[2405,2721,2408,2014,2732,4236,1739,3647,3173,3321,2248,3522,2284,2703,2913,3794,3955,3344,1420,528,2458,2692,2890,3572,2010,3097]),(61082,[2411,1598,3169,3260,2836,1948,2848,3530,3668,2051,1202,2160,3855,1856,1826,1052,3246,3030,1175,2546,2235,2788,1271,1224,2209,2088]),(58248,[3461,2051,1937,2385,2082,2208,2195,1815,1040,2340,3327,1547,1955,2097,2233,2299,2464,3855,1628,1678,1329,2113,3710,2231,3347,921]),(64921,[2913,1385,2855,2492,1722,3433,3246,806,1474,2420,2490,2396,3037,1749,2962,3232,2757,1850,1269,4278,2806,2324,2581,3296,1372,3776]),(65947,[3008,2958,3918,2870,3787,3831,1083,1676,2264,1629,1201,1467,2127,3276,3435,3059,961,2688,3087,2744,2707,2622,2487,1502,2827,2733]),(68092,[2121,4217,2622,3615,2269,1101,2960,1756,4346,1261,2904,3268,1386,3096,2447,3551,3026,2158,1221,3087,1898,2508,3530,1958,2707,3079])]
private def n7_6 : List (Nat × List Nat) := [(68119,[2361,2898,2563,2343,3760,2796,3212,2384,2397,2968,2892,2960,2618,1978,2301,2528,2438,2845,2807,2324,2589,2276,2039,2840,2695,2307]),(66297,[2538,1008,3585,3182,3014,2741,2070,3288,2516,1148,3740,2648,2629,2700,1527,1856,2415,1415,3616,2247,3266,1629,3826,3511,1453,2729]),(69025,[1896,3836,2342,2738,1106,4026,3278,3713,2996,1512,2939,1006,3262,2750,1382,2600,1664,3183,3479,3343,1795,3181,1925,3267,2812,2994]),(74356,[3220,2625,2090,2453,2907,3125,1716,3909,1887,2837,2012,3233,3615,3232,3227,4030,4357,3633,2022,1257,1933,3116,3333,3223,2181,3183]),(62460,[2458,1297,3769,1999,2315,2367,2517,2841,3650,2442,1537,2114,3109,1637,1556,2015,3558,2762,973,2692,3834,3505,1370,1907,2640,1596]),(53413,[2091,2278,1462,2773,1770,2745,1709,1362,1362,1880,3553,1949,1438,1407,2370,1823,2218,3140,1399,1090,1497,2409,2944,1749,3413,1582]),(66889,[1159,3665,2295,2023,2480,2221,2614,2826,2042,3143,2225,1786,1288,3246,3593,1408,4605,2821,3608,3555,3771,2004,3219,1684,1674,1934]),(66860,[3613,2456,3283,1743,4145,3382,1419,1920,2667,1809,976,1602,2350,2878,3590,3025,1312,2771,3540,2785,2135,2817,3254,1140,3206,3042])]
private def n7_7 : List (Nat × List Nat) := [(66629,[2036,2752,2088,2212,3595,2115,3341,2358,2073,2417,2151,2680,2786,2091,2432,2345,2669,2749,2801,2564,2598,2552,2561,3024,2931,2708]),(59469,[2773,2141,3141,2590,1408,1884,2940,2215,745,2184,3073,1129,2222,2049,2962,2593,2398,3058,1201,1724,1502,2545,4038,2579,3538,837]),(63866,[3701,1539,1038,3004,2816,3430,2803,1787,1311,2821,2873,2401,2176,2526,2872,3100,2881,2291,1451,4488,2541,1883,1433,2177,1174,3349]),(70983,[3193,3201,1962,1609,883,4126,3671,3176,2761,1742,3019,2084,2813,3093,1004,3054,2287,3123,3650,2905,2651,3430,2317,2698,3502,3029]),(70464,[1993,3540,2811,3258,2540,3599,1930,3862,2595,2226,2265,3145,3175,2369,3733,3443,3720,3322,1723,690,1410,3069,1709,3621,1589,3127]),(54026,[2417,3188,2101,2032,1611,616,2345,2010,2086,3559,1437,2371,2159,2737,1477,3799,1330,1054,2847,1332,2265,1907,1480,2238,1229,2399]),(70187,[2895,2189,2860,3209,2005,874,2446,3359,2662,3864,3728,2611,1286,2371,3734,1418,1535,3541,2848,2156,3277,3191,1775,2505,3412,4436])]
private def n7_8 : List (Nat × List Nat) := [(67716,[2087,2704,2476,2348,3725,2495,3492,2629,2274,3052,2486,2571,2561,2642,2311,2390,2248,2337,2527,2494,2540,3299,2795,2412,2413,2408]),(68077,[2966,2996,1100,2619,2258,2526,2045,2354,3480,2697,2104,3466,3965,1892,4266,1695,1907,1539,3001,3115,2800,2700,2988,3577,3102,919]),(63153,[2691,1442,2920,2227,3340,2602,2053,3830,2132,937,3879,2585,2698,2976,1820,2089,2357,797,3037,1687,3605,1038,3019,2777,2055,2560]),(63332,[3142,2103,3238,2191,3038,2254,2044,4003,2058,622,3919,3131,2246,2445,1511,1531,2232,1282,3140,1836,2956,1630,3430,3116,1378,2856]),(62758,[2415,1312,3761,3111,2410,1956,2613,2474,3336,1802,1949,3376,3499,2497,1652,1759,3469,3725,1520,2467,3554,3327,281,1271,2201,1021]),(54601,[2067,1319,1995,3121,1889,3119,2438,1196,1492,2622,3351,1412,1374,1918,2356,1361,2606,3361,1709,989,874,2203,3547,1875,3606,801])]
private def n7_9 : List (Nat × List Nat) := [(66400,[2091,2937,2449,2201,3464,2195,3310,2175,1979,2762,2548,2791,2750,2471,2296,2692,1935,2942,2371,2297,2929,3037,2407,2633,2413,2325]),(70324,[3378,3177,1390,3135,1963,2980,2439,2425,3481,3083,2625,3480,3577,2336,4241,1704,1679,1202,2458,2821,3159,3039,2606,3584,3436,926]),(64738,[2639,1423,2994,2836,3574,2583,2552,3330,2243,1019,3914,2608,2772,3046,1806,1756,2329,1143,3206,1710,3336,1111,3466,3406,1596,2340]),(71893,[1910,2710,2929,2773,2221,4052,1671,3013,2035,3540,2101,4147,3225,3814,2846,3190,4071,2772,1884,223,1735,3375,3312,2868,2049,3427]),(60852,[2557,1145,3580,2372,2359,1614,2466,3473,3347,2135,139,2603,3170,2822,1205,1084,2990,3033,999,3428,2978,2954,1973,2017,2597,1812])]
private def n7_10 : List (Nat × List Nat) := [(67737,[2225,3005,2615,2156,3729,2353,3201,2465,2134,3147,2409,2813,2691,2273,2015,2234,2501,2511,2657,2606,2403,2535,2547,2874,3021,2617]),(69370,[3537,2805,1403,1978,2356,2309,1207,2843,3629,3084,2701,3084,3826,1795,3896,2169,1591,1851,2926,3761,2765,3225,2961,3810,2929,929]),(68429,[2219,2937,1306,2443,884,3921,3567,3620,2388,1359,2489,2232,3503,2386,930,2624,1790,3523,3679,3248,2483,3073,2979,2483,2974,3389]),(72282,[2187,2466,2678,2341,2610,3300,2269,4201,2018,2916,1931,3843,3189,3021,3703,4236,3650,3616,1745,707,1808,2757,2952,3532,1737,2869])]
private def n7_11 : List (Nat × List Nat) := [(67719,[2269,2818,2542,2369,3495,2506,3163,2452,2115,2617,2714,3204,2178,2120,2205,3131,2407,2665,2622,2659,2990,3094,2212,2473,2644,2055]),(63606,[3042,884,1190,2510,2529,3908,3914,1151,2509,3178,2666,2332,2032,2452,3223,2659,2528,1832,1426,4149,2194,1999,1689,3019,767,3824]),(70854,[2936,3215,1187,2661,1519,3678,3403,4155,2158,2698,3482,1308,3831,3431,702,3259,2077,2991,3053,2995,2546,2796,2479,1794,3234,3266])]
private def n7_12 : List (Nat × List Nat) := [(66943,[3082,2965,2905,2058,2979,2521,2875,2096,2239,2585,2361,2614,2472,2506,1882,1964,2983,2360,2492,2458,2587,2205,2334,3213,3348,2859]),(65600,[3041,3538,1628,1430,1866,2647,689,2444,2989,2786,3228,3418,4011,2088,3376,1536,1377,1976,1985,3875,2634,3003,2812,3499,2618,1106])]
private def n7_13 : List (Nat × List Nat) := [(66583,[2484,2886,2751,2619,2814,2838,2848,2288,2190,2556,2333,3228,2469,1725,2117,2756,2301,2792,2560,2553,3202,1611,2331,2723,3106,2502])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2536 167213696 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2536 167213696 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2536 167213696 cN7 5 9 = true := by decide
private def cP8 : List Nat := [1,2,3,4,5,6,7,8,11,12,13,14,15,20]
private def cB8 : List Nat := [0,0,0,0,0,0,0,0,165,0,0,165]
private def cA8 : List Nat := [0,0,0,0,0,0,0,0,4,0,0,4]
private def cWK8 : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,43300,40000,40000,43300]
private def cBK8 : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,15000,20000,20000,15000]
private def cSh8 : List (List Nat) := [[11,0,1,1,6,2,3,4,7,8,9,10,8,3],[0,11,0,1,5,6,2,3,11,7,8,9,9,4],[1,0,11,0,4,5,6,2,10,11,7,8,10,5],[1,1,0,11,3,4,5,6,9,10,11,7,11,6],[6,5,4,3,11,0,1,1,3,4,5,6,7,7],[2,6,5,4,0,11,0,1,2,3,4,5,11,8],[3,2,6,5,1,0,11,0,6,2,3,4,10,9],[4,3,2,6,1,1,0,11,5,6,2,3,9,10],[7,11,10,9,3,2,6,5,11,0,1,1,6,11],[8,7,11,10,4,3,2,6,0,11,0,1,5,10],[9,8,7,11,5,4,3,2,1,0,11,0,4,9],[10,9,8,7,6,5,4,3,1,1,0,11,3,8],[8,9,10,11,7,11,10,9,6,5,4,3,11,2],[3,4,5,6,7,8,9,10,11,10,9,8,2,11]]
private def cU8 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(5,7,10,20000),(5,12,13,20000),(5,12,13,20000),(5,7,10,20000),(5,7,10,20000),(5,7,10,20000),(1,10,11,20000),(1,10,11,20000)],[(3,8,10,20000),(3,8,10,20000),(5,10,13,20000),(5,10,13,20000)],[(3,8,9,20000),(3,8,9,20000),(5,7,8,20000),(5,7,8,20000),(5,7,8,20000),(5,11,13,20000),(5,9,12,20000),(5,9,12,20000),(5,11,13,20000),(5,7,8,20000),(3,8,9,20000),(3,8,9,20000)],[(5,10,12,20000),(5,10,12,20000)],[(4,12,13,20000),(4,12,13,20000)],[(8,12,13,20000),(8,12,13,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[]]
private def n8_0 : List (Nat × List Nat) := [(786855,[18432,18541,18074,15915,20819,19016,18104,16395,17016,19153,21704,15943,20710,18728,14682,12903,18653,21324,18817,19450,19777,19275,18739,19679,19244,20443,16986,13759,21606,18719,17538,20190,16389,17782,21953,15939,25664,19746,19568,17297,18400,23783]),(823629,[23507,32129,12727,28540,18103,25561,14386,19868,26661,19595,16184,20668,20328,16778,12672,25415,15746,24567,19434,21485,15539,27709,23125,12261,15902,26439,16745,17271,18320,18094,18890,29414,6262,29965,13689,19144,19422,17194,22231,17347,13010,11302]),(817971,[30336,16342,17929,22294,12373,21767,20889,15637,15720,27414,17144,14507,13077,25213,14246,18715,13175,13092,29625,26403,15650,17014,20007,24420,24899,18680,20612,20881,15753,28348,24284,26239,16542,8048,22126,16565,9130,25595,16710,15433,25787,19350]),(788419,[23385,10441,13066,26472,8926,23041,13623,16491,17398,26669,17088,15802,14677,23387,17266,20057,5746,16761,25369,21008,14681,20525,20029,27035,24428,14642,23237,17369,17958,24424,24429,24223,14624,9830,17903,18796,11893,23370,16949,16718,26101,22582]),(806926,[24652,14467,22853,15662,20146,21011,16603,25253,11088,19788,28618,26202,23250,15299,20469,25278,9885,16665,13619,23989,17153,11136,29841,13699,17749,12070,24967,19526,9065,9394,19277,20009,28679,23627,20841,17032,27572,21569,23837,13578,16241,15267]),(816288,[17646,19201,12264,24945,31120,9220,19602,19516,21577,21877,9216,13182,19032,14888,27115,14214,16925,26868,6431,14507,20897,13303,10945,22714,24984,18045,18467,18213,22213,22948,25555,28321,34947,23230,23688,16141,18878,19209,21941,22285,20455,9563]),(780820,[17242,24787,19434,11827,9122,14121,16767,17736,19269,20819,13348,17586,11426,18761,9126,25060,27307,24417,10828,20155,16933,17272,17720,16309,27038,14522,24942,28769,17462,16173,26067,10117,17148,21187,29424,20756,19440,11737,15517,17303,20230,25616]),(790201,[17024,23360,21297,31176,22164,22652,23854,7801,20820,15615,15457,24159,22951,14911,21319,26839,14858,20583,25700,9968,16726,16090,10323,18655,15815,11766,8556,26105,22253,15979,18709,8737,16552,11188,23456,22336,27206,18085,22033,14923,23040,19160]),(775010,[16632,16647,10313,12460,28319,17894,16250,17747,28707,11026,18383,23471,22684,18806,14850,23971,18652,10024,20094,7977,27008,17277,26258,25399,22713,25109,25545,17541,19715,18811,18799,12345,20552,17940,11503,13803,13603,15780,7559,16891,22054,23898]),(740581,[25537,13600,23098,15737,13881,7566,26264,20783,15696,8899,12076,22597,12073,18689,25461,12410,23157,24439,25767,18340,18779,21991,22574,23977,13380,20983,10851,13236,16587,8499,23681,15011,13850,15501,16108,25982,17340,22037,9247,16611,12559,15727]),(774382,[14536,15845,18883,18550,12376,18187,13186,28528,13775,15228,17507,17862,30358,21680,20357,14962,32180,18483,28263,17648,24360,10913,5565,11123,27400,22165,19358,22656,11301,19213,14914,22310,18217,18058,10654,16811,18479,20108,24051,15424,17609,15299]),(779204,[21706,20413,17461,20670,13062,9029,18919,16026,15225,23359,26708,26300,17524,26805,21264,13369,21269,11466,14069,19969,16589,11527,21244,20154,9823,16549,18964,19343,32741,29503,9337,16215,17647,27861,13952,20761,17560,13080,20955,18105,21718,10963]),(750824,[20600,9968,26857,17493,16556,15293,18835,26553,19902,13769,11778,21777,15220,19483,20774,15491,24556,23881,22002,18550,21323,28187,22410,26220,6531,16624,9782,10625,21868,9660,28586,13815,19118,18298,14447,17992,12309,23484,8925,13766,9453,18063]),(758303,[13080,25286,19404,13584,9573,9537,18500,26833,21132,18675,15238,7975,8279,23930,12327,22336,20845,21634,11306,17027,17076,24853,17181,18364,17175,14321,23044,26884,12046,16021,20154,11668,16185,21054,29755,16548,15601,11333,25238,17003,23334,26964])]
private def n8_1 : List (Nat × List Nat) := [(793428,[19624,14866,23493,19244,21091,18699,15612,15063,18241,22391,20565,22037,22861,17355,17848,17664,21939,17432,14482,18770,18324,22663,20369,18120,22713,19750,16216,19160,19930,18172,21218,18082,17381,16543,17661,16425,18876,16726,18964,19223,14729,22906]),(814444,[21190,27586,8558,23955,26192,20941,20969,17285,20771,16244,18740,21401,18814,17219,11578,22712,14534,29983,17325,17221,17202,26290,21647,11998,20807,24739,20990,23921,17783,23097,20180,24239,5269,28214,13958,26613,15850,19112,20560,13762,10915,14080]),(822340,[27135,9129,18156,23306,8310,17562,20395,16384,16784,30516,22317,16653,13323,21938,16039,27052,11810,18688,28704,25299,16000,20143,18905,25846,21963,20268,18923,20379,15054,22344,20408,26280,17514,8780,12372,21791,13934,24895,15357,20658,29424,21602]),(751209,[9341,15249,18519,17448,24086,28585,28283,13682,13210,19975,18146,17936,13529,22085,23219,15288,18055,18832,11146,24916,18927,19641,11718,21629,7999,14216,22936,26960,12435,13630,12634,27671,17534,23662,19072,11253,12694,12648,9654,21308,18718,22740]),(792408,[15206,15529,22156,14927,22847,20666,22332,24156,11271,14936,25332,29236,18854,12674,12356,28432,14983,19359,22025,19226,14043,14027,25675,20103,20290,13633,29985,10177,12925,15848,18378,23657,25645,14661,21308,14422,24268,18633,30139,12302,15060,10726]),(761909,[14570,22634,15051,22275,29109,8873,11584,11586,18910,12807,19077,10151,13095,17369,22907,18376,17164,19990,12785,16872,19373,19688,9559,19480,26653,14324,15509,16209,17788,23877,25506,23558,30117,16141,18528,19114,24617,27232,13484,21333,15991,8643]),(771528,[12836,23284,22370,13158,5604,16013,12649,21380,19431,18850,12858,14214,5414,22961,17318,24529,26264,21106,11458,12975,20082,14109,26148,15771,26069,15656,20645,26842,13738,11313,20961,19667,15607,20600,27233,20411,18863,15284,19125,20046,23327,25359]),(776411,[22905,21890,12177,3512,18012,25119,22767,17286,15326,21722,12588,11775,21464,12735,21909,14122,16768,18458,17524,23581,15843,23603,22138,21903,23855,20864,13503,17060,17822,15031,8973,8899,25769,16591,12306,30675,21867,20356,24283,27349,18557,17524]),(796616,[22717,24649,14498,23287,25506,15000,18862,19756,23001,14929,17866,19858,18234,23250,18014,14495,17144,13188,23844,8868,23344,12440,21396,14313,17995,32710,27499,14290,12692,16522,15997,12023,24090,21350,14721,8516,17769,19445,14297,23379,21928,32934]),(743351,[25713,19136,20657,15452,13273,10603,13792,24479,15668,13641,14546,26382,13442,28371,23889,9317,21869,19160,24101,18384,16185,24728,19816,33516,7202,16081,14704,15011,24155,12872,23444,10493,17472,19751,14842,15540,17757,19505,15674,10006,11580,11142]),(764437,[19314,13690,17967,20339,10364,20951,15395,28589,18606,12455,15431,13475,33329,13685,21425,15273,31814,19658,24009,19196,22263,12979,8181,14457,22536,19776,21575,24782,12157,25388,14818,18005,15822,16987,14671,14130,16974,15364,19170,15807,21028,12602]),(776158,[21687,17329,20776,9342,14004,22899,16924,29513,12911,15360,18684,14790,29648,17618,27529,21265,29630,18093,25749,14464,23124,8780,5071,11381,24595,21544,17269,19537,21438,25267,16566,21936,13229,14092,19209,18284,15410,21701,16443,13263,15002,14802]),(836179,[12478,22094,22881,35043,17574,29990,25001,15544,22819,18859,17793,21006,22274,19061,16431,23505,16478,18892,25843,11120,23237,17956,13233,16899,14516,11487,8774,21251,27901,16216,24566,8710,20043,14569,25606,24878,27437,17668,21688,19316,26459,19083])]
private def n8_2 : List (Nat × List Nat) := [(779879,[22009,18667,18132,20859,18700,18005,14798,13702,15117,20722,20218,18494,21397,17924,17498,17364,21889,19690,17730,18144,21019,18357,19619,17752,19602,17515,18835,19688,19879,13547,17103,20023,17426,15101,17337,14278,22121,21303,21302,20355,13851,22807]),(881451,[25811,22535,18532,25784,26036,25105,17036,17677,18914,16946,23082,16124,17062,18867,17801,26042,19709,29086,17343,19154,17839,29890,28440,15041,16185,26989,17317,23083,21747,25334,22566,25822,9194,33428,14277,25349,16437,16722,26621,18641,16367,15516]),(777567,[14579,23539,21825,24400,20751,25850,25916,15162,18904,17867,14035,20217,24589,21118,10298,23927,11755,22544,26668,13664,24188,15296,11384,16467,11759,10391,6764,18313,21322,18075,24437,7437,21179,16236,18585,17391,28404,8568,21925,19363,24327,18148]),(737516,[8375,12607,16225,14970,29440,23331,18857,9817,14674,24411,18475,16765,10338,22619,21107,15585,20568,17382,24981,28595,18589,18722,7642,25009,6904,17612,20146,19005,9993,13275,8022,21714,15591,24761,23043,19616,17833,11915,10208,20940,17442,20412]),(770341,[20338,9680,19505,18148,22961,22083,18775,30171,13019,13916,26422,22361,15625,12494,19223,24252,8830,14208,12829,16539,15194,4070,25227,21338,17683,17720,23940,19765,10766,8651,18938,18679,18816,20090,23953,20625,21830,22655,26654,19457,20581,12330]),(801228,[14381,16166,15546,18933,25450,8436,19144,16942,20239,19485,22141,12891,15708,15918,24682,20561,19286,19449,10353,12673,19014,23792,11635,19766,24239,18422,13302,16121,19285,22890,29771,28097,33886,19450,17019,17831,27368,25078,12834,22208,19400,11436]),(759744,[15477,20013,15190,21884,16223,3370,20270,16320,18500,16835,19979,23814,21978,28884,19047,9268,15935,11345,10553,25121,16193,11023,26370,9722,12304,16805,13915,12451,27520,24892,12795,20608,19408,20932,18030,22544,13248,16240,26391,21862,25727,20758]),(807080,[19905,24713,14231,5180,9682,31060,18409,20997,15143,23621,17901,20304,18672,22262,25544,12801,18202,12976,17511,16155,14949,28289,19473,22011,21747,24089,22572,21867,23960,17151,15086,10926,26451,13766,12027,24900,23934,16775,24965,28818,19283,8772]),(772822,[14456,15379,17938,24556,21767,20794,11003,20999,26303,16332,17357,18827,23636,17066,21343,24825,13653,12716,11548,11760,22122,18093,21161,19620,14086,31249,29871,12793,17685,20596,20166,6053,17334,14889,10392,17069,16218,18830,7399,20378,23543,31017]),(750837,[24251,11413,22123,15240,16190,10394,21883,21476,19558,6453,8469,26012,17237,20103,18931,13591,23893,26443,25288,20147,20283,27426,23744,26470,15030,16827,10838,14967,19766,7958,21519,15188,22396,16291,18657,19564,12244,21977,10731,12671,14305,12890]),(740012,[17772,18897,20421,13371,13431,6144,21442,13805,18275,17342,20950,21211,18779,16901,14921,14720,21396,9067,11671,27014,19448,9206,25889,15726,16085,10004,15743,10222,31524,28155,13165,21145,13667,26629,11414,23090,15150,15264,18449,23017,21058,18432]),(811799,[5335,18862,23705,20046,26470,30188,22432,16130,18832,18932,23488,24246,11688,22395,25704,19664,22058,18758,22613,26969,17570,21970,14836,21010,15245,13051,17452,24222,14284,21427,3983,26229,20371,22521,23244,12225,10309,20126,11211,25307,12886,23805])]
private def n8_3 : List (Nat × List Nat) := [(791089,[17775,16606,19105,16067,18547,20019,16971,16413,20063,20921,23777,15706,24636,20113,16684,14701,21189,21854,19033,20170,17128,17848,20117,18759,18717,23595,17078,16486,21575,15433,20679,19711,17431,15977,22737,16450,20356,17376,16531,19376,16749,20630]),(793293,[16425,25548,19831,11327,10349,10582,14282,15209,22166,13522,16946,16619,9302,25235,17319,27242,24050,24202,16561,21910,19602,22427,17566,17916,27883,14782,26007,27199,14779,13101,15437,13393,15594,19165,31222,20341,22785,14182,22747,11459,21075,26004]),(769676,[18933,22071,19629,28054,17156,26339,20702,18295,23976,20655,11023,19143,19793,10587,17962,26261,11336,21193,26764,10787,23738,11681,19333,13095,11831,11387,2769,21418,24840,16041,14178,11499,16304,13012,24187,13183,30066,16569,18173,22389,24057,19267]),(803187,[8776,15640,17032,18478,24093,29739,26196,13772,15625,21275,15045,24198,17158,22801,24910,21663,23995,16176,18730,24241,11899,19890,17319,17342,13879,12480,16809,21544,12738,20736,12261,31123,26411,24421,17185,17053,21603,11632,11693,21664,15308,28654]),(778816,[23602,15579,21696,14430,22184,21675,19159,25002,9296,12672,27380,26521,21569,18042,19402,24694,7830,19992,18993,21492,13036,6605,22437,19846,19089,12138,23025,14753,7940,14419,20670,17162,22366,21166,26902,16886,18103,17308,25158,22341,14744,11512]),(795112,[19779,23582,15845,19436,12490,22045,15714,31339,12245,22073,17114,19336,27507,21957,24306,17926,27976,14641,23678,16402,22724,11853,2600,19916,21903,24397,21600,23997,22558,25991,13347,19153,15851,19858,14011,15796,19893,11969,22045,11867,18367,10025]),(730793,[14164,16898,14981,18750,17234,3172,21345,11365,14940,16645,20740,26311,21802,24448,14384,16208,18510,10534,8468,24921,19736,13357,24660,11514,13082,14877,17554,13932,28163,30371,12275,14290,14086,19557,17886,19212,12550,17347,20262,22831,21976,15455]),(781666,[16855,23267,12884,2471,17992,26308,20574,21047,17368,18107,15911,15344,15825,12099,17932,13091,16990,12214,17286,21755,20867,28516,23640,20529,26712,18285,14238,18822,21870,18431,12282,11632,23376,11735,13275,27863,23480,24756,24890,29566,16017,15564]),(798410,[21518,27359,15603,22708,26230,16608,15635,20961,22502,17172,16517,17271,23689,19325,22258,19352,16201,17821,15689,9457,19657,14006,20353,22072,18046,25763,29245,11747,15503,14805,14074,9779,22455,21048,10527,19040,14045,24556,11791,20144,21673,34205]),(795677,[17091,25487,13029,6493,20647,27892,28287,17834,21909,22725,12354,16975,19293,13588,23201,6737,16070,11199,18406,24269,22685,27370,22726,15338,23363,22906,20071,22045,15458,15785,22177,10385,22093,12249,12563,25551,20545,20912,27266,22682,17601,10420]),(775711,[19130,11776,24996,17999,20921,24043,17617,28405,13289,14101,29261,27164,17639,10695,12550,17973,11258,15332,17536,17410,10191,12299,24421,17327,16302,18258,26757,18856,9496,12838,21140,15853,25696,22850,26033,15403,17811,22814,24975,16365,21938,8993])]
private def n8_4 : List (Nat × List Nat) := [(807936,[20295,18421,21026,18851,20012,15023,20762,19309,17384,19703,22022,18692,21225,17140,16906,15258,21709,18058,17176,17468,18871,18948,18453,22460,18516,23591,17906,23130,20979,19313,21176,20964,18998,14042,22118,16446,21584,16440,21766,21995,14005,19795]),(816744,[21469,23019,15296,25583,20728,24824,12094,14854,26677,9092,18089,21647,25521,17674,10200,23575,15253,24424,14503,24893,14072,22913,19635,18226,17619,27956,15381,20443,14397,28423,23278,23681,4326,28233,20815,26233,13771,17398,21146,20830,16988,11565]),(804019,[29394,10934,12877,17679,13727,15725,17544,16470,22018,26672,19878,18867,20515,23400,11625,26283,14019,15263,26787,24646,14459,22601,15522,27628,23233,15156,15420,20771,15479,20500,19395,25758,17207,7690,15394,17673,10986,26113,17241,20516,29904,21050]),(812331,[29890,15064,13680,20820,16256,18117,19584,17019,18324,24797,21885,14320,9457,19961,11051,16598,10064,18111,30926,21280,19339,15593,17964,24392,20642,16570,24175,20411,15300,26606,20001,29499,19504,9112,15144,25803,15710,26702,13959,17390,25038,26273]),(765123,[16069,16659,24241,10609,8468,14353,12376,25582,22420,23603,12462,19646,3328,18157,12912,20759,20470,25328,14015,11659,17790,20822,15458,14325,26961,14344,25885,19720,19154,15608,16607,14799,15523,23163,30155,20741,21063,11261,20852,18048,19685,30043]),(825997,[15477,24487,24743,23132,21957,24271,28735,16564,23232,22886,19340,21339,23844,21394,19771,26226,13220,16486,27456,6442,22896,18647,12771,13669,10392,9881,8144,17175,26157,19632,20059,12813,15670,16416,28688,22249,27167,22697,18284,18359,22826,20403]),(783997,[10488,17056,24097,19169,25330,28607,26317,11081,15220,20074,15754,24978,8928,15853,23463,19071,27392,11985,19911,25574,16943,23094,13567,18357,8655,20786,20391,17309,9141,17232,13822,28700,17880,22466,17914,14852,15192,10131,16387,25268,22979,22583]),(790743,[22406,11238,21245,19975,25687,19866,18605,26325,20047,19191,25332,23839,20443,18568,19530,20074,12578,11632,20769,21635,10269,12284,27530,16202,21625,12762,29230,14906,6347,12441,20195,13344,20855,21619,27924,19324,24267,17255,23624,17373,15867,6515]),(819622,[12944,26026,17882,20358,26886,17011,14475,17423,20337,18395,18329,21558,27106,17387,21475,22082,17037,15944,23434,5839,20515,14209,27532,30404,26127,27430,27631,14002,22800,15959,17210,13169,20659,23277,9194,10286,14602,19608,11615,17091,24103,30271]),(794086,[16195,26576,17719,17415,26189,17687,14026,13666,21613,17321,19116,18266,25713,19910,23331,20560,17501,14628,18787,4055,20204,11767,27824,31950,22213,25244,25262,13637,17850,17835,18873,11100,17879,22256,9487,11429,14899,18964,12178,19217,24505,29239])]
private def n8_5 : List (Nat × List Nat) := [(766346,[20993,18986,18085,20658,19717,18082,21980,18653,16148,20355,22954,16147,19285,15436,17907,20824,20505,16515,15781,16283,16561,19828,18104,19301,22133,18762,15565,19390,18254,15974,19021,15807,18332,16604,18860,18940,11845,13142,18955,19126,14972,21576]),(836789,[27168,24605,13814,23031,25390,25594,17522,18704,25495,13078,18868,20869,17218,19349,8012,22687,17765,26978,21616,16280,18731,25291,26722,11759,20633,25189,17862,22674,17151,20470,13570,26159,9197,36920,10956,26962,16346,20739,21410,15002,12992,16011]),(809951,[23901,8720,16908,23230,13962,14486,17730,18962,17312,29793,15684,17478,17578,31494,15145,16928,9112,12976,31613,20165,15147,20679,18871,19901,24503,19510,15555,23566,11486,22399,23474,26695,16758,12468,11309,18403,10892,26834,26388,20969,27292,23675]),(780681,[17461,19234,22422,20481,23910,4054,15418,13761,21074,16660,23379,12196,15460,12639,29306,19050,18754,16880,11564,5076,19005,18831,7067,19761,21306,17279,15489,18795,17686,24361,23448,30681,26733,23088,17653,18569,26390,27525,13220,26898,15781,12336]),(811931,[17767,27424,23972,7434,9139,15390,14282,19842,19598,17032,17355,16834,12968,22850,13910,18191,26145,18616,11975,22249,20528,16352,21337,20845,25221,8662,19975,24910,19881,12930,28207,23294,13542,28236,23293,18890,27217,8546,21385,19151,27294,29262]),(826483,[19809,25832,24083,26381,18692,28384,26125,5548,25231,18986,15882,22026,24794,18792,29824,24079,12014,18921,28262,12149,23081,16585,17925,16362,16774,7360,12316,23861,20759,18747,21640,10120,20436,11333,22754,21516,26462,15376,22358,13135,25089,16680]),(807212,[0,16139,24983,21367,25052,25785,21899,15076,19798,20754,22624,24148,12331,21025,25010,19412,21943,21141,21317,27993,18604,22932,10391,19049,12944,16422,23716,24421,18070,13480,8876,24984,19958,25018,20178,16211,9576,19086,9017,24719,19135,22628]),(791379,[15865,26078,12798,4494,18339,22955,21791,24223,15020,19596,14918,10503,19354,14057,21845,10676,12421,14105,17855,23657,19688,31347,22206,16439,16047,27585,20383,23256,23253,20597,14467,9883,23679,11683,12374,26332,24801,22375,26475,24948,15867,17144]),(754510,[24366,15159,21512,23073,12220,13396,21371,26606,16154,12726,13903,25794,12388,26661,21021,11107,25612,25412,19106,18233,24152,27179,24728,25856,9006,17474,13738,10250,19416,10359,25301,12393,16467,13210,11822,18957,17886,23769,9347,17007,8522,11851])]
private def n8_6 : List (Nat × List Nat) := [(801648,[17088,16827,21677,17634,20604,18472,19142,15131,18489,18793,19545,17107,22247,18856,16590,14565,20802,20004,18830,18242,22006,19688,22279,19168,20031,21737,19593,16295,17157,17900,22714,22758,15938,14225,20239,17589,20743,18111,24270,20135,15683,22744]),(865174,[27065,26698,16269,23151,20571,19202,14427,21320,21192,20375,14773,28000,18546,16124,14895,22351,21815,21410,18701,16030,20548,25823,24697,22693,15498,28548,19390,27550,21602,27392,18672,28472,12680,31892,18484,19047,18714,15515,23467,20030,13875,7670]),(784584,[22020,17018,23371,18945,22306,20473,18857,29121,11626,10151,29578,22257,20867,13313,17447,24822,13054,11911,17275,18792,7756,12087,26156,19203,15170,15279,26146,16554,11064,13345,16930,20846,25376,16551,29086,22358,18393,19224,22040,17533,15667,14616]),(764240,[19918,16236,15280,21972,25217,13709,12078,13892,27892,22501,17855,12901,15422,15697,24849,11290,16549,22360,8218,11770,18856,21219,8867,17939,19698,12891,18092,11309,13528,22216,28622,22901,31430,22804,21010,18299,18462,21590,17553,22757,21034,7557]),(791500,[11106,27072,27403,13258,10514,5900,22919,22852,23761,21033,20769,11784,8997,22545,15643,24262,20064,23157,14825,20748,16508,22516,16895,18884,29760,18348,24342,23701,13847,13116,20487,14082,15689,23451,25617,22190,20953,9090,16443,12547,21639,22783]),(815666,[20221,20937,28410,21965,20999,24601,19374,17773,22151,18168,16286,21879,19627,15253,12711,23316,10591,24240,30641,15811,29041,14835,15613,14088,15139,8845,7953,22936,26717,20224,20553,8991,20477,19491,24750,15790,23443,17388,17928,25614,18416,22480]),(736450,[12272,17537,15536,24034,7470,4763,22814,9206,19552,19651,21774,20970,20384,19582,18274,13308,16312,8775,13688,23704,22979,11272,23465,11434,12329,16574,22226,11980,33782,22109,9804,18724,17158,23367,20612,21306,14410,20328,23965,13612,21165,14243]),(781470,[21126,12466,14396,18754,11464,26254,13379,29049,15177,18104,20699,13350,22721,14734,32080,15768,30431,26638,22552,18295,24870,10815,10126,13596,24674,20018,20427,17442,16938,29248,13897,18610,13519,18391,16942,10927,22031,16298,20067,8856,20910,15431])]
private def n8_7 : List (Nat × List Nat) := [(797420,[20950,18357,21465,19626,20668,16990,16667,17020,20490,20285,19422,16734,25525,15980,17165,15385,22179,22147,15508,21778,15339,19041,20466,16809,16459,20235,19423,19226,18149,16531,19362,20745,16828,14638,20752,18041,19647,20283,19360,21837,16598,23310]),(748163,[11661,15541,22560,18789,30489,26614,21454,9859,17511,23179,21182,14209,10702,22742,23175,14984,18751,12002,20649,28006,21577,23794,10995,19963,10420,13148,22774,20654,9902,13432,8285,21409,13689,22585,21738,15380,16483,8056,13444,22844,17780,15752]),(819377,[19563,20465,20210,17809,23608,15946,18911,31835,14110,13157,31371,27139,19205,10321,18648,28004,8661,16199,18816,27923,15530,12618,22343,19533,18754,15600,27054,15384,13986,12293,24574,14731,26850,19363,23261,17905,17064,21303,25322,19097,19516,15395]),(775399,[14803,13304,17130,18304,29023,12923,13550,13456,22466,22334,7998,9862,16415,19994,23528,18204,15263,22789,10195,13352,21913,16016,13211,20864,26172,17823,14754,13052,19977,19799,29120,24331,32046,24771,20998,19550,18833,25399,17852,19139,13405,11481]),(791307,[14669,28799,24345,11687,7003,12286,20660,24097,27744,21979,19559,15235,10166,22784,16133,18887,20148,20235,12059,15820,17308,18545,16112,17433,25007,17537,17921,27342,14107,12730,20307,17217,14374,23958,28632,22221,21815,13688,19981,10026,24249,26502]),(778918,[19746,14260,15881,21491,12853,24320,14442,30450,17412,16008,18077,10940,25971,13899,29083,15213,29838,21722,23702,21953,22111,13054,11194,14572,25311,18709,22745,17332,16591,30124,11879,18501,18006,17560,17189,11358,20448,13528,19626,5229,20788,15802]),(723773,[15139,15825,15139,21341,5883,8396,21265,8789,17329,20220,24084,23037,18292,20640,15176,14403,19301,13323,12552,19460,17934,11628,20158,9441,14434,15816,21310,10823,32791,24471,10218,16434,17671,22912,20952,19991,13393,20624,20044,20282,20368,12484])]
private def n8_8 : List (Nat × List Nat) := [(820934,[18718,17210,21391,19511,17218,22780,22381,14870,19425,19116,21056,20096,22998,20263,17282,17273,23018,19375,17268,18948,22868,20966,17745,19039,19553,20668,19981,12410,18322,19659,21121,20194,20194,17077,22001,18577,20994,21274,21696,17465,16163,22770]),(872670,[23368,26741,15603,25045,22657,25611,13057,16898,21405,13407,22702,19520,20669,20100,19416,27495,17972,29350,19073,21957,16836,29609,27014,15751,16320,25142,17983,23904,19965,25771,21573,24828,6848,33514,14260,20204,14566,19004,24405,23046,13296,16785]),(827249,[30380,10649,17200,19610,12118,20215,19744,15091,14027,27364,20347,15848,16879,21747,11195,20213,12360,17843,30626,27392,11592,19683,17829,24094,23014,19983,17741,24724,15375,28599,24295,21490,20130,15235,21367,15698,11055,30552,13587,19603,31050,19705]),(818284,[24386,12973,21585,14443,18769,19960,15473,15128,17826,28543,18372,14048,14853,28133,14049,23411,13411,18647,28624,19430,13761,18703,19230,22536,19080,16791,24030,21320,17376,22790,24592,25872,16107,11725,11419,16944,13552,30849,21075,16072,31793,20603]),(803095,[18955,17136,20184,25241,14888,19147,23062,30071,13455,15357,33242,27524,15519,15321,19760,27216,13245,19469,15154,21392,17492,10808,28666,16663,19067,13859,25952,19168,7090,11558,22166,18997,24365,12002,19774,21296,21767,19454,22007,20528,15934,9144]),(784818,[10526,24370,13219,4938,17413,28083,20273,20125,17164,25534,13054,16375,16706,7362,23524,13065,12599,14129,16342,24864,19086,24176,26664,17136,23972,26122,15590,22065,25234,16265,20787,14598,23083,11099,9530,26191,25145,21147,23629,23454,13266,16914])]
private def n8_9 : List (Nat × List Nat) := [(790180,[18819,14895,22998,18094,22444,20631,19343,19042,22220,17341,18895,16974,22100,16400,13833,14769,19664,19851,18151,19023,15763,20355,18959,17657,19483,19421,21735,19089,24617,19232,20448,19288,19849,14733,17437,19523,18416,16462,20019,15350,15197,21660]),(833823,[24636,26072,16901,23191,21433,20193,14381,20619,25106,18287,18734,16704,23914,15844,15119,26476,14318,22695,19164,17096,18619,27682,26855,17299,16044,24239,14591,22644,12756,25398,15677,27431,8765,33015,13809,25658,19257,18816,20680,16216,11349,16140]),(797145,[24395,10459,12688,22990,12852,17305,20354,20060,17452,32602,17106,9696,12343,21717,16816,21832,8940,18000,28193,26369,18447,16769,20626,26493,19090,16212,20951,21094,17755,23065,24384,25770,11576,8169,14458,17876,13334,23047,19734,15736,27369,23021]),(760928,[6241,13940,23047,23872,30074,30676,16012,12445,9303,20681,20654,14726,11167,20295,18731,17504,22178,19179,17935,28216,16694,20483,11686,25291,12150,19889,14982,23526,11742,14126,2818,22815,21481,22567,20796,19350,14464,14534,13499,19829,19694,21636]),(729200,[18961,18901,16073,17813,14159,9065,22900,12669,16893,24178,16804,22362,20104,21625,21286,17068,19957,11171,8595,25259,14548,9751,22922,11919,19904,16645,13275,12190,32733,19781,6315,17522,17968,21917,20248,16994,7092,20770,21280,15067,19713,14803])]
private def n8_10 : List (Nat × List Nat) := [(797228,[21237,17729,19425,18325,21936,19289,22055,20004,20311,16498,19639,13751,19584,18702,17986,15054,18811,20422,17095,19599,18165,18341,18923,17661,15692,19786,21378,21805,24620,17334,17592,23525,18739,14282,19976,17682,18391,19145,21414,14677,17038,23610]),(820101,[23350,30184,12097,31906,17478,26880,15009,16284,20830,17556,17902,21020,15194,17606,9042,27457,20313,25357,16222,20863,20370,24633,22504,14387,18669,27499,19073,19379,20570,17270,20954,27788,4773,25328,13948,21946,21513,18903,20819,18100,10621,8504]),(797507,[16667,23138,19223,28850,19036,23397,22232,19714,24909,21070,16439,22123,24208,15326,13593,18146,11814,24375,29904,11381,24060,17851,14334,11850,11592,10205,5455,24260,24851,15721,16193,10805,21387,15419,29623,13119,24425,13130,15408,27891,25822,18561]),(769747,[18959,12884,14744,17900,15782,20704,19853,27844,11068,16265,15813,19047,29082,11494,18947,20531,35610,22499,24560,16037,20073,14238,9272,14831,27011,13200,21093,13764,17215,25500,20022,18420,18456,17857,8474,15176,20706,11776,23449,13253,19240,17098])]
private def n8_11 : List (Nat × List Nat) := [(810887,[18274,19399,21151,17841,18158,21483,18191,14860,20990,20285,23353,18225,22061,18850,19146,16430,23934,19276,17054,21548,17190,20130,21897,20904,19865,20399,17620,14679,19571,22131,22214,18012,18439,13766,22133,17227,19279,18428,19337,19810,14933,22414]),(748185,[13438,24214,23069,11625,7518,14337,14825,21965,12219,18326,14947,15912,9514,21252,9376,22300,20368,13361,11652,11772,16512,24924,16979,16104,26061,17880,18013,22352,14298,15976,22015,20824,15584,23075,30010,19252,22642,9799,18952,12633,23297,29013]),(703583,[23944,14594,16899,12881,14936,7722,22416,17245,12272,5639,13029,22592,14954,22434,24552,14136,19276,18763,24733,18568,19512,26983,15940,24757,7059,21481,8367,11467,13605,11518,23789,15009,15738,17940,15316,23105,17642,20513,13153,12358,7931,18815])]
private def n8_12 : List (Nat × List Nat) := [(788736,[22054,16358,18346,19666,18220,21193,17662,14618,20956,18515,20718,19981,16826,22636,20870,18276,22436,21399,12996,16413,14507,18443,17190,17141,19209,19458,19795,17031,19136,20489,18816,13471,17762,16293,19672,16639,19645,20731,21104,22982,17151,21932]),(840510,[23291,17537,18093,17939,28355,6775,16157,14619,24863,23450,15385,19340,12920,14701,26739,19805,14674,21811,11897,11939,21114,18747,10387,28652,23075,17709,19147,26251,21403,23802,27344,33705,28087,24435,24306,19234,28208,19594,20514,23163,14837,6506])]
private def n8_13 : List (Nat × List Nat) := [(793298,[20688,18070,22170,19538,22179,15664,16948,19670,20450,17616,18777,15709,24093,17725,14441,16142,18546,18597,18971,23476,20620,19010,18013,16151,17143,22009,21148,20546,20654,17186,16332,20108,20944,15295,20306,19265,21456,16802,13237,17569,18965,21069])]
private def cN8 : List (List (Nat × List Nat)) := [n8_0,n8_1,n8_2,n8_3,n8_4,n8_5,n8_6,n8_7,n8_8,n8_9,n8_10,n8_11,n8_12,n8_13]
private theorem okm_8 : s105Meta cP8 cB8 cA8 cSh8 cWK8 cBK8 cU8 16384 42 cN8 = true := by decide
private theorem okc_8_0 : s105Hoist cSh8 cWK8 cBK8 cU8 268435456 18759 14779803402 cN8 0 2 = true := by decide
private theorem okc_8_1 : s105Hoist cSh8 cWK8 cBK8 cU8 268435456 18759 14779803402 cN8 2 3 = true := by decide
private theorem okc_8_2 : s105Hoist cSh8 cWK8 cBK8 cU8 268435456 18759 14779803402 cN8 5 9 = true := by decide
private def cW8 : List (Nat × Nat × Nat) := [(8,0,12459),(11,0,14931)]
private def leafMasks : List Nat := [114427,114639,1097214,1097470,114429,1097662,1097679,114430,1112574]
private def leafWits_10 : List Nat := [408832,116832,151328,359328,316833,315234,359331,309636,104837,252130,316838,418439,107240,418435,45733,356929,151332,359335,253700,21120]
private def leafWits_11 : List Nat := [17636,212833,44130,208837,212838,314439,314435,107234,255331,211240,149733,252929,255335,359332,357700,61440,330914,257287,143680,252097]
private def leafWits_12 : List Nat := [247074,356097,69447,163840,150496,252903,155875,247077,414760,150213,419267,252898,419266,108070,252901,252899,419269]
private def leafWits_13 : List Nat := [358496,247080,44903,427715,330917,317893,44901,315266,316070,315269,44898,315267,44899,208072,416072]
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
private def l1Pts : List (List Nat) := [aP0]
private def l1P1000 : List Nat := [165]
private def checkOneShiftWit (G : Grid5) (p1000 : List Nat) (k : Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  match ws.find? (fun e => e.1 == k) with
  | none => false
  | some (_, lidTp, pack) =>
    let lid := lidTp / 2
    let a := pack % 5; let m := pack / 5
    let b := m % 5; let m := m / 5
    let c := m % 5; let m := m / 5
    let d := m % 5; let m := m / 5
    let tx := m % 5; let ty := m / 5
    let hs := halfShifts2.getD k (0, 0)
    detNat a b c d != 0 && lid < 1 &&
    getDNat p1000 k <= getDNat l1P1000 lid &&
    gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l1Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridMaxLine G <= 4 && gridNoTwoEmpty G && gridFullDiff G &&
     gridClassifyH1 G == 1 && 0 <= gridSumSq G && gridSumSq G <= 1418 then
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
private lemma halfShifts2_spec : ∀ k : Fin 12,
    (halfShifts2.getD k.val (0, 0)).1 < 5 ∧ (halfShifts2.getD k.val (0, 0)).2 < 5 ∧
    f2OfNat (getDNat halfShiftsNat k.val) =
      pair ((halfShifts2.getD k.val (0, 0)).1 : ZMod 5) ((halfShifts2.getD k.val (0, 0)).2 : ZMod 5) := by decide
private lemma l1_bound_of_idx (lid : Nat) (hlid : lid < 1)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l1Pts.getD lid [])) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((getDNat l1P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero] at hg ⊢
    have hlt : ∀ p ∈ aP0, p < 25 := by decide
    have hlen : (pairsList aP0.length).length ≤ 45 := by decide
    have hrat : ((165 : ℝ) / 1000) ≤ ((33 : ℝ) / (200 : ℝ)) := by norm_num
    have hb := spHerm_of_slices3 aP0 33 200 32 8 aH0 aG0 hlen ok1_0_0 ok1_0_1 ok1_0_2 g
      (fun x hx => hg x (by rwa [setOfGrid_gridOfPts aP0 hlt]))
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    push_cast at hb ⊢; nlinarith
  | _ + 1 => omega
private lemma shiftWits_sound (pts p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat))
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
    rcases e with ⟨k', lidTp, pack⟩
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
      (setOfGrid (gridOfPts (l1Pts.getD (lidTp / 2) []))) hsub ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000)
      (l1_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
    rw [Aval_gShift] at hb
    have hleR : ((getDNat p1000 k : ℝ) / 1000) ≤ ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
    have hA2 : 0 ≤ autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
    nlinarith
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2920 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 3009 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 11268 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 2363 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 2546 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 10356 32 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 4243 32 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2536 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP8 cB8 cA8 cSh8 cWK8 cBK8 cU8 16384 18759 42 cN8 okm_8 okc_8_0 okc_8_1 okc_8_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP8) cB8 cA8 cW8 = true := by decide
    exact shiftWits_sound cP8 cB8 cA8 cW8 hsh_ok ψ (by rwa [hGeq] at hG)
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
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 1)
    (hlo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1418)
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
      0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1418 →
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
  have hφ_lo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1418 := by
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
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 1)
    (hlo : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1418)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 1) &&
      0 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1418) = true := by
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
    (hlof : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1418)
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
    (hlof : 0 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1418)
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
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hL1 hSsqHi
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
  have hssq_lo : 0 ≤ gridSumSq (gridOfSet S0) := Nat.zero_le _
  have hssq_hi : gridSumSq (gridOfSet S0) ≤ 1418 := by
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
end Support14H1L1S1Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  Support14H1L1S1Proof.solution_aux
