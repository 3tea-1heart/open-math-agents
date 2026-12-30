import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
namespace Support14H1L3S2Proof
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
private abbrev LNR := List (Nat × List Nat)
private abbrev L1M := List (List (List (Nat × Int)))
private def aP0 : List Nat := [1,2,5,6,7,10,11]
private def aH0 : L1M := [[[(6,-108)],[(2,317)],[(4,317)],[(0,280),(17,7)],[(11,63)],[(9,63)],[]],[[(3,317)],[(6,108)],[(7,63),(23,5)],[(4,280),(15,7)],[(0,317),(35,4)],[],[(9,63),(21,5)]],[[(5,317)],[(8,63),(24,5)],[(6,108)],[(2,280),(13,7)],[],[(0,317)],[(11,63),(19,5)]],[[(1,280),(18,7)],[(5,280),(16,7)],[(3,280),(14,7)],[],[(2,280),(13,6),(27,4)],[(4,280),(15,6),(29,4)],[(0,280),(17,6),(25,4)]],[[(12,63)],[(1,317),(36,4)],[],[(3,280),(14,6),(28,4)],[(6,-108)],[(7,63)],[(4,317),(31,4)]],[[(10,63)],[],[(1,317)],[(5,280),(16,6),(30,4)],[(8,63)],[(6,-108)],[(2,317),(33,4)]],[[],[(10,63),(22,5)],[(12,63),(20,5)],[(1,280),(18,6),(26,4)],[(5,317),(32,4)],[(3,317),(34,4)],[(6,108)]]]
private def aG0 : L1M := [[[(16,175)],[(22,155)],[(23,155)],[(4,1140),(12,232)],[(1,3065)],[(2,3065)],[(0,3590)],[(17,175)]],[[(4,3064)],[(1,1139),(9,233)],[(25,149)],[(0,3578),(7,293)],[(5,3064)],[(18,175)],[(2,1139),(10,233)],[(0,3578),(7,146),(8,254)]],[[(24,155)],[(6,3064)],[(0,854),(7,35),(8,20),(15,213)],[(5,1140),(13,231)],[(6,1140),(14,231)],[(3,1139),(11,232)],[(19,175)],[(3,3065)]],[[(26,149)],[(20,175)],[(27,149)],[(21,175)]]]
private theorem ok1_0_0 : h1c aP0 13 100 16 8 aH0 aG0 0 15 = true := by decide
private theorem ok1_0_1 : h1c aP0 13 100 16 8 aH0 aG0 15 15 = true := by decide
private theorem ok1_0_2 : h1c aP0 13 100 16 8 aH0 aG0 30 15 = true := by decide
private def aP1 : List Nat := [0,1,2,5,6,7]
private def aH1 : L1M := [[[(8,145),(27,5)],[(2,441),(13,13),(21,11)],[(9,130)],[(0,443)],[(6,279),(17,17)],[]],[[(3,441),(14,13),(22,11)],[(8,-135)],[(2,441),(13,17)],[(4,279)],[(0,311),(19,14)],[(6,279)]],[[(10,130)],[(3,441),(14,17)],[(8,145)],[],[(4,279),(15,17)],[(0,443)]],[[(1,443)],[(5,279)],[],[(8,-145),(25,8)],[(2,441),(13,4),(23,11)],[(9,128),(11,21)]],[[(7,279),(18,17)],[(1,311),(20,14)],[(5,279),(16,17)],[(3,441),(14,4),(24,11)],[(8,135),(25,-7)],[(2,441)]],[[],[(7,279)],[(1,443)],[(10,128),(12,21)],[(3,441)],[(8,-145),(25,6),(26,5)]]]
private def aG1 : L1M := [[[(17,279)],[(13,320)],[(2,4204)],[(14,314)],[(3,3120),(5,538)],[(0,5022)],[(2,307),(8,405)],[(12,320)]],[[(3,3171)],[(0,3499),(7,460)],[(4,3171)],[(16,282)],[(0,5014),(7,41),(18,279)],[(4,3122),(6,526)],[(15,314)],[(20,274)]],[[(11,359)],[(1,4204)],[(1,314),(9,396)],[(10,381)],[(19,275)]]]
private theorem ok1_1_0 : h1c aP1 7 50 32 8 aH1 aG1 0 15 = true := by decide
private theorem ok1_1_1 : h1c aP1 7 50 32 8 aH1 aG1 15 15 = true := by decide
private theorem ok1_1_2 : h1c aP1 7 50 32 8 aH1 aG1 30 15 = true := by decide
private def aP2 : List Nat := [0,1,5,6,8,10,11]
private def aH2 : L1M := [[[(14,145)],[(0,443)],[(2,441),(23,4),(35,11)],[(10,277)],[(6,391),(19,134)],[(15,120),(21,72)],[]],[[(1,443)],[(14,-145)],[(12,277),(25,17)],[(2,441),(23,17)],[(8,413)],[],[(15,140)]],[[(3,441),(24,4),(36,11)],[(13,277),(26,17)],[(14,-135)],[(0,308),(31,14)],[(4,418)],[(2,441)],[(10,277),(27,17)]],[[(11,277)],[(3,441),(24,17)],[(1,308),(32,14)],[(14,135)],[(5,417),(30,14)],[(12,277)],[(2,441),(23,13),(33,11)]],[[(7,391),(20,134)],[(9,413)],[(5,418)],[(4,417),(29,14)],[],[(8,391),(17,134)],[(6,413)]],[[(16,120),(22,72)],[],[(3,441)],[(13,277)],[(9,391),(18,134)],[(14,145)],[(0,443)]],[[],[(16,140)],[(11,277),(28,17)],[(3,441),(24,13),(34,11)],[(7,413)],[(1,443)],[(14,-145)]]]
private def aG2 : L1M := [[[(24,270)],[(22,304)],[(18,340)],[(3,3193)],[(7,809)],[(1,4162)],[(0,5021)],[(25,270)]],[[(3,3151),(11,476)],[(20,310)],[(5,830)],[(0,5010),(9,89),(13,23),(19,315)],[(2,4162)],[(1,317),(16,389)],[(0,3526),(9,500)],[(14,396)]],[[(17,365)],[(4,3154),(12,458)],[(2,311),(15,395)],[(10,488)],[(4,3193)],[(21,310)],[(0,1104),(9,18),(13,446)],[(8,809)]],[[(6,830)],[(26,270)],[(23,304)],[(27,270)]]]
private theorem ok1_2_0 : h1c aP2 7 50 32 8 aH2 aG2 0 15 = true := by decide
private theorem ok1_2_1 : h1c aP2 7 50 32 8 aH2 aG2 15 15 = true := by decide
private theorem ok1_2_2 : h1c aP2 7 50 32 8 aH2 aG2 30 15 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [1,3,4,5,6,7,8,10,11,12,13,15,16,17]
private def cSh0 : List (List Nat) := [[11,1,1,6,2,3,4,11,7,8,9,8,7,11],[1,11,0,4,5,6,2,9,10,11,7,10,9,8],[1,0,11,3,4,5,6,8,9,10,11,11,10,9],[6,4,3,11,0,1,1,2,3,4,5,7,8,9],[2,5,4,0,11,0,1,6,2,3,4,11,7,8],[3,6,5,1,0,11,0,5,6,2,3,10,11,7],[4,2,6,1,1,0,11,4,5,6,2,9,10,11],[11,9,8,2,6,5,4,11,0,1,1,2,3,4],[7,10,9,3,2,6,5,0,11,0,1,6,2,3],[8,11,10,4,3,2,6,1,0,11,0,5,6,2],[9,7,11,5,4,3,2,1,1,0,11,4,5,6],[8,10,11,7,11,10,9,2,6,5,4,11,0,1],[7,9,10,8,7,11,10,3,2,6,5,0,11,0],[11,8,9,9,8,7,11,4,3,2,6,1,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(4,8,12,20000),(4,9,13,20000),(4,8,12,20000),(4,9,13,20000),(5,8,13,20000),(5,7,12,20000),(5,8,13,20000),(5,7,12,20000),(3,9,12,20000),(3,9,12,20000),(4,8,12,20000),(5,8,13,20000),(3,11,12,20000),(1,10,12,20000),(5,12,13,20000),(5,12,13,20000),(1,10,12,20000),(3,11,12,20000),(4,8,12,20000),(5,8,13,20000),(4,9,13,20000),(3,9,12,20000),(3,11,12,20000),(3,11,12,20000),(4,9,13,20000),(3,9,12,20000),(1,10,12,20000),(1,10,12,20000),(5,7,12,20000),(5,12,13,20000),(5,12,13,20000),(5,7,12,20000)],[(6,7,11,20000),(6,8,12,20000),(6,8,12,20000),(6,7,11,20000),(3,10,11,20000),(3,10,11,20000),(4,10,12,20000),(4,10,12,20000),(3,10,11,20000),(4,10,12,20000),(4,10,12,20000),(3,10,11,20000),(6,7,11,20000),(6,7,11,20000),(6,8,12,20000),(6,8,12,20000)],[(3,4,9,20000),(3,7,12,20000),(3,8,13,20000),(3,8,13,20000),(3,7,12,20000),(3,4,9,20000),(3,4,9,20000),(4,7,13,20000),(4,7,13,20000),(3,4,9,20000),(5,9,11,20000),(5,9,11,20000),(3,7,12,20000),(4,7,13,20000),(4,7,13,20000),(3,7,12,20000),(3,8,13,20000),(3,8,13,20000),(5,9,11,20000),(5,9,11,20000)],[(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(65657,[1669,2348,2349,2098,2042,1776,1464,1960,2072,2218,2269,1681,1934,1595,1808,2010,1531,2228,2229,2656,2022,2051,2108,2151,2174,2142,1996,2260,2354,2117,2136,2209]),(69813,[2430,1220,1657,1920,2835,2421,2834,3014,1806,2885,2176,1455,2307,2454,2381,2298,1175,2968,2630,2241,2984,2217,1589,1339,2494,1899,2831,1184,2767,1256,2226,1920]),(73015,[2143,1028,2814,2443,2732,2494,3024,2664,1706,2675,2527,2279,2502,2524,2420,2279,1772,2716,3312,2455,2296,2477,1848,2119,3181,1101,2687,1652,2419,998,1599,2129]),(63706,[2416,2343,1138,2144,2358,1228,2822,1544,2355,1311,2301,2496,1164,2918,1703,2426,2032,1840,2471,2438,1966,862,2008,1754,1721,2375,1167,2071,3279,2097,659,2299]),(63788,[2146,2471,2582,2013,3289,2521,1697,1966,1674,1553,890,2987,2013,1825,1869,2786,2172,1476,1477,3026,2238,1828,1664,1562,1913,2283,1566,2459,1014,1177,2556,1095]),(64319,[1490,2713,1713,2485,1718,2252,2375,2826,1878,1467,1287,756,2217,2263,2814,2034,2229,1417,2162,1685,801,2013,2284,2778,2443,2451,2507,2939,1393,876,1684,2369]),(65775,[794,2440,2046,1238,1630,2489,2664,2493,2535,2077,741,3124,1928,2300,2118,1607,1331,2167,1621,2314,2013,2857,2449,2042,1846,2201,2201,1028,1796,3058,1924,2703]),(69318,[2099,2705,1540,2785,2641,1558,1883,1339,3077,2176,2335,3089,2836,2177,1748,1453,1846,1104,2055,1052,2219,1940,2061,2560,2690,1626,3251,2671,2547,2545,2469,1241]),(67545,[2638,1156,1693,1862,1645,2462,1127,2725,2801,2359,3210,2779,821,2139,1918,2005,2549,1500,1613,2151,2004,2434,1706,1773,1844,3395,2942,2478,1721,1835,1666,2594]),(64517,[3420,2392,2912,1208,1143,1406,2814,2294,1788,2932,1855,1782,1934,1522,1012,2641,2385,1875,2621,1605,1152,1511,1905,1709,1421,1958,2520,2127,1609,2552,2635,1877]),(65384,[2288,2663,1798,2704,1650,2757,1399,1945,672,2092,2565,2494,1711,1800,3164,1954,1931,2017,2458,1323,1553,1246,3425,1953,2148,2434,1662,907,1906,2460,2786,1519]),(60060,[3069,1688,2163,975,679,1951,2216,2157,2296,2604,1799,1759,2679,1317,989,2537,1803,1596,3085,1419,1426,1532,1633,1793,1583,1330,1834,2210,1680,2467,2253,1538]),(67525,[2405,1411,940,1334,1343,2163,977,2857,1821,2601,2955,2570,1555,2375,1576,2671,2916,1236,1605,2362,2574,3438,2042,2425,2185,2623,2230,2585,1959,1780,1665,2346]),(70375,[2189,3100,1884,1658,3631,1973,2532,1216,2687,2310,2954,2413,2900,1867,2115,1248,1938,987,1954,1166,2750,2308,2401,2677,1870,1404,2629,2472,2098,2196,2372,2476])]
private def n0_1 : LNR := [(66603,[2119,1959,2061,2805,2024,2262,1887,2069,2226,2235,1969,1843,1891,1369,1840,1867,1789,2435,2202,2070,1986,2421,2216,2077,2291,2090,1843,2337,1948,2414,1837,2221]),(62602,[1423,908,2648,2100,1481,1501,2547,712,2258,1076,2528,815,1982,2234,1812,2645,2235,1568,1854,2285,2539,2473,2600,2163,2529,2639,2029,1568,1516,2178,2493,1263]),(67070,[560,2063,2341,1291,1318,2295,2479,2578,2821,2275,660,3361,2471,2337,2460,2260,1495,2193,1751,2125,2073,2444,1994,2257,2392,2241,2094,1274,2273,2806,1443,2645]),(62838,[2339,1285,2397,1799,2153,1207,1476,2336,1573,2495,1580,1651,3029,1688,3277,1287,1952,1993,751,2770,2615,1056,2504,1835,1227,1846,2145,2601,2076,2440,1338,2117]),(65519,[1951,2568,1425,2123,2972,994,2356,2186,2212,1287,2442,1902,1450,2778,1780,2834,1960,1944,2987,2633,1601,1598,2184,2019,1130,2043,1304,2073,2779,2854,730,2420]),(66285,[2163,2393,2595,2371,3107,2836,2159,1839,2251,2016,1361,2937,1547,2022,1887,3225,2129,1826,1182,2817,2502,1704,1691,1447,1777,1993,1273,2775,1202,1452,2600,1206]),(66416,[1833,3317,2534,2397,1471,2075,1368,2532,772,1404,3185,2455,1933,1823,2580,2610,1640,2350,2286,1627,2162,1391,2920,1822,2167,1823,2166,1128,1761,2655,2686,1543]),(67256,[2422,1853,2189,2266,1470,1453,1521,2314,2811,1658,2272,2264,2754,2990,1878,1686,2646,3337,2130,1178,1857,1966,2441,2610,1648,2045,704,2217,2266,940,2993,2477]),(66478,[2123,2991,1505,2158,2792,1204,2082,1175,3074,2595,2216,2891,2377,1711,1945,989,2054,1065,2397,1447,2732,2031,2123,1962,2569,1807,2680,1888,2136,1772,2259,1728]),(65671,[2390,1426,1623,1117,1756,2183,574,2803,1955,2346,2889,2709,765,2437,1365,1932,2429,1261,1658,1963,2592,2793,1917,2723,2429,2918,2627,2618,2023,1950,1512,1988]),(67005,[1829,2241,2079,1870,1752,2116,2222,2107,1949,1800,2193,2060,2441,3372,1500,554,2271,3382,1910,1596,2194,2021,2272,2538,1586,2206,938,2748,1927,1444,3207,2680]),(65408,[1863,2503,2208,3010,1862,2596,1549,2609,529,2053,2745,2636,1807,1937,2733,1633,2278,1449,2274,1158,1759,1346,2344,2388,2049,1695,1848,586,2475,2746,2937,1803]),(62785,[2953,1825,2448,1285,1307,2043,2152,1635,2170,3508,1372,1561,1796,1922,1348,2460,2337,1837,2353,1599,609,1244,1938,1334,1795,1849,2573,2183,2371,2685,2686,1607])]
private def n0_2 : LNR := [(66655,[2107,2257,2104,2268,2114,2107,1720,1880,2017,2308,1923,1964,2203,1581,1816,2440,2169,2882,1914,1794,1809,2163,2116,2257,2200,2482,2206,2151,2010,2180,1668,1845]),(59829,[1397,2713,1645,2447,2138,1646,2485,2905,1632,1485,1251,902,1622,1572,2568,1532,1834,1132,2004,1619,603,2149,2150,2596,2566,1896,2511,2745,1201,721,1636,2526]),(65537,[604,1903,1406,1690,1425,2062,3056,2421,2476,2008,930,3203,1948,1470,1894,2160,1448,2303,1408,2633,1795,2690,2109,2773,1678,1942,2295,1115,2709,2691,2619,2673]),(60376,[2316,564,2055,1988,1869,1330,2129,2314,1237,2178,2197,2435,2993,1336,3050,879,2222,2138,539,2297,2193,1233,2246,1536,1398,1732,1887,2944,1823,2421,1346,1551]),(65476,[1978,2310,1155,1810,2455,1157,2479,2436,2188,852,2561,1972,2032,2615,1396,2777,2306,2307,2698,2585,1739,616,1386,1234,2364,2126,1928,2351,2660,3010,1143,2850]),(62847,[3306,2114,2750,828,873,2254,2532,2280,2331,3198,1686,1578,2337,1968,1101,2581,1833,1387,2654,1679,1205,947,1983,2126,1092,1706,2036,1951,2154,2126,2326,1925]),(63812,[2166,3072,2199,2430,1423,1896,1096,2242,502,1798,2563,2643,1500,1875,3026,1983,1730,1946,2426,1633,2288,1023,2159,1905,2599,1879,2117,752,1566,2627,2720,2028]),(65476,[2249,1879,2335,2144,1804,1508,1218,1979,2785,1796,1863,1793,2086,3408,1876,1078,2114,3378,2020,1528,1907,2331,1824,2431,1590,1886,687,2308,2110,1595,3392,2574]),(67239,[1612,3316,1862,1772,2924,1689,2158,1064,3346,2456,2197,2474,2450,1722,1975,562,1636,1470,2286,1152,2932,1693,2071,1944,2309,2261,3105,2218,2641,1936,2475,1531]),(68025,[1918,2868,2006,2820,3187,1814,1924,1480,2920,2360,2346,2185,3202,1615,1544,1235,2605,622,2020,1364,2393,2543,1296,1946,2090,2171,2397,1874,2854,2087,2569,1770]),(67652,[2503,1897,2423,2123,2072,1700,1776,1468,2580,2351,1994,2257,1426,2808,2345,1148,2631,2924,2189,1522,1579,2853,2596,1720,2018,1968,353,2633,2292,1692,3260,2551]),(61864,[1937,2160,1376,2288,1739,2686,855,1945,552,1579,1881,2574,1905,1983,3210,2570,1700,2022,3374,904,2313,1913,2227,1244,1663,1564,1989,955,1654,2502,2460,2140])]
private def n0_3 : LNR := [(68269,[2202,2124,2500,2306,2142,2220,2044,2162,2319,1962,2359,1845,1777,1548,2221,1861,2465,2164,2135,2619,2056,2044,2161,2153,1881,1927,2168,1798,2015,2424,2010,2657]),(59898,[1668,1174,2514,2185,1778,1292,1690,769,2145,976,1441,571,1469,2969,1438,2427,2383,1584,1759,1921,2813,2017,1798,2165,2081,1862,2835,1337,2081,2482,2786,1488]),(69628,[2340,1373,1584,2183,2570,2438,2847,2028,1211,2832,2624,1956,2381,2725,2032,1943,1187,2761,2442,3182,1562,2665,1774,1628,1796,2041,3205,1700,2856,1073,2650,2039]),(69842,[2162,1523,2629,2494,2460,2189,2500,2661,1477,2672,2699,2189,3002,3092,1722,1802,1381,2630,3208,3027,1694,2863,1981,1479,1926,1810,2773,1371,2124,1205,1775,1322]),(69183,[2887,2513,1795,2366,3094,2761,2300,1941,1971,2171,902,2529,1575,2050,2056,2963,2635,1632,1370,2697,2106,2284,2572,1222,2271,2440,1244,2459,1851,1782,3157,1587]),(61673,[1403,1972,1243,2113,1747,2192,2098,2167,1983,1244,1110,1385,1908,1773,3467,2067,2598,1585,3330,1339,1294,2362,2148,1678,1857,1439,2591,3007,892,1478,1914,2289]),(65560,[781,2298,1846,1120,1486,1626,2468,2728,2206,2149,1018,3265,2343,1632,2057,2770,1939,2242,1345,2252,2045,3430,2138,2958,1467,1898,2006,1113,2487,2485,1797,2165]),(65063,[1663,1686,2370,1722,2215,1767,2426,2611,847,2220,2334,1877,3039,2207,2391,996,1808,2457,737,2013,2937,1185,2266,1836,1185,2274,1748,3489,1867,2421,2066,2403]),(67984,[2226,1257,1973,1268,1715,2816,868,2857,2128,2368,3094,2589,750,2695,1765,1955,2403,1030,1870,1828,2393,2583,2313,2635,2842,2666,2287,2851,2426,2062,1657,1814]),(61637,[3514,1820,2463,798,762,2159,2753,1598,2132,2756,2096,1827,2495,1009,907,2892,1847,1641,2823,1532,907,1477,1577,1945,1661,1604,1931,2310,1745,2313,2404,1939]),(60464,[2248,2749,1945,2578,1496,2258,1354,1926,657,1910,2609,2478,1664,1782,2793,1744,1410,2013,2303,986,2425,1519,1214,2002,2506,2214,1680,416,1236,2337,2152,1860])]
private def n0_4 : LNR := [(65032,[1712,2172,2276,2271,1759,2656,1667,1473,1932,2323,2322,1898,1932,1947,1947,1816,2001,2139,2106,2404,1790,2363,2016,2289,1870,1763,1878,2375,2197,2064,1787,1887]),(61584,[1498,1306,2279,2896,1697,2035,2281,1089,1925,1618,1858,857,2251,2704,1080,2497,2936,1655,1439,1492,2820,2034,2420,1610,1748,2268,2405,899,1590,2070,2020,2307]),(72130,[2709,1220,2144,2152,2963,2613,3092,2310,1728,2599,2657,2293,2548,2733,2254,2032,1812,2813,2378,2931,1589,2261,2243,2290,2658,1496,2996,918,2362,1108,2190,2038]),(61415,[2184,1735,710,2071,2669,1523,1919,1366,1974,1117,2030,2314,2042,2377,2027,2591,2107,1982,3390,2285,1494,1522,1522,1392,1634,1990,1119,1833,2559,2699,749,2489]),(66876,[2547,2570,1733,2291,2707,2537,1659,2500,1458,1953,1191,2565,2250,1931,1578,3377,2249,1468,1458,3011,2980,2686,1722,1870,2082,2252,1198,2365,1586,1277,2381,1444]),(66669,[1467,2656,2045,1959,2813,2154,2578,2635,1670,1473,1714,952,1682,1909,3071,2147,2269,1493,2341,1156,1346,2219,2270,2949,2052,1803,2893,3295,1308,1456,2027,2867]),(68227,[573,1796,2639,2075,1301,2172,3010,2855,2646,2161,1535,3300,1604,1975,2651,2228,2168,1727,1702,2121,1830,2504,1624,2295,2092,2108,1699,1199,2553,3299,2344,2441]),(67381,[2088,3622,1896,1495,2415,1947,1990,1552,3587,2123,3026,2087,3158,1610,2263,1663,1538,1422,1669,1233,2161,2582,1936,978,2461,2105,2387,1885,2487,1863,2333,1819]),(64590,[2326,1323,1646,1213,1610,2226,870,2981,2389,2411,3132,2620,836,2444,1813,1764,2121,1945,1803,1682,2368,2551,1317,2233,2252,3398,2767,2054,1044,1969,1253,2229]),(61702,[3323,2049,2601,767,794,1763,3147,1989,2009,2827,2173,1866,2264,1322,886,2526,1697,1573,2737,1511,1378,1274,1710,2386,1305,1752,1998,2395,1630,2023,2487,1540])]
private def n0_5 : LNR := [(65823,[1936,2176,2047,2270,1456,2396,1940,1807,2394,2059,2285,1777,1787,1670,2121,1802,2144,2172,2311,2725,2262,2125,2270,2137,2244,1616,1839,2102,2133,2083,1929,1808]),(61058,[1402,842,2772,2398,1864,1397,2347,835,1982,1276,2045,948,2070,2310,1160,2622,2353,1539,1634,1529,2846,2280,2309,1517,2289,2070,2440,1684,1824,1987,2178,2309]),(62761,[2263,1698,1476,1525,1465,691,1625,2400,1076,2701,1897,2163,3425,1969,2702,1690,2467,1992,873,2641,3001,1785,2048,1973,1936,1865,1767,2645,1902,1878,1427,1795]),(66085,[2084,2719,896,1604,3165,1568,3087,1721,1927,1082,2722,2254,1553,2484,1587,1949,2432,1976,2571,2445,1958,1508,2180,2132,2034,2356,1235,2099,2281,2914,893,2669]),(65787,[1749,2189,2349,2781,3047,2926,1918,2329,2125,1732,1417,2298,2244,1481,1894,2827,2830,1500,1830,2530,2185,1912,557,1434,1799,2495,1181,2373,2163,1602,2981,1109]),(62777,[1999,2807,1414,1942,1611,1720,2747,2370,2009,1766,1053,1009,1314,2274,3386,1964,1973,2056,2015,1475,1248,2919,1858,2048,2214,2280,2863,2671,1236,1302,1610,1624]),(63392,[2468,1958,2694,1936,2312,1301,1265,1613,2470,1819,1704,2255,1557,2587,1906,738,2428,3621,2194,1292,1769,2315,1792,2525,1623,1928,791,2079,1888,1272,2794,2498]),(69202,[2194,2895,1435,2447,3087,2206,1948,1322,3498,2418,2527,2481,3154,2135,1953,1549,1509,970,2045,897,2502,2256,2248,2350,2146,1273,2933,2261,2125,2542,2266,1630]),(67810,[2521,1378,2047,1813,1747,2678,740,2889,2514,2316,3239,2803,1050,2306,1642,2328,2413,1545,1797,1831,2091,2419,2060,2042,1932,2976,2590,2615,1672,1651,1452,2713])]
private def n0_6 : LNR := [(67209,[2028,2230,1890,2459,1599,2315,1600,1778,2290,2342,1884,1669,2030,1931,2058,1974,2204,2209,2335,2702,2225,2143,2072,2248,2545,1908,1828,2165,2075,2142,2059,2272]),(68184,[354,2215,2297,1284,1806,2692,2967,2397,2172,2018,1180,3079,2499,2080,2026,1503,1866,2030,2102,2258,2385,2247,2037,2681,1376,2439,1770,1706,2177,2807,2470,3264]),(61660,[2496,813,1861,2061,1988,1056,2144,2493,1292,2556,1746,1585,2605,1459,3126,859,2263,1621,905,2615,2487,1924,1685,1958,1323,2009,1453,2428,2301,2950,1912,1686]),(63843,[2068,2548,919,1874,3151,1434,2106,1691,1890,1308,2071,1758,1602,3026,1609,2429,1965,2098,2502,2600,1104,1427,2397,2185,1842,2356,1568,1881,2578,3089,902,1865]),(66436,[1994,2117,2402,2639,3042,2780,1643,2615,2148,954,1139,2697,1967,1905,1926,2924,2473,2207,1883,2761,2636,1799,1683,1927,1535,1834,1840,2562,1439,1748,2640,577]),(65434,[2386,2930,2199,2548,1503,2247,1477,1939,0,1746,2725,2610,1585,1725,2682,2448,1542,1959,2198,1274,1919,1550,2578,2043,2359,1956,1985,1262,2239,2652,2979,2189]),(65552,[2682,1862,2328,2432,2071,1103,1797,1834,2596,1947,2169,2420,2023,2349,1876,1712,2220,3905,1894,835,1758,2651,1992,2779,1536,2082,547,2140,2023,1386,2362,2241]),(69978,[2501,3313,1591,2004,2493,2346,2255,1494,3075,1874,2724,2477,3176,1933,2207,1198,2158,1095,1589,1342,2279,2448,2054,1625,2734,2134,2753,2031,2679,2224,2476,1696])]
private def n0_7 : LNR := [(67016,[2556,2296,2490,2398,1728,2205,1806,1775,2175,1944,2041,2114,1841,1632,2056,1867,2053,2081,2092,2540,2232,2539,1882,2152,1968,1927,2264,2099,2064,2099,1643,2457]),(55842,[1405,1631,2403,1279,1730,1707,2556,920,1856,1162,1857,1018,1422,1950,1222,2018,2293,2284,1231,1349,2827,2486,2056,920,2191,1738,2444,1230,1326,1691,1970,1670]),(69078,[2284,1157,1922,2212,2722,2630,3024,2168,1047,2670,2558,1752,2519,2744,1911,1311,1304,2584,3045,2915,2211,2684,1796,2380,2222,1973,2425,1409,2239,1439,2355,1466]),(71121,[2440,811,1667,2697,2876,2777,2876,2294,1290,2766,2592,1961,2894,2640,1830,2041,1704,2514,2279,2647,1434,2590,2083,1933,2371,1952,3317,1443,2251,1362,2392,2397]),(67454,[2389,2213,2401,2263,3162,3368,1918,1998,2303,1637,1416,2594,1789,2243,2303,3400,1989,1950,1249,2720,2416,2021,1400,1868,1844,2125,1144,2755,1038,2032,2793,713]),(61786,[1300,2795,1738,2369,1569,1836,2648,3062,1999,1298,1546,709,1720,1928,3206,1641,1951,1661,2325,1776,550,2510,2272,2282,2051,2124,2532,2956,1111,885,1607,1829]),(66137,[177,1595,2652,1495,1933,2220,2722,2316,2509,2103,1583,3143,2045,1115,2217,2584,1879,1928,1584,2189,1391,2486,1881,2813,1984,2138,1724,1190,2718,2775,2313,2735])]
private def n0_8 : LNR := [(66555,[1919,2261,2238,2374,1795,2448,1911,1749,2149,2031,2343,1806,1978,1840,2052,2166,1790,2497,2148,2098,2470,2119,1738,2555,1691,1801,2140,2447,2141,2291,1695,1874]),(56727,[1435,1098,2156,2581,1707,2198,2339,678,2187,1595,1939,1153,1732,2027,1015,1983,2703,1826,743,1664,2343,1599,2558,1768,2069,1837,2362,788,1366,1488,1776,2014]),(70276,[2411,1399,2351,2046,2892,2579,2589,2600,1454,2205,2828,1903,2314,2800,1733,1799,1438,2674,2637,2807,1488,3127,1817,1654,2568,1178,2965,1476,2638,1552,2321,2033]),(65711,[2326,2504,1446,1628,3162,2273,2325,1598,1962,1553,2345,1514,2118,2572,2038,2327,2293,2026,2577,2392,1274,1395,2296,2189,2179,2917,936,1543,2451,2727,416,2409]),(65782,[1860,2257,2636,2384,3459,2223,1561,2158,2031,2021,1502,2925,2182,2113,1795,3728,1893,1690,1483,2804,2341,1505,1566,1721,1724,2076,1473,2539,926,1272,2807,1127]),(61794,[1176,2721,1945,2537,1846,1542,2353,2792,1748,1582,1439,863,1805,2012,3023,1839,2008,1393,2188,1622,693,2163,1941,2453,2442,1846,2503,3180,1748,645,1569,2177])]
private def n0_9 : LNR := [(66417,[2326,2144,2003,2562,1721,2232,1863,1845,2005,1972,1753,1826,1875,1571,1803,2031,1784,2267,2145,2204,2206,2577,2103,1906,2484,1947,2034,2447,2289,2371,1820,2301]),(61504,[1593,1195,3021,1839,1640,2121,2408,822,1982,1056,2253,1128,1929,2599,1459,2690,2780,1558,1625,1431,3167,2280,2898,1829,1730,1631,2176,1334,2141,1721,1565,1903]),(62368,[2194,564,1948,2146,1927,879,2022,1964,1472,2365,2117,2439,3037,1551,3464,1387,2007,1963,978,2525,2125,1385,2102,1333,1704,1837,1946,3225,1967,2321,1584,1890]),(60913,[2256,2612,1127,1601,2661,1546,2544,1668,1810,1054,2420,2105,1367,2724,1619,2072,2248,1910,2037,2491,1247,1074,1415,1839,2510,1965,1319,1740,2921,2095,409,2507]),(68708,[2456,2743,2931,2362,3191,2912,1925,2515,2140,1522,1276,2566,1892,1952,1837,2988,2153,1641,1575,3229,2708,1719,1488,1703,1825,2322,1667,2407,1389,1536,2783,1355])]
private def n0_10 : LNR := [(65905,[2165,2223,1812,2056,1499,2635,1874,1683,2126,2094,2195,1740,2038,1696,2180,2230,1969,2284,2285,2311,2378,1938,1462,2080,1896,1829,2119,2217,2149,2198,2100,2444]),(65400,[861,2003,2647,1443,1525,2068,2458,2251,2221,2321,498,3354,2295,2072,2182,2225,1645,2048,1469,2018,1831,2505,1685,2634,2554,1698,1937,1321,2540,2725,1459,2907]),(64046,[2407,1301,2289,1284,2887,1349,1930,3139,1911,2652,2028,876,2472,1657,3164,1404,1464,2046,1191,2771,2977,1187,2320,2087,1369,1677,1779,2114,2198,2602,1573,1941]),(62808,[2224,2466,1221,1637,2888,1803,2195,1294,2121,1430,2419,2218,2268,2446,1630,2426,2292,2346,2258,2814,829,1373,1938,1833,2604,2148,857,1827,1953,2436,360,2254])]
private def n0_11 : LNR := [(65864,[1650,2045,1631,2425,1978,2091,1848,1988,2394,2388,2400,1692,1850,1611,1917,2392,1921,2571,1867,2201,2113,1773,1868,2477,1999,1836,2197,2145,2106,2157,2073,2260]),(63296,[1753,1181,2695,2637,1350,1921,3044,826,2454,1179,1955,1366,1576,2322,1648,2473,2452,1499,1816,1888,3378,1778,3001,1877,1546,2540,2517,1425,2112,1312,1871,1904]),(70588,[2141,1113,2188,2301,2948,1901,2870,3032,1301,2109,2402,2078,2572,1794,1614,2064,1430,3215,2998,2191,2139,2870,2197,1543,2747,2337,3078,1631,2669,1558,2123,1434])]
private def n0_12 : LNR := [(65008,[1711,2241,1780,2137,1749,2360,1707,2148,2065,2200,1665,1815,2229,1775,1681,1974,2207,2602,1874,1909,2267,1658,2084,1679,2523,2193,2143,2282,2355,2043,2055,1897]),(63167,[1877,1058,2555,2239,1536,1348,1928,699,2025,1252,1298,759,2073,2808,1753,2382,2372,1088,2005,2018,2936,2175,2104,2693,2358,2945,2636,1639,2126,2040,2328,2114])]
private def n0_13 : LNR := [(66594,[2199,2141,1734,2140,1727,2202,2062,2164,2485,2239,1761,1780,1776,1653,2059,1914,1934,2369,2186,2373,2614,1829,2340,2105,2512,1673,1979,2064,2024,2083,2001,2472])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 2359296 2044 133693952 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 2359296 2044 133693952 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 2359296 2044 133693952 cN0 5 9 = true := by decide
private def cP1 : List Nat := [1,2,3,4,5,6,7,8,10,11,12,15,16,17]
private def cSh1 : List (List Nat) := [[11,0,1,1,6,2,3,4,11,7,8,8,7,11],[0,11,0,1,5,6,2,3,10,11,7,9,8,7],[1,0,11,0,4,5,6,2,9,10,11,10,9,8],[1,1,0,11,3,4,5,6,8,9,10,11,10,9],[6,5,4,3,11,0,1,1,2,3,4,7,8,9],[2,6,5,4,0,11,0,1,6,2,3,11,7,8],[3,2,6,5,1,0,11,0,5,6,2,10,11,7],[4,3,2,6,1,1,0,11,4,5,6,9,10,11],[11,10,9,8,2,6,5,4,11,0,1,2,3,4],[7,11,10,9,3,2,6,5,0,11,0,6,2,3],[8,7,11,10,4,3,2,6,1,0,11,5,6,2],[8,9,10,11,7,11,10,9,2,6,5,11,0,1],[7,8,9,10,8,7,11,10,3,2,6,0,11,0],[11,7,8,9,9,8,7,11,4,3,2,1,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(5,10,13,20000),(5,10,13,20000),(6,9,13,20000),(6,9,13,20000),(7,8,13,20000),(7,8,13,20000),(4,10,12,20000),(4,10,12,20000),(6,9,13,20000),(6,9,13,20000),(5,10,13,20000),(4,10,12,20000),(5,10,13,20000),(4,10,12,20000),(7,8,13,20000),(7,8,13,20000)],[(3,4,6,20000),(3,8,10,20000),(3,8,10,20000),(3,4,6,20000),(4,7,9,20000),(7,8,12,20000),(7,8,12,20000),(4,7,9,20000),(3,4,6,20000),(3,4,6,20000),(4,7,9,20000),(4,10,11,20000),(4,10,11,20000),(4,7,9,20000),(4,10,11,20000),(4,11,13,20000),(4,11,13,20000),(4,10,11,20000),(3,8,12,20000),(3,8,12,20000),(4,11,13,20000),(4,11,13,20000),(3,8,10,20000),(3,8,10,20000),(7,8,12,20000),(3,8,12,20000),(3,8,12,20000),(7,8,12,20000)],[(3,4,5,20000),(3,4,5,20000),(7,8,11,20000),(7,8,11,20000),(3,4,5,20000),(3,4,5,20000),(4,8,13,20000),(4,8,13,20000),(5,10,11,20000),(5,10,11,20000),(7,8,11,20000),(4,8,13,20000),(7,8,11,20000),(4,8,13,20000),(5,10,11,20000),(5,10,11,20000)],[(4,5,10,20000),(4,8,12,20000),(4,9,13,20000),(4,9,13,20000),(4,8,12,20000),(4,5,10,20000),(4,5,10,20000),(5,8,13,20000),(5,8,13,20000),(4,5,10,20000),(6,6,8,20000),(6,10,11,20000),(6,10,11,20000),(6,6,8,20000),(7,9,11,20000),(7,9,11,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(4,8,12,20000),(4,9,13,20000),(7,9,11,20000),(7,9,11,20000),(4,9,13,20000),(6,10,11,20000),(6,10,11,20000)],[(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(81444,[3335,2892,3044,2768,2277,3320,3216,3689,3361,3014,2967,3896,2752,3265,2848,3572,3566,2389,3153,3366,3206,3195,3121,3564,2834,2834]),(75410,[2295,2258,4024,2982,2691,2183,4165,2292,2723,2871,2229,2269,2507,3887,4712,3970,1805,2131,2324,4007,3557,2429,2990,2342,2468,3299]),(78788,[3865,4535,3387,3598,2109,2870,4385,2333,2320,2631,3054,2921,4270,3610,2627,1179,3558,3073,3560,1981,4042,3476,1935,3072,1672,2725]),(81476,[3832,3652,2215,4076,2313,4037,4538,3034,2382,2239,3694,3186,4232,3460,3477,1576,2850,3584,3567,2043,4516,2869,2342,2856,1649,3257]),(74303,[2508,2871,2427,3222,2311,3072,1518,2372,1627,2781,4189,4065,4588,1619,3617,3305,2672,1567,1355,2930,2740,3350,2896,2830,4019,3852]),(85310,[2099,4293,3404,2795,4691,2515,2594,4399,1788,3351,3231,2993,2477,3828,5112,3114,4306,3274,3354,2369,2401,4230,3526,3516,2296,3354]),(77537,[2502,2842,4060,2868,2674,4250,2768,2737,3215,3079,2755,2333,1951,2518,1464,4341,2852,4015,2227,1170,3486,4122,3530,2576,2256,4946]),(78472,[3254,2642,1647,2485,4381,3075,1445,2223,2637,3219,2432,3740,2851,4417,2510,2824,2546,3185,3831,2515,5072,1433,4569,3494,2979,3066]),(87884,[3320,2414,2219,2881,3489,2350,3802,2643,4010,4844,4612,2489,2682,3503,3111,2821,3368,4722,2437,4394,3794,3994,2121,4277,4168,3419]),(82190,[4771,4313,2736,2828,2724,2849,2681,4070,3071,4134,2508,2413,4191,2643,2330,3478,1769,3842,3255,4668,1812,2421,3850,2384,2692,3757]),(81302,[2365,2468,4527,1516,3870,2883,4210,3809,3185,2190,4525,2359,4261,1928,2537,3442,2472,2702,4776,2632,3326,2526,3367,3015,4288,2123]),(81415,[2673,3722,4088,1958,4276,2411,4547,3757,3293,2252,4210,2960,3467,2071,1835,3186,3062,2279,4047,2827,3193,2358,3023,2207,4680,3033]),(80151,[3943,4604,2356,2538,2581,2467,3051,3987,3993,4236,1855,2989,4509,2215,3193,3796,1441,3982,2596,3268,1898,2799,3963,2475,2566,2850]),(77493,[3845,1862,1375,2137,3037,1758,3930,3241,3370,4352,3720,2819,1721,3287,3076,2444,2832,4108,2156,2760,3157,3999,1701,3143,4466,3197])]
private def n1_1 : LNR := [(79546,[3319,2625,2727,2835,2462,3267,3480,3551,3175,2951,3252,4150,2437,2909,3077,2819,3410,2723,3026,3397,2855,2919,3430,3171,2510,3069]),(76547,[2934,2269,3978,2964,2369,2080,3779,2314,2834,2301,2294,2064,2530,4110,4778,3971,1572,2246,2533,4520,3769,2839,2820,3331,2490,2858]),(80147,[3514,4096,2691,3521,1478,3108,4752,1831,2218,2543,2561,3253,4814,3490,2923,2290,3770,3883,4313,1569,3863,3233,2649,3177,2413,2194]),(81912,[3041,2478,4295,4334,3452,1832,2262,2892,5617,1967,2512,4004,3934,3626,3367,1917,3445,3227,2976,1752,2124,2974,3223,2770,3555,4336]),(73087,[3602,2716,2217,3419,2748,3201,1770,2437,1454,2637,4072,3235,3991,1479,3997,2948,2484,2009,1571,2183,2617,2536,2376,3915,3544,3929]),(84076,[2646,3360,2999,2923,4373,3268,2539,4461,1528,3238,3600,2389,2756,4580,4882,3294,3985,3437,3870,2333,1640,3572,3299,3347,2547,3210]),(74463,[3033,2320,4362,2105,1864,3455,1969,2367,2821,3032,3380,2262,2204,2402,1668,4185,3655,4901,2637,1937,3403,3121,3138,2566,1793,3883]),(77578,[1799,4329,3714,4068,2170,4781,1982,3402,3034,3381,2607,3603,1696,2921,3111,2125,2353,3376,3258,3616,3082,2054,1624,2505,4628,2359]),(86519,[3157,2357,2081,2512,3449,3180,3768,2831,4288,4364,3670,2574,3109,3191,3653,2807,3866,4622,1959,3976,4052,3850,1872,3887,4263,3181]),(81949,[3550,4307,2795,3333,2759,2180,3175,3612,3205,4887,2705,2910,4485,2604,2387,3700,2161,4165,2590,4341,1735,2263,4330,2094,2650,3026]),(72921,[2254,3546,2245,3011,4955,3496,2588,2825,4057,3156,2199,2724,2875,2105,2318,3247,2949,2079,2732,3256,3185,3203,1894,3389,778,1855]),(77264,[2668,2602,3874,2210,4100,2362,4793,4255,2722,2165,3562,2448,3016,1748,2091,2759,2473,3140,3321,2276,2812,2173,3321,3623,4519,2231]),(84633,[4405,4184,2370,3729,2925,3497,3496,3909,3265,3833,2548,2412,4409,2921,1907,3785,1685,3829,3114,4327,1628,2849,4154,2556,3074,3822])]
private def n1_2 : LNR := [(78659,[3596,2456,3240,2901,2454,3466,3258,3403,3256,3120,2831,3458,2552,2554,2977,2574,3516,2234,3088,3349,2819,3331,3538,2746,2886,3056]),(78521,[2678,2994,4306,2855,3112,2441,4211,1740,2339,2020,2480,3025,1975,3839,4422,3643,1129,2025,2563,4572,3495,2987,3157,4037,2513,3963]),(82721,[3693,2732,2096,2781,4555,2600,1823,2433,2468,3461,2600,4504,2858,3836,2401,3123,3279,2730,4411,3234,5267,1916,4386,3393,3395,2746]),(81287,[3564,3042,4029,4393,3364,953,2075,2405,5282,2141,3636,3288,3084,3148,3121,2597,3505,3468,3714,2663,1914,2751,3170,3003,3153,3824]),(73225,[2657,2536,2288,3843,2317,2521,1773,3034,1763,3729,3821,2925,4237,2031,3465,3658,3329,1261,1458,2409,3183,1982,2298,3391,3402,3914]),(82217,[2322,3612,3040,2383,3592,2560,2305,4526,1336,2909,2674,3059,2954,4266,4646,2858,4823,3807,3650,2836,1895,4164,3430,3259,2553,2758]),(73323,[2166,2321,2173,3467,4774,3658,3006,2818,3573,2094,2313,3198,3143,2022,1851,3401,3110,2999,3132,3593,2679,3828,1526,3673,1206,1599]),(77926,[2499,3921,3737,4066,2034,4140,2280,2716,3140,3681,2623,3345,1728,2905,3169,3452,2055,3230,4127,2726,2596,2731,1870,2691,4690,1774]),(82140,[2661,2271,1734,1660,3171,2993,3641,2663,4461,4292,3562,3108,3090,3844,3399,2015,3450,4033,2473,3934,3706,3807,1562,2697,4352,3561]),(70876,[2599,3384,3038,4091,2195,3631,2589,3088,2276,2973,2079,3187,1031,2662,2918,2449,2097,4041,3017,2409,2545,2017,1975,2341,4763,1481]),(75285,[1837,1850,2452,4133,4522,3783,3189,2701,3230,2571,2832,3600,3740,2993,1663,3713,2608,2876,2919,3431,2168,4090,2329,2741,1477,1837]),(79247,[2179,2394,4516,1416,3546,3321,4160,4046,3102,2886,4641,2843,3738,2869,2345,2658,2673,3205,3118,2466,2669,1274,3630,4203,3600,1749])]
private def n1_3 : LNR := [(80313,[3039,2682,3450,2657,2295,2967,2742,3881,3479,3662,2904,3313,3056,2888,3207,3319,3109,2699,3387,3162,3830,2886,2878,3363,2728,2730]),(77500,[3416,2019,3490,3099,2350,3658,2197,2713,2591,2657,3721,1886,1987,3708,2009,5191,3713,4584,3269,1686,3094,2643,3160,1805,2469,4385]),(78934,[4344,2832,2286,2264,4860,3159,1351,1678,2352,3074,1874,4222,2892,3862,2203,2486,3128,3124,3296,3014,4788,2028,4526,3319,3404,2568]),(83015,[2983,2304,3647,4534,3133,2111,2088,2966,6074,1579,2600,3678,3940,3514,4227,2500,3659,4000,2797,2015,1928,2616,3724,3547,3325,3526]),(73704,[3870,2101,2939,3140,3110,2576,1279,1845,1512,3498,4086,2553,4451,284,3997,2909,3059,1867,3055,3193,2463,3082,2289,3111,3651,3784]),(81011,[1994,2878,4307,1997,4305,2727,4909,4314,2820,2244,4713,3571,3785,2179,2011,3278,2783,2873,2394,2648,3160,1927,3937,2310,4525,2422]),(69971,[1847,2855,2576,3259,4653,2941,2645,2796,3693,2705,2899,3091,3177,2605,1508,3229,3228,2400,2431,3595,2322,3550,1458,2622,743,1143]),(79182,[2399,4333,3705,4966,2529,4142,2581,3194,2856,3082,2070,3301,1225,2164,2946,2838,3128,3482,3236,3735,3034,2897,2430,1940,5182,1787]),(86009,[2733,1919,2434,2804,3572,2853,4324,2770,3351,5106,3579,3450,2643,3771,2457,1999,3973,4043,2700,4164,2909,3993,1785,3834,4140,4703]),(77266,[2020,4807,3631,4084,2336,4499,2378,2615,3358,3681,3145,3175,1397,3440,2819,2348,2206,2420,3979,3030,1770,2249,1865,3220,4619,2175]),(68977,[1114,2490,1376,3184,3513,2846,2654,2933,3727,2230,2242,1600,3529,2905,1341,3094,3519,2119,3357,3594,2706,3779,2244,2980,1696,2205])]
private def n1_4 : LNR := [(79339,[3537,3167,2648,2787,2681,3920,2647,3667,3679,2650,2824,2417,2894,3091,2951,2775,3114,2343,3074,3258,3349,3294,2940,3310,3137,3185]),(79970,[2571,3343,3854,3388,2963,2430,4316,1671,2480,1978,1826,2590,2158,3703,4126,4001,1797,2274,2642,4787,3815,3027,3106,3579,3268,4277]),(80970,[4134,4573,2449,3718,1897,3258,4992,1282,2610,2810,3638,2791,4457,3445,3298,1865,3702,3277,3890,1660,3882,3279,2440,3170,1782,2671]),(84509,[4268,3900,2870,4361,2300,3078,4709,2011,3027,2742,3425,2683,4385,3144,3531,2925,4641,3806,2339,2273,4671,3032,2621,3520,2592,1655]),(84325,[3136,4206,4144,2558,3459,2986,1934,3857,1855,3298,4060,2784,2599,4630,4224,3758,3737,3218,3257,2707,1563,4570,3503,3945,2875,1462]),(71351,[1980,2276,3412,2013,1575,3195,2272,2493,2813,3348,2811,1721,1871,2726,1783,3919,3538,4556,2699,1784,3536,2943,3875,2469,1642,4101]),(77459,[4085,3712,2039,1916,4983,2694,2044,2093,3056,3232,1566,4579,2231,2869,2931,3198,1929,2990,3304,1641,4132,2664,4099,3445,3217,2810]),(83294,[3899,3782,2139,3769,2869,2955,3171,4694,2895,4618,2946,2708,4358,2776,2452,3268,1695,4336,2756,4596,1831,2244,4651,2275,2276,3335]),(80900,[2166,2704,4565,1794,4202,2975,4354,4258,3038,2529,4610,2309,3836,1690,2607,2431,2489,2854,4236,2678,3404,1893,3213,3360,4019,2686]),(70534,[1613,2812,2058,3614,4666,2563,2757,2496,3483,2402,2627,3060,2966,2131,1678,3424,3271,2445,3135,4397,2527,3555,1217,3094,828,1715])]
private def n1_5 : LNR := [(78468,[3318,2968,2447,3033,2716,3482,3393,3494,3576,2608,3177,2937,2228,2630,3090,2796,3334,2583,2779,3245,2856,3024,3912,3264,2840,2738]),(76320,[3446,2068,4275,3256,2783,2167,4112,1987,2480,2251,2191,1712,2325,3732,4448,3836,1466,2341,2830,3999,3336,3457,3056,2783,3162,2821]),(80410,[4080,4510,2763,4227,2588,2942,4649,2079,2503,3288,3252,2708,4172,3594,2865,2262,4271,2743,2654,2013,4139,2948,2748,1827,2407,2178]),(71986,[2433,2321,1713,3254,2316,2843,1376,3045,1916,3050,3897,2218,4404,1846,3795,3464,3246,1441,2132,2961,3096,2497,2534,2855,3521,3812]),(84069,[2756,4107,3190,1890,3731,2993,2505,4051,2191,2626,2891,3012,3160,4478,4630,3963,4424,3393,3407,2355,1609,4221,3235,3538,3036,2677]),(73765,[2995,1991,2713,2938,2309,2827,3226,3127,2296,2865,3402,2775,1470,2908,1808,4658,3095,4572,3043,1415,3299,3137,2664,1977,2005,4250]),(82967,[3101,2324,2125,1417,3401,3448,3452,2556,4461,4676,3688,2905,2813,3747,3321,1993,3446,3864,2321,3696,3418,4361,1736,2805,4400,3492]),(84571,[3825,4004,2707,3431,2489,2970,2779,4671,3389,4216,2175,2636,4456,2554,2709,3851,1313,4224,3321,3876,2857,3387,4046,2341,3132,3212]),(81539,[1962,2308,4037,1574,3978,3300,5034,3827,2871,2347,4108,3129,4267,2029,2393,3426,2858,2815,4402,2640,3134,2025,3413,2537,4305,2820])]
private def n1_6 : LNR := [(78073,[3216,2899,2939,3034,2956,3141,3536,3100,3150,2872,3668,3450,2379,3191,2638,2718,3529,2413,2450,3367,2567,2939,3757,2533,2843,2788]),(76955,[2574,2177,4520,2787,2807,2435,4005,2329,2496,2830,1732,3183,2810,3435,5103,2773,1324,2804,1884,3965,3658,3437,3392,2931,2282,3282]),(83454,[3608,2093,4012,4254,3170,2018,2226,3013,5449,1824,2388,4085,3751,3316,3759,2945,3940,3342,3724,2232,2196,2619,3127,2701,3774,3888]),(72510,[3253,2397,1828,3828,2336,2223,1945,3335,1267,3026,4109,3209,3607,1499,3395,3594,2734,1634,1812,2247,2945,2932,2134,3464,4007,3750]),(83862,[2903,3565,3874,2496,4140,3281,2745,4098,1405,3704,2366,2643,2841,4161,4138,2491,5074,3010,3876,2920,1906,3643,2767,3385,2605,3825]),(76489,[2471,4539,3560,3926,2417,4494,1816,2965,2677,2775,2859,3438,1257,2345,3452,2398,2891,3870,3300,3940,3138,1612,1695,2713,4176,1765]),(82997,[2836,1863,1843,2105,3303,2787,3833,2151,4065,4604,3495,2734,2822,3226,3131,2876,3334,3975,3114,3827,3360,4551,2153,2582,4827,3600]),(82108,[4706,4312,2829,2650,2922,2677,2533,4039,2822,3374,2462,3107,4634,2628,1999,3442,2009,4601,2984,4947,1868,2892,3562,1968,2845,3296])]
private def n1_7 : LNR := [(80288,[3605,2860,2940,3275,2908,3643,3093,3424,3005,2511,3912,3187,2279,2947,2911,2527,2906,2827,2907,3500,3031,3453,3715,2955,3093,2874]),(73625,[3996,2161,1959,3087,4081,1688,2611,3076,1942,3522,1484,3852,1903,3880,1738,2316,2012,3022,3608,1856,4043,2152,3620,3643,3806,2567]),(83133,[2954,2889,4420,4852,3427,1809,2268,3209,5311,2392,2647,2828,3518,3384,2681,1938,4089,2777,3090,2908,2409,2643,3395,3311,3601,4383]),(72964,[2769,2995,2484,3083,1810,2715,1309,2739,1837,2929,3556,3019,4230,2089,3187,3309,2725,1448,1538,2437,3001,3673,2498,3980,4070,3534]),(72736,[2047,2182,2610,3388,4540,3980,2839,2705,3572,2412,2526,3204,3600,2990,940,3604,2705,2181,3183,3502,2099,4247,1416,3278,1313,1673]),(77256,[1800,4190,3324,3801,2049,4637,2517,2723,3091,3359,2413,3812,1864,3049,3573,2711,2572,3198,3960,3223,2720,1399,1898,2731,4311,2331]),(83523,[2781,2676,1586,2036,3160,2329,4028,1912,4710,5050,4234,2961,2445,3477,3367,2878,3163,3571,3086,3436,2832,4417,2142,3371,4261,3614])]
private def n1_8 : LNR := [(80275,[3338,3376,2757,3410,2850,3312,3632,3018,3432,3329,2933,2772,2215,2494,3103,3285,3661,2288,3105,3024,2980,2940,3799,3241,2962,3019]),(72987,[3369,3259,4053,2068,3075,2371,4083,1782,2941,1705,2169,1803,2378,3775,4409,2881,1851,2263,1923,4046,3224,2615,2376,2380,2621,3567]),(81742,[3365,3459,2281,4181,1718,3878,4706,1875,2135,2576,2857,3007,5067,3765,3036,1823,3444,3705,3877,2149,3883,3642,2970,3391,2513,2439]),(79132,[1702,3970,3005,2231,3721,1910,2268,4241,1752,3027,2872,2200,2807,4416,4104,2555,4470,3080,3644,2551,2056,4530,3912,2968,2732,2408]),(72891,[2815,2675,3749,1656,1619,3524,2209,2025,2887,2744,3142,2087,2201,2693,1566,4253,3632,4779,3378,1822,3030,2755,3009,2764,1741,4136]),(80251,[4174,2679,2482,2203,4702,2957,1290,2031,2716,3390,2366,4061,2849,4003,2459,3108,2893,2649,3683,2504,5298,2031,4246,3536,3284,2657])]
private def n1_9 : LNR := [(79859,[3525,2589,2720,3081,2583,3569,3529,3332,3493,2976,2863,3471,2463,2577,3446,2932,3443,2421,3247,3204,2975,3391,3658,2796,2689,2886]),(77211,[3163,2265,4222,3249,3023,2540,4424,2096,2521,2563,2178,2041,2594,4660,4117,3844,1928,2018,1725,4215,3248,2204,3051,2935,3090,3297]),(72584,[3399,2132,2713,3493,2737,2475,1673,1893,1145,3286,3771,2897,4086,950,3774,3098,3072,1688,2559,2856,2379,3345,2556,3373,3562,3672]),(81663,[2526,3354,2923,2364,4051,3466,2513,4360,1488,2527,2012,2437,3210,4608,4233,3187,4632,3430,3191,2548,1946,4220,3249,2904,3302,2982]),(78025,[2593,2735,3632,2825,2722,4413,2908,2838,2750,2957,2891,2739,1963,2792,1823,4716,3209,4215,2588,1356,3820,3012,2925,2380,1996,5227])]
private def n1_10 : LNR := [(78977,[3331,2852,3076,2907,2659,3580,2942,3150,3309,3190,3838,3153,2436,3035,3251,2441,3053,2472,2884,3130,3016,3262,3983,2716,2515,2796]),(82360,[3048,2547,4260,4664,3013,1961,1741,2989,5941,1797,3190,3196,3672,3266,3731,2426,3523,3626,3094,2204,2271,2413,3042,3471,3249,4025]),(73550,[3122,2856,2282,2897,2393,3076,1643,2919,1482,3018,3896,3097,4439,1865,3312,3517,3149,1468,1408,2681,2953,2725,2376,3038,3972,3966]),(86776,[3125,4275,4090,2707,4590,2678,2630,4797,1576,3661,2996,3056,2548,4049,4547,3480,4523,3121,3409,2659,2350,4187,2678,3384,2500,3160])]
private def n1_11 : LNR := [(78513,[3184,3064,2656,2488,2120,2866,3459,3004,3381,2656,2588,3826,2754,2645,3060,3383,3510,2839,3038,3328,2754,3154,3474,3484,2981,2817]),(75987,[3428,2302,4029,3050,3025,2680,4237,2115,2455,2365,2401,2184,2476,4649,4328,3455,1705,2292,1586,4427,2917,2147,2958,2904,2423,3449]),(80466,[3657,4162,2302,3763,1855,3431,4628,2025,2720,2546,3574,2952,4417,3565,4003,1779,2567,3340,4290,1374,3913,3388,2484,2971,1824,2936])]
private def n1_12 : LNR := [(78391,[3017,2944,2704,2716,2408,3329,3137,3554,3289,2742,3298,3533,2449,2853,2873,2344,3378,2617,2805,3586,3041,3290,3849,2938,2681,3016]),(77031,[2912,2784,4582,2737,2907,2729,3597,2140,2464,2094,2115,2168,2745,4175,4051,2866,1354,2702,1592,4474,3921,3055,2969,3509,2551,3838])]
private def n1_13 : LNR := [(79994,[2528,3072,3048,3444,2276,2708,3023,3780,3188,3210,3254,3862,2523,2828,2977,2773,2923,2718,3163,3392,3543,3249,3670,2940,2821,3081])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 3037 239807594 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 3037 239807594 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 3037 239807594 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,5,6,7,9,10,11,13,15,16,17]
private def cSh2 : List (List Nat) := [[11,0,1,1,2,3,4,6,7,8,10,7,11,10],[0,11,0,1,6,2,3,5,11,7,9,8,7,11],[1,0,11,0,5,6,2,4,10,11,8,9,8,7],[1,1,0,11,4,5,6,3,9,10,7,10,9,8],[2,6,5,4,11,0,1,0,2,3,5,7,8,9],[3,2,6,5,0,11,0,1,6,2,4,11,7,8],[4,3,2,6,1,0,11,1,5,6,3,10,11,7],[6,5,4,3,0,1,1,11,3,4,6,8,9,10],[7,11,10,9,2,6,5,3,11,0,1,2,3,4],[8,7,11,10,3,2,6,4,0,11,1,6,2,3],[10,9,8,7,5,4,3,6,1,1,11,4,5,6],[7,8,9,10,7,11,10,8,2,6,4,11,0,1],[11,7,8,9,8,7,11,9,3,2,5,0,11,0],[10,11,7,8,9,8,7,10,4,3,6,1,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(2,4,6,20000),(2,4,6,20000),(2,4,6,20000),(2,4,6,20000),(4,9,12,20000),(4,9,12,20000),(5,9,13,20000),(5,9,13,20000),(4,9,12,20000),(5,9,13,20000),(4,9,12,20000),(5,9,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,8,12,20000),(6,8,12,20000),(7,10,12,20000),(7,10,12,20000),(4,10,13,20000),(4,10,13,20000),(3,8,10,20000),(3,8,10,20000),(7,10,12,20000),(4,10,13,20000),(4,10,13,20000),(7,10,12,20000),(6,8,12,20000),(6,8,12,20000)],[(3,4,7,20000),(3,8,9,20000),(3,8,9,20000),(3,4,7,20000),(4,6,8,20000),(6,8,11,20000),(6,8,11,20000),(4,6,8,20000),(3,4,7,20000),(3,4,7,20000),(7,10,11,20000),(7,10,11,20000),(4,6,8,20000),(4,10,12,20000),(4,10,12,20000),(4,6,8,20000),(5,9,11,20000),(5,9,11,20000),(7,10,11,20000),(4,10,12,20000),(4,10,12,20000),(7,10,11,20000),(3,8,11,20000),(3,8,11,20000),(3,8,9,20000),(3,8,9,20000),(6,8,11,20000),(3,8,11,20000),(3,8,11,20000),(6,8,11,20000),(5,9,11,20000),(5,9,11,20000)],[(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(7,8,12,20000),(4,5,10,20000),(4,8,13,20000),(4,8,13,20000),(4,5,10,20000),(4,5,10,20000),(5,10,12,20000),(5,10,12,20000),(4,5,10,20000),(5,10,12,20000),(5,10,12,20000),(7,8,12,20000),(4,8,13,20000),(4,8,13,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(73249,[2731,2511,2536,2684,3160,2805,2978,3136,2558,2531,2119,2958,2717,3277,2228,3115,3858,2480,2782,2633,3114,2585,2809,2822,2773,3349]),(72651,[3927,4004,2955,4027,3589,2019,2523,2264,3121,2084,3472,3173,2784,3705,1684,2286,882,2192,1760,1985,2725,2510,3698,3627,1942,3713]),(61066,[3373,1417,2492,2854,1472,2536,1458,1849,3255,2240,2228,646,2315,3534,3199,3191,2471,1974,2680,1377,2492,2239,3182,830,3209,2553]),(64967,[2792,1579,1934,3661,2006,3145,2523,3165,2799,2454,3067,985,2042,3861,4495,3252,2558,1777,1922,1884,1532,2659,2810,897,1876,3292]),(63693,[1571,1847,1850,3713,2352,2542,2958,1210,2618,2560,2555,2146,1492,2546,2180,4212,2573,1884,1995,3847,3455,2889,1478,4270,1875,1075]),(74493,[2712,4605,2366,2722,2501,2960,3483,3552,2825,4758,2448,2545,1695,3060,2362,3537,2110,3482,2704,1885,2304,3831,1477,2202,4073,2294]),(63983,[2950,2246,3772,381,1909,1572,1810,3457,1552,3596,1827,2645,1729,3054,2626,1774,2230,2204,3113,2726,2988,2797,3542,3694,1669,2120]),(74116,[2341,2665,2630,1575,3610,3143,3186,1754,2304,1856,1761,3425,2784,2076,4191,4264,1098,3427,2914,3512,2567,3615,4070,2283,3472,3593]),(66987,[1992,2965,239,3182,3030,2252,1425,1950,1693,3860,2771,2613,3382,2679,2582,1165,3178,3986,3143,3675,1814,2087,3200,2688,2245,3191]),(69172,[4057,3323,3596,3164,2883,3583,1475,2205,2347,2330,2066,3579,2332,812,3870,2041,3615,2080,2139,2817,2013,2575,796,3180,3000,3294]),(69499,[1185,4044,3680,2998,2631,2537,2665,3442,2658,1846,2778,1921,3772,1618,2195,2527,3498,1598,2358,2841,1370,3175,4094,2678,3787,1603]),(67117,[1696,2771,1310,2834,3148,2672,941,1339,3125,3670,2325,2597,3649,2923,2371,1853,3393,4455,3292,2991,1555,1499,3016,2926,2088,2678]),(75411,[2322,1499,2882,2018,2288,3264,3138,2547,2494,3162,5357,2137,3821,2211,3217,2540,2900,2665,3153,1321,3633,3514,2766,4030,2936,3596]),(67413,[1079,3281,4075,2937,1785,2919,2898,3314,2215,1925,3033,1725,3789,2042,1289,2135,3156,1879,2441,4178,1500,2576,3163,2305,3366,2408])]
private def n2_1 : LNR := [(72464,[2265,2439,2601,3158,3088,2303,2768,3623,2816,2317,2548,2553,2315,2444,2853,2778,3543,2772,2833,2466,3242,2603,3025,3040,2744,3327]),(71773,[3876,3534,3577,4278,3160,1574,2699,2135,2869,2674,3400,3355,2415,3405,989,2513,1463,2171,2406,2136,2218,2967,3475,2826,1649,4009]),(63703,[3394,1230,1401,3479,2106,2781,1871,3237,2703,3167,2656,1273,2991,3076,3836,3362,2443,1649,1976,2034,1657,2624,2964,806,2382,2605]),(73585,[2180,2136,3485,1465,3491,2716,2904,1379,2237,1819,2315,3348,2706,2440,3783,4112,1396,3262,3125,4636,3436,2942,3697,1421,2792,4362]),(66090,[2309,2171,1371,3616,2394,2541,3170,1215,2624,3105,2829,2848,1305,2128,2166,4451,2792,1915,1760,3850,3245,2838,1982,4277,1799,1389]),(76808,[2376,4333,3072,2521,3480,3077,2259,3633,3051,4853,2826,1647,2037,3451,2250,3539,1987,3971,2928,2595,3684,3958,1432,1736,3425,2687]),(66113,[4174,2832,1366,984,2500,2870,3194,3809,3967,900,3627,2230,2648,1632,1726,3213,2559,3939,2457,2767,2223,2147,2351,2100,2083,1815]),(76697,[3265,1323,3150,2384,2128,3980,3317,1771,2610,3554,4689,2035,3957,1735,2470,1785,2950,2654,3595,2254,3659,3786,3011,4055,3402,3178]),(69229,[2041,2761,2011,2603,3932,3198,1756,1279,2247,3593,2864,2251,2297,3185,2842,1688,3430,4253,3921,3191,1348,849,3544,3316,2447,2382]),(64845,[1589,2228,3000,3437,2774,3671,3233,2877,2516,2366,1648,4492,2885,2054,2256,1777,2009,2767,3847,1305,3675,2541,2298,1159,1477,964]),(67603,[3748,3588,3811,2746,2584,3227,1550,2228,2218,1891,2274,2643,2736,1862,3607,1872,3157,1887,2493,2906,2889,1341,362,2985,3645,3353]),(67995,[1500,2750,1208,2609,3304,2308,1622,1516,2465,3560,3612,3173,2518,2906,2722,1241,3605,3991,3632,3500,1290,1646,3187,2569,3042,2519]),(80182,[3533,1756,3353,2780,2597,3744,4822,1965,3006,3805,3716,1905,4339,3088,3239,2086,3482,2586,3573,2168,3116,3499,2563,3779,2855,2827])]
private def n2_2 : LNR := [(71794,[2619,2316,2891,3022,3358,2925,2630,3457,2433,2651,2267,2252,2125,2497,2210,3055,3124,2929,2839,2675,3119,2195,2818,3097,3140,3150]),(72380,[3908,3659,2858,4432,3734,1695,2979,2022,3620,2701,2864,2751,2916,3378,1488,1864,1214,1858,1929,2184,3066,2908,3581,3185,1784,3802]),(69553,[4865,2517,1717,795,3511,2649,2854,4365,3991,1867,3950,2684,2399,1632,1720,2447,2567,2804,3360,3605,2055,3005,2585,2149,2312,1148]),(73389,[2496,2055,2886,1386,3710,2987,3411,1849,2788,1971,1308,3604,3737,2400,3844,3921,949,2719,2677,4344,2292,2890,3332,2359,3347,4127]),(64318,[1515,1632,2086,3111,2664,3063,1972,1246,2709,2177,3138,3062,1377,2524,2394,4088,2522,2246,1502,3526,2944,3644,1822,4493,2417,444]),(64309,[2549,2010,4075,1177,1973,256,3302,3790,1804,3375,1589,2407,2415,3245,3804,1628,2725,3250,1556,2380,2186,2449,2798,3752,1611,2203]),(70064,[1361,5087,3668,2234,2016,4031,3051,2795,2357,2164,2579,2030,3292,2054,1954,2980,3804,1395,1863,3426,2565,2522,4721,1767,2502,1846]),(75274,[2524,1610,2468,1800,2869,3559,3916,2293,2354,3860,4917,2446,4861,2126,2970,3008,3410,2620,2043,988,3827,2746,2720,3391,2705,3243]),(63568,[3663,3696,2636,2931,2052,2824,2095,2402,1451,1829,2709,3481,2355,1182,3538,1858,3327,2052,1859,2773,2140,1501,64,2431,2853,3866]),(68380,[1381,2221,2575,3785,2258,2924,3912,3232,2773,2326,2943,4257,2139,2454,3235,1438,1509,3114,4079,2047,3638,1610,2706,1472,3118,1234]),(69358,[4014,4075,2517,3755,2564,2529,2473,2266,1490,1543,2370,2816,2819,1325,4504,2326,3442,2414,3016,2028,2197,2687,862,3285,2897,3144]),(69749,[1756,2592,1566,2987,3378,3207,1108,1677,3087,3850,2796,2840,3237,3067,2607,1382,3641,3847,3607,3553,1431,1837,3074,3005,1645,2972])]
private def n2_3 : LNR := [(72003,[2442,2234,2405,2542,3008,2384,2778,3615,3048,2802,2697,2740,2157,2219,2643,2603,3105,2338,3283,2721,2867,2677,3051,3064,3090,3490]),(62655,[2383,1864,4147,833,1388,1100,2960,3407,1503,3233,2200,2232,1604,3066,3350,1919,2469,3891,1096,2340,2959,2150,3213,3708,1550,2090]),(72129,[4606,3071,2215,1470,2782,2749,3611,3571,4426,1354,3843,1942,2872,2242,2325,2686,3013,3875,2978,4013,2604,2200,2163,2045,2144,1329]),(74312,[2992,2036,3319,1970,4229,2215,3635,1645,1910,2145,1173,2835,3634,3125,3269,3942,1668,2966,2425,4169,3435,2428,3761,2026,4224,3136]),(72388,[2389,4169,2929,1711,2941,2941,3066,3197,2633,4972,2892,2307,1812,3496,1713,3307,1678,3492,3049,2042,2263,3803,934,1781,4128,2743]),(66585,[1302,2344,3312,3732,3055,3456,3210,3258,2700,1973,1818,4088,2721,2190,2964,1325,1693,3027,4079,1382,4046,2277,2142,1610,1428,1453]),(70785,[1327,4794,2935,2750,1595,3545,2561,3655,1594,1605,2722,1932,3693,2515,2218,2673,3098,1562,2741,3352,2423,3139,4700,2829,3092,1735]),(69617,[2416,2961,234,3213,2752,3746,1772,1807,2336,3718,2159,3061,2928,2531,2437,1685,3366,5146,2421,2646,1725,1847,3751,3564,2455,2940]),(66521,[954,4008,3696,3037,2307,2926,2660,3342,1393,1881,2534,1655,3621,2061,1449,2692,3495,1639,2732,3305,1443,3137,3563,2236,2642,2113]),(72164,[2271,2391,3742,3604,2641,3303,2112,3686,2984,2861,2545,4862,2914,2536,3091,1839,1728,2944,4172,1945,3464,2689,2752,2078,2157,853]),(67280,[3561,3438,3054,2191,3173,3058,1618,2112,2709,1649,1862,3402,2776,2270,4292,1089,3643,1306,1780,2718,2499,2443,734,3260,3843,2800])]
private def n2_4 : LNR := [(71043,[3058,2961,2657,2711,2110,2061,2363,2256,2901,2524,2459,3060,2747,2695,2260,2888,3608,2924,2809,2306,3401,3200,2904,2403,3100,2677]),(72905,[3447,3093,3211,3735,4088,2438,2092,2310,3345,1866,3919,3399,2279,4152,1760,1487,1437,2501,1441,2239,2249,3409,3513,3472,2700,3323]),(65501,[3491,1717,1746,3162,2072,3586,2116,2504,2287,3152,2839,1292,2465,3919,3930,2893,2963,1266,1863,1948,1982,2303,3780,812,3254,2159]),(69115,[3375,2819,3201,4009,3995,2236,3069,1985,3035,1807,3217,2902,2074,3782,1198,1539,1598,2375,1723,1927,2108,3255,3196,2977,2141,3572]),(66737,[1851,2375,1483,3053,2494,2802,2942,1625,3791,2136,1844,2223,2402,3129,3183,3195,2377,1696,1672,3672,3537,2907,1513,4596,2985,1254]),(75366,[2001,4128,2901,2087,2093,3711,2497,3371,2608,3925,3517,2302,1939,4123,2535,3439,1594,3531,3925,2259,2800,3957,976,2452,3173,3522]),(76445,[5378,3115,2334,2337,3381,2778,4161,3736,3183,1627,3129,1537,3595,2640,2910,2749,3267,3696,3590,3785,2475,3106,2123,2729,1450,1634]),(65061,[1642,3424,1277,2077,3610,2089,1659,1426,3224,3435,2357,2414,3620,2119,2810,2670,3017,3950,3624,1648,1029,1451,2949,3113,1653,2774]),(66451,[4026,3022,3758,3041,2452,3410,1810,2330,1792,2421,2137,3826,2759,930,3277,2357,3186,2005,1649,2679,1788,1506,196,2952,3337,3805]),(66503,[1663,2473,2736,4006,2961,3286,3183,3527,2608,2543,1679,4186,2670,1406,3068,1669,1655,2610,4031,1359,3958,2489,2637,1373,1459,1268])]
private def n2_5 : LNR := [(70558,[2664,1999,2836,2785,2453,2238,2528,2776,3070,2325,1962,3084,2529,3143,2078,2729,3553,2860,3117,2607,3126,3040,2573,2540,2994,2949]),(71790,[3223,3349,3575,3876,3860,2112,3001,2028,3280,1693,3652,2952,2001,4146,1885,1962,1655,2278,2039,1618,2043,2837,3406,3590,1851,3878]),(66128,[3914,1259,3033,3593,2199,2926,1990,2482,2857,3682,2605,1179,2392,2943,3825,2983,2796,1393,2392,2336,1930,2640,3254,749,2611,2165]),(74857,[2418,2497,2838,1801,3175,2889,3301,2000,2216,2158,1793,3818,3066,2623,4112,4500,1357,2996,3389,3702,1917,3541,3786,2201,2883,3880]),(63843,[1560,1877,1607,3037,2253,2319,2876,1887,3017,2730,3304,3136,2019,2468,1913,4016,2079,1378,1603,4140,3195,2117,1392,3841,2648,1431]),(68756,[2840,2921,4214,1000,1228,1912,1957,3922,2361,3667,2015,2991,2239,3057,3481,1888,1881,3098,1855,2982,3681,2058,3627,3638,1959,2284]),(78390,[2749,1518,3237,2427,2789,3504,3629,2302,2264,3518,5031,2587,4428,2275,2850,2862,3753,3013,2707,1577,3517,3355,2654,3575,2864,3405]),(67216,[2109,2968,714,2676,2881,3512,1598,1761,2741,4046,1778,3004,3727,2574,1973,1792,3361,4471,2534,2474,1168,1426,3478,3062,2146,3242]),(64812,[3624,4117,3021,2011,2644,3235,1518,1605,1648,1372,2456,3334,2256,1582,3560,2508,3777,1732,2780,1485,2548,1581,872,2989,3266,3291])]
private def n2_6 : LNR := [(73587,[2861,2679,2503,2952,2319,2532,2730,2870,3069,2674,2476,3508,2445,3141,2535,2537,3802,2346,2914,3289,3090,3040,2644,2562,2904,3165]),(65440,[3574,1150,2755,3577,2112,3243,1214,2762,2792,3014,2667,1290,1891,3536,3634,3631,2628,1654,2731,2267,1934,2164,3206,897,2540,2577]),(68081,[4011,2520,1777,1388,3382,2293,3967,3481,3809,1278,3907,2402,2209,2017,2358,2233,2734,3609,3324,3466,2050,1902,1991,1883,2510,1580]),(76935,[2686,2546,3270,2413,3844,2356,3346,1742,2596,2126,1286,3524,3659,2505,4391,4179,2057,3791,2649,3493,2488,3581,3667,2309,3630,2801]),(70963,[2180,3972,1836,1942,3294,2354,2845,3414,3301,4395,2402,2093,2048,2898,2080,3211,1536,2839,3184,1769,2467,4340,1207,2022,3977,3357]),(67092,[1190,4404,3604,2462,1845,3234,3420,2872,2446,2303,2658,2329,3170,1415,1618,2801,3501,1699,1910,2789,1465,2645,4204,1897,3097,2114]),(74977,[3075,1014,3493,2751,1052,3286,3931,1891,3052,3506,4249,1707,3702,1623,2483,2197,2474,3107,3813,2461,3265,3149,2794,3920,3195,3787]),(68518,[2471,3341,842,3163,2267,2158,1279,1975,2511,3905,2896,3368,4032,2651,2320,2325,3026,4517,3000,2908,1484,890,3219,3076,2186,2708])]
private def n2_7 : LNR := [(72282,[2863,2609,2651,2836,2311,2145,2652,2466,2960,2516,2364,3253,2506,2856,2359,3047,3914,2844,2942,2483,3170,3362,2896,2539,2986,2752]),(77358,[2216,3998,2745,2909,2896,2923,2494,4387,2765,4724,3304,2879,2018,3637,2369,3407,1790,3568,2503,2850,3165,3249,1707,2085,4013,2757]),(64030,[2854,2142,2949,457,2007,1501,2158,3506,2351,3171,1818,2319,2272,2977,3223,599,2514,2751,1425,2960,3196,3038,3223,3706,2385,2528]),(75416,[1992,2329,3482,2029,3576,2347,3659,1115,3208,2186,2661,3806,2581,2546,4595,3193,1649,3347,2854,4508,2611,2368,3534,1882,4011,3347]),(66700,[3564,3510,2529,2989,2461,3096,1967,2630,1264,1338,2534,3677,2942,1961,3739,2028,3174,2166,2173,1952,1974,2017,540,3244,3790,3441]),(65391,[1577,2223,2910,3497,2538,3775,3364,3172,2506,2549,1719,4463,3114,2012,2425,1579,1691,2438,3595,1586,4052,2299,2270,1218,1388,1431]),(69498,[855,4000,3498,2795,2166,2737,2577,3924,2091,1235,2492,1725,4015,3011,1906,2676,2995,1185,3886,3151,1461,2812,3691,2921,3388,2305])]
private def n2_8 : LNR := [(70356,[2519,2370,2484,2711,2303,2270,2480,2763,3040,2327,2705,3300,2567,2851,2306,3037,3822,2840,2491,2316,2858,3434,2584,2385,2507,3086]),(70663,[4105,3091,3344,3832,3503,1798,2825,1964,3369,2411,2943,3414,3053,3522,782,1722,1089,1881,2180,1991,2148,3078,3500,3333,2589,3196]),(67029,[3397,1282,1770,3627,2264,2822,2039,3344,2528,3144,3008,1815,2672,3617,4159,3869,2474,1437,2421,1186,2053,1753,3690,1471,3231,1956]),(63769,[2106,2119,1649,3244,2493,2565,2848,1243,3008,2898,2230,2467,2103,2339,1735,3873,2190,1482,1698,3640,3709,2636,1766,4312,2514,902]),(72965,[1918,3934,3354,1918,3577,3451,2732,3062,2435,4539,3173,1716,1431,4064,2172,3372,2157,3703,2532,2253,2982,3733,705,1791,3511,2750]),(63141,[3098,2208,3776,1187,679,1473,2991,3225,1424,3243,1744,2146,1690,2916,3229,1680,2318,3997,1375,2357,2876,2420,3163,3666,1944,2316])]
private def n2_9 : LNR := [(72225,[2524,2468,2488,3128,2315,2684,3242,2489,3219,2358,2532,2836,2087,3184,2710,2448,3850,2679,2776,2705,3006,3057,2885,2539,2793,3223]),(64651,[3032,878,2662,4119,2214,2502,1030,3045,2662,2977,2936,1315,2638,3450,3673,3436,2275,2022,1982,2014,2151,2393,2848,925,3283,2189]),(74269,[2785,2361,3304,2359,2815,2621,3682,1371,2345,1905,1273,2309,3510,2644,4023,3685,1027,3858,3001,4219,2947,3045,3280,2283,3705,3912]),(63821,[1787,2074,1863,3102,2240,2132,2142,1713,2427,2316,2412,2486,2734,3145,1483,4282,2553,1886,2396,3922,3589,3043,1019,4296,1421,1358]),(72779,[2051,4437,2690,2211,2609,2688,3243,3489,3128,4987,2381,2579,1600,3217,2399,3554,1901,3235,2648,1912,1854,4323,1229,1944,3544,2926])]
private def n2_10 : LNR := [(71494,[2311,2481,2759,2471,2437,3143,2879,2995,2715,2029,2562,2889,2414,3915,2288,2812,3486,2726,2625,2773,2821,2730,2532,2663,2856,3182]),(65264,[3014,1823,3862,1167,1698,630,3029,3817,1694,3665,1545,2595,2320,3255,3490,1351,2629,2827,2366,2595,2343,2709,2879,4009,2033,1919]),(69566,[4639,2618,1566,1286,3346,2672,2817,3823,4230,1088,3444,2222,2929,1784,2089,2498,2753,3834,2346,3901,2874,2998,2223,2012,2002,1572]),(73731,[2767,2221,2458,1974,3722,1761,3293,1766,908,2451,2389,3646,3185,2705,3589,3856,1792,2828,3580,4447,2786,3591,3594,1613,2851,3958])]
private def n2_11 : LNR := [(73340,[2645,2632,2502,2848,2483,2235,2445,3416,3379,2444,2282,3124,2605,2664,2424,3245,3374,2556,3201,2711,3176,2726,2942,2959,2943,3379]),(69636,[3436,3634,2856,3318,3993,1869,2693,1839,2826,2043,3639,3082,2298,3932,1551,1684,1484,1589,1828,2203,3389,2180,3682,3017,1726,3845]),(64505,[3113,1146,2241,3270,2216,2895,1517,3179,3209,3585,2957,1157,2702,2959,3887,3499,2267,917,2301,2582,2392,2144,2897,619,2144,2710])]
private def n2_12 : LNR := [(72961,[2593,2823,2669,2622,2924,2767,3193,3243,3123,2786,2434,2911,1927,2459,2593,3449,3437,2389,3200,2580,2811,2144,3088,3065,2680,3051]),(75634,[3512,3912,3729,4488,3720,1995,2640,2107,3845,2170,3668,2466,2483,3956,2295,2064,1310,2621,1910,2562,3312,2066,3630,3162,2241,3770])]
private def n2_13 : LNR := [(74192,[2661,2568,2582,2893,3030,3261,2620,3483,2606,2798,2326,2932,2522,2808,2456,3339,3543,2873,2203,2877,3448,2493,3011,2996,2878,2985])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2689 187998746 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2689 187998746 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2689 187998746 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,4,5,6,7,8,10,11,12,13,15,16,17]
private def cSh3 : List (List Nat) := [[11,0,0,2,3,4,5,7,8,9,10,7,11,10],[0,11,1,6,2,3,4,11,7,8,9,8,7,11],[0,1,11,3,4,5,6,8,9,10,11,11,10,9],[2,6,3,11,0,1,1,2,3,4,5,7,8,9],[3,2,4,0,11,0,1,6,2,3,4,11,7,8],[4,3,5,1,0,11,0,5,6,2,3,10,11,7],[5,4,6,1,1,0,11,4,5,6,2,9,10,11],[7,11,8,2,6,5,4,11,0,1,1,2,3,4],[8,7,9,3,2,6,5,0,11,0,1,6,2,3],[9,8,10,4,3,2,6,1,0,11,0,5,6,2],[10,9,11,5,4,3,2,1,1,0,11,4,5,6],[7,8,11,7,11,10,9,2,6,5,4,11,0,1],[11,7,10,8,7,11,10,3,2,6,5,0,11,0],[10,11,9,9,8,7,11,4,3,2,6,1,0,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(3,9,13,20000),(3,9,13,20000),(5,7,13,20000),(5,10,11,20000),(5,7,13,20000),(5,10,11,20000),(6,9,11,20000),(6,9,11,20000),(5,7,13,20000),(5,11,13,20000),(5,11,13,20000),(5,7,13,20000),(3,9,13,20000),(6,9,11,20000),(2,9,13,20000),(2,9,13,20000),(3,9,13,20000),(6,9,11,20000),(5,10,11,20000),(5,11,13,20000),(2,9,13,20000),(5,11,13,20000),(2,9,13,20000),(5,10,11,20000)],[(2,7,9,20000),(2,7,9,20000),(4,7,11,20000),(4,7,11,20000),(5,7,12,20000),(5,7,12,20000),(6,10,11,20000),(6,10,11,20000),(3,8,11,20000),(3,9,12,20000),(3,8,11,20000),(3,9,12,20000),(3,8,11,20000),(3,8,11,20000),(2,7,9,20000),(2,7,9,20000),(3,9,12,20000),(1,9,11,20000),(1,9,11,20000),(3,9,12,20000),(6,10,11,20000),(6,10,11,20000),(4,7,11,20000),(5,7,12,20000),(4,7,11,20000),(5,7,12,20000)],[(3,8,13,20000),(3,8,13,20000),(4,7,13,20000),(4,7,13,20000),(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(4,7,13,20000),(4,7,13,20000),(3,8,13,20000),(3,8,13,20000),(6,9,12,20000),(6,9,12,20000),(5,10,12,20000),(6,10,13,20000),(6,10,13,20000),(5,10,12,20000)],[(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(88494,[2115,2234,2455,2236,2602,1761,1968,2492,2070,2764,1972,2221,2174,2018,1977,2227,2340,2428,2306,2305,2453,2937,2279,2009,1993,2114,2171,2469,2503,2360,2246,1770,2336,1762,2217,1980,2438,2507,1413,1872]),(90677,[2037,2549,3093,2977,2135,2407,2661,2132,2450,2351,2258,2619,1536,1611,3680,2057,2336,896,1975,3945,2060,1944,939,1386,2377,2383,3445,2426,1799,1467,1767,2601,2462,3444,1115,2237,1940,2297,1736,3147]),(89106,[1416,2783,3853,3046,1605,2267,2671,2600,1781,1970,1658,2952,1502,2202,3492,1893,1247,2232,1897,2777,2183,1427,1154,2309,3504,2419,2852,1732,2383,1496,2124,2434,2213,3790,1220,1591,2531,2099,1299,2502]),(78718,[1391,1428,1207,1340,1872,2279,2490,3158,1873,1534,1914,2311,1600,2158,2452,2010,2336,2318,1210,630,865,2392,1234,2255,1572,2588,1396,1064,2453,3380,1037,1903,3001,2389,2653,2277,1865,2457,770,3656]),(83852,[2253,2770,1658,1001,1172,3175,1709,2647,3745,2683,487,1908,2045,1672,1161,981,1967,2018,2829,2007,2317,2109,1725,1930,2191,2087,2089,1819,2088,2547,2262,2249,2011,1651,905,1257,2884,3231,3754,2858]),(85907,[1363,2630,1052,1649,3052,1216,1357,2782,1588,2364,2651,2896,2873,2166,663,3001,2617,2282,1440,2286,2089,565,2207,2268,2126,1129,2655,3299,2372,2526,2993,2597,2203,3373,2158,1191,1494,1257,2800,2677]),(84425,[1945,733,2269,1581,2020,2491,2650,1330,1566,2049,2107,1721,1281,2671,2012,1237,1264,1994,2052,2603,2626,1959,2544,1527,1289,2466,3352,1716,2628,3111,3551,1893,3489,2164,2919,2449,2317,819,3094,936]),(89449,[2095,2320,1301,2077,1464,3000,1408,2456,1230,1978,3744,998,3140,1887,2445,2045,2723,1237,1671,1816,2420,2764,3281,2661,1852,3576,1819,2310,2154,1169,2376,3518,2086,2561,1457,3292,2356,3070,1860,1832]),(80677,[2978,1685,1974,1678,1349,2134,2724,2667,2102,1847,2457,1551,2304,2337,1887,1152,2956,3945,1009,3262,2358,2467,1519,1218,2218,2108,939,2405,787,1630,1161,2043,1010,2500,2921,2035,2313,1587,2288,1172]),(83427,[2757,3064,3603,1021,2108,1257,2443,950,3475,1450,3178,1049,2262,1888,2121,2215,2400,2315,3711,1526,1211,818,2877,2468,1914,1642,1100,2411,2094,1766,1483,988,2740,2691,2153,2283,3189,1240,1471,2095]),(77065,[1385,1867,1411,2767,3373,1985,2544,1742,2448,2581,1499,880,869,2415,1180,2963,798,1671,2412,1514,1708,2665,2841,2252,3378,2452,1980,2014,1377,1041,575,2454,2249,2081,1582,1660,1883,1326,2156,1087]),(83996,[2192,1826,1146,1890,1300,2337,1154,2279,424,1241,1884,1705,2206,1099,2335,2027,3299,1111,2950,1580,2997,2227,3209,2569,2508,3128,2001,2537,2143,865,2991,3443,1912,1937,1320,3458,2601,2509,1723,1933]),(79994,[2171,462,1963,3313,1388,2459,2502,443,984,2869,1778,2744,3243,2656,1668,1853,1641,2381,1845,2529,1414,1173,2851,2113,1959,590,1743,2562,2012,1589,2153,2487,1904,1162,2316,1736,2106,2841,1424,2967]),(79606,[907,1460,1525,2241,4083,1269,2943,1372,2180,1637,2156,1148,949,2377,2058,2139,626,1968,2381,1182,2169,2983,1615,2216,3523,1944,2764,2940,988,1586,1627,2570,1634,1777,2039,2158,1545,2689,2736,1502])]
private def n3_1 : LNR := [(84985,[2107,1765,2324,2010,2467,1692,2035,2217,2304,2170,2270,2286,2193,1883,1234,1724,2049,2710,2327,2443,2266,2684,1691,2568,1853,2189,2539,2230,1837,2304,2365,1720,2292,2202,1639,2187,2200,2228,1983,1798]),(88625,[1747,3147,2558,3148,2344,1845,1778,2209,3202,1852,1710,3331,2175,2846,1681,2915,2179,1741,825,2246,2501,2890,1945,1720,3316,1298,1529,1334,2213,1700,3697,2134,2614,395,2704,3490,2098,1287,2158,2123]),(81264,[2862,3023,2636,1914,2149,2592,643,2414,2668,2458,1057,2306,2807,1583,3265,2478,1425,1243,2116,1463,1947,1701,2098,3057,897,2784,2779,2704,448,3030,2167,1636,649,1753,2977,1260,1076,2434,1552,1213]),(80473,[1101,1385,1137,1251,1834,2619,2056,2269,1978,1819,2704,3950,1491,1492,2327,2779,2161,2934,1291,691,1736,2122,1798,2120,1827,3440,1491,939,2086,2498,1360,1186,2871,2442,2641,1224,2353,2126,1617,3327]),(86438,[2250,3073,1626,713,1352,3047,2475,2015,2819,3295,828,1288,2734,1508,2189,1456,1863,2428,3192,1570,3093,2111,1779,2276,2799,1706,1951,1267,2712,2879,1331,2179,2872,1422,1519,2016,1750,2765,3588,2702]),(89047,[1944,2659,1596,2393,2789,1147,1488,3151,1719,2407,2362,1548,2217,1866,1301,2957,2885,2933,1861,1960,1973,1239,2491,2298,1719,1210,1956,2906,2807,3306,2906,3519,1869,2665,2554,1099,1573,1129,3031,3614]),(82452,[2727,1014,1723,3375,1574,3112,2976,959,817,1995,2011,2456,2747,2797,1263,1521,1641,1655,1655,3261,520,1081,2309,3208,2303,1238,1529,2746,1400,2773,1357,1949,1832,1669,2428,2006,2872,3282,1986,2685]),(88533,[2093,2409,1160,2202,1348,2299,1694,2633,1315,1445,1974,1584,1998,2137,2098,1827,3592,1943,2237,1121,3033,1408,3473,3018,2290,3193,1875,2386,2000,1129,3162,2351,2134,2877,1563,3676,3164,3686,1437,1569]),(76375,[2276,1468,1710,1365,699,1275,2383,2790,1907,2069,1565,958,2335,2608,2593,2370,2166,3687,1040,3854,3001,2424,2813,638,1936,1741,1110,1571,1396,1505,1051,1770,843,2581,2151,2034,2212,1830,1497,1153]),(82609,[2365,2136,3871,596,1751,1635,2178,780,3550,1636,3192,1520,1815,2152,1710,2096,2811,1195,2847,1784,1764,1817,2755,1991,1947,1313,1356,2538,2635,1949,2108,2260,2137,2362,2736,1658,3615,1012,1016,2020]),(73191,[1897,1554,1758,1289,413,1469,2789,3247,1714,2039,1671,1738,2327,3126,2127,2553,1293,3219,1644,3180,2422,2576,1967,536,467,1481,1334,1809,1474,327,1294,2096,768,2354,1999,2293,1542,1773,1637,1995]),(86446,[2554,2700,1559,2013,1371,1708,2274,2218,263,1316,2875,1417,2352,2058,2147,2222,2695,1527,1476,516,3468,2000,2330,2169,1981,3132,3203,3281,2244,1465,1832,2591,2360,1931,1437,3627,2831,3501,2142,1660]),(79919,[2046,636,2061,4064,1344,2418,2302,933,1726,2408,1984,2189,3845,1882,1422,1471,2050,2515,1754,1904,823,1142,2771,2171,2469,650,2232,2256,2012,2333,1203,2569,2247,1201,2136,2005,2464,2259,1965,2057])]
private def n3_2 : LNR := [(86690,[2046,2098,2181,2541,2285,2636,2325,2386,2197,1771,2287,2191,1950,1894,1785,2013,2560,2410,2397,1899,2503,2446,2369,2120,2064,1706,1946,2466,2449,2090,2232,1659,2192,2200,2396,1312,2538,2522,2100,1528]),(83820,[2564,3023,971,620,1090,3230,2079,1862,3356,2219,1273,2232,2635,1534,1884,1333,1268,2513,3013,2587,2416,2407,1402,1925,2408,1508,2418,1530,2576,2541,2327,2418,2583,1583,9,1774,2251,2521,3483,2454]),(84728,[1755,2408,1432,1576,2558,738,1797,2857,1630,2173,3096,1365,1999,2619,536,2961,2720,2253,1797,2416,2495,643,2050,2103,2317,1775,2462,2991,3095,3229,2844,2992,1436,2626,2095,1092,739,1746,2213,3099]),(85022,[2506,791,2357,2279,2693,2572,2262,2248,1356,2363,2230,1433,1583,2926,2066,1100,1010,1700,1963,2411,1832,1747,1827,1230,1035,3729,2631,1848,3099,2997,3052,2281,3080,1745,2874,2279,2704,880,3160,1143]),(82492,[2875,3333,2043,1634,2485,3052,292,1399,2239,2194,1780,2760,2404,1991,3208,2572,1784,1650,2143,2179,2289,1758,2964,2518,1355,2879,3452,2267,1293,2464,1613,1857,842,1422,2848,1123,1332,1607,1437,1155]),(74356,[2352,792,2517,1576,1138,1311,2275,3106,2390,2389,1814,1004,2821,2135,1942,2542,2614,3149,930,3231,2774,2219,1340,923,1645,1840,1646,2155,1268,1410,813,1511,1411,1839,1373,2111,1886,1738,1398,1028]),(84224,[2314,2806,3728,422,2280,1091,2490,860,2981,2009,3151,1349,2830,2141,2143,2159,2414,1259,3179,1734,493,2351,2617,2234,1586,1798,1027,2920,2148,2086,1697,2372,2760,2596,2169,2067,2751,1529,1787,1896]),(78291,[1159,1931,704,2316,4075,2242,2191,1147,2392,2467,1642,994,1004,1979,1696,2042,1238,1831,2152,1918,1785,2910,1629,2284,2922,1422,2269,2866,788,1421,723,2479,1874,2700,2291,2742,2168,1766,2550,1582]),(81435,[2512,491,1954,3410,2110,2319,2183,863,1722,1944,1347,1847,3473,2439,2358,1663,2214,2404,2028,2445,683,547,2879,2880,2321,1114,2150,2053,2441,2134,1240,1752,1463,1253,2301,2308,2093,3333,1814,2950]),(85217,[2490,1304,2110,3886,2227,1487,2643,814,1194,2856,2546,2451,3178,2185,1659,2060,1826,2581,2469,2702,1126,1141,2258,2288,2042,1746,1640,1609,1682,2432,2086,2253,1139,985,2208,2374,3129,3482,2083,2846]),(76207,[968,1282,1172,2102,3765,1437,2256,1901,1597,2304,1284,1237,1258,1779,1462,1701,1797,1057,3594,1647,2238,2676,2321,2701,3522,2220,2089,1813,433,1586,1668,2120,1734,2204,1751,2270,2294,1279,2120,1568]),(79997,[1725,3103,3385,1143,1704,2088,2546,1705,2459,2153,2656,2045,2059,2597,1935,2239,1735,1850,3903,1029,1062,1542,2577,1819,0,1132,1233,2230,1811,631,1915,1991,2300,2608,2693,2554,1853,1342,1781,2864])]
private def n3_3 : LNR := [(88627,[2680,2291,2425,2272,2564,2393,1901,1985,1832,2677,2465,2096,2276,2537,2267,2087,2119,2094,2023,2016,2522,2992,2023,2338,2167,2316,1585,1977,2683,2001,1759,2066,1862,2371,2127,1823,2356,2075,2281,2303]),(87723,[2725,2911,3633,2832,2233,3258,2850,2983,1745,1911,2646,1879,814,1485,3026,1269,2375,2171,1295,3488,1642,1045,1343,2257,2942,1634,2646,2329,1356,887,2323,1892,3018,2472,1620,1764,1883,2433,1728,2980]),(84878,[1302,3924,2318,2893,2401,1523,2038,2467,2805,834,2152,2623,2404,2538,1383,2689,2214,1465,1140,2311,2259,1845,2393,1834,2781,1664,957,1221,2503,2032,2410,784,2021,811,2993,3699,2269,2005,2741,2232]),(84266,[1502,2865,2924,2672,2079,1861,2323,2653,3004,1370,1054,2506,1939,2047,967,3898,1913,1451,898,2459,2023,2405,2404,1785,2688,2429,1635,1577,2824,1972,2428,970,1548,1221,2169,3566,2436,1139,2333,2329]),(80066,[2491,938,1221,1734,1350,2246,2500,3724,1438,2085,2633,3327,1488,1260,2398,1712,2088,2227,2452,227,1567,2308,1944,1685,2353,2316,1273,999,1689,3021,2104,1346,2284,2268,2576,2552,1763,1485,1776,3218]),(80904,[1533,3363,1504,748,1095,2871,2357,2047,2587,2843,1375,2154,2918,2525,1430,1792,1028,2599,3625,1859,2637,1837,1525,1022,1334,1650,2192,1515,2181,780,2474,2426,1922,1481,1340,1553,2110,2843,2851,2978]),(88274,[2082,2222,1654,1851,2631,960,2339,2940,1418,2226,3078,1931,2702,2880,1441,3567,2195,2690,1216,1363,2811,976,1958,2207,2354,1387,3347,3986,2552,2976,2191,3176,2050,2087,1324,1525,1526,1249,2572,2634]),(88884,[1849,998,1775,1910,2074,2399,2436,2284,1893,2309,2265,2594,1111,3342,2812,1424,2215,1704,2771,3031,1505,2094,2412,1361,1310,3223,3053,2848,3358,2565,2707,1413,2775,1762,2737,2672,1969,1607,3563,754]),(85317,[2044,1936,1368,1933,1076,1804,1423,2104,1428,1837,1696,1772,2124,1740,2059,1593,3357,1896,1665,892,3153,2091,3322,3101,2079,2851,2497,2595,2673,697,3092,2610,2146,2574,1651,3344,2832,3632,1225,1405]),(78277,[2092,1812,1881,1903,832,1107,2136,2250,2001,1620,1677,1348,2074,2745,2616,2352,2438,3276,996,3373,2900,2859,2437,658,2043,1267,1509,1249,884,2285,1666,2600,1871,3021,2242,1454,2117,2017,1884,785]),(84714,[2435,2405,3749,591,2335,1148,2810,770,3185,1895,2923,1529,2162,1412,2064,2321,2550,1909,3698,1568,685,2161,2826,2353,1605,1604,1234,2516,1680,2120,2294,2474,2653,2757,2251,2244,2758,1632,1466,1942])]
private def n3_4 : LNR := [(86360,[2605,2133,1861,2736,2638,2084,2107,2397,2339,2214,2272,2094,2106,1978,2108,2280,1742,2620,2210,2145,2332,2175,2353,2394,1998,2126,1882,1738,2529,2230,2126,1419,1729,2410,1636,2441,1896,2630,2030,1617]),(88985,[1594,2509,4079,2924,1704,2419,2170,3215,1675,2367,1466,2585,686,1414,3132,2145,1923,1895,2202,3260,2193,1106,1760,2005,2778,2148,3039,2061,2458,1370,1160,2889,2792,2911,1775,2528,1463,2586,1914,2685]),(83477,[1095,2599,2942,2639,1250,2294,1480,2666,2634,1129,2315,2691,2171,2111,1296,3117,1632,1212,1011,2209,1937,3162,2265,1733,2779,1198,2062,1849,2839,2242,1775,1642,1439,727,2740,3599,2474,1403,3058,2061]),(82122,[2357,3811,2282,1911,2184,2351,1014,1983,1892,2529,1429,3035,2788,3079,2476,2142,1490,2366,2911,1336,2254,1979,2386,2356,83,1609,3083,2267,500,1280,2102,2071,1393,1969,3041,2309,1273,1624,981,2196]),(82604,[2689,1792,1230,1408,2010,1463,2636,2714,2314,1399,2640,3201,1531,3068,2880,1611,1977,3042,696,106,1613,2433,1970,1764,2149,2943,2070,1696,2357,2596,1458,1829,3187,1661,2151,1673,1594,1981,1571,3501]),(89004,[2653,2871,1738,723,1290,2893,2856,2439,3051,2816,262,2193,2655,2735,2147,1390,3017,2003,3086,1843,1872,2558,1689,1630,2840,1900,2321,2266,2540,2599,2487,1521,2636,2038,1019,1953,1645,2676,3925,2228]),(91510,[1603,2164,1262,2134,2216,1324,1797,2773,1521,2947,2650,1587,2446,1908,1686,3812,2962,2596,2573,2348,2207,1363,1520,3236,2614,1698,2596,2756,2585,2819,2875,2134,2038,3413,3010,1492,1674,866,3128,3177]),(84073,[3117,815,1804,3555,1246,1919,2276,65,1390,2721,1879,2921,3324,2833,1760,2359,1621,1310,1861,2502,1241,1485,2070,2143,2417,1065,2000,2030,1572,2741,1328,2578,1959,2140,2493,1955,3400,3448,2261,2469]),(86427,[2735,2542,1072,1479,1599,1994,2378,1727,1473,2283,2375,1862,2204,547,1901,2382,2831,1533,1755,1587,2175,2476,2072,1973,1818,3194,2573,3066,2469,1149,2976,3597,2061,2245,1994,3441,3299,3139,1184,1267]),(74716,[1778,1406,2046,1678,1669,1173,2466,2350,2440,2037,1798,1061,2776,2105,2391,2352,3642,2688,1285,3692,3141,2133,1331,1037,1299,2176,817,1729,836,1642,1176,1989,1733,1746,1653,1498,1843,1727,1250,1127])]
private def n3_5 : LNR := [(86684,[2771,1659,2290,2537,2216,1996,2142,2090,2608,2088,2469,2086,2342,1886,1957,2528,2157,1794,2347,2280,2459,2667,1853,2337,1912,1650,2489,1835,2678,1889,2329,1686,1954,2441,1737,1920,2251,2306,2121,1927]),(87665,[1404,2340,3777,2032,1941,2634,3010,2840,1208,2156,2504,2656,1427,1124,3665,1349,2091,1187,1826,3834,1760,1809,1393,2015,2967,1930,2672,1822,1844,1609,2118,2909,1893,2666,2043,1655,1776,2602,2232,2945]),(85699,[1700,1505,2235,2322,2016,1452,2722,1733,1215,1475,2559,1377,1866,3559,2220,886,1321,2295,2196,1728,2641,1852,1844,1104,1335,2852,4169,2226,2806,2613,2399,1617,3501,1801,3219,2578,2205,2247,3006,1302]),(84600,[3059,2903,2392,1999,2112,2865,453,2427,2533,1716,1160,2925,2452,2399,2940,2569,2498,1950,2859,1996,1570,2263,2180,2195,1660,2602,2995,2804,1155,3035,1974,1958,986,1666,2512,2136,184,2005,1697,816]),(85493,[1948,1019,969,1519,1106,1959,2019,2312,2794,2010,2763,3044,784,1838,3002,3011,2563,2811,1611,1491,1484,2993,1870,2614,2442,3693,2000,1806,2050,2643,1722,1127,2515,1913,2795,1499,2418,1831,1878,3627]),(81214,[1855,2910,949,791,1508,2380,2120,2438,1907,2565,724,2190,2452,1551,1700,842,2325,1876,3962,2189,2493,2510,1928,1801,2710,1768,2195,1419,2092,2238,2250,1860,2115,1206,950,1297,3032,2242,3157,2717]),(75958,[1066,1818,1290,2259,3927,1295,2592,968,2555,2470,2022,1057,1318,2318,1893,2213,684,1514,2108,860,1704,3181,1786,1916,3685,1966,1911,2552,934,1474,2030,2556,2165,2299,1321,1945,1153,2285,1580,1288]),(81336,[2584,833,1514,3266,1473,2749,2971,506,1439,1784,1807,2332,3388,3001,1670,2019,1795,1822,1944,3360,763,787,2098,3243,2139,1844,1379,2619,1837,2568,1051,2364,1833,1198,1611,1980,2406,2847,1808,2704]),(86603,[2559,1971,1189,2038,1386,2614,1361,2397,1123,1746,2582,990,2155,1231,1920,2147,3005,1877,1521,985,3011,2178,3139,2650,2030,3490,1751,2630,1818,646,3073,3318,2281,2573,1787,3332,3035,3058,1876,2130])]
private def n3_6 : LNR := [(88662,[2642,2133,1949,2199,2986,2044,2359,2274,2078,1832,2368,2061,2359,2383,2144,2076,2031,2436,2279,2562,2351,3061,1986,2596,1979,1878,2144,2039,2501,1885,1931,1638,2219,2210,2239,2011,2028,2486,2156,2129]),(89957,[2200,2477,1398,2250,2568,1004,1248,3211,2412,2401,2290,2410,1777,3135,1210,2823,3548,2513,1953,2175,1296,1126,1977,1912,2462,1630,2320,3423,3203,3117,3246,3185,2151,2789,1918,1510,844,2152,2519,2174]),(84590,[2046,1537,1973,2717,1742,2421,2350,1724,1455,3150,2199,805,1813,2617,2257,1475,1784,1756,2251,2280,1786,1921,1280,1900,1436,3452,2702,1567,2793,2910,3238,1132,3381,2605,2808,2440,1903,693,3015,1276]),(78753,[2858,2553,1524,1909,2142,2446,551,2276,1118,1686,1439,2733,2837,1915,2341,2068,1776,1023,3722,2075,2401,2044,1906,2661,2068,2496,2707,2408,362,2579,2662,1501,878,1651,2653,1950,1218,1189,860,1567]),(77376,[1236,1670,1119,1197,1656,1837,2547,2869,1502,2032,2593,3518,2336,2487,2529,2488,1231,2734,2497,574,1275,2088,1916,1106,868,2127,1618,1010,2090,1653,1579,1872,2541,2588,2556,2219,1415,2109,845,3249]),(83828,[2346,2520,4094,1058,2185,2031,2213,1241,3352,1362,3165,1537,1946,2795,1884,2057,2895,1528,3255,1562,2034,1091,2112,2665,1284,1266,905,2691,2016,2082,1446,2015,3474,2239,1642,2385,3025,1376,1221,1833]),(76365,[559,1094,1556,2214,3980,2351,2055,1245,2710,2587,2167,1185,940,1545,1884,1738,1291,2493,2253,1068,2464,2018,1439,2496,3263,1771,1521,2646,1127,1517,1478,2776,1349,1760,1946,2756,1516,1860,2398,1349]),(80773,[2928,773,2087,3807,2128,2070,1962,519,1451,2238,1286,2046,3502,2699,2225,1746,2357,1935,1854,2294,715,664,2830,2489,2150,1534,1921,1264,2444,1682,1711,2392,1133,1555,1447,2062,2560,2912,2355,3046])]
private def n3_7 : LNR := [(82310,[2534,2297,1923,2297,2254,1998,1917,1688,1683,2040,2122,2124,1521,1755,2207,2026,1938,2280,1778,1999,2513,2799,1993,2179,1762,1785,1668,2385,2899,1871,2272,1841,1864,1994,2139,1477,2348,2118,1948,2074]),(86315,[2113,2440,3873,2966,1674,1728,2412,2268,1598,1881,1815,3336,1506,1427,3538,1590,2239,1349,2008,2678,2548,1269,1249,1826,3138,2111,2582,1434,1764,1245,1900,3005,2779,3255,1417,1228,2014,2497,2569,2046]),(87761,[990,3501,2881,2583,2223,1722,2316,1779,2833,1975,1856,3160,2877,1896,1602,2944,2254,1627,800,2320,2173,2890,1903,2129,2611,1933,1163,943,2380,2473,3010,2079,1620,870,3060,3866,2027,1845,2857,1790]),(82128,[1385,2850,2457,2463,2133,1583,2033,2186,3157,724,1303,2284,2450,1662,1290,3075,1855,903,1104,2496,2659,2250,1521,2626,1963,2228,1136,1685,2243,2260,2928,1683,2606,688,2319,3682,1708,1413,2586,2551]),(84960,[2059,957,1098,1351,2105,2358,2502,2330,2575,1789,2499,3654,1638,1631,2671,2809,2563,3339,1513,664,1563,2344,1905,1795,2169,3191,1961,1023,1778,2902,1798,1824,2961,2221,2499,1963,2203,1965,935,3855]),(86540,[2164,2898,1220,701,1420,2818,2302,1881,3308,2933,1013,1319,2389,1864,2531,1581,2518,2065,3043,2464,2869,2189,1870,1958,2567,1696,2580,1623,2705,2556,1345,1791,2406,1046,1321,1630,2183,2974,3837,2962]),(89454,[1564,2334,1732,1613,2708,1440,1847,3513,1614,2565,2680,2242,2109,2340,674,3559,2759,2591,1890,2415,2111,615,2366,2523,2345,1659,2705,3247,3122,3147,2262,3030,1338,2847,2296,990,1625,1720,2446,2871])]
private def n3_8 : LNR := [(86231,[2520,2057,2278,2295,2754,1979,2487,1918,1737,2117,2017,1907,1886,1750,2144,2831,2060,2485,2237,2185,2411,2830,1937,2205,1838,1922,1841,1862,2573,1882,2415,2046,2130,1958,2394,1959,1809,2706,1839,2030]),(84010,[2522,2349,3451,2303,2231,2597,2492,2568,1566,2386,2563,2703,428,1707,3202,1492,2562,951,1720,3289,2260,880,1179,1893,2842,1917,2529,1791,1868,728,1827,3106,2770,1692,1536,2023,1472,1829,1976,2810]),(83520,[778,2862,2515,2983,2097,2358,1079,2118,2950,1390,2369,2902,2466,1638,1434,2371,1879,1254,941,2586,2565,2642,2499,2114,1955,1990,837,2044,2570,1806,2241,1478,1992,975,2217,3659,1577,1637,3087,2665]),(81814,[2874,3115,2153,1808,2127,2124,1390,2256,2621,2535,1082,2349,2013,1955,3066,1886,1609,1147,1739,2077,2875,2022,2244,3031,873,1958,3534,2382,603,3743,2258,1165,580,1626,2909,1783,1380,2067,1121,1734]),(80055,[2088,772,1144,1243,1577,1804,2201,2898,2433,1528,2898,3648,1496,1459,2460,2145,1624,2216,1953,673,1092,2697,2134,1836,2078,2455,2134,723,2206,3005,1270,1663,2289,3034,2150,2526,1328,2250,1348,3577]),(82387,[1817,2819,871,422,997,3474,2453,2718,3193,2314,1318,1849,2380,1663,2189,2058,1316,2101,3005,2337,2136,2158,1350,2202,2150,1145,2448,1567,2968,2121,2669,1748,2397,1096,534,1158,3222,3220,3097,1707])]
private def n3_9 : LNR := [(83232,[2283,1426,2268,2386,2456,2406,2348,2224,2011,1387,2214,1912,2001,2011,2216,2248,2226,1903,2235,1685,2368,2260,1870,2204,1670,1888,1564,2081,2620,1849,2507,1880,1568,2467,2100,1915,1681,2489,2376,2029]),(78867,[1732,2677,3575,2842,1390,1829,1987,2227,1354,1968,2224,2759,1013,1381,3305,1209,2036,1546,1274,2650,1677,1062,1206,2396,2755,2542,2344,1565,1877,887,1709,2402,2698,2571,1017,981,1659,2024,2288,2229]),(85902,[1618,867,2547,1730,2506,2343,1858,1655,1776,2612,2402,1533,1557,2527,1375,564,1256,2381,2354,3157,2256,2190,2318,1871,832,2999,3536,1208,3149,3095,3258,2186,3600,2207,2862,2728,1786,1574,2392,1237]),(81922,[2811,2935,2688,1744,2211,3148,525,2437,2634,2034,1332,2729,2417,2038,2640,2770,1550,1640,2282,1341,1934,1989,2432,2556,1021,2029,3423,2143,484,2957,2151,2208,974,1446,3210,1110,1390,2488,1230,841]),(83790,[1535,1510,1236,1482,2072,2204,2453,3221,1971,2114,2120,3275,1414,2090,3400,2119,1755,2756,1523,508,1234,2797,1729,1835,2132,3002,1555,1084,2756,3434,1232,2211,2665,2292,2236,2057,2692,2264,355,3470])]
private def n3_10 : LNR := [(83932,[2585,1672,2454,2348,2581,1930,1911,1885,1876,2061,1916,2071,1985,2032,2171,2257,2246,2208,2125,1766,2572,2901,1821,1978,1877,1775,1722,1885,2669,2326,2436,1908,1972,2392,1692,1723,1731,2532,2091,1849]),(89901,[1889,2479,1696,2097,2898,2138,1795,3451,1627,2430,3157,1826,2076,2362,911,3485,2789,3244,1359,1735,2106,536,1826,2588,2252,736,2862,2991,2611,3161,2704,3261,1881,2782,1957,1596,1887,1215,2896,2609]),(89858,[1953,1414,2437,2226,3003,2638,2230,2267,1811,1980,2452,1289,2187,3308,2161,845,1337,2466,2581,2667,1559,1648,1940,1293,1372,3718,3144,1300,2994,2753,3509,2295,2808,2006,2637,2655,2906,1562,3357,1150]),(85426,[3697,3698,2144,2109,2688,2943,942,1788,2127,2234,1932,2732,2216,2487,3110,2216,1903,1952,2260,2037,2608,1788,2466,2254,1709,2002,3166,1866,799,3012,2169,2156,909,862,3190,1753,1453,1550,1056,1443])]
private def n3_11 : LNR := [(87178,[2074,2453,1939,2858,1941,2450,2576,1865,2381,2249,2194,2039,2123,1786,2212,1935,2614,2285,2352,2096,2324,2670,2740,1842,1975,2198,1832,2326,2437,2176,1949,2109,2015,2374,2425,1360,1985,1788,2326,1905]),(84049,[2278,2259,3612,3220,1545,1806,2036,3105,2337,2060,2307,1869,1291,816,3186,1362,1488,1384,1410,3027,1486,1500,808,1917,2589,2418,2620,2825,1594,892,2201,2338,2641,2341,2289,1621,1963,2031,2560,3017]),(84422,[794,3485,2436,2119,2701,2304,1396,2093,2200,910,2066,3241,3380,1978,1116,2665,2312,897,1154,2884,1734,2259,2230,1417,2722,2872,1505,1919,2348,2156,2114,555,2300,1896,2482,3375,1483,1910,3013,2001])]
private def n3_12 : LNR := [(87261,[2305,2597,2133,2786,2497,2347,2090,1933,2004,2290,2205,2510,1921,1844,2032,2017,1975,2521,2272,2321,2488,2633,2706,2047,1869,2741,1583,2309,2433,2025,1825,1694,2001,2349,1851,1711,2004,2140,2107,2145]),(86565,[1976,2172,3611,2551,1480,1823,1880,2697,1745,2238,2212,2643,1839,1088,3389,1445,1920,1847,1923,3028,2631,1154,767,2704,3838,2220,2751,1966,2265,849,1978,1815,3042,2894,2522,1607,1741,2306,1557,2451])]
private def n3_13 : LNR := [(84032,[2266,2183,2149,2490,1927,1878,1982,1938,2082,2104,2008,2376,1992,2325,1684,1381,1823,2301,2375,2131,2728,2716,2392,2410,2068,2147,1869,2229,2475,2330,2169,1785,1866,2602,1351,1988,1947,1607,1912,2046])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 40 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2100 176400000 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2100 176400000 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2100 176400000 cN3 5 9 = true := by decide
private def cP4 : List Nat := [1,2,3,5,6,7,9,10,11,12,13,15,16,17]
private def cSh4 : List (List Nat) := [[11,0,1,6,2,3,5,11,7,8,9,8,7,11],[0,11,0,5,6,2,4,10,11,7,8,9,8,7],[1,0,11,4,5,6,3,9,10,11,7,10,9,8],[6,5,4,11,0,1,0,2,3,4,5,7,8,9],[2,6,5,0,11,0,1,6,2,3,4,11,7,8],[3,2,6,1,0,11,1,5,6,2,3,10,11,7],[5,4,3,0,1,1,11,3,4,5,6,8,9,10],[11,10,9,2,6,5,3,11,0,1,1,2,3,4],[7,11,10,3,2,6,4,0,11,0,1,6,2,3],[8,7,11,4,3,2,5,1,0,11,0,5,6,2],[9,8,7,5,4,3,6,1,1,0,11,4,5,6],[8,9,10,7,11,10,8,2,6,5,4,11,0,1],[7,8,9,8,7,11,9,3,2,6,5,0,11,0],[11,7,8,9,8,7,10,4,3,2,6,1,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(2,7,10,20000),(2,7,9,20000),(2,7,9,20000),(2,7,10,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,7,12,20000),(5,8,13,20000),(5,7,12,20000),(6,10,12,20000),(6,10,12,20000),(3,10,13,20000),(3,10,13,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(2,7,10,20000),(2,7,10,20000),(6,10,12,20000),(3,10,13,20000),(3,10,13,20000),(6,10,12,20000),(2,7,9,20000),(2,7,9,20000),(5,7,12,20000),(0,7,13,20000),(0,7,13,20000),(5,7,12,20000)],[(2,7,8,20000),(2,7,8,20000),(5,7,11,20000),(5,7,11,20000),(6,10,11,20000),(6,7,13,20000),(6,7,13,20000),(6,10,11,20000),(6,10,11,20000),(6,10,11,20000),(2,7,11,20000),(2,7,11,20000),(2,7,8,20000),(2,7,8,20000),(5,7,11,20000),(6,7,13,20000),(2,7,11,20000),(2,7,11,20000),(5,7,11,20000),(6,7,13,20000)],[(6,7,12,20000),(6,8,13,20000),(6,8,13,20000),(6,7,12,20000),(3,10,11,20000),(3,7,13,20000),(3,10,11,20000),(3,7,13,20000),(4,9,11,20000),(4,9,11,20000),(5,8,11,20000),(5,8,11,20000),(3,10,11,20000),(3,10,11,20000),(6,11,13,20000),(6,11,13,20000),(6,7,12,20000),(3,7,13,20000),(3,7,13,20000),(6,7,12,20000),(6,8,13,20000),(5,8,11,20000),(6,11,13,20000),(6,11,13,20000),(5,8,11,20000),(6,8,13,20000),(4,9,11,20000),(4,9,11,20000)],[(7,9,13,20000),(7,9,13,20000),(7,9,13,20000),(7,9,13,20000)],[],[(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(52768,[1750,1776,2212,2370,1684,1968,1446,1613,2431,1709,1950,2377,2470,2216,2084,2575,1645,1994,2287,2069,1918,2162,1930,1902,2010,2220]),(51494,[1816,3081,1340,1270,1766,2182,1092,1511,2584,2759,1528,1190,2436,2389,3522,1931,2265,2472,1021,1704,1836,1023,2242,2817,1838,1879]),(55494,[1565,2928,1480,929,1526,3013,2156,2319,1961,2196,2447,1924,2237,2585,814,1872,2075,1692,2880,1768,1744,2320,1740,3064,3201,3058]),(51426,[1592,3438,1289,2801,2843,1424,1600,2513,1683,1728,2125,2934,778,2307,1865,1859,1389,2057,1725,1411,1676,2516,3145,1029,1680,2019]),(52057,[1385,2151,2503,2591,1627,3214,2974,2551,2169,880,1515,2047,1899,1916,1402,1684,1287,2492,2130,1944,2826,1582,2499,2882,1328,579]),(58511,[2738,1577,2507,1196,2918,2097,2533,2563,2434,1987,1330,3122,2351,1679,2873,2301,2331,730,1703,2664,2487,3160,2986,2640,1697,1907]),(46938,[1836,1144,711,2585,2757,2586,1969,1421,1065,2363,2272,2163,1645,833,1687,2093,1929,1212,2395,2646,1576,1408,1450,2245,544,2403]),(52613,[1450,986,1430,2139,2319,1788,2943,1321,1281,2113,2243,1845,2276,2912,2422,2133,2390,2312,1817,2812,1344,2020,2239,1538,3906,634]),(48495,[2081,1908,2881,1177,999,1858,1525,2003,1810,3129,1800,2848,1438,409,1808,1492,2049,3008,2132,1746,969,2811,1613,1546,2364,1091]),(52236,[2334,1558,2658,2573,837,1850,2693,2881,1009,2993,962,1828,2000,2562,2442,1985,1748,1523,1967,1949,1684,999,2632,1542,1901,3126]),(56329,[3241,2481,1891,2883,2546,1417,2102,2173,3575,2016,1654,2115,1658,1451,1937,837,2090,2343,2714,3202,2497,1106,1339,1554,2841,2666]),(54636,[2756,1630,3012,2597,860,2066,2674,2505,1023,2906,1860,1687,2282,2980,1727,2309,2291,1641,1738,1902,1922,1227,3042,1479,1713,2807]),(48516,[2368,1376,2344,1781,980,1812,1393,2462,1907,2027,2625,1594,2246,0,1892,1237,1904,2859,1671,1704,1127,2927,2423,1990,2224,1643]),(53027,[1653,706,1329,1681,2640,1873,2911,1103,1875,2258,2376,1716,1668,2899,2321,2441,2097,2610,1992,2656,1633,1850,2615,1419,3755,950])]
private def n4_1 : LNR := [(50973,[1170,1970,2109,2390,1909,1611,2019,1972,2306,1918,1716,2196,2201,1892,2267,2337,2118,1525,2130,1912,1781,2082,1488,1795,2132,2027]),(49051,[1817,3376,1873,953,1795,2648,1632,1338,2460,2765,1864,1619,2076,1817,3172,1650,1900,1966,773,1331,2244,709,1837,2050,1903,1483]),(47894,[2382,1484,1030,2249,2318,1959,2312,1013,1040,2258,2494,2670,1750,1276,1371,2573,1501,1478,1801,2615,1462,1064,1532,2862,857,2543]),(53406,[1780,3297,1002,2666,2615,961,1150,2222,1683,2051,2261,2698,1459,2479,1455,2410,1470,2390,2117,1496,2100,2689,3410,1542,1882,2121]),(52451,[1277,1990,2260,2645,1644,2772,2613,2299,2172,745,1219,2135,2061,1808,1313,1913,2053,3023,2455,2043,2661,1387,2544,3097,1264,1058]),(56439,[2204,2545,2665,1992,1646,2286,2293,1790,1334,754,3476,1815,1664,2460,3405,2379,1721,2816,2122,2896,2451,2898,1019,1595,1450,2763]),(50917,[2565,901,2252,1606,3338,2231,2045,2338,2335,1808,1766,2241,2449,3035,1129,1588,2711,2926,1589,388,1877,2085,618,1428,1376,2292]),(48694,[1917,229,1450,2302,1900,2248,2217,592,1715,1842,1709,1688,1133,2974,2429,908,2159,1686,1975,2313,2299,2259,2711,1446,3137,1456]),(49838,[2375,1724,2313,2152,891,1533,2132,2035,1923,2705,2494,1753,1805,472,1820,1215,2615,2770,1612,1893,1115,3360,2079,1904,1994,1154]),(53167,[2383,1434,3099,2251,1183,2013,2586,2887,1409,2642,1589,1396,2086,2381,2144,2454,1926,1835,1815,1852,1726,1169,3108,871,1680,3248]),(54029,[3665,2332,1674,2766,2455,1364,1702,2486,2609,1478,1469,1426,2414,1234,2196,1359,1520,2127,2777,2721,2064,1182,1369,2072,3087,2481]),(55744,[2441,1479,2627,2517,1177,2268,2322,3290,1245,3001,1567,1797,1964,2564,2324,2874,2360,2116,2062,2088,1933,1022,2732,1239,1974,2761]),(51728,[2104,1551,2550,2062,935,2122,1777,2627,2107,2638,2930,2723,2041,599,2147,784,2115,2528,1579,1713,1021,2781,2126,2392,2329,1447])]
private def n4_2 : LNR := [(50534,[1925,1680,1927,2347,1420,1835,1877,1801,2148,1624,2099,2164,2476,1766,1984,2418,1883,1425,1784,1770,2259,2011,1695,1826,2395,1995]),(55472,[2410,2712,2539,2094,1489,1863,2461,1388,1091,1494,2793,1545,1757,2815,3032,2054,1653,2532,2593,2411,2670,3361,852,1953,1290,2620]),(48470,[1880,1609,1169,2462,2952,2616,2470,870,1344,2692,2452,2501,1235,859,1668,2176,1914,1055,2500,2453,1524,1338,1379,2242,844,2266]),(51721,[1583,2870,977,2298,2759,1466,910,2515,1614,1557,1934,3142,1179,2246,1932,2578,1348,2545,2094,1247,2251,2201,3060,1125,2192,2098]),(57816,[2340,1589,2486,655,2959,1740,1808,2702,2331,1924,1571,3027,3082,2102,2972,2043,2196,894,1784,3335,2251,2935,2796,2526,1822,1946]),(55028,[3248,2332,1979,3038,2174,1551,2432,2131,3455,1840,954,1644,1325,1356,2480,925,1750,2337,2814,2759,2239,1232,1604,1669,2985,2775]),(49230,[2226,952,1991,1611,2892,1712,2161,2647,2723,1250,1996,1876,2272,3008,1322,1338,3079,2538,1399,698,1522,2097,779,1456,1081,2604]),(52739,[1368,968,1915,2103,2808,2070,2338,872,1390,1819,2122,1516,2161,3074,2368,1603,2394,2483,1804,2872,1631,1991,2765,1577,3636,1091]),(54414,[2361,2041,2781,2285,1161,1575,1524,2040,1704,2486,2413,2861,2056,690,2165,1808,3049,3273,1730,1762,614,2926,2236,2909,2348,1616]),(52732,[2061,503,1394,2021,3094,2221,2557,2668,2606,2394,1590,1743,2063,2516,1668,2377,2283,3183,1052,832,2309,2603,919,1940,1579,2556]),(56134,[2874,2574,2262,3195,2562,1001,2147,2076,3529,2303,2113,1566,2125,1802,1623,1136,1489,2278,1948,3365,2043,1463,1673,2036,2548,2403]),(53942,[2530,1528,3042,1894,932,1767,1801,2980,922,3049,1653,1784,1933,2527,1519,2798,2533,2288,2183,2305,2690,914,2758,1199,1604,2809])]
private def n4_3 : LNR := [(52210,[1915,1988,2268,2520,1837,1841,1797,1736,2485,1966,1743,1874,1808,2022,1907,2732,2363,1356,2100,1893,1971,2276,1801,2052,2140,1819]),(51720,[2350,3261,1364,1511,1914,2563,1821,1296,2641,2558,1674,1098,2671,1690,2936,2027,2672,2289,1017,1676,2218,1211,2450,1685,1441,1686]),(52379,[1832,2507,1780,807,1485,3226,1561,2048,1598,1776,2117,1942,1969,1980,650,1709,2434,1535,2131,1826,2262,2439,1889,2375,3328,3173]),(52711,[2376,3126,734,1325,1510,2523,2327,1483,2911,2556,2178,1416,2475,1946,3022,2360,2422,2234,1209,1372,2319,1303,2253,2141,1605,1585]),(50647,[729,1804,2181,1959,1640,2442,2033,2258,2151,1449,976,2233,1698,1930,1207,2132,1655,3230,2352,2403,3449,1411,2139,2846,1367,973]),(57538,[1940,1598,2150,1219,2920,1952,1949,3089,2477,2709,1919,2463,2351,1840,2830,1584,1965,835,1916,3001,2896,3043,2546,2670,1693,1983]),(52352,[2438,2617,2350,1670,1623,2218,2550,2338,951,1252,2590,1316,1658,2360,3035,2250,1666,2103,2491,2498,2432,2967,460,1296,1467,1756]),(49577,[2053,936,901,2199,2934,2512,2625,1443,1310,2481,2335,2111,1285,1126,1938,2731,1816,1786,1800,2598,1161,1397,1542,2607,1293,2657]),(53941,[2383,1741,2674,2111,1251,1901,1326,2025,1925,2818,3071,2351,2282,622,1743,1716,2684,3310,2156,1947,1029,2963,2447,2247,2113,1105]),(56940,[2181,1696,2916,2737,1347,2451,1989,3295,1219,3084,2093,1926,2303,2758,2261,2622,2231,2026,2107,2334,1777,915,2855,1206,2006,2605]),(56816,[3072,2623,2149,2278,2414,1384,2249,2163,3555,2053,1985,2550,1614,1815,1850,1202,1861,2506,3123,2983,1999,780,1116,1972,2922,2598])]
private def n4_4 : LNR := [(52379,[1892,2054,2459,2476,1940,1917,1699,1916,2454,1927,1873,1823,1921,2176,2090,2718,2105,1484,1952,1871,1558,2099,1713,2251,2261,1750]),(51350,[2441,3181,1031,1964,1465,2430,1693,1228,2415,2861,1391,1612,2393,2159,3201,1345,2925,1855,986,1499,2578,1436,1961,2031,1635,1634]),(53665,[1257,2732,1972,1369,1701,2807,2244,1849,1660,1622,1937,1908,2269,1726,712,1836,2707,1637,1823,1782,2258,2302,2085,2647,3387,3436]),(49745,[1312,3149,1145,2162,2964,821,1189,2742,1738,1339,2052,2710,1203,2075,2052,1940,1485,1927,1900,1237,1795,2234,3013,1353,2000,2208]),(50228,[1171,2120,1672,2392,1496,2470,2426,2711,1827,902,1193,2218,2521,1933,1296,2069,1822,2577,2278,2356,2761,1516,1938,2708,1364,491]),(57151,[2190,1066,1660,1124,2783,1845,2308,2908,2615,2755,1666,2436,2330,1786,2579,2639,1478,1553,1185,2738,3212,3114,2187,2697,2183,2114]),(51091,[1815,2253,2294,1702,1229,1666,1813,1726,1364,1012,2783,1119,1251,2488,2792,2166,1819,2554,1768,3009,2898,2852,1009,1733,1519,2457]),(52154,[1408,1114,1865,1566,2755,2116,2285,1333,1104,2309,2035,1691,2069,2938,2655,1611,2269,2247,2714,2322,1734,1768,2399,1465,3603,779]),(49744,[1864,1371,2210,1432,940,1711,1674,2826,2165,2648,2722,1735,1718,744,2090,1294,2164,2908,2357,1551,935,2911,2047,2309,2000,1418]),(50981,[1907,1233,2378,2174,659,2017,2281,3193,1704,2561,2051,2169,1880,2506,1879,2342,2167,1257,1968,2308,1934,722,2710,522,1561,2898])]
private def n4_5 : LNR := [(50924,[1432,1851,1895,2322,1573,1589,1952,2004,2660,1826,2162,1824,1965,2012,1906,2508,2253,1381,1928,2075,1854,2084,1897,1914,2017,2040]),(50861,[1423,3059,2279,867,2050,2906,2413,1625,1532,1518,1417,1694,2295,1707,529,1751,2302,1713,1877,2103,1473,2309,1923,1703,3268,3125]),(47561,[2624,1216,765,2607,2689,2188,1305,1991,922,1856,2247,1218,2440,1005,1662,2306,1384,1667,2122,2584,1049,1349,1823,2989,1172,2381]),(55383,[1812,2493,856,2714,2754,1552,2305,2841,1695,2117,2268,2797,1317,2249,2067,2962,1147,2889,946,1086,2272,2659,2845,1666,2718,2356]),(50429,[1019,2395,2780,2079,1751,1838,2870,2079,1927,1143,1452,1908,1494,1864,1229,1609,1534,2565,2075,1853,3310,1279,2255,3428,1555,1138]),(55624,[2255,1825,2406,657,2849,1148,2483,2543,2093,2360,1129,2677,2883,1439,2262,2511,1888,1334,1947,2929,2730,3050,2476,2248,1746,1756]),(51060,[2427,1032,1933,1484,3081,1620,1880,2629,2650,1695,2222,1946,2424,3345,1416,1216,2971,2551,1932,591,1868,2077,872,1931,1131,2136]),(52239,[2404,1243,1624,1939,2156,2080,2923,1206,1364,1838,2617,1753,2343,3148,2193,2104,1679,1827,2301,2194,1555,2017,2080,1808,3450,393]),(48916,[1977,1489,2919,1604,1249,2054,1432,2462,2488,2903,2535,1935,1403,652,1734,1220,1322,3000,1871,1815,684,2984,2328,1712,1977,1167])]
private def n4_6 : LNR := [(52504,[2172,1982,2253,2362,1755,2227,1614,1850,2490,2026,1832,1701,1617,2273,1738,2696,2041,1598,2049,2087,1804,2471,1978,2174,1971,1743]),(55656,[2176,1320,2164,1358,2399,1449,2341,2434,2513,2403,1912,2719,2876,1957,2277,1778,1273,1041,938,3162,2862,3115,2514,2487,1881,2307]),(52195,[2064,2378,2352,1323,1402,905,2409,1563,1115,1424,2500,1478,1456,2467,2662,2566,1952,2688,2435,2848,2807,2605,1068,1680,1566,2482]),(49115,[2057,1674,1681,1942,3445,2187,1825,1151,800,2884,2437,1627,1750,1246,1653,2115,1678,1546,2812,2191,1252,1363,1765,3035,783,2216]),(49966,[2558,3051,881,2384,2741,1331,1292,3176,978,1479,1772,2039,1432,2208,2029,1907,1009,2030,2279,942,1566,2523,2753,1675,2121,1810]),(54865,[2147,1511,3285,2439,1232,2009,2001,3025,1524,2758,2494,1605,2399,2286,1753,2495,2342,1821,1878,2044,2250,757,3249,809,1772,2980]),(57721,[3316,2567,2211,2917,2725,1525,1856,2199,3234,2417,2020,2046,1582,1503,1929,1030,2177,2184,3125,2722,2705,1177,1392,1880,3026,2256]),(51637,[2635,688,1873,1938,2788,1833,1861,2072,2647,1546,1894,2329,2328,3299,1563,1376,3150,2918,1457,404,1912,2347,1005,1992,1209,2573])]
private def n4_7 : LNR := [(52607,[2123,1991,2576,2178,2001,2276,1498,1978,2555,1812,2494,1736,1546,2373,1849,2292,2008,1588,1817,2146,1848,1936,2079,2122,2062,1723]),(51088,[2137,3253,1081,1520,1513,1773,1567,1210,2325,2936,2268,1353,2739,2342,3053,1414,2563,2138,970,1555,2305,1152,2110,2683,1598,1530]),(54283,[1412,3026,1429,775,1550,2799,2549,2397,2086,2038,2080,1935,2315,2343,359,1938,2636,1343,2830,2259,1380,2455,1894,2420,3019,3016]),(55820,[1924,2418,1361,1249,1414,2904,1954,1703,2066,2325,2124,1632,2410,2302,582,2090,2025,1761,3047,1753,2176,2795,2226,3000,3229,3350]),(49709,[1358,2210,2702,2088,1691,2024,3426,2134,1853,756,1335,2030,1591,1553,1513,1924,1801,2490,2149,1453,2915,955,2342,3230,1328,858]),(59216,[2947,1710,2653,896,2842,1818,2284,2340,2110,2211,1590,3300,2795,1888,2690,2276,2487,856,1849,2814,2691,3080,2866,2635,1718,1870]),(55922,[2195,2717,2439,1806,1420,2224,2636,1681,1222,1131,3118,1642,1733,2499,3421,2391,1669,2586,2860,2544,2626,3355,812,1446,1192,2557])]
private def n4_8 : LNR := [(53084,[2192,2224,2303,2393,1999,1973,1955,1951,2328,2185,1843,1523,1798,2359,1862,2615,2030,1527,2240,1769,1659,2430,1883,2324,2083,1636]),(51427,[2457,2831,1440,781,1437,2741,2122,1234,2793,2500,2508,1390,2667,2059,2859,2312,2036,2124,1427,965,2207,843,2739,1882,1494,1579]),(54475,[1520,2756,2192,1172,2105,3474,2105,1981,1651,1981,2179,1396,2677,1737,578,1726,1931,1776,2449,1862,2234,2413,2284,1912,3268,3116]),(54806,[1937,3147,1008,2589,3006,996,1646,2052,1904,1570,2398,3364,1270,2209,1807,2476,1676,2438,2316,1045,2362,2384,3300,1497,2219,2190]),(52256,[1265,2122,2825,2305,1833,2393,2127,2069,1798,1161,1163,2532,2392,2166,1120,1687,1614,2931,2750,1926,2988,1264,2473,3245,1351,756]),(55144,[2667,1490,2352,581,2996,1889,1777,3123,2232,1502,1271,2438,2443,1708,3087,1875,1998,791,1684,2838,2439,2802,2745,2692,1940,1784])]
private def n4_9 : LNR := [(53373,[1470,1829,2310,2557,1972,2005,1685,1967,2484,2011,2059,1747,2287,2011,2296,2394,2130,1662,2527,1505,2037,2278,1912,2088,2103,2047]),(52700,[2011,3119,1455,1096,1730,2721,1718,1571,2225,2777,1959,2109,2715,1838,3565,1825,2468,2506,1596,1220,2492,802,1871,1960,1824,1527]),(48495,[2179,1257,1231,2488,2958,3079,2018,1204,1688,2236,2286,2392,875,874,1804,1865,1955,1011,2598,2397,1417,1409,1896,2148,835,2395]),(53017,[1851,3003,844,2459,2632,1010,1704,2602,1783,1406,2141,3103,1202,2459,2157,2038,1865,2360,2348,1282,1630,2416,3233,1541,1845,2103]),(51252,[1352,2194,2375,2829,1461,2732,2998,2049,1962,817,1275,2432,2244,1824,1367,1718,1558,2262,1805,2257,2937,1498,2312,2888,1347,759])]
private def n4_10 : LNR := [(52142,[1538,2172,2258,2347,2068,1852,1901,2362,2458,2224,2200,1660,1982,1985,1978,2481,2253,1364,2102,1743,1864,2027,1487,2057,2056,1723]),(57063,[2238,2615,2627,2390,1662,2386,2314,1466,1514,968,3601,1517,1729,2618,3068,2310,1759,2419,2209,2848,2852,3119,1245,1651,1382,2556]),(49508,[1814,1172,1132,2240,2990,2609,1984,1141,1316,2336,2835,2250,1829,933,1755,2139,2010,1432,2737,2505,1746,1160,1991,2306,719,2427]),(53166,[2013,3385,1026,2794,2847,1262,1522,2526,1240,2000,2361,3047,1229,2449,1788,2125,1383,2008,1814,1198,2109,2297,2900,1453,2336,2054])]
private def n4_11 : LNR := [(51386,[1708,1953,2668,2062,1927,1855,1396,1664,2160,2116,1593,2316,1975,2179,2112,2480,1600,1835,2126,1834,1826,2000,1574,2200,2112,2115]),(49759,[2208,2916,1298,1364,1311,3153,1681,1213,2860,2555,1776,1970,2572,2275,3038,1240,1674,2143,981,1669,2064,1203,2095,1430,1432,1638]),(53225,[1510,3258,2130,1283,2310,2861,2377,1543,1753,1598,1514,1572,2499,1978,434,1871,2447,1776,1521,2557,1368,2646,2201,2204,2831,3183])]
private def n4_12 : LNR := [(50835,[1446,1906,2419,2413,1879,1824,1767,1790,2414,1730,1788,2077,1995,1831,2314,2413,2112,1347,2077,1697,1797,2017,1735,1902,2185,1960]),(52074,[2036,3191,1026,1768,1522,2652,1547,945,2722,2878,1708,1498,3202,1956,2943,1903,2256,2298,1248,1813,2553,1589,2287,1472,1475,1586])]
private def n4_13 : LNR := [(51729,[1371,2010,2440,2239,2251,1660,1880,2123,1922,2202,1912,1744,2543,1921,2214,2247,1781,1698,2240,1576,1943,1870,1511,2131,2325,1975])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1536 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 2359296 2019 105985386 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 2359296 2019 105985386 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 2359296 2019 105985386 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,2,3,5,6,7,9,10,11,12,13,15,16,17]
private def cSh5 : List (List Nat) := [[11,1,1,2,3,4,6,7,8,9,10,7,11,10],[1,11,0,5,6,2,4,10,11,7,8,9,8,7],[1,0,11,4,5,6,3,9,10,11,7,10,9,8],[2,5,4,11,0,1,0,2,3,4,5,7,8,9],[3,6,5,0,11,0,1,6,2,3,4,11,7,8],[4,2,6,1,0,11,1,5,6,2,3,10,11,7],[6,4,3,0,1,1,11,3,4,5,6,8,9,10],[7,10,9,2,6,5,3,11,0,1,1,2,3,4],[8,11,10,3,2,6,4,0,11,0,1,6,2,3],[9,7,11,4,3,2,5,1,0,11,0,5,6,2],[10,8,7,5,4,3,6,1,1,0,11,4,5,6],[7,9,10,7,11,10,8,2,6,5,4,11,0,1],[11,8,9,8,7,11,9,3,2,6,5,0,11,0],[10,7,8,9,8,7,10,4,3,2,6,1,0,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(2,7,9,20000),(2,7,9,20000),(3,8,12,20000),(3,9,13,20000),(3,9,13,20000),(3,8,12,20000),(4,7,12,20000),(4,8,13,20000),(4,7,12,20000),(4,8,13,20000),(6,9,12,20000),(6,9,12,20000),(4,7,12,20000),(4,11,12,20000),(4,11,12,20000),(4,7,12,20000),(3,8,12,20000),(4,8,13,20000),(1,8,12,20000),(1,8,12,20000),(3,8,12,20000),(4,8,13,20000),(2,7,9,20000),(2,7,9,20000),(3,9,13,20000),(6,9,12,20000),(2,9,12,20000),(2,9,12,20000),(3,9,13,20000),(6,9,12,20000),(4,11,12,20000),(1,8,12,20000),(2,9,12,20000),(5,12,12,20000),(4,11,12,20000),(5,12,12,20000),(2,9,12,20000),(1,8,12,20000)],[(2,7,8,20000),(2,7,8,20000),(5,7,11,20000),(5,8,12,20000),(5,8,12,20000),(5,7,11,20000),(6,10,11,20000),(6,10,11,20000),(3,10,12,20000),(3,10,12,20000),(6,10,11,20000),(3,10,12,20000),(3,10,12,20000),(6,10,11,20000),(2,7,11,20000),(2,7,11,20000),(2,7,8,20000),(2,7,8,20000),(5,7,11,20000),(2,7,11,20000),(2,7,11,20000),(5,7,11,20000),(5,8,12,20000),(5,8,12,20000)],[(6,7,12,20000),(6,8,13,20000),(6,8,13,20000),(6,7,12,20000),(3,7,13,20000),(3,7,13,20000),(4,9,11,20000),(4,9,11,20000),(6,7,12,20000),(3,7,13,20000),(3,7,13,20000),(6,7,12,20000),(6,8,13,20000),(6,8,13,20000),(4,9,11,20000),(4,9,11,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(120755,[4389,3828,3474,4649,4497,4241,4969,5358,4507,4904,4424,4154,3750,4017,5368,4912,5070,4233,5727,4766,4926,5027,4867,4892,5739,4067]),(119929,[5640,1913,5187,3566,4568,6612,5649,5233,5734,3491,5402,2779,4614,5829,4845,4240,2195,5295,5546,5728,4629,6035,4831,2183,2890,5295]),(122907,[4656,2324,6201,3795,4994,5858,3562,5507,6752,4059,5486,2481,5304,7318,6418,4874,3409,4737,4894,5484,5420,6461,3180,3579,2782,3372]),(114029,[4930,6191,5032,2692,5165,4671,6787,1717,4535,4771,3908,3903,5949,5379,7091,3829,3530,3151,5139,2357,3487,2775,5451,3627,5607,2355]),(125632,[4293,3136,6258,4747,7011,4132,4951,5213,3516,4338,4747,5888,4842,3363,6207,6592,6408,4353,2967,6744,1826,3218,5795,5389,3573,6125]),(113578,[1904,4715,4123,5125,3128,4080,3710,1585,6549,3094,6382,3719,4623,4003,2647,7014,4496,5381,5205,5961,4484,3180,3823,4833,5438,4376]),(120419,[2663,4650,5027,4903,2967,4905,1221,3866,3796,5681,5673,6491,5996,3866,6396,3482,4725,3978,5024,3264,6304,6113,6558,2560,4297,6013]),(115615,[3131,5158,3662,5054,5402,3453,4814,7055,5372,3878,3139,6409,4544,3429,4802,5628,2364,7210,2503,2745,6344,3449,3741,3704,4460,4165]),(108595,[2246,5928,4525,4160,4775,4469,5457,4009,2223,4112,454,3838,4873,3820,2525,3050,4518,5072,5429,5821,2652,7248,3434,5216,3758,4983]),(120318,[6059,5635,4285,8772,4593,4542,4601,4890,4260,4987,5160,3326,3248,5523,5269,1571,5738,5846,5243,4127,3316,2906,1709,3993,4639,6080]),(112979,[5976,3334,3492,3343,2169,4486,4514,3902,3006,4762,3281,5792,2933,7547,2586,4300,6360,4264,2970,5898,6648,3166,5590,3923,4254,4483]),(120623,[3794,6346,4614,5161,3940,5540,5397,8343,5710,3522,2464,7668,4855,3782,3695,6016,3201,5337,4723,2949,5115,3259,4201,2998,4294,3699]),(113027,[5803,4046,5756,6007,4345,6659,4229,4239,1846,5108,6761,3681,4226,2464,3594,5553,3029,3590,2349,3058,4198,5724,3447,6907,4769,1639]),(118662,[5834,3446,2650,4667,2507,3397,6320,3117,4485,7099,2976,5498,4724,6934,4008,5178,5065,4204,2490,6179,5842,3780,4758,6361,2562,4581])]
private def n5_1 : LNR := [(121208,[4641,3976,5189,4309,4595,3574,4392,5608,3854,4309,4725,4070,4623,4890,4930,4520,5539,5051,5145,4587,4748,5036,4271,4373,6155,4098]),(107868,[6330,4858,2593,4127,4898,3106,2018,4326,6921,2826,4184,4538,4345,3117,4218,2980,5711,3609,3951,4785,2623,5037,5168,4869,3989,2741]),(122545,[5567,6471,5786,4422,7809,3198,4354,4808,4934,4853,4474,3906,1931,5507,3583,4980,3739,2085,4067,3221,6407,5983,4448,4891,4323,6798]),(119535,[2563,3576,3811,4989,3345,4611,3883,3520,3754,5416,5674,6434,6386,3112,6076,3988,5742,3357,4084,2915,6041,7197,4923,3709,3914,6515]),(117187,[4813,5673,5273,3346,5334,5045,6668,1714,5374,5040,3672,4100,5307,4895,6989,3509,3929,3597,5406,3029,3820,2721,5560,3426,6178,2769]),(115344,[2695,5267,4958,4337,2514,3431,4699,2277,5377,1990,6701,5840,3657,4557,3675,5449,2804,4178,5203,6806,4562,3578,3452,5522,6407,5408]),(117817,[5947,3281,2119,4708,3278,4048,4876,3407,2541,5006,3130,5722,4212,7524,3889,5628,5490,4477,3309,6447,7092,3066,6164,4452,3982,4022]),(108634,[5676,3513,4387,4697,4852,6996,3620,3609,1816,6295,6120,3863,2897,1951,2664,5661,4105,5402,3399,2894,4414,4322,3464,4606,4843,2568]),(117942,[2002,4866,3708,4897,5627,4437,5660,7164,6481,3684,3474,5616,4417,3609,4373,4095,3877,7105,2018,2538,6380,3309,5074,4609,4700,4222]),(113581,[2565,5068,5466,3923,4796,5494,4446,3915,3407,4918,778,4813,5212,4569,2758,2487,4374,5192,5928,6269,2861,5613,3374,6481,4125,4749]),(120045,[6196,4820,4328,7994,3515,3970,3697,4019,4936,5960,4690,3542,3222,4644,5780,2789,5235,6491,5941,3991,3702,2793,3196,4449,3442,6703]),(117819,[2104,6693,3688,4021,4872,4845,4719,4639,3588,7195,1359,3642,5465,3949,3008,4902,4308,5538,5430,6864,3442,7246,3981,4001,3995,4325]),(121242,[3658,4881,3836,5612,4789,5485,6604,7300,6024,2550,3419,7105,4584,3927,3766,5549,3939,5922,4724,2545,5739,3629,4588,2964,4422,3681])]
private def n5_2 : LNR := [(116152,[4719,4443,4650,3938,3430,3280,4237,5521,3401,4424,4573,4437,4708,4729,4498,5279,5032,4864,4551,4570,4516,4790,4346,3496,5417,4303]),(109088,[1808,4742,5832,3791,2615,3482,4514,2741,5768,2527,6945,5182,3014,4000,3533,4804,3877,3490,4995,5962,4893,2716,2243,6443,4897,4274]),(123048,[5600,5510,4950,4278,7506,2977,4293,4419,4857,5173,4004,3853,2809,5620,3234,6067,3527,2349,4894,3201,5982,5604,4066,5269,5898,7108]),(119017,[2991,5240,3980,5379,3105,5604,3571,3620,4012,4693,5690,5118,7144,3126,5496,3478,6474,2281,4104,2937,5785,6599,4417,4104,3584,6485]),(121018,[4344,2112,6672,4680,6247,4103,5500,5248,4022,4322,5033,5149,6204,3808,4406,5927,5337,4064,3390,5119,1542,1793,6291,5065,3637,7003]),(123424,[5850,5150,3935,8693,4233,4895,4520,3984,3870,5868,5419,4008,3538,5357,5240,3255,4767,7107,6955,3727,3259,2704,2859,3396,4786,6049]),(117713,[5329,2500,2106,4282,3985,4395,6483,4166,2898,4906,3590,5032,3683,6439,4430,3164,5376,4037,5332,5690,7721,2911,6464,5910,3554,3330]),(112752,[6177,2959,5515,6108,4748,6700,3351,4095,2456,5451,4515,4993,3785,1989,4347,5907,2256,4375,2492,4160,4615,4935,3577,5740,5391,2115]),(120912,[3368,4874,3382,5659,3112,5184,6165,6788,7099,3164,2854,5062,4554,3341,3705,5096,3424,6835,3336,2299,5036,4422,6283,5173,5456,5241]),(119034,[5520,3564,1592,4166,4068,5655,4958,3137,3875,5410,3024,4889,3638,6121,3646,5277,6069,4395,4177,7038,7089,2512,6771,4281,3755,4407]),(122109,[4689,5937,5174,8492,4597,3670,4978,5334,4203,6119,5688,4428,2278,6013,5264,1323,4290,6579,3367,5343,4073,3643,3691,3301,4424,5211]),(117530,[2390,5878,5376,3257,5635,5260,4713,4142,3120,4919,1331,4568,4754,3993,3477,3474,4550,6072,6871,6457,3285,6500,3838,5082,3838,4750])]
private def n5_3 : LNR := [(125436,[5722,5251,4965,3660,3926,5049,5221,5475,4871,4999,4750,4224,5131,4073,4577,4355,5298,5053,4342,4985,5085,4568,4194,5449,5304,4909]),(115208,[5833,4548,1903,3416,6284,4000,2847,5236,6490,4526,5688,6453,4619,3555,3199,2633,5006,3649,5526,5376,2985,4960,4965,3721,4591,3199]),(116291,[4288,2012,3836,2950,5548,6213,4693,5230,5389,3774,5377,1877,5216,5677,6326,4682,2837,5160,5020,5281,5232,5470,3355,3587,2569,4692]),(113979,[5827,4504,2400,4060,6306,3513,2939,4680,6140,3847,6396,5145,5661,4515,2718,1957,4580,4640,4478,4040,2545,5240,5229,5256,4637,2726]),(110676,[4201,5649,4988,2610,4221,4053,5397,2636,5245,5372,3088,4041,3620,4612,7340,4109,4949,3643,4072,3227,3052,3629,5095,2642,6136,3049]),(123775,[3786,4494,4971,5416,5240,4757,4581,6009,3344,4361,5609,3879,4935,4557,5355,6264,4910,4039,3659,5560,1330,3129,7646,6009,4152,5783]),(118256,[2704,4302,4436,4973,2768,3479,6242,2737,6947,4407,6350,5457,3467,4331,3554,6989,4485,4097,5338,5631,3888,4299,2548,6035,4394,4398]),(125458,[4735,5913,4889,4462,6822,3562,3569,4837,5275,5874,4063,3090,3068,5392,2788,6731,4599,3177,6144,3432,5931,5649,5317,4168,5497,6474]),(115340,[3547,5547,4668,5825,3311,4019,5054,7488,6149,3344,3057,4938,5000,3328,3659,5347,3359,5514,4555,3115,5834,3650,5571,2815,3198,3448]),(113274,[2831,5051,5324,3862,4548,5162,4160,4126,3243,4534,0,5604,4939,4732,3185,3323,3585,5624,5291,5985,2817,6801,3485,5940,4292,4830]),(123410,[6280,5241,4664,8134,4383,4791,3449,4007,4492,5322,4561,4667,3180,5328,5483,3403,5019,6634,6115,4886,3548,2691,2967,3545,4634,5986])]
private def n5_4 : LNR := [(120762,[5083,5359,4591,4055,3903,4178,4321,5950,3959,4942,4980,3398,5394,4112,4812,4328,5142,4754,4247,4935,4791,4479,4096,4806,5505,4642]),(111316,[5960,3163,3151,3107,5418,2988,2570,4912,6369,3921,5190,6498,4999,4303,3294,1906,4817,4412,3985,4876,2816,5298,5420,4292,4794,2857]),(117861,[4561,2292,3798,2567,4475,6499,5102,5535,5269,3921,5314,3086,3764,6190,6664,4621,2084,5262,4499,5399,4456,6241,3306,4389,3226,5341]),(120968,[2879,4757,4810,5898,2552,5709,2822,3706,4051,4143,5455,5921,6317,4261,5398,4023,6182,2413,4487,2542,5252,6908,5855,4295,4200,6132]),(117561,[5390,6627,5037,2812,4049,4056,6560,1996,4832,6440,4165,4417,5107,5876,6696,5583,4237,4088,4756,2829,2909,3619,4589,3511,4577,2803]),(120342,[3760,3686,4509,4103,5389,5686,4048,5076,4140,5418,5131,3889,3918,2967,4370,6664,5651,4537,4991,5937,2404,1969,7589,4451,3295,6764]),(113804,[1527,4538,5460,4875,3629,2519,5213,3448,5175,3303,7243,4185,4143,4162,3780,5283,3731,3866,5677,5993,5576,3442,3875,5689,4556,2916]),(111922,[6599,3467,5529,6317,4259,5955,3587,3668,2197,5261,4855,4348,3435,2370,3835,5408,1998,4193,3951,3958,4370,5114,4614,5503,5050,2081]),(116340,[3662,6221,3717,5926,4306,5555,4586,7426,5976,2786,2455,6228,5844,3876,3990,6298,3127,5287,4386,2493,5521,2162,3888,3499,3638,3487]),(110772,[2572,6262,4026,4179,5782,4822,4885,2991,2577,3467,1772,3496,5409,4245,2997,3256,4957,6439,4733,5190,3445,6398,3846,4809,3256,4961])]
private def n5_5 : LNR := [(123607,[5584,4968,4449,3855,4000,4564,4654,5342,4257,4018,4501,4330,4866,3958,5173,4908,5071,5189,4553,5234,4961,4767,4279,4800,6265,5061]),(114652,[4820,2920,3675,3144,4305,6580,4399,5565,5384,3326,5024,2401,4365,6353,5927,5665,2764,4552,4549,5311,4402,5975,3165,2768,2102,5211]),(119805,[5786,5079,5931,3545,6351,2787,3957,4560,5417,5027,4001,4129,2930,5553,2472,5413,3820,2995,4797,2394,6078,5298,4501,4798,4931,7255]),(124044,[2508,4640,4550,4907,3401,4821,3659,4395,3803,6487,6032,5909,6760,4022,5348,3794,6218,3418,4391,3530,5924,6674,5380,2940,4346,6187]),(111297,[4484,6137,4412,2449,3730,3835,5320,3002,4663,6381,3879,3306,4844,4951,6971,4115,3097,3778,5324,2452,3338,2702,5800,3943,5419,2965]),(121468,[4159,3917,6040,4450,5483,5647,4825,6313,3712,4817,5380,4831,3759,4433,4873,5316,5213,2944,3352,6319,1674,2335,6960,4861,4080,5775]),(120020,[5340,4317,2046,4818,4435,3955,5656,3804,2265,5199,3817,5958,4383,7399,4129,4904,5474,4040,4174,6484,7171,3445,5149,4210,3553,3895]),(106934,[5889,3186,6139,5074,4313,5793,4053,3898,1275,5404,5720,4250,4028,2315,2847,5036,3335,4399,3213,2886,4986,4690,2861,4810,4744,1790]),(119306,[3046,5506,4680,5414,3697,5676,5237,7728,6754,3731,3076,5743,4691,3960,3567,4955,3838,6017,3255,2641,5828,3227,5378,4174,4032,3455])]
private def n5_6 : LNR := [(125832,[5326,5333,4774,4250,5020,4923,4219,5302,4555,5020,4802,4133,5761,4281,4988,4668,5017,4822,4968,5562,5552,3921,3795,4863,5357,4620]),(117632,[3540,4472,5383,4663,5454,4211,4698,6201,3595,6104,5596,3807,4034,4018,4858,4505,4315,4181,1623,5993,1796,2594,6398,5326,3725,6542]),(115303,[1579,4220,5721,4696,3048,3135,4531,3142,5954,2570,6602,4508,3428,4147,4307,5270,4682,4212,6014,6592,4903,3951,4083,4881,5903,3224]),(130215,[5450,6150,5410,5133,6815,4591,5487,5090,4903,4246,4732,3695,2953,6096,3263,5830,4501,1966,5547,2961,5386,6738,5872,5887,5791,5722]),(124983,[3162,4178,4902,4801,2968,6199,3785,3370,5031,6287,5750,6834,6302,3728,5535,3766,6110,3328,4680,2985,5899,6066,5189,3986,3513,6629]),(114603,[2029,5513,5960,3058,5536,5229,4471,4184,3256,5370,1616,5177,4176,4750,2903,3200,5510,6193,5394,5100,3525,6128,2960,5749,3542,4074]),(115198,[5932,4456,4254,8515,3366,3726,3925,4649,4358,4072,4141,2903,2845,4566,5591,2649,6215,6136,5714,3046,3178,3542,2640,4238,4528,6013]),(117178,[5470,3106,2354,5571,3016,3519,6528,4262,2681,5270,3212,4905,4164,6302,4294,4229,4803,3194,4894,6483,6887,3565,5989,5843,3245,3392])]
private def n5_7 : LNR := [(125981,[5793,5186,4571,4057,4132,4916,5317,5321,4552,4802,4673,4683,4681,3695,5505,4668,5148,4646,4733,5038,5186,4898,4078,5839,5004,4859]),(111987,[6291,4742,2166,4128,5623,2897,2548,5363,6654,4459,5235,5305,6144,3619,3491,3035,4424,3104,4795,5520,2930,4616,4381,4332,3487,2698]),(117576,[4598,2200,4683,3233,4650,6826,4097,5757,5901,2996,5223,2249,4721,6914,6015,4911,3685,4729,4964,4825,4761,5807,3647,3931,2288,3965]),(118072,[4377,2057,4540,3750,4577,6404,3649,5464,6108,3309,4568,2193,4327,6250,6602,4630,3059,4840,4770,5467,5124,6158,3937,3814,3500,4598]),(110682,[5151,5884,5901,3025,4469,4592,6197,2121,5324,4800,2933,3559,4596,4336,6901,3435,4213,3355,3896,3336,3524,3250,5314,2453,5539,2578]),(119359,[3566,2348,5522,4576,6256,4833,6183,5829,3098,4346,4816,5018,5265,3755,4760,5502,5464,3202,4232,5369,1027,1877,6251,5491,3849,6924]),(113317,[2126,4841,4992,4185,3089,3739,4991,2209,6045,2412,7260,4943,3409,4208,3494,5449,4688,3820,5496,6350,5117,3309,2681,5672,4541,4251])]
private def n5_8 : LNR := [(124062,[5937,5467,5372,3840,3939,5144,4262,4923,4244,4073,4543,4652,5250,4274,4888,4383,4791,4898,4474,5550,5204,4348,4205,5045,5318,5038]),(114115,[6157,4809,2503,4109,6114,2878,2293,4578,5697,3814,6005,5876,6346,4881,2910,3642,4848,4333,3657,4911,2643,5150,4668,4349,4364,2580]),(116954,[4198,2194,3884,3430,4873,6021,2988,4949,5483,3348,4471,2864,4921,7243,7166,5480,3435,5590,4325,4117,4506,5450,3054,4700,3319,4945]),(126455,[3003,4267,5410,6205,3366,6355,4032,3685,5014,5685,5978,6088,6925,4758,4866,3246,5196,2961,3509,3368,5803,6852,5830,3972,4136,5945]),(114669,[5134,5466,4997,2797,5073,5389,7180,2175,6183,5775,3591,3483,4830,4913,6441,3800,3800,2850,3919,3359,3287,3382,4842,2686,6207,3110]),(117709,[4132,2459,6271,4299,6069,4186,5049,5264,3132,3988,5027,4959,5185,3790,4954,5756,5138,4033,3559,5163,1499,2112,6324,4818,3737,6806])]
private def n5_9 : LNR := [(125262,[5602,5484,5392,3879,4428,4213,4717,4388,4380,4156,4911,4262,5391,3978,5107,5046,5128,5863,4538,5124,5359,4858,4440,4927,4739,4952]),(116998,[6044,4691,3138,4286,6252,2610,2127,4386,6514,4095,5623,6056,4832,4310,3943,2624,4689,4852,5109,5456,3114,5242,5963,4822,4167,2053]),(118658,[5645,5202,5128,4462,6933,2856,3684,4478,4543,4232,3845,3438,2854,5549,3123,6168,4308,1944,4643,2434,5922,5485,4436,5009,5463,6874]),(128730,[3330,3372,4754,5176,3476,6121,3292,3870,4647,6659,6260,6957,7088,4999,5489,3799,5026,3768,4838,3448,5857,6119,5114,3856,4858,6557]),(113228,[4300,6267,5262,3034,4330,3978,6290,2647,4630,5517,4019,3961,4594,5563,6600,3900,3551,4027,4543,2861,3227,3437,5698,2280,6133,2579])]
private def n5_10 : LNR := [(126169,[5746,5541,4900,4056,4120,4497,5006,5703,4189,4715,4900,4748,5163,4405,5221,5008,5020,4690,4435,5133,4881,5309,3850,5378,5208,4347]),(115961,[1676,5318,4796,5309,3482,2807,5587,2201,5824,3073,6695,4803,3647,4461,4232,6199,3411,4407,4199,6470,4631,4641,2960,5538,5083,4511]),(121650,[5341,5239,4341,3210,7952,3540,4929,4754,4442,4805,4697,3551,1980,3933,3892,4955,3654,3097,6826,2315,6667,5710,4854,5114,4680,7172]),(122469,[2237,3517,4677,5796,4189,4989,3326,4448,4021,5685,5642,6065,7208,4377,5733,3128,6443,2825,4643,2750,5880,6038,4861,3738,4980,5273])]
private def n5_11 : LNR := [(124265,[5748,4305,5244,4041,4014,4414,5551,5212,4895,4660,4771,4064,5549,4391,3970,4311,4960,5105,4430,5190,5061,4791,4080,4991,5667,4850]),(120292,[6247,3759,3479,4484,6350,2983,2242,4465,7127,4083,5383,6008,4709,3734,4639,4957,6816,4979,4207,5312,2689,6113,4900,4381,4187,2059]),(119157,[4015,2511,3776,3818,4807,5851,3535,5866,5250,3535,4446,2131,4838,6470,7618,5554,3115,4949,4492,4767,4847,5920,3703,5242,3844,4257])]
private def n5_12 : LNR := [(123732,[5264,5029,5346,4822,4393,4346,4914,3699,4637,3681,4891,4046,5533,4517,3869,4956,4407,5743,4729,5086,5043,4569,5689,4580,4987,4956]),(118823,[6266,4994,2738,3119,6327,3913,2205,4278,5738,4064,6083,6290,3716,4847,3712,4032,6804,5363,4929,4655,2888,5611,5688,4483,3762,2318])]
private def n5_13 : LNR := [(122477,[5828,4439,5390,4046,3782,4160,5140,5034,4650,4287,4796,3619,5338,3969,4235,4669,5515,5172,4685,4882,5113,5096,4498,4193,5212,4729])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 3072 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 9437184 4560 540633600 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 9437184 4560 540633600 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 9437184 4560 540633600 cN5 5 9 = true := by decide
private def cP6 : List Nat := [1,2,4,5,6,7,8,10,11,12,13,15,16,17]
private def cSh6 : List (List Nat) := [[11,0,1,6,2,3,4,11,7,8,9,8,7,11],[0,11,1,5,6,2,3,10,11,7,8,9,8,7],[1,1,11,3,4,5,6,8,9,10,11,11,10,9],[6,5,3,11,0,1,1,2,3,4,5,7,8,9],[2,6,4,0,11,0,1,6,2,3,4,11,7,8],[3,2,5,1,0,11,0,5,6,2,3,10,11,7],[4,3,6,1,1,0,11,4,5,6,2,9,10,11],[11,10,8,2,6,5,4,11,0,1,1,2,3,4],[7,11,9,3,2,6,5,0,11,0,1,6,2,3],[8,7,10,4,3,2,6,1,0,11,0,5,6,2],[9,8,11,5,4,3,2,1,1,0,11,4,5,6],[8,9,11,7,11,10,9,2,6,5,4,11,0,1],[7,8,10,8,7,11,10,3,2,6,5,0,11,0],[11,7,9,9,8,7,11,4,3,2,6,1,0,11]]
private def cU6 : List (List (Nat × Nat × Nat × Nat)) := [[(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,10,11,20000),(6,10,11,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(1,10,11,20000),(1,10,11,20000),(4,9,13,20000),(6,10,11,20000),(1,10,11,20000),(1,10,11,20000),(6,10,11,20000)],[(2,7,9,20000),(2,7,9,20000),(5,7,11,20000),(5,7,11,20000),(6,7,12,20000),(6,7,12,20000),(3,9,11,20000),(3,10,12,20000),(3,9,11,20000),(3,10,12,20000),(3,9,11,20000),(3,11,13,20000),(3,11,13,20000),(3,9,11,20000),(3,10,12,20000),(2,7,12,20000),(2,7,12,20000),(3,10,12,20000),(3,11,13,20000),(3,11,13,20000),(2,7,9,20000),(2,7,9,20000),(5,7,11,20000),(6,7,12,20000),(2,7,12,20000),(2,7,12,20000),(5,7,11,20000),(6,7,12,20000)],[(3,4,9,20000),(3,7,12,20000),(3,8,13,20000),(3,8,13,20000),(3,7,12,20000),(3,4,9,20000),(3,4,9,20000),(4,7,13,20000),(4,7,13,20000),(3,4,9,20000),(5,9,11,20000),(5,10,12,20000),(5,10,12,20000),(5,9,11,20000),(6,9,12,20000),(6,9,12,20000),(3,7,12,20000),(4,7,13,20000),(4,7,13,20000),(3,7,12,20000),(3,8,13,20000),(3,8,13,20000),(5,9,11,20000),(6,9,12,20000),(5,11,12,20000),(5,11,12,20000),(6,9,12,20000),(5,9,11,20000),(5,10,12,20000),(5,11,12,20000),(5,11,12,20000),(5,10,12,20000)],[(4,9,10,20000),(4,9,10,20000),(5,11,13,20000),(5,11,13,20000),(4,9,10,20000),(4,9,10,20000),(9,10,11,20000),(9,10,11,20000),(9,10,11,20000),(9,10,11,20000),(5,11,13,20000),(5,11,13,20000)],[],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(70451,[3723,2729,2232,3351,2565,2680,2695,2233,2692,3000,2489,2544,2464,2901,2164,2978,3053,3099,3113,2681,2440,2728,2435,2779,2437,2246]),(80577,[3342,2984,3916,3488,2335,2521,3473,2036,2443,2067,3974,2119,3577,2035,4279,4430,3788,3586,3023,2221,1337,3288,2716,3565,4155,3879]),(72206,[1900,2052,1150,2308,2156,3000,2867,1555,3673,2522,4041,2541,3460,3830,2902,881,3246,3509,2438,1711,4076,3820,3226,3021,3938,2383]),(74932,[2894,1469,2694,2260,1218,2026,2340,4930,2742,3029,2600,3600,3416,3864,2400,3151,2724,4255,2845,3767,2868,1917,1811,2751,3669,3692]),(74980,[830,3053,3284,4753,2394,4178,4097,3416,3716,3050,2777,3241,3103,1595,1978,2369,2896,2448,3980,2827,2903,2173,1494,3056,2304,3065]),(70560,[1878,4151,2202,4287,3913,1018,1573,3150,2639,2269,1999,2205,4125,2425,2199,2806,1823,2537,2004,3364,2611,3498,3801,1993,3048,3042]),(75666,[2998,3267,4321,2762,3108,1831,4365,2631,3208,2710,3948,1906,2855,4577,4173,2487,3107,2035,3037,3781,2491,1591,2979,2161,1839,1498]),(77702,[2798,3622,3344,1877,3756,2411,2469,3116,1788,3629,3820,3691,1160,2762,1487,2379,3304,2962,4642,2727,3631,3497,3061,2118,4646,3005]),(80641,[4259,2660,2008,3029,3273,2745,3902,4303,3910,4121,2121,3676,2532,1389,3907,1750,3788,3276,2246,3172,2457,2772,4425,2861,2774,3285]),(73886,[3810,2311,4105,3496,4193,3369,622,3546,2630,2107,3771,3062,2907,2283,3205,1873,1775,2928,2308,2610,2910,2480,2264,4656,2338,2327]),(67541,[2769,1543,3247,2254,2257,2624,2354,1693,1188,3787,2374,2517,3102,1904,2812,3598,2976,977,2122,3078,4580,1925,3502,2430,2380,3548]),(72526,[3813,2911,3405,2748,3393,3266,929,3251,2984,2066,4837,3865,2834,2444,2941,2072,1985,1889,2090,2741,2952,3300,1530,4246,1328,2706]),(77541,[3224,2340,1554,2842,3679,2416,4044,3527,2143,3885,1979,4533,2495,1671,4434,1784,3039,3754,3085,2898,2223,2714,4514,3496,2183,3085]),(75784,[2588,4601,4152,2091,3531,3780,1534,3222,1938,3174,2742,2844,1351,3244,2039,2134,4681,3026,3717,2023,2927,2676,3426,1425,3662,3256])]
private def n6_1 : LNR := [(72211,[3390,3251,2140,3149,2955,2281,2536,2542,3008,3049,2500,2978,2435,2439,2954,3394,2285,2944,2916,2968,2995,2560,2260,2964,3194,2124]),(74109,[1854,2458,171,2610,3270,3103,3003,2040,3015,2713,4319,2836,3939,3951,3115,2579,3954,2978,2726,1643,3646,3562,2149,2659,3020,2796]),(68613,[1064,2297,3424,2054,2102,3224,3049,3068,3305,2250,2020,1290,710,2584,3549,3745,2776,3193,1813,3749,3345,4732,2385,3359,1470,2056]),(70675,[2155,1496,2741,2107,1483,1841,2733,4650,2404,3640,3125,3526,2484,4359,2242,2996,2158,3869,2093,3052,1479,1760,2032,3073,3687,3490]),(69397,[1259,2634,3395,3963,2147,3535,3915,3256,3771,2426,1720,3563,3137,1549,1688,2192,2290,2010,4607,1987,2761,1676,1862,2844,2225,2985]),(76347,[2067,4483,2721,4415,3688,1825,1887,3968,2723,2269,2533,2017,3951,3022,2371,2660,2257,1950,1659,3282,3102,3922,4128,2160,3549,3738]),(76143,[3614,2720,2582,2191,3078,5075,2495,2102,2479,3459,1677,2311,3754,4322,3594,3500,553,3337,3823,3229,2323,3459,3238,1171,2373,3684]),(75381,[2645,3687,3150,897,3167,2876,2056,2897,2347,3012,4078,3417,1795,2133,1476,2412,3752,3116,5058,3109,3343,2630,3351,2007,3964,3006]),(77869,[3736,2317,1912,3069,2786,3300,4183,3554,3182,3172,2422,4330,2224,1270,3886,1276,2763,3298,2231,3042,2966,2874,5235,3030,2823,2988]),(72751,[4450,2125,3640,3170,3977,3144,934,3263,2823,2009,4279,3366,2858,2392,3008,1445,2445,2653,2233,2801,2801,3233,1436,3735,1146,3385]),(71279,[2939,2313,2956,2732,3629,3077,3009,2097,799,4787,2182,1872,2715,2393,2701,3039,3811,1403,1833,3091,4201,1563,2483,3096,2436,4122]),(70181,[3954,2076,4283,1888,4421,2584,1832,3039,2583,675,3154,4212,3515,2304,2332,2321,2045,3008,2304,1848,3159,3259,2454,3397,1473,2061]),(80782,[3791,2804,2403,3516,2251,2762,3464,3138,3284,3709,1809,4506,2708,2029,4608,1180,4005,3656,2546,3126,2429,3570,4765,3428,2539,2756])]
private def n6_2 : LNR := [(73189,[3406,2736,2245,2794,2674,2406,2330,2908,2891,2940,2580,2575,3404,2127,2746,3215,2697,3184,3473,3155,2994,2351,2914,2931,3315,2198]),(72499,[1855,4799,2166,4498,4226,1279,2686,3569,2008,1900,2519,2973,3847,2905,2229,3325,2385,2180,1603,3127,2640,3548,3708,1141,2535,2848]),(74509,[3777,3384,4017,2622,3163,2007,4189,3216,3321,2658,3626,1253,2752,4596,3768,1849,3086,2317,3255,3006,3361,1096,2745,2354,1763,1328]),(77495,[2069,2814,3138,2492,3114,3172,4004,2490,3262,1685,1934,2507,1618,2555,3129,4612,3625,3402,2507,5211,4189,4152,1799,3920,2052,2043]),(68841,[2190,1261,2527,2741,1004,1997,2180,4542,2422,2660,2743,3267,1985,4226,2081,2923,2902,4123,1908,3284,1756,1967,2240,2730,3297,3885]),(76427,[3678,2037,3491,3217,3431,3984,1303,4060,2503,1671,5179,4226,2990,1668,3507,2530,1893,2341,1913,3331,3533,3001,3177,3677,1570,2516]),(71240,[2598,1323,4526,2708,3450,2628,2641,1237,1627,4627,1936,2384,3450,2447,1854,3260,3348,1867,1862,2803,4284,1968,3272,3143,2409,3588]),(78703,[4020,2527,3038,3242,2871,4442,2118,2114,3391,3173,1471,2892,2650,4649,3948,3614,881,3030,4237,2838,3129,3607,2787,1182,2799,4053]),(71862,[2461,3442,3572,1660,3581,3981,2053,3191,1635,3469,3532,3126,1368,2067,2189,2849,4364,2697,3968,2306,1891,3562,2577,833,3699,1789]),(74792,[1702,3828,3277,1777,3041,3038,1513,2562,1970,3797,3862,3109,1312,2527,2864,2466,3856,3082,4436,3401,1894,3574,3949,1882,3246,2827]),(75127,[3539,2812,2347,2526,3771,5615,3220,2264,3184,2579,2100,2532,3130,3740,3058,3454,568,2601,2455,3582,1961,2245,2602,1624,3918,3700]),(63395,[2977,2038,3218,1873,1811,1309,2324,1152,2245,4152,2065,2777,2696,2085,2657,2216,2644,387,1957,2767,3916,2469,2287,2517,2585,4271])]
private def n6_3 : LNR := [(70658,[3349,2919,2296,3286,2150,2976,2734,2370,2353,2463,3020,2124,2598,2917,2170,2061,3150,2822,2897,3090,2499,2907,2800,3016,2758,2933]),(80343,[3377,2593,3125,3548,2722,2803,3105,3147,3040,2044,3661,1867,2385,2697,3472,4905,2986,2627,3289,649,2688,2855,4045,4235,3694,4784]),(74608,[1261,1042,1089,3821,3808,2875,2646,1598,3555,3442,3521,3255,3340,3825,3564,2426,4179,3040,2920,2158,3429,3087,2846,2594,3294,1993]),(75114,[2070,1390,1960,3154,3548,2648,1679,1372,5674,3254,3131,2976,3363,3889,2345,2443,3926,2828,2944,2124,3248,3263,3055,2726,3709,2395]),(72788,[1462,3166,3702,3541,2567,4632,4518,3007,3450,2132,2309,3481,3281,1548,2128,2323,2281,1664,3230,2715,2476,2147,1433,2765,3833,2997]),(70199,[2120,4604,1972,3551,3235,721,1846,3245,2753,2498,2331,2751,3313,2262,3044,2679,1808,1402,1576,3196,3255,3588,2698,1833,4018,3900]),(76894,[3533,3522,3639,2487,3289,2072,4257,3513,2909,2871,3572,1439,2916,4394,4537,2334,3081,1513,3449,3691,3091,1101,2983,2700,2954,1047]),(68834,[1913,2528,3277,955,3609,2376,3468,2397,2613,837,958,2476,1914,2910,2434,2791,2479,3574,3024,3252,3776,4330,2334,4091,2022,2496]),(79185,[4193,3252,2964,3117,2427,2815,4020,3167,3601,3791,1420,4627,2309,2310,4006,1116,3650,3757,1956,1974,2474,3197,4664,3222,2289,2867]),(79157,[3913,2235,4222,3276,3932,3431,1348,3569,2826,2392,5189,4011,3120,2397,2950,2467,2151,2796,2395,3522,2610,4101,1991,3834,1840,2639]),(70294,[2919,2322,3447,1961,3393,2730,2996,475,1451,4863,2350,2396,3655,2079,2472,3701,3165,2752,1758,3254,3811,1199,2733,2765,1639,4008])]
private def n6_4 : LNR := [(75180,[3543,3169,2600,3211,2351,2682,3304,2435,2597,2860,3035,3366,2834,2940,1970,3372,2452,3038,2894,3105,3123,3145,3099,3043,2823,2189]),(78593,[2966,3354,3168,3256,3018,2715,3100,2157,2713,1877,3625,2463,3011,2894,3659,4822,3616,2870,2911,1076,1211,3195,3281,4169,3168,4298]),(76339,[1762,1978,1001,2586,3723,2960,2199,1688,3916,2837,3579,3609,3766,4013,3393,2926,3719,2997,3139,2247,4042,2580,2764,3093,3750,2072]),(68735,[3106,1444,2927,2092,632,1604,2432,4111,3333,2667,2331,4017,2636,3804,2585,3141,3061,2984,1784,2944,2038,2220,2007,1541,3389,3905]),(71370,[1046,3157,3143,3807,2123,3594,3957,3145,3312,2492,2306,3872,3670,1688,2453,2492,2412,2035,4143,2016,2889,2088,1969,2769,1634,3158]),(73256,[2294,4370,2433,4350,4389,1747,2385,3848,2398,2029,1905,2310,3401,3077,1954,2534,2986,2361,1538,2818,2987,3579,3113,1525,3546,3379]),(70176,[3098,2559,3711,3069,2910,1810,3648,2924,2926,1849,3138,1518,2785,4219,3791,2425,2913,1624,3498,3306,2157,1427,3142,2399,2376,954]),(73096,[2151,3757,3668,981,3542,2463,1848,2428,2682,3082,3843,3390,1411,2024,2071,2592,2870,3465,4744,3305,2757,2275,3643,1585,3505,3014]),(78831,[3639,3604,2692,3318,2727,2660,3272,2993,3085,3965,1218,4336,2181,1948,4991,1167,3312,3396,2405,2921,2403,3069,3972,3727,3184,2646]),(72767,[3910,2440,3717,3094,3934,3635,1161,3470,2432,1943,4587,3385,2712,1648,3107,2058,2229,2868,1682,2894,3067,3107,1598,3590,2248,2251])]
private def n6_5 : LNR := [(71429,[3493,2880,2550,3034,2571,2497,3161,2145,2552,2995,2758,3053,2157,3062,2339,2336,2374,2448,2838,2872,2425,3321,2507,3174,3349,2538]),(73994,[3437,3321,2866,3062,2931,2835,2968,2385,3203,1776,3163,1958,2651,1944,3910,4839,3702,2471,2780,968,1049,2461,2609,3306,3684,3715]),(72431,[2128,2964,2122,1876,2842,3191,4121,3364,2541,2024,2171,1339,962,2578,3398,3430,3072,3647,2656,3748,4452,4050,1548,3342,1775,3090]),(73541,[2299,2752,3505,2364,1227,2751,2190,4370,2408,2778,2488,3685,2854,4652,2525,2650,3624,4140,1554,3203,1748,2250,1663,2961,3375,3525]),(75588,[1103,3126,3623,2925,2277,3431,3964,3853,3414,3518,2748,2851,4051,1925,2160,1861,2143,2195,4666,2297,2774,2930,1777,3706,3082,3188]),(71636,[2353,4383,2309,3737,4073,2294,2503,3104,3067,1909,2266,1669,3829,2190,1951,2161,2123,2749,1066,3632,2826,3128,3461,1494,3780,3579]),(80087,[4287,2881,2769,2611,2453,5085,2584,2371,2587,2834,1789,3189,3849,4261,4073,3633,1066,2984,3932,3257,3405,3244,2779,1170,3035,3959]),(69078,[1796,3457,3650,1076,2943,3771,1246,2693,2206,3333,3540,2748,952,1964,2254,2377,3593,2565,4044,3017,2194,3104,4213,1221,3082,2039]),(80800,[4135,2865,2349,2250,3442,2361,3797,3863,4262,4631,2020,3457,3131,1620,3745,1516,3246,4221,2356,2752,2202,2867,4493,3367,2717,3135])]
private def n6_6 : LNR := [(74438,[3576,3023,2558,3082,2348,2801,3279,2679,2642,3294,3131,2666,2677,2859,1989,3165,2381,2810,2859,2843,3033,2980,2991,3220,3485,2067]),(68066,[3158,2128,3836,2706,3356,1722,3669,3236,2115,1216,2341,2154,3109,4387,3017,2211,3112,2042,3573,2219,2493,1734,3595,2342,1751,844]),(75295,[2525,2642,2624,1675,3306,3248,3239,3252,3337,1911,1090,1859,1926,2729,3280,3821,3326,2780,3251,4294,3842,3971,1922,4271,2684,2490]),(68410,[2139,1882,2191,2261,1505,3283,2586,3681,2336,1937,2750,3807,2599,3997,2180,2967,2431,3462,1696,4252,1223,1259,2501,2655,3422,3408]),(71513,[1221,3553,3081,3455,1428,3292,3029,3756,3721,3462,2677,2742,4116,1737,2230,2034,2477,1820,4349,2114,2693,2779,1594,3225,2040,2888]),(65846,[2459,1365,3315,1614,2742,2592,2788,1822,1585,4324,2326,2459,2984,2066,2705,3272,2869,1071,1284,2602,3741,2280,3168,2643,2184,3586]),(78569,[4041,2542,3122,3276,2798,4773,2593,2389,2592,3052,1882,2859,3555,4230,3969,3213,1141,3185,3863,2749,2802,3648,2802,1020,2863,3610]),(75175,[2310,4657,3166,1716,3123,3602,1980,2722,2844,3054,3760,3385,555,2670,1938,2700,3625,2881,3903,3129,3375,2256,3725,1869,2765,3465])]
private def n6_7 : LNR := [(75435,[3623,3165,2710,2885,2414,3095,3165,2701,2968,3233,3239,2542,3163,3050,2028,2768,3453,2593,2714,3120,2292,3414,2745,3219,2480,2656]),(77853,[3056,3285,4033,2872,3286,2296,2971,1727,3603,1820,3410,2538,2740,2242,3828,4971,3190,3439,3039,1656,1123,2442,2934,3854,3357,4141]),(73672,[1687,1652,850,2521,3298,3111,2254,1549,3819,2716,3983,3515,4041,3336,3691,2547,4155,3030,3038,2062,3444,3408,2442,2289,3312,1922]),(75285,[1673,2386,1562,2367,3583,3461,2641,1864,4501,3418,3534,3010,3315,3829,3172,2487,3683,2923,1717,1468,3879,2889,2734,3113,4099,1977]),(69040,[1240,3053,3624,4022,1611,3302,4299,2846,3673,2838,2744,3093,3605,899,2070,1748,2140,3003,3730,2271,2701,2051,1671,1820,1877,3109]),(73973,[1637,4342,2011,4522,3984,1135,2033,4107,1986,3003,2500,2331,3769,3360,2562,2851,2331,2069,1774,3005,2844,4036,3290,2123,2615,3753]),(73355,[3632,2625,4025,3460,3234,1367,3921,2655,3063,2137,3476,1584,2817,4467,3309,2072,2421,2415,3588,3280,3294,726,3274,2670,2691,1152])]
private def n6_8 : LNR := [(73817,[3237,3405,2524,3210,2070,2863,2914,2202,2814,3266,2869,3223,2619,2894,2258,3165,2544,2840,2698,2946,2719,3127,3059,3425,2906,2020]),(77367,[3340,3404,3096,3010,2452,2743,3582,2246,2534,1774,3655,1972,3033,2289,3901,4707,3318,3305,2739,1000,2042,2607,3276,3619,3211,4512]),(72306,[1540,1822,537,2579,3808,2613,2699,1752,3909,3042,3800,3045,3396,4029,2843,2117,3605,3236,2683,1662,3536,2725,2701,2994,3219,2414]),(67899,[2529,2614,2609,1940,1616,2769,2055,3932,2329,2017,1687,3396,2937,4403,1759,2775,3311,4574,1918,2873,1941,940,2361,2838,2595,3181]),(72317,[1492,2922,3759,3448,2273,3122,4032,3261,3699,3201,2440,2461,4377,1656,1836,1514,2241,2570,4565,2254,1986,3192,1556,3148,2418,2894]),(73654,[1864,4173,2227,4627,3948,1227,2230,3245,2400,2321,2372,2339,3658,2581,2565,3047,2263,2808,2025,4020,2656,3715,3465,1525,3035,3318])]
private def n6_9 : LNR := [(72743,[3539,3355,2524,2651,2609,2731,3135,2607,3066,3073,2796,3405,2516,3098,2103,3151,2650,2399,2562,2420,2544,3286,2472,3195,2692,2164]),(75421,[2776,2832,3289,3096,2755,2311,3202,2213,2711,2481,3599,1327,2364,2422,3096,4245,3084,2997,2893,1316,1481,2902,3741,4361,3432,4495]),(74539,[1828,2290,3201,1826,2989,2659,3928,2492,3743,1466,1756,1991,1605,2419,2735,3478,3182,3817,2486,4566,4140,4960,2400,3410,2256,2916]),(71141,[2092,2402,2788,1900,533,2580,1467,3987,2377,2536,2343,3965,3384,4356,2654,3014,3398,3317,1995,3878,1734,1817,2410,3343,3266,3605]),(74210,[1107,3412,3616,4036,2048,3956,3948,3449,3704,3056,2791,2983,3721,1884,2300,2206,2913,2338,4262,2161,2476,2215,1735,3121,1744,3028])]
private def n6_10 : LNR := [(74193,[3791,2998,2590,2796,2599,2759,3317,2287,3106,3184,2837,3239,3069,2944,1818,3254,2671,2706,2733,3016,2449,3206,2856,2927,2650,2391]),(78693,[3551,2833,4449,2886,3217,1835,4355,3417,2779,2638,3866,1729,3692,4544,4169,2303,3696,2259,3428,3526,2558,1841,2938,2225,2595,1364]),(77015,[2135,2502,2895,2358,2918,3209,3932,3250,3893,1768,1759,1883,1135,2706,2994,3803,3245,3177,2596,4697,4384,4520,2241,3773,2466,2776]),(74218,[2090,1395,2936,2638,1229,2456,1885,4724,2570,2657,2709,4039,3426,3801,2280,3953,3465,3722,2089,3776,2064,1726,3110,3102,3293,3083])]
private def n6_11 : LNR := [(74962,[3246,2739,2598,3063,2523,2877,2706,3170,2755,3477,3064,2254,3095,2499,2321,3428,2431,3443,3065,2767,3074,2922,3317,3301,2780,2047]),(73747,[3374,3528,2685,3275,2340,2501,2901,1574,2912,1523,3176,2466,2566,1508,3982,5092,3924,2797,2718,1893,1753,2463,2365,3170,3935,3326]),(70103,[1100,1598,760,3179,3546,2960,2122,1620,3423,3188,3595,3176,2841,3990,3225,2046,3347,2960,2692,1580,3363,3249,2393,2958,3485,1707])]
private def n6_12 : LNR := [(71603,[3130,3298,2479,2891,2116,3079,2957,2827,2647,3260,3156,2362,2635,2723,2398,2946,2344,3475,2242,2337,3154,2638,2929,2989,2223,2368]),(72990,[3590,2745,2230,2858,2494,2461,3418,2475,2282,1287,3407,1528,2944,1672,3497,4276,3903,2750,3300,1223,1684,2890,2799,3400,3873,4004])]
private def n6_13 : LNR := [(73501,[3177,3447,2784,2679,2245,2858,3095,2949,2531,3266,2821,2968,2880,3006,2513,3521,2335,2792,2572,2234,3037,3411,2932,2864,2688,1896])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2837 209262794 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2837 209262794 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2837 209262794 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,2,3,4,5,7,8,9,10,11,12,15,16,17]
private def cSh7 : List (List Nat) := [[11,1,1,0,2,4,5,6,7,8,9,7,11,10],[1,11,0,1,5,2,3,4,10,11,7,9,8,7],[1,0,11,0,4,6,2,3,9,10,11,10,9,8],[0,1,0,11,3,5,6,2,8,9,10,11,10,9],[2,5,4,3,11,1,1,0,2,3,4,7,8,9],[4,2,6,5,1,11,0,1,5,6,2,10,11,7],[5,3,2,6,1,0,11,0,4,5,6,9,10,11],[6,4,3,2,0,1,0,11,3,4,5,8,9,10],[7,10,9,8,2,5,4,3,11,0,1,2,3,4],[8,11,10,9,3,6,5,4,0,11,0,6,2,3],[9,7,11,10,4,2,6,5,1,0,11,5,6,2],[7,9,10,11,7,10,9,8,2,6,5,11,0,1],[11,8,9,10,8,11,10,9,3,2,6,0,11,0],[10,7,8,9,9,7,11,10,4,3,2,1,0,11]]
private def cU7 : List (List (Nat × Nat × Nat × Nat)) := [[(2,5,7,20000),(2,5,7,20000),(5,7,9,20000),(5,8,13,20000),(5,8,13,20000),(5,7,9,20000),(6,10,11,20000),(6,10,11,20000),(2,5,7,20000),(2,5,7,20000),(5,7,9,20000),(7,9,11,20000),(7,9,11,20000),(5,7,9,20000),(5,8,13,20000),(5,8,13,20000),(7,9,11,20000),(1,9,12,20000),(1,9,12,20000),(7,9,11,20000),(6,10,11,20000),(6,10,11,20000),(1,9,12,20000),(5,12,12,20000),(5,12,12,20000),(1,9,12,20000)],[(3,4,6,20000),(3,4,6,20000),(3,4,6,20000),(3,4,6,20000),(4,6,9,20000),(6,9,13,20000),(6,9,13,20000),(4,6,9,20000),(7,8,13,20000),(7,8,13,20000),(4,6,9,20000),(4,10,11,20000),(4,10,11,20000),(4,6,9,20000),(4,10,11,20000),(4,10,11,20000),(4,12,12,20000),(4,12,12,20000),(7,8,13,20000),(7,8,13,20000),(6,9,13,20000),(6,9,13,20000)],[(4,8,13,20000),(4,8,13,20000),(5,10,12,20000),(5,10,12,20000),(4,8,13,20000),(4,8,13,20000),(5,10,12,20000),(5,10,12,20000)],[(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000),(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(40501,[1480,1472,1582,1237,1170,1347,1397,1487,1175,1239,1146,1379,1129,1134,1220,1331,1510,961,1190,1221,938,1401,1150,1501,994,1331,1256,1412,1385,991,1261,1074]),(39475,[1412,977,1227,1379,1082,732,1710,1187,976,1914,1516,959,1523,440,1942,1505,736,1378,721,1742,1387,906,1878,1540,777,1337,1530,754,1083,899,835,1491]),(39405,[1411,928,1470,1004,679,985,1730,994,1133,1678,1845,883,1221,884,1504,1272,1365,1885,679,1567,990,720,1900,1606,1236,1280,2010,560,969,1038,799,1180]),(39079,[1125,1866,790,1213,773,859,1136,830,1558,1184,759,1433,1186,1301,1249,2104,1336,1380,933,268,1149,1146,1048,710,1651,1442,1830,1056,1524,1271,1795,1174]),(39947,[879,1282,1602,670,1093,1001,740,1004,1774,1342,1607,2158,1810,1769,1547,872,865,1645,852,1169,1108,2208,1048,1185,657,680,982,1023,1395,1221,1204,1555]),(40180,[1633,917,932,1743,1049,1476,1230,1337,1371,1340,912,787,1338,1669,2130,689,1180,758,1728,1524,1454,2043,891,1174,2061,784,1580,761,766,724,1582,617]),(37202,[1301,1036,1283,1786,1686,1544,135,1385,268,519,1591,1367,1552,958,1375,1024,1237,1335,625,1013,1559,474,760,1102,1111,1531,1459,1436,1336,1046,1261,1107]),(41153,[1443,1411,1289,1262,1539,1577,938,1649,1107,1671,1059,1215,767,928,803,1216,1017,2271,1441,1732,902,1233,1675,922,1531,1635,453,978,1496,1811,1623,559]),(38654,[1541,631,1705,1071,1746,1020,1171,1019,1567,891,713,1628,1013,1285,261,1024,1094,831,1111,1505,1429,945,1174,1671,1567,1541,1060,542,865,1048,1815,2170]),(38089,[1533,1733,1270,1589,1275,257,1175,1064,957,859,1969,1248,777,1759,804,1390,944,1275,1779,1406,855,901,1287,1026,1829,777,916,1815,1029,825,453,1313]),(39129,[800,1811,465,609,1906,1932,1324,908,1189,983,1125,452,1180,1554,1240,1343,894,1210,1292,1026,1319,1788,1086,1822,1110,1815,1305,1215,1376,1230,500,1320]),(35644,[701,464,1298,760,1746,1253,1109,838,1215,1342,1073,1698,825,1026,166,1255,1329,437,1348,1735,1628,1139,1410,1184,1341,1464,1078,606,954,521,1578,1123]),(39041,[1231,1012,984,1211,1315,323,1882,1711,1230,758,1634,609,1288,1679,1031,1050,1732,753,1358,1075,1444,1195,1258,759,457,1414,1242,1037,1514,2400,1507,948]),(42319,[861,1104,1693,1425,909,1267,1580,1387,1746,1682,691,1365,1066,1329,1682,1081,996,1569,1717,1075,2262,340,934,1794,1154,1132,1102,2066,1433,1540,1114,1223])]
private def n7_1 : LNR := [(38524,[1323,1253,1415,1236,987,1245,1421,1121,941,1155,1109,1219,1279,1164,1118,1345,1639,1039,1189,851,1091,1296,1255,1417,1400,1285,980,1118,1412,1027,957,1237]),(40770,[1436,2201,646,1041,1457,1368,1534,787,1609,1467,768,2042,1304,1361,1356,1569,1559,1239,749,844,1179,948,759,774,1206,1342,1903,821,1202,1274,1761,1264]),(39563,[1438,1081,1822,630,1097,988,1460,1298,1004,1680,1693,738,975,732,1839,1978,1103,1705,663,1731,923,816,1407,1687,727,1221,1783,1020,1028,998,1163,1135]),(38971,[1346,1335,1718,2346,1372,1866,110,1585,1200,626,1327,1162,1359,817,1608,1542,1356,1366,1050,1228,1862,869,822,534,955,1239,1195,999,1109,1049,726,1293]),(39155,[1019,1176,1573,1610,265,922,762,883,1597,1092,1823,1825,1406,1826,1370,716,518,1618,861,1063,553,1735,1077,1525,812,1435,927,1048,1634,1612,1388,1484]),(38180,[751,800,757,848,964,1566,790,1556,1003,1850,562,947,1139,948,1406,896,1596,981,1069,1526,639,1629,1278,732,1543,944,1293,1912,1064,1636,1200,2355]),(40054,[1682,718,1115,1489,1533,1477,1716,798,1127,746,992,1203,1663,1509,2210,658,1028,939,1530,1737,871,1609,1210,1223,1787,991,1411,1238,1065,881,1533,365]),(41733,[499,1263,1964,1404,1290,1243,1792,1547,1417,1649,617,1590,928,1510,1379,1088,735,1369,1474,706,1688,827,1377,1243,1463,1660,1292,2218,1022,1589,893,997]),(41933,[1462,794,1048,893,1180,846,1766,1890,1223,902,1620,973,1494,2026,963,1308,2078,1003,1526,1477,1483,1271,1129,769,544,1578,1730,1102,1520,2141,1141,1053]),(35426,[1014,699,1715,901,1707,878,1048,1284,1731,628,566,1409,981,1113,387,1388,691,727,1334,1642,1099,914,854,1647,1088,935,1009,570,1226,882,1654,1705]),(41129,[940,1527,237,984,1586,1273,868,1559,1602,1060,1149,390,760,1674,1400,1139,1326,1561,1571,948,1854,1830,1367,2297,1200,1565,1339,1271,1550,671,1191,1440]),(40334,[1911,2000,959,1190,1685,712,1119,1008,894,1583,2137,1596,1153,2000,834,1321,986,896,1581,1618,1115,820,1271,1048,1444,665,883,1895,1036,821,729,1424]),(35991,[650,648,1483,1507,1731,1046,1679,1073,1407,560,1214,1138,1091,608,133,769,981,1175,1117,1283,1409,889,1161,1456,1437,692,1200,791,855,1099,1839,1870])]
private def n7_2 : LNR := [(39751,[1389,1428,1595,988,1123,1412,1371,1283,1410,1160,1313,1114,1474,943,1362,1209,1469,1049,1512,923,1075,1234,1215,1209,1156,1287,938,1250,1264,1081,1172,1343]),(40072,[1164,2154,565,1527,1170,735,1436,678,1502,1229,594,1634,1238,886,1659,1882,1412,1137,1055,1016,1238,1069,1327,591,1335,1405,1626,960,1347,1161,1906,1434]),(39315,[1355,715,1165,1075,1191,1311,1380,1348,938,706,875,1234,1572,1373,2032,1100,906,789,1790,1686,1201,1866,1041,1159,2167,975,1582,1055,1033,928,1534,233]),(40200,[1511,1446,1153,1265,1434,1484,883,1668,1137,1574,840,1294,656,1038,881,1255,1538,2345,1490,1625,982,1291,1485,974,1556,1319,320,725,1689,1498,1284,560]),(40318,[934,1161,1683,1646,567,1273,859,556,1298,1538,1579,1793,1568,1911,1268,935,857,1380,1098,1418,951,2102,1189,1304,551,1321,983,920,1700,1271,1255,1449]),(36885,[1381,1118,968,1133,929,1267,650,1199,1021,1804,693,652,843,1019,1444,548,1426,991,1180,1227,872,1443,1178,1030,1398,408,1526,1577,1040,1841,1186,1893]),(40010,[834,1383,503,938,1809,1509,1243,1150,1621,538,1213,770,722,1232,1222,1410,1155,1507,1468,1141,1339,2078,1357,1927,991,1642,1652,1410,1264,925,571,1486]),(42416,[608,1055,1612,1500,1268,1437,1584,1058,1629,1708,871,1540,1080,1442,1676,1227,942,1402,1653,1019,2024,418,1513,1639,1130,954,1165,1999,1354,1669,1154,1086]),(42483,[1686,1087,923,1458,1205,660,1619,1986,1187,855,1423,989,1608,1746,1046,1581,1863,721,1288,1567,1493,1253,1553,1156,564,1327,1136,1263,1386,2342,1448,1064]),(43233,[835,1052,1697,1273,1107,1881,1709,1092,1245,1459,786,1878,1214,1612,1352,1509,976,1233,1371,1092,1979,527,1746,1577,1460,1231,1260,1974,1465,1766,723,1152]),(41002,[969,1669,597,1105,1568,1878,1567,1229,1328,735,1567,799,703,1130,1259,1157,1063,1683,1088,1300,1875,2268,1364,1686,828,1515,1171,1568,491,961,1304,1577]),(36503,[1714,1121,796,1151,1288,624,1333,986,1351,1334,1808,1510,1022,1563,826,1674,1089,1174,1003,1332,1074,1178,562,970,1568,783,564,2000,897,589,481,1138])]
private def n7_3 : LNR := [(39241,[1502,1514,1373,1243,959,1361,1159,1330,1240,1321,1213,1298,1251,950,1074,974,1383,940,1448,953,1116,1237,1455,1557,1090,1185,1188,1196,1312,996,1266,1157]),(36842,[1016,807,813,1043,800,1298,845,1122,866,1765,736,803,856,813,1239,542,1676,1203,1325,1536,729,1302,716,894,1398,939,1667,1854,1295,1776,1106,2062]),(38670,[1298,973,1197,2085,1525,2220,331,1434,669,802,1470,1376,1653,1091,1335,1277,1291,1100,814,1222,1632,506,894,737,924,1516,1469,1299,1491,954,847,1238]),(39324,[1671,1152,1366,1331,1734,1395,1214,1437,1288,1563,992,1153,784,826,894,1221,1346,2340,1405,1097,1066,1490,1306,723,1428,1238,459,770,1440,1657,945,593]),(40594,[823,1197,1674,1422,687,897,838,1079,1087,1362,1374,2021,1812,1836,1271,1294,957,1581,1138,1499,1131,2200,961,1578,768,913,957,775,1491,1444,1096,1431]),(38789,[2053,1546,900,1656,1411,705,1632,897,961,1210,1827,1117,843,1779,860,1556,938,1234,1634,1411,951,968,833,1091,1356,720,764,1957,983,771,812,1413]),(43370,[933,1504,521,1137,2049,1671,1170,969,1731,958,1735,988,1091,1046,1202,1505,1229,1352,1295,1306,1228,2003,1461,2287,1395,1665,1565,1473,1064,1501,1006,1330]),(41074,[534,1351,1724,1346,910,1267,1392,1198,1451,1604,856,1743,914,1563,1383,1094,971,1128,1520,1288,2267,509,1515,1410,1418,1313,1317,1726,976,1771,798,817]),(41593,[1539,1006,1222,1074,1054,918,2031,1947,1277,420,1656,1268,1298,1497,962,994,1981,898,730,1365,1946,1603,1581,661,641,1320,1207,1472,1509,1779,1494,1243]),(40341,[431,823,1140,1545,713,1332,1477,1255,1923,2069,1148,1510,1333,1307,1483,1411,1267,1009,1178,1037,2067,634,1339,1556,1597,1283,629,1870,756,1378,979,862]),(41262,[734,1763,694,1096,2012,1299,1255,1004,1161,829,1272,780,1300,1113,1358,1272,1463,1353,1392,1177,1279,1965,1414,2048,1431,2137,1193,1251,775,1340,668,1434])]
private def n7_4 : LNR := [(39857,[1591,1190,1218,998,1174,1265,1036,1462,1109,1127,1288,1368,1311,1178,1275,1173,1138,1157,1382,932,1108,1128,1431,1345,1089,1653,1223,1358,970,1217,1540,1423]),(37136,[909,750,1681,998,1360,876,1888,1267,1022,1710,1712,814,1198,1064,1403,1341,779,1498,612,1193,777,1011,1936,738,912,1383,2033,824,914,768,786,979]),(38429,[1143,807,1499,997,843,991,1935,1234,941,1634,1809,669,946,894,1890,1860,1329,1495,1063,1668,706,740,1414,1488,735,1359,1735,653,1025,889,864,1174]),(39713,[1225,1692,720,1608,1100,1087,1432,760,1391,1428,499,1769,1200,1130,938,2023,1444,1492,1152,586,1107,1119,900,914,1131,1176,2031,1416,1507,915,1838,983]),(37486,[686,748,800,1377,516,858,648,864,1466,1898,1848,1962,1485,1562,1427,1396,943,1244,827,1114,1169,1856,749,1534,870,1311,427,1145,1220,1266,1274,996]),(39937,[886,846,1289,1057,1244,1610,873,1275,808,1961,941,734,1435,885,1099,1026,1877,957,1036,1365,790,1667,1284,952,1679,715,1464,2057,1304,1428,1428,1965]),(41419,[1507,697,1168,1376,1382,1009,1130,1177,1536,981,1175,844,1070,1746,2268,487,1450,1218,1680,1436,1406,1446,1236,1440,2186,1146,1445,1034,1529,685,1831,698]),(33707,[922,800,1549,1337,1577,601,1466,1154,1502,612,459,1095,990,1053,335,1297,694,471,1151,1434,1033,943,1137,1630,1037,985,709,527,1143,970,1427,1667]),(40366,[1970,2002,1028,1502,1479,687,1586,1192,722,1281,1814,1353,1111,1833,997,1500,849,1194,1403,1533,880,768,777,1150,1664,695,766,2095,1243,850,770,1672]),(41669,[772,1818,386,1163,1731,2109,1252,1443,1633,945,1232,709,1233,1498,1067,1419,1049,1307,1238,1425,1371,1899,1154,2233,1204,1647,1313,1266,974,1127,727,1325])]
private def n7_5 : LNR := [(37606,[1294,1251,1093,867,1123,1156,1242,1333,1098,1127,1141,1296,1708,970,1225,1237,981,1224,1605,1022,1151,1033,1111,1319,1109,1110,1051,1144,1061,1212,1163,1149]),(40424,[1310,1864,950,1439,1338,1157,1388,578,1450,753,454,1605,1259,1404,1223,1967,1733,1633,1113,828,769,1161,1301,982,939,1122,1872,1303,1109,1236,2036,1148]),(39095,[1286,1091,1479,951,924,874,1679,1599,980,1779,1894,1117,833,815,1448,1535,1191,1608,797,1668,1082,971,1672,1437,945,1113,2189,750,855,757,811,965]),(41115,[1083,1346,1424,1843,1754,1468,465,1876,974,924,1590,1402,1631,996,1651,953,1525,1447,884,1156,1709,500,762,1188,1254,1303,1448,1360,1712,741,1246,1500]),(39828,[1469,1458,1353,1326,1488,1814,1392,1310,1112,1702,1202,985,844,799,528,1017,932,1846,1328,1369,1045,1186,1403,815,1620,1495,560,970,1887,1601,1601,371]),(39844,[1015,1087,1341,1179,635,1141,1344,826,869,1086,1816,1918,1350,1312,1416,803,763,1897,711,1475,1685,2307,1060,1056,443,1260,824,1324,1210,1405,1689,1597]),(41279,[700,1023,1899,1232,697,1581,1442,1041,1490,1257,780,1272,1112,1628,1535,1455,1368,1410,1181,1176,2062,513,1141,1795,1735,1240,1031,1720,921,1923,823,1096]),(42195,[1588,1020,890,1219,1557,571,1628,2118,1415,774,1406,1033,1224,1658,1336,1428,1944,563,1386,1266,1544,1332,1432,1073,548,1436,1263,957,1644,2470,1306,1166]),(37697,[1602,727,1856,836,1758,1048,993,783,1275,1143,800,1283,845,1288,347,1242,948,619,991,1506,1677,961,1248,1741,1286,1458,1066,657,921,948,1904,1940])]
private def n7_6 : LNR := [(38848,[1405,1504,1407,1032,1010,1082,1035,1427,1414,1269,1227,1234,1515,880,1170,1030,1158,1090,1585,982,1191,1114,1428,1246,1021,1126,1286,1296,1213,1118,1182,1171]),(38766,[1010,1878,551,1162,871,1154,1312,846,1382,1206,685,1547,1382,1286,1203,2118,1454,1504,911,551,1086,1000,1064,824,1551,1221,1622,1028,1057,1145,2033,1122]),(40138,[1434,754,1458,936,1424,1380,1357,1002,1550,822,1313,864,1713,1368,2040,964,671,849,1347,1644,1286,1694,1124,823,2081,1083,1569,1074,1294,1185,1633,402]),(38568,[1188,955,1058,2301,1400,1814,984,1747,809,482,1553,1305,1621,657,1257,1052,1036,1525,755,1002,1659,795,1025,887,1150,1086,1435,1057,1199,1069,1130,1575]),(39454,[1379,954,1174,1050,1837,1542,940,1114,1160,1742,1417,1435,602,675,672,1440,1551,2063,1667,1354,1109,1225,1457,832,1269,1257,558,1040,1709,1305,1461,464]),(39216,[828,2028,455,796,1811,1511,1024,811,1380,760,1221,504,1055,1233,1241,998,1014,1356,1308,1508,1602,1763,1225,2073,936,1574,1406,1261,1231,1390,735,1178]),(41597,[1033,1000,1614,1682,459,1498,1565,1001,1462,1250,742,1587,711,1598,1418,1314,1121,1119,1441,1199,2014,669,1711,1566,1466,1681,1117,2056,1365,1596,714,828]),(43786,[1342,1064,1074,1114,1394,978,1654,1995,1398,1142,1851,1343,1460,1998,827,1319,1995,926,1624,1508,1551,1255,1286,801,899,1410,1563,917,1350,2131,1299,1318])]
private def n7_7 : LNR := [(38991,[1447,1268,1308,1041,988,1229,1231,1425,1271,1065,1222,1300,1454,875,1194,1155,1383,1110,1635,976,1052,1337,1384,1203,988,1440,1046,1294,1110,1001,1225,1334]),(37445,[786,933,972,1309,866,1471,1275,1223,1017,1467,1100,833,1043,727,1086,437,1866,1140,1048,1184,751,1448,1045,1070,1544,368,1564,1536,1065,1992,1357,1922]),(38019,[1390,603,860,1191,1425,1242,1042,951,1103,1233,1059,1426,1321,1349,1803,715,1380,635,1577,1748,1615,1696,1094,1056,1904,1067,1299,902,978,550,1488,317]),(41218,[1150,977,1603,2192,1816,1823,349,1718,886,1132,1528,1445,1742,1412,1262,1275,1509,1428,953,961,1367,880,779,792,1331,1767,1542,1256,1073,940,801,1529]),(39252,[1551,1549,1218,1199,1500,598,1250,718,1326,1074,2355,1139,793,1573,1111,1582,999,1251,1752,1049,955,786,1335,828,1940,683,927,1625,1053,1118,759,1656]),(39585,[467,1943,775,1061,1789,1383,1146,884,1583,770,1113,255,1586,1195,890,1347,866,1341,1110,1370,1492,2013,1507,1817,1031,1554,1430,1722,1269,1023,728,1125]),(40561,[406,1084,1711,1399,881,1306,1658,1107,1295,1476,786,1632,946,1435,1583,1037,957,1101,1514,1104,1732,380,1672,1485,1286,1682,1055,2149,991,1645,985,1081])]
private def n7_8 : LNR := [(38217,[1347,1167,1323,982,1237,1398,1211,1367,1100,1220,1071,1291,1635,1079,1126,1360,1182,1125,1504,816,1110,1223,1399,1269,1042,911,1067,1089,1265,1112,1016,1173]),(39334,[1021,2202,784,1237,1193,1225,1484,363,1267,1113,659,1554,1328,1364,1444,1855,1681,1379,1242,972,1119,814,1148,650,995,1275,1575,992,975,1170,2000,1254]),(39912,[1294,1222,1493,1106,430,1234,1662,1682,1311,1773,1658,555,1247,1196,1602,1747,1430,1707,586,1738,1160,741,1511,1779,925,1172,1479,742,671,562,1196,1301]),(41457,[756,1166,1539,1578,977,1303,1027,967,1156,1681,1848,1935,1280,1977,1720,1198,736,1065,1085,1175,639,1925,1154,1341,707,1322,752,1026,1858,1401,1567,1596]),(38492,[1210,687,916,726,964,1578,1077,1026,1084,1749,833,986,1050,591,1339,855,1632,1044,1180,1575,587,1526,758,928,1447,845,1625,2104,1562,1631,1218,2159]),(39697,[1534,691,1034,1656,1155,1215,1388,1319,1194,1041,771,1097,1431,1604,2129,694,975,736,1660,1779,1249,1739,1277,1233,2088,894,1582,873,1082,721,1520,336])]
private def n7_9 : LNR := [(39073,[1607,1357,1320,965,1201,1314,1126,1324,1390,1313,1390,1285,1559,1084,1311,1093,1213,949,1356,771,1113,1106,1294,1339,1153,1201,981,1162,1012,1299,1231,1254]),(38148,[819,2323,712,1479,1052,828,1226,891,1362,1295,864,1341,1071,1084,1139,1796,1742,1098,916,628,1121,1050,978,879,1374,1088,1745,846,1136,1247,2008,1010]),(40385,[1635,1492,1216,1225,1176,1451,956,1764,980,1464,1143,1102,647,646,859,1315,928,2009,1505,1708,1003,1126,1635,926,1313,1653,550,1150,1611,1881,1715,601]),(40807,[903,1027,1355,1457,833,611,1140,913,1412,1655,1517,2020,1714,1062,1726,1305,607,1532,1204,1508,1403,2128,1162,1058,758,1221,710,775,1761,1109,1335,1886]),(38478,[947,903,820,884,942,1618,950,1307,992,1541,613,1037,1270,1237,1349,991,1851,977,964,1460,443,1488,1624,759,1596,826,1106,1900,1469,1401,1007,2206])]
private def n7_10 : LNR := [(38849,[1636,1321,1535,1105,1079,1292,1223,1129,1341,1307,1293,1164,1458,1003,966,928,1126,942,1128,923,1153,1336,1362,1248,1238,1386,1351,1301,1189,1207,1202,977]),(38255,[1486,956,1164,2112,1593,1693,270,1544,876,506,1388,1365,1758,765,1406,1312,1045,1465,667,1314,1528,514,799,966,982,1348,1574,1231,1459,947,899,1323]),(39670,[1473,1367,1122,1107,1488,1633,967,1704,1039,1419,1067,1328,613,796,990,1222,1275,2184,1260,1087,1041,1138,1994,995,1577,1168,267,775,1602,1711,1528,733]),(41013,[724,1387,1738,1295,872,1140,1147,784,690,1425,2107,1784,1190,1497,1663,1198,832,1098,1154,1175,1240,2069,892,1464,988,1306,833,884,1783,1518,1672,1464])]
private def n7_11 : LNR := [(40191,[1355,1477,1453,808,1303,1336,1283,1520,1342,1386,1180,1272,1801,1274,1185,1100,1187,1308,1382,1187,1219,1227,1019,1176,1254,1215,1063,1225,1144,1003,1216,1291]),(39724,[1189,2185,759,1321,921,1564,1609,309,1653,1187,840,1797,1137,1116,1393,1556,1871,1271,1337,1150,1177,953,680,728,968,1309,1878,742,1048,1309,1684,1083]),(39723,[1725,1104,1768,1233,1262,887,1777,1351,1229,2316,1511,665,729,863,1685,1479,1291,1526,537,1296,1141,1152,1343,1422,684,1131,1961,854,1038,742,784,1237])]
private def n7_12 : LNR := [(38791,[1582,1295,1494,1356,1126,1237,1069,1462,1561,1355,1073,951,1203,1230,1165,1042,1109,1184,1278,915,1363,1331,1109,998,1255,1180,1359,1033,1100,1044,1015,1317]),(39941,[1082,1967,861,1404,884,819,1079,729,1166,1199,732,1641,1481,1302,1043,2125,1815,1666,828,590,1277,1295,1330,971,1723,1087,1843,1017,998,1179,1796,1012])]
private def n7_13 : LNR := [(38270,[1412,1531,1317,1143,895,1063,1130,1415,1441,1079,1284,997,1284,1125,1068,913,1071,1042,1312,904,987,1159,1234,1215,1216,1476,1277,1291,1428,1121,1265,1175])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 1024 32 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 1048576 1235 48807200 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 1048576 1235 48807200 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 1048576 1235 48807200 cN7 5 9 = true := by decide
private def cP8 : List Nat := [0,1,4,5,6,8,9,10,11,12,13,15,16,17]
private def cB8 : List Nat := [0,0,0,130,0,130,0,140,140,140,140,140]
private def cA8 : List Nat := [0,0,0,2,0,2,0,2,2,2,2,2]
private def cWK8 : List Nat := [40000,40000,40000,41300,40000,41300,40000,41400,41400,41400,41400,41400]
private def cBK8 : List Nat := [20000,20000,20000,17500,20000,17500,20000,17500,17500,17500,17500,17500]
private def cSh8 : List (List Nat) := [[11,0,0,2,3,5,6,7,8,9,10,7,11,10],[0,11,1,6,2,4,5,11,7,8,9,8,7,11],[0,1,11,3,4,6,2,8,9,10,11,11,10,9],[2,6,3,11,0,1,0,2,3,4,5,7,8,9],[3,2,4,0,11,1,1,6,2,3,4,11,7,8],[5,4,6,1,1,11,0,4,5,6,2,9,10,11],[6,5,2,0,1,0,11,3,4,5,6,8,9,10],[7,11,8,2,6,4,3,11,0,1,1,2,3,4],[8,7,9,3,2,5,4,0,11,0,1,6,2,3],[9,8,10,4,3,6,5,1,0,11,0,5,6,2],[10,9,11,5,4,2,6,1,1,0,11,4,5,6],[7,8,11,7,11,9,8,2,6,5,4,11,0,1],[11,7,10,8,7,10,9,3,2,6,5,0,11,0],[10,11,9,9,8,11,10,4,3,2,6,1,0,11]]
private def cU8 : List (List (Nat × Nat × Nat × Nat)) := [[(4,7,12,10000),(4,7,12,10000),(5,10,12,10000),(5,10,12,10000),(4,7,12,10000),(4,7,12,10000),(5,10,12,10000),(5,10,12,10000)],[(4,7,11,20000),(4,7,11,20000),(5,10,11,20000),(5,10,11,20000),(6,9,11,10000),(6,9,11,10000),(3,8,11,20000),(3,8,11,20000),(3,8,11,10000),(3,8,11,10000),(6,9,11,10000),(6,9,11,10000),(5,10,11,10000),(5,10,11,10000),(4,7,11,10000),(4,7,11,10000)],[(6,9,13,20000),(6,9,13,20000),(3,8,13,10000),(3,8,13,10000),(4,7,13,20000),(4,7,13,20000),(5,10,13,20000),(5,10,13,20000),(4,7,13,10000),(4,7,13,10000),(3,8,13,10000),(3,8,13,10000),(6,9,13,10000),(6,9,13,10000),(5,10,13,10000),(5,10,13,10000)],[(5,8,10,20000),(5,8,10,20000),(5,8,10,10000),(5,8,10,10000)],[(6,7,9,20000),(6,7,9,20000),(6,7,9,10000),(6,7,9,10000)],[],[],[],[],[],[],[],[],[]]
private def n8_0 : LNR := [(350599,[9384,9635,6483,9547,7091,9351,10244,7847,10655,8901,8656,10071,9207,10225,11584,10072,9776,11103,10955,9182,8635,10181,7344,10730,7716,9890,7810,9240,8315,9680,7952,9455,7487,8864,10718,10264,8801,7548]),(328668,[4717,9472,11905,9150,8447,6363,8345,7178,5237,12794,7639,8576,16623,13544,12912,7077,7235,11377,5253,8318,12265,12178,8304,8614,8753,5432,11387,8021,8527,7255,4182,10054,10647,3917,5207,5768,8519,7476]),(342047,[3949,11379,10481,11884,9003,8669,9059,9697,3905,12532,6926,7914,13534,13562,12736,10640,10162,9128,10924,10124,11212,10937,11686,5584,6032,2635,11270,6965,7293,8367,4363,10070,13159,6796,5608,5989,9200,8673]),(304906,[5091,6645,10597,7897,7847,13124,3132,10170,11007,8486,10958,12632,4495,12056,8330,8089,9804,7396,9582,5546,4738,5152,4271,4452,10183,6149,7739,11486,5167,9770,5526,5181,10564,8170,8198,10203,7981,7092]),(343260,[7495,11661,9233,13346,7731,2923,11264,14537,7842,2008,9690,10047,11607,12776,7503,7847,8906,3009,7943,9101,8427,8952,5465,8195,11088,11145,8648,8918,12942,7640,12321,8349,8617,9909,11868,6400,11826,6081]),(322770,[5014,9054,10025,10458,5079,7597,4841,4755,8634,4370,10716,4596,6229,5097,8027,12677,8814,10875,10203,10747,13329,7651,11303,9694,14045,12208,8066,2590,6229,9322,8365,9089,10530,7476,9644,8424,6569,10428]),(332624,[13011,10229,8229,9833,13029,15751,9825,7911,12936,7813,5821,4706,7342,7424,7011,9690,10133,9545,3073,6114,11551,10309,5022,8311,5880,7779,6933,5388,12528,9449,10148,8670,12510,5358,9296,6050,10371,7645]),(345574,[8858,11710,8021,4714,11028,10562,12022,8316,8253,874,10980,11300,8469,9365,8177,6601,7154,11249,7521,13137,6880,7979,13099,11313,9471,4573,9134,13921,10378,13083,9825,9125,8126,7720,6982,7717,4921,13016]),(324111,[3233,4449,8059,4669,11881,6901,10754,9302,5859,11464,8959,7140,7888,5126,8139,8574,9658,13068,11261,8469,8519,5643,9695,8117,5821,12594,9248,11298,11521,13277,10535,5732,6017,10513,7136,5373,13659,4560]),(365130,[12218,10142,8502,7758,14070,4785,7810,13488,10541,12109,10690,5650,7744,12933,4953,6361,12367,10885,9253,9787,10280,7377,9450,11495,10014,9411,9298,7319,8666,8851,4234,8579,6789,11312,9136,13202,12077,15594]),(322041,[12176,4536,9279,8222,7848,7266,6291,13519,8951,8168,10137,12187,7950,2416,12416,10613,9766,7689,8168,5425,4079,14338,13883,9889,4623,9276,7835,5585,8004,4746,10283,9150,6483,5066,6352,8372,9003,12051]),(351399,[10057,10903,7987,5947,10663,11459,11242,9764,8554,2429,11443,11901,11486,10902,4241,8492,4875,11339,8324,12839,7823,8427,15775,11051,7948,7616,8847,14359,7589,12060,10420,7884,9992,5653,7427,9363,4135,10183]),(315808,[13076,12902,7283,10675,8171,6524,5026,4735,4167,9660,2248,7424,10289,6525,8586,5727,11233,11222,7205,9998,5267,5963,7695,4631,9861,8078,7502,11804,5603,6983,14552,8572,6587,11349,9697,10506,8454,10028]),(317084,[9715,4315,7407,8652,6176,9657,7725,12678,5124,9674,8576,13485,7385,3363,9970,8868,7791,8692,8834,6698,3217,12775,10502,11862,6405,9064,6147,6058,12013,2506,9257,9705,8421,4762,6015,9594,10416,13580])]
private def n8_1 : LNR := [(339207,[7822,10301,5183,10039,7521,9453,9496,8085,10646,10078,9000,9934,8417,9782,7243,9603,9273,9469,10523,10716,9257,10103,8575,10686,9754,10761,9211,8476,7994,7356,8201,8736,6136,8349,7462,8543,9011,8012]),(345987,[11125,7895,14101,14372,5425,12828,12128,7398,12183,12039,13221,6492,6705,8310,12450,4700,6256,6633,7517,11939,6045,6334,6711,9275,4480,7940,15387,7392,5869,10723,8584,11290,5780,12553,11773,5624,5657,10853]),(332375,[12110,9602,7160,8812,12381,13425,7642,6431,14608,6033,7471,3804,7822,8753,6368,12561,8524,10598,1352,6242,11347,11825,4125,9247,5766,7815,7679,8661,12313,7402,9745,7553,11185,7195,10556,5721,13876,8665]),(306541,[5681,3192,10002,7059,11558,12148,4281,10635,12328,6672,10173,11758,9167,8724,8058,10603,9923,4465,10079,9994,5160,3867,5030,5518,10741,6728,7984,13083,3698,6116,4065,7246,10207,6912,9477,9645,10527,4037]),(354793,[7564,6287,8518,5893,13934,10409,8216,4998,10482,14195,6253,12671,8965,10480,8164,8517,10903,1657,8351,7448,10502,11249,11041,9441,9823,11468,4685,7830,8083,9359,12077,13032,11466,14560,12796,8269,4706,10501]),(316237,[3478,7066,9437,8590,5366,6006,4816,4325,8800,1617,10417,6102,8306,4018,8631,10872,6665,9850,9087,12618,12022,8723,9922,8230,13166,10149,9783,237,8827,10136,8066,9344,12746,9002,11288,10948,7252,10329]),(317193,[13201,9511,7617,9627,5845,6341,7360,1083,7556,9620,6463,6545,11802,7116,9925,6425,12000,10636,9340,6518,6152,8127,9160,3960,10271,9233,6313,14404,5508,6056,13902,2267,8836,8262,8037,10520,10458,11196]),(355830,[8832,10353,9188,7565,11059,10803,13669,8790,7400,1885,10748,9852,9185,11507,5106,9881,9160,12273,7063,13149,8154,8043,15283,12289,8553,4049,6408,13976,8452,13295,10620,8014,9894,6922,6270,10532,5950,11658]),(330753,[6599,6685,9162,4288,12366,5361,12260,8438,4204,11625,8152,8810,3026,7181,8666,8598,9515,12941,10868,7967,6428,6550,11514,9286,4509,14354,10896,9476,8424,11935,11335,9087,10061,8718,9463,6855,13250,1900]),(369920,[13951,11062,8304,5485,13169,4687,7975,14023,10647,11949,10659,7515,7411,12150,10628,5576,8815,10608,10516,9260,14062,6568,11266,9379,8429,9466,10540,6240,9969,9091,4406,5805,8993,12697,7885,16687,11248,12799]),(342059,[5845,7977,8163,9518,13132,6998,9738,13059,6036,10837,5520,5178,2149,5832,11590,10818,12258,14222,7191,6832,7236,9202,11924,6286,10630,12866,12581,12511,9751,14074,10878,9693,7064,10450,7581,5476,8263,2700]),(341214,[7023,9778,8443,3344,10364,10872,13679,8366,7804,3536,10120,13423,9390,9893,8102,8242,6296,11918,8269,13479,5932,8190,9381,10621,8458,5293,5685,13758,11080,13819,11403,8044,8366,5315,6381,9170,4490,13487]),(315757,[14441,10392,9337,10192,5744,7578,8007,4321,6213,8372,516,8037,12175,8385,6537,6416,9480,10167,12356,7058,8106,4215,11324,3564,8740,9078,9514,10251,7249,5805,12883,4149,6540,9865,9379,9480,8938,10953])]
private def n8_2 : LNR := [(358920,[9985,8601,8154,8726,6987,9346,10468,9600,9720,8479,9188,8564,10078,9706,10170,9539,7908,10680,12397,7479,10325,9124,9684,8630,8154,9171,8255,9877,9884,9371,10848,10997,8533,9059,10992,10945,11011,8285]),(344977,[8170,12716,10322,13976,8275,5220,13122,14324,6182,5340,10030,9728,11194,12388,7196,9666,11650,1173,8777,7368,7281,6139,5601,7957,13526,12279,9178,6992,14088,7483,11133,8430,8958,7480,8854,6603,8772,7406]),(337885,[7294,3239,7887,6193,10937,12327,7928,5259,6652,12714,6520,10831,7776,12406,7363,6040,9323,2025,6790,5756,12640,13611,10309,12671,10023,10040,5359,9671,6205,11180,12331,11019,8439,13620,11946,8395,5191,9975]),(318692,[12054,13102,5083,7797,13169,14814,8844,7955,10448,7792,8404,1416,10058,6183,6900,9035,6170,7648,2882,7302,9693,8119,7308,9202,6385,6669,5330,6971,11722,9583,7016,9494,11430,7246,10030,6616,12530,6292]),(314646,[6894,7251,7957,11885,9112,12673,2877,9894,10084,8360,11145,12419,5516,9063,8931,8675,8172,7582,10526,5929,7796,1086,6283,6083,9786,9002,5729,16664,3778,7997,5336,8796,11520,6063,7985,9570,9872,6355]),(321619,[5999,3799,8583,6126,12646,7460,13720,8851,5543,10770,5907,8462,5008,6756,8701,10505,10470,12160,10030,8454,9215,6341,10679,10889,6516,13755,11953,8555,9436,11820,8325,5503,4449,9735,3910,7333,10804,2451]),(357643,[11112,11544,8306,4886,13171,5092,6253,13233,9941,13308,10876,6636,4934,11821,6046,3466,11147,10888,10224,11116,11917,9925,6801,13370,11027,8215,11051,7579,10558,7955,6107,7135,6440,8262,9989,13010,10842,13460]),(326855,[10258,6423,10193,11126,6080,7910,4170,12947,7871,10175,10349,13046,7938,2953,10468,9714,8489,10069,9788,6343,4113,13550,10330,12452,6393,9890,3993,6755,12131,5012,9810,7714,8044,6949,3615,6747,10603,12444]),(311625,[12364,10682,5405,10003,7574,5703,8875,2131,7668,10893,4958,8757,11891,8106,4404,8932,14064,11866,6411,8281,3751,5290,9036,4096,8260,5590,7008,8782,4810,5348,14168,4878,8748,9481,10829,11777,9906,10899]),(304327,[11475,12479,10186,8025,6661,4566,7521,1412,6606,9115,3182,8355,10835,8174,6994,7404,8918,9859,8747,8450,5369,7776,6714,3462,6901,8943,8323,9533,6861,7360,12818,4188,4679,11710,5977,13417,9767,11565]),(320926,[10679,7746,7954,8845,7379,8317,5667,14391,9443,8250,9846,11894,12311,3287,7602,9092,6688,8866,9962,5129,1647,16796,10810,11632,5249,9832,7179,5989,7272,6250,6928,7528,7844,7728,7232,7815,8361,11486]),(359472,[13340,8451,7657,7387,12664,2732,2513,16069,10583,12255,7297,6836,4934,10377,9301,8209,10874,12993,6526,11719,13044,11226,6341,7957,12615,8113,12542,10195,9146,10219,6798,9635,7671,8133,10614,13845,6690,11971])]
private def n8_3 : LNR := [(347116,[9396,10041,5988,9878,7008,9575,9678,8599,9233,8155,9362,9549,8740,9493,11172,6916,10240,9593,9864,10150,9036,10391,7906,11962,9068,8720,8322,9425,7312,8896,9315,9019,9169,8523,10995,10502,9416,6509]),(335161,[4426,8468,11383,8144,7044,4274,9592,7642,6545,12796,7284,8225,15190,9696,14159,8740,9569,12085,8917,8101,13793,10292,10045,5906,8478,2830,7545,11304,8508,7781,5121,12775,10034,4154,9519,3321,11895,9580]),(356724,[12057,5784,15425,12360,5874,10484,13093,9398,12253,14213,11929,5319,6492,6153,11422,11117,6251,5704,7475,16453,6163,8966,9086,7704,7140,7577,12836,9401,7212,8325,8880,8414,7816,11149,11756,7955,7409,9679]),(336304,[4454,11459,12123,10562,9086,7077,9145,9294,4557,11567,5795,11558,12915,12904,13388,9512,6381,10301,6537,10327,14238,11507,11650,6421,4955,3573,9588,7579,6380,7225,4320,7890,10786,7389,7548,6515,11551,8247]),(309767,[8185,4621,9865,7858,9461,13015,4013,10621,8895,5363,11527,11250,7009,10202,8712,9675,8069,6015,14426,3915,6826,3285,5488,5544,9568,4928,10472,12280,4305,9223,4786,7249,10804,7832,11529,8600,7383,6968]),(346982,[9235,10955,7461,14561,10054,3757,8729,16054,5612,5947,7575,7442,10278,13450,11343,10059,10419,5064,5399,6827,6889,6503,7004,5631,14023,13639,9579,10227,10551,11383,12018,8924,7932,10406,9090,6924,8170,7868]),(334203,[10451,5790,4685,7241,11811,8920,9864,2575,8097,11870,8302,13969,6171,10363,9976,7985,8125,1130,6418,7345,11373,10692,11629,8234,10811,12085,4992,9734,9743,8816,6656,12580,8588,13090,9381,7754,5550,11407]),(322583,[5181,8822,8730,7238,2701,9363,4948,6807,9128,4528,8232,6046,9496,3294,8386,12659,8681,10888,8464,9311,12506,8309,11108,8125,14654,11708,9482,3060,9442,13205,5341,9838,8478,9318,9253,11245,5801,8807]),(350913,[8929,8820,11279,5584,11555,10368,14002,8631,8345,1392,10617,10359,10172,10989,6783,9851,7725,12576,8013,14005,8762,7939,11064,11156,9045,5323,6462,12875,9574,12840,13091,8952,8757,6678,4058,8992,3997,11353]),(327300,[5970,8071,10060,6042,12047,5381,12040,8276,8309,9380,4729,8478,2254,7128,7968,6581,9018,11353,11189,7436,6670,6363,14164,11822,6331,13203,12016,9474,9440,10615,9054,8378,9016,10803,7369,4588,13289,2995]),(364834,[11596,10779,9214,4188,13626,3677,5926,14107,10654,14433,12141,8016,7234,10782,4699,6631,8108,11547,11061,8800,13749,9080,7929,11217,10376,9139,10784,8301,10785,8906,6920,7922,6594,7531,10767,14640,10664,12311])]
private def n8_4 : LNR := [(354568,[8115,10202,6285,9105,7421,10312,11198,9325,9091,10245,9158,9176,9260,9472,10947,12743,9623,8757,9992,9413,8210,8269,9818,10226,10061,8465,8165,8760,8692,9079,8396,7387,8148,10321,9643,10800,10159,10129]),(342695,[14841,4461,14303,13782,7655,8255,13134,6483,10442,12555,8574,7714,6510,9474,12282,6636,2661,8901,7275,12670,5312,6490,8830,8891,8765,7868,11582,7268,11400,10025,6414,7558,10005,11591,10220,10110,4550,7208]),(349281,[11699,7008,12570,12859,4401,9994,12495,9026,11581,12967,12742,6541,7875,5175,9617,3983,5161,7518,7297,15606,7788,7290,7526,8482,6568,7396,12879,10677,9347,10624,8501,7716,9696,13978,12204,6907,6972,8615]),(326218,[12202,12862,4584,11874,15785,13359,5509,11596,7787,9327,3186,3624,5335,6008,9454,9884,7494,12102,2279,6500,9546,11716,4119,5306,8660,7920,9819,7735,9798,9292,9916,10203,11359,5398,10078,7300,9325,7977]),(317435,[7101,8609,9726,8098,7783,11790,5132,8051,12105,8763,12499,14434,1467,10208,8384,8190,10712,4954,9374,7817,5506,6271,7090,2778,11066,8513,8574,12743,5272,7971,4462,8805,11259,4359,8810,10663,11250,6846]),(341381,[9664,10725,11752,11444,5408,7107,11107,14264,5716,5325,9955,12410,11856,12511,7434,7737,10942,4029,7981,5671,10501,5914,4540,7368,12827,10863,9973,6078,15244,9232,12166,6884,6835,7838,10272,8001,8305,5502]),(347846,[9582,7708,8333,7996,10272,11524,7929,3350,8701,12375,8627,12313,8844,13831,4698,9827,7370,4747,10480,7820,12443,16100,8042,6341,8961,12453,4298,8241,10280,11828,8728,11801,7794,16120,7510,7084,4720,8775]),(315770,[12643,14144,8585,6733,6529,7976,6546,3659,9673,8526,2525,6294,11746,7439,8772,5457,9860,8155,12829,5880,4355,6109,9245,5873,9933,9969,11736,10912,3451,5113,14959,6539,7865,10359,6556,7370,9397,12058]),(355619,[10638,11092,8121,4802,12484,9063,10465,7971,8744,3366,13480,12124,10667,8674,8545,8343,6617,11491,6491,11858,8046,8444,14406,10695,11719,5546,9373,14179,11837,12996,11837,8812,8642,4992,6121,7948,3968,11022]),(325478,[6089,5322,9793,8052,12394,5979,12447,7873,5695,9224,9440,9029,4134,6056,7552,10045,12758,13003,8996,7000,9924,7516,10607,10474,3679,11600,11744,9571,8521,12782,9254,6555,4232,11824,4304,7307,12188,2515])]
private def n8_5 : LNR := [(346342,[9197,8065,5212,9116,6058,8823,10886,9319,10400,10078,10129,9479,11282,8921,10313,9706,8475,9972,10748,8606,9285,9738,8319,8485,9695,9443,6795,8850,9314,10576,8842,9760,7228,8885,8805,9907,9664,7966]),(340229,[5477,9618,8728,12491,9040,5671,11207,8552,3508,12560,8344,8249,11871,13399,10230,12102,11103,11366,7769,7115,11288,11174,10737,6664,7897,3149,10125,9372,5671,7249,2332,9827,13387,9169,7269,3558,10153,12808]),(358473,[7718,4722,12351,7960,9298,13676,6858,4863,7706,13177,3682,12732,9719,11058,6699,8356,9619,3761,7094,6813,13018,9393,11351,12405,11959,11271,6736,10481,11158,10051,11117,13463,6536,12625,12741,9073,7695,9538]),(306383,[4864,9207,9152,7662,3398,9112,4627,5829,6840,3517,8976,5770,5522,5977,8199,10186,8786,9543,9638,11545,13797,10176,9139,8812,12444,11440,7634,1583,10824,8184,7102,5928,9919,9758,10075,10658,3665,6895]),(328169,[12735,9562,5818,7976,12112,14796,8568,9054,11529,5800,8516,3320,9059,6222,5837,10852,6791,9848,4999,2497,11609,11288,4072,9024,4664,8117,10007,8197,11401,10792,8875,8923,11857,6843,12363,5951,9960,8335]),(314763,[6880,7850,7612,9255,13191,11472,447,13123,8334,8036,7528,10848,3610,10491,10732,8139,9548,10555,8987,8704,5812,7333,4138,2235,14817,5498,9038,14955,4035,8954,8017,8797,8836,6339,9135,8603,7740,5139]),(368870,[11838,11828,10866,5596,11693,6017,6502,14447,11811,12724,11792,8503,7213,10028,8988,5471,11110,11685,9197,8849,15596,4354,9201,11394,8405,9037,9172,7403,12008,6566,7002,7438,7004,11802,7163,15157,10296,13714]),(321878,[11547,4986,10536,10753,7796,8438,5326,12802,7052,7604,10966,11734,8413,2668,9844,9013,11038,9222,8280,5349,3378,15416,11766,12111,4980,9232,7570,6000,8674,3987,8392,9331,7108,6607,4727,9490,8651,11091]),(299982,[11266,13341,7655,7168,7070,4531,9778,2205,7298,7918,3224,7244,10913,7606,6331,6039,8991,9428,9943,7825,5025,7013,6218,3752,5136,6290,9852,9498,2665,6472,14731,8799,6622,9587,8754,13848,9470,10476])]
private def n8_6 : LNR := [(353339,[8633,10173,8137,8997,7406,9560,10366,8762,9208,10092,9627,9609,8712,10049,12183,10840,9424,10218,9492,8134,6719,9103,8043,11728,8501,9597,8936,7718,7315,10358,10507,10108,9021,7635,10499,10601,8978,8350]),(346355,[8106,13964,8825,11178,5921,5550,10793,14179,5810,4941,10189,11601,10083,12009,6450,11115,12359,2025,8112,8574,9293,9172,4939,6195,10576,11902,9239,8977,15350,10055,9397,6103,6932,10014,10967,8672,9997,6791]),(337257,[12640,4193,7035,4436,9172,11013,6695,6095,6662,11042,9246,11765,11893,10849,6875,8643,7573,4080,9161,2867,12394,10980,11896,9565,10229,8571,6089,8683,8317,12600,8616,13502,6302,14312,13827,6475,5557,7407]),(315340,[6884,5931,6732,9521,6103,7236,2086,9584,7139,6254,4362,4759,6501,6609,10179,10603,7384,12587,6733,13278,12391,10064,8680,6522,14711,12986,10305,2967,6394,12286,7988,9739,8732,8526,9004,9582,4596,9402]),(308585,[10862,11638,4954,8426,11020,14198,12801,6503,10691,7950,5655,3773,3794,5308,8367,7003,7533,4833,3956,4937,10158,11341,5298,10295,9130,5315,9498,7020,11863,7971,7333,8457,10899,3478,9321,6426,11068,9512]),(329794,[5783,7841,8431,6470,13049,5647,14065,8764,7638,9510,7373,8033,4145,4212,7150,9288,11872,12769,11727,7750,8120,7182,12844,8205,7357,12645,10694,10713,9935,10722,7020,9654,5851,9925,7871,5832,12069,1638]),(345149,[12151,9013,11722,3774,12017,3151,6926,12910,11347,12743,9763,5218,5913,13179,7312,6614,8785,10765,9422,7793,13153,6434,7053,12377,8183,8679,8960,8009,10815,6561,6901,8752,6150,8906,8241,15510,7580,12367]),(324458,[8544,7016,10834,10427,7201,7555,3636,13582,8012,8120,9060,10951,10756,2316,8388,7549,7211,8816,10549,6927,2608,15562,10070,12749,6117,10728,5590,7973,10206,3793,9051,7529,9123,9402,4974,9248,10881,11404])]
private def n8_7 : LNR := [(346015,[10004,8973,7632,10638,7760,7347,10508,7614,10743,8531,8748,10457,9392,9339,9597,8808,8355,9807,12250,9022,9528,9120,6604,11174,8600,8760,8090,7674,8193,9746,10290,11208,9638,8060,8413,10111,7948,7333]),(337606,[4614,12628,11698,6902,8425,5557,9845,8157,7271,10780,4258,10624,12639,11768,12943,7494,8902,9269,9282,8630,11367,10727,10075,7107,7312,5240,13377,8309,7148,6909,3565,10745,15446,9147,5227,3170,10337,10712]),(349045,[10868,9028,12782,10823,6530,8728,11405,8256,12971,16523,14303,6260,8220,5590,10861,8191,3326,5419,6152,13505,5908,7616,9870,9335,9730,5447,15040,8566,10976,8793,10380,5852,9323,11517,11346,8256,4759,6590]),(362682,[12405,8716,13936,11931,4361,10525,10348,9047,12789,14082,14315,6462,7398,5025,8148,11120,5777,9127,8068,14786,8627,6995,8796,6800,7320,7582,12145,12700,10993,7265,9845,11412,6566,14349,9833,5859,9029,8200]),(307969,[7012,4789,11131,9979,11327,11112,2887,9409,13872,5540,10409,12849,6794,10727,10345,7050,9032,5333,11135,9111,6199,5414,5158,4775,8004,9268,6967,11994,2035,8980,4242,7263,7621,6680,9780,6424,10555,6767]),(342173,[8017,10592,9083,11332,7864,5099,12130,15585,5835,3321,10355,9219,13251,13634,8700,7565,9753,3095,6252,8533,7810,7730,7204,6225,12654,11304,8438,6492,13143,8378,11950,7713,8309,9525,11064,7585,12181,5253]),(345234,[9626,5316,6179,5767,10397,13349,9823,6848,7180,14217,9545,11090,8714,12002,4449,7938,9635,3370,6629,6047,12376,14512,11060,8442,11675,9696,3847,9173,5803,10642,11513,13464,7416,15029,9016,7490,6615,9344])]
private def n8_8 : LNR := [(362656,[9021,9635,6755,9679,7909,9444,9524,9079,11215,9250,8703,11419,11029,7575,9875,11221,7928,9990,10679,10033,9977,9365,7671,10739,9805,10549,9849,10741,9137,8327,9379,8995,9884,9396,10155,10410,9813,8501]),(342882,[2433,11981,12993,11566,10707,4540,8318,5964,7422,11578,8726,10236,14451,9076,11481,9872,11705,10413,7992,7529,13517,11112,10205,6594,7145,2978,11757,10076,8986,6486,5142,12513,10408,6997,7309,4821,8321,9532]),(343716,[12026,4197,15224,12859,6288,9261,13642,9774,12040,14440,12046,4634,7961,5934,8447,8098,6726,7730,9382,12818,6815,8104,8281,7857,7670,5507,12310,9009,10355,8444,8519,9703,7667,10739,11366,8820,3073,5950]),(324123,[13437,7800,7339,9048,12825,14211,9982,5532,11976,6433,6748,2131,9241,9772,8250,10338,7135,9436,172,5218,10186,10023,4147,11254,7762,8732,8078,8141,10921,7204,7296,8644,12161,5470,7971,7460,13581,8068]),(314769,[7486,6751,10238,7687,10823,12374,2981,10228,12414,7193,10986,12232,3771,11609,8760,11555,7675,6458,11516,9810,6192,4500,7199,2842,10596,6617,6975,10896,3962,6170,6430,9305,9438,9102,7421,8913,10802,4862]),(349620,[8194,12947,11331,12428,6827,5745,14109,16409,6055,3682,11440,9252,9865,12069,10006,8822,9581,2540,9043,6641,7641,7754,5116,6170,12314,12643,9139,6811,11411,9994,12678,10827,7311,8756,8435,7002,10092,8540])]
private def n8_9 : LNR := [(350755,[8669,9169,6947,8107,7036,10662,10706,9526,9944,7983,9679,8494,10925,8326,10418,9692,10742,10397,9665,9959,8397,10275,9667,9657,9584,9705,8176,10300,9127,7172,7304,10325,7666,9851,10210,10811,8996,6486]),(316134,[3080,10400,12552,7625,6648,4712,7203,10473,6008,11153,4311,6383,13983,12492,11985,9886,8519,8663,7294,8283,13139,8964,8186,9935,2922,2602,8345,10659,7075,7143,5954,14051,10033,5089,7955,6123,7942,8364]),(306479,[3988,9110,6867,8718,2465,6907,5759,6181,8907,4631,10355,6936,5881,4728,5947,10832,7178,10562,8513,13822,13529,8336,8537,8517,13662,10635,7758,0,5889,9263,9106,8434,11211,8466,9059,7955,8167,9668]),(335955,[11022,9293,8458,9285,14329,15729,12332,7879,11108,5577,5475,3185,8019,5107,7401,9765,4901,8653,6578,4869,13430,11430,4417,7149,8180,8869,10144,8463,10568,6807,9365,9616,10927,6851,8610,9061,12797,10306]),(319502,[8205,8823,9773,10965,9122,13627,2820,9854,9061,8512,11220,10511,5678,9459,9185,8892,8234,5700,14018,7040,6320,3506,5952,4679,8773,6572,6322,13866,5507,12026,3274,9322,12803,8255,5617,11508,9737,4764])]
private def n8_10 : LNR := [(348476,[8365,9185,8998,9437,7705,8529,9725,8057,8649,7584,7905,10431,8410,9524,10168,9457,8776,8772,10100,9521,8071,9694,7125,13735,9676,9712,9868,8946,8455,6485,9671,8667,10748,10790,9941,10113,9556,7925]),(355579,[8961,4869,6848,5310,12308,13610,9410,6454,6543,14504,7829,13229,9446,9490,7272,7749,9412,2155,9091,7425,12957,10230,11846,6856,10732,13076,4749,9558,8146,8586,10191,14466,10224,14437,11319,8545,7094,10652]),(314884,[5011,8143,8781,11454,5698,9038,4693,5267,6558,4595,10757,2714,7716,5491,9244,10424,9420,9948,11381,12676,13816,7254,10519,9099,12069,12725,5929,1628,7360,10853,7902,8211,9107,6574,8077,10099,4892,9761]),(326079,[10205,11945,9305,10112,12816,15479,9495,6251,10889,6138,8660,2689,7780,7969,9032,7405,5071,11266,1924,4112,9709,8419,3026,10820,5897,8896,6689,5846,9524,10086,8550,9130,9828,8079,11305,6721,13402,11609])]
private def n8_11 : LNR := [(348977,[7552,6968,7778,9271,7300,8901,8535,7106,9885,9270,9264,8835,10384,10154,9979,8667,11105,9785,10362,7877,7997,9117,8317,11113,7753,8758,10765,8698,9271,10984,9811,10127,9710,7819,10694,12005,8729,8331]),(339070,[2717,12434,9508,10156,9309,6190,8059,8345,7008,11165,6440,9857,12776,14265,11231,10222,8582,11274,7641,11336,11706,11876,8931,7178,4540,5488,11624,8705,8745,4922,5368,9493,12456,7551,8977,2402,9597,10996]),(346538,[11305,6583,11064,11862,9555,10077,11969,7499,11950,15317,11251,6443,9466,5871,10564,9285,3330,5859,9052,15153,4676,8795,9362,9037,11722,4358,11817,8478,11840,7060,8617,5751,8399,11081,12653,8151,6423,4863])]
private def n8_12 : LNR := [(358980,[8702,9636,6260,9175,7186,10696,9221,8171,10393,10030,8852,9869,10504,9268,9263,10036,11073,9818,11030,9286,8253,8631,8827,10593,9261,9399,10277,9243,10674,8430,9109,10582,10315,8538,9112,11930,9926,7411]),(326136,[1875,10340,9929,10730,6784,7193,8241,9608,6957,12802,8226,9919,14526,11853,11025,9194,8404,11577,8173,7392,14148,8037,10165,6247,6170,4357,11023,9353,7609,6093,5242,12066,9014,5966,6420,3083,6926,9469])]
private def n8_13 : LNR := [(351483,[8759,10114,6539,9395,8367,9932,8630,7976,11318,9754,8983,7996,9603,11034,10560,9863,12511,8099,9621,9796,8035,8349,9382,11608,7495,11212,9415,8696,9067,7939,9435,8568,9893,8435,8576,9523,8188,8817])]
private def cN8 : List (List (Nat × List Nat)) := [n8_0,n8_1,n8_2,n8_3,n8_4,n8_5,n8_6,n8_7,n8_8,n8_9,n8_10,n8_11,n8_12,n8_13]
private theorem okm_8 : s105Meta cP8 cB8 cA8 cSh8 cWK8 cBK8 cU8 8192 38 cN8 = true := by decide
private theorem okc_8_0 : s105Hoist cSh8 cWK8 cBK8 cU8 67108864 8856 2980291968 cN8 0 2 = true := by decide
private theorem okc_8_1 : s105Hoist cSh8 cWK8 cBK8 cU8 67108864 8856 2980291968 cN8 2 3 = true := by decide
private theorem okc_8_2 : s105Hoist cSh8 cWK8 cBK8 cU8 67108864 8856 2980291968 cN8 5 9 = true := by decide
private def cW8 : List (Nat × Nat × Nat) := [(3,0,1155),(5,0,3276),(7,2,55),(8,4,655),(9,4,656),(10,2,681),(11,4,9652)]
private def leafMasks : List Nat := [245242,237054,241391,245235,245486,245485,245238,237501,245619]
private def leafWits_10 : List Nat := [137920,315233,335521,7234,41283,69444,233925,61442,233922,243686,243681,65447,243684,128032,128035,128038,204039,148134,325640,359332,346083,137928,251680,346086]
private def leafWits_11 : List Nat := [66245,41282,74240,257284,203361,203366,66242,111234,963,203364,107233,167841,149287,336032,336038,336035,308039,356134,429640,255332,74243,409768,409766,167840,44128,252131,132837,132836,359333,263045,233120,275046,42087,21128]
private def leafWits_12 : List Nat := [252128,151333,236836,356131,236837,222725,338726,316960,62247,968]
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
private def l1Pts : List (List Nat) := [aP0,aP1,aP2]
private def l1P1000 : List Nat := [130,140,140]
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
    detNat a b c d != 0 && lid < 3 &&
    getDNat p1000 k <= getDNat l1P1000 lid &&
    gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l1Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridMaxLine G <= 4 && gridNoTwoEmpty G && gridFullDiff G &&
     gridClassifyH1 G == 3 && 1411 <= gridSumSq G && gridSumSq G <= 99999 then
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
private lemma l1_bound_of_idx (lid : Nat) (hlid : lid < 3)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l1Pts.getD lid [])) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((getDNat l1P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero] at hg ⊢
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
  | 2 =>
    simp only [l1Pts, l1P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    have hlt : ∀ p ∈ aP2, p < 25 := by decide
    have hlen : (pairsList aP2.length).length ≤ 45 := by decide
    have hrat : ((140 : ℝ) / 1000) ≤ ((7 : ℝ) / (50 : ℝ)) := by norm_num
    have hb := spHerm_of_slices3 aP2 7 50 32 8 aH2 aG2 hlen ok1_2_0 ok1_2_1 ok1_2_2 g
      (fun x hx => hg x (by rwa [setOfGrid_gridOfPts aP2 hlt]))
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    push_cast at hb ⊢; nlinarith
  | _ + 3 => omega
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 2044 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 3037 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2689 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 2100 40 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1536 2019 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 3072 4560 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 2837 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 1024 1235 32 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP8 cB8 cA8 cSh8 cWK8 cBK8 cU8 8192 8856 38 cN8 okm_8 okc_8_0 okc_8_1 okc_8_2 ψ hψ hsupp ?_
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
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 1411 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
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
      gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 →
      1411 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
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
  have hφ_cls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 := by
    rw [hφ_supp, gridClassifyH1_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1411 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 99999 := by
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
    (hlo : 1411 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 99999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 3) &&
      1411 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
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
    (hlof : 1411 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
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
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3)
    (hlof : 1411 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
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
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hMax2 hNd3 hEmp hSsqLo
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
  have hssq_lo : 1411 ≤ gridSumSq (gridOfSet S0) := by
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
end Support14H1L3S2Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  Support14H1L3S2Proof.solution_aux
