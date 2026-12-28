import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
namespace Support14H1L2S2Proof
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
private def cP0 : List Nat := [0,1,2,3,5,6,7,8,10,11,13,15,16,17]
private def cSh0 : List (List Nat) := [[11,0,1,1,2,3,4,5,7,8,10,7,11,10],[0,11,0,1,6,2,3,4,11,7,9,8,7,11],[1,0,11,0,5,6,2,3,10,11,8,9,8,7],[1,1,0,11,4,5,6,2,9,10,7,10,9,8],[2,6,5,4,11,0,1,1,2,3,5,7,8,9],[3,2,6,5,0,11,0,1,6,2,4,11,7,8],[4,3,2,6,1,0,11,0,5,6,3,10,11,7],[5,4,3,2,1,1,0,11,4,5,2,9,10,11],[7,11,10,9,2,6,5,4,11,0,1,2,3,4],[8,7,11,10,3,2,6,5,0,11,1,6,2,3],[10,9,8,7,5,4,3,2,1,1,11,4,5,6],[7,8,9,10,7,11,10,9,2,6,4,11,0,1],[11,7,8,9,8,7,11,10,3,2,5,0,11,0],[10,11,7,8,9,8,7,11,4,3,6,1,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(1,6,7,20000),(1,6,7,20000),(4,9,12,20000),(4,9,12,20000),(5,6,10,20000),(5,9,13,20000),(5,9,13,20000),(5,6,10,20000),(1,6,7,20000),(1,6,7,20000),(5,6,10,20000),(6,10,11,20000),(6,10,11,20000),(5,6,10,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(5,9,13,20000),(3,9,13,20000),(3,9,13,20000),(4,9,12,20000),(5,9,13,20000),(6,10,11,20000),(7,10,12,20000),(3,9,13,20000),(7,12,13,20000),(7,12,13,20000),(3,9,13,20000),(7,10,12,20000),(6,10,11,20000),(7,12,13,20000),(7,12,13,20000)],[(7,8,13,20000),(7,8,13,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(7,8,13,20000),(7,8,13,20000)],[(3,11,12,20000),(3,11,12,20000),(7,8,12,20000),(7,8,12,20000),(4,10,12,20000),(4,10,12,20000),(5,10,13,20000),(5,9,11,20000),(5,9,11,20000),(5,10,13,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000),(3,11,12,20000),(3,11,12,20000),(7,8,12,20000),(7,8,12,20000),(5,9,11,20000),(5,9,11,20000)],[(7,8,11,20000),(7,8,11,20000),(5,6,8,20000),(5,10,12,20000),(5,10,12,20000),(5,6,8,20000),(5,6,8,20000),(6,9,11,20000),(6,9,11,20000),(5,6,8,20000),(5,10,12,20000),(5,10,12,20000),(7,8,11,20000),(7,8,11,20000),(6,9,11,20000),(6,9,11,20000)],[],[(7,11,13,20000),(7,11,13,20000),(8,10,13,20000),(8,10,13,20000),(8,10,13,20000),(8,10,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(84007,[2608,3108,1942,1979,2995,2855,2508,2093,3043,2562,2185,2603,2727,2579,2414,2965,2536,2675,2673,3035,2703,2647,2486,3470,2762,2502,2132,2456,2553,2971,2276,2964]),(78396,[802,2220,3534,3808,2027,1887,3239,1940,1890,1895,1378,2180,4054,2756,1798,1893,2745,2025,3097,2121,3418,3097,2285,2898,3152,2563,1752,1555,3038,1167,2322,3860]),(86149,[2280,1723,2316,3149,2068,2093,1447,4082,3282,1628,3285,3576,2956,3452,2658,2627,2507,1849,4213,3936,2092,2168,3124,3197,2243,1449,3835,2432,2963,2686,2207,2626]),(84909,[2461,1829,3255,2348,2075,919,1020,2996,3878,1619,3236,2741,3092,3389,3437,3052,3323,1809,3067,3185,1629,2624,2600,2975,1527,1810,4138,2725,3352,4030,2208,2560]),(78876,[2734,3778,3267,3432,2392,3456,3035,2127,1236,1869,1871,3579,853,3011,970,2982,2997,2556,2019,3807,962,2292,2267,1780,2419,2593,2811,2819,2603,2560,1790,2009]),(85037,[2886,2409,3340,2066,2563,2824,3739,2628,1614,3085,2223,1351,3606,2558,3617,4418,2256,1989,2224,2677,2435,1323,2306,3118,3199,2961,4553,1917,1200,2547,3341,2064]),(79157,[1483,3433,2441,2126,1747,3499,3165,2471,4470,1561,3503,387,2690,2352,2252,2480,2084,3229,3623,2143,1713,3179,3162,1290,2137,3091,2224,2333,2108,2181,3017,1583]),(83511,[2270,1297,2984,2732,1909,3003,3886,3306,3148,2919,2140,2618,1235,3001,2399,2297,2729,2770,2658,1177,4136,1044,2125,2784,2288,2576,1744,3375,2991,4652,2570,2748]),(79448,[2536,1614,1554,2019,3134,2587,3073,1213,3056,2442,4374,3401,1444,2372,2348,2481,2159,1577,1836,2248,3706,2875,2071,2640,3134,2670,3484,2781,3328,921,2633,1737]),(86506,[2586,3326,3587,1938,3480,1685,1599,2989,2324,3512,3244,3579,2474,3400,1921,1005,2718,4340,3161,2789,2375,1931,1971,3145,2465,3633,2876,1885,1189,1877,4452,3050]),(75075,[2528,3393,3140,1852,1993,3124,1165,3247,1142,2294,2710,2267,1472,1902,3921,1140,1582,1793,1565,1364,2720,3022,4074,3473,2878,1933,2013,2320,2765,2893,1162,2228]),(80597,[2282,2236,1505,2607,3490,2747,3170,1406,3118,2273,3422,3753,2021,2431,2719,2646,2194,1862,1360,1969,3924,3936,2241,2510,1518,2135,4097,2818,2051,1463,3013,1680]),(87617,[3694,2325,2790,2145,1792,2059,3480,3519,1692,3101,3459,3615,3415,1539,1860,4264,3028,4095,2728,2076,2350,3246,3313,2563,2475,1367,1414,3380,3088,1478,2924,3343]),(82147,[2641,3605,2884,1877,1650,2584,876,3345,1386,2807,2810,2416,1655,2300,3485,2250,3041,1495,1247,2288,3643,3382,4506,2625,3428,3526,2140,1614,2871,2944,2341,2485])]
private def n0_1 : LNR := [(85283,[2923,2726,2722,3092,2650,2653,2410,2236,2729,2886,2940,2488,2671,1712,2837,2495,2395,2686,2568,3156,2759,3079,1984,3113,2764,2809,2707,2802,2684,2967,1881,2759]),(81645,[1304,1962,3569,3014,1840,1353,3076,1410,1716,2151,1350,1603,3641,3806,2827,1733,2233,2249,2965,2962,2964,3592,2573,3085,3427,2733,2341,2650,3747,1638,3103,3028]),(81012,[2576,2434,2199,1057,1883,963,2138,3501,3828,1679,2849,3035,3109,2928,2304,2792,3176,1638,2599,4745,2061,2243,2363,2742,2089,1156,3179,1754,2861,3395,2532,3204]),(79782,[3106,974,1223,2796,3237,2671,2766,3247,2992,3011,2598,1611,3405,3928,2530,2005,2410,2810,1138,2960,1728,2526,3150,2383,1817,4042,1874,2104,2461,2442,1354,2483]),(78562,[2427,3124,2499,2608,2150,2436,2645,1951,1739,1897,1646,3342,731,2813,1148,3452,2840,2762,2048,3362,1581,1930,2525,963,3668,3503,3299,3222,3097,2596,1446,3112]),(84836,[1802,1793,3458,2095,1748,3016,3590,3447,2396,3038,2362,2384,3393,2537,3146,4059,2728,1857,2348,2060,2991,1313,2139,3275,3246,3213,3877,3818,689,2346,2465,2207]),(85030,[2252,3863,2854,2542,2107,3725,4062,2920,4540,1517,3477,749,2805,2053,2456,1643,2133,2884,3788,2659,1908,2814,3292,1451,2517,2641,2367,3090,2516,2203,3188,2014]),(88603,[4840,3069,2784,2562,2283,1328,3394,3075,2179,2100,3015,3604,3254,2488,2903,4092,2355,3903,2750,2043,2905,2802,3665,2694,2681,1665,1027,3367,2603,1950,2757,2466]),(81377,[1866,2077,1783,3245,3400,2559,3062,885,3291,2947,4094,3543,1523,2490,2883,2807,2452,1170,1638,2202,3699,2839,3340,2186,1951,2408,3101,2032,2339,1653,3433,2479]),(76430,[3348,2494,1223,2509,1574,2919,835,1408,1864,2945,2428,2322,3630,2576,1654,2144,3453,2208,3136,1209,1950,3155,2109,1871,2240,2402,2614,3230,1557,3784,3450,2189]),(89338,[2272,3831,3089,2058,4920,1807,2027,2526,2242,3074,3216,3232,2788,2998,2193,1519,3040,4569,3227,1839,2527,1668,2239,3109,2677,3064,3362,2334,2552,2816,3708,2815]),(82854,[2701,1768,1771,3584,3088,2599,2477,1797,3159,3262,3595,3870,1793,2089,2061,2435,2500,910,2230,2488,4016,2618,3246,2375,2529,2720,2903,2737,2932,1239,4095,1267]),(89423,[4135,1936,2935,2770,2835,2241,3524,3763,2831,2296,1780,3965,2565,2142,3236,4001,3060,4013,2578,1685,2195,4493,2846,1819,3204,1615,1532,2419,2626,2634,3096,2653])]
private def n0_2 : LNR := [(84415,[2742,2897,2463,2660,2776,2808,2462,1850,2692,2937,2501,2744,2576,2267,2784,2583,2180,3054,2691,3458,2923,2511,2638,3129,3129,2146,2199,2507,2241,3113,2377,2377]),(83176,[1566,2135,3461,3516,2614,2290,3174,1510,1771,2015,965,2218,3672,3722,2102,2325,2616,1949,3294,2637,3098,3742,3161,3405,2491,2703,1960,1907,2646,1590,2626,4295]),(81216,[2466,1492,2623,2634,1336,2715,3783,2940,2389,3403,2515,1999,768,3219,2405,2728,2422,3221,2903,1151,3806,1409,1809,2798,2463,2090,2482,1906,3696,4155,2743,2747]),(80413,[3202,1106,1724,2807,3746,2574,2437,3157,3507,3742,1805,1537,3176,3569,2898,1897,2938,2830,823,2942,1968,1901,3710,2198,2271,3383,1881,2595,2603,2038,1289,2159]),(81746,[2504,3553,2689,2462,2538,3519,3206,1986,1335,1792,1754,3630,1324,3103,1063,2829,2541,2635,2460,3390,863,2371,3007,1579,2778,3015,3275,3843,3729,2799,1961,2213]),(83210,[1762,3022,2606,1971,2518,2633,3576,2789,1912,2724,2207,2541,4027,2931,3894,4572,2266,1828,2165,2256,2240,1370,2022,2741,2612,3445,3655,2303,1011,2844,2660,2107]),(82107,[2168,3914,2731,1907,1203,3332,881,3359,1838,2624,3174,3080,1969,2379,4075,1955,2863,2205,1305,1946,3786,3175,3846,2261,2217,3002,2219,2229,2669,2773,1963,3059]),(82914,[4282,1717,3541,2642,2564,1240,2557,2834,2305,2419,2744,3317,2726,1095,2951,4257,2023,3771,2664,1560,2103,2837,3362,2272,2201,2078,1070,3236,3293,1701,3066,2486]),(86652,[2775,3448,3920,1733,3791,2036,2014,2721,3048,3455,2972,3080,2409,2925,2178,910,2047,3976,2734,1776,2429,2041,1719,2817,2478,3443,3825,2661,1744,2095,3346,4106]),(76877,[3967,3282,1416,3477,1836,2436,886,1919,2640,3017,2051,2315,3574,2072,1788,2207,3587,1193,3362,1589,2108,1926,1550,1553,3145,3009,2212,2057,2187,3062,3293,2161]),(86672,[2503,2737,3739,2123,3866,1760,2503,3527,3490,3244,2412,3057,1643,2395,3010,975,2697,3653,2582,1760,1188,3347,2205,2831,3331,2657,3451,2131,1363,2838,4098,3556]),(80730,[2450,2807,829,2401,3800,2146,3703,1300,3328,2661,3621,3563,1619,2422,3110,2113,2421,917,2831,1866,3613,3298,2178,2478,1985,2670,2892,3267,2851,1333,2303,1954])]
private def n0_3 : LNR := [(82319,[2358,2852,2495,3194,1879,2766,2141,2147,3243,3196,2573,2430,2449,2509,2593,2650,2303,3134,2446,2853,2801,2140,2364,3158,2829,2155,2543,2548,2568,2191,2343,2468]),(83966,[1634,4060,2273,2010,2991,3139,3417,2830,4065,1126,2820,1092,2669,2458,2355,2653,2951,3444,3811,2419,2700,2851,3137,1779,2548,2663,1874,3014,2191,2968,3041,983]),(79599,[2129,1208,2865,2462,1761,3307,4079,3047,2370,2868,2591,2621,989,3139,3452,2317,1749,2702,2586,1638,3252,1275,1454,1944,1722,2177,1694,1858,3385,4386,3365,3207]),(82399,[3838,1048,983,3402,3595,2875,3171,3676,2542,3443,1771,1587,3138,3308,3242,1439,3000,2995,1889,3284,2117,2409,3448,2553,1916,3471,2631,1979,2661,1814,1382,1792]),(78344,[1969,3708,3058,2916,2303,3007,2809,2132,1139,2694,2213,3451,1141,2962,851,3202,3139,2752,2083,3094,696,2631,2519,1856,2057,3172,2642,2602,3521,2596,1567,1862]),(71021,[3025,2517,1029,2192,2807,3319,831,1696,1431,2210,2070,2534,3350,2326,2053,1747,2561,1653,3626,1463,1774,1836,1483,1638,3646,1134,1851,3012,2273,2862,2906,2166]),(81717,[3081,3551,3348,1299,1704,3711,1355,3177,1330,2498,3143,1934,2130,1802,2981,1673,2642,1750,1212,1964,3420,3237,4541,3543,2900,2628,2484,2129,2939,2668,2313,2630]),(84091,[3162,3254,1195,3526,3111,1289,3827,2062,3011,1452,3722,3299,1364,2866,2615,2294,2322,1060,1503,2057,3908,2524,2378,2928,3096,2801,3349,3864,2668,1686,3500,2398]),(81612,[1691,2422,3533,1437,2051,3715,1426,3510,2378,2806,2324,3349,1650,1123,4085,1481,3212,1735,1186,2266,2423,3316,3860,2820,4208,2920,2169,2020,2610,2745,2396,2745]),(76427,[4243,3292,1315,2417,2199,2937,1278,1227,2529,3462,1747,1931,3488,1883,2444,2676,2596,843,3931,1374,1761,2851,1086,1452,2691,3100,2105,2541,2453,2950,2715,2910]),(84157,[2722,2936,3707,1827,3688,1437,1376,3217,2337,3305,3341,3365,2394,3025,1809,1299,2105,4026,3060,2826,2695,2585,1742,2780,2102,3810,2810,1522,1421,1953,4218,2717])]
private def n0_4 : LNR := [(84388,[2568,2801,2520,2704,2257,3124,2255,2523,3254,2944,2352,2494,2621,2152,2736,2414,2423,2865,2554,3181,2956,2710,1876,2803,2953,2564,2469,3115,2577,2452,1982,3189]),(77894,[1038,2625,3580,3446,2730,1189,3003,1140,1699,1818,737,3014,3812,3067,2672,1813,3040,2680,2754,2451,3954,3227,2590,2493,2105,2083,2099,2010,2366,2107,1824,2728]),(82086,[1968,1733,3053,2089,2540,1422,1424,3319,3901,2146,2956,3449,2708,1939,2578,2869,3436,2028,3527,3602,1962,1379,3653,2675,1879,1085,3664,2025,3257,3196,1792,2832]),(80609,[2450,2226,1298,1833,2551,1282,1977,3908,2780,1410,2865,3006,2852,2205,2535,2532,2381,2097,3825,3665,2488,1685,3023,2292,2592,776,4188,2303,3479,3030,2054,3021]),(80746,[3068,3593,3650,2972,3325,3094,2529,2612,1723,1667,1287,2751,1439,2430,713,3534,1705,2097,1588,3367,1369,2477,2378,1873,2183,3724,3415,2960,3641,2659,2313,2610]),(83284,[1508,2214,2373,2263,1515,3369,3588,3510,1507,2732,3023,2530,3926,2736,3298,4325,2657,2345,1973,2434,2210,1856,1841,3229,2660,2722,3739,2756,865,2163,3015,2402]),(86548,[2833,1017,2797,2739,2487,2789,4241,3768,3105,3261,1327,2933,849,2807,3191,2223,3088,3072,2954,1492,2569,3050,1768,2522,3068,2155,2246,2120,3205,4243,3769,2860]),(77694,[2175,2140,2092,3303,3475,2425,2899,1078,3705,3185,3690,3781,1496,2295,2840,2959,1220,851,2011,1825,2869,3425,2194,2881,1788,2362,2720,2344,2544,1182,2423,1517]),(86388,[2962,3230,3816,1718,3900,1679,2127,2671,2269,3291,3849,2892,2514,3274,2286,817,2676,4157,2780,2417,2060,1888,1634,2880,2386,3512,3664,1875,1964,1817,3598,3785]),(76214,[3318,2195,1348,3237,2012,3307,613,1756,1978,2670,2420,2519,3497,2303,1567,1888,2801,2084,2925,912,1904,2838,2445,2113,2449,1850,2580,3654,1476,3917,3395,2243])]
private def n0_5 : LNR := [(86646,[2595,2600,2481,2911,2809,3153,2779,2465,2364,2941,2726,2447,2932,1849,2055,2524,2942,2895,2468,3290,2965,2666,2605,2922,2567,2406,2419,3237,2641,3086,2900,3006]),(77810,[1169,2771,3271,3811,2512,1607,3099,2091,1160,1878,1236,2420,4174,3049,2286,1468,2143,2092,3076,2607,3249,2931,2623,2525,3517,1877,1756,1431,2879,1873,2594,2635]),(79612,[2011,2026,2784,2297,2653,829,1272,4346,3579,2544,2902,2522,2675,2347,2177,2749,2777,1052,2737,3834,2070,3050,2133,2769,1661,830,3419,2298,3289,3561,1870,2549]),(80250,[3428,975,722,2933,3138,3109,3059,3389,2632,2554,2050,1790,3184,3261,3488,998,2745,3446,1794,2993,1550,2403,3337,2815,1844,3525,2878,2734,2492,2129,1014,1841]),(84763,[3151,4103,3005,3911,1899,2918,2761,2620,2125,2215,2125,3754,1534,2934,1421,2916,3238,2460,2202,2928,1602,1639,2332,1305,3637,3611,3349,2898,3761,2303,1795,2311]),(82920,[1699,4087,2461,1817,3157,3402,3747,2226,4055,2258,3004,422,2561,2045,2990,2778,2769,2430,4544,2208,2011,3125,2862,1493,2394,2940,1790,2476,2384,2154,2524,2107]),(84823,[4388,2031,3331,2391,2284,1293,2966,3071,2085,2361,3077,3659,3480,1416,3056,4249,2326,3670,3037,1505,2476,3319,3358,1915,2062,2180,1168,2941,2865,1860,2471,2532]),(81546,[2491,2358,977,3263,3303,2053,3340,1795,3786,2265,3801,3567,1665,2470,2192,2404,2139,1285,1793,1713,3758,3272,2139,3163,2425,2644,3012,3272,3064,1316,3206,1615]),(85226,[2902,3261,3849,2122,4101,2182,1533,3250,2491,3168,3213,2624,1766,3710,2523,1643,2467,3442,3103,2344,1699,1917,1536,3080,2390,2831,2403,3261,1506,1429,3878,3602])]
private def n0_6 : LNR := [(83393,[2285,2627,2493,2774,2782,2532,2113,2158,2324,3260,2453,1938,2311,2169,2743,2910,2685,2786,2612,3522,3001,3078,2324,2342,2462,2384,2576,3032,2384,2843,2661,2829]),(74344,[1300,1733,3503,2364,1971,1443,3348,923,2352,2096,1097,2662,3760,2772,1806,1247,2396,1887,2815,2717,2795,3289,2393,2901,2766,2578,1828,2102,2545,1517,2296,3142]),(78296,[2213,1885,2750,2829,1684,2885,3994,2987,2596,2621,2468,2463,1413,2748,3111,1848,1894,2930,2070,2381,3180,786,913,2571,1480,2121,1252,2167,3308,4278,3655,2815]),(82226,[2598,984,1240,2844,3533,2656,2198,3802,2896,3068,1863,2361,2786,3591,3617,1723,2494,3035,1723,3222,1704,2837,3246,2504,3203,3733,1675,2442,2941,2249,1625,1833]),(83549,[2398,2431,3173,2009,2667,3726,3120,2687,2514,2510,1532,2751,3676,2343,3292,4744,1799,2506,1607,1930,3042,2148,2430,2867,2342,2687,4728,2230,994,2564,2289,1813]),(77829,[3053,3607,3147,1523,1443,3001,1488,3037,705,2651,3507,1875,1678,1589,3633,1177,2323,1902,1529,1604,2753,3225,4042,3683,2861,2228,2812,2103,2612,2500,1746,2792]),(86463,[3927,2722,3131,2029,2861,1468,2948,2316,2379,2256,3180,3342,3381,2316,2848,4195,2488,4245,2186,2004,2790,2673,3627,2207,2949,1708,716,3374,2815,2047,2760,2575]),(86309,[2126,2638,1722,2754,4100,2991,3365,1779,3796,2558,3797,3396,2342,2717,2244,2698,2977,1049,1213,1807,3928,3273,2098,2985,2608,2201,3049,3223,3643,1485,3182,2565])]
private def n0_7 : LNR := [(83037,[2321,2704,2677,2575,2697,2709,1900,1774,2913,2715,2287,2283,2326,2598,3080,2993,2676,3329,2400,3351,2975,2406,2507,2455,2776,2137,2400,2922,2474,2617,2506,2554]),(89158,[2024,3271,2971,2466,2493,3146,3657,3395,4777,1955,2638,1916,2336,2093,2515,2267,2857,3223,3006,2141,1358,4355,3476,1479,4075,2391,2823,2396,2147,3068,4146,2297]),(82879,[2802,1271,2915,2425,3126,3575,3954,2717,2198,2294,2263,2196,1204,3025,2615,2508,2420,2913,2902,1790,3256,1677,1803,3309,2201,1894,1677,1624,3563,4894,2868,3000]),(79171,[1673,3219,2346,3867,1832,3183,3289,2718,738,2934,2697,3355,848,2299,969,3159,3026,3261,2407,3216,1012,2193,2867,1898,2384,2628,3131,3054,2761,2001,1421,2785]),(73059,[3878,2420,1615,1903,2513,3316,547,2398,2110,2171,1793,2038,2767,2371,1939,2447,3083,1219,3524,1345,1862,2443,262,2138,3062,2549,1780,3561,1737,2132,3170,2966]),(80848,[2355,4214,2866,1886,1697,3196,1130,3573,1223,2268,3350,2664,1909,2656,4068,1482,2096,1616,1575,2042,3549,3107,4102,2803,2490,2685,1853,2217,2340,3034,2144,2658]),(85928,[4382,2629,3065,2234,2207,1494,3149,3150,2537,2188,3092,3671,3367,2115,2558,4545,2637,3782,2678,1788,2763,3084,3210,2585,2079,2109,787,2815,2675,1385,2390,2778])]
private def n0_8 : LNR := [(81650,[2148,2512,2230,2228,2545,2602,2464,2470,2768,3105,2437,2811,2606,2208,1900,2938,2177,3056,2833,2760,2834,3051,2334,3071,2624,2804,2230,2279,2124,3077,1887,2537]),(80299,[2188,2422,3328,3563,2579,1841,3534,1249,2058,1147,1137,2510,3882,2606,2815,1508,3455,2143,2888,2673,3680,3284,2354,2603,2646,2684,2209,1643,2136,1674,1705,4155]),(82159,[2343,1500,3327,2766,2985,1666,809,4264,3503,2418,3527,2359,2329,3468,1802,2858,3520,1255,3701,3785,2481,2232,2335,2477,2157,694,2979,2753,2571,2558,1622,3115]),(79003,[1943,3363,2789,2554,2482,3031,2800,1997,1290,1932,1294,3067,648,3039,1394,3662,3466,2431,2120,3830,888,2591,2864,2241,1965,3095,2418,3126,3424,2238,2561,2460]),(84953,[1800,2728,2494,3013,2501,2794,3287,2974,1858,3276,2270,2147,3550,2717,4192,5144,2247,1837,2342,2319,2104,1564,2558,2745,2974,2926,3827,1964,1036,2349,3069,2347]),(83106,[2107,3811,3239,2563,1717,3316,3932,2755,4160,1835,4279,168,2919,1367,2207,1899,3005,3092,3388,2409,1696,3132,2777,1709,2699,2794,2552,2232,2559,2507,2572,1709])]
private def n0_9 : LNR := [(83648,[2175,2439,2612,2993,2670,2636,2058,2522,2543,3170,2647,2258,2641,1839,2507,2547,2216,3039,2647,2926,3230,2772,2220,2251,2644,2580,2957,3236,2598,3045,2197,2833]),(85105,[2446,3270,2464,1503,2649,1194,2174,3907,3543,2562,2607,2686,3128,2806,1912,2851,3708,1227,2998,4547,2340,2732,2643,3326,1680,775,3396,2726,3507,3151,2387,2260]),(80161,[3617,1531,1109,2926,3794,2570,3290,3375,2848,3790,1617,1164,3562,3243,2765,1532,2746,3055,1297,3336,1994,1764,3591,2130,2287,3327,2156,2276,2586,1803,1282,1798]),(78586,[2626,3370,3082,3747,2444,2797,2455,2796,2087,1569,2220,2975,765,2839,814,3466,3335,2798,1817,2902,1484,2336,1917,1557,2958,3348,3247,2221,2996,2208,1431,1979]),(87026,[2044,1811,3635,2321,2140,2585,3168,1929,1774,2539,2978,2580,3419,3009,4391,4320,2730,2004,2312,2616,1667,2111,1836,3781,2986,3535,4061,3020,1718,3459,2911,1636])]
private def n0_10 : LNR := [(80414,[2657,2301,2621,2863,2702,2566,2428,2357,2452,2379,2773,2632,2632,1598,3173,2411,2304,2620,2386,3523,2292,2369,1811,2614,2414,2659,2090,2515,2270,2702,2815,2485]),(81474,[1726,3345,2796,2066,1727,4040,2706,2616,4467,1138,3787,592,2652,2692,2259,2753,2180,3728,3127,2461,2513,2822,2932,1663,2656,2430,1897,2190,2899,1808,3460,1346]),(78485,[2201,1463,2263,1498,1357,2679,3920,2546,2667,3134,1915,2598,1016,3228,2864,2754,2282,2925,2904,1833,3327,1148,1498,2499,2105,2094,1808,1429,4047,4424,3085,2974]),(81697,[3132,1276,1269,3135,3100,2578,2728,3259,2942,3282,2544,1983,3947,4143,3021,1496,2140,3522,1272,2834,1944,2092,3386,1981,2384,3889,2310,1979,2994,2339,1111,1685])]
private def n0_11 : LNR := [(87166,[2941,2491,2208,2501,2387,3181,2593,2521,2688,2473,3044,3038,2765,2781,2419,2760,2359,2634,2979,3292,2952,2758,2579,3222,2570,3341,2381,2438,2469,3104,2281,3016]),(83342,[1869,3020,3383,4140,1782,1967,3167,1708,2315,2010,728,2690,4002,3919,2588,1316,2400,2425,2848,2368,3278,3635,2567,3075,2932,2030,2194,1874,3057,1845,2436,3774]),(81801,[1778,2082,2299,2399,2866,851,1558,4214,3290,2346,2810,2397,2472,2546,1547,3280,1988,1599,3590,3272,2294,2530,3218,2466,2512,989,4039,2619,3313,3469,1801,3367])]
private def n0_12 : LNR := [(86315,[2455,2372,2478,2918,2914,2457,2303,2446,2289,2853,2495,2079,2491,2390,2506,2868,2500,3124,2915,2993,3056,3294,2717,2983,2293,3178,2826,3007,2769,3348,2516,2482]),(79855,[1555,2060,3957,3551,2053,1837,3573,1608,2442,1700,1014,2792,3291,2770,2399,1311,2244,1697,3425,2333,3132,2260,3250,3705,3073,2774,1693,3486,1759,1914,1725,3472])]
private def n0_13 : LNR := [(86112,[2983,2367,2345,2559,2651,3307,2431,2212,2527,2892,2286,2317,2684,2118,2862,2736,2323,2853,3162,3450,3049,2366,2884,2620,2686,2624,2799,2695,2995,2341,3024,2964])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2572 211685888 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2572 211685888 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2572 211685888 cN0 5 9 = true := by decide
private def cP1 : List Nat := [1,2,3,4,5,6,8,9,10,11,12,15,16,17]
private def cSh1 : List (List Nat) := [[11,0,1,1,6,2,4,5,11,7,8,8,7,11],[0,11,0,1,5,6,3,4,10,11,7,9,8,7],[1,0,11,0,4,5,2,3,9,10,11,10,9,8],[1,1,0,11,3,4,6,2,8,9,10,11,10,9],[6,5,4,3,11,0,1,0,2,3,4,7,8,9],[2,6,5,4,0,11,1,1,6,2,3,11,7,8],[4,3,2,6,1,1,11,0,4,5,6,9,10,11],[5,4,3,2,0,1,0,11,3,4,5,8,9,10],[11,10,9,8,2,6,4,3,11,0,1,2,3,4],[7,11,10,9,3,2,5,4,0,11,0,6,2,3],[8,7,11,10,4,3,6,5,1,0,11,5,6,2],[8,9,10,11,7,11,9,8,2,6,5,11,0,1],[7,8,9,10,8,7,10,9,3,2,6,0,11,0],[11,7,8,9,9,8,11,10,4,3,2,1,0,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(2,5,7,20000),(2,5,7,20000),(5,9,12,20000),(5,9,12,20000),(6,8,13,20000),(6,8,13,20000),(2,5,7,20000),(2,5,7,20000),(7,10,11,20000),(7,10,11,20000),(4,10,12,20000),(4,10,12,20000),(5,9,12,20000),(1,9,13,20000),(1,9,13,20000),(5,9,12,20000),(7,10,11,20000),(4,10,12,20000),(4,10,12,20000),(7,10,11,20000),(6,8,13,20000),(1,9,13,20000),(1,9,13,20000),(6,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,9,13,20000),(6,9,13,20000),(7,8,13,20000),(7,8,13,20000),(4,10,11,20000),(4,10,11,20000),(5,9,11,20000),(5,9,11,20000),(4,10,11,20000),(4,11,13,20000),(4,11,13,20000),(4,10,11,20000),(4,11,13,20000),(4,11,13,20000),(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(7,8,13,20000),(6,9,13,20000),(5,9,11,20000),(5,9,11,20000),(6,9,13,20000)],[(5,6,9,20000),(5,6,9,20000),(4,8,13,20000),(4,8,13,20000),(5,6,9,20000),(5,10,11,20000),(5,10,11,20000),(5,6,9,20000),(4,8,13,20000),(4,8,13,20000),(3,10,11,20000),(3,10,11,20000),(5,10,11,20000),(3,10,11,20000),(3,10,11,20000),(5,10,11,20000)],[(4,8,12,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(6,9,11,20000),(6,10,12,20000),(6,10,12,20000),(6,9,11,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(4,8,12,20000),(6,9,11,20000),(6,9,11,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[(9,10,11,20000),(9,10,11,20000),(9,10,11,20000),(9,10,11,20000)],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(73671,[2746,2585,2387,2611,2708,2603,1792,1774,2115,2249,2321,2444,2174,2183,2196,2406,3098,2507,1523,2325,2098,2067,1891,2602,2654,1985,2554,2412,1664,2670,2298,2029]),(69831,[1388,1353,2300,2571,1891,3336,1463,2936,3162,1703,1973,2468,1212,1497,2512,2782,885,1655,1005,3123,2993,3008,1901,2485,2765,3265,2836,1342,1260,967,2876,2918]),(73106,[1936,1985,3768,779,1354,3168,1437,670,3028,2656,2494,2206,2742,2753,1872,1966,2355,2566,2626,2966,1829,2975,2732,2163,2320,1400,1746,1466,4068,3159,2310,1611]),(70772,[2532,3425,3334,1510,353,2657,1525,792,2452,2453,1648,2060,2187,2563,2121,1550,1708,2473,1604,2726,2830,3612,2738,2323,2047,1338,2135,1534,4301,2650,2282,1309]),(79111,[3088,2499,2497,1926,3286,1545,1201,3480,2073,2146,1399,2412,3030,2456,2437,3748,2515,1390,2530,1300,1654,3207,3500,489,3413,3086,3853,2705,3224,2706,1947,2369]),(77442,[2617,3019,2298,2867,4089,2101,4209,819,2112,1516,3195,1994,1421,1418,1806,2104,2264,2949,3528,3061,1883,2501,1866,1704,1207,3420,3022,1988,3090,1891,3354,2129]),(69743,[688,4219,2384,2083,3089,1472,3062,2762,3285,2678,1932,2309,2395,1857,602,2628,2647,2485,1487,2427,1416,2407,2532,2037,2441,1994,571,1932,2128,1342,1230,3222]),(65789,[2024,860,1753,1768,2932,1398,2234,1944,1385,2930,1198,2447,3754,2123,1996,0,2525,2613,2899,1971,1384,2640,2338,3102,3172,2369,2590,2026,1912,183,2009,1310]),(73640,[1437,1326,1730,3763,638,2010,2378,1882,2737,3184,2618,2306,1819,3317,1829,2626,3778,3112,2292,1808,3504,1368,2677,1386,1090,2613,3785,2678,2645,1729,970,2605]),(76792,[2835,2879,2768,2572,1214,2041,2291,3084,1805,2983,3352,1657,1739,2903,2636,3456,767,2115,2580,2733,1351,573,2161,3716,3422,2017,2703,3320,3089,1250,3263,1517]),(76740,[2206,2871,2216,1188,2078,1561,2361,1994,1842,3450,2776,3445,3141,1201,3219,3321,2828,954,3436,1784,3907,1603,1450,3451,1174,3540,2068,1420,1827,3370,2599,2459]),(74989,[2293,3133,3466,1401,1796,2138,2572,2241,2121,2267,1403,3542,3719,1596,2632,2250,2261,1616,3102,2730,3855,817,1678,2293,1382,3688,1369,2391,1160,3168,2641,2268]),(74226,[3138,2111,2557,2869,1434,2352,1758,2809,961,2629,2358,1167,2144,3378,2891,3606,1930,1590,3022,2807,579,952,1828,3470,2421,2133,1617,2720,3233,1526,3161,3075]),(74210,[1161,2109,1277,3035,708,2269,2452,3045,3126,2280,3190,2597,1802,3353,2392,2108,4007,2450,2493,2685,2554,1192,3644,1404,1179,2270,3193,2864,1957,2235,2058,1121])]
private def n1_1 : LNR := [(71601,[2732,2499,2387,2255,2428,2741,1494,2140,1865,2420,2565,2191,2780,2192,2129,2191,2324,2183,1952,2818,2362,2123,1839,1951,1919,1646,2346,2691,1852,2298,2607,1681]),(75076,[1858,1503,1766,2639,2649,3845,1849,2716,3300,2615,1459,3174,1189,2103,1927,2644,2279,1792,882,3118,2462,3124,2014,3559,2103,3092,3305,904,1899,1896,3000,2411]),(75947,[1207,2940,3647,1176,1888,3580,2281,1345,2611,2229,1895,1966,2835,3659,1720,2296,2343,2798,2513,2031,2935,3241,3278,2895,3127,1501,1900,1312,3504,2719,1618,957]),(62914,[1547,1147,2119,2441,2687,510,1672,1227,977,2976,1821,2666,3015,1304,1768,655,2285,2138,2751,2189,1444,2613,1877,3327,3065,2789,2421,1598,2359,893,1220,1413]),(74720,[2967,2751,2201,2220,2279,1873,568,2201,2749,1688,1427,2523,2316,1456,2526,3117,2570,1708,1999,161,1445,2627,3688,1263,2853,3029,3877,3856,3239,2481,2654,2408]),(74615,[1154,1215,1670,1974,3361,3061,3655,1682,3003,2083,3262,1306,3070,2297,2994,2326,1465,949,2674,3011,1576,1506,2523,2043,2724,1264,3150,2714,2111,3262,1918,3612]),(76159,[1444,4290,2136,3293,2737,1455,2663,3115,2992,3025,3024,1823,3155,1456,1207,2812,3131,2354,2173,2783,1524,3283,3155,2446,2443,1216,658,1292,1794,1726,2270,3284]),(71205,[2873,2496,2096,3456,2672,2951,1875,2500,2427,3022,1769,3032,990,2224,3056,114,1407,2612,3284,1223,2745,1501,2169,932,3327,1345,1258,1225,2349,2738,2601,2936]),(71936,[1663,1473,2097,3543,1043,2006,2538,2544,2794,2771,2620,2084,1591,3605,2229,2555,4112,1735,2990,2257,3644,1273,3038,1117,568,2409,2670,2813,2621,1048,976,1509]),(76382,[3065,2716,2876,2183,1048,1591,2351,3320,2473,2869,2042,944,1210,2640,3057,2925,1551,3058,2750,2994,1324,685,1323,4448,2591,1980,3175,3553,2915,2153,2111,2461]),(66743,[2981,791,2068,1891,2294,1318,2749,2464,1580,704,1988,1706,2113,3820,1218,2830,2377,1910,2143,840,1764,3129,1618,2705,941,1700,1372,2284,2176,2984,3412,2873]),(76866,[2228,3299,1846,897,908,1940,2622,2646,1418,2779,2626,3853,2751,2320,3562,2179,3139,1515,2533,2296,3214,1717,2361,2905,2025,3700,2032,1460,1500,3973,2592,2030]),(81060,[3755,2147,3635,2950,1759,1406,3364,3050,2020,3633,2197,2586,1582,2733,3535,3530,1523,2608,2088,3206,1306,1341,1749,3330,3217,2098,2292,3381,2843,1966,2168,2062])]
private def n1_2 : LNR := [(74090,[2914,2697,2231,2126,2797,2308,1690,1899,2176,2627,2751,2106,2189,2422,2509,2303,2477,2300,2032,2517,2786,2637,1608,2298,2303,2039,2244,2919,1659,2362,2310,1854]),(75922,[2034,747,2296,2266,2973,3154,1870,2737,3536,1832,1230,3074,1022,1773,2146,3470,2438,1549,1889,3701,3300,3420,2337,3171,2485,2962,2585,1364,1740,843,3121,2857]),(71592,[1898,3971,1713,2306,2404,1168,2488,2972,3082,3234,3355,2294,2272,2118,925,2697,2717,2411,1905,2874,924,2660,2576,1927,2005,1788,870,1192,1592,2040,1375,3839]),(64551,[2030,1120,2135,2022,2321,736,2401,1593,1777,3284,976,2939,3838,2005,2210,89,2447,2294,2677,1916,1241,2222,1826,2791,2940,2555,2789,2179,1363,355,1972,1508]),(82780,[2136,3451,1797,2159,2834,2656,3800,1983,1724,1857,3000,2797,2360,2071,2097,2084,2419,4201,3039,2673,1733,3040,1905,1968,1728,3390,3303,2700,3601,1953,4178,2143]),(73146,[2030,1742,1307,1545,3858,2633,3965,1982,2571,1796,3118,834,2688,1584,2514,2129,1972,577,2547,3107,2048,1884,2755,2393,1850,1617,3486,2603,2764,2970,1412,2865]),(72598,[2370,975,2878,3021,2419,1442,2937,3159,2772,1041,2758,2224,2985,3108,1365,2403,2466,2275,2178,355,2286,3083,1591,2884,1674,1108,1708,2102,2044,3383,3797,1807]),(68493,[2440,2162,1940,2870,2993,3217,1573,2750,1527,2029,1565,3184,929,2307,2581,1058,774,3466,3516,1592,3229,1222,2527,1865,2180,277,2035,1516,1988,2239,1827,3115]),(75327,[1178,2379,2490,4380,840,2169,2387,2736,1873,2049,3175,3107,1626,3895,2089,1729,3496,1780,2555,3109,2987,1717,2975,1401,1488,2531,3107,3277,2059,2197,790,1756]),(68861,[2419,2552,684,2503,2460,2605,1895,2919,1465,2607,1163,3030,843,2260,2725,697,1404,2391,2778,2034,3256,1184,2297,988,3453,1247,1625,1976,3109,2799,2836,2657]),(68702,[2200,687,2884,3049,2061,961,3537,2478,2064,1667,2093,1388,1969,2978,1939,2666,1791,2408,1150,854,3031,3377,2344,2332,1887,1899,667,2283,2123,3116,3152,1667]),(72582,[2259,3076,2770,1758,1158,2826,2294,2330,1471,2069,2745,2833,3483,374,3379,2988,2603,1965,2936,1345,3359,1253,2235,3077,1178,3430,1237,1294,1736,2905,2254,1962])]
private def n1_3 : LNR := [(73050,[1914,2071,2624,2570,2333,2860,1645,1880,2194,2355,2715,2300,2926,1942,1986,2600,1957,2467,2084,2234,2313,2050,1583,1991,2489,1920,2641,2757,2187,2313,2341,2808]),(75645,[2584,1750,707,1171,3208,2383,4194,1468,2085,2124,2715,2202,2264,2216,3267,1925,2254,1239,1271,2979,2425,2359,2793,2958,2586,1203,2936,3182,2988,3320,1160,3729]),(70093,[1824,3964,2009,2693,2452,1415,2737,2966,3823,3170,2170,1878,3018,1262,1816,2596,2855,2630,1164,2668,883,2473,2447,2126,1128,1267,975,1554,1389,1787,2147,2807]),(72065,[2660,3143,2096,2300,3371,771,665,2386,2329,1947,1759,1962,2038,1775,2454,3018,1362,908,2391,1131,1364,3156,3764,998,2204,3564,3882,3197,2476,2730,2235,2029]),(76980,[2865,2449,1693,2486,2426,2335,3804,288,2488,1895,3250,2924,1057,2185,1156,2366,2132,4516,3223,2583,1355,2209,2382,1714,2149,3974,2660,2162,2667,2498,2584,2505]),(74121,[1705,2897,2519,156,1681,2147,2116,2489,1551,3255,1804,2658,2662,1521,2399,2496,2819,1473,3632,1640,3126,907,2096,3499,1203,3673,1978,2417,1523,3819,3176,3084]),(72274,[1501,1041,3279,2576,2299,794,2635,3666,2607,749,3524,1844,2339,3406,1667,1051,2196,2213,2274,1117,2321,2950,1729,2412,2270,2221,1436,2354,2250,3435,3867,2251]),(72065,[3106,2685,1262,3491,3005,3181,1654,3042,1968,2879,1465,2875,1138,2558,3132,1094,1776,2075,3611,1535,3049,1854,1761,1252,3260,653,1578,1311,1897,3021,2737,2160]),(72575,[840,1766,2779,3272,1458,1982,2969,2792,1941,3382,2383,2186,1523,3053,3363,2621,3914,2539,2029,1973,3315,2306,2455,843,987,2157,3272,2960,1796,1255,971,1493]),(74236,[2576,2560,2125,3310,3450,3384,1991,3440,2263,890,1486,2861,1432,1475,3610,1772,2219,3322,3399,1274,3131,1398,2312,1778,3231,1358,984,1428,3101,2628,1461,2587]),(68486,[3004,1434,2573,2451,1579,1503,3018,3586,1864,461,2235,2063,2540,3205,957,2415,1978,1974,1858,2271,2542,3148,1197,1903,1366,1548,1722,2698,1530,3752,2774,1337])]
private def n1_4 : LNR := [(74355,[2358,2211,2195,2210,2710,2524,1554,2384,2374,2173,2855,1792,2735,2658,2640,2025,2381,2927,1829,2093,2596,2168,2084,2334,2137,2862,1718,2882,2366,2204,2044,2332]),(78918,[2823,1471,2260,2307,2731,3858,1821,3710,3417,2515,1379,3086,1526,1957,839,2475,2142,2060,1537,3296,3243,3374,2081,3757,2076,3251,3207,1890,1814,1834,2428,2753]),(76891,[2389,2644,3785,1846,2056,3041,2102,857,3104,2404,2537,2225,3206,2892,2135,2362,2019,2695,2894,2721,2985,2736,3853,2551,1941,1058,2107,1124,3323,2709,1734,856]),(76440,[2737,1738,2154,2686,1853,3215,1646,3549,3393,2109,1517,2384,1528,1920,2376,1677,1491,1967,1819,3280,2771,3027,2863,3866,1853,3528,2997,911,2017,2018,2457,3093]),(76282,[2537,3475,1942,2197,2612,2982,3903,1587,1894,415,2585,3019,1539,1548,2601,2532,2418,3836,3603,2233,2067,3181,1418,1881,1879,3325,2442,2122,2696,1459,2479,1875]),(73273,[2213,1427,1618,1851,2066,3749,3932,1550,2539,2883,2526,1118,2646,1036,2718,1825,1950,1050,2111,2557,1878,2970,2407,1976,2841,1543,2130,3730,2548,3436,1436,3013]),(70313,[1638,3665,2125,2491,3035,2070,2401,2898,2188,2530,2136,2161,2590,2729,1262,3162,2791,1718,1914,2541,517,1936,2685,2287,1481,1293,477,1719,2070,1161,2518,4124]),(76239,[3412,2820,3218,2981,1365,1494,2260,2680,2465,3139,2255,1152,1345,2769,3128,3132,1441,2696,2634,3034,768,561,1176,3571,2722,2082,2916,2948,2763,2496,2669,2147]),(72671,[2060,2679,2707,816,1551,2112,2575,2139,2017,3209,1755,2643,2953,1454,2960,3035,2625,978,3683,1592,3620,1012,1738,2732,1142,3752,1497,2071,1327,2969,2886,2382]),(67486,[2273,411,2322,2622,1512,847,2747,2372,2426,347,2316,1861,2144,2869,1363,2742,2361,2135,2250,1352,2761,3354,1368,2429,2573,1542,1305,2336,1662,3411,3416,2057])]
private def n1_5 : LNR := [(72142,[1941,2410,2459,2385,2414,2887,2047,2378,2295,1954,2563,1360,2678,2509,2043,2151,2037,2712,2147,2190,2073,1701,1927,2104,2807,2664,2594,2138,1981,2534,1679,2380]),(70021,[1936,2154,3084,1194,1733,3063,1002,1441,2095,2306,2094,2619,2259,3101,2562,1826,1203,3276,3464,3144,2022,3312,3135,2602,960,974,1496,1466,3472,2470,848,1708]),(73226,[2021,2321,3745,765,1459,3298,1076,1316,3090,2335,3343,2578,2496,3198,2035,1570,2272,1758,2529,3108,1752,3424,2483,2037,1982,1409,1787,1632,4195,2951,2341,920]),(79051,[2735,2999,2245,3561,2398,1619,1307,2986,1620,2506,869,2552,2962,1739,2199,3009,1897,1947,2718,1859,1333,3544,3870,1266,2782,3144,2916,3928,2897,3672,1742,2230]),(76966,[2169,2992,1653,2798,3142,3091,3511,906,889,1421,1752,2079,2076,3169,2236,3157,2641,3178,3203,2319,1192,3012,1385,2105,1332,3376,2183,2147,3452,1644,3935,2821]),(72746,[1445,1664,83,1585,2703,2349,3793,1734,2035,2504,2957,1365,2477,1414,2736,1927,1646,1556,1534,3025,3918,2393,3044,2397,2825,980,2650,3029,3230,2426,1852,3470]),(72383,[1665,1944,2238,3691,676,1953,2725,2006,2879,1699,3186,2650,1342,3789,2722,1864,3846,1647,2101,2314,3077,1196,3542,1554,1319,3040,2126,3036,2094,1122,1254,2086]),(79377,[3694,1917,3271,2195,1776,2163,2520,3229,1804,3114,3375,2484,2012,2614,2922,3819,1584,2140,2097,2816,1313,775,2198,3556,3793,1967,2385,2702,3303,874,3132,1833]),(74082,[2182,2905,3490,406,2262,2191,2195,2563,990,2940,2366,2462,2259,1297,2354,2750,3308,1482,3380,1581,3470,1139,3059,2896,1793,3282,1749,1691,912,3373,2680,2675])]
private def n1_6 : LNR := [(73540,[3009,2438,1985,1996,2825,2616,1955,2652,2746,2241,2365,1882,2639,2474,2476,1778,2510,2539,1640,2319,2469,1896,1932,2468,1769,2461,2093,2782,2202,2384,2052,1947]),(75969,[2261,1129,2229,2949,1929,4196,2347,3755,3092,2432,1831,2706,1708,2204,2032,2616,923,1406,1802,2745,2596,3381,2847,2890,2329,3852,2365,1440,1208,1645,2681,2443]),(66871,[1130,3786,995,2038,1810,1028,2559,2718,3086,2681,2417,2424,1953,1282,1384,2846,2761,2811,1165,3036,1348,1743,3385,2233,2360,1372,577,1701,1888,1951,1915,2488]),(71504,[2154,1425,2946,2915,2591,830,2836,1820,1394,3311,916,3348,3268,2343,3017,581,2973,2325,2522,2698,1418,2987,1542,3251,2636,2114,3100,2577,1162,1377,1536,1591]),(77230,[2984,3173,2557,2466,2648,1693,732,2344,2884,515,1543,2318,2264,1223,3903,3670,2920,2078,2507,814,1730,3547,2977,1719,3388,2924,2951,2860,3068,2535,1658,2637]),(67241,[2458,488,3074,2106,1542,494,2641,3383,2045,560,3276,1741,2114,2905,1844,1934,2155,2668,1549,1013,2491,3204,1758,2014,1909,1781,1759,1496,1923,3059,3338,2519]),(74222,[2766,2570,2228,3277,3513,3047,1624,2970,1403,2626,1310,2672,1385,2211,2048,1386,2324,2848,3360,2148,3509,1516,1757,688,3888,1163,1734,1589,2189,2941,2784,2748]),(71485,[1169,1553,1501,3376,884,2404,2307,1906,2017,2760,2208,1721,1464,3555,2178,2702,4401,2195,2218,1857,3625,1502,2734,1860,1230,2159,3359,2765,2842,1263,1476,2294])]
private def n1_7 : LNR := [(75233,[2447,2502,2132,2505,2800,2267,1859,1907,2426,2292,2794,2003,2757,2811,2669,2188,1881,2562,1987,1916,3119,2346,2248,2617,1976,2652,1782,2865,2215,2166,2207,2335]),(77321,[1933,1155,2604,1676,3550,2992,4478,2564,2452,2477,3141,1837,2056,1797,3601,2013,2189,1584,1479,2936,1833,2116,2623,2626,2580,1346,2733,3323,2210,3484,971,2962]),(69290,[1569,4200,1428,2203,2184,2138,2002,3336,2806,2887,2614,2659,2564,1747,2516,3024,2685,2444,2076,2270,586,2983,1798,2004,1365,1453,857,1774,1284,1359,1196,3279]),(67080,[2097,1705,2625,2707,1881,1602,2084,1317,1612,1556,492,2747,4460,1592,1753,723,2543,2362,2353,3568,1633,2013,1605,2564,2902,2703,2244,3163,1262,1438,1661,2113]),(75310,[2169,3006,3191,1464,1727,1777,2705,1915,978,3203,2415,3383,3195,1170,2886,3140,2754,1437,2429,1979,3872,1026,1539,2424,1873,3337,3035,991,1901,2993,2714,2682]),(66335,[2926,949,2149,2010,1381,635,3022,2958,2126,1388,1888,2358,2372,2717,1724,2988,1784,2743,1533,1421,2710,3598,859,1797,1611,940,1905,2009,1643,3213,3237,1741]),(71292,[2703,1816,1681,3254,2986,3142,1485,2476,2482,2893,1365,2311,1068,1539,3023,1313,2536,2678,3213,1827,2868,1248,1658,1054,3655,1117,746,1905,2808,3110,2766,2566])]
private def n1_8 : LNR := [(77454,[2693,2473,2057,1954,2301,2035,1997,2519,2589,2257,2589,1814,2848,2855,2636,1970,2419,2966,2144,2921,2925,2507,2197,2212,2873,2570,2293,2571,2000,2396,2562,2311]),(75637,[3105,920,1854,2977,2549,3788,1535,3610,2980,1827,2090,3012,1807,1345,2466,2278,2357,1389,930,3168,2668,3266,3038,2971,1706,3545,2355,918,2442,1782,2863,2096]),(68432,[1905,2587,3337,646,1705,3738,1795,1006,2773,2191,1628,1653,2536,3402,1410,2656,1743,2137,2478,2385,2660,2924,2331,2075,2032,1730,1650,1620,3680,2185,1309,525]),(74686,[2602,2995,2370,2528,2722,3838,3451,955,1614,1533,3206,1804,1690,1355,2266,2424,2718,3270,3409,2524,1286,2924,1683,1047,1493,3388,1972,2939,1702,1710,3476,1792]),(75648,[2949,2153,1557,1399,2671,3207,4377,1815,2044,2050,2924,1710,2612,1856,2305,2173,2167,705,1639,1896,2848,2701,2315,3044,3147,991,3484,3309,2339,2416,794,4051]),(72152,[1535,4001,2418,2694,2789,1180,2630,2872,3302,2960,2187,1793,2872,1790,1042,3158,3082,2331,1862,3098,1128,2677,2694,2160,2092,1164,744,1226,1547,1110,2010,4004])]
private def n1_9 : LNR := [(74278,[2782,1806,2035,2116,2407,1956,1967,2011,2186,2363,2498,2361,2556,2408,2030,2691,2398,3245,1731,2188,2651,2163,2204,2411,2687,2715,1860,2621,2451,2333,1720,2727]),(73665,[2667,1119,3157,2519,2333,3446,1934,3138,3091,2004,1736,1474,1431,1589,2457,1972,1909,2037,934,3143,2501,2513,3449,3248,1936,3654,2261,629,1752,1852,2960,2820]),(74487,[2368,3269,1748,2462,2861,1437,201,2257,2680,1252,1515,1940,2116,1695,2573,2888,2180,1762,2699,720,1588,3016,3986,1899,2766,2868,4181,3291,2436,3310,2280,2243]),(79079,[3200,3503,2529,1910,2738,2571,4376,816,2727,1027,2315,2608,1114,1878,1852,2079,2772,3662,3253,2906,1784,2719,2008,1322,1909,3836,2926,2820,2652,1561,3410,2296]),(74190,[1683,1473,1616,1343,2576,2824,4224,1875,2087,2089,3299,1474,2925,1848,3001,2491,1101,937,1870,2994,2595,2656,2492,1486,3168,1524,3399,2722,2418,2499,1727,3774])]
private def n1_10 : LNR := [(76527,[2365,1938,2346,1803,2282,2459,1895,2387,1914,2539,2847,2757,2627,2711,2353,2422,2126,3550,2278,2196,2386,2337,2737,2152,2528,2431,2131,2519,2031,2375,2418,2687]),(66946,[1962,719,2019,2410,2802,1291,2382,1718,1773,2961,1119,3335,3483,1437,1342,470,2436,2044,3186,2176,977,2702,2278,3509,3154,2339,2709,2403,1838,565,1804,1603]),(72867,[2260,2690,2546,1866,3387,751,580,2591,2694,2072,1647,1843,2334,1981,2116,3329,1517,1136,2595,1666,1291,2867,3630,225,2701,3375,3827,2925,2795,3157,2312,2161]),(75120,[3072,3800,2370,2222,2780,2482,4271,1570,1903,2240,2606,1636,1868,2445,2159,1314,2474,3213,2157,1367,1895,2612,1490,986,1971,3946,3027,2012,2587,1382,3397,1866])]
private def n1_11 : LNR := [(75087,[2015,2748,1975,2420,2703,2574,2078,2463,2229,2015,2600,2193,2968,2679,2573,2580,2545,2192,1641,2294,2627,2303,1997,2688,2943,1984,2047,2509,2185,1850,2721,1748]),(79030,[2330,1400,1732,3391,2385,3535,1313,3270,3075,2568,1524,2321,1859,1886,1955,2884,1886,2422,2225,4143,2741,3681,2507,3629,1645,2645,3462,920,1610,2534,2824,2728]),(71089,[2044,2428,3340,1123,2213,2548,1427,580,2886,2781,2906,2381,1878,3291,1743,2048,1837,1810,2353,2906,2561,3230,2696,2402,2232,2055,1516,1075,4041,2983,1200,575])]
private def n1_12 : LNR := [(69514,[2075,2668,1548,2247,2779,2419,1781,1732,2402,2211,2608,2106,1920,2551,2193,2211,1916,2321,1968,2115,2324,1832,1923,2717,2053,2144,2329,2589,1912,2296,2200,1424]),(76979,[2067,1602,2819,3177,2163,3647,1845,3013,3690,2398,2016,3401,1139,1786,2099,1857,1760,1321,1181,2842,2500,3455,1794,3463,2073,3564,3022,1736,1906,1959,2709,2975])]
private def n1_13 : LNR := [(71174,[2071,2086,1998,2054,3003,2556,1721,1907,2120,2313,2717,2737,2441,2526,2008,2691,1928,2794,1679,1943,2076,1739,2020,2323,2187,2257,2232,2742,1800,2074,2249,2182])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2293 168251168 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2293 168251168 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2293 168251168 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,4,5,6,8,9,10,11,12,15,16,17]
private def cSh2 : List (List Nat) := [[11,0,1,0,2,3,5,6,7,8,9,7,11,10],[0,11,0,1,6,2,4,5,11,7,8,8,7,11],[1,0,11,1,5,6,3,4,10,11,7,9,8,7],[0,1,1,11,3,4,6,2,8,9,10,11,10,9],[2,6,5,3,11,0,1,0,2,3,4,7,8,9],[3,2,6,4,0,11,1,1,6,2,3,11,7,8],[5,4,3,6,1,1,11,0,4,5,6,9,10,11],[6,5,4,2,0,1,0,11,3,4,5,8,9,10],[7,11,10,8,2,6,4,3,11,0,1,2,3,4],[8,7,11,9,3,2,5,4,0,11,0,6,2,3],[9,8,7,10,4,3,6,5,1,0,11,5,6,2],[7,8,9,11,7,11,9,8,2,6,5,11,0,1],[11,7,8,10,8,7,10,9,3,2,6,0,11,0],[10,11,7,9,9,8,11,10,4,3,2,1,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(2,4,6,20000),(2,4,6,20000),(5,8,12,20000),(5,8,12,20000),(2,4,6,20000),(2,4,6,20000),(6,10,11,20000),(6,10,11,20000),(5,8,12,20000),(2,8,13,20000),(2,8,13,20000),(5,8,12,20000),(6,10,11,20000),(6,10,11,20000),(2,8,13,20000),(6,12,13,20000),(2,8,13,20000),(6,12,13,20000),(6,12,13,20000),(6,12,13,20000)],[(5,8,11,20000),(5,8,11,20000),(6,8,13,20000),(6,8,13,20000),(7,10,11,20000),(7,10,11,20000),(7,10,11,20000),(7,10,11,20000),(5,8,11,20000),(6,8,13,20000),(5,8,11,20000),(6,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(4,6,9,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(4,6,9,20000),(7,8,13,20000),(7,8,13,20000),(4,6,9,20000),(4,10,11,20000),(4,10,11,20000),(4,6,9,20000),(5,9,11,20000),(5,9,11,20000),(4,10,11,20000),(4,10,11,20000),(7,11,12,20000),(3,8,12,20000),(3,8,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(3,8,10,20000),(3,8,10,20000),(6,8,12,20000),(7,8,13,20000),(3,8,12,20000),(3,8,12,20000),(7,8,13,20000),(6,8,12,20000),(6,9,13,20000),(5,9,11,20000),(5,9,11,20000),(6,9,13,20000)],[(7,10,13,20000),(7,10,13,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,10,12,20000),(6,10,12,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(7,10,13,20000),(6,10,12,20000),(7,10,13,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(83466,[2391,2953,2331,2223,2509,2466,2777,2715,2324,2672,2479,2890,2035,2603,2409,2172,2389,2730,2621,2524,2465,2802,2784,2107,3370,3295,2901,2140,2736,3200,3003,2450]),(73542,[3516,2167,2817,1982,2739,1192,1948,1208,2522,3020,1830,2066,3411,2135,1759,2120,2952,1832,2867,2424,1203,2861,2697,889,3553,526,2667,2657,2365,2996,2189,2432]),(87741,[3563,2924,3739,2820,3627,4111,2591,2234,2415,3592,3273,2299,2334,2435,3206,2308,2932,3246,2490,3340,2044,2658,3187,2193,1593,3222,698,2832,979,3516,2014,3326]),(74229,[3203,2192,2155,2329,3014,1068,1982,1700,2344,2917,1474,1516,3724,2913,1359,2010,3440,1263,2641,3312,1195,3480,2507,1243,2858,1364,2997,2516,1696,2931,2512,2374]),(84040,[2688,2262,2919,2700,2271,973,1743,2704,2504,1815,3171,3486,2782,3279,3579,2306,1973,3425,3258,2555,2303,2641,3601,4139,2100,1718,1840,2374,2367,2202,4311,2051]),(77745,[2204,2728,2354,2999,1893,3988,1700,2257,1912,2059,1733,3266,3459,3062,3741,1859,3019,1919,3082,1105,2269,1270,3304,1731,2314,2962,3546,2192,1862,1062,2496,2398]),(79633,[2496,714,1945,3384,2071,3059,2113,2798,2793,1981,2230,2933,3168,1225,2255,2582,3009,3426,1644,2400,1860,2051,2026,3104,1488,2305,3200,1493,3828,4593,2250,3209]),(72642,[2742,1802,1867,1553,2811,1721,4046,2194,1115,2023,1305,2607,2298,1982,2772,2218,2150,1597,2221,2052,2932,1997,2544,3881,2593,3321,1125,3424,2058,2765,1462,1464]),(80440,[3359,2697,2017,574,2773,2403,3352,3688,3949,2471,2833,893,2592,2018,3438,2703,2368,2733,3466,2964,1320,1734,1759,2786,2421,2805,3001,1936,2965,1368,2161,2893]),(87162,[3410,1440,2290,2462,3164,3859,1865,1944,3593,2406,3279,2758,1531,2951,2973,3448,3069,2145,1659,2044,4019,3359,2132,3321,3648,1981,3861,3490,2004,2338,2814,1905]),(73480,[1739,3325,3761,2164,1277,1993,2000,1868,2944,3078,1336,1475,1780,2049,1849,2434,2418,2190,975,3161,3603,1946,1680,2818,1686,2633,2057,1934,2176,2377,4030,2724]),(81606,[2633,3135,1176,1876,2162,2790,3744,3149,4531,2996,1825,1970,2669,1989,3730,2694,2067,3608,3658,3373,1807,1795,1183,2906,3615,1800,2317,2208,2040,1444,1855,2861]),(79931,[2541,3182,2760,3098,1778,3378,3063,3152,1058,1896,3543,1068,3037,1706,1789,2106,1571,2926,3918,2041,3961,3732,1784,2202,1966,1660,2805,2678,2167,2677,2468,2220]),(78750,[1523,1903,3545,2503,3167,2704,1607,2935,3142,2033,2427,3623,2538,3150,855,2256,1836,2399,3036,2307,1400,3186,933,2105,2172,3794,1945,3931,3569,1278,2220,2728])]
private def n2_1 : LNR := [(82324,[2801,3224,2639,2826,2307,2199,2064,3227,2255,2361,2451,2565,1891,2751,2606,2379,2258,2571,2346,2655,2279,2506,2477,2478,3335,2965,2966,2386,2646,3115,2302,2493]),(73085,[2684,1980,3073,1912,2828,1116,1820,1308,2344,3260,1827,2412,3315,2574,1483,2145,3235,2134,3609,2655,1816,2351,1782,1038,3214,1075,2979,2214,1805,3305,2100,1692]),(86215,[2533,2607,3838,3269,3210,2887,2577,2069,2471,3120,4199,2428,2659,1986,3442,1548,3687,2895,2292,3621,2207,2125,2948,2310,2224,3314,944,2857,1289,2988,1752,3919]),(74062,[2416,1534,2420,2248,2771,1881,4297,2559,1737,2281,752,2786,1815,1736,3573,2679,1929,1765,2317,1064,3080,1978,2393,3423,2951,2763,1252,2877,1750,3289,2049,1697]),(82580,[3195,2714,2353,2510,3364,980,1723,1891,2427,2250,3242,3295,2191,3276,3375,1503,1940,3770,3517,2819,2813,2434,3118,3817,1418,1696,2195,2135,3027,2023,3751,1818]),(75910,[1357,2690,1985,2442,1991,2521,3330,2521,1784,2361,2908,3689,1568,4136,2512,3644,2215,2083,2002,3152,2919,3147,2784,1487,1419,1084,2383,1287,2843,2009,655,3002]),(78455,[2184,542,1634,3239,1992,2841,2344,3461,3020,3054,2565,2826,3192,1177,1873,2169,2673,2678,1382,1910,1312,2402,2918,3372,1445,2444,3315,1488,3666,3954,2511,2872]),(80230,[2841,3177,2467,3552,2241,2990,2984,3919,1550,1721,3910,648,3043,1553,1371,2074,2635,3299,3580,1529,3951,3693,1960,2233,2027,1461,2150,2511,2133,2337,2709,1981]),(81885,[2565,2944,1291,483,3195,3106,3563,3586,3995,2383,2509,1616,3419,2477,3193,2946,1941,2947,3050,3543,1499,1799,1555,2975,3150,2649,2766,1923,1581,1886,2352,2998]),(87375,[2513,1238,2676,2358,3534,3154,2209,1806,2919,3176,2688,2177,1629,2549,2630,3844,2697,1894,2029,2780,4073,3594,3161,3282,3348,2616,4565,3211,2138,1992,2492,2403]),(85628,[2475,1939,2283,2584,3382,3578,1560,871,2554,3308,3143,1632,2528,2773,2696,4141,2128,2152,1937,2524,3532,2932,2023,4171,3408,2480,4269,3293,2256,2481,2155,2440]),(81518,[1513,2226,2233,1177,2940,2971,3510,3621,3525,1744,1672,1470,2256,2041,3639,2618,2756,3758,3131,4532,1611,2134,1857,2393,2804,2017,3167,3250,2440,1761,2725,2026]),(80870,[2912,3521,2906,2389,2252,2199,3377,3307,888,1720,3234,2131,3589,1023,1757,2248,2834,3599,2585,1594,3837,3716,1931,2551,2314,2251,2701,2489,2247,1558,2555,2655])]
private def n2_2 : LNR := [(79560,[2592,3215,2284,2678,2467,2038,1939,2665,2336,2202,2314,2341,1872,2209,2676,2064,2328,2333,2361,2838,2436,3120,2533,2603,3094,2822,2593,2349,2782,2771,1837,2868]),(88519,[2215,2911,4392,3022,2487,3476,3209,2166,2709,3129,3396,2740,2034,2319,3418,2358,3755,3265,2670,2104,1355,2516,3630,2406,2437,2845,1898,3638,1133,2971,1867,4048]),(80353,[2864,1008,1708,3385,2563,3277,2581,2851,2620,2454,1820,2682,2942,1353,1546,2309,3063,3615,2016,2489,1334,2257,3117,3487,872,2402,3551,1426,4143,4003,2030,2585]),(74944,[2050,1912,1947,1937,3201,1905,3771,2384,2072,2115,1965,3505,2459,1132,2746,2509,2399,1119,1985,2019,3444,1304,2926,3382,2817,3240,875,3436,2034,3260,1874,1220]),(76350,[2126,2816,983,2720,2706,3747,1165,2943,1209,2618,1169,2543,3407,2940,4362,1277,2991,1425,2507,1900,2481,1544,3189,1606,1912,2483,2819,2418,2456,1243,3719,2926]),(81495,[2278,3061,2002,2474,2189,2141,3685,3006,1661,2450,3051,3429,2248,4166,2581,4296,2759,2716,1480,3028,2804,2018,2590,1230,2059,751,2496,2362,3592,2182,1198,3512]),(79012,[2227,1286,3007,3060,3269,2679,1799,3123,3690,2002,2226,3972,2303,3168,668,2443,926,2304,3097,1719,2269,2927,1006,1720,2157,3830,2002,3881,2913,1238,2353,3748]),(78712,[2299,3298,2801,3064,1827,2692,3546,3401,1454,1571,3784,971,3428,1636,1700,1709,1950,3613,2788,1324,3999,3724,1923,2054,1768,1762,3127,2979,1546,2638,2502,1834]),(78262,[2270,2045,1649,1438,1952,2487,3133,3885,3928,2437,3091,1365,2825,1652,3679,3028,2044,2643,3218,3996,1166,1816,1884,2752,3210,2578,2442,1813,1883,1192,2655,2106]),(77814,[1810,2981,4239,2511,836,2474,2877,1513,3707,2041,1252,740,2030,3470,2465,2608,3008,1883,2110,2615,3272,2622,2182,2930,1945,2844,1393,1641,3465,2450,3745,2155]),(85338,[2890,1238,2908,2433,3286,3090,1179,1714,2674,3232,2814,2391,2482,2178,2480,4282,3190,2510,1857,2169,4059,3452,2680,4006,3694,2741,3685,2497,2083,1028,2217,2199]),(77161,[2668,2561,1617,1112,2102,3260,3078,3317,3872,1759,3444,2250,1957,1445,3217,2736,2124,2898,2820,3681,992,1716,1623,2530,2658,2368,3189,2189,2023,1548,2693,1714])]
private def n2_3 : LNR := [(78924,[2887,2861,2185,1943,2133,2685,1991,2476,2116,2446,2280,2967,1789,2231,2744,2596,2189,2896,2404,2863,2499,2947,2329,2235,2851,2937,2586,2252,1984,2981,2389,2252]),(78842,[2107,3221,2254,3105,2635,3740,1913,1509,1626,1649,1696,2585,3809,3020,4258,1492,1910,2135,2581,1444,2279,1477,3406,1231,2650,3155,3850,2359,3322,1681,2468,2275]),(77945,[1389,2320,1961,2200,2236,2501,3584,2545,1823,2752,3591,3858,1815,3718,2490,3311,2452,2000,1487,3106,2904,3229,3018,976,1677,1040,2078,1735,3894,1913,1651,2691]),(73350,[2173,1395,1902,1954,2225,1282,3800,3212,1623,2914,1566,2300,1971,2338,2904,2235,2454,806,2403,947,3174,1942,2603,3938,2653,3204,1725,3197,2014,3333,1210,1953]),(88989,[2983,2861,2653,2501,2744,796,1460,2519,2987,2170,3308,3863,3426,3531,3680,3172,2234,3413,3908,2521,2462,2158,2853,3961,1401,2276,2359,2724,2675,3154,3991,2245]),(85593,[2981,1256,3157,3148,3688,3085,2003,1625,3551,3251,2216,2070,2000,2497,2630,3511,3275,2746,2381,2172,4390,3385,2900,3417,3568,2610,3318,1222,1882,1068,2284,2306]),(77438,[2706,3557,4056,978,526,2979,2945,1303,3492,3042,2573,1604,1920,2533,1301,2323,1967,1497,2172,2433,3374,1455,2696,2734,1890,2759,2415,1656,3295,2435,3969,2853]),(76429,[2620,1906,3109,3130,3204,2807,1305,3495,2854,1372,2209,3088,2246,2963,692,2990,507,2220,2659,2262,1823,2268,1421,2052,2069,3584,1752,3908,2834,1523,2242,3315]),(80558,[2042,3267,2216,3462,1640,2998,2281,4336,1996,2563,3837,1626,2242,1358,1367,2102,3203,3282,3750,1314,3677,3089,2446,1878,2423,1379,2708,3161,2138,2200,3035,1542]),(80032,[2649,2147,2588,2959,3078,2631,2544,2809,3944,2972,1647,3916,2912,3073,762,1840,648,3054,2170,1887,2714,2979,1100,1883,2274,3679,1922,3827,2744,1496,2017,3167]),(76821,[2086,3458,3178,1900,1445,3271,2024,760,2214,3194,1799,1181,2500,2255,2313,2885,1974,1074,1936,3120,2901,2108,1593,3685,1909,2406,1546,2221,3873,2964,4129,2919])]
private def n2_4 : LNR := [(84535,[2676,2894,2253,2276,2623,2208,2648,3063,2292,2956,2936,2706,2412,2906,2440,2720,2796,2439,2379,2472,2665,2578,2390,2218,2954,3483,2760,2201,2871,3143,2998,2179]),(74708,[3925,1732,2875,2477,2408,1425,1750,2180,2075,2843,2444,1643,3489,3103,1529,2454,3432,1281,3006,2495,1052,2445,2280,1729,3811,837,2368,2872,1938,2874,2165,1771]),(85758,[3014,3147,3693,2598,3325,3825,2755,2335,1943,3993,3190,1939,1871,2477,3269,2237,2923,3544,2044,3124,1321,2724,3185,2246,1526,2888,1390,3762,1063,3135,2246,3026]),(74909,[3746,1732,2625,3207,2875,1277,2385,1522,2835,3254,2166,2577,3536,2193,1274,2514,2957,1052,2891,3377,1629,2881,2318,891,3133,1485,2330,1969,1314,2248,2933,1783]),(86010,[3031,3054,2174,3378,2026,1005,2322,1837,2879,2540,3109,4005,2738,3476,3331,1574,1744,3309,3015,3177,2464,2602,2984,4490,2110,1650,2659,2909,2260,2448,3713,1997]),(77380,[1767,3233,1616,2982,2463,4287,1120,1986,1085,2733,1956,2663,3625,2644,3999,1712,3132,1321,2947,1834,2342,1718,2087,1921,2039,2717,2490,2399,2997,1683,3040,2842]),(76097,[766,2844,1955,2051,2151,1991,3345,2371,2665,2125,2720,2901,2736,4392,2638,2969,3076,2487,1234,2609,2446,3815,2658,1900,1457,1843,2117,1602,2487,1848,958,2940]),(80839,[2291,2032,1560,1251,1667,2683,3031,3731,3941,1422,2786,1562,2666,1059,3858,3353,2364,2411,3543,4490,1442,2552,2276,2349,3146,3025,2400,2693,2716,1466,2524,2549]),(85171,[2561,996,1786,2500,3822,3128,2098,1751,3001,2423,2581,1684,1373,2969,2660,3188,3146,2368,2214,2106,4082,3608,3019,3184,3280,2303,3918,2961,1974,1846,3176,3465]),(75690,[2241,3131,4077,1230,969,2763,2829,1362,3353,2953,2285,1319,1652,2448,1327,2191,2222,1760,2013,2502,3492,1102,2710,2376,1591,2038,2374,2370,3586,2595,4011,2818])]
private def n2_5 : LNR := [(81165,[2313,3363,2360,2858,3005,2392,2421,2871,2642,2597,2263,2410,1884,2721,2282,2705,2326,2697,2410,2267,2154,2565,2701,2256,3155,2968,2653,1832,2520,2970,2562,2042]),(87903,[2572,2130,3746,3852,2542,3131,3438,1935,2025,3882,3171,2251,1882,1977,3222,2874,2968,3306,3157,3641,1529,2500,3636,2144,2377,3535,1326,3076,1356,2492,2465,3765]),(84491,[2850,3046,3805,2654,2777,2918,2817,2351,1777,4224,3476,2117,1521,2268,3669,1699,3475,2736,2160,3105,1673,2671,2611,2233,1653,3481,1875,3149,1341,2734,2020,3605]),(73911,[1332,2087,1691,1580,3109,2594,3567,1538,1294,3114,1441,2446,2338,1944,2798,2670,1640,1185,3533,1861,2889,2041,2008,4116,2357,2649,1751,3111,2007,3866,1653,1701]),(83162,[2315,2695,2730,3031,2647,319,1365,2538,3385,1662,3499,3011,2616,3490,3993,2045,2296,2805,2833,2437,2443,2477,3336,4176,1573,1681,2280,2493,2571,2699,3450,2271]),(81358,[2491,2868,2093,2633,1587,3624,2216,2188,1275,2465,1545,2746,4232,3394,3633,1487,2349,2223,2543,1845,2795,1560,3639,1815,2932,3593,3431,2275,2542,1563,2951,2825]),(82322,[2687,3788,2609,3372,2256,2504,3388,3864,1538,1557,3791,1405,3663,1340,1771,2065,2443,3094,2907,1249,4008,3978,1761,2506,2079,1549,2869,2806,1492,2732,2674,2577]),(82219,[2775,2451,2299,806,3274,2931,3866,3348,4232,1963,3225,1333,3122,1980,3654,2677,2143,2557,3193,3489,1820,1516,1788,2320,2870,2582,3188,2066,2747,1490,2072,2442]),(86671,[2983,1032,1826,2667,3457,3356,1500,2078,3430,3517,2478,1876,1970,2428,2764,3832,3495,2748,2018,2210,4229,3746,2810,3285,3819,2297,2821,2652,2822,1184,2799,2542])]
private def n2_6 : LNR := [(81105,[2413,2492,2495,2608,2171,2643,2122,2816,2565,2497,2780,2576,2717,2758,2510,2980,2118,2755,2172,2218,2562,2800,2959,2019,3153,3029,2070,2275,2576,2862,2844,1550]),(72888,[3586,2272,2966,2471,2568,1326,2749,839,1681,2571,1835,2487,2852,2205,1837,2990,2765,1773,2974,2251,616,2678,1679,1417,3307,1655,3162,1580,1614,2540,3395,2247]),(81820,[1406,3051,2656,2049,2389,2052,3162,2881,1321,2744,2612,3471,3153,2886,2544,3911,1916,3085,1487,3158,3026,3011,3198,1853,2414,1118,2885,2177,3414,1948,988,3854]),(76174,[3170,1888,1389,3223,2086,3502,2097,2361,3147,1728,2413,2494,2616,1381,1132,1958,2929,3367,1502,2311,962,2255,3557,3761,1813,2362,3055,1383,3374,3173,1193,2592]),(77419,[2980,2298,1567,1985,2010,2234,4166,2226,3271,3531,802,3692,2585,2348,2863,2284,2532,2152,2739,848,3138,1983,1539,3494,2903,2323,940,3798,2262,2935,1432,1559]),(79391,[2359,4178,3843,2611,1546,2038,2724,1391,3577,2478,1008,1645,2288,2228,1825,2707,2502,2184,1522,3726,3989,1712,1912,2428,1286,3203,2438,1881,3166,2941,3648,2407]),(78713,[1585,1945,3167,2638,3247,2825,1669,2982,3229,2022,2702,3721,2188,3252,671,2010,1672,1818,2916,2477,1559,3221,854,2260,2120,4132,1801,3832,3082,1369,2362,3385]),(80823,[2706,2939,2711,3185,2373,3135,3447,3751,1490,1350,3835,1167,2859,1863,1487,1232,2588,3228,3685,1695,4399,3539,1664,2040,2211,1300,2812,2957,1993,2454,2669,2059])]
private def n2_7 : LNR := [(80652,[2306,2859,1977,2438,2861,2475,2240,2523,2601,2665,2386,2369,2063,3019,2217,2382,2527,3241,2203,2311,2379,3035,2916,2096,3054,2970,2189,2270,2653,2886,2671,1870]),(72964,[2074,3137,1198,2577,1926,4287,894,1987,1741,1449,2438,2976,3037,2478,3325,1772,3175,1564,2086,1874,2142,1007,3031,1902,2569,2550,2509,2965,1830,1383,2752,2329]),(84879,[1584,3025,1904,3068,1384,2598,3834,3008,2154,2573,2040,3984,2330,3821,2423,3999,3022,2336,2445,3834,3160,2876,3366,1745,1924,1411,2671,2286,2671,2445,1736,3222]),(81488,[2557,1660,1675,3500,2364,3658,2402,1910,2005,2891,3133,1885,3505,1548,1820,2505,2326,2831,1509,2708,1768,2764,1864,4042,1749,2310,2834,1769,4555,4267,2238,2936]),(83896,[2058,1133,2949,2112,3848,2470,1473,1827,2768,2913,2235,1919,1702,2316,2553,3656,3244,2272,2021,2973,3876,3646,2829,3405,2862,2574,5014,3360,2113,1525,1901,2349]),(75376,[2915,2975,3995,1696,364,2580,2070,2323,3380,1975,1460,1151,1327,2676,2477,2172,2767,1491,1563,2589,3384,2561,2550,2536,1851,2439,1585,2187,3527,2609,3495,2706]),(80282,[2559,2051,3179,3553,3087,2839,2349,3133,3454,1448,2442,3285,2348,3057,882,3117,222,2009,2948,1589,2238,2410,1772,1794,2351,3983,1775,3095,2571,1805,2876,4061])]
private def n2_8 : LNR := [(80794,[2396,2203,2424,2011,2505,2427,2721,2697,2062,2324,2541,2739,2461,2786,2221,2966,2598,3182,2346,2541,2405,2447,2769,2101,2630,3305,2512,2199,2456,2777,3289,1753]),(79389,[3561,2755,2686,3077,2906,888,3187,1071,2388,2308,2220,2213,3363,2211,1770,3050,3304,1009,2576,2393,796,3066,2436,1439,3467,1788,3386,2987,2197,3098,3071,2722]),(86724,[3025,2630,4300,3170,2350,3377,2739,1769,2505,3418,3639,2308,1595,1860,4207,2205,2793,3627,2162,3077,1807,2757,3462,1376,2373,3374,1222,3952,2102,3222,1469,2852]),(84486,[3063,2781,1768,2475,3522,1034,1741,2296,2520,2633,4080,3247,2223,3228,3580,1072,1469,2626,3206,2765,2926,2349,3104,3821,2233,1484,2151,2395,3697,2456,4204,2337]),(79638,[2045,3372,2441,2611,1930,3980,1598,2574,1987,2549,1943,3007,4079,3425,3742,1752,3286,1468,2815,1099,2250,1068,3363,1776,2300,2951,3491,2519,1735,1314,2663,2505]),(77913,[1710,2946,2292,2457,2651,2691,3636,3220,1519,2723,2802,3560,1992,4499,2727,3830,2354,1819,1173,3603,2683,2906,2402,1734,1724,555,2239,897,2731,1943,977,2918])]
private def n2_9 : LNR := [(81927,[2115,2761,2562,2641,2927,2455,2623,2959,2178,2724,2280,2417,2178,3045,2059,2225,2861,3040,2189,2682,2302,2413,2308,2555,3168,2779,2345,2510,3072,2666,3073,1815]),(74378,[3366,1951,2715,2695,2738,1170,2225,1206,2481,2490,1599,1908,3410,2355,1600,2415,2904,1640,3687,2614,1043,3366,2412,924,3683,1179,2533,2056,1695,2999,2988,2331]),(76321,[1940,1518,2217,1447,3543,1979,3359,2798,2178,2537,1659,3604,2767,1174,2958,2676,2772,1143,2892,1789,3780,1752,2824,3233,2521,2891,510,2970,2528,3330,1567,1465]),(83465,[2656,2746,2845,3639,2606,418,1645,2416,2632,2242,3653,3354,2189,2736,4195,2470,1199,3109,3369,2347,2356,1897,2779,3626,2020,1566,2874,2610,3081,2377,3576,2237]),(74569,[1783,2798,1985,2919,2644,3311,1774,1944,1349,2513,1670,2501,3633,2749,4108,1402,2193,1967,2468,1832,2495,802,3543,902,2152,3357,3585,2574,2584,955,2269,1808])]
private def n2_10 : LNR := [(82934,[2445,3341,2413,2945,2925,2385,2706,2742,2573,2499,2709,2979,1776,2658,2497,2310,2782,2205,2696,2634,2497,2242,2098,2324,3106,2971,2873,1951,2841,2915,2487,2409]),(79902,[2753,587,2331,2975,2673,3608,2750,2936,2579,2304,2037,2948,3050,1609,1628,1995,2915,3241,1520,2596,1108,2263,3061,3684,1281,2304,3673,845,3664,4178,2247,2559]),(72414,[1287,1840,1561,2081,2635,1882,3547,2123,2170,2821,1635,2921,1850,1218,2528,2642,2837,1813,3177,1020,2803,1469,2737,3850,2538,2758,999,3138,2258,2579,1660,2037]),(88428,[2649,3509,2341,2599,3193,1073,1502,2390,2997,2174,2851,3629,3290,3548,2965,2934,1929,3518,3733,2837,2923,2194,3888,3944,1267,1895,2768,2983,2401,3044,3517,1943])]
private def n2_11 : LNR := [(77901,[2357,2352,2771,2061,1998,2104,2169,2882,2059,2240,2675,2560,2369,2883,2122,2188,2335,2998,1887,2592,2475,1878,2475,2774,3233,2826,2426,2618,1985,2546,2324,2739]),(75660,[4400,1964,2311,2553,2825,1355,2743,1063,1349,1996,1640,2064,3025,2379,2172,3322,3476,2461,2549,2459,1083,2729,2066,798,3829,931,1987,2962,2590,2805,3142,2632]),(84200,[3299,2955,3083,2600,2798,3108,2019,2175,2723,3707,3372,2239,1686,2265,3726,2044,3037,3310,2189,2601,1938,3367,3285,1489,1295,3409,1304,2976,1036,3862,2001,3302])]
private def n2_12 : LNR := [(83573,[2538,3370,2283,2522,2913,2283,2383,2641,2465,2701,2587,2726,2230,2485,1919,2321,3255,3003,2733,2731,2959,2112,2523,2360,2868,2996,2677,2047,2975,2836,2652,2479]),(76429,[3774,1571,2866,2242,1882,1434,1728,1373,2642,2690,1890,3150,3814,1737,2216,2619,3322,1861,3131,2569,1718,3011,1557,804,3442,1127,2815,2139,2290,3801,2419,2795])]
private def n2_13 : LNR := [(80669,[2339,3046,2507,2667,2059,2029,2012,2913,2494,2430,2607,2309,2058,2654,2524,2188,2676,2354,2619,2512,2604,2184,2533,2963,3447,2834,2674,2383,2627,2795,1727,2901])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2507 201121568 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2507 201121568 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2507 201121568 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,4,5,6,7,9,10,11,13,15,16,17]
private def cSh3 : List (List Nat) := [[11,0,1,0,2,3,4,6,7,8,10,7,11,10],[0,11,0,1,6,2,3,5,11,7,9,8,7,11],[1,0,11,1,5,6,2,4,10,11,8,9,8,7],[0,1,1,11,3,4,5,2,8,9,11,11,10,9],[2,6,5,3,11,0,1,0,2,3,5,7,8,9],[3,2,6,4,0,11,0,1,6,2,4,11,7,8],[4,3,2,5,1,0,11,1,5,6,3,10,11,7],[6,5,4,2,0,1,1,11,3,4,6,8,9,10],[7,11,10,8,2,6,5,3,11,0,1,2,3,4],[8,7,11,9,3,2,6,4,0,11,1,6,2,3],[10,9,8,11,5,4,3,6,1,1,11,4,5,6],[7,8,9,11,7,11,10,8,2,6,4,11,0,1],[11,7,8,10,8,7,11,9,3,2,5,0,11,0],[10,11,7,9,9,8,7,10,4,3,6,1,0,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(3,5,6,20000),(3,12,13,20000),(3,12,13,20000),(3,5,6,20000),(3,5,6,20000),(3,5,6,20000),(6,8,13,20000),(6,8,13,20000),(7,10,13,20000),(7,10,13,20000),(6,8,13,20000),(6,8,13,20000),(3,12,13,20000),(3,12,13,20000),(7,10,13,20000),(7,10,13,20000)],[(2,4,7,20000),(2,4,7,20000),(6,8,12,20000),(6,8,12,20000),(2,4,7,20000),(2,4,7,20000),(4,7,10,20000),(7,10,12,20000),(7,10,12,20000),(4,7,10,20000),(4,7,10,20000),(4,9,11,20000),(4,10,13,20000),(4,9,11,20000),(4,10,13,20000),(4,7,10,20000),(4,9,11,20000),(4,9,11,20000),(7,10,12,20000),(4,10,13,20000),(4,10,13,20000),(7,10,12,20000),(6,8,12,20000),(6,8,12,20000)],[(4,6,8,20000),(6,8,11,20000),(6,8,11,20000),(4,6,8,20000),(4,6,8,20000),(4,10,12,20000),(4,10,12,20000),(4,6,8,20000),(5,9,11,20000),(5,9,11,20000),(4,11,13,20000),(4,11,13,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(4,11,13,20000),(4,11,13,20000),(6,8,11,20000),(3,8,12,20000),(3,8,12,20000),(6,8,11,20000),(5,9,11,20000),(5,9,11,20000)],[(5,7,9,20000),(7,9,12,20000),(7,9,12,20000),(5,7,9,20000),(4,9,13,20000),(4,9,13,20000),(5,7,9,20000),(5,10,11,20000),(5,10,11,20000),(5,7,9,20000),(6,10,12,20000),(6,10,12,20000),(7,9,12,20000),(4,9,13,20000),(7,12,13,20000),(7,12,13,20000),(7,9,12,20000),(4,9,13,20000),(7,12,13,20000),(7,12,13,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(102350,[4117,4958,4489,4631,3877,4684,5166,3349,3360,3806,4333,3589,3238,4046,3131,3623,4324,3673,4333,4503,3035,3475,3930,3853,3370,3457]),(87307,[4317,1796,2002,1130,2173,3810,2998,2133,4516,2924,5042,3524,3674,5119,2273,4379,4935,3662,3127,5799,3781,2463,2886,2305,3175,3364]),(105740,[5548,5208,5332,4115,4980,2725,1730,2007,3825,2543,2203,5327,4512,3446,4499,3143,4745,4931,3982,5344,4486,3844,2184,6263,4992,3826]),(94304,[4499,2339,3011,1049,3259,2853,3122,2261,4818,3259,6505,4394,4210,4960,2645,4690,5406,3724,3556,5485,4169,1801,3403,1675,3793,3418]),(96795,[1473,6320,2906,1314,2714,3311,4778,3670,3537,4766,3079,2377,5739,1970,4978,2574,4632,4933,5854,3514,3448,3879,2792,2069,5655,4513]),(99839,[2434,2699,4099,2719,3590,5466,3244,5754,3742,3225,5426,5350,1900,2351,3325,3232,1753,2385,3960,4794,4397,4175,3222,6676,4796,5125]),(107470,[5042,4938,3187,5663,2384,5195,1744,6379,4561,5252,5174,2968,3042,3910,5415,3746,4722,4470,1792,4686,3237,5084,4190,1281,5228,4180]),(89609,[5549,2149,6993,2720,3397,2933,3773,5112,4292,2669,2511,1557,2695,2938,2716,2286,3676,4410,3680,1908,3731,4026,3457,3196,2289,4946]),(99003,[3816,1436,3940,5644,3743,3265,5680,4015,2796,3194,2647,3636,4575,4693,6288,2541,3817,1152,2795,4613,5320,2113,5632,3025,5077,3550]),(104814,[4094,4304,2239,2861,3863,5580,3140,3243,3335,4128,3687,3908,3413,4710,3316,3159,6222,4398,3426,1444,5346,5880,6707,5497,3868,3046]),(103715,[4660,5167,3374,3736,2925,1427,3981,3028,2571,5992,2909,3718,2112,5200,4689,5783,2477,4530,4331,3574,4452,3277,5406,4403,3190,6803]),(98230,[3052,2288,4193,5368,3458,4178,4097,3517,4455,4280,1879,5422,5897,5260,4893,2117,4029,464,4009,3127,3389,1334,5210,3726,4694,3894]),(106637,[2799,2874,5391,3661,5590,5315,4043,2744,3717,3913,3012,2463,6303,3697,3810,6942,1703,4387,2609,6044,3965,5952,5121,3402,3576,3604]),(100781,[4034,4081,3064,4100,2101,1808,4995,2843,3114,6688,2980,3907,2904,5786,4817,6227,3137,4032,3095,2907,3256,3745,2841,5412,2631,6276])]
private def n3_1 : LNR := [(100595,[4576,4652,3388,4733,4141,4548,4558,2859,3184,4142,3659,3583,3749,3263,2831,3472,4423,3343,4551,4217,3087,4090,3648,3660,3809,4429]),(94664,[4669,2911,3435,608,3793,3229,2700,2326,4707,3233,5920,2714,3253,5296,3104,5085,5117,2741,4427,5721,3123,2275,4307,2368,4327,3275]),(100656,[4816,4721,3903,4297,4225,1685,2992,3024,5227,2560,1208,6103,3744,3859,3815,3164,5048,5237,2140,4777,3488,4629,2149,5439,5506,2900]),(89049,[5683,2692,6936,2269,4223,2986,4445,4843,3882,2145,2053,3030,3893,2996,2965,2797,2895,3610,3092,590,2884,5267,3698,2243,1844,5088]),(95046,[1526,4434,3184,1747,2249,3163,4974,4286,1803,4608,3536,3699,5439,2730,5182,2579,4089,6288,5357,3534,2891,3713,2974,3171,4555,3335]),(102758,[2391,3521,3683,2562,4824,5309,4206,5143,3692,2863,5439,6060,1542,3125,3519,3365,1870,3160,4466,3879,4918,3864,2274,4461,6077,6545]),(91204,[4228,2748,1660,4140,6137,3718,3644,3297,4973,5503,4241,3211,3132,2322,6064,3934,3157,2775,3865,2057,3572,3614,1965,4412,1929,906]),(108273,[1934,3166,4624,4004,5089,6052,4220,3953,5862,5026,1445,3579,5151,3145,2919,7080,3538,5056,3355,5275,4367,4369,4607,3013,3648,3796]),(102817,[3609,1997,3478,4951,3672,3962,5275,4655,4573,3251,2026,4369,5165,4326,5807,2457,4513,1335,4076,4010,3912,1557,6171,4067,5059,4544]),(102342,[3744,3627,4167,6251,2833,2879,3547,4143,4867,3028,5767,2348,4772,5337,1728,4077,1166,4743,6048,2742,3802,3792,3974,4558,6055,2347]),(107593,[3083,4467,2998,2910,5415,4049,4135,3695,3275,4191,5029,2504,4059,5514,3242,2523,5763,4221,2652,2877,6149,6592,5972,5620,3697,2961]),(102538,[3436,822,4240,5853,2534,3393,4956,4191,3876,3663,2769,4141,4792,4110,5946,3097,5700,985,4015,4014,4479,2517,5080,4326,5105,4498]),(107654,[2142,2441,4970,4357,4921,5276,3475,3503,4872,4468,3126,4523,5750,1493,3225,7248,3426,4924,3585,4866,3858,4853,5391,3261,3601,4099])]
private def n3_2 : LNR := [(101002,[4120,4791,4233,4438,3689,4300,5119,3016,3854,4390,4437,4515,3781,3572,2588,3623,4114,3362,3509,3735,2801,3769,3438,3696,3906,4206]),(96686,[4744,5146,3631,4497,4863,3162,1909,2571,4043,2501,1237,3646,3540,3557,3873,2158,4920,4715,2391,5538,4090,3686,1523,5774,5544,3427]),(96559,[4954,2573,1484,4841,6327,3481,4492,3210,5753,6207,4593,3932,2040,1984,6240,3538,2515,3465,4513,2911,3709,4252,2099,3843,2663,940]),(87968,[5526,2714,6085,2801,4010,2698,3270,5024,4113,2618,2338,2319,3711,2372,2033,2232,3302,3116,3892,1863,4492,4530,3695,1814,1874,5526]),(94875,[1435,4981,5159,2206,1365,3990,5995,3396,2527,3165,3561,2317,3709,1908,6360,2471,4045,5762,5038,4066,3072,4347,3990,3818,3982,2210]),(106509,[5472,5668,2827,3950,3856,5086,1796,5733,3617,3617,5288,3882,6345,4922,5938,3584,2780,5053,2514,3731,1587,4027,4085,2254,3478,5419]),(102355,[3752,5260,3071,4135,3073,2444,4422,3242,3400,5067,2372,3509,2177,6831,4430,5310,2725,4495,4004,4106,4632,2636,4319,5523,1280,6140]),(104804,[1182,1995,5659,4534,5120,5283,2882,2187,4968,5193,2718,4024,4581,3326,3350,5814,2871,5312,3700,5459,3624,5362,5064,2687,3608,4301]),(109003,[2146,4431,3055,3429,5059,3911,4244,3417,4060,3692,4760,5134,4226,5536,3670,3595,6944,4439,2898,1105,6719,5924,5349,3954,3870,3436]),(100606,[3435,3212,3446,6244,1908,1654,3546,5151,4341,3694,5271,2078,5056,4555,2247,6100,2934,4186,5317,2440,3692,4074,2701,4965,6020,2339]),(106026,[3648,4998,2622,2690,4993,5013,3002,3074,4219,3767,4443,4502,3923,3599,3230,3818,6105,4313,2988,609,5490,4710,7710,5524,3914,3122]),(96976,[4313,1946,3060,5554,3209,3735,6002,4163,2652,3023,1851,3977,4681,4115,5478,3471,3954,1528,2194,4445,4509,1799,5575,2761,5580,3401])]
private def n3_3 : LNR := [(101745,[4837,4726,4194,3805,4131,4757,4664,3140,2808,4096,3884,4183,4056,3761,3306,4836,4032,3309,4073,3494,2751,4106,3253,3776,3983,3784]),(99339,[3150,3039,2529,1770,3329,6384,3591,5419,3219,2402,4444,5463,2062,3761,3673,3393,979,2602,4215,4653,5063,5464,3297,5185,4864,5389]),(108212,[4512,4695,4192,5582,2979,5181,1564,6265,4107,4155,5840,3666,3736,5086,6210,3221,4905,4763,2579,4656,1448,4599,3930,2111,3565,4665]),(95416,[4333,2830,2061,4862,5630,3047,3527,2488,5147,3932,5917,3825,2807,223,6199,4705,2383,4079,4414,2792,3092,3010,3535,5078,2385,3115]),(92126,[1031,6054,3345,1581,2306,2233,5247,5066,2014,4251,3533,3759,5051,2082,4997,2788,3874,4176,4666,4107,3776,3884,3645,2530,3728,2402]),(104903,[3071,4225,3457,3097,4251,5431,2865,2957,3063,4214,4870,3957,4701,5326,3529,3216,6356,4380,2889,1017,6624,4915,5431,5068,3107,2886]),(96918,[2647,4549,3800,6334,2063,2671,3531,4399,5011,2119,4805,2525,4265,5136,1479,5079,2061,4368,4890,1797,3437,3233,3846,4546,5976,2351]),(105713,[1542,2282,5241,5169,5024,5662,4249,2922,5059,5248,2442,3013,4718,3004,2906,5729,3277,5564,2697,5923,4182,4565,4445,3198,3537,4115]),(112494,[3060,3984,4755,4277,5612,5576,5425,4530,5937,5500,2732,3900,5378,2965,2828,5737,2537,5381,2022,5488,6690,4268,3925,2032,4118,3837]),(98936,[3729,5453,3843,4078,2228,1710,3631,3187,3453,6055,2206,4614,1695,6770,4810,4978,1944,3153,3134,3882,4327,3328,4492,5030,1272,5934]),(104694,[3489,4711,3284,5417,3875,2326,3628,4728,4865,2081,4676,918,6164,5378,2810,4915,2037,2803,6612,4069,3796,5443,4186,5471,4319,2693])]
private def n3_4 : LNR := [(100988,[4045,4191,4030,3607,4568,4177,3436,4692,2378,3850,3272,4245,3712,4325,3942,5059,4470,3680,4733,3797,3772,3062,3589,3745,3454,3157]),(91905,[3691,2421,2837,1490,2597,4412,5036,2391,5666,2350,5677,3334,4501,5584,2821,3978,5436,3765,3236,5488,3035,1608,2530,3448,1823,2750]),(103143,[5626,4730,3816,3890,4377,1756,2418,3159,3670,2928,2217,6805,5517,3561,3901,2007,3689,5991,2835,5565,4294,4176,2301,5824,4556,3534]),(93992,[3897,2939,2849,1163,4048,2083,3276,3596,6090,3850,5837,3855,4055,4368,1284,4557,5245,2980,3195,5642,2818,1674,4621,2907,3543,3620]),(96684,[1264,5758,5230,2199,1865,2722,5107,3616,2424,4377,4462,3049,3226,1172,5586,2550,4327,5936,4909,4322,3083,2751,4449,3530,5346,3424]),(107470,[3408,3863,3503,2540,4110,5003,5032,6753,4088,2549,4728,3119,2608,3750,3934,4550,2395,1524,3789,5855,4904,6390,2201,6639,5003,5232]),(90477,[4060,3069,1355,4774,5081,3857,2807,2486,5169,4234,4546,4505,3236,525,5152,4927,2856,2916,3841,1761,2741,3412,3641,4423,2066,3037]),(105403,[4924,1547,4323,4827,3332,4775,5292,3799,4186,3354,2283,3093,4668,4647,6208,2278,4711,890,4563,3992,4714,2077,7104,3911,6083,3822]),(110721,[1758,4158,4021,4731,5943,3963,3414,2631,3895,3180,5878,4479,3157,5175,3571,2518,7516,4905,4361,2201,6910,6167,5516,3723,2435,4515]),(94525,[2588,3618,3728,6575,2579,2636,2130,4334,4419,2829,4944,2383,4513,5374,1001,4419,1440,4661,5483,1513,3503,3472,3899,4546,6063,1875])]
private def n3_5 : LNR := [(101232,[4642,4452,3065,4430,4490,4432,4350,4058,3127,4370,3744,3439,3585,3224,2400,3936,4269,3643,4558,4629,3162,3518,4166,3662,4129,3752]),(91165,[4507,3973,3076,4,2376,3260,2990,2662,5813,3374,4965,3502,3791,5147,2703,5101,5106,2916,3119,5317,3815,1506,3565,2717,2902,2958]),(101708,[5145,5074,3968,4993,4472,1978,2328,3793,3359,1515,1618,5597,4319,3714,3724,4251,4801,5431,2292,5061,4751,3969,1459,5621,5553,2922]),(86851,[4320,1964,7051,3441,4555,1820,2976,4834,3118,4148,3228,2414,2507,3158,1870,2372,4559,3195,2909,2480,3465,4679,2865,2507,1941,4475]),(95914,[1724,5718,3639,1416,2523,2465,5188,4303,2318,4921,3612,2635,5817,1803,5544,2781,3756,4794,4689,3822,3459,4235,3690,3379,4542,3141]),(114280,[5261,6830,4618,5138,4070,4916,2971,6294,5551,3196,5837,3690,4643,3900,5873,3698,3655,5121,2338,4477,3534,3452,3999,2053,3594,5571]),(105176,[1948,2387,5446,4418,4472,5317,4730,2671,4378,4854,2491,4774,4573,2868,3013,7068,2967,5443,1605,4967,4046,5222,4811,2716,4009,3982]),(103163,[3472,1885,3852,5087,4459,3559,5416,4092,4049,3970,2648,3957,5513,5837,5606,1561,4305,1287,3799,4002,3421,2313,4985,3541,6078,4469]),(115736,[4265,4799,4603,2925,5710,4655,4581,3681,3542,3672,5290,4319,3733,4510,4048,3841,6605,4951,3568,1618,6091,4497,6418,6322,3935,3557])]
private def n3_6 : LNR := [(103615,[4387,3998,4113,4253,3735,4628,3520,3854,3255,4864,4259,4373,4386,3805,3198,3405,4328,3817,5813,3847,3861,3378,3816,3605,3292,3825]),(101287,[5701,5627,4940,4170,4648,2445,2191,1793,4658,3425,1278,5489,3443,3620,3800,2344,4576,4634,3193,5479,4450,3653,2315,4818,5382,3215]),(100642,[4878,2147,2926,4621,4327,2555,4376,2510,5379,6178,5198,3863,3215,1983,6161,5528,4217,2517,4149,2034,2792,4973,1813,5344,4037,2921]),(85667,[5727,1576,5006,2785,4083,1812,3793,5474,2475,2602,2766,3124,4118,3012,2459,2627,2415,3955,3172,1983,4156,5190,3502,1773,1587,4495]),(96309,[1006,4131,4526,2188,4286,5459,2393,5656,3966,4552,4198,5113,1760,3823,3279,2852,1484,1377,3702,4387,4052,4330,2885,6144,4297,4463]),(104578,[4372,4998,2583,4102,3575,2841,5300,4073,3181,4031,1997,3579,1543,6224,4670,6115,3883,4920,4588,3649,3850,2753,4432,5108,1699,6512]),(106960,[1931,1870,4797,4482,5251,5928,4299,3771,5359,5580,1912,3228,5077,3166,2720,6720,3601,5992,2991,5384,3178,3816,4198,3328,3950,4431]),(98614,[4144,1701,3817,5055,3938,4387,5247,4118,2986,3707,2373,3169,4673,4898,5804,2004,3445,1769,3136,4087,4356,634,6211,3809,5722,3424])]
private def n3_7 : LNR := [(102620,[4393,4087,4411,4218,3420,4878,4215,3612,3090,4028,4036,4889,3637,3456,3397,4707,4437,4274,4924,3697,3214,2963,3800,4084,3072,3681]),(104374,[3192,3458,3940,2524,4469,5706,3793,5466,3890,1824,5036,4848,998,2887,4330,3827,2436,2489,5086,4719,5480,4981,3119,4791,5271,5814]),(106884,[4075,5376,4256,5240,3791,4775,633,6475,4419,5620,5236,3829,4359,4768,5316,3021,4907,4091,1911,4478,1081,4021,4003,2825,3724,4654]),(91086,[5445,2129,6063,2815,2386,3217,4396,3797,4191,3032,2296,3082,4498,3569,3233,2878,4168,2994,3382,927,3076,5907,2269,3129,2596,5611]),(105117,[2274,3651,4321,3182,5879,4524,4560,3425,2415,4107,6408,3952,4256,6070,3358,2189,4759,5188,2237,1704,5263,4118,5385,6060,3251,2581]),(99489,[3431,4149,3319,6187,2140,2979,3404,4591,5270,2368,4623,2329,3869,5864,1906,4794,1722,4164,6530,2131,3739,4286,3741,4248,6013,1692]),(106356,[3604,5183,3559,4700,2649,678,4696,2515,3658,5833,4050,4613,2493,5627,5054,4941,1963,4311,4058,4496,5515,3938,5441,4072,1979,6730])]
private def n3_8 : LNR := [(97921,[4607,4045,3289,4378,3507,4592,4767,3303,2428,3724,3720,4929,3729,3335,2981,4056,3591,3913,4070,3622,3356,4105,3773,3089,3412,3600]),(95033,[3968,1891,3060,800,3544,3739,3666,3219,5082,2161,5720,4341,3402,5494,2624,4567,5254,4873,4720,5511,2842,1300,3852,2667,3594,3142]),(103812,[5886,4387,3564,4020,4766,1906,2199,4109,3827,3273,1481,5595,4677,3520,3449,3078,5123,4790,3267,6132,3908,4786,2689,6442,4546,2392]),(93507,[684,5906,3931,2382,1972,3570,5338,3638,3690,3186,2936,2666,4133,1902,6010,2284,3926,5336,5259,4090,3100,3943,3941,3555,3344,2785]),(94966,[2168,3683,3027,2677,3839,5796,2635,5403,3059,3174,3905,4298,2151,2427,2997,3653,2243,1946,3442,3923,5532,4114,1551,5226,5762,6335]),(105895,[5246,5003,3568,4935,2164,5777,823,6164,4136,5176,5260,3306,3845,4902,5792,3297,4344,4176,2647,3936,1996,5058,4251,1634,4269,4190])]
private def n3_9 : LNR := [(102189,[4323,4596,3991,4871,4435,3735,4734,3473,3308,3967,4321,4132,2957,3265,2955,3307,4395,3431,4683,4672,3467,4163,4232,3182,3901,3693]),(101634,[5012,4383,4345,4935,4287,2296,859,2627,2885,2511,2370,5759,5475,3646,4121,3119,4703,4639,4112,5521,5249,3986,1512,5808,4019,3455]),(86989,[5503,2517,6738,2748,4165,3026,3471,4296,3959,2810,2453,1162,3661,2473,2145,2595,4135,3536,2785,1532,3258,4282,3348,2911,2331,5149]),(90230,[754,5447,3870,2119,1219,3610,4735,4168,1671,4079,3079,4011,4449,2561,5391,2886,3986,5246,4924,3461,3763,3492,3477,2413,3407,2012]),(101292,[3281,4271,4461,1572,3489,6186,3837,5484,3461,3162,4643,5803,2163,3676,3287,3960,1553,1128,3823,4449,4842,4833,3000,5627,4733,4568])]
private def n3_10 : LNR := [(100101,[4470,4851,4530,4114,4064,4603,4451,3743,2751,3917,3657,4181,3389,3794,3249,4758,4167,2971,4107,3788,3827,3411,3618,3141,3837,2712]),(110600,[4652,4538,3890,5298,3125,4607,2738,7337,3213,3252,6210,5171,4900,4928,5895,3987,4198,4985,2754,4555,1040,4926,4399,2267,3186,4549]),(94510,[4544,2999,1592,4310,6967,3451,4565,3139,5760,5244,4617,3294,2617,1929,6449,3940,2712,4074,4031,1663,2851,3048,2057,4303,2666,1688]),(88204,[5669,1588,7073,2727,2426,3116,4321,4524,4727,2740,1958,2898,2252,3085,2833,2139,3724,4279,3824,1841,2949,5094,3872,2754,1498,4293])]
private def n3_11 : LNR := [(97178,[4337,3839,3197,4945,3255,4784,3711,2834,2772,4006,4330,3504,3830,3395,3007,3229,3661,3773,4179,4626,4151,3663,3626,3557,3062,3905]),(91343,[3865,3818,2366,1346,3977,2486,4171,2613,4974,2582,5709,3942,3200,4721,2301,5183,4919,2669,2628,5617,2550,2335,3827,2056,4415,3073]),(101709,[5090,3757,4392,4443,5337,2680,2109,2114,3399,3052,1801,5528,3163,4741,4584,2619,4550,5731,3616,5130,3616,5045,1665,3925,6223,3399])]
private def n3_12 : LNR := [(99941,[4832,3861,3013,4383,3447,4015,4136,3289,3469,4588,4102,3315,3851,2980,2931,2685,3582,4127,4341,4946,4067,3991,4408,3849,3597,4136]),(94429,[4123,3142,2473,469,3422,2066,4329,3226,5183,2548,5800,4700,5019,4733,2641,4698,5288,2854,3194,5830,3548,2741,2913,2796,3130,3563])]
private def n3_13 : LNR := [(100633,[3890,3875,3290,4925,4418,4666,4477,3486,3757,4398,4236,3325,3647,3599,2457,2965,4370,3669,3995,4278,4071,3834,3151,3550,3524,4780])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 3072 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 9437184 3855 386386650 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 9437184 3855 386386650 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 9437184 3855 386386650 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,2,4,5,6,7,8,10,11,12,13,15,16,17]
private def cSh4 : List (List Nat) := [[11,1,0,2,3,4,5,7,8,9,10,7,11,10],[1,11,1,5,6,2,3,10,11,7,8,9,8,7],[0,1,11,3,4,5,6,8,9,10,11,11,10,9],[2,5,3,11,0,1,1,2,3,4,5,7,8,9],[3,6,4,0,11,0,1,6,2,3,4,11,7,8],[4,2,5,1,0,11,0,5,6,2,3,10,11,7],[5,3,6,1,1,0,11,4,5,6,2,9,10,11],[7,10,8,2,6,5,4,11,0,1,1,2,3,4],[8,11,9,3,2,6,5,0,11,0,1,6,2,3],[9,7,10,4,3,2,6,1,0,11,0,5,6,2],[10,8,11,5,4,3,2,1,1,0,11,4,5,6],[7,9,11,7,11,10,9,2,6,5,4,11,0,1],[11,8,10,8,7,11,10,3,2,6,5,0,11,0],[10,7,9,9,8,7,11,4,3,2,6,1,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,9,20000),(2,8,9,20000),(3,8,12,20000),(3,9,13,20000),(3,9,13,20000),(3,8,12,20000),(4,7,12,20000),(4,7,12,20000),(5,7,13,20000),(5,10,11,20000),(5,7,13,20000),(5,10,11,20000),(6,9,11,20000),(6,9,11,20000),(4,7,12,20000),(5,7,13,20000),(4,11,12,20000),(4,11,12,20000),(5,7,13,20000),(4,7,12,20000),(3,8,12,20000),(1,8,12,20000),(1,8,12,20000),(3,8,12,20000),(2,8,9,20000),(2,8,9,20000),(3,9,13,20000),(6,9,11,20000),(2,9,13,20000),(2,9,13,20000),(3,9,13,20000),(6,9,11,20000),(5,10,11,20000),(2,9,13,20000),(2,9,13,20000),(5,10,11,20000),(4,11,12,20000),(1,8,12,20000),(4,11,12,20000),(1,8,12,20000)],[(5,7,11,20000),(5,8,12,20000),(5,8,12,20000),(5,7,11,20000),(6,7,12,20000),(6,8,13,20000),(6,8,13,20000),(6,7,12,20000),(3,9,11,20000),(3,10,12,20000),(3,9,11,20000),(3,10,12,20000),(4,9,12,20000),(4,10,13,20000),(4,9,12,20000),(4,10,13,20000),(3,9,11,20000),(4,9,12,20000),(4,12,13,20000),(4,12,13,20000),(4,9,12,20000),(3,9,11,20000),(3,10,12,20000),(4,10,13,20000),(4,12,13,20000),(2,7,12,20000),(4,12,13,20000),(2,7,12,20000),(4,10,13,20000),(3,10,12,20000),(5,7,11,20000),(6,7,12,20000),(2,7,12,20000),(2,7,12,20000),(5,7,11,20000),(6,7,12,20000),(5,8,12,20000),(6,8,13,20000),(5,8,12,20000),(6,8,13,20000)],[(3,8,13,20000),(3,8,13,20000),(4,7,13,20000),(4,10,11,20000),(4,10,11,20000),(4,7,13,20000),(5,10,12,20000),(5,10,12,20000),(6,8,11,20000),(6,9,12,20000),(6,9,12,20000),(6,8,11,20000),(4,7,13,20000),(4,7,13,20000),(3,8,13,20000),(6,8,11,20000),(6,8,11,20000),(3,8,13,20000),(6,9,12,20000),(6,9,12,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(23681,[729,1024,1199,902,848,937,562,683,1052,831,842,963,957,1082,968,1192,801,882,1062,923,799,897,980,809,790,967]),(23550,[796,1012,342,892,614,926,1294,506,1231,726,1332,1395,832,996,659,928,1173,565,742,1137,106,749,958,1276,1204,1159]),(22426,[965,1462,949,497,374,1233,892,468,379,1337,1095,691,1140,603,972,755,898,546,968,528,1358,690,656,951,1324,695]),(22549,[676,1064,1020,981,824,1086,1159,909,1158,547,585,948,521,330,593,717,1043,1515,1111,601,1194,616,1208,1311,432,400]),(21848,[910,1149,727,497,1351,712,968,1369,337,644,316,1524,1211,1092,709,823,815,609,758,936,718,1313,598,762,456,544]),(26019,[910,826,1314,727,1339,1373,1264,1069,1313,691,1205,504,1233,847,1574,531,598,401,665,1463,978,1174,1248,1168,717,887]),(23163,[1189,764,492,1670,1072,953,1027,766,638,1176,964,767,436,1072,1548,1286,466,819,767,642,979,679,457,1133,415,986]),(23320,[1036,445,958,1451,955,692,587,1133,1038,1100,1330,990,993,1226,941,452,1092,571,916,219,835,865,1389,551,1159,396]),(25636,[1258,968,1188,812,32,1244,1103,1466,910,1193,485,999,606,1485,1293,617,1045,1388,727,1163,626,1048,1146,837,998,999]),(22131,[1325,151,1122,558,1069,916,863,1072,1227,863,687,1323,972,354,751,1055,845,1007,710,1041,1087,137,379,325,1062,1230]),(25777,[609,1406,695,867,1482,547,1078,837,1671,1109,595,714,1075,1119,1112,695,1351,1333,971,792,1110,1189,406,685,1321,1008]),(25181,[1065,620,1399,1380,1230,820,712,1115,872,1294,1174,1118,673,1071,737,848,1402,347,884,306,936,1019,1362,840,1452,505]),(24340,[1093,1026,1403,1482,982,229,1069,616,370,1039,1148,637,1269,681,305,584,711,1123,1072,1406,614,1158,886,1132,967,1338]),(26180,[1011,1228,633,849,1419,725,915,897,1610,1071,862,683,1047,1157,1043,911,740,1651,1066,712,774,1388,333,1024,1568,863])]
private def n4_1 : LNR := [(22716,[603,933,1078,843,750,755,759,765,917,851,819,898,835,1049,1063,986,588,857,885,781,916,902,933,760,1029,1161]),(24730,[787,880,492,1037,590,1355,1486,670,1294,660,1029,1458,945,1123,366,985,1086,432,1048,875,648,972,800,1195,1172,1345]),(24850,[971,879,816,1701,1255,1189,1070,602,623,1344,913,1099,688,1185,1510,1256,872,840,793,838,863,456,587,1236,224,1040]),(27423,[987,1274,246,1089,857,774,572,1236,789,1127,1166,1470,1097,684,1025,1475,691,1171,1120,1479,1448,1254,1579,730,1056,1027]),(21574,[594,1044,769,858,943,766,1294,546,1084,335,524,957,500,656,699,535,876,1354,1085,864,1399,466,1497,1145,504,280]),(21458,[769,879,732,158,1372,806,606,1238,228,631,495,1472,1207,880,1038,655,1153,732,969,599,565,1567,601,963,418,725]),(28141,[964,1636,1023,819,1498,691,1281,914,1599,1186,671,850,1190,1332,1240,836,1375,1534,989,470,987,1148,497,987,1372,1052]),(24536,[1077,964,1375,1413,947,568,774,633,416,728,1361,782,811,975,247,353,1206,1296,776,1502,1350,1238,609,787,895,1453]),(23566,[1232,400,1071,1489,957,671,543,1067,1121,1218,1183,1152,1174,1244,741,629,1023,578,570,237,887,988,1554,533,945,359]),(24205,[1215,827,1083,764,160,1184,1219,1383,872,1313,452,572,560,1226,1175,565,1149,1110,1339,1417,507,903,1108,454,756,892]),(23261,[1729,445,899,802,1279,927,675,1090,1204,657,644,952,1027,628,875,990,331,967,1073,1239,785,238,476,967,1361,1001]),(24728,[869,239,852,386,432,1254,1326,1363,770,1673,861,453,400,1418,915,800,859,1453,1136,1241,754,1242,1042,1063,1082,845]),(22660,[597,380,878,1394,1102,958,407,1474,1177,1080,1177,776,882,923,819,569,1336,751,260,421,857,901,1280,616,1045,600])]
private def n4_2 : LNR := [(23148,[717,733,1091,879,777,891,716,738,920,797,687,858,921,960,1122,1013,866,914,911,680,884,1055,1054,835,889,1240]),(21957,[907,789,625,245,1278,532,779,1187,404,822,738,1520,1145,958,979,626,1084,633,1072,835,818,1340,655,1043,314,629]),(25892,[700,1012,1382,685,1481,1504,1185,995,1287,544,1354,497,912,687,1324,755,674,268,935,1498,1065,1329,1182,865,971,801]),(24440,[1136,858,679,1651,1324,1282,1118,518,659,1325,1083,907,292,1066,1474,1339,697,950,981,825,832,733,492,921,367,931]),(25395,[972,1229,188,980,860,478,1079,1336,452,591,1188,949,1074,841,1069,1607,696,1257,996,1097,1219,910,1817,405,1149,956]),(25805,[1233,739,975,861,170,1314,942,1330,861,1326,443,1021,564,1473,1235,410,1109,1331,1105,1710,835,964,1145,855,1002,852]),(22884,[1576,245,1238,595,1218,950,923,1071,1319,775,661,1258,998,580,816,1185,844,907,548,1098,1082,0,450,370,1092,1085]),(26619,[1099,1594,895,665,1322,669,1153,971,1534,912,876,804,1129,1355,1269,840,946,1760,970,545,651,1234,433,730,1342,921]),(24292,[963,977,1339,1296,1005,747,773,802,352,859,1354,638,1421,960,109,603,823,1532,791,1235,824,1039,775,969,685,1421]),(23602,[699,861,1094,1387,852,738,777,1124,579,858,1389,648,835,598,345,478,1282,1231,390,1265,1165,1236,443,945,798,1585]),(28393,[944,1652,1272,985,1550,584,1226,1206,1339,1316,633,825,936,1111,1171,1122,1583,1207,818,514,847,1080,705,1093,1539,1135]),(22055,[1166,671,1222,765,1024,218,882,1004,1106,1119,603,1159,1066,275,868,1057,657,727,1072,1236,549,27,694,714,1170,1004])]
private def n4_3 : LNR := [(23183,[832,837,1102,890,712,785,778,878,1032,751,851,666,1014,989,930,1330,885,862,952,778,862,1085,877,819,716,970]),(21330,[916,1241,686,701,523,1355,798,307,385,1300,917,530,1210,370,995,823,1098,671,678,698,1051,839,655,657,1259,667]),(23580,[1022,1089,319,896,852,1273,781,765,1128,564,954,1033,785,1091,528,912,1264,592,934,815,215,729,1228,1224,1030,1557]),(22432,[568,1087,249,782,917,1161,1214,892,1253,726,1050,794,652,1123,263,932,1038,245,1088,887,304,628,922,1028,1187,1442]),(21602,[602,853,662,890,1031,1020,953,589,1263,633,442,972,693,574,435,710,777,1463,907,892,1341,700,1372,1102,352,374]),(21382,[1054,1003,846,497,1188,230,1161,1133,235,852,447,1333,1036,797,1013,579,752,451,1220,746,545,1199,743,972,591,759]),(25690,[1253,777,1067,937,1244,1382,1157,1075,1285,575,1186,467,1133,592,1381,595,290,573,936,1349,863,1397,1146,1231,989,810]),(24370,[864,488,606,1320,1275,1236,1209,836,558,1351,1049,850,382,1231,1352,1444,489,1153,691,776,945,746,499,1358,719,943]),(24747,[1051,411,1173,1532,1062,893,450,1044,1176,1262,1233,1244,1088,1191,679,691,1130,720,849,296,864,978,1411,770,1228,321]),(24264,[989,801,1121,705,251,1065,934,1090,879,1396,533,759,428,1553,1218,422,1110,1124,1305,1459,746,918,1107,568,859,924]),(23113,[1533,537,1331,499,1073,800,808,1065,1287,927,1031,1183,777,557,753,1079,832,857,928,1217,925,58,422,509,1107,1018])]
private def n4_4 : LNR := [(23543,[926,963,1028,995,687,867,697,1133,1144,945,830,638,949,939,801,1178,794,823,1039,848,950,1012,695,962,730,970]),(22512,[1099,1336,651,850,449,1410,617,492,409,1126,785,553,1367,628,1078,829,1107,848,596,821,1122,832,794,964,1299,450]),(24964,[990,970,371,940,877,1441,947,784,1141,634,921,1021,778,1423,386,929,1113,419,1082,882,638,702,1230,1444,1315,1586]),(25671,[923,1112,642,858,1072,225,759,1019,734,1454,1006,1113,968,525,959,1412,615,873,1147,1224,1157,1030,1750,739,1121,1234]),(22948,[656,1008,942,1093,813,1066,1280,852,1041,540,675,1002,492,220,591,790,1083,1415,1348,579,1128,721,1232,1223,660,498]),(22469,[852,455,684,283,1224,848,983,1252,300,864,589,1397,1007,1088,695,847,1011,698,979,780,839,1613,554,1265,637,725]),(24701,[672,769,1246,876,1211,1113,1024,1272,1269,596,1209,589,925,443,1530,413,828,577,229,1143,982,1369,1099,1220,896,1201]),(24638,[849,989,1574,1216,1074,616,998,733,357,905,1391,685,1455,960,216,634,956,1614,762,1290,674,893,809,933,696,1359]),(23299,[861,420,1039,1564,859,612,762,1219,1109,1114,1404,1158,995,1181,869,537,1025,473,882,208,814,826,1323,665,1168,212]),(24971,[1127,682,1118,725,233,1254,1197,1319,805,1284,509,750,606,1365,1410,548,1079,1432,1112,1261,438,826,1354,635,794,1108])]
private def n4_5 : LNR := [(23560,[851,876,1047,1038,572,757,879,1046,1077,785,835,687,1023,931,942,1230,1003,828,1008,848,916,1064,784,930,694,909]),(21559,[1109,1137,782,504,532,1272,657,248,415,1223,920,424,1225,464,897,995,1141,892,460,617,1123,925,736,969,1329,563]),(23668,[1110,688,540,1634,1446,959,936,807,595,1047,811,704,508,1042,1396,1241,432,1085,1013,886,678,707,364,1299,884,856]),(26319,[1083,968,386,755,903,514,1151,1111,773,1202,1398,1151,785,658,821,1604,771,1114,903,1192,1287,1391,1538,725,1115,1020]),(22970,[617,1176,1192,849,1009,1069,1205,745,1165,684,560,1103,556,573,391,979,528,1369,891,721,1067,713,1344,1398,692,374]),(23521,[1034,947,1144,455,1431,967,807,1330,303,943,357,1436,863,936,739,839,1122,485,1111,597,912,1506,623,1032,700,902]),(27065,[541,1436,711,911,1464,677,1071,893,1683,1205,601,779,1237,1245,1201,699,1302,1380,1222,788,1086,1072,580,790,1419,1072]),(24538,[906,944,1439,1346,999,700,1055,757,349,698,1359,765,1109,1152,120,577,842,1207,827,1298,1266,968,603,846,948,1458]),(23617,[691,224,1101,1327,1127,844,676,1040,1110,1337,1385,950,1078,1082,679,626,1092,642,1020,182,813,878,1390,619,1197,507])]
private def n4_6 : LNR := [(24513,[971,1041,1050,1042,694,985,664,1028,1125,862,1021,1023,1085,868,870,1225,997,995,926,1112,681,912,796,986,748,806]),(26451,[1100,702,1161,838,1112,1415,1494,1031,1342,801,1278,726,1005,542,1266,787,670,552,782,1153,1042,1694,1120,1106,827,905]),(23172,[463,703,644,1485,1328,1196,939,764,669,1375,979,1029,391,730,1353,1182,646,1098,499,829,718,728,520,1044,603,1257]),(27353,[955,1271,940,884,1469,426,885,1418,495,1028,1081,979,676,828,975,1718,1292,805,826,1322,1302,859,1709,898,1340,972]),(21829,[819,1418,1181,646,889,939,875,658,1168,621,1011,948,82,971,483,613,738,1088,822,753,1433,595,1138,1151,359,430]),(22577,[1457,222,1261,482,997,736,1016,1095,1273,867,596,1012,1101,536,861,1114,715,779,813,905,1332,172,509,433,1013,1280]),(26696,[1012,1535,775,714,1251,546,1038,777,1671,1026,876,824,1228,1337,1397,608,1182,1635,1013,492,850,1042,711,931,1165,1060]),(24858,[983,761,1272,1502,1009,733,932,563,324,747,1243,819,1036,922,450,362,1309,1209,1104,1596,1285,1179,471,811,905,1331])]
private def n4_7 : LNR := [(24625,[771,922,1134,968,752,980,637,980,1101,934,1059,876,1036,980,873,1339,1061,934,1026,1007,852,949,822,1055,775,802]),(21727,[789,1161,739,770,640,1192,993,655,396,1198,616,256,1589,712,857,886,937,788,484,886,1224,705,801,857,1153,443]),(22217,[724,1103,198,557,759,906,1098,860,1351,840,1203,807,789,1465,404,783,835,356,780,1010,422,422,1039,1208,915,1383]),(23740,[890,1119,267,874,818,1332,999,900,1101,754,981,888,861,1138,341,936,1010,401,1130,674,476,638,1139,1306,1153,1614]),(22504,[672,1099,1232,667,980,944,1025,728,1033,464,882,1048,230,520,631,615,772,1447,1117,626,1290,538,1251,1511,735,447]),(22358,[805,828,824,369,1250,968,757,1211,209,667,627,1685,1148,923,820,799,979,766,1137,627,522,1528,592,939,594,784]),(25841,[782,954,1371,832,1209,1375,1405,1094,1258,476,1259,535,1067,575,1494,675,511,308,1048,1331,1019,1307,1213,905,878,960])]
private def n4_8 : LNR := [(23881,[839,1002,1081,961,764,819,772,1093,1132,998,1022,768,894,967,816,1219,940,760,1076,1030,862,975,646,988,714,743]),(23695,[1070,1505,991,607,642,1461,757,459,407,1529,884,545,1454,626,938,872,1051,663,950,785,1264,671,859,796,1259,650]),(23722,[987,890,378,723,857,1188,1170,613,1156,617,904,703,996,1337,327,1067,1224,476,1083,800,397,651,1141,1407,1106,1524]),(25701,[940,1107,346,699,976,399,809,1320,592,800,1474,844,937,959,1130,1690,934,1256,934,1063,1274,844,1704,630,1015,1025]),(21899,[378,1134,883,770,800,942,957,448,1359,564,717,1291,506,513,553,653,791,1482,1016,1007,1008,537,1349,1309,660,272]),(21981,[811,718,624,78,1222,756,681,1251,267,785,956,1385,1104,981,1094,477,1161,776,1268,609,885,1173,650,1130,237,902])]
private def n4_9 : LNR := [(24126,[690,822,1019,1079,634,811,1144,1076,1018,820,887,711,1066,966,908,1135,993,811,1163,839,1103,963,788,874,876,930]),(21863,[789,1316,768,762,542,1150,689,632,202,1064,857,561,1233,665,1122,761,980,798,751,884,1029,513,610,1197,1620,368]),(23686,[1024,658,514,1530,1103,829,930,487,736,1304,1027,957,561,1094,1776,1053,771,924,826,705,1041,584,618,1285,245,1104]),(25764,[771,1400,386,841,982,728,434,1337,639,694,1414,1178,619,718,1109,1601,912,1000,1136,1310,1266,1010,1525,457,1140,1157]),(23122,[1007,1228,1176,851,680,941,1026,611,1202,676,824,1189,247,266,607,657,843,1296,1107,410,1421,893,1211,1465,624,664])]
private def n4_10 : LNR := [(24396,[658,846,1104,952,627,805,757,912,1039,924,1079,1023,1004,843,1068,1146,1057,905,1221,822,957,955,836,1071,796,989]),(26054,[984,959,1331,757,1224,1510,1305,949,1299,583,1414,660,1105,389,1532,726,662,632,775,1242,699,1447,1278,867,803,922]),(23961,[926,777,601,1681,1423,1192,1352,390,476,1226,989,982,517,939,1531,1276,745,1016,999,677,738,813,708,673,308,1006]),(26114,[1017,1091,262,804,986,471,728,1110,843,1119,1160,1134,868,811,1023,1489,757,983,900,1506,1477,1213,1735,549,1046,1032])]
private def n4_11 : LNR := [(23519,[659,788,1052,931,765,871,846,713,896,625,903,1048,908,1128,972,1182,893,821,961,1085,949,1079,711,901,1043,789]),(22367,[992,1595,826,1003,466,1434,973,1017,431,1163,570,660,1388,775,791,995,640,574,255,757,1233,736,631,795,1142,525]),(23203,[834,1157,384,964,841,1053,1037,570,1107,726,857,1197,919,1258,494,769,808,466,760,902,323,670,1307,1138,1023,1639])]
private def n4_12 : LNR := [(24291,[1248,731,1013,903,786,828,888,749,1022,728,844,905,1017,1037,920,1300,1107,937,801,1010,979,1033,930,979,822,774]),(23848,[913,1306,631,888,464,1481,851,871,554,1403,845,870,1730,607,833,948,781,926,541,893,1294,738,679,1077,1232,492])]
private def n4_13 : LNR := [(23677,[843,799,1110,934,657,761,834,813,944,604,774,1034,986,1218,1056,1156,920,831,826,899,1026,1002,845,991,1008,806])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 768 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 589824 922 22102184 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 589824 922 22102184 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 589824 922 22102184 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,2,3,5,6,8,9,10,11,12,13,15,16,17]
private def cSh5 : List (List Nat) := [[11,1,1,2,3,5,6,7,8,9,10,7,11,10],[1,11,0,5,6,3,4,10,11,7,8,9,8,7],[1,0,11,4,5,2,3,9,10,11,7,10,9,8],[2,5,4,11,0,1,0,2,3,4,5,7,8,9],[3,6,5,0,11,1,1,6,2,3,4,11,7,8],[5,3,2,1,1,11,0,4,5,6,2,9,10,11],[6,4,3,0,1,0,11,3,4,5,6,8,9,10],[7,10,9,2,6,4,3,11,0,1,1,2,3,4],[8,11,10,3,2,5,4,0,11,0,1,6,2,3],[9,7,11,4,3,6,5,1,0,11,0,5,6,2],[10,8,7,5,4,2,6,1,1,0,11,4,5,6],[7,9,10,7,11,9,8,2,6,5,4,11,0,1],[11,8,9,8,7,10,9,3,2,6,5,0,11,0],[10,7,8,9,8,11,10,4,3,2,6,1,0,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(3,7,11,20000),(3,8,12,20000),(3,7,11,20000),(3,8,12,20000),(4,7,12,20000),(4,8,13,20000),(4,7,12,20000),(4,8,13,20000),(5,9,11,20000),(5,10,12,20000),(5,10,12,20000),(5,9,11,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(3,7,11,20000),(4,7,12,20000),(4,11,12,20000),(4,11,12,20000),(3,7,11,20000),(4,7,12,20000),(3,8,12,20000),(4,8,13,20000),(1,8,12,20000),(1,8,12,20000),(3,8,12,20000),(4,8,13,20000),(5,9,11,20000),(6,9,12,20000),(2,9,12,20000),(2,9,12,20000),(6,9,12,20000),(5,9,11,20000),(5,10,12,20000),(6,10,13,20000),(5,12,13,20000),(5,12,13,20000),(6,10,13,20000),(5,10,12,20000),(4,11,12,20000),(1,8,12,20000),(2,9,12,20000),(5,12,13,20000),(4,11,12,20000),(5,12,13,20000),(2,9,12,20000),(1,8,12,20000)],[(2,8,9,20000),(2,8,9,20000),(5,8,13,20000),(5,8,13,20000),(6,10,11,20000),(6,7,13,20000),(6,7,13,20000),(6,10,11,20000),(3,10,12,20000),(3,10,12,20000),(4,9,12,20000),(4,8,11,20000),(4,9,12,20000),(4,8,11,20000),(4,9,12,20000),(4,9,12,20000),(6,10,11,20000),(3,10,12,20000),(3,10,12,20000),(6,10,11,20000),(6,7,13,20000),(6,7,13,20000),(2,8,9,20000),(2,8,9,20000),(5,8,13,20000),(4,8,11,20000),(4,8,11,20000),(5,8,13,20000)],[(5,8,12,20000),(5,9,13,20000),(5,9,13,20000),(5,8,12,20000),(6,7,12,20000),(6,7,12,20000),(3,10,11,20000),(3,7,13,20000),(3,10,11,20000),(3,7,13,20000),(4,9,11,20000),(4,9,11,20000),(3,10,11,20000),(3,10,11,20000),(6,7,12,20000),(3,7,13,20000),(3,7,13,20000),(6,7,12,20000),(5,8,12,20000),(5,8,12,20000),(5,9,13,20000),(4,9,11,20000),(5,9,13,20000),(4,9,11,20000)],[],[(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(25840,[1006,816,1137,967,935,644,775,1221,1108,1197,803,895,837,1013,1145,1139,1029,975,926,997,1075,992,1129,1049,1087,943]),(25099,[1113,494,1391,837,770,1305,1006,1240,1226,623,1208,663,1109,1329,1017,1053,297,1197,1259,1447,896,1103,634,458,579,845]),(27322,[1173,433,1134,727,1430,1495,1062,948,1081,1109,1332,798,1270,1308,1267,1288,650,1304,1251,1194,1039,1456,713,479,505,876]),(22608,[1117,974,1046,330,729,951,1075,334,1161,563,437,802,1265,1202,1159,1160,1391,768,598,414,573,910,1007,624,1283,735]),(23901,[994,624,1331,1056,1408,958,909,926,635,719,1128,967,1066,421,1336,730,885,467,706,1305,289,363,1295,1119,717,1547]),(23450,[895,965,816,931,1518,695,654,561,1347,848,952,781,611,948,403,902,886,346,1115,431,1355,1456,729,812,826,1667]),(26648,[404,1084,935,1617,460,1315,836,609,1126,1332,1325,1261,1316,1314,1461,602,1015,807,999,384,1148,966,1294,957,974,1107]),(23929,[692,1211,786,750,1271,844,1266,1713,1237,609,838,1315,943,445,1048,762,540,1481,1079,311,1150,379,772,830,892,765]),(24315,[384,1192,1086,897,1213,837,1031,960,488,1386,44,1121,1336,828,517,805,892,1223,1362,1323,447,1529,776,1121,751,766]),(23858,[1545,1371,848,1103,630,1037,608,423,677,1295,585,1132,363,1000,845,940,898,1457,1043,1262,1163,333,874,512,608,1306]),(23289,[931,351,549,887,604,744,1561,1124,209,747,1070,651,706,1461,731,498,1492,813,979,1012,1453,944,1149,972,836,815]),(24999,[894,1429,910,809,1582,1123,1380,1587,1074,952,909,1401,560,952,1204,688,562,1123,822,405,1066,556,748,877,916,470]),(23122,[1092,608,834,1448,508,1601,948,994,720,794,717,943,790,273,668,1586,492,720,352,756,1020,1244,798,1389,1226,601]),(22705,[938,659,549,922,598,449,1610,1117,489,985,1140,352,1008,1390,738,550,1094,1009,520,923,1107,849,989,1250,448,1022])]
private def n5_1 : LNR := [(26227,[1103,903,1195,933,972,872,783,1205,907,1173,848,941,970,1077,824,1091,1145,999,1123,928,1200,913,1259,1042,958,863]),(23502,[1402,749,405,1120,978,389,315,975,1509,809,1214,1097,928,1044,1014,420,1080,847,933,1029,530,1118,856,1298,1081,362]),(23400,[662,1260,856,1200,1362,547,717,711,1416,673,761,295,700,918,545,1110,490,497,944,873,1347,1198,1130,676,1036,1476]),(25899,[488,1080,1268,1747,629,1044,892,465,945,1496,1432,1254,1491,1378,1164,724,624,781,996,513,1057,848,943,828,1005,807]),(23072,[947,299,1340,790,1205,807,883,810,642,999,955,1002,843,480,1291,680,614,525,786,1237,444,290,1516,856,1367,1464]),(26117,[454,1197,1220,618,816,491,1151,570,999,913,1562,1281,413,785,1276,1620,1095,1041,1019,1411,1026,1181,905,1244,1115,714]),(22706,[807,712,481,968,475,780,1565,1188,247,484,979,690,703,1274,1098,486,1372,707,984,819,1185,1109,1177,941,432,1043]),(23681,[1302,482,729,1374,764,1518,960,747,702,919,601,1268,751,265,824,1488,605,800,414,644,1286,1427,974,1199,916,722]),(23839,[947,1285,856,686,1590,715,1246,1299,915,1029,1235,1121,978,471,933,601,495,1583,829,159,1209,512,783,868,854,640]),(23967,[367,1448,1186,725,1162,1169,798,820,612,1163,56,909,1130,753,867,309,978,1030,941,1463,811,1469,727,1316,998,760]),(25367,[1522,1305,884,1101,559,1081,884,792,1107,1205,896,964,593,1048,786,724,1341,1582,615,1090,988,546,453,991,649,1661]),(24392,[351,993,743,924,899,908,1185,1031,707,1339,109,1051,1291,916,460,843,916,1365,1449,1289,315,1440,649,1194,959,1066]),(25423,[613,1079,623,809,1573,1179,1372,1636,1158,901,1176,1275,918,566,839,786,933,1458,764,503,1108,667,1053,541,1013,880])]
private def n5_2 : LNR := [(26349,[1134,931,1301,1077,885,781,1072,1133,1075,992,805,812,1110,892,1007,928,958,940,1114,1177,1149,862,1022,1010,1211,971]),(26602,[494,1258,1377,635,744,838,1209,730,983,781,1824,1175,452,641,973,1522,1361,1058,1147,1186,895,1130,881,1392,1036,880]),(23595,[451,888,680,987,1407,740,704,794,1299,744,862,676,630,1024,532,1050,986,382,1198,627,1476,1116,506,808,1320,1708]),(23096,[987,1069,1157,521,858,1289,1109,531,1120,493,618,686,1337,999,931,1356,1725,696,610,613,863,665,911,399,1004,549]),(24032,[975,472,1006,872,1462,988,942,918,621,1007,1033,1107,1099,517,1257,997,1008,454,927,1119,338,307,1149,1252,628,1577]),(24631,[1489,1312,895,1520,659,859,553,841,750,1003,769,958,378,1090,974,1164,1161,1710,918,1050,707,557,581,605,708,1420]),(22698,[1198,612,706,864,715,581,1453,827,73,473,1204,545,919,1234,681,373,1054,1268,965,573,1193,1071,1311,1005,891,909]),(22575,[1143,336,900,1410,510,1213,993,828,746,828,575,1208,793,261,750,1394,447,923,284,759,1114,1441,819,1159,1084,657]),(24683,[621,1267,859,741,1335,907,1306,1785,1227,617,804,1485,807,749,938,817,534,1415,757,551,1065,578,1150,721,850,797]),(23024,[841,786,377,1050,717,486,1672,933,176,700,1008,634,929,1303,1083,660,1045,914,1025,1036,1136,1076,1134,665,795,843]),(24974,[1291,1271,706,1280,883,1276,695,673,1042,1417,727,729,68,979,1054,859,1109,1450,684,1422,1084,539,1099,585,765,1287]),(24419,[560,1310,1032,729,1353,1203,820,909,566,1603,159,831,778,1048,988,501,1085,986,1176,1056,651,1355,803,1345,1012,560])]
private def n5_3 : LNR := [(26101,[1159,1079,982,759,909,803,816,1312,873,1214,988,952,1065,990,1039,980,999,879,905,1014,1138,1045,958,949,1282,1012]),(23646,[1167,806,317,1156,945,838,400,998,1569,737,1168,1249,846,917,711,524,1163,850,919,1196,531,1084,1163,958,1061,373]),(24804,[1031,540,996,500,1170,1541,820,1020,950,798,1395,644,946,1476,1263,1010,352,1241,1056,1156,894,1265,418,759,688,875]),(23942,[1171,828,349,1080,1136,917,481,809,1378,725,1367,1156,1045,925,590,465,1246,878,1108,1236,666,968,948,1076,1093,301]),(23886,[1002,1122,1111,547,1068,1093,1291,607,1240,981,451,587,1003,1285,1144,1341,1420,769,595,520,584,797,1113,656,1132,427]),(23901,[1086,636,1186,1088,1267,1028,911,1165,741,997,1093,815,938,570,1136,931,765,466,745,915,0,474,1172,1276,938,1562]),(27159,[715,1283,1095,640,520,931,1330,814,1287,882,1594,1187,547,561,1063,1476,1131,1183,1407,1048,723,1227,1112,1308,1017,1078]),(23110,[780,1032,653,1010,1356,438,1067,520,1259,975,856,696,857,1060,241,1169,406,542,1241,858,1249,1039,589,810,936,1471]),(24239,[502,957,1083,853,1297,855,1136,1663,1093,438,707,1641,752,755,1053,720,705,1438,1039,484,1309,391,1020,675,963,710]),(24394,[327,1456,1189,913,1100,1071,989,941,503,1205,163,845,1283,694,778,536,1018,1109,1340,1355,604,1504,922,1074,789,686]),(25900,[1714,1496,932,1518,756,1016,864,662,840,974,664,1105,433,1164,1168,912,1123,1542,938,1308,889,535,548,629,802,1368])]
private def n5_4 : LNR := [(26439,[1220,1145,1007,870,932,874,899,1274,842,1124,1087,1028,1142,957,950,1068,1013,870,839,1042,1031,1165,1025,763,1173,1099]),(24378,[849,439,889,456,884,1481,526,1216,1062,877,1263,435,1127,1231,1307,1094,410,1393,1130,1113,930,1180,665,840,601,980]),(23960,[761,390,1003,578,759,1503,672,1333,1129,823,1276,472,951,1253,1243,1000,521,1213,953,1242,916,1149,530,711,629,950]),(26192,[499,1133,1280,1555,501,1232,856,750,1026,1185,1281,1115,1396,1523,911,764,622,892,804,507,965,722,1353,1194,1136,990]),(24184,[1156,947,1184,510,742,942,1433,572,1605,978,541,727,1356,1019,1064,1165,1591,849,520,539,648,825,695,822,849,905]),(24740,[954,607,731,948,1441,891,1137,733,748,934,942,990,1323,597,1358,1043,698,738,906,1305,411,377,1334,1076,951,1567]),(24300,[707,1185,1208,365,403,501,988,680,920,866,1406,1338,497,746,1097,1453,855,814,1348,1126,858,990,900,1380,945,724]),(23698,[1285,358,792,1479,752,1448,984,837,632,958,553,1155,715,111,741,1486,693,891,561,728,1346,1394,994,1212,940,653]),(23982,[859,1367,915,832,1487,871,1317,1733,1008,860,998,1285,768,760,881,760,545,1312,970,196,1019,299,675,858,907,500]),(25968,[411,1099,1194,868,1470,1140,976,879,401,923,266,1325,1278,1222,479,816,1265,1342,1069,1435,677,1473,734,1346,950,930])]
private def n5_5 : LNR := [(25747,[1100,1179,1023,913,897,778,888,1231,945,1025,1007,977,1220,923,1021,1023,920,729,772,1200,1175,968,757,998,1068,1010]),(24506,[1263,852,424,1361,1122,839,577,891,1510,523,1237,1115,1102,980,632,444,1165,947,1075,1300,554,972,993,1208,1045,375]),(26979,[797,1164,1103,496,796,917,1239,544,1084,736,1578,1279,463,771,982,1473,1038,1116,1163,1294,1147,1064,1274,1464,1166,831]),(24021,[384,1117,701,1162,1480,839,870,904,1306,888,929,597,605,869,643,1082,928,458,1086,670,1296,1344,1007,305,1071,1480]),(26356,[497,1285,1109,1426,754,1414,945,574,963,1369,1145,1177,1187,1393,1459,507,808,693,913,475,1179,877,1109,1257,935,906]),(23463,[1049,1078,1223,640,771,1128,1325,762,1460,828,526,552,1129,1149,865,1377,1544,647,492,558,443,696,820,893,768,740]),(25403,[1373,1061,627,1067,921,1031,536,649,778,1324,623,1446,593,1346,725,1263,1230,1629,926,1351,1160,275,754,748,639,1328]),(22317,[946,677,684,946,639,345,1467,1103,112,728,1135,286,765,1449,768,562,1128,904,778,865,1310,933,1384,937,786,680]),(23502,[1269,489,776,1668,567,1326,1009,887,589,907,508,1073,836,170,872,1592,537,972,726,664,1028,1365,753,1069,1224,626])]
private def n5_6 : LNR := [(26607,[1219,1070,1055,890,913,878,860,1280,886,1089,1073,939,1225,844,981,966,1086,964,932,1046,1198,1009,982,913,1224,1085]),(23677,[772,429,1005,807,1485,1050,871,938,635,1330,1110,1060,799,517,979,915,977,631,792,1225,449,292,1451,908,942,1308]),(26429,[560,1405,974,867,754,536,1145,703,1062,850,1400,738,548,840,1419,1629,988,1095,929,1397,920,1106,1227,1484,1104,749]),(24241,[856,1228,1070,1194,1362,870,786,782,1316,719,1000,415,708,1056,222,1115,574,407,1043,701,1199,1176,1019,952,925,1546]),(26550,[612,1001,994,1313,523,1152,1231,536,1298,1593,1369,1287,1511,1353,995,577,669,1023,800,642,1042,823,1076,1179,892,1059]),(24027,[534,1381,1232,768,858,1186,737,1045,558,1269,183,938,1029,616,659,450,1013,1076,1434,1108,525,1605,1019,1169,701,934]),(24230,[1506,1426,845,1233,545,992,679,630,816,1231,734,1140,388,1138,869,1166,1082,1432,945,1169,849,335,605,534,653,1288]),(23532,[1084,696,534,918,533,761,1741,1348,301,601,906,913,677,1447,783,636,1203,586,889,995,1199,1064,1271,940,532,974])]
private def n5_7 : LNR := [(25605,[1122,1205,1112,804,872,897,775,1259,804,1051,1029,972,1150,909,982,1010,1097,682,901,1051,1164,946,850,904,1062,995]),(24544,[1319,1039,259,1277,1093,836,571,1044,1546,737,1290,1013,1111,950,756,535,1234,814,987,1305,572,1008,1005,1128,737,378]),(24908,[894,480,1081,588,1016,1507,519,1204,1018,839,1193,466,1147,1455,1118,1262,530,1318,1143,1166,942,1129,728,881,434,850]),(24848,[999,356,980,463,962,1423,692,1179,1293,1247,1177,446,905,1331,1410,1012,429,1183,1108,1285,982,1134,585,748,636,883]),(23020,[1275,1039,1011,307,682,1006,1297,449,1199,742,424,841,1306,1198,1007,1330,1211,824,660,348,233,924,946,545,1348,868]),(24587,[924,459,1128,1207,1589,975,1057,834,464,866,999,1092,1098,554,1487,1054,951,431,1138,1251,332,309,1120,1058,770,1440]),(26713,[771,1216,1385,611,608,729,1470,642,1165,829,1774,1200,276,648,1025,1217,1100,1085,1304,1131,786,1276,834,1427,1288,916])]
private def n5_8 : LNR := [(26606,[1137,1129,940,919,943,1056,940,1191,761,896,1014,1070,1211,936,1104,1031,1175,808,1113,1039,1148,1003,795,953,1204,1090]),(23891,[1185,922,287,1197,1059,807,296,806,1375,535,1139,1279,986,972,800,534,1309,948,1074,1110,583,1083,1084,1131,1031,359]),(25065,[867,391,994,725,1018,1379,547,1242,1125,743,1186,410,1014,1462,1449,1122,533,1396,1084,1073,865,1254,622,838,687,1039]),(25094,[376,1023,1292,1427,372,1077,853,761,999,1560,1485,1226,1493,1431,678,697,582,779,571,844,1100,608,900,880,1280,800]),(22955,[1174,865,1316,460,717,946,1245,421,1263,653,527,609,1433,1105,908,1406,1320,809,806,605,637,747,986,332,1088,577]),(23027,[988,388,1192,657,1235,898,918,744,592,1075,1097,1199,1026,417,1187,724,641,471,974,1429,435,257,1388,723,930,1442])]
private def n5_9 : LNR := [(26207,[1143,1231,812,810,900,920,895,1282,824,1003,950,1076,1191,1068,997,1112,1026,825,796,1048,1121,1071,943,984,1104,1075]),(24358,[1407,991,394,1303,1075,855,473,1050,1383,847,1218,1056,980,908,818,515,1181,677,1316,1128,419,1187,1166,906,844,261]),(22956,[602,905,763,1047,1313,569,963,799,1390,759,890,735,645,1027,401,1066,810,103,1348,719,1294,1158,334,620,1047,1649]),(28047,[395,836,1320,1820,826,1184,864,771,1073,1449,1387,1560,1400,1547,1288,899,990,969,881,552,1192,1012,1226,706,934,966]),(22024,[792,952,1244,497,755,1100,937,566,1105,675,630,487,1290,917,1015,1324,1732,648,689,704,893,353,644,573,1237,265])]
private def n5_10 : LNR := [(26755,[1297,1105,1091,1016,908,892,1082,1198,914,976,964,1007,1159,913,1099,1019,993,849,987,1029,1082,1154,859,893,1147,1122]),(25811,[454,1322,1050,696,762,527,1038,656,856,898,1794,914,648,546,1144,1715,1267,1310,1147,1053,898,1094,849,1385,1111,677]),(23893,[723,1195,801,905,1502,664,780,573,1347,885,781,523,694,927,590,1068,621,349,1254,555,1520,1185,1221,794,881,1555]),(27071,[291,1215,1220,1666,495,1421,814,808,954,1268,1386,1310,1332,1494,1104,758,770,779,982,652,1139,852,1465,869,1121,906])]
private def n5_11 : LNR := [(26265,[1167,952,1139,1059,1032,826,1016,934,1124,1074,787,713,1069,954,1084,927,1024,927,1191,1027,1204,792,1114,1156,1119,854]),(24572,[1476,1105,790,1272,1231,700,450,975,1475,341,1182,1186,1022,1029,889,462,994,750,613,1371,609,1400,1065,1041,656,488]),(24931,[992,468,1136,384,947,1479,656,955,1215,882,1158,499,1058,1242,1415,965,314,1366,865,1191,1095,1277,829,991,486,1066])]
private def n5_12 : LNR := [(25972,[1254,878,1077,881,971,1013,1006,841,949,1030,1045,987,1058,831,914,658,1115,1030,1094,908,1159,977,812,1138,1278,1068]),(22673,[1318,811,400,857,1007,398,185,917,1406,885,1201,1391,1027,970,753,648,1180,750,596,952,604,1399,810,1109,539,560])]
private def n5_13 : LNR := [(26121,[1104,844,1092,981,954,769,839,1080,1068,1028,832,854,1097,872,944,1013,1169,1049,1317,780,1135,988,1171,1045,952,1144])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 768 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 589824 953 23613434 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 589824 953 23613434 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 589824 953 23613434 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,2,4,5,6,7,9,10,11,12,13,15,16,17]
private def cSh6 : List (List Nat) := [[11,1,0,2,3,4,6,7,8,9,10,7,11,10],[1,11,1,5,6,2,4,10,11,7,8,9,8,7],[0,1,11,3,4,5,2,8,9,10,11,11,10,9],[2,5,3,11,0,1,0,2,3,4,5,7,8,9],[3,6,4,0,11,0,1,6,2,3,4,11,7,8],[4,2,5,1,0,11,1,5,6,2,3,10,11,7],[6,4,2,0,1,1,11,3,4,5,6,8,9,10],[7,10,8,2,6,5,3,11,0,1,1,2,3,4],[8,11,9,3,2,6,4,0,11,0,1,6,2,3],[9,7,10,4,3,2,5,1,0,11,0,5,6,2],[10,8,11,5,4,3,6,1,1,0,11,4,5,6],[7,9,11,7,11,10,8,2,6,5,4,11,0,1],[11,8,10,8,7,11,9,3,2,6,5,0,11,0],[10,7,9,9,8,7,10,4,3,2,6,1,0,11]]
private def cU6 : List (List (Nat × Nat × Nat × Nat)) := [[(4,7,12,20000),(4,7,12,20000),(5,7,13,20000),(5,7,13,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(4,7,12,20000),(5,7,13,20000),(4,11,12,20000),(4,11,12,20000),(5,7,13,20000),(4,7,12,20000),(1,8,12,20000),(1,8,12,20000),(6,9,12,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(4,11,12,20000),(1,8,12,20000),(4,11,12,20000),(1,8,12,20000)],[(2,11,13,20000),(2,8,10,20000),(2,8,10,20000),(2,11,13,20000),(5,8,12,20000),(5,8,12,20000),(3,9,11,20000),(3,10,12,20000),(3,9,11,20000),(3,10,12,20000),(4,9,12,20000),(4,8,11,20000),(4,9,12,20000),(4,8,11,20000),(3,9,11,20000),(4,9,12,20000),(4,12,13,20000),(4,12,13,20000),(4,9,12,20000),(3,9,11,20000),(3,10,12,20000),(4,12,13,20000),(6,11,12,20000),(2,7,12,20000),(4,12,13,20000),(2,7,12,20000),(6,11,12,20000),(3,10,12,20000),(2,11,13,20000),(2,11,13,20000),(6,11,12,20000),(2,8,11,20000),(2,8,11,20000),(6,11,12,20000),(2,7,12,20000),(2,7,12,20000),(2,8,10,20000),(2,8,10,20000),(5,8,12,20000),(4,8,11,20000),(2,8,11,20000),(2,8,11,20000),(5,8,12,20000),(4,8,11,20000)],[(3,8,13,20000),(3,8,13,20000),(4,10,11,20000),(4,10,11,20000),(5,9,11,20000),(5,10,12,20000),(5,10,12,20000),(5,9,11,20000),(3,8,13,20000),(3,8,13,20000),(5,9,11,20000),(5,9,11,20000),(4,10,11,20000),(5,10,12,20000),(5,10,12,20000),(4,10,11,20000)],[],[],[],[(9,10,12,20000),(9,10,12,20000),(9,10,12,20000),(9,10,12,20000)],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(76917,[2265,2004,2534,2808,2713,2280,2400,2344,2511,2957,2503,2434,2527,1461,2565,2290,2175,2086,2499,2155,2278,2971,2378,2976,2465,2082,2506,2174,1766,2413,2760,2637]),(85577,[3650,2802,2599,2859,3595,1323,2302,3395,3616,2099,1610,1505,2325,3130,2399,1548,3341,3797,2899,1801,2722,2241,3740,2588,3262,3035,2938,934,2556,2179,4402,2385]),(83543,[1593,1178,3833,3262,1973,3675,2013,3087,2485,2029,4182,1408,1360,2963,2157,2803,1934,2603,1263,2154,2619,3118,1887,2644,3507,3097,3223,3351,3787,2585,3020,2750]),(83547,[3982,2658,2135,4259,3027,3403,2017,1490,2460,2579,2789,1839,3876,2657,1902,3304,2456,1603,3154,1171,2934,2438,3746,2396,2238,2539,2405,2478,3430,3182,1320,1680]),(73070,[3273,1611,0,2670,1727,3853,3535,2605,1598,1314,2720,1883,2686,3012,2363,1912,2861,3217,2168,2476,2464,2419,1248,1966,2439,1983,1704,2849,1477,2071,2732,2234]),(89501,[2137,3151,3314,2375,2803,2721,3479,2307,1913,2083,2107,3257,3718,2366,2284,3681,4137,2417,2333,2367,3849,3770,1798,2616,2340,1816,1710,2206,3500,3572,4313,3061]),(84824,[3166,1440,4061,1859,1717,3014,2341,3398,3071,1971,2986,2953,3371,2372,3222,2683,3050,2974,3061,4304,1899,1729,4045,3135,2220,1060,2722,2997,2086,1675,2676,1566]),(85102,[2900,3562,1785,736,2655,2489,2618,2427,2932,3179,3083,1395,2665,1834,3989,1966,2593,1633,1859,3790,2709,3457,3148,3222,2105,3906,2166,2871,3126,3573,2044,2685]),(83211,[1218,3509,2558,3341,3295,1970,3777,2698,804,3611,2635,3036,2616,3931,2999,1080,1511,2538,3348,2929,2670,1659,2223,3130,1930,2288,3365,2726,2717,2803,2609,1687]),(73675,[999,2775,2053,2223,1824,2816,1459,2562,2911,3312,1908,3551,2360,2057,2315,2843,1684,2638,1134,2947,4332,1484,3123,1292,2413,2534,1400,1786,2710,2205,2210,1815]),(78442,[3835,4270,3291,2703,1664,2557,2593,2572,2439,1393,1205,3895,2217,2098,2358,2798,1390,2857,1250,1983,840,3274,1841,2651,2277,2948,3605,2630,2622,2362,2015,2009]),(83621,[3409,2892,1787,92,2864,1970,2167,2439,2883,3674,3680,2312,2021,2157,3545,1965,2986,2778,1531,3340,2638,3572,2467,3317,2454,3065,1805,2870,3023,3893,1502,2523]),(78760,[2314,3139,3021,1386,2318,1552,1754,3100,2196,2825,2590,2317,1306,3810,3063,4141,2039,2488,4284,976,2571,2696,2154,1656,3556,2294,1791,3406,869,2543,1764,2841]),(79750,[3295,3715,2774,3632,3074,1505,3907,2972,3838,1835,965,3407,1998,2218,2383,3028,1921,2672,1183,3031,592,2850,1634,2258,2073,2822,2281,3358,2741,1838,1587,2363])]
private def n6_1 : LNR := [(77665,[2167,2286,3011,2426,3236,2499,1974,2459,2267,2024,3048,2800,2008,2329,2093,2004,2343,2676,2226,2712,2582,2875,2335,2955,2302,2172,2221,2094,2630,2261,2190,2460]),(84790,[3249,2849,1381,3478,3069,1902,2059,2319,2998,3176,1420,1704,828,2581,2249,1810,3763,3314,3565,2247,3148,3628,3432,3344,2963,2563,3454,2768,2363,1281,3911,1974]),(82338,[2756,3050,2906,2247,2751,2853,3349,1471,3917,2633,3298,2096,2217,2861,827,3112,2468,2111,3569,3722,2217,1677,1907,1464,1158,3858,3305,1686,2045,2074,2405,4328]),(81754,[2298,1097,3686,2320,979,2465,3198,3355,2861,2671,1959,2348,3331,2572,2585,2715,2655,3031,3456,4312,2000,3354,4237,2438,1304,1218,2270,2503,2043,2296,2514,1683]),(81052,[3234,2323,2597,3447,2865,3184,1912,1980,2192,2032,2539,2468,3825,2951,1862,3167,3136,1552,2845,860,2415,1856,3905,2692,1766,3335,2736,2541,3767,2891,561,1616]),(87885,[2434,3344,3000,2248,2837,2661,2960,3230,1160,1610,1948,2483,3367,2180,1156,4218,3311,2852,2975,3105,3828,3262,1443,2408,3255,1880,2070,3647,3099,3903,3564,2447]),(77307,[2981,3604,2746,3525,1140,866,3035,2153,3681,1881,1669,4030,1811,1803,2676,2598,2337,3023,1325,2437,1103,2485,1413,2770,2634,2351,2586,2468,2469,3966,2033,1708]),(75265,[1619,3729,3774,1856,1221,1263,1263,2333,2240,1732,2854,2037,2284,3613,3574,3432,2711,2024,3414,1139,2627,2798,2414,1729,3121,2559,1690,3213,785,1281,1739,3197]),(84826,[3131,2943,2570,1477,2745,2792,2852,2424,3272,3636,3055,1192,2741,1707,3418,1099,2441,1248,1155,3261,3152,3800,3341,2703,2938,3026,2404,3378,2087,3953,1785,3100]),(80893,[1386,2998,2142,3308,3156,2212,2218,2962,538,4192,2436,2427,2346,3504,3985,1741,2083,2728,2491,3256,2284,1824,2179,1463,1731,1822,4409,2206,2774,3489,2457,2146]),(80041,[2210,1816,1745,2721,3240,3001,2597,1705,2768,3715,2211,4620,2447,1988,3034,3995,1038,2597,1505,2570,3704,2493,3184,838,3446,3027,1695,2084,2058,1454,2916,1619]),(80707,[2458,2146,3090,2998,2718,1687,2714,1828,833,3532,1681,2994,3474,3611,3899,525,1586,2635,2775,2970,3241,884,1370,2839,1582,2882,3308,2979,3019,2425,3137,2887]),(91676,[2982,3707,1244,1169,2793,3075,2882,3588,2835,3332,3413,2721,3029,2703,3380,1590,2553,2594,2188,3350,2867,3665,3129,3905,3491,3864,1864,3118,2326,3299,1519,3501])]
private def n6_2 : LNR := [(75013,[2291,2207,2680,2040,2887,1915,2870,2587,2051,2347,2354,2146,2182,1878,2214,2102,1947,2017,2483,2233,2372,2634,3090,2024,2088,2280,2386,2431,2641,2450,2553,2633]),(68469,[2850,1173,718,1415,2359,3958,2909,1815,1930,1240,2125,2058,1966,3493,2759,2389,3177,3140,1754,1953,1854,1964,1180,2573,1596,1692,1539,2196,1709,2848,2674,1463]),(88286,[2068,3470,2768,2090,2552,2998,3260,2818,1761,1343,1803,2673,3701,2550,2355,4157,2847,1934,3212,2666,4201,2930,1846,3018,2597,1293,2367,2341,3641,3593,4042,3391]),(82851,[2686,2714,3218,2107,2979,3038,3188,1504,3897,2386,3611,2514,1846,2252,913,2729,3207,2582,3984,4210,2526,1914,1540,1419,1946,2806,3865,1478,2098,2438,1684,3572]),(82915,[3267,2698,2305,4164,2789,3524,2082,1800,1875,3024,3076,2706,3252,2707,1417,2853,3024,2241,2611,1049,2357,1813,4244,3199,1540,3029,1639,3185,3055,2895,1074,2421]),(83191,[2232,2613,2866,3751,3251,1680,2560,2899,666,3615,2400,2879,3797,3426,3758,742,2087,3112,2746,3185,3251,2254,1349,2154,1979,2665,3886,2138,2402,2618,2190,2040]),(80235,[1029,2773,1327,2862,3174,2904,1600,1327,2806,3397,2678,4396,2260,1646,3048,3869,1501,2615,1585,3666,3137,1938,3571,1269,3159,2884,2100,2034,2110,2697,3285,1588]),(77962,[2697,4216,2290,3430,1357,1356,3256,2472,3792,1153,1674,3434,2804,2650,2498,2760,1375,2882,1142,2383,835,3294,2080,2747,2273,2237,3155,2087,2956,2710,1550,2417]),(77580,[1669,3567,3580,1667,1571,1470,1546,1828,2584,2290,2743,1851,2751,3918,3771,2894,2625,3016,3416,1155,2475,2679,2432,1475,3262,2487,1059,3491,911,2021,1977,3399]),(79279,[1299,3310,2977,2009,2288,1470,1841,4024,2016,2011,2832,2700,2591,3369,3172,3014,3629,1763,3544,1722,2260,2618,2331,2027,3995,3123,1839,2540,714,1626,1327,3298]),(76882,[3580,4189,2449,3519,1132,1013,2935,3190,3227,1497,1866,3684,1484,1793,2212,2489,2120,2399,1064,2778,1872,1874,1614,2841,2645,2204,2680,2801,2806,3058,1554,2313]),(80917,[2369,1963,1710,2139,2544,3120,2471,2061,2939,3486,2346,4425,2647,1967,2537,3425,749,2795,2369,2148,3676,2558,3031,1810,3576,3665,2299,2075,1368,2050,3356,1243])]
private def n6_3 : LNR := [(78398,[2272,2669,2245,2186,2716,2621,1931,2674,2687,2849,2748,2684,2558,1632,2324,2135,2546,2145,3007,1892,2004,2588,2121,2576,2479,2006,2783,3041,2460,2346,2783,2690]),(86418,[1537,1294,2953,2875,1818,2475,3309,3210,3229,2788,3986,1654,2318,2437,2895,3501,2481,3980,2170,1549,1779,2580,1880,2826,3057,3946,2940,2867,4328,2623,2643,2490]),(82864,[2967,2829,1866,2212,3464,1379,1877,2910,3562,2644,1163,1538,2074,3222,2243,2103,3372,3542,1909,2001,3252,1599,3851,2349,3295,2388,3239,2391,3063,1954,3559,3047]),(83656,[1374,1102,3132,3395,2005,3057,2425,3443,3119,2620,3554,1188,1773,2056,3513,3280,2016,3275,1665,1917,2936,2477,1592,2990,2981,3093,3247,2351,3886,2874,2142,3178]),(80419,[3707,2100,2518,3676,3034,2981,2339,1503,1649,2190,2829,2513,2575,2457,1748,2533,2901,1420,3393,1371,2528,1878,3975,2822,2689,2644,1972,2342,3913,3248,901,2070]),(73590,[3439,1211,891,1683,1873,3800,3417,2627,1749,1499,2360,2520,2291,2962,2494,1907,2593,3176,1954,1467,2904,2011,2031,1821,2302,2392,2608,2420,787,3276,3210,1915]),(89267,[2073,2800,2626,2770,3527,2989,4424,2400,1957,2455,1646,3607,3271,2466,2680,3406,3765,2329,2738,2517,3541,3988,1965,2079,3251,1641,1439,2840,3333,2159,3119,3466]),(82003,[3117,1858,3191,2403,2220,2452,2205,1308,3878,1780,2815,3225,2494,2481,1805,1872,2757,2287,3355,3873,3729,1748,1310,1941,1320,3681,3558,2152,2461,2384,2343,4000]),(83250,[3054,2743,1970,1260,3065,1948,2840,2724,2690,3503,3251,1654,2337,2018,3196,1913,2294,1254,1135,3633,2949,3661,3218,3158,2806,3357,2021,2721,1860,3802,1991,3224]),(81758,[2294,3176,3964,3237,2832,2922,3333,2788,722,4555,1666,2577,2497,3441,3347,804,1942,2546,2461,2881,2008,1581,1460,2100,2210,2514,3492,2084,2413,3089,2898,1924]),(80476,[746,2778,1238,3055,2787,3361,1993,1419,2499,3129,2587,4379,2085,1911,2898,3415,1442,2697,2397,3614,3134,1859,3702,2209,3408,3267,1918,2322,2009,1715,3159,1344])]
private def n6_4 : LNR := [(75039,[1780,2601,2439,2467,2794,2299,2097,2500,2690,2544,2452,2354,2711,1530,2396,2183,2393,2425,2551,2333,2136,1877,2321,2656,2299,2050,1691,2484,2619,2331,2364,2672]),(85036,[1788,1454,3848,3057,1712,3513,3078,3182,2972,2399,3331,1234,2175,2190,3297,2857,1751,3507,1730,1670,2994,2204,1949,2914,3176,3704,3049,3165,3906,2224,2340,2666]),(80523,[2852,2982,1864,2856,3188,1456,1907,2344,2678,2976,738,700,1543,2346,2204,2202,3911,3237,2320,2713,2807,2375,3814,1963,3222,2549,3762,2715,2728,1541,3513,2517]),(84743,[3514,1167,3599,2405,1964,2605,2820,4120,2737,3024,2250,2798,2366,2299,3288,3587,2610,2687,3382,3964,2023,1868,3664,3362,2124,838,2731,2790,1444,2454,2153,2106]),(84222,[3688,1558,2162,3988,3681,2658,1992,1969,3220,2752,2804,2760,3949,3153,1993,3032,2951,1602,2909,872,2621,2582,3525,2049,2609,2678,2366,3126,3080,3068,762,2063]),(71191,[2777,936,806,1864,1639,3374,2614,1945,2118,1462,1529,2579,2148,3143,3501,1924,3525,2560,1976,1866,2091,1999,1396,2385,1561,2851,2499,2210,1570,3050,2756,2537]),(87727,[1473,3277,2652,2769,2814,2327,3577,4185,1542,1720,1989,2865,3672,2487,2101,3657,4184,989,2954,2435,3380,3134,1853,3034,3082,2764,2385,2380,2444,3110,3412,3080]),(77550,[2110,3257,3662,1960,1868,1719,1252,1709,2330,2141,3081,2208,1648,4127,3580,3134,2356,2281,3709,1544,2012,3307,2124,1937,3509,2590,1445,3119,860,1887,2384,2700]),(89220,[3535,3391,1714,695,3448,2810,2804,2399,3062,3645,3786,1970,2632,1907,3825,1630,2663,2329,2017,3752,2641,3762,3094,3542,2651,3666,1562,3045,2338,4174,2149,2582]),(80435,[2028,2345,3542,2299,2846,2121,2398,1917,657,4259,1935,3489,2716,4074,2336,784,2126,2797,2379,2737,2938,1875,1652,2687,1872,1986,3364,3526,3072,2655,2639,2384])]
private def n6_5 : LNR := [(78062,[2383,2669,2367,2373,3004,2743,1765,2822,2600,2447,2717,2771,2637,1765,2396,1973,2230,2397,2861,2043,2233,2227,1927,3064,2258,2139,2265,2596,2617,2207,2786,2780]),(80372,[2914,2592,2235,2695,3383,1445,2399,2372,3165,2281,733,1250,1756,2261,2204,1842,3458,3977,2220,1974,3325,2128,3932,3143,2960,2824,3104,2015,2355,1505,3386,2539]),(82779,[3455,2848,3489,2309,3152,3140,3534,1935,3624,3244,2678,2781,1878,2666,1123,2683,2970,2579,2726,3439,2281,2319,1520,1347,1250,3334,2612,2670,2111,1519,1698,3865]),(85577,[3493,925,3195,2864,1485,2570,2014,3184,3029,2273,1907,2725,3053,3190,3532,2683,2098,2197,3718,4688,2357,2096,3542,3250,1841,1561,2113,3300,2527,2396,2971,2800]),(82632,[2649,2139,2234,3522,3798,3246,1588,2335,1815,2002,2550,2738,3433,3187,1988,3245,3395,958,2822,1729,1973,2089,3722,2571,3099,3510,2689,2328,3163,3141,791,2183]),(68690,[3353,1613,719,2835,1754,2655,3636,2388,1301,1080,2984,2178,1151,2396,2611,2022,3247,2258,1971,2302,2738,1380,1615,1791,2410,1806,1634,2484,1851,2522,2395,1610]),(79003,[2578,3916,2015,3228,1142,1629,2941,3027,3251,1101,1987,3735,2834,3059,1889,2649,1321,2693,1051,2761,1114,2794,2525,3183,2477,2456,3096,2175,2678,2738,2027,2933]),(78048,[1883,3435,3665,2492,1521,1387,1307,1596,2279,2048,3226,2109,2239,3527,3834,2910,2951,2174,3333,1517,2540,3129,2497,2241,3658,2417,1618,2831,280,1826,2136,3442]),(83885,[3017,3489,1616,658,3101,2242,2622,2421,2763,3363,3024,1458,1808,2232,3638,2066,2406,1406,2310,3671,2591,4012,2898,3978,2489,3680,1970,2252,2834,3843,1791,2236])]
private def n6_6 : LNR := [(76416,[2266,2408,2119,2015,2959,2260,2066,2387,2270,2141,2778,2454,2729,1857,2403,2361,1865,2115,3122,2124,2089,2600,2348,2675,2297,2371,2601,2532,2973,1974,2834,2423]),(71602,[2684,972,859,2055,2205,3642,2900,3008,1895,1545,1560,2369,2021,3209,2381,1679,3372,2167,2124,2104,2077,2037,1712,1675,2204,3144,1793,2821,1366,3075,3197,1750]),(88494,[2341,3127,3115,2258,2536,2836,3778,2025,1530,2182,1718,3204,3405,1404,2783,3848,4157,2415,3013,2257,4074,3454,1444,3079,2815,1908,2056,2690,3135,3145,3552,3210]),(83535,[2776,2913,2754,2531,3238,3183,3041,2399,3704,2612,3330,2728,1320,2565,1041,3109,2484,2390,3930,3586,2799,1773,1781,1654,1191,2576,3690,1834,1673,2782,2251,3897]),(85586,[3228,1191,3078,2940,2911,2523,2963,3687,3124,2094,2256,2978,3065,2987,3877,3430,2624,2707,2585,4551,1642,2975,3506,2713,1529,1354,1712,3405,2614,1065,2367,1905]),(81331,[1868,3248,3734,2693,3367,2633,3889,2339,1237,3545,2134,2068,3432,4013,3150,826,1336,2756,2448,2714,2698,1592,1668,2667,2243,2413,3005,2186,2648,2468,2412,1901]),(75629,[1605,2255,1869,2217,2247,2720,1635,1704,2599,4086,2554,4065,2421,2246,1947,3637,1489,2446,630,3057,4024,2113,2800,1902,2907,2648,2138,1674,2378,1485,2438,1693]),(78553,[3270,4190,3194,2893,1177,2061,2990,2772,3092,1629,1356,3894,2051,2230,2151,2795,1862,1994,1347,2101,358,2997,2059,2534,2777,2573,3783,2444,2649,3038,2350,1942])]
private def n6_7 : LNR := [(76296,[2732,2323,2269,2065,2692,2258,1841,2356,2284,2703,2908,2467,2929,1721,2105,2341,2070,2351,2510,2202,1839,2389,2137,2674,2573,2089,2642,2407,2411,2196,2972,2840]),(85821,[1600,1467,3092,3222,1965,3632,3067,3444,3154,3016,3598,1103,2002,2543,3252,3353,1713,3379,2138,1653,1823,2695,1948,2153,3069,3281,3021,2735,4060,2777,3013,2853]),(84469,[3468,3390,1961,2978,3650,1434,2233,2350,2949,2340,1727,1454,1647,2999,2178,2470,3115,4036,2364,2111,3264,1627,3567,3771,2574,3060,2626,2821,2785,1378,3809,2333]),(85218,[2966,2564,1895,2740,3662,1678,2304,2874,3680,2652,852,1664,1746,3286,1952,1736,3055,3988,2526,1981,2954,2265,3726,3475,3731,2551,3308,2384,2304,2069,3424,3226]),(82984,[3266,2258,2078,3970,2801,3563,1699,1384,2446,2767,2565,2377,3613,3479,1631,2816,3068,1661,2997,1380,1927,2354,3675,2844,3013,2430,2729,2554,3279,3487,755,2118]),(72822,[2876,1230,146,3235,2150,3677,3167,2234,2355,1534,2730,2233,1500,3189,3287,1583,3205,1592,2290,2214,2562,3150,1728,2086,1968,2042,1775,2799,1278,1891,3363,1753]),(90055,[2325,3206,3291,2286,3514,2551,3440,2460,2379,1687,2948,3164,3545,2751,2250,3764,3889,1942,2213,2593,3690,3478,1873,2538,2555,1106,1799,2124,3487,3716,4500,2991])]
private def n6_8 : LNR := [(77929,[2497,2690,1997,2562,2199,2471,2275,2600,2780,2935,2479,2390,3241,1863,2117,2062,2501,2113,2827,2364,1861,2344,2085,2763,2800,2498,2535,2205,2394,1908,2955,2618]),(84800,[1668,1046,2931,2969,1765,3048,2965,3390,2491,2840,3907,1927,1803,2847,2560,2853,1841,3517,1562,1825,2356,2204,1959,2832,3908,2930,2610,3095,4254,2214,2797,3886]),(80807,[3111,2827,2844,2709,3892,1878,1334,2377,2649,2118,647,1071,1287,2688,2169,2318,3274,3462,2403,2607,3486,2529,3033,2921,3159,2919,3117,2068,2763,1457,3700,1990]),(83284,[2927,891,3169,2807,1181,1995,2874,3342,2618,2599,2391,2714,2781,2109,2910,2418,2787,3219,3896,4048,2399,3220,4379,2892,1675,1368,2477,2967,2178,1872,2436,1745]),(81875,[3247,1532,2580,3604,3191,1979,2228,1693,2183,2405,3139,2987,3597,3611,1421,2980,3506,1640,2944,1170,2183,2053,3721,3268,2478,3496,1996,1515,3390,3366,1111,1661]),(68051,[2610,1145,267,1449,2126,3701,3344,2125,2384,1511,2186,1991,1638,3895,2898,2316,3412,2662,1622,1943,1836,1623,1519,2257,1815,1487,1931,2070,1867,2483,2081,1857])]
private def n6_9 : LNR := [(76354,[2346,2101,2534,2506,2749,1929,1948,2409,2474,2718,2440,2500,2663,1426,2038,2318,2534,2439,2837,2611,1971,2595,1889,2935,2427,2406,1968,2627,2542,2427,2545,2502]),(84740,[1507,1315,2900,2724,1549,2892,3435,2584,3138,3119,4169,1771,2121,2052,3033,3444,2063,2822,1984,1617,2363,1929,2003,3174,3876,3341,3714,3139,3565,2067,2819,2511]),(84916,[3104,2780,3084,2184,2823,2877,3117,1662,3995,2314,3568,2744,1997,2718,1022,2059,2948,2462,4143,3866,2646,2070,2076,1321,1839,3752,3452,1389,2229,2473,2488,3714]),(84648,[2802,1380,3473,1687,1836,3145,2617,3752,3025,2343,2284,2577,3543,3059,2964,3091,3118,2525,3184,4749,1901,2345,4064,3327,2179,829,2786,3102,2137,1078,2534,1212]),(81092,[3555,1554,3150,4264,2748,2950,1739,1576,1219,2018,2676,2318,2863,3292,1109,3162,2487,1336,2475,1712,2639,2891,4040,3225,2875,2768,2457,1650,2866,3621,1255,2602])]
private def n6_10 : LNR := [(78217,[2674,2490,2254,2520,2403,2523,1883,2874,2590,3368,2609,2389,2402,2149,2004,2461,2496,2438,2711,2515,1820,2643,1885,2617,2387,2332,1777,2145,2806,2376,2777,2899]),(86949,[1410,2947,2488,2432,2740,2669,3985,2460,2035,2049,1292,2716,3490,2812,1987,4165,3214,1633,3222,2696,3808,3577,1751,2995,2675,1075,2095,2553,3387,3759,3791,3041]),(80760,[2024,3037,3061,2251,3223,2933,3504,1120,3584,2199,3707,2455,1795,2188,1116,2569,3268,2601,3263,3909,2544,1861,2253,1412,1099,3071,3777,1532,1991,1749,1567,4097]),(85037,[3308,1595,4128,2170,1885,2879,2040,3831,3241,2425,3098,2784,3670,2488,3108,2837,2999,2542,2895,3892,1973,1563,4091,3518,1720,788,2594,3027,1690,1745,2929,1584])]
private def n6_11 : LNR := [(80150,[2713,2835,2661,2236,2411,2732,2118,2689,2466,2508,2638,2810,2889,1444,2598,2045,2186,2033,2971,1869,2286,2386,2477,2640,2555,2564,2798,2763,2671,2491,3225,2442]),(85814,[1417,1964,2724,3359,1814,3393,2643,3691,2294,2396,3699,979,2670,2248,1577,3120,2107,4277,2340,2501,2800,2879,1763,2181,2848,3820,2533,4035,3693,2947,2698,2404]),(82903,[3549,3296,1908,3040,2672,1788,1023,2624,2769,3034,1566,1239,1547,2541,2329,2337,3713,4093,2041,2255,3653,3004,3502,2696,2318,2193,3641,1741,2945,1239,3759,2848])]
private def n6_12 : LNR := [(79945,[2480,2561,2212,2175,2301,2580,2519,2778,2476,2050,2555,2771,2924,2260,2504,1859,1865,2576,2883,2168,2372,2931,3083,1951,3035,2375,2981,1942,2852,2508,2655,2763]),(82011,[458,984,3155,2899,1932,2484,2978,3030,2938,2383,3498,1257,2103,2405,2396,3009,2220,3961,2119,1870,1693,3138,2647,2528,1925,3501,2379,3542,3310,3535,3014,2720])]
private def n6_13 : LNR := [(76300,[2485,2521,2716,2276,2460,2499,2349,2704,2122,2095,2588,2251,2740,1561,2602,1875,2213,2663,2456,2542,2697,2486,2459,1715,2901,2085,2179,2242,2988,2365,1997,2468])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 32 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2522 203535488 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2522 203535488 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2522 203535488 cN6 5 9 = true := by decide
private def cP7 : List Nat := [2,3,4,5,6,7,9,10,11,12,13,15,16,17]
private def cSh7 : List (List Nat) := [[11,0,1,5,6,2,4,10,11,7,8,9,8,7],[0,11,0,4,5,6,3,9,10,11,7,10,9,8],[1,0,11,3,4,5,2,8,9,10,11,11,10,9],[5,4,3,11,0,1,0,2,3,4,5,7,8,9],[6,5,4,0,11,0,1,6,2,3,4,11,7,8],[2,6,5,1,0,11,1,5,6,2,3,10,11,7],[4,3,2,0,1,1,11,3,4,5,6,8,9,10],[10,9,8,2,6,5,3,11,0,1,1,2,3,4],[11,10,9,3,2,6,4,0,11,0,1,6,2,3],[7,11,10,4,3,2,5,1,0,11,0,5,6,2],[8,7,11,5,4,3,6,1,1,0,11,4,5,6],[9,10,11,7,11,10,8,2,6,5,4,11,0,1],[8,9,10,8,7,11,9,3,2,6,5,0,11,0],[7,8,9,9,8,7,10,4,3,2,6,1,0,11]]
private def cU7 : List (List (Nat × Nat × Nat × Nat)) := [[(2,11,13,20000),(2,8,10,20000),(2,8,10,20000),(2,11,13,20000),(5,9,13,20000),(5,8,12,20000),(5,9,13,20000),(5,8,12,20000),(6,7,13,20000),(6,7,13,20000),(3,10,12,20000),(3,10,12,20000),(4,10,13,20000),(4,10,13,20000),(5,9,13,20000),(3,11,13,20000),(3,11,13,20000),(5,9,13,20000),(3,10,12,20000),(4,10,13,20000),(4,10,13,20000),(3,10,12,20000),(2,11,13,20000),(2,11,13,20000),(3,11,13,20000),(2,8,11,20000),(3,11,13,20000),(2,8,11,20000),(6,7,13,20000),(6,7,13,20000),(2,8,10,20000),(2,8,10,20000),(5,8,12,20000),(2,8,11,20000),(2,8,11,20000),(5,8,12,20000)],[(6,8,13,20000),(6,8,13,20000),(3,10,11,20000),(3,7,13,20000),(3,10,11,20000),(3,7,13,20000),(5,8,11,20000),(5,8,11,20000),(3,10,11,20000),(3,10,11,20000),(3,7,13,20000),(3,7,13,20000),(6,8,13,20000),(5,8,11,20000),(5,8,11,20000),(6,8,13,20000)],[(6,7,11,20000),(6,8,12,20000),(6,8,12,20000),(6,7,11,20000),(3,7,12,20000),(3,7,12,20000),(4,10,11,20000),(4,10,11,20000),(5,9,11,20000),(5,9,11,20000),(6,7,11,20000),(3,7,12,20000),(6,7,11,20000),(3,7,12,20000),(6,8,12,20000),(6,8,12,20000),(5,9,11,20000),(5,9,11,20000),(4,10,11,20000),(4,10,11,20000)],[(5,11,13,20000),(5,11,13,20000),(5,11,13,20000),(5,11,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(89047,[2404,1792,1984,2262,2666,2250,1857,2601,2032,2238,2204,2258,1780,1972,2268,2290,2770,1839,1994,2066,2873,2443,2650,2413,2475,2746,2297,2396,2173,1813,1741,2158,1867,2039,2288,2040,2726,1939,1859,2584]),(90043,[2807,3077,1673,1899,2339,3543,1829,1518,3009,2863,1759,2310,1280,412,2415,3427,1147,2587,1771,2498,2071,2203,2916,2439,2679,2212,2824,1725,2910,1993,3117,2899,2229,2395,2167,2979,1812,1580,1822,908]),(90523,[2528,1808,1594,2667,2697,2751,3264,2032,971,1648,1989,2300,966,2578,1259,2235,1513,2520,2638,1351,2691,1834,703,2474,3248,2260,3030,3106,1634,2243,3020,1783,3142,3162,3555,2032,1464,2691,2437,2705]),(89482,[2153,2471,1496,2245,1472,1564,2572,1968,2288,3127,2742,1759,3052,2851,1526,2569,2864,2820,2550,3338,2234,1953,1007,2624,2361,2039,3998,1530,3087,1959,1384,2243,3311,2675,728,1027,2521,1475,1123,2776]),(96022,[940,2305,2194,1590,2108,2785,2567,2223,3722,1986,2312,3504,2252,3451,3291,3513,3072,1602,902,1687,2039,2069,2746,2090,3259,1093,3218,2193,2622,2678,2032,2260,2069,2751,2847,2369,1596,2642,2642,2801]),(86532,[1003,3972,2564,2279,1741,2882,1282,1800,544,2482,2573,2199,3227,3076,2595,1759,1658,1466,1684,1876,2627,2222,2326,1310,1944,2794,2160,3236,1886,2273,2860,1788,1596,3135,1761,2079,3113,1109,2561,1090]),(83699,[2548,3037,440,2853,2467,2651,2872,2118,2417,874,1565,2512,2882,2182,1400,2658,2257,2661,1433,2750,1457,2019,1836,1436,535,2431,1139,1994,2165,3042,1218,2717,983,1794,2624,1935,2281,2128,2552,2836]),(93391,[2287,2143,3089,3365,1337,1568,1554,2416,2625,1996,1689,3951,2139,2520,2362,3089,1605,2215,2924,3322,3365,1186,2075,2495,1991,2269,1956,2445,1513,1994,3916,2191,1492,1306,1543,3078,2148,2555,2323,3354]),(90510,[3948,3565,2159,2329,1223,257,2169,2589,2061,1764,3148,1709,1959,2010,2641,2387,2855,1341,2360,2921,2478,2582,2219,2122,3302,1374,1056,3025,2616,2377,2166,2363,3048,1663,2731,1598,2041,3314,2063,977]),(87491,[955,2257,3060,2104,1776,1424,2403,1709,2147,2660,1832,643,1675,1846,1590,1338,2194,3096,1392,2178,2623,2281,3389,4013,1605,1614,1882,1678,1770,3423,2145,2512,2612,1776,2556,2227,2607,2134,3316,3049]),(94148,[3077,625,2927,2682,2199,2806,2996,2646,2892,2910,1823,1738,2390,3201,3104,1607,3474,3000,2441,1966,2162,2366,1504,1432,2271,2007,913,2853,2713,2349,2317,3386,2419,2784,1568,3063,2214,628,2903,1792]),(85357,[2314,1481,3365,1426,2381,3302,2112,1522,1739,1553,2334,2951,2171,1517,2529,1037,2031,1373,3186,2872,2082,2222,2841,2269,1208,2442,1667,2059,2113,1799,905,2151,3100,3177,1653,1356,754,3659,2461,2243]),(97632,[2732,669,2825,1830,2668,2870,2621,3540,2832,2774,2659,1454,2569,2534,2511,2052,2677,2990,2078,2917,2334,3158,1278,1140,2110,2456,1244,2268,3105,2197,3153,3301,3060,2399,2157,3277,2809,1171,3135,2078]),(92135,[1361,2542,3627,1980,2724,1338,2526,2371,1623,1776,973,304,1813,2761,1819,2628,2240,3402,2612,2184,1383,2381,3941,3767,2059,1796,2385,2343,2227,3247,1934,2731,2165,2170,1548,2688,3024,2767,2402,2573])]
private def n7_1 : LNR := [(92807,[2307,2124,1813,2547,2244,2495,1981,2608,2068,2646,1970,2297,1715,2060,2259,1820,2768,2208,2198,2425,3000,2568,2443,2036,2645,2862,2493,2511,2278,2482,1869,2115,2220,2089,2368,2291,2699,2785,2151,2349]),(86501,[2737,3408,2340,1874,2725,3277,1731,1572,2748,3199,2102,2062,293,1305,1965,2780,1815,3022,2574,2843,1597,1973,2769,2125,2673,1817,2884,1060,1243,2001,2845,3146,1566,2176,2123,2159,1758,1747,1588,879]),(83256,[1948,3079,924,2055,1931,3021,3107,2612,2720,648,825,2212,2628,1787,1612,3336,2798,2403,1916,2655,1513,1975,1080,1750,890,2229,1468,2148,2498,1995,810,2348,873,1642,2690,2262,2457,2436,2687,3288]),(90412,[2104,3362,2539,2328,2057,2080,1983,2077,3090,3453,2186,1695,3346,2342,1792,1727,2106,2605,2241,3331,2068,2135,508,2161,2304,1644,2624,1549,2866,2293,1673,1217,3225,3345,1063,2285,2545,2487,999,2977]),(95664,[1320,2227,2634,2828,3262,2189,2473,1929,3101,1270,2738,3459,2405,3732,2909,2486,2972,2038,503,2193,1934,1945,2773,1450,3509,1704,3360,1464,2295,3185,2207,1858,2606,2185,3323,2672,1254,2352,2784,2136]),(84896,[1990,1483,2454,2048,2539,886,2055,2734,1861,3410,1408,2908,3106,1082,2409,1453,2187,2111,2926,1337,567,2286,2304,1492,1499,2191,3413,2188,2941,2320,3001,2011,1950,1183,3279,1723,1718,2376,1570,2497]),(88350,[2920,1519,3314,1825,1983,2774,1709,2086,2447,1180,2605,2968,2191,1608,3069,1124,1348,1523,2746,2979,2026,2463,2752,2151,1467,2826,1423,1510,2377,2777,1180,2052,2770,3887,1949,1385,1041,3232,2954,2210]),(91013,[2672,1742,3346,2886,1047,1757,1398,2051,2204,1511,1369,3024,2399,3224,1751,2757,2072,1559,3508,2958,3789,1404,1864,3087,2199,2219,2418,999,1607,2374,4006,2407,1534,1402,1994,2750,2256,2368,1991,3110]),(87084,[3371,2988,2021,2019,1631,637,2264,2155,1550,1740,3101,1689,2884,1286,3148,2439,4065,2295,2387,1944,2749,1459,2117,2564,2784,1280,1346,2738,2123,1972,1903,2612,1863,1993,2436,2203,1463,2687,1963,1215]),(88888,[1202,2317,3069,2017,2302,1082,2949,1750,2764,2059,1977,1673,1896,1200,1115,1386,2255,3063,1663,1729,2430,2378,3308,4186,2004,1814,2106,3098,2472,2867,1941,1847,2257,2078,1526,2335,3364,1244,3512,2653]),(92473,[3011,1651,2933,2704,1829,2058,1717,2946,1958,1569,3171,3800,2396,2901,876,2863,1484,1769,3070,2472,3428,1984,2510,2323,2204,1750,2021,1131,2127,1775,3279,2526,1724,1100,1184,3395,3207,2387,2560,2680]),(89610,[2233,1575,2770,2024,2370,2727,2714,1654,1451,1976,2261,2731,2047,2505,2480,1821,1823,2128,3263,3565,1933,2396,3510,2644,1006,2767,1622,2509,2877,2181,1334,2175,3009,2551,1159,1222,540,3293,3045,1719]),(89770,[3189,373,2307,1670,1710,2677,1991,2081,3130,2623,1770,1630,2417,3339,3346,1731,2364,2581,2187,1905,1646,2698,1347,1704,2125,2793,1369,3332,1998,2085,1967,3531,2883,1861,1874,3560,2635,496,2788,2057])]
private def n7_2 : LNR := [(92085,[2009,2219,2289,2838,2665,2537,2248,2591,1980,2558,2221,2548,2375,1749,2473,2250,2962,2154,2292,2228,2173,2747,2000,2558,2867,2740,1732,2128,1915,2199,1632,2242,2014,2165,2330,2244,2441,2297,2109,2366]),(85297,[2054,1451,1815,2218,1962,777,2025,2295,2204,2892,1101,3289,2779,1427,2599,630,2111,2208,3163,1336,707,2465,2427,969,2086,2089,3193,2186,3196,2487,2760,1407,1940,2206,2970,2389,2840,2770,1952,1922]),(83836,[2618,3118,525,2559,1800,2905,3186,1486,2286,516,1965,1875,2609,2540,1830,2125,2745,2406,883,2824,1127,2534,1639,1947,508,2782,1477,1568,2455,2645,2356,2253,1606,1517,2755,2789,2339,2325,1750,2663]),(87917,[2633,2735,2086,2589,2332,741,1402,2323,2859,3192,2994,1282,3034,2675,1033,2329,2562,2061,2053,2964,1931,1352,1185,2193,2037,2801,3192,1466,2050,2030,1550,1502,3388,3458,1055,2007,2433,2147,896,3365]),(85684,[1081,3713,2506,1591,1648,2978,843,2745,838,2157,2942,2408,3184,2737,2573,1902,1640,1773,1853,1758,2504,2204,2361,1422,2071,2647,2093,3078,2154,2142,2790,1278,1602,2954,2332,1349,3130,616,2931,1156]),(98601,[3138,1403,2551,2015,2059,3069,3028,3224,3041,2823,1432,1640,2307,3407,3167,1492,3480,2859,2605,2068,2224,2507,1797,2099,1544,2599,1931,2371,2202,2728,3361,3380,4084,2405,1782,2474,2873,585,2844,2003]),(83687,[2697,1128,3298,1412,2279,3129,2583,1184,2048,1807,2728,3005,2091,2034,2571,1276,2489,1783,2992,2987,2267,1936,2857,1517,961,1948,1236,2338,1997,1707,1016,2255,2173,3366,1404,1411,302,2744,2206,2525]),(91049,[3151,1580,2676,3361,1833,2177,1221,2729,2584,1233,2277,3716,2947,2529,1212,2880,1574,2076,3000,2273,3628,2010,1920,3287,2177,1621,1943,1467,2387,2027,3269,1788,1810,974,1148,2488,2515,2296,2742,2523]),(89145,[3111,3536,2050,2356,1240,875,1893,2243,1861,2141,2762,1393,1642,1534,3539,2890,2713,1544,2095,2931,2817,1761,2468,1882,2941,1248,1051,3303,3325,1391,2101,2145,3381,1009,2543,2104,2216,3094,2265,1751]),(94834,[2997,3572,2945,2520,1771,836,2780,2898,1688,1169,2396,658,2279,2344,3291,3827,2725,2521,3349,1967,1796,2019,3200,2102,2978,1871,1874,3192,2972,2673,2034,2577,2250,1974,1656,2299,1688,3650,1939,1557]),(90282,[3124,1481,2900,2171,1743,2199,818,2121,2585,1411,1107,3551,3336,3072,2200,2833,887,1753,2944,2947,3339,2160,1721,3051,2662,2359,2306,1985,1530,1846,2706,2577,1242,857,1935,3338,2483,2356,2297,2349]),(88846,[2353,1282,2971,1043,2677,2567,2228,1886,1829,1057,2977,2712,1849,1489,2572,1079,1943,1902,3241,3081,3147,2105,2992,2231,1199,2843,2415,2220,2672,2101,649,2775,2550,3142,1875,1661,1686,3316,2627,1902])]
private def n7_3 : LNR := [(88915,[2214,2017,2326,2855,2219,2485,2171,2180,2264,2906,2339,2192,1939,2620,2683,2039,2275,2083,2459,2031,2326,2620,2280,2653,2423,1850,1564,2045,2185,1943,1676,1994,1650,2287,2457,2023,2043,2233,1783,2583]),(93224,[3746,3249,2268,2790,2951,2983,2643,1953,3138,2856,2533,2388,1738,802,1922,2865,1647,3114,2383,2505,1428,1797,3726,2332,2573,2180,2750,1044,2183,1647,2694,2216,1624,3024,2483,2813,1934,1002,2561,739]),(91010,[1979,1687,1342,2802,1835,2814,3264,2143,1260,1947,2466,2280,1766,1514,1474,2724,551,1924,2469,1608,2834,1689,1663,2606,2556,2008,2512,3676,1810,2348,3056,2874,3620,2971,3957,2320,2127,2170,1195,3169]),(86275,[3281,2916,1469,1793,3025,3158,1618,2024,3441,2848,1745,1275,955,1559,1267,2280,1926,2303,2948,3000,1844,2338,2986,2222,2309,1445,3183,1298,1578,2204,3062,2366,1576,2156,2435,2395,1527,1490,2266,764]),(83646,[1680,2689,2028,1308,1508,2947,0,1909,1054,2108,2197,2592,3562,3724,2274,1960,1480,1872,2097,1892,2570,2116,2673,2002,2439,2959,2152,3206,2057,2228,1647,2280,1649,1748,2139,2636,2689,603,2316,656]),(88094,[1326,2590,1720,1414,3135,1032,2187,2338,2516,3974,1731,2610,3180,1264,2443,1063,2076,1961,3541,940,1355,1886,2225,1617,1930,2659,2207,2114,3069,2533,3110,1929,2557,1157,2555,2648,1417,2924,2329,2832]),(84425,[1959,2667,1116,2451,2677,2193,3071,1341,2837,661,2686,2020,2462,2001,1883,2875,2069,3067,1694,2610,1174,2668,1281,1033,1279,2965,1117,2475,1900,2282,1831,2060,982,1506,2345,2949,2206,1900,2383,3749]),(90900,[2841,2280,2605,2010,2092,1910,2451,2947,1956,3132,3635,1342,3612,2654,385,2613,2082,2219,1686,3022,1651,2063,1238,2289,2598,2176,2637,1012,3386,2153,1498,1988,2703,3192,860,2650,2865,2772,1122,2573]),(88401,[590,1672,3394,1700,2196,1047,2562,1776,2029,2674,1101,1322,1738,1603,1113,1791,2274,3346,827,2390,2458,2706,3597,3833,2081,1691,1705,2786,2047,2634,2274,2673,2113,2425,1922,2522,3274,2295,3479,2741]),(97131,[3253,1031,2754,2431,2057,2797,3485,2799,2800,2889,1522,1416,1941,3614,3809,2376,3267,2397,2364,1447,2269,2014,1395,1552,1696,2679,1810,2463,2110,2563,3171,3287,3480,2515,1648,2829,2681,1190,3386,1944]),(84367,[2164,1449,2633,1869,2336,2871,1824,1755,2306,726,2438,2514,2369,1856,3176,945,1222,1310,2574,3011,2203,2102,2659,2515,1277,2904,2040,1558,1862,2032,1647,1974,3268,3387,992,1121,1115,3332,3068,1963])]
private def n7_4 : LNR := [(92911,[2334,1948,2140,3110,2181,2553,2206,2887,2376,2674,2386,2026,2426,1973,2438,2343,2345,2360,1823,2291,3050,2468,2593,2401,2069,2623,2455,2567,2257,2301,1836,1981,2169,1793,2461,2009,2289,2500,1997,2272]),(89295,[3334,3126,1559,2431,2095,3119,1645,1159,2486,3439,1875,1723,867,989,1755,2925,1590,2326,2705,2563,2249,2551,3345,2095,2834,2144,2940,1326,2787,2302,2379,2508,1472,2671,2028,2695,815,1452,3202,1789]),(87492,[2066,1454,1648,2702,2559,3113,2960,2001,1108,1729,2875,2034,2292,2021,1463,1808,1182,2622,2768,1338,2313,1258,1416,3088,3178,1601,2072,3215,1196,2284,2284,2409,3164,2808,3519,2851,1144,1694,1548,2707]),(96346,[1205,2457,2633,1988,3229,1965,2509,1903,3942,2176,2832,3045,2653,3930,2055,3187,2717,1545,1564,1691,2589,2065,2722,2133,2649,1240,2500,2131,3327,2967,2419,2303,2301,2294,3340,1743,962,2419,2710,2306]),(85006,[1299,2966,2458,1337,2081,2386,1156,2349,1071,1635,3065,1376,3244,3241,2607,1969,1683,2735,2183,1752,2622,2574,2510,1755,2482,2920,1901,2376,2623,2014,2768,1001,1035,2650,2591,1500,2800,671,2290,1330]),(85329,[1605,869,2183,2130,2561,795,2346,2525,1721,3118,2377,2719,2712,1333,2036,1448,1666,1833,3302,1380,510,2377,2649,1048,2178,2626,3236,2213,3289,2303,2473,1982,1894,1250,2733,2912,2309,2531,1877,2280]),(88609,[2521,3430,1262,2571,2233,2466,2728,2835,1981,78,1321,1359,2394,2583,1734,3332,2258,2777,2507,2484,908,2358,2299,1969,777,2532,1888,2562,2521,3435,1453,3201,1437,1840,2188,2665,2354,2610,1741,3017]),(88888,[3319,3368,2205,1662,1320,808,2509,2368,2004,1908,2980,1616,1451,2160,3171,2344,2987,1714,2462,2707,2232,1739,2404,2154,3526,1276,1183,3146,2182,1540,2018,2344,2900,1233,2612,1881,2829,3265,2018,1343]),(86080,[1152,2341,2914,1702,3104,1278,3137,1206,2219,2615,1125,1360,2164,1502,1705,1427,1939,2383,1322,1669,2922,1882,3269,3246,2088,1709,1565,2622,1316,2750,2292,2638,1793,2121,1401,2415,3620,2615,3027,2525]),(95393,[2554,881,2794,2541,2456,2418,3012,3361,2857,2733,1887,2160,1427,2827,2933,1958,2922,2844,1938,2227,2217,3204,886,1203,2314,2731,1017,2580,2676,2238,2886,3667,2884,3269,1682,2587,2632,886,3227,1877])]
private def n7_5 : LNR := [(88526,[2560,2336,2240,2184,2233,2997,2087,2940,2376,2420,2397,1934,2487,1967,2173,1446,2582,2315,2047,1849,2627,1922,2328,2191,2352,1940,2148,2224,2052,2364,2040,2074,1889,1542,2362,2089,2097,2237,1904,2574]),(97025,[2295,1981,1082,2322,2575,2540,3505,1902,1328,2018,3340,2805,2481,2219,2012,2377,1689,3237,3641,1833,2073,1721,1989,4198,2753,1973,1913,3965,1921,2289,2843,1868,3100,2723,3497,2559,1940,2128,1668,2722]),(84864,[2292,2222,2515,1716,1715,1313,2343,1919,2481,2921,2935,1215,2873,2541,2478,2550,1864,2507,2073,3152,1966,2305,544,2107,2350,1966,3149,1153,2670,2135,1423,787,2216,2979,1322,2736,2131,1626,560,3114]),(99936,[1295,1848,2611,1786,3211,2410,2427,2665,2918,1842,3504,3353,2924,3639,2331,3680,2859,2236,1212,1959,2323,2558,3622,1381,3381,1092,2970,2108,2985,2447,2119,2241,2718,1983,2262,3302,1937,2673,2680,2444]),(92006,[1575,3689,3183,1528,2105,2736,1496,2866,521,1398,2062,1066,2640,3516,2367,2879,1710,2481,2853,1544,2285,2303,3100,1855,2611,3222,2293,3690,3006,2616,2925,1729,1577,2648,1449,1789,2934,1775,2306,1678]),(87544,[1808,1405,2343,1652,1855,1462,1624,2183,2512,3247,1880,3001,1864,2332,2258,1659,2050,2831,3733,1250,909,2449,1751,1773,1389,2373,3589,2360,3198,2322,1797,1942,1715,1485,3629,1505,3043,3172,2531,1663]),(90777,[2939,1672,2597,3067,1961,1849,1392,2461,2849,1476,1210,3298,3105,2555,2218,2925,1058,1313,2855,2613,3744,1940,1594,3398,2239,2087,2297,1487,1439,1678,3575,2092,2108,987,1310,2580,2850,2892,2845,2222]),(86215,[2956,2733,1932,2326,1971,207,2421,2451,2399,1069,2877,1565,2111,1484,2469,2304,2885,1631,2540,2949,2677,2529,1919,1793,3566,1769,1102,2419,2265,2489,1900,2767,2463,1637,3104,1347,2395,2661,2015,118]),(87339,[807,2521,3200,2056,2319,1333,2529,2056,1746,2836,1287,1221,1111,1988,1278,1585,2270,3109,920,2023,2739,3163,3288,3690,1381,1594,1629,1761,1270,2666,2075,2621,2756,2422,2198,2942,2904,2867,2833,2345])]
private def n7_6 : LNR := [(91029,[2605,1963,2275,2687,1952,2535,2126,2316,2713,2644,2577,2093,1862,2365,2241,1988,1993,1855,2101,1778,2534,2702,2716,2200,2251,2661,2015,2566,2163,2574,1932,2096,1941,2200,2351,2111,2697,2633,1570,2447]),(86561,[1876,1689,2958,2519,2127,1236,2175,3142,961,1990,965,1631,2542,1982,2265,2074,2411,2672,3393,866,356,2316,2722,1379,1984,2030,3570,2512,3214,2561,2753,2361,1712,1719,2346,2051,2147,3311,1756,2287]),(85208,[3020,2544,835,1683,2287,2591,2007,1537,3078,1055,711,2740,3269,2688,1945,2848,1804,2554,1594,2601,1055,2493,1541,2053,1582,3143,1590,3285,2143,2120,525,3114,1725,978,2318,2938,2503,1633,2511,2567]),(86822,[1715,3081,1902,2260,2117,1118,2051,1826,3200,3308,2704,1634,2759,3021,1183,2427,2198,2010,2535,2248,1815,2169,629,2571,2423,2496,2509,1348,2893,1115,1718,2449,3264,2865,1013,1362,2584,2262,1359,2681]),(90814,[909,1975,1659,1815,2463,2180,3147,1544,2707,1614,2806,2680,1868,3625,3640,2759,2243,1809,906,1561,2443,3053,2530,1639,2884,1460,3584,1133,2345,2455,2374,1633,2183,2096,2299,3263,1553,2733,2695,2549]),(100197,[3263,1740,2545,2207,2283,2692,2968,3212,2539,2864,1344,2003,1992,3424,3849,1587,3431,3185,2561,2209,2624,2933,1426,1743,1781,2450,1682,1962,2235,2470,2911,3274,3453,2784,2336,2928,3060,1095,2918,2234]),(85857,[2045,1409,3324,1139,2365,2803,2641,1274,2207,1613,2751,2827,1885,1724,2820,1533,2447,1902,3291,3138,2677,2211,2650,1880,442,2703,1996,2173,1932,1196,1353,2131,2602,2933,1425,1477,1141,3121,2501,2175]),(93162,[2820,2001,3442,3135,1154,2124,1565,2620,2504,1587,1853,3417,2220,2657,1571,3095,2128,1960,3266,2607,3389,920,1835,2352,2763,2616,1810,1261,1643,2096,3825,1892,1316,1465,1683,2967,2239,2846,3173,3345])]
private def n7_7 : LNR := [(90986,[2398,2200,2326,2350,2496,2430,2261,2704,2513,2563,2700,1724,2166,1952,2238,1721,2326,2157,1770,1928,2885,2119,2111,2449,2019,2945,2652,2568,2140,2052,2042,2452,1688,1884,2415,2368,2021,2631,2230,2392]),(88196,[2986,2568,1918,2215,2312,3149,2081,1134,3485,3096,2609,1454,663,1492,2198,3177,1676,2665,3015,2132,964,2216,2792,2421,3177,2371,2796,1271,1649,2037,3106,1846,1325,2136,1597,1959,2120,2004,3200,1184]),(87809,[2460,1339,1455,2457,2953,3074,3480,1738,1177,1789,2196,1585,2232,2406,1732,2135,828,1591,2843,1938,2271,1797,1029,2813,3292,1343,2328,3038,833,1971,2632,2113,3027,2673,3847,1922,2747,2509,1868,2348]),(94640,[1252,1463,682,2643,3095,2490,3351,2151,1144,2040,2796,1934,2505,2103,2157,2418,1491,2698,3795,2401,2906,1395,1838,2961,3072,2282,2033,2972,1619,2309,2619,2145,2973,3294,3938,2257,2578,2434,2043,2363]),(86187,[1202,3936,2562,1632,1892,2635,999,2314,840,2388,2436,2576,2904,2909,2699,2001,1647,2264,1981,1325,2536,2803,2234,2126,2413,3187,1682,3180,2164,1874,2693,1330,1815,2535,2038,1210,2460,650,2594,1521]),(82816,[2041,1364,1701,2779,1976,1002,1921,2586,1505,3036,816,2722,2457,1490,2167,789,2467,1888,3044,709,820,2423,2534,883,2093,2246,3056,1694,3209,1807,2640,1464,2186,2034,2955,2469,2440,3044,2207,2152]),(82474,[2209,3579,676,2381,2345,3102,3142,2194,2595,756,1677,2867,2556,1623,862,3015,2369,2769,1819,2164,1466,2402,1620,1012,548,2304,1165,1976,1966,2176,1110,2703,1338,1438,2218,2167,2558,2060,2420,3127])]
private def n7_8 : LNR := [(90399,[2464,1996,2178,2819,2636,2545,2271,2529,1972,2569,2377,1925,2560,2205,3044,2154,2354,2411,1826,2257,2401,2255,2008,2628,1712,1976,2627,2031,1862,1899,2008,2040,2012,1751,2511,2111,2387,2742,2237,2109]),(90148,[2868,2585,1420,1746,3188,3022,2248,1661,2682,2787,2224,1990,1485,513,1932,4071,2111,1921,2885,2593,1752,2926,2858,2615,2233,2138,3115,1223,1996,2131,2648,1962,1914,2989,1906,3383,2109,1359,2481,478]),(92314,[2292,1950,1612,2517,2734,3092,2766,2028,1006,1529,2721,2446,1065,2283,1335,1971,1353,3345,2680,1289,2634,1510,1456,2909,3035,2432,2191,3217,1537,1974,3087,2532,3752,2836,4167,2488,2047,2418,1248,2830]),(94114,[994,2352,2424,2234,2994,2259,2853,2572,3009,1727,2093,3439,1878,3494,2216,2589,2842,1895,838,2074,2581,2025,1991,1432,3774,1299,3617,1751,2514,3082,2090,1937,2234,2546,2640,2085,1090,2740,3688,2222]),(85940,[782,3878,2749,2300,1577,2961,924,2183,458,2181,2970,2392,2672,3233,2777,1816,1905,1678,2084,1546,2472,2463,2050,1464,1932,2743,2420,3316,1774,2438,2561,1712,1725,2744,1613,1930,3103,842,2490,1082]),(86914,[2080,1662,2327,2155,2252,587,2224,2712,2409,3139,1208,3250,3115,1212,1970,1235,1857,1967,3349,868,756,3253,2559,1485,1895,2823,3063,2074,2735,1908,2841,1701,2198,2009,3326,1978,1995,2496,1835,2406])]
private def n7_9 : LNR := [(94339,[2570,2375,2068,2483,2240,2506,2330,2586,2151,2755,2396,2471,1860,2301,2480,2159,2527,1987,2033,2226,2629,3327,2309,2551,2236,2528,2352,2595,2227,2450,1904,2177,2040,2159,2235,2329,2547,2856,1763,2621]),(89913,[3422,2644,2482,1995,2532,3197,2461,1596,2759,3123,2278,1912,1055,1119,1787,3424,2063,2904,2061,2797,1599,2614,3520,2115,1964,2369,3101,1386,1162,1272,3359,2649,1858,2419,2336,2086,1963,1877,2075,578]),(87889,[2188,3183,2128,2159,1887,1750,1689,2700,3116,3164,2339,1509,3132,2674,1503,2024,2031,3193,2083,2861,2268,1441,826,1986,2640,2702,3268,1192,1843,1913,1035,1561,3387,3274,1176,2085,2639,2148,744,2448]),(94214,[705,2423,2276,2002,2888,2488,2258,2759,3231,1595,2697,3529,1947,3769,2946,3010,3043,1882,1043,1593,1715,1704,3109,2041,3052,1636,2594,1572,2063,1989,2310,1756,2713,2528,2963,2466,1738,3196,2810,2175]),(86612,[1268,3535,2499,2204,2268,2160,1141,1690,449,2577,2294,1890,3027,3238,2552,2418,1628,1484,1641,2007,3295,2469,2929,1251,2228,3263,1732,2860,2317,1809,3043,1491,1475,3000,2317,1682,2391,699,2267,2124])]
private def n7_10 : LNR := [(88450,[2428,2137,1818,2194,2307,2329,2089,2654,2423,2750,2449,2101,2195,2154,2116,1900,2261,1518,2063,1871,2415,2387,2276,2073,2463,2355,2252,2651,1289,2513,2197,2563,1861,1877,1899,1892,2321,2538,2176,2695]),(82285,[1824,3145,832,2362,2251,3109,2477,1815,2374,795,1028,2010,2866,2073,1206,3074,2869,2046,1609,2865,967,2698,1544,1694,1242,2915,693,1955,2317,1933,1502,2423,1551,1087,3007,2750,1922,2043,2358,3054]),(85714,[2452,2559,2336,1952,1691,1054,2617,2341,2492,3542,2347,1943,3067,2708,1454,2529,1995,2489,1702,2669,1847,2025,1075,2484,2599,2285,2838,902,2191,999,1165,1569,3030,3562,1121,1749,2492,1468,1026,3348]),(95902,[753,2023,2431,1597,2259,2622,3109,2677,3767,1779,2652,3179,2551,3214,3134,3314,2861,1824,478,1466,2316,1847,3168,1760,3182,1629,3009,2128,3178,2632,2582,2354,1990,2742,2800,2510,800,2953,2167,2465])]
private def n7_11 : LNR := [(90036,[2431,1916,2160,2693,2293,2402,2312,2284,2413,1948,2881,2208,1928,1817,2595,2027,2491,2476,1498,2267,2612,2284,2217,2303,1861,2872,2492,2334,2356,2748,2363,2039,1842,1914,2134,1850,2457,2415,1775,2128]),(90459,[3502,2862,1784,2209,3277,2630,753,1421,2227,2949,2398,1997,959,1129,1809,3459,2711,2030,2206,2610,1100,2581,2805,2606,2660,2362,2995,1862,1778,1926,2969,2774,1596,3333,2126,2859,1624,1462,2361,1758]),(89794,[1971,1154,1265,2768,1870,3125,3248,1696,769,2129,2432,1971,1859,2652,1305,2355,1682,2261,3166,2330,2839,1420,1595,3085,2371,1492,3401,3081,2368,2233,2937,2850,3232,2492,3695,1571,1613,1653,1302,2556])]
private def n7_12 : LNR := [(93789,[2513,2102,2375,2294,1813,2624,2202,2571,2372,2494,2548,2588,1909,1970,2357,2204,2659,2310,2017,2197,2417,2661,2650,2613,2385,2657,2666,2540,2355,2627,2069,2371,2270,1744,2327,1620,2788,2351,1803,2756]),(89431,[3315,2876,900,1912,2367,3352,1266,1915,2949,3226,2006,1519,1211,725,2771,3292,2379,2318,2280,2732,1606,1655,3150,2572,2292,1431,3104,2020,1906,1814,3027,1921,1708,2903,2072,2522,1849,1837,3138,1593])]
private def n7_13 : LNR := [(92535,[2131,2223,2529,2628,2584,2814,2248,2127,2174,2567,2363,2895,2511,1873,2798,2021,2529,2187,2040,2578,2092,2376,2083,2843,2538,2113,2084,2452,2230,2619,2106,2046,2016,1743,2247,1845,2913,2208,1933,2228])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 40 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2244 201421440 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2244 201421440 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2244 201421440 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [241135,237438,237431,241399,245237,245613,245493,245500]
private def leafWits_10 : List Nat := [61440,209633,962,61443,279841,128036,112035,219234,325637,255334,242884,429127,407367]
private def leafWits_11 : List Nat := [41280,417633,21122,41283,155681,336036,404035,115234,429637,359334,31527,202564,304967,132838,356132,132839,42086]
private def leafWits_12 : List Nat := [148132,236838,236839,62246]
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
     gridClassifyH1 G == 2 && 1403 <= gridSumSq G && gridSumSq G <= 1406 then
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2572 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 2293 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2507 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 3072 3855 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 768 922 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 768 953 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 2522 32 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2244 40 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
    (hlo : 1403 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1406)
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
      1403 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1406 →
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
  have hφ_lo : 1403 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1406 := by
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
    (hlo : 1403 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1406)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 2) &&
      1403 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1406) = true := by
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
    (hlof : 1403 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1406)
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
    (hlof : 1403 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1406)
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
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hMax2 hNd2 hSsqLo hSsqHi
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
  have hssq_lo : 1403 ≤ gridSumSq (gridOfSet S0) := by
    rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) ≤ 1406 := by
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
end Support14H1L2S2Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  Support14H1L2S2Proof.solution_aux
