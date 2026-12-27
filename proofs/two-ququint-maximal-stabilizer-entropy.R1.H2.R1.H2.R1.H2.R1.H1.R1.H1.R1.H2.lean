import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
namespace Support14H1L1S2Proof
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
private lemma extraG_nonneg (g : F2 → ℂ) : 0 ≤ extraG g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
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
private def get3H (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD k []
private def get3G (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD (k - j) []
private def spSortedFrom (lo : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (k, _) :: rest => decide (lo ≤ k) && spSortedFrom (k + 1) rest
private lemma evalSp_eq_zero_of_lt {lo k : Nat} {xs : List (Nat × Int)}
    (hs : spSortedFrom lo xs = true) (hk : k < lo) : evalSp xs k = 0 := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih =>
    simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [evalSp_cons, if_neg (by omega), zero_add]
    exact ih hs.2 (by omega)
private def dotSpFuel : Nat → List (Nat × Int) → List (Nat × Int) → Int → Int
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
    (lo K : Nat) (hn : xs.length + ys.length ≤ n)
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
        · subst hij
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
        · have hbeq : (i == j) = false := beq_false_of_ne hij
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < j
          · simp only [hlt, ↓reduceIte]
            have hys' : spSortedFrom (i + 1) ((j, b) :: ys) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hys.2⟩
            rw [ih xs ((j, b) :: ys) acc (i + 1) (by simp only [List.length_cons]; omega) hxs.2 hys'
              (fun r hr => hxK r (List.mem_cons_of_mem _ hr)) hyK]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (i, a) xs r]
            by_cases hri : i = r
            · subst hri; rw [evalSp_eq_zero_of_lt hys' (Nat.lt_succ_self i)]; ring
            · dsimp only; rw [if_neg hri, zero_add]
          · simp only [hlt, ↓reduceIte]
            have hgt : j < i := by omega
            have hxs' : spSortedFrom (j + 1) ((i, a) :: xs) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hxs.2⟩
            rw [ih ((i, a) :: xs) ys acc (j + 1) (by simp only [List.length_cons]; omega) hxs' hys.2 hxK
              (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (j, b) ys r]
            by_cases hrj : j = r
            · subst hrj; rw [evalSp_eq_zero_of_lt hxs' (Nat.lt_succ_self j)]; ring
            · dsimp only; rw [if_neg hrj, zero_add]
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
    l.getD k d = d ∨ l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => left; rfl
  | some x => right; exact List.mem_of_getElem? h
private lemma sp4Sorted_get (L : List (List (List (List (Nat × Int))))) (hs : sp4Sorted L = true)
    (a b c : Nat) : spSortedFrom 0 (((L.getD a []).getD b []).getD c []) = true := by
  rcases getD_mem_or_eq L a [] with ha | ha
  · rw [ha]; rfl
  · rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    · rw [hb]; rfl
    · rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      · rw [hc]; rfl
      · unfold sp4Sorted at hs
        exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hs _ ha) _ hb) _ hc
private lemma maxKeySp4_spec (L : List (List (List (List (Nat × Int))))) (a b c : Nat) :
    ∀ p ∈ (((L.getD a []).getD b []).getD c []), p.1 < maxKeySp4 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init ≤ l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hr := ih (max init (x.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      · exact hr.2 p hm
  have h2 : ∀ (l : List (List (Nat × Int))) (init : Nat),
      init ≤ l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ d ∈ l, ∀ p ∈ d, p.1 < l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h1 x init; have hxs := ih (x.foldl (fun a3 q => max a3 (q.1 + 1)) init)
      refine ⟨le_trans hx.1 hxs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      · exact Nat.lt_of_lt_of_le (hx.2 p hp) hxs.1
      · exact hxs.2 d hm p hp
  have h3 : ∀ (l : List (List (List (Nat × Int)))) (init : Nat),
      init ≤ l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ c ∈ l, ∀ d ∈ c, ∀ p ∈ d, p.1 < l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h2 x init
      have hxs := ih (x.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init)
      refine ⟨le_trans hx.1 hxs.1, fun c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hm
      · exact Nat.lt_of_lt_of_le (hx.2 d hd p hp) hxs.1
      · exact hxs.2 c hm d hd p hp
  have h4 : ∀ (l : List (List (List (List (Nat × Int))))) (init : Nat),
      init ≤ l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init ∧
      ∀ b ∈ l, ∀ c ∈ b, ∀ d ∈ c, ∀ p ∈ d,
        p.1 < l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h3 x init
      have hxs := ih (x.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init)
      refine ⟨le_trans hx.1 hxs.1, fun b hb c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hm
      · exact Nat.lt_of_lt_of_le (hx.2 c hc d hd p hp) hxs.1
      · exact hxs.2 b hm c hc d hd p hp
  rcases getD_mem_or_eq L a [] with ha | ha
  · rw [ha]; intro p hp; simp at hp
  · rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    · rw [hb]; intro p hp; simp at hp
    · rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      · rw [hc]; intro p hp; simp at hp
      · exact (h4 L 0).2 _ ha _ hb _ hc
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
private def sumRangeInt : Nat → Nat → (Nat → Int) → Int → Int
  | 0, _, _, acc => acc
  | k + 1, i, f, acc => sumRangeInt k (i + 1) f (acc + f i)
private def allRangeBool : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (i + 1) f
private lemma sumRangeInt_eq (k i : Nat) (f : Nat → Int) (acc : Int) :
    sumRangeInt k i f acc = acc + ∑ d ∈ Finset.range k, f (i + d) := by
  induction k generalizing i acc with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt, ih (i + 1) (acc + f i), Finset.sum_range_succ']
    have hshift : ∀ d, i + 1 + d = i + (d + 1) := fun d => by omega
    simp_rw [hshift]; simp only [add_zero]; ring
private lemma allRangeBool_iff (k i : Nat) (f : Nat → Bool) :
    allRangeBool k i f = true ↔ ∀ x, i ≤ x → x < i + k → f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Bool.and_eq_true, ih (i + 1)]
    constructor
    · rintro ⟨h0, hr⟩ x hge hlt
      by_cases hx : x = i
      · subst hx; exact h0
      · exact hr x (by omega) (by omega)
    · intro h; exact ⟨h i (le_refl _) (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩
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
  have hd : ∀ a b, a < pts.length → b < pts.length →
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
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2
private def sort3 (s a b : Nat) : Nat × Nat × Nat :=
  if s ≤ a then (s, a, b)
  else if s ≤ b then (a, s, b)
  else (a, b, s)
private lemma mem_triplesSet_iff (m : Nat) (t : Nat × Nat × Nat) :
    t ∈ triplesSet m ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < m := by
  unfold triplesSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma sum_triplesSet_eq {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat → Nat → Nat → M) :
    ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ d1 ∈ Finset.range (m - q0), ∑ d2 ∈ Finset.range (m - (q0 + d1)),
        F q0 (q0 + d1) (q0 + d1 + d2) := by
  have h1 : ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ q1 ∈ Finset.range m, ∑ q2 ∈ Finset.range m,
        if q0 ≤ q1 ∧ q1 ≤ q2 then F q0 q1 q2 else 0 := by
    unfold triplesSet
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q0 _ => by rw [Finset.sum_product]
  rw [h1]
  refine Finset.sum_congr rfl fun q0 hq0 => ?_
  have hq0m : q0 < m := Finset.mem_range.mp hq0
  have hinner : ∀ q1 ∈ Finset.range m,
      (∑ q2 ∈ Finset.range m, if q0 ≤ q1 ∧ q1 ≤ q2 then F q0 q1 q2 else 0) =
      if q0 ≤ q1 then ∑ d2 ∈ Finset.range (m - q1), F q0 q1 (q1 + d2) else 0 := by
    intro q1 hq1
    have hq1m : q1 < m := Finset.mem_range.mp hq1
    by_cases h01 : q0 ≤ q1
    · simp only [h01, true_and, ↓reduceIte]
      have hfil : (∑ q2 ∈ Finset.range m, if q1 ≤ q2 then F q0 q1 q2 else 0) =
          ∑ q2 ∈ (Finset.range m).filter (fun q2 => q1 ≤ q2), F q0 q1 q2 := (Finset.sum_filter _ _).symm
      rw [hfil]
      refine Finset.sum_bij (fun q2 _ => q2 - q1) (fun q2 hq2 => ?_) (fun a ha b hb h => ?_)
        (fun d hd => ⟨q1 + d, ?_, by omega⟩) (fun q2 hq2 => ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hq2 ⊢; omega
      · simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hq2; congr 1; omega
    · simp only [h01, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_bij (fun q1 _ => q1 - q0) (fun q1 hq1 => ?_) (fun a ha b hb h => ?_)
    (fun d hd => ⟨q0 + d, ?_, by omega⟩) (fun q1 hq1 => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hq1 ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
  · simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hq1
    have hqeq : q0 + (q1 - q0) = q1 := by omega
    rw [hqeq]
private lemma sum_s_pair_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (G : Nat → Nat → Nat → M) :
    (∑ s ∈ Finset.range m, ∑ p ∈ (pairsList m).toFinset, G s p.1 p.2) =
    ∑ t ∈ triplesSet m,
      (G t.1 t.2.1 t.2.2 +
       (if t.2.1 ≠ t.1 then G t.2.1 t.1 t.2.2 else 0) +
       (if t.2.2 ≠ t.2.1 then G t.2.2 t.1 t.2.1 else 0)) := by
  have hPset : (pairsList m).toFinset = (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 ≤ p.2 := by
    ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  rw [hPset]
  let P := (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 ≤ p.2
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
      (s = p0 ∧ a = p1 ∧ b = p2) ∨ (s = p1 ∧ a = p0 ∧ b = p2) ∨ (s = p2 ∧ a = p0 ∧ b = p1) := by
    intro s a b
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    · rintro ⟨⟨hs, ⟨ha, hb⟩, hab⟩, hsort⟩
      unfold sort3 at hsort
      split_ifs at hsort with h1 h2
      · rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      · rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · refine ⟨⟨by omega, ⟨by omega, by omega⟩, h12⟩, ?_⟩; unfold sort3; simp [h01]
      · refine ⟨⟨by omega, ⟨by omega, by omega⟩, by omega⟩, ?_⟩; unfold sort3
        by_cases heq : s = a
        · rw [heq]; simp
        · have hlt : ¬(s ≤ a) := by omega
          simp [hlt, h12]
      · refine ⟨⟨by omega, ⟨by omega, by omega⟩, h01⟩, ?_⟩; unfold sort3
        by_cases h1 : s ≤ a
        · have e1 : a = b := by omega
          have e2 : b = s := by omega
          rw [e1, e2]; simp
        · by_cases h2 : s ≤ b
          · have e2 : b = s := by omega
            rw [e2]; simp [h1]
          · simp [h1, h2]
  by_cases e01 : p1 = p0 <;> by_cases e12 : p2 = p1
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) = {(p0, (p1, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12, e01]; tauto
    rw [hfib, Finset.sum_singleton]; simp [e12, e01]
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e01]; tauto
    have hne : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (by have := (Prod.mk.inj h).1; omega)
    have he20 : p2 ≠ p0 := by omega
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, he20]
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12]; tauto
    have hne : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, e12]
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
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
private lemma sum3x3_symm (F : Nat → Nat → Nat → Nat → Nat → Nat → Int)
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
  let F : Nat → Nat → Nat → Nat → Nat → Nat → Int := fun s a0 a1 r b0 b1 =>
    if s == r then cIntPQ pts p_num q_den a0 a1 b0 b1 else 0
  have hF_sym : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1 := fun s a0 a1 r b0 b1 => by
    dsimp only [F]
    by_cases hsr : s = r
    · subst hsr; simp [cIntPQ_symm]
    · have h1 : (s == r) = false := beq_false_of_ne hsr
      have h2 : (r == s) = false := beq_false_of_ne (Ne.symm hsr)
      simp [h1, h2]
  have heq_side : ∀ a0 a1 a2 b0 b1 b2,
      a0 < pts.length → a1 < pts.length → a2 < pts.length →
      b0 < pts.length → b1 < pts.length → b2 < pts.length →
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
    have hone : ∀ s x0 x1, x0 < pts.length → x1 < pts.length →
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
  let F : Nat → Nat → Nat → Nat → Nat → Nat → Int := fun k x y s i j =>
    dotSpM (get3H LH i j k) (get3H LH x y s)
  have hF_sym : ∀ k x y s i j, F k x y s i j = F s i j k x y := fun k x y s i j =>
    dotSpM_comm _ _ (sp4Sorted_get LH hs i (j - i) k) (sp4Sorted_get LH hs x (y - x) s)
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spHerm2_of_allIJ (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int)))))
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ p0 < pts.length, ∀ p1, p0 ≤ p1 → p1 < pts.length →
      h2c pts p_num q_den S T LH LG p0 p1 = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  have hA_nn : 0 ≤ Aval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA0 : Aval g = 0
  · rw [hA0]; have hB_nn : 0 ≤ Bval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_nn : 0 ≤ extraG g := extraG_nonneg g; linarith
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
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u2 : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let u3 : Nat × Nat × Nat → ℂ := fun t => z t.1 * z t.2.1 * z t.2.2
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
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
        dsimp only [u2]; rw [if_pos rfl, star_mul, star_mul, star_mul]; ring
      · intro r _ hrs; refine Finset.sum_eq_zero fun q' _ => by rw [if_neg hrs.symm]; ring
      · intro hn; exact absurd hs hn
    rw [hstep1]
    rw [sum_s_pair_regroup m (fun s a0 a1 =>
      ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
        (if s = r then ((cIntPQ pts p_num q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
          (z s * u2 (a0, a1)) * star (z r * u2 q'))]
    refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
    rw [mem_triplesSet_iff] at hp; dsimp only at hp
    have hu3_p : ∀ s a0 a1, (s = p0 ∧ a0 = p1 ∧ a1 = p2) ∨ (s = p1 ∧ a0 = p0 ∧ a1 = p2) ∨ (s = p2 ∧ a0 = p0 ∧ a1 = p1) →
        z s * u2 (a0, a1) = u3 (p0, p1, p2) := by
      rintro s a0 a1 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> dsimp only [u2, u3] <;> ring
    have hreg_q : ∀ s a0 a1, a0 < m → a1 < m →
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
    · by_cases d12 : p2 = p1
      · subst d01; subst d12
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      · have d20 : p2 ≠ p0 := by omega
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_neg (by simp [d01]), add_zero, if_pos d12, hr2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
    · by_cases d12 : p2 = p1
      · have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        rw [if_pos d01, if_neg (by simp [d12]), add_zero, hr1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      · have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_pos d01, if_pos d12, hr1, hr2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring
  
  have hLH_nn : 0 ≤ (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KH := maxKeySp4 LH
    let v3 : Nat × Nat → Nat → ℂ := fun ab k => star (z ab.1) * star (z ab.2) * z k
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
        · subst d12
          simp only [ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases d01 : q2 = q0
          · subst d01; simp only [not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [d01, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]; push_cast; ring
        · simp only [d12, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]
          by_cases d01 : q1 = q0
          · simp only [d01, not_true_eq_false, ↓reduceIte, add_zero]; push_cast; ring
          · simp only [d01, not_false_eq_true, ↓reduceIte]; push_cast; ring
      have hp0 : z p0 * u2 (p1, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp1 : z p1 * u2 (p0, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp2 : z p2 * u2 (p0, p1) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      simp_rw [hp0, hp1, hp2]
      rw [hreg_q p0 p1 p2]
      by_cases d01 : p1 = p0
      · by_cases d12 : p2 = p1
        · subst d01; subst d12
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        · have d20 : p2 ≠ p0 := by omega
          rw [if_neg (by simp [d01]), add_zero, if_pos d12, hreg_q p2 p0 p1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      · by_cases d12 : p2 = p1
        · rw [if_pos d01, if_neg (by simp [d12]), add_zero, hreg_q p1 p0 p2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
        · rw [if_pos d01, if_pos d12, hreg_q p1 p0 p2, hreg_q p2 p0 p1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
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
  
  have hLG_nn : 0 ≤ (∑ p ∈ Tset, ∑ q ∈ Tset,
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
  
  let R3 : Nat × Nat × Nat → Nat × Nat × Nat → Int := fun p q =>
    T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 -
      spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2) -
      dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2)
  have hR_nn : 0 ≤ (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    refine diag_dom_herm_nonneg Tset (fun p q => (R3 p q : ℝ)) ?_ ?_ u3
    · intro p hp q hq
      rw [mem_triplesSet_iff] at hp hq
      congr 1; dsimp only [R3, dt, L, q_den4p, q_den8p]
      rw [c3IntFast_symm pts p_num q_den p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        spH2Fast_symm LH hsLH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2]
      congr 1; unfold get3G
      exact dotSpM_comm _ _ (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
          (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
    · intro p hp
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
        · dsimp only [R3] at hneg ⊢; rw [if_pos hneg, abs_of_neg hneg]
        · dsimp only [R3] at hneg ⊢; rw [if_neg hneg, abs_of_nonneg (not_lt.mp hneg)]
      have hint : (∑ q ∈ Tset.erase p, |R3 p q|) ≤ R3 p p := by
        dsimp only [m, dt, L, q_den4p, q_den8p, S2, T2, R3] at hoff_eq hone ⊢
        rwa [hoff_eq] at hone
      have hreal : ((∑ q ∈ Tset.erase p, |R3 p q| : Int) : ℝ) ≤ (R3 p p : ℝ) := by exact_mod_cast hint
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
  have hT2_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi3_nn : 0 ≤ Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) := by
    have hprod_nn : 0 ≤ (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) := by
      rw [hident]; nlinarith
    nlinarith
  have hPhi_nn : 0 ≤ 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (p_num : ℝ) * Aval g ^ 2 ≤ (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by linarith
  calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
      = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
    _ ≤ ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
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
private abbrev L2M := List (List (List (List (Nat × Int))))
private def h2cSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : L2M) (lo len : Nat) : Bool :=
  (((pairsList pts.length).drop lo).take len).all fun p => h2c pts p_num q_den S T LH LG p.1 p.2
private def bP0 : List Nat := [0,1,5,6,8,10,11]
private def bH0 : L2M := [[[[(2,47),(10,21),(43,122),(57,41),(72,25),(84,33),(103,-151)],[(27,841)],[(42,774),(76,3)],[(69,604)],[(62,699)],[],[]],[[(3,384),(13,359),(46,-153),(54,-47),(73,-324),(81,-218),(104,68)],[(2,384),(10,359),(43,-153),(57,-47),(72,-324),(84,-218),(103,68)],[(40,652),(77,248)],[(42,652),(76,248)],[(63,674)],[(108,111)],[(109,111)]],[[(0,318),(6,-234),(9,240),(15,274),(31,-159),(66,74),(100,460)],[(21,884)],[(2,534),(10,-317),(43,-131),(57,53),(72,331),(84,-233),(103,49)],[(27,526),(96,44),(111,-61)],[(38,782)],[(42,775)],[(69,651)]],[[(1,329),(7,89),(8,144),(16,171),(32,229),(65,89),(99,-280),(117,-41)],[(0,468),(6,-87),(9,1035)],[(3,1144)],[(2,382),(10,138),(43,46),(57,104),(72,-81),(84,569)],[(17,-327),(20,297),(24,-199),(51,746)],[(40,-245),(77,615)],[(42,658),(76,334)]],[[(14,260),(49,84),(58,325),(79,270),(80,298),(101,452)],[(25,871)],[(17,439),(20,-327),(24,338),(51,379),(85,-549)],[(38,383),(89,-498)],[(2,212),(10,213),(43,69),(57,666),(72,-100),(84,-84),(103,-4)],[(63,397),(97,-465)],[(62,687)]],[[(4,511),(12,203),(44,757)],[(28,681),(93,485)],[(0,1178)],[(21,78),(92,492)],[(25,-11),(33,-7),(47,750)],[(2,511),(10,203),(43,757)],[(27,681),(96,485)]],[[(5,15),(11,438),(45,3),(56,203),(74,401),(82,112),(105,154)],[(4,372),(12,1033)],[(1,396),(7,357),(8,355),(16,930)],[(0,396),(6,357),(9,355),(15,930)],[(14,513),(49,217),(58,714)],[(3,372),(13,1033)],[(2,15),(10,438),(43,3),(57,203),(72,401),(84,112),(103,154)]]],[[[(30,841)],[(3,47),(13,21),(46,122),(54,41),(73,25),(81,33),(104,-151)],[(68,604)],[(40,774),(77,3)],[(61,699)],[],[]],[[(1,468),(7,318),(8,415),(16,-379),(32,814)],[(0,329),(6,229),(9,221),(15,-71),(31,-62),(66,89),(100,-280),(118,-41)],[(3,382),(13,138),(46,46),(54,104),(73,-81),(81,569)],[(2,1144)],[(17,-27),(20,890)],[(40,658),(77,334)],[(42,-245),(76,615)]],[[(22,878),(115,98)],[(1,318),(7,242),(8,-181),(16,-291),(32,192),(65,74),(99,460)],[(30,526),(95,44),(113,-61)],[(3,534),(13,-317),(46,-131),(54,53),(73,331),(81,-233),(104,49)],[(35,782)],[(68,651)],[(40,775)]],[[(26,871)],[(14,260),(49,336),(58,-14),(79,605)],[(35,383),(88,-498)],[(17,927)],[(3,212),(13,213),(46,69),(54,666),(73,-100),(81,-84),(104,-4)],[(61,687)],[(63,397),(97,465)]],[[(5,372),(11,1033)],[(4,15),(12,438),(44,3),(55,203),(71,401),(83,112),(106,154)],[(1,396),(7,1057)],[(0,396),(6,1057)],[(14,513),(49,747)],[(3,15),(13,438),(46,3),(54,203),(73,401),(81,112),(104,154)],[(2,372),(10,1033)]],[[(29,681),(94,485)],[(5,511),(11,203),(45,757)],[(22,78),(91,492)],[(1,1178)],[(26,-11),(34,-7),(48,750)],[(30,681),(95,485)],[(3,511),(13,203),(46,757)]]],[[[(4,643),(12,-273),(44,42),(55,61),(71,335),(83,-226),(106,19)],[(28,110),(93,-197),(112,105)],[(0,107),(9,-11),(15,3),(31,-6),(66,-29),(100,-181)],[(21,253),(92,43),(116,14)],[(25,-32),(33,-20),(47,60),(52,739)],[(2,643),(10,-273),(43,42),(57,61),(72,335),(84,-226),(103,19)],[(27,110),(96,-197),(111,105)]],[[(5,797),(11,151),(45,135),(56,282),(74,620)],[(4,797),(12,151),(44,135),(55,282),(71,620)],[(1,-352),(7,472),(8,474),(16,174),(32,208),(65,-133),(99,50),(117,93)],[(0,-352),(6,472),(9,474),(15,174),(31,208),(66,-133),(100,50),(118,93)],[(14,964)],[(3,797),(13,151),(46,135),(54,282),(73,620)],[(2,797),(10,151),(43,135),(57,282),(72,620)]],[[(18,264),(19,-21),(23,878)],[(37,399),(90,500)],[(14,470),(49,-42),(58,-31),(79,196),(80,357),(101,92),(102,429)],[(25,73),(33,47),(47,-3),(52,739)],[(0,137),(6,277),(9,141),(15,155),(31,42),(66,661)],[(17,264),(20,-21),(24,878)],[(38,399),(89,500)]],[[(41,775)],[(70,651)],[(4,534),(12,-317),(44,-131),(55,53),(71,331),(83,-233),(106,49)],[(28,526),(93,44),(112,-61)],[(37,782)],[(0,318),(6,242),(9,-181),(15,-291),(31,192),(66,74),(100,460)],[(21,878),(116,98)]],[[(39,658),(78,334)],[(41,-245),(75,615)],[(5,382),(11,138),(45,46),(56,104),(74,-81),(82,569)],[(4,1144)],[(18,-27),(19,890)],[(1,468),(7,-87),(8,1035)],[(0,329),(6,89),(9,144),(15,171),(31,229),(66,89),(100,-280),(118,-41)]]],[[[(29,110),(94,-197),(114,105)],[(5,643),(11,-273),(45,42),(56,61),(74,335),(82,-226),(105,19)],[(22,253),(91,43),(115,14)],[(1,107),(8,-11),(16,3),(32,-6),(65,-29),(99,-181)],[(26,-32),(34,-20),(48,60),(53,739)],[(30,110),(95,-197),(113,105)],[(3,643),(13,-273),(46,42),(54,61),(73,335),(81,-226),(104,19)]],[[(36,399),(87,500)],[(18,452),(19,-286),(23,340),(50,368),(86,550)],[(26,73),(34,47),(48,-3),(53,739)],[(14,470),(49,-42),(58,-31),(79,332),(80,236),(101,-92),(102,-429)],[(1,137),(7,277),(8,141),(16,155),(32,42),(65,661)],[(35,399),(88,500)],[(17,452),(20,-286),(24,340),(51,368),(85,550)]],[[(39,-245),(78,615)],[(41,658),(75,334)],[(5,1144)],[(4,382),(12,138),(44,46),(55,104),(71,-81),(83,569)],[(18,-327),(19,297),(23,-199),(50,746)],[(1,329),(7,229),(8,221),(16,-71),(32,-62),(65,89),(99,-280),(117,-41)],[(0,468),(6,318),(9,415),(15,-379),(31,814)]],[[(67,651)],[(39,775)],[(29,526),(94,44),(114,-61)],[(5,534),(11,-317),(45,-131),(56,53),(74,331),(82,-233),(105,49)],[(36,782)],[(22,884)],[(1,318),(7,-234),(8,240),(16,274),(32,-159),(65,74),(99,460)]]],[[[(5,212),(11,287),(45,83),(56,733)],[(4,212),(12,287),(44,83),(55,733)],[(1,93),(7,384),(8,213),(16,207),(32,68),(65,637),(99,-18),(117,15)],[(0,93),(6,384),(9,213),(15,207),(31,68),(66,637),(100,-18),(118,15)],[(14,4),(49,17),(58,12),(79,-110),(80,-124)],[(3,212),(13,287),(46,83),(54,733)],[(2,212),(10,287),(43,83),(57,733)]],[[(64,397),(98,-465)],[(59,687)],[(18,439),(19,-327),(23,338),(50,379),(86,-549)],[(37,383),(90,-498)],[(4,212),(12,213),(44,69),(55,666),(71,-100),(83,-84),(106,-4)],[(14,260),(49,336),(58,-14),(79,-70),(80,601)],[(25,370),(33,788)]],[[(60,687)],[(64,397),(98,465)],[(36,383),(87,-498)],[(18,927)],[(5,212),(11,213),(45,69),(56,666),(74,-100),(82,-84),(105,-4)],[(26,370),(34,788)],[(14,260),(49,84),(58,325),(79,265),(80,303),(101,-452)]]],[[[],[],[(41,774),(75,3)],[(70,604)],[(59,699)],[(4,47),(12,21),(44,122),(55,41),(71,25),(83,33),(106,-151)],[(28,841)]],[[(110,111)],[(107,111)],[(39,652),(78,248)],[(41,652),(75,248)],[(64,674)],[(5,384),(11,359),(45,-153),(56,-47),(74,-324),(82,-218),(105,68)],[(4,384),(12,359),(44,-153),(55,-47),(71,-324),(83,-218),(106,68)]]],[[[],[],[(67,604)],[(39,774),(78,3)],[(60,699)],[(29,841)],[(5,47),(11,21),(45,122),(56,41),(74,25),(82,33),(105,-151)]]]]
private def bG0 : L2M := [[[[(48,2341)],[(52,2308)],[(57,2215)],[(19,19087),(40,2912)],[(65,2158)],[(31,3756)],[(0,22760),(12,12388),(23,-3466),(29,3850)]],[[(53,2308)],[(19,21427)],[(17,21478)],[(22,9983)],[(0,28705)],[(1,28705)]],[[(31,315),(46,2442)],[(0,10064),(12,22411)],[(80,1592)],[(73,236),(81,1361)],[(4,27768),(6,-37),(36,3123)]],[[(1,-6632),(14,17806),(25,6863)],[(10,23486)],[(4,-1518),(6,25614)],[(5,27768),(7,-37),(37,3123)]],[[(0,4086),(12,1474),(23,-814),(29,354),(63,2171)],[(8,25104)],[(16,22108)]],[[(32,3756)],[(2,28705)]],[[(3,22760),(13,12388),(24,-3466),(30,3850)]]],[[[(49,2341)],[(17,19099),(42,2865)],[(61,2178)],[(71,2054)],[(1,22760),(14,12365),(25,-3414),(27,3966)],[(33,3756)]],[[(0,-6623),(12,17775),(23,6923)],[(1,10118),(14,22398)],[(10,23246),(38,3091)],[(4,27964)],[(5,-1518),(7,25614)]],[[(33,315),(69,2065)],[(66,2116)],[(5,27964)],[(74,236),(82,1361)]],[[(1,4080),(14,1446),(25,-665),(27,427),(67,2087)],[(16,21922),(39,1535),(76,1902)],[(9,25099)]],[[(2,22760),(15,12365),(26,-3414),(28,3966)],[(3,28705)]],[[(34,3756)]]],[[[(73,1989)],[(4,20153),(6,-9202),(36,1623),(44,2543)],[(8,2064),(56,2222)],[(32,315),(70,2065)],[(2,-6632),(15,17806),(26,6863)]],[[(5,20153),(7,-9202),(37,1623),(45,2543)],[(16,21443),(39,3006)],[(2,10118),(15,22398)],[(3,10064),(13,22411)]],[[(4,4439),(6,-2002),(36,435),(44,368),(75,1937)],[(78,1870)],[(11,23207),(35,3333)]],[[(62,2178)],[(18,21478)]],[[(20,19087),(41,2912)]]],[[[(74,1989)],[(9,2107),(64,2169)],[(3,-6623),(13,17775),(24,6923)],[(34,315),(47,2442)]],[[(5,4441),(7,-2045),(37,435),(45,194),(77,1889)],[(11,23484)],[(79,1786)]],[[(18,19099),(43,2865)],[(20,21427)]],[[(58,2215)]]],[[[(16,4467),(39,1034),(76,-635),(83,485)],[(2,4080),(15,1454),(26,-763),(28,318),(60,2199)],[(3,4086),(13,1467),(24,-797),(30,393),(59,2208)]],[[(72,2035)],[(21,10044)]],[[(68,2079)]]],[[[(50,2341)],[(54,2308)]],[[(55,2308)]]],[[[(51,2341)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 7 40 64 32 bH0 bG0 0 7 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 7 40 64 32 bH0 bG0 7 7 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 7 40 64 32 bH0 bG0 14 7 = true := by decide
private theorem ok2_0_3 : h2cSlice bP0 7 40 64 32 bH0 bG0 21 7 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,4,5,6,7,8,10,11,12,15,16,17]
private def cSh0 : List (List Nat) := [[11,0,1,0,2,3,4,5,7,8,9,7,11,10],[0,11,0,1,6,2,3,4,11,7,8,8,7,11],[1,0,11,1,5,6,2,3,10,11,7,9,8,7],[0,1,1,11,3,4,5,6,8,9,10,11,10,9],[2,6,5,3,11,0,1,1,2,3,4,7,8,9],[3,2,6,4,0,11,0,1,6,2,3,11,7,8],[4,3,2,5,1,0,11,0,5,6,2,10,11,7],[5,4,3,6,1,1,0,11,4,5,6,9,10,11],[7,11,10,8,2,6,5,4,11,0,1,2,3,4],[8,7,11,9,3,2,6,5,0,11,0,6,2,3],[9,8,7,10,4,3,2,6,1,0,11,5,6,2],[7,8,9,11,7,11,10,9,2,6,5,11,0,1],[11,7,8,10,8,7,11,10,3,2,6,0,11,0],[10,11,7,9,9,8,7,11,4,3,2,1,0,11]]
private def cU0 : List (List (Nat × Nat × Nat × Nat)) := [[(3,9,10,20000),(3,9,10,20000),(4,10,13,20000),(4,10,13,20000),(6,7,8,20000),(6,8,13,20000),(6,8,13,20000),(6,7,8,20000),(6,7,8,20000),(7,10,11,20000),(7,10,11,20000),(6,7,8,20000),(6,8,13,20000),(6,8,13,20000),(3,9,10,20000),(3,9,10,20000),(4,10,13,20000),(7,10,11,20000),(3,10,13,20000),(3,10,13,20000),(4,10,13,20000),(7,10,11,20000),(3,10,13,20000),(3,10,13,20000)],[(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(7,8,13,20000),(4,10,12,20000),(4,10,12,20000),(3,8,10,20000),(3,8,10,20000),(4,10,12,20000),(4,10,12,20000),(7,8,13,20000),(7,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,8,11,20000),(6,8,11,20000),(4,7,9,20000),(7,8,12,20000),(7,8,12,20000),(4,7,9,20000),(4,7,9,20000),(4,10,11,20000),(4,10,11,20000),(4,7,9,20000),(5,9,11,20000),(5,9,11,20000),(4,10,11,20000),(4,10,11,20000),(3,8,12,20000),(3,8,12,20000),(3,8,10,20000),(3,8,10,20000),(6,8,11,20000),(7,8,12,20000),(3,8,12,20000),(3,8,12,20000),(6,8,11,20000),(7,8,12,20000),(5,9,11,20000),(5,9,11,20000)],[(4,5,10,20000),(4,9,13,20000),(4,9,13,20000),(4,5,10,20000),(4,5,10,20000),(5,8,13,20000),(5,8,13,20000),(4,5,10,20000),(6,10,11,20000),(6,10,11,20000),(7,9,11,20000),(7,10,12,20000),(7,10,12,20000),(7,9,11,20000),(5,8,13,20000),(5,8,13,20000),(4,9,13,20000),(7,9,11,20000),(7,9,11,20000),(4,9,13,20000),(6,10,11,20000),(7,10,12,20000),(7,10,12,20000),(6,10,11,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(66267,[3080,2337,3048,2917,2638,2194,2238,2056,2520,2976,2760,3068,2787,2917,2801,2488,2889,2159,2322,2319,2328,2510,1736,2536,2610,2033]),(72523,[1896,3849,2503,2347,2221,3201,1293,3986,1830,2065,2704,2880,4358,2798,2329,3552,4302,3206,3616,2353,2188,3409,2104,3283,1819,2431]),(68244,[3031,2163,1501,742,2587,2900,4007,2356,1370,4664,1547,2457,3423,2744,2694,2987,2624,2345,2883,3665,2639,1538,2523,3186,2415,3253]),(73143,[2834,3654,2592,2240,1889,2484,1589,3883,1932,1622,2807,2966,4007,2614,3041,4529,4044,3156,3460,2181,1944,3260,2685,3605,1595,2530]),(70310,[3613,723,1714,2715,4119,2331,3440,3277,2962,1459,1561,2592,2743,2485,3331,2873,3841,2208,2732,2293,3526,3803,3388,1603,2412,2566]),(77549,[1912,2734,3236,3226,2196,2182,3712,2824,3464,2633,4458,2617,4651,3397,4050,1651,3117,2217,1826,4137,3152,2858,3118,2290,2210,3681]),(76062,[2947,2966,3639,2472,4213,2914,3413,3689,3383,2855,2444,2358,2126,3771,2697,3205,1837,3863,1683,3901,2271,3581,2722,4005,2591,516]),(67855,[2502,3002,1319,1358,3704,1710,649,2098,2821,2750,3112,3530,2123,2953,3107,1803,1039,2405,3349,2788,2052,4353,3455,2742,3371,3760]),(69332,[1715,2197,2720,2652,852,4227,2519,3711,3934,2377,2378,2936,1387,3352,3827,3105,2267,1836,4117,2816,1973,2207,2229,1877,3893,2228]),(70253,[1062,3271,3423,2999,4011,1825,2501,2716,1811,3057,3208,1959,905,2464,3903,2510,3247,2988,3469,2072,4304,1628,2281,3228,2074,3337]),(77014,[4553,3507,1714,3900,2921,4419,2988,2203,3051,2760,3082,2274,2004,2501,2447,3332,3499,3619,1469,2972,2807,2810,1125,2818,3651,4588]),(74052,[2055,2059,2143,3887,857,3449,2998,3206,3608,3090,2300,4101,1456,2859,3616,3748,2507,2039,3879,2950,2774,2340,2929,3114,3912,2176]),(71316,[3455,3349,3478,3481,2494,2559,2670,3470,2941,3929,2189,1999,2548,2077,1771,324,3551,3453,3463,2069,1828,2092,4067,2155,3403,2501]),(65163,[2842,1282,2846,3405,2883,2824,2354,3101,2560,2098,3751,2468,2839,2582,148,3251,886,2438,3344,3260,2816,1757,2546,2493,969,3420])]
private def n0_1 : LNR := [(65081,[3011,2474,3087,2814,2305,2177,2252,1901,2277,2527,3178,2333,2613,2815,2762,2628,2671,2346,2346,2590,2151,2844,2047,2289,2664,1979]),(69563,[2113,3535,2607,1664,2649,3460,1388,3940,2458,1986,2753,2847,4350,2141,2363,3752,4218,3030,3245,1793,1652,2540,2563,2991,1430,2095]),(68072,[3344,2499,1835,911,2175,2835,3489,2204,1037,4645,1564,2382,2597,3304,2878,3272,2996,2212,2647,4105,2585,1618,3303,2694,2140,2801]),(65416,[1710,3797,3071,2163,2302,2039,2274,2229,3736,1844,1373,3591,2640,2575,1297,2707,2750,2464,1236,3256,4481,2129,2563,2064,2863,2262]),(69739,[3271,1297,1808,2639,4102,2435,3183,3240,2802,2091,1906,1741,2614,2730,2848,3189,3372,1789,2845,1921,3451,4348,3635,1261,2692,2529]),(78453,[1674,2217,3245,2674,2817,2545,3546,2394,3534,3206,4674,2772,4476,3048,3489,2036,3841,2286,1753,3544,2837,2497,3548,2648,3404,3748]),(74275,[2888,2593,3301,2165,4055,2928,3727,3975,2991,2600,2520,2453,2644,4275,2451,2545,1312,4017,1835,3156,2231,2961,2335,4127,3396,794]),(71419,[3582,3657,2642,3952,2082,1149,3667,3521,2609,3513,2501,2471,2762,675,1617,1865,2778,3886,3764,2863,1588,2348,3650,2020,3827,2430]),(69155,[1785,2455,2276,2612,1125,3398,2899,3318,4323,2300,2490,2261,1456,3629,3035,3174,2453,1170,4287,2691,1821,2341,2375,2867,3790,2824]),(67381,[1125,3714,2294,2935,3898,2440,3411,2567,2291,3009,3428,2194,1311,1683,4290,2245,2651,2819,2941,1422,3815,1843,1770,3337,1424,2524]),(68859,[1685,3449,2669,3382,3772,1332,2427,2829,2122,2872,3109,1746,1172,2537,3777,2291,3132,2211,3486,2041,4307,1626,2279,4198,1540,2868]),(70296,[1589,1865,2421,2950,1040,3476,2750,3630,4045,2615,2564,3102,1477,3477,3409,3299,2367,1975,4240,2873,2350,2149,1966,2133,3759,2775]),(73700,[3664,4000,3719,3542,2097,1956,3200,3301,3780,4627,2305,2011,2842,1186,1994,2063,2360,3531,3331,1972,2103,3112,3693,2004,2913,2394])]
private def n0_2 : LNR := [(63665,[2919,2036,2933,2685,1961,2203,2144,2216,2592,2410,2589,2208,2871,2630,2982,2350,2399,2730,2244,2351,2212,2291,1994,2467,2803,2445]),(67152,[2575,2941,2269,1377,2718,2535,3656,1545,1323,4218,916,1963,2824,3149,2620,3428,2867,1530,3020,3967,1646,1768,3103,3245,2444,3505]),(70995,[3043,2746,2035,1597,3269,2595,539,2061,3107,2896,2633,3487,2629,1927,3517,1376,1367,2871,3432,3368,2845,4480,3616,3066,2719,3774]),(62926,[1115,3954,2300,2425,1906,2728,2658,2407,2959,1887,1256,3808,2540,2125,1202,2385,2466,2517,687,3230,3815,2727,3074,1758,2974,2023]),(68721,[3667,543,1694,3054,4158,2550,3699,3023,2824,1845,1545,2222,2824,1777,3112,3099,3517,1944,2570,1763,3417,3948,3431,1853,2365,2277]),(79969,[1992,2808,3842,2341,3000,2358,3482,2446,3769,2278,5068,2640,4856,3078,4009,2496,3118,1700,1884,3849,3245,2375,3281,2944,3517,3593]),(70407,[3189,1467,4759,3688,3047,3358,3117,3049,2186,2142,3534,4107,2214,3025,855,2849,1183,2004,2865,2385,2129,2142,2897,3057,933,4226]),(73509,[3361,4089,3634,3616,2017,1774,3735,3897,2849,4410,2074,2272,3110,2410,1719,959,2680,3398,3660,2131,2317,3017,3123,1476,3208,2573]),(70923,[1886,2300,1679,2809,1039,3425,2891,3679,3792,2224,2881,2882,1339,3436,3209,2880,2887,1476,4297,2632,2364,2176,2857,3455,4044,2384]),(74852,[4337,3251,743,3875,3331,3939,1787,2497,2991,2825,3526,1671,2654,3755,1630,3322,3076,3887,2034,2881,3271,2359,1919,2397,3399,3495]),(68817,[1194,3328,2997,3385,3412,1834,2692,2347,2143,3762,3351,1564,701,2364,3878,2847,2942,3313,2527,1449,3728,2456,2445,3506,1425,3227]),(71349,[2364,2528,1984,2391,502,3513,3471,3070,3967,2096,3373,3584,835,3446,3437,3003,2943,2252,3837,2533,2002,2373,3359,2778,3350,2358])]
private def n0_3 : LNR := [(67294,[3004,2864,2569,3236,2754,1859,2277,2442,2663,2842,2879,2839,2954,3136,3226,2616,2357,2114,2407,2554,2482,2277,1931,2209,2605,2198]),(76392,[1238,2398,2773,3030,2516,2518,3704,2346,3016,2328,4729,2424,4584,2568,3527,2101,3450,2359,1850,3811,2622,2637,3692,3027,3649,3495]),(75376,[2116,1882,3043,2730,4508,3022,3598,3389,3368,2955,2272,2634,2933,3666,2530,2750,1607,4636,2749,4068,2298,2845,1719,3921,3277,860]),(70327,[2639,2780,1986,1664,3233,2576,628,2031,3030,2553,2335,3697,2406,2255,4088,1047,1448,3041,3484,3447,2455,4275,3325,3159,2932,3813]),(62824,[1390,3643,2432,2111,1916,2435,2248,2220,3894,1587,1477,3884,2396,2466,1013,2232,3236,2973,805,3143,4161,1912,2902,1646,2290,2412]),(64513,[972,3014,2082,3249,3175,2820,3346,2257,2264,2818,3293,1321,1012,1729,3918,2005,3022,3132,2797,1252,3650,1731,2451,3566,854,2783]),(78366,[4568,3549,1857,3670,3020,4113,3078,2119,2816,2790,3024,2977,1857,2978,2465,3368,3211,3893,1715,2703,2976,3098,1044,2864,4042,4571]),(68171,[2487,1877,4091,3511,3122,2635,3183,3571,1643,2174,3871,3809,1900,3030,300,2895,1356,1823,3256,2765,1884,2704,2571,2193,1231,4289]),(71966,[3900,3392,3220,3230,1771,1195,3712,2811,3459,3095,2124,2140,3090,2354,2221,1564,2070,4274,3479,874,2204,2540,4046,2575,3500,3126]),(72896,[3541,1452,4216,3780,2678,3360,2806,2566,2269,2928,3291,4907,2626,2625,1046,2882,1928,1578,3051,2174,3270,2577,2921,3829,1323,3272]),(73680,[4309,3820,2970,3698,3536,4464,1699,3209,1739,1880,2503,1408,1716,2586,2329,2776,3336,2473,1520,3377,2883,2186,1960,2862,4659,3782])]
private def n0_4 : LNR := [(66148,[2969,2648,2775,3020,2674,2472,2024,1934,2228,2682,3210,2552,2598,3123,2825,2642,2624,2204,2319,2354,2289,2732,2514,2101,2828,1807]),(72967,[1902,3433,3009,2132,2163,2564,1601,4327,1416,2126,3142,2993,3534,2704,2656,4494,4008,3846,3216,2443,1804,3531,2575,2451,2047,2850]),(69400,[3582,3020,2356,481,2693,3528,4020,2017,1183,3812,2415,2554,2809,2646,2859,3622,2049,2483,2750,3370,2766,1215,3736,2242,2522,2670]),(70592,[2669,3374,2348,1651,2609,4128,4103,1332,824,4050,1561,2158,3710,3129,2761,3265,1765,2325,3670,3397,3188,1910,3143,2330,2513,2679]),(67145,[2952,1029,2181,2327,3962,2528,3858,2117,2922,1100,1137,1667,2819,2668,2362,2301,4397,2003,3560,2220,2952,4152,2421,1990,2779,2741]),(77840,[2011,2068,3863,2687,2945,2728,3141,3053,3321,3035,4508,2291,4737,2449,3649,2336,3255,1610,1489,3533,2979,2293,3206,3050,3831,3772]),(72560,[2825,2180,2460,3142,4126,2930,2556,3728,3794,2709,2633,1558,2975,3542,2312,3028,1191,4406,2142,4219,2126,2544,2419,3957,2164,894]),(73361,[1927,1875,2452,2672,1031,3629,2919,3517,4547,3178,2960,3321,1326,3590,3391,3362,2917,2041,4344,2536,2547,2046,2820,2300,4046,2067]),(66997,[1255,3652,2646,2697,3878,2592,3222,2791,2330,2754,3223,2263,1427,2409,4185,1742,2704,3009,2915,1238,3670,1655,1695,3154,1120,2771]),(77535,[4807,3610,1875,4110,2340,4182,2448,2323,2861,2777,2671,2370,2362,3339,2436,3203,3264,3827,1701,2627,3304,2842,1323,2780,3428,4725])]
private def n0_5 : LNR := [(65886,[2872,2644,3025,2679,2211,2800,2478,1780,2139,2621,3101,2140,2544,2679,2776,2337,2761,2441,2582,2626,2273,3144,2211,2492,2776,1754]),(71015,[1816,3254,3083,1709,2581,3469,1370,3826,1863,2066,2641,3150,4413,2801,2711,3734,3721,3643,3238,1278,1849,2897,2443,2577,2152,2730]),(68274,[3205,2415,2008,1902,2589,3447,3232,1469,1863,4524,1792,2625,3232,3111,3301,3941,1976,2805,2810,3321,2734,536,3386,1820,1694,2536]),(61305,[1337,3580,2987,3023,2264,2596,1481,2528,2885,1571,807,2666,2670,2288,1068,2377,2363,2080,969,3172,4306,1839,2683,2129,3244,2392]),(73432,[3397,1297,2518,2932,3888,2870,3526,2757,2818,1811,1703,1890,2856,3015,2763,3175,3794,2099,3372,2037,4164,4283,3796,1688,2508,2475]),(78239,[1717,2331,3763,2508,2828,2739,3746,2310,3758,2906,4566,2771,4700,2375,3927,2435,3262,2273,1572,3430,2675,2632,3208,2508,3533,3766]),(72624,[3622,3349,3290,3605,2360,1684,3116,3586,3272,4197,2252,2787,2735,2180,1912,583,3622,3879,3535,1720,1985,2192,3686,1926,3176,2373]),(68924,[1792,1949,2446,2867,953,3396,2569,3398,4495,2752,2364,2590,1505,3224,3530,3530,2185,1682,3831,2306,2012,2112,2408,2680,3668,2680]),(68028,[1305,3406,2689,3120,3383,2069,3161,2312,2347,2940,3469,1935,972,2068,3598,2535,2896,2926,2606,1201,3872,2057,2755,4148,1169,3089])]
private def n0_6 : LNR := [(65173,[2666,2874,2579,2987,2203,2776,2768,1721,2362,2402,3139,2302,2776,2514,2770,2439,2439,2291,2464,2447,1934,3070,2284,2504,2516,1946]),(70337,[1611,2519,3032,2816,2162,2789,1194,3863,1520,2228,2144,3143,4316,2563,3259,4044,3791,4296,3074,2013,1283,2642,2702,2507,2155,2671]),(67580,[2627,2117,504,2147,3226,2133,141,2298,3015,3593,3514,2744,2297,2895,2079,2357,1158,3293,3128,3105,2668,4046,3421,2580,2883,3611]),(62500,[1210,3386,3112,1828,2519,2256,2678,1822,3693,1526,918,3261,2671,2051,952,2902,2355,2814,1335,2885,3719,2345,2253,2193,3208,2608]),(70164,[3595,1667,1941,3491,3099,1594,3869,3285,2558,1699,1212,2150,3418,2887,3827,3385,2183,1845,2712,1366,4049,4034,3399,1592,2490,2817]),(69878,[2962,1747,4227,3192,3073,3088,3222,3110,1829,1548,3630,3768,2075,3319,634,2291,1792,1995,3372,3031,2255,2623,2884,2732,1350,4129]),(71940,[3982,4027,2971,3341,2229,1791,3098,3604,3858,3795,2440,2564,2713,1812,1833,972,3125,3611,3461,2109,2039,2236,3384,1726,2783,2436]),(69759,[2162,1662,2370,2733,346,3581,2491,3933,3840,2895,2832,2957,1196,3462,3506,3288,2284,1793,3762,2615,2777,2152,2668,2601,3791,2062])]
private def n0_7 : LNR := [(68441,[3033,2718,2378,3214,2155,2375,3017,2372,1936,2396,3192,2854,2272,2634,3079,2337,2962,2731,2413,3233,2439,3158,2738,2432,2353,2020]),(75602,[3026,3154,3768,2026,3539,2630,3196,3645,4085,3888,2355,1729,2007,2800,2981,4035,1769,3757,1440,3669,1993,4083,2679,3988,2009,1351]),(69150,[2727,2495,1791,2297,2477,2222,1023,1561,2695,2509,1930,3049,2904,3037,3714,1457,825,3800,2928,2242,2548,4137,3921,3635,3274,3952]),(69170,[1307,2958,3276,3623,2343,2661,2034,1205,3522,2763,1101,4563,2384,2975,1122,2768,3463,2196,1547,3232,4191,2803,3061,3148,2737,2187]),(73918,[3954,3438,2241,3755,2997,4222,2839,2116,2369,2295,2828,2166,1933,2847,2423,3224,3173,3515,1543,2500,2589,2647,600,2321,4350,5033]),(65937,[3464,1326,3433,3096,2560,2804,3262,3398,2338,2047,3383,3534,2371,1947,883,2928,1032,1897,2685,2464,2201,2044,2598,3401,854,3987]),(72910,[3954,3901,3198,3029,3340,1800,3136,3204,3450,3425,2662,2792,2695,381,1758,1501,3123,3541,4576,2337,2121,1870,3381,2108,3652,1975])]
private def n0_8 : LNR := [(71430,[3307,2999,2964,2753,2973,3114,2319,2098,2465,3163,2950,3289,2743,2336,2854,2596,2950,2167,3099,2787,3179,2810,2461,2661,2628,1765]),(72402,[1874,3842,2351,2758,2851,2477,1587,3769,1629,2079,2773,3196,4455,2918,2603,4634,3863,3380,3247,1518,1388,3247,2570,2881,2051,2461]),(65322,[3290,2457,1874,959,2248,3177,3392,1532,1044,3826,1853,1702,3238,4483,2339,2833,2611,2603,2829,3015,2513,561,3731,2209,2128,2875]),(68563,[3206,0,2548,2785,3288,1947,3269,3000,2303,2070,1487,2110,2549,2449,3214,2925,3985,2523,2697,2172,3740,4445,2774,2039,2367,2671]),(77413,[2232,3064,3585,1996,2948,1793,3257,2869,3346,2522,4679,2175,4317,2610,3221,2803,3178,965,2001,4087,2973,2319,3706,3088,4042,3637]),(75277,[2287,2381,3261,2273,4651,2334,3622,3953,3202,2703,2515,3220,2598,4496,2859,2489,1388,4291,2082,3087,2633,2882,2022,3997,3552,499])]
private def n0_9 : LNR := [(66697,[3005,2466,2920,2577,2249,2424,2613,1799,2199,2743,3365,2421,2705,2256,2486,2783,2493,2410,2898,2453,2721,3061,2084,2809,2925,1832]),(72129,[2437,3448,3090,1466,2310,3271,1356,4125,2078,1950,2833,3371,4308,2994,2839,3537,4104,3704,3038,1217,2160,2842,2198,2941,1996,2516]),(62995,[1303,3146,2343,2378,1736,2396,2339,2279,3117,2159,1253,3304,2616,1900,581,2530,3202,2494,973,3127,4362,2284,3003,2820,2988,2362]),(69119,[3515,1234,2519,2492,3761,2970,3287,3191,2914,1596,1866,1432,2262,2379,3067,3200,3469,1908,2548,1920,3657,3997,4063,1450,2229,2193]),(74331,[1732,2304,2304,2843,2774,2596,3718,3028,3249,2834,4895,2815,4751,2229,3383,1887,3204,1756,1080,3310,2676,2588,3058,2627,3202,3488])]
private def n0_10 : LNR := [(67184,[2799,2294,3389,2532,2041,2574,2502,2310,1796,2586,2790,2324,2347,2088,2827,2872,2348,2907,2457,2710,2680,3028,2526,2916,3323,2218]),(67985,[2625,3047,1137,1331,3433,2451,846,2016,3088,2495,2796,3564,2425,2060,3548,1171,1156,2696,3467,3488,2112,4295,3449,2525,3066,3698]),(64020,[1309,3750,2489,2740,1953,1721,2533,1580,3821,1371,1294,3470,2613,2379,951,3004,2660,3387,1393,3139,4152,2220,3045,2046,2642,2358]),(71426,[4149,1012,2346,2690,3255,2372,3211,3211,3086,1456,1425,2236,2803,2261,3650,2839,3935,2310,3083,2752,3860,4215,3261,1827,1767,2414])]
private def n0_11 : LNR := [(67738,[3463,2524,2923,2459,2655,2882,2554,2060,2823,2840,2865,3019,3097,2559,2775,2397,2430,2063,2496,2132,2729,2520,1971,3040,2606,1856]),(72366,[2016,3570,2950,2966,2485,3735,411,3963,1756,2406,2177,2845,4540,2487,2935,3698,3914,2753,3523,2387,2024,3130,2671,2977,1641,2406]),(67354,[3438,3057,2090,1512,2492,2182,3475,1875,2199,4172,1568,2427,2640,3670,3304,3778,2886,2111,1967,3805,1183,1115,3600,2283,1242,3283])]
private def n0_12 : LNR := [(65466,[2864,2427,2802,2555,2461,2564,2403,1685,2585,2496,3252,2412,2516,2467,2521,2389,3024,2457,2693,2854,2081,3019,1904,2497,2581,1957]),(70819,[2289,3588,2569,2012,2147,2444,1124,4527,1719,2280,2823,3062,4329,3155,2531,4039,4026,2896,2964,1599,2035,3045,2230,2997,2111,2278])]
private def n0_13 : LNR := [(65559,[2563,2063,3116,2456,2205,2524,2901,1843,2194,2497,2570,2267,2798,2376,2698,2475,2697,2864,2752,2460,1984,2950,1843,2874,2994,2595])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2694 188698536 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2694 188698536 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2694 188698536 cN0 5 9 = true := by decide
private def cP1 : List Nat := [1,2,3,4,6,7,8,9,11,12,13,14,15,20]
private def cB1 : List Nat := [0,0,0,0,0,0,0,0,175,175,175,175]
private def cA1 : List Nat := [0,0,0,0,0,0,0,0,4,4,4,4]
private def cWK1 : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,43500,43500,43500,43500]
private def cBK1 : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,15000,15000,15000,15000]
private def cSh1 : List (List Nat) := [[11,0,1,1,2,3,4,5,7,8,9,10,8,3],[0,11,0,1,6,2,3,4,11,7,8,9,9,4],[1,0,11,0,5,6,2,3,10,11,7,8,10,5],[1,1,0,11,4,5,6,2,9,10,11,7,11,6],[2,6,5,4,11,0,1,1,2,3,4,5,11,8],[3,2,6,5,0,11,0,1,6,2,3,4,10,9],[4,3,2,6,1,0,11,0,5,6,2,3,9,10],[5,4,3,2,1,1,0,11,4,5,6,2,8,11],[7,11,10,9,2,6,5,4,11,0,1,1,6,11],[8,7,11,10,3,2,6,5,0,11,0,1,5,10],[9,8,7,11,4,3,2,6,1,0,11,0,4,9],[10,9,8,7,5,4,3,2,1,1,0,11,3,8],[8,9,10,11,11,10,9,8,6,5,4,3,11,2],[3,4,5,6,8,9,10,11,11,10,9,8,2,11]]
private def cU1 : List (List (Nat × Nat × Nat × Nat)) := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000)],[(3,8,10,20000),(3,8,10,20000)],[(3,8,9,20000),(3,8,9,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(335149,[8326,8505,10143,7786,8038,7731,9645,10042,6865,8541,11683,8631,11006,8322,8552,10118,8848,10728,8010,9778,6741,8716,12016,9158,9210,8336,8867,9537,9121,7718,7225,8573,7202,8752,8553,6449,7836,9841]),(342454,[12566,9562,5432,9840,5969,4296,6608,7102,6998,10091,7094,11656,11495,9738,10041,7577,11627,14632,12190,12435,7997,4739,6198,5702,9451,5331,8603,12822,9293,10670,11579,12125,11433,11852,7597,9616,6855,3642]),(320689,[11721,13247,5031,12217,7405,14486,11334,11141,6071,6968,5002,5515,5316,4307,5351,6890,4796,8721,8172,6170,8181,5305,9347,8407,7749,12073,12305,13266,11689,8870,7258,7260,10368,8284,6822,7441,6916,9287]),(344324,[11868,13678,4929,11983,7982,15654,10080,11971,8214,7652,7106,6444,5327,7177,8103,3733,6722,12684,9902,7418,8136,6192,11693,8223,7893,14696,9395,12372,11402,6737,5402,6514,10214,9703,6856,10258,9812,10199]),(354722,[14889,2339,9544,8945,9803,7398,6410,9481,12065,5762,9485,9642,11078,12323,7729,12615,4170,7534,8795,7247,10966,11448,8570,8324,10077,13985,7909,12472,7885,9442,8659,12434,5932,10285,3218,12138,11977,11747]),(350638,[5007,11897,4997,7181,4188,8808,9919,10515,8991,10896,7202,9063,13353,12160,9568,11358,8179,6536,9259,7984,17597,10926,10368,9851,12134,12425,6432,6620,6834,8309,11638,7791,12482,8062,10361,4403,7732,9612]),(358258,[10947,11922,7268,7218,11698,12906,11413,10728,7916,11358,8030,4921,12231,6280,11460,12670,14112,5385,12951,7909,9130,11975,9234,8777,6781,4490,7994,4300,9665,11214,7832,10083,6332,12659,6330,14236,6056,11847]),(343204,[5173,9559,12558,7648,9074,7484,9499,4923,8758,10065,6466,6372,5347,15426,13422,12350,7440,9600,6542,5410,10062,8594,10998,5124,3537,6328,12901,10085,12364,7329,8059,10200,10774,11731,10600,9194,12739,9469]),(347410,[5144,10221,10561,14248,4607,11122,7448,6216,10150,8151,15041,7007,12196,6230,9973,7619,8730,8238,3139,11462,7960,7665,3685,11170,10919,10483,11193,5196,8375,8555,11234,9462,9146,13512,9767,12016,11803,7766]),(323346,[7566,13653,9972,2819,12105,7953,8891,6190,8956,5700,11040,11655,6273,5244,7105,6969,7164,9269,11850,4294,7408,11681,9912,9188,8070,9600,11680,5924,5828,6389,17120,9859,6822,4799,7627,9782,10047,6942]),(337156,[6601,713,13788,9789,11488,11476,7887,7528,14827,10972,6549,5547,6617,6921,11812,8326,12805,11503,9704,10479,7847,7784,11756,9215,9656,11924,7097,8382,6713,7914,12853,4589,11305,7660,7553,8512,4291,6773]),(308076,[10175,7490,12484,7521,4589,4411,9879,7019,6519,8162,3116,8499,9291,9446,5658,5182,9014,5222,9979,9279,4838,7148,6230,12021,9527,6293,4449,6211,7817,10716,7745,4575,10589,6618,11291,11061,13092,14920]),(346648,[11736,14440,10754,2892,10587,6114,9658,10375,11967,5994,9381,13806,7294,7668,10323,5011,9634,10918,8029,4954,6851,13000,11169,11381,6346,11152,11861,6327,6944,8162,15217,10111,6440,5459,9516,10860,9359,4958]),(346392,[4247,13506,4565,8467,5939,7431,11000,8211,11343,11651,8354,8087,11151,10993,10679,7749,8771,6261,8299,6874,13885,13141,12748,7811,14733,11926,4957,9436,5857,12197,6465,10413,12822,6396,10123,4375,9676,5853])]
private def n1_1 : LNR := [(335709,[8268,9001,10963,9837,8565,7078,10340,9695,8817,8016,10406,9667,10793,6571,7792,8658,8570,8364,6335,10237,8449,9198,11719,7922,8411,7229,9704,9911,9388,8886,8978,8927,8246,9145,8569,6045,7127,9882]),(344964,[12083,10106,5936,8285,6399,4446,6807,6569,9486,7368,6117,10292,10399,7210,7137,8886,10387,15316,14204,12191,8603,6338,7629,3868,10567,6665,7900,12660,7325,8827,11934,13434,8824,12846,12483,10469,8375,6593]),(351082,[14132,14483,6822,13368,8668,14544,12067,8004,7052,9374,7428,7441,6807,6915,7457,8201,6787,10576,9974,7448,9322,4780,9874,11121,5818,14760,10561,14095,10720,9062,7038,3999,9998,10670,6960,8004,7002,9750]),(330892,[9552,6335,7786,11617,7267,11325,6210,8514,8630,9248,12756,12951,6608,8810,9552,9219,16333,3994,12223,9055,9500,8317,4934,9691,4489,10956,8036,9047,10535,5709,6994,10682,5766,5930,12118,2740,9754,7709]),(355997,[11912,2684,7801,5367,9263,6881,8806,13249,12193,8973,12219,8615,9855,11247,8144,10454,5579,5037,10223,9636,9296,12160,9010,9094,8937,12857,8926,15332,7922,9276,8478,10822,7545,11550,2294,12403,12070,9887]),(348777,[6082,11585,5879,6906,4675,8466,10299,9900,6754,11487,8401,8742,10297,11589,10828,12458,9402,5733,7808,6065,15052,10245,11872,7842,16273,12907,6207,8662,7473,10204,9817,8736,13197,7626,10614,4414,8708,5572]),(352617,[11816,10638,8620,6258,11623,14648,10168,12951,7315,11504,7404,8202,10778,5661,12939,11664,11062,4823,11441,9632,7728,9896,9090,6228,9295,5179,9177,1984,10223,10527,8346,11597,7580,11734,6388,12223,5692,10583]),(360938,[8177,7543,5526,8256,17793,7888,10659,9471,8527,7109,11267,10168,5324,7754,8786,8984,7152,9054,8050,12891,14285,7398,9078,13023,13083,4917,11557,8812,10437,8947,7212,8629,10221,7207,14059,12061,10696,8937]),(349584,[5787,10027,10878,9256,5402,14126,8277,7109,10404,7684,16496,5898,10457,10801,5911,8897,9581,11933,3845,12314,5504,6728,6300,11077,10677,11987,6206,5045,7154,8612,9218,11725,11017,12404,9588,12013,10338,8908]),(331216,[8478,14911,10037,1944,10425,7357,9040,7529,10480,5717,9553,12955,9168,7981,7870,6490,10799,8903,9923,5377,5911,11540,8889,11547,8188,10414,12931,7669,8483,8229,13170,6779,7234,2782,5824,11316,10083,5290]),(331953,[4424,1541,12883,10699,12459,10804,4971,9830,11999,10253,4907,4184,10309,7073,11899,6296,11918,13563,10748,8919,10768,8652,10394,7488,10162,10446,9108,7983,7511,7275,10594,3910,9148,7323,7778,8569,7728,7437]),(328480,[5163,1542,11353,12051,11871,10704,8017,8017,13572,10984,4462,5567,7658,6995,10424,9052,12231,12653,9338,6697,7326,7824,10501,8155,12371,10581,7040,9589,7666,7686,12568,5176,7960,4422,6600,11235,3713,9716]),(337022,[12794,10470,10921,6206,10980,13942,10361,6925,5872,11614,8487,6190,11533,5780,13305,10727,8546,4813,10640,8163,8511,13114,7012,4687,7848,6302,6696,3809,10569,11295,5650,11222,6766,10919,8589,13198,2792,9774])]
private def n1_2 : LNR := [(339611,[8494,9362,10832,10265,8459,6897,9189,9713,9064,10300,11488,9605,11029,8704,6926,9207,8891,8284,8115,10083,8100,7707,11787,8396,7843,9003,9629,8670,8565,8155,8155,8857,7831,9218,8605,8584,5219,10380]),(337693,[11999,12282,6407,9039,7054,3473,7525,6480,8508,8287,6450,8228,10693,9622,9337,7894,11010,14216,11880,12689,6902,6479,4975,6347,12327,4446,6709,15571,9863,8348,11341,12870,7844,10033,8715,9494,6550,5806]),(343777,[3875,11422,10509,6551,9938,8621,8111,6364,9509,11369,7375,7688,6914,13792,13914,12678,5431,8726,7215,5984,6913,9597,10544,7997,2185,5237,10894,13805,10594,7766,8503,8780,9563,11816,12141,8949,11583,10924]),(331354,[7192,7246,9192,11919,8076,10723,9304,7914,7439,7622,10098,13133,6524,10241,8831,8397,15920,6067,11539,8267,11655,7774,7598,11048,3727,9200,5852,9984,11365,8645,3972,13705,4532,5007,9476,5599,11196,5375]),(355802,[14874,3368,8918,8627,12929,8551,8636,10679,12113,9414,9925,10418,9528,11099,7630,10689,4451,5209,8017,10272,9613,11467,10485,7395,9418,12432,7306,12919,5482,9625,9720,11718,6203,11632,2848,9340,14771,8081]),(349815,[5531,13362,4117,9396,4886,7659,9634,8787,8457,9222,10090,10433,11287,10757,12780,10953,7522,5784,8444,5957,14617,11583,12251,7618,15133,12141,4252,9705,7133,10729,10610,7597,12287,5430,9890,5218,8554,10009]),(303744,[11826,7038,10103,6719,4991,4469,8164,8869,6430,10381,4795,8775,4854,8540,8301,5939,9152,8445,7648,10230,5605,7578,9336,11679,7467,7998,1981,3604,5215,8864,6996,5708,11099,9504,9803,9748,12682,13208]),(356734,[8336,7241,4978,6540,15884,8647,10179,8826,8608,7831,10897,11102,8712,10001,7754,8659,8440,5679,8576,15255,11426,6518,8019,13272,12428,6317,12847,9651,12480,9457,6451,4132,12304,5054,13625,13271,8775,8562]),(365017,[6106,10416,12886,9574,6175,13602,8571,9422,8038,8048,14981,5808,13086,8394,9910,7678,9725,13146,4155,12905,8018,7330,4442,9889,10854,11821,10296,7315,6816,9391,8303,11488,10587,11180,10215,9646,15585,9215]),(319859,[7950,13043,7880,2953,9596,5998,6124,6255,8619,6259,10173,12233,8024,5947,9775,7280,8894,10095,8661,4410,7049,12454,9672,11562,6914,11591,14337,4587,8225,8096,13549,8236,6154,5633,5993,11527,8562,5549]),(302553,[11376,7508,11801,6429,6409,2879,8567,11034,5727,9746,7223,5989,3525,9964,5208,4988,10133,6521,8651,8163,5441,8261,6703,9905,10327,7439,3780,5357,7986,9196,8553,3711,9858,8172,10551,7236,13626,14610]),(338035,[4741,9315,9816,6986,9078,10980,9808,6952,11831,9873,6930,11191,5563,16639,12024,11676,6950,9874,3897,3743,6583,7799,8349,5023,5520,3184,12383,11580,10643,8134,9165,9160,9891,11248,10558,8426,9347,13175])]
private def n1_3 : LNR := [(345578,[8973,8092,9346,10764,7441,7775,10069,10697,9123,9404,12406,9267,11090,9545,8392,8106,9089,9941,8454,8011,8466,8042,12876,9563,8475,6464,9841,8687,9545,9406,8924,9154,8054,8582,8415,7690,7787,9622]),(359142,[14163,10136,10476,6245,10535,14733,11035,9672,7151,10739,7700,6415,10302,7313,12891,11911,12704,6462,10609,7610,10528,11354,9221,7873,9081,4674,7366,2586,11716,9213,6798,13834,9550,11167,7056,13183,5821,9319]),(332656,[6153,8631,9490,5643,9041,9372,7567,7294,10236,9087,5628,7183,6399,14257,12761,14586,6427,8636,3847,5790,4868,6297,10342,6350,5342,7223,13602,9566,11847,8864,7735,10802,10166,10037,12937,7414,11519,9717]),(319620,[6862,6822,9381,11854,6034,11854,6232,7440,8494,6507,10202,13309,6038,9646,7999,10005,13563,4361,10969,9178,11111,8110,6229,9129,3751,9794,4602,9975,11044,7552,5333,12737,4128,4113,12003,6715,8745,7799]),(342250,[13495,209,8577,5079,8158,9031,8185,10559,10408,7661,8957,9777,10521,11266,6561,9751,5292,3677,8724,9391,11038,12381,9871,8768,8773,12429,9309,13903,8156,7944,9392,10399,6768,13782,4840,9825,11546,7847]),(339792,[5269,1682,14385,10962,11747,10490,9556,6607,13057,8889,3219,5940,10615,6017,10862,9481,12168,12044,11313,9954,8102,7832,10558,9074,11529,10520,9487,9235,8066,8917,12355,4428,10387,5015,7288,8338,6599,7805]),(297795,[10701,8559,11925,7834,7839,3555,6738,8917,4459,9686,5538,6278,6700,10025,7844,3132,8154,6197,9391,8869,6901,6252,8162,10395,8903,6650,3747,4578,5147,9247,7516,4818,9449,8684,9166,8449,13423,13967]),(355654,[8405,7517,4104,8269,16660,7066,8445,8128,9207,8711,12807,11587,6708,7554,10448,9319,6431,8007,7698,13689,13292,6834,8399,12656,12750,6599,10914,8085,12354,8145,6784,5094,9781,8112,12977,12173,9420,10525]),(369914,[4502,9903,13276,10576,8307,12942,10459,8724,7227,7202,14441,7947,10283,6569,9149,8333,9318,11298,5797,12623,6303,8168,5097,11319,11879,12244,9836,8394,4203,8652,11818,13477,11630,13946,11684,9703,12032,10653]),(347381,[8241,7159,3570,7420,15004,7096,8999,7894,9779,8158,12580,9774,6323,8444,8155,9372,5568,8639,8887,14549,13921,8792,8766,12804,10488,5133,11398,8168,10417,7970,6243,5131,11189,7253,14589,13633,7674,8201]),(334481,[6925,5970,8767,13997,8729,9927,5505,9610,7701,8222,10612,15086,6126,7510,6641,11011,15031,6904,12524,6889,9870,9317,4643,10314,2898,10624,6271,9248,11010,10613,5328,11311,8273,6533,11827,6095,10070,6549])]
private def n1_4 : LNR := [(339600,[8238,8187,10523,10995,8077,6906,7639,10171,7617,9519,10376,9010,9825,7954,7830,8634,7730,8276,8979,10408,7778,8909,13011,8622,9055,8065,11287,8047,9637,8858,8943,10189,7985,9070,9130,8421,6511,9188]),(347291,[12079,11498,7554,8759,7289,4774,7977,5749,7404,8409,5723,10421,9688,8277,7546,10616,11662,14814,11681,14201,9541,6569,5662,5636,11209,5105,9926,14180,5888,7386,11723,13360,10481,12178,8948,8572,9506,5300]),(328103,[11673,10966,2958,10668,7194,15836,9140,8424,6145,8024,5567,5942,6109,6971,6382,7871,6355,10655,9341,10575,6748,6779,11108,10642,5549,15537,10355,11240,9659,8850,5794,5188,11225,10564,7657,8919,6043,9450]),(343648,[11257,13004,7273,11955,6050,14549,11817,10631,7169,5744,5509,6159,6696,6887,7202,6896,7173,8624,10457,9157,7730,6348,10810,9186,7355,13348,13067,15060,10975,10427,5610,5621,12616,7244,6916,11749,8844,6533]),(337054,[12245,2205,7259,9554,12051,8378,9987,9866,9454,7828,9386,9093,12990,11408,6483,9784,2766,4307,8886,7201,7674,12759,7710,8815,10371,10656,6935,13677,7918,6783,10301,11067,6894,10278,3105,9303,13149,8528]),(351055,[3580,12238,4752,6741,5940,5818,10667,14022,8390,11228,6837,7121,11145,12270,7239,10865,10447,7580,9231,5155,15711,10989,10563,8368,14153,13700,7564,7822,8581,10230,9684,9490,11091,8283,11096,5685,8590,8189]),(350584,[13159,10380,9366,6894,10428,15314,10644,11926,8294,11990,8750,6869,10865,5980,11469,12343,9671,6376,12623,8266,9549,13068,6518,7738,8849,2061,9135,3334,8905,8053,7378,9555,9392,10986,7235,11434,6230,9557]),(354741,[4713,10712,9235,9711,10098,8131,10102,7588,10171,8898,6782,9144,5424,16112,14797,12121,4929,11101,8905,7672,5657,10809,10726,5033,2895,7082,10723,9392,11742,9557,9734,9449,11156,10681,11364,7458,13184,11753]),(356780,[8180,9101,4186,8285,17914,6204,10883,7562,13645,6733,11774,9102,7149,8051,9068,6923,8610,7804,7629,14152,12796,8683,9297,11355,12504,6700,11131,9728,10350,11833,3161,5979,8966,7852,13228,11346,9065,9851]),(325059,[7824,15053,10696,2066,10584,6802,8103,5827,9237,7368,12130,13339,7808,7886,7500,8975,9468,11510,9049,5410,6496,9864,10199,9301,7311,12278,10993,4894,8628,7623,12453,6514,6096,4500,3869,12345,9829,5231])]
private def n1_5 : LNR := [(342187,[9568,8743,9161,11358,7860,7575,9672,9717,9193,8435,11899,8484,9878,8500,7448,10326,9174,10475,8330,9817,7482,9532,13308,8384,8256,7449,9027,7834,8994,7676,8659,8860,8731,8278,8472,7722,7650,10260]),(344186,[11253,11043,7390,7828,5034,5382,6939,5247,9325,6684,5230,9864,9465,10079,6954,8199,11688,12407,13773,15129,7657,6598,7638,2782,12440,5578,8576,13560,10159,10216,11691,11967,10994,9422,9063,11361,8886,6685]),(335011,[12244,13390,5598,12413,10010,15555,10502,10077,6357,7667,5767,5485,8594,8946,6246,5248,6819,10446,9558,8494,8400,5356,9705,5965,6558,14459,11539,12192,9043,7325,6604,3843,9927,8754,7840,8997,9698,9390]),(325787,[7318,6299,7746,13992,8172,9706,6691,10904,8119,9485,10948,12616,4214,8686,8047,9415,15617,4833,11365,8332,9015,10142,4264,9622,2998,9878,6247,10119,10910,8450,7657,11412,6884,5291,10497,5070,9439,5387]),(337417,[11462,1718,7931,9243,9770,8921,9552,10266,11795,8959,7761,9769,9404,12272,5086,11081,1808,6450,8765,9948,10270,11501,8508,10534,9232,10257,7669,10610,8967,7989,9847,11007,4841,11829,1418,11056,13115,6806]),(350466,[4228,12018,5433,8138,6432,7277,10336,10737,6798,11315,7791,8418,9247,13236,9969,12404,7518,7350,10156,8738,13481,12429,10078,8690,15537,14818,6714,5517,7368,10773,8399,10345,13831,6539,8485,5469,6501,7953]),(351116,[13608,11933,11535,7412,11757,12378,12126,12049,9177,7872,8155,6876,11114,6443,14809,11048,10282,4554,12457,8338,8972,10783,7350,6250,8130,5421,5841,2733,9920,9866,8863,9370,7037,14153,8804,10274,5292,8134]),(297936,[12273,6260,11767,8411,6467,3241,8809,5944,4118,12474,5171,6955,6378,8223,6647,4815,6369,7117,9803,7279,6366,9576,6813,10836,8296,6843,4329,5825,4512,10915,7213,5680,9518,7339,11710,8695,11236,13713]),(337852,[5633,1542,13124,8570,11030,10296,6761,7949,12221,11639,6294,5898,10510,6262,13328,7764,13105,14252,10117,7325,7746,7522,9355,9992,13449,11950,7628,10679,10021,6871,9621,4243,7268,7854,7930,7162,6371,8570])]
private def n1_6 : LNR := [(336286,[8112,8756,9973,10859,8828,8603,8427,10453,7080,8982,11040,8433,11081,9940,7773,6623,7963,9458,7843,10468,9076,9386,12154,7657,7672,6945,9004,8023,9464,8347,10004,8786,8281,9341,8501,7088,7169,8693]),(338091,[8033,10730,5893,9071,6676,3221,4774,7033,6707,8949,4573,10287,9318,7378,8378,9643,8837,13099,12524,13864,7331,6547,4967,5446,11920,7701,10058,13379,11663,10646,13294,13516,7486,11419,7991,11131,6795,7813]),(339701,[6985,10162,9597,8090,7940,10077,5944,8015,12735,11847,8139,7982,5953,14193,13176,13873,3723,9793,8222,5685,6687,7276,8501,7141,5212,3437,14355,9714,10027,7441,8887,8777,11245,8744,10672,5658,12640,11156]),(337879,[5956,8068,10183,13569,9881,8854,6561,12068,9552,6610,10621,14618,4779,10642,8092,9447,13572,7301,14056,9200,9954,9352,4967,9433,3057,11524,5787,8040,9637,9109,4196,13508,8214,5054,9136,6434,8277,8570]),(343902,[14944,1726,8770,7919,9549,7994,11403,11016,10462,5321,9843,8826,10479,13958,8296,10169,4938,3354,9171,8121,8481,10803,7713,8426,11086,12265,9328,11590,8968,6447,10684,9715,5648,12591,4819,9083,12447,7549]),(352061,[6047,12492,3958,12054,7444,4565,11466,11233,9554,13190,7525,8473,13694,10693,9654,12558,9493,7341,7378,4461,13244,10392,10041,7591,12543,13386,6058,8055,6133,10722,9647,9100,13018,5096,10204,7718,8483,7357]),(332623,[4203,1944,12631,10222,11251,12660,7414,9000,13737,8592,4711,8754,8133,7559,11040,7618,12021,13508,9523,6534,9119,9386,8357,9023,13301,8843,8151,10954,6743,9771,10925,2777,7455,8192,6771,8632,3897,9271]),(301594,[10059,5399,11866,7129,4988,2886,10608,8782,4430,11766,5329,8216,5833,7167,8831,5600,6895,8001,8578,8384,6311,5550,8739,11595,7343,7492,3132,5246,6037,10486,7390,6771,10007,7914,10545,10677,12316,13296])]
private def n1_7 : LNR := [(341343,[8834,8652,10756,10842,8730,7263,10084,10689,8732,7583,11421,9112,10229,7484,7349,10023,8588,10186,9485,9989,8247,9320,11932,7321,8908,6812,10545,8724,8359,8592,8638,8107,8156,9048,9161,6256,8643,8543]),(370268,[12373,12794,8936,8983,12248,12759,11304,11848,8353,9914,8809,6185,11828,7541,14309,12057,11667,6762,14277,8324,7643,13908,7848,8393,9009,5620,6534,3876,10614,10941,6865,11126,8145,11235,6601,12032,6517,12090]),(346905,[7591,10639,11303,7888,8624,8374,9615,7662,12547,9627,6685,9527,5650,15364,14302,13201,4874,8331,6135,5571,6458,7320,9772,6774,3924,6537,11261,9352,12733,7811,9267,8924,9917,11705,14011,7903,11154,8572]),(315110,[6505,5535,5953,14508,10364,11427,7060,8728,6374,8594,8487,11990,7578,9655,7238,10186,13424,5830,9909,8722,8816,8809,5708,10617,2334,9371,6681,8449,7476,7176,6716,13633,4967,3256,11370,6203,8883,6578]),(357101,[14740,2311,9695,8606,9712,7745,10125,9719,11218,6675,11008,8123,8779,13859,5760,9170,6198,6535,9023,6893,9715,13043,8569,9420,12252,12150,6945,11671,11376,8593,10250,12789,7044,12134,2810,9200,13896,9350]),(338803,[10137,14206,8717,2325,11752,8901,7127,6199,10889,6953,10768,13225,8719,8218,4998,8587,10243,13299,8619,4520,8078,12441,9280,11874,5061,10988,11836,5331,5358,10228,14260,7858,7741,6122,7025,10505,9611,6804]),(351704,[8910,7783,4166,6216,16561,7385,10458,9096,10707,10035,12555,10996,6041,6190,8174,8239,6973,9363,5940,13555,14781,6038,8251,11373,10861,5357,8746,8564,13873,8462,6691,6688,12000,8243,12836,11543,9576,8478])]
private def n1_8 : LNR := [(343928,[8684,8323,11216,9466,8536,7733,8952,10191,7879,9244,11557,8845,9672,8201,6404,8933,7641,10723,8375,9927,8307,10960,11876,7188,8017,8680,9054,8886,10433,9080,8751,9286,8146,9013,10670,7773,6863,10443]),(337519,[11821,10027,4837,7998,5849,4866,7480,4958,7757,9209,5328,12357,11115,10159,8010,8544,12529,13445,10644,12873,7383,7416,4960,5058,10647,5177,8857,14805,8221,10265,10960,10731,9296,13186,9127,9662,4310,7652]),(345868,[12814,12922,7222,13446,8875,14495,11311,8667,6182,6426,6666,6357,6464,7967,4742,7342,6287,12147,10034,4540,9865,5650,9337,11277,7201,12488,10964,12795,11917,12163,5926,5710,12175,10308,7447,8816,8154,8769]),(327390,[13573,13293,5681,11459,7610,15606,8678,9848,6975,6905,6434,5501,3356,8210,6483,5665,6491,10180,7246,8150,9427,6782,9374,8640,7076,14733,12586,11505,9585,7895,6053,5851,10486,9769,6805,9068,4918,9493]),(323433,[6745,8270,10195,10446,9221,11376,5211,7576,7783,9405,11792,12970,8460,9711,7330,9652,14018,3701,13427,8832,11016,4802,5286,10833,4047,10923,6302,10836,10332,7709,4310,11663,4077,5122,10507,3392,8217,7938]),(359186,[9643,8280,5155,7220,17173,7143,10591,10922,9147,9022,11072,11474,5886,7807,9040,8681,9347,5855,5517,14801,12017,6368,9459,11258,14141,6228,12733,10067,10560,10174,6193,5733,8640,7936,13851,11573,9634,8845])]
private def n1_9 : LNR := [(347945,[9703,8347,10620,11997,8035,8351,8486,10828,7946,8501,10299,9741,10557,7545,7352,9303,8906,9870,7822,9042,8508,11296,11254,9019,9156,6159,11261,8473,9144,9796,9286,8387,8970,9118,10020,6937,9190,8720]),(332631,[11877,11639,5949,10585,6728,3387,6284,4788,9174,8762,5466,9487,9433,7917,9517,7253,9362,13292,10314,14464,8497,7061,4805,5653,10637,5807,8717,11516,9771,9564,12152,14606,9830,11282,6720,8516,5946,5873]),(341247,[12229,13810,5609,12573,7208,15370,13731,8020,8437,7302,5522,6715,4595,6084,7673,5696,7086,10097,9604,7218,7202,8365,11536,10449,8785,13043,11793,15016,8427,9532,4522,7253,8552,8959,7913,8098,7685,9538]),(336554,[5493,9869,10659,5494,8300,8381,8342,7635,9908,9216,7301,7673,7877,14463,16205,13167,5794,11193,4997,5593,5636,8436,6929,7603,4828,6409,13555,11259,11904,7409,6255,9307,8832,10738,12003,6149,11760,9982]),(313600,[13040,8332,10743,8892,4374,3531,7074,9226,6441,9267,5745,7493,7344,9232,9111,5075,7931,7302,7702,7302,9846,5706,7925,12436,8593,7306,4437,5732,4932,9033,8452,6573,9004,6123,10517,11043,13537,17248])]
private def n1_10 : LNR := [(348489,[8486,9555,10639,12108,8548,7667,8260,10770,9408,8955,10733,10135,10340,8954,7378,7286,8137,8564,9317,8961,7773,10317,12426,8197,9585,7696,10774,8808,8384,9360,8900,8981,7887,9719,10354,8239,7111,9777]),(334127,[13702,10400,7365,7145,7092,4063,6157,5124,7656,9690,6822,8712,10155,9538,7238,8869,10865,14246,11356,13829,10284,6459,5957,4113,9202,6331,8303,13399,6644,11264,11037,12313,8416,11037,10208,8875,5130,5131]),(346917,[9986,10089,7291,7492,8761,13847,11010,10952,7639,10432,8059,7879,12775,3828,14439,10144,9798,7046,13197,5608,9796,11006,8079,6332,7588,3572,6799,3383,10727,12015,7676,11327,6471,13050,7452,14986,6738,9648]),(335500,[5674,1571,13449,9763,9879,11792,6859,7475,13189,8735,3323,5792,9478,5846,11457,8934,12861,12591,9936,8781,11227,9187,9915,10174,11775,11374,8861,9449,8787,5446,12756,4608,7416,7960,8532,6984,4580,9084])]
private def n1_11 : LNR := [(335962,[8136,9161,9644,11258,7239,9503,8493,9951,9886,9405,11280,9773,9937,8829,6639,8314,7510,8563,7748,9666,7977,9419,10967,7348,9687,5657,9772,8362,9950,9275,9647,8696,7276,7506,8385,8305,6890,9908]),(334558,[5145,11337,4664,6626,6271,6439,12233,10727,9311,12582,5966,10164,12168,7434,8725,10666,8388,4590,5372,5688,13325,9436,10904,7857,13137,12982,5754,7873,9463,10352,9350,10574,14653,8160,9095,2064,7694,7389]),(330407,[8477,15749,9892,1948,10209,7018,8497,7479,9977,9063,11261,11186,8805,5708,7058,8920,10647,8987,10107,5455,7184,12745,9314,11849,5783,8912,12861,8273,5824,6601,14289,6510,7253,5429,4137,10064,12084,4852])]
private def n1_12 : LNR := [(357380,[9522,9875,12174,11923,8352,9033,9700,9161,7770,10421,10202,10077,10574,9577,7631,9002,9885,11022,6808,9393,10637,9702,11319,9282,9803,7045,9499,8397,10430,8292,8213,9128,8541,8516,8290,9082,10077,9025]),(365110,[12075,1562,9257,8957,10979,9078,9632,10962,10310,7582,6068,11445,14073,13603,6338,9439,3914,4179,12170,11684,8293,11563,9149,8837,8980,13101,10973,11574,10520,8413,10870,11017,9433,11152,2824,11430,14291,9383])]
private def n1_13 : LNR := [(342262,[9718,9048,9677,10721,10302,7335,10075,11784,8824,7943,10447,7476,10249,10675,7888,8155,8279,11058,8153,9019,7965,9732,10109,10627,7505,7812,9293,8066,8654,9613,8849,10068,8868,8046,8429,7012,5848,8940])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cB1 cA1 cSh1 cWK1 cBK1 cU1 8192 38 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWK1 cBK1 cU1 67108864 8957 3048658262 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWK1 cBK1 cU1 67108864 8957 3048658262 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWK1 cBK1 cU1 67108864 8957 3048658262 cN1 5 9 = true := by decide
private def cW1 : List (Nat × Nat × Nat) := [(8,1,8546),(9,1,8661),(10,1,8291),(11,1,8406)]
private def cP2 : List Nat := [1,2,3,4,5,6,7,8,10,11,12,13,15,16]
private def cSh2 : List (List Nat) := [[11,0,1,1,6,2,3,4,11,7,8,9,8,7],[0,11,0,1,5,6,2,3,10,11,7,8,9,8],[1,0,11,0,4,5,6,2,9,10,11,7,10,9],[1,1,0,11,3,4,5,6,8,9,10,11,11,10],[6,5,4,3,11,0,1,1,2,3,4,5,7,8],[2,6,5,4,0,11,0,1,6,2,3,4,11,7],[3,2,6,5,1,0,11,0,5,6,2,3,10,11],[4,3,2,6,1,1,0,11,4,5,6,2,9,10],[11,10,9,8,2,6,5,4,11,0,1,1,2,3],[7,11,10,9,3,2,6,5,0,11,0,1,6,2],[8,7,11,10,4,3,2,6,1,0,11,0,5,6],[9,8,7,11,5,4,3,2,1,1,0,11,4,5],[8,9,10,11,7,11,10,9,2,6,5,4,11,0],[7,8,9,10,8,7,11,10,3,2,6,5,0,11]]
private def cU2 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(5,9,13,20000),(6,8,13,20000),(6,8,13,20000),(7,11,12,20000),(7,11,12,20000),(4,10,13,20000),(4,10,13,20000),(2,9,11,20000),(2,9,11,20000),(5,9,13,20000),(2,11,13,20000),(2,11,13,20000),(5,9,13,20000),(4,10,13,20000),(1,11,12,20000),(3,8,12,20000),(3,8,12,20000),(1,11,12,20000),(4,10,13,20000),(7,11,12,20000),(2,11,13,20000),(1,11,12,20000),(2,11,13,20000),(1,11,12,20000),(7,11,12,20000),(6,8,13,20000),(3,8,12,20000),(3,8,12,20000),(6,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(7,8,13,20000),(4,11,13,20000),(4,11,13,20000),(4,11,13,20000),(3,8,13,20000),(3,8,13,20000),(4,11,13,20000),(3,9,12,20000),(3,9,12,20000),(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(3,8,13,20000),(3,8,13,20000),(7,8,13,20000),(3,9,12,20000),(3,9,12,20000)],[(7,8,12,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,12,20000),(7,8,12,20000)],[(4,5,10,20000),(4,8,13,20000),(4,8,13,20000),(4,5,10,20000),(4,5,10,20000),(5,11,12,20000),(5,11,12,20000),(4,5,10,20000),(6,10,12,20000),(6,10,12,20000),(7,9,12,20000),(7,9,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,12,20000),(7,9,12,20000),(6,10,12,20000),(6,10,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(104119,[4360,3612,3751,4819,4384,4072,2726,4307,3808,3209,3546,4126,3322,4720,3809,4033,4874,4031,4067,4603,5223,3716,3758,3531,3535,4177]),(96909,[3961,4673,3530,5039,5688,1273,2504,2771,6006,3555,5030,3625,3252,4772,3267,3386,2402,1882,4001,2550,2294,4071,5510,5000,2245,4622]),(90965,[3945,2198,3820,5217,2247,4286,5198,2971,1816,2782,3958,734,2311,3854,4365,4966,2668,2130,3622,4601,2993,4164,3945,2249,4574,5351]),(93508,[3612,3029,2717,5251,2352,5906,5597,1292,2015,2345,4952,2347,2701,4415,2866,4638,3280,2709,4160,3764,3000,5192,4367,1256,4551,5194]),(101571,[2450,2068,2290,1866,4560,2351,4510,2972,4170,3297,3430,4405,3861,3839,5502,6365,5581,4175,4021,6067,2946,4897,4057,5845,4344,1702]),(106881,[2206,6806,4744,3608,3834,4190,4228,3798,2859,5886,3538,3871,3151,5882,3512,5742,2297,3914,3091,3404,5395,4741,1241,5269,5362,4312]),(92159,[4010,4176,5612,573,1482,3380,2618,4317,5555,2827,5227,3734,2575,3487,1883,2940,4582,3952,1471,4200,4487,5094,4345,3175,3492,2965]),(105455,[7321,3259,3069,2677,4884,4473,4242,6207,2639,5681,4636,2867,5270,3065,3350,6048,1657,4255,3571,4561,3993,2689,4385,3934,2787,3935]),(92937,[1698,6772,2003,4010,2570,3515,3516,5364,3329,3730,3656,3218,4381,5300,5485,3458,5315,4250,4028,2235,2319,2457,4789,1604,2377,1558]),(104996,[4370,4507,5481,5320,4110,3772,1957,2651,3207,6133,4365,4951,4911,634,6202,3771,5332,4177,3686,4425,2080,5052,2296,2827,3915,4864]),(104306,[4338,3018,6379,4608,4294,4302,6184,2781,3321,4741,4249,4427,5769,5256,2035,2068,5359,2138,5172,4652,3299,2145,3898,4064,3896,1913]),(91407,[1368,3542,3015,4333,5069,5675,2653,4414,3617,3105,4607,2970,2813,0,2896,1877,2118,4179,4894,4095,5224,2122,4462,5561,4350,2448]),(97604,[3471,1108,5555,3562,4767,4207,5314,4247,3735,5243,4529,3970,5841,6317,2562,839,4991,2309,4765,2695,3579,2582,1696,3236,4117,2367]),(106051,[5428,4458,4233,4772,4517,2665,3784,1837,5182,6138,5280,5708,3261,1095,6347,2799,4192,5771,3053,5383,3217,4158,2268,1527,4681,4297])]
private def n2_1 : LNR := [(106541,[4799,3901,4016,4088,4581,4239,3402,4361,4396,3688,3873,3826,2896,4358,3829,4097,5172,3766,3842,4406,4531,3332,4303,3330,4872,4637]),(96685,[4285,4310,3767,5927,5077,2451,2572,2624,6376,3915,4628,3694,1606,4987,3201,3839,2156,3555,4219,2088,2165,4591,4776,4520,2395,2961]),(95889,[3214,1375,4161,5973,2433,4936,5708,1980,2027,2462,5002,2221,3455,3735,4915,5286,3326,2649,3088,3031,4792,4190,5131,2504,3607,4688]),(100142,[2904,4168,5454,2338,4790,3714,4721,4180,4969,2009,1276,4039,4803,3936,3539,4480,1712,5270,6120,4586,3721,3545,3153,1851,2781,6083]),(101852,[2920,2645,2387,2231,4150,2357,3145,1625,4412,3314,3997,3494,4360,4081,4948,6088,4988,4630,5203,6294,4360,4618,3485,5759,4478,1883]),(106463,[2854,6266,4315,2992,5295,5516,4945,3165,3287,6079,3040,3892,3751,5363,3483,5527,2811,3181,2369,2174,5498,5412,2012,4545,5110,3581]),(90574,[4332,3957,6523,1467,655,3118,2490,4356,3659,3373,4346,2996,2077,3961,2748,3115,4180,4044,1983,4890,4601,5076,4244,3723,2073,2587]),(101080,[5399,3961,2303,2899,2839,4919,4523,2374,4323,3954,1627,2483,4891,3563,5234,391,4421,4843,3602,2389,3579,4672,5296,6471,4786,5338]),(96990,[3029,6977,1708,4057,2618,4475,4486,5227,3545,2736,4326,4451,3912,4622,5905,3587,5110,3946,3693,2786,2873,2333,4368,1958,2646,1616]),(104609,[3282,4173,5764,5710,4217,3223,2604,3333,3438,6188,4327,4673,5140,973,5631,3694,5568,4888,3002,3709,2344,5151,3159,2269,3955,4194]),(102761,[3800,2552,6173,3802,3960,4364,5766,3368,3847,5026,4869,4690,6244,5312,2084,1505,5069,1668,5287,4891,2921,2058,3406,3859,3902,2338]),(84223,[1978,3764,2935,4110,4763,3676,2816,4111,2063,3385,4547,2752,1561,206,2893,2338,3519,4137,3978,3340,5106,941,2570,5325,3977,3432]),(99207,[4194,2297,4306,4316,4630,5056,5854,4436,4867,3805,4918,4145,6075,5162,1047,1950,5146,3347,4017,3791,2592,3255,513,3223,4016,2249])]
private def n2_2 : LNR := [(103943,[4152,3632,3390,4202,4196,3793,3184,4508,4509,4123,3126,3860,3332,4263,3434,4229,5167,3557,4213,3741,5211,3820,4122,3127,4378,4674]),(96992,[4944,4126,4944,5663,5855,849,2799,3585,5224,2819,4463,3894,2447,4884,3529,3277,2152,2606,4238,1957,2204,4825,4829,4914,2953,3012]),(106916,[7218,2658,2688,2488,4728,4866,3636,5851,3118,5931,5226,3782,5228,3802,4040,4913,1550,4325,3776,4940,4249,3674,4661,3436,2833,3299]),(103266,[1843,2848,5515,2579,4675,4437,5431,4683,5743,2221,2115,5409,4430,3396,4706,4869,2363,5328,4364,3809,3287,3061,4523,3145,2759,5727]),(101656,[2655,2460,2202,2811,4409,2392,3695,2233,3631,2925,3472,4161,4441,4125,5323,5636,5216,4265,4476,6339,4312,5027,3776,5910,3984,1780]),(105780,[2173,6510,4010,2995,4474,4747,5461,3956,3588,6040,3288,4085,3469,4743,3650,4863,2379,2768,2354,2770,4770,5779,2560,4917,5683,3748]),(92548,[2925,3815,3254,4380,5332,5628,3306,3564,1515,2142,4000,5212,2212,631,2220,2031,3016,4518,5034,3445,5139,3218,4940,3976,4990,2105]),(99935,[4321,3705,2978,3875,2827,4534,3432,2645,3036,3754,3173,2036,5488,4393,4597,1327,4264,5924,3528,1460,4446,3903,4822,6253,3415,5799]),(89121,[3683,6661,2447,2619,3056,3690,2950,4892,2891,2782,3587,3031,4223,4409,6025,3541,4907,2635,4424,2334,2493,1583,3135,2083,2392,2648]),(105724,[4550,4793,5226,5344,4284,4421,2289,1998,4020,6533,4498,4593,4011,1422,5521,4042,5452,4853,2727,5479,1737,4073,2702,2406,3769,4981]),(103823,[5362,4628,2526,4614,2633,5275,3303,3398,4083,1759,2955,2185,6087,4915,3427,1728,4165,6692,3397,2629,3663,5116,2824,6377,4632,5450]),(94621,[1497,3684,3739,4243,4423,6420,1201,4456,3506,3188,5291,3619,2901,1538,3189,2114,2234,3436,5298,4914,5062,2093,3731,4959,5043,2842])]
private def n2_3 : LNR := [(102333,[3300,3692,3707,4394,4954,3705,3493,4639,4292,4577,3460,2554,3358,4107,3732,3894,4962,4124,3337,4420,3823,3554,4203,3231,4359,4462]),(92322,[4645,4281,6279,2282,157,2665,2862,4342,4289,3431,3765,3120,1928,4026,1846,3402,4479,4005,1975,5916,5197,4472,3827,3891,2092,3148]),(104809,[6716,3608,1768,2736,4024,3288,4124,5917,3156,5401,5675,3322,5696,3513,3021,5159,1211,3984,3881,4912,4255,2733,4747,3952,2800,5210]),(98586,[2412,3233,5257,1793,5164,3959,4839,3842,5103,2261,2141,4701,3542,3865,3997,4203,1780,5539,5937,4379,4086,2953,2782,2449,2062,6307]),(98656,[3173,2237,2146,1981,5025,2917,3165,1645,3192,3635,2821,3988,4226,3939,5282,5893,5413,3399,5034,6191,3991,5426,3880,5389,2955,1713]),(104140,[3807,2119,5989,3660,5497,4429,5760,3345,4893,4941,5655,4578,6995,4753,3023,1361,5413,2359,4669,3177,4100,2630,2019,3036,3768,2164]),(88572,[2298,3530,3497,4429,4888,4855,2442,4419,2348,2445,2933,4488,3828,475,2265,1459,2468,2922,3928,4366,5476,2436,4459,4583,5354,1981]),(99876,[5385,3783,3095,3042,2782,5030,3685,2434,4022,4409,1523,2275,5525,4445,3307,1088,3650,6898,3913,1994,2914,4555,5050,5830,4963,4279]),(95741,[2557,6206,2805,3943,1181,3930,2712,4619,3412,3709,3412,3993,4851,4962,5096,5524,5457,4338,5018,1878,3547,678,4474,2609,2681,2149]),(96714,[2223,6422,1033,3560,3029,3747,3483,5761,3651,3217,3665,5318,4718,5090,6852,2623,3895,3829,3818,2581,3436,3491,5247,1183,3232,1610]),(105836,[5844,3292,2683,4117,2071,5345,3968,3221,5144,3906,1754,3564,4200,5077,5626,889,4227,4832,3324,3083,4178,3851,4197,6951,5109,5383])]
private def n2_4 : LNR := [(101159,[4275,3622,3190,3794,4309,3511,3552,4236,3417,3932,3543,4890,3301,4030,3061,4341,5181,3502,3725,3223,4376,3409,3705,3872,3881,5281]),(93992,[5677,4121,3880,5589,5332,2073,2011,2522,5950,3485,2741,4415,2669,4898,2758,3708,1959,3720,4144,1406,1616,4774,4332,4161,3884,2167]),(88182,[3331,1421,2644,5106,1738,4623,4681,2539,3050,2478,4558,2509,4062,3948,4517,5007,2525,1381,2303,3170,3394,3978,3672,1982,4702,4863]),(89381,[3707,1604,3410,5119,1821,4084,3969,2145,2231,2300,4348,2996,4044,5184,3421,4875,2275,3159,3059,3668,3392,3218,3265,1260,6605,4222]),(107269,[2730,6672,4704,4489,5388,4818,6104,4099,3230,5633,2265,2551,2978,4767,3512,5122,2872,2849,1524,4209,4433,4519,3255,5439,5242,3865]),(93637,[4280,4732,6082,1525,1290,3309,3428,4276,4163,2800,4948,2747,2031,2906,1608,3790,4809,4204,2597,4076,3893,5120,5043,3231,3405,3344]),(108767,[6607,3951,1759,2904,4522,3237,5449,5351,3791,5654,6404,4326,4332,3401,4187,3859,1537,5030,3197,5747,5118,3506,4865,2665,3547,3821]),(106045,[2729,4428,4975,2916,5144,4869,5444,4920,5188,669,3012,5201,5205,4031,3520,4243,2640,5770,5160,4614,2668,5032,2251,3423,2097,5896]),(105481,[3555,4751,5017,6074,3799,4655,814,3184,4314,6103,4586,3866,4457,1957,5357,3780,5390,3576,3538,6298,1884,4050,2425,2808,4160,5083]),(100321,[3466,2147,5694,3882,4421,4142,6395,2720,3422,5888,4592,4433,5982,4686,2654,1580,5497,1596,5522,3855,3491,2262,3633,3570,2532,2259])]
private def n2_5 : LNR := [(106193,[4438,3547,3959,4458,3806,3986,4009,5076,4343,4306,3355,3693,2780,3596,3574,4265,5088,4022,4720,3810,4785,4139,4324,3610,4511,3993]),(97819,[5718,4042,4309,5302,5319,1879,3106,3107,5172,2812,4046,4843,2393,4815,3533,4253,2274,2742,4278,1313,2078,4428,4884,5294,3165,2714]),(87990,[3192,1059,3006,5736,2214,3909,5108,2664,2875,3147,4352,1747,3312,3744,4561,4438,2313,2861,3022,3067,3551,4782,3403,1168,4673,4086]),(102652,[2465,3674,1929,2562,4406,1939,4629,1910,3498,3279,4283,3059,4334,3892,3471,5464,5579,3444,5276,6802,2821,5975,4863,5819,4246,3033]),(111115,[2428,6807,4475,3387,4775,5180,5425,2680,3635,5790,4578,4588,2511,5649,4233,4435,2325,3608,2486,4463,5466,4713,3049,4171,5667,4591]),(90448,[4584,3560,5127,2354,1478,4173,3344,2912,4201,3161,3717,4626,2433,3257,1735,4079,4876,3645,434,4364,4745,3984,4233,3973,1417,4036]),(106291,[6181,2884,2418,3362,4877,4088,2758,5892,3357,5420,5097,4732,6467,4150,3346,4505,1335,4278,3202,5142,4938,4252,4760,2617,3137,3096]),(95721,[2786,6890,2204,3669,1948,4485,4044,3275,3796,4681,3536,3971,4480,4665,4692,4070,5211,3601,5133,2486,3652,1396,5253,1769,1557,2471]),(105253,[5227,4491,5383,4194,5017,3905,2231,2893,2420,4800,5036,5497,4415,1441,6313,3956,5836,4785,3186,3633,2409,4952,2330,2429,3762,4712])]
private def n2_6 : LNR := [(103049,[4152,3347,3236,4536,3684,3296,3721,4787,4226,4582,3095,4341,2964,3670,3411,4026,5105,3526,4144,3914,4532,4103,3902,3679,4077,4993]),(97884,[5702,4572,4407,5678,4751,2394,2687,2869,5503,2529,3692,4570,2173,5478,3542,4465,2312,2539,4137,2575,2322,3263,4348,5140,3348,2888]),(102863,[2939,3793,4649,2181,4358,4244,5813,4010,5736,2393,2383,6045,3977,3298,4885,3651,1698,4981,5352,4973,3367,4187,3501,2100,2514,5835]),(104160,[3319,2733,2718,3088,4788,2693,4219,1824,3437,2910,3437,3340,4674,3783,4733,6310,5554,4481,5057,5628,5026,5233,4291,5507,3645,1732]),(108086,[1195,6225,4594,3837,3984,4083,3980,3813,2939,5699,4217,4457,3407,6301,4477,3872,2224,3460,3305,3515,6693,5477,2809,4574,5029,3920]),(89406,[4034,4063,5761,1108,2210,2666,3452,4018,4665,2921,4775,3341,3174,3108,1914,3971,5137,4029,66,3320,4480,3542,3964,3472,2687,3528]),(101834,[5726,4243,3866,3489,2535,4141,3507,3262,3222,3279,1210,2219,4168,4231,5368,1226,3805,6920,3539,3260,3253,3796,4721,5969,5978,4901]),(92396,[1477,5513,1540,4560,2242,4600,3608,5172,3768,5002,2833,4054,4141,4216,4764,4442,4926,5048,3375,2559,1643,1988,4587,2750,2085,1503])]
private def n2_7 : LNR := [(103780,[4142,3374,3409,4566,3822,2959,3901,4682,3992,4633,3037,4499,3207,4084,3018,3727,4867,4271,4260,3950,4655,4242,4311,3381,4450,4341]),(107638,[7229,4337,2065,4092,5083,4763,3459,5769,3135,3869,5140,2753,6502,4057,2387,5166,2300,5230,3529,5140,4466,4214,3145,3645,2162,4001]),(103799,[1777,3658,5680,2270,4056,3237,4794,5526,5389,1913,2566,4943,4836,3893,5437,4061,1955,4351,5481,4237,4027,3845,4504,2572,2880,5911]),(98809,[3001,3783,1425,2260,4554,1988,4584,2173,5259,2771,2933,3089,4985,2349,4590,5604,5263,2976,3843,6297,4485,4611,3307,5615,4517,2547]),(105681,[1919,5401,4310,2603,4358,4860,3581,4107,2479,5861,4260,4743,3495,5955,3588,5109,2785,3517,3255,1593,4682,5634,1826,5730,5440,4590]),(90850,[1870,4116,3318,4593,5006,5898,2700,3943,2100,2443,4139,4261,2952,332,1609,1801,2591,3592,5241,3836,4962,3575,4973,4389,4186,2424]),(105637,[5012,3506,3141,3605,3515,5989,4637,3582,4004,3044,2518,3062,4643,4517,5663,699,4694,4702,2192,2675,3277,4464,6003,6275,5143,5075])]
private def n2_8 : LNR := [(103126,[3876,3451,3732,4177,3048,3946,3861,5520,3548,3999,4035,4881,3609,3643,3745,3973,4654,2651,3995,3721,3789,4254,3968,4443,3797,4810]),(97412,[4827,3960,4218,6360,3479,1171,2721,2211,5641,3759,3729,6063,3031,4828,2800,3855,1516,3706,4329,3121,2433,3449,4310,5204,3580,3111]),(94091,[3827,1266,3481,5483,1634,5028,5215,2506,3733,2244,4604,2125,4519,4218,4082,5999,2714,2785,3250,2557,4486,3052,3700,1808,5614,4161]),(88923,[3641,1254,3413,5267,1907,3660,4569,2686,2818,2759,3881,1677,2935,4028,4744,5133,2936,2871,3779,2791,4448,4105,2770,1215,5503,4133]),(108110,[2276,6167,4618,3084,4560,5718,4712,3494,3393,6821,3778,3913,2256,5193,3806,4972,2007,3684,3324,3373,4881,5850,2482,4718,5127,3903]),(88923,[4235,3749,5930,1115,1397,2956,2848,3851,4351,3210,4170,3030,1372,4302,2267,3101,4953,4733,1239,4423,5656,3941,4248,3353,1668,2825])]
private def n2_9 : LNR := [(104019,[4245,3364,3057,4071,3994,4092,4127,4695,4392,4232,3286,4794,3191,3616,3357,4455,5167,3290,3745,3411,4217,3740,4311,4038,4196,4936]),(97367,[4753,3401,4486,6362,4611,2232,2627,3268,5559,3416,4762,4558,2258,4100,3947,4763,1674,3791,3737,1545,2251,3366,4612,6101,2702,2485]),(86377,[3353,974,2514,5565,2017,3850,4120,3066,3412,2815,4571,1844,2980,4256,4595,4363,2685,2469,2498,3567,3707,4422,2266,1102,5002,4364]),(100772,[3623,2693,2390,1635,4030,1809,3818,1889,2612,2922,3692,4648,4950,4163,5347,5468,5374,3229,4725,5716,5178,5282,3931,5860,3730,2058]),(103480,[2649,6783,3996,3387,4642,3859,5072,3804,1796,5713,3870,3873,2461,5589,3214,5083,2360,3846,2787,2658,4839,5531,913,5275,4795,4685])]
private def n2_10 : LNR := [(105659,[4900,3132,4357,3771,4170,3755,3864,5075,4008,3548,3279,4055,3045,4072,4621,3911,4966,3607,4474,3484,4775,4199,3823,4075,4291,4402]),(91959,[5029,4467,4157,6653,4694,212,3325,3522,4797,3301,2980,4231,2137,4455,2829,3675,1822,3569,3711,2331,2411,3775,3779,4775,3146,2176]),(98102,[2241,3213,4515,2623,4901,4011,5318,4859,4986,1910,1396,5661,5116,2967,3234,4320,1898,4769,4000,4565,2496,3517,3585,2743,2481,6777]),(103854,[2094,3314,2012,2754,3818,1602,3073,3011,3138,2454,5402,4551,4842,4944,5023,5413,5416,3231,4746,6493,3036,5967,4427,5773,4551,2769])]
private def n2_11 : LNR := [(103336,[4314,4215,3482,3998,3333,3848,4317,5526,3866,4020,3425,3958,3193,3224,3718,3679,4761,2857,4351,4011,3573,4802,4398,3903,4264,4300]),(106603,[7193,3151,2088,2722,5577,3904,3528,4935,3862,5822,5761,2463,5383,3864,3371,5189,1531,3819,4232,4487,4731,2928,5110,3392,2703,4857]),(97460,[2613,4254,4999,2698,5543,4030,5097,4185,3191,1244,1531,4195,4148,3866,4038,3911,2181,4310,4730,5629,2700,3165,3635,2459,2116,6992])]
private def n2_12 : LNR := [(107046,[3898,3376,4292,3998,3180,4055,4335,4756,4063,3803,5182,4879,3285,3714,3990,4412,4720,4259,4158,3232,3685,3893,4689,4537,4227,4428]),(101011,[5504,4287,5792,6934,5091,1613,3279,3431,5574,2374,3629,3498,3273,4488,4915,4803,2151,2071,3177,2478,4305,3429,4143,5478,2741,2553])]
private def n2_13 : LNR := [(104016,[3932,4210,4409,3941,3484,2865,4263,4794,4062,3981,3816,3067,4120,3090,3181,4334,4566,4449,4800,3390,3991,3584,4386,3903,5016,4382])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3848 384984704 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3848 384984704 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3848 384984704 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,4,6,7,8,9,10,11,12,13,15,20]
private def cSh3 : List (List Nat) := [[11,0,1,0,3,4,5,6,7,8,9,10,7,2],[0,11,0,1,2,3,4,5,11,7,8,9,8,3],[1,0,11,1,6,2,3,4,10,11,7,8,9,4],[0,1,1,11,4,5,6,2,8,9,10,11,11,6],[3,2,6,4,11,0,1,1,6,2,3,4,11,8],[4,3,2,5,0,11,0,1,5,6,2,3,10,9],[5,4,3,6,1,0,11,0,4,5,6,2,9,10],[6,5,4,2,1,1,0,11,3,4,5,6,8,11],[7,11,10,8,6,5,4,3,11,0,1,1,2,7],[8,7,11,9,2,6,5,4,0,11,0,1,6,11],[9,8,7,10,3,2,6,5,1,0,11,0,5,10],[10,9,8,11,4,3,2,6,1,1,0,11,4,9],[7,8,9,11,11,10,9,8,2,6,5,4,11,2],[2,3,4,6,8,9,10,11,7,11,10,9,2,11]]
private def cU3 : List (List (Nat × Nat × Nat × Nat)) := [[(3,10,11,20000),(3,10,11,20000),(2,8,10,20000),(2,8,10,20000),(8,12,13,20000),(8,12,13,20000),(6,10,12,20000),(6,10,12,20000),(2,8,10,20000),(2,8,10,20000),(8,12,13,20000),(1,9,12,20000),(2,10,12,20000),(2,10,12,20000),(1,9,12,20000),(8,12,13,20000),(1,9,12,20000),(1,9,12,20000),(6,10,12,20000),(2,10,12,20000),(2,10,12,20000),(6,10,12,20000),(3,10,11,20000),(3,10,11,20000)],[(2,8,9,20000),(2,8,9,20000),(3,9,11,20000),(3,9,11,20000),(5,7,8,20000),(4,10,13,20000),(5,11,13,20000),(7,8,13,20000),(7,8,13,20000),(5,11,13,20000),(4,10,13,20000),(5,7,8,20000),(5,7,8,20000),(7,10,12,20000),(7,10,12,20000),(5,7,8,20000),(8,9,13,20000),(8,9,13,20000),(4,10,13,20000),(7,10,12,20000),(2,11,12,20000),(2,11,12,20000),(7,10,12,20000),(4,10,13,20000),(3,9,11,20000),(3,9,11,20000),(5,11,13,20000),(2,11,12,20000),(2,11,12,20000),(5,11,13,20000),(2,8,9,20000),(2,8,9,20000),(7,8,13,20000),(8,9,13,20000),(8,9,13,20000),(7,8,13,20000)],[(8,10,13,20000),(8,10,13,20000),(8,10,13,20000),(8,10,13,20000)],[(5,10,12,20000),(5,10,12,20000),(6,10,13,20000),(6,10,13,20000),(5,10,12,20000),(6,10,13,20000),(6,10,13,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(85628,[2970,2061,2947,2648,2900,2540,2911,2369,2595,2616,3072,2830,2384,2629,2370,2884,2546,2886,2748,3058,2438,2459,2874,2258,3293,2931,2487,2074,2670,3032,3330,1818]),(92033,[2641,3568,3032,3218,4539,3558,1752,2406,3723,3223,1732,3759,3292,3102,1730,1719,2049,4037,3891,3343,2271,3035,3264,3250,3209,2350,2569,1925,1276,3166,1828,3576]),(88907,[3834,1907,1547,2075,2593,3372,4423,3286,3305,2195,1868,2613,1746,1273,2006,3003,3329,2286,4438,2549,3242,3007,2947,3249,2449,3017,2559,2606,3401,2850,2275,3657]),(83657,[1871,2035,3103,2408,3535,3556,1727,3155,3952,2490,2151,3099,2796,3376,1763,1487,1643,3869,3748,3806,1985,1552,3280,2844,2015,1963,3120,2456,1122,2156,2114,3480]),(91769,[2987,3042,3131,2513,2457,3123,2428,3265,2485,3019,2650,3625,1915,3516,1754,3393,3181,3964,1658,4260,4595,3108,1707,2228,1974,3056,2889,3435,3680,1970,2306,2455]),(87578,[3026,2353,1982,1135,3225,1138,2460,3227,2964,3174,3554,2413,4332,2236,3347,2611,2648,3419,1291,3129,2880,2761,4498,2843,1979,2960,2367,2726,2963,2237,2572,3128]),(93432,[1954,3478,2910,1889,992,3182,3003,2127,1944,1755,3164,3784,3290,3916,3406,3614,2983,3173,3817,2392,2807,3961,3566,3400,2471,1854,3404,2679,2585,3190,3962,2780]),(84519,[3361,2737,2942,2689,2564,2250,2941,2145,2816,1245,1783,1677,2614,1681,4439,3453,2186,3583,2027,3245,2684,3250,1434,3192,4116,2158,3181,3399,1720,2428,1957,2622]),(82538,[1928,3147,1855,2718,4191,3290,1725,1694,1972,1853,2740,2714,2034,2963,3471,3538,2080,2046,2294,2147,1667,1499,2234,3022,2063,3147,2633,2274,4902,3072,2382,3243]),(89866,[1817,2558,2796,3606,2454,2127,3558,2231,2922,3026,4616,2471,3485,2236,2969,1665,3329,3553,3028,1705,3318,1581,1432,1520,3053,2556,4039,3217,2892,3479,2767,3860]),(87570,[3710,4078,3923,2507,2717,4071,1908,3153,3346,2508,3842,1924,2467,1925,3268,1602,1933,740,2492,2577,3683,3255,3502,1958,2769,1857,2172,3065,2618,3335,2552,2113]),(81617,[2759,2243,3351,3181,2929,3597,3249,2089,1690,3639,2436,2532,2518,2260,1694,4008,3533,2070,973,1479,2422,1952,2926,3432,2180,1525,2711,2903,1366,1905,2998,3067]),(86733,[1250,2406,3299,2836,3564,3799,2589,2746,2638,2107,2794,2722,2321,3588,3828,3152,2215,2046,1893,2127,924,2185,2028,3487,2759,3733,1940,2138,4847,2995,2206,3571]),(77204,[2055,2579,1482,2259,1520,2829,1425,2739,2471,3466,823,2929,3298,3097,2851,1318,3099,2487,2852,1175,2996,2024,2158,2274,3148,3675,1320,3248,2483,2608,3234,1282])]
private def n3_1 : LNR := [(83970,[2611,2237,2263,2497,2775,2874,2920,2861,2591,1809,3048,3171,2487,2953,1983,2346,2691,2953,2143,2184,2735,3005,3174,2633,2962,2726,2452,2684,2938,2278,2488,2498]),(88640,[2088,2932,2469,2557,3336,4150,1590,2913,3875,3025,3005,3626,3677,2578,2573,1943,3333,3451,3983,3899,1799,2459,3200,2358,2242,2959,2999,1581,1027,1574,2051,3388]),(83090,[2784,1617,2189,2339,1726,3136,4710,3050,2760,3050,2121,2561,1612,1299,2618,2837,2248,1878,4138,3423,3280,2719,2456,2675,2597,1921,1405,1766,3254,2810,2036,4075]),(73527,[2999,1273,2245,2481,938,2488,684,1889,2110,3434,2317,2451,4027,1770,2364,1626,2325,3078,2600,1898,2501,2498,954,3496,2198,2322,1158,3105,2840,2647,2966,1845]),(91366,[2460,3289,3294,2806,2288,2906,1655,4703,2320,2716,3433,3278,1523,2510,2307,4019,3081,4048,2049,4334,3383,3027,1921,2554,1284,2390,2555,3728,3183,3448,3001,1873]),(90416,[3291,2834,2536,1292,2965,790,3106,3367,2703,3256,3293,2585,4293,2436,3412,3090,1531,2801,1360,3072,3493,2498,4107,3029,1932,4011,2354,2608,2390,3086,3062,3833]),(93000,[2981,3334,2698,1311,1520,2606,3050,1753,2387,2616,2917,3267,2650,4311,3470,3274,2500,2966,4475,1647,2077,3991,3378,4181,2315,2396,4266,2866,2753,3345,3469,2230]),(79653,[2635,3561,3015,2692,3189,816,3269,2480,981,1965,2041,1368,3050,3333,1307,1978,3536,1352,3409,3865,1552,3182,2174,1774,2653,2477,2966,2832,2716,1918,2800,2767]),(87480,[1597,2596,4304,2190,4107,3964,2103,2601,2915,2003,2870,2633,2359,3217,4137,3666,2674,2082,2379,1747,1307,1776,1965,2687,2699,3790,1253,1867,4213,3190,2960,3629]),(88266,[1654,2783,2403,4120,3471,2260,3512,2706,3117,3174,2963,2028,3615,1656,2564,1980,2057,3687,2925,807,3533,2415,1947,866,2462,2567,4589,3920,3398,3434,2791,2862]),(86916,[3443,3899,2470,2354,2609,3862,2227,1969,4027,2830,3658,2013,2394,1922,2839,1205,2511,0,1861,3530,3708,2991,3240,2883,3244,2579,3074,2822,2941,3306,3027,1478]),(89887,[2138,2542,3117,4107,2115,1563,2986,1754,3036,2618,4050,2479,2848,2615,2715,2258,3512,3531,3422,1602,3816,309,2908,1527,3467,2671,4132,3444,3389,3317,2125,3774]),(94955,[2580,3373,2848,3265,2162,2941,2395,3798,3258,4155,2886,3759,1403,3686,2464,4035,3392,4095,2300,4331,3450,3132,1466,2350,2317,2606,2603,3560,4170,1529,2802,1844])]
private def n3_2 : LNR := [(85576,[2690,1651,3144,3078,2637,2645,2851,2813,2187,2320,3043,2831,2634,2343,2301,2640,2312,2974,2497,3162,2523,3013,3237,2207,2884,2953,2795,2725,2683,2618,2949,2236]),(86272,[3830,2230,2298,2252,2019,2713,4339,2638,2781,2804,1953,2525,1486,1303,1865,2673,3079,2568,3562,3134,2749,2886,2593,3372,2325,3240,2232,2397,2755,4155,1328,4188]),(87164,[2736,3408,2991,3582,2400,2091,2973,3129,2952,1288,2146,1822,2253,2448,4634,2477,3173,3979,1735,2856,2893,3634,2117,3642,4357,2311,2059,2562,1469,2313,2119,2615]),(77537,[2349,2736,2386,1969,970,2486,1712,2237,2193,3192,1834,2927,3283,2062,2166,1959,1861,2856,2662,1696,2873,2156,1271,3009,3287,4105,1345,3420,2329,2767,3471,1968]),(88015,[1560,3677,2709,2297,2848,2827,2413,3516,2717,3223,2878,2688,1269,3156,1445,3672,2812,3743,1952,3734,3896,2868,1375,3046,1836,2982,3656,3060,3731,2283,2399,1747]),(90243,[2469,3114,1918,1847,3236,1056,2825,3507,2287,3447,3046,3067,4661,2401,3406,3271,2180,2308,1704,3242,3952,2389,4152,3327,2751,3376,2279,2302,2898,2100,2368,3357]),(87637,[4292,1899,4323,3135,3933,3636,2588,2776,2605,3157,1862,2704,2777,3262,2069,3528,3352,2079,2140,891,3297,1774,2918,3235,2059,1542,2367,3506,2070,1700,3460,2701]),(81721,[3551,3578,2751,2423,3307,1483,2060,2945,889,2847,2265,1698,2703,3542,2083,2529,3643,1681,3689,3313,1632,3217,1659,903,3070,2398,2623,2408,2892,2225,2545,3169]),(85662,[1273,2667,3192,2464,3547,3977,2396,2437,2578,2044,2675,2494,2471,3137,3374,3277,2367,2288,1669,1991,851,2786,2659,3063,2669,3391,1494,2161,5268,2872,2472,3658]),(89776,[1881,3084,2709,4269,2964,2090,3013,1477,3005,2336,3656,2690,3254,2352,3045,2231,3715,3638,3223,1503,3939,992,2653,1106,2447,2763,3582,3198,3426,3403,2745,3387]),(86247,[3331,3473,2694,2202,3070,3695,1867,3124,3879,2552,3797,3052,2064,2173,2935,1537,1769,388,2265,2924,3494,3025,2711,2193,3168,1591,3063,3320,2935,3847,2596,1513]),(88910,[3325,2107,1940,1324,3486,733,3169,3661,3442,4628,2577,2372,3372,2656,3668,2553,1675,2692,1951,3136,2907,2027,3946,3170,2630,2738,2656,2206,2979,2688,3428,3068])]
private def n3_3 : LNR := [(84167,[2862,2181,2568,3260,2450,2910,2589,2436,1887,2280,3412,2639,2687,2429,2747,2374,2549,2961,2674,2765,2659,2797,3247,2485,2545,3307,2647,2363,2653,2257,2332,2215]),(90278,[2425,2994,2138,1579,3605,569,1615,3969,2448,3654,2875,2603,3540,2063,3448,3691,2368,2519,2675,2669,3545,1987,4260,3920,2719,3636,3117,2520,3232,2411,2558,2926]),(93959,[2191,3223,2301,2070,1476,3482,3078,1932,1988,2011,2201,3349,3837,4477,3040,3743,2753,2562,3922,2281,3492,4173,3590,3134,2745,2227,3901,3007,3056,3235,2853,2629]),(87011,[3171,2016,2976,3244,2791,2041,2888,2313,3900,1356,2305,1466,3220,2553,3820,3289,3101,3511,2198,2960,2992,3433,1422,4052,3834,2208,2775,2552,1852,2466,2250,2056]),(74635,[1626,2120,2182,2010,1266,2309,1115,2920,2434,2914,1173,3115,2941,2138,1904,1955,2557,2649,2624,1502,3145,2942,1959,2347,3092,3086,1150,2955,2263,3174,3517,1551]),(91758,[1961,2513,3591,3793,2587,2089,3027,2445,2730,3215,3530,3090,3041,1661,2778,1820,3134,3398,2206,1811,2814,2573,1889,1426,3541,2898,4551,2462,2922,3834,3863,4565]),(86906,[3126,3771,2250,2839,2532,3862,1727,2224,4219,2745,3636,1694,2171,2165,2831,1862,2557,434,2164,3468,3763,2852,3308,2376,2753,2119,3053,3267,2878,3450,2862,1948]),(85646,[3533,2048,2905,2972,3524,3473,3169,2662,1730,3759,2947,3181,2198,2677,2145,3722,4241,2008,1313,1309,2664,1681,3098,3384,2828,1359,2620,3081,1340,1598,3448,3029]),(84589,[3873,3835,4224,2959,3409,1548,2353,3270,1910,2422,1975,1976,3341,3307,1942,2313,3260,1484,3775,2799,1787,3682,2339,841,2609,2210,2401,2672,3146,1467,2627,2833]),(80776,[3117,3953,3434,2798,2534,984,3640,2987,1988,1974,1506,1807,3045,3272,1625,1697,3250,1472,2737,3162,991,2831,2609,2271,2133,2784,3211,3120,3004,1663,2968,2209]),(83946,[3072,3029,2389,3220,3376,1583,3015,1514,3649,872,2207,2039,2079,2383,4571,3050,2778,3610,2501,2672,3356,2990,1504,3579,3470,2169,2227,2478,1408,2326,2319,2511])]
private def n3_4 : LNR := [(87573,[3237,2298,3066,2988,2711,2660,3098,3003,2479,2873,2944,2834,2587,3027,2896,2747,2202,2737,2858,2769,2610,2774,2812,2338,2670,3216,2823,1865,2397,3220,2988,1846]),(87379,[1924,3839,2324,3087,3450,3955,2152,3040,3684,2969,2362,2993,3551,3029,1833,2074,1418,3567,3609,3802,2169,1925,2759,2817,2188,2411,3044,2341,751,2405,2451,3456]),(88784,[2966,1910,1834,3366,1685,3228,4218,3773,3350,2573,1613,2124,2145,1433,2013,2762,3699,2089,3873,2977,2577,2958,3104,3096,2404,3326,2634,2430,3295,3470,1874,3985]),(87158,[3129,2501,2049,2346,1936,2950,4446,3523,3692,2421,2023,2300,2126,1746,2085,3418,3474,2183,4113,2870,2942,2765,2793,2722,2048,2959,1398,2223,3081,3390,1710,3796]),(83573,[2825,3051,2470,3362,2981,2099,3069,2411,3138,993,1613,1904,2391,1493,4059,3541,2063,3707,1690,2693,2998,4440,1879,2669,3841,2205,2534,2530,2026,1637,2896,2365]),(75927,[2047,2287,2490,2552,1081,2040,1165,2164,2845,3132,1633,3444,2985,2250,1843,1766,1970,2396,2638,1472,2817,2820,1709,2746,2650,3854,1421,3488,2082,3093,3024,2023]),(95862,[2352,3320,3061,3045,2724,3174,2367,3214,3302,4378,3396,3035,1136,3417,2389,3417,3714,4081,2550,4245,3454,3073,1706,2980,2345,2943,2497,3785,3870,2093,2930,1869]),(90492,[2802,2373,2119,1894,2632,978,2316,3470,2697,3905,3323,2601,3586,2765,3808,3315,2300,2311,2048,3330,3431,2302,4576,2837,2845,3411,2346,3079,2587,2033,2629,3843]),(79592,[3107,3300,3001,2644,3162,569,2903,2374,2000,2214,2546,2638,3379,3373,1244,2300,3353,1354,2993,3322,938,3267,2095,1535,2856,2182,2669,2790,3053,1792,2144,2495]),(89313,[2548,2675,3102,3289,3136,2003,3103,1827,3228,2886,3571,2624,3065,1839,2480,2480,2692,4079,3045,970,3009,1948,2410,936,2970,2453,4130,3388,3728,3723,2419,3557])]
private def n3_5 : LNR := [(85523,[2649,1796,2622,3034,2831,2874,3172,2545,2420,2311,2844,2410,2517,2865,2496,2733,2468,2595,2588,3251,2614,2409,3080,2524,2830,3423,2958,2393,2478,2812,3076,1905]),(86466,[2856,3177,2201,2934,3007,3952,1688,2778,4489,2888,1664,3666,3361,2672,2470,2672,2024,3391,3215,3846,1667,1529,2713,2106,2587,2383,3398,1736,1734,1441,2807,3414]),(86697,[3619,2262,1454,2368,2034,2761,4216,3552,3416,2431,2454,1706,1932,2081,1477,3136,3249,2540,3939,2600,3133,2759,2341,2892,2421,2876,1781,2244,3019,3356,2322,4326]),(92160,[2853,2845,2453,1737,981,3203,2918,1612,2182,2663,3356,3420,2626,4292,3169,3492,2257,3095,3977,1862,2253,4209,3771,3177,3135,2170,4156,3201,2702,2574,3063,2756]),(86829,[2781,2533,2840,3202,3100,2209,3132,2296,3655,2052,1916,1214,2130,2496,4299,2982,2542,3984,2087,2750,2535,3966,1691,3503,4064,2172,2621,3591,1628,1977,2314,2567]),(74345,[2298,3292,2302,2130,601,2376,1690,2506,1686,2811,1003,2408,2843,1735,2468,1072,2765,2923,2500,1781,2943,1881,2465,2879,2387,3762,1785,3118,2257,2365,3475,1838]),(89978,[2719,2890,3054,2195,2617,2915,2358,3278,2455,3274,2842,3811,1109,3936,2116,3083,3277,3710,1820,4256,4114,2867,1266,2518,1694,2670,3026,3123,3687,2231,2620,2447]),(83375,[3769,2278,3020,2865,3739,3551,3246,3012,1314,3517,2750,3123,2569,2717,1776,3536,2793,2070,1477,1024,2736,1694,2497,3782,3021,726,2451,2491,1921,1994,3326,2590]),(91373,[3596,3736,2710,2836,3362,3861,2410,2165,3363,3324,3583,3073,2573,1464,3200,1042,2937,844,2702,3413,2874,3249,3243,3123,3113,2208,2840,3626,3085,3992,2275,1551])]
private def n3_6 : LNR := [(85004,[3150,2204,2615,3214,2446,2868,2728,2737,2074,2720,3322,2762,2466,2787,2816,2615,2558,3010,2590,2873,2385,2923,3073,2227,2682,3159,2607,1976,2668,2404,2409,1936]),(86626,[2754,3420,2677,3267,3078,3839,1658,2972,3820,2504,1822,2955,3228,2953,2235,1963,1589,3652,3488,3815,2071,1747,3095,2660,2135,2389,3351,1870,1192,1913,2850,3664]),(89991,[2150,2540,2386,2266,3177,108,1941,3619,3382,3487,3450,2521,3320,2880,2933,3572,2332,2601,1934,3061,3327,2527,4963,3284,2656,3236,2196,2758,2679,2900,2639,3166]),(89095,[2222,3039,2642,1285,1007,3275,3287,1690,2109,2579,2355,3268,3524,3771,3803,3475,3324,2722,3555,2594,1990,3738,3700,2933,2050,1549,3796,3020,2403,3126,2906,2358]),(85261,[3571,2458,2377,3290,3350,1658,2651,1760,3510,1326,1960,2148,2021,2765,4939,3262,2650,3210,2087,2737,3419,3465,1165,3752,3415,2474,2417,2422,1722,2563,2072,2645]),(75418,[1919,2784,2633,2521,1305,2397,1156,1940,1919,3635,1336,2997,2794,1807,2372,1921,2093,2834,3078,1595,2901,2609,1840,2994,2439,3629,1045,3285,1946,3176,2674,1844]),(87515,[3403,4239,2945,2143,2650,4221,2218,2581,3639,2764,4022,1384,2017,2855,3120,1518,2781,1033,2071,2972,3339,2540,3201,2263,3005,2325,2431,3300,2141,3613,2620,2161]),(85794,[3377,1742,3132,2689,3713,3417,3031,2563,1996,3080,2771,3400,1859,2245,1743,3307,3744,2032,1944,962,2923,2193,3334,3883,2969,2122,3243,3494,1675,1116,3147,2948])]
private def n3_7 : LNR := [(84694,[2872,1805,2691,2914,2781,2680,3001,2761,2471,2536,3260,2656,2775,2847,2623,2733,2394,2603,2853,2933,2623,2662,2545,2229,2646,3350,3000,1996,2383,2782,2513,1776]),(93261,[2385,3267,3248,2633,2307,3191,2779,3497,1983,3511,3219,3471,1543,3192,2344,3329,3016,3829,2231,4956,4072,2366,1579,2891,1918,2847,2638,4094,3482,2266,2992,2185]),(89063,[2488,2122,1539,1849,3596,768,2353,3606,3069,3976,3069,3044,3083,3016,3692,2873,1463,2325,1815,2942,3558,3157,4221,2631,2472,3251,2561,2890,2587,2302,2752,3993]),(88530,[1916,2858,2210,1893,1112,2930,2489,1725,1902,2035,3119,2482,3063,4455,2710,3590,3155,2877,4054,2001,3480,3405,3929,3237,2931,1683,3913,2643,2693,2869,2490,2681]),(84331,[2966,2705,2769,2605,3032,2235,2833,2574,3132,1208,1995,2085,2289,1943,4698,2852,3212,3606,1914,2894,2734,3336,1490,3114,3899,2259,2941,3156,1401,2349,1539,2566]),(88854,[1199,2796,2989,3612,3169,2203,3984,2270,3430,2988,3721,2596,3138,1778,2808,1466,2549,3691,2830,1253,3217,2148,2057,1509,2743,2143,3890,3220,3511,2880,3692,3374]),(83378,[3050,3134,3116,3080,3187,912,2557,2297,1519,1933,1732,2215,2657,2978,1887,1860,4020,1975,3118,3905,1045,2851,3114,1770,2989,2449,2960,2834,3639,2194,3530,2871])]
private def n3_8 : LNR := [(83836,[2693,2776,2872,2500,2414,2928,3170,2522,2692,2573,2757,2600,2494,2656,2406,2937,3059,3087,2184,2549,2332,2203,3148,2100,2718,3148,2668,2131,2364,3029,2319,1807]),(91361,[3086,3972,2373,3440,3429,3778,1917,2989,3998,2883,2814,4291,4043,2693,1706,2090,2313,4351,3562,3716,1516,2521,2662,3113,2162,2239,2830,1734,2093,1560,2460,3027]),(86896,[3398,1321,1539,2004,2365,2935,4569,3440,3693,3358,1493,2208,1882,1592,2761,2835,3096,2017,3894,3422,2893,2683,2924,2816,2403,2350,1973,1934,3689,3318,2360,3731]),(86387,[3339,2162,1983,3236,931,2957,4259,3843,3694,2794,2207,2261,2094,2052,2509,2944,2987,2006,3660,2819,3050,3005,2367,2946,2170,2316,1777,1396,3247,3192,2027,4157]),(77450,[2050,1887,1253,2951,1178,2684,1217,2026,2760,3750,1459,3140,3472,2748,2976,1676,3384,2615,2955,1816,2700,2493,1378,2604,2683,3379,842,3350,2290,2751,3370,1613]),(86286,[915,2781,3618,2096,3964,4018,2710,2947,2217,2223,3397,2251,2603,3541,3451,3076,1814,2131,2505,1763,1193,2436,1905,3497,2784,3673,1583,2239,4520,2717,2214,3504])]
private def n3_9 : LNR := [(87308,[3032,2467,3026,3603,2452,2818,3255,2556,1988,2914,2755,2530,2637,2793,2873,2498,1971,2663,2611,3084,2574,2677,2969,2837,2598,3194,2781,2218,2640,2813,3167,2314]),(84809,[3053,3703,1715,3009,3044,3193,1995,3236,4098,1848,2445,3389,2500,3600,1644,1929,1894,3995,3242,2978,1128,1309,3535,2740,2174,2574,3119,1958,1511,2314,2656,3281]),(81799,[2653,1880,1601,2607,2298,2535,4779,3639,3252,2207,1955,2452,1623,1557,2082,3110,2439,2125,4386,2889,3278,2599,2653,2793,1829,1895,1189,2274,3141,2742,2003,3334]),(84980,[2475,2732,3122,3065,3788,2118,2679,1823,2422,1524,1236,1935,2569,2248,3878,2437,2572,4102,2489,3299,3283,3472,2308,3681,4173,1875,2042,3052,1697,2975,1331,2578]),(81603,[2412,3628,3344,2646,3161,922,2848,2677,1665,2117,2400,2003,3429,3309,925,2423,3875,944,2607,3454,1648,3500,1839,2186,3188,2790,3010,2339,2890,2328,2343,2753])]
private def n3_10 : LNR := [(84899,[2592,2650,2736,2778,2298,2879,3467,2149,2546,2874,3165,3061,3006,2768,2741,3030,2212,2233,2632,3143,2456,2384,2295,2297,2635,3312,2721,2395,2245,2565,2403,2231]),(84036,[1859,2197,2903,2442,3425,3571,1494,2837,4178,2390,2497,3378,2805,3393,1921,1245,2255,3529,3381,3672,1741,1757,2844,3014,2361,2216,3359,1888,966,2114,2674,3730]),(94643,[2879,2888,2278,1121,2048,3434,2855,1923,1458,1836,2737,3429,3516,3997,3105,3406,2482,3338,4429,2365,2689,3860,3522,3660,2756,2185,4252,3136,2723,3918,3897,2521]),(86699,[3685,1582,4165,3643,2901,3139,2742,2508,2398,3436,2674,2784,3606,2288,1562,3918,3435,2209,1617,1398,2493,2072,2689,4730,2140,1357,2943,2825,2110,2083,3049,2518])]
private def n3_11 : LNR := [(87344,[2979,2151,2694,2965,3025,2908,3025,3078,2620,3065,2805,2725,2711,3080,2799,2999,2589,2783,2810,2690,2387,2384,2771,2278,3061,3268,2731,2217,2450,3186,2467,1643]),(92767,[2593,2798,1986,1418,3629,1190,2338,4205,2762,3605,3724,3222,3610,1813,3447,3074,2674,2761,2443,2539,3291,3263,4391,2954,3052,4090,2440,2940,2404,1685,2720,3706]),(85684,[2994,3642,2311,2791,2584,3578,1897,3755,3103,1657,4162,2145,2436,1695,2501,1697,1791,1474,2028,3239,2670,3297,3532,2677,2554,1596,2683,4090,2769,3926,3124,1286])]
private def n3_12 : LNR := [(85795,[2745,2198,3001,3440,2829,2616,2505,2616,2294,3162,2873,2495,2016,2625,2942,2725,2724,2668,3061,2645,2677,3294,3085,2445,2062,2942,2888,2036,2474,2835,2608,2269]),(74568,[2213,2852,1404,2594,1627,2600,744,2072,2506,2572,1097,3060,3134,1730,2470,2509,2984,2583,2395,1510,2821,2214,2046,2248,2011,3602,1403,2713,2640,3044,3206,1964])]
private def n3_13 : LNR := [(84335,[2854,1812,3108,3085,2642,2722,2403,2568,2085,2789,2899,2661,2260,3145,3001,2523,2300,2405,2707,2868,3197,2955,2716,2109,2300,2910,2806,2147,2310,2920,2547,2581])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 32 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2693 232071968 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2693 232071968 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 4194304 2693 232071968 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,3,4,5,6,7,8,10,11,12,13,15,16]
private def cSh4 : List (List Nat) := [[11,0,1,0,2,3,4,5,7,8,9,10,7,11],[0,11,1,1,6,2,3,4,11,7,8,9,8,7],[1,1,11,0,4,5,6,2,9,10,11,7,10,9],[0,1,0,11,3,4,5,6,8,9,10,11,11,10],[2,6,4,3,11,0,1,1,2,3,4,5,7,8],[3,2,5,4,0,11,0,1,6,2,3,4,11,7],[4,3,6,5,1,0,11,0,5,6,2,3,10,11],[5,4,2,6,1,1,0,11,4,5,6,2,9,10],[7,11,9,8,2,6,5,4,11,0,1,1,2,3],[8,7,10,9,3,2,6,5,0,11,0,1,6,2],[9,8,11,10,4,3,2,6,1,0,11,0,5,6],[10,9,7,11,5,4,3,2,1,1,0,11,4,5],[7,8,10,11,7,11,10,9,2,6,5,4,11,0],[11,7,9,10,8,7,11,10,3,2,6,5,0,11]]
private def cU4 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(5,8,13,20000),(2,11,12,20000),(2,11,12,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(7,10,12,20000),(2,10,13,20000),(2,10,13,20000),(7,10,12,20000),(2,9,11,20000),(2,9,11,20000),(6,11,12,20000),(2,11,12,20000),(2,11,12,20000),(6,11,12,20000),(2,10,13,20000),(2,10,13,20000)],[(3,8,10,20000),(3,8,10,20000),(5,8,12,20000),(5,8,12,20000),(6,8,13,20000),(6,8,13,20000),(7,11,12,20000),(7,11,12,20000),(4,9,12,20000),(4,10,13,20000),(4,9,12,20000),(4,10,13,20000),(4,9,12,20000),(2,11,13,20000),(2,11,13,20000),(4,9,12,20000),(3,8,10,20000),(3,8,10,20000),(4,10,13,20000),(1,10,12,20000),(3,8,12,20000),(3,8,12,20000),(1,10,12,20000),(4,10,13,20000),(7,11,12,20000),(2,11,13,20000),(2,11,13,20000),(7,11,12,20000),(5,8,12,20000),(6,8,13,20000),(3,8,12,20000),(3,8,12,20000),(5,8,12,20000),(6,8,13,20000)],[(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(6,10,13,20000),(6,10,13,20000),(4,11,12,20000),(5,11,13,20000),(5,11,13,20000),(4,11,12,20000),(7,8,12,20000),(2,8,13,20000),(2,8,13,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(6,10,13,20000),(6,10,13,20000)],[(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(7,9,12,20000),(7,9,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,12,20000),(7,9,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(23943,[834,1089,1095,1262,818,1063,762,889,848,1024,813,905,922,906,1004,1078,851,818,1122,906,668,899,675,878,815,999]),(25399,[917,1078,935,388,1244,1054,789,628,861,1207,1203,1197,1188,682,1793,410,624,1143,1162,906,951,610,1059,1122,773,1475]),(24603,[688,1117,413,765,950,1183,830,1091,311,751,1211,769,1233,1402,602,1223,596,1109,588,1087,701,1238,1030,881,1529,1305]),(23827,[991,1019,601,335,1219,1013,707,296,797,1441,1060,1051,1049,663,1489,402,921,717,1003,750,988,941,984,1055,847,1488]),(24271,[972,1270,1079,1178,427,1047,867,761,1005,498,585,1174,872,951,459,412,766,1280,1113,211,1439,1028,1300,1588,1015,974]),(26503,[622,649,1065,1075,1661,1214,865,1386,1619,742,517,1245,869,1100,1104,1090,1058,1319,630,558,1030,1254,773,666,995,1397]),(24632,[1032,1582,842,861,1474,1140,1147,1511,766,1123,831,1181,970,1252,833,497,989,600,548,991,1023,996,763,1063,463,154]),(23109,[1163,382,1350,947,1249,944,1101,213,854,727,972,1326,219,1357,786,995,657,428,870,1226,1211,615,1061,733,1046,677]),(22722,[1028,425,1116,567,376,1151,667,1487,1335,1139,1034,794,889,305,676,705,703,1060,630,1428,657,1235,1188,831,607,689]),(23630,[1274,429,971,1242,673,260,1209,1286,532,1234,423,718,1245,1089,1239,775,1130,749,552,784,1032,655,1087,705,1250,1087]),(25987,[1421,1333,1030,750,898,546,1435,625,1064,612,510,1396,1185,293,964,1363,1382,907,915,1340,648,1242,736,1195,1363,834]),(26082,[1616,1146,614,763,746,921,947,902,1551,900,1023,517,1049,1579,761,868,1266,1281,1580,1378,1222,657,418,429,921,1027]),(23690,[1214,426,1227,733,582,1010,465,1633,988,854,1504,965,699,351,822,585,1018,857,945,1196,829,1524,977,684,828,774]),(29075,[938,860,1521,948,1113,1064,1183,1100,1014,1741,1524,1133,1045,1091,894,1466,1068,1574,1380,623,656,687,1259,1255,1366,572])]
private def n4_1 : LNR := [(23713,[947,1060,1037,1091,775,916,744,871,897,870,944,928,592,1059,1057,1024,1018,816,1123,709,689,869,784,869,966,1058]),(25239,[836,971,517,1066,1212,1326,1046,1039,493,777,1330,1007,1105,1422,569,1126,389,1046,535,1160,591,1086,766,972,1409,1443]),(23858,[744,868,428,803,1054,1398,866,839,322,699,1126,901,1345,1564,609,1079,570,933,607,1060,535,1321,772,1003,1333,1079]),(26355,[1093,1161,73,1578,1056,584,608,926,923,1010,1186,1132,819,821,1106,1619,1061,977,1041,1105,1337,1148,1775,870,504,842]),(24869,[1124,977,1023,1292,346,1294,1102,689,1144,483,569,1004,892,1148,646,533,711,1442,869,585,1389,961,1337,1700,675,934]),(27277,[889,911,1346,1063,1648,1142,643,1280,1630,724,378,1343,1136,887,956,1140,1109,1094,731,726,996,1323,1032,664,873,1613]),(24150,[1194,1685,1007,890,1480,1096,1079,1494,606,1133,799,792,941,1113,803,621,1205,469,615,675,1160,883,793,839,564,214]),(27944,[848,895,1294,1247,1354,1012,889,785,1075,1770,1174,775,1076,1207,807,646,1314,1498,1411,948,416,962,1473,1100,1488,480]),(21632,[696,366,969,737,607,833,432,1479,966,919,1268,1142,956,245,477,696,1151,1122,726,1210,596,1060,720,1005,505,749]),(23384,[942,227,1027,1128,432,442,1389,1236,253,1415,198,888,1293,1028,1353,927,1058,897,825,948,1005,819,1096,665,824,1069]),(25022,[1543,1154,939,848,840,649,1439,665,1091,615,606,1413,1243,245,1069,1381,892,963,993,1101,612,1070,475,1137,1583,456]),(24174,[864,345,930,1050,486,479,1526,1508,374,1474,225,742,1099,1099,1310,1073,950,1134,880,667,1304,771,896,782,1074,1132]),(23219,[847,605,966,767,405,899,928,1486,1401,865,1590,872,479,391,1016,532,1044,889,222,1302,732,1095,1116,885,1058,827])]
private def n4_2 : LNR := [(23801,[935,1062,1099,1089,875,919,739,932,981,815,937,781,832,970,1115,1183,764,795,1148,700,732,944,815,793,836,1010]),(24300,[1014,912,737,246,1237,1108,672,462,820,1357,1240,1082,1246,662,1488,564,859,874,1044,523,1195,728,795,1221,899,1315]),(25449,[1103,1902,1076,837,1309,1172,1137,1633,662,1074,802,929,705,1329,1019,524,1133,585,697,1005,977,928,1139,916,497,359]),(23022,[755,665,1569,586,1130,866,1203,266,900,834,1138,1252,466,1132,381,1194,910,527,730,1176,1423,683,959,586,863,828]),(26647,[777,1176,235,1336,970,768,743,872,826,1151,1092,1132,886,669,1209,1635,1185,949,1134,1267,1605,1230,1444,855,645,856]),(24366,[800,1139,955,1429,361,1236,1153,697,1046,595,581,1110,980,1037,417,402,905,1129,1109,394,1259,1025,1134,1630,711,1132]),(26277,[1509,1430,908,888,792,621,1320,756,1041,787,587,1644,1065,525,1202,1113,737,875,1034,1277,597,1258,736,1248,1577,750]),(25794,[1079,856,565,748,771,982,1261,854,1577,731,1157,613,1009,1513,955,679,1215,1284,1617,1379,1091,822,535,551,997,953]),(28172,[775,1087,1523,1220,1067,973,897,866,664,1626,1431,964,710,1136,1079,926,1478,1787,1270,852,568,1070,1070,1064,1375,694]),(22152,[1084,522,1000,791,419,994,531,1362,1275,944,1508,1012,794,193,607,460,979,1042,566,1257,514,1112,953,750,615,868]),(25329,[1363,874,518,709,772,1086,799,1056,1513,938,770,820,997,1406,620,882,1140,1011,1701,1543,1099,276,507,876,1018,1035]),(25317,[1410,1360,968,872,1164,304,1366,734,1111,443,633,1288,1188,317,926,1339,988,937,803,1304,481,1132,676,1461,1339,773])]
private def n4_3 : LNR := [(23918,[907,1122,1101,1132,827,895,615,842,990,948,855,687,926,980,1013,1173,1013,717,1027,781,858,987,723,976,905,918]),(26833,[877,652,1115,1147,1658,1204,889,1368,1635,685,608,1296,714,1014,1274,1062,1097,1226,688,490,946,1290,842,531,1192,1333]),(25064,[969,1720,928,951,1322,1236,1221,1658,665,1090,881,1030,829,1068,1060,512,1056,545,722,1032,1015,722,847,933,649,403]),(23374,[965,578,1318,939,1196,933,1213,438,906,1111,929,1204,171,996,414,1116,882,407,767,1258,1313,556,939,776,1152,897]),(26844,[979,908,241,1335,1073,716,930,968,863,972,1337,1041,662,837,1194,1619,1262,1091,1177,1175,1414,1300,1440,1042,398,870]),(23832,[1079,297,1112,1149,607,318,1210,1198,324,1322,310,1004,1369,1140,1238,836,1033,981,789,908,1110,937,933,658,871,1099]),(26329,[1455,1345,1065,626,751,794,1220,750,944,617,679,1408,1124,425,1270,1438,877,1198,1046,1201,919,1184,839,1055,1567,532]),(25294,[1221,1141,502,983,834,921,961,850,1406,802,857,589,1149,1271,771,703,1336,1527,1300,1439,1106,396,588,439,1109,1093]),(29619,[1069,1107,1707,1325,1145,1118,949,797,1007,1611,1490,1042,1272,1243,873,931,1184,1485,1328,955,602,1026,1457,1031,1209,656]),(27852,[526,1103,1461,923,1260,510,1054,939,1058,1611,1268,1079,986,1348,770,914,1299,1461,1356,1050,210,1081,1273,1395,1134,783]),(24332,[971,924,561,998,740,1214,1268,791,1369,724,1005,750,1135,1230,800,575,1096,1181,1770,1355,712,681,533,247,627,1075])]
private def n4_4 : LNR := [(24821,[878,819,1123,984,844,1141,712,881,1083,917,835,782,1032,1028,1207,1156,906,849,952,1081,1024,1007,827,1195,883,675]),(24324,[1137,997,845,377,1493,1191,1058,463,754,1302,1079,500,983,414,1366,685,690,1206,850,789,1126,808,862,1194,725,1430]),(24593,[767,710,487,728,1000,1505,972,993,463,571,1275,871,1521,1347,510,1208,1025,696,671,890,610,1149,1110,983,1406,1125]),(26602,[1196,838,643,847,930,1612,972,1156,534,882,1183,753,1420,1347,485,1304,1050,532,801,1103,789,1132,1064,1083,1470,1476]),(25077,[602,964,874,1395,423,1381,1575,742,1187,637,856,1056,1013,808,704,348,919,864,1430,544,1382,1197,1128,1236,754,1058]),(27019,[697,777,1104,937,1347,1291,1049,1674,1474,1257,654,1298,847,988,946,1476,700,1441,897,376,1165,957,710,633,1113,1211]),(24609,[791,1665,847,994,1152,1133,1240,1526,860,927,1029,1064,897,1013,1214,379,1104,601,332,1080,1057,627,909,856,979,333]),(23379,[744,655,1344,1040,1352,894,1158,651,864,863,713,1037,371,889,371,1052,744,494,1212,1480,1063,328,1030,900,998,1132]),(22614,[1121,400,1193,1049,690,552,540,1530,987,897,1652,1054,928,431,526,634,916,1047,581,1110,653,1167,562,970,418,1006]),(23341,[1179,375,1071,1014,568,272,1305,1207,472,1112,295,835,1399,1117,1465,808,889,895,833,771,948,727,1180,545,1045,1014])]
private def n4_5 : LNR := [(24338,[727,996,1051,1112,793,951,767,845,1055,1058,917,731,962,1010,1121,1158,937,752,883,981,890,1009,626,1191,933,882]),(24347,[1170,793,671,371,1500,1166,957,393,917,1213,1101,634,1089,629,1541,608,750,920,981,740,897,767,1145,1325,761,1308]),(25744,[1037,983,685,598,860,1514,865,1146,309,704,1029,921,1170,1417,605,1381,1020,768,882,983,544,1283,1130,1114,1408,1388]),(25811,[1051,993,152,1274,968,740,980,1071,941,1193,1243,1029,599,827,1083,1858,769,1109,1121,835,1276,998,1452,879,643,727]),(24175,[699,1264,843,1209,454,1068,1050,749,1166,749,613,950,923,780,358,478,972,1080,1019,435,1370,890,1399,1520,1075,1062]),(28005,[810,761,1166,1290,1532,1416,851,1452,1612,972,656,1458,1239,839,1024,1238,1064,959,844,680,1078,1009,891,722,943,1499]),(25122,[838,1756,950,769,1341,908,1375,1526,779,1043,831,1118,785,1249,1084,518,1194,523,800,984,735,952,1001,1089,455,519]),(28412,[982,807,1459,1347,1403,837,969,785,1116,1681,1351,820,1410,1292,740,756,1006,1377,1291,845,692,1266,1355,982,1447,396]),(23189,[1169,583,1040,661,393,861,543,1681,1271,1235,1280,818,700,331,661,606,827,951,685,1280,777,1192,1049,781,788,1026])]
private def n4_6 : LNR := [(24666,[800,947,1135,1096,863,910,748,989,1096,853,1014,729,900,1154,1249,1131,845,686,1004,949,847,944,830,1141,946,860]),(24318,[1144,1023,907,158,1246,1156,920,480,911,1208,1258,652,1098,515,1526,714,673,883,1106,556,1163,755,1120,986,838,1322]),(22740,[655,680,1313,739,1163,659,1203,420,992,787,985,1140,295,1031,452,977,990,531,670,1340,1237,524,1190,696,1147,924]),(26190,[997,850,273,1653,1213,774,925,960,746,957,1146,834,824,692,1055,1511,907,1122,1092,1282,1372,1225,1428,923,491,938]),(25326,[1127,1167,859,1413,489,978,1268,872,1172,833,766,1035,747,1063,453,551,825,967,1075,338,1305,1058,1161,1714,901,1189]),(27183,[844,836,1304,1042,1412,1369,810,1389,1506,813,534,1217,957,818,1172,1059,1029,1124,859,551,1308,1417,879,437,1148,1349]),(26568,[1585,1234,833,616,745,898,1081,870,1450,702,1107,489,1029,1637,930,957,1447,1440,1278,1414,1124,716,585,465,810,1126]),(28073,[843,970,1591,1316,1144,1017,899,743,785,1710,1360,876,973,1034,814,879,1571,1556,1298,846,549,1085,1241,1096,1257,620])]
private def n4_7 : LNR := [(24226,[742,901,1012,1035,866,873,640,1047,1023,917,942,652,837,1010,1150,1062,954,851,943,949,1025,866,705,1214,1122,888]),(24875,[1034,1578,878,1015,1446,1330,1098,1645,593,1108,734,1078,1026,927,795,745,956,688,911,1085,1117,328,715,1037,524,484]),(24414,[810,723,1457,614,1336,415,1077,544,1166,866,1073,1431,515,1297,463,1186,687,580,812,1323,1145,649,1165,1059,959,1062]),(26354,[866,989,282,1329,1136,797,780,1071,857,840,1157,1030,648,799,1216,1245,845,908,1515,1339,1361,1576,1527,797,691,753]),(23581,[936,995,801,1131,525,912,1324,823,998,801,689,840,675,1005,329,695,694,1449,869,229,1223,1109,1142,1571,789,1027]),(25518,[1193,1303,941,822,897,666,1388,698,907,565,692,1498,1264,0,1171,1339,1054,1117,964,1277,734,1093,524,1187,1683,541]),(26282,[968,1345,676,881,630,1092,1367,739,1594,776,1062,593,972,1577,1127,910,1110,1501,1185,1495,977,709,679,389,887,1041])]
private def n4_8 : LNR := [(24766,[877,1030,1172,1267,954,876,854,914,1060,792,1030,545,1058,943,1162,1079,790,823,866,1015,956,920,841,1050,995,897]),(24754,[1040,798,856,377,1334,962,820,580,841,1134,1440,998,1218,528,1600,636,850,924,1202,540,1056,632,923,1299,789,1377]),(25163,[874,913,669,723,895,1447,929,1179,282,566,1321,827,1281,1332,583,1228,836,892,756,999,631,1167,1085,893,1547,1308]),(25429,[942,971,595,816,858,1283,892,1350,501,796,1301,850,1220,1217,437,1301,988,525,763,861,550,1023,1068,1198,1499,1624]),(24691,[1030,1006,1004,1295,379,1367,1246,533,960,424,545,995,868,1139,637,496,1023,1365,905,505,1208,1122,1304,1747,609,979]),(26387,[765,707,1232,987,1728,1218,758,1341,1608,625,479,1284,762,1016,1200,1193,1054,1412,611,405,1029,1394,827,481,928,1343])]
private def n4_9 : LNR := [(23691,[635,1084,1083,1102,777,933,836,858,1011,894,983,661,903,967,1169,1107,717,780,913,929,831,945,756,949,963,905]),(24458,[1077,861,867,340,1386,1097,1031,477,761,1201,1325,591,1293,404,1391,634,809,1011,816,716,1343,719,907,1181,876,1344]),(26270,[823,931,685,765,855,1586,1019,1110,392,509,1156,1058,1463,1444,772,1257,1011,755,662,1235,600,1065,1227,1058,1326,1506]),(26133,[1018,962,63,1581,1147,739,854,937,1112,946,1175,952,600,715,1290,1468,1079,977,1132,1154,1111,1038,1730,850,598,905]),(24291,[1139,1300,1023,1325,393,977,1077,943,803,558,795,899,658,993,444,528,911,1089,1355,62,1405,1023,1142,1526,861,1062])]
private def n4_10 : LNR := [(24897,[740,1047,1213,1056,894,859,821,912,1106,915,950,573,1073,1065,1024,1214,871,782,924,1081,998,947,869,1144,913,906]),(25855,[1276,895,938,376,1399,1127,946,641,762,1370,1194,694,1058,628,1541,590,679,997,1132,915,1199,968,844,1406,769,1511]),(22131,[883,524,1418,698,1328,731,1229,418,792,444,1091,1297,182,1199,758,1096,812,488,1141,869,961,479,1024,576,911,782]),(24440,[866,1183,154,1414,1096,559,581,672,882,968,1268,1069,1039,705,981,1445,838,881,1053,841,1297,1147,1685,407,731,678])]
private def n4_11 : LNR := [(24295,[784,771,1085,931,927,854,803,950,1147,834,936,599,997,1127,1165,1125,950,819,858,938,921,974,920,1186,961,733]),(23232,[742,1856,812,775,1338,1156,891,1459,460,974,936,946,824,1065,878,547,992,848,423,879,1312,666,718,845,810,80]),(24279,[503,748,1641,1064,1258,698,1161,571,672,872,1124,1169,670,1103,454,904,467,685,945,1650,1501,772,839,748,966,1094])]
private def n4_12 : LNR := [(24600,[806,1139,1109,931,678,1091,938,863,1059,1059,927,1007,1235,951,1004,1131,704,776,976,991,831,919,1047,762,716,950]),(26318,[1474,1140,774,704,1182,1249,750,477,815,1651,1223,947,776,819,1599,578,547,922,836,856,1221,908,810,1243,1010,1807])]
private def n4_13 : LNR := [(24305,[659,908,912,776,755,859,647,871,1034,1006,898,1115,1002,1132,1051,1076,1162,756,1032,930,959,955,774,1160,925,951])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 768 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 589824 960 23961600 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 589824 960 23961600 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 589824 960 23961600 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,2,4,5,6,7,8,10,11,12,13,15,16]
private def cSh5 : List (List Nat) := [[11,0,1,0,2,3,4,5,7,8,9,10,7,11],[0,11,0,1,6,2,3,4,11,7,8,9,8,7],[1,0,11,1,5,6,2,3,10,11,7,8,9,8],[0,1,1,11,3,4,5,6,8,9,10,11,11,10],[2,6,5,3,11,0,1,1,2,3,4,5,7,8],[3,2,6,4,0,11,0,1,6,2,3,4,11,7],[4,3,2,5,1,0,11,0,5,6,2,3,10,11],[5,4,3,6,1,1,0,11,4,5,6,2,9,10],[7,11,10,8,2,6,5,4,11,0,1,1,2,3],[8,7,11,9,3,2,6,5,0,11,0,1,6,2],[9,8,7,10,4,3,2,6,1,0,11,0,5,6],[10,9,8,11,5,4,3,2,1,1,0,11,4,5],[7,8,9,11,7,11,10,9,2,6,5,4,11,0],[11,7,8,10,8,7,11,10,3,2,6,5,0,11]]
private def cU5 : List (List (Nat × Nat × Nat × Nat)) := [[(2,8,10,20000),(2,8,10,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(2,8,10,20000),(2,8,10,20000),(5,8,13,20000),(2,10,12,20000),(2,10,12,20000),(5,8,13,20000),(4,9,13,20000),(4,9,13,20000),(7,10,12,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(6,11,12,20000),(6,11,12,20000)],[(3,9,11,20000),(3,9,11,20000),(6,8,13,20000),(6,8,13,20000),(7,11,12,20000),(7,11,12,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(2,11,12,20000),(2,11,12,20000),(4,10,13,20000),(3,9,11,20000),(3,9,11,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000),(6,8,13,20000),(6,8,13,20000)],[(6,8,12,20000),(6,8,12,20000),(7,8,13,20000),(7,8,13,20000),(4,10,12,20000),(4,11,13,20000),(4,10,12,20000),(4,11,13,20000),(5,9,12,20000),(5,9,12,20000),(4,10,12,20000),(4,10,12,20000),(4,11,13,20000),(3,8,13,20000),(3,8,13,20000),(4,11,13,20000),(7,12,12,20000),(3,9,12,20000),(3,9,12,20000),(7,12,12,20000),(6,8,12,20000),(7,8,13,20000),(3,8,13,20000),(3,8,13,20000),(6,8,12,20000),(7,8,13,20000),(5,9,12,20000),(3,9,12,20000),(3,9,12,20000),(5,9,12,20000)],[(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(7,9,12,20000),(7,10,13,20000),(7,10,13,20000),(7,9,12,20000),(4,8,13,20000),(4,8,13,20000),(7,9,12,20000),(7,9,12,20000),(7,10,13,20000),(7,10,13,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(40747,[1836,1693,1467,1391,1492,1236,1444,1491,1625,1716,1616,1427,1801,1270,1377,1366,1730,1489,1581,1838,1986,1586,1401,1809,1560,1519]),(35802,[1508,1280,1293,711,1393,956,1196,1146,1983,1456,2041,1722,1422,1632,1066,1280,1338,2176,1935,1150,843,1066,1462,1273,1733,741]),(38862,[1411,1176,1831,1572,1252,1452,1549,1246,2110,1732,1962,827,1033,2048,1340,2151,1761,1106,1154,394,2265,1763,1144,1391,1343,1849]),(38000,[1242,1770,1632,691,1526,1277,820,1320,2167,1006,1972,1470,1745,2037,1343,1080,1829,2054,1617,1290,757,1341,1752,1493,2105,664]),(36659,[1332,1949,1853,1899,1310,1653,1465,633,2118,1213,1221,1329,1057,813,2255,772,1393,1178,1296,1628,1412,785,1517,1290,1446,1842]),(41127,[1544,1660,793,1850,1767,1475,1466,1422,1534,938,1604,2266,1079,1448,1024,2615,1845,1877,1544,2120,1690,973,1913,1272,1366,2042]),(36888,[1829,935,1441,981,1964,916,1626,766,910,1491,922,1598,1148,1827,1938,1355,863,1991,843,1634,1766,1972,1851,1535,1123,1663]),(39557,[929,1558,1453,1684,1865,1250,1365,2695,1757,1366,1638,1008,1565,767,1888,1844,672,1683,1168,1287,1469,1305,2050,2269,1406,1616]),(41558,[1565,2410,1835,1315,1455,2122,1939,1873,1112,1511,1637,1207,1610,1216,1715,1522,1998,2566,1453,1275,1214,2133,1156,1143,934,1642]),(37120,[985,1474,1304,1428,1716,1950,1671,1401,1144,2407,719,1437,1876,1749,390,1230,1180,1565,1668,1397,1158,887,1066,1699,1427,2192]),(38995,[1680,695,1254,1625,1220,1553,1478,1977,929,1989,2136,2317,1706,1538,1649,952,2314,1144,1131,1224,1233,1194,1852,1358,1130,1717]),(43913,[1854,755,1299,2188,2146,2379,1956,1250,2002,1489,1381,758,1759,1849,2122,1472,1863,1609,2294,1839,1309,1890,1804,1846,1724,1076]),(41219,[1644,2133,1979,1635,1324,1933,2219,2012,790,1490,2020,1362,1266,1422,1574,1514,1809,2607,1346,1764,1271,1813,726,1171,1138,1257]),(38049,[1794,1792,1433,2538,892,1010,1148,1673,1850,1614,485,2050,1845,1459,1077,1509,1303,1193,1569,1124,1257,2356,1696,885,1375,1122])]
private def n5_1 : LNR := [(39839,[1746,1566,1320,1357,1366,1189,1458,1568,1433,1550,1449,1354,1824,1230,1547,1563,1769,1456,1568,1523,2001,1539,1388,1718,1867,1490]),(38561,[1469,1564,1691,737,1150,1331,900,1252,2116,1016,2024,1644,1257,2078,1431,1080,1297,2243,2102,1342,1072,1300,1599,1907,2080,879]),(42334,[1946,1947,2395,1635,1825,1540,1616,1130,2168,1838,2239,1242,1815,2023,1100,2236,1358,1027,1096,707,1830,1556,1353,1373,1451,1888]),(38133,[1072,1426,1105,1590,1934,1844,1170,1209,980,1605,2322,1692,1537,885,1421,1366,751,985,1997,1708,1609,2323,1319,922,1681,1680]),(36269,[1194,1558,1615,1960,1500,1463,1797,978,1947,1336,1206,1467,1040,1043,2305,790,1553,1201,934,1560,1623,687,1281,853,1845,1533]),(40119,[1468,1159,956,1648,1505,1728,1303,1625,1503,725,1343,1894,813,1709,1157,2498,2142,1708,1423,2166,1574,1270,1876,1103,1830,1993]),(38964,[1748,1414,1770,741,2154,1079,1548,844,992,1687,938,1772,1075,1953,1922,1465,1163,1639,813,2007,1857,2094,1953,1868,1046,1422]),(37950,[2237,1745,1325,2740,1017,1203,986,1450,1477,1997,1011,1506,1186,1461,1059,1460,1117,1497,1479,1415,1171,1941,1643,1643,1192,992]),(40390,[1426,1850,1477,1529,1505,2019,2253,2113,1151,1485,1417,1877,1169,1054,1562,1549,1800,2687,1467,689,1800,1908,1021,1045,1200,1337]),(38024,[697,1704,1191,1323,1518,2084,1637,1560,1007,2041,889,1214,1550,2214,938,1175,1449,1483,1419,1134,1301,1092,1305,2004,2080,2015]),(40263,[2026,990,1485,1359,1558,1709,1344,2180,1369,1756,2077,2261,1446,1184,1591,744,2267,841,1459,1378,1028,1170,1990,2158,937,1956]),(37009,[848,1532,1324,1274,1560,1743,1425,1453,1076,2341,620,1273,2036,1952,803,1389,1591,1484,1504,1594,805,1178,816,1637,1626,2125]),(42826,[1247,1703,1918,1730,1387,2286,2033,2072,1276,1828,1772,1513,1581,1207,1546,1291,1811,3040,1137,1206,2049,1939,1443,1036,1469,1306])]
private def n5_2 : LNR := [(41034,[1896,1558,1522,1432,1529,1230,1393,1856,1407,1904,1608,1423,1504,1395,1554,1622,1494,1532,1743,1695,1707,1418,1532,1373,1944,1763]),(40463,[1401,1398,2088,1538,1612,1293,1436,1199,2394,1866,2053,1426,1333,1810,1009,2246,1872,1035,980,780,1892,2026,1044,1434,1361,1937]),(36318,[583,1395,1331,1501,1297,974,1458,2354,1450,1120,1417,440,1925,984,1968,2019,1051,1603,1103,1522,1348,1398,1939,1686,1108,1344]),(38105,[1142,1215,1488,1323,1617,2006,1226,1178,1044,1053,2141,1767,1691,796,1382,1317,1136,854,2024,1849,1659,2438,1172,1319,1685,1583]),(36682,[1406,1946,1518,1797,1482,1666,1584,1022,2007,1341,1196,1531,1135,953,2383,845,1177,1062,1073,1530,1518,608,1282,1052,1636,1932]),(40157,[1579,1751,632,1733,1597,1755,1450,1184,1513,767,1559,1731,906,1432,1088,2416,2034,1854,1638,2200,1454,1047,1964,1565,1311,1997]),(43515,[1428,1210,1114,2199,2244,1366,2608,1507,1806,1636,1372,1289,1907,2123,2216,1554,2091,1516,2318,1572,1320,1719,1352,1425,1718,905]),(36968,[2187,2083,1608,2123,1179,1575,997,1498,1163,1475,707,1503,1306,1440,1085,1580,1497,908,1482,1226,1282,1864,1694,1512,1568,426]),(41692,[1717,2452,1865,1370,1352,2058,2158,2106,1445,1579,1702,1599,1350,1088,1456,1316,1737,2593,1280,1300,1157,2060,1257,1046,1025,1624]),(36885,[869,1467,1048,1267,1800,1920,1225,1206,808,2163,904,1172,2027,1986,846,1286,1668,1633,1477,1257,1077,1180,1046,1775,1578,2200]),(40591,[1602,618,1601,1576,1227,1716,1685,1928,1153,2127,2383,2333,1679,1513,1616,840,2311,1019,950,1468,1413,1076,2335,2015,1130,1277]),(36610,[1060,1325,1431,1107,2122,2001,1621,1714,1032,1715,599,1387,1558,1683,591,1333,1394,1232,1533,1213,1224,962,887,2194,1860,1832])]
private def n5_3 : LNR := [(41286,[1753,1771,1208,1343,1544,1392,1566,2021,1534,1695,1593,1601,1550,1662,1681,1457,1498,1449,1382,1724,1700,1696,1323,1563,1922,1658]),(41297,[1404,1772,954,1525,1696,1498,1452,1304,1517,844,1589,1671,887,1668,1202,2617,2119,1742,1833,2204,1381,1041,2332,1222,1714,2109]),(38819,[1900,1426,1528,839,2166,1042,1504,678,1171,1353,1033,1630,1435,1719,1868,1146,999,1982,1009,1579,1962,2099,2041,1976,887,1847]),(35649,[847,1380,1144,1471,1333,807,1459,2129,1638,1460,1559,497,1894,737,1555,1997,981,1402,1152,1599,1645,1051,1905,1777,1037,1193]),(39048,[683,1246,1384,1716,1447,1656,1295,1248,927,1266,2580,1761,1475,1248,1401,1161,746,1061,2569,1694,2096,2311,1550,1112,1641,1774]),(38264,[926,1543,1709,1212,1970,2009,1716,1536,881,2368,829,1472,1405,1696,898,1529,1315,1271,1792,1389,939,708,1188,2229,1881,1853]),(39758,[2136,896,1405,1678,1512,1514,1419,1730,1131,1807,2183,1929,1786,1112,1379,770,2550,1188,1247,1413,962,1278,1908,2053,967,1805]),(43130,[1481,1153,1129,2117,1785,1569,2524,1210,2136,1848,1268,1337,2151,1817,2184,1481,1833,1556,2400,1924,1184,1725,1351,1451,1285,1231]),(38165,[1753,1752,1113,2520,1266,1324,1017,1581,1118,1498,768,2168,1335,1467,1490,1819,1542,1461,1576,498,1602,1984,1770,1494,1760,489]),(36727,[2089,2039,1463,1760,717,1498,951,1582,1282,1720,539,1920,1040,1625,1475,1801,1305,721,1761,1277,1379,1921,1632,1713,903,614]),(43134,[1741,1189,1610,2408,2069,1717,1632,1166,1815,1593,1445,1149,1818,1608,2355,1960,1846,1873,2009,2393,736,1796,604,1876,1456,1270])]
private def n5_4 : LNR := [(40253,[2035,1625,1306,1287,1230,1623,1685,1538,1443,1500,1445,1368,1974,1399,1540,1470,1555,1418,1589,1747,1850,1447,1523,1500,1644,1512]),(36934,[1608,1204,1424,755,1123,1322,1025,1439,2267,1592,1843,2063,1343,1732,1342,1469,1000,2101,1808,1527,1150,1012,1095,1493,1636,561]),(40281,[1639,1117,2041,1768,1234,1658,2096,929,1786,1482,2053,1566,1826,1842,1409,2452,1419,1189,856,613,1605,1644,1082,1514,1681,1780]),(41376,[1650,1079,2083,1495,1050,2301,1619,953,2068,1872,1930,1232,1424,1714,1565,2487,1542,1218,749,826,1556,1926,1579,1692,1953,1813]),(38505,[1630,1989,2030,2175,1678,1741,1320,1029,1715,991,1570,1480,1188,1174,2163,914,1464,1347,1085,1900,1424,581,993,1473,1612,1839]),(41769,[1569,1651,883,1930,1770,1459,1305,1546,2220,1002,1295,2203,1354,1671,668,2128,1746,1899,1407,2034,1700,1459,2173,1036,1410,2251]),(39999,[1366,1083,1810,1268,2053,1299,1613,935,995,1844,1166,1831,1403,1970,1741,1189,1330,2156,767,1828,2495,1876,1957,1603,1201,1220]),(36867,[844,1279,1596,1530,1621,1325,1942,2775,1535,560,1429,680,1586,1543,1317,1705,900,960,1220,1642,1533,1353,1788,1909,1152,1143]),(42318,[1408,2244,2221,1503,1350,1656,2449,2172,1624,1772,1652,1632,1092,940,871,1211,1821,2372,1578,1608,1528,2116,1226,1396,1372,1504]),(37221,[772,1809,1427,1345,1794,1900,1350,1338,780,2320,700,1315,2016,2043,789,1378,1586,1480,1811,978,1218,704,1215,1719,1324,2110])]
private def n5_5 : LNR := [(40636,[1929,1494,1574,1364,1232,1256,1498,1699,1346,1648,1501,1334,1702,1426,1593,1499,1652,1575,1760,1631,1906,1414,1588,1415,1909,1691]),(38010,[1577,1101,1694,633,1314,1711,1062,1647,2201,1298,1715,2032,1496,1923,1384,1454,1104,2037,1931,1344,1216,1005,1354,1464,1704,609]),(40733,[1845,1491,2150,1391,1123,1723,2012,1109,1982,1620,2083,1323,1181,1888,1539,2535,1446,914,1188,741,1614,1696,1168,1598,1474,1899]),(37029,[908,1362,1162,1389,1528,1505,1155,1186,1314,1432,1911,1782,1788,998,1278,1322,936,855,2004,1818,1434,2616,1044,805,1603,1894]),(37355,[1129,1617,1864,2097,1366,1755,1664,1191,1875,1272,1393,1596,930,1211,2076,683,1410,1178,1127,1552,1976,507,1514,1122,1667,1583]),(41243,[1432,1485,1020,1622,1516,1798,1570,1439,1516,721,1437,1876,863,1761,1147,2409,1943,1736,1253,2287,1273,1386,2175,1534,2104,1940]),(39112,[1796,1759,1698,719,1847,1267,1377,935,1013,1804,880,1862,1303,1884,2175,1540,1049,1436,1241,1952,1995,1857,1924,1859,624,1316]),(37760,[2050,1987,1675,2576,1604,1162,1276,1366,1072,1402,768,1767,1600,1505,906,1485,1465,1220,1608,698,1287,1897,1916,1263,1715,490]),(40564,[1562,2074,1271,1454,990,2532,1987,2004,1308,1522,1690,1264,1331,1277,1419,1145,1499,2711,1232,1281,1542,2063,1444,1278,1153,1531])]
private def n5_6 : LNR := [(41499,[1971,1729,1686,1337,1366,1418,1628,1685,1236,1584,1480,1481,1788,1458,1634,1614,1528,1541,1723,1736,1805,1382,1461,1672,1919,1637]),(38167,[1483,1668,1463,613,1332,1360,1038,1195,2309,1108,1833,1886,1985,1827,1573,1447,1289,2296,1869,1325,735,1205,1353,1446,1677,852]),(39499,[478,1263,1829,1910,1242,1080,1309,2445,1612,1491,1745,987,1851,1255,1724,1780,1196,1774,1259,1655,1919,1272,2293,1641,1300,1189]),(39001,[1127,1489,1584,1390,1917,1928,1509,1513,1006,1012,2325,1710,1566,1320,1299,1354,748,644,2131,1701,1543,2298,1568,1189,1627,1503]),(37726,[1393,1999,2104,1639,1825,1624,1525,1308,1985,1072,1182,1502,1025,1102,2289,769,1647,881,1038,1533,1530,847,1360,1197,1714,1636]),(40331,[1569,1723,960,1923,1829,1541,1334,1309,1385,959,1759,1683,1034,1605,1149,2571,2254,1919,1198,2572,1279,1144,1354,1159,1403,1716]),(44205,[1558,1234,1199,2048,2318,1898,2023,1297,2092,2043,1360,880,1498,1670,2303,1663,2032,1576,2771,1510,1458,1711,1764,1619,1539,1141]),(38767,[2055,2033,1101,2651,1278,1312,1107,1713,1182,1569,985,1996,1215,1806,1323,1418,1232,1154,1405,1008,1341,1915,1744,2021,1607,596])]
private def n5_7 : LNR := [(40552,[1847,1315,1896,1481,1507,1272,1430,1535,1429,1680,1366,1407,1854,1276,1442,1690,1644,1614,1842,1656,1738,1304,1651,1361,1651,1664]),(38494,[1978,948,1712,851,2374,1373,1767,1509,1124,1139,781,1501,960,2266,1577,1189,916,1653,949,1732,1844,2038,1745,1432,1430,1706]),(37529,[750,1819,1432,1203,1486,1085,1376,2579,1777,1460,1328,1004,1863,1056,1817,2077,1117,1051,1156,1554,1387,1393,1857,1783,862,1257]),(38868,[996,1614,1856,1717,1999,1661,1088,995,733,1083,2478,1423,1837,1197,1374,1515,1277,1140,1921,2133,1395,2208,830,1544,1374,1480]),(36510,[1426,1459,1534,2074,1211,1728,1553,994,2119,1127,933,1796,1676,1165,1786,643,1147,1072,864,1744,1718,947,1186,1019,1678,1911]),(39656,[2001,852,1222,1497,1535,1546,1529,2138,1038,1959,2439,2212,1553,1394,1651,661,2412,865,1134,1298,877,1166,2105,1676,1234,1662]),(44325,[1467,1561,1339,1897,1814,1344,2635,1514,2107,1563,1286,1439,1798,1975,2407,1559,2097,1326,2443,1786,1207,1847,1154,2008,1520,1232])]
private def n5_8 : LNR := [(40499,[1933,1579,1513,1249,1389,1462,1602,1568,1545,1540,1413,1611,2108,1248,1465,1567,1547,1471,1388,1727,1727,1472,1470,1703,1789,1413]),(35680,[1504,1034,1373,790,760,1187,737,1128,2004,1276,1733,1686,1605,1954,1581,1264,1330,2381,2046,1234,1002,1004,1314,1138,1480,1135]),(40523,[1686,1240,1970,1643,1218,1864,1708,1205,2109,1806,1901,1174,1298,1940,1169,2391,1583,1052,1156,685,2316,1646,1173,1241,1622,1727]),(43111,[1608,1873,1862,1523,977,1768,2093,1329,2216,1698,2393,1531,1457,2336,1556,2225,1205,978,1191,687,1786,1633,1602,1867,1663,2054]),(38540,[1422,1943,2148,1918,1627,1972,1022,1349,2203,1126,1019,1705,1423,1174,2325,928,1603,1081,1256,1685,1739,571,1296,880,1340,1785]),(39577,[1419,1627,692,1653,1657,1456,1568,1072,1462,680,1497,2126,963,1244,736,2696,2140,1871,1616,2058,1671,978,2031,1304,1477,1883])]
private def n5_9 : LNR := [(41388,[1778,1342,1793,1508,1299,1287,1637,1851,1313,1685,1456,1520,1762,1646,1579,1589,1510,1550,1668,1743,1910,1464,1584,1394,1893,1627]),(37546,[1509,909,1911,506,1219,1620,1180,1461,2071,1210,1797,1945,1276,1877,1491,1564,1154,1977,1802,1274,925,1122,1529,1708,1901,608]),(41972,[1929,2079,2045,1610,1677,1415,1589,944,1851,1824,2326,1328,1666,1903,1470,2367,1505,1105,1233,614,1806,1488,1115,1786,1444,1853]),(38807,[612,1258,1517,1738,1698,1720,674,1188,797,1295,2370,1772,1653,964,1698,1396,1130,1107,2204,1669,1666,2554,1206,1202,1804,1915]),(38276,[1136,1774,1874,1987,1336,1920,1609,1109,1928,944,1263,1471,1333,1729,2299,451,1583,1019,1152,1520,1885,731,1757,1061,1675,1730])]
private def n5_10 : LNR := [(41418,[1901,1710,1618,1171,1500,1310,1539,1801,1402,1491,1392,1601,1817,1458,1636,1637,1675,1383,1726,1630,1828,1539,1422,1820,1760,1651]),(36177,[1877,1334,1551,713,1262,1242,941,1391,2127,1266,2087,1543,1603,1979,1162,968,1208,1969,1875,1678,1195,867,1086,1147,1493,613]),(36979,[1095,857,1414,1840,1390,1008,1323,2803,1579,923,1490,548,1444,1269,1822,1753,753,1688,1277,1317,1575,1459,1732,1761,1118,1741]),(41436,[837,1598,1698,1525,2027,1996,1230,1599,1099,1670,2463,1951,1500,1341,1588,1584,569,781,2180,1914,1484,2224,1687,1282,2003,1606])]
private def n5_11 : LNR := [(41556,[1567,1421,1856,1453,1475,1302,1568,1871,1657,1774,1248,1706,1842,1485,1509,1773,1624,1567,1823,1679,1677,1513,1543,1239,1669,1715]),(39344,[1696,1249,1755,600,2409,830,1604,800,1478,1728,876,1825,1099,1638,2138,1425,917,2113,632,1667,1467,2317,2079,1769,1571,1662]),(35719,[799,1904,1427,1432,1408,527,1765,2127,1171,1395,1718,322,1786,973,1798,1941,1346,1168,1030,1657,1258,1172,1793,1617,1125,1060])]
private def n5_12 : LNR := [(39998,[1684,1752,1179,1534,1247,1591,1542,1299,1572,1179,1516,1314,1766,1544,1523,1262,1717,1591,1402,1547,1745,1683,1553,1925,1639,1692]),(36737,[1570,1147,1201,880,1273,899,1066,1487,2444,1455,2153,1682,1395,2133,916,1199,1024,2158,1864,1573,1801,972,903,1487,1290,765])]
private def n5_13 : LNR := [(39600,[1744,1320,1763,1470,1193,1257,1399,1534,1246,1565,1499,1208,1170,1615,1518,1445,1690,1570,1808,1576,1623,1651,1587,1550,1785,1814])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 1024 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 1048576 1520 60070400 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 1048576 1520 60070400 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 1048576 1520 60070400 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,1,3,4,6,7,8,9,10,11,12,13,15,16]
private def cSh6 : List (List Nat) := [[11,0,1,0,3,4,5,6,7,8,9,10,7,11],[0,11,1,1,2,3,4,5,11,7,8,9,8,7],[1,1,11,0,5,6,2,3,9,10,11,7,10,9],[0,1,0,11,4,5,6,2,8,9,10,11,11,10],[3,2,5,4,11,0,1,1,6,2,3,4,11,7],[4,3,6,5,0,11,0,1,5,6,2,3,10,11],[5,4,2,6,1,0,11,0,4,5,6,2,9,10],[6,5,3,2,1,1,0,11,3,4,5,6,8,9],[7,11,9,8,6,5,4,3,11,0,1,1,2,3],[8,7,10,9,2,6,5,4,0,11,0,1,6,2],[9,8,11,10,3,2,6,5,1,0,11,0,5,6],[10,9,7,11,4,3,2,6,1,1,0,11,4,5],[7,8,10,11,11,10,9,8,2,6,5,4,11,0],[11,7,9,10,7,11,10,9,3,2,6,5,0,11]]
private def cU6 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(4,5,11,20000),(4,8,13,20000),(4,8,13,20000),(4,5,11,20000),(4,5,11,20000),(5,11,12,20000),(5,11,12,20000),(4,5,11,20000),(7,9,12,20000),(7,9,12,20000),(4,8,13,20000),(1,9,12,20000),(2,11,12,20000),(2,11,12,20000),(1,9,12,20000),(4,8,13,20000),(7,9,12,20000),(1,9,12,20000),(1,9,12,20000),(7,9,12,20000),(2,10,13,20000),(2,10,13,20000),(2,9,11,20000),(2,9,11,20000),(5,11,12,20000),(2,11,12,20000),(2,11,12,20000),(5,11,12,20000),(2,10,13,20000),(2,10,13,20000)],[(3,8,10,20000),(3,8,10,20000),(4,5,10,20000),(4,9,13,20000),(4,8,12,20000),(4,9,13,20000),(4,8,12,20000),(4,5,10,20000),(4,5,10,20000),(5,8,13,20000),(5,8,13,20000),(4,5,10,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(4,9,13,20000),(2,11,13,20000),(2,11,13,20000),(4,9,13,20000),(3,8,10,20000),(3,8,10,20000),(7,10,12,20000),(3,8,12,20000),(3,8,12,20000),(7,10,12,20000),(6,11,12,20000),(2,11,13,20000),(2,11,13,20000),(6,11,12,20000),(4,8,12,20000),(5,8,13,20000),(3,8,12,20000),(3,8,12,20000),(4,8,12,20000),(5,8,13,20000)],[(6,9,13,20000),(6,9,13,20000),(7,8,13,20000),(7,8,13,20000),(4,11,13,20000),(4,11,13,20000),(5,10,13,20000),(5,10,13,20000),(4,11,13,20000),(4,11,13,20000),(7,8,13,20000),(7,8,13,20000),(6,9,13,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000)],[(7,8,12,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,12,20000),(7,8,12,20000),(4,11,12,20000),(4,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(109572,[5611,4123,3535,3761,4162,4744,3280,4812,4276,4695,4529,3828,4554,3698,4257,4962,3585,4421,4310,5203,4190,3711,4474,3642,3794,3415]),(106154,[3723,6016,5461,5699,3661,3235,4385,2938,4175,2214,4329,2443,6130,4574,4846,5648,2256,5529,2657,3095,3091,2810,4938,4991,2620,4690]),(95126,[2730,1928,2522,2323,3491,3753,6215,3825,4952,1608,5775,3682,3392,2675,3915,4130,4733,4313,1692,5629,3416,4477,3037,4732,3832,2349]),(106039,[4007,6293,4772,5556,3892,3507,4284,3620,4515,2434,5357,2188,3581,5484,4974,5706,2796,5289,3895,2309,2903,2226,4274,5660,2428,4089]),(98006,[4675,3469,3536,4957,2741,3410,3031,4545,2257,3019,2719,2916,2415,2309,5887,4187,4855,2575,5582,5082,1001,4619,2921,3724,4711,6863]),(113362,[1785,5573,2193,4811,6315,4769,3840,2352,4242,3654,5742,4456,4352,4956,3945,5675,3057,3021,4758,5518,5669,5817,3233,2632,5606,5391]),(105963,[5413,3187,4070,5657,3057,4883,4294,4972,3920,3043,4530,1841,3913,6439,3389,2337,5874,4470,3390,2622,5163,4160,4627,820,5866,4026]),(119312,[3542,4041,6141,6050,2789,5155,4937,6557,5135,2988,2799,4298,5154,4818,4443,2617,2876,3499,5819,6378,5767,5802,3772,6042,4208,3685]),(109619,[5057,3177,3205,6275,6455,1761,7349,3872,3827,6299,4119,4574,4288,3411,3838,2895,3290,3516,4968,3951,3399,4163,5297,3875,2830,3928]),(109302,[3751,4557,3337,2416,5068,2229,2330,6161,2225,3412,5875,5270,5432,4675,2200,2559,4879,5375,5510,2940,3700,5133,5511,5696,4435,4626]),(97599,[4697,2018,5013,3000,2988,2778,3132,2911,3593,4562,4231,4063,4726,3829,3536,4618,3282,740,2900,2696,7176,2528,4674,4615,3848,5445]),(106589,[3305,5541,3828,2405,2608,3006,4415,3894,3304,7267,3102,5261,3067,5257,5117,3321,2576,6920,3487,4448,4570,3536,2025,4087,5702,4540]),(102165,[4026,3844,1629,5616,5690,3357,5372,3222,6119,5910,3662,4767,5232,3276,4494,1076,4141,3401,6091,2775,3490,3045,3448,3742,1458,3282]),(109605,[3767,5868,7079,2734,4933,5066,3577,1596,5257,4774,3849,4923,1639,2973,4380,2807,4684,4029,4877,4590,3456,3400,7398,3261,5654,3034])]
private def n6_1 : LNR := [(111327,[4862,3150,3699,4321,4094,4836,3281,4285,3999,5239,4229,3888,5150,4016,4522,4873,3442,4777,4645,5063,3806,4322,4337,4400,4432,3659]),(97134,[3580,2357,3847,3301,3549,3939,5461,3064,2645,1948,5593,2663,2933,2051,5395,3185,5063,5111,2341,5589,4593,4979,2817,5448,3858,1824]),(93068,[3828,2103,3608,1966,3845,3756,5393,3611,4389,1496,4711,2554,2775,2319,4638,4122,4027,5111,3201,5181,4065,5195,3015,4131,2384,1644]),(111198,[3350,2856,5755,4694,6517,5783,3744,6757,4207,4866,3012,5073,2845,2270,3369,6078,5168,5486,2070,2639,5124,4601,3429,3317,2728,5460]),(106362,[5070,4310,3330,4706,3449,2524,2839,4676,3654,2978,2797,3714,3075,3173,6631,4963,6621,2620,5317,4905,2002,3851,2791,4228,5249,6889]),(107907,[2291,5556,2274,5067,5928,4475,3065,2931,4229,2762,5749,4686,3775,5618,3996,5178,2297,2715,4159,5751,5313,6255,2718,1914,4267,4938]),(105593,[5402,2607,3904,4727,3598,6186,4606,4337,4582,3332,3639,1682,4045,6559,3834,2391,4927,4134,4206,1242,4418,5091,4159,1683,6272,4030]),(114129,[3013,4639,6049,3994,4598,4576,2531,2482,6223,5341,4194,5001,2299,4970,4498,2400,6155,4885,3422,5637,2824,4796,7349,4381,3973,3899]),(106343,[4711,3729,2111,6016,6328,1282,6412,5069,5688,6222,3973,3938,3613,3116,3977,2159,2859,3362,4809,3705,3832,3519,5673,3363,2894,3983]),(110713,[3879,4631,3212,3359,4253,2693,2847,4693,2020,2885,6415,6583,6232,3617,3134,2502,5044,5204,5411,1700,4012,6081,5349,5808,4728,4421]),(93614,[3722,2619,4496,2443,2241,3693,3157,3520,2193,5980,3812,3355,3338,4411,3601,4853,3316,76,3591,3092,6339,2490,5267,4388,2970,4651]),(108928,[3625,5092,3884,863,5496,3746,3805,4913,2624,2385,5146,4872,5436,2827,1990,3696,4533,5249,7427,3036,4353,2806,6218,5028,5454,4424]),(106959,[5046,5180,2827,5627,6897,2825,6993,3900,2928,5881,3116,5243,6110,3367,4893,2463,4606,2548,3741,4212,2944,2733,5035,2009,3088,2747])]
private def n6_2 : LNR := [(110238,[5709,4009,3528,4189,3477,4870,4504,4020,3422,4679,4132,4387,3777,4364,3777,5369,3765,4127,4328,4503,3372,4922,4471,4514,3942,4081]),(109595,[3899,5307,5538,6818,3941,2197,3890,3615,5020,2758,5892,2702,4526,5485,4357,6589,3277,5450,3540,2234,3432,2811,4658,4827,3191,3641]),(109817,[4724,3091,4200,5459,2954,5501,4765,4196,3996,5262,4666,1897,4301,5769,3946,2896,6469,3954,4402,1453,5413,4711,4250,1622,6569,3351]),(116239,[3362,4656,6470,5495,2016,4223,6258,6445,5206,3049,3580,5113,4838,4478,3390,2971,3004,2875,5669,5684,4972,4895,4159,4813,4119,4499]),(112586,[2760,3046,5498,4858,6010,6341,3739,6226,3699,5391,4099,6275,3403,2936,3418,5270,6226,5384,3261,3151,4168,3792,2767,3684,2441,4743]),(103209,[4289,3520,3253,5056,3389,2586,2763,4963,4602,2864,2900,3856,2647,2161,6675,5127,5266,3084,6059,4691,2186,2769,3358,3067,5428,6650]),(95466,[3836,3041,4715,3326,2985,3245,2356,2772,1927,5134,2751,3893,4548,4693,3529,4467,4452,878,2758,4056,6619,2303,4819,4967,3197,4199]),(105898,[2684,4435,2964,2875,2487,3591,3724,4082,4055,6930,2868,4943,4149,5358,5981,3272,2540,7209,2884,4651,4247,3735,2539,3768,5149,4778]),(107973,[4316,4823,6147,3061,4813,4630,3004,2851,5821,4092,4238,5050,1444,4699,4510,2075,4594,3961,3077,4943,2275,4327,7383,3685,3851,4303]),(107965,[5265,4267,2407,5699,7202,2353,6895,4243,3802,6289,4036,3835,5465,3827,4442,1855,3868,3291,4898,4367,3537,2758,4607,3270,1880,3607]),(104119,[3602,5033,3770,2570,2758,2457,4747,3913,4327,6534,2971,4231,3932,4566,3759,3300,2129,7012,2328,4710,4615,3696,2482,3915,5573,5189]),(94206,[4744,1772,5329,1957,3421,3516,1987,3849,3880,4845,4384,2806,5079,3792,3013,4514,2267,645,3356,3689,6023,2309,4169,5002,2994,4864])]
private def n6_3 : LNR := [(112127,[5605,4207,3181,4229,3956,4908,3539,4486,4167,5101,4946,4452,4173,4274,4067,4898,4449,4231,4559,5015,3975,3916,4174,4490,3865,3264]),(107191,[1725,6322,1806,4723,5937,4885,3453,3321,4056,2855,6114,4703,3179,4743,4034,4523,2901,1964,3237,5516,5841,5438,2854,2984,5214,4863]),(108969,[5534,2996,4163,4955,3888,5897,4159,4196,4220,3186,4354,1983,5524,6111,4027,2017,5348,4849,3703,2621,5022,3936,4225,1937,6194,3924]),(116690,[3701,5170,6198,4554,1888,4992,6086,6878,5201,3368,3396,5152,4008,4957,4121,3011,3020,2676,6172,5484,5317,4754,3937,4998,3611,4040]),(109617,[3926,3300,5360,4822,7311,6186,3175,6809,3984,3686,2453,5515,3281,2963,3632,4825,4721,5150,2467,2829,5005,3452,3127,4148,2988,4502]),(108996,[3665,4762,3091,2645,4212,2958,2813,5300,1710,3179,5422,5653,5586,3125,3817,3292,3968,5418,5259,2051,4091,6014,5945,5230,5316,4474]),(100279,[4786,1987,4127,2742,2863,3113,3208,3228,3192,4779,3318,4506,4311,5803,4499,4815,3712,972,2532,3387,5790,4127,5371,4880,2593,5638]),(103779,[3586,4663,4177,2493,2970,2750,3394,3760,4056,6224,2778,4587,3488,5874,3702,3535,2310,7628,4247,4608,4759,3541,2150,3185,4457,4857]),(112307,[3661,4684,5949,3655,4929,5676,2988,1923,5377,4545,3745,4428,3557,3797,4859,1943,4944,4408,2467,6018,2824,4112,7690,5089,4515,4524]),(114728,[4554,4262,7432,3771,4889,3970,3471,2272,6088,5339,5229,4892,2143,3756,4261,3003,5087,3690,2920,5208,2326,5614,6601,4228,5160,4562]),(103945,[2498,3851,4303,2400,2617,3632,4311,3607,3781,6664,3988,5273,4847,5332,3753,3387,2229,7346,3655,4949,3352,2377,1772,3791,4988,5242])]
private def n6_4 : LNR := [(106228,[5075,3936,3321,4721,3591,4344,3804,3092,4637,3825,3432,5086,4023,3891,2776,4754,3907,4916,4209,4345,4030,3857,4055,4044,4666,3891]),(105343,[3253,6009,5455,6582,3442,3373,3134,3737,3430,3183,5201,3051,4631,5020,5087,5872,3492,5176,3726,2312,3153,2409,4386,5070,2770,2389]),(100596,[2739,1091,3620,2795,4532,2374,5550,3637,3793,2018,4652,3961,3587,3985,5015,4253,5202,4776,3165,5343,4581,4802,3682,5330,4847,1266]),(100505,[3712,1853,3987,2026,5158,2312,6472,3703,3669,1965,3973,2979,3224,4782,3753,4646,5270,4647,3615,5456,3631,5233,3264,5239,4103,1833]),(112892,[2806,5682,6521,4130,2868,5125,5901,5684,5032,2805,2860,4010,4458,3305,2884,3051,3343,3587,7309,5534,5641,3534,4497,4379,4257,3689]),(107458,[3713,3703,4821,4703,6391,5764,4051,6839,3192,3685,2430,6648,4975,2406,4296,4885,5128,3850,1675,2627,3911,3367,3616,3250,3217,4315]),(110427,[4979,3881,4342,4250,4017,2511,2673,4281,4061,3836,2396,3358,4150,3656,6410,5329,6471,3240,6532,5032,2190,4105,2664,4440,5104,6519]),(109607,[3169,5459,4560,4032,6564,3787,2757,3243,5060,4080,6677,4281,3814,5131,2832,4800,2793,2269,4094,4987,4793,6189,1824,2360,5383,4669]),(117560,[4002,5243,5931,3389,4835,5233,3651,1794,5343,4992,3562,4604,4201,3682,5994,3210,5109,4231,2279,6323,3190,4479,8256,4716,4766,4545]),(109352,[5696,4159,2260,6010,6612,1835,6887,3785,5617,6942,3424,3603,4611,3341,4370,2534,3489,3381,4833,3416,3803,4323,4899,3825,1609,4088])]
private def n6_5 : LNR := [(107395,[5888,3999,3633,4401,3256,4899,3900,3688,3879,4262,4091,4986,3603,3885,3373,5041,3490,4362,4177,4456,3882,4446,4011,3980,4208,3599]),(107551,[3919,5917,5404,5521,4619,3434,3909,3761,4878,3006,5353,2906,3854,5697,4607,6205,2887,4716,4084,1685,2914,2176,3917,6041,3368,2773]),(95856,[2719,1487,4555,2499,4335,2296,5715,2952,4460,2125,4206,3138,3832,3108,3372,5070,5211,5136,4091,5431,3500,4825,3162,3582,3842,1207]),(109867,[5193,3748,4121,4450,3539,6158,5639,4182,3619,3763,3492,2805,5774,6398,4931,3185,5908,4209,3345,2010,3994,4157,4568,994,5445,4240]),(120945,[3210,4963,5922,4599,2783,4781,5969,7038,4876,3468,2609,4841,4451,5826,4378,4292,3429,3137,6441,5949,4896,5534,4329,5180,4256,3788]),(107336,[2956,2999,5366,4540,6542,5175,3707,6830,4261,5019,2745,5299,3300,2485,2850,5606,4827,4467,1992,2703,4074,4322,3239,3660,3718,4654]),(96368,[4500,3396,3309,5089,3221,3684,2545,3803,4968,2732,2476,3299,3436,2263,5534,2759,4556,3159,5898,3593,1698,3947,1657,4148,3628,7070]),(106737,[3329,5973,4159,2747,2827,2374,3992,4097,3373,7529,3845,4577,3583,4864,4657,3025,3731,6589,3099,4641,4719,3726,1559,3865,5409,4448]),(108164,[2967,4685,5445,3670,3365,4673,2122,1994,6350,4832,4003,5341,2425,3957,5224,2455,5450,4277,2584,5320,3136,4921,7564,3750,3671,3983])]
private def n6_6 : LNR := [(109965,[5453,4161,2968,4994,3638,4694,4197,3794,4271,4738,4177,4658,3714,3585,3281,4798,4058,4194,4040,4684,4520,3903,4388,4837,4706,3514]),(107974,[3148,5873,5579,5970,3802,3532,3754,3242,5138,3432,5388,3001,3986,4986,5354,6197,3239,4606,3794,1341,3437,2771,3951,5833,3815,2805]),(115859,[3708,5364,3425,3490,7026,4873,3567,2060,4780,3354,5061,4635,4593,5878,4474,5588,3014,2850,5362,5341,5884,5818,2466,3380,4705,5163]),(109738,[5364,2941,5201,5056,4302,5159,4969,4345,4397,4161,4582,1595,4783,6022,2716,2178,5549,4452,3529,2561,4837,3840,4238,2151,6664,4146]),(115842,[2837,4729,5889,4887,2196,5426,5968,5606,5392,2881,2710,5725,5559,4672,4148,2981,3695,2806,6176,5170,5049,4445,3465,5439,4277,3714]),(112891,[3690,2801,5710,4152,6927,6001,3799,6118,3179,3816,3751,6356,3557,2780,4168,5678,4760,5605,3906,3438,5071,2146,3943,3216,3585,4738]),(90029,[3142,1884,4645,3290,3092,4617,2299,2905,1777,5587,2964,2755,4940,4304,3078,4265,2267,775,3679,3808,4631,3004,4832,4544,2713,4232]),(97986,[3944,6238,2925,890,2505,4154,4567,4294,3970,5816,1527,4060,3459,4972,3898,3742,2867,6075,2632,3229,3204,4124,1652,3761,4855,4626])]
private def n6_7 : LNR := [(108263,[5308,4323,3297,4541,3683,4320,3645,3774,4419,4647,3826,4975,4589,3563,3492,4571,4313,3866,3715,4447,4382,3778,4082,4468,5300,2939]),(104790,[5605,3873,5430,3915,3818,3098,3108,3989,4107,3740,4509,3183,3812,2132,4873,3700,5150,2526,4762,4607,1515,3870,1963,4764,5561,7180]),(110768,[2245,4899,2686,4748,5815,4778,3525,2163,5340,3656,5885,5431,5503,5590,3178,4486,3962,3195,4530,5601,4877,4952,2371,2328,3504,5520]),(109949,[4744,4169,3774,3019,3965,6390,5098,4952,4023,3777,4947,1152,5056,5088,4400,2877,5862,4322,4327,2567,4980,3033,4772,1785,6495,4375]),(115426,[3838,5793,6297,4537,1570,4575,6217,6384,5171,2819,3327,4555,5595,3289,4040,3920,3064,3233,5358,5537,5418,5544,4144,3885,3510,3806]),(108685,[3496,4258,2918,3058,3708,3296,2446,5044,1790,3271,6251,6110,5564,3290,2822,3016,3895,6135,5951,1898,3546,6196,6044,5291,4422,4969]),(94190,[3628,3529,3771,3055,2880,3691,1978,3275,1972,4896,3247,2103,4768,4668,2510,4353,4908,1802,3751,4780,6396,2103,5224,4761,1169,4972])]
private def n6_8 : LNR := [(107951,[5466,4704,3291,4437,3468,4333,3560,4318,4439,4461,4043,4137,4587,3912,2855,4920,4405,4203,4003,4964,3686,4476,4058,4038,4083,3104]),(107084,[2599,5963,4428,5770,3506,3349,4362,3495,5387,3212,5127,2907,3940,4522,4606,6935,3483,4437,3469,1267,3493,2638,4664,6001,4082,3442]),(94123,[3250,1926,4091,1945,4170,3164,5894,2660,3609,2034,4115,3076,4037,3357,4485,3963,5089,5028,3251,5062,3525,5128,2506,4509,2489,1760]),(98206,[2924,1054,3445,1934,3569,2991,5123,2848,5056,2756,4030,3837,4178,3523,6001,4952,4957,4785,4494,4607,3990,5538,3242,3764,3499,1109]),(112374,[4163,3647,5258,3868,6969,5763,3440,7388,4742,4425,3119,5113,3376,1762,4213,5870,4729,5299,2098,3254,5544,3949,3685,3294,2488,4918]),(99768,[4441,3441,3169,6060,3271,2079,2546,4713,3523,2597,2796,3095,2482,1998,6002,4430,5168,2973,5215,5152,1921,3575,3212,2993,6022,6894])]
private def n6_9 : LNR := [(110482,[5939,4789,3620,3859,3664,4560,4274,3711,4379,4957,4219,4856,4380,3799,3446,4749,4641,4044,4365,4286,4183,4029,3674,4583,4291,3185]),(105201,[2645,6110,4954,4975,3743,3716,3776,3706,5150,3574,5088,2704,4581,4998,4528,6642,2543,4154,3424,1945,2378,2696,4473,5522,4266,2910]),(94489,[3641,1734,4073,2130,5103,3590,6380,2534,3949,1338,3022,3335,3227,3762,3857,4098,3784,4562,3415,4886,3546,5224,2942,5007,3933,1417]),(116347,[3877,5022,6858,5535,1980,4982,5778,5222,4579,2664,2796,4149,5909,3589,4402,3058,2646,3852,6088,5253,6194,5501,3774,5063,3436,4140]),(112510,[3196,3509,5550,4667,5875,6491,4102,6218,2994,5372,3588,4829,3116,1912,4228,6912,5252,5169,3049,2723,4157,5418,3249,3627,2171,5136])]
private def n6_10 : LNR := [(108355,[5949,4793,3284,4144,3439,4855,4225,3870,4412,4461,4234,4697,3728,3687,3291,4727,4654,4124,4122,4241,4065,3846,3749,4484,3760,3514]),(109726,[3182,4896,4904,5779,3759,3622,3694,3913,5311,3767,5823,2619,5336,5676,5256,6679,2996,5283,3795,2612,2310,2051,4395,5856,3034,3178]),(111975,[4155,3260,3571,4254,3327,6813,4517,5012,4420,4846,4935,1347,4384,6151,4667,3115,6026,4439,4873,2271,4665,4641,4388,2180,6161,3557]),(116415,[2962,4759,5705,5007,1243,4254,6330,6752,5925,2943,3861,4428,4580,3707,3281,3958,3279,3910,5404,6266,5762,5634,4937,3960,2920,4648])]
private def n6_11 : LNR := [(108509,[5161,4858,2906,4340,4211,4206,3313,4238,4898,4153,3586,3972,3763,3482,3560,4596,4435,4279,4420,4117,5059,3968,4367,4789,4667,3165]),(107861,[2013,5795,2071,5225,6241,5038,3141,2813,4046,2237,5758,4965,4042,5563,3337,5105,3071,2737,3323,6275,4733,5317,3178,1771,4710,5356]),(116931,[4530,2156,3709,5219,3273,6361,6474,3692,4681,4480,5310,2050,5090,5516,3196,3042,6732,4565,3164,2687,5044,4256,4361,4658,6903,5782])]
private def n6_12 : LNR := [(108947,[5661,4589,3563,3738,3940,5118,4955,3682,3483,4063,4038,4424,3066,4659,4041,4662,4073,4112,4346,4136,3728,4313,3836,4916,3430,4375]),(111158,[3955,5591,4728,5422,4404,2273,3919,5694,5752,3304,5720,3199,4266,6269,5260,6163,3362,4460,3169,2261,2564,1996,4260,5966,4212,2989])]
private def n6_13 : LNR := [(107821,[4889,4234,3512,4358,3592,4731,4041,4197,3389,4023,5131,5181,3060,4206,4904,3360,4060,3904,4568,3965,4756,4039,3485,4824,3817,3595])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4128 443049984 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4128 443049984 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4128 443049984 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,2,3,5,6,7,9,10,11,12,13,15,16]
private def cSh7 : List (List Nat) := [[11,0,1,1,2,3,4,6,7,8,9,10,7,11],[0,11,0,1,6,2,3,5,11,7,8,9,8,7],[1,0,11,0,5,6,2,4,10,11,7,8,9,8],[1,1,0,11,4,5,6,3,9,10,11,7,10,9],[2,6,5,4,11,0,1,0,2,3,4,5,7,8],[3,2,6,5,0,11,0,1,6,2,3,4,11,7],[4,3,2,6,1,0,11,1,5,6,2,3,10,11],[6,5,4,3,0,1,1,11,3,4,5,6,8,9],[7,11,10,9,2,6,5,3,11,0,1,1,2,3],[8,7,11,10,3,2,6,4,0,11,0,1,6,2],[9,8,7,11,4,3,2,5,1,0,11,0,5,6],[10,9,8,7,5,4,3,6,1,1,0,11,4,5],[7,8,9,10,7,11,10,8,2,6,5,4,11,0],[11,7,8,9,8,7,11,9,3,2,6,5,0,11]]
private def cU7 : List (List (Nat × Nat × Nat × Nat)) := [[(2,9,11,20000),(2,9,11,20000),(4,6,10,20000),(4,9,13,20000),(4,9,13,20000),(4,6,10,20000),(5,8,13,20000),(5,8,13,20000),(4,6,10,20000),(6,11,12,20000),(6,11,12,20000),(4,6,10,20000),(7,10,13,20000),(7,10,13,20000),(5,8,13,20000),(3,11,12,20000),(3,11,12,20000),(5,8,13,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(2,9,13,20000),(2,9,13,20000),(4,9,13,20000),(7,10,13,20000),(3,10,13,20000),(3,10,13,20000),(7,10,13,20000),(6,11,12,20000),(3,11,12,20000),(3,11,12,20000),(6,11,12,20000),(2,9,13,20000),(3,10,13,20000),(6,13,13,20000),(6,13,13,20000),(3,10,13,20000),(2,9,13,20000)],[(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(6,8,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(3,8,10,20000),(3,8,10,20000),(6,8,13,20000),(6,8,13,20000)],[(3,8,9,20000),(3,8,9,20000),(6,8,12,20000),(6,8,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(3,8,12,20000),(3,8,12,20000),(3,8,9,20000),(3,8,9,20000),(6,8,12,20000),(3,8,12,20000),(3,8,12,20000),(6,8,12,20000)],[(7,8,13,20000),(7,8,13,20000),(4,11,12,20000),(4,11,12,20000),(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,9,12,20000),(4,11,12,20000),(4,11,12,20000),(7,8,13,20000),(7,8,13,20000),(6,9,12,20000),(6,9,12,20000),(5,10,12,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(64619,[1969,2508,2959,2463,2502,2196,2750,2212,2310,2860,1977,2990,3220,2035,2126,2636,2499,2898,3038,2938,2301,2268,2178,2718,2284,1784]),(65369,[3812,3008,1265,2688,2132,2955,2615,1525,3120,3088,3102,3061,3667,2827,3344,1359,687,1743,1527,2605,2733,2780,3035,2539,3405,747]),(56335,[1324,2073,2745,2297,1919,2165,1844,1731,1535,371,3391,2114,2612,3309,504,1663,2073,1869,3060,1771,3943,870,4005,3055,1988,2104]),(57553,[2494,376,2968,2990,2534,2068,2486,2344,2956,1013,3167,2586,2580,2675,911,2045,1469,1553,2847,1550,3337,375,3401,2825,1701,2302]),(59689,[1689,2409,3922,2732,1457,2091,1267,2610,2243,2246,1317,2598,3312,3044,2090,1953,3199,1357,77,1592,2134,4188,2318,3315,1744,2785]),(58019,[2168,834,2899,1303,2635,2566,3245,3853,2125,2282,2373,1813,1946,2406,3536,2054,3540,2927,1749,1427,2662,1857,2367,552,2728,172]),(56664,[2773,1793,1452,3474,2592,3288,2187,997,2080,2215,2476,1403,1466,1259,1579,2155,3324,3567,525,3658,1654,1306,762,3166,2792,2721]),(71638,[3342,2127,1428,2622,2269,3629,2593,2028,3303,2024,3479,4143,2271,2475,1515,3722,3726,3902,2902,1412,2840,4344,3012,1899,1968,2663]),(63800,[3213,3778,3320,1356,2881,1994,1204,3089,3820,1623,1937,2326,2290,1906,2813,3089,1014,4118,1759,2631,3155,1606,2054,1494,2085,3245]),(61349,[2624,2234,3039,374,1933,1298,1727,1117,3153,2297,3121,2535,1331,3105,2732,3458,3238,745,3373,3165,750,2632,1618,2837,4260,2653]),(58865,[1329,2715,1315,3687,1475,2177,2161,1899,2600,4288,1832,464,2100,2660,2440,4267,1412,2238,3620,689,3019,2559,1720,1270,2393,2536]),(67537,[905,2834,2492,3514,2123,1616,2986,3101,1916,3335,3486,4468,987,2794,4196,1805,2437,2827,1812,3050,1937,1339,3031,2275,2197,4074]),(66821,[3671,3845,3898,2262,3299,2017,1376,3199,2600,1569,2159,1137,2056,2069,3510,3757,1044,3717,2409,2614,2661,2104,2686,2476,2150,2536]),(66925,[3599,2188,1709,2843,3533,1316,1872,3333,1537,3319,1909,2033,2631,1568,2062,89,3444,2570,3776,2701,3734,3535,2448,2126,3221,3829])]
private def n7_1 : LNR := [(63588,[1460,3085,2942,1959,3004,2634,2616,2245,2264,2762,2812,2773,2497,2010,1792,2355,2282,2720,2497,2431,2582,2556,2423,2726,2268,1893]),(66926,[2806,2156,2185,3574,1370,3333,2261,2624,3353,2308,2849,3295,2960,1267,3553,1929,940,1523,2189,3098,3477,3158,2661,3046,4027,984]),(58174,[1764,1435,1455,2766,2789,1575,2076,2535,2338,1029,3449,2295,3254,3009,1261,2865,2108,1038,2651,2039,3370,287,2954,3106,2022,2704]),(71502,[3153,2173,1646,3186,2010,3389,2641,2729,2732,1660,3299,4305,2571,2346,1565,3569,3506,3964,3115,1199,2042,3213,3106,2176,3048,3159]),(58708,[1488,2609,3056,2827,1939,2088,1162,2704,2551,2241,724,2391,3670,3042,2030,1799,2878,1840,522,1199,1309,3434,3013,3025,2008,3159]),(60652,[1905,1596,2091,1499,3133,2059,3459,3555,2217,1654,1690,1774,2462,2745,4069,2321,4004,3100,2046,1921,2594,2141,2901,1053,2445,218]),(63040,[2116,1797,2259,1396,1770,4717,3334,3749,2910,2032,2804,1138,2677,2687,2369,1663,1388,2347,3280,2948,1187,2586,1984,2618,1594,3690]),(65968,[3011,2554,2154,2379,3108,1269,1865,2898,1635,3444,2524,1656,2791,1798,2037,123,3785,2319,3595,3321,3545,3086,2856,1404,3105,3706]),(65038,[4149,3600,3722,1362,2315,1457,2357,3004,3316,1021,1644,2250,2231,2348,2657,2834,1064,4235,1811,3115,3536,2075,2063,2188,1726,2958]),(61859,[2385,2241,2764,1267,2550,1184,2161,919,4658,1990,2918,2933,1213,3218,2659,2670,3056,1320,3366,3148,1074,2801,1341,2429,3168,2426]),(58382,[1751,2442,2266,3223,1172,1313,3923,1098,1930,3046,1636,911,2089,1658,2507,3691,1406,1994,3476,887,3128,3286,1829,2111,2777,2832]),(61817,[2841,1936,3723,1794,2554,1811,1764,1826,4130,2552,2118,2709,559,3388,1879,2493,2702,1240,3468,2770,754,2593,1833,2709,3787,1884]),(69786,[4365,3620,4324,2108,2638,1988,2037,2653,3227,2070,3145,1158,3168,1622,3603,3648,2042,3654,2244,2088,2501,1533,2957,2695,1796,2902])]
private def n7_2 : LNR := [(63286,[2230,2731,2699,2372,3634,2642,2747,2255,2469,2761,2804,2381,2036,2037,2107,2340,1966,2435,2232,1766,2251,2301,1989,2998,2703,2400]),(62396,[2763,2581,1530,2116,1747,3825,1772,1564,3514,2548,2366,3628,2984,1531,4014,1419,1361,1023,1718,2632,3403,2713,2650,2428,3269,1297]),(64342,[2487,2113,1930,2275,1882,4125,3216,3747,2844,1536,2507,826,2086,3012,2715,1595,1906,2319,3435,3008,1463,3017,2059,3413,1250,3576]),(71003,[2794,2712,1745,2426,2076,3347,2577,2109,2776,1592,3273,3908,2222,1850,1958,3936,4325,3441,2958,1289,2720,4180,2983,2576,2314,2916]),(59968,[1561,1561,3150,2498,2140,1760,958,2813,2179,3010,1781,2412,4361,2653,2350,2450,2597,2280,461,1769,1972,4316,1536,3001,1821,2578]),(56051,[3037,1897,1565,2449,1612,3121,2433,1552,1914,2866,1686,1900,1612,881,1210,2749,3398,2662,694,3827,2100,959,2288,2747,2209,2683]),(70112,[1076,3189,2748,4049,2035,1724,2533,3019,1789,3834,3401,3926,1054,3490,4247,2437,2765,2922,2098,3453,2694,1451,2595,2865,1604,3114]),(64903,[2937,2367,1890,2786,3224,746,2250,2703,2472,3108,2733,2347,3071,1206,2078,94,3153,2774,3800,2997,3129,3094,2301,1218,2734,3691]),(66172,[3666,3071,3620,810,2580,1275,2675,2036,3142,1636,1992,2102,3127,2362,3659,3220,1126,4085,1691,2924,2962,2016,2906,2387,1853,3249]),(62168,[2735,1115,2916,1222,2483,1332,1851,1217,3362,2191,2168,2656,1659,3542,2734,2940,2976,1855,3877,3206,535,2115,2062,2812,4098,2509]),(60681,[2105,2979,2246,3720,1370,2175,3568,1542,3171,4102,1809,1020,3125,2503,2420,3582,2237,1733,3188,709,2430,1840,2110,550,1747,2700]),(60983,[2791,2617,3360,1309,2156,1459,1281,1229,2682,2389,3409,2454,1649,3348,2425,2999,2738,1418,3586,3522,340,2568,1869,1856,3472,2057])]
private def n7_3 : LNR := [(62997,[1913,2289,2564,1812,3242,2228,2776,2233,2049,2806,2898,2661,2608,1739,2108,2679,1765,2681,2604,2467,2234,2945,2318,2789,2447,2142]),(56712,[3548,1165,1732,2976,2098,3060,2285,1552,2118,3276,1966,1722,1280,889,1433,2733,3376,3001,768,3569,2287,1421,1271,2929,2076,2181]),(64113,[2510,2772,1680,1661,1418,4123,3388,4252,2501,1739,3482,880,2437,3233,2058,2030,1410,2172,2743,3447,1177,2779,2065,2593,2075,3488]),(71880,[2646,2519,1269,3179,1908,3147,2525,2288,2698,1695,2891,4065,2404,2850,1345,3805,3650,4204,2862,1634,2151,3709,4231,2153,3050,3002]),(56280,[2223,1770,1879,1345,2842,1725,3288,3866,1778,2113,1859,2169,2016,2272,3776,2205,3791,2312,2109,1628,1974,2059,2616,342,2057,266]),(57924,[1791,3751,1933,3555,1186,1122,3919,832,3356,2917,2274,1251,1964,2246,2084,2705,1636,1769,2725,1098,2842,3278,1965,1000,1966,2759]),(72151,[873,2614,3052,3572,2046,1874,3368,2980,2208,4052,3118,3693,1032,3631,4300,2549,3031,2785,2275,3549,3004,1713,2623,3695,1486,3028]),(69201,[3066,1971,2859,2806,3668,1939,1532,2633,2064,3652,2158,1340,3258,1681,2394,393,3833,2587,4012,3249,3211,2795,3517,1593,3062,3928]),(65625,[3694,3618,3765,2078,3152,1676,1270,3358,3538,1757,1276,2020,2336,1660,3245,3627,983,3741,2055,2930,2488,1686,2836,1770,1912,3154]),(64943,[1334,2825,2730,3014,2327,2817,1914,2013,1133,3285,3235,4381,1433,3540,4356,1685,2221,3231,2485,2447,2038,1193,2066,2411,1335,3494]),(58422,[1119,2984,2579,4067,1166,2320,2970,1461,1765,2951,1451,678,2284,2488,2196,3426,1342,2583,3451,1344,3318,2672,1500,978,3179,2150])]
private def n7_4 : LNR := [(66156,[2165,3173,2718,2314,3618,2865,3142,2446,2373,2941,2585,2714,2434,2569,1923,2540,2316,2282,2311,2437,2353,2313,2253,2775,2502,2094]),(65360,[2897,2853,1246,2746,1932,3313,1800,1926,3088,2499,2351,2749,3378,1707,4041,2162,1321,1598,2305,2740,2924,2838,3414,3287,3511,734]),(58209,[2259,1063,2316,3217,3301,1910,1248,2676,1804,1048,3805,2265,2761,2740,1579,3069,1745,1040,3164,2294,3504,1447,2225,2487,1375,1867]),(65346,[3414,2959,1068,2701,1860,3166,1998,2192,3170,2517,2522,3127,3589,1740,3954,1622,1400,1355,2172,2857,3016,2482,2861,3181,3402,1021]),(58501,[1352,2096,2936,2411,2099,1766,1002,2952,2195,3008,1530,2640,3940,2694,1600,2192,2430,2125,392,1622,904,3644,2685,2761,2575,2950]),(56864,[1740,2885,1775,1998,2843,1887,2585,3491,1262,1193,2263,1513,1898,2667,3573,1629,3661,3207,2203,1279,1798,2079,2892,1394,2535,614]),(57416,[2930,1910,1863,3362,1984,2763,2414,1356,2303,2119,2302,1585,2188,1398,1280,2529,3387,3367,797,4408,2147,1551,1069,2392,2196,1816]),(62012,[1650,2246,1595,1697,1521,4231,2949,3635,3160,2017,2103,1315,2172,2874,2143,1533,1879,2715,3767,3128,1449,2680,2209,3155,931,3258]),(65194,[3897,3504,4012,1722,3051,1694,1641,2924,2922,2054,1436,1978,2625,1626,3075,3356,828,3797,2215,2850,2324,1863,3671,1585,1548,2996]),(59815,[3171,2702,3039,1034,1918,1385,1912,1607,2729,1927,2432,2937,1368,2740,2689,2862,3140,807,3597,2713,669,2035,1315,2746,3868,2473])]
private def n7_5 : LNR := [(64288,[2123,2900,2499,2025,3485,2966,2878,2324,2428,2915,2107,2777,2443,2745,1730,2519,2035,2329,2291,2307,2868,2409,2049,2649,2357,2130]),(64368,[2605,2824,1623,3197,1735,3630,1976,2177,3223,2267,2201,3588,3068,1346,3799,1473,1124,1265,2421,3188,2931,2758,3048,2337,3374,1190]),(58776,[2354,1155,2021,3322,3174,1597,2082,2179,1385,603,3563,2574,3135,2964,1662,2912,1892,958,2951,2629,3206,1680,2912,2356,1185,2325]),(69967,[3516,2440,1951,3077,1981,3334,2318,2725,2399,1584,2892,4332,1493,2326,1571,3075,3425,3742,3170,778,2579,3819,2972,2741,2725,3002]),(60264,[1383,1720,3389,2889,1824,2028,1059,2743,2854,2825,1804,2187,3816,3023,2222,2205,2860,1958,642,1684,1806,4374,1804,2962,1879,2324]),(55500,[1611,2131,1654,1578,3058,2209,2675,3444,1451,2226,2861,2394,2020,2138,3684,1637,2983,3263,1917,1370,1240,1807,2635,524,2141,849]),(56405,[3506,2180,2203,2304,1860,2875,2898,887,1503,2607,2335,2157,1412,1043,1770,2297,3816,2013,490,3918,2091,1728,2019,2591,1576,2326]),(67583,[2784,1585,1839,2525,4025,2125,1369,2099,2310,3538,2399,1244,2735,2385,2699,642,3434,2635,3686,3327,3574,3341,2719,1736,2914,3914]),(66621,[3452,3867,3758,1799,3022,1358,1654,2878,3393,1019,1771,1762,2343,1871,3256,3550,1583,3860,1939,2866,3309,2420,2833,2246,1997,2815])]
private def n7_6 : LNR := [(64345,[2646,2829,2572,2231,3202,2946,3047,2457,2411,3357,2292,2727,2199,2515,1726,2706,2228,1988,2014,2186,2679,2442,2398,2257,2164,2126]),(57463,[2246,941,2858,2922,2860,1667,1883,2393,2042,897,3519,2259,2254,2089,1396,2837,1805,865,3143,2336,3401,1302,3673,2876,1033,1966]),(68768,[2816,2522,2251,2164,1842,3986,3642,4036,3409,2481,2775,718,3420,2862,3108,2310,2448,2140,3387,2155,1463,1866,2121,3802,1486,3558]),(70283,[3315,1587,1800,2974,2460,3686,2159,2025,2039,1800,3307,4272,2774,3245,2438,3465,2852,4101,2683,1384,2247,3165,2668,1498,2869,3470]),(57677,[1516,1912,3418,2125,1729,1948,772,3188,2132,2527,894,2920,3423,2649,2058,2293,2937,1632,748,1929,1219,3824,2767,2985,1457,2675]),(56256,[2174,2299,1811,1575,2774,1617,3063,3490,1465,1663,2809,1663,1757,2738,3467,1826,3206,3317,1757,914,1863,2658,2036,1769,2360,185]),(67380,[966,2967,2889,3067,1468,1611,3141,2555,1519,3311,3029,4031,682,3250,4048,2193,2638,2523,2024,3468,3231,1291,2978,3149,1704,3647]),(69203,[3083,2125,2014,2680,3636,1524,1472,3578,2568,3644,2223,1846,2497,1970,2252,780,3432,2447,3633,2799,4130,3015,2121,2014,3850,3870])]
private def n7_7 : LNR := [(64582,[2205,3251,2665,2304,3682,2750,2973,2361,2596,2438,2029,2760,2477,2194,1950,2453,2456,2084,2493,2143,2469,2168,2070,2685,2520,2406]),(59814,[1471,1871,2716,1956,2544,2828,3344,3474,1373,1281,2174,1447,1986,2735,3573,2688,3460,2810,1412,2079,2611,2287,2388,928,3869,509]),(56015,[3625,1488,1404,3310,2019,2481,2649,1937,1374,2753,1522,2111,1412,1392,1181,2770,2889,2972,925,3381,1670,1438,1577,3279,2262,2194]),(62018,[2721,2680,2306,1819,1239,3964,3121,3764,2232,1510,2665,1263,1833,2538,2490,1187,2164,2174,3792,2615,2167,3120,1099,3296,1144,3115]),(73313,[3671,2879,2368,3015,1693,3533,2349,2290,2806,2526,3930,3514,3473,2281,1893,3845,4131,3922,3107,859,2148,2703,2981,2309,2312,2775]),(64150,[2884,2204,3643,2302,2039,1190,2495,1041,2990,1942,2144,2302,1590,3740,2499,2776,3258,1883,3816,3278,508,2674,2339,3176,3744,1693]),(57244,[1619,2899,1728,3138,1058,1585,3341,1225,2550,3413,1391,932,1818,2509,2438,3226,1418,2016,2773,590,3217,2551,2201,1542,2751,3315])]
private def n7_8 : LNR := [(63690,[2433,2832,2591,2564,3177,2797,2733,2373,1996,2644,1562,2711,2579,2676,1923,2512,2171,2479,2933,2863,2268,2615,2288,2396,1822,1752]),(60992,[2960,2614,1368,2138,1240,3958,1242,1886,3493,3449,2212,3599,2936,1204,3668,1366,1206,1644,2449,2322,2985,1807,3230,2404,2752,860]),(57661,[1930,1018,1726,2616,3035,1128,2251,2894,2089,775,3390,2681,2539,2337,1077,3046,1511,802,2858,2655,3540,1115,3895,2743,1548,2462]),(58453,[2382,1632,2119,3047,3480,2075,1697,2480,1551,425,3874,2842,3281,2818,1883,2965,1773,780,2666,2124,3578,741,1610,2028,1851,2751]),(60437,[1906,1140,3331,1508,1589,2007,1375,2408,1932,3232,1732,2763,4130,2886,2629,2666,2513,1737,769,1635,2678,4426,1908,3422,1346,2769]),(59362,[1474,1267,2242,1327,2772,1928,3303,3866,2502,2032,2434,1599,2115,2620,3469,2197,4061,3441,2028,1642,2151,2295,2912,1093,2573,19])]
private def n7_9 : LNR := [(64917,[2458,3371,2507,2286,3427,2939,2646,2248,2474,2700,2296,2560,2368,2716,1874,2382,2714,1816,1884,2140,2768,2226,2511,2369,2600,2637]),(64413,[3859,2578,1085,2464,1931,2733,2262,1919,2719,2968,2073,3118,3242,2173,3746,1553,1098,1594,2253,2512,2770,2877,3395,3443,3206,842]),(57332,[2118,1426,2034,2682,3101,1373,1841,2021,1555,509,3396,2494,2592,2837,1567,2892,1757,1068,3356,2579,3698,1712,3279,2481,822,2142]),(73454,[2780,1708,1971,2691,1645,3768,2376,2879,2016,1963,2984,3923,2529,2624,1504,4103,3355,4097,2756,1933,2891,3326,4220,2215,4053,3144]),(58485,[1076,2037,4173,2522,1299,2004,941,3107,2584,2726,1767,2887,3920,2674,1210,1409,2538,2193,1139,1867,1655,3198,2603,2868,1758,2330])]
private def n7_10 : LNR := [(63516,[2293,3207,2538,2087,3412,3019,2451,2016,2065,2452,2240,2230,2098,2979,1995,2344,2532,2186,2015,2020,2737,2214,2431,2851,2676,2428]),(66958,[2905,3386,1307,2930,1246,3430,2171,1866,3162,2213,1610,2788,3765,2122,4073,1984,2167,1554,2827,2986,2986,2200,3265,3353,3785,877]),(64287,[2907,2764,1812,2161,1451,3528,4343,4151,1891,1353,2987,1362,2392,3115,1949,1459,1108,2088,2709,3103,1289,3512,1648,2873,2335,3997]),(71943,[3270,2037,2009,2608,1788,3337,2996,2161,2617,2039,3288,4362,2671,2997,1530,3450,3584,3589,2675,1494,3350,3766,3081,1786,2615,2843])]
private def n7_11 : LNR := [(64497,[2420,2974,1988,2174,3195,2560,2520,2833,2048,3287,2349,2490,2378,2712,1635,2871,2081,2045,2244,2455,2209,2481,2774,2669,2815,2290]),(56543,[3122,1284,2066,3542,2306,2921,2526,1338,2203,2718,2192,1347,1669,1114,1054,2204,3112,3755,325,3678,2066,794,1747,2997,2416,2047]),(63625,[2976,1966,2837,1616,1551,4852,4072,3638,2245,1958,2269,1556,2574,2868,2346,1556,1300,1707,3459,2969,1628,2734,1897,2174,1283,3594])]
private def n7_12 : LNR := [(63983,[1855,2847,2581,2089,2798,2314,2756,2672,2361,2340,2047,2994,3164,2002,2078,2516,2524,2546,2786,2692,2734,2005,1536,2495,2924,2327]),(63724,[2976,3660,321,2765,1689,2569,1812,2009,3843,2978,3180,3006,3541,1946,3093,1324,1372,1879,2167,2674,2166,2667,3154,3414,3078,441])]
private def n7_13 : LNR := [(63127,[2240,2790,2527,2000,3324,2848,2741,1579,2084,2483,2404,2311,2535,3005,2152,1976,2418,2792,1901,2256,2580,2124,2089,2868,2682,2418])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2426 153022376 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2426 153022376 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2426 153022376 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [237047,1113054,114174,1097687,114171,114167,114651,114415]
private def leafWits_10 : List Nat := [223520,61440,41280,263840,104033,315234,405635,117636,8837,14438,44931,7239,148133,252934,47335,252130,356132,335522,21125,21127,233126,21124,251684]
private def leafWits_11 : List Nat := [13636,216837,111239,107234,9635,306438,148931,44130,44934,252132,356133,151335,61445,61447,167842,65446,61444,167844,112832,427715,151301,252103,257287,171847,65444]
private def leafWits_12 : List Nat := [216832,155875,47301,233124,27527,356103,69447,252898,150500,150502,305153,21920,263040,47299]
private def leafWits_13 : List Nat := [358500,358502,44898,449473,242880,62240,151299,104065,8867,216867]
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
private def l1Pts : List (List Nat) := []
private def l1P1000 : List Nat := []
private def l2Pts : List (List Nat) := [bP0]
private def l2P1000 : List Nat := [175]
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
      lid < 1 && getDNat p1000 k <= getDNat l2P1000 lid &&
      gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l2Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridMaxLine G <= 4 && gridNoTwoEmpty G && gridFullDiff G &&
     gridClassifyH1 G == 1 && 1419 <= gridSumSq G && gridSumSq G <= 1426 then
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
private lemma halfShifts2_spec : ∀ k : Fin 12,
    (halfShifts2.getD k.val (0, 0)).1 < 5 ∧ (halfShifts2.getD k.val (0, 0)).2 < 5 ∧
    f2OfNat (getDNat halfShiftsNat k.val) =
      pair ((halfShifts2.getD k.val (0, 0)).1 : ZMod 5) ((halfShifts2.getD k.val (0, 0)).2 : ZMod 5) := by decide
private lemma l1_bound_of_idx (lid : Nat) (hlid : lid < 0)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l1Pts.getD lid [])) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((getDNat l1P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | _ + 0 => omega
private lemma l2_bound_core (G : Grid5) (pts : List Nat) (p_num q_den S T step n p1000 : Nat)
    (LH LG : L2M) (hgrid : G = gridOfPts pts)
    (hmeta : (∀ p ∈ pts, p < 25) ∧ step > 0 ∧ q_den > 0 ∧
      (pairsList pts.length).length ≤ n * step ∧ p1000 * q_den ≤ p_num * 1000)
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ j < n, h2cSlice pts p_num q_den S T LH LG (j * step) step = true)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid G → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p1000 : ℝ) / 1000) * Aval g ^ 2 := by
  rcases hmeta with ⟨hlt, hstep, hq, hlen, hmul⟩
  have hset : setOfGrid G = setOfPts pts := by rw [hgrid]; exact setOfGrid_gridOfPts pts hlt
  have hallIJ : ∀ p0 < pts.length, ∀ p1, p0 ≤ p1 → p1 < pts.length →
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
  have hrat : ((p1000 : ℝ) / 1000) ≤ ((p_num : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hmul
  have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _; nlinarith
private lemma l2_bound_of_idx (lid : Nat) (hlid : lid < 1)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l2Pts.getD lid [])) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((getDNat l2P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero] at hg ⊢
    exact l2_bound_core (gridOfPts bP0) bP0 7 40 64 32 7 4 175 bH0 bG0 rfl (by decide) ok2s_0
      (fun j hj => match j with
      | 0 => ok2_0_0
      | 1 => ok2_0_1
      | 2 => ok2_0_2
      | 3 => ok2_0_3
      | _ + 4 => by omega) g hg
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
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    rcases h1 with ⟨hdet_nat, htp⟩
    have hdet := detNat_ne_zero _ _ _ _ hdet_nat
    rcases halfShifts2_spec ⟨k, hk⟩ with ⟨hdx, hdy, hu⟩
    have hsupp : ∀ x : F2, x ∉ shiftSet S (f2OfNat (getDNat halfShiftsNat k)) →
        gShift ψ (f2OfNat (getDNat halfShiftsNat k)) x = 0 := by
      intro x hx; unfold gShift
      simp only [shiftSet, S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
      by_cases hx0 : ψ x = 0
      · simp [hx0]
      · have hx1 : ψ (x + f2OfNat (getDNat halfShiftsNat k)) = 0 := by by_contra hne; exact hx hx0 hne
        simp [hx1]
    by_cases h0 : lidTp % 2 = 0
    · rw [if_pos (beq_iff_eq.mpr h0)] at htp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
      rcases htp with ⟨⟨hlid, hple⟩, hsub_g⟩
      rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
      have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
      have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
        (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
        (setOfGrid (gridOfPts (l1Pts.getD (lidTp / 2) []))) hsub ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000)
        (l1_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
      rw [Aval_gShift] at hb
      have hleR : ((getDNat p1000 k : ℝ) / 1000) ≤ ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
      have hA2 : 0 ≤ autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
      nlinarith
    · rw [if_neg (by rw [beq_false_of_ne h0]; decide)] at htp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
      rcases htp with ⟨⟨hlid, hple⟩, hsub_g⟩
      rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
      have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
      have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
        (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
        (setOfGrid (gridOfPts (l2Pts.getD (lidTp / 2) []))) hsub ((getDNat l2P1000 (lidTp / 2) : ℝ) / 1000)
        (l2_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
      rw [Aval_gShift] at hb
      have hleR : ((getDNat p1000 k : ℝ) / 1000) ≤ ((getDNat l2P1000 (lidTp / 2) : ℝ) / 1000) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
      have hA2 : 0 ≤ autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
      nlinarith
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2694 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cB1 cA1 cSh1 cWK1 cBK1 cU1 8192 8957 38 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP1) cB1 cA1 cW1 = true := by decide
    exact shiftWits_sound cP1 cB1 cA1 cW1 hsh_ok ψ (by rwa [hGeq] at hG)
  | 2 =>
    have hlt : ∀ p ∈ cP2, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 2) = gridOfPts cP2 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP2 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP2 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 3848 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 2048 2693 32 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 768 960 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 1024 1520 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 4128 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2426 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
    (hlo : 1419 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1426)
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
      1419 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1426 →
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
  have hφ_lo : 1419 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1426 := by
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
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 1)
    (hlo : 1419 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 1426)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 1) &&
      1419 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1426) = true := by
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
    (hlof : 1419 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1426)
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
    (hlof : 1419 ≤ gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) ≤ 1426)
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
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hL1 hSsqLo hSsqHi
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
  have hssq_lo : 1419 ≤ gridSumSq (gridOfSet S0) := by
    rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) ≤ 1426 := by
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
end Support14H1L1S2Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  Support14H1L1S2Proof.solution_aux
