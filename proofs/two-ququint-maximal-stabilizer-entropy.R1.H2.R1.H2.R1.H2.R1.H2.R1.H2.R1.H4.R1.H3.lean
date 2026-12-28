import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
namespace Support14H2B2S4T3Proof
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
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,8,10,11,12,15,20]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,4,5,7,8,9,7,2],[0,11,0,1,1,6,2,3,4,11,7,8,8,3],[1,0,11,0,1,5,6,2,3,10,11,7,9,4],[1,1,0,11,0,4,5,6,2,9,10,11,10,5],[0,1,1,0,11,3,4,5,6,8,9,10,11,6],[2,6,5,4,3,11,0,1,1,2,3,4,7,7],[3,2,6,5,4,0,11,0,1,6,2,3,11,8],[4,3,2,6,5,1,0,11,0,5,6,2,10,9],[5,4,3,2,6,1,1,0,11,4,5,6,9,10],[7,11,10,9,8,2,6,5,4,11,0,1,2,7],[8,7,11,10,9,3,2,6,5,0,11,0,6,11],[9,8,7,11,10,4,3,2,6,1,0,11,5,10],[7,8,9,10,11,7,11,10,9,2,6,5,11,2],[2,3,4,5,6,7,8,9,10,7,11,10,2,11]]
private def cU0 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(2,9,11,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(1,10,12,20000),(1,10,12,20000),(3,9,11,20000),(3,9,11,20000),(2,11,12,20000),(2,11,12,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,10,13,20000),(6,11,13,20000),(5,10,13,20000),(6,11,13,20000),(5,10,12,20000),(5,10,12,20000),(5,10,13,20000),(5,10,12,20000),(9,10,13,20000),(9,10,13,20000),(5,10,12,20000),(5,10,13,20000),(4,9,11,20000),(4,9,11,20000),(6,11,13,20000),(1,11,12,20000),(4,9,12,20000),(4,9,12,20000),(1,11,12,20000),(6,11,13,20000),(3,9,11,20000),(3,9,11,20000),(9,10,13,20000),(4,9,12,20000),(9,10,13,20000),(4,9,12,20000)],[(4,9,11,20000),(4,9,11,20000),(5,8,10,20000),(5,8,10,20000),(5,11,13,20000),(8,9,13,20000),(5,11,13,20000),(8,9,13,20000),(5,8,10,20000),(5,11,12,20000),(5,11,12,20000),(5,8,10,20000),(5,11,13,20000),(5,11,12,20000),(9,11,13,20000),(9,11,13,20000),(5,11,12,20000),(5,11,13,20000),(8,12,12,20000),(4,10,12,20000),(4,10,12,20000),(8,12,12,20000),(4,9,11,20000),(4,9,11,20000),(8,9,13,20000),(9,11,13,20000),(9,11,13,20000),(8,9,13,20000),(4,10,12,20000),(4,10,12,20000)],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[(6,9,13,20000),(6,9,13,20000),(6,9,13,20000),(6,9,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(63691,[2839,2337,2663,2359,2090,2737,1832,2483,1882,2751,3440,2617,2710,2403,2554,3058,1838,2481,2359,2284,2093,2614,2309,2094,2580,2284]),(67131,[2789,2174,2567,1529,3045,2467,3302,2576,2259,2186,1973,3394,2809,3390,3479,3562,3772,2380,1357,3155,3385,3823,2152,2161,690,755]),(67543,[1610,2253,1538,1525,3077,2726,696,3005,3641,3975,2026,3599,2032,1680,3517,2112,2796,3262,2929,3944,2862,2129,2601,1790,2979,3239]),(69900,[2119,2661,1805,2046,3425,2397,909,2960,2708,3617,2317,3623,2244,1146,3525,2228,2891,3006,2884,3782,3808,2523,3065,1525,2875,3811]),(70163,[3209,1718,2065,2135,3327,2891,3335,2165,2534,1936,2105,4014,2951,3264,3488,4019,3664,2223,2034,3515,2711,3493,2450,2572,1454,891]),(65726,[1556,1772,1894,2254,3073,2642,2477,2840,2106,2204,2381,2175,3707,4332,2800,2833,3263,2543,2174,905,2550,1864,2297,2478,1848,4758]),(67619,[2401,3709,3425,3448,2891,2355,2997,3557,1740,1672,2349,3102,1741,3260,3650,1232,2397,2456,2706,3487,250,2580,2892,2088,2283,2951]),(69850,[3516,3010,1424,3618,2216,1352,2810,4037,2245,3111,1613,1584,3758,2649,2582,3221,2252,3547,2533,3296,2692,2153,1564,3328,3678,2061]),(68662,[3713,2551,3434,2059,3561,3518,2920,615,2532,3867,1964,1688,3476,3593,2957,1331,1859,2047,2591,3062,2809,1608,2746,2756,3046,2359]),(68730,[3471,2032,2740,2951,2014,2963,3764,3361,4221,1712,2943,1760,1363,1858,3857,3472,1274,2790,2695,2205,3224,1171,3714,2504,1772,2899]),(69099,[1839,3572,3008,3074,3476,3571,981,3174,2853,1936,2665,859,2220,2757,2379,3340,3333,1352,4410,2188,3187,3009,2583,3285,2628,1420]),(66733,[1505,2910,3236,3135,1086,1940,2782,1160,2077,3111,3073,3296,858,3077,1913,3009,2825,3035,3012,3647,3050,1981,1634,4329,1910,3142]),(66311,[3574,2563,2335,2271,1285,2577,3923,3699,4021,2131,2822,1932,1608,1635,3407,3159,1755,916,2729,2407,3462,1351,3494,2065,1927,3263]),(65777,[1349,1342,2163,3020,3134,2589,2519,2832,2029,2180,2291,2557,3493,4207,2453,3055,3023,2559,2121,925,2650,1662,2758,2464,1849,4553])]
private def n0_1 : LNR := [(65421,[3036,2447,2761,2598,2080,2291,1997,2473,2482,2680,3577,2766,3132,2405,3005,2302,2399,2590,2622,2145,2438,2007,2115,2670,2517,1886]),(70149,[3289,1899,2048,1186,3222,2751,3255,2484,2570,2134,2541,3036,2754,3712,3709,3846,3323,2647,1844,3398,2705,4069,2241,2942,1197,1347]),(67678,[2462,2060,1575,2143,3148,3219,571,3213,3117,3933,1959,3622,1729,1779,3266,1724,3006,3772,2785,3464,3498,2184,2424,1224,2335,3466]),(69637,[1895,2677,1747,1809,3383,2354,568,3222,3074,3648,2373,3803,2053,1157,3712,2249,2801,2887,2349,3910,3381,2424,2940,2745,2818,3658]),(61564,[2756,1873,2603,4033,1295,1574,2383,1242,4098,2117,1432,1883,2903,1877,2527,1308,3574,1699,1694,2089,2128,4323,2109,2053,2852,3139]),(65810,[1190,2605,2191,2235,3068,1746,2517,2166,1763,2201,2034,2806,4629,3676,2580,3215,2800,2522,2906,771,2494,1884,3044,2407,1908,4452]),(73457,[3236,4237,3616,3089,2490,2494,2799,3670,1740,1519,3269,2898,1611,3866,3591,1471,2805,2967,2585,3178,1022,3187,3513,1947,3290,3367]),(71231,[3682,2170,1283,4185,2447,2293,2762,3884,1964,2981,1283,1444,3452,2571,2396,3735,2199,4072,2857,3316,2325,2476,2070,3543,3618,2223]),(60882,[1886,3650,51,2697,3770,2472,3733,1517,2319,3086,3457,2701,1110,2062,1930,1546,1687,2678,2219,910,2140,3199,3241,2562,2968,1291]),(67105,[3258,2590,2690,2393,1795,2716,4526,3285,4298,1883,2700,1714,1529,1282,3825,3822,1424,1646,2883,2297,3401,1054,2718,2153,1560,3663]),(64699,[1675,3270,2780,2585,3605,3147,759,3335,3074,1432,2855,698,2291,3350,1491,2525,2715,803,4305,3021,3166,2838,2078,2722,2504,1675]),(65450,[1343,3164,2717,2927,3927,3203,944,2841,2831,1300,2994,462,2584,2780,1963,2924,2587,1068,4846,3179,2969,2908,2680,2682,2285,1342]),(65937,[1648,3693,3887,2475,2471,2139,3279,3920,1714,1539,2093,2931,1896,2989,3627,1288,3302,2774,2400,3073,209,2016,3223,1955,3138,2258])]
private def n0_2 : LNR := [(63088,[2895,2315,2740,2524,2153,2110,1966,2689,2390,2493,3504,2781,2767,2585,2734,2152,1994,2426,2495,2292,2278,2208,1791,2375,2435,1996]),(69591,[3204,2151,1537,1207,2744,2738,3583,1974,2709,2010,2746,3501,3296,3564,3369,3556,3695,2177,2303,3848,2797,3745,2616,2070,1443,1008]),(70537,[2480,2151,2022,2084,3618,2320,521,3379,3516,3763,2302,3392,1804,2214,3346,2142,2941,3736,2425,3702,3532,2339,2944,1379,3022,3463]),(66770,[3450,2414,3300,1879,2899,3380,2424,985,2514,3465,1180,2437,3684,3190,2905,1414,1134,1770,2571,2564,2434,1530,4106,4022,2927,2192]),(63305,[3002,2141,3170,3388,1777,2644,1751,1256,3483,1229,1806,1425,2903,1238,2605,1808,3284,3305,1676,2060,2509,4357,2254,2759,2364,3111]),(64346,[1179,2054,2187,2805,3013,1593,2839,2290,2078,2306,2244,2361,4070,4123,2511,2664,3194,2739,2834,772,2641,1598,2814,1609,1571,4257]),(69876,[3002,3849,3098,2687,2244,2984,3361,3757,2278,1729,2417,2844,1489,3892,3157,1406,2938,2836,2494,3190,196,2686,3295,1870,2974,3203]),(76481,[2089,3213,4058,2191,2847,3025,3630,3713,3825,3344,3442,4047,4201,1800,453,2813,1983,3284,3206,2281,2566,3605,2742,3035,2141,2947]),(63165,[1639,3800,842,2348,3968,2444,3834,1745,2237,2746,3299,2624,864,1943,2516,2002,1962,3199,1828,915,2778,3086,2516,2665,3790,1575]),(67782,[3191,2384,3192,2726,2034,2523,4374,3414,4023,1916,2684,1772,1541,1255,3904,3752,1755,1373,2669,2186,3764,846,2867,2034,2219,3384]),(68428,[2196,3153,2947,3740,1251,1705,2542,917,1928,3047,3075,3250,810,3404,1247,3302,2984,3291,2994,4142,3088,2041,2113,4184,1785,3292]),(69926,[2995,2722,1266,3828,1554,2410,3010,4204,1203,3467,1582,1303,4209,2020,2578,3100,2234,3396,2783,3507,3193,2498,2202,3001,3589,2072])]
private def n0_3 : LNR := [(62596,[2976,1970,2748,2400,2098,2326,1940,2582,1961,2698,3055,2974,2550,2212,2480,2967,1974,1989,2423,2227,1992,2560,2109,2321,2629,2435]),(69623,[2725,1949,2030,1652,2901,3157,3332,2160,2487,1509,2408,4023,3276,3445,3541,3594,3410,2639,2036,3622,2886,3348,2528,2693,1662,610]),(70283,[2717,2756,1368,3341,2186,2188,3315,3950,1953,3266,1523,1478,3695,2385,3180,3165,1923,3348,2771,3330,2524,2822,1130,3787,3905,2277]),(67395,[3468,2586,3652,2037,3322,3016,2696,1021,2573,3904,1764,2138,3189,3699,2668,1185,1337,1816,2150,3087,2894,1540,3153,3093,3307,2100]),(63614,[2896,2368,2589,3199,1595,2426,1830,943,4372,1326,1976,1859,3225,1642,2528,1914,2892,3174,1533,2326,2051,4042,2369,2700,2703,3136]),(66723,[997,2105,1676,2376,2896,2727,2613,2531,2077,2289,2687,2561,4022,4171,2644,3025,2748,2339,2273,1144,2600,2104,2926,2501,2040,4651]),(68272,[1609,2877,3165,3222,1287,2617,2654,1035,1825,3051,3335,2884,1038,2763,2119,2938,3288,3201,3016,3701,3162,2145,1782,4473,1998,3087]),(75404,[2517,2898,3887,2352,3726,2797,3744,3343,3446,3377,3665,3534,4084,1505,558,2595,2780,3223,3108,2549,2407,3266,2296,2643,2311,2793]),(60473,[2073,2512,971,2388,3696,1554,3501,2207,2545,2692,3175,2502,599,2381,2136,1551,1426,3595,2316,782,2666,2999,3368,2828,2828,1182]),(75641,[3530,1920,3998,2292,3292,3072,3655,3893,3611,3239,3335,3649,3335,1961,566,1785,4008,3015,3508,1979,2388,2686,2243,3230,2837,2614]),(69299,[3879,3021,3807,2465,2986,3243,2697,1074,2489,3991,1544,2373,3081,3891,2892,1432,1317,1809,2335,2719,3284,1814,3095,2652,3141,2268])]
private def n0_4 : LNR := [(64759,[3298,2325,2692,2161,1863,2485,1802,2596,2218,2859,3488,2712,2683,2529,2548,2838,2496,2234,2422,2154,2040,2456,2297,2432,2795,2336]),(70595,[2834,4009,3396,3736,2352,2977,2790,3663,1641,1998,2682,2875,2119,3139,4159,920,2910,3021,3097,2802,823,2789,3077,2479,1523,2784]),(70001,[3588,3315,1272,3436,2423,2199,3104,4006,1812,3146,1368,1412,3607,2393,2699,3258,2499,3227,2694,3062,2735,2534,826,3328,3482,2576]),(66717,[3771,2052,3785,1845,3203,2831,2987,1142,1905,3866,1611,1522,2938,3481,2549,1045,1643,2026,2403,3190,3307,2198,3305,2723,2870,2519]),(63814,[2433,2550,2780,3417,1342,2582,1858,1138,4181,1477,1678,1946,3451,1631,2384,1803,3276,2981,1196,2350,2049,4005,2580,2794,3030,2902]),(66976,[2062,3451,2956,2944,4090,2363,1019,2967,3113,1555,3067,797,2562,3043,1729,2955,3136,827,4546,2896,3026,2769,2595,2638,2388,1482]),(68196,[2040,3319,3066,3239,1193,1653,2581,1163,2741,3354,2756,3113,786,3699,1306,3606,2710,3878,3033,3718,2920,1762,2240,3677,1834,2809]),(75586,[1950,2650,3444,2479,2548,3889,3976,3932,3585,3748,3494,3983,3663,2346,801,2037,1993,2444,3259,2564,2863,3736,2387,2354,2698,2763]),(60247,[2625,3603,273,2476,4150,2310,3474,1903,1996,2670,3310,2396,905,1680,1865,1664,2228,2779,1848,992,2313,2573,2864,2602,3002,1746]),(64400,[2334,2864,2958,3920,1700,2580,2051,1022,4053,1987,1755,2069,3089,1481,2776,2293,3291,2312,1261,1971,2400,4213,2058,2063,2907,2992])]
private def n0_5 : LNR := [(63259,[2900,2252,2898,1995,1882,2326,1991,2487,1900,2276,2862,2662,2456,2312,2378,3068,1926,2668,2909,2141,2033,2865,2417,2242,2802,2611]),(69616,[2803,2218,2258,1668,2567,2860,3706,2466,2204,1267,2100,3939,2972,3505,3469,3427,3072,2681,2243,3460,3888,3792,2357,1960,1840,894]),(69535,[2331,2423,1717,2045,3165,2842,578,2934,2927,3426,2172,3805,2062,1614,3429,2051,2959,3395,3176,3606,3657,2164,3142,1472,2986,3457]),(68465,[2248,2166,2110,1799,3494,2339,790,3162,3012,3225,1722,4053,1674,1644,3433,1895,3193,3254,3113,3193,3582,2082,2353,1964,3328,3637]),(64361,[1037,1841,1977,2107,2846,2146,2858,2890,1579,2049,3038,1551,3979,3994,2420,2374,3011,2801,2074,1507,3260,1899,2986,1885,1776,4476]),(67885,[2181,3669,3421,3113,2734,2654,2688,3913,2229,1756,2610,2811,1592,3445,3552,1239,2667,2818,2156,3546,78,2412,3212,2418,2356,2615]),(68019,[3139,2507,1257,4007,2359,1939,2828,4039,1433,3232,1679,1019,3842,2024,2109,3236,1997,3673,2336,3815,2621,2339,2211,3158,3155,2065]),(66624,[3208,2522,2786,2978,2396,2651,4184,2569,3985,1864,3172,1726,1920,1072,3711,3727,1653,2080,2879,2614,2967,682,2507,1928,1700,3143]),(69482,[3251,2896,2868,2256,2335,2639,4196,3184,4005,1840,3093,1651,1637,1407,3793,3796,1977,1648,2661,2496,3219,1226,3035,2299,2570,3504])]
private def n0_6 : LNR := [(61848,[2639,1934,2627,1918,1785,2310,2106,2639,2259,2674,3154,2609,2670,2429,2560,2682,1993,2414,2646,2253,1883,2522,2027,2260,2743,2112]),(69928,[3065,2176,2237,1723,2816,2645,3321,2396,2223,1549,2272,4020,3295,3242,3603,3435,3639,2379,2083,3230,3568,3580,2619,2499,1624,689]),(68309,[2254,2566,1452,1837,3251,2320,690,2778,3290,3323,2297,3996,2091,1620,3418,1733,2425,3410,3254,3771,3500,2394,2454,1959,2618,3608]),(61697,[1926,2604,3327,3746,1603,2256,2105,1177,4074,1792,1429,1733,3160,1393,2759,1710,3489,2724,1066,2082,2400,3767,1879,2010,3040,2446]),(65324,[1391,1998,2451,2448,2997,1640,2740,2462,1124,1738,3139,2041,4018,3850,2685,2330,3070,2453,2435,1458,3444,1779,2591,2049,2100,4893]),(70853,[2791,3235,3706,2976,2645,1914,3136,3652,2177,1726,2629,2868,1737,3423,3358,1389,4040,3496,3235,3220,0,2304,3525,2172,2891,2608]),(61902,[1730,2838,1201,2676,3515,1733,3582,2189,1981,3416,2742,2156,949,1711,2376,1783,2031,3325,2552,673,2935,3497,3465,2871,2583,1392]),(65272,[1593,3062,2575,2685,3447,2824,1122,3331,3590,1780,2533,1019,1914,3548,1554,3075,2664,910,3989,2961,2953,2886,2533,2689,2591,1444])]
private def n0_7 : LNR := [(62991,[2828,2170,2938,2024,1961,2655,1970,2476,1977,2778,3035,2596,2573,2282,2603,3078,2138,2545,2689,2017,1938,2513,2115,2116,2728,2248]),(70933,[3424,2120,2343,1578,2857,2420,3588,2244,2247,1668,2302,3795,3064,3047,3781,3699,3691,2459,2431,3207,3426,3788,2713,2468,1496,1077]),(67365,[3341,2589,3745,1299,2743,3069,3021,1138,2635,3885,999,2065,2840,3904,2492,1467,1248,1971,2530,2932,3201,2049,3435,2982,3438,2347]),(63957,[1925,1924,2999,3863,1372,2571,2240,1054,4262,1409,2164,2109,3227,1679,2955,1325,3102,2841,1536,2429,2588,3841,2025,2290,3520,2707]),(67758,[1218,1496,1929,2874,3358,2569,2846,2229,1946,2070,2641,2845,3933,4339,2621,3222,3011,2475,2263,1227,2567,1794,2532,2215,2858,4680]),(73594,[2580,2795,3830,2533,2644,2923,3793,3805,3466,3371,3104,3999,3736,1910,140,1978,2497,2791,3312,2326,2768,3395,2528,2429,2214,2727]),(65652,[1896,3305,2492,3097,1130,2745,2619,1137,1734,2772,3399,2943,1653,2728,1322,2944,3465,2795,2589,4007,3017,1404,2098,3787,1753,2821])]
private def n0_8 : LNR := [(61699,[3017,2112,2769,2231,1775,2665,1996,2527,1895,2540,2818,2709,2542,2347,2546,2598,1993,2624,2695,1864,2207,2467,2026,2040,2424,2272]),(74235,[3472,2671,1209,4142,1483,2210,2873,4196,2063,3290,2049,1866,3828,2785,3015,3118,2393,2842,3180,2968,3039,2991,2131,3610,4437,2374]),(68204,[3131,2247,3781,1510,3238,3630,2969,721,2254,4097,1376,1932,3347,3246,2749,1645,1995,1898,2847,2986,2484,1675,3365,3247,3480,2354]),(65663,[2521,1744,3128,3045,1973,2528,1967,1248,3685,1354,2764,1645,3063,1074,2736,1982,3132,3068,1169,2760,2067,4438,2762,3168,3326,3316]),(68384,[2430,3034,2929,3881,1389,2483,2284,1254,1617,3055,2957,3563,706,3275,1254,3594,2973,2212,2601,3516,3073,2321,2367,4256,2043,3317]),(75069,[2540,2846,4223,3027,3492,2823,3502,3719,3508,3288,3444,4008,3768,1731,817,2206,2251,3109,3223,2367,2745,3191,1856,2778,1906,2701])]
private def n0_9 : LNR := [(62478,[2377,1648,2835,2510,2474,2707,2425,2572,1711,2406,2393,2693,2279,2054,2309,3054,1884,2190,2733,2574,2083,2830,2289,2064,2811,2573]),(65788,[2942,2376,2245,1350,2372,2290,3094,2675,1992,801,1963,4197,3171,2705,2862,2936,3858,2476,2356,3049,3311,2414,3017,2750,1991,595]),(68880,[2125,2233,1679,2144,3748,2885,438,3195,3399,4186,2106,4000,2002,1385,3640,2212,3271,3271,2411,3661,3362,1881,2402,1479,2643,3122]),(64775,[1148,2150,2181,1778,3419,2256,2131,3234,1629,1711,2583,2211,3499,3310,2545,2690,2921,2389,1119,1459,3208,1791,2854,3498,2191,4870]),(66883,[3766,2436,2749,2058,2440,2725,4446,3325,4060,2350,2536,1330,1033,1702,3363,3671,2537,2182,2519,2317,2906,1022,1998,2257,1869,3286])]
private def n0_10 : LNR := [(62465,[2871,1871,2856,2430,2418,2536,2269,2680,1798,2244,2320,2679,2097,2358,2011,2911,1774,2304,2660,2508,2259,2971,2028,2141,2856,2615]),(68737,[3727,2419,1597,2002,2433,2466,3022,2207,1904,673,2482,4264,3420,3123,2559,3156,3622,2214,2100,3579,3913,2857,3808,2161,2244,785]),(62306,[2628,2366,2926,2910,1686,1101,1744,1641,4583,1917,1918,1491,2988,2032,2312,2060,3677,2436,830,2508,2305,4132,2518,1927,3044,2626]),(59788,[2227,2546,541,2964,2965,1809,3603,2172,2071,3608,3367,2501,990,1671,2082,1043,2692,2007,2444,1030,2379,2952,3285,2708,2655,1476])]
private def n0_11 : LNR := [(65533,[3031,2772,2716,2277,1817,3329,2061,2464,2164,2759,2537,2431,2364,2548,2465,3229,2640,3019,2705,1717,2330,2638,2448,2053,2655,2364]),(68339,[3362,3077,4164,1953,3266,2569,2252,1040,2848,4088,1861,2167,3680,3719,3163,1659,1402,2164,1911,2767,2861,1253,3221,2915,3310,1667]),(72235,[2616,3297,3170,1789,2604,2935,3401,3534,3582,3313,2553,3942,4252,1607,597,2268,2295,2408,3335,2076,2006,3428,3088,3510,1625,3004])]
private def n0_12 : LNR := [(63902,[2212,2070,2771,1607,2034,3074,2560,2501,2149,2723,2734,2244,2200,2517,2329,2979,2365,2831,2557,2712,1977,2616,2367,2006,3196,2571]),(67105,[1313,1140,1840,3105,3040,2719,2470,3083,2484,2007,2877,2772,3596,4504,2286,3174,2886,2672,1058,1125,2889,1336,3305,2894,2672,3858])]
private def n0_13 : LNR := [(64704,[3035,2265,2967,2143,2461,2677,1715,2586,1888,2892,3198,2477,2470,2167,2512,3263,2338,2417,2297,2209,1924,2668,2443,2410,2766,2516])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2573 172128554 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2573 172128554 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2573 172128554 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,5,6,7,9,10,11,15,16,20]
private def cSh1 : LNN := [[11,0,1,1,0,2,3,4,6,7,8,7,11,2],[0,11,0,1,1,6,2,3,5,11,7,8,7,3],[1,0,11,0,1,5,6,2,4,10,11,9,8,4],[1,1,0,11,0,4,5,6,3,9,10,10,9,5],[0,1,1,0,11,3,4,5,2,8,9,11,10,6],[2,6,5,4,3,11,0,1,0,2,3,7,8,7],[3,2,6,5,4,0,11,0,1,6,2,11,7,8],[4,3,2,6,5,1,0,11,1,5,6,10,11,9],[6,5,4,3,2,0,1,1,11,3,4,8,9,11],[7,11,10,9,8,2,6,5,3,11,0,2,3,7],[8,7,11,10,9,3,2,6,4,0,11,6,2,11],[7,8,9,10,11,7,11,10,8,2,6,11,0,2],[11,7,8,9,10,8,7,11,9,3,2,0,11,6],[2,3,4,5,6,7,8,9,11,7,11,2,6,11]]
private def cU1 : LU1 := [[],[],[(5,7,9,20000),(7,9,11,20000),(7,9,11,20000),(5,7,9,20000),(3,5,13,20000),(8,10,13,20000),(8,10,13,20000),(3,5,13,20000),(5,7,9,20000),(3,5,13,20000),(5,7,9,20000),(3,5,13,20000),(8,11,12,20000),(4,9,12,20000),(4,9,12,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(7,9,11,20000),(4,9,12,20000),(4,9,12,20000),(7,9,11,20000),(8,10,13,20000),(8,10,13,20000)],[(5,8,10,20000),(8,9,12,20000),(8,9,12,20000),(5,8,10,20000),(5,8,10,20000),(5,8,10,20000),(7,9,13,20000),(7,9,13,20000),(7,10,11,20000),(7,10,11,20000),(8,9,12,20000),(7,9,13,20000),(7,9,13,20000),(8,9,12,20000),(7,10,11,20000),(7,10,11,20000)],[(5,9,12,20000),(5,9,12,20000),(5,9,12,20000),(5,9,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(119534,[3732,3764,3860,3106,4776,3655,3438,2975,4014,3683,3328,3651,4472,3979,3575,3772,4116,3711,2917,3893,4440,2943,3094,4456,3809,3821,3242,4988,3430,4161,3124,3609]),(119989,[3679,4546,4362,2415,3240,6317,5349,4442,2992,2786,3510,4053,2229,4479,3246,4164,4722,1619,3718,6461,3588,4409,3758,4437,4820,2263,4330,3371,3420,1940,2818,2506]),(112001,[2704,2217,3508,3320,3361,1488,5442,3519,6290,4163,4093,5253,1594,3387,4660,3810,4379,4615,2510,4148,2705,4461,3380,2123,2168,4045,2555,3762,5061,3510,1470,2300]),(114952,[4230,2972,3252,3387,1932,2012,6174,2930,6775,2900,3738,5084,2427,2840,3838,3110,2622,4723,1643,4046,4245,4793,4697,2862,3132,2708,2718,3656,5204,4714,2181,3407]),(116641,[3213,4631,4049,2588,3571,6079,5071,5718,2308,4289,4089,3655,1782,3564,2280,4074,4656,2738,2525,5074,3031,4537,4308,4617,4833,2063,3801,3498,2947,3060,1660,2332]),(118555,[3498,5708,2324,3310,4437,3880,2128,2333,4888,2990,5235,2000,3523,3040,3257,5140,3055,3453,5538,3838,1415,3752,4680,2849,3248,2615,4418,4671,5357,4111,2657,5207]),(125812,[2886,4531,3387,3318,3476,3078,3720,4207,4247,5292,1423,4265,2239,2882,4930,3364,4175,5027,5446,4626,3651,2103,4478,5179,3625,4558,6080,2803,2187,5117,4908,4604]),(106924,[2724,3007,2184,3841,4254,3927,3560,2029,3383,5294,2660,3350,5254,3106,3855,4472,1809,4321,4754,3694,3648,3271,4810,4205,4013,3049,1284,1356,2608,1590,3367,2245]),(121605,[2823,1674,4061,4650,3167,4123,4588,3708,3778,3827,2179,2602,5216,2856,2363,6152,4925,3837,2807,3351,2911,5128,2122,2519,4743,5390,4671,3319,4242,3316,4766,5791]),(115936,[2355,2782,4493,3562,2198,2841,2433,4698,2148,5408,5247,3464,5613,2061,4685,2675,1938,3128,3491,5186,5294,2825,3675,2786,2853,2738,5119,4712,5068,3020,3760,3680]),(117233,[2378,2794,4736,3154,3816,3176,4085,4754,2822,2406,4179,4449,2755,4226,3758,6166,1794,1662,4129,924,4523,3442,5092,4548,3104,5211,3318,3869,3515,5061,4750,2637]),(116022,[3066,2178,4567,4213,1894,3484,2727,4284,2355,4776,5331,2617,4709,2859,5315,1819,2023,3543,3749,4890,4789,2436,3828,3053,3600,4691,5636,5069,4607,2748,2745,2421]),(111810,[3975,4528,3544,5519,717,2801,4074,3040,1649,3360,4138,2084,3903,6059,3583,3442,5636,4344,3669,2381,3431,2806,2130,5214,2230,1995,3064,2819,4040,4413,3253,3969]),(118782,[3921,5406,604,3283,3545,4092,1982,3721,4928,1978,4808,2479,4335,3006,3430,4633,4080,2669,5887,3827,2673,4039,4914,2913,3211,4438,3805,4408,4963,4213,2060,4531])]
private def n1_1 : LNR := [(122178,[3911,3539,4358,3669,4874,3619,3163,3189,3603,4118,3974,4560,4396,4314,3650,4083,3782,4226,3161,4185,3601,3600,3223,3994,3800,4373,3613,4378,2890,4030,3561,2741]),(115776,[4143,4030,4952,2904,3217,6401,4798,4152,2515,3081,3918,5482,2223,2117,1838,4529,3757,1152,2346,6061,3243,3869,4309,4537,4222,2629,3547,3042,3641,3022,2162,3937]),(112883,[1750,3937,3184,3897,2712,2962,5876,2993,6219,3663,3523,5035,1865,3345,3339,2949,2901,5858,2717,3685,4394,4576,3558,2648,3343,2670,2524,3938,4858,3942,2511,1511]),(111555,[2225,2958,3221,4075,2564,1946,5731,2607,5987,3573,2711,5617,1641,3248,3900,3850,3929,4045,3888,3552,4559,4462,2973,1594,2765,3414,2651,4859,4214,4684,1415,2697]),(127130,[3620,2608,4248,4917,2894,3188,4898,4439,4169,2631,1187,3016,5576,3201,3002,5819,4608,3942,3474,3745,2655,5520,2649,3452,5950,4316,4238,4436,4932,3243,5647,4910]),(120381,[3556,5633,2497,3153,5077,3799,2308,3391,5020,2591,5108,2169,5047,2734,3219,4896,2981,3606,5968,4135,1487,4053,4114,3039,3394,3227,4734,3351,4870,5110,2123,3991]),(125685,[2482,4330,4184,2067,2969,3558,3167,3978,4511,5378,2991,5032,2557,2887,3982,3921,4358,5538,5496,4507,4168,1880,3814,4853,2848,4130,4979,2623,2332,4093,5178,6894]),(108767,[3806,4871,2822,2719,3974,3449,4426,1595,3712,4902,2616,3755,3977,5200,4298,1477,2114,737,2520,2436,2117,3860,2047,2477,3630,3050,4675,3447,3456,4587,5659,4356]),(117468,[4118,5652,5216,5551,1766,1633,4696,4154,3498,2685,5100,2333,4553,5131,3192,2898,5754,3395,3422,2934,2674,2489,3510,5528,1659,3063,2676,3934,2929,3559,3662,4104]),(114060,[3063,2447,4561,3013,2298,2611,3435,5205,2184,4739,4441,2474,5840,1587,4393,979,1857,3738,3941,4344,4809,3183,3862,3684,3985,3409,5097,5630,4526,2998,3084,2643]),(111865,[3153,1547,3374,2686,3345,3107,2365,5028,3563,3091,4129,3468,1659,4887,4102,6367,2205,2500,3179,1089,3534,3856,4232,5902,2671,3455,2972,4293,4499,4041,4549,3017]),(118551,[3182,3285,3233,3490,2303,3247,2850,4123,2192,4618,4835,3921,5041,1690,6504,2024,4530,3057,2866,3340,5241,3778,4351,3791,3525,3928,6525,4689,5347,2222,2759,2064]),(124218,[4654,4155,2599,1857,2160,2875,4481,4753,3897,3893,3128,4516,2044,3995,4458,4047,3427,6132,4864,5254,4251,1685,3859,3959,4151,4300,5443,3383,1473,3960,4934,5631])]
private def n1_2 : LNR := [(117974,[3731,4345,3883,2726,4352,3070,3321,3425,3362,4094,3682,4214,4539,4059,3721,4063,3988,3562,2795,2922,4203,4216,3710,3146,4295,3135,3715,3500,2922,4561,3210,3507]),(115525,[3143,4372,4776,3684,3493,6256,5344,4837,2389,3936,2382,4287,2179,3233,2381,4636,3908,656,3623,4647,4063,3949,3521,4082,3843,3007,4280,4428,2796,2268,1183,3943]),(115156,[4014,3102,3816,3536,2302,1338,6191,3118,4886,3534,3820,4892,1825,4728,3717,3610,1860,5260,4180,4652,4200,5897,3141,1113,2338,3410,2803,4477,4380,3410,2178,3428]),(102881,[4009,3787,3829,2144,3123,3215,3323,2073,5472,5173,3271,3843,3864,3816,2986,816,1278,711,4003,2548,1627,4283,989,4279,3524,3944,4129,2757,2988,2352,5250,3475]),(130932,[2773,2396,3502,3717,3892,3710,5108,5055,4637,3012,2920,3509,6141,3396,2221,3874,6096,5054,3648,3656,3273,5817,2549,4120,5285,3991,4785,4188,5417,2474,5769,4947]),(126984,[3731,6188,2309,3396,4084,5512,3041,2070,4508,3408,5128,1876,4162,3467,3335,4222,3892,3649,5848,3801,2438,4211,5596,2801,3272,5327,5385,3850,5721,5126,2185,3445]),(120897,[3439,3682,2081,6786,4772,2905,4221,4301,4486,5905,2931,3299,5484,5189,3823,4398,2872,3424,4941,4268,4452,2498,4633,4480,4560,3629,2528,759,2965,1783,3293,2110]),(112109,[5188,1310,5586,3870,4413,4605,1619,3639,4056,2812,2752,4742,3222,4235,1225,1026,4435,5188,4580,2000,3858,2265,5836,2413,3727,2568,3629,3677,4126,3071,3922,2514]),(113937,[3617,4539,4216,5519,1268,2321,3896,3594,1428,3568,4950,3269,4417,4036,2593,3466,6192,3830,4563,4089,2232,2996,2666,5051,1450,2980,2284,3174,2123,5652,4492,3466]),(115800,[4004,3962,2363,5401,5315,3998,2244,5107,3138,2419,5125,3594,1566,2108,5698,1836,3746,4122,2450,3776,3720,4591,2019,2815,4742,4441,2224,2603,3184,4225,4400,4864]),(108457,[3040,1434,3265,2405,4926,1797,3428,3949,2149,989,3521,1991,1760,4395,4312,5435,2310,1889,3760,2288,3953,3527,5174,5575,3696,3920,3074,4910,4028,4214,5024,2319]),(117334,[3625,3341,2069,4375,4240,4417,4687,2846,2750,6278,3436,3623,5461,4011,5309,4777,2680,4466,3832,3503,2929,2811,6124,4272,3887,2979,477,2247,3507,564,3745,4066])]
private def n1_3 : LNR := [(116513,[3998,3356,3717,3025,3982,3027,2455,3326,3753,4440,4179,4332,4103,4142,3664,4413,3731,3922,2990,3860,3963,4338,3151,3904,3510,3147,3884,3953,2535,3282,3154,3277]),(114968,[3045,3329,4358,3032,3069,6018,5431,5318,2309,4370,4426,4640,1883,3906,2786,4914,4781,1058,2848,5499,1914,2746,3721,2996,4694,3235,3221,3639,2804,2863,2409,3706]),(123042,[3533,3154,2762,5512,5124,3832,5635,2244,3395,5887,4369,3509,5572,4408,4601,3871,2655,4417,4777,3906,3792,3069,6294,4407,3721,3528,1283,1260,3271,1128,4049,4077]),(111817,[3901,3459,3326,1976,4621,4660,4458,1805,3868,5032,3400,2872,3598,4755,2920,749,2185,1647,2748,2856,2800,4953,2273,4712,2491,5036,4312,3017,4106,4703,4956,3622]),(118159,[1586,2317,3861,5464,3773,2788,3986,3205,2850,2659,1695,3592,5084,2590,2484,5014,5003,4708,2384,2847,1248,5200,2575,4547,5511,5151,5564,4368,4684,2381,4013,5027]),(129218,[3535,3904,4536,1178,3443,3729,4289,3664,4585,3629,2394,4576,2321,4241,5557,4082,3555,6312,6151,4470,4268,1692,3698,5585,3887,4383,5738,2502,2786,4445,4305,5778]),(119138,[2732,3875,3828,5495,5275,4561,2485,4745,2940,2376,4610,2988,2398,4471,5761,1511,2878,3968,3759,3741,4645,5563,2296,2260,5491,3839,1884,2987,1937,4908,3454,5477]),(108998,[5177,1195,4140,3496,4693,4402,1477,3607,3311,3153,1952,5113,3236,3577,2062,1656,5656,3726,4609,1932,3849,2574,5063,2288,3407,1507,3441,2701,4973,3715,3931,3379]),(108672,[5469,2535,4461,2707,4256,3773,2805,4028,3327,2299,2466,3543,3996,4503,1719,2609,5201,3878,3979,1211,4609,2331,4959,196,4089,3806,3732,3006,3204,2882,3289,3804]),(111660,[4510,5051,3955,4562,4925,2794,1152,4769,3457,2325,2892,2434,1467,1846,5712,2638,3881,3012,3028,5008,4538,4736,2294,2673,3749,4666,570,3039,3028,3715,3905,5329]),(105308,[4811,4281,2946,2158,3038,3497,3718,2839,5171,5086,3501,3684,3773,3079,3298,1157,1759,843,3149,2717,1267,3556,1548,3692,3724,5207,3777,2766,3318,3201,5631,3116])]
private def n1_4 : LNR := [(119484,[4833,2914,3377,3204,4429,3926,3588,3136,4219,3951,3896,3501,4581,3934,4227,3744,3830,3660,3042,3969,4012,3528,3763,4098,3419,3483,3291,4611,2619,3765,2929,4005]),(122463,[3282,3924,4306,1651,3705,3996,4148,3332,5330,4150,2571,2897,1722,2196,4303,4045,4666,6132,4486,4506,5092,2300,3794,4787,2247,4523,6182,1805,2833,3610,4989,4953]),(113492,[2590,4439,2317,4902,5147,2860,4300,1565,2148,5081,2833,4393,4314,3293,3512,4212,2684,4796,3047,3464,3534,3484,5316,5354,3643,3917,2304,1647,4693,941,2928,3834]),(111921,[4682,4972,2698,4644,4038,3042,4612,3199,5247,3920,2596,4375,3687,4866,3148,1878,1733,203,2772,3015,2807,2881,2664,3483,3706,4463,5679,2557,2783,3406,4790,3375]),(125040,[2785,5505,2605,2505,5002,2887,1655,3098,5483,3394,6342,3060,4297,3662,2584,4555,4432,2739,6411,4349,2972,4087,3594,3835,4732,2360,4168,4370,6155,3384,3177,4856]),(116717,[3149,1800,3150,2763,5424,2581,4109,4768,2154,1637,3590,3556,2659,3893,4106,5489,2475,2446,4636,2428,4653,3757,5202,5356,2956,3676,3065,4398,4064,4677,6017,2083]),(119051,[2843,4627,4427,6156,5849,4710,2251,4540,2708,4000,4190,2691,1977,2974,4698,2616,2725,4513,2589,3716,3915,5323,2910,2348,3323,3147,2391,3702,2487,4929,4898,4878]),(111960,[4446,4955,4906,4950,855,2107,3739,3509,2739,2080,4214,2195,4765,4443,2819,3214,5344,3120,4286,3538,3835,3127,3019,5304,1848,3578,1736,2096,2717,5340,3221,3915]),(105508,[5579,1560,4827,3245,2862,4511,317,3265,3215,3187,2547,4103,2481,3925,1270,1812,4137,4669,3531,2150,3917,2773,5820,2035,4109,2984,3437,3062,4487,3256,3346,3089]),(120272,[2869,1579,2377,4569,2749,3618,4305,4112,3939,2605,2199,2459,5500,3013,2645,4437,4805,4246,1522,3298,2697,4993,3406,3663,6446,4312,4433,3819,4770,4484,5296,5107])]
private def n1_5 : LNR := [(117006,[3689,3546,3733,3864,4638,3666,3672,3266,3713,3062,3578,3494,4048,3991,2963,3302,3031,4008,3250,4750,4004,2244,3057,3831,3823,4048,3266,4643,3478,4232,3821,3295]),(113093,[2385,4931,4506,3131,2847,7056,4562,5911,3093,3630,2459,4051,2794,3820,2611,4108,3662,1899,2595,5032,2655,3214,4107,4666,3711,2023,3881,3300,3197,2797,1795,2664]),(115204,[2085,2326,2859,3596,2368,2216,5043,3511,5660,3570,2886,5698,3401,4232,3535,2476,2846,4355,3506,4685,3869,6073,5142,2153,2323,2806,2894,4309,3810,5785,2509,2677]),(113429,[3589,2989,4279,3272,4425,6842,4697,4971,2181,3437,2352,4515,1954,3447,3676,3650,4680,1683,3750,5386,2228,3252,3627,3851,3411,1805,3791,3306,4261,3127,1777,3218]),(123859,[4090,5795,1923,3182,3416,5006,1979,3307,3695,3132,5412,2999,3744,4248,2657,4313,3588,3642,5165,4179,1624,4207,5485,2050,2739,5295,4100,4651,5871,4669,2863,4833]),(123493,[2834,4596,3784,1076,2880,3339,4050,3877,3643,4074,1962,4171,2292,4997,6031,3289,3901,6346,5130,3872,4287,1938,3558,4976,3687,4054,5138,2543,2923,4721,3634,5890]),(120188,[3446,2874,3167,3748,1030,3548,2779,4311,2244,5070,4628,3175,5112,2441,4882,2341,3517,3321,4070,3787,6805,3099,3541,3854,5037,3744,5248,5225,5778,2719,2913,2734]),(115139,[3086,3094,2181,3590,4568,3212,3548,4736,2331,2572,4252,4181,2128,4109,3884,6690,2939,3198,3949,1404,4262,4287,3780,4267,2497,3232,3950,5222,2693,3461,6245,1591]),(118783,[3307,3391,4947,3781,2756,2705,4250,4167,1787,5316,5239,2977,4021,1731,5065,2532,2745,2648,4138,3023,5890,3188,3151,3407,4010,3743,5143,5999,4901,2658,2048,4119])]
private def n1_6 : LNR := [(118230,[3989,3826,3414,3416,4122,3859,2733,3631,3985,3582,3521,4682,4864,4330,3865,3881,3343,4185,3074,3914,4063,2991,2668,3814,3508,3723,3341,4508,2770,3657,3497,3474]),(114861,[3153,3668,3657,1742,3313,5966,4394,7306,1568,3514,3439,4606,2739,4837,2273,3861,4090,2045,3410,5926,3383,4144,3582,3750,3655,2662,3034,2729,3753,2892,2355,3415]),(109835,[1796,3262,3265,4281,1871,2423,5262,3551,5903,4133,2905,4792,2133,2713,2933,3685,2839,4782,3148,4458,4269,4663,3847,1490,1483,3349,1633,4782,3824,4920,2746,2694]),(125876,[3925,2371,4675,5395,2918,4800,4916,4577,4154,2832,2187,3586,5110,2647,2980,5684,4291,4967,2918,2422,2316,4791,1858,3463,4522,4090,4381,4102,5587,2703,5553,5155]),(123049,[4488,6355,1888,3351,4240,4360,2166,3298,4059,3035,4849,2573,3951,3682,3751,4500,3503,4185,6551,3446,1633,4518,4454,1993,2923,4439,4592,4977,5239,4058,2654,3338]),(112592,[5570,3602,4253,4722,1170,2211,4665,2821,1811,2819,5475,3033,4387,4176,4034,3759,5514,4250,3408,4334,1838,3036,2895,4626,2137,2284,2922,2372,2763,4560,4298,2847]),(120480,[3024,3216,5216,3866,3390,2525,4114,4407,2279,5570,5221,2719,5587,2444,5880,2706,3131,2751,3828,3447,5441,2734,3563,1943,4610,3518,5701,4515,4686,2701,3170,2577]),(118006,[2607,3226,3891,3597,3988,3228,3416,3373,3492,1434,4029,3882,2031,4517,4174,6030,2866,2272,4007,2136,5333,4498,5606,4723,3196,3905,4093,5094,2956,2976,5927,1503])]
private def n1_7 : LNR := [(121838,[4276,3495,3280,3158,4937,3747,4512,3491,3385,3857,3581,3942,4386,3656,3808,3213,4219,3668,3574,3474,4292,3240,3181,4258,3968,4189,2784,4665,3749,4478,3483,3892]),(114040,[2329,2708,3818,3816,3672,2368,5036,4097,6625,3819,3436,4613,2558,3998,4498,3214,3317,4638,1832,4002,3119,5211,4246,2276,865,3210,2168,3801,4958,4603,1982,3207]),(108183,[5452,4451,2750,2266,2736,3964,3926,3082,4865,4768,3516,3943,3495,3922,3524,1464,1450,1254,3439,1765,2056,5314,1494,3669,3300,3931,4310,3339,2844,2783,5477,3634]),(117743,[3907,2117,3406,4157,2938,3944,4341,4461,3021,2277,2065,3229,5578,4053,3401,4964,4908,5494,2876,2350,2404,5093,2321,1563,4650,5535,5057,3809,3334,1772,3816,4902]),(111531,[6039,2031,5491,3519,4541,3988,1899,3174,3262,3246,2878,4928,2570,3172,1712,2250,5247,4439,4074,1705,3948,2183,5465,1773,4513,1979,3829,2783,4564,3104,4592,2633]),(112275,[5050,3927,5249,5141,1330,1898,3573,2753,3128,2825,4756,3003,5251,4143,3281,4545,5885,2094,4572,3628,3115,3255,2476,4732,1816,2476,2645,2664,1667,4897,3323,3177]),(116469,[2778,4280,4426,5321,5053,4456,1810,3433,2978,2655,5080,2756,1219,4013,5341,2254,3281,4314,3359,4376,4558,5177,1707,2239,5697,3719,1865,2792,2864,3709,4174,4785])]
private def n1_8 : LNR := [(115251,[4165,4243,3673,3637,4844,3578,3670,3374,3383,3182,3314,3651,3995,3355,2395,3311,3244,4414,2833,3695,3926,2877,2856,4337,3349,4210,3453,4110,3850,3739,3110,3478]),(121950,[4385,4700,4324,1141,3356,2273,2827,4133,4247,3551,1640,3915,1901,2266,5836,3608,4867,4932,4405,5296,4386,2908,4220,4633,3260,5701,4555,1840,3252,3493,4727,5372]),(118015,[3810,3588,2184,4843,4153,4445,4652,2435,2738,6227,3755,3253,4682,4347,4069,4260,2241,4339,4221,3957,3871,3213,6060,4202,3615,4360,944,1893,3697,103,3834,4024]),(111300,[2558,2249,2137,2789,4547,2993,3830,4187,1682,2193,3670,2911,2530,3883,4127,5916,3203,1851,3488,1871,4664,3590,4952,4896,2579,4033,3467,5455,3251,4075,5701,2022]),(115683,[3402,3931,2835,5711,4230,4628,2368,4546,2895,2430,5041,3628,2211,3023,5273,2013,2871,4356,3078,3346,4611,5359,2271,2842,5446,3124,2215,3318,1342,4644,3313,5382]),(114432,[4514,4508,5594,4759,1440,1779,4415,2901,2134,3876,4612,2011,3982,4508,2642,3421,6072,3974,4143,3501,2370,4073,3534,5124,2440,2132,2771,3147,2347,4798,3758,3152])]
private def n1_9 : LNR := [(119532,[4164,3741,3108,4098,3824,4670,3293,2871,4311,4027,3660,3579,3719,3595,4030,3978,4152,3605,2632,3904,4624,2800,3245,3973,3549,4170,3403,4517,3369,4107,3898,2916]),(112447,[3260,5374,4243,2296,2450,6058,4424,5685,2804,3114,2934,3798,2711,4125,2674,4335,3584,2579,2454,5302,2870,3365,3772,3634,5218,1746,3526,3279,3056,2826,2568,2383]),(121240,[3845,6234,2171,3436,4000,4610,3182,2061,3977,2721,4810,2059,4070,2019,3245,4556,3246,4172,6052,2996,2052,4506,4886,3232,4454,3244,4549,4610,4916,5720,2017,3592]),(122068,[3384,3769,4225,1855,3638,3302,4398,3188,4494,4288,2539,3273,1261,3380,3946,4325,4117,6123,5705,5182,4851,2682,3184,4266,2862,4511,6534,2463,1795,3200,4274,5054]),(108614,[2040,3280,4216,4013,2387,2021,2322,3561,1055,4969,4220,3534,4284,2019,4766,2528,2520,2732,3021,3977,4716,2029,3083,3161,3964,3478,6059,4254,5464,3354,2370,3217])]
private def n1_10 : LNR := [(120892,[4524,3457,3186,3755,3831,4659,3509,2984,4393,3705,3784,3751,4457,3251,4485,4198,4174,3605,3122,3689,4499,3066,3303,4056,3969,3733,3541,4256,2966,4352,3604,3028]),(119864,[2489,1356,4331,5121,3192,3341,3416,3252,4271,2069,2458,4090,5280,2958,3363,5313,4945,4169,2648,4015,1899,5710,2799,3214,4797,4963,5805,3872,3454,1713,4441,5120]),(132917,[4023,5902,3743,3669,4790,3724,2372,2916,5099,3079,6300,3131,3985,4659,2760,4725,3902,3578,5725,4872,2156,3921,4565,2670,4909,4287,4118,4428,6511,5211,3070,4117]),(113653,[4262,4717,3581,6102,2377,1098,4597,4207,3378,3391,4284,1869,4437,4728,2737,3531,6133,2996,4281,3555,3924,3337,2611,5293,2268,2472,3880,1436,2548,3877,3157,2589])]
private def n1_11 : LNR := [(118334,[4054,4736,4271,3484,4340,3553,3134,2959,3948,3882,3567,3355,4043,4159,3578,4067,3278,4201,2053,3793,4312,3651,3284,3940,3831,3222,3672,4416,3143,3448,3575,3385]),(122887,[4250,4872,3684,4975,4314,5794,5105,6493,3592,3190,2404,4888,2818,4358,2871,4354,3324,1544,3356,6031,3279,3217,4258,4902,4430,2813,4542,2282,3866,3047,1575,2459]),(124088,[2858,5802,2309,4043,4529,4624,1562,3702,4527,3262,5268,2996,5378,3944,3374,4675,2712,4189,6204,3554,1515,3709,5010,2672,2982,3254,4714,4535,4445,5004,2423,4313])]
private def n1_12 : LNR := [(116221,[3773,4048,3621,2776,3757,4139,3701,3784,4170,3107,3901,4016,4720,3421,3795,3360,2962,4525,3017,3597,3677,2314,3097,4292,3689,3975,2898,3469,3638,3856,4046,3080]),(131713,[2837,2839,4941,5656,2844,4734,5245,4473,3579,3608,1912,3904,5821,2757,2144,4893,4508,4599,3640,2373,2921,4946,3628,3418,5390,5810,4273,4579,3793,4741,5514,5393])]
private def n1_13 : LNR := [(117181,[4170,3228,3942,3366,4183,4227,3192,2729,3902,3699,3432,3107,4171,4299,3064,4154,3640,4108,3083,4302,4456,2996,2705,3859,2733,4281,3449,4236,3833,3573,3445,3617])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 3072 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 9437184 3653 427021088 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 9437184 3653 427021088 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 9437184 3653 427021088 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,3,4,5,6,7,8,10,11,12,13,15,16,20]
private def cSh2 : LNN := [[11,1,0,2,3,4,5,7,8,9,10,7,11,2],[1,11,0,4,5,6,2,9,10,11,7,10,9,5],[0,0,11,3,4,5,6,8,9,10,11,11,10,6],[2,4,3,11,0,1,1,2,3,4,5,7,8,7],[3,5,4,0,11,0,1,6,2,3,4,11,7,8],[4,6,5,1,0,11,0,5,6,2,3,10,11,9],[5,2,6,1,1,0,11,4,5,6,2,9,10,10],[7,9,8,2,6,5,4,11,0,1,1,2,3,7],[8,10,9,3,2,6,5,0,11,0,1,6,2,11],[9,11,10,4,3,2,6,1,0,11,0,5,6,10],[10,7,11,5,4,3,2,1,1,0,11,4,5,9],[7,10,11,7,11,10,9,2,6,5,4,11,0,2],[11,9,10,8,7,11,10,3,2,6,5,0,11,6],[2,5,6,7,8,9,10,7,11,10,9,2,6,11]]
private def cU2 : LU1 := [[(2,7,8,20000),(2,7,8,20000),(1,7,10,20000),(1,7,9,20000),(1,8,10,20000),(1,7,10,20000),(1,8,10,20000),(1,7,9,20000),(4,7,12,20000),(4,7,12,20000),(5,10,11,20000),(5,10,11,20000),(1,7,10,20000),(1,7,10,20000),(4,7,12,20000),(1,10,11,20000),(4,11,12,20000),(4,11,12,20000),(1,10,11,20000),(4,7,12,20000),(2,7,8,20000),(2,7,8,20000),(1,7,9,20000),(1,7,9,20000),(1,8,10,20000),(1,8,10,20000),(5,10,11,20000),(1,10,11,20000),(1,10,11,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(7,10,13,20000),(7,10,13,20000),(3,10,11,20000),(7,10,13,20000),(7,10,13,20000)],[(3,7,12,20000),(3,7,12,20000),(4,6,7,20000),(4,10,11,20000),(4,10,11,20000),(4,6,7,20000),(4,6,7,20000),(4,7,13,20000),(4,7,13,20000),(4,6,7,20000),(3,7,12,20000),(4,7,13,20000),(4,7,13,20000),(3,7,12,20000),(4,10,11,20000),(4,10,11,20000)],[(4,11,12,20000),(4,11,12,20000),(5,8,10,20000),(5,8,10,20000),(5,8,10,20000),(5,8,10,20000),(4,11,12,20000),(4,11,12,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000),(4,12,13,20000)],[(6,7,9,20000),(6,7,9,20000),(7,9,12,20000),(7,9,12,20000),(6,7,9,20000),(6,7,9,20000),(7,9,12,20000),(7,12,13,20000),(7,12,13,20000),(7,9,12,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(68503,[2664,2074,2196,2679,2404,2124,2221,3166,2149,2415,2529,2865,2131,2795,2685,2724,3233,2225,3045,2563,3193,2873,2684,2737,3149,2980]),(62793,[2486,2121,2646,611,3906,2632,2114,2337,2825,1458,2215,2032,2638,3318,3665,1763,746,1868,2939,2592,2670,2141,3698,1590,3731,2051]),(64754,[4066,2318,2783,2342,2700,2477,2846,3839,2106,2786,1864,2361,1996,4024,2297,2854,2596,1851,1149,1966,932,2485,4055,2763,672,2626]),(69613,[1316,2665,3833,3634,2569,3194,2405,2854,3282,3410,3323,1835,3343,3206,2897,2330,3824,1874,2487,2598,2797,3567,2340,660,2233,1137]),(71584,[2050,1662,3130,1912,3580,2690,3007,2805,2035,3487,2331,3327,3714,2855,890,2099,2502,5002,2369,3621,3160,2143,3449,2688,2080,2996]),(60350,[3335,3429,2127,2018,1035,1115,2095,2566,1627,4030,2258,1786,2323,1790,1923,3567,1686,2935,1893,3523,2930,1999,2187,1295,3212,1666]),(65511,[3981,717,2572,3748,1644,2247,3634,1578,2835,1974,1988,2784,3179,2638,3754,2907,2204,3657,2830,2327,1637,2009,1441,1815,2868,2543]),(60572,[1768,2495,3386,1095,3213,2551,1933,2983,1995,2898,1434,1904,3021,1637,3064,2305,3859,2224,1756,1686,992,1702,501,3545,3325,3300]),(58206,[2416,1978,1559,2749,1703,2697,2380,2504,2834,3299,2155,2555,3047,508,1732,594,2167,1468,3775,1253,2160,2672,3179,1979,1610,3233]),(66691,[3353,3656,2580,2874,3298,2694,3247,1945,1828,1252,3323,2382,1692,868,3298,903,3535,2812,1783,3952,2545,2606,2834,2500,2341,2590]),(66260,[2652,2596,3055,3353,2032,3677,2609,2580,1909,2216,4131,454,1900,2512,1991,2830,1125,3264,2677,1247,3669,2297,2109,4071,2661,2643]),(64664,[1995,3536,3493,1812,2878,1686,2195,2544,3076,3116,989,1433,2888,2700,3118,1796,3126,2482,2694,2255,1981,1863,545,3824,2622,4017]),(63133,[1924,4075,1001,1529,2392,2734,1955,1739,2027,2048,3841,3984,2720,3933,2441,2547,2965,2755,3665,1877,2261,1846,1331,2386,1284,1873]),(69611,[1010,2645,3883,3307,1928,2579,2498,2939,3805,3148,3790,2235,3854,3072,2778,2553,3645,1740,1618,2439,2635,3021,2818,1341,2852,1478])]
private def n2_1 : LNR := [(68307,[3002,2167,1838,2831,2790,2595,2574,3105,2626,2428,2216,2570,2304,2685,2501,3021,3178,2106,3075,2639,3293,1995,2548,2733,2780,2707]),(64028,[4415,2713,2951,2155,2502,2922,2266,2095,2838,3042,2377,2597,1440,3782,1206,2932,2758,1631,847,2038,1129,2454,3669,2655,1301,3313]),(60104,[3293,3389,1283,2088,1918,828,1287,2430,1214,4189,2137,1377,3043,1828,2221,3600,1777,3012,1989,3379,2727,2649,2413,1324,2964,1745]),(66802,[3375,1315,1816,3257,2233,2087,4089,1148,3482,1740,2428,2986,3482,2411,3515,3598,1862,3478,1893,1878,1968,3297,1334,1831,2924,3375]),(62949,[1498,1723,2941,2133,2069,2017,1895,1836,2799,1616,2542,3427,2541,1666,2391,3917,1837,1397,2717,4146,2203,3094,2577,4327,1525,2115]),(70948,[1209,2540,3010,3612,2035,3064,2901,2737,3663,3938,3756,2420,3745,3764,2851,2288,3373,1225,1455,2959,2737,2860,2538,1884,2832,1552]),(69191,[3443,3976,2950,3595,3856,2476,3455,2770,1739,1200,3609,2460,2050,1002,3281,1082,3165,2716,1800,4194,2222,2482,2471,2379,2424,2394]),(66780,[2442,2705,2975,3354,1944,3499,2389,2812,2001,2309,3854,705,1956,2461,2322,2928,989,3339,2467,1080,3430,2709,2396,4126,2976,2612]),(61442,[2055,3609,1964,1752,2051,2955,2620,2414,1654,1854,4085,4114,2362,3238,2244,2902,2564,2690,3451,1586,1569,890,1162,1936,2082,1639]),(60637,[1500,2394,3417,1526,2456,2516,1822,3217,2337,3756,839,2041,2361,2045,3753,1536,3106,2016,2140,1942,2048,1955,241,3163,2415,4095]),(66365,[2540,2552,3325,3251,1809,3673,2398,2906,1533,2071,3620,1112,2575,2412,2471,2754,1243,3328,2029,1024,3789,2276,2479,4142,2734,2319]),(66125,[2237,3521,2386,3704,3927,1740,3785,2324,2186,1954,3605,2558,1048,905,3461,1173,2853,2514,1533,3488,2491,2101,3040,2530,1956,3105]),(62729,[3093,744,1608,3768,1488,1841,3425,1537,2533,1604,2118,2561,3411,3137,4073,2427,2123,3571,2176,2049,1444,2459,2068,1908,2693,2870])]
private def n2_2 : LNR := [(70551,[2977,2795,2756,2429,2659,2091,2337,3043,2958,1966,2608,2784,2686,2696,2331,3198,3148,2753,3137,2450,3174,2344,2794,2690,2928,2819]),(66230,[1717,1712,2465,2650,3278,2858,2342,2648,2161,2978,1534,3882,3272,3370,663,849,2375,4369,1527,3072,3014,2221,2799,3164,3299,2011]),(58725,[3107,3511,1721,2501,2081,1170,807,2336,2922,3973,1885,1697,2619,1580,2552,3429,1483,3358,1391,3205,3454,1400,1725,1317,2260,1241]),(64497,[3443,120,2733,3497,2338,1864,3027,1279,2711,2062,2654,2865,3068,2356,3607,3162,2494,3966,2638,1784,1651,3212,1473,1367,2329,2797]),(60534,[1328,2186,3190,2646,1300,2274,1642,1640,2796,1280,1952,3015,2320,1776,2207,3406,1890,1658,2807,4246,1687,2630,2899,4058,1871,1830]),(61307,[2807,2616,1701,2828,1827,2583,2957,3159,3535,2955,1954,2752,3578,144,1359,911,1928,1628,4282,1190,2110,2778,3174,1891,1540,3120]),(68921,[3090,3417,2072,2863,4317,2759,2926,3079,1745,1868,3699,2697,2566,341,3818,1716,3653,2871,1295,3560,1692,2552,2880,2874,2399,2172]),(65573,[2144,2440,3279,3195,2109,3413,2457,2532,1562,2690,3471,1451,1713,2103,2995,2633,1270,3230,2313,502,4182,2489,2876,3964,2259,2301]),(64512,[2011,3626,1085,2328,2259,3284,1722,1747,1312,2590,3877,4063,2213,4165,2477,2285,2479,2632,3751,2681,2250,1722,1530,1899,1523,3001]),(61885,[2308,3528,1844,1739,2082,3199,2788,2411,1363,2302,3551,4384,1299,3293,2458,2347,2518,2638,3991,2109,1938,1576,801,2076,1936,1406]),(69592,[2502,3146,2563,2894,1794,3993,2435,1897,1642,3203,3285,1092,1909,2256,2779,2971,1480,3292,2748,1083,3490,3662,3005,4447,3082,2942]),(61179,[1568,2111,2793,2938,2095,2448,2208,1091,2408,1606,1687,3027,2521,1845,1973,3987,2036,741,3002,3784,2152,2675,2356,4309,1926,1892])]
private def n2_3 : LNR := [(66331,[2295,2252,2197,2411,2235,2071,2147,2918,2790,2349,2337,2888,1775,2258,2723,2799,3475,2629,2628,2135,2926,2652,3206,2499,2939,2797]),(60601,[4017,2166,2907,2621,2274,2536,1934,2792,2252,2194,1919,2140,1519,4080,1461,2397,2414,1662,855,2342,1802,3141,3271,2105,307,3493]),(63139,[2583,2062,3080,897,3758,3004,2145,1498,3006,2001,2678,2107,1847,3102,3352,1963,902,1450,3183,2670,2884,1483,3438,1409,4163,2474]),(61627,[2371,1375,2608,443,3753,2502,2496,2698,2606,1824,2570,1779,2473,3009,3977,1702,978,1689,3126,2783,2878,1912,3644,1568,3005,1858]),(75022,[1786,2476,3477,2874,2498,3972,2711,1986,3415,4308,3523,1582,3414,3214,2582,3087,4088,2285,3165,3205,3153,3946,2531,1495,2269,1980]),(64114,[1130,1532,1838,2161,3513,1952,3635,2004,2406,3061,2314,2877,2874,3157,337,1419,2555,4543,2133,3040,2895,2126,2795,2805,2503,2509]),(61345,[3513,3671,1428,1876,2032,1765,2081,2310,1571,4019,1870,2097,2875,1383,2215,3855,1835,2372,1363,2980,3164,2485,2166,1460,3265,1694]),(61402,[3181,407,2362,3870,1313,2527,3783,1554,2334,1568,1408,2581,2472,2845,3640,2697,2209,3443,2437,2162,1661,2874,1448,1474,2993,2159]),(62147,[1566,2582,3269,1702,2761,2480,1806,3644,2615,3205,1313,1396,2507,2255,3007,1950,2981,2157,2155,2700,1652,1895,95,2960,3013,4481]),(61583,[3291,2517,1741,2714,1881,2697,3111,3384,3733,2461,1972,2331,3949,446,1364,917,2312,1703,4224,1402,2313,2069,2845,2291,1406,2509]),(64273,[2330,3032,3810,580,2794,2244,2363,3137,2198,2465,1300,1555,3422,2177,3229,2114,3824,2615,2266,2177,1478,2323,637,3742,2942,3519])]
private def n2_4 : LNR := [(63151,[2712,1492,2000,2241,2139,2707,2267,2759,2225,2064,2657,2403,2119,2141,2378,2607,3318,2285,2587,2570,3112,1990,2495,2332,2899,2652]),(60770,[3572,2558,2898,1929,2490,3110,2402,2902,2981,2410,2253,1869,712,3281,1188,3205,2995,2340,1163,1449,408,2982,3571,2049,1438,2615]),(63223,[2036,2154,2224,942,3741,2841,2215,1832,3175,2391,2432,1822,1844,2939,3812,1998,616,1781,3345,2618,1930,2347,4002,1461,4006,2719]),(61577,[1009,2169,2425,2685,1994,1961,1503,1608,2854,1104,2252,3213,2865,1872,2349,3757,2251,1503,2675,3861,1860,2994,2788,4769,1575,1681]),(68026,[1429,2622,3213,2610,1780,3322,2806,2258,3474,3082,3011,2313,3656,3434,2825,1881,4000,1328,1863,2316,3292,3992,2520,1665,2728,606]),(65040,[1236,1868,2027,2169,3483,2864,3412,2116,2022,3216,1459,2994,2653,3137,396,1530,2694,4636,2049,2881,2545,2521,3228,2955,3076,1873]),(60135,[3644,3489,1806,2162,2760,1538,1845,2690,1503,4109,1868,1841,2127,1575,1634,3833,1514,2460,2743,3183,2692,2785,1168,1287,3279,600]),(65275,[2136,4183,1502,1729,1570,3546,2272,1653,1409,2593,3625,4214,2699,3512,2610,2327,2947,2928,4107,2275,1926,1609,1797,1909,1442,2755]),(63501,[1707,3181,4107,900,2701,2112,2229,2747,2588,2944,1008,1669,3164,2261,3372,1901,3915,2332,1962,2003,1867,1869,281,3629,3024,4028]),(62089,[2941,2693,2107,3076,2206,2350,2924,3238,3412,2866,1649,2895,3345,523,1702,796,1944,1652,4390,1110,2386,2165,3291,2402,1426,2600])]
private def n2_5 : LNR := [(67061,[2591,2256,1818,2965,2766,2250,2576,3232,2440,1962,2209,2722,2262,2783,2218,3122,3036,2163,2730,2335,3160,2512,2611,2506,3160,2676]),(64639,[4252,2868,3174,2165,2986,2873,2474,2584,3148,2500,1946,2362,1610,3768,1376,3176,2623,2170,1261,1725,1212,2794,3476,2435,964,2717]),(65282,[3952,802,2668,3642,1812,2012,3639,469,2279,2316,1921,3189,2945,2560,4035,2685,2342,3225,2357,1890,2615,2804,1901,1772,2435,3015]),(63702,[1267,1843,3182,2869,1845,2662,1899,2221,2551,2011,1671,3245,1912,1684,2536,3829,1856,1828,3358,4488,1674,3043,2787,3910,1791,1740]),(71306,[1326,2863,3535,3730,2076,2558,3425,2877,3710,3802,3434,2183,3170,3689,2793,2199,3210,1358,2283,2997,2975,3426,2265,1603,2379,1440]),(67074,[1406,1800,1709,1737,3530,2023,3407,2149,3180,3395,2112,2842,3303,3198,919,1576,2712,4616,2131,3264,2716,2028,2942,3734,2474,2171]),(66493,[2345,2605,2729,3087,1788,3801,2563,2603,1725,2538,3708,681,2050,2493,2494,2978,1261,3413,2543,1177,3420,2552,2449,4159,2685,2646]),(64115,[1281,3989,1658,1610,1697,3266,1933,2159,1472,2003,3409,4357,2436,3335,3079,3035,2994,3281,3193,1616,2162,1925,2375,1490,1471,2889]),(70016,[3204,4101,2472,3649,3834,3067,3230,1789,2271,1819,3151,2550,1834,780,3283,1758,3372,2824,1497,3879,2648,2042,2985,2420,2561,2996])]
private def n2_6 : LNR := [(68428,[2656,2436,2192,2681,2679,2036,2209,3089,2698,1966,2571,2688,2380,2779,2294,3156,3202,2336,2793,2395,3189,2436,2729,2575,3221,3042]),(58024,[3481,3042,1412,1597,1647,1056,811,2294,2390,3977,2381,1938,2483,1551,2029,3283,1921,3246,1421,3262,3280,2491,1877,1418,2518,1218]),(65626,[3903,989,2489,3585,1862,1891,3726,1368,2991,1709,2126,3180,3406,2540,3826,2942,2139,3574,2440,1821,1374,2430,1574,2074,3164,2503]),(63404,[1255,2149,3499,2800,2104,2387,1878,1861,2607,1641,1917,3360,2638,1461,2249,4166,1776,1733,2909,3953,1643,2651,2925,3926,1997,1919]),(72439,[1228,2882,3274,3219,1966,3530,3204,3126,3664,3419,3572,1849,4201,3316,3066,2747,3449,1556,1875,2873,2629,3317,2750,1478,2646,1603]),(65992,[2923,3748,2425,3472,3992,2649,2910,1651,1998,1348,3676,2423,1682,904,2864,1350,3191,2529,1468,3826,2312,2588,2361,2171,2535,2996]),(67417,[2991,2182,3027,3100,1690,3532,2068,3172,1119,2714,4319,1479,2244,2501,2502,2084,1023,3030,2443,1373,3267,2933,2572,4523,2963,2566]),(68094,[2632,2988,2807,3038,2248,3230,2127,2344,1898,2672,3900,1344,2301,2626,2638,2418,979,3214,2525,967,3641,3443,2342,4531,2813,2428])]
private def n2_7 : LNR := [(63316,[1814,2434,1893,3059,2183,2397,2814,2979,2296,2205,1921,2402,1855,2635,2347,2911,3051,2202,2312,2528,2701,2233,2694,1871,2837,2742]),(62821,[4165,2308,2671,2184,3417,2837,2442,3645,2450,2231,2185,2233,1613,3921,1420,2793,1958,1760,1042,1848,1417,3705,2824,2399,541,2812]),(61191,[2146,2512,2545,640,3369,2643,2263,2022,3042,1520,2465,1402,2448,3281,3297,1801,569,1632,2952,2646,2341,1994,3805,1322,3830,2704]),(62597,[2517,1675,1981,402,3712,2141,2956,2725,2548,1473,2228,1422,2883,3511,4171,1951,1337,1676,3255,2361,2782,1828,3781,2146,3281,1854]),(70412,[1718,2337,3976,3034,2211,2397,3082,2161,3010,3781,3883,2096,3395,3414,2314,1976,3960,1082,2538,2621,2813,4010,2234,1911,3305,1153]),(66128,[1371,1619,2350,1959,3204,2510,2836,2597,2040,3589,1635,3741,3161,3044,475,1134,2386,4786,1972,3089,2846,2340,3426,3175,2880,1963]),(62366,[1714,3104,3337,1839,2366,2813,921,2642,3439,3337,982,1529,2509,2497,3594,1777,3094,2788,2034,2549,2244,1356,411,3160,2234,4096])]
private def n2_8 : LNR := [(67136,[2726,2193,1457,2583,2654,2735,2172,2622,2790,2513,2286,2815,2020,2673,2573,3061,3161,2199,2537,2431,3193,2423,2626,2713,3089,2891]),(64132,[4404,2605,3167,1653,2726,2654,2571,2834,3265,2846,2033,2530,673,3426,1972,2829,2505,2429,1731,1668,1162,3412,3402,2571,810,2254]),(65119,[2738,2078,3415,931,3758,2560,2473,1571,2287,2162,2457,2243,2760,3247,3605,2101,660,1425,3273,2884,3168,1422,4053,1398,3634,2816]),(60318,[855,2264,2614,2540,1932,2267,2311,1704,2792,1417,1764,2964,2298,1621,2297,4135,1587,1476,2619,3725,1754,2982,2849,3945,1598,2008]),(72297,[1889,3171,3185,2684,1714,2949,3927,2232,4288,3180,3749,2224,3597,3628,2235,2270,3401,1064,1828,3003,3083,3988,2012,2104,3197,1695]),(62512,[1542,3784,2268,1585,2024,2651,2968,2040,1519,2035,3886,4290,1951,3036,2396,3103,2844,2622,3620,1320,2471,1703,1439,1485,1364,2566])]
private def n2_9 : LNR := [(67391,[2580,2317,2343,2600,2235,1975,2398,3248,2803,2022,2362,2869,1862,2604,2397,2886,3174,2484,2854,2437,3210,2448,2751,2445,3219,2868]),(66692,[4606,2570,3346,2656,2484,3015,2031,2648,3012,3116,2107,2615,1239,3922,1968,2867,2774,2330,1614,2196,1090,2293,3692,2845,1114,2542]),(63188,[3277,1182,2492,4055,1935,1686,3182,1079,2576,1470,1754,2849,3156,2918,3429,2509,1867,3750,2573,1716,1559,3523,1467,1535,3038,2611]),(60647,[1341,2087,2941,2641,2264,2143,2097,1439,2183,1074,1451,2631,2695,1741,2374,4116,2298,1260,3087,3707,2140,2838,2947,4220,1553,1379]),(65638,[2232,2700,3242,3352,1608,2896,2279,2771,1281,2485,3784,1359,2311,2407,2399,2414,907,2860,2151,874,3592,2887,2685,4346,2876,2940])]
private def n2_10 : LNR := [(66881,[2320,2643,2464,2698,2253,2094,2262,3340,3065,1999,2532,2921,1976,2661,2040,2649,2628,2493,2751,2447,2504,2594,2617,2381,3562,2987]),(59145,[3226,3702,1480,2144,1881,576,1021,2694,2289,3723,2231,1666,3038,1439,2273,3647,1633,3181,1626,3000,3128,2307,2300,1225,2415,1300]),(62858,[3449,492,2290,4164,2441,2260,2323,1378,2727,1662,2418,3058,3161,2618,3551,2575,2409,3791,2027,1502,1782,2788,1332,1443,2849,2368]),(69133,[2770,3629,2194,3202,3893,2619,3505,3085,1830,1648,3135,2982,1635,970,3809,1288,2931,2998,1245,4089,2522,3088,2764,2348,2090,2864])]
private def n2_11 : LNR := [(67621,[2705,2496,1592,2860,2871,2516,2540,2938,2510,2116,2039,2721,2468,2867,2353,3046,3129,2081,2641,2307,3375,2655,2517,2653,2785,2840]),(65284,[4424,2079,4038,1888,3148,2888,2725,2491,2161,2943,2368,2809,1707,3498,1309,3417,2582,1967,1044,2114,1852,2387,3423,1884,839,3299]),(70049,[921,2752,3381,3690,2420,2316,3441,2591,3174,4155,3461,2108,3262,3758,2934,2180,3391,1066,1984,2525,2607,3348,2684,1669,2696,1535])]
private def n2_12 : LNR := [(69956,[2819,2893,2487,3092,2815,2503,2308,3294,2936,2325,2034,3052,2112,2990,2466,2851,2263,2423,3091,2809,2725,2515,2416,2623,3183,2931]),(57536,[1502,1774,2735,2840,1739,2365,1492,1500,2049,1098,1854,2474,2314,2129,1863,3012,1883,993,2869,4500,1997,3253,2368,3497,1279,2157])]
private def n2_13 : LNR := [(70231,[2912,2365,2076,2798,2577,2261,2291,3303,2699,2367,2736,2550,2430,3007,2356,3008,3048,2362,3209,2919,2964,2538,2604,2670,2931,3250])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2501 162630026 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2501 162630026 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2501 162630026 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,4,5,6,7,8,9,10,11,12,15,16,20]
private def cSh3 : LNN := [[11,0,0,2,3,4,5,6,7,8,9,7,11,2],[0,11,1,6,2,3,4,5,11,7,8,8,7,3],[0,1,11,3,4,5,6,2,8,9,10,11,10,6],[2,6,3,11,0,1,1,0,2,3,4,7,8,7],[3,2,4,0,11,0,1,1,6,2,3,11,7,8],[4,3,5,1,0,11,0,1,5,6,2,10,11,9],[5,4,6,1,1,0,11,0,4,5,6,9,10,10],[6,5,2,0,1,1,0,11,3,4,5,8,9,11],[7,11,8,2,6,5,4,3,11,0,1,2,3,7],[8,7,9,3,2,6,5,4,0,11,0,6,2,11],[9,8,10,4,3,2,6,5,1,0,11,5,6,10],[7,8,11,7,11,10,9,8,2,6,5,11,0,2],[11,7,10,8,7,11,10,9,3,2,6,0,11,6],[2,3,6,7,8,9,10,11,7,11,10,2,6,11]]
private def cU3 : LU1 := [[(6,10,11,20000),(6,10,11,20000),(6,10,11,20000),(6,10,11,20000)],[(2,8,10,20000),(2,8,10,20000),(5,7,8,20000),(5,7,8,20000),(6,6,8,20000),(6,6,8,20000),(5,7,8,20000),(7,10,11,20000),(7,10,11,20000),(5,7,8,20000),(2,8,10,20000),(2,8,10,20000),(7,10,11,20000),(7,10,11,20000)],[(3,4,10,20000),(3,4,10,20000),(3,4,10,20000),(3,4,10,20000),(5,10,11,20000),(5,10,11,20000),(5,10,11,20000),(5,11,12,20000),(5,11,12,20000),(5,10,11,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[(6,11,12,20000),(6,11,12,20000),(10,11,13,20000),(10,11,13,20000),(6,11,13,20000),(7,12,13,20000),(7,12,13,20000),(6,11,13,20000),(6,11,12,20000),(6,11,12,20000),(10,11,13,20000),(6,11,13,20000),(6,11,13,20000),(10,11,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(134924,[5676,5660,5491,6733,5467,5637,6033,4402,4624,5386,4476,5975,5365,3736,3991,5196,5047,4920,6572,6411,4804,4776,5295,4212,4285,4754]),(119699,[6521,4366,2637,2057,3855,5062,2747,4906,5988,7193,4199,5372,3586,5646,3855,7668,6486,2920,5685,5541,4511,2371,2856,4846,6290,2535]),(122302,[6373,5244,2596,2536,4603,4430,2232,4393,5142,7614,5970,5126,3847,5968,4677,7407,6024,4192,7118,4581,3023,1798,3073,5420,4969,3946]),(144409,[8068,6069,6223,3066,3922,3686,5421,6658,8178,4868,6272,5346,6693,3709,8703,6508,4596,4860,4380,6980,4184,6390,7784,3934,2851,5060]),(128003,[6882,4283,4436,4179,3294,8507,3961,5132,3990,2754,4922,7133,2731,3873,7138,1868,4513,5379,6115,3450,6330,5781,4097,6007,4611,6637]),(133721,[1398,3616,3459,4686,6528,6102,2576,2311,6214,4700,6073,4391,5534,3694,5769,7088,3509,5704,4730,8135,5987,7796,5858,5024,5724,7115]),(138245,[6180,1954,6106,6809,6197,6441,4382,7353,3535,4759,4779,3049,6437,7324,5642,6871,6618,9450,4890,4739,2755,5954,3532,2799,4399,5291]),(131327,[3391,6434,7523,5045,3015,4386,6358,5267,7480,7440,5182,3163,5843,2134,4240,3406,5460,6944,4551,3643,4561,5500,1647,6822,6087,5805]),(129524,[3714,5036,3316,6046,4988,4921,6018,3853,5824,6289,2226,3874,6826,8605,7899,1250,5367,2637,4687,6321,3987,3982,5983,4767,4748,6360]),(139634,[5308,5425,5247,8128,2873,5214,2289,5310,3659,6150,6870,4752,6664,5474,4250,4459,6164,5586,4159,4471,6239,5547,8895,7496,6128,2877]),(143776,[2588,6832,5821,5543,3567,5911,6613,8372,4506,2411,3782,4905,4615,6782,5215,8791,6175,3501,6747,6062,5669,5188,5033,8115,4620,6412]),(122475,[3498,3382,3390,7511,5739,3211,5326,5436,6651,4683,2532,4545,6714,6619,6832,1461,5013,1616,4153,4826,2994,3287,5790,5009,5757,6500]),(132969,[6640,6100,5482,5272,4903,2826,6172,3728,4730,4504,5117,4272,5975,7480,4129,6270,1285,4267,6750,2002,7870,7367,4558,3567,6636,5067]),(135425,[7086,5628,5640,3326,3370,3089,6061,7052,7425,4642,6235,5799,6268,2993,8075,6773,3821,5124,3030,5959,4677,5273,7428,3691,2523,4437])]
private def n3_1 : LNR := [(132346,[5193,5257,5346,6050,6454,4359,5710,4751,4264,4893,5708,4913,4645,3355,4562,4910,6010,4098,6859,5386,4754,5132,5861,4369,4842,4665]),(150932,[7110,6282,5717,4326,8853,3207,6033,5309,6645,4071,6418,6246,5869,7180,4208,2852,6184,7729,5349,7902,8948,2982,4056,7426,5021,5009]),(131490,[3419,7246,7013,5071,3007,4884,6259,4917,7552,6893,5683,3238,5601,1778,4577,3218,5860,7083,4345,3987,3988,5125,2018,5909,6951,5868]),(130788,[7047,5852,5925,2340,4304,3638,6109,6698,6730,4916,5127,5398,5234,3597,7997,5868,3492,5564,2720,5706,3297,5115,8476,4164,1763,3711]),(130834,[7310,4435,4409,4831,4059,8236,2281,5582,4527,2665,4445,7587,4396,2869,6482,2591,6129,5377,5814,2441,7058,5114,4417,5115,4180,8484]),(135301,[1033,2600,1574,5752,6694,5842,4364,4129,6620,6021,5743,5663,6663,2476,5663,7666,2072,6843,5167,6780,8095,5983,5338,4975,6046,5499]),(128179,[4960,2068,6861,6432,5419,5907,4177,7025,3444,3812,4257,2290,3979,7573,5521,5590,6560,8742,4579,6200,4001,6763,2812,1754,4049,3404]),(137020,[6350,9054,5117,4956,6584,5310,5800,4303,6522,3540,5177,4813,5444,7798,4174,6697,2193,3883,5802,1569,5828,8153,4345,2883,6755,3970]),(127723,[3365,4680,2065,6782,4662,3382,6847,4254,5393,6219,2711,4816,7138,8513,7516,1783,5846,3276,4952,5687,3850,4213,5338,4401,3388,6646]),(141205,[6212,5694,4245,7289,2646,6645,2564,5479,4260,6259,7301,2842,6860,5606,3285,4565,7168,5366,3903,4313,6758,6422,8986,7850,5262,3425]),(149764,[5745,6715,5688,8028,3701,5444,2017,5040,2136,8217,6713,4468,7921,6349,6264,5382,6214,5584,5280,4723,6956,6374,7993,8300,5643,2869]),(130207,[3657,4783,3264,6152,4273,5470,6631,3384,5938,4992,3149,4319,6757,8347,7868,1301,6058,2704,5373,6078,2592,4533,5925,4619,5768,6272]),(128850,[8218,4637,4468,4352,4724,7405,3722,5406,1983,3566,4623,5808,2966,3358,7504,2967,4806,4401,4540,3913,7101,5717,3235,6230,4766,8434])]
private def n3_2 : LNR := [(129141,[4901,5529,5434,6226,4831,5301,5585,4275,4162,4963,4058,6049,4739,4076,3434,5034,4540,5804,5484,6006,4943,3967,5999,4184,4796,4821]),(128287,[7626,4592,3152,4982,4462,7576,3888,5698,2290,3204,5720,6961,3805,3068,7257,3015,3819,5314,5517,2860,6048,5300,3174,6462,4254,8243]),(129362,[1384,3359,2946,4989,7308,5121,3588,2170,6429,4783,6123,4496,3936,3584,6115,6790,3155,5455,4421,7294,6313,8236,5354,6055,4532,5426]),(132933,[5736,1328,5769,6984,6643,5123,4468,8763,3829,4643,4074,4936,5795,6728,4850,5909,5326,7464,4211,6064,2879,7677,2331,3310,5253,2840]),(128221,[2152,5688,9195,3952,2618,4088,5541,4953,4968,6643,5028,3366,5838,2301,5228,4205,6077,5815,4171,4454,5110,5057,1612,6328,8368,5465]),(138095,[8115,5654,5902,3100,3376,2791,6013,6119,6523,4567,6515,4967,5844,3137,8122,6695,4770,5719,3181,6506,4135,5196,8337,2850,4158,5803]),(143020,[5855,6514,4058,8343,3615,5621,2575,6922,3566,7109,7391,3593,6775,5401,3979,4541,5200,5200,4454,4484,6840,6272,8238,8554,4991,2929]),(149483,[3591,5840,6280,6040,3975,6922,7324,7301,5536,2448,3395,4866,4321,6758,5798,8913,5552,4244,6941,6396,4870,4829,5800,8957,5810,6776]),(147847,[3665,6822,6148,7218,6231,6793,6529,5561,6637,6656,9072,8738,2770,7099,5390,6275,6018,3320,2744,4146,5321,4994,5059,2551,6422,5668]),(132445,[6881,6266,5857,3868,4721,4020,6006,3388,5743,4654,4660,4323,7136,8397,2595,5741,2024,4382,6735,1821,6874,8335,4944,3085,4653,5336]),(144939,[4341,3871,8598,6655,6832,6811,6067,4422,6429,6400,9027,8052,3331,6671,4792,5710,6094,2764,3545,3443,4530,4367,6028,4247,5539,6373]),(133758,[4277,6820,7508,5098,2793,3808,6071,4026,6686,7069,4955,3826,6505,2229,4176,4497,6594,6878,3675,4078,4310,6002,1468,6890,6658,6861])]
private def n3_3 : LNR := [(132677,[5258,5885,5310,5827,6300,5463,5569,3955,4435,4671,4928,4831,5225,3505,4126,5389,6181,4662,6470,5499,4570,4515,6198,4400,4241,5264]),(131138,[6017,6292,3205,2078,5179,5157,2482,5452,5608,9064,4900,6462,3338,6625,4794,6565,6338,3243,7413,5833,3826,3651,3285,5201,5835,3295]),(139330,[6653,6642,5010,3324,8728,4240,5494,5633,4687,2524,6814,4453,5102,7408,3196,2961,4940,6909,2866,7848,6646,2634,5091,8236,5576,5715]),(136300,[5614,5268,5322,3327,6778,4427,5735,5104,6300,1146,7657,7169,7087,7079,2881,3055,5608,6987,4521,6984,6181,2370,3867,8007,4233,3593]),(127611,[7052,5469,2405,3868,4058,4541,2604,4373,6690,8152,4830,4590,2286,6413,4953,7413,5275,4254,7469,6043,3572,2746,3364,5983,5864,3344]),(145169,[7694,6046,6201,2254,4589,3797,6475,5989,6322,5557,6312,6046,6684,3712,9887,6503,4590,6103,4078,5797,3849,5094,8483,3852,4366,4889]),(130343,[6969,4937,4195,4694,4318,7160,3326,5588,3818,3301,4719,7420,2253,3611,7291,1606,5162,4933,6706,3359,7198,6884,4102,5928,4281,6584]),(126987,[822,3718,3265,4334,7291,5976,3100,2372,5694,5090,4956,5480,5531,3846,5789,6987,1704,5657,3445,7120,6175,7096,5355,5880,5176,5128]),(129214,[3770,3821,1485,7621,4852,2731,7194,5044,5580,5459,2864,4537,6518,6868,7316,1430,5935,3440,4691,5674,4742,4328,6249,4293,6533,6239]),(145785,[6260,6063,5066,8043,2890,6698,2349,5405,4040,7357,5623,4263,7451,5789,4438,5160,6834,5250,3770,5046,7823,6341,8233,7046,5460,3087]),(124571,[3326,4391,1913,7239,3825,3505,6341,4086,5632,4725,3752,4079,6611,8116,7204,2130,5939,2762,4336,5725,3320,4946,5273,4171,4653,6571])]
private def n3_4 : LNR := [(134541,[5637,5664,5156,6049,5562,5519,6130,4950,3638,5342,4752,5301,5289,3482,3972,5128,5158,4967,6416,6689,4694,5267,5644,3920,5012,5203]),(129635,[6040,4906,2491,1698,5156,5106,2784,5486,6317,8429,5327,6079,4561,5905,3979,7170,7681,3846,7460,4691,3811,2823,3600,5069,5296,3924]),(144372,[7050,6799,5389,4823,8747,2722,6741,4778,5617,3455,7075,5266,5113,6520,5225,3537,5771,6375,5301,7781,8770,2557,2883,7246,5145,3686]),(147211,[6425,7493,4719,4148,7986,5153,5185,5818,6364,2119,7596,5255,6330,6810,4349,3018,5132,7434,4988,8251,6303,2133,4912,6588,7661,5041]),(129890,[2778,6947,7125,3173,4098,4595,7137,4820,4609,7376,4551,3554,6595,2449,5033,3290,5801,6977,4032,3252,3633,6220,2527,7657,6660,5001]),(141334,[7821,5367,6108,2482,3397,3909,6289,7042,6875,5009,5378,6102,6777,3783,8346,6850,3881,5691,3142,6908,4578,5895,7721,4230,3399,4354]),(130282,[7325,3978,3579,4209,4867,8386,4658,5766,3460,3606,5186,6533,3165,3227,7490,2449,5270,4798,5699,2708,7207,5539,3922,6361,4038,6856]),(130740,[6474,6122,6583,3504,6287,4225,4874,3317,5967,2861,3913,3731,6296,6893,3407,5889,2896,3924,7091,1231,6602,7009,6578,2944,7133,4989]),(132812,[4104,3970,2309,6891,4982,3814,6478,5046,6327,6221,2643,4341,6815,7625,7270,1708,5945,2943,4608,6037,4360,4767,6126,4238,5759,7485]),(143323,[6271,6014,4857,7597,3125,6075,2558,4884,4449,6647,6316,3610,6366,5650,4183,4601,7718,5160,3922,5016,7625,6368,8643,7186,5482,3000])]
private def n3_5 : LNR := [(139239,[5568,5710,5523,6254,5180,5764,6031,5672,4776,6064,5428,5078,4333,4406,4267,4643,4513,5283,7285,6819,5873,4919,5518,4288,4843,5201]),(128555,[7710,4431,3238,2316,4441,5494,3183,4001,6764,6877,5447,5458,2324,5934,4984,6773,5455,3843,7104,6089,1517,3575,4122,6808,7523,3144]),(143609,[5978,9750,3806,5807,8952,3496,5223,5372,6718,2113,6565,6716,5194,6048,4731,3570,5529,7498,3441,6843,6148,4029,4084,6566,5958,3474]),(124814,[4074,1597,6025,5431,6460,5858,4107,7818,4024,3950,5558,1648,4195,7203,5224,4768,7271,8443,4775,4291,3662,5631,4088,1414,3823,3476]),(132469,[2615,7014,7452,3411,4006,4008,6308,5558,6118,7421,3992,3695,5827,1708,4689,2564,6682,6990,5032,3406,4606,6639,3333,6460,7615,5320]),(143072,[7748,5695,6787,2237,3845,4211,6317,6116,6288,6571,4548,6119,5671,4855,8271,6360,3542,7050,3080,6127,5375,5129,8658,4263,3190,5019]),(149426,[3328,4601,7888,5894,6381,6579,7378,4541,5217,7115,9667,9256,3470,7151,5054,6097,6580,3191,2800,4055,5192,5572,5330,3805,6446,6838]),(133870,[6394,6373,5828,3414,5274,4527,6007,3988,5243,4064,3781,4646,7275,7960,2652,6108,2132,4641,7269,1117,6572,7567,5929,3447,6221,5441]),(142832,[2328,5800,6034,6164,4255,4271,6307,7948,4583,2359,2793,5521,3558,6775,5262,9145,6267,4909,6911,4850,5582,4899,6461,8674,4641,6535])]
private def n3_6 : LNR := [(134567,[4814,7013,5973,5682,4972,6787,4675,4602,4929,4458,4775,5804,5000,4976,5245,4868,4582,5123,6358,6028,5120,5019,5058,3365,4977,4364]),(122835,[6547,6036,2513,2233,4271,2898,952,4837,4229,7109,5471,5814,3114,5969,2954,6855,6296,4254,6557,6290,2155,4592,3859,4821,5994,6215]),(133009,[965,2061,2232,5804,6581,5598,4517,3528,7584,5719,6287,4843,5593,2471,6273,7730,2381,6622,6282,5922,8432,5368,5176,5159,5131,4750]),(146740,[6770,2298,6224,7131,7723,6779,4513,7316,6631,4901,4287,2575,4082,6780,5762,5642,7589,9099,5095,5395,4138,7437,4209,2709,6095,5560]),(128045,[2559,6462,8465,5521,5830,4233,4284,7081,7875,7028,3319,3686,5263,1895,4980,2716,3994,5706,3839,3006,3538,4397,3353,6954,6872,5189]),(146843,[2986,6873,4888,6216,3307,5268,7079,7632,5589,2680,2898,6320,3215,6798,4164,8771,6310,6258,6963,5133,4574,5604,7002,8548,4056,7711]),(150999,[3952,5866,7790,5510,9165,6257,6359,6008,5006,8475,8607,8215,3870,6474,4106,5892,6437,2284,3389,4212,5024,6363,5848,4522,4438,6930]),(146582,[4006,4616,7242,7092,6427,6249,7390,4859,4520,7265,10412,8327,3362,6552,5264,5963,5348,3584,4082,2781,4264,4295,5882,4640,6043,6117])]
private def n3_7 : LNR := [(132797,[5456,5370,5781,6261,5072,6192,5672,4019,5052,4940,4574,6113,5500,4477,3438,5331,4926,5582,5814,5434,4271,3926,5921,4651,3711,5313]),(134113,[7644,5223,4654,4932,4005,7669,3236,4781,3996,3614,3290,6837,2621,3243,7988,2433,5592,6005,6518,3729,8389,5325,4452,4967,5779,7191]),(131743,[1310,3905,4488,4507,8171,6084,2087,3424,6178,5989,4099,5865,5342,3751,5984,7074,2111,5532,3482,6753,6947,6068,5852,5358,5440,5942]),(141166,[4834,3304,7016,7026,6773,5522,3356,6499,2581,5729,5760,4178,6842,7701,7971,5941,6222,9251,6555,4770,3272,5598,3051,3001,4272,4141]),(138343,[6248,4400,5316,7907,4052,6588,2492,5904,4354,6458,6823,2866,6073,5285,4101,4618,6585,3966,3457,4048,7200,5794,8571,8422,4751,2064]),(144212,[2016,5125,5380,5267,3597,5098,6843,9524,4503,3188,4131,6159,5468,6187,5129,8240,5815,4327,7378,5414,6583,4204,5010,8362,4499,6765]),(133423,[6794,5694,5491,3938,5044,5238,6653,3743,6328,3609,4662,3581,6788,8155,3451,6461,1982,3843,6558,1663,7028,7518,4875,3593,6168,4565])]
private def n3_8 : LNR := [(132501,[6093,5297,4850,6132,6186,5916,6317,4572,3801,4868,4463,5052,6096,3673,4063,5905,5485,4678,4886,5414,4863,3921,5367,4456,4982,5165]),(126620,[6641,4264,2656,2011,4765,3680,3082,4461,4708,7286,5100,5706,3479,5902,4789,7220,7242,4018,7507,5426,3157,3602,4045,5782,7106,2985]),(144237,[6363,5736,5184,4179,8636,2269,6451,4913,6577,2399,6772,5865,4858,6854,3607,2976,6347,7663,4714,7746,7934,3578,4945,7586,5301,4784]),(138847,[7681,5339,6001,3968,2999,3180,6878,6240,6874,4668,6537,5489,5414,3422,8622,6959,4573,5112,3668,6637,4200,6245,7090,3890,3144,4017]),(126707,[7057,4763,4268,4807,3916,7402,3822,4365,3454,2805,3690,7000,1428,3485,7026,2841,5486,5211,4860,3620,6987,6606,4445,6045,4408,6910]),(128267,[3824,4721,3249,7665,4850,2579,5485,3949,5616,6055,3434,4761,6895,7756,7597,1919,5700,2405,5239,5801,3779,4670,4907,4465,3838,7108])]
private def n3_9 : LNR := [(134675,[5818,5647,5294,6253,5816,6004,6173,4773,4035,5715,4009,5774,5709,3597,4006,5562,5216,5263,6143,5754,5070,4554,5364,4231,4282,4613]),(128500,[6776,3719,1931,1962,5138,4394,3469,5339,5585,7730,5276,5913,3425,6023,3545,6843,6840,4039,7503,5363,2439,4132,4409,6522,6402,3783]),(124595,[2220,6304,7094,3291,2751,4319,6972,5740,5277,7456,3984,3536,4336,2357,4190,3016,5335,7619,3786,3206,4501,4892,3825,6021,7155,5412]),(139991,[7661,4974,5563,2542,3564,3743,7152,6420,6188,5111,6057,5922,6788,3731,8442,6927,4305,5502,2867,6260,4173,6462,7732,4427,2923,4555]),(129660,[6983,5261,5561,4272,5752,4240,6405,3850,6034,4139,4489,3662,5574,7364,3028,5316,1177,3842,6708,1486,6532,7324,5636,4462,6302,4261])]
private def n3_10 : LNR := [(141550,[5965,5669,5909,6056,6014,6224,6147,4737,4758,6195,4683,4911,4997,3908,4235,5145,5152,5108,6862,6821,5360,5658,5655,4520,5317,5544]),(132145,[5307,2013,6858,6775,6277,5642,3953,6978,3490,3878,4284,2674,4036,7459,5789,6694,6700,8945,4321,5701,3476,6876,2849,2668,4416,4086]),(134111,[3363,5999,7211,4786,4327,3903,7094,4947,6301,6964,4073,5052,5984,1926,4717,3974,6785,7507,4415,1935,3467,6066,3104,7507,7676,5028]),(143565,[3649,3783,8139,5937,5461,6035,6715,4741,4516,6966,8607,8806,3572,7451,4297,5832,5185,3064,2418,4916,5359,4837,5464,4416,6668,6731])]
private def n3_11 : LNR := [(131111,[5525,6063,4936,5171,5732,6260,5991,4317,3435,5192,4207,4906,5991,4150,4245,6048,5527,4346,4454,6058,4935,4281,5073,4459,4529,5280]),(127897,[7547,4008,2641,2489,4547,5313,3306,5842,5734,7218,5439,6622,3830,6436,3309,6025,5252,3758,6917,6107,1756,4321,3253,6032,7224,2971]),(139500,[7965,4554,7089,2538,3787,4037,7277,5863,7370,5077,5258,5309,5058,3569,9221,6425,4269,4930,3583,6640,4262,5456,7821,4921,3250,3971])]
private def n3_12 : LNR := [(130609,[5502,4873,4882,6167,5614,5768,6750,4589,4283,5077,4739,4698,5202,3269,3789,5408,5177,4590,5927,5859,5053,4372,5587,4306,4571,4557]),(130023,[3335,6757,7076,4894,4085,3906,5976,4643,7284,6067,4285,4891,6415,1844,4307,3732,6466,6705,3402,2968,4095,5550,2120,6829,7337,5054])]
private def n3_13 : LNR := [(132500,[5532,5157,5575,6002,5245,5917,6200,4615,4058,4578,4531,5522,5932,3512,3764,5304,5443,4476,6162,6284,4668,4578,5562,4067,5007,4809])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 4096 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 16777216 5206 704663336 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 16777216 5206 704663336 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 16777216 5206 704663336 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,3,4,5,6,7,8,10,12,13,15,20]
private def cSh4 : LNN := [[11,0,1,1,0,2,3,4,5,7,9,10,7,2],[0,11,0,1,1,6,2,3,4,11,8,9,8,3],[1,0,11,0,1,5,6,2,3,10,7,8,9,4],[1,1,0,11,0,4,5,6,2,9,11,7,10,5],[0,1,1,0,11,3,4,5,6,8,10,11,11,6],[2,6,5,4,3,11,0,1,1,2,4,5,7,7],[3,2,6,5,4,0,11,0,1,6,3,4,11,8],[4,3,2,6,5,1,0,11,0,5,2,3,10,9],[5,4,3,2,6,1,1,0,11,4,6,2,9,10],[7,11,10,9,8,2,6,5,4,11,1,1,2,7],[9,8,7,11,10,4,3,2,6,1,11,0,5,10],[10,9,8,7,11,5,4,3,2,1,0,11,4,9],[7,8,9,10,11,7,11,10,9,2,5,4,11,2],[2,3,4,5,6,7,8,9,10,7,10,9,2,11]]
private def cU4 : LU1 := [[(1,10,11,20000),(4,10,11,20000),(4,10,11,20000),(1,10,11,20000),(1,10,11,20000),(1,10,11,20000),(4,10,11,20000),(4,10,11,20000)],[(2,10,11,20000),(2,10,11,20000),(6,12,13,20000),(6,9,12,20000),(6,9,12,20000),(6,12,13,20000),(6,10,13,20000),(7,11,13,20000),(7,11,13,20000),(6,10,13,20000),(2,10,11,20000),(2,10,11,20000),(6,12,13,20000),(6,10,13,20000),(1,10,12,20000),(2,11,12,20000),(4,9,12,20000),(4,9,12,20000),(2,11,12,20000),(1,10,12,20000),(6,12,13,20000),(6,10,13,20000),(7,11,13,20000),(2,11,12,20000),(2,11,12,20000),(7,11,13,20000),(6,9,12,20000),(4,9,12,20000),(4,9,12,20000),(6,9,12,20000)],[(3,10,11,20000),(3,10,11,20000),(6,11,13,20000),(6,11,13,20000),(3,10,11,20000),(3,10,11,20000),(6,11,13,20000),(6,11,13,20000)],[(4,10,11,20000),(4,10,11,20000),(6,10,12,20000),(6,10,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,11,20000),(4,10,11,20000),(6,10,12,20000),(4,10,12,20000),(4,10,12,20000),(6,10,12,20000)],[(5,7,11,20000),(5,7,11,20000),(6,11,12,20000),(6,11,12,20000),(5,7,11,20000),(5,7,11,20000),(6,9,13,20000),(8,10,13,20000),(8,10,13,20000),(6,9,13,20000),(6,9,13,20000),(6,9,13,20000),(8,10,13,20000),(8,10,13,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(53059,[1878,1802,2299,2402,1738,2010,1661,2336,2113,1750,2054,1644,2355,2246,2330,2545,2000,1799,2354,1652,1834,2342,1770,2145,1986,2014]),(58310,[2798,3629,1821,1948,2170,1530,2726,1453,2063,2738,2310,1448,2885,2570,3431,2424,1979,2542,2071,2285,963,1980,2040,1454,1723,3329]),(52587,[1359,2640,1869,2378,2949,1420,2095,1575,846,2174,1326,2234,1224,1409,1974,2661,2153,1241,1933,2499,2154,3009,3138,2141,2254,1932]),(52514,[1272,2648,1575,2586,2980,1776,1994,1591,1285,2198,1516,2322,1116,1467,2045,2894,1874,1099,1630,2678,2193,2723,3304,1922,2022,1804]),(56399,[2502,3364,1791,1448,2497,1777,2142,1676,1818,2393,2418,1664,3394,2206,2826,2144,2158,2145,1091,2840,998,2276,1305,2268,1850,3408]),(62097,[1909,2730,1853,3048,2278,2778,2255,2630,3180,2154,1926,2803,1965,3177,1503,1917,2283,2558,1708,1271,1863,3400,2525,2641,2836,2906]),(51731,[3111,1814,980,2238,1865,1399,2594,1864,1981,2282,2581,3080,2501,1404,1272,1944,1714,1716,1822,945,3226,2160,1507,2186,1220,2325]),(57772,[2479,2585,2750,1559,1722,2625,1791,3042,980,1938,2083,2948,2718,2335,1449,2819,2083,2080,2620,1983,2197,780,2942,1818,2692,2754]),(54033,[1582,1918,2440,1227,2572,1431,2737,2670,2563,3057,1807,2585,1290,2539,1258,2365,2285,2413,2863,2590,1343,1673,1077,2468,1702,1578]),(54708,[2783,2295,3211,1550,1944,2033,1497,1078,2790,3048,1860,1902,2371,1694,2257,1866,2768,2212,1465,1278,2260,1911,2692,2190,2869,884]),(60067,[2492,2492,2943,3115,3034,1970,2376,1728,2664,955,1701,2181,3217,2193,1946,2148,1224,2794,2588,3301,2962,2063,2059,2535,1978,1408]),(58973,[2005,1985,1247,1690,2463,2433,2381,2868,1198,2346,3023,2427,2371,3110,3675,1552,2350,2295,2426,2113,2854,2441,1934,2293,2660,833]),(52908,[2115,1960,3114,1423,2119,1971,2136,1124,2823,2605,2493,1854,2758,1954,1769,1548,2533,2042,1138,1167,1828,1736,2917,1960,3031,790]),(62613,[2172,2524,2035,2988,2510,3073,2300,2268,2624,2480,2051,2718,1631,3205,1642,2207,1870,2834,1929,1253,1607,3368,2197,2941,3291,2895])]
private def n4_1 : LNR := [(54123,[1566,1774,2557,2165,2031,2080,1540,1978,2218,2505,1859,2209,2239,1904,2485,2410,1914,2040,2162,1947,2284,2149,1516,2003,2165,2423]),(53452,[2686,3636,1752,1485,2136,2017,1825,1649,1746,2388,2463,1452,2972,2621,2547,1890,1498,2394,1076,2786,822,2174,1531,1638,1496,2772]),(54048,[1505,2456,1933,2373,3115,1910,1985,1688,1399,2154,1734,2133,1620,1998,1800,2850,2016,747,1822,2603,2433,3166,3538,1655,1495,1920]),(53536,[1738,2233,1947,2143,3236,1538,1867,1860,1404,1653,1475,2419,1439,1812,1953,2702,1798,1167,1926,2493,1995,3636,3480,1538,2132,1952]),(56899,[2058,1702,1114,1612,1129,2702,2055,1336,2460,2095,2188,992,2125,2364,1562,2534,2895,2658,3207,3307,3086,2349,2292,1764,2691,2622]),(60301,[1579,2465,1832,2920,2649,2452,2017,2612,2816,1830,1936,2437,1966,3579,1538,1656,2221,3007,1752,875,1834,3149,2181,2545,3439,3014]),(51251,[3424,1440,934,2305,2096,1468,2615,1690,1994,2698,1853,2691,2548,1937,1446,1446,1440,1805,1906,1222,3246,1695,1711,2315,1116,2210]),(57920,[2878,2014,2731,1673,2243,3004,1828,3092,1149,1350,1568,3174,2805,1893,1544,3004,2820,1951,2430,1896,1810,1133,2698,1681,2771,2780]),(55601,[2412,2544,2742,2283,1840,2590,2295,2902,2890,1713,2940,1995,1338,1342,2215,454,1627,519,2482,2864,2233,2047,1881,1967,2782,2704]),(58068,[2517,257,2827,3272,2109,1925,2674,2761,1785,2582,3130,1488,1333,2152,2713,2215,2730,3150,837,2687,1927,2035,2756,2219,1469,2518]),(61121,[2403,2615,3103,3135,2748,1576,2475,1702,2517,840,1626,2515,3039,1704,2357,2196,1482,3343,2993,3287,2651,2074,2029,3030,2083,1598]),(57459,[2496,286,2503,3146,2045,1644,2048,2788,1903,2495,3360,1494,1363,2215,2594,2294,2653,2809,900,2895,1759,1626,2914,2759,1817,2653]),(50705,[3050,1910,667,2204,1758,1598,2313,1817,2440,1989,2579,3346,1720,1011,1612,1775,1561,2469,2026,757,2778,1903,1861,2051,936,2574])]
private def n4_2 : LNR := [(53495,[1815,1855,2142,2532,1543,1910,1894,2332,2249,2009,1950,1994,2371,2177,2589,2473,1933,1552,2301,1808,1880,2157,1663,2159,2183,2024]),(57106,[2976,3471,1800,2030,2193,1733,2579,1788,1679,2894,2443,1692,3082,2320,2903,2022,2009,2453,1695,2614,959,2364,1644,1245,1618,2900]),(54618,[1506,2668,1765,2494,2705,1313,1910,2030,1139,2751,1843,2149,1584,1683,1797,2711,1831,968,1882,2912,2642,3272,3443,1953,1922,1745]),(55762,[1959,2016,2572,980,2556,1333,2595,2586,2770,2811,2179,2573,1172,2883,1463,2728,2081,2357,3063,2555,1338,1867,1477,2579,1553,1716]),(55498,[2100,1332,1238,1867,989,2129,2211,1122,2450,2295,2014,1548,2197,2818,1599,2188,2620,2659,2886,3355,2927,2386,2231,1137,2859,2341]),(62079,[1975,2877,1589,3326,2203,2616,1826,2682,2680,2752,1751,2492,2034,3071,1489,1667,2468,2738,2118,1509,1899,2955,2346,3191,2999,2826]),(51250,[3041,1374,1014,1837,2479,1615,2215,1773,2363,2470,1588,2632,2389,1596,1648,1675,1553,2065,1645,1034,3339,1907,1658,2356,1246,2738]),(60975,[2186,1942,1604,1602,2844,2858,2392,2558,1389,2138,2571,2656,2314,2921,4026,1790,3062,2171,2423,2144,3061,2459,1932,2437,2232,1263]),(55413,[2743,2484,2972,1498,1810,2397,1746,1184,3122,3002,1985,1791,2178,1314,2392,2277,2181,2361,1479,1435,2066,1899,2846,2445,3122,684]),(55229,[2255,0,2534,2968,2431,1947,2423,2639,1945,2204,2801,1702,1656,1913,2441,1842,2572,2813,727,2692,1427,1603,2635,2432,1966,2661]),(59712,[2018,2367,3245,2909,2629,2082,2629,1316,2606,531,1847,2746,3061,1703,2234,2426,1772,3016,2326,3089,2623,2169,1792,2925,1754,1897]),(57998,[2240,2584,2835,1357,1402,2092,2070,3327,1103,1818,1716,2969,2929,2266,1670,2624,2408,2064,2141,2038,2602,802,3050,2043,2721,3127])]
private def n4_3 : LNR := [(53651,[1662,1823,2487,2473,1787,2078,1654,2173,1951,2235,2069,1956,2383,2038,2318,2460,1918,1838,2369,1763,2060,2345,1442,1953,2243,2173]),(56295,[2731,3657,2054,1547,2738,1764,2432,1665,1815,2289,2600,1145,2685,2243,2790,2366,1976,2724,1694,2160,960,2261,1600,1347,1961,3091]),(56482,[2725,2344,2707,1478,1501,3021,1851,2783,794,1878,1783,3293,2515,2094,1665,2769,2164,2067,2192,1925,1855,857,2943,2057,2560,2661]),(55465,[1423,2343,2745,962,2668,1717,2402,2300,2826,3262,2410,2365,992,2830,1366,2502,2136,2279,2932,2687,1764,1391,1201,2826,1285,1851]),(56272,[2348,1403,1005,1718,1305,2219,1960,1309,2481,1681,2095,1606,2222,2494,1657,2596,3307,2506,2841,3317,2726,2539,2091,1501,2869,2476]),(61432,[1806,2885,1886,2958,2178,2682,1968,2489,2742,2451,1815,2404,1965,3279,1514,1739,2151,2961,2141,1178,1751,3245,2589,3058,2739,2858]),(59312,[2503,2386,3188,3035,2705,1996,2635,1655,2221,1189,1307,2124,2965,1935,2149,1868,1242,3274,2962,3161,2832,2055,2016,2469,1968,1472]),(54827,[2511,2463,2628,2549,2297,3025,2437,2532,3027,1556,2568,2210,1169,1278,2178,454,2424,532,2250,2603,2124,1790,1582,1506,2428,2706]),(56727,[2773,2201,2816,1577,1919,2651,1823,1467,3429,3215,1937,1940,2826,1605,2307,2433,2606,2064,1049,1673,2251,2174,2676,2211,2641,463]),(57345,[1641,1911,1417,1033,2456,2656,1925,2687,1419,1738,2751,2696,2335,2565,4168,1341,2215,2388,2492,1909,2757,2672,2325,2582,1997,1269]),(54922,[1808,1740,2767,1016,2635,985,2450,2434,2803,2836,2084,2909,1348,2857,1454,2092,2202,2162,3302,2611,1148,2038,1742,2233,1560,1706])]
private def n4_4 : LNR := [(52471,[1595,1906,2237,2456,1582,1909,1610,2216,2121,2170,2022,2361,2154,1784,2493,2246,1835,2204,2257,1952,1880,2054,1674,1681,1955,2117]),(51863,[3410,1383,1132,1761,2576,1601,2131,1873,2223,1995,1865,2649,2295,1347,1485,2007,1536,2060,1747,994,3254,2191,1454,2571,1560,2763]),(55794,[2909,2638,2955,1455,1249,3238,1873,2779,1193,1619,1619,3111,2218,2753,1406,2716,1695,2157,1958,2199,1969,872,3233,1672,2017,2291]),(57113,[1752,1897,2555,996,2880,1622,2583,2868,3048,3407,2025,2420,1525,2731,1334,2570,2431,2159,3206,2543,1662,2143,1435,2365,1150,1806]),(51836,[2206,1553,504,1578,1031,2415,2413,1441,2281,1628,2208,1171,2058,2490,1451,1970,2369,2756,2738,2963,2321,2183,2323,1144,2828,1813]),(58501,[2747,445,2639,3162,2134,1690,2332,2831,1743,2573,3308,1454,1361,2349,2535,2404,2504,2790,1017,2793,2021,1838,2745,2498,1941,2647]),(59356,[1942,2141,1501,1579,2947,3209,1739,2862,1169,2318,2529,2591,2260,2655,4042,1652,2945,2457,2199,2099,3085,2332,1662,2376,2127,938]),(56062,[2784,2500,2141,2793,2528,2882,2021,2410,3120,1553,3277,2062,1511,1672,2210,844,1903,316,2704,2598,2049,1567,1788,1722,2545,2562]),(56813,[2297,2439,2908,2101,1851,2197,2487,3000,3242,1743,2002,1597,1668,1617,2620,503,2380,625,2306,2406,2888,2097,2020,1937,2675,3207]),(53367,[1541,1404,932,1220,746,2923,2226,1172,2404,2226,2139,1139,2104,1934,1496,2158,2276,2709,2420,3416,2574,2259,2174,2385,2828,2562])]
private def n4_5 : LNR := [(53344,[1929,1963,2243,2605,1570,2015,1648,2245,2322,2000,1740,2013,2185,2242,2534,2512,2174,1735,2288,1753,2047,2130,1780,1823,1843,2005]),(55653,[2543,3382,1708,1926,2606,2001,2114,1647,1756,2655,1910,1520,2949,1816,2946,1935,2660,2886,1607,2454,775,2003,1691,1555,1463,3145]),(53044,[1309,2416,1758,2562,3608,1458,2145,1761,1148,2221,1500,1767,1539,1700,1817,2617,1943,969,2075,2398,2237,2652,3138,1742,2564,2000]),(52246,[1191,2540,1456,2384,3337,1793,2014,1741,1201,1974,1657,1839,1482,1559,1863,2883,1757,1011,1795,2528,2004,2642,3245,2251,2210,1889]),(60136,[1842,2770,1627,3367,2130,2549,1745,2575,2424,2585,1671,2545,1791,3006,1427,1533,2186,3052,2190,1251,1631,2962,2234,3192,3210,2641]),(58002,[2058,2088,2606,1570,1824,2930,2007,3461,1293,2266,1685,3019,3421,2049,1496,2452,1944,1958,2477,2111,2123,1062,3382,1741,2226,2753]),(56049,[1878,2051,2450,1211,2727,1964,3020,2929,2631,2980,2032,2162,1395,2856,1166,2698,2627,1909,3023,2556,1409,1959,1199,2767,1019,1431]),(56628,[2542,2399,2955,1833,1776,2172,2764,1195,3026,3245,2448,1631,2596,1771,2211,1997,2283,2063,1817,1130,2156,1855,3234,2003,2871,655]),(56609,[2231,2139,2856,1707,2472,2141,1974,1349,3309,2875,2908,2046,2926,1413,1858,2611,2986,2088,1188,1187,2198,1784,2502,1946,3107,808])]
private def n4_6 : LNR := [(55937,[2182,1856,2048,2476,2001,2192,1690,2182,2702,1987,1905,2158,2280,2270,2639,2832,2148,1524,2348,2031,1903,2125,2041,2225,1924,2268]),(57673,[2833,3039,2168,1629,2565,2238,2438,1940,1853,2936,1862,1636,3156,1654,2937,2167,1918,2644,1484,2557,1124,2867,1346,1413,1892,3377]),(53643,[1546,2515,1778,2130,3111,1695,2429,2047,1242,2275,1704,1779,1321,1694,1887,2873,1226,1197,1902,2588,2318,3272,3681,1801,1916,1716]),(53378,[1522,1209,674,1591,1204,3173,2064,1073,2362,2231,2179,1365,2201,2030,1359,2258,2743,2698,2750,3087,2522,2142,2288,1770,2586,2297]),(51103,[3053,1399,1202,1586,1917,1440,2419,1448,2020,1831,2475,2913,2087,1572,1939,1553,1296,2296,2256,689,2780,2275,2251,2596,1017,2793]),(59809,[1851,2474,2862,1350,1534,2501,2296,4038,1738,2058,1792,2855,3262,1928,1748,2470,2406,1864,2169,2121,2977,1227,3380,1519,2244,3145]),(55407,[2708,2670,2584,2907,2459,2740,2077,2497,2511,1706,3117,1923,1066,981,2291,586,2240,1072,3071,2323,2183,1617,1529,1310,2674,2565]),(55334,[2621,168,2861,3057,2149,1613,2028,2936,1652,2115,2864,1463,1604,2298,2225,1934,2426,2723,469,3116,2021,1885,2581,2601,1608,2316])]
private def n4_7 : LNR := [(53604,[1739,1915,2246,2538,1656,2273,1848,2159,2176,2023,2031,1719,2342,2144,2449,2564,2139,1630,2367,1678,1970,2033,1663,2301,1872,2129]),(56839,[2619,3458,2084,1809,2421,2169,2507,1733,1684,2798,2079,1571,2883,1671,2787,2372,2317,2872,1397,2484,1187,2394,1231,1463,1629,3220]),(54976,[1679,1726,2307,1125,2925,1801,2591,2688,2929,2560,1970,2769,1524,2229,1320,2447,2733,2129,2750,2792,1082,1718,1243,2784,1531,1624]),(60767,[1675,2713,1588,3229,2111,2702,1746,2174,2400,2634,2391,2716,2132,3081,1427,1510,2006,2936,2383,1282,1482,3096,2613,3109,2815,2816]),(50380,[3225,1709,937,1931,1752,1427,2650,1986,1936,2040,2085,2792,1956,934,1495,1900,1546,2309,1726,788,3133,1975,1633,2591,1458,2466]),(57772,[1918,2167,1443,1510,2281,2709,2744,2429,1153,1984,2700,3011,1635,2733,3997,1994,2139,2193,2051,2100,2585,2205,1527,2565,2921,1078]),(62147,[2280,2724,2937,3052,2594,1915,2365,1549,2571,1190,2087,2250,2972,1780,2437,2465,1386,3306,3236,3069,2972,2067,2392,3007,1713,1831])]
private def n4_8 : LNR := [(53073,[1735,1792,2430,2345,1889,2074,1801,2294,2289,1779,2055,1757,2324,2327,2418,2453,1892,1845,2270,1588,1970,2347,1709,1728,1894,2068]),(57934,[2290,2080,2508,1375,1945,2948,2080,3461,1289,2081,1899,2794,3314,2080,1543,2777,1989,2068,2366,1906,2050,990,3172,1742,2522,2665]),(53782,[1747,1257,1267,1274,1051,2738,2028,1013,2159,1964,2303,1130,2098,2062,1461,2247,2241,2701,2853,3207,2723,2485,1993,1795,3156,2829]),(61768,[1931,3070,2066,3308,2288,2839,1959,2597,2536,2425,2239,2467,1522,3231,1198,2092,2234,3259,1827,1102,2237,3095,2294,2429,2801,2722]),(61996,[1996,2611,2780,3411,2514,2214,2439,1483,2829,1174,2253,2958,3120,1955,2196,2821,1900,2825,2406,3425,3124,1970,1879,2552,1614,1547]),(56768,[1879,2400,1527,1265,2589,2789,1694,2796,1386,1963,2246,2692,1837,2768,3819,1302,2777,2513,1991,2140,3130,2271,1727,2124,2061,1082])]
private def n4_9 : LNR := [(53557,[1827,2027,2290,2342,1951,2139,1818,2023,2154,1677,2373,1608,2268,2457,2324,2613,1927,1767,2401,1578,1945,1923,1715,2314,2041,2055]),(53599,[946,2932,1995,2498,2749,1611,2935,1970,1127,2168,1315,1717,1217,1448,1861,2835,2250,1165,1585,2211,2890,2559,2799,2376,2262,2178]),(52540,[1165,2539,1804,2397,3195,2309,2747,1394,1292,1683,1274,2059,1172,1156,2127,2856,2305,1201,1859,2115,2037,2636,3261,1976,1882,2099]),(61057,[2068,2463,2005,3024,2370,2553,1843,2391,2918,1798,2007,2943,1711,3374,1455,1890,2170,2903,2078,1158,1486,3780,2676,2247,2870,2876]),(56293,[3046,2720,3060,1751,1343,2387,2033,1446,3166,2800,2189,1812,2317,1801,2158,2246,2818,1980,1297,1509,2228,2035,3053,2137,2436,525])]
private def n4_10 : LNR := [(54032,[2125,2209,1840,2485,1546,2114,2033,2274,2269,1784,2243,1703,2258,2435,2242,2590,2304,1671,2355,1906,1850,1781,1982,2419,1803,1811]),(58017,[3002,3411,2242,1579,2255,1433,2761,1395,1784,2540,2494,1647,2961,2503,3098,2552,2045,2091,1503,2515,924,2828,1433,1529,2132,3360]),(55725,[1513,2305,2846,979,3023,1257,2169,2504,2702,3004,2255,2347,1126,2532,1557,2480,2240,2442,3341,2401,1710,1661,1340,2535,1476,1980]),(55485,[1596,2097,922,1374,2865,2172,2076,3050,1941,1224,2535,2591,2190,2678,3752,1650,2133,2873,1938,2071,2339,2047,1812,1510,2989,1060])]
private def n4_11 : LNR := [(52533,[1872,1969,2557,2097,2035,1878,1666,1992,1963,1798,2177,1470,2285,2313,2153,1959,2162,2120,2533,1399,2057,2101,2104,1938,1862,2073]),(54624,[2436,2597,2729,1257,1456,2863,1235,2959,1278,1793,1424,3150,2102,2270,1634,2504,1538,2537,1868,2312,2235,592,2918,1749,2226,2962]),(60085,[2020,2195,2939,3498,2285,1842,2818,1086,2123,1793,1899,2777,3252,2514,2181,1800,1421,2770,2926,3229,3030,1688,1970,2316,1969,1744])]
private def n4_12 : LNR := [(52477,[1938,2169,2148,2445,1421,2117,2072,2590,1928,1822,1903,1716,2202,2228,1930,2233,2227,1954,2204,1948,1826,2261,1782,2092,1782,1539]),(60292,[1706,2478,1833,3305,2452,3208,2196,2003,2575,2640,1530,2610,1954,3452,1671,1565,2515,2798,1981,1042,1639,2540,2281,2920,2538,2860])]
private def n4_13 : LNR := [(52530,[1793,2172,2441,2331,1701,1932,2145,2194,1603,1771,2167,1630,2162,2038,2004,2212,2182,2035,2351,1569,1964,2408,1534,2174,2121,1896])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1536 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 2359296 2146 119738216 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 2359296 2146 119738216 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 2359296 2146 119738216 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,2,4,5,6,7,8,9,10,11,15,16,20]
private def cSh5 : LNN := [[11,0,1,0,2,3,4,5,6,7,8,7,11,2],[0,11,0,1,6,2,3,4,5,11,7,8,7,3],[1,0,11,1,5,6,2,3,4,10,11,9,8,4],[0,1,1,11,3,4,5,6,2,8,9,11,10,6],[2,6,5,3,11,0,1,1,0,2,3,7,8,7],[3,2,6,4,0,11,0,1,1,6,2,11,7,8],[4,3,2,5,1,0,11,0,1,5,6,10,11,9],[5,4,3,6,1,1,0,11,0,4,5,9,10,10],[6,5,4,2,0,1,1,0,11,3,4,8,9,11],[7,11,10,8,2,6,5,4,3,11,0,2,3,7],[8,7,11,9,3,2,6,5,4,0,11,6,2,11],[7,8,9,11,7,11,10,9,8,2,6,11,0,2],[11,7,8,10,8,7,11,10,9,3,2,0,11,6],[2,3,4,6,7,8,9,10,11,7,11,2,6,11]]
private def cU5 : LU1 := [[],[],[(4,6,9,20000),(6,9,11,20000),(6,9,11,20000),(4,6,9,20000),(7,9,12,20000),(7,9,12,20000),(7,9,13,20000),(8,10,13,20000),(8,10,13,20000),(7,9,13,20000),(4,6,9,20000),(4,6,9,20000),(8,11,12,20000),(3,9,12,20000),(3,9,12,20000),(8,11,12,20000),(8,11,12,20000),(7,11,11,20000),(7,11,11,20000),(8,11,12,20000),(6,9,11,20000),(7,9,12,20000),(7,9,13,20000),(3,9,12,20000),(3,9,12,20000),(6,9,11,20000),(7,9,13,20000),(7,9,12,20000),(8,10,13,20000),(8,10,13,20000)],[(4,9,12,20000),(4,9,12,20000),(6,7,10,20000),(6,7,10,20000),(6,7,10,20000),(7,12,13,20000),(7,12,13,20000),(6,7,10,20000),(4,9,12,20000),(4,9,12,20000),(7,12,13,20000),(6,11,12,20000),(6,11,12,20000),(7,12,13,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(7,11,13,20000),(7,11,12,20000),(7,11,12,20000),(7,11,13,20000),(7,11,13,20000)],[(8,11,12,20000),(8,11,12,20000),(8,11,12,20000),(8,11,12,20000)],[],[],[],[],[],[]]
private def n5_0 : LNR := [(271714,[12623,10443,11500,8346,9510,7968,10084,11019,9856,9640,9250,10705,12528,10462,10200,11396,8437,10607,8404,11440,11144,11459,10801,10777,12235,10880]),(229308,[5852,11486,12992,7421,11922,3259,8089,10361,14985,6477,15160,9256,10826,9731,11360,7231,5520,9165,8190,4460,5372,7225,6743,11103,10457,4665]),(250457,[9234,6285,9161,4422,9683,11614,11629,9143,13608,13816,9534,4213,9341,3294,11190,17904,12275,11023,11005,1953,13652,10510,9566,9030,7512,9860]),(219593,[7872,10088,12897,5712,13167,5957,7439,9335,12714,5231,12583,10164,12914,9801,11547,7882,2644,8659,8769,4184,2998,6376,8132,9905,8656,3967]),(246264,[6035,6235,10876,11933,10673,8695,8717,4569,14619,11293,7667,5579,8250,9802,9292,9293,7556,8926,8508,15027,8058,2968,14764,10775,10350,15804]),(231657,[6233,4869,4667,13717,10696,8253,7597,6397,7531,6216,11413,10931,8022,13466,7254,14276,8115,7252,6746,10894,16388,10534,5505,6417,12204,6064]),(253159,[11055,7789,9361,12434,9489,9382,12666,4862,4223,12843,9566,6744,11394,13989,16660,2180,7831,8475,13646,5693,11917,12723,12973,6407,10062,8795]),(227532,[13065,9370,8965,9182,7890,11990,9166,13389,5282,5453,13918,5088,9756,5789,574,6408,4852,5614,12338,10193,7989,11943,11378,6983,7767,13190]),(253344,[10345,10200,9604,5242,10161,9843,13690,3101,7843,8608,14520,14300,11581,7759,7466,8140,14084,16153,10812,14016,9233,8040,7424,7583,3723,9873]),(224736,[5227,8750,8362,7065,10500,11264,2273,10661,5217,10524,1777,7685,14775,9072,5175,5236,13910,12451,7127,7604,7975,10871,7088,12096,11826,10225]),(253326,[5713,12141,11760,15197,4511,13147,13816,11902,8859,14634,6985,15472,11505,10024,6288,10007,7584,7338,6129,7148,10101,7407,13076,10843,6845,4894]),(235352,[8851,10271,8928,10840,13553,10134,6065,10395,8233,13377,2703,5509,14433,6538,4247,4918,13981,13453,7877,8797,6636,11228,2730,10031,12966,8658]),(261644,[12301,15181,6758,14871,14174,8224,5636,12198,8229,10851,10096,11464,2021,10129,11257,12152,8981,16722,7791,5530,8334,9634,11662,7689,6993,12766]),(249235,[8739,5294,12875,14595,9515,6787,8937,4865,16537,12176,7568,6434,7265,8957,8352,9170,9687,8513,9686,14720,7240,3408,14290,8137,10877,14611])]
private def n5_1 : LNR := [(266015,[13042,11327,10984,8018,8566,6723,9383,11615,9057,10889,9043,10398,10715,10475,9928,11330,9696,9995,8476,11880,10707,11097,9397,11393,12101,9780]),(215457,[6753,11235,12568,4605,10982,4124,8764,9670,13442,6446,13264,6404,9003,11226,11634,8604,3495,11379,7298,5615,2770,7521,7784,9260,9595,2016]),(248631,[7892,9282,10212,4371,8822,11821,10475,7104,14980,14577,9303,6866,9533,6132,9774,17311,10154,5150,10570,3148,12357,13523,6545,7438,8092,13199]),(250424,[8559,11071,8137,7173,8032,6842,12766,3343,9149,10408,15325,14913,11399,5403,7831,7821,13820,15122,11731,13315,10705,8782,5894,7875,4878,10130]),(242933,[5587,5893,12222,11299,8460,6805,8505,6078,14056,10214,7271,5990,5387,9137,9254,8325,9685,9836,9646,14785,8520,3409,14581,10172,11991,15825]),(231602,[7063,1653,7439,11707,11220,7350,8796,7944,7791,3441,10634,12132,7882,12280,7759,14660,6036,9192,7533,11730,16165,10453,6863,5484,11825,6570]),(259227,[10052,7748,11568,11115,13243,6277,12975,6356,5637,11753,9203,5717,12823,11769,16880,2526,8683,7303,13034,7740,14433,13942,12926,8081,7177,10266]),(242810,[10470,10299,7061,10629,9420,10889,10629,13328,7258,7375,15701,3627,9004,8263,2027,8180,3844,7784,11458,11831,7357,13884,9857,11260,6868,14507]),(262144,[13469,15105,5419,13445,12923,11309,6411,9080,9376,10536,10052,14123,5387,5911,12592,9963,6427,14896,7970,4864,9685,10079,15449,4868,10875,11930]),(222076,[6453,7079,8769,7252,9479,11169,6517,10044,7103,8980,2014,8733,13149,8368,4625,3585,11659,13813,7456,6007,8213,11020,5238,9146,14877,11328]),(239539,[8642,11434,9441,15696,144,13007,13007,9788,6973,13921,7128,10857,12475,9962,8152,10242,5483,9181,6781,6987,10808,5136,11734,13282,5374,3904]),(222107,[5433,6934,7679,7884,10298,11726,5629,11256,5266,12823,2010,10044,12711,9170,5923,4300,10565,13295,7606,7734,5351,10902,4080,9097,13687,10704]),(240551,[7320,3472,7608,14809,9925,9246,4686,9982,9345,6193,11725,10415,5942,14473,8956,13348,8141,9614,8791,12405,16448,11010,4133,6806,10419,5339])]
private def n5_2 : LNR := [(246987,[12120,8502,8828,7538,8912,5617,9702,11174,8192,9936,7997,10387,11005,9757,8936,10837,9411,8667,8306,11511,8857,11349,12114,9965,7397,9970]),(245274,[8474,7300,10993,4007,4776,10896,9584,7518,13102,12444,7761,7420,8745,6347,10071,17445,9497,9696,15866,2370,12656,12020,9232,5805,9141,12108]),(234721,[13104,10007,7920,9440,7285,13944,7842,13083,4442,10290,15566,3044,7387,4094,3552,6209,3316,8267,12930,12963,10236,9682,9729,9396,10923,10070]),(250659,[8017,10114,9566,4726,7382,11391,12926,6596,8597,7993,15545,14415,11826,5478,11252,5667,14098,14460,7306,14718,11326,7480,6740,6414,6063,10563]),(249171,[8776,4467,9246,13759,9906,9996,9871,4996,14926,9766,9545,5332,12246,7428,10901,9024,9443,8360,6130,15215,6479,1689,14466,8798,12780,15626]),(241028,[5821,7391,4357,13277,9066,9850,4198,3925,7886,2410,10282,11389,11740,14344,8270,14938,5914,8919,7534,11783,17559,12177,7348,11753,10710,8187]),(262391,[6747,11281,7863,13371,9731,6259,8760,7335,6366,12666,12711,7083,10545,13833,14593,2241,14584,5674,14694,5442,12090,15684,13924,8795,10088,10031]),(261899,[9191,8190,12141,13277,8634,14633,11062,9711,9171,5844,5959,12087,5542,5021,17461,11907,11216,7272,13048,14585,1807,16079,7568,14464,9952,6077]),(256577,[14063,13158,8953,13129,15769,10473,6965,12890,6442,6420,9729,14837,4163,7571,13163,10714,7919,13858,6552,4341,8117,6161,12641,4207,9542,14800]),(251764,[13616,12256,2195,4605,12166,13654,13847,11979,15024,6971,6112,10474,5170,14486,5328,5549,13335,5789,12692,8710,11163,5919,9834,13433,10069,7388]),(231559,[8727,12067,11957,17067,1371,10047,17511,11960,7531,11209,6839,9257,9810,10308,6078,8841,9356,6519,4155,5852,11035,4692,7495,9690,6064,6121]),(259457,[7277,8911,14999,8980,14612,8321,11077,8328,3058,12506,11018,5752,8060,15694,15481,2777,12051,6327,12427,7237,13773,12551,12479,7920,8325,9516])]
private def n5_3 : LNR := [(258963,[12910,9485,9643,8352,7936,7240,10961,11380,9017,7835,9656,9141,12642,10667,10559,11047,10457,10415,6804,10077,9300,10582,10311,9908,10593,12045]),(233342,[7881,2776,6349,14621,12072,8971,7046,8223,7541,2443,10353,9909,9545,11092,8460,14578,7994,8996,8400,10854,16713,10185,6231,6183,10223,5703]),(267994,[9262,9859,11733,11489,14904,8565,11294,6378,4056,14143,10439,6191,12167,14571,16593,4504,9390,6800,11561,8353,13615,13711,13067,9313,7342,8694]),(242019,[9728,9293,4964,10439,8654,12095,7365,15604,5871,10497,17393,5669,9506,6499,2908,6653,4048,6901,12345,12114,7220,13589,10937,11931,6974,12822]),(247309,[9976,10909,8589,4709,6843,12440,11813,3464,7714,10196,15764,15861,9974,6757,9203,5079,14505,14626,8972,13978,9432,8819,7033,6533,4769,9351]),(245217,[7986,5004,13759,11265,8212,9419,5876,6016,14248,9992,8524,4119,6966,8569,10908,7512,10926,11842,8146,14296,10547,1130,14067,11609,9953,14326]),(249169,[6004,13126,12206,16967,1871,11720,15683,12535,8318,11078,6764,12007,12052,10402,5019,11411,8584,7343,7990,6216,11123,4602,11332,11932,6670,6214]),(253646,[10366,13051,1258,7670,11411,12784,10870,12873,14910,8951,4158,9315,10480,16335,11764,8864,8798,7536,12843,14661,8262,6438,9507,6612,6508,7421]),(241666,[10990,16043,7002,10028,14589,7638,7052,12037,3590,9495,7149,13654,1826,3727,12502,12050,9513,10992,7425,5582,10275,5426,12183,8140,9780,12978]),(262816,[8156,9436,11940,13375,11265,11316,11893,9842,10917,4678,6257,9694,5657,3452,13444,12608,14453,7993,10778,14085,3208,17204,10938,14806,9883,5538]),(246270,[12422,12148,11644,8473,8251,7983,11602,1846,7049,10595,14356,14165,10565,8226,8559,8709,13721,11018,12735,14209,7790,8178,1975,5921,4004,10126])]
private def n5_4 : LNR := [(270314,[12830,9710,10240,8389,9187,7907,10430,11124,9604,9877,10175,11033,12596,11000,10509,11113,8404,9911,8195,11403,10599,10710,10027,12768,11577,10996]),(224892,[5354,12708,11586,4827,10997,5696,6828,7931,13128,8360,14980,8278,11224,11841,10223,8326,5037,9402,8216,5024,4078,7670,8928,9908,11980,2362]),(259213,[6094,5058,9316,3946,6956,16318,9910,10924,13285,15047,11195,8927,8268,9447,12936,15935,9987,9669,10787,2900,10607,12500,8612,8880,8476,13233]),(250932,[8879,4690,10660,4516,6828,15041,8312,11007,12958,12466,9647,8098,11755,7530,12966,16883,11701,7880,9389,2939,9990,11500,9125,5735,6425,14012]),(216763,[9220,10283,13304,4735,12052,6839,6685,8530,11524,5700,13059,7455,12287,9554,10276,8010,4724,9932,7328,4534,4048,5790,10740,9818,9522,814]),(246062,[5718,5649,12217,12423,11107,6764,7569,6486,15405,11132,7999,6583,8455,6350,9656,8060,11342,6893,7711,15583,9040,2698,15583,9621,11000,15018]),(239300,[6878,3376,4844,14366,11643,8110,6798,8890,9735,8137,11607,10374,7115,12913,7553,13644,8866,9561,6043,11790,16946,11637,6036,7043,11585,3810]),(238055,[10136,8920,9067,11024,11905,13203,4367,5816,7209,10280,1310,8676,15986,11127,5289,5708,11323,12877,10715,6683,5598,11252,3953,10427,13714,11490]),(262830,[3563,16594,13747,15883,5139,12301,13277,12212,7543,11940,7815,10873,12397,10770,5358,13130,9602,8432,9780,8272,12206,5620,10769,12349,6754,6504]),(230232,[7855,7824,7695,10672,13655,10246,6922,9088,7668,13901,1109,9195,13852,8067,4851,5641,8656,13381,8442,7589,6197,11751,2757,11223,11630,10365])]
private def n5_5 : LNR := [(264708,[13006,10532,10179,8432,7914,6388,11240,10450,10524,10285,9252,10400,10540,10360,9169,10357,9569,9798,8481,10697,10690,12178,9380,11324,12900,10663]),(219045,[7110,11937,13219,5555,10490,6413,8869,8164,13227,4333,14881,8700,9905,10914,10324,7142,5958,7242,9375,2559,3380,5976,6607,9459,12815,4491]),(258176,[9419,5786,10837,4492,12060,13797,9802,7799,13511,14084,10257,8912,11196,7115,10235,18642,10320,7214,11311,2894,10603,10437,8359,10276,5704,13114]),(249052,[8413,6108,9098,3765,9495,12467,10054,7683,13639,15427,9240,8187,10535,7232,10523,17597,8670,8584,10521,2951,10778,12758,9141,8380,5272,12534]),(257088,[8428,10760,7953,5331,8027,9714,13494,4789,5707,9808,16514,13166,11510,7022,10375,8830,16460,16758,10167,13483,10207,5521,7333,8828,7417,9486]),(243305,[5099,6430,11401,10996,8631,9227,7676,5323,13637,11770,9409,6818,4943,8062,10175,6980,10737,6378,7549,13817,9694,3703,14578,11977,12699,15596]),(259754,[15263,14454,8570,13556,10746,9373,2385,10859,8164,10075,9969,13748,2288,8872,12136,10912,7507,16589,9719,5336,9463,9805,14351,6266,8098,11250]),(219782,[8152,6836,8635,8749,7911,12096,3583,8930,6028,10272,1912,7844,12831,9733,5591,4072,11372,14409,8019,5760,7301,10894,4710,11496,12338,10308]),(255436,[3972,12994,13433,15575,2957,11745,15565,14308,10888,12558,5844,13353,11132,8837,6272,9302,6479,9770,9054,7788,12698,7762,11923,9014,6352,5861])]
private def n5_6 : LNR := [(261622,[12704,9664,11686,8008,9800,7916,9747,11868,8279,12070,9367,12168,11085,9428,9828,10417,9865,6970,9450,10885,9976,9109,8847,9764,12536,10185]),(226494,[3685,14519,9722,6260,11817,5248,7252,9509,13266,9362,13548,7466,12556,10850,11491,9938,5577,8209,9001,8006,1944,6592,9351,7252,11997,2076]),(241510,[9360,3559,7954,3621,7510,11882,11081,10469,12073,14632,10043,6142,9627,8103,11425,17384,10237,9363,7942,1970,9620,11862,9819,8197,5423,12212]),(250864,[10293,12177,8979,8164,11158,14731,10386,13837,4929,8054,14583,1857,7136,8038,1690,8983,5069,8471,13670,13774,9746,11581,11912,10366,10985,10295]),(254926,[8349,11920,10033,5879,9468,12169,12193,5612,8169,9130,16315,14860,9955,7885,8864,5843,16934,12888,8830,13874,11146,7644,4473,7736,4019,10738]),(258532,[9973,7538,13236,11288,8580,11204,10098,8581,9526,3015,6181,10833,5469,4513,14314,12091,15304,8476,12915,14006,3429,16772,11532,14876,10217,4565]),(244777,[14141,16176,6154,12133,12071,10878,7119,8958,5408,8672,8238,12601,1711,6877,13195,11162,6007,13014,7573,5442,8830,5698,10938,9185,9389,13207]),(240561,[13420,9849,2634,5060,9599,9074,12124,14305,15606,6429,2456,9466,7590,14219,8437,6480,11606,8656,13974,11185,11270,6195,10149,8370,6028,6380])]
private def n5_7 : LNR := [(264348,[12473,9030,8737,8169,8101,8702,12496,10356,8454,10803,10630,10494,10056,11350,9887,11192,9134,10422,9496,9955,9311,9719,10317,10666,14483,9915]),(215477,[6871,10819,10241,5119,8142,6686,5874,10373,12251,6531,14637,10483,11904,7984,14445,6166,3601,7648,8914,4924,4581,4665,7265,11348,10855,3150]),(244971,[9277,8768,10614,12765,10246,8617,12806,8050,3055,10485,10829,2985,8665,15887,16301,3046,13184,4996,7709,5624,11581,13472,10588,7307,7338,10776]),(249112,[10545,9535,9753,9945,11873,13141,6950,15721,4808,10336,15959,5020,10273,7045,2160,8788,4914,6526,12407,14369,7755,11277,11287,9257,7935,11533]),(248915,[14294,10986,2981,6318,10532,10584,10722,14944,17896,6953,4307,10030,5992,15267,8366,5572,13555,5886,14991,10669,11646,5555,8118,8308,6767,7676]),(258772,[11481,8456,15145,13881,8396,10610,10945,8817,8956,3859,6310,11499,7065,7120,13621,12973,12609,7531,14264,13527,2175,13456,6911,12373,8567,8225]),(249988,[9074,7757,11419,10511,9650,11756,12826,9227,9133,2386,5612,9639,6091,2658,14356,12062,13316,7087,10491,13802,3874,16090,10886,15120,9626,5539])]
private def n5_8 : LNR := [(263921,[13161,11993,10321,8233,8355,7906,9878,10700,8837,10129,9185,9095,12946,8143,10086,10966,10072,9483,8999,10615,11639,9521,10324,10237,12799,10298]),(239670,[8045,2741,7171,13010,9320,9218,4352,8445,7650,3590,12275,13920,9446,12502,7465,14269,10263,6203,9931,10843,14939,10040,7406,5061,15055,6510]),(272274,[9227,7141,12990,11924,14357,7171,10558,8751,5630,13418,10907,7487,12871,16378,14860,3925,11746,7798,13954,6897,12198,13157,13838,8289,7785,9017]),(247843,[7182,12642,15374,18003,1773,11731,13697,13332,7838,10741,6537,13481,10830,11409,6525,11758,10428,5503,8399,5810,8280,5881,8377,8489,6352,7471]),(261171,[12602,11940,2933,6518,11925,14412,10464,14437,16469,7055,4967,10077,9307,14899,10175,7248,11899,6840,13927,13065,10720,6151,8645,9414,7007,8075]),(253936,[10273,15072,5691,13091,16165,8678,8243,12095,7404,6364,9668,13828,4497,6600,11766,10927,8062,12730,6128,5027,9563,7779,13444,7706,8087,15048])]
private def n5_9 : LNR := [(271014,[11975,10594,11988,9837,10117,8828,10142,12715,11958,10667,10403,9636,10764,9811,10679,9296,9794,10552,8386,10287,12117,10238,6726,10768,12116,10620]),(210120,[9143,11080,12078,4635,9422,4441,5967,7964,10955,9438,12822,7637,8113,10882,11214,7816,4489,9138,8114,5554,4942,4937,7674,11813,9718,134]),(255995,[8878,4906,12572,13888,13230,8201,10061,3263,15261,11982,10248,8384,6336,10647,5943,10005,8122,9245,6179,14505,6708,4917,13939,12687,9381,16507]),(228353,[7060,4649,7887,12918,9411,5063,6729,7490,8193,3557,8429,9541,8799,11206,8313,14795,6015,11017,10425,12297,17926,11436,6302,4394,9788,4713]),(226356,[5827,9873,8156,7985,11053,10041,5584,5789,6537,9040,1511,9342,13277,11050,3830,6100,10181,12668,6807,6238,7782,13758,4842,14241,11804,13040])]
private def n5_10 : LNR := [(267003,[12696,11776,11031,7845,8842,8406,11529,11097,10125,10547,9644,9560,9283,10469,10139,10254,9929,9289,7145,11334,10866,11905,9326,10735,13131,10100]),(259642,[6701,9401,9873,5615,6253,6509,13677,6952,8773,10331,15635,14399,9573,9770,7641,7948,13437,19124,13428,14012,11236,7726,6333,8415,6013,10867]),(232829,[6084,5193,10743,9686,7525,6252,7786,4765,12501,11002,8102,6650,4826,8084,9156,8084,11151,7226,6654,13756,9516,2961,15701,12512,11525,15388]),(255512,[11194,17098,4273,15535,10656,7123,4624,11102,8684,9601,10912,12971,4279,7235,12079,10085,11638,13048,10028,2859,8278,9428,12255,5863,11943,12721])]
private def n5_11 : LNR := [(261851,[8921,12699,10143,9383,10015,9157,9595,9975,10676,7613,9189,9868,11454,11238,10740,9925,8566,9516,6339,11369,12742,12523,9097,10685,9380,11043]),(232762,[5032,11860,8881,7924,9751,5127,5136,10356,15673,8950,17614,11867,12683,7244,14210,4810,4473,7003,11178,5014,5315,7539,7714,11553,12412,3443]),(244059,[4764,10059,10465,9449,10549,8073,8622,4901,13278,12932,8545,2198,7230,11714,9584,12777,10961,9038,6492,16313,4453,3928,14321,7417,12209,13787])]
private def n5_12 : LNR := [(266212,[13537,9881,11087,8681,9765,7677,10800,9793,10103,12300,9487,11112,9453,10036,7836,9827,9308,9724,10381,9928,11196,10988,10134,11087,13439,8652]),(250991,[9605,11836,8910,5155,7061,11775,10580,2149,9953,10850,15923,16948,10073,9065,8245,5915,15162,12498,7384,14840,9498,11316,7016,5432,4628,9174])]
private def n5_13 : LNR := [(269851,[12774,10827,11028,9489,9185,9080,7261,12012,9558,10544,10101,9159,12881,9642,10812,10649,10536,10656,8386,11859,11532,9610,10375,12214,9620,10061])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9562 2377227944 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9562 2377227944 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 9562 2377227944 cN5 5 9 = true := by decide
private def cP6 : List Nat := [2,3,4,5,6,7,8,9,11,12,13,15,16,20]
private def cSh6 : LNN := [[11,0,1,5,6,2,3,4,11,7,8,9,8,4],[0,11,0,4,5,6,2,3,10,11,7,10,9,5],[1,0,11,3,4,5,6,2,9,10,11,11,10,6],[5,4,3,11,0,1,1,0,3,4,5,7,8,7],[6,5,4,0,11,0,1,1,2,3,4,11,7,8],[2,6,5,1,0,11,0,1,6,2,3,10,11,9],[3,2,6,1,1,0,11,0,5,6,2,9,10,10],[4,3,2,0,1,1,0,11,4,5,6,8,9,11],[11,10,9,3,2,6,5,4,11,0,1,6,2,11],[7,11,10,4,3,2,6,5,0,11,0,5,6,10],[8,7,11,5,4,3,2,6,1,0,11,4,5,9],[9,10,11,7,11,10,9,8,6,5,4,11,0,2],[8,9,10,8,7,11,10,9,2,6,5,0,11,6],[4,5,6,7,8,9,10,11,11,10,9,2,6,11]]
private def cU6 : LU1 := [[(2,8,10,20000),(2,8,10,20000),(5,6,10,20000),(5,6,10,20000),(5,6,10,20000),(5,6,10,20000),(10,11,13,20000),(10,11,13,20000),(3,10,12,20000),(3,10,12,20000),(4,9,12,20000),(4,12,13,20000),(4,9,12,20000),(4,12,13,20000),(4,9,12,20000),(4,9,12,20000),(3,10,12,20000),(4,12,13,20000),(7,11,12,20000),(7,11,12,20000),(4,12,13,20000),(3,10,12,20000),(10,11,13,20000),(7,11,12,20000),(7,11,12,20000),(10,11,13,20000),(2,8,10,20000),(2,8,10,20000)],[(10,12,13,20000),(10,12,13,20000),(10,12,13,20000),(10,12,13,20000)],[(4,7,8,20000),(4,7,8,20000),(3,3,8,20000),(3,3,8,20000),(4,7,8,20000),(4,7,8,20000)],[(7,11,12,20000),(7,11,12,20000),(3,11,13,20000),(4,12,13,20000),(3,11,13,20000),(4,12,13,20000),(7,11,12,20000),(7,11,12,20000),(4,12,13,20000),(4,12,13,20000)],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(109071,[4694,4222,3132,3844,4613,4555,4240,4313,4271,5777,4825,4076,3635,4661,3166,3990,3508,4056,4433,3826,4252,4268,4193,4935,4404,3182]),(109388,[2959,5290,3550,5922,6390,3953,2998,2616,3609,2937,5414,3781,4564,4725,6060,6422,5117,4243,3346,1717,3720,3099,4015,5518,4237,3186]),(107720,[4243,1097,2144,5115,3289,1640,3053,5171,5271,3343,5044,4595,3977,4411,4942,5329,4864,4612,3247,6956,3725,5416,4008,4391,4586,3251]),(116157,[1751,3859,5389,5707,4167,6734,5678,4591,5260,3525,4644,4007,2604,4801,4319,4352,3494,3136,6381,5811,4209,4918,1399,5842,3896,5683]),(98168,[4836,3873,5892,4372,1707,3464,4030,5075,2520,5776,5250,2411,3521,4416,5359,2462,4838,3606,2769,4070,1876,2164,2090,3143,4374,4274]),(104043,[5315,3305,4033,7016,4682,5187,2742,4052,4430,2888,3931,1929,4512,2562,2599,1444,3982,3879,3620,3369,4482,5508,6003,3556,3846,5171]),(118095,[4158,5168,4282,4795,4139,5317,5823,5439,4572,3433,4235,5442,5852,7671,4579,3786,3918,2639,1903,4302,5637,4123,5374,2382,5351,3775]),(115807,[5876,5504,5633,2303,4565,3873,3794,5701,4270,2952,4734,2485,2719,3597,5848,4801,4704,5329,5483,4727,7324,4617,4355,3550,4504,2559]),(117069,[5041,4953,5721,4186,6125,3303,2205,5344,3088,6098,3941,5693,5360,3564,3799,5444,5392,1849,6455,5117,2733,5101,4898,2910,3435,5314]),(121362,[4793,3781,5083,3860,5200,5213,4151,3447,3164,5128,3515,5872,6968,3601,6125,2210,4055,7366,3996,5023,4310,4752,4552,6643,4299,4255]),(101403,[5057,3191,3815,3469,2680,2188,5829,1083,4935,4730,3474,5143,5197,3247,5479,4298,2034,2611,4778,2131,5918,4808,3492,3770,2741,5305]),(111917,[3074,5409,5501,4118,4690,2972,6267,5636,5742,5415,2493,4393,2848,2802,2711,6007,3590,6767,2036,3175,3618,4429,5697,3722,3420,5385]),(102094,[5185,3698,3177,4113,3615,1610,7375,3735,3267,2871,4250,6478,5201,2658,3899,3452,2978,3206,5568,2273,5834,3517,3281,4105,2144,4604]),(116160,[5271,5625,5692,3020,4901,3418,4325,4089,4382,3470,4468,2743,2056,4964,5894,3897,5018,5949,6085,5265,7042,3773,5406,3363,3341,2703])]
private def n6_1 : LNR := [(109388,[5263,4555,3042,4343,3547,4884,4695,3870,3611,5410,4784,4186,3895,4209,3355,4701,3815,3772,4187,4206,3949,4380,4473,4839,4010,3407]),(109737,[3062,5571,3517,5382,5515,3882,2686,2761,3338,2608,5682,3389,5312,5331,4426,6876,5438,5190,3450,1505,3933,3859,3685,4993,3894,4452]),(109310,[5889,3232,5068,1801,5357,5221,5370,4284,3201,2977,4733,1492,1971,4039,5924,4699,4841,5316,5092,4292,6608,4385,4389,2892,3119,3118]),(117540,[2052,4420,4425,5508,4691,5908,5324,4753,5387,4301,4397,2796,3628,5816,3320,4456,3477,3442,5415,6041,5396,4962,1848,5835,3141,6801]),(99727,[4692,3964,6245,4076,2091,3058,2818,5684,3071,5498,3826,2967,4138,5470,4189,2716,4953,3939,3090,3487,3382,1444,2449,4553,3673,4254]),(104922,[5770,4020,4507,6782,4180,5188,2375,4634,4206,2247,2752,2204,4473,2126,3288,2458,3482,3583,3846,3767,4769,5678,5284,4273,4353,4677]),(112509,[3876,4445,4788,5383,4227,5839,5269,5189,3141,3160,3525,6412,4046,7522,4982,3607,3206,3767,2520,4092,4469,5034,4302,1743,4941,3024]),(101018,[2206,4447,2466,2556,3201,5692,1944,3208,3529,4755,2962,5260,3441,2767,3970,4384,4378,4283,3546,5102,6026,2333,4174,2942,6026,5420]),(112593,[5199,3681,5350,3655,5713,4265,2865,4102,3561,5379,3733,5149,5132,3765,5469,5781,4215,2077,6268,5002,2197,4811,4885,2049,2934,5356]),(122080,[4901,4338,3501,3136,3909,5347,4627,4702,3395,4518,3856,5063,6546,4657,6545,2304,3737,7613,5731,4454,3199,4846,4608,5933,5112,5502]),(97740,[2266,5065,1981,1902,4411,4407,2424,3301,3211,4260,3059,5659,3231,2280,4076,3186,4095,3249,3215,5321,5558,2184,4473,4040,5563,5323]),(109052,[2726,5200,5506,3659,4461,2729,5494,5989,4936,5418,2027,4475,2547,2603,3126,5530,3533,5711,2658,3088,2734,6101,5369,4552,4341,4539]),(116688,[2173,4169,5309,5562,4259,5310,6110,4766,4831,2930,4749,4058,3700,4154,3883,5098,3712,2928,5475,6692,4483,3555,2808,7079,3211,5684])]
private def n6_2 : LNR := [(110282,[5481,4829,3424,4245,4217,4830,4533,3626,4492,4988,4261,4267,4160,4271,2772,4621,4333,3965,4066,4657,3876,3717,4383,4657,4514,3097]),(115630,[3705,4455,4539,4709,4000,5839,4746,5798,4137,3160,3663,6157,5011,8412,5394,3906,3003,3479,2396,4260,5231,4295,6130,2867,3739,2599]),(115525,[5560,4632,5476,3215,5091,4065,5290,4395,3560,2983,3815,1524,2892,3992,6004,4922,5946,5257,5643,5184,7085,4018,4797,3085,4514,2580]),(114855,[1955,4646,5894,4707,4533,5659,5500,4087,5154,3356,4277,3931,3868,4532,3184,4573,4017,2896,5037,6468,4509,5039,1811,6516,3298,5408]),(93678,[4579,3578,6424,3290,2297,3046,3659,4514,2833,5101,3977,2506,4367,4951,3690,2559,4296,3987,2790,3570,2318,1973,1999,3656,3625,4093]),(106012,[5680,3162,4304,6853,3977,4891,2807,3705,4627,2136,4406,3008,3500,3202,2998,1542,4019,3185,4212,3301,4505,4395,6698,4297,4401,6201]),(113507,[4180,4136,5252,3935,4285,3369,6414,4600,6091,5893,2096,4832,2195,3385,4486,5672,4236,5591,2282,2424,3478,5038,5044,4274,4263,6056]),(96113,[1973,4603,1382,1778,3277,5353,2725,3210,2982,3896,3160,5109,2669,3364,4037,3608,4679,4154,4027,4807,4971,2903,4239,3039,4546,5622]),(118225,[4500,4099,5160,4524,5635,4349,1959,5298,4062,6665,4403,5120,4961,4474,4733,5522,5412,2598,7028,4613,2863,4837,5108,2399,2861,5042]),(115696,[5085,4408,4524,3846,5664,3990,2533,5108,3682,6375,4838,4708,4362,4470,4783,5267,3236,2514,7169,4524,2135,4786,4995,2233,4197,6264]),(97423,[1224,4082,2002,1900,3008,5908,2671,2793,3360,5031,3591,4560,3386,2778,4618,3972,4853,3244,3326,4544,5386,3488,4446,2699,5682,4871]),(93734,[3740,3716,5862,2620,2109,2889,3219,5738,3334,4920,3748,1517,5884,4812,3567,2840,4114,3410,3197,3591,2780,2124,2653,4230,3863,3257])]
private def n6_3 : LNR := [(111546,[5457,4415,3978,3502,3659,4459,4139,4046,4991,5132,3716,4421,3444,4376,4093,4565,4235,3304,3643,3641,4430,4832,4399,5312,4627,4730]),(112370,[4449,4961,3354,5126,4846,3751,2242,4930,3333,2046,5158,4143,5739,4717,5422,7454,3107,5235,4518,1399,4487,2749,2878,5825,5540,4961]),(106593,[4610,2295,1610,5726,4215,994,3649,4476,4342,4208,3424,3969,3182,5432,4786,4407,5331,4767,3858,6779,3187,6310,2691,3325,5653,3367]),(107456,[4310,2519,1940,4399,4308,1922,2776,4953,7615,3193,4200,4085,4151,4643,4603,4181,5484,5324,3528,6466,3162,5300,3092,3567,5024,2711]),(104497,[3643,5622,4160,4121,7800,3188,2960,2342,3450,2183,5618,3953,4200,4845,3911,5542,4110,4353,2615,1451,3309,4517,2553,5160,4524,4367]),(115314,[3117,4484,4881,5189,4715,4931,5266,5072,3687,3680,3395,6550,4703,7956,5366,3444,3412,2706,2067,4588,5282,4091,6645,3354,4616,2117]),(113367,[5149,3850,5538,1358,6116,4116,5884,4102,4910,3161,4273,1411,3518,3888,5277,3982,4347,4682,6325,4301,6402,3551,5062,3332,6069,2763]),(111733,[2088,4403,3957,3620,5289,4130,6310,6459,3792,2815,4442,4880,4050,4374,2514,3027,5079,2136,5660,5483,5355,4209,2206,6879,2742,5834]),(124261,[4657,4640,4533,4079,4838,4652,5098,2495,3008,6032,5686,5397,6278,4377,5312,1259,5605,7688,4293,4522,3526,4845,5229,6515,4633,5064]),(106855,[4204,5049,3725,4951,2007,1544,6227,2227,5948,4529,5845,5421,6169,2762,4270,3665,2167,3324,6063,2696,5763,4957,3751,2547,2953,4091]),(122614,[4833,4016,4699,3570,4049,6100,4209,3312,3429,5097,4904,5885,6365,3536,6666,1916,4542,7951,4747,4494,3081,5175,4584,6426,4543,4485])]
private def n6_4 : LNR := [(107907,[4826,4899,2975,4478,4060,4843,4657,4322,4488,4364,3548,4339,3647,4119,3751,4004,4724,3866,4869,3769,3339,4012,3997,5108,4014,2889]),(113219,[3547,6606,4123,4969,5140,3102,2490,2898,4254,2612,6739,3918,5252,4686,4912,6700,5231,4039,2999,1844,3885,4230,3542,5753,5294,4454]),(106686,[4977,1733,3259,4760,4731,1373,3240,4237,5509,3236,4091,5964,3326,4477,3499,4194,5599,4976,3251,6530,3769,5485,2375,3415,5233,3447]),(108885,[5649,814,2250,3841,3884,1835,3036,3599,6772,3911,3389,5164,3559,5668,5483,4386,5469,4083,2932,5971,4204,5010,3453,4753,5056,4714]),(107193,[5443,3447,5218,6712,3894,4943,2672,3383,4973,2128,4068,2857,3563,3009,3542,1887,3055,2980,4074,3882,4028,4471,7195,5017,5148,5604]),(110689,[4183,4851,3678,4104,5278,5041,6144,6133,2978,3331,3628,5996,4908,6909,4742,3416,2172,2616,1860,4076,4780,4863,4567,2334,4686,3415]),(115725,[4723,4416,5921,1913,4446,3738,5263,4545,3745,3551,5149,2193,2634,4177,5576,4070,5798,4186,6120,4568,6802,4780,5352,4137,5535,2387]),(118483,[5858,4290,5067,3579,6848,4571,2922,4780,4310,6652,4504,5016,5388,3767,4155,5297,4831,2262,6429,4554,2982,4007,5054,2278,3492,5590]),(120244,[4455,4765,4899,3029,5364,5166,3619,3429,3608,5473,4569,5752,6471,4251,5938,1833,3964,7837,3740,4959,4473,4878,4658,6611,2776,3727]),(100409,[3393,3404,3720,5141,3033,1799,6175,2309,4873,4776,4897,5004,5806,2334,4844,3641,2207,3537,5405,2743,5757,4611,3326,2754,2163,2757])]
private def n6_5 : LNR := [(108855,[5310,4307,3370,4302,3567,5119,4362,3885,4068,4813,4571,4464,4090,4228,2951,5013,3648,4279,3924,4538,3913,3877,4381,4834,3997,3044]),(107539,[3561,5313,3786,4862,5863,3016,3116,2110,3526,2284,5480,3773,4772,5515,4542,6627,4375,4587,3901,1335,3632,3630,3747,5069,4443,4674]),(108111,[4078,1273,2321,4477,4676,1086,3682,4991,5424,3519,3750,4084,4897,4782,3787,4549,5126,4482,3956,6599,3647,5249,3703,4492,6119,3362]),(97055,[4279,3417,6377,3718,2040,3382,3235,5043,4059,4997,3949,1927,5643,4881,4045,3099,4075,4174,3384,3755,2762,1188,2128,3583,3949,3966]),(106003,[5817,4037,4278,7060,3674,5211,2812,4292,4017,2298,2891,2395,3365,2891,3635,2203,3980,3507,4262,3622,3915,5408,6008,4352,4609,5464]),(115620,[3912,5010,4803,5262,4369,5705,5152,5486,4559,3414,4095,6331,4753,7014,5539,3259,2836,2747,2041,3849,5003,4920,4350,2382,5802,3027]),(99939,[1869,4876,2582,2676,3815,5482,2399,2674,3810,4656,2374,5301,3502,2411,4050,3832,5088,3607,3670,4991,5956,2481,4040,3096,5955,4746]),(113704,[5620,3700,5238,3346,6938,4481,2553,4866,3951,5469,4306,5451,4502,3520,5148,5515,3641,2378,5738,5265,2017,3718,4953,2778,3160,5452]),(110117,[2570,4497,4342,3747,4778,3905,6058,6190,5510,5800,2817,3617,3103,2707,3797,5590,4284,5959,1935,2576,3422,5192,5545,3930,3393,4853])]
private def n6_6 : LNR := [(109950,[5289,4852,3436,4498,3419,4763,4146,3808,4194,5122,4359,4608,3513,4506,3194,4679,3942,4149,4341,4328,4016,3951,4451,5153,4168,3065]),(107935,[3352,5501,3866,4325,5528,3491,2753,2564,3411,1988,5849,3641,5212,5130,4273,6754,5083,4772,3764,1294,2979,4504,3878,5068,4818,4137]),(113017,[1765,4002,4770,3738,4508,5811,5144,5236,4772,3188,4435,3786,3509,5780,2333,4325,3953,3413,6010,5286,4604,5270,2138,6411,2915,5915]),(97482,[4153,3802,6115,3815,2007,3752,2633,5986,3529,5105,4908,2288,4797,4633,4008,2817,4159,4568,3039,3608,2631,1835,2045,3516,4071,3662]),(105324,[5232,3127,4639,6866,4450,5759,2347,3607,4867,2868,3459,2171,4140,3072,2721,1674,3854,3843,3834,3064,4376,6014,5763,4083,4490,5004]),(112588,[3205,2976,5422,4363,3938,4470,6412,6292,4875,5069,2557,4859,3107,2251,3776,6875,4310,5989,3065,2385,3331,4062,5499,3986,4803,4711]),(97187,[1141,4290,2824,2955,3307,5627,2547,2378,3748,3887,2138,5573,3327,3015,4527,3588,4833,3637,4908,4323,5067,1879,4583,3108,5550,4427]),(97924,[1985,4286,2542,2296,3193,5488,2512,2013,3217,4104,3247,4799,3215,2879,4376,4222,3760,4103,3655,5485,5368,2517,4455,2901,5629,5677])]
private def n6_7 : LNR := [(111815,[4971,4070,3931,4515,3779,4852,4031,4249,3955,5563,5191,4946,3835,3840,3076,4591,4100,4307,3904,3972,4614,4487,4057,5072,4592,3315]),(113750,[5634,3891,6389,1989,4982,3526,5489,4185,3016,3238,4941,2299,2377,3438,5471,4815,5672,4488,5216,4987,6902,4476,4982,3792,4777,2778]),(113555,[1947,3505,5910,4460,4687,5995,5717,3875,5523,2708,5134,4655,2936,4932,3131,4234,3751,3738,5584,6236,3905,4425,2058,5989,3047,5473]),(95742,[4154,2166,5946,3061,3607,4268,3635,5575,4429,5012,4035,2790,5223,4841,3618,2575,4575,4475,3502,2434,3366,394,2166,3587,3067,3241]),(101467,[3874,4110,3285,5158,2245,1654,6610,2808,4197,4210,5051,5660,5652,2027,5241,3416,2791,3343,5746,2994,5408,4507,3244,2659,1851,3726]),(116648,[2599,5237,4774,4074,4144,3172,6738,5477,6183,5478,3197,4092,3433,3392,2835,5621,4802,6955,3246,3063,3438,4121,6630,3645,4487,5815]),(120869,[5406,4793,4970,4465,5692,4951,2744,4933,4460,6385,4496,4508,5624,4029,4878,5972,4874,2202,6801,5124,2743,4708,5293,1860,3571,5387])]
private def n6_8 : LNR := [(107487,[4835,4590,3862,4330,3684,4766,4458,2888,4161,4926,3881,3938,4047,4261,3312,4766,3795,4193,4360,4715,3493,4687,4117,4500,4183,2739]),(109486,[3577,6123,3368,4471,5875,3760,3088,2937,3917,1849,5809,3675,4762,5026,5126,6379,5050,4451,3263,1863,2826,3630,3789,5616,4931,4325]),(107201,[4220,712,1727,4432,4611,1379,3824,4750,5923,3402,4434,4059,4460,5175,4445,4687,4830,4757,3535,6636,3995,4544,4348,3862,5018,3436]),(93014,[4323,3629,6256,3304,1961,3371,3019,4900,3464,4591,4596,3295,3612,5156,3888,2486,4202,4281,3047,3433,2018,1581,2140,3313,3167,3981]),(103612,[5272,3151,3887,6199,4508,5313,3355,3634,3944,2978,3660,1867,4093,2780,3182,1160,5119,3120,3915,3006,3946,5497,6332,4331,3894,5469]),(115582,[5806,5597,3919,3615,6578,4632,3304,5638,4511,5398,4552,5036,5983,3109,4173,4997,5497,1881,5258,5475,2472,3980,4582,2079,2340,5170])]
private def n6_9 : LNR := [(108288,[5155,4262,3628,3867,3405,4986,4379,3640,4333,4725,4281,4389,4454,4016,2949,4906,3971,3843,4335,4292,3758,4468,4285,4759,4509,2693]),(109706,[3737,5952,3862,4485,5832,3080,3992,2483,3341,1741,5214,3757,5391,5044,3862,6187,6021,4544,3960,1773,3018,4211,3239,4613,5578,4789]),(113591,[1541,3259,5274,4183,4381,5260,5399,4803,4199,3319,4865,3354,4381,4866,3034,4840,4249,2705,5216,6175,4867,5080,3042,7151,2569,5579]),(99317,[4120,4189,6659,3961,1108,3282,4118,4809,3340,4762,5146,2789,4746,4960,4418,2551,5047,3849,2833,4165,2003,1858,2788,3581,4218,4017]),(102411,[2161,4426,2923,3040,2708,5221,2864,3013,2268,4205,3299,5809,3742,2170,3688,4409,5471,4306,3856,5129,6162,2595,4497,2928,5745,5776])]
private def n6_10 : LNR := [(109015,[4837,4854,3486,4089,3287,5103,4766,3829,4963,4395,4490,4625,4249,3656,3454,4341,4886,4093,4308,4448,3423,4416,4064,4376,3795,2782]),(117972,[5363,5555,6593,3332,3808,3241,4780,3923,3970,3334,4623,2622,2314,4452,5410,4540,5195,5141,6442,5454,6675,4151,5719,3631,4897,2807]),(114548,[1590,4679,4975,4851,4778,5574,5615,4454,5315,3681,5966,3447,3503,4807,3090,4295,2426,3454,5099,6859,4544,4284,2059,5930,3150,6123]),(111614,[2907,5250,5662,4563,4194,3125,5935,5658,5237,6030,2877,4420,1936,2503,3236,5688,3541,6675,2435,2785,3008,5224,5253,3716,4122,5634])]
private def n6_11 : LNR := [(107250,[4923,4928,3217,4046,3667,5016,4626,3864,4326,4114,3733,3794,4379,4030,3788,4613,3730,4069,4339,4937,2924,4169,4491,4646,4019,2862]),(107855,[3928,6001,3498,4619,5420,3749,2575,3520,3025,1621,6158,3553,4902,4001,4714,6698,5301,5009,2782,2241,3636,5685,2772,3968,4226,4253]),(108578,[6652,3443,4587,5980,3495,4849,2930,3297,5541,2748,2059,2664,4157,3886,3892,2903,4344,2490,2966,3014,5385,6017,5886,5163,3924,6306])]
private def n6_12 : LNR := [(109110,[4859,3813,3678,4956,3433,4919,4559,3800,3461,4429,3973,4013,4499,3957,3446,5459,3865,4557,4234,5138,3937,4058,4608,4369,4084,3006]),(100052,[5024,3413,5459,3474,997,3441,2837,6449,3213,4575,4487,2339,5194,5287,4268,3638,3776,4489,3607,3361,3185,1757,2285,3976,4211,5310])]
private def n6_13 : LNR := [(107522,[4958,3686,3439,4119,4046,4472,4093,3908,3478,4751,4537,4557,3704,4823,2626,4707,3735,4406,4372,4199,4059,3955,4976,4957,3525,3434])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4206 459951336 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4206 459951336 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 9437184 4206 459951336 cN6 5 9 = true := by decide
private def leafMasks : List Nat := [1089023,1150719,1162745,1155059,1095167,1150967,1162236]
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
    if 11703 <= scb && scb <= 11906 then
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
          if detNat a b c d != 0 && oid < 7 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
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
private def lw_0 : List Nat := [4032,961,84770,81571,4036,21125,335526,8033,21123,28133,12036,4033,20963,12032,92450,1281,81251,339366,20965,24133,960,81570,84771,339363,2564,24035,339235]
private def lw_1 : List Nat := [4064,1760,1764,336934,324931]
private def lw_2 : List Nat := [8032,8036,21445,327846,81411,1121,88610,16033,21443,36133,1120]
private def lw_3 : List Nat := [81410,335523,88611,2724,28035,335235,8064,1920,328931,1924,332934]
private def lw_4 : List Nat := [83106,339238,82626,327238,12068,8068,24131]
private def lw_5 : List Nat := [36131]
private def lw_6 : List Nat := [24069,4097,964,338470,84707,2560,24067,1761,22245,325443,24037]
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [338467,326243,84738,82339,21763,84739,338563,327046,96195,4065,82338,3361,23845,92354]
private def lw_9 : List Nat := [336966,23843,83395]
private def lw_10 : List Nat := [16036,12033,21283,16032,331686,21285,81091,96290,1441,32133,82946,82786,331238]
private def lw_11 : List Nat := [335238,4068,16068,32131,28131]
private def lw_12 : List Nat := [1280,81250,92451,331683,331235,32035,2884,12064,2080,328934,2084]
private def lw_13 : List Nat := [332931]
private def lw_14 : List Nat := [330467,333923,92418]
private def lw_15 : List Nat := [32069,12097,32067,330470,1284,92387,2880,21925,2081,333123,32037]
private def lw_16 : List Nat := [334726,82019,22083,92419,330883,88515,12065,82018,23525,3681]
private def lw_17 : List Nat := [23523,83715,329286,96194]
private def lw_18 : List Nat := [1440,81090,327843,96291,327235,36035,3044,336931,16064]
private def lw_19 : List Nat := [2240,324934,2244]
private def lw_20 : List Nat := [28069,8097,1124,334470,88547,2720]
private def lw_21 : List Nat := [28067,334467,330083,21923,82179,334723,88579,330886,92355]
private def lw_22 : List Nat := [1921,22085,329283,28037,88578,8065,82178,84674,333126,83555,23683]
private def lw_23 : List Nat := [3521,23685]
private def lw_24 : List Nat := [326467,337763,36069,16097,36067,338566,22243,84675,81859,327043,96259]
private def lw_25 : List Nat := [96258]
private def lw_26 : List Nat := [326470,96227,1444,3040,21765,336963,2241,36037,16065,83875,23363,325446]
private def lw_27 : List Nat := [81858,88514,23365,3841]
private def lw_28 : List Nat := [2561,22725,22723,84706,333926,83107,4096,4100,92386,337766,2881,82787,22563,22565,12100,12096,3364,24099,337699]
private def lw_29 : List Nat := [23045,23043,82947,2721,326246,88546,8096,8100,3524,28099,333699,337702,83874,325702,83394,24101,3360,4129]
private def lw_30 : List Nat := []
private def lw_31 : List Nat := [82627,330086,96226,22883,22885,3041,16100,16096,333702,329702,83554,83714,329699,32099,3684,32101,3680,12129]
private def lw_32 : List Nat := []
private def lw_33 : List Nat := [325699,36099,3844,28101,3520,8129,36101,3840,16129]
private def lw_34 : List Nat := [4128,8128,12132,8132,4132,16132,12128,16128]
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 7)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2573 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 3072 3653 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2501 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 4096 5206 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 1536 2146 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 9562 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 3072 4206 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 7 => omega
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
    (hclo : 11703 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11906)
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
      11703 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11906 →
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
  have hφ_clo : 11703 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11906 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 7, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 1423 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 11703 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11906)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1423 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11703 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11906) = true := by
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
    (hscb_lo : 11703 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11906)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnopar5 hint5 hSsqLo hScbLo hScbHi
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
  have hscb_lo : 11703 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11906 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B2S4T3Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 :=
  Support14H2B2S4T3Proof.solution_aux
