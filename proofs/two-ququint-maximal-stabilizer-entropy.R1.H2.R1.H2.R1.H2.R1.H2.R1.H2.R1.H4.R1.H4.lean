import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
namespace Support14H2B2S4T4Proof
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
private def cP0 : List Nat := [3,4,5,6,7,8,9,10,11,12,13,15,16,20]
private def cSh0 : LNN := [[11,0,4,5,6,2,3,9,10,11,7,10,9,5],[0,11,3,4,5,6,2,8,9,10,11,11,10,6],[4,3,11,0,1,1,0,2,3,4,5,7,8,7],[5,4,0,11,0,1,1,6,2,3,4,11,7,8],[6,5,1,0,11,0,1,5,6,2,3,10,11,9],[2,6,1,1,0,11,0,4,5,6,2,9,10,10],[3,2,0,1,1,0,11,3,4,5,6,8,9,11],[9,8,2,6,5,4,3,11,0,1,1,2,3,7],[10,9,3,2,6,5,4,0,11,0,1,6,2,11],[11,10,4,3,2,6,5,1,0,11,0,5,6,10],[7,11,5,4,3,2,6,1,1,0,11,4,5,9],[10,11,7,11,10,9,8,2,6,5,4,11,0,2],[9,10,8,7,11,10,9,3,2,6,5,0,11,6],[5,6,7,8,9,10,11,7,11,10,9,2,6,11]]
private def cU0 : LU1 := [[(6,7,12,20000),(6,7,12,20000),(2,10,11,20000),(2,10,11,20000),(2,10,11,20000),(7,10,13,20000),(7,10,13,20000),(2,10,11,20000),(6,7,12,20000),(7,10,13,20000),(7,10,13,20000),(6,7,12,20000)],[(6,7,11,20000),(6,7,11,20000),(2,7,12,20000),(2,7,12,20000),(3,10,11,20000),(3,10,11,20000),(3,7,13,20000),(3,7,13,20000),(6,7,11,20000),(2,7,12,20000),(3,7,13,20000),(6,7,11,20000),(3,7,13,20000),(2,7,12,20000),(3,10,11,20000),(3,10,11,20000)],[(3,11,12,20000),(6,11,12,20000),(3,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(3,11,12,20000),(3,11,12,20000),(7,11,13,20000),(3,12,13,20000),(3,12,13,20000),(7,11,13,20000),(6,11,12,20000),(6,11,12,20000),(3,12,13,20000),(3,12,13,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000),(6,11,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(73299,[3413,2855,3140,2735,2379,2747,3263,2581,2722,3300,3116,2925,2626,2857,3198,2875,2837,2782,2952,3352,2367,2867,2075,1839,3039,2457]),(77747,[1929,3044,4313,3013,3096,2830,2190,3152,1210,2345,3182,3076,4025,3913,3076,4250,2958,2527,2757,4052,3594,3956,2242,3628,1406,1983]),(78419,[3802,3534,2711,1137,2279,1664,1768,3898,2390,3630,2980,3097,3512,2246,3216,3858,2778,4044,3933,1736,3846,3026,3463,2634,3643,3594]),(77179,[2340,4398,2100,2793,3137,3458,3646,1715,2435,4224,1869,2982,2826,2197,1793,2940,3914,3126,1357,3523,3947,3705,2828,2958,3389,3579]),(78172,[3763,1987,3133,3340,3664,2772,3434,4083,4669,1901,1781,2906,3655,2539,2960,3772,3927,1903,2343,2092,3201,4102,3290,1836,2893,2226]),(75713,[1910,1519,3331,2552,3059,2072,3000,1960,3306,2381,3804,2192,3583,2780,2733,2800,3772,2697,3329,4068,2583,1804,3796,2382,3109,5191]),(74071,[2675,2635,2472,2498,3675,3772,3342,3079,2814,2257,2214,4802,3299,1969,1869,3302,1965,4181,3350,3114,837,2792,2816,3203,1964,3175]),(75633,[3645,3453,1872,3898,4117,2476,2413,3599,1911,3281,4341,2603,2348,1963,2708,951,1832,2235,3176,3577,2619,4060,4446,2817,2734,2558]),(82318,[1524,3305,3497,2672,2363,4170,3786,4503,3193,3490,3646,3908,1478,3714,3949,2833,3032,1912,2953,2575,2551,2736,3158,3708,4030,3632]),(75013,[2505,3063,2713,2650,3992,2247,4236,2915,3047,2422,1864,2650,2050,3142,3011,1716,3350,3663,4793,3062,4319,1618,2632,3315,2511,1527]),(77237,[4551,2445,685,2914,2869,4345,2648,2582,2921,2393,3883,2439,2805,4846,2319,3885,3110,2554,3175,2604,3497,2278,2352,3261,2553,3323]),(82542,[1834,3763,3588,3250,1568,3347,4191,3885,3567,2927,4181,4350,1452,3143,3831,2932,2756,1659,3249,2332,3565,3308,2524,4042,3165,4133]),(73406,[3329,2935,1704,3943,3111,3930,2131,3965,2427,3515,3949,1475,2548,864,2776,1567,2299,1934,3635,3714,2570,3591,4024,3029,2018,2423]),(76398,[2072,5144,2233,4212,2920,3513,2941,1912,2381,4138,1356,3097,3831,2578,1663,2518,3660,2253,2045,3048,3670,2838,2359,2451,3827,3738])]
private def n0_1 : LNR := [(71249,[2899,2736,2751,2809,1901,2280,2738,2635,2854,3297,2932,3382,2690,2945,2875,2525,3174,2647,2997,3181,2214,2907,2781,2163,2668,2268]),(73867,[2656,3230,2518,2758,4022,3930,3500,2325,3265,2009,2864,4645,3153,1592,2528,3553,1690,4037,3070,2642,889,2480,2632,3134,2044,2701]),(83743,[4074,3647,3129,2091,2548,2206,1464,3541,2825,3940,3445,3834,3575,2446,3308,3904,3015,4569,4101,1680,4181,3338,3558,2354,3233,3737]),(72920,[1413,4115,1605,2633,3393,3540,2721,2135,2478,3812,1567,3005,2825,2191,2031,2586,3775,2581,1499,3371,3692,3715,2390,2537,3623,3687]),(77329,[3676,2726,3135,3545,3768,2179,3967,4236,3883,1976,1787,2124,3359,3287,2927,3771,3717,2089,2318,1705,2409,4107,3463,1349,3165,2661]),(73979,[1767,1341,3108,2806,3132,2055,3070,1899,2899,2682,3658,2206,3910,2527,3173,2812,3466,2185,3064,3397,2614,1487,3828,2752,2799,5342]),(73309,[4426,2929,4365,3299,3204,2649,1328,3289,2736,2470,2147,2692,916,2824,3550,2300,3479,3768,879,3279,2346,1580,2568,3648,3058,3580]),(77216,[3925,3408,3033,4094,3271,3057,3010,3384,1829,3598,4248,1704,2292,1406,1836,1983,2262,2153,3770,3297,2951,3765,4098,3350,2944,2548]),(81873,[1525,3099,3406,2875,1876,3921,3749,5118,3727,2731,3685,4112,1999,3397,3587,2538,2344,2341,2974,3274,3225,2806,2685,3184,3955,3740]),(73011,[2083,2683,2710,2832,3965,1962,3760,3194,3080,2577,2018,2394,2193,3206,2686,1730,3434,3785,4792,2676,4416,1687,2001,3283,2139,1725]),(71254,[1623,3382,2406,3078,3851,2753,3320,2951,2764,2687,1881,2086,2078,2793,3937,1856,3409,3444,4558,1840,4016,1328,3191,2858,1614,1550]),(84045,[2050,4172,3684,2423,2023,4060,4340,4991,4329,3591,4404,3536,2662,4048,2945,2502,2336,2543,2355,3241,2988,2040,2951,3025,3465,3341]),(77636,[4117,2743,3363,2911,3734,2127,3763,3844,4759,2101,1748,2920,3015,2827,2415,4153,3664,1463,2138,2149,2951,3777,3625,2243,2670,2416])]
private def n0_2 : LNR := [(72924,[3328,2818,3266,2944,2333,2598,3112,2460,2372,3214,2952,3311,2628,3221,2783,2642,2977,2678,3126,2970,2573,3232,2432,1800,2358,2796]),(76682,[2206,3494,3644,2730,2198,2836,2640,2984,1420,1427,3214,2278,4259,3519,3711,4056,3722,2686,2433,3925,2976,3672,2890,4113,2052,1597]),(75429,[2995,2601,3332,2820,2644,3258,2137,1412,4202,3534,1776,1998,3346,4037,3481,2003,1211,2803,3570,2313,2462,4269,2963,4101,3172,2989]),(73859,[2505,1831,3301,3092,1706,3301,2126,1831,4352,3486,1782,1786,3288,3820,3199,1935,1542,3954,2913,2519,2829,4246,3250,3683,2936,2646]),(80551,[1832,3215,3658,2917,3210,2818,2157,3165,1927,2695,4148,2761,4110,4006,3573,4180,3764,3387,2198,4118,2716,3969,2623,3915,2134,1355]),(76885,[2023,2145,3426,2331,3027,2448,3587,2435,3761,2740,4152,2137,4712,3312,2555,2102,3716,2796,2547,3632,2462,1311,3800,2338,2385,5005]),(71547,[2465,2806,2197,2352,2884,3406,3780,2962,2572,1767,2091,3943,2802,1666,2185,3861,2063,4301,3296,3026,408,2693,3101,3346,2452,3122]),(80234,[3649,3524,2679,1425,2811,1972,2370,3476,2369,3910,3595,3706,4360,2488,3657,3342,2650,4389,3166,1000,3912,2907,3376,2514,3625,3362]),(75868,[1812,4729,1640,3902,2525,3039,2857,1499,3021,3771,2089,3166,2740,1704,2465,2966,4077,2700,1807,3075,3943,3705,2205,3128,3196,4107]),(75247,[4777,2486,324,3306,2722,3984,2594,2424,2687,1405,3648,2715,2769,4787,2299,3605,2580,2307,3191,2920,3605,2042,2398,3287,2997,3388]),(73605,[4496,3310,4356,3334,3760,2574,1365,3172,2591,2696,2135,2819,1336,2816,3926,2019,3115,3737,852,3097,2546,1309,2400,3548,2912,3384]),(73835,[3790,1127,711,3457,2788,3608,3475,2616,2060,3412,3190,2627,2431,4408,2804,4549,2058,2667,2068,2810,3593,1636,2527,3179,3329,2915])]
private def n0_3 : LNR := [(72396,[3255,3136,2831,2588,2488,2831,3267,2238,2890,2933,3478,2739,2682,3021,3140,2742,2815,2961,2931,2841,2384,3059,2132,1792,2704,2518]),(80345,[2300,3709,3737,3221,2746,2222,2419,2786,2219,2620,3488,3199,4358,3570,4122,4339,3167,2519,2424,4673,3247,3299,2748,4003,1714,1496]),(73940,[2506,1953,3412,2910,2565,3215,2323,2019,3584,3966,1484,1324,3205,3932,3392,2394,1049,2994,3232,2455,2346,4308,2644,3934,3694,3100]),(75677,[2719,2078,3489,2789,2238,3208,2275,1514,3773,3758,1722,2083,2868,4339,3031,2281,1693,3386,3513,2452,2127,4325,3754,3945,3368,2949]),(75076,[3472,2461,2684,2966,3871,1861,3511,3830,4937,1620,1967,2726,2716,2567,2781,4051,3314,1741,2185,1719,3075,4215,3244,2154,2740,2668]),(77586,[2318,1106,3635,2141,3516,2932,3477,1647,3582,2624,4376,2247,3851,2161,2784,2884,3408,2879,2831,3756,3276,1807,3617,2782,3317,4632]),(75606,[2467,2732,2787,3367,3879,3741,3320,2917,2716,2453,2227,4744,3555,1864,1997,3616,2261,3834,3953,2566,817,2903,2074,3411,1931,3474]),(76652,[3547,3590,2925,2237,2025,2439,1264,3504,2407,3375,2555,2927,3768,1967,3861,4041,2567,3919,3994,1400,4002,2106,3685,1909,3351,3287]),(73046,[1662,3079,2451,3169,3954,1611,3582,3343,3701,3122,2305,1731,1929,3345,2554,2214,3262,4481,4261,2754,4195,1267,2125,3256,2051,1642]),(74995,[4389,1528,258,3228,2500,3930,2992,2832,2266,2652,2970,3342,2506,4971,2683,4021,2424,2339,2508,3027,3779,1815,2939,3345,2586,3165]),(73952,[4499,3298,4369,3312,3941,2568,1610,3159,2272,2511,2383,2952,1267,2992,3837,1747,3309,3536,987,2894,2106,1769,2389,3556,2844,3845])]
private def n0_4 : LNR := [(70078,[3154,2649,3080,2599,2063,2662,2896,2591,2550,3128,2882,3248,2902,2879,2750,2342,2898,2386,2857,2946,2395,2663,2384,2001,2914,2259]),(78407,[2007,3618,3843,2596,3081,2948,2371,3105,1846,2346,3692,2289,4377,3886,3294,4179,3299,3015,2597,4208,3047,3494,2322,3525,1971,1451]),(75296,[3014,2758,3759,2691,2530,3234,3087,1365,3900,3641,2008,1697,3484,4094,2832,1985,1043,3256,3049,1886,2809,4221,2974,3991,2985,3003]),(77296,[2171,4915,1926,3399,3656,2896,3426,1564,2712,4327,1861,3019,2630,2498,2220,3420,3511,2452,1671,3744,3503,3495,2358,2287,3913,3722]),(79508,[3751,2384,3194,3659,3393,2563,3871,4158,4484,2319,1752,2331,3472,2597,3230,3845,4262,2103,2647,2362,2695,4103,3200,1756,2781,2596]),(74349,[1876,1534,3663,2898,3516,2387,2902,1586,3186,2286,3982,2246,3849,2747,2597,3027,2996,2576,2875,3333,2843,1558,3830,2085,3191,4780]),(74439,[2458,2812,2568,3093,3724,3869,2717,2970,3291,2408,2539,4612,3128,1809,2162,3478,2174,4409,3242,2561,755,2699,2796,3391,1777,2997]),(84072,[2034,3568,3741,2520,1709,4542,3814,4482,4156,2415,3707,4006,1999,3003,4049,2483,2812,2201,3307,3703,3359,2836,2450,3507,3971,3698]),(74488,[2078,2740,2512,2927,4064,2030,4218,2883,2798,2696,1729,2632,1938,3151,3065,2091,3087,4048,4720,3181,4114,1536,3203,2966,2739,1342]),(74678,[3541,2782,2397,4008,3085,2954,2968,3554,2116,3298,4387,1507,1856,1127,2008,2311,1942,2303,3423,3778,3025,4025,3768,3253,2745,2517])]
private def n0_5 : LNR := [(70487,[3277,2488,3166,2359,2132,2886,3117,2424,2507,3220,3006,3199,2850,2674,2656,2530,2964,2264,2886,2846,2574,2788,2330,2222,2806,2316]),(76076,[1944,3497,3570,2165,2878,2162,2127,3265,2259,1699,3535,2922,4349,3449,3447,3837,2783,2682,1900,4431,3326,3714,2653,4019,2098,1365]),(82822,[4297,3520,2442,1425,2282,2464,2146,3804,2300,3845,2444,3346,4185,2160,4451,3643,3035,3876,4256,2522,3820,2790,3494,2702,3999,3574]),(75087,[1866,4466,1971,2950,3336,3869,2353,1559,2698,3496,1691,3350,2615,2224,2069,2844,4023,2661,1866,3390,4034,3655,2716,2352,3445,3588]),(77698,[3816,2615,3189,3232,3378,2307,3873,4154,4433,1964,1909,2266,3257,2752,2297,3894,4056,1952,2284,2100,2572,4025,3542,2125,3260,2446]),(74923,[1930,1956,3457,2613,3229,2108,3162,1888,3592,2732,3925,2136,3965,2922,2355,2855,3070,2588,2822,3715,2626,1342,4063,2395,2736,4741]),(74404,[3161,2523,2351,4114,3754,3129,2470,4332,1590,3450,4039,1855,2504,1571,2291,1591,1677,2269,3506,3371,3231,4211,3506,2617,2213,3078]),(83826,[2028,4066,4507,2925,2001,4461,3764,4013,3900,3001,4137,3915,1741,3665,3071,3021,2211,2454,2968,2788,3268,2482,3912,2879,3707,2941]),(80372,[1535,3691,3648,2443,2320,4065,3087,4544,3985,3169,3790,4140,1338,3509,3767,3011,2262,1738,2867,2849,2946,2692,2994,2963,3526,3493])]
private def n0_6 : LNR := [(70366,[2889,2755,2611,2799,2567,2450,2875,2393,2731,3073,3145,3028,2675,2753,3415,2737,2710,2456,2946,2761,2310,3031,1969,1927,2924,2436]),(72575,[2349,3167,2279,3021,3323,4793,2824,3105,2816,1920,2326,3626,3567,1190,2669,3326,2575,3972,3582,2477,795,2457,2909,3136,1433,2938]),(79755,[3608,3577,3152,2177,2756,2310,1186,3646,2315,3364,2830,3631,3977,2839,3307,3608,2538,3906,4114,1796,3715,2409,3881,1790,4094,3229]),(72579,[1408,4340,1566,2752,3244,3254,2715,2137,2292,3586,1634,2696,2553,2298,1607,3053,3484,2913,1509,3369,3839,3549,2545,2513,3984,3739]),(76546,[3587,2199,2952,3886,2724,2062,4413,4049,3772,1349,1777,2428,3230,2760,2767,3775,3678,2695,1958,2012,2921,4121,3606,1958,3182,2685]),(73503,[4524,2939,4551,3313,3435,2748,2008,3071,2096,2518,2194,2880,1241,2932,3868,1945,3149,3884,686,2785,2582,1830,2456,3377,2940,3551]),(77261,[4068,3459,1841,3727,3629,2430,2520,3689,2134,2547,4413,2467,2911,2033,2692,700,2525,1753,3697,3516,2712,4113,4062,3770,2880,2973]),(73126,[2239,3036,2462,2623,3303,1638,3708,3590,3462,3232,1673,1702,1752,2940,2996,2098,3473,4184,4688,3711,3829,1410,2407,3183,1883,1904])]
private def n0_7 : LNR := [(70289,[2982,2890,2832,2585,2236,2637,3475,2324,2282,2540,3343,2412,2587,2672,3093,2697,2594,3008,2693,2116,2833,3019,2250,2483,2853,2853]),(80515,[2202,3424,3708,2865,3179,2714,2715,2155,1909,2573,3998,2953,3739,3446,4096,4758,3223,3235,2069,4011,3423,3748,3568,3923,1894,987]),(76580,[2684,1949,3986,2972,2796,3618,1824,1349,4349,3817,2127,1899,3282,3101,3156,2241,1877,3000,3625,2185,2763,4357,2724,4509,3910,2480]),(75358,[2950,2587,3744,3544,1972,3226,2710,1732,3676,3467,1136,2117,3839,4164,2594,2166,902,2822,3519,2937,2570,3562,2977,3861,3962,2622]),(75554,[1624,0,2806,3413,3538,2097,3560,2016,2949,3774,3940,2849,3914,2912,3260,3460,3009,2636,2370,3292,2769,1254,3748,2454,3394,4516]),(76123,[2930,2922,2869,2852,3604,3801,3991,2849,2187,2483,2133,5073,3266,1671,2361,3371,2422,3658,3426,2464,538,2849,2771,4147,1863,3622]),(78002,[4582,2123,989,3567,3114,4479,1848,2685,2619,2403,3925,3034,2379,4968,2007,3807,3143,2709,3594,2560,4066,2235,2143,3225,2592,3206])]
private def n0_8 : LNR := [(71099,[2990,2454,2901,2779,2281,2808,2920,2407,2708,3331,3314,3361,2895,2805,2968,2429,3024,2595,2768,2722,2397,2886,2285,2026,2906,2139]),(78660,[2004,3689,4102,2707,3112,2669,2026,2877,1804,1973,3623,2788,4071,3870,3276,4068,3619,2557,2765,4181,2873,3545,2665,3927,2527,1342]),(74753,[2873,2369,3680,2763,2475,3153,2524,1477,3620,3324,1531,2011,3254,4156,3120,2107,1132,3038,3368,2391,2588,4426,3043,3824,3312,3194]),(80515,[4232,2312,3407,2839,3784,2538,3880,4070,4860,2331,2236,2399,3288,2612,2256,3757,4597,2430,2396,1746,2609,4454,2943,2556,3395,2588]),(76318,[1864,1390,4004,3330,3420,2515,2918,1537,3172,2454,3900,2461,3637,2608,2758,3099,3745,2542,3744,3558,2914,1608,3350,2293,2323,5174]),(74639,[1924,3253,2441,2834,4390,1669,3842,2957,3614,2934,2565,2584,2296,3378,2789,1659,3096,3834,4392,2734,4015,1611,2636,3071,2815,1306])]
private def n0_9 : LNR := [(68995,[3026,2406,2927,2298,2099,2823,2697,2688,2602,3129,3013,2941,2572,2682,2705,2518,3032,2556,2856,2852,2386,2690,2327,2080,2868,2222]),(76777,[1799,3567,3693,2246,2912,2826,2396,3093,1454,1684,3855,2258,4132,3777,3289,3886,3417,3191,2375,3818,2909,3845,2856,3732,2383,1384]),(76245,[1934,4603,1833,3664,2867,3646,2854,1700,2384,3403,1589,3543,3429,2815,1964,2072,4001,2833,2015,3436,3941,3479,2860,2174,3703,3503]),(74518,[3275,2601,2924,3259,3284,1979,3378,4132,4362,1820,1899,1698,2561,2726,2888,4549,3764,1922,2368,1628,2390,4113,3267,1991,3094,2646]),(80699,[1639,3679,3550,2820,1241,4373,3784,4488,3653,2518,3458,3600,1817,3427,4041,2707,2509,2087,3317,2832,3174,2612,2972,3237,3414,3750])]
private def n0_10 : LNR := [(69916,[3012,2534,2881,2527,2320,2529,3019,2424,2695,3083,3393,3292,2932,2638,2810,2448,2900,2398,2631,2338,2513,2819,2145,2407,2984,2244]),(80427,[4191,3354,3374,1390,2351,1958,1646,3585,2305,3615,2725,3891,3924,1957,3204,3693,2776,4212,3776,2009,4496,2697,3708,2566,3424,3600]),(74494,[1341,4389,1477,3480,3036,3116,2109,1510,3139,3318,2389,3494,2465,2539,1959,2476,4082,3327,1654,2924,3884,3804,3012,2548,3584,3438]),(75948,[3778,3124,1963,3877,3633,2760,3074,3953,1648,2922,3959,2308,2891,1632,2652,1389,1575,2118,3506,3708,2899,3893,4239,2788,2994,2665])]
private def n0_11 : LNR := [(72360,[3183,2976,3006,2726,2434,3008,2604,2441,3042,3596,3091,2875,2590,2221,2512,3232,3094,2180,2936,3126,2542,2339,2660,3007,2878,2061]),(77991,[1916,2811,3575,2180,2721,3087,2168,3428,1664,2313,3485,2444,4506,4184,3679,3542,4017,3354,2205,4320,2622,3840,2879,3579,2236,1236]),(75492,[1669,1855,3561,2681,3408,2095,2751,1783,3124,3111,3770,2286,3328,3496,2212,3101,3778,2729,3151,3234,1659,1835,4868,2234,2921,4852])]
private def n0_12 : LNR := [(70140,[2751,2369,3101,2565,2504,2679,2647,2838,2552,2914,3049,3063,2899,2468,2189,2723,2778,2295,2886,2598,2811,2570,2076,2855,3664,2296]),(76418,[3661,2466,2943,2970,3200,2336,4260,3848,4394,1475,2265,2235,3214,2387,3078,3778,4128,1769,1981,1550,3364,4364,2720,2696,2580,2756])]
private def n0_13 : LNR := [(70910,[2944,2230,2866,2553,2038,2787,2621,2821,2840,2982,3041,3600,3111,2517,2532,2241,3361,2570,2629,2985,2755,2615,2649,2661,2776,2185])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2900 218660000 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2900 218660000 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2900 218660000 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,5,6,7,8,9,10,11,12,15,20]
private def cSh1 : LNN := [[11,0,1,1,2,3,4,5,6,7,8,9,7,2],[0,11,0,1,6,2,3,4,5,11,7,8,8,3],[1,0,11,0,5,6,2,3,4,10,11,7,9,4],[1,1,0,11,4,5,6,2,3,9,10,11,10,5],[2,6,5,4,11,0,1,1,0,2,3,4,7,7],[3,2,6,5,0,11,0,1,1,6,2,3,11,8],[4,3,2,6,1,0,11,0,1,5,6,2,10,9],[5,4,3,2,1,1,0,11,0,4,5,6,9,10],[6,5,4,3,0,1,1,0,11,3,4,5,8,11],[7,11,10,9,2,6,5,4,3,11,0,1,2,7],[8,7,11,10,3,2,6,5,4,0,11,0,6,11],[9,8,7,11,4,3,2,6,5,1,0,11,5,10],[7,8,9,10,7,11,10,9,8,2,6,5,11,2],[2,3,4,5,7,8,9,10,11,7,11,10,2,11]]
private def cU1 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(8,10,12,20000),(8,10,12,20000),(2,9,11,20000),(2,9,11,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(1,10,11,20000),(1,10,11,20000),(8,10,12,20000),(1,10,12,20000),(1,10,12,20000),(8,10,12,20000),(3,9,11,20000),(3,9,11,20000),(2,11,12,20000),(2,11,12,20000)],[(3,9,11,20000),(3,9,11,20000),(4,10,13,20000),(5,11,13,20000),(8,9,13,20000),(4,10,13,20000),(8,9,13,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,13,20000),(4,10,12,20000),(9,10,13,20000),(9,10,13,20000),(4,10,12,20000),(4,10,13,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(5,11,13,20000),(3,9,11,20000),(3,9,11,20000),(8,9,13,20000),(9,10,13,20000),(9,10,13,20000),(8,9,13,20000)],[(3,9,10,20000),(3,9,10,20000),(4,11,13,20000),(7,9,13,20000),(8,10,13,20000),(4,11,13,20000),(8,10,13,20000),(7,9,13,20000),(4,11,12,20000),(4,11,12,20000),(5,10,12,20000),(5,10,12,20000),(4,11,13,20000),(4,11,12,20000),(9,11,13,20000),(9,11,13,20000),(4,11,12,20000),(4,11,13,20000),(7,12,12,20000),(7,12,12,20000),(3,9,10,20000),(3,9,10,20000),(7,9,13,20000),(9,11,13,20000),(9,11,13,20000),(7,9,13,20000),(8,10,13,20000),(5,10,12,20000),(5,10,12,20000),(8,10,13,20000)],[(6,10,12,20000),(6,10,12,20000),(6,10,12,20000),(10,11,13,20000),(10,11,13,20000),(6,10,12,20000),(10,11,13,20000),(10,11,13,20000)],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(24843,[1108,831,818,837,901,1143,862,1042,1184,770,845,1085,910,873,862,749,989,927,1016,1258,795,1024,940,1217,822,1035]),(25478,[1035,1166,1492,994,663,310,955,571,1277,551,766,679,725,1219,1128,1367,506,970,847,1407,1354,1090,1022,1238,1284,862]),(22974,[1358,1545,881,1155,549,797,1209,554,819,892,1060,1017,1042,1146,967,789,1023,142,966,618,782,849,311,936,428,1139]),(24685,[1377,1621,747,911,876,776,1408,411,892,1117,933,999,1136,1260,958,762,1184,520,1091,578,922,807,379,1098,630,1292]),(23497,[814,883,749,624,1190,871,629,511,405,846,1668,951,1335,618,1010,900,456,1325,581,1009,1056,1115,840,963,738,1410]),(24896,[820,1196,1189,910,720,720,672,1092,270,1086,1185,977,448,820,1099,601,1515,713,1000,1009,542,1294,1333,986,1574,1125]),(24800,[585,528,1592,1052,978,1313,1376,960,782,474,1356,601,905,1063,526,920,1394,965,933,700,1292,786,1109,1071,504,1035]),(21937,[482,608,515,628,381,1222,449,779,930,815,583,585,1238,1198,1275,652,957,785,1317,585,1362,1122,802,673,1116,878]),(27966,[1170,834,1205,1549,1325,889,626,1256,1012,797,808,1131,1647,740,1661,1348,1455,1196,984,735,954,825,744,1012,1157,906]),(22658,[696,920,947,424,1176,690,1090,1563,506,1034,874,939,855,493,883,1243,925,572,1133,1215,1200,989,394,962,674,261]),(24628,[749,688,1033,700,629,640,1276,1299,1602,1315,1167,1323,760,560,958,1162,546,925,1163,522,660,508,871,608,1286,1678]),(23091,[752,1392,1020,573,970,705,1127,692,1015,740,353,1401,1189,754,675,676,1260,1394,564,949,884,1032,1435,221,689,629]),(22362,[1032,806,630,567,1642,517,1262,1705,389,879,537,708,725,635,578,1252,761,620,1258,1040,993,794,794,957,866,415]),(22023,[869,1074,557,833,1134,931,770,602,414,473,1423,637,1295,468,939,908,259,1340,477,1055,649,887,775,998,1043,1213])]
private def n1_1 : LNR := [(24306,[1239,753,882,948,748,1120,924,1053,965,663,800,1089,800,800,916,636,1022,927,995,1098,958,970,884,962,1077,1077]),(24281,[1171,940,1546,1058,471,252,745,525,1090,679,988,789,590,944,987,1421,504,910,1031,1271,1343,1246,1146,965,848,821]),(24770,[1190,1475,643,1185,674,768,1477,485,789,1050,885,1206,1137,1305,1125,995,1303,483,1075,709,839,939,237,1016,610,1170]),(27226,[1061,985,1117,1564,1654,680,489,1204,1249,756,913,910,1603,699,1470,981,1382,1228,1072,820,965,920,746,898,1088,772]),(23429,[1053,735,554,497,1169,958,776,623,335,771,1668,979,1166,445,1123,1047,564,1364,504,767,1057,1012,1075,952,844,1391]),(24558,[394,1251,1266,1015,946,747,432,1127,374,1305,965,1114,483,867,921,780,1462,643,648,1022,608,1353,1243,1118,1152,1322]),(24342,[368,484,1440,1203,866,1296,1470,839,923,594,1386,503,936,1008,429,882,1473,1153,1063,859,992,872,926,977,420,980]),(20780,[341,559,566,611,312,1043,180,861,894,763,897,851,1078,1184,1429,833,916,611,1331,464,1251,736,938,756,936,439]),(24189,[934,1184,412,1369,912,743,866,1343,1105,1416,1300,663,424,1219,727,454,788,1457,657,1094,1302,484,800,1082,906,548]),(23214,[1038,1174,976,210,1461,824,1247,1725,404,966,501,716,918,434,670,1001,581,659,1261,713,1343,1334,766,1011,803,478]),(24443,[542,513,931,842,744,387,1514,1319,1628,1380,1063,1272,894,565,1001,1160,672,864,1154,726,431,732,849,535,1246,1479]),(25058,[858,967,743,784,1065,1045,1113,1201,1734,1248,849,831,625,762,971,1307,439,844,1305,487,560,340,1161,938,1188,1693]),(24676,[896,1398,1010,955,944,877,633,1135,323,1250,872,469,424,1085,988,915,1425,732,874,925,355,1219,1558,849,1412,1153])]
private def n1_2 : LNR := [(24374,[1056,753,832,962,835,1116,909,1059,1023,753,932,1155,644,685,1039,714,1063,964,1153,1062,943,984,970,938,780,1050]),(24788,[1122,1094,1542,855,573,542,821,492,1299,551,870,729,412,1029,1149,1402,577,957,833,1232,1420,1292,974,1065,1116,840]),(20703,[591,526,395,581,382,801,450,901,878,737,755,675,1251,1194,1159,693,1076,458,964,631,1304,465,1264,808,1107,657]),(26739,[1156,845,1216,1544,1410,881,501,1227,1036,896,722,847,1575,703,1593,1229,1338,1260,976,743,824,779,842,918,977,701]),(22926,[954,839,459,508,1344,948,800,573,583,664,1595,911,1011,659,1182,1057,502,1387,407,727,833,1008,946,803,881,1345]),(25152,[378,1369,1313,875,1131,1086,480,1150,429,1238,783,1139,393,1127,1023,946,1335,639,674,912,582,1166,1238,1044,1378,1324]),(25413,[214,748,1307,1154,1242,1192,1396,871,1263,534,1563,486,1107,1132,385,726,1294,970,1066,784,1076,914,1080,1229,723,957]),(24759,[1052,606,750,1371,1322,1295,1312,195,689,1330,864,1349,929,776,751,939,869,585,852,1135,1128,699,1300,829,1434,398]),(24394,[1055,1007,648,1292,496,777,971,1474,748,1643,1115,829,543,1233,701,604,953,1862,365,984,1276,760,681,1142,792,443]),(23212,[855,1024,767,220,1570,675,1247,1640,455,826,803,940,910,676,719,1125,664,604,1324,1117,1099,1033,408,1226,952,333]),(23973,[1233,1469,966,349,1040,945,1194,653,1133,569,245,1207,1221,1140,591,713,1115,1584,867,936,588,758,1299,543,889,726]),(24061,[541,457,1562,1118,1041,1453,1287,911,990,434,1337,424,889,1385,318,1012,1180,981,1012,673,886,898,751,825,698,998])]
private def n1_3 : LNR := [(24637,[1087,880,845,1016,847,1108,801,1038,990,751,830,1177,873,785,735,783,905,934,1164,1222,933,1001,976,1020,770,1166]),(24956,[403,603,1410,1219,950,1136,1431,913,912,400,1569,727,955,1053,438,1010,1362,1012,1072,595,1126,1025,1094,929,696,916]),(21030,[587,400,489,630,352,821,370,784,1020,709,821,740,1181,1124,1136,478,1094,661,1149,573,1376,812,892,942,1189,700]),(27453,[1268,925,1395,1400,1459,784,382,1273,1165,935,849,1012,1591,641,1372,1110,1321,1135,903,626,1193,899,886,1080,986,863]),(22992,[907,754,846,575,965,1000,730,607,316,876,1550,828,1393,637,1208,924,384,1381,506,1008,733,1223,768,911,683,1279]),(25123,[559,1239,1246,988,714,852,637,1040,329,1384,891,1005,567,871,1067,733,1562,709,728,895,550,1292,1401,1297,1337,1230]),(21796,[715,1143,1050,510,813,678,1072,681,1282,805,496,1396,1003,573,716,633,1353,1474,431,903,569,823,981,435,771,490]),(23389,[1289,506,891,1477,1176,1571,1066,174,735,1268,818,1264,715,585,765,950,599,599,690,831,1076,634,1090,724,1514,382]),(25282,[773,1235,419,1449,913,732,872,1404,1043,1561,1397,773,452,1258,954,591,888,1456,800,1210,1426,847,939,775,582,533]),(25225,[1223,324,984,1075,1543,1296,1027,460,1094,1485,1079,1250,924,1255,749,808,760,452,872,1296,779,622,1122,946,1385,415]),(21146,[477,573,330,838,513,844,425,822,925,695,421,602,1377,1467,958,650,778,686,1147,644,1161,1047,978,911,1155,722])]
private def n1_4 : LNR := [(23431,[1093,744,791,1044,888,1098,712,1085,1083,723,823,1059,769,799,729,903,942,816,874,1159,795,990,939,921,669,983]),(23868,[1007,991,1372,922,912,360,950,524,1270,651,676,560,340,869,1231,1288,607,956,643,1217,1384,1066,1119,1037,1040,876]),(22835,[1401,1386,899,1138,888,747,1336,651,750,1092,859,991,855,1092,1119,752,1046,300,800,391,894,744,523,730,300,1151]),(23471,[1545,1301,823,975,834,762,1237,529,847,1117,1042,1006,819,1168,1081,826,1225,335,879,383,976,966,441,821,375,1158]),(24366,[812,908,1062,904,1018,269,1008,540,1264,605,641,780,303,1128,1227,1460,732,1036,759,1184,1404,1196,1089,1133,952,952]),(22056,[862,724,696,510,1255,978,739,576,288,843,1302,733,1258,803,1016,1011,400,1384,394,1123,660,709,674,925,828,1365]),(24271,[667,1502,1151,837,1087,931,404,1080,424,1290,960,664,382,800,873,833,1350,669,1053,1082,339,941,1333,867,1447,1305]),(25216,[654,567,1624,942,1240,1399,1473,1077,946,513,1339,413,841,1374,525,946,1203,1154,1065,744,918,764,1173,718,671,933]),(23754,[1024,1063,812,358,1196,1006,1371,1464,603,948,495,521,1046,595,793,1002,661,694,1323,921,962,1354,609,1601,936,396]),(24161,[866,1146,952,351,1245,1058,1326,1606,599,993,666,728,965,462,898,1036,744,679,1247,1101,1317,1255,490,1103,878,450])]
private def n1_5 : LNR := [(23928,[1021,765,765,1114,924,1163,810,1114,1026,748,762,1093,730,810,872,836,914,806,873,1103,893,1062,1026,947,662,1089]),(23985,[873,951,1379,965,733,398,917,374,1465,818,712,670,340,920,1282,1399,594,1039,834,1184,1176,1180,1021,1085,846,830]),(23883,[1367,1466,800,997,915,634,1174,630,948,990,1119,1111,965,1304,967,816,1206,209,871,648,1057,881,261,810,501,1236]),(23535,[1218,1389,759,940,985,697,1306,617,817,1139,1017,959,912,1140,1282,754,1362,342,821,844,969,523,384,750,329,1280]),(26077,[1360,681,1384,1442,1559,757,526,1259,965,1066,590,634,1484,843,1305,878,1185,1261,956,737,888,908,733,741,1018,917]),(22147,[851,671,693,602,1323,925,750,511,250,864,1396,890,1035,905,1234,910,168,1472,744,670,412,1094,965,1049,519,1244]),(25127,[738,1318,865,927,930,970,624,986,463,1217,969,728,326,1007,915,1160,1673,893,1003,903,409,1342,1230,730,1555,1246]),(26817,[1170,1214,544,1409,478,1039,1087,1392,914,1526,1109,770,769,1624,818,924,781,1662,716,966,1275,915,911,1220,881,703]),(25387,[648,728,1019,969,503,695,1529,1363,1394,1401,881,1077,1172,639,967,1158,482,799,1154,655,648,768,1037,805,1233,1663])]
private def n1_6 : LNR := [(24236,[1187,848,759,1005,931,1169,829,1111,1142,726,842,1081,745,845,846,818,882,851,926,1065,787,1036,1157,974,732,942]),(24721,[989,972,1368,890,826,377,990,475,1278,733,661,726,337,993,1330,1415,606,1020,874,1209,1409,1184,1124,1199,886,850]),(22082,[1362,1359,952,963,941,737,1187,675,1035,986,988,922,748,1081,1047,646,1120,180,578,464,814,814,145,811,491,1036]),(19856,[501,469,536,735,564,871,417,765,844,788,446,533,1137,1284,1079,658,810,570,1183,428,1086,730,1149,668,873,732]),(27406,[1420,385,1142,1060,1773,751,514,1031,1318,1386,752,890,1505,1067,1235,1179,1506,1131,947,890,901,859,783,1096,951,934]),(21779,[924,681,542,740,1292,795,685,594,353,527,1342,976,1020,986,1117,1009,315,1459,335,884,482,820,763,997,890,1251]),(24480,[1100,608,1122,1429,870,1431,1263,400,727,1137,976,1052,1239,1010,837,786,551,536,850,1371,665,923,846,695,1737,319]),(24437,[981,1364,1327,280,448,1072,1082,732,1054,829,667,1341,1384,946,827,837,1250,1472,850,1101,721,948,1053,276,914,681])]
private def n1_7 : LNR := [(24615,[1168,777,811,914,803,1113,764,1139,1123,815,914,1105,931,848,808,970,992,757,853,1189,896,1100,1119,971,732,1003]),(24443,[1002,926,1275,1026,882,254,1106,475,1262,595,640,578,407,950,1249,1261,699,996,776,1366,1487,1125,1190,867,1040,1009]),(24175,[590,578,1443,1139,1030,1295,1314,933,977,452,1253,419,902,1283,265,1213,1256,1014,921,616,915,817,922,1010,630,988]),(20211,[388,487,355,778,640,995,401,840,996,603,369,559,1144,1207,1037,474,946,595,924,651,1329,706,618,897,1204,1068]),(25765,[1308,813,1319,1524,1594,664,196,933,1078,1101,673,749,1418,629,1036,1126,1234,1198,1252,734,880,730,829,957,851,939]),(24297,[1012,1508,902,473,796,856,1225,519,1092,538,375,1578,1248,1008,606,606,1183,1640,1023,904,613,735,1233,957,1024,643]),(25086,[1000,718,709,1283,1180,1499,1229,202,962,1278,1040,1211,945,840,676,902,791,680,942,1214,939,1018,862,804,1711,451])]
private def n1_8 : LNR := [(23812,[972,893,727,1077,808,1222,757,988,1107,894,838,916,843,663,805,1072,976,870,836,1128,849,1031,1003,896,620,1021]),(24444,[706,1324,933,920,966,923,657,1041,358,1187,966,575,457,1175,903,1030,1489,786,925,1025,182,1196,1213,877,1516,1114]),(23309,[498,452,1453,1129,968,1040,1272,959,718,292,1435,617,892,1135,170,1108,1386,977,1201,816,916,572,797,894,696,916]),(21055,[461,769,552,521,715,1197,257,776,1248,791,556,529,989,1268,1065,697,788,730,1319,409,1112,539,880,863,1172,852]),(24669,[788,672,1089,941,422,518,1518,1277,1457,1381,883,1165,1059,605,868,1086,396,984,1238,487,487,858,983,849,1119,1539]),(26135,[1332,1263,657,1250,484,1007,863,1433,911,1490,1194,811,682,1457,624,764,764,1724,698,828,1473,713,854,1115,997,747])]
private def n1_9 : LNR := [(24790,[1034,819,783,997,859,1272,954,1218,1057,860,781,1041,956,950,970,865,845,840,848,1194,750,1079,1075,986,727,1030]),(25252,[1111,988,1519,723,741,586,1177,529,1202,690,714,545,410,1209,1533,1100,464,1097,1019,1414,1060,1252,1141,1126,1111,791]),(24353,[1326,1571,950,1145,805,993,1397,624,891,896,1046,996,1066,1296,1111,664,973,380,950,600,824,1062,158,740,707,1182]),(24127,[925,1056,510,560,1056,979,633,480,644,759,1749,819,1541,632,829,1182,351,1317,745,1071,978,1386,896,845,825,1359]),(24156,[625,1289,1067,344,1280,1036,921,1554,579,1000,850,1277,803,619,772,1332,669,619,1384,848,1290,1099,553,1198,784,364])]
private def n1_10 : LNR := [(24495,[950,932,705,943,795,1089,1048,1079,1041,930,861,920,1049,1173,854,1211,917,730,761,984,655,1102,1126,955,824,861]),(25176,[882,912,1371,1017,710,501,1054,393,1166,765,398,715,597,1302,1046,1203,602,1045,1027,1498,1348,1247,948,1246,1077,1106]),(28693,[1135,998,1213,1753,1367,647,535,1329,1229,701,964,1088,1831,744,1674,1228,1382,1116,939,841,1036,1183,830,946,1140,844]),(26360,[577,1524,561,1511,920,857,950,1281,1484,1402,1488,787,744,1147,875,423,822,1424,965,1032,1343,781,1123,1129,647,563])]
private def n1_11 : LNR := [(24469,[952,927,811,1031,789,1251,914,1124,1075,956,740,921,1030,931,908,1136,877,839,757,1044,670,1039,1019,1144,696,888]),(20368,[610,804,762,552,53,851,177,950,928,663,921,677,1383,1056,1213,653,938,398,999,640,1284,338,989,894,1040,595]),(25440,[1320,514,905,1145,1003,1379,1228,315,756,1347,1147,1512,933,655,1009,928,779,574,845,745,1269,727,1477,1160,1452,316])]
private def n1_12 : LNR := [(24102,[720,952,1090,906,951,1242,711,1147,956,963,865,1245,744,807,864,821,867,951,870,972,1045,1077,789,752,839,956]),(23356,[633,715,736,569,1298,821,856,540,81,1118,1393,1049,1112,801,1524,930,613,1438,739,1297,888,393,840,1011,468,1493])]
private def n1_13 : LNR := [(24283,[1202,741,753,944,981,799,874,1111,994,723,949,1111,897,947,704,878,1001,862,1085,1261,777,845,1062,988,822,972])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 768 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 589824 931 22535786 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 589824 931 22535786 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 589824 931 22535786 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,4,5,6,7,8,9,10,11,12,15,20]
private def cSh2 : LNN := [[11,0,1,0,2,3,4,5,6,7,8,9,7,2],[0,11,0,1,6,2,3,4,5,11,7,8,8,3],[1,0,11,1,5,6,2,3,4,10,11,7,9,4],[0,1,1,11,3,4,5,6,2,8,9,10,11,6],[2,6,5,3,11,0,1,1,0,2,3,4,7,7],[3,2,6,4,0,11,0,1,1,6,2,3,11,8],[4,3,2,5,1,0,11,0,1,5,6,2,10,9],[5,4,3,6,1,1,0,11,0,4,5,6,9,10],[6,5,4,2,0,1,1,0,11,3,4,5,8,11],[7,11,10,8,2,6,5,4,3,11,0,1,2,7],[8,7,11,9,3,2,6,5,4,0,11,0,6,11],[9,8,7,10,4,3,2,6,5,1,0,11,5,10],[7,8,9,11,7,11,10,9,8,2,6,5,11,2],[2,3,4,6,7,8,9,10,11,7,11,10,2,11]]
private def cU2 : LU1 := [[(3,10,11,20000),(3,10,11,20000),(2,9,11,20000),(2,9,11,20000),(7,11,12,20000),(7,11,12,20000),(2,9,11,20000),(2,9,11,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(1,10,12,20000),(1,10,12,20000),(3,10,11,20000),(3,10,11,20000),(7,11,12,20000),(2,11,12,20000),(2,11,12,20000),(7,11,12,20000)],[(2,9,10,20000),(2,9,10,20000),(3,9,11,20000),(3,9,11,20000),(4,10,13,20000),(5,11,13,20000),(8,9,13,20000),(4,10,13,20000),(8,9,13,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,13,20000),(4,10,12,20000),(9,10,13,20000),(9,10,13,20000),(4,10,12,20000),(4,10,13,20000),(3,9,11,20000),(3,9,11,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(5,11,13,20000),(2,9,10,20000),(2,9,10,20000),(8,9,13,20000),(9,10,13,20000),(9,10,13,20000),(8,9,13,20000)],[(3,9,11,20000),(3,9,11,20000),(4,11,13,20000),(7,9,13,20000),(8,10,13,20000),(4,11,13,20000),(8,10,13,20000),(7,9,13,20000),(4,11,12,20000),(4,11,12,20000),(4,11,13,20000),(4,11,12,20000),(9,11,13,20000),(9,11,13,20000),(4,11,12,20000),(4,11,13,20000),(7,12,12,20000),(3,10,12,20000),(3,10,12,20000),(7,12,12,20000),(3,9,11,20000),(3,9,11,20000),(7,9,13,20000),(9,11,13,20000),(9,11,13,20000),(7,9,13,20000),(8,10,13,20000),(3,10,12,20000),(3,10,12,20000),(8,10,13,20000)],[(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(6,11,12,20000)],[],[],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(33867,[1305,1051,1094,1396,1335,1403,1220,1669,1407,1108,1301,1366,918,1318,1236,1287,1886,1169,1388,1241,1257,1292,1303,1258,1319,1340]),(31657,[1897,1297,1057,2010,1597,890,978,1329,1969,1120,1304,1602,1244,1461,1357,1365,642,1180,440,679,850,1618,1091,1127,711,842]),(30198,[718,331,1144,1505,828,1434,1825,1123,1187,1317,1032,1009,1147,1653,1459,1585,689,1005,1162,1398,887,1069,1008,332,1431,1920]),(31691,[1836,1346,1120,1976,1519,1151,910,1424,1937,1168,1038,1434,1292,1362,1468,1380,711,1230,344,905,893,1605,1265,1001,696,680]),(32085,[783,1296,1621,1475,1081,714,724,566,1208,1249,1901,901,890,1203,739,1725,1305,874,1207,1976,1302,1906,1377,1678,888,1496]),(34565,[2048,1805,1710,1235,1266,1131,1453,1497,956,2243,1189,1119,844,1776,882,1190,1032,1341,1770,1674,1059,844,1377,904,1387,833]),(30701,[1138,873,1297,842,1337,1860,832,1303,661,731,1422,1495,908,798,1198,1940,604,1337,1261,1064,1459,929,1768,1467,1715,462]),(34994,[1047,1536,619,126,1886,1523,1462,1530,1634,1731,1379,1208,1752,1263,1367,1635,1152,1522,718,1768,1263,1095,1262,1669,1122,1725]),(28549,[1448,969,1207,540,969,1229,1371,729,1408,1277,823,1255,869,703,277,631,1320,1763,1160,497,926,1724,1346,1261,1227,1620]),(35527,[1454,1446,1728,1348,1286,1758,1285,456,1383,1639,1605,1870,1664,379,2088,1320,1529,1031,1742,1159,1317,1614,667,948,1557,1254]),(28637,[1075,1557,1270,1489,1904,1200,1760,1230,991,293,1420,589,1502,584,812,602,1352,819,1070,1614,922,497,695,1107,1288,995]),(30909,[867,524,662,1789,1020,1241,919,1030,994,1662,1097,728,1911,1377,1355,807,1480,2068,1802,1343,1189,1075,857,1788,805,519]),(34353,[1206,1429,1941,1257,1259,1821,948,909,915,1912,1635,1775,1748,822,1911,934,1613,734,1066,927,1360,1800,352,1027,1845,1207]),(32283,[999,1486,1674,1554,676,815,408,630,1237,1225,1808,927,1179,1057,861,1698,1514,893,951,2090,931,1512,1791,1584,982,1801])]
private def n2_1 : LNR := [(33881,[1322,1157,1140,1425,1403,1380,1113,1579,1193,1228,1331,1321,1164,1406,1178,1372,1942,1281,1152,1110,1200,1076,1330,1197,1393,1488]),(31657,[2019,1363,764,1959,1289,1124,1063,1357,1923,1068,1431,1442,1528,1071,1325,1584,799,1081,622,703,943,1691,1315,884,541,768]),(31667,[1016,394,1311,1474,688,1418,1834,1057,1312,1137,1443,733,1173,1877,1511,1547,656,1340,1112,1317,1177,1205,917,439,1764,1815]),(30954,[1528,844,1474,945,1098,900,1696,627,1286,1413,793,1522,980,836,477,489,1333,1969,905,670,1247,1636,1568,1487,1574,1657]),(32484,[648,1576,1457,1586,925,380,596,1048,1214,1433,1758,666,882,963,978,1676,1274,1011,1021,1880,1495,1823,1633,1642,1360,1559]),(35177,[1849,1739,1530,1256,1240,1432,1630,1682,1108,2188,1473,1255,789,1676,676,1128,977,1381,2038,1712,1095,1239,1461,889,985,749]),(30344,[1284,652,1392,796,1101,1981,1062,1666,435,696,1365,1465,888,623,1296,1770,780,1109,1067,1331,1023,1229,1775,1647,1398,513]),(35195,[1576,1445,753,297,1850,1615,1571,1043,1614,1528,966,1185,1390,1439,1614,1626,1026,1388,775,1916,1581,1146,1020,1901,990,1940]),(32221,[927,1690,1538,807,952,695,1605,1132,982,660,1481,1657,1054,1699,2282,771,1460,1649,1071,1084,1674,921,1806,939,627,1058]),(33619,[986,1694,1980,1181,1231,2041,913,728,1122,1913,1252,1707,1260,663,1986,1174,1593,948,1359,945,1139,1855,254,1032,1514,1149]),(28542,[1281,1775,893,1608,1607,1508,1467,1231,861,362,1306,737,1064,776,937,12,1148,770,1039,1859,914,890,653,1190,1228,1426]),(28736,[1056,1608,1160,1579,2014,1057,1706,1161,1020,475,1282,926,1281,275,649,841,1218,1098,1234,1621,1621,362,549,676,1195,1072]),(33055,[2209,1737,1361,882,1250,1039,1522,1228,925,2099,1469,781,851,1791,838,1275,1187,970,2040,1391,1064,996,1465,789,1345,551])]
private def n2_2 : LNR := [(34388,[1339,1044,1366,1389,1435,1459,1125,1576,1540,1154,1269,1356,1012,1443,1188,1238,1838,1258,1307,1307,1370,1201,1333,1187,1257,1397]),(32628,[720,568,1100,1763,1003,1385,2030,1209,1282,1366,1471,1140,1119,1894,1416,1360,432,1346,1133,1199,1193,1140,1022,630,1662,2045]),(34310,[1228,1373,643,136,1729,1271,1589,1405,1833,1702,979,850,1660,963,1842,1447,1236,1265,866,1866,1373,1253,1570,1588,1235,1408]),(29815,[1276,910,1332,715,1369,786,1510,827,1414,1382,1228,1440,974,784,243,777,1331,1971,1183,333,858,1574,1223,1354,1457,1564]),(30978,[613,1299,1637,1510,879,552,756,1076,1015,1444,1414,934,530,1093,1089,1468,1260,745,896,2034,1172,1884,1366,1918,909,1485]),(34174,[2270,1660,1511,1028,1304,974,1539,1599,812,1962,1455,953,693,1551,1109,1367,843,1414,2247,1514,1146,1227,1007,991,1022,976]),(31646,[1427,744,1405,1116,1589,1676,859,1164,361,728,1102,1642,1003,758,1347,1826,747,1328,1142,1299,1429,856,2131,1421,1767,779]),(33115,[551,1881,1698,1446,1269,1312,1162,1931,1289,1180,612,662,1877,1169,1167,1361,913,857,1897,293,1594,1142,1557,1581,1142,1572]),(30306,[717,1805,1366,686,604,797,1370,988,878,819,1544,1947,1075,1817,1810,953,1537,1488,889,961,1581,679,1570,842,415,1168]),(34131,[1291,1600,1859,1241,1214,1828,969,448,1192,1837,1525,1697,1604,562,2091,1066,1648,737,1375,962,1180,1552,658,897,1786,1312]),(31915,[747,603,582,1801,959,1435,869,928,1203,1784,1049,1233,2107,1524,1069,741,1437,2019,1830,1501,1171,1008,1161,1793,947,414]),(31529,[1229,862,1437,778,1223,2092,483,1562,736,633,1570,1625,1017,1140,1205,1592,375,1488,1071,1246,1337,1065,1724,1529,1941,569])]
private def n2_3 : LNR := [(34528,[1434,1100,1133,1421,1366,1429,1292,1603,1315,1054,1371,1318,1034,1366,1311,1322,1892,1220,1345,1207,1169,1332,1319,1382,1346,1447]),(33959,[1958,1555,1729,1009,1116,1357,1504,1633,1258,2100,1488,1265,787,1636,801,920,933,1138,2029,1794,928,957,1295,986,1112,671]),(31602,[1538,792,1350,1113,1559,1741,985,1130,227,757,1267,1583,1050,771,1275,1925,533,1257,1288,1098,1443,1018,1799,1626,1576,901]),(34481,[1301,1195,721,99,1930,1272,1485,1475,1714,1747,1103,1119,1803,1094,1510,1482,1153,1293,758,2008,1471,1149,1449,1431,1111,1608]),(29346,[1324,1087,1040,738,928,848,1306,1125,1427,1580,898,1149,841,323,601,681,1274,1924,1231,364,999,1621,1765,1137,1387,1748]),(32052,[365,1352,1706,1552,1117,717,676,992,1293,1254,1549,1027,668,1094,854,1474,1286,1124,1124,2247,1237,1997,1497,1580,848,1422]),(27929,[1245,1600,646,1432,1474,1651,1348,1165,833,522,1360,684,1324,714,980,6,1131,462,1140,1680,1260,996,874,955,1189,1258]),(31728,[757,666,369,1721,909,1223,886,928,1297,1740,1326,1186,2137,1314,1269,1062,1443,1898,1938,1278,873,860,1151,1792,1117,588]),(33407,[598,1744,2089,1292,1429,1268,1282,1792,1620,862,487,692,2093,1528,1017,1386,1039,680,1823,563,1185,1033,1578,1659,1409,1259]),(30528,[905,1638,1389,540,582,890,1453,1170,833,716,1858,1643,1233,1879,1852,869,1546,1463,988,737,1565,865,1529,934,377,1074]),(28890,[1488,906,1333,634,869,1196,1528,750,1437,1208,680,1451,868,729,248,676,1287,1844,1075,553,906,1628,1205,1476,1158,1757])]
private def n2_4 : LNR := [(33789,[1375,1047,1073,1308,1409,1228,1076,1585,1314,1022,1231,1421,1059,1410,1254,1284,1809,1189,1448,1317,1435,1374,1285,1024,1385,1427]),(31959,[1956,1277,1146,1939,1590,1038,951,1312,2060,1113,1255,1272,1167,1451,1581,1322,735,1137,485,717,992,1647,1308,1077,774,657]),(30219,[606,453,1165,1497,962,1422,1929,1085,1149,1424,1216,794,1068,1595,1478,1674,688,986,1079,1150,1031,1048,1242,221,1507,1750]),(31122,[861,687,1252,1640,701,1652,1916,1146,1134,1296,1034,753,990,1688,1390,1756,783,1248,871,1395,846,1139,1033,383,1678,1850]),(31671,[1929,1545,762,1978,1399,1181,923,1203,1898,1046,1100,1574,1448,1373,1201,1376,576,1079,574,845,1105,1860,1308,846,700,842]),(31489,[726,1339,1458,1348,1115,328,650,582,1238,1367,2059,861,903,1327,1064,1574,1159,617,1134,1753,1395,1666,1434,1705,1258,1429]),(33481,[2217,1680,1643,1067,1337,1039,1559,1355,876,2258,1410,1138,870,1545,698,1241,1091,1123,1972,1568,1169,700,1403,742,944,836]),(31945,[1377,1083,1298,946,1261,1956,628,1015,693,495,1407,1548,1138,996,1167,1865,626,1687,1362,1324,1336,956,1890,1429,1916,546]),(32339,[1258,1582,1680,1125,1391,1725,852,464,1025,1822,893,1617,1211,764,2148,1319,1582,830,1441,876,1205,1473,218,1068,1515,1255]),(33585,[939,1438,1984,1211,1237,1819,942,814,1312,1882,1408,1738,1755,512,1875,1145,1730,888,1364,978,1062,1560,495,803,1628,1066])]
private def n2_5 : LNR := [(33672,[1383,1089,1084,1323,1309,1254,1224,1667,1372,1053,1159,1413,913,1317,1273,1429,1805,1157,1433,1189,1410,1244,1137,1261,1371,1403]),(30824,[1842,1317,912,1869,1555,1090,784,1412,1891,1181,1159,1335,1242,1354,1428,1376,751,1177,368,726,973,1628,1282,849,587,736]),(30691,[797,594,779,1649,624,1535,1896,978,1317,1199,1107,907,1154,1709,1468,1552,655,1098,1306,1370,680,1112,1279,455,1587,1884]),(31767,[771,407,1093,1686,1095,1570,1942,899,1330,1237,1283,858,1075,1732,1572,1457,806,1150,1324,1383,747,1200,1423,376,1502,1849]),(28205,[1391,724,1462,513,1327,997,1339,676,1431,1503,1124,1088,602,869,641,512,1341,1570,954,159,1019,1286,1303,1430,1391,1553]),(31621,[703,1482,1284,1578,905,855,731,777,1009,1447,1782,736,603,1319,723,1719,1405,865,851,1862,1458,1875,1410,1803,1105,1334]),(34092,[2172,1840,1321,1025,1018,955,1481,1516,1016,2244,1424,1294,1006,1832,745,1122,984,1072,1871,1629,1002,943,1403,932,1579,666]),(32736,[850,2078,1253,1037,756,873,2016,1061,609,669,1182,1777,1130,1635,1927,1097,1648,1951,924,1127,1100,1255,1612,1303,777,1089]),(29397,[1190,1636,1384,1657,1903,1365,1505,1255,1057,330,1305,738,1153,774,756,426,1151,1209,1004,1820,1403,642,469,898,1183,1184])]
private def n2_6 : LNR := [(33489,[1178,1142,1032,1387,1305,1264,1213,1657,1284,1171,1077,1568,1010,1391,1213,1366,1870,1180,1263,1199,1323,1225,1198,1212,1446,1315]),(29440,[1726,1346,1027,1726,1541,712,515,1409,1873,1111,892,1581,1330,1397,1366,1383,611,1048,567,836,645,1438,1041,865,698,756]),(30715,[689,364,1246,1412,877,1435,1871,1024,1283,1232,1299,913,1327,1822,1343,1704,777,1011,1257,1244,757,1140,1176,293,1493,1726]),(34243,[1011,1495,735,192,1927,1435,1726,1311,1629,1807,1026,1048,1711,1165,1455,1736,1221,1479,512,1782,1422,1079,1195,1571,1092,1481]),(28288,[1329,860,916,596,1333,836,1465,724,1108,1363,949,1160,837,1164,398,513,1127,1623,1169,199,1173,1723,1173,1445,1656,1449]),(32446,[583,1338,1451,1529,1286,405,718,802,1259,1380,2061,907,668,1478,935,1541,1224,758,1116,1728,1626,1785,1432,1797,1179,1460]),(35130,[1008,1865,1930,1459,1171,1552,1349,1500,1716,860,426,846,2048,1603,1099,1178,1000,646,1857,695,1431,1224,1703,1929,1391,1644]),(31070,[1053,429,854,1876,881,1357,864,950,1287,1775,1093,899,1780,1124,1367,938,1517,1799,1646,1367,1371,462,1153,1864,713,651])]
private def n2_7 : LNR := [(32449,[1103,1134,1081,1149,1444,1338,990,1381,1357,1175,1206,1301,925,1511,1184,1371,1858,1082,1439,1075,1310,1210,1238,1038,1363,1186]),(30683,[1753,1194,1190,1824,1655,1060,889,1444,1587,1333,1099,1282,1433,1475,1250,1495,854,1090,133,635,1114,1766,1147,816,567,598]),(31922,[1447,952,1324,1021,1313,1824,777,1341,673,495,1100,1751,901,858,1166,1620,567,1403,1180,1463,1322,1138,1869,1745,2018,654]),(35197,[992,1336,804,143,1843,1495,1592,1446,2241,1594,1226,1160,1807,1174,1308,1397,1064,1547,785,2091,1899,1228,1084,1371,1276,1294]),(30260,[1322,705,1408,657,1069,1215,1706,902,1472,1322,1176,1410,1060,836,185,474,1348,1781,1085,448,1060,2103,1263,1417,1421,1415]),(31826,[833,352,904,1961,984,1372,878,1047,1271,1875,1010,972,1794,1308,1453,719,1502,2008,1699,1587,1363,787,1097,1889,737,424]),(34269,[855,1698,1825,1452,1439,1216,1451,1623,1452,944,599,974,2046,1501,1101,1260,844,481,2010,404,1556,1016,1727,1888,1119,1788])]
private def n2_8 : LNR := [(33273,[1255,1158,1028,1335,1166,1412,1173,1666,1339,1136,1056,1389,1007,1395,1147,1306,1779,1118,1321,1241,1513,1321,1168,1154,1410,1280]),(34430,[1990,1834,1268,1052,1275,1154,1566,1324,1015,2163,1436,1375,896,1996,826,967,903,965,2167,1579,859,1211,1538,1036,1288,747]),(31764,[1404,746,1386,823,1187,1943,755,1487,752,551,1729,1690,1120,720,1161,1637,484,1305,1321,1275,1377,1106,1859,1497,1711,738]),(34044,[1404,1206,645,285,1718,1389,2000,1269,1723,1455,1178,1294,1549,938,1356,1923,1033,1150,1005,1863,1598,1075,901,1827,790,1470]),(27777,[1318,1510,1166,1374,1667,1364,1266,1462,976,254,1499,528,1130,910,1106,76,1198,821,915,1749,888,539,522,1170,1284,1085]),(31490,[836,1792,1353,708,660,1007,1450,1013,949,747,1710,1744,1248,1715,1861,683,1576,1715,1000,935,1693,887,1732,782,498,1196])]
private def n2_9 : LNR := [(32032,[1332,986,1169,1112,1395,955,1142,1505,1178,1026,1060,1328,1242,1376,1226,1441,1823,1008,1392,1240,1153,1164,1024,1111,1418,1226]),(30943,[2135,1572,951,1886,1353,1127,913,1297,1637,1057,1189,774,1185,1596,1373,1657,952,1386,330,488,1091,1614,997,993,930,460]),(31519,[730,434,1156,1563,612,1302,1760,1493,1386,1310,1572,1227,1110,1719,1544,1607,330,1311,1117,1285,921,815,851,617,1838,1909]),(30971,[807,1766,1174,1408,399,612,743,555,1334,1130,1544,723,770,1096,684,1947,1483,1020,1059,1772,1486,1747,1170,1788,1305,1449]),(34415,[1313,1582,1850,1325,1373,1982,869,649,942,1763,1242,1855,1511,835,1918,1323,1320,1228,1621,1117,1245,1658,107,999,1312,1476])]
private def n2_10 : LNR := [(32882,[1348,1159,1115,1442,1037,1176,1335,1527,1332,1039,853,1615,1062,1402,1133,1312,1478,1045,1367,1372,1492,1222,975,1355,1461,1228]),(31262,[2011,1285,1221,1729,1726,646,751,1364,1475,916,1017,1337,1638,1551,1414,1604,628,1524,519,869,1015,1653,849,785,674,1061]),(32287,[1389,772,1471,1378,1457,695,1665,813,1518,1501,1328,1722,974,858,555,429,1023,2019,941,495,1146,1387,1435,1634,1657,2025]),(32340,[966,1676,1380,1014,1119,802,1912,685,660,671,1207,1803,1112,1477,2142,1078,1741,1568,1025,1117,1469,977,2016,1038,839,846])]
private def n2_11 : LNR := [(32260,[1145,1135,1103,1393,1219,1162,1145,1381,1205,1196,732,1620,1079,1253,1099,1286,1591,1160,1268,1384,1660,1210,1206,992,1339,1297]),(33804,[1264,1047,691,0,1869,1578,1470,1414,1728,1892,1164,1001,1817,1121,1413,1715,1365,1043,574,1784,1567,895,1467,1545,730,1650]),(33439,[738,2001,1215,1268,1095,1242,1091,2133,1611,1217,557,413,1560,787,1671,1104,957,1038,1887,532,1337,1435,1915,1544,1471,1620])]
private def n2_12 : LNR := [(33633,[1719,1106,998,1272,1180,947,1157,1598,1091,1076,1295,1307,1359,1214,1428,1378,1367,1303,1624,1315,1338,1345,1128,1222,1341,1525]),(30601,[606,1640,1264,1318,971,283,477,817,1426,1257,1920,1085,846,1260,960,1755,1248,815,1237,1606,690,1569,1123,1839,1248,1341])]
private def n2_13 : LNR := [(34216,[1572,1103,1194,1368,1057,1045,1338,1733,1133,1104,1357,1416,1386,1380,1290,1235,1628,1284,1200,1313,1285,1355,1059,1419,1551,1411])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1024 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 1048576 1239 39913146 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 1048576 1239 39913146 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 1048576 1239 39913146 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,4,5,6,7,8,9,10,12,13,15,20]
private def cSh3 : LNN := [[11,0,1,0,2,3,4,5,6,7,9,10,7,2],[0,11,0,1,6,2,3,4,5,11,8,9,8,3],[1,0,11,1,5,6,2,3,4,10,7,8,9,4],[0,1,1,11,3,4,5,6,2,8,10,11,11,6],[2,6,5,3,11,0,1,1,0,2,4,5,7,7],[3,2,6,4,0,11,0,1,1,6,3,4,11,8],[4,3,2,5,1,0,11,0,1,5,2,3,10,9],[5,4,3,6,1,1,0,11,0,4,6,2,9,10],[6,5,4,2,0,1,1,0,11,3,5,6,8,11],[7,11,10,8,2,6,5,4,3,11,1,1,2,7],[9,8,7,10,4,3,2,6,5,1,11,0,5,10],[10,9,8,11,5,4,3,2,6,1,0,11,4,9],[7,8,9,11,7,11,10,9,8,2,5,4,11,2],[2,3,4,6,7,8,9,10,11,7,10,9,2,11]]
private def cU3 : LU1 := [[(1,10,11,20000),(3,10,11,20000),(3,10,11,20000),(1,10,11,20000),(2,9,10,20000),(2,9,10,20000),(7,10,12,20000),(7,10,12,20000),(2,9,10,20000),(2,9,10,20000),(2,10,12,20000),(2,10,12,20000),(1,10,11,20000),(1,10,11,20000),(7,10,12,20000),(2,10,12,20000),(2,10,12,20000),(7,10,12,20000),(3,10,11,20000),(3,10,11,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,11,20000),(3,9,11,20000),(5,10,13,20000),(6,11,13,20000),(8,9,13,20000),(8,9,13,20000),(6,11,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(2,10,11,20000),(2,10,11,20000),(5,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(8,10,12,20000),(5,10,13,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(3,9,11,20000),(3,9,11,20000),(8,9,13,20000),(8,9,13,20000)],[(4,10,13,20000),(4,10,13,20000),(4,10,12,20000),(4,10,12,20000),(4,10,13,20000),(4,10,12,20000),(9,10,13,20000),(9,10,13,20000),(4,10,12,20000),(4,10,13,20000),(9,10,13,20000),(9,10,13,20000)],[(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(5,9,13,20000),(7,10,13,20000),(8,11,13,20000),(8,11,13,20000),(7,10,13,20000),(5,9,13,20000),(5,9,13,20000),(5,9,13,20000),(6,10,12,20000),(7,10,13,20000),(7,10,13,20000),(6,10,12,20000),(5,11,12,20000),(8,11,13,20000),(8,11,13,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(617930,[22818,26218,24829,28712,23609,26933,28347,16441,19601,24106,26989,22072,24599,19709,18077,22302,25367,24708,27738,24317,24681,21644,22113,22766,21974,27260]),(609877,[17999,22732,29381,7203,19401,18430,14749,20872,30464,19685,35145,24991,20253,29764,23557,22945,30572,30893,24072,31435,31053,15245,19410,26711,15438,27477]),(593209,[29667,26013,25957,27533,17055,25755,17013,23638,25299,29108,13955,26410,18010,22724,15271,19460,19942,29231,18903,31956,18173,28057,8216,31289,32245,12329]),(602798,[15901,21538,27518,6105,20385,20787,14414,18714,29447,18629,33811,22074,15536,27455,25919,27252,34854,27849,25135,29713,31080,19954,18005,27714,16921,26088]),(620515,[12492,25753,18997,17222,25354,18169,27300,30953,9582,32091,28006,20127,34788,17612,30070,21272,16037,27966,18628,30765,30957,26503,26272,22355,31092,20152]),(661819,[13572,22712,15617,30656,29714,26773,21950,30075,31408,17676,22413,31430,14384,22745,21488,28455,20694,36089,28844,24831,20799,29900,31025,21544,30843,36182]),(665317,[33229,23566,16458,26155,31078,28045,28711,25677,28133,36487,27376,22493,20113,31229,24301,29291,29421,13347,17431,36794,23566,15515,26203,14902,29776,26020]),(621571,[33668,25330,15066,24718,29990,21771,23350,19446,37804,26460,25054,15801,28613,13491,30376,28991,14354,32471,24057,14521,27112,18090,26869,28021,18607,17540]),(617634,[24786,26391,26703,25793,35616,17543,20999,25239,18422,23054,11689,18354,23547,34074,27888,14095,32966,27044,35538,22446,21078,25418,27658,16784,18722,15787]),(639806,[23009,28463,21600,20738,22657,31455,25667,22996,19606,20855,31970,19498,29289,48268,19881,26879,14609,22994,23958,8702,22256,25072,22510,31750,30998,24126]),(664304,[32216,31143,27213,17701,7791,15643,33336,30177,26491,37210,25013,33788,17605,19066,26428,21139,30916,19380,32847,12631,25100,28553,29185,24916,28898,29918]),(604219,[17321,22525,33588,20907,32147,27681,17250,18207,27664,32849,12366,28753,26694,22368,23942,26250,15471,11115,17435,18623,25900,33163,22240,22806,13945,33009]),(631306,[22814,26956,20420,24940,22191,26737,25326,25677,13212,22029,27755,19597,25038,45893,20171,35764,14980,21899,25765,12876,20606,24697,23419,35504,23877,23163]),(608930,[8693,24668,16973,19742,21774,18387,33475,22443,12984,25135,24767,21429,32572,21937,34210,19463,19847,32445,10810,32102,29193,31412,28566,21153,27341,17409])]
private def n3_1 : LNR := [(619313,[24060,27100,23255,28743,23433,24433,28075,20544,18445,23718,22691,19490,24563,19006,22170,27406,27372,25760,25449,25671,24907,19712,23393,23586,18185,28146]),(619047,[18046,19731,29984,9461,22112,21722,17128,17400,29868,21234,40051,25949,15425,27643,25492,24045,33568,31290,21901,33120,28128,19863,19950,25661,15303,24972]),(618476,[31836,31230,27322,22855,19588,26233,20110,31183,24269,23737,12943,26231,19370,19584,16679,30473,27484,31812,15322,31741,17860,28437,10806,28516,30603,12252]),(626782,[27078,18651,26209,22439,35119,21715,26644,23725,18008,21980,9619,23415,21862,34686,27685,13523,31475,28537,37530,23907,25187,25270,29504,18725,21061,13228]),(633387,[10085,26900,18002,15991,28982,22347,34175,32047,15660,27841,30558,24247,36184,17458,30292,22034,18793,25966,22032,28047,29993,27112,17090,20723,32366,18462]),(698952,[14524,24973,24903,34363,29194,29089,25502,31253,33827,20318,22819,25016,15617,26465,22549,25907,17711,35506,32526,28086,25604,30549,28897,21897,32886,38971]),(632588,[32071,20371,15298,21808,28413,26514,26221,25775,28610,36567,29273,17410,20692,28427,21203,28842,28247,9524,23917,33928,17618,19936,24943,10062,31985,24933]),(634731,[30906,30010,21071,28149,33711,28189,18524,20183,35956,28478,30064,15467,22081,14019,28524,20548,14666,27773,22446,14395,29338,19624,31950,32875,22340,13444]),(550713,[28440,21261,19376,28726,8701,26391,17444,31238,25117,7060,21280,26837,26660,23566,32013,13824,16190,14014,20826,22344,29415,14581,21286,11301,19225,23597]),(699172,[21195,16930,32972,37475,24844,22553,21769,27113,27969,20056,30821,24234,39228,23349,32830,21076,37860,17187,24008,29687,18643,28203,23698,40360,28716,26396]),(648132,[30467,29270,21041,22227,8582,14268,30819,25398,23056,40347,26751,37610,15955,21213,27938,17285,29147,24266,26685,9873,24635,26678,27668,27757,26339,32857]),(653537,[29944,6998,27136,33040,22213,14977,26853,21549,30363,17603,25531,18182,38336,24588,19493,20105,34945,21146,19668,22787,26230,29736,24844,36222,32542,28506]),(652404,[15517,19033,13021,30511,29018,27477,17833,33459,30641,15916,19462,29291,14653,20614,23516,29833,20810,35120,30846,25464,20284,29816,29841,21309,30189,38930])]
private def n3_2 : LNR := [(626556,[22326,30107,26119,29468,22384,21953,26253,18219,21476,22541,25474,24617,27620,22375,19402,28342,24675,23983,29568,24473,23637,21051,21167,21952,21774,25600]),(582864,[26409,26033,24156,24868,15351,30965,14987,24278,23011,28476,12432,23530,22969,20203,16014,19705,29922,34682,15608,26244,13586,26574,9010,25336,32777,15738]),(642441,[31895,25169,19426,27534,30536,28296,24106,23007,38812,29381,30381,16469,25342,14141,32472,26681,15271,31972,26261,13145,29027,19006,23657,27949,17576,14929]),(613263,[27867,21430,32588,25067,36007,16803,24556,23495,19441,21213,14835,19746,21988,32792,26037,9144,28547,30737,31733,18453,24674,23949,26960,13382,23039,18780]),(615557,[10240,27256,22381,19142,27322,15246,28601,27872,12775,28718,25019,20941,28556,14931,32267,25623,15976,22452,19405,31923,31036,27798,26262,24725,32234,16856]),(695490,[14943,29035,15287,32535,29295,29412,19473,30756,34327,18378,23809,26720,18425,25459,20620,22604,22406,35248,30937,29366,27050,33602,32218,25608,30481,37496]),(644833,[30507,20716,14096,27409,32601,24770,22929,25986,24208,33509,28866,31067,22550,30240,21445,30809,30843,13982,16063,31527,21602,9583,28091,14713,31654,25067]),(644977,[23254,24824,36226,22502,31358,28098,21710,28012,26595,35233,15640,26963,26797,25699,20567,27009,17009,14672,15526,21374,31477,33439,21481,24419,7342,37751]),(616693,[24399,28113,22719,17960,21555,30685,23571,21280,12619,16613,29762,18544,23605,47320,26475,32886,16191,22446,20003,6697,16491,25325,24193,32090,31167,23984]),(676527,[30670,7150,27834,29243,22624,14852,26002,24330,29689,18559,24759,19504,41101,23400,24142,26923,33365,21810,24930,27104,22686,31178,26529,37316,31149,29678]),(649256,[27753,27374,22641,17504,7948,14718,37022,26892,26249,34947,19637,37319,15625,21665,28541,22010,29465,23027,29001,14340,24946,25573,33126,26662,23763,31508]),(651050,[26193,20801,16803,30355,26541,28637,29712,26651,28711,38849,26758,22922,23662,36891,17363,27398,27643,14564,16962,37276,21636,12558,32344,15434,25251,19135])]
private def n3_3 : LNR := [(631585,[26549,26973,24230,28223,22987,26093,28796,15674,19391,23487,25284,22824,22752,20832,25784,26559,25906,25036,26675,28740,20705,24589,24197,22882,19758,26659]),(663817,[11769,24882,16307,31365,25074,25651,23057,31303,35552,19475,22094,23929,17811,24860,19318,27089,18610,33060,35129,28521,23205,32356,27364,20213,29156,36667]),(633135,[29641,28959,14708,23719,33871,24662,23203,25034,30176,30147,30797,21095,19605,29749,18611,23471,30623,8248,14732,31667,18654,18510,28846,17457,32210,24740]),(641553,[31995,25265,14592,29809,30168,23017,21637,18514,36819,29224,31359,21112,31395,16914,24523,27598,17607,36031,24395,12639,29558,20772,27045,26070,20130,13365]),(615453,[29569,19562,24999,21033,39044,18376,26270,25121,18059,20459,17262,27372,24671,32651,23380,9167,27450,28957,37330,20879,22532,24695,22278,16624,20190,17523]),(616897,[12286,30204,27842,19020,27447,14380,34136,27200,17984,26060,27289,20521,31307,17780,34274,18958,13785,29081,12864,29168,26598,23098,22444,17347,32657,23167]),(688333,[22935,20766,32992,33728,23141,17213,20455,27209,29168,19537,22083,23351,40580,23516,29636,26953,36851,16160,27985,27387,23618,21093,21552,40354,29587,30483]),(608398,[18518,19616,31704,18455,36496,30758,18582,19353,24679,33718,14310,31486,29324,19386,23671,28944,18573,15534,13225,15617,23716,34349,21208,20482,12421,34273]),(578494,[31283,21215,17744,30981,8083,28387,15441,31941,21325,11349,21157,27746,26077,23686,30146,17613,18466,16142,21154,25303,35542,19711,23237,13704,15390,25671]),(570940,[24973,22869,24447,35359,11077,24098,15976,28168,22346,8620,25961,29211,23304,22844,24206,23956,20228,12310,21473,22047,33406,23945,26092,12161,17797,14066]),(637156,[28878,23859,30874,26493,40133,15889,23204,26038,18168,20323,13082,25263,20613,35023,26871,11292,29413,26386,36788,24444,24973,25353,28356,20455,21407,13578])]
private def n3_4 : LNR := [(627937,[25183,28571,25918,27061,21530,27005,28633,18052,19199,22714,25965,22598,24769,20287,19472,25189,24415,24253,27396,28572,23460,23484,26519,24221,18354,25117]),(602805,[19009,17081,26074,6752,20470,22321,12454,16737,26578,22573,32418,20078,17366,26683,25144,26532,32886,30405,26645,30245,32427,17895,19450,26182,20710,27690]),(615081,[30810,30425,28132,23924,17079,29358,18887,29539,25502,26217,12333,27622,21420,22563,14587,23013,22549,32359,16971,31049,19569,25069,10821,30340,31170,13773]),(604809,[32488,25450,28215,22856,16391,28393,18984,28238,24855,25341,12932,23321,20971,21249,16763,23224,22023,35366,15680,31580,14579,26541,13038,28732,31144,16455]),(622511,[15641,24019,31791,10921,21430,20370,13073,19911,28451,21695,34033,22756,16116,27794,25660,32659,35333,28927,26006,28353,34791,19722,17283,24478,19221,22077]),(629909,[12057,26747,21364,14152,27605,20799,25376,26731,10860,28417,28153,22188,36803,18123,33476,24252,16653,29169,18243,31497,26001,31818,28118,20403,32064,18840]),(655367,[29025,21694,16806,26383,30322,23768,32141,26171,30258,36818,27261,26182,22336,34385,16839,34233,30703,13148,17038,34821,20243,12151,26977,11321,30410,23933]),(626535,[29809,29465,17288,24126,33540,26185,22476,22997,37428,25387,22894,19136,28089,10945,30162,27130,17017,27909,27032,13702,27135,10295,28125,32903,20190,15170]),(647939,[26699,31313,22956,23834,26278,28216,23070,22673,13980,17808,27532,24724,23754,45427,27190,30912,15695,21716,21808,14958,20490,22086,23948,37978,26787,26107]),(607075,[21315,26816,21519,20354,19887,30623,23467,14675,16770,19067,22105,16229,24366,43217,25715,28571,16354,21443,23852,10524,17443,22375,26993,33734,32549,27112])]
private def n3_5 : LNR := [(639131,[24426,27605,26773,29606,22927,28848,28372,16604,18807,24291,25698,24771,24676,19854,21303,25399,26839,25382,27090,26695,25523,22303,24032,22538,22367,26402]),(611749,[20178,17405,29935,9478,19045,19167,14338,15410,29882,22150,34586,24140,17326,29513,24249,26021,27606,27515,28553,33134,33380,18317,19084,26603,19745,24989]),(611871,[33435,28830,26757,21963,18179,27499,18151,24383,26609,25397,13585,28740,21238,21089,18740,22660,22119,31945,18486,31782,15047,29762,7742,27161,33341,17231]),(596982,[31621,28141,23108,25170,16533,22881,19606,28504,25213,25220,11607,23784,23928,21580,11403,23292,22132,32521,19858,31987,18140,24000,8697,30255,31089,16712]),(632101,[27290,22199,25823,25705,42723,20793,21653,26371,15962,22013,12983,26778,22152,32595,29750,13331,33730,29144,36090,18915,25180,24872,22944,17357,19626,16122]),(690489,[17151,23251,24372,32436,24671,29654,22143,33516,35225,19640,27789,26812,17785,27780,19649,18384,11236,37314,31639,32554,21109,30941,35202,21543,29455,39238]),(628017,[33460,25514,21071,24359,31808,22681,18491,29274,24511,32502,30043,19916,20026,26182,18151,30138,29626,11298,17349,32152,14978,14453,33067,11742,29719,25506]),(563851,[29814,18444,14219,27411,11904,29085,16440,32647,18469,6611,21559,28893,27713,20650,28714,22789,22531,17092,19794,21202,31168,20523,23325,13385,15733,23736]),(693728,[20054,18789,29640,33958,24504,22779,22674,28740,31999,20157,22188,23557,39457,22641,32560,25286,43510,18057,24197,24128,21656,26193,22881,39994,28004,26125])]
private def n3_6 : LNR := [(626172,[25395,30065,25502,25803,24763,27986,27307,18155,18557,22057,25374,23293,24726,17837,20120,24540,26033,22689,29029,25052,24171,21816,22848,23714,22175,27165]),(613327,[20588,21627,31382,6800,20322,19170,12772,21568,27818,20995,31857,21197,17393,28358,22352,27111,30271,29790,26258,30031,34652,14655,22305,26991,19444,27620]),(590742,[29337,26457,24825,25239,17241,28558,15488,25950,21661,26795,14206,26219,19510,20489,16436,22977,24357,32836,16096,27687,16718,27801,8315,27410,33383,14751]),(647437,[32957,22336,23825,29675,25363,28767,21453,17347,35119,33617,24847,15017,28125,14572,34153,30721,17855,36588,22707,13011,26754,17344,30802,26109,21001,17372]),(586339,[9774,28431,25913,17421,27076,10386,27903,21319,18022,20886,24459,23600,28180,15299,31523,25473,10460,18528,19683,31879,27213,29927,26681,17269,35878,13156]),(666822,[12215,19400,13590,30124,29571,30085,20927,31307,28532,17591,21417,29410,14746,21303,23606,32081,21920,33695,34224,26928,21838,31539,29866,22953,31457,36497]),(615100,[16719,15265,34361,21830,34293,31434,24085,23779,27117,33459,16992,32724,27131,21464,23241,27260,20283,16094,16597,13995,25046,30115,15164,21331,13372,31949]),(644487,[28107,26559,20638,26899,11134,12866,33582,28153,20280,38589,29518,35541,12364,24536,27918,14017,25663,23501,26107,15049,26080,23465,25674,32285,24276,31686])]
private def n3_7 : LNR := [(624183,[23918,27821,26560,25601,22725,28311,28247,16958,19601,22657,25862,23377,24372,20042,20614,25568,23882,24624,28168,27291,19952,22778,26337,23800,19115,26002]),(634912,[21231,21834,29295,9766,20514,22401,12201,21845,26028,24207,34832,22633,18614,27903,25227,28235,34050,31844,28391,30429,36896,18065,17318,25504,18403,27246]),(651640,[35645,21050,16044,23699,32790,25584,23051,24738,26382,33783,33737,23365,21006,27744,24616,30393,29454,13097,20110,32805,15004,20173,26845,11448,32334,26743]),(608291,[24831,23963,27467,28790,36636,13423,21110,35061,14932,25255,17492,17929,23371,33358,19087,15855,28907,28214,39405,19938,21227,25724,22753,17782,12788,12993]),(636715,[13026,28101,21474,12042,27563,22771,31804,27026,11807,25919,24087,22385,34783,17512,33392,21871,19299,25876,17999,31831,30954,30027,29496,21761,34624,19285]),(640782,[26971,29668,26524,19851,10982,20176,30055,29465,23625,35757,23918,28819,13885,17493,31015,18158,31851,19007,30521,11110,22861,27271,28362,26026,28543,28868]),(618903,[18081,23034,29572,18430,32360,26696,24450,19778,30451,32015,12626,35874,27718,25256,21347,28816,19413,14063,14864,19605,28779,31284,18086,21151,12230,32924])]
private def n3_8 : LNR := [(611885,[22891,25125,24640,26965,24850,27391,28573,14912,19834,22096,25320,24038,23569,18562,20534,22965,24839,21686,28805,25173,23768,21734,20983,23365,23149,26118]),(676104,[13869,21347,21119,36844,27385,25980,18040,26427,29795,19805,17321,26288,13368,24652,26726,33924,18172,32085,32349,28209,26724,31786,31362,21618,34029,36880]),(622490,[33198,18764,16176,24053,29559,21918,22396,15691,36679,24562,25698,17110,31433,17239,15969,25553,20757,32629,23236,11117,34689,20491,35301,28121,26683,13468]),(639771,[30246,22609,28573,24311,37142,16112,25682,23987,20771,23037,12473,29826,22940,33105,29853,12893,28242,29912,36262,27757,21906,25283,28103,17980,16626,14140]),(679012,[27827,15327,29688,32421,26236,14516,24912,25937,27759,16816,28433,23417,31270,21637,32929,25236,35920,15395,23507,29835,18059,31259,24640,41294,27325,27417]),(567058,[28090,26358,18203,29798,8985,27255,19180,32857,27183,8721,21964,23650,23014,22821,34079,19035,17128,9572,23183,25385,28104,20321,21147,14283,14975,21767])]
private def n3_9 : LNR := [(640889,[24768,26774,25538,22893,22192,29976,28953,19807,24240,22048,25361,26640,24825,21728,22827,24125,23359,21091,31815,28012,21572,26258,28531,25346,20345,21865]),(601224,[32853,23334,30722,25163,15790,25614,15554,25901,15441,29736,12540,33766,19648,19629,8324,27890,20179,31665,17087,34388,19997,20889,17649,31707,31811,13947]),(611732,[35133,28237,28948,21397,20598,27033,23983,33337,24275,19979,15741,24400,20148,17953,10384,27077,26084,31885,17840,27850,18526,30779,10136,27479,29470,13060]),(619899,[11832,25669,21323,16359,25823,20119,34701,31007,14990,22896,24560,21766,30596,18632,35571,21569,17665,28142,12422,31769,26773,27620,30406,23751,29473,14465]),(588479,[22023,30849,16429,17004,27906,32087,22000,20786,20662,13254,27810,15608,20116,37842,20135,23276,20240,18707,16232,7231,17618,24612,26737,37676,28427,23212])]
private def n3_10 : LNR := [(603125,[25334,22632,24388,23600,26336,24978,30451,23179,23213,19272,21787,19690,16302,20754,23387,20131,23906,20398,21999,25140,24543,21184,23425,28512,22158,26426]),(597288,[10646,21038,29785,6262,13864,23070,15711,19438,30683,22963,33264,17812,18316,27479,26931,28130,35602,33658,24913,31619,27581,19095,22871,24511,10434,21612]),(646152,[32640,25520,14718,31080,30366,25785,20918,16843,36050,33447,31826,19088,22301,13451,31886,30305,15681,33016,26673,14993,31556,19276,22886,30902,20852,14093]),(645027,[23790,20387,24905,18503,32164,38959,27836,19295,23993,33875,23982,31727,33866,24170,24711,18627,16728,18106,26257,20844,30983,34702,8748,20630,13573,33666])]
private def n3_11 : LNR := [(624582,[23014,23183,28051,25414,21605,31140,27660,18135,22539,23332,28225,26155,26979,22058,20468,21582,22236,23088,29623,23956,19838,21635,24147,21871,25491,23157]),(647962,[30115,25974,18810,22949,31269,23603,27367,30135,33439,32663,31557,20967,23951,31527,17401,27811,32429,14759,16035,30204,17038,18741,28997,9023,27887,23311]),(669170,[28493,30674,35610,27770,15128,14001,33901,25767,23656,32476,26588,33439,10511,22354,29813,20165,25247,25062,21659,12709,30607,23891,27600,22907,34716,34426])]
private def n3_12 : LNR := [(606386,[23812,24893,25285,23855,22098,29276,27853,17479,23168,21951,24899,22170,25538,19849,20495,20806,21732,22926,26514,25992,16591,21709,27461,24717,20824,24493]),(605662,[11905,27031,22571,14613,26872,16051,24129,30137,11010,29272,28620,18429,39060,13805,24002,23813,18058,24119,17426,25610,28431,28990,32162,18343,31378,19825])]
private def n3_13 : LNR := [(615742,[24386,21295,29104,26772,23672,22940,29687,23337,20448,20430,28477,22437,23480,21854,20385,27627,23759,25919,24191,24180,17808,24091,24176,23152,17184,24951])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 268435456 24134 15143698856 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 268435456 24134 15143698856 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 268435456 24134 15143698856 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,3,5,6,7,8,9,10,12,13,15,20]
private def cSh4 : LNN := [[11,0,1,1,2,3,4,5,6,7,9,10,7,2],[0,11,0,1,6,2,3,4,5,11,8,9,8,3],[1,0,11,0,5,6,2,3,4,10,7,8,9,4],[1,1,0,11,4,5,6,2,3,9,11,7,10,5],[2,6,5,4,11,0,1,1,0,2,4,5,7,7],[3,2,6,5,0,11,0,1,1,6,3,4,11,8],[4,3,2,6,1,0,11,0,1,5,2,3,10,9],[5,4,3,2,1,1,0,11,0,4,6,2,9,10],[6,5,4,3,0,1,1,0,11,3,5,6,8,11],[7,11,10,9,2,6,5,4,3,11,1,1,2,7],[9,8,7,11,4,3,2,6,5,1,11,0,5,10],[10,9,8,7,5,4,3,2,6,1,0,11,4,9],[7,8,9,10,7,11,10,9,8,2,5,4,11,2],[2,3,4,5,7,8,9,10,11,7,10,9,2,11]]
private def cU4 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,10,20000),(3,9,10,20000),(5,12,13,20000),(5,9,12,20000),(5,9,12,20000),(5,12,13,20000),(5,10,13,20000),(6,11,13,20000),(8,9,13,20000),(8,9,13,20000),(6,11,13,20000),(5,10,13,20000),(8,10,12,20000),(8,10,12,20000),(2,10,11,20000),(2,10,11,20000),(5,12,13,20000),(5,10,13,20000),(8,10,12,20000),(2,11,12,20000),(2,11,12,20000),(5,12,13,20000),(8,10,12,20000),(5,10,13,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(3,9,10,20000),(3,9,10,20000),(5,9,12,20000),(8,9,13,20000),(5,9,12,20000),(8,9,13,20000)],[(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(3,10,11,20000)],[(10,12,13,20000),(10,12,13,20000),(10,12,13,20000),(10,12,13,20000)],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(94211,[3270,3427,3696,4548,3495,2812,3206,3434,4767,3568,3686,3000,3477,3814,3220,4673,4037,3205,5026,3453,3565,3553,3104,3706,3223,3246]),(100186,[5659,5184,1320,3719,4442,4049,4481,2915,3349,5194,4201,2590,3418,4461,5766,1679,2988,2708,5867,3714,1894,4965,2219,3635,3744,6025]),(98391,[2524,4121,2310,4620,2929,2460,2782,5064,1009,4441,2945,4165,3049,4879,5143,6203,3775,2746,2570,5641,3194,4538,4792,3603,4975,3913]),(95332,[2629,4516,2125,4372,3207,2248,2148,5630,1293,3016,3443,4530,2565,5378,5297,5520,3508,2805,2492,5053,2539,3687,4602,3696,4895,4138]),(91874,[4690,1975,469,2611,2967,3648,3590,3155,3186,3323,4055,4014,4905,2081,4169,3908,3211,4008,3858,2340,5618,2584,5244,5773,3570,2922]),(104110,[3099,500,3637,5756,4652,5051,3646,4967,4757,4325,3043,6184,4070,5137,3139,3195,3370,4482,3202,3235,3697,5104,3849,4036,2402,5575]),(102892,[3842,5483,2593,1277,4176,2899,3583,5097,5971,4180,3881,4208,4401,3768,3277,4792,4492,5472,2717,4709,5535,3416,2458,2169,3041,5455]),(98058,[3947,2771,4778,2925,3918,4813,3401,3200,2988,3439,3796,4068,2311,3789,2068,3053,4501,2705,5626,4381,4719,1660,5583,1879,5979,5760]),(91699,[3630,5000,3523,3453,3500,4444,3765,2873,3021,3244,1516,4460,1461,2675,1906,3196,4560,4847,2939,2047,4192,6664,2485,4319,5199,2780]),(97327,[3560,2893,6368,2784,1470,4499,2457,3396,5854,4448,3801,3957,3880,1744,6640,3318,3721,3279,2149,3898,2916,3526,3294,4472,4872,4131]),(100893,[4246,3788,4183,5285,4889,3108,4246,2942,2860,2149,3286,4569,6063,2507,3258,2829,3879,5592,4109,6763,2957,2680,1722,4580,5073,3330]),(111830,[4236,4148,4549,3760,3769,4517,3590,1966,4386,3708,6199,3871,5251,6483,4862,4007,4753,4995,4271,4197,4433,5712,5582,2745,4570,1270]),(103571,[3988,3933,6997,3124,1999,3770,3153,3954,6102,4862,3380,4229,3612,1958,7007,3671,2210,3630,3735,3210,3280,3486,3895,4906,5634,3846]),(94262,[4257,1563,869,2516,3655,3540,5280,4106,3568,2991,4209,3361,3907,2324,5027,3957,2055,4374,4351,2345,6088,2552,5578,5480,3935,2374])]
private def n4_1 : LNR := [(95938,[3593,4577,4372,3959,3169,2940,3605,3670,3982,3864,2359,3121,4507,3538,3265,4259,3187,4211,4903,3640,3179,3627,4227,3538,3125,3521]),(100584,[5817,5647,2601,4287,4129,5738,3908,2400,3220,4340,3742,2112,3331,4309,5617,2471,2004,2213,4622,4716,4012,4754,2306,4249,2129,5910]),(92856,[1039,3968,3325,2822,3511,2519,3605,5026,590,2545,3422,3910,3538,6015,5756,5732,2503,2752,1904,5029,2706,4159,4114,3648,4068,4650]),(88280,[5230,4265,3217,3119,2425,3534,3834,3148,3102,2629,1433,4556,1306,3660,1735,3336,4566,4236,2374,1931,3879,6745,2029,3921,5552,2518]),(92611,[5580,1678,1495,1552,3343,2699,3515,3313,2981,4049,4968,4159,3413,2795,4316,4181,2302,4934,4674,2546,4788,2325,5217,6641,2408,2739]),(108081,[3366,1144,4738,5589,5858,4206,3889,3274,4682,4914,2170,6038,5102,5166,3377,3897,3948,4926,2695,2516,3397,4480,4185,4990,3035,6499]),(106254,[4261,5690,2547,2162,4738,4119,3901,5975,5460,3779,3506,4955,4434,4540,4477,5321,4831,5733,3349,4054,5599,1983,1591,1406,3516,4327]),(100651,[3702,2770,5708,2085,3351,4604,5030,4270,2226,3135,3640,4244,2021,4103,2350,2780,6072,2586,6474,4896,4625,1957,5228,2843,4669,5282]),(86048,[3034,3249,3918,3493,6568,2776,3434,4019,4006,6228,2799,2164,3084,3675,3533,723,4681,2193,2078,3676,4103,2690,4212,2421,2781,510]),(100058,[4820,3665,4678,5874,3163,5812,4980,4744,1797,4177,6298,2922,4463,1157,3658,5582,4074,4756,2358,2572,2748,4255,4046,1496,2767,3196]),(101220,[4415,2849,3799,5375,5140,3517,3612,4509,3253,1503,4313,3189,5483,2457,2744,2572,2995,5316,4086,7532,3202,3322,1795,5298,6024,2920]),(96982,[4318,5199,4564,5590,3146,5352,3800,4665,2855,4108,6379,1887,3634,2415,1961,4365,4513,4904,1125,1382,2321,2731,4574,3300,3530,4364]),(105960,[2350,1788,3544,5945,4788,4253,4687,4965,5720,5504,2893,6062,4183,5429,2101,2996,2899,3853,2893,2730,3141,5089,4535,5001,2695,5916])]
private def n4_2 : LNR := [(91393,[3370,3218,3712,4037,3648,3030,2846,3278,4576,3306,3234,2809,3731,3787,3183,4740,3133,3525,4797,3360,3126,3858,3330,3333,3093,3333]),(102766,[6260,5156,2126,3825,5409,4580,4494,2656,3697,4752,4050,2488,3504,3638,5495,2757,3429,1498,5032,3974,2770,5142,2851,4024,3139,6020]),(98187,[3746,3006,5158,2240,3939,5363,3596,3666,3096,2672,3170,3636,2457,3421,1757,3212,4525,2786,5688,5086,4291,2226,6230,2537,5170,5513]),(90498,[4021,4474,3977,2708,3727,3702,4033,2631,2540,2730,2320,4462,1314,3990,2636,3266,4620,5310,2743,1070,3866,5745,1765,4408,5297,3143]),(93452,[4288,2603,714,2533,2766,4091,4067,3390,2579,3714,3530,4236,5613,2102,4206,3951,3662,4166,4708,2262,5456,2255,4958,5679,3273,2650]),(107180,[3543,1209,4125,5978,4044,4786,3906,5425,4479,4927,3027,5786,4499,5410,2702,3017,3275,4560,3544,3084,3763,5030,4166,4610,2426,5859]),(102022,[4180,5518,3105,1747,3940,3395,4247,5345,5737,3522,3014,4303,4415,4334,3926,4799,3647,5505,2454,4731,6053,2759,2040,1548,2928,4830]),(112115,[3563,4850,4499,4036,3406,4087,3606,1472,4518,3444,6060,4268,5504,6259,4775,3781,5315,5239,4704,3867,4089,5461,5959,2967,4083,2303]),(98476,[4362,2774,6673,2229,1220,4834,1965,4944,5105,4219,4189,4542,4113,2362,5993,3509,3729,2365,3151,4276,3200,3923,2471,4970,4474,2884]),(93512,[4692,3410,4302,4906,3159,4771,4429,4290,2909,4146,6294,1379,3358,1912,3191,4381,4085,5161,1034,2570,1867,3185,4594,2212,3218,4057]),(101846,[3782,3562,4200,5966,4500,3357,4070,4004,3315,1829,4223,3059,5841,2710,2561,2422,3617,4944,4035,7044,3700,2849,1714,5488,5692,3362]),(99864,[3310,5085,2682,1544,3740,1872,3303,4889,5310,3515,4271,3923,5412,3308,3337,3875,5367,4884,2719,4385,6063,4110,2446,1563,2888,6063])]
private def n4_3 : LNR := [(94095,[3238,3179,3791,4618,3636,3535,2987,2717,4304,3857,3503,2893,3677,4168,3642,5015,3653,3638,4483,3573,3868,2981,2727,3643,3202,3567]),(102936,[3586,5568,2972,1015,4498,2785,3754,4862,5945,4315,3760,4377,4368,3447,3401,4940,4576,5291,2695,4840,5593,3666,2637,2170,2497,5378]),(97857,[3405,3004,5416,2063,4634,4920,2983,2858,2586,4237,3597,4835,3050,2944,1946,3669,3769,2732,6091,4151,4165,2573,5675,1861,5396,5297]),(92570,[3119,5134,3364,3548,3468,5699,3446,2994,3113,3451,2013,3829,1586,3076,2360,3414,4306,5267,2856,1899,3944,5763,1893,4422,5762,2844]),(90602,[4533,1922,553,2283,3174,4359,3504,3266,3138,3211,4330,4216,4834,2228,3843,3767,2429,3796,3561,2727,5606,2649,5038,5738,3438,2459]),(104774,[3042,753,3516,5178,4793,3849,3697,5639,4873,4114,3113,5897,4193,5543,3789,2578,3841,5377,4097,2307,2783,4961,4045,4351,2770,5675]),(101589,[3960,3709,4489,4953,4238,2682,4966,4085,2499,3553,4547,4248,5889,1750,2505,3387,2886,5120,4907,6485,2512,4063,1789,4702,5162,2503]),(83010,[3063,2488,3604,3182,5378,2952,3784,3934,3833,5839,2701,1905,3250,3467,3862,758,3760,3564,1638,4164,3036,2984,4213,1755,2844,1052]),(100272,[4326,2848,6929,2841,975,3474,3118,4409,5597,4539,3811,4353,3097,2097,6612,3342,4131,2423,3170,4329,3988,4103,3094,4863,4300,3503]),(106554,[3439,5148,4245,3634,2889,4073,3648,2106,4594,2329,5538,3590,3505,6321,4395,2731,4535,5758,5325,5130,4059,5566,6158,3517,2772,1549]),(98582,[2918,3322,4648,1872,3983,5056,4090,3352,2932,4613,4662,4981,2519,4103,962,3539,4364,2086,6164,4458,3677,1456,5212,2819,5514,5280])]
private def n4_4 : LNR := [(93151,[2878,3526,3690,4584,3430,3489,3423,3177,4835,3118,3663,2994,3687,3795,3210,4835,3503,2775,4463,3537,3784,3569,3058,3581,3228,3319]),(100930,[6300,4959,2425,3135,5139,5013,4996,3033,3837,3790,3074,2099,3747,4062,5459,2986,2770,1892,4887,4250,2056,5310,3123,4055,2959,5574]),(97778,[2102,4508,2999,4477,3521,2313,2747,5006,1001,4051,3047,3964,2975,4706,5204,5844,3149,2599,2201,5254,3684,4420,5094,4155,4508,4249]),(98877,[2063,4474,2694,4398,3551,2220,3011,4798,1351,3749,2948,4486,2460,5028,5636,5857,3008,2981,2743,5658,3393,4154,4978,4226,4732,4280]),(103101,[6178,4862,2671,3520,5320,4669,4978,3039,3459,4232,3341,1999,4321,3553,5600,3085,3790,1438,4842,3828,2909,5839,2890,4013,3016,5709]),(93824,[4970,2290,1064,2561,3183,4148,3853,2739,2652,4147,3663,4405,4862,2816,4557,4346,2704,4233,4177,2377,5974,1843,4757,5601,3364,2538]),(106243,[3853,5763,3038,1398,4716,2843,4605,6148,6284,3969,4405,3916,4290,3645,3144,5038,3552,5084,2861,4321,5947,3782,2746,2473,3417,5005]),(97746,[3741,2784,5138,2161,3857,4819,3829,3957,2635,3345,4296,4213,2571,3782,1275,3259,4332,2170,5935,4359,4238,2302,5585,2300,5403,5460]),(102695,[4048,3172,6407,3156,1549,4109,3095,5497,5038,4262,4715,4757,3088,2915,7464,2812,4023,3085,4031,3358,4025,3136,2223,4604,5096,3030]),(96644,[2696,3962,6285,2294,1554,4278,1748,4463,5285,3897,4897,4870,3578,2129,6896,2221,3230,3184,3881,2905,2669,3416,2761,4806,4885,3854])]
private def n4_5 : LNR := [(94003,[2761,3182,3706,4128,3604,3349,3363,2995,4574,3524,3548,2444,3965,3722,3515,4909,4371,3619,4660,3236,3339,3502,3112,3769,3343,3763]),(101501,[5660,5335,2291,3552,4642,5348,5012,3336,3533,3984,3570,2084,4128,4237,5233,2575,3035,1398,5089,3965,2682,5308,2889,3981,2973,5661]),(98459,[1911,4472,2986,3793,3941,2200,2925,5467,1090,3504,2913,3717,3302,4903,5454,6194,3167,3103,2678,4592,2757,4620,5444,4129,4828,4369]),(95230,[1521,3862,2147,4041,2978,2353,3570,4338,925,4534,3353,3722,2512,5129,5662,5384,3642,3719,2136,5529,2935,3659,4499,3659,4773,4648]),(94207,[3974,5501,3623,3502,3162,5315,3602,3468,3007,3427,2297,3219,1944,4242,1417,3581,3978,5024,2705,1393,4135,5543,2344,4856,6139,2809]),(107383,[3214,1393,4093,5572,4352,4859,4421,5615,5190,4774,2047,5753,4583,5239,3408,3080,3336,5158,3727,2634,3037,4640,4518,4438,2749,5553]),(107678,[4001,5840,2786,1734,5092,3461,4362,5945,6027,4738,4164,4344,4158,3444,2806,5611,4511,4728,3014,5058,5827,3119,2335,2887,3088,4598]),(87097,[3224,3871,4191,3735,6163,3139,3308,4743,4297,5589,2149,2418,3224,3795,3442,1325,4019,2004,2157,3816,3693,2671,4384,3057,2376,307]),(94696,[4319,5093,4480,5971,2869,5105,4836,4551,1896,3266,6098,3537,3782,958,3185,4593,4031,4299,2413,2337,2409,3117,4610,2018,1186,3737])]
private def n4_6 : LNR := [(93229,[3045,3202,3825,4454,3573,3084,3390,3226,4693,3151,3453,2414,3349,3665,3393,4761,3621,3549,4754,3564,3787,3568,3214,3795,3077,3622]),(101765,[6008,5209,2243,3886,5281,4798,4335,2826,3705,4027,3434,2682,3901,3642,5515,2556,3156,1418,5047,4030,2972,5578,3094,3839,2934,5649]),(98922,[1658,4387,3301,3583,3837,2508,3542,5225,642,3938,2896,3491,3620,5108,5338,6582,3476,2887,2595,5063,3108,4395,4739,4327,4561,4115]),(97890,[3607,2666,5491,2116,4216,4956,4046,3777,2652,2731,3333,4181,2351,3354,2347,3035,4142,2904,6083,4638,4737,2381,5830,1891,5117,5308]),(93513,[4340,2809,1118,2427,3047,3927,4187,3110,3192,3156,3585,4138,5261,2209,4133,3786,2534,4083,3962,2085,5812,2595,5841,6246,3152,2778]),(105761,[3679,1198,3669,5799,3805,4441,3615,5423,5195,4898,3060,5646,4726,5940,2452,3016,2616,4489,3345,2541,3576,4789,4314,4354,3265,5910]),(112121,[4720,4014,4636,4259,3075,3338,4190,1758,4734,3705,6037,3928,3824,6293,4043,3716,5049,4613,3975,5013,5313,6631,6346,3551,3621,1739]),(101469,[3723,3287,3864,5917,5142,3272,4160,3949,2913,2601,5195,4241,5275,2424,2634,2127,3074,4275,3920,7444,4006,3481,1383,4885,5509,2768])]
private def n4_7 : LNR := [(93039,[3027,3467,3943,4290,3642,3239,3318,2877,4695,3212,3590,3189,3577,4025,3285,5014,3330,3209,4629,3339,3512,3416,3025,3605,3020,3564]),(101480,[5353,4958,1749,3956,4948,4450,5097,2960,3846,3710,3615,2107,4029,3672,6194,2477,3955,1687,5122,3267,2863,5184,2769,3584,3849,6079]),(105358,[4516,5758,2785,1214,4700,3694,3262,6061,6049,3955,4364,4430,3908,4038,3246,5169,4439,5199,2987,4930,4944,3165,2511,2588,2879,4567]),(90817,[3588,4351,3627,3008,3691,4538,4521,2854,2842,2679,1879,5244,1434,3084,2216,3620,4758,3976,2716,1772,4521,6627,1982,3832,5041,2416]),(93374,[4960,2160,1045,2388,2980,4454,4437,3409,2764,3512,3846,4468,4720,2628,3968,4705,3460,3654,4072,2440,5207,1857,5173,6109,2786,2172]),(102576,[4541,3246,5000,4543,6154,2586,4615,2707,2798,2136,4282,4659,5526,3192,3204,3414,4404,4947,3371,6464,2337,2809,1745,5572,5055,3269]),(108413,[3965,4934,4183,3709,2927,5007,3757,1556,5091,2754,5364,3675,4933,6818,4281,3144,4370,5368,3875,5025,3073,5219,6581,3112,3859,1833])]
private def n4_8 : LNR := [(93083,[2950,3442,3501,4066,3016,3895,3637,3260,4807,3575,3437,2856,3608,3937,2937,4758,3951,3394,4495,4076,2797,3495,3081,3795,2936,3381]),(106591,[3541,286,4424,5337,4699,4410,4051,5412,4255,5337,3403,5102,5026,5394,2737,3728,3417,4131,3205,2572,4061,5310,3687,4432,2853,5781]),(97940,[3476,2896,5893,1658,3583,5179,4108,4233,2498,2858,3621,2310,3453,4115,1727,3000,4253,3077,5372,3890,4208,2279,5754,3053,5491,5955]),(96675,[3773,5302,3770,4216,4112,4693,2978,3024,3395,3682,2365,3587,597,3349,1846,3752,3861,5130,3427,1932,5114,6018,2575,5356,5715,3106]),(98147,[4341,4806,5037,5801,3428,4571,4857,4588,2056,3919,6259,3217,3773,588,3493,5104,4105,4673,2831,1826,2802,3624,4668,2158,1802,3820]),(85127,[2894,4305,4263,3594,6581,2897,2539,4049,3719,5541,2158,2631,3676,3646,3546,1076,4046,2220,2223,3296,3916,2353,4535,2852,2125,446])]
private def n4_9 : LNR := [(91838,[2410,3302,3491,4121,3457,3650,3669,3046,4578,3049,4232,3145,3135,3928,3350,4481,3240,3104,4419,3684,3851,3594,2765,3637,2984,3516]),(98404,[1373,4681,3181,4060,4635,1747,2753,5087,1676,3806,3249,3887,3396,4532,5379,5976,2350,2603,2366,4174,3247,4484,5550,4088,5838,4286]),(97390,[1177,5059,2453,4476,3415,2656,3205,4628,1727,3779,2720,4792,3294,4169,4869,5699,3720,2433,2081,5325,2973,4149,5742,4072,4540,4237]),(88853,[5586,1730,927,1301,3457,3335,3307,2759,3142,3060,4577,4262,4242,2809,3796,3953,2745,3967,3268,2333,4528,2146,5409,6501,2985,2728]),(101152,[4333,3223,5951,3556,370,4063,4009,4904,5812,3506,3682,4794,3116,3371,6654,2760,5763,1923,2779,3941,3238,2821,2624,5786,4567,3606])]
private def n4_10 : LNR := [(95025,[2852,3656,3540,4568,3498,3110,3474,3345,5169,3216,3829,2790,3472,3241,3224,4412,4759,3345,4180,3384,3245,3502,3782,4167,3513,3752]),(102191,[5229,5661,1505,3970,4807,4341,4353,2507,3600,4625,4646,3092,3715,3475,5629,1703,3819,2120,5268,3557,2520,5302,2795,4056,3454,6442]),(99896,[3101,3728,5036,2507,3635,4088,4632,3525,2367,4884,4575,4694,1927,3638,1294,2734,4547,2187,6465,4657,4722,1565,5351,3054,5149,5834]),(108679,[3673,4883,5222,3657,3020,3404,4323,1497,3973,3454,6045,3880,2957,6835,4552,3288,4013,5735,5454,5256,4681,5462,5489,4277,1967,1682])]
private def n4_11 : LNR := [(91999,[2287,3353,3535,4189,3941,3594,3799,3097,4846,2869,3957,3559,3699,3429,3717,4364,3377,3092,4407,3061,3439,3536,2980,3104,3440,3328]),(101995,[4193,6513,3311,2123,4223,4662,2921,4988,5171,4035,4139,5287,4650,3813,3013,4743,2531,4505,2496,5337,5814,2766,2126,2192,1661,4782]),(99745,[4918,3931,5516,5102,5381,2140,5117,1880,2447,1658,3068,4821,5872,3562,3548,3407,3059,5119,3079,5716,2610,1812,1661,5582,4667,4072])]
private def n4_12 : LNR := [(91886,[3414,3683,3692,4244,2761,2591,3892,3002,4123,3231,3476,3875,4644,4515,3426,3987,3623,2992,3984,2796,3442,3139,3130,2877,3613,3734]),(87635,[4758,752,552,1891,2238,3780,4916,1963,2671,4721,3514,3513,3586,2815,4826,3670,2768,5353,2718,3628,4338,2449,4916,4220,3841,3238])]
private def n4_13 : LNR := [(96507,[4984,3290,4027,4612,3105,2810,2875,3755,4187,4197,3716,3241,3921,4197,3274,4504,3080,3498,4405,3173,3866,3713,3400,2977,4254,3446])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 9437184 3766 368751656 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 9437184 3766 368751656 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 9437184 3766 368751656 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,3,4,5,6,7,8,9,10,11,12,15,20]
private def cSh5 : LNN := [[11,0,1,0,2,3,4,5,6,7,8,9,7,2],[0,11,1,1,6,2,3,4,5,11,7,8,8,3],[1,1,11,0,4,5,6,2,3,9,10,11,10,5],[0,1,0,11,3,4,5,6,2,8,9,10,11,6],[2,6,4,3,11,0,1,1,0,2,3,4,7,7],[3,2,5,4,0,11,0,1,1,6,2,3,11,8],[4,3,6,5,1,0,11,0,1,5,6,2,10,9],[5,4,2,6,1,1,0,11,0,4,5,6,9,10],[6,5,3,2,0,1,1,0,11,3,4,5,8,11],[7,11,9,8,2,6,5,4,3,11,0,1,2,7],[8,7,10,9,3,2,6,5,4,0,11,0,6,11],[9,8,11,10,4,3,2,6,5,1,0,11,5,10],[7,8,10,11,7,11,10,9,8,2,6,5,11,2],[2,3,5,6,7,8,9,10,11,7,11,10,2,11]]
private def cU5 : LU1 := [[(1,9,10,20000),(1,9,10,20000),(2,9,11,20000),(2,9,11,20000),(1,9,10,20000),(1,9,10,20000),(1,10,12,20000),(1,10,12,20000),(1,10,12,20000),(1,10,12,20000),(2,9,11,20000),(2,9,11,20000)],[(3,9,11,20000),(2,9,11,20000),(2,9,11,20000),(3,9,11,20000),(4,10,13,20000),(5,11,13,20000),(8,9,13,20000),(4,10,13,20000),(8,9,13,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(4,10,12,20000),(4,10,12,20000),(4,10,13,20000),(4,10,12,20000),(9,10,13,20000),(9,10,13,20000),(4,10,12,20000),(4,10,13,20000),(3,9,11,20000),(3,9,11,20000),(5,11,13,20000),(8,11,12,20000),(8,11,12,20000),(5,11,13,20000),(2,9,11,20000),(2,9,11,20000),(8,9,13,20000),(9,10,13,20000),(9,10,13,20000),(8,9,13,20000)],[(3,10,11,20000),(3,10,11,20000),(3,10,11,20000),(3,10,11,20000)],[(10,12,13,20000),(10,12,13,20000),(10,12,13,20000),(10,12,13,20000)],[],[],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(151337,[4763,4785,4658,4651,5528,5112,4608,4651,4537,4192,5499,4212,4772,4101,4691,4975,4661,4235,5165,5695,4596,3913,6833,4634,4892,4274,4575,5943,2773,3942,4429,5042]),(137414,[5427,3652,5262,3101,3575,4436,6023,3524,1549,5055,4021,2633,3132,7086,4104,5972,2626,4818,3027,3967,1993,2630,4229,4732,3331,1637,6592,7038,5823,6239,6354,3826]),(136478,[1321,4531,2716,5345,4537,3831,3862,5915,7886,3418,2488,6033,2916,3776,2882,4511,2319,5495,2221,2720,4552,3754,6994,6385,4334,5817,4066,4917,5438,4735,3812,2951]),(145576,[3679,4129,7011,3264,5197,3328,5723,4765,1739,4167,4816,3221,3326,6586,5888,6183,3055,4763,3279,5210,2878,4069,3956,4845,3118,2458,8128,6608,6630,4316,6367,2874]),(156140,[5033,5927,5530,6923,2783,1889,5820,4792,4778,4101,4412,6416,7267,6018,2795,4832,3467,3195,7287,4993,6944,5228,2494,6633,3164,5742,4695,6802,3254,4825,3882,4219]),(156702,[6478,7658,2845,3666,6746,4432,5322,5185,4317,6505,7406,4634,2014,2965,1251,5006,5507,5004,4816,4584,5103,4593,3018,5317,5417,5539,5195,4523,6842,2802,6342,5670]),(135996,[4451,2827,2544,4357,4560,3930,6207,4425,2350,4939,5066,4821,5567,1657,6783,5583,4437,2820,5731,2420,4280,6024,3563,5282,6431,3042,730,4632,5301,4596,3794,2846]),(146127,[4803,4635,3220,1832,2979,5931,4089,3801,3960,4934,3359,4654,6108,2010,6428,2687,3680,7251,6321,6543,5693,3232,2850,4849,4735,6203,7247,3355,2833,6713,4711,4481]),(140911,[5323,3823,4064,3848,5711,4185,3389,4144,4297,3307,3050,6080,5559,8098,3947,3818,5627,5551,6106,5876,5091,2914,5475,2347,3995,2588,2482,1458,6174,2189,6116,4279]),(167617,[7189,5408,6712,4085,6438,4982,4526,4516,5859,4502,4951,7768,5774,6364,7043,7399,5065,7743,1188,5253,3899,5425,3311,6236,6329,5773,3200,4090,3053,4642,3907,4987]),(148631,[5188,5191,4316,7542,4614,5412,4039,6243,6621,4186,5200,1410,5016,4493,5360,7678,4134,5191,5986,1273,5081,3646,3288,2227,4785,3018,6986,2148,4165,5036,2642,6516]),(152991,[5020,1788,6044,7059,5383,4637,6963,3943,4112,6153,7377,5668,3534,5433,4256,618,4076,4347,4390,5024,2732,6809,5817,3139,3014,6485,4858,3307,4714,6651,3452,6188]),(169621,[5021,7397,6935,5632,6779,5672,5704,4714,3947,7726,2790,7146,6332,6423,7040,6839,5831,5946,2338,4566,3432,3639,4679,6133,6458,5870,2272,3707,4000,5727,3138,5788]),(158954,[6334,7295,6572,5535,2262,2225,7433,5247,4426,2263,2587,6192,5412,5869,3721,4490,3609,1732,6321,5334,7498,5336,3781,5448,3736,6857,4837,6115,3697,5872,4934,5984])]
private def n5_1 : LNR := [(151308,[5807,4904,4219,5437,5360,4834,4362,4684,3892,4513,4010,3480,3633,4348,4754,4123,4667,4780,5165,5338,4885,4975,6671,5120,5606,4350,4531,4734,4840,4996,3149,5141]),(132788,[1943,5390,3198,3988,3998,2983,4348,7225,7409,2781,3848,5618,4167,3519,3355,3825,2230,5630,2330,2109,2575,2575,6889,5294,3821,6014,3317,4317,5092,3759,3554,5687]),(134655,[1436,5170,2755,5581,3292,3485,3483,5962,7452,4048,3852,5527,2554,4188,3749,5014,2316,5684,2218,3498,4007,3108,6677,7091,2675,5323,3163,4006,5051,4779,4419,3092]),(151987,[4670,3701,3137,3942,5838,4660,3713,5142,5205,3051,4440,5526,6303,8906,2223,3587,4926,5920,6166,6733,5611,3283,5320,2518,6647,2307,2401,3756,5633,3287,8088,5347]),(160519,[6285,6402,7007,4823,1756,2037,5890,4141,5059,4832,3273,5099,6150,5922,4091,5595,1753,3748,8483,4345,6749,7074,5137,4674,3615,7904,4770,6315,4961,3816,4621,4192]),(159329,[4924,7163,2421,2063,6595,4348,6584,4137,4066,7520,6841,5383,3239,4236,1988,4627,7213,3715,4987,3343,5948,4876,4188,7040,5430,6048,7003,2952,6078,2832,5878,5663]),(138625,[5311,1807,3177,5411,4482,2726,5059,3709,4648,5121,4413,6306,5510,842,7464,5088,4590,1395,5069,2921,5099,3840,3274,4603,7287,2274,2539,5432,6061,3956,5267,3944]),(143806,[4858,5374,3735,2852,1330,7053,4363,6260,4411,4508,4975,5462,3742,3850,7048,1849,3439,6916,5494,7443,5526,3253,1238,4737,5936,4882,6441,3490,3829,4386,2855,2271]),(144356,[3781,5741,7152,3641,4219,2852,2332,7544,5609,5477,3206,2040,4075,4334,4206,4378,8327,4287,5380,3940,2536,7473,4009,3714,5504,2776,4713,5425,651,4630,6656,3748]),(176549,[6441,5960,8026,5545,7190,5613,4994,5419,3903,6591,3070,8323,6562,7096,7425,7174,6152,6573,1815,4519,4660,2956,4169,6142,6396,7271,2940,4458,4129,6293,3567,5177]),(141533,[2407,6839,3435,7521,5980,5303,2959,2152,4826,2684,6042,2454,5456,5632,5407,7890,3515,3766,5383,2570,4801,5564,2243,1200,4499,5479,6278,2230,4216,4705,2300,5797]),(150940,[3211,5612,4606,6746,6667,6176,3357,3833,5966,4117,5372,2797,5162,4313,5627,7464,4315,5980,6631,2698,6663,3382,2321,2990,3027,3050,6688,3729,3737,4168,3210,7325]),(148441,[5606,5495,3971,2809,6353,3954,5556,3072,3721,6286,7093,5669,1072,1869,165,5974,7671,4565,4381,5512,6007,4642,2475,5496,3770,6308,4923,5201,5723,3179,4697,5226])]
private def n5_2 : LNR := [(157204,[5455,5829,4348,5412,4826,4933,4476,3974,5028,4101,5387,4589,4314,4227,5668,5451,5155,4502,5120,6226,3783,4153,6502,4603,5424,5011,4114,5603,4960,4975,4498,4557]),(144327,[3800,4244,5717,1732,5230,4221,5980,4627,2497,4431,5330,3182,3231,6676,4479,6385,3218,4501,3325,5356,3453,3962,4664,5155,2939,1683,7878,7362,6394,5385,4061,3229]),(143514,[4002,2512,2054,2879,4597,4575,7518,3914,4413,4810,4587,5583,4924,2335,7643,5760,4412,2568,4971,2567,5754,6373,3280,4306,6551,3183,1920,5572,5348,5507,5127,3969]),(135556,[5245,4614,3426,2337,2259,5981,2750,3647,4277,4942,3991,4493,5310,1909,5520,1748,3210,4376,4272,7889,5556,2871,2538,4208,5291,5879,6909,2906,3151,5494,4073,4484]),(144337,[5143,2784,3967,3487,5460,3732,2760,4631,3490,1778,3755,7072,4749,7863,4123,3065,6336,5174,7585,4695,5116,3146,5090,2854,4902,4099,3554,3202,6500,3255,6233,4737]),(156877,[6247,6350,4447,6136,3431,2470,6292,5623,4507,4883,2985,5572,7113,6577,2984,5550,2401,3085,6546,6251,7321,5836,4145,5519,2377,5596,3798,6921,2435,4579,4801,4099]),(155916,[6069,7021,4463,3185,6136,4016,5273,4614,4157,7401,6754,6226,1747,1762,1603,4874,6289,5396,5205,3981,6722,4440,4259,5467,3802,4273,5388,4550,6283,2920,5804,5836]),(150958,[4683,2573,5932,7624,5682,5607,8030,4662,4154,5246,7749,5205,3615,4993,3569,1092,3114,4616,3962,5618,1647,7051,4612,2225,3984,5661,4273,2871,4374,5644,5085,5805]),(155918,[3873,3537,5314,4476,2959,6250,2019,5194,3490,4618,6724,1341,7954,4275,4642,4985,5809,5179,2856,4631,7415,7852,6809,6333,3799,5522,3827,3440,6429,5119,6306,2941]),(148922,[4984,5014,5873,3897,4722,3233,2090,4597,6561,3607,4193,5145,2852,5540,5347,4601,6399,5661,4209,4633,2398,8591,3179,6553,6153,2684,5574,4811,0,4191,6489,5141]),(155278,[6057,5007,6429,4617,3359,7351,2681,7245,3802,3739,6088,1422,8665,3854,3702,3969,5949,3827,3596,3579,4500,6289,5422,6271,3225,4531,3665,4338,6834,4386,6126,4753]),(146601,[4877,5021,4196,3631,3589,6708,1886,5651,2558,5444,3070,5686,6162,1357,5003,2613,2803,6679,6363,6645,5242,2345,3070,4521,5615,4904,7720,4188,4079,6945,3280,4750])]
private def n5_3 : LNR := [(155158,[4854,5410,4517,6162,4318,5074,4400,4525,3593,4413,5065,4512,3898,4128,5374,4582,5449,4309,5714,5835,4879,3988,6563,5404,5086,4258,4628,5534,4625,4273,4492,5296]),(146419,[6540,7054,5443,3378,7138,4256,6292,3822,4629,5293,6037,4298,1823,1970,563,3987,5726,4647,3404,3716,7111,3788,3128,4803,4969,5191,4448,4262,5459,2816,5049,5379]),(147245,[5302,2685,3014,4118,5332,2417,7380,5759,5413,4241,4828,5280,5795,1629,7431,5439,4634,3561,6172,4152,5017,4692,2725,5175,6520,2073,1567,4855,6359,5911,3765,4004]),(145972,[6343,5417,2667,2638,3445,5946,2980,5051,4371,5617,4373,4660,5141,2870,6301,2026,1794,7217,4454,7219,5832,3788,2968,3758,6610,5614,6283,4635,2747,4798,5164,3245]),(141996,[4729,3350,3720,3964,5528,4772,4573,3236,3458,1677,3957,6319,6230,7776,2595,3427,5416,6598,6447,3683,4903,3482,6372,2264,6351,2925,3667,2393,4669,3264,6659,3592]),(155754,[5285,5867,4329,7658,2907,2075,7083,5235,4411,5213,2845,5539,7139,6463,3305,3754,3415,3155,6036,5004,7468,6660,3062,4603,3032,6254,5410,6530,3312,4098,4701,3906]),(141812,[2582,5964,4878,6651,6782,3454,1606,3183,4967,3584,5824,1421,5273,5711,6464,6301,3600,3407,4804,3887,5636,4560,3164,1926,5109,5950,6044,2212,5375,4132,1808,5553]),(154096,[5408,3064,5233,6353,6218,6256,5413,3237,5470,3522,5751,6838,4494,4375,4542,2710,2221,3987,4106,6159,1467,8931,3974,7161,3968,3287,5544,2274,3444,5710,5249,7730]),(156852,[5480,3649,5566,3646,2448,6543,2926,6534,4391,4155,6871,468,8148,3551,3275,5949,6044,4980,3772,3448,5992,6745,6260,6138,3571,5045,3477,3818,6134,6408,6657,4763]),(141462,[3515,4889,6006,3642,5191,4227,2673,4853,5964,6066,2057,3841,3749,4160,4547,2240,8497,4363,5570,3307,2483,6914,4458,3793,5005,4061,4737,6524,1320,5025,4600,3185]),(145983,[5585,2207,3347,3299,5406,5222,3497,3833,4186,3231,2547,7583,3969,8144,3357,4484,6155,5032,6818,4504,6821,3736,6541,2007,5200,3455,3714,1826,5154,4535,6870,3718])]
private def n5_4 : LNR := [(153728,[5099,4771,4179,5248,5001,5350,5092,3369,4958,3741,5043,4893,5028,3865,5147,4694,5476,4439,5000,5418,3674,4146,6487,4899,4646,5144,5106,6158,4033,3751,4713,5160]),(143995,[4801,3815,5762,2646,4955,3406,5621,4987,2184,4589,4137,2800,4791,6026,3562,6313,2968,4670,2918,5010,2465,3459,4496,4969,4750,2134,7894,7243,6959,5521,3466,4678]),(135763,[2491,4327,2302,6031,3925,2113,4024,5990,6574,3921,3869,6110,3016,4026,4183,4616,2316,6169,1782,2914,3059,2847,6160,6429,3219,6132,4040,3518,5167,4786,5516,4191]),(136817,[873,4853,3080,5191,3849,2920,4622,6499,5835,3261,2069,4736,2505,3717,4695,5301,2744,5851,3075,4463,2885,4255,5844,6672,2992,7144,3679,3060,5389,3938,5721,5099]),(142806,[3878,3732,5942,3280,5787,3778,5010,4375,1716,4785,4354,3014,4920,6446,3845,6378,2511,4143,2500,5136,3697,3325,4616,5004,4869,2264,7897,7216,6148,4681,4684,2875]),(160527,[5691,7438,5473,5674,2016,1785,7152,4389,6752,6238,3545,5626,7364,6836,3381,4895,3588,2753,6403,5576,6799,5168,4098,5448,3506,5437,5237,5748,3764,4395,4057,4295]),(153437,[4903,6065,3053,4549,7474,5104,4547,4546,3577,7720,6205,6116,2064,2530,1088,5631,6274,5193,5046,4052,6588,4583,2694,5851,3994,4718,5131,4983,5991,2529,4432,6206]),(147146,[4811,2416,3122,3730,6456,3595,7090,3480,5778,5634,3576,3453,4535,2492,8587,4373,4390,3648,6395,3370,5867,5953,3623,5375,5578,2717,1535,5050,6372,5018,5068,4059]),(171491,[6280,3895,7596,5155,6680,6003,4116,6103,4711,6477,3519,6722,4472,7258,7577,7108,5904,5758,3139,4575,4314,2939,3578,5617,6147,7824,3007,5190,4594,5467,4014,5752]),(161216,[6598,5298,6621,4914,5736,4828,6036,5678,3433,5574,4187,5721,4984,6742,6668,7195,6345,7786,2202,5068,4017,4292,4425,4915,5847,6352,1590,3756,3158,4924,1396,4930])]
private def n5_5 : LNR := [(155008,[5066,4346,4089,4954,4333,5082,5055,4090,5470,4905,5197,4195,4466,4285,5618,5361,5741,4594,5509,5120,3879,3521,6724,4555,4702,4983,5124,5795,3855,4122,4946,5326]),(142755,[3345,3251,5553,3139,4529,3629,5980,3656,2131,5081,3965,2654,3708,6499,3504,6754,3640,4926,2716,5959,2967,3756,4015,4005,4946,2980,7258,7355,6701,6274,4635,3244]),(133178,[748,3935,3211,5273,4637,3060,3097,5881,6444,3133,4061,4991,2855,3564,3397,4890,2198,5194,2223,3854,4634,3441,6963,6694,3919,6489,3313,3998,4686,4730,3825,3840]),(138259,[2390,4639,3711,4940,4657,2318,4595,6664,6635,2291,3136,5904,3113,3356,3738,4529,2181,6035,2635,2424,3891,2785,6656,6271,4358,6682,4074,3824,4673,5384,5341,4429]),(147359,[3582,4502,3731,3625,4223,5188,3212,4986,3313,3633,3197,7150,6308,7969,3263,4403,5720,4845,6636,5540,4248,2819,5093,3052,5882,2986,2387,2636,6054,3690,6528,6958]),(154201,[6258,4312,4705,5082,1757,2269,6246,4142,6322,5979,3453,5789,6354,6945,2987,4516,2690,2790,6158,4242,7408,6212,4191,5147,3265,6682,4806,6858,3884,4246,3083,5423]),(148641,[4595,5903,4290,2497,6602,4752,5688,3153,3747,6158,7978,5739,2668,2388,1113,5439,6435,4941,4695,3825,5475,4867,2716,5397,3730,6698,4090,4886,5850,1759,5519,5048]),(143414,[3181,5155,5811,5060,3988,3793,1486,5964,5261,4834,2840,4430,1881,4674,4268,3643,8450,3361,4176,4358,4194,7838,3353,4039,6175,3452,4969,6820,1707,5241,5205,3807]),(141976,[3140,6622,3458,7610,5579,5260,3443,3004,5120,3219,6463,1649,4824,5311,4938,7771,3741,4233,5654,2932,5130,5071,2546,2010,4757,3984,5842,1827,3132,5533,2757,5416])]
private def n5_6 : LNR := [(156161,[4816,4525,4891,5250,5048,4861,4451,3631,4875,4384,5721,4476,4806,3545,5395,5682,5265,4487,5592,6017,4448,3685,6776,5095,4473,5033,4902,5187,4194,4773,5168,4709]),(143927,[5554,3662,6990,2490,4968,3815,5880,3601,2355,2651,3239,3714,3654,6070,4532,6625,2707,4441,2825,5516,2174,4585,3746,5746,4403,2734,8293,6597,6081,5474,4743,4062]),(140417,[1818,4377,2276,5015,5056,3391,4158,7676,6822,4162,3084,4746,3684,4002,3595,5254,1959,5818,2868,2948,3713,3567,7064,6588,4461,6802,4589,3180,4334,4768,5235,3407]),(136494,[5139,4202,2381,2322,2105,6796,2224,3547,4589,5326,5007,4321,4818,3518,5210,1331,3226,5523,4714,7179,4843,2551,1903,5336,5983,6094,5894,4447,3063,5699,2905,4298]),(143791,[5642,2855,2778,3246,5220,5053,3957,5202,4899,3325,2634,5510,4645,8078,3327,5349,5848,4914,6725,7560,4116,3908,4874,2109,3631,3174,2082,1875,6561,3499,6491,4704]),(152870,[5273,5532,6240,6457,2171,1861,7156,3967,5421,4245,3250,4229,7000,6624,3044,3802,3603,3298,7242,5272,7139,4932,3942,6882,3169,6337,4463,5992,3505,3572,2798,4452]),(159209,[5564,4747,5957,4503,2866,6307,3741,5176,5619,3505,5732,2581,8120,3960,3695,3900,6416,5569,1364,4378,7173,7113,5593,4091,3285,4783,3739,5104,7847,6453,6466,3862]),(154862,[3661,1968,6901,5911,5414,6578,6990,6818,5712,5653,8394,6519,4228,4918,4222,2412,2324,3466,3982,5896,3688,6980,5550,2505,4543,3137,5100,2618,3875,4927,3955,6017])]
private def n5_7 : LNR := [(155556,[4921,4637,4560,5031,4609,5245,5902,4767,5180,4385,4982,3291,4800,4325,4807,4943,5697,4507,4848,5841,4461,3321,6305,4436,5430,5194,4709,5751,4467,4054,4361,5789]),(141589,[4725,3305,5716,2869,4855,2892,4584,3751,1320,4520,5521,3507,4335,6601,4644,6196,2843,4231,3266,4729,2144,2989,4581,5379,3880,2721,8029,6991,6060,5888,4823,3694]),(143481,[5254,2968,2793,4153,5962,3743,6340,3351,5743,5386,3955,4737,5031,1973,8041,3686,3546,2911,5712,2670,4592,5220,3576,4093,5874,2699,1455,6505,6995,5437,5031,4049]),(140161,[4869,4295,3355,3999,1988,5886,4324,4543,3854,5386,4334,4822,5528,2378,4998,1804,3972,8589,5422,7561,4651,3906,2305,3973,5617,5552,6277,3803,3472,4429,2564,1705]),(141107,[4434,4797,3811,3532,6074,4912,3203,3491,3691,4944,2509,6010,6671,8106,2239,3225,4649,4708,5316,6170,4479,2883,5903,2813,5874,2259,1810,2138,5249,3429,6496,5282]),(159710,[3876,2602,6842,5135,5971,5935,7039,6808,5614,5660,8561,7166,4029,4071,3260,2599,2787,3558,4791,6038,3900,7210,5607,3040,4642,4158,5459,2459,4589,6476,3788,6040]),(159046,[6388,4495,5185,5185,2690,5823,2587,5548,5354,3645,6583,2581,8389,4111,3698,4444,6371,5391,1149,4059,6413,7388,5751,4314,3132,4448,4347,4597,7392,6355,6952,4281])]
private def n5_8 : LNR := [(155146,[4845,5000,4445,4934,4866,5561,5663,4682,4844,3578,5093,4586,4945,3865,5290,5131,5709,4346,5609,5406,3935,4119,6542,4096,4663,5256,5144,5907,4025,3849,4918,4294]),(153342,[6560,5924,2907,3313,6887,3078,4782,4871,4281,6849,5462,5529,2208,2459,1398,5988,7521,5139,4719,4601,5384,5554,3002,4635,4180,6717,5901,4313,6999,2916,4514,4751]),(142821,[3403,4206,3653,3731,6126,1959,6822,4774,5332,4697,4794,4413,5937,1590,8285,4810,4091,2656,3749,5147,5382,5662,2951,3726,6064,2443,1610,5148,6205,4528,3885,5042]),(137477,[5155,4104,1990,3894,2521,6839,2593,4035,3568,4158,4535,5131,5250,2081,5292,2132,3486,7123,4965,7355,5290,3030,2043,5280,4575,4153,6387,4573,3337,5175,2736,4691]),(147702,[2454,5935,5293,6194,6570,6513,4284,1837,6616,3451,5335,1477,3969,5465,5565,6358,4203,3995,6412,2137,5523,3562,2170,2736,4650,5648,6448,2244,4893,5755,4153,5857]),(132843,[3901,4452,6959,4520,4008,3145,2674,3943,5347,5711,3089,2977,3267,4044,4657,2139,8572,3685,3421,2767,2968,6027,4417,4877,4984,2958,4860,4756,504,4468,4814,3932])]
private def n5_9 : LNR := [(153829,[4489,3820,4531,4580,4093,4990,5582,4278,5002,4049,5140,4631,4753,4246,5633,4950,6247,4045,4541,4137,4927,3734,6148,4814,4811,5616,5764,5154,3945,4173,4999,6007]),(139838,[4796,4110,5400,3575,4178,4115,5804,2456,1925,5000,3923,2904,2797,6379,3624,6588,3219,3173,2975,5041,2551,2950,4441,5976,5370,1848,7262,6668,6206,6494,4227,3863]),(133638,[2535,4703,1958,5461,4558,3752,4257,6743,7194,3431,3249,5355,3052,3691,2859,4606,1700,5830,2671,1963,3374,3333,7008,6370,2896,4683,3950,4974,4779,4682,4312,3709]),(151307,[5304,3789,5202,6940,2342,3744,5927,3200,5534,6054,2915,5631,5658,6824,3585,6073,3018,2506,6605,6207,7860,5998,4021,6242,1634,5154,3642,5961,2522,3308,3877,4030]),(172858,[5383,5476,8103,6015,6050,6852,5371,6165,4772,5564,5032,6733,3352,7343,7811,6235,5226,7427,3981,4208,4632,3126,3664,7472,6281,6674,2190,4673,4362,5487,3761,3437])]
private def n5_10 : LNR := [(151368,[4098,3929,4803,4248,4322,6123,5554,4037,5536,4830,5712,4905,5081,4173,5082,4967,5480,4061,4905,4295,3454,3768,5220,3862,4126,5667,4860,5818,4286,3989,5442,4735]),(143390,[3315,3548,6835,2399,5676,3747,5669,4291,1250,4933,4671,2614,3178,6012,4119,6079,3127,4755,4455,6038,3112,3232,4830,5426,4052,2505,6935,6468,6015,6894,4767,2443]),(139006,[5853,4728,3244,2630,3444,4786,3754,3074,3485,2800,3395,6572,3825,8109,3425,4473,4483,5872,6182,3662,5515,3580,5915,704,5317,2805,1677,2554,4858,4578,8023,5684]),(150188,[3730,5830,5200,4684,4771,3933,1574,6004,6032,5992,3708,2263,2745,6185,4967,1550,7061,4577,5303,3311,3894,6533,3714,4927,6895,3902,4573,7484,1762,5069,6536,5479])]
private def n5_11 : LNR := [(155509,[4091,4040,4871,5032,5416,5942,4994,4257,5579,3910,4170,5004,5078,4521,5324,4812,5973,4013,4292,5342,5149,3852,5602,4073,4358,5505,5573,6094,4185,4332,5630,4495]),(137690,[6708,5209,2780,2589,1032,6641,3249,6301,4890,5601,5060,5258,3863,3630,6963,2273,3492,4408,4127,7888,4474,2216,2321,3292,4512,4679,7264,2616,4265,3811,3590,2688]),(161897,[5600,4887,7061,4300,1396,5736,1370,4683,5226,5316,5547,3487,6405,3045,4817,5579,4589,5312,4493,3936,5973,8122,7312,4547,5220,5386,4688,4790,8743,4307,6091,3933])]
private def n5_12 : LNR := [(154862,[5219,4546,3579,6092,4019,4822,4797,3980,4018,4353,5587,4682,3878,4637,5530,4276,5600,5455,5463,4286,4673,4965,6604,5333,5201,5245,5091,4939,4932,4611,3821,4628]),(156345,[6683,5312,4628,6050,3048,2965,7141,2254,5650,3461,2597,5424,6814,7310,3846,4520,1857,4268,5925,5526,4528,8243,2497,7716,2953,5384,5819,5875,3501,4071,5111,5368])]
private def n5_13 : LNR := [(152688,[4453,5947,3853,4763,5700,6052,5177,4625,4644,5062,4073,4902,5382,4166,5844,4347,5410,3815,5282,4623,3962,4606,5669,4433,3118,4678,4351,5241,5005,3786,4723,4996])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 4096 32 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 16777216 4679 700577312 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 16777216 4679 700577312 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 16777216 4679 700577312 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,2,3,4,5,6,7,8,9,10,11,12,15,20]
private def cSh6 : LNN := [[11,1,1,0,2,3,4,5,6,7,8,9,7,2],[1,11,0,1,5,6,2,3,4,10,11,7,9,4],[1,0,11,0,4,5,6,2,3,9,10,11,10,5],[0,1,0,11,3,4,5,6,2,8,9,10,11,6],[2,5,4,3,11,0,1,1,0,2,3,4,7,7],[3,6,5,4,0,11,0,1,1,6,2,3,11,8],[4,2,6,5,1,0,11,0,1,5,6,2,10,9],[5,3,2,6,1,1,0,11,0,4,5,6,9,10],[6,4,3,2,0,1,1,0,11,3,4,5,8,11],[7,10,9,8,2,6,5,4,3,11,0,1,2,7],[8,11,10,9,3,2,6,5,4,0,11,0,6,11],[9,7,11,10,4,3,2,6,5,1,0,11,5,10],[7,9,10,11,7,11,10,9,8,2,6,5,11,2],[2,4,5,6,7,8,9,10,11,7,11,10,2,11]]
private def cU6 : LU1 := [[(3,9,10,20000),(3,9,10,20000),(1,9,11,20000),(2,9,11,20000),(1,9,11,20000),(2,9,11,20000),(1,9,11,20000),(1,9,11,20000),(1,11,12,20000),(1,11,12,20000),(3,9,10,20000),(3,9,10,20000),(2,9,11,20000),(2,9,11,20000),(1,11,12,20000),(1,11,12,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,11,20000),(3,9,11,20000),(4,11,13,20000),(7,9,13,20000),(8,10,13,20000),(4,11,13,20000),(8,10,13,20000),(7,9,13,20000),(4,11,12,20000),(4,11,12,20000),(4,11,13,20000),(4,11,12,20000),(9,11,13,20000),(9,11,13,20000),(4,11,12,20000),(4,11,13,20000),(7,12,12,20000),(3,10,12,20000),(3,10,12,20000),(7,12,12,20000),(3,9,11,20000),(3,9,11,20000),(7,9,13,20000),(9,11,13,20000),(9,11,13,20000),(7,9,13,20000),(2,10,11,20000),(2,10,11,20000),(8,10,13,20000),(3,10,12,20000),(3,10,12,20000),(8,10,13,20000)],[],[],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(144118,[7437,5768,4312,5785,4431,5083,5637,5244,5336,6156,4871,5541,5981,6423,4768,6071,5792,6306,6110,5983,4728,5009,5715,6072,5616,3943]),(118823,[5625,2336,4300,2914,5201,3219,6066,4304,3470,1756,4617,2593,3665,3011,6691,5528,4855,5577,5291,9305,5971,5460,3628,4941,5386,3113]),(124351,[5651,2762,4758,3217,3702,3753,7324,3153,5564,1531,4715,3369,4206,4178,6633,5101,6349,5165,5489,7388,6936,6876,2729,4242,6219,3341]),(150417,[3739,5186,9540,8393,5814,4670,6900,4615,7381,4057,6273,5606,5646,3901,5743,9547,4854,6130,4328,5019,3979,4356,5122,7929,6778,4911]),(139087,[5371,6599,8028,6634,4104,7329,7076,8350,4067,5302,5276,3744,3834,6053,7231,2771,4560,3903,6706,3765,4622,4836,7020,2873,6282,2751]),(148641,[6600,6457,4107,6878,8977,6037,6828,4213,2660,5644,2846,5369,3497,6719,5329,7124,4900,3161,5920,4440,7390,7151,5523,5317,7319,8235]),(142609,[2429,7163,3092,6375,8092,5748,3350,4644,6150,3645,7415,7326,4840,8588,7645,4655,6055,6188,5841,6733,5651,4240,4194,4917,3879,3754]),(154778,[7783,6286,7324,4557,4254,5183,2071,8419,6491,5234,8651,4697,4481,5694,5575,6127,7434,3907,5033,6716,7677,6630,4645,6735,5618,7556]),(141636,[3582,4967,7024,6313,4031,6818,4345,5867,4602,7426,2850,5820,8426,5300,4331,4815,5031,5969,7239,8177,5410,4935,2492,2959,4783,8124]),(137501,[4194,4418,4438,4902,7108,1330,6467,7191,3004,7481,5452,7211,7424,2752,5745,1880,6867,4852,5698,4064,4931,5606,5275,8267,5472,5472]),(134831,[6086,6149,6341,3625,6143,2787,6389,3230,7301,7698,6521,6936,4276,4933,3343,4265,2138,5346,4102,6577,6914,4700,7679,2792,3104,5456]),(126400,[4324,6096,3795,4217,2254,4347,4485,7789,4073,3849,5877,7315,5775,6402,4544,6895,1586,6407,2372,2581,4072,6678,3642,3845,7192,5988]),(138454,[4653,5938,3945,6463,5263,2662,6640,6014,4525,5967,4462,7382,7564,1455,6960,3020,7674,6086,4817,2602,8251,5015,5463,7670,3033,4930]),(139683,[5448,7035,6376,6568,4098,6921,7310,8453,5100,5432,6093,3172,3266,4636,8116,2911,4294,4148,7774,4380,4431,3388,6864,3265,6273,3931])]
private def n6_1 : LNR := [(141784,[5935,8055,4105,5205,4642,5485,5107,4508,5436,5360,4460,5713,5192,5468,5111,5303,4986,5141,5175,6595,5884,5643,5542,6565,5569,5599]),(140273,[1311,6767,8582,7737,5598,5363,5392,2968,4549,5739,7664,3315,6829,2967,3183,8285,5811,5684,4096,5486,5000,4608,6067,6649,6854,3769]),(124932,[5155,3052,4181,2952,4013,4763,7469,4084,5867,1545,4300,2760,4105,3381,4966,5817,6797,5314,6948,8189,6022,7711,3066,3262,5789,3424]),(147143,[8296,5109,6592,4766,5833,4468,1657,8077,5979,6826,7586,2874,4437,5930,5897,6555,8533,4511,2987,6534,7838,3065,4981,5789,5451,6572]),(145689,[4482,4498,8258,6917,3283,6210,4167,5178,5162,6807,3237,5755,7989,6694,4106,3662,4712,7828,8816,6285,6509,5616,1979,4434,4960,8145]),(139205,[6216,7470,7882,7083,4074,7253,5338,7509,5212,3959,4913,5066,6103,4807,6872,2419,4353,2631,5512,5011,5144,4841,8036,938,7129,3434]),(147178,[5159,4556,2668,8886,6582,5840,8423,6159,3144,6960,5434,2413,5393,7394,5511,8193,4461,2262,6314,3793,7094,7481,5307,4727,5539,7485]),(144759,[3333,4667,2597,8178,8291,5370,3849,5585,6473,2620,6696,8658,3552,8482,5708,3949,7192,6730,7451,6952,3913,4206,5990,4567,4445,5305]),(139463,[3528,1799,5177,2155,4110,9369,4329,3971,5990,6647,4045,7146,5765,5677,8846,5992,4820,3915,4060,4668,6234,3940,7420,7679,6534,5647]),(129064,[6812,5394,7161,5201,5206,4590,2731,2160,5446,5032,4599,4890,4998,5740,7061,4669,5985,4133,5349,2919,0,8554,5241,5440,2498,7255]),(141489,[5080,5580,5268,6699,5757,3145,8065,8073,2968,7324,3693,8107,7680,1946,6674,2849,8689,5024,3451,3728,6252,6271,5371,7149,2895,3751]),(126145,[5132,6014,2973,2721,4052,3719,4635,8328,6320,3725,5607,6991,5785,5541,3800,7140,3078,6969,2680,1203,3690,4904,2542,3814,8457,6325]),(137976,[2289,5767,2966,5657,9847,6693,3068,6045,6898,2891,6819,7098,5297,7528,5599,5057,4665,6678,6377,5477,5860,4255,4790,5186,2411,2758])]
private def n6_2 : LNR := [(140155,[7068,5588,3719,6051,4464,6644,5143,5036,5131,6293,5734,5559,4917,4831,4792,5705,5052,5772,5724,6283,4203,5286,4953,6130,5777,4300]),(144651,[3009,6418,8759,8360,6105,5007,6772,4090,6494,3918,6039,4370,4815,3908,3833,8220,5500,6218,3619,5545,4158,4430,5510,7816,6835,4903]),(146485,[2619,4385,3030,7390,8343,5295,3365,5714,6810,3851,7410,8141,5601,7850,6836,4974,5993,6223,6385,7004,5195,5657,5979,3573,5095,3767]),(145079,[7939,4258,6710,5399,5672,4215,1733,8611,5522,5536,7489,3642,4662,6004,3793,5772,7902,3565,3929,6627,7589,5492,5572,5995,5058,6393]),(138466,[4180,4198,6944,7000,4577,6445,5882,5882,4238,6661,3193,5096,7087,5968,3807,3400,5704,7080,6295,7574,4813,4094,2043,3557,4012,8736]),(137671,[5772,6147,7490,6266,4474,6588,6516,7865,3718,4616,5654,4188,2693,5394,7584,2840,5069,5038,7187,3994,4406,2540,7917,2667,6864,4184]),(153903,[6686,7138,4474,5655,9026,6055,7290,4096,2450,5477,3261,5344,4019,7467,5715,8264,4964,4263,6779,4617,7631,7144,5629,5794,6835,7830]),(131730,[4530,5947,4352,3686,2412,4045,4285,7869,4985,3714,4305,7407,6043,6110,3489,7666,3881,7225,3800,2444,4649,7346,4835,3798,7239,5668]),(139006,[3094,3291,4948,1766,3644,8382,5985,4957,6598,6120,3578,5948,5695,7660,6015,6434,6478,3171,4288,5767,4991,3870,7545,7704,5182,5895]),(127497,[5749,4853,6207,4754,6930,2776,1985,3006,5204,6664,4253,3428,5471,4978,7066,3502,5726,4471,5913,3760,86,7615,6100,5677,5005,6318]),(137193,[2754,3311,3713,3318,2962,8279,6215,4138,7201,5188,4574,5688,5448,6651,4748,3614,5984,2943,4529,5254,6199,4557,8221,8198,6097,7409]),(147422,[8271,4181,7038,5511,5231,4407,919,8301,5110,5002,7872,4303,5427,4996,5519,6454,6233,3937,4195,6915,7805,5061,6192,6212,4954,7376])]
private def n6_3 : LNR := [(139738,[7183,5623,4113,5930,4333,6347,5023,4658,4521,5919,5973,6294,4857,4689,5102,5493,5248,5713,5846,6176,4229,4757,5045,6367,5676,4623]),(149809,[6195,6464,3565,6742,8731,5550,7139,4687,3150,6536,3910,4994,4244,6428,6269,7892,4055,2390,6754,4570,7283,6994,5062,5095,7233,7877]),(142769,[2087,4796,3348,6791,8409,5291,2867,4897,6301,5084,6749,7816,3862,8102,6519,5480,6990,6831,6459,6295,5572,5163,5522,3735,4702,3101]),(147032,[7964,4277,6456,5248,5300,4128,1887,8187,5917,4751,7750,3649,4016,5951,4062,5680,7855,4335,4785,6517,7664,5621,5915,6537,4935,7645]),(142133,[4418,3901,6699,6187,5180,7465,4961,5108,4917,6622,3905,5108,7241,5282,4952,3572,4872,8345,6441,6843,5896,3861,2051,3524,5122,9660]),(143851,[6009,8012,8529,5563,3491,5694,6819,6749,3953,4396,5746,4561,4391,6966,8299,2115,5820,4937,7085,3918,5231,3413,7469,3741,7037,3907]),(135934,[6643,6128,6735,3081,6047,2941,7437,3545,6151,6992,6110,7508,4494,6170,3224,5054,2422,5264,3259,7321,6015,4510,7739,3357,2697,5090]),(129834,[4094,6167,3793,2634,4010,2350,4923,8344,4349,4712,5602,6945,5642,6728,3780,6090,3192,7023,4361,2615,3592,5628,3743,5486,8180,5851]),(133025,[2120,3914,4165,2787,3778,8420,3389,4669,7006,6765,2136,5799,4776,4736,6506,5572,5033,3223,4214,5736,6827,3998,8080,7386,6449,5541]),(129013,[6908,5124,5835,4752,6694,4587,3170,2076,6798,5066,5148,3284,6029,5633,7244,3071,5526,5244,3804,2940,935,8063,5301,5471,3891,6419]),(142784,[3762,5197,6206,6717,4171,6192,4785,5246,5144,7788,3691,4496,8113,5007,5057,3898,5079,7974,6894,7737,6152,3610,2666,3162,5147,8893])]
private def n6_4 : LNR := [(140312,[7294,5899,4127,5953,4630,6287,4859,4384,5191,6185,5548,5333,5783,5759,4585,5172,5202,6006,5554,5351,4927,5903,4892,6253,5633,3602]),(143587,[2770,7174,8784,8128,6134,4840,6026,3983,7044,3415,5729,4657,5910,3772,3372,7348,4899,5599,3837,5110,5271,4986,5315,8245,7064,4175]),(123620,[5909,2793,5028,2993,4861,2939,6943,3589,6461,2840,3962,4267,4276,4149,6426,5520,6024,4168,5866,7440,6374,5737,2158,3902,6276,2719]),(124402,[5763,2691,5591,3517,4017,2323,6430,2916,6651,2944,4394,5067,4240,4763,6764,4749,5950,3367,6652,6711,6734,5993,2034,4037,6708,3396]),(141865,[2845,6740,9178,7985,5847,4757,5687,4463,5365,3608,5995,5163,6342,4092,3839,7798,3756,4597,4101,6170,3971,4448,4991,8815,7142,4170]),(134629,[5714,6811,7455,6826,4151,6348,6123,7587,3765,4451,4907,3348,3937,5476,6720,2718,4500,4775,7566,3112,5352,2794,7908,3119,6170,2996]),(150473,[6822,5848,4000,5899,9031,5988,7132,4964,3171,5308,3767,5228,5750,6036,4995,8689,4473,3180,7618,4153,6998,6846,6260,4471,6347,7499]),(140210,[2524,6314,2772,5752,9201,6185,3351,5711,7996,3416,7590,7604,4933,7696,6908,4768,5070,5783,6546,4789,5718,4502,3603,4538,3187,3753]),(143432,[5018,4942,5297,4709,5508,3692,7935,7537,2575,6458,5432,8648,7575,2500,6455,5033,8739,5787,4485,4712,5335,6321,5526,7055,2237,3921]),(140945,[4061,5848,4068,5793,5646,3458,7428,6709,3841,7129,4924,7403,6890,2072,7130,2821,8024,5377,4031,4052,6942,6638,5127,7314,3565,4654])]
private def n6_5 : LNR := [(138805,[7253,5876,3976,5754,4771,6669,4748,4901,5346,5960,5202,6045,5819,4875,4278,5879,4690,5433,5625,5709,4943,5145,5089,5934,5202,3683]),(143272,[3037,5391,8681,8056,6790,4803,6400,4517,6591,3591,6289,4590,6134,3937,2804,8002,5293,5824,4201,5095,4084,4384,5576,7855,7238,4109]),(117857,[5592,2131,4934,3519,4758,2522,6276,3540,5560,1927,3903,4310,4193,4236,5049,4726,5349,3335,6174,7566,6323,6050,2652,4178,6301,2753]),(118314,[4829,2751,5322,2251,4989,3131,6114,3746,5357,4261,4526,4418,2919,3543,5975,5476,5491,3439,7372,6533,6044,4831,1721,4503,6181,2591]),(144575,[4781,5752,7408,5604,5825,7404,4900,5830,5802,6963,2310,5080,7174,4744,4864,3666,4627,8347,6607,7241,5976,4092,2135,4060,4722,8661]),(138469,[6055,6239,7980,5395,5076,7552,6401,7570,3823,5124,5598,3770,5180,5967,6857,2776,4966,4976,5967,3650,4275,3875,7708,1935,7202,2552]),(154350,[6984,5175,3301,6126,9415,5826,8013,5434,4834,4911,4599,4548,7074,5916,5018,7863,4680,2959,7608,3363,7658,7522,6201,4328,6813,8181]),(127421,[5798,6907,5571,4562,5354,4205,3154,3514,6159,5273,3388,2806,5003,5137,6576,6109,6859,4689,5659,3752,368,7249,6483,4864,1483,6499]),(143497,[6277,5473,6752,4041,5869,3805,8094,4425,7146,7413,6869,6391,2826,5316,4349,4777,1966,7032,3946,7109,6436,6664,7926,3998,2871,5726])]
private def n6_6 : LNR := [(139799,[7552,5151,4007,6507,4114,6173,5211,4529,5068,5932,5514,6113,5499,5489,4767,5661,4924,5648,5402,5749,4936,4835,5164,6256,5357,4241]),(143192,[2709,5593,8791,8566,5637,4238,6963,3569,5904,4281,6745,4820,5576,4375,3964,7959,5890,5447,3300,5016,4612,3850,5644,7703,7095,4945]),(120490,[5040,3055,4439,3037,4329,3102,6013,2954,6233,3095,4378,3944,3236,3909,4971,4888,6058,4024,7369,6735,6732,5735,2621,4059,7172,3362]),(147254,[7650,5272,7377,3524,5893,5415,1929,8717,5055,5681,8321,3687,4712,6385,3680,6107,7767,4529,4479,6382,7611,5964,4277,6766,4638,5436]),(139352,[4312,4334,7248,6199,5237,7470,4960,5137,5439,6972,2709,5566,6905,5761,3078,3371,5709,7695,6226,6321,5557,4424,1681,3708,4969,8364]),(142075,[7373,5574,8641,5960,5547,7365,7435,8004,4817,3726,5048,5835,3685,5887,6914,2306,5475,4162,5716,4183,3761,3534,7282,2696,7238,3911]),(131825,[2760,2861,4368,1538,4767,8802,5019,5111,5613,5554,3661,4873,6976,5915,5349,5601,4356,3440,4051,5377,5915,3332,8358,7716,4914,5598]),(123334,[4313,6254,2929,4056,3658,3646,3816,7515,4142,4134,4259,6915,3867,4934,4937,6993,3281,6985,1827,3062,4444,5011,4445,3604,7513,6794])]
private def n6_7 : LNR := [(140561,[7515,4653,4562,5980,4497,5947,5029,4166,4723,5951,5366,6300,4729,6186,4575,5699,5637,6349,5725,5297,5069,4843,5576,6233,5440,4514]),(146538,[3312,6546,9223,7836,6266,5472,5577,2384,6180,4334,6973,5777,6160,3658,4571,7795,5857,5728,3285,5638,4262,4915,5025,6971,8165,4628]),(143575,[2614,6848,3412,6395,7480,6201,3802,6519,6735,2492,6950,8707,5192,7518,5867,5805,5600,5026,7972,7271,3857,5517,4670,5297,2288,3540]),(147411,[8113,6125,6608,3651,6209,5353,1963,8746,6096,5058,7708,3609,5544,5417,3684,5977,7999,3745,4242,6990,7415,4797,4681,6412,4929,6340]),(137246,[4029,3998,7879,5577,4354,6990,5555,5384,4469,6262,3660,5317,7087,5870,3279,3855,4910,7280,7319,6375,5594,4211,1788,3901,3540,8763]),(127040,[4287,6826,2808,3175,3359,3614,4827,7994,5405,4041,4963,6803,5119,5950,3192,7364,4024,7604,2795,2055,4464,5810,4025,3321,7366,5849]),(143034,[2407,3361,4849,2496,3302,8078,4750,4486,7470,6931,3764,6343,6090,6883,7216,5351,5233,3333,4438,5585,6408,5318,8352,7459,6839,6292])]
private def n6_8 : LNR := [(140424,[7788,5230,4602,6246,4294,5423,5029,4631,5600,5855,4773,6137,6068,5540,5282,6041,5177,6003,5596,5043,5499,4324,5172,6046,4970,4055]),(144113,[6465,6708,3316,5575,8452,6299,7550,4099,2749,4962,4976,5083,6138,5496,5110,8685,4910,2127,6405,3117,7174,5569,5615,3757,5524,8252]),(143059,[2612,4966,3564,6053,8988,5612,3199,5577,6769,3361,7633,7132,5692,8005,6896,4861,4994,7082,7415,5351,5817,4626,5356,4911,3171,3416]),(142765,[7655,6453,6774,3827,5036,5860,888,7175,4963,4723,8719,4559,4252,5634,4442,5342,6486,3516,3831,6078,8465,5935,4046,6702,4588,6816]),(147483,[6690,5529,6145,3567,6141,3654,8306,4500,8108,7265,7707,6113,3879,5177,4296,5021,1778,6932,4515,7431,6411,6688,8454,3784,3458,5934]),(129236,[5805,6178,5823,5564,5382,3797,2952,3520,6858,5987,3712,2738,4943,4734,6967,5358,6123,4833,5558,3856,472,8458,6056,4857,2347,6358])]
private def n6_9 : LNR := [(140760,[7089,5409,3653,6392,4820,6094,5169,5218,6526,6633,5831,5442,5595,4189,4992,5370,4667,5269,5611,5605,5144,5501,4880,5440,6042,4179]),(147296,[3523,5742,9180,7671,6716,5240,6780,4022,7270,3878,6283,4751,6548,3462,4907,8740,5503,6422,2980,4539,5197,4696,5242,7029,7051,3924]),(121413,[5114,3080,4051,2661,4047,4092,7833,3839,4521,1087,5002,2472,4347,4386,5843,4961,5463,4928,6449,8348,5826,6921,2446,4918,5606,3172]),(141801,[5595,8057,7624,6005,4138,7066,7025,8167,4388,5357,5065,2718,4920,7457,6707,2140,4940,5205,6331,3747,4946,4475,7217,3667,6447,2397]),(139815,[4556,3775,4453,6842,5204,3530,8771,6873,3234,6458,6039,7296,6242,3959,6477,2405,7712,5576,3819,3490,5908,6808,4178,8077,2999,5134])]
private def n6_10 : LNR := [(142163,[7478,4943,3909,6084,4632,6351,5847,4715,5808,6041,5964,5350,5797,5542,4747,5079,4951,6208,5502,5194,5075,5622,5066,6535,5609,4114]),(145637,[2628,6521,8274,6860,6070,5602,6690,3610,6559,3945,7783,5019,5886,2288,2843,8223,6348,6036,5593,5043,3721,4022,5844,7672,7385,5172]),(141706,[3901,5195,6403,6098,5247,8775,5559,5929,4882,6682,2642,4498,5632,4116,3740,3328,5873,9125,5553,7635,5694,6325,2357,3261,5038,8218]),(126671,[6127,6220,4953,5723,5780,3586,3196,3266,6598,4183,3360,3507,3834,5440,5236,3269,6804,4868,5742,3716,713,6609,6393,6266,3679,7603])]
private def n6_11 : LNR := [(137550,[7110,3829,4358,5660,4975,5675,5187,4190,5090,5793,5706,5740,4439,5254,5065,5820,5783,7053,5421,4263,5564,4381,5637,5545,5098,4914]),(148307,[8054,6257,5485,4224,6184,5002,2060,8588,4244,4707,8126,2187,5619,5502,4827,6028,7760,5320,3467,8746,6945,4449,5989,6342,5374,6821]),(135915,[2393,4022,5018,2097,2789,7499,5050,4085,6346,7028,3389,5657,6791,7989,6514,6649,6144,2889,3539,5356,6304,3262,8176,6648,4937,5344])]
private def n6_12 : LNR := [(135676,[5837,4161,3879,7150,4241,5450,4744,5251,4614,7255,5946,5100,5049,5277,5240,5706,4485,5121,5489,5500,4678,4955,5181,5400,5309,4658]),(138789,[5648,6912,8315,4184,4573,6916,6371,7589,3304,5369,6693,4510,2267,5119,6747,3031,5250,5080,9229,3013,4220,3217,6169,4080,7311,3672])]
private def n6_13 : LNR := [(142767,[6884,5855,3600,5378,4210,6143,5355,4550,4947,5535,6583,5347,6450,5363,4911,5591,5570,6496,5810,5850,4695,5582,5969,5794,5873,4426])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 4096 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 16777216 5348 743628704 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 16777216 5348 743628704 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 16777216 5348 743628704 cN6 5 9 = true := by decide
private def leafMasks : List Nat := [1163256,1089519,1089527,1095671,1095663,1089531,1089533]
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
    if 11907 <= scb && scb <= 999999 then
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
private def lw_0 : List Nat := [335520,24129,28130,28131,24132,32133,36134,339360,24130,28134,32132,24131,32129,36133]
private def lw_1 : List Nat := [24033,24034,24037,24038]
private def lw_2 : List Nat := [327840,24133,28129,28132,36131,32134,36130]
private def lw_3 : List Nat := [28034,28038,28033,28037]
private def lw_4 : List Nat := [21441,20961,21442,20962,22242,22243,22246,20965,23044,21762,21445,21766,21763,22564,22241,21761,22244]
private def lw_5 : List Nat := [21764,28035,32036,28036,32035]
private def lw_6 : List Nat := [21444,23045,21443,20966,23041,338560,23846,23845]
private def lw_7 : List Nat := []
private def lw_8 : List Nat := [23843,21765,23046,22563,23842,336960]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [331680,24134,28133,32131,36132,32130,36129,21121,21281,21122,21282,21922,21923,21926,21285,22724]
private def lw_11 : List Nat := [22082,21125,22086,22083,22884,21921,22081,21924,22084,24036,24035,36035,36036]
private def lw_12 : List Nat := []
private def lw_13 : List Nat := [32037,32033,32038,32034]
private def lw_14 : List Nat := []
private def lw_15 : List Nat := [21124,22725,21123,21286,22721,330880,23526,23525]
private def lw_16 : List Nat := [23523,22085,22726,22883,23522,329280]
private def lw_17 : List Nat := []
private def lw_18 : List Nat := []
private def lw_19 : List Nat := [36038,36037,36034,36033]
private def lw_20 : List Nat := []
private def lw_21 : List Nat := [21284,21126,21283,22885,22881,21925,23683,22723,22886]
private def lw_22 : List Nat := [334720,23686,23685,23682]
private def lw_23 : List Nat := [333120]
private def lw_24 : List Nat := [20964,21446,20963,22565,22561,22245,23363,23043,22566]
private def lw_25 : List Nat := []
private def lw_26 : List Nat := [327040,23366,23365,23362]
private def lw_27 : List Nat := [325440]
private def lw_28 : List Nat := [24065,28066,28067,24068,32069,36070,333920,24066,28070,32068,337760,24067,32065,36069,24097,24098,24101,24102]
private def lw_29 : List Nat := [24069,28065,28068,36067,32070,36066,326240,28098,28102,28097,28101,28099,32100,28100,23844,23364,23042,32099,22562,23841]
private def lw_30 : List Nat := []
private def lw_31 : List Nat := [24070,28069,32067,36068,32066,330080,36065,24100,24099,36099,36100,23524,23684,22722,22882,32101,32097,32102,32098,23521]
private def lw_32 : List Nat := []
private def lw_33 : List Nat := [36102,36101,36098,36097,23681,23361]
private def lw_34 : List Nat := []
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2900 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 768 931 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 1024 1239 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 24134 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 3072 3766 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 4096 4679 32 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 4096 5348 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
private lemma gridSumCube_le_999999 (G : Grid5) : gridSumCube G <= 999999 := by
  have hpop : ∀ G' : Grid5, gridPop G' ^ 3 <= 15625 := fun G' => by
    have h25 : gridPop G' <= 25 := by rw [← card_setOfGrid]; exact (Finset.card_le_univ _).trans (by decide)
    have : gridPop G' * gridPop G' * gridPop G' <= 25 * 25 * 25 := Nat.mul_le_mul (Nat.mul_le_mul h25 h25) h25
    simpa [pow_succ, pow_zero] using this
  have hsum : ∀ l : List (Nat × Nat), (l.map fun hs => gridPop (gridShiftAnd G hs.1 hs.2) ^ 3).sum <= l.length * 15625 := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (tl.length * 15625) 15625]
      exact Nat.add_le_add (hpop _) ih
  have h12 := hsum halfShifts2
  have hlen : halfShifts2.length = 12 := rfl
  rw [hlen] at h12
  exact (Nat.mul_le_mul_left 2 h12).trans (by decide)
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
    (hclo : 11907 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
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
      11907 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 →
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
  have hφ_clo : 11907 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 := by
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
    (hclo : 11907 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1423 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11907 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 999999) = true := by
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
    (hscb_lo : 11907 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnopar5 hint5 hSsqLo hScbLo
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
  have hscb_lo : 11907 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 999999 := gridSumCube_le_999999 (gridOfSet S0)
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
end Support14H2B2S4T4Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 :=
  Support14H2B2S4T4Proof.solution_aux
