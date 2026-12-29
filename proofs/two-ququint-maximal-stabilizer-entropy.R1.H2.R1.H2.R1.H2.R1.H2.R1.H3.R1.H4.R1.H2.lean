import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
namespace Support14H2B3S4T2Proof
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
private def baseH3 : Grid5 :=
  ((true,true,true,true,true), (true,true,true,true,false), rowEmpty, rowEmpty, rowEmpty)
private abbrev LNR := List (Nat × List Nat)
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,5,6,7,8,10,11,12,13,14,15,16]
private def cSh0 : LNN := [[11,0,1,2,3,4,5,7,8,9,10,11,7,11],[0,11,0,6,2,3,4,11,7,8,9,10,8,7],[1,0,11,5,6,2,3,10,11,7,8,9,9,8],[2,6,5,11,0,1,1,2,3,4,5,6,7,8],[3,2,6,0,11,0,1,6,2,3,4,5,11,7],[4,3,2,1,0,11,0,5,6,2,3,4,10,11],[5,4,3,1,1,0,11,4,5,6,2,3,9,10],[7,11,10,2,6,5,4,11,0,1,1,0,2,3],[8,7,11,3,2,6,5,0,11,0,1,1,6,2],[9,8,7,4,3,2,6,1,0,11,0,1,5,6],[10,9,8,5,4,3,2,1,1,0,11,0,4,5],[11,10,9,6,5,4,3,0,1,1,0,11,3,4],[7,8,9,7,11,10,9,2,6,5,4,3,11,0],[11,7,8,8,7,11,10,3,2,6,5,4,0,11]]
private def cU0 : LU1 := [[(2,7,9,20000),(2,8,10,20000),(2,9,11,20000),(2,7,10,20000),(2,8,11,20000),(2,7,9,20000),(2,8,11,20000),(2,7,10,20000),(2,9,11,20000),(2,8,10,20000),(3,8,13,20000),(3,8,13,20000),(4,7,13,20000),(4,7,13,20000),(5,11,13,20000),(5,11,13,20000),(6,9,12,20000),(6,10,13,20000),(6,10,13,20000),(6,9,12,20000),(2,7,9,20000),(2,7,9,20000),(4,7,13,20000),(2,9,12,20000),(2,9,12,20000),(4,7,13,20000),(2,8,10,20000),(2,8,10,20000),(3,8,13,20000),(2,8,13,20000),(2,8,13,20000),(3,8,13,20000),(2,9,11,20000),(2,9,11,20000),(6,9,12,20000),(2,9,12,20000),(2,9,12,20000),(6,9,12,20000),(2,7,10,20000),(2,7,10,20000),(6,10,13,20000),(6,10,13,20000),(2,8,11,20000),(2,8,11,20000),(5,11,13,20000),(2,8,13,20000),(2,8,13,20000),(5,11,13,20000)],[(6,10,12,20000),(6,10,12,20000),(3,9,13,20000),(3,9,13,20000),(3,9,13,20000),(2,10,12,20000),(2,10,12,20000),(3,9,13,20000),(6,10,12,20000),(2,10,12,20000),(2,10,12,20000),(6,10,12,20000)],[(5,7,12,20000),(5,7,12,20000),(6,11,12,20000),(6,11,12,20000),(3,9,12,20000),(3,10,13,20000),(3,9,12,20000),(3,10,13,20000),(4,8,12,20000),(4,8,12,20000),(3,9,12,20000),(3,9,12,20000),(3,10,13,20000),(3,10,13,20000),(6,11,12,20000),(6,11,12,20000),(5,7,12,20000),(5,7,12,20000),(4,8,12,20000),(4,8,12,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(45340,[2065,1693,1648,1672,1901,1860,1560,1355,1739,1587,2229,2360,1642,1944,1793,2190,1037,2051,1782,1718,1362,1632,1756,1429,1549,1786]),(46729,[1588,2419,2231,1420,2012,1594,692,2502,384,957,1642,1560,2186,2125,2385,3064,2516,1828,1994,1468,2128,2563,955,1561,2083,872]),(46211,[2229,706,2590,1498,1615,1753,1501,0,1223,2209,1270,1551,2015,1740,873,1942,1742,1758,2644,1664,2665,1369,2317,3263,2222,1852]),(46940,[2425,1293,1390,1699,2641,1523,2006,2035,3154,1710,1123,2224,2341,844,963,1986,2073,2160,1371,1153,2771,2817,1188,1599,851,1600]),(43406,[1682,471,1991,2701,2541,1578,1693,1322,991,910,1586,1965,2358,1859,2253,585,2634,1289,1227,2592,1742,1251,2499,834,1278,1574]),(50192,[793,1113,2378,1585,1096,1203,2775,2873,1914,1534,2221,2805,1664,2537,1522,1938,2013,3012,1015,1948,1850,1352,2131,2876,2285,1759]),(48751,[652,2514,1514,1237,2057,1408,2210,1365,2717,1788,1663,1546,2778,517,2129,2380,1678,1480,2100,2905,369,2423,2519,2016,2526,2260]),(47587,[2512,2265,1507,2850,1313,1505,1211,2525,1123,2455,1951,2576,535,862,1562,619,1364,1371,2057,2256,1868,3022,2436,2019,1875,1948]),(44715,[2579,2804,618,2037,1944,2296,1448,2394,1846,1974,1817,937,2151,1793,805,1502,1323,1902,360,2539,2134,321,1513,1862,2615,1201]),(45056,[1727,2872,1427,1699,1368,758,3041,1561,2004,1197,2318,1392,1063,2224,1186,1776,2451,1219,3324,2191,2185,815,976,1018,1249,2015]),(46649,[1857,1541,1766,2250,1777,2456,1631,2183,3426,515,1408,846,785,2494,2683,1863,1302,1088,2401,1018,1829,1845,2409,2250,2014,1012]),(48770,[2033,2076,1845,1946,1594,2679,1683,2387,1749,2967,723,2465,2445,2624,1934,1192,2389,1645,2660,428,555,1151,1866,1540,1789,2405]),(46872,[1824,2110,2304,2523,1650,1265,1160,2527,1392,2748,2865,2403,711,890,1349,653,1213,888,2041,2080,1903,2807,1696,1790,2382,1698]),(50591,[2130,2470,2041,2619,2302,2172,2024,2196,1620,3024,1326,1730,2927,2488,2454,1246,1764,1888,2173,409,758,1337,1356,2459,1083,2595])]
private def n0_1 : LNR := [(42680,[1645,2043,1852,1456,1589,1487,1397,1457,1815,1905,2068,1799,1720,2004,1521,1535,962,1831,1730,1652,1239,1905,1664,1561,1425,1418]),(48842,[2186,2450,1874,1635,2224,1301,290,1922,876,1279,2180,1965,2121,2240,2597,3216,2687,1659,1822,1866,1919,2243,739,2138,1900,1513]),(45101,[920,855,1014,859,2582,1604,2197,1790,1214,3008,1800,1166,1119,2587,2165,1939,1422,1324,1240,1874,2568,2104,1661,1238,2422,2429]),(49148,[2539,975,1627,1441,2408,1593,1821,2640,3376,2045,1386,1913,2572,1504,1157,1999,1937,2304,1998,1809,2596,2818,1215,1167,984,1324]),(45938,[1563,1091,2127,2517,2526,2060,1399,1627,1233,1147,1878,1455,2225,2033,2475,458,2442,2161,1663,2909,1575,1552,2507,794,866,1655]),(51130,[1022,1623,2085,2053,1179,1534,2287,2334,2116,1224,2599,2497,1466,2675,1387,1941,2123,3401,912,1661,1654,1929,2161,2693,1971,2603]),(51187,[2349,2409,1734,2199,2307,2602,2067,1899,2092,2451,986,2814,2275,2944,2041,1455,2060,1515,2282,562,668,1353,1857,1331,2406,2529]),(48664,[2538,1600,1658,2918,1603,1548,1628,2918,1197,2677,2036,2373,550,427,2112,1247,1316,1851,2499,2117,1309,2597,1861,1640,2468,1976]),(44434,[2143,2418,523,2098,2136,2637,1549,2465,1374,2261,1861,800,2049,1223,450,1845,1537,2188,936,2074,1954,473,1981,1887,2291,1281]),(44189,[1502,2783,1291,1952,939,1109,2983,1536,1696,1589,1693,1327,1107,1913,1361,1788,2479,1694,3262,2062,2435,725,1039,1134,834,1956]),(45599,[1255,1822,1023,2341,1991,2510,1706,1805,2666,444,1603,1613,971,2093,2458,1592,1062,1116,2417,709,2578,1765,2601,2709,1479,1270]),(45482,[3457,2523,721,1931,1870,1880,1744,2145,1894,1999,1846,560,2102,1467,1539,1799,1557,1850,424,2216,1598,300,2090,2412,2070,1488]),(46325,[2439,1989,2314,2976,1595,1409,1588,2445,1230,2183,1852,2617,18,576,1428,1575,1738,766,1465,1866,1597,2636,2316,1521,1941,2245])]
private def n0_2 : LNR := [(44101,[1496,1894,2048,1397,1551,1815,1434,1852,1977,2092,1870,1967,1603,1951,1785,1692,1059,1762,1860,2112,1656,1450,1543,1780,1236,1219]),(49468,[1251,2172,1184,1059,1647,1623,2144,1649,2337,1619,1301,1851,2981,966,2181,2138,1593,1272,2049,3403,729,2503,2762,2428,2227,2399]),(45468,[1240,1253,1115,477,2103,1963,2517,2046,674,2993,1137,816,1020,2570,2518,1670,1553,1788,1387,1887,2660,2361,1872,1335,1807,2706]),(47356,[2568,1789,2474,1257,2248,1503,2045,2821,2813,1350,859,1529,2499,1086,877,1615,1663,2367,1687,1280,2730,2935,1234,1237,857,2033]),(45187,[1533,995,2642,2239,2635,2181,1387,1484,1156,534,2409,1676,2234,2155,2094,689,2405,1362,1396,2538,1726,1260,2689,789,909,2070]),(44985,[1566,1439,1209,2059,2161,1924,1617,2131,2806,171,1865,786,704,1978,2958,1750,1212,1655,2704,662,1831,1754,2087,2513,1990,1453]),(50448,[1761,2319,2111,2153,2667,3253,1830,2220,1894,2536,886,2591,2122,2736,1561,1988,2187,1655,2346,474,139,1391,2117,1524,1695,2292]),(49261,[2500,2055,1407,2560,1213,1831,913,2505,1377,2634,2649,2846,807,853,1610,584,1588,1653,2417,1850,1777,2978,2397,1711,2215,2331]),(43151,[2475,2852,522,2237,2267,2318,1683,2102,1413,1759,1817,748,1833,1125,663,1509,1263,2241,290,2059,1823,521,1933,1947,2661,1090]),(45172,[1777,2985,1381,1880,1339,563,3215,1110,2040,1401,2350,1322,1370,2433,831,1530,2503,1289,3059,2050,2017,1252,1250,788,1760,1677]),(44307,[1464,2681,1350,2781,994,1034,2839,1110,2000,1395,1270,2115,697,1390,1473,2388,2490,1878,2645,2269,2112,941,955,548,1367,2121]),(42554,[2263,1843,636,2319,1194,2242,878,2358,2108,2025,2009,734,2612,1256,922,2141,1475,1524,631,1522,2082,375,1622,1417,2732,1634])]
private def n0_3 : LNR := [(42643,[1603,1672,1753,1479,1552,1893,1812,1355,1560,1671,2147,2014,1736,1627,1687,1797,1035,1932,1568,1433,1247,1962,1609,1658,1572,1269]),(50949,[1873,2876,2104,1552,2120,1718,928,1566,1013,1732,1982,2187,2038,1873,2683,2855,3140,1971,1778,1560,2173,2635,1654,1822,2364,752]),(46904,[2221,1021,2853,1727,2090,2035,1448,380,1652,1893,1125,1331,1361,1664,973,1863,1703,2403,2849,2264,1798,1467,1310,2581,2805,2087]),(48162,[2198,1205,2952,2308,1556,2580,1582,419,1472,2032,1329,769,1683,1827,740,2031,1556,2260,2814,2284,2102,1907,1614,2648,2203,2091]),(47222,[2237,1395,1912,1268,2202,1872,2038,2411,3160,1555,1014,2235,2375,1225,1395,1386,1791,2255,1505,1553,2959,2766,731,1119,1290,1573]),(46419,[1707,857,2420,2838,2582,1816,1961,1351,1467,1527,2425,1500,2757,1651,2958,340,2442,1480,1398,2200,1617,1245,1958,1375,1111,1436]),(49503,[1195,1167,2390,2704,1111,1136,2527,2327,1999,1477,2014,2809,1284,2104,1394,2702,2276,2627,511,1719,1650,1390,2025,2440,2021,2504]),(45350,[578,1773,1212,1660,1108,1344,1427,1925,2334,1790,1357,1253,3267,761,2047,2599,1568,1139,2020,2580,956,1994,1983,1813,2236,2626]),(46520,[1255,1398,839,885,2433,1865,2004,1308,1457,3086,1879,1136,1004,2391,2535,2198,1476,2002,1293,1914,2639,1982,1990,1237,1419,2895]),(50485,[2758,1722,2096,2327,851,2142,1256,2682,1869,2926,2869,2485,947,1277,1779,1173,1630,810,2281,2157,1773,2645,2208,1482,2192,2148]),(43720,[2658,2657,924,1721,1979,2360,1625,2523,1430,1722,1690,738,1913,1250,918,1486,1483,2191,482,2210,1910,359,1852,1983,2383,1273])]
private def n0_4 : LNR := [(42439,[1916,1616,1682,1546,1315,1789,1943,1274,1630,1706,1852,1881,1748,1851,1793,1752,1299,1832,1433,1470,1061,2128,1536,1609,1487,1290]),(50616,[1918,2766,1954,1703,2325,1558,1045,1837,724,1438,1913,2077,2102,2037,2596,2992,2789,1821,1823,1704,2223,2633,1519,2045,2333,741]),(46905,[2271,909,2751,1631,1770,2214,1205,572,1182,1812,1333,1344,1762,1829,792,1950,1422,2490,3085,2090,1991,1628,1542,2571,2562,2197]),(46017,[1074,1582,1567,1544,2245,1428,2376,1605,1332,3239,1624,646,1330,2319,2671,1784,1199,1622,1052,1570,2621,2092,1517,1286,2066,2626]),(47396,[2378,1169,1791,1595,2477,1423,2230,2151,3212,1985,1207,2046,2394,707,1327,2140,1935,2235,1825,1278,2742,2296,1175,1298,784,1596]),(45291,[1116,649,2140,2638,2634,1999,1822,1502,1181,1119,2016,1853,2520,1833,2327,694,2237,1824,1732,2537,1829,1394,2451,799,1189,1256]),(50211,[870,1482,2170,2156,1149,1167,2196,2276,2160,1798,2296,2405,1473,2548,1288,2301,2287,3177,875,1847,1704,1581,2510,2768,1525,2202]),(47946,[778,2418,1415,1504,1157,1993,1736,1595,2549,1259,1250,1961,2873,994,2299,2009,1385,1463,1860,3001,1289,2256,1837,1871,2347,2847]),(48360,[1528,2201,1996,2238,2496,2766,1678,2405,1863,2794,667,2555,2209,2549,1762,1575,2047,1339,2226,797,500,985,1336,2082,1544,2222]),(47834,[2194,2062,1987,2372,1225,1892,1120,2562,1431,2805,2597,2522,571,528,1777,933,1418,1341,2117,2183,1852,2577,2285,1834,1634,2015])]
private def n0_5 : LNR := [(41656,[1827,1666,1716,1474,1380,1551,1688,1366,1538,1794,1691,1791,1660,1931,1620,1831,1257,1939,1493,1489,1051,2004,1720,1489,1430,1260]),(48731,[1485,2826,2204,1435,1794,1962,438,1907,914,1394,1903,1986,2076,1988,2410,2817,2813,1775,1817,1593,2506,2489,1332,1978,2094,795]),(47556,[962,2398,1291,1785,1126,1651,1776,1327,2449,1387,1226,1906,2816,702,2429,2630,1261,1788,1968,2607,1242,1863,2297,1551,2174,2944]),(45793,[699,1223,1195,1261,2478,2378,2688,1405,1232,2762,1720,1277,988,2180,2223,2020,1476,1369,1144,1903,2610,2482,1273,1334,1990,2483]),(49706,[2619,1258,1986,1235,2609,1525,2080,2424,3157,1898,1340,1971,2610,1365,1114,2010,1780,2434,1814,1367,2666,2717,1821,1099,1177,1630]),(44729,[1390,788,2074,2462,2042,2324,1477,1430,1313,1118,2015,1741,2516,1675,2577,383,2442,2256,1627,2514,1911,1203,2204,632,1147,1468]),(50973,[958,1612,2134,2795,1360,958,2419,2300,1891,1641,2411,2246,1978,2664,1604,1903,1927,3183,813,1613,1741,1710,1959,2972,1914,2267]),(43888,[1566,1229,1131,1936,1702,1962,1355,2169,2751,540,1916,742,702,1700,2893,1601,1473,1704,2605,374,1873,1732,2232,2427,1996,1577]),(48063,[2087,2518,1734,1717,2240,2527,1932,1997,1535,2383,868,2956,2370,2441,2020,1075,2222,1352,2048,464,848,930,1428,1932,1734,2705])]
private def n0_6 : LNR := [(41011,[1548,1721,1825,1514,1190,1459,1563,1278,1743,1938,1721,1695,1866,1856,1557,1506,1427,1724,1390,1349,1337,1771,1739,1647,1410,1237]),(51737,[872,1481,1982,2218,1127,1773,2982,2334,1865,1290,2500,2619,1785,2687,1370,2047,2030,3081,973,1691,1931,2072,2290,2686,2053,1998]),(48371,[1383,2402,773,1254,1378,1611,1580,1092,2376,1412,1464,1895,2992,1188,2369,2022,1760,1819,1837,2683,1029,2423,2472,1781,2356,3020]),(45189,[1013,1639,1854,949,2444,1928,2153,1576,1519,2692,1607,1237,659,2311,2285,1623,1331,1166,807,1918,2605,2340,1371,1120,2409,2633]),(49622,[2956,1582,2377,1390,2503,1176,2140,2755,2946,2072,1669,1562,2987,1193,1621,1669,1468,2417,1645,1421,2471,2385,1138,1495,837,1747]),(43543,[1407,870,2512,2516,2235,1945,1840,1720,926,860,1739,1713,1938,1039,2407,1129,2367,2295,1641,2285,1755,894,2384,280,1107,1739]),(45842,[1652,2960,1056,1772,1306,1078,2928,1474,1966,1513,2450,1493,1519,2425,1034,1397,2492,1404,3283,2224,2381,1071,840,1093,1236,1795]),(45791,[2213,1216,1546,1896,1572,1546,1550,2135,3225,941,1176,1249,510,2151,3468,1728,1389,1674,2403,1267,1826,1219,2157,2476,2095,1163])]
private def n0_7 : LNR := [(41323,[1806,1519,1839,1495,1323,1631,1959,1384,1602,1783,1766,1964,1618,1570,1770,1797,1330,1579,1393,1400,1099,1759,1458,1689,1535,1255]),(50407,[1978,2681,2298,1622,1702,1845,1464,1982,566,1768,1755,1981,2171,1655,2678,3103,2884,1578,1931,1557,2535,2185,1867,2073,2041,507]),(47716,[2357,989,2593,1695,1708,2140,1621,292,1324,2054,1271,1726,1955,1675,1052,1828,1250,2143,3020,1936,2490,1351,1922,2900,2328,2096]),(47785,[2191,1035,2813,1647,1744,2135,1558,154,1638,2067,1580,1622,2017,1699,894,1615,1463,1877,2704,1923,2492,1517,1838,2907,2590,2065]),(50338,[1924,2753,2214,1608,1863,1787,1110,1476,1221,1869,2123,2131,2196,1528,2954,2766,3183,1475,1497,1409,2498,2176,1323,2252,2143,859]),(47773,[2317,1484,2369,1005,2643,1652,2292,2646,3031,1774,1162,1951,2402,608,944,1701,1976,2380,1564,1210,2586,2484,1333,1490,1122,1647]),(43328,[1219,318,1982,2413,2497,1817,1431,1637,1011,1164,2201,1794,2472,1547,2258,641,2680,1536,1780,2510,1664,1115,2133,832,1167,1509])]
private def n0_8 : LNR := [(41278,[1862,1452,1683,1758,1045,1572,1889,1447,1425,1724,1579,1640,1792,1758,1518,1870,1494,1697,1356,1391,1201,1948,1697,1616,1463,1401]),(48683,[1592,2651,1837,1709,1676,1876,871,1745,707,1629,1548,2105,1968,1754,2253,2990,3163,1780,1874,1527,2641,2414,1696,1909,2089,679]),(46666,[2208,1187,2878,1414,1719,1984,1285,402,1476,1836,1324,1414,1777,1851,829,1489,1376,2103,2769,2037,2366,1549,1744,2880,2720,2049]),(47307,[2378,1074,3070,1479,1764,1816,1470,332,1668,2280,1332,1632,1771,1663,1363,1728,1223,2008,2871,2133,2232,1104,1705,2923,2475,1813]),(45933,[1019,1366,1396,833,2185,1985,2469,1479,1144,3303,1615,1114,1025,2272,2487,2071,1455,1372,969,1909,2876,1860,2042,1496,1470,2721]),(47077,[2449,1400,1620,1077,2626,1348,2016,2172,3105,1724,1323,2104,2471,1024,905,1654,1809,1998,1698,1319,2880,2858,1559,1829,698,1411])]
private def n0_9 : LNR := [(41213,[1813,1461,1577,1294,1062,1603,1800,1385,1618,1780,1742,1740,1759,1865,1514,1558,1651,1788,1447,1496,1242,1972,1646,1589,1581,1230]),(48840,[1897,2919,2082,1420,1827,1783,856,1506,965,1537,1683,1797,1842,1760,2582,2586,3427,1867,1530,1747,2454,2390,1386,2328,1765,904]),(47515,[2110,1125,3062,1912,1754,2247,1659,233,1633,2163,1249,1340,1917,1628,1032,1790,1312,2039,2643,2093,2302,1379,1701,3010,2281,1901]),(46665,[693,2143,1122,1354,1622,1204,1523,1521,2476,1460,1244,1594,2894,899,2040,2255,1706,1150,2059,3149,745,2346,2518,2236,2091,2621]),(46348,[1384,1375,1110,973,2700,1923,2225,1078,1614,2892,2207,1263,959,2612,2489,2004,1482,1113,804,1850,2641,2093,1522,1246,2056,2733])]
private def n0_10 : LNR := [(41858,[2102,1451,1656,1354,1274,1610,2018,1298,1609,1551,1880,1814,1618,1688,1785,1699,1677,1642,1357,1421,1074,1947,1472,1709,1590,1562]),(50307,[1962,2712,2102,1454,1758,1897,1184,1676,874,1694,1943,1895,2104,1726,2745,2870,3356,1630,1711,1573,2419,2380,1613,2247,1868,914]),(51769,[1096,1488,2232,2130,1408,1376,2095,2481,2246,1304,2809,2506,1582,2967,1233,2356,2215,2959,845,1874,1556,1628,2070,2835,1863,2615]),(47669,[725,2310,1200,1201,1859,1378,2014,1642,2426,1489,1393,1732,2800,767,2139,2163,1579,1223,2111,2943,695,2323,2567,2016,2435,2539])]
private def n0_11 : LNR := [(41748,[1934,1570,1654,1357,1312,1814,1896,1300,1571,1534,1949,1818,1595,1605,1765,1638,1534,1797,1380,1381,1095,2036,1413,1809,1432,1559]),(44846,[1464,1104,2921,1948,2559,2259,1366,1555,1425,784,2472,1547,2038,1547,2293,658,2428,1766,1521,2369,1577,1073,2493,346,1402,1931]),(50498,[827,1257,2363,1662,1416,1247,2451,2774,2208,1626,2650,2615,1528,2687,1199,2023,2413,2793,829,1857,1693,1370,2053,2863,2091,2003])]
private def n0_12 : LNR := [(42847,[1983,1535,1785,1483,1516,1857,1979,1735,1306,1167,1768,2080,1817,1889,1621,2043,1123,1274,1538,1668,1500,1892,1449,1707,1504,1628]),(49040,[1701,2461,2160,1359,2115,1282,1038,1583,947,2057,2302,2311,2263,1799,2385,3150,2820,1755,2033,1182,2095,1941,1963,1676,2294,368])]
private def n0_13 : LNR := [(43917,[1966,1510,1664,1618,1241,2036,2082,1762,1468,1586,1812,1924,1887,2092,1733,1974,1284,1460,1634,1946,1294,2088,1366,1764,1454,1272])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 2359296 1779 82285866 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 2359296 1779 82285866 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 2359296 1779 82285866 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,4,5,6,7,8,10,11,12,13,14,15,16]
private def cSh1 : LNN := [[11,0,0,2,3,4,5,7,8,9,10,11,7,11],[0,11,1,6,2,3,4,11,7,8,9,10,8,7],[0,1,11,3,4,5,6,8,9,10,11,7,11,10],[2,6,3,11,0,1,1,2,3,4,5,6,7,8],[3,2,4,0,11,0,1,6,2,3,4,5,11,7],[4,3,5,1,0,11,0,5,6,2,3,4,10,11],[5,4,6,1,1,0,11,4,5,6,2,3,9,10],[7,11,8,2,6,5,4,11,0,1,1,0,2,3],[8,7,9,3,2,6,5,0,11,0,1,1,6,2],[9,8,10,4,3,2,6,1,0,11,0,1,5,6],[10,9,11,5,4,3,2,1,1,0,11,0,4,5],[11,10,7,6,5,4,3,0,1,1,0,11,3,4],[7,8,11,7,11,10,9,2,6,5,4,3,11,0],[11,7,10,8,7,11,10,3,2,6,5,4,0,11]]
private def cU1 : LU1 := [[(3,8,13,20000),(3,8,13,20000),(6,9,12,20000),(6,9,12,20000),(3,8,13,20000),(3,8,13,20000),(6,9,12,20000),(6,9,12,20000)],[(2,8,11,20000),(2,7,9,20000),(2,8,10,20000),(2,9,11,20000),(2,7,10,20000),(2,8,11,20000),(2,7,10,20000),(2,9,11,20000),(2,8,10,20000),(2,7,9,20000),(4,7,12,20000),(4,7,12,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,10,12,20000),(3,8,12,20000),(3,9,13,20000),(3,8,12,20000),(3,9,13,20000),(2,8,11,20000),(2,8,11,20000),(3,8,12,20000),(2,11,13,20000),(2,11,13,20000),(3,8,12,20000),(2,7,9,20000),(2,7,9,20000),(3,9,13,20000),(1,9,12,20000),(2,7,12,20000),(2,7,12,20000),(1,9,12,20000),(3,9,13,20000),(2,8,10,20000),(2,8,10,20000),(6,10,12,20000),(6,10,12,20000),(2,9,11,20000),(2,9,11,20000),(5,11,12,20000),(2,11,13,20000),(2,11,13,20000),(5,11,12,20000),(2,7,10,20000),(2,7,10,20000),(4,7,12,20000),(2,7,12,20000),(2,7,12,20000),(4,7,12,20000)],[(3,7,13,20000),(3,7,13,20000),(4,11,13,20000),(4,11,13,20000),(5,10,13,20000),(5,10,13,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(4,11,13,20000),(4,11,13,20000),(3,7,13,20000),(3,7,13,20000),(6,8,12,20000),(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(23834,[971,847,903,930,688,1145,948,935,1052,909,735,1096,777,858,889,758,659,874,861,1146,755,1017,1134,1091,793,1063]),(26632,[1113,803,1511,1241,885,673,1509,452,872,607,827,1250,543,817,905,1472,1076,1291,1179,1322,1498,779,695,1110,954,1248]),(26393,[1107,897,1475,1406,1026,934,1411,389,651,517,735,1165,619,906,1259,1233,846,1094,1085,1261,1576,853,711,1005,1151,1081]),(25132,[1273,1586,1401,355,1080,975,287,1058,785,691,826,1109,566,1030,1092,950,1249,1051,1022,414,674,1117,1002,1061,1100,1378]),(25237,[716,810,771,593,1636,1148,831,712,868,1300,1465,542,774,1021,635,1022,573,1243,591,1033,1187,671,1480,1188,1242,1185]),(24974,[635,376,954,837,1034,836,1165,594,1054,1008,1049,1150,1158,564,1467,813,1604,605,967,500,944,1286,1612,936,948,878]),(25465,[1444,855,672,1400,584,578,716,1200,1115,889,880,926,1264,1213,1388,1073,573,1487,585,508,1225,941,1375,470,1082,1022]),(23037,[338,669,757,1025,706,784,730,1445,1039,1034,1306,953,293,758,871,1156,532,781,1346,482,1216,1230,590,1139,1265,592]),(25302,[913,511,991,1140,1274,584,546,1357,1029,583,839,522,1136,1200,1018,297,1300,1091,1090,1522,944,1418,679,1220,1140,958]),(28257,[797,1640,718,1149,779,1246,1328,975,1766,1217,984,925,1022,1562,917,988,1364,747,671,1117,1060,1227,722,1111,1316,909]),(25892,[1133,955,1670,1068,678,1355,651,1433,1052,874,1628,1069,1304,653,858,1090,1030,676,817,1213,785,469,900,641,1119,771]),(25977,[859,1062,639,620,1155,1305,1568,1421,499,863,1158,1172,1408,603,1036,1102,789,1331,1011,886,635,1347,447,918,934,1209]),(22007,[802,565,857,815,678,455,942,1150,1281,1165,1044,656,461,751,774,1290,434,626,1459,474,963,1035,509,1137,1175,509]),(24528,[820,1107,486,600,886,1158,1448,807,545,823,1033,824,1667,652,974,1255,729,1302,1185,1057,370,1315,485,719,1058,1223])]
private def n1_1 : LNR := [(25007,[1127,902,815,1125,665,852,1046,793,1076,1080,927,1004,960,1028,929,843,787,921,1004,1098,640,1061,1259,1042,1001,1022]),(23221,[659,1303,948,1037,948,652,1311,1047,490,716,947,733,1205,1466,259,725,928,622,1358,802,1267,986,1234,882,78,618]),(23332,[693,1132,538,1231,856,895,448,580,866,1329,902,1056,887,908,1668,824,1259,1146,965,1256,866,216,501,1211,287,812]),(24480,[1123,1704,1350,716,980,980,406,683,925,490,1156,1162,426,1124,1148,381,1168,897,1125,435,674,1247,841,892,990,1457]),(24581,[1029,897,729,655,1353,1322,796,554,740,1086,1778,509,727,1069,833,787,547,987,252,1101,1332,789,1199,1214,1314,982]),(23531,[650,408,1059,862,1060,1147,967,619,866,957,825,1145,1317,545,1314,977,1425,295,502,460,942,1414,1360,958,817,640]),(25484,[1079,1050,568,864,1017,1346,1479,1203,582,509,1325,658,1369,467,1248,1311,881,1253,1085,1081,448,1431,510,755,678,1287]),(22422,[724,663,677,892,218,947,897,1384,844,1332,1086,583,288,777,997,1102,540,649,1359,439,1253,1135,412,1038,1342,844]),(23898,[938,443,1061,899,1096,444,326,1465,698,756,566,693,1288,1103,845,395,1152,927,847,1630,902,1381,485,1210,1482,866]),(28511,[547,1731,1119,849,1225,1216,1312,1167,1686,1415,479,784,1029,1298,1134,1150,1147,979,722,1185,1048,1187,815,1122,1197,968]),(25867,[526,765,1670,1101,674,1220,688,1371,1325,760,1451,878,1411,897,926,1217,1021,958,1194,1067,629,97,1191,764,1024,1042]),(24895,[1051,494,1013,750,1164,494,175,1235,505,1037,813,922,1283,1156,596,740,1295,1142,1032,1733,987,1387,720,803,1519,849]),(23041,[856,730,588,882,809,775,787,1376,1068,1195,944,832,391,497,847,1094,667,639,1669,329,1106,924,755,1324,1392,565])]
private def n1_2 : LNR := [(23270,[716,935,991,983,660,1029,876,967,1040,976,700,1007,828,736,897,800,682,948,758,1102,849,977,994,967,708,1144]),(24872,[1081,859,620,565,1405,1047,841,517,966,1213,1503,351,817,787,655,908,686,1099,577,1209,1313,649,1401,1217,1211,1375]),(23712,[875,295,1099,755,1119,1194,999,605,920,982,881,1112,1272,616,1432,890,1333,271,515,493,1051,1333,1315,1001,801,553]),(24855,[1290,729,624,1249,963,476,799,1129,1230,885,746,1272,1351,1390,1186,1047,318,1476,700,359,1182,839,1237,474,973,931]),(22752,[860,846,393,995,890,653,600,727,715,1257,934,1087,865,950,1323,1250,1523,1325,858,1157,651,117,539,1275,368,594]),(25339,[969,451,1110,882,1224,729,554,1440,814,887,561,671,1243,1294,833,288,1267,1152,935,1474,933,1420,577,1371,1349,911]),(28802,[557,1860,836,979,972,1296,1169,1069,1682,1244,708,977,1127,1381,1158,1209,1195,845,790,1186,1063,1071,994,1146,1497,791]),(27513,[882,799,1625,1339,769,1498,718,1396,1051,941,1558,952,1189,1000,1032,999,1129,995,1424,1199,576,432,1340,534,1105,1031]),(25528,[1016,921,456,568,494,1231,1646,1232,505,823,1318,884,1317,745,1157,1109,1095,1297,1022,729,667,1248,526,973,1032,1517]),(23030,[959,676,738,954,579,773,710,1466,968,1293,1073,817,368,625,939,1061,566,456,1421,618,1226,1077,489,1006,1548,624]),(25490,[1178,997,512,945,1018,1411,1625,1167,565,755,1234,855,1344,690,951,1121,877,1127,1021,840,389,1466,397,970,761,1274]),(24770,[1014,680,1888,836,742,1121,1052,1143,1501,740,1701,861,1162,984,831,875,822,972,1027,1060,484,301,922,609,922,520])]
private def n1_3 : LNR := [(24139,[881,838,897,923,810,1074,1007,1056,1074,1030,830,995,515,977,895,901,871,947,852,1205,814,1169,1014,759,751,1054]),(25345,[916,830,1505,1423,962,725,1477,455,647,636,627,945,578,801,787,1353,1092,1226,998,995,1484,889,623,987,1194,1190]),(23978,[926,1460,1156,784,592,667,1318,1265,224,1179,969,623,1119,1159,688,547,1019,653,1123,974,1410,768,1375,753,461,766]),(25964,[1031,1546,1116,1100,1111,480,1265,1434,425,1213,1189,893,1159,1209,801,797,886,384,1007,1069,1319,1011,1299,985,333,902]),(22744,[1261,1361,1542,297,772,604,566,574,1028,539,1138,866,605,1097,927,892,1075,1118,994,359,355,1093,853,961,838,1029]),(24369,[786,712,807,591,1376,1035,729,446,787,1549,1485,471,1034,801,370,1090,708,1302,668,1067,993,965,1225,927,1316,1129]),(22722,[476,403,901,947,1006,827,1104,710,1055,805,1030,966,1090,260,1273,862,1515,520,574,439,821,1335,1410,950,902,541]),(22776,[1254,876,544,973,1201,489,753,1317,1259,634,644,948,1211,1123,970,1176,612,1247,453,502,1164,761,921,16,960,768]),(23058,[664,1064,614,1044,1105,893,473,666,926,1291,980,1202,844,886,1192,976,1311,1296,988,1048,1010,468,337,1043,232,505]),(21812,[1034,760,815,844,533,883,960,968,1041,1284,749,644,628,532,914,703,346,581,1695,480,1092,904,461,1046,1362,553]),(24267,[1012,423,998,1109,1100,600,504,1261,759,638,665,665,1286,1267,742,238,1222,1019,871,1492,885,1370,542,1396,1315,888])]
private def n1_4 : LNR := [(23809,[990,874,733,754,766,1019,974,939,1157,797,747,1100,720,807,720,952,913,951,924,1197,934,1054,1102,937,720,1028]),(25024,[1154,861,1383,1520,1084,912,1425,462,522,632,598,1149,632,757,829,1197,1048,949,786,1025,1417,649,557,964,1322,1190]),(24955,[955,1369,1213,906,1015,477,1553,1342,478,1210,1026,811,1071,1253,672,632,936,684,1097,937,1216,855,1318,920,182,827]),(23568,[907,939,536,943,824,772,505,576,657,1576,996,1152,991,1089,1228,1177,1380,1258,971,1113,834,522,437,1036,573,576]),(23006,[1057,1640,1302,621,840,705,318,790,685,680,889,993,590,816,914,683,1239,1055,856,364,499,1044,1094,1039,1087,1206]),(24010,[840,939,833,576,1510,882,693,517,956,1244,1485,380,940,754,881,938,459,906,420,1203,1204,775,1222,992,1079,1382]),(23828,[523,377,996,838,1316,1312,986,766,886,1105,625,1010,1076,657,1379,979,1445,426,907,430,900,1111,1417,676,847,838]),(23952,[1305,818,736,1196,917,767,866,1068,1323,654,756,810,1160,1365,1313,810,528,1493,688,388,1161,827,1040,289,855,819]),(25593,[849,1306,561,811,1053,1220,1406,1056,529,412,1234,905,1577,489,1217,1198,671,1352,1179,1099,471,1359,671,1067,1038,863]),(23956,[1146,763,693,855,903,571,884,1359,1227,1162,1070,950,672,498,1040,1008,439,396,1591,555,1296,945,547,1306,1324,756])]
private def n1_5 : LNR := [(24146,[1071,866,815,917,908,998,934,1048,974,871,755,1174,759,801,721,966,867,919,827,1281,741,995,1241,978,828,891]),(25387,[925,874,1316,1511,1060,715,1473,530,798,594,779,1110,451,920,759,1469,1133,868,981,1037,1352,754,652,909,1190,1227]),(24187,[1010,1070,584,1406,983,605,816,1247,1193,731,663,905,1203,951,1087,862,776,1672,447,385,1227,889,1214,454,924,883]),(23028,[955,981,568,984,979,726,395,713,829,1218,1129,1028,846,1034,1525,1276,1227,811,725,1330,923,470,418,918,328,692]),(25066,[1286,1501,1416,806,1300,987,406,786,910,930,850,1086,588,1091,878,841,1158,978,1058,344,468,1383,881,1031,692,1411]),(23840,[606,799,780,674,1427,1330,892,495,897,1086,1577,609,700,1247,620,743,448,1223,547,876,1065,671,1205,1160,1108,1055]),(24525,[705,303,981,700,977,1040,1004,530,868,1121,915,1274,1234,733,1355,688,1546,604,888,665,1076,1354,1378,655,1077,854]),(25509,[758,864,1638,722,725,1124,809,1389,1501,788,1329,1113,1546,515,599,1032,1134,1016,1090,976,934,170,887,857,911,1082]),(25069,[1017,1016,431,728,1006,1270,1538,1219,420,744,1129,942,1284,795,1296,1104,842,1080,1053,921,305,1105,514,795,1155,1360])]
private def n1_6 : LNR := [(24715,[1141,875,676,1032,898,1035,1021,974,1068,840,933,1054,665,885,830,814,970,934,994,1259,758,1146,1189,963,895,866]),(23989,[547,375,1191,571,1378,923,1050,671,962,1028,836,1132,1043,708,1626,982,1173,446,888,811,975,1283,1375,410,863,742]),(25396,[1267,841,689,1650,1111,820,850,1190,1335,1150,727,1014,1224,1043,976,939,724,1504,696,299,1052,1153,920,331,724,1167]),(21549,[769,841,756,923,928,608,751,599,1053,1288,1311,1283,642,1152,1169,844,1019,1117,783,1002,512,400,181,886,392,340]),(24457,[1208,1476,1357,463,1028,626,213,681,660,858,953,1177,699,1140,669,1070,1268,1159,1134,539,534,1378,1094,864,1118,1091]),(23171,[813,1067,868,814,1347,1188,860,491,820,1254,1434,432,785,598,594,664,555,1105,181,863,1092,725,1244,1182,1147,1048]),(27707,[700,1658,811,750,777,1269,1329,1022,1716,1285,601,747,1004,1544,1137,1159,1260,699,663,1235,1116,1034,682,926,1537,1046]),(26201,[993,820,1524,1003,706,1655,768,1269,1314,888,1340,1034,1261,808,662,821,1260,1096,1359,947,804,252,1075,621,982,939])]
private def n1_7 : LNR := [(23730,[1054,931,693,749,806,945,988,976,1092,894,775,1219,740,802,648,879,938,906,929,1220,875,971,1056,802,892,950]),(24355,[1043,875,1325,1515,1204,746,1338,489,567,518,658,931,555,870,728,1355,1046,877,994,1118,1184,630,649,770,1374,996]),(23201,[879,1249,999,943,776,622,1255,1106,469,1055,860,482,1345,1300,381,719,977,473,1205,821,1234,862,1229,932,308,720]),(23859,[715,1471,874,1026,784,765,1239,1098,409,991,995,732,1362,1369,482,692,917,454,1221,881,1322,900,1157,834,438,731]),(25484,[1226,712,1199,1470,1180,947,1396,422,688,473,773,989,615,1082,669,1531,1237,926,1065,1028,1289,732,627,909,1213,1086]),(24957,[1337,1718,1232,742,1131,805,202,584,974,490,1057,1314,677,1154,1036,707,1074,795,1334,394,594,1132,1033,1218,930,1293]),(24097,[921,669,641,764,1377,1136,883,389,988,1328,1471,428,880,1045,574,693,473,974,554,974,1092,704,1239,1209,1110,1581])]
private def n1_8 : LNR := [(23803,[1118,900,780,763,858,1060,977,981,1039,945,719,1218,694,829,681,813,895,909,872,1223,926,1038,1006,818,839,902]),(24142,[955,934,1368,1352,1282,753,1417,466,633,523,542,1018,627,1020,652,1348,1051,905,821,996,1180,569,619,851,1435,825]),(24267,[814,1396,1076,1075,835,814,1170,1163,298,1028,1008,767,1253,1493,599,691,783,498,1264,999,1169,898,1323,766,370,717]),(23188,[770,1275,887,1049,718,730,1327,1136,387,1038,1075,664,1157,1413,392,663,932,499,1195,718,1129,912,1220,870,347,685]),(22753,[943,1040,524,1000,969,663,681,571,797,1378,903,1018,844,934,1534,956,1257,1155,979,1279,581,121,508,1161,296,661]),(23278,[1153,1531,1261,446,1032,877,184,714,941,522,642,938,710,1030,808,1039,1170,822,1116,256,605,1085,950,1192,855,1399])]
private def n1_9 : LNR := [(23916,[1013,960,893,683,888,1216,874,1006,1024,887,663,1145,775,808,752,947,882,978,851,1192,989,924,1123,860,809,774]),(25010,[1015,841,1478,1347,1093,935,1602,406,538,550,525,934,601,941,885,1174,1092,1244,1038,1044,1231,508,769,870,1281,1068]),(23323,[841,1304,946,818,640,625,1225,1069,231,951,1014,643,1259,1434,580,775,908,522,1192,914,1281,916,1254,811,395,775]),(25538,[1649,892,576,1435,751,533,887,1078,1247,1026,658,915,1316,1106,1266,1114,552,1422,697,588,1025,828,1476,569,1096,836]),(23163,[858,993,566,1200,1078,914,510,746,879,1414,857,936,916,874,1462,1016,1338,1070,854,1085,846,289,363,1211,172,716])]
private def n1_10 : LNR := [(23826,[1029,893,757,770,705,1012,1026,899,1086,944,709,1242,832,816,699,893,834,896,941,1159,830,862,1173,982,923,914]),(25420,[1127,796,1283,1532,1179,849,1403,510,597,530,551,975,730,885,664,1507,1186,911,1001,1053,1296,640,743,1030,1318,1124]),(24225,[806,257,984,991,1072,1099,1143,525,1145,1039,902,934,1185,666,1328,817,1606,268,761,467,925,1505,1388,912,772,728]),(23613,[1287,787,712,1332,790,652,762,1116,1234,690,634,905,1253,1159,1235,933,354,1526,525,485,1215,885,1089,304,890,859])]
private def n1_11 : LNR := [(23839,[1046,804,835,810,802,1102,948,1059,1009,834,757,1148,670,902,776,997,826,929,823,1220,817,964,1189,918,765,889]),(24194,[909,874,619,845,1531,1249,744,505,1010,1132,1659,616,844,878,618,780,468,875,356,931,1311,754,1097,1206,1053,1330]),(24613,[695,327,1134,673,1060,1169,1132,487,956,899,951,1281,1209,801,1625,673,1315,451,957,627,1109,1354,1317,812,872,727])]
private def n1_12 : LNR := [(24300,[790,821,1024,895,894,1249,805,1005,961,938,612,1011,849,1047,906,1028,669,1019,971,1073,904,1053,1102,1036,658,980]),(24820,[664,856,1400,1574,834,788,1486,526,432,604,712,1539,697,915,574,1172,982,1179,752,904,1145,735,759,1163,1422,1006])]
private def n1_13 : LNR := [(25519,[1095,957,809,955,1001,992,979,977,1066,851,820,1148,857,976,918,1104,813,945,1053,1289,802,993,1321,1130,809,859])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 768 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 589824 944 23169536 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 589824 944 23169536 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 589824 944 23169536 cN1 5 9 = true := by decide
private def cP2 : List Nat := [1,2,3,5,6,7,8,10,11,12,13,14,15,16]
private def cSh2 : LNN := [[11,0,1,6,2,3,4,11,7,8,9,10,8,7],[0,11,0,5,6,2,3,10,11,7,8,9,9,8],[1,0,11,4,5,6,2,9,10,11,7,8,10,9],[6,5,4,11,0,1,1,2,3,4,5,6,7,8],[2,6,5,0,11,0,1,6,2,3,4,5,11,7],[3,2,6,1,0,11,0,5,6,2,3,4,10,11],[4,3,2,1,1,0,11,4,5,6,2,3,9,10],[11,10,9,2,6,5,4,11,0,1,1,0,2,3],[7,11,10,3,2,6,5,0,11,0,1,1,6,2],[8,7,11,4,3,2,6,1,0,11,0,1,5,6],[9,8,7,5,4,3,2,1,1,0,11,0,4,5],[10,9,8,6,5,4,3,0,1,1,0,11,3,4],[8,9,10,7,11,10,9,2,6,5,4,3,11,0],[7,8,9,8,7,11,10,3,2,6,5,4,0,11]]
private def cU2 : LU1 := [[(2,8,10,20000),(2,9,11,20000),(2,7,10,20000),(2,8,11,20000),(2,7,9,20000),(2,8,10,20000),(2,7,9,20000),(2,8,11,20000),(2,7,10,20000),(2,9,11,20000),(4,8,13,20000),(4,8,13,20000),(5,7,13,20000),(5,7,13,20000),(6,10,12,20000),(6,11,13,20000),(6,11,13,20000),(6,10,12,20000),(3,9,13,20000),(3,9,13,20000),(2,8,10,20000),(2,8,10,20000),(4,8,13,20000),(2,10,13,20000),(2,10,13,20000),(4,8,13,20000),(2,9,11,20000),(2,9,11,20000),(3,9,13,20000),(2,11,12,20000),(2,11,12,20000),(3,9,13,20000),(2,7,10,20000),(2,7,10,20000),(6,10,12,20000),(2,10,13,20000),(2,10,13,20000),(6,10,12,20000),(2,8,11,20000),(2,8,11,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(2,7,9,20000),(2,7,9,20000),(5,7,13,20000),(5,7,13,20000)],[(6,11,12,20000),(6,11,12,20000),(3,10,13,20000),(3,10,13,20000),(3,10,13,20000),(3,10,13,20000),(6,11,12,20000),(6,11,12,20000)],[(6,7,12,20000),(6,7,12,20000),(3,10,12,20000),(3,11,13,20000),(3,10,12,20000),(3,11,13,20000),(4,9,12,20000),(4,9,12,20000),(5,8,12,20000),(5,8,12,20000),(3,10,12,20000),(3,10,12,20000),(3,11,13,20000),(3,11,13,20000),(6,7,12,20000),(6,7,12,20000),(5,8,12,20000),(5,8,12,20000),(4,9,12,20000),(4,9,12,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(63908,[2541,2131,2741,2196,2165,2182,2435,3253,2332,2525,1863,2087,1816,2379,2391,2371,3019,2648,1928,2452,3112,3091,2610,2239,2881,2520]),(70286,[4717,2571,3304,3850,2806,2613,2181,3291,2845,2688,3777,2173,1340,3071,2369,3741,1337,2017,2548,1384,2187,3552,2537,3335,1674,2378]),(66939,[2990,1251,1397,943,2636,3290,3216,2023,2923,3253,2060,1330,2113,3473,4230,4145,901,1822,3294,3764,2626,2319,3608,1728,2557,3047]),(61732,[639,2329,3979,2605,1750,2830,1851,2745,1972,1393,2657,2793,2390,1742,1953,2885,1630,2806,4215,2724,1318,3108,1651,1239,2456,4072]),(60565,[1690,1105,2192,2038,1917,2143,3186,1181,3419,1193,2877,3516,2939,2408,931,3741,3046,1205,2173,2848,3166,3048,1912,3418,1964,1309]),(70154,[781,4044,2958,2362,3235,1717,2309,1764,2215,4597,3746,2623,2019,4283,1675,2709,3091,1993,1936,3008,2918,2446,2918,2433,2978,3396]),(61869,[2614,2997,1437,2464,3814,1312,1345,3858,2322,3292,1704,2084,4506,1587,885,2257,1517,2052,3561,2201,2372,2422,2745,2276,2854,1391]),(67120,[3033,1857,2768,3080,2115,2576,1854,1226,2155,3244,2051,2411,3533,1569,2832,3049,1761,4245,1452,1964,3575,1373,2083,4241,3242,3831]),(56919,[2789,2458,3050,1875,1315,2942,676,2194,2722,2880,2330,2759,2661,3435,3200,1831,3309,2112,2355,1903,1628,626,1231,1699,2322,617]),(68932,[3776,2592,3278,1713,2826,2603,3884,1585,3412,3441,3333,2061,3232,1226,2644,187,3623,2298,3043,3054,1821,3383,1584,2517,2937,2879]),(64148,[2151,2046,3212,3691,3917,2917,2842,3032,1326,1044,2619,2606,2011,2723,2686,849,2076,1705,1522,4567,2466,1207,2850,3740,2324,2019]),(66300,[1089,4082,1823,2328,2232,3382,2967,2929,1975,2046,3318,1022,2156,1315,3399,3311,3309,3539,2835,1604,1987,2476,3615,4089,2071,1401]),(70842,[3006,2533,2840,2030,3351,3463,3353,2093,3586,3818,2916,3030,3055,990,3819,506,3406,2156,2681,2325,1953,4005,1747,2648,2757,2775]),(54257,[3163,3557,1878,2445,1085,2791,1713,1755,2090,2298,2524,2627,2579,2761,3035,2111,2933,1424,1588,1095,2254,738,1235,478,2105,1995])]
private def n2_1 : LNR := [(65328,[2559,2443,2319,2560,2510,1962,2027,3094,3015,2240,1963,2162,1706,2230,2435,2776,3396,2449,2696,2671,2655,2494,2505,2478,3122,2861]),(66467,[4324,1621,2164,3945,3095,2556,2284,2572,3373,3066,3381,2045,1527,3878,1352,3462,1770,2347,2725,1380,1512,2623,2146,3529,1048,2742]),(69955,[2975,1398,916,3222,2613,1890,3005,3414,1370,2730,3577,3878,3296,2781,3533,2796,3614,3908,2148,3163,2650,2858,2453,1125,2079,2563]),(61741,[736,2161,3542,3496,1983,3641,1981,2271,1747,1734,1948,2671,2365,2259,2207,2788,1623,3003,3663,2458,1269,3726,1453,965,2547,3504]),(60867,[1819,1616,2281,2459,2281,1846,3194,1055,3314,1075,2138,3608,2858,2424,1397,3337,2694,1692,1566,2796,3131,3690,2362,3228,2164,842]),(71035,[1281,4304,3068,2122,2892,2001,2394,2169,2623,4605,2806,3109,2279,3858,1540,2872,2844,2344,1708,3873,2668,2526,2731,2753,2072,3593]),(67228,[1309,3787,1796,2409,2488,4271,3240,2882,2477,1673,3751,1428,2098,2093,2927,2889,3408,3735,2340,1667,1943,1989,3460,3220,2406,1542]),(66417,[2735,1761,2983,2416,2364,2920,1135,1696,2355,2557,2756,2353,3547,1303,2836,2475,1899,4347,904,2282,3476,2305,2051,3680,3282,3999]),(55898,[2580,2212,3497,1576,1299,2387,1216,2286,1767,3605,2158,2965,2264,2586,3448,2484,2946,1581,1905,1297,2120,913,1788,1951,2141,926]),(68526,[3557,2835,3115,2054,3343,2684,3810,1533,3180,3843,2478,1505,3207,1178,3159,1119,3777,1824,3166,2648,2048,3709,1281,2653,2113,2707]),(62977,[2339,2078,1877,3473,3299,3005,3068,3117,1600,1486,2494,2905,1895,2245,2882,742,1758,1031,2692,4236,2916,891,2333,3853,1868,2894]),(61930,[2432,3141,3001,3539,3335,2127,2933,2719,1147,1142,3097,1964,1788,2141,2831,471,1863,1151,1881,3422,3741,1112,3326,2670,1928,3028]),(68651,[3732,2610,2884,2504,1811,3169,3518,1659,3307,3494,3127,2005,3121,1399,2682,498,3834,2086,2731,2977,1448,3927,1973,2527,3087,2541])]
private def n2_2 : LNR := [(64389,[2135,2445,1781,2636,2354,3190,1960,2679,3290,2260,2069,2853,2476,2357,2394,2474,3079,2493,2216,2782,1996,2220,2172,2360,2689,3029]),(66061,[3069,3817,2316,2545,2789,2163,2419,4522,3086,2658,1672,2190,4727,1934,970,1616,1084,2330,2844,2054,2667,2189,3662,1839,2996,1903]),(72570,[2968,2223,1454,3034,2351,994,2960,3187,1803,2050,4122,3867,3564,3176,3185,2464,3683,4569,2956,3409,2807,2446,2691,1192,2988,2427]),(64552,[1262,2704,4129,3255,3003,3104,3082,2214,1337,1930,1318,3195,2410,2485,2677,3133,1474,3377,3762,1842,1597,3474,1558,742,2106,3382]),(61941,[1881,1697,2478,2308,2241,1793,3217,1116,3568,963,1412,3314,3391,2985,2377,2512,2730,2087,1793,2363,3725,4099,2732,2754,1357,1048]),(60133,[2501,2482,2222,2845,3899,2098,2785,2750,726,1012,2618,2694,1800,2018,2774,532,1891,946,2211,3898,2760,1381,2532,3511,2185,3062]),(63971,[1173,3701,2377,2028,2946,3171,3401,2730,2128,1695,3755,1418,1341,1331,2649,2860,3402,3520,1626,1177,1581,2253,4185,3265,2931,1327]),(67457,[2224,2244,2432,3363,1844,2700,1804,1780,2168,3194,2720,1344,3106,1427,3206,3063,1557,4182,1275,1964,4514,2515,1550,4056,3700,3525]),(55668,[2846,2266,3213,1726,980,2869,990,2112,1933,3671,2369,2570,1887,3082,3204,1486,2740,2180,2405,1144,3300,617,1561,1750,2020,747]),(67926,[3535,2392,2972,1016,2982,3021,3453,2005,2885,4226,3415,2589,2909,1028,3277,511,3502,1812,3010,2443,1934,3911,1156,2573,2603,2766]),(66779,[2583,3740,2391,2737,1427,3429,2230,1950,1761,2260,2660,1992,909,1266,1955,3083,3746,3303,3357,2693,1582,3157,5027,4093,2290,1158]),(65625,[2391,2240,3741,3827,3900,2916,2420,3351,1122,1363,2441,2736,1881,2417,3226,1157,2258,1187,1435,4042,2632,1733,2675,3603,2788,2143])]
private def n2_3 : LNR := [(67648,[2897,2500,2640,2794,2962,2673,2330,2760,2950,2145,1780,2354,2050,2880,2339,2711,3581,2436,2758,2129,2985,2462,2509,2189,2823,3011]),(64090,[3942,2006,2420,3107,2378,1787,2407,2826,3406,2449,3609,1890,1564,3941,2498,2518,1161,2485,2565,1040,1210,2993,2328,3391,1269,2900]),(67385,[3371,2079,1820,1307,2961,3820,2472,1429,2634,2756,2595,1682,2080,2843,3675,3755,1151,1911,2939,3872,2831,2443,3584,1501,3266,2608]),(66106,[2903,1845,1934,1127,3239,2833,2369,1163,3061,2416,2586,1607,2200,3051,3710,3351,1251,2384,3135,3876,2452,2195,3850,1463,3632,2473]),(63082,[2076,2026,2644,1452,1870,2107,3302,1604,3078,1121,2490,3407,3173,2443,1316,3365,2597,1922,2351,2650,4343,3591,2377,2975,1431,1371]),(69857,[1292,3708,2774,2149,2742,2307,2462,1734,1995,4927,2473,3071,2581,4459,1391,2490,2924,2693,1982,2931,2690,2680,3308,2745,1956,3393]),(61873,[2870,3408,1304,2883,2859,2156,2007,3730,2472,2943,1547,1884,4686,1933,1025,2287,1610,1603,2503,2098,2038,2602,2818,1758,2917,1932]),(71344,[3297,1640,1636,4134,1320,1735,2746,3237,1858,2822,3509,3379,3145,2412,3290,2643,3939,3482,3087,3928,2414,2812,3271,1473,1837,2298]),(67277,[736,2385,4535,3209,2098,3541,2834,3200,2003,1697,2686,2790,2972,2404,2505,3335,1604,2922,3520,2583,1695,3142,1467,1300,2729,3385]),(57910,[2513,2028,2717,2105,897,2698,1446,2259,2456,3751,2770,2954,1979,2686,2795,1889,2657,2109,3034,1717,2923,274,1223,1974,3181,875]),(69170,[3310,2503,3014,1888,3387,2934,4204,1512,3110,3748,2892,1650,3227,1474,2714,687,3791,2585,3163,2942,1616,3600,1167,2887,2850,2315])]
private def n2_4 : LNR := [(68127,[2902,2229,2502,2393,2208,2883,2589,3082,2810,2442,1748,2792,2252,2910,2317,2534,3274,2410,2634,2064,2876,2440,2656,2669,3207,3304]),(66965,[4103,2233,2780,3066,2543,2161,2040,3146,3842,2173,4144,2150,1460,3637,2033,2468,1186,2838,2164,1563,1510,3651,2480,3012,1755,2827]),(64494,[2994,1391,2433,983,3110,2670,2770,1391,2284,2420,2541,1603,2343,2758,3508,4059,1631,1998,2448,3238,1905,2060,4319,1496,3394,2747]),(63648,[1284,2320,4066,3166,2725,3267,2500,2285,1541,1917,2106,2896,1976,2300,2101,2736,1559,3432,4010,2048,2114,3245,1602,827,2389,3236]),(62755,[2250,2308,1920,1929,2251,2448,2998,672,3081,1171,2951,4285,3138,2463,1695,3037,2519,1366,2274,1887,3986,3365,2286,2803,2219,1453]),(69328,[1771,4204,3053,2672,2356,1701,1884,1366,2451,4560,2307,3271,1999,3339,1645,2554,2949,2298,2129,3485,2545,2880,3838,2838,1817,3416]),(65166,[2420,2584,1649,3341,3211,2388,2049,3654,3412,3588,1907,2114,4371,1694,839,2486,1602,1870,3723,2401,2230,1771,3039,2364,2878,1581]),(68378,[3043,1844,1070,3670,1784,1439,3504,2865,1507,2497,3508,2538,3262,2973,2723,3074,4092,3789,2774,3489,2570,2213,2406,1242,1970,2532]),(65940,[2894,2806,2050,3476,2541,2403,1276,1620,2397,2722,2115,1728,2827,1212,2974,3171,1733,3851,953,2961,3643,2762,1122,3685,3771,3247]),(58975,[2836,3061,3343,1589,1575,2882,1170,2285,2481,3007,1862,2698,2986,3671,3477,2143,2926,2593,1956,2018,2026,594,1121,1914,2278,483])]
private def n2_5 : LNR := [(68031,[2875,2596,2247,2377,2864,2592,2157,3156,2760,2303,1730,2781,1979,2868,2607,2808,3430,2405,2812,2274,2883,2712,2223,2702,3085,2805]),(65722,[4000,2106,2505,3212,2333,1682,2513,3166,3715,2708,3456,2267,1172,3603,2525,2506,842,2628,2513,1424,1474,3278,2540,3330,1482,2742]),(67447,[3147,2087,858,3437,1928,1429,2565,2893,1515,2597,3895,3239,3461,2387,3260,2810,3729,3295,2410,3132,2587,2852,2327,888,2109,2610]),(62195,[1638,2855,3681,3265,1994,2934,2309,2038,1272,1905,1648,3466,1736,1633,2088,2979,1503,3006,3909,2663,1345,3365,1694,1540,2528,3201]),(63834,[1179,1602,2524,2574,2181,1992,3229,1291,4153,1424,2596,3685,3198,2576,2115,3292,2577,1298,2280,2228,3476,3433,2433,2869,2313,1316]),(68944,[1230,4211,2494,2102,2714,1968,2327,1719,2826,4146,3154,2890,2235,3989,1118,2513,2903,2658,2039,3548,2881,2083,2622,2472,2291,3811]),(64780,[2781,2579,1636,3174,2934,3026,2112,3553,2229,3571,1854,1929,4393,2297,458,2343,1659,1872,3301,1970,2448,2392,3335,2264,3022,1648]),(61355,[1270,3720,1145,2157,2353,3171,3382,2611,2340,2072,2346,2278,1235,1283,2822,2606,3041,3880,1887,1525,1281,1898,3997,3359,2246,1450]),(69964,[3280,2155,3309,3141,2498,2294,1742,1172,1960,2690,2327,2554,4017,1494,3122,3336,2114,3775,1483,1787,3507,1741,2490,4454,3572,3950])]
private def n2_6 : LNR := [(66681,[2701,2380,2198,2755,2621,2517,2510,2840,3015,2288,1687,2437,2126,2908,2432,2658,3562,2138,2715,2388,2299,2406,2230,2626,3257,2987]),(64713,[3223,3502,1848,3001,3258,2258,1910,3510,2645,3177,1385,2557,3613,1285,826,2574,1522,2351,3153,2546,2289,2414,3649,2130,2980,1107]),(76038,[3008,2189,1916,4268,2373,2135,3376,3323,2636,2933,3667,3952,3491,2444,3859,3599,3601,3558,2485,3690,2570,2202,2880,1512,2050,2321]),(61011,[1441,2647,3650,2853,2126,2745,3477,2127,1576,1596,1260,2600,2344,2028,2052,3146,1669,3628,3813,2481,1551,2479,1266,1392,1609,3455]),(62465,[1358,1602,2216,2312,2472,1988,3221,921,3362,1122,2399,4066,3060,2842,1796,2243,2567,2131,2205,1568,3879,3713,2751,2873,2461,1337]),(67896,[1373,5056,2502,2551,2605,1926,1658,1795,2434,3552,3226,2560,2400,3816,1877,2510,2798,1568,1867,3244,3182,2838,2875,1991,1878,3814]),(64691,[2399,1859,2961,3245,3431,3430,3366,3444,958,1670,2422,2944,2085,2875,2557,538,1799,1197,1756,4019,2917,1280,2827,3855,2240,2617]),(68231,[1013,4060,1410,2791,2250,3735,3338,3172,1925,2201,3078,1817,1815,1750,3833,3201,2922,2897,2979,1072,2578,2768,3544,3905,2409,1768])]
private def n2_7 : LNR := [(67995,[2762,2357,2337,2334,2678,2531,2446,3233,2732,2242,1904,2525,2147,2716,2343,2813,3516,2300,2780,2175,2754,2713,2457,2728,3202,3270]),(65451,[4117,2324,2413,2924,2039,1925,2688,3333,3417,2311,3289,2692,1249,3680,2287,2597,577,2961,2153,1470,1602,3106,2623,3339,1529,2806]),(65465,[2819,1707,1795,947,2830,3441,2142,1565,2905,2412,2099,1906,2406,3075,4081,3348,1383,2218,2708,3620,2018,2661,3969,1497,3195,2718]),(64713,[2860,1604,1933,954,2616,2897,2401,1359,3115,2358,2366,1393,2519,2978,3721,3251,1283,2006,3004,3775,2467,2014,3973,1426,3264,3176]),(66877,[4298,2508,2857,2893,2106,1643,2499,2992,3476,2098,3970,2162,1788,3860,2061,2687,1069,2668,2747,1658,1258,2956,2411,3587,1931,2694]),(62582,[1825,1875,1938,2256,2133,2686,3287,1051,3193,889,1972,3512,3488,3261,1484,3098,2748,1813,2247,2134,3869,3597,2479,3188,1424,1135]),(71982,[1041,4161,3311,2152,3150,1888,2017,1942,2497,4475,3203,3361,2365,4281,2054,2002,2781,2536,2225,2552,3246,2681,3599,2525,2205,3732])]
private def n2_8 : LNR := [(68473,[2590,2681,2530,2298,2711,2299,2408,3188,2845,2393,1632,2758,2120,2721,3040,2879,3201,2355,2829,2005,3031,2648,2505,2754,3034,3018]),(66687,[4036,2695,2611,2851,2425,1473,2655,3058,3424,2450,3592,2111,1859,4047,2712,2897,846,2583,2512,1627,1488,3108,1859,3547,1645,2576]),(64376,[3230,2111,1478,1059,2580,3382,2502,1209,2257,2218,1979,1311,2732,3495,3738,3283,1661,2077,2897,3611,1979,2582,3678,1484,3074,2769]),(64397,[3384,1609,1976,837,2920,3284,2596,1412,2576,2370,2060,1703,2106,2765,3307,3607,1499,2118,2600,3844,2196,2538,3996,1267,2953,2874]),(63359,[685,2515,3852,3481,2053,2978,3354,2270,1849,1840,1717,2911,2536,2108,2443,3243,1294,3213,3698,2306,1248,2884,1183,1490,2838,3370]),(63149,[1770,1941,2639,1300,1703,1893,2989,1436,2606,1019,2944,2978,3459,3045,1398,2886,2560,2178,2819,2452,4880,3687,2197,3303,2122,945])]
private def n2_9 : LNR := [(68326,[2958,2661,2653,2405,2890,2202,2535,3059,2868,2200,1754,2612,2077,2686,2649,2790,3299,2292,2868,2182,3081,2285,2503,2603,3072,3142]),(66636,[4408,2822,2870,3259,2198,1676,2677,2979,3298,2060,3708,2019,1557,3845,2306,2636,908,2685,2448,1528,1633,3198,2401,3212,1860,2445]),(63483,[2618,1622,1683,1182,2600,2949,2474,1420,2608,2454,2078,1030,2047,3104,3635,3008,1513,2200,2751,3695,2155,3086,3899,1345,3786,2541]),(72710,[2800,2070,1335,3632,2390,1281,2835,3068,2003,2347,3788,3831,3695,3162,3757,2912,3701,4221,2696,3481,2406,2256,2569,1573,2678,2223]),(64428,[1685,2791,4074,2242,1763,2952,2802,2989,1026,2041,2276,3156,2251,1895,1608,3584,1466,3019,4647,3001,1687,2859,1101,1708,2493,3312])]
private def n2_10 : LNR := [(70361,[3005,2894,2646,2511,2647,2683,2615,3147,2867,2365,1883,3077,2057,2720,2791,3054,3192,2212,2829,2468,2941,2414,2490,2846,3300,2707]),(66926,[3949,2381,2801,3161,2310,998,3088,2949,3112,2574,3702,1997,1704,4048,2475,2697,833,2730,2678,1323,1643,2831,2416,3632,2319,2575]),(64242,[2624,3270,1954,2177,3151,2065,2037,4340,2347,3183,1673,2216,5036,1753,1054,2353,1425,2046,2485,2138,1991,2592,3142,2162,3409,1619]),(70733,[3116,1440,1484,2981,2281,1586,3801,4153,1576,3192,3254,3320,2995,2196,3522,3424,3389,4054,2117,3770,3057,2839,2469,1078,1314,2325])]
private def n2_11 : LNR := [(69496,[2977,2734,2663,2244,2671,2721,2410,3182,2501,2166,1636,2867,2488,3239,2867,2579,3333,2591,2822,2213,2782,2625,2521,2844,3029,2791]),(69506,[1076,3937,2771,1940,3278,2060,2206,2030,2815,4422,2599,3039,2312,3935,1487,2803,2982,2529,1945,3638,2698,2049,2951,2785,1315,3904]),(65579,[2591,3113,1983,2966,3819,2342,2374,4231,3508,3180,1350,2585,4113,1390,1111,1659,890,2992,2644,1841,2927,2218,3726,1497,3024,1505])]
private def n2_12 : LNR := [(68782,[2824,2293,3364,2119,2692,2616,2823,3252,2602,2375,1982,2106,2446,2744,2676,2818,3217,3010,2532,2095,3256,2431,2685,2459,2596,2769]),(63526,[3854,2081,2683,2202,2282,1430,1302,3479,3494,1862,3794,2451,1348,3326,3016,2250,1100,2376,2966,1436,1666,3635,2176,3294,895,3128])]
private def n2_13 : LNR := [(63918,[2056,1856,2534,2028,2340,2449,2399,3058,3184,2475,2370,2054,2108,2222,2063,2717,3272,2311,2419,2602,2558,1878,2594,2618,2681,3072])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2528 166160384 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2528 166160384 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2528 166160384 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,3,5,6,7,8,9,10,11,12,13,15,16]
private def cSh3 : LNN := [[11,0,1,2,3,4,5,6,7,8,9,10,7,11],[0,11,1,6,2,3,4,5,11,7,8,9,8,7],[1,1,11,4,5,6,2,3,9,10,11,7,10,9],[2,6,4,11,0,1,1,0,2,3,4,5,7,8],[3,2,5,0,11,0,1,1,6,2,3,4,11,7],[4,3,6,1,0,11,0,1,5,6,2,3,10,11],[5,4,2,1,1,0,11,0,4,5,6,2,9,10],[6,5,3,0,1,1,0,11,3,4,5,6,8,9],[7,11,9,2,6,5,4,3,11,0,1,1,2,3],[8,7,10,3,2,6,5,4,0,11,0,1,6,2],[9,8,11,4,3,2,6,5,1,0,11,0,5,6],[10,9,7,5,4,3,2,6,1,1,0,11,4,5],[7,8,10,7,11,10,9,8,2,6,5,4,11,0],[11,7,9,8,7,11,10,9,3,2,6,5,0,11]]
private def cU3 : LU1 := [[(2,9,11,20000),(2,9,11,20000),(3,9,13,20000),(3,9,13,20000),(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,11,13,20000),(6,11,13,20000),(7,10,13,20000),(7,10,13,20000),(4,8,13,20000),(2,11,12,20000),(2,11,12,20000),(4,8,13,20000),(3,9,13,20000),(3,9,13,20000),(7,10,13,20000),(2,10,13,20000),(2,10,13,20000),(7,10,13,20000),(2,9,11,20000),(2,9,11,20000),(5,11,12,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(5,11,12,20000),(2,10,13,20000),(5,13,13,20000),(5,13,13,20000),(2,10,13,20000)],[(2,8,10,20000),(2,8,10,20000),(4,8,12,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(3,9,12,20000),(3,9,12,20000),(3,9,12,20000),(2,11,13,20000),(2,11,13,20000),(3,9,12,20000),(7,10,12,20000),(7,10,12,20000),(6,11,12,20000),(2,11,13,20000),(2,11,13,20000),(6,11,12,20000),(2,8,10,20000),(2,8,10,20000),(4,8,12,20000),(5,8,13,20000),(4,8,12,20000),(5,8,13,20000)],[(6,8,12,20000),(6,9,13,20000),(6,9,13,20000),(6,8,12,20000),(7,8,13,20000),(7,8,13,20000),(3,11,12,20000),(3,11,12,20000),(4,11,13,20000),(4,10,12,20000),(4,11,13,20000),(4,10,12,20000),(5,9,12,20000),(5,10,13,20000),(5,10,13,20000),(5,9,12,20000),(3,11,12,20000),(4,11,13,20000),(4,11,13,20000),(3,11,12,20000),(6,8,12,20000),(7,8,13,20000),(6,12,13,20000),(6,12,13,20000),(6,8,12,20000),(7,8,13,20000),(6,9,13,20000),(5,9,12,20000),(6,12,13,20000),(6,12,13,20000),(6,9,13,20000),(5,9,12,20000),(4,10,12,20000),(5,10,13,20000),(5,10,13,20000),(4,10,12,20000)],[],[(5,12,13,20000),(5,12,13,20000),(5,12,13,20000),(5,12,13,20000)],[(6,12,13,20000),(6,12,13,20000),(6,12,13,20000),(6,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(23071,[1120,908,713,1301,993,819,1098,1181,1147,845,1108,969,1149,1051,1398,1185,973,1041,1035,1126,1002,909]),(23170,[871,1299,1576,1193,1041,1554,1287,1399,780,952,818,1087,974,1026,1479,943,1216,1025,729,869,55,997]),(25146,[466,566,1287,1485,1300,1254,1149,1117,829,1306,1534,1529,728,1660,1015,1321,749,1392,1068,1084,1390,917]),(25767,[1472,929,580,878,1447,1288,1487,1083,470,1576,944,1293,1708,742,1130,1220,969,1528,1170,1136,1100,1617]),(24170,[1212,1100,1280,845,537,1252,407,1259,1501,1548,1371,1048,1263,825,1268,637,900,1407,518,1663,1387,942]),(23737,[782,1281,1069,598,1327,616,841,769,1315,733,1669,1185,1014,927,875,1689,1571,1360,725,1023,819,1549]),(22270,[1048,1029,1200,534,583,647,1301,665,1054,1247,818,1826,1122,1163,1459,876,926,396,1192,673,1314,1197]),(24363,[1291,1062,1281,1544,1455,924,773,819,1500,792,639,1447,1672,1350,638,576,1389,1426,1266,853,946,720]),(25004,[1370,1261,1309,1048,1034,879,1331,1007,1333,701,968,1056,563,1327,864,952,698,1208,1671,1965,882,1577]),(21433,[507,1079,909,1259,1270,737,1313,844,842,1449,1002,435,520,599,1156,258,1398,1187,1274,875,1284,1236]),(22892,[1709,1337,996,1712,645,1525,1075,548,1350,1242,1201,695,785,952,584,1321,727,829,966,479,1053,1161]),(24377,[1571,1193,980,629,1861,1205,1356,1844,1329,914,1337,1277,650,782,824,988,1142,570,993,880,1419,633]),(23337,[1293,780,1357,869,1076,1244,716,1101,1166,546,328,854,369,1162,1130,1335,686,1254,1739,1576,1000,1756]),(21174,[505,1074,964,833,724,1572,1096,792,669,540,945,690,1704,1080,416,1196,1182,526,1096,1587,1391,592])]
private def n3_1 : LNR := [(22918,[1172,1137,742,1205,1039,790,1049,1202,1121,846,962,850,1096,1140,1332,1250,1010,1033,924,1054,1098,866]),(25267,[618,1054,1551,1590,1371,1121,1147,1074,730,1240,1545,1333,725,1498,1272,1259,569,1477,1001,932,1515,645]),(24378,[1287,910,1408,1543,1444,845,614,975,1432,771,704,1374,1780,1189,801,597,1358,1314,1451,803,921,857]),(25928,[1581,905,702,911,1349,1174,1692,1060,493,1468,1084,1312,1753,753,1211,1285,830,1650,1126,1254,1008,1327]),(24150,[1261,1033,1271,819,629,1345,424,1221,1571,1423,1379,1074,1282,804,1400,602,828,1419,553,1572,1351,889]),(22997,[759,976,1088,712,1484,680,731,559,1391,760,1701,1238,937,847,977,1606,1434,1267,704,937,661,1548]),(22765,[1038,1213,1297,418,650,656,1245,671,1042,1308,784,1658,1187,1350,1521,968,930,512,1213,622,1335,1147]),(22675,[404,1162,976,763,934,1725,1196,876,1030,454,1322,792,1529,736,1033,1098,1002,762,1622,1247,1331,681]),(24946,[1441,1393,1500,1014,1221,884,1240,971,1273,676,822,716,703,1357,836,1042,623,1064,1521,1881,1068,1700]),(21852,[567,961,755,1080,953,847,1430,1073,966,1221,973,486,662,886,1001,189,1519,1431,1064,768,1491,1529]),(23215,[1696,893,935,1582,869,1702,992,423,1409,1376,1317,622,793,1058,813,1295,787,741,1068,483,1090,1271]),(19789,[534,836,728,1167,1071,786,1132,871,485,1374,616,531,849,1047,450,343,1497,1027,594,1258,1274,1319]),(25279,[1551,955,1345,899,759,872,1485,1095,1134,651,1183,960,569,1705,1018,916,967,1247,1677,1981,905,1405])]
private def n3_2 : LNR := [(22529,[1129,809,766,1274,1014,937,1094,1139,1127,778,861,997,979,988,1370,1170,981,1114,959,1073,1025,945]),(22435,[708,1258,1161,611,1413,634,772,785,1204,574,1526,1213,1022,755,861,1657,1338,1357,574,766,650,1596]),(22640,[1006,925,1216,562,653,605,1192,649,1075,1389,722,1839,1153,1255,1501,1026,983,234,1250,816,1385,1204]),(24114,[1174,824,1395,1481,1413,914,747,901,1600,966,645,1428,1654,1201,578,613,1364,1487,1478,693,797,761]),(26541,[1473,1087,622,844,1725,1363,1448,920,566,1533,975,1106,1827,855,1377,1349,878,1501,1136,1176,1240,1540]),(23587,[1232,1119,1228,835,589,1339,275,1237,1520,1450,1279,1143,1143,791,1316,570,732,1391,490,1599,1291,1018]),(23519,[1612,1092,974,1505,527,1625,1185,748,1374,1146,1401,726,938,1058,715,1104,808,1013,1105,200,1117,1546]),(24526,[1546,1236,965,579,1742,1251,1401,1952,1398,947,1263,1270,578,751,764,976,1194,711,1008,836,1498,660]),(22303,[421,1164,918,782,735,1694,1205,876,1021,383,1336,733,1751,812,844,1049,949,683,1487,1384,1408,668]),(25509,[1447,1199,1465,926,1194,887,1203,993,1300,743,872,795,451,1351,1047,1029,762,1281,1965,1886,993,1720]),(23805,[1842,923,1577,704,1349,919,1124,1811,752,1022,1180,819,910,693,752,1462,1598,583,1073,982,1379,351]),(23441,[1809,1275,628,1682,550,1653,983,322,1140,1343,1456,1133,731,1203,639,1252,1190,776,951,827,847,1051])]
private def n3_3 : LNR := [(22810,[1085,1120,708,1126,984,769,892,1370,969,1067,1099,882,1121,1239,1152,1188,994,975,1160,1084,895,931]),(25061,[862,1108,1446,1314,1016,1612,1464,1369,1120,1114,920,1052,1133,1295,1603,1037,1426,800,734,1158,257,1221]),(25125,[701,974,1533,1637,1182,1146,904,1316,386,1078,1509,1521,801,1431,990,1309,855,1295,1058,952,1552,995]),(25624,[767,1047,1427,1675,1238,1228,781,1264,385,1103,1427,1503,820,1536,1050,1314,951,1214,1033,1041,1670,1150]),(25172,[813,1147,1406,1335,1014,1648,1423,1403,1129,1149,852,1061,1136,1319,1539,1057,1540,775,706,1141,314,1265]),(25721,[1474,1223,773,1078,1408,1069,1677,1093,595,1486,1107,1294,1812,601,1042,1183,793,1390,971,1234,1056,1362]),(22275,[1195,1022,1218,647,773,1344,331,1080,1124,1432,1140,1040,1099,947,1082,589,865,1357,432,1611,1144,803]),(23344,[685,933,1014,865,1448,683,757,650,1468,899,1469,1122,1088,814,1009,1738,1399,1102,654,1076,938,1533]),(22225,[1159,919,1572,511,602,581,1197,773,960,1273,710,1364,1221,1219,1383,1161,966,515,1141,621,1365,1012]),(26048,[1437,1320,1318,1099,1126,898,1306,961,1358,759,897,882,656,1417,1010,1101,799,1067,1586,2154,1217,1680]),(21667,[486,1082,1080,1339,1242,548,1586,835,1003,1336,1174,275,668,661,1243,225,1240,1242,1055,913,1302,1132])]
private def n3_4 : LNR := [(23160,[950,1201,694,1181,957,819,932,1325,1093,1205,1010,962,1073,1156,1125,1306,1033,1041,1208,1108,917,864]),(25875,[895,1142,1466,1286,1183,1668,1404,1317,1111,1293,889,979,1110,1381,1655,1138,1599,776,774,1217,355,1237]),(25578,[713,1014,1453,1763,1057,1111,1000,1222,462,1039,1469,1504,861,1454,1086,1347,959,1289,969,1079,1705,1022]),(25453,[763,992,1467,1733,1091,1114,935,1316,411,1023,1468,1509,828,1482,1088,1298,913,1292,986,1023,1661,1060]),(22892,[1099,990,1128,1461,1555,941,653,683,1332,887,370,1309,1539,1370,592,626,1324,1143,1089,1002,1052,747]),(25206,[1355,1070,785,934,1513,1223,1468,1094,597,1460,855,1207,1716,671,1224,1338,615,1545,1009,1007,1041,1479]),(23915,[1444,1036,1587,702,671,1134,414,1257,1271,1461,1188,721,1221,837,1343,907,1053,1500,677,1415,1348,728]),(23515,[1001,1066,939,734,1121,694,938,638,1259,726,1704,1350,988,982,905,1597,1678,1331,666,1010,773,1415]),(22566,[454,1225,935,754,774,1734,1318,932,1063,272,1441,773,1622,744,954,1034,977,785,1561,1209,1347,658]),(24759,[1338,1533,1352,1066,1126,984,1226,943,1152,712,862,1134,363,885,945,1027,792,1158,1834,2002,880,1445])]
private def n3_5 : LNR := [(22772,[1029,1057,759,1250,961,752,841,1297,1013,1127,1096,922,1145,1100,1205,1190,983,925,1211,1101,852,956]),(25406,[875,1181,1508,1319,1019,1638,1388,1452,1083,1018,780,1024,1158,1203,1614,1127,1578,807,732,1192,384,1326]),(25575,[708,951,1335,1695,1073,1169,917,1353,506,939,1456,1595,892,1499,1085,1309,901,1216,957,1053,1763,1203]),(22588,[1008,1080,1384,394,602,629,1299,802,1039,1441,828,1561,1122,1338,1253,999,949,559,1255,704,1243,1099]),(24728,[1387,893,1386,1438,1469,907,748,901,1423,793,654,1216,1720,1319,879,699,1514,1385,1390,789,1096,722]),(25551,[1610,912,612,1007,1174,1157,1617,1045,516,1421,1040,1408,1673,611,1084,1206,1070,1486,1121,1346,1083,1352]),(23085,[1139,1068,1223,657,694,1510,166,1151,1295,1419,1125,1111,980,703,1365,718,918,1501,776,1434,1174,958]),(23820,[1454,1215,923,795,1730,1175,1315,1893,1334,1102,1142,1379,465,606,705,1044,1230,461,1007,957,1311,577]),(21913,[345,1157,941,760,957,1761,1287,772,1020,448,1301,688,1660,799,735,1129,840,597,1507,1350,1278,581])]
private def n3_6 : LNR := [(22981,[1094,1041,633,1171,959,851,866,1259,1004,1121,1175,1001,1057,1216,1195,1145,1031,964,1267,1148,840,943]),(24830,[904,1050,1360,1280,945,1632,1441,1449,1076,1027,884,1124,1166,1399,1463,942,1558,740,586,1167,326,1311]),(23413,[983,952,1328,769,1353,596,729,679,1193,913,1591,960,1085,771,852,1785,1641,1083,835,1093,861,1361]),(22667,[1126,1159,1246,526,563,708,1261,628,979,1278,749,1717,955,1204,1402,1083,1120,738,1272,695,1249,1009]),(25245,[1243,1143,1266,1562,1472,799,983,889,1582,989,959,1414,1712,1319,756,548,1384,1326,1317,937,985,660]),(23918,[1413,866,649,864,1417,1236,1444,947,327,1496,845,1245,1657,793,731,1106,861,1317,899,1409,987,1409]),(23051,[1593,1034,894,1728,729,1667,1186,472,1516,1396,1215,702,793,984,682,1361,681,793,935,530,1042,1118]),(23324,[1507,1025,1110,734,1727,1158,1328,1982,1187,1006,1142,1179,508,620,718,1062,1189,514,966,832,1359,471])]
private def n3_7 : LNR := [(22723,[1047,1120,676,1117,936,810,910,1348,1030,1071,1035,921,1116,1257,1135,1249,943,1042,1117,1052,881,910]),(23770,[1308,1401,1061,796,644,1431,293,1028,1209,1467,1292,1247,934,802,1313,654,1109,1441,732,1579,1151,878]),(22985,[767,1037,1094,821,1361,526,949,646,1354,798,1823,1222,1154,834,867,1462,1380,1073,615,1056,740,1406]),(21343,[1066,1087,1290,491,730,682,1121,586,809,1367,590,1541,1087,1280,1190,986,947,339,1034,769,1277,1074]),(24705,[1255,1254,1168,1465,1529,967,612,990,1440,748,597,1372,1750,1218,833,675,1354,1271,1310,770,1110,1017]),(22066,[577,963,861,1262,974,650,1461,1071,1036,1304,830,330,670,793,1113,411,1626,1393,1039,849,1532,1321]),(24103,[1594,1335,1260,1662,527,1442,1183,850,1307,1527,1313,619,911,826,549,1454,871,863,1262,395,1038,1315])]
private def n3_8 : LNR := [(23173,[1091,1034,705,1232,998,832,862,1334,1071,1140,1122,958,1105,1132,1255,1226,962,909,1262,1069,903,971]),(25239,[822,1275,1500,1300,906,1565,1400,1550,1049,1179,756,988,1217,1180,1353,1133,1637,726,732,1204,426,1341]),(25829,[611,1047,1481,1625,1133,1230,894,1306,473,1147,1388,1458,825,1478,1067,1445,942,1388,1139,1020,1685,1047]),(25927,[800,1000,1435,1768,1121,1095,996,1247,498,1140,1388,1425,796,1488,1013,1444,1074,1341,1022,1124,1783,929]),(25587,[1341,930,401,933,1355,1345,1754,924,649,1469,769,1414,1640,714,1187,1494,890,1806,1047,1304,1051,1170]),(23933,[1125,871,1305,816,654,1284,403,1307,1750,1538,1176,1098,1248,736,1348,726,605,1437,440,1702,1438,926])]
private def n3_9 : LNR := [(23386,[1113,1236,725,1122,972,820,858,1334,1023,1178,1153,862,1163,1312,1118,1194,1031,989,1209,1031,948,995]),(25972,[940,1197,1423,1270,936,1621,1481,1472,1114,1204,948,1026,1191,1387,1430,1093,1742,759,727,1260,452,1299]),(26010,[678,822,1340,1776,1024,1260,909,1348,586,1104,1505,1631,882,1338,1047,1317,987,1202,1210,1166,1723,1155]),(24515,[1004,923,1370,1574,1570,934,785,931,1606,1103,623,1448,1548,1227,793,711,1187,1506,1551,850,703,568]),(25425,[1354,537,688,896,1522,1251,1634,1043,584,1719,786,1084,1664,863,1223,1522,770,1605,1079,1285,1019,1297])]
private def n3_10 : LNR := [(22955,[1064,1134,717,1080,997,836,847,1330,959,1186,1179,923,1084,1257,1087,1146,1035,986,1271,1055,815,967]),(25223,[888,1213,1395,1314,981,1696,1369,1397,1015,1147,775,1041,1039,1259,1515,1107,1690,765,760,1240,348,1269]),(22855,[1001,1472,1331,493,769,588,1299,451,1038,1446,667,1594,921,1358,1541,1177,1018,623,1232,736,1285,815]),(24392,[969,785,1310,1507,1500,1070,712,927,1632,1150,428,1534,1482,1162,706,851,1381,1551,1620,750,809,556])]
private def n3_11 : LNR := [(23119,[930,1237,737,1092,967,863,880,1349,1080,1281,1039,942,1086,1209,988,1277,988,991,1238,1032,900,1013]),(22746,[673,935,1181,877,1387,397,1044,595,1445,749,1701,1301,985,761,937,1666,1277,1291,556,1074,586,1328]),(21325,[981,782,1307,514,728,579,1345,520,1039,1333,640,1664,944,1426,1577,1131,661,609,975,636,1184,750])]
private def n3_12 : LNR := [(23398,[1170,1173,936,813,1086,1011,1036,1273,1033,1060,1274,902,1112,1465,1017,956,877,1253,1072,848,929,1102]),(25991,[1139,1292,1259,1171,1502,1773,1087,1116,994,875,1031,1019,1184,1290,2054,957,1639,713,806,982,683,1425])]
private def n3_13 : LNR := [(23281,[1070,1387,764,812,1016,1057,999,1159,1133,892,938,1001,1040,1216,1044,1115,1074,1384,1014,836,1160,1170])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 768 22 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 589824 1077 25518438 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 589824 1077 25518438 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 589824 1077 25518438 cN3 5 9 = true := by decide
private def cP4 : List Nat := [1,2,3,5,6,7,8,9,10,11,12,13,15,16]
private def cSh4 : LNN := [[11,0,1,6,2,3,4,5,11,7,8,9,8,7],[0,11,0,5,6,2,3,4,10,11,7,8,9,8],[1,0,11,4,5,6,2,3,9,10,11,7,10,9],[6,5,4,11,0,1,1,0,2,3,4,5,7,8],[2,6,5,0,11,0,1,1,6,2,3,4,11,7],[3,2,6,1,0,11,0,1,5,6,2,3,10,11],[4,3,2,1,1,0,11,0,4,5,6,2,9,10],[5,4,3,0,1,1,0,11,3,4,5,6,8,9],[11,10,9,2,6,5,4,3,11,0,1,1,2,3],[7,11,10,3,2,6,5,4,0,11,0,1,6,2],[8,7,11,4,3,2,6,5,1,0,11,0,5,6],[9,8,7,5,4,3,2,6,1,1,0,11,4,5],[8,9,10,7,11,10,9,8,2,6,5,4,11,0],[7,8,9,8,7,11,10,9,3,2,6,5,0,11]]
private def cU4 : LU1 := [[(2,9,11,20000),(2,8,11,20000),(2,8,10,20000),(2,9,11,20000),(2,8,10,20000),(2,8,11,20000),(4,9,13,20000),(4,9,13,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(3,10,13,20000),(3,10,13,20000),(2,9,11,20000),(2,9,11,20000),(4,9,13,20000),(2,11,13,20000),(2,11,13,20000),(4,9,13,20000),(3,10,13,20000),(3,10,13,20000),(2,8,11,20000),(2,8,11,20000),(6,11,12,20000),(7,11,13,20000),(2,11,13,20000),(2,11,13,20000),(7,11,13,20000),(6,11,12,20000),(2,8,10,20000),(2,8,10,20000),(5,8,13,20000),(5,8,13,20000)],[(6,8,13,20000),(6,8,13,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(6,8,13,20000),(6,8,13,20000)],[(6,8,12,20000),(6,8,12,20000),(7,8,13,20000),(7,8,13,20000),(3,11,12,20000),(3,11,12,20000),(4,10,12,20000),(4,10,12,20000),(5,9,12,20000),(5,9,12,20000),(3,11,12,20000),(3,11,12,20000),(6,8,12,20000),(7,8,13,20000),(6,8,12,20000),(7,8,13,20000),(5,9,12,20000),(5,9,12,20000),(4,10,12,20000),(4,10,12,20000)],[],[],[],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(63670,[2373,2825,2949,2762,2468,2087,2062,2348,2643,2832,1312,2420,2507,2193,2639,3172,2333,2190,3102,1991,2584,2402,2108,2520,2494,2354]),(65124,[1738,2372,1530,984,1426,3705,1954,1781,2942,3171,2785,2351,2997,2003,4204,3540,2299,3454,1455,2984,3120,863,2630,3427,2658,2751]),(63346,[1616,3529,1575,1442,2101,3248,2582,2356,273,1949,2886,2912,2724,3486,1758,3009,1336,714,2804,1950,2237,3775,2361,3101,4043,3579]),(59352,[2608,3911,951,2787,3507,1455,1384,1703,2365,1776,2912,3953,1756,1479,2650,1529,1921,2938,2096,977,2384,2115,3337,2536,1364,2958]),(59571,[1041,742,2096,1812,2757,990,2398,3133,1974,1525,1788,2938,3740,1730,1191,2728,3101,2899,2107,2931,3642,3577,2746,2705,1382,1898]),(65875,[1739,2780,2442,2403,4179,3360,1914,4122,3656,1799,1701,2383,1943,4249,3429,1474,2121,2679,1797,3103,1477,2861,1763,2359,2391,1751]),(57635,[3512,2115,2882,1093,2536,2337,2420,1807,1074,3644,2150,3396,1052,3209,1367,2233,2221,2284,2552,3841,2463,1259,849,2405,558,2376]),(62050,[2178,1013,3443,3147,3984,2452,2407,2059,1975,1610,3039,2294,2297,2169,2826,3018,2788,740,2389,2901,1811,622,3804,1392,2815,2877]),(62806,[3043,2450,3441,1603,2168,3039,1329,2378,2968,3990,3349,1273,2003,1631,1592,2465,3072,2250,1965,2043,603,3798,3705,2968,1715,1965]),(58832,[3069,739,2238,1721,2206,2222,2731,3320,1816,3007,2405,2281,2337,1974,3298,1580,2405,3235,2665,418,1954,2673,1767,396,3354,3021]),(63094,[3332,2596,1963,3733,1740,2009,2982,2017,2803,1666,2757,3445,2280,239,2299,2243,2779,2389,2042,4201,1689,3083,890,2400,3445,2072]),(71854,[3788,2939,1977,2843,1351,2080,2502,2340,4447,2467,2797,2035,2432,4000,1564,2386,3027,2747,2794,3200,4097,2828,3582,983,2579,4069]),(62162,[3198,2747,2244,3364,1150,2330,2544,3551,2610,1407,3117,3025,2644,413,1757,2332,1968,2095,2947,4262,1698,2018,1393,2238,3639,1471]),(63349,[3244,322,1934,3360,2410,2086,3771,3502,1709,3271,2917,2088,1463,2665,3069,2956,1869,4321,2065,235,2194,2342,1859,2150,3406,2141])]
private def n4_1 : LNR := [(60342,[1799,2658,3044,2176,2134,1544,1646,2464,2591,2507,2347,2613,2516,2473,2671,2782,2337,2003,2760,1819,1963,2330,1927,2370,2105,2763]),(61945,[2297,2325,1708,0,2694,3633,2538,1558,2987,2595,2225,1917,4070,1539,3504,3558,2300,3351,1381,2867,2102,1449,2157,2190,2088,2912]),(60591,[1660,540,2804,3414,3947,2627,2483,1497,1866,2344,2495,2189,1890,1832,2633,2719,2526,872,2108,3260,1816,2054,3582,975,2701,3757]),(57465,[2664,3946,1101,3054,3291,2751,1808,1916,2184,1971,1543,2967,1823,824,2172,1547,1730,3048,2274,1127,2545,2300,3283,1838,742,3016]),(60377,[1297,550,1581,2183,2862,1312,2085,2948,2244,2075,1546,3320,3733,2124,804,2779,2836,3215,2247,2673,3424,3232,3055,2997,1630,1625]),(65330,[2123,2346,2287,3029,4001,3216,1855,3323,3705,1482,1624,2261,2060,4190,3012,1107,2380,2842,1457,3112,1023,2949,1616,3498,2205,2627]),(57524,[3908,1807,2748,1658,2881,1838,1639,1106,959,2954,2201,2887,715,3372,2156,2306,1689,2708,2740,3869,2982,2042,1132,1967,1613,1647]),(58140,[2490,2862,2371,2796,1508,1076,3344,1301,1747,2170,2000,1465,4152,3490,3022,975,3195,2971,2237,2093,1368,1823,3294,1292,2517,581]),(59320,[2718,2636,2203,1853,2279,2617,2273,2472,3309,4417,2825,1396,1449,1136,2032,1910,2892,709,2170,2257,1920,3750,2923,2648,2079,447]),(62556,[2939,945,1665,2635,1701,2689,2238,4353,1359,3428,2098,1507,1564,2037,3161,1829,3405,3066,3429,1319,2857,2224,1930,1726,3228,3224]),(66312,[2191,2854,2633,4042,973,3083,2620,2701,2368,2128,3628,3602,2858,870,2018,2189,1865,3411,3260,4298,894,2632,1528,2305,2975,2386]),(75373,[3597,3569,2115,3053,2331,1501,3621,3247,3924,2984,3553,2038,2221,4248,2059,3758,2241,2576,2659,3071,3450,2631,3136,2199,2081,3510]),(60834,[2476,2866,2500,3074,744,1553,3387,2200,2852,1605,2947,3536,1925,558,1941,2072,1927,2456,1575,4154,1846,2433,1105,2292,4058,2752])]
private def n4_2 : LNR := [(59056,[1881,2530,2303,2473,1992,1971,1401,2221,2584,2132,2772,2649,2373,2642,2703,2807,2733,2101,2272,2040,2174,2532,2226,1491,2158,1895]),(56009,[3738,1504,2820,1900,2467,2414,1987,1261,613,2661,2333,2341,781,3376,1855,2053,2101,3083,2834,3703,2557,1859,1125,2365,779,1499]),(64354,[2305,794,3260,4218,3920,3217,2991,1053,2101,2169,2417,2314,2071,2257,2598,3197,3021,1013,1977,2588,2027,1513,4014,2134,2702,2483]),(58209,[2822,3667,1027,3418,2724,2883,2154,1593,2476,1370,1834,2968,1696,1039,2522,1121,1326,3067,2464,863,3123,2304,3697,2510,994,2547]),(64145,[1019,913,2773,2354,2512,2555,2740,3451,2091,1936,2244,3292,4207,2228,828,2516,2385,3219,2728,2206,4090,3436,2827,2825,1216,1554]),(67115,[2216,2404,2047,2992,3997,3224,2015,4241,3774,1762,1673,2557,2022,3908,3668,1257,3013,2140,1998,2954,1490,2794,922,3672,2025,2350]),(75622,[4192,3240,2173,2771,1660,1895,2905,2863,4646,2766,3194,2440,2203,4106,1651,2915,2905,2437,3235,3183,4268,2311,3774,1842,2806,3241]),(56694,[1893,2940,2006,2860,1419,366,3054,2052,1605,2616,1540,349,3636,3318,2276,633,3479,2373,2363,2633,1519,1299,3033,2925,2431,2076]),(62667,[2513,2616,3203,1816,1900,2881,2022,2204,3006,4733,2905,1447,1621,1375,1885,2227,2701,2095,2518,1926,656,4087,3403,3827,1483,1617]),(64830,[3536,875,2793,2293,2425,2027,2663,3798,1535,3334,2561,2548,1966,1947,3450,1976,2723,4123,2952,414,2371,2680,1907,1324,3802,2807]),(57726,[385,3520,2969,2133,1379,836,4184,1680,2128,2458,1349,1584,2280,2851,2641,411,3362,3014,1600,2779,1973,1960,2666,2038,2684,2862]),(71810,[4377,3529,3131,2827,2424,1665,1829,2782,3449,3079,2382,1650,2717,3593,1695,2974,2208,2493,1655,3270,3948,2910,2689,1327,3023,4184])]
private def n4_3 : LNR := [(59065,[2105,2333,2760,2919,1891,2210,1798,1952,2754,2329,1843,2411,2480,2422,2457,2953,2135,1860,2373,1640,2517,2479,1511,2329,2321,2283]),(63879,[2296,2428,1340,856,2844,3451,2460,1486,2900,2827,2854,1226,3635,1716,3717,3210,2362,3243,1549,2748,3266,1273,1851,2927,2730,2684]),(62910,[2155,3552,1221,1728,2478,3635,3034,2165,927,1836,2402,2657,2186,3321,817,3259,2845,1709,2751,1669,1919,3307,2288,2545,3968,2536]),(63680,[2419,3597,1489,1495,2472,3485,3443,2302,1016,1329,2350,2649,1705,3118,1265,3623,3080,1422,2626,1687,2181,3556,2345,2690,3709,2627]),(64887,[2280,2380,1247,1217,2718,3929,2273,1366,3106,2757,2984,1684,3514,1554,3618,3119,2614,3182,1881,2783,3606,1200,1786,2884,2796,2409]),(61924,[869,911,2681,1833,2819,1404,2115,2837,2281,1405,2598,2903,3592,1948,1016,2619,3182,3441,3022,2635,3409,3511,2827,2949,1481,1636]),(66333,[2304,2526,2626,2766,3960,3883,2484,3883,3432,1750,1918,2118,2673,3800,3010,932,1976,2376,2138,2613,1538,3235,1387,2865,1904,2236]),(56462,[3472,1189,2518,1840,2466,2233,3259,1548,1382,2990,2405,2788,500,3593,1873,2188,1190,2955,1968,3005,2643,1516,1297,2627,1697,1320]),(62847,[1849,837,3391,3668,3661,2887,2712,1424,2051,2284,2684,2616,2071,1911,2186,1874,3166,690,2108,2861,2463,920,3434,2267,3000,3832]),(66257,[3346,1422,2597,2339,2155,2340,2510,3741,1240,3481,2430,2621,2385,2137,3906,2147,3533,3519,3274,828,2241,2780,2020,1108,3270,2887]),(64279,[3395,2762,2057,3172,1528,2039,3476,2731,3479,1631,3103,3306,2505,384,2186,2448,2117,2243,3288,4080,1405,2352,1464,2291,3551,1286])]
private def n4_4 : LNR := [(59633,[2092,2664,3067,2619,2160,2116,1662,2299,2704,2320,2227,2226,2365,2372,2279,3057,2456,1869,2360,1671,2608,2205,1422,2177,2274,2362]),(65396,[2164,2685,1410,1427,2901,3517,2635,1294,2533,3305,2631,1395,3602,1407,4095,3265,2355,2943,1678,2839,3395,1916,1786,3286,2718,2214]),(60532,[1908,3277,801,1916,1700,3552,2609,2413,630,1850,2175,2434,1955,3344,1292,2772,2764,1247,2776,1739,2329,2980,2481,3001,3990,2597]),(62890,[1790,3529,1400,1340,2234,3421,2758,2715,881,1688,2530,2688,1769,3165,1191,3500,2640,1830,3025,1941,1769,3002,2569,2790,4198,2527]),(59722,[2708,4087,1309,3190,3410,2360,2676,1946,2228,1525,2315,2589,1561,983,2526,1957,1527,3029,2849,936,2540,2588,3145,2261,413,3064]),(62903,[1833,883,2306,2310,3006,1512,2572,3754,2159,1852,2050,2988,3296,2067,999,3071,2618,3302,1584,2306,3986,3134,2879,3040,2252,1144]),(65590,[928,2735,2961,2769,3755,3542,2484,3380,3368,2187,2166,2388,2277,3758,2675,316,2618,2942,1540,2852,1902,2836,1303,2697,2669,2542]),(57028,[2805,1766,2410,1129,2725,2741,2045,1263,1660,3281,1983,3315,889,3309,2072,1996,1556,2445,3539,3759,2908,2017,1546,1317,1454,1098]),(61265,[2866,2188,2871,1667,1417,2379,1121,2452,2971,3774,3445,1792,1298,1434,2236,2037,3269,1919,1646,2208,1058,3572,3703,4118,2005,1819]),(62241,[3111,545,2090,1874,1551,2112,3221,3844,2067,2859,2292,2559,1911,2046,3928,2141,2859,3355,3050,580,1909,2844,1866,1120,3045,3462])]
private def n4_5 : LNR := [(58076,[1822,2485,2704,2587,1876,2102,1436,2430,2654,2310,1975,1979,2157,2367,2259,2776,2194,1884,2628,1805,2718,2066,1657,2321,2458,2426]),(64691,[1911,2445,1442,669,2856,3361,2202,1520,2737,2761,2842,946,3601,1569,3603,3084,2154,3195,2387,3198,3057,1830,2130,3250,2570,3371]),(61508,[2476,3418,1364,1319,1956,3153,2981,2382,763,1079,2265,2757,1814,3334,1559,3549,3219,1403,1980,1755,1789,3225,2571,2774,3609,3014]),(61469,[1745,496,2767,4101,3619,2767,2822,1995,1928,2451,2604,1884,1800,2208,2452,3167,1706,1319,1637,2733,1972,1364,4014,1933,2996,2989]),(60278,[1918,4151,2039,2871,3146,2100,2183,1749,2082,1752,2922,3350,1180,1081,2563,765,2057,3111,2173,1088,3262,2197,3368,2570,1871,2729]),(63526,[1374,1470,2802,1459,2604,2085,3060,3825,2358,2068,1331,3565,3331,1628,1237,2632,2761,2565,2748,2837,4029,2987,2987,2877,1755,1151]),(66554,[1731,2209,2034,2770,3636,2975,2381,3416,4121,1667,1806,2684,1726,4179,3428,1534,2902,2723,2318,2706,1217,2854,1580,3573,2115,2269]),(56529,[2341,3211,2358,2190,1727,561,3578,2187,1500,2538,1117,658,3882,3149,2369,966,2954,2130,2521,2542,1332,1191,3131,2240,2085,2071]),(61040,[2802,2449,3688,1298,1857,3081,1208,2500,3151,3706,3313,1757,1869,1336,1417,2366,3023,2555,1592,1930,441,3405,3644,2877,2217,1558])]
private def n4_6 : LNR := [(56981,[2098,2458,2769,2498,2002,2162,1820,2383,2794,1958,2201,1774,2405,2347,1973,2998,1840,1980,2075,1836,2301,2048,1710,1931,2219,2401]),(64319,[1688,2483,1523,1241,2389,3641,2162,710,2609,2294,2827,1559,3681,1673,4154,3223,2683,3500,2075,3080,3141,2060,1914,2780,2336,2893]),(55542,[2329,1961,3297,1083,1952,1909,2945,1126,1426,3122,1922,3384,314,3032,2081,1567,1676,2593,1529,3790,2975,2154,1489,1940,1664,2282]),(63274,[1489,939,3100,2934,3730,2455,2459,2233,2226,1762,2836,2502,1724,2122,3294,3008,2522,686,3611,3067,2104,1009,4100,1984,2730,2648]),(57706,[2950,3514,1463,2168,3225,1530,1962,2091,2485,1220,3094,3229,1988,1310,2315,596,1822,2565,2770,657,2857,1575,3019,3043,1465,2793]),(62321,[1779,972,2423,2373,2314,2064,2677,3642,1946,1587,1596,2698,3945,1759,1213,2372,2621,2555,2074,2881,4017,3625,2766,3189,1341,1892]),(72845,[4067,3025,2582,2851,1533,2308,2307,2089,4058,2446,3234,2081,2484,4249,1659,2524,2653,2887,2729,3039,3870,3000,3895,1186,2989,3100]),(58759,[1848,3817,2584,2326,2074,741,3510,2008,1584,2616,1494,1209,3242,2983,3023,1818,3751,2692,2459,2640,1287,1427,3318,1337,2257,714])]
private def n4_7 : LNR := [(59400,[2113,2470,2781,2755,2260,2087,2244,1931,2961,2422,1733,2133,2604,2449,1958,3056,2019,2046,2489,1632,2327,2256,1536,2299,2341,2498]),(65906,[2026,2759,2605,2767,3872,3721,1504,3767,3334,2149,1434,2800,2855,3907,2795,938,2256,2460,1413,3132,1626,2894,1731,2326,2140,2695]),(55742,[3504,1288,2687,1261,2071,2330,2583,793,1448,2441,2156,3019,787,3550,1958,1901,1476,2826,2487,3374,2482,2012,1591,2564,1222,1931]),(62783,[1975,805,3336,3461,3847,2904,2798,1700,1976,1584,2875,1631,1864,2007,2853,2724,2244,572,2992,3028,2409,1912,3860,1957,2591,2878]),(61063,[2490,3859,595,3474,3629,1452,2421,2842,1926,2704,2940,3063,1576,1473,2443,2336,975,2787,2221,1365,2667,1897,3342,2933,949,2704]),(62851,[2954,2518,2326,3538,1130,2901,2925,2763,2481,2013,3826,3121,3324,768,1416,1917,1952,2854,3087,3716,776,1986,1196,2310,2966,2087]),(74384,[3344,3057,2823,2700,1545,2496,3211,2253,4367,2492,3350,2009,2382,4082,1524,2366,3112,3081,3455,2843,3848,3108,3686,1275,2311,3664])]
private def n4_8 : LNR := [(59012,[2347,2262,2688,2747,1927,2564,2137,2091,2875,2478,1522,2063,2423,2315,1716,2529,2217,2194,2739,1674,2477,1905,1644,2647,2526,2305]),(62796,[1873,2211,1307,1081,2551,3463,2652,1135,2775,2863,3163,1237,3472,1590,3871,2937,2181,2781,1481,2842,3512,1705,1578,3121,2579,2835]),(62155,[2205,3595,1403,1591,2354,3057,2077,2265,606,1479,2239,2807,1983,3351,2012,3378,2465,1129,2454,1782,2282,3741,2345,2847,4284,2424]),(62294,[2390,3621,1244,1786,2793,2900,2617,2524,383,1998,2729,2448,2684,3383,1081,2881,2326,1102,2233,1845,2273,3615,1917,2664,4262,2595]),(63666,[850,1144,3108,1634,2303,2114,3419,3631,2201,1488,2146,3296,3493,2029,1730,3007,2750,2919,2846,1947,4071,3584,3021,2686,1273,976]),(67475,[1920,2602,2529,2708,3961,3286,2058,3569,3857,1297,1143,2636,1672,3970,3907,1033,2949,2665,1911,3130,1558,2865,1673,3688,2599,2289])]
private def n4_9 : LNR := [(60968,[1983,2587,3140,2888,2004,2276,2205,2164,2781,2338,1916,2096,2110,2410,2269,3026,2279,2261,2746,1648,2658,2212,1531,2624,2468,2348]),(67439,[2247,2665,1803,1128,2286,3710,2499,1841,2674,2986,2860,1558,3458,1681,3967,3093,1941,3279,2209,3173,3658,1317,2195,3350,3169,2692]),(61494,[2052,3499,1543,1024,1833,3156,3150,2676,985,1730,2370,3462,2228,3644,1757,3602,2591,880,1679,1668,1696,2727,2495,2648,3689,2710]),(58021,[2728,4165,1695,2672,3184,2308,1651,2189,2384,1366,2194,3034,1482,966,2073,1346,1331,3214,2256,861,2950,1546,3873,2480,1318,2755]),(66400,[1422,1128,2882,2360,2364,2257,2252,3413,1562,2260,1251,3737,3978,1806,1571,3015,2757,3420,2656,2670,3907,3713,3489,3475,1463,1592])]
private def n4_10 : LNR := [(60698,[1940,2529,3150,2763,1713,2094,2098,2341,2878,2045,1983,2187,2253,2507,2270,3074,2058,2380,2721,1875,2362,2007,1784,2688,2333,2665]),(65728,[1953,2403,1738,562,2740,2804,2289,1087,3016,2567,3258,1215,3412,2072,4187,3259,2003,3311,2020,3106,3313,1958,2203,3379,3119,2754]),(65025,[2280,1078,3716,3536,4245,2736,2866,1865,2134,2477,3028,2608,2531,2293,2297,3014,2798,583,1826,2436,2100,749,3794,2033,2838,3164]),(60271,[2493,4170,1605,2702,3309,2186,1591,2588,2148,1492,3144,4076,1662,1236,2775,1888,1738,3164,2127,919,2619,1279,3506,2311,737,2806])]
private def n4_11 : LNR := [(56844,[1972,2146,2440,2616,1751,2367,1958,2502,2760,2008,2648,1536,2151,2413,1990,2641,2008,2014,2541,1685,2433,1853,1836,2273,2253,2049]),(57272,[3645,2036,3603,1561,2642,2255,2029,1231,563,2284,2259,2730,524,3110,2049,2550,2658,3006,2359,3886,2998,1796,775,2171,849,1703]),(63759,[2406,1164,4102,2973,4166,2863,2868,1787,1841,1838,2299,2534,3006,2055,2434,2699,1571,721,2706,2380,1786,1227,3452,2094,2850,3937])]
private def n4_12 : LNR := [(61386,[2442,2485,3006,2834,1915,2330,2208,1986,2568,2463,1771,2568,2698,2462,2961,2649,1454,1872,2226,2030,2331,2966,1971,2408,2206,2576]),(63689,[1829,2115,965,1324,2852,3199,1462,1161,2973,3989,2837,2130,4137,2132,3399,2252,1592,2695,2603,3006,3699,1257,2166,2739,3447,1729])]
private def n4_13 : LNR := [(60126,[2179,2203,2401,3046,1640,2220,2129,2638,2434,2536,2870,2186,2604,2737,2647,2320,2247,1364,2285,2139,2535,2358,1921,2642,1623,2222])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2393 148887674 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2393 148887674 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2393 148887674 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,2,3,5,6,7,8,9,10,11,12,13,15,16]
private def cSh5 : LNN := [[11,1,1,2,3,4,5,6,7,8,9,10,7,11],[1,11,0,5,6,2,3,4,10,11,7,8,9,8],[1,0,11,4,5,6,2,3,9,10,11,7,10,9],[2,5,4,11,0,1,1,0,2,3,4,5,7,8],[3,6,5,0,11,0,1,1,6,2,3,4,11,7],[4,2,6,1,0,11,0,1,5,6,2,3,10,11],[5,3,2,1,1,0,11,0,4,5,6,2,9,10],[6,4,3,0,1,1,0,11,3,4,5,6,8,9],[7,10,9,2,6,5,4,3,11,0,1,1,2,3],[8,11,10,3,2,6,5,4,0,11,0,1,6,2],[9,7,11,4,3,2,6,5,1,0,11,0,5,6],[10,8,7,5,4,3,2,6,1,1,0,11,4,5],[7,9,10,7,11,10,9,8,2,6,5,4,11,0],[11,8,9,8,7,11,10,9,3,2,6,5,0,11]]
private def cU5 : LU1 := [[(1,9,11,20000),(2,8,10,20000),(2,8,10,20000),(1,9,11,20000),(3,8,12,20000),(3,9,13,20000),(3,8,12,20000),(3,9,13,20000),(4,8,13,20000),(4,8,13,20000),(5,11,12,20000),(5,11,12,20000),(6,10,12,20000),(6,11,13,20000),(6,11,13,20000),(6,10,12,20000),(7,9,12,20000),(7,10,13,20000),(7,10,13,20000),(7,9,12,20000),(3,8,12,20000),(4,8,13,20000),(1,10,12,20000),(2,11,12,20000),(4,12,13,20000),(4,12,13,20000),(2,11,12,20000),(1,10,12,20000),(3,8,12,20000),(4,8,13,20000),(1,9,11,20000),(1,9,11,20000),(3,9,13,20000),(7,9,12,20000),(1,9,13,20000),(1,9,13,20000),(3,9,13,20000),(7,9,12,20000),(2,8,10,20000),(2,8,10,20000),(6,10,12,20000),(7,10,13,20000),(1,10,12,20000),(2,10,13,20000),(1,10,12,20000),(2,10,13,20000),(7,10,13,20000),(6,10,12,20000),(5,11,12,20000),(6,11,13,20000),(2,11,12,20000),(2,11,12,20000),(6,11,13,20000),(5,11,12,20000),(4,12,13,20000),(1,9,13,20000),(2,10,13,20000),(5,13,13,20000),(4,12,13,20000),(5,13,13,20000),(2,10,13,20000),(1,9,13,20000)],[(5,9,13,20000),(5,9,13,20000),(6,8,13,20000),(6,8,13,20000),(7,11,12,20000),(7,11,12,20000),(3,11,13,20000),(3,11,13,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(4,10,13,20000),(7,11,12,20000),(3,11,13,20000),(7,12,13,20000),(7,12,13,20000),(3,11,13,20000),(7,11,12,20000),(7,12,13,20000),(7,12,13,20000),(6,8,13,20000),(6,8,13,20000),(5,9,13,20000),(5,9,13,20000)],[(6,8,12,20000),(6,8,12,20000),(7,8,13,20000),(7,8,13,20000),(3,11,12,20000),(3,11,12,20000),(4,10,12,20000),(4,10,12,20000),(5,9,12,20000),(5,9,12,20000),(3,11,12,20000),(3,11,12,20000),(6,8,12,20000),(7,8,13,20000),(6,8,12,20000),(7,8,13,20000),(5,9,12,20000),(5,9,12,20000),(4,10,12,20000),(4,10,12,20000)],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(59545,[2628,2676,2859,2663,2974,2599,2401,3106,2749,3011,2228,2703,3141,3123,2209,2464,3548,2826,3299,1674,2457,2207]),(56800,[2667,3099,2863,4642,2579,1997,2141,1434,1804,3329,3822,2804,2266,2851,3336,3483,3102,1536,1107,1517,1915,2506]),(59726,[3002,3258,2610,5174,2655,2014,1867,2155,1662,3631,3566,2902,2710,3236,3519,3569,2946,1803,1046,2336,1694,2371]),(60505,[3896,2551,3385,2301,2316,2899,2985,2715,3403,2493,4061,1502,1179,1471,2438,2520,3779,3464,3521,2907,754,3965]),(52189,[1931,3294,1670,2369,3935,2097,2305,4247,3801,1749,2772,1649,1075,2510,2416,3147,927,1917,2469,2285,2448,1176]),(56485,[1321,2138,4022,3327,2162,2949,2712,3348,1608,2202,1781,1637,3474,2380,1894,3446,864,3366,2631,1892,2648,4683]),(59681,[2427,4148,1517,1902,3588,2974,3167,2142,1169,3459,2119,4893,1417,2240,2048,2745,2158,3636,3354,2958,2476,3144]),(56715,[3877,1821,2475,2248,3206,2260,2044,2029,3662,2580,2935,3468,4293,2352,193,2385,2247,2059,1340,3688,2533,3020]),(65555,[2394,4047,3016,3679,2521,1542,2226,3214,3039,2407,3920,2526,4196,1020,3230,2318,2445,3668,4054,3729,4386,1978]),(48438,[3792,1047,2895,2863,1275,2684,1174,2068,1319,2116,1596,2538,836,2530,2521,946,2065,3055,2957,2766,3960,1435]),(57493,[2119,3404,2329,1317,840,3629,2227,3224,4423,3685,1444,3228,2506,1450,3853,2235,3482,2712,638,1969,3412,3367]),(66238,[966,1496,2965,3307,3850,4818,3061,2657,3056,3069,4055,2447,1948,4105,2484,1983,3787,2903,2189,3862,4317,2913]),(65586,[2817,3528,1957,3952,1382,2080,3681,3242,2620,1119,3185,3562,4119,1028,2933,3247,3820,2270,4517,3648,4646,2233]),(60214,[2319,2100,4511,1573,4279,2113,3239,1339,2659,1876,727,2918,3189,2833,4809,3256,3343,1389,3103,4204,1947,2488])]
private def n5_1 : LNR := [(59555,[2606,2513,2989,2265,2764,2342,2492,3043,2343,3062,2469,2700,3177,3177,2161,3152,3439,3164,3139,1976,2554,2028]),(59335,[3114,2771,1767,2670,2213,2911,4066,1066,3421,3004,2428,1087,3617,4165,3499,2310,1330,3852,2919,2288,2390,2447]),(58432,[2233,3753,1143,2240,3331,3161,3379,1799,1092,3250,2201,5014,1842,1781,2095,2746,2255,3466,3296,2836,2353,3166]),(57511,[3863,2129,3007,2337,3050,2254,1972,1808,4242,2152,3391,3902,4135,2300,392,2442,1934,2088,1795,3203,2313,2802]),(61576,[4131,2933,3320,2219,2029,2981,2842,2860,3283,2457,3689,1426,1159,1731,2325,2962,3948,2991,3966,3357,1064,3903]),(51585,[1813,3075,1429,2697,3738,2397,2736,4416,3680,1845,2135,1507,1335,2402,2251,3040,1563,1740,2375,2564,2031,816]),(59046,[1698,2271,3999,3677,2296,3055,3232,4173,1531,2511,1811,2048,3434,2505,2227,2771,969,2816,2606,2046,2654,4716]),(64560,[1047,2702,3047,3094,2941,4460,3107,2585,3455,1689,4086,3232,2374,4681,2264,1338,3833,2644,2799,3112,3236,2834]),(61352,[2549,2407,4730,1962,4516,3472,2406,1563,2708,2553,1273,3017,3319,1955,4545,2760,2889,1488,3171,3729,2284,2056]),(64189,[2271,3182,1730,4240,2597,1749,2202,2668,3060,1879,3358,2688,4146,727,3333,3283,3514,2734,4223,3152,4783,2670]),(49896,[3655,1021,2858,3272,1419,2174,982,2085,1623,1937,1618,2685,897,2869,2705,1353,2029,3383,2942,2818,3812,1759]),(58652,[2681,3583,1665,1868,1154,3214,2259,4064,3849,3685,786,2828,2935,2486,3870,1840,4147,2247,770,2275,3007,3439]),(46595,[3325,1163,2769,1909,2288,1659,2532,2205,797,2140,2358,1779,1277,2255,2406,0,2447,2360,2492,2104,4331,1999])]
private def n5_2 : LNR := [(58908,[2487,2415,2490,2111,2549,2135,2219,3177,2550,2827,2700,2784,3189,3398,2464,3058,3391,2795,3318,1935,2497,2419]),(58705,[1781,2417,4104,3750,2258,3023,3273,4054,1724,2662,1323,1945,3345,2483,1726,2999,1303,2706,2699,1886,2758,4486]),(57616,[2012,4008,1211,1908,3734,2707,2859,1971,1279,3827,2102,4210,1814,2040,1860,2472,2188,3771,3109,2984,2138,3412]),(56671,[3931,1494,2549,2422,3148,1855,2647,2116,3767,2645,2668,3411,4116,2209,259,2303,2515,2295,1357,3679,2565,2720]),(61172,[3624,2125,3003,2939,2654,2900,2672,2537,3486,3024,3451,1331,1145,1488,2497,2918,4105,3060,3919,3155,1044,4095]),(50407,[1680,3050,1459,2394,3334,2714,2672,4009,3437,1247,2669,1577,1630,2322,2437,3114,1368,1396,2439,2791,1681,987]),(57744,[2285,3692,2250,1378,1072,3744,1726,2878,4275,3457,1919,3268,2739,1752,3719,2398,3239,2063,1180,2047,3045,3618]),(65373,[1527,2725,2910,3155,3633,4894,2471,2733,2691,2414,3880,2174,2435,4380,1844,2065,3889,3510,1970,3565,3819,2689]),(63443,[2960,3170,5135,1963,4607,2758,2269,2204,2558,1931,913,2959,3213,2742,4176,3122,3088,2662,2831,3721,2376,2085]),(64147,[2229,3820,2222,4123,2249,1740,2737,3236,2784,1799,3588,2768,4424,1023,3427,1881,3085,3260,3940,3692,3902,2218]),(64194,[1727,2216,3017,2529,4473,4392,3043,2793,2830,2370,4810,2395,2028,3586,2389,1751,3656,2299,2094,2099,4756,2941]),(57028,[1701,2085,2622,2500,1072,3275,2433,2717,4975,2983,1771,3920,2129,1443,3963,2591,3311,3387,1040,1211,3161,2738])]
private def n5_3 : LNR := [(59710,[2513,2113,2748,2111,2306,2600,2569,3338,2317,3097,3085,3088,3297,3180,2824,2986,2943,2729,3286,2320,2183,2077]),(61835,[3710,2953,1962,2809,2297,3141,4578,1086,3629,3033,2262,1503,3435,3953,3331,2625,1523,3585,3202,2106,2793,2319]),(56483,[2304,3607,3127,4256,1893,1463,2839,1543,1609,3446,3377,2463,2253,3321,2794,3465,3379,1490,1091,2512,2046,2205]),(57165,[2501,3656,3446,4334,2149,1532,2666,1560,1667,3732,3554,2505,2096,3041,2604,3636,3202,1709,1156,2282,2198,1939]),(62161,[3840,2986,1816,2539,2454,2953,4184,1238,3622,3382,2641,1359,3223,4060,3354,2842,1218,3257,3380,2065,3221,2527]),(61129,[3874,2398,2976,2482,2238,2537,3171,3113,2994,2497,3358,1311,1288,1806,2489,2940,4119,3517,3363,3450,1330,3878]),(51933,[1757,3332,1864,2605,3226,2536,3163,4079,3458,990,2289,1982,1688,2586,2313,2746,1757,2161,2149,2921,1532,799]),(57959,[1500,2181,4191,3642,2164,2961,3310,3455,2157,2507,1970,2417,3253,2286,2152,2731,746,2140,3054,2153,2359,4630]),(57552,[2353,3432,1140,2137,3984,2564,3414,2118,1060,3196,2443,4654,1659,1869,2421,2216,2392,3273,3042,2263,2483,3439]),(63690,[1967,4210,2622,3570,2402,1181,2275,3064,3106,2645,3405,2250,4161,1196,2824,2114,3019,3297,4127,3584,4473,2198]),(49451,[3784,1264,2568,3321,1358,2813,1044,2104,1418,2112,1514,2682,1245,2708,2492,954,2291,2221,3523,2800,3640,1595])]
private def n5_4 : LNR := [(59217,[2181,1970,2809,2095,2387,2317,2741,3126,2690,3188,3012,3095,2915,3327,2582,2824,3033,2626,3461,2163,2361,2314]),(60788,[3679,2783,1492,2596,2471,3222,4232,970,3428,3368,2476,1266,3439,3806,3596,2620,1462,2809,3296,2028,3015,2734]),(57260,[2600,3660,3855,4064,2017,1713,2841,1510,1582,3667,3722,2679,1998,2847,2966,3575,2959,1677,1075,2343,2222,1688]),(57748,[2668,3885,3406,4330,2276,1234,2679,1639,1745,3679,3289,2480,1926,3239,2469,3663,3448,1346,1469,2147,2628,2103]),(59007,[3707,1618,2632,2508,3161,1635,3132,2815,3760,2732,2813,3701,3772,2622,1121,2011,2081,2091,1178,4477,2379,3061]),(60784,[3813,2096,2851,2814,2718,2764,2897,2773,3283,2107,3948,1642,1233,1605,3027,2806,3739,3288,3438,2888,797,4257]),(49298,[1524,3034,1438,2290,3891,2599,2631,3696,3333,1468,2908,1456,1640,2126,2251,2294,1562,1466,2330,1945,2192,1224]),(57561,[2132,2401,3513,3551,2194,3570,2797,3692,1079,2151,1694,2010,3744,2585,1735,3142,1324,2014,3048,2024,2492,4669]),(60661,[2521,2832,4731,1838,4643,2225,2440,1705,2798,1273,680,2987,3204,2708,4230,3306,3698,2566,2788,2828,2425,2235]),(64995,[2368,3591,1695,4247,2363,1490,2686,3353,2914,2191,2940,2456,4619,958,3060,2738,3875,2929,4333,3586,4408,2195])]
private def n5_5 : LNR := [(58974,[2505,2067,2655,2036,2491,2684,2483,3258,2262,3329,3047,2949,3322,3093,2754,2773,3002,2599,3197,2188,2122,2158]),(62849,[3951,3005,2005,2762,2580,3330,4385,1210,3615,3218,2414,1597,3405,3941,3410,2686,1503,3413,3284,1965,2930,2240]),(55872,[2281,3534,3205,4167,2062,1401,2387,1265,1684,3605,3466,2403,2094,3267,2715,3623,3239,1450,1272,2340,2170,2242]),(58091,[1850,3326,1251,2195,3695,2287,2976,1763,1716,3251,2634,4802,1500,2176,2473,2698,1902,3583,3307,2732,2343,3631]),(55437,[3778,1683,2634,1666,3362,1935,3016,1951,3438,2206,3457,3381,3986,1935,643,2081,2457,2195,929,2846,2943,2915]),(61640,[4095,3304,3200,2180,2559,3076,2696,2951,2872,2742,3705,1136,1506,1697,2173,2724,3933,2924,3662,3253,1206,4046]),(52637,[2042,2969,1575,2757,3362,3287,2796,4007,3378,1792,2328,1786,1692,1684,2023,3720,1724,1890,2452,2719,2109,545]),(65813,[1178,2281,2870,3436,3643,4655,2389,2567,3287,2568,3750,2583,2090,4760,2036,1978,3884,3067,2442,3426,3976,2947]),(60540,[2372,2095,4280,1865,4517,2568,2753,1694,2665,1869,617,2771,3048,2575,4568,3300,3555,1828,2948,3950,2348,2354])]
private def n5_6 : LNR := [(58811,[2401,2176,2586,1900,2387,2536,2282,3178,2369,3214,3196,2890,3309,3156,2794,2900,2899,2564,3228,2315,2242,2289]),(61994,[4096,2806,1559,2837,2662,3352,3915,1263,3454,3067,2383,1603,3441,3961,3581,2951,1405,3099,3248,1721,3027,2563]),(56221,[1677,2231,4126,2829,2477,3161,3637,3344,1403,2257,2129,1909,3343,2001,1834,2745,1392,2116,2613,1308,3192,4497]),(60316,[2388,3610,1390,2034,3636,2819,3508,2280,1071,3462,2169,4430,1707,1977,2185,3264,2337,3928,2853,3398,2659,3211]),(58615,[3977,1568,2915,2142,3064,1842,2717,2173,4096,2209,3115,3859,3577,2447,455,3123,2303,2313,1540,3448,2862,2870]),(60588,[3696,2589,3095,2564,2451,2613,3131,2858,3376,2456,3295,1637,1222,1886,2654,2391,4064,2847,3851,3131,886,3895]),(58972,[2336,3650,2359,1802,1012,3611,1594,2978,4452,2983,2189,3454,2518,1866,4013,2744,2963,2824,1011,1714,3250,3649]),(66494,[1142,2330,2734,3423,3156,4366,3193,3067,3195,2376,3882,2961,1921,4853,2559,1655,3846,2406,2441,3871,3965,3152])]
private def n5_7 : LNR := [(59418,[2535,2357,2992,2164,2521,2703,2464,3204,2573,3332,3043,3096,3232,2934,2587,2622,2928,2722,3355,1931,2162,1961]),(52104,[1669,2690,1923,2337,3191,2588,2998,3841,3802,1755,2367,1884,1104,2026,2130,3890,1602,2149,2329,2625,2573,631]),(58858,[1911,2051,3910,3482,1556,3525,3447,3435,1872,1981,1811,2460,3155,2226,1641,4052,1497,1938,3374,1912,3147,4475]),(59615,[2341,3488,960,2612,3540,2493,3082,2512,1488,3274,2004,4646,1435,2532,2170,2825,2283,4165,2963,3045,2322,3435]),(58846,[4054,1446,2549,2593,3110,1866,3126,2841,3776,2868,2558,3754,3997,2712,799,2041,2397,1856,1190,3959,2307,3047]),(48804,[3798,1389,3235,3078,1430,2755,935,1787,1516,1713,1675,2795,1170,2524,2740,656,1955,2979,3117,2626,3445,1486]),(57506,[2434,3961,2045,1424,879,3348,1528,3226,4028,3827,1314,2801,2920,1797,3948,2143,3428,2256,1075,2276,3277,3571])]
private def n5_8 : LNR := [(60739,[2825,2049,2795,2200,2505,2802,2603,3573,2207,3336,2981,3176,3169,3023,2932,3017,2949,2687,3069,2378,2387,2076]),(62950,[4051,3029,1332,2675,2671,2475,4024,1603,3532,3402,2106,1194,3121,4464,3657,2916,1596,2943,3278,2312,3464,3105]),(56983,[2519,3353,3039,4341,2073,1189,2901,1832,1440,3019,3558,2676,2106,3551,3101,3541,3452,1490,827,2401,2212,2362]),(56293,[2606,4017,3523,3874,2065,1567,2409,1344,1530,3406,3757,2467,2288,3303,2693,3408,3222,1366,1273,2149,1997,2029]),(60483,[3725,1785,3132,2795,2539,2616,3239,2849,3268,3010,3562,1190,980,1189,2687,2729,4177,3550,3476,2993,996,3996]),(51107,[1767,3530,1271,2910,3813,2825,2393,4528,3460,1656,2155,1383,1728,2497,2046,2872,1528,1873,2329,2238,1477,828])]
private def n5_9 : LNR := [(58763,[2333,2194,2665,1657,2285,2336,2321,3146,2361,2844,3422,2986,3002,3342,3048,2949,2569,2623,3112,2619,2444,2505]),(63146,[4206,3271,1959,2664,2390,3226,4376,1528,3347,2980,2509,1681,3329,4137,3741,2494,1288,2928,3143,2285,3127,2537]),(57157,[2534,3602,3323,4127,1929,1628,2932,1559,1483,3505,3803,2549,2237,2859,2922,3593,3258,1423,1127,2438,2327,1999]),(57754,[4243,1482,2307,2573,3350,1952,1980,2339,3890,2847,2789,3462,3962,2511,515,2828,2182,1817,1636,3588,2523,2978]),(61888,[4342,2929,3156,2494,2886,2851,2490,3112,3303,2484,3877,1395,1291,1908,2569,2541,4049,2978,3747,2414,905,4167])]
private def n5_10 : LNR := [(59127,[2530,2092,2615,1801,2313,2599,2341,3197,2176,3038,3492,2943,3176,2936,3224,3007,2462,2686,2997,2751,2384,2367]),(63529,[4413,3160,1918,2743,2413,3201,4270,1673,3369,2917,2647,1727,3157,4016,3537,2900,1288,3267,3095,2007,3361,2450]),(59524,[2486,3947,1039,2194,3818,2475,2844,2312,1234,3300,2090,4644,1496,2552,2148,2911,2314,3508,3273,2675,2619,3645]),(58369,[4156,1754,2421,2533,3463,1975,1967,2265,3940,2590,2792,3580,4209,2961,417,2624,2453,1948,1458,3318,2469,3076])]
private def n5_11 : LNR := [(59691,[2522,2138,2779,1815,2292,2432,2423,3435,2425,3177,3402,3054,2984,3076,3158,2970,2468,2733,3059,2569,2404,2376]),(57775,[1477,2328,4032,3833,2098,3438,3024,3601,1764,2762,1659,2040,3605,2400,1601,3026,1067,2699,2868,1690,2392,4371]),(61945,[2710,4572,1763,1923,3584,2911,2886,2363,1503,3191,2196,5128,1282,2544,1934,3108,2209,3346,3383,3048,2914,3447])]
private def n5_12 : LNR := [(57986,[2413,2096,2334,1891,2379,2529,2399,3024,1937,2492,3310,2536,3249,3040,3309,2919,2479,2950,2545,3144,2319,2692]),(64904,[4515,2857,2491,2932,3168,2773,4251,2290,3189,3688,2630,1539,2919,3683,3708,3138,1003,3662,2682,1993,3585,2208])]
private def n5_13 : LNR := [(58432,[2517,2458,2656,2043,2437,2816,1965,2838,2144,2127,3548,2782,3185,2819,3201,3010,2234,3329,2499,2818,2446,2560])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 22 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2675 157423750 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2675 157423750 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2675 157423750 cN5 5 9 = true := by decide
private def cP6 : List Nat := [1,3,4,5,6,7,8,9,10,11,12,13,15,16]
private def cSh6 : LNN := [[11,1,1,6,2,3,4,5,11,7,8,9,8,7],[1,11,0,4,5,6,2,3,9,10,11,7,10,9],[1,0,11,3,4,5,6,2,8,9,10,11,11,10],[6,4,3,11,0,1,1,0,2,3,4,5,7,8],[2,5,4,0,11,0,1,1,6,2,3,4,11,7],[3,6,5,1,0,11,0,1,5,6,2,3,10,11],[4,2,6,1,1,0,11,0,4,5,6,2,9,10],[5,3,2,0,1,1,0,11,3,4,5,6,8,9],[11,9,8,2,6,5,4,3,11,0,1,1,2,3],[7,10,9,3,2,6,5,4,0,11,0,1,6,2],[8,11,10,4,3,2,6,5,1,0,11,0,5,6],[9,7,11,5,4,3,2,6,1,1,0,11,4,5],[8,10,11,7,11,10,9,8,2,6,5,4,11,0],[7,9,10,8,7,11,10,9,3,2,6,5,0,11]]
private def cU6 : LU1 := [[(1,9,11,20000),(2,8,10,20000),(1,9,11,20000),(2,8,10,20000),(4,9,13,20000),(4,8,12,20000),(4,9,13,20000),(4,8,12,20000),(5,8,13,20000),(5,8,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,11,13,20000),(7,11,13,20000),(7,10,12,20000),(3,9,12,20000),(3,10,13,20000),(3,9,12,20000),(3,10,13,20000),(1,9,11,20000),(1,9,11,20000),(4,9,13,20000),(3,9,12,20000),(3,12,13,20000),(1,11,13,20000),(1,11,13,20000),(3,12,13,20000),(4,9,13,20000),(3,9,12,20000),(2,8,10,20000),(2,8,10,20000),(7,10,12,20000),(3,10,13,20000),(3,12,13,20000),(2,8,12,20000),(3,12,13,20000),(2,8,12,20000),(3,10,13,20000),(7,10,12,20000),(6,11,12,20000),(7,11,13,20000),(1,11,13,20000),(1,11,13,20000),(7,11,13,20000),(6,11,12,20000),(4,8,12,20000),(5,8,13,20000),(2,8,12,20000),(2,8,12,20000),(4,8,12,20000),(5,8,13,20000)],[(6,9,13,20000),(6,9,13,20000),(7,8,13,20000),(7,8,13,20000),(3,11,12,20000),(3,11,12,20000),(4,11,13,20000),(4,11,13,20000),(5,10,13,20000),(5,10,13,20000),(3,11,12,20000),(4,11,13,20000),(4,11,13,20000),(3,11,12,20000),(7,8,13,20000),(7,8,13,20000),(6,9,13,20000),(6,9,13,20000),(5,10,13,20000),(5,10,13,20000)],[(7,8,12,20000),(7,8,12,20000),(3,8,13,20000),(3,8,13,20000),(4,11,12,20000),(4,11,12,20000),(5,10,12,20000),(5,10,12,20000),(6,9,12,20000),(6,9,12,20000),(7,8,12,20000),(3,8,13,20000),(7,8,12,20000),(3,8,13,20000),(6,9,12,20000),(6,9,12,20000),(5,10,12,20000),(5,10,12,20000),(4,11,12,20000),(4,11,12,20000)],[(4,12,13,20000),(7,12,13,20000),(4,12,13,20000),(7,12,13,20000),(4,12,13,20000),(4,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(61610,[2303,2927,3028,2707,2968,2848,2193,3331,2616,2639,3371,2709,2029,2487,2819,2611,3276,3216,3537,2841,2965,2189]),(70943,[2700,1833,1465,3982,3078,4326,3968,4650,2246,2777,2992,1640,3983,2725,2964,4562,4026,3183,3739,3487,3218,3399]),(65112,[2481,2324,1844,3442,3168,4636,2833,3681,2266,2986,3155,967,3874,2545,2490,4239,4386,2394,3023,2203,1786,4389]),(57144,[4421,1641,1492,2281,3523,1216,2201,1640,2520,3449,1482,1815,2261,3820,2155,2793,1595,3757,4272,3128,2219,3463]),(63769,[3288,2593,1670,1923,2280,2194,3469,3716,4430,2906,3810,4690,3858,3563,1418,1682,4595,3517,2085,1826,1639,2617]),(60116,[2151,2082,2884,3819,1694,3890,4174,1321,2124,4629,2525,3855,2297,2519,2803,2176,3183,1775,2530,4472,1654,1559]),(67659,[4014,3134,3134,3012,255,3135,2477,2011,5039,2395,4405,2441,3469,2528,2972,4104,2392,2270,4371,3397,3918,2786]),(68756,[3327,3771,3868,3689,4650,2520,4021,2745,3484,2241,2746,3666,3831,932,3591,1817,2704,2177,5074,2273,1723,3906]),(65713,[3442,3397,4123,1509,2389,3496,2564,4602,4122,3248,669,2662,1387,4107,4351,2514,3074,1840,2860,3336,2113,3908]),(63264,[2956,2927,4817,3164,2340,3107,5007,2340,3098,2509,2020,1867,2797,3093,2555,3142,2334,5147,2076,996,3384,1588]),(68708,[3424,5058,2239,4704,2172,4066,2086,3645,2422,4083,3918,3495,2421,3174,2705,1897,1078,4272,1853,3249,3034,3713]),(72740,[1924,2560,3475,1426,2796,2611,3551,1883,1980,4335,4503,3961,3046,3635,4801,2963,3850,3701,3348,2925,4638,4828]),(62910,[2305,5860,1699,3013,3427,3369,2201,2615,2914,2519,3261,2058,2887,2685,3388,2165,1396,4184,852,3781,2608,3723]),(65143,[3476,3452,3377,3195,3314,3014,4664,3124,2159,1967,2320,3033,3089,3977,3618,4264,2121,3905,2444,531,3620,479])]
private def n6_1 : LNR := [(61490,[2110,3066,2628,3525,2869,1980,2441,3205,2512,2630,2452,3090,2346,2835,2975,2699,3359,2994,3085,2723,3369,2597]),(62338,[3948,2040,3947,2623,2835,2966,2048,3217,1386,2481,3337,2120,4547,3270,2510,1307,2414,2079,3158,3893,4249,1963]),(65296,[3142,3967,3242,2719,543,2690,3081,1932,4509,1328,4041,2731,2406,2923,2341,3960,2773,2467,3976,3636,3812,3077]),(67679,[3827,4002,3581,3348,4346,2214,4001,3265,3233,3467,3445,3014,3104,684,2866,2065,2929,1758,4749,2241,2225,3315]),(60313,[4599,2319,1265,1757,3916,2423,2514,1791,2994,3623,1455,2368,1851,3405,1794,3252,1967,3735,4111,2890,3102,3182]),(66659,[2945,2536,1683,2185,2646,1672,4094,4404,4254,3059,3415,4383,4489,3799,2066,2227,3412,3606,2214,3063,2033,2474]),(57845,[1868,2347,2153,3058,2044,4090,4100,1365,2438,4067,2485,3341,2153,2401,3192,2207,2752,1715,2319,4377,1858,1515]),(69888,[1903,2995,3164,831,3188,3330,3105,1975,2575,4244,4451,3318,2687,2924,3793,2759,4351,3745,3476,2583,4603,3888]),(62790,[2619,677,4089,3578,3618,2774,1865,3311,3737,3376,4020,3713,1947,2146,2245,4395,2159,2354,1371,2597,2741,3458]),(66397,[2922,3240,4215,1697,2559,3845,2207,4871,3622,3011,1265,3072,2036,4196,4200,2938,2995,2143,3386,2988,1733,3256]),(63936,[3158,2832,4446,3409,2433,2980,4850,2529,3258,2795,2174,1709,2905,3264,3010,3009,2258,4891,2322,884,3210,1610]),(65723,[2528,2069,4855,3372,4825,2913,2005,3035,3301,2388,4585,2939,1520,2849,1796,4439,3271,3247,1302,3709,2015,2760]),(69452,[2469,2970,2971,2118,3387,2214,3713,1127,2017,4055,4117,3134,2842,4039,5193,2930,4134,2696,2253,2350,3642,5081])]
private def n6_2 : LNR := [(64190,[2457,3409,2705,3373,3256,2409,2494,3146,3100,2844,2440,2707,2513,2598,2575,2862,3881,3176,3095,3189,3581,2380]),(59446,[2120,2447,2185,3557,2285,4248,3986,1109,2671,3756,2664,3733,2035,2509,3287,2245,3199,1621,2490,4167,1710,1422]),(66312,[3143,3814,2742,3041,849,2874,3130,2072,4889,1621,3935,2777,2965,2905,2582,4263,2276,1955,3750,3228,4076,3425]),(68087,[3247,3924,3775,3449,4528,2565,4087,3097,3239,2600,3291,3780,3235,929,2930,2144,2387,2287,4610,2117,2119,3747]),(58625,[3682,2340,1770,1964,3554,2248,2060,1377,2576,3388,1667,2527,2313,3807,1573,3309,1761,3780,4358,2779,2241,3551]),(64540,[3419,2884,1630,1933,2327,1598,3406,4145,4036,3315,3630,4075,4622,3425,2062,2279,3688,3388,1887,2708,1731,2352]),(71022,[3184,4851,2340,4753,2818,4297,2454,3538,2823,3928,3899,3129,2422,3606,3010,1938,1519,4398,2228,3358,2889,3640]),(67268,[1713,2612,3383,1440,2705,2633,2812,1679,2228,3701,4403,3333,2764,3259,4459,2224,4129,3857,3522,2384,3932,4096]),(62476,[2936,811,4253,3645,3746,2189,1904,2971,3743,2889,4000,3238,1602,2300,2515,3763,2496,2768,1266,3199,2659,3583]),(67944,[3043,2751,4033,2293,2704,3794,2381,4874,4089,2731,1152,2937,2012,4404,4509,2455,3208,2170,3664,3326,1989,3425]),(67109,[3812,3871,3519,1810,2948,2478,3431,4759,2778,3366,1535,2802,1107,4403,4807,3325,3060,1399,2439,3365,2608,3487]),(56231,[2961,915,3243,3243,2991,1845,1451,3799,3267,3611,3878,2905,1729,1582,2931,3481,1682,2179,1123,1840,3071,2504])]
private def n6_3 : LNR := [(63748,[2072,3536,2771,3217,2918,2355,2553,3127,2685,3532,2191,3080,3212,2791,2534,3482,3272,2524,2954,2730,3403,2809]),(59700,[3302,2456,3582,2296,3615,3712,2314,2862,1893,1865,2989,2415,3910,3643,1653,1201,2573,1422,2303,2748,4371,2575]),(64539,[3354,2108,1904,3253,2228,4312,3324,3993,1294,1942,2783,2211,3286,1704,2813,4040,4167,3446,2954,2838,2561,4024]),(63958,[3613,2100,1672,3303,2312,3940,3592,4066,1549,1934,2546,2068,3144,1543,2773,3833,4176,3401,2787,2686,2684,4236]),(62311,[3418,2563,3502,2391,3758,3389,2917,3100,2064,1863,2795,2514,3980,3577,1931,1235,2491,1559,2332,3462,4762,2708]),(68045,[3424,2392,2128,2300,2733,2276,3182,3696,4335,3372,3607,4221,5047,3790,2553,2829,3497,3298,1900,2962,1799,2704]),(56271,[1461,2725,1920,3257,2908,3798,3651,903,3000,2708,2353,2897,2542,2513,3812,2265,2703,1932,1924,3826,1313,1860]),(64264,[3486,3776,2463,2694,1144,2740,2671,2322,3787,1299,4379,3343,2469,3182,3221,4622,2289,1913,3824,2778,3741,2121]),(68628,[3645,4162,4750,2837,4359,2545,3565,2838,2493,2911,3590,3608,3169,1280,2583,2826,2941,2551,4528,2921,1446,3080]),(65379,[2583,2797,4791,3231,2472,3281,5154,2799,2957,3156,2224,1612,3040,3296,2916,3381,1927,5007,2646,1157,3629,1323]),(69499,[2763,5082,2188,4715,2511,4019,1896,3958,2516,3675,3917,3042,2533,3682,3142,1562,1181,4664,2442,3361,2921,3729])]
private def n6_4 : LNR := [(64627,[2559,3690,3014,3333,2972,2474,2226,2641,2708,3137,2055,3429,3051,2870,2883,3276,3753,2811,2777,2824,3353,2791]),(61758,[3565,2344,3859,2453,3350,3552,2325,2843,1880,2236,2946,2424,4497,3674,2021,1405,2436,1190,2243,3232,4313,2970]),(64563,[3835,2177,1895,3280,2418,4069,3367,3607,1469,1809,2705,2053,3442,1772,3239,3968,4443,3357,2681,2513,2395,4069]),(64438,[3200,2150,1697,3390,2336,4041,3664,4044,1208,1728,2512,2434,3277,1879,3057,4048,3896,3231,2725,2746,2731,4444]),(58679,[3463,2684,1812,1418,3935,2413,2023,1422,2970,3006,1683,2383,2723,3260,2058,3474,1397,4024,3551,3290,2142,3548]),(66205,[3231,3006,1708,2020,3013,1811,3807,4166,3569,2580,3637,4694,3965,4047,2582,2701,3458,3583,1964,2770,1949,1944]),(57862,[1792,2075,2140,3069,1723,3817,3902,1597,2820,3697,2118,3381,2936,2032,3721,2072,2304,2163,2597,4111,2258,1537]),(64654,[3769,4037,2395,2910,1104,2037,3266,2222,4074,2024,4167,2026,2229,3370,3148,4188,2651,1614,3332,3336,3834,2921]),(66531,[3095,3027,3818,2151,2719,3817,2607,5140,3871,2972,1133,2359,1453,4342,4169,2344,3172,2110,3562,3451,2176,3043]),(66019,[2824,3275,4899,3327,2407,3065,4954,2764,2820,3024,2300,1637,2939,3586,2428,3686,2449,4926,2328,1447,3308,1626])]
private def n6_5 : LNR := [(64967,[2504,3331,2904,3531,3094,2579,2026,2937,3128,3289,2207,3009,3327,2660,2883,3330,3643,2874,3001,2834,3465,2411]),(60680,[3515,2542,3504,2568,3579,3405,2459,2865,1878,1852,3093,2273,3876,3811,1862,1068,2708,1354,2237,3072,4326,2833]),(64731,[3648,2147,1846,3044,2309,4154,3144,4122,1175,2163,2806,2278,3328,1513,2987,4091,3998,3427,2732,3154,2715,3950]),(67994,[3836,4086,3717,3020,4284,2641,3690,3027,2856,3082,3426,4167,3501,844,3384,2757,2101,1998,4264,2100,2090,3123]),(59070,[3977,2140,1777,2462,3209,2266,2084,1416,2427,3060,1438,3290,2312,3853,1862,2967,1922,3644,4242,2580,2418,3724]),(66870,[3413,2747,1986,2312,2686,1194,4129,3984,3719,2852,3559,4038,4356,4039,2660,2467,3579,3456,1936,3245,1876,2637]),(61622,[2121,2472,2277,3126,2662,4527,4281,1157,3162,3625,2298,3476,2681,2507,3225,2537,3079,2040,2450,4285,2048,1586]),(59754,[1580,687,3547,3373,3871,2487,2116,3546,3787,2417,3696,3547,1201,2113,2504,3670,1913,2753,1450,2814,3160,3522]),(64562,[3066,3631,4270,1052,2435,3566,2224,4673,3412,2700,1361,2893,1320,3778,4073,2761,3365,2475,3123,3398,1981,3005])]
private def n6_6 : LNR := [(64860,[2648,3267,3005,3704,2891,2241,2310,2847,2913,3369,2124,3105,3231,2671,2836,3162,3717,2940,2943,2883,3490,2563]),(62687,[3647,2580,3580,2553,3500,3507,2872,3087,1894,2143,2912,2580,3942,3600,1765,1174,2594,1430,2426,3278,4846,2777]),(63284,[2966,3844,2631,2835,861,2750,2655,1940,4531,1114,3781,3035,2775,2843,2839,3873,2448,2062,3648,3096,3627,3130]),(66681,[3663,4158,3851,3012,4142,1607,4314,3139,2464,3106,3214,3318,3055,1220,3510,2797,2110,1800,3950,2651,2070,3530]),(63439,[3847,2438,2059,2108,3795,2637,2689,1599,2579,3293,1595,3186,2558,3882,1549,3784,1809,3893,4189,3662,2686,3602]),(64179,[2977,3382,1925,1606,2929,1786,3374,3666,4191,2915,3506,3561,4387,3437,2108,2412,3613,3655,1404,3141,1458,2746]),(70561,[1411,2354,3088,1815,3287,2691,3170,2000,2384,3885,4818,2864,2866,3717,4302,2408,4529,3754,3955,3019,4049,4195]),(62152,[2145,1011,3742,3174,3795,2345,2187,3834,3544,3151,3764,3264,1421,2063,2498,4066,1775,2716,1041,3680,3528,3408])]
private def n6_7 : LNR := [(64656,[2234,3408,2864,3468,2968,2482,2306,3017,2905,3407,2041,3040,3385,2681,2862,3381,3363,2837,2989,2872,3564,2582]),(60324,[2572,2735,2170,3355,2940,3753,4003,885,2618,3464,2704,3002,2359,2848,3848,2714,3399,1559,1885,4049,1740,1722]),(67252,[2807,3783,3136,3093,1081,2995,3210,2351,4210,1363,4068,3038,2804,3489,2156,4433,2753,2152,4149,3687,3471,3023]),(63818,[2873,4365,3721,2256,4468,2133,3560,3084,2893,2716,3396,2873,3194,612,3038,2466,2197,2421,4084,2676,1739,3053]),(61545,[4270,2209,1472,2189,4101,2546,2337,1921,2528,3150,1907,3479,2057,3789,2067,3601,1722,3682,4217,2599,2951,2751]),(69600,[2957,4840,2104,5029,2686,3846,2266,3573,2434,3785,4156,3006,2400,3622,3115,1615,1370,4460,2499,3391,2879,3567]),(70811,[1655,2454,3457,1165,2893,3518,2939,1838,2696,4765,4646,3075,3429,3444,4303,3065,3576,3624,3556,2315,4127,4271])]
private def n6_8 : LNR := [(65245,[2396,3479,3156,3514,2897,2151,2426,2946,2544,3365,2178,3136,3316,3059,2981,3607,3274,2910,2926,3019,3361,2604]),(61525,[3130,2399,3709,2593,3668,3246,2312,3146,1665,1708,3080,2319,4280,3709,2098,1091,2418,1709,2611,3687,4329,2618]),(63325,[3194,2005,1546,3389,2459,3876,3276,4064,1410,1753,2598,1827,3353,1732,3433,3730,3940,3486,2682,2822,2502,4248]),(63231,[3100,2212,1660,3071,2157,3910,3563,4251,1126,1832,2568,2499,3390,1641,3272,4292,3345,3315,2606,2670,2770,3981]),(61099,[2934,2844,1459,1978,2411,1896,3009,4028,3858,3655,3765,3366,4583,3877,1774,2533,3918,2527,2006,1124,1176,2378]),(57345,[1725,2077,2293,3621,2181,3954,3966,1329,1991,3460,2827,3631,2075,2610,3010,2049,3351,1805,2855,4193,1504,838])]
private def n6_9 : LNR := [(65538,[2730,3543,3119,3292,3061,2379,2225,2864,3033,3318,2058,3038,3208,2638,2902,3354,3704,2986,2734,3223,3513,2616]),(61795,[3387,2540,3594,2509,3726,3536,2404,2863,1927,1914,2978,2058,4395,3859,2271,1447,2360,1432,2357,3260,4381,2597]),(63878,[3071,2337,1697,3032,2499,4152,3299,4191,1178,1995,2683,1963,3274,1788,2790,4239,4110,3417,2806,2833,2493,4031]),(61649,[4010,1971,1628,3003,3696,1911,2263,1518,2604,3618,1901,2222,2785,4289,1704,3326,1832,3737,4736,3278,2131,3486]),(66160,[2725,2611,1552,1975,3011,1838,4107,4294,4540,3159,3524,3643,4291,3820,1699,2140,4057,3372,1987,3108,2072,2635])]
private def n6_10 : LNR := [(65567,[2566,3394,2981,3761,3080,2343,2283,2755,3007,3054,2108,3153,3298,2838,3040,3249,3686,3009,2882,2968,3485,2627]),(60873,[3116,2638,3486,2660,3821,3518,2472,2857,1645,1614,3094,2447,4266,3952,2207,1454,2339,1379,2276,2877,4202,2553]),(68917,[3161,3656,3605,3518,4572,2450,3946,3256,3525,2906,3366,3465,3834,681,3253,2360,2134,2048,4977,2511,2081,3612]),(59413,[3404,2347,1265,2197,4348,2367,2358,1479,2788,3034,1651,2428,2032,3983,1616,3378,1862,3694,4388,2906,2460,3428])]
private def n6_11 : LNR := [(65604,[2494,3331,3033,3707,2946,2451,2140,2778,2937,3310,2186,3117,3705,2850,3094,3491,3317,2924,2917,2942,3252,2682]),(65311,[3497,3600,2809,2801,701,2839,2823,2098,4968,1386,4068,2233,2750,2878,2638,4026,2796,1984,4205,3468,3981,2762]),(67752,[2452,3985,3580,3351,4954,2262,4325,3462,3029,2885,3626,2837,3295,1064,2822,2622,2509,1999,4936,2750,1893,3114])]
private def n6_12 : LNR := [(65073,[3709,2863,2930,3166,2992,3004,2112,2415,3208,3061,2507,3470,2966,2484,3674,2889,3487,3287,2672,2494,3158,2525]),(59322,[3482,1930,4245,2571,2182,2814,1981,2793,1441,1605,2961,2772,4585,3395,2339,1103,2232,2047,3005,3409,3701,2729])]
private def n6_13 : LNR := [(67593,[3427,2870,3103,3484,3285,2833,2297,2517,3673,2933,2624,2927,3386,2598,3601,2987,3536,3464,3016,3419,3125,2488])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 22 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2930 188867800 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2930 188867800 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2930 188867800 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,2,3,4,5,6,7,8,9,11,12,13,15,20]
private def cSh7 : LNN := [[11,1,1,0,2,3,4,5,6,8,9,10,7,2],[1,11,0,1,5,6,2,3,4,11,7,8,9,4],[1,0,11,0,4,5,6,2,3,10,11,7,10,5],[0,1,0,11,3,4,5,6,2,9,10,11,11,6],[2,5,4,3,11,0,1,1,0,3,4,5,7,7],[3,6,5,4,0,11,0,1,1,2,3,4,11,8],[4,2,6,5,1,0,11,0,1,6,2,3,10,9],[5,3,2,6,1,1,0,11,0,5,6,2,9,10],[6,4,3,2,0,1,1,0,11,4,5,6,8,11],[8,11,10,9,3,2,6,5,4,11,0,1,6,11],[9,7,11,10,4,3,2,6,5,0,11,0,5,10],[10,8,7,11,5,4,3,2,6,1,0,11,4,9],[7,9,10,11,7,11,10,9,8,6,5,4,11,2],[2,4,5,6,7,8,9,10,11,11,10,9,2,11]]
private def cU7 : LU1 := [[(3,9,10,20000),(3,9,10,20000),(1,9,11,20000),(2,9,11,20000),(2,9,11,20000),(1,9,11,20000),(4,12,13,20000),(5,9,13,20000),(4,12,13,20000),(5,9,13,20000),(6,11,12,20000),(6,11,12,20000),(7,10,12,20000),(7,10,12,20000),(8,9,12,20000),(8,9,12,20000),(4,12,13,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(4,12,13,20000),(1,9,11,20000),(1,9,11,20000),(5,9,13,20000),(8,9,12,20000),(5,9,13,20000),(8,9,12,20000),(3,9,10,20000),(3,9,10,20000),(7,10,12,20000),(1,10,12,20000),(1,10,12,20000),(7,10,12,20000),(2,9,11,20000),(2,9,11,20000),(6,11,12,20000),(2,11,12,20000),(2,11,12,20000),(6,11,12,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,11,20000),(3,9,11,20000),(11,12,13,20000),(11,12,13,20000),(2,10,11,20000),(2,10,11,20000),(11,12,13,20000),(11,12,13,20000),(3,9,11,20000),(3,9,11,20000)],[],[],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(238078,[8491,11001,8939,7578,12317,9885,9843,7827,9191,8857,10387,9615,8383,8451,6697,8654,9224,8948,12334,7839,10695,6779,9628,6500,11479,8536]),(233139,[12113,7012,5269,8991,10477,10924,8414,16335,6481,9779,16070,4972,9067,10152,8385,6066,2052,6936,11670,11415,5087,6628,9563,13501,6976,8804]),(233379,[13041,5747,6745,11415,9319,12876,7735,12387,8697,7719,17804,4102,7912,9710,6654,8562,2132,6171,11076,11274,8126,8808,7473,13456,7111,7327]),(249106,[3278,8834,7875,12131,4629,15222,9341,8691,7823,8002,6908,12838,11617,7793,15629,8011,8310,6089,13859,11178,14050,8956,14212,10067,6947,6816]),(235538,[6310,7942,15109,7033,7038,8787,8872,14923,10496,5063,12366,8464,10271,7368,10608,2557,15498,14554,9799,8503,7190,12122,4375,6883,8470,4937]),(234728,[11906,7519,6363,14295,8171,6360,7533,8132,5016,14630,8678,10320,7424,2192,10826,11705,8651,17871,10663,3058,7652,9895,11695,9461,8307,6405]),(229997,[11803,4955,12387,12324,13038,11829,12485,3460,3880,9227,9398,7954,11329,8945,7904,9281,13997,6592,4352,12306,8364,6236,8887,5961,2255,10848]),(268124,[11169,8341,5640,7660,5864,13266,11469,10744,10104,8878,6459,11789,14688,13163,645,14036,11695,14623,9494,12518,10889,13262,10186,10310,11170,10062]),(213241,[4682,10119,4704,11052,7379,10114,8295,9373,9863,3461,8217,7647,7769,10435,8280,9263,10350,6652,3079,290,6563,8795,9103,10152,11310,16294]),(235422,[9078,7178,12058,3216,5512,1098,6811,8779,9046,13513,14174,10376,7683,10077,6642,8370,10558,3532,5450,9380,14202,14261,16648,8530,8889,10361]),(244608,[12224,10787,13345,11293,7606,9266,10341,14995,4419,10577,3488,12185,903,11314,10335,11985,10297,3840,9553,11666,9366,10056,3967,9130,14704,6966]),(259279,[8619,15285,6407,13344,9035,1495,13861,9405,13406,12362,6710,5151,8415,10516,10374,5943,12142,11169,14016,12717,9168,7081,9194,11301,5235,16928]),(209002,[7880,3507,8836,2545,6749,6052,11273,3485,15815,11954,5754,11112,11175,11845,12826,12395,5260,8609,7103,9130,4114,2590,3773,9145,10616,5459]),(258838,[6410,11173,15869,9230,8597,9992,13519,15559,14725,5151,14652,9731,9206,5576,12220,7993,11887,15106,5427,10323,7220,10411,7626,6949,9546,4740])]
private def n7_1 : LNR := [(249452,[7272,9737,10020,9033,13367,10446,10318,8805,10251,10622,11224,11547,8983,9271,7389,9146,7762,10194,9173,8401,11551,7168,9314,7935,11707,8816]),(238118,[3900,9503,5253,10728,5587,15608,8952,7306,10423,7920,6047,11867,9989,7921,14298,3888,9576,5965,12011,11741,13309,9771,14434,9810,7281,5030]),(237217,[13225,6065,5869,11688,9705,11860,6656,15840,9868,10704,15289,5753,9701,8247,6816,7358,2842,4933,12911,10635,6922,8136,7215,12885,7300,8794]),(268847,[12640,10563,6265,4964,7253,13323,10481,11279,9462,8237,5571,12066,14765,10233,2124,12497,11689,14805,8891,13315,7959,11979,12125,13953,12108,10300]),(211567,[4061,6485,6070,9687,6005,11109,7426,9427,10278,2616,8862,7316,3955,11507,7036,14089,9833,7683,3189,2285,9231,7094,10228,11780,9818,14497]),(236998,[5207,10367,16539,7616,5469,9101,9171,15818,11631,4597,13291,9309,8313,7337,8307,5980,14254,14682,10321,8469,6373,10914,7219,4777,5913,6023]),(241664,[13316,7369,5031,9651,9034,6103,6803,5888,5369,12772,11684,13577,5257,6295,12913,10721,11633,14700,14172,2699,6414,12288,12048,7430,9614,8883]),(230725,[11653,4041,10339,8205,15071,11611,9173,6423,4927,11313,8758,7078,13225,5935,9423,9722,16610,5542,5190,11742,7332,6421,8738,6037,4455,11761]),(251464,[14305,9949,13756,7498,13816,9576,4039,9632,14671,5342,2643,7912,9408,9564,13795,8338,2631,11141,11158,10195,10279,12063,11774,5250,7455,15274]),(210713,[8943,5058,9561,3777,4726,7316,12399,1976,15932,11697,7540,8660,10003,10745,10658,8865,6029,7794,8278,9822,1663,5734,5199,9841,12467,6030]),(253704,[10310,9479,13547,5370,6497,4840,10522,11916,7690,16055,11676,2605,11876,12583,11550,8145,10140,6204,3969,4661,14729,12990,15703,10505,12037,8105]),(232992,[10856,10757,12115,12177,7559,8438,11598,12200,1714,11358,2505,12767,2435,15270,8741,8967,9873,3840,12543,9670,9673,10250,2625,5818,11982,7261]),(239958,[12382,7407,13361,13520,12109,12499,9902,3701,5655,10940,10998,8096,13474,7376,7659,11495,16048,4571,5082,11052,5612,7321,9240,4748,4624,11086])]
private def n7_2 : LNR := [(241322,[7529,10992,9394,8277,14384,9460,10153,8561,9942,10048,9435,9732,8718,7778,6292,8104,8677,8840,10232,7761,10805,8043,9157,9261,11370,8377]),(243971,[2388,8462,7769,10439,6461,15667,9094,6889,8610,8819,6441,9966,10307,7476,13962,7422,8688,6259,12617,12044,13069,10680,15550,12331,6715,5846]),(233770,[13666,6021,11545,9694,13986,11492,10830,4770,5659,8643,9079,9051,11008,8702,8776,10697,15826,5333,4987,11923,7503,5267,10311,6699,1933,10369]),(276885,[13037,9923,6822,6530,7114,14239,11785,8544,10503,7281,8207,12808,15302,12000,3229,12036,12586,12455,12021,11610,7709,16010,9377,11427,12657,11673]),(223596,[5057,9590,4705,10435,8154,12103,5887,10893,11322,5690,8597,7479,8268,10112,10663,9992,11673,7473,2074,1594,6310,8293,7839,11893,11882,15618]),(239500,[6359,8200,14758,5720,8113,8809,10346,14848,9988,4339,13792,8676,8884,6405,12148,4440,14105,15693,8487,9936,7212,10257,5764,7357,8806,6058]),(245470,[12492,6352,4220,12806,11039,6441,10442,7919,5884,12306,10348,11583,5051,6497,13527,13015,9606,16726,10055,4469,7529,11652,12417,7680,9616,5798]),(250669,[7390,12686,4912,13687,8542,2153,13148,6724,9895,10455,9255,3004,10209,8868,11444,8305,10632,11408,12237,15724,11994,8131,5619,8813,9272,16162]),(251888,[14666,10487,14359,8738,11979,10149,5577,9401,11856,8491,3319,2218,12378,12841,13367,8034,4263,11745,9084,7678,11045,10689,13188,5484,10207,10645]),(207480,[6461,4112,8804,1859,5981,5350,10467,2840,15951,11015,8167,9521,8120,12194,9694,10977,6316,8154,7661,11547,1997,5764,8421,8150,12150,5807]),(256067,[6950,14641,8476,13353,5571,4138,10067,7925,10710,13261,11023,4352,6850,12042,7686,7375,12268,13306,15832,13424,10041,3903,9867,9618,6582,16806]),(284741,[14489,10690,7431,6599,6497,14327,11778,10562,9597,10469,8726,15135,14378,13467,3671,10287,11573,15548,7700,12872,10778,11501,10627,12681,12371,10987])]
private def n7_3 : LNR := [(244073,[6826,10675,9697,8706,14084,9989,9941,7873,9413,9834,10508,10110,8859,8227,6464,9631,8758,9263,10895,8182,11262,8467,7955,8617,11215,8622]),(244351,[13083,7319,4993,12902,10234,7341,8931,5965,6407,12252,11153,11999,3889,7419,13264,11008,9500,16231,11288,4213,6410,13461,11055,9175,8554,6305]),(249241,[13568,6289,13069,11443,13527,12772,9072,6417,7440,12418,10246,11685,11595,7743,10501,9987,15900,6697,4796,10684,8153,6231,7411,7350,1467,12780]),(274604,[13456,9163,7422,5600,7458,13549,13219,10615,8734,9966,6034,13381,13874,12462,2812,9128,10336,15166,9376,12099,9285,13085,11126,13676,11194,12388]),(218386,[5147,6943,5026,11506,8805,11239,7637,10336,11664,5685,7083,7715,6728,11677,8546,6949,10568,8787,1689,1447,8181,7093,9708,11161,12211,14855]),(226900,[6317,9349,14541,5482,7982,8243,11346,14998,10548,3002,10979,7649,7057,6905,9576,4444,12914,15143,8868,9257,7088,9660,6982,7933,5952,4685]),(255271,[12680,11084,13010,10247,8544,9640,12088,15145,4886,11971,3302,8007,3412,13051,11417,11764,12794,3219,11177,9092,9372,10347,6966,9374,15542,7140]),(266051,[6942,13327,6312,13275,8653,3689,8317,8565,14175,11586,11805,4218,5856,12840,10575,11352,13342,12103,10503,17313,12158,7579,9647,11216,7919,12784]),(244616,[13558,10190,12565,7425,13424,10105,3702,10083,13673,5409,2942,7008,9483,7564,13207,10288,1204,11099,9192,11757,10618,12428,10618,3890,9373,13811]),(238889,[14372,8859,14713,8194,12088,7152,1419,5098,8858,2388,6324,6942,11119,10479,13536,6639,3693,11615,9811,11408,11661,8856,11018,6816,13209,12622]),(205573,[3856,10295,4227,8857,7158,12983,5300,9755,7204,5954,9118,7032,6470,10827,8267,8389,9983,9026,260,2601,6610,6510,9146,9482,11623,14640])]
private def n7_4 : LNR := [(247513,[7215,12174,9921,8914,13979,10225,8740,7918,9875,10932,10653,10002,9850,8905,7303,9690,8815,8884,10609,8044,10677,9013,7262,10223,9842,7848]),(236751,[2434,10793,6204,8832,5097,15089,7686,9589,7893,10008,5364,11855,11264,6342,14855,6739,7871,6296,12358,12245,11998,9182,14320,10870,5195,6372]),(228772,[13089,4356,5498,11846,9978,9112,8113,15331,9129,8423,14471,6086,10801,9764,5871,6749,3204,5105,12851,10080,6120,6563,9310,12506,7461,6955]),(236307,[13398,4170,4470,12067,10671,9814,8507,16446,11227,7481,15638,8407,9775,9617,6799,8727,3440,4422,12190,10635,6380,7489,8866,11148,7407,7116]),(240710,[4268,8466,6993,10978,5026,16432,9970,6485,10032,7739,6787,11395,9658,6185,14133,6630,9323,4707,13432,10802,13465,10969,13461,10046,7158,6170]),(233593,[13567,7914,2682,11292,10556,5879,8442,7463,5573,13440,8948,11170,6529,6708,12847,9320,10012,16336,9510,3272,7292,12482,11214,9236,7772,4137]),(247574,[14573,6434,12375,9001,13863,11519,11223,6903,7202,8771,9772,9472,11241,6251,11766,11870,16637,5429,4086,11522,9071,5570,9185,10198,2165,11475]),(282289,[13051,8671,7016,7597,6501,13819,12128,9048,9070,8113,9101,12469,16154,12022,2538,13627,12526,13689,11641,12800,9311,13787,11519,10377,14091,11623]),(237118,[8732,8259,10473,5394,5773,9129,16770,6029,16247,13724,10050,11475,9694,7373,13383,11004,4784,9234,6235,9785,4043,4376,6653,6843,13029,8627]),(208210,[8390,6808,9193,1195,3332,7842,11722,2281,14018,10855,9825,9671,9496,9581,11141,12943,4264,8219,10177,8065,4922,4655,4948,6837,9975,7855])]
private def n7_5 : LNR := [(233844,[8699,11610,8610,7796,13249,9891,9371,8002,10147,9318,9233,10298,7115,8113,5968,9481,7525,8717,9342,8819,11073,9076,7617,9696,8353,6725]),(245143,[4362,9147,7774,12131,5029,15351,11213,6504,9171,6451,6622,12576,9925,6824,14720,6414,8446,5265,13919,11197,13687,10621,13656,10953,6529,6656]),(249074,[14491,3693,7185,12529,10109,10975,9249,14618,8896,7751,17064,7489,9448,9788,8749,6939,3679,5494,13577,10506,8387,7388,7276,14260,9423,10111]),(239388,[12245,4498,6573,12568,9761,12450,7834,15485,8129,10498,16148,3166,11933,10135,7376,6930,3024,6173,12318,9186,8383,7618,7151,11590,9896,8320]),(243597,[6745,9677,14796,9832,7867,8049,14139,15200,12362,2157,12753,9297,9874,7367,9281,6247,13248,14590,8147,9135,7943,10547,8299,4750,7346,3949]),(239363,[13029,7962,5852,11369,10065,5880,7292,5521,5624,10986,10030,10084,5912,7012,12315,10503,11737,15708,14264,2622,5563,11741,12821,11179,8131,6161]),(237786,[10699,6371,12009,9870,12739,14245,7758,6006,5452,12185,10712,4275,11032,5337,9635,14003,16182,5806,3895,13101,7224,7105,8371,9260,3548,10966]),(259775,[13455,11000,14864,9580,13956,10220,3248,9366,14828,6356,5321,8052,10011,9134,13172,9120,3883,10209,9513,10135,8464,12929,13947,3920,11855,13237]),(238513,[10320,7894,11812,5932,6291,1088,8418,9360,9090,13271,13762,11825,9120,8912,6738,4843,9444,3142,5011,7240,13786,15488,14402,9755,10506,11063])]
private def n7_6 : LNR := [(244579,[7625,12618,9608,7028,14044,9971,9457,8100,9736,9390,10432,9071,8618,8903,7476,10128,9147,8251,10873,7985,10326,9459,8382,10818,9233,7900]),(244196,[2035,6936,7949,9585,5975,15156,8525,8089,7639,7848,5826,12144,9916,7452,15487,6937,9243,7023,14608,12673,12373,8612,14543,12174,7375,8073]),(245105,[12938,3917,6565,12674,10204,10545,8672,16731,10974,9002,16110,6184,9252,9654,7560,9520,3877,5423,12198,10647,8061,5814,9243,12706,8622,8012]),(221496,[6481,10685,4401,11412,7834,9509,5774,10029,11146,2724,8248,8762,9656,10330,9987,8426,12390,7155,1892,2354,6887,6275,10392,12212,12986,13549]),(237051,[5167,7076,15531,7613,7238,7825,9160,13919,9479,3470,13662,8944,10884,9197,10303,5695,13361,15928,10182,7795,10142,10832,3462,5862,8280,6044]),(243154,[12451,7667,5688,12709,9923,7115,7799,7455,6670,12914,9624,11100,4034,8522,12731,15486,8824,17689,10919,3121,6475,10898,12361,9732,5923,5324]),(251083,[5210,12815,5727,15143,10029,984,11350,10329,12391,13400,6130,5450,11288,8266,9095,7810,9926,12228,11908,14273,10431,8853,6628,9537,6764,15118]),(240309,[12736,10255,12617,10917,7855,8672,8121,11684,4289,9923,4354,12113,1155,9183,10041,9296,12859,4751,11156,12564,7171,8220,4425,10793,17411,7748])]
private def n7_7 : LNR := [(235308,[7241,11064,9191,7257,13607,8996,8545,8559,7935,9250,9314,9496,9249,7606,6847,10069,7643,10014,10730,8624,11538,6932,7747,9506,9780,8568]),(237639,[1945,9476,6381,10849,5059,14773,9074,9250,8670,7072,6468,11665,10727,6211,14841,9582,7671,5760,12352,11940,13509,10086,13868,8884,5532,5994]),(264991,[14137,6984,6870,6605,6373,12143,11820,8799,9736,6526,4714,12020,14186,12497,1653,11026,11783,14486,9890,12129,12056,12828,9853,13951,11962,9964]),(213033,[5584,9348,4133,9529,7665,10252,5907,9895,9735,4430,8386,8199,7663,13465,9402,8754,11360,7910,3164,103,7949,6438,7639,10456,11179,14488]),(242227,[6318,10628,15435,5951,6782,7688,10354,15292,11083,1285,14755,10012,7495,6446,10681,9246,13467,14938,10038,9362,6962,11322,7361,6098,5793,7435]),(235356,[13083,15719,11653,13860,5598,6502,10259,14181,3758,9545,2842,9085,5557,9006,9446,11594,10390,4115,9136,10264,7804,7488,6638,9385,15150,3298]),(253655,[7694,12976,4461,13477,8163,3270,12646,7280,9432,12357,11326,3821,8529,11340,11291,6582,10567,12712,10938,16371,11313,8161,7473,7241,9015,15219])]
private def n7_8 : LNR := [(246804,[7856,12407,9882,8537,13991,9486,9278,8088,9278,8963,10830,11590,9929,8831,7514,9702,8501,8761,11029,7453,10780,8163,8232,9632,9807,8284]),(222393,[11992,4200,11024,10538,12865,10697,8427,5796,6296,10086,7075,8066,12335,8547,8481,11691,15511,7191,4670,10520,9670,3116,7700,6052,925,8922]),(259543,[14424,9818,3503,1681,6878,12762,11487,11669,8827,7645,6342,12587,14110,9688,3822,11803,11292,13789,10164,12125,10059,12388,9741,10055,11021,11863]),(220733,[4494,6751,6855,13157,9343,7949,7255,9773,9436,3700,7015,10232,10748,10178,8902,8828,10940,6311,5179,432,3644,12134,8270,11852,11613,15742]),(233685,[9746,8174,11683,5734,5010,661,8253,9839,9072,13943,12663,12008,9834,9425,5744,6637,8625,4192,4363,7309,15448,13747,15259,8647,9098,8571]),(245295,[13277,9691,13796,7950,12655,8931,1774,8648,12079,4816,4846,7894,9520,12192,12842,8882,2759,11202,9910,11840,9108,10719,13800,4294,9690,12180])]
private def n7_9 : LNR := [(241378,[7258,12816,11031,8912,12824,8476,8721,8174,8418,9092,9465,9975,9156,7867,7075,10868,8013,9002,9115,9077,8903,10019,8003,12489,8457,8172]),(242070,[3864,10707,8076,11320,3826,15605,9615,5845,7247,7570,7402,13296,10268,8930,15230,6555,6191,6749,12078,11665,14983,9089,11418,11134,6431,6976]),(231332,[13187,5156,4485,9650,10878,11964,8736,14819,7395,8322,16786,5451,8134,11277,8369,6829,749,5868,11067,11052,8189,8069,6802,12518,6718,8862]),(223731,[3796,10207,4430,11106,9028,10350,6929,10602,8104,5311,10416,9230,9792,12635,9285,10637,10280,7561,3715,0,6732,9503,8707,7177,12031,16167]),(247307,[12326,8708,16053,13580,10818,11072,3392,8169,13738,10176,3178,5122,9678,8346,8159,8806,2478,13538,10836,7796,10185,10134,13460,4728,10735,12096])]
private def n7_10 : LNR := [(233369,[8024,12590,9739,9064,12279,8148,9906,8870,9942,9390,8035,9469,9437,7260,5822,9602,7338,9472,9044,7691,10596,7810,7924,10722,7993,7202]),(236181,[4485,10412,5191,9702,6314,13782,11455,6066,9590,4979,6244,12232,11572,8279,15646,6249,9339,4267,13180,10659,13840,9339,14163,8697,6036,4463]),(263802,[10347,9683,5794,5679,7309,13305,12193,11048,5724,9024,6669,11978,13947,12989,1248,12745,9526,14838,9193,15284,6049,12004,14769,11843,10162,10452]),(254489,[5474,11027,3229,12780,10426,2799,8375,8396,13050,12462,9344,4152,9135,10515,11226,11652,12541,12055,10060,16523,11768,11043,5413,8321,8998,13725])]
private def n7_11 : LNR := [(234634,[9920,11884,9813,8260,10044,7552,6779,6730,9067,9543,10078,10625,11314,7761,7609,8709,8759,8770,10077,7696,11080,9310,5689,10920,8891,7754]),(219574,[12909,5901,9740,10144,12449,13273,10144,3996,4731,9683,9657,6339,10440,7281,6641,9143,16110,6096,3342,12895,9033,4758,9148,4316,3010,8395]),(224540,[9280,11961,13309,11225,5759,9321,11992,12579,2791,10468,2272,11334,100,11739,7327,9429,7708,4632,10429,10545,9324,11114,3002,6743,11958,8199])]
private def n7_12 : LNR := [(245042,[8819,11242,10248,9191,10801,10341,8242,6419,9952,9611,11020,9188,6926,8474,7893,11446,8670,9485,8395,9520,9970,11774,6599,12762,9088,8966]),(247450,[5360,8367,17001,4602,7619,10214,10420,16892,9419,7115,12937,2492,12821,10211,12617,6713,14398,13848,10669,5639,9149,13231,5376,9422,7275,3643])]
private def n7_13 : LNR := [(239028,[7006,10697,9538,9083,13148,6895,10024,9368,8182,9203,8249,10428,11208,10147,7598,9522,8712,9303,9672,8105,10462,5709,9995,9622,10129,7023])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 8192 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 67108864 9248 2223663104 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 67108864 9248 2223663104 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 67108864 9248 2223663104 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [130535,130547,130542,114667,114670,114669,114682,1096701]
private def b2n (b : Bool) : Nat := if b then 1 else 0
private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 \/ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  . exact ⟨0, 1, by simp [ha]⟩
  . exact ⟨1, 0, by simp [hb]⟩
private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 \/ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
private lemma dirListF2_det_ne_zero :
    ∀ p ∈ dirListF2, ∀ q ∈ dirListF2, p ≠ q -> p.1 * q.2 - p.2 * q.1 ≠ 0 := by decide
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
private def sortedPtsOfSet (E : Finset F2) : List Nat :=
  (List.range 25).filter fun p => decide (f2OfNat p ∈ E)
private lemma mem_sortedPtsOfSet (E : Finset F2) (p : Nat) :
    p ∈ sortedPtsOfSet E ↔ p < 25 /\ f2OfNat p ∈ E := by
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
private lemma lineCount_affImage_mapRow (S : Finset F2) (a b c d r0 s : ZMod 5)
    (hs : s ≠ 0) (hdet : (s * a) * d - (s * b) * c ≠ 0) (r : ZMod 5) :
    lineCount (affImage (s * a) (s * b) c d (-s * r0) 0 S) 1 0 (s * (r - r0)) =
      lineCount S a b r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := affEquiv (s * a) (s * b) c d (-s * r0) 0 hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_) (fun _ _ _ _ h => e.symm.injective h)
    (fun x hx => ⟨e x, ?_, e.symm_apply_apply x⟩)
  . simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
    have hs' : e.symm (affMap (s * a) (s * b) c d (-s * r0) 0 x) = x := e.symm_apply_apply x
    rw [hs']; refine ⟨hx, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0) at hlin
    have hmul : s * (a * x 0 + b * x 1) = s * r := by linear_combination hlin
    exact mul_left_cancel₀ hs hmul
  . simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0)
    linear_combination s * hx.2
private lemma gridOfSet_eq_base_plus_rest (S B : Finset F2)
    (hB_sub : ∀ x ∈ B, x 0 = 0 \/ x 0 = 1)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) -> (x ∈ S ↔ x ∈ B)) :
    ∃ rest : List Nat,
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, 10 <= p /\ p < 25) ∧
      rest.length + B.card = S.card ∧
      gridOfSet S = rest.foldl gridSet (gridOfSet B) := by
  let rest := (sortedPtsOfSet S).filter (fun p => !(p < 10))
  have hrest_pw : rest.Pairwise (· < ·) := (sortedPtsOfSet_pairwise_lt S).filter _
  have hrest_bd : ∀ p ∈ rest, 10 <= p /\ p < 25 := by
    intro p hp
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    exact ⟨by omega, hp.1.1⟩
  have hB_eq : B = S.filter (fun x => x 0 = 0 \/ x 0 = 1) := by
    ext x; simp only [Finset.mem_filter]
    constructor
    . intro hx; exact ⟨(hmatch x (hB_sub x hx)).mpr hx, hB_sub x hx⟩
    . rintro ⟨hxS, hx01⟩; exact (hmatch x hx01).mp hxS
  have hR_set : setOfPts rest = S.filter (fun x => ¬(x 0 = 0 \/ x 0 = 1)) := by
    ext x
    rw [mem_setOfPts_iff rest (fun p hp => (hrest_bd p hp).2) x]
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, f2OfNat_natOfF2, natOfF2_lt, true_and,
      Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_filter]
    have hlt10 : natOfF2 x < 10 ↔ x 0 = 0 \/ x 0 = 1 := by
      have h : ∀ a b : ZMod 5, 5 * a.val + b.val < 10 ↔ a = 0 \/ a = 1 := by decide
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
  if 1443 <= ssq && ssq <= 99999 then
    let scb := gridSumCube G
    if 12075 <= scb && scb <= 12338 then
      if gridClassifyH2 G == 3 && gridNoTwoEmpty G && gridFullDiff G then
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
    else some ws
  else some ws
private def checkLeafABC (a b cLo cLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun c =>
    runRange (fun d =>
      runRange (fun e =>
        let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH3 a) b) c) d) e
        stepGridLeaf G
      ) (d + 1) (24 - d)
    ) (c + 1) (24 - c)
  ) cLo cLen ws).isSome
private def checkLeafAB (a bLo bLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun b =>
    runRange (fun c =>
      runRange (fun d =>
        runRange (fun e =>
          let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH3 a) b) c) d) e
          stepGridLeaf G
        ) (d + 1) (24 - d)
      ) (c + 1) (24 - c)
    ) (b + 1) (24 - b)
  ) bLo bLen ws).isSome
private def checkLeafA (aLo aLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun a =>
    runRange (fun b =>
      runRange (fun c =>
        runRange (fun d =>
          runRange (fun e =>
            let G := gridSet (gridSet (gridSet (gridSet (gridSet baseH3 a) b) c) d) e
            stepGridLeaf G
          ) (d + 1) (24 - d)
        ) (c + 1) (24 - c)
      ) (b + 1) (24 - b)
    ) (a + 1) (24 - a)
  ) aLo aLen ws).isSome
private def lw_0 : List Nat := [44128,459328,58529,356130,147329,148130,350529,252128,251328,355329,44129,345730,58528,444928,157729]
private def lw_1 : List Nat := [24035,38436,24037,38437,24036,38435,24038]
private def lw_2 : List Nat := [148128,454529,252130,251329,355328,148129,454528,48928,53729,449730]
private def lw_3 : List Nat := [128035,128036,128038,434436,434435,128037,434437]
private def lw_4 : List Nat := [256929,345728,246530,444929,157728,231237,231235,231236,231238,335237,335236,335235]
private def lw_5 : List Nat := [424838,424835,424837,424836,137636,137637,137635]
private def lw_6 : List Nat := [36135,426535,332935]
private def lw_7 : List Nat := [129735]
private def lw_8 : List Nat := [44130,459329,246529,356128,147328,152929,350530,48929,53728,449728]
private def lw_9 : List Nat := [127237,127236,439237,439235,127238,127235,439236]
private def lw_10 : List Nat := [152928,350528,252129,53730,449729,232037,330437,232036,330435,232035,330436,232038]
private def lw_11 : List Nat := [132835,132837,429636,429637,132838,132836,429635]
private def lw_12 : List Nat := [134535,328135,436935]
private def lw_13 : List Nat := [25735]
private def lw_14 : List Nat := [256928,345729,246528,356129,157730,336036,336037,336035,336038,226435,226437,226436]
private def lw_15 : List Nat := [28838,33636,33635,33637,28835,28836,28837]
private def lw_16 : List Nat := [124935,432135,30535]
private def lw_17 : List Nat := [337735]
private def lw_18 : List Nat := [325636,236835,236838,325635,236836,325637,236837]
private def lw_19 : List Nat := [228935,238535,224135]
private def lw_20 : List Nat := [233735]
private def lw_21 : List Nat := [327335,35335,431335,139335]
private def lw_22 : List Nat := []
private def lw_23 : List Nat := []
private def lw_24 : List Nat := []
private theorem ok_leaf_0 : checkLeafABC 10 11 12 3 lw_0 = true := by decide
private theorem ok_leaf_1 : checkLeafABC 10 11 15 10 lw_1 = true := by decide
private theorem ok_leaf_2 : checkLeafABC 10 12 13 6 lw_2 = true := by decide
private theorem ok_leaf_3 : checkLeafABC 10 12 19 6 lw_3 = true := by decide
private theorem ok_leaf_4 : checkLeafAB 10 13 1 lw_4 = true := by decide
private theorem ok_leaf_5 : checkLeafAB 10 14 1 lw_5 = true := by decide
private theorem ok_leaf_6 : checkLeafAB 10 15 4 lw_6 = true := by decide
private theorem ok_leaf_7 : checkLeafAB 10 19 6 lw_7 = true := by decide
private theorem ok_leaf_8 : checkLeafABC 11 12 13 6 lw_8 = true := by decide
private theorem ok_leaf_9 : checkLeafABC 11 12 19 6 lw_9 = true := by decide
private theorem ok_leaf_10 : checkLeafAB 11 13 1 lw_10 = true := by decide
private theorem ok_leaf_11 : checkLeafAB 11 14 1 lw_11 = true := by decide
private theorem ok_leaf_12 : checkLeafAB 11 15 4 lw_12 = true := by decide
private theorem ok_leaf_13 : checkLeafAB 11 19 6 lw_13 = true := by decide
private theorem ok_leaf_14 : checkLeafAB 12 13 1 lw_14 = true := by decide
private theorem ok_leaf_15 : checkLeafAB 12 14 1 lw_15 = true := by decide
private theorem ok_leaf_16 : checkLeafAB 12 15 4 lw_16 = true := by decide
private theorem ok_leaf_17 : checkLeafAB 12 19 6 lw_17 = true := by decide
private theorem ok_leaf_18 : checkLeafAB 13 14 1 lw_18 = true := by decide
private theorem ok_leaf_19 : checkLeafAB 13 15 4 lw_19 = true := by decide
private theorem ok_leaf_20 : checkLeafAB 13 19 6 lw_20 = true := by decide
private theorem ok_leaf_21 : checkLeafAB 14 15 4 lw_21 = true := by decide
private theorem ok_leaf_22 : checkLeafAB 14 19 6 lw_22 = true := by decide
private theorem ok_leaf_23 : checkLeafA 15 2 lw_23 = true := by decide
private theorem ok_leaf_24 : checkLeafA 17 8 lw_24 = true := by decide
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 8)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 1536 1779 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 768 944 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2528 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 768 1077 22 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 2393 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 2675 22 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 2930 22 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | 7 =>
    have hlt : ∀ p ∈ cP7, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 7) = gridOfPts cP7 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP7 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP7 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 8192 9248 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 8 => omega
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
private lemma gridHasPar4_of_exists (S : Finset F2) (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (h5 : (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card = 1)
    (h4 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card) :
    gridHasPar4 (gridOfSet S) = true :=
  (gridHasPar4_iff S).mpr ⟨d, by simpa [dirListF2] using hd, h5, h4⟩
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 12075 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 12338)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 →
      1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 →
      12075 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 12338 →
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
  have hφ_cls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3 := by
    rw [hφ_supp, gridClassifyH2_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 12075 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 12338 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 8, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 3)
    (hlo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 12075 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 12338)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1443 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (12075 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 12338) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hclo, hchi⟩
  have hc3 : ((gridClassifyH2 (gridOfSet S) == 3) && gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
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
private lemma row_all_of_lineCount5 (S : Finset F2) (i : ZMod 5) (hi5 : lineCount S 1 0 i = 5) :
    ∀ y : ZMod 5, pair i y ∈ S := by
  let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S
  have hY5 : Y.card = 5 := by
    rw [lineCount_row] at hi5; unfold rowPop rowOfSet at hi5
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]; exact hi5
  have hY_univ : Y = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ Y) (by rw [hY5]; decide)
  intro y; have hy : y ∈ Y := by rw [hY_univ]; exact Finset.mem_univ y
  exact (Finset.mem_filter.mp hy).2
private lemma exists_missing_of_lineCount4 (S : Finset F2) (i : ZMod 5) (hi4 : lineCount S 1 0 i = 4) :
    ∃ m : ZMod 5, ∀ y : ZMod 5, pair i y ∈ S ↔ y ≠ m := by
  let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S
  have hY4 : Y.card = 4 := by
    rw [lineCount_row] at hi4; unfold rowPop rowOfSet at hi4
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]; exact hi4
  have hcomp : (Finset.univ \ Y).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY4]
    have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
    omega
  rcases Finset.card_eq_one.mp hcomp with ⟨m, hm⟩
  refine ⟨m, fun y => ?_⟩
  have hy_in : y ∈ Finset.univ \ Y ↔ y = m := by rw [hm, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
  constructor
  . intro h heq; exact (hy_in.mpr heq) h
  . intro hne; by_contra hnot; exact hne (hy_in.mp hnot)
private def setBaseH3 : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 \/ (x 0 = 1 /\ x 1 ≠ 4)
private lemma gridOfSet_setBaseH3 : gridOfSet setBaseH3 = baseH3 := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseH3 ↔ a = 0 \/ (a = 1 /\ b ≠ 4) := fun a b => by
    simp [setBaseH3, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet baseH3 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseH3 : setBaseH3.card = 9 := by decide
private lemma disp_H3 (φ : F2 -> ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hDf : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 3)
    (hssq_lo : 1443 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999)
    (hscb_lo : 12075 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 12338)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseH3)) :
    (49 / 625 : ℝ) <= purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  have hBsub : ∀ x ∈ setBaseH3, x 0 = 0 \/ x 0 = 1 := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with h0 | ⟨h1, _⟩; exact Or.inl h0; exact Or.inr h1
  rcases gridOfSet_eq_base_plus_rest Sf setBaseH3 hBsub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseH3, h14f] at hlen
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
    simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseH3] at hgrid
    have hrunABC : ∀ aa bb cLo cLen ws, checkLeafABC aa bb cLo cLen ws = true -> a = aa -> b = bb -> cLo <= c -> c < cLo + cLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bb cLo cLen ws hchk hae hbe hc1 hc2; subst hae hbe
      unfold checkLeafABC at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ cLo cLen ws ws' hsome c hc1 hc2 with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [← hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hrunAB : ∀ aa bLo bLen ws, checkLeafAB aa bLo bLen ws = true -> a = aa -> bLo <= b -> b < bLo + bLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bLo bLen ws hchk hae hb1 hb2; subst hae
      unfold checkLeafAB at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ bLo bLen ws ws' hsome b hb1 hb2 with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [← hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hrunA : ∀ aLo aLen ws, checkLeafA aLo aLen ws = true -> aLo <= a -> a < aLo + aLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aLo aLen ws hchk ha1 ha2
      unfold checkLeafA at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
      rcases runRange_elim _ (a + 1) (24 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      dsimp only at he_ok; rw [← hgrid] at he_ok; exact ⟨we1, we2, he_ok⟩
    have hex : ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      if ha_10 : a = 10 then
        if hb_11 : b = 11 then
          if hc_0 : c < 15 then
            exact hrunABC 10 11 12 3 lw_0 ok_leaf_0 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 11 15 10 lw_1 ok_leaf_1 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_12 : b = 12 then
          if hc_2 : c < 19 then
            exact hrunABC 10 12 13 6 lw_2 ok_leaf_2 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 12 19 6 lw_3 ok_leaf_3 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_4 : b < 14 then
          exact hrunAB 10 13 1 lw_4 ok_leaf_4 (by omega) (by omega) (by omega)
        else
        if hb_5 : b < 15 then
          exact hrunAB 10 14 1 lw_5 ok_leaf_5 (by omega) (by omega) (by omega)
        else
        if hb_6 : b < 19 then
          exact hrunAB 10 15 4 lw_6 ok_leaf_6 (by omega) (by omega) (by omega)
        else
        exact hrunAB 10 19 6 lw_7 ok_leaf_7 (by omega) (by omega) (by omega)
      else
      if ha_11 : a = 11 then
        if hb_12 : b = 12 then
          if hc_8 : c < 19 then
            exact hrunABC 11 12 13 6 lw_8 ok_leaf_8 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 12 19 6 lw_9 ok_leaf_9 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_10 : b < 14 then
          exact hrunAB 11 13 1 lw_10 ok_leaf_10 (by omega) (by omega) (by omega)
        else
        if hb_11 : b < 15 then
          exact hrunAB 11 14 1 lw_11 ok_leaf_11 (by omega) (by omega) (by omega)
        else
        if hb_12 : b < 19 then
          exact hrunAB 11 15 4 lw_12 ok_leaf_12 (by omega) (by omega) (by omega)
        else
        exact hrunAB 11 19 6 lw_13 ok_leaf_13 (by omega) (by omega) (by omega)
      else
      if ha_12 : a = 12 then
        if hb_14 : b < 14 then
          exact hrunAB 12 13 1 lw_14 ok_leaf_14 (by omega) (by omega) (by omega)
        else
        if hb_15 : b < 15 then
          exact hrunAB 12 14 1 lw_15 ok_leaf_15 (by omega) (by omega) (by omega)
        else
        if hb_16 : b < 19 then
          exact hrunAB 12 15 4 lw_16 ok_leaf_16 (by omega) (by omega) (by omega)
        else
        exact hrunAB 12 19 6 lw_17 ok_leaf_17 (by omega) (by omega) (by omega)
      else
      if ha_13 : a = 13 then
        if hb_18 : b < 15 then
          exact hrunAB 13 14 1 lw_18 ok_leaf_18 (by omega) (by omega) (by omega)
        else
        if hb_19 : b < 19 then
          exact hrunAB 13 15 4 lw_19 ok_leaf_19 (by omega) (by omega) (by omega)
        else
        exact hrunAB 13 19 6 lw_20 ok_leaf_20 (by omega) (by omega) (by omega)
      else
      if ha_14 : a = 14 then
        if hb_21 : b < 19 then
          exact hrunAB 14 15 4 lw_21 ok_leaf_21 (by omega) (by omega) (by omega)
        else
        exact hrunAB 14 19 6 lw_22 ok_leaf_22 (by omega) (by omega) (by omega)
      else
      if ha_23 : a < 17 then
        exact hrunA 15 2 lw_23 ok_leaf_23 (by omega) (by omega)
      else
      exact hrunA 17 8 lw_24 ok_leaf_24 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGridLeaf φ hφ h14f hDf hN2f hclsf hssq_lo hssq_hi hscb_lo hscb_hi w1 w2 hst
  . omega
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hnopar5 hpar4 hSsqLo hScbLo hScbHi
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases hpar4 with ⟨a, b, r0, r1, hab, hr10, hc0_raw, hc1_raw⟩
  have hcls : gridClassifyH2 (gridOfSet S0) = 3 := by
    have hno2f : gridAny2Fives (gridOfSet S0) = false := by
      have hle1 : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card <= 1 := by
        intro d hd; by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨ra, hra⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
            0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).erase ra).card) with ⟨rb, hrb⟩
        rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
        have hle4 := hnopar5 d.1 d.2 ra rb (dirListF2_ne_zero d hd) hrba
          (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
        have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rb).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
        omega
      exact gridAny2Fives_false_of_le1 S0 hle1
    rcases normalize_dir a b hab with ⟨sc, hsc, hd0⟩
    have hlc0 : lineCount S0 (sc * a) (sc * b) (sc * r0) = 5 := by
      rw [lineCount_scale S0 sc a b r0 hsc]; simpa only [S0, lineCount_filter_eq] using hc0_raw
    have hlc1 : lineCount S0 (sc * a) (sc * b) (sc * r1) = 4 := by
      rw [lineCount_scale S0 sc a b r1 hsc]; simpa only [S0, lineCount_filter_eq] using hc1_raw
    have huniq_n5 : gridN5 (gridOfSet S0) = 1 := by
      rw [gridN5_ofSet]
      have heq_sing : ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter
          (fun d => (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card = 1) =
          {(sc * a, sc * b)} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        . rintro ⟨hd_mem, hc5⟩
          by_contra hne
          have hdet_ne : (sc * a) * d.2 - (sc * b) * d.1 ≠ 0 :=
            dirListF2_det_ne_zero _ hd0 d (by simpa [dirListF2] using hd_mem) (Ne.symm hne)
          rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨rd, hrd⟩
          have hle4 := hnoint5 (sc * a) (sc * b) (sc * r0) d.1 d.2 rd hdet_ne
            (by simpa only [S0, lineCount_filter_eq] using hlc0)
          have hd5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rd).card = 5 := by
            simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrd).2
          omega
        . rintro rfl
          refine ⟨by simpa [dirListF2] using hd0, ?_⟩
          dsimp only
          have hle1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card <= 1 := by
            by_contra hgt
            rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card) with ⟨ra, hra⟩
            rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
                0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).erase ra).card) with ⟨rb, hrb⟩
            rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
            have hle4 := hnopar5 (sc * a) (sc * b) ra rb (dirListF2_ne_zero _ hd0) hrba
              (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
            have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = rb).card = 5 := by
              simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
            omega
          have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card :=
            Finset.card_pos.mpr ⟨sc * r0, by simp [hlc0]⟩
          omega
      rw [heq_sing, Finset.card_singleton]
    have hpar4_true : gridHasPar4 (gridOfSet S0) = true := by
      have hc5_1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card = 1 := by
        have hle1 : (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card <= 1 := by
          by_contra hgt
          rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card) with ⟨ra, hra⟩
          rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
              0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).erase ra).card) with ⟨rb, hrb⟩
          rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
          have hle4 := hnopar5 (sc * a) (sc * b) ra rb (dirListF2_ne_zero _ hd0) hrba
            (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
          have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = rb).card = 5 := by
            simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
          omega
        have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card :=
          Finset.card_pos.mpr ⟨sc * r0, by simp [hlc0]⟩
        omega
      have hc4_ge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 4).card :=
        Finset.card_pos.mpr ⟨sc * r1, by simp [hlc1]⟩
      exact gridHasPar4_of_exists S0 (sc * a, sc * b) hd0 hc5_1 hc4_ge1
    unfold gridClassifyH2; rw [hno2f, huniq_n5, hpar4_true]; decide
  have hssq_lo : 1443 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 99999 := gridSumSq_le_99999 (gridOfSet S0)
  have hscb_lo : 12075 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 12338 := by rw [gridSumCube_ofSet]; exact hScbHi
  rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
  let s := (r1 - r0)⁻¹
  have hs : s ≠ 0 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hr10)
  have hdet1 : (s * a) * ld - (s * b) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * a) * ld - (s * b) * lc = s * (a * ld - b * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_14_h2 ψ hψ (s * a) (s * b) lc ld (-s * r0) 0 hdet1 h14 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r0)) = lineCount S0 a b r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 a b lc ld r0 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 5 := by
    have := hrow_map r0; rw [sub_self, mul_zero] at this; rw [this]
    simpa only [S0, lineCount_filter_eq] using hc0_raw
  have h1_c1 : lineCount S1 1 0 1 = 4 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map r1; rw [inv_mul_cancel₀ (sub_ne_zero.mpr hr10)] at this; rw [this]
    simpa only [S0, lineCount_filter_eq] using hc1_raw
  have hrow0_all : ∀ y : ZMod 5, pair 0 y ∈ S1 := row_all_of_lineCount5 S1 0 h1_c0
  rcases exists_missing_of_lineCount4 S1 1 h1_c1 with ⟨m1, hm1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
  refine purity_of_affImage_14_h2 ψ1 hψ1 1 0 0 1 0 (4 - m1) hdet2 h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 ?_
  intro ψ2 hψ2 hS2_eq h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hmatch2 : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) -> (x ∈ S2 ↔ x ∈ setBaseH3) := by
    intro x hx01; dsimp only [S2]; rw [hS2_eq]
    have haff : x ∈ affImage 1 0 0 1 0 (4 - m1) S1 ↔ pair (x 0) (x 1 - (4 - m1)) ∈ S1 := by
      simp only [affImage, Finset.mem_image]
      constructor
      . rintro ⟨y, hy, heq⟩
        have h0 : y 0 = x 0 := by have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
        have h1 : y 1 = x 1 - (4 - m1) := by have := congrFun heq 1; change 0 * y 0 + 1 * y 1 + (4 - m1) = x 1 at this; linear_combination this
        rwa [← h1, ← h0, pair_eta]
      . intro hm; refine ⟨pair (x 0) (x 1 - (4 - m1)), hm, ?_⟩
        funext i; fin_cases i
        . change 1 * x 0 + 0 * _ + 0 = x 0; ring
        . change 0 * x 0 + 1 * (x 1 - (4 - m1)) + (4 - m1) = x 1; ring
    rw [haff]; simp only [setBaseH3, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx01 with h0 | h1
    . rw [h0]; simp [hrow0_all]
    . rw [h1, hm1]; simp only [show (1 : ZMod 5) ≠ 0 by decide, false_or, true_and]
      constructor <;> intro h heq <;> apply h <;> linear_combination heq
  exact disp_H3 ψ2 hψ2 h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 hmatch2
end Support14H2B3S4T2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 :=
  Support14H2B3S4T2Proof.solution_aux
