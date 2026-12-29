import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
namespace Support14H2B2S1T2Proof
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
private def cP0 : List Nat := [0,1,2,3,4,5,8,9,10,12,13,15,16,20]
private def cSh0 : LNN := [[11,0,1,1,0,2,5,6,7,9,10,7,11,2],[0,11,0,1,1,6,4,5,11,8,9,8,7,3],[1,0,11,0,1,5,3,4,10,7,8,9,8,4],[1,1,0,11,0,4,2,3,9,11,7,10,9,5],[0,1,1,0,11,3,6,2,8,10,11,11,10,6],[2,6,5,4,3,11,1,0,2,4,5,7,8,7],[5,4,3,2,6,1,11,0,4,6,2,9,10,10],[6,5,4,3,2,0,0,11,3,5,6,8,9,11],[7,11,10,9,8,2,4,3,11,1,1,2,3,7],[9,8,7,11,10,4,6,5,1,11,0,5,6,10],[10,9,8,7,11,5,2,6,1,0,11,4,5,9],[7,8,9,10,11,7,9,8,2,5,4,11,0,2],[11,7,8,9,10,8,10,9,3,6,5,0,11,6],[2,3,4,5,6,7,10,11,7,10,9,2,6,11]]
private def cU0 : LU1 := [[(2,5,6,20000),(2,5,6,20000),(2,5,6,20000),(2,5,6,20000),(1,8,12,20000),(1,8,12,20000),(3,9,12,20000),(3,9,12,20000),(1,8,12,20000),(3,9,12,20000),(1,8,12,20000),(3,9,12,20000)],[(4,5,6,20000),(4,5,6,20000),(3,7,13,20000),(4,5,13,20000),(8,12,13,20000),(7,8,13,20000),(8,12,13,20000),(7,8,13,20000),(4,5,13,20000),(3,7,13,20000),(5,6,9,20000),(5,6,9,20000),(3,7,13,20000),(3,7,13,20000),(4,5,6,20000),(4,5,6,20000),(4,5,13,20000),(5,6,9,20000),(5,12,13,20000),(5,9,12,20000),(5,12,13,20000),(5,9,12,20000),(5,6,9,20000),(4,5,13,20000),(8,12,13,20000),(5,12,13,20000),(5,12,13,20000),(8,12,13,20000),(5,9,12,20000),(4,8,11,20000),(4,8,11,20000),(5,9,12,20000),(7,8,13,20000),(4,8,11,20000),(4,8,11,20000),(7,8,13,20000)],[(4,5,6,20000),(4,5,6,20000),(4,5,6,20000),(4,5,6,20000),(6,8,12,20000),(6,8,12,20000),(7,10,11,20000),(6,8,13,20000),(6,8,13,20000),(7,10,11,20000),(7,10,11,20000),(4,8,12,20000),(4,8,12,20000),(7,10,11,20000),(6,8,12,20000),(6,8,13,20000),(4,8,12,20000),(4,8,12,20000),(6,8,13,20000),(6,8,12,20000)],[(7,8,12,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000),(7,8,12,20000),(7,8,12,20000),(7,9,13,20000),(7,9,13,20000)],[(5,7,8,20000),(7,8,11,20000),(7,11,13,20000),(7,11,13,20000),(7,8,11,20000),(5,7,8,20000),(5,7,8,20000),(5,8,12,20000),(5,8,12,20000),(5,7,8,20000),(7,8,11,20000),(5,8,12,20000),(7,8,11,20000),(5,8,12,20000),(7,11,13,20000),(4,10,11,20000),(4,10,11,20000),(7,11,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(64346,[3046,1840,2974,2551,1728,2317,2341,2238,2951,2702,2645,2430,2796,2245,2961,2002,2179,2670,2564,2597,2054,2732,2066,2609,2732,2376]),(68691,[3289,2414,2055,2760,2310,2639,2744,2369,3064,1215,2305,3771,4523,2938,2609,4315,3601,2835,1576,3518,2352,1378,2195,2996,747,2173]),(69806,[3050,2567,2165,1509,4546,2687,609,3276,3459,3884,2249,3284,2459,1604,2820,2356,3263,2188,3807,3196,3183,3100,1980,2418,2036,2111]),(69489,[3425,2880,2326,1771,4250,2216,371,3684,2935,3446,1884,3612,2232,1796,2748,2769,3329,2503,3674,2632,3003,3331,1638,2539,2191,2304]),(71602,[2810,2142,2299,2680,1898,2468,2860,2679,2729,519,1487,4038,4496,2806,3410,3728,4102,2592,2335,3919,2564,2593,2889,3189,1387,2983]),(73919,[2970,4469,2762,3308,3259,2377,2941,2632,2263,2934,3097,2282,4121,4702,4207,1308,3158,2111,2541,1354,1400,3013,2723,2563,2637,2787]),(67639,[2734,3292,3644,2619,3259,3177,2403,3230,3281,1895,1477,2508,1833,3186,1760,777,2263,3212,949,3966,2770,1353,3420,2774,3279,2578]),(66298,[1200,4095,2826,2894,2548,2841,1800,1581,1679,1590,2943,2253,3426,1071,1780,3053,1488,3595,2617,2626,3022,4556,2808,3460,2367,2179]),(79106,[3391,3603,4158,1741,1228,3215,3886,4123,3228,3254,4166,2201,3261,2212,1461,2775,3190,3663,3866,2557,3712,2643,2310,2637,2629,3996]),(60977,[2764,1949,2477,3240,3312,2229,2676,1854,1006,1653,3552,3129,1853,2813,1866,1738,1936,1646,3812,2579,2827,1450,2653,1032,1331,3600]),(71547,[3631,1543,2915,2914,3968,3552,4239,1906,3346,2626,2037,906,1558,2412,2414,3624,2703,2588,3076,2418,2010,3763,3500,3113,2203,2582]),(76246,[2993,3267,3659,3276,1186,2325,3980,3940,3291,3753,2540,3007,3538,2796,770,2565,2969,2798,4119,2459,3836,2493,2250,2571,2754,3111]),(72187,[1691,2054,1600,3346,2520,3086,3290,3640,2382,2467,4149,3635,1747,2724,2567,2391,3644,2530,3327,3515,1507,2759,2855,3135,4697,929]),(74467,[3574,3992,2651,3067,3104,3470,2890,2230,1527,3693,3035,2364,4216,4051,3993,1634,2875,1398,2650,1320,2561,2823,2724,3613,3049,1963])]
private def n0_1 : LNR := [(67347,[2625,2668,2977,2965,2013,2499,2312,1788,2964,2497,2337,2682,2759,2860,2746,2427,2520,2916,3265,2808,2719,2311,2184,2089,3386,2030]),(69048,[3051,2030,2216,1839,2054,2666,3502,2308,2573,1713,1793,4031,5106,1650,3054,3921,3726,1985,1902,3443,2990,1908,3240,2663,1762,1922]),(69229,[2782,2762,1953,2240,4419,2815,620,3812,3808,3943,2709,3640,2495,2127,2555,2459,3093,1644,3639,2796,2561,2907,2291,1458,1947,1754]),(73736,[3532,2655,2406,2653,4241,2367,712,3686,3512,3052,2586,2943,1672,2461,3133,2571,3283,1444,3771,4114,4405,3406,1850,2922,2078,2281]),(60254,[734,4387,1927,2140,1407,3421,1357,1832,2089,1891,2445,1944,2390,2362,1164,2611,1969,2835,2444,2433,2451,4954,2796,2898,1249,2124]),(70641,[2044,1266,1793,2607,3064,2398,1922,3786,1508,3322,2380,1104,3733,3592,3254,3683,1580,3828,2405,3087,3431,2701,3139,1955,3670,3389]),(69187,[2278,1875,4419,2167,3656,2701,1945,3211,3403,1416,1893,3370,2184,4197,1439,793,2241,3201,1346,2388,3191,2400,4158,3773,3067,2475]),(70034,[2159,2026,1475,3647,2657,1479,3492,3592,2477,2158,5022,3042,2322,2345,1811,2824,3066,2258,2542,3366,1252,3301,2634,3501,4367,1219]),(70324,[1309,2831,2129,3379,3181,4116,3341,2271,3756,2226,3145,2672,1832,1185,4242,2601,2902,3193,1721,1409,4095,2150,1966,2041,2812,3819]),(60363,[3095,2150,2017,3275,3013,1493,3099,2202,549,2131,2301,3551,2002,1790,2036,1708,1764,2408,4000,2566,1905,1288,2204,2261,1449,4106]),(65651,[1629,2828,1976,3445,2424,2819,2420,3106,3754,1319,2924,1948,1772,1569,3720,2720,3240,1746,2020,422,3528,1873,2685,2541,3555,3668]),(74472,[3018,3031,3538,1525,716,2515,3854,3862,3674,4146,3933,1982,3378,2539,1731,1700,3324,3483,3660,2198,3406,2430,2614,2565,1911,3739]),(68241,[1436,3586,3837,1672,1999,1335,3347,2492,3023,3997,2339,2881,1048,3048,4187,4028,1471,1616,2149,3382,2061,2089,3089,3466,2201,2462])]
private def n0_2 : LNR := [(65971,[3391,2107,3342,2147,1991,2127,2218,2312,2747,2309,3059,2251,2384,2328,2891,2617,2480,2557,2465,2571,2565,2738,2374,2367,3250,2383]),(71720,[2501,2144,2739,1575,2285,3023,3051,2514,2915,560,2200,3915,4469,2764,3300,3981,3914,2351,2336,3635,2679,2099,3491,2635,1851,2793]),(73694,[3192,3243,2068,2367,3863,2371,609,3101,4185,4044,2456,3453,2297,1764,3613,2356,3255,2381,4143,3812,2568,3352,2409,2044,2058,2690]),(62787,[2010,2349,3436,2396,3117,3140,3027,2893,3414,2384,581,2233,2584,2573,1768,203,1974,2764,1349,3910,2793,1471,2924,2388,3081,2025]),(67045,[784,3232,4235,2501,2886,1116,2806,2725,2926,3705,2362,2681,2171,3198,3450,4058,1570,2012,2560,2427,1585,1650,2709,3404,2000,2292]),(70822,[1952,1095,1180,3036,2108,1599,1932,2973,1901,3529,1644,1891,3015,4313,3100,3201,2599,4017,2820,3150,4173,2783,2741,2788,3852,3430]),(69434,[3658,2044,2704,3354,3743,3391,3894,1597,3551,1877,1449,583,1813,2770,2264,3683,3143,3686,3597,1937,719,3481,3243,2819,1730,2704]),(78698,[3471,3409,4079,2817,1754,3072,3783,3849,2900,3792,3230,3196,3401,2369,913,3078,2363,3517,3406,2287,4100,2511,2007,3284,2642,3468]),(66472,[1747,2753,1903,3858,2776,2817,2573,2499,3542,2341,2860,2885,2116,1176,3155,2893,3181,2408,1206,364,3663,2042,2316,2616,3231,3551]),(61259,[2613,2013,2150,2952,2619,2666,2465,1501,1194,2086,3278,3077,1850,2968,1958,1869,1847,1245,4230,2908,2517,1325,2676,1701,1590,3961]),(65916,[1958,2978,1688,3820,2447,3477,2495,2999,3942,2686,3016,2626,1677,1874,3220,3095,3101,2353,1143,573,3344,1747,2034,1262,2991,3370]),(71087,[2786,1432,847,2548,2574,2377,1962,3573,1997,3613,2329,1927,3188,3949,2977,3699,1359,4007,2331,2977,3201,3059,3089,2017,3453,3816])]
private def n0_3 : LNR := [(65435,[2632,1849,3233,2639,2146,2485,2066,1709,2800,2872,2906,2446,2973,2320,2604,2459,2554,2451,2471,2943,2403,2482,1957,2622,3100,2313]),(73096,[3809,2644,2154,2924,1866,2600,2663,2465,3032,824,2524,3728,4330,3183,2963,4648,3675,3183,2212,3769,3114,2259,3099,2108,1569,1751]),(68492,[2150,992,906,2573,2067,2573,2463,3729,1490,4510,1770,1418,3003,2836,3707,3254,1920,4055,2508,3268,3105,2820,2981,2002,2964,3428]),(72809,[3150,3940,2573,2985,3473,2112,3272,2178,2052,3099,2998,2332,3943,4292,4219,958,3207,2442,2051,1952,1842,3572,1885,2844,2578,2860]),(66184,[1670,3814,3319,2061,2042,1513,3405,2283,3085,3875,2386,2879,788,4001,3075,4522,1530,1502,1966,2861,2613,1869,2347,3250,1781,1747]),(60571,[3155,2120,2021,2423,3252,2061,3417,1023,376,2315,3137,4081,2070,1843,1889,1789,1692,2757,3455,2113,2844,1209,2464,2772,751,3542]),(71703,[2241,2353,1849,2957,3218,2098,3964,3946,2033,1906,4079,3461,2246,2207,2305,2904,2604,2455,2950,3159,1408,3200,2424,3426,4769,1541]),(75577,[2937,2950,4056,2456,1129,2296,3352,4024,3382,3791,3447,2810,3559,2405,1116,2081,3389,3336,3798,1707,3042,2607,2996,3070,2246,3595]),(68890,[3113,1756,2690,3505,3920,3570,3498,2047,3207,2550,1557,433,1774,2730,1934,3525,3531,2923,3479,2420,1369,3102,2842,2771,2174,2470]),(66518,[3034,2170,3690,2962,3038,2588,3038,1974,781,1824,3850,3234,1119,2433,3159,1823,2017,2342,3680,3048,2917,2148,3154,782,1571,4142]),(68817,[3047,3057,3818,3156,3561,2506,2025,3293,3091,1790,1434,2800,2059,2801,1795,826,2174,3459,861,3805,2749,1493,4076,2907,3470,2764])]
private def n0_4 : LNR := [(67004,[2659,2227,3093,2706,2374,1500,3009,1981,2431,2722,2873,2194,2558,2430,2873,2103,3174,2861,2600,2791,2830,3096,2581,2227,2736,2375]),(65912,[903,3537,4482,2000,2519,1214,2769,2897,2117,3465,2058,2621,1398,3529,3781,4920,1381,1506,2707,2634,2238,1361,2642,3033,2380,1820]),(59717,[618,4237,1819,1402,1738,3410,2035,1943,1876,2187,2303,1181,3117,1287,1463,2202,2203,1767,2208,3390,2842,3952,2507,3230,2210,2590]),(75060,[4397,4427,3111,3290,3393,3345,2999,2529,692,3712,2935,2615,3875,4066,3047,2411,3152,1012,1252,1745,2339,3549,2132,2755,3262,3018]),(64347,[1586,2319,1600,4184,2315,2894,3035,2855,4324,2127,2992,2380,2472,523,3637,2746,2646,1832,1320,247,3677,1627,2496,1671,3086,3756]),(69220,[3584,1546,2943,2416,4168,3229,3554,1234,4265,2199,1949,1871,1954,3133,1280,3638,1953,2015,3243,1589,1560,4260,3492,2695,2435,3015]),(70156,[2007,1681,1475,2073,2856,3101,3758,3588,2474,2382,3945,4550,1937,2566,2473,2272,2642,2623,2824,2734,1245,3428,2502,2868,4926,1226]),(73780,[1813,2143,1351,2547,3023,2884,3912,3209,2587,2698,4986,4298,1794,3025,2412,2226,3014,2907,2816,3233,1752,2703,2597,4223,4145,1482]),(68971,[2535,2131,2810,2555,4183,3823,3407,1013,3787,2581,1402,1069,1883,2925,1903,3335,3665,3600,3635,2056,769,2572,1879,3221,2749,3483]),(62261,[1021,3842,2112,2908,1765,3391,1426,2358,2180,2126,3250,1994,2741,2088,1899,2072,1513,3658,1914,2638,2234,4656,2612,2945,769,2149])]
private def n0_5 : LNR := [(66119,[3416,2597,2762,2051,2278,3014,1891,2772,2412,2708,3015,2731,2598,2000,2707,2538,2160,2612,2254,2192,2022,2217,2482,3014,3014,2662]),(74027,[2772,2899,2390,2516,4336,2676,505,3127,3724,3319,2200,3931,1939,1921,3370,2341,3415,2848,4311,3674,3511,3214,1624,2789,2210,2465]),(68804,[2972,1572,1884,1697,1829,3003,3477,2619,3260,1757,1558,4196,4747,2159,3099,3321,3536,1444,2195,3524,2301,2718,3289,2646,1628,2373]),(73321,[3204,3927,3167,3056,3392,2462,2913,2293,1640,3146,2088,2707,4161,3911,3293,1611,3666,1090,1720,2381,2058,3931,1554,2416,3746,3788]),(67668,[2005,1290,1069,1636,2896,1892,1588,2992,1943,3229,2831,1115,3468,4058,2551,3474,2577,4388,2702,2605,3129,2091,3446,2092,3316,3285]),(69511,[3034,3055,3032,2742,2911,2550,2929,2289,4051,2200,2095,2514,2006,3188,2478,442,1897,3668,1234,4228,3182,1661,4170,2880,2814,2261]),(77554,[3660,3607,3722,3426,1339,2620,3914,4670,3116,3314,3264,2256,3304,2227,1528,2564,2480,3245,3945,2198,3896,2451,2935,2349,2231,3293]),(67161,[1587,2326,1846,3810,2670,2827,3016,2265,3585,2173,3192,2797,1722,1685,3669,2827,3052,1915,1324,553,4729,2234,2108,2900,3219,3130]),(74457,[3286,2734,3959,1938,1789,2547,3560,3587,3354,3689,4073,1682,2973,2728,705,2582,3490,2213,3249,2593,4533,2511,2005,3136,2031,3510])]
private def n0_6 : LNR := [(65526,[2981,2209,3045,2579,1703,3007,2088,1993,2729,2730,3052,2399,2313,2790,2848,2569,2365,2805,2531,2596,2526,2493,1816,2358,2876,2125]),(69528,[3056,1802,2507,3284,1294,3188,2205,3382,3075,1067,2185,2947,4174,2534,3436,3750,4100,2200,2250,3794,1849,2216,3612,2343,681,2597]),(66372,[2516,1531,450,2111,2864,1758,1961,3176,2277,3982,2108,2087,3315,3775,2200,3632,1372,4210,1837,2677,2966,2774,2624,1530,2943,3696]),(63402,[1568,4476,1786,2081,1388,2755,2126,2266,1650,1846,2590,1953,2470,1880,2030,2480,2122,2687,2513,2847,3093,4555,3140,3294,1716,2090]),(74091,[3537,4022,2790,3593,3339,2621,3010,2483,1874,3057,2572,2508,4109,4399,3749,1415,2976,1577,2247,1831,2477,3626,1992,2570,2998,2719]),(62560,[2853,1913,2513,2802,3302,2481,2959,1713,0,2045,3142,3369,1657,2291,2102,1802,2411,2370,3623,2667,2820,1441,2637,2222,1682,3743]),(72296,[3977,2084,2684,2938,3808,4001,3996,1162,3399,2456,1666,1492,1805,2773,1620,4011,2780,2794,3524,1957,2092,3609,3255,3133,2525,2755]),(70738,[3751,1928,2815,2785,3620,3237,3990,1456,3822,2386,1696,1091,1952,2442,2197,3174,2651,3348,3873,1907,1081,3724,3412,2892,2532,2976])]
private def n0_7 : LNR := [(66212,[3013,2683,2418,1933,2416,2648,2295,2844,2983,2143,2700,2176,2543,2593,3231,2247,1936,2606,2681,2731,1999,2609,1879,2902,2826,3177]),(72456,[1389,3296,4392,1456,2993,2116,3965,2493,2692,2975,3462,2845,777,3599,4769,4118,2015,2376,2639,3516,3079,2706,2976,1726,2213,1873]),(66208,[2287,3040,3590,3195,3004,2750,2243,3455,3084,2698,737,3070,2523,2709,1700,547,1524,3415,1296,3123,2048,1477,4404,2270,3591,2428]),(62942,[896,4471,1735,2455,1608,3111,1602,905,1991,1868,2896,1762,3109,2027,1263,2550,2175,2584,3340,2905,2867,3608,3211,3292,2677,2034]),(65470,[1680,2459,1886,3741,2169,3444,2931,2400,3853,2679,2950,3062,1797,849,3390,2704,2817,2311,785,571,3708,2673,2308,1821,2713,3769]),(59523,[2802,1684,2236,3022,2954,1958,2787,1455,469,2047,2768,3592,1849,1939,2321,1842,1898,2241,3982,2203,2695,1114,2714,2290,1100,3561]),(70130,[1640,2121,1476,3054,3618,2404,3772,3394,2566,2720,5059,3359,2552,2068,2015,2415,3160,2651,2784,3607,1002,1950,2302,2946,4133,1362])]
private def n0_8 : LNR := [(68088,[2842,2406,2656,2906,1980,3791,2468,3037,2227,3174,2227,3147,2355,2720,2774,2617,2504,2510,2727,2531,2135,2314,2690,2384,2812,2154]),(68332,[3643,3549,1788,1922,3455,1564,634,3092,3485,2856,1607,3122,2329,1462,3001,2641,3030,2228,4683,2274,3118,2768,1808,2741,3520,2012]),(68168,[3259,3246,1731,1268,3575,2212,313,3391,3090,3007,2604,2453,1128,2724,3386,2076,4859,2553,3749,2896,2777,2308,2005,3238,1986,2334]),(75697,[3951,3359,2924,3470,3767,3061,2606,1871,1752,4180,3305,1861,4144,3516,3570,1608,2703,859,1544,2632,3181,3878,2840,3656,2761,2698]),(67403,[850,3393,4400,2462,2944,1007,2893,2332,3391,3927,2086,3063,2233,3081,3701,4327,1144,1328,2300,3201,1746,1512,2496,3249,2151,2186]),(74944,[1739,1862,4853,2405,2181,2696,2891,3933,3470,3248,3144,3232,3658,3622,690,2461,3329,3100,3397,1452,3451,2793,2290,3223,2192,3632])]
private def n0_9 : LNR := [(65783,[2778,1965,3293,2420,1944,3364,1967,2472,2649,2758,3093,2261,2448,2642,2756,2381,2555,2494,2551,2616,2423,2638,2144,2400,2866,1905]),(72990,[2638,2220,2540,2509,1924,3800,3104,2755,2950,1105,1938,3713,4717,2339,3777,3700,3436,2636,2975,3835,2566,1843,3176,2629,1660,2505]),(64815,[3006,3292,3276,1790,2848,2500,2958,2678,2787,1840,1103,2903,1699,3148,1822,958,2840,3236,907,3178,3155,1260,3953,2344,3376,1958]),(62266,[1330,3999,1742,2035,1144,2586,1458,1505,1803,2582,2459,2729,2537,1580,1444,2305,2877,2946,1787,2987,2140,4684,3227,3651,1772,2957]),(68178,[3856,2026,1777,3505,2858,3515,4215,1519,3609,3233,1364,1707,1586,2842,1802,3497,2881,2975,2937,2179,1261,3220,2764,3210,1679,2161])]
private def n0_10 : LNR := [(64886,[3341,2149,3291,2437,1883,2725,2082,2391,2531,2316,2706,2338,2536,2336,2803,2601,2144,2763,2366,2530,2598,2722,1733,2509,2844,2211]),(68063,[1971,892,1379,1878,2237,1567,2385,2926,1906,3708,1996,1837,3233,3559,3239,3099,2369,3720,2541,2762,3518,3200,3285,1784,3657,3415]),(65294,[3053,2701,2881,2493,3098,2914,2801,2673,2923,2607,1399,2828,1961,3216,1531,888,2343,3126,679,3547,3425,1503,4013,2600,2583,1508]),(60783,[3079,2174,2235,3278,2614,2001,2972,1975,502,1982,2920,2937,1632,2525,1878,2198,2112,1392,3892,2675,2934,1088,2962,1583,1791,3452])]
private def n0_11 : LNR := [(67144,[3309,2228,3324,2937,2008,2497,1935,2210,2685,2523,2946,2555,2547,2554,2763,2943,2300,2936,2442,2712,2322,2342,1976,2627,3226,2297]),(70489,[2722,2538,2614,1794,2772,2672,3095,2476,2843,949,2976,3418,4984,2288,3216,4208,3788,2711,2100,3174,2408,1848,3288,1765,1645,2197]),(75402,[3531,4467,2987,2547,3532,3334,2747,2011,1472,3485,3164,2698,4372,4113,3404,2230,3153,1641,1809,1733,2088,3522,2452,2388,3457,3065])]
private def n0_12 : LNR := [(65837,[3260,2385,2860,2426,2312,2227,2311,2816,2623,1912,2892,2528,2442,2749,2339,2901,1946,3089,2282,2583,2550,2759,1563,2771,2886,2425]),(62942,[683,4227,1939,2502,2049,2175,2093,2744,1880,1611,2463,1984,2718,2036,1293,2515,2527,2732,2711,2705,2562,4980,3374,2616,1756,2067])]
private def n0_13 : LNR := [(64447,[3004,2013,3145,2283,2055,2518,2416,2950,2033,2375,2287,2369,2306,2351,2881,2542,2900,2642,2342,2421,2403,2938,1824,2403,3031,2015])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2630 179839400 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2630 179839400 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2630 179839400 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,5,7,9,10,11,13,15,16,20]
private def cSh1 : LNN := [[11,0,1,1,0,2,4,6,7,8,10,7,11,2],[0,11,0,1,1,6,3,5,11,7,9,8,7,3],[1,0,11,0,1,5,2,4,10,11,8,9,8,4],[1,1,0,11,0,4,6,3,9,10,7,10,9,5],[0,1,1,0,11,3,5,2,8,9,11,11,10,6],[2,6,5,4,3,11,1,0,2,3,5,7,8,7],[4,3,2,6,5,1,11,1,5,6,3,10,11,9],[6,5,4,3,2,0,1,11,3,4,6,8,9,11],[7,11,10,9,8,2,5,3,11,0,1,2,3,7],[8,7,11,10,9,3,6,4,0,11,1,6,2,11],[10,9,8,7,11,5,3,6,1,1,11,4,5,9],[7,8,9,10,11,7,10,8,2,6,4,11,0,2],[11,7,8,9,10,8,11,9,3,2,5,0,11,6],[2,3,4,5,6,7,9,11,7,11,9,2,6,11]]
private def cU1 : LU1 := [[(1,5,7,20000),(1,5,7,20000),(2,6,13,20000),(2,6,13,20000),(2,6,13,20000),(6,10,11,20000),(6,10,11,20000),(2,6,13,20000),(1,5,7,20000),(1,5,7,20000),(7,9,11,20000),(7,9,11,20000),(3,10,11,20000),(3,10,11,20000),(7,9,11,20000),(7,9,11,20000),(6,10,11,20000),(3,10,11,20000),(3,10,11,20000),(6,10,11,20000)],[(2,5,7,20000),(2,5,7,20000),(2,5,7,20000),(2,5,7,20000)],[(3,5,7,20000),(3,5,7,20000),(5,6,8,20000),(6,8,11,20000),(6,8,11,20000),(5,6,8,20000),(3,5,7,20000),(3,5,7,20000),(3,5,13,20000),(7,10,11,20000),(10,11,13,20000),(7,9,13,20000),(7,9,13,20000),(10,11,13,20000),(7,10,11,20000),(3,5,13,20000),(5,6,8,20000),(3,5,13,20000),(5,10,12,20000),(5,10,12,20000),(5,6,8,20000),(3,5,13,20000),(7,10,11,20000),(5,10,12,20000),(4,8,12,20000),(4,8,12,20000),(5,10,12,20000),(7,10,11,20000),(10,11,13,20000),(10,11,13,20000),(6,8,11,20000),(4,8,12,20000),(4,8,12,20000),(6,8,11,20000),(7,9,13,20000),(7,9,13,20000)],[(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(5,10,11,20000),(5,10,11,20000),(5,7,9,20000),(5,10,13,20000),(5,10,13,20000),(6,9,11,20000),(6,9,11,20000),(5,10,11,20000),(5,10,13,20000),(5,10,13,20000),(5,10,11,20000),(6,9,11,20000),(6,9,11,20000)],[(5,8,12,20000),(5,8,12,20000),(6,10,12,20000),(6,10,12,20000),(5,8,12,20000),(5,8,12,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(113419,[4794,3800,4170,4346,3893,5720,5174,4348,5097,4433,4052,4518,3995,3610,4919,4515,3624,3783,4957,4556,4101,4495,4987,3978,3245,4309]),(107631,[3122,5730,4827,2578,2877,3760,6720,4454,3412,2517,5367,2204,6441,4215,3418,4981,2446,5072,2867,4577,4102,5113,3740,5162,3188,4741]),(115517,[5602,5564,6538,3971,2760,4853,4246,1459,3251,2798,2708,5290,4948,6223,5415,4499,6027,3581,4517,4630,6153,4817,4280,3149,5606,2632]),(107021,[4249,3739,6327,3115,2538,4373,3150,1261,3466,3213,1796,4424,3660,5848,5356,3299,5550,2760,4339,4171,6213,6046,4367,4007,4749,5005]),(107957,[1921,4280,5033,2329,3524,4125,6613,3652,4077,3293,5048,3987,7172,4022,2369,4601,1879,4236,2467,4147,3540,5540,4019,5747,4299,6037]),(106437,[5887,3360,2800,2649,4115,3274,1724,5368,3298,1846,6176,4614,6842,3623,6114,3397,4813,3898,4398,4762,3340,2796,5292,2614,3766,5671]),(114420,[3158,3720,7674,5793,3919,3122,3260,6003,5638,4214,5097,3599,3344,6442,4742,3837,3448,4529,5931,3497,4986,1188,3752,4740,3192,5595]),(108641,[3331,2457,2287,5925,3562,3882,5333,5910,337,5334,4907,5000,3759,4900,3848,3183,4011,3900,5129,4813,6875,5288,3275,3622,3830,3943]),(120930,[3498,4008,3071,3888,6508,2138,5760,2586,5474,5640,4302,3750,3207,3506,5295,4776,4565,6425,4775,4154,6033,4212,6430,4380,6589,5960]),(112772,[3801,2090,4388,4740,3600,5352,1604,3804,5546,4846,5181,4155,4588,4729,2165,6309,6345,6469,2640,5615,4599,5242,4135,4262,2861,3706]),(100989,[1529,3842,4766,4990,6728,4504,4118,4319,3884,1957,3538,3587,2702,1313,4445,2357,4970,4466,5103,6063,4191,3860,2717,5275,3755,2010]),(125333,[4118,6169,3000,3706,8012,3277,4440,4072,4921,5703,3262,2485,4327,5498,4565,6484,5020,5104,5640,5119,5229,4746,5976,3550,5354,5556]),(99494,[6196,4228,1871,2378,4617,4593,3935,3988,4764,3625,4437,4126,1706,5818,3381,4698,1520,2818,2989,4293,3959,3547,2581,4172,6137,3117]),(102423,[5524,3412,2040,1959,2846,2157,3256,4236,4231,3493,5478,4930,6200,3075,6243,3648,5177,4161,5615,4229,3205,2383,2562,3714,3418,5231])]
private def n1_1 : LNR := [(110533,[4588,3802,4066,3863,3775,4768,5606,4795,5116,4286,3509,4817,3386,4154,4460,4013,4321,3777,4339,4508,3473,4576,5100,3849,3251,4335]),(108444,[3764,4398,4547,3471,2747,3460,5966,4044,4122,1890,3895,1641,6996,4502,2569,6408,1775,5449,3788,5155,3491,5516,4455,5808,4409,4178]),(116827,[5063,5583,5681,4365,2690,5260,3776,1372,3834,2727,2883,5457,4640,5011,5880,3682,5878,2928,4932,3612,6645,5805,4680,5396,4964,4083]),(108581,[4281,5521,5844,3928,3033,4035,3538,199,4028,3501,2784,5901,4656,5749,5985,3531,4919,2967,3460,3165,6070,5286,4467,3850,3863,4020]),(107219,[3506,3248,1963,6445,3407,3160,4723,5126,643,5059,4129,5339,3858,5676,2839,2299,4017,4406,4417,5191,5725,4821,4208,5134,3403,4477]),(109712,[5928,4425,5397,6328,3891,4121,4616,3416,2125,5861,5370,3108,2856,2350,4768,5613,4910,2903,2640,3967,1688,4292,3600,4747,5131,5661]),(111358,[4263,3638,4326,4901,4400,5724,3565,5992,3877,3959,3686,3734,5850,5236,6188,2178,4073,6432,3808,1490,1990,4780,4212,3784,5962,3310]),(99457,[3407,5376,1961,3516,3738,5775,2804,3215,5202,3694,6090,4076,1456,4988,3729,4310,1308,2836,4164,3513,4524,4159,3844,3456,5262,3054]),(123778,[3832,5050,3086,3716,5610,2256,5202,3563,5520,6652,4172,3402,4023,3749,5899,4816,4084,6524,5040,5248,5756,5156,5709,4239,6336,5138]),(105666,[3354,5279,5541,4582,2867,4103,4244,4987,4668,5676,2994,5404,5866,1864,1617,5039,4106,3630,4631,2776,4867,2679,4384,1576,5599,3333]),(113991,[4532,1924,5017,3323,4686,5473,2216,4779,5343,5284,5403,4896,4385,4282,3461,5876,5624,6203,1131,5219,5686,5230,3291,3883,2723,4121]),(119548,[3243,4306,3607,2953,7047,3094,4744,3291,4116,5565,3456,3536,3136,4184,5193,4612,4062,6554,5100,5056,5654,4712,6171,3741,6059,6356]),(108833,[5339,5056,5535,5887,3882,2740,3991,4477,2877,4419,4910,3565,1709,2949,4534,5331,5525,3581,2833,3744,1566,5124,3047,4590,5627,5995])]
private def n1_2 : LNR := [(108797,[5314,3448,4799,3770,4848,4458,4214,3908,4317,4633,3699,3879,3933,3296,3985,3036,3452,3575,4740,5019,4488,4912,4453,4593,3771,4257]),(105802,[2237,5345,4555,3075,4037,4430,5788,4340,3890,1854,4941,2095,6009,3830,2944,5008,2199,4198,2023,4167,4249,6150,5188,3871,3053,6326]),(112449,[4463,4945,5676,4041,2670,6186,5802,871,3291,2632,2495,5846,3255,5593,5669,4621,5406,3825,4991,2917,5887,4658,3942,4488,4103,4176]),(114010,[3765,3947,4377,3402,6049,5582,4357,5932,3842,6160,3573,4873,6666,5658,6423,2808,3746,4455,3380,1042,1881,6431,2786,4576,5385,2914]),(100640,[4657,2421,2527,1423,2762,2974,3279,4226,3142,3123,5987,4492,6617,2706,6899,3694,5462,2833,4772,4083,3624,2320,4644,2871,3738,5364]),(114586,[3344,5532,5436,5479,3920,4141,3258,4862,4203,5449,3800,2184,4001,6906,4307,3668,3914,4593,6700,3383,4901,1530,4800,6873,2046,5356]),(108575,[1288,4289,4651,5255,5645,4409,4545,5595,4495,1619,3958,5641,3464,1488,6089,4250,4879,4530,4278,6573,3950,3180,2990,5682,4129,1703]),(106194,[3975,5639,2167,3547,3710,4877,1415,3389,5239,3946,6623,5620,2317,5707,3025,4302,1453,2749,5200,5493,3941,3984,3443,4283,6715,3435]),(111008,[4262,1590,3385,5448,3633,6664,1376,3656,5831,4840,5073,3284,4574,3144,2736,6396,6325,6095,3360,3843,5111,5163,3315,4570,2356,4978]),(100538,[4915,5284,4493,4629,3955,2467,4250,4475,4818,4877,2101,6254,4654,2114,1080,3862,3313,5274,4420,1410,4358,1830,4760,2946,4826,3173]),(107157,[4551,1585,4760,3722,4799,4975,2924,3692,5777,4944,5895,4211,3181,4484,2395,5241,5964,7020,2664,3546,4971,4420,2494,3695,2381,2866]),(117611,[3875,3192,7158,5569,4284,3774,4469,6469,6158,4705,4726,2488,4443,7469,4978,4065,3724,2612,4753,3596,5415,1419,4089,4760,3656,5765])]
private def n1_3 : LNR := [(112027,[4623,3336,4745,4099,4304,3998,5147,3979,5009,4563,3904,5829,4106,3903,4251,4131,3210,4174,4220,4750,3452,4458,4969,4724,3866,4277]),(115180,[4352,6342,5616,2890,4694,4008,6350,5027,4058,1421,6316,2765,6402,4537,2335,4597,2675,5667,3933,5158,4404,5928,3327,4494,3373,4511]),(115546,[3436,3528,7162,6517,4166,3161,3488,6166,6060,4626,4602,2523,3924,6329,4709,4542,3333,2867,5844,2897,5433,1306,4196,5655,3390,5686]),(107814,[2948,3106,2058,6110,3547,2859,6126,5525,987,5463,5070,5579,3432,5671,3791,3983,3655,3724,3705,3977,6748,5028,3697,3937,3839,3249]),(110366,[5023,5186,5735,5229,4554,4031,4705,3333,2591,6069,5700,3068,2930,2638,3953,4446,6063,2350,2615,4104,1185,5222,3356,4876,5738,5666]),(107010,[5755,6313,5176,3273,3646,4781,3783,5780,3865,5118,2671,5685,5000,2007,1157,3074,4280,5063,3918,2613,5627,1690,4478,3141,5387,3729]),(93250,[1627,3884,5009,3533,6402,3553,4074,3536,4131,2789,3416,3102,2706,2094,4814,2502,4576,4182,3482,5233,4155,2517,3031,5067,3028,807]),(120109,[3384,4987,2180,3431,5886,3212,5716,2803,5374,5327,4267,3304,3191,4246,5997,4828,4308,7237,5181,4642,5936,3484,5942,2737,6371,6138]),(97566,[2200,2377,4316,4638,5440,4693,5661,3678,4372,2513,3025,2554,3235,3106,3898,1944,5981,4018,5018,5883,3399,2993,2942,4285,4089,1308]),(105054,[5589,5512,4418,4221,4387,5037,3476,5247,3385,5210,742,4736,5860,2228,1682,4423,3759,4538,4453,3944,4468,2519,3403,2542,4562,4713]),(111525,[3081,3844,4548,3853,4960,5805,2758,5201,3421,5701,4451,3926,5889,5635,5995,3443,3572,5467,5069,1499,1943,6148,5157,3538,4630,1991])]
private def n1_4 : LNR := [(110364,[4819,4043,3612,3675,4119,4172,4006,4651,5050,3708,3395,4385,3702,3954,3663,3795,4706,3321,4787,5064,3881,5246,5158,4825,3898,4729]),(115726,[5800,5380,6034,6402,4319,4149,4455,4194,1943,4384,6576,4276,1743,2665,4494,5197,5235,3879,3552,3653,1989,4794,5026,5069,5144,5374]),(117820,[4096,5180,4056,4098,5680,6221,3500,6169,4839,5609,4059,4695,6276,4479,6422,2070,3743,5033,4620,1442,2601,6644,3502,4910,4474,3402]),(104218,[4728,3285,2518,2117,3810,2738,3774,3861,4086,2896,6766,5188,5975,3800,6020,5679,5424,2650,5111,2921,3397,1877,4774,3111,3181,4531]),(110452,[4007,2380,4296,4136,3234,5333,1560,3371,5537,5397,5217,3713,4314,4074,2442,5446,6661,7039,3448,4632,4851,4987,2392,4916,3196,3873]),(100518,[5497,5031,5108,3531,2948,3610,3514,5720,3964,4998,2138,4021,4732,1763,1571,4097,3709,4565,4262,2435,5651,2820,4499,1974,5152,3208]),(105870,[4896,5606,2575,4519,4026,5600,2145,3564,4854,4213,5505,4116,2663,5574,4652,5178,166,2795,3602,5674,4192,3823,3931,4031,5438,2532]),(105254,[5493,4541,2411,4503,3386,6494,2855,3810,4830,3636,4877,3494,2605,5609,4566,4116,1170,3728,2776,5307,4439,2462,4397,4223,6121,3405]),(105136,[1816,3716,4658,4975,6624,4682,4648,4137,4140,2551,3362,3258,3825,2297,5033,4622,5548,3373,3905,5376,4372,2597,4102,5686,4725,1108]),(110333,[4084,3276,2261,6445,4538,3284,5548,5485,802,4685,3990,5649,4450,5861,3677,4088,3980,4053,4726,5719,5423,5480,3275,3252,2921,3381])]
private def n1_5 : LNR := [(107823,[4184,4204,3199,3617,3425,4769,4559,5258,4789,4029,3187,3732,3321,4519,3928,4775,5178,3764,3824,3904,3745,4318,4886,4177,3991,4541]),(107518,[5395,5902,5142,5089,3165,2552,3115,1884,4299,2042,1855,5407,3978,5403,6685,4868,5066,3748,2640,3597,6278,5450,3395,3621,3450,3492]),(102289,[2991,5008,5803,2224,2614,2896,6053,3892,3337,2719,4329,1616,6136,3611,3549,4900,1500,4938,2175,4850,4330,5396,5205,5064,3204,3949]),(107114,[5821,2766,2399,2235,4241,3838,3805,3946,3276,3305,6353,4245,6933,3495,5954,4734,5398,2817,5811,4453,3512,1957,4842,3637,3581,3760]),(109358,[5211,5544,6054,5485,4752,3675,4012,3255,2537,5668,5343,2932,2583,2907,3521,4337,5917,2369,4206,4387,1699,5489,3050,4191,4445,5789]),(105747,[4965,3421,4422,4786,5519,5564,4261,4075,4144,4836,3574,2648,4894,5224,5308,1604,3252,5988,4423,1830,1714,5288,5127,2940,3781,2159]),(120458,[3731,5242,3144,2869,6188,2891,5989,3187,5223,6011,4208,3719,2904,4337,5583,4647,4736,7046,6269,4654,5671,4271,4040,2551,5505,5842]),(111941,[3675,2248,4664,3895,2884,5626,2155,2565,5764,6192,5842,4883,4416,4260,2535,5701,5773,7016,2829,4868,4458,4714,2744,5122,3138,3974]),(122513,[2189,5378,2996,4032,6652,3250,5425,3235,5833,5309,5302,3936,3860,3933,5083,4918,4564,6116,4942,4464,5592,4578,6084,2784,5974,6084])]
private def n1_6 : LNR := [(108369,[4172,4493,4542,3834,3584,4086,4775,4249,5171,4551,4720,4825,3610,4469,3612,3491,4763,4021,3708,4868,3220,4578,4849,3508,3171,3499]),(110155,[6211,3921,6108,5155,3845,3645,3261,612,4552,2531,2912,4910,4701,5320,5235,2446,4747,3230,3469,3709,6217,5406,4697,3893,4846,4576]),(108782,[4383,3758,3590,4401,5271,4142,3790,5847,4671,4349,2906,3899,5371,5624,5328,3481,3821,5957,4384,625,1468,5209,4474,4938,4549,2546]),(112477,[4447,2834,1621,7003,4393,3706,6395,4777,1903,5028,3965,4787,5781,5975,2712,2659,5003,3682,4052,5589,5161,4145,3744,5148,4619,3348]),(113139,[5235,5213,5631,4845,5401,4597,4329,4350,1275,4881,6042,3668,2209,3324,3880,5425,6296,2944,3059,3262,2508,3962,4834,5174,5821,4974]),(102490,[1228,4325,4792,4594,5848,5032,3846,4546,3979,2155,2552,3185,3326,1910,5047,3138,5347,4592,4806,6738,4031,2820,3222,5658,4272,1501]),(102758,[4696,4209,2215,3771,4680,6318,3416,2983,5129,4783,4794,4209,2195,5464,3809,5154,188,2352,4525,4753,3437,3630,3059,4096,5150,3743]),(102951,[4127,5526,4746,3599,2988,3740,3764,4960,4457,5516,1562,4757,5400,2270,1313,4903,4544,3387,5610,3011,4805,2830,3512,2439,6018,3167])]
private def n1_7 : LNR := [(107843,[3407,4024,4437,3960,4298,4591,4417,4479,4771,3596,4014,4960,3209,4288,4181,3344,4138,4091,4482,4965,3211,4707,4708,3435,3125,5005]),(106679,[5979,4399,5685,5484,4066,2418,4570,4119,2816,5422,5580,2820,1820,1975,4171,5334,4925,2653,3712,3599,1747,5661,3349,4296,4940,5139]),(119161,[3946,3793,6432,5374,5412,2922,3953,6221,6158,4538,4164,2792,4755,7317,4353,4528,4211,2899,5943,3638,5086,2202,3897,5603,3622,5402]),(108660,[3248,2318,2412,6593,4017,1938,5093,4618,1778,4540,4491,6974,4976,5920,1938,3201,4200,4320,3963,4762,4404,4167,4674,5118,5222,3775]),(113619,[4322,2830,3434,4808,4072,5877,2494,4569,6496,4648,5934,4015,4300,3798,2036,6079,5836,6547,3150,3577,5656,5377,3708,4644,1838,3574]),(104726,[4946,6549,5315,3409,5254,4246,3325,5320,3090,5896,1919,5503,5353,2724,1796,4667,4001,3722,3916,3910,4702,2606,4057,1331,3660,3509]),(102900,[5095,5566,2197,3323,3781,4995,1791,3678,5496,4083,5825,4398,2069,5623,3565,3379,1037,3126,3333,5258,4603,3772,2926,4449,6290,3242])]
private def n1_8 : LNR := [(110862,[4011,4456,3967,4547,3398,4596,4686,4469,5243,4480,3903,4068,4056,4549,3911,3595,5019,3673,3807,5116,3359,4262,5780,3910,3719,4282]),(106645,[3170,5003,4808,3070,2952,5446,6140,4447,3292,2494,3634,2026,6138,4246,3734,5378,2183,5211,2424,5247,3900,4289,2831,4195,3852,6535]),(112073,[5579,5464,5228,4935,4872,3896,3835,1311,4877,1681,2447,5638,4971,5704,5029,3548,5628,3114,3052,3606,5552,5762,3218,3790,4306,5030]),(98538,[4374,2388,2666,1796,4442,3832,3078,2579,2582,3828,4948,5223,6220,3310,6088,4951,4341,2653,4977,4241,2814,1954,5002,3010,2031,5210]),(114127,[5243,5637,5746,5522,3490,4391,4629,3976,1522,4842,5879,4007,1945,2656,4820,5857,5533,3695,4028,3105,2021,5032,4546,5371,5417,5217]),(117987,[4049,4778,3185,2747,6949,2399,4987,3361,4702,6040,3433,3274,3034,4111,5153,4792,4077,6535,4514,5160,5821,4613,5857,3690,5006,5720])]
private def n1_9 : LNR := [(111472,[3904,4864,3514,3936,3547,4716,4800,5314,5096,4190,3599,5026,3584,3801,4439,4263,4830,3414,4214,4539,3930,4628,4921,4596,3314,4493]),(108276,[5542,4387,5391,4490,3271,3321,4202,1278,4886,2452,2345,5386,4456,5009,5612,4129,5005,2597,3237,2904,6073,6035,2855,4627,4797,3989]),(108281,[3375,2727,2397,6633,3817,3306,5312,5743,0,4174,4638,5015,3890,4984,3763,3801,4030,3786,4577,4377,6407,5826,4070,4047,4118,3468]),(107080,[5978,3358,2696,3018,3295,3059,3557,3374,3491,3269,6073,4521,6074,3156,6202,4860,4980,4236,7053,4968,2945,2783,4083,3042,2747,4262]),(103482,[5147,5735,1969,4188,4823,5861,2204,3228,4442,3717,5067,3864,1983,5530,3434,4337,884,3604,4686,4360,4033,3368,4204,4689,4465,3660])]
private def n1_10 : LNR := [(107115,[3716,4981,3448,3412,3719,4230,4862,4174,4886,4992,3739,4350,3526,4537,3858,3897,4936,3499,3749,4374,3757,4261,4787,4597,2861,3967]),(114003,[3774,3122,7919,4594,3686,3268,3804,5569,5310,5388,4678,2705,3576,6769,5012,3639,3094,3092,6001,3703,5745,1876,3562,5633,2828,5656]),(117202,[4293,4391,3983,4250,4807,5960,4651,5779,4922,5421,3489,4060,6283,5407,6416,2930,4051,5567,5244,1421,1646,6161,3682,4453,5278,2657]),(105875,[4400,6163,5300,4532,3075,4489,3500,5325,4060,5631,2149,5682,5230,1439,2701,4370,3281,4699,4644,3036,5146,2154,4204,2157,4390,4118])]
private def n1_11 : LNR := [(111660,[4877,3538,4371,3774,3282,4152,4233,4921,4593,3421,3428,4694,3578,4032,3962,4513,4394,4287,5046,4892,3439,5122,4896,4615,4630,4970]),(110842,[3168,6553,4511,3568,2913,3671,6511,3773,4822,1826,6045,3227,6701,4354,2510,4295,2776,5275,2886,4761,3824,4456,3482,5312,4310,5312]),(102491,[5291,2522,1672,3743,3769,3555,3519,3272,4097,3635,5870,3653,6459,1638,6242,3945,4488,2682,5811,3167,3911,2447,4399,3994,3219,5491])]
private def n1_12 : LNR := [(112214,[4875,3807,4339,4236,3849,4179,4605,5163,5292,4183,4043,4959,3743,3578,4043,3708,3874,4014,3998,4932,3901,4676,5789,4709,3545,4174]),(108063,[3068,2292,2175,7222,3791,2900,4958,4809,1576,4751,4146,5724,4930,6011,2985,3511,4094,3686,3980,5301,4837,4787,3911,3862,4557,4199])]
private def n1_13 : LNR := [(113892,[4674,4506,3711,3973,3442,4682,4819,4923,5091,4400,3893,4979,3961,4297,4343,4302,4962,3586,3899,4779,3756,4519,5809,4811,3825,3950])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 3072 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 9437184 4213 461483594 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 9437184 4213 461483594 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 9437184 4213 461483594 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,4,5,6,7,8,10,12,13,15,16,20]
private def cSh2 : LNN := [[11,0,1,0,2,3,4,5,7,9,10,7,11,2],[0,11,0,1,6,2,3,4,11,8,9,8,7,3],[1,0,11,1,5,6,2,3,10,7,8,9,8,4],[0,1,1,11,3,4,5,6,8,10,11,11,10,6],[2,6,5,3,11,0,1,1,2,4,5,7,8,7],[3,2,6,4,0,11,0,1,6,3,4,11,7,8],[4,3,2,5,1,0,11,0,5,2,3,10,11,9],[5,4,3,6,1,1,0,11,4,6,2,9,10,10],[7,11,10,8,2,6,5,4,11,1,1,2,3,7],[9,8,7,10,4,3,2,6,1,11,0,5,6,10],[10,9,8,11,5,4,3,2,1,0,11,4,5,9],[7,8,9,11,7,11,10,9,2,5,4,11,0,2],[11,7,8,10,8,7,11,10,3,6,5,0,11,6],[2,3,4,6,7,8,9,10,7,10,9,2,6,11]]
private def cU2 : LU1 := [[(1,9,10,20000),(1,9,10,20000),(2,8,9,20000),(2,8,9,20000),(7,9,11,20000),(7,9,11,20000),(2,8,9,20000),(2,8,9,20000),(2,9,11,20000),(2,9,11,20000),(1,9,10,20000),(1,9,10,20000),(7,9,11,20000),(2,9,11,20000),(2,9,11,20000),(7,9,11,20000)],[(2,4,5,20000),(2,4,5,20000),(3,8,10,20000),(3,8,10,20000),(4,5,8,20000),(5,11,13,20000),(5,8,11,20000),(5,8,11,20000),(5,11,13,20000),(4,5,8,20000),(6,10,13,20000),(6,8,12,20000),(6,8,12,20000),(6,10,13,20000),(2,4,5,20000),(2,4,5,20000),(4,5,8,20000),(4,5,8,20000),(5,11,13,20000),(2,10,11,20000),(3,8,11,20000),(3,8,11,20000),(2,10,11,20000),(5,11,13,20000),(6,10,13,20000),(2,10,11,20000),(2,10,11,20000),(6,10,13,20000),(3,8,10,20000),(3,8,10,20000),(5,8,11,20000),(6,8,12,20000),(3,8,11,20000),(3,8,11,20000),(5,8,11,20000),(6,8,12,20000)],[(7,8,12,20000),(7,8,12,20000),(4,9,13,20000),(5,10,13,20000),(4,9,13,20000),(5,10,13,20000),(4,9,11,20000),(4,10,12,20000),(4,9,11,20000),(4,10,12,20000),(4,9,13,20000),(4,9,11,20000),(8,9,13,20000),(8,9,13,20000),(4,9,11,20000),(4,9,13,20000),(5,10,13,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(5,10,13,20000),(7,8,12,20000),(8,9,13,20000),(3,8,12,20000),(8,9,13,20000),(3,8,12,20000),(7,8,12,20000)],[(5,10,11,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(5,10,11,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(358876,[10227,12790,11887,11669,11641,9605,9986,12911,12512,11465,10553,11426,9135,12926,10402,9354,13700,10705,11657,10649,11429,10879,10085,10997,13225,13041,9078,9632,10502,13738,10536,10534]),(307979,[14963,6551,11278,12350,15119,11959,7884,4726,6589,12541,5457,10220,11216,14954,8418,6199,12826,9464,11892,12406,5664,8671,11843,11645,11289,4128,7738,7192,5127,9210,7589,10871]),(358969,[12132,16831,15135,8283,10016,17205,9986,10820,7754,15744,14871,7800,10319,6538,13482,12774,7230,10127,10031,8526,5861,13530,14106,6711,12052,10038,8830,15581,7631,16116,10366,12543]),(311662,[12647,9876,7244,12893,13066,8126,9778,4550,6823,11272,7451,7734,14709,11806,9318,9089,15324,10166,11319,13790,4891,10635,8366,8951,12383,5025,11374,6521,2671,11745,12139,9980]),(350992,[12021,10195,5343,13205,12963,5446,6610,13865,8827,8333,15723,14270,12450,9489,8715,11251,6222,11745,13219,11111,9806,11234,14348,15647,12960,12269,6549,15444,8786,7267,14196,11483]),(324162,[10730,11647,8924,11674,6710,11433,10131,13438,6855,10195,8004,18336,9698,10445,18020,13826,10070,10376,12823,10172,11818,2509,8742,2935,9738,11634,11108,8982,10189,8247,7758,6995]),(378142,[11142,7889,10142,15382,7933,14223,9748,7470,10827,7795,9169,15870,16039,11658,13866,10108,12950,14998,7132,13102,12261,11733,14615,12915,7152,10636,9575,8129,18601,16427,14473,14182]),(320940,[7538,6841,6891,5982,11232,8281,13083,11484,12461,10902,5610,8041,10750,5009,14465,8555,7680,4450,11651,7217,11781,11126,14659,15805,10097,13616,12513,7746,8983,14740,9236,12515]),(376082,[11055,15661,11493,7936,10984,10650,11409,8033,15776,8665,10259,6023,11666,12392,16374,14500,11589,8908,17970,16824,12710,8790,11641,14095,11526,8010,10862,13246,16483,7040,11798,11714]),(356344,[8135,7118,9508,12951,11712,13764,5137,16928,11272,14593,7756,9239,7182,11757,6483,16070,12352,9039,11164,9427,13898,17062,13455,7984,10399,6351,17369,12238,13181,8846,14273,9701]),(309221,[13465,10868,14423,7201,7416,8515,11298,11325,13606,9683,9382,5818,9259,11507,9280,9005,9472,9921,3299,11687,10163,12237,8993,9449,6735,15382,6038,5561,10390,2909,15697,9237]),(370050,[11309,17847,10978,9452,8930,10975,14592,7411,15339,12371,11176,7551,12190,14139,12873,15049,8605,8234,17720,14368,12296,12227,10057,14332,9874,7059,9902,11266,15408,7807,9652,9061]),(348895,[10053,8864,17075,16386,10708,12720,13508,13116,10195,8358,10100,8824,10638,9878,10359,5276,6402,12705,10399,12068,11562,6673,5561,13890,11513,9070,16473,16133,10401,12072,10583,7332]),(346853,[13062,8276,9272,10744,9786,4597,4576,14156,7789,10213,17327,14682,12677,10602,9457,10601,6255,11840,12593,12854,9432,13020,12758,15627,11518,12406,6904,13157,9656,7373,10808,12835])]
private def n2_1 : LNR := [(337124,[9108,10605,10461,10985,11232,8493,9500,9678,9904,11042,11249,10690,8875,10335,11801,10448,9230,10828,9042,12308,8369,12423,7678,10597,14163,12078,11367,10955,12223,11703,9569,10185]),(331538,[13193,9764,10535,13806,13910,5380,11053,6127,8093,14725,6174,8905,11242,11797,8960,9484,15264,14831,12972,15155,6513,9524,12548,9544,7777,3595,10566,5696,7125,13929,10801,12550]),(374940,[13212,11900,16158,8485,6569,14801,11374,6839,4807,16163,17138,7827,11380,9413,13624,10549,12194,11426,11187,10894,9494,11416,15924,8617,11137,15216,10745,15336,10221,14311,14246,12337]),(335562,[9571,7525,8484,7166,9684,8568,17626,11719,13135,12717,11657,11558,13514,10897,4439,10636,12619,11967,9789,7870,9788,11866,12054,6383,10279,8312,5704,18020,15826,11964,5573,8652]),(361035,[14267,10223,5076,10345,11515,6509,2896,13461,12325,12983,14963,14570,15462,8518,9512,10135,7125,14150,15914,12169,10994,9483,12317,15671,11436,13114,9508,15225,7896,7652,14749,10872]),(332947,[8330,12334,10028,11873,6783,10898,8718,14295,7007,7904,5855,13090,10802,16223,16337,12324,12117,11947,10547,7884,9853,6712,13618,7445,9296,13980,15021,13513,10131,4337,3642,10103]),(355717,[7407,11931,6156,17321,8840,15918,12378,9020,12146,5972,11059,17126,12389,7210,12417,10049,14156,10892,6988,11870,7396,12483,12612,13847,7964,9618,7705,6803,15398,12538,14852,13256]),(346949,[7455,7853,15891,17114,11532,13414,17265,15424,13549,6611,14354,8415,5746,11718,10332,672,7123,13001,14183,12463,12231,7835,7721,11036,9079,8843,11867,11545,9087,11036,12645,9909]),(351609,[12306,9503,12843,5955,14418,12866,12692,13083,11375,6914,13101,8688,10511,8462,11626,17130,17070,14606,10884,6558,10047,12620,4586,15095,11699,10699,11405,8241,5419,9470,10034,11703]),(355627,[10353,8826,11508,13129,10955,12658,4117,15588,9939,15817,8009,10850,7486,10330,8034,15591,10546,8288,7673,13189,18549,18539,12633,8335,8895,5686,17119,11499,10190,9572,11836,9888]),(372789,[14627,9227,13939,9942,16823,14727,11216,9091,13606,10203,15173,11852,11698,7355,11638,15926,14731,16033,10166,6353,16162,11475,6736,14840,13558,13055,12768,7385,7562,9473,3852,11597]),(352862,[9787,16512,10555,7099,12288,10949,14670,8844,8811,8857,12410,6523,13745,11818,12879,14456,8701,5870,19200,13386,12742,10501,10705,10966,10850,7516,10845,8024,18280,8733,11149,5191]),(341468,[10921,12205,9535,14866,7160,6746,12980,14005,8453,10222,8423,14951,12187,13153,19373,12852,9956,11032,9296,6732,11594,4279,8960,5149,8910,10110,15175,12820,9449,6933,8828,14213])]
private def n2_2 : LNR := [(338920,[10756,10931,11688,10874,9572,10795,10893,9882,8780,7902,10398,11961,8208,10969,10962,9184,10117,10598,10488,13883,12164,13330,10710,10956,11711,12109,9560,9910,10005,12208,9245,8171]),(355900,[15210,13694,15172,12799,8486,15302,11489,7034,9302,12850,14114,8182,7992,7658,12970,11381,12709,8473,9631,5121,4674,11969,16234,7895,11233,12834,9382,15771,11204,13760,10133,11242]),(323456,[7877,8654,7914,6746,10652,8417,11652,10589,14520,12154,4664,8930,11942,5642,12542,6731,6697,7454,13416,5139,11448,10139,15253,15049,9502,13764,15255,6709,9531,15767,10244,8463]),(321355,[8963,9106,6072,8683,9667,9694,13476,10738,9085,11427,7434,9472,14482,11584,1587,12159,15081,12034,8824,10270,9603,9301,7657,10277,6915,12369,7415,20189,13251,12567,4776,7197]),(360882,[9466,11623,9070,14660,11142,1307,6242,14445,9657,11368,16672,14990,13159,10512,9113,11715,8776,10532,16027,9898,7673,13438,11899,15132,13210,15646,8441,12222,9124,7912,13325,12486]),(329819,[12049,11619,8424,8095,7519,11072,8240,14351,9676,6877,10031,17540,10438,15620,18041,11064,12290,9034,11730,8882,10694,4011,12318,4103,7339,9450,13919,11865,8851,7432,5242,12003]),(298321,[10987,12434,11766,6577,7750,11883,4766,7090,14816,8650,8080,6220,10397,12293,4974,8675,5822,10884,6748,7959,14548,8503,7249,5473,10643,13778,5073,7974,9326,6385,16206,14392]),(377421,[11112,17621,13450,10730,12362,11387,13216,8583,11733,9750,9427,4915,15416,13074,13971,16139,7729,6926,17959,17129,13093,10375,9434,14076,10042,8251,10952,11947,17351,7990,11530,9751]),(383681,[13664,8281,11257,8945,17929,12938,14405,10454,14729,9722,13748,12255,10161,7669,14582,15817,17897,17199,12281,7443,17822,13780,8925,13205,14427,12741,8280,9342,6880,6527,7429,12947]),(340305,[7826,4924,8857,10405,10292,12279,5644,14437,9105,12981,9284,9467,6672,10642,9872,16602,11252,10035,8663,10623,14695,16432,10096,7999,12100,4120,16892,11696,13160,9363,14986,8904]),(368612,[11927,7916,10378,7510,12678,14682,13905,5484,14576,10941,16958,11861,11409,10299,9099,16002,13614,14746,7364,11414,13332,9006,10624,16240,13996,14893,16106,6175,7323,8709,6611,12834]),(356103,[9351,10547,6553,13239,10157,16784,12615,11047,9853,10264,11971,14769,15396,12962,12905,7500,12915,11512,6785,9763,6596,14928,9886,14589,5270,9280,8341,4880,17366,11818,13830,12431])]
private def n2_3 : LNR := [(343002,[10820,11776,11570,11017,10813,9222,11543,11816,8505,11386,7900,11721,7257,10270,10681,11772,10505,12621,9862,13329,10981,10813,10589,10838,12367,12445,9248,10452,11047,12039,8840,8957]),(321437,[8349,13140,9630,8278,8771,11648,8724,13904,6551,8097,10463,16265,11001,14504,15348,9954,10764,8260,12219,6973,11687,5514,11934,4755,9716,9985,12688,9497,8172,6199,4951,13496]),(373570,[5853,8528,10285,12528,12019,14716,10021,10005,9556,11734,10008,16851,11760,14209,12736,12514,10951,16499,7723,10777,11145,11300,12999,16365,3682,9016,7783,7302,17171,15134,16035,16365]),(325939,[9126,7463,6740,8731,9950,7111,14310,11207,13231,10261,6937,8331,10395,9655,14348,9728,6717,3321,8893,5536,13574,12086,13137,16028,10051,13766,13506,8296,6933,16029,10740,9802]),(336624,[7923,5252,11015,6887,9279,10445,14122,10340,15930,14007,10475,13538,17260,11071,6935,10200,11740,10991,9135,12415,8448,10265,6735,6742,9611,10783,6863,18906,12940,11866,7264,7241]),(360674,[12199,7984,15325,9689,15337,12387,9598,7249,14078,11212,16545,13502,10436,6818,12111,14674,16220,13731,10133,6451,16226,13832,6752,13960,14802,10480,13042,7502,6991,7922,4832,8654]),(315260,[14585,16743,13746,8542,5184,9128,6994,11632,13889,8865,9431,7146,11366,9708,7183,6743,8433,10362,5388,9915,12670,12722,5896,7712,7817,13849,8959,5339,10603,7466,13342,13902]),(344369,[8215,8193,14036,17291,15010,12686,16067,15635,12851,8031,15412,6147,6277,9364,12345,4187,4403,14461,12751,13341,10329,5070,8216,9305,7761,6723,14471,11277,9922,12135,11001,11456]),(353572,[9398,11750,11932,15335,12152,15181,16122,13544,10540,6745,12938,11366,7718,9559,10534,0,9004,14721,15065,11183,11423,10486,7781,11717,10293,8159,14510,12280,10062,10424,13641,8009]),(311310,[12232,12735,13754,10439,2819,10230,6498,8327,16149,9002,8152,7182,8945,11905,7487,11191,7283,12841,8414,7902,14886,7608,8813,8087,9607,11560,5758,8152,9624,6764,15941,11023]),(341106,[7294,9811,8735,7133,10603,7649,17431,8950,15496,9984,10556,13500,12810,10182,4591,9140,14876,9798,8686,10213,10190,12292,9992,6325,11856,9876,6972,18836,13598,11265,8743,13723])]
private def n2_4 : LNR := [(356408,[12407,12647,10583,10452,11335,9893,10818,13755,9491,12218,10109,12469,9366,10509,10310,10986,12153,10214,9891,12570,11346,10719,8728,10808,13639,12948,10655,9403,11992,13667,10264,10063]),(335757,[15311,6549,14569,12856,11584,5153,10311,8104,9475,12295,7872,7699,14111,13677,11004,8236,15513,12912,13161,15820,4273,12631,13528,7754,12253,5200,10673,3988,7036,10852,7898,13459]),(369878,[13998,12135,13518,8498,10063,15957,12426,9024,7336,14442,14646,6685,9222,10275,13586,11632,12741,9822,11182,10897,5310,11522,14497,7776,8886,16260,10878,17029,6978,13922,14905,13830]),(365490,[12215,13007,16039,9995,8086,13964,13660,7948,5187,14212,12805,8871,9557,6714,14071,11991,11180,11853,13025,8996,6573,13206,14018,7428,10120,16848,11349,15228,9202,11310,14887,11945]),(357417,[15385,10815,5419,12689,11150,6134,6812,13783,8471,12174,13994,14824,15732,10483,10382,9579,6519,13788,13178,9146,10139,12418,12383,17369,10820,11382,8370,15762,7982,7463,14857,8015]),(349047,[7354,8152,8252,14036,8861,14137,8208,6526,10505,8901,13860,15292,13956,9525,15328,11600,14004,10928,4927,12624,10327,10806,9535,12617,5447,9144,8206,7434,15978,16044,15117,11416]),(328023,[6074,7367,5936,5366,9136,9554,12463,6014,14806,12419,11403,10513,8529,11359,12041,7819,7590,4896,10980,10205,12328,11025,14438,15979,12868,14528,15457,6855,6441,14354,8996,10284]),(374063,[9503,16796,11499,8787,12853,11088,10167,7746,13426,7652,10280,6375,13553,15456,13945,14508,9532,7948,17041,16531,11505,9826,10276,13658,12290,9236,12008,12648,16769,9727,10975,10459]),(369210,[13446,8361,10444,11146,15678,16999,13063,11009,12812,7954,12472,8690,13928,9226,10762,16290,15387,16470,10563,6159,14981,10674,9100,12925,13743,13476,11669,7756,6129,7958,7233,12707]),(367851,[9741,18092,13787,10602,11423,11127,10733,7166,12468,12239,10371,7306,12497,12388,13986,15315,9337,6364,14826,13429,13492,8848,10157,16367,11155,6684,10048,12978,17614,8649,8765,9897])]
private def n2_5 : LNR := [(341426,[8006,10603,8971,10896,12422,10778,10582,11835,11934,9586,12492,10029,11040,12461,10865,10036,10601,11211,8428,8956,9176,10743,13200,9961,13461,11152,11924,9502,10668,11144,10893,7870]),(315150,[10844,6632,12671,12553,12209,11511,11379,5631,6428,15291,8747,9217,13290,12522,8334,8125,12317,7062,11089,15837,6397,10181,12147,8786,14084,5758,8552,5197,4351,6278,8223,13507]),(373744,[12191,16579,16757,12708,8181,13031,12174,6241,8304,15941,14619,9844,9071,9549,11386,11305,10990,10990,11985,6318,5457,14441,16137,7811,10439,16520,12481,14794,10399,12704,10501,13896]),(324006,[10932,7876,7122,8884,9609,8797,16495,12208,13355,11531,9780,9490,12634,5670,8877,12349,12487,13489,7860,9704,6713,10709,5031,7947,9755,9120,5211,17287,15125,13757,5453,8749]),(329476,[8870,13279,10964,6862,6607,9914,7763,12732,9330,7942,7793,16644,6672,14691,16580,11972,14748,9704,11151,9950,8296,3782,10810,8614,7850,12340,13829,13189,10570,7102,6513,12413]),(358545,[9448,12605,8397,14446,7535,20333,10513,12073,10940,9675,10159,17076,13500,10471,11573,5362,12524,10912,8731,9363,9073,14585,7922,16808,7217,8937,7008,7161,14435,13609,14083,12071]),(357138,[11358,8260,13477,19352,12477,11386,16376,15326,11453,7906,12370,6687,9986,10363,11842,3933,7364,11671,12387,11432,15612,5733,7544,9706,9061,9206,15201,13927,8398,11898,12765,12681]),(366823,[7386,17192,12667,8186,16620,8985,12628,6965,10291,6915,11153,8457,12275,10882,15269,13832,10218,7665,15734,14479,13025,12699,10463,11753,11666,7254,11969,13384,17814,6247,12833,9917]),(374114,[17410,8882,12313,9107,15343,13782,13836,8982,12753,10782,14885,11350,10331,8139,11544,17778,15217,15501,10241,6370,14540,11308,6590,14028,14651,11639,13244,6837,7956,9875,6911,11989])]
private def n2_6 : LNR := [(348286,[10023,12712,10593,8896,11420,12861,10991,11729,9907,11053,9811,13488,9686,12406,9053,12467,8872,11498,9688,11994,9573,10504,9754,11259,13298,11524,10835,9262,10456,12490,11911,8272]),(331449,[15279,6923,12204,14144,12716,7921,12571,4348,8361,14347,6478,10948,9503,15383,10713,9248,10919,10028,11482,13141,7234,12483,11323,9766,14392,4806,8749,6445,7389,7962,10348,13895]),(315142,[7498,8494,6505,7385,8975,6821,13078,8112,10346,9276,9168,6070,13569,6992,12789,10027,5014,7320,11494,8940,12077,10286,13949,11946,9418,12514,17242,5893,8827,18143,7744,9230]),(341411,[13859,8665,6365,13801,12530,6603,5496,12540,11265,10969,18457,14727,9949,8286,8101,11487,7392,10808,15926,9355,7082,10372,14035,15268,9326,13107,7570,10741,10976,6599,11987,7767]),(326844,[10290,14782,10110,12360,3016,9107,9567,13073,9776,10000,9651,15710,11243,16254,16093,12013,11316,11050,10935,2251,13384,4551,10167,5360,9875,7487,10640,12711,7913,8400,8117,9642]),(304967,[10189,13117,16050,8215,11018,8670,5887,7718,12671,8474,10001,6774,10071,8143,5154,7926,9038,9944,5105,12103,15449,6965,11000,7058,8027,14966,7574,7250,11408,6495,11950,10557]),(346721,[8007,9299,15001,15361,13246,13340,16790,15942,12735,8386,15155,10531,6079,8927,11284,2796,6191,14418,11706,12618,10992,7859,7940,10814,7334,6217,14601,11030,9010,10420,12173,10519]),(346520,[10716,7349,9362,11691,9722,13641,3942,16115,9998,12237,7548,8266,7768,7261,8574,14595,13002,9170,10866,11735,15249,18301,9696,7710,10393,7047,17269,12309,12019,9694,12922,10353])]
private def n2_7 : LNR := [(356799,[10798,12914,9474,9641,11060,10127,11886,12513,9175,12006,10059,11704,11058,13194,10162,10278,11025,11622,9056,11121,11260,10238,9599,10506,14297,12181,12530,9581,11878,13495,12542,9819]),(360726,[5801,10734,9351,13567,8673,17255,11280,8957,11229,9025,10540,15662,15601,9425,9655,12051,14049,13476,5084,14587,10238,10915,14963,15458,5293,10913,10347,6053,12808,11712,12406,13618]),(338423,[11769,9017,7360,8414,5573,8228,17220,8630,15428,13160,10055,12858,11669,11572,7089,11771,11691,9933,9787,14331,11792,13678,7530,8292,9066,8610,6148,18685,9930,12352,8329,8456]),(337604,[14452,9305,8009,9706,8106,4696,3462,14626,8218,11246,17391,12988,12227,7333,8275,11310,6491,13408,10794,12041,8739,8325,12538,16971,12938,9564,8449,13341,11692,9155,9756,12052]),(342260,[8908,8147,9046,12852,12109,13134,5480,16112,12307,12308,6996,7851,4054,10232,6274,14890,12810,9220,10772,10779,9334,16744,11142,9556,10110,7564,16482,12561,13488,8409,12315,10274]),(308889,[10552,11123,13851,8537,8907,10829,5453,6852,14130,8582,10252,6717,9216,11159,6647,8869,6700,11227,7355,10164,15355,8185,7337,4904,9211,15146,6419,6401,11894,8185,14775,13955]),(309699,[13054,14340,14508,7764,11469,9454,9264,10065,13404,8628,6637,8124,8876,9431,5719,10522,7438,10446,6061,8681,13261,8494,6758,9380,5998,14939,7229,7171,10283,5253,15044,12004])]
private def n2_8 : LNR := [(353797,[12051,11215,10474,10369,11244,11266,11453,13343,10836,10284,11178,10625,10358,11745,8366,11688,13880,9192,11248,8945,10056,8383,12371,10706,13208,11983,11263,9579,11984,12335,12847,9322]),(373609,[11671,16013,17583,11552,11974,15509,11038,7530,5339,15813,14180,9299,10906,9806,12431,12211,9052,11310,7513,8675,8657,13942,16816,6868,10826,13352,9559,16898,8349,14503,12093,12341]),(365283,[12713,11635,16279,11448,7076,14588,10976,5061,6811,14811,14147,11892,7239,6620,13445,10888,10116,10782,11484,11660,6609,12535,13211,7191,13534,14783,12199,15819,10178,13254,13850,12449]),(348777,[14698,10309,6536,10311,10167,3773,6292,14218,7747,15334,18649,11306,11118,10039,9587,9420,7679,14111,13778,11326,9684,10947,12486,16001,8392,11719,9116,12171,10920,7496,12384,11063]),(323676,[11339,12270,8626,9763,8235,11894,7993,13871,8895,8385,9503,14768,7569,15459,16181,11645,11212,8714,9261,7282,8606,6195,12068,6903,6185,12063,14544,12229,11177,6706,1485,12650]),(379322,[13114,17238,12281,9993,14006,12552,12858,9006,11359,8953,9218,7425,13679,12318,13319,12768,9832,6618,18601,17142,16178,11731,12589,12476,10535,8984,8039,11995,16606,7803,9800,10306])]
private def n2_9 : LNR := [(343728,[9264,12314,9139,12054,11965,9295,13216,10800,10260,11402,11264,10802,8999,10973,9515,11377,9590,10460,7684,11531,9355,9163,9786,11136,14237,11663,12805,9595,11756,11120,10902,10306]),(316685,[11967,8737,12587,12712,13193,10072,7238,5515,8533,11622,4265,9571,13412,14221,7482,8042,14095,11196,14161,12665,3995,8403,12909,10934,15861,3930,7981,7663,6054,9285,7902,10482]),(325649,[7119,7063,7975,6021,10766,10836,11586,11732,12935,12304,4416,8369,12907,5230,15444,7658,5201,6382,11835,6215,11873,11472,15636,15187,13074,12354,10630,8886,8174,15219,9282,11868]),(336317,[10910,7569,8503,6231,7535,7280,19518,9040,10790,11826,11531,14635,12492,9994,3837,7959,13253,12044,10433,11156,13725,13594,9169,6468,9360,9155,6469,16442,13247,11905,7340,12907]),(305696,[11038,13153,11548,6711,12662,10409,5369,8447,15739,12321,9008,5710,10004,11133,8526,6600,5432,13725,6303,8486,13046,9618,8626,5110,7186,14422,7035,7367,11361,5970,14457,9174])]
private def n2_10 : LNR := [(358197,[12839,10883,10826,9906,12354,11064,10569,12658,10910,9565,11565,9826,12779,12652,9205,11103,12721,8344,10639,9873,10500,9226,9841,9718,12389,12163,12951,10808,12200,12802,12661,12657]),(358793,[6825,9342,10272,13191,10696,14029,11445,8396,8793,9810,9738,16150,15100,11692,11835,12233,12210,15176,9542,10467,7694,12503,11648,12910,2235,9646,8422,5548,15475,14383,15514,15873]),(320365,[8364,10965,7961,9429,10964,4846,12533,9839,14344,8205,5294,9382,10012,6321,13636,9453,6220,5965,12516,4333,9514,13780,14039,13685,9732,13616,13512,8171,4982,18311,10009,10432]),(344877,[8114,7573,6915,13534,9874,13359,8229,13490,7244,11335,5577,8133,8832,12408,4604,16131,12791,12648,10853,13512,13389,15472,13387,10101,7408,12462,18221,13992,10884,6917,10876,6612])]
private def n2_11 : LNR := [(355231,[12730,12340,11317,11517,10875,10087,11564,13480,10147,10189,10682,12530,9628,12849,9440,11500,10978,9331,9995,10638,11689,10958,11396,10834,12989,11354,8829,8978,11297,14642,11286,9162]),(325827,[17092,8009,8597,13430,14665,7707,10068,5290,10245,14338,6615,9744,11174,11274,14621,8148,15492,8185,8687,16162,7329,8727,9592,8808,11941,6021,9741,9028,5867,9014,12662,7554]),(351517,[11616,8931,8490,11665,9305,5375,3500,15008,9958,10810,15502,14574,14183,8803,9163,10592,8511,13982,16080,12299,9383,10245,12952,15850,11934,12998,7205,12821,8180,7173,12268,12161])]
private def n2_12 : LNR := [(350935,[9120,12366,10805,10430,11189,9974,9844,12575,10463,12116,10522,9244,8882,12055,11052,9022,13459,12760,9276,10782,11411,10257,12408,12230,13175,10886,9152,9915,12752,13077,9773,9963]),(333244,[8933,9342,8234,8796,10560,8417,15135,10623,15277,12364,12700,12815,14068,8949,4912,11375,13252,8875,10328,10299,9512,10669,6124,4976,9073,9094,6542,16654,13750,15011,6915,9670])]
private def n2_13 : LNR := [(349956,[9823,11954,10129,10378,11891,9744,10309,12905,9616,10268,10216,10587,7897,13733,11747,10095,12846,10979,10185,11143,11838,10123,9509,11675,12839,11925,9106,10851,10345,13999,12020,9281])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 67108864 10781 3719358752 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 67108864 10781 3719358752 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 67108864 10781 3719358752 cN2 5 9 = true := by decide
private def leafMasks : List Nat := [1161023,1158847,1160695]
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
  if 0 <= ssq && ssq <= 1402 then
    let scb := gridSumCube G
    if 10839 <= scb && scb <= 10862 then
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
          if detNat a b c d != 0 && oid < 3 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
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
private def lw_0 : List Nat := [407232,416960]
private def lw_1 : List Nat := [16032,8033,2560,84738,96192,82338,414464,12065]
private def lw_2 : List Nat := [12032,16033,92352]
private def lw_3 : List Nat := [411232,413120,88578,2720,406464,82178,4065]
private def lw_4 : List Nat := [81410,81250,82624,1281,1121,83104,12064,8064]
private def lw_5 : List Nat := []
private def lw_6 : List Nat := [3360,88610,414720,83392,2721,1761]
private def lw_7 : List Nat := [82626,88576,4097,3361,92354,84706,82176]
private def lw_8 : List Nat := [4096,417696,417760,84704,1920,81248,1280,92448,411680]
private def lw_9 : List Nat := []
private def lw_10 : List Nat := [81570,961,82784]
private def lw_11 : List Nat := [81090,82944,1441,16064,4064]
private def lw_12 : List Nat := [415232,4033,8032,2880,92418,409280,88512,16065,82018]
private def lw_13 : List Nat := [418464]
private def lw_14 : List Nat := [84770,418560,12096,409696,82946,92384,410080,1760]
private def lw_15 : List Nat := [2561,83712,3680,2081]
private def lw_16 : List Nat := [84736,12097,81088,1440,96288,407840,92386,3681,96194,82336]
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [12033,84672,4032,419232,96258,3040,405440,8065,410464,81858]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := [96256,8097,3520,82786,84674,81856,3521,88546]
private def lw_21 : List Nat := [83552,3041,413696,8096,960,81568,419360,84768]
private def lw_22 : List Nat := [407040,96290,1921,413920,88544,2240]
private def lw_23 : List Nat := []
private def lw_24 : List Nat := [405696,16096,92416,16097,2881,83872,1120,81408,415520,88608]
private def lw_25 : List Nat := [83106,410880,92450,96224,2080,406240]
private def lw_26 : List Nat := [3840,88514,82016,96226,3841,2241]
private def lw_27 : List Nat := []
private def lw_28 : List Nat := []
private def lw_29 : List Nat := [4129,4128,416928]
private def lw_30 : List Nat := [83394]
private def lw_31 : List Nat := [12129,83714,12128]
private def lw_32 : List Nat := [408928]
private def lw_33 : List Nat := [412928,8128,83554,8129,83874,404928,16128,16129]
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 3)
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2630 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 3072 4213 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 10781 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
    intro k hk hpos
    have hz : getDNat cZ12 k = 0 := (by decide : ∀ c : Fin 12, getDNat cZ12 c.val = 0) ⟨k, hk⟩
    omega
  | _ + 3 => omega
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
    (hlo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1402)
    (hclo : 10839 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 10862)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 2 →
      0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1402 →
      10839 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10862 →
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
  have hφ_lo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1402 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 10839 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10862 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 3, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 2)
    (hlo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1402)
    (hclo : 10839 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 10862)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (0 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1402) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (10839 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 10862) = true := by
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
    (hssq_lo : 0 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1402)
    (hscb_lo : 10839 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 10862)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnopar5 hint5 hSsqHi hScbLo hScbHi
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
  have hssq_lo : 0 <= gridSumSq (gridOfSet S0) := Nat.zero_le _
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1402 := by rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 10839 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 10862 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B2S1T2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  Support14H2B2S1T2Proof.solution_aux
