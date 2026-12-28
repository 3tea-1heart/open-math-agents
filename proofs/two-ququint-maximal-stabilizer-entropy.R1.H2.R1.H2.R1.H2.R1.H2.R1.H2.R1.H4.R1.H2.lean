import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
namespace Support14H2B2S4T2Proof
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
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,9,10,11,12,15,20]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,4,6,7,8,9,7,2],[0,11,0,1,1,6,2,3,5,11,7,8,8,3],[1,0,11,0,1,5,6,2,4,10,11,7,9,4],[1,1,0,11,0,4,5,6,3,9,10,11,10,5],[0,1,1,0,11,3,4,5,2,8,9,10,11,6],[2,6,5,4,3,11,0,1,0,2,3,4,7,7],[3,2,6,5,4,0,11,0,1,6,2,3,11,8],[4,3,2,6,5,1,0,11,1,5,6,2,10,9],[6,5,4,3,2,0,1,1,11,3,4,5,8,11],[7,11,10,9,8,2,6,5,3,11,0,1,2,7],[8,7,11,10,9,3,2,6,4,0,11,0,6,11],[9,8,7,11,10,4,3,2,5,1,0,11,5,10],[7,8,9,10,11,7,11,10,8,2,6,5,11,2],[2,3,4,5,6,7,8,9,11,7,11,10,2,11]]
private def cU0 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(2,9,11,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(1,10,12,20000),(1,10,12,20000),(3,9,11,20000),(3,9,11,20000),(2,11,12,20000),(2,11,12,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,10,13,20000),(6,11,13,20000),(8,9,13,20000),(5,10,13,20000),(8,9,13,20000),(6,11,13,20000),(8,11,12,20000),(8,11,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,13,20000),(5,10,12,20000),(9,10,13,20000),(9,10,13,20000),(5,10,12,20000),(5,10,13,20000),(4,9,11,20000),(4,9,11,20000),(6,11,13,20000),(8,11,12,20000),(8,11,12,20000),(6,11,13,20000),(3,9,11,20000),(3,9,11,20000),(8,9,13,20000),(9,10,13,20000),(9,10,13,20000),(8,9,13,20000)],[(4,9,11,20000),(4,9,11,20000),(5,11,13,20000),(8,10,13,20000),(5,11,13,20000),(8,10,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(5,11,12,20000),(9,11,13,20000),(9,11,13,20000),(5,11,12,20000),(5,11,13,20000),(3,9,12,20000),(4,10,12,20000),(4,10,12,20000),(3,9,12,20000),(4,9,11,20000),(4,9,11,20000),(9,11,13,20000),(3,9,12,20000),(9,11,13,20000),(3,9,12,20000),(8,10,13,20000),(4,10,12,20000),(4,10,12,20000),(8,10,13,20000)],[(7,9,13,20000),(7,9,13,20000),(7,10,12,20000),(7,10,12,20000),(7,9,13,20000),(7,9,13,20000),(7,10,12,20000),(7,10,12,20000)],[(7,10,13,20000),(7,10,13,20000),(7,10,13,20000),(7,10,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(68885,[3069,2692,3079,2412,1995,2485,2688,2423,1874,2872,2980,2796,2310,2696,2507,3534,2040,2455,2840,2593,2704,3173,2779,2436,2697,2756]),(69621,[3470,2983,1859,2298,2383,3159,2400,2956,1906,1334,2201,3782,3811,2509,3216,2297,4162,2775,1467,3525,4012,3891,1544,1879,2306,1496]),(80919,[2081,2620,2272,1663,3826,3356,1440,3408,3751,3911,3676,4078,1939,3155,4155,3660,2184,3426,3343,3672,4094,3315,3228,2675,2742,3249]),(76778,[2427,2443,1655,1414,3767,2529,1069,3229,3814,3991,3301,3625,2114,2381,4009,3508,2857,3260,3462,3627,2847,3586,3186,2486,2485,3706]),(71012,[3766,2236,2142,2129,3041,3556,2751,2383,1667,1601,1937,3925,3719,2581,3329,2505,4439,2140,2574,3454,3570,3466,2785,2499,1489,1328]),(72927,[2070,2143,1823,2546,3324,2151,3624,3446,2563,2300,2140,2598,3661,4672,2826,3461,3202,1893,2596,1317,2939,2847,2482,2491,2817,4995]),(76044,[2156,3747,3923,3416,3039,2374,3147,4361,1498,2015,2926,3022,2193,3186,4142,2162,3053,2759,3037,4014,1096,2501,3387,2456,3733,2701]),(67257,[3084,2463,1164,2452,2465,3176,2182,3299,1863,3082,2161,1346,3841,2823,2638,2577,1565,3883,3313,3659,2316,1155,2134,3696,2558,2362]),(69323,[1949,3439,3488,3103,2602,2884,2764,233,3747,2368,2661,2619,3132,3241,2942,2103,2569,2500,3324,4053,2714,1833,2063,1218,2222,3552]),(70696,[3973,2837,3109,2821,2667,2130,3890,3656,3586,1768,2020,2020,1434,1305,3443,1830,1827,4121,2363,1776,4425,2291,3316,2759,1690,3639]),(73274,[2435,3590,2916,3239,2754,3603,2248,3532,4112,1979,2780,563,1832,3057,2187,3803,3602,1602,3966,2632,3046,3775,2008,3436,2806,1771]),(78584,[3334,1960,2486,5392,1312,1565,3011,2235,3380,3431,4607,3808,2951,3097,2774,3089,3864,3468,2906,2993,2726,2399,2832,3977,2335,2652]),(68985,[3825,2605,2598,3137,1863,2882,3648,3962,3847,2963,1714,2747,1246,534,3347,2211,2580,1883,2219,2268,3901,1218,3425,2620,2366,3376]),(69674,[2049,1325,3039,2967,4055,1643,2703,3931,2663,2400,2436,2394,4063,4434,2547,3577,2955,1796,2079,1097,2920,2195,2509,1820,2088,3989])]
private def n0_1 : LNR := [(69488,[3358,2727,3010,2854,2299,1887,2507,2454,2667,2837,2851,3042,2930,2517,2708,2791,2096,2777,3492,2228,2349,3134,2503,2296,2808,2366]),(70783,[3612,2822,1565,2526,3347,3005,3153,2287,1995,1368,1723,3836,3700,2082,3507,3143,4060,2369,1885,3458,3375,3935,1863,2433,1979,1755]),(78537,[2636,2530,2311,2030,4078,2413,1369,3140,3726,4437,2713,3986,1556,2515,3472,4060,3236,3621,3254,3640,3319,3087,2285,2323,3105,3695]),(76581,[2248,2211,2119,2098,3676,2214,1130,3506,3655,4064,2347,3901,1485,2670,3355,3866,2545,3673,3090,3989,3435,3696,3049,2477,2435,3647]),(64625,[1069,2959,3171,2869,1687,2607,2465,536,3940,2404,2414,2441,2823,2988,2551,2046,3007,2452,2139,4016,2400,1776,3013,1416,2568,2868]),(71936,[1735,2086,2222,2631,2476,2502,2928,3489,2509,2553,2122,2082,4420,4060,2904,3148,3451,2479,2644,941,2620,3137,3586,2277,2208,4726]),(74997,[2169,3921,3995,3930,3844,3060,2360,3707,1324,2110,2626,3268,2190,3294,4654,2176,2952,2383,3030,3022,1019,2267,3024,3022,3134,2516]),(77808,[4150,2966,3765,1953,3541,2692,3423,2276,3950,4050,2164,2382,3362,4060,3209,1999,1896,1970,1392,2991,2837,3453,3273,4002,3619,2433]),(66221,[1016,3583,1240,2220,3889,2214,3781,2466,2217,3878,3684,2554,1839,2769,1144,1061,2840,2842,2838,1870,2925,3205,2940,3001,2587,1618]),(68936,[3756,2742,2782,2767,2298,2897,3941,3797,3596,2790,2985,2490,1905,582,3926,1655,2172,1804,2354,2028,4273,1018,2923,2156,1570,3729]),(73769,[2371,2660,3354,3631,3308,3122,1552,2879,3550,1243,3021,992,2371,2423,2111,4089,2857,1011,4230,2968,3885,3414,3680,4085,3128,1834]),(73210,[2565,3129,3004,3294,2835,3394,2323,3615,3718,1737,3236,235,1902,2632,1785,3018,3267,1686,4139,3328,3222,4294,1880,3184,3415,2373]),(75764,[1990,3558,4763,3249,2920,2101,3451,4434,1275,2091,2153,3068,1688,3260,4083,2197,3443,3094,2979,3656,1411,2559,3285,2798,3821,2437])]
private def n0_2 : LNR := [(70831,[3294,3130,3019,2934,2433,2449,2805,2597,2446,2920,3219,2901,2737,2965,2747,2703,1839,2459,3343,2632,2508,3347,2445,1896,2516,2547]),(72776,[3712,3489,1802,1666,3099,2863,3285,2631,1874,1546,2399,3389,4056,2629,3330,3340,4332,2407,1777,3875,3258,3802,2453,2651,1548,1563]),(75947,[2541,2359,2281,2014,4257,3183,362,3351,3616,3798,3221,4027,1804,2911,3453,3448,2666,3343,2788,3726,3129,2847,3065,1790,2294,3673]),(77095,[3684,3068,3332,2501,2831,2688,2916,2164,3424,4147,1971,2250,3510,3171,3141,1481,2019,2675,1362,2687,2898,4367,3490,4345,4076,2897]),(64961,[614,2714,3226,3342,1850,3168,2595,249,3778,2052,1940,2651,2639,2707,2840,2082,2665,3053,2257,3631,2465,2328,2251,1682,3032,3150]),(73902,[1354,1986,2605,2440,2291,2754,3538,3396,2221,3115,2864,1859,4436,3969,3353,3031,3588,2055,3327,1167,3346,2983,2821,2246,2606,4551]),(68342,[3640,1996,995,2778,3022,3596,2979,2986,2153,3220,2205,825,3488,2714,2508,2946,2029,3927,3192,3710,1105,1329,3237,2457,2952,2353]),(79244,[2596,3514,4042,2668,2681,4080,3222,3462,3447,2634,2924,4732,4250,1487,672,2984,2574,3798,3519,2508,1723,2932,2732,3973,2599,3491]),(67286,[1892,3233,1637,2168,4636,1944,4045,2086,1906,3800,3222,3046,1174,2967,622,1267,3547,3151,2845,1768,3153,2468,2804,2605,3130,2170]),(69220,[4047,3027,2908,2667,2096,2418,4130,3805,3999,2563,2027,2621,1463,572,3564,2235,2410,1615,2424,1976,4075,1042,3132,2303,2158,3943]),(80031,[3707,2440,2298,5012,1159,1814,2864,2752,3127,2959,4781,3467,2493,3890,2766,3163,3852,3973,2725,3217,3164,2236,2673,4496,2021,2982]),(69559,[3173,2400,1455,3279,2343,3188,2622,3601,2058,3726,1132,1696,3700,3136,2716,3584,1296,4074,3299,3583,2800,651,1967,2910,3433,1737])]
private def n0_3 : LNR := [(67555,[3210,2875,2829,2617,1948,2198,2342,2646,2384,2690,2578,3070,2380,2708,2480,3225,2063,2481,2813,2197,2234,3257,2446,2535,2745,2604]),(71836,[3530,3058,1919,2437,2910,3779,2896,2503,2239,1633,2060,3846,3810,2700,3684,2740,4248,2584,1706,3195,3337,3837,2086,2222,1675,1202]),(69065,[3180,2436,1269,3362,3056,3561,2504,2925,2415,3346,1372,1339,3711,2797,3050,2937,1829,3985,3678,2989,1930,1412,1803,3244,3015,1920]),(78654,[4073,2523,3811,2886,3261,2416,3365,1901,3419,4385,2462,2295,3846,3551,3355,1486,1881,2302,1980,3160,2962,4219,3248,3367,3715,2785]),(65363,[1504,3604,2844,2309,2186,2145,2907,430,4369,1807,2436,2740,2733,2921,2676,2023,2872,2403,2354,3851,2313,1624,2138,2016,2777,3381]),(74832,[1842,4314,3864,3537,3162,2056,2244,3409,894,2350,2523,2615,2427,2356,4439,2172,3275,3160,2768,3271,1627,2601,3515,3698,3511,3202]),(80031,[3501,2249,2040,4854,975,3065,3251,2172,3210,3179,4926,3369,2251,3880,3298,3222,3871,3651,3007,2644,2946,2459,2671,4124,2409,2807]),(78446,[2607,3823,4328,2726,2852,4050,3163,3762,3277,3260,3287,3727,4457,1400,571,3251,2790,3696,2658,3034,1684,2760,2729,2730,2335,3489]),(67802,[2027,3307,2212,2502,4702,2180,3819,2077,2120,2648,3311,2807,1221,3130,1469,1466,2273,4215,2989,1216,3403,3002,3466,2552,1890,1798]),(78491,[2347,2968,3978,2081,2899,4308,3521,3347,3464,1998,3005,4965,4012,2222,1153,2876,2016,3426,3731,2670,2224,2525,2859,3944,2736,3216]),(77016,[4365,2989,3793,2734,2741,3116,1990,2246,3070,4477,2007,2437,3538,3957,2616,844,2265,1993,1758,3151,3729,3539,3560,3406,3739,2956])]
private def n0_4 : LNR := [(68243,[3202,2286,3368,2531,2191,2556,2459,2404,2369,3076,2955,2783,2432,2752,2598,3189,2436,2640,2967,2218,2238,3090,2055,2299,2767,2382]),(77466,[2271,3828,4611,3345,3347,2311,3052,3843,996,2585,2907,2604,2504,3333,4391,1853,3176,2990,3828,3586,1993,2594,3025,2767,2646,3080]),(68474,[3083,2002,1140,2239,2789,3323,3018,2940,1814,2902,1899,1456,3353,3126,2710,2783,1407,3871,3686,3770,2560,1370,2074,3559,3089,2511]),(77120,[4072,2374,3220,3087,3435,2627,3307,2244,3612,4582,2654,2034,3799,3184,3012,1383,2076,1935,1628,3524,2276,4094,3878,3023,3338,2722]),(70182,[1460,2355,2169,3455,3096,2114,2777,3459,2712,2566,2064,2104,4464,3822,2966,3475,3035,2264,2093,918,2460,3173,2587,2199,2150,4245]),(75946,[2897,3018,3204,3692,3829,2806,2166,2353,3051,1944,3354,681,2640,1813,2181,4223,3418,1545,4235,3300,4154,3358,3012,3253,3428,2391]),(79095,[3951,2187,2228,4279,1749,1872,3044,2486,3268,2204,4909,3217,2417,3954,2875,3180,3373,4451,2326,2843,2811,2541,3268,4221,2238,3203]),(78799,[2418,3392,3417,2341,2980,4722,4099,3554,3441,2469,3415,4333,3417,1881,950,3510,2117,2858,3080,3290,1517,3197,2500,3435,2876,3590]),(68325,[1994,3497,1336,2700,4139,2510,3671,2027,1937,3670,3402,3537,1387,2871,1464,1589,3503,2392,2997,1598,2870,2329,2878,2704,3480,1843]),(67570,[1235,3373,3534,2910,2200,2292,3235,0,3954,2390,2067,2430,2717,2725,2800,2504,2978,3087,2672,3885,2638,1849,2545,2027,2204,3319])]
private def n0_5 : LNR := [(69339,[3405,2502,3166,2746,2251,2292,2496,2554,2427,2665,2995,3077,2554,2843,2607,3073,1954,2708,2948,2456,2555,3161,2108,2050,3097,2649]),(72488,[3481,2382,2339,1957,2514,3370,3349,2933,2156,1270,2229,3886,3602,2941,3490,2900,4072,2888,1715,3551,3896,3457,2983,2048,2118,961]),(77108,[2135,3017,1566,1573,2874,2753,1108,3556,4041,3801,2752,3840,1731,2626,4061,3499,2782,3437,3643,3374,3086,3602,3560,2346,3115,3230]),(73389,[3096,2453,1982,2768,3247,3563,3480,2205,1810,1705,2445,3818,3978,2007,4055,2925,3686,2635,2093,3359,4032,3757,2471,2222,2579,1018]),(72487,[1660,1305,2347,3244,2670,2679,2986,3774,2269,2438,2361,2184,4233,3928,2354,2946,3474,2430,2232,1523,3433,2943,3067,1749,3094,5164]),(74012,[1916,3599,4321,3512,3405,1990,2967,4076,1493,1653,2368,2498,1627,2591,4496,2264,3600,3139,2469,3564,874,2817,2671,3193,3829,3080]),(67551,[3298,2379,1245,2919,2499,3117,2814,3551,1878,3839,1797,911,3349,3111,2062,3752,1614,3741,2969,4372,2068,902,2419,2887,2238,1820]),(70124,[4183,3448,2883,2152,2138,3219,4072,3142,3177,2741,2701,1871,1687,857,3650,2286,2626,2655,2638,1540,3950,1452,3082,2191,1801,3982]),(67159,[2993,2628,2639,2768,2450,2656,3627,4013,3328,2340,3330,2621,1928,367,3742,1909,1457,1659,2064,2404,4123,1264,2600,2953,2001,3295])]
private def n0_6 : LNR := [(67863,[3061,2584,3267,2300,1880,2698,2340,2653,2259,2916,3084,2788,2526,2568,2725,3135,2198,2666,2862,2089,2284,3096,2378,2405,2722,2379]),(74143,[3317,2650,2312,2112,3064,3008,3198,2182,1929,1912,1954,3735,4155,2403,3679,3333,4565,3062,2526,3168,3797,3664,2590,2646,2430,752]),(77215,[2402,1974,2242,1787,3645,2721,1246,3711,4076,4098,2917,3672,1887,2506,3824,3189,2975,3499,3610,3484,3523,3253,2906,1578,3189,3301]),(65771,[952,3740,3457,2079,1639,2285,2338,427,3700,2161,2466,2623,3079,3273,2566,2593,2487,2731,2380,4032,3035,1230,3283,2062,2296,2857]),(72489,[1387,2267,2010,3270,3178,2825,2771,3406,2508,2134,2622,2606,4679,3753,3299,3666,2702,2081,2542,532,3184,2764,2855,2016,3111,4321]),(76063,[2350,4472,4278,3918,3237,2118,2311,4019,875,2410,2120,2995,2026,3117,4231,2118,3332,3155,2945,3430,1736,2531,2877,3080,3333,3049]),(64870,[1417,3589,1257,2817,3901,1936,3499,2565,2074,3443,3222,3095,1423,2884,1271,1225,2407,2758,2673,1642,2883,3082,3026,2775,2416,1590]),(72829,[2393,2634,3080,3077,3003,2684,1747,3422,3933,1441,2953,1066,2667,2528,1667,3335,3031,1390,4272,3254,3457,3769,2974,3886,3346,1820])]
private def n0_7 : LNR := [(70307,[3546,3027,3118,2450,2336,2557,2709,2136,2030,2868,2926,2823,2516,2548,2710,3405,2134,2607,3148,2435,2519,3109,2561,2329,2730,3030]),(80136,[2081,2933,2056,1859,3819,2604,1899,3540,4239,3779,3038,3560,1777,2788,3932,4233,2422,3854,3204,3653,3263,3850,3285,2119,3065,3284]),(78288,[4639,3296,3493,2854,2601,3434,1821,2408,3757,3894,2073,2684,3732,3886,2826,918,2390,2046,1788,2418,2959,3609,4081,3365,4586,2730]),(67589,[1059,2655,3557,2672,1809,2566,2992,46,4096,1627,1618,3203,2963,2976,2682,1864,2256,3124,3689,3717,2684,2103,3302,2864,2285,3180]),(72521,[1260,1491,1876,3351,3164,3387,3252,2980,2073,2375,2606,2571,4018,3812,3184,3540,2609,2359,2174,1024,3355,3082,2167,2102,3827,4882]),(77886,[2369,3122,4178,2930,2808,4282,3125,3715,2998,2831,3967,4067,4672,1315,537,3097,2924,3315,2691,3108,2143,2267,3200,2350,2843,3032]),(80687,[3563,2874,2298,4737,1663,2208,3041,2319,2977,2771,4793,3425,2336,4124,2976,3471,3528,3755,2592,3101,3454,2469,3053,4431,1774,2954])]
private def n0_8 : LNR := [(68813,[2969,2265,3293,2292,2325,2073,2719,2238,2098,2918,3116,2775,2652,2517,2604,3264,2218,2965,3012,2339,2490,3224,2398,2611,2886,2552]),(76080,[2041,4212,4216,3752,2918,3035,3213,3837,908,2610,2277,2932,1302,2897,4402,2652,3179,2814,2698,3311,1638,2682,2799,2694,3989,3072]),(71549,[3738,2201,1406,2874,3028,3725,2936,2778,1909,3218,1410,1467,3191,3255,2667,3306,1609,3949,3837,3589,2872,817,2048,3534,3493,2692]),(75934,[4120,2176,3688,2579,3137,3117,2936,3260,3859,3920,3216,1668,3214,3872,2752,985,2293,2370,941,3341,2503,4290,2242,3416,3505,2534]),(72155,[2948,2712,3349,3789,3292,3721,1635,2257,3366,1658,2633,1099,1855,2512,1840,3834,3176,1108,3964,2855,3278,3659,3293,3460,2618,2244]),(68574,[1614,3678,1446,2648,3954,2327,4081,2471,1767,4118,3199,2904,1260,2984,1174,1392,3390,2679,3083,2006,3467,2844,2787,2846,2473,1982])]
private def n0_9 : LNR := [(68710,[2866,1834,3385,2645,3073,2322,2347,2762,2646,2553,3451,2946,2707,2575,2717,2915,2350,2823,2219,2414,2402,2452,2521,2531,3083,2171]),(71007,[3390,2454,2176,2337,2234,2987,3589,3286,2693,1695,961,4048,2892,2964,3034,3301,4104,2773,2084,3159,3157,3766,3377,2058,2271,217]),(76105,[2309,2166,1799,1772,3550,2403,521,3424,3646,4678,2662,4201,2240,2261,3657,3553,2558,3092,3688,4028,3306,3532,2856,2310,2217,3676]),(69816,[1672,1527,2332,2464,2875,2726,3262,3488,1748,2468,2210,2078,3624,3897,2262,3423,3560,2169,1718,1613,3091,2853,2622,2668,2447,5019]),(71112,[4060,3541,2087,2266,2568,2263,4213,3886,4567,2025,2977,2849,1727,1169,3966,2438,2156,1504,2597,2263,3094,1351,2615,2590,2717,3623])]
private def n0_10 : LNR := [(68329,[2299,2335,3019,2477,2120,3129,2242,2376,1914,3117,3227,2826,2520,2340,2821,3130,2509,2433,2300,2562,2835,2751,2697,3172,2842,2336]),(73648,[3986,2898,2388,2014,2356,2887,2709,2867,1933,1316,1919,3922,3640,2519,2576,2938,4240,3486,2408,3226,4327,3579,3202,1394,3657,1261]),(62787,[1469,3048,2979,2504,1828,2115,1444,1030,4218,1995,2406,2801,3060,3367,2453,1387,2744,2222,2549,4237,2233,1551,2352,1509,2289,2997]),(66961,[1978,2774,624,3125,3516,2456,3816,2553,2512,3934,3552,2337,2091,2454,1474,1156,2930,2535,3204,2233,1774,3460,4041,2038,2766,1628])]
private def n0_11 : LNR := [(70336,[2925,2648,2912,1797,2213,3116,2611,2236,2557,2926,2995,2524,2326,2686,3250,3097,3166,2986,2918,2080,2255,2657,2553,3256,3030,2616]),(80383,[3703,3338,3789,2342,3392,2784,2906,2432,3503,4340,3248,2242,4153,3831,3450,1463,2055,2297,1302,2888,3707,3552,3317,3599,4101,2649]),(76259,[2643,3832,3573,2782,2573,3848,3160,3358,3103,2885,2602,4061,4034,1546,729,3506,2575,3417,2280,2436,1515,3239,3343,3677,2182,3360])]
private def n0_12 : LNR := [(68241,[2814,2090,3361,2280,2661,2205,2539,2615,2844,2841,2938,2687,2538,2350,2935,3225,2752,2964,2394,2127,2100,2792,2193,2901,2957,2138]),(69761,[2321,1664,2073,2622,3078,2548,2650,3123,2251,1234,2357,2572,3527,4376,2087,3709,2916,2359,1666,1268,2633,2650,3612,2328,3223,4914])]
private def n0_13 : LNR := [(67963,[3251,2149,3107,2303,2246,3119,2257,2391,2441,2942,2795,2751,2146,2687,2740,2716,3063,2614,3170,2105,2108,2583,2301,2825,2472,2681])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2776 200360576 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2776 200360576 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 4194304 2776 200360576 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,5,6,7,8,10,11,15,16,20]
private def cSh1 : LNN := [[11,0,1,1,0,2,3,4,5,7,8,7,11,2],[0,11,0,1,1,6,2,3,4,11,7,8,7,3],[1,0,11,0,1,5,6,2,3,10,11,9,8,4],[1,1,0,11,0,4,5,6,2,9,10,10,9,5],[0,1,1,0,11,3,4,5,6,8,9,11,10,6],[2,6,5,4,3,11,0,1,1,2,3,7,8,7],[3,2,6,5,4,0,11,0,1,6,2,11,7,8],[4,3,2,6,5,1,0,11,0,5,6,10,11,9],[5,4,3,2,6,1,1,0,11,4,5,9,10,10],[7,11,10,9,8,2,6,5,4,11,0,2,3,7],[8,7,11,10,9,3,2,6,5,0,11,6,2,11],[7,8,9,10,11,7,11,10,9,2,6,11,0,2],[11,7,8,9,10,8,7,11,10,3,2,0,11,6],[2,3,4,5,6,7,8,9,10,7,11,2,6,11]]
private def cU1 : LU1 := [[],[(2,8,13,20000),(7,9,12,20000),(7,9,12,20000),(2,8,13,20000),(2,8,13,20000),(8,8,9,20000),(8,8,9,20000),(2,8,13,20000),(7,9,12,20000),(7,9,12,20000)],[(5,8,10,20000),(8,9,12,20000),(8,9,12,20000),(5,8,10,20000),(8,9,13,20000),(8,9,13,20000),(5,8,10,20000),(5,8,10,20000),(5,12,12,20000),(4,9,12,20000),(4,9,12,20000),(5,12,12,20000),(4,10,11,20000),(4,10,11,20000),(8,9,12,20000),(8,9,13,20000),(4,9,12,20000),(4,9,12,20000),(8,9,13,20000),(8,9,12,20000),(4,10,11,20000),(4,10,11,20000)],[(7,9,13,20000),(8,10,13,20000),(8,10,13,20000),(7,9,13,20000),(7,9,13,20000),(7,9,13,20000),(8,10,13,20000),(8,10,13,20000)],[(5,9,12,20000),(5,9,12,20000),(5,9,12,20000),(5,9,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(84259,[2832,2729,2745,2419,3146,2536,2501,1717,2762,2494,2648,2918,2922,2542,2473,2896,2513,3010,2419,2781,3133,2329,2232,2953,2618,2686,2198,3384,2219,2741,2275,2488]),(84340,[2309,2381,3892,2782,2859,3328,3988,3148,2008,1693,2727,2994,1852,2505,3084,3221,1744,2052,2125,4073,1639,3516,2957,3620,2042,2888,3004,2235,2508,1167,1572,2427]),(76420,[1950,1983,1980,1960,1752,1755,2523,2337,4243,2461,2369,3339,1151,3103,2440,3291,2996,2792,1816,3079,2724,2650,2387,921,1913,2757,1996,1999,3955,3107,1188,1503]),(76876,[2151,2661,1964,2261,1183,2138,3710,2456,4341,2523,3016,3208,1691,2045,1551,2774,2733,2427,1242,2558,3179,2951,2241,848,1672,2602,2174,2443,3522,3013,1790,1808]),(87476,[2269,2580,3433,2713,2726,3727,4575,3753,1978,2259,3140,2638,1849,2795,3459,2606,2311,2697,1718,2950,1378,3629,3140,3913,3130,2798,2499,2584,2444,2456,773,2556]),(76724,[2060,3665,1245,2726,3520,2210,2419,1123,2327,2065,2965,1347,2303,1979,2122,2540,2427,1782,3741,2157,754,2403,2944,2024,2380,2889,3379,3181,3195,2300,1635,2917]),(84419,[2463,4066,2188,2616,2880,2261,3003,3019,3080,3642,1393,2985,1501,2860,2555,2968,2435,2884,2540,2554,2842,1563,2113,2366,2894,2219,4816,1824,1262,2272,3148,3207]),(76367,[1891,2047,1832,2214,2248,1730,2565,2428,3770,3198,3790,3150,3006,2685,3278,1649,2102,2602,3178,2227,1847,1675,2420,2756,3372,1833,958,1521,1398,921,2592,3484]),(78887,[2194,1695,1698,2458,2213,4675,2309,1635,2823,4341,1944,1397,2240,2418,2280,1898,3177,1164,2487,3308,2769,3053,1818,3493,2167,2614,2051,2438,2374,2442,3595,1719]),(82093,[2249,1957,3348,2313,1464,1574,1694,3289,1980,4129,3111,1852,3800,1515,3045,1701,1551,2190,2389,3452,3313,2124,3304,1932,2828,2374,3664,3733,3239,2697,2027,2255]),(81711,[1400,2264,2903,1628,3228,1720,2804,3614,2468,2090,2545,2155,2095,2706,1956,3595,2240,915,2816,1151,3522,2479,3948,3189,2839,2870,1957,3035,2441,3179,3827,2132]),(78239,[2078,1918,3105,2022,1521,2092,1373,3090,1649,3018,2794,2013,3209,1593,2932,1282,1265,2719,2253,3167,3791,1943,2425,2056,3136,3310,3831,3215,3551,1875,1888,2125]),(78819,[2746,2537,3230,3673,771,1644,2942,1721,1230,2052,2798,2216,2537,4092,2437,2270,3188,3688,2555,1671,1965,1631,2046,3609,921,2817,2656,2377,3175,2518,3345,1761]),(74763,[2435,3939,365,1885,2610,2707,1966,1910,2332,1327,2835,1445,2608,1719,2432,2535,2480,1835,3639,2366,1127,2037,2882,2569,2166,2725,2662,3284,3268,2422,1426,2825])]
private def n1_1 : LNR := [(84196,[2808,2669,2590,2346,3388,2364,2187,2164,2442,2918,2695,3132,2740,2691,2510,3006,2599,3060,2107,2709,2623,2243,2122,2893,2506,3076,2171,2741,2815,2961,2163,2757]),(84848,[2484,2261,3817,2820,2055,3346,4027,2751,2621,2073,3101,3436,2195,2046,2946,2606,2256,1507,1287,3758,1121,3090,3543,4043,2308,1623,2707,2443,2807,2494,1630,3646]),(74530,[1389,2487,1338,2414,1780,1784,3642,2573,3983,2218,2143,3142,1199,2409,1566,2372,2081,3471,1580,2693,3184,3076,2464,1408,2448,2277,1813,2430,3522,2936,1694,1014]),(79458,[1736,2212,2098,2365,1666,2074,3636,2457,4471,2209,2202,3449,1055,2891,1614,1943,3600,2253,2253,3136,3432,2657,2418,1419,1982,2290,1921,3659,3522,3206,1727,1905]),(84137,[2424,2044,2555,3429,1943,2267,2307,3547,3079,2161,1702,2617,4088,2340,1158,3550,3246,2083,2150,2583,1544,3343,1490,1860,4155,3337,3086,2609,2337,2360,3444,3299]),(79858,[1942,3633,1251,2278,3239,3179,2320,2076,3317,1865,3406,1490,2860,2310,2517,2674,1912,2039,4460,1984,896,1599,2749,2155,2598,3032,3026,2524,3534,2531,1837,2625]),(87258,[1393,4189,2725,1471,2088,3217,3127,2462,2378,3597,1720,2731,1932,2845,2480,2803,2967,3658,3440,3301,3545,2224,2410,2313,2415,2186,3836,2308,1443,2504,3757,3793]),(78125,[3321,2496,1742,2566,2678,1051,3365,2095,2878,3332,2995,2250,3249,2733,3369,1854,2293,2259,2540,2292,3069,2749,2837,2273,2264,2646,873,1300,2095,20,2917,3724]),(80526,[3123,2541,3929,3258,1189,1522,3015,2592,2525,2331,2983,2203,3373,2926,1989,2316,3176,3219,3527,1792,2313,1492,2415,3810,602,2846,2685,1575,1991,3326,2741,1201]),(77475,[2059,1163,3278,1409,1991,1697,1681,2673,1572,3190,2497,2137,3685,2223,2796,879,1410,2698,2319,3205,3185,1958,3045,2023,2713,2550,4023,3385,3788,1995,1955,2293]),(78922,[1851,1731,2000,1475,2556,1806,1495,3260,2302,2038,2875,2223,1557,4141,2751,3842,2085,1643,2033,1239,2665,2641,3245,3709,2825,2067,2485,3108,2804,2387,3988,2095]),(82117,[2885,2091,1963,1706,1727,2346,1443,3608,1706,3473,2943,3229,3509,775,3804,1155,2901,2488,2324,2450,3148,2798,2456,2669,2413,2750,4471,3511,3506,1910,2321,1638]),(86840,[2870,3431,2355,1484,2220,2417,3556,2522,2779,3604,1480,2406,1391,2504,3232,3225,2196,4071,3362,3035,2682,2049,3193,2015,3164,2080,4003,2255,1319,3174,3297,3469])]
private def n1_2 : LNR := [(83795,[2722,3059,2083,2458,3098,2454,2516,2259,2440,2646,2618,2371,2836,2780,2904,2661,2937,2853,1794,2670,3102,3018,2173,2972,2953,2236,2638,3032,2342,2707,2137,2326]),(82238,[2146,2182,3434,2907,2653,3446,4277,3001,2695,1921,1994,3465,1390,1584,3600,2617,2055,1965,2654,2999,1442,2643,2227,4573,2440,2357,2461,2688,2543,1955,941,2983]),(74442,[1883,2587,1901,2068,1217,2037,3347,2372,4016,1622,2183,3498,1473,2284,2040,3050,3152,2636,2317,2975,2886,3667,2485,302,1602,2508,2446,3091,1919,1908,1871,1099]),(74418,[2448,2433,2898,1183,2611,4199,2101,1465,2498,3661,2199,2235,2681,3005,1797,1425,1351,1311,2684,2869,1887,2902,1422,2856,3151,2143,2179,1494,2487,2889,3327,627]),(87071,[1903,1771,3322,2847,2580,2601,1731,2840,3454,2268,2022,2870,4331,2460,1082,2744,3532,3357,2408,2391,1092,3814,2095,2667,3729,3130,3043,2661,3095,2195,3796,3240]),(82139,[2378,3727,878,2183,3851,2922,2253,1937,3086,1717,3183,1616,3479,2144,2429,2425,2631,2245,3982,2270,1274,2155,3686,2455,1820,3609,3346,1834,3461,2893,1665,2605]),(83578,[2271,3456,2652,2013,2260,2333,3541,1908,2511,3921,956,2350,1205,2803,2615,2902,1679,3955,3035,2817,2719,1615,2844,1810,2983,2320,4421,2398,1253,2591,3127,4314]),(75871,[3603,1901,3202,2429,2931,3781,2279,3025,1693,2220,2935,2561,2126,2136,752,2008,3025,3114,2343,1533,3294,1680,3130,1635,3234,610,2099,1832,2251,2230,1392,2887]),(81484,[2785,2113,2860,3390,1036,1556,3119,2206,1435,2098,3019,2442,2986,4418,2443,2073,3988,2942,3769,2461,2347,1873,2370,3543,1348,2344,2649,2278,2093,3387,2500,1613]),(82244,[2320,3268,3026,4029,3055,2330,1302,3228,2240,1865,2840,2640,1204,2007,3376,1228,1834,3228,2612,2211,2972,4013,2084,2127,1558,2896,1658,2130,2491,3567,3711,3194]),(75196,[2260,902,1290,1676,3366,939,1727,3703,1617,2241,2577,2315,1566,2998,2373,4212,1851,1460,2443,2008,2508,2470,3664,3219,2488,2385,2022,3216,1808,2281,3754,1857]),(80587,[3115,2729,1854,2262,2376,1627,3401,3094,2826,3324,3075,2058,3571,2915,3670,2238,2243,2244,2653,2279,3052,2252,2378,2126,2715,2743,511,1181,2631,498,3164,3782])]
private def n1_3 : LNR := [(81876,[2892,2700,2528,2570,3195,2436,2276,2397,2771,2976,2709,2792,3033,2823,2350,2962,2230,2886,2590,2777,2778,2566,1710,2592,2190,1980,2214,2983,1984,2399,2113,2474]),(83591,[2264,2934,4236,2413,2112,3442,3882,3145,2061,3002,2528,2940,1306,2426,3267,3220,2555,1784,2304,3970,611,2971,2622,3573,2776,2294,1609,2740,2840,1713,1470,2581]),(81950,[1485,2252,2035,2567,2915,1968,3004,2421,3423,3137,3870,2327,3471,2806,3232,1396,3080,2387,2252,2595,3014,1684,3191,2848,2763,2947,902,1515,2248,1184,3585,3446]),(78951,[3071,1989,1776,1834,2730,4086,2095,1247,2534,3999,1522,1974,2485,3240,2517,1433,2020,1672,2322,2383,2658,3761,2653,3551,2644,2654,2600,1373,2582,3083,2991,1472]),(81390,[1288,1421,3042,3726,2921,1923,2365,1689,2564,2430,907,2838,3954,2058,1967,2956,3150,2940,2232,1503,1169,3914,2261,2169,3460,2541,3261,3029,2726,2101,3332,3553]),(77505,[2726,4170,1194,3310,2972,2116,1710,2300,2502,1768,2832,2022,2998,2357,868,2501,2399,956,3899,2762,1384,1349,3193,2469,2296,3274,3342,2232,2792,2641,1331,2840]),(78108,[1510,2616,2975,2821,3504,2776,1370,3629,1643,1588,2992,2304,1772,2699,3630,1475,2523,2374,2169,2424,2351,3276,1544,939,1825,3349,1791,2121,1564,4262,2939,3353]),(77637,[3691,1639,2599,2473,3304,3888,2105,2910,1942,1556,2687,3138,2409,1808,2016,2448,3808,2711,1861,1883,3194,1539,3637,1611,2651,381,2434,1300,2745,2465,2311,2493]),(77590,[4028,1887,3160,3079,3277,3642,2425,3069,1937,2177,2153,1985,1677,2440,2000,2441,3573,3167,2036,1371,3014,1667,3542,1303,2776,1473,2300,1823,2544,1490,1854,2280]),(78376,[2626,3510,3171,3023,2520,1850,512,2811,2364,1385,2298,1908,1134,2159,4026,1802,2616,2498,2137,2918,2845,3745,1621,2016,2040,2803,1637,2114,2383,3847,2773,3284]),(75164,[3416,2671,1941,2271,1917,4102,2138,1430,2576,3794,1536,1942,2922,2455,2141,1547,1708,946,1803,2423,2270,3540,2418,2899,2710,3113,2266,1581,1462,2817,3289,1120])]
private def n1_4 : LNR := [(84207,[2731,2440,2627,2745,2910,2642,2324,2295,2925,3169,3000,2615,3151,2586,2749,2958,2948,2429,1851,2909,2574,2155,2726,2300,2299,2856,2430,2902,1801,2848,2529,2783]),(86002,[2651,3433,2478,1122,2711,2431,2963,2691,2919,3273,1863,2033,1872,3035,2589,2479,2362,4138,2764,2592,3394,2848,2751,2650,2051,2478,5046,1420,1758,2417,3073,3717]),(73050,[2086,2019,1526,2299,3059,729,3105,1389,2679,2565,2438,2619,2527,2059,2925,938,2491,2206,2158,2314,2535,2218,2485,3243,2794,2762,1126,1929,2352,643,2760,4072]),(75340,[2985,2462,2440,3016,3371,3475,1916,1614,3554,2975,1060,2254,2539,2767,2516,1399,1727,586,2341,2673,2853,2488,1893,3138,3065,2387,3454,1043,1902,2270,2571,606]),(84918,[1780,1221,2770,3122,2217,2361,1582,2889,3230,2609,2183,3467,3933,1941,1220,3491,2713,3669,3522,2543,1403,3550,1366,2773,3963,2785,2502,1897,3032,2675,3161,3348]),(79052,[2265,1364,1946,1693,3548,1539,2435,3138,1974,2062,2716,2541,1691,2678,2750,4518,1561,1379,2773,1566,3155,2390,3337,3162,2292,1514,2344,3314,2325,2934,4359,1789]),(79122,[2545,2817,3294,3796,2975,2467,1361,3086,2282,2515,3333,2103,1370,2194,3053,871,1257,2967,2791,2103,2518,4115,1849,1745,1202,2257,1314,2651,2033,3778,3379,3101]),(78208,[3209,2564,3010,3309,770,1139,3019,1866,1204,1388,2555,2450,3025,3409,2388,2442,3478,2958,3073,2675,2537,1495,2658,3765,1492,2814,2486,1730,1908,3718,2445,1229]),(77046,[3394,1735,2673,3260,2522,3981,1265,2372,1335,2179,2841,2887,1344,2192,1424,2832,3073,3473,2380,1882,3366,1394,4033,1679,3388,1640,2146,1537,2745,1806,1281,2987]),(85001,[2006,1878,2866,3438,2099,2094,2459,2963,3070,1811,1592,1407,4057,1994,1609,3272,2997,3126,2215,2227,2011,3989,1872,2597,4687,2754,2496,2532,3054,3232,3242,3355])]
private def n1_5 : LNR := [(83097,[3093,2907,2704,2597,2906,2345,2418,2104,2703,3030,2741,3062,2769,2636,2124,2829,2054,2683,2320,2703,2879,2346,2300,2615,2406,2664,2101,3343,1951,2783,2169,2812]),(83527,[1716,2679,3746,2609,2165,3755,4000,4331,2278,2476,2236,3295,2122,2427,2887,2971,1605,1974,2099,2949,1181,2586,3157,3763,1940,2992,2163,2594,2503,1873,1588,2867]),(77784,[1827,2255,1504,2301,1571,1709,3074,2722,3859,2281,2066,3787,1412,3134,1495,1681,2557,3220,2485,3739,3112,3202,3139,1164,1990,2529,1907,2520,3635,2797,1899,1211]),(79287,[1837,1984,1135,2505,1670,2004,3400,2213,4069,2430,1965,3647,1938,3299,2918,2870,3325,2573,2445,2857,2992,3244,2653,1126,1580,1844,2145,2385,3474,3814,1067,1879]),(82775,[2750,3361,1397,3155,3301,3275,1462,1478,2585,1998,3152,2006,2217,2349,1827,2839,2558,1876,4062,2360,1386,1915,4207,2381,2195,3800,3216,2753,3906,2110,1936,2962]),(90149,[2183,3471,2467,2240,2351,3244,3201,2465,2760,3952,1548,2546,1528,3832,3070,2659,2421,4102,2959,1913,2886,1820,2873,2292,3089,2598,4193,2078,2660,3032,3789,3927]),(81078,[2156,2060,2615,2542,1293,2674,1945,3189,1511,3295,2627,2065,3633,1608,3575,1765,2059,2143,2504,2944,3979,1812,2174,2039,2735,2507,3685,4127,3709,1617,2095,2396]),(75853,[2360,1176,1377,1374,3233,1539,2522,3389,1636,1910,2841,2214,1548,2694,2637,4650,2051,1744,2459,1701,2592,2728,2965,2874,2278,1862,2282,3578,1663,2190,4189,1597]),(81212,[2386,1224,3524,1941,2116,1890,2139,2868,2113,3388,2758,2272,3040,1377,3838,1888,2383,2002,2794,2215,3897,1773,2330,2190,3006,3063,4101,3573,3578,2336,1248,1961])]
private def n1_6 : LNR := [(83143,[2664,2620,2377,2246,3056,2686,2155,2388,2695,2670,2589,2817,3258,2846,2885,2949,2184,3255,2234,2609,2886,2239,2345,2704,2219,2613,2027,3109,2088,2878,2188,2664]),(81328,[2095,2197,3018,2335,2263,3691,3919,3988,952,2242,2369,3513,2332,2497,2518,2738,1532,1967,2172,3658,1445,3161,2886,3772,1323,2514,2181,2360,2824,1818,1641,3407]),(78291,[1894,2851,1639,2020,2578,1282,3402,2830,4062,2506,1994,3443,1966,2119,1551,2662,2468,2593,1992,3313,3187,3602,2946,1283,1847,1466,1941,2223,3667,3689,2154,1121]),(86028,[2720,1678,2759,3319,1844,2911,2528,3005,3003,1456,1477,2906,3828,2976,1540,2974,3307,3030,2617,1993,1584,3998,1314,2065,3405,2951,2910,3689,3036,2168,3596,3441]),(82046,[2870,4204,1123,2425,3195,2735,2129,1866,2443,1624,3237,2193,2877,2141,2897,2506,2403,2472,4199,1676,1010,2784,3810,1864,2461,2973,3530,2966,3368,2419,1471,2175]),(79208,[3074,1844,2774,2865,1302,1658,3372,1962,1449,2275,2575,2301,2926,3201,2847,1951,4106,3227,3530,2706,1573,1361,2468,3292,1409,2338,2686,2520,1805,3471,3048,1292]),(85714,[2404,1734,2898,2788,2341,2488,3027,2907,1473,3346,2967,2494,3683,1120,4014,2189,2432,2124,2807,3042,4276,1655,1935,1837,3147,2663,3715,3205,4172,2149,2851,1831]),(79365,[1913,2256,3226,1676,2576,1663,1797,1878,2223,934,2780,2550,1749,3529,2756,4169,2379,1101,2780,1997,3778,3117,3622,3056,2382,2098,2716,2935,2134,2021,3576,1998])]
private def n1_7 : LNR := [(84297,[3159,2783,2477,2431,3348,2265,2621,2430,2677,2552,2309,2743,2862,2625,2703,2232,2644,2670,2069,2805,2805,2198,2396,3031,2307,2355,1980,3207,2942,2856,3045,2770]),(87331,[2157,2523,3405,3812,3135,3186,4075,4194,2238,2976,2460,2508,2503,2144,3392,3127,1638,2295,1800,3625,1562,3701,3922,3724,2012,2363,2415,2508,2239,2241,1156,2295]),(75932,[3427,2365,1577,1500,2238,4124,2122,1627,2281,3624,1595,2778,2175,2335,2507,1266,2588,1041,2123,2019,2382,3460,1865,3084,3390,3496,2561,2043,1915,2495,3161,768]),(83279,[2715,1454,2518,3462,2117,2692,2098,3184,2742,1587,566,3100,4209,1935,1955,3491,3172,3164,3163,1765,1705,3777,2056,2004,3137,2896,2461,3044,2241,2531,3066,3272]),(77900,[3826,1988,2836,2785,2858,3575,2112,2226,1151,2441,2637,2960,1886,1379,1960,2918,3773,2942,2504,1560,3532,1912,3317,1456,3638,955,1620,1615,2898,2269,1767,2604]),(80497,[3642,2818,3655,3215,754,997,3333,1766,1745,2048,3226,2134,3281,3059,2554,2512,3107,2820,3016,2312,2303,2253,2181,3692,2016,2409,2887,1831,1444,3972,2515,1000]),(74780,[1982,2756,3763,2969,3059,2344,1136,3099,2069,2001,2744,1947,578,2695,3303,1524,2694,2333,1977,2231,1906,2956,1137,1103,1991,3448,1488,2206,1778,3764,2506,3293])]
private def n1_8 : LNR := [(81987,[2890,2554,3283,2638,2883,2482,2696,2367,3195,2712,2362,2309,2881,2612,2350,2840,2590,2796,2334,1798,2698,1867,2284,2670,2088,3043,2247,2886,2381,2762,2380,2109]),(79217,[3232,2493,1940,1926,2399,1322,3219,2474,3223,2876,2928,2558,3667,3388,3616,1588,2166,1846,2772,2390,2396,2273,3146,2265,2548,2684,492,1582,2587,282,3173,3766]),(74898,[2668,3110,2323,1920,2175,4293,1810,1205,2121,3442,1182,2066,2756,3173,2586,1968,2294,1167,2080,2801,2162,3380,1853,2656,3154,2961,1883,1145,2272,2464,3343,485]),(79315,[2771,2556,2549,3592,2637,3043,1796,3066,2274,1492,3116,2203,1392,2383,4111,1236,1669,2290,2127,2133,2580,2952,1443,1338,2127,2923,1737,3095,1653,4108,3263,3660]),(74417,[3155,2172,2551,1884,2920,3266,2393,2823,1232,1973,2890,2834,2248,2157,1541,2129,3222,2712,2219,711,3733,1856,2633,2025,3985,880,2038,1281,2047,2731,1106,3070]),(77785,[3387,1900,3392,2229,2556,4098,2244,2229,2348,1888,3574,2967,1849,1330,1343,2043,3922,2608,1011,1904,2872,1579,3670,2169,2722,814,2789,1555,2818,1968,2632,3375])]
private def n1_9 : LNR := [(80247,[2213,3483,2128,2545,2507,2567,2148,2354,2622,2291,2456,2695,2924,2461,2452,2736,2466,2937,1671,2519,2818,1890,2337,2973,2647,2558,2217,3058,2126,2488,2451,2509]),(81139,[2724,1859,2566,2422,2032,3524,3743,3953,2105,1698,2312,2509,1752,1823,3456,3004,1539,2839,1819,3744,1033,2720,2845,4395,2473,2398,2554,1954,2569,2477,1432,2866]),(80882,[2510,3770,1113,2467,3038,3111,2740,1611,2295,1830,3760,1152,2613,2030,2260,3062,2573,1628,4021,1826,1614,2568,2421,2234,2421,3313,3490,2725,3494,2677,1248,3267]),(88643,[2301,3713,2991,1545,2610,2576,3491,2310,3149,3479,1586,2463,1085,2969,2381,3065,2832,3881,3503,3264,3532,2742,2725,2057,2652,2758,4594,2119,1244,1921,3398,3707]),(76395,[1316,1678,3440,2967,2308,1595,1960,1684,1376,3764,2113,2803,3349,1208,3635,1753,1673,2617,2285,2212,2765,1895,2611,1545,2708,2550,4084,3229,3448,1699,2024,2101])]
private def n1_10 : LNR := [(84814,[3140,3221,2644,2567,2693,2454,2053,2375,2717,2429,2432,2396,2652,2522,2721,2954,2656,2908,2452,3167,3296,2353,2413,3074,2707,2462,2037,3248,2689,2389,2474,2519]),(81207,[2663,1355,2995,2654,1707,2202,1787,2393,3606,1264,2071,2551,3406,1629,1720,3555,3492,2994,2858,2578,1737,4352,1564,2027,3535,3051,3453,2697,1489,1638,3065,3119]),(79914,[2699,4007,1550,2284,3258,2502,2789,1179,1953,1769,3840,2179,2857,2282,1786,3385,1782,1869,3786,2709,732,1800,2243,1352,2564,3509,2860,2829,3669,2904,2173,2814]),(74160,[2450,3015,2240,3907,1249,1085,2880,2464,1157,1988,2179,2531,2938,3026,1528,2135,3590,2340,2650,2470,2673,1297,1463,3803,1297,2236,3079,1535,1684,3145,2091,2035])]
private def n1_11 : LNR := [(82153,[2599,3089,2809,2275,3310,2573,2533,2316,2421,2669,2869,2860,3083,2683,2210,2897,2265,3176,1993,2416,2588,2326,1782,2641,2326,2351,2490,3057,2241,2556,2463,2286]),(84762,[2267,2953,3723,3710,3354,2653,3612,3618,2387,2308,2149,3901,1827,2731,2612,2084,1830,1094,2490,3718,1278,2683,3220,4133,3024,1836,2960,2552,2269,1924,1351,2511]),(81567,[3014,4183,1528,2852,2923,2626,1681,2347,2795,2428,3756,1335,2814,2267,1687,2995,2119,1859,4203,2501,917,2182,3513,1808,1914,2902,2979,2768,3560,2634,1889,2588])]
private def n1_12 : LNR := [(80469,[2821,2229,2781,2003,2953,2987,2069,2625,3212,2393,2616,1949,2873,3024,2406,2242,2296,2861,2572,3042,2480,1987,2012,2795,2425,2259,2371,2842,2389,2368,2370,2217]),(89448,[2263,1702,3262,3043,1848,3252,2320,3514,3425,1954,1551,3122,4286,2047,1376,3083,3174,2916,3495,1877,1902,3174,2717,2289,3689,3995,2315,3173,2472,3081,3572,3559])]
private def n1_13 : LNR := [(83748,[2554,2412,2258,2646,2967,2859,2350,1959,2331,2587,3193,2627,2775,3094,2304,2670,2409,3242,2142,3166,2945,2279,2300,2691,2754,3038,2370,3075,2271,2529,2401,2550])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2523 203696928 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2523 203696928 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2523 203696928 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,4,5,6,8,9,10,11,12,15,16,20]
private def cSh2 : LNN := [[11,0,1,0,2,3,5,6,7,8,9,7,11,2],[0,11,0,1,6,2,4,5,11,7,8,8,7,3],[1,0,11,1,5,6,3,4,10,11,7,9,8,4],[0,1,1,11,3,4,6,2,8,9,10,11,10,6],[2,6,5,3,11,0,1,0,2,3,4,7,8,7],[3,2,6,4,0,11,1,1,6,2,3,11,7,8],[5,4,3,6,1,1,11,0,4,5,6,9,10,10],[6,5,4,2,0,1,0,11,3,4,5,8,9,11],[7,11,10,8,2,6,4,3,11,0,1,2,3,7],[8,7,11,9,3,2,5,4,0,11,0,6,2,11],[9,8,7,10,4,3,6,5,1,0,11,5,6,10],[7,8,9,11,7,11,9,8,2,6,5,11,0,2],[11,7,8,10,8,7,10,9,3,2,6,0,11,6],[2,3,4,6,7,8,10,11,7,11,10,2,6,11]]
private def cU2 : LU1 := [[(2,4,6,20000),(2,8,10,20000),(2,8,10,20000),(2,4,6,20000),(2,4,6,20000),(2,4,6,20000),(6,10,11,20000),(6,10,11,20000),(2,8,10,20000),(2,8,10,20000),(2,10,11,20000),(2,10,11,20000),(6,10,11,20000),(2,10,11,20000),(2,10,11,20000),(6,10,11,20000)],[(3,5,7,20000),(3,8,10,20000),(3,8,10,20000),(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(7,8,13,20000),(7,8,13,20000),(7,10,11,20000),(7,10,11,20000),(3,8,10,20000),(3,8,10,20000),(7,10,11,20000),(7,10,11,20000),(7,8,13,20000),(7,8,13,20000)],[(3,8,10,20000),(3,8,10,20000),(4,6,9,20000),(6,8,12,20000),(6,8,12,20000),(4,6,9,20000),(4,10,13,20000),(6,8,13,20000),(7,9,13,20000),(4,10,13,20000),(7,9,13,20000),(6,8,13,20000),(4,6,9,20000),(4,10,11,20000),(4,10,11,20000),(4,6,9,20000),(4,10,13,20000),(4,10,11,20000),(8,10,13,20000),(8,10,13,20000),(4,10,11,20000),(4,10,13,20000),(7,11,12,20000),(3,8,12,20000),(3,8,12,20000),(7,11,12,20000),(7,11,12,20000),(6,11,11,20000),(3,9,11,20000),(3,9,11,20000),(6,11,11,20000),(7,11,12,20000),(3,8,10,20000),(3,8,10,20000),(6,8,12,20000),(6,8,13,20000),(8,10,13,20000),(3,8,12,20000),(8,10,13,20000),(3,8,12,20000),(6,8,13,20000),(6,8,12,20000),(7,9,13,20000),(3,9,11,20000),(3,9,11,20000),(7,9,13,20000)],[(5,7,9,20000),(7,9,12,20000),(7,9,12,20000),(5,7,9,20000),(5,7,9,20000),(5,7,9,20000),(7,9,12,20000),(7,9,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(262329,[7984,7630,9234,10109,10963,9485,9667,12803,13321,6974,8554,10392,9477,11026,8712,10441,13022,9783,11341,9869,10323,9345,10888,9593,9876,11517]),(247602,[15383,13476,11408,13366,12705,8729,5224,6850,11542,5588,13502,7325,11396,12946,6202,9920,5933,7355,11375,4011,10264,5444,14608,8871,7032,7147]),(229630,[13909,3451,5314,8123,8376,13763,12081,10347,6279,14226,9215,6741,7604,15853,8071,6922,11314,4980,4892,6056,5491,10546,8346,4935,9571,13224]),(256425,[14384,14693,15172,13641,11639,8233,7489,8500,12638,8682,11837,8093,10808,12481,7635,10190,6870,7865,10876,4965,9828,4754,15746,6872,5923,6611]),(239491,[7526,5410,9545,7167,8654,10444,12174,5117,8036,11734,10024,5454,13971,6210,4045,15901,11808,6862,10242,12337,15806,10210,9472,10267,5753,5322]),(239160,[6010,12481,15641,9603,5207,8043,7888,10176,9000,7344,11383,6885,5583,12067,3278,7564,10466,10692,3275,12972,7215,12263,7254,14485,13591,8794]),(257778,[12798,15063,5881,2165,12185,8420,6051,14584,11897,9070,10647,7049,10973,8534,14537,13731,8729,14061,5097,12332,10121,11376,8987,4569,10817,8104]),(250461,[13379,5873,12973,5363,10239,7386,11672,5532,10296,7800,3284,14305,6279,6002,11387,11599,3275,12083,8327,7410,11948,13324,12780,13743,8658,15544]),(240648,[5406,14146,7548,4178,10221,10884,7752,3550,10088,14318,8824,16331,8942,11569,6398,4510,12630,13591,14509,7664,8667,5434,6864,8210,9532,8882]),(258319,[11908,9805,12747,16413,12429,9541,8249,2897,8629,6103,10414,10043,11836,6862,14438,7881,15046,10235,11138,12335,7430,12205,3162,4321,10203,12049]),(231116,[6308,11356,4491,14412,8351,12733,10281,12988,6712,6999,6811,8292,7889,2865,8911,6841,3333,6504,16282,11752,5983,13846,12566,6607,11705,6298]),(214110,[4553,11481,7683,4304,8158,7920,8904,7640,10300,11824,8467,15060,8546,7627,9003,3905,11391,12354,11368,1921,10361,3701,4228,10164,8345,4902]),(287027,[9464,13101,10619,9773,8450,14126,10208,14228,9565,13330,14777,5579,15636,7230,10835,8090,10458,11708,11896,4500,10942,13328,9173,15208,8326,16477]),(249146,[7631,7130,8523,8907,9261,8218,13039,4058,11532,14327,10225,6147,12104,5522,6774,16520,13564,6615,10402,12230,12353,12632,10634,10683,5541,4574])]
private def n2_1 : LNR := [(256638,[8641,9060,9443,11036,10069,8528,9129,13181,10092,7371,8444,9619,7134,9371,9402,11951,13391,9558,10149,8798,10984,8567,10719,10125,9517,12359]),(258906,[15486,12833,13963,12768,15324,7297,8030,8394,11566,8122,14382,7538,9580,13622,5230,6028,7131,7084,10525,8234,11735,6163,16428,8076,4885,8482]),(230945,[11071,1931,5352,12267,7093,11478,12912,9793,7955,14517,7652,7282,9189,15878,8522,10142,6984,11137,6558,4554,7405,9313,7137,3520,9178,12125]),(251833,[15386,6097,13677,4413,10087,7370,11051,4639,9960,8621,6626,12539,7491,5462,10116,10900,4903,9812,9832,9790,8151,10527,11699,13467,12583,16634]),(255740,[6503,7907,10031,9472,9795,8130,14656,4568,12887,14645,10061,5824,11996,6155,6047,14957,12832,6587,9253,14654,14278,10552,11855,9516,5984,6595]),(254797,[6904,8398,13545,8994,12574,13665,8292,12315,7447,11374,7992,9280,8281,15011,15616,12605,5693,4034,11731,14218,8055,6318,5188,13463,5880,7924]),(253847,[11851,11088,8507,528,12593,6861,5731,13850,10021,8483,10332,6799,11891,8816,13208,12908,9403,16696,8891,12866,9609,12818,9705,2707,10778,6907]),(291397,[8541,12793,8612,10638,10881,14203,8880,11253,10101,13392,15909,2975,13680,8751,11884,8496,9329,13883,13259,5532,11947,13969,9252,17060,10005,16172]),(231634,[6829,12725,6702,5448,8616,10020,6864,7317,9307,14745,12361,15896,5474,6574,7416,5489,11249,13737,12401,7693,9909,2840,6381,8911,7733,8997]),(255104,[12791,9077,15700,15049,9088,13292,8484,5110,8754,6494,10723,11140,11322,5263,14382,5797,16420,8346,7798,10403,9542,12352,3958,4697,8862,10260]),(268834,[10160,11217,13435,14226,12677,16423,10835,3730,5863,3645,11764,12594,11866,8293,12321,9049,14015,10968,6918,12277,12651,9905,4858,3768,13414,11962]),(228009,[7712,14957,6088,4688,9615,6604,11273,6763,8338,13237,9208,14037,6214,9584,8359,4402,12752,12399,12749,7024,9201,3755,4136,10194,6399,8321]),(238268,[7799,11465,13602,10459,6207,7017,7843,11460,12645,7473,10679,7571,8475,12076,2448,7317,9235,10818,3752,12479,5430,12085,4428,14060,14351,7094])]
private def n2_2 : LNR := [(251880,[8297,10090,11174,10865,9442,9134,8942,11370,10281,9301,5262,9421,8506,9048,10702,10535,12128,11186,9608,9476,8540,9477,11831,8793,6732,11739]),(230771,[8023,3378,4040,12143,8467,13881,13563,11627,10384,11491,10783,8184,9730,13449,7586,9831,7055,9112,875,3732,7485,5861,9127,5410,11805,13749]),(256561,[12989,13431,4872,872,14041,7070,6580,14843,10579,9802,11169,8284,10806,8415,15030,11853,8946,13629,3442,12812,11710,14127,10068,4861,10062,6268]),(265116,[16542,7544,12752,4738,9736,11500,13202,4126,14552,9644,4229,12821,8742,6205,9114,12007,3120,11796,12055,9871,7740,11067,11856,12304,14528,13325]),(239751,[5592,10439,16043,7922,3202,6803,11816,8005,8190,4010,11623,7437,7114,15373,4024,8718,10211,14996,7089,12323,6351,14333,7033,12782,12114,6208]),(266234,[8560,8243,13004,13276,12501,8774,8849,14890,10142,11214,8401,11599,9988,14055,15044,17061,3658,6715,13882,11477,8004,4490,2036,13637,9644,7090]),(279011,[14056,6545,6937,13927,8744,8390,8734,9881,3609,12051,6926,12648,16254,11577,13568,5368,13590,13235,8611,13264,11147,6987,17195,16719,14393,4655]),(292513,[6960,12571,12385,10805,12812,13418,7586,13605,9549,16645,12927,4731,15368,6636,8875,8529,9429,12192,13466,4111,11559,16714,9144,16099,11076,15321]),(243660,[5464,13818,6492,3636,9562,10407,6300,5366,10762,15734,11283,18309,7648,9078,6258,6954,14021,13615,14325,7465,10373,3898,6029,8354,9143,9366]),(223992,[4592,11824,2491,13440,8869,9783,10269,11850,6431,5549,8618,8485,7391,3973,8299,5221,1895,4303,15969,12580,8123,13200,13059,6443,12221,9114]),(262733,[12173,9780,13617,17150,8343,12788,10266,6020,9788,7389,13436,13900,8958,4876,14961,6590,13539,10200,7034,10490,13745,12817,2328,4458,8486,9601]),(275998,[4944,9950,14934,9240,13999,14475,10247,13128,9709,11873,10668,13218,8935,15824,17974,13017,5974,3058,10646,12805,9007,6575,7199,13681,7559,7359])]
private def n2_3 : LNR := [(260274,[9328,7811,9215,9741,10442,9088,9513,13055,12331,6652,8555,11115,10405,10859,8877,10588,13553,9281,12320,8673,9306,10631,9710,9806,9491,9928]),(238874,[8418,11940,13920,10211,4139,4096,10086,10102,11171,8324,11112,6625,6245,14429,4036,6366,9845,11601,4997,14854,6264,13025,5443,12948,9814,8863]),(262830,[4646,8182,11324,10295,13069,13145,5123,11030,9023,9890,11623,13155,8986,15364,15247,15414,4020,7675,10017,14550,8376,7445,6653,13387,5270,9921]),(255765,[17277,4710,13624,4507,10298,10426,10745,7055,13239,9239,5232,13213,9213,4035,9902,9785,3786,10321,9710,9913,7020,11932,11830,14048,10816,13889]),(256143,[6470,8653,7909,9062,12351,8874,14955,3658,13223,14646,9801,4487,10823,5058,5648,17292,13703,6707,10048,13338,14085,10933,11204,11068,7048,5099]),(256987,[11877,9640,11823,17306,9735,12568,7029,3413,9629,6578,11211,12312,9680,6243,14878,7195,14590,9038,7236,11578,10950,12674,3869,5402,8336,12197]),(235177,[7123,12673,4518,11090,7387,11921,12344,11466,5000,7219,7836,9440,7929,6633,9852,4765,5115,3994,15164,13845,6991,13727,14216,5421,9399,10109]),(276167,[11113,5937,7354,12830,9716,8192,9005,10918,6486,13778,9167,10031,12549,10797,14392,3454,14563,13515,7658,13880,9971,8467,18975,16113,11692,5614]),(288248,[6915,13386,12437,10426,10953,9003,9076,14050,7710,15235,12828,5648,16784,8899,10996,9806,8241,10801,13392,4963,12013,15006,6806,13036,13241,16597]),(274198,[11379,7969,7102,13640,10094,8317,10322,10453,5650,10835,6074,13025,16472,11608,12816,5907,10889,12959,6970,12571,12967,7863,14522,15428,12998,5368]),(255951,[15172,7031,11677,4694,8469,6166,12622,5613,12242,8249,8045,13715,7829,5319,12165,11678,5632,9017,10056,8335,6937,10259,12367,14192,13451,15019])]
private def n2_4 : LNR := [(270412,[10056,9328,9265,10500,10264,10037,9084,12800,11684,8426,9275,11264,7965,10996,7887,11751,12701,9098,11993,10273,11953,10434,10424,9570,11927,11457]),(257047,[14206,14307,13009,13156,12202,8618,7026,6630,11739,7857,14896,9348,8129,12935,8392,9648,8414,7134,9185,3722,9879,7687,17677,8834,6060,6357]),(241714,[7787,3284,8537,10987,12548,9773,12709,9842,8565,16313,8595,8538,9685,14516,8323,9544,10335,8957,5675,4246,4206,11175,9856,3072,12051,12595]),(260643,[14698,15284,15198,12172,8985,10656,8376,7908,12587,8777,11154,9232,11206,12815,8075,10720,7545,8821,12040,3985,8011,8097,17591,6302,5244,5164]),(241090,[6105,6978,9110,6505,5685,11667,12563,5402,10791,11822,12278,5172,13605,5544,6801,15907,12174,5010,8143,13122,14340,7110,10981,9517,7547,7211]),(237020,[5047,11294,15821,8022,3272,8949,10319,10231,11403,5077,10483,7205,7602,13667,4701,6861,8856,12758,5482,12123,6722,12760,6586,12566,12240,6973]),(270633,[7533,9766,14134,11193,15812,12426,9294,12197,8892,12410,8793,10318,8993,15176,14995,12759,4410,4994,12190,15241,8039,5520,4967,13434,8649,8498]),(229966,[7206,13217,5049,5774,8337,11712,6886,6255,8183,13498,9426,16675,6584,8215,6105,8202,11314,14384,14180,7393,8555,3483,4969,9815,7236,7313]),(261474,[13349,9939,13460,15258,12769,11112,9647,5236,7803,5808,12916,11383,10329,4565,13959,7991,16583,8848,9068,11721,7775,11564,3827,6246,10896,9422]),(234647,[6610,13143,6480,5369,10803,10299,8053,7708,11680,14496,10008,14718,8300,7625,6017,4255,11495,12966,12810,8140,9523,1669,6069,9089,8331,8991])]
private def n2_5 : LNR := [(262542,[9627,10138,7382,10682,9019,10805,10031,12618,11600,7316,8208,9924,6657,10479,9522,12008,12778,9569,10818,9593,11391,9866,10845,9748,9952,11966]),(240632,[10052,1216,4829,12722,12414,10100,12931,7459,7868,14327,10027,8371,7763,16892,8344,9244,8261,11469,6674,5396,7046,12222,8266,4888,10800,11051]),(230437,[10373,1634,6112,10178,10034,10332,11744,9352,7558,14537,11288,7297,9389,15032,7777,10018,9903,5884,6983,3826,4054,10365,8085,3304,12698,12680]),(259592,[13725,6799,13726,6126,11196,9318,12405,5621,12044,8899,7602,13578,6113,2856,10983,11739,3950,10262,8872,8736,9077,8682,12000,13843,16055,15385]),(247102,[6791,7074,10611,8550,8716,8756,13523,6624,11947,14197,10369,6029,12293,3517,5791,16498,13445,4775,9551,11631,13757,9168,10583,10235,8676,3995]),(250064,[6662,10688,14872,8925,4216,9216,13021,11484,11690,5974,13075,9936,7013,13565,4347,7924,9865,14584,5291,11249,6987,13357,7204,13829,10480,4610]),(291240,[8948,14757,11363,9649,7991,11417,9881,13787,7240,14820,15892,7809,15940,8414,10120,9475,9749,9521,11844,6717,11781,13198,8848,13464,8979,19636]),(234151,[7123,15937,5687,6868,11745,8981,10124,7159,9556,14342,7882,14856,7097,7969,7060,6280,11752,13551,11365,7810,6477,3660,5928,10141,4942,9859]),(270674,[10855,9849,15400,15153,12242,14657,12211,5501,9090,5154,11233,11987,11340,6049,14047,8070,15977,11634,8948,11479,8371,10808,5447,4789,10052,10331])]
private def n2_6 : LNR := [(258065,[9683,7028,9552,10060,9693,10605,6798,13207,10431,8589,10181,10257,7023,9428,8144,10481,12993,9011,10431,9753,11971,9823,10891,10500,10893,10639]),(254897,[13209,14265,14690,12396,14258,8353,8113,9010,9056,7044,12572,8774,10455,11239,7541,11054,8966,7934,9946,2505,7615,6191,17626,9007,7629,5449]),(278986,[7370,9785,13602,10277,10460,12571,10831,12766,12970,12919,11375,10786,5629,15887,19426,11683,6210,5464,13084,14589,9348,7311,7872,11889,6470,8412]),(265497,[12602,14304,7922,3390,13467,8618,9489,15402,10504,8981,9795,7456,9426,8601,15027,10796,9073,15585,5482,13639,12310,11502,11527,2924,9868,7807]),(235979,[10646,6209,12986,3247,10675,7693,11457,5694,13018,7668,3086,12934,9037,5570,11745,6296,4171,7218,6395,5721,13390,9730,11944,13482,12822,13145]),(237640,[5284,12771,4350,14069,6660,12855,11187,13008,7905,6805,6948,10748,8030,4421,9645,7636,2584,7280,15617,10702,7274,14615,12777,5426,11635,7408]),(274430,[14495,9691,6132,13812,7084,8804,9394,9760,4190,12552,5187,12107,15539,13674,12348,7402,12102,11311,7723,13718,11203,5932,13096,15110,15228,6836]),(275698,[10992,8603,6331,13831,5107,7178,8221,10367,7498,12418,6690,13796,16915,12074,14343,6568,12792,13711,7725,13302,9153,8027,15984,14455,11628,7989])]
private def n2_7 : LNR := [(268666,[8966,9052,11339,10500,9233,11333,8316,13676,10796,11243,9901,11229,7141,9520,8823,9912,11727,9131,9907,10332,13003,9854,11964,9163,11854,10751]),(231465,[9086,11061,12485,8958,5212,8494,10584,11283,14638,6412,8695,6508,6464,12878,3287,4487,9380,11218,2518,12899,7025,12416,4865,15012,9200,6400]),(268939,[4417,6590,12732,9274,13480,13411,9812,11206,11530,9531,10817,14323,10637,17114,16589,11029,4314,6914,9899,13731,10683,8671,6420,13943,4222,7650]),(255229,[10826,13586,8183,3050,12336,10567,7481,11413,8428,5369,9113,4148,11657,11690,13947,11474,9053,16243,7019,14773,12044,7261,9940,1566,12383,11679]),(260320,[14011,8390,15275,16768,11611,11815,8399,5227,10007,6172,10941,11926,10993,5051,13903,4380,14168,9903,9190,11688,12756,13440,1965,4857,7655,9829]),(228882,[6207,11398,4140,11266,8423,10927,9691,12139,6019,5931,8496,9454,10628,5737,6962,5866,3193,4310,15436,15647,5614,12999,13458,5274,9537,10130]),(283145,[10084,12126,8542,9893,11763,15297,8953,11167,9226,13116,12232,2007,13855,8747,10561,6114,9462,12799,14732,5015,11781,15209,8178,17337,9490,15459])]
private def n2_8 : LNR := [(269133,[10433,9437,9112,9726,9118,9104,10390,12643,10682,7803,11087,12722,9465,11249,8506,12202,12164,9031,11751,8520,12126,11534,8789,9743,12246,9550]),(246441,[13235,16563,11553,13011,12527,7267,7065,6005,9420,6721,12495,9250,10504,13527,8112,12038,5975,6882,7985,2418,9464,8670,14792,8821,6091,6050]),(232793,[8987,1028,5170,13368,7756,11891,10501,11088,9593,15236,8234,8812,9956,15316,7666,9853,6943,9488,5778,5279,7410,9819,7679,3498,8682,13762]),(244405,[7498,8249,9944,7345,6751,8215,14882,6875,10392,12556,9919,4741,15633,5189,7153,17711,14434,6060,9933,12390,8693,7411,10168,8894,7147,6222]),(247080,[6547,12445,15117,11577,6325,7213,11601,10594,11378,7484,9922,7026,5706,12287,3578,7547,9522,12862,3693,13679,5408,12743,7510,14149,12171,8996]),(226046,[5696,10194,9006,3733,10368,8166,9828,8153,7321,12909,12105,15389,7239,7471,7169,4040,12119,13468,14506,7406,8242,3632,5807,8555,6142,7382])]
private def n2_9 : LNR := [(261621,[8925,8652,7890,10025,11292,8631,9398,11378,8821,6800,10681,10693,7471,11570,8385,12005,12729,9531,11075,9447,12059,10204,10179,10729,11188,11863]),(254064,[13394,15646,13344,13934,8502,6517,4638,7439,10212,8263,15236,9630,9988,12881,9031,12085,5423,7412,10350,4510,10832,5909,15306,6533,9912,7137]),(261683,[14489,7632,9214,7666,11477,7519,16183,6301,16625,6082,8579,13150,10311,5857,11252,9792,3643,9510,7452,8730,8450,8093,10691,13599,13436,15950]),(249502,[5516,8140,8460,9426,7619,8042,13934,4014,12924,14220,9357,4204,11915,6301,7943,15854,13165,6942,9836,13146,15128,9805,11280,9418,6648,6265]),(288056,[10556,13433,11557,11593,8831,11256,13182,14953,7612,14011,13051,4851,14567,8596,10215,10490,7606,13544,14640,5321,12267,12429,5448,13709,10050,14288])]
private def n2_10 : LNR := [(264683,[11952,11585,7827,10131,10493,10046,11156,11671,8768,8946,9274,10698,6177,10964,9219,11447,12897,7570,9191,9327,11172,10648,9954,10887,11213,11470]),(243629,[12349,11363,5667,2001,13506,8898,6121,13938,9822,7669,7231,5034,10114,9478,14541,12914,8663,16297,6847,11770,9753,11713,9184,3418,8500,6838]),(238213,[12282,4363,9355,4283,8240,5796,12267,4477,11193,5240,9748,12089,9142,4401,13855,12014,4442,9634,9034,6495,7973,7742,10541,14698,15272,13637]),(275876,[13489,8393,6174,14076,8981,6493,9481,11885,5391,12672,6901,15592,18149,10944,10504,6932,10197,12767,6352,14934,11624,8786,13496,14142,10249,7272])]
private def n2_11 : LNR := [(263898,[11577,9922,9041,9808,7344,8562,11085,10886,10334,6812,10270,9146,8161,13086,9763,10465,12428,9937,12974,9550,11568,10332,9318,10988,11118,9423]),(247594,[13379,12354,14242,12908,11938,5629,4102,8113,9519,7943,14435,9966,9703,12517,5718,10302,5780,7985,9093,5470,12578,6380,16639,7370,4499,9032]),(236405,[6775,8891,8297,7565,7007,8354,11086,2814,10906,13001,8028,3858,12855,5854,7112,16372,13997,4531,10021,13165,11580,10319,10588,10920,5675,6834])]
private def n2_12 : LNR := [(265434,[9428,9560,8570,10675,9377,9264,9834,12461,11387,6513,8298,11959,9483,11272,8704,13039,12536,10796,12150,8734,10906,10493,9646,9600,10053,10696]),(262803,[14015,6807,12351,5293,8691,6549,13453,5221,14491,8791,8792,14976,8659,6187,12305,10229,3847,8854,10742,9334,8775,10659,11926,12422,13816,15618])]
private def n2_13 : LNR := [(263235,[9740,8907,7667,9995,10179,8676,10430,12602,11688,6239,10248,10708,8937,11775,8700,10936,12978,9055,11511,10147,11322,9670,10066,10106,8850,12103])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 67108864 9818 2506221224 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 67108864 9818 2506221224 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 67108864 9818 2506221224 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,3,4,5,7,8,9,10,11,12,15,20]
private def cSh3 : LNN := [[11,0,1,1,0,2,4,5,6,7,8,9,7,2],[0,11,0,1,1,6,3,4,5,11,7,8,8,3],[1,0,11,0,1,5,2,3,4,10,11,7,9,4],[1,1,0,11,0,4,6,2,3,9,10,11,10,5],[0,1,1,0,11,3,5,6,2,8,9,10,11,6],[2,6,5,4,3,11,1,1,0,2,3,4,7,7],[4,3,2,6,5,1,11,0,1,5,6,2,10,9],[5,4,3,2,6,1,0,11,0,4,5,6,9,10],[6,5,4,3,2,0,1,0,11,3,4,5,8,11],[7,11,10,9,8,2,5,4,3,11,0,1,2,7],[8,7,11,10,9,3,6,5,4,0,11,0,6,11],[9,8,7,11,10,4,2,6,5,1,0,11,5,10],[7,8,9,10,11,7,10,9,8,2,6,5,11,2],[2,3,4,5,6,7,9,10,11,7,11,10,2,11]]
private def cU3 : LU1 := [[(2,9,11,20000),(3,9,11,20000),(2,9,11,20000),(3,9,11,20000),(8,10,12,20000),(8,10,12,20000),(2,9,11,20000),(2,9,11,20000),(1,10,12,20000),(2,11,12,20000),(2,11,12,20000),(1,10,12,20000),(8,10,12,20000),(1,10,12,20000),(1,10,12,20000),(8,10,12,20000),(3,9,11,20000),(3,9,11,20000),(2,11,12,20000),(2,11,12,20000)],[(4,9,11,20000),(3,9,11,20000),(3,9,11,20000),(4,9,11,20000),(5,10,13,20000),(8,9,13,20000),(5,10,13,20000),(8,9,13,20000),(8,11,12,20000),(8,11,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,13,20000),(5,10,12,20000),(9,10,13,20000),(9,10,13,20000),(5,10,12,20000),(5,10,13,20000),(4,9,11,20000),(4,9,11,20000),(8,11,12,20000),(4,9,12,20000),(4,9,12,20000),(8,11,12,20000),(3,9,11,20000),(3,9,11,20000),(8,9,13,20000),(9,10,13,20000),(4,9,12,20000),(9,10,13,20000),(4,9,12,20000),(8,9,13,20000)],[(4,9,11,20000),(4,9,11,20000),(5,11,13,20000),(7,9,13,20000),(8,10,13,20000),(5,11,13,20000),(8,10,13,20000),(7,9,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(5,11,12,20000),(9,11,13,20000),(9,11,13,20000),(5,11,12,20000),(5,11,13,20000),(7,12,12,20000),(4,10,12,20000),(4,10,12,20000),(7,12,12,20000),(4,9,11,20000),(4,9,11,20000),(7,9,13,20000),(9,11,13,20000),(9,11,13,20000),(7,9,13,20000),(8,10,13,20000),(4,10,12,20000),(4,10,12,20000),(8,10,13,20000)],[(8,11,13,20000),(8,11,13,20000),(8,11,13,20000),(8,11,13,20000)],[(5,8,9,20000),(8,9,12,20000),(8,12,13,20000),(8,12,13,20000),(8,9,12,20000),(5,8,9,20000),(5,8,9,20000),(5,8,9,20000),(10,12,13,20000),(10,12,13,20000),(8,9,12,20000),(8,9,12,20000),(8,12,13,20000),(10,12,13,20000),(8,12,13,20000),(10,12,13,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(53174,[2000,2182,2194,2216,2346,2393,2301,1547,1501,1764,1908,1861,2298,1657,2005,1965,2054,1873,2635,2663,1929,1873,2085,1895,1811,2218]),(55058,[2338,1243,1972,1562,1491,3146,794,2151,2009,2545,3019,1361,1384,2364,2068,1302,2430,2649,2820,2505,1900,3056,1750,2354,2560,2285]),(44229,[2268,2122,1955,2027,1167,1967,1536,1083,2186,1933,1384,1597,1941,889,2398,1510,2173,2410,1145,1616,2314,1908,1465,1264,1618,353]),(44325,[1945,2104,1569,2072,1157,1609,1402,846,2127,1761,1887,1738,1556,1059,2601,2193,1772,2367,1447,1858,2377,2252,1440,1172,1521,493]),(53538,[2222,1049,2142,1435,1149,2968,864,2860,2209,2346,2537,1233,1249,2324,2125,1543,1995,2746,2846,2942,1970,2406,1874,2272,1952,2280]),(50764,[604,1895,1065,1390,2652,1656,2554,2643,2175,1914,1124,1115,2032,1299,2452,1955,2632,1693,1617,1930,1808,2704,1898,2511,3025,2421]),(53831,[3086,2111,1231,2709,3021,1516,1457,2108,2297,2394,2154,1808,1385,2586,1569,2448,2241,1390,940,3273,2323,1373,2293,1415,2499,2204]),(53560,[1151,3229,3439,2177,1737,1115,2126,2423,2429,2744,1675,2102,1803,2851,1426,1587,1772,2153,2360,2324,1302,2372,2256,1087,2163,1757]),(55479,[1582,2467,1929,1777,3064,2556,2284,1530,2364,2273,3050,1352,2803,3101,2429,1667,1949,2763,2067,1192,1947,839,2479,2819,2250,946]),(58487,[3375,2601,2898,1724,1853,1530,1658,2783,3007,1658,2172,1734,3546,1121,1931,2946,1328,1827,2119,2282,2190,2647,2217,2980,2269,2091]),(55460,[2652,2255,1236,2145,729,1704,3258,2028,840,3229,1769,2255,2196,2892,1654,2864,2764,2307,1885,2197,1953,2272,2288,3418,968,1702]),(53684,[1183,1375,2753,3070,1446,1989,1547,2130,2319,2364,2695,3297,1783,1298,2664,2022,2748,1067,2024,1696,1414,1038,2640,3006,2073,2043]),(55473,[2927,1283,3083,1705,2215,968,2005,1834,2445,1450,2591,1831,2997,1220,976,2468,1245,1999,1933,2069,2870,3040,2826,3065,2576,1852]),(52698,[702,2156,1436,1321,2362,1707,3004,2911,2075,2348,1517,1259,1712,826,2871,1933,2058,1957,1344,2233,2417,2329,2044,2302,3037,2837])]
private def n3_1 : LNR := [(52723,[1871,2230,2118,2340,1951,2138,2206,1520,1451,1873,2364,1976,2215,1872,2045,2397,1777,1981,2495,2634,1854,1774,1744,1704,1912,2281]),(53916,[2280,1077,2239,1435,1459,2443,980,2638,1687,2630,3147,1258,1181,2127,1915,1005,2349,2691,2992,2730,2504,2673,2069,2213,2048,2146]),(44841,[1909,2059,2071,2799,1298,2135,1666,1761,2343,1417,1461,1329,1410,907,2156,2037,1845,2585,931,1723,2517,2139,1478,1427,992,446]),(46647,[2069,2370,1588,2723,1516,1887,1384,1463,2335,1640,1256,1535,2236,902,2814,1394,2448,2606,1223,2075,2170,2438,1338,1518,1224,495]),(57077,[1728,2481,1749,2590,3137,2707,2404,1756,2236,2394,2951,2108,2506,2639,2227,1404,1257,3189,2252,1147,2316,1145,1811,2900,3018,1025]),(50795,[2199,2107,1732,1173,2146,1869,1952,2049,2247,1932,1651,2591,1672,1099,1372,1814,1815,3584,1871,1369,1968,1161,2476,1816,1279,3851]),(54500,[2938,1993,1514,2408,3288,1850,1710,1998,2497,1873,2151,1610,1426,2578,1491,2398,2802,1418,838,3390,2261,1312,2955,1437,2351,2013]),(48940,[1355,3075,2082,1927,1791,1339,1387,2271,2278,2811,1574,2343,1828,2857,1065,1647,803,1464,2255,1967,454,2895,2785,1112,2264,1311]),(51222,[2935,2762,1815,1710,1730,1761,2564,1444,2221,489,2043,2347,1158,3098,2564,767,1581,783,2219,1511,2642,2102,1422,2606,2127,2821]),(58391,[2724,2487,3358,1406,2242,1334,1494,2282,2863,1348,2116,1714,3397,1332,1535,3436,1400,1870,2021,2560,2340,2912,2425,3561,2257,1977]),(54325,[2597,2152,1289,1917,1329,1670,3158,2276,773,2883,1886,2377,2305,2725,1800,2261,2939,2406,1429,2225,1433,2437,2274,3236,905,1643]),(57116,[2713,2176,1540,2333,283,2043,3424,1994,1816,2999,1429,2027,2213,2933,2007,2824,3107,2569,2108,1843,1435,2064,2305,3095,1755,2081]),(51816,[2190,1535,1592,1294,2677,1723,2111,1385,2543,1396,1757,3123,1891,1596,1145,2047,2782,3603,2743,1026,1623,1928,1934,1497,1648,3027])]
private def n3_2 : LNR := [(54876,[2126,2391,2051,2011,1995,2379,2331,1438,1673,1856,2022,2133,2109,1854,2363,2288,1996,2217,2463,2755,2051,1821,2512,1858,1947,2236]),(53713,[2082,1078,2211,1667,1354,2468,730,2767,1988,2065,2473,1186,1414,2401,2226,1026,2042,3005,2945,3031,2168,2527,1583,2482,2192,2602]),(45498,[2442,2114,1674,2381,1502,1813,1687,1119,2531,2171,1669,1141,1702,691,2780,1954,1788,2315,1629,1397,2205,1951,1360,1553,1332,597]),(52482,[1916,2858,3521,1499,1567,1275,2506,2749,1978,2329,1554,2018,2206,3009,1609,1439,1897,2113,2300,1819,1064,1981,2562,610,2622,1481]),(52377,[485,1665,1116,1434,2476,1715,2971,2304,2327,1985,991,1189,1910,1588,2686,2302,2756,1826,1908,2070,1942,2574,2097,2421,3227,2412]),(48787,[1739,2027,1353,1487,2223,2408,1449,2189,2471,1538,1887,2871,1992,1315,638,2364,1702,3146,1652,1120,1194,1613,2092,1533,1390,3394]),(56784,[3167,2356,1330,3391,2972,1276,2101,2442,2111,2422,2627,2298,957,2215,1367,2264,2135,2040,1327,2674,3172,1712,2075,1140,3072,2141]),(54353,[1822,915,3216,1865,2408,2727,1782,1251,1600,2827,1619,2183,2670,3080,2834,2535,1818,1433,1232,1188,2772,2513,1925,1439,1700,2999]),(52484,[2298,3227,1723,2168,1839,1947,2265,1509,2409,294,2469,2202,991,3017,2413,1566,1870,848,2509,1300,2642,2781,948,2667,1687,2895]),(57714,[3049,2229,2885,1838,2116,1256,1449,2225,2724,1467,2384,1801,3484,1096,1577,3232,1328,1955,1754,2156,2266,3163,2678,3182,2509,1911]),(50712,[1082,760,2377,2951,1582,1700,1580,2479,2218,1492,2538,3682,1899,1580,2851,1912,2415,659,1645,2395,1152,965,2689,2554,1987,1568]),(54994,[3219,2183,1198,2905,2774,1614,1280,2175,2698,2745,1570,1420,1910,2707,1402,2599,3106,1196,1516,2850,2464,878,2218,1492,2584,2291])]
private def n3_3 : LNR := [(53140,[2061,2106,2054,2162,2298,2779,2256,1651,1498,1705,1810,2116,2226,1723,1800,1923,2138,1814,2489,2546,1858,2067,2221,1825,2073,1941]),(56105,[2370,1426,2315,1387,1640,2928,743,2705,2230,2672,2661,1552,1311,2485,2347,1400,2757,2832,2966,2773,2006,2636,1350,2431,2078,2104]),(53684,[2950,2147,1444,2652,2768,1585,1381,2025,2282,2715,2268,1456,1693,2323,1375,2190,2407,1438,994,2920,2498,1179,2583,1300,2612,2499]),(53770,[1566,2097,1637,1880,2889,2757,2124,1948,2363,1968,2613,1727,2836,3045,1997,1924,1269,2756,1913,1392,2077,823,2025,2813,2454,877]),(54444,[537,2394,1225,1309,2661,1670,2749,2605,2345,2416,1719,1725,1745,1072,2646,2363,2674,1673,2149,2089,2524,2694,1750,2151,3193,2366]),(51379,[2057,1641,1982,1154,2666,1589,2067,1400,2367,1399,1801,3004,1871,1846,1412,1953,2431,3608,1860,1452,1777,1653,2195,1608,1240,3346]),(53222,[1067,1872,2533,2922,1794,1726,1092,2030,1993,2244,2793,3248,2070,1455,2950,2053,2665,1128,2046,2016,1353,1203,2255,2926,1626,2162]),(54625,[2144,804,2649,2565,2668,2455,2196,1696,1681,2644,1749,1910,3095,3104,3035,2065,1837,1668,1375,1194,2186,3201,1326,1132,1496,2750]),(53014,[2977,3151,1857,1848,1318,2089,2719,1789,2744,616,2434,1876,1413,2570,2543,1189,1987,856,2321,1334,2496,2037,1528,2377,1996,2949]),(58051,[2213,1243,2135,2551,2452,2959,2315,2379,2154,2604,2227,2318,2572,2667,3385,2933,875,1913,1705,1541,2498,3067,2337,801,1491,2716]),(52118,[1316,2699,2842,1800,1375,1400,2496,2021,3044,3019,1441,2249,1535,2906,1466,1785,1088,1746,2894,2435,1140,1974,2638,1144,2073,1592])]
private def n3_4 : LNR := [(54615,[2168,1995,2257,1975,2386,2302,2618,1407,1801,1890,1917,2001,2106,1839,2243,2046,2160,1968,2544,2833,2092,1871,2231,1950,1937,2078]),(52674,[2282,2207,1240,1595,2569,1672,1517,2058,2230,1697,1628,3107,1817,1463,1716,2261,2110,3520,2534,1249,1644,1657,2992,1602,1164,3143]),(52477,[1142,3295,3376,1978,1925,1170,2262,2251,2437,2660,1573,2365,1792,2989,1440,1588,1605,2171,2394,2283,1035,2221,1755,964,2155,1651]),(52196,[1630,1849,1732,1906,2913,2329,2404,1984,1868,2104,2950,1413,2193,2763,2078,1659,837,2674,2288,993,2349,704,2475,2581,2572,948]),(52382,[226,2170,1417,1757,2061,1522,2581,2780,1854,1902,1585,790,2617,1084,2173,2069,3135,1927,1967,1807,2699,2425,2066,2001,2980,2787]),(55237,[2662,1924,1337,2242,918,1331,3411,2282,824,2895,2313,2283,2049,2788,2055,2899,2320,2640,1611,2096,1265,2604,2115,3009,1480,1884]),(51548,[1376,1547,2782,2006,1360,1651,1752,2181,2229,2589,3385,3374,2390,1162,2607,1553,2735,502,1487,2015,1764,684,2108,2390,1601,2318]),(51088,[2079,579,2345,1985,2410,2312,1644,1560,1549,2717,763,1948,2583,3170,2573,1937,1483,971,1526,1135,2907,2728,2255,1678,1544,2707]),(52193,[2758,3331,1659,1847,1488,2002,2413,1865,2178,0,2196,2358,976,3016,2586,1281,1741,1019,2083,1506,2416,2420,1449,2462,2261,2882]),(52541,[1181,2050,1700,1840,3205,2574,2448,2100,1879,1711,3021,1697,2577,3204,1786,1671,1030,2798,1387,1720,2250,992,1969,2855,1865,1031])]
private def n3_5 : LNR := [(52469,[2152,1899,2176,2117,2156,2819,2378,1647,1540,1762,1677,2024,2147,1641,1643,2004,2047,1774,2425,2373,1948,1879,2212,1946,2106,1977]),(45301,[2415,2222,1765,2102,1360,1587,1374,1208,2024,1904,1410,1417,1554,1022,2765,2260,2024,2429,1730,1588,2358,2026,1418,1444,1445,450]),(43448,[2110,2229,1768,2086,1377,1498,1290,1258,1706,1629,1555,1316,1586,1060,2769,2106,1754,2320,1276,1785,2381,1985,1196,1333,1392,683]),(55337,[2420,971,2219,1447,1507,2587,1016,2987,1999,2124,2553,1552,1321,2554,2472,1688,2284,3035,2989,3048,1672,2442,1472,2411,2460,2107]),(52144,[543,2204,1090,1727,2349,1687,2312,2798,1881,2168,1247,1152,2065,1148,2308,2084,2697,1760,2040,1616,2330,2762,2047,2268,3167,2694]),(53977,[2236,2064,1622,1918,2243,1871,2170,1686,2834,1664,1932,2593,2179,1508,1786,2175,2393,4017,2245,1607,1137,1592,2364,1334,1139,3668]),(55115,[2849,2171,1454,2951,2662,1464,1758,2064,2358,2235,2218,1933,1961,2642,1326,2412,3222,1550,940,3155,2716,997,1999,1204,2656,2218]),(58453,[2617,2745,3305,1733,1922,1573,1529,2179,2698,1619,2407,2351,2955,1073,1373,3425,1480,2081,1761,2454,2559,2715,2039,3271,2459,2130]),(57128,[2515,2024,3287,1820,2249,1100,1739,2109,2698,1105,2186,1920,2975,1512,1401,2645,1695,2116,1763,2545,2811,3032,2839,3417,1911,1714])]
private def n3_6 : LNR := [(53052,[2141,2077,2190,2348,2228,2871,2375,1738,1522,1824,1787,1996,2034,1634,1663,2090,2068,1834,2446,2333,1783,1968,2183,1903,2048,1968]),(55314,[2317,1311,1943,1310,1323,2872,746,2705,1789,2347,2845,2058,1725,2426,2342,1469,2399,2849,2697,3060,1863,2696,1644,2018,2684,1876]),(44625,[2014,2222,1781,2068,1088,1652,1494,1040,1973,1813,1385,1456,1473,1161,2982,2231,1662,2410,1591,1955,2701,1725,1377,1348,1384,639]),(50426,[1488,2824,3211,1583,1556,1190,2231,2524,2333,2576,1229,2092,1798,2946,1195,1280,1745,1869,2209,2208,1139,1971,2606,1084,2107,1432]),(53908,[842,2246,1730,2055,2742,2798,2162,1834,2534,2213,2976,1368,2633,2959,1588,2031,1342,2721,2279,1309,2902,724,2207,2575,2018,1120]),(54381,[442,2538,1157,1064,2924,1926,2723,2672,2280,2118,1655,1512,1966,1152,2886,2218,2730,1551,2069,2294,2263,2775,2048,2293,2893,2232]),(55913,[2370,1468,3199,2082,2650,2829,1640,2726,1667,2752,1603,1754,2467,2673,3306,2775,1678,1372,1470,999,2267,2584,2076,1445,1337,2724]),(50767,[1565,1120,2284,2822,1880,1322,1579,2642,2015,1692,2935,3225,1613,1443,2754,2461,2384,960,2414,1540,906,1048,2032,2308,1967,1856])]
private def n3_7 : LNR := [(53199,[2224,1996,2325,2252,2224,2651,2465,1853,1548,1954,1592,1874,2129,1707,1802,2065,2056,1863,2648,2368,1930,1737,1761,1959,2059,2157]),(54980,[2013,975,2414,1193,1308,2955,823,2227,2072,2003,2525,1851,1288,2706,2046,1529,2712,2927,2392,3113,2194,2601,1844,2408,2787,2074]),(56351,[3151,2052,1430,3140,2841,1628,1613,2499,2645,2808,2304,1338,1422,2327,1410,2386,2853,1623,1398,2740,2849,1289,2515,1543,2246,2301]),(50735,[1469,2619,2846,1809,1725,1306,2139,1769,2568,2831,1042,2456,1640,2772,1234,864,1509,1823,2693,2151,1252,2551,3220,1134,2089,1224]),(53749,[1358,1986,1398,2330,2982,2565,2254,2072,2666,1970,2553,1433,2579,3257,1998,2026,1341,2831,2502,1204,1924,1061,1825,2761,2020,853]),(52477,[1005,1041,2493,3454,1661,1378,1850,1976,2174,1830,2649,3747,1979,1483,2788,1831,2296,1399,2047,2144,1578,1051,1988,2601,1936,2098]),(55803,[1951,1353,2482,2206,2055,2450,1716,1953,1319,2770,1968,2326,2744,2982,2949,2923,1619,1565,1838,1186,3377,2586,2247,859,1586,2793])]
private def n3_8 : LNR := [(53097,[2296,2103,2104,2445,2287,2762,2181,2161,1681,1682,1405,2114,2254,1745,1798,1592,2201,1970,2259,2235,1903,1928,2218,1994,1962,1817]),(53208,[2309,2207,1508,1193,2518,1608,1900,1732,2313,1502,2065,3061,2026,1529,1795,2298,2562,3489,2310,1435,1561,1695,2583,1293,1370,3346]),(52529,[3505,1659,1333,2900,2721,795,1653,2462,2234,2658,2350,1226,1742,2105,1087,1845,2315,1534,1506,2261,2844,1273,2430,1334,2553,2204]),(53157,[1576,2602,2848,2147,893,1611,2805,2209,3343,3242,1165,2340,1689,2624,1204,1745,1453,1995,2522,1973,1158,2076,2545,1163,2631,1598]),(53349,[2371,1883,1410,1581,1624,1537,3249,2300,636,3050,1726,2279,1959,2858,1806,2481,2381,2068,1399,2562,1863,2359,1930,3564,688,1785]),(53454,[2415,3386,1993,1899,1195,2231,2432,1478,2245,517,2316,1948,1365,3224,2657,1384,2078,1004,2290,1638,2358,2226,1566,2607,1830,3172])]
private def n3_9 : LNR := [(53940,[2366,2054,1960,2193,2111,2951,2387,1949,1808,1961,1530,2451,2143,1723,1867,2077,2199,1789,2318,2147,1896,1906,2204,1942,2300,1708]),(52360,[2013,902,2221,1156,1802,2204,915,2295,1656,2118,2120,2536,1478,2575,1618,1798,2261,2855,2720,2960,2138,2178,460,2384,2896,2101]),(45559,[1940,2152,2140,2501,1452,2120,1711,856,2367,1912,1909,1349,1362,846,2394,1799,2169,2622,952,1818,2332,2706,1110,1371,1145,524]),(53605,[344,2196,1149,1981,2320,1478,2697,3181,1710,1510,1597,1182,3043,1480,2335,2029,3106,1904,2409,1821,2810,2737,1881,1838,2794,2073]),(55781,[2590,2229,2325,1764,1788,1925,1281,2186,3027,1287,2510,1780,3013,1407,1033,3232,1167,1660,1870,2038,1911,3453,2975,3053,2340,1937])]
private def n3_10 : LNR := [(53945,[2308,1947,2212,2151,2367,2710,2478,2597,2023,1817,1944,2397,1680,1714,1786,2362,2188,1885,2103,1782,1890,2078,2011,1837,2092,1586]),(53062,[2475,1060,1587,751,1168,2568,834,2737,1957,1815,2433,2607,1883,2761,2595,1824,1896,2609,2614,3129,1970,2064,1268,1749,2886,1822]),(55378,[1822,2641,1967,2110,2927,2714,2237,1412,1932,2546,3130,1249,2189,2441,2660,1616,1437,3090,1904,1352,1610,938,2321,3057,3056,1020]),(55414,[2653,3300,1691,3458,1602,2128,2264,1739,1641,700,2102,2840,1555,2352,2377,742,1527,1720,2047,1817,2538,2525,1811,2593,2720,2972])]
private def n3_11 : LNR := [(51889,[2052,1953,2261,2156,2189,2270,2321,2305,1505,1864,1918,2047,1860,1671,1550,2505,1804,1716,2637,2156,2147,1822,1597,1833,1779,1971]),(50638,[1875,3210,2885,1415,1690,1137,1894,2491,1999,2751,1470,2615,2220,2547,1580,1032,1296,1941,2435,2025,944,2093,2711,717,2260,1405]),(56298,[2074,1019,3335,2548,2252,2632,2044,2196,1378,2476,1471,1998,2571,3042,3037,2224,1730,2078,1286,1113,2738,2706,2179,1106,2043,3022])]
private def n3_12 : LNR := [(50977,[1933,1930,1960,2167,2048,2663,2150,1906,1899,2079,2363,1900,2077,1807,1148,2049,2043,1620,2118,1856,1586,2130,1585,1835,1978,2147]),(53056,[808,2344,1030,972,2214,1579,2539,2662,2488,2736,1846,1888,2993,905,2362,1512,2494,1566,1858,2026,3036,2033,1609,1970,2909,2677])]
private def n3_13 : LNR := [(52862,[2380,2153,2283,2028,2578,2259,2449,1768,1574,2171,2411,1705,2088,1588,1880,1873,2110,1657,2354,2219,1769,2309,1793,1721,1856,1886])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2041 108307706 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2041 108307706 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2041 108307706 cN3 5 9 = true := by decide
private def cP4 : List Nat := [2,4,5,6,7,8,9,10,11,12,13,15,16,20]
private def cSh4 : LNN := [[11,1,5,6,2,3,4,10,11,7,8,9,8,4],[1,11,3,4,5,6,2,8,9,10,11,11,10,6],[5,3,11,0,1,1,0,2,3,4,5,7,8,7],[6,4,0,11,0,1,1,6,2,3,4,11,7,8],[2,5,1,0,11,0,1,5,6,2,3,10,11,9],[3,6,1,1,0,11,0,4,5,6,2,9,10,10],[4,2,0,1,1,0,11,3,4,5,6,8,9,11],[10,8,2,6,5,4,3,11,0,1,1,2,3,7],[11,9,3,2,6,5,4,0,11,0,1,6,2,11],[7,10,4,3,2,6,5,1,0,11,0,5,6,10],[8,11,5,4,3,2,6,1,1,0,11,4,5,9],[9,11,7,11,10,9,8,2,6,5,4,11,0,2],[8,10,8,7,11,10,9,3,2,6,5,0,11,6],[4,6,7,8,9,10,11,7,11,10,9,2,6,11]]
private def cU4 : LU1 := [[(1,7,10,20000),(1,7,9,20000),(1,8,10,20000),(1,8,10,20000),(1,7,9,20000),(1,7,10,20000),(5,7,12,20000),(5,7,12,20000),(2,9,13,20000),(10,11,13,20000),(5,7,13,20000),(2,9,13,20000),(5,7,13,20000),(10,11,13,20000),(2,9,11,20000),(2,10,12,20000),(2,9,11,20000),(2,10,12,20000),(2,9,13,20000),(2,9,11,20000),(7,9,13,20000),(7,9,13,20000),(2,9,11,20000),(2,9,13,20000),(1,7,10,20000),(1,7,10,20000),(2,10,12,20000),(6,11,12,20000),(1,7,12,20000),(1,7,12,20000),(6,11,12,20000),(2,10,12,20000),(10,11,13,20000),(6,11,12,20000),(6,11,12,20000),(10,11,13,20000),(1,7,9,20000),(1,7,9,20000),(5,7,12,20000),(5,7,13,20000),(7,9,13,20000),(1,7,12,20000),(7,9,13,20000),(1,7,12,20000),(5,7,13,20000),(5,7,12,20000),(1,8,10,20000),(1,8,10,20000)],[(6,7,11,20000),(6,7,11,20000),(2,7,12,20000),(2,7,12,20000),(4,9,11,20000),(4,10,12,20000),(4,10,12,20000),(4,9,11,20000),(6,7,11,20000),(2,7,12,20000),(6,7,11,20000),(2,7,12,20000),(4,9,11,20000),(4,11,12,20000),(4,11,12,20000),(4,9,11,20000),(4,10,12,20000),(4,11,12,20000),(4,11,12,20000),(4,10,12,20000)],[(3,11,12,20000),(6,11,12,20000),(3,11,12,20000),(6,11,12,20000),(7,11,13,20000),(7,11,13,20000),(3,11,12,20000),(3,11,12,20000),(7,11,13,20000),(3,12,13,20000),(3,12,13,20000),(7,11,13,20000),(6,11,12,20000),(6,11,12,20000),(3,12,13,20000),(3,12,13,20000)],[(4,11,12,20000),(4,11,12,20000),(6,11,13,20000),(6,11,13,20000),(4,11,12,20000),(4,11,12,20000),(6,11,13,20000),(6,11,13,20000)],[(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(5,11,13,20000),(5,11,12,20000),(5,11,12,20000),(5,11,13,20000),(5,11,13,20000)],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(62678,[1610,2673,2520,2357,2604,1460,2059,3025,2817,2304,2952,2664,2553,2037,2769,2524,2401,2186,2811,2792,2113,2496,2486,2198,2393,1874]),(64116,[2190,2813,847,1418,3662,3096,2788,2646,3514,2013,2688,2262,1607,1642,1751,3302,3334,2662,2643,1202,1067,1354,2283,4276,3694,3362]),(68652,[2343,1868,1614,4668,1926,2445,3123,2124,1564,3889,2532,2353,1745,2119,3260,4076,2156,1814,2873,3771,2903,1844,3528,1411,3192,3511]),(55031,[2190,1761,489,2178,857,2337,2315,993,2132,1734,2684,3430,1199,2904,1167,952,2433,3322,2520,3398,2975,2424,2602,2473,2558,1004]),(70332,[1995,1988,2482,4162,2734,3514,2422,3658,2438,2838,1875,3800,3475,1677,1155,2915,2768,2526,3094,1642,3850,4210,1581,3179,2302,2052]),(64392,[3483,2166,2469,2014,1840,4577,3476,2319,3542,1408,3198,3401,2780,1377,4211,1951,1581,1164,1641,2289,1274,3377,2348,1945,2389,2172]),(64670,[3050,2278,2444,717,4242,3148,909,2289,1377,2075,2725,2097,1337,3573,3257,3709,1411,2419,2435,3050,3309,3588,2910,2765,1271,2285]),(61771,[2467,2573,3533,2333,2310,2835,3260,3374,1657,2748,2844,2369,2507,3834,684,2497,2875,1301,1914,797,2608,1425,4155,647,3136,1088]),(63752,[3024,2786,3079,3054,3210,2759,1991,3096,2959,3763,727,1720,1166,2471,3861,931,3162,4150,1985,2093,2242,2276,1386,1696,3122,1043]),(69124,[2326,817,4386,1523,1806,2436,2396,764,4748,3910,2306,1788,3493,1949,2274,2747,3414,3230,3005,2915,2558,2708,3854,2644,2024,3103]),(59424,[2524,2386,3556,2741,4544,2116,2572,989,1782,1015,1880,2867,3513,2007,1402,1387,2412,1712,1824,4010,2591,989,1126,1680,2265,3534]),(72169,[3894,3899,2664,3139,1620,647,2973,3673,2638,1468,3013,2298,2809,4752,3121,1450,3350,2867,2701,2140,3154,2666,2869,2827,1112,4425]),(62143,[2544,3200,4059,2012,2843,2809,2271,1981,925,1444,1260,2242,3582,2057,1553,1599,2510,2396,3638,4193,1153,1302,1353,2396,3242,3579]),(64296,[2289,1075,2490,556,3172,2258,1991,2798,251,2087,3433,1306,2136,3713,3123,3293,1344,3305,2597,2557,2360,4295,2478,3085,3136,3168])]
private def n4_1 : LNR := [(59732,[1503,2135,2757,2796,2147,2313,1650,2098,2599,2141,2464,2095,2200,2559,2816,2443,2693,1948,2728,1764,2536,2356,1899,2159,2432,2501]),(62400,[2521,2286,2148,1213,1984,3413,2972,2990,3203,2571,2915,3655,2642,2014,4111,1753,2199,655,1169,3176,979,3640,1953,1602,2260,2376]),(66676,[2132,1611,2341,975,3877,2800,2438,2677,882,1722,3219,1269,2186,3565,3106,3408,1990,2683,2686,3358,3530,3990,2423,2940,2734,2134]),(70337,[2538,3357,2033,4143,2240,2664,2241,2684,1638,3537,2277,2770,1239,1603,3403,3630,1830,2297,3027,3299,3064,2214,3855,1487,3150,4117]),(56721,[2089,2412,1008,2466,1029,2722,2031,1566,1730,1451,1612,2748,1801,2521,1472,372,2278,3134,2069,2773,3067,2697,3654,3191,2881,1947]),(64498,[1696,2357,3367,3384,2519,2497,2792,3345,1965,2587,1469,4210,2302,2381,982,3154,1865,3286,2247,1896,1713,4090,1397,3464,1134,2399]),(60313,[2599,2186,3511,2151,3572,2208,1947,2373,1449,1768,1775,3006,3992,1618,1419,1444,2051,1973,3148,4142,2105,525,1723,1733,2561,3334]),(70678,[2887,3415,1867,2271,2380,1593,3654,3025,3489,2060,3124,3122,2624,4281,3118,1512,2996,2883,3238,2420,3844,2135,1913,1834,1250,3743]),(65987,[3080,2939,3095,2128,2590,2853,2267,3202,1917,3629,3225,2799,2565,4039,784,2414,2662,829,2846,1429,2598,2316,3747,1376,3369,1289]),(64201,[3771,2255,3221,3152,3073,2252,2450,3292,2753,2673,1135,1813,1231,2203,3796,1707,3349,3695,2508,2650,2078,1656,2446,2073,2549,420]),(62548,[3328,1272,2533,3571,3414,1326,1971,4312,3129,3256,2359,1981,1866,1804,3645,1654,1854,3872,2116,2300,2107,1091,2260,2575,2396,556]),(64088,[3391,2407,3670,2291,2015,2476,3133,2933,1545,3515,3653,2527,2159,4153,866,1956,2391,1163,2086,1134,2310,1764,3005,2062,3602,1881]),(57734,[1953,2014,664,2876,2071,2417,2516,1194,2300,1689,1945,2685,2478,2397,1827,206,1901,3266,1380,2196,3335,3147,3621,2413,3290,1953])]
private def n4_2 : LNR := [(62221,[1907,2896,2972,2906,2459,1836,2146,1950,2785,1812,2612,2444,2145,2635,2722,2749,1894,1803,2374,2201,2492,2433,2143,2948,2758,2199]),(59008,[3137,3749,1608,1946,1995,1894,2818,1361,1281,3239,2391,1649,4157,948,2736,3041,2262,2657,1736,1516,3175,2137,1892,2631,1413,1639]),(60273,[2708,2014,897,1210,3487,2419,3058,2210,3076,2200,1878,2314,904,2093,1662,3287,3729,1658,2975,1089,1705,1620,2513,3362,2705,3500]),(59420,[2163,2482,1121,1567,3360,2594,2237,2849,3373,2280,2223,1534,972,1331,1295,2996,3868,1642,2829,1542,1353,1937,2790,3301,2400,3381]),(59274,[3036,3916,2124,1621,1218,1549,2267,2100,1333,3396,2964,1524,3698,972,2221,3265,2754,3052,1567,2117,2784,1892,1439,2902,1768,1795]),(68271,[2426,1940,3298,3938,2288,3462,2917,3366,1768,3283,2677,3866,2154,2364,1027,2487,2167,2808,2751,1856,2301,3820,1002,3862,1400,3043]),(65639,[3434,2039,2184,1534,1400,3550,3273,3606,3363,1791,2500,3516,3186,1620,3981,2379,2108,519,1699,3290,2051,3160,2376,2300,2698,2082]),(66593,[2873,1604,2816,1155,3408,2653,2194,2837,631,1820,3221,983,1664,3755,3078,3177,1905,3061,1954,3201,3140,4016,2964,3013,2525,2945]),(67007,[1772,3512,2567,3329,1751,2874,2956,2467,1154,3583,1491,2440,1556,1612,3435,3199,1775,2410,3863,3357,1982,2064,3296,1422,3252,3888]),(71369,[2536,1937,4483,1850,2299,2776,2382,666,4514,2657,3670,2561,3129,1345,2585,2866,3169,4141,3394,2358,2326,2978,3630,1853,2324,2940]),(59074,[2795,1712,2963,2374,4296,1557,2074,2209,1883,1065,1794,2795,4083,2083,1333,1692,2038,2586,1915,3967,2192,675,1457,1246,2659,3631]),(69251,[2348,1285,4032,1707,2049,2004,2847,614,4571,3944,2113,2165,3673,2477,1945,2502,2856,3141,2929,3137,2347,3025,3401,3079,2383,2677])]
private def n4_3 : LNR := [(59756,[2094,2477,2780,3101,2339,1865,1707,2102,2791,2028,2794,1894,2131,2541,2577,2379,1708,2042,2461,1965,2199,2631,2025,2362,2355,2408]),(57688,[2315,4056,2013,1126,1549,2064,2532,1391,1211,3225,2361,2099,3873,1310,2785,3303,2262,3184,1727,1103,2707,1825,1734,2634,1617,1682]),(61849,[2566,2322,943,1652,3707,2010,3265,2560,3603,2165,2436,1851,1351,2137,1523,3291,3407,1749,2424,1515,1229,1667,2733,3848,2559,3336]),(62965,[2584,2853,823,1930,4002,2298,2683,2640,3678,2506,2302,1790,1308,1709,1509,2651,3990,1762,2170,1585,1608,2226,2439,3504,2891,3524]),(56997,[1712,2098,1322,2428,813,2804,1899,1117,1662,1107,1872,3487,1480,2319,1837,1110,2638,2938,2340,2903,2859,2573,3747,3444,2708,1780]),(68182,[2186,1946,2687,4078,3096,3636,2885,3311,2253,2918,1970,3688,2966,1731,1159,2847,2009,2851,3229,2082,2637,3933,1494,3289,1064,2237]),(63959,[3442,2072,2396,1415,1186,3522,3138,3365,3564,1770,2724,3482,2637,1644,3841,2484,1315,920,1466,3205,1644,2999,2228,2474,2874,2152]),(63853,[1881,1700,2586,1113,3847,3334,2015,2770,948,1502,2650,1059,1864,3222,3233,3463,2377,2648,2132,3236,3446,3500,2985,2324,1463,2555]),(64389,[2473,1734,3291,3454,3285,2734,1532,3368,2494,3717,1566,2106,1849,2370,4164,1457,3725,3017,1876,2906,1812,807,2558,3331,2018,745]),(70158,[2873,1438,4471,1529,2326,1811,2392,745,4380,3597,3181,2589,2914,1816,2010,2773,3255,3503,3100,3024,2322,3346,3901,2052,2078,2732]),(60833,[3328,2327,3171,2116,3353,2258,1480,2460,1574,1582,1521,2620,4030,2094,1191,1680,1937,2346,2783,3987,1863,809,1546,1633,3228,3916])]
private def n4_4 : LNR := [(60199,[1777,2387,2813,2770,2097,1747,2218,2247,2657,1705,2180,1845,2256,2615,2588,3076,2346,1840,2747,2667,2268,2541,2172,2304,2328,2008]),(58769,[3002,3913,1965,2027,1604,1938,2834,1414,1239,3301,3240,1532,3086,1167,2040,3291,2815,3226,1319,1838,3159,2263,1154,1972,1579,1851]),(60765,[2067,2593,1165,1480,3624,2002,2442,2694,3585,2603,2793,1970,1399,1352,1517,2639,3692,1633,2534,1324,1294,1847,2305,3661,3042,3508]),(69462,[2446,2541,1807,3949,2164,2408,2485,2182,1685,3823,1633,3232,1943,2695,3336,4212,1950,2423,1926,3260,2171,1999,3827,1918,3444,4003]),(56544,[2193,2285,1067,2625,1417,2860,1992,1316,2026,1258,1811,2790,2010,1973,1525,570,1597,2937,2486,3177,2983,2413,4127,3360,2069,1677]),(66255,[2640,1268,2648,3988,2732,2069,3266,4081,2320,2901,1979,3656,2613,1821,959,3208,1369,3181,2686,1848,3148,3614,1481,3332,1305,2142]),(62707,[2732,1702,2680,1567,827,3693,3394,3640,3358,2298,3363,2978,2241,1825,3199,2097,2008,1177,612,3618,1436,2861,1836,2316,2660,2589]),(63675,[2988,2871,3242,2067,2835,2149,2486,2822,1766,3628,3750,2929,2643,3958,746,2147,2148,858,2825,1543,1951,2149,3877,1106,3366,825]),(64826,[2486,1630,2855,3302,3698,2239,2821,3317,2739,3472,1912,1877,1546,2317,4701,1289,2820,3399,2201,2492,2838,789,2426,2908,2105,647]),(69853,[2150,4451,1682,2488,2440,2097,2489,3307,3730,2805,2712,2875,2810,4568,3118,1373,3017,2454,3052,3032,2845,2279,2138,2049,412,3480])]
private def n4_5 : LNR := [(61349,[1937,2312,2614,3002,1984,2026,1926,2212,2638,1795,2434,2147,2442,2763,2849,2816,2306,1931,2740,1899,2635,2376,1752,2558,2959,2296]),(61419,[3020,3916,1648,2236,1590,2706,2284,1520,1383,3331,2993,1473,4290,1694,2410,3504,3011,2736,1149,2156,2571,1847,1744,2733,1623,1851]),(66491,[2122,2279,2679,684,3898,2768,1548,3306,938,2002,2805,1086,2205,3334,2987,3011,1810,3203,2338,3119,2986,4320,2646,2638,3166,2613]),(65231,[2132,2695,1889,3645,2238,2069,2910,1558,1401,4040,2013,3097,1210,2476,3343,3538,1514,2176,2734,3326,1691,2214,3258,1515,2748,3801]),(59998,[1781,2464,1306,2509,1512,2811,2017,1616,2099,1304,2206,3537,1868,2101,1912,950,2164,3693,1685,2099,3451,2404,4141,3246,3171,1951]),(67780,[2434,1597,2571,4049,2566,2428,3073,3597,2168,2691,1598,3642,3139,2172,1008,3167,2526,2979,2663,2208,2269,4449,1646,3242,1514,2384]),(68928,[1150,4271,2018,1805,2055,2438,2770,3970,3613,2620,3100,2653,2838,3923,3071,1384,2840,2852,3448,2616,3213,2050,2202,1874,640,3514]),(64483,[2437,2529,3527,2320,2496,2243,3675,3310,1998,2871,3301,2509,2683,3833,876,2637,2600,1017,2086,1670,2410,1692,4028,1456,3228,1051]),(61363,[2716,2493,3341,1937,2388,2500,2399,3210,1918,3616,3294,2634,2307,3712,657,2131,2217,946,2619,1344,2348,1977,3419,995,2970,1275])]
private def n4_6 : LNR := [(61934,[2064,2734,2752,3238,2222,2121,1868,2320,2976,1942,2337,1673,2328,2569,2467,2520,2085,1786,2526,2532,2701,2705,2033,2550,2798,2087]),(59965,[3349,1305,2064,1499,1216,2918,3386,3679,3253,1741,2645,3029,2472,1388,3913,2348,1458,1203,1676,2628,1654,2882,1911,1788,2260,2300]),(64274,[1496,1843,2699,800,3920,2783,2168,2761,925,1984,2596,1320,2167,3348,3391,3128,2307,2594,1904,2736,3440,3854,2899,2592,2029,2590]),(65716,[1924,2759,1896,3638,2186,2075,2834,2122,1438,3632,2191,2631,1684,1662,3470,3619,1552,2383,3332,3024,1972,2254,3503,1161,2905,3869]),(55021,[1776,1819,698,2442,1428,2134,2108,1499,1623,1871,1978,3085,2107,2139,1997,0,2050,2757,2177,2137,3386,2599,3807,2771,2569,2064]),(61737,[3119,2205,3497,1904,3652,2485,1883,2458,1691,1311,1346,2940,3997,1766,1302,1635,2240,2302,2544,3909,2655,744,1667,1438,3383,3664]),(72193,[2776,4207,2362,2742,1964,2057,3473,3555,3355,1233,3565,2339,2573,3833,2984,1662,3429,3468,3917,2605,2887,2353,2479,1943,789,3643]),(65227,[3447,1485,2980,3494,3012,2553,1737,2998,2040,3443,2288,2243,1616,2697,4083,1362,3642,3387,2986,2933,1298,1268,2054,3066,2418,697])]
private def n4_7 : LNR := [(61507,[2385,2701,2657,3103,2143,2316,2104,1984,2961,2073,2291,1485,2309,3067,2294,2584,2073,1727,2569,2667,2146,2630,2079,2519,2256,2384]),(60065,[3093,3850,1962,1634,1105,1977,2834,1407,1495,3283,2858,1776,3384,1364,2184,3618,2851,3046,1723,2142,3282,1960,1004,2628,2062,1543]),(63246,[2169,2653,329,1293,3888,2735,2735,2683,3645,2605,2412,2081,1798,2231,1349,3271,3285,2462,2989,1987,899,1975,2252,3339,3217,2964]),(63225,[3010,2123,605,1614,3676,2333,2601,3059,3684,2586,2434,1586,1522,1434,1551,2899,3366,1867,3354,1715,1940,1585,2566,3949,2903,3263]),(67595,[2086,1658,3530,3062,2537,2502,4039,2939,2382,3545,1666,3609,2289,2328,997,2537,1736,2750,2822,2258,2745,3724,1124,4383,1654,2693]),(64130,[3294,2774,2257,1548,2627,3437,3459,2084,3398,1743,2696,4178,2704,1604,4321,2072,1739,427,858,2468,1516,3706,2014,2105,2837,2264]),(70016,[2420,1656,4159,2255,2602,2810,2678,767,4423,2349,3970,2113,3250,1359,2524,2702,3234,4018,3113,2403,2227,3080,3740,1493,2025,2646])]
private def n4_8 : LNR := [(61976,[2216,2312,2578,3290,2006,2159,1625,2420,2919,1871,2501,1715,2381,2638,2532,2769,2276,1886,2521,2285,2759,2552,1990,2496,2706,2573]),(60662,[3596,3957,1949,2139,1544,1870,2522,1505,988,3138,3514,1824,3291,1292,2370,3278,2902,2845,1508,2092,2865,1939,1194,2836,1854,1850]),(61605,[2400,2645,941,1535,3494,2254,3089,3056,3150,1959,2446,1584,1352,1497,1520,2796,3741,2045,3077,1575,1050,2098,2612,3382,3007,3300]),(57033,[1387,1819,765,2375,921,2451,2046,1395,1886,926,2111,3790,1809,2313,1570,1330,2594,3463,2374,3224,3163,2468,3643,3012,3016,1182]),(70261,[1866,2124,2718,4117,2977,3612,3524,3260,2803,3007,2003,3707,2857,2510,1205,3639,1383,3393,2627,2107,2739,3339,1532,3918,1395,1899]),(65803,[3349,2370,3179,3127,3220,1611,1998,3822,2953,3319,1982,2179,948,2245,3583,1833,3042,3705,1784,3336,2348,1779,2331,2649,2660,451])]
private def n4_9 : LNR := [(62865,[2374,2480,2544,3216,2173,2622,1978,1922,2939,2049,2190,1879,2500,3094,2623,2687,2109,2277,2527,1932,2525,2583,1693,2456,3006,2487]),(58581,[3523,3584,1723,1759,1349,2202,2048,1519,1204,3159,3405,1912,3419,1298,2494,3460,2491,2883,2016,1739,2531,1748,1377,2773,1258,1707]),(66445,[1609,2538,1648,3833,2417,1920,2936,2058,1606,3740,2482,3250,1566,1799,3637,3720,1840,2069,2607,2911,2648,2105,3360,1067,3118,3961]),(59462,[1781,2286,974,3084,1423,2911,1532,2063,2117,1295,2044,3233,2857,2298,1791,812,1986,3455,1041,2281,2562,2540,4618,3235,2731,2512]),(64006,[2398,2907,3832,2356,2411,2331,3854,2964,1778,2380,2996,2599,2728,3733,1170,2773,2876,1566,2323,1067,2059,1527,3732,1261,3347,1038])]
private def n4_10 : LNR := [(61986,[2164,2378,2966,3198,1976,2429,1753,2338,2720,1949,2364,1785,2413,2808,2639,2632,2280,2039,2249,1642,2477,2344,2211,2736,2754,2742]),(68592,[1793,1239,2395,940,3586,3195,2373,2973,584,2086,3409,1252,2702,3396,3653,3044,2648,3099,2847,2748,3440,4035,2285,3053,3465,2352]),(70895,[2253,3254,1748,4054,2389,2854,2598,1961,1828,3916,2418,2655,1391,1920,3263,3640,1569,2028,3267,3860,2859,2539,3399,1567,3528,4137]),(72682,[2049,4129,2024,2384,2464,1488,3189,3607,3625,1925,3441,3089,3009,4329,3594,1694,2562,3321,3059,2655,2886,2192,2342,2559,1601,3465])]
private def n4_11 : LNR := [(62543,[2674,2307,2005,2822,2375,2933,2383,1661,2928,2477,1884,2048,2767,3379,2645,2495,1931,2500,2439,2207,2120,2561,1919,2159,2564,2360]),(57661,[3321,4553,1918,1230,1890,2063,2014,1709,1413,3359,1907,1399,3277,920,2429,3491,2657,2544,1436,1706,3468,2109,1831,2400,1145,1472]),(66423,[2001,2144,2857,4313,3035,3674,3681,2806,1862,2602,2600,3567,1820,2101,539,2616,2514,2446,2004,2907,2279,4144,1052,3340,834,2685])]
private def n4_12 : LNR := [(62498,[2144,1942,2538,2519,1658,2492,1811,2844,2717,2235,1940,2594,2772,2529,2802,2849,2707,2429,2798,1849,2723,2459,1984,1808,2928,2427]),(58274,[2285,2577,797,2646,1835,2951,1907,1123,1719,1977,1839,2939,2608,2295,1792,236,1931,3570,2487,1754,3054,2911,3702,2698,2824,1817])]
private def n4_13 : LNR := [(63834,[1993,2260,2899,2886,2078,2585,1567,2471,2675,2113,2015,2639,2436,2679,2738,2886,2764,2256,2477,1833,3239,2540,1961,2414,2837,2593])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2455 156702650 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2455 156702650 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 4194304 2455 156702650 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,4,5,6,7,8,9,10,12,13,14,15,16,20]
private def cSh5 : LNN := [[11,0,2,3,4,5,6,7,9,10,11,7,11,2],[0,11,3,4,5,6,2,8,10,11,7,11,10,6],[2,3,11,0,1,1,0,2,4,5,6,7,8,7],[3,4,0,11,0,1,1,6,3,4,5,11,7,8],[4,5,1,0,11,0,1,5,2,3,4,10,11,9],[5,6,1,1,0,11,0,4,6,2,3,9,10,10],[6,2,0,1,1,0,11,3,5,6,2,8,9,11],[7,8,2,6,5,4,3,11,1,1,0,2,3,7],[9,10,4,3,2,6,5,1,11,0,1,5,6,10],[10,11,5,4,3,2,6,1,0,11,0,4,5,9],[11,7,6,5,4,3,2,0,1,0,11,3,4,8],[7,11,7,11,10,9,8,2,5,4,3,11,0,2],[11,10,8,7,11,10,9,3,6,5,4,0,11,6],[2,6,7,8,9,10,11,7,10,9,8,2,6,11]]
private def cU5 : LU1 := [[(3,10,11,20000),(3,10,11,20000),(4,9,11,20000),(4,9,11,20000),(5,8,11,20000),(5,8,11,20000),(5,8,11,20000),(5,8,11,20000),(4,9,11,20000),(4,9,11,20000),(3,10,11,20000),(3,10,11,20000)],[(2,7,12,20000),(2,7,12,20000),(3,10,12,20000),(3,10,12,20000),(4,9,12,20000),(4,9,12,20000),(3,10,12,20000),(3,10,12,20000),(2,7,12,20000),(2,7,12,20000),(4,9,12,20000),(4,9,12,20000)],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[(10,13,13,20000),(6,11,13,20000),(6,11,13,20000),(10,13,13,20000),(6,11,13,20000),(6,11,13,20000)],[(9,13,13,20000),(6,12,13,20000),(6,12,13,20000),(9,13,13,20000),(6,12,13,20000),(6,12,13,20000)],[(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(275233,[10896,11043,9187,7394,9804,8845,7980,12695,9382,11470,9985,12509,9030,12014,12511,10097,8963,12342,10061,12109,13100,10325,9454,11508,11175,11354]),(238788,[11102,6453,10226,13382,12597,8366,1749,10575,12396,6050,13069,8087,9359,6834,6847,9954,7766,12883,11573,15612,8185,6178,8224,8291,10274,2756]),(261871,[6927,8523,8651,12150,7077,10217,10715,9766,17080,8868,9829,5123,12684,15874,13900,12840,12276,4597,6346,11387,15081,4398,8323,9556,8169,11514]),(289275,[13701,11349,13502,6634,9392,4134,13223,10314,8246,12609,13784,10962,13300,11286,12242,16448,14310,7060,14198,13843,4944,8905,16346,11323,9086,8134]),(272042,[10607,10210,12341,12243,16004,4157,13333,5986,10753,8347,13815,9590,5816,6182,10191,13001,11553,16084,11080,3077,14519,9083,8325,12611,8397,14737]),(265355,[4508,13155,13577,14154,8326,9377,8365,5234,6615,9495,15136,16138,12881,13089,8648,10401,5170,6409,9192,8715,12466,13745,11253,7619,11797,9890]),(267874,[11778,7169,8064,5463,12568,12968,14248,9892,16129,8055,10454,11764,7541,12634,7201,6683,4678,7986,15178,7892,9787,9242,16447,7216,13326,13511]),(266095,[5307,13607,10987,14270,6903,7394,12615,13455,13667,9477,3910,9323,8895,3912,16751,7066,9479,10151,13412,9103,6683,12894,10827,12717,12944,10346]),(270868,[9002,14160,12257,11362,9883,14066,7002,5389,7838,11627,4840,8543,11145,11237,7578,7610,13629,15175,12805,14213,9802,8054,14722,8463,5070,15396]),(259393,[9013,6475,7543,10948,8899,13952,12079,13320,8212,14796,4791,12351,13491,7417,3818,17491,6039,11383,6578,7427,7840,8719,9307,13697,11886,11921]),(274540,[12489,12684,5194,10475,11020,16973,14511,7729,6981,5145,9536,11780,12750,14588,13632,8972,12860,13511,11999,8303,10082,9241,8489,12890,9944,2762]),(273856,[5253,19237,7191,11907,9677,9041,10891,12766,15657,10467,4226,8855,9057,2750,13371,11037,11378,8068,13349,10574,8783,15623,11249,11220,13669,8560]),(273059,[14500,9769,5139,12692,9338,14156,13754,5736,7617,7982,8350,11233,9842,14381,14625,10389,12701,15377,9236,7987,10483,12547,12626,11333,10621,645]),(263637,[11168,8531,5021,15158,6977,8747,8523,8969,17061,8433,11692,7971,10878,16445,14187,12344,12906,5042,3572,9342,8410,6893,7912,11855,9092,16508])]
private def n5_1 : LNR := [(270450,[12514,10800,9658,7759,7842,8547,9327,10826,10878,11952,9954,11023,10825,11464,10214,8142,11727,11502,9137,11354,13221,11446,7519,10509,12644,9666]),(300380,[14822,13391,13520,8297,7615,7660,10554,10071,10602,14373,15382,6986,14423,11428,10227,16594,12812,7557,16371,10596,4725,8554,14388,13893,13696,11843]),(250739,[8683,9901,10788,6429,17146,5273,10654,4195,9199,7653,10322,8143,7148,7163,8704,14282,13134,11928,10223,3450,14653,7583,7656,13445,10473,12511]),(252219,[3786,10954,15462,13396,8495,7392,9226,4019,5205,9799,13155,17787,13589,14262,10272,8948,5082,6011,8800,8371,11806,12491,9909,6670,10634,6698]),(258311,[11105,6882,7775,3173,11169,14238,14479,8523,16062,8878,11505,13990,6800,9645,8066,5144,6819,7627,13480,9224,9559,8667,15877,7335,12264,10025]),(268532,[10347,7145,8722,15437,6421,11858,8804,10456,15633,10139,9628,6750,5879,14951,15940,15455,11327,5761,7440,10942,13612,5647,9095,7936,9312,13895]),(288691,[6566,5728,7354,14568,16764,8566,12600,15483,5784,14295,12468,9665,7504,14232,8880,7669,15000,10047,13502,13392,11138,14384,11235,10282,10296,11289]),(257789,[9256,4369,8419,10793,5212,13133,13168,10492,9870,12998,8674,13655,11657,6000,3031,16949,8052,11707,8277,11124,9100,11829,7113,14336,6850,11725]),(281201,[15087,13439,4804,13373,10461,15335,12641,8497,6675,8732,9703,10388,10629,14243,14696,11300,8868,15783,12715,7368,11316,9651,11690,12192,8026,3589]),(254968,[4797,13289,10614,12106,7344,8306,10197,13623,13297,10692,1384,8629,11027,4206,15623,7282,10364,7628,16966,6913,8632,11412,9042,11218,11249,9128]),(280146,[15446,15751,4952,13652,10881,15165,13826,10373,7316,7034,10861,11630,10804,15295,12594,8764,8074,14722,13638,7325,8872,9703,7136,14571,5417,6344]),(273579,[7918,9492,7039,10609,8911,14421,14696,13695,11007,12413,6183,13841,13676,6018,1944,19813,10180,10956,7585,11059,10651,13421,8097,10107,9516,10331]),(280175,[12319,8696,10594,5496,11397,15490,14330,7563,18984,10678,13590,13495,5411,11588,9003,5143,2715,10793,12737,10541,7701,11335,14022,9891,12838,13825])]
private def n5_2 : LNR := [(277125,[12032,11396,8981,8531,8509,9929,10179,12131,8851,11125,11018,11431,8833,10055,11703,9610,10497,12011,7559,12645,13590,9985,11998,11518,12676,10332]),(252280,[8713,10759,11066,12872,11863,11495,2693,14547,13470,8689,16817,8172,9471,5950,6704,9610,7837,15252,9602,13348,6133,5621,8229,8520,9731,5116]),(264335,[13393,9474,11591,5857,11936,12574,6408,12310,9174,9597,11209,3851,15853,7829,13171,8015,7208,7641,9082,8179,11613,18668,7997,7025,9830,14850]),(263139,[14868,7825,11364,7010,13156,13295,8443,11343,8233,6394,9817,5971,15529,5284,13724,10168,10071,6589,7561,10328,11549,18185,10147,6685,7245,12355]),(228336,[8099,8122,9558,9243,12909,8590,4493,11785,10076,5418,12028,6818,8819,7979,8110,11341,9537,13944,6637,14976,2982,6815,8793,5932,12201,3131]),(265205,[9058,9651,8675,13318,8798,10762,11639,11170,16914,11191,9832,7868,9981,14979,13471,13850,13326,4393,4775,11669,13211,4769,6877,7613,6530,10885]),(263241,[9394,10082,12636,9436,14638,4683,13859,4428,9960,5481,13349,9506,5972,7516,11176,13474,11482,15396,8947,4383,12657,9064,7607,13030,10270,14815]),(257394,[3989,13559,14309,12881,8384,10515,7160,7373,5031,9148,13756,18063,10224,13641,8985,9356,7746,4873,8174,7785,11354,12783,10447,7306,11466,9086]),(262383,[14880,8808,8061,7115,11521,13758,13206,11500,16044,10012,11414,12967,5427,10600,5693,6238,7023,6381,13165,5380,8846,7974,15497,7484,11518,11871]),(251092,[5760,11817,6137,13997,7201,5233,10113,10663,11880,9338,4042,11926,8847,2789,16639,5944,12850,8056,13968,8478,6207,12062,10709,12044,13311,11081]),(297459,[8978,5970,8452,17071,18327,9177,13165,14478,6667,13662,14013,10636,8765,13024,8199,5893,14679,9245,13530,14995,9868,13855,7841,12793,11407,12769]),(249599,[6230,15117,9947,12749,6259,6664,11674,15212,10889,7734,2976,8665,4434,5637,15631,8158,7298,7427,14503,11301,6398,12980,9758,13311,8011,10636])]
private def n5_3 : LNR := [(280945,[12262,10590,8812,8557,9176,9493,9064,11641,10795,12576,10999,11574,12548,10008,12466,9613,9794,11732,10630,11209,13860,9283,8911,10267,13163,11922]),(236003,[6321,6235,7907,9464,10002,9760,2760,11773,10402,4545,13134,4805,9646,9641,7740,11483,9399,14705,11491,13793,6791,7083,10668,5964,15321,5170]),(261449,[14463,6921,13477,8035,11026,13907,9047,12555,6138,6804,10782,4711,12838,6376,14858,9134,9137,8312,5275,8685,10282,17612,12456,8105,8200,12313]),(262094,[14422,10203,12363,8100,12665,13570,7863,12927,7782,7631,11418,4602,14561,6299,12864,7809,6982,7154,3221,10359,9712,17079,12029,11917,6255,12307]),(258987,[11950,8345,9757,3384,12137,14001,15091,9537,15527,8893,10233,12211,4728,11759,7573,6470,5578,7123,14682,10146,8600,9281,12162,5305,12088,12426]),(292097,[15813,13595,15249,9070,9637,5407,13958,12645,7364,12134,13838,10967,12795,10777,10126,15674,13106,6462,13261,11922,5011,6107,15225,12583,10566,8805]),(266810,[7756,13738,13093,7126,15754,5678,12164,8158,10582,8566,13186,9081,5922,8562,8920,13053,12355,15281,9771,2739,13632,9546,6575,13380,8613,13579]),(275161,[5116,16805,10443,14451,9490,9669,7852,6399,9627,10235,13746,15169,11946,12782,7083,13918,5905,5419,11118,9906,14111,16858,10568,5533,11850,9162]),(268665,[16244,13648,5104,12819,10541,16433,15887,6850,5101,6400,9297,11322,10255,12269,14183,8949,11479,12872,10705,9007,9433,8602,6941,11761,10478,2085]),(253753,[3941,13294,10235,12688,9940,6872,12680,12285,13509,11039,1860,9267,12642,3617,15294,5890,9331,7644,13748,8197,7560,10335,10795,12253,12345,6492]),(292558,[6670,5177,12157,14082,14509,13026,12105,13476,7775,15342,13854,7600,8011,13851,7295,4373,15969,8186,13629,14823,11319,14410,5907,15943,12919,10150])]
private def n5_4 : LNR := [(267358,[11798,9242,8169,8800,9531,8491,11296,11163,7437,10375,10202,11450,11537,9109,12882,9517,9191,10801,8447,12700,12350,7887,11532,12233,10835,10383]),(239891,[9205,9852,8689,12864,9176,7467,4570,14474,12552,6712,16427,6914,10638,6930,5016,8642,8417,16065,8564,11636,5789,6964,10981,8166,9470,3711]),(264366,[14846,8474,12185,7293,9996,12720,8139,10570,11173,11130,13196,4564,14836,5792,11677,7465,8421,8414,7456,8330,12477,19637,11131,8794,4491,11159]),(258212,[5127,14431,12333,14293,5185,10290,11398,5538,4422,6725,15325,14466,10101,11132,7828,10334,7767,5438,7489,9550,11835,13910,12322,7690,14055,9228]),(279921,[7244,13400,9893,14157,10915,13428,10501,13567,17656,13839,12108,7998,11186,11900,13407,12130,12902,5170,4637,9622,14495,3118,9077,8692,7159,11720]),(310394,[13637,14828,12742,6482,10437,8091,11433,11999,12251,11921,12917,10008,14968,12007,11157,20618,13011,7512,17049,14399,6671,10072,13087,10525,11733,10839]),(248607,[6201,11210,11782,4798,16029,5813,12693,5622,7651,6691,10207,6215,5779,9208,8668,13896,11752,12942,11509,4977,14974,7850,5887,11404,11633,13216]),(266463,[13047,6801,8126,12337,10403,13519,7859,12482,9752,17409,6954,16279,9629,6427,4049,18183,10059,10211,5198,6559,7172,11493,7959,13991,10313,10252]),(277451,[14759,14890,6761,10857,11351,19000,13164,7046,7496,10520,8608,9257,11994,16888,14947,10068,10935,14902,11042,6465,7556,9464,6281,11768,9059,2373]),(259963,[9102,12650,13562,10285,9087,12371,7428,3460,7576,9794,3232,10639,13472,10655,5987,4130,16547,15064,11038,15223,7617,6689,13246,7691,6190,17228])]
private def n5_5 : LNR := [(273414,[11986,11444,9347,7901,9070,8630,8351,13413,8846,11474,9748,12237,10116,11084,10985,9160,10196,11562,9731,11150,14360,9457,9835,10387,11962,10982]),(231289,[9701,8835,9585,11226,11537,6953,3598,12382,12221,6738,12565,5237,10984,9294,4862,9919,8245,13977,10924,12231,6442,7675,6854,4686,11162,3456]),(263945,[8542,11158,12013,7357,14342,6016,9988,5126,12051,7546,13197,8819,5923,7711,9550,13958,13044,14586,8910,3625,12850,10661,7241,15063,10467,14201]),(261186,[12020,8997,8569,4426,12299,14720,13809,9147,16278,10619,11376,14005,5841,8722,8140,5298,7167,7013,13822,7837,8862,8726,14113,6160,12113,11107]),(264667,[7702,9613,7335,14152,9211,11587,10751,10588,15577,11796,11073,5228,9125,14516,13925,12997,11855,4363,4873,12025,13910,3587,9517,8956,7969,12436]),(296444,[14064,11304,14106,7472,9682,6407,12887,10441,8681,13177,13705,10706,14335,11735,14017,17190,12849,8390,14384,12713,3777,7027,13433,10308,13086,10568]),(261408,[9983,13751,11691,9971,10066,11847,6802,3532,8212,15378,4422,8408,8522,12687,8141,7413,13322,15423,10162,14399,7694,10156,14102,6462,4744,14118]),(259345,[8522,5316,9181,10401,4181,13948,15893,13092,8594,14559,7691,12945,11487,7076,5037,16201,6725,14243,8095,9290,8166,11031,5946,10377,8301,13047]),(261641,[8909,3139,10250,10770,5898,13738,11810,11750,9892,14097,4260,11073,12609,8563,2809,19099,6008,12128,10604,8637,12035,10542,10468,12710,9520,10323])]
private def n5_6 : LNR := [(259097,[10517,10164,7954,6118,8599,7139,9985,10744,8360,11484,9402,11055,10951,11971,11775,8927,9615,10738,9277,11210,12506,9589,8746,10864,11173,10234]),(303948,[13968,13237,15853,8157,10332,6676,10756,11356,10595,15666,14646,10178,15584,12843,12124,15682,13222,8095,14384,9504,3986,8021,13887,11971,12139,11086]),(260690,[4824,12081,14080,14239,9108,10492,7946,4897,4913,10393,13645,15600,11490,10907,9732,10814,5120,5553,10407,8573,13856,12864,11362,5597,13451,8746]),(259079,[11274,8095,6559,5192,12784,15250,14192,9706,14209,9043,12741,13405,8345,8865,7241,3885,7884,6260,13543,7305,8899,5965,14684,8045,13277,12431]),(263032,[8220,9396,9525,15934,7915,12621,11586,11024,13216,11726,11517,5329,7672,12607,15809,11776,11321,5090,4263,11655,13393,782,10829,9634,8543,11649]),(291389,[6013,4283,9681,13755,14231,10695,15354,12546,8105,14649,14399,7779,7882,12781,7577,6624,14401,9464,14581,16030,10394,16084,6061,13706,12062,12252]),(261769,[10739,13042,10277,12201,9040,11039,5342,2824,7814,12224,3898,10940,9223,9589,7822,6828,15437,14795,10639,14754,6715,9351,12700,7890,7442,19204]),(281830,[15630,13878,5454,13052,11831,18395,13618,7239,6705,6601,8257,9852,12063,15574,15289,11222,10517,14607,14791,7651,10599,10023,7124,12159,7102,2597])]
private def n5_7 : LNR := [(276402,[11560,10115,10683,7397,8406,9442,9768,12140,9879,11026,10343,12090,11103,10332,11390,8246,10894,11793,8851,12412,14247,9508,10030,11650,12856,10241]),(262108,[16077,8610,12092,8835,12943,12718,7820,12858,7594,7733,9605,5367,13905,6834,13659,9191,9375,6996,5572,8451,10130,17311,11086,7550,6993,12803]),(258681,[14496,8331,13296,7968,12087,13097,8687,12856,7131,7704,11141,4882,13773,5571,13227,8945,8455,6700,7881,8818,12195,16836,10716,8225,4222,11441]),(238956,[8511,9719,10119,10436,10025,7993,4676,14860,12423,5639,14776,7551,10255,9280,5557,9505,7967,15377,10152,13455,5641,6957,7579,5541,9774,5188]),(264405,[8370,9358,9973,14397,8894,12197,10275,11776,14073,9391,10089,7618,6112,15226,16103,13484,12858,4487,3941,11419,12482,3332,9061,9579,7442,12468]),(291618,[14045,12538,14930,6970,8291,7863,11442,12521,7450,11818,14096,9600,12897,12144,10968,16679,14166,6491,15563,11048,4347,6683,15148,13255,10682,9983]),(251885,[7828,14323,9475,13062,8056,3745,11514,11699,14935,12699,707,7603,9433,5314,14286,7251,10653,7612,11278,7359,7322,13989,10780,12262,13720,4980])]
private def n5_8 : LNR := [(274111,[11363,9913,10717,7128,8665,8869,9080,12295,9501,10792,10135,13307,10487,11322,11810,8381,10710,11737,9352,12276,13814,9778,9191,11349,11185,10954]),(240809,[9182,8315,12108,10588,9439,10542,2935,13993,12519,5961,13069,7156,9167,9803,6016,10333,9388,15730,9386,11958,6195,6887,8503,5639,12290,3707]),(260213,[17780,8387,13575,9345,10034,12886,9806,11877,7235,7567,10630,3679,14078,6267,12063,8302,9943,6710,6100,7921,10492,16588,9172,7647,8989,13140]),(256120,[3022,13013,13851,13284,7789,9810,7041,5753,6141,9260,14472,16286,13551,14799,7632,7931,7639,5397,8805,6282,10275,13635,11428,8914,10634,9476]),(257259,[14113,9729,9059,4523,12915,12142,13779,8410,17523,11320,10929,13000,6584,10293,4039,4228,6628,5583,12478,8514,9463,9672,13447,9022,9490,10376]),(257841,[8194,4106,5828,10233,8661,12266,11814,12818,7370,17779,7355,15223,10231,6471,7276,18256,6172,14157,7884,8692,7051,12193,8564,9381,7088,12778])]
private def n5_9 : LNR := [(270591,[12053,11106,10033,7425,7506,9314,9479,11162,9388,12694,10073,10791,10348,9746,11550,8326,11171,11073,9038,11479,13330,10051,8867,11042,13539,10007]),(239060,[10232,10568,11020,11378,12334,9050,2944,12441,12145,7883,15250,9365,7893,5334,7556,9102,8031,13373,8302,14765,4002,6883,5917,9239,10018,4035]),(276409,[9640,9303,14266,10817,12610,7286,13405,4759,12224,7664,14009,8421,8144,6432,10275,13712,14184,17861,11124,2887,15144,9290,7717,9989,11100,14146]),(258574,[6989,11808,12972,15704,5887,8407,7303,4186,6002,8351,14791,17381,12104,12749,9850,10990,4743,5588,11377,8052,12814,12933,8803,6204,12362,10224]),(264386,[9166,11962,11339,11224,12280,10819,8868,1725,7751,10146,2427,9680,14395,11155,7433,6420,14954,15125,9339,16245,8355,6777,14862,6773,9603,15563])]
private def n5_10 : LNR := [(278858,[11408,12046,10638,7986,9864,9406,8911,13877,9297,10817,9405,11869,9880,10785,10478,9537,9971,11247,8899,12182,14172,10163,11930,12555,11532,10003]),(294953,[16315,10927,15958,8676,9855,5107,13454,8753,9860,12928,13694,12544,12992,9325,13381,16416,12155,6964,15725,14886,6250,7147,12380,9838,10346,9077]),(262253,[9025,11436,13245,8425,16412,6617,12502,4373,8872,7632,11128,6529,4465,7771,10204,14605,8002,14414,10528,5901,13568,8218,7461,14370,12923,13627]),(298656,[7637,4266,11041,15495,14198,12871,11630,12425,8449,15278,14048,7834,8970,13649,8901,5195,15828,10190,14527,13638,11311,14492,6925,14341,14406,11111])]
private def n5_11 : LNR := [(278111,[12451,10479,12375,10386,8831,9026,9515,12248,10483,9349,7663,10471,11801,11975,8939,8630,10813,11164,9693,11187,13708,9932,10953,12695,12963,10381]),(236738,[8992,7783,10974,10359,13167,6551,3879,13894,13422,5263,11930,7844,11429,10485,6815,9623,8604,15393,8624,12257,3124,8128,7081,6233,10158,4726]),(274501,[4457,8320,7096,11497,12071,10131,10953,12222,15683,7356,11688,9107,12974,16214,16298,12651,11004,5949,2953,12214,12538,7387,13816,13484,4656,11782])]
private def n5_12 : LNR := [(289127,[10484,10387,13395,8746,9769,11324,8793,12926,12097,10167,9489,12675,10793,11819,11618,9655,10518,12972,10942,11409,13917,10989,10534,11545,11368,10796]),(248200,[13769,6247,8030,3253,9444,10736,12253,6526,16491,12289,12977,12022,5818,10841,5710,4095,9028,5823,14353,9102,11750,11198,13861,8770,5730,8084])]
private def n5_13 : LNR := [(285580,[12269,13084,10601,10998,10934,9963,9362,13142,11188,9620,9869,13019,8878,11741,8716,11926,12058,10607,9581,11225,12786,12740,11320,8315,11067,10571])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 26 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10309 2763162506 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10309 2763162506 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 67108864 10309 2763162506 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,1,3,4,5,6,7,8,9,10,11,15,16,20]
private def cSh6 : LNN := [[11,0,1,0,2,3,4,5,6,7,8,7,11,2],[0,11,1,1,6,2,3,4,5,11,7,8,7,3],[1,1,11,0,4,5,6,2,3,9,10,10,9,5],[0,1,0,11,3,4,5,6,2,8,9,11,10,6],[2,6,4,3,11,0,1,1,0,2,3,7,8,7],[3,2,5,4,0,11,0,1,1,6,2,11,7,8],[4,3,6,5,1,0,11,0,1,5,6,10,11,9],[5,4,2,6,1,1,0,11,0,4,5,9,10,10],[6,5,3,2,0,1,1,0,11,3,4,8,9,11],[7,11,9,8,2,6,5,4,3,11,0,2,3,7],[8,7,10,9,3,2,6,5,4,0,11,6,2,11],[7,8,10,11,7,11,10,9,8,2,6,11,0,2],[11,7,9,10,8,7,11,10,9,3,2,0,11,6],[2,3,5,6,7,8,9,10,11,7,11,2,6,11]]
private def cU6 : LU1 := [[],[(7,7,9,20000),(7,7,9,20000),(8,11,11,20000),(8,11,11,20000)],[(4,8,10,20000),(8,9,12,20000),(8,9,12,20000),(4,8,10,20000),(4,8,10,20000),(4,8,10,20000),(6,9,13,20000),(7,10,13,20000),(7,10,13,20000),(6,9,13,20000),(8,9,12,20000),(6,9,13,20000),(6,9,13,20000),(8,9,12,20000),(7,10,13,20000),(7,10,13,20000)],[(4,9,12,20000),(4,9,12,20000),(4,9,12,20000),(4,9,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000),(6,11,12,20000)],[],[],[(8,12,13,20000),(8,12,13,20000),(8,12,13,20000),(8,12,13,20000)],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(78760,[2852,2393,2425,2106,2598,2409,2213,2662,2195,3162,2752,2700,2591,1808,2424,2270,2151,2251,3064,2526,2221,2742,2304,2488,2313,2394,2662,2295,2653,2276,2148,2712]),(86255,[3272,1104,2450,2918,1804,1940,2582,2857,3671,2370,2253,972,2799,2304,2755,3302,2893,3005,3716,2621,2095,3532,2486,3831,2982,2381,2732,3131,2524,1934,4764,2275]),(92209,[2869,2475,2784,2875,3712,1990,2415,1807,2667,3339,2801,3186,1383,3792,2260,2719,2540,2350,2952,3650,3503,2992,3393,2918,1476,3908,4193,2633,3637,1934,3305,3751]),(87633,[3639,1418,2513,2834,2449,2979,2666,2205,3446,2869,2433,944,2944,2304,2878,4245,2624,3327,3157,1919,2129,3699,2392,3454,2868,2231,2580,3103,3429,1860,4194,1901]),(83512,[3346,3234,1613,2880,1657,3673,3491,2678,2313,1735,2774,2389,3313,2975,2276,1550,2555,4047,1646,3198,2259,3340,1780,2737,1524,4141,3245,2129,1415,2318,2629,2652]),(91878,[1104,3919,2713,2069,2936,3243,4169,3474,2890,3340,4105,1856,3522,2063,2119,2086,3140,2623,2807,2651,3360,3082,2587,2917,2615,1934,2377,2629,3683,2988,3289,3588]),(84712,[3978,3538,2178,2118,4251,3870,1939,1607,2951,2763,2004,1976,2007,1847,2866,1905,3631,2852,1343,2964,2329,2290,3969,1945,3476,1736,2568,2771,2554,3191,2967,2328]),(83560,[1738,3977,2601,3104,2364,2442,1410,2055,3294,1589,3026,1878,2456,2658,2913,3563,2640,3104,3904,2699,3136,1511,1344,1952,3183,2097,4143,2761,2093,3235,1961,2729]),(81190,[1242,2467,2470,3220,3346,2633,3062,2500,2147,1125,3662,3045,2432,2755,4004,2263,2014,1305,2901,2068,1450,2761,3725,1546,2354,3468,1800,3227,2399,2686,3348,1765]),(88383,[3255,2354,3606,2434,2455,2579,2089,1700,715,1978,2667,3727,4383,3055,2855,2932,3638,3232,2716,3041,3177,3147,2525,3008,1649,1380,1859,3350,2949,3928,2791,3209]),(81451,[2955,3541,3038,1862,685,2224,2655,2737,3042,1599,2447,2572,2279,3023,3127,3761,1578,1902,1090,3234,3175,2631,3597,2597,3416,2098,1934,2042,3623,1685,1944,3358]),(88738,[2938,2266,3129,2544,1835,2452,2532,2118,718,2738,2452,3180,2857,3174,3252,3492,4234,3208,3248,3458,2745,3793,2839,2733,1955,1868,1843,2989,2924,4582,1966,2676]),(89913,[2972,1544,2658,2034,3992,2962,1933,4627,2804,2910,2379,2144,3372,3947,3455,2631,2498,2332,2539,1682,3648,3396,2601,3132,3806,3598,2699,2325,2046,3466,1218,2563]),(87683,[3429,3309,2252,2347,1830,4014,3746,2710,2773,2238,3133,3079,2566,2296,2960,2416,2763,3484,1609,3499,2490,3600,994,2859,1912,4725,3249,2666,1937,2519,2261,2018])]
private def n6_1 : LNR := [(80428,[2394,2214,2814,2330,2908,3065,1971,2881,2620,2638,2662,2970,2586,1940,2063,2078,2710,2441,3073,2454,2701,2697,2374,2669,2062,2188,2591,2411,2893,2192,2382,2456]),(94178,[3019,2634,2779,3849,3871,2004,2988,2066,2629,3113,2462,2780,1571,3363,3083,2341,2376,2755,3086,3681,3994,3579,3320,3293,1667,3845,3665,2346,4362,1882,2246,3529]),(89760,[3602,2268,2781,3377,3905,1324,2893,1878,2436,3177,3145,2502,1609,3616,2567,2317,2902,1736,2547,3092,3436,2842,3193,2751,1792,3520,4600,2607,3868,1758,2394,3325]),(87288,[1816,2359,3509,3504,3538,2893,3045,3818,1557,1415,4212,3168,2344,2773,3819,2646,1775,2294,2806,2652,1645,2656,3806,1592,2510,2825,2025,3388,2177,2309,3900,2512]),(84208,[3379,2885,1704,2186,1682,4127,3521,2317,1979,1997,3307,3287,2637,2195,2584,2205,3104,3829,980,3020,2289,3175,1737,2327,2035,4058,3575,2387,2093,2097,2949,2561]),(87648,[1708,3866,1938,1824,2290,3004,3461,3240,1379,3591,3620,941,3040,1959,2241,2151,3523,2139,3595,2571,2874,1934,2390,2718,3357,3558,2286,2312,3567,3558,3042,3971]),(84585,[3660,4598,2211,1730,4501,2712,2669,1985,3962,2346,1750,2469,1794,2081,2971,2399,3452,2695,2068,2333,2161,2699,3532,2829,2378,1687,1980,1844,1379,3398,3380,2932]),(84088,[2189,3316,1712,3585,2534,2320,1547,2344,3755,1574,2369,2450,3576,3544,2112,3045,1570,3309,4126,3098,2622,2198,1727,784,2852,2014,4015,2945,2003,3381,1910,3562]),(82511,[2681,1142,3617,826,2912,2692,1871,3317,3117,3226,2921,1849,2126,3668,3920,2670,1510,2886,858,1392,3238,2691,2294,2561,3211,2799,2790,2372,2806,3871,1754,2923]),(85290,[2390,2296,3544,1977,2073,1442,2691,1314,981,1902,2195,3381,3385,2565,3513,2503,4060,3022,3181,3128,2794,3876,2239,3230,3234,1765,2496,2957,2453,3980,2180,2543]),(83272,[2547,3255,2248,2461,1257,2661,2581,3308,2795,2160,2801,3000,3402,3149,2834,4228,3132,1754,1795,2266,3208,2777,3680,2517,3444,1887,2024,2557,2589,0,1528,3427]),(87910,[2954,1988,3552,2202,2563,1629,3041,2012,1056,2231,2582,3681,4133,2686,2912,3526,3924,3224,2722,3618,2289,2846,3131,3107,2081,1352,2434,2725,2820,4249,2130,2510]),(89850,[1290,3394,1520,1901,2498,2915,4014,3882,2450,3349,3476,1805,2709,2514,1593,2671,3346,1998,3449,2779,1874,2824,2584,3244,3351,3104,2542,2975,3892,3936,2440,3531])]
private def n6_2 : LNR := [(79977,[2954,2104,2237,2571,2472,2720,2264,2999,2257,2960,2784,2539,2342,2335,2425,2282,2496,2489,3166,2781,2172,2544,2616,2360,2403,1938,3039,2354,2577,2303,1853,2641]),(88054,[3551,1022,2553,2654,3176,2462,2965,2487,3515,2694,2425,1101,3622,1990,1841,4491,2942,3079,3629,2501,1881,3282,2845,3141,3133,2734,2554,3265,2507,1789,4237,1986]),(86597,[3602,4788,2340,2027,4528,2813,2111,2884,2563,2473,1841,1939,1632,1547,2894,2693,3684,3184,2183,3185,3054,2108,4019,2721,3164,1950,2495,2610,1816,3100,2799,1850]),(85383,[2094,3831,2609,2439,2953,2232,1868,1389,3583,1931,2974,3020,3398,3027,3275,3422,2086,3952,3678,1996,2467,1746,1862,921,2896,2302,3696,1921,3258,3119,2624,2814]),(78464,[1148,2470,2450,3714,2996,2475,2830,2175,1421,809,3383,2536,2199,2921,2948,1388,1389,1946,3058,1625,1938,3246,3743,2148,3093,3115,1985,3554,1825,2537,3266,2133]),(83722,[3125,3045,2463,2680,1738,3483,3419,2635,2935,2107,3781,2266,3188,2023,2969,1105,2848,4013,1735,3438,3424,3201,1289,2832,1583,3797,2737,1859,1563,1951,2753,1737]),(89564,[917,3289,1897,1633,2554,3305,3679,3853,2064,3485,3571,1935,3422,2435,1856,2014,3312,2013,2216,2741,2416,2189,2828,2740,3412,2268,3536,2402,3731,3757,4091,4003]),(87350,[3271,3571,4571,3803,946,2623,3050,2927,3026,3876,1952,3345,2600,2460,1477,2359,2952,2635,3080,608,2285,2325,3815,2654,2266,3353,3095,2157,2312,3098,2791,2067]),(76467,[1366,1836,2867,3735,2845,2142,3002,2015,2667,4162,1206,2334,1850,3153,2412,2820,3100,2587,1432,3122,3001,1708,1138,1280,2604,2049,1254,3093,2694,2163,3058,1772]),(82492,[2595,2489,2011,3198,3268,2499,3044,2909,2953,3763,1759,3767,2296,3728,2895,2157,3260,2096,2668,2769,2953,1643,631,1961,2977,2249,1002,3481,2678,2034,3301,1458]),(87816,[2644,3251,4137,2445,1198,3386,4076,2867,3082,3958,1287,3731,2456,2280,2139,2240,1733,2920,3640,1267,2745,1985,3499,3552,2402,3002,2627,3321,2031,2943,2236,2736]),(88745,[1934,3397,2343,3114,2768,3354,1958,1782,4289,1824,3106,3458,2755,2696,2648,4039,1867,3818,4051,2543,3053,1435,1534,1517,3131,2396,3627,2694,2601,3526,2291,3196])]
private def n6_3 : LNR := [(80960,[2647,2834,2888,2386,2651,2385,1997,2968,2280,3005,2797,2841,2626,1616,2284,2465,1960,2639,2833,2717,2350,2555,2297,3027,2338,2526,2714,2655,2841,2278,2209,2351]),(88324,[756,3935,2062,1423,2191,2910,3522,3046,2544,3757,3352,1849,3003,2959,2049,2071,2914,1844,2725,2552,2209,3088,2701,2976,3219,2479,3463,2162,3808,3839,3958,2958]),(81767,[3385,4129,1736,2671,3891,2384,2543,2494,2671,1841,1138,1520,1639,2059,2432,1691,2432,3278,2165,2915,2952,2782,3824,2767,3088,1688,2407,2537,1677,3535,2849,2647]),(93185,[2258,3565,3489,3619,2662,3064,1881,2641,4168,2183,3674,2700,3505,3119,3099,2859,2401,4185,3787,3322,3432,2003,1811,1663,3354,1399,3705,2982,2560,2578,2364,3153]),(80772,[2173,1906,3135,3109,2614,3408,2489,2584,1525,1069,3826,2456,1537,2314,3805,1805,2088,1874,2810,2894,1826,1773,4047,1269,2848,3234,1881,3054,3063,2630,3528,2198]),(82730,[3148,2978,2265,2048,1807,3620,3116,2517,2079,2531,3100,2467,2598,2843,3012,2245,3094,3842,2061,2912,2415,3405,1591,2374,1757,4232,3077,1562,666,1371,2990,3007]),(82802,[2573,3570,1410,2508,778,2053,2648,3100,3163,1936,2510,2981,2828,2792,2642,3850,2340,1910,1709,3037,3892,2962,3773,2306,2925,2556,1410,3056,3299,1465,1747,3073]),(88233,[3370,3044,4191,2784,1861,3318,3089,2419,3193,3199,809,3768,3774,2754,2126,1738,2523,2074,3236,1351,3216,1905,3638,2499,2439,3267,2842,2659,2572,2932,3288,2355]),(89836,[3084,1306,2857,1307,3352,3128,2134,4069,3097,2946,3516,3146,2059,3696,2672,3153,1895,2909,1977,1594,3989,2889,2729,3570,3782,3205,2757,2494,2100,4194,2020,2210]),(80831,[1836,2342,2088,4559,2963,3099,3156,3142,2165,3993,1252,3070,1661,3813,2684,3024,2709,2467,1735,3217,2507,1796,626,2419,2399,1685,1441,2803,2933,2562,2704,1981]),(84262,[1511,2597,3128,3565,3284,3520,2762,2510,1939,1137,3752,2988,2027,2963,3593,2120,1598,1763,3573,2571,1545,2819,3883,2253,2652,3460,1613,3216,2194,2375,3314,2037])]
private def n6_4 : LNR := [(80992,[3086,2511,2561,2123,2524,2540,1829,3014,2566,2749,2694,2812,2767,2107,2475,2453,2223,2242,2940,2792,2519,2154,2322,2644,1775,2552,2284,2352,2920,2719,2770,2973]),(87471,[3763,1435,3143,2910,2307,2683,2946,2778,3612,2291,1851,784,2790,1863,2715,4170,2749,3148,2429,1713,1807,3846,2355,2966,2939,2606,2490,3227,3656,2488,4111,2900]),(91182,[2953,2393,2384,3495,3607,1438,2183,2528,2375,3130,1802,2803,1838,3175,3202,2102,3212,2474,2402,3178,3377,2747,3240,2657,1747,3925,5268,3309,4594,2447,2239,2958]),(89603,[2547,2626,2867,3721,4071,919,3174,2043,3022,2775,2616,2606,2149,3116,2913,1744,3325,2597,3178,2353,3918,2706,2986,3460,1472,3708,3386,2460,3900,1303,2117,3825]),(80973,[2350,954,2709,2508,2054,1950,3148,1970,3783,2585,1939,897,2625,1071,2017,3839,2477,3412,2318,2642,2978,3264,2437,2399,2348,2591,2597,4031,2729,2227,4049,2075]),(84008,[2821,2702,1975,3552,1982,4553,3810,2823,2581,1816,2554,2569,2336,2386,3322,2523,2689,3287,953,3586,2494,2648,905,4133,1459,3133,3156,1835,1893,2766,2304,2462]),(90593,[893,3004,1992,1929,2563,3409,3724,3504,2386,3572,3226,2315,3259,2054,1968,2425,3724,1695,2741,2862,2910,2624,2977,2742,3755,2351,3400,2077,3222,3066,3716,4508]),(87601,[2907,2540,3682,2338,2070,2105,2290,814,1266,3259,3252,2812,3329,3404,3736,3206,4202,2681,2617,2797,2379,3449,2294,3005,1972,1896,1943,3880,1936,3844,2198,3498]),(81591,[2850,3498,1282,2750,650,1899,2815,2896,3277,1786,2849,2903,3015,3055,2672,3415,2118,1471,1868,2743,3266,2835,3841,3059,3476,2017,1719,3107,3065,1405,1273,2716]),(84952,[2947,2399,3732,1979,2154,1604,2762,1135,483,1700,2578,3124,3390,3048,2798,3109,3795,2155,3413,3371,3184,3856,2012,3042,2747,2122,2564,2808,2181,3879,2285,2596])]
private def n6_5 : LNR := [(79851,[2754,2480,2495,2539,2667,2454,2080,2989,2526,2936,2656,2906,2556,1547,2428,2373,2489,2446,2821,2306,2204,2636,2463,2656,2249,2432,2534,2483,2937,2275,1787,2747]),(86321,[3526,1341,2099,3272,2127,1588,3123,2725,3632,2805,2388,688,3133,1659,3188,3840,2742,3353,3231,1720,2294,2732,2347,3678,2826,2737,2966,3359,2662,2339,4163,2038]),(91137,[2969,2097,2086,3268,3518,1089,3259,2698,2811,3127,2549,3368,1324,3474,2698,2876,3240,2228,2759,3264,3993,2421,3436,2440,1289,3624,3935,2882,3787,2168,2707,3753]),(92377,[3184,2373,2738,2907,3859,2241,2443,2525,2576,2188,2180,3173,1880,3449,2866,2293,2750,2344,3369,3048,4350,2357,2990,3528,1071,3667,3967,3151,4263,1910,3073,3664]),(85208,[1238,1990,3459,3598,3642,3587,2992,3108,2389,1299,3239,2773,2810,2614,4163,2723,2942,1437,2552,2173,1404,2067,3913,2235,2455,3225,2139,3954,1657,2354,2510,2567]),(84461,[3260,2601,1517,2815,2031,3716,3382,2827,2798,1916,2620,3431,3285,2658,2701,1777,3492,3781,823,3189,2105,2927,1201,2508,2162,4079,3155,2035,1945,2360,2641,2723]),(87650,[2824,1457,2815,1856,3816,2431,2189,2865,2948,3280,3574,2067,3038,3789,1942,3128,2176,3013,1627,2178,2953,2590,3196,3326,4363,3889,2208,1973,2604,3803,1056,2676]),(87434,[2836,1593,3259,2711,2213,1820,2516,1578,1077,2642,3083,3516,3211,2466,2937,3075,4651,2648,3178,3822,2839,3098,2557,3329,2835,1303,2616,3108,1615,4021,2312,2969]),(84191,[2572,3126,2206,2393,899,2278,1830,2752,4003,1591,2292,2828,3227,3544,2970,2541,3066,1536,2296,3860,2905,3001,3536,3070,3663,2276,1989,2204,3484,1350,2323,2580])]
private def n6_6 : LNR := [(81044,[2342,2638,2838,2027,2927,2095,2603,2737,2615,3203,2908,2750,2659,1957,2118,2957,2473,2428,2780,2784,2552,2664,2731,2253,2361,2400,2668,2977,2359,2027,2021,2192]),(86087,[3656,1517,2251,2340,2156,2456,2945,3182,2767,1797,1658,1247,3302,2042,2313,3963,1977,3871,3603,2361,2800,2561,2883,3495,2474,2341,2516,3662,3354,1935,4583,2079]),(88188,[2877,2856,3563,2609,3860,1860,2853,1640,2753,2574,3185,2119,1439,4338,2766,2200,3020,2294,2401,1984,3268,2783,2461,3896,1444,3169,4023,2745,4372,1223,2514,3099]),(88497,[1820,3682,2539,3187,3015,2632,1668,1883,4439,1341,2744,3455,3136,2538,2518,3501,2625,3803,3957,2630,2726,1896,1613,1027,3217,2893,3746,2388,3206,3463,2196,3013]),(84547,[1802,1986,3169,4073,3019,2148,3292,3402,2011,1386,3878,3185,2496,2233,4310,2110,2127,2388,2379,2255,1221,1530,3982,2128,2537,3107,2016,3656,1920,2620,3241,2940]),(82279,[1871,2338,2307,4277,3456,2512,3138,2929,2454,3900,1073,3846,2203,3523,2537,3091,2568,2670,1930,3281,2442,1731,1199,2453,2971,1830,960,2048,3094,2410,3227,2010]),(87891,[2959,791,2595,1710,3654,3367,1472,3208,3173,3140,3650,2993,2745,3738,2371,3649,1585,2512,1782,2042,4301,2539,2816,3262,3271,3512,2268,1945,1709,4128,2056,2948]),(86880,[3378,2813,4210,3839,996,3060,3298,2155,3316,4035,2237,3697,2214,2782,1096,2209,2765,2101,3031,1461,2219,2392,3696,2591,3000,2738,3325,1606,1997,3212,3036,2375])]
private def n6_7 : LNR := [(80347,[3045,2551,2674,1983,2687,2237,2808,2690,2495,3027,2745,2613,2794,2207,2514,2383,1913,2396,2591,2189,2160,2737,2207,2061,2298,2318,2869,2575,3124,2761,2070,2625]),(89256,[3250,879,1882,3041,2301,2777,2341,3061,3549,3087,2082,1414,2816,1593,3285,4065,2773,3465,3543,2036,2227,3910,2759,2902,2926,2581,3042,3712,3219,2186,4314,2238]),(82952,[3659,4161,1782,1753,4476,2057,2632,2182,3729,2456,1691,2648,1446,1789,2947,2295,3385,2906,1872,2614,2192,2430,4044,2644,2659,1634,1808,2082,1215,3171,3403,3190]),(89346,[2049,3589,2349,3710,2597,3250,2250,1664,3696,1912,3079,3365,2705,2515,2348,3943,1888,4480,4216,2213,3252,1492,1890,1487,3435,2606,3436,2768,2702,3480,1685,3295]),(87135,[2410,2906,3961,3232,1686,3796,2774,1731,3326,3683,1350,3547,3322,2417,1842,1906,1769,1708,2766,1735,3308,2250,3782,3372,2771,2880,3763,3119,2041,3113,3017,1852]),(85263,[2821,2587,3115,3265,3497,2422,2771,2702,2115,4243,1975,3534,2343,3979,2653,3158,2340,2560,2227,3677,2119,1664,1135,2242,4308,2446,1928,2112,2774,1207,3548,1796]),(79809,[1700,2467,2985,3364,3034,2774,2673,2454,2299,4444,1520,2610,1677,4092,2136,2716,2732,2857,1953,3728,2634,1947,1362,1564,2756,2117,1113,3206,2871,1791,2963,1270])]
private def n6_8 : LNR := [(82121,[2889,2800,2615,2463,2841,2111,2298,2580,2070,3036,2571,2401,3306,1950,2734,2368,2069,2740,2828,2599,2211,2303,2473,3031,2662,2986,2225,2680,2927,2439,2068,2847]),(90139,[472,3031,2481,1408,2423,3722,4385,3152,2615,3697,2922,2728,2840,2399,1933,2046,2798,3109,3272,2839,2584,2563,2853,3426,3205,1845,3090,2663,3550,3015,3154,3919]),(85237,[3811,4506,2148,2148,4212,2902,2833,2808,2737,2388,1624,1836,1443,1363,3146,2773,3485,2816,2325,3241,2964,2049,3950,2800,2780,1452,2791,2489,1739,3211,2691,1776]),(84137,[3168,3588,2210,2848,881,2914,2427,3412,2808,2146,2753,2956,2793,2996,2773,3688,2703,1542,1417,2793,2979,3401,3634,2544,3829,1650,1909,2709,3067,567,1636,3396]),(89061,[3469,3557,4336,4111,1170,3067,3254,2350,3148,4072,1865,3444,2508,2419,1291,2057,2889,2329,3348,1036,2638,2457,3799,2749,2480,3736,2915,2264,2247,3545,2559,1952]),(85637,[3060,858,2275,1581,3476,2776,2065,3024,2639,3102,3818,2333,2556,3907,2654,3046,1907,2349,2023,1871,4309,2553,2908,3248,3948,3241,2491,1822,1944,3902,1965,1986])]
private def n6_9 : LNR := [(84917,[2651,2935,2669,2390,2871,2473,2002,2752,2334,3193,2439,2853,2986,1994,3015,2640,2293,2278,3192,3106,2451,2793,2519,3333,2945,3082,2772,2491,2520,2446,2131,2368]),(90908,[4243,1721,2242,3033,3109,2249,3408,2989,3820,2545,2991,2030,3309,2558,1784,4562,2849,2441,3241,2282,831,3505,2209,3442,2912,2758,2484,3495,3402,2728,3715,2021]),(81496,[3681,2783,2297,2425,1677,3753,4244,2006,2520,1767,3669,2343,2799,2502,2402,1711,2948,3193,1723,3587,2421,2779,960,2770,2070,4003,3067,1482,1594,2321,1981,2018]),(86929,[541,3436,1354,1645,1876,3138,3563,3196,2203,3557,3688,1179,2957,3053,1854,1598,3092,1520,3336,3105,2754,2694,2732,2885,3476,2350,3434,2357,3474,3493,4133,3256]),(83564,[2788,2604,3001,3003,2325,1415,1917,1654,691,1791,2440,2888,3540,2917,2139,1969,3466,3036,2862,2512,3168,4314,2147,2671,2518,1623,2336,3550,2142,4154,2773,3210])]
private def n6_10 : LNR := [(82636,[2590,2674,2648,2577,2755,2614,1622,3095,2498,3005,2834,3269,2570,1929,2228,2539,2406,2606,2477,2417,2611,2577,2299,3381,2320,2409,2427,2922,2691,2461,2366,2819]),(82635,[1644,1755,2657,3631,2686,3229,1986,3019,2604,1053,3796,2733,1396,3397,3267,1663,2183,1845,3458,3288,843,2486,4011,2588,2630,3186,1617,3136,2046,2791,3425,2586]),(82984,[2733,3419,2212,2089,2248,3806,3470,2327,2613,2002,3675,3047,3052,2709,1958,2556,3441,3430,1655,3156,2145,3763,1492,2671,1429,4380,3222,1687,1352,1460,2269,1516]),(90858,[3210,1535,3164,2134,3479,2492,2633,3235,3596,3710,4199,1977,3393,3653,3347,1860,1831,3034,2255,2626,4617,2851,2813,2900,3138,2873,2205,2039,1888,3492,2218,2461])]
private def n6_11 : LNR := [(80648,[2583,2567,2260,2409,2689,1921,2285,3031,2768,2744,2336,2737,3006,2488,2487,2302,2023,2405,3112,2708,2174,2977,2254,2498,2275,2204,3069,2442,2209,2719,2085,2881]),(90634,[3656,1745,3591,3938,2444,2131,2517,3283,3970,2283,3069,825,3630,1637,2442,3192,1953,3638,2613,2960,2927,3492,2058,3109,2967,1878,2681,3682,3210,2363,4445,2305]),(85001,[3046,3174,2377,2462,2044,4032,2853,3421,2148,1710,2020,2762,3453,2492,2890,1925,2572,3938,639,3663,2614,2943,1797,3068,1309,4393,3102,2014,1864,2601,3010,2665])]
private def n6_12 : LNR := [(81411,[2748,2053,2802,2164,2516,2714,2218,2652,3209,2557,2764,3021,2367,2412,2567,1783,2814,2579,2907,2550,2204,2846,2405,2156,2464,2352,2186,2357,3276,2490,2416,2862]),(80623,[1505,3161,4000,3433,3388,2447,2402,2600,1897,1000,3660,2060,2319,2959,3979,2272,1881,1890,1672,1299,1025,2098,3612,2374,2340,3073,2154,3202,2292,2594,3280,2755])]
private def n6_13 : LNR := [(82782,[2620,2774,2579,2627,3004,2750,2009,3103,2496,3093,2671,3226,2935,1876,2962,2589,2780,2320,2941,2197,2490,2702,2294,2972,2205,2316,2477,2232,2759,2294,2098,2391])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 32 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2660 226419200 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2660 226419200 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 4194304 2660 226419200 cN6 5 9 = true := by decide
private def leafMasks : List Nat := [1089279,1150463,1154935,1089471,1163252,1177585,1150971]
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
    if 11523 <= scb && scb <= 11702 then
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
private def lw_0 : List Nat := [8032,961,81570,16035,335236,36037,21126,4032,8035,339236,1281,28037,81250,20966,960,339364,1760,1763,96197]
private def lw_1 : List Nat := [84738,4064,4067]
private def lw_2 : List Nat := [81410,12035,32037,16032,1121,327236,21446,1120,335524,88578]
private def lw_3 : List Nat := [1920,1923,92357,8064,8067]
private def lw_4 : List Nat := [338564,336965,327044,325445]
private def lw_5 : List Nat := []
private def lw_6 : List Nat := [2561,84770,23046,1123,21765,3363,84706,23846]
private def lw_7 : List Nat := [338468,82178,337765,2563]
private def lw_8 : List Nat := [84741,96229,88613,21125,24069,96194,1761,3360,336964]
private def lw_9 : List Nat := [332932,83394,36133]
private def lw_10 : List Nat := [4035,24037,12032,331236,81090,1441,21286,330884,329285]
private def lw_11 : List Nat := [334724,333125]
private def lw_12 : List Nat := [331684,1280,2080,88517,2083,92418,12067,12064]
private def lw_13 : List Nat := []
private def lw_14 : List Nat := [22726,2881,963,92421,20965,88549,84773]
private def lw_15 : List Nat := [22085,92450,3683,92386,23526]
private def lw_16 : List Nat := [32069,88514,82338,330468,330085,2883,2081,336932,83714,329284,3680]
private def lw_17 : List Nat := [28133]
private def lw_18 : List Nat := [327844,96258,1440,84677,2240,2243,16067,16064]
private def lw_19 : List Nat := []
private def lw_20 : List Nat := [2721,88610,334468,81858,333925,2723]
private def lw_21 : List Nat := [22886,21925,88581,28069,92354]
private def lw_22 : List Nat := [1443,3523,88546,23686,92389,96293,21445,1921,3520,333124,32133]
private def lw_23 : List Nat := [83554,324932]
private def lw_24 : List Nat := [22566,96261,22245,36069,84674]
private def lw_25 : List Nat := [3041,1283,21285,84709,92453]
private def lw_26 : List Nat := [96290,82018,326468,326245,3043,96226,3843,23366,325444,24133,2241,83874,328932]
private def lw_27 : List Nat := [3840]
private def lw_28 : List Nat := [333700,36101,83106,8096,16099,337700,28101,82786,4096,8099,2560,337764]
private def lw_29 : List Nat := [82946,32101,325700,12099,16096,2720,333924,22246,3361]
private def lw_30 : List Nat := []
private def lw_31 : List Nat := [82626,24101,329700,4099,12096,330084,2880,21926,3681]
private def lw_32 : List Nat := []
private def lw_33 : List Nat := [326244,3040,22086,3521,21766,3841]
private def lw_34 : List Nat := [4128,4131,8128,8131,12131,12128,16131,16128]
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 2048 2776 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 2523 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 8192 9818 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 2041 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 2048 2455 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 8192 10309 26 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 2048 2660 32 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    (hclo : 11523 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11702)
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
      11523 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11702 →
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
  have hφ_clo : 11523 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11702 := by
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
    (hclo : 11523 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 11702)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1423 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11523 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 11702) = true := by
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
    (hscb_lo : 11523 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 11702)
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have hscb_lo : 11523 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 11702 := by rw [gridSumCube_ofSet]; exact hScbHi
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
end Support14H2B2S4T2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  Support14H2B2S4T2Proof.solution_aux
