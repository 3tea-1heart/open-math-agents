import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
namespace Support14H2B4S4T2Proof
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
private def baseH4 : Grid5 :=
  ((true,true,true,true,true), (true,true,true,false,false), rowEmpty, rowEmpty, rowEmpty)
private abbrev LNR := List (Nat × List Nat)
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [0,1,2,3,4,5,6,7,10,11,12,15,16,17]
private def cSh0 : LNN := [[11,0,1,1,0,2,3,4,7,8,9,7,11,10],[0,11,0,1,1,6,2,3,11,7,8,8,7,11],[1,0,11,0,1,5,6,2,10,11,7,9,8,7],[1,1,0,11,0,4,5,6,9,10,11,10,9,8],[0,1,1,0,11,3,4,5,8,9,10,11,10,9],[2,6,5,4,3,11,0,1,2,3,4,7,8,9],[3,2,6,5,4,0,11,0,6,2,3,11,7,8],[4,3,2,6,5,1,0,11,5,6,2,10,11,7],[7,11,10,9,8,2,6,5,11,0,1,2,3,4],[8,7,11,10,9,3,2,6,0,11,0,6,2,3],[9,8,7,11,10,4,3,2,1,0,11,5,6,2],[7,8,9,10,11,7,11,10,2,6,5,11,0,1],[11,7,8,9,10,8,7,11,3,2,6,0,11,0],[10,11,7,8,9,9,8,7,4,3,2,1,0,11]]
private def cU0 : LU1 := [[(3,5,7,20000),(3,5,7,20000),(5,10,13,20000),(5,10,13,20000),(3,5,7,20000),(3,5,7,20000),(7,8,13,20000),(7,8,13,20000),(7,8,13,20000),(7,8,13,20000),(5,10,13,20000),(5,10,13,20000)],[(4,5,7,20000),(3,5,7,20000),(3,5,7,20000),(4,5,7,20000),(4,5,7,20000),(4,5,7,20000),(7,8,12,20000),(7,8,12,20000),(3,5,7,20000),(3,5,7,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(7,8,12,20000),(7,8,12,20000)],[(4,5,7,20000),(4,5,7,20000),(7,8,11,20000),(7,8,11,20000),(4,5,7,20000),(4,5,7,20000),(5,10,11,20000),(5,10,11,20000),(5,10,11,20000),(5,10,11,20000),(7,8,11,20000),(7,8,11,20000)],[(5,5,10,20000),(5,8,13,20000),(5,8,13,20000),(5,5,10,20000),(6,7,8,20000),(6,10,11,20000),(6,10,11,20000),(6,7,8,20000),(6,7,8,20000),(7,9,11,20000),(7,9,11,20000),(6,7,8,20000),(5,8,13,20000),(5,8,13,20000),(7,9,11,20000),(7,9,11,20000),(6,10,11,20000),(6,10,11,20000)],[(5,6,10,20000),(5,9,13,20000),(5,9,13,20000),(5,6,10,20000),(5,6,10,20000),(6,8,13,20000),(6,8,13,20000),(5,6,10,20000),(7,7,8,20000),(7,10,11,20000),(7,10,11,20000),(7,7,8,20000),(6,8,13,20000),(6,8,13,20000),(5,9,13,20000),(5,9,13,20000),(7,10,11,20000),(7,10,11,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(23422,[1265,888,1066,879,685,997,759,942,718,981,1043,1023,876,950,968,717,935,1079,846,889,701,1013,794,789,810,809]),(25268,[1008,962,755,930,1155,889,1010,1281,846,314,493,1107,1587,1323,1001,1346,1494,784,869,1206,779,1188,861,786,737,557]),(25001,[1209,676,685,308,1120,702,468,1005,1253,1494,907,1142,968,593,1142,1304,1151,877,1369,1166,1037,546,1036,847,900,1096]),(26424,[1236,676,579,503,1122,955,421,1138,1491,1551,979,1317,940,463,1368,1336,1237,1115,1238,1041,1020,646,1167,979,837,1069]),(25318,[1081,946,823,1064,1175,800,959,1306,776,442,665,1175,1394,1444,1090,1479,1573,444,720,997,919,1126,955,818,697,450]),(23119,[493,690,542,860,402,603,647,572,620,427,1278,1142,1235,719,1290,677,958,788,854,836,1423,1205,961,1129,1569,1199]),(26293,[709,795,1218,458,1440,1189,1202,1626,616,908,1001,697,866,1308,1325,845,637,1226,1098,580,937,1171,1209,850,962,1420]),(25709,[1015,848,1331,1249,1416,990,985,1164,755,1224,1031,983,1502,573,824,840,289,1070,703,1249,1325,696,726,1431,1221,269]),(26221,[912,1137,555,1020,434,1263,1489,1315,1251,1216,1331,888,1125,1462,692,514,1156,762,1301,1142,1022,434,616,1104,1007,1073]),(21789,[993,946,1094,1084,1036,824,842,1031,1268,478,224,577,442,668,1101,492,1159,723,1142,474,1259,585,572,1141,838,796]),(25095,[1428,828,887,1256,1121,1181,1153,672,927,710,1300,435,1019,465,646,1172,765,653,1052,1213,1230,1342,979,847,356,1458]),(25614,[575,939,555,1296,361,1268,1270,1411,1026,1388,1119,1081,1047,1454,749,603,1059,750,1199,1182,1236,438,757,934,743,1174]),(25916,[595,1347,1258,1349,919,653,908,1338,1045,995,1077,1269,699,507,575,969,1037,829,1462,917,457,1409,1219,866,1259,958]),(23325,[1000,753,362,1218,1228,843,1180,628,435,883,851,901,228,1120,810,1424,803,1214,857,1154,495,607,868,1186,1281,996])]
private def n0_1 : LNR := [(23081,[1255,930,1094,787,595,947,800,929,675,955,986,947,849,990,808,819,926,1038,820,913,723,937,856,818,833,851]),(25740,[1017,813,883,942,1120,830,1082,1111,1011,387,624,1257,1590,1395,894,1518,1618,917,784,1008,817,1158,827,925,677,535]),(24608,[1185,884,452,321,1030,878,478,1220,1222,1534,793,1205,1058,330,1362,1330,1044,839,1235,1073,883,592,1078,720,719,1143]),(25336,[1426,722,602,386,1107,915,195,1089,1435,1377,852,1217,1076,589,1124,1350,918,820,1265,1033,898,503,1263,1158,944,1072]),(23824,[546,934,993,858,1282,917,833,639,1536,892,967,1159,807,1268,810,443,867,1130,269,1449,855,750,1329,259,894,1138]),(22590,[299,668,756,758,525,843,562,603,429,816,956,972,1330,761,1083,811,1052,509,710,779,1210,1155,1036,1259,1388,1320]),(26306,[741,777,1289,526,1330,1034,1060,1668,656,666,1063,710,811,1410,1277,1012,489,1424,1241,552,1038,1087,1244,907,940,1354]),(25783,[616,1413,1485,1140,1078,735,1066,1125,1083,1006,1211,1477,630,532,515,1025,1105,508,1423,861,421,1291,981,877,1223,956]),(26099,[924,1247,509,1124,419,1076,1420,1288,1131,1250,1143,986,1183,1450,663,680,1044,757,1285,963,1175,373,837,1109,925,1138]),(21376,[830,795,1082,1171,1088,762,825,1072,1326,581,290,475,372,666,1059,426,1060,746,1027,629,1141,687,584,1270,654,758]),(22004,[775,978,1118,1301,1110,696,422,1024,1120,714,590,423,288,855,1083,675,1441,886,1016,472,1407,558,735,1077,675,565]),(25943,[767,1084,453,1108,312,952,1445,1404,1140,1317,1190,819,1022,1430,630,752,1130,941,1211,1165,1239,518,842,1124,909,1039]),(25258,[542,1088,1447,1303,945,613,1002,1163,1205,1113,1086,1368,736,573,445,1030,984,692,1389,783,379,1354,1080,859,1145,934])]
private def n0_2 : LNR := [(23608,[1224,857,981,969,728,1017,670,910,743,974,1137,1028,864,1013,893,722,953,1135,911,838,789,1052,819,781,814,786]),(24786,[988,695,655,963,1133,670,1158,1352,1048,562,683,1194,1410,1322,889,1317,1574,634,528,1117,734,1386,742,881,617,534]),(24982,[1212,744,486,420,1067,659,385,1083,1255,1475,830,1125,1004,516,1247,1343,1020,1062,1465,1107,981,605,1224,877,689,1101]),(26470,[914,1492,1041,831,742,1273,1139,427,1155,1594,541,718,744,1259,1417,1018,836,899,1001,950,1213,1608,1314,1088,981,275]),(23828,[681,1218,1055,932,1142,786,722,688,1494,765,896,1238,1005,1229,823,617,661,1086,215,1211,988,589,1273,328,937,1249]),(24199,[587,796,984,977,606,703,515,462,461,897,971,832,1577,871,1396,691,1142,599,772,842,794,1157,1081,1548,1339,1599]),(24188,[1146,875,341,1384,1341,998,1284,473,493,992,730,1205,442,1011,766,1407,747,1237,809,779,537,614,956,1203,1284,1134]),(25650,[598,1307,1308,1218,889,599,949,1045,1325,994,1119,1211,893,560,333,1120,985,974,1521,653,400,1347,1154,950,1277,921]),(25957,[899,1300,572,1124,337,1116,1341,1242,1193,1048,1231,896,1188,1600,845,679,903,695,1438,1036,1066,421,607,1056,991,1133]),(24730,[1002,1016,952,1320,974,1123,912,769,995,845,1415,349,835,540,759,1537,660,715,761,1392,1347,1369,633,738,436,1336]),(21782,[738,806,1143,1310,999,717,792,1036,1250,799,273,433,454,747,1115,587,1267,948,912,473,1183,635,531,1041,730,863]),(26519,[836,988,669,1314,276,1108,1272,1409,1238,1058,1319,1019,975,1652,987,783,857,753,1290,1110,1134,370,899,1204,887,1112])]
private def n0_3 : LNR := [(23142,[1074,941,934,894,758,950,742,859,1008,983,1275,922,830,1077,899,942,754,959,810,702,700,960,696,882,781,810]),(26169,[1144,995,628,1263,1208,593,1147,1232,1087,400,978,1277,1412,1207,1257,1107,1697,723,700,887,851,1347,910,1034,650,435]),(25691,[909,925,1146,1236,1450,878,850,1417,604,1366,1141,796,1472,545,827,777,290,1342,658,1414,1179,894,622,1399,1251,303]),(26169,[898,1519,993,835,962,1031,1036,315,997,1635,531,758,854,1370,1435,960,763,786,1074,1048,1130,1497,1207,1031,1040,464]),(23966,[718,1161,1017,775,1197,735,643,496,1472,602,865,1371,1047,1250,726,375,775,1205,409,1464,1143,721,1250,333,965,1251]),(25068,[1175,847,918,1461,1020,1170,1169,512,869,739,1167,325,1128,456,755,1079,783,1019,1305,1317,1189,1380,1011,891,0,1383]),(24536,[1056,721,272,1502,1318,942,1414,478,637,901,669,1262,530,968,1085,1178,697,1481,1079,864,622,786,627,848,1410,1189]),(25394,[883,1246,1516,1114,903,638,1048,1139,1040,815,1147,1213,704,567,526,1088,925,581,1584,801,444,1107,1402,639,1584,740]),(24037,[987,860,560,1196,1112,668,1660,488,395,927,957,1050,348,948,969,1458,899,1448,716,755,783,398,1169,1044,1053,1189]),(26327,[1237,598,1287,1386,892,1470,1165,757,1109,776,1147,756,793,621,903,1341,675,541,983,1414,1303,1317,874,949,486,1547]),(21835,[770,1099,1322,1139,1157,1125,649,967,972,564,435,489,449,672,1173,566,1336,619,981,566,1125,364,619,1191,776,710])]
private def n0_4 : LNR := [(22964,[1053,774,852,875,849,1117,799,1077,842,987,1094,1021,737,962,983,676,816,854,858,939,770,1040,691,672,826,800]),(26159,[636,828,1352,400,1400,889,1241,1526,549,954,1091,628,1082,1390,1280,914,735,1388,1128,278,886,1206,1090,984,749,1555]),(26029,[905,1181,1161,1097,1341,965,1001,1289,772,1228,1181,930,1449,428,916,827,490,1366,570,1270,1383,788,595,1343,1215,338]),(25872,[878,1531,887,783,779,966,1081,375,960,1700,630,674,622,1318,1461,997,723,889,1010,1170,1298,1604,1334,901,981,320]),(22189,[1022,845,1289,935,900,719,1050,897,1425,547,257,294,464,535,1199,628,1324,1112,1055,693,1017,629,412,1035,1001,905]),(25837,[1337,674,1124,1410,1172,1038,1263,574,1071,779,1332,491,1055,589,944,1282,567,524,1286,1232,1388,1214,874,637,529,1451]),(24161,[1022,684,406,1380,1367,1095,1393,316,356,896,815,1352,466,1056,807,1127,804,1332,1021,914,577,620,1073,1272,1156,854]),(26523,[440,1085,1500,1123,717,895,1135,1113,1429,924,1343,1449,520,483,687,1106,1183,935,1386,941,467,1417,993,1197,1255,800]),(24044,[1062,1165,448,1333,1285,1052,1133,491,502,863,794,1034,500,1119,937,1416,737,1179,853,937,358,568,640,1201,1206,1231]),(26077,[1494,835,968,1374,919,1316,1081,866,964,662,878,822,903,593,520,1140,682,761,817,1229,1502,1471,1039,928,552,1761])]
private def n0_5 : LNR := [(23993,[1234,893,1221,739,784,887,1058,909,695,913,1023,899,891,823,957,883,984,810,1016,1081,739,789,1098,763,1068,836]),(24533,[865,606,905,938,997,1108,1188,1048,790,261,346,1581,1443,1237,790,1154,1298,1091,1045,1066,802,1118,990,1074,435,357]),(25924,[1290,640,574,552,1080,914,362,1177,1539,1434,880,1336,1143,568,1565,1506,935,988,1365,991,956,554,873,767,850,1085]),(23428,[348,1062,698,842,562,1131,467,567,329,690,1166,1086,1255,492,1181,816,1437,779,836,733,1453,944,964,1157,1332,1101]),(26991,[1125,1037,1049,307,1272,1127,1192,1691,829,669,980,647,781,1155,831,946,852,1313,734,674,1138,1396,1277,1241,1082,1646]),(24868,[693,1086,1111,1155,1199,939,865,1410,793,1172,1074,568,1356,584,945,1160,315,1353,530,1630,1021,763,381,1082,1258,425]),(25490,[959,1077,647,1214,253,1167,1279,1257,1300,1290,1108,860,1134,1606,650,760,717,502,1159,865,1248,308,864,912,1157,1197]),(20348,[734,755,1137,1068,1071,642,788,992,1288,678,309,258,352,710,942,544,1067,607,899,525,984,545,816,1304,679,654]),(25340,[1273,937,899,1327,1206,1353,1144,560,924,683,1321,446,1091,473,732,1149,771,629,1295,1194,1311,1416,917,751,138,1400])]
private def n0_6 : LNR := [(23802,[1229,742,1191,918,607,1041,729,919,819,991,1081,862,881,1075,847,871,902,1071,878,908,796,988,881,790,1000,785]),(24916,[772,952,1022,1059,971,1173,1059,909,817,330,615,1007,1773,1167,839,1493,1456,1068,1127,968,770,940,1127,782,284,436]),(24334,[927,1124,902,923,1080,792,762,723,1585,680,709,1239,1008,1083,689,498,738,1166,242,1333,980,874,1444,417,1039,1377]),(22395,[363,661,707,703,587,761,653,489,433,756,987,957,1454,683,1160,656,1059,633,942,766,1129,1102,958,1122,1418,1256]),(26397,[911,930,1223,299,1323,818,1265,1585,571,800,1145,694,774,1243,1164,1041,883,1400,981,456,1174,1084,1247,970,945,1471]),(25426,[600,1530,1474,1107,925,780,1078,1115,1108,833,1251,1204,663,518,576,1140,1047,531,1482,793,360,1093,1212,831,1396,779]),(25616,[804,1097,579,1056,359,1121,1496,1298,1156,1227,1163,877,1189,1467,583,714,978,747,1314,1028,1170,368,731,1072,918,1104]),(21565,[839,798,1205,983,964,806,929,1033,1444,606,189,249,384,644,1050,541,1279,844,907,728,959,712,493,1286,889,804])]
private def n0_7 : LNR := [(24025,[1280,1137,1059,727,638,992,963,943,979,887,859,821,923,821,836,968,977,1189,716,779,850,894,825,1000,1006,956]),(25142,[774,1465,816,705,736,1089,932,594,965,1399,659,535,451,1456,1448,1273,613,753,907,1421,1113,1597,1097,853,1076,415]),(23249,[638,882,1045,768,1153,495,1155,493,1342,824,1078,989,772,1088,689,484,1064,1185,302,1373,869,571,1674,481,758,1077]),(23003,[254,369,673,800,393,671,617,540,918,857,1122,830,1254,812,949,879,1075,822,748,742,1018,1401,1031,1573,1484,1171]),(24977,[1121,790,420,1487,1500,1131,1394,366,521,1046,715,1450,508,1147,855,1259,911,1304,869,640,549,698,746,1206,1278,1066]),(25246,[534,1575,1458,1147,942,678,1113,1208,1067,961,1135,1712,655,402,492,983,947,613,1328,667,595,1219,956,828,1090,941]),(26298,[928,1097,502,1205,484,1238,1303,1443,1167,1332,1330,697,1135,1507,793,588,1001,661,1311,1068,899,450,713,953,1256,1237])]
private def n0_8 : LNR := [(23771,[1212,678,1126,936,663,985,929,1006,660,1118,837,1117,863,926,904,799,881,950,949,881,987,955,973,677,896,863]),(25505,[941,781,985,1068,1079,1117,1143,1261,853,444,533,1046,1630,1272,1048,1611,1455,694,729,1008,691,940,1048,810,811,507]),(24084,[1015,540,720,322,1192,1028,194,851,1389,1237,1160,1244,863,826,1121,1384,841,780,1367,1034,909,495,937,1065,721,849]),(24421,[736,882,845,968,691,764,308,556,395,918,805,704,1545,792,977,862,1360,744,902,917,1101,1208,917,1225,1788,1511]),(26587,[914,980,1424,255,1289,1056,1069,1414,703,632,1208,764,787,1411,986,1065,820,1409,986,460,1217,1060,1105,1198,984,1391]),(25703,[957,1022,1126,1138,1481,658,1007,1265,792,1219,1213,999,1500,609,871,684,348,1287,588,1298,1391,848,661,1372,1125,244])]
private def n0_9 : LNR := [(23425,[1277,771,1132,923,667,986,768,930,662,1043,935,917,864,993,683,854,904,1052,898,900,898,930,897,758,957,826]),(24405,[747,783,897,911,1031,1017,1250,1191,863,468,667,1266,1447,1246,930,1537,1407,632,692,976,724,1134,931,802,490,366]),(23570,[697,1167,1222,582,1355,662,699,321,1478,747,967,1259,968,1330,638,590,886,1042,458,1483,1011,606,926,369,868,1239]),(22624,[317,862,734,705,604,934,593,405,353,810,1076,900,1238,664,1027,779,1288,634,799,877,1181,1117,922,1243,1266,1296]),(26082,[641,862,1114,282,1426,1176,1116,1555,790,1065,1176,776,817,1341,948,997,890,1457,757,297,1096,1392,830,940,869,1472])]
private def n0_10 : LNR := [(23338,[1203,807,1054,994,646,881,784,978,751,1171,920,1036,994,940,773,802,895,1073,791,714,881,918,910,784,769,869]),(26465,[1088,1541,866,628,869,929,1182,431,987,1586,515,861,797,1368,1428,879,794,993,1157,1027,1244,1682,1255,999,914,445]),(24396,[765,1071,946,765,1329,1017,1012,528,1590,932,1028,1083,966,1071,638,456,1105,1122,239,1219,866,760,1340,367,1077,1104]),(22848,[391,566,652,920,505,527,865,496,662,829,1208,781,1358,553,1396,903,1143,711,736,691,1254,1188,845,859,1577,1232])]
private def n0_11 : LNR := [(24515,[1227,869,1143,990,818,1067,908,882,840,905,1191,876,967,975,1279,703,960,959,907,957,622,876,915,896,854,929]),(25010,[987,865,698,1053,1057,1037,1003,1348,918,186,716,1336,1346,1409,1133,1448,1363,481,620,991,893,1149,957,800,769,447]),(24182,[1148,640,414,287,1135,988,240,1158,1261,1284,963,1246,922,459,1054,1134,912,864,1292,1102,821,589,1379,1247,650,993])]
private def n0_12 : LNR := [(23147,[1254,799,1046,875,686,1049,791,982,694,1031,1045,967,848,968,886,715,914,953,848,866,702,973,843,740,861,811]),(25469,[961,819,955,1034,1100,1030,1093,1157,991,447,731,986,1664,1286,996,1560,1583,748,731,880,636,1032,1051,897,686,415])]
private def n0_13 : LNR := [(23652,[1248,1163,881,890,646,955,822,889,889,808,1044,1049,928,899,1024,786,861,1146,871,785,709,1049,770,852,844,844])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 768 26 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWKz cBKz cU0 589824 945 23218650 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWKz cBKz cU0 589824 945 23218650 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWKz cBKz cU0 589824 945 23218650 cN0 5 9 = true := by decide
private def cP1 : List Nat := [0,1,2,3,4,6,7,8,10,11,12,15,16,17]
private def cSh1 : LNN := [[11,0,1,1,0,3,4,5,7,8,9,7,11,10],[0,11,0,1,1,2,3,4,11,7,8,8,7,11],[1,0,11,0,1,6,2,3,10,11,7,9,8,7],[1,1,0,11,0,5,6,2,9,10,11,10,9,8],[0,1,1,0,11,4,5,6,8,9,10,11,10,9],[3,2,6,5,4,11,0,1,6,2,3,11,7,8],[4,3,2,6,5,0,11,0,5,6,2,10,11,7],[5,4,3,2,6,1,0,11,4,5,6,9,10,11],[7,11,10,9,8,6,5,4,11,0,1,2,3,4],[8,7,11,10,9,2,6,5,0,11,0,6,2,3],[9,8,7,11,10,3,2,6,1,0,11,5,6,2],[7,8,9,10,11,11,10,9,2,6,5,11,0,1],[11,7,8,9,10,7,11,10,3,2,6,0,11,0],[10,11,7,8,9,8,7,11,4,3,2,1,0,11]]
private def cU1 : LU1 := [[(2,5,7,20000),(3,5,7,20000),(3,5,7,20000),(2,5,7,20000),(2,5,7,20000),(2,5,7,20000),(5,5,10,20000),(5,9,13,20000),(5,9,13,20000),(5,5,10,20000),(6,7,8,20000),(6,8,13,20000),(6,8,13,20000),(6,7,8,20000),(3,5,7,20000),(3,5,7,20000),(6,7,8,20000),(7,10,11,20000),(7,10,11,20000),(6,7,8,20000),(6,8,13,20000),(2,10,11,20000),(2,10,11,20000),(6,8,13,20000),(5,9,13,20000),(5,9,13,20000),(7,10,11,20000),(2,10,11,20000),(2,10,11,20000),(7,10,11,20000)],[(4,5,7,20000),(4,5,7,20000),(5,10,13,20000),(5,10,13,20000),(4,5,7,20000),(4,5,7,20000),(7,8,13,20000),(7,8,13,20000),(5,10,13,20000),(5,10,13,20000),(7,8,13,20000),(7,8,13,20000)],[(7,8,12,20000),(7,8,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(7,8,12,20000),(7,8,12,20000)],[(7,8,11,20000),(7,8,11,20000),(5,10,11,20000),(5,10,11,20000),(4,8,13,20000),(4,8,13,20000),(7,8,11,20000),(4,8,13,20000),(4,8,13,20000),(7,8,11,20000),(5,10,11,20000),(5,10,11,20000)],[(5,7,8,20000),(5,8,13,20000),(5,8,13,20000),(5,7,8,20000),(6,10,11,20000),(6,10,11,20000),(5,7,8,20000),(7,9,11,20000),(7,9,11,20000),(5,7,8,20000),(5,8,13,20000),(5,8,13,20000),(7,9,11,20000),(7,9,11,20000),(6,10,11,20000),(6,10,11,20000)],[],[],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(67641,[3070,2543,2459,3145,2451,2928,2551,2353,2967,1931,2749,2742,2320,2058,2265,2936,2773,2763,2939,2830,2225,2412,3076,2975,1585,2595]),(63115,[794,2570,3753,1557,1674,2199,3833,1725,1391,1089,2045,2052,1834,3430,3397,3286,1334,2867,2808,3542,2991,2528,3270,2671,2165,2310]),(63175,[3308,2946,2837,3046,1019,2489,2624,949,1519,1260,2633,2777,3760,3097,2119,1638,3552,1102,3188,1322,3378,3396,1972,2154,2928,2162]),(65294,[3292,2217,2006,2761,1495,2597,2113,818,1980,2073,2394,2913,4194,2947,2567,1628,3357,1502,2555,778,4225,3829,3193,3332,2800,1728]),(67784,[713,2339,3362,2851,2557,2643,3780,1728,2208,1777,1958,1782,1941,3433,2834,2529,843,3610,2346,3537,3830,3621,2695,2978,2058,3831]),(66159,[3171,882,3017,1562,2910,2148,2954,2959,625,3315,1908,2944,3289,2967,1287,2692,3213,3244,2431,2083,0,3856,3025,3126,2714,3837]),(75173,[4599,3198,1338,2721,4237,2544,2203,3219,2148,1991,2449,1747,1829,3490,3526,2919,2424,2660,2693,2883,3651,2933,4042,2231,4299,3199]),(68128,[1851,3844,2568,2922,2834,1607,2765,2751,2858,4131,1405,3300,2040,3471,2891,1797,3220,2753,4309,935,3101,434,2622,2585,1611,3523]),(67476,[3028,1850,3122,1176,1792,1800,2599,2956,4934,2082,3292,1546,3930,1636,2819,2309,2228,4243,2377,2376,2951,1559,2433,1836,3414,3188]),(65109,[570,3482,1560,2488,3021,2017,3004,3189,3028,2535,3730,1837,2779,1517,1815,4182,2786,649,2421,2014,2151,3438,3375,1296,2872,3353]),(58256,[2721,1421,2678,2062,3801,2512,2179,2389,1683,2850,2270,3018,1599,886,463,3016,1761,1368,3220,2950,4057,1802,780,2381,2698,1691]),(65692,[3062,2232,3171,1531,1593,2152,2482,3648,4152,1784,3198,1947,4073,2612,1115,2374,2268,4083,1774,2432,2824,922,2291,1972,3404,2596]),(65744,[2367,2175,2004,2202,1601,3064,1721,1013,3461,4177,3674,3781,1235,3157,2207,1850,1751,2439,2142,3766,1852,2396,3253,2804,3959,1693]),(61970,[1973,3703,1832,2576,3266,2888,2895,2859,3062,1487,1587,2685,2152,1876,3532,1486,2571,3326,2743,1683,841,3296,656,2998,3010,987])]
private def n1_1 : LNR := [(66852,[3033,2283,2208,2365,1951,3326,2574,3119,2880,2169,2426,2829,1965,2451,2440,2755,3095,2833,2501,2571,2676,2853,2973,2443,1752,2381]),(63855,[1242,2413,3211,1565,2137,1951,3718,1692,1867,1637,2174,2023,2008,3768,3557,2992,1033,3191,1874,3253,3650,3511,2630,2649,1871,2238]),(69300,[3010,2967,2010,4142,1381,3054,3411,1483,1482,2298,2871,3446,4561,2645,2015,2270,2652,2029,2765,1313,4036,2915,2558,2899,2716,2371]),(65786,[3486,2716,3162,4074,1333,2416,3375,734,1785,1427,2927,3287,3750,2328,2078,1668,3417,1526,2755,1657,3409,2834,2499,2161,2728,2254]),(63071,[2493,3308,2535,2362,2367,3408,1030,2558,474,2925,4869,1919,2075,2175,3140,2099,2259,3381,1463,1461,2311,1898,1856,3376,1807,3522]),(73494,[3198,1141,2686,2135,3373,2085,3724,2575,1916,3120,2780,4162,3086,3006,2135,3322,2826,3306,2772,2039,912,3557,2555,3821,3195,4067]),(73200,[4921,3793,2268,3001,3818,1671,2510,3275,2054,1620,2625,1907,1546,2908,3691,2437,2151,2418,3515,3074,3062,2605,3743,1759,4148,2680]),(63624,[2382,2079,1761,3259,1032,2989,959,1080,3434,4046,2092,2638,1548,2663,2690,2331,1320,2591,2736,3298,1639,3052,2926,2596,3886,2597]),(70969,[2824,2273,3802,1200,1762,2206,2695,3293,4571,2564,2950,1338,3901,2362,2023,2762,2587,3820,2761,2191,3114,1970,2503,2817,3987,2693]),(62172,[969,3519,1737,2309,2724,1946,2895,2849,3414,2306,3312,1638,2641,796,2271,3480,2614,589,2319,1879,1848,3268,3527,1572,2467,3283]),(65493,[1399,3650,1443,2242,3090,2251,3454,2513,3735,2941,3945,2034,2655,1541,2422,3858,2548,801,2370,1837,1913,3135,2895,1660,2186,2975]),(62706,[3253,1942,2548,1139,1486,2048,3325,2807,4296,2095,2879,1231,3560,1822,1979,2017,2014,3441,2263,2028,2572,998,1904,2871,3512,2676]),(63166,[2693,2114,2193,4336,1261,2410,2064,1051,2980,4337,2243,1990,1149,3208,1934,2634,2293,2980,1577,3510,1407,2542,2931,2046,3666,1617])]
private def n1_2 : LNR := [(67396,[3187,2326,2688,2484,2043,2969,2496,3058,3167,2536,2637,2945,2157,2403,2379,2503,2692,2712,2750,2706,2591,3121,2621,2506,1357,2362]),(65814,[1221,2773,4067,1927,2485,2439,3456,1535,1880,1679,1917,1962,2393,3531,3912,3630,936,2979,2033,3164,3475,2744,3364,2201,1685,2426]),(65367,[3187,2804,2240,3617,1325,2803,3326,754,1634,2175,2272,2702,4373,2436,1922,2125,3727,1348,2664,1590,3800,2942,2453,2626,2368,2154]),(67091,[1638,423,2136,4200,2414,1976,2349,3837,2034,3380,2762,2208,3859,2682,4622,2389,2906,2204,3162,3014,2688,1779,2653,2093,2194,1489]),(64377,[2723,3416,3180,2578,2288,3476,1528,2716,558,2595,4615,2127,2061,2178,3183,2721,2748,3433,1626,1639,1857,1752,1619,2478,2066,3216]),(68322,[3512,1253,2738,1284,3348,2052,4469,2306,1469,3297,1848,3679,3032,2878,2382,2657,3026,2642,2404,2390,231,3310,2653,2930,2995,3537]),(68868,[1427,3830,1957,3370,3697,2763,3012,2638,3029,1279,1955,3745,2903,1413,2415,1845,3088,4149,2778,3311,1742,2964,1376,3347,3109,1726]),(64218,[2815,3093,2425,2935,680,2412,1324,1446,3234,3640,2404,3059,1294,2769,2781,2612,1828,1725,2261,3838,1328,2530,2673,2741,4245,2126]),(65320,[3076,2279,2480,940,1077,1734,2750,3120,4183,2516,2312,1276,3617,2164,2004,2804,2779,4245,2287,2091,3175,1342,2215,2427,3847,2580]),(56063,[2200,1204,3167,2554,3366,2626,1936,3058,1757,2076,1601,2796,1259,813,1121,2940,1593,1582,2190,1737,3402,1601,2410,2653,2878,1543]),(64539,[1013,2997,1254,3040,3097,1733,3315,2571,3238,2798,4183,1376,2312,2223,1008,3265,2928,1896,2391,2082,2002,3459,3280,1866,2164,3048]),(73201,[2657,1943,4183,1411,2385,3287,3326,2962,4474,2817,3466,1551,3866,2685,1913,2167,2655,3867,2579,2110,3040,1880,2633,2676,4297,2371])]
private def n1_3 : LNR := [(67366,[2785,2412,3000,2588,1771,2794,2978,3470,2651,2402,2321,2990,2005,2291,2503,2177,3146,2538,2310,2783,2545,2763,3135,2504,2133,2371]),(67314,[1375,2548,3355,1512,2080,2347,3523,1216,2225,1087,2500,1654,1716,4015,3472,3804,2166,3204,2815,3813,3571,3002,2570,3285,1697,2762]),(69159,[1455,3868,2959,2856,3128,1758,2814,2847,3007,3790,1352,3150,2127,3612,2377,1516,3268,2080,4405,1559,2845,606,2411,2910,2310,4149]),(65456,[2130,1087,2675,3475,3022,1075,2126,3715,2089,2997,3335,2142,3619,3415,3969,2352,3092,1571,2249,3339,2064,2179,1650,2340,2588,1161]),(68229,[2574,2852,3133,1989,2922,4178,1434,2171,936,3247,4513,2012,1906,1941,3325,1994,3853,3724,1878,2390,2488,2627,1358,2892,2374,3518]),(60098,[2811,1813,3381,2261,3330,2241,1531,2676,1758,2306,2479,3409,1424,1434,214,3700,1786,1806,3349,2534,3805,1940,1624,2481,2461,1544]),(63702,[1767,3881,1450,2748,3690,2326,2248,2103,3217,1981,1101,2847,2858,1568,2593,1750,3229,4104,2452,3045,1991,3248,1759,2674,2158,914]),(63792,[2489,2363,2138,3429,787,2956,890,1172,3468,3786,1985,3078,1459,3176,2264,2916,1762,2210,2174,3625,1752,2805,2432,2481,3724,2471]),(62336,[1611,4081,1694,3043,3559,2379,3114,1919,2237,1731,1497,2503,2826,1602,1852,1464,3285,3936,2626,3215,1135,2716,1907,2719,2644,1041]),(61302,[2462,1583,3600,1882,3778,3098,2330,2913,2000,2454,2484,3011,1705,1979,707,2654,1537,1740,3580,2158,3427,2824,1485,1323,3016,1572]),(61281,[750,2997,1232,1824,2429,2592,2519,3027,2917,1723,3865,1372,2621,1531,1820,2678,2531,399,2496,2726,1938,3212,3271,2349,2671,3791])]
private def n1_4 : LNR := [(66280,[2937,2366,2387,2475,1940,2842,2066,3295,2769,2021,2033,2883,2593,2353,2477,2597,2417,2638,3169,2596,2412,2931,3151,2388,1768,2776]),(71995,[5073,3795,1900,2965,3895,1815,2741,3281,1846,1651,2483,1514,1470,3403,3118,2424,2552,2460,2477,2951,3061,1995,4287,2123,4393,2322]),(66602,[1970,3606,2736,1620,3103,2263,2677,2599,3167,3742,2228,2395,1974,4446,2513,1105,3367,1804,4410,1318,2720,1260,2367,2810,1654,2748]),(64713,[2243,588,1813,3139,3091,1516,1552,3276,2271,2424,3460,1851,4092,3084,4057,2485,2617,1680,2355,3896,2496,1524,1941,3200,1845,2217]),(63362,[902,2750,1248,1846,2903,2523,2898,3082,3378,2283,4239,2250,2353,1737,2451,3540,2901,379,1560,1779,1944,3859,3106,1419,2784,3248]),(56944,[2406,1205,2859,2031,3690,2814,1571,2707,1680,2514,2013,2789,1205,2103,81,3105,2117,1977,2491,2334,3855,2076,1494,1931,2539,1357]),(69598,[1314,4408,2195,2681,4164,3030,1822,2695,3019,1698,1913,3934,3390,2267,2124,1815,2990,3949,2206,3229,2012,3473,1844,3432,3001,993]),(64585,[2519,2345,2936,3287,1284,3962,987,1007,3637,3253,2689,2383,1595,3355,2494,3138,1923,1862,2401,3041,934,2189,2770,2703,3811,2080]),(64638,[913,3834,2561,2590,3541,3032,2446,2484,2562,1728,1111,2506,2990,968,2669,1240,3637,3354,2637,3401,1578,2969,2300,2995,3269,1323]),(62886,[2980,1735,3003,2456,3506,1625,2480,2447,2013,3032,2308,3263,1814,259,1342,3545,1420,1628,3971,2650,3816,2223,1169,3139,2814,2248])]
private def n1_5 : LNR := [(66670,[3108,2203,2055,2487,2849,2971,3037,2634,2936,3086,2376,2563,2280,2422,2499,2033,2626,2446,2028,2810,3137,2943,1856,2190,2129,2966]),(66031,[1388,2566,4365,1857,3233,2016,3687,954,2413,2278,1999,2652,2106,2747,3984,2999,1386,2947,1539,3384,3169,2595,3639,2407,1325,2396]),(62638,[3172,2414,2750,2880,1146,2145,2755,743,2249,770,3120,3223,3477,3192,1940,1418,3799,1180,2293,1272,3472,3552,2263,3037,2695,1681]),(68683,[2399,889,2184,3644,2869,1788,1674,3432,2598,2625,2748,1727,3908,2758,4204,3444,3069,1634,3419,3986,2646,2073,1705,3683,1673,1904]),(64433,[2467,3283,2293,2052,1932,3636,1421,2742,1268,2820,4007,2281,1849,1909,4070,3108,2673,4140,2474,562,2340,2533,1220,2465,2154,2734]),(62998,[2988,1288,2423,2428,2845,1213,3529,2192,1217,3131,2241,2218,2662,3366,961,2676,2821,3570,2520,2092,155,3713,2990,2607,2165,2987]),(63538,[2679,2922,1498,2536,1132,3524,1507,868,2730,3927,2045,3333,2149,3421,2570,2998,1192,2022,2697,4163,1153,1892,2735,1493,3901,2451]),(65843,[3480,2162,3238,2167,1854,2431,3086,2915,4722,1876,2694,1713,4077,2122,2048,2789,1289,3991,1953,1435,2213,1278,2055,2440,3496,2319]),(67329,[688,3577,1809,2575,3099,2196,2308,3343,3986,2427,3597,2237,2833,1774,2221,4250,3152,1068,1926,1683,2006,4099,3333,1054,2646,3442])]
private def n1_6 : LNR := [(66584,[3021,2294,2815,2628,2317,2964,2682,3286,2959,2403,2349,2661,2113,2035,2531,1877,2961,2059,2141,2898,2600,2947,2643,2589,1845,2966]),(64056,[1279,2001,3370,1231,2690,1723,2549,906,3090,1362,2223,2461,1806,3352,3536,3269,1921,3317,1695,3478,3772,3069,2823,2162,1531,3440]),(64009,[1926,3576,2391,3034,2511,1314,2214,3132,3336,3151,1100,3543,1647,3913,2675,1981,2718,2405,3331,419,2737,1074,2017,2556,1859,3449]),(67302,[2258,980,2279,4145,2809,1523,2461,3789,2280,3690,2990,1990,3985,3406,3742,2410,2117,2350,2318,3491,2642,2332,1601,2150,2103,1461]),(63768,[2344,3045,2960,2703,2239,3888,1077,2576,685,3012,4154,1647,1889,2135,3054,2802,2867,3883,1857,1522,2339,1872,2220,2683,1517,2798]),(65670,[1386,4001,1951,2363,4288,3111,2133,2402,2616,1745,1477,3101,3410,1889,2304,1135,2913,3637,2261,3383,1662,3195,2377,3384,2717,829]),(64219,[2244,2269,2273,3234,1502,3577,1420,1108,3277,3806,2459,3172,1827,2816,2543,2024,1480,1980,2157,3527,1425,2256,3139,1900,4041,2763]),(65678,[3236,1946,2817,1344,1985,2612,2771,2627,4546,1877,2611,1617,4029,1661,1955,2500,2432,4149,2460,2482,2409,450,2436,2142,3396,3188])]
private def n1_7 : LNR := [(66367,[2832,2632,2511,2900,2005,2510,2068,3453,2607,2524,1868,2711,2602,2272,2250,2372,2344,2581,1912,2584,2774,3106,2554,2859,2225,3311]),(67545,[3967,3215,1949,4172,3772,1369,2924,2927,1832,2258,2817,273,1338,3500,1848,2208,2786,3274,2064,2669,2555,2833,3929,1554,3547,1965]),(66316,[2043,3386,3500,3233,3418,3308,2476,2324,3572,3419,1236,1898,2226,4068,2536,1821,2946,1232,3480,1066,2281,913,2473,2648,1372,3441]),(68169,[1697,858,2671,3907,2949,2176,1907,4036,2067,2583,3658,3389,4473,3305,3557,2695,2037,2016,2465,3313,2553,1485,2995,1910,1884,1583]),(60809,[3020,1510,3011,2152,3814,2870,1883,2490,1709,2553,2223,2938,1491,1408,385,3477,1757,1379,3693,3090,4156,2302,786,2489,2569,1654]),(65822,[1276,4156,1479,2414,3836,3345,2170,2498,2897,1385,1336,3406,3358,1980,2602,1738,2930,3717,2845,3369,1427,2654,2106,2986,2564,1348]),(62548,[2306,2306,820,2571,1060,2818,1868,1106,2917,4408,2406,3265,1632,2778,2418,2375,1318,2508,1921,3410,1985,1950,3243,2643,4334,2182])]
private def n1_8 : LNR := [(66839,[3122,2543,2066,2058,2342,3003,2936,2620,2984,2887,2528,2747,2146,2477,2554,2288,2919,2591,2202,2645,2959,2607,3001,3036,1700,1878]),(63649,[1547,2743,3761,1935,1904,2143,4250,1414,2338,1589,1694,1818,1850,3392,3832,3136,1056,2961,2087,3270,3074,3104,2077,2198,1618,2858]),(67345,[3603,2695,2584,4070,2208,3854,2867,582,2327,1990,1913,2087,4753,2453,2031,2479,2535,1647,2821,1294,3495,2943,2703,2243,2315,2853]),(68109,[2152,3279,3277,2085,2444,3974,1484,2765,527,3614,3670,1611,2249,1798,3460,2097,3641,3403,2110,2404,3069,2432,1777,2677,2459,3651]),(68745,[3548,1776,2558,1496,3096,2004,3758,2544,909,3584,1389,3682,3345,2767,2010,3608,3163,2513,2058,2654,853,2679,2667,3239,3030,3815]),(73535,[4629,3187,1843,2812,3960,2097,2496,3220,1950,1331,2946,2129,1433,3806,3534,2639,2711,2330,3240,3185,3345,2740,3502,1691,4266,2513])]
private def n1_9 : LNR := [(68314,[3034,2523,2567,2257,2127,3417,2853,3223,2822,2672,2458,3150,2513,2364,2695,2317,2904,2329,2086,2874,2832,2767,3048,2132,1923,2427]),(65320,[1188,2272,3449,1538,2551,2015,3722,1304,2070,1493,2114,3127,1994,3205,3971,3196,1613,2799,1561,3117,3460,3197,1934,2534,2375,3521]),(69037,[2228,952,2159,4130,2982,1539,2050,3468,2611,2900,3175,2771,3702,3418,3897,3278,3399,2108,2109,3695,2677,1672,1395,3135,1906,1681]),(65267,[2933,3480,3290,2235,2108,3101,1293,2652,917,2731,4488,2213,1780,1960,3441,2974,3081,3897,2605,1697,1702,1838,1913,2447,1907,2584]),(63928,[3328,1445,2946,1365,2854,1824,2561,3073,985,2893,1176,2262,3104,2688,1660,3255,2860,2637,2694,2110,266,3558,3624,3535,2225,3000])]
private def n1_10 : LNR := [(68285,[3184,2815,2548,2426,2030,3210,3310,3409,2568,2698,2399,2872,2367,2578,2501,2391,2933,2139,2052,3051,2495,2715,2339,2543,2106,2606]),(68704,[1689,3671,3465,2556,2871,1784,2313,2931,3293,3495,1879,3011,1838,4284,2399,1407,3575,1970,4238,1452,2724,972,2386,2984,2005,3512]),(67185,[2040,973,2637,3284,2738,1283,1913,3883,2322,3265,3091,2433,3951,3175,4323,2736,2832,1886,2488,3282,2420,2160,2219,2330,2394,1127]),(66827,[2714,3758,3592,2119,2238,3241,810,2645,1109,3674,4326,1713,2325,1781,3439,2429,2729,3855,2698,1942,2437,2824,1992,2257,1399,2781])]
private def n1_11 : LNR := [(67698,[2836,2090,2209,2227,1955,2974,2914,3061,2841,2615,2665,2773,1998,2222,2739,2426,2850,2893,3222,2831,2562,2762,3201,2732,1936,2164]),(64739,[1254,2496,3916,2146,2155,1888,3651,1648,2207,1726,1848,1911,1983,3208,3773,2790,416,3181,2393,3348,3164,3588,2411,2824,1727,3087]),(63699,[3205,1965,1787,3362,1473,2676,2263,451,1983,1417,2490,3323,4283,2473,2498,1495,3058,1993,3065,934,3795,3398,3192,1775,2498,2847])]
private def n1_12 : LNR := [(68629,[3134,2525,2600,2818,2031,3056,2834,3561,2961,2527,2429,2866,2111,2280,2473,2306,2753,2524,2321,3058,2683,2967,2667,2568,1858,2718]),(67075,[917,2076,3060,2282,2563,2725,3747,1336,2203,1663,2086,1841,1944,3242,3774,3364,913,3428,2927,3559,3558,2821,2658,3259,1724,3405])]
private def n1_13 : LNR := [(68415,[3073,2936,2816,3131,2047,2817,3002,3205,2823,2323,2807,3177,2446,2483,2496,2531,2045,2295,2171,2442,2467,2340,3007,3110,1942,2483])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 26 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2544 168270336 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2544 168270336 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWKz cBKz cU1 4194304 2544 168270336 cN1 5 9 = true := by decide
private def cP2 : List Nat := [0,1,2,3,4,5,8,9,10,11,12,15,16,17]
private def cSh2 : LNN := [[11,0,1,1,0,2,5,6,7,8,9,7,11,10],[0,11,0,1,1,6,4,5,11,7,8,8,7,11],[1,0,11,0,1,5,3,4,10,11,7,9,8,7],[1,1,0,11,0,4,2,3,9,10,11,10,9,8],[0,1,1,0,11,3,6,2,8,9,10,11,10,9],[2,6,5,4,3,11,1,0,2,3,4,7,8,9],[5,4,3,2,6,1,11,0,4,5,6,9,10,11],[6,5,4,3,2,0,0,11,3,4,5,8,9,10],[7,11,10,9,8,2,4,3,11,0,1,2,3,4],[8,7,11,10,9,3,5,4,0,11,0,6,2,3],[9,8,7,11,10,4,6,5,1,0,11,5,6,2],[7,8,9,10,11,7,9,8,2,6,5,11,0,1],[11,7,8,9,10,8,10,9,3,2,6,0,11,0],[10,11,7,8,9,9,11,10,4,3,2,1,0,11]]
private def cU2 : LU1 := [[(2,5,6,20000),(2,5,6,20000),(5,8,11,20000),(5,8,11,20000),(2,5,6,20000),(2,5,6,20000),(6,10,11,20000),(6,10,11,20000),(5,8,11,20000),(2,8,13,20000),(2,8,13,20000),(5,8,11,20000),(6,10,11,20000),(6,10,11,20000),(2,8,13,20000),(2,8,13,20000)],[(4,5,6,20000),(4,5,6,20000),(5,6,10,20000),(6,8,13,20000),(6,8,13,20000),(5,6,10,20000),(7,10,11,20000),(7,10,11,20000),(4,5,6,20000),(4,5,6,20000),(5,6,10,20000),(5,9,11,20000),(5,9,11,20000),(5,6,10,20000),(5,9,11,20000),(5,9,11,20000),(7,10,11,20000),(7,10,11,20000),(6,8,13,20000),(6,8,13,20000)],[(4,5,6,20000),(4,5,6,20000),(4,5,6,20000),(4,5,6,20000),(5,6,9,20000),(6,9,13,20000),(6,9,13,20000),(5,6,9,20000),(7,8,13,20000),(7,8,13,20000),(5,6,9,20000),(5,10,11,20000),(5,10,11,20000),(5,6,9,20000),(5,10,11,20000),(5,10,11,20000),(7,8,13,20000),(7,8,13,20000),(6,9,13,20000),(6,9,13,20000)],[(6,10,13,20000),(6,10,13,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(6,10,13,20000),(6,10,13,20000)],[(5,8,12,20000),(5,8,12,20000),(6,10,12,20000),(6,10,12,20000),(5,8,12,20000),(5,8,12,20000),(6,10,12,20000),(6,10,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(128181,[4013,4801,3010,3773,4062,4480,3386,4391,3254,3696,4326,3660,2932,3968,3589,4118,4595,4053,3867,3735,3632,3848,4382,4346,4773,4621,3547,4078,4449,4943,4259,3594]),(119726,[3427,4486,5452,3302,4542,3132,4018,2209,2739,4310,5632,3305,5296,3531,2970,1220,3373,3048,5533,1925,2332,2418,5056,2297,5249,4279,5273,4299,4349,4060,2087,4577]),(128552,[6458,3064,4625,5652,5859,5462,4396,3742,2992,5497,3369,3040,4656,3320,4896,2860,3442,4288,4155,5685,5256,3016,3965,4271,4279,4859,2079,2121,1761,4565,1867,3055]),(120613,[5628,4155,3485,4605,5191,4104,4486,3459,2287,5543,2529,3259,5023,3162,4179,2238,3593,4163,3439,5811,3668,4146,2949,3170,3380,6114,2431,2448,907,4071,4365,2625]),(121227,[4020,3371,5050,2546,3014,2710,4993,2230,2865,4147,5681,3394,4987,4188,2481,2225,4776,4252,5051,1902,2065,3427,6169,3109,5146,4029,3803,4590,2632,2965,3810,5599]),(122549,[3502,1755,3568,3936,3008,5136,3486,3818,2575,4905,4530,5047,3692,3489,5476,4893,4365,1758,5514,4709,3338,1297,4392,4121,2464,3309,4306,4394,3776,2751,6643,2596]),(126477,[4025,2392,3171,6189,3286,2183,4619,4902,4390,3896,4775,5737,4803,2422,3656,5000,2907,6050,1807,3265,3937,1701,3368,3788,3154,5837,3412,5395,5112,4269,2701,4328]),(106703,[2903,2633,3338,2541,3976,2002,5298,3526,3400,3175,3140,4258,809,2622,4710,2812,2699,3018,2934,3688,4004,4350,4238,4986,4151,1239,2223,4414,2563,5149,2782,3122]),(125513,[4010,4323,2868,2228,5602,3667,5254,4682,5086,2548,4786,1708,4617,2834,5665,3776,4779,5523,4153,3725,2603,3749,1927,5605,2488,3474,4816,2087,5221,2359,4477,4873]),(124895,[3294,3058,2733,2771,2776,3576,1990,1865,4320,3950,5211,3611,3572,5525,5288,5146,1669,5255,4878,4288,5504,4679,2510,3307,5340,4100,5467,3493,2725,4218,4554,4222]),(115496,[4709,2700,5110,2271,3307,4110,1997,3108,5801,4058,2781,3128,4470,2988,1449,3638,5175,2762,2086,2635,5255,3256,3651,3185,3112,3307,4065,2264,4876,5545,4883,3814]),(130851,[3161,4616,2992,3078,5663,4241,5969,4398,5372,3973,4487,2358,5648,1969,4712,4519,4738,4232,4211,5695,2017,3857,1954,4852,4018,1698,5186,3590,4722,4669,3629,4627]),(125928,[4486,4575,5453,3625,1990,3153,3248,5923,2218,3015,4275,3515,4710,3346,2803,4168,3896,4016,5927,4641,5188,5991,2231,4947,3055,3111,3015,5568,4249,2957,2979,3654]),(131415,[1615,3626,4590,5208,4232,5407,5031,4251,5865,2788,3033,4233,3498,4967,3484,2082,3079,2532,4494,3018,4971,5195,3554,5124,4384,5866,4904,3918,3450,3233,5178,4605])]
private def n2_1 : LNR := [(126441,[4112,3901,3713,2886,3783,3980,4076,5229,3693,4281,3566,4509,3288,4202,3736,3973,3483,4574,4436,3743,4176,3266,3788,3179,4681,4651,3170,3483,4531,4127,4244,3981]),(118396,[3624,3617,4829,3256,4679,3861,5038,1130,2505,4033,4854,3415,4595,3659,3617,1465,4535,4486,5140,1654,2806,3523,3645,1808,5446,4453,3922,5824,3770,1753,3363,4091]),(121435,[6030,2583,3572,4526,2669,4412,3896,4052,2656,5116,2737,1982,4325,3655,4654,1323,4747,4461,3388,6760,3402,3845,2954,4882,3558,5573,2944,3627,2210,4534,2407,3955]),(123888,[5933,2958,3843,4357,3563,4664,3753,3637,2623,4516,3813,2941,4446,2549,5534,2501,4183,3205,4084,6455,3507,4215,4285,4844,3884,6005,2195,2207,1312,5201,2872,3803]),(113995,[2991,5224,1870,2214,4276,1143,5086,2762,4236,4273,2804,5134,1730,1841,5038,3055,3317,1497,3844,3426,5534,5037,4467,4532,3303,2401,2434,4745,3367,5907,3093,3414]),(126273,[2555,2998,3201,4048,4398,5293,4117,2645,1578,3443,2206,5966,5009,6002,3890,5540,4863,4014,2378,4571,3946,5778,5037,3737,3932,2766,3053,2926,5407,3086,1936,5954]),(128063,[3106,2559,2244,6624,4262,3121,3770,4860,4028,4303,5082,4778,5644,2762,5020,5093,3436,5158,2691,1042,4108,2734,4360,4726,1993,5435,3379,5120,4505,5151,3406,3563]),(125467,[4144,5330,4799,4149,2846,3588,4136,5482,2753,2233,5974,2912,5063,3427,1412,4097,3504,3865,5119,5374,6079,5284,3930,4656,3016,3209,2453,4675,3974,2697,3103,2184]),(120238,[4477,3914,2544,1436,5889,4067,5122,4215,4804,3178,5185,2271,4247,1914,4060,4074,3832,5160,2630,4165,2134,3252,2298,5775,2953,2958,4558,2441,4342,2276,5052,5015]),(124970,[4199,2120,2685,4629,5374,1761,1344,2500,4619,4515,4180,4061,3249,4826,3487,5652,2403,5022,5120,4771,5019,5018,3752,3526,5392,3719,6473,2538,2774,2647,4053,3542]),(122293,[3035,3924,4448,3919,3901,2029,2035,2206,4013,5174,3205,1417,3335,5975,5349,6395,1600,5073,4837,3084,5135,4037,2266,4021,4736,3810,6030,3615,3595,3697,3303,3094]),(127473,[3668,3987,3672,1660,6533,5110,5666,5139,5257,1499,4755,1013,4123,2804,6014,4596,3786,4644,3437,4196,2774,4028,2735,4644,3655,2752,4663,3782,4394,4019,3927,4541]),(126790,[3643,4799,5907,3489,1616,4265,3284,6512,2760,2990,5618,4161,5085,2419,2886,3686,3946,5149,4480,4620,6121,5513,3909,3913,3051,1501,4169,4960,2575,3133,3269,3361])]
private def n2_2 : LNR := [(129276,[3499,3831,3575,3668,4151,3154,3697,5316,4268,4367,3337,4550,4024,3976,3937,3271,5147,4223,3849,4233,4455,3920,3777,3715,5078,4144,4246,3948,4136,3789,4014,3981]),(119070,[4457,3062,4241,2833,5171,3130,4015,2131,2660,4336,4376,2838,4394,3540,2010,2212,4803,3235,5760,1772,2018,3534,5570,2732,4703,4107,4485,5427,3600,3382,2902,5634]),(122740,[5704,4119,3039,4124,4139,5044,3825,3298,2800,4679,2769,2519,4510,3338,4700,2104,4202,4182,4613,6010,4080,2728,3943,4115,3211,6523,2050,2413,2265,5306,2538,3850]),(119786,[3783,1834,2768,6210,3067,1890,5025,4974,4933,3585,5066,5679,4555,2635,2617,5410,2418,5543,2749,1903,3040,1917,3292,3979,2673,5697,3334,4539,4115,4949,2334,3273]),(109145,[3048,4806,3555,3646,3509,3014,1095,4207,4904,4558,1778,3700,4937,4892,4863,4589,2654,2191,3109,4314,1262,1896,4531,3772,3603,2541,2150,4399,2736,1160,4443,3283]),(124200,[3228,4198,3102,3944,3830,5053,5389,3605,1295,3547,2300,5555,4827,5682,4510,5137,4044,4061,2510,4231,4330,5073,4832,2104,2216,2668,4085,2237,5580,2960,2501,5566]),(127859,[2225,3855,4621,5324,3687,5641,5076,4272,5017,1937,2936,4053,1881,5323,2487,3440,3118,3036,4401,3110,4333,5163,2969,5880,3943,6157,3505,4223,1967,3048,5046,6185]),(129701,[4393,5175,4276,3556,3313,3309,3332,4849,2369,2668,5838,3950,6224,2923,1964,4077,3568,4253,4972,4914,5501,5912,5018,5416,2730,3588,2921,5027,3684,2539,4935,2507]),(127995,[4111,4774,3418,2349,5681,4135,4018,5096,5166,3552,6320,1911,3572,2666,5781,3811,3670,5479,3471,4077,2487,3925,2925,4969,2564,2276,4546,2031,5401,3456,4331,6026]),(115190,[4239,2377,6184,3626,2571,4444,2201,2215,5269,2154,2848,3229,4322,2212,3191,3319,5286,3191,2534,2617,5473,3526,2411,3399,3401,3446,3819,2601,5768,4811,5217,3289]),(127518,[4607,2761,2112,3334,2866,3877,2078,2204,3961,4861,4218,3146,3559,4560,4364,4968,1582,5280,3951,4503,5451,5067,3549,3734,4534,4369,7728,5052,3335,4123,4270,3514]),(123176,[5070,3371,2468,1811,4137,4851,4991,5804,6111,2796,5259,2003,3563,3323,5697,4445,4117,3701,3969,4016,641,5736,2407,3813,3410,3129,4095,2920,4552,3493,3274,4203])]
private def n2_3 : LNR := [(125476,[3555,4661,3991,3368,4006,3708,3115,5052,3517,4033,3862,4528,3359,3814,3846,3286,4409,3537,3322,3999,4141,3203,4514,3733,4751,4620,4591,3471,4445,4091,3648,3300]),(118548,[4829,4257,4478,4025,4244,3069,4477,1111,2474,3386,5916,3587,4287,4451,3357,1791,4387,3014,5299,1372,2483,2961,4482,2720,5253,4112,4047,4146,3689,2929,2775,5140]),(126418,[2488,3529,3936,3058,3936,5321,5465,3386,2159,4683,2726,5329,4737,6107,3163,5400,4493,5279,2460,4584,4286,5234,5054,2098,2438,2810,3620,2091,5415,3475,2074,5584]),(137073,[4100,2421,5469,4699,3573,3671,4346,3503,3181,4090,4588,5337,3880,5024,6139,3940,4276,3355,5691,5391,3136,2352,4919,4697,2394,2988,4696,4359,4903,4961,7314,3680]),(120983,[4106,5972,3029,3969,3102,4498,1764,3668,6186,4405,2013,3896,4550,4796,5093,3673,3368,4554,3768,3640,2878,2932,4555,3108,4133,2628,1551,5540,3875,1879,3995,3859]),(113677,[4589,2764,4655,4145,3361,4390,2492,1774,4957,2860,2958,3126,3776,1998,1382,4176,6292,2866,2305,3254,5413,4034,3239,3332,3730,3353,3389,2251,4459,3359,5557,3441]),(130937,[2961,4831,3980,5730,3245,5620,5251,4344,5479,4063,3023,3121,2745,4930,3226,2633,2918,3324,4062,2361,4189,5249,4890,5866,2528,5481,5538,3577,2956,3294,4864,4658]),(132387,[5553,4608,4994,2940,3083,3913,3804,6427,2532,1462,4730,3981,5307,3405,3164,4893,3143,3785,6104,4262,6086,5538,3841,4485,3467,3451,3047,5891,4034,3343,3447,3667]),(127838,[2707,4110,4940,5015,3440,6546,5379,5116,5766,4710,3258,4670,1744,4047,2147,2229,2682,4336,4840,2802,4516,4954,2729,4595,3717,4265,4583,3619,2395,3165,4087,4729]),(113393,[4994,2436,3532,3273,2681,4412,2960,2687,5633,2920,3467,2824,3789,4009,2004,4031,5782,1823,2721,2735,6043,3543,2598,2080,3282,3727,2918,2585,4186,5513,4751,3454]),(127897,[3520,3739,2642,4401,3831,3483,2627,1620,4651,4726,3730,3295,4131,3710,3408,6113,1907,3803,5670,5900,4300,4334,3571,3794,6274,3314,7099,3768,3737,4436,3012,3351])]
private def n2_4 : LNR := [(126987,[3714,4661,3551,3382,4091,3491,3484,4921,3885,4080,4369,4550,3292,4677,3895,3937,4821,3933,3577,3610,4283,3617,3527,4091,5194,4228,3665,3177,3499,3971,4324,3490]),(115388,[4321,5317,2731,4375,2828,4707,1324,4106,5424,1887,1530,4122,5186,5527,4810,2873,3604,3953,2394,4070,2167,2688,4970,4289,4015,1963,3340,5822,2816,1836,2794,3599]),(116209,[2607,4490,3640,3143,4642,1214,4446,2663,4407,3943,3090,4296,1144,2126,5382,2986,2653,4020,4045,3043,5008,5150,4845,4006,3424,2196,1689,4952,3617,5769,3729,3844]),(130372,[3815,2548,5152,3459,3530,4187,5149,2826,3968,5233,4798,4728,2640,5277,5133,4694,5664,3372,5030,6179,3912,1286,3299,4447,1742,3325,4404,5489,4544,3290,4877,2375]),(128847,[4502,4101,2508,4083,3151,2848,1762,1619,3987,4291,4177,3017,3746,4745,3786,5514,2194,5376,4347,4947,4750,5584,3801,4646,4516,3952,7335,3811,3306,3773,4523,4149]),(116770,[5076,3329,4423,3671,1909,4166,2475,2920,5208,3235,2730,3049,4614,3003,2986,3813,5478,1762,3244,2311,5332,4358,2364,2991,3076,3081,3759,2411,5445,5266,5209,4076]),(127353,[1808,3768,4823,4430,4310,6392,5388,4499,5901,3934,2774,4038,2730,4214,2912,2325,2109,2795,4738,2380,4558,4840,3389,5172,3571,5868,5414,3860,3348,2909,4205,3951]),(126796,[4163,4371,3968,3256,3409,4399,4447,6025,2399,2539,4920,2826,5193,3983,2212,3542,2322,4133,5123,5391,5747,4733,3913,2208,4060,3749,2570,6113,5094,3360,4470,2158]),(129826,[1513,4590,4087,5849,3202,6187,6502,4173,5937,4959,2890,4116,3930,3816,1951,3057,2906,2409,4583,4102,3975,4271,3261,5154,4574,4266,4461,4152,2644,3734,4371,4204]),(115371,[5800,2692,5796,4167,3134,3963,2888,3032,3793,4632,1735,1765,3675,3173,2309,4205,4874,2399,2137,2037,5160,3525,1967,3912,4268,2609,3452,3316,5179,4587,5383,3807])]
private def n2_5 : LNR := [(122415,[3419,4396,3897,4847,4244,3715,3118,3834,2771,3796,4094,3210,3302,3832,3371,3346,3967,4066,3227,4412,2888,4249,3819,3809,3578,3911,3680,4053,4449,4865,4615,3635]),(126256,[6638,2788,3729,4827,5902,3426,3370,3198,2942,5590,3954,3124,5706,3130,4092,2111,3653,4720,4471,5690,5119,3812,4812,5162,4887,5036,2262,1266,1463,3697,2931,2748]),(127014,[3949,4149,5579,4067,3499,2169,5026,2860,3145,4374,5582,3452,4252,4207,3658,3190,6093,3881,4556,1699,2242,4539,5601,2409,5480,4021,4548,5140,1726,2632,3802,5487]),(130685,[2911,2536,3604,4803,3241,6188,5333,3258,4387,5910,4586,3966,4084,3707,3867,5094,3918,1462,6364,5832,2717,986,4387,4326,4025,2118,5303,4727,4289,4456,5340,2960]),(114164,[3781,5295,4876,3418,3848,2412,1628,4933,5070,3782,503,2548,4388,6106,4765,4764,2488,3812,4362,3645,2021,2562,4063,4192,3044,2651,2671,4798,3157,2077,3277,3227]),(127654,[2015,3147,4281,3328,3917,4886,4320,2931,2233,3313,2617,6298,4954,5203,4427,5356,5182,4382,3037,4674,4044,5339,4492,4130,4046,3339,2400,2090,5663,3681,2369,5560]),(126476,[4917,4780,3163,1905,5500,3967,5940,5019,4923,2695,5169,1881,3773,2089,5879,4288,3627,4599,3110,4313,2167,4175,2241,4555,2584,3458,4983,2574,4997,2533,4656,6016]),(130045,[4255,3648,2723,3939,3853,4140,2262,1274,4976,4122,4496,4028,3538,4401,4775,4950,1784,5556,4789,3899,4733,6218,3398,3154,4748,4483,6720,4406,4282,3754,4044,2697]),(116203,[5157,3386,5219,3709,4153,4837,2970,2709,5649,3000,3090,3295,3745,2445,1912,4691,5535,2535,2635,2252,5546,3104,2397,1936,3946,3159,3413,2266,4596,4516,5021,3379])]
private def n2_6 : LNR := [(127898,[4289,4309,4616,3403,3310,4145,3939,4314,4299,4199,4380,3828,3228,4311,4588,4691,4246,3570,2892,3774,4033,4201,4497,3965,4571,4271,4356,3717,3867,4155,3264,2670]),(120801,[4575,4345,4976,2530,5254,3427,4104,2070,3176,2856,5005,4561,4628,3837,2667,3611,5457,3066,4825,1003,1901,2827,4531,2061,4464,4542,5551,4715,1992,3767,3285,5192]),(121031,[1294,3665,4039,4125,3619,5229,4049,4412,1088,5152,3195,4901,4460,4517,3336,4368,4647,5299,2543,4466,4028,4253,5102,2750,3155,1822,4182,2068,4297,3386,2254,5330]),(119786,[3913,1429,2006,5959,2524,3032,4443,5205,4869,3344,4612,4873,4451,3069,2954,5467,3420,5358,3709,2594,1682,3656,3251,3587,3485,5244,2380,3981,4717,4766,2708,3098]),(118480,[2492,5216,1791,3564,3629,2140,5929,1901,4822,4393,3201,4420,3028,1854,4338,3551,3222,2008,4017,4295,4744,4745,3788,4622,4954,1358,3079,5071,2774,6470,3392,3672]),(115167,[5170,2679,4790,3096,3308,3616,2046,4041,5393,4253,2966,2796,3906,3509,1047,2602,4834,2643,2331,3274,5594,2846,2820,3078,2663,2758,4205,2619,5591,5759,4681,4253]),(127083,[1655,4204,4441,4910,3909,5191,5975,4580,5476,4293,2296,4248,2158,4070,2527,1983,2651,2641,4508,3095,4703,4427,3504,5528,3915,6462,5282,3421,3936,2176,4342,4576]),(122960,[4367,5589,3910,3416,2384,4140,4069,5427,1815,1435,5668,3221,4695,2765,1866,5243,3513,3439,6128,4377,5760,5143,3512,4072,2282,3878,2954,5542,3713,2402,3685,2550])]
private def n2_7 : LNR := [(128372,[4312,4814,4347,4302,4401,3669,3375,4598,3489,4066,4084,4877,3096,3423,3522,3789,3843,3935,3185,4430,3436,3940,4408,3905,4782,4211,4375,3743,4703,4018,4160,3134]),(114264,[4534,4669,1969,3544,2641,4599,1988,4834,5699,3220,2147,3706,4397,5423,4205,3223,3675,3345,3635,4085,1044,3993,4557,2953,3852,2821,1546,5499,3661,2239,3571,2990]),(129238,[2392,4484,3423,3945,4967,4582,5331,2730,2440,4755,3722,5071,5420,5855,3455,5948,4264,3197,2378,4873,4490,5141,4501,3971,3916,2153,2988,2671,4552,3916,2468,5239]),(116806,[3053,3563,3287,5655,2276,2152,4040,3902,3305,3975,4798,4085,4975,3052,3741,5915,2758,5341,2866,1700,3222,1737,2651,5368,3024,5523,3475,3505,4128,4199,2447,3088]),(124130,[3096,1695,2835,4795,4700,2379,1016,3009,4476,3499,3510,3354,3396,4372,4596,4810,2218,4989,5701,4760,5049,6185,3963,2779,4395,3844,6940,4041,3276,3408,3428,3616]),(116020,[5251,2248,5273,4616,2724,3850,2592,3493,5282,4106,2051,2038,3443,2019,2458,4501,5257,2531,2248,2794,5878,3411,3676,2346,3360,3274,3383,3207,5405,4050,4976,4279]),(126474,[2362,3717,4587,4637,3025,6262,5132,4122,4792,2760,2634,4110,2043,4665,2599,2727,2342,2992,3181,3909,3940,4720,3261,5293,3283,6674,4768,4513,2876,3372,5202,5974])]
private def n2_8 : LNR := [(124926,[3987,4749,4464,2708,4119,3883,3358,4595,4128,4235,4518,4627,2814,4035,3939,4821,3666,3497,3149,3925,3965,3131,3705,3644,4210,4478,3896,3483,3897,3887,3839,3574]),(121598,[4065,3362,6216,2840,4441,2633,4800,2063,3323,3815,5357,3687,4083,3653,2744,2706,3723,4297,4391,1677,1725,4471,5381,1754,5582,3928,4209,4946,3218,3456,3983,5069]),(132735,[5638,3935,4884,5022,4380,4714,4155,4161,3164,5537,2887,3676,5463,2223,5956,2524,4039,3829,3392,6552,4020,4851,3480,2207,4336,6333,3340,3102,2179,5501,3453,3802]),(131001,[5096,2324,3366,4862,3443,4544,4464,3794,2227,4871,4288,4982,2800,4661,5817,4926,4737,2506,6752,4040,3121,2366,4538,4680,2860,2872,3563,4132,4414,3728,7237,2990]),(116057,[4390,5788,3335,3562,3268,3809,1940,4189,5275,2354,812,4345,5865,6213,4942,3071,3505,3793,3499,3390,2199,2554,4584,3815,3312,2247,3625,4722,2486,2669,4080,2419]),(126038,[3317,3930,3388,4120,4870,4951,5387,2858,1735,4666,2990,5615,4995,6105,4283,4939,3951,3840,2013,3903,4727,5246,4641,3235,3230,2275,3279,1804,5790,2892,1412,5651])]
private def n2_9 : LNR := [(130577,[4309,4940,4041,3607,4147,3952,3330,4639,4194,4358,4001,4726,3313,3981,3477,4176,4593,4051,3327,4119,3630,3530,4104,4235,5166,4248,4444,3846,4028,4656,4147,3262]),(120582,[3947,3976,5512,3112,3682,2830,4582,2244,3389,4521,5650,2384,4078,4212,2399,2745,5265,2346,5235,2753,1737,3390,5065,2291,4963,4868,4317,4930,3697,3109,2309,5044]),(109864,[2723,5139,2382,1900,4305,1788,4807,2682,3079,3604,2625,5437,1954,1848,5136,2344,2626,2307,4341,3133,4898,3691,4459,4529,2998,3508,3052,3964,4509,5063,2402,2631]),(126938,[4985,2488,4625,5526,3912,4908,4300,3773,3091,3689,5769,5405,1834,4626,5838,3714,3891,2383,5226,5404,3406,1870,4037,3605,2613,1988,4603,3743,4741,2956,4832,3157]),(111880,[3022,5378,3631,4669,3939,2926,2331,4318,4600,3686,1479,4181,5252,5045,4385,2975,2994,4155,3021,4521,1864,2910,2806,1556,4057,2945,2367,4753,3031,1257,4898,2928])]
private def n2_10 : LNR := [(125168,[4234,4801,3559,3781,4531,3506,3558,4368,3232,3698,3680,4328,3181,4758,3090,3474,4214,3803,3252,4285,2989,3852,3350,4500,4394,4330,3885,4133,4306,4347,4514,3235]),(122450,[4190,2041,2928,6121,3058,2605,4432,4577,4401,4013,5820,5352,4912,3008,3066,5099,2362,6238,2115,1950,2994,1947,3604,4851,3007,5203,2882,4580,4120,4846,2451,3677]),(111182,[1872,4770,2780,2699,4471,1671,4785,2992,3455,3587,3214,4281,1023,2260,4366,3640,2607,3778,4863,3175,5193,3354,4229,3369,3637,2566,1847,4289,3036,5964,3450,3959]),(132336,[4569,1517,4061,4683,3292,4205,5366,4076,3079,4324,3985,5160,3526,4928,5615,3651,4610,3808,5274,5290,4435,1383,5215,4002,2756,2148,5255,4313,4432,4018,6616,2744])]
private def n2_11 : LNR := [(123032,[3026,4005,3344,3964,3838,4111,3451,5151,3297,3773,4169,3343,3599,3692,4257,4063,4961,3321,3016,3390,4195,3600,4374,3904,4821,4243,4230,3489,3217,3849,3843,3496]),(123091,[4604,3881,5195,3299,4238,2865,5008,1378,2875,4406,5442,3421,4583,3381,3474,2246,5531,3379,4186,2099,2654,3724,4912,2248,4971,3960,4734,5900,3320,2438,3114,5625]),(130765,[6166,3699,4829,3598,4563,4820,3189,3438,4338,5097,3060,3410,4229,3298,4979,3405,4700,4655,4471,6371,4548,3794,4878,4415,3303,6519,1502,3062,1372,4655,2409,3993])]
private def n2_12 : LNR := [(127982,[3287,4753,3677,4323,3864,4210,3182,4685,3175,4459,4231,3585,3269,4295,4192,3523,4954,4347,3233,3711,3511,4058,3792,3719,4573,4301,3798,4120,4353,4656,4577,3569]),(118888,[3811,3578,5020,2340,3949,2773,4157,1850,3556,3915,5409,2907,4214,4635,2401,2319,5454,3336,4632,2369,1974,3448,5265,2688,4428,4835,4728,5114,3391,3073,2267,5052])]
private def n2_13 : LNR := [(125852,[3235,4876,3310,4518,3982,4375,3428,4238,3359,3661,4121,3290,2940,3965,3720,3525,4656,4808,3860,3855,3605,3441,4259,4091,4697,3780,3471,3709,4561,4782,3969,3765])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 32 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3864 477775872 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3864 477775872 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 9437184 3864 477775872 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,3,4,5,6,7,8,10,11,12,13,15,20]
private def cSh3 : LNN := [[11,0,1,0,2,3,4,5,7,8,9,10,7,2],[0,11,1,1,6,2,3,4,11,7,8,9,8,3],[1,1,11,0,4,5,6,2,9,10,11,7,10,5],[0,1,0,11,3,4,5,6,8,9,10,11,11,6],[2,6,4,3,11,0,1,1,2,3,4,5,7,7],[3,2,5,4,0,11,0,1,6,2,3,4,11,8],[4,3,6,5,1,0,11,0,5,6,2,3,10,9],[5,4,2,6,1,1,0,11,4,5,6,2,9,10],[7,11,9,8,2,6,5,4,11,0,1,1,2,7],[8,7,10,9,3,2,6,5,0,11,0,1,6,11],[9,8,11,10,4,3,2,6,1,0,11,0,5,10],[10,9,7,11,5,4,3,2,1,1,0,11,4,9],[7,8,10,11,7,11,10,9,2,6,5,4,11,2],[2,3,5,6,7,8,9,10,7,11,10,9,2,11]]
private def cU3 : LU1 := [[(1,8,9,20000),(1,8,9,20000),(2,9,11,20000),(2,9,11,20000),(6,11,12,20000),(6,11,12,20000),(1,8,9,20000),(1,8,9,20000),(1,9,12,20000),(2,11,12,20000),(2,11,12,20000),(1,9,12,20000),(1,9,12,20000),(1,9,12,20000),(2,9,11,20000),(2,9,11,20000),(6,11,12,20000),(2,11,12,20000),(2,11,12,20000),(6,11,12,20000)],[(3,8,10,20000),(3,8,10,20000),(4,9,13,20000),(5,10,13,20000),(6,11,13,20000),(4,9,13,20000),(6,11,13,20000),(5,10,13,20000),(7,11,12,20000),(7,11,12,20000),(4,9,12,20000),(4,9,12,20000),(4,9,13,20000),(4,9,12,20000),(8,9,13,20000),(8,9,13,20000),(4,9,12,20000),(4,9,13,20000),(3,8,10,20000),(3,8,10,20000),(5,10,13,20000),(1,10,12,20000),(3,8,12,20000),(3,8,12,20000),(1,10,12,20000),(5,10,13,20000),(6,11,13,20000),(7,11,12,20000),(7,11,12,20000),(6,11,13,20000),(8,9,13,20000),(3,8,12,20000),(8,9,13,20000),(3,8,12,20000)],[(3,10,11,20000),(3,10,11,20000),(4,11,12,20000),(4,11,12,20000),(4,11,13,20000),(5,10,12,20000),(4,11,13,20000),(5,10,12,20000),(4,11,12,20000),(4,11,13,20000),(8,11,13,20000),(8,11,13,20000),(4,11,13,20000),(4,11,12,20000),(8,11,13,20000),(8,11,13,20000),(3,10,11,20000),(3,10,11,20000),(5,10,12,20000),(5,10,12,20000)],[(4,6,11,20000),(4,6,11,20000),(5,11,12,20000),(5,11,12,20000),(4,6,11,20000),(4,6,11,20000),(5,8,13,20000),(9,12,13,20000),(9,12,13,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(9,11,13,20000),(9,11,13,20000),(5,11,12,20000),(9,12,13,20000),(9,11,13,20000),(9,11,13,20000),(9,12,13,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(53681,[2210,2417,2227,2438,2037,2420,2533,1891,1755,2116,2035,1916,2124,1817,1343,2030,1962,1883,2563,2407,1648,1845,2196,1776,2048,2044]),(50865,[2547,1664,1254,1306,1893,2069,993,611,1899,1378,2574,2064,1929,1691,1942,3016,3283,2706,1989,2780,1662,1627,2097,2582,930,2379]),(55980,[2632,2852,2868,1824,1472,2423,1828,1897,2837,1707,1390,3130,2466,2695,2141,1324,1679,2928,1586,3046,2393,1968,1530,2277,2285,802]),(51546,[2460,1108,1398,1778,2081,2207,1063,1520,2346,1548,2292,1767,2063,2151,1260,3153,3166,2838,1628,2681,1572,1031,1415,2656,1756,2608]),(52122,[997,2676,2364,687,2302,3080,1789,2513,1714,2636,2470,1567,1677,1258,2025,1635,2093,2545,1733,1194,1992,1615,1874,2577,3168,1941]),(61355,[1586,1768,1220,2181,2267,2582,2506,3115,2641,2241,1981,2564,1564,1652,2290,2655,1375,3119,2736,3402,2774,2763,2618,2158,2552,3045]),(56712,[2034,1810,2381,1704,3116,2069,1946,2239,2677,2946,2973,1742,1402,3121,2588,1984,2690,1133,1981,2944,2316,1639,2414,790,2381,1692]),(52366,[2897,1501,1806,2422,1597,2213,2439,2054,2635,2488,2682,2007,2128,955,2909,2554,1304,1367,2491,1308,2844,1685,1044,2045,1543,1448]),(48387,[2198,884,1672,1417,1165,2042,1497,2062,1059,2001,962,1401,2473,3076,1596,1625,1213,1504,2233,1862,2996,2246,2491,2062,2381,2269]),(57248,[2101,1890,1793,2581,1628,1458,2249,1907,3270,2763,2122,1715,3674,1618,1491,1738,3185,2428,1669,1591,2185,3088,2756,1768,2804,1776]),(59965,[3075,2753,1938,2273,1646,1132,2363,2680,1251,3089,2946,3052,2533,2712,2576,1442,2449,2445,2312,1903,1766,1563,2103,2770,2098,3095]),(54809,[1653,1858,3276,2395,3091,2219,2338,1647,2200,2793,1503,2895,2166,2440,1660,2684,1330,1779,823,1310,1768,2730,1676,2151,1085,3339]),(47734,[1695,1555,1265,1209,1068,1716,1717,1447,1222,2310,1054,1337,1981,3357,1796,1933,1088,1559,2557,1919,2831,2667,2193,1993,2079,2186]),(50426,[741,2962,2136,768,2316,2648,1485,1967,1728,2287,2318,1926,1885,839,2336,1782,1885,1895,1667,1434,1854,1717,1865,2339,3318,2328])]
private def n3_1 : LNR := [(53904,[2125,1917,1833,2409,2516,2331,2343,1653,2007,1778,1976,2082,2350,2273,2033,1816,1994,2275,2739,1857,1967,1829,1858,1418,2274,2251]),(55874,[1980,2957,2790,2058,1515,1934,1681,2055,3025,1337,2424,3310,2619,2741,1630,1550,1338,2923,2007,3009,2721,1679,1662,2174,1905,850]),(51885,[1997,2991,2585,2216,1131,2409,1624,2193,2466,1532,941,3176,2199,2332,2068,1246,2065,2861,1439,2652,2533,2165,918,1687,1731,728]),(52854,[2014,1609,2049,2674,3125,1552,1928,2588,1916,1310,1701,1481,2219,1572,2936,1572,1478,1685,2412,2959,628,2095,2878,3382,2004,1087]),(50414,[794,2256,2921,726,2013,3083,1919,2449,1217,1963,2680,1928,1954,1041,2209,1728,2192,2202,1721,1271,1464,1840,1796,1984,2938,2125]),(59467,[1537,1690,1534,2543,1891,2239,2793,2979,1906,2163,2177,2131,1234,1689,2208,3036,1440,3325,2194,3418,2534,2959,2370,1812,2785,2880]),(57776,[2420,2309,2105,1059,3133,2107,2271,2426,2640,3022,2619,2045,1777,3007,2797,2325,2842,774,1799,3000,2035,2189,2392,751,2402,1530]),(57670,[3176,3114,2043,3200,1450,2836,1933,2310,3070,728,2501,1358,1843,2528,2265,2481,1874,1651,1242,1065,1787,2837,2748,2235,2661,2734]),(47039,[2135,1403,1674,929,891,1745,1429,2007,1139,2356,1016,857,2208,3299,1466,1711,894,1207,2391,1927,2784,2252,2462,2247,2188,2422]),(58810,[1327,1556,2007,2832,1758,2225,2154,1928,3131,2993,1374,1569,3607,1598,1798,1956,3816,2202,1901,1797,2962,1980,3086,2575,2744,1934]),(56870,[2829,2216,1614,2586,1215,1403,2463,2532,1577,3065,3077,3291,1650,2615,2342,691,2745,2196,2253,1564,1424,1658,2225,2764,2119,2756]),(60715,[1663,1566,2350,2726,1885,1662,2352,1942,2983,3002,1719,1577,4109,1790,1776,2233,3599,2715,1688,1763,2887,2310,3013,2408,3187,1810]),(59403,[1487,1971,1449,1702,2112,2101,2885,3408,2626,1813,1983,2318,1381,1388,1998,2300,1857,3364,2691,3121,2961,3127,2307,1872,1689,3492])]
private def n3_2 : LNR := [(54538,[2075,2394,1825,2369,2126,2464,2710,1671,2030,2112,1957,2027,2536,2007,1844,2145,1899,1907,2455,2385,1593,1642,2139,1732,2219,2275]),(49226,[2509,1041,1027,1828,2066,1886,1115,1377,2439,1205,2544,2219,1672,2026,1140,2669,3082,2675,1788,2278,1211,1832,1408,2191,1709,2289]),(57660,[2481,1692,2981,2115,2593,2288,1444,2288,2575,2906,2818,1257,1700,2763,3077,2290,2633,1292,1505,3312,2083,1908,2381,585,2588,2105]),(53138,[2829,1091,2391,2521,1475,1986,2366,2245,2330,2417,2511,2067,2392,1110,2960,2741,1579,1506,2943,1246,2727,1894,570,1971,1623,1647]),(52726,[1742,2032,2576,2724,3083,1063,1733,2562,1889,1687,1378,723,2319,1830,3139,1619,1679,2476,2431,2503,1220,1926,2329,2942,1276,1845]),(51262,[1081,2752,2680,998,2413,2729,1288,2519,1471,2040,2669,1896,2237,919,2197,1567,1929,2241,1864,1167,1643,1924,1542,1889,3140,2467]),(58999,[2905,2183,2155,2483,1580,1133,2876,2017,848,3080,3117,2787,1767,2729,2886,1557,2558,2909,1681,1765,2068,1294,2370,2698,2836,2717]),(54619,[1013,1760,2577,2821,3407,2284,2166,883,2083,2634,1820,3185,1955,2710,2191,2545,1330,2054,1113,1089,2393,2675,2053,2052,1178,2648]),(59325,[2496,3458,1919,2319,2302,2476,2496,2317,2650,537,2099,1461,1784,3292,2531,2673,2704,1525,2286,793,2390,2823,2144,2662,2634,2554]),(47578,[2231,1845,1175,911,1163,1307,1667,1691,1160,2424,1658,1196,2365,3072,1183,1897,699,1163,2154,1987,2762,2907,2586,2121,2326,1928]),(52882,[1874,1778,3125,1757,3025,1820,2807,1592,2660,2727,1327,2910,1634,1920,1512,2373,1360,1927,831,1317,2230,2096,2117,2043,876,3244]),(52890,[2718,1440,2037,2512,1470,2235,2161,1929,2479,2381,2480,2295,1468,706,2663,2819,1670,806,2929,1915,2931,1559,1289,2880,1795,1323])]
private def n3_3 : LNR := [(53475,[1954,2453,1892,2310,1767,2347,2765,1456,2068,2410,2018,1867,2159,2237,1938,1867,1998,2031,2324,2143,1505,1774,2043,1859,1977,2313]),(61500,[1676,1906,889,2398,2266,3022,2315,2990,2591,2454,2366,2201,1539,2019,2454,2193,1522,3550,3057,3056,2868,3235,2183,1886,1988,2876]),(56245,[2091,2020,2098,1963,2809,2370,1700,2098,2425,2934,2986,1425,1583,3016,2748,1948,2932,648,1468,3372,2563,2263,2031,1119,2012,1623]),(53884,[3003,1468,1748,2298,1684,2433,2534,2041,2401,2183,2797,2416,2576,720,3347,2704,1428,1120,2575,1581,2772,1735,940,2181,1592,1607]),(53369,[1992,2054,2160,2407,3337,997,2112,2494,1859,1413,1862,967,2928,1877,3030,1570,1733,2398,2551,2574,987,2539,1941,2742,1432,1413]),(60550,[1120,1686,2303,2519,1780,1736,2375,1985,3016,2711,1895,2057,4188,1779,1912,2325,3526,2315,2175,1713,2954,2411,3303,2227,2608,1931]),(59600,[2713,2873,1312,3112,2499,897,2111,2828,798,2714,2694,3308,2335,2626,2406,1588,2539,2061,1969,1931,2341,1544,1849,2694,3025,2833]),(56598,[2617,2244,2682,2306,3694,2017,1946,1312,2753,2949,1750,3162,2150,1950,1411,2349,860,1845,1109,1459,1829,3029,2391,2433,1739,2612]),(60468,[3027,3233,2740,1870,2154,2690,2815,2175,2743,296,2065,1347,1490,2882,2517,2771,2736,1593,2346,1028,2356,2850,2756,2708,2468,2812]),(56150,[2627,2844,2525,3078,1323,2755,1869,2886,2637,654,2386,1461,1486,2769,2392,2743,1833,1711,1623,873,2004,2082,3194,1587,2428,2380]),(49188,[1473,1582,2167,2494,2850,944,2489,2773,1747,1709,1437,977,1337,1933,2596,1480,1954,2726,1983,2005,1181,1857,2721,2686,1353,734])]
private def n3_4 : LNR := [(54699,[2410,2332,2496,2334,2133,2524,2498,1725,1543,2078,1751,1984,1919,1809,1628,2146,2304,2132,2569,2162,2003,2147,2365,1725,2002,1980]),(51271,[2945,1451,1183,1344,2086,2054,1061,1856,2133,1734,2025,2145,2079,1970,1509,3392,3036,3265,1492,2034,1305,1827,1792,2041,1489,2023]),(56947,[2594,2980,3111,1703,1725,1912,1751,2081,2872,1759,1216,3044,2147,2695,2108,1505,2041,2830,1982,2914,2789,2216,987,2482,2325,1178]),(54130,[2250,2766,2978,2047,1515,1968,1661,1972,3032,1495,1678,3027,1993,2516,1691,1174,1595,2926,1795,2948,2712,1734,1433,2149,2176,899]),(50069,[621,2431,2709,824,1941,2586,1247,2306,1583,2308,2791,1772,1687,944,2132,1541,2260,2281,2156,1111,1928,2169,1742,2163,2760,2076]),(60069,[1314,1751,1282,2288,1994,2607,2879,3208,2085,1800,2570,2229,1838,1804,2103,2336,1641,3108,2393,3445,3084,3093,2264,1998,1974,2981]),(56428,[2047,2049,2295,1666,2937,1767,2216,2414,2358,3035,2619,1920,1544,2970,2565,2601,2792,1040,1685,3007,1948,1873,2078,608,2765,1629]),(51744,[2723,1668,2092,1992,1772,1492,2777,1781,2487,2278,2342,2133,2291,495,2829,2867,1488,1112,2486,1717,2987,1247,1059,2252,1580,1797]),(48574,[1896,1663,1459,1063,1158,1752,1489,1812,891,1866,1300,1956,2690,3189,1980,1950,790,1171,2332,1959,2972,2035,2984,1848,2161,2208]),(46643,[2390,1143,1460,980,1090,1506,1619,1942,1530,2105,1076,1268,2229,3003,1495,1444,898,1463,2420,1674,2613,2320,2488,1780,2442,2265])]
private def n3_5 : LNR := [(54967,[2348,2310,2100,2315,2436,2692,2427,1581,1734,2082,1728,1955,2275,2077,1755,1829,2281,2210,2728,2235,2064,1893,2025,1749,1981,2157]),(51066,[3046,1328,1223,1171,2345,2007,1323,1767,2387,1418,2610,2182,2026,1658,1279,2645,3066,2906,1393,2255,1614,1514,2005,2399,1317,2182]),(54712,[2265,2944,3166,1922,1167,2023,1533,1946,2908,1296,1711,3266,2176,2518,2158,1396,1512,2753,1985,2985,2340,1871,1669,2061,2121,1020]),(51299,[1577,1706,1977,2487,3271,1072,2506,2416,1630,1520,1851,994,1990,2125,3073,1643,1753,2830,2193,1831,1243,2421,2544,2594,1357,695]),(52345,[949,2987,2687,762,2211,2679,968,1933,1456,2060,2837,2076,2296,653,2490,1686,2150,2142,2244,1560,1715,2763,2005,1893,2858,2285]),(59038,[1629,2055,1492,1880,1957,2074,3067,3087,2783,1939,1866,2080,1573,1528,2420,2293,1650,3194,2256,3342,2736,2851,2209,1578,1840,3659]),(55347,[2246,2276,2359,2341,2573,2282,1418,3009,2460,2816,2651,1338,1635,2826,2694,2334,2469,1187,1601,2771,2295,1198,2619,357,1795,1797]),(58743,[2526,2968,2255,2332,2090,2458,2593,1903,2612,411,2272,1859,1101,3114,2419,2920,2809,1447,2265,741,2578,2981,2468,2640,2669,2312]),(57810,[1056,1538,1919,2703,1481,1987,2407,2143,3002,2622,1809,2138,3812,1837,1800,1941,3579,2066,1882,1583,2873,1979,3235,2323,2417,1678])]
private def n3_6 : LNR := [(54265,[2357,2152,2176,2459,2265,2619,2397,1945,1752,1955,1743,2092,2138,1957,1543,1878,2243,2058,2779,2141,1774,1778,2039,1695,2254,2076]),(51357,[2736,1266,1549,1320,2180,2018,1107,1513,1970,1237,2842,2220,2025,2096,1319,3136,2817,3215,1694,2226,1674,1537,2201,2133,1312,2014]),(54063,[2900,1860,1973,2185,1471,1829,2564,2196,2348,2922,2293,1914,2015,974,2699,3364,1715,1089,2992,1608,2619,1902,924,2653,1610,1444]),(51501,[1615,1446,2638,2326,3046,1051,2498,2727,1379,1311,1455,868,2377,2078,3146,1635,2105,2413,2141,2356,1183,2207,2135,2807,1321,1237]),(49535,[804,2831,2506,796,2389,2132,1463,2184,1538,1891,2767,2126,2191,657,2123,1401,2023,2278,1756,1178,1928,2041,1622,1542,3022,2346]),(58562,[1327,1994,1023,2163,2142,2022,2500,2973,2924,2207,2052,2228,1308,1635,2005,2271,1423,3169,2940,3200,2661,2928,2252,1756,2193,3266]),(57166,[1732,1724,2840,2686,3336,2855,1827,2267,2073,3087,1584,3211,2207,2735,1408,2572,1393,1647,1256,1524,1959,2739,1910,2684,875,3035]),(57551,[2677,2593,1493,2467,1170,1385,2238,2193,1299,3289,2741,3214,1645,2824,2985,1429,2604,2645,2439,1412,1220,1862,2557,2465,2138,2567])]
private def n3_7 : LNR := [(54668,[2258,2472,2244,2578,2179,2491,2575,1775,1721,2182,1972,1978,2140,1898,1578,2136,2007,2088,2512,2264,1786,1670,2370,1664,2086,2044]),(55730,[2343,1598,2319,2124,2935,2263,1281,2516,2705,3000,2372,1711,1376,2983,2540,1649,3118,977,2095,2989,2215,1884,1933,742,2222,1840]),(53394,[2952,1407,2098,2480,1679,1862,2247,2381,2589,2556,2376,2386,1877,901,2931,3258,1171,1361,2616,1263,2683,1518,1352,2083,2075,1292]),(53083,[1809,1535,2798,2284,2952,1127,2309,2598,1643,1650,1500,1135,2204,1936,3250,1906,1818,2701,2342,2012,1063,2345,2813,2715,1523,1115]),(51900,[531,2269,2746,1166,2313,3018,1547,2432,1291,2293,2853,1385,1914,1305,1983,1661,2382,2474,1973,1175,2111,1780,1366,2540,3298,2094]),(57223,[2965,2171,1820,2365,1252,1175,2500,2232,1403,3144,3008,3056,1486,2538,2507,691,2771,2399,2320,1789,1727,1791,2194,2798,2174,2947]),(53935,[1410,1541,2673,2271,3070,2411,2530,1183,2721,2691,1662,2985,1978,2753,1695,2046,1390,1580,1203,1657,1627,2357,1502,2619,1253,3127])]
private def n3_8 : LNR := [(54454,[2396,2294,2402,2128,2300,2246,2490,1925,1560,1809,1938,2439,1992,1587,1631,2044,2213,1723,2369,2364,1964,2146,2608,1814,2121,1951]),(50504,[2655,1649,1492,1507,2094,1521,936,1281,2320,1226,2059,2063,1701,1679,1486,3057,3039,2972,1688,2414,1974,1240,2049,2176,1290,2936]),(55108,[2135,2869,2598,2141,1559,2517,2075,2478,2730,1724,1495,3059,1933,2837,1527,1748,1483,3016,1567,2838,2460,1476,1372,2523,2410,538]),(54379,[2046,3086,2528,2105,1459,1880,1607,2170,2918,1841,1379,3315,1686,2828,1731,1850,1611,2600,1972,2852,2288,1707,1435,2547,2394,544]),(49231,[988,2699,2222,867,1554,2940,1398,2536,1623,2111,1748,1952,1956,789,2689,1265,2470,1887,1562,1499,1347,2410,1273,2122,2899,2425]),(46596,[1737,1741,1023,1258,1252,1528,1774,1748,936,1700,1917,1506,2691,3124,1648,1662,1005,908,1861,2172,3117,2455,2160,1726,1841,2106])]
private def n3_9 : LNR := [(53733,[2191,2503,2267,2346,2005,2412,2366,2033,1642,2081,2156,2153,2059,1838,1531,1939,2286,1818,2242,2212,2258,1807,2569,1840,1502,1677]),(51015,[2757,1283,1216,1353,2030,2108,1097,1479,1644,1237,1966,2793,1777,1852,1978,3143,3367,2700,1611,2219,1527,2012,2035,2149,1507,2175]),(52550,[2259,2662,2623,2327,1330,2186,2330,1834,2727,1708,751,2813,1572,2517,2090,1352,1764,3093,1463,2762,2036,1810,938,2065,2752,786]),(51411,[1592,1511,2021,2155,3240,1046,2238,2236,2545,1368,1833,1301,1996,1757,2648,1228,1813,1970,2748,2428,774,1819,2897,3225,1583,1439]),(58950,[3027,2881,2040,2745,1751,3343,2273,2586,3110,544,2228,1407,1824,3012,2561,2402,1983,1481,1922,1321,1697,2513,2726,2560,2536,2477])]
private def n3_10 : LNR := [(52963,[2202,2554,2280,2562,1929,2196,2251,1931,1617,2129,1905,1924,1644,1729,1488,2006,2277,1902,2420,2149,2089,1992,2377,1721,1677,2012]),(49644,[2341,1386,1208,1805,1855,1861,708,1618,1836,1312,2752,2079,2203,2201,1438,3495,2938,2973,1548,2109,1345,1821,1714,2060,1071,1967]),(52312,[2518,816,2023,2597,1576,2194,2649,2313,2620,2111,2479,2311,2301,1100,2376,2772,1677,1297,3144,1328,2535,1359,581,2022,2054,1559]),(55113,[1824,1335,2839,2619,2951,2865,2359,1956,2248,2791,2046,2890,2406,2386,1386,2014,1423,1477,1039,1743,1259,3133,1665,2530,1101,2828])]
private def n3_11 : LNR := [(54631,[2288,1972,2212,2352,2472,2388,1971,1791,1556,1862,1942,2597,2109,1777,1818,1854,2309,1998,2644,2084,2344,2320,2385,1632,2096,1858]),(58720,[2614,1968,2310,1473,3038,2872,2061,2294,2631,3137,3127,1538,1935,3244,3030,1868,2684,1191,1526,3360,2055,2327,2020,876,2173,1368]),(60425,[3104,1988,2205,2841,1684,1167,2560,2094,785,2618,3095,3037,1935,2703,2935,1564,2349,2818,1674,2191,2041,1501,2294,2758,3208,3276])]
private def n3_12 : LNR := [(53255,[1976,2550,2222,2480,1908,1869,2482,1837,1496,1942,2328,1914,2231,1820,1564,2315,2180,1714,1898,2594,1872,2223,1941,2000,1944,1955]),(51994,[1136,3298,1733,1464,2979,2287,887,2303,1573,2252,2203,1891,2258,1064,2352,1558,1951,1839,1782,1429,2121,1829,1416,2366,3411,2612])]
private def n3_13 : LNR := [(54417,[2020,2592,2425,2399,2039,1751,2356,1905,1976,2095,2187,1895,2179,2022,1311,2450,2032,1950,2641,2273,1709,1905,2102,1784,2213,2206])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 26 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2094 114005736 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2094 114005736 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 2359296 2094 114005736 cN3 5 9 = true := by decide
private def cP4 : List Nat := [0,1,2,3,5,6,8,9,10,11,12,13,15,20]
private def cSh4 : LNN := [[11,0,1,1,2,3,5,6,7,8,9,10,7,2],[0,11,0,1,6,2,4,5,11,7,8,9,8,3],[1,0,11,0,5,6,3,4,10,11,7,8,9,4],[1,1,0,11,4,5,2,3,9,10,11,7,10,5],[2,6,5,4,11,0,1,0,2,3,4,5,7,7],[3,2,6,5,0,11,1,1,6,2,3,4,11,8],[5,4,3,2,1,1,11,0,4,5,6,2,9,10],[6,5,4,3,0,1,0,11,3,4,5,6,8,11],[7,11,10,9,2,6,4,3,11,0,1,1,2,7],[8,7,11,10,3,2,5,4,0,11,0,1,6,11],[9,8,7,11,4,3,6,5,1,0,11,0,5,10],[10,9,8,7,5,4,2,6,1,1,0,11,4,9],[7,8,9,10,7,11,9,8,2,6,5,4,11,2],[2,3,4,5,7,8,10,11,7,11,10,9,2,11]]
private def cU4 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(6,10,12,20000),(6,10,12,20000),(7,9,12,20000),(7,9,12,20000),(1,9,12,20000),(1,9,12,20000),(2,9,11,20000),(2,9,11,20000),(7,9,12,20000),(1,9,12,20000),(1,9,12,20000),(7,9,12,20000),(1,10,11,20000),(1,10,11,20000),(6,10,12,20000),(6,10,12,20000)],[(3,8,10,20000),(3,8,10,20000),(4,9,13,20000),(5,10,13,20000),(7,8,13,20000),(4,9,13,20000),(7,8,13,20000),(5,10,13,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(4,9,12,20000),(4,9,13,20000),(4,9,12,20000),(8,9,13,20000),(8,9,13,20000),(4,9,12,20000),(4,9,13,20000),(5,10,13,20000),(7,10,12,20000),(2,11,12,20000),(2,11,12,20000),(7,10,12,20000),(5,10,13,20000),(2,11,12,20000),(2,11,12,20000),(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(8,9,13,20000),(8,9,13,20000),(7,8,13,20000)],[(3,8,9,20000),(3,8,9,20000),(6,8,13,20000),(7,9,13,20000),(7,9,13,20000),(6,8,13,20000),(5,9,12,20000),(5,9,12,20000),(3,8,9,20000),(3,8,9,20000),(6,8,13,20000),(6,8,13,20000),(7,9,13,20000),(5,9,12,20000),(5,9,12,20000),(7,9,13,20000)],[(9,10,13,20000),(9,10,13,20000),(9,10,13,20000),(9,10,13,20000)],[],[(7,12,13,20000),(7,12,13,20000),(7,12,13,20000),(7,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n4_0 : LNR := [(138107,[5684,5535,6795,6049,5318,5560,3955,4627,6382,5700,5931,4927,5652,5647,4958,5798,3746,4271,5124,5863,4557,5576,5316,5915,4495,4726]),(151641,[4873,5935,7317,3094,5069,4618,5798,5827,4319,4931,9946,4413,5074,5833,9020,5389,5266,4122,6041,4307,5818,8605,4823,5596,6257,9350]),(139289,[5842,5241,2857,3257,6836,9086,3313,3910,3739,3856,4704,5571,6811,7378,3809,6945,6350,6369,4285,6539,2065,4913,6079,4319,8765,6450]),(139422,[4909,5231,4140,3525,6361,7784,3644,5329,2399,3228,4374,5661,5882,6580,2555,5381,6146,5595,4305,8016,3105,5435,6754,7143,7568,8372]),(157964,[3382,7507,3720,7205,7128,8627,7113,4754,7642,5283,3769,3948,7504,6066,7777,4892,5327,6334,5144,5694,7160,6329,7605,8457,2451,7146]),(142101,[4053,1986,3997,4501,5191,3995,8002,5075,7424,8228,4246,6972,4745,5237,4247,6417,6043,4814,2643,8085,6654,9341,4985,4941,5543,4736]),(150981,[4291,7868,4207,5435,7694,6970,5398,3775,5196,7867,7504,8276,3382,4708,4352,5882,5054,2827,8908,6266,8920,4502,6837,3468,6532,4862]),(135534,[6223,5004,4775,5492,6590,2446,5796,5386,6823,2821,4611,6865,3528,3135,5533,7169,5246,6136,6276,1469,3363,5670,9492,4368,5245,6072]),(139504,[7743,5887,5564,3057,5590,6262,5052,6713,5632,5536,2944,4310,3356,1561,8071,4475,5784,7558,8128,8531,5027,5263,3092,6042,3814,4512]),(153031,[7441,4303,7199,8220,7337,6568,6117,7384,4272,8853,6906,7488,7682,3110,7019,5956,8965,4452,3274,4900,3139,1913,4429,5311,5419,5374]),(155274,[6588,6862,8102,8487,9016,3353,6457,5243,7345,4035,4784,5646,7418,6483,4438,2633,4945,8139,5545,5930,5856,6638,2392,3717,8881,6341]),(149233,[7139,5419,6581,6289,7023,3525,5199,5358,1779,5445,4212,6138,3733,10516,7627,6665,7049,6347,4871,7358,7490,5318,5546,6038,2864,3704]),(137438,[7630,8075,4178,3612,2598,6400,4729,7306,5701,5009,3644,6159,5019,1026,7815,3164,4561,6642,7265,6829,4977,7063,4029,5078,5978,2951]),(152957,[2003,4921,3982,8969,5224,7585,4333,6535,6179,6093,4392,4322,7959,5059,7692,4458,4188,7970,6344,5110,6825,6068,8222,6737,3373,8414])]
private def n4_1 : LNR := [(138205,[5970,5219,5863,5636,5887,4950,4396,5284,5713,6102,5263,4430,6711,5547,4073,6061,5281,4323,6300,5299,4600,5780,4704,5134,3768,5911]),(146211,[4476,7181,6939,3137,4387,3920,5458,5223,4423,8019,8854,5184,5372,6634,8439,4905,2111,4926,4518,3449,4582,7519,5239,5682,7090,8544]),(138675,[5409,5744,2503,3633,6757,8276,3619,4547,3003,3280,4942,4826,6171,6730,3648,6764,6515,6108,3684,6932,2882,5726,5908,6001,8949,6118]),(134353,[7712,4090,4428,6852,6346,4208,6849,4797,6866,3007,4866,5468,1309,3184,5918,7992,4395,6921,5305,1753,4069,4968,7123,4615,4939,6373]),(155679,[2831,6662,2812,7181,6962,8058,5858,4992,8259,5222,7037,4394,7678,5749,7628,4674,5299,7796,5737,5915,6165,5442,7206,8865,1716,5541]),(154985,[3906,9290,8488,3772,3284,5403,6544,7584,8337,4832,5091,6004,4720,6822,3004,8537,9848,6161,4591,5339,5812,4931,5623,5817,5535,5710]),(147609,[6088,8120,3295,6976,6218,6517,4182,5353,4035,9092,5597,5781,2940,4891,3473,4397,6067,3335,7589,3989,9867,5512,6219,4961,7652,5463]),(138607,[5384,2004,7883,4015,3197,6966,7606,2869,5514,5850,6845,5453,5483,7424,4111,2001,7063,7441,8473,4003,4374,4445,7189,4758,5606,2650]),(132709,[6525,7451,5821,2384,3482,5209,2266,5468,6041,5419,2631,5064,5681,1108,9026,3286,5092,6784,6728,8864,5378,5041,5258,4482,5385,2835]),(150666,[7269,3917,7586,7032,7265,6055,7171,6617,2858,8515,6090,6442,7562,3044,7267,6018,7657,4578,1033,6312,4982,2607,6850,4856,5120,5963]),(159564,[6739,6140,7623,7717,8542,2802,6442,3892,8483,3166,5905,6400,8389,5818,4871,3808,4809,8078,6413,7629,6269,4480,3772,5375,8736,7266]),(157446,[8838,4051,7646,8586,5652,9051,7490,8000,4488,7493,7650,6783,6435,3143,6433,5782,7612,4494,3125,5349,4615,4315,4521,4483,5607,5804]),(144668,[3060,919,3066,4285,5557,4357,7872,8515,6540,7285,5290,7296,5742,4772,4094,7084,4002,5032,5181,7759,6888,8862,5117,5746,6420,3927])]
private def n4_2 : LNR := [(138119,[4598,6136,5675,6819,4204,5196,5847,4899,5353,4622,5484,4578,6147,4893,4704,6006,5482,3644,6276,5984,4676,6121,5091,4969,5117,5598]),(148953,[7197,5983,5067,2438,3922,4408,7193,4534,4529,7998,8184,4637,6785,6452,8565,5851,4255,3777,5427,3184,5362,6682,3219,8011,6639,8654]),(147610,[4164,6856,5461,5400,8774,5905,3585,4462,6073,7321,6804,7220,1892,5355,4070,4620,6999,2434,8878,5375,7515,4200,5576,6792,6821,5058]),(127289,[6094,4541,4670,4726,6930,2272,4822,3777,5607,2281,5397,6829,3395,2874,5781,7558,4861,6519,4773,1746,5606,4583,8308,4599,2960,5780]),(144547,[5709,2039,1952,4914,4700,2438,4912,8539,8009,7192,5252,5782,7085,5523,3755,4983,6343,4559,4063,7485,7132,8165,6305,6389,6255,5067]),(153167,[5157,6906,7332,5066,1661,7265,6840,8555,8112,5251,5932,7280,3126,6773,3213,6714,7307,7265,4665,5579,5826,3959,4676,6174,4948,7585]),(153288,[7617,6221,5674,6521,6306,3423,5057,6797,3049,4231,6053,7089,4351,11148,7460,7273,5595,5345,6390,8328,5061,6394,6331,5383,2731,3460]),(135992,[4949,2393,7763,3992,5092,5753,7924,3383,3992,6600,5010,2225,5210,7536,5513,2226,7962,6632,6451,4915,6428,4680,7499,2963,5202,3699]),(142421,[6211,7014,5529,4505,3895,5849,4842,5262,4290,8183,2144,4662,4613,1808,7873,5623,4887,8947,7283,7411,5144,6821,4237,5473,5978,3937]),(157557,[8240,4633,7735,8217,6463,7539,5456,7272,4077,7709,7953,7302,7650,2281,6258,5582,7832,4458,2895,6037,3682,4409,7178,4996,5689,6014]),(156876,[6481,6950,7655,7301,9683,3307,7663,4940,8027,3846,6232,5063,7633,6008,3950,3458,3910,8597,6798,7014,5233,4739,2642,6211,7196,6339]),(151750,[6111,8329,8714,3204,2515,6533,5844,7622,8644,4587,4691,4172,4465,7309,3322,8169,6209,6017,3483,6169,8247,3007,6003,6782,4976,6626])]
private def n4_3 : LNR := [(136933,[4624,4339,6139,6362,5378,5378,3877,4885,5957,5680,5223,5261,5762,5708,5209,7071,4793,4909,5893,5135,4750,5102,4105,5350,4422,5621]),(152152,[4811,8391,8051,4208,2417,6310,6178,8734,7063,5150,5441,6086,4839,6652,2799,7333,7659,6867,4267,4969,7746,5480,4960,4183,4253,7305]),(151485,[5232,7758,3645,8381,6754,6242,3630,5736,6243,7812,6741,6782,2466,5872,4355,4330,6080,2649,9011,5026,7090,5404,6751,3560,7708,6227]),(155579,[3490,6841,4811,7036,6786,9864,5848,4766,7118,6140,3774,5160,6950,6663,7655,4061,4242,6943,4163,4795,7373,7103,6989,8185,2843,5980]),(138479,[3736,1971,2801,3381,6230,4755,7233,8094,7851,5518,6086,5491,6085,5569,5614,5746,4025,3278,3674,7777,7253,7359,5769,4215,6366,2602]),(151280,[6238,6067,7011,8193,8302,2433,6508,2698,6898,4934,6318,3623,6375,5411,4386,3796,6907,8201,4045,7902,6793,6199,3299,4797,6845,7101]),(148779,[6764,7463,4411,7289,5417,2974,6392,5285,2275,4840,7947,7222,4259,9542,7071,6840,4647,6683,5935,7461,4575,6377,6007,6203,2945,1955]),(139945,[6489,1690,7113,3851,3246,7295,6410,2664,6457,5135,7437,5019,6160,7190,4488,2668,6869,7803,7457,4175,5346,3244,7585,5431,5552,3171]),(135953,[5980,6979,4532,4540,3489,4564,3129,6480,5479,7208,3321,5372,3956,1632,7695,3284,7393,8633,6701,6473,3876,6121,3421,5886,5505,4304]),(151961,[8395,6287,6397,6221,5847,4451,4894,6667,2795,4036,5193,7473,4967,9917,6584,5264,5931,4227,6467,7928,6216,7417,5458,6318,2948,3663]),(148951,[4449,6850,3288,6082,7983,5307,4173,4788,6471,7461,7235,6963,3050,5949,5595,4841,7285,2879,8625,5203,8673,2448,6126,4149,7145,5933])]
private def n4_4 : LNR := [(135376,[5001,5202,5264,6413,4408,5275,3990,5235,6021,4532,5276,5281,6536,6077,5905,5723,5449,3766,5463,4578,5136,5378,4144,5294,5103,4926]),(157742,[7085,6111,5664,2497,5623,4832,6289,6021,5042,8002,7749,4642,7064,7028,9418,6805,3312,4578,6673,3824,5329,7247,4618,5809,7372,9108]),(137470,[5455,6115,2138,3924,6563,8479,4154,5611,2400,3572,6286,3993,6495,6029,3039,5987,5761,6828,4162,6292,3361,5618,6049,4833,8022,6304]),(151145,[5142,5082,6615,2817,4711,4449,5977,5356,4682,7023,9381,4166,5710,5987,8560,6413,2771,5423,6894,4284,5043,6592,4507,7732,7008,8820]),(161225,[2955,6757,3724,7681,6969,8521,5992,5543,7228,5786,5029,4092,8198,5527,7856,5726,6418,8126,6398,4283,7043,6678,7681,7486,3182,6346]),(140715,[4377,1131,3580,4828,5922,4527,5808,7828,7613,8668,5924,6393,5365,5215,2692,5486,3499,4693,3532,7519,5941,8723,5506,6395,5286,4264]),(149444,[4043,9290,7967,4261,1983,5622,6779,7370,8287,5815,5647,6182,3644,6321,2869,7867,7075,6378,4285,5419,5217,3828,5440,6198,5438,6219]),(153122,[5373,7268,4497,6646,7550,6633,5136,5312,5436,7375,5263,7825,2661,5763,4504,5028,6726,1875,9538,4957,8019,4994,6100,5364,7899,5380]),(135072,[5918,6815,5473,3347,4250,4989,2934,6597,6087,5446,4264,4809,3630,1842,8770,2578,5309,7909,5888,7921,5061,5499,4530,6004,6256,2946]),(137111,[6745,5705,6233,3455,3822,5927,3057,5643,6195,6117,3530,4922,4221,1433,8677,3619,5645,7008,7275,9307,4622,5398,4706,3864,4751,5234])]
private def n4_5 : LNR := [(142779,[5852,4219,6610,6328,5176,5873,4480,5272,6192,4399,5181,4484,5568,5736,5374,6293,5700,3739,5930,5533,5559,5763,4943,7209,5789,5577]),(137484,[4847,5414,2554,4067,7027,8377,5797,4270,2458,5071,3855,4171,5013,6745,2863,7223,6271,6860,4627,6714,1983,5287,5074,5715,7822,7379]),(128863,[3768,5993,3840,3161,7400,7607,4609,4975,1729,4019,4918,4265,5354,5740,2015,4176,5338,5712,4186,7174,3126,5385,5023,5874,5730,7746]),(135473,[8526,4373,4382,6011,6546,4080,6717,5798,6150,3541,3941,5256,3025,3694,5054,7089,3086,7302,4309,1360,6448,4482,8223,5039,4826,6215]),(158595,[2702,7472,4901,6905,7594,7549,6518,5379,8855,5432,4588,6871,7420,6165,6681,3539,4875,6769,6652,4646,4952,6874,7699,8892,3426,5239]),(139981,[3235,1851,2640,4262,5016,3690,6064,7117,7954,6645,5814,7122,6782,4437,4511,7580,5324,5123,4130,7662,6734,8274,4629,3824,5608,3953]),(154329,[3716,8561,8135,5067,3340,5030,6934,9424,7756,4899,5152,5023,3764,7176,4068,7360,8092,6774,4512,5028,6234,3813,6097,5305,6245,6824]),(136583,[5969,3632,6948,3058,3249,5534,7676,2960,5064,6622,5610,2548,8228,7291,4474,2944,7630,5383,7207,4002,5479,4634,8843,3318,5707,2573]),(152068,[6966,4767,7794,7873,6875,8270,7342,8251,3180,7715,8452,7279,7470,2199,6044,5384,5748,3324,2578,5703,4055,3397,6199,5414,5704,4085])]
private def n4_6 : LNR := [(137729,[5186,4786,5624,6196,4322,5742,4600,4552,5634,4638,4791,5576,6531,5801,6229,6936,5064,3985,5214,5118,5982,4797,4429,5057,5843,5096]),(157061,[6275,6198,5941,1882,5834,3594,6774,5446,5433,6886,8143,5105,6368,6976,8968,6573,4816,4440,7402,4110,4303,7132,4764,7513,7213,8972]),(153333,[4522,8323,8314,3170,3280,6644,5837,8183,8211,5247,6409,6151,4572,6550,3351,8089,5936,7549,3958,6417,7189,3181,5496,5701,5150,5903]),(154942,[6727,6772,3750,8120,6661,6984,4210,4718,5716,8687,6398,5789,2261,5381,4079,5937,6029,3079,9411,5297,7769,4620,6484,6083,8105,5875]),(130618,[8271,6500,5088,4803,6756,3837,5923,6093,6539,2280,3878,7900,4099,2957,4815,4470,3459,4103,4615,1828,3901,5841,8174,4974,4353,5161]),(158212,[2748,6249,4590,7635,7103,8826,5609,5602,7322,6089,3199,5383,7698,6342,8233,4935,5379,7061,5118,4673,6276,7090,8153,6979,3000,6920]),(157203,[6224,6542,7076,9202,7690,3128,6821,4771,6577,3883,5717,5155,7569,5678,4698,3998,4918,8119,5527,6752,7153,7216,3849,3369,9027,6544]),(149763,[7350,5328,6412,7378,6684,4228,4811,7642,2733,3515,6203,6490,3437,10152,6831,6226,5202,6203,6742,7822,5348,5875,5267,5131,2322,4431])]
private def n4_7 : LNR := [(137913,[5768,5365,6037,6784,4372,5291,5076,4250,5980,5069,5046,4416,5429,5635,5431,5956,6102,3482,4710,5243,4873,6205,4514,6101,5523,5255]),(145703,[3607,1496,5139,3716,6366,3760,6682,7854,6448,7277,3896,6744,6390,4865,3434,7390,4737,4864,5016,7050,7157,9350,5399,6535,6541,3990]),(152992,[5317,9084,7688,4492,2473,6508,7079,9132,8361,5084,5512,4373,4413,6259,2832,7119,5867,6100,4953,7173,6134,3423,6142,5610,4918,6946]),(156517,[6929,7110,4292,6899,7375,8263,3903,5003,6124,7083,7700,6437,3655,4490,3829,6127,6588,2801,8790,5653,8798,5459,6152,4183,7097,5777]),(130047,[8245,4575,4537,4884,7779,3143,4220,5821,7005,3574,4240,6014,4455,3928,4399,6763,3095,5791,4838,931,5162,3941,7689,5250,3227,6541]),(156445,[6554,4492,7063,8142,6197,6178,7805,7024,2745,7135,8029,7112,8233,1593,6920,6875,8333,5298,3235,6085,4599,2439,6447,6796,5918,5198]),(140265,[5665,3100,7516,3919,3695,5669,8645,2814,3971,6356,5549,3658,6682,7662,4686,3251,7343,6770,7785,4174,5893,4318,8351,3987,6403,2403])]
private def n4_8 : LNR := [(137063,[4490,5018,6094,6905,4853,5324,4266,5410,5181,4921,5416,5129,5456,5354,6131,5824,5151,4768,5129,4737,5736,4490,4132,6808,6021,4319]),(151342,[6205,5914,5279,2299,4398,4236,6367,5026,5299,7042,7461,5943,7048,6935,9579,5281,4351,3922,5222,2923,6575,6954,4300,6214,7570,8999]),(130721,[5330,6786,2626,2720,6775,8526,4683,4882,2345,2705,4797,3854,6721,6250,2538,5799,5497,5515,3232,5984,3103,6148,5211,5561,7601,5532]),(131054,[4376,6743,1384,3913,5385,7816,5923,5823,1514,3731,4841,5757,5983,6477,3233,4648,5912,6050,3312,5754,3455,5107,4788,5142,7578,6409]),(157172,[3390,6575,5202,8075,5284,8878,5523,3785,7086,6241,2137,6666,6670,6612,8389,4382,5094,6327,4971,5641,7257,6401,8407,6951,3229,7999]),(144670,[7680,6287,5248,3663,4257,5247,1979,7568,6809,6447,3432,4882,5395,2348,8657,3186,6560,6844,7636,7991,4102,6216,5718,5122,6904,4492])]
private def n4_9 : LNR := [(143099,[4694,4450,6175,6531,4601,5361,5646,5102,5648,3637,5137,5480,5131,5107,6138,6549,6518,4775,5323,5560,6076,5863,5064,6956,6501,5076]),(147779,[5779,5203,4685,1584,5460,3592,6316,6076,4924,5933,8133,4773,6652,6527,8743,5321,4547,4733,6601,4328,7565,3971,3295,7410,6132,9496]),(132499,[4845,5694,2101,3729,6187,8839,5654,4633,3182,3630,3721,5861,4133,7100,4142,6071,5570,6203,3707,6193,2207,5033,4707,4215,7586,7556]),(133246,[7567,4642,5416,5074,8490,2991,4694,4696,6111,2759,5266,5061,3920,2437,4929,7447,4841,6149,4639,1705,4672,5965,9713,3799,3145,7118]),(141961,[7384,2362,7623,4219,2407,7873,6296,2489,5508,5625,7610,5634,6497,7461,3032,2945,7647,7526,7237,3168,5783,6298,6742,4250,4359,3986])]
private def n4_10 : LNR := [(139790,[5276,4701,5276,7462,3901,5616,6034,5452,5336,5075,4348,4643,5312,5790,5799,5239,5752,3740,5961,5452,5039,5642,4935,5944,5820,6245]),(152603,[5106,5143,6977,2458,6416,5134,7854,4646,4544,5857,9374,4452,4963,5611,9447,6623,4137,4514,7034,4255,5433,7522,4197,5338,5984,9584]),(146634,[3559,6984,5222,6975,7059,6254,3646,4378,3735,7885,7213,7843,2037,3912,3629,5223,5698,3708,8525,4337,9810,4746,5426,5996,7453,5381]),(154614,[7265,7733,3587,7395,5192,2797,6024,4672,3306,3977,7955,6593,5229,8719,7326,6991,7215,6326,6255,8408,5026,6808,6622,8023,2609,2561])]
private def n4_11 : LNR := [(138565,[4658,4444,6970,5963,4662,6297,4309,5556,5152,3883,5171,5228,6256,5401,5749,6042,5257,4666,6145,4847,5678,5714,4735,5395,6004,4383]),(147443,[3762,9774,8727,4570,3247,5481,4851,7422,8486,6813,7231,5162,4101,7649,3379,6721,4614,5557,2492,5444,4317,4699,6600,5228,5979,5137]),(150559,[7147,7888,6529,8481,7635,4076,7281,3916,7370,4736,6418,3761,7505,5026,4037,3631,4087,6959,4806,6875,7046,6976,728,5432,6709,5504])]
private def n4_12 : LNR := [(137480,[4475,4574,5029,6286,5132,5191,4811,5577,5492,5934,5191,5793,6145,6051,6081,6860,4378,5840,6131,5061,4908,4433,4159,4186,4875,4887]),(151851,[1993,5719,4966,6457,6846,8375,6339,5700,6111,6463,3010,6032,6940,6448,6373,3291,4154,6744,5785,5398,5304,5577,8265,8498,2877,8186])]
private def n4_13 : LNR := [(138179,[4907,5868,5959,5853,4703,4642,4157,4496,5259,6124,4528,7143,6322,5981,5522,6324,4343,5484,4992,4591,4943,4993,4987,5236,5942,4880])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 4096 26 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWKz cBKz cU4 16777216 5574 807806376 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWKz cBKz cU4 16777216 5574 807806376 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWKz cBKz cU4 16777216 5574 807806376 cN4 5 9 = true := by decide
private def cP5 : List Nat := [0,1,2,4,6,7,8,9,11,12,13,15,16,20]
private def cSh5 : LNN := [[11,0,1,0,3,4,5,6,8,9,10,7,11,2],[0,11,0,1,2,3,4,5,7,8,9,8,7,3],[1,0,11,1,6,2,3,4,11,7,8,9,8,4],[0,1,1,11,4,5,6,2,9,10,11,11,10,6],[3,2,6,4,11,0,1,1,2,3,4,11,7,8],[4,3,2,5,0,11,0,1,6,2,3,10,11,9],[5,4,3,6,1,0,11,0,5,6,2,9,10,10],[6,5,4,2,1,1,0,11,4,5,6,8,9,11],[8,7,11,9,2,6,5,4,11,0,1,6,2,11],[9,8,7,10,3,2,6,5,0,11,0,5,6,10],[10,9,8,11,4,3,2,6,1,0,11,4,5,9],[7,8,9,11,11,10,9,8,6,5,4,11,0,2],[11,7,8,10,7,11,10,9,2,6,5,0,11,6],[2,3,4,6,8,9,10,11,11,10,9,2,6,11]]
private def cU5 : LU1 := [[(2,4,6,20000),(2,8,10,20000),(2,8,10,20000),(2,4,6,20000),(2,4,6,20000),(2,4,6,20000),(5,10,11,20000),(5,10,11,20000),(2,9,11,20000),(4,11,12,20000),(4,11,12,20000),(2,9,11,20000),(2,8,10,20000),(2,8,10,20000),(2,9,11,20000),(2,9,11,20000),(5,10,11,20000),(5,10,11,20000),(4,11,12,20000),(4,11,12,20000)],[(3,5,7,20000),(3,8,10,20000),(3,8,10,20000),(3,5,7,20000),(4,8,12,20000),(4,8,12,20000),(4,9,13,20000),(5,10,13,20000),(5,10,13,20000),(4,9,13,20000),(6,7,8,20000),(6,7,8,20000),(3,5,7,20000),(3,5,7,20000),(6,7,8,20000),(7,9,11,20000),(7,9,11,20000),(6,7,8,20000),(4,8,12,20000),(4,8,12,20000),(4,9,13,20000),(7,9,11,20000),(7,9,11,20000),(4,9,13,20000),(3,8,10,20000),(3,8,10,20000),(5,10,13,20000),(5,10,13,20000)],[(3,8,10,20000),(3,8,10,20000),(4,6,9,20000),(4,6,9,20000),(4,6,9,20000),(4,9,12,20000),(4,9,12,20000),(4,6,9,20000),(4,9,12,20000),(4,9,12,20000),(3,8,10,20000),(3,8,10,20000)],[(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n5_0 : LNR := [(78577,[2815,2458,2588,2334,3111,2817,2464,2026,2501,2187,2665,2399,2553,1880,2787,2336,2242,2379,2003,3096,2162,2279,2773,2212,2454,2987,2543,3140,1796,2164,2205,2221]),(79048,[2859,3220,1622,1626,1912,1922,2921,2598,3413,1972,2883,1717,2121,1887,2267,3454,2067,2924,2141,3340,738,2194,1558,2720,3018,1220,4388,2196,3190,3540,2068,3352]),(77787,[780,3600,2128,2994,2198,1908,2777,2871,4076,3081,1481,2456,3039,3079,2981,2226,877,1942,1395,2914,2899,2025,2105,1494,1783,2264,1017,3652,3361,2547,3584,2253]),(71596,[1845,3128,2346,1864,1822,2501,2959,1811,2409,1446,1984,1537,1320,1646,1890,3562,2179,2713,2258,3428,1129,2297,508,2750,2730,1647,3888,1572,3037,2401,1920,3069]),(79769,[3652,2932,1913,3417,2751,1328,3756,1947,2601,1807,2406,3657,2689,2510,3626,1016,3387,2062,3587,1987,2756,1409,1932,2039,1833,2380,2768,1983,3298,2436,1440,2464]),(78535,[2618,2331,2236,1356,4296,1866,2775,2683,1126,4230,3427,1488,1056,2831,1243,2460,1865,2611,3406,1907,3500,2666,2398,2120,1865,2774,2996,2998,3646,1503,2237,2021]),(70962,[1812,1100,1783,1581,1239,2561,1534,2631,1987,2224,1012,3224,1226,1708,3314,2874,3008,3063,2906,1079,1875,2163,2880,2136,3037,2710,1797,3516,3059,1527,2560,1836]),(76486,[2527,1420,1203,2173,1853,2388,3153,2106,1234,3043,1436,3132,2968,3600,2299,1822,1887,2236,1182,3255,3149,2426,3462,3360,2825,2237,3384,1298,1598,3681,2290,1859]),(74316,[2128,2414,2337,2177,2485,927,2595,2384,1837,1594,3070,1480,3640,1943,2054,3547,4286,2281,1591,2078,2865,4041,3414,1711,1874,1887,1330,1493,1975,1256,2451,3171]),(81412,[2950,1322,3024,1760,1958,2007,2234,2780,2488,1706,3585,3090,4149,3490,2108,2234,1627,3177,4120,2210,2558,3263,1083,2334,2469,2292,2476,3323,1075,2202,3315,3003]),(84841,[1697,1850,3004,3527,2734,2982,3102,3178,4175,2787,3649,3042,2336,2664,1356,1848,2612,2113,2234,2289,1707,4238,2564,3223,3592,3228,1800,2367,3160,3006,1075,1702]),(87355,[2539,2845,2707,4082,2789,2722,1316,2508,2285,2471,1626,2756,2107,3967,2429,2919,3580,3520,1255,1960,2391,2489,2089,2770,2160,4444,3333,2764,2238,2524,2934,4836]),(78311,[2832,3578,3154,2637,2806,1692,1210,2598,2401,2936,3438,1748,1863,2420,2837,2717,3461,2090,2854,2301,1890,1719,2221,4093,1868,1786,1941,1757,1121,3386,4230,726]),(85599,[3479,2619,3913,3256,2016,3320,1425,3103,2571,2131,2155,1603,2474,2390,2839,3156,1671,2227,3809,3256,4005,2447,3786,952,3391,2073,2994,1604,3140,3046,2383,2365])]
private def n5_1 : LNR := [(75160,[2392,2326,2299,2534,2813,2835,2229,2106,2951,2197,2299,1433,2420,2331,2411,2455,2307,2203,2246,2547,2672,2100,2501,2679,1810,2886,2547,2363,1823,2431,1944,2070]),(72841,[1893,2971,1054,2417,2964,2339,2299,2429,2830,1819,3094,2632,1289,1442,1981,3549,2131,2474,3021,2885,341,2051,957,1414,2878,1443,4102,1636,2583,2255,2396,3272]),(77364,[878,3303,2184,3365,2417,1524,2501,2977,2413,1299,2670,2682,2733,2544,1951,1992,1379,2187,1484,3786,4269,1889,1809,1412,2257,2480,1459,3538,3545,2620,3447,2370]),(88237,[3098,2913,3087,2691,2726,3473,1402,3040,3737,2027,2305,2232,2291,3488,2687,3134,2194,2659,3731,3152,3930,2662,4242,1698,4062,1709,3043,1106,3415,1620,2582,2101]),(77770,[2575,4539,2411,1857,2342,1699,3328,1963,1943,1226,2318,3962,2283,2212,3495,1034,2048,2646,3657,1029,2788,2411,3333,2862,2183,2773,2526,2805,2303,2602,441,2176]),(80365,[2427,1888,3724,612,4040,2240,2838,2052,1602,4261,2541,2403,1802,1879,1194,2143,2499,2353,2201,3000,3124,2214,2928,2037,2287,2506,3181,3481,3673,2403,1921,2911]),(74719,[2138,310,1993,1405,1363,2143,2085,2826,3318,2293,1421,2611,1883,1592,3430,3211,2517,2242,2964,1111,2093,1422,2747,3345,3146,3425,1213,2961,3798,2093,3514,2106]),(90967,[3409,3553,2300,3692,3715,2408,1698,3295,1841,2934,1876,2755,2835,2795,3021,3212,2677,3924,1505,1657,2666,2891,1766,3333,2624,4857,3495,2732,1915,2099,3504,3983]),(75347,[3170,3275,2688,1715,2233,1691,3415,3356,1892,3035,1504,1328,4474,1943,2695,3054,3459,2766,1485,1735,1554,3797,3300,1641,1647,1198,1274,1759,1956,1548,2074,2686]),(80141,[2691,1560,3181,1572,1694,3293,2220,2130,3196,2205,3316,3075,3743,2429,2017,2129,1374,2855,3995,1932,3500,3340,805,2229,2146,1846,2172,2873,768,2863,3221,3771]),(75598,[2894,2268,1727,2744,3506,1736,1944,2309,1013,1779,2285,1867,4373,2309,2013,3857,4118,2530,2193,1748,1447,3026,3048,1503,2277,1533,717,2602,2467,3032,2319,2414]),(87970,[2447,3086,2694,4588,2143,3171,2205,3319,2097,3152,974,2890,2908,3013,2061,2874,3408,3440,2716,1780,2421,2730,1808,3370,1769,3737,3835,3611,2724,1279,2540,3180]),(79394,[2950,3362,2669,2683,2513,1478,3591,1332,2387,1534,3112,4151,1579,3241,4085,2306,2588,2122,3046,1558,2880,1364,2996,3031,933,2325,1779,1791,2926,2534,1202,3346])]
private def n5_2 : LNR := [(81272,[2535,2825,1883,2413,2159,3011,2566,2777,2724,2551,2561,2098,2217,1961,2597,2225,2836,2432,2597,2741,2918,2594,2911,2773,2536,2329,2389,3116,1927,2799,2066,3205]),(78969,[1385,3896,1800,2832,2174,2225,2102,2797,2329,2261,2114,2467,3464,2975,3152,1989,1724,2268,1501,4197,2559,1950,1625,1837,1502,2717,1674,3764,3680,2625,3450,1934]),(70189,[2430,1239,1110,2739,1047,2012,2341,1915,978,3230,1436,3755,1686,2920,2453,1697,1526,2354,1551,2950,2500,2717,3816,2090,2753,2251,2731,1208,1267,2824,2739,1924]),(83756,[3655,3122,3652,2339,2071,3196,826,2369,3826,2645,1732,2583,3743,1741,2507,2414,2484,2392,3126,2923,3821,1952,3612,1366,3163,2525,3479,1464,2944,1768,2626,1690]),(80141,[3227,3056,2171,3042,3084,1609,3778,1887,2559,1540,2054,4160,2802,2935,3438,1630,3185,2129,3490,1538,3513,993,1951,2899,1699,2225,2542,1858,3106,2693,807,2541]),(76112,[3106,2185,2543,1255,3335,2336,2979,2020,1743,4099,3506,1857,1757,2314,499,2300,2489,1857,2269,1325,3488,2109,2150,1907,1640,2403,3218,3670,3333,2110,2421,1889]),(81930,[2873,2851,4081,3829,3130,1061,1784,2645,2416,3062,3233,2060,1788,2091,2661,2231,2560,2356,2368,2911,1830,2342,2793,4194,3806,1269,2203,2874,1403,2686,3265,1274]),(86200,[2129,2825,3296,4026,3192,2524,1706,2565,2257,2677,983,2385,2196,3735,2144,3196,3350,2711,1813,2077,2396,2856,2043,2835,1930,4914,3866,3180,2058,1988,2552,3795]),(75805,[2548,2397,2493,2362,2117,878,3382,2627,1479,1631,2393,1103,3777,1741,2356,2876,3741,2332,1737,2163,2853,4660,3046,2455,1836,1692,1771,1473,3223,934,2710,3019]),(83102,[2967,1268,2807,1566,2212,2256,2381,2353,2797,2016,3563,3051,3769,3976,2142,2668,1375,3797,4149,2411,2681,3395,1377,2568,2347,1913,2271,3327,1023,2436,3022,3218]),(76129,[3340,2570,2336,2763,3318,2078,2889,2208,1815,1391,2135,1438,3747,2566,2169,3102,3562,2626,1720,2092,1951,3148,3443,1672,1947,1684,559,1549,2441,1823,2764,3283]),(78515,[2691,2606,2325,1133,3563,2969,2100,2319,711,4005,3768,1942,2416,2831,1161,2135,1838,2461,2266,1760,2749,1522,2922,2897,1820,2395,2694,3060,4121,2420,2256,2659])]
private def n5_3 : LNR := [(78758,[2478,2429,2161,2696,2445,3363,2673,2336,2271,2257,2697,2037,1871,1872,2707,1963,2970,2637,2435,2640,2526,2426,2929,2074,2218,2534,2511,2985,1829,2622,2534,2632]),(78115,[3093,2794,2138,1017,4091,2832,2296,1922,1560,4461,3346,2719,1706,2463,913,2255,2312,1838,1876,1063,3357,2404,1868,2119,2644,2151,2600,3268,3595,2034,2419,2961]),(73935,[2517,470,1710,1169,1813,2055,1869,2544,3026,2398,1461,2154,1597,1989,3998,3261,2689,2262,2737,1346,2056,1665,2610,2501,3345,3115,1214,3153,3749,1911,3254,2297]),(79445,[2582,1779,1093,2965,1421,2572,3208,2533,1086,3890,2431,2971,2589,4023,3183,2362,1442,1716,1574,2694,2604,2772,3022,2511,3611,2469,3291,1450,1526,2934,3027,2114]),(83225,[2972,4072,3348,2392,1836,3089,1047,2193,2812,1855,2062,2221,2642,2425,2765,2792,1548,2430,3596,2292,3669,2823,4204,1680,3854,2420,3140,1842,3063,2497,1674,1970]),(77238,[2458,1535,3107,1582,1282,2503,2031,1567,3254,2476,3163,2401,3992,2734,2356,1300,1336,3169,3745,2020,2800,3665,1276,2754,1699,1995,2194,2902,1221,1987,3143,3591]),(75748,[2441,1170,3384,3005,2689,3161,2344,3119,3299,2550,3509,2177,2606,1832,2156,1766,2317,2471,1684,2620,2139,3077,1213,2578,2526,3680,1792,1248,2833,2921,899,542]),(82728,[3204,3523,4118,3187,3099,1329,2060,2911,2016,3008,2575,2743,1207,1967,3097,2637,2474,2541,2653,2770,1821,2621,2200,4385,3045,1540,2005,2945,1179,2641,4094,1133]),(83748,[2325,3414,3722,2270,2446,1447,1578,3545,2404,2981,3261,2420,1870,2478,2922,2119,3530,1145,2884,2850,2136,2097,2891,4422,2534,2123,2663,2310,1667,3310,4028,1956]),(82972,[2551,1477,3703,2805,1900,2767,3021,2795,3575,2421,3706,2645,2386,2909,2216,1824,2843,3121,1607,2296,1818,3690,2378,2393,2501,3586,1777,2010,3697,4015,855,1684]),(76764,[2194,1416,2046,2150,2602,2599,3910,2417,1356,3175,1228,3722,2530,3800,2482,2155,2087,1829,1413,3099,2420,2540,3081,1859,3260,2473,2870,1009,1225,2777,3149,1891])]
private def n5_4 : LNR := [(80983,[2713,2252,2468,2523,2784,2764,2569,2033,2479,2264,2696,2707,2758,1811,2526,2533,2401,2511,2254,3407,2488,2028,2931,3107,2579,2585,2278,3062,2250,1889,2472,2861]),(77172,[2423,2772,2265,2045,2259,1465,3216,2353,3469,2132,2033,1744,2345,1495,1556,3495,1745,2890,2541,2938,691,2122,1725,2625,2873,1528,4742,1907,3023,3283,2243,3229]),(78802,[1210,3458,1616,3193,2282,1621,2343,2836,3564,2591,1878,2752,3053,3096,2433,2834,1553,1820,1294,3255,2981,2473,1815,1283,1555,2282,1434,4165,3251,2989,3378,2514]),(79329,[288,3827,1694,3410,1879,2012,2427,2777,2714,2113,3300,2737,2777,2136,2823,2716,1563,2176,1464,2689,3806,2726,2322,1823,1709,1947,1654,3416,3314,3139,3474,2477]),(84223,[2910,3247,3861,3392,1927,4541,1263,2418,2798,2463,2047,2044,3391,3058,2704,3366,2047,2551,3170,2284,2764,1992,3409,1655,2985,1785,3394,2125,3520,1654,2006,1452]),(79260,[3767,3307,2211,2796,2614,2361,3822,2459,2832,1346,2123,3799,1900,3084,3513,1653,2688,1840,3059,1511,3155,1344,2361,2895,1000,2301,2211,1902,3007,2649,876,2874]),(80733,[2420,2452,2854,1333,4243,2664,3035,2188,1036,4952,2667,1958,1501,2421,2062,2399,1857,2423,3380,2267,2880,2532,2488,2268,1530,2412,2761,2797,3489,2324,2413,2727]),(79139,[2573,3456,3522,3096,2522,1779,1430,2387,2644,3334,3574,1749,1567,2580,2980,2455,3383,1471,3041,2439,2141,2231,2102,4384,2022,1418,2252,2360,896,2881,3672,798]),(87561,[2532,2966,2656,3831,3009,2466,1369,3101,2291,2417,1783,2742,2413,3490,2110,2494,3742,3259,1805,1586,2236,2559,2180,2716,2485,4945,4059,3137,2146,2066,3230,3740]),(73713,[2821,3383,2552,1767,2551,1579,2694,2988,1702,2371,1758,1472,3978,2119,2099,3356,3978,2576,1716,2309,1792,3586,2894,1870,1605,1656,877,1469,2104,1500,1635,2956])]
private def n5_5 : LNR := [(83142,[2206,2350,2418,3011,2952,2779,3246,2028,2993,2471,2520,2511,2525,1941,2182,2616,2475,2411,2682,2556,2905,2676,3148,2724,2596,2548,2052,2745,2320,2534,2894,3127]),(74821,[2524,3103,1525,2460,1744,2016,2878,1189,2756,1822,2539,2147,1441,1514,1706,3314,2051,3022,3104,3353,828,2541,1313,2169,1928,2454,3667,1009,3706,2940,3249,2809]),(75401,[854,3381,1990,2698,2372,1618,1837,3057,2405,1542,2658,2472,2704,2526,2651,1983,1389,2185,657,4127,4113,2116,1352,1810,1944,3038,1417,3047,3405,2686,3064,2303]),(73890,[1660,1049,1653,2874,2056,2994,3046,2370,1323,2663,1600,3431,2930,3588,2187,1604,2302,545,1556,2424,2346,2572,3005,2910,2742,1857,3828,1285,1924,2695,2777,2094]),(87107,[3049,2792,3893,2233,1506,3586,1288,2631,2855,2103,2862,3475,2785,2768,2192,3779,3040,2798,3236,3015,3784,1863,3880,1198,3057,1879,3250,2085,3641,1841,2519,2224]),(82736,[3501,2940,3248,3098,2450,1920,3436,1669,2326,1399,2660,3910,2012,3357,4324,1961,2539,2912,2447,1407,3017,1838,2330,2651,1571,2609,2237,2089,3103,3824,748,3203]),(82618,[2688,1976,2257,2933,2549,3433,2370,3140,4116,3086,3901,2809,2334,2579,2328,1842,2671,2438,1274,2854,1215,3995,1973,3396,3509,3226,1965,2256,3014,2284,697,1510]),(79765,[3105,3287,4204,2990,2417,1407,2263,2758,2362,2838,2947,2281,750,3206,2149,2508,3109,1600,2992,2864,1742,2140,2062,3987,3032,1425,1276,2656,1337,2929,3742,1400]),(77662,[2495,1390,2679,1985,2134,3421,1914,2496,2886,2347,2915,2226,3759,3390,2803,1845,1210,3220,3823,1811,2985,3029,433,2091,2107,1246,2238,2725,968,2688,2853,3550])]
private def n5_6 : LNR := [(77813,[1976,2408,1991,2487,2881,2858,2713,2094,2690,1831,3018,2045,2312,2267,2428,2073,2696,2409,2223,2840,2557,1872,3111,2589,2579,2856,2317,2522,1965,2093,2669,2443]),(75671,[3062,3021,1582,2238,3134,1980,2972,3257,2547,1453,2474,2299,1561,929,1994,3622,1407,3122,2570,3057,1497,2245,580,2480,3175,1880,4132,1248,2320,2255,2962,2616]),(74681,[1661,770,1967,1019,1470,2748,2191,3396,2780,2489,1194,2120,1851,1202,4150,3654,2080,1886,2967,1501,2613,1971,2505,3444,2899,2920,1554,3026,3023,2570,2424,2636]),(75214,[2948,1115,1625,2375,1841,2841,2473,1387,1220,3093,1872,3304,2334,3568,2833,1948,1546,1698,745,2602,2608,2763,3166,2416,3221,1897,3141,1455,2010,3649,2713,2807]),(87363,[3392,3656,2865,2223,2566,3179,1047,1783,2935,2252,2590,2382,3048,3418,2732,4047,2143,2360,3696,3764,3318,2785,3738,1558,3501,2707,2598,2201,3225,2322,1849,1483]),(74966,[1928,1654,3083,1946,1972,2227,1658,2454,2607,2491,2496,2612,4196,2787,1138,1544,1380,2892,4509,2463,2527,2034,1195,2859,2854,2604,1748,2307,1017,2119,2281,3384]),(81193,[1950,2124,3907,2483,2479,3606,3612,3444,3341,2950,3351,2779,2838,1939,2466,1910,2492,2563,1353,2171,1231,3782,1985,2095,2425,3793,2105,1639,2838,3052,1508,982]),(78744,[2643,1897,2705,3571,2482,3544,2582,2855,3924,2986,3744,3285,1916,1853,1448,1806,2216,2623,2140,1602,1481,3948,2113,2034,2438,3258,1253,2002,2810,3125,1331,1129])]
private def n5_7 : LNR := [(81350,[3030,2360,2536,2662,2271,3279,2961,2812,2304,2088,2619,2420,2490,2289,2676,2446,2551,2229,2448,3151,2157,2046,2866,2297,2442,2322,2436,3476,2193,2396,2392,2705]),(75599,[2743,1632,3025,1044,3683,2304,1856,2126,1629,4398,2732,1994,1579,2243,937,2486,2003,1557,2428,2187,2936,1992,2670,1801,1799,2404,2914,3144,3442,2903,1601,3407]),(73944,[1882,769,1549,1555,2984,2216,1686,1997,2262,1565,1168,2214,1806,2298,3147,4080,2898,2537,3639,1444,1899,2290,2709,2598,2948,3253,1306,3518,2866,2998,2386,1477]),(74725,[2192,1729,1456,2071,1695,3085,2754,1364,1329,2753,1747,3940,2989,3408,1860,2092,2067,2814,1036,2756,2229,2801,3647,3460,2114,1412,3446,1748,1962,2734,3032,1003]),(74750,[2603,2967,2968,1920,2494,1535,3141,3515,1982,2212,1633,1511,4668,1992,2045,2680,3786,2737,1461,1619,1313,3250,3125,1239,2195,1582,1464,1477,2317,2023,2553,2743]),(82550,[1907,1568,2552,1938,2344,2307,2485,1819,2388,3169,3661,1991,4175,3324,3540,2264,1517,2868,4089,2659,2868,3311,1222,2704,3199,2228,2458,2781,1137,2104,2268,3705]),(80544,[2221,3384,3774,2669,3033,2130,1546,2267,2344,2933,2650,2433,1020,2480,2917,1249,4035,2325,2618,2617,1808,2733,1918,3504,3498,1277,1968,2841,1738,3077,3678,1859])]
private def n5_8 : LNR := [(83913,[2872,2508,2086,2613,2527,2882,3112,2435,2697,2259,2546,2834,2768,2266,2035,2122,3031,2507,2844,2729,2426,2455,3231,2887,2487,2644,2260,3374,2813,2526,2569,2568]),(75721,[2024,3461,1769,2366,1529,1803,3246,1401,3108,2047,1822,2815,1475,864,1201,3275,2375,3387,3249,2867,1407,2737,1043,2831,3033,2103,3422,1208,3073,3164,2616,3000]),(75321,[1318,3710,1525,3183,1817,1978,2284,2842,2998,2430,2318,2238,2565,2828,2581,1432,1149,2574,1056,3588,2994,1503,1464,1152,2096,2403,1383,3454,3721,2747,3860,2130]),(76372,[2356,1526,1814,2607,1168,3030,3592,2688,528,3380,1230,3637,2313,3824,2272,2472,1948,2323,1633,3201,2686,3453,2975,2530,2371,1760,2993,1888,1653,2671,2505,1345]),(86590,[2767,3197,3314,2273,2238,3376,1515,2456,3765,2106,1774,2134,2521,3823,2342,3489,2694,2448,3540,2763,4377,2509,3804,1328,3460,1846,3239,1540,3468,2151,2370,1963]),(79419,[2369,3023,3867,2610,2812,1863,1689,2774,2409,2633,3087,1878,1185,2444,2863,1433,4038,1643,2689,2643,2332,2608,2118,3549,2529,1165,2918,3021,1557,2688,3978,1004])]
private def n5_9 : LNR := [(80912,[2156,2505,2500,2553,2837,2973,2973,2278,2377,2310,2935,2640,2585,1858,2976,2045,2805,2331,2531,2784,2041,2059,2791,2170,2925,2945,2205,2463,2195,2188,3007,2971]),(73889,[2402,3282,1337,2112,1926,2369,3102,1908,2644,1955,2639,1737,1782,2076,1510,3813,2468,2698,2487,2628,988,1666,733,2224,3503,1699,4063,1883,2712,2665,2009,2869]),(72661,[1255,802,2116,1801,2146,2209,2494,2691,3572,1919,606,1840,1210,2330,3241,3374,1933,3039,2729,1256,2375,1614,2961,2856,3094,2395,1372,3528,2864,2078,2626,2335]),(74586,[2091,1160,1056,3315,1552,2659,2548,2419,1001,3462,1734,4034,2407,2720,1862,1785,1414,2777,1893,3223,2580,2922,3867,2572,2104,1941,2711,953,1690,3031,3178,1925]),(85582,[2079,1594,2392,3313,2584,2818,2698,3936,4372,3148,4211,2744,2137,3164,2367,1995,2722,2836,1836,2805,2008,3972,2349,2799,3185,3208,2115,1751,3210,2547,1082,1605])]
private def n5_10 : LNR := [(80336,[2174,2071,2568,2918,2715,2582,2694,2470,2450,2585,3054,2552,3125,2059,2729,2578,2585,2527,2553,3010,2154,1450,2913,2589,2370,2733,2456,2369,2138,1961,2423,2781]),(76622,[2475,2020,2468,1399,4128,1798,2309,3394,1514,4020,3214,1381,1515,2160,1565,1583,1248,2588,2709,1517,2920,2011,3119,1939,1349,2606,3716,2707,3465,2842,2221,2722]),(73067,[2092,543,2211,1394,2093,2784,1175,2378,2801,2137,1400,2089,1218,1970,4455,2489,3071,2473,2226,1482,1701,2017,2690,2079,3616,2794,1330,3686,3026,2291,2754,2602]),(74537,[2186,2699,2630,929,1966,2554,1948,2749,2417,1619,2478,2598,4030,3172,2312,794,741,3243,4155,1812,2073,3045,1620,2448,2538,2874,2302,2581,882,1944,2414,2784])]
private def n5_11 : LNR := [(81695,[2197,2463,2386,2546,2173,3298,3182,2385,2378,2194,2952,2249,2610,2029,2649,2187,3057,3004,2809,2546,2944,2156,2709,2500,2052,2960,2310,2401,2512,2879,2660,2318]),(73567,[3107,2428,1134,2652,1986,1543,3138,1395,2853,1724,2754,1780,1430,1847,2583,2680,2904,2731,2813,3620,1107,2347,975,1522,2593,2005,4289,1801,3149,1736,2589,2352]),(86003,[4060,3624,3485,2159,2033,3349,1851,1647,3039,2728,2059,2108,2523,2452,3006,3303,1773,1652,3468,2430,3538,3403,3801,1426,3471,3156,2843,1642,3209,1756,3005,2004])]
private def n5_12 : LNR := [(78671,[2362,2659,2045,2269,1897,3094,2794,2860,2400,2020,2812,2216,2346,2010,2016,2683,2792,2137,2550,2746,2790,1954,2683,2624,2540,2720,2395,2761,1823,2786,2047,2840]),(75582,[2772,392,1762,2795,2201,2374,2943,2108,1396,2968,1106,3117,2500,2925,2227,2010,1925,2122,1174,3331,3500,2951,2989,3264,2866,1905,3518,1325,1534,3115,2627,1840])]
private def n5_13 : LNR := [(81574,[2717,2617,2442,2625,1900,3054,3226,2275,2671,2472,2567,2022,2736,2242,2642,2116,2858,2744,2066,2595,2393,2052,2897,2419,2682,2678,2695,3377,2131,2578,2326,2759])]
private def cN5 : List (List (Nat × List Nat)) := [n5_0,n5_1,n5_2,n5_3,n5_4,n5_5,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n5_12,n5_13]
private theorem okm_5 : s105Meta cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 32 cN5 = true := by decide
private theorem okc_5_0 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2476 196178432 cN5 0 2 = true := by decide
private theorem okc_5_1 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2476 196178432 cN5 2 3 = true := by decide
private theorem okc_5_2 : s105Hoist cSh5 cWKz cBKz cU5 4194304 2476 196178432 cN5 5 9 = true := by decide
private def cP6 : List Nat := [0,2,3,4,5,6,7,8,10,11,12,13,15,20]
private def cSh6 : LNN := [[11,1,1,0,2,3,4,5,7,8,9,10,7,2],[1,11,0,1,5,6,2,3,10,11,7,8,9,4],[1,0,11,0,4,5,6,2,9,10,11,7,10,5],[0,1,0,11,3,4,5,6,8,9,10,11,11,6],[2,5,4,3,11,0,1,1,2,3,4,5,7,7],[3,6,5,4,0,11,0,1,6,2,3,4,11,8],[4,2,6,5,1,0,11,0,5,6,2,3,10,9],[5,3,2,6,1,1,0,11,4,5,6,2,9,10],[7,10,9,8,2,6,5,4,11,0,1,1,2,7],[8,11,10,9,3,2,6,5,0,11,0,1,6,11],[9,7,11,10,4,3,2,6,1,0,11,0,5,10],[10,8,7,11,5,4,3,2,1,1,0,11,4,9],[7,9,10,11,7,11,10,9,2,6,5,4,11,2],[2,4,5,6,7,8,9,10,7,11,10,9,2,11]]
private def cU6 : LU1 := [[(3,8,9,20000),(3,8,9,20000),(2,8,10,20000),(2,8,10,20000),(5,9,13,20000),(5,9,13,20000),(3,8,9,20000),(3,8,9,20000),(5,9,13,20000),(5,9,13,20000),(2,8,10,20000),(2,8,10,20000)],[(2,10,11,20000),(2,10,11,20000),(3,9,11,20000),(3,9,11,20000),(5,7,10,20000),(5,7,10,20000),(5,11,13,20000),(11,12,13,20000),(11,12,13,20000),(5,11,13,20000),(5,7,10,20000),(5,7,10,20000),(2,10,11,20000),(2,10,11,20000),(5,11,13,20000),(5,11,13,20000),(11,12,13,20000),(11,12,13,20000),(3,9,11,20000),(3,9,11,20000)],[(5,10,12,20000),(5,10,12,20000),(5,10,12,20000),(5,10,12,20000)],[(5,11,12,20000),(5,11,12,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(5,8,13,20000),(5,11,12,20000),(5,11,12,20000)],[],[(9,12,13,20000),(9,12,13,20000),(9,12,13,20000),(9,12,13,20000)],[],[],[],[],[],[],[],[]]
private def n6_0 : LNR := [(522904,[26914,19990,13419,19762,16645,24427,18432,18108,15776,22967,21555,23446,19601,19377,16222,20192,22036,20261,20090,21568,20209,18861,21021,23950,23308,14767]),(461342,[19785,3483,18056,9924,25110,8753,26858,12508,20300,12155,21738,15799,15204,14808,23233,15803,16402,27680,18247,27304,22201,21157,8570,23834,20655,11775]),(461185,[21609,5452,16548,10735,23185,12939,25218,16130,20244,7698,19578,16413,15113,15471,24715,15214,13110,26799,14350,28946,21495,23931,11673,25087,16159,13373]),(511862,[8162,26352,23961,27241,26338,21341,17712,15288,17921,13921,30364,11822,19246,21582,17188,31714,23842,25901,12385,8983,16326,14183,20096,29751,19139,11103]),(459401,[20692,19517,17051,27932,10006,19065,24316,26092,17309,15593,25934,13521,18228,9643,15421,9184,10806,19253,29968,13175,16475,8766,21297,12270,14596,23291]),(568177,[25200,21632,28030,20939,33308,23989,29438,28734,9610,16660,13320,14998,13222,18694,18843,23823,19067,16347,23378,19367,32721,23112,31971,14641,27825,19308]),(542275,[20492,23168,13466,27716,15730,19807,20907,21733,19645,14843,18921,16193,15155,24434,33784,29863,34354,19046,26326,26645,14174,24195,14707,7006,20658,19307]),(577742,[18543,21022,25223,24923,23776,21416,9701,28921,22993,21294,27754,24542,15764,24423,15691,18698,21509,19887,29925,25392,30735,25396,6711,29840,15266,28397]),(547482,[18649,23359,21872,19128,22761,6038,28274,31468,18488,35353,17012,24511,31759,13885,26367,19279,26361,13672,18541,19652,15400,21814,20561,27725,11804,13749]),(525477,[14416,22565,26349,18732,14230,17078,7068,13830,18128,22845,25535,18909,20760,18253,32059,8720,13817,19740,23556,17912,18348,35396,29976,19518,30606,17131]),(484671,[16171,32609,16386,13050,14703,10482,29250,5551,13236,16064,11648,25764,19379,29003,13614,17625,19139,13807,20779,13998,21316,21424,15480,22783,19651,31759]),(478858,[17217,10182,10949,16396,13210,14487,7091,24920,26267,17536,11498,21526,22573,23101,24168,31611,11041,11215,14584,16699,30228,10755,28927,20031,18248,24398]),(573917,[22316,25934,20864,21319,20684,8820,29176,26432,27132,28853,20964,23132,32320,3879,24493,22057,28912,19034,15839,21754,20316,25412,25526,27741,11737,19271]),(473008,[22475,26594,19964,24164,11420,20601,24000,25005,18893,21539,24508,14018,15807,10366,19166,15014,5151,25604,32149,14144,17916,5295,15769,10452,13885,19109])]
private def n6_1 : LNR := [(517021,[25292,18958,11151,23302,20554,21300,17004,17830,18419,25743,19130,19024,17443,21268,18076,17547,22826,19687,19345,18823,24019,20694,22189,20793,21504,15100]),(542103,[14320,28194,19876,28787,30906,18798,21266,18384,25013,11417,27921,10000,24726,28527,17898,29422,16832,25582,14141,11714,15625,14114,23253,31055,21673,12659]),(453966,[20491,10710,18829,7021,22847,14994,26732,14342,22184,8029,16972,14375,15049,20263,22655,14631,13119,27192,15915,28819,25429,26423,10195,21042,9318,6390]),(581545,[16469,16728,26712,25969,20204,24525,11565,29219,20551,23695,29177,25529,16604,21266,13428,21201,21713,24085,27008,21460,30069,31465,5909,27831,19116,30047]),(530091,[21082,23150,27380,23015,18128,28092,16622,16542,18815,18652,11834,17925,34589,25321,17467,6226,24768,24675,9915,30362,21985,7709,16596,18453,24236,26552]),(461097,[17559,21368,16409,24198,11738,21662,23604,28897,19742,14174,24160,14980,17287,9703,10830,7420,16071,21801,33069,11650,15165,9726,21936,13597,13836,20515]),(535680,[24566,23927,30869,20409,33263,23355,23893,27506,17748,14720,7047,18848,13708,11923,11491,21812,16040,13844,20554,19207,23576,25280,23215,13808,36699,18372]),(483773,[1435,15266,13078,13128,18711,15214,7177,20651,23802,22196,14636,26008,20680,19317,14286,30186,15282,17359,23527,28509,23311,12915,30787,14941,19622,21749]),(541886,[17060,11837,18394,18377,29326,38771,25525,17297,28181,21779,16086,32034,16786,20923,31803,16891,14811,17351,16630,10310,13850,19387,24719,22584,15510,25664]),(529451,[21415,20010,23248,24341,22483,8582,24101,24578,19220,33614,11845,16038,33456,7347,21845,22003,25479,12865,20531,24454,10054,23598,20295,29085,9320,19644]),(510363,[15774,24317,33006,14037,14821,16158,12297,24055,9872,28361,31175,25087,16143,30601,31642,10001,14142,8174,18259,19388,13967,22527,23845,18985,25212,8517]),(506540,[18549,32684,18672,12544,15497,10763,26297,10036,15379,15458,11879,21128,10849,26291,18762,17504,25054,18755,22408,11042,23108,21763,21186,28677,18397,33858]),(529172,[23652,22446,12033,26795,13785,18265,19607,22127,23466,9263,22101,18579,13602,20278,35141,28899,33711,14420,20217,27433,10529,22625,13719,6778,25401,24300])]
private def n6_2 : LNR := [(528449,[26643,19678,14228,21023,16443,23481,19511,17760,19292,23129,19572,22385,17707,20406,14647,20053,23433,21982,20764,22702,18806,19824,24045,24455,21343,15137]),(514214,[12026,29647,21829,29229,28519,22774,11349,15408,17108,9536,25337,13083,25513,22024,19664,27788,16181,25779,13474,13461,11961,13822,19803,33066,22481,13352]),(544784,[16321,23988,8642,28191,18596,19598,23420,21068,20902,16315,19184,17627,16505,22932,34378,27480,32295,18714,25643,27381,15330,24013,13014,7834,25296,20117]),(588962,[20896,15387,25908,23552,18438,26961,13778,28735,22143,17282,32564,22267,23412,24638,14473,21505,23773,14374,28174,24294,30031,30985,8946,29806,15721,30919]),(528832,[18301,16012,29329,20819,16782,25102,18340,16502,19291,23683,16811,18978,32410,24665,17918,9816,28905,29128,9222,24960,23796,8376,15583,12712,26624,24767]),(471191,[18652,19432,17461,27822,10024,17600,26153,26708,18590,15098,22173,16596,22336,13660,16232,10014,10099,20340,34615,12001,17511,8953,18946,13754,16569,19852]),(470335,[15994,26461,16615,14932,11430,11756,26844,8748,9699,19078,11865,19217,15456,31334,14971,17331,20448,11587,16492,11308,20283,23885,14978,25348,21619,32656]),(499909,[9577,11180,13883,11846,15439,12479,9911,26888,24405,17391,11206,26274,26639,23248,15646,32306,13427,18398,23249,24307,21672,13164,30188,18220,23691,25275]),(523090,[16371,10211,21895,16671,31004,33364,25550,18459,19471,26843,23219,34947,14408,25636,28568,17972,18143,13052,18575,11575,10667,16905,21757,16559,12071,19197]),(550686,[19901,19864,21992,27184,23523,6542,27229,26349,24044,34468,11395,17687,31409,9110,26148,18489,26002,15829,18544,19577,14348,27062,21771,30006,12186,20027]),(493031,[6165,15476,16813,7276,12772,18529,9568,22481,26156,23875,14319,20725,22242,19370,17241,35858,14359,16303,22457,25450,23440,12487,29106,18320,19260,22983]),(572031,[23805,20443,24425,27606,22660,23669,7363,29036,21331,17425,30646,23828,16990,24609,14053,19886,20410,18425,22505,25092,36576,27436,10435,25591,9057,28729])]
private def n6_3 : LNR := [(556851,[25278,20506,16625,20609,15439,23641,23518,19485,19733,22462,22788,23359,22617,22564,21950,21590,21460,21182,22763,22797,24319,17461,21920,24793,23460,14532]),(536756,[22655,21743,27732,21728,29013,25429,29519,23400,15347,16725,15114,14362,10944,9472,12562,23355,19200,8160,15519,22680,31209,23630,28621,15806,32225,20606]),(525980,[16881,18012,14169,38385,13605,15552,23013,19649,14406,16743,18123,23772,13631,20730,31026,27772,29511,19510,17159,32814,11558,24903,14542,4835,22319,23360]),(585083,[23714,16395,22551,26295,27623,20993,12266,30781,21885,22931,31777,18883,19768,29774,14265,19769,17781,17348,25829,25701,31092,29692,11022,23362,11896,31690]),(524886,[24916,18872,30841,18002,18534,23657,16051,19093,29309,24414,13576,12407,26626,25917,17446,9235,29372,28484,8602,23900,22609,8332,16702,11729,22544,23716]),(529116,[18327,22457,27902,17335,14923,17339,9364,17205,19719,24791,27871,19541,18033,21081,29327,7274,8901,22290,22664,17396,14521,37806,32342,16472,29533,14702]),(489936,[17636,30527,19915,10881,17951,7479,26608,17800,10271,20804,16946,22815,10348,35719,20225,11560,22907,6060,20788,17293,14246,15101,16638,29418,22262,27738]),(475153,[4844,16754,12030,11076,14411,15424,6297,24539,26268,24038,10462,25687,17058,23514,15479,31539,14644,18897,22688,21755,24538,14543,27475,15251,19763,16179]),(538588,[20701,11546,17258,18156,34889,36045,24527,15469,20919,23845,18735,38962,18455,20918,25883,17277,15182,21367,17666,9239,11371,18720,23339,16235,15773,26111]),(530317,[18731,14481,20179,20341,28282,35642,25062,10614,35674,19846,15823,31982,21155,21127,27466,15727,16836,9416,20883,15294,9859,19214,20788,18453,14147,23295]),(523314,[22650,15791,27984,17937,18920,22942,17188,18582,17847,28175,14555,10404,33034,28076,18138,13390,27350,28725,9795,20616,24178,11905,15831,8874,24169,26258])]
private def n6_4 : LNR := [(524948,[28872,18930,13883,21989,18383,21999,18281,15985,19588,23034,19733,23565,20082,20867,14517,20531,20020,21101,21612,21959,19127,19291,20698,22216,23301,15384]),(516144,[15520,26563,21680,30820,29118,15931,15160,18211,22292,12323,29800,10189,21738,26797,17177,28629,18310,21527,11112,11233,12339,15470,23761,28038,18605,13801]),(454281,[21165,5214,20503,10069,23226,13037,22234,15830,16973,6402,17752,15509,15315,15001,22684,15421,18353,26965,18073,28338,20841,23783,13259,24641,12634,11059]),(460894,[22532,8099,19269,7927,25654,13470,22401,14925,14437,5322,20837,17243,18405,13350,25152,17340,15848,27070,17817,28876,21855,20743,11047,24594,14084,12597]),(450543,[19786,18014,19174,25395,10340,17827,20001,23589,18912,13837,23983,15207,21084,7812,16140,9978,15998,16288,35674,8905,18745,6475,17874,12789,16294,20422]),(544941,[22687,26329,31800,24974,31564,23076,25729,23495,18708,13596,10029,21594,13201,11615,13058,21523,18356,10900,19646,24115,31436,22271,28170,13717,26992,16360]),(538126,[21750,21682,14515,25662,13942,21807,22525,20830,18607,16996,16882,13598,16540,24419,36137,33811,31270,19465,25653,23188,14924,22928,9941,6796,23688,20570]),(574573,[17889,20573,25689,24567,22688,22119,11372,27312,28550,26573,27648,22165,15906,21889,16789,21677,13946,21651,28577,23540,27630,27637,0,28018,20736,29432]),(543921,[22772,24647,19458,19462,20931,7667,28638,31867,20464,27441,16639,26810,36787,9701,17975,21803,25900,19377,15367,17943,15794,28961,19484,20715,10653,16665]),(536878,[24611,26056,21212,18756,21388,9818,23689,28110,22073,34805,18196,21478,27197,3522,23055,22476,28897,18414,12994,18020,14283,25706,21471,26036,7810,16805])]
private def n6_5 : LNR := [(500987,[26470,17918,15258,19541,21177,19163,12880,14955,16362,21970,19450,22541,18746,18487,15231,20560,23699,18334,22941,18431,19908,17853,19487,20085,22780,16760]),(526252,[15802,24353,26149,32693,27844,11835,17479,16729,27864,12329,24320,17896,22068,31351,15112,29243,16352,27479,14637,8921,14804,16203,20482,24441,20668,9198]),(465143,[21919,7601,23564,8889,21675,15306,26443,9388,20678,9941,19243,15014,13606,14808,24491,20527,13904,26637,19599,30527,22088,21054,9818,25497,12163,10763]),(527527,[22689,15242,28194,16171,18662,22579,19177,18932,18144,28330,15514,12790,34725,27701,18001,11717,22889,29783,9375,23884,23413,11358,15681,9499,27258,25819]),(473556,[20581,26373,16498,24612,13377,19326,23284,24000,20293,17008,24921,14588,20454,11046,17202,7905,9827,22115,36920,16390,16442,6566,21146,11015,10108,21559]),(541348,[22378,27373,31446,15608,29326,29268,27498,28117,16774,14262,9422,18447,15117,11160,10467,29314,13756,12058,20222,21921,24833,24341,24239,14732,33747,15522]),(526867,[19691,23055,10233,25697,15761,23909,21514,21273,29770,10756,20414,17767,17874,20729,32146,25634,31583,9516,21080,26875,9688,25484,13166,5397,26999,20856]),(543033,[15901,12843,18099,18064,35678,35234,24734,13756,19891,25177,23363,36951,19546,22278,26630,19921,15684,21076,18027,12492,12175,18850,26085,14987,9391,26200]),(505503,[14842,20786,30454,16641,12958,16788,7755,15400,17634,27331,24401,16920,17694,19875,31761,5469,12638,19938,20753,14944,16438,36010,28277,16896,28361,14539])]
private def n6_6 : LNR := [(524034,[29226,20472,12634,19776,17919,23037,17585,17793,19288,24948,19144,19837,19273,20874,17152,20342,19343,21720,19994,21013,19691,20053,20559,23720,23039,15602]),(522544,[13738,27605,24373,28366,26742,20017,16565,17026,24844,11256,28451,12245,22088,23188,16334,31101,19209,27794,10357,9621,12516,16533,20331,28097,21095,13052]),(576855,[20237,19721,25307,20032,26099,25231,10346,31051,22136,20649,27397,18793,17383,22592,14964,20150,20769,20053,29324,23721,24758,27461,5781,30765,19087,33048]),(512548,[20918,17459,28357,16703,22753,23982,14461,16712,22462,23352,14807,14134,31554,23742,18620,8329,28888,27073,10732,23243,22987,7331,13509,10328,25502,24610]),(467365,[19598,20405,19252,26906,7120,22412,25441,26602,20220,14391,24463,14031,17830,11180,16600,10953,13388,16752,31830,11433,18649,6748,18870,17282,15389,19620]),(540434,[21955,18362,30032,22229,28315,22514,28909,25297,19192,18863,13733,18658,8321,9915,11916,24597,21310,11763,16650,18356,30897,22742,26808,15486,36165,17449]),(511883,[8847,15717,11214,7394,14915,17973,14098,29587,25890,17091,14156,20649,27084,26106,17915,31628,12680,19642,20466,23826,24549,16047,31981,17592,22029,22807]),(486636,[16602,34085,13142,11497,16879,9676,29365,8235,15403,20085,15640,22194,12868,27386,13762,16236,19722,18972,15062,12738,22131,23851,17933,19857,18057,35258])]
private def n6_7 : LNR := [(534033,[27668,20416,15781,19646,16712,23019,18624,16160,19386,22173,21492,25017,20423,17999,18150,21273,22785,20116,20610,20767,19953,18062,21229,24992,24837,16743]),(557639,[18414,22205,15961,28995,17596,20064,23664,18822,16409,15186,18346,18645,15857,23030,36465,32056,34432,21803,27230,26291,14794,22519,14948,6684,24512,22711]),(593964,[22801,20163,28140,25188,22362,21514,13561,22959,22700,22713,32623,26451,24329,25961,16149,25000,13787,17928,27611,25225,33343,28279,5136,22715,15206,32120]),(527361,[16882,18503,29729,20163,18439,29462,18640,16247,17751,23810,15035,14250,30931,25145,16971,8013,30842,27229,10310,29829,22510,7178,19832,13419,21232,25009]),(459705,[18329,16761,19132,26987,10559,20345,25264,23353,10910,16854,21938,14729,24970,12002,15969,14483,13053,19614,36699,7144,20575,8091,17354,11444,14271,18875]),(485545,[21436,28491,18862,10721,12342,11167,28569,10297,10439,15794,15978,19644,15358,30050,13834,20279,22381,14313,13940,10701,17111,25573,21061,23993,16318,36893]),(496389,[7865,11880,14418,12898,12278,14221,11451,25412,29223,25382,13720,19023,16301,21073,18024,33825,13624,17848,19502,26019,21922,11326,30240,21975,22092,24847])]
private def n6_8 : LNR := [(526226,[29232,24161,14061,18825,21746,19021,16799,15472,21497,23968,20751,20633,17316,18019,16669,20467,22442,23439,21022,21001,18970,18074,22363,20907,19576,19795]),(505261,[11053,30771,23011,29324,28202,19891,14385,13387,19394,11529,29612,15696,26725,22327,16023,31861,19348,21346,10602,7572,15568,16606,18736,24376,17605,10311]),(456781,[22352,2171,24113,8167,20579,13925,25247,12782,20683,10332,21931,9477,11800,17145,19242,18620,23808,24141,16799,25723,21506,25535,16595,21502,8806,13800]),(438611,[19557,9955,23502,5095,23556,14903,17950,13067,16491,9252,14631,14119,16248,15548,20536,21501,21516,24793,20872,25695,23255,24614,10401,18264,7213,6077]),(440804,[22791,18045,10146,24146,9447,22406,20783,33164,15567,10680,24731,13422,17819,7284,17644,10062,11608,21317,22671,6340,16946,11307,17412,14055,16286,24725]),(537518,[18130,21165,16117,30704,17735,10357,32205,28592,19480,32030,16257,27058,29694,7693,21671,18614,18190,20622,6226,28465,13218,28104,19376,25201,11766,18848])]
private def n6_9 : LNR := [(507679,[27386,20601,14837,19014,18277,24648,17310,17123,19148,24266,18395,18224,20723,22086,13636,21057,18141,16967,19323,22000,16249,22886,20384,19264,19447,16287]),(521324,[15486,21865,23012,31813,28019,12835,18273,12728,23958,18433,30647,15184,18754,26398,12144,32030,22829,28247,13746,6387,14414,15253,21993,22533,22748,11595]),(464203,[18705,6462,23479,7563,21009,12721,28469,13279,22111,10122,19975,20974,15686,20044,18936,18561,15441,28230,19053,27618,22039,25580,10435,19970,13496,4245]),(516851,[21377,19699,33886,14798,14031,28680,13464,22105,19796,23802,13584,13543,26458,24265,21325,11597,30267,31478,7340,20544,21054,10926,17262,12598,19805,23167]),(563924,[21176,7773,18218,14699,33000,36961,28087,20051,13854,22987,23742,26741,18529,23199,30197,21245,18870,24819,20245,10955,14797,20486,30783,20914,12544,29052])]
private def n6_10 : LNR := [(539900,[29018,23124,14950,17658,17895,23250,20971,18094,23628,24712,21588,20629,21032,21169,19059,20272,17883,22732,19769,21270,21710,20389,20934,21523,20101,16540]),(538490,[8448,28807,19070,29816,29825,22027,22442,15001,21653,14316,32519,8771,24203,22759,17384,29818,19072,27767,11764,12524,18286,16401,24338,29424,17477,14578]),(577791,[18586,15413,21328,21445,25707,23867,10671,31454,20713,23750,32756,20873,18862,23290,12584,17552,21495,20470,26297,24146,24918,28998,6310,30135,23088,33083]),(506521,[10046,14082,8778,11802,18657,12645,8106,31015,26771,18075,15380,24181,21757,22999,19373,26454,14942,19560,19539,28515,20568,10919,34155,22192,23089,22921])]
private def n6_11 : LNR := [(526699,[27178,21214,19266,15438,17036,21196,18913,14334,20225,22792,22854,18614,21514,16667,16763,23882,17754,20174,22836,23010,15275,19788,22966,22603,23000,21407]),(536643,[21042,21750,11743,32001,14617,17327,20116,20589,18537,12297,24465,22563,10474,21671,30382,29091,30461,24855,18025,34040,10238,24136,16415,2930,22054,24824]),(517565,[18219,37537,19144,15786,16137,14097,26638,12493,14243,12923,4554,26647,13472,30877,15834,13029,25627,19464,22223,19713,20050,21669,22005,29465,15164,30555])]
private def n6_12 : LNR := [(520340,[22919,21432,13161,23360,16413,23791,20518,18481,19092,28379,17647,19445,17226,22562,17431,18436,17620,20557,17913,21730,22124,21488,20801,22066,20559,15189]),(471904,[15526,20828,21713,24848,9178,20447,26652,29203,12094,16956,25589,17380,15571,15295,19114,8397,16287,17139,35791,15695,14841,1300,19404,21203,15296,16157])]
private def n6_13 : LNR := [(531972,[24161,20350,15082,18411,14046,24882,21959,16839,22775,19960,20873,23450,24911,19749,20169,20753,20155,18425,20563,17567,25018,20221,19466,23240,23855,15092])]
private def cN6 : List (List (Nat × List Nat)) := [n6_0,n6_1,n6_2,n6_3,n6_4,n6_5,n6_6,n6_7,n6_8,n6_9,n6_10,n6_11,n6_12,n6_13]
private theorem okm_6 : s105Meta cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 16384 26 cN6 = true := by decide
private theorem okc_6_0 : s105Hoist cSh6 cWKz cBKz cU6 268435456 19960 10358441600 cN6 0 2 = true := by decide
private theorem okc_6_1 : s105Hoist cSh6 cWKz cBKz cU6 268435456 19960 10358441600 cN6 2 3 = true := by decide
private theorem okc_6_2 : s105Hoist cSh6 cWKz cBKz cU6 268435456 19960 10358441600 cN6 5 9 = true := by decide
private def cP7 : List Nat := [0,1,2,3,5,7,8,9,10,11,12,13,15,20]
private def cSh7 : LNN := [[11,0,1,1,2,4,5,6,7,8,9,10,7,2],[0,11,0,1,6,3,4,5,11,7,8,9,8,3],[1,0,11,0,5,2,3,4,10,11,7,8,9,4],[1,1,0,11,4,6,2,3,9,10,11,7,10,5],[2,6,5,4,11,1,1,0,2,3,4,5,7,7],[4,3,2,6,1,11,0,1,5,6,2,3,10,9],[5,4,3,2,1,0,11,0,4,5,6,2,9,10],[6,5,4,3,0,1,0,11,3,4,5,6,8,11],[7,11,10,9,2,5,4,3,11,0,1,1,2,7],[8,7,11,10,3,6,5,4,0,11,0,1,6,11],[9,8,7,11,4,2,6,5,1,0,11,0,5,10],[10,9,8,7,5,3,2,6,1,1,0,11,4,9],[7,8,9,10,7,10,9,8,2,6,5,4,11,2],[2,3,4,5,7,9,10,11,7,11,10,9,2,11]]
private def cU7 : LU1 := [[(1,10,11,20000),(1,10,11,20000),(2,9,11,20000),(2,9,11,20000),(7,9,12,20000),(7,9,12,20000),(1,9,12,20000),(1,9,12,20000),(2,9,11,20000),(2,9,11,20000),(7,9,12,20000),(1,9,12,20000),(1,9,12,20000),(7,9,12,20000),(1,10,11,20000),(1,10,11,20000)],[(3,8,10,20000),(3,8,10,20000),(4,9,13,20000),(5,11,13,20000),(7,8,13,20000),(4,9,13,20000),(7,8,13,20000),(5,11,13,20000),(7,10,12,20000),(7,10,12,20000),(4,9,12,20000),(4,9,12,20000),(4,9,13,20000),(4,9,12,20000),(8,9,13,20000),(8,9,13,20000),(4,9,12,20000),(4,9,13,20000),(7,10,12,20000),(2,11,12,20000),(2,11,12,20000),(7,10,12,20000),(5,11,13,20000),(2,11,12,20000),(2,11,12,20000),(5,11,13,20000),(3,8,10,20000),(3,8,10,20000),(7,8,13,20000),(8,9,13,20000),(8,9,13,20000),(7,8,13,20000)],[(3,8,9,20000),(3,8,9,20000),(5,6,11,20000),(5,6,11,20000),(5,6,11,20000),(5,6,11,20000),(7,11,12,20000),(7,9,13,20000),(7,9,13,20000),(7,11,12,20000),(7,11,12,20000),(7,11,12,20000),(3,8,9,20000),(3,8,9,20000),(7,9,13,20000),(7,9,13,20000)],[(5,6,10,20000),(5,6,10,20000),(7,10,13,20000),(7,10,13,20000),(5,6,10,20000),(5,9,12,20000),(5,9,12,20000),(5,6,10,20000),(5,9,12,20000),(9,10,13,20000),(9,10,13,20000),(5,9,12,20000),(7,10,13,20000),(9,10,13,20000),(9,10,13,20000),(7,10,13,20000)],[],[],[],[],[],[],[],[],[],[]]
private def n7_0 : LNR := [(71478,[2559,3422,3047,2491,3373,2619,3229,2667,2442,2879,2272,3174,3105,2570,2414,2575,2640,2640,2964,2638,3087,2009,2014,3343,2497,2808]),(73749,[2827,2691,1219,3124,2811,4087,1993,3088,3888,3079,1994,3411,2566,2232,4440,1343,1818,2191,3830,2461,3403,3423,3354,4097,3083,1296]),(68493,[2435,1437,2732,2636,3413,2557,2682,3131,1798,1332,4476,1945,2601,3903,1826,1975,2726,1469,3136,3659,3725,1914,3800,2990,1782,2413]),(70512,[1668,1351,2795,3066,3073,2596,3160,3787,1717,1766,4435,3051,2566,2802,1827,2610,1981,1721,3233,4172,3090,1719,4231,2823,2556,2716]),(69676,[1057,3175,3104,2843,1961,2394,2893,3501,1821,2522,3282,3124,3314,3359,3807,1585,3327,3984,1232,2613,2507,3193,2102,2304,3538,1134]),(70507,[3540,1320,1998,2199,2702,3512,3283,2675,2261,4946,3830,1996,2371,1641,2345,3503,3350,3493,2098,3562,1886,2535,1599,3342,2471,2049]),(74824,[2809,3814,2014,3156,1923,4182,2925,3922,3212,1744,3206,2816,2887,2519,1501,3332,3870,3303,3610,1639,1829,2720,3153,2623,2416,3699]),(73657,[3253,1424,3481,834,2341,2267,4145,1925,3594,2120,2867,3524,3196,3159,2533,3834,2285,3194,2404,1562,3471,4488,3233,3278,2382,2863]),(69266,[3187,3116,4023,1178,3191,3188,1733,2937,3689,2873,2307,2403,2755,2635,3570,3069,2089,3398,2463,3202,1952,905,3974,825,1717,2887]),(68871,[2501,2165,4409,2703,2329,2002,1607,1387,3485,1657,2414,2900,1825,2641,2553,3229,3622,2169,4067,3343,958,2368,1818,3356,5112,2251]),(65763,[2604,3793,2784,3270,1356,1283,3179,2781,2252,4207,1716,1079,1831,3166,2334,3617,2241,1636,3528,1720,2888,3107,3429,2318,2015,1629]),(71174,[1597,2748,2170,3337,2577,4063,3385,568,3760,3190,2798,2551,1647,3675,3015,2469,2960,2375,2223,3277,4042,2792,1933,1323,2462,4237]),(68435,[3452,3417,3303,780,2971,2983,1617,3541,3123,2943,2510,2806,1364,3247,4011,2369,1316,3379,2285,3174,1879,1742,3133,1786,1951,3353]),(68169,[1056,3462,2396,2990,2248,2275,2106,3563,1955,2060,2934,2818,3777,3924,3141,2094,2577,4357,1050,2482,2523,2905,2259,2412,3703,1102])]
private def n7_1 : LNR := [(73103,[1984,3215,2908,2785,3200,2371,2793,2278,3196,2942,3051,2385,3038,2281,2421,3002,2895,2881,2719,2495,3131,2380,3130,3606,2947,3069]),(73268,[2524,1942,2172,2500,2840,4066,2244,3456,3819,2882,2308,3488,3596,1364,3931,2471,2253,1906,4516,2523,3781,2873,2470,2947,3335,1061]),(67994,[2293,1844,2024,2746,2757,2279,3883,3395,1297,1434,4390,3515,2303,2912,2156,2516,1715,1521,3001,3800,2900,1442,3971,2776,2268,2856]),(73126,[3409,1459,3813,2254,1951,2672,4096,2001,3594,2049,1983,3529,3402,3098,1997,3192,1475,3560,1646,2731,2622,4698,4045,3385,1956,2509]),(59469,[2102,1688,2301,3064,2736,2446,2086,2739,1162,2258,273,1846,3333,1538,3365,2516,3678,1399,1479,1640,2045,2469,2859,2741,2050,3656]),(65736,[3823,2300,1255,2022,2887,3120,3124,1996,2282,3795,3777,1676,2264,1325,2150,3547,3329,3272,1825,3556,2124,2768,1374,3008,1731,1406]),(77672,[3175,3478,3617,3903,1896,4659,2578,4152,3534,2601,3690,3508,3280,2993,1917,2669,4165,2901,2924,1659,1041,2641,2179,3088,1568,3856]),(68296,[3484,2748,1776,3255,3152,715,2417,2468,2668,3298,2196,4246,2009,1911,1843,735,2609,4590,3384,2596,3096,2806,2485,1734,1980,4095]),(70357,[3189,3899,3925,0,3517,3509,1616,3084,3267,3463,3243,2279,2402,2984,3996,2555,1774,3467,2237,3011,1524,1277,3451,1441,1975,3272]),(66628,[1687,2286,3755,2674,2810,1639,1929,1385,4013,1375,2410,3097,1428,2975,3135,3373,3260,1786,3979,3884,898,3180,1195,2439,3623,2413]),(72436,[2947,3628,3239,3331,1477,648,3842,3858,2322,5056,2756,1263,2297,3853,2897,3371,2266,988,3667,2265,3192,3561,3013,1999,2551,2149]),(69047,[3324,1965,3107,2758,2551,1867,1231,1637,3271,1570,2340,2215,1479,4024,2555,2877,2971,2492,4030,3119,1167,3065,2038,3780,4910,2704]),(67388,[3130,1679,1636,2854,2812,2069,1338,3482,2031,1798,1229,1875,4015,2323,3498,3341,3862,1632,1231,2825,3456,3009,2932,2701,2485,4145])]
private def n7_2 : LNR := [(71958,[2469,3456,3088,2615,3599,2564,3229,2582,3095,2927,3011,2969,2733,2217,2316,2417,2507,2398,2325,2498,2701,2387,2492,3472,2976,2915]),(73872,[3007,2775,1508,2845,2597,3720,1831,2532,3261,3440,2374,3688,3994,1931,4173,1917,2170,1822,4301,2658,3273,2905,3297,3451,2932,1470]),(79986,[2921,4151,1988,3467,2449,4106,3152,3836,3055,1597,3285,3036,3409,3002,2436,3599,4374,3438,3727,2402,1667,2824,2943,2796,2415,3911]),(69512,[1278,3463,2911,2482,2019,1969,3162,2901,1924,2564,3242,3282,3283,3098,3531,1952,4072,3855,1427,2410,3194,2853,2540,1575,3700,825]),(66807,[2487,1599,2356,2723,3156,2103,1633,3314,1844,3171,1367,3196,2950,2282,3591,3051,4236,1034,1129,2180,2475,2964,2709,2768,2250,4239]),(66823,[3406,1929,1450,2317,1766,3212,3132,1990,2027,4074,3047,1503,2418,1117,1880,2945,2995,3692,1743,4317,1917,2884,2611,3631,2621,2199]),(78799,[1768,3111,3083,3825,2424,4288,2530,1317,2338,4201,2842,2322,1884,3470,3128,3086,2671,2941,2595,3440,4612,3136,3417,2355,3644,4371]),(65629,[2165,2221,1547,3329,3313,613,2007,1702,3040,2955,2727,3620,3016,1849,1940,2000,2114,4377,3939,2728,2655,3069,1928,1306,1335,4134]),(67812,[3978,3345,4230,1493,1943,3072,1931,3628,2973,2063,2574,2122,1805,2506,4402,1578,1437,3375,2170,3148,2327,1352,2805,2300,1858,3397]),(70574,[2496,2377,3867,2911,2459,1718,1586,1388,3787,1652,1989,3093,1975,3736,2672,3649,3289,2335,3680,3924,875,2507,2592,3323,4675,2019]),(71612,[3059,3188,3170,3588,2101,1237,4397,4125,2759,4067,2268,712,2411,3420,3042,3432,2022,1587,3775,1680,2577,3191,2638,2157,2813,2196]),(69469,[4081,1209,1712,1712,2353,3320,3659,2951,2600,4069,3445,1906,2105,1529,1948,3708,3620,3549,2256,3785,2502,1917,1492,2939,3121,1981])]
private def n7_3 : LNR := [(71248,[2181,3352,3120,2411,3837,2642,3158,2286,2670,3138,2918,2829,2926,2349,2370,2792,2804,2483,2670,2248,2573,2427,2416,3205,2748,2695]),(67533,[4341,1897,1348,2052,2510,3408,2629,2507,1931,3849,3312,2219,2037,2023,1921,3845,2987,3532,1799,3538,2273,2187,1709,3081,2948,1650]),(74380,[3453,1417,3802,1828,2178,2650,3859,1912,3365,2030,2416,3374,2917,3626,2767,3401,2191,3380,2055,1708,2955,4604,3450,4124,2139,2779]),(67467,[1168,2696,2984,3097,2060,2544,2702,3192,2391,2454,3028,2311,3927,3682,2963,1536,3188,3950,1061,2248,2491,3020,2370,1926,3714,764]),(69707,[2827,1816,1824,3683,3572,1778,1969,3253,2348,2115,820,2412,3212,2629,3782,3906,4117,2306,1417,2093,3066,1872,3090,3322,2807,3671]),(69056,[2386,3113,2826,4068,2458,1192,3388,3633,3155,3867,2333,1789,1547,3296,3274,4083,1840,1785,3515,2227,2148,3611,2395,1786,1740,1601]),(74070,[1621,3073,2831,4194,2713,4871,2978,1010,2646,3322,2151,2660,506,3585,3327,2673,3104,3117,2325,3060,4603,2754,2606,1849,2916,3575]),(71013,[3290,2215,2393,3643,3203,820,2117,2381,2755,3405,2531,3434,2964,1736,1855,762,2977,4639,3974,2699,3315,3196,2650,1943,2249,3867]),(68715,[3634,2776,4146,697,3001,3348,2364,3401,3189,2860,2208,1881,2619,3018,4135,2125,1329,3667,2901,2704,2004,851,2995,1492,1934,3436]),(74438,[2411,3311,2843,3862,2111,4073,2709,1264,2512,2602,3699,2292,2286,2796,3160,3416,1537,2758,2298,2787,4960,2945,1872,2017,3401,4516]),(77427,[3381,4306,1990,3249,1670,3872,3320,3959,3480,2364,3786,3635,2726,3178,2067,2395,4286,2327,2736,1995,1333,2929,3098,2682,2466,4197])]
private def n7_4 : LNR := [(71618,[2602,3307,3348,2532,3837,2970,3206,2614,2565,3025,2553,2954,3050,2231,2178,2451,2567,2242,2593,2469,2705,2569,2382,2904,2962,2802]),(66892,[1972,1287,2551,2557,3168,2569,2406,3147,1418,1593,4946,2880,2299,2989,1940,2566,2379,1499,3404,2940,3215,1885,3934,2637,2086,2625]),(67224,[2263,1380,2985,2880,2988,2760,2500,3587,1378,1474,4367,2362,2507,3561,1976,2178,1900,1647,3417,3198,3528,1679,3236,3381,1715,2377]),(72707,[3611,2663,1013,2791,2328,3407,2866,2577,3953,2842,2690,3571,3776,2120,4276,1623,2439,1384,3813,2568,3574,2422,2881,2881,3099,1539]),(66402,[1417,2905,3102,2843,1643,2559,2422,2803,1784,2636,2970,3551,3763,3807,3060,1817,3348,3792,1425,1691,2860,2072,1860,1960,3366,946]),(63915,[2450,1349,1785,2732,2857,2231,1692,2929,2188,2600,1292,1082,3428,2552,3609,2584,3988,1320,1373,1390,2560,2509,2728,3338,2826,4523]),(69551,[3887,2289,1556,2256,2380,3061,3339,2190,2311,4029,3917,1690,2690,1816,2355,3514,3158,3513,1953,4163,2089,2305,1347,3736,2147,1860]),(77915,[2525,4023,2583,3383,1541,4394,2784,4172,2943,2007,2924,3328,3532,2530,1766,3502,4170,3159,3855,2677,1536,2944,2955,2891,1883,3908]),(70577,[3440,3720,4149,890,3030,3071,1609,3124,3711,2761,2462,1977,1909,2784,4067,2234,2230,3521,2284,3292,2329,1713,4024,1823,1570,2853]),(69836,[2861,3650,3288,171,3157,2814,2151,2623,3229,3065,2700,2027,2282,3209,4233,2611,2037,3380,2684,3064,1623,2110,4105,1481,2090,3191])]
private def n7_5 : LNR := [(72351,[2875,3811,2928,2401,3897,2799,2852,2526,2295,2857,2575,3061,2719,2590,2344,2683,2555,2365,2519,2857,2796,2968,2532,3119,2756,2671]),(75531,[3851,2316,1949,3665,2819,3652,1872,2686,4127,3290,2632,3766,3794,2058,3850,1944,2489,1850,4041,2426,3455,2658,3135,2943,3063,1200]),(66588,[2508,1455,2459,2751,2989,2508,2808,3361,1415,1410,4352,2902,1508,3137,1841,2312,2318,1541,2837,3300,3279,1790,4338,2839,2255,2375]),(77538,[3076,3774,2331,3174,2033,4405,3026,4157,3031,1731,3096,3466,2502,3170,1953,3426,4386,3105,3797,1974,1616,2856,2671,2658,2441,3683]),(75853,[3651,2175,3892,1773,1510,2102,3539,1374,2776,2121,3581,3711,3334,2950,3262,4361,2045,3240,2161,1661,3600,3718,3293,3916,2596,3511]),(67879,[1442,3461,3222,3172,2040,2348,2791,2741,2587,2523,3432,3064,3645,3440,2868,1780,3518,3679,741,2298,2589,2715,2325,1644,3088,726]),(67691,[2780,1709,1782,3370,3597,1961,1742,3480,2266,2063,1289,2153,3272,2288,3858,3493,4052,1799,924,2362,2760,2748,2760,2817,2413,3953]),(74484,[1661,2841,3231,4068,2397,4819,3187,1528,2763,2786,2279,2055,1739,2964,3217,2595,2338,2857,2590,3605,4443,3101,2376,1683,3312,4049]),(70209,[2176,3609,3357,3195,1334,1151,3381,4366,2668,4194,1872,1834,2060,3193,2717,3839,1901,1629,3757,2549,3444,3047,2051,2575,2103,2207])]
private def n7_6 : LNR := [(73828,[2575,3555,3098,2505,3638,2771,2904,2393,2505,2974,2432,2699,3308,2627,1988,2615,2901,2533,2748,3081,3086,2773,2895,3273,3162,2789]),(75712,[3418,2868,1147,2829,3072,3624,1672,2472,3581,3088,3011,3840,3606,2406,4713,2341,2190,2047,4040,2472,3150,2866,3493,3399,3160,1207]),(69098,[3809,1679,1952,2813,2241,3554,2861,2457,2120,3726,3100,1557,2615,1571,1940,3743,2844,4097,2105,4362,2048,2588,1962,3343,2538,1473]),(74567,[3194,4128,1792,3072,1973,4469,2941,3474,2032,1480,2564,3452,2802,3609,2068,2902,4075,3098,3876,1921,835,3389,3093,2997,1937,3394]),(73836,[3345,1665,3513,1355,1938,2399,3596,1772,3201,2287,2768,4137,2597,3108,2603,3746,2657,3106,2010,1746,3731,4505,3461,3579,2144,2867]),(70696,[822,3034,2863,2505,2279,2411,3112,3623,2346,2497,3529,3190,3221,3123,3548,1585,3689,4333,1359,2349,3125,2887,2233,1897,4032,1104]),(69421,[1803,3673,2864,3190,1613,1355,3539,3696,2666,4481,2182,1697,1824,2852,2541,4112,1998,1686,3733,1937,2728,2956,3142,2488,2452,2213]),(73849,[2434,2229,2700,4420,3595,4372,3380,1775,2352,3270,2722,2387,1577,3317,3179,3096,1853,2927,2440,2487,3730,2824,1949,1324,3593,3917])]
private def n7_7 : LNR := [(70565,[2427,3397,2909,2566,3918,2902,3121,2850,2656,2530,2231,2929,2754,2093,2363,2577,2367,2335,2588,3038,2570,3085,2466,2853,2422,2618]),(68799,[2785,1957,2015,2945,2875,1745,2215,2909,1619,2078,1375,1764,3816,2335,4272,3099,4780,1601,2065,2882,3081,2909,2701,2708,2211,4057]),(66009,[3649,1458,1087,1585,2099,3319,3362,3339,1983,3915,2994,2651,2030,1802,2243,3740,2565,3509,1765,4164,2105,2080,1328,2592,2673,1972]),(76272,[2890,3972,1651,2933,1983,3990,2809,4303,3554,1714,3307,2787,2257,3338,1813,2909,3871,3262,3491,1888,1311,3460,2892,3375,2682,3830]),(75035,[3171,1482,3954,2313,2530,2417,3921,1888,3328,1957,3609,2821,3531,2098,3166,4221,1746,3547,2563,1295,2954,4499,3118,3300,2581,3025]),(70141,[2653,2405,4259,3045,2406,1682,1700,1450,3832,2076,2576,3131,1921,3098,2589,3046,3651,1746,3444,4076,1044,2580,1642,3283,4333,2473]),(70016,[3141,2411,2326,3160,3155,721,1748,2251,2785,3801,2492,3980,2192,2119,1549,1125,3020,4455,3918,2416,3246,3011,2588,2064,2346,3996])]
private def n7_8 : LNR := [(72544,[3409,3589,3175,2588,3698,2734,2918,2562,2028,2622,2760,2737,3100,2587,2473,2843,2412,2394,2743,2558,2828,2915,2341,2738,3177,2615]),(70927,[3138,3050,1636,3250,1777,3522,1066,2543,3944,3291,2741,3442,4133,2139,3530,1787,1653,962,3156,2683,3141,3300,3031,3447,2814,1751]),(68367,[1892,1631,2315,2808,3224,2378,3732,3039,1419,1474,4777,2768,2421,2979,2095,1951,2109,1725,3196,3662,2823,1966,4352,2837,2159,2635]),(62775,[2217,1514,2818,3063,3155,3018,2335,2668,2003,1067,4279,1953,1881,2872,1165,1980,2261,1586,2795,2605,3259,1732,3963,2513,2007,2066]),(67273,[858,2985,2905,2022,1827,2408,2453,3340,2625,2163,3440,2746,4347,3519,2573,1918,3093,3963,1749,2237,3334,2798,1342,1840,3482,1306]),(71451,[3141,2863,4097,1223,3052,3133,1795,3439,3593,3475,3077,2181,3020,3224,4366,2177,1527,3023,2346,2831,1453,1324,3095,2144,1851,4001])]
private def n7_9 : LNR := [(73031,[3304,3131,2613,2553,3556,2453,2914,3085,2538,2280,2423,2528,2655,2721,2648,2840,2526,2428,2700,3206,3117,3691,2842,2279,3287,2713]),(70770,[4114,2789,1307,3684,2777,3265,2054,2352,4176,2859,3088,3789,3613,2296,3691,1997,1644,1349,2850,1722,3279,2035,2641,2965,2993,1441]),(68464,[2268,1422,3217,3246,3541,2830,2669,3301,2145,1398,4296,1813,2223,3066,1698,1956,2931,1519,3514,3497,3646,1818,3319,3633,1253,2245]),(74721,[2763,1202,3986,1942,2318,2885,4403,2476,4106,2029,2211,4027,3128,3033,2620,3319,1781,3370,1444,1918,3053,4048,3594,4332,2107,2626]),(71526,[2809,2456,2448,4136,2594,901,2498,2100,3070,3807,2396,3109,2817,1326,1790,709,2534,4664,3332,3709,2549,3244,3636,2763,2256,3873])]
private def n7_10 : LNR := [(72602,[3056,3412,2895,2304,3617,2705,2876,3052,2621,2799,2085,2943,2983,3046,1987,2603,2488,2322,2433,3338,2932,2898,2579,2834,3092,2702]),(73630,[3118,2833,797,3119,2740,3667,1988,2390,3934,3066,2777,3592,3728,2797,4184,2176,1739,1884,3786,2149,3044,2724,3290,3712,2987,1409]),(78183,[3348,3282,2872,3488,2015,4377,2922,4154,2830,2452,3121,3560,3188,3210,1656,3127,4483,2793,3560,1744,1209,2699,2900,2507,2610,4076]),(77415,[2223,2748,2680,4362,3207,4527,3158,1692,2665,2954,2306,2613,1470,3180,3216,3771,2572,3534,2473,3055,4597,1913,2916,1956,3657,3970])]
private def n7_11 : LNR := [(70796,[3084,3008,2865,2623,3495,3078,3042,2672,1870,2532,2074,3069,3062,2966,2250,2490,2303,2487,2807,2918,2717,3270,2150,2530,2904,2530]),(68198,[3132,1939,1657,1469,1875,3665,3122,2586,2446,4351,3164,1748,2417,1038,1734,3076,3196,3313,2076,4381,2016,3012,2274,3384,3107,2020]),(62785,[2262,3894,3076,3058,1292,1667,3024,3491,2289,3471,1479,1666,1180,2280,2279,3794,1877,1463,3561,1205,3150,2338,2212,2742,2126,1909])]
private def n7_12 : LNR := [(72139,[3007,3332,2713,2613,3467,2652,3138,2242,2145,2856,2033,2951,3328,3105,2184,2932,2574,2930,2847,2994,2860,2055,2755,2945,2854,2627]),(65479,[1330,3289,2259,2991,1969,2283,2239,2772,1895,1929,3447,2534,3532,3498,3140,1979,2869,4333,1343,1967,2727,2887,2172,1877,3520,698])]
private def n7_13 : LNR := [(71532,[2749,3197,3097,2379,3276,2854,3126,2194,2695,2720,2578,2163,3671,3036,1863,2407,2862,2444,2934,2698,3074,2486,2547,2984,2762,2736])]
private def cN7 : List (List (Nat × List Nat)) := [n7_0,n7_1,n7_2,n7_3,n7_4,n7_5,n7_6,n7_7,n7_8,n7_9,n7_10,n7_11,n7_12,n7_13]
private theorem okm_7 : s105Meta cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 26 cN7 = true := by decide
private theorem okc_7_0 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2724 192924576 cN7 0 2 = true := by decide
private theorem okc_7_1 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2724 192924576 cN7 2 3 = true := by decide
private theorem okc_7_2 : s105Hoist cSh7 cWKz cBKz cU7 4194304 2724 192924576 cN7 5 9 = true := by decide
private def leafMasks : List Nat := [236799,237023,237375,1097211,1097583,1162199,1097213,1097647]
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
  if 1415 <= ssq && ssq <= 99999 then
    let scb := gridSumCube G
    if 11403 <= scb && scb <= 999999 then
      if gridClassifyH2 G == 4 && gridNoTwoEmpty G && gridFullDiff G then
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
        runRange (fun f =>
          let G := gridSet (gridSet (gridSet (gridSet (gridSet (gridSet baseH4 a) b) c) d) e) f
          stepGridLeaf G
        ) (e + 1) (24 - e)
      ) (d + 1) (24 - d)
    ) (c + 1) (24 - c)
  ) cLo cLen ws).isSome
private def checkLeafAB (a bLo bLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun b =>
    runRange (fun c =>
      runRange (fun d =>
        runRange (fun e =>
          runRange (fun f =>
            let G := gridSet (gridSet (gridSet (gridSet (gridSet (gridSet baseH4 a) b) c) d) e) f
            stepGridLeaf G
          ) (e + 1) (24 - e)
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
            runRange (fun f =>
              let G := gridSet (gridSet (gridSet (gridSet (gridSet (gridSet baseH4 a) b) c) d) e) f
              stepGridLeaf G
            ) (e + 1) (24 - e)
          ) (d + 1) (24 - d)
        ) (c + 1) (24 - c)
      ) (b + 1) (24 - b)
    ) (a + 1) (24 - a)
  ) aLo aLen ws).isSome
private def lw_0 : List Nat := [4032,419233,105634,2563,207233,2564,317634,43043,4096,418498,116897,206498,404897]
private def lw_1 : List Nat := []
private def lw_2 : List Nat := [416834,104033,404832,63171,6434,18433,82595,82596,216097,305697,107298,17698,404896]
private def lw_3 : List Nat := [41443,80995,256293,43046,82598]
private def lw_4 : List Nat := [405541]
private def lw_5 : List Nat := []
private def lw_6 : List Nat := []
private def lw_7 : List Nat := [964,2567]
private def lw_8 : List Nat := []
private def lw_9 : List Nat := [117633,407234,16034,305632,62627,4833,62628,83139,4098,305696,116898,206497,319297]
private def lw_10 : List Nat := [61028,62631]
private def lw_11 : List Nat := []
private def lw_12 : List Nat := [61571,63174,61027,62630,326309]
private def lw_13 : List Nat := [339365]
private def lw_14 : List Nat := [416965,81799,1766,82342]
private def lw_15 : List Nat := [87141]
private def lw_16 : List Nat := [204834,218434,306433,316033,116832,22691,23076,23075,4097,305698,116896,17697,319298]
private def lw_17 : List Nat := []
private def lw_18 : List Nat := [963,2566,84773,21475,177061]
private def lw_19 : List Nat := [23078]
private def lw_20 : List Nat := []
private def lw_21 : List Nat := [21476,23079]
private def lw_22 : List Nat := []
private def lw_23 : List Nat := [80996]
private def lw_24 : List Nat := [82599]
private def lw_25 : List Nat := [1767,166373]
private def lw_26 : List Nat := [337893,21894,62374]
private def lw_27 : List Nat := [405633,17632,216833,3108,119234,3107,304034,42659,216098,418497,107297,17696,404898]
private def lw_28 : List Nat := [1507,97829,3110,21091,22694,167845]
private def lw_29 : List Nat := []
private def lw_30 : List Nat := [1508,3111]
private def lw_31 : List Nat := []
private def lw_32 : List Nat := [42246,41862,258661,245445]
private def lw_33 : List Nat := [22279]
private def lw_34 : List Nat := [41059,247077,81539,418597,83142]
private def lw_35 : List Nat := [42662]
private def lw_36 : List Nat := [179429,2311]
private def lw_37 : List Nat := [61830,22278,324677]
private def lw_38 : List Nat := [407909,2310,81798,61831]
private def lw_39 : List Nat := [96197]
private def lw_40 : List Nat := [4064,418465,107266,206465,319266,216065,305666,116866,17664,404865,4066,418466,107265,17665,404864,4065,305664,116865,17666,404866]
private def lw_41 : List Nat := [216066,305665,116864,206466,319265]
private theorem ok_leaf_0 : checkLeafABC 10 11 12 1 lw_0 = true := by decide
private theorem ok_leaf_1 : checkLeafABC 10 11 13 1 lw_1 = true := by decide
private theorem ok_leaf_2 : checkLeafABC 10 11 14 1 lw_2 = true := by decide
private theorem ok_leaf_3 : checkLeafABC 10 11 15 4 lw_3 = true := by decide
private theorem ok_leaf_4 : checkLeafABC 10 11 19 6 lw_4 = true := by decide
private theorem ok_leaf_5 : checkLeafABC 10 12 13 1 lw_5 = true := by decide
private theorem ok_leaf_6 : checkLeafABC 10 12 14 1 lw_6 = true := by decide
private theorem ok_leaf_7 : checkLeafABC 10 12 15 4 lw_7 = true := by decide
private theorem ok_leaf_8 : checkLeafABC 10 12 19 6 lw_8 = true := by decide
private theorem ok_leaf_9 : checkLeafABC 10 13 14 1 lw_9 = true := by decide
private theorem ok_leaf_10 : checkLeafABC 10 13 15 4 lw_10 = true := by decide
private theorem ok_leaf_11 : checkLeafABC 10 13 19 6 lw_11 = true := by decide
private theorem ok_leaf_12 : checkLeafABC 10 14 15 4 lw_12 = true := by decide
private theorem ok_leaf_13 : checkLeafABC 10 14 19 6 lw_13 = true := by decide
private theorem ok_leaf_14 : checkLeafAB 10 15 2 lw_14 = true := by decide
private theorem ok_leaf_15 : checkLeafAB 10 17 8 lw_15 = true := by decide
private theorem ok_leaf_16 : checkLeafABC 11 12 13 1 lw_16 = true := by decide
private theorem ok_leaf_17 : checkLeafABC 11 12 14 1 lw_17 = true := by decide
private theorem ok_leaf_18 : checkLeafABC 11 12 15 4 lw_18 = true := by decide
private theorem ok_leaf_19 : checkLeafABC 11 12 19 6 lw_19 = true := by decide
private theorem ok_leaf_20 : checkLeafABC 11 13 14 1 lw_20 = true := by decide
private theorem ok_leaf_21 : checkLeafABC 11 13 15 4 lw_21 = true := by decide
private theorem ok_leaf_22 : checkLeafABC 11 13 19 6 lw_22 = true := by decide
private theorem ok_leaf_23 : checkLeafABC 11 14 15 4 lw_23 = true := by decide
private theorem ok_leaf_24 : checkLeafABC 11 14 19 6 lw_24 = true := by decide
private theorem ok_leaf_25 : checkLeafAB 11 15 2 lw_25 = true := by decide
private theorem ok_leaf_26 : checkLeafAB 11 17 8 lw_26 = true := by decide
private theorem ok_leaf_27 : checkLeafABC 12 13 14 1 lw_27 = true := by decide
private theorem ok_leaf_28 : checkLeafABC 12 13 15 4 lw_28 = true := by decide
private theorem ok_leaf_29 : checkLeafABC 12 13 19 6 lw_29 = true := by decide
private theorem ok_leaf_30 : checkLeafABC 12 14 15 4 lw_30 = true := by decide
private theorem ok_leaf_31 : checkLeafABC 12 14 19 6 lw_31 = true := by decide
private theorem ok_leaf_32 : checkLeafAB 12 15 2 lw_32 = true := by decide
private theorem ok_leaf_33 : checkLeafAB 12 17 8 lw_33 = true := by decide
private theorem ok_leaf_34 : checkLeafABC 13 14 15 4 lw_34 = true := by decide
private theorem ok_leaf_35 : checkLeafABC 13 14 19 6 lw_35 = true := by decide
private theorem ok_leaf_36 : checkLeafAB 13 15 2 lw_36 = true := by decide
private theorem ok_leaf_37 : checkLeafAB 13 17 8 lw_37 = true := by decide
private theorem ok_leaf_38 : checkLeafAB 14 15 2 lw_38 = true := by decide
private theorem ok_leaf_39 : checkLeafAB 14 17 8 lw_39 = true := by decide
private theorem ok_leaf_40 : checkLeafA 15 2 lw_40 = true := by decide
private theorem ok_leaf_41 : checkLeafA 17 8 lw_41 = true := by decide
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
    refine sos105_sound_slices3 cP0 cZ12 cZ12 cSh0 cWKz cBKz cU0 768 945 26 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP1 cZ12 cZ12 cSh1 cWKz cBKz cU1 2048 2544 26 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 3072 3864 32 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 1536 2094 26 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cZ12 cZ12 cSh4 cWKz cBKz cU4 4096 5574 26 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP5 cZ12 cZ12 cSh5 cWKz cBKz cU5 2048 2476 32 cN5 okm_5 okc_5_0 okc_5_1 okc_5_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP6 cZ12 cZ12 cSh6 cWKz cBKz cU6 16384 19960 26 cN6 okm_6 okc_6_0 okc_6_1 okc_6_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP7 cZ12 cZ12 cSh7 cWKz cBKz cU7 2048 2724 26 cN7 okm_7 okc_7_0 okc_7_1 okc_7_2 ψ hψ hsupp ?_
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
private lemma gridHasPar4_false_of_forall (S : Finset F2)
    (h : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 5).card = 1 →
      (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card = 0) :
    gridHasPar4 (gridOfSet S) = false := by
  cases h1 : gridHasPar4 (gridOfSet S) with
  | false => rfl
  | true =>
    rcases (gridHasPar4_iff S).mp h1 with ⟨d, hd, h5, h4⟩
    have := h d (by simpa [dirListF2] using hd) h5; omega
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4 →
      1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 →
      11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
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
  have hφ_cls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4 := by
    rw [hφ_supp, gridClassifyH2_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 := by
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
    (hcls : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 99999)
    (hclo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hc1 : (1415 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 99999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hc2 : (11403 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 999999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hclo, hchi⟩
  have hc3 : ((gridClassifyH2 (gridOfSet S) == 4) && gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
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
private lemma sum_lineCount_dir (S : Finset F2) (d : ZMod 5 × ZMod 5) :
    ∑ r : ZMod 5, lineCount S d.1 d.2 r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  . congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨d.1 * x 0 + d.2 * x 1, hx, rfl⟩⟩
  . intro r1 _ r2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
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
private lemma exists_two_missing_of_lineCount3 (S : Finset F2) (i : ZMod 5) (hi3 : lineCount S 1 0 i = 3) :
    ∃ y1 y2 : ZMod 5, y1 ≠ y2 /\ ∀ y : ZMod 5, pair i y ∈ S ↔ y ≠ y1 /\ y ≠ y2 := by
  let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S
  have hY3 : Y.card = 3 := by
    rw [lineCount_row] at hi3; unfold rowPop rowOfSet at hi3
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]; exact hi3
  have hcomp : (Finset.univ \ Y).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY3]
    have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
    omega
  rcases Finset.card_eq_two.mp hcomp with ⟨y1, y2, hy12, hm⟩
  refine ⟨y1, y2, hy12, fun y => ?_⟩
  have hy_in : y ∈ Finset.univ \ Y ↔ y = y1 \/ y = y2 := by rw [hm, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
  constructor
  . intro h; constructor
    . intro h1; exact (hy_in.mpr (Or.inl h1)) h
    . intro h2; exact (hy_in.mpr (Or.inr h2)) h
  . rintro ⟨h1, h2⟩; by_contra hnot; rcases hy_in.mp hnot with e | e; exact h1 e; exact h2 e
private def setBaseH4 : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 \/ (x 0 = 1 /\ x 1 ≠ 3 /\ x 1 ≠ 4)
private lemma gridOfSet_setBaseH4 : gridOfSet setBaseH4 = baseH4 := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseH4 ↔ a = 0 \/ (a = 1 /\ b ≠ 3 /\ b ≠ 4) := fun a b => by
    simp [setBaseH4, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet baseH4 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseH4 : setBaseH4.card = 8 := by decide
private lemma disp_H4 (φ : F2 -> ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hDf : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4)
    (hssq_lo : 1415 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hssq_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 99999)
    (hscb_lo : 11403 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hscb_hi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseH4)) :
    (49 / 625 : ℝ) <= purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  have hBsub : ∀ x ∈ setBaseH4, x 0 = 0 \/ x 0 = 1 := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with h0 | ⟨h1, _⟩; exact Or.inl h0; exact Or.inr h1
  rcases gridOfSet_eq_base_plus_rest Sf setBaseH4 hBsub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseH4, h14f] at hlen
  have hlen6 : rest.length = 6 := by omega
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen6
  . omega
  . omega
  . omega
  . omega
  . omega
  . omega
  . simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    have ha := hbd a (by simp); have hb := hbd b (by simp); have hc := hbd c (by simp)
    have hd' := hbd d (by simp); have he := hbd e (by simp); have hf := hbd f (by simp)
    simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseH4] at hgrid
    have hrunABC : ∀ aa bb cLo cLen ws, checkLeafABC aa bb cLo cLen ws = true -> a = aa -> b = bb -> cLo <= c -> c < cLo + cLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bb cLo cLen ws hchk hae hbe hc1 hc2; subst hae hbe
      unfold checkLeafABC at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ cLo cLen ws ws' hsome c hc1 hc2 with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rcases runRange_elim _ (e + 1) (24 - e) we1 we2 he_ok f (by omega) (by omega) with ⟨wf1, wf2, hf_ok⟩
      dsimp only at hf_ok; rw [← hgrid] at hf_ok; exact ⟨wf1, wf2, hf_ok⟩
    have hrunAB : ∀ aa bLo bLen ws, checkLeafAB aa bLo bLen ws = true -> a = aa -> bLo <= b -> b < bLo + bLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aa bLo bLen ws hchk hae hb1 hb2; subst hae
      unfold checkLeafAB at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ bLo bLen ws ws' hsome b hb1 hb2 with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rcases runRange_elim _ (e + 1) (24 - e) we1 we2 he_ok f (by omega) (by omega) with ⟨wf1, wf2, hf_ok⟩
      dsimp only at hf_ok; rw [← hgrid] at hf_ok; exact ⟨wf1, wf2, hf_ok⟩
    have hrunA : ∀ aLo aLen ws, checkLeafA aLo aLen ws = true -> aLo <= a -> a < aLo + aLen →
        ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      intro aLo aLen ws hchk ha1 ha2
      unfold checkLeafA at hchk; rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
      rcases runRange_elim _ (a + 1) (24 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rcases runRange_elim _ (e + 1) (24 - e) we1 we2 he_ok f (by omega) (by omega) with ⟨wf1, wf2, hf_ok⟩
      dsimp only at hf_ok; rw [← hgrid] at hf_ok; exact ⟨wf1, wf2, hf_ok⟩
    have hex : ∃ w1 w2, stepGridLeaf (gridOfSet Sf) w1 = some w2 := by
      if ha_10 : a = 10 then
        if hb_11 : b = 11 then
          if hc_0 : c < 13 then
            exact hrunABC 10 11 12 1 lw_0 ok_leaf_0 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_1 : c < 14 then
            exact hrunABC 10 11 13 1 lw_1 ok_leaf_1 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_2 : c < 15 then
            exact hrunABC 10 11 14 1 lw_2 ok_leaf_2 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_3 : c < 19 then
            exact hrunABC 10 11 15 4 lw_3 ok_leaf_3 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 11 19 6 lw_4 ok_leaf_4 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_12 : b = 12 then
          if hc_5 : c < 14 then
            exact hrunABC 10 12 13 1 lw_5 ok_leaf_5 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_6 : c < 15 then
            exact hrunABC 10 12 14 1 lw_6 ok_leaf_6 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_7 : c < 19 then
            exact hrunABC 10 12 15 4 lw_7 ok_leaf_7 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 12 19 6 lw_8 ok_leaf_8 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_13 : b = 13 then
          if hc_9 : c < 15 then
            exact hrunABC 10 13 14 1 lw_9 ok_leaf_9 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_10 : c < 19 then
            exact hrunABC 10 13 15 4 lw_10 ok_leaf_10 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 13 19 6 lw_11 ok_leaf_11 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b = 14 then
          if hc_12 : c < 19 then
            exact hrunABC 10 14 15 4 lw_12 ok_leaf_12 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 10 14 19 6 lw_13 ok_leaf_13 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b < 17 then
          exact hrunAB 10 15 2 lw_14 ok_leaf_14 (by omega) (by omega) (by omega)
        else
        exact hrunAB 10 17 8 lw_15 ok_leaf_15 (by omega) (by omega) (by omega)
      else
      if ha_11 : a = 11 then
        if hb_12 : b = 12 then
          if hc_16 : c < 14 then
            exact hrunABC 11 12 13 1 lw_16 ok_leaf_16 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_17 : c < 15 then
            exact hrunABC 11 12 14 1 lw_17 ok_leaf_17 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_18 : c < 19 then
            exact hrunABC 11 12 15 4 lw_18 ok_leaf_18 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 12 19 6 lw_19 ok_leaf_19 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_13 : b = 13 then
          if hc_20 : c < 15 then
            exact hrunABC 11 13 14 1 lw_20 ok_leaf_20 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_21 : c < 19 then
            exact hrunABC 11 13 15 4 lw_21 ok_leaf_21 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 13 19 6 lw_22 ok_leaf_22 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b = 14 then
          if hc_23 : c < 19 then
            exact hrunABC 11 14 15 4 lw_23 ok_leaf_23 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 11 14 19 6 lw_24 ok_leaf_24 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_25 : b < 17 then
          exact hrunAB 11 15 2 lw_25 ok_leaf_25 (by omega) (by omega) (by omega)
        else
        exact hrunAB 11 17 8 lw_26 ok_leaf_26 (by omega) (by omega) (by omega)
      else
      if ha_12 : a = 12 then
        if hb_13 : b = 13 then
          if hc_27 : c < 15 then
            exact hrunABC 12 13 14 1 lw_27 ok_leaf_27 (by omega) (by omega) (by omega) (by omega)
          else
          if hc_28 : c < 19 then
            exact hrunABC 12 13 15 4 lw_28 ok_leaf_28 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 12 13 19 6 lw_29 ok_leaf_29 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_14 : b = 14 then
          if hc_30 : c < 19 then
            exact hrunABC 12 14 15 4 lw_30 ok_leaf_30 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 12 14 19 6 lw_31 ok_leaf_31 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_32 : b < 17 then
          exact hrunAB 12 15 2 lw_32 ok_leaf_32 (by omega) (by omega) (by omega)
        else
        exact hrunAB 12 17 8 lw_33 ok_leaf_33 (by omega) (by omega) (by omega)
      else
      if ha_13 : a = 13 then
        if hb_14 : b = 14 then
          if hc_34 : c < 19 then
            exact hrunABC 13 14 15 4 lw_34 ok_leaf_34 (by omega) (by omega) (by omega) (by omega)
          else
          exact hrunABC 13 14 19 6 lw_35 ok_leaf_35 (by omega) (by omega) (by omega) (by omega)
        else
        if hb_36 : b < 17 then
          exact hrunAB 13 15 2 lw_36 ok_leaf_36 (by omega) (by omega) (by omega)
        else
        exact hrunAB 13 17 8 lw_37 ok_leaf_37 (by omega) (by omega) (by omega)
      else
      if ha_14 : a = 14 then
        if hb_38 : b < 17 then
          exact hrunAB 14 15 2 lw_38 ok_leaf_38 (by omega) (by omega) (by omega)
        else
        exact hrunAB 14 17 8 lw_39 ok_leaf_39 (by omega) (by omega) (by omega)
      else
      if ha_40 : a < 17 then
        exact hrunA 15 2 lw_40 ok_leaf_40 (by omega) (by omega)
      else
      exact hrunA 17 8 lw_41 ok_leaf_41 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGridLeaf φ hφ h14f hDf hN2f hclsf hssq_lo hssq_hi hscb_lo hscb_hi w1 w2 hst
  . omega
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hnoint5 hline5 hle3 hSsqLo hScbLo
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases hline5 with ⟨a, b, r0, hab, hc0_raw⟩
  have hcls : gridClassifyH2 (gridOfSet S0) = 4 := by
    have hno2f : gridAny2Fives (gridOfSet S0) = false := by
      have hle1 : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card <= 1 := by
        intro d hd; by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨ra, hra⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hra]; omega :
            0 < ((Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).erase ra).card) with ⟨rb, hrb⟩
        rcases Finset.mem_erase.mp hrb with ⟨hrba, hrb'⟩
        have hle := hle3 d.1 d.2 ra rb (dirListF2_ne_zero d hd) hrba
          (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
        have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rb).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
        omega
      exact gridAny2Fives_false_of_le1 S0 hle1
    rcases normalize_dir a b hab with ⟨sc, hsc, hd0⟩
    have hlc0 : lineCount S0 (sc * a) (sc * b) (sc * r0) = 5 := by
      rw [lineCount_scale S0 sc a b r0 hsc]; simpa only [S0, lineCount_filter_eq] using hc0_raw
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
            have hle := hle3 (sc * a) (sc * b) ra rb (dirListF2_ne_zero _ hd0) hrba
              (by simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hra).2)
            have hb5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = rb).card = 5 := by
              simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrb').2
            omega
          have hge1 : 1 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S0 (sc * a) (sc * b) r = 5).card :=
            Finset.card_pos.mpr ⟨sc * r0, by simp [hlc0]⟩
          omega
      rw [heq_sing, Finset.card_singleton]
    have hpar4_false : gridHasPar4 (gridOfSet S0) = false := by
      refine gridHasPar4_false_of_forall S0 fun d hd hc5 => ?_
      have hdeq : d = (sc * a, sc * b) := by
        by_contra hne
        have hdet_ne : (sc * a) * d.2 - (sc * b) * d.1 ≠ 0 := dirListF2_det_ne_zero _ hd0 d hd (Ne.symm hne)
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 5).card) with ⟨rd, hrd⟩
        have hle4 := hnoint5 (sc * a) (sc * b) (sc * r0) d.1 d.2 rd hdet_ne
          (by simpa only [S0, lineCount_filter_eq] using hlc0)
        have hd5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ d.1 * x 0 + d.2 * x 1 = rd).card = 5 := by
          simpa only [S0, lineCount_filter_eq] using (Finset.mem_filter.mp hrd).2
        omega
      subst hdeq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr4
      dsimp only at hr4
      by_cases hreq : r = sc * r0
      . subst hreq; omega
      . have hle := hle3 (sc * a) (sc * b) (sc * r0) r (dirListF2_ne_zero _ hd0) hreq
          (by simpa only [S0, lineCount_filter_eq] using hlc0)
        have h4 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 /\ (sc * a) * x 0 + (sc * b) * x 1 = r).card = 4 := by
          simpa only [S0, lineCount_filter_eq] using hr4
        omega
    unfold gridClassifyH2; rw [hno2f, huniq_n5, hpar4_false]; decide
  have hssq_lo : 1415 <= gridSumSq (gridOfSet S0) := by rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 99999 := gridSumSq_le_99999 (gridOfSet S0)
  have hscb_lo : 11403 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 999999 := gridSumCube_le_999999 (gridOfSet S0)
  rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
  have h1ne : (1 : ZMod 5) ≠ 0 := by decide
  have hdet1 : (1 * a) * ld - (1 * b) * lc ≠ 0 := by simpa using hdet0
  refine purity_of_affImage_14_h2 ψ hψ (1 * a) (1 * b) lc ld (-(1) * r0) 0 hdet1 h14 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (1 * (r - r0)) = lineCount S0 a b r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 a b lc ld r0 1 h1ne hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 5 := by
    have := hrow_map r0; rw [sub_self, mul_zero] at this; rw [this]
    simpa only [S0, lineCount_filter_eq] using hc0_raw
  have h1_other_le3 : ∀ r : ZMod 5, r ≠ 0 -> lineCount S1 1 0 r <= 3 := by
    intro r hr0
    have hmap := hrow_map (r + r0)
    rw [add_sub_cancel_right, one_mul] at hmap
    rw [hmap]
    have hne : r + r0 ≠ r0 := by intro h; apply hr0; linear_combination h
    simpa only [S0, lineCount_filter_eq] using hle3 a b r0 (r + r0) hab hne hc0_raw
  have hex_r3 : ∃ r1 : ZMod 5, r1 ≠ 0 /\ lineCount S1 1 0 r1 = 3 := by
    have hsum := sum_lineCount_dir S1 (1, 0)
    dsimp only at hsum
    rw [sum_zmod5_eq, h14_1, h1_c0] at hsum
    have h1 := h1_other_le3 1 (by decide); have h2 := h1_other_le3 2 (by decide)
    have h3 := h1_other_le3 3 (by decide); have h4 := h1_other_le3 4 (by decide)
    by_cases c1 : lineCount S1 1 0 1 = 3
    . exact ⟨1, by decide, c1⟩
    by_cases c2 : lineCount S1 1 0 2 = 3
    . exact ⟨2, by decide, c2⟩
    by_cases c3 : lineCount S1 1 0 3 = 3
    . exact ⟨3, by decide, c3⟩
    by_cases c4 : lineCount S1 1 0 4 = 3
    . exact ⟨4, by decide, c4⟩
    omega
  rcases hex_r3 with ⟨r1, hr10, h1_cr1⟩
  have hr1_inv : r1⁻¹ ≠ 0 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero hr10
  have hdet2 : r1⁻¹ * 1 - (0 : ZMod 5) * 0 ≠ 0 := by simpa using hr1_inv
  refine purity_of_affImage_14_h2 ψ1 hψ1 r1⁻¹ 0 0 1 0 0 hdet2 h14_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 ?_
  intro ψ2 hψ2 hS2_eq h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hrow_map2 : ∀ r : ZMod 5, lineCount S2 1 0 (r1⁻¹ * (r - 0)) = lineCount S1 1 0 r := fun r => by
    dsimp only [S2]; rw [hS2_eq]
    have hdet2' : (r1⁻¹ * 1) * 1 - (r1⁻¹ * 0) * 0 ≠ 0 := by simpa using hr1_inv
    have := lineCount_affImage_mapRow S1 1 0 0 1 0 r1⁻¹ hr1_inv hdet2' r
    simpa only [mul_one, mul_zero, neg_zero] using this
  have h2_c0 : lineCount S2 1 0 0 = 5 := by
    have := hrow_map2 0; simp only [sub_self, mul_zero] at this; exact this.trans h1_c0
  have h2_c1 : lineCount S2 1 0 1 = 3 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map2 r1; rw [sub_zero, inv_mul_cancel₀ hr10] at this; exact this.trans h1_cr1
  have hrow0_all2 : ∀ y : ZMod 5, pair 0 y ∈ S2 := row_all_of_lineCount5 S2 0 h2_c0
  rcases exists_two_missing_of_lineCount3 S2 1 h2_c1 with ⟨y1, y2, hy12, hmiss⟩
  let t := (y2 - y1)⁻¹
  have ht : t ≠ 0 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hy12.symm)
  have hdet3 : (1 : ZMod 5) * t - 0 * 0 ≠ 0 := by simpa using ht
  refine purity_of_affImage_14_h2 ψ2 hψ2 1 0 0 t 0 (3 - t * y1) hdet3 h14_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 ?_
  intro ψ3 hψ3 hS3_eq h14_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3
  let S3 := Finset.univ.filter fun x : F2 => ψ3 x ≠ 0
  have hmatch3 : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) -> (x ∈ S3 ↔ x ∈ setBaseH4) := by
    intro x hx01; dsimp only [S3]; rw [hS3_eq]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have haff : x ∈ affImage 1 0 0 t 0 (3 - t * y1) S2 ↔ pair (x 0) (t⁻¹ * (x 1 - (3 - t * y1))) ∈ S2 := by
      simp only [affImage, Finset.mem_image]
      constructor
      . rintro ⟨y, hy, heq⟩
        have h0 : y 0 = x 0 := by have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
        have h1 : t * y 1 = x 1 - (3 - t * y1) := by have := congrFun heq 1; change 0 * y 0 + t * y 1 + (3 - t * y1) = x 1 at this; linear_combination this
        have hy1 : y 1 = t⁻¹ * (x 1 - (3 - t * y1)) := by rw [← h1, inv_mul_cancel_left₀ ht]
        rwa [← hy1, ← h0, pair_eta]
      . intro hm; refine ⟨pair (x 0) (t⁻¹ * (x 1 - (3 - t * y1))), hm, ?_⟩
        funext i; fin_cases i
        . change 1 * x 0 + 0 * _ + 0 = x 0; ring
        . change 0 * x 0 + t * (t⁻¹ * (x 1 - (3 - t * y1))) + (3 - t * y1) = x 1
          rw [mul_inv_cancel_left₀ ht]; ring
    rw [haff]; simp only [setBaseH4, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx01 with h0 | h1
    . rw [h0]; simp [hrow0_all2]
    . rw [h1, hmiss]
      have h10 : (1 : ZMod 5) ≠ 0 := one_ne_zero
      have ht_y2 : t * (y2 - y1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hy12.symm)
      have heq3 : t⁻¹ * (x 1 - (3 - t * y1)) = y1 ↔ x 1 = 3 := by
        constructor
        . intro h; have := congrArg (t * ·) h; rw [mul_inv_cancel_left₀ ht] at this; linear_combination this
        . intro h; rw [h]; have : (3 : ZMod 5) - (3 - t * y1) = t * y1 := by ring
          rw [this, inv_mul_cancel_left₀ ht]
      have heq4 : t⁻¹ * (x 1 - (3 - t * y1)) = y2 ↔ x 1 = 4 := by
        constructor
        . intro h; have := congrArg (t * ·) h; rw [mul_inv_cancel_left₀ ht] at this
          linear_combination this + ht_y2
        . intro h; rw [h]; have : (4 : ZMod 5) - (3 - t * y1) = t * y2 := by linear_combination -ht_y2
          rw [this, inv_mul_cancel_left₀ ht]
      simp only [ne_eq, heq3, heq4]
      exact ⟨fun h => Or.inr ⟨trivial, h⟩, fun h => h.elim (fun h' => absurd h' h10) (fun h' => h'.2)⟩
  exact disp_H4 ψ3 hψ3 h14_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3 hmatch3
end Support14H2B4S4T2Proof
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 :=
  Support14H2B4S4T2Proof.solution_aux
