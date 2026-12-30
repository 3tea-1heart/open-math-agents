import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
namespace Support14H1L4S2T2Proof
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
private lemma Bval_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Bval (fun x => g (affMap a b c d tx ty x)) = Bval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖g (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖g y‖ ^ 2) ^ 2) fun _ => rfl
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
private lemma extraG_nonneg (g : F2 -> ℂ) : 0 <= extraG g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)
private lemma extraG_of_affImage_subset (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E T : Finset F2) (hsub : affImage a b c d tx ty E ⊆ T) (mu : ℝ)
    (hT : ∀ g' : F2 -> ℂ, (∀ x : F2, x ∉ T -> g' x = 0) →
      extraG g' + (1 / 4 : ℝ) * Bval g' >= mu * Aval g' ^ 2)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ E -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= mu * Aval g ^ 2 := by
  let e := affEquiv a b c d tx ty hdet
  let g' : F2 -> ℂ := fun y => g (e.symm y)
  have hg_eq : g = fun x => g' (affMap a b c d tx ty x) := by
    funext x; dsimp only [g']; change g x = g (e.symm (e x)); rw [e.symm_apply_apply]
  have hg'_supp : ∀ y : F2, y ∉ T -> g' y = 0 := by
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
    . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
      rw [ih (init + a.2), ih a.2]; ring
    . have hb : (a.1 == k) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih init
private lemma evalSp_cons (a : Nat × Int) (xs : List (Nat × Int)) (k : Nat) :
    evalSp (a :: xs) k = (if a.1 = k then a.2 else 0) + evalSp xs k := by
  unfold evalSp; simp only [List.foldl_cons]
  by_cases h : a.1 = k
  . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
    exact evalSp_foldl_shift xs k a.2
  . have hb : (a.1 == k) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h, zero_add]
private lemma maxKeySp_spec (xs : List (Nat × Int)) :
    ∀ p ∈ xs, p.1 < xs.foldl (fun acc q => max acc (q.1 + 1)) 0 := by
  have hgen : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have h1 := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) h1.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h1.1)
      . exact h1.2 p hm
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
    (F : Nat -> Nat -> Nat -> Nat -> M) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      F i j k l) =
    ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
      if p.1 = p.2 then
        if q.1 = q.2 then F p.1 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
      else
        if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by

  have h2 : ∀ (G : Nat -> Nat -> M),
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        ∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1 := by
    intro G
    have hsplit : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        G a b = (if a = b then G a a else 0) + (if a < b then G a b else 0) +
          (if b < a then G a b else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      . simp
      . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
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
          if a <= b then (if a = b then G a a else G a b + G b a) else 0 := by
      have hset : (pairsList m).toFinset =
          (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
        ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega
      rw [hset, Finset.sum_filter, Finset.sum_product]
    rw [hL, hR]
    have hsplitR : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
          (if a = b then G a a else 0) + (if a < b then G a b + G b a else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [le_of_lt hlt, ne_of_lt hlt, hlt]
      . simp
      . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hR2 : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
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
        . simp only [hp, ↓reduceIte]
          exact h2 (fun j k => F p.2 j k p.2)
        . simp only [hp, ↓reduceIte]
          rw [h2 (fun j k => F p.1 j k p.2), h2 (fun j k => F p.2 j k p.1),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by
            split_ifs <;> abel
private lemma diag_dom_herm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (R : ι -> ι -> ℝ) (hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p)
    (hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| <= R p p)
    (u : ι -> ℂ) :
    0 <= (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re := by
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
    . subst hpq
      have h1 : (u p * star (u p)).re = ‖u p‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [if_pos rfl, h1]
    . simp only [hpq, ↓reduceIte]
      have h1 : |(u p * star (u q)).re| <= ‖u p‖ * ‖u q‖ := by
        calc |(u p * star (u q)).re| <= ‖u p * star (u q)‖ := Complex.abs_re_le_norm _
          _ = ‖u p‖ * ‖u q‖ := by rw [norm_mul, norm_star]
      have h2 : ‖u p‖ * ‖u q‖ <= (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖u p‖ - ‖u q‖)]
      have h3 : |R p q * (u p * star (u q)).re| <= |R p q| * ((‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2) := by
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
  have hnn : 0 <= ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 :=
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
    . rw [h1]
    . have h2 : subF2Nat (getDNat pts k) (getDNat pts l) ≠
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
    . subst h0
      by_cases h1 : p1 = q1
      . subst h1; rfl
      . have h1' : q1 ≠ p1 := Ne.symm h1; simp [h1, h1']
    . have h0' : q0 ≠ p0 := Ne.symm h0; simp [h0, h0']
  rw [hdiag]
  congr 1
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  . subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; rw [hhit]
  . subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p0, hhit p0 q1 q0 p0]; ring
  . subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte]
    rw [hhit p0 q0 q0 p1, hhit p1 q0 q0 p0]; ring
  . simp only [beq_iff_eq, hp, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p1, hhit p0 q1 q0 p1, hhit p1 q0 q1 p0, hhit p1 q1 q0 p0]; ring
private lemma phi_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (hvalid : ptsValid pts = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (pairsList pts.length).toFinset, ∑ q ∈ (pairsList pts.length).toFinset,
        ((cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) *
          (g (f2OfNat (getDNat pts p.1)) * g (f2OfNat (getDNat pts p.2))) *
          star (g (f2OfNat (getDNat pts q.1)) * g (f2OfNat (getDNat pts q.2))) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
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
        . rw [Finset.sum_eq_single (x + h)]
          . rw [if_pos (by abel)]
          . intro y _ hy; have hne : y - x ≠ h := fun heq => hy (by rw [← heq]; abel); rw [if_neg hne]
          . intro hn; exact absurd hxh hn
        . rw [hsupp _ hxh, zero_mul]; symm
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
      . rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        dsimp only [u]; rw [star_mul, star_mul, star_star]; ring
      . rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 hc.2), star_zero, mul_zero]
      . rw [if_neg h1, if_pos h2, if_neg (fun hc => h1 hc.1), zero_mul]
      . rw [if_neg h1, if_neg h2, if_neg (fun hc => h1 hc.1), zero_mul]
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
      . intro h; rw [h, hnat0]
      . intro h; apply natOfF2_inj; rw [h, hnat0]
    have heq12 : d1F = d2F ↔ subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l) := by
      rw [← hd1, ← hd2]; exact ⟨congrArg natOfF2, fun h => natOfF2_inj h⟩
    by_cases hnz : d1F = 0
    . have hnz' := h0eq.mp hnz
      rw [if_neg (fun hc => hc.1 hnz')]
      refine Finset.sum_eq_zero fun h hh => ?_
      have hne0 := (Finset.mem_erase.mp hh).1
      rw [if_neg (fun ⟨hc, _⟩ => hne0 (hc.symm.trans hnz))]
    . have hnz' : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 := fun hc => hnz (h0eq.mpr hc)
      rw [Finset.sum_eq_single d1F]
      . by_cases he : d1F = d2F
        . have he' := heq12.mp he
          rw [if_pos ⟨rfl, he.symm⟩, if_pos ⟨hnz', he'⟩]
        . have he' : subF2Nat (getDNat pts i) (getDNat pts j) ≠
              subF2Nat (getDNat pts k) (getDNat pts l) := fun hc => he (heq12.mpr hc)
          rw [if_neg (fun hc => he hc.2.symm), if_neg (fun hc => he' hc.2)]
      . intro h _ hne; rw [if_neg (fun hc => hne hc.1.symm)]
      . intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩) hnot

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
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hc
        rw [if_pos hc, if_pos hb]; dsimp only [L]; push_cast; ring
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = false := by
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
          tauto
        rw [if_neg hc, if_neg (by rw [hb]; decide)]; simp
    rw [hmul4, sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    . subst hp; subst hq; rw [if_pos rfl, if_pos rfl, if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _)]; ring
    . subst hp
      rw [if_pos rfl, if_neg hq, if_pos (beq_self_eq_true _), if_neg (by simp [hq])]
      push_cast; rw [hu_comm q1 q0]; ring
    . subst hq
      rw [if_neg hp, if_pos rfl, if_neg (by simp [hp]), if_pos (beq_self_eq_true _)]
      push_cast; rw [hu_comm p1 p0]; ring
    . rw [if_neg hp, if_neg hq, if_neg (by simp [hp]), if_neg (by simp [hq])]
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
      . simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_assoc]
        congr 1; dsimp only [u]
        rw [Complex.ofReal_mul, hnorm, hnorm, star_mul]; ring
      . intro q _ hqp
        have hne : (p.1 == q.1 && p.2 == q.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra h; push Not at h; exact hqp (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      . intro hnot; exact absurd hp hnot
    rw [hdiag_sum]
    have hA : Aval g = ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 := by
      have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hB : Bval g = ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := by
      have hsub : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hset : Pset = (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
      ext p; simp only [Pset, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product]
    have hreal : (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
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
          . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
          . simp; ring
          . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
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
          if i <= j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0) =
          (∑ i ∈ Finset.range m, ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            (if i <= j then
              ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
            else 0) =
            (if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
            (if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          . simp only [le_of_lt hlt, ↓reduceIte, beq_iff_eq, ne_of_lt hlt, hlt, zero_add]
            push_cast; ring
          . simp only [le_refl, ↓reduceIte, beq_self_eq_true, lt_self_iff_false, add_zero]
            push_cast; ring
          . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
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
    by_cases hij : i <= j <;> by_cases heq : i = j <;> simp [hij, heq]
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
private def spSortedFrom (lo : Nat) : List (Nat × Int) -> Bool
  | [] => true
  | (k, _) :: rest => decide (lo <= k) && spSortedFrom (k + 1) rest
private lemma evalSp_eq_zero_of_lt {lo k : Nat} {xs : List (Nat × Int)}
    (hs : spSortedFrom lo xs = true) (hk : k < lo) : evalSp xs k = 0 := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih =>
    simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [evalSp_cons, if_neg (by omega), zero_add]
    exact ih hs.2 (by omega)
private def dotSpFuel : Nat -> List (Nat × Int) -> List (Nat × Int) -> Int -> Int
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
    (lo K : Nat) (hn : xs.length + ys.length <= n)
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
        . subst hij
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
        . have hbeq : (i == j) = false := beq_false_of_ne hij
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < j
          . simp only [hlt, ↓reduceIte]
            have hys' : spSortedFrom (i + 1) ((j, b) :: ys) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hys.2⟩
            rw [ih xs ((j, b) :: ys) acc (i + 1) (by simp only [List.length_cons]; omega) hxs.2 hys'
              (fun r hr => hxK r (List.mem_cons_of_mem _ hr)) hyK]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (i, a) xs r]
            by_cases hri : i = r
            . subst hri; rw [evalSp_eq_zero_of_lt hys' (Nat.lt_succ_self i)]; ring
            . dsimp only; rw [if_neg hri, zero_add]
          . simp only [hlt, ↓reduceIte]
            have hgt : j < i := by omega
            have hxs' : spSortedFrom (j + 1) ((i, a) :: xs) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hxs.2⟩
            rw [ih ((i, a) :: xs) ys acc (j + 1) (by simp only [List.length_cons]; omega) hxs' hys.2 hxK
              (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (j, b) ys r]
            by_cases hrj : j = r
            . subst hrj; rw [evalSp_eq_zero_of_lt hxs' (Nat.lt_succ_self j)]; ring
            . dsimp only; rw [if_neg hrj, zero_add]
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
    l.getD k d = d \/ l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => left; rfl
  | some x => right; exact List.mem_of_getElem? h
private lemma sp4Sorted_get (L : List (List (List (List (Nat × Int))))) (hs : sp4Sorted L = true)
    (a b c : Nat) : spSortedFrom 0 (((L.getD a []).getD b []).getD c []) = true := by
  rcases getD_mem_or_eq L a [] with ha | ha
  . rw [ha]; rfl
  . rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    . rw [hb]; rfl
    . rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      . rw [hc]; rfl
      . unfold sp4Sorted at hs
        exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hs _ ha) _ hb) _ hc
private lemma maxKeySp4_spec (L : List (List (List (List (Nat × Int))))) (a b c : Nat) :
    ∀ p ∈ (((L.getD a []).getD b []).getD c []), p.1 < maxKeySp4 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hr := ih (max init (x.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      . exact hr.2 p hm
  have h2 : ∀ (l : List (List (Nat × Int))) (init : Nat),
      init <= l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ d ∈ l, ∀ p ∈ d, p.1 < l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h1 x init; have hxs := ih (x.foldl (fun a3 q => max a3 (q.1 + 1)) init)
      refine ⟨le_trans hx.1 hxs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 p hp) hxs.1
      . exact hxs.2 d hm p hp
  have h3 : ∀ (l : List (List (List (Nat × Int)))) (init : Nat),
      init <= l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ c ∈ l, ∀ d ∈ c, ∀ p ∈ d, p.1 < l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h2 x init
      have hxs := ih (x.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init)
      refine ⟨le_trans hx.1 hxs.1, fun c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 d hd p hp) hxs.1
      . exact hxs.2 c hm d hd p hp
  have h4 : ∀ (l : List (List (List (List (Nat × Int))))) (init : Nat),
      init <= l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init ∧
      ∀ b ∈ l, ∀ c ∈ b, ∀ d ∈ c, ∀ p ∈ d,
        p.1 < l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h3 x init
      have hxs := ih (x.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init)
      refine ⟨le_trans hx.1 hxs.1, fun b hb c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 c hc d hd p hp) hxs.1
      . exact hxs.2 b hm c hc d hd p hp
  rcases getD_mem_or_eq L a [] with ha | ha
  . rw [ha]; intro p hp; simp at hp
  . rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    . rw [hb]; intro p hp; simp at hp
    . rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      . rw [hc]; intro p hp; simp at hp
      . exact (h4 L 0).2 _ ha _ hb _ hc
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
private def sumRangeInt : Nat -> Nat -> (Nat -> Int) -> Int -> Int
  | 0, _, _, acc => acc
  | k + 1, i, f, acc => sumRangeInt k (i + 1) f (acc + f i)
private def allRangeBool : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (i + 1) f
private lemma sumRangeInt_eq (k i : Nat) (f : Nat -> Int) (acc : Int) :
    sumRangeInt k i f acc = acc + ∑ d ∈ Finset.range k, f (i + d) := by
  induction k generalizing i acc with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt, ih (i + 1) (acc + f i), Finset.sum_range_succ']
    have hshift : ∀ d, i + 1 + d = i + (d + 1) := fun d => by omega
    simp_rw [hshift]; simp only [add_zero]; ring
private lemma allRangeBool_iff (k i : Nat) (f : Nat -> Bool) :
    allRangeBool k i f = true ↔ ∀ x, i <= x -> x < i + k -> f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Bool.and_eq_true, ih (i + 1)]
    constructor
    . rintro ⟨h0, hr⟩ x hge hlt
      by_cases hx : x = i
      . subst hx; exact h0
      . exact hr x (by omega) (by omega)
    . intro h; exact ⟨h i (le_refl _) (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩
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
  have hd : ∀ a b, a < pts.length -> b < pts.length →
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
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter fun t => t.1 <= t.2.1 /\ t.2.1 <= t.2.2
private def sort3 (s a b : Nat) : Nat × Nat × Nat :=
  if s <= a then (s, a, b)
  else if s <= b then (a, s, b)
  else (a, b, s)
private lemma mem_triplesSet_iff (m : Nat) (t : Nat × Nat × Nat) :
    t ∈ triplesSet m ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2 /\ t.2.2 < m := by
  unfold triplesSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma sum_triplesSet_eq {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat -> Nat -> Nat -> M) :
    ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ d1 ∈ Finset.range (m - q0), ∑ d2 ∈ Finset.range (m - (q0 + d1)),
        F q0 (q0 + d1) (q0 + d1 + d2) := by
  have h1 : ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ q1 ∈ Finset.range m, ∑ q2 ∈ Finset.range m,
        if q0 <= q1 /\ q1 <= q2 then F q0 q1 q2 else 0 := by
    unfold triplesSet
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q0 _ => by rw [Finset.sum_product]
  rw [h1]
  refine Finset.sum_congr rfl fun q0 hq0 => ?_
  have hq0m : q0 < m := Finset.mem_range.mp hq0
  have hinner : ∀ q1 ∈ Finset.range m,
      (∑ q2 ∈ Finset.range m, if q0 <= q1 /\ q1 <= q2 then F q0 q1 q2 else 0) =
      if q0 <= q1 then ∑ d2 ∈ Finset.range (m - q1), F q0 q1 (q1 + d2) else 0 := by
    intro q1 hq1
    have hq1m : q1 < m := Finset.mem_range.mp hq1
    by_cases h01 : q0 <= q1
    . simp only [h01, true_and, ↓reduceIte]
      have hfil : (∑ q2 ∈ Finset.range m, if q1 <= q2 then F q0 q1 q2 else 0) =
          ∑ q2 ∈ (Finset.range m).filter (fun q2 => q1 <= q2), F q0 q1 q2 := (Finset.sum_filter _ _).symm
      rw [hfil]
      refine Finset.sum_bij (fun q2 _ => q2 - q1) (fun q2 hq2 => ?_) (fun a ha b hb h => ?_)
        (fun d hd => ⟨q1 + d, ?_, by omega⟩) (fun q2 hq2 => ?_)
      . simp only [Finset.mem_filter, Finset.mem_range] at hq2 ⊢; omega
      . simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      . simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
      . simp only [Finset.mem_filter, Finset.mem_range] at hq2; congr 1; omega
    . simp only [h01, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_bij (fun q1 _ => q1 - q0) (fun q1 hq1 => ?_) (fun a ha b hb h => ?_)
    (fun d hd => ⟨q0 + d, ?_, by omega⟩) (fun q1 hq1 => ?_)
  . simp only [Finset.mem_filter, Finset.mem_range] at hq1 ⊢; omega
  . simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
  . simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
  . simp only [Finset.mem_filter, Finset.mem_range] at hq1
    have hqeq : q0 + (q1 - q0) = q1 := by omega
    rw [hqeq]
private lemma sum_s_pair_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (G : Nat -> Nat -> Nat -> M) :
    (∑ s ∈ Finset.range m, ∑ p ∈ (pairsList m).toFinset, G s p.1 p.2) =
    ∑ t ∈ triplesSet m,
      (G t.1 t.2.1 t.2.2 +
       (if t.2.1 ≠ t.1 then G t.2.1 t.1 t.2.2 else 0) +
       (if t.2.2 ≠ t.2.1 then G t.2.2 t.1 t.2.1 else 0)) := by
  have hPset : (pairsList m).toFinset = (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 <= p.2 := by
    ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  rw [hPset]
  let P := (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 <= p.2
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
      (s = p0 /\ a = p1 /\ b = p2) \/ (s = p1 /\ a = p0 /\ b = p2) \/ (s = p2 /\ a = p0 /\ b = p1) := by
    intro s a b
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    . rintro ⟨⟨hs, ⟨ha, hb⟩, hab⟩, hsort⟩
      unfold sort3 at hsort
      split_ifs at hsort with h1 h2
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    . rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, h12⟩, ?_⟩; unfold sort3; simp [h01]
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, by omega⟩, ?_⟩; unfold sort3
        by_cases heq : s = a
        . rw [heq]; simp
        . have hlt : ¬(s <= a) := by omega
          simp [hlt, h12]
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, h01⟩, ?_⟩; unfold sort3
        by_cases h1 : s <= a
        . have e1 : a = b := by omega
          have e2 : b = s := by omega
          rw [e1, e2]; simp
        . by_cases h2 : s <= b
          . have e2 : b = s := by omega
            rw [e2]; simp [h1]
          . simp [h1, h2]
  by_cases e01 : p1 = p0 <;> by_cases e12 : p2 = p1
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) = {(p0, (p1, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12, e01]; tauto
    rw [hfib, Finset.sum_singleton]; simp [e12, e01]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e01]; tauto
    have hne : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (by have := (Prod.mk.inj h).1; omega)
    have he20 : p2 ≠ p0 := by omega
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, he20]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12]; tauto
    have hne : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, e12]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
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
private lemma sum3x3_symm (F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int)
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
  let F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int := fun s a0 a1 r b0 b1 =>
    if s == r then cIntPQ pts p_num q_den a0 a1 b0 b1 else 0
  have hF_sym : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1 := fun s a0 a1 r b0 b1 => by
    dsimp only [F]
    by_cases hsr : s = r
    . subst hsr; simp [cIntPQ_symm]
    . have h1 : (s == r) = false := beq_false_of_ne hsr
      have h2 : (r == s) = false := beq_false_of_ne (Ne.symm hsr)
      simp [h1, h2]
  have heq_side : ∀ a0 a1 a2 b0 b1 b2,
      a0 < pts.length -> a1 < pts.length -> a2 < pts.length →
      b0 < pts.length -> b1 < pts.length -> b2 < pts.length →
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
    have hone : ∀ s x0 x1, x0 < pts.length -> x1 < pts.length →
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
  let F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int := fun k x y s i j =>
    dotSpM (get3H LH i j k) (get3H LH x y s)
  have hF_sym : ∀ k x y s i j, F k x y s i j = F s i j k x y := fun k x y s i j =>
    dotSpM_comm _ _ (sp4Sorted_get LH hs i (j - i) k) (sp4Sorted_get LH hs x (y - x) s)
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spHerm2_of_allIJ (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int)))))
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ p0 < pts.length, ∀ p1, p0 <= p1 -> p1 < pts.length →
      h2c pts p_num q_den S T LH LG p0 p1 = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  have hA_nn : 0 <= Aval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA0 : Aval g = 0
  . rw [hA0]; have hB_nn : 0 <= Bval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_nn : 0 <= extraG g := extraG_nonneg g; linarith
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
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u2 : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let u3 : Nat × Nat × Nat -> ℂ := fun t => z t.1 * z t.2.1 * z t.2.2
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
      . rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
        dsimp only [u2]; rw [if_pos rfl, star_mul, star_mul, star_mul]; ring
      . intro r _ hrs; refine Finset.sum_eq_zero fun q' _ => by rw [if_neg hrs.symm]; ring
      . intro hn; exact absurd hs hn
    rw [hstep1]
    rw [sum_s_pair_regroup m (fun s a0 a1 =>
      ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
        (if s = r then ((cIntPQ pts p_num q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
          (z s * u2 (a0, a1)) * star (z r * u2 q'))]
    refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
    rw [mem_triplesSet_iff] at hp; dsimp only at hp
    have hu3_p : ∀ s a0 a1, (s = p0 /\ a0 = p1 /\ a1 = p2) \/ (s = p1 /\ a0 = p0 /\ a1 = p2) \/ (s = p2 /\ a0 = p0 /\ a1 = p1) →
        z s * u2 (a0, a1) = u3 (p0, p1, p2) := by
      rintro s a0 a1 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> dsimp only [u2, u3] <;> ring
    have hreg_q : ∀ s a0 a1, a0 < m -> a1 < m →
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
    . by_cases d12 : p2 = p1
      . subst d01; subst d12
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      . have d20 : p2 ≠ p0 := by omega
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_neg (by simp [d01]), add_zero, if_pos d12, hr2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
    . by_cases d12 : p2 = p1
      . have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        rw [if_pos d01, if_neg (by simp [d12]), add_zero, hr1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      . have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_pos d01, if_pos d12, hr1, hr2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring

  have hLH_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KH := maxKeySp4 LH
    let v3 : Nat × Nat -> Nat -> ℂ := fun ab k => star (z ab.1) * star (z ab.2) * z k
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
        . subst d12
          simp only [ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases d01 : q2 = q0
          . subst d01; simp only [not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          . simp only [d01, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]; push_cast; ring
        . simp only [d12, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]
          by_cases d01 : q1 = q0
          . simp only [d01, not_true_eq_false, ↓reduceIte, add_zero]; push_cast; ring
          . simp only [d01, not_false_eq_true, ↓reduceIte]; push_cast; ring
      have hp0 : z p0 * u2 (p1, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp1 : z p1 * u2 (p0, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp2 : z p2 * u2 (p0, p1) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      simp_rw [hp0, hp1, hp2]
      rw [hreg_q p0 p1 p2]
      by_cases d01 : p1 = p0
      . by_cases d12 : p2 = p1
        . subst d01; subst d12
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        . have d20 : p2 ≠ p0 := by omega
          rw [if_neg (by simp [d01]), add_zero, if_pos d12, hreg_q p2 p0 p1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      . by_cases d12 : p2 = p1
        . rw [if_pos d01, if_neg (by simp [d12]), add_zero, hreg_q p1 p0 p2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
        . rw [if_pos d01, if_pos d12, hreg_q p1 p0 p2, hreg_q p2 p0 p1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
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

  have hLG_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset,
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

  let R3 : Nat × Nat × Nat -> Nat × Nat × Nat -> Int := fun p q =>
    T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 -
      spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2) -
      dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2)
  have hR_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    refine diag_dom_herm_nonneg Tset (fun p q => (R3 p q : ℝ)) ?_ ?_ u3
    . intro p hp q hq
      rw [mem_triplesSet_iff] at hp hq
      congr 1; dsimp only [R3, dt, L, q_den4p, q_den8p]
      rw [c3IntFast_symm pts p_num q_den p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        spH2Fast_symm LH hsLH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2]
      congr 1; unfold get3G
      exact dotSpM_comm _ _ (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
          (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
    . intro p hp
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
        . dsimp only [R3] at hneg ⊢; rw [if_pos hneg, abs_of_neg hneg]
        . dsimp only [R3] at hneg ⊢; rw [if_neg hneg, abs_of_nonneg (not_lt.mp hneg)]
      have hint : (∑ q ∈ Tset.erase p, |R3 p q|) <= R3 p p := by
        dsimp only [m, dt, L, q_den4p, q_den8p, S2, T2, R3] at hoff_eq hone ⊢
        rwa [hoff_eq] at hone
      have hreal : ((∑ q ∈ Tset.erase p, |R3 p q| : Int) : ℝ) <= (R3 p p : ℝ) := by exact_mod_cast hint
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
  have hT2_nn : (0 : ℝ) <= (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi3_nn : 0 <= Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) := by
    have hprod_nn : 0 <= (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) := by
      rw [hident]; nlinarith
    nlinarith
  have hPhi_nn : 0 <= 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (p_num : ℝ) * Aval g ^ 2 <= (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by linarith
  calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
      = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
    _ <= ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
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
private def runRange (f : Nat -> List Nat -> Option (List Nat)) : Nat -> Nat -> List Nat -> Option (List Nat)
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
  (if 2 <= cntEq5 4 (dirCounts G 0) then 1 else 0) +
  (if 2 <= cntEq5 4 (dirCounts G 1) then 1 else 0) +
  (if 2 <= cntEq5 4 (dirCounts G 2) then 1 else 0) +
  (if 2 <= cntEq5 4 (dirCounts G 3) then 1 else 0) +
  (if 2 <= cntEq5 4 (dirCounts G 4) then 1 else 0) +
  (if 2 <= cntEq5 4 (dirCounts G 5) then 1 else 0)
private def gridHasEmp (G : Grid5) : Bool :=
  cntEq5 0 (dirCounts G 0) > 0 || cntEq5 0 (dirCounts G 1) > 0 ||
  cntEq5 0 (dirCounts G 2) > 0 || cntEq5 0 (dirCounts G 3) > 0 ||
  cntEq5 0 (dirCounts G 4) > 0 || cntEq5 0 (dirCounts G 5) > 0
private def gridClassifyH1 (G : Grid5) : Nat :=
  if 3 <= gridMaxC4 G then 1
  else if gridNd2 G <= 2 then 2
  else if gridHasEmp G then 3
  else 4
private def gridSumSq (G : Grid5) : Nat :=
  2 * (halfShifts2.map fun hs => (gridPop (gridShiftAnd G hs.1 hs.2)) ^ 2).sum
private def gridSumCube (G : Grid5) : Nat :=
  2 * (halfShifts2.map fun hs => (gridPop (gridShiftAnd G hs.1 hs.2)) ^ 3).sum
private abbrev LNR := List (Nat × List Nat)
private abbrev L2M := List (List (List (List (Nat × Int))))
private abbrev LNN := List (List Nat)
private abbrev LU1 := List (List (Nat × Nat × Nat × Nat))
private def h2cSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : L2M) (lo len : Nat) : Bool :=
  (((pairsList pts.length).drop lo).take len).all fun p => h2c pts p_num q_den S T LH LG p.1 p.2
private def bP0 : List Nat := [1,2,4,5,6,10,15]
private def bH0 : L2M := [[[[(5,93),(13,62),(59,21),(72,35),(75,4),(77,-6),(96,15),(109,-20)],[(66,61)],[(48,-267),(86,-221)],[(9,366),(20,-201),(40,176),(61,-98),(114,3),(120,-3)],[(12,393),(25,-179),(36,-57),(50,85)],[(15,321),(34,-91),(42,21),(64,-62)],[(43,230),(80,-91)]],[[(1,363),(56,-129),(68,-105),(83,321)],[(5,226),(13,240),(59,-135),(72,361)],[(0,375),(23,521)],[(58,426)],[(9,603)],[(18,84),(39,301),(54,-136)],[(16,28),(62,402)]],[[(0,217),(23,113),(67,379)],[(48,-271),(86,-223)],[(5,174),(13,67),(59,35),(72,-61),(75,-11),(77,340)],[(30,495)],[(8,607)],[(2,691)],[(4,678)]],[[(3,223),(28,-151),(69,223),(74,-23),(95,-12),(100,-29)],[(35,489)],[(29,150)],[(5,34),(13,231),(59,-169),(72,-188),(75,129),(77,6),(96,88)],[(66,391)],[(12,575)],[(37,192)]],[[(7,159),(10,203),(45,27),(52,-199),(82,-163),(87,-89),(104,-36),(105,-27),(108,-3)],[(3,450),(28,307),(69,376)],[(11,143),(19,-262),(31,70),(88,114),(102,44)],[(1,747)],[(5,-26),(13,99),(59,338),(72,-100),(75,37),(77,47),(96,-18),(109,34)],[(9,89),(20,-120),(40,473)],[(15,551)]],[[(4,314),(14,-47),(27,-133),(55,124),(60,-167),(73,141),(97,70),(106,-26),(111,-12)],[(44,-80),(92,187)],[(43,456)],[(7,164),(10,600)],[(3,686)],[(5,264),(13,-27),(59,39),(72,60),(75,-221),(77,-131),(96,21)],[(12,196),(25,-116),(50,417)]],[[(2,257),(6,92),(32,-51),(76,34),(79,-260),(91,-175),(103,-26),(115,-8),(116,-9)],[(38,147),(47,-253),(85,-147),(118,12)],[(15,276),(34,-20),(42,252),(64,-89)],[(17,-121),(22,296),(46,87),(81,327)],[(4,359),(14,339),(27,132),(55,27),(60,30),(73,358)],[(7,262),(10,356),(45,408),(52,-85),(82,64),(87,-15),(104,-7),(105,-6),(108,16)],[(5,270),(13,-10),(59,-20),(72,-61),(75,344)]]],[[[],[(1,107),(56,14),(68,35),(83,54),(101,5),(122,7)],[(71,362)],[],[(58,391),(84,-56)],[],[(90,235)]],[[(71,358),(98,-3)],[(0,101),(23,203),(67,-130),(78,-127),(89,246)],[(1,215),(56,224),(68,231),(83,120),(101,84)],[],[(30,362),(33,191),(65,46),(99,99)],[(70,328),(107,39)],[(17,245),(22,188),(46,-24),(81,-94)]],[[(7,628)],[(3,207),(28,36),(69,158),(74,82),(95,20),(100,95)],[(11,-161),(19,61),(31,495)],[(1,169),(56,76),(68,125),(83,-180),(101,44),(112,3),(113,21)],[(5,164),(13,569)],[(9,-8),(20,538)],[(15,-87),(34,-35),(42,-36),(64,395)]],[[(41,470)],[(7,270),(10,-122),(45,-23),(52,161),(82,145),(87,-131),(104,-7),(105,-50),(108,27)],[(24,518)],[],[(1,287),(56,-93),(83,-118),(101,-7),(112,23)],[(58,386),(84,-56)],[(18,134),(39,482)]],[[(17,548)],[(4,221),(14,114),(27,148),(55,431)],[(16,548)],[(41,46),(51,444)],[(7,277),(10,297),(45,45),(52,444)],[(1,357),(56,430)],[(9,5),(20,190),(40,-33),(61,412)]],[[(70,364)],[(2,217),(6,236),(32,13),(76,342)],[(18,543)],[],[(17,113),(22,524)],[(41,232),(51,243)],[(1,260),(56,20),(68,377)]]],[[[(1,301),(56,203),(68,219),(83,187),(101,85)],[(5,232),(13,121),(59,15),(72,11),(75,-10),(77,339),(96,3),(109,-4)],[(0,10),(23,37),(67,-45),(78,23),(89,-45)],[(58,-97),(84,320)],[(9,-57),(20,-51),(40,-102),(61,-41),(114,21)],[(18,-157),(39,57),(54,421)],[(16,-149),(57,416),(117,8)]],[[(11,88),(19,539)],[(29,499)],[(3,319),(28,129),(69,-68),(74,6),(95,156)],[(0,351),(23,146),(67,-112),(78,338)],[(48,62),(86,297)],[(8,145),(21,78),(26,507)],[(38,279),(47,85),(85,315)]],[[(24,179),(53,62),(63,397)],[(11,585)],[(7,288),(10,141),(45,149),(52,-28),(82,-87),(87,293)],[(71,78),(98,-101)],[(0,386),(23,57),(67,-262),(78,-191),(89,-129),(93,-135),(110,-27)],[(30,57),(33,489)],[(2,346),(6,108),(32,491)]],[[(16,33),(57,339),(62,-226),(117,14)],[(43,243),(80,330)],[(4,286),(14,31),(27,58),(55,-149),(60,-78),(73,-25),(97,-117),(106,9),(111,10)],[(24,-42),(53,281),(63,321)],[(11,91),(19,260),(31,-99),(88,56),(102,66)],[(0,262),(23,-21),(67,-83),(78,-125),(89,-40),(93,-67)],[(8,-33),(21,537)]],[[(18,64),(39,-107),(54,435)],[(15,-78),(34,-36),(42,467)],[(2,295),(6,-131),(32,-33),(76,-71),(79,-4),(91,225)],[(90,-129)],[(16,-145),(57,427)],[(24,-40),(53,443)],[(0,257),(23,-103),(67,-121),(78,78),(89,133),(93,177)]]],[[[(44,454)],[],[],[(3,95),(28,21),(69,-53),(74,40),(95,40),(100,14),(125,3)],[(35,285)],[(66,389),(124,-3)],[]],[[(4,328),(14,167),(27,304),(55,137),(60,-229),(73,-187),(97,133)],[(44,406),(92,-79)],[(43,-257),(80,167),(123,6)],[(7,186),(10,137),(45,49),(52,-44),(82,187),(87,170),(104,-4),(105,59)],[(3,145),(28,499)],[(5,334),(13,343),(59,198),(72,-184),(75,127),(77,-52),(96,150)],[(12,55),(25,513)]],[[(38,60),(47,450)],[],[(37,487)],[(4,39),(14,193),(27,-31),(55,37),(60,-98),(73,-299),(97,104),(106,-3)],[(44,345),(92,145)],[(3,320),(28,-98),(69,-92),(74,-114),(95,-27),(100,19),(119,-10)],[(66,387),(124,5)]],[[(8,-49),(21,-259),(26,197),(49,337)],[(94,157)],[(12,52),(25,108),(36,488)],[(2,195),(6,383),(32,106),(76,-26),(79,-126),(91,219),(103,16),(115,-6),(116,-4)],[(38,482)],[(4,179),(14,567)],[(3,340),(28,15),(69,-30),(74,352)]]],[[[(17,-97),(22,-114),(46,351),(81,-201)],[(4,135),(14,71),(27,505)],[(16,-18),(57,72),(62,88),(117,13)],[(41,211),(51,-195)],[(7,15),(10,29),(45,25),(52,18),(82,-85),(87,22),(104,60)],[(1,372),(56,-11),(68,9),(83,-106),(101,-3),(112,-11),(113,-7)],[(9,-152),(20,-44),(40,413),(61,99),(114,-9),(120,9)]],[[(2,273),(6,633)],[(38,-158),(47,327),(85,-82),(118,8)],[(15,20),(34,489)],[(17,169),(22,-228),(46,451)],[(4,94),(14,44),(27,475),(55,-76),(60,10),(73,-7),(97,4),(106,45)],[(7,-65),(10,268),(45,-73),(52,170),(82,322)],[(5,457),(13,126),(59,419)]],[[(30,-234),(33,150),(65,368),(99,18),(121,3)],[(8,16),(21,-98),(26,-103),(49,450)],[(9,-135),(20,-48),(40,416),(61,91),(114,-12),(120,-9)],[(70,136),(107,-9)],[(2,-21),(6,312),(32,78),(76,-114),(79,-90),(91,90),(103,-3),(115,-4),(116,17)],[(17,-276),(22,150),(46,390),(81,-143)],[(7,102),(10,20),(45,418),(82,29),(87,-58),(105,21),(108,37)]]],[[[(8,-229),(21,339),(26,-114),(49,81)],[(94,-97)],[(12,-146),(25,-78),(36,111),(50,448)],[(2,172),(6,300),(32,-118),(76,13),(79,311),(91,29),(103,14),(115,20)],[(38,-151),(47,315),(85,-77)],[(4,7),(14,40),(27,12),(55,-6),(60,-57),(73,55),(97,-17),(111,24)],[(3,400),(28,-91),(69,-107),(74,-43),(95,-19),(100,22),(119,10)]],[[(0,752)],[(48,450)],[(5,638)],[(30,-79),(33,-85),(65,394)],[(8,-63),(21,206),(26,-191),(49,391)],[(2,134),(6,232),(32,-152),(76,12),(79,332)],[(4,103),(14,152),(27,-37),(55,-4),(60,414)]]],[[[(24,-68),(53,282),(63,-243)],[(11,81),(19,13),(31,39),(88,287)],[(7,158),(10,50),(45,453)],[(71,74),(98,111)],[(0,329),(23,-88),(67,-177),(78,40),(89,99),(93,151),(110,32)],[(30,-82),(33,-84),(65,392),(121,8)],[(2,16),(6,-13),(32,83),(76,33),(79,14),(91,-58),(103,61)]]]]
private def bG0 : L2M := [[[[(36,389)],[(24,-32),(62,28),(63,319)],[(34,16),(39,19),(50,-59),(54,341)],[(40,373)],[(15,457),(17,-65),(28,446)],[(2,338),(26,-144),(44,368)],[(7,2141),(32,-36),(35,394)]],[[(22,-40),(83,193)],[(6,3461)],[(15,2136)],[(1,1063),(13,530),(43,370)],[(4,2307),(46,25),(53,342)],[(0,4108)]],[[(24,454)],[(3,3882)],[(8,1577),(11,2758)],[(9,13),(37,-57),(71,296)],[(14,2211)]],[[(70,308)],[(2,1409),(26,449)],[(12,1950),(20,566)],[(10,3143)]],[[(4,268),(46,367)],[(7,1812),(32,410)],[(5,108),(31,-96),(42,-24),(78,252)]],[[(10,225),(30,61),(49,350)],[(34,397)]],[[(8,-738),(11,180),(18,168),(61,325)]]],[[[(72,293)],[(79,249)],[(1,3967)],[(67,310)],[(73,286)],[(69,308)]],[[(22,465)],[(8,3327)],[(16,-1212),(27,447)],[(48,364)],[(52,344)]],[[(2,3916)],[(4,3827)],[(7,3459)],[(5,3661)]],[[(73,-81),(80,238)],[(0,2052),(33,406)],[(29,442)]],[[(5,-1258),(31,5),(42,371)],[(6,1972),(19,39),(38,375)]],[[(16,1452)]]],[[[(6,601),(19,593)],[(15,1608),(17,1016)],[(1,240),(13,2296)],[(4,966),(46,27),(53,4),(64,319)],[(0,273),(33,16),(56,106),(65,317)]],[[(59,331)],[(9,3151)],[(57,336)],[(41,373)]],[[(48,-80),(55,338)],[(14,1723),(47,-52),(76,264)],[(58,332)]],[[(41,-33),(81,229)],[(24,-41),(62,324)]],[[(1,84),(13,385),(43,-84),(75,270)]]],[[[(66,312)],[(12,2585)],[(74,285)],[(25,30),(51,345)]],[[(7,-966),(32,-68),(35,-135),(45,367)],[(10,2779),(30,438)],[(34,-56),(39,57),(50,349)]],[[(25,451)],[(3,2646),(21,-123),(23,456)]],[[(9,-2701),(37,182),(71,-55),(77,260)]]],[[[(0,361),(33,63),(56,338)],[(5,-239),(31,411)],[(6,321),(19,56),(38,151),(82,198)]],[[(34,-25),(39,374)],[(8,105),(11,2496),(18,645)]],[[(48,45),(55,-73),(60,330)]]],[[[(3,489),(21,536)],[(9,-476),(37,386)]],[[(14,32),(47,365)]]],[[[(58,38),(68,309)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 33 200 16 8 bH0 bG0 0 7 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 33 200 16 8 bH0 bG0 7 7 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 33 200 16 8 bH0 bG0 14 7 = true := by decide
private theorem ok2_0_3 : h2cSlice bP0 33 200 16 8 bH0 bG0 21 7 = true := by decide
private def bP1 : List Nat := [0,1,4,5,6,7,10]
private def bH1 : L2M := [[[[(2,8),(7,59),(13,-8),(42,18),(71,29),(86,22),(95,-40),(106,91)],[(4,342),(46,-262),(58,17),(72,102),(85,-5),(92,37),(99,-25),(105,54),(119,-17),(127,50)],[(5,53),(15,56),(30,347),(79,68),(89,231),(93,83),(102,100)],[(25,-68),(61,379),(69,-24),(108,-13),(133,34)],[(27,331),(43,-155),(140,-10)],[(38,-63),(67,375)],[]],[[(5,25),(15,21),(30,325),(79,75),(89,196),(93,133),(102,63),(121,20),(125,51)],[(2,263),(7,75),(13,-67),(42,126),(71,-118),(86,-108),(95,114),(106,-12),(109,83)],[(11,-100),(32,392),(37,-129),(50,101),(68,107),(104,87),(136,28)],[(45,160),(53,433)],[(25,203),(61,347),(69,-180),(108,84)],[(27,441),(43,-77),(140,16)],[]],[[(4,281),(46,-290),(72,94),(85,-16),(92,16),(99,-37),(105,92)],[(34,-96),(49,452)],[(2,-4),(7,181),(13,198),(42,-218),(71,-29),(86,-33),(95,192)],[(27,521)],[(38,324),(67,366)],[(40,472)],[]],[[(6,152),(10,-32),(29,75),(48,185),(56,145),(83,305)],[(9,30),(16,-109),(19,218),(31,189),(54,-363),(84,26),(122,56)],[(1,224),(8,633)],[(2,91),(7,36),(13,163),(42,230),(71,352)],[(4,653)],[(34,99),(49,-122),(75,334)],[(25,-109),(61,404)]],[[(1,175),(8,140),(12,36),(24,-63),(41,-334),(70,6),(78,16),(90,-115),(100,106)],[(6,173),(10,162),(29,270),(48,137),(56,412)],[(3,446),(17,-8),(28,131),(65,152),(76,-85),(80,315)],[(5,190),(15,349),(30,282),(79,54),(89,283)],[(2,169),(7,-246),(13,162),(42,-42),(71,-92),(86,82),(95,-40),(106,-15),(109,31),(112,75)],[(4,436),(46,-5),(58,74),(72,347)],[(45,464)]],[[(3,204),(17,152),(28,28),(65,385)],[(1,706)],[(26,-38),(36,304),(39,-64),(66,-72),(81,314)],[(11,114),(32,5),(37,496)],[(5,333),(15,145),(30,513)],[(2,182),(7,47),(13,258),(42,33),(71,-36),(86,-98),(95,-93),(106,7),(109,-9),(112,-14),(141,-12)],[(40,181),(52,86),(87,298)]],[[(0,395),(77,130),(88,288)],[(44,120),(51,-31),(62,300),(96,102),(129,43)],[(14,85),(20,543)],[(6,259),(10,275),(29,-34),(48,456)],[(9,-105),(16,71),(19,-129),(31,509)],[(26,521)],[(2,135),(7,115),(13,225),(42,138),(71,-46),(86,301)]]],[[[(11,-104),(32,375),(37,-163),(50,101),(68,71),(104,94)],[(5,56),(15,22),(30,14),(79,-7),(89,88),(93,-75),(102,45),(121,-10),(125,14),(128,47)],[(34,111),(49,18),(75,168),(91,242)],[(40,-111),(52,277),(87,-21)],[(45,-42),(53,370),(64,27),(111,81)],[(25,350),(61,78),(69,-309),(108,27),(133,5)],[]],[[(2,235),(7,643)],[(4,302),(46,153),(58,73),(72,-42),(85,54),(92,235)],[(5,249),(15,87),(30,108),(79,-17),(89,148),(93,-226),(102,42),(125,11),(128,-27)],[(25,523)],[(27,97),(43,347),(140,15)],[(38,357),(67,-21),(74,280)],[]],[[(1,33),(8,329),(12,254),(24,242),(41,-19),(70,361)],[(6,180),(10,67),(29,-138),(48,-110),(56,188),(83,44),(98,-11),(101,-25),(113,22),(117,65)],[(3,321),(17,561)],[(5,176),(15,181),(30,-211),(79,-69),(89,150),(93,235)],[(2,297),(7,42),(13,226),(42,466)],[(4,410),(46,463)],[(45,39),(53,412),(64,102),(111,58),(142,6)]],[[(3,656)],[(1,156),(8,-57),(12,37),(24,282),(41,13),(70,236),(78,10),(90,147),(100,83),(103,6),(138,25)],[(26,55),(36,83),(39,-27),(66,-23),(81,-277),(130,4),(131,42)],[(11,-66),(32,193),(37,-76),(50,412),(68,64),(136,13)],[(5,27),(15,331),(30,132),(79,-38),(89,-166),(93,-196),(102,13),(121,56)],[(2,689)],[(40,-88),(52,434)]],[[(26,-54),(36,499)],[(3,206),(17,129),(28,-57),(65,-175),(76,78),(80,-58),(107,-3),(115,34),(123,-13)],[(9,-79),(16,104),(31,-236),(54,78),(84,304)],[(34,258),(49,36),(75,46),(91,18),(116,-26),(135,31)],[(11,69),(32,503)],[(5,334),(15,-89),(30,41),(79,-56),(89,-138),(93,91),(102,-46),(121,-21),(125,-12),(128,-4)],[(38,-74),(67,-56),(74,335)]],[[(14,73),(20,89),(22,535)],[(0,232),(77,98),(88,157),(97,-26),(114,-67),(120,20),(126,-8),(143,3)],[(18,207),(23,-39),(57,412)],[(1,241),(8,152),(12,61),(24,523)],[(6,245),(10,598)],[(9,27),(16,566)],[(5,178),(15,130),(30,-29),(79,321)]]],[[[(34,-95),(49,436),(91,-62),(116,34),(135,23)],[(11,-102),(32,-59),(37,93),(50,31),(68,369)],[(4,68),(46,39),(72,36),(85,49),(92,9),(99,110)],[(38,491)],[(40,257),(52,84),(87,-179)],[(45,-112),(53,21),(64,300),(111,17)],[]],[[(9,-7),(16,-70),(19,548)],[(26,-104),(36,27),(39,115),(66,381)],[(6,250),(10,-28),(29,111),(48,3),(56,-226),(83,-48),(98,-50),(101,-14),(113,-10),(117,-33)],[(4,204),(46,148),(58,-86),(72,-117),(85,-135),(92,-94),(99,-88),(105,3),(119,-21)],[(34,-149),(49,321),(75,161),(91,-134),(116,66)],[(11,143),(32,-152),(37,-259),(50,21),(68,295),(104,49),(136,15)],[(27,104),(43,466)]],[[(6,316),(10,173),(29,513)],[(9,603)],[(1,98),(8,163),(12,205),(24,60),(41,35),(70,36),(78,49),(90,269)],[(2,379),(7,57),(13,355),(42,-327),(71,261),(86,72),(95,40),(109,-67),(141,12)],[(4,156),(46,328),(58,16),(72,267),(85,69),(92,-43),(99,20),(105,-27),(119,58)],[(34,109),(49,420),(75,-14),(91,4),(116,62),(135,-17)],[(25,71),(61,-11),(69,365)]],[[(1,259),(8,-60),(12,590)],[(6,647)],[(3,-70),(17,205),(28,165),(65,-108),(76,8),(80,294),(107,-7),(115,26),(123,-30),(137,28)],[(5,649)],[(2,33),(7,239),(13,587)],[(4,82),(46,102),(58,338),(72,43),(85,-91),(92,-27),(99,-16),(119,-16),(127,-3)],[(45,7),(53,-120),(64,391)]],[[(44,158),(51,-136),(62,400)],[(21,-49),(47,183),(55,413)],[(0,315),(77,149),(88,-131),(97,-6),(114,72)],[(9,96),(16,103),(19,169),(31,243),(54,432)],[(26,35),(36,-30),(39,483)],[(3,264),(17,74),(28,520)],[(4,241),(46,45),(58,96),(72,-108),(85,304)]]],[[[(0,395),(77,-115),(88,-94),(97,70),(114,18),(120,57)],[(44,217),(51,65),(62,-150),(96,-96),(129,-7)],[(14,-153),(20,144),(22,-75),(33,434),(73,59),(110,35)],[(6,11),(10,17),(29,-16),(48,27),(56,7),(83,-62),(98,12),(101,101)],[(9,-133),(16,-69),(19,334),(31,9),(54,-180),(84,-26),(122,-35),(124,6)],[(26,-68),(36,3),(39,-164),(66,255),(81,-81),(130,11),(131,-29)],[(2,107),(7,50),(13,186),(42,281),(71,320),(86,33),(95,23),(106,11),(109,-42),(112,35),(141,-8)]],[[(14,76),(20,-45),(22,-25),(33,502)],[(0,731)],[(18,-151),(23,526)],[(1,-12),(8,278),(12,-67),(24,79),(41,174),(70,-90),(78,-170),(90,-154),(100,-53),(103,-12),(138,-8)],[(6,-41),(10,175),(29,346),(48,-22),(56,145),(83,-92),(98,115)],[(9,-148),(16,-7),(19,377),(31,-33),(54,-256),(84,-15),(122,-22),(124,51)],[(5,252),(15,574)]],[[(18,211),(23,-35),(57,-250),(118,58)],[(14,-164),(20,61),(22,-98),(33,318),(73,346)],[(21,537)],[(3,282),(17,147),(28,174),(65,219),(76,-194),(80,-116),(107,-5),(115,-8),(123,52)],[(1,199),(8,279),(12,258),(24,4),(41,471)],[(6,256),(10,194),(29,-24),(48,38),(56,49),(83,-93),(98,45),(113,60)],[(11,597)]],[[(35,322),(134,33)],[(60,407)],[(59,408)],[(0,303),(77,-150),(88,-127),(97,126)],[(44,465)],[(21,91),(47,463)],[(6,82),(10,192),(29,-39),(48,59),(56,-173),(83,187),(98,-57),(101,-24),(113,-31),(117,-27)]]],[[[(18,-61),(23,326),(57,-27),(118,31),(132,37)],[(14,279),(20,-124),(22,-110),(33,152),(73,-37),(110,83)],[(21,-128),(47,-186),(55,64),(94,224)],[(3,375),(17,-188),(28,36),(65,-35),(76,-18),(80,110),(115,70)],[(8,21),(12,33),(41,16),(70,27),(78,32),(90,37),(103,97)],[(6,25),(10,217),(29,346),(56,167),(83,-109),(98,80),(101,13),(113,74)],[(11,122),(32,-172),(37,-77),(50,446)]],[[(21,236),(47,-297),(55,140),(94,140),(139,17)],[(18,129),(23,457),(57,-80),(118,-16),(132,13)],[(44,-22),(51,440)],[(26,-100),(36,348),(39,29),(66,-122),(81,175),(130,43)],[(3,300),(17,-202),(28,-8),(65,-85),(76,27),(80,145),(107,89)],[(1,243),(8,-118),(12,150),(24,-61),(41,199),(70,-86),(78,-63),(90,-94),(100,-15),(103,-37),(138,-5)],[(34,502)]],[[(59,336)],[(35,245),(134,-15)],[(82,242)],[(14,583)],[(0,289),(77,70),(88,-21),(97,-50),(114,25),(120,3),(126,50)],[(44,322),(51,134),(62,212),(96,184)],[(1,105),(8,67),(12,192),(24,126),(41,30),(70,-84),(78,324)]]],[[[(44,-146),(51,344),(62,36),(96,-124),(129,14)],[(21,397),(47,-196),(55,137),(94,-51),(139,6)],[(0,313),(77,325)],[(9,-320),(16,-125),(19,31),(31,-34),(54,119),(84,170),(122,-11),(124,30)],[(26,-200),(36,341),(39,42),(66,-60),(81,222),(130,26),(131,-25)],[(3,21),(17,-6),(28,59),(65,24),(76,-71),(80,-54),(107,-31),(137,-9)],[(4,227),(46,97),(58,409)]],[[(82,312)],[(59,357)],[(63,331)],[(18,548)],[(14,70),(20,240),(22,159),(33,-201),(73,301),(110,-74)],[(0,276),(77,290),(88,-10),(97,25),(114,-18),(126,-21)],[(3,192),(17,-5),(28,92),(65,44),(76,330)]]],[[[],[],[],[(35,501)],[(60,361)],[(63,397)],[(0,91),(77,33),(88,73),(97,-81),(114,20),(120,4),(126,14)]]]]
private def bG1 : L2M := [[[[(24,1459)],[(43,812)],[(44,801)],[(7,2064),(42,352),(79,56),(82,404)],[(5,4411),(25,1428)],[(8,1409),(26,530),(40,839)],[(4,632),(18,4870)]],[[(58,693)],[(24,-253),(61,677)],[(5,6939)],[(8,5545),(26,1391)],[(23,3567)],[(0,8223)]],[[(59,691)],[(21,4022)],[(7,6541)],[(5,6804),(25,893),(72,452),(83,360)],[(2,7394)]],[[(4,173),(18,252),(19,736),(35,-196),(70,632)],[(0,2521),(17,4485),(32,1020)],[(1,653),(13,-4160),(28,53),(30,1100)],[(9,4281),(29,-372),(46,-290),(65,650)]],[[(1,-1579),(13,5477),(28,1311)],[(6,713),(15,5159)],[(3,3588),(16,-1130),(37,-203),(50,-151),(56,703)]],[[(2,4093),(31,1045)],[(14,2722),(36,-657),(69,436),(81,419)]],[[(22,3965)]]],[[[(59,-50),(63,656)],[(43,-189),(60,691)],[(8,6472)],[(23,1884),(47,765)],[(21,3666),(34,966)],[(1,8216)]],[[(44,-33),(73,615)],[(7,5427),(42,819)],[(5,1975),(25,388),(72,629)],[(8,4305),(26,101),(40,253),(71,629)],[(4,7297)]],[[(0,-1239),(17,5094)],[(1,2237),(13,5477),(28,411),(30,-758),(49,746)],[(6,-690),(15,4988),(33,999)],[(3,7319)]],[[(6,-125),(15,1818),(33,452),(38,873)],[(2,2702),(31,224),(45,-24),(80,513)],[(14,5244)]],[[(4,1089),(18,633),(19,-1523),(35,930)],[(12,6184)]],[[(11,6242)]]],[[[(58,4),(75,605)],[(23,1162),(47,-76),(57,701)],[(21,2973),(34,410),(55,704)],[(7,4757),(42,452),(79,574)],[(6,6706)]],[[(2,1805),(31,-92),(45,782)],[(4,2573),(18,-808),(19,4190)],[(0,-733),(17,4224),(32,93),(39,854)],[(20,4144)]],[[(0,1316),(17,727),(32,-244),(39,334),(54,708)],[(1,-2602),(13,6064)],[(9,6434)]],[[(6,1790),(15,3218),(33,63),(38,263),(48,757)],[(3,2840),(16,5126)]],[[(10,6248)]]],[[[(9,840),(29,1138)],[(3,1827),(16,-703),(37,906)],[(14,-1630),(36,192),(69,633)],[(22,1922),(77,593)]],[[(14,16),(36,928)],[(12,5237),(27,748),(41,838)],[(11,4738),(64,651)]],[[(20,1432),(51,741)],[(52,723)]],[[(74,612)]]],[[[(12,735),(27,1341)],[(20,372),(51,189),(68,633)],[(52,-30),(78,577)]],[[(9,2104),(29,-257),(46,780)],[(53,709)]],[[(67,635)]]],[[[(3,-139),(16,1397),(37,-123),(50,744)],[(10,1741),(62,660)]],[[(76,600)]]],[[[(66,636)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 27 200 16 16 bH1 bG1 0 7 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 27 200 16 16 bH1 bG1 7 7 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 27 200 16 16 bH1 bG1 14 7 = true := by decide
private theorem ok2_1_3 : h2cSlice bP1 27 200 16 16 bH1 bG1 21 7 = true := by decide
private def bP2 : List Nat := [0,1,5,6,8,10,11]
private def bH2 : L2M := [[[[(2,47),(10,21),(43,122),(57,41),(72,25),(84,33),(103,-151)],[(27,841)],[(42,774),(76,3)],[(69,604)],[(62,699)],[],[]],[[(3,384),(13,359),(46,-153),(54,-47),(73,-324),(81,-218),(104,68)],[(2,384),(10,359),(43,-153),(57,-47),(72,-324),(84,-218),(103,68)],[(40,652),(77,248)],[(42,652),(76,248)],[(63,674)],[(108,111)],[(109,111)]],[[(0,318),(6,-234),(9,240),(15,274),(31,-159),(66,74),(100,460)],[(21,884)],[(2,534),(10,-317),(43,-131),(57,53),(72,331),(84,-233),(103,49)],[(27,526),(96,44),(111,-61)],[(38,782)],[(42,775)],[(69,651)]],[[(1,329),(7,89),(8,144),(16,171),(32,229),(65,89),(99,-280),(117,-41)],[(0,468),(6,-87),(9,1035)],[(3,1144)],[(2,382),(10,138),(43,46),(57,104),(72,-81),(84,569)],[(17,-327),(20,297),(24,-199),(51,746)],[(40,-245),(77,615)],[(42,658),(76,334)]],[[(14,260),(49,84),(58,325),(79,270),(80,298),(101,452)],[(25,871)],[(17,439),(20,-327),(24,338),(51,379),(85,-549)],[(38,383),(89,-498)],[(2,212),(10,213),(43,69),(57,666),(72,-100),(84,-84),(103,-4)],[(63,397),(97,-465)],[(62,687)]],[[(4,511),(12,203),(44,757)],[(28,681),(93,485)],[(0,1178)],[(21,78),(92,492)],[(25,-11),(33,-7),(47,750)],[(2,511),(10,203),(43,757)],[(27,681),(96,485)]],[[(5,15),(11,438),(45,3),(56,203),(74,401),(82,112),(105,154)],[(4,372),(12,1033)],[(1,396),(7,357),(8,355),(16,930)],[(0,396),(6,357),(9,355),(15,930)],[(14,513),(49,217),(58,714)],[(3,372),(13,1033)],[(2,15),(10,438),(43,3),(57,203),(72,401),(84,112),(103,154)]]],[[[(30,841)],[(3,47),(13,21),(46,122),(54,41),(73,25),(81,33),(104,-151)],[(68,604)],[(40,774),(77,3)],[(61,699)],[],[]],[[(1,468),(7,318),(8,415),(16,-379),(32,814)],[(0,329),(6,229),(9,221),(15,-71),(31,-62),(66,89),(100,-280),(118,-41)],[(3,382),(13,138),(46,46),(54,104),(73,-81),(81,569)],[(2,1144)],[(17,-27),(20,890)],[(40,658),(77,334)],[(42,-245),(76,615)]],[[(22,878),(115,98)],[(1,318),(7,242),(8,-181),(16,-291),(32,192),(65,74),(99,460)],[(30,526),(95,44),(113,-61)],[(3,534),(13,-317),(46,-131),(54,53),(73,331),(81,-233),(104,49)],[(35,782)],[(68,651)],[(40,775)]],[[(26,871)],[(14,260),(49,336),(58,-14),(79,605)],[(35,383),(88,-498)],[(17,927)],[(3,212),(13,213),(46,69),(54,666),(73,-100),(81,-84),(104,-4)],[(61,687)],[(63,397),(97,465)]],[[(5,372),(11,1033)],[(4,15),(12,438),(44,3),(55,203),(71,401),(83,112),(106,154)],[(1,396),(7,1057)],[(0,396),(6,1057)],[(14,513),(49,747)],[(3,15),(13,438),(46,3),(54,203),(73,401),(81,112),(104,154)],[(2,372),(10,1033)]],[[(29,681),(94,485)],[(5,511),(11,203),(45,757)],[(22,78),(91,492)],[(1,1178)],[(26,-11),(34,-7),(48,750)],[(30,681),(95,485)],[(3,511),(13,203),(46,757)]]],[[[(4,643),(12,-273),(44,42),(55,61),(71,335),(83,-226),(106,19)],[(28,110),(93,-197),(112,105)],[(0,107),(9,-11),(15,3),(31,-6),(66,-29),(100,-181)],[(21,253),(92,43),(116,14)],[(25,-32),(33,-20),(47,60),(52,739)],[(2,643),(10,-273),(43,42),(57,61),(72,335),(84,-226),(103,19)],[(27,110),(96,-197),(111,105)]],[[(5,797),(11,151),(45,135),(56,282),(74,620)],[(4,797),(12,151),(44,135),(55,282),(71,620)],[(1,-352),(7,472),(8,474),(16,174),(32,208),(65,-133),(99,50),(117,93)],[(0,-352),(6,472),(9,474),(15,174),(31,208),(66,-133),(100,50),(118,93)],[(14,964)],[(3,797),(13,151),(46,135),(54,282),(73,620)],[(2,797),(10,151),(43,135),(57,282),(72,620)]],[[(18,264),(19,-21),(23,878)],[(37,399),(90,500)],[(14,470),(49,-42),(58,-31),(79,196),(80,357),(101,92),(102,429)],[(25,73),(33,47),(47,-3),(52,739)],[(0,137),(6,277),(9,141),(15,155),(31,42),(66,661)],[(17,264),(20,-21),(24,878)],[(38,399),(89,500)]],[[(41,775)],[(70,651)],[(4,534),(12,-317),(44,-131),(55,53),(71,331),(83,-233),(106,49)],[(28,526),(93,44),(112,-61)],[(37,782)],[(0,318),(6,242),(9,-181),(15,-291),(31,192),(66,74),(100,460)],[(21,878),(116,98)]],[[(39,658),(78,334)],[(41,-245),(75,615)],[(5,382),(11,138),(45,46),(56,104),(74,-81),(82,569)],[(4,1144)],[(18,-27),(19,890)],[(1,468),(7,-87),(8,1035)],[(0,329),(6,89),(9,144),(15,171),(31,229),(66,89),(100,-280),(118,-41)]]],[[[(29,110),(94,-197),(114,105)],[(5,643),(11,-273),(45,42),(56,61),(74,335),(82,-226),(105,19)],[(22,253),(91,43),(115,14)],[(1,107),(8,-11),(16,3),(32,-6),(65,-29),(99,-181)],[(26,-32),(34,-20),(48,60),(53,739)],[(30,110),(95,-197),(113,105)],[(3,643),(13,-273),(46,42),(54,61),(73,335),(81,-226),(104,19)]],[[(36,399),(87,500)],[(18,452),(19,-286),(23,340),(50,368),(86,550)],[(26,73),(34,47),(48,-3),(53,739)],[(14,470),(49,-42),(58,-31),(79,332),(80,236),(101,-92),(102,-429)],[(1,137),(7,277),(8,141),(16,155),(32,42),(65,661)],[(35,399),(88,500)],[(17,452),(20,-286),(24,340),(51,368),(85,550)]],[[(39,-245),(78,615)],[(41,658),(75,334)],[(5,1144)],[(4,382),(12,138),(44,46),(55,104),(71,-81),(83,569)],[(18,-327),(19,297),(23,-199),(50,746)],[(1,329),(7,229),(8,221),(16,-71),(32,-62),(65,89),(99,-280),(117,-41)],[(0,468),(6,318),(9,415),(15,-379),(31,814)]],[[(67,651)],[(39,775)],[(29,526),(94,44),(114,-61)],[(5,534),(11,-317),(45,-131),(56,53),(74,331),(82,-233),(105,49)],[(36,782)],[(22,884)],[(1,318),(7,-234),(8,240),(16,274),(32,-159),(65,74),(99,460)]]],[[[(5,212),(11,287),(45,83),(56,733)],[(4,212),(12,287),(44,83),(55,733)],[(1,93),(7,384),(8,213),(16,207),(32,68),(65,637),(99,-18),(117,15)],[(0,93),(6,384),(9,213),(15,207),(31,68),(66,637),(100,-18),(118,15)],[(14,4),(49,17),(58,12),(79,-110),(80,-124)],[(3,212),(13,287),(46,83),(54,733)],[(2,212),(10,287),(43,83),(57,733)]],[[(64,397),(98,-465)],[(59,687)],[(18,439),(19,-327),(23,338),(50,379),(86,-549)],[(37,383),(90,-498)],[(4,212),(12,213),(44,69),(55,666),(71,-100),(83,-84),(106,-4)],[(14,260),(49,336),(58,-14),(79,-70),(80,601)],[(25,370),(33,788)]],[[(60,687)],[(64,397),(98,465)],[(36,383),(87,-498)],[(18,927)],[(5,212),(11,213),(45,69),(56,666),(74,-100),(82,-84),(105,-4)],[(26,370),(34,788)],[(14,260),(49,84),(58,325),(79,265),(80,303),(101,-452)]]],[[[],[],[(41,774),(75,3)],[(70,604)],[(59,699)],[(4,47),(12,21),(44,122),(55,41),(71,25),(83,33),(106,-151)],[(28,841)]],[[(110,111)],[(107,111)],[(39,652),(78,248)],[(41,652),(75,248)],[(64,674)],[(5,384),(11,359),(45,-153),(56,-47),(74,-324),(82,-218),(105,68)],[(4,384),(12,359),(44,-153),(55,-47),(71,-324),(83,-218),(106,68)]]],[[[],[],[(67,604)],[(39,774),(78,3)],[(60,699)],[(29,841)],[(5,47),(11,21),(45,122),(56,41),(74,25),(82,33),(105,-151)]]]]
private def bG2 : L2M := [[[[(48,2341)],[(52,2308)],[(57,2215)],[(19,19087),(40,2912)],[(65,2158)],[(31,3756)],[(0,22760),(12,12388),(23,-3466),(29,3850)]],[[(53,2308)],[(19,21427)],[(17,21478)],[(22,9983)],[(0,28705)],[(1,28705)]],[[(31,315),(46,2442)],[(0,10064),(12,22411)],[(80,1592)],[(73,236),(81,1361)],[(4,27768),(6,-37),(36,3123)]],[[(1,-6632),(14,17806),(25,6863)],[(10,23486)],[(4,-1518),(6,25614)],[(5,27768),(7,-37),(37,3123)]],[[(0,4086),(12,1474),(23,-814),(29,354),(63,2171)],[(8,25104)],[(16,22108)]],[[(32,3756)],[(2,28705)]],[[(3,22760),(13,12388),(24,-3466),(30,3850)]]],[[[(49,2341)],[(17,19099),(42,2865)],[(61,2178)],[(71,2054)],[(1,22760),(14,12365),(25,-3414),(27,3966)],[(33,3756)]],[[(0,-6623),(12,17775),(23,6923)],[(1,10118),(14,22398)],[(10,23246),(38,3091)],[(4,27964)],[(5,-1518),(7,25614)]],[[(33,315),(69,2065)],[(66,2116)],[(5,27964)],[(74,236),(82,1361)]],[[(1,4080),(14,1446),(25,-665),(27,427),(67,2087)],[(16,21922),(39,1535),(76,1902)],[(9,25099)]],[[(2,22760),(15,12365),(26,-3414),(28,3966)],[(3,28705)]],[[(34,3756)]]],[[[(73,1989)],[(4,20153),(6,-9202),(36,1623),(44,2543)],[(8,2064),(56,2222)],[(32,315),(70,2065)],[(2,-6632),(15,17806),(26,6863)]],[[(5,20153),(7,-9202),(37,1623),(45,2543)],[(16,21443),(39,3006)],[(2,10118),(15,22398)],[(3,10064),(13,22411)]],[[(4,4439),(6,-2002),(36,435),(44,368),(75,1937)],[(78,1870)],[(11,23207),(35,3333)]],[[(62,2178)],[(18,21478)]],[[(20,19087),(41,2912)]]],[[[(74,1989)],[(9,2107),(64,2169)],[(3,-6623),(13,17775),(24,6923)],[(34,315),(47,2442)]],[[(5,4441),(7,-2045),(37,435),(45,194),(77,1889)],[(11,23484)],[(79,1786)]],[[(18,19099),(43,2865)],[(20,21427)]],[[(58,2215)]]],[[[(16,4467),(39,1034),(76,-635),(83,485)],[(2,4080),(15,1454),(26,-763),(28,318),(60,2199)],[(3,4086),(13,1467),(24,-797),(30,393),(59,2208)]],[[(72,2035)],[(21,10044)]],[[(68,2079)]]],[[[(50,2341)],[(54,2308)]],[[(55,2308)]]],[[[(51,2341)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 7 40 64 32 bH2 bG2 0 7 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 7 40 64 32 bH2 bG2 7 7 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 7 40 64 32 bH2 bG2 14 7 = true := by decide
private theorem ok2_2_3 : h2cSlice bP2 7 40 64 32 bH2 bG2 21 7 = true := by decide
private def cZ12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def cWKz : List Nat := [40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000,40000]
private def cBKz : List Nat := [20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000]
private def cP0 : List Nat := [1,2,3,4,5,6,8,9,10,11,13,15,16,20]
private def cB0 : List Nat := [0,0,0,165,0,0,0,0,0,0,0,135]
private def cA0 : List Nat := [0,0,0,4,0,0,0,0,0,0,0,4]
private def cWK0 : List Nat := [40000,40000,40000,43300,40000,40000,40000,40000,40000,40000,40000,42700]
private def cBK0 : List Nat := [20000,20000,20000,15000,20000,20000,20000,20000,20000,20000,20000,15000]
private def cSh0 : LNN := [[11,0,1,1,6,2,4,5,11,7,9,8,7,3],[0,11,0,1,5,6,3,4,10,11,8,9,8,4],[1,0,11,0,4,5,2,3,9,10,7,10,9,5],[1,1,0,11,3,4,6,2,8,9,11,11,10,6],[6,5,4,3,11,0,1,0,2,3,5,7,8,7],[2,6,5,4,0,11,1,1,6,2,4,11,7,8],[4,3,2,6,1,1,11,0,4,5,2,9,10,10],[5,4,3,2,0,1,0,11,3,4,6,8,9,11],[11,10,9,8,2,6,4,3,11,0,1,2,3,7],[7,11,10,9,3,2,5,4,0,11,1,6,2,11],[9,8,7,11,5,4,2,6,1,1,11,4,5,9],[8,9,10,11,7,11,9,8,2,6,4,11,0,2],[7,8,9,10,8,7,10,9,3,2,5,0,11,6],[3,4,5,6,7,8,10,11,7,11,9,2,6,11]]
private def cU0 : LU1 := [[(1,4,5,20000),(1,8,9,20000),(1,8,9,20000),(1,4,5,20000),(2,9,10,20000),(2,9,10,20000),(4,7,10,20000),(4,7,10,20000),(1,4,5,20000),(1,4,5,20000),(3,4,13,20000),(4,7,10,20000),(4,7,10,20000),(3,4,13,20000),(2,9,10,20000),(2,9,10,20000),(8,9,13,20000),(8,9,13,20000)],[(3,4,6,20000),(3,8,10,20000),(3,8,10,20000),(3,4,6,20000),(6,8,13,20000),(6,8,13,20000),(4,10,12,20000),(4,10,12,20000),(3,8,10,20000),(3,8,10,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(6,8,12,20000),(6,8,13,20000),(3,8,12,20000),(3,8,12,20000),(6,8,13,20000),(6,8,12,20000)],[(4,10,11,20000),(4,10,11,20000),(6,9,13,20000),(6,9,13,20000),(4,10,11,20000),(4,10,11,20000),(7,8,12,20000),(7,8,12,20000),(6,9,13,20000),(6,9,13,20000)],[(6,12,13,20000),(6,12,13,20000),(4,8,12,20000),(4,8,12,20000),(6,12,13,20000),(6,12,13,20000)],[(5,11,12,20000),(5,11,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n0_0 : LNR := [(717761,[22641,21208,23355,22977,22630,21305,17857,21265,21668,22905,23380,20424,20945,20619,22967,22185,17549,28398,23218,24900,23324,19192,24384,22017,27960,23693,18854,27930,23275,21258,20102,23376]),(678220,[18042,17901,23110,25510,24271,14299,30187,14137,20517,10805,18724,32536,25977,23708,15399,13280,21998,30055,33704,21154,33585,20441,17118,23593,25509,14400,20730,8080,15859,18172,18318,27101]),(666810,[11783,28532,28189,19602,27338,11800,11075,22113,15305,22336,27698,18438,24139,19885,26851,25506,26589,14196,27241,32625,17202,18288,14439,25724,13870,6992,27122,23625,24308,20766,14719,18514]),(652267,[8265,26555,31360,19622,20232,20632,10300,14670,24537,19394,27200,20824,24822,20927,26419,19757,25046,18782,27166,34816,9404,14831,12165,21681,13164,12008,24688,21999,23236,16286,23578,17901]),(644035,[9504,18141,15412,24705,14729,12139,29542,34661,13984,22746,16707,15615,18529,18727,16235,18701,21228,31541,15641,25863,7933,28851,26687,18421,17503,29103,26149,19200,19699,10122,18803,27214]),(695182,[40224,27105,30269,16704,18411,26743,18601,21938,12919,17434,13764,27139,28806,29227,19681,24411,22414,25430,20137,23683,13890,20030,22071,11032,17054,28061,27669,17631,21942,25624,13519,11619]),(655983,[13724,28151,19798,13351,31171,33617,29042,20897,23538,23425,13190,13757,17857,19335,24963,11602,13219,25128,24394,16104,18731,27237,22812,5151,16668,15260,13952,21721,26839,25281,24264,21804]),(707081,[19737,8717,28283,33412,23832,22867,32204,25299,24676,29023,14536,11973,20141,24324,18601,20956,20395,18058,23396,15934,23268,10273,17327,29653,12693,24974,28966,28827,19577,33137,24173,17849]),(742089,[25625,16705,26454,15758,30194,20617,30459,12658,25308,18454,25741,28974,20778,16804,29436,24833,24324,10192,11874,27216,23217,31700,23790,16238,19092,33074,28882,27841,22116,15654,29099,28982]),(718068,[23196,35120,10459,17488,19422,23433,22815,22800,25723,27712,26350,22913,26302,29582,12059,29652,20368,21654,19270,16855,32461,17146,20159,22073,18481,16880,28806,27899,19047,10801,33618,17524]),(600218,[25443,17176,13074,16579,9857,16572,26360,8499,5884,21864,20383,15226,14292,18079,28991,22599,18364,17088,14042,21357,19722,7814,26675,28166,26484,14921,11778,12498,24889,22402,31658,21482]),(657384,[19263,15128,13924,34153,18922,31613,11961,24229,15104,8539,22175,18753,33212,17989,26900,20308,20378,13648,18556,12275,23581,31363,14684,21868,30067,18170,18329,24868,16589,21053,22913,16869]),(678375,[14831,26257,9981,18100,20252,22854,15531,15207,23835,31129,23030,29610,25078,18555,9448,34043,20545,29493,19376,10291,27262,17688,20680,24030,16738,20378,29711,22526,21961,18246,27952,13757]),(672945,[16823,24329,22686,12033,12416,21185,19446,31341,37951,16684,20725,25435,9797,18350,26806,28071,21388,13646,27876,13506,20704,17913,26676,23701,28822,25427,22060,13218,17295,23036,10896,22703])]
private def n0_1 : LNR := [(700559,[21807,22944,20498,29191,16237,22604,18925,19520,25733,19002,23494,20007,22386,18771,21199,22863,20163,22611,21014,25096,20979,21840,28307,20647,20977,17996,21252,22536,23048,24259,20459,24194]),(677554,[13152,17847,23732,22707,21223,14157,26714,8047,25133,15216,14173,35852,33117,23591,21342,14673,20747,26086,32364,18524,26399,26077,22745,22822,27184,21853,16683,14680,11382,24027,21025,14280]),(644630,[7687,25761,29125,19025,28410,15926,12449,19277,19768,25702,19110,17885,27483,22309,23323,25391,23008,5373,22565,35663,15480,9892,16019,22388,21107,12790,22794,19637,26599,17633,17227,17824]),(711399,[26333,12359,24700,26900,18835,15728,26882,24101,23671,24941,20810,9450,26967,34088,34422,18516,22995,27474,23848,14742,21581,12940,13914,18646,11538,24263,35360,25147,22394,33500,17859,16495]),(641867,[7606,21883,18495,21005,18864,10535,25065,27000,18656,19413,13698,10646,20392,24033,14421,20514,15045,31050,15326,19756,12696,31156,24215,22962,20818,32749,23741,21921,22259,12389,16063,27495]),(676563,[18171,23630,22612,16058,20307,28090,23297,28929,35834,20779,18415,24276,5083,19279,26201,28898,23426,17083,24761,13672,18061,13274,24040,26124,32655,18634,25270,18441,8901,17172,14370,20820]),(703714,[21823,27622,18870,19200,26274,30162,30579,27736,18007,25393,23665,17955,17459,18168,30067,20674,13654,22930,35793,24607,19913,29842,21500,14007,13501,20451,5488,16827,26739,21045,27744,16019]),(669842,[33863,18566,14683,16857,30800,11114,17754,27579,28317,21796,30920,23547,23196,25284,15702,5575,20943,19538,17627,15417,13364,17272,24697,26192,23192,15134,10493,26667,29800,17015,23090,23848]),(742180,[26741,20232,22959,16849,33560,18342,25375,16838,20785,15046,29999,29348,21298,11491,34388,29591,22646,16889,15261,24502,25000,29975,21065,19209,15650,29449,30249,22174,22706,19799,26408,28356]),(631730,[22961,12932,18531,28238,17947,27541,0,27695,11159,14502,17605,18656,24912,24743,22942,20966,21852,11515,22339,7290,23782,29489,16590,15404,26712,20267,20372,23434,11947,16113,27027,26267]),(622497,[17063,25289,17280,14922,9225,25109,23744,8368,11117,22999,26512,19062,14357,24312,22540,13635,27989,18011,9928,17785,17978,12538,23053,25784,20321,26594,12979,19408,16858,26957,25795,24985]),(661930,[20763,10688,29318,33590,14765,27984,11946,31431,19047,19410,15365,25139,20643,19341,18735,19738,24067,13763,12828,14415,26285,26757,8035,17077,25824,21241,17448,22351,20071,19437,32324,22104]),(690781,[19499,28714,15996,24697,29293,28055,33388,22674,16249,34316,15521,18666,12519,16432,22820,22639,20848,20254,28052,22028,19014,31135,19451,5887,20863,14086,11883,17583,28219,27041,26582,16377])]
private def n0_2 : LNR := [(711779,[21236,21740,18587,25900,24207,26180,20248,19322,24560,23541,19735,20081,21348,20767,21206,21034,24043,26970,18940,27187,21628,20438,20089,23150,27305,19692,21724,21265,21445,22307,19253,26651]),(665742,[16506,12375,23732,27159,22742,12994,27515,11813,20959,19742,15359,37279,25051,22808,20051,20568,25382,26237,31320,17373,26624,19808,28913,21785,20301,16103,10885,16317,14749,15881,17454,19957]),(719074,[17818,32364,25442,23443,28422,31332,28701,22652,20651,20669,14827,17565,11239,31748,24592,24387,14992,23139,28941,19174,19910,33617,19406,15385,17527,19714,7082,20544,34010,25621,27189,16971]),(679032,[17827,5381,19542,18093,24086,19857,24665,22991,28607,25587,16969,13309,21315,24259,20092,18937,22308,20569,27278,15115,24889,8219,19571,22758,11467,23041,30121,27787,25989,33100,21862,23441]),(695923,[37464,14654,29333,10366,16292,31667,24930,23288,10962,15048,22659,27905,23364,18748,10357,26966,17956,22804,27211,33904,10874,15180,19359,19212,24492,25900,22990,23599,24705,23242,21730,18762]),(662681,[23828,22680,19265,13198,13779,18486,21016,28321,31940,26390,20841,21194,10628,21154,29510,30514,21115,18984,27940,14646,17736,18185,21271,16975,32079,21258,24472,12230,10012,19323,13992,19719]),(649474,[19608,27865,16541,19154,7701,21457,21577,15368,8007,20252,30738,20911,13955,24484,29092,15104,22256,23045,12197,22953,25520,10744,27351,26906,18132,23285,11716,21417,14125,31274,24319,22420]),(645170,[33586,22008,13690,21388,27373,12020,16000,20091,27696,26155,25308,26317,22419,18217,17287,8582,18289,16349,16067,12652,5758,20611,21303,27028,22916,16533,14528,16912,30327,22807,25218,19735]),(696001,[21661,32804,12508,20251,22017,20927,21691,14357,24055,26984,24997,25734,23312,24561,6297,33403,15474,23061,18405,14180,34920,18788,17874,24011,19574,19806,30014,31032,21245,11070,26776,14212]),(689762,[30201,19657,26839,19720,24817,13983,17446,30297,31318,29125,28596,26191,26741,26622,16059,9539,22547,20458,7911,13994,15727,20671,22455,23666,22865,17144,11925,19630,25925,24544,24417,18732]),(609210,[17836,21491,8729,14641,17205,16294,23783,16999,11736,11485,27243,13128,7641,20774,19982,18504,26860,17862,10836,28831,30110,17257,25012,21874,24328,23539,11519,18865,16786,30641,24134,13285]),(691582,[24976,6477,24898,25170,24782,20235,25299,18481,26014,28747,15253,5075,22103,27284,24008,17136,17642,17102,25362,16352,25009,15838,23683,25117,12781,23077,32565,26493,24538,31068,19943,19074])]
private def n0_3 : LNR := [(712506,[21550,20876,19688,21851,22223,25396,17816,22517,21719,25550,19273,21778,24547,14306,23017,21563,22818,27327,21655,23906,21251,21363,23036,24298,26048,20642,22117,19409,22742,24895,21113,26216]),(669296,[15238,24492,23432,12028,15460,21883,19782,29617,38772,20627,19945,26346,8993,21880,25393,24986,19814,14912,22962,13166,22667,18073,24008,22925,29622,24661,23391,19728,12369,22437,8736,20951]),(708706,[18934,31278,23072,22549,21536,30411,36132,29170,19711,23984,21961,16927,15709,19665,22607,17889,16659,16672,33078,19625,22516,27387,18941,11749,18505,13677,10367,18743,31758,25127,27718,24649]),(696578,[19392,23049,13945,28877,15955,16298,28798,31926,13663,26290,15571,18645,19083,34265,25715,21333,22459,28449,16697,25941,10661,27714,17811,24336,20040,33446,30297,12076,21827,6846,20164,25009]),(688956,[39241,27935,27972,14062,17902,22468,15216,23713,14119,12506,12398,24606,24323,25516,11991,31281,24328,26138,21867,25004,13428,19356,26733,15818,16611,25134,21647,24411,22153,25638,19641,15800]),(628312,[18730,12046,24582,31661,17544,26692,3512,26945,12726,11743,14706,20280,21495,21980,22927,21116,18216,14746,18816,8954,26215,25564,11687,15869,26005,18375,21159,23929,17446,18585,31149,22912]),(605716,[18561,21308,16057,12867,9603,20614,22332,12782,4530,21701,31139,15635,15375,21141,25861,14247,19355,21993,10152,24107,22625,18068,22139,25227,19505,18616,13621,20044,10619,30900,24001,20991]),(724374,[21532,19960,23554,17889,28915,18689,29554,19750,24162,14705,24416,30373,24444,12038,28373,22023,17234,12543,12006,24967,24772,25143,30377,18489,14810,30506,26443,30210,21059,14391,28808,32239]),(756537,[24872,22578,29716,17061,30234,17162,29494,17128,23116,15939,28031,25615,20509,12298,27802,23424,26408,10414,15221,24869,29184,30249,28688,19240,21348,33538,29598,26129,24745,16397,26217,29313]),(674989,[38729,23747,15325,22628,30195,13765,17262,22528,31104,26939,28297,25607,23621,25377,14421,4426,23048,14336,16539,15243,12507,24799,22953,25916,22735,15149,14548,18454,24933,20385,18744,20729]),(648141,[10710,17904,15957,23437,22537,15162,24947,30073,15932,21473,21925,11686,18773,26587,14866,19483,23235,33129,16044,20161,11459,27949,23442,20378,17751,30953,23399,17343,23226,8797,13565,25858])]
private def n0_4 : LNR := [(679846,[24809,20271,21370,20297,20036,22265,16644,20844,22223,26656,17457,20340,23948,15764,22224,24791,20790,24098,21810,22825,22857,23696,17914,25734,16771,23897,16437,20073,19693,21542,19128,22642]),(676848,[18196,19177,23981,21116,23577,14659,28384,14172,23209,10321,16631,28840,28238,24795,18085,13435,25944,31878,31228,24274,36051,16540,18228,20892,28120,21525,14844,8625,13970,16339,21374,20200]),(658874,[5371,27894,24787,19411,23800,15476,15127,25421,19183,20144,20499,22849,31682,17899,25539,22532,28409,8431,20392,35183,18306,15683,18896,23460,14579,7920,24819,19537,28106,23513,17517,16509]),(650354,[20214,11989,21045,25092,17470,12278,29199,8664,20127,15761,7083,34617,27847,21720,19917,22261,21908,23385,27683,19754,27609,15896,24457,18175,26218,9589,16211,9971,21413,18255,25958,28588]),(680160,[41199,28026,28465,17928,15993,28979,22543,20268,14677,14740,14017,23419,18626,20195,10371,16987,29020,21549,22628,27711,14111,20782,22115,17327,22786,21166,31406,19926,20738,21763,16108,14591]),(676716,[18511,25084,22182,13094,24929,20747,21061,32354,29681,20118,20673,26978,9531,15991,27575,28922,17417,20075,28162,10171,16853,14138,28209,23302,31461,21485,22644,18938,8107,24730,11137,22456]),(706502,[19512,6575,28909,32375,16384,18917,29712,22084,27508,32000,19369,15244,21427,25841,19203,16848,24153,19846,21643,16654,23381,14123,15627,23608,18678,25456,28290,27548,20858,34637,28470,11622]),(676963,[16564,27534,12964,19127,18974,23688,19728,15931,25209,30478,29177,19938,23694,26214,10421,30281,11807,26195,15576,18288,36396,16287,20269,18743,18900,18939,29590,29441,23267,7274,25318,10751]),(632897,[18460,12022,23720,32312,22171,28714,2232,21769,10076,11318,25640,20746,20302,22151,21133,21220,16316,10584,23257,10548,23642,29509,11263,14509,28162,25021,21472,21832,16501,17420,24904,23971]),(681132,[18918,28803,10048,16133,16824,24188,17168,13563,28206,24959,30491,21301,27029,22323,11730,31338,15627,25128,25873,14573,18341,17585,22641,20922,16561,17591,31691,22323,21243,14725,34793,18493])]
private def n0_5 : LNR := [(703905,[23584,21335,20851,24353,23664,25207,18275,18929,25702,21740,21271,21329,21972,20810,20346,21511,19414,24360,19253,27428,22192,24679,20194,23689,21218,16728,21854,22069,21997,23509,16303,28139]),(636253,[9823,28524,25360,24588,28815,14453,17844,17188,15182,24168,23974,15847,32176,13521,28608,21815,21274,7169,24983,30177,11533,12817,19202,24758,19277,13649,22539,19935,22725,16127,14226,13976]),(677296,[7388,26108,29473,18451,20333,14273,10481,27500,16382,28450,20196,22741,32638,16319,26959,18524,25034,14395,24716,33575,20585,17294,21886,24805,16990,14364,23984,24942,26374,18162,19702,14272]),(655853,[8137,17105,14391,25778,17680,19956,29408,31356,14430,16146,19550,17366,19214,25377,16485,17112,20412,28010,16237,21736,9254,30037,21182,27771,18540,26975,30219,18258,24820,13281,16709,22921]),(691973,[33625,28060,24182,15682,17790,29046,22460,19960,14427,13604,16779,26282,29463,24000,6885,24687,28262,19287,24047,24975,12887,18458,28716,10002,21550,26876,24527,24692,22354,28707,14048,15653]),(738953,[20752,25761,29758,15178,23920,31333,29737,25358,18977,26520,19458,15197,16428,30470,31386,20968,15085,25048,33624,19374,27140,32539,24881,14313,21114,15981,11052,22083,32585,19138,25254,18541]),(719697,[21762,18350,30714,20008,30236,17804,24958,15988,17755,16206,33037,29107,14965,12313,25308,23358,19483,13630,17701,19778,26406,29048,22216,21056,18857,35033,28934,23492,22303,16548,24697,28646]),(660011,[20388,24881,9536,19287,17904,24870,18385,14553,28540,28981,25223,22719,22762,21842,13980,33939,14247,27587,16939,16844,30807,16368,20903,15018,16106,15465,32086,23431,21459,6515,28168,10278]),(640915,[23809,11706,19121,29294,18537,27631,9036,28334,19226,12137,18002,15931,28855,20295,26493,23367,20931,16318,16607,12473,22609,24223,13044,13457,27864,21609,12408,25120,14767,17227,27878,22606])]
private def n0_6 : LNR := [(690398,[20326,22824,18935,25035,18873,22565,16325,19629,22885,22503,23572,23614,17423,20916,21532,18779,20499,23227,26282,23931,22190,23739,18774,22314,17475,24637,21027,28422,20922,23383,16809,21031]),(707679,[13604,16522,24897,24317,19050,13148,31340,17921,21860,12864,20405,38606,30701,32511,16558,19584,20199,23962,29935,21814,31533,23081,24418,20907,22083,15033,16840,16050,18348,23691,18946,26951]),(684454,[16668,27598,20331,24215,28194,29768,31839,25810,19400,29079,17514,17850,13834,17819,23641,21979,19998,21201,27197,16267,21530,28869,17779,5306,17291,17863,5161,16747,29723,26815,29527,17641]),(699539,[25756,5332,24914,21985,21224,17663,25009,20724,25570,31309,16249,6309,20438,26369,21394,20828,19073,15367,24565,19704,29179,16177,24805,26712,16451,24364,30217,20640,25266,35084,22622,18240]),(642422,[36765,19099,21551,14468,29741,29469,25242,22240,12769,7222,12424,21104,24291,21702,10997,22521,16393,26165,16401,29522,16258,18544,19412,15376,19991,23092,23890,25288,17614,23442,8531,10898]),(631227,[21650,21615,15038,10843,13990,19582,19370,5805,7264,17045,28671,14130,9869,25598,27390,22453,28283,25491,13984,20455,21895,20826,19623,29191,24556,19020,15919,17474,18970,27744,27073,20410]),(674706,[33250,15289,21564,15678,30017,10163,12536,25419,29338,28374,32811,19848,22922,24706,14831,13977,28669,23696,19712,13457,13129,23667,25147,24203,19820,19302,10482,19545,23103,17119,20617,22315]),(677495,[35526,22865,16364,24529,28622,11732,16933,25195,31509,26431,27390,28867,21546,22150,14141,3013,24561,16761,13580,16661,13749,19787,22828,25826,26930,18429,11943,18367,27722,20500,24140,18898])]
private def n0_7 : LNR := [(700610,[21734,19823,16287,24641,21129,24488,16596,20976,22965,20476,23945,22120,18332,19245,21940,20425,25014,26002,23167,27238,22479,19874,19582,20227,20570,21458,23645,20645,23541,25587,19397,27062]),(664356,[22808,26339,17386,14652,18250,12125,24231,35501,33327,17769,20808,21836,8252,18942,27983,28439,21611,15902,23400,19111,26010,15827,15859,21743,33606,20620,21344,18781,10365,22511,12727,16291]),(684762,[19452,25884,24030,14925,28010,33131,28064,26137,13788,24524,12860,18175,7379,21682,25891,13487,16159,24872,30171,17439,25590,32506,17005,18830,18789,13862,15921,17083,32255,22954,25815,18092]),(640260,[10201,16858,16653,28885,10696,16167,25855,28169,19814,17941,16825,19250,19763,19466,18955,18102,16419,31804,14394,21468,5992,28084,27929,22126,20159,30615,28240,17101,26755,9707,17985,17882]),(625835,[20519,18177,23631,27823,16513,27825,7324,18726,21969,12535,18671,13650,27828,18895,23831,20628,21072,14953,23242,7302,19236,27257,11877,15336,23409,19929,15949,28016,15106,14527,22476,27603]),(610960,[17227,27470,19322,15961,8823,24044,21772,10114,10040,19727,27609,16307,13786,23827,23032,14879,21997,14609,5865,21492,26210,17421,27617,27994,15966,21250,10472,18740,14930,31222,19954,21281]),(741415,[24964,19536,29527,19796,32375,20551,29302,15175,20285,19218,27603,27758,18081,11663,30365,25067,24825,13392,13251,23909,24143,29285,26927,18014,21981,28610,29883,29491,18407,14450,24273,29308])]
private def n0_8 : LNR := [(678533,[20941,19135,22712,22748,22042,24949,19584,19786,24018,22815,20623,21929,22096,18532,20166,24288,20864,23840,14934,23798,24056,22755,18013,24539,19049,17650,18142,23522,23318,23026,13267,21396]),(653202,[18001,18149,26123,26348,16962,11431,29990,9208,23810,15797,20883,31361,29152,21385,15326,12646,21788,23929,31186,18960,32948,21788,19924,18118,19858,19358,18582,7401,15776,15631,15319,26064]),(683041,[10026,22600,24472,16611,28084,15389,9731,22562,16687,27239,23198,20443,28586,26917,23667,23685,25867,9422,29382,40318,14472,15162,16019,23442,21668,17441,24260,24375,22670,18336,21423,18887]),(663574,[35766,21094,22441,13648,21785,26368,17585,24490,7256,17468,13315,27110,24895,13582,7668,27528,26263,22888,28805,21277,12671,15483,22778,18153,20498,29894,23255,21414,24011,24886,15520,13779]),(684637,[19462,25106,23199,16774,19807,23590,18566,29572,33714,27206,15556,25988,5856,18820,28574,29117,16496,15403,27010,16126,17376,14300,27830,25719,34494,21939,24054,14112,10869,21097,11971,24934]),(708749,[22428,28525,14590,20008,21388,31890,19620,15858,29685,26610,26545,19429,24143,23289,12268,30611,19810,27017,20925,16597,26856,18669,26927,25653,20801,16103,29396,19282,17283,9075,33784,13684])]
private def n0_9 : LNR := [(690775,[21055,23734,19849,26185,18344,23019,20208,20365,24927,23627,19419,20448,20681,12879,21124,17827,20266,22451,20758,26044,24121,22186,21025,21386,24320,22436,20989,27783,21843,21529,18591,21356]),(673831,[13561,27597,32113,19152,23894,12059,14523,23490,18767,24332,21243,15123,28266,19568,25447,30075,35408,17239,26417,32133,16914,13382,14744,24224,14208,10674,18073,22802,26822,14570,17139,19872]),(654871,[13738,17834,13174,25711,21239,15584,22632,25997,20594,23268,10237,11321,26672,25120,20346,27269,18712,27892,10819,23490,13076,28588,27979,21200,16972,32927,18866,12710,25557,12938,14548,27861]),(692996,[32723,21789,33631,15448,20127,30655,23512,25859,12094,13372,17496,21017,29026,21830,7479,24069,19270,23545,17454,26271,17270,12724,25724,19416,26989,27685,22919,21558,26389,23624,16044,15987]),(734509,[24517,10365,27153,16101,25777,22467,29106,19854,20822,17466,33002,34495,18621,15931,31629,26645,19733,13517,16857,29178,19000,24208,20125,19770,18261,29462,26345,28355,23014,13704,28938,30091])]
private def n0_10 : LNR := [(672735,[19708,22032,18491,17185,19703,23422,19015,21542,23915,22925,21763,19290,22819,15109,23536,18802,20611,21148,18442,22079,26111,24739,16401,22460,21745,21790,24066,16502,23536,25475,17079,21294]),(743067,[14239,37830,24578,24689,30298,33046,30301,26701,18111,22343,19764,23168,13353,29575,22687,21258,15258,19571,30955,17498,16513,29789,16846,13978,22762,20394,15307,15316,33890,29951,30017,23081]),(707276,[24339,14193,25625,28209,26061,13346,27621,22028,26505,23254,20122,9891,23596,25532,26860,19403,22630,27083,25290,12033,19264,13236,17531,19367,9696,20657,33149,26450,14445,42018,26030,21812]),(625692,[14703,24066,18480,17591,16613,20382,18477,7861,12978,16899,27424,13294,11899,23715,23995,22698,23103,22444,8869,24199,20485,17043,30992,25597,19629,21804,8463,20823,15396,31618,25872,18280])]
private def n0_11 : LNR := [(702338,[23914,19300,20599,29716,20139,24171,19070,20849,24651,21837,22583,21514,15371,20542,18587,22439,23874,23601,20852,28033,21859,19920,22233,20213,21814,19428,21467,23159,21627,23734,20197,25045]),(669046,[21051,13054,24514,22109,21333,17490,32470,15861,25691,9070,18272,29364,28140,25627,22028,15812,19891,30511,32963,25790,31643,16869,19323,21429,22044,15783,14245,8040,13316,12985,20715,21613]),(659598,[34171,25249,28348,11769,15308,24405,20091,25098,9673,16368,16460,21091,26888,17139,6164,19947,14117,22657,25884,31004,18120,23999,25870,14597,22670,25327,25640,24433,14294,26213,14104,12500])]
private def n0_12 : LNR := [(708597,[20726,22969,20163,24606,14532,20929,22111,20263,22968,22560,23980,19913,23513,19503,22041,19854,23922,22572,26894,22860,22438,21948,21978,21739,25930,21947,19648,29901,23894,21200,18786,22309]),(684841,[16318,27804,13148,25811,18303,13999,26058,29607,13400,22263,10593,14298,21181,35369,23372,17979,21781,27600,15598,23915,11063,26553,20138,27216,19049,33889,28363,18494,22221,8360,20995,30103])]
private def n0_13 : LNR := [(697618,[23357,21688,21740,21539,20806,22159,18899,19554,22347,22287,20350,21507,22291,17151,21262,23843,19624,27663,19107,23151,23819,24164,16056,26145,22120,18818,21585,18833,24447,25317,18432,27557])]
private def cN0 : List (List (Nat × List Nat)) := [n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,n0_8,n0_9,n0_10,n0_11,n0_12,n0_13]
private theorem okm_0 : s105Meta cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 16384 32 cN0 = true := by decide
private theorem okc_0_0 : s105Hoist cSh0 cWK0 cBK0 cU0 268435456 21254 14455440512 cN0 0 2 = true := by decide
private theorem okc_0_1 : s105Hoist cSh0 cWK0 cBK0 cU0 268435456 21254 14455440512 cN0 2 3 = true := by decide
private theorem okc_0_2 : s105Hoist cSh0 cWK0 cBK0 cU0 268435456 21254 14455440512 cN0 5 9 = true := by decide
private def cW0 : List (Nat × Nat × Nat) := [(3,1,45),(11,3,6144)]
private def cP1 : List Nat := [0,1,3,4,5,6,7,9,11,12,13,15,16,20]
private def cB1 : List Nat := [0,0,0,0,135,0,0,0,0,135,0,0]
private def cA1 : List Nat := [0,0,0,0,4,0,0,0,0,4,0,0]
private def cWK1 : List Nat := [40000,40000,40000,40000,42700,40000,40000,40000,40000,42700,40000,40000]
private def cBK1 : List Nat := [20000,20000,20000,20000,15000,20000,20000,20000,20000,15000,20000,20000]
private def cSh1 : LNN := [[11,0,1,0,2,3,4,6,8,9,10,7,11,2],[0,11,1,1,6,2,3,5,7,8,9,8,7,3],[1,1,11,0,4,5,6,3,10,11,7,10,9,5],[0,1,0,11,3,4,5,2,9,10,11,11,10,6],[2,6,4,3,11,0,1,0,3,4,5,7,8,7],[3,2,5,4,0,11,0,1,2,3,4,11,7,8],[4,3,6,5,1,0,11,1,6,2,3,10,11,9],[6,5,3,2,0,1,1,11,4,5,6,8,9,11],[8,7,10,9,3,2,6,4,11,0,1,6,2,11],[9,8,11,10,4,3,2,5,0,11,0,5,6,10],[10,9,7,11,5,4,3,6,1,0,11,4,5,9],[7,8,10,11,7,11,10,8,6,5,4,11,0,2],[11,7,9,10,8,7,11,9,2,6,5,0,11,6],[2,3,5,6,7,8,9,11,11,10,9,2,6,11]]
private def cU1 : LU1 := [[(2,8,10,20000),(2,8,10,20000),(2,10,11,20000),(5,11,12,20000),(5,11,12,20000),(2,10,11,20000),(2,8,10,20000),(2,8,10,20000),(6,10,11,20000),(2,10,11,20000),(2,10,11,20000),(6,10,11,20000),(5,11,12,20000),(5,11,12,20000)],[(3,5,7,20000),(2,8,10,20000),(3,8,10,20000),(2,8,10,20000),(3,8,10,20000),(3,5,7,20000),(3,5,7,20000),(3,5,7,20000),(4,8,13,20000),(5,9,13,20000),(6,10,13,20000),(4,8,13,20000),(6,10,13,20000),(5,9,13,20000),(7,9,11,20000),(7,9,11,20000),(2,8,10,20000),(2,8,10,20000),(4,8,13,20000),(2,10,12,20000),(2,10,12,20000),(4,8,13,20000),(5,9,13,20000),(7,9,11,20000),(7,9,11,20000),(5,9,13,20000)],[(4,10,11,20000),(4,10,11,20000)],[(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(5,10,11,20000),(5,10,11,20000)],[],[(7,11,13,20000),(7,11,13,20000),(7,11,13,20000),(7,11,13,20000)],[(9,11,13,20000),(9,11,13,20000),(9,11,13,20000),(9,11,13,20000)],[],[],[],[],[],[],[]]
private def n1_0 : LNR := [(596984,[19498,17453,19295,16721,22333,19005,14892,13859,20512,15451,18912,17092,22072,20599,18109,17247,21589,24003,14039,19186,23270,16725,16147,19442,18088,22275,19711,23215,14321,17922,16117,17884]),(524328,[23263,10255,12124,17258,10158,25728,13580,20661,24802,15423,15944,15586,10422,10393,20481,15472,4939,9440,17932,26798,27699,15263,21107,17889,6730,25456,21074,13237,19841,9092,8585,17696]),(622408,[18927,14336,27509,14057,18670,18316,20857,9330,18253,16490,15078,22184,17180,24254,28655,14755,21663,23012,21016,25504,19156,30988,25176,19878,18023,20018,12407,6446,29880,23296,19687,7407]),(532169,[21075,14316,13167,16769,9698,28247,16715,22162,23392,10798,10287,14546,11166,18765,20760,14138,14793,5145,9926,27498,23951,19931,15994,17735,8684,19531,22077,11412,17925,11260,11925,28381]),(585485,[16278,21090,14871,21316,9147,16405,20148,9969,21217,18135,17197,20671,36401,5843,19043,18849,21924,13540,13247,18623,11671,15010,20500,7390,22620,19686,30311,16001,24498,22292,22565,19027]),(590749,[15790,28390,10279,19373,27782,22809,15130,19481,27586,21236,24755,3850,18291,23163,11429,25713,19579,13580,23386,31202,14023,18380,13230,15640,24541,5915,11393,17003,20718,21833,10556,14713]),(567545,[11865,20423,21989,28381,19781,5514,23686,12358,16299,21251,12396,20141,8664,16708,27864,12470,23009,11510,18419,22133,13898,17658,27626,17197,23214,15416,17226,27738,5735,10555,15445,20976]),(571793,[14821,18283,17287,12681,16440,24181,32587,24428,24958,18685,13350,19570,12030,9357,11513,17228,8530,32411,14409,18068,18169,22603,12499,12116,21853,17359,13216,21632,14372,15576,27814,13767]),(646471,[10791,17198,23703,22906,14756,22177,21607,22841,8864,32726,24769,17244,6794,21072,18061,28635,22401,20017,16040,21486,27985,11494,15380,23183,21581,20159,31890,20806,23355,20501,20913,15136]),(576839,[20849,16850,16944,13880,11161,12807,16530,25741,20839,27370,11346,18992,29307,28015,9487,17385,9149,15139,18010,12152,14581,21916,22349,32542,20398,14337,21293,19084,9713,23480,15145,10048]),(548452,[9770,19148,10726,19436,22879,18068,9164,15843,15475,9513,24014,19898,14424,18944,25624,21373,19231,18658,20084,11890,13720,15050,16100,21425,2006,11502,18375,11562,11179,29153,35310,18908]),(556670,[14339,16553,17106,7196,11356,5766,17479,31943,10586,6076,26987,20671,19375,15293,18639,15233,23914,14958,17267,20042,15737,10938,14992,23134,26370,23106,10015,23079,27249,17660,15447,18164]),(582967,[25158,8242,24275,32151,18030,28725,11184,19626,16830,16688,16540,16427,19378,20173,13950,16764,24764,20453,26759,4711,17913,11353,22896,14917,23786,10340,10673,16635,21294,11475,17668,23189]),(589266,[23438,24014,12905,27935,5963,13154,19409,15662,20034,17945,18906,19398,31069,14164,23951,18282,21624,19613,13609,14794,11319,22656,11593,2424,22413,21416,31513,13696,23548,20810,16237,15772])]
private def n1_1 : LNR := [(588360,[18096,19694,18745,21911,21678,17844,21169,15856,20428,18221,21038,18237,22901,20147,14808,17167,20962,18698,17598,20997,20188,11814,18390,16403,15679,21823,17775,14261,14184,19847,19389,12412]),(612930,[13890,16204,24858,13212,17083,23212,17135,7541,16713,21073,18195,23056,20395,17600,24672,16600,21618,20163,13110,24800,19508,33613,28341,23750,23661,17278,7495,8357,29481,19045,23588,7683]),(601663,[10285,17807,27782,16989,13178,19374,11398,4205,20156,18485,11086,24495,16461,23450,21747,15710,15612,23277,21066,23155,21375,32875,26165,19637,22178,22891,11034,10699,31478,23122,18994,5497]),(594292,[14821,13822,10735,17490,18303,20167,32176,25551,26976,20349,16123,26837,12129,16781,6126,25469,17746,34632,8139,14113,17016,24881,13047,12020,20706,17258,12810,20307,17531,12910,25421,21900]),(575390,[18548,23808,14059,21696,14288,14637,18783,12495,23309,14143,7618,18875,24654,11436,25075,19375,19039,10824,8684,10520,10443,18432,13254,5342,32321,22143,36698,18057,20472,27191,19795,19376]),(612812,[23051,23034,6061,14010,20503,30385,18206,12332,24691,23672,24535,11473,18019,19774,16471,15936,20903,20671,25382,29603,1837,16110,13846,26411,20167,11492,18412,28936,21711,23068,13757,18353]),(600546,[16281,31879,23201,16643,28170,19402,14945,19794,11825,27019,24909,19912,18048,7272,12880,16633,21357,10612,25735,11998,13633,29123,18302,16697,15123,28356,19150,9664,12377,8327,20122,31157]),(572975,[14536,21428,13971,11907,10873,5828,21160,28569,8377,6880,26320,27241,21440,20656,13186,6113,18486,17408,21456,22205,21438,10837,15360,24111,26086,20267,9920,19180,26230,21871,13376,26259]),(623857,[19364,25135,32655,14539,12856,22507,22898,23321,10538,31315,23055,16418,8280,22464,16995,24429,22323,14323,9542,17206,33936,13342,11982,16053,14870,7099,29336,23436,21632,27062,17161,17785]),(602237,[19010,10143,22138,14551,15009,10992,18436,26130,19955,20222,9652,10935,36734,29270,12099,22228,19001,15264,22875,12641,15325,29064,22230,33661,14674,14787,28087,22972,9538,15149,15487,13978]),(633908,[17022,29610,32036,24278,12832,19002,20888,22209,11647,28854,18182,16216,11371,21320,21932,28117,13843,23293,16166,16471,30145,11094,10534,24179,17143,14515,27556,19845,24324,17187,15498,16599]),(559009,[20161,16701,9687,11405,14438,9258,21493,26917,4662,8979,21269,16886,15641,20346,18530,12765,25341,11373,25629,16825,23127,14854,7612,19365,28523,29249,8299,25007,26479,16381,20268,11539]),(663720,[22788,31288,6691,17887,23954,29912,13191,17372,29478,17617,24345,20666,18861,30157,21144,29184,23250,16875,29895,29079,7080,15815,18001,19507,22058,10045,16076,28347,23147,16422,13333,20255])]
private def n1_2 : LNR := [(588836,[18023,18589,17901,17625,25109,19074,18403,18487,15818,16825,18791,19489,24259,17489,20696,18470,21055,21578,13882,18096,24675,16436,15683,17038,16066,18873,16659,20608,14130,19458,14353,15198]),(551803,[22584,13712,12838,20503,15489,26508,12693,23464,23235,6864,12929,20375,12402,14091,22990,15230,10546,9063,15991,26039,28514,25411,15117,24090,14317,15028,23867,12890,18431,1982,13125,21485]),(560431,[13925,19507,19891,26286,19020,2620,23283,12339,19723,24405,12136,18997,8700,13301,26039,10183,22417,14809,18870,24827,14727,18566,22329,18691,16274,13148,11127,27864,7984,15545,16274,26624]),(607020,[21778,26605,31502,16416,32006,18433,20591,17081,16144,24111,26581,19873,19019,16919,8634,8951,7011,12879,13877,16148,10070,19769,20293,22629,17772,31379,22973,13330,16653,15843,15679,26071]),(618313,[10647,16882,21262,9959,17753,23821,31132,29878,31869,18471,17692,21455,14153,10422,16134,22063,13969,31631,18295,18086,17843,20172,19319,9033,19383,19308,16168,23712,17051,12988,29966,17796]),(588293,[18558,20891,10370,13982,26111,31191,14013,14580,20584,22419,21313,13689,18341,21167,16554,23830,16410,10014,28076,27785,3332,20717,14028,16923,21517,11007,17608,30214,19628,22958,9168,11315]),(553372,[12565,17693,15810,19500,16814,19318,7043,13333,14910,10383,27605,11985,15330,14302,24119,18798,17669,22323,24949,12512,15072,15318,15401,22596,3671,14544,18206,15662,12994,25913,34559,22475]),(567372,[21055,5923,24255,24253,22290,25019,12051,16756,14963,18615,12953,26416,17010,20140,7850,15903,25275,24950,26750,9032,12497,3887,28236,12530,16375,13913,19424,15817,23922,14881,11857,22574]),(553658,[9288,14981,13848,18311,8034,8405,20783,29577,3352,12291,26252,19596,15137,22206,11722,14257,21050,15402,18819,23246,17086,9703,8445,23771,27446,28391,11461,21015,27632,18578,17500,16073]),(564455,[15640,17825,6872,21044,22413,15451,9989,16526,17379,14585,31151,15836,10683,22452,22664,17110,11109,22072,18983,10105,18158,15358,22385,21500,10222,13982,17936,11027,10152,28637,33430,21779]),(568118,[18147,19942,18336,11311,7923,12495,20152,22976,21528,21555,7461,10192,30646,29799,14938,19436,13988,18442,22944,5926,16235,22325,21605,29409,17378,18582,21355,16664,9335,20504,12071,14518]),(623340,[31877,27914,20995,15386,32899,15394,19291,24476,13874,27266,20959,16817,17135,8135,16489,20681,17101,11835,17111,14456,10360,20518,20943,23857,18073,33136,20470,10210,19740,13526,21474,20942])]
private def n1_3 : LNR := [(573206,[22868,13794,19877,15344,22283,16705,16003,12692,17003,19616,16918,16074,16649,16119,17315,22516,17690,20226,16862,20175,21332,17556,13867,17198,20086,21250,18241,20807,12982,20330,15355,17473]),(608364,[15461,21263,10646,14040,25719,32676,20470,15628,21133,22309,26673,14449,18398,26750,15771,15061,21261,10006,28988,31415,6330,18748,15031,12251,21450,10017,19814,25719,18366,23441,15399,13681]),(615252,[10071,23161,18739,23442,18584,5536,22578,20124,18401,29668,15286,21336,15721,10191,30268,15879,26017,13727,23971,24738,21092,18289,30463,17612,22403,16247,10457,24540,6060,14173,17938,28540]),(581505,[21182,33654,25849,16262,34177,17333,20938,14998,14840,21692,23012,16079,17327,11905,8978,14206,16637,9592,19242,8587,12005,21826,17818,21581,16172,27903,20676,8529,20447,7424,19750,20884]),(615069,[17850,20935,12490,25983,14015,12238,21733,11983,28740,19209,16307,24329,33385,11180,21195,21824,17124,14697,16883,15933,14679,13866,13970,7123,29371,19845,34092,13155,24108,26095,19732,21000]),(595192,[16137,12058,19257,11557,12429,11563,20477,22297,20384,21696,12905,22045,29907,27940,11289,23102,19765,17272,26251,11631,15774,23906,24633,33005,11726,16869,26353,19519,10055,18022,12725,12643]),(604393,[11084,16311,19698,24195,27506,17907,11787,23871,20473,9188,25303,17347,14824,20641,29489,21784,20553,23134,13603,16482,12486,14149,15056,28778,14089,15127,19940,6023,8509,31840,30174,23042]),(553165,[24371,10277,18408,23640,22630,25647,13773,23409,13263,18260,11030,21390,14372,18184,12791,10258,26967,26467,25015,6016,18718,9199,23292,10020,20725,8215,15177,11051,23414,17957,7403,21826]),(558111,[22330,1700,22969,23100,21077,26031,17423,20148,15518,17009,21600,15130,18445,19049,18201,16567,24321,18859,17562,611,13475,15690,28792,9914,17564,12780,13586,20538,24791,12296,9434,21601]),(548861,[13108,20825,14924,25956,16138,17081,5761,19747,16011,12336,25751,15257,14531,12512,23790,16298,11362,22004,19037,10231,17499,17575,13019,23866,4246,13834,13983,17308,11902,33942,27401,21626]),(596209,[22657,17591,15588,20852,13830,25832,34354,24905,18969,17132,9768,18049,17441,21475,10256,21032,10242,28544,12932,19630,14184,23038,16588,12225,17669,19512,6454,21766,14691,19321,33851,15831])]
private def n1_4 : LNR := [(608316,[16120,16380,19633,18452,25003,17766,15059,14844,19474,19869,16388,20364,22795,21004,18619,18215,17269,21442,20549,18148,24102,17228,15429,17746,14696,23581,20095,23536,19419,17872,18885,18334]),(558570,[14865,12542,8629,16253,12372,28946,13303,20003,23385,10240,16029,15566,11902,15982,20325,21181,12683,10439,11862,29742,24432,19388,22877,22740,13412,27512,26664,11490,16812,8287,14127,24580]),(610171,[16258,16360,21140,20530,16512,19578,17943,13200,17318,23689,13368,19894,13352,19288,25385,15511,21192,24757,14566,20589,16317,30932,23640,24973,21698,24356,13149,9310,31784,24761,16509,2312]),(577988,[24103,15707,6065,18808,11818,28035,11894,27430,23666,16940,12448,24319,16676,16260,24132,15914,16120,9896,13565,27953,24369,12710,20570,26809,9788,23533,20480,11834,17419,8976,17771,21980]),(652689,[25112,27772,13244,17391,20173,29556,16421,13132,29185,19583,27041,16855,20024,28884,18398,27711,18718,19225,28154,26943,6796,18745,13257,22700,24380,10172,13118,27196,22478,17721,12859,19745]),(603943,[12554,16799,20090,27178,20187,5695,26570,18203,21002,23593,16967,13482,14035,16657,29337,17701,19056,14751,17023,23569,15578,17870,31481,16042,19047,20226,10022,28170,11502,19637,9488,30431]),(609319,[27416,35743,22995,18372,31855,15615,18662,21082,13315,20398,26760,18970,13340,14923,10577,9772,13620,13845,17465,11377,12326,23583,24046,21187,13533,28292,23483,11793,17333,17227,17958,22456]),(541966,[17472,17394,15557,10394,6027,6589,20852,20997,3435,10546,24607,17912,19467,24016,17019,12534,15057,16751,28145,22477,20507,9303,10601,13432,26034,26444,10102,16572,27930,12796,19825,21172]),(635675,[21300,26209,26950,16455,9565,20941,19541,18721,11405,30020,24381,18590,9717,20463,20020,29917,22252,17404,13351,19967,33589,13734,18636,18646,18600,13263,26842,20499,18239,21323,19033,16102]),(576231,[17091,19172,15461,14826,12180,9218,20423,22955,10433,3365,24390,18000,20391,20459,9512,7145,19822,14084,20022,22706,26660,14060,12201,25181,29590,18922,11350,24672,30005,20857,20875,20203])]
private def n1_5 : LNR := [(599180,[18624,18035,15735,13775,23609,19203,18253,18536,16641,18334,15900,16995,21402,20250,22797,15863,13234,21489,22011,16554,24728,14060,19106,17418,17694,18101,19116,21337,21844,20244,18514,19778]),(544150,[17465,15983,7172,17721,8577,28481,8153,25288,20254,16235,15736,13624,13944,19143,19813,15066,17723,12940,13357,29097,24367,18876,24161,15051,8026,27233,23602,12638,13550,10174,10951,19749]),(596013,[15841,20829,23124,18176,17939,17143,11764,8464,15975,17478,7717,26214,15966,22762,21380,11835,21875,22521,17303,23069,20179,34376,23488,18399,21846,19696,10442,7202,31445,22007,22296,7262]),(620439,[20945,16159,8898,31164,12968,16515,27388,16664,24246,21480,20379,24807,34649,8847,23879,18438,19665,14257,14572,16101,16067,20902,11683,9606,18776,19982,28856,15735,25717,27757,16030,17307]),(640016,[23869,27821,5625,18013,24425,25815,12788,20701,24197,22609,22433,15911,17754,24446,15184,25721,22367,15629,27372,29611,4402,21663,15813,21023,21611,9303,14450,25655,25707,20107,19013,18978]),(595642,[15801,14089,19360,28015,21691,6590,28417,11223,16820,18231,18970,20224,10675,20828,29141,14961,20365,11659,24823,22345,17101,20915,30836,14347,20980,16382,15198,28850,8836,9600,16356,22013]),(577357,[24388,2317,27197,27271,14440,33464,12321,17230,18802,19557,15148,17698,18286,16293,10606,16899,29004,22997,28407,4258,15529,8607,22154,14314,24931,11976,11110,15556,20648,15675,14595,25679]),(532527,[19685,11798,17909,13316,9625,877,19459,23306,11219,8700,26549,19335,15614,15855,14353,15677,21525,18068,18294,23089,15088,8794,10977,21559,19566,19399,12022,19317,33625,13369,18628,15930]),(620477,[19752,25376,33102,13098,10955,22868,24408,17578,10540,27805,27781,19317,9391,22510,19141,26450,26366,12585,14703,17637,33280,16232,9526,14419,12775,11150,25487,21148,19428,23065,17290,15314])]
private def n1_6 : LNR := [(614683,[20769,17697,16994,18270,23954,16019,15430,18445,19684,22230,16458,21730,24358,19036,21148,17694,16702,19921,21244,20970,25328,14312,16037,20076,18935,21441,16806,20436,18248,17271,19874,17166]),(648728,[10961,14831,23761,16273,23945,23398,22405,14017,18059,15903,14562,24439,16566,27289,28421,16123,27066,25457,14723,25712,17501,28277,23579,24743,24224,21304,14855,2248,22261,31850,18377,15598]),(584856,[15420,18327,19915,15179,17141,19506,30082,30325,23166,17403,8161,24190,13027,15721,11655,26403,11253,31644,18958,20503,13541,21852,11876,8129,14268,17828,11225,21374,15569,13849,29333,18033]),(612408,[22219,21663,16234,25712,9307,10690,20075,13093,24856,16515,20825,17111,35175,11171,20147,17125,22426,19877,18932,17856,15593,23733,12174,3578,22442,18346,32263,12075,22958,26773,16685,24779]),(604829,[16810,30283,11446,15836,24988,27943,13840,17052,24866,14222,23523,18844,19926,23285,22006,27847,18742,17164,20365,25099,5450,16787,14904,22387,22937,5874,12445,27161,23878,16759,6390,15770]),(549034,[11899,21587,10698,22928,21005,11848,8635,16238,21461,12523,25580,16952,11717,18354,20374,20250,19328,17459,22076,7658,19427,13510,19074,19989,1583,12098,18384,10971,13057,29134,35392,17845]),(557208,[29511,5314,25966,20940,22820,26891,12400,25282,10663,19121,14352,16907,19780,18716,18360,18695,23891,16780,20702,8433,15394,11800,23401,6853,22923,6430,11836,12388,19352,15900,16097,19310]),(555958,[19415,11121,16982,7130,13378,10997,21527,19622,14570,16947,9448,17596,25274,25570,11666,26512,15828,14315,26551,9800,19158,29310,19216,29312,17275,12474,25794,15785,5867,17162,12562,17794])]
private def n1_7 : LNR := [(604268,[18752,15922,19549,17872,20790,18653,14633,16507,18441,19929,19846,13283,21680,19425,20516,13606,20685,25467,16902,20225,20393,17764,17612,16613,15729,22745,21676,23989,19666,16759,18639,20000]),(587099,[13094,18723,23218,30058,20796,2113,26362,16864,22889,20402,11665,14593,13779,15224,28369,18050,19410,12611,17736,23086,17322,15994,27883,19869,15247,13781,9194,25428,14323,17119,14478,27419]),(592527,[18380,34440,28582,21688,26477,19022,22160,17884,16027,20993,23623,14824,14422,14091,14653,17093,12086,15096,20891,6646,12990,21355,13922,22463,16301,30813,20292,10113,22120,6040,15449,21591]),(620696,[18374,20566,17431,17589,15202,27020,32235,28493,28619,9729,13086,22721,14166,12279,6596,20390,14980,34087,19397,18237,19435,26618,16065,14178,16412,20096,13989,26212,12810,22630,23113,17941]),(626819,[21778,27245,31855,14169,12123,21376,24386,19577,9945,28581,24157,19807,6427,23881,22444,27590,23674,13821,9086,19441,31768,13816,12835,16185,15302,8718,26770,22946,22383,20914,17157,16662]),(560889,[22260,17372,22084,9989,8234,10464,17503,20608,20006,19815,13174,11570,27290,29769,11454,17501,18261,16221,16425,11837,13651,23821,23047,29446,22387,16597,22881,18532,3442,16502,14809,13937]),(569548,[22804,2663,25788,25669,16786,30712,15037,15940,14038,16153,16283,19673,15193,18852,13682,17670,22124,19671,26971,5755,18226,7114,26437,11991,27695,17196,13220,13358,18242,18677,11788,24140])]
private def n1_8 : LNR := [(588547,[24502,16624,17475,16167,22696,17176,15892,17288,14973,19258,19315,17121,23581,17966,19415,18295,15221,22852,11474,20563,21033,15516,19977,18473,18241,17836,18206,22590,16421,16499,19217,16684]),(562936,[28511,14170,13500,21448,12733,24333,13270,23130,25657,12514,11395,20703,11394,23330,21743,13302,16997,2561,15361,27577,25673,20049,16652,18067,10338,22971,19822,12921,14819,8005,20585,19405]),(593296,[12181,14732,30373,17982,16993,22074,17068,6296,14414,17769,14008,18451,19239,20242,25961,12806,15059,25891,19788,28955,17892,29662,25163,19092,19715,19762,12845,4878,27609,23101,17592,5703]),(586808,[15534,23429,17347,18822,17768,24753,28987,31712,24647,14875,10248,23162,13107,17064,9391,17734,10779,24421,15380,14595,16919,24072,14845,7148,16350,19279,11872,28081,16962,17676,30885,8964]),(588860,[22015,19061,7751,23354,14906,15732,24871,9429,18921,10922,16351,23070,25481,6195,19193,21143,23683,15133,14940,14228,14988,20806,16916,9990,27409,18271,36070,15269,20092,26705,18417,17548]),(521165,[18894,6547,14315,23041,21231,23189,13220,16985,19331,21145,15992,20706,10766,21834,10495,15263,27253,22339,12481,2686,17392,12193,22789,8580,22345,10086,10791,11206,22825,14697,7977,22571])]
private def n1_9 : LNR := [(588034,[19981,19000,17674,15662,20856,18257,17497,15312,12988,15584,13942,16677,22930,21736,21648,18671,16533,23018,13953,18179,19089,17899,17113,18254,18052,18404,19156,23719,19472,13912,22089,20777]),(550923,[23270,18481,10691,15304,7892,28241,9548,26414,26673,11280,10920,17141,13933,15986,25270,18899,16267,11218,14549,27430,25839,10123,20926,17039,14954,28710,19337,9746,12811,7878,12864,21289]),(592922,[19759,30377,20340,10735,30103,22835,23868,13793,9738,17854,19456,20433,16068,8493,12059,21793,19013,12069,28010,6823,16349,31992,14727,22956,21395,25977,21380,9109,12731,10609,14759,27319]),(598982,[17061,12154,22147,14836,17708,21277,29586,23876,28379,12788,18981,23108,13354,8688,10942,22955,10732,31274,19517,22329,20181,25365,17617,11613,22412,17650,13231,22745,10980,15309,28071,12116]),(524738,[9007,18376,9952,21031,24918,15675,8035,14025,18155,10815,25919,15004,9215,18479,24651,18870,13248,15152,20070,6512,16106,14393,18196,16832,9236,14230,20914,14048,12126,27305,32392,11851])]
private def n1_10 : LNR := [(591789,[22568,16259,17918,14561,20158,15255,13649,16554,20490,21561,17741,16248,17133,20503,18866,18567,16039,18162,16965,16759,24028,20644,16449,17146,17256,19660,12870,23477,22352,20905,19664,21382]),(577538,[12260,14901,18819,24271,20228,3984,24923,11254,18792,26927,11941,20643,12161,7796,30118,14353,22513,17636,18968,27776,15600,14958,27029,18427,19168,15175,16756,28877,6607,9548,16853,28276]),(603140,[19986,28069,27420,10089,25750,22947,23005,14851,15633,22606,30567,20645,20754,9565,14287,15601,12727,14964,13056,10239,12501,22114,22858,23710,19847,30724,14108,7677,17344,13345,18450,27701]),(561697,[16344,13526,15999,2385,12286,13910,22123,19098,24355,24228,14566,11261,30324,22300,15053,17835,22294,17144,23962,7754,17265,19669,18281,33007,20192,11671,22685,15668,8750,14207,20507,13048])]
private def n1_11 : LNR := [(568139,[20946,18292,19441,22210,19510,17696,15350,12798,16025,16215,20830,19525,20512,17002,15583,19311,18048,18520,15645,20312,19507,17802,17301,17576,18806,21364,16183,19466,13131,19010,14679,9543]),(553576,[17369,11616,10197,21710,18590,25508,13247,23631,30255,11266,16004,5857,15853,17041,14249,18686,14167,6470,11887,33456,28552,19052,16327,21040,16243,18440,21614,8819,19075,10019,13148,24188]),(621110,[21445,18497,19070,27906,14794,8710,20520,15526,25296,16578,17077,21309,28825,14057,16391,16494,13395,18696,14911,19962,13133,23559,16711,5734,23313,17464,35919,15335,25745,32440,15223,27075])]
private def n1_12 : LNR := [(587451,[15551,15665,19165,17052,25560,15872,13767,13792,17579,19240,16452,18747,21980,21596,18051,19571,14571,20859,15568,17840,21191,15649,16798,16230,18787,21220,20790,23623,19381,16601,19539,19164]),(629829,[8959,18035,24653,19241,19131,23243,26725,36478,25081,13864,13343,25094,11760,16604,8741,23056,18396,32427,16490,19949,12142,23034,16423,13406,19540,22315,18890,24230,15561,18749,27295,16974])]
private def n1_13 : LNR := [(576875,[17677,17615,20558,17990,19696,18981,13193,14711,16234,19600,16448,19924,21891,13008,20837,18588,17036,22077,15293,17858,17747,18900,13120,20898,16793,18060,14558,25130,16302,18963,16216,20973])]
private def cN1 : List (List (Nat × List Nat)) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10,n1_11,n1_12,n1_13]
private theorem okm_1 : s105Meta cP1 cB1 cA1 cSh1 cWK1 cBK1 cU1 16384 32 cN1 = true := by decide
private theorem okc_1_0 : s105Hoist cSh1 cWK1 cBK1 cU1 268435456 18367 10795094048 cN1 0 2 = true := by decide
private theorem okc_1_1 : s105Hoist cSh1 cWK1 cBK1 cU1 268435456 18367 10795094048 cN1 2 3 = true := by decide
private theorem okc_1_2 : s105Hoist cSh1 cWK1 cBK1 cU1 268435456 18367 10795094048 cN1 5 9 = true := by decide
private def cW1 : List (Nat × Nat × Nat) := [(4,3,13051),(9,3,7306)]
private def cP2 : List Nat := [1,2,3,4,5,6,7,8,10,11,13,15,16,20]
private def cSh2 : LNN := [[11,0,1,1,6,2,3,4,11,7,9,8,7,3],[0,11,0,1,5,6,2,3,10,11,8,9,8,4],[1,0,11,0,4,5,6,2,9,10,7,10,9,5],[1,1,0,11,3,4,5,6,8,9,11,11,10,6],[6,5,4,3,11,0,1,1,2,3,5,7,8,7],[2,6,5,4,0,11,0,1,6,2,4,11,7,8],[3,2,6,5,1,0,11,0,5,6,3,10,11,9],[4,3,2,6,1,1,0,11,4,5,2,9,10,10],[11,10,9,8,2,6,5,4,11,0,1,2,3,7],[7,11,10,9,3,2,6,5,0,11,1,6,2,11],[9,8,7,11,5,4,3,2,1,1,11,4,5,9],[8,9,10,11,7,11,10,9,2,6,4,11,0,2],[7,8,9,10,8,7,11,10,3,2,5,0,11,6],[3,4,5,6,7,8,9,10,7,11,9,2,6,11]]
private def cU2 : LU1 := [[(1,6,7,20000),(1,11,12,20000),(1,11,12,20000),(1,6,7,20000),(2,9,10,20000),(2,9,10,20000),(5,11,13,20000),(5,11,13,20000),(1,6,7,20000),(1,6,7,20000),(1,7,13,20000),(6,10,13,20000),(6,8,12,20000),(6,8,12,20000),(6,10,13,20000),(1,7,13,20000),(1,7,13,20000),(1,7,13,20000),(2,9,10,20000),(2,9,10,20000),(8,9,13,20000),(8,9,13,20000),(1,11,12,20000),(1,11,12,20000),(5,11,13,20000),(1,10,11,20000),(3,8,11,20000),(3,8,11,20000),(1,10,11,20000),(5,11,13,20000),(6,10,13,20000),(1,10,11,20000),(1,10,11,20000),(6,10,13,20000),(6,8,12,20000),(8,9,13,20000),(3,8,11,20000),(8,9,13,20000),(3,8,11,20000),(6,8,12,20000)],[(3,8,10,20000),(3,8,10,20000),(7,8,12,20000),(7,8,12,20000),(5,10,13,20000),(7,8,13,20000),(7,8,13,20000),(5,10,13,20000),(4,10,12,20000),(4,10,12,20000),(3,8,10,20000),(3,8,10,20000),(5,10,13,20000),(4,10,12,20000),(3,8,12,20000),(3,8,12,20000),(4,10,12,20000),(5,10,13,20000),(7,8,12,20000),(7,8,13,20000),(3,8,12,20000),(3,8,12,20000),(7,8,13,20000),(7,8,12,20000)],[(3,4,5,20000),(3,4,5,20000),(3,4,5,20000),(3,4,5,20000),(4,10,11,20000),(4,10,11,20000),(7,9,13,20000),(7,9,13,20000),(4,10,11,20000),(4,10,11,20000),(7,9,13,20000),(7,9,13,20000)],[(4,8,12,20000),(4,8,12,20000),(5,10,11,20000),(5,10,11,20000),(6,10,12,20000),(6,10,12,20000),(4,8,12,20000),(4,8,12,20000),(6,11,12,20000),(6,11,12,20000),(5,10,11,20000),(6,10,12,20000),(6,11,12,20000),(6,11,12,20000),(6,10,12,20000),(5,10,11,20000)],[(5,11,12,20000),(5,11,12,20000),(5,11,12,20000),(5,11,12,20000)],[],[],[],[],[],[],[],[],[]]
private def n2_0 : LNR := [(69051,[2796,2120,2802,2801,2529,2573,2194,3032,2908,2300,2032,2994,2223,2526,2467,3146,3598,3351,2888,2558,3038,2620,2237,2548,2279,2491]),(65463,[3527,2426,3631,3498,3723,903,2547,1048,3379,2161,2900,2966,2877,3562,860,3194,1583,1581,2385,1123,3231,2451,2825,2865,2314,1903]),(59917,[2700,912,1810,3270,2225,3567,2221,1882,1318,2342,2867,1233,2801,3148,3279,2986,3570,1344,1577,1887,1712,2250,2322,874,3034,2786]),(60995,[2433,580,2097,3860,1615,3726,1977,2070,2161,2999,3108,1030,2436,2922,3510,2671,2820,1563,2239,2366,1994,1579,3051,1261,1938,2989]),(64554,[1558,2987,1631,1498,2103,1576,2432,1491,2770,2243,2357,1914,1644,1788,2360,4402,2350,2180,3248,4062,1917,2382,2571,3976,2922,4192]),(72629,[979,3875,2982,2535,3152,2475,3749,2919,3061,4303,1409,1858,3279,3459,3978,3654,2797,2257,2534,2630,4142,1485,2533,2288,2684,1612]),(65113,[1822,1679,3466,414,2734,3304,2484,2748,3025,3370,3118,2893,2022,2110,1170,2201,2287,3162,1303,3320,2762,2720,3179,2183,4249,1388]),(71810,[5070,3104,1815,2322,2252,3114,3780,4253,2898,3213,3147,1480,2285,2450,2976,3590,1461,3487,1949,2304,2159,2743,1835,3162,2465,2496]),(73210,[2405,1602,2305,3053,2000,2391,3253,2982,2246,3331,1875,2494,4028,4312,1974,1738,2241,4216,4736,2252,1211,2643,3134,3899,3873,3016]),(70269,[3015,3882,2584,1888,1926,3039,2116,1994,2004,3721,3497,4836,4084,3352,2833,2364,3749,2418,2194,3108,1288,2453,1610,2437,1275,2602]),(73096,[2482,3433,2943,3544,2927,3026,3146,3668,557,1335,3470,2301,2951,1443,2420,2931,3668,2472,2254,3035,2881,3177,4882,4290,2532,1328]),(69987,[2836,3487,3209,3347,4227,1989,1952,2733,2333,2027,4193,1711,1394,2923,3660,293,3370,3062,2834,3189,2998,1671,1076,2476,3598,3399]),(71774,[3155,3012,2247,2754,1747,2755,3618,1461,3504,3393,3932,4379,4235,2337,2382,1702,3821,2515,1591,3429,2690,2094,1702,2851,1122,3346]),(64221,[2392,2413,4556,1896,1798,2740,1933,2785,3270,4057,1771,2564,1937,2064,1247,1539,2056,2445,972,3754,2034,3691,2581,2360,3830,1536])]
private def n2_1 : LNR := [(71872,[2871,2104,2365,2500,2764,3366,3081,2951,3178,2814,2499,3129,2309,2475,2148,3103,3168,2376,2955,2433,3279,2657,2622,2514,2931,3280]),(67009,[3231,2637,3198,3502,3823,1637,2263,1233,4183,2405,3141,3283,1875,2894,1770,3157,2059,2468,2368,869,1804,2282,3908,2863,2540,1616]),(61384,[2166,1167,2251,4171,1428,3171,1849,2197,1025,2118,3140,1575,1973,3272,3345,3543,2913,2536,1185,1763,2220,2421,2278,1253,3109,3315]),(71116,[2975,2048,4198,2623,3173,2900,2426,2838,2535,1303,2017,4056,2779,2028,4191,2379,1057,3143,2950,3942,2729,1966,3601,1717,1752,3790]),(68446,[1718,2920,1442,1855,2582,1548,2046,1589,3315,1696,2859,2349,2735,2453,3000,4283,2758,1957,3127,4413,1691,3050,2330,3826,3466,3438]),(71184,[873,3937,3016,2879,2954,3174,4139,3356,3295,3899,1517,1755,2671,3188,3856,3573,2594,2579,2519,2291,2802,1379,2565,2738,2099,1536]),(64787,[2100,1958,3917,1178,2073,3015,1865,2189,2379,3847,2455,2832,1459,2242,1594,2101,2507,3787,1148,3711,2834,3346,2745,2410,3708,1387]),(62502,[2415,3792,841,2171,1975,3384,1599,1792,2812,1889,1855,2039,2955,2016,2929,1292,1903,3358,2716,885,4131,3615,2945,2280,2320,2593]),(68960,[3000,1527,2548,2740,2543,1865,3092,2723,1856,3629,1084,2081,4019,3102,1837,1807,2995,4013,4402,2022,1312,2375,3083,3331,3164,2810]),(72256,[3139,3831,4376,2832,3822,2176,2365,2503,2629,2161,3978,1283,2005,2359,3018,1046,4027,2764,3516,2744,3248,1799,775,2548,3645,3667]),(73660,[3009,3176,2385,4309,2831,2880,3173,3260,1846,1284,3214,2281,4174,1603,1695,2452,4081,2112,1791,3996,3431,3095,3922,3725,2332,1603]),(70062,[3146,3740,2481,3081,4591,2641,2672,3021,2064,3008,3812,2345,1119,2506,2963,632,2848,2377,3738,3349,2276,1591,1329,2177,3945,2610]),(72077,[4804,2979,1677,2483,1966,2446,3186,4406,3022,3467,4137,1257,2101,3417,2665,3356,854,3032,2306,3187,2512,3135,2667,2694,1801,2520])]
private def n2_2 : LNR := [(71595,[2718,2542,2595,2507,3055,2738,2321,3147,2731,3008,2393,3016,2359,2744,1888,3382,3294,2632,3081,2632,3132,2959,2649,2126,2608,3338]),(68810,[3298,2581,2779,2949,4288,2006,2268,1554,4190,1870,2819,3415,2337,4359,2030,2975,2086,1948,1395,1266,2273,2189,3768,3321,2751,2095]),(69911,[5280,2085,1624,2527,1942,1255,3141,3925,2468,3506,3266,1896,2474,2426,3248,3379,1289,3195,2292,2817,3508,3429,2262,3074,1646,1957]),(68524,[2572,2069,4224,2566,3456,2827,3834,2629,2844,1137,1701,2902,3314,2221,3124,2404,1305,2846,2925,4034,2140,2857,2776,1278,1129,3410]),(67878,[1928,3005,2013,1669,2042,1614,2224,1271,3046,1975,2736,2503,1676,2105,3747,3990,2723,1902,3660,3897,1918,3702,2376,3903,3236,3017]),(70045,[619,3264,2526,2847,3430,2344,3758,3212,2284,4050,1410,2537,3544,3398,3623,3723,2269,2445,2430,2238,3325,1792,2105,2776,2825,1271]),(72704,[2692,3475,2833,3212,2317,3093,2185,3865,1280,1022,3332,2983,3116,1967,2481,3010,3632,2216,2779,3254,3000,2498,4655,3460,3184,1163]),(60340,[1095,4153,1307,2041,2005,3096,2277,2436,2357,1948,2573,1759,2702,2443,1796,1072,1619,2760,3130,1038,3504,3643,2793,2270,1458,3065]),(68689,[3303,3618,2555,1892,1047,3336,2570,1636,2543,3544,3746,4746,3703,2272,2678,2470,3575,2433,1770,2716,2252,1189,1870,2812,1096,3317]),(61299,[1972,4317,569,2807,2627,4090,2653,2045,1909,2255,1778,2449,1926,2279,1696,1402,1042,2897,2633,1474,3148,3107,2633,2291,2356,2944]),(72482,[1846,2868,3602,3779,2294,3685,1997,4528,1444,1424,4375,3148,3425,1784,2070,3009,2917,1763,2928,2630,2391,3206,3012,4006,2825,1526]),(69700,[3070,1856,4051,1795,4180,3608,2540,3291,2846,899,1605,3168,3144,2660,4204,2322,1231,2951,3193,3258,1810,2869,2683,1838,1460,3168])]
private def n2_3 : LNR := [(68537,[3068,2725,2742,2820,2416,2625,2843,3311,2749,2549,1820,2660,2098,2917,1827,2911,3493,2296,3078,2567,2554,2687,2343,2444,2333,2661]),(67881,[2026,2346,3959,1295,2531,3732,2846,2409,2531,3295,3097,1871,1584,2720,1295,2217,2703,3714,1005,4057,2591,3969,3032,2146,3198,1712]),(67853,[4581,2591,2001,1934,1833,1613,2482,4737,2773,3172,3760,2277,2705,2377,2871,3568,281,2683,2353,2401,3043,2780,1749,2439,2636,2213]),(69386,[3520,1941,3976,1974,3937,3391,3306,2357,1933,1063,1423,3199,2446,1919,3820,2584,1626,3298,3186,3433,2748,2011,3322,2029,1454,3490]),(66072,[2425,3413,2105,1922,1756,1358,2461,1064,3083,1660,2027,1936,2693,1866,3285,4062,2816,2030,2997,3886,1561,3299,2359,3510,3590,2908]),(69464,[2938,3918,3403,3055,4020,1742,2318,2818,2087,2215,3951,1674,1921,2672,3146,412,3507,3168,3025,2706,2966,1546,954,2207,3703,3392]),(72839,[2288,2660,2494,3329,3547,3497,1745,3731,2047,1891,3703,3014,3825,936,1716,2953,3299,1644,3008,3599,2930,2603,3920,3656,3264,1540]),(78269,[3630,1981,2424,3802,2204,2704,2342,1695,2436,3670,1883,2915,3868,3727,2870,1803,2848,4680,4703,2701,2333,3731,3630,3367,3846,2476]),(74734,[2370,1378,2164,2913,2405,2810,3242,3370,2406,3553,2249,2629,4343,4198,2391,1382,2227,3811,3979,2503,1205,2883,2989,4278,3491,3565]),(64366,[1879,3633,1945,2308,2077,3591,1602,1816,2794,2456,1863,1991,3081,2275,2017,1498,1614,1778,3069,1458,4851,4140,2435,2847,1884,3464]),(61258,[1513,2609,1954,1060,927,671,2292,1902,3943,1203,2198,2144,2010,1803,3613,3135,2984,2319,3197,3103,1708,2372,2455,4046,3344,2753])]
private def n2_4 : LNR := [(68761,[2504,2309,2893,2723,2326,2757,2960,3680,3436,2298,2195,2920,2358,2516,2360,2742,3047,2449,2405,2180,2501,2721,1957,2704,2766,3054]),(66314,[3485,2772,3539,2623,4066,1626,2092,1447,3461,2233,2949,3188,1787,3781,1683,2902,2264,1792,1854,450,2154,1650,4185,3608,2364,2359]),(60526,[2907,821,1629,3733,2405,3594,2755,1532,1785,2717,2677,1158,3132,1939,3326,2936,3059,1540,1689,1860,1585,2664,2436,874,3069,2704]),(62330,[2451,1140,2339,3895,1864,3045,2000,2146,1850,2585,3359,1717,2520,3134,3554,3122,3004,1354,2319,2019,1588,2785,2762,315,3061,2402]),(72462,[1264,2864,3432,2904,3156,3528,2932,2843,2576,4170,1767,1963,3319,3951,3785,3307,1767,1171,2672,3081,4877,1757,1678,3353,2355,1990]),(68407,[1875,1784,3375,1079,2455,2862,2586,2105,3255,3656,2996,2507,2219,2309,1650,2361,3043,4375,699,3602,3317,3270,3480,2102,3457,1988]),(67299,[2361,2811,3237,3363,3795,3237,3773,2499,2154,1385,1737,4031,1956,2142,2711,2221,584,3419,3486,4408,1331,2428,2444,1172,1745,2869]),(68047,[3267,3467,3057,1217,1978,3151,2458,1787,1618,3928,3424,4679,3221,2335,2859,2632,3963,2364,2685,2048,1943,2112,1374,3032,679,2769]),(72957,[3568,3902,3780,3126,4284,2081,1563,2407,2622,3112,3106,1358,2545,1738,3360,1363,3752,3351,3164,2445,2821,1992,1358,2286,4294,3579]),(65763,[3375,3330,1827,1646,1477,2903,2683,1920,2469,3283,2961,4666,3946,3162,2228,1406,4065,1855,2626,3283,2162,1029,1671,2076,1555,2159])]
private def n2_5 : LNR := [(71482,[2761,1846,2157,2840,3184,2771,2837,3024,2611,3043,2471,3163,1904,2724,2290,2766,3037,2654,2981,2904,3371,2939,2759,2784,2525,3136]),(70483,[3199,3085,3216,3713,3333,2131,2910,1460,3816,1800,2729,3661,2341,4131,1711,3082,2158,1886,1289,1166,2281,2639,3581,3253,3144,2768]),(60022,[1907,693,2675,3168,1072,3036,2483,2139,1531,2488,4061,1319,1970,3046,3047,3148,2514,1631,2977,1621,2428,1698,2806,916,2657,2991]),(68141,[2042,3034,1664,1941,2912,2480,1654,1726,3592,1840,2440,2459,2471,1702,3199,4337,2789,1825,3334,3803,1337,3025,1652,3754,3584,3545]),(75417,[1491,3668,2983,3148,2873,3726,3714,2719,3658,4351,1512,2081,2879,3240,4390,3515,2622,2239,3109,2694,3479,2169,2949,2684,2468,1056]),(70904,[4479,2887,1812,2653,1885,2399,2699,4952,3702,3206,3201,979,2686,3540,2677,3252,1773,3272,1899,3012,1663,2980,2316,2705,1432,2843]),(73597,[3412,2070,3415,3492,1956,2261,1739,2045,1736,4215,1253,2533,4131,3294,2436,1846,2456,4357,3745,2791,1715,2659,3544,3352,4093,3051]),(70361,[3124,3379,2678,1523,2193,2639,3618,1481,1570,4029,4056,4549,3315,2141,3096,2615,4211,3235,2380,1985,1725,2744,1995,2328,848,2904]),(71829,[3423,3589,3558,3103,4314,2309,2645,2399,2563,2387,4009,1568,2281,1833,3059,1060,2980,3166,2968,2481,3535,1824,631,2639,4081,3424])]
private def n2_6 : LNR := [(70714,[2655,2150,2407,3028,2991,2415,2538,3314,3172,3094,2371,3137,2063,2389,2246,2676,3347,2457,3046,2703,2933,2961,2632,2279,2476,3234]),(71108,[3505,2624,3240,3333,4000,2538,2113,1180,3888,2111,2953,3599,2107,4245,2142,3476,2029,1971,1855,1355,2569,2515,3648,3435,2525,2152]),(69620,[3116,1965,3717,2172,2817,2794,3715,2519,3458,1096,2011,2946,3227,1676,3919,2070,1477,3087,2870,3838,2690,2084,3597,1736,1471,3552]),(63811,[1598,2716,1569,1494,2480,826,2452,1442,2622,1636,2489,2385,1907,2284,3014,3956,2814,2154,3128,3810,1868,3335,1682,3899,3315,2936]),(64739,[2004,2007,4211,1012,1843,3263,2218,2365,2715,3995,2539,2380,1690,2413,1369,1347,2028,2535,1370,3818,3086,3721,2923,2359,3816,1712]),(61485,[1599,3865,1440,2074,2495,3698,1364,2270,2704,1488,1668,2152,3080,2224,1723,1635,2050,2800,3287,839,3708,3651,2008,2681,2064,2918]),(74104,[2960,1501,2310,3179,1796,2547,2095,2471,2456,3338,2018,2501,4141,4474,2269,1594,2671,4281,4823,3000,1637,2428,3681,3832,3429,2672]),(71589,[2331,2917,3138,3713,2724,2896,2385,3934,1287,1417,3585,2127,3595,1760,1929,2753,3933,1984,2311,3590,2726,3200,4164,4171,1484,1535])]
private def n2_7 : LNR := [(69097,[2776,2489,2684,2640,2302,2493,2481,3459,3302,2568,1888,3074,2305,2674,1995,2942,3296,2334,3024,2595,2950,2484,2441,2232,2650,3019]),(70143,[4847,3363,1147,2711,2415,2381,3342,4172,2627,3361,3514,2245,1485,2962,2722,2956,591,2790,2758,3609,2325,3093,1930,2513,2391,1893]),(68188,[2661,1669,3677,1662,3738,2962,3169,3333,2544,1024,1692,3172,3092,2317,4289,1933,1423,2643,2670,3441,2339,2559,3269,2007,1489,3414]),(75740,[875,4026,3011,2974,3828,2213,3345,3433,3416,4940,2228,2099,3581,2035,3999,4092,2312,2777,2613,2042,3108,2225,3275,2093,2965,2235]),(71556,[2625,2750,2816,3719,2242,3260,4010,3647,1668,1287,3285,2839,2910,831,2272,2176,3634,1907,2506,2618,3268,2710,3885,3978,3475,1238]),(59209,[1588,3871,673,2007,2118,3482,1226,2484,2649,2003,1929,1900,2364,2445,2435,988,1866,2827,2436,1060,3479,3128,3146,2527,1790,2788]),(58427,[1442,3505,1171,2473,2660,3015,2553,1583,2700,1852,2151,2046,2523,1898,977,1323,1333,3294,3001,1140,3747,3438,2540,1992,1246,2824])]
private def n2_8 : LNR := [(70524,[2617,2268,2120,2380,3297,2290,2653,3198,2579,3292,2606,2998,2678,2455,2284,2593,3229,2260,2650,2661,3053,2992,3108,2402,2407,3454]),(68167,[3057,2885,3911,4198,3546,1868,2240,1373,3992,2858,2663,3233,1856,2726,1503,3069,1679,2024,1400,1216,1685,2723,3762,3726,2200,2774]),(59018,[2264,490,2618,3966,1620,2969,2411,2263,1115,2442,2785,1680,2474,2204,2981,3284,2501,1766,1562,1487,2260,2259,2096,1107,3252,3162]),(70429,[649,2642,2835,3948,2853,2793,2332,2727,3485,4529,2484,2145,2532,2935,3613,3489,2427,2472,3392,3119,3573,1208,2632,2949,1301,1365]),(67601,[2450,1646,3989,921,2482,3555,3070,1648,3088,3549,2663,1838,1359,2452,1393,2468,3367,3894,1115,3731,3049,3680,3308,2147,3612,1127]),(69851,[2645,3844,2879,1810,1557,2907,3099,1448,2126,3657,3818,5080,3711,2656,2614,2393,3841,2685,2840,2549,1780,2489,1458,2036,1883,2046])]
private def n2_9 : LNR := [(70288,[2822,2546,2079,3049,2248,2665,3031,3292,3148,2401,2048,3430,2141,2875,2287,2585,3207,2413,2572,2744,2975,2771,2648,2327,2909,3075]),(60250,[2018,414,2209,3639,1971,3284,1838,2371,1999,1976,3377,1952,2710,2905,3679,3262,3054,2201,2180,1270,1285,2363,1982,877,2997,2437]),(70734,[2148,3156,2415,2313,1815,2025,3167,816,3503,1605,2805,2028,2698,2329,2987,4621,2704,2517,3068,3962,2054,3808,1462,3699,3655,3374]),(73008,[1258,3134,2690,3832,2705,2417,3809,2564,3428,3993,2011,2439,2585,2638,4550,3285,2560,3100,2948,2448,4005,2413,2585,2776,2284,551]),(73709,[2774,1745,2743,2800,2396,2637,3756,2908,1199,3916,1836,2212,3596,3609,2363,2031,2427,3249,4198,1757,1802,2925,3009,4338,3854,3629])]
private def n2_10 : LNR := [(68069,[2643,2627,1840,2421,3197,1885,2474,3013,2266,2647,2205,3234,2525,3254,2773,2262,3111,2218,2191,2877,2813,2796,2681,2388,2874,2854]),(66571,[4988,2359,1826,2156,2097,1400,3006,4168,2944,2981,3642,1493,2856,2893,2622,3401,793,2934,2536,2571,3037,3056,1401,2118,1871,1422]),(65569,[2997,1462,3646,2112,3437,3266,2504,2871,2460,1274,831,3937,2603,1500,4101,2202,806,3457,2582,3343,2161,1798,2810,2639,1445,3325]),(72059,[2617,2690,2219,2583,3269,3663,2069,3819,1664,1589,3635,2110,3812,1560,1379,3465,3841,1983,3081,3563,3166,2182,4055,3573,2919,1553])]
private def n2_11 : LNR := [(71863,[2519,3047,2884,2783,2172,2315,2626,3308,2976,2915,2860,2953,2276,2810,2570,2696,2882,2274,2931,2688,2762,3272,3328,1961,2590,3465]),(66781,[3224,2488,3824,2465,4320,1374,3016,1041,3388,2107,3078,2653,2654,3895,1070,3322,2020,1381,2457,954,2803,1964,3698,2853,2425,2307]),(71882,[437,3679,2748,3026,3101,2366,3014,3272,2864,4275,1993,2751,3083,2996,4004,4137,2360,3059,2854,2303,3346,1411,2517,2254,3042,990])]
private def n2_12 : LNR := [(69524,[2984,2984,2579,2717,1915,2466,3013,2988,2292,2052,2333,3109,2346,2986,2339,3115,2832,2966,2671,2567,3333,2258,2545,2054,3175,2905]),(66334,[1204,2861,1887,2130,2166,1293,2263,1959,2707,1474,2778,2268,2158,3637,3394,3846,2698,2298,2245,4154,1607,3473,1430,4170,2836,3398])]
private def n2_13 : LNR := [(70961,[3010,2891,2328,2640,2508,2415,2426,3086,2403,2502,2197,3365,2500,2579,2989,2808,3012,2760,1963,2305,3325,3030,3055,2424,3103,3337])]
private def cN2 : List (List (Nat × List Nat)) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13]
private theorem okm_2 : s105Meta cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 26 cN2 = true := by decide
private theorem okc_2_0 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2640 181209600 cN2 0 2 = true := by decide
private theorem okc_2_1 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2640 181209600 cN2 2 3 = true := by decide
private theorem okc_2_2 : s105Hoist cSh2 cWKz cBKz cU2 4194304 2640 181209600 cN2 5 9 = true := by decide
private def cP3 : List Nat := [0,1,2,3,7,8,9,10,11,12,13,15,16,20]
private def cSh3 : LNN := [[11,0,1,1,4,5,6,7,8,9,10,7,11,2],[0,11,0,1,3,4,5,11,7,8,9,8,7,3],[1,0,11,0,2,3,4,10,11,7,8,9,8,4],[1,1,0,11,6,2,3,9,10,11,7,10,9,5],[4,3,2,6,11,0,1,5,6,2,3,10,11,9],[5,4,3,2,0,11,0,4,5,6,2,9,10,10],[6,5,4,3,1,0,11,3,4,5,6,8,9,11],[7,11,10,9,5,4,3,11,0,1,1,2,3,7],[8,7,11,10,6,5,4,0,11,0,1,6,2,11],[9,8,7,11,2,6,5,1,0,11,0,5,6,10],[10,9,8,7,3,2,6,1,1,0,11,4,5,9],[7,8,9,10,10,9,8,2,6,5,4,11,0,2],[11,7,8,9,11,10,9,3,2,6,5,0,11,6],[2,3,4,5,9,10,11,7,11,10,9,2,6,11]]
private def cU3 : LU1 := [[(2,4,6,20000),(2,8,10,20000),(2,8,10,20000),(2,4,6,20000),(7,11,13,20000),(7,11,13,20000),(2,4,6,20000),(2,4,6,20000),(6,8,11,20000),(6,8,11,20000),(7,11,13,20000),(7,11,13,20000),(2,8,10,20000),(2,8,10,20000),(6,8,11,20000),(2,8,12,20000),(2,8,12,20000),(6,8,11,20000),(2,8,12,20000),(2,8,12,20000)],[(3,7,9,20000),(3,7,9,20000),(7,12,13,20000),(7,12,13,20000),(6,9,11,20000),(6,9,11,20000),(7,12,13,20000),(7,12,13,20000),(6,9,11,20000),(6,9,11,20000),(3,7,9,20000),(3,7,9,20000)],[(4,5,10,20000),(4,5,10,20000),(4,5,10,20000),(5,7,12,20000),(5,7,12,20000),(4,5,10,20000),(6,10,11,20000),(6,8,13,20000),(6,8,13,20000),(6,10,11,20000),(6,10,11,20000),(6,10,11,20000),(5,7,12,20000),(5,7,12,20000),(6,8,13,20000),(6,8,13,20000)],[(4,6,10,20000),(4,6,10,20000),(6,9,13,20000),(6,9,13,20000),(4,6,10,20000),(4,6,10,20000),(8,9,13,20000),(8,9,13,20000),(6,9,13,20000),(8,9,13,20000),(8,9,13,20000),(6,9,13,20000)],[(6,7,9,20000),(6,7,9,20000),(6,7,9,20000),(6,7,9,20000)],[],[],[],[],[],[],[],[],[]]
private def n3_0 : LNR := [(846316,[23856,22097,18502,25258,19082,21778,20647,19095,21073,21616,21076,21427,24004,17557,17928,21955,18230,26263,21499,16697,24634,23636,23399,22293,22342,25709,18899,21101,22612,19187,21377,17673,20296,22692,19530,18305,20172,19186,23423,20210]),(824087,[23475,22779,28263,29255,21657,18716,24333,15222,13864,20216,26231,30303,10436,22150,24291,21511,22067,22111,21943,26786,17730,13625,15116,11643,23796,23396,24630,19955,18789,13920,11650,27940,11769,21415,18137,11720,15971,17115,25132,35029]),(842261,[9866,14307,26528,28750,12905,27024,15915,32511,33683,12538,17660,32051,25069,22621,22979,25587,18137,17094,16958,22053,14027,24915,9382,26104,22154,19561,15232,21187,19238,24314,15092,17540,17815,25721,21207,24357,25216,21098,22227,21638]),(851643,[14562,14689,22381,27077,13184,27869,24175,32160,31455,16796,15528,32882,23422,20169,19888,17832,22511,13473,18612,12311,21241,22285,9159,27540,21061,13110,16148,19796,16814,18332,22569,21972,20462,22625,24605,30068,24236,23941,27984,26719]),(794917,[18796,14681,31517,11071,18351,21223,21735,21136,19424,27645,19578,14340,24212,21683,13796,5536,9455,13691,22968,27822,24938,16765,16976,21228,26492,21502,19143,16751,26749,19436,22322,16623,23153,26682,32455,17446,9688,14390,23340,20178]),(881191,[22456,29090,17730,16492,30132,26706,12772,14459,22169,22216,10548,25031,24030,20398,18684,14520,22607,24850,28388,23959,17562,23942,26436,22611,13574,16766,30047,19143,17380,31650,24138,31457,21101,29664,20533,31163,18548,17732,17461,23046]),(775712,[25056,15474,8628,17366,14124,23656,15263,23330,29236,19444,24254,10029,13898,20257,21797,28041,19931,23430,14164,21323,22678,30888,15023,17303,12705,12751,26994,17039,20759,17626,21419,26037,26664,18138,25493,11651,13152,13510,14727,22454]),(793613,[20645,18650,12875,13333,17991,16763,17375,30150,7630,19939,32678,22632,21464,21352,25517,21264,20822,14527,15334,17319,17158,20290,24632,24879,20139,25277,29125,26317,21476,8790,18774,23207,12196,21240,11721,33094,17220,12345,22743,14730]),(843829,[22372,17191,26398,19149,27134,23078,22730,13364,24630,19256,33407,13152,20262,25007,15724,25029,28138,28832,20265,29837,20970,12737,29740,22425,17585,10576,11263,22465,12034,19793,14159,9017,27373,18736,25816,26783,35187,12947,22015,17253]),(811265,[22479,25204,26530,18614,20418,17799,25964,28375,23060,16374,19943,15465,27006,13432,35091,16250,18504,20811,28651,20012,27392,18314,24478,14843,23814,17690,16105,13430,10447,25067,27730,14706,15984,9003,14268,22856,16544,23814,14027,20771]),(787152,[14955,18015,28294,22970,14596,24260,23836,15016,16331,27212,20108,16356,20083,25264,13301,24837,24821,19337,16300,16747,23029,21519,17924,17951,12980,25677,11911,19062,19711,21089,24257,34295,17367,16403,12523,19951,20693,29095,12410,6666]),(740169,[23208,9859,9747,20562,21479,18546,16058,25950,9556,21158,23680,20716,20121,11725,21381,15446,18101,11251,21459,17677,10309,22053,18582,20088,23504,25241,26825,30141,15575,14919,21434,15937,16793,19208,15515,28909,24091,7901,17099,8365]),(767671,[21802,28300,12492,19658,18317,18860,23000,19090,16146,17387,12597,18521,17616,20608,22390,13700,10690,22477,20026,20761,12058,16879,23801,19315,15235,13333,13922,34289,23026,12503,15844,16038,20727,23177,23629,14913,23860,36158,14491,20035]),(809330,[13337,20073,10581,10003,29376,16885,22011,13128,24619,16865,28059,21689,22417,18954,12093,24338,18693,18569,20874,14979,14620,20589,17794,20981,32001,25201,21712,16784,30529,27242,14380,21295,27272,6393,17484,22186,20120,30419,18052,26733])]
private def n3_1 : LNR := [(822503,[24183,20572,21873,21864,23583,20175,22452,19798,19730,20730,21522,22022,22046,20678,19644,18990,18295,18763,24614,20022,17600,28346,22216,19466,17660,23220,20008,17798,22155,21317,17578,15396,23318,23630,19052,17535,18287,20194,18009,18162]),(820013,[18891,26411,24845,27198,22829,24186,23254,16163,15979,19802,28191,28312,14998,20596,24026,17194,24732,19858,25893,21073,12817,12112,16238,16909,23599,20561,24198,17027,12185,7622,18388,30627,23234,21956,18191,7896,20820,16370,25409,29423]),(862051,[21665,15891,25540,28160,10354,31247,20474,30388,26516,17226,17449,35765,23175,24611,24393,22625,18825,17074,21925,17760,18811,22411,7443,28091,20247,18804,14951,21204,19535,25775,14883,18990,17594,15994,22676,24894,26748,24013,29081,18843]),(765863,[12978,25323,19423,19160,20281,13636,15740,25376,18079,24193,7478,23281,10890,18739,15747,32533,26061,13575,21530,16932,17515,10535,25956,23509,11678,21255,16848,18810,20044,22873,27889,7474,23948,20127,20565,15491,19989,16670,23340,20392]),(814557,[13191,19397,24243,20028,12004,17482,23551,23632,15254,23293,21583,11751,27551,22863,13736,13281,8732,18104,31172,24560,29677,16076,14110,26400,23593,17128,17686,23294,25261,18597,29151,21105,27422,24265,28676,18750,13139,9320,22764,22735]),(861524,[20606,23303,18176,16211,32731,23092,16560,17540,20431,22357,8437,21402,20442,14220,17999,14059,18285,31318,18759,19973,15960,22945,19267,20474,15406,23685,18681,23433,17389,38695,27017,34383,20781,29597,20090,25215,23771,16964,24577,27293]),(783623,[23773,23474,16383,24461,18503,12904,16037,24110,17610,22367,14371,18333,29450,22949,24330,12533,17576,22530,7353,26377,10385,15423,24821,20532,14618,10909,23227,31502,19696,19303,12709,24417,22104,18944,24939,10567,22309,32974,8939,19881]),(811871,[23858,11664,16116,22402,18618,23179,17176,28193,11490,10593,25726,22640,11818,13063,19101,16098,20977,19970,18540,17428,18286,18784,28581,23477,21223,28679,33559,27882,24823,9480,23531,18203,16275,21767,20454,35286,18466,20910,21443,12112]),(839254,[21630,13084,26855,17546,18303,26083,24492,19655,26190,19350,26766,9686,17435,21071,9106,25503,28328,33201,22654,31984,19988,17509,29076,17679,20631,21806,11281,24752,13205,19438,11121,15895,21833,20126,24946,24971,30281,18317,22925,14552]),(794486,[31842,28766,29918,18156,17220,15626,15360,21579,28125,14740,21547,11492,21883,11170,27973,11921,24471,21464,21836,15144,26648,14639,21123,20307,25220,19260,22444,14627,14680,23727,23660,11789,17256,12806,9835,20388,23750,22351,15514,24229]),(861236,[22212,18883,16239,22343,27783,18597,22394,21949,26121,22555,28777,17063,24178,25324,15363,26913,21866,29249,25432,24140,25820,17646,30674,15975,20838,13027,9007,18725,12878,13643,17494,16810,18083,24321,27321,28993,32561,17308,25259,17472]),(793074,[16949,16789,17116,12956,19534,19045,16830,27768,8728,20562,25143,27509,25152,9205,20103,18404,23668,17816,17064,25298,17740,24847,20037,19035,22938,22609,30178,27509,22076,11864,23410,21044,14670,20663,12840,31059,25221,11605,19332,8758]),(808822,[9618,26260,16995,21437,17303,12687,26804,20843,18207,25347,5199,27558,12812,23509,21628,27709,27940,18761,18119,20378,27435,14994,31028,23837,20141,21213,23846,18926,22959,27768,17662,10189,24687,16085,19004,19920,14988,15068,26536,13422])]
private def n3_2 : LNR := [(834205,[23864,21571,19655,21594,22281,20394,24836,22591,19136,23279,21550,21158,16266,21630,19725,17803,16518,18547,21147,19318,22380,26221,22046,25147,19134,20593,21274,16888,21684,21523,16519,19546,21800,23346,16024,20287,21467,23444,22860,19159]),(795110,[19848,23202,20882,24217,29702,27799,20333,12949,13834,18012,21116,30203,10063,14925,21454,20565,18474,21664,23654,30176,21453,10639,10634,18371,22625,17912,21749,22075,13955,9656,20912,23422,24437,17884,13068,12218,20376,18255,23761,28636]),(802832,[18042,27210,14694,16054,24593,21123,19636,21890,21814,17330,29978,14490,25531,13229,11029,25469,18577,16883,17007,15694,11270,22847,20596,16149,24708,17479,13432,17796,31233,23655,20399,25988,27837,9032,17288,24159,11506,23706,24247,29232]),(784210,[17731,25384,15022,19034,12969,12409,14234,24238,12886,24889,5404,18758,12540,18907,17939,31018,26439,18508,21782,19151,19591,10676,22715,20193,17963,29190,20129,15587,20695,27744,21080,13078,29757,18868,22529,14818,23186,14991,33830,18348]),(802416,[16458,20756,25307,3915,15421,20094,24820,17234,21107,23314,23647,16121,27351,23976,19995,5601,15288,13801,17938,30345,26455,16092,15118,23513,29109,22809,16014,21489,26033,21384,22306,15577,18674,30593,31224,14699,11085,14534,24876,18343]),(815357,[14493,15830,23054,21412,20850,30183,13725,14821,12598,21233,20371,12856,20234,27374,18777,24849,28058,16364,22348,10481,30917,18468,20420,20047,24577,21790,14744,23009,21249,23619,28649,31121,18637,27148,13208,12593,20493,32204,11879,10674]),(762023,[20144,28220,19139,24378,12247,13344,22569,19620,21032,21261,8861,18533,22348,19266,19142,14158,11553,24483,14779,23324,12077,19248,27041,19092,11486,18806,11304,30987,22675,10973,13809,23779,19310,17302,27264,16762,22488,33330,8264,17625]),(769245,[25045,19317,19706,15407,17774,18142,17742,26736,18648,13804,25253,28929,15413,11670,9538,15628,22071,12605,19307,16519,14051,22273,26424,19261,20487,28534,29634,28253,19959,11737,25148,21307,13262,17745,19628,27270,23248,8745,15992,7033]),(836079,[25371,13065,21464,18914,27904,19536,18671,17749,25535,22750,33305,14958,20340,26687,12844,26588,27015,29281,20141,30863,23086,12542,29596,22928,15058,11834,17392,25248,12175,21391,7656,15541,17430,19456,21505,27944,24230,13869,23548,20669]),(840014,[23873,22199,31906,19746,18965,14783,24532,25643,21984,21427,23369,8599,27438,13055,32753,19465,21330,21957,22677,23626,21424,16535,17716,19741,18896,21673,26752,14630,11015,24464,31824,12669,15971,16902,14201,24104,20394,30089,17195,24492]),(865644,[20172,21292,22586,25842,32009,19403,25605,15229,19530,19644,31403,14781,22516,28770,14778,25159,25567,27357,18145,24915,26588,19088,23801,21271,17979,15397,15380,22377,12914,16112,19809,13131,26149,18905,29841,31011,33924,12464,19979,14821]),(795386,[24623,12554,24716,17883,17578,24246,26145,13085,17718,28178,17490,18512,27775,24802,21459,15302,11621,15678,30114,24123,23956,14664,13229,19854,24788,17433,18632,18554,28382,19612,17810,11996,21643,22928,33203,23323,3935,12362,19691,15789])]
private def n3_3 : LNR := [(837988,[19770,25973,18789,21242,24388,22369,24952,25076,20412,24529,21286,20344,18086,22144,18531,18940,19795,22533,19874,20789,23028,27485,21420,20898,22641,19104,20779,20785,20716,20049,20955,15370,18965,20393,18521,18792,18726,21777,19996,17766]),(786466,[19562,15042,14059,9645,12272,26349,23271,19101,24848,20679,22973,13521,12911,19937,32971,27505,17091,26879,11672,17659,21073,27890,15606,14628,8666,18193,29226,16505,21119,20914,21058,24079,24767,19266,29304,13298,17394,15580,19138,20815]),(818322,[17932,28654,18846,12522,26308,18268,12762,13552,20987,14026,31796,23068,23255,14481,13546,25481,16769,15563,12014,22034,15418,22597,19703,20132,26796,22456,14281,17125,26347,27095,23333,19695,25121,8348,28946,24887,14809,30536,22749,26084]),(819492,[20414,24752,25240,18474,15997,11066,15893,21411,19880,26426,0,19756,16221,21516,25026,33230,26076,9539,21694,22188,21841,21937,33706,20712,23256,20832,21560,17100,25330,18066,15944,16398,25708,16608,18341,18167,24354,13728,28746,22359]),(785499,[22318,19822,28932,20254,14113,14288,25183,28920,28066,13322,22663,6899,19835,10887,22781,16888,24851,25772,31082,23980,16574,17710,20742,15073,19744,30123,15132,14652,8401,24357,20485,17077,14356,14630,10128,20183,19648,24301,17030,24297]),(783358,[18041,10836,27842,24859,19303,25242,16456,13492,18067,24316,19574,15262,20063,24237,12158,20705,19020,19243,11870,7001,30086,18947,24744,17105,26242,21993,16915,13284,24936,21751,24176,30653,19925,18142,7050,14119,28311,26824,16919,13649]),(749989,[21511,26028,16778,23122,15471,9404,18995,24772,11965,19157,12740,19367,29100,26654,17912,10143,14216,23879,7009,23242,14036,11365,24250,23632,14521,15616,19105,30146,19243,16920,8776,25086,21820,18111,21145,13246,17817,31150,14937,17602]),(801440,[16631,15282,13182,18305,12735,19069,12772,26032,16246,22555,29418,26743,24303,17630,22367,16930,23141,16597,14098,28127,7559,22385,22758,17517,23447,26529,26874,29724,24899,15294,29392,16795,18962,26179,11811,25771,26215,8219,14731,14216]),(778158,[15583,18052,26920,22561,17866,25854,19125,6393,17699,17619,19056,10058,18693,33751,12758,25042,24350,14274,16907,8614,24808,24145,19315,20497,20676,21735,21106,19480,15948,16485,25647,28695,20085,23124,10726,21430,21667,25049,14342,12023]),(780365,[27198,24569,19238,22447,14610,9249,20222,17205,26245,13811,22775,10862,25411,17887,31452,14528,25458,23146,27197,20062,19712,14617,19584,16761,22068,22395,19140,15405,11639,22283,29977,10331,8494,15261,13740,23360,17363,25416,21697,17550]),(896283,[24572,25792,14661,23586,35838,19118,22889,16661,24944,22905,8517,16787,21183,18050,22161,20093,19269,26018,23133,20100,20362,16777,19556,24774,19643,26427,28330,23190,24411,31911,25406,33217,9584,28038,27714,29112,26448,14560,13675,26871])]
private def n3_4 : LNR := [(844169,[25181,22054,23160,23012,23386,17312,19439,19758,18833,20849,24924,21800,19538,21706,21569,17900,22995,20965,19952,18039,23222,25473,21862,22392,18484,16946,22489,20114,25417,23798,18796,15622,21228,22862,19518,18328,22179,20943,20783,21341]),(823070,[16915,22818,26149,31861,31995,22466,19691,15712,17535,22091,27011,23248,14879,20808,24606,25476,19673,22903,18839,29323,20056,8151,15388,16287,18612,20831,24526,23603,16937,11277,16469,26641,16465,20768,12623,12942,14052,18428,27345,27670]),(859908,[12964,18200,24137,30437,7060,27520,17237,32364,31498,17862,21479,31088,26092,25809,24350,21552,16338,18065,16115,24272,9436,21531,7474,28471,24804,18009,20164,20614,26040,25915,22218,16719,14853,21160,17127,26918,30359,19052,22593,22012]),(860647,[19472,27675,14791,19276,26162,22732,25069,10681,23933,23501,10893,21257,23218,19072,17884,16386,17237,28341,24073,22653,15784,24790,25759,17455,17029,22486,25642,16217,19701,32777,26623,28659,5809,28671,22836,29811,24724,15334,18934,27300]),(792432,[25677,14334,7170,19478,15119,16190,21481,27953,24773,18716,20734,13927,19997,28083,30517,28990,17590,26225,16667,16979,22888,29080,14506,11398,15457,14186,23369,17386,17319,19652,25436,25878,23501,15270,27112,12211,17592,12708,19742,17141]),(820831,[17131,24779,10443,15864,27794,19885,18231,20260,20982,20293,24518,16516,19110,18311,14109,23613,25667,18940,21929,20889,13196,22825,15646,16649,30150,20244,16888,19788,33259,26039,18449,22955,28260,4494,20923,26236,11036,30420,21712,22398]),(813534,[18094,23612,17217,22611,15469,13407,11551,17949,16847,27110,5079,17637,15005,19402,19998,31597,26602,9826,20921,24776,26021,17892,26064,23229,22410,28866,21504,18697,20300,23623,19365,14319,25783,18068,25020,16766,25363,13997,31708,19829]),(789262,[21988,10521,27900,14821,17488,28376,20970,10350,15823,21750,15220,19886,23643,30711,15738,24851,25884,11825,17242,7959,28343,19596,20918,18032,23208,20515,19632,18505,20219,20294,21060,28483,13633,21211,11850,20576,21487,26128,16172,16454]),(779935,[23055,26460,10453,23632,19251,14553,25573,15814,22114,20506,9204,22628,26548,18263,18949,16681,16423,20814,14823,23834,19797,17081,19619,30005,19234,12172,22117,28541,17925,10099,11922,20187,23446,23184,24637,15952,19585,32354,8335,14165]),(844495,[25824,23604,27134,19792,13810,13491,20241,26706,25151,17467,21259,14828,25972,14736,34087,16533,24473,20051,32153,20263,21180,21791,22621,17445,22440,29751,19519,12480,8318,19063,25281,21122,24369,21599,11841,22169,15984,29082,15129,25736])]
private def n3_5 : LNR := [(826270,[23258,19542,17508,21845,22986,20536,20528,20791,17798,21379,20480,21151,21346,19071,23373,20588,23329,22468,19893,19992,23237,23198,18304,19592,20344,19495,17974,22473,29176,22486,19867,14209,16239,23750,19579,19908,19082,19483,18916,21096]),(821963,[10850,24471,26369,35159,32609,25348,19166,17561,16514,23228,26628,21817,9874,12256,28105,18183,21444,22139,22104,26389,17935,14730,16570,14922,31926,18729,28073,14467,19632,10639,10832,26732,20211,22914,23786,10451,19492,19327,20251,20130]),(815061,[17403,18806,24481,24947,22273,16737,30640,16001,18101,18953,22565,15136,27406,33361,14853,7643,14185,13051,21584,21628,28666,19165,13796,21681,21830,23399,15949,20125,19208,18899,29091,14464,30722,21511,32495,23520,13883,8855,18651,19397]),(914697,[24434,25142,18691,19157,27934,24261,18528,16102,28737,15744,12598,22338,22895,25683,19305,12153,24122,27798,29774,24322,17194,22247,22278,18968,14800,23538,32274,21031,22723,34893,26180,31589,19781,25809,24868,24084,24877,24323,23725,19797]),(768881,[22562,9679,10075,15201,14002,18742,14001,17247,30349,20153,23724,13475,12686,22705,26892,26323,14533,21033,19355,16295,22605,29208,21158,20266,13182,16376,26770,18231,17342,19672,20694,24056,17028,15918,30466,10873,18944,15046,16653,25361]),(821993,[16405,26978,10633,15142,24178,17497,22556,15503,19831,20459,28868,17855,27714,20246,14545,26674,17692,15824,20575,16292,10453,26064,22527,17658,27107,22605,15814,14317,28369,20180,16009,25333,27224,12028,16543,27603,14545,28955,22286,30906]),(816407,[25419,21732,28426,13674,22775,12033,24288,22354,24997,24885,18805,12484,21919,9016,32903,17418,20932,24793,19572,16848,24731,18206,15196,26557,26058,21295,18612,16313,8962,21115,27385,15416,18759,13438,13441,23611,22375,27706,18214,23744]),(828241,[20003,12660,28023,21270,17381,26772,22050,14146,15971,21023,19979,12451,18990,27249,21052,28316,25925,10631,16563,11644,27350,21036,23498,19933,24686,24127,16457,23588,21921,25027,24672,32622,19450,23238,11200,18597,24644,29677,15175,9244]),(783530,[15741,16593,27248,21230,15665,32524,22031,13094,15107,25161,22070,15833,19709,27232,11332,19045,32352,16356,17914,8598,23479,21233,20006,19053,21666,18042,15343,18442,17628,20764,25505,29727,10395,21701,12162,12865,22545,27787,15961,14391])]
private def n3_6 : LNR := [(815318,[19659,18585,20774,21873,18782,24347,21152,19120,21621,16621,18702,23971,20536,20376,18587,21224,12931,22942,23329,19612,24398,20803,24864,15846,20595,23585,21299,22225,18921,20024,23474,18197,19314,17460,20688,17533,19926,21500,21563,18359]),(812868,[21063,22327,11669,20862,18924,11728,18840,22772,18619,23595,1843,21400,8899,23123,18110,32466,30150,15849,20382,28023,19593,11808,23118,17496,23468,20849,20993,18503,26882,23013,26876,13951,26769,16649,20593,22439,14348,23576,30570,20730]),(770796,[26761,11359,24752,16270,15708,22972,22212,15784,12972,29935,25777,11403,26325,23185,15245,11588,12609,7823,34564,19350,18548,13385,10263,24723,19803,25398,16708,23768,22735,19711,20881,16755,20319,22160,28927,19779,7438,8663,22190,22048]),(905082,[20393,27057,10608,22314,28401,20582,16146,15712,19498,24929,14440,20488,30195,26326,21001,19740,21092,25015,31183,17944,18248,21026,25825,22800,17144,25643,26191,20758,18410,33644,23080,32328,10026,28954,26383,27740,29683,16867,18196,29072]),(795512,[19916,15368,16400,15500,13433,20513,23989,17626,24810,22489,24549,10863,19216,19343,33215,29191,17690,24990,9267,17108,19659,29507,16165,14811,8497,14386,32787,14135,17748,18341,22610,20679,23926,24546,27701,15273,17280,19530,21163,21292]),(844936,[22538,12624,25793,16221,27233,23695,23294,16570,27175,16470,31938,19690,18662,25354,13031,28029,31937,30025,22798,31041,21361,11137,29467,21307,13856,15172,11996,24304,12492,18895,9912,12910,21867,23585,25610,25915,30663,15012,18049,17308]),(781222,[25693,22634,23090,21112,14295,16883,21351,22315,22140,18866,19951,14697,23912,12838,32230,8746,25580,24191,22384,17131,28952,17186,17830,19748,22707,23196,16521,12028,8582,25504,18270,13728,17488,11282,9299,28018,14993,24854,14662,26335]),(765493,[29783,27268,22061,23257,16204,14450,20994,25227,15040,18541,11701,21899,22886,24395,14489,11300,13970,22642,13662,19023,11020,13833,25321,25051,10879,12845,14604,24737,20912,6486,13952,26197,23196,17288,26519,15625,23483,34001,11408,19344])]
private def n3_7 : LNR := [(807027,[19803,20513,21318,22516,21262,18874,13723,20932,21679,21768,21099,23108,20780,16122,17020,16750,20284,20418,23854,20667,25630,23404,21340,24102,18671,16151,20249,18806,22158,19875,19953,20537,17465,15442,21353,19227,17466,20345,22559,19804]),(856089,[20019,23425,32533,30088,27600,19667,25083,12007,15643,22471,24865,35587,16019,14829,29211,26153,15547,27853,18876,24135,21697,16215,17314,14047,26634,23088,24432,21006,17329,13170,17640,29685,23570,23318,14947,11880,15658,14759,23580,24509]),(869075,[21914,18348,27347,30031,9850,31911,21789,31430,29560,19311,17978,33548,21660,28024,23420,24872,20071,19612,16869,17241,12809,25067,6591,24693,23671,19006,21738,18014,21023,26134,13686,16086,17052,20200,23225,22284,25881,24641,25224,17264]),(865628,[19885,19198,23337,22381,11900,23412,28965,32296,35165,14292,20536,27881,11991,23484,20575,25355,14481,12409,21171,17358,21503,18314,10922,31514,22415,18285,18185,23121,25010,23953,17605,19081,15182,23919,24177,25796,30763,26550,24414,18847]),(792092,[13330,25009,10435,9115,25873,25453,20333,11289,25504,14999,28011,22166,26851,17982,14435,24625,17907,19820,18386,16971,12555,22512,17665,18041,27941,28899,15356,19028,28842,24447,13870,17205,26494,5715,16965,21349,16540,27054,17402,25718]),(802407,[11358,28864,17697,18116,14855,16072,22102,24967,10311,25506,6518,23427,14878,23559,20560,26627,27532,14853,21054,17816,23963,14551,28867,19205,18127,25530,22278,20889,18131,27396,20979,10436,26391,17683,21588,11949,20300,13908,33304,20260]),(784141,[18800,15755,14215,19020,17402,19189,18002,23727,6147,18745,26285,25510,18451,12099,20097,12980,23608,15041,22615,21304,11754,25494,20135,18967,24476,25853,31706,26595,16267,10685,23021,17274,18792,21740,15025,32879,28686,14964,21180,9656])]
private def n3_8 : LNR := [(804427,[18081,21319,21347,18543,22544,17520,20586,19345,17618,20849,20254,23736,17472,20614,22044,19108,25697,14657,19716,21329,21587,23864,18153,18408,20956,15533,20269,18552,25453,21172,19619,17854,16778,22829,23381,19780,21963,20146,16913,18838]),(859885,[21866,20508,25303,32664,33926,20781,26426,16782,21248,19914,20533,21975,14713,15010,24862,28391,23363,14417,16354,26521,18513,9565,16172,21837,29037,21757,28718,25324,15111,9908,22520,31450,21398,21815,18657,14800,18191,17712,18459,33384]),(813575,[12431,18628,21356,30213,15434,35102,20693,27302,31769,14164,13359,30307,22289,18703,19353,21595,18018,15552,20449,18529,17614,26582,10212,31270,17119,11398,11147,23009,15454,21683,16299,17229,15057,20611,16613,27920,18085,21902,29319,19806]),(800082,[24447,10967,9088,15361,12573,24913,19916,20893,27544,23598,20001,15549,14395,19634,27690,24558,18364,27914,15543,20299,26950,32190,19394,18523,15136,12380,28690,20929,20098,18914,17693,25354,24026,17398,23599,15358,14784,13059,14719,27641]),(811303,[9710,24991,13497,11637,27450,17860,19472,25396,23050,18541,31906,21009,27665,21690,10957,27555,17120,18317,22808,16064,10850,22380,16426,18098,27748,26665,17406,12059,23602,23778,12289,19642,29535,16645,17071,24015,14023,29291,14374,28711]),(733372,[23078,28391,11897,10679,16137,16258,17128,22379,16392,18696,12804,19453,25613,22922,19080,10015,9962,21496,7541,27944,19228,16741,19809,22066,22270,21512,10701,27561,11041,14631,13196,20023,15368,24596,23616,8302,23334,27646,16437,17429])]
private def n3_9 : LNR := [(826809,[24142,19335,18857,22426,20123,17092,19276,17594,21824,15222,21705,22593,21648,17445,20894,21576,21341,21844,17940,21143,25318,22676,20519,22068,18461,20532,17020,22353,24648,20935,21167,17475,19106,25852,16918,22482,17816,21744,23186,22513]),(793775,[14494,21670,22124,26018,28668,26278,25269,11601,17828,17090,20910,28533,14465,12550,27493,18395,17177,22031,23605,28948,23217,9112,12353,16517,21056,20880,22463,17128,22308,12197,15217,29017,22433,18103,14111,11831,21519,12048,19681,27437]),(868223,[20271,22800,17111,19205,31293,24053,16295,22695,18826,24485,12173,24013,20138,20614,22200,12639,18263,26538,22731,19177,16008,22087,26372,22705,12557,25224,22706,13014,15291,36582,19989,31231,25584,31048,20174,31951,20844,15742,18811,24783]),(758871,[18122,10372,10204,13334,14312,23067,18587,19915,27897,19744,24357,17178,14425,19260,25905,24465,21175,27498,14847,9612,19732,26536,16084,17124,14072,12679,25627,15115,14428,14046,25980,21770,24498,23119,28615,10986,16088,16266,16549,25281]),(787000,[17887,15056,28055,18251,21052,25963,17385,12487,15186,26487,16575,14095,19202,30644,18718,22803,17924,14408,14574,9610,28635,25476,21210,14980,22714,19085,16670,15989,24629,14620,24733,28158,15135,21104,8163,21005,29337,26000,17513,15482])]
private def n3_10 : LNR := [(831427,[22305,15187,21318,25283,21897,15645,20510,20666,18914,19629,21473,24276,23070,20137,19332,20178,19504,25061,23227,17515,23894,23294,18768,18357,19110,24564,20526,22395,24129,21732,20433,16304,20018,20833,20614,18463,17804,22136,22122,20804]),(816276,[20465,22771,27118,12955,10169,27924,25035,20727,15225,26988,23658,13836,24961,24411,13605,5863,14546,20141,24454,23973,22530,14713,15868,20289,26362,20340,17510,19708,22845,19301,25961,17951,24956,26923,31158,19475,8869,13020,28182,21490]),(873187,[23644,19128,21638,14844,28870,20752,15780,19998,18192,17361,8289,22840,19036,24539,22612,15113,19675,31029,27233,19226,11344,21965,26483,28844,19060,22976,23614,15299,20075,33685,25725,35095,18503,24768,25816,24959,22947,19187,18969,24074]),(786651,[21290,27757,30007,17159,22839,17631,18928,29686,24572,16774,20564,15323,26171,11684,31151,19354,20630,17157,27979,13375,19376,15967,21628,12503,19881,18083,14326,13643,9985,21606,31433,9552,18042,15154,12119,20431,20937,21455,15162,25337])]
private def n3_11 : LNR := [(821382,[22090,22533,19171,20676,22359,19353,20013,22345,16354,21418,23386,21545,19313,18666,20613,19251,24017,19698,20969,18881,21614,25018,17846,22780,17456,19240,18156,18479,25403,19472,18727,16564,20852,26626,20532,16126,21111,24893,18612,19224]),(821484,[14503,25648,29505,31759,27639,20390,19621,12402,19074,14663,27986,25858,8568,15166,27887,16050,18668,16090,20736,29815,19049,15930,21870,12211,24168,18527,18610,20543,19671,13777,21832,32225,23359,19400,20042,9475,18771,19398,24928,25670]),(818905,[13365,31380,11013,16690,21396,13786,18948,18232,21185,20135,36126,20711,29850,24153,14745,29633,18062,15647,18986,20162,13349,19271,19764,20679,22539,25036,20754,16551,28864,23213,17317,24926,19887,9870,14745,24343,11996,22627,23186,25783])]
private def n3_12 : LNR := [(831563,[23997,20827,22510,20544,21535,20789,16732,20873,23030,20270,19396,22735,20593,22516,17025,20563,19100,23696,18409,23309,25638,25935,23102,17682,20734,23369,20439,19290,23545,19483,18951,16330,17123,24666,18448,17348,18507,20921,20319,21284]),(811802,[23337,9009,12032,20357,10697,21090,19414,23442,26106,24119,22441,12932,19974,22435,30293,20650,20710,23225,9585,19182,18058,27166,22224,8230,13441,14923,32458,22670,20174,23884,21269,24382,27316,14982,29012,13547,21437,16625,21005,27969])]
private def n3_13 : LNR := [(808038,[22600,16945,23708,20369,21965,17229,16228,20179,18435,17889,21921,17303,18207,16675,18960,22348,20520,20385,19253,21891,19955,23957,19820,25729,16175,21237,17193,23533,23856,24219,21527,18665,22038,22801,18298,17354,18410,19437,21027,19797])]
private def cN3 : List (List (Nat × List Nat)) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13]
private theorem okm_3 : s105Meta cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 40 cN3 = true := by decide
private theorem okc_3_0 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20382 16617036960 cN3 0 2 = true := by decide
private theorem okc_3_1 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20382 16617036960 cN3 2 3 = true := by decide
private theorem okc_3_2 : s105Hoist cSh3 cWKz cBKz cU3 268435456 20382 16617036960 cN3 5 9 = true := by decide
private def cP4 : List Nat := [1,2,3,4,5,6,7,10,11,13,14,15,16,20]
private def cB4 : List Nat := [0,175,0,165,0,0,0,0,0,0,0,165]
private def cA4 : List Nat := [0,4,0,4,0,0,0,0,0,0,0,4]
private def cWK4 : List Nat := [40000,43500,40000,43300,40000,40000,40000,40000,40000,40000,40000,43300]
private def cBK4 : List Nat := [20000,15000,20000,15000,20000,20000,20000,20000,20000,20000,20000,15000]
private def cSh4 : LNN := [[11,0,1,1,6,2,3,11,7,9,10,8,7,3],[0,11,0,1,5,6,2,10,11,8,9,9,8,4],[1,0,11,0,4,5,6,9,10,7,8,10,9,5],[1,1,0,11,3,4,5,8,9,11,7,11,10,6],[6,5,4,3,11,0,1,2,3,5,6,7,8,7],[2,6,5,4,0,11,0,6,2,4,5,11,7,8],[3,2,6,5,1,0,11,5,6,3,4,10,11,9],[11,10,9,8,2,6,5,11,0,1,0,2,3,7],[7,11,10,9,3,2,6,0,11,1,1,6,2,11],[9,8,7,11,5,4,3,1,1,11,0,4,5,9],[10,9,8,7,6,5,4,0,1,0,11,3,4,8],[8,9,10,11,7,11,10,2,6,4,3,11,0,2],[7,8,9,10,8,7,11,3,2,5,4,0,11,6],[3,4,5,6,7,8,9,7,11,9,8,2,6,11]]
private def cU4 : LU1 := [[(5,11,13,20000),(5,11,13,20000),(3,10,12,20000),(7,8,13,20000),(7,8,13,20000),(3,10,12,20000),(5,11,13,20000),(3,7,11,20000),(3,7,11,20000),(5,11,13,20000),(6,9,13,20000),(6,9,13,20000),(2,8,10,20000),(2,8,10,20000),(6,10,11,20000),(3,10,12,20000),(3,10,12,20000),(6,10,11,20000)],[(4,6,7,20000),(6,11,13,20000),(6,7,11,20000),(6,7,11,20000),(6,11,13,20000),(4,6,7,20000),(4,6,7,20000),(4,6,7,20000),(3,7,9,20000),(3,7,9,20000),(6,11,13,20000),(6,11,13,20000),(6,7,11,20000),(6,7,11,20000)],[(6,8,11,20000),(6,8,11,20000),(6,8,11,20000),(6,8,11,20000)],[(5,9,11,20000),(5,9,11,20000),(6,9,12,20000),(6,9,12,20000),(6,11,12,20000),(6,11,12,20000)],[(7,8,12,20000),(7,8,12,20000)],[],[(9,10,11,20000),(9,10,11,20000)],[(10,11,12,20000),(10,11,12,20000)],[],[],[],[],[],[]]
private def n4_0 : LNR := [(314819,[8389,9501,10844,9466,8491,10350,9649,10597,11006,9748,11138,10376,10604,10722,11423,11333,6958,12648,10733,10883,8975,9572,9276,10350,9293,7103,7849,8410,8079,9111,11653,10289]),(325162,[12355,9676,8052,6992,12066,10136,16374,13004,6032,7968,12069,6828,11149,14731,9257,10786,8762,10387,10772,9977,5126,13332,11626,13971,14148,8818,7711,8582,14813,11347,2100,6215]),(312038,[6801,8857,6727,8553,9863,10815,8246,12973,10230,12897,10629,10593,14000,10917,11932,7456,12967,1455,9219,10278,12454,7014,1862,8958,12444,8329,10102,5344,14446,12213,11286,12178]),(323125,[9451,5317,6880,6021,10141,14224,9149,10002,10225,12031,9204,10558,17321,13039,11426,7733,15535,5437,9767,10546,14723,5188,3836,11214,9719,9296,9856,4959,13601,13620,12380,10726]),(335140,[12026,8474,8817,14313,11019,10296,11888,9142,5911,14432,12299,12283,7888,12626,10283,6314,11879,15075,6334,10399,12625,9608,14828,8967,7541,11144,15859,3266,8861,5818,10489,14436]),(310992,[12900,5547,12058,14147,10080,6604,10311,12702,12067,10024,7898,8862,12888,11451,9160,6515,8966,3807,7521,7644,7566,12731,15826,6811,9370,12209,5922,11273,8363,9113,15030,5626]),(342660,[15102,16511,16316,14297,7724,8505,4614,12245,9171,12271,7163,13677,12635,11531,9703,14347,15081,11591,10760,12250,10319,11616,6644,9368,7461,8239,11108,8968,10085,11932,6225,5201]),(330761,[7689,10749,9976,13259,11728,10789,11240,7726,13852,6034,12752,10594,11216,6856,4773,16523,10379,10690,9808,8186,14338,7991,13005,3495,16545,11295,5469,10116,14366,7676,7683,13963]),(343774,[11059,10973,13981,9718,6135,13130,14906,5461,7321,15817,7559,15180,7920,5243,14273,9269,7235,7122,11099,12718,10083,8559,11782,12874,10790,10651,7176,14817,12267,14367,9223,15066]),(321600,[11499,12533,14417,6033,10400,6578,11065,6575,7563,11365,14748,6700,11545,9378,5838,7379,9845,10481,11845,4891,16507,12757,6262,14863,7612,10272,10838,15047,8264,6358,11970,10172]),(319424,[14680,11028,4063,4044,10437,12271,5919,11119,13411,11292,7847,10221,10427,5574,7155,8291,11787,11815,17861,7137,5509,15576,12369,6613,10486,11169,12011,8354,5981,12124,9067,13786]),(317338,[6865,10985,10954,10780,12983,5784,11550,8301,6372,9214,4853,6928,10447,8988,10190,12242,10105,13712,11035,10252,5342,3044,9912,7881,11257,9944,18155,14110,11428,10914,14155,8656]),(343914,[7841,11280,12136,10793,2999,15448,12356,8540,9125,15738,7242,13083,7971,8364,12308,12791,8241,5491,11585,10962,7757,10229,12543,13090,7855,13404,9033,15444,13987,10615,10761,14902]),(336363,[14558,13270,17005,15881,6878,11130,6357,12539,13424,7189,7298,10360,10720,9870,7952,13702,15427,9223,10573,14377,11041,10631,7963,11581,5351,6441,13808,8978,9421,10161,4272,8982])]
private def n4_1 : LNR := [(318433,[7691,9977,10535,8979,10480,10187,10587,13473,12006,10514,9575,9005,10080,8152,10743,11081,10585,12601,8288,11420,10912,9125,8665,11301,9205,9727,7818,9418,7956,8917,9182,10248]),(330287,[12869,12292,11330,3233,12626,9147,13437,10189,7842,6236,9955,4891,10982,15511,11299,11778,8386,9391,9179,13313,7780,10961,14243,13836,12563,10099,9852,6766,15309,10624,4396,9972]),(302532,[6851,7599,8399,8117,10791,10343,8335,7755,11358,12322,11689,9421,12808,9711,14351,9032,12492,0,9203,10302,12262,8041,2117,7321,10729,8443,11712,4583,14280,12049,10238,9878]),(339065,[10427,6895,10242,8898,6113,12796,5543,10320,10319,5259,14962,14141,9301,9286,15276,6546,11321,14473,10440,14495,10086,12727,10101,10171,14536,12711,11034,12809,12005,8419,13556,3857]),(332181,[11093,9259,8166,12862,10250,11396,11820,12421,7483,15295,13388,14045,7860,11239,11033,7593,10079,12694,4746,6384,11837,10404,14675,8224,8594,10631,17100,5751,10367,5611,7099,12782]),(318322,[14346,6982,11540,11218,10480,5553,8327,13371,15530,11944,8129,9929,13487,12276,10632,5602,8232,4311,6525,7704,8994,10269,18120,7983,8922,10470,4850,14197,7916,10143,13486,6854]),(338225,[13440,9365,8400,5437,13433,8284,10386,10046,12141,9218,6835,13384,9835,5083,9480,6579,12851,11100,17398,10555,9593,17475,10259,8165,12162,11639,10888,6977,5117,15465,10785,16450]),(327623,[7630,9464,9002,14508,9461,12742,10623,7874,11984,5297,14061,9016,12027,9164,3030,15372,8815,10533,11870,10843,13388,9304,11805,2957,14002,10350,7119,11505,12948,8171,7545,15213]),(313268,[7336,11008,10199,8114,13525,7690,9763,9321,5279,11249,4761,9269,12431,7799,6806,11653,8115,13877,10594,10151,5701,2416,10489,8460,12835,10225,17124,12690,10732,11877,14642,7137]),(330775,[11931,12984,13515,7812,13747,7197,10755,4513,13119,11480,14200,9711,12574,11038,5719,6983,9485,11105,10934,5179,12541,10877,5012,15782,7104,12883,10382,14846,11076,6077,9759,10455]),(336444,[8415,8688,15486,8224,10924,7924,11148,5448,12206,13073,15068,9619,8977,13621,4511,9304,13676,12321,13068,5261,10364,12958,6666,16825,8808,9686,10982,14237,9835,6069,13750,9302]),(310733,[5738,10543,9854,11546,10857,5868,13533,12901,5965,8818,6736,9987,10030,9568,7904,8205,5499,12299,15272,10126,7200,2373,9227,7926,10651,7800,16196,13657,10452,12176,13408,8418]),(330906,[8546,12432,7091,15893,12710,11646,5581,8467,9155,9026,8897,8791,2782,14005,10600,12543,8100,12030,8960,6781,13275,11710,10698,13892,10445,11957,7067,7437,8024,17615,15042,9708])]
private def n4_2 : LNR := [(318722,[7284,9542,9999,9006,12085,11320,11854,11060,11139,10887,9088,9565,9519,10510,11567,10870,9811,12506,9147,12173,9777,11013,8350,8017,8045,9314,8463,10605,7995,8503,9392,10316]),(328427,[9746,12780,12041,5704,9149,9423,11811,9959,6141,9342,11675,3444,9645,18220,11416,8971,8544,10077,11318,12773,6493,12565,13497,12545,16303,11923,8985,6821,11967,10392,4509,10248]),(336140,[8016,10578,8363,14980,15241,12146,6449,10327,9436,7370,7742,10948,6578,11974,11089,12900,6863,11307,7582,5892,14423,13558,11294,16470,11638,7864,8482,9673,8179,16464,11993,10321]),(344715,[11539,6134,9686,9346,9111,11015,7377,12483,10607,4734,15913,14106,8375,8338,14963,7547,10816,13118,10440,14315,11414,10659,7876,10104,12752,15548,12157,14765,12749,10094,10788,5846]),(338826,[13544,8568,7130,14449,13259,10609,11043,10736,8278,14924,14280,11708,10495,8742,14234,7982,12217,12926,6477,7304,9270,8142,14957,11470,7882,10189,16232,4885,10340,4371,7819,14364]),(343725,[9718,14092,16515,5936,13313,7072,10904,7336,9385,13265,17010,9046,12127,10190,6522,10066,13426,9323,9446,5337,12558,13523,7272,13883,7536,11521,10506,15244,8140,8403,13843,11267]),(323463,[14214,10831,5508,4196,9946,11323,7889,12090,12097,9594,7352,9742,9412,6476,9046,7236,12775,10851,18238,6487,8347,14195,11359,7288,10805,12797,12023,9058,4627,13159,9875,14627]),(351521,[10924,13521,9983,11175,4791,13934,14868,7811,9239,13583,6253,16263,9075,9703,12866,9797,8175,8604,13281,12286,8653,10347,10869,14585,8305,10403,6259,14393,15205,8780,13138,14452]),(307915,[7776,9085,12385,11607,12787,7574,12939,7938,4642,9651,5756,9094,11246,6161,8678,9076,6800,12276,13011,9816,6071,3058,9888,8335,13263,7649,16517,12466,10306,12122,12487,7455]),(307963,[12077,9034,2701,5964,6145,5835,9597,10194,13145,6716,9106,9943,10490,4866,8777,10450,11422,10785,15624,9096,7891,13837,10922,12098,9383,10834,11540,9456,3132,13692,8214,14997]),(340028,[10597,13572,15679,7915,11736,7913,13705,8849,11980,13538,15207,6558,10701,9237,6064,7969,9946,9961,10486,4566,15895,13592,5429,13694,7829,11672,11960,14307,9778,9179,11592,8922]),(348277,[11989,8433,10017,6906,10277,11071,5712,12350,11459,7098,15363,14953,8557,6850,15116,8604,11550,12442,9061,15986,12967,10658,10418,12377,14751,12405,11037,14317,11151,8574,11814,4014])]
private def n4_3 : LNR := [(325199,[11307,10830,7300,9624,11041,9660,13293,11784,10216,10802,9825,10194,8441,11882,11373,12113,10434,11327,8783,10407,9589,10484,7081,8757,10097,9406,8601,11829,8414,9103,10976,10226]),(348702,[14257,14845,14682,15688,10035,10319,6558,11159,9986,11883,7016,13593,14112,11977,8908,15633,13330,9875,11624,14048,10586,13038,7915,8387,7090,9222,12837,9594,8614,11967,4399,5525]),(332314,[6652,10941,7158,16254,15276,15654,6521,8508,10647,8031,8863,8045,5371,12027,11665,9707,8386,11220,9600,5296,13728,12321,12246,14560,10512,7399,8913,10971,8390,16859,11475,9118]),(344990,[9920,7417,10624,9900,9879,11481,9359,11972,9349,3846,11071,14229,7255,6933,12389,7378,11710,11751,10073,17655,13707,14812,9428,12087,14673,14050,12536,11429,12230,6591,14754,4502]),(314819,[6726,10611,14029,9121,12556,7610,9905,11180,4996,9131,6133,10529,9551,9910,7476,11031,7580,12745,13066,9042,6049,1639,9724,7524,11311,8926,17336,12086,10985,11377,16140,8794]),(323819,[10489,12355,13864,5459,12137,8607,9402,4452,9757,11872,15970,9958,12040,9626,3734,10133,11643,9781,7155,5556,9872,12445,7439,15776,7517,10307,11141,15258,9263,8283,12937,9591]),(349584,[10238,8631,12662,11431,11033,8903,14964,6355,16481,6399,11314,11420,10818,7404,6348,14588,12544,13784,10499,9717,15685,9831,13336,3650,15029,9619,7583,9231,14503,10919,8777,15888]),(342637,[8958,11386,10860,10406,2873,15077,13588,8706,7833,16526,6674,13210,8737,6833,14080,12311,8247,7222,13120,10592,8871,10012,13207,12972,7926,11878,7095,15758,15534,9929,9362,12854]),(348741,[8367,9784,11307,14033,10220,9895,11830,10375,13624,5828,15863,8880,13692,6903,5417,17260,8696,12573,9572,10057,13550,9586,11936,5028,13947,10663,5916,10653,15064,11288,11060,15874]),(314784,[15285,10885,5270,5008,10754,13247,6123,12051,12881,11675,8472,8600,9229,3616,6630,8439,11989,11153,18192,8334,6531,13048,11719,8191,9659,9753,11169,7884,5815,11510,8980,12692]),(326640,[10137,9045,6639,15443,11461,9057,10985,11882,4754,14166,14180,13636,11125,9540,9880,5985,12325,14106,6479,9476,10875,7971,14323,11096,7240,11522,13217,4500,8872,4950,7787,13986])]
private def n4_4 : LNR := [(311221,[9395,10228,10069,7889,10861,12051,11696,10431,12070,10333,9656,9899,8648,9305,11117,11722,9079,11112,8355,11281,9076,9519,8991,9433,7684,7529,8882,9652,7832,8045,10504,8877]),(324197,[8899,14927,10448,6021,12156,9450,14251,10747,5934,5011,10987,7114,10005,15919,10169,8164,9711,7951,9520,13949,6106,12230,13843,13765,12320,10993,7759,7843,12756,10348,4102,10799]),(301156,[5920,6904,7182,8137,11548,9097,9804,6034,8939,12118,11338,13766,14453,10733,10510,6827,12665,2649,8148,11409,10618,8587,3455,6561,10842,6360,9778,4959,14132,15590,11182,10911]),(316020,[13651,4353,10397,13192,10070,3485,9426,11736,14392,12164,9520,8294,11895,13089,10193,6369,7359,5549,10508,10390,10251,9950,17301,8099,7065,10422,5114,13292,8951,9776,13043,6724]),(345007,[14608,13979,13773,16389,7080,10081,6778,10910,9830,10573,6754,11359,14987,12201,9707,12908,15303,12618,11713,14555,9079,11686,6729,10367,6832,5850,11944,11228,8926,12531,5823,7906]),(351389,[9850,8196,9937,9498,8711,12743,9224,11787,12042,5601,15788,14920,7918,9316,14043,6802,10690,11402,9861,16161,12689,11166,9206,10426,15083,14144,14589,15233,9590,9117,10364,5292]),(330324,[11656,11628,9177,13255,8327,10200,12365,12139,8071,14264,13072,9855,10733,8795,10730,4686,9263,15198,2981,8402,12329,10882,13506,8911,8089,12378,15524,3027,10258,8499,9072,13052]),(336464,[12523,12265,9256,11851,5184,15380,12194,7251,10138,15078,4993,14824,8341,8421,11711,10602,7099,6109,9744,9667,7537,9059,9372,13272,10164,14265,8366,14304,15466,8698,9526,13804]),(311212,[7610,9847,13102,10657,11581,5022,10161,12133,9917,7641,5794,6843,8425,7412,10556,10054,7142,12501,15161,8560,7796,977,10018,10757,11176,9648,16652,8988,14071,10611,12296,8103]),(331448,[12006,12136,11536,9409,4764,14293,9934,8182,6077,15140,5530,13219,9039,6262,13780,11768,6866,6958,11111,10350,11075,7219,11376,12587,9605,14475,6301,15083,13460,8619,9290,13998])]
private def n4_5 : LNR := [(315915,[8545,9980,10917,9323,10243,10778,10927,11923,11412,10616,8986,9313,9190,10643,11592,11038,8441,13004,8935,11260,9918,10041,7642,8544,9503,9588,7288,9880,7474,8054,10059,10858]),(332741,[9582,12559,14428,4579,11475,9019,13485,10704,6325,6548,12550,6841,9492,17637,11336,8405,10055,9032,9316,12323,6158,10887,13906,13663,14914,10979,8428,8187,11806,12657,4315,11150]),(320851,[10556,10225,5862,13038,6962,8914,11604,9927,9519,15598,14285,11986,8029,9222,9290,7152,11056,13825,1766,10893,11389,8561,15199,9451,8213,10775,17145,5949,7527,9006,6032,11895]),(322410,[13062,5300,11550,13864,10125,5319,9694,13297,14677,10977,11358,8899,12491,12347,9411,7370,8594,5291,9631,9958,7828,10301,17208,9589,6497,10065,4715,11477,8631,10830,14815,7239]),(358655,[9570,12724,7203,16285,16002,14947,6614,10597,10935,9548,10570,5010,9626,11682,12150,12946,7518,12192,6911,7641,12633,13831,10501,14149,10526,9980,10302,11029,11593,16917,14371,12152]),(348006,[12135,5925,10530,8424,10121,10315,4527,13023,9700,6314,14092,14838,5742,9353,13614,7495,13054,13467,9362,15861,11479,11774,9106,10497,14470,12615,11479,16354,13630,8993,12341,7376]),(342327,[10565,11544,12485,13033,8718,11246,14061,9202,14917,4111,12661,10682,11596,6575,5261,15153,11497,11066,11081,9187,14057,8081,12964,4542,13911,8513,8079,8581,15046,9647,9680,14585]),(353392,[8693,11238,12678,11889,6239,14960,14241,7655,8051,17239,6633,13366,9646,5097,12188,11319,9126,7555,12810,14277,9614,10099,12529,14258,10928,14448,7442,12754,11435,11366,11458,12161]),(323085,[5555,10883,10106,10885,11758,4833,11749,9329,9340,9482,4398,8386,12278,9783,11332,11183,9609,13438,12652,9783,5670,3272,10357,10146,11800,9010,18589,13086,10927,10935,13839,8692])]
private def n4_6 : LNR := [(327319,[10258,8488,10457,11027,10540,10062,10335,11022,9178,11583,10586,7499,10984,11004,12392,12107,7861,10936,10123,11843,10109,11591,7169,8343,10842,10554,9642,11455,7480,9438,10507,11904]),(342266,[9582,6868,9444,10325,7373,12127,5410,8991,13457,6642,15876,14841,8232,10023,11957,6074,10035,15768,11746,16035,7794,12605,8930,12300,16216,12232,11571,12913,12544,6989,13121,4245]),(333150,[11048,10358,4689,14224,7339,7279,12095,13434,9535,13263,14158,12304,10795,7884,10597,9669,10687,13289,4062,8803,10846,10632,13331,14675,10668,10329,16304,4392,8641,5927,7328,14565]),(328431,[16075,14031,14744,15824,9479,11250,5602,11475,10464,10449,5761,10210,11410,9736,6374,10559,14470,10377,12045,15565,12821,9661,7683,9210,6303,5885,12076,8935,8466,10182,3996,7313]),(336531,[9203,13111,5576,15243,13143,13381,6606,5241,10898,4803,7850,6482,6621,13714,13412,13692,10007,10572,7566,6841,13464,10942,12142,13548,7400,11129,11153,10733,9048,18269,14756,9985]),(320627,[12967,9949,6452,3679,10295,10752,7707,12850,13200,10424,8654,11132,7937,6338,6829,7139,11528,11179,18733,6565,6510,13584,10199,6840,11566,14986,10944,8165,6020,15055,7367,15082]),(349230,[9190,10170,10366,11336,10721,10837,14478,8742,11894,7144,13308,10818,11276,8570,6566,18253,14877,12494,11264,8641,15773,8276,14283,2892,14498,7920,6256,12066,13407,9438,10561,12915]),(306746,[9927,11718,13737,6620,10245,7420,11081,4100,7527,11005,14934,8513,10152,9352,4869,9418,9576,9631,12951,4050,14718,13424,7277,14960,6077,7888,10138,12926,8533,3621,12289,8069])]
private def n4_7 : LNR := [(326524,[9279,9367,9820,10789,10577,13292,12496,11684,11892,9147,11169,10588,8571,11729,12043,11387,11184,9749,11552,9061,8976,9946,8729,8350,7449,9804,10460,11077,7889,8985,9505,9978]),(324063,[11701,11296,16197,6788,10223,11905,11981,11991,10714,5459,9659,2477,6569,14224,10016,9104,9197,8426,10289,12026,6992,10926,13248,14033,13000,9232,11842,4448,15245,9428,4966,10461]),(299899,[8041,8718,6430,7622,8383,9954,8084,8386,10157,13137,10738,10379,12647,10068,13403,9068,11854,3003,9242,9449,13441,7454,1404,7533,13186,8011,9826,3602,12603,13143,11613,9320]),(340923,[10417,10237,12323,4858,13208,9605,14443,10653,8200,9841,12893,3014,8554,16198,11252,12937,8556,8320,10107,15611,6492,13213,13324,12773,11030,12846,10373,6077,14179,13288,5996,10105]),(319929,[12575,3640,9886,9494,10314,9274,10312,13425,12902,11827,4027,9469,16761,14951,7794,6987,10896,7342,7778,7759,10633,9667,18295,9146,9556,9854,5828,13501,9002,8746,12432,5856]),(334333,[14928,14033,12673,17183,7521,7116,5826,10437,7669,8957,6661,11874,15962,11737,10005,14811,13137,11096,11507,13422,10142,12210,6756,11588,6375,8538,10592,10861,8932,11524,2896,7364]),(343258,[11913,12182,11788,11003,3199,14903,13565,7205,7660,15981,7487,12076,7664,7023,13503,8962,8656,8569,11862,10593,8344,9416,11671,13429,8480,11506,6615,14662,15419,12616,11367,13939])]
private def n4_8 : LNR := [(312093,[10507,9514,10823,9147,9552,9819,11602,11142,9518,9905,9870,10269,7877,10795,11861,13264,10001,11096,8270,9012,8537,9504,7354,8345,10150,10521,7808,9533,7432,8976,10444,9645]),(309346,[5971,8186,5566,7913,9127,9873,10968,11161,9942,12351,10866,10891,13684,10582,10748,9140,13979,1031,9355,11612,13526,8958,3689,8397,7309,10121,10985,4838,13749,13855,11693,9280]),(314308,[7575,8650,6852,7916,9775,11496,7667,9892,10497,11970,13101,11242,14451,12528,13238,8015,12106,1671,10306,11443,12207,6929,2756,8241,11155,6169,10923,5668,13144,11580,12777,12368]),(325871,[8853,8417,8492,15496,11537,7994,11037,10277,5719,15716,13198,11527,10990,7952,12864,7819,12679,13562,7064,6934,9485,11156,14890,10001,9117,11310,14854,3470,10491,3441,6738,12791]),(319036,[13282,5962,11725,11820,9921,4274,7872,10311,15952,11868,8511,9285,12074,14145,10671,7716,8583,3934,8093,10519,9994,9458,17878,7426,9073,10194,7324,13178,7021,9621,13269,8082]),(341898,[9677,9869,10779,10984,9955,10852,11652,6599,13721,6704,11868,11432,12453,9743,4797,15403,10822,13203,11282,10314,15053,8799,13422,3619,14586,8387,6991,9580,14602,8024,11598,15128])]
private def n4_9 : LNR := [(311237,[8818,9099,11517,8512,11382,11723,10061,9151,11224,8337,10271,9342,10400,9319,12423,11512,9313,10842,8299,11041,7937,9513,8930,9620,6954,9812,8780,9950,8211,8250,9507,11187]),(329685,[11047,10143,12942,7421,13163,10467,13824,12225,5916,8446,13421,6323,5338,15383,7504,10802,9794,7959,13200,13098,5275,11337,12169,14279,14382,12044,6825,5826,12319,11329,5931,9553]),(335982,[8310,11731,6573,16597,16198,14677,6711,7937,9543,8334,9911,8574,4625,12224,12715,11125,8297,11254,8992,5557,14374,10623,12044,12991,8321,9667,8924,11206,9023,18869,10912,9143]),(348890,[9828,7134,10516,8718,9514,12538,5564,13242,10249,5701,14062,14666,7666,8073,13470,8703,11329,13241,10921,16585,12454,13120,10368,10612,13775,12720,12585,13016,13338,7444,13899,3839]),(313291,[7697,12025,14248,6610,10511,5430,9439,7787,8275,11979,14611,11148,10443,10317,5798,9654,11079,11022,9403,1435,10952,15477,6256,13081,8636,8207,9935,15345,11800,8109,9025,7557])]
private def n4_10 : LNR := [(314818,[8613,11346,10396,8813,12047,11597,12009,11372,10518,8777,9218,10608,9739,8219,11363,10773,11343,9547,7598,11184,9923,9574,8954,9182,8699,10422,8540,10906,6675,8854,8441,9568]),(339404,[15119,13322,14800,16045,5881,7987,6839,11280,10347,12275,8911,10643,13197,12375,8870,12737,12627,12426,13549,15148,12927,11047,6164,10135,6240,7018,9960,9768,7913,13276,3875,6703]),(338882,[8178,8662,7910,12359,13932,18025,7310,9543,10001,8931,4906,9478,9999,15031,9878,9839,10081,13182,7751,4614,15894,10610,12046,15878,10463,9593,8974,9463,8969,16668,12318,8396]),(328158,[5319,10743,9859,11306,14579,6462,12436,12870,9938,11649,5190,7355,10700,8591,7338,10544,7280,11744,13191,12965,8785,3057,9353,10539,12427,9191,18086,13136,12117,9833,13669,7906])]
private def n4_11 : LNR := [(323895,[8989,12792,9865,7983,10107,11765,9417,12037,12155,11351,10149,10650,9490,10321,10884,13051,8813,10968,9283,10705,9672,9940,10128,9820,8881,9281,9562,7925,8497,8064,12547,8803]),(328338,[12633,10851,9897,4879,12244,10479,15312,10229,6322,7718,10674,4361,6911,16329,9715,10612,10384,7553,10065,16295,7542,12812,13083,14428,14199,8865,9159,6584,13180,9520,5824,9679]),(321631,[12984,7678,12225,13472,11030,8725,9782,13566,11379,9939,7402,9355,14728,12606,10385,4718,8591,3786,7664,9083,8992,12576,17130,5697,11595,8976,5894,14010,5785,8990,15286,7602])]
private def n4_12 : LNR := [(309148,[8204,10150,10137,8873,9438,9340,10707,9594,10626,9577,8705,9984,9509,10783,11123,10334,9871,13113,9294,10606,9109,10600,7977,9292,7784,10703,6493,8591,8861,7867,11455,10448]),(338103,[10535,12361,6861,14437,10452,10308,12527,11145,10612,13161,12507,12999,11519,9875,11514,5852,9605,13755,2884,7467,9252,11407,14309,11188,8510,11620,16639,4820,12558,5959,7208,14257])]
private def n4_13 : LNR := [(317935,[10297,10430,10358,8820,11262,12152,12447,10999,11362,10052,10648,8531,8759,10993,11561,10470,10134,12306,9002,9869,9004,8528,8145,7275,7658,11268,8312,10739,8709,9372,9344,9129])]
private def cN4 : List (List (Nat × List Nat)) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n4_12,n4_13]
private theorem okm_4 : s105Meta cP4 cB4 cA4 cSh4 cWK4 cBK4 cU4 8192 32 cN4 = true := by decide
private theorem okc_4_0 : s105Hoist cSh4 cWK4 cBK4 cU4 67108864 10239 3354787872 cN4 0 2 = true := by decide
private theorem okc_4_1 : s105Hoist cSh4 cWK4 cBK4 cU4 67108864 10239 3354787872 cN4 2 3 = true := by decide
private theorem okc_4_2 : s105Hoist cSh4 cWK4 cBK4 cU4 67108864 10239 3354787872 cN4 5 9 = true := by decide
private def cW4 : List (Nat × Nat × Nat) := [(1,5,5692),(3,1,12198),(11,1,9976)]
private def leafMasks : List Nat := [1159038,1161979,1158654,1163151,1174782]
private def leafWits_10 : List Nat := [417632,12833,326306,211234,316195,450500,41250,103396,41252]
private def leafWits_11 : List Nat := [304833,313632,410146,107234,232355,158500,21090,21092,123556,427712,26852,252099]
private def leafWits_12 : List Nat := [155872,214692,356099,81185,143712,359075]
private def leafWits_13 : List Nat := [21505,103392,234915]
private def b2n (b : Bool) : Nat := if b then 1 else 0
private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 \/ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  . exact ⟨0, 1, by simp [ha]⟩
  . exact ⟨1, 0, by simp [hb]⟩
private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
private def zmod5List : List (ZMod 5) := [0, 1, 2, 3, 4]
private lemma zmod5List_mem : ∀ r : ZMod 5, r ∈ zmod5List := by decide
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 \/ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
private def lineCount (E : Finset F2) (a b r : ZMod 5) : Nat :=
  (E.filter fun x => a * x 0 + b * x 1 = r).card
private def maxLineF (E : Finset F2) : Nat :=
  dirListF2.foldl (fun best d =>
    zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) 0
private lemma foldl_max_le_iff {α : Type*} (l : List α) (f : α -> Nat) (init k : Nat) :
    l.foldl (fun b x => max b (f x)) init <= k ↔ init <= k /\ ∀ x ∈ l, f x <= k := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto
private lemma maxLineF_le_iff (E : Finset F2) (k : Nat) :
    maxLineF E <= k ↔ ∀ d ∈ dirListF2, ∀ r : ZMod 5, lineCount E d.1 d.2 r <= k := by
  have hgen : ∀ (ds : List (ZMod 5 × ZMod 5)) (init : Nat),
      ds.foldl (fun best d => zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) init <= k ↔
        init <= k /\ ∀ d ∈ ds, ∀ r : ZMod 5, lineCount E d.1 d.2 r <= k := by
    intro ds
    induction ds with
    | nil => intro init; simp
    | cons d ds ih =>
      intro init
      simp only [List.foldl_cons, ih, foldl_max_le_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      . rintro ⟨⟨hi, hd⟩, hds⟩
        exact ⟨hi, fun r => hd r (zmod5List_mem r), hds⟩
      . rintro ⟨hi, hd, hds⟩
        exact ⟨⟨hi, fun r _ => hd r⟩, hds⟩
  unfold maxLineF
  rw [hgen]
  simp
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
private lemma lineCount_le_maxLineF (E : Finset F2) (a b : ZMod 5) (hab : a ≠ 0 \/ b ≠ 0)
    (r : ZMod 5) : lineCount E a b r <= maxLineF E := by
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
private lemma maxLineF_affImage_le (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : maxLineF (affImage a b c d tx ty E) <= maxLineF E := by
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
  . rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [hcomp y]
  . intro hx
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
private lemma max5_perm_3 (a b c d e : Nat) :
    max5 (a, d, b, e, c) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega
private lemma max5_perm_2 (a b c d e : Nat) :
    max5 (a, c, e, b, d) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega
private lemma max5_perm_4 (a b c d e : Nat) :
    max5 (a, e, d, c, b) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega
private lemma foldl_max_zmod5 (f : ZMod 5 -> Nat) (init : Nat) :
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
private lemma mem_affImage_ref3 (S : Finset F2) (x : F2) :
    x ∈ affImage 1 0 0 4 0 3 S ↔ pair (x 0) (4 * x 1 + 3) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  . rintro ⟨y, hy, heq⟩
    have h0 : y 0 = x 0 := by
      have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
    have h1 : y 1 = 4 * x 1 + 3 := by
      have := congrFun heq 1; change 0 * y 0 + 4 * y 1 + 3 = x 1 at this
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h15 : (15 : ZMod 5) = 0 := by decide
      linear_combination 4 * this - y 1 * h16 - h15
    rwa [← h0, ← h1, pair_eta]
  . intro hm
    refine ⟨pair (x 0) (4 * x 1 + 3), hm, ?_⟩
    funext k; fin_cases k
    . change 1 * x 0 + 0 * (4 * x 1 + 3) + 0 = x 0; ring
    . change 0 * x 0 + 4 * (4 * x 1 + 3) + 3 = x 1
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h15 : (15 : ZMod 5) = 0 := by decide
      linear_combination x 1 * h16 + h15
private lemma mem_affImage_swap01 (S : Finset F2) (x : F2) :
    x ∈ affImage 4 0 0 1 1 0 S ↔ pair (4 * x 0 + 1) (x 1) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  . rintro ⟨y, hy, heq⟩
    have h0 : y 0 = 4 * x 0 + 1 := by
      have := congrFun heq 0; change 4 * y 0 + 0 * y 1 + 1 = x 0 at this
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination 4 * this - y 0 * h16 - h5
    have h1 : y 1 = x 1 := by
      have := congrFun heq 1; change 0 * y 0 + 1 * y 1 + 0 = x 1 at this; linear_combination this
    rwa [← h0, ← h1, pair_eta]
  . intro hm
    refine ⟨pair (4 * x 0 + 1) (x 1), hm, ?_⟩
    funext k; fin_cases k
    . change 4 * (4 * x 0 + 1) + 0 * x 1 + 1 = x 0
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination x 0 * h16 + h5
    . change 0 * (4 * x 0 + 1) + 1 * x 1 + 0 = x 1; ring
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
private lemma ordering_ne_gt_or_swap : ∀ o : Ordering, (o != Ordering.gt) = true \/ (o.swap != Ordering.gt) = true := by decide
private lemma zmod5_det_ref : (1 : ZMod 5) * 4 - 0 * 0 ≠ 0 := by decide
private lemma zmod5_det_swap : (4 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
private lemma zmod5_ref3_ne4 : ∀ y : ZMod 5, (4 * y + 3 ≠ 4) ↔ (y ≠ 4) := by decide
private lemma zmod5_swap_01 : ∀ x : ZMod 5, (x = 0 \/ x = 1) -> (4 * x + 1 = 0 \/ 4 * x + 1 = 1) := by decide
private lemma zmod5_swap_4 : (4 : ZMod 5) * 4 + 1 = 2 := by decide
private lemma zmod5_swap_2 : (4 : ZMod 5) * 2 + 1 = 4 := by decide
private lemma rowCmp_swap (a b : Row5) : rowCmp b a = (rowCmp a b).swap := by
  unfold rowCmp
  rw [compare_bool_swap a.1 b.1, compare_bool_swap a.2.1 b.2.1, compare_bool_swap a.2.2.1 b.2.2.1,
    compare_bool_swap a.2.2.2.1 b.2.2.2.1, compare_bool_swap a.2.2.2.2 b.2.2.2.2]
  simp only [ordering_then_swap]
private lemma gridLe_total (A B : Grid5) : gridLe A B = true \/ gridLe B A = true := by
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
private def l1Pts : List (List Nat) := []
private def l1P1000 : List Nat := []
private def l2Pts : List (List Nat) := [bP0,bP1,bP2]
private def l2P1000 : List Nat := [165,135,175]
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
      lid < 3 && getDNat p1000 k <= getDNat l2P1000 lid &&
      gridAffSubset a b c d tx ty (gridShiftAnd G hs.1 hs.2) (gridOfPts (l2Pts.getD lid []))
private def checkShiftWits (G : Grid5) (p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  allRangeBool 12 0 fun k =>
    if getDNat a4 k == 0 then true else checkOneShiftWit G p1000 k ws
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask (getDNat leafMasks oid)
private def stepGridLeaf (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridMaxLine G <= 4 && gridNoTwoEmpty G && gridFullDiff G &&
     gridClassifyH1 G == 4 && 1395 <= gridSumSq G && gridSumSq G <= 1398 && 10863 <= gridSumCube G && gridSumCube G <= 999999 then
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
      if detNat a b c d != 0 && oid < 5 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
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
private lemma halfShifts2_spec : ∀ k : Fin 12,
    (halfShifts2.getD k.val (0, 0)).1 < 5 /\ (halfShifts2.getD k.val (0, 0)).2 < 5 ∧
    f2OfNat (getDNat halfShiftsNat k.val) =
      pair ((halfShifts2.getD k.val (0, 0)).1 : ZMod 5) ((halfShifts2.getD k.val (0, 0)).2 : ZMod 5) := by decide
private lemma l1_bound_of_idx (lid : Nat) (hlid : lid < 0)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l1Pts.getD lid [])) -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((getDNat l1P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | _ + 0 => omega
private lemma l2_bound_core (G : Grid5) (pts : List Nat) (p_num q_den S T step n p1000 : Nat)
    (LH LG : L2M) (hgrid : G = gridOfPts pts)
    (hmeta : (∀ p ∈ pts, p < 25) /\ step > 0 /\ q_den > 0 ∧
      (pairsList pts.length).length <= n * step /\ p1000 * q_den <= p_num * 1000)
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ j < n, h2cSlice pts p_num q_den S T LH LG (j * step) step = true)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid G -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((p1000 : ℝ) / 1000) * Aval g ^ 2 := by
  rcases hmeta with ⟨hlt, hstep, hq, hlen, hmul⟩
  have hset : setOfGrid G = setOfPts pts := by rw [hgrid]; exact setOfGrid_gridOfPts pts hlt
  have hallIJ : ∀ p0 < pts.length, ∀ p1, p0 <= p1 -> p1 < pts.length →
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
  have hrat : ((p1000 : ℝ) / 1000) <= ((p_num : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hmul
  have hA2 : 0 <= Aval g ^ 2 := sq_nonneg _; nlinarith
private lemma l2_bound_of_idx (lid : Nat) (hlid : lid < 3)
    (g : F2 -> ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfPts (l2Pts.getD lid [])) -> g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g >= ((getDNat l2P1000 lid : ℝ) / 1000) * Aval g ^ 2 := by
  match lid with
  | 0 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero] at hg ⊢
    exact l2_bound_core (gridOfPts bP0) bP0 33 200 16 8 7 4 165 bH0 bG0 rfl (by decide) ok2s_0
      (fun j hj => match j with
      | 0 => ok2_0_0
      | 1 => ok2_0_1
      | 2 => ok2_0_2
      | 3 => ok2_0_3
      | _ + 4 => by omega) g hg
  | 1 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP1) bP1 27 200 16 16 7 4 135 bH1 bG1 rfl (by decide) ok2s_1
      (fun j hj => match j with
      | 0 => ok2_1_0
      | 1 => ok2_1_1
      | 2 => ok2_1_2
      | 3 => ok2_1_3
      | _ + 4 => by omega) g hg
  | 2 =>
    simp only [l2Pts, l2P1000, getDNat, List.getD_cons_zero, List.getD_cons_succ] at hg ⊢
    exact l2_bound_core (gridOfPts bP2) bP2 7 40 64 32 7 4 175 bH2 bG2 rfl (by decide) ok2s_2
      (fun j hj => match j with
      | 0 => ok2_2_0
      | 1 => ok2_2_1
      | 2 => ok2_2_2
      | 3 => ok2_2_3
      | _ + 4 => by omega) g hg
  | _ + 3 => omega
private lemma shiftWits_sound (pts p1000 a4 : List Nat) (ws : List (Nat × Nat × Nat))
    (hchk : checkShiftWits (gridOfPts pts) p1000 a4 ws = true)
    (ψ : F2 -> ℂ)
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
      . simp [hx0]
      . have hx1 : ψ (x + f2OfNat (getDNat halfShiftsNat k)) = 0 := by by_contra hne; exact hx hx0 hne
        simp [hx1]
    by_cases h0 : lidTp % 2 = 0
    . rw [if_pos (beq_iff_eq.mpr h0)] at htp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
      rcases htp with ⟨⟨hlid, hple⟩, hsub_g⟩
      rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
      have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
      have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
        (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
        (setOfGrid (gridOfPts (l1Pts.getD (lidTp / 2) []))) hsub ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000)
        (l1_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
      rw [Aval_gShift] at hb
      have hleR : ((getDNat p1000 k : ℝ) / 1000) <= ((getDNat l1P1000 (lidTp / 2) : ℝ) / 1000) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
      have hA2 : 0 <= autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
      nlinarith
    . rw [if_neg (by rw [beq_false_of_ne h0]; decide)] at htp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
      rcases htp with ⟨⟨hlid, hple⟩, hsub_g⟩
      rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hsub_g
      have hsub := gridAffSubset_spec _ _ _ _ _ _ (shiftSet S (f2OfNat (getDNat halfShiftsNat k))) _ hsub_g
      have hb := extraG_of_affImage_subset _ _ _ _ _ _ hdet
        (shiftSet S (f2OfNat (getDNat halfShiftsNat k)))
        (setOfGrid (gridOfPts (l2Pts.getD (lidTp / 2) []))) hsub ((getDNat l2P1000 (lidTp / 2) : ℝ) / 1000)
        (l2_bound_of_idx (lidTp / 2) hlid) (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) hsupp
      rw [Aval_gShift] at hb
      have hleR : ((getDNat p1000 k : ℝ) / 1000) <= ((getDNat l2P1000 (lidTp / 2) : ℝ) / 1000) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hple) (by norm_num)
      have hA2 : 0 <= autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
      nlinarith
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 5)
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
    refine sos105_sound_slices3 cP0 cB0 cA0 cSh0 cWK0 cBK0 cU0 16384 21254 32 cN0 okm_0 okc_0_0 okc_0_1 okc_0_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP0) cB0 cA0 cW0 = true := by decide
    exact shiftWits_sound cP0 cB0 cA0 cW0 hsh_ok ψ (by rwa [hGeq] at hG)
  | 1 =>
    have hlt : ∀ p ∈ cP1, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 1) = gridOfPts cP1 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP1 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP1 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP1 cB1 cA1 cSh1 cWK1 cBK1 cU1 16384 18367 32 cN1 okm_1 okc_1_0 okc_1_1 okc_1_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP1) cB1 cA1 cW1 = true := by decide
    exact shiftWits_sound cP1 cB1 cA1 cW1 hsh_ok ψ (by rwa [hGeq] at hG)
  | 2 =>
    have hlt : ∀ p ∈ cP2, p < 25 := by decide
    have hGeq : gridOfMask (getDNat leafMasks 2) = gridOfPts cP2 := rfl
    have hsupp : ∀ x : F2, x ∉ setOfPts cP2 -> ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hG, hGeq, setOfGrid_gridOfPts cP2 hlt] at hm
      exact hx hm
    refine sos105_sound_slices3 cP2 cZ12 cZ12 cSh2 cWKz cBKz cU2 2048 2640 26 cN2 okm_2 okc_2_0 okc_2_1 okc_2_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP3 cZ12 cZ12 cSh3 cWKz cBKz cU3 16384 20382 40 cN3 okm_3 okc_3_0 okc_3_1 okc_3_2 ψ hψ hsupp ?_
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
    refine sos105_sound_slices3 cP4 cB4 cA4 cSh4 cWK4 cBK4 cU4 8192 10239 32 cN4 okm_4 okc_4_0 okc_4_1 okc_4_2 ψ hψ hsupp ?_
    have hsh_ok : checkShiftWits (gridOfPts cP4) cB4 cA4 cW4 = true := by decide
    exact shiftWits_sound cP4 cB4 cA4 cW4 hsh_ok ψ (by rwa [hGeq] at hG)
  | _ + 5 => omega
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
private lemma card_eq4_le_gridMaxC4 (S : Finset F2) (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2) :
    (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card <= gridMaxC4 (gridOfSet S) := by
  have hc := cntEq5_dirCounts_ofSet S 4
  unfold gridMaxC4; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  simp only [dirListF2, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
private lemma gridMaxC4_le_two (S : Finset F2)
    (h : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card <= 2) :
    gridMaxC4 (gridOfSet S) <= 2 := by
  have hc := cntEq5_dirCounts_ofSet S 4
  unfold gridMaxC4; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  have h0 := h (1, 0) (by decide); have h1 := h (0, 1) (by decide); have h2 := h (1, 1) (by decide)
  have h3 := h (1, 3) (by decide); have h4 := h (1, 2) (by decide); have h5 := h (1, 4) (by decide)
  dsimp only at h0 h1 h2 h3 h4 h5; omega
private lemma gridNd2_ofSet (S : Finset F2) :
    gridNd2 (gridOfSet S) =
      (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
        2 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card).card := by
  have hc := cntEq5_dirCounts_ofSet S 4
  unfold gridNd2; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  let P : (ZMod 5 × ZMod 5) -> Prop := fun d => 2 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card
  have hcard : ∀ (p : (ZMod 5 × ZMod 5) -> Prop) [DecidablePred p],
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
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [← hlc S r]
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [hlc S (σ.symm r), σ.apply_symm_apply]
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
    . rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have : affMap a' b' c' d' tx' ty' (affMap a b c d tx ty z) = z := e.symm_apply_apply z
      rwa [this]
    . intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hmax_le : ∀ (A B : Finset F2) (pa pb pc pd ptx pty : ZMod 5), pa * pd - pb * pc ≠ 0 →
      B = affImage pa pb pc pd ptx pty A -> gridMaxC4 (gridOfSet B) <= gridMaxC4 (gridOfSet A) := by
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
        . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [← hlc A r]
        . simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [hlc A (σ.symm r), σ.apply_symm_apply]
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
        B = affImage pa pb pc pd ptx pty A -> gridHasEmp (gridOfSet B) = true -> gridHasEmp (gridOfSet A) = true := by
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
    . rfl
    . have := himp _ _ a' b' c' d' tx' ty' hdet' hS_back.symm h2; rw [h1] at this; cases this
    . have := himp _ _ a b c d tx ty hdet rfl h1; rw [h2] at this; cases this
    . rfl

  have hnd2_eq : gridNd2 (gridOfSet (affImage a b c d tx ty S)) = gridNd2 (gridOfSet S) := by
    rw [gridNd2_ofSet, gridNd2_ofSet]

    let dirs : Finset (ZMod 5 × ZMod 5) := {(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)}
    have hdir_mem : ∀ x, x ∈ dirs ↔ x ∈ dirListF2 := fun x => by simp [dirs, dirListF2]
    let pullDir : (ZMod 5 × ZMod 5) -> (ZMod 5 × ZMod 5) := fun dir =>
      let la := dir.1 * a + dir.2 * c
      let lb := dir.1 * b + dir.2 * d
      if la = 0 then (0, 1) else (1, lb * la⁻¹)
    have hpull_mem : ∀ dir ∈ dirs, pullDir dir ∈ dirs ∧
        (Finset.univ.filter fun r : ZMod 5 => lineCount (affImage a b c d tx ty S) dir.1 dir.2 r = 4).card =
        (Finset.univ.filter fun r : ZMod 5 => lineCount S (pullDir dir).1 (pullDir dir).2 r = 4).card := by
      intro dir hdir
      have hnz : dir.1 * a + dir.2 * c ≠ 0 \/ dir.1 * b + dir.2 * d ≠ 0 := by
        have hdnz : dir.1 ≠ 0 \/ dir.2 ≠ 0 := dirListF2_ne_zero dir ((hdir_mem dir).mp hdir)
        by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
        have hdet_d1 : (a * d - b * c) * dir.1 = 0 := by linear_combination d * h1 - c * h2
        have hdet_d2 : (a * d - b * c) * dir.2 = 0 := by linear_combination -b * h1 + a * h2
        rcases hdnz with hd1 | hd2
        . exact mul_ne_zero hdet hd1 hdet_d1
        . exact mul_ne_zero hdet hd2 hdet_d2
      have hsc_ex : ∃ s : ZMod 5, s ≠ 0 /\ s * (dir.1 * a + dir.2 * c) = (pullDir dir).1 ∧
          s * (dir.1 * b + dir.2 * d) = (pullDir dir).2 := by
        unfold pullDir; dsimp only
        by_cases h1 : dir.1 * a + dir.2 * c = 0
        . rw [if_pos h1]
          have h2 : dir.1 * b + dir.2 * d ≠ 0 := hnz.resolve_left (not_not.mpr h1)
          exact ⟨(dir.1 * b + dir.2 * d)⁻¹, inv_ne_zero h2, by simp [h1], inv_mul_cancel₀ h2⟩
        . rw [if_neg h1]
          exact ⟨(dir.1 * a + dir.2 * c)⁻¹, inv_ne_zero h1, inv_mul_cancel₀ h1, by ring⟩
      rcases hsc_ex with ⟨s, hs, hs1, hs2⟩
      have hpmem : pullDir dir ∈ dirs := by
        unfold pullDir; dsimp only; split_ifs
        . exact (hdir_mem _).mpr dirListF2_mem_01
        . exact (hdir_mem _).mpr (dirListF2_mem_1 _)
      refine ⟨hpmem, ?_⟩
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
      have hsc : ∀ dir ∈ dirs, ∃ s : ZMod 5, s ≠ 0 /\ s * (dir.1 * a + dir.2 * c) = (pullDir dir).1 ∧
          s * (dir.1 * b + dir.2 * d) = (pullDir dir).2 := by
        intro dir hdir
        have hnz : dir.1 * a + dir.2 * c ≠ 0 \/ dir.1 * b + dir.2 * d ≠ 0 := by
          have hdnz : dir.1 ≠ 0 \/ dir.2 ≠ 0 := dirListF2_ne_zero dir ((hdir_mem dir).mp hdir)
          by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
          have hdet_d1 : (a * d - b * c) * dir.1 = 0 := by linear_combination d * h1 - c * h2
          have hdet_d2 : (a * d - b * c) * dir.2 = 0 := by linear_combination -b * h1 + a * h2
          rcases hdnz with hd1' | hd2'
          . exact mul_ne_zero hdet hd1' hdet_d1
          . exact mul_ne_zero hdet hd2' hdet_d2
        unfold pullDir; dsimp only
        by_cases h1 : dir.1 * a + dir.2 * c = 0
        . rw [if_pos h1]
          have h2 : dir.1 * b + dir.2 * d ≠ 0 := hnz.resolve_left (not_not.mpr h1)
          exact ⟨(dir.1 * b + dir.2 * d)⁻¹, inv_ne_zero h2, by simp [h1], inv_mul_cancel₀ h2⟩
        . rw [if_neg h1]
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
        intro x hx; rcases Finset.mem_image.mp hx with ⟨dir, hdir, rfl⟩; exact (hpull_mem dir hdir).1
      have himg_card : (dirs.image pullDir).card = dirs.card :=
        Finset.card_image_of_injOn (fun x hx y hy h => hpull_inj x hx y hy h)
      have himg_eq : dirs.image pullDir = dirs := Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
      intro d0 hd0; rw [← himg_eq] at hd0; exact Finset.mem_image.mp hd0
    refine Finset.card_bij (fun dir _ => pullDir dir) (fun dir hdir => ?_)
      (fun d1 h1 d2 h2 h => hpull_inj d1 (Finset.mem_filter.mp h1).1 d2 (Finset.mem_filter.mp h2).1 h)
      (fun d0 hd0 => ?_)
    . rcases Finset.mem_filter.mp hdir with ⟨hd, h2⟩
      rcases hpull_mem dir hd with ⟨hpm, hce⟩
      exact Finset.mem_filter.mpr ⟨hpm, by rwa [← hce]⟩
    . rcases Finset.mem_filter.mp hd0 with ⟨hd0', h2⟩
      rcases hsurj d0 hd0' with ⟨dir, hdir, heq⟩
      refine ⟨dir, Finset.mem_filter.mpr ⟨hdir, ?_⟩, heq⟩
      rw [(hpull_mem dir hdir).2, heq]; exact h2
  unfold gridClassifyH1; rw [hmax_eq, hnd2_eq, hemp_eq]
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
private lemma gridSumSq_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridSumSq (gridOfSet (affImage a b c d tx ty S)) = gridSumSq (gridOfSet S) := by
  let χ : F2 -> ℂ := fun x => if x ∈ S then 1 else 0
  let χ' : F2 -> ℂ := fun x => if x ∈ affImage a b c d tx ty S then 1 else 0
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
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ', χ, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not, affImage, Finset.mem_image] at hy ⊢
      rcases hy with ⟨⟨x1, hx1, he1⟩, ⟨x2, hx2, he2⟩⟩
      have hs1 : (affEquiv a b c d tx ty hdet).symm y = x1 := by rw [← he1]; exact (affEquiv a b c d tx ty hdet).symm_apply_apply x1
      rw [hs1]; refine ⟨hx1, ?_⟩
      have heq : affMap a b c d tx ty (x1 + v) = affMap a b c d tx ty x2 := by rw [hlin_add, he1, huv, he2]
      rwa [(affEquiv a b c d tx ty hdet).injective heq]
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ', χ, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not, affImage, Finset.mem_image] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x + v, hx.2, by rw [hlin_add, huv]⟩⟩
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
private lemma gridSumCube_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2) :
    gridSumCube (gridOfSet (affImage a b c d tx ty S)) = gridSumCube (gridOfSet S) := by
  let χ : F2 -> ℂ := fun x => if x ∈ S then 1 else 0
  let χ' : F2 -> ℂ := fun x => if x ∈ affImage a b c d tx ty S then 1 else 0
  have hS : (Finset.univ.filter fun x : F2 => χ x ≠ 0) = S := by ext x; simp [χ]
  have hS' : (Finset.univ.filter fun x : F2 => χ' x ≠ 0) = affImage a b c d tx ty S := by ext x; simp [χ']
  rw [← hS', gridSumCube_ofSet, ← hS, gridSumCube_ofSet]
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
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ', χ, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not, affImage, Finset.mem_image] at hy ⊢
      rcases hy with ⟨⟨x1, hx1, he1⟩, ⟨x2, hx2, he2⟩⟩
      have hs1 : (affEquiv a b c d tx ty hdet).symm y = x1 := by rw [← he1]; exact (affEquiv a b c d tx ty hdet).symm_apply_apply x1
      rw [hs1]; refine ⟨hx1, ?_⟩
      have heq : affMap a b c d tx ty (x1 + v) = affMap a b c d tx ty x2 := by rw [hlin_add, he1, huv, he2]
      rwa [(affEquiv a b c d tx ty hdet).injective heq]
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ', χ, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not, affImage, Finset.mem_image] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x + v, hx.2, by rw [hlin_add, huv]⟩⟩
private lemma purity_of_affImage_14_h1 (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) <= 4)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1395 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1398)
    (hclo : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
    (hgoal : ∀ φ : F2 -> ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14 →
      maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) <= 4 →
      (∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
        4 <= (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4 →
      1395 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1398 →
      10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) →
      gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 →
      (49 / 625 : ℝ) <= purity φ) :
    (49 / 625 : ℝ) <= purity ψ := by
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
  let φ : F2 -> ℂ := fun y => ψ (e.symm y)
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
  have hφ_ml4 : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) <= 4 := by
    rw [hφ_supp, maxLineF_affImage a b c d tx ty hdet]; exact hml4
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
  have hφ_cls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4 := by
    rw [hφ_supp, gridClassifyH1_affImage a b c d tx ty hdet, hcls]
  have hφ_lo : 1395 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hlo
  have hφ_hi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1398 := by
    rw [hφ_supp, gridSumSq_affImage a b c d tx ty hdet]; exact hhi
  have hφ_clo : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hclo
  have hφ_chi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999 := by
    rw [hφ_supp, gridSumCube_affImage a b c d tx ty hdet]; exact hchi
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_14 hφ_ml4 hφ_diff hφ_no2 hφ_cls hφ_lo hφ_hi hφ_clo hφ_chi
private lemma orbPop_eq_14 : ∀ oid : Fin 5, gridPop (getOrbGrid oid.val) = 14 := by decide
private lemma purity_of_stepGridLeaf (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (h14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) <= 4)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hcls : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = 4)
    (hlo : 1395 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hhi : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 1398)
    (hclo : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)))
    (hchi : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) <= 999999)
    (w1 w2 : List Nat)
    (hstep : stepGridLeaf (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) <= purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 && gridNoTwoEmpty (gridOfSet S) &&
      gridFullDiff (gridOfSet S) && (gridClassifyH1 (gridOfSet S) == 4) &&
      1395 <= gridSumSq (gridOfSet S) && gridSumSq (gridOfSet S) <= 1398 && 10863 <= gridSumCube (gridOfSet S) && gridSumCube (gridOfSet S) <= 999999) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨by rw [gridMaxLine_ofSet]; exact hml4, gridNoTwoEmpty_ofSet S hNo2⟩, gridFullDiff_ofSet ψ hDiff⟩, hcls⟩, hlo⟩, hhi⟩, hclo⟩, hchi⟩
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
      (txN : ZMod 5) (tyN : ZMod 5) hdet h14 hml4 hDiff hNo2 hcls hlo hhi hclo hchi ?_
    intro φ hφ hSφ _ _ _ _ _ _ _ _ _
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
private lemma unique_dir_through_pair (x y : F2) (hxy : x ≠ y) :
    ∃! d : ZMod 5 × ZMod 5, d ∈ dirListF2 /\ d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1 := by
  have hdec : ∀ a b c d : ZMod 5, pair a b ≠ pair c d →
      ∃! dir : ZMod 5 × ZMod 5, dir ∈ dirListF2 ∧
        dir.1 * a + dir.2 * b = dir.1 * c + dir.2 * d := by decide
  exact hdec (x 0) (x 1) (y 0) (y 1) (by rwa [pair_eta, pair_eta])
private lemma sum_lineCount_dir (S : Finset F2) (d : ZMod 5 × ZMod 5) :
    ∑ r : ZMod 5, lineCount S d.1 d.2 r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  . congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨d.1 * x 0 + d.2 * x 1, hx, rfl⟩⟩
  . intro r1 _ r2 _ hne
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
    . rintro ⟨⟨hx, hy⟩, hne⟩; exact ⟨x, hx, y, ⟨Ne.symm hne, hy⟩, rfl, rfl⟩
    . rintro ⟨a, ha, b, ⟨hba, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, Ne.symm hba⟩
  rw [heq, Finset.card_biUnion]
  . simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hsum : ∑ x ∈ A, (A.erase x).card = ∑ _x ∈ A, (A.card - 1) :=
      Finset.sum_congr rfl fun x hx => Finset.card_erase_of_mem hx
    rw [hsum, Finset.sum_const, smul_eq_mul]
  . intro x _ y _ hxy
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
      (P.filter fun p => d.1 * p.1 0 + d.2 * p.1 1 = r /\ d.1 * p.2 0 + d.2 * p.2 1 = r).card := by
    intro d r
    let L := S.filter fun x : F2 => d.1 * x 0 + d.2 * x 1 = r
    have hfilt : (P.filter fun p => d.1 * p.1 0 + d.2 * p.1 1 = r /\ d.1 * p.2 0 + d.2 * p.2 1 = r) =
        (L ×ˢ L).filter fun p => p.1 ≠ p.2 := by
      ext ⟨x, y⟩; simp only [P, L, Finset.mem_filter, Finset.mem_product]; tauto
    rw [hfilt, card_distinct_pairs L]; rfl
  simp_rw [hline_pairs]
  rw [← hP_card, ← Finset.sum_product']
  rw [← Finset.card_biUnion]
  . congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
      and_true, Finset.mem_filter]
    constructor
    . rintro ⟨_, _, hp, _⟩; exact hp
    . intro hp
      rcases unique_dir_through_pair x y (Finset.mem_filter.mp hp).2 with ⟨d, ⟨hd, heq⟩, _⟩
      exact ⟨(d, d.1 * x 0 + d.2 * x 1), hd, hp, rfl, heq.symm⟩
  . rintro ⟨d1, r1⟩ h1 ⟨d2, r2⟩ h2 hne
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
        (if c4.val = 4 then 1 else 0) <= 1 →
      c0.val * (c0.val - 1) + c1.val * (c1.val - 1) + c2.val * (c2.val - 1) +
        c3.val * (c3.val - 1) + c4.val * (c4.val - 1) <= 30 := by decide
private lemma exists_two_par4_of_card14 (S : Finset F2) (h14 : S.card = 14) (hml4 : maxLineF S <= 4) :
    ∃ d ∈ dirListF2, 2 <= (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card := by
  by_contra hno
  push Not at hno
  have hle30 : ∀ d ∈ dirListF2.toFinset,
      ∑ r : ZMod 5, lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) <= 30 := by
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
        (if c4.val = 4 then 1 else 0) <= 1 := by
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
  Finset.univ.filter fun x : F2 => (x 0 = 0 \/ x 0 = 1) /\ x 1 ≠ 4
private lemma gridOfSet_setBaseC1 : gridOfSet setBaseC1 = baseC1 := by
  have hmem : ∀ a b : ZMod 5, pair a b ∈ setBaseC1 ↔ (a = 0 \/ a = 1) /\ b ≠ 4 := fun a b => by
    simp [setBaseC1, pair_zero_apply, pair_one_apply]
  unfold gridOfSet rowOfSet baseC1 row0123 rowEmpty; simp only [hmem]
  exact Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))
private lemma card_setBaseC1 : setBaseC1.card = 8 := by decide
private lemma disp_C1 (φ : F2 -> ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hml4f : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) <= 4)
    (hDf : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4)
    (hlof : 1395 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1398)
    (hclof : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hchif : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseC1))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.2.2 ≤
           rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.1)
    (hle_ref : gridLe (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))
      (gridRef3 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))) = true) :
    (49 / 625 : ℝ) <= purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  have hBsub : ∀ x ∈ setBaseC1, x 0 = 0 \/ x 0 = 1 := fun x hx => (Finset.mem_filter.mp hx).2.1
  rcases gridOfSet_eq_base_plus_rest Sf setBaseC1 hBsub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseC1, h14f] at hlen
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
    simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseC1] at hgrid
    have hrun : ∀ aLo aLen ws, checkLeafRange aLo aLen ws = true -> aLo <= a -> a < aLo + aLen →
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
      . exact hrun 10 1 leafWits_10 ok_leaf_10 (by omega) (by omega)
      by_cases ha11 : a = 11
      . exact hrun 11 1 leafWits_11 ok_leaf_11 (by omega) (by omega)
      by_cases ha12 : a = 12
      . exact hrun 12 1 leafWits_12 ok_leaf_12 (by omega) (by omega)
      . exact hrun 13 12 leafWits_13 ok_leaf_13 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGridLeaf φ hφ h14f hml4f hDf hN2f hclsf hlof hhif hclof hchif w1 w2 hst
  . omega
private lemma disp_C1_preRef (φ : F2 -> ℂ) (hφ : IsNormalized φ)
    (h14f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 14)
    (hml4f : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) <= 4)
    (hDf : ∀ u : F2, u ≠ 0 -> ∃ x : F2, φ (x + u) ≠ 0 /\ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 \/ lb ≠ 0) →
      4 <= (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hclsf : gridClassifyH1 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) = 4)
    (hlof : 1395 <= gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hhif : gridSumSq (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 1398)
    (hclof : 10863 <= gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)))
    (hchif : gridSumCube (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)) <= 999999)
    (hmatch : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseC1))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.2.2 ≤
           rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.1) :
    (49 / 625 : ℝ) <= purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  rcases gridLe_total (gridOfSet Sf) (gridRef3 (gridOfSet Sf)) with hle | hge
  . exact disp_C1 φ hφ h14f hml4f hDf hN2f hclsf hlof hhif hclof hchif hmatch h42 hle
  . refine purity_of_affImage_14_h1 φ hφ 1 0 0 4 0 3 zmod5_det_ref h14f hml4f hDf hN2f hclsf hlof hhif hclof hchif ?_
    intro ψ' hψ' hS' h14' hml4' hD' hN2' hcls' hlo' hhi' hclo' hchi'
    refine disp_C1 ψ' hψ' h14' hml4' hD' hN2' hcls' hlo' hhi' hclo' hchi' ?_ ?_ ?_
    . intro x hx01
      rw [hS', mem_affImage_ref3, hmatch (pair (x 0) (4 * x 1 + 3)) (by simpa [pair] using hx01)]
      simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and,
        pair_zero_apply, pair_one_apply, hx01, zmod5_ref3_ne4]
    . rw [hS', ← gridRef3_ofSet]
      have hpr : ∀ r : Row5, rowPop (rowRef3 r) = rowPop r := by decide
      simpa only [gridRef3, hpr] using h42
    . rw [hS', ← gridRef3_ofSet, gridRef3_invol]; exact hge
private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  classical
  intro ψ hψ h14 _ _ hDiff hNo2_raw hml4_raw hMax2 hNd3 hNoEmp hSsqLo hSsqHi hScbLo
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hml4 : maxLineF S0 <= 4 := (maxLineF_le_iff S0 4).mpr fun d hd r => by
    rw [lineCount_filter_eq]; exact hml4_raw d.1 d.2 r (dirListF2_ne_zero d hd)
  have hcls : gridClassifyH1 (gridOfSet S0) = 4 := by
    unfold gridClassifyH1
    have hle2 : gridMaxC4 (gridOfSet S0) <= 2 := gridMaxC4_le_two S0 (fun d hd => by
      simpa only [S0, lineCount_filter_eq] using hMax2 d (by simpa [dirListF2] using hd))
    have hnd : 3 <= gridNd2 (gridOfSet S0) := by
      rw [gridNd2_ofSet]; simpa only [S0, lineCount_filter_eq] using hNd3
    have hnoemp : gridHasEmp (gridOfSet S0) = false := gridHasEmp_false_of_forall S0 (fun d hd r => by
      have h1 := hNoEmp d (by simpa [dirListF2] using hd) r; dsimp only [S0]; rw [lineCount_filter_eq]; omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hnoemp]; decide)]
  have hssq_lo : 1395 <= gridSumSq (gridOfSet S0) := by
    rw [gridSumSq_ofSet]; exact hSsqLo
  have hssq_hi : gridSumSq (gridOfSet S0) <= 1398 := by
    rw [gridSumSq_ofSet]; exact hSsqHi
  have hscb_lo : 10863 <= gridSumCube (gridOfSet S0) := by rw [gridSumCube_ofSet]; exact hScbLo
  have hscb_hi : gridSumCube (gridOfSet S0) <= 999999 := gridSumCube_le_999999 (gridOfSet S0)
  rcases exists_two_par4_of_card14 S0 h14 hml4 with ⟨d, hd, hpar4⟩
  let R4 := Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 4
  have hR4 : 2 <= R4.card := hpar4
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
  refine purity_of_affImage_14_h1 ψ hψ (s * d.1) (s * d.2) lc ld (-s * r1) 0 hdet1 h14 hml4 hDiff hNo2 hcls hssq_lo hssq_hi hscb_lo hscb_hi ?_
  intro ψ1 hψ1 hS1_eq h14_1 hml4_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1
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
    . intro h heq; exact (hy_in.mpr heq) h
    . intro hne; by_contra hnot; exact hne (hy_in.mp hnot)
  rcases hex_miss 0 h1_c0 with ⟨m0, hm0⟩
  rcases hex_miss 1 h1_c1 with ⟨m1, hm1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * (m0 - m1) ≠ 0 := by simp [show (1 : ZMod 5) ≠ 0 by decide]
  refine purity_of_affImage_14_h1 ψ1 hψ1 1 0 (m0 - m1) 1 0 (4 - m0) hdet2 h14_1 hml4_1 hDiff1 hNo2_1 hcls1 hlo1 hhi1 hclo1 hchi1 ?_
  intro ψ2 hψ2 hS2_eq h14_2 hml4_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hmatch2 : ∀ x : F2, (x 0 = 0 \/ x 0 = 1) -> (x ∈ S2 ↔ x ∈ setBaseC1) := by
    intro x hx01; dsimp only [S2]; rw [hS2_eq]
    have haff_mem : x ∈ affImage 1 0 (m0 - m1) 1 0 (4 - m0) S1 ↔
        pair (x 0) (x 1 - (m0 - m1) * x 0 - (4 - m0)) ∈ S1 := by
      simp only [affImage, Finset.mem_image]
      constructor
      . rintro ⟨y, hy, heq⟩
        have h0 : y 0 = x 0 := by
          have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
        have h1 : y 1 = x 1 - (m0 - m1) * x 0 - (4 - m0) := by
          have := congrFun heq 1; change (m0 - m1) * y 0 + 1 * y 1 + (4 - m0) = x 1 at this
          rw [h0] at this; linear_combination this
        rwa [← h1, ← h0, pair_eta]
      . intro hm
        refine ⟨pair (x 0) (x 1 - (m0 - m1) * x 0 - (4 - m0)), hm, ?_⟩
        funext i; fin_cases i
        . change 1 * x 0 + 0 * _ + 0 = x 0; ring
        . change (m0 - m1) * x 0 + 1 * (x 1 - (m0 - m1) * x 0 - (4 - m0)) + (4 - m0) = x 1; ring
    rw [haff_mem]
    simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and, hx01, true_and]
    rcases hx01 with h0 | h1
    . rw [h0, hm0]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
    . rw [h1, hm1]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
  by_cases h42 : rowPop (gridOfSet S2).2.2.2.2 <= rowPop (gridOfSet S2).2.2.1
  . exact disp_C1_preRef ψ2 hψ2 h14_2 hml4_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 hmatch2 h42
  . refine purity_of_affImage_14_h1 ψ2 hψ2 4 0 0 1 1 0 zmod5_det_swap h14_2 hml4_2 hDiff2 hNo2_2 hcls2 hlo2 hhi2 hclo2 hchi2 ?_
    intro ψ3 hψ3 hS3_eq h14_3 hml4_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3
    refine disp_C1_preRef ψ3 hψ3 h14_3 hml4_3 hDiff3 hNo2_3 hcls3 hlo3 hhi3 hclo3 hchi3 ?_ ?_
    . intro x hx01
      rw [hS3_eq, mem_affImage_swap01]
      have h01 : 4 * x 0 + 1 = 0 \/ 4 * x 0 + 1 = 1 := zmod5_swap_01 (x 0) hx01
      rw [hmatch2 (pair (4 * x 0 + 1) (x 1)) (by simpa [pair] using h01)]
      simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and,
        pair_zero_apply, pair_one_apply, hx01, h01]
    . have hr4 : rowOfSet (affImage 4 0 0 1 1 0 S2) 4 = rowOfSet S2 2 := by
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
      change rowPop (gridOfSet S2).2.2.1 <= rowPop (gridOfSet S2).2.2.2.2; omega
end Support14H1L4S2T2Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 :=
  Support14H1L4S2T2Proof.solution_aux
