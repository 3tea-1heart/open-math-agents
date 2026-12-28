import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @derek1403, @justinehler
-- Affine-orbit classification of all 26 maxLine <= 4 orbits (|supp psi| = 15, every affine line <= 4).
-- Double-counting sum_L (c_L - 3)^2 = 30 > 12 proves two parallel 4-lines always exist.
-- Mapping them to x 0 = 0 and x 0 = 1 missing (0,0) and (1,0), then reducing by the 8-element stabilizer,
-- leaves just 144 canonical 7-subsets, each mapped via an explicit verified AGL(2,5) witness
-- into one of the 26 canonical H4 masks, partitioned into four groups (7, 7, 6, 6).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x003bdef, 0x003bdf7, 0x003bdfb, 0x003bdfd, 0x003bdfe, 0x003beef, 0x003bef7] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x003befb, 0x003befd, 0x003befe, 0x003bf6f, 0x003bf77, 0x003bf7e, 0x011befe] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011bfcf, 0x011edfe, 0x011eefe, 0x011ef7e, 0x011efcf, 0x011efdb] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011efdd, 0x013adfe, 0x013afcf, 0x013befc, 0x013bfce, 0x013eef6] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

section Helpers
noncomputable section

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

private inductive WTree
  | L
  | N (k v : Nat) (l r : WTree)

private abbrev WL (k v : Nat) : WTree := WTree.N k v WTree.L WTree.L

private def getW : WTree → Nat → Nat
  | WTree.L, _ => 0
  | WTree.N k v l r, x =>
    if x == k then v else if x < k then getW l x else getW r x

private def canonMasks : List Nat :=
  [0x003bdef, 0x003bdf7, 0x003bdfb, 0x003bdfd, 0x003bdfe, 0x003beef, 0x003bef7, 0x003befb, 0x003befd, 0x003befe, 0x003bf6f, 0x003bf77, 0x003bf7e, 0x011befe, 0x011bfcf, 0x011edfe, 0x011eefe, 0x011ef7e, 0x011efcf, 0x011efdb, 0x011efdd, 0x013adfe, 0x013afcf, 0x013befc, 0x013bfce, 0x013eef6]

private def witRoot : WTree := (WTree.N 3239 386194 (WTree.N 2540 324213 (WTree.N 501 206594 (WTree.N 471 108810 (WTree.N 254 116904 (WTree.N 251 108932 (WTree.N 247 104876 (WL 239 119205) WTree.L) (WL 253 111241)) (WTree.N 446 105613 (WTree.N 439 113730 (WL 431 109670) WTree.L) (WL 463 103303))) (WTree.N 491 217895 (WTree.N 478 24033 (WTree.N 477 115339 (WL 475 111267) WTree.L) (WL 487 215468)) (WTree.N 494 200998 (WL 493 205765) (WL 499 211370)))) (WTree.N 1259 269135 (WTree.N 967 217064 (WTree.N 506 202667 (WTree.N 505 207427 (WL 502 214633) WTree.L) (WL 508 205092)) (WTree.N 974 44193 (WL 973 205773) (WL 1147 462453))) (WTree.N 2285 39222 (WTree.N 2223 118418 (WTree.N 1513 209843 (WL 1453 460883) WTree.L) (WL 2269 119216)) (WTree.N 2478 324212 (WL 2462 24034) (WL 2524 24035))))) (WTree.N 2793 206645 (WTree.N 2727 110519 (WTree.N 2711 110515 (WTree.N 2669 433520 (WTree.N 2653 109717 (WL 2607 108916) WTree.L) (WL 2703 110511)) (WTree.N 2717 117614 (WL 2715 117617) (WL 2718 88391))) (WTree.N 2773 228718 (WTree.N 2734 31319 (WTree.N 2733 94578 (WL 2731 31311) WTree.L) (WL 2765 497456)) (WTree.N 2780 228714 (WL 2777 358257) (WL 2789 218574)))) (WTree.N 2972 436456 (WTree.N 2924 216977 (WTree.N 2862 98612 (WTree.N 2846 32102 (WL 2796 216976) WTree.L) (WL 2908 32107)) (WTree.N 2966 468547 (WL 2958 44196) (WL 2970 372265))) (WTree.N 3028 68071 (WTree.N 2988 216978 (WTree.N 2986 201812 (WL 2982 201007) WTree.L) (WL 3020 44194)) (WTree.N 3119 419665 (WL 3032 52262) (WL 3215 409264)))))) (WTree.N 7183 417225 (WTree.N 6683 150037 (WTree.N 3747 277943 (WTree.N 3500 145262 (WTree.N 3246 39214 (WTree.N 3245 145265 (WL 3243 226192) WTree.L) (WL 3305 358260)) (WTree.N 3623 470354 (WL 3607 417230) (WL 3719 133940))) (WTree.N 6554 24044 (WTree.N 6430 24039 (WTree.N 6299 403602 (WL 3750 173145) WTree.L) (WL 6492 24040)) (WTree.N 6671 413204 (WL 6616 484044) (WL 6679 413205)))) (WTree.N 6872 228711 (WTree.N 6795 144534 (WTree.N 6695 486350 (WTree.N 6686 88390 (WL 6685 413203) WTree.L) (WL 6748 228710)) (WTree.N 6809 358254 (WL 6803 188565) (WL 6810 88394))) (WTree.N 6950 38451 (WTree.N 6938 392428 (WTree.N 6934 468549 (WL 6926 364198) WTree.L) (WL 6940 496773)) (WTree.N 6996 68073 (WL 6988 364200) (WL 7058 468546))))) (WTree.N 12722 68824 (WTree.N 7699 494261 (WTree.N 7207 265398 (WTree.N 7197 417223 (WTree.N 7195 417222 (WL 7191 417226) WTree.L) (WL 7198 417224)) (WTree.N 7452 36793 (WL 7307 226193) (WL 7687 117560))) (WTree.N 12506 124355 (WTree.N 12443 419567 (WTree.N 12382 84354 (WL 7702 428562) WTree.L) (WL 12467 99377)) (WTree.N 12630 184685 (WL 12530 99376) (WL 12691 491062)))) (WTree.N 14351 401154 (WTree.N 13335 405931 (WTree.N 12886 428393 (WTree.N 12878 144524 (WL 12754 184682) WTree.L) (WL 13327 418732)) (WTree.N 13363 29626 (WL 13342 405933) (WL 13402 483151))) (WTree.N 14428 84357 (WTree.N 14365 401157 (WTree.N 14363 401156 (WL 14359 401155) WTree.L) (WL 14366 84353)) (WTree.N 14614 224683 (WL 14490 124356) (WL 14862 144525)))))))

private def lineMasks : List Nat :=
  [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 2236929, 4472866, 8913988, 16812168, 1118480, 8470657, 2625576, 16909570, 4235344, 1313284, 4720897, 16850980, 2360464, 8425986, 1196104, 17043521, 8521776, 4261384, 2146564, 1581186]

private def dirs6 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]

private def pop15 (m : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | n + 1, acc => go n (if m.testBit n then acc + 1 else acc)
  go 15 0

private def no5Line (M : Nat) : Bool :=
  lineMasks.all fun lm => (M &&& lm) != lm

private def stabMap15 (fl s m15 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      let acc' :=
        if m15.testBit i then
          let x := 2 + i / 5
          let y := i % 5
          let nx := if fl == 1 then (6 - x) % 5 else x
          let ny := (s * y) % 5
          acc ||| (1 <<< ((nx - 2) * 5 + ny))
        else acc
      go i acc'
  go 15 0

private def bestStabStep (f : Nat → Nat → Nat) (best : Nat × Nat × Nat) (p : Nat × Nat) : Nat × Nat × Nat :=
  let v := f p.1 p.2
  if v < best.1 then (v, p.1, p.2) else best

private def bestStabOf (f : Nat → Nat → Nat) : Nat × Nat × Nat :=
  ([(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4)] : List (Nat × Nat)).foldl (bestStabStep f) (32768, 0, 1)

private def bestStab (m15 : Nat) : Nat × Nat × Nat :=
  bestStabOf (fun fl s => stabMap15 fl s m15)

private def check25 (a b c d tx ty cm m : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | n + 1 =>
      let x := n / 5
      let y := n % 5
      let q := 5 * ((a * x + b * y + tx) % 5) + ((c * x + d * y + ty) % 5)
      if !cm.testBit n then
        if !m.testBit q then go n else false
      else go n
  go 25

private lemma check25_go_spec (a b c d tx ty cm m : Nat) :
    ∀ n : Nat, check25.go a b c d tx ty cm m n = true →
      ∀ p < n, (!cm.testBit p) = true →
        (!m.testBit (5 * ((a * (p / 5) + b * (p % 5) + tx) % 5) +
          ((c * (p / 5) + d * (p % 5) + ty) % 5))) = true
  | 0, _, p, hp, _ => absurd hp (Nat.not_lt_zero p)
  | n + 1, h, p, hp, hcm => by
    unfold check25.go at h
    dsimp only at h
    by_cases hpn : p = n
    · subst hpn
      rw [if_pos hcm] at h
      split at h
      · assumption
      · cases h
    · have hlt : p < n := by omega
      have hrec : check25.go a b c d tx ty cm m n = true := by
        split at h
        · split at h
          · exact h
          · cases h
        · exact h
      exact check25_go_spec a b c d tx ty cm m n hrec p hlt hcm

private def checkEntry (bm w : Nat) : Bool :=
  if w == 0 then false
  else
    let v := w - 1
    let k := v % 32
    let g := v / 32
    let ty := g % 5
    let g1 := g / 5
    let tx := g1 % 5
    let g2 := g1 / 5
    let d := g2 % 5
    let g3 := g2 / 5
    let c := g3 % 5
    let g4 := g3 / 5
    let b := g4 % 5
    let a := g4 / 5
    let det := (a * d + 25 - b * c) % 5
    if det == 0 || k >= 26 || a >= 5 then false
    else
      let cm := canonMasks.getD k 0
      let M := 0x3DE ||| (bm <<< 10)
      check25 a b c d tx ty cm M

private def checkWTree : WTree → Bool
  | WTree.L => true
  | WTree.N k v l r => checkEntry k v && checkWTree l && checkWTree r

private lemma checkWTree_getW : ∀ t : WTree, checkWTree t = true →
    ∀ x : Nat, getW t x ≠ 0 → checkEntry x (getW t x) = true
  | WTree.L, _, _, hne => absurd rfl hne
  | WTree.N k v l r, ht, x, hne => by
    unfold checkWTree at ht
    rw [Bool.and_eq_true, Bool.and_eq_true] at ht
    unfold getW at hne ⊢
    by_cases hxk : x = k
    · subst hxk
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ht.1.1
    · have hbeq : (x == k) = false := beq_false_of_ne hxk
      rw [hbeq] at hne ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
      by_cases hlt : x < k
      · rw [if_pos hlt] at hne ⊢
        exact checkWTree_getW l ht.1.2 x hne
      · rw [if_neg hlt] at hne ⊢
        exact checkWTree_getW r ht.2 x hne

private lemma h_wtree_ok : checkWTree witRoot = true := by decide

private def checkOne (m15 : Nat) : Bool :=
  if pop15 m15 != 7 then true
  else if !no5Line (0x3DE ||| (m15 <<< 10)) then true
  else
    let bm := (bestStabOf (fun fl s => stabMap15 fl s m15)).1
    getW witRoot bm != 0

private def checkPow2 (lo : Nat) : Nat → Bool
  | 0 => checkOne lo
  | d + 1 => checkPow2 lo d && checkPow2 (lo + 2 ^ d) d

private lemma checkPow2_spec :
    ∀ d lo, checkPow2 lo d = true → ∀ k < 2 ^ d, checkOne (lo + k) = true
  | 0, lo, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkPow2] using h
  | d + 1, lo, h, k, hk => by
    unfold checkPow2 at h
    rw [Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2_spec d lo h.1 k hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      have hsub : k - 2 ^ d < 2 ^ d := by omega
      have heq : lo + k = (lo + 2 ^ d) + (k - 2 ^ d) := by omega
      rw [heq]
      exact checkPow2_spec d (lo + 2 ^ d) h.2 (k - 2 ^ d) hsub

private lemma h_chk_0 : checkPow2 0 11 = true := by decide
private lemma h_chk_1 : checkPow2 2048 11 = true := by decide
private lemma h_chk_2 : checkPow2 4096 11 = true := by decide
private lemma h_chk_3 : checkPow2 6144 11 = true := by decide
private lemma h_chk_4 : checkPow2 8192 11 = true := by decide
private lemma h_chk_5 : checkPow2 10240 11 = true := by decide
private lemma h_chk_6 : checkPow2 12288 11 = true := by decide
private lemma h_chk_7 : checkPow2 14336 11 = true := by decide
private lemma h_chk_8 : checkPow2 16384 11 = true := by decide
private lemma h_chk_9 : checkPow2 18432 11 = true := by decide
private lemma h_chk_10 : checkPow2 20480 11 = true := by decide
private lemma h_chk_11 : checkPow2 22528 11 = true := by decide
private lemma h_chk_12 : checkPow2 24576 11 = true := by decide
private lemma h_chk_13 : checkPow2 26624 11 = true := by decide
private lemma h_chk_14 : checkPow2 28672 11 = true := by decide
private lemma h_chk_15 : checkPow2 30720 11 = true := by decide

private lemma checkOne_all (m15 : Nat) (hm : m15 < 32768) : checkOne m15 = true := by
  have hq : m15 / 2048 < 16 := by omega
  have hr : m15 % 2048 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  have heq : m15 = 2048 * (m15 / 2048) + m15 % 2048 := (Nat.div_add_mod m15 2048).symm
  rw [heq]
  set q := m15 / 2048
  interval_cases q
  · exact checkPow2_spec 11 0 h_chk_0 _ hr
  · exact checkPow2_spec 11 2048 h_chk_1 _ hr
  · exact checkPow2_spec 11 4096 h_chk_2 _ hr
  · exact checkPow2_spec 11 6144 h_chk_3 _ hr
  · exact checkPow2_spec 11 8192 h_chk_4 _ hr
  · exact checkPow2_spec 11 10240 h_chk_5 _ hr
  · exact checkPow2_spec 11 12288 h_chk_6 _ hr
  · exact checkPow2_spec 11 14336 h_chk_7 _ hr
  · exact checkPow2_spec 11 16384 h_chk_8 _ hr
  · exact checkPow2_spec 11 18432 h_chk_9 _ hr
  · exact checkPow2_spec 11 20480 h_chk_10 _ hr
  · exact checkPow2_spec 11 22528 h_chk_11 _ hr
  · exact checkPow2_spec 11 24576 h_chk_12 _ hr
  · exact checkPow2_spec 11 26624 h_chk_13 _ hr
  · exact checkPow2_spec 11 28672 h_chk_14 _ hr
  · exact checkPow2_spec 11 30720 h_chk_15 _ hr

private lemma checkOne_imp (m15 : Nat) (h1 : checkOne m15 = true)
    (h2 : pop15 m15 = 7) (h3 : no5Line (0x3DE ||| (m15 <<< 10)) = true) :
    getW witRoot (bestStabOf (fun fl s => stabMap15 fl s m15)).1 ≠ 0 := by
  unfold checkOne at h1
  rw [h2, h3] at h1
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at h1
  intro hw0
  rw [hw0] at h1
  cases h1

private lemma det_nat_ne_zero (a b c d : Nat) (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5)
    (h : (a * d + 25 - b * c) % 5 ≠ 0) :
    (a : ZMod 5) * (d : ZMod 5) - (b : ZMod 5) * (c : ZMod 5) ≠ 0 := by
  have hall : ∀ x y z w : Fin 5, (x.val * w.val + 25 - y.val * z.val) % 5 ≠ 0 →
      (x.val : ZMod 5) * (w.val : ZMod 5) - (y.val : ZMod 5) * (z.val : ZMod 5) ≠ 0 := by decide
  exact hall ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h

private lemma natOfF2_affMap_nat (a b c d tx ty : Nat) (x : F2) :
    natOfF2 (affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) =
      5 * ((a * (natOfF2 x / 5) + b * (natOfF2 x % 5) + tx) % 5) +
        ((c * (natOfF2 x / 5) + d * (natOfF2 x % 5) + ty) % 5) := by
  have hx0 : (natOfF2 x) / 5 = (x 0).val := by
    unfold natOfF2; have h1 : (x 1).val < 5 := ZMod.val_lt (x 1); omega
  have hx1 : (natOfF2 x) % 5 = (x 1).val := by
    unfold natOfF2; have h1 : (x 1).val < 5 := ZMod.val_lt (x 1); omega
  rw [hx0, hx1]
  unfold natOfF2 affMap pair
  have hcast : ∀ (u v t : Nat),
      ((u : ZMod 5) * x 0 + (v : ZMod 5) * x 1 + (t : ZMod 5)).val =
        (u * (x 0).val + v * (x 1).val + t) % 5 := by
    intro u v t
    have h0 : x 0 = ((x 0).val : ZMod 5) := (ZMod.natCast_zmod_val (x 0)).symm
    have h1 : x 1 = ((x 1).val : ZMod 5) := (ZMod.natCast_zmod_val (x 1)).symm
    conv_lhs => rw [h0, h1]
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast]
  change 5 * ((a : ZMod 5) * x 0 + (b : ZMod 5) * x 1 + (tx : ZMod 5)).val +
    ((c : ZMod 5) * x 0 + (d : ZMod 5) * x 1 + (ty : ZMod 5)).val = _
  rw [hcast a b tx, hcast c d ty]

private lemma par_line_transform (a b r0 r1 : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) (hr : r1 ≠ r0) :
    let v0 : ZMod 5 := if a ≠ 0 then a⁻¹ else 0
    let v1 : ZMod 5 := if a ≠ 0 then 0 else b⁻¹
    let δ : ZMod 5 := r1 - r0
    (δ * v0) * a - (-b) * (δ * v1) ≠ 0 ∧
    ∀ x : F2,
      a * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 0 +
      b * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 1 = δ * x 0 + r0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hδ : r1 - r0 ≠ 0 := sub_ne_zero.mpr hr
  have hdot : a * (if a ≠ 0 then a⁻¹ else 0) + b * (if a ≠ 0 then 0 else b⁻¹) = 1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      simp [ha, mul_inv_cancel₀ hb]
    · simp [ha]
  refine ⟨?_, fun x => ?_⟩
  · have hdet : (r1 - r0) * (if a ≠ 0 then a⁻¹ else 0) * a -
        -b * ((r1 - r0) * (if a ≠ 0 then 0 else b⁻¹)) = r1 - r0 := by
      linear_combination (r1 - r0) * hdot
    rw [hdet]; exact hδ
  · change a * ((r1 - r0) * (if a ≠ 0 then a⁻¹ else 0) * x 0 + -b * x 1 + r0 * (if a ≠ 0 then a⁻¹ else 0)) +
      b * ((r1 - r0) * (if a ≠ 0 then 0 else b⁻¹) * x 0 + a * x 1 + r0 * (if a ≠ 0 then 0 else b⁻¹)) =
      (r1 - r0) * x 0 + r0
    linear_combination ((r1 - r0) * x 0 + r0) * hdot

private lemma maxLine4_comp_aff (ψ : F2 → ℂ)
    (hMax4 : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (a0 b0 c0 d0 tx0 ty0 : ZMod 5) (hdet : a0 * d0 - b0 * c0 ≠ 0) :
    ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4 := by
  classical
  intro a b r hab
  let e := affEquiv a0 b0 c0 d0 tx0 ty0 hdet
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a0 * d0 - b0 * c0)⁻¹
  let a' := a * (d0 * detInv) + b * (-c0 * detInv)
  let b' := a * (-b0 * detInv) + b * (a0 * detInv)
  let r' := r + a' * tx0 + b' * ty0
  have hab' : a' ≠ 0 ∨ b' ≠ 0 := by
    by_contra h
    push Not at h
    have hinv : (a0 * d0 - b0 * c0) * detInv = 1 := mul_inv_cancel₀ hdet
    have ha0 : a = 0 := by
      have : a = a0 * a' + c0 * b' := by
        dsimp only [a', b']; linear_combination -a * hinv
      rw [this, h.1, h.2]; ring
    have hb0 : b = 0 := by
      have : b = b0 * a' + d0 * b' := by
        dsimp only [a', b']; linear_combination -b * hinv
      rw [this, h.1, h.2]; ring
    exact hab.elim (fun ha => ha ha0) (fun hb => hb hb0)
  have hlin : ∀ x : F2, a' * (affMap a0 b0 c0 d0 tx0 ty0 x) 0 + b' * (affMap a0 b0 c0 d0 tx0 ty0 x) 1 = r' ↔
      a * x 0 + b * x 1 = r := by
    intro x
    have hinv : (a0 * d0 - b0 * c0) * detInv = 1 := mul_inv_cancel₀ hdet
    have heq : a' * (affMap a0 b0 c0 d0 tx0 ty0 x) 0 + b' * (affMap a0 b0 c0 d0 tx0 ty0 x) 1 - r' =
        a * x 0 + b * x 1 - r := by
      change a' * (a0 * x 0 + b0 * x 1 + tx0) + b' * (c0 * x 0 + d0 * x 1 + ty0) - r' = _
      dsimp only [r', a', b']
      linear_combination (a * x 0 + b * x 1) * hinv
    constructor
    · intro hh; linear_combination hh - heq
    · intro hh; linear_combination hh + heq
  have hcard : (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card =
      (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ a' * y 0 + b' * y 1 = r').card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, (hlin x).mpr hx.2⟩
    · intro x _ y _ hxy; exact e.injective hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hy1 : ψ (e (e.symm y)) ≠ 0 := by rw [e.apply_symm_apply]; exact hy.1
      have hy2 : a * (e.symm y) 0 + b * (e.symm y) 1 = r := by
        rw [← hlin (e.symm y)]
        change a' * (e (e.symm y)) 0 + b' * (e (e.symm y)) 1 = r'
        rw [e.apply_symm_apply]; exact hy.2
      exact ⟨hy1, hy2⟩
  rw [hcard]
  exact hMax4 a' b' r' hab'

private lemma dirs6_pair_count (x y : F2) :
    (dirs6.toFinset.filter fun d => d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1).card =
      if x = y then 6 else 1 := by
  have hall : ∀ u v : F2,
      (dirs6.toFinset.filter fun d => d.1 * u 0 + d.2 * u 1 = d.1 * v 0 + d.2 * v 1).card =
        if u = v then 6 else 1 := by decide
  exact hall x y

private lemma sum_sq_le_two (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 5) (h1 : c1 < 5) (h2 : c2 < 5) (h3 : c3 < 5) (h4 : c4 < 5)
    (hsum : c0 + c1 + c2 + c3 + c4 = 15)
    (hno2 : (if c0 = 4 then 1 else 0) + (if c1 = 4 then 1 else 0) + (if c2 = 4 then 1 else 0) +
            (if c3 = 4 then 1 else 0) + (if c4 = 4 then 1 else 0) ≤ 1) :
    ((c0 : Int) - 3) ^ 2 + ((c1 : Int) - 3) ^ 2 + ((c2 : Int) - 3) ^ 2 +
      ((c3 : Int) - 3) ^ 2 + ((c4 : Int) - 3) ^ 2 ≤ 2 := by
  have hall : ∀ a0 a1 a2 a3 a4 : Fin 5,
      a0.val + a1.val + a2.val + a3.val + a4.val = 15 →
      (if a0.val = 4 then 1 else 0) + (if a1.val = 4 then 1 else 0) + (if a2.val = 4 then 1 else 0) +
      (if a3.val = 4 then 1 else 0) + (if a4.val = 4 then 1 else 0) ≤ 1 →
      ((a0.val : Int) - 3) ^ 2 + ((a1.val : Int) - 3) ^ 2 + ((a2.val : Int) - 3) ^ 2 +
        ((a3.val : Int) - 3) ^ 2 + ((a4.val : Int) - 3) ^ 2 ≤ 2 := by decide
  exact hall ⟨c0, h0⟩ ⟨c1, h1⟩ ⟨c2, h2⟩ ⟨c3, h3⟩ ⟨c4, h4⟩ hsum hno2

private lemma exists_par_44 (ψ : F2 → ℂ)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15)
    (hMax4 : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) :
    ∃ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ r1 ≠ r0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 4 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 4 := by
  classical
  let S : Finset F2 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  let c (d : ZMod 5 × ZMod 5) (r : ZMod 5) : Nat :=
    (S.filter fun x : F2 => d.1 * x 0 + d.2 * x 1 = r).card
  have hc_eq : ∀ d r, c d r = (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card := by
    intro d r; dsimp only [c]; congr 1; ext x; simp [S]
  have hsum_d : ∀ d : ZMod 5 × ZMod 5, (∑ r : ZMod 5, c d r) = 15 := by
    intro d
    have hbu : S = Finset.univ.biUnion (fun r : ZMod 5 => S.filter fun x => d.1 * x 0 + d.2 * x 1 = r) := by
      ext x; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 5)))
        (fun r : ZMod 5 => S.filter fun x => d.1 * x 0 + d.2 * x 1 = r) := by
      intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact hne (h1.symm.trans h2)
    have hcard_bu := Finset.card_biUnion hdisj
    rw [← hbu] at hcard_bu
    change (∑ r : ZMod 5, (S.filter fun x => d.1 * x 0 + d.2 * x 1 = r).card) = 15
    rw [← hcard_bu]; exact hcard15
  have hsum_sq : (∑ d ∈ dirs6.toFinset, ∑ r : ZMod 5, (c d r : Int) ^ 2) = 300 := by
    have hstep : ∀ d : ZMod 5 × ZMod 5,
        (∑ r : ZMod 5, (c d r : Int) ^ 2) =
          ∑ x ∈ S, ∑ y ∈ S, if d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1 then (1 : Int) else 0 := by
      intro d
      have h1 : ∀ r : ZMod 5, (c d r : Int) ^ 2 =
          ∑ x ∈ S, ∑ y ∈ S, if d.1 * x 0 + d.2 * x 1 = r ∧ d.1 * y 0 + d.2 * y 1 = r then (1 : Int) else 0 := by
        intro r
        have hc1 : (c d r : Int) = ∑ x ∈ S, if d.1 * x 0 + d.2 * x 1 = r then (1 : Int) else 0 := by
          dsimp only [c]; rw [Finset.sum_boole]
        rw [sq, hc1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : d.1 * x 0 + d.2 * x 1 = r <;> by_cases hy : d.1 * y 0 + d.2 * y 1 = r <;> simp [hx, hy]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (d.1 * x 0 + d.2 * x 1)]
      · by_cases hxy : d.1 * y 0 + d.2 * y 1 = d.1 * x 0 + d.2 * x 1
        · simp [hxy]
        · have hxy' : ¬(d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1) := Ne.symm hxy
          simp [hxy, hxy']
      · intro r _ hr; rw [if_neg]; intro h; exact hr h.1.symm
      · intro hx; exact absurd (Finset.mem_univ _) hx
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hswap : (∑ x ∈ S, ∑ d ∈ dirs6.toFinset, ∑ y ∈ S,
        if d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1 then (1 : Int) else 0) =
        ∑ x ∈ S, ∑ y ∈ S, ((dirs6.toFinset.filter fun d => d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1).card : Int) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_boole]
    rw [hswap]
    simp_rw [dirs6_pair_count]
    have hinner : ∀ x ∈ S, (∑ y ∈ S, ((if x = y then 6 else 1 : Nat) : Int)) = 20 := by
      intro x hx
      have heq : (∑ y ∈ S, ((if x = y then 6 else 1 : Nat) : Int)) =
          (∑ y ∈ S, ((if x = y then (5 : Int) else 0) + 1)) := by
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> norm_num
      rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hx, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hs15 : (S.card : Int) = 15 := by exact_mod_cast hcard15
      linarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hs15 : (S.card : Int) = 15 := by exact_mod_cast hcard15
    linarith
  have hsum_dev : (∑ d ∈ dirs6.toFinset, ∑ r : ZMod 5, ((c d r : Int) - 3) ^ 2) = 30 := by
    have hexp : ∀ d ∈ dirs6.toFinset,
        (∑ r : ZMod 5, ((c d r : Int) - 3) ^ 2) =
          (∑ r : ZMod 5, (c d r : Int) ^ 2) - 6 * (∑ r : ZMod 5, (c d r : Int)) + 45 := by
      intro d _
      have h1 : ∀ r : ZMod 5, ((c d r : Int) - 3) ^ 2 = (c d r : Int) ^ 2 - 6 * (c d r : Int) + 9 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h9 : (∑ _r : ZMod 5, (9 : Int)) = 45 := by decide
      rw [h9]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_sq]
    have h6s : (∑ d ∈ dirs6.toFinset, 6 * ∑ r : ZMod 5, (c d r : Int)) = 540 := by
      have hi : ∀ d ∈ dirs6.toFinset, 6 * (∑ r : ZMod 5, (c d r : Int)) = 90 := by
        intro d _
        have hs : (∑ r : ZMod 5, (c d r : Int)) = 15 := by exact_mod_cast hsum_d d
        linarith
      rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]
      have hd6 : dirs6.toFinset.card = 6 := by decide
      rw [hd6]; norm_num
    have h45 : (∑ _d ∈ dirs6.toFinset, (45 : Int)) = 270 := by decide
    linarith
  by_contra hnone
  push Not at hnone
  have hle2 : ∀ d ∈ dirs6.toFinset, (∑ r : ZMod 5, ((c d r : Int) - 3) ^ 2) ≤ 2 := by
    intro d hd
    have hne0 : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      have hall : ∀ p ∈ dirs6.toFinset, p.1 ≠ 0 ∨ p.2 ≠ 0 := by decide
      exact hall d hd
    have hlt5 : ∀ r : ZMod 5, c d r < 5 := fun r => by
      have := hMax4 d.1 d.2 r hne0
      rw [← hc_eq d r] at this; omega
    have hsum5 : c d 0 + c d 1 + c d 2 + c d 3 + c d 4 = 15 := by
      have h := hsum_d d
      change (∑ r : Fin 5, c d r) = 15 at h
      rw [Fin.sum_univ_five] at h
      exact h
    have hno2 : (if c d 0 = 4 then 1 else 0) + (if c d 1 = 4 then 1 else 0) +
        (if c d 2 = 4 then 1 else 0) + (if c d 3 = 4 then 1 else 0) + (if c d 4 = 4 then 1 else 0) ≤ 1 := by
      have hpair : ∀ r0 r1 : ZMod 5, r1 ≠ r0 → c d r0 = 4 → c d r1 ≠ 4 := fun r0 r1 hne hc0 => by
        rw [hc_eq] at hc0 ⊢
        exact hnone d.1 d.2 r0 r1 hne0 hne hc0
      by_cases h0 : c d 0 = 4
      · have h1 := hpair 0 1 (by decide) h0; have h2 := hpair 0 2 (by decide) h0
        have h3 := hpair 0 3 (by decide) h0; have h4 := hpair 0 4 (by decide) h0
        simp [h0, h1, h2, h3, h4]
      · by_cases h1 : c d 1 = 4
        · have h2 := hpair 1 2 (by decide) h1; have h3 := hpair 1 3 (by decide) h1
          have h4 := hpair 1 4 (by decide) h1; simp [h0, h1, h2, h3, h4]
        · by_cases h2 : c d 2 = 4
          · have h3 := hpair 2 3 (by decide) h2; have h4 := hpair 2 4 (by decide) h2
            simp [h0, h1, h2, h3, h4]
          · by_cases h3 : c d 3 = 4
            · have h4 := hpair 3 4 (by decide) h3; simp [h0, h1, h2, h3, h4]
            · by_cases h4 : c d 4 = 4 <;> simp [h0, h1, h2, h3, h4]
    have hdev : (∑ r : ZMod 5, ((c d r : Int) - 3) ^ 2) =
        ((c d 0 : Int) - 3) ^ 2 + ((c d 1 : Int) - 3) ^ 2 + ((c d 2 : Int) - 3) ^ 2 +
        ((c d 3 : Int) - 3) ^ 2 + ((c d 4 : Int) - 3) ^ 2 := by
      change (∑ r : Fin 5, ((c d r : Int) - 3) ^ 2) = _
      rw [Fin.sum_univ_five]; rfl
    rw [hdev]
    exact sum_sq_le_two (c d 0) (c d 1) (c d 2) (c d 3) (c d 4)
      (hlt5 0) (hlt5 1) (hlt5 2) (hlt5 3) (hlt5 4) hsum5 hno2
  have htot : (∑ d ∈ dirs6.toFinset, ∑ r : ZMod 5, ((c d r : Int) - 3) ^ 2) ≤
      ∑ _d ∈ dirs6.toFinset, (2 : Int) := Finset.sum_le_sum hle2
  have h12 : (∑ _d ∈ dirs6.toFinset, (2 : Int)) = 12 := by decide
  linarith

private lemma pop15_go_eq (m : Nat) :
    ∀ n acc, pop15.go m n acc = acc + ((Finset.range n).filter fun i => m.testBit i = true).card
  | 0, acc => by simp [pop15.go]
  | n + 1, acc => by
    unfold pop15.go
    rw [pop15_go_eq m n, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

private lemma stabMap15_lt (fl s m15 : Nat) (hfl : fl = 0 ∨ fl = 1) :
    stabMap15 fl s m15 < 2 ^ 15 := by
  have hgo : ∀ i, i ≤ 15 → ∀ a, a < 2 ^ 15 → stabMap15.go fl s m15 i a < 2 ^ 15 := by
    intro i; induction i with
    | zero => intro _ a ha; exact ha
    | succ j ih =>
      intro hj a ha; unfold stabMap15.go; apply ih (by omega)
      by_cases hb : m15.testBit j = true
      · rw [if_pos hb]
        apply Nat.or_lt_two_pow ha
        have hnx : (if fl == 1 then (6 - (2 + j / 5)) % 5 else 2 + j / 5) - 2 < 3 := by
          rcases hfl with rfl | rfl
          · change (2 + j / 5) - 2 < 3; omega
          · change ((6 - (2 + j / 5)) % 5) - 2 < 3; omega
        have hny : s * (j % 5) % 5 < 5 := Nat.mod_lt _ (by decide)
        have hexp : ((if fl == 1 then (6 - (2 + j / 5)) % 5 else 2 + j / 5) - 2) * 5 + s * (j % 5) % 5 < 15 := by omega
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) hexp
      · rw [if_neg hb]; exact ha
  exact hgo 15 (le_refl _) 0 (by decide)

private lemma bestStabOf_mem (f : Nat → Nat → Nat) (hf01 : f 0 1 < 32768) :
    let res := bestStabOf f
    (res.2.1 = 0 ∨ res.2.1 = 1) ∧ 1 ≤ res.2.2 ∧ res.2.2 ≤ 4 ∧
      res.1 = f res.2.1 res.2.2 := by
  let good : Nat × Nat × Nat → Prop := fun acc =>
    (acc.2.1 = 0 ∨ acc.2.1 = 1) ∧ 1 ≤ acc.2.2 ∧ acc.2.2 ≤ 4 ∧ acc.1 = f acc.2.1 acc.2.2
  have hstep : ∀ (acc : Nat × Nat × Nat) (p : Nat × Nat),
      (p.1 = 0 ∨ p.1 = 1) → 1 ≤ p.2 → p.2 ≤ 4 → good acc → good (bestStabStep f acc p) := by
    intro acc p hfl hs1 hs4 hacc
    unfold bestStabStep
    dsimp only
    split_ifs
    · exact ⟨hfl, hs1, hs4, rfl⟩
    · exact hacc
  have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat × Nat × Nat),
      (∀ p ∈ l, (p.1 = 0 ∨ p.1 = 1) ∧ 1 ≤ p.2 ∧ p.2 ≤ 4) → good acc → good (l.foldl (bestStabStep f) acc) := by
    intro l; induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons p ps ih =>
      intro acc hl hacc
      have hp := hl p (List.mem_cons_self ..)
      exact ih (bestStabStep f acc p) (fun q hq => hl q (List.mem_cons_of_mem p hq))
        (hstep acc p hp.1 hp.2.1 hp.2.2 hacc)
  have hinit : good (bestStabStep f (32768, 0, 1) (0, 1)) := by
    unfold bestStabStep
    dsimp only
    rw [if_pos hf01]
    dsimp only [good]
    exact ⟨Or.inl rfl, by omega, by omega, rfl⟩
  have hrest : ∀ p ∈ ([(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4)] : List (Nat × Nat)),
      (p.1 = 0 ∨ p.1 = 1) ∧ 1 ≤ p.2 ∧ p.2 ≤ 4 := by decide
  change good (bestStabOf f)
  unfold bestStabOf
  rw [List.foldl_cons]
  exact hfold [(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4)] _ hrest hinit

private lemma stabMap15_testBit (fl s m15 : Nat)
    (i : Nat) (hi : i < 15) (hbit : m15.testBit i = true) :
    let x := 2 + i / 5
    let y := i % 5
    let nx := if fl == 1 then (6 - x) % 5 else x
    let ny := (s * y) % 5
    (stabMap15 fl s m15).testBit ((nx - 2) * 5 + ny) = true := by
  have hgo : ∀ k acc, (i < k → (stabMap15.go fl s m15 k acc).testBit
      (((if fl == 1 then (6 - (2 + i / 5)) % 5 else 2 + i / 5) - 2) * 5 + (s * (i % 5)) % 5) = true) ∧
      (acc.testBit (((if fl == 1 then (6 - (2 + i / 5)) % 5 else 2 + i / 5) - 2) * 5 + (s * (i % 5)) % 5) = true →
       (stabMap15.go fl s m15 k acc).testBit
        (((if fl == 1 then (6 - (2 + i / 5)) % 5 else 2 + i / 5) - 2) * 5 + (s * (i % 5)) % 5) = true) := by
    intro k; induction k with
    | zero => intro acc; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => h⟩
    | succ j ih =>
      intro acc
      unfold stabMap15.go
      have hacc_pres : ∀ b, acc.testBit b = true →
          (if m15.testBit j = true then acc ||| 1 <<< (((if fl == 1 then (6 - (2 + j / 5)) % 5 else 2 + j / 5) - 2) * 5 + s * (j % 5) % 5) else acc).testBit b = true := by
        intro b hb
        by_cases hbj : m15.testBit j = true
        · rw [if_pos hbj, Nat.testBit_or, hb, Bool.true_or]
        · rw [if_neg hbj]; exact hb
      refine ⟨fun hij => ?_, fun hb => (ih _).2 (hacc_pres _ hb)⟩
      by_cases heq : i = j
      · subst heq
        apply (ih _).2
        rw [if_pos hbit, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true]
      · exact (ih _).1 (by omega)
  exact (hgo 15 0).1 hi

private lemma stab_aff_inv (fl s : Nat) (hfl : fl = 0 ∨ fl = 1) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    let a : ZMod 5 := if fl = 1 then 4 else 1
    let d : ZMod 5 := (s : ZMod 5)⁻¹
    let tx : ZMod 5 := if fl = 1 then 1 else 0
    a * d - 0 * 0 ≠ 0 ∧
    ∀ p : Fin 25,
      let x := f2OfNat p.val
      let y := affMap a 0 0 d tx 0 x
      let py := natOfF2 y
      (p.val < 10 → ((0x3DE : Nat).testBit p.val = false → py = 0 ∨ py = 5)) ∧
      (10 ≤ p.val → 10 ≤ py ∧
        let i := py - 10
        let nx := if fl == 1 then (6 - (2 + i / 5)) % 5 else 2 + i / 5
        let ny := (s * (i % 5)) % 5
        (nx - 2) * 5 + ny = p.val - 10) := by
  have hall : ∀ (fl' : Fin 2) (s' : Fin 5), 1 ≤ s'.val →
      let a : ZMod 5 := if fl'.val = 1 then 4 else 1
      let d : ZMod 5 := match s'.val with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
      let tx : ZMod 5 := if fl'.val = 1 then 1 else 0
      a * d - 0 * 0 ≠ 0 ∧ d * (s'.val : ZMod 5) = 1 ∧
      ∀ p : Fin 25,
        let x := f2OfNat p.val
        let y := affMap a 0 0 d tx 0 x
        let py := natOfF2 y
        (p.val < 10 → ((0x3DE : Nat).testBit p.val = false → py = 0 ∨ py = 5)) ∧
        (10 ≤ p.val → 10 ≤ py ∧
          let i := py - 10
          let nx := if fl'.val == 1 then (6 - (2 + i / 5)) % 5 else 2 + i / 5
          let ny := (s'.val * (i % 5)) % 5
          (nx - 2) * 5 + ny = p.val - 10) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := hall ⟨fl, by omega⟩ ⟨s, by omega⟩ hs1
  have hd_eq : (s : ZMod 5)⁻¹ = match s with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4 :=
    inv_eq_of_mul_eq_one_left h.2.1
  dsimp only
  rw [hd_eq]
  exact ⟨h.1, h.2.2⟩

private lemma line_card_five (a b r : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r).card = 5 := by
  have hall : ∀ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) →
      (Finset.univ.filter fun x : F2 => a' * x 0 + b' * x 1 = r').card = 5 := by decide
  exact hall a b r hab

private lemma testBit_3de_lt10 (p : Nat) (hp : p < 10) :
    (0x3DE : Nat).testBit p = true ↔ p ≠ 0 ∧ p ≠ 5 := by
  have hall : ∀ q : Fin 10, (0x3DE : Nat).testBit q.val = true ↔ q.val ≠ 0 ∧ q.val ≠ 5 := by decide
  exact hall ⟨p, hp⟩

private lemma testBit_3de_ge10 (p : Nat) (hp1 : 10 ≤ p) (hp2 : p < 25) :
    (0x3DE : Nat).testBit p = false := by
  have hall : ∀ q : Fin 25, 10 ≤ q.val → (0x3DE : Nat).testBit q.val = false := by decide
  exact hall ⟨p, hp2⟩ hp1

private lemma natOfF2_ne05_iff (u : F2) (hu : natOfF2 u < 10) :
    (natOfF2 u ≠ 0 ∧ natOfF2 u ≠ 5) ↔ u 1 ≠ 0 := by
  have hall : ∀ v : F2, natOfF2 v < 10 → ((natOfF2 v ≠ 0 ∧ natOfF2 v ≠ 5) ↔ v 1 ≠ 0) := by decide
  exact hall u hu

private lemma lineMasks_mem_dir (lm : Nat) (hlm : lm ∈ lineMasks) :
    ∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by
  have hall : ∀ lm ∈ lineMasks,
      ∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by decide
  exact hall lm hlm

private lemma zmod5_val_lt2_iff (t : ZMod 5) : t.val < 2 ↔ t = 0 ∨ t = 1 := by
  have h : ∀ u : ZMod 5, u.val < 2 ↔ u = 0 ∨ u = 1 := by decide
  exact h t

private lemma row_ne0_card4_0 : (Finset.univ.filter fun x : F2 => x 0 = 0 ∧ x 1 ≠ 0).card = 4 := by decide
private lemma row_ne0_card4_1 : (Finset.univ.filter fun x : F2 => x 0 = 1 ∧ x 1 ≠ 0).card = 4 := by decide

private lemma canonMasks_mem_groups (k : Nat) (hk : k < 26) :
    canonMasks.getD k 0 ∈ ([0x003bdef, 0x003bdf7, 0x003bdfb, 0x003bdfd, 0x003bdfe, 0x003beef, 0x003bef7] : List Nat) ∨
    canonMasks.getD k 0 ∈ ([0x003befb, 0x003befd, 0x003befe, 0x003bf6f, 0x003bf77, 0x003bf7e, 0x011befe] : List Nat) ∨
    canonMasks.getD k 0 ∈ ([0x011bfcf, 0x011edfe, 0x011eefe, 0x011ef7e, 0x011efcf, 0x011efdb] : List Nat) ∨
    canonMasks.getD k 0 ∈ ([0x011efdd, 0x013adfe, 0x013afcf, 0x013befc, 0x013bfce, 0x013eef6] : List Nat) := by
  have h : ∀ j : Fin 26,
      canonMasks.getD j.val 0 ∈ ([0x003bdef, 0x003bdf7, 0x003bdfb, 0x003bdfd, 0x003bdfe, 0x003beef, 0x003bef7] : List Nat) ∨
      canonMasks.getD j.val 0 ∈ ([0x003befb, 0x003befd, 0x003befe, 0x003bf6f, 0x003bf77, 0x003bf7e, 0x011befe] : List Nat) ∨
      canonMasks.getD j.val 0 ∈ ([0x011bfcf, 0x011edfe, 0x011eefe, 0x011ef7e, 0x011efcf, 0x011efdb] : List Nat) ∨
      canonMasks.getD j.val 0 ∈ ([0x011efdd, 0x013adfe, 0x013afcf, 0x013befc, 0x013bfce, 0x013eef6] : List Nat) := by decide
  exact h ⟨k, hk⟩

private lemma reduce_h4_step1 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15)
    (hMax4 : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) :
    ∃ ψ2 : F2 → ℂ, IsNormalized ψ2 ∧ purity ψ2 = purity ψ ∧
      (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0).card = 15 ∧
      (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
        (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) ∧
      ψ2 (pair 0 0) = 0 ∧ ψ2 (pair 1 0) = 0 ∧
      (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 0).card = 4 ∧
      (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1).card = 4 := by
  classical
  rcases exists_par_44 ψ hcard15 hMax4 with ⟨a, b, r0, r1, hab, hr10, hline0, hline1⟩
  let v0 : ZMod 5 := if a ≠ 0 then a⁻¹ else 0
  let v1 : ZMod 5 := if a ≠ 0 then 0 else b⁻¹
  let δ : ZMod 5 := r1 - r0
  have htr := par_line_transform a b r0 r1 hab hr10
  have hdet1 : (δ * v0) * a - (-b) * (δ * v1) ≠ 0 := htr.1
  have hlin1 := htr.2
  let e1 : F2 ≃ F2 := affEquiv (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) hdet1
  let ψ1 : F2 → ℂ := fun x => ψ (e1 x)
  have hψ1_norm : IsNormalized ψ1 :=
    isNormalized_comp_aff ψ hψ (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) hdet1
  have hψ1_pur : purity ψ1 = purity ψ :=
    purity_comp_aff ψ (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) hdet1
  have hψ1_max4 := maxLine4_comp_aff ψ hMax4 (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) hdet1
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hr10
  have hcard15_1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15 := by
    rw [← hcard15]
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      change ψ (e1 (e1.symm y)) ≠ 0; rwa [e1.apply_symm_apply]
  have hline_r0 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0).card = 4 := by
    refine Eq.trans ?_ hline0
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h := hlin1 x; rw [hx.2, mul_zero, zero_add] at h; exact h
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨by change ψ (e1 (e1.symm y)) ≠ 0; rw [e1.apply_symm_apply]; exact hy.1, ?_⟩
      have h := hlin1 (e1.symm y)
      change a * (e1 (e1.symm y)) 0 + b * (e1 (e1.symm y)) 1 = δ * (e1.symm y) 0 + r0 at h
      rw [e1.apply_symm_apply, hy.2] at h
      have h0 : δ * (e1.symm y) 0 = 0 := by linear_combination -h
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact (mul_eq_zero.mp h0).resolve_left hδ_ne
  have hline_r1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 1).card = 4 := by
    refine Eq.trans ?_ hline1
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h := hlin1 x; rw [hx.2, mul_one] at h
      change a * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 0 +
        b * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 1 = r1
      rw [h]; ring
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨by change ψ (e1 (e1.symm y)) ≠ 0; rw [e1.apply_symm_apply]; exact hy.1, ?_⟩
      have h := hlin1 (e1.symm y)
      change a * (e1 (e1.symm y)) 0 + b * (e1 (e1.symm y)) 1 = δ * (e1.symm y) 0 + r0 at h
      rw [e1.apply_symm_apply, hy.2] at h
      have h0 : δ * ((e1.symm y) 0 - 1) = 0 := by linear_combination -h
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hδ_ne)
  -- Step 2: find the missing point on row 0 and row 1, then shear to (0,0) and (1,0)
  have hmiss0 : ∃ y0 : ZMod 5, ψ1 (pair 0 y0) = 0 := by
    by_contra hall; push Not at hall
    have heq : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) =
        (Finset.univ.filter fun x : F2 => x 0 = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hx0; rw [← pair_eta x, hx0]; exact hall (x 1)
    have hc5 : (Finset.univ.filter fun x : F2 => x 0 = 0).card = 5 := by decide
    rw [heq, hc5] at hline_r0; omega
  have hmiss1 : ∃ y1 : ZMod 5, ψ1 (pair 1 y1) = 0 := by
    by_contra hall; push Not at hall
    have heq : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 1) =
        (Finset.univ.filter fun x : F2 => x 0 = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hx0; rw [← pair_eta x, hx0]; exact hall (x 1)
    have hc5 : (Finset.univ.filter fun x : F2 => x 0 = 1).card = 5 := by decide
    rw [heq, hc5] at hline_r1; omega
  rcases hmiss0 with ⟨y0, hy0⟩
  rcases hmiss1 with ⟨y1, hy1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * (y1 - y0) ≠ 0 := by simp; decide
  let e2 : F2 ≃ F2 := affEquiv 1 0 (y1 - y0) 1 0 y0 hdet2
  let ψ2 : F2 → ℂ := fun x => ψ1 (e2 x)
  have hψ2_norm : IsNormalized ψ2 := isNormalized_comp_aff ψ1 hψ1_norm 1 0 (y1 - y0) 1 0 y0 hdet2
  have hψ2_pur : purity ψ2 = purity ψ := by
    rw [← hψ1_pur]; exact purity_comp_aff ψ1 1 0 (y1 - y0) 1 0 y0 hdet2
  have hψ2_max4 := maxLine4_comp_aff ψ1 hψ1_max4 1 0 (y1 - y0) 1 0 y0 hdet2
  have hψ2_00 : ψ2 (pair 0 0) = 0 := by
    change ψ1 (affMap 1 0 (y1 - y0) 1 0 y0 (pair 0 0)) = 0
    have h : affMap 1 0 (y1 - y0) 1 0 y0 (pair 0 0) = pair 0 y0 := by
      funext i; fin_cases i <;> simp [affMap, pair]
    rw [h]; exact hy0
  have hψ2_10 : ψ2 (pair 1 0) = 0 := by
    change ψ1 (affMap 1 0 (y1 - y0) 1 0 y0 (pair 1 0)) = 0
    have h : affMap 1 0 (y1 - y0) 1 0 y0 (pair 1 0) = pair 1 y1 := by
      funext i; fin_cases i <;> simp [affMap, pair]
    rw [h]; exact hy1
  have hcard15_2 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0).card = 15 := by
    rw [← hcard15_1]
    refine Finset.card_bij (fun x _ => e2 x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · intro x _ y _ hxy; exact e2.injective hxy
    · intro y hy
      refine ⟨e2.symm y, ?_, e2.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      change ψ1 (e2 (e2.symm y)) ≠ 0; rwa [e2.apply_symm_apply]
  have hrow0_2 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 0).card = 4 := by
    refine Eq.trans ?_ hline_r0
    refine Finset.card_bij (fun x _ => e2 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      change 1 * x 0 + 0 * x 1 + 0 = 0; rw [hx.2]; ring
    · intro x _ y _ hxy; exact e2.injective hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e2.symm y, ?_, e2.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change ψ1 (e2 (e2.symm y)) ≠ 0; rw [e2.apply_symm_apply]; exact hy.1, ?_⟩
      have h0 : (e2 (e2.symm y)) 0 = (e2.symm y) 0 := by
        change 1 * (e2.symm y) 0 + 0 * (e2.symm y) 1 + 0 = _; ring
      rw [e2.apply_symm_apply, hy.2] at h0; exact h0.symm
  have hrow1_2 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1).card = 4 := by
    refine Eq.trans ?_ hline_r1
    refine Finset.card_bij (fun x _ => e2 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      change 1 * x 0 + 0 * x 1 + 0 = 1; rw [hx.2]; ring
    · intro x _ y _ hxy; exact e2.injective hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e2.symm y, ?_, e2.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change ψ1 (e2 (e2.symm y)) ≠ 0; rw [e2.apply_symm_apply]; exact hy.1, ?_⟩
      have h0 : (e2 (e2.symm y)) 0 = (e2.symm y) 0 := by
        change 1 * (e2.symm y) 0 + 0 * (e2.symm y) 1 + 0 = _; ring
      rw [e2.apply_symm_apply, hy.2] at h0; exact h0.symm
  exact ⟨ψ2, hψ2_norm, hψ2_pur, hcard15_2, hψ2_max4, hψ2_00, hψ2_10, hrow0_2, hrow1_2⟩

private lemma reduce_h4_step2 (ψ2 : F2 → ℂ) (hψ2_norm : IsNormalized ψ2)
    (hcard15_2 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0).card = 15)
    (hψ2_max4 : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (hψ2_00 : ψ2 (pair 0 0) = 0) (hψ2_10 : ψ2 (pair 1 0) = 0)
    (hrow0_2 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 0).card = 4)
    (hrow1_2 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1).card = 4) :
    ∃ ψ3 : F2 → ℂ, IsNormalized ψ3 ∧ purity ψ3 = purity ψ2 ∧
      ∃ bm : Nat, getW witRoot bm ≠ 0 ∧
        ∀ x : F2, (!(0x3DE ||| (bm <<< 10)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
  classical
  -- All 8 points in rows 0,1 with x 1 != 0 have ψ2 != 0
  have hlow8 : ∀ x : F2, (x 0).val < 2 → x 1 ≠ 0 → ψ2 x ≠ 0 := by
    have h0sub : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 0) ⊆
        (Finset.univ.filter fun x : F2 => x 0 = 0 ∧ x 1 ≠ 0) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.2, fun hx1 => hx.1 ?_⟩
      rw [← pair_eta x, hx.2, hx1]; exact hψ2_00
    have h1sub : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1) ⊆
        (Finset.univ.filter fun x : F2 => x 0 = 1 ∧ x 1 ≠ 0) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.2, fun hx1 => hx.1 ?_⟩
      rw [← pair_eta x, hx.2, hx1]; exact hψ2_10
    have hc0 : (Finset.univ.filter fun x : F2 => x 0 = 0 ∧ x 1 ≠ 0).card = 4 := row_ne0_card4_0
    have hc1 : (Finset.univ.filter fun x : F2 => x 0 = 1 ∧ x 1 ≠ 0).card = 4 := row_ne0_card4_1
    have heq0 := Finset.eq_of_subset_of_card_le h0sub (by omega)
    have heq1 := Finset.eq_of_subset_of_card_le h1sub (by omega)
    intro x hlt hx1
    have h01 : x 0 = 0 ∨ x 0 = 1 := (zmod5_val_lt2_iff (x 0)).mp hlt
    rcases h01 with h0 | h1
    · have hm : x ∈ (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 0) := by rw [heq0]; simp [h0, hx1]
      exact (Finset.mem_filter.mp hm).2.1
    · have hm : x ∈ (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1) := by rw [heq1]; simp [h1, hx1]
      exact (Finset.mem_filter.mp hm).2.1
  -- Step 3: build 15-bit mask m15 of rows 2,3,4
  let S15 : Finset Nat := (Finset.range 15).filter fun n => ψ2 (f2OfNat (10 + n)) ≠ 0
  have hS15_card : S15.card = 7 := by
    have hlow : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ (x 0).val < 2).card = 8 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 0)
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1.2] at h2; exact absurd h2.2 (by decide)
      have hun : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 0) ∪
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1) =
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ (x 0).val < 2) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [zmod5_val_lt2_iff (x 0)]; tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun, hrow0_2, hrow1_2] at hc; omega
    have hhi : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ 2 ≤ (x 0).val).card = 7 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ (x 0).val < 2)
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ 2 ≤ (x 0).val) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hun : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ (x 0).val < 2) ∪
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ 2 ≤ (x 0).val) =
          (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (x 0).val < 2
        · have hge : ¬(2 ≤ (x 0).val) := by omega
          simp [h, hge]
        · have hge : 2 ≤ (x 0).val := by omega
          simp [h, hge]
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun, hcard15_2, hlow] at hc; omega
    rw [← hhi]
    refine Finset.card_bij (fun n _ => f2OfNat (10 + n)) ?_ ?_ ?_
    · intro n hn
      simp only [S15, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hn.2, ?_⟩
      have hnat := natOfF2_f2OfNat (10 + n) (by omega)
      unfold natOfF2 at hnat
      have h1lt : (f2OfNat (10 + n) 1).val < 5 := ZMod.val_lt _
      omega
    · intro n1 hn1 n2 hn2 heq
      simp only [S15, Finset.mem_filter, Finset.mem_range] at hn1 hn2
      have h1 := natOfF2_f2OfNat (10 + n1) (by omega)
      have h2 := natOfF2_f2OfNat (10 + n2) (by omega)
      rw [heq] at h1; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hlt25 := natOfF2_lt x
      have hge10 : 10 ≤ natOfF2 x := by unfold natOfF2; omega
      refine ⟨natOfF2 x - 10, ?_, ?_⟩
      · simp only [S15, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
        rw [hadd, f2OfNat_natOfF2]; exact hx.1
      · have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
        rw [hadd, f2OfNat_natOfF2]
  let m15 : Nat := ((List.range 15).filter fun n => decide (n ∈ S15)).foldl (fun acc n => acc ||| (1 <<< n)) 0
  have hm15_bit : ∀ i < 15, m15.testBit i = decide (i ∈ S15) := by
    have hfold_bit : ∀ (l : List Nat) (acc : Nat) (i : Nat),
        (l.foldl (fun a n => a ||| (1 <<< n)) acc).testBit i = (acc.testBit i || decide (i ∈ l)) := by
      intro l; induction l with
      | nil => intro acc i; simp
      | cons a xs ih =>
        intro acc i
        rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia, Ne.symm hia]
    intro i hi
    dsimp only [m15]
    rw [hfold_bit, Nat.zero_testBit, Bool.false_or]
    simp [List.mem_filter, List.mem_range, hi]
  have hm15_lt : m15 < 32768 := by
    have hfold_lt : ∀ (l : List Nat) (acc : Nat), (∀ n ∈ l, n < 15) → acc < 2 ^ 15 →
        l.foldl (fun a n => a ||| (1 <<< n)) acc < 2 ^ 15 := by
      intro l; induction l with
      | nil => intro acc _ ha; exact ha
      | cons a xs ih =>
        intro acc hl ha
        rw [List.foldl_cons]
        refine ih (acc ||| (1 <<< a)) (fun n hn => hl n (List.mem_cons_of_mem a hn)) ?_
        apply Nat.or_lt_two_pow ha
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) (hl a (List.mem_cons_self ..))
    exact hfold_lt _ 0 (fun n hn => by simp [List.mem_filter, List.mem_range] at hn; exact hn.1) (by decide)
  have hm15_pop : pop15 m15 = 7 := by
    unfold pop15
    rw [pop15_go_eq, zero_add]
    have heq : ((Finset.range 15).filter fun i => m15.testBit i = true) = S15 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hi, hb⟩; rw [hm15_bit i hi, decide_eq_true_eq] at hb; exact hb
      · intro hi
        have h15 : i < 15 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact ⟨h15, by rw [hm15_bit i h15, decide_eq_true_eq]; exact hi⟩
    rw [heq, hS15_card]
  have hM_iff : ∀ x : F2, (0x3DE ||| (m15 <<< 10)).testBit (natOfF2 x) = true ↔ ψ2 x ≠ 0 := by
    intro x
    have hlt25 := natOfF2_lt x
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt10 : natOfF2 x < 10
    · have hge_f : decide (10 ≤ natOfF2 x) = false := decide_eq_false (by omega)
      rw [hge_f, Bool.false_and, Bool.or_false]
      rw [testBit_3de_lt10 (natOfF2 x) hlt10, natOfF2_ne05_iff x hlt10]
      have hx0lt : (x 0).val < 2 := by unfold natOfF2 at hlt10; omega
      constructor
      · exact hlow8 x hx0lt
      · intro hne hx1
        have h01 : x 0 = 0 ∨ x 0 = 1 := (zmod5_val_lt2_iff (x 0)).mp hx0lt
        rcases h01 with h0 | h1
        · exact hne (by rw [← pair_eta x, h0, hx1]; exact hψ2_00)
        · exact hne (by rw [← pair_eta x, h1, hx1]; exact hψ2_10)
    · have h3de_f : (0x3DE : Nat).testBit (natOfF2 x) = false :=
        testBit_3de_ge10 (natOfF2 x) (by omega) hlt25
      have hge_t : decide (10 ≤ natOfF2 x) = true := decide_eq_true (by omega)
      rw [h3de_f, Bool.false_or, hge_t, Bool.true_and, hm15_bit (natOfF2 x - 10) (by omega), decide_eq_true_eq]
      simp only [S15, Finset.mem_filter, Finset.mem_range]
      have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
      rw [hadd, f2OfNat_natOfF2]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hno5 : no5Line (0x3DE ||| (m15 <<< 10)) = true := by
    unfold no5Line
    rw [List.all_eq_true]
    intro lm hlm
    rcases lineMasks_mem_dir lm hlm with ⟨la, lb, lr, hlab, hlm_iff⟩
    by_contra hne
    have hand : ((0x3DE ||| (m15 <<< 10)) &&& lm) = lm := by
      rw [bne_iff_ne] at hne
      exact of_not_not hne
    have hsub : (Finset.univ.filter fun x : F2 => la * x 0 + lb * x 1 = lr) ⊆
        (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ la * x 0 + lb * x 1 = lr) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨(hM_iff x).mp ?_, hx⟩
      have h1 : lm.testBit (natOfF2 x) = true := (hlm_iff x).mpr hx
      have h2 := congrArg (fun n => n.testBit (natOfF2 x)) hand
      rw [Nat.testBit_and, h1, Bool.and_true] at h2
      exact h2
    have hc5 : (Finset.univ.filter fun x : F2 => la * x 0 + lb * x 1 = lr).card = 5 :=
      line_card_five la lb lr hlab
    have hle4 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ la * x 0 + lb * x 1 = lr).card ≤ 4 :=
      hψ2_max4 la lb lr hlab
    have hge5 := Finset.card_le_card hsub
    omega
  -- Step 4: apply stabilizer (fl, s) and verified witness from 144-entry witRoot
  have hw_ne := checkOne_imp m15 (checkOne_all m15 hm15_lt) hm15_pop hno5
  have hres := bestStabOf_mem (fun fl s => stabMap15 fl s m15) (stabMap15_lt 0 1 m15 (Or.inl rfl))
  generalize bestStabOf (fun fl s => stabMap15 fl s m15) = res at hw_ne hres
  rcases res with ⟨bm, fl, s⟩
  dsimp only at hw_ne hres
  have hfl : fl = 0 ∨ fl = 1 := hres.1
  have hs1 : 1 ≤ s := hres.2.1
  have hs4 : s ≤ 4 := hres.2.2.1
  have hbm_eq : bm = stabMap15 fl s m15 := hres.2.2.2
  -- Stabilizer affine map e3 : ψ3 x = ψ2 (e3 x) has support contained in 0x3DE ||| (bm <<< 10)
  have hst := stab_aff_inv fl s hfl hs1 hs4
  let sa : ZMod 5 := if fl = 1 then 4 else 1
  let sd : ZMod 5 := (s : ZMod 5)⁻¹
  let stx : ZMod 5 := if fl = 1 then 1 else 0
  have hdet3 : sa * sd - 0 * 0 ≠ 0 := hst.1
  let ψ3 : F2 → ℂ := fun x => ψ2 (affMap sa 0 0 sd stx 0 x)
  have hψ3_norm : IsNormalized ψ3 := isNormalized_comp_aff ψ2 hψ2_norm sa 0 0 sd stx 0 hdet3
  have hψ3_pur : purity ψ3 = purity ψ2 :=
    purity_comp_aff ψ2 sa 0 0 sd stx 0 hdet3
  have hsupp3 : ∀ x : F2, (!(0x3DE ||| (bm <<< 10)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
    intro x hbit
    by_contra hne
    have hpx_lt := natOfF2_lt x
    have hstx := hst.2 ⟨natOfF2 x, hpx_lt⟩
    dsimp only at hstx
    rw [f2OfNat_natOfF2] at hstx
    have hbit_f : (0x3DE ||| (bm <<< 10)).testBit (natOfF2 x) = false := by
      cases hb : (0x3DE ||| (bm <<< 10)).testBit (natOfF2 x) <;> simp [hb] at hbit ⊢
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_false_iff] at hbit_f
    by_cases hlt10 : natOfF2 x < 10
    · have h05 := hstx.1 hlt10 hbit_f.1
      have hzero : ψ3 x = 0 := by
        rcases h05 with h0 | h5
        · have hy : affMap sa 0 0 sd stx 0 x = pair 0 0 := by
            rw [← f2OfNat_natOfF2 (affMap sa 0 0 sd stx 0 x), h0]; rfl
          change ψ2 (affMap sa 0 0 sd stx 0 x) = 0; rw [hy]; exact hψ2_00
        · have hy : affMap sa 0 0 sd stx 0 x = pair 1 0 := by
            rw [← f2OfNat_natOfF2 (affMap sa 0 0 sd stx 0 x), h5]; rfl
          change ψ2 (affMap sa 0 0 sd stx 0 x) = 0; rw [hy]; exact hψ2_10
      exact hne hzero
    · have hge10 : 10 ≤ natOfF2 x := by omega
      have hsthi := hstx.2 hge10
      have hy_ge10 : 10 ≤ natOfF2 (affMap sa 0 0 sd stx 0 x) := hsthi.1
      have hy_lt25 : natOfF2 (affMap sa 0 0 sd stx 0 x) < 25 := natOfF2_lt _
      have hy_bit : m15.testBit (natOfF2 (affMap sa 0 0 sd stx 0 x) - 10) = true := by
        have hM := (hM_iff (affMap sa 0 0 sd stx 0 x)).mpr hne
        rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hM
        have h3de_f : (0x3DE : Nat).testBit (natOfF2 (affMap sa 0 0 sd stx 0 x)) = false :=
          testBit_3de_ge10 _ hy_ge10 hy_lt25
        rw [h3de_f, Bool.false_or, decide_eq_true hy_ge10, Bool.true_and] at hM
        exact hM
      have hbm_t : bm.testBit (natOfF2 x - 10) = true := by
        rw [hbm_eq, ← hsthi.2]
        exact stabMap15_testBit fl s m15 (natOfF2 (affMap sa 0 0 sd stx 0 x) - 10) (by omega) hy_bit
      have hbm_f := hbit_f.2
      rw [decide_eq_true hge10, Bool.true_and, hbm_t] at hbm_f
      cases hbm_f
  exact ⟨ψ3, hψ3_norm, hψ3_pur, bm, hw_ne, hsupp3⟩

end
end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  classical
  intro h1 h2 h3 h4 ψ hψ hcard15 _ _ _ _ _ _ _ _ hMax4
  rcases reduce_h4_step1 ψ hψ hcard15 hMax4 with
    ⟨ψ2, hψ2_norm, hψ2_pur, hcard15_2, hψ2_max4, hψ2_00, hψ2_10, hrow0_2, hrow1_2⟩
  rcases reduce_h4_step2 ψ2 hψ2_norm hcard15_2 hψ2_max4 hψ2_00 hψ2_10 hrow0_2 hrow1_2 with
    ⟨ψ3, hψ3_norm, hψ3_pur2, bm, hw_ne, hsupp3⟩
  have hψ3_pur : purity ψ3 = purity ψ := hψ3_pur2.trans hψ2_pur
  have hentry := checkWTree_getW witRoot h_wtree_ok bm hw_ne
  unfold checkEntry at hentry
  have hw_beq : (getW witRoot bm == 0) = false := beq_false_of_ne hw_ne
  rw [if_neg (by rw [hw_beq]; decide)] at hentry
  -- Unpack witness from hentry
  set w := getW witRoot bm
  set v := w - 1
  set k := v % 32
  set g := v / 32
  set ty := g % 5
  set g1 := g / 5
  set tx := g1 % 5
  set g2 := g1 / 5
  set d := g2 % 5
  set g3 := g2 / 5
  set c := g3 % 5
  set g4 := g3 / 5
  set b' := g4 % 5
  set a' := g4 / 5
  set det := (a' * d + 25 - b' * c) % 5
  have hguard : (det == 0 || decide (k ≥ 26) || decide (a' ≥ 5)) = false := by
    by_contra h
    have ht : (det == 0 || decide (k ≥ 26) || decide (a' ≥ 5)) = true := by
      cases hval : (det == 0 || decide (k ≥ 26) || decide (a' ≥ 5))
      · exact absurd hval h
      · rfl
    rw [if_pos ht] at hentry; cases hentry
  rw [if_neg (by rw [hguard]; decide)] at hentry
  unfold check25 at hentry
  have hdet_nat : det ≠ 0 := by intro h0; simp [h0] at hguard
  have hk26 : k < 26 := by
    by_contra hge
    have : decide (k ≥ 26) = true := decide_eq_true (by omega)
    simp [this] at hguard
  have ha5 : a' < 5 := by
    by_contra hge
    have : decide (a' ≥ 5) = true := decide_eq_true (by omega)
    simp [this] at hguard
  have hdet4 : (a' : ZMod 5) * (d : ZMod 5) - (b' : ZMod 5) * (c : ZMod 5) ≠ 0 :=
    det_nat_ne_zero a' b' c d ha5 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) hdet_nat
  let ψ4 : F2 → ℂ := fun x =>
    ψ3 (affMap (a' : ZMod 5) (b' : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x)
  have hψ4_norm : IsNormalized ψ4 :=
    isNormalized_comp_aff ψ3 hψ3_norm (a' : ZMod 5) (b' : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) hdet4
  have hψ4_pur : purity ψ4 = purity ψ := by
    rw [← hψ3_pur]
    exact purity_comp_aff ψ3 (a' : ZMod 5) (b' : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) hdet4
  let cm := canonMasks.getD k 0
  have hsupp4 : ∀ x : F2, !cm.testBit (5 * (x 0).val + (x 1).val) = true → ψ4 x = 0 := by
    intro x hx
    apply hsupp3
    rw [natOfF2_affMap_nat]
    have hx' : (!cm.testBit (natOfF2 x)) = true := by
      change (!decide (cm.testBit (natOfF2 x) = true)) = true at hx
      cases hb : cm.testBit (natOfF2 x) <;> simp [hb] at hx ⊢
    exact check25_go_spec a' b' c d tx ty cm (0x3DE ||| (bm <<< 10)) 25 hentry (natOfF2 x) (natOfF2_lt x) hx'
  rw [← hψ4_pur]
  rcases canonMasks_mem_groups k hk26 with hm | hm | hm | hm
  · exact h1 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h2 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h3 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h4 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
