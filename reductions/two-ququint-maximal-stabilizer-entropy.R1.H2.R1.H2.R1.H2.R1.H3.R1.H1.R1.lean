import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @derek1403, @justinehler
-- Affine-orbit classification of all 26 par55 orbits (|supp psi| = 15 with two parallel 5-lines
-- and at least 4 occupied lines in every direction).
-- Maps the two parallel 5-lines to x 0 = 0 and x 0 = 1, then applies an explicit AGL(2,5) witness
-- from the verified 3000-entry witness table to land inside one of the 26 canonical masks,
-- partitioned into four groups (7, 7, 6, 6).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x000bfff, 0x000fdff, 0x000ffef, 0x0019fff, 0x001afff, 0x001fcff, 0x001fd7f] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x001ffe7, 0x001ffeb, 0x0109fff, 0x010b7ff, 0x010bbff, 0x010fcff, 0x010fdbf] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x010fddf, 0x0118fff, 0x01197ff, 0x011a7ff, 0x011abff, 0x011b3ff] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011e3ff, 0x011ffe3, 0x011ffe5, 0x011ffe6, 0x011ffea, 0x011fff1] : List Nat),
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
  [0x000bfff, 0x000fdff, 0x000ffef, 0x0019fff, 0x001afff, 0x001fcff, 0x001fd7f, 0x001ffe7, 0x001ffeb, 0x0109fff, 0x010b7ff, 0x010bbff, 0x010fcff, 0x010fdbf, 0x010fddf, 0x0118fff, 0x01197ff, 0x011a7ff, 0x011abff, 0x011b3ff, 0x011e3ff, 0x011ffe3, 0x011ffe5, 0x011ffe6, 0x011ffea, 0x011fff1]

private def witC0 : WTree := WTree.N 722 202598 (WTree.N 398 103300 (WTree.N 229 201767 (WTree.N 157 100865 (WTree.N 107 100805 (WTree.N 79 101633 (WTree.N 59 102401 (WTree.N 55 101601 (WL 47 100801) WTree.L) (WTree.N 62 107265 (WL 61 103201) WTree.L)) (WTree.N 93 107297 (WTree.N 91 103233 (WL 87 102433) WTree.L) (WTree.N 103 100804 (WL 94 100833) WTree.L))) (WTree.N 121 107300 (WTree.N 115 103236 (WTree.N 110 115268 (WL 109 112837) WTree.L) (WTree.N 118 116901 (WL 117 104869) WTree.L)) (WTree.N 143 102465 (WTree.N 124 111204 (WL 122 108933) WTree.L) (WTree.N 155 107329 (WL 151 103265) WTree.L)))) (WTree.N 199 103268 (WTree.N 179 105669 (WTree.N 171 110436 (WTree.N 167 101605 (WL 158 101665) WTree.L) (WTree.N 174 117701 (WL 173 102468) WTree.L)) (WTree.N 185 109733 (WTree.N 182 106532 (WL 181 101604) WTree.L) (WTree.N 188 113637 (WL 186 105668) WTree.L))) (WTree.N 214 100837 (WTree.N 206 100836 (WTree.N 205 116933 (WL 203 104901) WTree.L) (WTree.N 213 108805 (WL 211 107332) WTree.L)) (WTree.N 220 115300 (WTree.N 218 112869 (WL 217 111236) WTree.L) (WL 227 200966))))) (WTree.N 327 105701 (WTree.N 285 101697 (WTree.N 242 209863 (WTree.N 234 213831 (WTree.N 233 217799 (WL 230 203430) WTree.L) (WTree.N 241 209062 (WL 236 205094) WTree.L)) (WTree.N 271 103297 (WTree.N 248 207398 (WL 244 205895) WTree.L) (WTree.N 283 100897 (WL 279 107201) WTree.L))) (WTree.N 307 117637 (WTree.N 299 102404 (WTree.N 295 113733 (WL 286 102497) WTree.L) (WTree.N 302 109669 (WL 301 101700) WTree.L)) (WTree.N 313 101701 (WTree.N 310 105604 (WL 309 106468) WTree.L) (WTree.N 316 105605 (WL 314 110532) WTree.L)))) (WTree.N 358 213031 (WTree.N 342 110468 (WTree.N 334 101637 (WTree.N 333 106404 (WL 331 101636) WTree.L) (WTree.N 341 105700 (WL 339 109605) WTree.L)) (WTree.N 348 117733 (WTree.N 346 102500 (WL 345 113669) WTree.L) (WTree.N 357 206694 (WL 355 200967) WTree.L))) (WTree.N 372 210662 (WTree.N 364 205095 (WTree.N 362 201798 (WL 361 202566) WTree.L) (WTree.N 370 214630 (WL 369 209063) WTree.L)) (WTree.N 395 108837 (WTree.N 391 107204 (WL 376 216999) WTree.L) (WL 397 100869)))))) (WTree.N 583 117669 (WTree.N 466 217831 (WTree.N 428 201031 (WTree.N 412 100868 (WTree.N 406 104933 (WTree.N 405 112901 (WL 403 111268) WTree.L) (WTree.N 410 116805 (WL 409 115332) WTree.L)) (WTree.N 422 208967 (WTree.N 421 202630 (WL 419 217063) WTree.L) (WTree.N 426 214694 (WL 425 201862) WTree.L))) (WTree.N 453 209895 (WTree.N 436 206598 (WTree.N 434 210566 (WL 433 204999) WTree.L) (WTree.N 451 209094 (WL 440 213095) WTree.L)) (WTree.N 458 201799 (WTree.N 457 205767 (WL 454 200998) WTree.L) (WTree.N 465 207430 (WL 460 203462) WTree.L)))) (WTree.N 542 103329 (WTree.N 488 203458 (WTree.N 481 200962 (WTree.N 472 204966 (WL 468 213863) WTree.L) (WTree.N 484 202626 (WL 482 201794) WTree.L)) (WTree.N 535 100929 (WTree.N 527 107233 (WL 496 206594) WTree.L) (WTree.N 541 102529 (WL 539 101729) WTree.L))) (WTree.N 565 100933 (WTree.N 557 108901 (WTree.N 555 116869 (WL 551 115236) WTree.L) (WTree.N 563 100932 (WL 558 111332) WTree.L)) (WTree.N 570 104837 (WTree.N 569 103204 (WL 566 112805) WTree.L) (WL 572 107268))))) (WTree.N 659 113701 (WTree.N 614 205062 (WTree.N 598 102436 (WTree.N 590 113605 (WTree.N 589 105636 (WL 587 106500) WTree.L) (WTree.N 597 110404 (WL 595 101733) WTree.L)) (WTree.N 604 109701 (WTree.N 602 101732 (WL 601 105637) WTree.L) (WTree.N 613 213799 (WL 611 203398) WTree.L))) (WTree.N 628 217767 (WTree.N 620 207366 (WTree.N 618 205863 (WL 617 209831) WTree.L) (WTree.N 626 201895 (WL 625 201094) WTree.L)) (WTree.N 651 105732 (WTree.N 647 109637 (WL 632 209030) WTree.L) (WTree.N 654 105733 (WL 653 110500) WTree.L)))) (WTree.N 689 201095 (WTree.N 675 212999 (WTree.N 665 117605 (WTree.N 662 101668 (WL 661 102532) WTree.L) (WTree.N 668 101669 (WL 666 106436) WTree.L)) (WTree.N 681 214598 (WTree.N 678 205063 (WL 677 201766) WTree.L) (WTree.N 684 216967 (WL 682 210630) WTree.L))) (WTree.N 710 200999 (WTree.N 696 209031 (WTree.N 692 202694 (WL 690 206662) WTree.L) (WTree.N 709 214662 (WL 707 209095) WTree.L)) (WTree.N 716 213063 (WTree.N 714 206566 (WL 713 210694) WTree.L) (WL 721 217031))))))) (WTree.N 1137 119348 (WTree.N 906 209767 (WTree.N 817 203366 (WTree.N 787 115204 (WTree.N 744 206562 (WTree.N 737 201762 (WTree.N 728 204967 (WL 724 201830) WTree.L) (WTree.N 740 203426 (WL 738 202594) WTree.L)) (WTree.N 779 112933 (WTree.N 775 111300 (WL 752 201090) WTree.L) (WTree.N 782 107236 (WL 781 104805) WTree.L))) (WTree.N 803 205030 (WTree.N 793 100900 (WTree.N 790 108869 (WL 789 116837) WTree.L) (WTree.N 796 103332 (WL 794 100901) WTree.L)) (WTree.N 809 201863 (WTree.N 806 207494 (WL 805 205831) WTree.L) (WTree.N 812 208998 (WL 810 217895) WTree.L)))) (WTree.N 852 214566 (WTree.N 838 217095 (WTree.N 824 201062 (WTree.N 820 209799 (WL 818 213767) WTree.L) (WTree.N 837 210598 (WL 835 205031) WTree.L)) (WTree.N 844 208999 (WTree.N 842 202662 (WL 841 206630) WTree.L) (WTree.N 850 201894 (WL 849 212967) WTree.L))) (WTree.N 880 201890 (WTree.N 866 203394 (WTree.N 865 202562 (WL 856 201063) WTree.L) (WTree.N 872 201058 (WL 868 206690) WTree.L)) (WTree.N 902 208966 (WTree.N 901 217863 (WL 899 207462) WTree.L) (WL 905 213895))))) (WTree.N 1070 100812 (WTree.N 962 200994 (WTree.N 929 203362 (WTree.N 914 205799 (WTree.N 913 204998 (WL 908 201030) WTree.L) (WTree.N 920 203494 (WL 916 201831) WTree.L)) (WTree.N 936 201858 (WTree.N 932 201026 (WL 930 206658) WTree.L) (WTree.N 961 206626 (WL 944 202690) WTree.L))) (WTree.N 1051 402723 (WTree.N 976 203490 (WTree.N 968 202658 (WL 964 201826) WTree.L) (WTree.N 1047 401923 (WL 1039 401123) WTree.L)) (WTree.N 1063 100810 (WTree.N 1054 405987 (WL 1053 403523) WTree.L) (WTree.N 1069 100811 (WL 1067 102410) WTree.L)))) (WTree.N 1109 116939 (WTree.N 1084 103212 (WTree.N 1078 101612 (WTree.N 1077 101610 (WL 1075 101611) WTree.L) (WTree.N 1082 102412 (WL 1081 103210) WTree.L)) (WTree.N 1101 118538 (WTree.N 1099 118540 (WL 1095 119338) WTree.L) (WTree.N 1107 119340 (WL 1102 117739) WTree.L))) (WTree.N 1125 100817 (WTree.N 1114 117740 (WTree.N 1113 116940 (WL 1110 117738) WTree.L) (WTree.N 1123 100816 (WL 1116 116938) WTree.L)) (WTree.N 1130 100819 (WTree.N 1129 100818 (WL 1126 119344) WTree.L) (WL 1132 100820)))))) (WTree.N 1306 108875 (WTree.N 1219 115317 (WTree.N 1178 113706 (WTree.N 1165 114508 (WTree.N 1144 100821 (WTree.N 1140 119346 (WL 1138 119347) WTree.L) (WTree.N 1163 113708 (WL 1159 112908) WTree.L)) (WTree.N 1173 114506 (WTree.N 1171 112906 (WL 1166 115308) WTree.L) (WTree.N 1177 113707 (WL 1174 112907) WTree.L))) (WTree.N 1194 101621 (WTree.N 1189 101616 (WTree.N 1187 101618 (WL 1180 115306) WTree.L) (WTree.N 1193 114516 (WL 1190 101619) WTree.L)) (WTree.N 1202 101620 (WTree.N 1201 101617 (WL 1196 114515) WTree.L) (WTree.N 1208 114514 (WL 1204 114512) WTree.L)))) (WTree.N 1252 213870 (WTree.N 1233 116948 (WTree.N 1225 116947 (WTree.N 1222 115316 (WL 1221 116946) WTree.L) (WTree.N 1228 116944 (WL 1226 115315) WTree.L)) (WTree.N 1240 115312 (WTree.N 1236 115313 (WL 1234 115314) WTree.L) (WTree.N 1250 219503 (WL 1249 200973) WTree.L))) (WTree.N 1294 108874 (WTree.N 1287 109675 (WTree.N 1264 207405 (WL 1256 209039) WTree.L) (WTree.N 1293 109676 (WL 1291 109674) WTree.L)) (WTree.N 1302 110474 (WTree.N 1301 110476 (WL 1299 111274) WTree.L) (WL 1305 111276))))) (WTree.N 1380 213869 (WTree.N 1347 110482 (WTree.N 1322 109680 (WTree.N 1317 109684 (WTree.N 1315 102417 (WL 1308 108876) WTree.L) (WTree.N 1321 102416 (WL 1318 109682) WTree.L)) (WTree.N 1330 102420 (WTree.N 1329 102418 (WL 1324 109683) WTree.L) (WTree.N 1336 102419 (WL 1332 102421) WTree.L))) (WTree.N 1361 110483 (WTree.N 1353 110485 (WTree.N 1350 110481 (WL 1349 110484) WTree.L) (WTree.N 1356 117746 (WL 1354 117748) WTree.L)) (WTree.N 1368 117747 (WTree.N 1364 117744 (WL 1362 110480) WTree.L) (WTree.N 1378 217102 (WL 1377 202573) WTree.L)))) (WTree.N 1432 111284 (WTree.N 1417 111283 (WTree.N 1411 111280 (WTree.N 1392 206607 (WL 1384 209839) WTree.L) (WTree.N 1414 112916 (WL 1413 112915) WTree.L)) (WTree.N 1425 112912 (WTree.N 1420 111285 (WL 1418 111282) WTree.L) (WTree.N 1428 112914 (WL 1426 111281) WTree.L))) (WTree.N 1473 200975 (WTree.N 1444 213871 (WTree.N 1442 217901 (WL 1441 200974) WTree.L) (WTree.N 1456 206605 (WL 1448 210639) WTree.L)) (WTree.N 1480 211439 (WTree.N 1476 213069 (WL 1474 219501) WTree.L) (WL 1488 205806)))))))
private def witC1 : WTree := WTree.N 2408 214703 (WTree.N 2099 104874 (WTree.N 1698 217903 (WTree.N 1609 105648 (WTree.N 1573 103218 (WTree.N 1557 105644 (WTree.N 1549 105642 (WTree.N 1547 104843 (WL 1543 107244) WTree.L) (WTree.N 1555 104844 (WL 1550 107242) WTree.L)) (WTree.N 1562 106442 (WTree.N 1561 104842 (WL 1558 106444) WTree.L) (WTree.N 1571 104852 (WL 1564 105643) WTree.L))) (WTree.N 1586 104851 (WTree.N 1578 104850 (WTree.N 1577 103217 (WL 1574 103221) WTree.L) (WTree.N 1585 103216 (WL 1580 103220) WTree.L)) (WTree.N 1603 118547 (WTree.N 1592 104848 (WL 1588 103219) WTree.L) (WTree.N 1606 118546 (WL 1605 118544) WTree.L)))) (WTree.N 1667 113715 (WTree.N 1624 105650 (WTree.N 1617 105651 (WTree.N 1612 105649 (WL 1610 118548) WTree.L) (WTree.N 1620 105652 (WL 1618 105653) WTree.L)) (WTree.N 1636 215469 (WTree.N 1634 217103 (WL 1633 201774) WTree.L) (WTree.N 1648 207407 (WL 1640 209037) WTree.L))) (WTree.N 1681 113714 (WTree.N 1673 113716 (WTree.N 1670 106451 (WL 1669 106453) WTree.L) (WTree.N 1676 106450 (WL 1674 106448) WTree.L)) (WTree.N 1688 106449 (WTree.N 1684 106452 (WL 1682 113712) WTree.L) (WL 1697 201773))))) (WTree.N 1840 205007 (WTree.N 1798 108880 (WTree.N 1732 214669 (WTree.N 1712 205006 (WTree.N 1704 210637 (WL 1700 214671) WTree.L) (WTree.N 1730 218703 (WL 1729 201775) WTree.L)) (WTree.N 1760 301602 (WTree.N 1744 205805 (WL 1736 209038) WTree.L) (WTree.N 1797 107251 (WL 1795 107252) WTree.L))) (WTree.N 1812 108883 (WTree.N 1804 107248 (WTree.N 1802 107249 (WL 1801 107250) WTree.L) (WTree.N 1810 108882 (WL 1809 107253) WTree.L)) (WTree.N 1826 217101 (WTree.N 1825 203373 (WL 1816 108884) WTree.L) (WTree.N 1832 209838 (WL 1828 215471) WTree.L)))) (WTree.N 1952 303202 (WTree.N 1888 302402 (WTree.N 1860 213070 (WTree.N 1858 218701 (WL 1857 202575) WTree.L) (WTree.N 1872 205807 (WL 1864 209837) WTree.L)) (WTree.N 1924 213071 (WTree.N 1922 217902 (WL 1921 203375) WTree.L) (WTree.N 1936 205005 (WL 1928 211437) WTree.L))) (WTree.N 2078 401155 (WTree.N 2071 402755 (WTree.N 2063 401955 (WL 1984 306466) WTree.L) (WTree.N 2077 406019 (WL 2075 403555) WTree.L)) (WTree.N 2093 106476 (WTree.N 2091 105676 (WL 2087 104876) WTree.L) (WL 2094 107276)))))) (WTree.N 2245 119219 (WTree.N 2164 104882 (WTree.N 2134 102442 (WTree.N 2119 101643 (WTree.N 2105 105675 (WTree.N 2102 104875 (WL 2101 106474) WTree.L) (WTree.N 2108 107274 (WL 2106 105674) WTree.L)) (WTree.N 2126 100842 (WTree.N 2125 101644 (WL 2123 101642) WTree.L) (WTree.N 2133 102444 (WL 2131 103242) WTree.L))) (WTree.N 2150 104884 (WTree.N 2140 100844 (WTree.N 2138 100843 (WL 2137 103244) WTree.L) (WTree.N 2149 104883 (WL 2147 103248) WTree.L)) (WTree.N 2156 103253 (WTree.N 2154 103250 (WL 2153 103251) WTree.L) (WTree.N 2162 103249 (WL 2161 104880) WTree.L)))) (WTree.N 2211 105683 (WTree.N 2195 116812 (WTree.N 2187 116811 (WTree.N 2183 119212 (WL 2168 103252) WTree.L) (WTree.N 2190 119210 (WL 2189 117610) WTree.L)) (WTree.N 2201 116810 (WTree.N 2198 118412 (WL 2197 117612) WTree.L) (WTree.N 2204 117611 (WL 2202 118410) WTree.L))) (WTree.N 2225 105682 (WTree.N 2217 105684 (WTree.N 2214 118419 (WL 2213 105685) WTree.L) (WTree.N 2220 118418 (WL 2218 118416) WTree.L)) (WTree.N 2232 105681 (WTree.N 2228 118420 (WL 2226 105680) WTree.L) (WL 2243 119220))))) (WTree.N 2339 113746 (WTree.N 2280 215501 (WTree.N 2258 100850 (WTree.N 2250 100849 (WTree.N 2249 119218 (WL 2246 100848) WTree.L) (WTree.N 2257 100853 (WL 2252 119216) WTree.L)) (WTree.N 2273 207439 (WTree.N 2264 100852 (WL 2260 100851) WTree.L) (WTree.N 2276 216975 (WL 2274 201806) WTree.L))) (WTree.N 2323 113739 (WTree.N 2315 114538 (WTree.N 2311 112938 (WL 2288 209069) WTree.L) (WTree.N 2318 112940 (WL 2317 112939) WTree.L)) (WTree.N 2329 115338 (WTree.N 2326 113740 (WL 2325 113738) WTree.L) (WTree.N 2332 115340 (WL 2330 114540) WTree.L)))) (WTree.N 2374 101650 (WTree.N 2353 106481 (WTree.N 2345 106484 (WTree.N 2342 113747 (WL 2341 113744) WTree.L) (WTree.N 2348 106483 (WL 2346 106485) WTree.L)) (WTree.N 2360 106482 (WTree.N 2356 106480 (WL 2354 113748) WTree.L) (WTree.N 2373 101652 (WL 2371 101649) WTree.L))) (WTree.N 2388 101653 (WTree.N 2380 101651 (WTree.N 2378 101648 (WL 2377 114544) WTree.L) (WTree.N 2386 114548 (WL 2385 114546) WTree.L)) (WTree.N 2402 201805 (WTree.N 2401 205038 (WL 2392 114547) WTree.L) (WL 2404 217775))))))) (WTree.N 2881 206637 (WTree.N 2634 109716 (WTree.N 2571 110508 (WTree.N 2465 205837 (WTree.N 2442 116818 (WTree.N 2437 115346 (WTree.N 2435 116820 (WL 2416 210669) WTree.L) (WTree.N 2441 115345 (WL 2438 115349) WTree.L)) (WTree.N 2450 116819 (WTree.N 2449 115344 (WL 2444 115348) WTree.L) (WTree.N 2456 116816 (WL 2452 115347) WTree.L))) (WTree.N 2498 201005 (WTree.N 2472 214701 (WTree.N 2468 218575 (WL 2466 201807) WTree.L) (WTree.N 2497 207437 (WL 2480 209070) WTree.L)) (WTree.N 2512 209071 (WTree.N 2504 213902 (WL 2500 219375) WTree.L) (WTree.N 2567 111306 (WL 2528 301634) WTree.L)))) (WTree.N 2601 108915 (WTree.N 2585 108908 (WTree.N 2579 111308 (WTree.N 2574 109707 (WL 2573 110506) WTree.L) (WTree.N 2582 109706 (WL 2581 108907) WTree.L)) (WTree.N 2595 107285 (WTree.N 2588 108906 (WL 2586 109708) WTree.L) (WTree.N 2598 107284 (WL 2597 108914) WTree.L))) (WTree.N 2616 107280 (WTree.N 2609 108916 (WTree.N 2604 108912 (WL 2602 107283) WTree.L) (WTree.N 2612 107281 (WL 2610 107282) WTree.L)) (WTree.N 2630 102449 (WTree.N 2629 102452 (WL 2627 102450) WTree.L) (WL 2633 102453))))) (WTree.N 2728 213102 (WTree.N 2693 110512 (WTree.N 2657 205039 (WTree.N 2642 102448 (WTree.N 2641 102451 (WL 2636 109714) WTree.L) (WTree.N 2648 109715 (WL 2644 109712) WTree.L)) (WTree.N 2664 215503 (WTree.N 2660 216973 (WL 2658 203405) WTree.L) (WTree.N 2691 110515 (WL 2672 209870) WTree.L))) (WTree.N 2706 110517 (WTree.N 2698 110516 (WTree.N 2697 117616 (WL 2694 110514) WTree.L) (WTree.N 2705 117619 (WL 2700 110513) WTree.L)) (WTree.N 2721 205839 (WTree.N 2712 117618 (WL 2708 117620) WTree.L) (WTree.N 2724 218573 (WL 2722 202607) WTree.L)))) (WTree.N 2826 112947 (WTree.N 2768 209871 (WTree.N 2754 202605 (WTree.N 2753 206639 (WL 2736 209869) WTree.L) (WTree.N 2760 213901 (WL 2756 216974) WTree.L)) (WTree.N 2821 111313 (WTree.N 2819 112944 (WL 2784 302434) WTree.L) (WTree.N 2825 112946 (WL 2822 111312) WTree.L))) (WTree.N 2849 205037 (WTree.N 2834 111315 (WTree.N 2833 111316 (WL 2828 112948) WTree.L) (WTree.N 2840 111317 (WL 2836 111314) WTree.L)) (WTree.N 2856 213103 (WTree.N 2852 217774 (WL 2850 203407) WTree.L) (WL 2864 211469)))))) (WTree.N 3184 415444 (WTree.N 3109 401143 (WTree.N 3008 300834 (WTree.N 2945 205838 (WTree.N 2888 213903 (WTree.N 2884 217773 (WL 2882 201006) WTree.L) (WTree.N 2912 303234 (WL 2896 210671) WTree.L)) (WTree.N 2952 213101 (WTree.N 2948 219373 (WL 2946 201007) WTree.L) (WTree.N 2976 306498 (WL 2960 211471) WTree.L))) (WTree.N 3093 409257 (WTree.N 3085 405193 (WTree.N 3083 401129 (WL 3079 401128) WTree.L) (WTree.N 3091 403560 (WL 3086 407624) WTree.L)) (WTree.N 3098 417225 (WTree.N 3097 411528 (WL 3094 413161) WTree.L) (WTree.N 3107 101462 (WL 3100 405192) WTree.L)))) (WTree.N 3145 107129 (WTree.N 3122 106295 (WTree.N 3114 111129 (WTree.N 3113 103063 (WL 3110 117592) WTree.L) (WTree.N 3121 103866 (WL 3116 111928) WTree.L)) (WTree.N 3139 103894 (WTree.N 3128 107894 (WL 3124 419671) WTree.L) (WTree.N 3142 101498 (WL 3141 119063) WTree.L))) (WTree.N 3160 113592 (WTree.N 3153 107928 (WTree.N 3148 117462 (WL 3146 102295) WTree.L) (WTree.N 3156 405207 (WL 3154 403575) WTree.L)) (WTree.N 3172 409108 (WTree.N 3170 403408 (WL 3169 400976) WTree.L) (WL 3176 411381))))) (WTree.N 3333 114295 (WTree.N 3234 405843 (WTree.N 3212 119894 (WTree.N 3206 103928 (WTree.N 3205 103129 (WL 3203 109592) WTree.L) (WTree.N 3210 407639 (WL 3209 118295) WTree.L)) (WTree.N 3220 115063 (WTree.N 3218 409271 (WL 3217 113462) WTree.L) (WTree.N 3233 401778 (WL 3224 115866) WTree.L))) (WTree.N 3268 405072 (WTree.N 3248 410609 (WTree.N 3240 406706 (WL 3236 402643) WTree.L) (WTree.N 3266 419380 (WL 3265 415477) WTree.L)) (WTree.N 3296 300806 (WTree.N 3280 413044 (WL 3272 407504) WTree.L) (WL 3331 111866)))) (WTree.N 3368 414611 (WTree.N 3346 111063 (WTree.N 3338 413175 (WTree.N 3337 411543 (WL 3334 109462) WTree.L) (WTree.N 3345 115894 (WL 3340 105592) WTree.L)) (WTree.N 3361 402577 (WTree.N 3352 119928 (WL 3348 106393) WTree.L) (WTree.N 3364 417811 (WL 3362 413906) WTree.L))) (WTree.N 3408 406579 (WTree.N 3394 401809 (WTree.N 3393 410642 (WL 3376 418674) WTree.L) (WTree.N 3400 409779 (WL 3396 405874) WTree.L)) (WTree.N 3458 416980 (WTree.N 3457 411440 (WL 3424 300807) WTree.L) (WL 3460 401045)))))))
private def witC2 : WTree := WTree.N 4678 113618 (WTree.N 4280 109746 (WTree.N 4141 109738 (WTree.N 3680 303238 (WTree.N 3604 110295 (WTree.N 3590 111894 (WTree.N 3520 308934 (WTree.N 3488 316903 (WL 3472 409008) WTree.L) (WTree.N 3589 415607 (WL 3587 115928) WTree.L)) (WTree.N 3596 107866 (WTree.N 3594 107063 (WL 3593 417239) WTree.L) (WTree.N 3602 102393 (WL 3601 101592) WTree.L))) (WTree.N 3632 419472 (WTree.N 3618 407445 (WTree.N 3617 405012 (WL 3608 105462) WTree.L) (WTree.N 3624 417040 (WL 3620 411508) WTree.L)) (WTree.N 3652 406673 (WTree.N 3650 402610 (WL 3649 418707) WTree.L) (WTree.N 3664 401907 (WL 3656 417842) WTree.L)))) (WTree.N 3856 403509 (WTree.N 3744 312839 (WTree.N 3716 414578 (WTree.N 3714 410675 (WL 3713 413875) WTree.L) (WTree.N 3728 409810 (WL 3720 405905) WTree.L)) (WTree.N 3842 413104 (WTree.N 3841 407412 (WL 3776 308935) WTree.L) (WTree.N 3848 401076 (WL 3844 415376) WTree.L))) (WTree.N 4123 406051 (WTree.N 3968 307302 (WTree.N 3904 304871 (WL 3872 304870) WTree.L) (WTree.N 4119 403587 (WL 4111 402787) WTree.L)) (WTree.N 4135 111340 (WTree.N 4126 401987 (WL 4125 401187) WTree.L) (WL 4139 108939))))) (WTree.N 4209 107312 (WTree.N 4179 105707 (WTree.N 4154 110538 (WTree.N 4149 109740 (WTree.N 4147 108940 (WL 4142 111338) WTree.L) (WTree.N 4153 108938 (WL 4150 110540) WTree.L)) (WTree.N 4171 106506 (WTree.N 4167 104906 (WL 4156 109739) WTree.L) (WTree.N 4174 104908 (WL 4173 104907) WTree.L))) (WTree.N 4195 108948 (WTree.N 4185 107306 (WTree.N 4182 105708 (WL 4181 105706) WTree.L) (WTree.N 4188 107308 (WL 4186 106508) WTree.L)) (WTree.N 4201 107313 (WTree.N 4198 107317 (WL 4197 107314) WTree.L) (WTree.N 4204 107316 (WL 4202 108946) WTree.L)))) (WTree.N 4250 101676 (WTree.N 4237 102474 (WTree.N 4216 108944 (WTree.N 4212 107315 (WL 4210 108947) WTree.L) (WTree.N 4235 102476 (WL 4231 103274) WTree.L)) (WTree.N 4245 100875 (WTree.N 4243 103276 (WL 4238 101675) WTree.L) (WTree.N 4249 100876 (WL 4246 101674) WTree.L))) (WTree.N 4266 102484 (WTree.N 4261 102480 (WTree.N 4259 102483 (WL 4252 100874) WTree.L) (WTree.N 4265 109744 (WL 4262 102482) WTree.L)) (WTree.N 4274 102485 (WTree.N 4273 109747 (WL 4268 102481) WTree.L) (WL 4276 109748)))))) (WTree.N 4450 205871 (WTree.N 4378 117642 (WTree.N 4322 205071 (WTree.N 4300 104916 (WTree.N 4294 103280 (WTree.N 4293 103281 (WL 4291 104912) WTree.L) (WTree.N 4298 104915 (WL 4297 104914) WTree.L)) (WTree.N 4308 103282 (WTree.N 4306 103283 (WL 4305 103284) WTree.L) (WTree.N 4321 209902 (WL 4312 103285) WTree.L))) (WTree.N 4365 118444 (WTree.N 4336 215375 (WTree.N 4328 217005 (WL 4324 203437) WTree.L) (WTree.N 4363 117644 (WL 4359 116844) WTree.L)) (WTree.N 4373 118442 (WTree.N 4371 116842 (WL 4366 119244) WTree.L) (WTree.N 4377 117643 (WL 4374 116843) WTree.L)))) (WTree.N 4419 105714 (WTree.N 4394 110544 (WTree.N 4389 110549 (WTree.N 4387 117651 (WL 4380 119242) WTree.L) (WTree.N 4393 117652 (WL 4390 110547) WTree.L)) (WTree.N 4402 117648 (WTree.N 4401 117650 (WL 4396 110546) WTree.L) (WTree.N 4408 110545 (WL 4404 110548) WTree.L))) (WTree.N 4433 105713 (WTree.N 4425 118452 (WTree.N 4422 105715 (WL 4421 105712) WTree.L) (WTree.N 4428 118451 (WL 4426 105717) WTree.L)) (WTree.N 4440 118450 (WTree.N 4436 118448 (WL 4434 105716) WTree.L) (WL 4449 209901))))) (WTree.N 4576 302466 (WTree.N 4500 100881 (WTree.N 4486 119252 (WTree.N 4464 212974 (WTree.N 4456 218605 (WL 4452 202639) WTree.L) (WTree.N 4485 100882 (WL 4483 100885) WTree.L)) (WTree.N 4492 100880 (WTree.N 4490 119251 (WL 4489 100883) WTree.L) (WTree.N 4498 119250 (WL 4497 100884) WTree.L))) (WTree.N 4528 213773 (WTree.N 4514 206671 (WTree.N 4513 209903 (WL 4504 119248) WTree.L) (WTree.N 4520 217006 (WL 4516 202637) WTree.L)) (WTree.N 4548 201838 (WTree.N 4546 207471 (WL 4545 209101) WTree.L) (WTree.N 4560 215373 (WL 4552 217007) WTree.L)))) (WTree.N 4645 111347 (WTree.N 4629 114412 (WTree.N 4621 113612 (WTree.N 4619 113610 (WL 4615 113611) WTree.L) (WTree.N 4627 115210 (WL 4622 112810) WTree.L)) (WTree.N 4634 112811 (WTree.N 4633 115212 (WL 4630 114410) WTree.L) (WTree.N 4643 111348 (WL 4636 112812) WTree.L))) (WTree.N 4658 112818 (WTree.N 4650 111345 (WTree.N 4649 111346 (WL 4646 112816) WTree.L) (WTree.N 4657 111349 (WL 4652 111344) WTree.L)) (WTree.N 4675 106513 (WTree.N 4664 112820 (WL 4660 112819) WTree.L) (WL 4677 113620))))))) (WTree.N 5220 407474 (WTree.N 4904 219405 (WTree.N 4770 206669 (WTree.N 4720 212975 (WTree.N 4692 106517 (WTree.N 4684 113619 (WTree.N 4682 113616 (WL 4681 106512) WTree.L) (WTree.N 4690 106516 (WL 4689 106514) WTree.L)) (WTree.N 4706 205069 (WTree.N 4705 211501 (WL 4696 106515) WTree.L) (WTree.N 4712 217806 (WL 4708 203439) WTree.L))) (WTree.N 4748 101682 (WTree.N 4742 101681 (WTree.N 4741 114420 (WL 4739 114418) WTree.L) (WTree.N 4746 101684 (WL 4745 101685) WTree.L)) (WTree.N 4756 101680 (WTree.N 4754 114416 (WL 4753 114419) WTree.L) (WTree.N 4769 210703 (WL 4760 101683) WTree.L)))) (WTree.N 4870 116852 (WTree.N 4804 201837 (WTree.N 4784 213775 (WTree.N 4776 217805 (WL 4772 201038) WTree.L) (WTree.N 4802 205070 (WL 4801 210701) WTree.L)) (WTree.N 4832 303266 (WTree.N 4816 214575 (WL 4808 217807) WTree.L) (WTree.N 4869 116851 (WL 4867 115216) WTree.L))) (WTree.N 4884 116850 (WTree.N 4876 115221 (WTree.N 4874 115218 (WL 4873 115219) WTree.L) (WTree.N 4882 115217 (WL 4881 116848) WTree.L)) (WTree.N 4898 205870 (WTree.N 4897 211503 (WL 4888 115220) WTree.L) (WL 4900 201039))))) (WTree.N 5148 405993 (WTree.N 5008 213774 (WTree.N 4944 214573 (WTree.N 4930 205869 (WTree.N 4929 209102 (WL 4912 212973) WTree.L) (WTree.N 4936 218607 (WL 4932 201839) WTree.L)) (WTree.N 4994 207469 (WTree.N 4993 209103 (WL 4960 306530) WTree.L) (WTree.N 5000 219407 (WL 4996 201037) WTree.L))) (WTree.N 5134 413961 (WTree.N 5127 401929 (WTree.N 5056 301666 (WL 5024 300866) WTree.L) (WTree.N 5133 402792 (WL 5131 413960) WTree.L)) (WTree.N 5142 405992 (WTree.N 5141 401928 (WL 5139 410057) WTree.L) (WTree.N 5146 410056 (WL 5145 418025) WTree.L)))) (WTree.N 5189 106330 (WTree.N 5164 111927 (WTree.N 5158 115961 (WTree.N 5157 102262 (WL 5155 101463) WTree.L) (WTree.N 5162 111126 (WL 5161 103066) WTree.L)) (WTree.N 5172 114360 (WTree.N 5170 119192 (WL 5169 401943) WTree.L) (WTree.N 5187 418743 (WL 5176 414839) WTree.L))) (WTree.N 5202 110360 (WTree.N 5194 115192 (WTree.N 5193 107126 (WL 5190 406007) WTree.L) (WTree.N 5201 107927 (WL 5196 117463) WTree.L)) (WTree.N 5217 400977 (WTree.N 5208 111961 (WL 5204 118262) WTree.L) (WL 5218 405043)))))) (WTree.N 5508 401042 (WTree.N 5379 413975 (WTree.N 5272 410071 (WTree.N 5257 111192 (WTree.N 5251 107961 (WTree.N 5232 415443 (WL 5224 413010) WTree.L) (WTree.N 5254 103927 (WL 5253 103126) WTree.L)) (WTree.N 5265 113463 (WTree.N 5260 402807 (WL 5258 106360) WTree.L) (WTree.N 5268 102330 (WL 5266 114262) WTree.L))) (WTree.N 5313 417106 (WTree.N 5284 402640 (WTree.N 5282 405845 (WL 5281 401776) WTree.L) (WTree.N 5296 417876 (WL 5288 406708) WTree.L)) (WTree.N 5320 408979 (WTree.N 5316 403441 (WL 5314 419379) WTree.L) (WTree.N 5344 301607 (WL 5328 411410) WTree.L)))) (WTree.N 5412 410709 (WTree.N 5393 406871 (WTree.N 5385 102360 (WTree.N 5382 109463 (WL 5381 107192) WTree.L) (WTree.N 5388 103961 (WL 5386 110262) WTree.L)) (WTree.N 5400 119927 (WTree.N 5396 119126 (WL 5394 111066) WTree.L) (WTree.N 5410 413904 (WL 5409 409844) WTree.L))) (WTree.N 5448 402677 (WTree.N 5441 410644 (WTree.N 5424 418676 (WL 5416 414608) WTree.L) (WTree.N 5444 405872 (WL 5442 401812) WTree.L)) (WTree.N 5505 413075 (WTree.N 5472 306534 (WL 5456 406576) WTree.L) (WL 5506 415506))))) (WTree.N 5704 417840 (WTree.N 5650 115126 (WTree.N 5637 118360 (WTree.N 5536 302470 (WTree.N 5520 407377 (WL 5512 403475) WTree.L) (WTree.N 5635 115927 (WL 5568 309735) WTree.L)) (WTree.N 5642 107066 (WTree.N 5641 106262 (WL 5638 410775) WTree.L) (WTree.N 5649 101593 (WL 5644 418039) WTree.L))) (WTree.N 5672 415409 (WTree.N 5665 403378 (WTree.N 5656 105463 (WL 5652 103192) WTree.L) (WTree.N 5668 411507 (WL 5666 409074) WTree.L)) (WTree.N 5698 402612 (WTree.N 5697 418704 (WL 5680 401107) WTree.L) (WL 5700 413780)))) (WTree.N 5892 417011 (WTree.N 5768 405908 (WTree.N 5761 406613 (WTree.N 5728 313639 (WL 5712 401909) WTree.L) (WTree.N 5764 414580 (WL 5762 410672) WTree.L)) (WTree.N 5824 314502 (WTree.N 5792 301606 (WL 5776 409808) WTree.L) (WTree.N 5890 411473 (WL 5889 407411) WTree.L))) (WTree.N 6151 403592 (WTree.N 5920 305671 (WTree.N 5904 404978 (WL 5896 419442) WTree.L) (WTree.N 6016 317703 (WL 5952 310438) WTree.L)) (WTree.N 6158 401160 (WTree.N 6157 413193 (WL 6155 409129) WTree.L) (WL 6163 411560)))))))
private def witC3 : WTree := WTree.N 8297 112851 (WTree.N 6721 418706 (WTree.N 6340 403440 (WTree.N 6232 111960 (WTree.N 6194 417271 (WTree.N 6181 102265 (WTree.N 6170 405225 (WTree.N 6169 405224 (WL 6166 401161) WTree.L) (WTree.N 6179 101464 (WL 6172 407656) WTree.L)) (WTree.N 6186 415639 (WTree.N 6185 110327 (WL 6182 115960) WTree.L) (WTree.N 6193 105494 (WL 6188 111926) WTree.L))) (WTree.N 6217 419543 (WTree.N 6211 103898 (WTree.N 6200 107898 (WL 6196 107095) WTree.L) (WTree.N 6214 101494 (WL 6213 106327) WTree.L)) (WTree.N 6225 107926 (WTree.N 6220 117464 (WL 6218 401175) WTree.L) (WTree.N 6228 111161 (WL 6226 103095) WTree.L)))) (WTree.N 6289 113464 (WTree.N 6275 107960 (WTree.N 6244 407477 (WTree.N 6242 405044 (WL 6241 419504) WTree.L) (WTree.N 6256 417072 (WL 6248 411380) WTree.L)) (WTree.N 6281 405239 (WTree.N 6278 103926 (WL 6277 403607) WTree.L) (WTree.N 6284 101530 (WL 6282 119095) WTree.L))) (WTree.N 6308 402642 (WTree.N 6296 117494 (WTree.N 6292 102327 (WL 6290 107161) WTree.L) (WTree.N 6306 418579 (WL 6305 401779) WTree.L)) (WTree.N 6337 415476 (WTree.N 6320 417874 (WL 6312 406705) WTree.L) (WL 6338 401008))))) (WTree.N 6496 312871 (WTree.N 6420 407671 (WTree.N 6406 109464 (WTree.N 6368 303270 (WTree.N 6352 411413 (WL 6344 408980) WTree.L) (WTree.N 6405 409143 (WL 6403 113494) WTree.L)) (WTree.N 6412 103960 (WTree.N 6410 103161 (WL 6409 115095) WTree.L) (WTree.N 6418 118327 (WL 6417 115898) WTree.L))) (WTree.N 6448 405777 (WTree.N 6434 413907 (WTree.N 6433 409842 (WL 6424 119926) WTree.L) (WTree.N 6440 414610 (WL 6436 410707) WTree.L)) (WTree.N 6468 405875 (WTree.N 6466 401810 (WL 6465 410641) WTree.L) (WTree.N 6480 406578 (WL 6472 402675) WTree.L)))) (WTree.N 6666 114327 (WTree.N 6560 308807 (WTree.N 6532 419412 (WTree.N 6530 415509 (WL 6529 413076) WTree.L) (WTree.N 6544 407376 (WL 6536 405104) WTree.L)) (WTree.N 6661 111095 (WTree.N 6659 115926 (WL 6592 300838) WTree.L) (WTree.N 6665 106265 (WL 6662 111898) WTree.L))) (WTree.N 6689 403381 (WTree.N 6674 411575 (WTree.N 6673 119960 (WL 6668 109494) WTree.L) (WTree.N 6680 105464 (WL 6676 413207) WTree.L)) (WTree.N 6696 415408 (WTree.N 6692 412976 (WL 6690 407444) WTree.L) (WL 6704 401108)))))) (WTree.N 7328 401765 (WTree.N 7177 106249 (WTree.N 6848 300839 (WTree.N 6785 406611 (WTree.N 6728 417843 (WTree.N 6724 413778 (WL 6722 402609) WTree.L) (WTree.N 6752 304902 (WL 6736 414643) WTree.L)) (WTree.N 6792 405906 (WTree.N 6788 401841 (WL 6786 410674) WTree.L) (WTree.N 6816 304903 (WL 6800 409811) WTree.L))) (WTree.N 6944 307334 (WTree.N 6916 417012 (WTree.N 6914 411472 (WL 6913 409040) WTree.L) (WTree.N 6928 403508 (WL 6920 401077) WTree.L)) (WTree.N 7171 101448 (WTree.N 7040 308806 (WL 6976 316935) WTree.L) (WTree.N 7174 103912 (WL 7173 102249) WTree.L)))) (WTree.N 7233 419498 (WTree.N 7192 105448 (WTree.N 7185 107912 (WTree.N 7180 111912 (WL 7178 110249) WTree.L) (WTree.N 7188 118249 (WL 7186 114249) WTree.L)) (WTree.N 7204 411500 (WTree.N 7202 405036 (WL 7201 400970) WTree.L) (WTree.N 7216 417867 (WL 7208 415402) WTree.L))) (WTree.N 7297 413068 (WTree.N 7240 408972 (WTree.N 7236 405066 (WL 7234 401803) WTree.L) (WTree.N 7264 400964 (WL 7248 415436) WTree.L)) (WTree.N 7304 405899 (WTree.N 7300 403434 (WL 7298 419372) WTree.L) (WL 7312 409002))))) (WTree.N 8231 115242 (WTree.N 7684 413771 (WTree.N 7440 407370 (WTree.N 7426 413098 (WTree.N 7425 409835 (WL 7360 403428) WTree.L) (WTree.N 7432 403468 (WL 7428 417004) WTree.L)) (WTree.N 7552 407364 (WTree.N 7488 405861 (WL 7456 413893) WTree.L) (WTree.N 7682 411466 (WL 7681 407404) WTree.L))) (WTree.N 7936 411460 (WTree.N 7712 415396 (WTree.N 7696 401100 (WL 7688 417034) WTree.L) (WTree.N 7808 409797 (WL 7744 417829) WTree.L)) (WTree.N 8219 401219 (WTree.N 8215 405923 (WL 8207 403619) WTree.L) (WTree.N 8222 402819 (WL 8221 402019) WTree.L)))) (WTree.N 8269 110412 (WTree.N 8246 113642 (WTree.N 8238 113643 (WTree.N 8237 114442 (WL 8235 114444) WTree.L) (WTree.N 8245 112843 (WL 8243 115244) WTree.L)) (WTree.N 8252 112842 (WTree.N 8250 113644 (WL 8249 112844) WTree.L) (WTree.N 8267 109612 (WL 8263 108812) WTree.L))) (WTree.N 8282 109610 (WTree.N 8277 110410 (WTree.N 8275 108810 (WL 8270 111212) WTree.L) (WTree.N 8281 109611 (WL 8278 108811) WTree.L)) (WTree.N 8293 112850 (WTree.N 8291 111221 (WL 8284 111210) WTree.L) (WL 8294 111220))))))) (WTree.N 8644 205103 (WTree.N 8469 101708 (WTree.N 8370 106544 (WTree.N 8341 106540 (WTree.N 8312 111216 (WTree.N 8305 112852 (WTree.N 8300 112848 (WL 8298 111219) WTree.L) (WTree.N 8308 111217 (WL 8306 111218) WTree.L)) (WTree.N 8333 105740 (WTree.N 8331 105738 (WL 8327 105739) WTree.L) (WTree.N 8339 107338 (WL 8334 104938) WTree.L))) (WTree.N 8357 106548 (WTree.N 8346 104939 (WTree.N 8345 107340 (WL 8342 106538) WTree.L) (WTree.N 8355 106546 (WL 8348 104940) WTree.L)) (WTree.N 8362 113652 (WTree.N 8361 106549 (WL 8358 106545) WTree.L) (WTree.N 8369 106547 (WL 8364 113650) WTree.L)))) (WTree.N 8408 107348 (WTree.N 8393 107347 (WTree.N 8387 107344 (WTree.N 8376 113651 (WL 8372 113648) WTree.L) (WTree.N 8390 108820 (WL 8389 108819) WTree.L)) (WTree.N 8401 108816 (WTree.N 8396 107349 (WL 8394 107346) WTree.L) (WTree.N 8404 108818 (WL 8402 107345) WTree.L))) (WTree.N 8455 103308 (WTree.N 8420 205101 (WTree.N 8418 211373 (WL 8417 213007) WTree.L) (WTree.N 8432 217838 (WL 8424 203471) WTree.L)) (WTree.N 8462 103306 (WTree.N 8461 101706 (WL 8459 100907) WTree.L) (WL 8467 100908))))) (WTree.N 8536 102513 (WTree.N 8498 101717 (WTree.N 8485 114448 (WTree.N 8474 102506 (WTree.N 8473 100906 (WL 8470 102508) WTree.L) (WTree.N 8483 114451 (WL 8476 101707) WTree.L)) (WTree.N 8490 114452 (WTree.N 8489 101712 (WL 8486 114450) WTree.L) (WTree.N 8497 101715 (WL 8492 101713) WTree.L))) (WTree.N 8521 109620 (WTree.N 8515 109619 (WTree.N 8504 101714 (WL 8500 101716) WTree.L) (WTree.N 8518 102515 (WL 8517 102517) WTree.L)) (WTree.N 8529 109618 (WTree.N 8524 102514 (WL 8522 102512) WTree.L) (WTree.N 8532 102516 (WL 8530 109616) WTree.L)))) (WTree.N 8593 103317 (WTree.N 8579 103316 (WTree.N 8548 206701 (WTree.N 8546 210575 (WL 8545 213807) WTree.L) (WTree.N 8560 217837 (WL 8552 201070) WTree.L)) (WTree.N 8585 103314 (WTree.N 8582 104944 (WL 8581 103315) WTree.L) (WTree.N 8588 103312 (WL 8586 103313) WTree.L))) (WTree.N 8612 205102 (WTree.N 8600 104948 (WTree.N 8596 104947 (WL 8594 104946) WTree.L) (WTree.N 8610 210573 (WL 8609 214607) WTree.L)) (WTree.N 8641 215407 (WTree.N 8624 217839 (WL 8616 201869) WTree.L) (WL 8642 209774)))))) (WTree.N 8852 105749 (WTree.N 8771 117682 (WTree.N 8730 118476 (WTree.N 8717 116875 (WTree.N 8672 303298 (WTree.N 8656 217037 (WL 8648 203469) WTree.L) (WTree.N 8715 118474 (WL 8711 116874) WTree.L)) (WTree.N 8725 117674 (WTree.N 8723 117675 (WL 8718 116876) WTree.L) (WTree.N 8729 119274 (WL 8726 117676) WTree.L))) (WTree.N 8746 116883 (WTree.N 8741 115249 (WTree.N 8739 116880 (WL 8732 119276) WTree.L) (WTree.N 8745 116882 (WL 8742 115248) WTree.L)) (WTree.N 8754 115251 (WTree.N 8753 115252 (WL 8748 116884) WTree.L) (WTree.N 8760 115253 (WL 8756 115250) WTree.L)))) (WTree.N 8804 205902 (WTree.N 8785 110417 (WTree.N 8777 110420 (WTree.N 8774 117683 (WL 8773 117680) WTree.L) (WTree.N 8780 110419 (WL 8778 110421) WTree.L)) (WTree.N 8792 110418 (WTree.N 8788 110416 (WL 8786 117684) WTree.L) (WTree.N 8802 211375 (WL 8801 213005) WTree.L))) (WTree.N 8841 118480 (WTree.N 8835 105745 (WTree.N 8816 219437 (WL 8808 201071) WTree.L) (WTree.N 8838 105746 (WL 8837 105748) WTree.L)) (WTree.N 8849 118482 (WTree.N 8844 105747 (WL 8842 105744) WTree.L) (WL 8850 118484))))) (WTree.N 8993 213806 (WTree.N 8928 306402 (WTree.N 8880 218639 (WTree.N 8866 208974 (WTree.N 8865 214605 (WL 8856 118483) WTree.L) (WTree.N 8872 201871 (WL 8868 205901) WTree.L)) (WTree.N 8900 205903 (WTree.N 8898 209773 (WL 8897 213006) WTree.L) (WTree.N 8912 218637 (WL 8904 202671) WTree.L))) (WTree.N 8972 119284 (WTree.N 8966 100917 (WTree.N 8965 119282 (WL 8963 100916) WTree.L) (WTree.N 8970 100914 (WL 8969 100913) WTree.L)) (WTree.N 8980 119283 (WTree.N 8978 100915 (WL 8977 119280) WTree.L) (WL 8984 100912)))) (WTree.N 9090 208973 (WTree.N 9026 209775 (WTree.N 9000 201069 (WTree.N 8996 207501 (WL 8994 208975) WTree.L) (WTree.N 9025 213805 (WL 9008 219439) WTree.L)) (WTree.N 9040 217038 (WTree.N 9032 202669 (WL 9028 206703) WTree.L) (WTree.N 9089 215405 (WL 9056 300898) WTree.L))) (WTree.N 9223 405929 (WTree.N 9104 217039 (WTree.N 9096 201870 (WL 9092 207503) WTree.L) (WTree.N 9152 302498 (WL 9120 301698) WTree.L)) (WTree.N 9230 417961 (WTree.N 9229 402024 (WL 9227 402728) WTree.L) (WL 9235 414057)))))))
private def witC4 : WTree := WTree.N 10564 405877 (WTree.N 9793 405808 (WTree.N 9412 405074 (WTree.N 9304 414071 (WTree.N 9266 106296 (WTree.N 9253 102266 (WTree.N 9242 414056 (WTree.N 9241 402025 (WL 9238 409992) WTree.L) (WTree.N 9251 402743 (WL 9244 409993) WTree.L)) (WTree.N 9258 111128 (WTree.N 9257 103062 (WL 9254 410007) WTree.L) (WTree.N 9265 103863 (WL 9260 113559) WTree.L))) (WTree.N 9289 107128 (WTree.N 9283 103897 (WTree.N 9272 107897 (WL 9268 114358) WTree.L) (WTree.N 9286 119863 (WL 9285 119062) WTree.L)) (WTree.N 9297 109559 (WTree.N 9292 406807 (WL 9290 102296) WTree.L) (WTree.N 9300 111162 (WL 9298 110358) WTree.L)))) (WTree.N 9361 410871 (WTree.N 9347 417975 (WTree.N 9316 407473 (WTree.N 9314 403411 (WL 9313 400978) WTree.L) (WTree.N 9328 415442 (WL 9320 413011) WTree.L)) (WTree.N 9353 118296 (WTree.N 9350 105559 (WL 9349 103128) WTree.L) (WTree.N 9356 101529 (WL 9354 106358) WTree.L))) (WTree.N 9380 409904 (WTree.N 9368 115863 (WTree.N 9364 115062 (WL 9362 107162) WTree.L) (WTree.N 9378 405844 (WL 9377 414676) WTree.L)) (WTree.N 9409 417107 (WTree.N 9392 410608 (WL 9384 406709) WTree.L) (WL 9410 419378))))) (WTree.N 9568 302406 (WTree.N 9492 119128 (WTree.N 9478 414775 (WTree.N 9440 317639 (WTree.N 9424 411409 (WL 9416 407507) WTree.L) (WTree.N 9477 114296 (WL 9475 111863) WTree.L)) (WTree.N 9484 402039 (WTree.N 9482 103162 (WL 9481 102358) WTree.L) (WTree.N 9490 111062 (WL 9489 115897) WTree.L))) (WTree.N 9520 405781 (WTree.N 9506 406644 (WTree.N 9505 402576 (WL 9496 101559) WTree.L) (WTree.N 9512 401872 (WL 9508 417812) WTree.L)) (WTree.N 9540 418612 (WTree.N 9538 414704 (WL 9537 410645) WTree.L) (WTree.N 9552 413840 (WL 9544 409780) WTree.L)))) (WTree.N 9738 107062 (WTree.N 9632 301702 (WTree.N 9604 401043 (WTree.N 9602 415505 (WL 9601 411443) WTree.L) (WTree.N 9616 409010 (WL 9608 403474) WTree.L)) (WTree.N 9733 118358 (WTree.N 9731 117559 (WL 9664 305607) WTree.L) (WTree.N 9737 106266 (WL 9734 111897) WTree.L))) (WTree.N 9761 403377 (WTree.N 9746 115128 (WTree.N 9745 405943 (WL 9740 107863) WTree.L) (WTree.N 9752 418839 (WL 9748 110296) WTree.L)) (WTree.N 9768 417042 (WTree.N 9764 411506 (WL 9762 409075) WTree.L) (WL 9776 419475)))))) (WTree.N 10321 414871 (WTree.N 10254 401961 (WTree.N 9920 310534 (WTree.N 9857 413876 (WTree.N 9800 410580 (WTree.N 9796 406672 (WL 9794 402613) WTree.L) (WTree.N 9824 309671 (WL 9808 401908) WTree.L)) (WTree.N 9864 418640 (WTree.N 9860 401845 (WL 9858 417776) WTree.L) (WTree.N 9888 314438 (WL 9872 402708) WTree.L))) (WTree.N 10016 301703 (WTree.N 9988 415379 (WTree.N 9986 413106 (WL 9985 407410) WTree.L) (WTree.N 10000 404979 (WL 9992 401073) WTree.L)) (WTree.N 10247 409929 (WTree.N 10112 313735 (WL 10048 306470) WTree.L) (WTree.N 10253 406024 (WL 10251 401960) WTree.L)))) (WTree.N 10284 410807 (WTree.N 10268 413993 (WTree.N 10262 413992 (WTree.N 10261 409928 (WL 10259 418057) WTree.L) (WTree.N 10266 402824 (WL 10265 406025) WTree.L)) (WTree.N 10278 115959 (WTree.N 10277 115158 (WL 10275 101465) WTree.L) (WTree.N 10282 118392 (WL 10281 103064) WTree.L))) (WTree.N 10309 119064 (WTree.N 10292 107098 (WTree.N 10290 106294 (WL 10289 105495) WTree.L) (WTree.N 10307 401975 (WL 10296 418071) WTree.L)) (WTree.N 10314 102294 (WTree.N 10313 114392 (WL 10310 101495) WTree.L) (WL 10316 115993))))) (WTree.N 10433 415475 (WTree.N 10377 118294 (WTree.N 10340 409106 (WTree.N 10328 111959 (WTree.N 10324 111158 (WL 10322 103098) WTree.L) (WTree.N 10338 403410 (WL 10337 400979) WTree.L)) (WTree.N 10371 107959 (WTree.N 10352 415441 (WL 10344 411379) WTree.L) (WTree.N 10374 418775 (WL 10373 110392) WTree.L))) (WTree.N 10392 117495 (WTree.N 10385 111993 (WTree.N 10380 406039 (WL 10378 106362) WTree.L) (WTree.N 10388 115064 (WL 10386 107158) WTree.L)) (WTree.N 10404 402644 (WTree.N 10402 418576 (WL 10401 401781) WTree.L) (WTree.N 10416 417872 (WL 10408 413812) WTree.L)))) (WTree.N 10513 409943 (WTree.N 10499 113495 (WTree.N 10440 407506 (WTree.N 10436 405075 (WL 10434 401009) WTree.L) (WTree.N 10464 313671 (WL 10448 413042) WTree.L)) (WTree.N 10505 102362 (WTree.N 10502 107993 (WL 10501 114294) WTree.L) (WTree.N 10508 103959 (WL 10506 103158) WTree.L))) (WTree.N 10532 410704 (WTree.N 10520 402839 (WTree.N 10516 106392 (WL 10514 111064) WTree.L) (WTree.N 10530 406645 (WL 10529 409840) WTree.L)) (WTree.N 10561 417908 (WTree.N 10544 405780 (WL 10536 414612) WTree.L) (WL 10562 401808))))))) (WTree.N 12301 401193 (WTree.N 11267 101449 (WTree.N 10792 417043 (WTree.N 10757 111098 (WTree.N 10628 419411 (WTree.N 10592 301638 (WTree.N 10576 406580 (WL 10568 402672) WTree.L) (WTree.N 10626 416978 (WL 10625 411442) WTree.L)) (WTree.N 10656 314534 (WTree.N 10640 409011 (WL 10632 403473) WTree.L) (WTree.N 10755 406743 (WL 10688 301639) WTree.L))) (WTree.N 10770 102392 (WTree.N 10762 107064 (WTree.N 10761 119158 (WL 10758 414007) WTree.L) (WTree.N 10769 119959 (WL 10764 109495) WTree.L)) (WTree.N 10785 405010 (WTree.N 10776 103993 (WL 10772 110294) WTree.L) (WTree.N 10788 411505 (WL 10786 407443) WTree.L)))) (WTree.N 10896 402709 (WTree.N 10832 414640 (WTree.N 10818 409876 (WTree.N 10817 418708 (WL 10800 419474) WTree.L) (WTree.N 10824 410581 (WL 10820 413776) WTree.L)) (WTree.N 10882 410676 (WTree.N 10881 406608 (WL 10848 305703) WTree.L) (WTree.N 10888 405904 (WL 10884 401844) WTree.L))) (WTree.N 11016 401074 (WTree.N 11009 407409 (WTree.N 10944 306406 (WL 10912 310470) WTree.L) (WTree.N 11012 415378 (WL 11010 413107) WTree.L)) (WTree.N 11072 302502 (WTree.N 11040 317735 (WL 11024 403507) WTree.L) (WL 11136 309607))))) (WTree.N 11400 405898 (WTree.N 11300 409099 (WTree.N 11281 113449 (WTree.N 11273 103048 (WTree.N 11270 109449 (WL 11269 114280) WTree.L) (WTree.N 11276 117449 (WL 11274 102280) WTree.L)) (WTree.N 11288 105449 (WTree.N 11284 110280 (WL 11282 106280) WTree.L) (WTree.N 11298 405836 (WL 11297 402570) WTree.L))) (WTree.N 11336 409772 (WTree.N 11329 418700 (WTree.N 11312 417866 (WL 11304 414604) WTree.L) (WTree.N 11332 406666 (WL 11330 401802) WTree.L)) (WTree.N 11393 413868 (WTree.N 11360 400965 (WL 11344 413035) WTree.L) (WTree.N 11396 402636 (WL 11394 416971) WTree.L)))) (WTree.N 11777 405003 (WTree.N 11524 417804 (WTree.N 11456 405061 (WTree.N 11424 410596 (WL 11408 410602) WTree.L) (WTree.N 11522 414698 (WL 11521 409834) WTree.L)) (WTree.N 11552 402564 (WTree.N 11536 406572 (WL 11528 401067) WTree.L) (WTree.N 11648 408997 (WL 11584 401796) WTree.L))) (WTree.N 11840 406660 (WTree.N 11784 418634 (WTree.N 11780 413770 (WL 11778 410668) WTree.L) (WTree.N 11808 417029 (WL 11792 401900) WTree.L)) (WTree.N 12295 411592 (WTree.N 12032 413093 (WL 11904 405892) WTree.L) (WL 12299 417129)))))) (WTree.N 12464 417875 (WTree.N 12369 107930 (WTree.N 12330 111127 (WTree.N 12314 413225 (WTree.N 12309 405257 (WTree.N 12307 405256 (WL 12302 403624) WTree.L) (WTree.N 12313 407528 (WL 12310 409161) WTree.L)) (WTree.N 12325 411607 (WTree.N 12323 119992 (WL 12316 401192) WTree.L) (WTree.N 12329 413239 (WL 12326 115958) WTree.L))) (WTree.N 12355 105526 (WTree.N 12338 106297 (WTree.N 12337 105496 (WL 12332 111930) WTree.L) (WTree.N 12344 109526 (WL 12340 114359) WTree.L)) (WTree.N 12361 107127 (WTree.N 12358 101496 (WL 12357 417143) WTree.L) (WTree.N 12364 115992 (WL 12362 102297) WTree.L)))) (WTree.N 12425 111193 (WTree.N 12388 407476 (WTree.N 12376 111958 (WTree.N 12372 415671 (WL 12370 110359) WTree.L) (WTree.N 12386 403413 (WL 12385 400980) WTree.L)) (WTree.N 12419 107958 (WTree.N 12400 415440 (WL 12392 413008) WTree.L) (WTree.N 12422 103930 (WL 12421 103127) WTree.L))) (WTree.N 12440 117496 (WTree.N 12433 111992 (WTree.N 12428 101526 (WL 12426 106359) WTree.L) (WTree.N 12436 401207 (WL 12434 419575) WTree.L)) (WTree.N 12452 402641 (WTree.N 12450 418578 (WL 12449 414675) WTree.L) (WL 12456 413810))))) (WTree.N 12610 401811 (WTree.N 12556 103958 (WTree.N 12512 304934 (WTree.N 12484 405076 (WTree.N 12482 419376 (WL 12481 417104) WTree.L) (WTree.N 12496 411412 (WL 12488 407509) WTree.L)) (WTree.N 12550 107992 (WTree.N 12549 107193 (WL 12547 113496) WTree.L) (WTree.N 12554 403639 (WL 12553 102359) WTree.L))) (WTree.N 12578 406643 (WTree.N 12564 119127 (WTree.N 12562 405271 (WL 12561 117526) WTree.L) (WTree.N 12577 409843 (WL 12568 101562) WTree.L)) (WTree.N 12592 405778 (WTree.N 12584 401873 (WL 12580 410706) WTree.L) (WL 12609 417906)))) (WTree.N 12803 115930 (WTree.N 12674 415508 (WTree.N 12624 406577 (WTree.N 12616 402674 (WL 12612 418611) WTree.L) (WTree.N 12673 411445 (WL 12640 304935) WTree.L)) (WTree.N 12688 409012 (WTree.N 12680 403472 (WL 12676 401040) WTree.L) (WTree.N 12736 303302 (WL 12704 300871) WTree.L))) (WTree.N 12817 119958 (WTree.N 12809 407543 (WTree.N 12806 113526 (WL 12805 118359) WTree.L) (WTree.N 12812 109496 (WL 12810 409175) WTree.L)) (WTree.N 12824 103992 (WTree.N 12820 103193 (WL 12818 115127) WTree.L) (WL 12833 403380)))))))
private def witC5 : WTree := WTree.N 16596 111251 (WTree.N 14472 405098 (WTree.N 13442 417770 (WTree.N 13184 300870 (WTree.N 12932 401842 (WTree.N 12868 413779 (WTree.N 12848 401109 (WTree.N 12840 417044 (WL 12836 411504) WTree.L) (WTree.N 12866 409874 (WL 12865 405809) WTree.L)) (WTree.N 12896 307206 (WTree.N 12880 414642 (WL 12872 410579) WTree.L) (WTree.N 12930 410673 (WL 12929 406610) WTree.L))) (WTree.N 13058 413108 (WTree.N 12960 316807 (WTree.N 12944 402707 (WL 12936 405907) WTree.L) (WTree.N 13057 407408 (WL 12992 312903) WTree.L)) (WTree.N 13072 404976 (WTree.N 13064 419444 (WL 13060 415381) WTree.L) (WTree.N 13120 308839 (WL 13088 308838) WTree.L)))) (WTree.N 13346 406636 (WTree.N 13324 101513 (WTree.N 13318 113513 (WTree.N 13317 103112 (WL 13315 105513) WTree.L) (WTree.N 13322 106344 (WL 13321 102344) WTree.L)) (WTree.N 13332 114344 (WTree.N 13330 110344 (WL 13329 117513) WTree.L) (WTree.N 13345 400971 (WL 13336 109513) WTree.L))) (WTree.N 13380 405067 (WTree.N 13360 417868 (WTree.N 13352 414602 (WL 13348 409898) WTree.L) (WTree.N 13378 401804 (WL 13377 418698) WTree.L)) (WTree.N 13408 412997 (WTree.N 13392 413834 (WL 13384 410572) WTree.L) (WL 13441 414668))))) (WTree.N 14341 114281 (WTree.N 13632 406564 (WTree.N 13569 409836 (WTree.N 13456 409003 (WTree.N 13448 405900 (WL 13444 402634) WTree.L) (WTree.N 13504 417093 (WL 13472 402628) WTree.L)) (WTree.N 13576 401866 (WTree.N 13572 418604 (WL 13570 413099) WTree.L) (WTree.N 13600 401860 (WL 13584 406570) WTree.L))) (WTree.N 13840 402700 (WTree.N 13826 410666 (WTree.N 13825 405802 (WL 13696 401029) WTree.L) (WTree.N 13832 417035 (WL 13828 413772) WTree.L)) (WTree.N 13952 410660 (WTree.N 13888 405796 (WL 13856 409061) WTree.L) (WTree.N 14339 107944 (WL 14080 404965) WTree.L)))) (WTree.N 14376 413803 (WTree.N 14354 106281 (WTree.N 14346 102281 (WTree.N 14345 118281 (WL 14342 101480) WTree.L) (WTree.N 14353 105480 (WL 14348 103944) WTree.L)) (WTree.N 14369 400972 (WTree.N 14360 111944 (WL 14356 110281) WTree.L) (WTree.N 14372 411498 (WL 14370 407436) WTree.L))) (WTree.N 14416 415434 (WTree.N 14402 401002 (WTree.N 14401 417899 (WL 14384 417066) WTree.L) (WTree.N 14408 411372 (WL 14404 405068) WTree.L)) (WTree.N 14466 419370 (WTree.N 14465 415468 (WL 14432 415428) WTree.L) (WL 14468 401835)))))) (WTree.N 16459 112875 (WTree.N 15368 103939 (WTree.N 14849 407402 (WTree.N 14596 419404 (WTree.N 14528 400996 (WTree.N 14496 417861 (WL 14480 409004) WTree.L) (WTree.N 14594 413100 (WL 14593 409034) WTree.L)) (WTree.N 14624 409829 (WTree.N 14608 405771 (WL 14600 403466) WTree.L) (WTree.N 14720 403460 (WL 14656 401797) WTree.L))) (WTree.N 14912 413765 (WTree.N 14856 417036 (WTree.N 14852 412970 (WL 14850 409867) WTree.L) (WTree.N 14880 411492 (WL 14864 403500) WTree.L)) (WTree.N 15361 101443 (WTree.N 15104 407396 (WL 14976 405893) WTree.L) (WTree.N 15364 103107 (WL 15362 102275) WTree.L)))) (WTree.N 16423 117707 (WTree.N 15872 407393 (WTree.N 15424 401793 (WTree.N 15392 400961 (WL 15376 106275) WTree.L) (WTree.N 15616 403457 (WL 15488 402625) WTree.L)) (WTree.N 16411 402051 (WTree.N 16407 401251 (WL 16399 405955) WTree.L) (WTree.N 16414 403651 (WL 16413 402851) WTree.L))) (WTree.N 16438 118506 (WTree.N 16430 116906 (WTree.N 16429 117708 (WL 16427 117706) WTree.L) (WTree.N 16437 118508 (WL 16435 119306) WTree.L)) (WTree.N 16444 116908 (WTree.N 16442 116907 (WL 16441 119308) WTree.L) (WL 16455 115276))))) (WTree.N 16533 109642 (WTree.N 16489 115282 (WTree.N 16473 112874 (WTree.N 16467 112876 (WTree.N 16462 115274 (WL 16461 113674) WTree.L) (WTree.N 16470 114476 (WL 16469 113676) WTree.L)) (WTree.N 16483 115284 (WTree.N 16476 113675 (WL 16474 114474) WTree.L) (WTree.N 16486 116912 (WL 16485 115283) WTree.L))) (WTree.N 16504 116916 (WTree.N 16497 115285 (WTree.N 16492 115280 (WL 16490 115281) WTree.L) (WTree.N 16500 116915 (WL 16498 116914) WTree.L)) (WTree.N 16525 108843 (WTree.N 16523 110442 (WL 16519 108842) WTree.L) (WTree.N 16531 109643 (WL 16526 108844) WTree.L)))) (WTree.N 16562 110452 (WTree.N 16549 117716 (WTree.N 16538 110444 (WTree.N 16537 111242 (WL 16534 109644) WTree.L) (WTree.N 16547 110449 (WL 16540 111244) WTree.L)) (WTree.N 16554 117712 (WTree.N 16553 110448 (WL 16550 117714) WTree.L) (WTree.N 16561 110450 (WL 16556 117715) WTree.L))) (WTree.N 16585 111249 (WTree.N 16579 112884 (WTree.N 16568 110451 (WL 16564 110453) WTree.L) (WTree.N 16582 111253 (WL 16581 111250) WTree.L)) (WTree.N 16593 111248 (WTree.N 16588 111252 (WL 16586 112882) WTree.L) (WL 16594 112883))))))) (WTree.N 16994 213838 (WTree.N 16780 108852 (WTree.N 16690 118512 (WTree.N 16661 104811 (WTree.N 16624 201103 (WTree.N 16610 213037 (WTree.N 16609 219469 (WL 16600 112880) WTree.L) (WTree.N 16616 205774 (WL 16612 211407) WTree.L)) (WTree.N 16653 106410 (WTree.N 16651 106412 (WL 16647 107210) WTree.L) (WTree.N 16659 107212 (WL 16654 105611) WTree.L))) (WTree.N 16677 118516 (WTree.N 16666 105612 (WTree.N 16665 104812 (WL 16662 105610) WTree.L) (WTree.N 16675 118514 (WL 16668 104810) WTree.L)) (WTree.N 16682 105620 (WTree.N 16681 105621 (WL 16678 105617) WTree.L) (WTree.N 16689 118515 (WL 16684 105618) WTree.L)))) (WTree.N 16728 113682 (WTree.N 16713 113680 (WTree.N 16707 106419 (WTree.N 16696 105619 (WL 16692 105616) WTree.L) (WTree.N 16710 106418 (WL 16709 106416) WTree.L)) (WTree.N 16721 113683 (WTree.N 16716 106417 (WL 16714 106420) WTree.L) (WTree.N 16724 113684 (WL 16722 106421) WTree.L))) (WTree.N 16771 108848 (WTree.N 16740 209006 (WTree.N 16738 214637 (WL 16737 218671) WTree.L) (WTree.N 16752 201903 (WL 16744 205773) WTree.L)) (WTree.N 16777 108850 (WTree.N 16774 107216 (WL 16773 107217) WTree.L) (WL 16778 108851))))) (WTree.N 16922 101738 (WTree.N 16836 211405 (WTree.N 16802 213038 (WTree.N 16788 107218 (WTree.N 16786 107219 (WL 16785 107220) WTree.L) (WTree.N 16801 218669 (WL 16792 107221) WTree.L)) (WTree.N 16816 202703 (WTree.N 16808 205775 (WL 16804 209805) WTree.L) (WTree.N 16834 213039 (WL 16833 217870) WTree.L))) (WTree.N 16909 102540 (WTree.N 16864 306434 (WTree.N 16848 203503 (WL 16840 204973) WTree.L) (WTree.N 16907 101740 (WL 16903 100940) WTree.L)) (WTree.N 16917 102538 (WTree.N 16915 100938 (WL 16910 103340) WTree.L) (WTree.N 16921 101739 (WL 16918 100939) WTree.L)))) (WTree.N 16963 101747 (WTree.N 16938 119314 (WTree.N 16933 100947 (WTree.N 16931 119312 (WL 16924 103338) WTree.L) (WTree.N 16937 119315 (WL 16934 100948) WTree.L)) (WTree.N 16946 100945 (WTree.N 16945 100944 (WL 16940 100949) WTree.L) (WTree.N 16952 119316 (WL 16948 100946) WTree.L))) (WTree.N 16977 101746 (WTree.N 16969 101748 (WTree.N 16966 114483 (WL 16965 101749) WTree.L) (WTree.N 16972 114482 (WL 16970 114480) WTree.L)) (WTree.N 16984 101745 (WTree.N 16980 114484 (WL 16978 101744) WTree.L) (WL 16993 219471)))))) (WTree.N 17282 215439 (WTree.N 17120 300930 (WTree.N 17044 102544 (WTree.N 17030 109651 (WTree.N 17008 201101 (WTree.N 17000 207373 (WL 16996 209007) WTree.L) (WTree.N 17029 109648 (WL 17027 109650) WTree.L)) (WTree.N 17036 102547 (WTree.N 17034 102549 (WL 17033 102548) WTree.L) (WTree.N 17042 109652 (WL 17041 102545) WTree.L))) (WTree.N 17072 202701 (WTree.N 17058 213837 (WTree.N 17057 217070 (WL 17048 102546) WTree.L) (WTree.N 17064 206575 (WL 17060 209807) WTree.L)) (WTree.N 17092 210607 (WTree.N 17090 213839 (WL 17089 217869) WTree.L) (WTree.N 17104 201102 (WL 17096 206573) WTree.L)))) (WTree.N 17186 215437 (WTree.N 17164 104816 (WTree.N 17158 103348 (WTree.N 17157 104818 (WL 17155 103349) WTree.L) (WTree.N 17162 103347 (WL 17161 104819) WTree.L)) (WTree.N 17172 103345 (WTree.N 17170 103346 (WL 17169 104820) WTree.L) (WTree.N 17185 217071 (WL 17176 103344) WTree.L))) (WTree.N 17220 210605 (WTree.N 17200 201902 (WTree.N 17192 207375 (WL 17188 209005) WTree.L) (WTree.N 17218 214639 (WL 17217 217871) WTree.L)) (WTree.N 17248 301730 (WTree.N 17232 201901 (WL 17224 204974) WTree.L) (WL 17281 217069))))) (WTree.N 17458 119191 (WTree.N 17430 405161 (WTree.N 17415 407592 (WTree.N 17296 203501 (WTree.N 17288 204975 (WL 17284 209806) WTree.L) (WTree.N 17344 303330 (WL 17312 302530) WTree.L)) (WTree.N 17422 405160 (WTree.N 17421 417193 (WL 17419 413129) WTree.L) (WTree.N 17429 401257 (WL 17427 401256) WTree.L))) (WTree.N 17446 117590 (WTree.N 17436 411656 (WTree.N 17434 409225 (WL 17433 403528) WTree.L) (WTree.N 17445 102263 (WL 17443 101466) WTree.L)) (WTree.N 17452 113560 (WTree.N 17450 405175 (WL 17449 403543) WTree.L) (WL 17457 103862)))) (WTree.N 17496 113590 (WTree.N 17481 409239 (WTree.N 17475 103896 (WTree.N 17464 107896 (WL 17460 107097) WTree.L) (WTree.N 17478 119862 (WL 17477 407607) WTree.L)) (WTree.N 17489 109560 (WTree.N 17484 115994 (WL 17482 115191) WTree.L) (WTree.N 17492 118263 (WL 17490 103097) WTree.L))) (WTree.N 17539 109590 (WTree.N 17508 407472 (WTree.N 17506 405040 (WL 17505 419508) WTree.L) (WTree.N 17520 415445 (WL 17512 413012) WTree.L)) (WTree.N 17545 111191 (WTree.N 17542 105560 (WL 17541 413143) WTree.L) (WL 17546 106361)))))))
private def witC6 : WTree := WTree.N 19080 418644 (WTree.N 18474 118390 (WTree.N 17929 106263 (WTree.N 17684 417207 (WTree.N 17604 403444 (WTree.N 17570 405842 (WTree.N 17556 411671 (WTree.N 17554 114263 (WL 17553 111994) WTree.L) (WTree.N 17569 401777 (WL 17560 115862) WTree.L)) (WTree.N 17584 410610 (WTree.N 17576 406707 (WL 17572 409907) WTree.L) (WTree.N 17602 401013 (WL 17601 417108) WTree.L))) (WTree.N 17670 107994 (WTree.N 17632 308902 (WTree.N 17616 411408 (WL 17608 408976) WTree.L) (WTree.N 17669 107191 (WL 17667 111862) WTree.L)) (WTree.N 17676 105590 (WTree.N 17674 110263 (WL 17673 102361) WTree.L) (WTree.N 17682 415575 (WL 17681 115896) WTree.L)))) (WTree.N 17760 308903 (WTree.N 17712 418675 (WTree.N 17698 406641 (WTree.N 17697 402578 (WL 17688 101560) WTree.L) (WTree.N 17704 401875 (WL 17700 417810) WTree.L)) (WTree.N 17732 405873 (WTree.N 17730 414706 (WL 17729 410643) WTree.L) (WTree.N 17744 413843 (WL 17736 409778) WTree.L))) (WTree.N 17824 304839 (WTree.N 17796 401044 (WTree.N 17794 415504 (WL 17793 413072) WTree.L) (WTree.N 17808 407380 (WL 17800 403477) WTree.L)) (WTree.N 17925 111097 (WTree.N 17923 117560 (WL 17856 307270) WTree.L) (WL 17926 111896))))) (WTree.N 18112 316871 (WTree.N 17985 405811 (WTree.N 17944 103994 (WTree.N 17937 101590 (WTree.N 17932 107862 (WL 17930 419639) WTree.L) (WTree.N 17940 103191 (WL 17938 401271) WTree.L)) (WTree.N 17956 411509 (WTree.N 17954 409076 (WL 17953 403376) WTree.L) (WTree.N 17968 401104 (WL 17960 415412) WTree.L))) (WTree.N 18049 413874 (WTree.N 17992 410577 (WTree.N 17988 406674 (WL 17986 402611) WTree.L) (WTree.N 18016 300934 (WL 18000 401906) WTree.L)) (WTree.N 18056 418642 (WTree.N 18052 414579 (WL 18050 417779) WTree.L) (WTree.N 18080 300935 (WL 18064 402705) WTree.L)))) (WTree.N 18446 405961 (WTree.N 18208 303206 (WTree.N 18180 417008 (WTree.N 18178 411476 (WL 18177 407413) WTree.L) (WTree.N 18192 404980 (WL 18184 419440) WTree.L)) (WTree.N 18439 413929 (WTree.N 18304 304838 (WL 18240 312807) WTree.L) (WTree.N 18445 410024 (WL 18443 405960) WTree.L))) (WTree.N 18460 417993 (WTree.N 18454 402760 (WTree.N 18453 413928 (WL 18451 402057) WTree.L) (WTree.N 18458 402056 (WL 18457 410025) WTree.L)) (WTree.N 18470 117591 (WTree.N 18469 115160 (WL 18467 405975) WTree.L) (WL 18473 110328)))))) (WTree.N 18700 105591 (WTree.N 18569 111194 (WTree.N 18513 107929 (WTree.N 18499 103895 (WTree.N 18482 106298 (WTree.N 18481 418871 (WL 18476 111929) WTree.L) (WTree.N 18488 107895 (WL 18484 107094) WTree.L)) (WTree.N 18505 114390 (WTree.N 18502 402775 (WL 18501 106328) WTree.L) (WTree.N 18508 410039 (WL 18506 102298) WTree.L))) (WTree.N 18532 409107 (WTree.N 18520 113591 (WTree.N 18516 111160 (WL 18514 103094) WTree.L) (WTree.N 18530 403409 (WL 18529 419507) WTree.L)) (WTree.N 18563 109591 (WTree.N 18544 417074 (WL 18536 411378) WTree.L) (WTree.N 18566 103929 (WL 18565 110390) WTree.L)))) (WTree.N 18625 415474 (WTree.N 18584 406839 (WTree.N 18577 413943 (WTree.N 18572 119895 (WL 18570 119094) WTree.L) (WTree.N 18580 102328 (WL 18578 107160) WTree.L)) (WTree.N 18596 402645 (WTree.N 18594 405840 (WL 18593 401780) WTree.L) (WTree.N 18608 410612 (WL 18600 406704) WTree.L))) (WTree.N 18691 410743 (WTree.N 18632 407505 (WTree.N 18628 403443 (WL 18626 401010) WTree.L) (WTree.N 18656 309703 (WL 18640 413043) WTree.L)) (WTree.N 18697 115094 (WTree.N 18694 418007 (WL 18693 107194) WTree.L) (WL 18698 103160))))) (WTree.N 18949 111094 (WTree.N 18756 405876 (WTree.N 18722 413908 (WTree.N 18708 106390 (WTree.N 18706 118328 (WL 18705 115895) WTree.L) (WTree.N 18721 402580 (WL 18712 101561) WTree.L)) (WTree.N 18736 418672 (WTree.N 18728 401877 (WL 18724 417808) WTree.L) (WTree.N 18754 414708 (WL 18753 410640) WTree.L))) (WTree.N 18820 419410 (WTree.N 18784 314470 (WTree.N 18768 406581 (WL 18760 409776) WTree.L) (WTree.N 18818 416979 (WL 18817 411441) WTree.L)) (WTree.N 18848 310406 (WTree.N 18832 407379 (WL 18824 405106) WTree.L) (WTree.N 18947 115929 (WL 18880 317671) WTree.L)))) (WTree.N 18984 415411 (WTree.N 18962 102390 (WTree.N 18954 114328 (WTree.N 18953 119160 (WL 18950 111895) WTree.L) (WTree.N 18961 101591 (WL 18956 414807) WTree.L)) (WTree.N 18977 405011 (WTree.N 18968 402071 (WL 18964 103194) WTree.L) (WTree.N 18980 412978 (WL 18978 407442) WTree.L))) (WTree.N 19024 401904 (WTree.N 19010 402608 (WTree.N 19009 405813 (WL 18992 401105) WTree.L) (WTree.N 19016 417844 (WL 19012 406676) WTree.L)) (WTree.N 19074 410677 (WTree.N 19073 413872 (WL 19040 301735) WTree.L) (WL 19076 414576))))))) (WTree.N 20614 402007 (WTree.N 19840 411428 (WTree.N 19492 409100 (WTree.N 19459 103880 (WTree.N 19204 415377 (WTree.N 19136 302438 (WTree.N 19104 306502 (WL 19088 409812) WTree.L) (WTree.N 19202 411475 (WL 19201 409042) WTree.L)) (WTree.N 19232 313607 (WTree.N 19216 403506 (WL 19208 401075) WTree.L) (WTree.N 19328 305639 (WL 19264 301734) WTree.L))) (WTree.N 19473 101576 (WTree.N 19465 114377 (WTree.N 19462 111880 (WL 19461 110377) WTree.L) (WTree.N 19468 105576 (WL 19466 118377) WTree.L)) (WTree.N 19480 107880 (WTree.N 19476 106377 (WL 19474 102377) WTree.L) (WTree.N 19490 405034 (WL 19489 401771) WTree.L)))) (WTree.N 19592 407498 (WTree.N 19528 408970 (WTree.N 19521 419500 (WTree.N 19504 419466 (WL 19496 415404) WTree.L) (WTree.N 19524 405867 (WL 19522 403402) WTree.L)) (WTree.N 19585 413066 (WTree.N 19552 403396 (WL 19536 413036) WTree.L) (WTree.N 19588 403436 (WL 19586 416972) WTree.L))) (WTree.N 19716 417002 (WTree.N 19648 407492 (WTree.N 19616 405829 (WL 19600 409803) WTree.L) (WTree.N 19714 413899 (WL 19713 411434) WTree.L)) (WTree.N 19744 417797 (WTree.N 19728 407372 (WL 19720 401068) WTree.L) (WL 19776 409765))))) (WTree.N 20522 111130 (WTree.N 20493 414024 (WTree.N 20000 401092 (WTree.N 19972 415370 (WTree.N 19970 411468 (WL 19969 405004) WTree.L) (WTree.N 19984 401098 (WL 19976 417835) WTree.L)) (WTree.N 20224 415364 (WTree.N 20096 413861 (WL 20032 401893) WTree.L) (WTree.N 20491 409960 (WL 20487 417929) WTree.L))) (WTree.N 20506 406056 (WTree.N 20501 402856 (WTree.N 20499 406057 (WL 20494 409961) WTree.L) (WTree.N 20505 414025 (WL 20502 401992) WTree.L)) (WTree.N 20517 102264 (WTree.N 20515 119991 (WL 20508 401993) WTree.L) (WTree.N 20521 110326 (WL 20518 406775) WTree.L)))) (WTree.N 20561 417943 (WTree.N 20547 105527 (WTree.N 20530 119190 (WTree.N 20529 103865 (WL 20524 414039) WTree.L) (WTree.N 20536 109527 (WL 20532 107096) WTree.L)) (WTree.N 20553 107130 (WTree.N 20550 101497 (WL 20549 106326) WTree.L) (WTree.N 20556 115991 (WL 20554 115190) WTree.L))) (WTree.N 20580 407475 (WTree.N 20568 410839 (WTree.N 20564 118264 (WL 20562 103096) WTree.L) (WTree.N 20578 405042 (WL 20577 419506) WTree.L)) (WTree.N 20611 414743 (WTree.N 20592 417075 (WL 20584 411377) WTree.L) (WL 20613 103130)))))) (WTree.N 20995 409975 (WTree.N 20748 418807 (WTree.N 20656 410613 (WTree.N 20628 102326 (WTree.N 20620 101527 (WTree.N 20618 119096 (WL 20617 111190) WTree.L) (WTree.N 20626 114264 (WL 20625 111991) WTree.L)) (WTree.N 20642 418580 (WTree.N 20641 414672 (WL 20632 115865) WTree.L) (WTree.N 20648 413808 (WL 20644 409908) WTree.L))) (WTree.N 20704 305735 (WTree.N 20676 403442 (WTree.N 20674 401011 (WL 20673 415473) WTree.L) (WTree.N 20688 411411 (WL 20680 408978) WTree.L)) (WTree.N 20742 107991 (WTree.N 20741 107190 (WL 20739 111865) WTree.L) (WTree.N 20746 110264 (WL 20745 115096) WTree.L)))) (WTree.N 20804 418608 (WTree.N 20770 406640 (WTree.N 20756 106394 (WTree.N 20754 118326 (WL 20753 117527) WTree.L) (WTree.N 20769 402581 (WL 20760 406071) WTree.L)) (WTree.N 20784 405776 (WTree.N 20776 401876 (WL 20772 410708) WTree.L) (WTree.N 20802 401813 (WL 20801 417904) WTree.L))) (WTree.N 20868 401041 (WTree.N 20832 310502 (WTree.N 20816 413844 (WL 20808 402676) WTree.L) (WTree.N 20866 415507 (WL 20865 413074) WTree.L)) (WTree.N 20896 306438 (WTree.N 20880 407378 (WL 20872 405107) WTree.L) (WL 20928 313703))))) (WTree.N 21124 401840 (WTree.N 21028 412979 (WTree.N 21009 402871 (WTree.N 21001 106264 (WTree.N 20998 113527 (WL 20997 111096) WTree.L) (WTree.N 21004 107865 (WL 21002 114326) WTree.L)) (WTree.N 21016 103991 (WTree.N 21012 103190 (WL 21010 102394) WTree.L) (WTree.N 21026 407441 (WL 21025 403379) WTree.L))) (WTree.N 21064 410576 (WTree.N 21057 405812 (WTree.N 21040 401106 (WL 21032 415410) WTree.L) (WTree.N 21060 406677 (WL 21058 409872) WTree.L)) (WTree.N 21121 406612 (WTree.N 21088 317607 (WL 21072 414644) WTree.L) (WL 21122 417780)))) (WTree.N 21376 301671 (WTree.N 21250 411474 (WTree.N 21152 302534 (WTree.N 21136 402704 (WL 21128 405909) WTree.L) (WTree.N 21249 409043 (WL 21184 301670) WTree.L)) (WTree.N 21264 403505 (WTree.N 21256 419443 (WL 21252 417010) WTree.L) (WTree.N 21312 314406 (WL 21280 309639) WTree.L))) (WTree.N 21516 105577 (WTree.N 21510 117577 (WTree.N 21509 102248 (WL 21507 109577) WTree.L) (WTree.N 21514 110248 (WL 21513 106248) WTree.L)) (WTree.N 21524 103176 (WTree.N 21522 114248 (WL 21521 101577) WTree.L) (WL 21528 113577)))))))
private def witC7 : WTree := WTree.N 25136 419476 (WTree.N 24595 407560 (WTree.N 22564 410700 (WTree.N 21824 405860 (WTree.N 21634 417772 (WTree.N 21570 402604 (WTree.N 21544 413003 (WTree.N 21540 409900 (WL 21538 406634) WTree.L) (WTree.N 21569 417099 (WL 21552 418668) WTree.L)) (WTree.N 21584 413836 (WTree.N 21576 410570 (WL 21572 405866) WTree.L) (WTree.N 21633 414666 (WL 21600 405029) WTree.L))) (WTree.N 21761 410636 (WTree.N 21648 409802 (WTree.N 21640 406700 (WL 21636 401035) WTree.L) (WTree.N 21696 408965 (WL 21664 401764) WTree.L)) (WTree.N 21768 401868 (WTree.N 21764 418602 (WL 21762 413898) WTree.L) (WTree.N 21792 406628 (WL 21776 404971) WTree.L)))) (WTree.N 22533 106312 (WTree.N 22032 402698 (WTree.N 22018 409067 (WTree.N 22017 405804 (WL 21888 413061) WTree.L) (WTree.N 22024 417834 (WL 22020 414572) WTree.L)) (WTree.N 22144 402692 (WTree.N 22080 410564 (WL 22048 401093) WTree.L) (WTree.N 22531 113481 (WL 22272 416997) WTree.L))) (WTree.N 22546 103080 (WTree.N 22538 114312 (WTree.N 22537 110312 (WL 22534 101481) WTree.L) (WTree.N 22545 105481 (WL 22540 109481) WTree.L)) (WTree.N 22561 401772 (WTree.N 22552 117481 (WL 22548 102312) WTree.L) (WL 22562 405035))))) (WTree.N 23041 406604 (WTree.N 22664 406698 (WTree.N 22600 408971 (WTree.N 22593 417898 (WTree.N 22576 418666 (WL 22568 413802) WTree.L) (WTree.N 22596 405868 (WL 22594 402602) WTree.L)) (WTree.N 22657 413067 (WTree.N 22624 417061 (WL 22608 414636) WTree.L) (WTree.N 22660 401834 (WL 22658 418572) WTree.L))) (WTree.N 22788 417003 (WTree.N 22720 400997 (WTree.N 22688 406692 (WL 22672 409804) WTree.L) (WTree.N 22786 413900 (WL 22785 410634) WTree.L)) (WTree.N 22816 405764 (WTree.N 22800 405770 (WL 22792 402668) WTree.L) (WTree.N 22912 405093 (WL 22848 410628) WTree.L)))) (WTree.N 23560 106243 (WTree.N 23104 402596 (WTree.N 23048 417836 (WTree.N 23044 414570 (WL 23042 409866) WTree.L) (WTree.N 23072 412965 (WL 23056 401099) WTree.L)) (WTree.N 23553 102243 (WTree.N 23296 409029 (WL 23168 401828) WTree.L) (WTree.N 23556 103907 (WL 23554 103075) WTree.L))) (WTree.N 24064 401089 (WTree.N 23616 402593 (WTree.N 23584 401761 (WL 23568 101571) WTree.L) (WTree.N 23808 407361 (WL 23680 403425) WTree.L)) (WTree.N 24589 409193 (WTree.N 24587 405129 (WL 24583 405128) WTree.L) (WL 24590 411624)))))) (WTree.N 24770 401012 (WTree.N 24660 111159 (WTree.N 24625 103864 (WTree.N 24611 119990 (WTree.N 24601 401224 (WTree.N 24598 417161 (WL 24597 413257) WTree.L) (WTree.N 24604 403656 (WL 24602 401225) WTree.L)) (WTree.N 24617 103065 (WTree.N 24614 115962 (WL 24613 115159) WTree.L) (WTree.N 24620 113558 (WL 24618 118391) WTree.L))) (WTree.N 24646 119864 (WTree.N 24632 109528 (WTree.N 24628 409207 (WL 24626 407575) WTree.L) (WTree.N 24645 106329 (WL 24643 105528) WTree.L)) (WTree.N 24652 115990 (WTree.N 24650 411639 (WL 24649 114391) WTree.L) (WTree.N 24658 413271 (WL 24657 109558) WTree.L)))) (WTree.N 24716 101528 (WTree.N 24688 417076 (WTree.N 24674 403412 (WTree.N 24673 400981 (WL 24664 111962) WTree.L) (WTree.N 24680 411376 (WL 24676 409104) WTree.L)) (WTree.N 24710 105558 (WTree.N 24709 110391 (WL 24707 107962) WTree.L) (WTree.N 24714 417175 (WL 24713 415543) WTree.L))) (WTree.N 24738 405841 (WTree.N 24724 102329 (WTree.N 24722 107159 (WL 24721 111990) WTree.L) (WTree.N 24737 414674 (WL 24728 115864) WTree.L)) (WTree.N 24752 410611 (WTree.N 24744 413811 (WL 24740 409906) WTree.L) (WL 24769 415472))))) (WTree.N 24912 413842 (WTree.N 24850 111065 (WTree.N 24837 419607 (WTree.N 24784 413040 (WTree.N 24776 407508 (WL 24772 403445) WTree.L) (WTree.N 24835 111864 (WL 24800 307238) WTree.L)) (WTree.N 24842 103159 (WTree.N 24841 401239 (WL 24838 107990) WTree.L) (WTree.N 24849 117528 (WL 24844 103962) WTree.L))) (WTree.N 24872 401874 (WTree.N 24865 402579 (WTree.N 24856 101558 (WL 24852 106391) WTree.L) (WTree.N 24868 410705 (WL 24866 406642) WTree.L)) (WTree.N 24898 414707 (WTree.N 24897 417907 (WL 24880 405779) WTree.L) (WTree.N 24904 402673 (WL 24900 418610) WTree.L)))) (WTree.N 25097 119159 (WTree.N 24976 407381 (WTree.N 24962 416976 (WTree.N 24961 411444 (WL 24928 316839) WTree.L) (WTree.N 24968 405108 (WL 24964 419408) WTree.L)) (WTree.N 25091 117558 (WTree.N 25024 304806 (WL 24992 312935) WTree.L) (WTree.N 25094 113528 (WL 25093 405143) WTree.L))) (WTree.N 25112 103990 (WTree.N 25105 101594 (WTree.N 25100 107864 (WL 25098 107065) WTree.L) (WTree.N 25108 403671 (WL 25106 102391) WTree.L)) (WTree.N 25124 412980 (WTree.N 25122 407440 (WL 25121 405008) WTree.L) (WL 25128 415413))))))) (WTree.N 26816 413029 (WTree.N 25744 411402 (WTree.N 25606 105544 (WTree.N 25248 308871 (WTree.N 25184 308870 (WTree.N 25156 406675 (WTree.N 25154 409875 (WL 25153 405810) WTree.L) (WTree.N 25168 401905 (WL 25160 410578) WTree.L)) (WTree.N 25220 401843 (WTree.N 25218 417778 (WL 25217 406609) WTree.L) (WTree.N 25232 402706 (WL 25224 418643) WTree.L))) (WTree.N 25360 403504 (WTree.N 25346 411477 (WTree.N 25345 409044 (WL 25280 304807) WTree.L) (WTree.N 25352 401072 (WL 25348 415380) WTree.L)) (WTree.N 25472 303334 (WTree.N 25408 300903 (WL 25376 300902) WTree.L) (WTree.N 25605 118345 (WL 25603 111848) WTree.L)))) (WTree.N 25648 419468 (WTree.N 25620 114345 (WTree.N 25612 107848 (WTree.N 25610 106345 (WL 25609 102345) WTree.L) (WTree.N 25618 110345 (WL 25617 103848) WTree.L)) (WTree.N 25634 405835 (WTree.N 25633 403370 (WL 25624 101544) WTree.L) (WTree.N 25640 413004 (WL 25636 409098) WTree.L))) (WTree.N 25696 407460 (WTree.N 25668 407466 (WTree.N 25666 403404 (WL 25665 417100) WTree.L) (WTree.N 25680 413034 (WL 25672 409771) WTree.L)) (WTree.N 25732 401036 (WTree.N 25730 416970 (WL 25729 413867) WTree.L) (WL 25736 407500))))) (WTree.N 26634 103144 (WTree.N 26114 409068 (WTree.N 25864 401066 (WTree.N 25857 411436 (WTree.N 25792 411396 (WL 25760 409893) WTree.L) (WTree.N 25860 417803 (WL 25858 415498) WTree.L)) (WTree.N 25920 413829 (WTree.N 25888 401861 (WL 25872 404972) WTree.L) (WTree.N 26113 405002 (WL 25984 415492) WTree.L))) (WTree.N 26240 417765 (WTree.N 26128 401899 (WTree.N 26120 419434 (WL 26116 415372) WTree.L) (WTree.N 26176 405797 (WL 26144 403364) WTree.L)) (WTree.N 26629 110376 (WTree.N 26627 117545 (WL 26368 401060) WTree.L) (WTree.N 26633 114376 (WL 26630 105545) WTree.L)))) (WTree.N 26690 401003 (WTree.N 26657 402572 (WTree.N 26642 102376 (WTree.N 26641 109545 (WL 26636 113545) WTree.L) (WTree.N 26648 101545 (WL 26644 106376) WTree.L)) (WTree.N 26664 413804 (WTree.N 26660 410698 (WL 26658 405834) WTree.L) (WTree.N 26689 417900 (WL 26672 417067) WTree.L))) (WTree.N 26754 418570 (WTree.N 26704 414634 (WTree.N 26696 409770 (WL 26692 406668) WTree.L) (WTree.N 26753 413866 (WL 26720 409093) WTree.L)) (WTree.N 26768 410604 (WTree.N 26760 405099 (WL 26756 401836) WTree.L) (WL 26784 405828)))))) (WTree.N 28752 413835 (WTree.N 27712 403393 (WTree.N 27144 418636 (WTree.N 26912 410692 (WTree.N 26884 417802 (WTree.N 26882 414700 (WL 26881 409035) WTree.L) (WTree.N 26896 405772 (WL 26888 402666) WTree.L)) (WTree.N 27137 406602 (WTree.N 27008 416965 (WL 26944 402660) WTree.L) (WTree.N 27140 412971 (WL 27138 409868) WTree.L))) (WTree.N 27649 103043 (WTree.N 27200 401892 (WTree.N 27168 404997 (WL 27152 401898) WTree.L) (WTree.N 27392 401061 (WL 27264 406596) WTree.L)) (WTree.N 27656 101539 (WTree.N 27652 106371 (WL 27650 103875) WTree.L) (WTree.N 27680 402561 (WL 27664 102371) WTree.L)))) (WTree.N 28692 102313 (WTree.N 28678 107976 (WTree.N 28160 401889 (WTree.N 27904 401057 (WL 27776 407489) WTree.L) (WTree.N 28677 106313 (WL 28675 105512) WTree.L)) (WTree.N 28684 101512 (WTree.N 28682 114313 (WL 28681 110313) WTree.L) (WTree.N 28690 118313 (WL 28689 111976) WTree.L))) (WTree.N 28720 417068 (WTree.N 28706 407434 (WTree.N 28705 403372 (WL 28696 103976) WTree.L) (WTree.N 28712 413002 (WL 28708 409899) WTree.L)) (WTree.N 28740 407468 (WTree.N 28738 401004 (WL 28737 417098) WTree.L) (WL 28744 411370))))) (WTree.N 29248 409861 (WTree.N 28936 401867 (WTree.N 28816 411404 (WTree.N 28802 417771 (WTree.N 28801 415466 (WL 28768 411364) WTree.L) (WTree.N 28808 405100 (WL 28804 401034) WTree.L)) (WTree.N 28929 409036 (WTree.N 28864 415460 (WL 28832 413797) WTree.L) (WTree.N 28932 419402 (WL 28930 415500) WTree.L))) (WTree.N 29186 409066 (WTree.N 28992 417893 (WTree.N 28960 405765 (WL 28944 404970) WTree.L) (WTree.N 29185 405803 (WL 29056 401028) WTree.L)) (WTree.N 29200 403498 (WTree.N 29192 419436 (WL 29188 412972) WTree.L) (WL 29216 407428)))) (WTree.N 30208 402689 (WTree.N 29704 102339 (WTree.N 29697 103843 (WTree.N 29440 403492 (WL 29312 401829) WTree.L) (WTree.N 29700 101507 (WL 29698 106339) WTree.L)) (WTree.N 29760 407457 (WTree.N 29728 403361 (WL 29712 103171) WTree.L) (WTree.N 29952 401857 (WL 29824 401025) WTree.L))) (WTree.N 30752 407425 (WTree.N 30724 102307 (WTree.N 30722 101475 (WL 30721 106307) WTree.L) (WTree.N 30736 103971 (WL 30728 103139) WTree.L)) (WTree.N 30976 402657 (WTree.N 30848 401825 (WL 30784 400993) WTree.L) (WL 31232 403489)))))))

private def witRoot : WTree := (WTree.N 9237 405928 (WTree.N 3464 403476 (WTree.N 1504 300802 witC0 witC1) (WTree.N 6165 417257 witC2 witC3)) (WTree.N 17548 119896 (WTree.N 12834 409072 witC4 witC5) (WTree.N 21537 401770 witC6 witC7)))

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
      ∀ p < n, !cm.testBit p = true →
        !m.testBit (5 * ((a * (p / 5) + b * (p % 5) + tx) % 5) +
          ((c * (p / 5) + d * (p % 5) + ty) % 5)) = true
  | 0, _, p, hp, _ => absurd hp (Nat.not_lt_zero p)
  | n + 1, h, p, hp, hcm => by
    unfold check25.go at h
    dsimp only at h
    by_cases hpn : p = n
    · subst hpn
      have hcm' : (!cm.testBit p) = true := by
        cases hc : cm.testBit p <;> simp [hc] at hcm ⊢
      rw [if_pos hcm'] at h
      split at h
      · rename_i hm'
        cases hm0 : m.testBit (5 * ((a * (p / 5) + b * (p % 5) + tx) % 5) +
            ((c * (p / 5) + d * (p % 5) + ty) % 5)) <;> simp [hm0] at hm' ⊢
      · cases h
    · have hlt : p < n := by omega
      have hrec : check25.go a b c d tx ty cm m n = true := by
        split at h
        · split at h
          · exact h
          · cases h
        · exact h
      exact check25_go_spec a b c d tx ty cm m n hrec p hlt hcm

private def maskOf5 (i0 i1 i2 i3 i4 : Nat) : Nat :=
  1023 ||| (1 <<< (10 + i0)) ||| (1 <<< (10 + i1)) ||| (1 <<< (10 + i2)) ||| (1 <<< (10 + i3)) ||| (1 <<< (10 + i4))

private def checkWit5 (i0 i1 i2 i3 i4 : Nat) : Bool :=
  if i0 / 5 == i4 / 5 then true
  else
    let key := (1 <<< i0) + (1 <<< i1) + (1 <<< i2) + (1 <<< i3) + (1 <<< i4)
    let w := getW witRoot key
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
        let m := maskOf5 i0 i1 i2 i3 i4
        check25 a b c d tx ty cm m

private def chk4 (i0 i1 i2 i3 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if i3 < n then checkWit5 i0 i1 i2 i3 n && chk4 i0 i1 i2 i3 n else true

private def chk3 (i0 i1 i2 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if i2 < n then chk4 i0 i1 i2 n 15 && chk3 i0 i1 i2 n else true

private def chk2 (i0 i1 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if i1 < n then chk3 i0 i1 n 15 && chk2 i0 i1 n else true

private def chk1 (i0 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if i0 < n then chk2 i0 n 15 && chk1 i0 n else true

private lemma chk4_spec (i0 i1 i2 i3 : Nat) :
    ∀ n, chk4 i0 i1 i2 i3 n = true → ∀ i4, i3 < i4 → i4 < n → checkWit5 i0 i1 i2 i3 i4 = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i4, hlt, hltN => by
    unfold chk4 at h
    have hi3n : i3 < n := by omega
    rw [if_pos hi3n, Bool.and_eq_true] at h
    by_cases heq : i4 = n
    · subst heq; exact h.1
    · exact chk4_spec i0 i1 i2 i3 n h.2 i4 hlt (by omega)

private lemma chk3_spec (i0 i1 i2 : Nat) :
    ∀ n, chk3 i0 i1 i2 n = true → ∀ i3 i4, i2 < i3 → i3 < i4 → i3 < n → i4 < 15 → checkWit5 i0 i1 i2 i3 i4 = true
  | 0, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i3, i4, h23, h34, h3n, h4 => by
    unfold chk3 at h
    have hi2n : i2 < n := by omega
    rw [if_pos hi2n, Bool.and_eq_true] at h
    by_cases heq : i3 = n
    · subst heq; exact chk4_spec i0 i1 i2 i3 15 h.1 i4 h34 h4
    · exact chk3_spec i0 i1 i2 n h.2 i3 i4 h23 h34 (by omega) h4

private lemma chk2_spec (i0 i1 : Nat) :
    ∀ n, chk2 i0 i1 n = true → ∀ i2 i3 i4, i1 < i2 → i2 < i3 → i3 < i4 → i2 < n → i4 < 15 → checkWit5 i0 i1 i2 i3 i4 = true
  | 0, _, _, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i2, i3, i4, h12, h23, h34, h2n, h4 => by
    unfold chk2 at h
    have hi1n : i1 < n := by omega
    rw [if_pos hi1n, Bool.and_eq_true] at h
    by_cases heq : i2 = n
    · subst heq; exact chk3_spec i0 i1 i2 15 h.1 i3 i4 h23 h34 (by omega) h4
    · exact chk2_spec i0 i1 n h.2 i2 i3 i4 h12 h23 h34 (by omega) h4

private lemma chk1_spec (i0 : Nat) :
    ∀ n, chk1 i0 n = true → ∀ i1 i2 i3 i4, i0 < i1 → i1 < i2 → i2 < i3 → i3 < i4 → i1 < n → i4 < 15 → checkWit5 i0 i1 i2 i3 i4 = true
  | 0, _, _, _, _, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i1, i2, i3, i4, h01, h12, h23, h34, h1n, h4 => by
    unfold chk1 at h
    have hi0n : i0 < n := by omega
    rw [if_pos hi0n, Bool.and_eq_true] at h
    by_cases heq : i1 = n
    · subst heq; exact chk2_spec i0 i1 15 h.1 i2 i3 i4 h12 h23 h34 (by omega) h4
    · exact chk1_spec i0 n h.2 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4

private lemma h_chk_0_1 : chk2 0 1 15 = true := by decide
private lemma h_chk_0_2 : chk2 0 2 15 = true := by decide
private lemma h_chk_0_3 : chk2 0 3 15 = true := by decide
private lemma h_chk_0_4 : chk2 0 4 15 = true := by decide
private lemma h_chk_0_5 : chk2 0 5 15 = true := by decide
private lemma h_chk_0_6 : chk2 0 6 15 = true := by decide
private lemma h_chk_0_7 : chk2 0 7 15 = true := by decide
private lemma h_chk_0_8 : chk2 0 8 15 = true := by decide
private lemma h_chk_0_9 : chk2 0 9 15 = true := by decide
private lemma h_chk_0_10 : chk2 0 10 15 = true := by decide
private lemma h_chk_0_11 : chk2 0 11 15 = true := by decide
private lemma h_chk_1_2 : chk2 1 2 15 = true := by decide
private lemma h_chk_1_3 : chk2 1 3 15 = true := by decide
private lemma h_chk_1_4 : chk2 1 4 15 = true := by decide
private lemma h_chk_1_5 : chk2 1 5 15 = true := by decide
private lemma h_chk_1_6 : chk2 1 6 15 = true := by decide
private lemma h_chk_1_7 : chk2 1 7 15 = true := by decide
private lemma h_chk_1_8 : chk2 1 8 15 = true := by decide
private lemma h_chk_1_9 : chk2 1 9 15 = true := by decide
private lemma h_chk_1_10 : chk2 1 10 15 = true := by decide
private lemma h_chk_1_11 : chk2 1 11 15 = true := by decide
private lemma h_chk_2_3 : chk2 2 3 15 = true := by decide
private lemma h_chk_2_4 : chk2 2 4 15 = true := by decide
private lemma h_chk_2_5 : chk2 2 5 15 = true := by decide
private lemma h_chk_2_6 : chk2 2 6 15 = true := by decide
private lemma h_chk_2_7 : chk2 2 7 15 = true := by decide
private lemma h_chk_2_8 : chk2 2 8 15 = true := by decide
private lemma h_chk_2_9 : chk2 2 9 15 = true := by decide
private lemma h_chk_2_10 : chk2 2 10 15 = true := by decide
private lemma h_chk_2_11 : chk2 2 11 15 = true := by decide
private lemma h_chk_3 : chk1 3 15 = true := by decide
private lemma h_chk_4 : chk1 4 15 = true := by decide
private lemma h_chk_5 : chk1 5 15 = true := by decide
private lemma h_chk_6 : chk1 6 15 = true := by decide
private lemma h_chk_7 : chk1 7 15 = true := by decide
private lemma h_chk_8 : chk1 8 15 = true := by decide
private lemma h_chk_9 : chk1 9 15 = true := by decide
private lemma h_chk_10 : chk1 10 15 = true := by decide

private lemma checkWit5_all (i0 i1 i2 i3 i4 : Nat)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h4 : i4 < 15) :
    checkWit5 i0 i1 i2 i3 i4 = true := by
  have hi0 : i0 < 11 := by omega
  have hi1 : i1 < 12 := by omega
  have hi2 : i2 < 15 := by omega
  interval_cases i0
  · interval_cases i1
    · exact chk2_spec 0 1 15 h_chk_0_1 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 2 15 h_chk_0_2 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 3 15 h_chk_0_3 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 4 15 h_chk_0_4 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 5 15 h_chk_0_5 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 6 15 h_chk_0_6 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 7 15 h_chk_0_7 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 8 15 h_chk_0_8 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 9 15 h_chk_0_9 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 10 15 h_chk_0_10 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 0 11 15 h_chk_0_11 i2 i3 i4 h12 h23 h34 hi2 h4
  · interval_cases i1
    · exact chk2_spec 1 2 15 h_chk_1_2 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 3 15 h_chk_1_3 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 4 15 h_chk_1_4 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 5 15 h_chk_1_5 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 6 15 h_chk_1_6 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 7 15 h_chk_1_7 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 8 15 h_chk_1_8 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 9 15 h_chk_1_9 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 10 15 h_chk_1_10 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 1 11 15 h_chk_1_11 i2 i3 i4 h12 h23 h34 hi2 h4
  · interval_cases i1
    · exact chk2_spec 2 3 15 h_chk_2_3 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 4 15 h_chk_2_4 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 5 15 h_chk_2_5 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 6 15 h_chk_2_6 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 7 15 h_chk_2_7 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 8 15 h_chk_2_8 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 9 15 h_chk_2_9 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 10 15 h_chk_2_10 i2 i3 i4 h12 h23 h34 hi2 h4
    · exact chk2_spec 2 11 15 h_chk_2_11 i2 i3 i4 h12 h23 h34 hi2 h4
  · exact chk1_spec 3 15 h_chk_3 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4
  · exact chk1_spec 4 15 h_chk_4 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4
  · exact chk1_spec 5 15 h_chk_5 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4
  · exact chk1_spec 6 15 h_chk_6 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4
  · exact chk1_spec 7 15 h_chk_7 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4
  · exact chk1_spec 8 15 h_chk_8 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4
  · exact chk1_spec 9 15 h_chk_9 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4
  · exact chk1_spec 10 15 h_chk_10 i1 i2 i3 i4 h01 h12 h23 h34 (by omega) h4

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

private lemma testBit_1023 (p : Nat) (hp : p < 10) : (1023 : Nat).testBit p = true := by
  have h : ∀ q : Fin 10, (1023 : Nat).testBit q.val = true := by decide
  exact h ⟨p, hp⟩

private lemma testBit_maskOf5_lt10 (i0 i1 i2 i3 i4 p : Nat) (hp : p < 10) :
    (maskOf5 i0 i1 i2 i3 i4).testBit p = true := by
  unfold maskOf5
  simp only [Nat.testBit_or, testBit_1023 p hp, Bool.true_or]

private lemma testBit_maskOf5_mem (i0 i1 i2 i3 i4 p : Nat)
    (hp : p = 10 + i0 ∨ p = 10 + i1 ∨ p = 10 + i2 ∨ p = 10 + i3 ∨ p = 10 + i4) :
    (maskOf5 i0 i1 i2 i3 i4).testBit p = true := by
  have hsh : ∀ k : Nat, (1 <<< k).testBit k = true := by
    intro k
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
  unfold maskOf5
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [Nat.testBit_or, hsh]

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

private lemma canonMasks_mem_groups (k : Nat) (hk : k < 26) :
    canonMasks.getD k 0 ∈ ([0x000bfff, 0x000fdff, 0x000ffef, 0x0019fff, 0x001afff, 0x001fcff, 0x001fd7f] : List Nat) ∨
    canonMasks.getD k 0 ∈ ([0x001ffe7, 0x001ffeb, 0x0109fff, 0x010b7ff, 0x010bbff, 0x010fcff, 0x010fdbf] : List Nat) ∨
    canonMasks.getD k 0 ∈ ([0x010fddf, 0x0118fff, 0x01197ff, 0x011a7ff, 0x011abff, 0x011b3ff] : List Nat) ∨
    canonMasks.getD k 0 ∈ ([0x011e3ff, 0x011ffe3, 0x011ffe5, 0x011ffe6, 0x011ffea, 0x011fff1] : List Nat) := by
  have h : ∀ j : Fin 26,
      canonMasks.getD j.val 0 ∈ ([0x000bfff, 0x000fdff, 0x000ffef, 0x0019fff, 0x001afff, 0x001fcff, 0x001fd7f] : List Nat) ∨
      canonMasks.getD j.val 0 ∈ ([0x001ffe7, 0x001ffeb, 0x0109fff, 0x010b7ff, 0x010bbff, 0x010fcff, 0x010fdbf] : List Nat) ∨
      canonMasks.getD j.val 0 ∈ ([0x010fddf, 0x0118fff, 0x01197ff, 0x011a7ff, 0x011abff, 0x011b3ff] : List Nat) ∨
      canonMasks.getD j.val 0 ∈ ([0x011e3ff, 0x011ffe3, 0x011ffe5, 0x011ffe6, 0x011ffea, 0x011fff1] : List Nat) := by decide
  exact h ⟨k, hk⟩

end
end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 ψ hψ hcard15 _ _ _ hLines4 _ _ _ _ hPar55
  rcases hPar55 with ⟨a, b, r0, r1, hab, hr10, hline0, hline1⟩
  let v0 : ZMod 5 := if a ≠ 0 then a⁻¹ else 0
  let v1 : ZMod 5 := if a ≠ 0 then 0 else b⁻¹
  let δ : ZMod 5 := r1 - r0
  have htr := par_line_transform a b r0 r1 hab hr10
  have hdet1 : (δ * v0) * a - (-b) * (δ * v1) ≠ 0 := htr.1
  have hlin1 : ∀ x : F2,
      a * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 0 +
      b * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 1 = δ * x 0 + r0 := htr.2
  let e1 : F2 ≃ F2 := affEquiv (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) hdet1
  let ψ1 : F2 → ℂ := fun x => ψ (e1 x)
  have hψ1_norm : IsNormalized ψ1 :=
    isNormalized_comp_aff ψ hψ (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) hdet1
  have hψ1_pur : purity ψ1 = purity ψ :=
    purity_comp_aff ψ (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) hdet1
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hr10
  have hcard15_1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15 := by
    rw [← hcard15]
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      change ψ (e1 (e1.symm y)) ≠ 0
      rwa [e1.apply_symm_apply]
  have hline_r0 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0).card = 5 := by
    refine Eq.trans ?_ hline0
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h := hlin1 x
      rw [hx.2, mul_zero, zero_add] at h
      exact h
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
  have hline_r1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 1).card = 5 := by
    refine Eq.trans ?_ hline1
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h := hlin1 x
      rw [hx.2, mul_one] at h
      change a * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 0 +
        b * (affMap (δ * v0) (-b) (δ * v1) a (r0 * v0) (r0 * v1) x) 1 = r1
      rw [h]; dsimp only [δ]; ring
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨by change ψ (e1 (e1.symm y)) ≠ 0; rw [e1.apply_symm_apply]; exact hy.1, ?_⟩
      have h := hlin1 (e1.symm y)
      change a * (e1 (e1.symm y)) 0 + b * (e1 (e1.symm y)) 1 = δ * (e1.symm y) 0 + r0 at h
      rw [e1.apply_symm_apply, hy.2] at h
      have h0 : δ * ((e1.symm y) 0 - 1) = 0 := by
        dsimp only [δ] at h ⊢; linear_combination -h
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hδ_ne)
  have hrow0 : ∀ x : F2, x 0 = 0 → ψ1 x ≠ 0 := by
    have hsub : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) ⊆
        (Finset.univ.filter fun x : F2 => x 0 = 0) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    have hc5 : (Finset.univ.filter fun x : F2 => x 0 = 0).card = 5 := by decide
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    have hmem : x ∈ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) := by
      rw [heq]; simp [hx]
    exact (Finset.mem_filter.mp hmem).2.1
  have hrow1 : ∀ x : F2, x 0 = 1 → ψ1 x ≠ 0 := by
    have hsub : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 1) ⊆
        (Finset.univ.filter fun x : F2 => x 0 = 1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    have hc5 : (Finset.univ.filter fun x : F2 => x 0 = 1).card = 5 := by decide
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    have hmem : x ∈ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 1) := by
      rw [heq]; simp [hx]
    exact (Finset.mem_filter.mp hmem).2.1
  have hocc4 : 4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ x 0 = r).card := by
    have h4 := hLines4 a b hab
    have hle : (Finset.univ.filter fun r : ZMod 5 => ∃ y : F2, ψ y ≠ 0 ∧ a * y 0 + b * y 1 = r).card =
        (Finset.univ.filter fun r' : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ x 0 = r').card := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      refine Finset.card_bij (fun r _ => (r - r0) * δ⁻¹) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rcases hr with ⟨y, hy1, hy2⟩
        refine ⟨e1.symm y, by change ψ (e1 (e1.symm y)) ≠ 0; rwa [e1.apply_symm_apply], ?_⟩
        have h := hlin1 (e1.symm y)
        change a * (e1 (e1.symm y)) 0 + b * (e1 (e1.symm y)) 1 = δ * (e1.symm y) 0 + r0 at h
        rw [e1.apply_symm_apply, hy2] at h
        have hsub : r - r0 = δ * (e1.symm y) 0 := by linear_combination h
        rw [hsub, mul_assoc, mul_comm ((e1.symm y) 0), ← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul]
      · intro r _ s _ hrs
        have h1 := congrArg (· * δ) hrs
        simp only [mul_assoc, inv_mul_cancel₀ hδ_ne, mul_one] at h1
        linear_combination h1
      · intro r' hr'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
        rcases hr' with ⟨x, hx1, hx2⟩
        refine ⟨δ * r' + r0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨e1 x, hx1, ?_⟩
          have h := hlin1 x
          rw [hx2] at h
          exact h
        · rw [add_sub_cancel_right, mul_comm δ r', mul_assoc, mul_inv_cancel₀ hδ_ne, mul_one]
    omega
  let S15 : Finset Nat := (Finset.range 15).filter fun n => ψ1 (f2OfNat (10 + n)) ≠ 0
  have hS15_card : S15.card = 5 := by
    have hlow : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0).val < 2).card = 10 := by
      have heq : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0).val < 2) =
          (Finset.univ.filter fun x : F2 => (x 0).val < 2) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hlt
        have h01 : x 0 = 0 ∨ x 0 = 1 := by
          have : ∀ t : ZMod 5, t.val < 2 → t = 0 ∨ t = 1 := by decide
          exact this (x 0) hlt
        rcases h01 with h0 | h1
        · exact hrow0 x h0
        · exact hrow1 x h1
      rw [heq]; decide
    have hhi : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ 2 ≤ (x 0).val).card = 5 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0).val < 2)
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ 2 ≤ (x 0).val) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hunion :
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0).val < 2) ∪
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ 2 ≤ (x 0).val) =
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (x 0).val < 2
        · have hge : ¬(2 ≤ (x 0).val) := by omega
          simp [h, hge]
        · have hge : 2 ≤ (x 0).val := by omega
          simp [h, hge]
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard15_1, hlow] at hc; omega
    rw [← hhi]
    refine Finset.card_bij (fun n _ => f2OfNat (10 + n)) ?_ ?_ ?_
    · intro n hn
      simp only [S15, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hn.2, ?_⟩
      have hnat : natOfF2 (f2OfNat (10 + n)) = 10 + n := natOfF2_f2OfNat (10 + n) (by omega)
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
      have hlt25 : natOfF2 x < 25 := natOfF2_lt x
      have hge10 : 10 ≤ natOfF2 x := by unfold natOfF2; omega
      refine ⟨natOfF2 x - 10, ?_, ?_⟩
      · simp only [S15, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
        rw [hadd, f2OfNat_natOfF2]; exact hx.1
      · have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
        rw [hadd, f2OfNat_natOfF2]
  let xs : List Nat := (List.range 15).filter fun n => decide (n ∈ S15)
  have hpw : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmem_xs0 : ∀ n, n ∈ S15 ↔ n ∈ xs := fun n => by
    simp only [xs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun hn => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hn).1, hn⟩, fun h => h.2⟩
  have hlen : xs.length = 5 := by
    have hnd : xs.Nodup := List.nodup_range.filter _
    have htf : xs.toFinset = S15 := by
      ext n; simp only [List.mem_toFinset]; exact (hmem_xs0 n).symm
    rw [← List.toFinset_card_of_nodup hnd, htf, hS15_card]
  rcases hxs : xs with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [hxs, List.length_nil, List.length_cons] at hlen <;> try omega
  rw [hxs] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  have h01 : i0 < i1 := hpw.1.1
  have h12 : i1 < i2 := hpw.2.1.1
  have h23 : i2 < i3 := hpw.2.2.1.1
  have h34 : i3 < i4 := hpw.2.2.2.1
  have hmem_xs : ∀ n, n ∈ S15 ↔ n = i0 ∨ n = i1 ∨ n = i2 ∨ n = i3 ∨ n = i4 := by
    intro n
    rw [hmem_xs0 n, hxs]
    simp
  have hi4_lt : i4 < 15 := by
    have hm : i4 ∈ S15 := (hmem_xs i4).mpr (by right; right; right; right; rfl)
    exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hnot_same_row : i0 / 5 ≠ i4 / 5 := by
    intro hsame
    let rstar : ZMod 5 := ((2 + i0 / 5 : Nat) : ZMod 5)
    have hsub : (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ x 0 = r) ⊆
        ({0, 1, rstar} : Finset (ZMod 5)) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨x, hx1, hx2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt2 : (x 0).val < 2
      · have h01' : x 0 = 0 ∨ x 0 = 1 := by
          have : ∀ t : ZMod 5, t.val < 2 → t = 0 ∨ t = 1 := by decide
          exact this (x 0) hlt2
        rw [← hx2]
        rcases h01' with h0' | h1'
        · left; exact h0'
        · right; left; exact h1'
      · right; right
        have hlt25 : natOfF2 x < 25 := natOfF2_lt x
        have hge10 : 10 ≤ natOfF2 x := by unfold natOfF2; omega
        have hn_mem : natOfF2 x - 10 ∈ S15 := by
          simp only [S15, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
          rw [hadd, f2OfNat_natOfF2]; exact hx1
        have hcases := (hmem_xs (natOfF2 x - 10)).mp hn_mem
        have hdiv : (natOfF2 x - 10) / 5 = i0 / 5 := by
          rcases hcases with hc | hc | hc | hc | hc <;> omega
        have hx0_val : (x 0).val = 2 + i0 / 5 := by
          unfold natOfF2 at hdiv
          have h1lt : (x 1).val < 5 := ZMod.val_lt (x 1)
          omega
        rw [← hx2, ← ZMod.natCast_zmod_val (x 0), hx0_val]
    have hle3 : ({0, 1, rstar} : Finset (ZMod 5)).card ≤ 3 := by
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (1 : ZMod 5) {rstar}
        simp only [Finset.card_singleton] at this
        omega)
    have hle := (Finset.card_le_card hsub).trans hle3
    omega
  have hsupp1 : ∀ x : F2, !(maskOf5 i0 i1 i2 i3 i4).testBit (natOfF2 x) = true → ψ1 x = 0 := by
    intro x hbit
    by_contra hne
    have htrue : (maskOf5 i0 i1 i2 i3 i4).testBit (natOfF2 x) = true := by
      by_cases hlt10 : natOfF2 x < 10
      · exact testBit_maskOf5_lt10 i0 i1 i2 i3 i4 (natOfF2 x) hlt10
      · have hlt25 : natOfF2 x < 25 := natOfF2_lt x
        have hn_mem : natOfF2 x - 10 ∈ S15 := by
          simp only [S15, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
          rw [hadd, f2OfNat_natOfF2]; exact hne
        have hcases := (hmem_xs (natOfF2 x - 10)).mp hn_mem
        exact testBit_maskOf5_mem i0 i1 i2 i3 i4 (natOfF2 x) (by
          rcases hcases with hc | hc | hc | hc | hc <;> omega)
    rw [htrue] at hbit; cases hbit
  have hwit := checkWit5_all i0 i1 i2 i3 i4 h01 h12 h23 h34 hi4_lt
  unfold checkWit5 at hwit
  have hbeq_false : (i0 / 5 == i4 / 5) = false := beq_false_of_ne hnot_same_row
  rw [if_neg (by rw [hbeq_false]; decide)] at hwit
  dsimp only at hwit
  set key := (1 <<< i0) + (1 <<< i1) + (1 <<< i2) + (1 <<< i3) + (1 <<< i4)
  set w := getW witRoot key
  have hw_ne : w ≠ 0 := by
    intro hw0; rw [hw0] at hwit; cases hwit
  have hw_beq : (w == 0) = false := beq_false_of_ne hw_ne
  rw [if_neg (by rw [hw_beq]; decide)] at hwit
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
  set b := g4 % 5
  set a' := g4 / 5
  set det := (a' * d + 25 - b * c) % 5
  have hguard : (det == 0 || decide (k ≥ 26) || decide (a' ≥ 5)) = false := by
    by_contra h
    have ht : (det == 0 || decide (k ≥ 26) || decide (a' ≥ 5)) = true := by
      cases hval : (det == 0 || decide (k ≥ 26) || decide (a' ≥ 5))
      · exact absurd hval h
      · rfl
    rw [if_pos ht] at hwit; cases hwit
  rw [if_neg (by rw [hguard]; decide)] at hwit
  unfold check25 at hwit
  have hdet_nat : det ≠ 0 := by
    intro h0; simp [h0] at hguard
  have hk26 : k < 26 := by
    by_contra hge
    have : decide (k ≥ 26) = true := decide_eq_true (by omega)
    simp [this] at hguard
  have ha5 : a' < 5 := by
    by_contra hge
    have : decide (a' ≥ 5) = true := decide_eq_true (by omega)
    simp [this] at hguard
  have hdet2 : (a' : ZMod 5) * (d : ZMod 5) - (b : ZMod 5) * (c : ZMod 5) ≠ 0 :=
    det_nat_ne_zero a' b c d ha5 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) hdet_nat
  let ψ2 : F2 → ℂ := fun x =>
    ψ1 (affMap (a' : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x)
  have hψ2_norm : IsNormalized ψ2 :=
    isNormalized_comp_aff ψ1 hψ1_norm (a' : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) hdet2
  have hψ2_pur : purity ψ2 = purity ψ := by
    rw [← hψ1_pur]
    exact purity_comp_aff ψ1 (a' : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) hdet2
  let cm := canonMasks.getD k 0
  have hsupp2 : ∀ x : F2, !cm.testBit (5 * (x 0).val + (x 1).val) = true → ψ2 x = 0 := by
    intro x hx
    apply hsupp1
    rw [natOfF2_affMap_nat]
    exact check25_go_spec a' b c d tx ty cm (maskOf5 i0 i1 i2 i3 i4) 25 hwit (natOfF2 x) (natOfF2_lt x) hx
  rw [← hψ2_pur]
  rcases canonMasks_mem_groups k hk26 with hm | hm | hm | hm
  · exact h1 ψ2 hψ2_norm ⟨cm, hm, hsupp2⟩
  · exact h2 ψ2 hψ2_norm ⟨cm, hm, hsupp2⟩
  · exact h3 ψ2 hψ2_norm ⟨cm, hm, hsupp2⟩
  · exact h4 ψ2 hψ2_norm ⟨cm, hm, hsupp2⟩

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
