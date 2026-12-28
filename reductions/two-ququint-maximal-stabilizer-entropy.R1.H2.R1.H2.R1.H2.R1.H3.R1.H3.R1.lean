import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @derek1403, @justinehler
-- Affine-orbit classification of all 104 uniq5 orbits (|supp psi| = 15, unique 5-point affine line,
-- >= 4 occupied lines in every direction). Maps the unique 5-line to x 0 = 0, then splits on the
-- row-count partition of rows 1..4 (sum = 10, max <= 4) into three cases:
--   Case A (exists a 4-line): 20-element stabilizer -> 89 canonical witnesses;
--   Case B (partition (3,3,3,1)): normalized directly -> 18 witnesses;
--   Case C (partition (3,3,2,2)): 10-element stabilizer -> 37 canonical witnesses.
-- Total: 144 verified AGL(2,5) witnesses mapping into 104 canonical H3 masks (26, 26, 26, 26).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x001bdff, 0x001beff, 0x001bfdf, 0x001bfef, 0x001bffb, 0x001bffd, 0x001fdef, 0x001fdf7, 0x001fdfb, 0x0039dff, 0x0039f7f, 0x0039fbf, 0x0039fef, 0x0039ffb, 0x0039ffd, 0x003adff, 0x003aeff, 0x003afdf, 0x003afef, 0x003aff7, 0x003affb, 0x003bfe7, 0x003bfeb, 0x003bfed, 0x003bfee, 0x003bff3] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x003bff6, 0x010bfdf, 0x010bffe, 0x010f9ff, 0x010fbdf, 0x010fbfe, 0x011afdf, 0x011affe, 0x011baff, 0x011bbef, 0x011bdfe, 0x011bedf, 0x011beef, 0x011bef7, 0x011befb, 0x011befd, 0x011bf6f, 0x011bf7e, 0x011bfaf, 0x011bfbe, 0x011bfd7, 0x011bfdb, 0x011bfde, 0x011bfee, 0x011e7fe, 0x011e9ff] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011eb7f, 0x011ebef, 0x011ebf7, 0x011ebfb, 0x011eddf, 0x011edef, 0x011edf7, 0x011edfb, 0x011edfd, 0x011eeef, 0x011eef7, 0x011eefd, 0x011ef5f, 0x011ef6f, 0x011ef7d, 0x011efaf, 0x011efb7, 0x011efbb, 0x011efbd, 0x011eff6, 0x011effa, 0x011effc, 0x011f5ef, 0x011f6df, 0x011f6ef, 0x011f6f7] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011f6fb, 0x011f6fd, 0x011fcfe, 0x011fdee, 0x011febe, 0x011fecf, 0x011fedb, 0x011fef6, 0x011fefa, 0x011fefc, 0x0139f7e, 0x0139fbe, 0x013addf, 0x013aedf, 0x013af7d, 0x013afaf, 0x013afb7, 0x013b5fe, 0x013b6fb, 0x013b6fd, 0x013b7be, 0x013b9fe, 0x013bf7a, 0x013bfb6, 0x013dfce, 0x013dfd3] : List Nat),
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

private def g1Masks : List Nat := [0x001bdff, 0x001beff, 0x001bfdf, 0x001bfef, 0x001bffb, 0x001bffd, 0x001fdef, 0x001fdf7, 0x001fdfb, 0x0039dff, 0x0039f7f, 0x0039fbf, 0x0039fef, 0x0039ffb, 0x0039ffd, 0x003adff, 0x003aeff, 0x003afdf, 0x003afef, 0x003aff7, 0x003affb, 0x003bfe7, 0x003bfeb, 0x003bfed, 0x003bfee, 0x003bff3]
private def g2Masks : List Nat := [0x003bff6, 0x010bfdf, 0x010bffe, 0x010f9ff, 0x010fbdf, 0x010fbfe, 0x011afdf, 0x011affe, 0x011baff, 0x011bbef, 0x011bdfe, 0x011bedf, 0x011beef, 0x011bef7, 0x011befb, 0x011befd, 0x011bf6f, 0x011bf7e, 0x011bfaf, 0x011bfbe, 0x011bfd7, 0x011bfdb, 0x011bfde, 0x011bfee, 0x011e7fe, 0x011e9ff]
private def g3Masks : List Nat := [0x011eb7f, 0x011ebef, 0x011ebf7, 0x011ebfb, 0x011eddf, 0x011edef, 0x011edf7, 0x011edfb, 0x011edfd, 0x011eeef, 0x011eef7, 0x011eefd, 0x011ef5f, 0x011ef6f, 0x011ef7d, 0x011efaf, 0x011efb7, 0x011efbb, 0x011efbd, 0x011eff6, 0x011effa, 0x011effc, 0x011f5ef, 0x011f6df, 0x011f6ef, 0x011f6f7]
private def g4Masks : List Nat := [0x011f6fb, 0x011f6fd, 0x011fcfe, 0x011fdee, 0x011febe, 0x011fecf, 0x011fedb, 0x011fef6, 0x011fefa, 0x011fefc, 0x0139f7e, 0x0139fbe, 0x013addf, 0x013aedf, 0x013af7d, 0x013afaf, 0x013afb7, 0x013b5fe, 0x013b6fb, 0x013b6fd, 0x013b7be, 0x013b9fe, 0x013bf7a, 0x013bfb6, 0x013dfce, 0x013dfd3]

private def canonMasks : List Nat := g1Masks ++ g2Masks ++ g3Masks ++ g4Masks

private def witRootA : WTree := (WTree.N 3372 99262 (WTree.N 1258 156843 (WTree.N 490 807177 (WTree.N 237 476816 (WTree.N 123 435713 (WTree.N 119 477314 (WL 111 403203) WTree.L) (WTree.N 235 403218 (WL 231 413067) WTree.L)) (WTree.N 252 451340 (WTree.N 245 444945 (WL 238 476810) WTree.L) (WTree.N 485 839560 (WL 483 877959) WTree.L))) (WTree.N 1145 1983653 (WTree.N 1115 474142 (WTree.N 1086 403231 (WL 1071 403228) WTree.L) (WTree.N 1139 477347 (WL 1131 403233) WTree.L)) (WTree.N 1251 803921 (WTree.N 1227 467765 (WL 1146 118439) WTree.L) (WL 1257 810323)))) (WTree.N 3111 1678680 (WTree.N 1512 1254556 (WTree.N 1452 845781 (WTree.N 1445 122170 (WL 1421 445108) WTree.L) (WTree.N 1505 1203230 (WL 1481 839380) WTree.L)) (WTree.N 3099 1637000 (WTree.N 3087 1630471 (WL 1985 1203231) WTree.L) (WL 3101 1630473))) (WTree.N 3207 1630546 (WTree.N 3118 156840 (WTree.N 3117 1678678 (WL 3115 1678679) WTree.L) (WTree.N 3177 1983662 (WL 3161 1983665) WTree.L)) (WTree.N 3238 156841 (WTree.N 3237 122171 (WL 3235 1974362) WTree.L) (WL 3297 1277369))))) (WTree.N 7330 1623350 (WTree.N 7175 463769 (WTree.N 3621 285410 (WTree.N 3492 122172 (WTree.N 3432 1244838 (WL 3416 1769575) WTree.L) (WTree.N 3619 1958244 (WL 3552 1244802) WTree.L)) (WTree.N 3746 1213004 (WTree.N 3745 1277377 (WL 3681 147650) WTree.L) (WTree.N 3936 1244803 (WL 3808 1244801) WTree.L))) (WTree.N 7203 479946 (WTree.N 7182 405914 (WTree.N 7181 424983 (WL 7179 444699) WTree.L) (WTree.N 7189 428312 (WL 7187 453782) WTree.L)) (WTree.N 7256 1983664 (WTree.N 7206 463794 (WL 7205 460617) WTree.L) (WL 7329 1607074)))) (WTree.N 7872 1639189 (WTree.N 7713 1613491 (WTree.N 7520 1658388 (WTree.N 7460 1642808 (WL 7392 1613710) WTree.L) (WTree.N 7697 106047 (WL 7685 473416) WTree.L)) (WTree.N 7776 1677965 (WTree.N 7760 1607607 (WL 7716 1645988) WTree.L) (WL 7840 1642643))) (WTree.N 15394 473501 (WTree.N 15365 457092 (WTree.N 15363 447366 (WL 7968 1652367) WTree.L) (WTree.N 15393 1603869 (WL 15369 424965) WTree.L)) (WTree.N 15520 1610502 (WTree.N 15456 1661701 (WL 15432 454304) WTree.L) (WL 15648 1639300))))))
private def witRootB : WTree := (WTree.N 455 259651 (WTree.N 366 339787 (WTree.N 363 342622 (WTree.N 359 342573 (WL 231 310595) WTree.L) (WL 365 1629020)) (WTree.N 437 1651676 (WTree.N 435 393675 (WL 423 390829) WTree.L) (WL 438 390878))) (WTree.N 825 1505967 (WTree.N 813 268998 (WTree.N 693 208590 (WL 621 1629019) WTree.L) (WL 821 317254)) (WTree.N 845 198478 (WL 828 1515823) (WL 917 1651675))))
private def witRootC : WTree := (WTree.N 7621 256061 (WTree.N 5831 304335 (WTree.N 5575 256064 (WTree.N 3533 227781 (WTree.N 3502 307781 (WL 3452 964581) WTree.L) (WL 3979 1445221)) (WTree.N 5582 1458022 (WTree.N 5581 987491 (WL 5579 1458019) WTree.L) (WL 5750 974312))) (WTree.N 7501 1458009 (WTree.N 5838 211535 (WTree.N 5837 987494 (WL 5835 195648) WTree.L) (WL 7373 1457964)) (WTree.N 7563 1458016 (WL 7559 256071) (WL 7590 256068)))) (WTree.N 11578 208042 (WTree.N 11388 342596 (WTree.N 7769 342749 (WTree.N 7628 109383 (WL 7625 342698) WTree.L) (WL 7881 510041)) (WTree.N 11566 192205 (WTree.N 11500 554796 (WL 11469 124880) WTree.L) (WL 11574 364861))) (WTree.N 11692 349407 (WTree.N 11636 275677 (WTree.N 11628 192208 (WL 11580 198497) WTree.L) (WL 11661 227807)) (WTree.N 11721 390989 (WL 11717 336097) (WL 11724 493920)))))

private def otherLineMasks : List Nat := [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 2236929, 4472866, 8913988, 16812168, 1118480, 8470657, 2625576, 16909570, 4235344, 1313284, 4720897, 16850980, 2360464, 8425986, 1196104, 17043521, 8521776, 4261384, 2146564, 1581186]
private def dirLineMasks : List (List Nat) := [[31, 992, 31744, 1015808, 32505856], [1082401, 2164802, 4329604, 8659208, 17318416], [2236929, 4472866, 8913988, 16812168, 1118480], [8470657, 2625576, 16909570, 4235344, 1313284], [4720897, 16850980, 2360464, 8425986, 1196104], [17043521, 8521776, 4261384, 2146564, 1581186]]

private def invZ5 (s : Nat) : ZMod 5 :=
  match s with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4

private def popN (n m : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (if m.testBit k then acc + 1 else acc)
  go n 0

private def isUniq5 (M : Nat) : Bool :=
  (otherLineMasks.all fun lm => (M &&& lm) != lm) &&
  (dirLineMasks.all fun grp =>
    (grp.foldl (fun c lm => if (M &&& lm) == 0 then c + 1 else c) 0) < 2)

private def minStab (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if a.1 ≤ b.1 then a else b

private def stabMapA (d c m15 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      let acc' :=
        if m15.testBit i then
          let x := 2 + i / 5
          let y := i % 5
          let ny := (d * y + c * (x - 1)) % 5
          acc ||| (1 <<< ((x - 2) * 5 + ny))
        else acc
      go i acc'
  go 15 0

private def bestStabA (f : Nat → Nat → Nat) : Nat × Nat × Nat :=
  (minStab (minStab (minStab (minStab (f 1 0, 1, 0) (f 1 1, 1, 1)) (minStab (f 1 2, 1, 2) (minStab (f 1 3, 1, 3) (f 1 4, 1, 4)))) (minStab (minStab (f 2 0, 2, 0) (f 2 1, 2, 1)) (minStab (f 2 2, 2, 2) (minStab (f 2 3, 2, 3) (f 2 4, 2, 4))))) (minStab (minStab (minStab (f 3 0, 3, 0) (f 3 1, 3, 1)) (minStab (f 3 2, 3, 2) (minStab (f 3 3, 3, 3) (f 3 4, 3, 4)))) (minStab (minStab (f 4 0, 4, 0) (f 4 1, 4, 1)) (minStab (f 4 2, 4, 2) (minStab (f 4 3, 4, 3) (f 4 4, 4, 4))))))

private def stabMapC (fl c m15 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      let acc' :=
        if m15.testBit i then
          let x := 2 + i / 5
          let y := i % 5
          let ny := ((if fl == 1 then 6 - y else y) + c * (x - 1)) % 5
          acc ||| (1 <<< ((x - 2) * 5 + ny))
        else acc
      go i acc'
  go 15 0

private def bestStabC (f : Nat → Nat → Nat) : Nat × Nat × Nat :=
  (minStab (minStab (minStab (f 0 0, 0, 0) (f 0 1, 0, 1)) (minStab (f 0 2, 0, 2) (minStab (f 0 3, 0, 3) (f 0 4, 0, 4)))) (minStab (minStab (f 1 0, 1, 0) (f 1 1, 1, 1)) (minStab (f 1 2, 1, 2) (minStab (f 1 3, 1, 3) (f 1 4, 1, 4)))))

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
    unfold check25.go at h; dsimp only at h
    by_cases hpn : p = n
    · subst hpn; rw [if_pos hcm] at h; split at h <;> first | assumption | cases h
    · have hrec : check25.go a b c d tx ty cm m n = true := by
        split at h
        · split at h <;> first | exact h | cases h
        · exact h
      exact check25_go_spec a b c d tx ty cm m n hrec p (by omega) hcm

private def checkEntry (base shift bm w : Nat) : Bool :=
  if w == 0 then false
  else
    let v := w - 1
    let k := v % 128
    let g := v / 128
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
    if det == 0 || k >= 104 || a >= 5 then false
    else
      let cm := canonMasks.getD k 0
      let M := base ||| (bm <<< shift)
      check25 a b c d tx ty cm M

private def checkWTree (base shift : Nat) : WTree → Bool
  | WTree.L => true
  | WTree.N k v l r => checkEntry base shift k v && checkWTree base shift l && checkWTree base shift r

private lemma checkWTree_getW (base shift : Nat) : ∀ t : WTree, checkWTree base shift t = true →
    ∀ x : Nat, getW t x ≠ 0 → checkEntry base shift x (getW t x) = true
  | WTree.L, _, _, hne => absurd rfl hne
  | WTree.N k v l r, ht, x, hne => by
    unfold checkWTree at ht; rw [Bool.and_eq_true, Bool.and_eq_true] at ht
    unfold getW at hne ⊢
    by_cases hxk : x = k
    · subst hxk; simp only [beq_self_eq_true, ↓reduceIte]; exact ht.1.1
    · have hbeq : (x == k) = false := beq_false_of_ne hxk
      rw [hbeq] at hne ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
      by_cases hlt : x < k
      · rw [if_pos hlt] at hne ⊢; exact checkWTree_getW base shift l ht.1.2 x hne
      · rw [if_neg hlt] at hne ⊢; exact checkWTree_getW base shift r ht.2 x hne

private lemma h_wtreeA_ok : checkWTree 0x3DF 10 witRootA = true := by decide
private lemma h_wtreeB_ok : checkWTree 0x703F 15 witRootB = true := by decide
private lemma h_wtreeC_ok : checkWTree 0x7F 10 witRootC = true := by decide

private def checkOneA (m15 : Nat) : Bool :=
  if popN 15 m15 != 6 then true
  else if !isUniq5 (0x3DF ||| (m15 <<< 10)) then true
  else getW witRootA (bestStabA (fun d c => stabMapA d c m15)).1 != 0

private def checkPow2A (lo : Nat) : Nat → Bool
  | 0 => checkOneA lo
  | d + 1 => checkPow2A lo d && checkPow2A (lo + 2 ^ d) d

private lemma checkPow2A_spec :
    ∀ d lo, checkPow2A lo d = true → ∀ k < 2 ^ d, checkOneA (lo + k) = true
  | 0, lo, h, k, hk => by have hk0 : k = 0 := (by omega); subst hk0; simpa [checkPow2A] using h
  | d + 1, lo, h, k, hk => by
    unfold checkPow2A at h; rw [Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2A_spec d lo h.1 k hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have heq : lo + k = (lo + 2 ^ d) + (k - 2 ^ d) := by omega
      rw [heq]; exact checkPow2A_spec d (lo + 2 ^ d) h.2 (k - 2 ^ d) (by omega)

private lemma h_chkA_0 : checkPow2A 0 10 = true := by decide
private lemma h_chkA_1 : checkPow2A 1024 10 = true := by decide
private lemma h_chkA_2 : checkPow2A 2048 10 = true := by decide
private lemma h_chkA_3 : checkPow2A 3072 10 = true := by decide
private lemma h_chkA_4 : checkPow2A 4096 10 = true := by decide
private lemma h_chkA_5 : checkPow2A 5120 10 = true := by decide
private lemma h_chkA_6 : checkPow2A 6144 10 = true := by decide
private lemma h_chkA_7 : checkPow2A 7168 10 = true := by decide
private lemma h_chkA_8 : checkPow2A 8192 10 = true := by decide
private lemma h_chkA_9 : checkPow2A 9216 10 = true := by decide
private lemma h_chkA_10 : checkPow2A 10240 10 = true := by decide
private lemma h_chkA_11 : checkPow2A 11264 10 = true := by decide
private lemma h_chkA_12 : checkPow2A 12288 10 = true := by decide
private lemma h_chkA_13 : checkPow2A 13312 10 = true := by decide
private lemma h_chkA_14 : checkPow2A 14336 10 = true := by decide
private lemma h_chkA_15 : checkPow2A 15360 10 = true := by decide
private lemma h_chkA_16 : checkPow2A 16384 10 = true := by decide
private lemma h_chkA_17 : checkPow2A 17408 10 = true := by decide
private lemma h_chkA_18 : checkPow2A 18432 10 = true := by decide
private lemma h_chkA_19 : checkPow2A 19456 10 = true := by decide
private lemma h_chkA_20 : checkPow2A 20480 10 = true := by decide
private lemma h_chkA_21 : checkPow2A 21504 10 = true := by decide
private lemma h_chkA_22 : checkPow2A 22528 10 = true := by decide
private lemma h_chkA_23 : checkPow2A 23552 10 = true := by decide
private lemma h_chkA_24 : checkPow2A 24576 10 = true := by decide
private lemma h_chkA_25 : checkPow2A 25600 10 = true := by decide
private lemma h_chkA_26 : checkPow2A 26624 10 = true := by decide
private lemma h_chkA_27 : checkPow2A 27648 10 = true := by decide
private lemma h_chkA_28 : checkPow2A 28672 10 = true := by decide
private lemma h_chkA_29 : checkPow2A 29696 10 = true := by decide
private lemma h_chkA_30 : checkPow2A 30720 10 = true := by decide
private lemma h_chkA_31 : checkPow2A 31744 10 = true := by decide

private lemma checkOneA_all (m15 : Nat) (hm : m15 < 32768) : checkOneA m15 = true := by
  have hq : m15 / 1024 < 32 := by omega
  have hr : m15 % 1024 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  have heq : m15 = 1024 * (m15 / 1024) + m15 % 1024 := (Nat.div_add_mod m15 1024).symm
  rw [heq]; set q := m15 / 1024
  interval_cases q
  · exact checkPow2A_spec 10 0 h_chkA_0 _ hr
  · exact checkPow2A_spec 10 1024 h_chkA_1 _ hr
  · exact checkPow2A_spec 10 2048 h_chkA_2 _ hr
  · exact checkPow2A_spec 10 3072 h_chkA_3 _ hr
  · exact checkPow2A_spec 10 4096 h_chkA_4 _ hr
  · exact checkPow2A_spec 10 5120 h_chkA_5 _ hr
  · exact checkPow2A_spec 10 6144 h_chkA_6 _ hr
  · exact checkPow2A_spec 10 7168 h_chkA_7 _ hr
  · exact checkPow2A_spec 10 8192 h_chkA_8 _ hr
  · exact checkPow2A_spec 10 9216 h_chkA_9 _ hr
  · exact checkPow2A_spec 10 10240 h_chkA_10 _ hr
  · exact checkPow2A_spec 10 11264 h_chkA_11 _ hr
  · exact checkPow2A_spec 10 12288 h_chkA_12 _ hr
  · exact checkPow2A_spec 10 13312 h_chkA_13 _ hr
  · exact checkPow2A_spec 10 14336 h_chkA_14 _ hr
  · exact checkPow2A_spec 10 15360 h_chkA_15 _ hr
  · exact checkPow2A_spec 10 16384 h_chkA_16 _ hr
  · exact checkPow2A_spec 10 17408 h_chkA_17 _ hr
  · exact checkPow2A_spec 10 18432 h_chkA_18 _ hr
  · exact checkPow2A_spec 10 19456 h_chkA_19 _ hr
  · exact checkPow2A_spec 10 20480 h_chkA_20 _ hr
  · exact checkPow2A_spec 10 21504 h_chkA_21 _ hr
  · exact checkPow2A_spec 10 22528 h_chkA_22 _ hr
  · exact checkPow2A_spec 10 23552 h_chkA_23 _ hr
  · exact checkPow2A_spec 10 24576 h_chkA_24 _ hr
  · exact checkPow2A_spec 10 25600 h_chkA_25 _ hr
  · exact checkPow2A_spec 10 26624 h_chkA_26 _ hr
  · exact checkPow2A_spec 10 27648 h_chkA_27 _ hr
  · exact checkPow2A_spec 10 28672 h_chkA_28 _ hr
  · exact checkPow2A_spec 10 29696 h_chkA_29 _ hr
  · exact checkPow2A_spec 10 30720 h_chkA_30 _ hr
  · exact checkPow2A_spec 10 31744 h_chkA_31 _ hr

private lemma checkOneA_imp (m15 : Nat) (h1 : checkOneA m15 = true)
    (h2 : popN 15 m15 = 6) (h3 : isUniq5 (0x3DF ||| (m15 <<< 10)) = true) :
    getW witRootA (bestStabA (fun d c => stabMapA d c m15)).1 ≠ 0 := by
  unfold checkOneA at h1; rw [h2, h3] at h1
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at h1
  intro hw0; rw [hw0] at h1; cases h1

private def checkOneB (m10 : Nat) : Bool :=
  if popN 5 (m10 &&& 31) != 3 || popN 5 (m10 >>> 5) != 3 then true
  else if !isUniq5 (0x703F ||| (m10 <<< 15)) then true
  else getW witRootB m10 != 0

private def checkPow2B (lo : Nat) : Nat → Bool
  | 0 => checkOneB lo
  | d + 1 => checkPow2B lo d && checkPow2B (lo + 2 ^ d) d

private lemma checkPow2B_spec :
    ∀ d lo, checkPow2B lo d = true → ∀ k < 2 ^ d, checkOneB (lo + k) = true
  | 0, lo, h, k, hk => by have hk0 : k = 0 := (by omega); subst hk0; simpa [checkPow2B] using h
  | d + 1, lo, h, k, hk => by
    unfold checkPow2B at h; rw [Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2B_spec d lo h.1 k hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have heq : lo + k = (lo + 2 ^ d) + (k - 2 ^ d) := by omega
      rw [heq]; exact checkPow2B_spec d (lo + 2 ^ d) h.2 (k - 2 ^ d) (by omega)

private lemma h_chkB : checkPow2B 0 10 = true := by decide

private lemma checkOneB_imp (m10 : Nat) (hm : m10 < 1024)
    (h2 : popN 5 (m10 &&& 31) = 3) (h3 : popN 5 (m10 >>> 5) = 3)
    (h4 : isUniq5 (0x703F ||| (m10 <<< 15)) = true) :
    getW witRootB m10 ≠ 0 := by
  have h1 : checkOneB m10 = true := by simpa using checkPow2B_spec 10 0 h_chkB m10 hm
  unfold checkOneB at h1; rw [h2, h3, h4] at h1
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at h1
  intro hw0; rw [hw0] at h1; cases h1

private def checkOneC (m15 : Nat) : Bool :=
  if popN 15 m15 != 8 then true
  else
    let r2 := popN 5 (m15 &&& 31)
    let r3 := popN 5 ((m15 >>> 5) &&& 31)
    let r4 := popN 5 (m15 >>> 10)
    if r2 < 2 || r2 > 3 || r3 < 2 || r3 > 3 || r4 < 2 || r4 > 3 then true
    else if !isUniq5 (0x7F ||| (m15 <<< 10)) then true
    else getW witRootC (bestStabC (fun fl c => stabMapC fl c m15)).1 != 0

private def checkPow2C (lo : Nat) : Nat → Bool
  | 0 => checkOneC lo
  | d + 1 => checkPow2C lo d && checkPow2C (lo + 2 ^ d) d

private lemma checkPow2C_spec :
    ∀ d lo, checkPow2C lo d = true → ∀ k < 2 ^ d, checkOneC (lo + k) = true
  | 0, lo, h, k, hk => by have hk0 : k = 0 := (by omega); subst hk0; simpa [checkPow2C] using h
  | d + 1, lo, h, k, hk => by
    unfold checkPow2C at h; rw [Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2C_spec d lo h.1 k hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have heq : lo + k = (lo + 2 ^ d) + (k - 2 ^ d) := by omega
      rw [heq]; exact checkPow2C_spec d (lo + 2 ^ d) h.2 (k - 2 ^ d) (by omega)

private lemma h_chkC_0 : checkPow2C 0 10 = true := by decide
private lemma h_chkC_1 : checkPow2C 1024 10 = true := by decide
private lemma h_chkC_2 : checkPow2C 2048 10 = true := by decide
private lemma h_chkC_3 : checkPow2C 3072 10 = true := by decide
private lemma h_chkC_4 : checkPow2C 4096 10 = true := by decide
private lemma h_chkC_5 : checkPow2C 5120 10 = true := by decide
private lemma h_chkC_6 : checkPow2C 6144 10 = true := by decide
private lemma h_chkC_7 : checkPow2C 7168 10 = true := by decide
private lemma h_chkC_8 : checkPow2C 8192 10 = true := by decide
private lemma h_chkC_9 : checkPow2C 9216 10 = true := by decide
private lemma h_chkC_10 : checkPow2C 10240 10 = true := by decide
private lemma h_chkC_11 : checkPow2C 11264 10 = true := by decide
private lemma h_chkC_12 : checkPow2C 12288 10 = true := by decide
private lemma h_chkC_13 : checkPow2C 13312 10 = true := by decide
private lemma h_chkC_14 : checkPow2C 14336 10 = true := by decide
private lemma h_chkC_15 : checkPow2C 15360 10 = true := by decide
private lemma h_chkC_16 : checkPow2C 16384 10 = true := by decide
private lemma h_chkC_17 : checkPow2C 17408 10 = true := by decide
private lemma h_chkC_18 : checkPow2C 18432 10 = true := by decide
private lemma h_chkC_19 : checkPow2C 19456 10 = true := by decide
private lemma h_chkC_20 : checkPow2C 20480 10 = true := by decide
private lemma h_chkC_21 : checkPow2C 21504 10 = true := by decide
private lemma h_chkC_22 : checkPow2C 22528 10 = true := by decide
private lemma h_chkC_23 : checkPow2C 23552 10 = true := by decide
private lemma h_chkC_24 : checkPow2C 24576 10 = true := by decide
private lemma h_chkC_25 : checkPow2C 25600 10 = true := by decide
private lemma h_chkC_26 : checkPow2C 26624 10 = true := by decide
private lemma h_chkC_27 : checkPow2C 27648 10 = true := by decide
private lemma h_chkC_28 : checkPow2C 28672 10 = true := by decide
private lemma h_chkC_29 : checkPow2C 29696 10 = true := by decide
private lemma h_chkC_30 : checkPow2C 30720 10 = true := by decide
private lemma h_chkC_31 : checkPow2C 31744 10 = true := by decide

private lemma checkOneC_all (m15 : Nat) (hm : m15 < 32768) : checkOneC m15 = true := by
  have hq : m15 / 1024 < 32 := by omega
  have hr : m15 % 1024 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  have heq : m15 = 1024 * (m15 / 1024) + m15 % 1024 := (Nat.div_add_mod m15 1024).symm
  rw [heq]; set q := m15 / 1024
  interval_cases q
  · exact checkPow2C_spec 10 0 h_chkC_0 _ hr
  · exact checkPow2C_spec 10 1024 h_chkC_1 _ hr
  · exact checkPow2C_spec 10 2048 h_chkC_2 _ hr
  · exact checkPow2C_spec 10 3072 h_chkC_3 _ hr
  · exact checkPow2C_spec 10 4096 h_chkC_4 _ hr
  · exact checkPow2C_spec 10 5120 h_chkC_5 _ hr
  · exact checkPow2C_spec 10 6144 h_chkC_6 _ hr
  · exact checkPow2C_spec 10 7168 h_chkC_7 _ hr
  · exact checkPow2C_spec 10 8192 h_chkC_8 _ hr
  · exact checkPow2C_spec 10 9216 h_chkC_9 _ hr
  · exact checkPow2C_spec 10 10240 h_chkC_10 _ hr
  · exact checkPow2C_spec 10 11264 h_chkC_11 _ hr
  · exact checkPow2C_spec 10 12288 h_chkC_12 _ hr
  · exact checkPow2C_spec 10 13312 h_chkC_13 _ hr
  · exact checkPow2C_spec 10 14336 h_chkC_14 _ hr
  · exact checkPow2C_spec 10 15360 h_chkC_15 _ hr
  · exact checkPow2C_spec 10 16384 h_chkC_16 _ hr
  · exact checkPow2C_spec 10 17408 h_chkC_17 _ hr
  · exact checkPow2C_spec 10 18432 h_chkC_18 _ hr
  · exact checkPow2C_spec 10 19456 h_chkC_19 _ hr
  · exact checkPow2C_spec 10 20480 h_chkC_20 _ hr
  · exact checkPow2C_spec 10 21504 h_chkC_21 _ hr
  · exact checkPow2C_spec 10 22528 h_chkC_22 _ hr
  · exact checkPow2C_spec 10 23552 h_chkC_23 _ hr
  · exact checkPow2C_spec 10 24576 h_chkC_24 _ hr
  · exact checkPow2C_spec 10 25600 h_chkC_25 _ hr
  · exact checkPow2C_spec 10 26624 h_chkC_26 _ hr
  · exact checkPow2C_spec 10 27648 h_chkC_27 _ hr
  · exact checkPow2C_spec 10 28672 h_chkC_28 _ hr
  · exact checkPow2C_spec 10 29696 h_chkC_29 _ hr
  · exact checkPow2C_spec 10 30720 h_chkC_30 _ hr
  · exact checkPow2C_spec 10 31744 h_chkC_31 _ hr

private lemma checkOneC_imp (m15 : Nat) (h1 : checkOneC m15 = true)
    (h2 : popN 15 m15 = 8)
    (hr2 : 2 ≤ popN 5 (m15 &&& 31) ∧ popN 5 (m15 &&& 31) ≤ 3)
    (hr3 : 2 ≤ popN 5 ((m15 >>> 5) &&& 31) ∧ popN 5 ((m15 >>> 5) &&& 31) ≤ 3)
    (hr4 : 2 ≤ popN 5 (m15 >>> 10) ∧ popN 5 (m15 >>> 10) ≤ 3)
    (h3 : isUniq5 (0x7F ||| (m15 <<< 10)) = true) :
    getW witRootC (bestStabC (fun fl c => stabMapC fl c m15)).1 ≠ 0 := by
  unfold checkOneC at h1
  have hpop : (popN 15 m15 != 8) = false := by rw [h2]; decide
  have hcond : (decide (popN 5 (m15 &&& 31) < 2) || decide (popN 5 (m15 &&& 31) > 3) ||
      decide (popN 5 ((m15 >>> 5) &&& 31) < 2) || decide (popN 5 ((m15 >>> 5) &&& 31) > 3) ||
      decide (popN 5 (m15 >>> 10) < 2) || decide (popN 5 (m15 >>> 10) > 3)) = false := by
    have a1 : decide (popN 5 (m15 &&& 31) < 2) = false := decide_eq_false (by omega)
    have a2 : decide (popN 5 (m15 &&& 31) > 3) = false := decide_eq_false (by omega)
    have a3 : decide (popN 5 ((m15 >>> 5) &&& 31) < 2) = false := decide_eq_false (by omega)
    have a4 : decide (popN 5 ((m15 >>> 5) &&& 31) > 3) = false := decide_eq_false (by omega)
    have a5 : decide (popN 5 (m15 >>> 10) < 2) = false := decide_eq_false (by omega)
    have a6 : decide (popN 5 (m15 >>> 10) > 3) = false := decide_eq_false (by omega)
    rw [a1, a2, a3, a4, a5, a6]; rfl
  rw [hpop] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  change (if (decide (popN 5 (m15 &&& 31) < 2) || decide (popN 5 (m15 &&& 31) > 3) ||
      decide (popN 5 ((m15 >>> 5) &&& 31) < 2) || decide (popN 5 ((m15 >>> 5) &&& 31) > 3) ||
      decide (popN 5 (m15 >>> 10) < 2) || decide (popN 5 (m15 >>> 10) > 3)) = true then true
    else if (!isUniq5 (0x7F ||| (m15 <<< 10))) = true then true
    else (getW witRootC (bestStabC (fun fl c => stabMapC fl c m15)).1 != 0)) = true at h1
  rw [hcond, h3] at h1; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at h1
  intro hw0; rw [hw0] at h1; cases h1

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
  rw [hx0, hx1]; unfold natOfF2 affMap pair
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

private lemma line5_transform (a b r0 : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    let v0 : ZMod 5 := if a ≠ 0 then a⁻¹ else 0
    let v1 : ZMod 5 := if a ≠ 0 then 0 else b⁻¹
    v0 * a - (-b) * v1 ≠ 0 ∧
    ∀ x : F2, a * (affMap v0 (-b) v1 a (r0 * v0) (r0 * v1) x) 0 +
      b * (affMap v0 (-b) v1 a (r0 * v0) (r0 * v1) x) 1 = x 0 + r0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hdot : a * (if a ≠ 0 then a⁻¹ else 0) + b * (if a ≠ 0 then 0 else b⁻¹) = 1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha); simp [ha, mul_inv_cancel₀ hb]
    · simp [ha]
  refine ⟨?_, fun x => ?_⟩
  · have heq : (if a ≠ 0 then a⁻¹ else 0) * a - -b * (if a ≠ 0 then 0 else b⁻¹) = 1 := by linear_combination hdot
    rw [heq]; exact one_ne_zero
  · change a * ((if a ≠ 0 then a⁻¹ else 0) * x 0 + -b * x 1 + r0 * (if a ≠ 0 then a⁻¹ else 0)) +
      b * ((if a ≠ 0 then 0 else b⁻¹) * x 0 + a * x 1 + r0 * (if a ≠ 0 then 0 else b⁻¹)) = x 0 + r0
    linear_combination (x 0 + r0) * hdot

private lemma aff_line_card (ψ : F2 → ℂ)
    (a0 b0 c0 d0 tx0 ty0 : ZMod 5) (hdet : a0 * d0 - b0 * c0 ≠ 0)
    (a b r : ZMod 5) :
    let di := (a0 * d0 - b0 * c0)⁻¹
    let a' := a * (d0 * di) + b * (-c0 * di)
    let b' := a * (-b0 * di) + b * (a0 * di)
    (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card =
    (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ a' * y 0 + b' * y 1 = r + a' * tx0 + b' * ty0).card := by
  classical
  dsimp only
  let e := affEquiv a0 b0 c0 d0 tx0 ty0 hdet
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let di := (a0 * d0 - b0 * c0)⁻¹
  let a' := a * (d0 * di) + b * (-c0 * di)
  let b' := a * (-b0 * di) + b * (a0 * di)
  have hinv : (a0 * d0 - b0 * c0) * di = 1 := mul_inv_cancel₀ hdet
  have hlin : ∀ x : F2, a' * (affMap a0 b0 c0 d0 tx0 ty0 x) 0 + b' * (affMap a0 b0 c0 d0 tx0 ty0 x) 1 =
      r + a' * tx0 + b' * ty0 ↔ a * x 0 + b * x 1 = r := by
    intro x
    have heq : a' * (affMap a0 b0 c0 d0 tx0 ty0 x) 0 + b' * (affMap a0 b0 c0 d0 tx0 ty0 x) 1 -
        (r + a' * tx0 + b' * ty0) = a * x 0 + b * x 1 - r := by
      change a' * (a0 * x 0 + b0 * x 1 + tx0) + b' * (c0 * x 0 + d0 * x 1 + ty0) - (r + a' * tx0 + b' * ty0) = _
      dsimp only [a', b']; linear_combination (a * x 0 + b * x 1) * hinv
    constructor <;> intro hh <;> first | linear_combination hh - heq | linear_combination hh + heq
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact ⟨hx.1, (hlin x).mpr hx.2⟩
  · intro x _ y _ hxy; exact e.injective hxy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by change ψ (e (e.symm y)) ≠ 0; rw [e.apply_symm_apply]; exact hy.1, ?_⟩
    rw [← hlin (e.symm y)]
    change a' * (e (e.symm y)) 0 + b' * (e (e.symm y)) 1 = r + a' * tx0 + b' * ty0
    rw [e.apply_symm_apply]; exact hy.2

private lemma aff_dir_ne0 (a0 b0 c0 d0 a b : ZMod 5) (hdet : a0 * d0 - b0 * c0 ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    let di := (a0 * d0 - b0 * c0)⁻¹
    a * (d0 * di) + b * (-c0 * di) ≠ 0 ∨ a * (-b0 * di) + b * (a0 * di) ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  set di := (a0 * d0 - b0 * c0)⁻¹
  set a' := a * (d0 * di) + b * (-c0 * di)
  set b' := a * (-b0 * di) + b * (a0 * di)
  have hinv : (a0 * d0 - b0 * c0) * di = 1 := mul_inv_cancel₀ hdet
  by_contra h; push Not at h
  have ha0 : a = 0 := by
    have : a = a0 * a' + c0 * b' := by dsimp only [a', b']; linear_combination -a * hinv
    rw [this, h.1, h.2]; ring
  have hb0 : b = 0 := by
    have : b = b0 * a' + d0 * b' := by dsimp only [a', b']; linear_combination -b * hinv
    rw [this, h.1, h.2]; ring
  exact hab.elim (fun ha => ha ha0) (fun hb => hb hb0)

private lemma noEmpty2_comp_aff (ψ : F2 → ℂ)
    (hNoEmp : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card)
    (a0 b0 c0 d0 tx0 ty0 : ZMod 5) (hdet : a0 * d0 - b0 * c0 ≠ 0) :
    ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card := by
  classical
  intro a b hab
  let di := (a0 * d0 - b0 * c0)⁻¹
  let a' := a * (d0 * di) + b * (-c0 * di)
  let b' := a * (-b0 * di) + b * (a0 * di)
  have hab' : a' ≠ 0 ∨ b' ≠ 0 := aff_dir_ne0 a0 b0 c0 d0 a b hdet hab
  have hge := hNoEmp a' b' hab'
  have heq : (Finset.univ.filter fun r : ZMod 5 =>
      ∃ x : F2, ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card =
      (Finset.univ.filter fun r' : ZMod 5 => ∃ y : F2, ψ y ≠ 0 ∧ a' * y 0 + b' * y 1 = r').card := by
    refine Finset.card_bij (fun r _ => r + a' * tx0 + b' * ty0) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hpos : 0 < (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card := by
        rcases hr with ⟨x, hx⟩; exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩
      rw [aff_line_card ψ a0 b0 c0 d0 tx0 ty0 hdet a b r] at hpos
      rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact ⟨y, hy⟩
    · intro r1 _ r2 _ h; linear_combination h
    · intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      refine ⟨r' - a' * tx0 - b' * ty0, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos : 0 < (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ a' * y 0 + b' * y 1 = (r' - a' * tx0 - b' * ty0) + a' * tx0 + b' * ty0).card := by
        have hrr : (r' - a' * tx0 - b' * ty0) + a' * tx0 + b' * ty0 = r' := by ring
        rw [hrr]; rcases hr' with ⟨y, hy⟩; exact Finset.card_pos.mpr ⟨y, by simp [hy]⟩
      rw [← aff_line_card ψ a0 b0 c0 d0 tx0 ty0 hdet a b (r' - a' * tx0 - b' * ty0)] at hpos
      rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact ⟨x, hx⟩
  rw [heq]; exact hge

private lemma uniq5_comp_aff (ψ : F2 → ℂ)
    (hNoInt : ∀ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card ≤ 4)
    (hNoPar : ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4)
    (a0 b0 c0 d0 tx0 ty0 : ZMod 5) (hdet : a0 * d0 - b0 * c0 ≠ 0)
    (hrow0 : (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ x 0 = 0).card = 5) :
    ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4 := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro a b r hab hnot0
  let di := (a0 * d0 - b0 * c0)⁻¹
  let a1 := (1 : ZMod 5) * (d0 * di) + 0 * (-c0 * di)
  let b1 := (1 : ZMod 5) * (-b0 * di) + 0 * (a0 * di)
  let a2 := a * (d0 * di) + b * (-c0 * di)
  let b2 := a * (-b0 * di) + b * (a0 * di)
  have hab1 : a1 ≠ 0 ∨ b1 ≠ 0 := aff_dir_ne0 a0 b0 c0 d0 1 0 hdet (Or.inl one_ne_zero)
  have h5_1 : (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ a1 * y 0 + b1 * y 1 = 0 + a1 * tx0 + b1 * ty0).card = 5 := by
    rw [← aff_line_card ψ a0 b0 c0 d0 tx0 ty0 hdet 1 0 0]
    convert hrow0 using 2; ext x; simp
  have hinv : (a0 * d0 - b0 * c0) * di = 1 := mul_inv_cancel₀ hdet
  by_cases hb : b = 0
  · have ha0 : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    have hr0 : r ≠ 0 := fun hr => hnot0 ⟨hb, hr⟩
    have hset : (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r) =
        (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ 1 * x 0 + 0 * x 1 = a⁻¹ * r) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb, zero_mul, add_zero, one_mul]
      have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
      constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · have : a * (x 0 - a⁻¹ * r) = 0 := by linear_combination h2 - r * hai
        linear_combination (mul_eq_zero.mp this).resolve_left ha0
      · linear_combination a * h2 + r * hai
    rw [hset, aff_line_card ψ a0 b0 c0 d0 tx0 ty0 hdet 1 0 (a⁻¹ * r)]
    have hrne : a⁻¹ * r + a1 * tx0 + b1 * ty0 ≠ 0 + a1 * tx0 + b1 * ty0 := by
      intro h; have : a⁻¹ * r = 0 := by linear_combination h
      exact mul_ne_zero (inv_ne_zero ha0) hr0 this
    exact hNoPar a1 b1 _ _ hab1 hrne h5_1
  · rw [aff_line_card ψ a0 b0 c0 d0 tx0 ty0 hdet a b r]
    have hdet12 : a1 * b2 - b1 * a2 ≠ 0 := by
      have heq : a1 * b2 - b1 * a2 = b * di := by dsimp only [a1, b1, a2, b2]; linear_combination b * di * hinv
      rw [heq]; exact mul_ne_zero hb (inv_ne_zero hdet)
    exact hNoInt a1 b1 (0 + a1 * tx0 + b1 * ty0) a2 b2 (r + a2 * tx0 + b2 * ty0) hdet12 h5_1

private lemma uniq5_comp_fixrow0 (ψ : F2 → ℂ)
    (hU : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (a0 c0 d0 ty0 : ZMod 5) (ha0 : a0 ≠ 0) (hd0 : d0 ≠ 0) :
    ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ (affMap a0 0 c0 d0 0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4 := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdet : a0 * d0 - 0 * c0 ≠ 0 := by rw [zero_mul, sub_zero]; exact mul_ne_zero ha0 hd0
  intro a b r hab hnot0
  rw [aff_line_card ψ a0 0 c0 d0 0 ty0 hdet a b r]
  let di := (a0 * d0 - 0 * c0)⁻¹
  let a' := a * (d0 * di) + b * (-c0 * di)
  let b' := a * (-(0 : ZMod 5) * di) + b * (a0 * di)
  have hab' : a' ≠ 0 ∨ b' ≠ 0 := aff_dir_ne0 a0 0 c0 d0 a b hdet hab
  have hinv : (a0 * d0 - 0 * c0) * di = 1 := mul_inv_cancel₀ hdet
  have hnot0' : ¬(b' = 0 ∧ r + a' * 0 + b' * ty0 = 0) := by
    intro ⟨hb', hr'⟩
    have hb0 : b = 0 := by
      have heq : b' = b * (a0 * di) := by dsimp only [b']; ring
      rw [heq] at hb'
      exact (mul_eq_zero.mp hb').resolve_right (mul_ne_zero ha0 (inv_ne_zero hdet))
    have hr0 : r = 0 := by rw [mul_zero, add_zero, hb', zero_mul, add_zero] at hr'; exact hr'
    exact hnot0 ⟨hb0, hr0⟩
  exact hU a' b' (r + a' * 0 + b' * ty0) hab' hnot0'

private lemma popN_go_eq (m : Nat) :
    ∀ n acc, popN.go m n acc = acc + ((Finset.range n).filter fun i => m.testBit i = true).card
  | 0, acc => by simp [popN.go]
  | n + 1, acc => by
    unfold popN.go; rw [popN_go_eq m n, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

private lemma otherLineMasks_spec (lm : Nat) (hlm : lm ∈ otherLineMasks) :
    ∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ ¬(b = 0 ∧ r = 0) ∧
      ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by
  have hall : ∀ lm ∈ otherLineMasks,
      ∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ ¬(b = 0 ∧ r = 0) ∧
        ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by decide
  exact hall lm hlm

private lemma dirLineMasks_spec (grp : List Nat) (hgrp : grp ∈ dirLineMasks) :
    ∃ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ grp.Nodup ∧
      ∀ lm ∈ grp, ∃ r : ZMod 5, ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by
  have hall : ∀ grp ∈ dirLineMasks,
      ∃ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ grp.Nodup ∧
        ∀ lm ∈ grp, ∃ r : ZMod 5, ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by decide
  exact hall grp hgrp

private lemma dirLineMasks_distinct_r (grp : List Nat) (hgrp : grp ∈ dirLineMasks)
    (a b : ZMod 5) (lm1 lm2 : Nat) (h1 : lm1 ∈ grp) (h2 : lm2 ∈ grp) (hne : lm1 ≠ lm2)
    (r1 r2 : ZMod 5)
    (hr1 : ∀ x : F2, lm1.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r1)
    (hr2 : ∀ x : F2, lm2.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r2) :
    r1 ≠ r2 := by
  intro heq; subst heq
  have hbit : ∀ i < 25, lm1.testBit i = lm2.testBit i := by
    intro i hi
    have hx1 := hr1 (f2OfNat i); have hx2 := hr2 (f2OfNat i)
    rw [natOfF2_f2OfNat i hi] at hx1 hx2
    cases hb1 : lm1.testBit i <;> cases hb2 : lm2.testBit i <;> simp_all
  have hlt : ∀ g ∈ dirLineMasks, ∀ lm ∈ g, lm < 2 ^ 25 := by decide
  have h1lt := hlt grp hgrp lm1 h1; have h2lt := hlt grp hgrp lm2 h2
  apply hne; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 25
  · exact hbit i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1lt (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2lt (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma foldl_empty_ge2 (M : Nat) :
    ∀ (l : List Nat) (c : Nat), l.Nodup →
      2 ≤ l.foldl (fun acc lm => if (M &&& lm) == 0 then acc + 1 else acc) c →
      (c ≥ 2) ∨ (c = 1 ∧ ∃ lm ∈ l, (M &&& lm) = 0) ∨
      (∃ lm1 ∈ l, ∃ lm2 ∈ l, lm1 ≠ lm2 ∧ (M &&& lm1) = 0 ∧ (M &&& lm2) = 0)
  | [], c, _, h => Or.inl h
  | x :: xs, c, hnd, h => by
    rw [List.nodup_cons] at hnd; rw [List.foldl_cons] at h
    by_cases hx : (M &&& x) = 0
    · have hbx : ((M &&& x) == 0) = true := beq_iff_eq.mpr hx
      rw [hbx] at h; simp only [↓reduceIte] at h
      rcases foldl_empty_ge2 M xs (c + 1) hnd.2 h with hc | ⟨hc1, lm, hlm, hmlm⟩ | ⟨lm1, h1, lm2, h2, hne, hm1, hm2⟩
      · by_cases hc2 : c ≥ 2
        · exact Or.inl hc2
        · exact Or.inr (Or.inl ⟨by omega, x, List.mem_cons_self .., hx⟩)
      · exact Or.inr (Or.inr ⟨x, List.mem_cons_self .., lm, List.mem_cons_of_mem x hlm, fun heq => hnd.1 (heq ▸ hlm), hx, hmlm⟩)
      · exact Or.inr (Or.inr ⟨lm1, List.mem_cons_of_mem x h1, lm2, List.mem_cons_of_mem x h2, hne, hm1, hm2⟩)
    · have hbx : ((M &&& x) == 0) = false := beq_false_of_ne hx
      rw [hbx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases foldl_empty_ge2 M xs c hnd.2 h with hc | ⟨hc1, lm, hlm, hmlm⟩ | ⟨lm1, h1, lm2, h2, hne, hm1, hm2⟩
      · exact Or.inl hc
      · exact Or.inr (Or.inl ⟨hc1, lm, List.mem_cons_of_mem x hlm, hmlm⟩)
      · exact Or.inr (Or.inr ⟨lm1, List.mem_cons_of_mem x h1, lm2, List.mem_cons_of_mem x h2, hne, hm1, hm2⟩)

private lemma line_card_five (a b r : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r).card = 5 := by
  have hall : ∀ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) →
      (Finset.univ.filter fun x : F2 => a' * x 0 + b' * x 1 = r').card = 5 := by decide
  exact hall a b r hab

private lemma isUniq5_of_psi (ψ : F2 → ℂ) (M : Nat)
    (hM_iff : ∀ x : F2, M.testBit (natOfF2 x) = true ↔ ψ x ≠ 0)
    (hU : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (hNoEmp : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) :
    isUniq5 M = true := by
  classical
  unfold isUniq5; rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · intro lm hlm
    rcases otherLineMasks_spec lm hlm with ⟨la, lb, lr, hlab, hnot0, hiff⟩
    by_contra hne
    have hand : (M &&& lm) = lm := by rw [bne_iff_ne] at hne; exact of_not_not hne
    have hsub : (Finset.univ.filter fun x : F2 => la * x 0 + lb * x 1 = lr) ⊆
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = lr) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨(hM_iff x).mp ?_, hx⟩
      have h1 : lm.testBit (natOfF2 x) = true := (hiff x).mpr hx
      have h2 := congrArg (fun n => n.testBit (natOfF2 x)) hand
      rw [Nat.testBit_and, h1, Bool.and_true] at h2; exact h2
    have hge5 := Finset.card_le_card hsub
    rw [line_card_five la lb lr hlab] at hge5
    have hle4 := hU la lb lr hlab hnot0
    omega
  · intro grp hgrp
    rcases dirLineMasks_spec grp hgrp with ⟨la, lb, hlab, hnd, hmem⟩
    by_contra hge
    have hge2 : 2 ≤ grp.foldl (fun c lm => if (M &&& lm) == 0 then c + 1 else c) 0 := by
      have hlt : ¬(grp.foldl (fun c lm => if (M &&& lm) == 0 then c + 1 else c) 0 < 2) := by
        intro hlt; exact hge (decide_eq_true hlt)
      omega
    rcases foldl_empty_ge2 M grp 0 hnd hge2 with hc | ⟨hc1, _⟩ | ⟨lm1, hl1, lm2, hl2, hne, hm1, hm2⟩
    · omega
    · omega
    · rcases hmem lm1 hl1 with ⟨r1, hr1⟩
      rcases hmem lm2 hl2 with ⟨r2, hr2⟩
      have hr12 : r1 ≠ r2 := dirLineMasks_distinct_r grp hgrp la lb lm1 lm2 hl1 hl2 hne r1 r2 hr1 hr2
      have hnot_occ : ∀ lm r, (M &&& lm) = 0 →
          (∀ x : F2, lm.testBit (natOfF2 x) = true ↔ la * x 0 + lb * x 1 = r) →
          r ∉ (Finset.univ.filter fun r' : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = r') := by
        intro lm r hand hiff hrm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrm
        rcases hrm with ⟨x, hxne, hxeq⟩
        have h1 : lm.testBit (natOfF2 x) = true := (hiff x).mpr hxeq
        have h2 : M.testBit (natOfF2 x) = true := (hM_iff x).mpr hxne
        have h3 := congrArg (fun n => n.testBit (natOfF2 x)) hand
        rw [Nat.testBit_and, h1, h2] at h3; simp at h3
      have hsub : (Finset.univ.filter fun r' : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = r') ⊆
          (Finset.univ.erase r1).erase r2 := by
        intro r' hr'
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun heq => hnot_occ lm2 r2 hm2 hr2 (heq ▸ hr'),
                fun heq => hnot_occ lm1 r1 hm1 hr1 (heq ▸ hr'), Finset.mem_univ _⟩
      have hle3 : ((Finset.univ.erase r1).erase r2).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _)]
        have hc5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
        omega
      have hge4 := hNoEmp la lb hlab
      have hcard := Finset.card_le_card hsub
      omega

private lemma minStab_good {P : Nat × Nat × Nat → Prop} {a b : Nat × Nat × Nat}
    (ha : P a) (hb : P b) : P (minStab a b) := by
  unfold minStab; split_ifs <;> assumption

private lemma bestStabA_mem (f : Nat → Nat → Nat) :
    let res := bestStabA f
    1 ≤ res.2.1 ∧ res.2.1 ≤ 4 ∧ res.2.2 < 5 ∧ res.1 = f res.2.1 res.2.2 := by
  let good : Nat × Nat × Nat → Prop := fun acc =>
    1 ≤ acc.2.1 ∧ acc.2.1 ≤ 4 ∧ acc.2.2 < 5 ∧ acc.1 = f acc.2.1 acc.2.2
  have hleaf : ∀ d c, 1 ≤ d → d ≤ 4 → c < 5 → good (f d c, d, c) :=
    fun _ _ h1 h2 h3 => ⟨h1, h2, h3, rfl⟩
  change good (bestStabA f); unfold bestStabA
  repeat (first | apply minStab_good | exact hleaf _ _ (by decide) (by decide) (by decide))

private lemma bestStabC_mem (f : Nat → Nat → Nat) :
    let res := bestStabC f
    (res.2.1 = 0 ∨ res.2.1 = 1) ∧ res.2.2 < 5 ∧ res.1 = f res.2.1 res.2.2 := by
  let good : Nat × Nat × Nat → Prop := fun acc =>
    (acc.2.1 = 0 ∨ acc.2.1 = 1) ∧ acc.2.2 < 5 ∧ acc.1 = f acc.2.1 acc.2.2
  have hleaf : ∀ fl c, (fl = 0 ∨ fl = 1) → c < 5 → good (f fl c, fl, c) :=
    fun _ _ h1 h2 => ⟨h1, h2, rfl⟩
  change good (bestStabC f); unfold bestStabC
  repeat (first | apply minStab_good | exact hleaf _ _ (by decide) (by decide))

private lemma stabMapA_testBit (d c m15 i : Nat) (hi : i < 15) (hbit : m15.testBit i = true) :
    (stabMapA d c m15).testBit ((i / 5) * 5 + (d * (i % 5) + c * (1 + i / 5)) % 5) = true := by
  have hgo : ∀ k acc,
      (i < k → (stabMapA.go d c m15 k acc).testBit ((i / 5) * 5 + (d * (i % 5) + c * (1 + i / 5)) % 5) = true) ∧
      (acc.testBit ((i / 5) * 5 + (d * (i % 5) + c * (1 + i / 5)) % 5) = true →
       (stabMapA.go d c m15 k acc).testBit ((i / 5) * 5 + (d * (i % 5) + c * (1 + i / 5)) % 5) = true) := by
    intro k; induction k with
    | zero => intro acc; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => h⟩
    | succ j ih =>
      intro acc; unfold stabMapA.go
      have hpres : ∀ b, acc.testBit b = true →
          (if m15.testBit j = true then acc ||| 1 <<< ((2 + j / 5 - 2) * 5 + (d * (j % 5) + c * (2 + j / 5 - 1)) % 5) else acc).testBit b = true := by
        intro b hb; by_cases hbj : m15.testBit j = true
        · rw [if_pos hbj, Nat.testBit_or, hb, Bool.true_or]
        · rw [if_neg hbj]; exact hb
      refine ⟨fun hij => ?_, fun hb => (ih _).2 (hpres _ hb)⟩
      by_cases heq : i = j
      · subst heq; apply (ih _).2
        have he1 : 2 + i / 5 - 2 = i / 5 := by omega
        have he2 : 2 + i / 5 - 1 = 1 + i / 5 := by omega
        rw [if_pos hbit]; dsimp only
        rw [he1, he2, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true]
      · exact (ih _).1 (by omega)
  exact (hgo 15 0).1 hi

private lemma stabMapC_testBit (fl c m15 i : Nat) (hi : i < 15) (hbit : m15.testBit i = true) :
    (stabMapC fl c m15).testBit ((i / 5) * 5 + ((if fl == 1 then 6 - i % 5 else i % 5) + c * (1 + i / 5)) % 5) = true := by
  have hgo : ∀ k acc,
      (i < k → (stabMapC.go fl c m15 k acc).testBit ((i / 5) * 5 + ((if fl == 1 then 6 - i % 5 else i % 5) + c * (1 + i / 5)) % 5) = true) ∧
      (acc.testBit ((i / 5) * 5 + ((if fl == 1 then 6 - i % 5 else i % 5) + c * (1 + i / 5)) % 5) = true →
       (stabMapC.go fl c m15 k acc).testBit ((i / 5) * 5 + ((if fl == 1 then 6 - i % 5 else i % 5) + c * (1 + i / 5)) % 5) = true) := by
    intro k; induction k with
    | zero => intro acc; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => h⟩
    | succ j ih =>
      intro acc; unfold stabMapC.go
      have hpres : ∀ b, acc.testBit b = true →
          (if m15.testBit j = true then acc ||| 1 <<< ((2 + j / 5 - 2) * 5 + ((if fl == 1 then 6 - j % 5 else j % 5) + c * (2 + j / 5 - 1)) % 5) else acc).testBit b = true := by
        intro b hb; by_cases hbj : m15.testBit j = true
        · rw [if_pos hbj, Nat.testBit_or, hb, Bool.true_or]
        · rw [if_neg hbj]; exact hb
      refine ⟨fun hij => ?_, fun hb => (ih _).2 (hpres _ hb)⟩
      by_cases heq : i = j
      · subst heq; apply (ih _).2
        have he1 : 2 + i / 5 - 2 = i / 5 := by omega
        have he2 : 2 + i / 5 - 1 = 1 + i / 5 := by omega
        rw [if_pos hbit]; dsimp only
        rw [he1, he2, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true]
      · exact (ih _).1 (by omega)
  exact (hgo 15 0).1 hi

private lemma stabA_aff_inv (d c : Nat) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hc : c < 5) :
    let di : ZMod 5 := invZ5 d
    let sc : ZMod 5 := -(c : ZMod 5) * di
    let sty : ZMod 5 := (c : ZMod 5) * di
    (1 : ZMod 5) * di - 0 * sc ≠ 0 ∧
    ∀ p : Fin 25,
      let y := affMap 1 0 sc di 0 sty (f2OfNat p.val)
      let py := natOfF2 y
      (p.val < 10 → (0x3DF : Nat).testBit p.val = false → py = 5) ∧
      (10 ≤ p.val → 10 ≤ py ∧
        let i := py - 10
        (i / 5) * 5 + (d * (i % 5) + c * (1 + i / 5)) % 5 = p.val - 10) := by
  have hall : ∀ (d' : Fin 4) (c' : Fin 5) (p : Fin 25),
      let dv := d'.val + 1
      let cv := c'.val
      let di : ZMod 5 := invZ5 dv
      let sc : ZMod 5 := -(cv : ZMod 5) * di
      let sty : ZMod 5 := (cv : ZMod 5) * di
      (1 : ZMod 5) * di - 0 * sc ≠ 0 ∧
      let y := affMap 1 0 sc di 0 sty (f2OfNat p.val)
      let py := natOfF2 y
      (p.val < 10 → (0x3DF : Nat).testBit p.val = false → py = 5) ∧
      (10 ≤ p.val → 10 ≤ py ∧
        let i := py - 10
        (i / 5) * 5 + (dv * (i % 5) + cv * (1 + i / 5)) % 5 = p.val - 10) := by decide
  have hde : (d - 1) + 1 = d := by omega
  dsimp only
  refine ⟨?_, fun p => ?_⟩
  · have h := (hall ⟨d - 1, by omega⟩ ⟨c, hc⟩ ⟨0, by decide⟩).1
    dsimp only at h; rw [hde] at h; exact h
  · have h := (hall ⟨d - 1, by omega⟩ ⟨c, hc⟩ p).2
    dsimp only at h; rw [hde] at h; exact h

private lemma stabC_aff_inv (fl c : Nat) (hfl : fl = 0 ∨ fl = 1) (hc : c < 5) :
    let sc : ZMod 5 := if fl = 1 then (c : ZMod 5) else -(c : ZMod 5)
    let sd : ZMod 5 := if fl = 1 then 4 else 1
    let sty : ZMod 5 := if fl = 1 then 1 - (c : ZMod 5) else (c : ZMod 5)
    (1 : ZMod 5) * sd - 0 * sc ≠ 0 ∧
    ∀ p : Fin 25,
      let y := affMap 1 0 sc sd 0 sty (f2OfNat p.val)
      let py := natOfF2 y
      (p.val < 10 → (0x7F : Nat).testBit p.val = false → py = 7 ∨ py = 8 ∨ py = 9) ∧
      (10 ≤ p.val → 10 ≤ py ∧
        let i := py - 10
        (i / 5) * 5 + ((if fl == 1 then 6 - i % 5 else i % 5) + c * (1 + i / 5)) % 5 = p.val - 10) := by
  have hall0 : ∀ (c' : Fin 5) (p : Fin 25),
      let cv := c'.val
      (1 : ZMod 5) * 1 - 0 * (-(cv : ZMod 5)) ≠ 0 ∧
      let y := affMap 1 0 (-(cv : ZMod 5)) 1 0 (cv : ZMod 5) (f2OfNat p.val)
      let py := natOfF2 y
      (p.val < 10 → (0x7F : Nat).testBit p.val = false → py = 7 ∨ py = 8 ∨ py = 9) ∧
      (10 ≤ p.val → 10 ≤ py ∧
        let i := py - 10
        (i / 5) * 5 + (i % 5 + cv * (1 + i / 5)) % 5 = p.val - 10) := by decide
  have hall1 : ∀ (c' : Fin 5) (p : Fin 25),
      let cv := c'.val
      (1 : ZMod 5) * 4 - 0 * (cv : ZMod 5) ≠ 0 ∧
      let y := affMap 1 0 (cv : ZMod 5) 4 0 (1 - (cv : ZMod 5)) (f2OfNat p.val)
      let py := natOfF2 y
      (p.val < 10 → (0x7F : Nat).testBit p.val = false → py = 7 ∨ py = 8 ∨ py = 9) ∧
      (10 ≤ p.val → 10 ≤ py ∧
        let i := py - 10
        (i / 5) * 5 + (6 - i % 5 + cv * (1 + i / 5)) % 5 = p.val - 10) := by decide
  rcases hfl with rfl | rfl
  · dsimp only
    refine ⟨(hall0 ⟨c, hc⟩ ⟨0, by decide⟩).1, fun p => (hall0 ⟨c, hc⟩ p).2⟩
  · dsimp only
    refine ⟨(hall1 ⟨c, hc⟩ ⟨0, by decide⟩).1, fun p => (hall1 ⟨c, hc⟩ p).2⟩

private lemma g1_len : g1Masks.length = 26 := by decide
private lemma g2_len : g2Masks.length = 26 := by decide
private lemma g3_len : g3Masks.length = 26 := by decide
private lemma g4_len : g4Masks.length = 26 := by decide

private lemma canonMasks_len : canonMasks.length = 104 := by
  unfold canonMasks; simp only [List.length_append, g1_len, g2_len, g3_len, g4_len]

private lemma canonMasks_mem_groups (k : Nat) (hk : k < 104) :
    canonMasks.getD k 0 ∈ g1Masks ∨ canonMasks.getD k 0 ∈ g2Masks ∨
    canonMasks.getD k 0 ∈ g3Masks ∨ canonMasks.getD k 0 ∈ g4Masks := by
  have hk' : k < canonMasks.length := by rw [canonMasks_len]; exact hk
  have hmem : canonMasks.getD k 0 ∈ canonMasks := by
    rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
  unfold canonMasks at hmem
  rw [List.mem_append, List.mem_append, List.mem_append] at hmem
  rcases hmem with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma card_row_eq5 (r : ZMod 5) : (Finset.univ.filter fun x : F2 => x 0 = r).card = 5 := by
  have h : ∀ r' : ZMod 5, (Finset.univ.filter fun x : F2 => x 0 = r').card = 5 := by decide
  exact h r

private lemma zmod5_val_lt2_iff (t : ZMod 5) : t.val < 2 ↔ t = 0 ∨ t = 1 := by
  have h : ∀ u : ZMod 5, u.val < 2 ↔ u = 0 ∨ u = 1 := by decide
  exact h t

private lemma zmod5_val_lt3_iff (t : ZMod 5) : t.val < 3 ↔ t = 0 ∨ t = 1 ∨ t = 2 := by
  have h : ∀ u : ZMod 5, u.val < 3 ↔ u = 0 ∨ u = 1 ∨ u = 2 := by decide
  exact h t

private lemma testBit_3df_lt10 (p : Nat) (hp : p < 10) : (0x3DF : Nat).testBit p = true ↔ p ≠ 5 := by
  have h : ∀ q : Fin 10, (0x3DF : Nat).testBit q.val = true ↔ q.val ≠ 5 := by decide
  exact h ⟨p, hp⟩

private lemma testBit_3df_ge10 (p : Nat) (h1 : 10 ≤ p) (h2 : p < 25) : (0x3DF : Nat).testBit p = false := by
  have h : ∀ q : Fin 25, 10 ≤ q.val → (0x3DF : Nat).testBit q.val = false := by decide
  exact h ⟨p, h2⟩ h1

private lemma testBit_703f_lt15 (p : Nat) (hp : p < 15) :
    (0x703F : Nat).testBit p = true ↔ (p < 5 ∨ p = 5 ∨ (12 ≤ p ∧ p < 15)) := by
  have h : ∀ q : Fin 15, (0x703F : Nat).testBit q.val = true ↔ (q.val < 5 ∨ q.val = 5 ∨ (12 ≤ q.val ∧ q.val < 15)) := by decide
  exact h ⟨p, hp⟩

private lemma testBit_703f_ge15 (p : Nat) (h1 : 15 ≤ p) (h2 : p < 25) : (0x703F : Nat).testBit p = false := by
  have h : ∀ q : Fin 25, 15 ≤ q.val → (0x703F : Nat).testBit q.val = false := by decide
  exact h ⟨p, h2⟩ h1

private lemma testBit_7f_lt10 (p : Nat) (hp : p < 10) : (0x7F : Nat).testBit p = true ↔ p < 7 := by
  have h : ∀ q : Fin 10, (0x7F : Nat).testBit q.val = true ↔ q.val < 7 := by decide
  exact h ⟨p, hp⟩

private lemma testBit_7f_ge10 (p : Nat) (h1 : 10 ≤ p) (h2 : p < 25) : (0x7F : Nat).testBit p = false := by
  have h : ∀ q : Fin 25, 10 ≤ q.val → (0x7F : Nat).testBit q.val = false := by decide
  exact h ⟨p, h2⟩ h1

private lemma build_mask_props (n : Nat) (S : Finset Nat) (hS : ∀ i ∈ S, i < n) :
    let m := ((List.range n).filter fun i => decide (i ∈ S)).foldl (fun acc i => acc ||| (1 <<< i)) 0
    m < 2 ^ n ∧ (∀ i < n, m.testBit i = decide (i ∈ S)) ∧ popN n m = S.card := by
  have hfold_bit : ∀ (l : List Nat) (acc i : Nat),
      (l.foldl (fun a k => a ||| (1 <<< k)) acc).testBit i = (acc.testBit i || decide (i ∈ l)) := by
    intro l; induction l with
    | nil => intro acc i; simp
    | cons a xs ih =>
      intro acc i; rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia, Ne.symm hia]
  have hfold_lt : ∀ (l : List Nat) (acc : Nat), (∀ k ∈ l, k < n) → acc < 2 ^ n →
      l.foldl (fun a k => a ||| (1 <<< k)) acc < 2 ^ n := by
    intro l; induction l with
    | nil => intro acc _ ha; exact ha
    | cons a xs ih =>
      intro acc hl ha; rw [List.foldl_cons]
      refine ih _ (fun k hk => hl k (List.mem_cons_of_mem a hk)) ?_
      apply Nat.or_lt_two_pow ha; rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) (hl a (List.mem_cons_self ..))
  dsimp only
  set m := ((List.range n).filter fun i => decide (i ∈ S)).foldl (fun acc i => acc ||| (1 <<< i)) 0
  have hbit : ∀ i < n, m.testBit i = decide (i ∈ S) := by
    intro i hi; dsimp only [m]; rw [hfold_bit, Nat.zero_testBit, Bool.false_or]
    simp [List.mem_filter, List.mem_range, hi]
  have hlt : m < 2 ^ n := hfold_lt _ 0 (fun k hk => by simp [List.mem_filter, List.mem_range] at hk; exact hk.1)
    (Nat.one_le_two_pow)
  have hpop : popN n m = S.card := by
    unfold popN; rw [popN_go_eq, zero_add]
    have heq : ((Finset.range n).filter fun i => m.testBit i = true) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hi, hb⟩; rw [hbit i hi, decide_eq_true_eq] at hb; exact hb
      · intro hi; exact ⟨hS i hi, by rw [hbit i (hS i hi), decide_eq_true_eq]; exact hi⟩
    rw [heq]
  exact ⟨hlt, hbit, hpop⟩

private lemma reduce_h3_step1 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15)
    (hNoEmp : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card)
    (hNoInt : ∀ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card ≤ 4)
    (hNoPar : ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4)
    (hEx5 : ∃ a b r0 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5) :
    ∃ ψ1 : F2 → ℂ, IsNormalized ψ1 ∧ purity ψ1 = purity ψ ∧
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15 ∧
      (∀ x : F2, x 0 = 0 → ψ1 x ≠ 0) ∧
      (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
        (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) ∧
      (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
        4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) := by
  classical
  rcases hEx5 with ⟨a, b, r0, hab, hline0⟩
  let v0 : ZMod 5 := if a ≠ 0 then a⁻¹ else 0
  let v1 : ZMod 5 := if a ≠ 0 then 0 else b⁻¹
  have htr := line5_transform a b r0 hab
  have hdet1 : v0 * a - (-b) * v1 ≠ 0 := htr.1
  have hlin1 := htr.2
  let e1 : F2 ≃ F2 := affEquiv v0 (-b) v1 a (r0 * v0) (r0 * v1) hdet1
  let ψ1 : F2 → ℂ := fun x => ψ (e1 x)
  have hcard15_1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15 := by
    rw [← hcard15]
    refine Finset.card_bij (fun x _ => e1 x) (fun x hx => by simpa using hx) (fun _ _ _ _ h => e1.injective h)
      (fun y hy => ⟨e1.symm y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; change ψ (e1 (e1.symm y)) ≠ 0; rwa [e1.apply_symm_apply], e1.apply_symm_apply y⟩)
  have hrow0 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0).card = 5 := by
    refine Eq.trans ?_ hline0
    refine Finset.card_bij (fun x _ => e1 x) ?_ (fun _ _ _ _ h => e1.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by have h := hlin1 x; rw [hx.2, zero_add] at h; exact h⟩
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change ψ (e1 (e1.symm y)) ≠ 0; rw [e1.apply_symm_apply]; exact hy.1, ?_⟩
      have h := hlin1 (e1.symm y)
      change a * (e1 (e1.symm y)) 0 + b * (e1 (e1.symm y)) 1 = (e1.symm y) 0 + r0 at h
      rw [e1.apply_symm_apply, hy.2] at h; linear_combination -h
  have hrow0_all : ∀ x : F2, x 0 = 0 → ψ1 x ≠ 0 := by
    have hsub : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) ⊆ (Finset.univ.filter fun x : F2 => x 0 = 0) :=
      fun x hx => by simp_all
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_row_eq5 0, hrow0])
    intro x hx0
    have hm : x ∈ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) := by rw [heq]; simp [hx0]
    exact (Finset.mem_filter.mp hm).2.1
  exact ⟨ψ1, isNormalized_comp_aff ψ hψ _ _ _ _ _ _ hdet1, purity_comp_aff ψ _ _ _ _ _ _ hdet1,
    hcard15_1, hrow0_all, uniq5_comp_aff ψ hNoInt hNoPar _ _ _ _ _ _ hdet1 hrow0,
    noEmpty2_comp_aff ψ hNoEmp _ _ _ _ _ _ hdet1⟩

private lemma scale_row_to_1 (ψ1 : F2 → ℂ) (hψ1 : IsNormalized ψ1)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15)
    (hrow0 : ∀ x : F2, x 0 = 0 → ψ1 x ≠ 0)
    (hU : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (hNoEmp : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card)
    (r0 : ZMod 5) (hr0 : r0 ≠ 0) :
    let ψ2 : F2 → ℂ := fun x => ψ1 (affMap r0 0 0 1 0 0 x)
    IsNormalized ψ2 ∧ purity ψ2 = purity ψ1 ∧
    (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0).card = 15 ∧
    (∀ x : F2, x 0 = 0 → ψ2 x ≠ 0) ∧
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) ∧
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ2 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) ∧
    (∀ s : ZMod 5, (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = s).card =
      (Finset.univ.filter fun y : F2 => ψ1 y ≠ 0 ∧ y 0 = r0 * s).card) := by
  classical
  have hdet : r0 * 1 - 0 * 0 ≠ 0 := by simpa using hr0
  let e := affEquiv r0 0 0 1 0 0 hdet
  dsimp only
  refine ⟨isNormalized_comp_aff ψ1 hψ1 r0 0 0 1 0 0 hdet, purity_comp_aff ψ1 r0 0 0 1 0 0 hdet, ?_, ?_,
    uniq5_comp_fixrow0 ψ1 hU r0 0 1 0 hr0 (by decide), noEmpty2_comp_aff ψ1 hNoEmp r0 0 0 1 0 0 hdet, ?_⟩
  · rw [← hcard15]
    refine Finset.card_bij (fun x _ => e x) (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx) (fun _ _ _ _ h => e.injective h)
      (fun y hy => ⟨e.symm y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; change ψ1 (e (e.symm y)) ≠ 0; rwa [e.apply_symm_apply], e.apply_symm_apply y⟩)
  · intro x hx0; apply hrow0; change r0 * x 0 + 0 * x 1 + 0 = 0; rw [hx0]; ring
  · intro s
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by change r0 * x 0 + 0 * x 1 + 0 = r0 * s; rw [hx.2]; ring⟩
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change ψ1 (e (e.symm y)) ≠ 0; rw [e.apply_symm_apply]; exact hy.1, ?_⟩
      have h0 : r0 * (e.symm y) 0 = y 0 := by
        have := congrArg (fun u : F2 => u 0) (e.apply_symm_apply y)
        change r0 * (e.symm y) 0 + 0 * (e.symm y) 1 + 0 = y 0 at this; linear_combination this
      rw [hy.2] at h0
      have : r0 * ((e.symm y) 0 - s) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr0)

private lemma row_sum_10 (ψ1 : F2 → ℂ)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15)
    (hrow0 : ∀ x : F2, x 0 = 0 → ψ1 x ≠ 0) :
    (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 1).card +
    (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 2).card +
    (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 3).card +
    (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 4).card = 10 := by
  classical
  let S := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hbu : S = Finset.univ.biUnion (fun r : ZMod 5 => S.filter fun x => x 0 = r) := by ext x; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 5))) (fun r : ZMod 5 => S.filter fun x => x 0 = r) := by
    intro r1 _ r2 _ hne; change Disjoint _ _; rw [Finset.disjoint_filter]; intro x _ h1 h2; exact hne (h1.symm.trans h2)
  have hsum := Finset.card_biUnion hdisj
  rw [← hbu, hcard15] at hsum
  have hsum5 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0).card +
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 1).card +
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 2).card +
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 3).card +
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 4).card = 15 := by
    have heq : ∀ r : ZMod 5, (S.filter fun x => x 0 = r).card = (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card := by
      intro r; congr 1; ext x; simp [S]
    have h5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [h5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        heq 0, heq 1, heq 2, heq 3, heq 4] at hsum
    omega
  have hc0 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0).card = 5 := by
    have heq : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) = (Finset.univ.filter fun x : F2 => x 0 = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]; exact hrow0 x
    rw [heq, card_row_eq5 0]
  omega

private lemma reduce_h3_caseA (ψ1 : F2 → ℂ) (hψ1 : IsNormalized ψ1)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15)
    (hrow0 : ∀ x : F2, x 0 = 0 → ψ1 x ≠ 0)
    (hU : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (hNoEmp : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card)
    (r0 : ZMod 5) (hr0 : r0 ≠ 0)
    (hc4 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r0).card = 4) :
    ∃ ψ3 : F2 → ℂ, IsNormalized ψ3 ∧ purity ψ3 = purity ψ1 ∧
      ∃ bm : Nat, checkEntry 0x3DF 10 bm (getW witRootA bm) = true ∧
        ∀ x : F2, (!(0x3DF ||| (bm <<< 10)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
  classical
  have hsc := scale_row_to_1 ψ1 hψ1 hcard15 hrow0 hU hNoEmp r0 hr0
  set ψ2 : F2 → ℂ := fun x => ψ1 (affMap r0 0 0 1 0 0 x)
  have hrow1 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1).card = 4 := by
    have := hsc.2.2.2.2.2.2 1; rw [mul_one, hc4] at this; exact this
  have hmiss : ∃ y0 : ZMod 5, ψ2 (pair 1 y0) = 0 := by
    by_contra hall; push Not at hall
    have heq : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1) = (Finset.univ.filter fun x : F2 => x 0 = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hx0; rw [← pair_eta x, hx0]; exact hall (x 1)
    rw [heq, card_row_eq5 1] at hrow1; omega
  rcases hmiss with ⟨y0, hy0⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
  let e2 := affEquiv 1 0 0 1 0 y0 hdet2
  let ψ2' : F2 → ℂ := fun x => ψ2 (e2 x)
  have hψ2'_norm : IsNormalized ψ2' := isNormalized_comp_aff ψ2 hsc.1 1 0 0 1 0 y0 hdet2
  have hψ2'_pur : purity ψ2' = purity ψ1 := (purity_comp_aff ψ2 1 0 0 1 0 y0 hdet2).trans hsc.2.1
  have hψ2'_U := uniq5_comp_fixrow0 ψ2 hsc.2.2.2.2.1 1 0 1 y0 (by decide) (by decide)
  have hψ2'_NE := noEmpty2_comp_aff ψ2 hsc.2.2.2.2.2.1 1 0 0 1 0 y0 hdet2
  have hψ2'_10 : ψ2' (pair 1 0) = 0 := by
    change ψ2 (affMap 1 0 0 1 0 y0 (pair 1 0)) = 0
    have h : affMap 1 0 0 1 0 y0 (pair 1 0) = pair 1 y0 := by funext i; fin_cases i <;> simp [affMap, pair]
    rw [h]; exact hy0
  have hψ2'_row0 : ∀ x : F2, x 0 = 0 → ψ2' x ≠ 0 := by
    intro x hx0; apply hsc.2.2.2.1; change 1 * x 0 + 0 * x 1 + 0 = 0; rw [hx0]; ring
  have hψ2'_card : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0).card = 15 := by
    rw [← hsc.2.2.1]
    refine Finset.card_bij (fun x _ => e2 x) (fun x hx => by simpa using hx) (fun _ _ _ _ h => e2.injective h)
      (fun y hy => ⟨e2.symm y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; change ψ2 (e2 (e2.symm y)) ≠ 0; rwa [e2.apply_symm_apply], e2.apply_symm_apply y⟩)
  have hψ2'_row1 : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1).card = 4 := by
    refine Eq.trans ?_ hrow1
    refine Finset.card_bij (fun x _ => e2 x) ?_ (fun _ _ _ _ h => e2.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by change 1 * x 0 + 0 * x 1 + 0 = 1; rw [hx.2]; ring⟩
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e2.symm y, ?_, e2.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change ψ2 (e2 (e2.symm y)) ≠ 0; rw [e2.apply_symm_apply]; exact hy.1, ?_⟩
      have h0 : (e2 (e2.symm y)) 0 = (e2.symm y) 0 := by change 1 * (e2.symm y) 0 + 0 * (e2.symm y) 1 + 0 = _; ring
      rw [e2.apply_symm_apply, hy.2] at h0; exact h0.symm
  have hrow1_ne : ∀ x : F2, x 0 = 1 → x 1 ≠ 0 → ψ2' x ≠ 0 := by
    have hsub : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1) ⊆
        (Finset.univ.filter fun x : F2 => x 0 = 1 ∧ x 1 ≠ 0) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, fun hx1 => hx.1 (by rw [← pair_eta x, hx.2, hx1]; exact hψ2'_10)⟩
    have hc : (Finset.univ.filter fun x : F2 => x 0 = 1 ∧ x 1 ≠ 0).card = 4 := by decide
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx0 hx1
    have hm : x ∈ (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1) := by rw [heq]; simp [hx0, hx1]
    exact (Finset.mem_filter.mp hm).2.1
  let S15 : Finset Nat := (Finset.range 15).filter fun n => ψ2' (f2OfNat (10 + n)) ≠ 0
  have hS15_card : S15.card = 6 := by
    have hsum10 := row_sum_10 ψ2' hψ2'_card hψ2'_row0
    have hhi : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ 2 ≤ (x 0).val).card = 6 := by
      have hdisj : Disjoint (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2)
          (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ 2 ≤ (x 0).val) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hun : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2) ∪
          (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ 2 ≤ (x 0).val) =
          (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (x 0).val < 2
        · have hge : ¬(2 ≤ (x 0).val) := by omega
          simp [h, hge]
        · have hge : 2 ≤ (x 0).val := by omega
          simp [h, hge]
      have hlow : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2).card = 9 := by
        have hd : Disjoint (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0)
            (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1) := by
          rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1.2] at h2; exact absurd h2.2 (by decide)
        have hu : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0) ∪
            (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1) =
            (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; rw [zmod5_val_lt2_iff]; tauto
        have hc0 : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0).card = 5 := by
          have heq : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0) = (Finset.univ.filter fun x : F2 => x 0 = 0) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]; exact hψ2'_row0 x
          rw [heq, card_row_eq5 0]
        have := Finset.card_union_of_disjoint hd; rw [hu, hc0, hψ2'_row1] at this; omega
      have := Finset.card_union_of_disjoint hdisj; rw [hun, hψ2'_card, hlow] at this; omega
    rw [← hhi]
    refine Finset.card_bij (fun n _ => f2OfNat (10 + n)) ?_ ?_ ?_
    · intro n hn; simp only [S15, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnat := natOfF2_f2OfNat (10 + n) (by omega); unfold natOfF2 at hnat
      have h1lt : (f2OfNat (10 + n) 1).val < 5 := ZMod.val_lt _; exact ⟨hn.2, by omega⟩
    · intro n1 h1 n2 h2 heq
      simp only [S15, Finset.mem_filter, Finset.mem_range] at h1 h2
      have := natOfF2_f2OfNat (10 + n1) (by omega); have := natOfF2_f2OfNat (10 + n2) (by omega); rw [heq] at *; omega
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hlt25 := natOfF2_lt x; have hge10 : 10 ≤ natOfF2 x := by unfold natOfF2; omega
      have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
      refine ⟨natOfF2 x - 10, ?_, by rw [hadd, f2OfNat_natOfF2]⟩
      simp only [S15, Finset.mem_filter, Finset.mem_range]; rw [hadd, f2OfNat_natOfF2]; exact ⟨by omega, hx.1⟩
  have hmp := build_mask_props 15 S15 (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  set m15 := ((List.range 15).filter fun i => decide (i ∈ S15)).foldl (fun acc i => acc ||| (1 <<< i)) 0
  have hm15_lt : m15 < 32768 := hmp.1
  have hm15_bit : ∀ i < 15, m15.testBit i = decide (i ∈ S15) := hmp.2.1
  have hm15_pop : popN 15 m15 = 6 := by rw [hmp.2.2, hS15_card]
  have hM_iff : ∀ x : F2, (0x3DF ||| (m15 <<< 10)).testBit (natOfF2 x) = true ↔ ψ2' x ≠ 0 := by
    intro x; have hlt25 := natOfF2_lt x
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt10 : natOfF2 x < 10
    · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false, testBit_3df_lt10 (natOfF2 x) hlt10]
      have hx0lt : (x 0).val < 2 := by unfold natOfF2 at hlt10; omega
      have hne5 : natOfF2 x ≠ 5 ↔ x 0 = 0 ∨ (x 0 = 1 ∧ x 1 ≠ 0) := by
        have hall : ∀ u : F2, natOfF2 u < 10 → (natOfF2 u ≠ 5 ↔ u 0 = 0 ∨ (u 0 = 1 ∧ u 1 ≠ 0)) := by decide
        exact hall x hlt10
      rw [hne5]
      constructor
      · rintro (h0 | ⟨h1, h1ne⟩)
        · exact hψ2'_row0 x h0
        · exact hrow1_ne x h1 h1ne
      · intro hne
        rcases (zmod5_val_lt2_iff (x 0)).mp hx0lt with h0 | h1
        · exact Or.inl h0
        · refine Or.inr ⟨h1, fun hx1 => hne (by rw [← pair_eta x, h1, hx1]; exact hψ2'_10)⟩
    · rw [testBit_3df_ge10 (natOfF2 x) (by omega) hlt25, Bool.false_or, decide_eq_true (by omega), Bool.true_and,
          hm15_bit (natOfF2 x - 10) (by omega), decide_eq_true_eq]
      simp only [S15, Finset.mem_filter, Finset.mem_range]
      have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
      rw [hadd, f2OfNat_natOfF2]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hu5 : isUniq5 (0x3DF ||| (m15 <<< 10)) = true := isUniq5_of_psi ψ2' _ hM_iff hψ2'_U hψ2'_NE
  have hw_ne := checkOneA_imp m15 (checkOneA_all m15 hm15_lt) hm15_pop hu5
  have hres := bestStabA_mem (fun d c => stabMapA d c m15)
  generalize bestStabA (fun d c => stabMapA d c m15) = res at hw_ne hres
  rcases res with ⟨bm, d, c⟩; dsimp only at hw_ne hres
  have hst := stabA_aff_inv d c hres.1 hres.2.1 hres.2.2.1
  let di : ZMod 5 := invZ5 d
  let sc : ZMod 5 := -(c : ZMod 5) * di
  let sty : ZMod 5 := (c : ZMod 5) * di
  have hdet3 : (1 : ZMod 5) * di - 0 * sc ≠ 0 := hst.1
  let ψ3 : F2 → ℂ := fun x => ψ2' (affMap 1 0 sc di 0 sty x)
  have hsupp3 : ∀ x : F2, (!(0x3DF ||| (bm <<< 10)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
    intro x hbit; by_contra hne
    have hpx_lt := natOfF2_lt x
    have hstx := hst.2 ⟨natOfF2 x, hpx_lt⟩; dsimp only at hstx; rw [f2OfNat_natOfF2] at hstx
    have hbit_f : (0x3DF ||| (bm <<< 10)).testBit (natOfF2 x) = false := by
      cases hb : (0x3DF ||| (bm <<< 10)).testBit (natOfF2 x) <;> simp [hb] at hbit ⊢
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_false_iff] at hbit_f
    by_cases hlt10 : natOfF2 x < 10
    · have h5 := hstx.1 hlt10 hbit_f.1
      have hy : affMap 1 0 sc di 0 sty x = pair 1 0 := by
        rw [← f2OfNat_natOfF2 (affMap 1 0 sc di 0 sty x), h5]; rfl
      exact hne (by change ψ2' (affMap 1 0 sc di 0 sty x) = 0; rw [hy]; exact hψ2'_10)
    · have hge10 : 10 ≤ natOfF2 x := by omega
      have hsthi := hstx.2 hge10
      have hy_ge10 := hsthi.1; have hy_lt25 := natOfF2_lt (affMap 1 0 sc di 0 sty x)
      have hy_bit : m15.testBit (natOfF2 (affMap 1 0 sc di 0 sty x) - 10) = true := by
        have hM := (hM_iff (affMap 1 0 sc di 0 sty x)).mpr hne
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_3df_ge10 _ hy_ge10 hy_lt25, Bool.false_or,
            decide_eq_true hy_ge10, Bool.true_and] at hM; exact hM
      have hbm_t : bm.testBit (natOfF2 x - 10) = true := by
        rw [hres.2.2.2, ← hsthi.2]
        exact stabMapA_testBit d c m15 (natOfF2 (affMap 1 0 sc di 0 sty x) - 10) (by omega) hy_bit
      have hbm_f := hbit_f.2; rw [decide_eq_true hge10, Bool.true_and, hbm_t] at hbm_f; cases hbm_f
  exact ⟨ψ3, isNormalized_comp_aff ψ2' hψ2'_norm 1 0 sc di 0 sty hdet3,
    (purity_comp_aff ψ2' 1 0 sc di 0 sty hdet3).trans hψ2'_pur,
    bm, checkWTree_getW 0x3DF 10 witRootA h_wtreeA_ok bm hw_ne, hsupp3⟩

private lemma reduce_h3_caseB (ψ1 : F2 → ℂ) (hψ1 : IsNormalized ψ1)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15)
    (hrow0 : ∀ x : F2, x 0 = 0 → ψ1 x ≠ 0)
    (hU : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (hNoEmp : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card)
    (hMax3 : ∀ r : ZMod 5, r ≠ 0 → (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card ≤ 3)
    (r0 : ZMod 5) (hr0 : r0 ≠ 0)
    (hc1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r0).card = 1) :
    ∃ ψ3 : F2 → ℂ, IsNormalized ψ3 ∧ purity ψ3 = purity ψ1 ∧
      ∃ bm : Nat, checkEntry 0x703F 15 bm (getW witRootB bm) = true ∧
        ∀ x : F2, (!(0x703F ||| (bm <<< 15)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
  classical
  have hsc := scale_row_to_1 ψ1 hψ1 hcard15 hrow0 hU hNoEmp r0 hr0
  set ψ2 : F2 → ℂ := fun x => ψ1 (affMap r0 0 0 1 0 0 x)
  have h2_c1 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1).card = 1 := by
    have := hsc.2.2.2.2.2.2 1; rw [mul_one, hc1] at this; exact this
  have h2_le3 : ∀ s : ZMod 5, s ≠ 0 → (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = s).card ≤ 3 := by
    intro s hs; rw [hsc.2.2.2.2.2.2 s]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hMax3 (r0 * s) (mul_ne_zero hr0 hs)
  have hsum10 := row_sum_10 ψ2 hsc.2.2.1 hsc.2.2.2.1
  have h2_c2 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 2).card = 3 := by
    have := h2_le3 2 (by decide); have := h2_le3 3 (by decide); have := h2_le3 4 (by decide); omega
  have h2_c3 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 3).card = 3 := by
    have := h2_le3 2 (by decide); have := h2_le3 3 (by decide); have := h2_le3 4 (by decide); omega
  have h2_c4 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 4).card = 3 := by
    have := h2_le3 2 (by decide); have := h2_le3 3 (by decide); have := h2_le3 4 (by decide); omega
  -- Unique point (1, y1) on row 1, and two distinct missing points (2, m0), (2, m1) on row 2
  have hex1 : ∃ y1 : ZMod 5, ψ2 (pair 1 y1) ≠ 0 ∧ ∀ y : ZMod 5, y ≠ y1 → ψ2 (pair 1 y) = 0 := by
    rcases Finset.card_eq_one.mp h2_c1 with ⟨x1, hx1⟩
    have hm1 : x1 ∈ Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1 := by rw [hx1]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1
    refine ⟨x1 1, by rw [← hm1.2, pair_eta]; exact hm1.1, fun y hy => ?_⟩
    by_contra hne
    have hm : pair 1 y ∈ Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1 := by simp [hne, pair]
    rw [hx1, Finset.mem_singleton] at hm
    exact hy (by have := congrArg (fun u : F2 => u 1) hm; simpa [pair] using this)
  have hex2 : ∃ m0 m1 : ZMod 5, m1 ≠ m0 ∧ ψ2 (pair 2 m0) = 0 ∧ ψ2 (pair 2 m1) = 0 := by
    have hmiss_card : (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 2 y) = 0).card = 2 := by
      have hpos_eq : (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 2 y) ≠ 0).card = 3 := by
        rw [← h2_c2]
        refine Finset.card_bij (fun y _ => pair 2 y) (fun y hy => by simp_all [pair])
          (fun y1 _ y2 _ h => by have := congrArg (fun u : F2 => u 1) h; simpa [pair] using this)
          (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact ⟨x 1, by simp [← hx.2, pair_eta, hx.1], by rw [← hx.2, pair_eta]⟩)
      have hc5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
      have hdisj : Disjoint (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 2 y) ≠ 0)
          (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 2 y) = 0) := by
        rw [Finset.disjoint_filter]; intro y _ h1 h2; exact h1 h2
      have hun : (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 2 y) ≠ 0) ∪
          (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 2 y) = 0) = Finset.univ := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (em (ψ2 (pair 2 y) = 0)).symm
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hun, hc5, hpos_eq] at htot; omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 2 y) = 0).card) with ⟨m0, hm0, m1, hm1, hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm0 hm1
    exact ⟨m0, m1, hne.symm, hm0, hm1⟩
  rcases hex1 with ⟨y1, hy1_ne, hy1_only⟩
  rcases hex2 with ⟨m0, m1, hm10, hm0, hm1⟩
  have hdet3 : (1 : ZMod 5) * (m1 - m0) - 0 * (m0 - y1) ≠ 0 := by
    rw [one_mul, zero_mul, sub_zero]; exact sub_ne_zero.mpr hm10
  let e3 := affEquiv 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) hdet3
  let ψ3 : F2 → ℂ := fun x => ψ2 (e3 x)
  have hψ3_U := uniq5_comp_fixrow0 ψ2 hsc.2.2.2.2.1 1 (m0 - y1) (m1 - m0) (2 * y1 - m0) (by decide) (sub_ne_zero.mpr hm10)
  have hψ3_NE := noEmpty2_comp_aff ψ2 hsc.2.2.2.2.2.1 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) hdet3
  have hψ3_row0 : ∀ x : F2, x 0 = 0 → ψ3 x ≠ 0 := by
    intro x hx0; apply hsc.2.2.2.1; change 1 * x 0 + 0 * x 1 + 0 = 0; rw [hx0]; ring
  have hψ3_row1 : ∀ y : ZMod 5, ψ3 (pair 1 y) ≠ 0 ↔ y = 0 := by
    intro y
    have hmap : affMap 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) (pair 1 y) = pair 1 (y1 + (m1 - m0) * y) := by
      funext i; fin_cases i <;> simp [affMap, pair]; ring
    change ψ2 (affMap 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) (pair 1 y)) ≠ 0 ↔ y = 0
    rw [hmap]
    constructor
    · intro hne; by_contra hy0
      have harg : y1 + (m1 - m0) * y ≠ y1 := by
        intro heq; have hmul : (m1 - m0) * y = 0 := by linear_combination heq
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        exact mul_ne_zero (sub_ne_zero.mpr hm10) hy0 hmul
      exact hne (hy1_only _ harg)
    · intro hy0; subst hy0; simp [hy1_ne]
  have hψ3_20 : ψ3 (pair 2 0) = 0 := by
    change ψ2 (affMap 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) (pair 2 0)) = 0
    have h : affMap 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) (pair 2 0) = pair 2 m0 := by
      funext i; fin_cases i <;> simp [affMap, pair]; ring
    rw [h]; exact hm0
  have hψ3_21 : ψ3 (pair 2 1) = 0 := by
    change ψ2 (affMap 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) (pair 2 1)) = 0
    have h : affMap 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) (pair 2 1) = pair 2 m1 := by
      funext i; fin_cases i <;> simp [affMap, pair]; ring
    rw [h]; exact hm1
  have hψ3_row_card : ∀ r : ZMod 5, (Finset.univ.filter fun x : F2 => ψ3 x ≠ 0 ∧ x 0 = r).card =
      (Finset.univ.filter fun y : F2 => ψ2 y ≠ 0 ∧ y 0 = r).card := by
    intro r
    refine Finset.card_bij (fun x _ => e3 x) ?_ (fun _ _ _ _ h => e3.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by change 1 * x 0 + 0 * x 1 + 0 = r; rw [hx.2]; ring⟩
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e3.symm y, ?_, e3.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change ψ2 (e3 (e3.symm y)) ≠ 0; rw [e3.apply_symm_apply]; exact hy.1, ?_⟩
      have h0 : (e3 (e3.symm y)) 0 = (e3.symm y) 0 := by change 1 * (e3.symm y) 0 + 0 * (e3.symm y) 1 + 0 = _; ring
      rw [e3.apply_symm_apply, hy.2] at h0; exact h0.symm
  have hψ3_row2_all : ∀ y : ZMod 5, y ≠ 0 → y ≠ 1 → ψ3 (pair 2 y) ≠ 0 := by
    have hsub : (Finset.univ.filter fun x : F2 => ψ3 x ≠ 0 ∧ x 0 = 2) ⊆
        (Finset.univ.filter fun x : F2 => x 0 = 2 ∧ x 1 ≠ 0 ∧ x 1 ≠ 1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, fun h0 => hx.1 (by rw [← pair_eta x, hx.2, h0]; exact hψ3_20),
                   fun h1 => hx.1 (by rw [← pair_eta x, hx.2, h1]; exact hψ3_21)⟩
    have hc3 : (Finset.univ.filter fun x : F2 => x 0 = 2 ∧ x 1 ≠ 0 ∧ x 1 ≠ 1).card = 3 := by decide
    have hc3' : (Finset.univ.filter fun x : F2 => ψ3 x ≠ 0 ∧ x 0 = 2).card = 3 := by rw [hψ3_row_card 2, h2_c2]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro y hy0 hy1
    have hm : pair 2 y ∈ Finset.univ.filter fun x : F2 => ψ3 x ≠ 0 ∧ x 0 = 2 := by rw [heq]; simp [pair, hy0, hy1]
    exact (Finset.mem_filter.mp hm).2.1
  let S10 : Finset Nat := (Finset.range 10).filter fun n => ψ3 (f2OfNat (15 + n)) ≠ 0
  have hmp := build_mask_props 10 S10 (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  set m10 := ((List.range 10).filter fun i => decide (i ∈ S10)).foldl (fun acc i => acc ||| (1 <<< i)) 0
  have hm10_lt : m10 < 1024 := hmp.1
  have hm10_bit : ∀ i < 10, m10.testBit i = decide (i ∈ S10) := hmp.2.1
  have hpop_r3 : popN 5 (m10 &&& 31) = 3 := by
    unfold popN; rw [popN_go_eq, zero_add]
    have hcard3 : (Finset.univ.filter fun x : F2 => ψ3 x ≠ 0 ∧ x 0 = 3).card = 3 := by rw [hψ3_row_card 3, h2_c3]
    rw [← hcard3]
    refine Finset.card_bij (fun i _ => pair 3 (i : ZMod 5)) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      have htb : (m10 &&& 31).testBit i = m10.testBit i := by
        rw [Nat.testBit_and]; have h31 : ∀ q : Fin 5, (31 : Nat).testBit q.val = true := by decide
        rw [h31 ⟨i, hi.1⟩, Bool.and_true]
      rw [htb, hm10_bit i (by omega), decide_eq_true_eq] at hi
      simp only [S10, Finset.mem_filter, Finset.mem_range] at hi
      have hf2 : f2OfNat (15 + i) = pair 3 (i : ZMod 5) := by
        have hall : ∀ q : Fin 5, f2OfNat (15 + q.val) = pair 3 (q.val : ZMod 5) := by decide
        exact hall ⟨i, hi.1⟩
      rw [hf2] at hi; simp [hi.2.2, pair]
    · intro i1 h1 i2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      have h := congrArg (fun u : F2 => (u 1).val) heq
      simp only [pair, Fin.isValue, one_ne_zero, ↓reduceIte, ZMod.val_natCast] at h
      omega
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x 1).val, ?_, by rw [ZMod.natCast_zmod_val, ← hx.2, pair_eta]⟩
      have h1lt : (x 1).val < 5 := ZMod.val_lt (x 1)
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨h1lt, ?_⟩
      rw [Nat.testBit_and]; have h31 : ∀ q : Fin 5, (31 : Nat).testBit q.val = true := by decide
      rw [h31 ⟨(x 1).val, h1lt⟩, Bool.and_true, hm10_bit _ (by omega), decide_eq_true_eq]
      simp only [S10, Finset.mem_filter, Finset.mem_range]
      have hf2 : f2OfNat (15 + (x 1).val) = x := by
        have hnat : natOfF2 x = 15 + (x 1).val := by
          unfold natOfF2; rw [hx.2]; have hv : (3 : ZMod 5).val = 3 := rfl; rw [hv]
        rw [← hnat, f2OfNat_natOfF2]
      rw [hf2]; exact ⟨by omega, hx.1⟩
  have hpop_r4 : popN 5 (m10 >>> 5) = 3 := by
    unfold popN; rw [popN_go_eq, zero_add]
    have hcard4 : (Finset.univ.filter fun x : F2 => ψ3 x ≠ 0 ∧ x 0 = 4).card = 3 := by rw [hψ3_row_card 4, h2_c4]
    rw [← hcard4]
    refine Finset.card_bij (fun i _ => pair 4 (i : ZMod 5)) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [Nat.testBit_shiftRight, hm10_bit (5 + i) (by omega), decide_eq_true_eq] at hi
      simp only [S10, Finset.mem_filter, Finset.mem_range] at hi
      have hf2 : f2OfNat (15 + (5 + i)) = pair 4 (i : ZMod 5) := by
        have hall : ∀ q : Fin 5, f2OfNat (15 + (5 + q.val)) = pair 4 (q.val : ZMod 5) := by decide
        exact hall ⟨i, hi.1⟩
      rw [hf2] at hi; simp [hi.2.2, pair]
    · intro i1 h1 i2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      have h := congrArg (fun u : F2 => (u 1).val) heq
      simp only [pair, Fin.isValue, one_ne_zero, ↓reduceIte, ZMod.val_natCast] at h
      omega
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x 1).val, ?_, by rw [ZMod.natCast_zmod_val, ← hx.2, pair_eta]⟩
      have h1lt : (x 1).val < 5 := ZMod.val_lt (x 1)
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨h1lt, ?_⟩
      rw [Nat.testBit_shiftRight, hm10_bit (5 + (x 1).val) (by omega), decide_eq_true_eq]
      simp only [S10, Finset.mem_filter, Finset.mem_range]
      have hf2 : f2OfNat (15 + (5 + (x 1).val)) = x := by
        have hnat : natOfF2 x = 15 + (5 + (x 1).val) := by
          unfold natOfF2; rw [hx.2]; have hv : (4 : ZMod 5).val = 4 := rfl; rw [hv]; omega
        rw [← hnat, f2OfNat_natOfF2]
      rw [hf2]; exact ⟨by omega, hx.1⟩
  have hM_iff : ∀ x : F2, (0x703F ||| (m10 <<< 15)).testBit (natOfF2 x) = true ↔ ψ3 x ≠ 0 := by
    intro x; have hlt25 := natOfF2_lt x
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt15 : natOfF2 x < 15
    · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false, testBit_703f_lt15 (natOfF2 x) hlt15]
      have hchar : (natOfF2 x < 5 ∨ natOfF2 x = 5 ∨ (12 ≤ natOfF2 x ∧ natOfF2 x < 15)) ↔
          (x 0 = 0 ∨ (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 ≠ 0 ∧ x 1 ≠ 1)) := by
        have hall : ∀ u : F2, natOfF2 u < 15 →
            ((natOfF2 u < 5 ∨ natOfF2 u = 5 ∨ (12 ≤ natOfF2 u ∧ natOfF2 u < 15)) ↔
              (u 0 = 0 ∨ (u 0 = 1 ∧ u 1 = 0) ∨ (u 0 = 2 ∧ u 1 ≠ 0 ∧ u 1 ≠ 1))) := by decide
        exact hall x hlt15
      rw [hchar]
      constructor
      · rintro (h0 | ⟨h1, hy0⟩ | ⟨h2, hy0, hy1⟩)
        · exact hψ3_row0 x h0
        · rw [← pair_eta x, h1, hy0]; exact (hψ3_row1 0).mpr rfl
        · rw [← pair_eta x, h2]; exact hψ3_row2_all (x 1) hy0 hy1
      · intro hne
        have hx0lt : (x 0).val < 3 := by unfold natOfF2 at hlt15; omega
        rcases (zmod5_val_lt3_iff (x 0)).mp hx0lt with h0 | h1 | h2
        · exact Or.inl h0
        · refine Or.inr (Or.inl ⟨h1, (hψ3_row1 (x 1)).mp (by rwa [← h1, pair_eta])⟩)
        · refine Or.inr (Or.inr ⟨h2, fun hy0 => hne (by rw [← pair_eta x, h2, hy0]; exact hψ3_20),
            fun hy1 => hne (by rw [← pair_eta x, h2, hy1]; exact hψ3_21)⟩)
    · rw [testBit_703f_ge15 (natOfF2 x) (by omega) hlt25, Bool.false_or, decide_eq_true (by omega), Bool.true_and,
          hm10_bit (natOfF2 x - 15) (by omega), decide_eq_true_eq]
      simp only [S10, Finset.mem_filter, Finset.mem_range]
      have hadd : 15 + (natOfF2 x - 15) = natOfF2 x := by omega
      rw [hadd, f2OfNat_natOfF2]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hu5 : isUniq5 (0x703F ||| (m10 <<< 15)) = true := isUniq5_of_psi ψ3 _ hM_iff hψ3_U hψ3_NE
  have hw_ne := checkOneB_imp m10 hm10_lt hpop_r3 hpop_r4 hu5
  have hsupp3 : ∀ x : F2, (!(0x703F ||| (m10 <<< 15)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
    intro x hbit; by_contra hne
    have ht := (hM_iff x).mpr hne; rw [ht] at hbit; cases hbit
  exact ⟨ψ3, isNormalized_comp_aff ψ2 hsc.1 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) hdet3,
    (purity_comp_aff ψ2 1 0 (m0 - y1) (m1 - m0) 0 (2 * y1 - m0) hdet3).trans hsc.2.1,
    m10, checkWTree_getW 0x703F 15 witRootB h_wtreeB_ok m10 hw_ne, hsupp3⟩

private lemma reduce_h3_caseC (ψ1 : F2 → ℂ) (hψ1 : IsNormalized ψ1)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15)
    (hrow0 : ∀ x : F2, x 0 = 0 → ψ1 x ≠ 0)
    (hU : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → ¬(b = 0 ∧ r = 0) →
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4)
    (hNoEmp : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r).card)
    (hRange : ∀ r : ZMod 5, r ≠ 0 →
      2 ≤ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card ∧
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card ≤ 3)
    (r0 : ZMod 5) (hr0 : r0 ≠ 0)
    (hc2 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r0).card = 2) :
    ∃ ψ3 : F2 → ℂ, IsNormalized ψ3 ∧ purity ψ3 = purity ψ1 ∧
      ∃ bm : Nat, checkEntry 0x7F 10 bm (getW witRootC bm) = true ∧
        ∀ x : F2, (!(0x7F ||| (bm <<< 10)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
  classical
  have hsc := scale_row_to_1 ψ1 hψ1 hcard15 hrow0 hU hNoEmp r0 hr0
  set ψ2 : F2 → ℂ := fun x => ψ1 (affMap r0 0 0 1 0 0 x)
  have h2_c1 : (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = 1).card = 2 := by
    have := hsc.2.2.2.2.2.2 1; rw [mul_one, hc2] at this; exact this
  have h2_rng : ∀ s : ZMod 5, s ≠ 0 →
      2 ≤ (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = s).card ∧
      (Finset.univ.filter fun x : F2 => ψ2 x ≠ 0 ∧ x 0 = s).card ≤ 3 := by
    intro s hs; rw [hsc.2.2.2.2.2.2 s]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hRange (r0 * s) (mul_ne_zero hr0 hs)
  -- Find the 2 distinct points (1, y0), (1, y1) on row 1
  have hex2 : ∃ y0 y1 : ZMod 5, y1 ≠ y0 ∧ ψ2 (pair 1 y0) ≠ 0 ∧ ψ2 (pair 1 y1) ≠ 0 ∧
      ∀ y : ZMod 5, y ≠ y0 → y ≠ y1 → ψ2 (pair 1 y) = 0 := by
    have hc : (Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 1 y) ≠ 0).card = 2 := by
      rw [← h2_c1]
      refine Finset.card_bij (fun y _ => pair 1 y) (fun y hy => by simp_all [pair])
        (fun y1 _ y2 _ h => by have := congrArg (fun u : F2 => u 1) h; simpa [pair] using this)
        (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact ⟨x 1, by simp [← hx.2, pair_eta, hx.1], by rw [← hx.2, pair_eta]⟩)
    rcases Finset.card_eq_two.mp hc with ⟨y0, y1, hne, hset⟩
    have hm0 : y0 ∈ Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 1 y) ≠ 0 := by rw [hset]; simp
    have hm1 : y1 ∈ Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 1 y) ≠ 0 := by rw [hset]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm0 hm1
    refine ⟨y0, y1, hne.symm, hm0, hm1, fun y hy0 hy1 => ?_⟩
    by_contra hne_y
    have hm : y ∈ Finset.univ.filter fun y : ZMod 5 => ψ2 (pair 1 y) ≠ 0 := by simp [hne_y]
    rw [hset] at hm; simp [hy0, hy1] at hm
  rcases hex2 with ⟨y0, y1, hy10, hy0_ne, hy1_ne, hy_only⟩
  have hdet2 : (1 : ZMod 5) * (y1 - y0) - 0 * 0 ≠ 0 := by rw [one_mul, zero_mul, sub_zero]; exact sub_ne_zero.mpr hy10
  let e2 := affEquiv 1 0 0 (y1 - y0) 0 y0 hdet2
  let ψ2' : F2 → ℂ := fun x => ψ2 (e2 x)
  have hψ2'_norm : IsNormalized ψ2' := isNormalized_comp_aff ψ2 hsc.1 1 0 0 (y1 - y0) 0 y0 hdet2
  have hψ2'_pur : purity ψ2' = purity ψ1 := (purity_comp_aff ψ2 1 0 0 (y1 - y0) 0 y0 hdet2).trans hsc.2.1
  have hψ2'_U := uniq5_comp_fixrow0 ψ2 hsc.2.2.2.2.1 1 0 (y1 - y0) y0 (by decide) (sub_ne_zero.mpr hy10)
  have hψ2'_NE := noEmpty2_comp_aff ψ2 hsc.2.2.2.2.2.1 1 0 0 (y1 - y0) 0 y0 hdet2
  have hψ2'_row0 : ∀ x : F2, x 0 = 0 → ψ2' x ≠ 0 := by
    intro x hx0; apply hsc.2.2.2.1; change 1 * x 0 + 0 * x 1 + 0 = 0; rw [hx0]; ring
  have hψ2'_card : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0).card = 15 := by
    rw [← hsc.2.2.1]
    refine Finset.card_bij (fun x _ => e2 x) (fun x hx => by simpa using hx) (fun _ _ _ _ h => e2.injective h)
      (fun y hy => ⟨e2.symm y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; change ψ2 (e2 (e2.symm y)) ≠ 0; rwa [e2.apply_symm_apply], e2.apply_symm_apply y⟩)
  have hψ2'_row_card : ∀ r : ZMod 5, (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = r).card =
      (Finset.univ.filter fun y : F2 => ψ2 y ≠ 0 ∧ y 0 = r).card := by
    intro r
    refine Finset.card_bij (fun x _ => e2 x) ?_ (fun _ _ _ _ h => e2.injective h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by change 1 * x 0 + 0 * x 1 + 0 = r; rw [hx.2]; ring⟩
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e2.symm y, ?_, e2.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change ψ2 (e2 (e2.symm y)) ≠ 0; rw [e2.apply_symm_apply]; exact hy.1, ?_⟩
      have h0 : (e2 (e2.symm y)) 0 = (e2.symm y) 0 := by change 1 * (e2.symm y) 0 + 0 * (e2.symm y) 1 + 0 = _; ring
      rw [e2.apply_symm_apply, hy.2] at h0; exact h0.symm
  have hψ2'_row1 : ∀ y : ZMod 5, ψ2' (pair 1 y) ≠ 0 ↔ y = 0 ∨ y = 1 := by
    intro y
    have hmap : affMap 1 0 0 (y1 - y0) 0 y0 (pair 1 y) = pair 1 (y0 + (y1 - y0) * y) := by
      funext i; fin_cases i <;> simp [affMap, pair]; ring
    change ψ2 (affMap 1 0 0 (y1 - y0) 0 y0 (pair 1 y)) ≠ 0 ↔ y = 0 ∨ y = 1
    rw [hmap]
    constructor
    · intro hne; by_contra hnot; push Not at hnot
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have ha0 : y0 + (y1 - y0) * y ≠ y0 := fun h => mul_ne_zero (sub_ne_zero.mpr hy10) hnot.1 (by linear_combination h)
      have ha1 : y0 + (y1 - y0) * y ≠ y1 := fun h => mul_ne_zero (sub_ne_zero.mpr hy10) (sub_ne_zero.mpr hnot.2) (by linear_combination h)
      exact hne (hy_only _ ha0 ha1)
    · rintro (rfl | rfl)
      · simp [hy0_ne]
      · have : y0 + (y1 - y0) * 1 = y1 := by ring
        rw [this]; exact hy1_ne
  let S15 : Finset Nat := (Finset.range 15).filter fun n => ψ2' (f2OfNat (10 + n)) ≠ 0
  have hS15_card : S15.card = 8 := by
    have hrow1' : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1).card = 2 := by rw [hψ2'_row_card 1, h2_c1]
    have hhi : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ 2 ≤ (x 0).val).card = 8 := by
      have hdisj : Disjoint (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2)
          (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ 2 ≤ (x 0).val) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hun : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2) ∪
          (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ 2 ≤ (x 0).val) =
          (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (x 0).val < 2
        · have hge : ¬(2 ≤ (x 0).val) := by omega
          simp [h, hge]
        · have hge : 2 ≤ (x 0).val := by omega
          simp [h, hge]
      have hlow : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2).card = 7 := by
        have hd : Disjoint (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0)
            (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1) := by
          rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1.2] at h2; exact absurd h2.2 (by decide)
        have hu : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0) ∪
            (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 1) =
            (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ (x 0).val < 2) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; rw [zmod5_val_lt2_iff]; tauto
        have hc0 : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0).card = 5 := by
          have heq : (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = 0) = (Finset.univ.filter fun x : F2 => x 0 = 0) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]; exact hψ2'_row0 x
          rw [heq, card_row_eq5 0]
        have := Finset.card_union_of_disjoint hd; rw [hu, hc0, hrow1'] at this; omega
      have := Finset.card_union_of_disjoint hdisj; rw [hun, hψ2'_card, hlow] at this; omega
    rw [← hhi]
    refine Finset.card_bij (fun n _ => f2OfNat (10 + n)) ?_ ?_ ?_
    · intro n hn; simp only [S15, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnat := natOfF2_f2OfNat (10 + n) (by omega); unfold natOfF2 at hnat
      have h1lt : (f2OfNat (10 + n) 1).val < 5 := ZMod.val_lt _; exact ⟨hn.2, by omega⟩
    · intro n1 h1 n2 h2 heq
      simp only [S15, Finset.mem_filter, Finset.mem_range] at h1 h2
      have := natOfF2_f2OfNat (10 + n1) (by omega); have := natOfF2_f2OfNat (10 + n2) (by omega); rw [heq] at *; omega
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hlt25 := natOfF2_lt x; have hge10 : 10 ≤ natOfF2 x := by unfold natOfF2; omega
      have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
      refine ⟨natOfF2 x - 10, ?_, by rw [hadd, f2OfNat_natOfF2]⟩
      simp only [S15, Finset.mem_filter, Finset.mem_range]; rw [hadd, f2OfNat_natOfF2]; exact ⟨by omega, hx.1⟩
  have hmp := build_mask_props 15 S15 (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  set m15 := ((List.range 15).filter fun i => decide (i ∈ S15)).foldl (fun acc i => acc ||| (1 <<< i)) 0
  have hm15_lt : m15 < 32768 := hmp.1
  have hm15_bit : ∀ i < 15, m15.testBit i = decide (i ∈ S15) := hmp.2.1
  have hm15_pop : popN 15 m15 = 8 := by rw [hmp.2.2, hS15_card]
  have hpop_row : ∀ (sh : Nat) (r : ZMod 5) (hsh : sh = 0 ∧ r = 2 ∨ sh = 5 ∧ r = 3 ∨ sh = 10 ∧ r = 4),
      popN 5 ((m15 >>> sh) &&& 31) = (Finset.univ.filter fun x : F2 => ψ2' x ≠ 0 ∧ x 0 = r).card := by
    intro sh r hsh
    unfold popN; rw [popN_go_eq, zero_add]
    refine Finset.card_bij (fun i _ => pair r (i : ZMod 5)) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      have h31 : ∀ q : Fin 5, (31 : Nat).testBit q.val = true := by decide
      rw [Nat.testBit_and, h31 ⟨i, hi.1⟩, Bool.and_true, Nat.testBit_shiftRight,
          hm15_bit (sh + i) (by rcases hsh with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega), decide_eq_true_eq] at hi
      simp only [S15, Finset.mem_filter, Finset.mem_range] at hi
      have hf2 : f2OfNat (10 + (sh + i)) = pair r (i : ZMod 5) := by
        rcases hsh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hall : ∀ q : Fin 5, f2OfNat (10 + (0 + q.val)) = pair 2 (q.val : ZMod 5) := by decide
          exact hall ⟨i, hi.1⟩
        · have hall : ∀ q : Fin 5, f2OfNat (10 + (5 + q.val)) = pair 3 (q.val : ZMod 5) := by decide
          exact hall ⟨i, hi.1⟩
        · have hall : ∀ q : Fin 5, f2OfNat (10 + (10 + q.val)) = pair 4 (q.val : ZMod 5) := by decide
          exact hall ⟨i, hi.1⟩
      rw [hf2] at hi; simp [hi.2.2, pair]
    · intro i1 h1 i2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      have h := congrArg (fun u : F2 => (u 1).val) heq
      simp only [pair, Fin.isValue, one_ne_zero, ↓reduceIte, ZMod.val_natCast] at h; omega
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h1lt : (x 1).val < 5 := ZMod.val_lt (x 1)
      refine ⟨(x 1).val, ?_, by rw [ZMod.natCast_zmod_val, ← hx.2, pair_eta]⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨h1lt, ?_⟩
      have h31 : ∀ q : Fin 5, (31 : Nat).testBit q.val = true := by decide
      rw [Nat.testBit_and, h31 ⟨(x 1).val, h1lt⟩, Bool.and_true, Nat.testBit_shiftRight,
          hm15_bit (sh + (x 1).val) (by rcases hsh with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega), decide_eq_true_eq]
      simp only [S15, Finset.mem_filter, Finset.mem_range]
      have hf2 : f2OfNat (10 + (sh + (x 1).val)) = x := by
        have hnat : natOfF2 x = 10 + (sh + (x 1).val) := by
          rcases hsh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · unfold natOfF2; rw [hx.2]; have hv : (2 : ZMod 5).val = 2 := rfl; rw [hv]; omega
          · unfold natOfF2; rw [hx.2]; have hv : (3 : ZMod 5).val = 3 := rfl; rw [hv]; omega
          · unfold natOfF2; rw [hx.2]; have hv : (4 : ZMod 5).val = 4 := rfl; rw [hv]; omega
        rw [← hnat, f2OfNat_natOfF2]
      rw [hf2]; exact ⟨by rcases hsh with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega, hx.1⟩
  have hr2_rng : 2 ≤ popN 5 (m15 &&& 31) ∧ popN 5 (m15 &&& 31) ≤ 3 := by
    have h := hpop_row 0 2 (Or.inl ⟨rfl, rfl⟩); simp only [Nat.shiftRight_zero] at h
    rw [h, hψ2'_row_card 2]; exact h2_rng 2 (by decide)
  have hr3_rng : 2 ≤ popN 5 ((m15 >>> 5) &&& 31) ∧ popN 5 ((m15 >>> 5) &&& 31) ≤ 3 := by
    rw [hpop_row 5 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hψ2'_row_card 3]; exact h2_rng 3 (by decide)
  have hr4_rng : 2 ≤ popN 5 (m15 >>> 10) ∧ popN 5 (m15 >>> 10) ≤ 3 := by
    have h10 : (m15 >>> 10) &&& 31 = m15 >>> 10 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hi : i < 5
      · have h31 : ∀ q : Fin 5, (31 : Nat).testBit q.val = true := by decide
        rw [h31 ⟨i, hi⟩, Bool.and_true]
      · have hm15_pow : m15 < 2 ^ 15 := hm15_lt
        have hlt : m15 < 2 ^ (10 + i) := lt_of_lt_of_le hm15_pow (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt, Bool.false_and]
    rw [← h10, hpop_row 10 4 (Or.inr (Or.inr ⟨rfl, rfl⟩)), hψ2'_row_card 4]; exact h2_rng 4 (by decide)
  have hM_iff : ∀ x : F2, (0x7F ||| (m15 <<< 10)).testBit (natOfF2 x) = true ↔ ψ2' x ≠ 0 := by
    intro x; have hlt25 := natOfF2_lt x
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt10 : natOfF2 x < 10
    · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false, testBit_7f_lt10 (natOfF2 x) hlt10]
      have hchar : natOfF2 x < 7 ↔ x 0 = 0 ∨ (x 0 = 1 ∧ (x 1 = 0 ∨ x 1 = 1)) := by
        have hall : ∀ u : F2, natOfF2 u < 10 → (natOfF2 u < 7 ↔ u 0 = 0 ∨ (u 0 = 1 ∧ (u 1 = 0 ∨ u 1 = 1))) := by decide
        exact hall x hlt10
      rw [hchar]
      constructor
      · rintro (h0 | ⟨h1, hy⟩)
        · exact hψ2'_row0 x h0
        · rw [← pair_eta x, h1]; exact (hψ2'_row1 (x 1)).mpr hy
      · intro hne
        have hx0lt : (x 0).val < 2 := by unfold natOfF2 at hlt10; omega
        rcases (zmod5_val_lt2_iff (x 0)).mp hx0lt with h0 | h1
        · exact Or.inl h0
        · exact Or.inr ⟨h1, (hψ2'_row1 (x 1)).mp (by rwa [← h1, pair_eta])⟩
    · rw [testBit_7f_ge10 (natOfF2 x) (by omega) hlt25, Bool.false_or, decide_eq_true (by omega), Bool.true_and,
          hm15_bit (natOfF2 x - 10) (by omega), decide_eq_true_eq]
      simp only [S15, Finset.mem_filter, Finset.mem_range]
      have hadd : 10 + (natOfF2 x - 10) = natOfF2 x := by omega
      rw [hadd, f2OfNat_natOfF2]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hu5 : isUniq5 (0x7F ||| (m15 <<< 10)) = true := isUniq5_of_psi ψ2' _ hM_iff hψ2'_U hψ2'_NE
  have hw_ne := checkOneC_imp m15 (checkOneC_all m15 hm15_lt) hm15_pop hr2_rng hr3_rng hr4_rng hu5
  have hres := bestStabC_mem (fun fl c => stabMapC fl c m15)
  generalize bestStabC (fun fl c => stabMapC fl c m15) = res at hw_ne hres
  rcases res with ⟨bm, fl, c⟩; dsimp only at hw_ne hres
  have hst := stabC_aff_inv fl c hres.1 hres.2.1
  let sc : ZMod 5 := if fl = 1 then (c : ZMod 5) else -(c : ZMod 5)
  let sd : ZMod 5 := if fl = 1 then 4 else 1
  let sty : ZMod 5 := if fl = 1 then 1 - (c : ZMod 5) else (c : ZMod 5)
  have hdet3 : (1 : ZMod 5) * sd - 0 * sc ≠ 0 := hst.1
  let ψ3 : F2 → ℂ := fun x => ψ2' (affMap 1 0 sc sd 0 sty x)
  have hsupp3 : ∀ x : F2, (!(0x7F ||| (bm <<< 10)).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
    intro x hbit; by_contra hne
    have hpx_lt := natOfF2_lt x
    have hstx := hst.2 ⟨natOfF2 x, hpx_lt⟩; dsimp only at hstx; rw [f2OfNat_natOfF2] at hstx
    have hbit_f : (0x7F ||| (bm <<< 10)).testBit (natOfF2 x) = false := by
      cases hb : (0x7F ||| (bm <<< 10)).testBit (natOfF2 x) <;> simp [hb] at hbit ⊢
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_false_iff] at hbit_f
    by_cases hlt10 : natOfF2 x < 10
    · have h789 := hstx.1 hlt10 hbit_f.1
      have hzero : ψ3 x = 0 := by
        rcases h789 with h7 | h8 | h9
        · have hy : affMap 1 0 sc sd 0 sty x = pair 1 2 := by rw [← f2OfNat_natOfF2 (affMap 1 0 sc sd 0 sty x), h7]; rfl
          by_contra hc; change ψ2' (affMap 1 0 sc sd 0 sty x) ≠ 0 at hc; rw [hy, hψ2'_row1 2] at hc; rcases hc with h | h <;> cases h
        · have hy : affMap 1 0 sc sd 0 sty x = pair 1 3 := by rw [← f2OfNat_natOfF2 (affMap 1 0 sc sd 0 sty x), h8]; rfl
          by_contra hc; change ψ2' (affMap 1 0 sc sd 0 sty x) ≠ 0 at hc; rw [hy, hψ2'_row1 3] at hc; rcases hc with h | h <;> cases h
        · have hy : affMap 1 0 sc sd 0 sty x = pair 1 4 := by rw [← f2OfNat_natOfF2 (affMap 1 0 sc sd 0 sty x), h9]; rfl
          by_contra hc; change ψ2' (affMap 1 0 sc sd 0 sty x) ≠ 0 at hc; rw [hy, hψ2'_row1 4] at hc; rcases hc with h | h <;> cases h
      exact hne hzero
    · have hge10 : 10 ≤ natOfF2 x := by omega
      have hsthi := hstx.2 hge10
      have hy_ge10 := hsthi.1; have hy_lt25 := natOfF2_lt (affMap 1 0 sc sd 0 sty x)
      have hy_bit : m15.testBit (natOfF2 (affMap 1 0 sc sd 0 sty x) - 10) = true := by
        have hM := (hM_iff (affMap 1 0 sc sd 0 sty x)).mpr hne
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_7f_ge10 _ hy_ge10 hy_lt25, Bool.false_or,
            decide_eq_true hy_ge10, Bool.true_and] at hM; exact hM
      have hbm_t : bm.testBit (natOfF2 x - 10) = true := by
        rw [hres.2.2, ← hsthi.2]
        exact stabMapC_testBit fl c m15 (natOfF2 (affMap 1 0 sc sd 0 sty x) - 10) (by omega) hy_bit
      have hbm_f := hbit_f.2; rw [decide_eq_true hge10, Bool.true_and, hbm_t] at hbm_f; cases hbm_f
  exact ⟨ψ3, isNormalized_comp_aff ψ2' hψ2'_norm 1 0 sc sd 0 sty hdet3,
    (purity_comp_aff ψ2' 1 0 sc sd 0 sty hdet3).trans hψ2'_pur,
    bm, checkWTree_getW 0x7F 10 witRootC h_wtreeC_ok bm hw_ne, hsupp3⟩

private lemma dispatch_witness (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (ψ3 : F2 → ℂ) (hψ3_norm : IsNormalized ψ3)
    (base shift bm w : Nat) (hentry : checkEntry base shift bm w = true)
    (hsupp3 : ∀ x : F2, (!(base ||| (bm <<< shift)).testBit (natOfF2 x)) = true → ψ3 x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ3 := by
  unfold checkEntry at hentry
  have hw_beq : (w == 0) = false := by
    cases h : (w == 0)
    · rfl
    · rw [h] at hentry; simp at hentry
  rw [if_neg (by rw [hw_beq]; decide)] at hentry
  set v := w - 1
  set k := v % 128
  set g := v / 128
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
  have hguard : (det == 0 || decide (k ≥ 104) || decide (a' ≥ 5)) = false := by
    by_contra h
    have ht : (det == 0 || decide (k ≥ 104) || decide (a' ≥ 5)) = true := by
      cases hval : (det == 0 || decide (k ≥ 104) || decide (a' ≥ 5))
      · exact absurd hval h
      · rfl
    rw [if_pos ht] at hentry; cases hentry
  rw [if_neg (by rw [hguard]; decide)] at hentry
  unfold check25 at hentry
  have hdet_nat : det ≠ 0 := by intro h0; simp [h0] at hguard
  have hk104 : k < 104 := by
    by_contra hge; have : decide (k ≥ 104) = true := decide_eq_true (by omega); simp [this] at hguard
  have ha5 : a' < 5 := by
    by_contra hge; have : decide (a' ≥ 5) = true := decide_eq_true (by omega); simp [this] at hguard
  have hdet4 : (a' : ZMod 5) * (d : ZMod 5) - (b' : ZMod 5) * (c : ZMod 5) ≠ 0 :=
    det_nat_ne_zero a' b' c d ha5 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hdet_nat
  let ψ4 : F2 → ℂ := fun x =>
    ψ3 (affMap (a' : ZMod 5) (b' : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x)
  have hψ4_norm : IsNormalized ψ4 := isNormalized_comp_aff ψ3 hψ3_norm _ _ _ _ _ _ hdet4
  have hψ4_pur : purity ψ4 = purity ψ3 := purity_comp_aff ψ3 _ _ _ _ _ _ hdet4
  let cm := canonMasks.getD k 0
  have hsupp4 : ∀ x : F2, !cm.testBit (5 * (x 0).val + (x 1).val) = true → ψ4 x = 0 := by
    intro x hx; apply hsupp3; rw [natOfF2_affMap_nat]
    have hx' : (!cm.testBit (natOfF2 x)) = true := by
      change (!decide (cm.testBit (natOfF2 x) = true)) = true at hx
      cases hb : cm.testBit (natOfF2 x) <;> simp [hb] at hx ⊢
    exact check25_go_spec a' b' c d tx ty cm (base ||| (bm <<< shift)) 25 hentry (natOfF2 x) (natOfF2_lt x) hx'
  rw [← hψ4_pur]
  rcases canonMasks_mem_groups k hk104 with hm | hm | hm | hm
  · exact h1 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h2 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h3 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h4 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩

end
end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 h4 ψ hψ hcard15 _ _ _ hNoEmp _ _ _ _ hNoInt hNoPar hEx5
  rcases reduce_h3_step1 ψ hψ hcard15 hNoEmp hNoInt hNoPar hEx5 with
    ⟨ψ1, hψ1_norm, hψ1_pur, hcard15_1, hrow0, hU, hNE⟩
  rw [← hψ1_pur]
  have hsum10 := row_sum_10 ψ1 hcard15_1 hrow0
  have hle4 : ∀ r : ZMod 5, r ≠ 0 → (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card ≤ 4 := by
    intro r hr
    have := hU 1 0 r (Or.inl (by decide)) (fun h => hr h.2)
    convert this using 2; ext x; simp
  by_cases h4ex : ∃ r : ZMod 5, r ≠ 0 ∧ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card = 4
  · rcases h4ex with ⟨r0, hr0, hc4⟩
    rcases reduce_h3_caseA ψ1 hψ1_norm hcard15_1 hrow0 hU hNE r0 hr0 hc4 with
      ⟨ψ3, hψ3_norm, hψ3_pur, bm, hentry, hsupp3⟩
    rw [← hψ3_pur]
    exact dispatch_witness h1 h2 h3 h4 ψ3 hψ3_norm 0x3DF 10 bm (getW witRootA bm) hentry hsupp3
  · push Not at h4ex
    have hMax3 : ∀ r : ZMod 5, r ≠ 0 → (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card ≤ 3 := by
      intro r hr; have := hle4 r hr; have := h4ex r hr; omega
    by_cases h1ex : ∃ r : ZMod 5, r ≠ 0 ∧ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card = 1
    · rcases h1ex with ⟨r0, hr0, hc1⟩
      rcases reduce_h3_caseB ψ1 hψ1_norm hcard15_1 hrow0 hU hNE hMax3 r0 hr0 hc1 with
        ⟨ψ3, hψ3_norm, hψ3_pur, bm, hentry, hsupp3⟩
      rw [← hψ3_pur]
      exact dispatch_witness h1 h2 h3 h4 ψ3 hψ3_norm 0x703F 15 bm (getW witRootB bm) hentry hsupp3
    · push Not at h1ex
      have hc1_le := hMax3 1 (by decide); have hc2_le := hMax3 2 (by decide)
      have hc3_le := hMax3 3 (by decide); have hc4_le := hMax3 4 (by decide)
      have hc1_ne1 := h1ex 1 (by decide); have hc2_ne1 := h1ex 2 (by decide)
      have hc3_ne1 := h1ex 3 (by decide); have hc4_ne1 := h1ex 4 (by decide)
      have hRange : ∀ r : ZMod 5, r ≠ 0 →
          2 ≤ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card ∧
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card ≤ 3 := by
        intro r hr
        have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
          have hall : ∀ u : ZMod 5, u ≠ 0 → u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by decide
          exact hall r hr
        rcases hcases with rfl | rfl | rfl | rfl <;> omega
      have h2ex : ∃ r : ZMod 5, r ≠ 0 ∧ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = r).card = 2 := by
        by_contra hno2; push Not at hno2
        have := hno2 1 (by decide); have := hno2 2 (by decide)
        have := hno2 3 (by decide); have := hno2 4 (by decide); omega
      rcases h2ex with ⟨r0, hr0, hc2⟩
      rcases reduce_h3_caseC ψ1 hψ1_norm hcard15_1 hrow0 hU hNE hRange r0 hr0 hc2 with
        ⟨ψ3, hψ3_norm, hψ3_pur, bm, hentry, hsupp3⟩
      rw [← hψ3_pur]
      exact dispatch_witness h1 h2 h3 h4 ψ3 hψ3_norm 0x7F 10 bm (getW witRootC bm) hentry hsupp3

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
