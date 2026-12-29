import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @derek1403, @justinehler
-- Affine-orbit classification of all 162 int55 orbits (|supp psi| = 15, no two parallel 5-lines,
-- two intersecting 5-lines). Maps the two intersecting 5-lines to x 0 = 0 and x 1 = 0 (9 fixed points),
-- leaving 6 points in {1..4} x {1..4}. Reducing modulo the 32-element stabilizer leaves just 250
-- canonical 6-subsets, each mapped via an explicit verified AGL(2,5) witness into one of the 162
-- canonical H2 masks, partitioned into four groups (41, 41, 40, 40).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x010bdff, 0x010beff, 0x010bf7f, 0x010bfbf, 0x010bfef, 0x010bff7, 0x010bffd, 0x0119dff, 0x0119eff, 0x0119f7f, 0x0119fef, 0x0119ff7, 0x0119ffb, 0x011adff, 0x011aeff, 0x011af7f, 0x011afbf, 0x011afef, 0x011aff7, 0x011affb, 0x011affd, 0x011b5ff, 0x011b6ff, 0x011b77f, 0x011b7bf, 0x011b7df, 0x011b7ef, 0x011b7f7, 0x011b7fb, 0x011b7fd, 0x011b7fe, 0x011b9ff, 0x011bb7f, 0x011bbdf, 0x011bbf7, 0x011bbfb, 0x011bbfd, 0x011bbfe, 0x011bd7f, 0x011bdbf, 0x011bddf] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011bdf7, 0x011bdfb, 0x011bdfd, 0x011be7f, 0x011bebf, 0x011bf3f, 0x011bf5f, 0x011bf77, 0x011bf7b, 0x011bf7d, 0x011bf9f, 0x011bfb7, 0x011bfbb, 0x011bfbd, 0x011bfeb, 0x011bfed, 0x011bff3, 0x011bff5, 0x011bff6, 0x011bff9, 0x011bffa, 0x011bffc, 0x011e5ff, 0x011e6ff, 0x011e77f, 0x011e7f7, 0x011e7fb, 0x011e7fd, 0x011ecff, 0x011ed7f, 0x011edbf, 0x011eebf, 0x011ef3f, 0x011efe7, 0x011efed, 0x011eff9, 0x011f4ff, 0x011f57f, 0x011f5f7, 0x011f5fb, 0x011f6bf] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011f73f, 0x011f777, 0x011f77b, 0x011f77d, 0x011f7e7, 0x011f7eb, 0x011f7ed, 0x011f7f3, 0x011f7f5, 0x011fcf7, 0x011fcfb, 0x011fcfd, 0x011fd6f, 0x011fd77, 0x011fd7d, 0x011fd7e, 0x011fded, 0x011fdf3, 0x011fdf5, 0x011fe7d, 0x011feaf, 0x011feb7, 0x011febb, 0x011febd, 0x011fee7, 0x011feeb, 0x011feed, 0x011fef9, 0x011ff2f, 0x011ff37, 0x011ff3b, 0x011ff67, 0x011ff6d, 0x011ff75, 0x011ff76, 0x011ff79, 0x011ff7a, 0x011ff7c, 0x0139f3f, 0x0139f5f] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x0139f7b, 0x0139f7d, 0x0139ffa, 0x013adbf, 0x013af3f, 0x013afed, 0x013aff3, 0x013b57f, 0x013b5fb, 0x013b73f, 0x013b77b, 0x013b7b7, 0x013b7f3, 0x013b7f6, 0x013b7fa, 0x013bbf6, 0x013bf37, 0x013bf73, 0x013cd7f, 0x013cddf, 0x013cfed, 0x013d57f, 0x013d5fb, 0x013d5fd, 0x013ddf9, 0x013df79, 0x013df7a, 0x013eef9, 0x031977f, 0x03197bf, 0x03197fb, 0x031a7f7, 0x031b73f, 0x031bbf6, 0x031d57f, 0x031d5bf, 0x031d5fd, 0x031dd3f, 0x031f5bd, 0x032e7ed] : List Nat),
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

private def g1Masks : List Nat := [0x010bdff, 0x010beff, 0x010bf7f, 0x010bfbf, 0x010bfef, 0x010bff7, 0x010bffd, 0x0119dff, 0x0119eff, 0x0119f7f, 0x0119fef, 0x0119ff7, 0x0119ffb, 0x011adff, 0x011aeff, 0x011af7f, 0x011afbf, 0x011afef, 0x011aff7, 0x011affb, 0x011affd, 0x011b5ff, 0x011b6ff, 0x011b77f, 0x011b7bf, 0x011b7df, 0x011b7ef, 0x011b7f7, 0x011b7fb, 0x011b7fd, 0x011b7fe, 0x011b9ff, 0x011bb7f, 0x011bbdf, 0x011bbf7, 0x011bbfb, 0x011bbfd, 0x011bbfe, 0x011bd7f, 0x011bdbf, 0x011bddf]
private def g2Masks : List Nat := [0x011bdf7, 0x011bdfb, 0x011bdfd, 0x011be7f, 0x011bebf, 0x011bf3f, 0x011bf5f, 0x011bf77, 0x011bf7b, 0x011bf7d, 0x011bf9f, 0x011bfb7, 0x011bfbb, 0x011bfbd, 0x011bfeb, 0x011bfed, 0x011bff3, 0x011bff5, 0x011bff6, 0x011bff9, 0x011bffa, 0x011bffc, 0x011e5ff, 0x011e6ff, 0x011e77f, 0x011e7f7, 0x011e7fb, 0x011e7fd, 0x011ecff, 0x011ed7f, 0x011edbf, 0x011eebf, 0x011ef3f, 0x011efe7, 0x011efed, 0x011eff9, 0x011f4ff, 0x011f57f, 0x011f5f7, 0x011f5fb, 0x011f6bf]
private def g3Masks : List Nat := [0x011f73f, 0x011f777, 0x011f77b, 0x011f77d, 0x011f7e7, 0x011f7eb, 0x011f7ed, 0x011f7f3, 0x011f7f5, 0x011fcf7, 0x011fcfb, 0x011fcfd, 0x011fd6f, 0x011fd77, 0x011fd7d, 0x011fd7e, 0x011fded, 0x011fdf3, 0x011fdf5, 0x011fe7d, 0x011feaf, 0x011feb7, 0x011febb, 0x011febd, 0x011fee7, 0x011feeb, 0x011feed, 0x011fef9, 0x011ff2f, 0x011ff37, 0x011ff3b, 0x011ff67, 0x011ff6d, 0x011ff75, 0x011ff76, 0x011ff79, 0x011ff7a, 0x011ff7c, 0x0139f3f, 0x0139f5f]
private def g4Masks : List Nat := [0x0139f7b, 0x0139f7d, 0x0139ffa, 0x013adbf, 0x013af3f, 0x013afed, 0x013aff3, 0x013b57f, 0x013b5fb, 0x013b73f, 0x013b77b, 0x013b7b7, 0x013b7f3, 0x013b7f6, 0x013b7fa, 0x013bbf6, 0x013bf37, 0x013bf73, 0x013cd7f, 0x013cddf, 0x013cfed, 0x013d57f, 0x013d5fb, 0x013d5fd, 0x013ddf9, 0x013df79, 0x013df7a, 0x013eef9, 0x031977f, 0x03197bf, 0x03197fb, 0x031a7f7, 0x031b73f, 0x031bbf6, 0x031d57f, 0x031d5bf, 0x031d5fd, 0x031dd3f, 0x031f5bd, 0x032e7ed]

private def canonMasks : List Nat :=
  g1Masks ++ g2Masks ++ g3Masks ++ g4Masks

private def witRoot : WTree := (WTree.N 1650 2518564 (WTree.N 845 1620583 (WTree.N 438 954663 (WTree.N 366 806425 (WTree.N 318 954634 (WTree.N 126 806404 (WTree.N 123 806402 (WL 119 806401) (WL 125 806403)) (WTree.N 315 806409 (WL 311 192008) (WL 317 806410))) (WTree.N 350 806417 (WTree.N 347 806415 (WL 343 806414) (WL 349 806416)) (WTree.N 363 806423 (WL 359 806422) (WL 365 806424)))) (WTree.N 413 288267 (WTree.N 378 806446 (WTree.N 374 806440 (WL 373 806439) (WL 377 806445)) (WTree.N 407 954656 (WL 380 806447) (WL 411 954658))) (WTree.N 429 954649 (WTree.N 423 954646 (WL 414 954657) (WL 427 954650)) (WTree.N 435 954665 (WL 430 954648) (WL 437 954664))))) (WTree.N 486 954703 (WTree.N 467 806470 (WTree.N 455 806464 (WTree.N 442 954672 (WL 441 954676) (WL 444 954671)) (WTree.N 461 806466 (WL 459 806465) (WL 462 198698))) (WTree.N 474 806473 (WTree.N 470 806472 (WL 469 416071) (WL 473 448276)) (WTree.N 483 806478 (WL 476 806474) (WL 485 806479)))) (WTree.N 813 1614177 (WTree.N 795 1607772 (WTree.N 490 806482 (WL 489 358706) (WL 492 806483)) (WTree.N 798 1607774 (WL 797 1607773) (WL 811 288607))) (WTree.N 828 806521 (WTree.N 825 288611 (WL 814 1614176) (WL 826 3973730)) (WTree.N 843 1620586 (WL 839 1620584) WTree.L))))) (WTree.N 966 2480009 (WTree.N 915 448630 (WTree.N 873 358741 (WTree.N 858 1935411 (WTree.N 854 192126 (WL 846 1620585) (WL 857 2557309)) (WTree.N 869 192130 (WL 860 806527) (WL 870 2019102))) (WTree.N 903 1640048 (WTree.N 876 806532 (WL 874 2415489) (WL 888 2428229)) (WTree.N 909 1626992 (WL 907 1626993) (WL 910 1626991)))) (WTree.N 937 358769 (WTree.N 922 2415488 (WTree.N 918 2480008 (WL 917 806541) (WL 921 1955643)) (WTree.N 933 806544 (WL 924 967764) (WL 934 2480007))) (WTree.N 948 2479900 (WTree.N 945 2408972 (WL 940 2473615) (WL 946 2415378)) (WTree.N 963 1929019 (WL 952 2428228) (WL 965 922509))))) (WTree.N 1581 1614182 (WTree.N 993 2557196 (WTree.N 977 2408973 (WTree.N 970 1935484 (WL 969 358774) (WL 972 922510)) (WTree.N 980 2479903 (WL 978 2415381) (WL 984 2428227))) (WTree.N 1563 1756001 (WTree.N 996 2479901 (WL 994 2415379) (WL 1000 2909494)) (WTree.N 1566 1756000 (WL 1565 237351) (WL 1579 276011)))) (WTree.N 1625 237334 (WTree.N 1596 1948190 (WTree.N 1593 237442 (WL 1582 224824) (WL 1594 877444)) (WTree.N 1621 237356 (WL 1619 877434) (WL 1622 416589))) (WTree.N 1637 256569 (WTree.N 1628 237352 (WL 1626 877433) (WL 1635 256539)) (WTree.N 1641 237443 (WL 1638 224773) WTree.L)))))) (WTree.N 4550 198684 (WTree.N 1937 2409018 (WTree.N 1836 1614196 (WTree.N 1714 2518566 (WTree.N 1685 2421903 (WTree.N 1656 2428190 (WL 1652 2479909) (WL 1683 2409095)) (WTree.N 1689 877456 (WL 1686 2480010) (WL 1713 2408988))) (WTree.N 1818 1607781 (WTree.N 1720 2428189 (WL 1716 2479907) (WL 1817 1607780)) (WTree.N 1833 1614195 (WL 1820 1756004) (WL 1834 1614194)))) (WTree.N 1892 2019133 (WTree.N 1865 1620589 (WTree.N 1861 544363 (WL 1848 2441306) (WL 1862 2019135)) (WTree.N 1868 1620588 (WL 1866 1620590) (WL 1880 2428251))) (WTree.N 1926 1640053 (WTree.N 1923 634636 (WL 1896 2428249) (WL 1925 1640052)) (WTree.N 1930 1640055 (WL 1929 1640054) (WL 1932 1640056))))) (WTree.N 4398 806552 (WTree.N 1968 2408966 (WTree.N 1953 2409019 (WTree.N 1940 2479932 (WL 1938 2415436) (WL 1944 2428250)) (WTree.N 1956 2479930 (WL 1954 2415435) (WL 1960 2428248))) (WTree.N 1992 2428247 (WTree.N 1986 1929015 (WL 1985 1929021) (WL 1988 2479934)) (WTree.N 4382 198796 (WL 2016 1629447) (WL 4397 192151)))) (WTree.N 4487 288409 (WTree.N 4457 358789 (WTree.N 4430 198705 (WL 4427 980614) (WL 4442 198795)) (WTree.N 4460 806555 (WL 4458 717398) (WL 4472 448410))) (WTree.N 4518 806558 (WTree.N 4502 198791 (WL 4494 198714) (WL 4517 806557)) (WTree.N 4532 416160 (WL 4524 2837405) WTree.L))))) (WTree.N 5060 2903161 (WTree.N 4773 276126 (WTree.N 4713 276113 (WTree.N 4685 3864467 (WTree.N 4584 358779 (WL 4554 198709) (WL 4683 634770)) (WTree.N 4698 231059 (WL 4686 531602) (WL 4700 231057))) (WTree.N 4750 231053 (WTree.N 4743 276128 (WL 4716 3896722) (WL 4749 276125)) (WTree.N 4758 397336 (WL 4757 2980000) (WL 4764 967792)))) (WTree.N 4820 397322 (WTree.N 4805 2979998 (WTree.N 4780 276127 (WL 4774 397467) (WL 4788 397463)) (WTree.N 4809 276112 (WL 4806 397359) (WL 4812 231056))) (WTree.N 5004 967796 (WTree.N 4997 3370397 (WL 4836 1677464) (WL 4998 531599)) (WTree.N 5028 2837406 (WL 5012 967776) WTree.L)))) (WTree.N 5544 391062 (WTree.N 5226 980570 (WTree.N 5166 3278745 (WTree.N 5163 276068 (WL 5064 358804) (WL 5165 3679893)) (WTree.N 5180 518747 (WL 5178 3019168) (WL 5225 474705))) (WTree.N 5290 276069 (WTree.N 5286 244382 (WL 5283 3858017) (WL 5289 276048)) (WTree.N 5298 1954715 (WL 5292 244383) (WL 5346 1929092)))) (WTree.N 5796 244385 (WTree.N 5769 276047 (WTree.N 5765 2535325 (WL 5736 1878676) (WL 5766 2554781)) (WTree.N 5778 1929112 (WL 5777 1929113) (WL 5784 357020))) (WTree.N 6245 756051 (WTree.N 5826 1928985 (WL 5825 1928989) (WL 6017 634637)) (WTree.N 6564 193186 (WL 6309 858270) WTree.L)))))))

private def dirLineMasks : List (List Nat) :=
  [[31, 992, 31744, 1015808, 32505856], [1082401, 2164802, 4329604, 8659208, 17318416], [2236929, 4472866, 8913988, 16812168, 1118480], [8470657, 2625576, 16909570, 4235344, 1313284], [4720897, 16850980, 2360464, 8425986, 1196104], [17043521, 8521776, 4261384, 2146564, 1581186]]

private def pop16 (m : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | n + 1, acc => go n (if m.testBit n then acc + 1 else acc)
  go 16 0

private def m16To25 (m16 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      let acc' :=
        if m16.testBit i then
          acc ||| (1 <<< (5 * (1 + i / 4) + (1 + i % 4)))
        else acc
      go i acc'
  go 16 0x010843F

private def noPar55 (M : Nat) : Bool :=
  dirLineMasks.all fun grp =>
    (grp.foldl (fun c lm => if (M &&& lm) == lm then c + 1 else c) 0) < 2

private def stabMap16 (sw s0 s1 m16 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
      let acc' :=
        if m16.testBit i then
          let x := 1 + i / 4
          let y := 1 + i % 4
          let nx := if sw == 1 then (s0 * y) % 5 else (s0 * x) % 5
          let ny := if sw == 1 then (s1 * x) % 5 else (s1 * y) % 5
          acc ||| (1 <<< ((nx - 1) * 4 + (ny - 1)))
        else acc
      go i acc'
  go 16 0

private def minStab (a b : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  if a.1 ≤ b.1 then a else b

private def bestStabOf (f : Nat → Nat → Nat → Nat) : Nat × Nat × Nat × Nat :=
  (minStab (minStab (minStab (minStab (minStab (f 0 1 1, 0, 1, 1) (f 0 1 2, 0, 1, 2)) (minStab (f 0 1 3, 0, 1, 3) (f 0 1 4, 0, 1, 4))) (minStab (minStab (f 0 2 1, 0, 2, 1) (f 0 2 2, 0, 2, 2)) (minStab (f 0 2 3, 0, 2, 3) (f 0 2 4, 0, 2, 4)))) (minStab (minStab (minStab (f 0 3 1, 0, 3, 1) (f 0 3 2, 0, 3, 2)) (minStab (f 0 3 3, 0, 3, 3) (f 0 3 4, 0, 3, 4))) (minStab (minStab (f 0 4 1, 0, 4, 1) (f 0 4 2, 0, 4, 2)) (minStab (f 0 4 3, 0, 4, 3) (f 0 4 4, 0, 4, 4))))) (minStab (minStab (minStab (minStab (f 1 1 1, 1, 1, 1) (f 1 1 2, 1, 1, 2)) (minStab (f 1 1 3, 1, 1, 3) (f 1 1 4, 1, 1, 4))) (minStab (minStab (f 1 2 1, 1, 2, 1) (f 1 2 2, 1, 2, 2)) (minStab (f 1 2 3, 1, 2, 3) (f 1 2 4, 1, 2, 4)))) (minStab (minStab (minStab (f 1 3 1, 1, 3, 1) (f 1 3 2, 1, 3, 2)) (minStab (f 1 3 3, 1, 3, 3) (f 1 3 4, 1, 3, 4))) (minStab (minStab (f 1 4 1, 1, 4, 1) (f 1 4 2, 1, 4, 2)) (minStab (f 1 4 3, 1, 4, 3) (f 1 4 4, 1, 4, 4))))))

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
    let k := v % 256
    let g := v / 256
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
    if det == 0 || k >= 162 || a >= 5 then false
    else
      let cm := canonMasks.getD k 0
      let M := m16To25 bm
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

private def checkOne (m16 : Nat) : Bool :=
  if pop16 m16 != 6 then true
  else if !noPar55 (m16To25 m16) then true
  else
    let bm := (bestStabOf (fun sw s0 s1 => stabMap16 sw s0 s1 m16)).1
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

private lemma h_chk_0 : checkPow2 0 10 = true := by decide
private lemma h_chk_1 : checkPow2 1024 10 = true := by decide
private lemma h_chk_2 : checkPow2 2048 10 = true := by decide
private lemma h_chk_3 : checkPow2 3072 10 = true := by decide
private lemma h_chk_4 : checkPow2 4096 10 = true := by decide
private lemma h_chk_5 : checkPow2 5120 10 = true := by decide
private lemma h_chk_6 : checkPow2 6144 10 = true := by decide
private lemma h_chk_7 : checkPow2 7168 10 = true := by decide
private lemma h_chk_8 : checkPow2 8192 10 = true := by decide
private lemma h_chk_9 : checkPow2 9216 10 = true := by decide
private lemma h_chk_10 : checkPow2 10240 10 = true := by decide
private lemma h_chk_11 : checkPow2 11264 10 = true := by decide
private lemma h_chk_12 : checkPow2 12288 10 = true := by decide
private lemma h_chk_13 : checkPow2 13312 10 = true := by decide
private lemma h_chk_14 : checkPow2 14336 10 = true := by decide
private lemma h_chk_15 : checkPow2 15360 10 = true := by decide
private lemma h_chk_16 : checkPow2 16384 10 = true := by decide
private lemma h_chk_17 : checkPow2 17408 10 = true := by decide
private lemma h_chk_18 : checkPow2 18432 10 = true := by decide
private lemma h_chk_19 : checkPow2 19456 10 = true := by decide
private lemma h_chk_20 : checkPow2 20480 10 = true := by decide
private lemma h_chk_21 : checkPow2 21504 10 = true := by decide
private lemma h_chk_22 : checkPow2 22528 10 = true := by decide
private lemma h_chk_23 : checkPow2 23552 10 = true := by decide
private lemma h_chk_24 : checkPow2 24576 10 = true := by decide
private lemma h_chk_25 : checkPow2 25600 10 = true := by decide
private lemma h_chk_26 : checkPow2 26624 10 = true := by decide
private lemma h_chk_27 : checkPow2 27648 10 = true := by decide
private lemma h_chk_28 : checkPow2 28672 10 = true := by decide
private lemma h_chk_29 : checkPow2 29696 10 = true := by decide
private lemma h_chk_30 : checkPow2 30720 10 = true := by decide
private lemma h_chk_31 : checkPow2 31744 10 = true := by decide
private lemma h_chk_32 : checkPow2 32768 10 = true := by decide
private lemma h_chk_33 : checkPow2 33792 10 = true := by decide
private lemma h_chk_34 : checkPow2 34816 10 = true := by decide
private lemma h_chk_35 : checkPow2 35840 10 = true := by decide
private lemma h_chk_36 : checkPow2 36864 10 = true := by decide
private lemma h_chk_37 : checkPow2 37888 10 = true := by decide
private lemma h_chk_38 : checkPow2 38912 10 = true := by decide
private lemma h_chk_39 : checkPow2 39936 10 = true := by decide
private lemma h_chk_40 : checkPow2 40960 10 = true := by decide
private lemma h_chk_41 : checkPow2 41984 10 = true := by decide
private lemma h_chk_42 : checkPow2 43008 10 = true := by decide
private lemma h_chk_43 : checkPow2 44032 10 = true := by decide
private lemma h_chk_44 : checkPow2 45056 10 = true := by decide
private lemma h_chk_45 : checkPow2 46080 10 = true := by decide
private lemma h_chk_46 : checkPow2 47104 10 = true := by decide
private lemma h_chk_47 : checkPow2 48128 10 = true := by decide
private lemma h_chk_48 : checkPow2 49152 10 = true := by decide
private lemma h_chk_49 : checkPow2 50176 10 = true := by decide
private lemma h_chk_50 : checkPow2 51200 10 = true := by decide
private lemma h_chk_51 : checkPow2 52224 10 = true := by decide
private lemma h_chk_52 : checkPow2 53248 10 = true := by decide
private lemma h_chk_53 : checkPow2 54272 10 = true := by decide
private lemma h_chk_54 : checkPow2 55296 10 = true := by decide
private lemma h_chk_55 : checkPow2 56320 10 = true := by decide
private lemma h_chk_56 : checkPow2 57344 10 = true := by decide
private lemma h_chk_57 : checkPow2 58368 10 = true := by decide
private lemma h_chk_58 : checkPow2 59392 10 = true := by decide
private lemma h_chk_59 : checkPow2 60416 10 = true := by decide
private lemma h_chk_60 : checkPow2 61440 10 = true := by decide
private lemma h_chk_61 : checkPow2 62464 10 = true := by decide
private lemma h_chk_62 : checkPow2 63488 10 = true := by decide
private lemma h_chk_63 : checkPow2 64512 10 = true := by decide

private lemma checkOne_all (m16 : Nat) (hm : m16 < 65536) : checkOne m16 = true := by
  have hq : m16 / 1024 < 64 := by omega
  have hr : m16 % 1024 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  have heq : m16 = 1024 * (m16 / 1024) + m16 % 1024 := (Nat.div_add_mod m16 1024).symm
  rw [heq]
  set q := m16 / 1024
  interval_cases q
  · exact checkPow2_spec 10 0 h_chk_0 _ hr
  · exact checkPow2_spec 10 1024 h_chk_1 _ hr
  · exact checkPow2_spec 10 2048 h_chk_2 _ hr
  · exact checkPow2_spec 10 3072 h_chk_3 _ hr
  · exact checkPow2_spec 10 4096 h_chk_4 _ hr
  · exact checkPow2_spec 10 5120 h_chk_5 _ hr
  · exact checkPow2_spec 10 6144 h_chk_6 _ hr
  · exact checkPow2_spec 10 7168 h_chk_7 _ hr
  · exact checkPow2_spec 10 8192 h_chk_8 _ hr
  · exact checkPow2_spec 10 9216 h_chk_9 _ hr
  · exact checkPow2_spec 10 10240 h_chk_10 _ hr
  · exact checkPow2_spec 10 11264 h_chk_11 _ hr
  · exact checkPow2_spec 10 12288 h_chk_12 _ hr
  · exact checkPow2_spec 10 13312 h_chk_13 _ hr
  · exact checkPow2_spec 10 14336 h_chk_14 _ hr
  · exact checkPow2_spec 10 15360 h_chk_15 _ hr
  · exact checkPow2_spec 10 16384 h_chk_16 _ hr
  · exact checkPow2_spec 10 17408 h_chk_17 _ hr
  · exact checkPow2_spec 10 18432 h_chk_18 _ hr
  · exact checkPow2_spec 10 19456 h_chk_19 _ hr
  · exact checkPow2_spec 10 20480 h_chk_20 _ hr
  · exact checkPow2_spec 10 21504 h_chk_21 _ hr
  · exact checkPow2_spec 10 22528 h_chk_22 _ hr
  · exact checkPow2_spec 10 23552 h_chk_23 _ hr
  · exact checkPow2_spec 10 24576 h_chk_24 _ hr
  · exact checkPow2_spec 10 25600 h_chk_25 _ hr
  · exact checkPow2_spec 10 26624 h_chk_26 _ hr
  · exact checkPow2_spec 10 27648 h_chk_27 _ hr
  · exact checkPow2_spec 10 28672 h_chk_28 _ hr
  · exact checkPow2_spec 10 29696 h_chk_29 _ hr
  · exact checkPow2_spec 10 30720 h_chk_30 _ hr
  · exact checkPow2_spec 10 31744 h_chk_31 _ hr
  · exact checkPow2_spec 10 32768 h_chk_32 _ hr
  · exact checkPow2_spec 10 33792 h_chk_33 _ hr
  · exact checkPow2_spec 10 34816 h_chk_34 _ hr
  · exact checkPow2_spec 10 35840 h_chk_35 _ hr
  · exact checkPow2_spec 10 36864 h_chk_36 _ hr
  · exact checkPow2_spec 10 37888 h_chk_37 _ hr
  · exact checkPow2_spec 10 38912 h_chk_38 _ hr
  · exact checkPow2_spec 10 39936 h_chk_39 _ hr
  · exact checkPow2_spec 10 40960 h_chk_40 _ hr
  · exact checkPow2_spec 10 41984 h_chk_41 _ hr
  · exact checkPow2_spec 10 43008 h_chk_42 _ hr
  · exact checkPow2_spec 10 44032 h_chk_43 _ hr
  · exact checkPow2_spec 10 45056 h_chk_44 _ hr
  · exact checkPow2_spec 10 46080 h_chk_45 _ hr
  · exact checkPow2_spec 10 47104 h_chk_46 _ hr
  · exact checkPow2_spec 10 48128 h_chk_47 _ hr
  · exact checkPow2_spec 10 49152 h_chk_48 _ hr
  · exact checkPow2_spec 10 50176 h_chk_49 _ hr
  · exact checkPow2_spec 10 51200 h_chk_50 _ hr
  · exact checkPow2_spec 10 52224 h_chk_51 _ hr
  · exact checkPow2_spec 10 53248 h_chk_52 _ hr
  · exact checkPow2_spec 10 54272 h_chk_53 _ hr
  · exact checkPow2_spec 10 55296 h_chk_54 _ hr
  · exact checkPow2_spec 10 56320 h_chk_55 _ hr
  · exact checkPow2_spec 10 57344 h_chk_56 _ hr
  · exact checkPow2_spec 10 58368 h_chk_57 _ hr
  · exact checkPow2_spec 10 59392 h_chk_58 _ hr
  · exact checkPow2_spec 10 60416 h_chk_59 _ hr
  · exact checkPow2_spec 10 61440 h_chk_60 _ hr
  · exact checkPow2_spec 10 62464 h_chk_61 _ hr
  · exact checkPow2_spec 10 63488 h_chk_62 _ hr
  · exact checkPow2_spec 10 64512 h_chk_63 _ hr

private lemma checkOne_imp (m16 : Nat) (h1 : checkOne m16 = true)
    (h2 : pop16 m16 = 6) (h3 : noPar55 (m16To25 m16) = true) :
    getW witRoot (bestStabOf (fun sw s0 s1 => stabMap16 sw s0 s1 m16)).1 ≠ 0 := by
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

private lemma int_line_transform (a1 b1 r1 a2 b2 r2 : ZMod 5) (hdet : a1 * b2 - b1 * a2 ≠ 0) :
    let di : ZMod 5 := (a1 * b2 - b1 * a2)⁻¹
    (b2 * di) * (a1 * di) - (-b1 * di) * (-a2 * di) ≠ 0 ∧
    ∀ x : F2,
      let y := affMap (b2 * di) (-b1 * di) (-a2 * di) (a1 * di) ((b2 * r1 - b1 * r2) * di) ((-a2 * r1 + a1 * r2) * di) x
      a1 * y 0 + b1 * y 1 = x 0 + r1 ∧ a2 * y 0 + b2 * y 1 = x 1 + r2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hinv : (a1 * b2 - b1 * a2) * (a1 * b2 - b1 * a2)⁻¹ = 1 := mul_inv_cancel₀ hdet
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · have heq : (b2 * (a1 * b2 - b1 * a2)⁻¹) * (a1 * (a1 * b2 - b1 * a2)⁻¹) -
        (-b1 * (a1 * b2 - b1 * a2)⁻¹) * (-a2 * (a1 * b2 - b1 * a2)⁻¹) = (a1 * b2 - b1 * a2)⁻¹ := by
      linear_combination (a1 * b2 - b1 * a2)⁻¹ * hinv
    rw [heq]; exact inv_ne_zero hdet
  · change a1 * (b2 * (a1 * b2 - b1 * a2)⁻¹ * x 0 + -b1 * (a1 * b2 - b1 * a2)⁻¹ * x 1 + (b2 * r1 - b1 * r2) * (a1 * b2 - b1 * a2)⁻¹) +
      b1 * (-a2 * (a1 * b2 - b1 * a2)⁻¹ * x 0 + a1 * (a1 * b2 - b1 * a2)⁻¹ * x 1 + (-a2 * r1 + a1 * r2) * (a1 * b2 - b1 * a2)⁻¹) = x 0 + r1
    linear_combination (x 0 + r1) * hinv
  · change a2 * (b2 * (a1 * b2 - b1 * a2)⁻¹ * x 0 + -b1 * (a1 * b2 - b1 * a2)⁻¹ * x 1 + (b2 * r1 - b1 * r2) * (a1 * b2 - b1 * a2)⁻¹) +
      b2 * (-a2 * (a1 * b2 - b1 * a2)⁻¹ * x 0 + a1 * (a1 * b2 - b1 * a2)⁻¹ * x 1 + (-a2 * r1 + a1 * r2) * (a1 * b2 - b1 * a2)⁻¹) = x 1 + r2
    linear_combination (x 1 + r2) * hinv

private lemma noPar55_comp_aff (ψ : F2 → ℂ)
    (hNoPar : ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4)
    (a0 b0 c0 d0 tx0 ty0 : ZMod 5) (hdet : a0 * d0 - b0 * c0 ≠ 0) :
    ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4 := by
  classical
  intro a b r0 r1 hab hr10 hc0
  let e := affEquiv a0 b0 c0 d0 tx0 ty0 hdet
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a0 * d0 - b0 * c0)⁻¹
  let a' := a * (d0 * detInv) + b * (-c0 * detInv)
  let b' := a * (-b0 * detInv) + b * (a0 * detInv)
  let r0' := r0 + a' * tx0 + b' * ty0
  let r1' := r1 + a' * tx0 + b' * ty0
  have hab' : a' ≠ 0 ∨ b' ≠ 0 := by
    by_contra h
    push Not at h
    have hinv : (a0 * d0 - b0 * c0) * detInv = 1 := mul_inv_cancel₀ hdet
    have ha0 : a = 0 := by
      have : a = a0 * a' + c0 * b' := by dsimp only [a', b']; linear_combination -a * hinv
      rw [this, h.1, h.2]; ring
    have hb0 : b = 0 := by
      have : b = b0 * a' + d0 * b' := by dsimp only [a', b']; linear_combination -b * hinv
      rw [this, h.1, h.2]; ring
    exact hab.elim (fun ha => ha ha0) (fun hb => hb hb0)
  have hr10' : r1' ≠ r0' := by
    intro heq
    apply hr10
    dsimp only [r0', r1'] at heq
    linear_combination heq
  have hcard : ∀ r : ZMod 5,
      (Finset.univ.filter fun x : F2 => ψ (affMap a0 b0 c0 d0 tx0 ty0 x) ≠ 0 ∧ a * x 0 + b * x 1 = r).card =
      (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ a' * y 0 + b' * y 1 = r + a' * tx0 + b' * ty0).card := by
    intro r
    have hinv : (a0 * d0 - b0 * c0) * detInv = 1 := mul_inv_cancel₀ hdet
    have hlin : ∀ x : F2, a' * (affMap a0 b0 c0 d0 tx0 ty0 x) 0 + b' * (affMap a0 b0 c0 d0 tx0 ty0 x) 1 = r + a' * tx0 + b' * ty0 ↔
        a * x 0 + b * x 1 = r := by
      intro x
      have heq : a' * (affMap a0 b0 c0 d0 tx0 ty0 x) 0 + b' * (affMap a0 b0 c0 d0 tx0 ty0 x) 1 - (r + a' * tx0 + b' * ty0) =
          a * x 0 + b * x 1 - r := by
        change a' * (a0 * x 0 + b0 * x 1 + tx0) + b' * (c0 * x 0 + d0 * x 1 + ty0) - (r + a' * tx0 + b' * ty0) = _
        dsimp only [a', b']; linear_combination (a * x 0 + b * x 1) * hinv
      constructor
      · intro hh; linear_combination hh - heq
      · intro hh; linear_combination hh + heq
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
        change a' * (e (e.symm y)) 0 + b' * (e (e.symm y)) 1 = r + a' * tx0 + b' * ty0
        rw [e.apply_symm_apply]; exact hy.2
      exact ⟨hy1, hy2⟩
  rw [hcard r0] at hc0
  rw [hcard r1]
  exact hNoPar a' b' r0' r1' hab' hr10' hc0

private lemma pop16_go_eq (m : Nat) :
    ∀ n acc, pop16.go m n acc = acc + ((Finset.range n).filter fun i => m.testBit i = true).card
  | 0, acc => by simp [pop16.go]
  | n + 1, acc => by
    unfold pop16.go
    rw [pop16_go_eq m n, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

private lemma m16To25_testBit (m16 : Nat) (x : F2) :
    (m16To25 m16).testBit (natOfF2 x) =
      if x 0 = 0 ∨ x 1 = 0 then true else m16.testBit (((x 0).val - 1) * 4 + ((x 1).val - 1)) := by
  have hgo : ∀ k acc, k ≤ 16 →
      (m16To25.go m16 k acc).testBit (natOfF2 x) =
        (acc.testBit (natOfF2 x) ||
          (if x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ ((x 0).val - 1) * 4 + ((x 1).val - 1) < k
           then m16.testBit (((x 0).val - 1) * 4 + ((x 1).val - 1)) else false)) := by
    intro k; induction k with
    | zero => intro acc _; simp [m16To25.go]
    | succ j ih =>
      intro acc hj
      unfold m16To25.go
      rw [ih _ (by omega)]
      have hpos : ∀ i < 16, 5 * (1 + i / 4) + (1 + i % 4) = natOfF2 x ↔
          x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ ((x 0).val - 1) * 4 + ((x 1).val - 1) = i := by
        have hall : ∀ (i : Fin 16) (u : F2),
            5 * (1 + i.val / 4) + (1 + i.val % 4) = natOfF2 u ↔
              u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ ((u 0).val - 1) * 4 + ((u 1).val - 1) = i.val := by decide
        intro i hi; exact hall ⟨i, hi⟩ x
      by_cases hhit : x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ ((x 0).val - 1) * 4 + ((x 1).val - 1) = j
      · have hposj : 5 * (1 + j / 4) + (1 + j % 4) = natOfF2 x := (hpos j (by omega)).mpr hhit
        have hlt_f : ¬(x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ ((x 0).val - 1) * 4 + ((x 1).val - 1) < j) := by omega
        have hlt_t : x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ ((x 0).val - 1) * 4 + ((x 1).val - 1) < j + 1 := ⟨hhit.1, hhit.2.1, by omega⟩
        rw [if_neg hlt_f, if_pos hlt_t, Bool.or_false, hhit.2.2]
        by_cases hbj : m16.testBit j = true
        · rw [if_pos hbj, Nat.testBit_or, hposj, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true, hbj, Bool.or_true]
        · have hbf : m16.testBit j = false := Bool.eq_false_iff.mpr hbj
          rw [if_neg hbj, hbf, Bool.or_false]
      · have hne : 5 * (1 + j / 4) + (1 + j % 4) ≠ natOfF2 x := fun heq => hhit ((hpos j (by omega)).mp heq)
        have hiff : (x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ ((x 0).val - 1) * 4 + ((x 1).val - 1) < j) ↔
            (x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ ((x 0).val - 1) * 4 + ((x 1).val - 1) < j + 1) := by
          constructor
          · intro h; exact ⟨h.1, h.2.1, by omega⟩
          · intro h
            refine ⟨h.1, h.2.1, ?_⟩
            by_contra hge
            exact hhit ⟨h.1, h.2.1, by omega⟩
        have hbit_eq : (if m16.testBit j = true then acc ||| 1 <<< (5 * (1 + j / 4) + (1 + j % 4)) else acc).testBit (natOfF2 x) =
            acc.testBit (natOfF2 x) := by
          by_cases hbj : m16.testBit j = true
          · rw [if_pos hbj, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                decide_eq_false hne, Bool.or_false]
          · rw [if_neg hbj]
        rw [hbit_eq]
        simp only [hiff]
  unfold m16To25
  rw [hgo 16 0x010843F (le_refl _)]
  have hbase : (0x010843F : Nat).testBit (natOfF2 x) = decide (x 0 = 0 ∨ x 1 = 0) := by
    have hall : ∀ u : F2, (0x010843F : Nat).testBit (natOfF2 u) = decide (u 0 = 0 ∨ u 1 = 0) := by decide
    exact hall x
  rw [hbase]
  by_cases h01 : x 0 = 0 ∨ x 1 = 0
  · rw [if_pos h01, decide_eq_true h01, Bool.true_or]
  · rw [if_neg h01, decide_eq_false h01, Bool.false_or]
    have hne : x 0 ≠ 0 ∧ x 1 ≠ 0 := by tauto
    have hlt16 : ((x 0).val - 1) * 4 + ((x 1).val - 1) < 16 := by
      have h0 := ZMod.val_lt (x 0); have h1 := ZMod.val_lt (x 1); omega
    rw [if_pos ⟨hne.1, hne.2, hlt16⟩]

private lemma stabMap16_lt (sw s0 s1 m16 : Nat) (hsw : sw = 0 ∨ sw = 1)
    (hs01 : 1 ≤ s0) (hs04 : s0 ≤ 4) (hs11 : 1 ≤ s1) (hs14 : s1 ≤ 4) :
    stabMap16 sw s0 s1 m16 < 2 ^ 16 := by
  have hexp_all : ∀ (sw' : Fin 2) (s0' s1' : Fin 5) (j : Fin 16), 1 ≤ s0'.val → 1 ≤ s1'.val →
      let x := 1 + j.val / 4
      let y := 1 + j.val % 4
      let nx := if sw'.val == 1 then (s0'.val * y) % 5 else (s0'.val * x) % 5
      let ny := if sw'.val == 1 then (s1'.val * x) % 5 else (s1'.val * y) % 5
      (nx - 1) * 4 + (ny - 1) < 16 := by decide
  have hgo : ∀ i, i ≤ 16 → ∀ a, a < 2 ^ 16 → stabMap16.go sw s0 s1 m16 i a < 2 ^ 16 := by
    intro i; induction i with
    | zero => intro _ a ha; exact ha
    | succ j ih =>
      intro hj a ha; unfold stabMap16.go; apply ih (by omega)
      by_cases hb : m16.testBit j = true
      · rw [if_pos hb]
        apply Nat.or_lt_two_pow ha
        have hexp := hexp_all ⟨sw, by omega⟩ ⟨s0, by omega⟩ ⟨s1, by omega⟩ ⟨j, by omega⟩ hs01 hs11
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) hexp
      · rw [if_neg hb]; exact ha
  exact hgo 16 (le_refl _) 0 (by decide)

private lemma minStab_good {P : Nat × Nat × Nat × Nat → Prop} {a b : Nat × Nat × Nat × Nat}
    (ha : P a) (hb : P b) : P (minStab a b) := by
  unfold minStab; split_ifs <;> assumption

private lemma bestStabOf_mem (f : Nat → Nat → Nat → Nat) :
    let res := bestStabOf f
    (res.2.1 = 0 ∨ res.2.1 = 1) ∧ 1 ≤ res.2.2.1 ∧ res.2.2.1 ≤ 4 ∧
      1 ≤ res.2.2.2 ∧ res.2.2.2 ≤ 4 ∧ res.1 = f res.2.1 res.2.2.1 res.2.2.2 := by
  let good : Nat × Nat × Nat × Nat → Prop := fun acc =>
    (acc.2.1 = 0 ∨ acc.2.1 = 1) ∧ 1 ≤ acc.2.2.1 ∧ acc.2.2.1 ≤ 4 ∧
      1 ≤ acc.2.2.2 ∧ acc.2.2.2 ≤ 4 ∧ acc.1 = f acc.2.1 acc.2.2.1 acc.2.2.2
  have hleaf : ∀ sw s0 s1, (sw = 0 ∨ sw = 1) → 1 ≤ s0 → s0 ≤ 4 → 1 ≤ s1 → s1 ≤ 4 →
      good (f sw s0 s1, sw, s0, s1) :=
    fun _ _ _ h1 h2 h3 h4 h5 => ⟨h1, h2, h3, h4, h5, rfl⟩
  change good (bestStabOf f)
  unfold bestStabOf
  repeat (first | apply minStab_good | exact hleaf _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma stabMap16_testBit (sw s0 s1 m16 : Nat) (i : Nat) (hi : i < 16) (hbit : m16.testBit i = true) :
    let x := 1 + i / 4
    let y := 1 + i % 4
    let nx := if sw == 1 then (s0 * y) % 5 else (s0 * x) % 5
    let ny := if sw == 1 then (s1 * x) % 5 else (s1 * y) % 5
    (stabMap16 sw s0 s1 m16).testBit ((nx - 1) * 4 + (ny - 1)) = true := by
  have hgo : ∀ k acc,
      (i < k → (stabMap16.go sw s0 s1 m16 k acc).testBit
        (((if sw == 1 then (s0 * (1 + i % 4)) % 5 else (s0 * (1 + i / 4)) % 5) - 1) * 4 +
         ((if sw == 1 then (s1 * (1 + i / 4)) % 5 else (s1 * (1 + i % 4)) % 5) - 1)) = true) ∧
      (acc.testBit
        (((if sw == 1 then (s0 * (1 + i % 4)) % 5 else (s0 * (1 + i / 4)) % 5) - 1) * 4 +
         ((if sw == 1 then (s1 * (1 + i / 4)) % 5 else (s1 * (1 + i % 4)) % 5) - 1)) = true →
       (stabMap16.go sw s0 s1 m16 k acc).testBit
        (((if sw == 1 then (s0 * (1 + i % 4)) % 5 else (s0 * (1 + i / 4)) % 5) - 1) * 4 +
         ((if sw == 1 then (s1 * (1 + i / 4)) % 5 else (s1 * (1 + i % 4)) % 5) - 1)) = true) := by
    intro k; induction k with
    | zero => intro acc; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => h⟩
    | succ j ih =>
      intro acc; unfold stabMap16.go
      have hacc_pres : ∀ b, acc.testBit b = true →
          (if m16.testBit j = true then acc ||| 1 <<<
            (((if sw == 1 then (s0 * (1 + j % 4)) % 5 else (s0 * (1 + j / 4)) % 5) - 1) * 4 +
             ((if sw == 1 then (s1 * (1 + j / 4)) % 5 else (s1 * (1 + j % 4)) % 5) - 1)) else acc).testBit b = true := by
        intro b hb
        by_cases hbj : m16.testBit j = true
        · rw [if_pos hbj, Nat.testBit_or, hb, Bool.true_or]
        · rw [if_neg hbj]; exact hb
      refine ⟨fun hij => ?_, fun hb => (ih _).2 (hacc_pres _ hb)⟩
      by_cases heq : i = j
      · subst heq; apply (ih _).2
        rw [if_pos hbit, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true]
      · exact (ih _).1 (by omega)
  exact (hgo 16 0).1 hi

private def invZ5 (s : Nat) : ZMod 5 :=
  match s with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4

private lemma stab16_aff_inv (sw s0 s1 : Nat) (hsw : sw = 0 ∨ sw = 1)
    (hs01 : 1 ≤ s0) (hs04 : s0 ≤ 4) (hs11 : 1 ≤ s1) (hs14 : s1 ≤ 4) :
    let d0 : ZMod 5 := invZ5 s0
    let d1 : ZMod 5 := invZ5 s1
    let a : ZMod 5 := if sw = 1 then 0 else d0
    let b : ZMod 5 := if sw = 1 then d1 else 0
    let c : ZMod 5 := if sw = 1 then d0 else 0
    let d : ZMod 5 := if sw = 1 then 0 else d1
    a * d - b * c ≠ 0 ∧
    ∀ x : F2, x 0 ≠ 0 → x 1 ≠ 0 →
      let y := affMap a b c d 0 0 x
      y 0 ≠ 0 ∧ y 1 ≠ 0 ∧
      let i := ((y 0).val - 1) * 4 + ((y 1).val - 1)
      let nx := if sw == 1 then (s0 * (1 + i % 4)) % 5 else (s0 * (1 + i / 4)) % 5
      let ny := if sw == 1 then (s1 * (1 + i / 4)) % 5 else (s1 * (1 + i % 4)) % 5
      (nx - 1) * 4 + (ny - 1) = ((x 0).val - 1) * 4 + ((x 1).val - 1) := by
  have hall0 : ∀ (s0' s1' : Fin 4) (x : F2),
      let s0 := s0'.val + 1
      let s1 := s1'.val + 1
      let d0 : ZMod 5 := invZ5 s0
      let d1 : ZMod 5 := invZ5 s1
      d0 * d1 - 0 * 0 ≠ 0 ∧
      (x 0 ≠ 0 → x 1 ≠ 0 →
        let y := affMap d0 0 0 d1 0 0 x
        y 0 ≠ 0 ∧ y 1 ≠ 0 ∧
        let i := ((y 0).val - 1) * 4 + ((y 1).val - 1)
        ((s0 * (1 + i / 4)) % 5 - 1) * 4 + ((s1 * (1 + i % 4)) % 5 - 1) = ((x 0).val - 1) * 4 + ((x 1).val - 1)) := by decide
  have hall1 : ∀ (s0' s1' : Fin 4) (x : F2),
      let s0 := s0'.val + 1
      let s1 := s1'.val + 1
      let d0 : ZMod 5 := invZ5 s0
      let d1 : ZMod 5 := invZ5 s1
      0 * 0 - d1 * d0 ≠ 0 ∧
      (x 0 ≠ 0 → x 1 ≠ 0 →
        let y := affMap 0 d1 d0 0 0 0 x
        y 0 ≠ 0 ∧ y 1 ≠ 0 ∧
        let i := ((y 0).val - 1) * 4 + ((y 1).val - 1)
        ((s0 * (1 + i % 4)) % 5 - 1) * 4 + ((s1 * (1 + i / 4)) % 5 - 1) = ((x 0).val - 1) * 4 + ((x 1).val - 1)) := by decide
  rcases hsw with rfl | rfl
  · have hs0e : (s0 - 1) + 1 = s0 := by omega
    have hs1e : (s1 - 1) + 1 = s1 := by omega
    dsimp only
    refine ⟨?_, fun x hx0 hx1 => ?_⟩
    · have h := (hall0 ⟨s0 - 1, by omega⟩ ⟨s1 - 1, by omega⟩ (pair 1 1)).1
      dsimp only at h; rw [hs0e, hs1e] at h; simpa using h
    · have h := (hall0 ⟨s0 - 1, by omega⟩ ⟨s1 - 1, by omega⟩ x).2 hx0 hx1
      dsimp only at h; rw [hs0e, hs1e] at h; simpa using h
  · have hs0e : (s0 - 1) + 1 = s0 := by omega
    have hs1e : (s1 - 1) + 1 = s1 := by omega
    dsimp only
    refine ⟨?_, fun x hx0 hx1 => ?_⟩
    · have h := (hall1 ⟨s0 - 1, by omega⟩ ⟨s1 - 1, by omega⟩ (pair 1 1)).1
      dsimp only at h; rw [hs0e, hs1e] at h; simpa using h
    · have h := (hall1 ⟨s0 - 1, by omega⟩ ⟨s1 - 1, by omega⟩ x).2 hx0 hx1
      dsimp only at h; rw [hs0e, hs1e] at h; simpa using h

private lemma dirLineMasks_spec (grp : List Nat) (hgrp : grp ∈ dirLineMasks) :
    ∃ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      grp.Nodup ∧
      ∀ lm ∈ grp, ∃ r : ZMod 5, ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by
  have hall : ∀ grp ∈ dirLineMasks,
      ∃ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
        grp.Nodup ∧
        ∀ lm ∈ grp, ∃ r : ZMod 5, ∀ x : F2, lm.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r := by decide
  exact hall grp hgrp

private lemma dirLineMasks_distinct_r (grp : List Nat) (hgrp : grp ∈ dirLineMasks)
    (a b : ZMod 5) (_hab : a ≠ 0 ∨ b ≠ 0)
    (lm1 lm2 : Nat) (h1 : lm1 ∈ grp) (h2 : lm2 ∈ grp) (hne : lm1 ≠ lm2)
    (r1 r2 : ZMod 5)
    (hr1 : ∀ x : F2, lm1.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r1)
    (hr2 : ∀ x : F2, lm2.testBit (natOfF2 x) = true ↔ a * x 0 + b * x 1 = r2) :
    r1 ≠ r2 := by
  intro heq; subst heq
  have hbit : ∀ i < 25, lm1.testBit i = lm2.testBit i := by
    intro i hi
    have hx1 := hr1 (f2OfNat i)
    have hx2 := hr2 (f2OfNat i)
    rw [natOfF2_f2OfNat i hi] at hx1 hx2
    cases hb1 : lm1.testBit i <;> cases hb2 : lm2.testBit i <;> simp_all
  have hlt : ∀ g ∈ dirLineMasks, ∀ lm ∈ g, lm < 2 ^ 25 := by decide
  have h1lt := hlt grp hgrp lm1 h1
  have h2lt := hlt grp hgrp lm2 h2
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 25
  · exact hbit i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1lt (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2lt (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma foldl_count_ge2 (M : Nat) :
    ∀ (l : List Nat) (c : Nat), l.Nodup →
      2 ≤ l.foldl (fun acc lm => if (M &&& lm) == lm then acc + 1 else acc) c →
      (c ≥ 2) ∨
      (c = 1 ∧ ∃ lm ∈ l, (M &&& lm) = lm) ∨
      (∃ lm1 ∈ l, ∃ lm2 ∈ l, lm1 ≠ lm2 ∧ (M &&& lm1) = lm1 ∧ (M &&& lm2) = lm2)
  | [], c, _, h => Or.inl h
  | x :: xs, c, hnd, h => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons] at h
    by_cases hx : (M &&& x) = x
    · have hbx : ((M &&& x) == x) = true := beq_iff_eq.mpr hx
      rw [hbx] at h; simp only [↓reduceIte] at h
      rcases foldl_count_ge2 M xs (c + 1) hnd.2 h with hc | ⟨hc1, lm, hlm, hmlm⟩ | ⟨lm1, h1, lm2, h2, hne, hm1, hm2⟩
      · by_cases hc2 : c ≥ 2
        · exact Or.inl hc2
        · exact Or.inr (Or.inl ⟨by omega, x, List.mem_cons_self .., hx⟩)
      · exact Or.inr (Or.inr ⟨x, List.mem_cons_self .., lm, List.mem_cons_of_mem x hlm, fun heq => hnd.1 (heq ▸ hlm), hx, hmlm⟩)
      · exact Or.inr (Or.inr ⟨lm1, List.mem_cons_of_mem x h1, lm2, List.mem_cons_of_mem x h2, hne, hm1, hm2⟩)
    · have hbx : ((M &&& x) == x) = false := beq_false_of_ne hx
      rw [hbx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases foldl_count_ge2 M xs c hnd.2 h with hc | ⟨hc1, lm, hlm, hmlm⟩ | ⟨lm1, h1, lm2, h2, hne, hm1, hm2⟩
      · exact Or.inl hc
      · exact Or.inr (Or.inl ⟨hc1, lm, List.mem_cons_of_mem x hlm, hmlm⟩)
      · exact Or.inr (Or.inr ⟨lm1, List.mem_cons_of_mem x h1, lm2, List.mem_cons_of_mem x h2, hne, hm1, hm2⟩)

private lemma line_card_five (a b r : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r).card = 5 := by
  have hall : ∀ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) →
      (Finset.univ.filter fun x : F2 => a' * x 0 + b' * x 1 = r').card = 5 := by decide
  exact hall a b r hab

private lemma card_base9 : (Finset.univ.filter fun x : F2 => x 0 = 0 ∨ x 1 = 0).card = 9 := by decide
private lemma card_row0 : (Finset.univ.filter fun x : F2 => x 0 = 0).card = 5 := by decide
private lemma card_col0 : (Finset.univ.filter fun x : F2 => x 1 = 0).card = 5 := by decide

private lemma g1_len : g1Masks.length = 41 := by decide
private lemma g2_len : g2Masks.length = 41 := by decide
private lemma g3_len : g3Masks.length = 40 := by decide
private lemma g4_len : g4Masks.length = 40 := by decide

private lemma canonMasks_len : canonMasks.length = 162 := by
  unfold canonMasks
  simp only [List.length_append, g1_len, g2_len, g3_len, g4_len]

private lemma canonMasks_mem_groups (k : Nat) (hk : k < 162) :
    canonMasks.getD k 0 ∈ g1Masks ∨
    canonMasks.getD k 0 ∈ g2Masks ∨
    canonMasks.getD k 0 ∈ g3Masks ∨
    canonMasks.getD k 0 ∈ g4Masks := by
  have hk' : k < canonMasks.length := by rw [canonMasks_len]; exact hk
  have hmem : canonMasks.getD k 0 ∈ canonMasks := by
    rw [List.getD_eq_getElem _ _ hk']
    exact List.getElem_mem hk'
  unfold canonMasks at hmem
  rw [List.mem_append, List.mem_append, List.mem_append] at hmem
  rcases hmem with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma reduce_h2_step1 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hcard15 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15)
    (hNoPar : ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4)
    (hInt : ∃ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card = 5) :
    ∃ ψ1 : F2 → ℂ, IsNormalized ψ1 ∧ purity ψ1 = purity ψ ∧
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15 ∧
      (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
        (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
        (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4) ∧
      (∀ x : F2, (x 0 = 0 ∨ x 1 = 0) → ψ1 x ≠ 0) := by
  classical
  rcases hInt with ⟨a1, b1, r1, a2, b2, r2, hdet, hline1, hline2⟩
  let di : ZMod 5 := (a1 * b2 - b1 * a2)⁻¹
  have htr := int_line_transform a1 b1 r1 a2 b2 r2 hdet
  have hdet1 : (b2 * di) * (a1 * di) - (-b1 * di) * (-a2 * di) ≠ 0 := htr.1
  have hlin1 := htr.2
  let e1 : F2 ≃ F2 := affEquiv (b2 * di) (-b1 * di) (-a2 * di) (a1 * di)
    ((b2 * r1 - b1 * r2) * di) ((-a2 * r1 + a1 * r2) * di) hdet1
  let ψ1 : F2 → ℂ := fun x => ψ (e1 x)
  have hψ1_norm : IsNormalized ψ1 :=
    isNormalized_comp_aff ψ hψ _ _ _ _ _ _ hdet1
  have hψ1_pur : purity ψ1 = purity ψ :=
    purity_comp_aff ψ _ _ _ _ _ _ hdet1
  have hψ1_nopar := noPar55_comp_aff ψ hNoPar (b2 * di) (-b1 * di) (-a2 * di) (a1 * di)
    ((b2 * r1 - b1 * r2) * di) ((-a2 * r1 + a1 * r2) * di) hdet1
  have hcard15_1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15 := by
    rw [← hcard15]
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      change ψ (e1 (e1.symm y)) ≠ 0; rwa [e1.apply_symm_apply]
  have hrow0 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0).card = 5 := by
    refine Eq.trans ?_ hline1
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h := (hlin1 x).1; rw [hx.2, zero_add] at h; exact h
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨by change ψ (e1 (e1.symm y)) ≠ 0; rw [e1.apply_symm_apply]; exact hy.1, ?_⟩
      have h := (hlin1 (e1.symm y)).1
      change a1 * (e1 (e1.symm y)) 0 + b1 * (e1 (e1.symm y)) 1 = (e1.symm y) 0 + r1 at h
      rw [e1.apply_symm_apply, hy.2] at h
      linear_combination -h
  have hcol0 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 1 = 0).card = 5 := by
    refine Eq.trans ?_ hline2
    refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h := (hlin1 x).2; rw [hx.2, zero_add] at h; exact h
    · intro x _ y _ hxy; exact e1.injective hxy
    · intro y hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨by change ψ (e1 (e1.symm y)) ≠ 0; rw [e1.apply_symm_apply]; exact hy.1, ?_⟩
      have h := (hlin1 (e1.symm y)).2
      change a2 * (e1 (e1.symm y)) 0 + b2 * (e1 (e1.symm y)) 1 = (e1.symm y) 1 + r2 at h
      rw [e1.apply_symm_apply, hy.2] at h
      linear_combination -h
  have hbase9 : ∀ x : F2, (x 0 = 0 ∨ x 1 = 0) → ψ1 x ≠ 0 := by
    have hsub0 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) ⊆
        (Finset.univ.filter fun x : F2 => x 0 = 0) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    have hsub1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 1 = 0) ⊆
        (Finset.univ.filter fun x : F2 => x 1 = 0) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    have heq0 := Finset.eq_of_subset_of_card_le hsub0 (by rw [card_row0, hrow0])
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [card_col0, hcol0])
    intro x hx
    rcases hx with h0 | h1
    · have hm : x ∈ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 = 0) := by rw [heq0]; simp [h0]
      exact (Finset.mem_filter.mp hm).2.1
    · have hm : x ∈ (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 1 = 0) := by rw [heq1]; simp [h1]
      exact (Finset.mem_filter.mp hm).2.1
  exact ⟨ψ1, hψ1_norm, hψ1_pur, hcard15_1, hψ1_nopar, hbase9⟩

private lemma reduce_h2_step2 (ψ1 : F2 → ℂ) (hψ1_norm : IsNormalized ψ1)
    (hcard15_1 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0).card = 15)
    (hψ1_nopar : ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4)
    (hbase9 : ∀ x : F2, (x 0 = 0 ∨ x 1 = 0) → ψ1 x ≠ 0) :
    ∃ ψ3 : F2 → ℂ, IsNormalized ψ3 ∧ purity ψ3 = purity ψ1 ∧
      ∃ bm : Nat, getW witRoot bm ≠ 0 ∧
        ∀ x : F2, (!(m16To25 bm).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
  classical
  let S16 : Finset Nat := (Finset.range 16).filter fun i =>
    ψ1 (pair ((1 + i / 4 : Nat) : ZMod 5) ((1 + i % 4 : Nat) : ZMod 5)) ≠ 0
  have hS16_card : S16.card = 6 := by
    have hlow : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0 = 0 ∨ x 1 = 0)).card = 9 := by
      have heq : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0 = 0 ∨ x 1 = 0)) =
          (Finset.univ.filter fun x : F2 => x 0 = 0 ∨ x 1 = 0) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact hbase9 x
      rw [heq, card_base9]
    have hhi : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0).card = 6 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0 = 0 ∨ x 1 = 0))
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; tauto
      have hun : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ (x 0 = 0 ∨ x 1 = 0)) ∪
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0) =
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun, hcard15_1, hlow] at hc; omega
    rw [← hhi]
    have hbij_aux : ∀ i < 16,
        let u := pair ((1 + i / 4 : Nat) : ZMod 5) ((1 + i % 4 : Nat) : ZMod 5)
        u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ ((u 0).val - 1) * 4 + ((u 1).val - 1) = i := by
      have hall : ∀ i : Fin 16,
          let u := pair ((1 + i.val / 4 : Nat) : ZMod 5) ((1 + i.val % 4 : Nat) : ZMod 5)
          u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ ((u 0).val - 1) * 4 + ((u 1).val - 1) = i.val := by decide
      intro i hi; exact hall ⟨i, hi⟩
    have hinv_aux : ∀ x : F2, x 0 ≠ 0 → x 1 ≠ 0 →
        let i := ((x 0).val - 1) * 4 + ((x 1).val - 1)
        i < 16 ∧ pair ((1 + i / 4 : Nat) : ZMod 5) ((1 + i % 4 : Nat) : ZMod 5) = x := by
      have hall : ∀ x : F2, x 0 ≠ 0 → x 1 ≠ 0 →
          let i := ((x 0).val - 1) * 4 + ((x 1).val - 1)
          i < 16 ∧ pair ((1 + i / 4 : Nat) : ZMod 5) ((1 + i % 4 : Nat) : ZMod 5) = x := by decide
      exact hall
    refine Finset.card_bij (fun i _ => pair ((1 + i / 4 : Nat) : ZMod 5) ((1 + i % 4 : Nat) : ZMod 5)) ?_ ?_ ?_
    · intro i hi
      simp only [S16, Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha := hbij_aux i hi.1
      exact ⟨hi.2, ha.1, ha.2.1⟩
    · intro i1 hi1 i2 hi2 heq
      simp only [S16, Finset.mem_filter, Finset.mem_range] at hi1 hi2
      have ha1 := (hbij_aux i1 hi1.1).2.2
      have ha2 := (hbij_aux i2 hi2.1).2.2
      rw [heq] at ha1; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hi := hinv_aux x hx.2.1 hx.2.2
      refine ⟨((x 0).val - 1) * 4 + ((x 1).val - 1), ?_, hi.2⟩
      simp only [S16, Finset.mem_filter, Finset.mem_range]
      exact ⟨hi.1, by rw [hi.2]; exact hx.1⟩
  let m16 : Nat := ((List.range 16).filter fun n => decide (n ∈ S16)).foldl (fun acc n => acc ||| (1 <<< n)) 0
  have hm16_bit : ∀ i < 16, m16.testBit i = decide (i ∈ S16) := by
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
    dsimp only [m16]
    rw [hfold_bit, Nat.zero_testBit, Bool.false_or]
    simp [List.mem_filter, List.mem_range, hi]
  have hm16_lt : m16 < 65536 := by
    have hfold_lt : ∀ (l : List Nat) (acc : Nat), (∀ n ∈ l, n < 16) → acc < 2 ^ 16 →
        l.foldl (fun a n => a ||| (1 <<< n)) acc < 2 ^ 16 := by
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
  have hm16_pop : pop16 m16 = 6 := by
    unfold pop16
    rw [pop16_go_eq, zero_add]
    have heq : ((Finset.range 16).filter fun i => m16.testBit i = true) = S16 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hi, hb⟩; rw [hm16_bit i hi, decide_eq_true_eq] at hb; exact hb
      · intro hi
        have h16 : i < 16 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact ⟨h16, by rw [hm16_bit i h16, decide_eq_true_eq]; exact hi⟩
    rw [heq, hS16_card]
  have hM_iff : ∀ x : F2, (m16To25 m16).testBit (natOfF2 x) = true ↔ ψ1 x ≠ 0 := by
    intro x
    rw [m16To25_testBit]
    by_cases h01 : x 0 = 0 ∨ x 1 = 0
    · rw [if_pos h01]; exact ⟨fun _ => hbase9 x h01, fun _ => rfl⟩
    · rw [if_neg h01]
      have hne : x 0 ≠ 0 ∧ x 1 ≠ 0 := by tauto
      have hinv : ((x 0).val - 1) * 4 + ((x 1).val - 1) < 16 ∧
          pair ((1 + (((x 0).val - 1) * 4 + ((x 1).val - 1)) / 4 : Nat) : ZMod 5)
               ((1 + (((x 0).val - 1) * 4 + ((x 1).val - 1)) % 4 : Nat) : ZMod 5) = x := by
        have hall : ∀ u : F2, u 0 ≠ 0 → u 1 ≠ 0 →
            let i := ((u 0).val - 1) * 4 + ((u 1).val - 1)
            i < 16 ∧ pair ((1 + i / 4 : Nat) : ZMod 5) ((1 + i % 4 : Nat) : ZMod 5) = u := by decide
        exact hall x hne.1 hne.2
      rw [hm16_bit _ hinv.1, decide_eq_true_eq]
      simp only [S16, Finset.mem_filter, Finset.mem_range, hinv.2]
      exact ⟨fun h => h.2, fun h => ⟨hinv.1, h⟩⟩
  have hnoPar : noPar55 (m16To25 m16) = true := by
    unfold noPar55
    rw [List.all_eq_true]
    intro grp hgrp
    rcases dirLineMasks_spec grp hgrp with ⟨la, lb, hlab, hnd, hmem⟩
    by_contra hge
    have hge2 : 2 ≤ grp.foldl (fun c lm => if ((m16To25 m16) &&& lm) == lm then c + 1 else c) 0 := by
      have hlt : ¬(grp.foldl (fun c lm => if ((m16To25 m16) &&& lm) == lm then c + 1 else c) 0 < 2) := by
        intro hlt; exact hge (decide_eq_true hlt)
      omega
    rcases foldl_count_ge2 (m16To25 m16) grp 0 hnd hge2 with hc | ⟨hc1, _⟩ | ⟨lm1, hl1, lm2, hl2, hne, hm1, hm2⟩
    · omega
    · omega
    · rcases hmem lm1 hl1 with ⟨r1, hr1⟩
      rcases hmem lm2 hl2 with ⟨r2, hr2⟩
      have hr12 : r2 ≠ r1 := Ne.symm (dirLineMasks_distinct_r grp hgrp la lb hlab lm1 lm2 hl1 hl2 hne r1 r2 hr1 hr2)
      have hcard_line : ∀ lm r, (m16To25 m16 &&& lm) = lm →
          (∀ x : F2, lm.testBit (natOfF2 x) = true ↔ la * x 0 + lb * x 1 = r) →
          (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ la * x 0 + lb * x 1 = r).card = 5 := by
        intro lm r hand hiff
        have hsub : (Finset.univ.filter fun x : F2 => la * x 0 + lb * x 1 = r) ⊆
            (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ la * x 0 + lb * x 1 = r) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨(hM_iff x).mp ?_, hx⟩
          have h1 : lm.testBit (natOfF2 x) = true := (hiff x).mpr hx
          have h2 := congrArg (fun n => n.testBit (natOfF2 x)) hand
          rw [Nat.testBit_and, h1, Bool.and_true] at h2
          exact h2
        have hsub2 : (Finset.univ.filter fun x : F2 => ψ1 x ≠ 0 ∧ la * x 0 + lb * x 1 = r) ⊆
            (Finset.univ.filter fun x : F2 => la * x 0 + lb * x 1 = r) := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
        have heq := Finset.Subset.antisymm hsub2 hsub
        rw [heq]; exact line_card_five la lb r hlab
      have hc1 := hcard_line lm1 r1 hm1 hr1
      have hc2 := hcard_line lm2 r2 hm2 hr2
      have hle4 := hψ1_nopar la lb r1 r2 hlab hr12 hc1
      omega
  -- Apply stabilizer (sw, s0, s1) and verified witness from 250-entry witRoot
  have hw_ne := checkOne_imp m16 (checkOne_all m16 hm16_lt) hm16_pop hnoPar
  have hres := bestStabOf_mem (fun sw s0 s1 => stabMap16 sw s0 s1 m16)
  generalize bestStabOf (fun sw s0 s1 => stabMap16 sw s0 s1 m16) = res at hw_ne hres
  rcases res with ⟨bm, sw, s0, s1⟩
  dsimp only at hw_ne hres
  have hsw : sw = 0 ∨ sw = 1 := hres.1
  have hs01 : 1 ≤ s0 := hres.2.1
  have hs04 : s0 ≤ 4 := hres.2.2.1
  have hs11 : 1 ≤ s1 := hres.2.2.2.1
  have hs14 : s1 ≤ 4 := hres.2.2.2.2.1
  have hbm_eq : bm = stabMap16 sw s0 s1 m16 := hres.2.2.2.2.2
  have hst := stab16_aff_inv sw s0 s1 hsw hs01 hs04 hs11 hs14
  let d0 : ZMod 5 := invZ5 s0
  let d1 : ZMod 5 := invZ5 s1
  let sa : ZMod 5 := if sw = 1 then 0 else d0
  let sb : ZMod 5 := if sw = 1 then d1 else 0
  let sc : ZMod 5 := if sw = 1 then d0 else 0
  let sd : ZMod 5 := if sw = 1 then 0 else d1
  have hdet3 : sa * sd - sb * sc ≠ 0 := hst.1
  let ψ3 : F2 → ℂ := fun x => ψ1 (affMap sa sb sc sd 0 0 x)
  have hψ3_norm : IsNormalized ψ3 := isNormalized_comp_aff ψ1 hψ1_norm sa sb sc sd 0 0 hdet3
  have hψ3_pur : purity ψ3 = purity ψ1 := purity_comp_aff ψ1 sa sb sc sd 0 0 hdet3
  have hsupp3 : ∀ x : F2, (!(m16To25 bm).testBit (natOfF2 x)) = true → ψ3 x = 0 := by
    intro x hbit
    by_contra hne
    have hbit_f : (m16To25 bm).testBit (natOfF2 x) = false := by
      cases hb : (m16To25 bm).testBit (natOfF2 x) <;> simp [hb] at hbit ⊢
    rw [m16To25_testBit] at hbit_f
    by_cases h01 : x 0 = 0 ∨ x 1 = 0
    · rw [if_pos h01] at hbit_f; cases hbit_f
    · rw [if_neg h01] at hbit_f
      have hxne : x 0 ≠ 0 ∧ x 1 ≠ 0 := by tauto
      have hstx := hst.2 x hxne.1 hxne.2
      dsimp only at hstx
      have hy0 : (affMap sa sb sc sd 0 0 x) 0 ≠ 0 := hstx.1
      have hy1 : (affMap sa sb sc sd 0 0 x) 1 ≠ 0 := hstx.2.1
      have hy_bit : m16.testBit (((affMap sa sb sc sd 0 0 x 0).val - 1) * 4 + ((affMap sa sb sc sd 0 0 x 1).val - 1)) = true := by
        have hM := (hM_iff (affMap sa sb sc sd 0 0 x)).mpr hne
        rw [m16To25_testBit, if_neg (by tauto)] at hM
        exact hM
      have hi_lt : ((affMap sa sb sc sd 0 0 x 0).val - 1) * 4 + ((affMap sa sb sc sd 0 0 x 1).val - 1) < 16 := by
        have h0 := ZMod.val_lt (affMap sa sb sc sd 0 0 x 0)
        have h1 := ZMod.val_lt (affMap sa sb sc sd 0 0 x 1)
        omega
      have hbm_t : bm.testBit (((x 0).val - 1) * 4 + ((x 1).val - 1)) = true := by
        rw [hbm_eq, ← hstx.2.2]
        exact stabMap16_testBit sw s0 s1 m16 _ hi_lt hy_bit
      rw [hbm_t] at hbit_f
      cases hbit_f
  exact ⟨ψ3, hψ3_norm, hψ3_pur, bm, hw_ne, hsupp3⟩

end
end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 h4 ψ hψ hcard15 _ _ _ _ _ _ _ _ hNoPar hInt
  rcases reduce_h2_step1 ψ hψ hcard15 hNoPar hInt with
    ⟨ψ1, hψ1_norm, hψ1_pur, hcard15_1, hψ1_nopar, hbase9⟩
  rcases reduce_h2_step2 ψ1 hψ1_norm hcard15_1 hψ1_nopar hbase9 with
    ⟨ψ3, hψ3_norm, hψ3_pur1, bm, hw_ne, hsupp3⟩
  have hψ3_pur : purity ψ3 = purity ψ := hψ3_pur1.trans hψ1_pur
  have hentry := checkWTree_getW witRoot h_wtree_ok bm hw_ne
  unfold checkEntry at hentry
  have hw_beq : (getW witRoot bm == 0) = false := beq_false_of_ne hw_ne
  rw [if_neg (by rw [hw_beq]; decide)] at hentry
  set w := getW witRoot bm
  set v := w - 1
  set k := v % 256
  set g := v / 256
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
  have hguard : (det == 0 || decide (k ≥ 162) || decide (a' ≥ 5)) = false := by
    by_contra h
    have ht : (det == 0 || decide (k ≥ 162) || decide (a' ≥ 5)) = true := by
      cases hval : (det == 0 || decide (k ≥ 162) || decide (a' ≥ 5))
      · exact absurd hval h
      · rfl
    rw [if_pos ht] at hentry; cases hentry
  rw [if_neg (by rw [hguard]; decide)] at hentry
  unfold check25 at hentry
  have hdet_nat : det ≠ 0 := by intro h0; simp [h0] at hguard
  have hk162 : k < 162 := by
    by_contra hge
    have : decide (k ≥ 162) = true := decide_eq_true (by omega)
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
    exact check25_go_spec a' b' c d tx ty cm (m16To25 bm) 25 hentry (natOfF2 x) (natOfF2_lt x) hx'
  rw [← hψ4_pur]
  rcases canonMasks_mem_groups k hk162 with hm | hm | hm | hm
  · exact h1 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h2 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h3 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩
  · exact h4 ψ4 hψ4_norm ⟨cm, hm, hsupp4⟩

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
