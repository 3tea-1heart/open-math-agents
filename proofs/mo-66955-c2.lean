import OMAStatements.S_mo_66955_c2
import Mathlib
namespace OMA.P_mo_66955_c2
open MvPolynomial MeasureTheory

lemma int1 (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2) / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := (k:ℝ))
    (by have : (0:ℝ) ≤ k := by positivity
        linarith)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast]
  congr 2; ring

noncomputable def J (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k * Real.exp (-(x ^ 2) / 2)

lemma J_zero_pos : 0 < J 0 := by
  have h := integral_gaussian (1/2)
  have : J 0 = ∫ x : ℝ, Real.exp (-(1/2) * x ^ 2) := by
    unfold J; congr 1; ext x; rw [pow_zero, one_mul]; congr 1; ring
  rw [this, h]; positivity

lemma J_succ (k : ℕ) : J (k + 1) = k * J (k - 1) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2) / 2))
      (k * (x ^ (k - 1) * Real.exp (-(x ^ 2) / 2)) - x ^ (k + 1) * Real.exp (-(x ^ 2) / 2)) x := by
    intro x
    have h1 := (hasDerivAt_pow k x)
    have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      exact this.congr_deriv (by norm_num; ring)
    exact (h1.mul h2.exp).congr_deriv (by ring)
  have hi1 := (int1 (k - 1)).const_mul (k : ℝ)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi1.sub (int1 (k + 1))) (int1 k)
  rw [integral_sub hi1 (int1 (k+1)), integral_const_mul] at h
  unfold J; linarith

variable {n : ℕ}

noncomputable def wt (x : Fin n → ℝ) : ℝ := ∏ i, Real.exp (-(x i ^ 2) / 2)

lemma wt_pos (x : Fin n → ℝ) : 0 < wt x := Finset.prod_pos fun _ _ => Real.exp_pos _

lemma mono_eq (s : Fin n →₀ ℕ) (a : ℝ) (x : Fin n → ℝ) : eval x (monomial s a) * wt x =
    a * ∏ i, (x i ^ s i * Real.exp (-(x i ^ 2) / 2)) := by
  rw [eval_monomial, Finset.prod_mul_distrib, wt, mul_assoc, Finsupp.prod_fintype _ _ (by simp)]

lemma intE (f : MvPolynomial (Fin n) ℝ) : Integrable (fun x : Fin n → ℝ => eval x f * wt x) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    simp_rw [mono_eq]
    exact (Integrable.fintype_prod (f := fun i (t : ℝ) => t ^ s i * Real.exp (-(t ^ 2) / 2))
      (fun i => int1 (s i))).const_mul a
  | add p q hp hq =>
    simp_rw [map_add, add_mul]; exact hp.add hq

noncomputable def E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun f := ∫ x : Fin n → ℝ, eval x f * wt x
  map_add' f g := by
    simp_rw [map_add, add_mul]; exact integral_add (intE f) (intE g)
  map_smul' a f := by
    simp_rw [smul_eval, mul_assoc]; exact integral_const_mul _ _

lemma E_nonneg (f : MvPolynomial (Fin n) ℝ) (h : ∀ x, 0 ≤ eval x f) : 0 ≤ E f :=
  integral_nonneg fun x => mul_nonneg (h x) (wt_pos x).le

lemma E_mono (s : Fin n →₀ ℕ) (a : ℝ) : E (monomial s a) = a * ∏ i, J (s i) := by
  change ∫ x : Fin n → ℝ, eval x (monomial s a) * wt x = _
  simp_rw [mono_eq]
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => t ^ s i * Real.exp (-(t ^ 2) / 2))

lemma E_one_pos : 0 < E (1 : MvPolynomial (Fin n) ℝ) := by
  have := E_mono (n := n) 0 1
  rw [show (monomial (0 : Fin n →₀ ℕ) (1:ℝ)) = 1 from rfl] at this
  rw [this, one_mul]
  exact Finset.prod_pos fun _ _ => J_zero_pos

lemma ibp (i : Fin n) (f : MvPolynomial (Fin n) ℝ) : E (X i * f) = E (pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, X, monomial_mul, E_mono, E_mono, one_mul, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j => J ((Finsupp.single i 1 + s : Fin n →₀ ℕ) j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => J ((s - Finsupp.single i 1 : Fin n →₀ ℕ) j)) (Finset.mem_univ i),
      ← mul_assoc]
    congr 1
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
      rw [add_comm, J_succ]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [this.symm]
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq]

noncomputable abbrev R (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, X i ^ 2

lemma R_hom : (R n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2

/-- Euler plus Gaussian integration by parts. -/
lemma E_R (f : MvPolynomial (Fin n) ℝ) (e : ℕ) (h : f.IsHomogeneous e) :
    E (R n * f) = (n + e) * E f := by
  have h1 : R n * f = ∑ i, X i * (X i * f) := by
    rw [R, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := congrArg E h.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h2
  rw [h1, map_sum]
  simp_rw [ibp, pderiv_mul, pderiv_X_self, one_mul, map_add]
  rw [Finset.sum_add_distrib, h2]
  simp; ring

lemma E_R_pow (e m : ℕ) (hn : 0 < n) : ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial (Fin n) ℝ, f.IsHomogeneous e →
    E (R n ^ m * f) = c * E f := by
  induction m with
  | zero => exact ⟨1, one_pos, fun f _ => by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨(n + (2 * m + e : ℕ)) * c, by positivity, fun f hf => ?_⟩
    rw [pow_succ', mul_assoc, E_R _ (2 * m + e) ((R_hom.pow m).mul hf), h f hf, mul_assoc]

lemma E_grad (g h : MvPolynomial (Fin n) ℝ) (b : ℕ) (hh : h.IsHomogeneous b)
    (lh : ∑ i, pderiv i (pderiv i h) = 0) :
    b * E (g * h) = E (∑ i, pderiv i g * pderiv i h) := by
  have h2 : (b : ℝ) * E (g * h) = E (g * ∑ i, X i * pderiv i h) := by
    rw [hh.sum_X_mul_pderiv, mul_smul_comm, map_nsmul, nsmul_eq_mul]
  have h3 : g * ∑ i, X i * pderiv i h = ∑ i, X i * (g * pderiv i h) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h3, map_sum]
  simp_rw [ibp, pderiv_mul]
  rw [← map_sum, Finset.sum_add_distrib, ← Finset.mul_sum, lh, mul_zero, add_zero]

/-- Harmonic forms of different degrees are orthogonal. -/
lemma E_orth (g h : MvPolynomial (Fin n) ℝ) (a b : ℕ) (hg : g.IsHomogeneous a) (hh : h.IsHomogeneous b)
    (lg : ∑ i, pderiv i (pderiv i g) = 0) (lh : ∑ i, pderiv i (pderiv i h) = 0) (hab : a ≠ b) :
    E (g * h) = 0 := by
  have h1 := E_grad g h b hh lh
  have h2 := E_grad h g a hg lg
  rw [mul_comm h g] at h2
  simp_rw [mul_comm (pderiv _ h)] at h2
  have h3 : ((a:ℝ) - b) * E (g * h) = 0 := by rw [sub_mul, h1, h2, sub_self]
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h4) hab
  · exact h4

/-- Pointwise Cauchy-Schwarz inequality for the tangential parts. -/
lemma cs (x c : Fin n → ℝ) (o : Fin n) :
    ((∑ i, x i ^ 2) * c o - (∑ i, x i * c i) * x o) ^ 2 ≤
    ((∑ i, x i ^ 2) - x o ^ 2) * ((∑ i, x i ^ 2) * (∑ i, c i ^ 2) - (∑ i, x i * c i) ^ 2) := by
  set r := ∑ i, x i ^ 2 with hr
  set t := ∑ i, x i * c i with ht
  set q := ∑ i, c i ^ 2 with hq
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hr0.eq_or_lt with h0 | h0
  · have : ∀ i, x i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 h0.symm i (Finset.mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    simp [← h0, ht, this]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => r * (if i = o then 1 else 0) - x o * x i) (fun i => r * c i - t * x i)
  have e1 : ∑ i, (r * (if i = o then 1 else 0) - x o * x i) * (r * c i - t * x i) = r * (r * c o - t * x o) := by
    have : ∀ i, (r * (if i = o then 1 else 0) - x o * x i) * (r * c i - t * x i) =
      (if i = o then r * (r * c i - t * x i) else 0) - x o * r * (x i * c i) + x o * t * x i ^ 2 := by
      intro i; split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hr, ← ht]
    simp; ring
  have e2 : ∑ i, (r * (if i = o then 1 else 0) - x o * x i) ^ 2 = r * (r - x o ^ 2) := by
    have : ∀ i, (r * (if i = o then 1 else 0) - x o * x i) ^ 2 =
      (if i = o then r * (r - 2 * x o * x i) else 0) + x o ^ 2 * x i ^ 2 := by
      intro i; split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← hr]
    simp; ring
  have e3 : ∑ i, (r * c i - t * x i) ^ 2 = r * (r * q - t ^ 2) := by
    have : ∀ i, (r * c i - t * x i) ^ 2 = r ^ 2 * c i ^ 2 - 2 * r * t * (x i * c i) + t ^ 2 * x i ^ 2 := by
      intro i; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hr, ← ht, ← hq]
    ring
  rw [e1, e2, e3] at h
  have h' : r ^ 2 * (r * c o - t * x o) ^ 2 ≤ r ^ 2 * ((r - x o ^ 2) * (r * q - t ^ 2)) := by linarith
  exact le_of_mul_le_mul_left h' (by positivity)

lemma pderiv_comm' (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have h : (⁅pderiv (R := ℝ) i, pderiv (R := ℝ) j⁆ :
      Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ)) = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply]
    simp only [pderiv_X, Pi.single_apply, Derivation.zero_apply]
    split_ifs <;> simp
  have := congrArg (fun D => D f) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.1 this

/-- The key estimate: in the mean, `x_o^2 g^2` is at most (about one half) `|x|^2 g^2`. -/
lemma key (hn : 2 ≤ n) (o : Fin n) (N : ℕ) (hN : 2 ≤ N) (g : MvPolynomial (Fin n) ℝ)
    (hg : g.IsHomogeneous N) (lg : ∑ i, pderiv i (pderiv i g) = 0) :
    E (X o ^ 2 * g ^ 2) ≤ 3 / 4 * E (R n * g ^ 2) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hc : ∀ i, (pderiv i g).IsHomogeneous (M + 1) := fun i => by simpa using hg.pderiv (i := i)
  have hcc : (pderiv o (pderiv o g)).IsHomogeneous M := by simpa using (hc o).pderiv (i := o)
  have lcc : ∑ i, pderiv i (pderiv i (pderiv o (pderiv o g))) = 0 := by
    have : ∀ i, pderiv i (pderiv i (pderiv o (pderiv o g))) = pderiv o (pderiv o (pderiv i (pderiv i g))) := by
      intro i
      rw [pderiv_comm' i o (pderiv o g), pderiv_comm' i o g, pderiv_comm' i o, pderiv_comm' i o (pderiv i g)]
    simp_rw [this, ← map_sum, lg, map_zero]
  set Q := ∑ i, pderiv i g ^ 2 with hQ
  have hQh : Q.IsHomogeneous (2 * M + 2) := IsHomogeneous.sum _ _ _ fun i _ => by
    have := (hc i).pow 2
    rwa [show (M + 1) * 2 = 2 * M + 2 by ring] at this
  have hoo := hQh
  have hco : (pderiv o g ^ 2).IsHomogeneous (2 * M + 2) := by
    have := (hc o).pow 2
    rwa [show (M + 1) * 2 = 2 * M + 2 by ring] at this
  have hg2 : (g ^ 2).IsHomogeneous (2 * M + 4) := by
    have := hg.pow 2
    rwa [show (M + 2) * 2 = 2 * M + 4 by ring] at this
  have hX : (X o ^ 2 : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℝ o).pow 2
  have hxgc : (X o * g * pderiv o g).IsHomogeneous (2 * M + 4) := by
    have := ((isHomogeneous_X ℝ o).mul hg).mul (hc o)
    rwa [show 1 + (M + 2) + (M + 1) = 2 * M + 4 by ring] at this
  have f3 : 2 * E (X o * g * pderiv o g) = E (X o ^ 2 * g ^ 2) - E (g ^ 2) := by
    have := ibp o (X o * g ^ 2)
    rw [pderiv_mul, pderiv_X_self, one_mul, map_add, pderiv_pow] at this
    rw [show X o * (X o * g ^ 2) = X o ^ 2 * g ^ 2 by ring,
      show X o * (((2:ℕ) : MvPolynomial (Fin n) ℝ) * g ^ (2 - 1) * pderiv o g)
        = (2:ℕ) • (X o * g * pderiv o g) by
        rw [nsmul_eq_mul, show 2 - 1 = 1 from rfl, pow_one]; ring, map_nsmul, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have f4 : E (pderiv o g ^ 2) = E (X o * g * pderiv o g) := by
    have := ibp o (g * pderiv o g)
    rw [pderiv_mul, map_add, E_orth g _ (M + 2) M hg hcc lg lcc (by omega), add_zero,
      ← mul_assoc, ← sq] at this
    exact this.symm
  have f5 : E Q = (M + 2) * E (g ^ 2) := by
    have := E_grad g g (M + 2) hg lg
    rw [← sq] at this
    simp_rw [← sq] at this
    rw [hQ, ← this]; push_cast; ring
  have f7 : E (X o ^ 2 * Q) = (M + 1) * E (X o ^ 2 * g ^ 2) + E (g ^ 2) := by
    have := E_grad (X o ^ 2 * g) g (M + 2) hg lg
    have e : ∑ i, pderiv i (X o ^ 2 * g) * pderiv i g = 2 • (X o * g * pderiv o g) + X o ^ 2 * Q := by
      have : ∀ i, pderiv i (X o ^ 2 * g) * pderiv i g =
          (if i = o then 2 • (X o * g * pderiv i g) else 0) + X o ^ 2 * pderiv i g ^ 2 := by
        intro i
        rw [pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply]
        by_cases h : i = o
        · subst h; simp; ring
        · simp [h, Ne.symm h]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [hQ]
    rw [e, map_add, map_nsmul, nsmul_eq_mul, show X o ^ 2 * g * g = X o ^ 2 * g ^ 2 by ring] at this
    push_cast at this
    linarith
  have hpos := E_nonneg ((R n - X o ^ 2) * (R n * Q - ((M + 2 : ℕ) • g) ^ 2)
      - (R n * pderiv o g - ((M + 2 : ℕ) • g) * X o) ^ 2) (fun x => by
    have h := cs x (fun i => eval x (pderiv i g)) o
    have hE : ∑ i, x i * eval x (pderiv i g) = eval x ((M + 2 : ℕ) • g) := by
      rw [← hg.sum_X_mul_pderiv]; simp
    rw [hE] at h
    simp only [R, hQ, map_sub, map_mul, map_sum, map_pow, eval_X] at h ⊢
    linarith)
  have hexp : (R n - X o ^ 2) * (R n * Q - ((M + 2 : ℕ) • g) ^ 2)
      - (R n * pderiv o g - ((M + 2 : ℕ) • g) * X o) ^ 2 =
      R n * (R n * Q) - R n * (X o ^ 2 * Q) - (M + 2) ^ 2 • (R n * g ^ 2)
      - R n * (R n * pderiv o g ^ 2) + (2 * (M + 2)) • (R n * (X o * g * pderiv o g)) := by
    simp only [nsmul_eq_mul]; push_cast; ring
  rw [hexp] at hpos
  simp only [map_add, map_sub, map_nsmul] at hpos
  simp only [nsmul_eq_mul] at hpos
  rw [E_R _ _ (R_hom.mul hQh), E_R _ _ hQh, E_R _ _ (hX.mul hQh), E_R _ _ hg2,
    E_R _ _ (R_hom.mul hco), E_R _ _ hco, E_R _ _ hxgc, f7, f5, f4] at hpos
  rw [E_R _ _ hg2]
  have f3' : E (X o * g * pderiv o g) = (E (X o ^ 2 * g ^ 2) - E (g ^ 2)) / 2 := by linarith
  rw [f3'] at hpos
  have hA : 0 ≤ E (g ^ 2) := E_nonneg _ fun x => by rw [map_pow]; positivity
  set A := E (g ^ 2)
  set B := E (X o ^ 2 * g ^ 2)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hM : (0:ℝ) ≤ M := by positivity
  push_cast at hpos ⊢
  have h1 : 0 ≤ (n + 2 * M + 4 : ℝ) * (((M+2)^2 + (n-2)*(M+2) + n/2 - 2) * A - (M + n/2) * B) := by
    linarith
  have h2 := nonneg_of_mul_nonneg_right h1 (by positivity)
  have h3 : ((M+2)^2 + (n-2)*(M+2) + n/2 - 2 : ℝ) ≤ (M + n/2) * (3/4 * (n + (2 * M + 4))) := by
    nlinarith [mul_nonneg hM (sub_nonneg.2 hn'), mul_nonneg hM hM, sq_nonneg ((n:ℝ) - 2)]
  have h4 : (M + n/2 : ℝ) * B ≤ (M + n/2) * (3/4 * ((n + (2 * M + 4)) * A)) := by
    have := mul_le_mul_of_nonneg_right h3 hA
    linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

end OMA.P_mo_66955_c2

open OMA.S_mo_66955_c2 OMA.P_mo_66955_c2 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_66955_c2.main := by
  intro n hn H
  have hn0 : 0 < n := by omega
  let o : Fin n := ⟨0, hn0⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hXh : ∀ k, (X o ^ k : MvPolynomial (Fin n) ℝ).IsHomogeneous k := fun k => by
    simpa using (isHomogeneous_X ℝ o).pow k
  have hRh : (R n ^ (2 * n)).IsHomogeneous (2 * (2 * n)) := R_hom.pow _
  have hT : ∀ k : ℕ, 0 < E (X o ^ (2 * k) : MvPolynomial (Fin n) ℝ) ∧
      E (X o ^ (2 * k + 2) : MvPolynomial (Fin n) ℝ) = (2 * k + 1) * E (X o ^ (2 * k) : MvPolynomial (Fin n) ℝ) := by
    have h : ∀ k : ℕ, E (X o ^ (2 * k + 2) : MvPolynomial (Fin n) ℝ)
        = (2 * k + 1) * E (X o ^ (2 * k) : MvPolynomial (Fin n) ℝ) := by
      intro k
      have := ibp o (X o ^ (2 * k + 1))
      rw [pderiv_pow, pderiv_X_self, mul_one, ← pow_succ', ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at this
      rw [show 2 * k + 2 = 2 * k + 1 + 1 from rfl, this]; push_cast; simp
    intro k
    refine ⟨?_, h k⟩
    induction k with
    | zero => simpa using E_one_pos (n := n)
    | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, h k]; positivity
  obtain ⟨hT0, hT1⟩ := hT (2 * n)
  set T := E (X o ^ (2 * (2 * n)) : MvPolynomial (Fin n) ℝ) with hTdef
  have hRnn : ∀ (x : Fin n → ℝ), 0 ≤ eval x (R n) := fun x => by
    simp only [OMA.P_mo_66955_c2.R, map_sum, map_pow, eval_X]; positivity
  set U := E (R n ^ (2 * n)) with hUdef
  have hU : 0 ≤ U := E_nonneg _ fun x => by rw [map_pow]; exact pow_nonneg (hRnn x) _
  set ε : ℝ := T / (15 * (U + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεU : 15 * (ε * U) ≤ T := by
    have : ε * (15 * (U + 1)) = T := by rw [hε]; field_simp
    nlinarith
  set p : MvPolynomial (Fin n) ℝ := X o ^ (2 * (2 * n)) + ε • R n ^ (2 * n) with hp
  have hph : p.IsHomogeneous (2 * (2 * n)) := by
    refine (hXh _).add ?_
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin n) ε).mul hRh
  obtain ⟨m, hm, k, g, hg, he⟩ := H (2 * n) p hph (fun x hx => by
    have : eval x (R n) = 1 := by simpa [OMA.P_mo_66955_c2.R] using hx
    rw [hp, map_add, smul_eval, map_pow, map_pow, this, eval_X, one_pow, mul_one, pow_mul]
    positivity)
  change R n ^ m * p = _ at he
  obtain ⟨c, hc, hcE⟩ := E_R_pow (n := n) (2 + 2 * (2 * n)) m hn0
  have h1 : E (X o ^ 2 * (R n ^ m * p)) ≤ 3 / 4 * E (R n * (R n ^ m * p)) := by
    rw [he, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => key hn o (m + 2 * n) (by omega) (g j) (hg j).1 (hg j).2
  rw [show X o ^ 2 * (R n ^ m * p) = R n ^ m * (X o ^ 2 * p) by ring,
    show R n * (R n ^ m * p) = R n ^ m * (R n * p) by ring,
    hcE _ ((hXh 2).mul hph), hcE _ (R_hom.mul hph), E_R _ _ hph] at h1
  have h2 : E (X o ^ 2 * p) ≤ 3 / 4 * ((n + (2 * (2 * n) : ℕ)) * E p) :=
    le_of_mul_le_mul_left (by linarith) hc
  have h3 : E p = T + ε * U := by rw [hp, map_add, map_smul, smul_eq_mul]
  have h4 : (2 * (2 * n : ℕ) + 1) * T ≤ E (X o ^ 2 * p) := by
    rw [hp, mul_add, map_add, ← pow_add, add_comm 2, hT1, mul_smul_comm, map_smul, smul_eq_mul]
    have : 0 ≤ E (X o ^ 2 * R n ^ (2 * n)) := E_nonneg _ fun x => by
      rw [map_mul, map_pow, map_pow]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (hRnn x) _)
    nlinarith [mul_nonneg hε0.le this]
  rw [h3] at h2
  push_cast at h2 h4
  nlinarith [mul_le_mul_of_nonneg_left hεU (by linarith : (0:ℝ) ≤ n)]
