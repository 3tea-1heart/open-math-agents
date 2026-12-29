import OMAStatements.S_yang_maximal_eigenvalue_k_electron_density_matrix

/-!
# Yang's bound via complementary bilinear contractions

Reduction yang-maximal-eigenvalue-k-electron-density-matrix.R1
Credit: @remuonageru
Source: https://openquantumproblems.com/p/B26

Write a state as a rectangular array across a cut of the tensor factors.
Bound its bilinear pairing with two test
vectors. The constant and the hypotheses on the state are unchanged when
the cut is reversed. Thus only the smaller side of each cut is needed.
-/

open Matrix OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix

namespace OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1

/-- Two ways of marking disjoint sets of sizes k and r in an m-set. -/
lemma paired_ratio (m n k r : ℕ) (hn : n ≤ m) (h : k + r = n) :
    (n.choose k : ℝ) * ((m - n + k).choose k : ℝ) / m.choose k =
      (n.choose r : ℝ) * ((m - n + r).choose r : ℝ) / m.choose r := by
  have hk : k ≤ n := by omega
  have hr : r ≤ n := by omega
  have hmk : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (hk.trans hn)
  have hmr : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos (hr.trans hn)
  rw [div_eq_div_iff hmk.ne' hmr.ne', Nat.choose_symm_of_eq_add h.symm,
    show m - n + k = m - r by omega, show m - n + r = m - k by omega,
    mul_assoc, mul_assoc]
  congr 1
  have count : (m - r).choose k * m.choose r = (m - k).choose r * m.choose k := by
    have hr' := Nat.choose_mul (n := m) hr
    have hk' := Nat.choose_mul (n := m) hk
    rw [show n - r = k by omega] at hr'
    rw [show n - k = r by omega, Nat.choose_symm_of_eq_add h.symm] at hk'
    rw [Nat.mul_comm, Nat.mul_comm _ (m.choose k), ← hr', ← hk']
  exact_mod_cast count

/-- Even cuts use n pairs and odd cuts use n−1, with one occupied pair removed. -/
lemma yang_complement (m n K R : ℕ) (hn : n ≤ m) (h : K + R = 2 * n) :
    yangBound m n (K / 2) (K % 2 == 0) = yangBound m n (R / 2) (R % 2 == 0) := by
  by_cases he : K % 2 = 0
  · simpa [yangBound, he, show R % 2 = 0 by omega] using
      paired_ratio m n (K / 2) (R / 2) hn (by omega)
  · have hm : m - 1 - (n - 1) = m - n := by omega
    simpa [yangBound, show K % 2 = 1 by omega, show R % 2 = 1 by omega, hm] using
      paired_ratio (m - 1) (n - 1) (K / 2) (R / 2) (by omega) (by omega)

lemma exchange_blocks {K R M : ℕ} (I : Fin K → Fin M) (L : Fin R → Fin M) :
    Fin.append L I ∘ finAddFlip = Fin.append I L := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

lemma antisymmetric_relabel {N N' M : ℕ} (e : Fin N ≃ Fin N')
    {Ψ : (Fin N → Fin M) → ℂ} (hΨ : Antisymmetric Ψ) :
    Antisymmetric (fun f : Fin N' → Fin M => Ψ (f ∘ e)) := by
  intro σ f
  have he : (f ∘ σ) ∘ e = (f ∘ e) ∘ ((e.trans σ).trans e.symm) := by
    funext j
    simp
  dsimp only
  rw [he, hΨ, Equiv.Perm.sign_trans_trans_symm]

lemma unit_relabel {N N' M : ℕ} (e : Fin N ≃ Fin N')
    {Ψ : (Fin N → Fin M) → ℂ} (hΨ : ∑ f, ‖Ψ f‖ ^ 2 = 1) :
    ∑ f : Fin N' → Fin M, ‖Ψ (f ∘ e)‖ ^ 2 = 1 := by
  let E : (Fin N' → Fin M) ≃ (Fin N → Fin M) := e.symm.arrowCongr (Equiv.refl _)
  exact (Equiv.sum_comp E (fun f => ‖Ψ f‖ ^ 2)).trans hΨ

lemma complex_length {ι : Type} [Fintype ι] (x : ι → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _

lemma length_positive {ι : Type} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) :
    0 < ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- Substitute the adjoint contraction into the second test vector. The
resulting amplitude is exactly the quadratic form of the reduced density matrix. -/
lemma bilinear_to_spectral {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : Matrix ι κ ℂ) (c b : ℝ) (hc : 0 < c) (hb : 0 ≤ b)
    (h : ∀ (x : ι → ℂ) (y : κ → ℂ),
      c * ‖∑ j, ∑ i, x i * A i j * y j‖ ^ 2 ≤
        b * (∑ i, ‖x i‖ ^ 2) * ∑ j, ‖y j‖ ^ 2) :
    c * maxEigenvalue (A * Aᴴ) ≤ b := by
  rw [mul_comm, ← le_div_iff₀ hc]
  apply csSup_le
  · have h1 : (1 : ι → ℂ) ≠ 0 := one_ne_zero
    exact ⟨_, 1, h1, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let z := Aᴴ *ᵥ x
    have hz : star x ⬝ᵥ A *ᵥ z = ((∑ j, ‖z j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← complex_length, dotProduct_mulVec]
      have he : star z = star x ᵥ* A := by rw [show z = Aᴴ *ᵥ x by rfl,
        star_mulVec, conjTranspose_conjTranspose]
      rw [he]
    have htest := h (star x) z
    rw [← dot_mulVec_eq_sum_sum, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htest
    simp only [Pi.star_apply, norm_star] at htest
    rw [← mulVec_mulVec, hz, complex_length, Complex.ofReal_re, Complex.ofReal_re]
    rw [div_le_div_iff₀ (length_positive hx) hc, mul_comm]
    by_cases h0 : z = 0
    · simp [h0]
      positivity
    · apply le_of_mul_le_mul_right _ (length_positive h0)
      simpa only [sq, mul_assoc] using htest

lemma cauchy_sum {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i, u i * v i‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h := norm_sum_le Finset.univ (fun i => u i * v i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖u i‖) (fun i => ‖v i‖))

/-- Expand the bilinear pairing as one sum over all particle labels. -/
lemma pairing_as_sum {K R M : ℕ} (Ψ : (Fin (K + R) → Fin M) → ℂ)
    (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ) :
    (∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L) =
      ∑ f, Ψ f * (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv K R), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun L _ => ?_
  simp only [Fin.appendEquiv_apply, Function.comp_def, Fin.append_left, Fin.append_right]
  change _ = Ψ (Fin.append I L) * (x I * y L)
  ring

lemma product_length {K R M : ℕ} (x : (Fin K → Fin M) → ℂ)
    (y : (Fin R → Fin M) → ℂ) :
    (∑ f : Fin (K + R) → Fin M, ‖x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)‖ ^ 2) =
      (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  rw [← Equiv.sum_comp (Fin.appendEquiv K R), Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply, Function.comp_def, Fin.append_left, Fin.append_right,
    norm_mul, mul_pow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- No spectral input is needed for the full cut. -/
lemma overlap_le {K R M : ℕ} {Ψ : (Fin (K + R) → Fin M) → ℂ}
    (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1) (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ) :
    ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
      (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  rw [pairing_as_sum]
  exact (cauchy_sum _ _).trans (by rw [hu, one_mul, product_length])

/-- Averaging the signed product over particle permutations leaves its
pairing against an antisymmetric state unchanged. -/
lemma alternating_pairing {N M : ℕ} {Ψ : (Fin N → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) (v : (Fin N → Fin M) → ℂ) :
    (∑ f, Ψ f * ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)) =
      (N.factorial : ℂ) * ∑ f, Ψ f * v f := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (σ : Equiv.Perm (Fin N)) :
      (∑ f, Ψ f * ((↑(Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ))) = ∑ f, Ψ f * v f := by
    let E : Equiv.Perm (Fin N → Fin M) := σ.symm.arrowCongr (Equiv.refl _)
    refine Eq.trans ?_ (Equiv.sum_comp E (fun f => Ψ f * v f))
    refine Finset.sum_congr rfl fun f _ => ?_
    change _ = Ψ (f ∘ σ) * v (f ∘ σ)
    rw [ha σ f]
    ring
  simp_rw [h]
  simp [Fintype.card_perm, nsmul_eq_mul, Finset.mul_sum]

/-- A bound on the squared norm of an alternating tensor suffices
uniformly over all normalized antisymmetric states. -/
lemma from_alternating {N M : ℕ} {Ψ : (Fin N → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1)
    (v : (Fin N → Fin M) → ℂ) (c b : ℝ) (hc : 0 ≤ c)
    (h : c * (∑ f, ‖∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)‖ ^ 2) ≤ (N.factorial : ℝ) ^ 2 * b) :
    c * ‖∑ f, Ψ f * v f‖ ^ 2 ≤ b := by
  have cs := cauchy_sum Ψ (fun f => ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ))
  rw [hu, one_mul, alternating_pairing ha, norm_mul, mul_pow, Complex.norm_natCast] at cs
  have hp : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left cs hc).trans h

section Tests

variable {K R M : ℕ}

/-- A partial contraction preserves antisymmetry in the uncontracted block. -/
lemma left_contraction {Ψ : (Fin (K + R) → Fin M) → ℂ} (ha : Antisymmetric Ψ)
    (y : (Fin R → Fin M) → ℂ) :
    Antisymmetric (fun I : Fin K → Fin M => ∑ L, Ψ (Fin.append I L) * y L) := by
  intro σ I
  let τ : Equiv.Perm (Fin (K + R)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr σ (Equiv.refl _))).trans finSumFinEquiv
  have hs : Equiv.Perm.sign τ = Equiv.Perm.sign σ := by
    simp only [τ, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr,
      Equiv.Perm.sign_refl, mul_one]
  have he (L : Fin R → Fin M) : Fin.append (I ∘ σ) L = Fin.append I L ∘ τ := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [τ]
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [he, ha, hs, mul_assoc]

lemma right_contraction {Ψ : (Fin (K + R) → Fin M) → ℂ} (ha : Antisymmetric Ψ)
    (x : (Fin K → Fin M) → ℂ) :
    Antisymmetric (fun L : Fin R → Fin M => ∑ I, x I * Ψ (Fin.append I L)) := by
  have h := left_contraction (antisymmetric_relabel finAddFlip ha) x
  simpa only [exchange_blocks, mul_comm] using h

lemma dual_test {u : (Fin K → Fin M) → ℂ} (ha : Antisymmetric u)
    (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : ∀ x : (Fin K → Fin M) → ℂ, Antisymmetric x →
      c * ‖∑ i, x i * u i‖ ^ 2 ≤ b * ∑ i, ‖x i‖ ^ 2)
    (x : (Fin K → Fin M) → ℂ) :
    c * ‖∑ i, x i * u i‖ ^ 2 ≤ b * ∑ i, ‖x i‖ ^ 2 := by
  have hs : Antisymmetric (star u) := by
    intro σ f
    simp only [Pi.star_apply, ha σ f, star_mul, star_intCast, mul_comm]
  have hd := h (star u) hs
  change c * ‖star u ⬝ᵥ u‖ ^ 2 ≤ _ at hd
  rw [complex_length, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hd
  simp only [Pi.star_apply, norm_star] at hd
  have hn : c * (∑ i, ‖u i‖ ^ 2) ≤ b := by
    by_cases h0 : u = 0
    · simpa [h0] using hb
    apply le_of_mul_le_mul_right _ (length_positive h0)
    rw [mul_assoc, ← sq]
    exact hd
  apply le_trans (mul_le_mul_of_nonneg_left (cauchy_sum x u) hc)
  rw [mul_comm (∑ i, ‖x i‖ ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- It is enough to test only products of exterior tensors, since the
dual optimum in either factor is itself an exterior tensor. -/
lemma exterior_tests {Ψ : (Fin (K + R) → Fin M) → ℂ} (ha : Antisymmetric Ψ)
    (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : ∀ (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ),
      Antisymmetric x → Antisymmetric y →
      c * ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
        b * (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2)
    (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ) :
    c * ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
      b * (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  have hleft (u : (Fin K → Fin M) → ℂ) (hu : Antisymmetric u) :
      c * ‖∑ L, ∑ I, u I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
        b * (∑ I, ‖u I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
    have hs (v : (Fin R → Fin M) → ℂ) :
        (∑ L, ∑ I, u I * Ψ (Fin.append I L) * v L) =
          ∑ L, v L * ∑ I, u I * Ψ (Fin.append I L) := by
      exact Finset.sum_congr rfl fun L _ => by rw [← Finset.sum_mul, mul_comm]
    rw [hs]
    refine dual_test (right_contraction ha u) c _ hc (by positivity) ?_ y
    intro v hv
    rw [← hs]
    exact h u v hu hv
  have hs (u : (Fin K → Fin M) → ℂ) :
      (∑ L, ∑ I, u I * Ψ (Fin.append I L) * y L) =
        ∑ I, u I * ∑ L, Ψ (Fin.append I L) * y L := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  rw [hs, mul_right_comm b]
  refine dual_test (left_contraction ha y) c _ hc (by positivity) ?_ x
  intro u hu
  rw [← hs, mul_right_comm b]
  exact hleft u hu

end Tests

section Pauli

open Function

variable {N M : ℕ}

/-- Interchange a particle label and a summation variable. -/
lemma swap_coordinate_sum (i : Fin N) (F : (Fin N → Fin M) → Fin M → ℂ) :
    (∑ f, ∑ b, F f b) = ∑ f, ∑ b, F (update f i b) (f i) := by
  let E : Equiv.Perm ((Fin N → Fin M) × Fin M) :=
    { toFun := fun z => (update z.1 i z.2, z.1 i)
      invFun := fun z => (update z.1 i z.2, z.1 i)
      left_inv := by rintro ⟨f, b⟩; simp [update_idem, update_eq_self]
      right_inv := by rintro ⟨f, b⟩; simp [update_idem, update_eq_self] }
  have h := (Equiv.sum_comp E (fun z => F z.1 z.2)).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

/-- The rank-one operator on a single tensor factor is self-adjoint. -/
lemma coordinate_adjoint (x : Fin M → ℂ) (i : Fin N) (u v : (Fin N → Fin M) → ℂ) :
    let P := fun (w : (Fin N → Fin M) → ℂ) (f : Fin N → Fin M) =>
      star (x (f i)) * ∑ b, x b * w (update f i b)
    (∑ f, star (P u f) * v f) = ∑ f, star (u f) * P v f := by
  dsimp only
  simp only [star_mul, star_star, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [swap_coordinate_sum i]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ => ?_
  rw [update_self, update_idem, update_eq_self]
  ring

/-- An antisymmetric tensor vanishes after contraction against the same
one-particle vector in two distinct factors. -/
lemma double_contraction (x : Fin M → ℂ) {Ψ : (Fin N → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) {i j : Fin N} (hne : i ≠ j) (f : Fin N → Fin M) :
    ∑ a, ∑ b, x a * x b * Ψ (update (update f i a) j b) = 0 := by
  let F := fun (a b : Fin M) => x a * x b * Ψ (update (update f i a) j b)
  have hh (a b : Fin M) : F a b = - F b a := by
    have he : update (update f i b) j a ∘ Equiv.swap i j = update (update f i a) j b := by
      funext k
      by_cases hi : k = i
      · subst k
        simp [hne]
      by_cases hj : k = j
      · subst k
        simp [hne]
      simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
    dsimp [F]
    rw [← he, ha, Equiv.Perm.sign_swap hne]
    push_cast
    ring
  have h : (∑ a, ∑ b, F a b) = - (∑ a, ∑ b, F a b) := by
    calc
      _ = ∑ a, ∑ b, - F b a := Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => hh a b
      _ = _ := by
        simp only [Finset.sum_neg_distrib]
        exact congrArg Neg.neg Finset.sum_comm
  have hz : (2 : ℂ) * (∑ a, ∑ b, F a b) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact h
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

lemma coordinate_twice (x : Fin M → ℂ) {Ψ : (Fin N → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) (i j : Fin N) (f : Fin N → Fin M) :
    let P := fun (r : Fin N) (w : (Fin N → Fin M) → ℂ) (g : Fin N → Fin M) =>
      star (x (g r)) * ∑ b, x b * w (update g r b)
    P i (P j Ψ) f = if i = j then ((∑ b, ‖x b‖ ^ 2 : ℝ) : ℂ) * P i Ψ f else 0 := by
  by_cases h : i = j
  · subst j
    dsimp only
    rw [if_pos rfl, ← complex_length]
    simp only [update_self, update_idem, dotProduct, Pi.star_apply]
    rw [mul_left_comm, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  · dsimp only
    rw [if_neg h]
    simp only [update_of_ne (Ne.symm h)]
    have hz : (∑ a, x a * (star (x (f j)) * ∑ b, x b * Ψ (update (update f i a) j b))) =
        star (x (f j)) * ∑ a, ∑ b, x a * x b * Ψ (update (update f i a) j b) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hz, double_contraction x ha h f]
    simp

/-- All tensor factors have the same expectation, since interchanging
particles changes only the sign of the state. -/
lemma equal_occupations (x : Fin M → ℂ) {Ψ : (Fin N → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) (i j : Fin N) :
    let T := fun (k : Fin N) (f : Fin N → Fin M) =>
      star (Ψ f) * (star (x (f k)) * ∑ b, x b * Ψ (update f k b))
    (∑ f, T i f) = ∑ f, T j f := by
  intro T
  by_cases h : i = j
  · rw [h]
  let σ := Equiv.swap i j
  let E : Equiv.Perm (Fin N → Fin M) := σ.symm.arrowCongr (Equiv.refl _)
  refine Eq.trans (Equiv.sum_comp E (T i)).symm ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  have he (b : Fin M) : update (f ∘ σ) i b = update f j b ∘ σ := by
    simpa only [σ, Equiv.swap_apply_left] using
      (update_comp_eq_of_injective f σ.injective i b).symm
  change T i (f ∘ σ) = T j f
  simp only [T, he, ha σ, show Equiv.Perm.sign σ = -1 from Equiv.Perm.sign_swap h]
  simp [σ, Finset.sum_neg_distrib]

/-- Pauli's exclusion estimate. Summing the one-coordinate rank-one
operators gives a projection up to the length factor, on antisymmetric
states. Cauchy-Schwarz now bounds the occupation of the chosen orbital. -/
lemma pauli_occupation (x : Fin M → ℂ) {Ψ : (Fin N → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1)
    (i : Fin N) (C : ℝ) (hC : 0 ≤ C)
    (hi : (∑ f, star (Ψ f) *
      (star (x (f i)) * ∑ b, x b * Ψ (update f i b))) = (C : ℂ)) :
    (N : ℝ) * C ≤ ∑ b, ‖x b‖ ^ 2 := by
  let P := fun (r : Fin N) (w : (Fin N → Fin M) → ℂ) (g : Fin N → Fin M) =>
    star (x (g r)) * ∑ b, x b * w (update g r b)
  let X : ℝ := ∑ b, ‖x b‖ ^ 2
  let W := fun f => ∑ j, P j Ψ f
  have hsingle (j : Fin N) : (∑ f, star (Ψ f) * P j Ψ f) = C :=
    (equal_occupations x ha j i).trans hi
  have hw : (∑ f, star (Ψ f) * W f) = ((N * C : ℝ) : ℂ) := by
    simp only [W, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hsingle]
    simp [nsmul_eq_mul]
  have pair (j k : Fin N) : (∑ f, star (P j Ψ f) * P k Ψ f) =
      if j = k then (X : ℂ) * C else 0 := by
    refine Eq.trans (coordinate_adjoint x j Ψ (P k Ψ)) ?_
    change (∑ f, star (Ψ f) * P j (P k Ψ) f) = _
    have hp (f) : P j (P k Ψ) f = if j = k then (X : ℂ) * P j Ψ f else 0 :=
      coordinate_twice x ha j k f
    simp_rw [hp]
    by_cases h : j = k
    · simp only [if_pos h]
      rw [← hsingle j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    · simp [h]
  have normW : (∑ f, ‖W f‖ ^ 2) = X * (N * C) := by
    apply Complex.ofReal_injective
    rw [← complex_length]
    change (∑ f, star (W f) * W f) = _
    have hW (f) : star (W f) * W f = ∑ j, ∑ k, star (P j Ψ f) * P k Ψ f := by
      rw [show W f = ∑ j, P j Ψ f by rfl, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hW]
    rw [Finset.sum_comm]
    have row (j : Fin N) : (∑ f, ∑ k, star (P j Ψ f) * P k Ψ f) = (X : ℂ) * C := by
      rw [Finset.sum_comm]
      simp_rw [pair]
      simp
    simp_rw [row]
    simp [nsmul_eq_mul]
    ring
  have cs := cauchy_sum (fun f => star (Ψ f)) W
  rw [hw, normW, Complex.norm_real, Real.norm_eq_abs, sq_abs] at cs
  simp only [norm_star, hu, one_mul] at cs
  rw [sq] at cs
  rcases (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hC).eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  exact le_of_mul_le_mul_right cs hpos

lemma singleton_contraction {R : ℕ} {Ψ : (Fin (1 + R) → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1)
    (x : (Fin 1 → Fin M) → ℂ) :
    ((1 + R : ℕ) : ℝ) * (∑ L : Fin R → Fin M, ‖∑ I, x I * Ψ (Fin.append I L)‖ ^ 2) ≤
      ∑ I, ‖x I‖ ^ 2 := by
  let i := Fin.castAdd R (0 : Fin 1)
  let e := (Equiv.funUnique (Fin 1) (Fin M)).symm
  let z := fun b => x (e b)
  have hz : (∑ b, ‖z b‖ ^ 2) = ∑ I, ‖x I‖ ^ 2 := Equiv.sum_comp e (fun I => ‖x I‖ ^ 2)
  rw [← hz]
  refine pauli_occupation z ha hu i _ (by positivity) ?_
  have h0 (I : Fin 1 → Fin M) (L : Fin R → Fin M) :
      z (Fin.append I L i) = x I := by
    dsimp only [z, i]
    rw [Fin.append_left]
    exact congrArg x (e.apply_symm_apply I)
  have h1 (I : Fin 1 → Fin M) (L : Fin R → Fin M) (b : Fin M) :
      update (Fin.append I L) i b = Fin.append (e b) L := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · rw [Subsingleton.elim a (0 : Fin 1), Fin.append_left]
      exact update_self _ _ _
    · have hne : Fin.natAdd 1 a ≠ i := by
        intro hx
        have := congrArg Fin.val hx
        simp [i] at this
      rw [update_of_ne hne, Fin.append_right, Fin.append_right]
  have h2 (I : Fin 1 → Fin M) (L : Fin R → Fin M) :
      (∑ b, z b * Ψ (update (Fin.append I L) i b)) = ∑ J, x J * Ψ (Fin.append J L) := by
    simp_rw [h1]
    exact Equiv.sum_comp e (fun J => x J * Ψ (Fin.append J L))
  rw [← Equiv.sum_comp (Fin.appendEquiv 1 R), Fintype.sum_prod_type, Finset.sum_comm,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  change (∑ I, star (Ψ (Fin.append I L)) * (star (z (Fin.append I L i)) *
    ∑ b, z b * Ψ (update (Fin.append I L) i b))) = _
  simp_rw [h0, h2]
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  change _ = star (∑ I, x I * Ψ (Fin.append I L)) * _
  rw [star_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun I _ => by rw [star_mul, mul_assoc]

lemma one_particle {R : ℕ} {Ψ : (Fin (1 + R) → Fin M) → ℂ}
    (ha : Antisymmetric Ψ) (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1)
    (x : (Fin 1 → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ) :
    ((1 + R : ℕ) : ℝ) * ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
      (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  simp_rw [← Finset.sum_mul]
  have cs := cauchy_sum (fun L => ∑ I, x I * Ψ (Fin.append I L)) y
  refine le_trans (mul_le_mul_of_nonneg_left cs (by positivity)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (singleton_contraction ha hu x) (by positivity)

end Pauli

section Filled

open Finset

variable {N K R : ℕ}

/-- A configuration with a repeated label has zero amplitude. -/
lemma zero_repeated {M : ℕ} {Ψ : (Fin N → Fin M) → ℂ} (ha : Antisymmetric Ψ)
    (f : Fin N → Fin M) (hf : ¬ Function.Injective f) : Ψ f = 0 := by
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hf
  have ht : f ∘ Equiv.swap i j = f := by
    funext k
    by_cases hi : k = i
    · simp [hi, he]
    by_cases hj : k = j
    · simp [hj, he]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hs := ha (Equiv.swap i j) f
  rw [ht, Equiv.Perm.sign_swap hn] at hs
  have hh : (2 : ℂ) * Ψ f = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    simpa using hs
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

lemma sum_permutations {α : Type} [AddCommMonoid α] (F : (Fin N → Fin N) → α)
    (h : ∀ f, ¬ Function.Injective f → F f = 0) :
    (∑ f, F f) = ∑ σ : Equiv.Perm (Fin N), F σ := by
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin N) => ⇑σ)
    (fun _ _ he => Equiv.ext (congrFun he)) _ _ ?_ (fun _ => rfl)
  intro f hf
  apply h
  intro hi
  exact hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), rfl⟩

lemma amplitude_on_permutations {Ψ : (Fin N → Fin N) → ℂ} (ha : Antisymmetric Ψ)
    (σ : Equiv.Perm (Fin N)) : ‖Ψ σ‖ = ‖Ψ id‖ := by
  have he : Ψ σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Ψ id := ha σ id
  rw [he, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
  simp

lemma filled_amplitude {Ψ : (Fin N → Fin N) → ℂ} (ha : Antisymmetric Ψ)
    (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1) :
    (N.factorial : ℝ) * ‖Ψ id‖ ^ 2 = 1 := by
  rw [sum_permutations (fun f => ‖Ψ f‖ ^ 2)
    (fun f hf => by simp [zero_repeated ha f hf])] at hu
  simp_rw [amplitude_on_permutations ha] at hu
  simpa [Fintype.card_perm, nsmul_eq_mul] using hu

/-- At most (N−K)! permutations extend any injection on K prescribed slots.
Divide by a fixed extension so that the resulting permutation is supported
on the complementary slots. -/
lemma extension_count (a : Fin K → Fin N) (hinj : Function.Injective a)
    (I : Fin K → Fin N) :
    #{σ : Equiv.Perm (Fin N) | σ ∘ a = I} ≤ (N - K).factorial := by
  let S := (univ.image a)ᶜ
  let T := univ.filter (fun σ : Equiv.Perm (Fin N) => σ ∘ a = I)
  change #T ≤ _
  by_cases hx : T.Nonempty
  · obtain ⟨σ, hσ⟩ := hx
    have hS : #(permsOfFinset S) = (N - K).factorial := by
      rw [card_perms_of_finset]
      simp [S, card_compl, card_image_of_injective _ hinj]
    rw [← hS]
    refine card_le_card_of_injOn (fun τ => σ⁻¹ * τ) ?_ (fun _ _ _ _ he => mul_left_cancel he)
    intro τ hτ
    change σ⁻¹ * τ ∈ permsOfFinset S
    rw [mem_perms_of_finset_iff]
    intro j hj
    apply mem_compl.mpr
    intro hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    have hst : τ ∘ a = σ ∘ a :=
      (mem_filter.mp hτ).2.trans (mem_filter.mp hσ).2.symm
    have he : τ (a i) = σ (a i) := congrFun hst i
    apply hj
    simp [he]
  · simp [not_nonempty_iff_eq_empty.mp hx]

lemma extension_estimate (a : Fin K → Fin N) (hinj : Function.Injective a)
    (x : (Fin K → Fin N) → ℂ) :
    (∑ σ : Equiv.Perm (Fin N), ‖x (σ ∘ a)‖ ^ 2) ≤
      ((N - K).factorial : ℝ) * ∑ I, ‖x I‖ ^ 2 := by
  rw [← sum_fiberwise' univ (fun σ : Equiv.Perm (Fin N) => σ ∘ a) (fun I => ‖x I‖ ^ 2),
    mul_sum]
  refine sum_le_sum fun I _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (extension_count a hinj I)) (sq_nonneg _)

/-- When every orbital is filled, only permutations contribute. The two
fiber bounds cancel the binomial normalization exactly. -/
lemma filled_cut {Ψ : (Fin (K + R) → Fin (K + R)) → ℂ} (ha : Antisymmetric Ψ)
    (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1) (x : (Fin K → Fin (K + R)) → ℂ)
    (y : (Fin R → Fin (K + R)) → ℂ) :
    ((K + R).choose K : ℝ) * ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
      (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  let u := fun σ : Equiv.Perm (Fin (K + R)) => Ψ σ * x (σ ∘ Fin.castAdd R)
  let v := fun σ : Equiv.Perm (Fin (K + R)) => y (σ ∘ Fin.natAdd K)
  have hx := extension_estimate (Fin.castAdd R) (Fin.castAdd_injective _ _) x
  have hy := extension_estimate (Fin.natAdd K) (Fin.natAdd_injective _ _) y
  rw [Nat.add_sub_cancel_left] at hx
  rw [Nat.add_sub_cancel] at hy
  have hu' : (∑ σ, ‖u σ‖ ^ 2) ≤
      ‖Ψ id‖ ^ 2 * (R.factorial * ∑ I, ‖x I‖ ^ 2) := by
    simp only [u, norm_mul, mul_pow, amplitude_on_permutations ha, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have he : (∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L) = ∑ σ, u σ * v σ := by
    rw [pairing_as_sum, sum_permutations _ (fun f hf => by simp [zero_repeated ha f hf])]
    exact sum_congr rfl fun σ _ => (mul_assoc _ _ _).symm
  rw [he]
  have hp := (cauchy_sum u v).trans (mul_le_mul hu' hy (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ (K + R).choose K)).trans
  have count : ((K + R).choose K : ℝ) * K.factorial * R.factorial =
      (K + R).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial K R
  have hΨ := filled_amplitude ha hu
  calc
    _ = (((K + R).choose K : ℝ) * K.factorial * R.factorial * ‖Ψ id‖ ^ 2) *
          ((∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2) := by ring
    _ ≤ _ := by rw [count, hΨ, one_mul]

lemma filled_constant (n K : ℕ) (hk : K ≤ 2 * n) :
    yangBound n n (K / 2) (K % 2 == 0) = 1 := by
  by_cases he : K % 2 = 0
  · have hn : (0 : ℝ) < n.choose (K / 2) := by
      exact_mod_cast Nat.choose_pos (show K / 2 ≤ n by omega)
    simp [yangBound, he, hn.ne']
  · have hn : (0 : ℝ) < (n - 1).choose (K / 2) := by
      exact_mod_cast Nat.choose_pos (show K / 2 ≤ n - 1 by omega)
    simp [yangBound, he, hn.ne']

end Filled

section Pairs

open Function Equiv

variable {M n : ℕ}

lemma sum_cons {α : Type} [AddCommMonoid α] (F : (Fin (n + 1) → Fin M) → α) :
    (∑ f, F f) = ∑ a, ∑ g : Fin n → Fin M, F (Fin.cons a g) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Fin M)), Fintype.sum_prod_type]
  rfl

lemma swap_sign {w : (Fin n → Fin M) → ℂ} (hw : Antisymmetric w)
    {i j : Fin n} (h : i ≠ j) (f : Fin n → Fin M) :
    w (f ∘ swap i j) = - w f := by
  rw [hw, Perm.sign_swap h]
  simp

lemma anti_of_swaps {w : (Fin n → Fin M) → ℂ}
    (h : ∀ i j : Fin n, i ≠ j → ∀ f, w (f ∘ swap i j) = - w f) :
    Antisymmetric w := by
  intro σ
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul σ i j hij ih =>
    intro f
    change w ((f ∘ swap i j) ∘ σ) = _
    rw [ih, h _ _ hij, map_mul, Perm.sign_swap hij]
    simp

lemma anti_slice {w : (Fin (n + 1) → Fin M) → ℂ} (hw : Antisymmetric w) (a : Fin M) :
    Antisymmetric (fun f : Fin n → Fin M => w (Fin.cons a f)) := by
  apply anti_of_swaps
  intro i j hij f
  have h : (Fin.cons a (f ∘ swap i j) : Fin (n + 1) → Fin M) =
      Fin.cons a f ∘ swap i.succ j.succ := by
    funext p
    cases p using Fin.cases with
    | zero => simp [swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero i)) (Ne.symm (Fin.succ_ne_zero j))]
    | succ k =>
      by_cases hi : k = i
      · subst k
        simp
      by_cases hj : k = j
      · subst k
        simp
      simp [swap_apply_of_ne_of_ne hi hj,
        swap_apply_of_ne_of_ne (show k.succ ≠ i.succ by simpa using hi)
          (show k.succ ≠ j.succ by simpa using hj)]
  rw [h, swap_sign hw (by simpa using hij)]

lemma cons_flip (f : Fin n → Fin M) (a : Fin M) (i : Fin n) :
    (Fin.cons (f i) (update f i a) : Fin (n + 1) → Fin M) =
      Fin.cons a f ∘ swap 0 i.succ := by
  funext p
  cases p using Fin.cases with
  | zero => simp
  | succ j =>
    by_cases h : j = i
    · subst j
      rw [Function.comp_apply, swap_apply_right, Fin.cons_zero, Fin.cons_succ, update_self]
    · rw [Function.comp_apply, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using h),
        Fin.cons_succ, Fin.cons_succ, update_of_ne h]

lemma anti_cons {w : (Fin (n + 1) → Fin M) → ℂ} (hw : Antisymmetric w)
    (a : Fin M) (f : Fin n → Fin M) (i : Fin n) :
    w (Fin.cons (f i) (update f i a)) = -w (Fin.cons a f) := by
  rw [cons_flip, swap_sign hw (Ne.symm (Fin.succ_ne_zero _))]

lemma anti_of_first {w : (Fin (n + 1) → Fin M) → ℂ}
    (h : ∀ (a : Fin M) (f : Fin n → Fin M) (i : Fin n),
      w (Fin.cons (f i) (update f i a)) = -w (Fin.cons a f)) : Antisymmetric w := by
  have hs (j : Fin (n + 1)) (hj : j ≠ 0) (f : Fin (n + 1) → Fin M) :
      w (f ∘ swap 0 j) = -w f := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ i =>
      have ht := h (f 0) (Fin.tail f) i
      rwa [cons_flip, Fin.cons_self_tail] at ht
  apply anti_of_swaps
  intro i j hij f
  by_cases hi : i = 0
  · subst i
    exact hs j (Ne.symm hij) f
  by_cases hj : j = 0
  · subst j
    rw [Equiv.swap_comm]
    exact hs i hi f
  rw [← Equiv.swap_mul_swap_mul_swap hj (Ne.symm hij), Equiv.swap_comm j 0]
  change w (((f ∘ swap 0 i) ∘ swap 0 j) ∘ swap 0 i) = _
  rw [hs _ hi, hs _ hj, hs _ hi, neg_neg]

/- C creates a particle from a family indexed by its orbital. -/
variable (C : ∀ r : ℕ, (Fin M → (Fin r → Fin M) → ℂ) → (Fin (r + 1) → Fin M) → ℂ)
    (hc : ∀ r v a f, C r v (Fin.cons a f) = v a f - ∑ j, v (f j) (update f j a))

include hc

lemma creation_anti (v : Fin M → (Fin n → Fin M) → ℂ)
    (hv : ∀ a, Antisymmetric (v a)) : Antisymmetric (C n v) := by
  apply anti_of_first
  intro a f i
  rw [hc, hc]
  let F := fun j => v (f j) (update f j a)
  let G := fun j => v (update f i a j) (update (update f i a) j (f i))
  have hi : G i = v a f := by simp [G, update_idem, update_eq_self]
  have hj (j : Fin n) (h : j ≠ i) : G j = -F j := by
    have he : update (update f i a) j (f i) = update f j a ∘ swap i j := by
      funext k
      by_cases e : k = i
      · subst k
        simp [Ne.symm h]
      by_cases e' : k = j
      · subst k
        simp [Ne.symm h]
      simp [swap_apply_of_ne_of_ne e e', e, e']
    dsimp [F, G]
    rw [update_of_ne h, he, swap_sign (hv _) (Ne.symm h)]
  have ht : (∑ j, (G j + F j)) = v a f + F i := by
    rw [Finset.sum_eq_single i, hi]
    · intro j _ h
      rw [hj j h, neg_add_cancel]
    · simp
  rw [Finset.sum_add_distrib] at ht
  change F i - ∑ j, G j = -(v a f - ∑ j, F j)
  linear_combination -ht

lemma creation_adjoint {w : (Fin (n + 1) → Fin M) → ℂ} (hw : Antisymmetric w)
    (v : Fin M → (Fin n → Fin M) → ℂ) :
    (∑ f, star (w f) * C n v f) =
      ((n + 1 : ℕ) : ℂ) * ∑ a, ∑ g, star (w (Fin.cons a g)) * v a g := by
  let t := ∑ a, ∑ g, star (w (Fin.cons a g)) * v a g
  have hi (i : Fin n) : (∑ a, ∑ g, star (w (Fin.cons a g)) * v (g i) (update g i a)) = -t := by
    rw [Finset.sum_comm, swap_coordinate_sum i]
    simp only [update_self, update_idem, update_eq_self, anti_cons hw, star_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [sum_cons]
  simp only [hc, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  have ht : (∑ a, ∑ g : Fin n → Fin M, ∑ i, star (w (Fin.cons a g)) *
      v (g i) (update g i a)) = ∑ _ : Fin n, -t := by
    simp_rw [show ∀ a, (∑ g : Fin n → Fin M, ∑ i, star (w (Fin.cons a g)) *
      v (g i) (update g i a)) =
      ∑ i, ∑ g : Fin n → Fin M, star (w (Fin.cons a g)) * v (g i) (update g i a)
      from fun _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hi i
  rw [ht]
  simp only [← Finset.mul_sum]
  change t - (∑ _ : Fin n, -t) = ((n + 1 : ℕ) : ℂ) * t
  simp [nsmul_eq_mul]
  ring

lemma creation_car (v : Fin M → (Fin (n + 1) → Fin M) → ℂ)
    (hv : ∀ b, Antisymmetric (v b)) (a : Fin M) (f : Fin (n + 1) → Fin M) :
    C (n + 1) v (Fin.cons a f) =
      v a f - C n (fun b g => v b (Fin.cons a g)) f := by
  rw [hc]
  congr 1
  cases f using Fin.consCases with
  | cons b g =>
    rw [hc, Fin.sum_univ_succ]
    have h0 : update (Fin.cons b g : Fin (n + 1) → Fin M) 0 a = Fin.cons a g := by
      funext j
      cases j using Fin.cases <;> simp
    rw [h0, Fin.cons_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.cons_succ, ← Fin.cons_update]
    have he := anti_cons (hv (g i)) a (update g i b) i
    rw [update_self, update_idem] at he
    exact he

lemma creation_combine (u v w : Fin M → (Fin n → Fin M) → ℂ)
    (f : Fin (n + 1) → Fin M) :
    C n (fun i g => -(u i g) + v i g + w i g) f =
      - C n u f + C n v f + C n w f := by
  cases f using Fin.consCases
  simp only [hc, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

omit hc in
lemma scaled_anti {w : (Fin n → Fin M) → ℂ} (hw : Antisymmetric w) (c : ℂ) :
    Antisymmetric (fun f => c * w f) := by
  intro σ f
  dsimp only
  rw [hw σ f]
  ring

variable (x : Fin M → Fin M → ℂ)
  (D : ∀ r : ℕ, ((Fin r → Fin M) → ℂ) → (Fin (r + 2) → Fin M) → ℂ)
  (hd : ∀ r w, D r w = C (r + 1) (fun a => C r (fun b g => x a b * w g)))

include hd

lemma pair_anti {w : (Fin n → Fin M) → ℂ} (hw : Antisymmetric w) :
    Antisymmetric (D n w) := by
  rw [hd]
  exact creation_anti C hc _ fun a => creation_anti C hc _ fun b => scaled_anti hw _

lemma pair_adjoint {w : (Fin (n + 2) → Fin M) → ℂ}
    (hw : Antisymmetric w) (y : (Fin n → Fin M) → ℂ) :
    (∑ f, star (w f) * D n y f) =
      ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        ∑ a, ∑ b, ∑ g, star (w (Fin.cons a (Fin.cons b g))) * (x a b * y g) := by
  rw [hd, creation_adjoint C hc hw, mul_assoc, Finset.mul_sum _ _ ((↑(n + 1 : ℕ) : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact creation_adjoint C hc (anti_slice hw a) _

lemma pair_car (hx : ∀ i j, x i j = - x j i)
    {y : (Fin (n + 2) → Fin M) → ℂ} (hy : Antisymmetric y)
    (a b : Fin M) (f : Fin (n + 2) → Fin M) :
    D (n + 2) y (Fin.cons a (Fin.cons b f)) =
      2 * x a b * y f - 2 * C (n + 1) (fun c g => x a c * y (Fin.cons b g)) f +
      2 * C (n + 1) (fun c g => x b c * y (Fin.cons a g)) f +
      D n (fun g => y (Fin.cons a (Fin.cons b g))) f := by
  let V := fun i => C (n + 2) (fun j g => x i j * y g)
  have hV (i : Fin M) : Antisymmetric (V i) :=
    creation_anti C hc _ fun j => scaled_anti hy _
  have h1 (i j : Fin M) (g : Fin (n + 2) → Fin M) :
      V i (Fin.cons j g) = x i j * y g -
        C (n + 1) (fun d u => x i d * y (Fin.cons j u)) g :=
    creation_car C hc _ (fun d => scaled_anti hy (x i d)) j g
  have h2 (i : Fin M) (g : Fin (n + 1) → Fin M) :
      V i (Fin.cons a (Fin.cons b g)) =
        -(x a i * y (Fin.cons b g)) + x b i * y (Fin.cons a g) +
        C n (fun d u => x i d * y (Fin.cons a (Fin.cons b u))) g := by
    rw [h1, creation_car C hc _ (fun d => scaled_anti (anti_slice hy a) (x i d)),
      hx i a, hx i b]
    ring
  rw [hd (n + 2), hd n]
  change C (n + 3) V (Fin.cons a (Fin.cons b f)) = _
  rw [creation_car C hc _ hV, creation_car C hc _ (fun i => anti_slice (hV i) a)]
  simp_rw [h2]
  rw [creation_combine C hc (fun c g => x a c * y (Fin.cons b g))
      (fun c g => x b c * y (Fin.cons a g))
      (fun c => C n (fun d u => x c d * y (Fin.cons a (Fin.cons b u)))),
      h1, h1, hx b a]
  ring

omit hd in
lemma creation_sum {ι : Type} [Fintype ι] (z : ι → ℂ)
    (v : ι → Fin M → (Fin n → Fin M) → ℂ) (f : Fin (n + 1) → Fin M) :
    (∑ i, z i * C n (v i) f) = C n (fun a g => ∑ i, z i * v i a g) f := by
  cases f using Fin.consCases
  simp only [hc, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => z i * v i _ _)]

lemma pair_sum {ι : Type} [Fintype ι] (z : ι → ℂ)
    (v : ι → (Fin n → Fin M) → ℂ) (f : Fin (n + 2) → Fin M) :
    (∑ i, z i * D n (v i) f) = D n (fun g => ∑ i, z i * v i g) f := by
  simp_rw [hd]
  rw [creation_sum C hc z (fun i a => C n (fun b g => x a b * v i g))]
  congr 1
  funext a u
  rw [creation_sum C hc z (fun i b g => x a b * v i g)]
  congr 1
  funext b g
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pair_contract_adjoint {w : (Fin (n + 2) → Fin M) → ℂ}
    (hw : Antisymmetric w) (y : (Fin n → Fin M) → ℂ) :
    (∑ f, star (w f) * D n y f) =
      ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        ∑ g, star (∑ a, ∑ b, star (x a b) * w (Fin.cons a (Fin.cons b g))) * y g := by
  rw [pair_adjoint C hc x D hd hw]
  congr 1
  simp only [star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun g a => ∑ b, star (w (Fin.cons a (Fin.cons b g))) * (x a b * y g))]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma pair_composition (hx : ∀ i j, x i j = - x j i)
    {y : (Fin (n + 2) → Fin M) → ℂ} (hy : Antisymmetric y)
    (f : Fin (n + 2) → Fin M) :
    (∑ a, ∑ b, star (x a b) * D (n + 2) y (Fin.cons a (Fin.cons b f))) =
      2 * (∑ a, ∑ b, star (x a b) * x a b) * y f -
      4 * C (n + 1) (fun c g =>
        ∑ a, x a c * ∑ b, star (x a b) * y (Fin.cons b g)) f +
      D n (fun g => ∑ a, ∑ b, star (x a b) * y (Fin.cons a (Fin.cons b g))) f := by
  let T := fun a b => C (n + 1) (fun c g => x a c * y (Fin.cons b g)) f
  have hT : (∑ a, ∑ b, star (x a b) * T a b) =
      C (n + 1) (fun c g => ∑ a, x a c * ∑ b, star (x a b) * y (Fin.cons b g)) f := by
    have inner (a) : (∑ b, star (x a b) * T a b) =
        C (n + 1) (fun c g => x a c * ∑ b, star (x a b) * y (Fin.cons b g)) f := by
      rw [show (∑ b, star (x a b) * T a b) = C (n + 1)
        (fun c g => ∑ b, star (x a b) * (x a c * y (Fin.cons b g))) f from
        creation_sum C hc _ (fun b c g => x a c * y (Fin.cons b g)) f]
      congr 1
      funext c g
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [inner]
    simpa only [one_mul] using creation_sum C hc (fun _ => (1 : ℂ))
      (fun a c g => x a c * ∑ b, star (x a b) * y (Fin.cons b g)) f
  have hS : (∑ a, ∑ b, star (x a b) * T b a) = -(∑ a, ∑ b, star (x a b) * T a b) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hx b a, star_neg, neg_mul]
  have hD : (∑ a, ∑ b, star (x a b) * D n (fun g => y (Fin.cons a (Fin.cons b g))) f) =
      D n (fun g => ∑ a, ∑ b, star (x a b) * y (Fin.cons a (Fin.cons b g))) f := by
    have inner (a) := pair_sum C hc x D hd (fun b => star (x a b))
      (fun b g => y (Fin.cons a (Fin.cons b g))) f
    simp_rw [inner]
    simpa only [one_mul] using pair_sum C hc x D hd (fun _ => (1 : ℂ))
      (fun a g => ∑ b, star (x a b) * y (Fin.cons a (Fin.cons b g))) f
  have h0 (a b) : star (x a b) * D (n + 2) y (Fin.cons a (Fin.cons b f)) =
      2 * (star (x a b) * x a b) * y f -
      2 * (star (x a b) * T a b) + 2 * (star (x a b) * T b a) +
      star (x a b) * D n (fun g => y (Fin.cons a (Fin.cons b g))) f := by
    rw [pair_car C hc x D hd hx hy]
    dsimp [T]
    ring
  simp only [h0, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [hD, hS, hT]
  ring

omit hc hd in
lemma table_length {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → κ → ℂ) :
    (∑ i, ∑ j, star (v i j) * v i j) = ((∑ i, ∑ j, ‖v i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => complex_length (v i)

omit hd in
lemma mixed_term {y : (Fin (n + 2) → Fin M) → ℂ} (hy : Antisymmetric y)
    (Z : Fin M → (Fin (n + 1) → Fin M) → ℂ)
    (hz : ∀ i g, Z i g = ∑ j, star (x i j) * y (Fin.cons j g)) :
    (∑ f, star (y f) * C (n + 1) (fun c g => ∑ a, x a c * Z a g) f) =
      ((n + 2 : ℕ) : ℂ) * ((∑ i, ∑ g, ‖Z i g‖ ^ 2 : ℝ) : ℂ) := by
  rw [creation_adjoint C hc hy, ← table_length]
  congr 1
  have inner (a) (g) : star (Z a g) * Z a g =
      ∑ c, star (y (Fin.cons c g)) * (x a c * Z a g) := by
    nth_rw 1 [hz a g]
    simp only [star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc]
  simp_rw [inner]
  simp only [Finset.mul_sum]
  have comm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (U : α → β → γ → ℂ) :
      (∑ i, ∑ j, ∑ k, U i j k) = ∑ k, ∑ j, ∑ i, U i j k := by
    simp_rw [show ∀ i, (∑ j, ∑ k, U i j k) = ∑ k, ∑ j, U i j k from fun _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact comm _

lemma pair_length {y : (Fin (n + 2) → Fin M) → ℂ}
    (hx : ∀ i j, x i j = - x j i) (hy : Antisymmetric y)
    (Z : Fin M → (Fin (n + 1) → Fin M) → ℂ)
    (hz : ∀ i g, Z i g = ∑ j, star (x i j) * y (Fin.cons j g))
    (B : (Fin n → Fin M) → ℂ)
    (hb : ∀ g, B g = ∑ a, ∑ b, star (x a b) * y (Fin.cons a (Fin.cons b g))) :
    (∑ f, ‖D (n + 2) y f‖ ^ 2) =
      (n + 4 : ℝ) * (n + 3) * (2 * (∑ a, ∑ b, ‖x a b‖ ^ 2) * (∑ f, ‖y f‖ ^ 2) -
        4 * (n + 2) * (∑ i, ∑ g, ‖Z i g‖ ^ 2) +
        (n + 2) * (n + 1) * ∑ g, ‖B g‖ ^ 2) := by
  let U := C (n + 1) (fun c g => ∑ a, x a c * Z a g)
  have hB : (∑ f, star (y f) * D n B f) =
      ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * ((∑ g, ‖B g‖ ^ 2 : ℝ) : ℂ) := by
    rw [pair_contract_adjoint C hc x D hd hy, ← complex_length]
    simp only [← hb, dotProduct, Pi.star_apply]
  have cy := pair_contract_adjoint C hc x D hd (pair_anti C hc x D hd hy) y
  have c0 (f) : (∑ a, ∑ b, star (x a b) * D (n + 2) y (Fin.cons a (Fin.cons b f))) =
      2 * ((∑ a, ∑ b, ‖x a b‖ ^ 2 : ℝ) : ℂ) * y f - 4 * U f + D n B f := by
    rw [pair_composition C hc x D hd hx hy, table_length]
    simp only [U, hz, ← hb]
  have c1 := congrArg star cy
  simp only [star_sum, star_mul, star_star, star_natCast, c0] at c1
  have hU : (∑ f, star (y f) * U f) =
      ((n + 2 : ℕ) : ℂ) * ((∑ i, ∑ g, ‖Z i g‖ ^ 2 : ℝ) : ℂ) :=
    mixed_term C hc x hy Z hz
  have hy0 : (∑ f, star (y f) * y f) = ((∑ f, ‖y f‖ ^ 2 : ℝ) : ℂ) := complex_length _
  have c2 (f) : star (y f) * (2 * ((∑ a, ∑ b, ‖x a b‖ ^ 2 : ℝ) : ℂ) * y f -
      4 * U f + D n B f) =
      2 * ((∑ a, ∑ b, ‖x a b‖ ^ 2 : ℝ) : ℂ) * (star (y f) * y f) -
      4 * (star (y f) * U f) + star (y f) * D n B f := by ring
  simp only [c2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hU, hB, hy0] at c1
  apply Complex.ofReal_injective
  rw [← complex_length]
  refine c1.trans ?_
  push_cast
  ring

omit hc hd in
lemma anti_sum {ι : Type} [Fintype ι] (v : ι → (Fin n → Fin M) → ℂ)
    (hv : ∀ i, Antisymmetric (v i)) :
    Antisymmetric (fun f => ∑ i, v i f) := by
  intro σ f
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hv i σ f

omit hc hd in
lemma table_cauchy {ι κ : Type} [Fintype ι] [Fintype κ] (u v : ι → κ → ℂ) :
    ‖∑ i, ∑ j, star (u i j) * v i j‖ ^ 2 ≤
      (∑ i, ∑ j, ‖u i j‖ ^ 2) * ∑ i, ∑ j, ‖v i j‖ ^ 2 := by
  simpa only [Fintype.sum_prod_type, norm_star] using
    cauchy_sum (fun z : ι × κ => star (u z.1 z.2)) (fun z => v z.1 z.2)

omit hd in
lemma orbital_adjoint (B : (Fin n → Fin M) → ℂ)
    {w : (Fin (n + 1) → Fin M) → ℂ} (hw : Antisymmetric w) (i : Fin M) :
    (∑ f, star (w f) * C n (fun j g => if j = i then B g else 0) f) =
      ((n + 1 : ℕ) : ℂ) * ∑ g, star (w (Fin.cons i g)) * B g := by
  rw [creation_adjoint C hc hw]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

omit hd in
lemma vacancies {B : (Fin n → Fin M) → ℂ} (hb : Antisymmetric B) :
    let A := fun i : Fin M => C n (fun j g => if j = i then B g else 0)
    (∑ i, ∑ f, ‖A i f‖ ^ 2) =
      (n + 1 : ℝ) * (M - (n : ℝ)) * ∑ g, ‖B g‖ ^ 2 := by
  intro A
  have antiA (i : Fin M) : Antisymmetric (A i) := by
    refine creation_anti C hc _ ?_
    intro j
    by_cases hj : j = i
    · simpa only [if_pos hj] using hb
    · intro σ g
      simp [hj]
  have hsum (g : Fin n → Fin M) :
      (∑ i, A i (Fin.cons i g)) = ((M : ℂ) - n) * B g := by
    simp only [A, hc, if_true, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => if g j = i then B (update g j i) else 0)]
    simp [update_eq_self, nsmul_eq_mul, sub_mul]
  have hu (i) : (∑ f, star (A i f) * A i f) =
      ((n + 1 : ℕ) : ℂ) * ∑ g, star (A i (Fin.cons i g)) * B g :=
    orbital_adjoint C hc B (antiA i) i
  apply Complex.ofReal_injective
  rw [← table_length]
  simp_rw [hu]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, ← star_sum, hsum, star_mul, star_sub, star_natCast]
  have hB : (∑ g, star (B g) * B g) = ((∑ g, ‖B g‖ ^ 2 : ℝ) : ℂ) := complex_length _
  have he (g) : star (B g) * ((M : ℂ) - n) * B g = ((M : ℂ) - n) * (star (B g) * B g) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum, hB]
  push_cast
  ring

omit hd in
lemma contraction_estimate (Z : Fin M → (Fin (n + 1) → Fin M) → ℂ)
    (hZ : ∀ i, Antisymmetric (Z i)) (hdim : n ≤ M) :
    let B := fun g : Fin n → Fin M => ∑ i, Z i (Fin.cons i g)
    (n + 1 : ℝ) * (∑ g, ‖B g‖ ^ 2) ≤ (M - (n : ℝ)) * (∑ i, ∑ f, ‖Z i f‖ ^ 2) := by
  intro B
  let A := fun i : Fin M => C n (fun j g => if j = i then B g else 0)
  have hb : Antisymmetric B := anti_sum (fun i g => Z i (Fin.cons i g))
    (fun i => anti_slice (hZ i) i)
  have hA : (∑ i, ∑ f, ‖A i f‖ ^ 2) =
      (n + 1 : ℝ) * (M - (n : ℝ)) * ∑ g, ‖B g‖ ^ 2 := vacancies C hc hb
  have hpair (i) : (∑ f, star (Z i f) * A i f) =
      ((n + 1 : ℕ) : ℂ) * ∑ g, star (Z i (Fin.cons i g)) * B g :=
    orbital_adjoint C hc B (hZ i) i
  have hsum : (∑ i, ∑ f, star (Z i f) * A i f) =
      (((n + 1 : ℝ) * ∑ g, ‖B g‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpair]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, ← star_sum]
    rw [Complex.ofReal_mul, ← complex_length]
    push_cast
    rfl
  have cs := table_cauchy Z A
  rw [hsum, hA, Complex.norm_real, Real.norm_eq_abs, sq_abs] at cs
  by_cases h0 : B = 0
  · have hd : (0 : ℝ) ≤ M - (n : ℝ) := by exact sub_nonneg.mpr (by exact_mod_cast hdim)
    simp only [h0, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (mul_pos (by positivity : (0 : ℝ) < n + 1) (length_positive h0))
  rw [← sq]
  exact cs.trans_eq (by ring)

omit hc hd in
lemma sharp_step {m r X W Y B Z : ℝ} (hr : 0 ≤ r) (hm : r + 4 ≤ m)
    (hX : 0 ≤ X) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hb : m * (r + 1) * B ≤ (m - r) * X * Y)
    (hz : (r + 1) * B ≤ (m - r) * Z)
    (cs : ((r + 4) * (r + 3) * Y) ^ 2 ≤ W * ((r + 4) * (r + 3) *
      (2 * X * Y - 4 * (r + 2) * Z + (r + 2) * (r + 1) * B))) :
    m * (r + 3) * Y ≤ (m - (r + 2)) * X * W := by
  have m0 : 0 < m := by linarith
  have h0 : 0 ≤ m - r - 4 := by linarith
  have h1 : m * ((r + 1) * B - 4 * Z) ≤ (m - r - 4) * X * Y := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < m - r)
    linear_combination (m - r - 4) * hb + (4 * m) * hz
  have h2 : m * (2 * X * Y - 4 * (r + 2) * Z + (r + 2) * (r + 1) * B) ≤
      (m - (r + 2)) * (r + 4) * X * Y := by
    linear_combination (r + 2) * h1
  rcases hY.eq_or_lt with hzero | hp
  · rw [← hzero, mul_zero]
    have : 0 ≤ m - (r + 2) := by linarith
    positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r + 4) * (r + 3) * (r + 4) * Y)
  linear_combination m * cs + (W * (r + 4) * (r + 3)) * h2

omit hc hd in
lemma contracted_anti {w : (Fin (n + 2) → Fin M) → ℂ} (hw : Antisymmetric w) :
    Antisymmetric (fun g : Fin n → Fin M =>
      ∑ a, ∑ b, star (x a b) * w (Fin.cons a (Fin.cons b g))) :=
  anti_sum _ fun a => anti_sum _ fun b => scaled_anti (anti_slice (anti_slice hw a) b) _

lemma pair_CS {w : (Fin (n + 2) → Fin M) → ℂ} (hw : Antisymmetric w)
    (y : (Fin n → Fin M) → ℂ)
    (hy : ∀ g, y g = ∑ a, ∑ b, star (x a b) * w (Fin.cons a (Fin.cons b g))) :
    ((n + 2 : ℝ) * (n + 1) * ∑ g, ‖y g‖ ^ 2) ^ 2 ≤
      (∑ f, ‖w f‖ ^ 2) * ∑ f, ‖D n y f‖ ^ 2 := by
  have hp := pair_contract_adjoint C hc x D hd hw y
  have hq : (∑ f, star (w f) * D n y f) =
      (((n + 2 : ℝ) * (n + 1) * ∑ g, ‖y g‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hp, ← hy, Complex.ofReal_mul, ← complex_length]
    push_cast
    rfl
  have cs := cauchy_sum (fun f => star (w f)) (D n y)
  rw [hq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at cs
  simpa only [norm_star] using cs

omit hd in
lemma pair_contraction_estimate (hx : ∀ i j, x i j = - x j i)
    {y : (Fin (n + 2) → Fin M) → ℂ} (hy : Antisymmetric y) (hn : n ≤ M)
    (Z : Fin M → (Fin (n + 1) → Fin M) → ℂ)
    (hz : ∀ i g, Z i g = ∑ j, star (x i j) * y (Fin.cons j g)) :
    (n + 1 : ℝ) * (∑ g : Fin n → Fin M,
        ‖∑ a, ∑ b, star (x a b) * y (Fin.cons a (Fin.cons b g))‖ ^ 2) ≤
      (M - (n : ℝ)) * (∑ i, ∑ f, ‖Z i f‖ ^ 2) := by
  have hZ (i) : Antisymmetric (Z i) := by
    rw [funext (hz i)]
    exact anti_sum _ fun j => scaled_anti (anti_slice hy j) _
  have he (g : Fin n → Fin M) : (∑ i, Z i (Fin.cons i g)) =
      -(∑ a, ∑ b, star (x a b) * y (Fin.cons a (Fin.cons b g))) := by
    simp_rw [hz]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hx b a, star_neg, neg_mul]
  simpa only [he, norm_neg] using contraction_estimate C hc Z hZ hn

/-- Yang's exact two-particle estimate. The induction uses the creation
operator identity and the vacancy bound at two fewer particles. -/
lemma pair_bound (hx : ∀ i j, x i j = - x j i)
    (r : ℕ) (hr : r % 2 = 0) (hm : r + 2 ≤ M)
    (w : (Fin (r + 2) → Fin M) → ℂ) (hw : Antisymmetric w) :
    (M : ℝ) * (r + 1) * (∑ g : Fin r → Fin M,
        ‖∑ a, ∑ b, star (x a b) * w (Fin.cons a (Fin.cons b g))‖ ^ 2) ≤
      (M - (r : ℝ)) * (∑ a, ∑ b, ‖x a b‖ ^ 2) * ∑ f, ‖w f‖ ^ 2 := by
  induction r using Nat.twoStepInduction with
  | zero =>
    have he : (∑ f, ‖w f‖ ^ 2) =
        ∑ a, ∑ b, ‖w (Fin.cons a (Fin.cons b (default : Fin 0 → Fin M)))‖ ^ 2 := by
      rw [sum_cons]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_cons]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _
    rw [he, Fintype.sum_unique, Nat.cast_zero, zero_add, mul_one, sub_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (table_cauchy x (fun a b => w (Fin.cons a (Fin.cons b default)))) (by positivity)
  | one => omega
  | more n ih _ =>
    let y := fun g : Fin (n + 2) → Fin M =>
      ∑ a, ∑ b, star (x a b) * w (Fin.cons a (Fin.cons b g))
    let Z := fun i g => ∑ j, star (x i j) * y (Fin.cons j g)
    let B := fun g : Fin n → Fin M =>
      ∑ a, ∑ b, star (x a b) * y (Fin.cons a (Fin.cons b g))
    have hy : Antisymmetric y := contracted_anti x hw
    have hb := ih (by omega) (by omega) y hy
    have hz := pair_contraction_estimate C hc x hx hy (by omega) Z (fun _ _ => rfl)
    have cs := pair_CS C hc x D hd hw y (fun _ => rfl)
    rw [pair_length C hc x D hd hx hy Z (fun _ _ => rfl) B (fun _ => rfl)] at cs
    have h0 : (n : ℝ) + 4 ≤ M := by exact_mod_cast (show n + 4 ≤ M by omega)
    rw [Nat.cast_add, Nat.cast_ofNat, show (n : ℝ) + 2 + 2 = n + 4 by ring,
      show (n : ℝ) + 2 + 1 = n + 3 by ring] at cs
    rw [Nat.cast_add, Nat.cast_ofNat, show (n : ℝ) + 2 + 1 = n + 3 by ring]
    exact sharp_step (by positivity) h0 (by positivity) (by positivity) (by positivity) hb hz cs

end Pairs

section TwoElectrons

variable {M n R : ℕ}

lemma two_form_bound (v : Fin M → Fin M → ℂ) (hv : ∀ i j, v i j = - v j i)
    (hr : R % 2 = 0) (hm : R + 2 ≤ M)
    (w : (Fin (R + 2) → Fin M) → ℂ) (hw : Antisymmetric w) :
    (M : ℝ) * (R + 1) * (∑ g : Fin R → Fin M,
        ‖∑ a, ∑ b, star (v a b) * w (Fin.cons a (Fin.cons b g))‖ ^ 2) ≤
      (M - (R : ℝ)) * (∑ a, ∑ b, ‖v a b‖ ^ 2) * ∑ f, ‖w f‖ ^ 2 := by
  let C := fun (r : ℕ) (u : Fin M → (Fin r → Fin M) → ℂ)
      (f : Fin (r + 1) → Fin M) =>
    u (f 0) (Fin.tail f) - ∑ j, u (Fin.tail f j) (Function.update (Fin.tail f) j (f 0))
  have hc (r : ℕ) (u : Fin M → (Fin r → Fin M) → ℂ) (a : Fin M) (f : Fin r → Fin M) :
      C r u (Fin.cons a f) = u a f - ∑ j, u (f j) (Function.update f j a) := by
    simp only [C, Fin.tail_cons, Fin.cons_zero]
  let D := fun (r : ℕ) (u : (Fin r → Fin M) → ℂ) =>
    C (r + 1) (fun a => C r (fun b g => v a b * u g))
  exact pair_bound C hc v D (fun _ _ => rfl) hv R hr hm w hw

lemma sum_two {α : Type} [AddCommMonoid α] (F : (Fin 2 → Fin M) → α) :
    (∑ I, F I) = ∑ a, ∑ b, F (Fin.cons a (Fin.cons b default)) := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sum_cons]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _

lemma cast_pair (a b : Fin M) (g : Fin R → Fin M) :
    (Fin.cons a (Fin.cons b g) : Fin (R + 2) → Fin M) ∘ finCongr (Nat.add_comm 2 R) =
      Fin.append (Fin.cons a (Fin.cons b (default : Fin 0 → Fin M))) g := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Function.comp_apply]
    fin_cases j <;> rfl
  · rw [Fin.append_right, Function.comp_apply,
      show finCongr (Nat.add_comm 2 R) (Fin.natAdd 2 j) = j.succ.succ by
        apply Fin.ext
        simp,
      Fin.cons_succ, Fin.cons_succ]

lemma pair_contracted {Ψ : (Fin (2 + R) → Fin M) → ℂ}
    (hr : R % 2 = 0) (hm : R + 2 ≤ M) (ha : Antisymmetric Ψ)
    (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1)
    (x : (Fin 2 → Fin M) → ℂ) (hx : Antisymmetric x) :
    (M : ℝ) * (R + 1) * (∑ g : Fin R → Fin M, ‖∑ I, x I * Ψ (Fin.append I g)‖ ^ 2) ≤
      (M - (R : ℝ)) * ∑ I, ‖x I‖ ^ 2 := by
  let v := fun (a b : Fin M) => star (x (Fin.cons a (Fin.cons b default)))
  have hv (a b : Fin M) : v a b = -v b a := by
    have he : (Fin.cons b (Fin.cons a default) : Fin 2 → Fin M) ∘ Equiv.swap 0 1 =
        Fin.cons a (Fin.cons b default) := by
      funext j
      fin_cases j <;> simp
    dsimp only [v]
    rw [← he, swap_sign hx (by decide : (0 : Fin 2) ≠ 1), star_neg]
  let e := finCongr (Nat.add_comm 2 R)
  have hs := two_form_bound v hv hr hm _ (antisymmetric_relabel e ha)
  rw [unit_relabel e hu, mul_one] at hs
  have hL (g : Fin R → Fin M) :
      (∑ I, x I * Ψ (Fin.append I g)) =
        ∑ a, ∑ b, star (v a b) * Ψ (Fin.cons a (Fin.cons b g) ∘ e) := by
    rw [sum_two]
    simp only [v, star_star, e, cast_pair]
  simp_rw [hL]
  rw [sum_two (fun I => ‖x I‖ ^ 2)]
  simpa only [v, norm_star] using hs

lemma two_particle {m : ℕ} (hm : n ≤ m) (h : 2 + R = 2 * n)
    {Ψ : (Fin (2 + R) → Fin (2 * m)) → ℂ} (ha : Antisymmetric Ψ) (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1)
    (x : (Fin 2 → Fin (2 * m)) → ℂ) (hx : Antisymmetric x)
    (y : (Fin R → Fin (2 * m)) → ℂ) :
    ((2 * n).choose 2 : ℝ) * ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
      yangBound m n 1 true * (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  let u := fun L : Fin R → Fin (2 * m) => ∑ I, x I * Ψ (Fin.append I L)
  have hp := pair_contracted (by omega) (by omega) ha hu x hx
  have hc : ((2 * n).choose 2 : ℝ) * (∑ L, ‖u L‖ ^ 2) ≤
      yangBound m n 1 true * ∑ I, ‖x I‖ ^ 2 := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hr : (R : ℝ) = 2 * n - 2 := by
      have hh : (2 : ℝ) + R = 2 * n := by exact_mod_cast h
      linarith
    rw [Nat.cast_choose_two, yangBound]
    simp only [if_true, Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hm]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm0]
    push_cast at hp
    rw [hr] at hp
    dsimp only [u]
    linear_combination (n / 2 : ℝ) * hp
  simp_rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (cauchy_sum u y) (by positivity :
    (0 : ℝ) ≤ (2 * n).choose 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end TwoElectrons

/-- The alternating product inequality on even, smaller cuts. -/
def H1 : Prop :=
  ∀ m n K R : ℕ, 1 ≤ n → n < m → K + R = 2 * n → 4 ≤ K → K ≤ R → K % 2 = 0 →
  ∀ (x : (Fin K → Fin (2 * m)) → ℂ) (y : (Fin R → Fin (2 * m)) → ℂ),
    Antisymmetric x → Antisymmetric y →
    let v := fun f : Fin (K + R) → Fin (2 * m) => x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)
    ((2 * n).choose K : ℝ) * (∑ f, ‖∑ σ : Equiv.Perm (Fin (K + R)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)‖ ^ 2) ≤
      ((K + R).factorial : ℝ) ^ 2 * (yangBound m n (K / 2) true *
        (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2)

/-- The alternating product inequality on odd, smaller cuts. -/
def H2 : Prop :=
  ∀ m n K R : ℕ, 1 ≤ n → n < m → K + R = 2 * n → 3 ≤ K → K ≤ R → K % 2 = 1 →
  ∀ (x : (Fin K → Fin (2 * m)) → ℂ) (y : (Fin R → Fin (2 * m)) → ℂ),
    Antisymmetric x → Antisymmetric y →
    let v := fun f : Fin (K + R) → Fin (2 * m) => x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)
    ((2 * n).choose K : ℝ) * (∑ f, ‖∑ σ : Equiv.Perm (Fin (K + R)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)‖ ^ 2) ≤
      ((K + R).factorial : ℝ) ^ 2 * (yangBound m n (K / 2) false *
        (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2)

/-- Recover the overlap estimate from the smaller-cut exterior inequalities. -/
lemma small_cut (h1 : H1) (h2 : H2) (m n K R : ℕ)
    (hn : 1 ≤ n) (hm : n ≤ m) (h : K + R = 2 * n) (hle : K ≤ R)
    {Ψ : (Fin (K + R) → Fin (2 * m)) → ℂ} (ha : Antisymmetric Ψ)
    (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1) (x : (Fin K → Fin (2 * m)) → ℂ)
    (y : (Fin R → Fin (2 * m)) → ℂ) :
    ((2 * n).choose K : ℝ) * ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
      yangBound m n (K / 2) (K % 2 == 0) * (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  rcases hm.eq_or_lt with heq | hlt
  · subst m
    rw [filled_constant n K (by omega), one_mul]
    generalize 2 * n = N at h Ψ ha hu x y ⊢
    subst N
    exact filled_cut ha hu x y
  by_cases hz : K = 0
  · subst K
    simpa [yangBound] using overlap_le hu x y
  by_cases hs : K = 1
  · subst K
    rw [Nat.choose_one_right, ← h]
    simpa [yangBound] using one_particle ha hu x y
  refine exterior_tests ha _ _ (by positivity) ?_ ?_ x y
  · unfold yangBound
    split <;> positivity
  intro x y hx hy
  by_cases hp : K = 2
  · subst K
    exact two_particle hlt.le h ha hu x hx y
  rw [pairing_as_sum]
  apply from_alternating ha hu _ _ _ (by positivity)
  by_cases he : K % 2 = 0
  · simpa only [he, beq_self_eq_true] using h1 m n K R hn hlt h (by omega) hle he x y hx hy
  · have ho : K % 2 = 1 := by omega
    rw [ho]
    exact h2 m n K R hn hlt h (by omega) hle ho x y hx hy

/-- The two complementary cuts have the same Schmidt coefficients.
At the level of bilinear tests this only requires swapping two finite sums. -/
lemma all_cuts (h1 : H1) (h2 : H2) (m n K R : ℕ)
    (hn : 1 ≤ n) (hm : n ≤ m) (h : K + R = 2 * n)
    {Ψ : (Fin (K + R) → Fin (2 * m)) → ℂ} (ha : Antisymmetric Ψ)
    (hu : ∑ f, ‖Ψ f‖ ^ 2 = 1) (x : (Fin K → Fin (2 * m)) → ℂ)
    (y : (Fin R → Fin (2 * m)) → ℂ) :
    ((2 * n).choose K : ℝ) * ‖∑ L, ∑ I, x I * Ψ (Fin.append I L) * y L‖ ^ 2 ≤
      yangBound m n (K / 2) (K % 2 == 0) * (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  rcases le_total K R with hle | hle
  · exact small_cut h1 h2 m n K R hn hm h hle ha hu x y
  have hs := small_cut h1 h2 m n R K hn hm (by omega) hle
    (antisymmetric_relabel finAddFlip ha) (unit_relabel finAddFlip hu) y x
  simp only [exchange_blocks] at hs
  rw [yang_complement _ _ _ _ hm h, Nat.choose_symm_of_eq_add h.symm, mul_right_comm
    (yangBound m n (R / 2) (R % 2 == 0))]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) hs
  congr 3
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun L _ => ?_
  ring

theorem main : H1 → H2 → type_of% @OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix.main := by
  intro h1 h2 m n K R hn hm _ h Ψ ha hu
  let A : Matrix (Fin K → Fin (2 * m)) (Fin R → Fin (2 * m)) ℂ :=
    Matrix.of fun I L => Ψ (Fin.append I L)
  have hA : rdm Ψ = A * Aᴴ := by rfl
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [hA]
  refine bilinear_to_spectral A _ _ ?_ ?_ (all_cuts h1 h2 m n K R hn hm h ha hu)
  · exact_mod_cast Nat.choose_pos (show K ≤ 2 * n by omega)
  · unfold yangBound
    split <;> positivity

end OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1
