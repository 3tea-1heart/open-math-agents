import OMAStatements.S_arxiv_1802_04685_c2

namespace OMA.P_arxiv_1802_04685_c2
open MvPolynomial OMA.S_arxiv_1802_04685_c2

lemma pderiv_comm' {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (pderiv 1 f) = pderiv 1 (pderiv 0 f) := by
  have h : ⁅(pderiv 0 : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R)),
      (pderiv 1 : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [Derivation.commutator_apply, pderiv_X]
  have := congrArg (fun d => d f) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

lemma totalDegree_pderiv_lt {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) (i : Fin 2)
    (h : pderiv i f ≠ 0) : (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, hd⟩ := (pderiv i f).support.exists_mem_eq_sup
    (support_nonempty.2 h) (fun s => s.sum fun _ e => e)
  have h1 : (pderiv i f).totalDegree = m.sum fun _ e => e := hd
  rw [h1]
  rw [mem_support_iff, coeff_pderiv] at hm
  have h2 : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff]
    intro h0
    exact hm (by rw [h0]; simp)
  have h3 := le_totalDegree h2
  rw [Finsupp.sum_add_index' (by simp) (by simp)] at h3
  simp at h3
  omega

lemma const_of_pderiv {K : Type*} [Field K] [CharZero K] (f : MvPolynomial (Fin 2) K)
    (h : ∀ i, pderiv i f = 0) : ∃ c, f = C c := by
  refine ⟨coeff 0 f, ?_⟩
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (Finsupp.ext fun i => (hc i).symm)
    have h1 := congrArg (coeff (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, coeff_zero] at h1
    have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      apply tsub_add_cancel_of_le
      simp only [Finsupp.single_le_iff]
      omega
    rw [h2] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact h3
    · exact absurd h3 (Nat.cast_add_one_ne_zero _)

lemma antideriv {K : Type*} [Field K] [CharZero K] (p : Polynomial K) :
    ∃ P : Polynomial K, Polynomial.derivative P = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨Q, rfl⟩ := hq
    exact ⟨P + Q, by simp⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    have : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp
    field_simp

lemma field_case {K : Type*} [Field K] [CharZero K] (A B : MvPolynomial (Fin 2) K)
    (hu : IsUnit (jac A B)) : ∀ (n : ℕ) (w : MvPolynomial (Fin 2) K), w.totalDegree < n →
    jac A w = 0 → ∃ p : Polynomial K, w = Polynomial.aeval A p := by
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  intro n
  induction n with
  | zero => intro w h; omega
  | succ n ih =>
    intro w hw hJ
    unfold jac at hu hJ
    obtain ⟨v, hv⟩ : ∃ v, v = u * (pderiv 0 w * pderiv 1 B - pderiv 1 w * pderiv 0 B) := ⟨_, rfl⟩
    have e0 : pderiv 0 A * v = pderiv 0 w := by
      rw [hv]
      linear_combination (pderiv 0 w) * hu - u * pderiv 0 B * hJ
    have e1 : pderiv 1 A * v = pderiv 1 w := by
      rw [hv]
      linear_combination (pderiv 1 w) * hu - u * pderiv 1 B * hJ
    have key : ∀ q : Polynomial K, v = Polynomial.aeval A q →
        ∃ p : Polynomial K, w = Polynomial.aeval A p := by
      intro q hq
      obtain ⟨P, hP⟩ := antideriv q
      obtain ⟨c, hc⟩ := const_of_pderiv (w - Polynomial.aeval A P) (by
        intro i
        rw [map_sub, Derivation.map_aeval, hP, ← hq, smul_eq_mul]
        fin_cases i
        · simp only [Fin.zero_eta]
          rw [← e0]; ring
        · simp only [Fin.mk_one]
          rw [← e1]; ring)
      refine ⟨P + Polynomial.C c, ?_⟩
      rw [map_add, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hc]
      ring
    by_cases hv0 : v = 0
    · exact key 0 (by simp [hv0])
    · have hdeg : v.totalDegree < w.totalDegree := by
        have aux : ∀ i, pderiv i A ≠ 0 → pderiv i A * v = pderiv i w →
            v.totalDegree < w.totalDegree := by
          intro i hi he
          have h1 := totalDegree_mul_of_isDomain hi hv0
          have h2 := totalDegree_pderiv_lt w i (he ▸ mul_ne_zero hi hv0)
          rw [← he, h1] at h2
          omega
        by_cases h0 : pderiv 0 A = 0
        · by_cases h1 : pderiv 1 A = 0
          · rw [h0, h1] at hu
            simp at hu
          · exact aux 1 h1 e1
        · exact aux 0 h0 e0
      have hJv : pderiv 0 A * pderiv 1 v - pderiv 1 A * pderiv 0 v = 0 := by
        have h := pderiv_comm' w
        rw [← e0, ← e1, pderiv_mul (f := pderiv 1 A), pderiv_mul (f := pderiv 0 A),
          pderiv_comm' A] at h
        linear_combination -h
      obtain ⟨q, hq⟩ := ih v (by omega) hJv
      exact key q hq

/-- restriction to the line `(r t, s t)` -/
noncomputable def line {R : Type*} [CommRing R] (r s : R) :
    MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.C r * Polynomial.X, Polynomial.C s * Polynomial.X]

lemma line_coeff_zero {R : Type*} [CommRing R] (r s : R) (f : MvPolynomial (Fin 2) R) :
    (line r s f).coeff 0 = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.mul_coeff_zero, hp]
    fin_cases i <;> simp [line]

lemma line_deriv {R : Type*} [CommRing R] (r s : R) (f : MvPolynomial (Fin 2) R) :
    Polynomial.derivative (line r s f) =
      line r s (pderiv 0 f) * Polynomial.C r + line r s (pderiv 1 f) * Polynomial.C s := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, pderiv_mul]
    fin_cases i <;> simp [line, pderiv_X] <;> ring

lemma integral_coeffs {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    (p : Polynomial K) (β g : Polynomial D) (hβ : β.coeff 0 = 1)
    (h : g.map (algebraMap D K) =
      Polynomial.aeval (Polynomial.X * β.map (algebraMap D K)) p) :
    ∃ q : Polynomial D, q.map (algebraMap D K) = p := by
  have key : ∀ k, p.coeff k ∈ (algebraMap D K).range := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have h1 := congrArg (fun f => Polynomial.coeff f k) h
      simp only [Polynomial.coeff_map] at h1
      rw [Polynomial.aeval_eq_sum_range' (n := max (p.natDegree + 1) (k + 1)) (by omega),
        Polynomial.finsetSum_coeff] at h1
      have h2 : ∀ i, (p.coeff i • (Polynomial.X * β.map (algebraMap D K)) ^ i).coeff k =
          if i ≤ k then p.coeff i * algebraMap D K ((β ^ i).coeff (k - i)) else 0 := by
        intro i
        rw [Polynomial.coeff_smul, mul_pow, Polynomial.coeff_X_pow_mul', ← Polynomial.map_pow]
        split_ifs
        · rw [Polynomial.coeff_map, smul_eq_mul]
        · simp
      simp only [h2] at h1
      rw [← Finset.add_sum_erase _ _ (show k ∈ Finset.range (max (p.natDegree + 1) (k + 1)) by
        simp)] at h1
      have h3 : (β ^ k).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero, hβ, one_pow]
      simp only [le_refl, if_true, Nat.sub_self, h3, map_one, mul_one] at h1
      replace h1 := eq_sub_of_add_eq h1.symm
      rw [h1]
      refine Subring.sub_mem _ ⟨_, rfl⟩ (Subring.sum_mem _ ?_)
      intro i hi
      split_ifs with hik
      · exact Subring.mul_mem _ (ih i (lt_of_le_of_ne hik (Finset.ne_of_mem_erase hi))) ⟨_, rfl⟩
      · exact Subring.zero_mem _
  have : p ∈ Polynomial.lifts (algebraMap D K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => key n
  exact (Polynomial.mem_lifts p).1 this

lemma line_map {D K : Type*} [CommRing D] [CommRing K] (φ : D →+* K) (r s : D)
    (f : MvPolynomial (Fin 2) D) :
    line (φ r) (φ s) (MvPolynomial.map φ f) = (line r s f).map φ := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp]
    fin_cases i <;> simp [line]

lemma jac_map {D K : Type*} [CommRing D] [CommRing K] (φ : D →+* K)
    (f g : MvPolynomial (Fin 2) D) :
    jac (MvPolynomial.map φ f) (MvPolynomial.map φ g) = MvPolynomial.map φ (jac f g) := by
  simp [jac, pderiv_map]

lemma exists_line {D : Type*} [CommRing D] (A B : MvPolynomial (Fin 2) D)
    (hu : IsUnit (jac A B)) : ∃ r s : D, ∃ β : Polynomial D, β.coeff 0 = 1 ∧
      line r s A = Polynomial.X * β + Polynomial.C (constantCoeff A) := by
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have h := congrArg constantCoeff hu
  simp only [jac, map_mul, map_sub, map_one] at h
  refine ⟨constantCoeff (pderiv 1 B) * constantCoeff u,
    - constantCoeff (pderiv 0 B) * constantCoeff u, (line (constantCoeff (pderiv 1 B) * constantCoeff u)
      (- constantCoeff (pderiv 0 B) * constantCoeff u) A).divX, ?_, ?_⟩
  · have h1 := congrArg (fun f => Polynomial.coeff f 0) (line_deriv
      (constantCoeff (pderiv 1 B) * constantCoeff u)
      (- constantCoeff (pderiv 0 B) * constantCoeff u) A)
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      line_coeff_zero] at h1
    rw [Polynomial.coeff_divX]
    simp only [Nat.cast_zero, zero_add, mul_one] at h1 ⊢
    rw [h1]
    linear_combination h
  · rw [← line_coeff_zero (constantCoeff (pderiv 1 B) * constantCoeff u)
      (- constantCoeff (pderiv 0 B) * constantCoeff u) A]
    exact (Polynomial.X_mul_divX_add _).symm

end OMA.P_arxiv_1802_04685_c2

open MvPolynomial OMA.S_arxiv_1802_04685_c2 OMA.P_arxiv_1802_04685_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04685_c2.main := by
  intro D _ _ _ A B w hu hJ
  let K := FractionRing D
  let φ : D →+* K := algebraMap D K
  have hφ : Function.Injective φ := IsFractionRing.injective D K
  have : CharZero K := charZero_of_injective_algebraMap hφ
  obtain ⟨p, hp⟩ := field_case (MvPolynomial.map φ A) (MvPolynomial.map φ B)
    (by rw [jac_map]; exact hu.map _) _ (MvPolynomial.map φ w) (Nat.lt_succ_self _)
    (by rw [jac_map, hJ, map_zero])
  obtain ⟨r, s, β, hβ, hl⟩ := exists_line A B hu
  set a := constantCoeff A
  obtain ⟨q, hq⟩ := integral_coeffs (D := D) (K := K)
    (p.comp (Polynomial.X + Polynomial.C (φ a))) β (line r s w) hβ (by
      change (line r s w).map φ = _
      rw [← line_map, hp, ← Polynomial.aeval_algHom_apply, line_map, hl, Polynomial.aeval_comp]
      congr 1
      simp [φ])
  have hq' : p = (q.comp (Polynomial.X - Polynomial.C a)).map φ := by
    rw [Polynomial.map_comp]
    change _ = (q.map (algebraMap D K)).comp _
    rw [hq, Polynomial.comp_assoc]
    simp
  have hw : w = Polynomial.aeval A (q.comp (Polynomial.X - Polynomial.C a)) := by
    apply MvPolynomial.map_injective φ hφ
    rw [hp, hq', Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
      Polynomial.hom_eval₂]
    congr 1
    ext x
    simp [MvPolynomial.algebraMap_eq]
  rw [hw]
  exact Polynomial.aeval_mem_adjoin_singleton D A
