import OMAStatements.S_mo_475326

namespace OMA.P475326

open OMA.S_mo_475326 MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

abbrev Der (K : Type) [Field K] (n : ℕ) : Type :=
  Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)

variable {F : Fin n → MvPolynomial (Fin n) K} {D D' : Fin n → Der K n}

/-- A derivation is determined by the partial derivatives and its values on the variables. -/
theorem der_apply (E : Der K n) (p : MvPolynomial (Fin n) K) : E p = ∑ k, pderiv k p * E (X k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp => simp [hp, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem mul_of_dual (h : IsDual F D) : jacobian F * Matrix.of (fun k i => D i (X k)) = 1 := by
  refine Matrix.ext fun j i => (der_apply (D i) (F j)).symm.trans ((h i j).trans ?_)
  simp [Matrix.one_apply, eq_comm]

theorem unit_of_dual (h : IsDual F D) : IsUnit (jacobian F).det :=
  Matrix.isUnit_det_of_right_inverse (mul_of_dual h)

theorem exists_dual (h : IsUnit (jacobian F).det) : ∃ D : Fin n → Der K n, IsDual F D := by
  refine ⟨fun i => mkDerivation K fun k => (jacobian F)⁻¹ k i, fun i j => ?_⟩
  rw [der_apply]
  simp only [mkDerivation_X]
  refine (congrFun₂ (Matrix.mul_nonsing_inv _ h) j i).trans ?_
  simp [Matrix.one_apply, eq_comm]

/-- A derivation that kills all the `F j` is zero when the Jacobian matrix is invertible. -/
theorem der_zero (h : IsUnit (jacobian F).det) (E : Der K n) (hE : ∀ j, E (F j) = 0) : E = 0 :=
  derivation_ext fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero h.ne_zero (v := fun k => E (X k))
    (funext fun j => (der_apply E (F j)).symm.trans (hE j))) i

theorem dual_unique (h : IsDual F D) (h' : IsDual F D') : D' = D :=
  funext fun i => sub_eq_zero.1 <| der_zero (unit_of_dual h) _ fun j => by
    rw [Derivation.sub_apply, h i j, h' i j, sub_self]

theorem dual_comm (h : IsDual F D) (i j : Fin n) (p : MvPolynomial (Fin n) K) : D i (D j p) = D j (D i p) :=
  sub_eq_zero.1 <| DFunLike.congr_fun (der_zero (unit_of_dual h) ⁅D i, D j⁆ fun k => by
    rw [Derivation.commutator_apply, h i k, h j k]
    split_ifs <;> simp) p

/-- An element killed by all the dual derivations is a constant. -/
theorem const_of_dual [CharZero K] (h : IsDual F D) (p : MvPolynomial (Fin n) K) (hp : ∀ i, D i p = 0) :
    ∃ c, p = C c := by
  have hd : ∀ i, pderiv i p = 0 := congrFun <| Matrix.eq_zero_of_vecMul_eq_zero
    (Matrix.det_ne_zero_of_left_inverse (mul_of_dual h)) (v := fun k => pderiv k p)
    (funext fun i => (der_apply (D i) p).symm.trans (hp i))
  refine ⟨coeff 0 p, ?_⟩
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hm)
    have h1 := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
    rw [hd, coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (Nat.cast_add_one_ne_zero _)

/-- The `m`-th iterate on the `m`-th power of a slice times a constant. -/
theorem iter_pow (D : Der K n) (f : MvPolynomial (Fin n) K) (hf : D f = 1) (m : ℕ) :
    ∀ c, D c = 0 → (⇑D)^[m] (f ^ m * c) = m.factorial • c := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro c hc
    have e : D (f ^ (m + 1) * c) = f ^ m * ((m + 1) • c) := by
      simp [hc, hf, Derivation.leibniz_pow]
      ring
    rw [Function.iterate_succ_apply, e, ih _ (by simp [hc]), smul_smul, Nat.factorial_succ, mul_comm]

/-- Polynomials killed by the derivations outside `s` are polynomials in the `F i`. -/
theorem mem_range [CharZero K] (h : IsDual F D) (hn : ∀ i, LocallyNilpotent (D i)) (s : Finset (Fin n)) :
    ∀ p, (∀ i, i ∉ s → D i p = 0) → p ∈ (aeval (R := K) F).range := by
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    obtain ⟨c, rfl⟩ := const_of_dual h p fun i => hp i (Finset.notMem_empty i)
    exact Subalgebra.algebraMap_mem _ c
  | insert a s ha ih =>
    intro p hp
    obtain ⟨m, hm⟩ := hn a p
    induction m generalizing p with
    | zero => exact (show p = 0 from hm) ▸ zero_mem _
    | succ m ihm =>
      have hac : D a ((⇑(D a))^[m] p) = 0 := (Function.iterate_succ_apply' ..).symm.trans hm
      have hic : ∀ i, i ∉ insert a s → D i ((⇑(D a))^[m] p) = 0 := fun i hi =>
        (Function.Commute.iterate_right (dual_comm h i a) m p).trans (by rw [hp i hi, iterate_map_zero])
      generalize hc : (⇑(D a))^[m] p = c at hac hic
      have hcB := ih c fun i hi => if hia : i = a then hia ▸ hac else hic i (by simp [hia, hi])
      have hq : m.factorial • p - F a ^ m * c ∈ (aeval (R := K) F).range := ihm _ (fun i hi => by
        have hia : i ≠ a := fun hh => hi (by simp [hh])
        simp [hp i hi, hic i hi, h i a, hia, Derivation.leibniz_pow])
        (by rw [iterate_map_sub, iterate_map_nsmul, iter_pow _ _ (by simp [h a a]) m c hac, hc, sub_self])
      have := add_mem hq (mul_mem (pow_mem (⟨X a, aeval_X _ _⟩ : F a ∈ (aeval (R := K) F).range) m) hcB)
      rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul K] at this
      have hfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      simpa [hfac] using Subalgebra.smul_mem _ this (m.factorial : K)⁻¹

theorem auto_of_nil [CharZero K] (h : IsDual F D) (hn : ∀ i, LocallyNilpotent (D i)) : IsAutomorphism F := by
  have hs : Function.Surjective (aeval (R := K) F) := fun p => mem_range h hn Finset.univ p (by simp)
  refine ⟨(RingHom.injective_iff_ker_eq_bot (aeval (R := K) F).toRingHom).2 <| by_contra fun hk =>
    not_strictMono_of_wellFoundedGT _ <| (Ideal.orderEmbeddingOfSurjective _ hs).strictMono.strictMono_iterate_of_lt_map
      (bot_lt_iff_ne_bot.2 hk), hs⟩

/-- The partial derivatives are locally nilpotent. -/
theorem pderiv_nil (i : Fin n) : LocallyNilpotent (pderiv i : Der K n) := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    induction hk : s i generalizing s a with
    | zero => exact ⟨1, by simp [pderiv_monomial, hk]⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih (s - Finsupp.single i 1) (a * s i) (by simp [hk])
      exact ⟨m + 1, by rwa [Function.iterate_succ_apply, pderiv_monomial]⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨k, hk⟩ := hq
    refine ⟨m + k, ?_⟩
    rw [iterate_map_add, Function.iterate_add_apply _ m k q, hk, add_comm m, Function.iterate_add_apply, hm,
      iterate_map_zero, iterate_map_zero, add_zero]

/-- The chain rule. -/
theorem chain (h : IsDual F D) (i : Fin n) (p : MvPolynomial (Fin n) K) : D i (aeval F p) = aeval F (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [-aeval_eq_bind₁, hp, hq]
  | mul_X p j hp => simp [-aeval_eq_bind₁, hp, h i j, pderiv_X, Pi.single_apply, apply_ite, eq_comm]

theorem nil_of_auto (h : IsDual F D) (ha : IsAutomorphism F) (i : Fin n) : LocallyNilpotent (D i) := fun p => by
  obtain ⟨q, rfl⟩ := ha.2 p
  obtain ⟨m, hm⟩ := pderiv_nil i q
  have hs : Function.Semiconj (aeval F) (pderiv i) (D i) := fun q => (chain h i q).symm
  exact ⟨m, (hs.iterate_right m q).symm.trans (by rw [hm, map_zero])⟩

end OMA.P475326

open OMA.P475326 in
theorem OMA.solution : type_of% @OMA.S_mo_475326.main := by
  intro K _ _ n
  refine ⟨fun F => ⟨⟨exists_dual, fun ⟨D, hD⟩ => unit_of_dual hD⟩, fun D hD => ⟨fun D' hD' => dual_unique hD hD',
    dual_comm hD, nil_of_auto hD, auto_of_nil hD⟩⟩,
    fun hJ F D hD => nil_of_auto hD (hJ F (unit_of_dual hD)), fun hL F hF => ?_⟩
  obtain ⟨D, hD⟩ := exists_dual hF
  exact auto_of_nil hD (hL F D hD)
