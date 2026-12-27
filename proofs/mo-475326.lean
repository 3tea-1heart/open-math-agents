import OMAStatements.S_mo_475326
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_475326

variable {K : Type} [Field K] {n : ℕ}

abbrev P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

theorem const_of_pderiv [CharZero K] (p : P K n) (h : ∀ k, pderiv k p = 0) : ∃ c, p = C c := by
  refine ⟨coeff 0 p, ?_⟩
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [hs]
  · have : ∃ k, s k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hs (Finsupp.ext fun k => (hc k).symm)
    obtain ⟨k, hk⟩ := this
    have key : ∀ q : P K n, coeff (s - Finsupp.single k 1) (pderiv k q) = coeff s q * s k := by
      intro q
      induction q using MvPolynomial.induction_on' with
      | monomial t a =>
        rw [pderiv_monomial, coeff_monomial, coeff_monomial]
        by_cases hts : t = s
        · simp [hts]
        · rw [if_neg hts]
          split_ifs with h1
          · by_cases ht : t k = 0
            · simp [ht]
            · exfalso
              apply hts
              ext j
              have := DFunLike.congr_fun h1 j
              simp only [Finsupp.tsub_apply, Finsupp.single_apply] at this
              split_ifs at this with hj
              · subst hj; omega
              · omega
          · simp
      | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, add_mul]
    have h2 := key p
    rw [h k, coeff_zero] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · exact h3
    · exact absurd (Nat.cast_eq_zero.1 h3) hk

theorem sum_app (s : Finset (Fin n)) (f : Fin n → Derivation K (P K n) (P K n)) (p : P K n) :
    (∑ k ∈ s, f k) p = ∑ k ∈ s, f k p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem deriv_expand (D : Derivation K (P K n) (P K n)) (p : P K n) :
    D p = ∑ k, D (X k) * pderiv k p := by
  have : D = ∑ k, D (X k) • pderiv k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [sum_app]
    simp [pderiv_X, Pi.single_apply]
  conv_lhs => rw [this]
  rw [sum_app]
  simp

theorem dual_iff (F : Fin n → P K n) (D : Fin n → Derivation K (P K n) (P K n)) :
    IsDual F D ↔ (Matrix.of fun i k => D i (X k)) * (jacobian F).transpose = 1 := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [deriv_expand (D i) (F j), Matrix.mul_apply, Matrix.one_apply]
  rfl

theorem dual_det (F : Fin n → P K n) (D) (h : IsDual F D) : IsUnit (jacobian F).det := by
  have h1 := Matrix.isUnit_det_of_left_inverse ((dual_iff F D).1 h)
  rwa [Matrix.det_transpose] at h1

theorem det_dual (F : Fin n → P K n) (h : IsUnit (jacobian F).det) : ∃ D, IsDual F D := by
  refine ⟨fun i => mkDerivation K fun k => (jacobian F).transpose⁻¹ i k, ?_⟩
  rw [dual_iff]
  have : (Matrix.of fun i k => (mkDerivation K fun k => (jacobian F).transpose⁻¹ i k) (X k))
      = (jacobian F).transpose⁻¹ := by
    ext i k : 2
    simp [mkDerivation_X]
  rw [this]
  exact Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose])

theorem dual_unique (F : Fin n → P K n) (D D') (h : IsDual F D) (h' : IsDual F D') : D' = D := by
  have e1 := (dual_iff F D).1 h
  have e2 := (dual_iff F D').1 h'
  have e3 := (Matrix.inv_eq_left_inv e1).symm.trans (Matrix.inv_eq_left_inv e2)
  funext i
  apply MvPolynomial.derivation_ext
  intro k
  exact (congrFun (congrFun e3 i) k).symm

/-- a derivation killing all F is zero -/
theorem kill_zero (F : Fin n → P K n) (D) (h : IsDual F D) (E : Derivation K (P K n) (P K n))
    (hE : ∀ j, E (F j) = 0) : E = 0 := by
  have h1 := dual_unique F D (fun i => D i + E) h (fun i j => by
    rw [Derivation.add_apply, hE j, h i j, add_zero])
  apply MvPolynomial.derivation_ext
  intro k
  have h5 := congrFun h1 k
  rw [add_eq_left.1 h5]

theorem dual_comm (F : Fin n → P K n) (D) (h : IsDual F D) (i j) (p : P K n) :
    D i (D j p) = D j (D i p) := by
  have h1 := kill_zero F D h ⁅D i, D j⁆ (fun k => by
    rw [Derivation.commutator_apply, h, h]
    split_ifs <;> simp)
  have h2 := DFunLike.congr_fun h1 p
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.1 h2

/-- joint kernel is the constants -/
theorem dual_const [CharZero K] (F : Fin n → P K n) (D) (h : IsDual F D) (p : P K n)
    (hp : ∀ i, D i p = 0) : ∃ c, p = C c := by
  apply const_of_pderiv
  have h1 := Matrix.isUnit_det_of_right_inverse ((dual_iff F D).1 h)
  have h3 : Matrix.mulVec (Matrix.of fun i k => D i (X k)) (fun k => pderiv k p) = 0 := by
    funext i
    have := hp i
    rw [deriv_expand] at this
    exact this
  have h4 := congrArg (Matrix.mulVec (Matrix.of fun i k => D i (X k))⁻¹) h3
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h1, Matrix.one_mulVec, Matrix.mulVec_zero] at h4
  exact fun k => congrFun h4 k

theorem iter_pow (D : Derivation K (P K n) (P K n)) (f : P K n) (hf : D f = 1) (m : ℕ) :
    ∀ c, D c = 0 → D^[m] (f ^ m * c) = (m.factorial : K) • c := by
  induction m with
  | zero => intro c _; simp
  | succ m ih =>
    intro c hc
    have : D (f ^ (m+1) * c) = f ^ m * (((m+1 : ℕ) : K) • c) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, hc, hf]
      simp [MvPolynomial.smul_eq_C_mul]
      ring
    rw [Function.iterate_succ_apply, this, ih _ (by rw [D.map_smul, hc, smul_zero]), smul_smul,
      Nat.factorial_succ]
    push_cast
    rw [mul_comm]

theorem iter_comm (D E : Derivation K (P K n) (P K n)) (h : ∀ p, D (E p) = E (D p)) (m : ℕ) (p) :
    D (E^[m] p) = E^[m] (D p) :=
  (Function.Commute.iterate_right (f := D) (g := E) h m) p

theorem pderiv_comm (i j : Fin n) (p : P K n) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  refine dual_comm (X : Fin n → P K n) (fun i => pderiv i) (fun i j => ?_) i j p
  rw [pderiv_X, Pi.single_apply]
  simp [eq_comm]

theorem pderiv_nil (i : Fin n) (p : P K n) : ∃ m : ℕ, (pderiv i)^[m] p = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨s i + 1, ?_⟩
    generalize hm : s i = m
    induction m generalizing s a with
    | zero => simp [pderiv_monomial, hm]
    | succ m ih =>
      rw [Function.iterate_succ_apply, pderiv_monomial]
      exact ih _ _ (by simp [hm])
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    have h1 : (pderiv i)^[a + b] p = 0 := by
      rw [add_comm a b, Function.iterate_add_apply, ha, iterate_map_zero]
    have h2 : (pderiv i)^[a + b] q = 0 := by
      rw [Function.iterate_add_apply, hb, iterate_map_zero]
    rw [iterate_map_add, h1, h2, add_zero]

theorem aeval_dual (F : Fin n → P K n) (D) (h : IsDual F D) (i) (q : P K n) :
    D i (aeval F q) = aeval F (pderiv i q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, aeval_X, h i j, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

theorem aut_nil (F : Fin n → P K n) (D) (h : IsDual F D) (hF : IsAutomorphism F) (i) :
    LocallyNilpotent (D i) := by
  intro p
  obtain ⟨q, rfl⟩ := hF.2 p
  obtain ⟨m, hm⟩ := pderiv_nil i q
  refine ⟨m, ?_⟩
  have : ∀ m : ℕ, ∀ q : P K n, (D i)^[m] (aeval F q) = aeval F ((pderiv i)^[m] q) := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ m ih => intro q; rw [Function.iterate_succ_apply, aeval_dual F D h, ih]; rfl
  exact (this m q).trans (by rw [hm, map_zero])

theorem inj [CharZero K] (F : Fin n → P K n) (D) (h : IsDual F D) :
    Function.Injective (aeval F : P K n →ₐ[K] P K n) := by
  rw [injective_iff_map_eq_zero]
  have key : ∀ S : Finset (Fin n), ∀ q : P K n, aeval F q = 0 → (∀ i ∉ S, pderiv i q = 0) → q = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro q hq h0
      obtain ⟨c, rfl⟩ := const_of_pderiv q (fun k => h0 k (by simp))
      simpa [MvPolynomial.algebraMap_eq] using hq
    | insert a S _ ih =>
      intro q hq h0
      obtain ⟨m, hm⟩ := pderiv_nil a q
      induction m with
      | zero => exact hm
      | succ m ihm =>
        apply ihm
        apply ih
        · clear hm ihm
          induction m with
          | zero => exact hq
          | succ m ih2 => rw [Function.iterate_succ_apply', ← aeval_dual F D h, ih2, map_zero]
        · intro i hi
          by_cases hia : i = a
          · subst hia; rwa [Function.iterate_succ_apply'] at hm
          · rw [iter_comm _ _ (pderiv_comm i a), h0 i (by simp [hia, hi]), iterate_map_zero]
  exact fun q hq => key Finset.univ q hq (by simp)

theorem surj [CharZero K] (F : Fin n → P K n) (D) (h : IsDual F D)
    (hD : ∀ i, LocallyNilpotent (D i)) :
    Function.Surjective (aeval F : P K n →ₐ[K] P K n) := by
  have key : ∀ S : Finset (Fin n), ∀ p : P K n, (∀ i ∉ S, D i p = 0) →
      p ∈ (aeval F : P K n →ₐ[K] P K n).range := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro p h0
      obtain ⟨c, rfl⟩ := dual_const F D h p (fun k => h0 k (by simp))
      exact ⟨C c, by simp [MvPolynomial.algebraMap_eq]⟩
    | insert a S _ ih =>
      intro p h0
      obtain ⟨m, hm⟩ := hD a p
      change (D a)^[m] p = 0 at hm
      induction m generalizing p with
      | zero => rw [show p = 0 from hm]; exact zero_mem _
      | succ m ihm =>
        rw [Function.iterate_succ_apply'] at hm
        have hk : ∀ i ∉ S, D i ((D a)^[m] p) = 0 := by
          intro i hi
          by_cases hia : i = a
          · subst hia; exact hm
          · rw [iter_comm _ _ (dual_comm F D h i a), h0 i (by simp [hia, hi]), iterate_map_zero]
        have hc := ih _ hk
        set c := (D a)^[m] p with hcdef
        have hFa : F a ∈ (aeval F : P K n →ₐ[K] P K n).range := ⟨X a, by simp⟩
        have hr : F a ^ m * ((m.factorial : K)⁻¹ • c) ∈ (aeval F : P K n →ₐ[K] P K n).range :=
          mul_mem (pow_mem hFa m) (Subalgebra.smul_mem _ hc _)
        have hs := ihm (p - F a ^ m * ((m.factorial : K)⁻¹ • c)) (by
          intro i hi
          have hia : i ≠ a := fun e => hi (by simp [e])
          have hiS : i ∉ S := fun e => hi (by simp [e])
          rw [map_sub, h0 i hi, Derivation.leibniz, Derivation.leibniz_pow, h i a, if_neg hia,
            Derivation.map_smul, hk i hiS]
          simp) (by
          rw [iterate_map_sub, iter_pow (D a) (F a) (by rw [h a a, if_pos rfl]) m _
            (by rw [Derivation.map_smul, hm, smul_zero]), smul_smul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero), one_smul, ← hcdef, sub_self])
        have := add_mem hs hr
        rwa [sub_add_cancel] at this
  exact fun p => key Finset.univ p (by simp)

theorem aut_iff [CharZero K] (F : Fin n → P K n) (D) (h : IsDual F D) :
    IsAutomorphism F ↔ ∀ i, LocallyNilpotent (D i) :=
  ⟨aut_nil F D h, fun hD => ⟨inj F D h, surj F D h hD⟩⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_475326 in
theorem OMA.solution : type_of% @OMA.S_mo_475326.main := by
  intro K _ _ n
  refine ⟨fun F => ⟨⟨det_dual F, fun ⟨D, h⟩ => dual_det F D h⟩, fun D h =>
    ⟨fun D' h' => dual_unique F D D' h h', dual_comm F D h, aut_iff F D h⟩⟩, ?_, ?_⟩
  · intro hJ F D h
    exact (aut_iff F D h).1 (hJ F (dual_det F D h))
  · intro hL F hF
    obtain ⟨D, h⟩ := det_dual F hF
    exact (aut_iff F D h).2 (hL F D h)
