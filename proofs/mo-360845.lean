import OMAStatements.S_mo_360845
import Mathlib

-- Problem: mo-360845
-- Upstream: https://mathoverflow.net/questions/360845
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_360845
open MvPolynomial OMA.S_mo_360845 KaehlerDifferential
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem chain {A M : Type} [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module R M] [Module A M] {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] A)
    (d : Derivation R A M) (p : MvPolynomial (Fin n) R) :
    d (φ p) = ∑ i, φ (pderiv i p) • d (φ (X i)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp [hp, Pi.single_apply, apply_ite φ, ite_smul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]

theorem wedge_single {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] S)
    (v : Fin n → MvPolynomial (Fin n) R) :
    polyCoendWedge R S n (Finsupp.single φ v) = ∑ i, φ (v i) • D R S (φ (X i)) :=
  Finsupp.lsum_single ..

variable {M : Type} [AddCommGroup M] [Module R M] (κ : ∀ n : ℕ, PolyProfunctor R S n n →ₗ[R] M)

noncomputable def pairVal (s a : S) : M :=
  κ 2 (Finsupp.single (aeval ![s,a]) fun j => X 0 * pderiv j (X 1))

variable (hκ : ∀ {n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R),
    (κ n).comp (polyMapLeft f) = (κ m).comp (polyMapRight f))
include hκ

theorem pair_eval {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] S) (c p : MvPolynomial (Fin n) R) :
    pairVal κ (φ c) (φ p) = κ n (Finsupp.single φ fun j => c * pderiv j p) := by
  have he : φ.comp (aeval ![c,p]) = aeval ![φ c, φ p] := by
    ext i : 1
    fin_cases i <;> simp
  have h := LinearMap.congr_fun (hκ (aeval ![c,p])) (Finsupp.single φ fun j => X 0 * pderiv j (X 1))
  simp [polyMapLeft, polyMapRight, he, -pderiv_X, -aeval_eq_bind₁] at h
  refine h.trans ?_
  congr 2
  funext j
  simp [polyJacobian, Fin.sum_univ_two, -pderiv_X]

theorem pair_rel {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] S) (c p d q e r : MvPolynomial (Fin n) R)
    (h : ∀ j, c * pderiv j p = d * pderiv j q + e * pderiv j r) :
    pairVal κ (φ c) (φ p) = pairVal κ (φ d) (φ q) + pairVal κ (φ e) (φ r) := by
  simp only [pair_eval κ hκ, h, ← map_add, ← Finsupp.single_add]
  rfl

end OMA.Aux_mo_360845

open OMA.S_mo_360845 OMA.Aux_mo_360845 MvPolynomial KaehlerDifferential in
theorem OMA.solution : type_of% @OMA.S_mo_360845.main := by
  intro R S _ _ _
  refine ⟨?_, ⟨fun n k => ?_, fun f g => ?_, fun k n => ?_, fun f g => ?_, fun f g => ?_, fun f => ?_,
    fun M _ _ κ hκ => ?_⟩, ?_⟩
  · refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (quotKerTotalEquiv R S),
      fun a => (Finsupp.linearCombination_single ..).trans (one_smul ..)⟩
    unfold coeqRel kerTotal
    simp only [Submodule.span_union]
    congr 2 <;> rw [← Submodule.span_neg, Set.neg_range] <;> congr <;> funext p <;>
      simp [Finsupp.smul_single] <;> abel
  · exact Finsupp.lmapDomain_id _ _
  · exact Finsupp.lhom_ext fun φ v => by simp [polyMapLeft]; rfl
  · unfold polyMapRight
    rw [← Finsupp.mapRange.linearMap_id]
    congr 1
    exact LinearMap.ext fun v => funext fun j => by simp [polyJacobian, Pi.single_apply]
  · unfold polyMapRight
    rw [← Finsupp.mapRange.linearMap_comp]
    congr 1
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [polyJacobian, chain g (pderiv j) (f (X _)), Finset.mul_sum, Finset.sum_mul, mul_assoc,
      -pderiv_X]
    exact Finset.sum_comm
  · exact LinearMap.ext fun v => Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)
  · refine Finsupp.lhom_ext fun φ v => ?_
    simp [polyMapLeft, polyMapRight, wedge_single, polyJacobian, chain φ (D R S) (f (X _)),
      Finset.smul_sum, Finset.sum_smul, smul_smul, -pderiv_X]
    exact Finset.sum_comm
  · let F : (S →₀ S) →ₗ[R] M := Finsupp.lsum R fun a =>
      ⟨⟨fun s => pairVal κ s a, fun s t => by
        simpa using pair_rel κ hκ (aeval ![s,t,a]) (X 0 + X 1) (X 2) (X 0) (X 2) (X 1) (X 2)
          fun _ => add_mul ..⟩, fun r s => by
        have h := pair_eval κ hκ (aeval ![s,a]) (r • X 0) (X 1)
        simp [-pderiv_X] at h
        refine h.trans ?_
        simp only [pairVal, RingHom.id_apply, ← map_smul, Finsupp.smul_single]
        congr 2⟩
    have hF1 (a s) : F (Finsupp.single a s) = pairVal κ s a := Finsupp.lsum_single ..
    have hF : ∀ x ∈ kerTotal R S, ∀ s : S, F (s • x) = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        intro s
        rcases hy with (⟨⟨a,b⟩,rfl⟩ | ⟨⟨a,b⟩,rfl⟩) | ⟨r,rfl⟩
        · have h := pair_rel κ hκ (aeval ![s,a,b]) (X 0) (X 1 + X 2) (X 0) (X 1) (X 0) (X 2)
            (by simp [mul_add])
          simp at h
          simp [smul_sub, smul_add, hF1, h]
        · have h := pair_rel κ hκ (aeval ![s,a,b]) (X 0) (X 1 * X 2) (X 0 * X 1) (X 2) (X 0 * X 2) (X 1)
            fun _ => by rw [pderiv_mul]; ring
          simp at h
          simp [smul_sub, smul_add, hF1, h, -Finsupp.single_mul]
        · have h := pair_eval κ hκ (aeval ![s]) (X 0) (C r)
          simp [← Pi.zero_def] at h
          simp [hF1, h]
      | zero => simp
      | add _ _ _ _ h h' => simp [h, h']
      | smul a y _ h => simp [smul_smul, h]
    let v := ((kerTotal R S).restrictScalars R).liftQ F fun x hx => by simpa using hF x hx 1
    let u := v ∘ₗ ((quotKerTotalEquiv R S).symm.restrictScalars R).toLinearMap
    have hu : ∀ s a, u (s • D R S a) = pairVal κ s a := fun s a => by
      have h : (quotKerTotalEquiv R S).symm (s • D R S a) = Submodule.Quotient.mk (Finsupp.single a s) :=
        (LinearEquiv.symm_apply_eq _).2 (by simp [quotKerTotalEquiv])
      exact (congrArg v h).trans (hF1 a s)
    refine ⟨u, fun n => ?_, fun u' hu' => ?_⟩
    · refine Finsupp.lhom_ext fun φ v => ?_
      simp only [LinearMap.comp_apply, wedge_single, map_sum, hu, pair_eval κ hκ]
      rw [← map_sum, ← Finsupp.single_finsetSum]
      congr 2
      funext j
      simp [Pi.single_apply]
    · refine LinearMap.ext fun ω => ?_
      obtain ⟨x, rfl⟩ := linearCombination_surjective R S ω
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp [hf, hg]
      | single a s =>
        have h := LinearMap.congr_fun (hu' 2)
          (Finsupp.single (aeval ![s,a]) fun j => X 0 * pderiv j (X 1))
        rw [Finsupp.linearCombination_single, hu]
        simpa [wedge_single, Fin.sum_univ_two, pairVal] using h
  · refine ⟨LinearEquiv.symm ⟨⟨⟨fun η => η.app _ (D R S), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun ω => ⟨fun _ _ _ _ _ d => d.liftKaehlerDifferential ω, fun f d => LinearMap.congr_fun
        (show (f.compDer d).liftKaehlerDifferential = f.comp d.liftKaehlerDifferential by ext; simp) ω⟩,
      fun η => ?_, fun ω => LinearMap.congr_fun (Derivation.liftKaehlerDifferential_D R S) ω⟩,
      fun _ _ _ _ _ _ _ => rfl⟩
    obtain ⟨a, h⟩ := η
    dsimp only
    congr 1
    funext M _ _ _ _ d
    rw [← h, d.liftKaehlerDifferential_comp]
