import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @charlesbreeze
-- Credit: @Hennyrick for the statement and @matthewalbert-tech for R2.
-- Source: https://en.wikipedia.org/wiki/Hodge_conjecture
-- Credit: @William7743 for the Segre model, power_of_only_zero and the chart infrastructure.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326797
-- Credit: @jimmyvosika for linear section formulas and @tharunekam for homogeneous scaling via @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/187266
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862
-- Credit: Gemini Neon for the dual rank, coordinate selection, separation and moment arguments.
-- Credit: GPT-6 for the elimination strategy, integration, repairs and independent verification.
-- Credit: @drdedge for the adaptive tests reduction and the exact H3 statement.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414402

open OMA.S_wp_hodge_conjecture MvPolynomial Module Set
open scoped BigOperators

open OMA.R_wp_hodge_conjecture_R2_H3_R3
namespace OMA.Elim
variable {N : ℕ}
private noncomputable def lin (a w : Fin (N + 1) → ℂ) : ℂ := ∑ r, a r * w r
variable (S : Set (Fin (N + 1) → ℂ))

-- Insert one coordinate at a time while keeping the number of forms fixed.
private lemma selectForms (j : ℕ)
 (hrel : ∀ (A : Fin (j+2) → Fin (N+1) → ℂ) (r : Fin (N+1)), ∃ v : Fin (j+2) → ℂ, ∀ w ∈ S, (∀ i, lin (A i) w = v i * w r) → w r = 0) :
 ∃ (A : Fin (j+2) → Fin (N+1) → ℂ), ∀ w ∈ S, (∀ i, lin (A i) w = 0) → w = 0 := by
  have hfin : ∀ T : Finset (Fin (N + 1)),
      ∃ A : Fin (j + 2) → Fin (N + 1) → ℂ,
        ∀ w ∈ S, (∀ i, lin (A i) w = 0) → ∀ r ∈ T, w r = 0 := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · refine ⟨fun _ _ => 0, ?_⟩
      intro w _ _ r hr
      simp at hr
    · intro r T _ ih
      rcases ih with ⟨A, hA⟩
      rcases hrel A r with ⟨v, hv⟩
      let A' : Fin (j + 2) → Fin (N + 1) → ℂ :=
        fun i s => A i s - if s = r then v i else 0
      refine ⟨A', ?_⟩
      intro w hw h0 s hs
      have hlin : ∀ i, lin (A' i) w = lin (A i) w - v i * w r := by
        intro i
        simp [lin, A', sub_mul, Finset.sum_sub_distrib, ite_mul]
      have hrelw : ∀ i, lin (A i) w = v i * w r := by
        intro i
        have hi := h0 i
        rw [hlin i] at hi
        exact sub_eq_zero.mp hi
      have hwr : w r = 0 := hv w hw hrelw
      have hA0 : ∀ i, lin (A i) w = 0 := by
        intro i
        rw [hrelw i, hwr, mul_zero]
      rcases Finset.mem_insert.mp hs with rfl | hsT
      · exact hwr
      · exact hA w hw hA0 s hsT
  rcases hfin Finset.univ with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro w hw h0
  funext r
  exact hA w hw h0 r (Finset.mem_univ r)

private noncomputable def linearForm {N j : ℕ} (A : Fin (j + 2) → Fin (N + 1) → ℂ)
    (a : Fin (j + 2)) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ r : Fin (N + 1), C (A a r) * X r

private lemma eval_linearForm {N j : ℕ} (A : Fin (j + 2) → Fin (N + 1) → ℂ)
    (a : Fin (j + 2)) (w : Fin (N + 1) → ℂ) :
    eval w (linearForm A a) = ∑ r : Fin (N + 1), A a r * w r := by
  simp [linearForm, map_sum, eval_C, eval_X]

private lemma isHomogeneous_linearForm {N j : ℕ} (A : Fin (j + 2) → Fin (N + 1) → ℂ)
    (a : Fin (j + 2)) :
    (linearForm A a).IsHomogeneous 1 := by
  exact isHomogeneous_linForm _

private lemma homogeneousComponent_mul_eq_sum
    {N t n : ℕ} {p : MvPolynomial (Fin (N + 1)) ℂ} (hp : p.IsHomogeneous t)
    (g : MvPolynomial (Fin (N + 1)) ℂ) :
    homogeneousComponent n (g * p) =
      ∑ d ∈ Finset.range (g.totalDegree + 1),
        if d + t = n then homogeneousComponent d g * p else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent g]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hdp : (homogeneousComponent d g * p).IsHomogeneous (d + t) :=
    (homogeneousComponent_isHomogeneous d g).mul hp
  rw [homogeneousComponent_of_mem (show _ ∈ homogeneousSubmodule _ _ (d + t) from hdp)]
  simp only [eq_comm (a := n)]

-- Take a common power in the ideal and keep only its homogeneous component.
private lemma finish (N j : ℕ) (K : Set (HSpace N)) (A : Fin (j + 2) → Fin (N + 1) → ℂ)
    (kill : ∀ w : Fin (N + 1) → ℂ,
      (∀ p : MvPolynomial (Fin (N + 1)) ℂ, (∃ t, p.IsHomogeneous t) →
        (∀ z : Fin (N + 1) → ℂ, z ≠ 0 → projPt z ∈ K → eval z p = 0) → eval w p = 0) →
      (∀ a, (∑ r, A a r * w r) = 0) → w = 0) :
    ∃ q : ℕ, ∀ (ι : Type) [Fintype ι] (z : ι → Fin (N + 1) → ℂ) (c : ι → ℂ),
      (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ K) →
      (∀ a (f : MvPolynomial (Fin (N + 1)) ℂ), f.IsHomogeneous q →
        ∑ i, c i * ((∑ r, A a r * z i r) * eval (z i) f) = 0) →
      ∀ r, ∑ i, c i * (z i r) ^ (q + 1) = 0 := by
  let S_K : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {p | (∃ t, p.IsHomogeneous t) ∧
      ∀ z : Fin (N + 1) → ℂ, z ≠ 0 → projPt z ∈ K → eval z p = 0}
  let S_A : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    Set.range (linearForm A)
  let I : Ideal (MvPolynomial (Fin (N + 1)) ℂ) := Ideal.span (S_K ∪ S_A)
  have isolated : ∀ w : Fin (N+1) → ℂ, (∀ p ∈ S_K ∪ S_A, eval w p = 0) → w = 0 := by
    intro w hw
    refine kill w (fun p hp hk => hw p (Or.inl ⟨hp,hk⟩)) ?_
    intro a
    exact (eval_linearForm A a w).symm.trans (hw _ (Or.inr ⟨a,rfl⟩))
  obtain ⟨q, hq⟩ := power_of_only_zero _ isolated
  have hX_mem (r : Fin (N+1)) : X r ^ (q+1) ∈ I := by
    rw [pow_succ]
    exact I.mul_mem_right _ (hq (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self r)) _))
  refine ⟨q, fun ι _ z c hz hA r => ?_⟩
  have hind : ∀ p ∈ I, ∀ g : MvPolynomial (Fin (N + 1)) ℂ,
      ∑ i : ι, c i * eval (z i) (homogeneousComponent (q + 1) (g * p)) = 0 := by
    intro p hp
    refine Submodule.span_induction
      (p := fun p _ => ∀ g : MvPolynomial (Fin (N + 1)) ℂ,
        ∑ i : ι, c i * eval (z i) (homogeneousComponent (q + 1) (g * p)) = 0)
      ?_ ?_ ?_ ?_ hp
    ·
      rintro p (⟨⟨t, hpt⟩, hpk⟩ | ⟨a, rfl⟩) g
      · rw [homogeneousComponent_mul_eq_sum hpt g]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hpi : eval (z i) p = 0 := hpk (z i) (hz i).1 (hz i).2
        have heval : eval (z i)
            (∑ d ∈ Finset.range (g.totalDegree + 1),
              if d + t = q + 1 then homogeneousComponent d g * p else 0) = 0 := by
          rw [map_sum]
          refine Finset.sum_eq_zero fun d _ => ?_
          split_ifs
          · simp [map_mul, hpi]
          · simp
        simp [heval]
      ·
        rw [homogeneousComponent_mul_eq_sum (isHomogeneous_linearForm A a) g]
        have hswap :
            ∑ i : ι, c i * eval (z i)
              (∑ d ∈ Finset.range (g.totalDegree + 1),
                if d + 1 = q + 1 then homogeneousComponent d g * linearForm A a else 0) =
            ∑ d ∈ Finset.range (g.totalDegree + 1),
              ∑ i : ι, c i * eval (z i)
                (if d + 1 = q + 1 then homogeneousComponent d g * linearForm A a else 0) := by
          simp_rw [map_sum, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_eq_zero fun d _ => ?_
        by_cases hd : d + 1 = q + 1
        · simp only [if_pos hd, map_mul, eval_linearForm]
          have hdq : d = q := Nat.succ.inj hd
          rw [hdq]
          convert hA a (homogeneousComponent q g) (homogeneousComponent_isHomogeneous q g) using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (eval (z i) (homogeneousComponent q g))]
        · simp only [if_neg hd, map_zero, mul_zero, Finset.sum_const_zero]
    ·
      intro g
      simp
    ·
      intro p₁ p₂ _ _ hp₁ hp₂ g
      simp only [mul_add, map_add, Finset.sum_add_distrib, hp₁ g, hp₂ g, add_zero]
    ·
      intro h p _ hp g
      simpa [smul_eq_mul, mul_assoc] using hp (g * h)

  have hXr_hom : ((X r : MvPolynomial (Fin (N + 1)) ℂ) ^ (q + 1)).IsHomogeneous (q + 1) := by
    simpa using (isHomogeneous_X ℂ r).pow (q + 1)
  have hspec := hind ((X r) ^ (q + 1)) (hX_mem r) 1
  rw [one_mul, homogeneousComponent_of_mem (show _ ∈ homogeneousSubmodule _ _ (q+1) from hXr_hom)] at hspec
  simpa [map_pow, eval_X] using hspec

-- A full span of evaluation functionals would give an independent sample.
private lemma relation {N j t : ℕ} (K : Set (HSpace N))
 (hK : ∀ z : Fin (finrank ℂ (homogeneousSubmodule (Fin (j+3)) ℂ t)) → Fin (N+1) → ℂ,
    (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ K) →
    ∃ d : Fin (finrank ℂ (homogeneousSubmodule (Fin (j+3)) ℂ t)) → ℂ, d ≠ 0 ∧
    ∀ q : MvPolynomial (Fin (N+1)) ℂ, q.IsHomogeneous t → ∑ i, d i * eval (z i) q = 0)
 (g : Fin (j+3) → MvPolynomial (Fin (N+1)) ℂ) (hg : ∀ i, (g i).IsHomogeneous 1) :
 ∃ P : MvPolynomial (Fin (j+3)) ℂ, P ≠ 0 ∧ P.IsHomogeneous t ∧
 ∀ z : Fin (N+1) → ℂ, z ≠ 0 → projPt z ∈ K → eval z (aeval g P) = 0 := by
  classical
  let V := homogeneousSubmodule (Fin (j + 3)) ℂ t
  have : FiniteDimensional ℂ V := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let m := finrank ℂ V
  let φ : (Fin (N + 1) → ℂ) → Module.Dual ℂ V := fun z =>
    { toFun := fun P => eval z (aeval g P.1)
      map_add' := fun P Q => by simp
      map_smul' := fun c P => by simp [MvPolynomial.smul_eq_C_mul] }
  let S : Set (Module.Dual ℂ V) :=
    { f | ∃ z : Fin (N + 1) → ℂ, z ≠ 0 ∧ projPt z ∈ K ∧ f = φ z }
  let W : Submodule ℂ (Module.Dual ℂ V) := Submodule.span ℂ S
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent ℂ S
    have hB_span : Submodule.span ℂ B = ⊤ := by rw [hspan]; exact htop
    let b := Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact le_of_eq hB_span.symm)
    have hcard : Nat.card B = m := by
      rw [← Module.finrank_eq_nat_card_basis b, Subspace.dual_finrank_eq]
    have : Finite B := hli.finite
    let e : Fin m ≃ B := (Finite.equivFinOfCardEq hcard).symm
    have hchoose : ∀ i : Fin m, ∃ z : Fin (N + 1) → ℂ,
        z ≠ 0 ∧ projPt z ∈ K ∧ (e i : Module.Dual ℂ V) = φ z :=
      fun i => hBS (e i).2
    choose z hz0 hzK hzeq using hchoose
    obtain ⟨d, hd0, hdeval⟩ := hK z (fun i => ⟨hz0 i, hzK i⟩)
    have hsum_zero : ∑ i : Fin m, d i • (e i : Module.Dual ℂ V) = 0 := by
      apply LinearMap.ext
      intro P
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have hP : (aeval g P.1).IsHomogeneous t := by
        simpa only [one_mul] using (show P.1.IsHomogeneous t from P.2).aeval g hg
      simp_rw [hzeq]
      exact hdeval (aeval g P.1) hP
    have hli' : LinearIndependent ℂ (fun i : Fin m => (e i : Module.Dual ℂ V)) :=
      hli.comp e e.injective
    have hd_all : ∀ i, d i = 0 := fun i =>
      (Fintype.linearIndependent_iff.mp hli' d hsum_zero) i
    exact hd0 (funext hd_all)
  have hlt : finrank ℂ W < finrank ℂ V := by
    have := Submodule.finrank_lt hW_ne_top
    rwa [Subspace.dual_finrank_eq] at this
  let ev : V →ₗ[ℂ] Module.Dual ℂ W :=
    { toFun := fun P =>
        { toFun := fun f => f.1 P
          map_add' := fun f g => by simp
          map_smul' := fun c f => by simp }
      map_add' := fun P Q => by ext f; simp
      map_smul' := fun c P => by ext f; simp }
  have hker : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective ev := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Subspace.dual_finrank_eq] at hle
    omega
  obtain ⟨P, hPker, hPne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨P.1, fun h => hPne (Subtype.ext h), P.2, fun z hz0 hzK => ?_⟩
  have hmem : φ z ∈ W := Submodule.subset_span ⟨z, hz0, hzK, rfl⟩
  have h0 : ev P ⟨φ z, hmem⟩ = 0 := by rw [LinearMap.mem_ker.mp hPker]; rfl
  exact h0

-- A nonzero relation cannot vanish on every direction whose last entry is one.
private lemma relsep {N j t : ℕ} (K : Set (HSpace N))
 (hK : ∀ z : Fin (finrank ℂ (homogeneousSubmodule (Fin (j+3)) ℂ t)) → Fin (N+1) → ℂ,
    (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ K) →
    ∃ d : Fin (finrank ℂ (homogeneousSubmodule (Fin (j+3)) ℂ t)) → ℂ, d ≠ 0 ∧
    ∀ q : MvPolynomial (Fin (N+1)) ℂ, q.IsHomogeneous t → ∑ i, d i * eval (z i) q = 0)
 (A : Fin (j+2) → Fin (N+1) → ℂ) (r : Fin (N+1)) :
 ∃ v : Fin (j+2) → ℂ, ∀ w : Fin (N+1) → ℂ,
 (∀ p : MvPolynomial (Fin (N+1)) ℂ, (∃ t, p.IsHomogeneous t) →
  (∀ z : Fin (N+1) → ℂ, z ≠ 0 → projPt z ∈ K → eval z p = 0) → eval w p = 0) →
 (∀ i, lin (A i) w = v i * w r) → w r = 0 := by
  let g : Fin (j + 3) → MvPolynomial (Fin (N + 1)) ℂ :=
    Fin.snoc (fun i : Fin (j + 2) => ∑ s, C (A i s) * X s) (X r)
  have hg : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [g, Fin.snoc_last] using isHomogeneous_X ℂ r
    · intro k
      simpa [g, Fin.snoc_castSucc] using isHomogeneous_linForm (A k)
  rcases relation (j := j) (t := t) K hK g hg with ⟨P, hP0, hPhom, hPK⟩
  have hPX0 : P * X (Fin.last (j + 2)) ≠ 0 :=
    mul_ne_zero hP0 (X_ne_zero (Fin.last (j + 2)))
  have hu : ∃ u : Fin (j + 3) → ℂ, eval u (P * X (Fin.last (j + 2))) ≠ 0 := by
    by_contra h
    push Not at h
    apply hPX0
    apply MvPolynomial.funext
    intro u
    simpa using h u
  rcases hu with ⟨u, hu⟩
  rw [map_mul, eval_X] at hu
  have hPu : eval u P ≠ 0 := left_ne_zero_of_mul hu
  have hulast : u (Fin.last (j + 2)) ≠ 0 := right_ne_zero_of_mul hu
  refine ⟨fun i => u i.castSucc / u (Fin.last (j + 2)), ?_⟩
  intro w hw hlin
  have hQ0 : eval w (aeval g P) = 0 :=
    hw (aeval g P) ⟨_, hPhom.aeval g hg⟩ hPK
  have heval : eval w (aeval g P) = eval (fun i => eval w (g i)) P := by
    rw [aeval_def, eval_eval₂]
    have hcomp :
        (eval w).comp (algebraMap ℂ (MvPolynomial (Fin (N + 1)) ℂ)) = RingHom.id ℂ := by
      ext x
      simp
    rw [hcomp, eval₂_id]
  by_contra hwr
  have hpt : (fun i => eval w (g i)) = (w r / u (Fin.last (j + 2))) • u := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [g, Fin.snoc_last, eval_X, Pi.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ (w r) hulast).symm
    · intro k
      simp only [g, Fin.snoc_castSucc, eval_linForm, Pi.smul_apply, smul_eq_mul]
      have hk : lin (A k) w = u k.castSucc / u (Fin.last (j + 2)) * w r := hlin k
      rw [lin] at hk
      rw [hk]
      ring
  rw [heval, hpt, eval_smul hPhom] at hQ0
  exact mul_ne_zero (pow_ne_zero t (div_ne_zero hwr hulast)) hPu hQ0

end OMA.Elim

open OMA.Elim

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro N j t K _ _ hK
  let S : Set (Fin (N + 1) → ℂ) := { w | ∀ p : MvPolynomial (Fin (N + 1)) ℂ,
    (∃ d, p.IsHomogeneous d) →
    (∀ z : Fin (N + 1) → ℂ, z ≠ 0 → projPt z ∈ K → eval z p = 0) → eval w p = 0 }
  obtain ⟨A, hA⟩ := selectForms S j (relsep (j := j) (t := t) K hK)
  obtain ⟨q, hq⟩ := finish N j K A hA
  exact ⟨q, A, hq⟩
