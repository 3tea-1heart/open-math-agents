import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/3344da5/lean/OAI/RingTheory/BassTrace
-- Credit: OpenAI (openai/math, commit 3344da5, Apache License 2.0)
Adapted under Apache License 2.0 into a 1-level 2-hypothesis reduction tree (3 files total, each < 512 KiB).
Ported from Lean v4.34.1 to Lean v4.33.1.
-/

section Mod_EquivariantSurgery
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse.OrbitForms
open Set Finset
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
variable (ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ) (R : ℝ)
structure EquivariantStep (Q : MarkedPair (H := H) (X := X) K) where
  step : Cuts.AdmissibleStep ρ R Q.T Q.P
  equivariant : Equivariant (H := H) step.next
  markedEquivariant : MarkedEquivariant (H := H) step.zero
def EquivariantStep.result {Q : MarkedPair (H := H) (X := X) K}
    (A : EquivariantStep ρ R Q) : MarkedPair (H := H) (X := X) K where
  T := A.step.next
  P := A.step.zero
  equivariant := A.equivariant
  markedEquivariant := A.markedEquivariant
def SeparatingFiltration.NearMinimal {n : ℕ}
    (Q : SeparatingFiltration (H := H) (X := X) K ρ R n)
    (cost : ℕ → MarkedPair (H := H) (X := X) K → ℝ) (ε : ℝ) : Prop :=
  ∀ i, i<n → ∀ A : EquivariantStep ρ R (Q.pair (i+1)),
    cost i (Q.pair i) ≤ cost i A.result + ε
omit [DecidableEq Y] in
theorem exists_nearMinimal_filtration {n : ℕ}
    (original : MarkedPair (H := H) (X := X) K)
    (htop : ∀ x, (original.T.val x).complex = K)
    (hspace : ∀ x, original.P.val x = K.space)
    (hex : ∀ Q : MarkedPair (H := H) (X := X) K, Nonempty (EquivariantStep ρ R Q))
    (cost : ℕ → MarkedPair (H := H) (X := X) K → ℝ)
    (hc : ∀ i Q, 0 ≤ cost i Q) {ε : ℝ} (hε : 0<ε) :
    ∃ Q : SeparatingFiltration (H := H) (X := X) K ρ R n,
      Q.NearMinimal ρ R cost ε := by
  let Pair := MarkedPair (H := H) (X := X) K
  have hm (i : ℕ) (Q : Pair) : ∃ A : EquivariantStep ρ R Q,
      ∀ B : EquivariantStep ρ R Q, cost i A.result ≤ cost i B.result+ε := by
    let := hex Q
    exact exists_nearMinimizer (fun A : EquivariantStep ρ R Q => cost i A.result)
      (fun A => hc i A.result) hε
  let step (i : ℕ) (Q : Pair) := (hm i Q).choose
  have hstep (i : ℕ) (Q : Pair) := (hm i Q).choose_spec
  let seq : ℕ → Pair := Nat.rec original (fun k Q => (step (n-(k+1)) Q).result)
  have hseq (k : ℕ) : seq (k+1) = (step (n-(k+1)) (seq k)).result := rfl
  let Q : SeparatingFiltration (H := H) (X := X) K ρ R n := {
    pair := fun i => seq (n-i)
    top := by intro x; rw [Nat.sub_self]; exact htop x
    top_space := by intro x; rw [Nat.sub_self]; exact hspace x
    finer := by
      intro i hi x
      rw [show n-i=(n-(i+1))+1 by omega,hseq]
      exact (step _ _).step.finer x
    nested := by
      intro i hi x
      rw [show n-i=(n-(i+1))+1 by omega,hseq]
      exact (step _ _).step.subset x
    drop := by
      intro i hi x
      rw [show n-i=(n-(i+1))+1 by omega,hseq]
      exact (step _ _).step.dimensionDrop x
    diameter := by
      intro i hi x
      rw [show n-i=(n-(i+1))+1 by omega,hseq]
      exact (step _ _).step.diameter x }
  refine ⟨Q,?_⟩
  intro i hi A
  change cost i (seq (n-i)) ≤ cost i A.result + ε
  rw [show n-i=(n-(i+1))+1 by omega,hseq,show n-(n-(i+1)+1)=i by omega]
  exact hstep i (seq (n-(i+1))) A
end Sparse.OrbitForms
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [Countable H] [Countable Y] [DecidableEq Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X]
  [MeasurableSpace X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi in
theorem exists_normalized_nearMinimal
    (F : Finset (Finset Y)) (hF : ∀ s ∈ F, s ∈ K.faces)
    (hrep : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, s = τ.map (MulAction.toPerm h).toEmbedding)
    (μ : Measure X) (reps : Finset (SourceTop K n))
    {R ε : ℝ} (hR : 0<R) (hε : 0<ε) :
    ∃ Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n,
      Q.NearMinimal (realizationDistance Γ hΓ K n) R
        (fun j P => (normalizedArea Γ μ reps P j).toReal) ε := by
  apply OrbitForms.exists_nearMinimal_filtration
    (realizationDistance Γ hΓ K n) R (originalMarkedPair K hact)
    (fun _ => rfl) (fun _ => rfl)
  · intro Q
    obtain ⟨A,hA,hP⟩ := exists_admissibleStep Γ hΓ hm hn K hK hact hi F hF hrep
      Q.T Q.P Q.equivariant Q.markedEquivariant hR
    exact ⟨⟨A,hA,hP⟩⟩
  · exact fun _ _ => ENNReal.toReal_nonneg
  · exact hε
end Sparse.GraphGeometry
namespace Sparse.OrbitForms
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [DecidableEq Y] [TopologicalSpace X] [CompactSpace X] [MulAction H X] [MeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
omit [IsCancelSMul H Y] [CompactSpace X] [MeasurableSpace X] in
lemma step_dimension_bound
    (Q : SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
    (hK : ∀ s ∈ K.faces, s.card ≤ n+1) {j : ℕ} (hj : j<n)
    (A : EquivariantStep ρ R (Q.pair (j+1))) (x : X)
    {t : Finset (Y →₀ ℝ)} (ht : t ∈ (A.result.T.val x).complex.faces)
    (htZ : convexHull ℝ (t : Set (Y →₀ ℝ)) ⊆ A.result.P.val x) : t.card ≤ j+1 := by
  obtain ⟨S,hS⟩ := A.step.finer x
  obtain ⟨F,hF,hFP,htF⟩ := S.carrier_marked ((Q.pair (j+1)).P.marked x)
    (hS.symm ▸ ht) (htZ.trans (A.step.subset x))
  have hdrop := A.step.dimensionDrop x F hF hFP t ht (Set.subset_inter htF htZ)
  have hdim := (Q.point x).dimension_bound
    (fun _ hs => by
      obtain ⟨s,hs,rfl⟩ := hs
      exact Finset.card_image_le.trans (hK s hs)) (by omega : j+1 ≤ n) hF hFP
  omega
lemma normalizedArea_step_lt_top
    (Γ : SimpleGraph Y) (μ : Measure X) [IsFiniteMeasure μ] (reps : Finset (SourceTop K n))
    (hΓ : ∀ σ ∈ reps, (Γ.induce (σ.val : Set Y)).Connected)
    (Q : SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
    (hK : ∀ s ∈ K.faces, s.card ≤ n+1) {j : ℕ} (hj : j<n)
    (A : EquivariantStep ρ R (Q.pair (j+1))) :
    normalizedArea Γ μ reps A.result j < ∞ := by
  apply normalizedArea_lt_top Γ μ reps hΓ
  intro x t ht htp
  exact step_dimension_bound Q hK hj A x ht htp
end Sparse.OrbitForms
namespace Sparse.Cuts
open Set Finset
section
variable {V X I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
omit [TopologicalSpace X] in
lemma Subdivision.marked_complement_of_patch (T : Subdivision K)
    (U P O : Set V) (hO : IsMarked T.complex O)
    (hOP : O = P \ U)
    (hpatch : ∀ s ∈ K.faces, (convexHull ℝ (s : Set V) ∩ U).Nonempty →
      convexHull ℝ (s : Set V) ⊆ P) :
    IsMarked T.complex (K.space \ U) := by
  intro p hp
  obtain ⟨s,hs,hps⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hp.1
  by_cases hmeet : (convexHull ℝ (s : Set V) ∩ U).Nonempty
  · have hpO : p ∈ O := hOP ▸ ⟨hpatch s hs hmeet hps,hp.2⟩
    obtain ⟨f,hf,hpf,hfO⟩ := hO p hpO
    refine ⟨f,hf,hpf,fun q hq => ⟨?_,?_⟩⟩
    · exact T.space_eq ▸ T.complex.convexHull_subset_space hf hq
    · have h := hfO hq
      rw [hOP] at h
      exact h.2
  · obtain ⟨f,hf,hpf,hfs⟩ := T.marked hs p hps
    exact ⟨f,hf,hpf,fun q hq => ⟨K.convexHull_subset_space hs (hfs hq),
      fun hqU => hmeet ⟨q,hfs hq,hqU⟩⟩⟩
omit [TopologicalSpace X] in
lemma replacement_componentDiameter (ρ : V → V → ℝ) (P Z : Set V)
    (f : I → V → ℝ) (B : I → Set X) (x : X) {t R : ℝ}
    (hP : P ⊆ K.space)
    (hold : ComponentDiameter ρ (P \ Z) (2*R))
    (hc : ∀ i, ContinuousOn (f i) K.space)
    (hrho : ∀ i, ∀ p ∈ K.space, ∀ q ∈ K.space, ρ p q ≤ f i p+f i q)
    (ht : t ≤ R) :
    ComponentDiameter ρ
      (P \ replacementSet P Z (fun i => {p | f i p<t})
        (fun i => {p | f i p=t}) B x) (2*R) := by
  intro C hC hCP p hp q hq
  have hpP : ∀ y ∈ C, y ∈ P := fun y hy => (hCP hy).1
  have havoid : ∀ i, x ∈ B i → ∀ y ∈ C, f i y ≠ t := by
    intro i hix y hy hyt
    exact (hCP hy).2 (Or.inr ⟨hpP y hy,Set.mem_iUnion.mpr ⟨i,by
      simpa only [hix,ite_true,Set.mem_ofPred_eq] using hyt⟩⟩)
  by_cases hmeet : ∃ i, x ∈ B i ∧ ∃ y ∈ C, f i y<t
  · obtain ⟨i,hix,y,hy,hyt⟩ := hmeet
    have hall : ∀ z ∈ C, f i z<t := by
      intro z hz
      by_contra hzt
      obtain ⟨w,hw,hew⟩ := hC.intermediate_value hy hz
        ((hc i).mono (fun w hw => hP (hpP w hw))) ⟨hyt.le,le_of_not_gt hzt⟩
      exact havoid i hix w hw hew
    have h := hrho i p (hP (hpP p hp)) q (hP (hpP q hq))
    have hpt := hall p hp
    have hqt := hall q hq
    linarith
  · apply hold C hC _ p hp q hq
    intro y hy
    refine ⟨hpP y hy,?_⟩
    intro hyZ
    apply (hCP hy).2
    apply Or.inl
    refine ⟨hyZ,?_⟩
    intro hi
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
    by_cases hix : x ∈ B i
    · simp only [hix,ite_true] at hi
      exact hmeet ⟨i,hix,y,hy,hi⟩
    · simp only [hix,ite_false,Set.mem_empty_iff_false] at hi
end
variable {V X I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ V}
omit [TopologicalSpace X] in
lemma DimensionDrop.union_levels {T S : Geometry.SimplicialComplex ℝ V}
    {P Z W : Set V} (hdrop : DimensionDrop T S P Z)
    (hZ : IsMarked S Z) (a : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (hlevel : ∀ j, IsMarked S (S.space ∩ {p | a j p=b j}))
    (hgen : ∀ F ∈ T.faces, ∀ j, ∃ v ∈ F, a j v ≠ b j)
    (hW : W ⊆ Z ∪ ⋃ j, S.space ∩ {p | a j p=b j}) :
    DimensionDrop T S P W := by
  let A : Option J → Set V := fun o => match o with
    | none => Z
    | some j => S.space ∩ {p | a j p=b j}
  have hA (j : Option J) : IsMarked S (A j) := by
    cases j with
    | none => exact hZ
    | some j => exact hlevel j
  intro F hF hFP E hE hEW
  have hEA : convexHull ℝ (E : Set V) ⊆ ⋃ j, A j := by
    intro p hp
    rcases hW (hEW hp).2 with h | h
    · exact Set.mem_iUnion.mpr ⟨none,h⟩
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨some j,hj⟩
  obtain ⟨j,hj⟩ := IsMarked.face_in_union hA hE hEA
  cases j with
  | none => exact hdrop F hF hFP E hE (fun p hp => ⟨(hEW hp).1,hj hp⟩)
  | some j =>
    exact card_lt_of_generic_hyperplane (S.indep hE)
      ((subset_convexHull ℝ _).trans (fun p hp => (hEW hp).1)) (a j) (b j)
      (fun p hp => (hj (subset_convexHull ℝ _ hp)).2) (hgen F hF j)
namespace UniversalCuts
variable (d : UniversalCuts V J)
def replacementStep (T : SubdivisionFamily X K) (P : MarkedFamily T)
    (ρ : V → V → ℝ) (R t : ℝ) (old : AdmissibleStep ρ R T P)
    (f : I → V → ℝ) (patch : I → Set V) (A : I → Finset J)
    (B : I → Set X) (hB : ∀ i, IsClopen (B i))
    (hpatch : ∀ i, IsMarked K (patch i))
    (hsphere : ∀ i, K.space ∩ {p | f i p=t} = d.spherePatch (patch i) (A i))
    (houter : ∀ x i, IsMarked ((d.refineFamily old.next).val x).complex
      (K.space \ {p | f i p<t}))
    (hlevel : ∀ j, d.level j=t)
    (hgeneric : ∀ x F, F ∈ (T.val x).complex.faces → ∀ j, ∃ v ∈ F, d.form j v≠t)
    (hfinU : ∀ s ∈ K.faces,
      {i | ({p | f i p<t} ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite)
    (hfinS : ∀ s ∈ K.faces,
      {i | (d.spherePatch (patch i) (A i) ∩ convexHull ℝ (s : Set V)).Nonempty}.Finite)
    (hcont : ∀ i, ContinuousOn (f i) K.space)
    (htriangle : ∀ i, ∀ p ∈ K.space, ∀ q ∈ K.space, ρ p q≤f i p+f i q)
    (ht : t≤R) : AdmissibleStep ρ R T P := by
  let S := d.refineFamily old.next
  have hS (x : X) : Refines (S.val x).complex (old.next.val x).complex :=
    d.refine_refines (old.next.val x)
  have hST (x : X) : Refines (S.val x).complex (T.val x).complex :=
    (hS x).trans (old.finer x)
  let P' := P.refine hST
  let Z' := old.zero.refine hS
  have hpatch' (x : X) (i : I) : IsMarked (S.val x).complex (patch i) :=
    (S.val x).preserves_marked (hpatch i)
  have hU (x : X) (i : I) : IsMarked (S.val x).complex
      ((S.val x).complex.space \ {p | f i p<t}) := by
    rw [(S.val x).space_eq]
    exact houter x i
  have hSph (x : X) (i : I) : IsMarked (S.val x).complex
      (d.spherePatch (patch i) (A i)) := d.spherePatch_marked (hpatch' x i) (A i)
  let Z := P'.replacement Z' (fun i => {p | f i p<t})
    (fun i => d.spherePatch (patch i) (A i)) B hB hU hSph hfinU hfinS
  have hP (x : X) : P.val x ⊆ K.space := by
    rw [← (T.val x).space_eq]
    exact (P.marked x).subset_space
  have hZeq (x : X) : Z.val x = replacementSet (P.val x) (old.zero.val x)
      (fun i => {p | f i p<t}) (fun i => {p | f i p=t}) B x := by
    change replacementSet (P.val x) (old.zero.val x) _ _ _ _ = _
    unfold replacementSet activatedUnion
    ext p
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro (hp | ⟨hp,i,hi⟩)
      · exact Or.inl hp
      · apply Or.inr
        refine ⟨hp,i,?_⟩
        by_cases hix : x ∈ B i
        · simp only [hix,ite_true] at hi ⊢
          exact ((hsphere i).symm ▸ hi).2
        · simpa only [hix,ite_false] using hi
    · rintro (hp | ⟨hp,i,hi⟩)
      · exact Or.inl hp
      · apply Or.inr
        refine ⟨hp,i,?_⟩
        by_cases hix : x ∈ B i
        · simp only [hix,ite_true] at hi ⊢
          exact hsphere i ▸ ⟨hP x hp,hi⟩
        · simpa only [hix,ite_false] using hi
  refine { next := S
           finer := hST
           oldMarked := fun x => (hST x).preserves_marked (P.marked x)
           zero := Z
           subset := fun x => replacementSet_subset (old.subset x) _ _ B x
           dimensionDrop := ?_
           diameter := ?_ }
  · intro x
    apply ((old.dimensionDrop x).refine (old.zero.marked x) (hS x) (old.finer x)).union_levels
      (Z'.marked x) d.form d.level
    · intro j
      have hh := (d.onComplex (old.next.val x).complex).globalComplex_marked_eq j
      change IsMarked (S.val x).complex
        ((old.next.val x).complex.space ∩ {p | d.form j p=d.level j}) at hh
      simpa only [(old.next.val x).space_eq,← (S.val x).space_eq] using hh
    · intro F hF j
      simpa only [hlevel j] using hgeneric x F hF j
    · intro p hp
      change p ∈ replacementSet (P.val x) (old.zero.val x) _ _ _ _ at hp
      rcases hp with hp | ⟨hp,hi⟩
      · exact Or.inl hp.1
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
        apply Or.inr
        by_cases hix : x ∈ B i
        · simp only [hix,ite_true] at hi
          obtain ⟨j,hj,he⟩ := hi.2
          exact Set.mem_iUnion.mpr ⟨j,(S.val x).space_eq.symm ▸ hP x hp,he⟩
        · simp only [hix,ite_false,Set.mem_empty_iff_false] at hi
  · intro x
    rw [hZeq x]
    exact replacement_componentDiameter ρ (P.val x) (old.zero.val x) f B x
      (hP x) (old.diameter x) hcont htriangle ht
end UniversalCuts
end Sparse.Cuts
namespace Sparse.BallOrbitForms
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [DecidableEq Y] [MetricSpace Y] [Fintype C]
variable (S : C → Finset Y) (c : C → FinProbability Y) (n : ℕ)
lemma outerPatch_mem (hi : ∀ h : H, Isometry (fun y : Y => h • y))
    (hc : ∀ i, (c i).coeff.support ⊆ S i)
    (K : PreAbstractSimplicialComplex Y) (h : H) (i : C) (p : FinProbability Y)
    {t : ℝ} (ht : 0<t) :
    p.coeff ∈ ((OrbitForms.cuts (H := H) (data S c n) ht).outerPatch
        (translatedPatch S K h i) (branches S h i)) ↔
      p.coeff ∈ translatedPatch S K h i ∧ t≤FinProbability.rho n (h • c i) p := by
  change (p.coeff ∈ translatedPatch S K h i ∧
    ∃ j ∈ branches S h i, t≤OrbitForms.form (data S c n) j p.coeff) ↔ _
  constructor
  · rintro ⟨hp,j,hj,hle⟩
    obtain ⟨l,rfl⟩ := (mem_branches S h i j).mp hj
    refine ⟨hp,(distance_ge_iff S c n hi hc h i p
      ((translatedPatch_mem S K h i p).mp hp).2 t).mpr ?_⟩
    exact ⟨l,hle⟩
  · rintro ⟨hp,hle⟩
    obtain ⟨l,hl⟩ := (distance_ge_iff S c n hi hc h i p
      ((translatedPatch_mem S K h i p).mp hp).2 t).mp hle
    exact ⟨hp,(h,⟨i,l⟩),(mem_branches S h i _).mpr ⟨l,rfl⟩,hl⟩
end Sparse.BallOrbitForms
end BassTrace
end
end OAI
end Mod_EquivariantSurgery

section Mod_BallReplacement
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [DecidableEq Y] [Fintype C]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
omit [IsCancelSMul H Y] [Fintype C] in
lemma meeting_simplex_patch (c : C → FinProbability Y) (h : H) (i : C)
    {R t : ℝ} (hR : 0≤R) (htR : t≤R)
    (s : Finset Y) (hs : s∈K.faces)
    (hmeet : (convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ∩
      {v | centerDistance Γ hΓ K n (h • c i) v<t}).Nonempty) :
    convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ⊆
      BallOrbitForms.translatedPatch (fun i => ballSupport Γ (c i) n R) K h i := by
  subst mY
  let := graphMetric Γ hΓ
  let S := fun i => ballSupport Γ (c i) n R
  have hsp : convexHull ℝ ((fun y : Y => Finsupp.single y (1:ℝ)) '' (s : Set Y)) ⊆
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
    rw [← Finset.coe_image]
    exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨s,hs,rfl⟩
  obtain ⟨v,hvs,hvt⟩ := hmeet
  let p := pointProbability K ⟨v,hsp hvs⟩
  have hp : p.coeff=v := pointProbability_coeff K _
  have hpS : p.coeff.support ⊆ s := by
    have hv := (convexHull_single_eq_probabilitySet s) ▸ hvs
    exact hp.symm ▸ hv.2.2
  have hpK := pointProbability_face K ⟨v,hsp hvs⟩
  have hball : FinProbability.rho n (h • c i) p≤R := by
    change centerDistance Γ hΓ K n (h • c i) v<t at hvt
    rw [← hp,centerDistance_apply Γ hΓ K n _ p hpK] at hvt
    exact hvt.le.trans htR
  let s' := s.map (MulAction.toPerm h⁻¹).toEmbedding
  obtain ⟨σ,hσ,hsσ,hcard,hconn⟩ := hK s' (hact h⁻¹ s hs)
  have hp' : (h⁻¹ • p).coeff.support ⊆ σ := by
    rw [smul_probability_support]
    exact (Finset.map_subset_map.mpr hpS).trans hsσ
  have hball' : FinProbability.rho n (c i) (h⁻¹ • p)≤R := by
    have he := smul_probability_rho hi h⁻¹ n (h • c i) p
    rw [inv_smul_smul] at he
    exact he.symm ▸ hball
  have hσS : σ ⊆ S i :=
    (meeting_simplex_vertices Γ hΓ hn (c i) (h⁻¹ • p) σ hcard hconn hp' R hR hball').trans
      Finset.subset_union_right
  intro w hw
  let q := pointProbability K ⟨w,hsp hw⟩
  have hq : q.coeff=w := pointProbability_coeff K _
  have hqS : q.coeff.support ⊆ s := by
    have hh := (convexHull_single_eq_probabilitySet s) ▸ hw
    exact hq.symm ▸ hh.2.2
  rw [← hq]
  apply (BallOrbitForms.translatedPatch_mem S K h i q).mpr
  refine ⟨hq.symm ▸ hsp hw,?_⟩
  rw [smul_probability_support]
  exact (Finset.map_subset_map.mpr hqS).trans (hsσ.trans hσS)
lemma ballComplement_marked (c : C → FinProbability Y) (h : H) (i : C)
    {R t : ℝ} (hR : 0≤R) (ht : 0<t) (htR : t≤R)
    (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) :
    let S := fun i => ballSupport Γ (c i) n R
    let D := OrbitForms.cuts (H := H) (BallOrbitForms.data S c n) ht
    Cuts.IsMarked (D.refine T).complex
      ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space \
        {v | centerDistance Γ hΓ K n (h • c i) v<t}) := by
  subst mY
  let := graphMetric Γ hΓ
  let S := fun i => ballSupport Γ (c i) n R
  let D := OrbitForms.cuts (H := H) (BallOrbitForms.data S c n) ht
  let P := BallOrbitForms.translatedPatch S K h i
  let O := D.outerPatch P (BallOrbitForms.branches S h i)
  apply (D.refine T).marked_complement_of_patch _ P O
  · exact D.outerPatch_marked ((D.refine T).preserves_marked
      (BallOrbitForms.translatedPatch_marked S K h i)) _
  · ext v
    constructor
    · intro hv
      have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1.1
      let p := pointProbability K ⟨v,hvK⟩
      have hp : p.coeff=v := pointProbability_coeff K _
      rw [← hp] at hv ⊢
      have hh := (BallOrbitForms.outerPatch_mem S c n hi
        (fun i => ballSupport_center Γ (c i) n R) K h i p ht).mp hv
      refine ⟨hh.1,?_⟩
      change ¬centerDistance Γ hΓ K n (h • c i) p.coeff<t
      rw [centerDistance_apply Γ hΓ K n _ p (pointProbability_face K ⟨v,hvK⟩)]
      exact not_lt.mpr hh.2
    · rintro ⟨hv,hout⟩
      have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := hv.1
      let p := pointProbability K ⟨v,hvK⟩
      have hp : p.coeff=v := pointProbability_coeff K _
      rw [← hp] at hv hout ⊢
      apply (BallOrbitForms.outerPatch_mem S c n hi
        (fun i => ballSupport_center Γ (c i) n R) K h i p ht).mpr
      refine ⟨hv,?_⟩
      change ¬centerDistance Γ hΓ K n (h • c i) p.coeff<t at hout
      rw [centerDistance_apply Γ hΓ K n _ p (pointProbability_face K ⟨v,hvK⟩)] at hout
      exact not_lt.mp hout
  · rintro _ ⟨s,hs,rfl⟩ hmeet
    rw [Finset.coe_image] at hmeet ⊢
    exact meeting_simplex_patch Γ hΓ rfl hn K hK hact hi c h i hR htR s hs hmeet
end Sparse.GraphGeometry
namespace Sparse
open Set Finset
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y] [Fintype C]
lemma finite_translated_support_meeting (S : C → Finset Y) (s : Finset Y) :
    {j : H × C | ∃ w ∈ S j.2, j.1 • w ∈ s}.Finite := by
  have hi : (⋃ i : C, (fun h : H => (h,i)) ''
      (⋃ w ∈ (S i : Set Y), {h : H | h • w ∈ s})).Finite := by
    apply Set.finite_iUnion
    intro i
    apply Set.Finite.image
    apply Set.Finite.biUnion (S i).finite_toSet
    intro w _
    exact Set.Finite.preimage (fun h _ k _ he => IsCancelSMul.right_cancel h k w he)
      s.finite_toSet
  apply hi.subset
  rintro ⟨h,i⟩ ⟨w,hw,hs⟩
  exact Set.mem_iUnion.mpr ⟨i,h,Set.mem_iUnion₂.mpr ⟨w,hw,hs⟩,rfl⟩
end Sparse
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y C : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [DecidableEq Y] [Fintype C]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
lemma finite_ball_incidence (c : C → FinProbability Y) {R : ℝ} (hR : 0≤R)
    (s : Finset (Y →₀ ℝ)) (hs : s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :
    {j : H × C | ({v | centerDistance Γ hΓ K n (j.1 • c j.2) v≤R} ∩
      convexHull ℝ (s : Set (Y →₀ ℝ))).Nonempty}.Finite := by
  subst mY
  let := graphMetric Γ hΓ
  let S := fun i => ballSupport Γ (c i) n R
  obtain ⟨σ,hσ,rfl⟩ := hs
  apply (finite_translated_support_meeting (H := H) S σ).subset
  rintro ⟨h,i⟩ ⟨v,hv,hvs⟩
  have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨σ,hσ,rfl⟩ hvs
  let p := pointProbability K ⟨v,hvK⟩
  have hp : p.coeff=v := pointProbability_coeff K _
  have hpK := pointProbability_face K ⟨v,hvK⟩
  have hpσ : p.coeff.support⊆σ := by
    rw [Finset.coe_image] at hvs
    have hh := (convexHull_single_eq_probabilitySet σ) ▸ hvs
    exact hp.symm ▸ hh.2.2
  have hball : FinProbability.rho n (h • c i) p≤R := by
    change centerDistance Γ hΓ K n (h • c i) v≤R at hv
    rw [← hp,centerDistance_apply Γ hΓ K n _ p hpK] at hv
    exact hv
  have hsub := ballSupport_inverse Γ hΓ rfl hn K hK hact hi c h i p hpK hR hball
  obtain ⟨y,hy⟩ := p.coeff_support_nonempty
  have hymap := (BallOrbitForms.inverse_support_iff h p (S i)).mp hsub hy
  obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hymap
  refine ⟨w,hw,?_⟩
  have hey : h • w = y := he
  rw [hey]
  exact hpσ hy
end Sparse.GraphGeometry
namespace Sparse.Cuts.SubdivisionFamily
open Set Finset MeasureTheory
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [CompactSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
lemma countable_exceptional_levels (T : SubdivisionFamily X K) (hK : K.faces.Countable)
    {J : Type*} [Countable J] (a : J → V → ℝ) :
    {t : ℝ | ¬∀ x s, s ∈ (T.val x).complex.faces →
      ∀ j y, y ∈ s → a j y ≠ t}.Countable := by
  let bad : Set ℝ := ⋃ j, a j '' (⋃ x, (T.val x).complex.vertices)
  have hb : bad.Countable := Set.countable_iUnion fun j => (T.countable_vertices hK).image (a j)
  apply hb.mono
  intro t ht
  simp only [Set.mem_ofPred_eq,not_forall,not_not] at ht
  obtain ⟨x,s,hs,j,y,hy,he⟩ := ht
  exact Set.mem_iUnion.mpr ⟨j,y,Set.mem_iUnion.mpr ⟨x,
    (T.val x).complex.down_closed hs (Finset.singleton_subset_iff.mpr hy)
      (Finset.singleton_nonempty _)⟩,he⟩
end Sparse.Cuts.SubdivisionFamily
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y C X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [Countable H] [Countable Y] [DecidableEq Y] [Fintype C]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable [mY : MetricSpace Y] (hm : mY = graphMetric Γ hΓ)
variable {n : ℕ} (hn : 0<n) (K : PreAbstractSimplicialComplex Y)
variable (hK : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
variable (hi : ∀ h : H, Isometry (fun y : Y => h • y))
include hm hn hK hact hi
omit [Countable H] [Countable Y] [CompactSpace X] in
theorem exists_ball_replacement
    (T : Cuts.SubdivisionFamily X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (P : Cuts.MarkedFamily T)
    {R t : ℝ} (hR : 0<R) (ht : 0<t) (htR : t≤R)
    (old : Cuts.AdmissibleStep (realizationDistance Γ hΓ K n) R T P)
    (hT : OrbitForms.Equivariant (H := H) old.next)
    (hP : OrbitForms.MarkedEquivariant (H := H) P)
    (hZ : OrbitForms.MarkedEquivariant (H := H) old.zero)
    (c : C → FinProbability Y) (B : C → Set X) (hB : ∀ i, IsClopen (B i))
    (hgeneric : ∀ x F, F ∈ (T.val x).complex.faces →
      ∀ j : H × BallOrbitForms.Index (fun i => ballSupport Γ (c i) n R),
      ∃ v∈F, OrbitForms.form (BallOrbitForms.data (fun i => ballSupport Γ (c i) n R) c n) j v≠t) :
    ∃ A : Cuts.AdmissibleStep (realizationDistance Γ hΓ K n) R T P,
      OrbitForms.Equivariant (H := H) A.next ∧
      OrbitForms.MarkedEquivariant (H := H) A.zero ∧
      ∀ x, A.zero.val x = Cuts.replacementSet (P.val x) (old.zero.val x)
        (fun j : H × C => {v | centerDistance Γ hΓ K n (j.1 • c j.2) v<t})
        (fun j : H × C => {v | centerDistance Γ hΓ K n (j.1 • c j.2) v=t})
        (fun j : H × C => (fun x => j.1⁻¹ • x) ⁻¹' B j.2) x := by
  subst mY
  let := graphMetric Γ hΓ
  let S := fun i => ballSupport Γ (c i) n R
  let d := BallOrbitForms.data S c n
  let D := OrbitForms.cuts (H := H) d ht
  let f := fun j : H × C => centerDistance Γ hΓ K n (j.1 • c j.2)
  let patch := fun j : H × C => BallOrbitForms.translatedPatch S K j.1 j.2
  let branches := fun j : H × C => BallOrbitForms.branches S j.1 j.2
  let act := fun j : H × C => (fun x => j.1⁻¹ • x) ⁻¹' B j.2
  have hsphere (j : H × C) := sphere_eq_patch Γ hΓ rfl hn K hK hact hi c
    j.1 j.2 hR.le ht htR
  have hfin (s) (hs : s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces) :=
    finite_ball_incidence Γ hΓ rfl hn K hK hact hi c hR.le s hs
  let A : Cuts.AdmissibleStep (realizationDistance Γ hΓ K n) R T P := by
    refine D.replacementStep T P (realizationDistance Γ hΓ K n) R t old
      f patch branches act (fun j => (hB j.2).preimage (continuous_const_smul j.1⁻¹))
      (fun j => BallOrbitForms.translatedPatch_marked S K j.1 j.2)
      hsphere (fun x j => ballComplement_marked Γ hΓ rfl hn K hK hact hi c
        j.1 j.2 hR.le ht htR (old.next.val x)) (fun _ => rfl) hgeneric ?_ ?_ ?_ ?_ htR
    · intro s hs
      apply (hfin s hs).subset
      rintro j ⟨v,hv,hvs⟩
      exact ⟨v,hv.le.trans htR,hvs⟩
    · intro s hs
      apply (hfin s hs).subset
      rintro j ⟨v,hv,hvs⟩
      rw [← hsphere j] at hv
      refine ⟨v,?_,hvs⟩
      change centerDistance Γ hΓ K n (j.1 • c j.2) v ≤ R
      rw [hv.2]
      exact htR
    · intro j
      apply continuousOn_centerDistance Γ hΓ hn K
        (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,_⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
      intro σ hσ
      obtain ⟨τ,_,hστ,hτ,hconn⟩ := hK σ hσ.1
      have hσcard : σ.card=n+1 := hσ.2
      have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by omega)
      rw [he]
      exact hconn
    · intro j p hp q hq
      exact realizationDistance_center_triangle Γ hΓ K n (j.1 • c j.2) p hp q hq
  have hPk (x : X) : P.val x ⊆ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
    rw [← (T.val x).space_eq]
    exact (P.marked x).subset_space
  have hval (x : X) : A.zero.val x = Cuts.replacementSet (P.val x) (old.zero.val x)
      (fun j => {v | f j v<t}) (fun j => {v | f j v=t}) act x := by
    change Cuts.replacementSet (P.val x) (old.zero.val x) _
      (fun j => D.spherePatch (patch j) (branches j)) _ _ = _
    unfold Cuts.replacementSet Cuts.activatedUnion
    have hh (j : H × C) : D.spherePatch (patch j) (branches j) =
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩ {v | f j v=t} :=
      (hsphere j).symm
    simp_rw [hh]
    ext v
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro (hv | ⟨hp,j,hj⟩)
      · exact Or.inl hv
      · apply Or.inr
        refine ⟨hp,j,?_⟩
        by_cases hh : x∈act j
        · simp only [hh,ite_true] at hj ⊢
          exact hj.2
        · simpa only [hh,ite_false] using hj
    · rintro (hv | ⟨hp,j,hj⟩)
      · exact Or.inl hv
      · apply Or.inr
        refine ⟨hp,j,?_⟩
        by_cases hh : x∈act j
        · simp only [hh,ite_true] at hj ⊢
          exact ⟨hPk x hp,hj⟩
        · simpa only [hh,ite_false] using hj
  refine ⟨A,OrbitForms.refineFamily_equivariant d ht old.next hT,?_,hval⟩
  intro k x v hv
  rw [hval x] at hv
  rw [hval (k • x)]
  have hfk (j : H × C) (hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
      f (k*j.1,j.2) (OrbitForms.push k v)=f j v := by
    dsimp only [f]
    rw [mul_smul,centerDistance_push K hact Γ hΓ hi n k (j.1 • c j.2) v hvK]
  have hactk (j : H × C) : k • x∈act (k*j.1,j.2) ↔ x∈act j := by
    change (k*j.1)⁻¹ • (k • x)∈B j.2 ↔ j.1⁻¹ • x∈B j.2
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  rcases hv with hv | ⟨hp,hj⟩
  · refine Or.inl ⟨hZ k x v hv.1,?_⟩
    intro hh
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
    by_cases hjx : k • x∈act j
    · simp only [hjx,ite_true] at hj
      apply hv.2
      apply Set.mem_iUnion.mpr
      refine ⟨(k⁻¹*j.1,j.2),?_⟩
      have ha : x∈act (k⁻¹*j.1,j.2) := by
        change (k⁻¹*j.1)⁻¹ • x∈B j.2
        change j.1⁻¹ • (k • x)∈B j.2 at hjx
        simpa only [mul_inv_rev,inv_inv,mul_smul] using hjx
      simp only [ha,ite_true]
      have he := hfk (k⁻¹*j.1,j.2) (hPk x (old.subset x hv.1))
      simp only [mul_inv_cancel_left] at he
      change f j (OrbitForms.push k v)<t at hj
      change f (k⁻¹*j.1,j.2) v<t
      rw [← he]
      exact hj
    · simp only [hjx,ite_false,Set.mem_empty_iff_false] at hj
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hj
    refine Or.inr ⟨hP k x v hp,Set.mem_iUnion.mpr ⟨(k*j.1,j.2),?_⟩⟩
    by_cases hjx : x∈act j
    · have hjkx := (hactk j).mpr hjx
      simp only [hjx,ite_true] at hj
      simp only [hjkx,ite_true]
      change f (k*j.1,j.2) (OrbitForms.push k v)=t
      rw [hfk j (hPk x hp)]
      exact hj
    · simp only [hjx,ite_false,Set.mem_empty_iff_false] at hj
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_BallReplacement

section Mod_SimplexMeasures
namespace OAI
noncomputable section
namespace BassTrace.Sparse
section
open MeasureTheory Set Finset
open scoped ENNReal
def treeAreaMeasure {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (j : ℕ) : Measure (Fin (n+1) → ℝ) :=
  Measure.map (treeParam T hT) μHE[j]
lemma treeAreaMeasure_apply {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (j : ℕ) (Q : Set (Fin (n+1) → ℝ)) :
    treeAreaMeasure T hT j Q = treeArea T hT j Q :=
  ((continuous_treeParam T hT).measurableEmbedding (treeParam_injective T hT)).map_apply _ _
def simplexAreaMeasure {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ) :
    Measure (Fin (n+1) → ℝ) :=
  (Fintype.card (SpanningTree Γ) : ℝ≥0∞)⁻¹ •
    ∑ T : SpanningTree Γ, treeAreaMeasure T.val T.property.2 j
lemma simplexAreaMeasure_apply {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ)
    (Q : Set (Fin (n+1) → ℝ)) : simplexAreaMeasure Γ j Q = simplexArea Γ j Q := by
  simp only [simplexAreaMeasure,Measure.smul_apply,Measure.finsetSum_apply,
    treeAreaMeasure_apply,smul_eq_mul,simplexArea,div_eq_mul_inv,mul_comm]
lemma simplexArea_union {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ)
    {Q W : Set (Fin (n+1) → ℝ)} (hW : MeasurableSet W) (hdisj : Disjoint Q W) :
    simplexArea Γ j (Q ∪ W) = simplexArea Γ j Q + simplexArea Γ j W := by
  simp_rw [← simplexAreaMeasure_apply]
  exact measure_union hdisj hW
lemma measure_surgery_gain {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (P Z U S : Set E) (hU : MeasurableSet U) :
    μ ((Z \ U) ∪ (P ∩ S)) + μ (Z ∩ U) ≤ μ Z + μ (P ∩ S) := by
  calc
    _ ≤ (μ (Z \ U) + μ (P ∩ S)) + μ (Z ∩ U) :=
      add_le_add_left (measure_union_le _ _) _
    _ = (μ (Z \ U) + μ (Z ∩ U)) + μ (P ∩ S) := by ac_rfl
    _ = _ := by rw [measure_sdiff_add_inter Z hU]
lemma simplexArea_surgery_gain {n : ℕ} (Γ : SimpleGraph (Fin (n+1))) (j : ℕ)
    (P Z U S : Set (Fin (n+1) → ℝ)) (hU : MeasurableSet U) :
    simplexArea Γ j ((Z \ U) ∪ (P ∩ S)) + simplexArea Γ j (Z ∩ U) ≤
      simplexArea Γ j Z + simplexArea Γ j (P ∩ S) := by
  simp_rw [← simplexAreaMeasure_apply]
  exact measure_surgery_gain _ _ _ _ _ hU
end
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical
section
variable {Y : Type*} [DecidableEq Y]
def simplexEmbed {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
    (Fin (n+1) → ℝ) →ₗ[ℝ] (Y →₀ ℝ) :=
  (Finsupp.lmapDomain ℝ ℝ (fun i => (simplexEnumeration s hs i).val)).comp
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).symm.toLinearMap
omit [DecidableEq Y] in
lemma simplexCoordinates_embed {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    (p : Fin (n+1) → ℝ) : simplexCoordinates s hs (simplexEmbed s hs p) = p := by
  ext i
  change (Finsupp.mapDomain (fun i => (simplexEnumeration s hs i).val)
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).symm p))
    (simplexEnumeration s hs i).val = p i
  have hi : Function.Injective (fun i => (simplexEnumeration s hs i).val) :=
    Subtype.val_injective.comp (simplexEnumeration s hs).injective
  rw [Finsupp.mapDomain_apply hi]
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n+1))).apply_symm_apply p) i
omit [DecidableEq Y] in
lemma simplexEmbed_support {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    (p : Fin (n+1) → ℝ) : (simplexEmbed s hs p).support ⊆ s := by
  let f : Fin (n+1) ↪ Y := ⟨fun i => (simplexEnumeration s hs i).val,
    Subtype.val_injective.comp (simplexEnumeration s hs).injective⟩
  change (Finsupp.mapDomain f _).support ⊆ s
  rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.support_embDomain]
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
  exact (simplexEnumeration s hs i).property
lemma simplexEmbed_coordinates {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    {p : Y →₀ ℝ} (hp : p.support ⊆ s) :
    simplexEmbed s hs (simplexCoordinates s hs p) = p := by
  let q := simplexEmbed s hs (simplexCoordinates s hs p)
  have hq := simplexEmbed_support s hs (simplexCoordinates s hs p)
  ext y
  by_cases hy : y∈s
  · obtain ⟨i,hi⟩ := (simplexEnumeration s hs).surjective ⟨y,hy⟩
    have h := congrFun (simplexCoordinates_embed s hs (simplexCoordinates s hs p)) i
    change q (simplexEnumeration s hs i).val = p (simplexEnumeration s hs i).val at h
    simpa only [hi] using h
  · exact (Finsupp.notMem_support_iff.mp (fun h => hy (hq h))).trans
      (Finsupp.notMem_support_iff.mp (fun h => hy (hp h))).symm
omit [DecidableEq Y] in
lemma simplexEmbed_injective {n : ℕ} (s : Finset Y) (hs : s.card=n+1) :
    Function.Injective (simplexEmbed s hs) :=
  Function.HasLeftInverse.injective ⟨simplexCoordinates s hs,simplexCoordinates_embed s hs⟩
lemma simplexEmbed_preimage {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    (Q : Set (Y →₀ ℝ)) (hQ : ∀ p∈Q,p.support⊆s) :
    simplexEmbed s hs ⁻¹' Q = simplexCoordinates s hs '' Q := by
  ext p
  constructor
  · intro hp
    exact ⟨simplexEmbed s hs p,hp,simplexCoordinates_embed s hs p⟩
  · rintro ⟨q,hq,rfl⟩
    change simplexEmbed s hs (simplexCoordinates s hs q)∈Q
    rw [simplexEmbed_coordinates s hs (hQ q hq)]
    exact hq
def originalAreaMeasure {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (s : Finset Y) (hs : s.card=n+1) (j : ℕ) :
    @Measure (Y →₀ ℝ) (borel (Y →₀ ℝ)) :=
  @Measure.map _ _ _ (borel (Y →₀ ℝ)) (simplexEmbed s hs) (simplexAreaMeasure Γ j)
lemma originalAreaMeasure_apply {n : ℕ} (Γ : SimpleGraph (Fin (n+1)))
    (s : Finset Y) (hs : s.card=n+1) (j : ℕ)
    (Q : Set (Y →₀ ℝ)) (hQ : ∀ p∈Q,p.support⊆s) :
    originalAreaMeasure Γ s hs j Q = simplexArea Γ j (simplexCoordinates s hs '' Q) := by
  let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
  let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
  unfold originalAreaMeasure
  have he : MeasurableEmbedding (simplexEmbed s hs) :=
    (simplexEmbed s hs).continuous_of_finiteDimensional.measurableEmbedding
      (simplexEmbed_injective s hs)
  rw [he.map_apply, simplexEmbed_preimage s hs Q hQ,simplexAreaMeasure_apply]
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
lemma support_of_mem_sourceInterior (s : Finset Y) {p : Y →₀ ℝ}
    (hp : p∈sourceInterior s) : p.support⊆s := by
  have hh := intrinsicInterior_subset hp
  rw [show (simplexVertices s : Set (Y →₀ ℝ)) =
    (fun y => Finsupp.single y (1 : ℝ)) '' (s : Set Y) from Finset.coe_image] at hh
  rw [convexHull_single_eq_probabilitySet s] at hh
  exact hh.2.2
lemma originalArea_eq_measure {K : PreAbstractSimplicialComplex Y} {n : ℕ}
    (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X) (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (x : X) :
    originalArea Γ Q σ j x =
      originalAreaMeasure (simplexGraph Γ σ.val σ.property.2) σ.val σ.property.2 j
      (Q.P.val x ∩ sourceInterior σ.val) := by
  symm
  exact originalAreaMeasure_apply _ _ _ _ _
    (fun p hp => support_of_mem_sourceInterior σ.val hp.2)
end
section
open Finset Set MeasureTheory
variable {n : ℕ}
def relabelCoefficients (e : Equiv.Perm (Fin (n+1))) :
    (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun p := p ∘ e.symm
  invFun p := p ∘ e
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma sum_relabelCoefficients (e : Equiv.Perm (Fin (n+1))) (p : Fin (n+1) → ℝ) :
    ∑ i, relabelCoefficients e p i = ∑ i,p i := e.symm.sum_comp p
lemma relabelCoefficients_single (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    relabelCoefficients e (Pi.single i 1) = Pi.single (e i) 1 := by
  ext j
  change (Pi.single i 1 : Fin (n+1) → ℝ) (e.symm j) = (Pi.single (e i) 1 : Fin (n+1) → ℝ) j
  simp only [Pi.single_apply]
  by_cases h : e.symm j = i
  · have he : j=e i := by simpa using congrArg e h
    simp [he]
  · have he : j≠e i := fun k => h (by simp [k])
    simp [h,he]
def edgeVector (u v : Fin (n+1)) : Fin (n+1) → ℝ := Pi.single u 1 - Pi.single v 1
lemma sum_edgeVector (u v : Fin (n+1)) : ∑ i, edgeVector u v i = 0 := by
  simp [edgeVector,Pi.sub_apply,Finset.sum_sub_distrib]
lemma relabel_edgeVector (e : Equiv.Perm (Fin (n+1))) (u v : Fin (n+1)) :
    relabelCoefficients e (edgeVector u v) = edgeVector (e u) (e v) := by
  simp only [edgeVector,map_sub,relabelCoefficients_single]
lemma coefficient_ext_total {p q : Fin (n+1) → ℝ}
    (hs : ∑ i,p i = ∑ i,q i) (he : ∀ i : Fin n,p i.succ=q i.succ) : p=q := by
  ext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (by rfl : (Finset.univ : Finset (Fin n))=Finset.univ)
      (fun i _ => he i)
    linarith
  | succ i => exact he i
lemma treeParam_difference (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (x y : EuclideanSpace ℝ (Fin n)) :
    treeParam T hT x - treeParam T hT y =
      ∑ j, (x.ofLp j-y.ofLp j) • edgeVector
        ((treeEdgeEquiv T hT j).val.out.1) ((treeEdgeEquiv T hT j).val.out.2) := by
  apply coefficient_ext_total
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib]
    rw [show (∑ i,treeParam T hT x i)=1 from sum_barycentricParam _,
      show (∑ i,treeParam T hT y i)=1 from sum_barycentricParam _]
    simp only [sub_self,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,sum_edgeVector,mul_zero,Finset.sum_const_zero]
  · intro i
    simp only [treeParam,barycentricParam,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ j, realTreeIncidence T hT i j * x.ofLp j) -
      (∑ j, realTreeIncidence T hT i j * y.ofLp j) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hc : realTreeIncidence T hT i j = edgeVector
        ((treeEdgeEquiv T hT j).val.out.1) ((treeEdgeEquiv T hT j).val.out.2) i.succ := by
      simp [realTreeIncidence,treeIncidence,rootCoordinate,edgeVector,Pi.single_apply]
    rw [hc]
    ring
lemma treeCoordinates_edgeVector (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (j : Fin n) :
    treeCoordinates T hT (edgeVector ((treeEdgeEquiv T hT j).val.out.1)
      ((treeEdgeEquiv T hT j).val.out.2)) = WithLp.toLp 2 (Pi.single j 1) := by
  have hh := treeParam_difference T hT (WithLp.toLp 2 (Pi.single j 1)) 0
  have hh' : treeParam T hT (WithLp.toLp 2 (Pi.single j 1)) - treeParam T hT 0 =
      edgeVector ((treeEdgeEquiv T hT j).val.out.1) ((treeEdgeEquiv T hT j).val.out.2) := by
    simpa only [WithLp.ofLp_zero,Pi.zero_apply,sub_zero,Pi.single_apply,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hh
  rw [← hh',map_sub,treeCoordinates_treeParam,treeCoordinates_treeParam,sub_zero]
def treeEdgePermutation (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
    (e : T ≃g U) : Equiv.Perm (Fin n) :=
  (treeEdgeEquiv T hT).trans (e.mapEdgeSet.trans (treeEdgeEquiv U hU).symm)
lemma mapped_treeEdge_out (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
    (e : T ≃g U) (j : Fin n) :
    (e ((treeEdgeEquiv T hT j).val.out.1) =
      (treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.1 ∧
     e ((treeEdgeEquiv T hT j).val.out.2) =
      (treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.2) ∨
    (e ((treeEdgeEquiv T hT j).val.out.1) =
      (treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.2 ∧
     e ((treeEdgeEquiv T hT j).val.out.2) =
      (treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.1) := by
  apply Sym2.eq_iff.mp
  have ho : s((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.1,
      (treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.2) =
      (treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val :=
    (treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out_eq
  rw [ho]
  have h : treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j) =
      e.mapEdgeSet (treeEdgeEquiv T hT j) := by simp [treeEdgePermutation]
  rw [h]
  change s(e ((treeEdgeEquiv T hT j).val.out.1),e ((treeEdgeEquiv T hT j).val.out.2)) =
    Sym2.map e ((treeEdgeEquiv T hT j).val)
  have ho' : s((treeEdgeEquiv T hT j).val.out.1,(treeEdgeEquiv T hT j).val.out.2) =
      (treeEdgeEquiv T hT j).val := (treeEdgeEquiv T hT j).val.out_eq
  exact congrArg (Sym2.map e) ho'
lemma exists_treeEdge_signs (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
    (e : T ≃g U) : ∃ ε : Fin n → ℝ, (∀ j, ε j ^ 2 = 1) ∧ ∀ j,
      relabelCoefficients e.toEquiv (edgeVector ((treeEdgeEquiv T hT j).val.out.1)
        ((treeEdgeEquiv T hT j).val.out.2)) = ε j •
      edgeVector ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.1)
        ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.2) := by
  classical
  have hh : ∀ j : Fin n, ∃ a : ℝ, a^2=1 ∧
      relabelCoefficients e.toEquiv (edgeVector ((treeEdgeEquiv T hT j).val.out.1)
        ((treeEdgeEquiv T hT j).val.out.2)) = a •
      edgeVector ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.1)
        ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.2) := by
    intro j
    rw [relabel_edgeVector]
    change ∃ a : ℝ, a^2=1 ∧ edgeVector (e ((treeEdgeEquiv T hT j).val.out.1))
        (e ((treeEdgeEquiv T hT j).val.out.2)) = a •
      edgeVector ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.1)
        ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.2)
    rcases mapped_treeEdge_out T U hT hU e j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · refine ⟨1,by norm_num,?_⟩
      simpa only [one_smul] using congrArg₂ edgeVector h₁ h₂
    · refine ⟨-1,by norm_num,?_⟩
      rw [h₁,h₂]
      simp [edgeVector]
  choose ε hε he using hh
  exact ⟨ε,hε,he⟩
def signedEdgeMap (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun j => ε (π.symm j) * x.ofLp (π.symm j))
  map_add' x y := by ext j; simp [mul_add]
  map_smul' a x := by ext j; simp [mul_left_comm]
lemma signedEdgeMap_isometry (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
    (hε : ∀ j, ε j ^ 2 = 1) : Isometry (signedEdgeMap π ε) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  have hsq : ‖signedEdgeMap π ε x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    change (∑ j, (ε (π.symm j) * x.ofLp (π.symm j)) ^ 2) = ∑ j,x.ofLp j ^ 2
    simp_rw [mul_pow,hε,one_mul]
    exact π.symm.sum_comp (fun j : Fin n => x.ofLp j ^ 2)
  nlinarith [norm_nonneg (signedEdgeMap π ε x),norm_nonneg x]
lemma signedEdgeMap_sum (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : signedEdgeMap π ε x =
      ∑ j, (x.ofLp j * ε j) • WithLp.toLp 2 (Pi.single (π j) 1) := by
  ext k
  change ε (π.symm k) * x.ofLp (π.symm k) =
    (∑ j, (x.ofLp j * ε j) • (WithLp.toLp 2 (Pi.single (π j) 1) : EuclideanSpace ℝ (Fin n))).ofLp k
  simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply]
  rw [Finset.sum_eq_single (π.symm k)]
  · simp [mul_comm]
  · intro j _ hj
    have hne : k ≠ π j := fun he => hj (by simpa using congrArg π.symm he.symm)
    simp [hne]
  · simp
lemma treeTransition_sub (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
    (e : T ≃g U) (ε : Fin n → ℝ)
    (he : ∀ j, relabelCoefficients e.toEquiv
      (edgeVector ((treeEdgeEquiv T hT j).val.out.1) ((treeEdgeEquiv T hT j).val.out.2)) =
      ε j • edgeVector ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.1)
        ((treeEdgeEquiv U hU (treeEdgePermutation T U hT hU e j)).val.out.2))
    (x y : EuclideanSpace ℝ (Fin n)) :
    treeCoordinates U hU (relabelCoefficients e.toEquiv (treeParam T hT x)) -
      treeCoordinates U hU (relabelCoefficients e.toEquiv (treeParam T hT y)) =
        signedEdgeMap (treeEdgePermutation T U hT hU e) ε (x-y) := by
  rw [← map_sub,← map_sub,treeParam_difference]
  simp_rw [map_sum,map_smul,he,map_smul,treeCoordinates_edgeVector,smul_smul]
  rw [signedEdgeMap_sum]
  rfl
lemma treeTransition_isometry (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
    (e : T ≃g U) : Isometry (fun x =>
      treeCoordinates U hU (relabelCoefficients e.toEquiv (treeParam T hT x))) := by
  obtain ⟨ε,hε,he⟩ := exists_treeEdge_signs T U hT hU e
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,treeTransition_sub T U hT hU e ε he,map_sub,← dist_eq_norm]
  exact (signedEdgeMap_isometry _ ε hε).dist_eq x y
lemma treeArea_relabel (T U : SimpleGraph (Fin (n+1))) (hT : T.IsTree) (hU : U.IsTree)
    (e : T ≃g U) (j : ℕ) (Q : Set (Fin (n+1) → ℝ))
    (hQ : Q ⊆ {p | ∑ i,p i=1}) :
    treeArea U hU j (relabelCoefficients e.toEquiv '' Q) = treeArea T hT j Q := by
  have hQ' : relabelCoefficients e.toEquiv '' Q ⊆ {p | ∑ i,p i=1} := by
    rintro _ ⟨p,hp,rfl⟩
    simpa only [Set.mem_ofPred_eq,sum_relabelCoefficients] using hQ hp
  unfold treeArea
  rw [treeParam_preimage_eq_image U hU _ hQ']
  have hset : treeCoordinates U hU '' (relabelCoefficients e.toEquiv '' Q) =
      (fun x => treeCoordinates U hU (relabelCoefficients e.toEquiv (treeParam T hT x))) ''
        (treeParam T hT ⁻¹' Q) := by
    ext z
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      refine ⟨treeCoordinates T hT p,?_,?_⟩
      · simpa only [Set.mem_preimage,treeParam_treeCoordinates T hT p (hQ hp)] using hp
      · change treeCoordinates U hU (relabelCoefficients e.toEquiv (treeParam T hT (treeCoordinates T hT p))) = _
        rw [treeParam_treeCoordinates T hT p (hQ hp)]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨treeParam T hT x,hx,rfl⟩,rfl⟩
  rw [hset]
  exact (treeTransition_isometry T U hT hU e).euclideanHausdorffMeasure_image _
end
open MeasureTheory Set Finset
open scoped ENNReal
variable {n : ℕ}
def spanningTreeRelabel (Γ : SimpleGraph (Fin (n+1))) (e : Equiv.Perm (Fin (n+1))) :
    SpanningTree Γ ≃ SpanningTree (e.simpleGraph Γ) :=
  Equiv.subtypeEquiv e.simpleGraph (fun T => by
    constructor
    · rintro ⟨hle,ht⟩
      exact ⟨fun _ _ h => hle h, ((SimpleGraph.Iso.comap e.symm T).isTree_iff).mpr ht⟩
    · rintro ⟨hle,ht⟩
      refine ⟨?_,((SimpleGraph.Iso.comap e.symm T).isTree_iff).mp ht⟩
      intro v w hvw
      have h := hle (show (e.simpleGraph T).Adj (e v) (e w) by simpa using hvw)
      simpa using h)
lemma simplexArea_relabel (Γ : SimpleGraph (Fin (n+1)))
    (e : Equiv.Perm (Fin (n+1))) (j : ℕ) (Q : Set (Fin (n+1) → ℝ))
    (hQ : Q ⊆ {p | ∑ i,p i=1}) :
    simplexArea (e.simpleGraph Γ) j (relabelCoefficients e '' Q) = simplexArea Γ j Q := by
  unfold simplexArea
  rw [← Fintype.card_congr (spanningTreeRelabel Γ e)]
  congr 1
  rw [← (spanningTreeRelabel Γ e).sum_comp]
  apply Finset.sum_congr rfl
  intro T _
  exact treeArea_relabel T.val (e.simpleGraph T.val) T.property.2
    (spanningTreeRelabel Γ e T).property.2 (SimpleGraph.Iso.comap e.symm T.val).symm j Q hQ
end BassTrace.Sparse
end
end OAI
end Mod_SimplexMeasures

section Mod_OrbitAreas
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical
variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
lemma finsuppRelabel_single (e : Y ≃ Z) (y : Y) :
    Finsupp.domLCongr (R := ℝ) e (Finsupp.single y (1 : ℝ)) = Finsupp.single (e y) 1 := by
  ext z
  change (Finsupp.single y (1 : ℝ)) (e.symm z) = (Finsupp.single (e y) 1) z
  simp only [Finsupp.single_apply]
  have hh : y=e.symm z ↔ e y=z := ⟨fun h => by rw [h,Equiv.apply_symm_apply],
    fun h => by rw [←h,Equiv.symm_apply_apply]⟩
  simp [hh]
lemma simplexVertices_relabel (e : Y ≃ Z) (s : Finset Y) :
    (simplexVertices (s.map e.toEmbedding) : Set (Z →₀ ℝ)) =
      Finsupp.domLCongr (R := ℝ) e '' (simplexVertices s : Set (Y →₀ ℝ)) := by
  simp only [simplexVertices,Finset.coe_image,Finset.coe_map,Set.image_image]
  congr 1
  funext y
  exact (finsuppRelabel_single e y).symm
lemma sourceInterior_relabel (e : Y ≃ Z) (s : Finset Y) :
    sourceInterior (s.map e.toEmbedding) = Finsupp.domLCongr (R := ℝ) e '' sourceInterior s := by
  unfold sourceInterior
  rw [simplexVertices_relabel]
  have hh : convexHull ℝ (Finsupp.domLCongr (R := ℝ) e '' (simplexVertices s : Set (Y →₀ ℝ))) =
      (finsuppRelabelIsometry e).toAffineIsometryEquiv.toAffineIsometry ''
        convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)) :=
    ((Finsupp.domLCongr (R := ℝ) e).toLinearMap.image_convexHull _).symm
  rw [hh]
  exact (finsuppRelabelIsometry e).toAffineIsometryEquiv.toAffineIsometry.intrinsicInterior_image _
def simplexPermutation {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1) :
    Equiv.Perm (Fin (n+1)) :=
  ((simplexEnumeration s hs).trans (Finset.equivMap e.toEmbedding s)).trans
    (simplexEnumeration (s.map e.toEmbedding) (by simpa using hs)).symm
omit [DecidableEq Y] [DecidableEq Z] in
lemma simplexEnumeration_permutation {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
    (i : Fin (n+1)) :
    (simplexEnumeration (s.map e.toEmbedding) (by simpa using hs)
      (simplexPermutation e s hs i)).val = e (simplexEnumeration s hs i).val := by
  simp [simplexPermutation]
omit [DecidableEq Y] [DecidableEq Z] in
lemma simplexCoordinates_relabel {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
    (p : Y →₀ ℝ) :
    simplexCoordinates (s.map e.toEmbedding) (by simpa using hs) (Finsupp.domLCongr (R := ℝ) e p) =
      relabelCoefficients (simplexPermutation e s hs) (simplexCoordinates s hs p) := by
  ext j
  obtain ⟨i,rfl⟩ := (simplexPermutation e s hs).surjective j
  change p (e.symm (simplexEnumeration (s.map e.toEmbedding) _ (simplexPermutation e s hs i)).val) =
    p (simplexEnumeration s hs ((simplexPermutation e s hs).symm (simplexPermutation e s hs i))).val
  rw [simplexEnumeration_permutation,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
omit [DecidableEq Y] [DecidableEq Z] in
lemma simplexGraph_relabel {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
    (Γ : SimpleGraph Y) (Δ : SimpleGraph Z)
    (he : ∀ u v,Δ.Adj (e u) (e v) ↔ Γ.Adj u v) :
    simplexGraph Δ (s.map e.toEmbedding) (by simpa using hs) =
      (simplexPermutation e s hs).simpleGraph (simplexGraph Γ s hs) := by
  ext a b
  obtain ⟨u,rfl⟩ := (simplexPermutation e s hs).surjective a
  obtain ⟨v,rfl⟩ := (simplexPermutation e s hs).surjective b
  change Δ.Adj (simplexEnumeration (s.map e.toEmbedding) _ (simplexPermutation e s hs u)).val
    (simplexEnumeration (s.map e.toEmbedding) _ (simplexPermutation e s hs v)).val ↔
    Γ.Adj (simplexEnumeration s hs ((simplexPermutation e s hs).symm (simplexPermutation e s hs u))).val
      (simplexEnumeration s hs ((simplexPermutation e s hs).symm (simplexPermutation e s hs v))).val
  rw [simplexEnumeration_permutation,simplexEnumeration_permutation,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact he _ _
omit [DecidableEq Z] in
lemma originalSimplexArea_relabel {n : ℕ} (e : Y ≃ Z) (s : Finset Y) (hs : s.card=n+1)
    (Γ : SimpleGraph Y) (Δ : SimpleGraph Z)
    (he : ∀ u v,Δ.Adj (e u) (e v) ↔ Γ.Adj u v) (j : ℕ)
    (Q : Set (Y →₀ ℝ)) (hQ : Q⊆convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) :
    simplexArea (simplexGraph Δ (s.map e.toEmbedding) (by simpa using hs)) j
      (simplexCoordinates (s.map e.toEmbedding) (by simpa using hs) '' (Finsupp.domLCongr (R := ℝ) e '' Q)) =
      simplexArea (simplexGraph Γ s hs) j (simplexCoordinates s hs '' Q) := by
  rw [simplexGraph_relabel e s hs Γ Δ he,Set.image_image]
  have hi : (fun p => simplexCoordinates (s.map e.toEmbedding) (by simpa using hs)
      (Finsupp.domLCongr (R := ℝ) e p)) =
      (fun p => relabelCoefficients (simplexPermutation e s hs) (simplexCoordinates s hs p)) :=
    funext (simplexCoordinates_relabel e s hs)
  rw [hi,← Set.image_image]
  apply simplexArea_relabel
  rintro _ ⟨p,hp,rfl⟩
  exact simplexCoordinates_sum s hs (hQ hp)
end
open Finset Set
open scoped Pointwise Classical
variable {H Y : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (K : PreAbstractSimplicialComplex Y) (n : ℕ)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
lemma smul_finset_eq_map (h : H) (s : Finset Y) :
    h • s=s.map (MulAction.toPerm h).toEmbedding := by
  ext y
  simp only [Finset.mem_smul_finset,Finset.mem_map]
  rfl
abbrev sourceTopAction : MulAction H (SourceTop K n) where
  smul h σ := ⟨h • σ.val,by rw [smul_finset_eq_map]; exact hact h σ.val σ.property.1,
    by simpa only [Finset.card_smul_finset] using σ.property.2⟩
  one_smul σ := Subtype.ext (one_smul H σ.val)
  mul_smul h k σ := Subtype.ext (mul_smul h k σ.val)
lemma sourceTop_stabilizer_eq (σ : SourceTop K n) :
    letI := sourceTopAction K n hact
    MulAction.stabilizer H σ=MulAction.stabilizer H σ.val := by
  let := sourceTopAction K n hact
  ext h
  change (h • σ=σ) ↔ h • σ.val=σ.val
  exact ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩
lemma finite_sourceTop_stabilizer [IsCancelSMul H Y] (σ : SourceTop K n) :
    letI := sourceTopAction K n hact
    Finite (MulAction.stabilizer H σ) := by
  let := sourceTopAction K n hact
  rw [sourceTop_stabilizer_eq K n hact]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [σ.property.2]; omega : 0<σ.val.card)
  let f : MulAction.stabilizer H σ.val → σ.val := fun h => ⟨h.val • v,by
    have hh := Finset.smul_mem_smul_finset (a := h.val) hv
    rw [h.property] at hh
    exact hh⟩
  apply Finite.of_injective f
  intro h k he
  exact Subtype.ext (IsCancelSMul.right_cancel h.val k.val v (congrArg Subtype.val he))
end Sparse
namespace Sparse.OrbitAreas
section
open scoped BigOperators Pointwise ENNReal
variable {H T : Type*} [Group H] [MulAction H T]
def representative (a : T) (b : MulAction.orbit H a) : H := b.property.choose
@[simp] lemma representative_smul (a : T) (b : MulAction.orbit H a) :
    representative a b • a = b.val := b.property.choose_spec
def orbitTimesStabilizer (a : T) : MulAction.orbit H a × MulAction.stabilizer H a ≃ H where
  toFun p := representative a p.1 * p.2.val
  invFun h := (⟨h • a,⟨h,rfl⟩⟩,⟨(representative a ⟨h • a,⟨h,rfl⟩⟩)⁻¹*h,by
    rw [MulAction.mem_stabilizer_iff,mul_smul]
    exact (eq_inv_smul_iff.mpr (representative_smul a ⟨h • a,⟨h,rfl⟩⟩)).symm⟩)
  left_inv p := by
    have he : (representative a p.1 * p.2.val) • a = p.1.val := by
      rw [mul_smul, p.2.property,representative_smul]
    apply Prod.ext
    · exact Subtype.ext he
    · apply Subtype.ext
      dsimp
      have hb : (⟨(representative a p.1 * p.2.val) • a,
          ⟨representative a p.1 * p.2.val,rfl⟩⟩ : MulAction.orbit H a) = p.1 := Subtype.ext he
      rw [hb,inv_mul_cancel_left]
  right_inv h := by simp
@[simp] lemma orbitTimesStabilizer_smul (a : T)
    (p : MulAction.orbit H a × MulAction.stabilizer H a) :
    orbitTimesStabilizer a p • a = p.1.val := by
  change (representative a p.1 * p.2.val) • a = _
  rw [mul_smul,p.2.property,representative_smul]
lemma sum_orbit_multiplicity (a : T) [Finite (MulAction.stabilizer H a)]
    (f : T → ℝ≥0∞) :
    (∑' h : H, f (h • a)) =
      (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞) *
        ∑' b : MulAction.orbit H a, f b.val := by
  let := Fintype.ofFinite (MulAction.stabilizer H a)
  rw [← (orbitTimesStabilizer (H := H) a).tsum_eq (fun h => f (h • a))]
  simp only [orbitTimesStabilizer_smul]
  rw [ENNReal.tsum_prod (f := fun (b : MulAction.orbit H a) (_ : MulAction.stabilizer H a) => f b.val)]
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left,Nat.card_eq_fintype_card]
lemma normalized_orbit_sum (a : T) [Finite (MulAction.stabilizer H a)]
    (f : T → ℝ≥0∞) :
    (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞)⁻¹ * (∑' h : H, f (h • a)) =
      ∑' b : MulAction.orbit H a, f b.val := by
  rw [sum_orbit_multiplicity,← mul_assoc]
  have hn : Nat.card (MulAction.stabilizer H a) ≠ 0 := Nat.card_pos.ne'
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hn) (by simp),one_mul]
lemma normalized_inverse_orbit_sum (a : T) [Finite (MulAction.stabilizer H a)]
    (f : T → ℝ≥0∞) :
    (Nat.card (MulAction.stabilizer H a) : ℝ≥0∞)⁻¹ * (∑' h : H, f (h⁻¹ • a)) =
      ∑' b : MulAction.orbit H a, f b.val := by
  have he : (∑' h : H, f (h⁻¹ • a)) = ∑' h : H, f (h • a) :=
    (Equiv.inv H).tsum_eq (fun h => f (h • a))
  rw [he]
  exact normalized_orbit_sum a f
lemma normalized_all_orbits (f : T → ℝ≥0∞)
    [∀ a : T, Finite (MulAction.stabilizer H a)] :
    (∑' o : MulAction.orbitRel.Quotient H T,
      (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
        ∑' h : H, f (h⁻¹ • o.out)) = ∑' a : T, f a := by
  simp only [normalized_inverse_orbit_sum]
  rw [← ENNReal.tsum_sigma]
  exact (MulAction.selfEquivSigmaOrbits H T).symm.tsum_eq f
lemma finite_finset_stabilizer {Y : Type*} [MulAction H Y] [IsCancelSMul H Y]
    [DecidableEq Y] (s : Finset Y) (hs : s.Nonempty) :
    Finite (MulAction.stabilizer H s) := by
  obtain ⟨v,hv⟩ := hs
  let f : MulAction.stabilizer H s → s := fun h => ⟨h.val • v,by
    have hh := Finset.smul_mem_smul_finset (a := h.val) hv
    rw [h.property] at hh
    exact hh⟩
  apply Finite.of_injective f
  intro h k he
  apply Subtype.ext
  exact IsCancelSMul.right_cancel h.val k.val v (congrArg Subtype.val he)
end
section
open MeasureTheory Set
open scoped ENNReal
variable {H T X : Type*} [Group H] [MulAction H T] [MulAction H X]
  [Countable H] [Countable T] [MeasurableSpace X]
def orbitActivated (B : Set X) (f : T → X → ℝ≥0∞) (a : T) (h : H) (x : X) : ℝ≥0∞ :=
  B.indicator (f (h⁻¹ • a)) (h⁻¹ • x)
omit [Countable H] [Countable T] in
lemma measurable_orbitActivated (μ : Measure X)
    (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
    (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
    (hf : ∀ a,Measurable (f a)) (a : T) (h : H) :
    Measurable (orbitActivated B f a h) :=
  ((hf (h⁻¹ • a)).indicator hB).comp (hμ h⁻¹).measurable
omit [Countable H] [Countable T] in
lemma integral_orbitActivated (μ : Measure X)
    (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
    (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
    (hf : ∀ a,Measurable (f a)) (a : T) (h : H) :
    (∫⁻ x,orbitActivated B f a h x ∂μ) = ∫⁻ x in B,f (h⁻¹ • a) x ∂μ := by
  unfold orbitActivated
  rw [(hμ h⁻¹).lintegral_comp ((hf _).indicator hB), lintegral_indicator hB]
lemma normalized_activated_integral (μ : Measure X)
    (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
    (B : Set X) (hB : MeasurableSet B) (f : T → X → ℝ≥0∞)
    (hf : ∀ a,Measurable (f a))
    [∀ a : T, Finite (MulAction.stabilizer H a)] :
    (∑' o : MulAction.orbitRel.Quotient H T,
      (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
        ∫⁻ x,∑' h : H,orbitActivated B f o.out h x ∂μ) =
      ∫⁻ x in B,∑' a : T,f a x ∂μ := by
  calc
    _ = ∑' o : MulAction.orbitRel.Quotient H T,
      (Nat.card (MulAction.stabilizer H o.out) : ℝ≥0∞)⁻¹ *
        ∑' h : H,∫⁻ x in B,f (h⁻¹ • o.out) x ∂μ := by
          apply tsum_congr
          intro o
          congr 1
          rw [lintegral_tsum (fun h => (measurable_orbitActivated μ hμ B hB f hf o.out h).aemeasurable)]
          exact tsum_congr (fun h => integral_orbitActivated μ hμ B hB f hf o.out h)
    _ = ∑' a : T,∫⁻ x in B,f a x ∂μ := normalized_all_orbits (fun a => ∫⁻ x in B,f a x ∂μ)
    _ = _ := (lintegral_tsum (fun a => (hf a).aemeasurable)).symm
end
open Set Finset MeasureTheory
open scoped Pointwise ENNReal Classical
variable {H T : Type*} [Group H] [MulAction H T]
lemma finite_orbit_quotient (F : Finset T)
    (hF : ∀ a : T, ∃ b∈F, ∃ h : H,h • b=a) :
    Finite (MulAction.orbitRel.Quotient H T) := by
  let f : F → MulAction.orbitRel.Quotient H T := fun b => Quotient.mk'' b.val
  apply Finite.of_surjective f
  intro o
  obtain ⟨b,hb,h,he⟩ := hF o.out
  refine ⟨⟨b,hb⟩,?_⟩
  change Quotient.mk'' b=o
  rw [←Quotient.out_eq o]
  apply Quotient.sound
  exact ⟨h⁻¹,(eq_inv_smul_iff.mpr he).symm⟩
variable [Finite (MulAction.orbitRel.Quotient H T)]
def orbitReps : Finset T :=
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient H T)
  (Finset.univ : Finset (MulAction.orbitRel.Quotient H T)).image Quotient.out
lemma sum_orbitReps (f : T → ℝ≥0∞) :
    (∑ a∈orbitReps (H := H) (T := T), f a) =
      ∑' o : MulAction.orbitRel.Quotient H T,f o.out := by
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient H T)
  rw [tsum_fintype]
  exact Finset.sum_image (fun a _ b _ h => Quotient.out_injective h)
lemma orbitReps_complete (a : T) :
    ∃ b∈orbitReps (H := H) (T := T), ∃ h : H,h • b=a := by
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient H T)
  let o : MulAction.orbitRel.Quotient H T := Quotient.mk'' a
  refine ⟨o.out,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩
  · have hh : (Quotient.mk'' o.out : MulAction.orbitRel.Quotient H T)=Quotient.mk'' a :=
      Quotient.out_eq o
    obtain ⟨h,he⟩ := Quotient.exact hh
    exact ⟨h⁻¹,(eq_inv_smul_iff.mpr he).symm⟩
end Sparse.OrbitAreas
end BassTrace
end
end OAI
end Mod_OrbitAreas

section Mod_AreaSurgery
namespace OAI
noncomputable section
namespace BassTrace.Sparse
section
open MeasureTheory Set Finset
open scoped ENNReal
lemma measure_surgery_countable_gain {E A : Type*} [MeasurableSpace E] [Countable A]
    (μ : Measure E) (P Z : Set E) (U S : A → Set E)
    (hU : ∀ a,MeasurableSet (U a))
    (hd : Pairwise (fun a b => Disjoint (U a) (U b))) :
    μ ((Z \ ⋃ a,U a) ∪ (P ∩ ⋃ a,S a)) + ∑' a,μ (Z ∩ U a) ≤
      μ Z + ∑' a,μ (P ∩ S a) := by
  have hc : μ (Z ∩ ⋃ a,U a)=∑' a,μ (Z∩U a) := by
    calc
      μ (Z ∩ ⋃ a,U a) = (μ.restrict Z) (⋃ a,U a) := by
        rw [Measure.restrict_apply (MeasurableSet.iUnion hU),Set.inter_comm]
      _ = ∑' a,(μ.restrict Z) (U a) := measure_iUnion hd hU
      _ = _ := by
        apply tsum_congr
        intro a
        rw [Measure.restrict_apply (hU a),Set.inter_comm]
  rw [← hc]
  apply (measure_surgery_gain μ P Z _ _ (MeasurableSet.iUnion hU)).trans
  apply add_le_add_right
  rw [Set.inter_iUnion]
  exact measure_iUnion_le _
lemma countable_ball_area_jumps {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (Z : Set E) {f : E → ℝ} (hf : Measurable f) :
    {t : ℝ | μ (Z ∩ {p | f p≤t}) ≠ μ (Z ∩ {p | f p<t})}.Countable := by
  have hh := countable_meas_le_ne_meas_lt (μ.restrict Z) (fun p => (-f p : ℝ))
  have hsub : {t : ℝ | μ (Z ∩ {p | f p≤t}) ≠ μ (Z ∩ {p | f p<t})} ⊆
      Neg.neg ⁻¹' {t : ℝ | (μ.restrict Z) {p | t≤ -f p} ≠
        (μ.restrict Z) {p | t < -f p}} := by
    intro t ht
    change μ (Z ∩ {p | f p≤t}) ≠ μ (Z ∩ {p | f p<t}) at ht
    change (μ.restrict Z) {p | -t≤ -f p} ≠ (μ.restrict Z) {p | -t < -f p}
    simpa only [neg_le_neg_iff,neg_lt_neg_iff,
      Measure.restrict_apply (measurableSet_le hf measurable_const),
      Measure.restrict_apply (measurableSet_lt hf measurable_const),Set.inter_comm] using ht
  exact (hh.preimage neg_injective).mono hsub
lemma nearMinimum_local_comparison {I I' M N ε : ℝ≥0∞}
    (hI : I<∞) (hmin : I≤I'+ε) (hgain : I'+M≤I+N) : M≤N+ε := by
  have hh : I+M≤I+(N+ε) := by
    calc
      I+M ≤ (I'+ε)+M := add_le_add_left hmin M
      _ = (I'+M)+ε := by ac_rfl
      _ ≤ (I+N)+ε := add_le_add_left hgain ε
      _ = I+(N+ε) := by ac_rfl
  exact (ENNReal.add_le_add_iff_left hI.ne).mp hh
lemma normalized_integrated_gain {X T : Type*} [MeasurableSpace X]
    (μ : Measure X) (reps : Finset T) (w : T → ℝ≥0∞)
    (old new removed inserted : T → X → ℝ≥0∞)
    (hnew : ∀ σ∈reps,Measurable (new σ))
    (hold : ∀ σ∈reps,Measurable (old σ))
    (hgain : ∀ σ∈reps, ∀ x,new σ x+removed σ x≤old σ x+inserted σ x) :
    (∑ σ∈reps,w σ*∫⁻ x,new σ x ∂μ) + (∑ σ∈reps,w σ*∫⁻ x,removed σ x ∂μ) ≤
      (∑ σ∈reps,w σ*∫⁻ x,old σ x ∂μ) + (∑ σ∈reps,w σ*∫⁻ x,inserted σ x ∂μ) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ hσ
  rw [← mul_add,← mul_add]
  apply mul_le_mul_right
  rw [← lintegral_add_left (hnew σ hσ) _, ← lintegral_add_left (hold σ hσ) _]
  exact lintegral_mono (hgain σ hσ)
lemma ennreal_nearMinimum_of_real {I I' : ℝ≥0∞} {ε : ℝ}
    (hI : I≠∞) (hI' : I'≠∞) (hε : 0≤ε) (hmin : I.toReal≤I'.toReal+ε) :
    I≤I'+ENNReal.ofReal ε := by
  apply (ENNReal.toReal_le_toReal hI (ENNReal.add_ne_top.mpr ⟨hI',ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add hI' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
  exact hmin
end
open Finset Set MeasureTheory
open scoped Pointwise Classical BassTrace.Sparse ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
omit hact in
lemma markedPair_image (Q : OrbitForms.MarkedPair (H := H) (X := X)
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (h : H) (x : X) :
    Q.P.val (h • x)=OrbitForms.push h '' Q.P.val x := by
  apply Set.Subset.antisymm
  · intro p hp
    refine ⟨OrbitForms.push h⁻¹ p,?_,?_⟩
    · simpa only [inv_smul_smul] using Q.markedEquivariant h⁻¹ (h • x) p hp
    · simpa only [inv_inv] using OrbitForms.push_inv_push h⁻¹ p
  · rintro _ ⟨p,hp,rfl⟩
    exact Q.markedEquivariant h x p hp
def localOriginalArea (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (x : X) : ℝ≥0∞ :=
  simplexArea (simplexGraph Γ σ.val σ.property.2) j
    (simplexCoordinates σ.val σ.property.2 '' (Q.P.val x ∩ (sourceInterior σ.val ∩ W)))
omit hact in
lemma localOriginalArea_locallyConstant (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (W : Set (Y →₀ ℝ)) :
    IsLocallyConstant (localOriginalArea Γ Q σ j W) :=
  Q.P.localArea_locallyConstant _ _ (simplexVertices σ.val) ⟨σ.val,σ.property.1,rfl⟩
    _ (Set.inter_subset_left.trans intrinsicInterior_subset) j
include hact in
lemma localOriginalArea_covariant (Γ : SimpleGraph Y)
    (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (h : H) (x : X) :
    localOriginalArea Γ Q (h • σ) j (OrbitForms.push h '' W) (h • x) =
      localOriginalArea Γ Q σ j W x := by
  have hi : sourceInterior (h • σ).val=OrbitForms.push h '' sourceInterior σ.val := by
    change sourceInterior (h • σ.val)=_
    rw [smul_finset_eq_map]
    exact sourceInterior_relabel (MulAction.toPerm h) σ.val
  have he : Q.P.val (h • x) ∩ (sourceInterior (h • σ).val ∩ OrbitForms.push h '' W) =
      OrbitForms.push h '' (Q.P.val x ∩ (sourceInterior σ.val ∩ W)) := by
    rw [markedPair_image Q h x,hi,Set.image_inter (OrbitForms.push h).injective,
      Set.image_inter (OrbitForms.push h).injective]
  unfold localOriginalArea
  rw [he]
  change simplexArea (simplexGraph Γ (h • σ.val) _) j
    (simplexCoordinates (h • σ.val) _ ''
      (OrbitForms.push h '' (Q.P.val x ∩ (sourceInterior σ.val ∩ W)))) = _
  simpa only [← smul_finset_eq_map,OrbitForms.push] using originalSimplexArea_relabel (MulAction.toPerm h) σ.val σ.property.2 Γ Γ
    (hΓ h) j _ (fun _ hp => intrinsicInterior_subset hp.2.1)
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
omit hact in
lemma localOriginalArea_eq_measure (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (W : Set (Y →₀ ℝ)) (x : X) :
    localOriginalArea Γ Q σ j W x =
      originalAreaMeasure (simplexGraph Γ σ.val σ.property.2) σ.val σ.property.2 j
        ((Q.P.val x ∩ sourceInterior σ.val) ∩ W) := by
  rw [originalAreaMeasure_apply _ _ _ _ _
    (fun p hp => support_of_mem_sourceInterior σ.val hp.1.2),Set.inter_assoc]
  rfl
omit hact in
lemma localOriginalArea_empty (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (x : X) :
    localOriginalArea Γ Q σ j ∅ x=0 := by
  rw [localOriginalArea_eq_measure]
  simp
def activeWindow (B : Set X) (W : Set (Y →₀ ℝ)) (h : H) (x : X) : Set (Y →₀ ℝ) :=
  if h⁻¹ • x∈B then OrbitForms.push h '' W else ∅
include hact in
lemma active_area_eq_orbitActivated (Γ : SimpleGraph Y)
    (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (B : Set X) (W : Set (Y →₀ ℝ)) (h : H) (x : X) :
    localOriginalArea Γ Q σ j (activeWindow B W h x) x =
      OrbitAreas.orbitActivated B (fun σ x => localOriginalArea Γ Q σ j W x) σ h x := by
  by_cases hx : h⁻¹ • x∈B
  · simp only [activeWindow,hx,if_pos,OrbitAreas.orbitActivated,Set.indicator_of_mem hx]
    simpa only [smul_inv_smul] using
      localOriginalArea_covariant Γ hΓ Q (h⁻¹ • σ) j W h (h⁻¹ • x)
  · simp only [activeWindow,hx,OrbitAreas.orbitActivated,Set.indicator_of_notMem hx]
    exact localOriginalArea_empty Γ Q σ j x
omit hact in
lemma localArea_surgery_countable_gain [Countable H] (Γ : SimpleGraph Y)
    (P Z Z' : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (B : Set X) (U S : Set (Y →₀ ℝ)) (x : X)
    (hU : ∀ h : H, @MeasurableSet _ (borel (Y →₀ ℝ)) (activeWindow B U h x))
    (hd : Pairwise (fun h k : H => Disjoint (activeWindow B U h x) (activeWindow B U k x)))
    (hnew : Z'.P.val x = (Z.P.val x \ ⋃ h : H,activeWindow B U h x) ∪
      (P.P.val x ∩ ⋃ h : H,activeWindow B S h x)) :
    originalArea Γ Z' σ j x + ∑' h : H,localOriginalArea Γ Z σ j (activeWindow B U h x) x ≤
      originalArea Γ Z σ j x + ∑' h : H,localOriginalArea Γ P σ j (activeWindow B S h x) x := by
  let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
  simp only [originalArea_eq_measure,localOriginalArea_eq_measure]
  have he : Z'.P.val x ∩ sourceInterior σ.val =
      ((Z.P.val x ∩ sourceInterior σ.val) \ ⋃ h : H,activeWindow B U h x) ∪
      ((P.P.val x ∩ sourceInterior σ.val) ∩ ⋃ h : H,activeWindow B S h x) := by
    rw [hnew]
    ext p
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff]
    tauto
  rw [he]
  exact measure_surgery_countable_gain _ _ _ _ _ hU hd
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [Countable H] [Countable Y] [IsCancelSMul H Y]
  [TopologicalSpace X] [MulAction H X] [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
lemma weighted_activated_originalArea (Γ : SimpleGraph Y)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (μ : Measure X) (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
    (j : ℕ) (B : Set X) (hB : MeasurableSet B) (W : Set (Y →₀ ℝ)) :
    (∑ σ∈OrbitAreas.orbitReps (H := H) (T := SourceTop K n),
      (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹ *
        ∫⁻ x,∑' h : H,OrbitAreas.orbitActivated B
          (fun σ x => localOriginalArea Γ Q σ j W x) σ h x ∂μ) =
      ∫⁻ x in B,∑' σ : SourceTop K n,localOriginalArea Γ Q σ j W x ∂μ := by
  have hs (σ : SourceTop K n) : MulAction.stabilizer H σ.val=MulAction.stabilizer H σ :=
    (sourceTop_stabilizer_eq K n hact.out σ).symm
  simp_rw [hs]
  rw [OrbitAreas.sum_orbitReps]
  exact OrbitAreas.normalized_activated_integral μ hμ B hB _
    (fun σ => (localOriginalArea_locallyConstant Γ Q σ j W).continuous.measurable)
lemma normalizedArea_surgery_gain (Γ : SimpleGraph Y)
    (hΓ : ∀ (h : H) u v,Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v)
    (P Z Z' : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (μ : Measure X) (hμ : ∀ h : H,MeasurePreserving (fun x : X => h • x) μ μ)
    (j : ℕ) (B : Set X) (hB : MeasurableSet B) (U S : Set (Y →₀ ℝ))
    (hU : ∀ (x : X) (h : H), @MeasurableSet _ (borel (Y →₀ ℝ)) (activeWindow B U h x))
    (hd : ∀ x, Pairwise (fun h k : H => Disjoint (activeWindow B U h x) (activeWindow B U k x)))
    (hnew : ∀ x,Z'.P.val x = (Z.P.val x \ ⋃ h : H,activeWindow B U h x) ∪
      (P.P.val x ∩ ⋃ h : H,activeWindow B S h x)) :
    normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) Z' j +
        (∫⁻ x in B,∑' σ : SourceTop K n,localOriginalArea Γ Z σ j U x ∂μ) ≤
      normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) Z j +
        (∫⁻ x in B,∑' σ : SourceTop K n,localOriginalArea Γ P σ j S x ∂μ) := by
  have hg := normalized_integrated_gain μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n))
    (fun σ => (Nat.card (MulAction.stabilizer H σ.val) : ℝ≥0∞)⁻¹)
    (fun σ x => originalArea Γ Z σ j x) (fun σ x => originalArea Γ Z' σ j x)
    (fun σ x => ∑' h : H,OrbitAreas.orbitActivated B
      (fun σ x => localOriginalArea Γ Z σ j U x) σ h x)
    (fun σ x => ∑' h : H,OrbitAreas.orbitActivated B
      (fun σ x => localOriginalArea Γ P σ j S x) σ h x)
    (fun σ _ => (originalArea_locallyConstant Γ Z' σ j).continuous.measurable)
    (fun σ _ => (originalArea_locallyConstant Γ Z σ j).continuous.measurable)
    (fun σ _ x => by
      simp_rw [← active_area_eq_orbitActivated Γ hΓ]
      exact localArea_surgery_countable_gain Γ P Z Z' σ j B U S x (hU x) (hd x) (hnew x))
  rw [weighted_activated_originalArea Γ Z μ hμ j B hB U,
    weighted_activated_originalArea Γ P μ hμ j B hB S] at hg
  exact hg
end BassTrace.Sparse
end
end OAI
end Mod_AreaSurgery

section Mod_AffineCoarea
namespace OAI
namespace BassTrace.Sparse
open MeasureTheory Set
open scoped ENNReal
lemma lintegral_affine_change (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    (∫⁻ t : ℝ, f t) = ENNReal.ofReal |a| * ∫⁻ s : ℝ, f (a * s + c) := by
  calc
    (∫⁻ t : ℝ, f t) = ∫⁻ t : ℝ, f (t + c) :=
      (lintegral_add_right_eq_self f c).symm
    _ = ENNReal.ofReal |a| * ∫⁻ s : ℝ, f (a * s + c) := by
      conv_lhs => rw [← Real.smul_map_volume_mul_left ha]
      have hh : Measurable (fun x : ℝ => f (x + c)) :=
        hf.comp (measurable_id.add_const c)
      rw [lintegral_smul_measure, lintegral_map hh (measurable_const_mul a)]
      rfl
section Product
variable {F : Type*} [MeasurableSpace F] (ν : Measure F) [SFinite ν]
def productSlice (Q : Set (ℝ × F)) (a c t : ℝ) : Set F :=
  {z | ((t - c) / a, z) ∈ Q}
lemma measurable_productSlice {Q : Set (ℝ × F)} (hQ : MeasurableSet Q) (a c : ℝ) :
    Measurable (fun t : ℝ => ν (productSlice Q a c t)) := by
  exact (measurable_measure_prodMk_left hQ).comp ((measurable_id.sub_const c).div_const a)
lemma affine_product_coarea {Q : Set (ℝ × F)} (hQ : MeasurableSet Q)
    {a : ℝ} (ha : 0 < a) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, ν (productSlice Q a c t)) =
      ENNReal.ofReal a * (volume.prod ν)
        (Q ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b}) := by
  classical
  let g : ℝ → ℝ≥0∞ := (Ioo r b).indicator (fun t => ν (productSlice Q a c t))
  have hg : Measurable g := (measurable_productSlice ν hQ a c).indicator measurableSet_Ioo
  have hs : MeasurableSet (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) := by
    exact hQ.inter ((measurableSet_lt measurable_const
      ((measurable_fst.const_mul a).add_const c)).inter
      (measurableSet_lt ((measurable_fst.const_mul a).add_const c) measurable_const))
  rw [← lintegral_indicator measurableSet_Ioo]
  change (∫⁻ t, g t) = _
  rw [lintegral_affine_change g hg (ne_of_gt ha) c, abs_of_pos ha, Measure.prod_apply hs]
  congr 1
  apply lintegral_congr
  intro s
  have he : (a * s + c - c) / a = s := by field_simp; ring
  by_cases h : r < a * s + c ∧ a * s + c < b
  · have hset : Prod.mk s ⁻¹' (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) =
        {z | (s,z) ∈ Q} := by ext z; simp [h]
    have hmem : a * s + c ∈ Ioo r b := h
    simp only [g, Set.indicator_of_mem hmem, productSlice, he, hset]
  · have hset : Prod.mk s ⁻¹' (Q ∩ {p : ℝ × F | r < a * p.1 + c ∧ a * p.1 + c < b}) = ∅ := by
      ext z; simp [h]
    have hmem : a * s + c ∉ Ioo r b := h
    simp only [g, Set.indicator_of_notMem hmem, hset, measure_empty]
lemma affine_product_coarea_le {Q : Set (ℝ × F)} (hQ : MeasurableSet Q)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, ν (productSlice Q a c t)) ≤
      (volume.prod ν) (Q ∩ {p | a * p.1 + c ≤ b}) := by
  rw [affine_product_coarea ν hQ ha]
  calc
    _ ≤ 1 * (volume.prod ν) (Q ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b}) :=
      by
        gcongr
        simpa using ENNReal.ofReal_le_ofReal ha1
    _ ≤ _ := by
      rw [one_mul]
      exact measure_mono (fun p hp => ⟨hp.1, hp.2.2.le⟩)
end Product
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped InnerProductSpace
noncomputable def normalParamIsometry (u : E) (hu : ‖u‖ = 1) :
    WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.toSpanUnitSingleton u hu)
    (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ)).trans
    (ℝ ∙ u).orthogonalDecomposition.symm
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma normalParamIsometry_apply (u : E) (hu : ‖u‖ = 1)
    (p : ℝ × (ℝ ∙ u)ᗮ) :
    normalParamIsometry u hu (WithLp.toLp 2 p) = p.1 • u + (p.2 : E) := by
  simp [normalParamIsometry]
lemma normalParam_measurePreserving (u : E) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun p : ℝ × (ℝ ∙ u)ᗮ => p.1 • u + (p.2 : E))
      (volume.prod volume) volume := by
  have h := (normalParamIsometry u hu).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (ℝ ∙ u)ᗮ)
  convert! h using 1
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma inner_normalParam (u : E) (hu : ‖u‖ = 1) (p : ℝ × (ℝ ∙ u)ᗮ) :
    ⟪u, p.1 • u + (p.2 : E)⟫_ℝ = p.1 := by
  rw [inner_add_right, inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2.property,
    real_inner_self_eq_norm_sq, hu]
  ring
noncomputable def euclideanSliceArea (Q : Set E) (u : E) (a c t : ℝ) : ℝ≥0∞ :=
  volume {z : (ℝ ∙ u)ᗮ | ((t - c) / a) • u + (z : E) ∈ Q}
lemma euclidean_affine_coarea {Q : Set E} (hQ : MeasurableSet Q)
    (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, euclideanSliceArea Q u a c t) =
      ENNReal.ofReal a * volume
        (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) := by
  let φ : ℝ × (ℝ ∙ u)ᗮ → E := fun p => p.1 • u + (p.2 : E)
  have hφ : MeasurePreserving φ (volume.prod volume) volume := normalParam_measurePreserving u hu
  have hset : MeasurableSet
      (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) := by
    have hf : Measurable (fun p => a * ⟪u, p⟫_ℝ + c) := by fun_prop
    exact hQ.inter ((measurableSet_lt measurable_const hf).inter
      (measurableSet_lt hf measurable_const))
  have hpre :
      φ ⁻¹' (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) =
      (φ ⁻¹' Q) ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, φ,
      inner_normalParam u hu p]
  calc
    _ = ENNReal.ofReal a * (volume.prod volume)
        ((φ ⁻¹' Q) ∩ {p | r < a * p.1 + c ∧ a * p.1 + c < b}) :=
      affine_product_coarea volume (hφ.measurable hQ) ha c r b
    _ = _ := by rw [← hpre, hφ.measure_preimage hset.nullMeasurableSet]
lemma euclidean_affine_coarea_le {Q : Set E} (hQ : MeasurableSet Q)
    (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, euclideanSliceArea Q u a c t) ≤
      volume (Q ∩ {p | a * ⟪u, p⟫_ℝ + c ≤ b}) := by
  rw [euclidean_affine_coarea hQ u hu ha]
  calc
    _ ≤ 1 * volume (Q ∩ {p | r < a * ⟪u, p⟫_ℝ + c ∧ a * ⟪u, p⟫_ℝ + c < b}) := by
      gcongr
      simpa using ENNReal.ofReal_le_ofReal ha1
    _ ≤ _ := by
      rw [one_mul]
      exact measure_mono (fun p hp => ⟨hp.1, hp.2.2.le⟩)
end BassTrace.Sparse
end OAI
end Mod_AffineCoarea

section Mod_HausdorffArea
namespace OAI
namespace BassTrace.Sparse
section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma euclideanArea_zero_finset (s : Finset E) :
    μHE[0] (s : Set E) = s.card := by
  rw [Measure.euclideanHausdorffMeasure_zero,← sum_measure_singleton]
  simp
omit [MeasurableSpace E] [BorelSpace E] in
lemma orthogonal_unit_rank (u : E) (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne] at h
  omega
lemma euclideanSliceArea_eq_area (Q : Set E) (u : E) (hu : ‖u‖ = 1)
    {a : ℝ} (ha : a ≠ 0) (c t : ℝ) :
    euclideanSliceArea Q u a c t =
      μHE[Module.finrank ℝ E - 1] (Q ∩ {p | a * ⟪u,p⟫_ℝ + c = t}) := by
  let φ : (ℝ ∙ u)ᗮ → E := fun z => ((t-c)/a) • u + (z : E)
  have hφ : Isometry φ := (isometry_add_left (((t-c)/a) • u)).comp isometry_subtype_coe
  have himage : φ '' {z | φ z ∈ Q} = Q ∩ {p | a * ⟪u,p⟫_ℝ+c=t} := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨hz,?_⟩
      dsimp [φ]
      rw [inner_normalParam u hu (((t-c)/a),z)]
      field_simp
      ring
    · rintro ⟨hp,ht⟩
      change a * ⟪u,p⟫_ℝ+c=t at ht
      have hpu : ⟪u,p⟫_ℝ = (t-c)/a := by apply (eq_div_iff ha).mpr; linarith
      have hz : p - ((t-c)/a) • u ∈ (ℝ ∙ u)ᗮ := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hu,hpu]
        ring
      refine ⟨⟨p - ((t-c)/a) • u,hz⟩,?_,?_⟩
      · dsimp [φ]
        simpa only [add_sub_cancel] using hp
      · dsimp [φ]
        abel
  rw [← himage,hφ.euclideanHausdorffMeasure_image]
  rw [← orthogonal_unit_rank u hu,InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rfl
lemma euclidean_area_affine_coarea {Q : Set E} (hQ : MeasurableSet Q)
    (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
      (Q ∩ {p | a * ⟪u,p⟫_ℝ+c=t})) =
      ENNReal.ofReal a * μHE[Module.finrank ℝ E]
        (Q ∩ {p | r < a * ⟪u,p⟫_ℝ+c ∧ a * ⟪u,p⟫_ℝ+c < b}) := by
  simp_rw [← euclideanSliceArea_eq_area Q u hu ha.ne',
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact euclidean_affine_coarea hQ u hu ha c r b
lemma euclidean_area_affine_coarea_le {Q : Set E} (hQ : MeasurableSet Q)
    (u : E) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
      (Q ∩ {p | a * ⟪u,p⟫_ℝ+c=t})) ≤
      μHE[Module.finrank ℝ E] (Q ∩ {p | a * ⟪u,p⟫_ℝ+c ≤ b}) := by
  simp_rw [← euclideanSliceArea_eq_area Q u hu ha.ne',
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact euclidean_affine_coarea_le hQ u hu ha ha1 c r b
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma euclidean_area_constant_slices (Q : Set E) (d : ℕ) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[d] (Q ∩ { _p : E | c=t})) = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne c)] with t ht
  have he : { _p : E | c=t} = ∅ := by ext p; simp [Ne.symm ht]
  simp only [he,inter_empty,measure_empty,Pi.zero_apply]
lemma euclidean_area_gradient_coarea_le {Q : Set E} (hQ : MeasurableSet Q)
    (g : E) (hg : ‖g‖ ≤ 1) (c r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
      (Q ∩ {p | ⟪g,p⟫_ℝ+c=t})) ≤
      μHE[Module.finrank ℝ E] (Q ∩ {p | ⟪g,p⟫_ℝ+c ≤ b}) := by
  by_cases hzero : g = 0
  · subst g
    simp only [inner_zero_left,zero_add]
    rw [euclidean_area_constant_slices]
    exact bot_le
  · let u := (‖g‖⁻¹ : ℝ) • g
    have ha : 0 < ‖g‖ := norm_pos_iff.mpr hzero
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,ha.ne']
    have he (p : E) : ‖g‖ * ⟪u,p⟫_ℝ = ⟪g,p⟫_ℝ := by
      dsimp [u]
      rw [inner_smul_left]
      simp [ha.ne']
    simpa only [he] using euclidean_area_affine_coarea_le hQ u hu ha hg c r b
lemma measurable_euclidean_area_slices {Q : Set E} (hQ : MeasurableSet Q)
    (g : E) (c : ℝ) : Measurable (fun t : ℝ =>
      μHE[Module.finrank ℝ E - 1] (Q ∩ {p | ⟪g,p⟫_ℝ+c=t})) := by
  by_cases hz : g = 0
  · subst g
    have he : (fun t : ℝ => μHE[Module.finrank ℝ E - 1]
        (Q ∩ {p : E | ⟪(0:E),p⟫_ℝ+c=t})) =
        fun t => if t=c then μHE[Module.finrank ℝ E - 1] Q else 0 := by
      funext t
      by_cases ht : t=c
      · simp [ht]
      · simp [ht,Ne.symm ht]
    rw [he]
    exact Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  · let u := (‖g‖⁻¹ : ℝ) • g
    have ha : 0 < ‖g‖ := norm_pos_iff.mpr hz
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,ha.ne']
    have he (p : E) : ‖g‖ * ⟪u,p⟫_ℝ = ⟪g,p⟫_ℝ := by
      dsimp [u]
      rw [inner_smul_left]
      simp [ha.ne']
    let φ : ℝ × (ℝ ∙ u)ᗮ → E := fun p => p.1 • u + (p.2 : E)
    have hφ : Continuous φ := by fun_prop
    have hm := measurable_productSlice (volume : Measure (ℝ ∙ u)ᗮ)
      (hQ.preimage hφ.measurable) ‖g‖ c
    convert hm using 1
    funext t
    change _ = euclideanSliceArea Q u ‖g‖ c t
    rw [euclideanSliceArea_eq_area Q u hu ha.ne']
    simp_rw [he]
lemma euclidean_area_finite_piece_coarea {I : Type*} [Fintype I]
    (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (f : E → ℝ)
    (g : I → E) (hg : ∀ i, ‖g i‖ ≤ 1) (c : I → ℝ)
    (hbranch : ∀ i p, p ∈ Q i → f p = ⟪g i,p⟫_ℝ+c i) (r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
      ((⋃ i, Q i) ∩ {p | f p=t})) ≤
      μHE[Module.finrank ℝ E] ((⋃ i, Q i) ∩ {p | f p ≤ b}) := by
  classical
  have hunion (t : ℝ) : ((⋃ i, Q i) ∩ {p | f p=t}) =
      ⋃ i, Q i ∩ {p | ⟪g i,p⟫_ℝ+c i=t} := by
    ext p
    simp only [mem_inter_iff,mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i,hi⟩,ht⟩
      exact ⟨i,hi,(hbranch i p hi).symm.trans ht⟩
    · rintro ⟨i,hi,ht⟩
      exact ⟨⟨i,hi⟩,(hbranch i p hi).trans ht⟩
  have hble : ((⋃ i, Q i) ∩ {p | f p ≤ b}) =
      ⋃ i, Q i ∩ {p | ⟪g i,p⟫_ℝ+c i ≤ b} := by
    ext p
    simp only [mem_inter_iff,mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i,hi⟩,ht⟩
      exact ⟨i,hi,(hbranch i p hi) ▸ ht⟩
    · rintro ⟨i,hi,ht⟩
      exact ⟨⟨i,hi⟩,(hbranch i p hi).symm ▸ ht⟩
  calc
    _ ≤ ∫⁻ t in Ioo r b, ∑ i, μHE[Module.finrank ℝ E - 1]
        (Q i ∩ {p | ⟪g i,p⟫_ℝ+c i=t}) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [hunion]
      simpa only [tsum_fintype] using measure_iUnion_le (μ := μHE[Module.finrank ℝ E - 1])
        (fun i => Q i ∩ {p | ⟪g i,p⟫_ℝ+c i=t})
    _ = ∑ i, ∫⁻ t in Ioo r b, μHE[Module.finrank ℝ E - 1]
        (Q i ∩ {p | ⟪g i,p⟫_ℝ+c i=t}) := by
      apply lintegral_finsetSum
      intro i _
      exact measurable_euclidean_area_slices (hQ i) (g i) (c i)
    _ ≤ ∑ i, μHE[Module.finrank ℝ E] (Q i ∩ {p | ⟪g i,p⟫_ℝ+c i ≤ b}) := by
      apply Finset.sum_le_sum
      intro i _
      exact euclidean_area_gradient_coarea_le (hQ i) (g i) (hg i) (c i) r b
    _ = _ := by
      rw [hble,measure_iUnion]
      · exact (tsum_fintype _).symm
      · intro i j hij
        exact (hdisj hij).mono inter_subset_left inter_subset_left
      · intro i
        exact (hQ i).inter (measurableSet_le (by fun_prop) measurable_const)
end
section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F] in
lemma exists_restricted_gradient (e : F →ᵃⁱ[ℝ] E) (g : E) (c : ℝ) :
    ∃ g' : F, ‖g'‖ ≤ ‖g‖ ∧ ∀ x,
      ⟪g,e x⟫_ℝ+c = ⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
  let l : F →L[ℝ] ℝ := (innerSL ℝ g).comp e.linearIsometry.toContinuousLinearMap
  let g' := (InnerProductSpace.toDual ℝ F).symm l
  have hg' (x : F) : ⟪g',x⟫_ℝ = ⟪g,e.linearIsometry x⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨g',?_,?_⟩
  · calc ‖g'‖ = ‖l‖ := (InnerProductSpace.toDual ℝ F).symm.norm_map l
         _ ≤ ‖g‖ := by
           apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
           intro x
           change ‖⟪g,e.linearIsometry x⟫_ℝ‖ ≤ ‖g‖*‖x‖
           simpa only [e.linearIsometry.norm_map] using norm_inner_le_norm g (e.linearIsometry x)
  · intro x
    have he : e x = e.linearIsometry x + e 0 := by
      have hh := e.map_vadd (0:F) x
      simpa only [vadd_eq_add,add_zero] using hh
    rw [he,inner_add_right,hg']
    ring
omit [FiniteDimensional ℝ E] in
lemma euclidean_area_embedded_coarea {Q : Set F} (hQ : MeasurableSet Q)
    (e : F →ᵃⁱ[ℝ] E) (f : E → ℝ) (g : F) (hg : ‖g‖ ≤ 1) (c : ℝ)
    (hbranch : ∀ x ∈ Q, f (e x) = ⟪g,x⟫_ℝ+c) (r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ F - 1]
      ((e '' Q) ∩ {p | f p=t})) ≤
      μHE[Module.finrank ℝ F] ((e '' Q) ∩ {p | f p ≤ b}) := by
  have hslice (t : ℝ) : (e '' Q) ∩ {p | f p=t} =
      e '' (Q ∩ {x | ⟪g,x⟫_ℝ+c=t}) := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,(hbranch x hx).symm.trans ht⟩,rfl⟩
    · rintro ⟨x,⟨hx,ht⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(hbranch x hx).trans ht⟩
  have hball : (e '' Q) ∩ {p | f p ≤ b} =
      e '' (Q ∩ {x | ⟪g,x⟫_ℝ+c ≤ b}) := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,by simpa only [Set.mem_ofPred_eq,← hbranch x hx] using ht⟩,rfl⟩
    · rintro ⟨x,⟨hx,ht⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,by simpa only [Set.mem_ofPred_eq,hbranch x hx] using ht⟩
  simp_rw [hslice,hball,e.isometry.euclideanHausdorffMeasure_image]
  exact euclidean_area_gradient_coarea_le hQ g hg c r b
omit [FiniteDimensional ℝ E] in
lemma measurable_embedded_slices {Q : Set F} (hQ : MeasurableSet Q)
    (e : F →ᵃⁱ[ℝ] E) (f : E → ℝ) (g : F) (c : ℝ)
    (hbranch : ∀ x ∈ Q, f (e x) = ⟪g,x⟫_ℝ+c) :
    Measurable (fun t : ℝ => μHE[Module.finrank ℝ F - 1]
      ((e '' Q) ∩ {p | f p=t})) := by
  have hslice (t : ℝ) : (e '' Q) ∩ {p | f p=t} =
      e '' (Q ∩ {x | ⟪g,x⟫_ℝ+c=t}) := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,(hbranch x hx).symm.trans ht⟩,rfl⟩
    · rintro ⟨x,⟨hx,ht⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(hbranch x hx).trans ht⟩
  simp_rw [hslice,e.isometry.euclideanHausdorffMeasure_image]
  exact measurable_euclidean_area_slices hQ g c
omit [FiniteDimensional ℝ E] in
lemma euclidean_area_embedded_finite_coarea {I : Type*} [Fintype I]
    (Q : I → Set F) (hQ : ∀ i, MeasurableSet (Q i))
    (e : I → F →ᵃⁱ[ℝ] E)
    (hdisj : Pairwise fun i j => Disjoint (e i '' Q i) (e j '' Q j)) (f : E → ℝ)
    (g : I → F) (hg : ∀ i, ‖g i‖ ≤ 1) (c : I → ℝ)
    (hbranch : ∀ i x, x ∈ Q i → f (e i x) = ⟪g i,x⟫_ℝ+c i) (r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[Module.finrank ℝ F - 1]
      ((⋃ i, e i '' Q i) ∩ {p | f p=t})) ≤
      μHE[Module.finrank ℝ F] ((⋃ i, e i '' Q i) ∩ {p | f p ≤ b}) := by
  classical
  have hslice (t : ℝ) : ((⋃ i, e i '' Q i) ∩ {p | f p=t}) =
      ⋃ i, (e i '' Q i) ∩ {p | f p=t} := Set.iUnion_inter _ _
  have hball : ((⋃ i, e i '' Q i) ∩ {p | f p ≤ b}) =
      ⋃ i, (e i '' Q i) ∩ {p | f p ≤ b} := Set.iUnion_inter _ _
  have hmeas (i : I) : MeasurableSet ((e i '' Q i) ∩ {p | f p ≤ b}) := by
    have he : (e i '' Q i) ∩ {p | f p ≤ b} =
        e i '' (Q i ∩ {x | ⟪g i,x⟫_ℝ+c i ≤ b}) := by
      ext p
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,ht⟩
        exact ⟨x,⟨hx,by simpa only [Set.mem_ofPred_eq,← hbranch i x hx] using ht⟩,rfl⟩
      · rintro ⟨x,⟨hx,ht⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,by simpa only [Set.mem_ofPred_eq,hbranch i x hx] using ht⟩
    rw [he]
    exact (e i).isometry.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      ((hQ i).inter (measurableSet_le (by fun_prop) measurable_const))
  calc
    _ ≤ ∫⁻ t in Ioo r b, ∑ i, μHE[Module.finrank ℝ F - 1]
        ((e i '' Q i) ∩ {p | f p=t}) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [hslice]
      simpa only [tsum_fintype] using measure_iUnion_le (μ := μHE[Module.finrank ℝ F - 1])
        (fun i => (e i '' Q i) ∩ {p | f p=t})
    _ = ∑ i, ∫⁻ t in Ioo r b, μHE[Module.finrank ℝ F - 1]
        ((e i '' Q i) ∩ {p | f p=t}) := by
      apply lintegral_finsetSum
      intro i _
      exact measurable_embedded_slices (hQ i) (e i) f (g i) (c i) (hbranch i)
    _ ≤ ∑ i, μHE[Module.finrank ℝ F] ((e i '' Q i) ∩ {p | f p ≤ b}) := by
      apply Finset.sum_le_sum
      intro i _
      exact euclidean_area_embedded_coarea (hQ i) (e i) f (g i) (hg i) (c i) (hbranch i) r b
    _ = _ := by
      rw [hball,measure_iUnion]
      · exact (tsum_fintype _).symm
      · intro i j hij
        exact (hdisj hij).mono inter_subset_left inter_subset_left
      · exact hmeas
end
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
lemma extend_subspace_dimension (S : Submodule ℝ E) (d : ℕ)
    (hS : Module.finrank ℝ S ≤ d) (hd : d ≤ Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, S ≤ W ∧ Module.finrank ℝ W = d := by
  induction d, hS using Nat.le_induction with
  | base => exact ⟨S,le_rfl,rfl⟩
  | succ k hk ih =>
    obtain ⟨W,hSW,hW⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := W.exists_of_finrank_lt (by omega)
    have hvW : v ∉ W := by simpa using hv 1 one_ne_zero
    exact ⟨W ⊔ Submodule.span ℝ {v},hSW.trans le_sup_left,by
      rw [Submodule.finrank_sup_span_singleton hvW,hW]⟩
omit [MeasurableSpace E] [BorelSpace E] in
lemma simplex_in_affine_isometry (s : Finset E) (hs : s.Nonempty) (d : ℕ)
    (hsd : s.card ≤ d+1) (hd : d ≤ Module.finrank ℝ E) :
    ∃ e : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] E,
      convexHull ℝ (s : Set E) ⊆ Set.range e := by
  have hc : Fintype.card s = (s.card-1)+1 := by
    rw [Fintype.card_coe]; have := Finset.card_pos.mpr hs; omega
  have hdim := finrank_vectorSpan_range_le ℝ ((↑) : s → E) hc
  rw [Subtype.range_coe_subtype] at hdim
  obtain ⟨W,hW,hWd⟩ := extend_subspace_dimension (vectorSpan ℝ (s : Set E)) d
    (hdim.trans (by omega)) hd
  obtain ⟨c,hc⟩ := hs
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hWd)
  let l : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let e : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.vaddConst ℝ c).toAffineIsometry.comp l.toAffineIsometry
  refine ⟨e,?_⟩
  intro p hp
  have hspan : p-c ∈ W := by
    apply hW
    have hsp : vectorSpan ℝ (convexHull ℝ (s : Set E)) = vectorSpan ℝ (s : Set E) := by
      rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
    rw [← hsp]
    exact vsub_mem_vectorSpan ℝ hp (subset_convexHull ℝ (s : Set E) hc)
  refine ⟨b.repr ⟨p-c,hspan⟩,?_⟩
  change (↑(b.repr.symm (b.repr ⟨p-c,hspan⟩)) : E)+c=p
  rw [b.repr.symm_apply_apply]
  simp
lemma simplex_piece_coarea (s : Finset E) (d : ℕ) (hsd : s.card ≤ d+1)
    (hd : d ≤ Module.finrank ℝ E) {Q : Set E} (hQ : MeasurableSet Q)
    (hQs : Q ⊆ convexHull ℝ (s : Set E)) (f : E → ℝ) (g : E) (hg : ‖g‖ ≤ 1)
    (c : ℝ) (hf : ∀ p ∈ Q, f p=⟪g,p⟫_ℝ+c) (r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[d-1] (Q ∩ {p | f p=t})) ≤
      μHE[d] (Q ∩ {p | f p ≤ b}) := by
  by_cases hs : s.Nonempty
  · obtain ⟨e,he⟩ := simplex_in_affine_isometry s hs d hsd hd
    have hQr : Q ⊆ Set.range e := hQs.trans he
    have heQ : e '' (e ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset hQr
    obtain ⟨g',hg',hb⟩ := exists_restricted_gradient e g c
    have hbranch : ∀ x ∈ e ⁻¹' Q, f (e x)=⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
      intro x hx; rw [hf _ hx,hb]
    have hh := euclidean_area_embedded_coarea (e.continuous.measurable hQ)
      e f g' (hg'.trans hg) (⟪g,e 0⟫_ℝ+c) hbranch r b
    simpa only [heQ,finrank_euclideanSpace_fin] using hh
  · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hQe : Q=∅ := by apply Set.eq_empty_of_subset_empty; simpa [he] using hQs
    simp [hQe]
lemma measurable_simplex_piece_slices (s : Finset E) (d : ℕ) (hsd : s.card ≤ d+1)
    (hd : d ≤ Module.finrank ℝ E) {Q : Set E} (hQ : MeasurableSet Q)
    (hQs : Q ⊆ convexHull ℝ (s : Set E)) (f : E → ℝ) (g : E)
    (c : ℝ) (hf : ∀ p ∈ Q, f p=⟪g,p⟫_ℝ+c) :
    Measurable (fun t : ℝ => μHE[d-1] (Q ∩ {p | f p=t})) := by
  by_cases hs : s.Nonempty
  · obtain ⟨e,he⟩ := simplex_in_affine_isometry s hs d hsd hd
    have hQr : Q ⊆ Set.range e := hQs.trans he
    have heQ : e '' (e ⁻¹' Q) = Q := Set.image_preimage_eq_of_subset hQr
    obtain ⟨g',_,hb⟩ := exists_restricted_gradient e g c
    have hbranch : ∀ x ∈ e ⁻¹' Q, f (e x)=⟪g',x⟫_ℝ+(⟪g,e 0⟫_ℝ+c) := by
      intro x hx; rw [hf _ hx,hb]
    have hh := measurable_embedded_slices (e.continuous.measurable hQ)
      e f g' (⟪g,e 0⟫_ℝ+c) hbranch
    simpa only [heQ,finrank_euclideanSpace_fin] using hh
  · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hQe : Q=∅ := by apply Set.eq_empty_of_subset_empty; simpa [he] using hQs
    simp only [hQe,Set.empty_inter,measure_empty]
    exact measurable_const
lemma finite_polyhedral_coarea {k : ℕ} (s : Fin k → Finset E) (d : ℕ)
    (hs : ∀ i, (s i).card ≤ d+1) (hd : d ≤ Module.finrank ℝ E)
    (Q : Fin k → Set E) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E)) (f : E → ℝ)
    (g : Fin k → E) (hg : ∀ i, ‖g i‖ ≤ 1) (c : Fin k → ℝ)
    (hf : ∀ i p, p ∈ Q i → f p=⟪g i,p⟫_ℝ+c i) (r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) ≤
      μHE[d] ((⋃ i, Q i) ∩ {p | f p ≤ b}) := by
  let W := disjointed Q
  have hW (i : Fin k) : MeasurableSet (W i) :=
    disjointedRec (fun _ j ht => ht.diff (hQ j)) (hQ i)
  have hsub (i : Fin k) : W i ⊆ Q i := disjointed_subset Q i
  have hcover : (⋃ i, W i) = ⋃ i, Q i := iUnion_disjointed
  have hdisj : Pairwise fun i j => Disjoint (W i) (W j) := disjoint_disjointed Q
  have hslice (t : ℝ) : ((⋃ i,W i) ∩ {p | f p=t}) =
      ⋃ i, W i ∩ {p | f p=t} := Set.iUnion_inter _ _
  have hball : ((⋃ i,W i) ∩ {p | f p ≤ b}) =
      ⋃ i, W i ∩ {p | f p ≤ b} := Set.iUnion_inter _ _
  have hm (i : Fin k) : MeasurableSet (W i ∩ {p | f p ≤ b}) := by
    have he : W i ∩ {p | f p ≤ b} = W i ∩ {p | ⟪g i,p⟫_ℝ+c i ≤ b} := by
      ext p; constructor <;> rintro ⟨hp,ht⟩
      · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,← hf i p (hsub i hp)] using ht⟩
      · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,hf i p (hsub i hp)] using ht⟩
    rw [he]
    exact (hW i).inter (measurableSet_le (by fun_prop) measurable_const)
  rw [← hcover]
  calc
    _ ≤ ∫⁻ t in Ioo r b, ∑ i, μHE[d-1] (W i ∩ {p | f p=t}) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [hslice]
      simpa only [tsum_fintype] using measure_iUnion_le (μ := μHE[d-1])
        (fun i => W i ∩ {p | f p=t})
    _ = ∑ i, ∫⁻ t in Ioo r b, μHE[d-1] (W i ∩ {p | f p=t}) := by
      apply lintegral_finsetSum
      intro i _
      exact measurable_simplex_piece_slices (s i) d (hs i) hd (hW i)
        ((hsub i).trans (hQs i)) f (g i) (c i) (fun p hp => hf i p (hsub i hp))
    _ ≤ ∑ i, μHE[d] (W i ∩ {p | f p ≤ b}) := by
      apply Finset.sum_le_sum
      intro i _
      exact simplex_piece_coarea (s i) d (hs i) hd (hW i)
        ((hsub i).trans (hQs i)) f (g i) (hg i) (c i) (fun p hp => hf i p (hsub i hp)) r b
    _ = _ := by
      rw [hball,measure_iUnion]
      · exact (tsum_fintype _).symm
      · intro i j hij
        exact (hdisj hij).mono inter_subset_left inter_subset_left
      · exact hm
lemma finite_affine_coarea {I : Type*} [Fintype I]
    (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
    (hd : d ≤ Module.finrank ℝ E)
    (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
    (f : E → ℝ) (g : I → E) (hg : ∀ i, ‖g i‖ ≤ 1) (c : I → ℝ)
    (hf : ∀ i p, p ∈ Q i → f p = ⟪g i,p⟫_ℝ+c i) (r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) ≤
      μHE[d] ((⋃ i, Q i) ∩ {p | f p ≤ b}) := by
  classical
  let e := (Fintype.equivFin I).symm
  have he : (⋃ j, Q (e j)) = ⋃ i, Q i := e.surjective.iUnion_comp Q
  rw [← he]
  exact finite_polyhedral_coarea (fun j => s (e j)) d (fun j => hs (e j)) hd
    (fun j => Q (e j)) (fun j => hQ (e j)) (fun j => hQs (e j)) f
    (fun j => g (e j)) (fun j => hg (e j)) (fun j => c (e j))
    (fun j => hf (e j)) r b
lemma finite_max_coarea {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
    (hd : d ≤ Module.finrank ℝ E)
    (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
    (g : I → J → E) (hg : ∀ i j, ‖g i j‖ ≤ 1) (c : I → J → ℝ)
    (f : E → ℝ)
    (hf : ∀ i p, p ∈ Q i → f p = Finset.univ.sup' Finset.univ_nonempty
      (fun j => ⟪g i j,p⟫_ℝ+c i j)) (r b : ℝ) :
    (∫⁻ t in Ioo r b, μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) ≤
      μHE[d] ((⋃ i, Q i) ∩ {p | f p ≤ b}) := by
  classical
  let W (a : I × J) := Q a.1 ∩ ⋂ j, {p | ⟪g a.1 j,p⟫_ℝ+c a.1 j ≤
    ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2}
  have hW (a : I × J) : MeasurableSet (W a) := by
    exact (hQ a.1).inter (MeasurableSet.iInter fun j =>
      measurableSet_le (by fun_prop) (by fun_prop))
  have hWQ (a : I × J) : W a ⊆ Q a.1 := inter_subset_left
  have hcover : (⋃ a, W a) = ⋃ i, Q i := by
    apply Set.Subset.antisymm
    · simp only [iUnion_subset_iff]
      intro a
      exact (hWQ a).trans (subset_iUnion Q a.1)
    · intro p hp
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => ⟪g i j,p⟫_ℝ+c i j)
      apply Set.mem_iUnion.mpr
      refine ⟨(i,j),hi,Set.mem_iInter.mpr ?_⟩
      intro l
      change ⟪g i l,p⟫_ℝ+c i l ≤ ⟪g i j,p⟫_ℝ+c i j
      rw [← hj]
      exact Finset.le_sup' (fun j => ⟪g i j,p⟫_ℝ+c i j) (Finset.mem_univ l)
  have hbranch (a : I × J) (p : E) (hp : p ∈ W a) :
      f p = ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2 := by
    rw [hf a.1 p hp.1]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j _ => Set.mem_iInter.mp hp.2 j)
    · exact Finset.le_sup' (fun j => ⟪g a.1 j,p⟫_ℝ+c a.1 j) (Finset.mem_univ a.2)
  rw [← hcover]
  exact finite_affine_coarea (fun a => s a.1) d (fun a => hs a.1) hd W hW
    (fun a => (hWQ a).trans (hQs a.1)) f (fun a => g a.1 a.2)
    (fun a => hg a.1 a.2) (fun a => c a.1 a.2) hbranch r b
lemma measurable_finite_polyhedral_slices {k : ℕ}
    (s : Fin k → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
    (hd : d ≤ Module.finrank ℝ E)
    (Q : Fin k → Set E) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
    (f : E → ℝ) (g : Fin k → E) (c : Fin k → ℝ)
    (hf : ∀ i p, p ∈ Q i → f p = ⟪g i,p⟫_ℝ+c i) :
    Measurable (fun t => μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) := by
  let W := disjointed Q
  have hW (i : Fin k) : MeasurableSet (W i) :=
    disjointedRec (fun _ j ht => ht.diff (hQ j)) (hQ i)
  have hsub (i : Fin k) : W i ⊆ Q i := disjointed_subset Q i
  have hcover : (⋃ i, W i) = ⋃ i, Q i := iUnion_disjointed
  have hdisj : Pairwise fun i j => Disjoint (W i) (W j) := disjoint_disjointed Q
  have hm (i : Fin k) (t : ℝ) : MeasurableSet (W i ∩ {p | f p=t}) := by
    have he : W i ∩ {p | f p=t} = W i ∩ {p | ⟪g i,p⟫_ℝ+c i=t} := by
      ext p
      constructor <;> rintro ⟨hp,ht⟩
      · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,← hf i p (hsub i hp)] using ht⟩
      · exact ⟨hp,by simpa only [Set.mem_ofPred_eq,hf i p (hsub i hp)] using ht⟩
    rw [he]
    exact (hW i).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  have he (t : ℝ) : μHE[d-1] ((⋃ i,Q i) ∩ {p | f p=t}) =
      ∑ i, μHE[d-1] (W i ∩ {p | f p=t}) := by
    rw [← hcover,Set.iUnion_inter,measure_iUnion]
    · exact tsum_fintype _
    · intro i j hij
      exact (hdisj hij).mono inter_subset_left inter_subset_left
    · intro i
      exact hm i t
  simp_rw [he]
  apply Finset.measurable_sum
  intro i _
  exact measurable_simplex_piece_slices (s i) d (hs i) hd (hW i)
    ((hsub i).trans (hQs i)) f (g i) (c i) (fun p hp => hf i p (hsub i hp))
lemma measurable_finite_affine_slices {I : Type*} [Fintype I]
    (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
    (hd : d ≤ Module.finrank ℝ E)
    (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
    (f : E → ℝ) (g : I → E) (c : I → ℝ)
    (hf : ∀ i p, p ∈ Q i → f p = ⟪g i,p⟫_ℝ+c i) :
    Measurable (fun t => μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) := by
  classical
  let e := (Fintype.equivFin I).symm
  have he : (⋃ j, Q (e j)) = ⋃ i, Q i := e.surjective.iUnion_comp Q
  rw [← he]
  exact measurable_finite_polyhedral_slices (fun j => s (e j)) d (fun j => hs (e j)) hd
    (fun j => Q (e j)) (fun j => hQ (e j)) (fun j => hQs (e j)) f
    (fun j => g (e j)) (fun j => c (e j)) (fun j => hf (e j))
lemma measurable_finite_max_slices {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (s : I → Finset E) (d : ℕ) (hs : ∀ i, (s i).card ≤ d+1)
    (hd : d ≤ Module.finrank ℝ E)
    (Q : I → Set E) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set E))
    (g : I → J → E) (c : I → J → ℝ) (f : E → ℝ)
    (hf : ∀ i p, p ∈ Q i → f p = Finset.univ.sup' Finset.univ_nonempty
      (fun j => ⟪g i j,p⟫_ℝ+c i j)) :
    Measurable (fun t => μHE[d-1] ((⋃ i, Q i) ∩ {p | f p=t})) := by
  classical
  let W (a : I × J) := Q a.1 ∩ ⋂ j, {p | ⟪g a.1 j,p⟫_ℝ+c a.1 j ≤
    ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2}
  have hW (a : I × J) : MeasurableSet (W a) := by
    exact (hQ a.1).inter (MeasurableSet.iInter fun j =>
      measurableSet_le (by fun_prop) (by fun_prop))
  have hWQ (a : I × J) : W a ⊆ Q a.1 := inter_subset_left
  have hcover : (⋃ a, W a) = ⋃ i, Q i := by
    apply Set.Subset.antisymm
    · simp only [iUnion_subset_iff]
      intro a
      exact (hWQ a).trans (subset_iUnion Q a.1)
    · intro p hp
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => ⟪g i j,p⟫_ℝ+c i j)
      apply Set.mem_iUnion.mpr
      refine ⟨(i,j),hi,Set.mem_iInter.mpr ?_⟩
      intro l
      change ⟪g i l,p⟫_ℝ+c i l ≤ ⟪g i j,p⟫_ℝ+c i j
      rw [← hj]
      exact Finset.le_sup' (fun j => ⟪g i j,p⟫_ℝ+c i j) (Finset.mem_univ l)
  have hbranch (a : I × J) (p : E) (hp : p ∈ W a) :
      f p = ⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2 := by
    rw [hf a.1 p hp.1]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j _ => Set.mem_iInter.mp hp.2 j)
    · exact Finset.le_sup' (fun j => ⟪g a.1 j,p⟫_ℝ+c a.1 j) (Finset.mem_univ a.2)
  rw [← hcover]
  exact measurable_finite_affine_slices (fun a => s a.1) d (fun a => hs a.1) hd W hW
    (fun a => (hWQ a).trans (hQs a.1)) f (fun a => g a.1 a.2)
    (fun a => c a.1 a.2) hbranch
end
end BassTrace.Sparse
end OAI
end Mod_HausdorffArea

section Mod_SimplexCoordinates
namespace OAI
noncomputable section
namespace BassTrace.Sparse
section
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
lemma barycentricParam_potential {n : ℕ} (ℓ : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    ∑ i, ℓ i * barycentricParam x i = ℓ 0 + ∑ i, (ℓ i.succ-ℓ 0)*x i := by
  rw [Fin.sum_univ_succ]
  simp only [barycentricParam_zero,barycentricParam_succ,sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring
lemma treeParam_potential {n : ℕ} (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    (ℓ : Fin (n+1) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i, ℓ i * treeParam T hT x i) / Real.sqrt n =
      ⟪treeGradient T hT ℓ,x⟫_ℝ + ℓ 0 / Real.sqrt n := by
  rw [treeParam,barycentricParam_potential,add_div,treeChart_potential]
  rw [real_inner_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  ring
lemma treeArea_coarea {n : ℕ} (hn : 0<n)
    (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
    (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
    (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
    (ℓ : I → J → Fin (n+1) → ℝ)
    (hℓ : ∀ i j u v, T.Adj u v → |ℓ i j u-ℓ i j v|≤1)
    (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
      (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) (r b : ℝ) :
    (∫⁻ t in Ioo r b, treeArea T hT (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) ≤
      treeArea T hT d ((⋃ i,Q i) ∩ {p | f p≤b}) := by
  classical
  let s' i := (s i).image (treeCoordinates T hT)
  let Q' i := treeParam T hT ⁻¹' Q i
  have hQs' (i : I) : Q' i ⊆ convexHull ℝ (s' i : Set (EuclideanSpace ℝ (Fin n))) := by
    have hh := Set.preimage_mono (f := treeParam T hT) (hQs i)
    rw [treeParam_preimage_simplex T hT (s i) (hplane i)] at hh
    simpa only [s',Finset.coe_image] using hh
  have hh := finite_max_coarea s' d (fun i => (Finset.card_image_le).trans (hs i))
    (by simpa only [finrank_euclideanSpace_fin] using hd) Q'
    (fun i => (hQ i).preimage (continuous_treeParam T hT).measurable) hQs'
    (fun i j => treeGradient T hT (ℓ i j))
    (fun i j => treeGradient_norm_le_one hn T hT (ℓ i j) (hℓ i j))
    (fun i j => ℓ i j 0 / Real.sqrt n) (f ∘ treeParam T hT)
    (fun i p hp => by
      rw [Function.comp_apply,hf i _ hp]
      congr 1
      funext j
      exact treeParam_potential T hT (ℓ i j) p) r b
  simpa only [treeArea,Set.preimage_inter,Set.preimage_iUnion,Set.preimage_ofPred_eq,
    Function.comp_apply,Q'] using hh
lemma measurable_treeArea_slices {n : ℕ}
    (T : SimpleGraph (Fin (n+1))) (hT : T.IsTree)
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
    (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
    (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
    (ℓ : I → J → Fin (n+1) → ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
      (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) :
    Measurable (fun t => treeArea T hT (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) := by
  classical
  let s' i := (s i).image (treeCoordinates T hT)
  let Q' i := treeParam T hT ⁻¹' Q i
  have hQs' (i : I) : Q' i ⊆ convexHull ℝ (s' i : Set (EuclideanSpace ℝ (Fin n))) := by
    have hh := Set.preimage_mono (f := treeParam T hT) (hQs i)
    rw [treeParam_preimage_simplex T hT (s i) (hplane i)] at hh
    simpa only [s',Finset.coe_image] using hh
  have hh := measurable_finite_max_slices s' d (fun i => (Finset.card_image_le).trans (hs i))
    (by simpa only [finrank_euclideanSpace_fin] using hd) Q'
    (fun i => (hQ i).preimage (continuous_treeParam T hT).measurable) hQs'
    (fun i j => treeGradient T hT (ℓ i j))
    (fun i j => ℓ i j 0 / Real.sqrt n) (f ∘ treeParam T hT)
    (fun i p hp => by
      rw [Function.comp_apply,hf i _ hp]
      congr 1
      funext j
      exact treeParam_potential T hT (ℓ i j) p)
  simpa only [treeArea,Set.preimage_inter,Set.preimage_iUnion,Set.preimage_ofPred_eq,
    Function.comp_apply,Q'] using hh
lemma simplexArea_coarea {n : ℕ} (hn : 0<n)
    (Γ : SimpleGraph (Fin (n+1)))
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
    (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
    (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
    (ℓ : I → J → Fin (n+1) → ℝ)
    (hℓ : ∀ i j u v, Γ.Adj u v → |ℓ i j u-ℓ i j v|≤1)
    (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
      (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) (r b : ℝ) :
    (∫⁻ t in Ioo r b, simplexArea Γ (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) ≤
      simplexArea Γ d ((⋃ i,Q i) ∩ {p | f p≤b}) := by
  classical
  have hm (T : SpanningTree Γ) := measurable_treeArea_slices T.val T.property.2
    s d hs hd hplane Q hQ hQs ℓ f hf
  simp only [simplexArea,div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun T _ => hm T)),
    lintegral_finsetSum _ (fun T _ => hm T)]
  apply mul_le_mul_left
  apply Finset.sum_le_sum
  intro T _
  exact treeArea_coarea hn T.val T.property.2 s d hs hd hplane Q hQ hQs ℓ
    (fun i j u v huv => hℓ i j u v (T.property.1 huv)) f hf r b
lemma measurable_simplexArea_slices {n : ℕ}
    (Γ : SimpleGraph (Fin (n+1)))
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i, (s i).card≤d+1)
    (hd : d≤n) (hplane : ∀ i p, p∈s i → ∑ v,p v=1)
    (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i, MeasurableSet (Q i))
    (hQs : ∀ i, Q i ⊆ convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
    (ℓ : I → J → Fin (n+1) → ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : ∀ i p, p∈Q i → f p=Finset.univ.sup' Finset.univ_nonempty
      (fun j => (∑ v,ℓ i j v*p v)/Real.sqrt n)) :
    Measurable (fun t => simplexArea Γ (d-1) ((⋃ i,Q i) ∩ {p | f p=t})) := by
  classical
  unfold simplexArea
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun T _ => measurable_treeArea_slices T.val T.property.2
    s d hs hd hplane Q hQ hQs ℓ f hf)
end
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical
variable {Y : Type*} [DecidableEq Y]
lemma simplexEmbed_nonneg {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    {p : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i) (y : Y) : 0 ≤ simplexEmbed s hs p y := by
  by_cases hy : y∈s
  · obtain ⟨i,hi⟩ := (simplexEnumeration s hs).surjective ⟨y,hy⟩
    have h := congrFun (simplexCoordinates_embed s hs p) i
    change simplexEmbed s hs p (simplexEnumeration s hs i).val = p i at h
    rw [hi] at h
    rw [h]
    exact hp i
  · rw [Finsupp.notMem_support_iff.mp (fun h => hy (simplexEmbed_support s hs p h))]
omit [DecidableEq Y] in
lemma simplexEmbed_total {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    (p : Fin (n+1) → ℝ) : (simplexEmbed s hs p).sum (fun _ r=>r)=∑ i,p i := by
  rw [Finsupp.sum_of_support_subset _ (simplexEmbed_support s hs p) _ (by intros; rfl)]
  rw [← (Finset.sum_attach s (fun y : Y => simplexEmbed s hs p y))]
  change (∑ y : s, simplexEmbed s hs p y.val) = _
  rw [← (simplexEnumeration s hs).sum_comp (fun y : s => simplexEmbed s hs p y.val)]
  congr 1
  funext i
  exact congrFun (simplexCoordinates_embed s hs p) i
def simplexPoint {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    (p : Fin (n+1) → ℝ) (hp : p∈fullBarycentricSimplex n) : FinProbability Y where
  coeff := simplexEmbed s hs p
  nonneg := simplexEmbed_nonneg s hs hp.1
  total := (simplexEmbed_total s hs p).trans hp.2
variable [MetricSpace Y]
def chartDistance {n : ℕ} (s : Finset Y) (hs : s.card=n+1) (c : FinProbability Y)
    (p : Fin (n+1) → ℝ) : ℝ :=
  if hp : p∈fullBarycentricSimplex n then FinProbability.rho n c (simplexPoint s hs p hp) else 0
lemma chartDistance_apply {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    (c : FinProbability Y) (p : Fin (n+1) → ℝ) (hp : p∈fullBarycentricSimplex n) :
    chartDistance s hs c p = FinProbability.rho n c (simplexPoint s hs p hp) := by
  simp only [chartDistance,dif_pos hp]
omit [MetricSpace Y] in
lemma ballBranch_coordinates {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
    (c : FinProbability Y) (l : S→ℝ) (p : Fin (n+1) → ℝ) :
    ballBranch S c n l (simplexEmbed s hs p) =
      (∑ i,(centerBranchValue S c l-l ⟨(simplexEnumeration s hs i).val,
        hsS (simplexEnumeration s hs i).property⟩)*p i)/Real.sqrt n := by
  rw [ballBranch_apply]
  have hm : ∑ y : S,((centerBranchValue S c l-l y)/Real.sqrt n)*simplexEmbed s hs p y =
      ∑ y : s,((centerBranchValue S c l-l ⟨y.val,hsS y.property⟩)/Real.sqrt n)*
        simplexEmbed s hs p y := by
    apply Finset.sum_bij_ne_zero (fun y _ _ => ⟨y.val,by
      by_contra hy
      have hzero := Finsupp.notMem_support_iff.mp
        (fun h => hy (simplexEmbed_support s hs p h))
      simp [hzero] at *⟩)
    · intros; simp
    · intro a ha hna b hb hnb he
      exact Subtype.ext (congrArg (fun z : s => z.val) he)
    · intro y _ hy
      exact ⟨⟨y.val,hsS y.property⟩,by simp,by simpa using hy,rfl⟩
    · intros; rfl
  rw [hm,← (simplexEnumeration s hs).sum_comp]
  simp_rw [show ∀ i, simplexEmbed s hs p (simplexEnumeration s hs i).val=p i from
    fun i=>congrFun (simplexCoordinates_embed s hs p) i,
    div_mul_eq_mul_div,Finset.sum_div]
def distancePotential {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
    (c : FinProbability Y) (l : S → ℝ) (i : Fin (n+1)) : ℝ :=
  centerBranchValue S c l-l ⟨(simplexEnumeration s hs i).val,
    hsS (simplexEnumeration s hs i).property⟩
omit [DecidableEq Y] in
lemma distancePotential_edge {n : ℕ} (s S : Finset Y) (hs : s.card=n+1)
    (hsS : s⊆S) (c : FinProbability Y) (l : S→ℝ) (hl : l∈potentialVertices)
    (u v : Fin (n+1))
    (huv : dist (simplexEnumeration s hs u).val (simplexEnumeration s hs v).val≤1) :
    |distancePotential s S hs hsS c l u-distancePotential s S hs hsS c l v|≤1 := by
  have hh := (potentialVertices_subset l hl).2
    ⟨(simplexEnumeration s hs v).val,hsS (simplexEnumeration s hs v).property⟩
    ⟨(simplexEnumeration s hs u).val,hsS (simplexEnumeration s hs u).property⟩
  unfold distancePotential
  rw [show ∀ a b d : ℝ,(a-b)-(a-d)=d-b from by intros; ring]
  exact hh.trans (by simpa only [Subtype.dist_eq,dist_comm] using huv)
lemma chartDistance_max {n : ℕ} (s S : Finset Y) (hs : s.card=n+1) (hsS : s⊆S)
    (c : FinProbability Y) (hc : c.coeff.support⊆S)
    [Nonempty (potentialVertices : Finset (S→ℝ))]
    (p : Fin (n+1) → ℝ) (hp : p∈fullBarycentricSimplex n) :
    chartDistance s hs c p=Finset.univ.sup' Finset.univ_nonempty
      (fun l : (potentialVertices : Finset (S→ℝ)) =>
        (∑ i,distancePotential s S hs hsS c l.val i*p i)/Real.sqrt n) := by
  have hpS : (simplexPoint s hs p hp).coeff.support⊆S :=
    (simplexEmbed_support s hs p).trans hsS
  obtain ⟨l,hl,heq,hmax⟩ := exists_ballBranch_maximizer S c (simplexPoint s hs p hp) hc hpS n
  rw [chartDistance_apply s hs c p hp]
  apply le_antisymm
  · rw [heq]
    change ballBranch S c n l (simplexEmbed s hs p)≤_
    rw [ballBranch_coordinates s S hs hsS]
    change (∑ i,distancePotential s S hs hsS c l i*p i)/Real.sqrt n ≤ _
    exact Finset.le_sup' (fun l : (potentialVertices : Finset (S→ℝ)) =>
      (∑ i,distancePotential s S hs hsS c l.val i*p i)/Real.sqrt n)
      (Finset.mem_univ (⟨l,hl⟩ : (potentialVertices : Finset (S→ℝ))))
  · apply Finset.sup'_le
    intro l _
    have hh := hmax l.val l.property
    change ballBranch S c n l.val (simplexEmbed s hs p)≤_ at hh
    simpa only [ballBranch_coordinates s S hs hsS,distancePotential] using hh
theorem graphBall_coarea {n : ℕ} (hn : 0<n)
    (σ : Finset Y) (hσ : σ.card=n+1) (c : FinProbability Y)
    (Γ : SimpleGraph (Fin (n+1)))
    (hΓ : ∀ u v, Γ.Adj u v →
      dist (simplexEnumeration σ hσ u).val (simplexEnumeration σ hσ v).val≤1)
    {I : Type*} [Fintype I]
    (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i,(s i).card≤d+1)
    (hd : d≤n) (hplane : ∀ i p,p∈s i → ∑ v,p v=1)
    (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i,MeasurableSet (Q i))
    (hQs : ∀ i,Q i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
    (hfull : ∀ i,Q i⊆fullBarycentricSimplex n) (r b : ℝ) :
    (∫⁻ t in Ioo r b, simplexArea Γ (d-1) ((⋃ i,Q i) ∩ {p | chartDistance σ hσ c p=t})) ≤
      simplexArea Γ d ((⋃ i,Q i) ∩ {p | chartDistance σ hσ c p≤b}) := by
  let S := σ ∪ c.coeff.support
  have hσS : σ⊆S := Finset.subset_union_left
  have hcS : c.coeff.support⊆S := Finset.subset_union_right
  obtain ⟨l,hl,-⟩ := exists_ballBranch_maximizer S c c hcS hcS n
  let : Nonempty (potentialVertices : Finset (S→ℝ)) := ⟨⟨l,hl⟩⟩
  exact simplexArea_coarea hn Γ s d hs hd hplane Q hQ hQs
    (fun _ (l : (potentialVertices : Finset (S→ℝ))) => distancePotential σ S hσ hσS c l.val)
    (fun _ l u v huv => distancePotential_edge σ S hσ hσS c l.val l.property u v (hΓ u v huv))
    (chartDistance σ hσ c) (fun i p hp => chartDistance_max σ S hσ hσS c hcS p (hfull i hp)) r b
lemma measurable_graphBall_slices {n : ℕ}
    (σ : Finset Y) (hσ : σ.card=n+1) (c : FinProbability Y)
    (Γ : SimpleGraph (Fin (n+1))) {I : Type*} [Fintype I]
    (s : I → Finset (Fin (n+1) → ℝ)) (d : ℕ) (hs : ∀ i,(s i).card≤d+1)
    (hd : d≤n) (hplane : ∀ i p,p∈s i → ∑ v,p v=1)
    (Q : I → Set (Fin (n+1) → ℝ)) (hQ : ∀ i,MeasurableSet (Q i))
    (hQs : ∀ i,Q i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ)))
    (hfull : ∀ i,Q i⊆fullBarycentricSimplex n) :
    Measurable (fun t => simplexArea Γ (d-1)
      ((⋃ i,Q i) ∩ {p | chartDistance σ hσ c p=t})) := by
  let S := σ ∪ c.coeff.support
  have hσS : σ⊆S := Finset.subset_union_left
  have hcS : c.coeff.support⊆S := Finset.subset_union_right
  obtain ⟨l,hl,-⟩ := exists_ballBranch_maximizer S c c hcS hcS n
  let : Nonempty (potentialVertices : Finset (S→ℝ)) := ⟨⟨l,hl⟩⟩
  exact measurable_simplexArea_slices Γ s d hs hd hplane Q hQ hQs
    (fun _ (l : (potentialVertices : Finset (S→ℝ))) => distancePotential σ S hσ hσS c l.val)
    (chartDistance σ hσ c) (fun i p hp => chartDistance_max σ S hσ hσS c hcS p (hfull i hp))
end BassTrace.Sparse
end
end OAI
end Mod_SimplexCoordinates

section Mod_MeasurableSlices
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
namespace Sparse
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma measurable_intrinsicInterior_finite_hull [MeasurableSpace V] [BorelSpace V]
    (s : Finset V) : MeasurableSet (intrinsicInterior ℝ (convexHull ℝ (s : Set V))) := by
  have hA : IsClosed ((affineSpan ℝ (convexHull ℝ (s : Set V))) : Set V) := by
    rw [affineSpan_convexHull]
    let := finiteDimensional_direction_affineSpan_of_finite ℝ s.finite_toSet
    exact (affineSpan ℝ (s : Set V)).closed_of_finiteDimensional
  exact (hA.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image).mpr
    isOpen_interior.measurableSet
end
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
lemma support_of_mem_original_hull (s : Finset Y) {p : Y →₀ ℝ}
    (hp : p∈convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) : p.support⊆s := by
  have hprob : p∈probabilitySet s := by
    simpa only [simplexVertices,Finset.coe_image,convexHull_single_eq_probabilitySet] using hp
  exact hprob.2.2
lemma simplexCoordinates_full {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    {p : Y →₀ ℝ} (hp : p∈convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) :
    simplexCoordinates s hs p∈fullBarycentricSimplex n := by
  have hprob : p∈probabilitySet s := by
    simpa only [simplexVertices,Finset.coe_image,convexHull_single_eq_probabilitySet] using hp
  exact ⟨fun i => hprob.1 _,simplexCoordinates_sum s hs hp⟩
lemma marked_chart_pieces (Q : OrbitForms.MarkedPair (H := H) (X := X)
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (d : ℕ) (x : X)
    (hd : ∀ t∈(Q.T.val x).complex.faces,
      convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Finset (Fin (n+1) → ℝ))
      (A : I → Set (Fin (n+1) → ℝ)),
      (∀ i,(s i).card≤d+1) ∧
      (∀ i p,p∈s i → ∑ v,p v=1) ∧
      (∀ i,MeasurableSet (A i)) ∧
      (∀ i,A i⊆convexHull ℝ (s i : Set (Fin (n+1) → ℝ))) ∧
      (∀ i,A i⊆fullBarycentricSimplex n) ∧
      (⋃ i,A i)=simplexCoordinates σ.val σ.property.2 '' (Q.P.val x∩sourceInterior σ.val) := by
  let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
  let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
  let η := simplexCoordinates σ.val σ.property.2
  let e := simplexEmbed σ.val σ.property.2
  let L := Cuts.restrictComplex (Cuts.geometricRestriction (Q.T.val x).complex (Q.P.val x))
    (convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))
  have hf : L.faces.Finite := ((Q.T.val x).finite (simplexVertices σ.val)
    ⟨σ.val,σ.property.1,rfl⟩).subset (fun _ h => ⟨h.1.1,h.2⟩)
  let F := hf.toFinset
  let I := Fin F.card
  let α : I ≃ {t // t∈L.faces} :=
    (F.equivFin).symm.trans (Equiv.setCongr (by ext t; exact hf.mem_toFinset))
  let s (i : I) := (α i).val.image η
  let A (i : I) := convexHull ℝ (s i : Set (Fin (n+1) → ℝ)) ∩ e ⁻¹' sourceInterior σ.val
  have hsource (i : I) : convexHull ℝ ((α i).val : Set (Y →₀ ℝ)) ⊆
      convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)) :=
    convexHull_min (α i).property.2 (convex_convexHull ℝ _)
  have himage (i : I) : convexHull ℝ (s i : Set (Fin (n+1) → ℝ)) =
      η '' convexHull ℝ ((α i).val : Set (Y →₀ ℝ)) := by
    change convexHull ℝ (((α i).val.image η : Finset (Fin (n+1) → ℝ)) : Set (Fin (n+1) → ℝ)) = _
    rw [Finset.coe_image,← η.image_convexHull]
  have hin (i : I) {p : Fin (n+1) → ℝ}
      (hp : p∈convexHull ℝ (s i : Set (Fin (n+1) → ℝ))) :
      e p∈convexHull ℝ ((α i).val : Set (Y →₀ ℝ)) := by
    rw [himage i] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    change simplexEmbed σ.val σ.property.2 (simplexCoordinates σ.val σ.property.2 q)∈_
    rw [simplexEmbed_coordinates _ _ (support_of_mem_original_hull _ (hsource i hq))]
    exact hq
  refine ⟨I,inferInstance,s,A,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact Finset.card_image_le.trans (hd _ (α i).property.1.1 (α i).property.1.2)
  · intro i p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact simplexCoordinates_sum _ _ ((α i).property.2 hq)
  · intro i
    exact ((s i).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet.inter
      ((measurable_intrinsicInterior_finite_hull (simplexVertices σ.val)).preimage
        e.continuous_of_finiteDimensional.measurable)
  · exact fun _ => Set.inter_subset_left
  · intro i p hp
    have hp' := hp.1
    rw [himage i] at hp'
    obtain ⟨q,hq,rfl⟩ := hp'
    exact simplexCoordinates_full _ _ (hsource i hq)
  · apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨i,hp⟩ := Set.mem_iUnion.mp hp
      refine ⟨e p,⟨(α i).property.1.2 (hin i hp.1),hp.2⟩,?_⟩
      exact simplexCoordinates_embed _ _ p
    · rintro _ ⟨p,hp,rfl⟩
      have hpL : p∈L.space := by
        change p∈(Cuts.restrictComplex (Cuts.geometricRestriction (Q.T.val x).complex (Q.P.val x))
          (convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))).space
        rw [Q.P.trace_space (simplexVertices σ.val) ⟨σ.val,σ.property.1,rfl⟩ x]
        exact ⟨hp.1,intrinsicInterior_subset hp.2⟩
      obtain ⟨t,ht,hpt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hpL
      obtain ⟨i,hi⟩ := α.surjective ⟨t,ht⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_,?_⟩
      · rw [himage i,hi]
        exact ⟨p,hpt,rfl⟩
      · change simplexEmbed σ.val σ.property.2 (simplexCoordinates σ.val σ.property.2 p)∈sourceInterior σ.val
        rw [simplexEmbed_coordinates _ _ (support_of_mem_sourceInterior _ hp.2)]
        exact hp.2
end
open Set MeasureTheory
open scoped ENNReal
lemma IsLocallyConstant.measurable_uncurry {X A Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] {f : X → A} (hf : IsLocallyConstant f)
    (F : A → Y → ℝ≥0∞) (hF : ∀ a∈Set.range f,Measurable (F a)) :
    Measurable (fun p : X×Y => F (f p.1) p.2) := by
  classical
  let S := hf.range_finite.toFinset
  have he : (fun p : X×Y => F (f p.1) p.2) =
      fun p => ∑ a∈S, ({q : X×Y | f q.1=a}.indicator (fun q=>F a q.2)) p := by
    funext p
    rw [Finset.sum_eq_single (f p.1)]
    · simp
    · intro a _ ha
      exact Set.indicator_of_notMem (by exact Ne.symm ha) _
    · intro h
      exact (h (hf.range_finite.mem_toFinset.mpr (Set.mem_range_self _))).elim
  rw [he]
  apply Finset.measurable_sum
  intro a ha
  apply ((hF a (hf.range_finite.mem_toFinset.mp ha)).comp measurable_snd).indicator
  exact ((hf.isClopen_fiber a).isOpen.measurableSet.preimage measurable_fst)
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma chartDistance_coordinates (σ : SourceTop K n) (c : FinProbability Y)
    {p : Y →₀ ℝ} (hp : p∈sourceInterior σ.val) :
    letI := graphMetric Γ hΓ
    chartDistance σ.val σ.property.2 c (simplexCoordinates σ.val σ.property.2 p) =
      centerDistance Γ hΓ K n c p := by
  let := graphMetric Γ hΓ
  have hpK : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
    Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨simplexVertices σ.val,⟨σ.val,σ.property.1,rfl⟩,intrinsicInterior_subset hp⟩
  rw [chartDistance_apply _ _ _ _ (simplexCoordinates_full _ _ (intrinsicInterior_subset hp))]
  simp only [centerDistance,dif_pos hpK]
  congr 1
  apply FinProbability.ext_coeff
  change simplexEmbed σ.val σ.property.2 (simplexCoordinates σ.val σ.property.2 p) = _
  rw [simplexEmbed_coordinates _ _ (support_of_mem_sourceInterior _ hp),pointProbability_coeff]
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma coordinates_radius_inter (σ : SourceTop K n) (c : FinProbability Y)
    (A : Set (Y →₀ ℝ)) (hA : A⊆sourceInterior σ.val) (R : Set ℝ) :
    letI := graphMetric Γ hΓ
    simplexCoordinates σ.val σ.property.2 '' (A∩(centerDistance Γ hΓ K n c ⁻¹' R)) =
    (simplexCoordinates σ.val σ.property.2 '' A) ∩
      (chartDistance σ.val σ.property.2 c ⁻¹' R) := by
  let := graphMetric Γ hΓ
  ext p
  constructor
  · rintro ⟨q,⟨hq,hqR⟩,rfl⟩
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    simpa only [Set.mem_preimage,chartDistance_coordinates Γ hΓ σ c (hA hq)] using hqR
  · rintro ⟨⟨q,hq,rfl⟩,hpR⟩
    refine ⟨q,⟨hq,?_⟩,rfl⟩
    simpa only [Set.mem_preimage,chartDistance_coordinates Γ hΓ σ c (hA hq)] using hpR
theorem marked_ball_coarea (hn : 0<n)
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (c : FinProbability Y) (d : ℕ) (hdn : d≤n) (x : X)
    (hd : ∀ t∈(Q.T.val x).complex.faces,
      convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) (r b : ℝ) :
    (∫⁻ t in Ioo r b,localOriginalArea Γ Q σ (d-1)
      {v | centerDistance Γ hΓ K n c v=t} x) ≤
      localOriginalArea Γ Q σ d {v | centerDistance Γ hΓ K n c v≤b} x := by
  let := graphMetric Γ hΓ
  obtain ⟨I,hI,s,A,hs,hplane,hA,hAs,hfull,he⟩ := marked_chart_pieces Q σ d x hd
  let : Fintype I := hI
  have hgraph (u v : Fin (n+1)) (huv : (simplexGraph Γ σ.val σ.property.2).Adj u v) :
      dist (simplexEnumeration σ.val σ.property.2 u).val
        (simplexEnumeration σ.val σ.property.2 v).val≤1 := by
    change (Γ.dist _ _ : ℝ)≤1
    exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr (show Γ.Adj _ _ from huv)).le
  have hc := graphBall_coarea hn σ.val σ.property.2 c
    (simplexGraph Γ σ.val σ.property.2) hgraph s d hs hdn hplane A hA hAs hfull r b
  rw [he] at hc
  convert hc using 1
  · congr 1
    funext t
    unfold localOriginalArea
    congr 1
    simpa only [Set.inter_assoc, Set.preimage, Set.mem_singleton_iff] using
      coordinates_radius_inter Γ hΓ σ c (Q.P.val x∩sourceInterior σ.val)
        Set.inter_subset_right {t}
  · unfold localOriginalArea
    congr 1
    simpa only [Set.inter_assoc, Set.preimage, Set.mem_Iic] using
      coordinates_radius_inter Γ hΓ σ c (Q.P.val x∩sourceInterior σ.val)
        Set.inter_subset_right (Iic b)
lemma measurable_marked_ball_slices
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (c : FinProbability Y) (d : ℕ) (hdn : d≤n) (x : X)
    (hd : ∀ t∈(Q.T.val x).complex.faces,
      convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
    Measurable (fun t => localOriginalArea Γ Q σ (d-1)
      {v | centerDistance Γ hΓ K n c v=t} x) := by
  let := graphMetric Γ hΓ
  obtain ⟨I,hI,s,A,hs,hplane,hA,hAs,hfull,he⟩ := marked_chart_pieces Q σ d x hd
  let : Fintype I := hI
  have hc := measurable_graphBall_slices σ.val σ.property.2 c
    (simplexGraph Γ σ.val σ.property.2) s d hs hdn hplane A hA hAs hfull
  rw [he] at hc
  convert hc using 1
  funext t
  unfold localOriginalArea
  congr 1
  simpa only [Set.inter_assoc, Set.preimage, Set.mem_singleton_iff] using
    coordinates_radius_inter Γ hΓ σ c (Q.P.val x∩sourceInterior σ.val)
      Set.inter_subset_right {t}
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
lemma measurable_marked_ball_slices_joint
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (c : FinProbability Y) (d : ℕ) (hdn : d≤n)
    (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
      convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) :
    Measurable (fun p : X×ℝ => localOriginalArea Γ Q σ (d-1)
      {v | centerDistance Γ hΓ K n c v=p.2} p.1) := by
  let f (x : X) := Q.P.val x∩sourceInterior σ.val
  have hf : IsLocallyConstant f := Q.P.localConstancy_inter (simplexVertices σ.val)
    ⟨σ.val,σ.property.1,rfl⟩ _ intrinsicInterior_subset
  let F (A : Set (Y →₀ ℝ)) (t : ℝ) := simplexArea (simplexGraph Γ σ.val σ.property.2)
    (d-1) (simplexCoordinates σ.val σ.property.2 ''
      (A ∩ {v | centerDistance Γ hΓ K n c v=t}))
  have hF : ∀ A∈Set.range f,Measurable (F A) := by
    rintro A ⟨x,rfl⟩
    simpa only [F,f,Set.inter_assoc,localOriginalArea] using
      measurable_marked_ball_slices Γ hΓ Q σ c d hdn x (hd x)
  simpa only [F,f,Set.inter_assoc,localOriginalArea] using BassTrace.Sparse.IsLocallyConstant.measurable_uncurry hf F hF
theorem integrated_marked_ball_coarea [Countable Y]
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (μ : Measure X) [SFinite μ] (B : Set X) (c : FinProbability Y)
    (hn : 0<n) (d : ℕ) (hdn : d≤n)
    (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
      convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤d+1) (r b : ℝ) :
    (∫⁻ t in Ioo r b, ∫⁻ x in B, ∑' σ : SourceTop K n,
      localOriginalArea Γ Q σ (d-1) {v | centerDistance Γ hΓ K n c v=t} x ∂μ) ≤
      ∫⁻ x in B, ∑' σ : SourceTop K n,
        localOriginalArea Γ Q σ d {v | centerDistance Γ hΓ K n c v≤b} x ∂μ := by
  let : Countable (SourceTop K n) :=
    inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
  have hm (σ : SourceTop K n) := measurable_marked_ball_slices_joint Γ hΓ Q σ c d hdn hd
  rw [← lintegral_lintegral_swap ((Measurable.tsum hm).aemeasurable)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [lintegral_tsum (fun σ => (measurable_marked_ball_slices Γ hΓ Q σ c d hdn x (hd x)).aemeasurable)]
  exact ENNReal.tsum_le_tsum (fun σ => marked_ball_coarea Γ hΓ hn Q σ c d hdn x (hd x) r b)
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_MeasurableSlices

section Mod_BallComparison
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
namespace Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
def OrbitForms.SeparatingFiltration.admissibleStep
    {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
    (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
    {j : ℕ} (hj : j<n) : Cuts.AdmissibleStep ρ R (Q.pair (j+1)).T (Q.pair (j+1)).P where
  next := (Q.pair j).T
  finer := Q.finer j hj
  oldMarked := fun x => (Q.finer j hj x).preserves_marked ((Q.pair (j+1)).P.marked x)
  zero := (Q.pair j).P
  subset := Q.nested j hj
  dimensionDrop := Q.drop j hj
  diameter := Q.diameter j hj
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
section
variable {Y : Type*} [DecidableEq Y] [Countable Y]
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
variable (K : PreAbstractSimplicialComplex Y)
lemma measurable_realization : MeasurableSet
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
  have he : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space =
      ⋃ s∈K.faces, convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)) := by
    ext p
    rw [Geometry.SimplicialComplex.mem_space_iff]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨_,⟨s,hs,rfl⟩,hp⟩
      exact ⟨s,hs,hp⟩
    · rintro ⟨s,hs,hp⟩
      exact ⟨simplexVertices s,⟨s,hs,rfl⟩,hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    ((simplexVertices s).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable {n : ℕ} (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hn hK in
lemma measurable_centerDistance (c : FinProbability Y) :
    Measurable (centerDistance Γ hΓ K n c) := by
  have hc := continuousOn_centerDistance Γ hΓ hn K
    (fun s hs => by obtain ⟨σ,hσ,hsσ,hcard,-⟩ := hK s hs; exact ⟨σ,hσ,hsσ,hcard⟩)
    (fun σ hσ => by
      obtain ⟨τ,hτ,hστ,hcard,hconn⟩ := hK σ hσ.1
      have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,hσ.2])
      exact he.symm ▸ hconn) c
  have hm := hc.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn (measurable_realization K)
  convert hm using 1
  funext p
  by_cases hp : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space
  · simp only [Set.piecewise, hp,if_pos]
  · simp [Set.piecewise,centerDistance,hp]
def ballWindow (c : FinProbability Y) (J : Set ℝ) : Set (Y →₀ ℝ) :=
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space ∩
    centerDistance Γ hΓ K n c ⁻¹' J
include hn hK in
lemma measurable_ballWindow (c : FinProbability Y) (J : Set ℝ) (hJ : MeasurableSet J) :
    MeasurableSet (ballWindow K Γ hΓ (n := n) c J) :=
  (measurable_realization K).inter (hJ.preimage (measurable_centerDistance K Γ hΓ hn hK c))
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [TopologicalSpace X] [MulAction H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (n : ℕ)
omit [Countable Y] in
include hact hi in
lemma ballWindow_push (c : FinProbability Y) (J : Set ℝ) (h : H) :
    OrbitForms.push h '' ballWindow K Γ hΓ (n := n) c J =
      ballWindow K Γ hΓ (n := n) (h•c) J := by
  ext p
  constructor
  · rintro ⟨q,⟨hq,hqr⟩,rfl⟩
    refine ⟨space_push K hact h q hq,?_⟩
    simpa only [Set.mem_preimage,centerDistance_push K hact Γ hΓ hi n h c q hq] using hqr
  · rintro ⟨hp,hpr⟩
    have hq := space_push K hact h⁻¹ p hp
    refine ⟨OrbitForms.push h⁻¹ p,⟨hq,?_⟩,?_⟩
    · have he := centerDistance_push K hact Γ hΓ hi n h⁻¹ (h•c) p hp
      rw [inv_smul_smul] at he
      simpa only [Set.mem_preimage,he] using hpr
    · simpa only [inv_inv] using OrbitForms.push_inv_push h⁻¹ p
omit [Countable Y] in
lemma original_marked_subset_space
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (x : X) :
    Q.P.val x⊆(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
  intro p hp
  exact (Q.T.val x).space_eq ▸ ((Q.P.marked x).subset_space hp)
omit [Countable Y] in
lemma localOriginalArea_ballWindow
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (j : ℕ) (c : FinProbability Y) (J : Set ℝ) (x : X) :
    localOriginalArea Γ Q σ j (ballWindow K Γ hΓ (n := n) c J) x =
      localOriginalArea Γ Q σ j (centerDistance Γ hΓ K n c ⁻¹' J) x := by
  unfold localOriginalArea
  congr 2
  ext p
  simp only [ballWindow,Set.mem_inter_iff]
  constructor
  · tauto
  · rintro ⟨hp,hi,hr⟩
    exact ⟨hp,hi,original_marked_subset_space K Q x hp,hr⟩
omit [Countable Y] in
include hact hi in
lemma replacement_ballWindow (P Z : OrbitForms.MarkedPair (H := H) (X := X)
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (c : FinProbability Y) (B : Set X) (t : ℝ) (x : X) :
    Cuts.replacementSet (P.P.val x) (Z.P.val x)
      (fun i : H×Unit => {v | centerDistance Γ hΓ K n (i.1•c) v<t})
      (fun i : H×Unit => {v | centerDistance Γ hΓ K n (i.1•c) v=t})
      (fun i : H×Unit => (fun x=>i.1⁻¹•x)⁻¹' B) x =
    (Z.P.val x \ ⋃ h : H,activeWindow B (ballWindow K Γ hΓ (n := n) c (Iio t)) h x) ∪
      (P.P.val x ∩ ⋃ h : H,activeWindow B (ballWindow K Γ hΓ (n := n) c {t}) h x) := by
  have hw (J : Set ℝ) (p : Y →₀ ℝ)
      (hp : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
      p∈Cuts.activatedUnion (fun i : H×Unit => centerDistance Γ hΓ K n (i.1•c) ⁻¹' J)
        (fun i : H×Unit => (fun x=>i.1⁻¹•x)⁻¹' B) x ↔
      p∈⋃ h : H,activeWindow B (ballWindow K Γ hΓ (n := n) c J) h x := by
    simp only [Cuts.activatedUnion,activeWindow,ballWindow_push K hact Γ hΓ hi n,
      Set.mem_iUnion,Prod.exists,Set.mem_preimage]
    constructor
    · rintro ⟨h,u,hh⟩
      refine ⟨h,?_⟩
      split_ifs at hh ⊢ with hx
      · exact ⟨hp,hh⟩
      · exact hh
    · rintro ⟨h,hh⟩
      refine ⟨h,(),?_⟩
      split_ifs at hh ⊢ with hx
      · exact hh.2
      · exact hh
  ext p
  simp only [Cuts.replacementSet,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
  constructor
  · rintro (⟨hz,hzout⟩ | ⟨hp,hpin⟩)
    · exact Or.inl ⟨hz,fun hh=>hzout ((hw (Iio t) p (original_marked_subset_space K Z x hz)).mpr hh)⟩
    · exact Or.inr ⟨hp,(hw {t} p (original_marked_subset_space K P x hp)).mp hpin⟩
  · rintro (⟨hz,hzout⟩ | ⟨hp,hpin⟩)
    · exact Or.inl ⟨hz,fun hh=>hzout ((hw (Iio t) p (original_marked_subset_space K Z x hz)).mp hh)⟩
    · exact Or.inr ⟨hp,(hw {t} p (original_marked_subset_space K P x hp)).mpr hpin⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
variable (K : PreAbstractSimplicialComplex Y)
variable (hact : ∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable {n : ℕ} (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hn hK hact hi in
theorem ae_exists_ball_step {R : ℝ} (hR : 0<R)
    (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n)
    {j : ℕ} (hj : j<n) (c : FinProbability Y) (B : Set X) (hB : IsClopen B) :
    ∀ᵐ t : ℝ, 0<t → t≤R →
      ∃ A : OrbitForms.EquivariantStep (realizationDistance Γ hΓ K n) R (Q.pair (j+1)),
        ∀ x,A.result.P.val x =
          ((Q.pair j).P.val x \ ⋃ h : H,activeWindow B (ballWindow K Γ hΓ (n := n) c (Iio t)) h x) ∪
          ((Q.pair (j+1)).P.val x ∩ ⋃ h : H,activeWindow B (ballWindow K Γ hΓ (n := n) c {t}) h x) := by
  let := graphMetric Γ hΓ
  let S (_ : Unit) := ballSupport Γ c n R
  let d := BallOrbitForms.data S (fun _ : Unit=>c) n
  have hfaces : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Countable :=
    (Set.to_countable K.faces).image (fun s=>simplexVertices s)
  have hb := (Q.pair (j+1)).T.countable_exceptional_levels hfaces (fun k : H×BallOrbitForms.Index S => fun v=>OrbitForms.form d k v)
  have hae : ∀ᵐ t : ℝ,∀ x F,F∈((Q.pair (j+1)).T.val x).complex.faces →
      ∀ k y,y∈F → OrbitForms.form d k y≠t := ae_iff.mpr (hb.measure_zero volume)
  filter_upwards [hae] with t htgen
  intro ht htR
  obtain ⟨A,hA,hZ,hval⟩ := exists_ball_replacement Γ hΓ rfl hn K hK hact hi
    (Q.pair (j+1)).T (Q.pair (j+1)).P hR ht htR (Q.admissibleStep hj)
    (Q.pair j).equivariant (Q.pair (j+1)).markedEquivariant (Q.pair j).markedEquivariant
    (fun _ :Unit=>c) (fun _ :Unit=>B) (fun _=>hB) (by
      intro x F hF k
      obtain ⟨v,hv⟩ := ((Q.pair (j+1)).T.val x).complex.nonempty_of_mem_faces hF
      exact ⟨v,hv,htgen x F hF k v hv⟩)
  refine ⟨⟨A,hA,hZ⟩,fun x=>?_⟩
  change A.zero.val x=_
  rw [hval x]
  exact replacement_ballWindow K hact Γ hΓ hi n (Q.pair (j+1)) (Q.pair j) c B t x
end Sparse.GraphGeometry
namespace Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
omit [DecidableEq Y] [TopologicalSpace X] in
lemma activeWindow_mono {U V : Set (Y →₀ ℝ)} (hUV : U⊆V) (B : Set X) (h : H) (x : X) :
    activeWindow B U h x⊆activeWindow B V h x := by
  unfold activeWindow
  split_ifs
  · exact Set.image_mono hUV
  · exact Set.Subset.refl _
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem ae_open_ball_comparison (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
    (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n)
    (hmin : Q.NearMinimal (realizationDistance Γ hΓ K n) R
      (fun d P=>(normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) P d).toReal) ε)
    {j : ℕ} (hj : j<n) (c : FinProbability Y) (B : Set X) (hB : IsClopen B)
    (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) h x)
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) k x))) :
    ∀ᵐ t : ℝ,0<t → t≤R →
      (∫⁻ x in B,∑' σ : SourceTop K n,localOriginalArea Γ (Q.pair j) σ j
        {v | centerDistance Γ hΓ K n c v<t} x ∂μ) ≤
      (∫⁻ x in B,∑' σ : SourceTop K n,localOriginalArea Γ (Q.pair (j+1)) σ j
        {v | centerDistance Γ hΓ K n c v=t} x ∂μ)+ENNReal.ofReal ε := by
  let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
  let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
  have hKn (s) (hs : s∈K.faces) : s.card≤n+1 := by
    obtain ⟨τ,hτ,hst,hcard,-⟩ := hK s hs
    exact (Finset.card_le_card hst).trans_eq hcard
  have hconn (σ : SourceTop K n) : (Γ.induce (σ.val : Set Y)).Connected := by
    obtain ⟨τ,hτ,hst,hcard,hct⟩ := hK σ.val σ.property.1
    have he : σ.val=τ := Finset.eq_of_subset_of_card_le hst (by rw [hcard,σ.property.2])
    exact he.symm ▸ hct
  let reps := OrbitAreas.orbitReps (H := H) (T := SourceTop K n)
  have hfinite := normalizedArea_filtration_lt_top Γ μ reps (fun σ _=>hconn σ) Q hKn hj.le
  filter_upwards [ae_exists_ball_step K hact.out Γ hΓ hi hn hK hR Q hj c B hB] with t htgen
  intro ht htR
  obtain ⟨A,hnew⟩ := htgen ht htR
  have hfinite' := OrbitForms.normalizedArea_step_lt_top Γ μ reps (fun σ _=>hconn σ) Q hKn hj A
  have hgain := normalizedArea_surgery_gain (n := n) Γ hΓaut (Q.pair (j+1)) (Q.pair j) A.result
    μ hμ j B hB.isOpen.measurableSet
    (ballWindow K Γ hΓ (n := n) c (Iio t)) (ballWindow K Γ hΓ (n := n) c {t})
    (by
      intro x h
      unfold activeWindow
      split_ifs
      · rw [ballWindow_push K hact.out Γ hΓ hi n]
        exact measurable_ballWindow K Γ hΓ hn hK (h•c) (Iio t) measurableSet_Iio
      · exact MeasurableSet.empty)
    (by
      intro x h k hhk
      have hsub : ballWindow K Γ hΓ (n := n) c (Iio t)⊆ballWindow K Γ hΓ (n := n) c (Iic R) :=
        fun _ hp=>⟨hp.1,hp.2.le.trans htR⟩
      exact (hdisj x hhk).mono (activeWindow_mono hsub B h x) (activeWindow_mono hsub B k x)) hnew
  have hle := nearMinimum_local_comparison hfinite
    (ennreal_nearMinimum_of_real hfinite.ne hfinite'.ne hε (hmin j hj A)) hgain
  simpa only [localOriginalArea_ballWindow,Set.preimage,Set.mem_Iio,Set.mem_singleton_iff] using hle
end
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hn hK in
lemma ae_local_ball_closed_eq_open
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)) (j : ℕ) (c : FinProbability Y) :
    ∀ᵐ t : ℝ,∀ (σ : SourceTop K n) x,
      localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v≤t} x =
      localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v<t} x := by
  let : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
  let : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
  let : Countable (SourceTop K n) :=
    inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
  apply ae_all_iff.mpr
  intro σ
  let f (x : X) := Q.P.val x∩sourceInterior σ.val
  have hf : IsLocallyConstant f := Q.P.localConstancy_inter (simplexVertices σ.val)
    ⟨σ.val,σ.property.1,rfl⟩ _ intrinsicInterior_subset
  let : Finite (Set.range f) := hf.range_finite.to_subtype
  let m := originalAreaMeasure (simplexGraph Γ σ.val σ.property.2) σ.val σ.property.2 j
  have ha (A : Set.range f) : ∀ᵐ t : ℝ,
      m (A.val∩{v | centerDistance Γ hΓ K n c v≤t}) =
      m (A.val∩{v | centerDistance Γ hΓ K n c v<t}) := by
    exact ae_iff.mpr ((countable_ball_area_jumps m A.val
      (measurable_centerDistance K Γ hΓ hn hK c)).measure_zero volume)
  filter_upwards [ae_all_iff.mpr ha] with t ht
  intro x
  simpa only [localOriginalArea_eq_measure,f,m] using ht ⟨f x,Set.mem_range_self x⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X] [MeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
def ballMass
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (μ : Measure X) (B : Set X) (j : ℕ) (c : FinProbability Y) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in B,∑' σ : SourceTop K n,localOriginalArea Γ Q σ j
    {v | centerDistance Γ hΓ K n c v≤t} x ∂μ
lemma ballMass_mono
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (μ : Measure X) (B : Set X) (j : ℕ) (c : FinProbability Y) :
    Monotone (ballMass (n := n) Γ hΓ Q μ B j c) := by
  intro s t hst
  unfold ballMass
  apply lintegral_mono
  intro x
  apply ENNReal.tsum_le_tsum
  intro σ
  simp only [localOriginalArea_eq_measure]
  exact measure_mono fun _ hp=>⟨hp.1,hp.2.trans hst⟩
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_BallComparison

section Mod_GraphCounting
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem ballMass_recurrence (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
    (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n)
    (hmin : Q.NearMinimal (realizationDistance Γ hΓ K n) R
      (fun d P=>(normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) P d).toReal) ε)
    {j : ℕ} (hj : j<n) (c : FinProbability Y) (B : Set X) (hB : IsClopen B)
    (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) h x)
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) k x)))
    (r b : ℝ) (hr : 0≤r) (hb : b≤R) :
    (∫⁻ t in Ioo r b,ballMass (n := n) Γ hΓ (Q.pair j) μ B j c t) ≤
      ballMass (n := n) Γ hΓ (Q.pair (j+1)) μ B (j+1) c b +
        ENNReal.ofReal ε * ENNReal.ofReal (b-r) := by
  have hcomp := ae_open_ball_comparison Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin hj c B hB hdisj
  have heq := ae_local_ball_closed_eq_open Γ hΓ hn hK (Q.pair j) j c
  have hlocal : ∀ᵐ t ∂volume.restrict (Ioo r b),
      ballMass (n := n) Γ hΓ (Q.pair j) μ B j c t ≤
      (∫⁻ x in B,∑' σ : SourceTop K n,localOriginalArea Γ (Q.pair (j+1)) σ j
        {v | centerDistance Γ hΓ K n c v=t} x ∂μ)+ENNReal.ofReal ε := by
    filter_upwards [ae_restrict_of_ae hcomp,ae_restrict_of_ae heq,
      ae_restrict_mem measurableSet_Ioo] with t ht he htb
    have hc := ht (hr.trans_lt htb.1) (htb.2.le.trans hb)
    simpa only [ballMass,he] using hc
  have hdim : ∀ x t,t∈((Q.pair (j+1)).T.val x).complex.faces →
      convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair (j+1)).P.val x → t.card≤j+1+1 := by
    intro x t ht htp
    apply (Q.point x).dimension_bound _ (by omega) ht htp
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨τ,hτ,hst,hcard,-⟩ := hK s hs
    exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
  have hco := integrated_marked_ball_coarea Γ hΓ (Q.pair (j+1)) μ B c hn
    (j+1) (by omega) hdim r b
  simp only [Nat.add_sub_cancel] at hco
  calc
    _ ≤ ∫⁻ t in Ioo r b, (∫⁻ x in B,∑' σ : SourceTop K n,
          localOriginalArea Γ (Q.pair (j+1)) σ j
            {v | centerDistance Γ hΓ K n c v=t} x ∂μ)+ENNReal.ofReal ε :=
      lintegral_mono_ae hlocal
    _ = (∫⁻ t in Ioo r b, ∫⁻ x in B,∑' σ : SourceTop K n,
          localOriginalArea Γ (Q.pair (j+1)) σ j
            {v | centerDistance Γ hΓ K n c v=t} x ∂μ) +
        ENNReal.ofReal ε * ENNReal.ofReal (b-r) := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,
        Measure.restrict_apply_univ,Real.volume_Ioo]
    _ ≤ _ := add_le_add hco le_rfl
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
def localTops (c : FinProbability Y) (b : ℝ) : Set (SourceTop K n) :=
  {σ | (sourceInterior σ.val∩{v | centerDistance Γ hΓ K n c v≤b}).Nonempty}
include hn hK in
lemma localTops_finite (c : FinProbability Y) (b : ℝ) (hb : 0≤b) :
    (localTops (K := K) (n := n) Γ hΓ c b).Finite := by
  have hconn (σ : Finset Y) (hs : σ∈K.faces ∧ σ.card=n+1) :
      (Γ.induce (σ : Set Y)).Connected := by
    obtain ⟨τ,hτ,hστ,hcard,hct⟩ := hK σ hs.1
    have he : σ=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,hs.2])
    exact he.symm ▸ hct
  have hfin := finitely_many_meeting_top_simplices Γ hΓ hn
    {σ : Finset Y | σ∈K.faces ∧ σ.card=n+1} (fun σ hs=>⟨hs.2,hconn σ hs⟩) c b hb
  apply (hfin.preimage (show Function.Injective (fun σ : SourceTop K n=>σ.val) from Subtype.val_injective).injOn).subset
  rintro σ ⟨v,hv,hvb⟩
  refine ⟨σ.property,?_⟩
  have hvK := (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
    (show simplexVertices σ.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces from
      ⟨σ.val,σ.property.1,rfl⟩) (intrinsicInterior_subset hv)
  let p := pointProbability K ⟨v,hvK⟩
  have hp : p.coeff=v := pointProbability_coeff K ⟨v,hvK⟩
  refine ⟨p,?_,?_⟩
  · rw [hp]
    exact support_of_mem_sourceInterior σ.val hv
  · rw [← centerDistance_apply Γ hΓ K n c p (pointProbability_face K ⟨v,hvK⟩),hp]
    exact hvb
include hn hK in
lemma ballMass_lt_top
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (μ : Measure X) [IsFiniteMeasure μ] (B : Set X) (j : ℕ)
    (hd : ∀ x t,t∈(Q.T.val x).complex.faces →
      convexHull ℝ (t : Set (Y →₀ ℝ))⊆Q.P.val x → t.card≤j+1)
    (c : FinProbability Y) (b : ℝ) (hb : 0≤b) :
    ballMass (n := n) Γ hΓ Q μ B j c b<∞ := by
  let F := (localTops_finite Γ hΓ hn hK c b hb).toFinset
  have hzero (σ : SourceTop K n) (hσ : σ∉F) (x : X) :
      localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v≤b} x=0 := by
    rw [localOriginalArea_eq_measure]
    have he : (Q.P.val x∩sourceInterior σ.val)∩{v | centerDistance Γ hΓ K n c v≤b}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨⟨_,hv⟩,hr⟩
      exact hσ ((localTops_finite Γ hΓ hn hK c b hb).mem_toFinset.mpr ⟨v,hv,hr⟩)
    rw [he,measure_empty]
  have hle (x : X) : (∑' σ : SourceTop K n,
        localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v≤b} x) ≤
      ∑ σ∈F,originalArea Γ Q σ j x := by
    rw [tsum_eq_sum (s := F) (fun σ hσ=>hzero σ hσ x)]
    apply Finset.sum_le_sum
    intro σ _
    rw [localOriginalArea_eq_measure,originalArea_eq_measure]
    exact measure_mono Set.inter_subset_left
  apply lt_of_le_of_lt (lintegral_mono hle)
  rw [lintegral_finsetSum F (fun σ _=>(originalArea_locallyConstant Γ Q σ j).continuous.measurable)]
  apply ENNReal.sum_lt_top.mpr
  intro σ _
  apply IsLocallyConstant.lintegral_lt_top (originalArea_locallyConstant Γ Q σ j)
  intro x
  apply originalArea_lt_top Γ Q σ _ j x (hd x)
  obtain ⟨τ,hτ,hστ,hcard,hct⟩ := hK σ.val σ.property.1
  have he : σ.val=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,σ.property.2])
  exact he.symm ▸ hct
end Sparse.GraphGeometry
namespace Sparse.GraphCounting
open SimpleGraph
variable {Y : Type*} (Γ : SimpleGraph Y)
lemma extend_tour [DecidableEq Y] {v a b : Y} (p : Γ.Walk v v)
    (ha : a ∈ p.support) (hab : Γ.Adj a b) :
    ∃ q : Γ.Walk v v, q.length = p.length+2 ∧
      q.support.toFinset = insert b p.support.toFinset := by
  let q := (p.takeUntil a ha).append
    ((hab.toWalk.append hab.symm.toWalk).append (p.dropUntil a ha))
  refine ⟨q, ?_, ?_⟩
  · have hl := congrArg SimpleGraph.Walk.length (p.take_spec ha)
    simp only [Walk.length_append] at hl
    simp only [q, Walk.length_append, Adj.length_toWalk]
    omega
  · ext y
    have hm := congrArg (fun r : Γ.Walk v v => y ∈ r.support) (p.take_spec ha)
    simp only [Walk.mem_support_append_iff] at hm
    simp only [q, List.mem_toFinset, Finset.mem_insert, Walk.mem_support_append_iff,
      Adj.support_toWalk, List.mem_cons]
    have haa : a ∈ (p.takeUntil a ha).support := Walk.end_mem_support _
    have hh : y = a → y ∈ (p.takeUntil a ha).support := fun h => h ▸ haa
    tauto
lemma exists_tour_of_card [Fintype Y] [DecidableEq Y] (hΓ : Γ.Connected) (v : Y)
    (k : ℕ) (hk : k < Fintype.card Y) :
    ∃ p : Γ.Walk v v, p.length = 2*k ∧ p.support.toFinset.card = k+1 := by
  induction k with
  | zero => exact ⟨.nil, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,hpc⟩ := ih (by omega)
    have hs : p.support.toFinset ≠ Finset.univ := by
      intro he
      have hcc := congrArg Finset.card he
      simp only [Finset.card_univ,hpc] at hcc
      omega
    have hex : ∃ b, b ∉ p.support.toFinset := by
      by_contra! ht
      exact hs (Finset.eq_univ_of_forall ht)
    obtain ⟨b,hb⟩ := hex
    obtain ⟨r⟩ := hΓ.preconnected v b
    obtain ⟨d,_,hd1,hd2⟩ := r.exists_boundary_dart
      (p.support.toFinset : Set Y) (by simp) hb
    obtain ⟨q,hq,hqs⟩ := extend_tour Γ p (by simpa using hd1) d.adj
    refine ⟨q, by omega, ?_⟩
    rw [hqs,Finset.card_insert_of_notMem hd2,hpc]
theorem exists_covering_tour [Fintype Y] [DecidableEq Y] (hΓ : Γ.Connected)
    (v : Y) : ∃ p : Γ.Walk v v,
      p.length = 2*(Fintype.card Y-1) ∧ p.support.toFinset = Finset.univ := by
  have hn : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨p,hp,hpc⟩ := exists_tour_of_card Γ hΓ v (Fintype.card Y-1) (by omega)
  refine ⟨p,hp,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_⟩
  simp only [Finset.card_univ,hpc]
  omega
lemma connected_set_tour [DecidableEq Y] (s : Finset Y) (hc : (Γ.induce (s : Set Y)).Connected)
    (v : Y) (hv : v ∈ s) {n : ℕ} (hs : s.card=n+1) :
    ∃ p : Γ.Walk v v, p.length=2*n ∧ p.support.toFinset=s := by
  obtain ⟨p,hp,hps⟩ := exists_covering_tour (Γ.induce (s : Set Y)) hc ⟨v,hv⟩
  let f := (SimpleGraph.Embedding.induce (G := Γ) (s : Set Y)).toHom
  refine ⟨p.map f, ?_, ?_⟩
  · change (p.map f).length = 2*n
    rw [Walk.length_map,hp]
    have hcard : Fintype.card (s : Set Y) = s.card :=
      Fintype.card_of_subtype s (fun _ => Iff.rfl)
    rw [hcard,hs,Nat.add_sub_cancel]
  · change (p.map f).support.toFinset = s
    rw [Walk.support_map]
    ext y
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact a.property
    · intro hy
      refine ⟨⟨y,hy⟩,?_,rfl⟩
      have hm : (⟨y,hy⟩ : (s : Set Y)) ∈ p.support.toFinset := hps ▸ Finset.mem_univ _
      exact List.mem_toFinset.mp hm
abbrev BasedWalk (v : Y) (n : ℕ) := {p : (b : Y) × Γ.Walk v b // p.2.length = n}
lemma basedWalk_zero_subsingleton (v : Y) : Subsingleton (BasedWalk Γ v 0) := by
  refine ⟨?_⟩
  rintro ⟨⟨b,p⟩,hp⟩ ⟨⟨c,q⟩,hq⟩
  have hb := p.eq_of_length_eq_zero hp
  have hc := q.eq_of_length_eq_zero hq
  subst b
  subst c
  have he : p = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hp)
  have hf : q = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hq)
  subst p
  subst q
  rfl
def basedWalkSucc (v : Y) (n : ℕ) :
    BasedWalk Γ v (n+1) → (w : Γ.neighborSet v) × BasedWalk Γ w n
  | ⟨⟨_,.cons h p⟩,hl⟩ => ⟨⟨_,h⟩,⟨⟨_,p⟩,by simpa using hl⟩⟩
def basedWalkCons (v : Y) (n : ℕ) :
    ((w : Γ.neighborSet v) × BasedWalk Γ w n) → BasedWalk Γ v (n+1)
  | ⟨⟨w,h⟩,⟨⟨b,p⟩,hp⟩⟩ => ⟨⟨b,.cons h p⟩,by change p.length+1=n+1; change p.length=n at hp; omega⟩
lemma basedWalkSucc_injective (v : Y) (n : ℕ) :
    Function.Injective (basedWalkSucc Γ v n) := by
  apply Function.LeftInverse.injective (g := basedWalkCons Γ v n)
  rintro ⟨⟨b,p⟩,hp⟩
  cases p with
  | nil => simp at hp
  | cons h p => rfl
lemma basedWalk_finite [Γ.LocallyFinite] (v : Y) (n : ℕ) : Finite (BasedWalk Γ v n) := by
  induction n generalizing v with
  | zero =>
    let := basedWalk_zero_subsingleton Γ v
    infer_instance
  | succ n ih =>
    let : ∀ w : Γ.neighborSet v, Finite (BasedWalk Γ w n) := fun w => ih w
    exact Finite.of_injective _ (basedWalkSucc_injective Γ v n)
lemma basedWalk_card_le [Γ.LocallyFinite] (D : ℕ)
    (hD : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (v : Y) (n : ℕ) :
    Nat.card (BasedWalk Γ v n) ≤ D^n := by
  induction n generalizing v with
  | zero =>
    let := basedWalk_zero_subsingleton Γ v
    rw [Nat.card_of_subsingleton (⟨⟨v,.nil⟩,rfl⟩ : BasedWalk Γ v 0)]
    simp
  | succ n ih =>
    let : ∀ w : Γ.neighborSet v, Fintype (BasedWalk Γ w n) :=
      fun w => @Fintype.ofFinite _ (basedWalk_finite Γ w n)
    have hc := Nat.card_le_card_of_injective _ (basedWalkSucc_injective Γ v n)
    rw [Nat.card_eq_fintype_card (α := (w : Γ.neighborSet v) × BasedWalk Γ w n), Fintype.card_sigma] at hc
    calc Nat.card (BasedWalk Γ v (n+1)) ≤ _ := hc
         _ ≤ ∑ _w : Γ.neighborSet v, D^n := Finset.sum_le_sum fun w _ => by
           simpa only [Nat.card_eq_fintype_card] using ih w
         _ = Fintype.card (Γ.neighborSet v)*D^n := by simp
         _ ≤ D*D^n := Nat.mul_le_mul_right _ (hD v)
         _ = D^(n+1) := by rw [pow_succ, Nat.mul_comm]
abbrev ConnectedSets (v : Y) (n : ℕ) :=
  {s : Finset Y // v ∈ s ∧ s.card=n+1 ∧ (Γ.induce (s : Set Y)).Connected}
def connectedSetTour [DecidableEq Y] (v : Y) (n : ℕ) (s : ConnectedSets Γ v n) :
    Γ.Walk v v := (connected_set_tour Γ s.val s.property.2.2 v s.property.1
      s.property.2.1).choose
lemma connectedSetTour_length [DecidableEq Y] (v : Y) (n : ℕ) (s : ConnectedSets Γ v n) :
    (connectedSetTour Γ v n s).length=2*n :=
  (connected_set_tour Γ s.val s.property.2.2 v s.property.1 s.property.2.1).choose_spec.1
lemma connectedSetTour_support [DecidableEq Y] (v : Y) (n : ℕ) (s : ConnectedSets Γ v n) :
    (connectedSetTour Γ v n s).support.toFinset=s.val :=
  (connected_set_tour Γ s.val s.property.2.2 v s.property.1 s.property.2.1).choose_spec.2
def connectedSetEncoding [DecidableEq Y] (v : Y) (n : ℕ) :
    ConnectedSets Γ v n → BasedWalk Γ v (2*n) :=
  fun s => ⟨⟨v,connectedSetTour Γ v n s⟩,connectedSetTour_length Γ v n s⟩
lemma connectedSetEncoding_injective [DecidableEq Y] (v : Y) (n : ℕ) :
    Function.Injective (connectedSetEncoding Γ v n) := by
  intro s t he
  have hs := congrArg (fun w : BasedWalk Γ v (2*n) => w.val.2.support.toFinset) he
  change (connectedSetTour Γ v n s).support.toFinset =
    (connectedSetTour Γ v n t).support.toFinset at hs
  rw [connectedSetTour_support,connectedSetTour_support] at hs
  exact Subtype.ext hs
lemma connectedSets_finite [Γ.LocallyFinite] (v : Y) (n : ℕ) : Finite (ConnectedSets Γ v n) := by
  classical
  let := basedWalk_finite Γ v (2*n)
  exact Finite.of_injective _ (connectedSetEncoding_injective Γ v n)
theorem connectedSets_card_le [Γ.LocallyFinite] (D : ℕ)
    (hD : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (v : Y) (n : ℕ) :
    Nat.card (ConnectedSets Γ v n) ≤ D^(2*n) := by
  classical
  let := basedWalk_finite Γ v (2*n)
  exact (Nat.card_le_card_of_injective _ (connectedSetEncoding_injective Γ v n)).trans
    (basedWalk_card_le Γ D hD v (2*n))
end Sparse.GraphCounting
namespace Sparse.GraphGeometry
open Set Finset
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
lemma neighborhood_card_bound (D : ℕ) (hD : 2 ≤ D)
    (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (v : Y) :
    (neighborhood Γ k v).card + 1 ≤ D^(k+1) := by
  induction k generalizing v with
  | zero => simpa [neighborhood] using hD
  | succ k ih =>
    have hi : ((Γ.neighborFinset v).biUnion (neighborhood Γ k)).card ≤
        ∑ w ∈ Γ.neighborFinset v, (neighborhood Γ k w).card := Finset.card_biUnion_le
    have hn : (Γ.neighborFinset v).card ≤ D := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact hdeg v
    have hp := Finset.card_insert_le v ((Γ.neighborFinset v).biUnion (neighborhood Γ k))
    have hexp : 1 ≤ D^(k+1) := Nat.one_le_pow _ _ (by omega)
    have hraw : (neighborhood Γ (k+1) v).card + 1 ≤
        2 + (Γ.neighborFinset v).card * (D^(k+1)-1) := by
      change (insert v ((Γ.neighborFinset v).biUnion (neighborhood Γ k))).card +1 ≤ _
      have hb : (∑ w ∈ Γ.neighborFinset v, (neighborhood Γ k w).card) ≤
          (Γ.neighborFinset v).card * (D^(k+1)-1) := by
        calc
          _ ≤ ∑ _w ∈ Γ.neighborFinset v, (D^(k+1)-1) :=
            Finset.sum_le_sum fun w _ => by have hh := ih w; omega
          _ = _ := by simp
      omega
    calc
      _ ≤ 2 + (Γ.neighborFinset v).card * (D^(k+1)-1) := hraw
      _ ≤ 2 + D * (D^(k+1)-1) := by gcongr
      _ ≤ D * D^(k+1) := by
        have heq : D^(k+1)-1+1 = D^(k+1) := Nat.sub_add_cancel hexp
        nlinarith
      _ = D^(k+1+1) := (pow_succ' D (k+1)).symm
lemma neighborhood_card_le (D : ℕ) (hD : 2 ≤ D)
    (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (v : Y) :
    (neighborhood Γ k v).card ≤ D^(k+1) := by
  have h := neighborhood_card_bound Γ D hD hdeg k v
  omega
lemma supportNeighborhood_card_le (D : ℕ) (hD : 2 ≤ D)
    (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (k : ℕ) (A : Finset Y) :
    (A.biUnion (neighborhood Γ k)).card ≤ A.card * D^(k+1) := by
  calc
    _ ≤ ∑ v ∈ A, (neighborhood Γ k v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ A, D^(k+1) := Finset.sum_le_sum fun v _ =>
      neighborhood_card_le Γ D hD hdeg k v
    _ = _ := by simp
end Sparse.GraphGeometry
namespace Sparse.GraphCounting
open Set Finset
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
abbrev ConnectedThrough (B : Finset Y) (n : ℕ) :=
  {s : Finset Y // s.card = n+1 ∧ (Γ.induce (s : Set Y)).Connected ∧
    ∃ v ∈ B, v ∈ s}
noncomputable def throughEncoding (B : Finset Y) (n : ℕ) :
    ConnectedThrough Γ B n → (v : B) × ConnectedSets Γ v n := fun s =>
  ⟨⟨s.property.2.2.choose,s.property.2.2.choose_spec.1⟩,
    ⟨s.val,s.property.2.2.choose_spec.2,s.property.1,s.property.2.1⟩⟩
omit [DecidableEq Y] [Γ.LocallyFinite] in
lemma throughEncoding_injective (B : Finset Y) (n : ℕ) :
    Function.Injective (throughEncoding Γ B n) := by
  intro s t h
  exact Subtype.ext (congrArg (fun p : (v : B) × ConnectedSets Γ v n => p.2.val) h)
omit [DecidableEq Y] in
lemma connectedThrough_finite (B : Finset Y) (n : ℕ) :
    Finite (ConnectedThrough Γ B n) := by
  let : ∀ v : B, Finite (ConnectedSets Γ v n) := fun v => connectedSets_finite Γ v n
  exact Finite.of_injective _ (throughEncoding_injective Γ B n)
omit [DecidableEq Y] in
theorem connectedThrough_card_le (D : ℕ)
    (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) (B : Finset Y) (n : ℕ) :
    Nat.card (ConnectedThrough Γ B n) ≤ B.card * D^(2*n) := by
  let : ∀ v : B, Fintype (ConnectedSets Γ v n) :=
    fun v => @Fintype.ofFinite _ (connectedSets_finite Γ v n)
  have hc := Nat.card_le_card_of_injective _ (throughEncoding_injective Γ B n)
  rw [Nat.card_eq_fintype_card (α := (v : B) × ConnectedSets Γ v n),Fintype.card_sigma] at hc
  calc
    _ ≤ _ := hc
    _ ≤ ∑ _v : B, D^(2*n) := by
      apply Finset.sum_le_sum
      intro v _
      simpa only [Nat.card_eq_fintype_card] using connectedSets_card_le Γ D hdeg v n
    _ = _ := by simp
end Sparse.GraphCounting
namespace Sparse.GraphGeometry
open FinProbability
variable {Y : Type*} (Γ : SimpleGraph Y) [DecidableEq Y] [Γ.LocallyFinite]
lemma meeting_simplex_contact (hΓ : Γ.Connected) {n : ℕ} (hn : 0<n)
    (c p : FinProbability Y) (σ : Finset Y) (hp : p.coeff.support ⊆ σ)
    (s : ℝ) (hs : 0 ≤ s)
    (hball : @rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n c p ≤ s) :
    ∃ v ∈ c.coeff.support.biUnion (neighborhood Γ ⌊s * Real.sqrt (n : ℝ)⌋₊), v ∈ σ := by
  let : MetricSpace Y := graphMetric Γ hΓ
  obtain ⟨a,ha,v,hv,hav⟩ := support_distance_rho hn c p
  have hle : (Γ.dist a v : ℝ) ≤ s * Real.sqrt (n : ℝ) := by
    change (Γ.dist a v : ℝ) ≤ Real.sqrt (n : ℝ) * rho n c p at hav
    calc _ ≤ Real.sqrt (n : ℝ) * rho n c p := hav
         _ ≤ Real.sqrt (n : ℝ) * s := mul_le_mul_of_nonneg_left hball (Real.sqrt_nonneg _)
         _ = _ := mul_comm _ _
  exact ⟨v,Finset.mem_biUnion.mpr ⟨a,ha,dist_le_mem_neighborhood Γ hΓ
    ((Nat.le_floor_iff (mul_nonneg hs (Real.sqrt_nonneg _))).mpr hle)⟩,hp hv⟩
abbrev MeetingTops (hΓ : Γ.Connected) (n : ℕ) (tops : Set (Finset Y))
    (c : FinProbability Y) (s : ℝ) :=
  {σ : Finset Y // σ ∈ tops ∧ ∃ p : FinProbability Y, p.coeff.support ⊆ σ ∧
    @rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n c p ≤ s}
theorem meetingTops_card_le (hΓ : Γ.Connected) (D : ℕ) (hD : 2 ≤ D)
    (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) {n : ℕ} (hn : 0<n)
    (tops : Set (Finset Y))
    (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
    (c : FinProbability Y) (s : ℝ) (hs : 0 ≤ s) :
    Nat.card (MeetingTops Γ hΓ n tops c s) ≤
      c.coeff.support.card * D^(⌊s * Real.sqrt (n : ℝ)⌋₊+1) * D^(2*n) := by
  let B := c.coeff.support.biUnion (neighborhood Γ ⌊s * Real.sqrt (n : ℝ)⌋₊)
  let f : MeetingTops Γ hΓ n tops c s → GraphCounting.ConnectedThrough Γ B n := fun σ =>
    ⟨σ.val,(htop σ.val σ.property.1).1,(htop σ.val σ.property.1).2,by
      obtain ⟨p,hp,hball⟩ := σ.property.2
      exact meeting_simplex_contact Γ hΓ hn c p σ.val hp s hs hball⟩
  have hf : Function.Injective f := by
    intro σ τ h
    apply Subtype.ext
    exact congrArg (fun x : GraphCounting.ConnectedThrough Γ B n => x.val) h
  have : Finite (GraphCounting.ConnectedThrough Γ B n) :=
    GraphCounting.connectedThrough_finite Γ B n
  calc
    _ ≤ Nat.card (GraphCounting.ConnectedThrough Γ B n) := Nat.card_le_card_of_injective f hf
    _ ≤ B.card * D^(2*n) := GraphCounting.connectedThrough_card_le Γ D hdeg B n
    _ ≤ _ := Nat.mul_le_mul_right _ (supportNeighborhood_card_le Γ D hD hdeg _ _)
theorem meetingTops_card_le_uniform (hΓ : Γ.Connected) (D : ℕ) (hD : 2 ≤ D)
    (hdeg : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D) {n : ℕ} (hn : 0<n)
    (tops : Set (Finset Y))
    (htop : ∀ σ∈tops, σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected)
    (c : FinProbability Y) (hc : c.coeff.support.card ≤ n+1) (s : ℝ) (hs : 0 ≤ s) :
    Nat.card (MeetingTops Γ hΓ n tops c s) ≤
      (n+1) * D^(⌊s * Real.sqrt (n : ℝ)⌋₊+1) * D^(2*n) := by
  exact (meetingTops_card_le Γ hΓ D hD hdeg hn tops htop c s hs).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_GraphCounting

section Mod_VolumeBounds
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse
noncomputable def dividedPower (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n / (n.factorial : ℝ)
noncomputable def slicingError (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, dividedPower (i + 1) t
lemma continuous_dividedPower (n : ℕ) : Continuous (dividedPower n) := by
  unfold dividedPower
  fun_prop
lemma continuous_slicingError (n : ℕ) : Continuous (slicingError n) := by
  unfold slicingError
  exact continuous_finsetSum _ fun _ _ => continuous_dividedPower _
@[simp] lemma dividedPower_zero (t : ℝ) : dividedPower 0 t = 1 := by
  simp [dividedPower]
@[simp] lemma slicingError_zero (t : ℝ) : slicingError 0 t = 0 := by
  simp [slicingError]
@[simp] lemma dividedPower_one (t : ℝ) : dividedPower 1 t = t := by
  simp [dividedPower]
lemma integral_dividedPower (n : ℕ) (b : ℝ) :
    (∫ t in 0..b, dividedPower n t) = dividedPower (n + 1) b := by
  unfold dividedPower
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, div_div, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
lemma integral_slicingError (n : ℕ) (b : ℝ) :
    (∫ t in 0..b, slicingError n t) + b = slicingError (n + 1) b := by
  unfold slicingError
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_dividedPower (i + 1)).intervalIntegrable 0 b)]
  simp only [integral_dividedPower]
  rw [Finset.sum_range_succ']
  simp only [zero_add, dividedPower_one]
lemma integral_slicing_lower (n : ℕ) (b c ε : ℝ) :
    (∫ t in 0..b, c * dividedPower n t - ε * slicingError n t) - ε * b =
      c * dividedPower (n + 1) b - ε * slicingError (n + 1) b := by
  have hc : IntervalIntegrable (fun t => c * dividedPower n t) volume 0 b :=
    (continuous_const.mul (continuous_dividedPower n)).intervalIntegrable 0 b
  have he : IntervalIntegrable (fun t => ε * slicingError n t) volume 0 b :=
    (continuous_const.mul (continuous_slicingError n)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_sub hc he,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_dividedPower]
  have h := integral_slicingError n b
  rw [← h]
  ring
theorem iterated_slicing_lower_bound
    (M : ℕ → ℝ → ℝ) (n : ℕ) (L ε : ℝ)
    (hmono : ∀ k, Monotone (M k))
    (hstep : ∀ k < n, ∀ b ∈ Set.Icc 0 L,
      (∫ t in 0..b, M k t) - ε * b ≤ M (k + 1) b) :
    ∀ k ≤ n, ∀ b ∈ Set.Icc 0 L,
      M 0 0 * dividedPower k b - ε * slicingError k b ≤ M k b := by
  intro k
  induction k with
  | zero =>
      intro _ b hb
      simpa using hmono 0 hb.1
  | succ k ih =>
      intro hk b hb
      have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
      have hm :
          (∫ t in 0..b, M 0 0 * dividedPower k t - ε * slicingError k t) ≤
            ∫ t in 0..b, M k t := by
        apply intervalIntegral.integral_mono_on hb.1
          (((continuous_const.mul (continuous_dividedPower k)).sub
            (continuous_const.mul (continuous_slicingError k))).intervalIntegrable 0 b)
          (hmono k).intervalIntegrable
        intro t ht
        exact ih hk' t ⟨ht.1, ht.2.trans hb.2⟩
      have hs := hstep k (Nat.lt_of_succ_le hk) b hb
      rw [← integral_slicing_lower k b (M 0 0) ε]
      linarith
theorem absorb_nonempty_probability
    (A V μ M ε E : ℝ) (hVA : V < A) (hV : 0 ≤ V)
    (hμM : μ ≤ M) (hbound : A * M ≤ V * μ + ε * E) :
    M ≤ E / (A - V) * ε := by
  have hpos : 0 < A - V := sub_pos.mpr hVA
  have hmul : V * μ ≤ V * M := mul_le_mul_of_nonneg_left hμM hV
  have h : (A - V) * M ≤ ε * E := by nlinarith
  have h' : M ≤ (ε * E) / (A - V) := (le_div_iff₀ hpos).2 (by nlinarith)
  convert h' using 1
  ring
def volumeThreshold (D : ℕ) : ℕ := (4 * D ^ 3 + D + 3) ^ 2
lemma square_succ_le_two_pow {t : ℕ} (ht : 6 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
      rw [pow_succ (2 : ℕ) t]
      have hsq : (t + 1 + 1) ^ 2 ≤ 2 * (t + 1) ^ 2 := by nlinarith
      omega
lemma real_sqrt_lt_nat_sqrt_succ (n : ℕ) :
    Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hn : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' n
  have ht : (0 : ℝ) ≤ Nat.sqrt n := Nat.cast_nonneg _
  nlinarith [Real.sqrt_nonneg (n : ℝ)]
lemma floor_radius_sqrt_bound (D n : ℕ) :
    ⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ ≤
      4 * D ^ 2 * (Nat.sqrt n + 1) := by
  have hnonneg : 0 ≤ (4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ) := by positivity
  have hfloor := Nat.floor_le hnonneg
  have hroot := (real_sqrt_lt_nat_sqrt_succ n).le
  have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : (0 : ℝ) ≤ 4 * (D : ℝ) ^ 2)
  have h : (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ : ℝ) ≤
      4 * (D : ℝ) ^ 2 * ((Nat.sqrt n : ℝ) + 1) := hfloor.trans hmul
  exact_mod_cast h
theorem exponential_volume_margin (D n : ℕ) (hD : 2 ≤ D)
    (hn : volumeThreshold D ≤ n) :
    (n + 1) * D ^ (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) < 2 ^ n := by
  let t := Nat.sqrt n
  have ht : 4 * D ^ 3 + D + 3 ≤ t := Nat.le_sqrt'.mpr hn
  have htp : 6 ≤ t := by
    have hcube : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D (by omega)
    omega
  have hnt : n + 1 ≤ 2 ^ t :=
    (Nat.succ_le_succ_sqrt' n).trans (square_succ_le_two_pow htp)
  have hfloor := floor_radius_sqrt_bound D n
  have hbase : D ≤ 2 ^ D := (Nat.lt_two_pow_self (n := D)).le
  have hexp : t + D * (4 * D ^ 2 * (t + 1) + 1) < t ^ 2 := by
    have h1 : (4 * D ^ 3 + D + 3) * t ≤ t * t := Nat.mul_le_mul_right t ht
    have h2 : 4 * D ^ 3 + D + 3 ≤ 3 * t := by omega
    nlinarith
  calc
    (n + 1) * D ^ (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1)
        ≤ 2 ^ t * (2 ^ D) ^ (4 * D ^ 2 * (t + 1) + 1) := by
          apply Nat.mul_le_mul hnt
          exact (Nat.pow_le_pow_left hbase _).trans
            (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right hfloor 1))
    _ = 2 ^ (t + D * (4 * D ^ 2 * (t + 1) + 1)) := by
      rw [← pow_mul, ← pow_add]
    _ < 2 ^ (t ^ 2) := Nat.pow_lt_pow_right (by omega) hexp
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sqrt_le' n)
theorem strict_volume_margin (D n : ℕ) (hD : 2 ≤ D)
    (hn : volumeThreshold D ≤ n) :
    ((n + 1 : ℕ) : ℝ) * (D : ℝ) ^
       (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) *
       (D : ℝ) ^ (2 * n) / (n.factorial : ℝ) <
      (2 * (D : ℝ) ^ 2) ^ n / (n.factorial : ℝ) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply (div_lt_div_iff_of_pos_right hf).2
  have h := exponential_volume_margin D n hD hn
  have hc : ((n + 1 : ℕ) : ℝ) * (D : ℝ) ^
      (⌊(4 * (D : ℝ) ^ 2) * Real.sqrt (n : ℝ)⌋₊ + 1) < (2 : ℝ) ^ n := by
    exact_mod_cast h
  have hDp : (0 : ℝ) < (D : ℝ) ^ (2 * n) := by positivity
  have hm := mul_lt_mul_of_pos_right hc hDp
  simpa only [mul_pow, pow_mul] using hm
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X] [MeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
omit [DecidableEq Y] [Γ.LocallyFinite] in
include hK in
lemma sourceTop_connected (σ : SourceTop K n) : (Γ.induce (σ.val : Set Y)).Connected := by
  obtain ⟨τ,_,hστ,hcard,hct⟩ := hK σ.val σ.property.1
  have he : σ.val=τ := Finset.eq_of_subset_of_card_le hστ (by rw [hcard,σ.property.2])
  exact he.symm ▸ hct
omit [MeasurableSpace X] [Γ.LocallyFinite] in
include hK in
lemma localOriginalArea_top_le
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (W : Set (Y →₀ ℝ)) (x : X) :
    localOriginalArea Γ Q σ n W x ≤ ENNReal.ofReal (1/(n.factorial : ℝ)) := by
  rw [←simplexArea_top_simplex (simplexGraph Γ σ.val σ.property.2)
    (simplexGraph_connected Γ σ.val σ.property.2 (sourceTop_connected Γ hK σ))]
  apply simplexArea_mono
  rintro _ ⟨v,⟨_,hv,_⟩,rfl⟩
  exact simplexCoordinates_full _ _ (intrinsicInterior_subset hv)
include hn hK in
lemma localTops_card_le (D : ℕ) (hD : 2≤D)
    (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
    (c : FinProbability Y) (hc : c.coeff.support.card≤n+1) (b : ℝ) (hb : 0≤b) :
    Nat.card (localTops (K := K) (n := n) Γ hΓ c b) ≤
      (n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) := by
  let tops : Set (Finset Y) := {s | s∈K.faces ∧ s.card=n+1}
  let f : localTops (K := K) (n := n) Γ hΓ c b → MeetingTops Γ hΓ n tops c b := fun σ=>by
    refine ⟨σ.val.val,σ.val.property,?_⟩
    obtain ⟨v,hv,hvb⟩ := σ.property
    have hvK := (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
      (show simplexVertices σ.val.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces from
        ⟨σ.val.val,σ.val.property.1,rfl⟩) (intrinsicInterior_subset hv)
    let p := pointProbability K ⟨v,hvK⟩
    have hp : p.coeff=v := pointProbability_coeff K ⟨v,hvK⟩
    refine ⟨p,?_,?_⟩
    · rw [hp]; exact support_of_mem_sourceInterior _ hv
    · rw [←centerDistance_apply Γ hΓ K n c p (pointProbability_face K ⟨v,hvK⟩),hp]
      exact hvb
  have hf : Function.Injective f := by
    intro σ τ h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun s : MeetingTops Γ hΓ n tops c b=>s.val) h
  have hfin := finitely_many_meeting_top_simplices Γ hΓ hn tops
    (fun s hs=>⟨hs.2,sourceTop_connected Γ hK ⟨s,hs⟩⟩) c b hb
  let : Finite (MeetingTops Γ hΓ n tops c b) := hfin.to_subtype
  exact (Nat.card_le_card_of_injective f hf).trans
    (meetingTops_card_le_uniform Γ hΓ D hD hdeg hn tops
      (fun s hs=>⟨hs.2,sourceTop_connected Γ hK ⟨s,hs⟩⟩) c hc b hb)
include hn hK in
lemma ballMass_top_bound
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (μ : Measure X) (B : Set X) (c : FinProbability Y)
    (hc : c.coeff.support.card≤n+1) (b : ℝ) (hb : 0≤b)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D) :
    ballMass (n := n) Γ hΓ Q μ B n c b ≤
      ((n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) : ℕ) *
        ENNReal.ofReal (1/(n.factorial : ℝ)) * μ B := by
  let F := (localTops_finite Γ hΓ hn hK c b hb).toFinset
  have hzero (σ : SourceTop K n) (hσ : σ∉F) (x : X) :
      localOriginalArea Γ Q σ n {v | centerDistance Γ hΓ K n c v≤b} x=0 := by
    rw [localOriginalArea_eq_measure]
    have he : (Q.P.val x∩sourceInterior σ.val)∩{v | centerDistance Γ hΓ K n c v≤b}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨⟨_,hv⟩,hr⟩
      exact hσ ((localTops_finite Γ hΓ hn hK c b hb).mem_toFinset.mpr ⟨v,hv,hr⟩)
    rw [he,measure_empty]
  have hle (x : X) : (∑' σ : SourceTop K n,
        localOriginalArea Γ Q σ n {v | centerDistance Γ hΓ K n c v≤b} x) ≤
      (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ)) := by
    rw [tsum_eq_sum (s := F) (fun σ hσ=>hzero σ hσ x)]
    simpa using Finset.sum_le_sum (s := F) (fun σ _=>localOriginalArea_top_le Γ hK Q σ _ x)
  have hcard : F.card≤(n+1)*D^(⌊b*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) := by
    have h := localTops_card_le Γ hΓ hn hK D hD hdeg c hc b hb
    simpa only [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ (localTops_finite Γ hΓ hn hK c b hb),F] using h
  calc
    _ ≤ ∫⁻ _x in B, (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ)) ∂μ := lintegral_mono hle
    _ = (F.card : ℝ≥0∞)*ENNReal.ofReal (1/(n.factorial : ℝ))*μ B := by simp
    _ ≤ _ := by gcongr
end Sparse.GraphGeometry
namespace Sparse
open Set MeasureTheory
open scoped ENNReal
lemma real_integral_of_mass_bound (F : ℝ → ℝ≥0∞) (hmono : Monotone F)
    (hfin : ∀ t,F t<∞) (r b ε : ℝ) (hrb : r≤b) (hε : 0≤ε)
    (C : ℝ≥0∞) (hC : C<∞)
    (h : (∫⁻ t in Ioo r b,F t)≤C+ENNReal.ofReal ε*ENNReal.ofReal (b-r)) :
    (∫ t in r..b,(F t).toReal)≤C.toReal+ε*(b-r) := by
  rw [intervalIntegral.integral_of_le hrb,integral_Ioc_eq_integral_Ioo,
    integral_toReal hmono.measurable.aemeasurable (Filter.Eventually.of_forall hfin)]
  have ht : C+ENNReal.ofReal ε*ENNReal.ofReal (b-r)≠∞ := by finiteness
  have hh := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_add hC.ne (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε,ENNReal.toReal_ofReal (sub_nonneg.mpr hrb)] at hh
  exact hh
theorem iterated_mass_bound (M : ℕ → ℝ → ℝ≥0∞) (n : ℕ) (r R ε : ℝ)
    (hrR : r≤R) (hε : 0≤ε) (hmono : ∀ k,Monotone (M k))
    (hfin : ∀ k t,M k t<∞)
    (hstep : ∀ k<n,∀ b∈Icc r R,
      (∫⁻ t in Ioo r b,M k t)≤M (k+1) b+ENNReal.ofReal ε*ENNReal.ofReal (b-r)) :
    (M 0 r).toReal*dividedPower n (R-r)-ε*slicingError n (R-r)≤(M n R).toReal := by
  let F : ℕ → ℝ → ℝ := fun k t=>(M k (r+t)).toReal
  have hFm k : Monotone (F k) := fun a b hab=>
    ENNReal.toReal_mono (hfin k _).ne (hmono k (add_le_add le_rfl hab))
  have hFs k (hk : k<n) b (hb : b∈Icc 0 (R-r)) :
      (∫ t in 0..b,F k t)-ε*b≤F (k+1) b := by
    have hle := real_integral_of_mass_bound (M k) (hmono k) (hfin k) r (r+b) ε
      (by linarith [hb.1]) hε (M (k+1) (r+b)) (hfin _ _) (hstep k hk _ ⟨by linarith [hb.1],by linarith [hb.2]⟩)
    have he : (∫ t in 0..b,F k t) = ∫ t in r..r+b,(M k t).toReal := by
      simpa only [F,add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := b) (fun t=>(M k t).toReal) r
    rw [he]
    dsimp [F]
    linarith
  have hi := iterated_slicing_lower_bound F n (R-r) ε hFm hFs n le_rfl (R-r)
    ⟨sub_nonneg.mpr hrR,le_rfl⟩
  simpa only [F,add_zero,add_sub_cancel] using hi
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
def ballVolumeBound (D n : ℕ) (R : ℝ) : ℝ :=
  ((n+1)*D^(⌊R*Real.sqrt (n : ℝ)⌋₊+1)*D^(2*n) : ℕ) / (n.factorial : ℝ)
include hi hn hK hΓaut in
theorem iterated_ball_volume (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
    (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n)
    (hmin : Q.NearMinimal (realizationDistance Γ hΓ K n) R
      (fun d P=>(normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) P d).toReal) ε)
    (c : FinProbability Y) (hc : c.coeff.support.card≤n+1) (B : Set X) (hB : IsClopen B)
    (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) h x)
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) k x)))
    (r : ℝ) (hr : 0≤r) (hrR : r≤R)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D) :
    dividedPower n (R-r) * (ballMass (n := n) Γ hΓ (Q.pair 0) μ B 0 c r).toReal ≤
      ballVolumeBound D n R * (μ B).toReal + ε*slicingError n (R-r) := by
  have hdim j (hj : j≤n) x t (ht : t∈((Q.pair j).T.val x).complex.faces)
      (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair j).P.val x) : t.card≤j+1 := by
    apply (Q.point x).dimension_bound _ hj ht htp
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
    exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
  let M : ℕ → ℝ → ℝ≥0∞ := fun j=>
    ballMass (n := n) Γ hΓ (Q.pair (min j n)) μ B (min j n) c
  have hmono j : Monotone (M j) := ballMass_mono Γ hΓ _ _ _ _ _
  have hfin j t : M j t<∞ := by
    apply lt_of_le_of_lt (hmono j (le_max_left t 0))
    exact ballMass_lt_top Γ hΓ hn hK _ μ B _ (hdim _ (min_le_right _ _)) c
      (max t 0) (le_max_right _ _)
  have hstep j (hj : j<n) b (hb : b∈Icc r R) :
      (∫⁻ t in Ioo r b,M j t)≤M (j+1) b+ENNReal.ofReal ε*ENNReal.ofReal (b-r) := by
    simpa only [M,min_eq_left hj.le,min_eq_left (Nat.succ_le_iff.mpr hj)] using
      ballMass_recurrence Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin hj c B hB hdisj r b hr hb.2
  have ht := iterated_mass_bound M n r R ε hrR hε hmono hfin hstep
  have htop := ballMass_top_bound Γ hΓ hn hK (Q.pair n) μ B c hc R hR.le D hD hdeg
  have htop' := ENNReal.toReal_mono (by finiteness) htop
  have hv : (ballMass (n := n) Γ hΓ (Q.pair n) μ B n c R).toReal ≤
      ballVolumeBound D n R * (μ B).toReal := by
    simpa [ballVolumeBound,ENNReal.toReal_mul,ENNReal.toReal_add,div_eq_mul_inv] using htop'
  simp only [M,min_self,zero_min] at ht
  nlinarith
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_VolumeBounds

section Mod_BallMass
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
def ballIntegrand
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (j : ℕ) (c : FinProbability Y) (t : ℝ) (x : X) : ℝ≥0∞ :=
  ∑' σ : SourceTop K n,localOriginalArea Γ Q σ j
    {v | centerDistance Γ hΓ K n c v≤t} x
omit [Γ.LocallyFinite] in
lemma localOriginalArea_eq_zero_of_not_mem_localTops
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (j : ℕ) (c : FinProbability Y) (b : ℝ) (σ : SourceTop K n)
    (hσ : σ∉localTops (K := K) (n := n) Γ hΓ c b) (x : X) :
    localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v≤b} x=0 := by
  rw [localOriginalArea_eq_measure]
  have he : (Q.P.val x∩sourceInterior σ.val)∩{v | centerDistance Γ hΓ K n c v≤b}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro v ⟨⟨_,hv⟩,hr⟩
    exact hσ ⟨v,hv,hr⟩
  rw [he,measure_empty]
include hn hK in
lemma ballIntegrand_locallyConstant
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (j : ℕ) (c : FinProbability Y) (b : ℝ) (hb : 0≤b) :
    IsLocallyConstant (ballIntegrand (n := n) Γ hΓ Q j c b) := by
  let F := (localTops_finite Γ hΓ hn hK c b hb).toFinset
  have he (x : X) : ballIntegrand (n := n) Γ hΓ Q j c b x =
      ∑ σ∈F,localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v≤b} x := by
    apply tsum_eq_sum
    intro σ hσ
    exact localOriginalArea_eq_zero_of_not_mem_localTops Γ hΓ Q j c b σ
      (fun h=>hσ ((localTops_finite Γ hΓ hn hK c b hb).mem_toFinset.mpr h)) x
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hall : ∀ᶠ y in nhds x,∀ σ∈F,
      localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v≤b} y=
      localOriginalArea Γ Q σ j {v | centerDistance Γ hΓ K n c v≤b} x :=
    F.eventually_all.mpr fun σ _=>(localOriginalArea_locallyConstant Γ Q σ j _).eventually_eq x
  filter_upwards [hall] with y hy
  rw [he,he]
  exact Finset.sum_congr rfl hy
omit [Γ.LocallyFinite] in
include hK in
lemma localOriginalArea_zero_eq_count
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (σ : SourceTop K n) (W : Set (Y →₀ ℝ)) (x : X) :
    localOriginalArea Γ Q σ 0 W x = Measure.count
      (simplexCoordinates σ.val σ.property.2 '' (Q.P.val x∩(sourceInterior σ.val∩W))) := by
  apply simplexArea_zero _ (simplexGraph_connected Γ σ.val σ.property.2 (sourceTop_connected Γ hK σ))
  rintro _ ⟨v,⟨_,hv,_⟩,rfl⟩
  exact simplexCoordinates_sum _ _ (intrinsicInterior_subset hv)
omit [Γ.LocallyFinite] in
include hK in
lemma one_le_ballIntegrand_of_ne_zero
    (Q : OrbitForms.MarkedPair (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
    (c : FinProbability Y) (b : ℝ) (x : X)
    (hx : ballIntegrand (n := n) Γ hΓ Q 0 c b x≠0) :
    1≤ballIntegrand (n := n) Γ hΓ Q 0 c b x := by
  have hex : ∃ σ : SourceTop K n,
      localOriginalArea Γ Q σ 0 {v | centerDistance Γ hΓ K n c v≤b} x≠0 := by
    by_contra! h
    exact hx (by simp only [ballIntegrand,h,tsum_zero])
  obtain ⟨σ,hσ⟩ := hex
  rw [localOriginalArea_zero_eq_count Γ hK] at hσ
  obtain ⟨v,hv⟩ := Measure.count_ne_zero_iff.mp hσ
  calc
    _ = Measure.count ({v} : Set (Fin (n+1) → ℝ)) := (Measure.count_singleton v).symm
    _ ≤ _ := measure_mono (singleton_subset_iff.mpr hv)
    _ = localOriginalArea Γ Q σ 0 {v | centerDistance Γ hΓ K n c v≤b} x :=
      (localOriginalArea_zero_eq_count Γ hK Q σ _ x).symm
    _ ≤ _ := ENNReal.le_tsum (f := fun τ : SourceTop K n =>
      localOriginalArea Γ Q τ 0 {v | centerDistance Γ hΓ K n c v≤b} x) σ
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem zero_ball_mass_bound (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    {R ε : ℝ} (hR : 0<R) (hε : 0≤ε)
    (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n)
    (hmin : Q.NearMinimal (realizationDistance Γ hΓ K n) R
      (fun d P=>(normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) P d).toReal) ε)
    (c : FinProbability Y) (hc : c.coeff.support.card≤n+1) (A : Set X) (hA : IsClopen A)
    (hdisj : ∀ x,Pairwise (fun h k : H=>Disjoint
      (activeWindow A (ballWindow K Γ hΓ (n := n) c (Iic R)) h x)
      (activeWindow A (ballWindow K Γ hΓ (n := n) c (Iic R)) k x)))
    (r : ℝ) (hr : 0≤r) (hrR : r≤R)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
    (hmargin : ballVolumeBound D n R<dividedPower n (R-r)) :
    (ballMass (n := n) Γ hΓ (Q.pair 0) μ A 0 c r).toReal ≤
      slicingError n (R-r)/(dividedPower n (R-r)-ballVolumeBound D n R)*ε := by
  let f := ballIntegrand (n := n) Γ hΓ (Q.pair 0) 0 c r
  let S : Set X := {x | f x≠0}
  have hS : IsClopen S :=
    (ballIntegrand_locallyConstant Γ hΓ hn hK (Q.pair 0) 0 c r hr).isClopen_fiber 0 |>.compl
  let B := A∩S
  have hB : IsClopen B := hA.inter hS
  have hwin (h : H) (x : X) : activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) h x ⊆
      activeWindow A (ballWindow K Γ hΓ (n := n) c (Iic R)) h x := by
    unfold activeWindow
    split_ifs with hb ha
    · exact subset_rfl
    · exact False.elim (ha hb.1)
    · exact empty_subset _
    · exact subset_rfl
  have hdisjB x : Pairwise (fun h k : H=>Disjoint
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) h x)
      (activeWindow B (ballWindow K Γ hΓ (n := n) c (Iic R)) k x)) :=
    fun h k hk=>(hdisj x hk).mono (hwin h x) (hwin k x)
  have he : ballMass (n := n) Γ hΓ (Q.pair 0) μ B 0 c r =
      ballMass (n := n) Γ hΓ (Q.pair 0) μ A 0 c r := by
    have hh := setLIntegral_eq_of_support_subset (μ := μ.restrict A) (s := S) (f := f)
      (show Function.support f⊆S from subset_rfl)
    rw [Measure.restrict_restrict hS.isClosed.measurableSet,inter_comm] at hh
    exact hh
  have hμle : μ B≤ballMass (n := n) Γ hΓ (Q.pair 0) μ B 0 c r := by
    calc
      _ = ∫⁻ _x in B,(1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ _ := setLIntegral_mono' hB.isClosed.measurableSet fun x hx=>
        one_le_ballIntegrand_of_ne_zero Γ hΓ hK (Q.pair 0) c r x hx.2
  have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
      (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
    apply (Q.point x).dimension_bound _ (Nat.zero_le n) ht htp
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
    exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
  have hf := ballMass_lt_top Γ hΓ hn hK (Q.pair 0) μ B 0 hdim c r hr
  have hμle' := ENNReal.toReal_mono hf.ne hμle
  have hv := iterated_ball_volume Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin c hc
    B hB hdisjB r hr hrR D hD hdeg
  rw [he] at hμle' hv
  exact absorb_nonempty_probability _ _ _ _ _ _ hmargin
    (by unfold ballVolumeBound; positivity) hμle' hv
end Sparse.GraphGeometry
namespace Sparse
section
open Set TopologicalSpace
open scoped Pointwise Function
variable {H X : Type*} [Group H] [TopologicalSpace X] [MulAction H X]
lemma exists_clopen_disjoint_translate
    [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul H X] [IsCancelSMul H X]
    (x : X) (g : H) (hg : g ≠ 1) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Disjoint U (g • U) := by
  have hne : x ≠ g • x := by
    intro h
    exact hg (IsCancelSMul.eq_one_of_smul h.symm)
  obtain ⟨V, hV, hx, hgx⟩ := exists_isClopen_of_totally_separated hne
  refine ⟨V ∩ (fun y : X => g • y) ⁻¹' Vᶜ,
    hV.inter (hV.compl.preimage (continuous_const_smul g)), ⟨hx, hgx⟩, ?_⟩
  apply Set.disjoint_left.mpr
  intro y hy hgy
  obtain ⟨z, hz, rfl⟩ := hgy
  exact hz.2 hy.1
lemma exists_clopen_disjoint_translates
    [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul H X] [IsCancelSMul H X]
    (x : X) (s : Finset H) (hs : 1 ∉ s) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ ∀ g ∈ s, Disjoint U (g • U) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Set.univ, isClopen_univ, Set.mem_univ _, by simp⟩
  | @insert g s hgs ih =>
      have hgone : g ≠ 1 := by
        intro hg
        exact hs (by simp [hg])
      obtain ⟨U, hU, hxU, hUD⟩ := ih (fun h => hs (Finset.mem_insert_of_mem h))
      obtain ⟨V, hV, hxV, hVD⟩ := exists_clopen_disjoint_translate x g hgone
      refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hVD.mono Set.inter_subset_right (Set.smul_set_mono Set.inter_subset_right)
      · exact (hUD k hk).mono Set.inter_subset_left
          (Set.smul_set_mono Set.inter_subset_left)
theorem exists_separated_clopen_partition
    [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul H X] [IsCancelSMul H X]
    (s : Finset H) (hs : 1 ∉ s) :
    ∃ (n : ℕ) (W : Fin n → Clopens X),
      (Set.univ : Set X) ⊆ ⋃ j, (W j : Set X) ∧
      Pairwise (Disjoint on W) ∧
      ∀ j g, g ∈ s → Disjoint (W j : Set X) (g • (W j : Set X)) := by
  classical
  choose U hU hx hD using fun x : X => exists_clopen_disjoint_translates x s hs
  let V : X → Opens X := fun x => ⟨U x, (hU x).isOpen⟩
  have hcover : IsOpenCover V := by
    apply IsOpenCover.of_sets
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨n, W, hWsub, hWcover, hWdisj⟩ :=
    hcover.exists_finite_nonempty_disjoint_clopen_cover
  refine ⟨n, W, hWcover, hWdisj, ?_⟩
  intro j g hg
  obtain ⟨x, hjx⟩ := (hWsub j).2
  exact (hD x g hg).mono hjx (Set.smul_set_mono hjx)
omit [TopologicalSpace X] in
theorem pairwise_disjoint_product_translates {Y : Type*} [MulAction H Y]
    (A : Set X) (U : Set Y) (s : Set H)
    (hcollision : ∀ g, g ≠ 1 → ¬ Disjoint U (g • U) → g ∈ s)
    (hsep : ∀ g ∈ s, Disjoint A (g • A)) :
    Pairwise (fun h k : H => Disjoint ((h • A) ×ˢ (h • U))
      ((k • A) ×ˢ (k • U))) := by
  intro h k hne
  have hdiff : h⁻¹ * k ≠ 1 := by
    intro hc
    exact hne (inv_mul_eq_one.mp hc)
  by_cases hc : Disjoint U ((h⁻¹ * k) • U)
  · have hd : Disjoint (h • U) (k • U) := by
      rw [Set.disjoint_smul_set_left, ← mul_smul]
      exact hc
    exact hd.set_prod_right _ _
  · have hd : Disjoint (h • A) (k • A) := by
      rw [Set.disjoint_smul_set_left, ← mul_smul]
      exact hsep _ (hcollision _ hdiff hc)
    exact hd.set_prod_left _ _
end
open Set Finset
open scoped Pointwise Classical
variable {H Y : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
lemma finite_push_collisions (W : Finset Y) (U : Set (Y →₀ ℝ))
    (hU : ∀ p∈U,p≠0 ∧ p.support⊆W) :
    {h : H | ¬Disjoint U (OrbitForms.push h '' U)}.Finite := by
  have hf : (⋃ w∈(W : Set Y),{h : H | h•w∈W}).Finite := by
    apply W.finite_toSet.biUnion
    intro w _
    exact Set.Finite.preimage (fun h _ k _ he=>IsCancelSMul.right_cancel h k w he)
      W.finite_toSet
  apply hf.subset
  intro h hh
  obtain ⟨p,hp,q,hq,he⟩ := Set.not_disjoint_iff.mp hh
  obtain ⟨w,hw⟩ := Finsupp.support_nonempty_iff.mpr (hU q hq).1
  apply Set.mem_iUnion₂.mpr
  refine ⟨w,(hU q hq).2 hw,?_⟩
  apply (hU p hp).2
  rw [Finsupp.mem_support_iff,← he,OrbitForms.push_apply,inv_smul_smul]
  exact Finsupp.mem_support_iff.mp hw
variable {X : Type*} [TopologicalSpace X] [MulAction H X]
omit [IsCancelSMul H Y] [TopologicalSpace X] in
lemma activeWindows_disjoint (A : Set X) (U : Set (Y →₀ ℝ))
    (hA : ∀ g : H,g≠1 → ¬Disjoint U (OrbitForms.push g '' U) →
      Disjoint A (g•A)) :
    ∀ x,Pairwise (fun h k : H=>Disjoint
      (activeWindow A U h x) (activeWindow A U k x)) := by
  intro x h k hne
  by_cases hh : h⁻¹•x∈A
  · by_cases hk : k⁻¹•x∈A
    · simp only [activeWindow,hh,hk,if_pos]
      apply Set.disjoint_left.mpr
      rintro p ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
      have hd : h⁻¹*k≠1 := fun he=>hne (inv_mul_eq_one.mp he)
      have hc : ¬Disjoint U (OrbitForms.push (h⁻¹*k) '' U) := by
        apply Set.not_disjoint_iff.mpr
        refine ⟨u,hu,v,hv,?_⟩
        rw [OrbitForms.push_mul,he,OrbitForms.push_inv_push]
      have ha := Set.disjoint_left.mp (hA _ hd hc) hh
      apply ha
      refine ⟨k⁻¹•x,hk,?_⟩
      simp [mul_smul]
    · simp [activeWindow,hk]
  · simp [activeWindow,hh]
lemma exists_disjoint_active_partition
    [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul H X] [IsCancelSMul H X]
    (W : Finset Y) (U : Set (Y →₀ ℝ))
    (hU : ∀ p∈U,p≠0 ∧ p.support⊆W) :
    ∃ (m : ℕ) (A : Fin m → TopologicalSpace.Clopens X),
      (univ : Set X)⊆⋃ i,(A i : Set X) ∧
      Pairwise (fun i j=>Disjoint (A i : Set X) (A j : Set X)) ∧
      ∀ i x,Pairwise (fun h k : H=>Disjoint
        (activeWindow (A i : Set X) U h x) (activeWindow (A i : Set X) U k x)) := by
  let S := (show ({h : H | ¬Disjoint U (OrbitForms.push h '' U)} \ {1}).Finite from
    (finite_push_collisions W U hU).sdiff).toFinset
  have hS : 1∉S := by simp [S]
  obtain ⟨m,A,hcover,hdisj,hsep⟩ := exists_separated_clopen_partition (X := X) S hS
  refine ⟨m,A,hcover,?_,?_⟩
  · exact fun i j hij=>TopologicalSpace.Clopens.coe_disjoint.mpr (hdisj hij)
  · intro i
    apply activeWindows_disjoint
    intro g hg hc
    exact hsep i g (by simp [S,hg,hc])
end Sparse
namespace Sparse.GraphGeometry
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [IsCancelSMul H Y]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hn hK in
lemma exists_disjoint_ball_partition (c : FinProbability Y) {R : ℝ} (hR : 0≤R) :
    ∃ (m : ℕ) (A : Fin m → TopologicalSpace.Clopens X),
      (univ : Set X)⊆⋃ i,(A i : Set X) ∧
      Pairwise (fun i j=>Disjoint (A i : Set X) (A j : Set X)) ∧
      ∀ i x,Pairwise (fun h k : H=>Disjoint
        (activeWindow (A i : Set X) (ballWindow K Γ hΓ (n := n) c (Iic R)) h x)
        (activeWindow (A i : Set X) (ballWindow K Γ hΓ (n := n) c (Iic R)) k x)) := by
  apply exists_disjoint_active_partition (ballSupport Γ c n R)
  rintro v ⟨hv,hball⟩
  let p := pointProbability K ⟨v,hv⟩
  have hp : p.coeff=v := pointProbability_coeff K _
  have hpK := pointProbability_face K ⟨v,hv⟩
  change centerDistance Γ hΓ K n c v≤R at hball
  rw [← hp,centerDistance_apply Γ hΓ K n _ p hpK] at hball
  rw [← hp]
  exact ⟨Finsupp.support_nonempty_iff.mp p.coeff_support_nonempty,
    ballSupport_contains Γ hΓ hn K hK c p hpK hR hball⟩
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hi hn hK hΓaut in
theorem global_zero_ball_mass_bound (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    {R : ℝ} (hR : 0<R) (c : FinProbability Y) (hc : c.coeff.support.card≤n+1)
    (r : ℝ) (hr : 0≤r) (hrR : r≤R)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
    (hmargin : ballVolumeBound D n R<dividedPower n (R-r)) :
    ∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
      ∀ Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
        (realizationDistance Γ hΓ K n) R n,
      Q.NearMinimal (realizationDistance Γ hΓ K n) R
        (fun d P=>(normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) P d).toReal) ε →
      (ballMass (n := n) Γ hΓ (Q.pair 0) μ univ 0 c r).toReal≤C*ε := by
  obtain ⟨m,A,hcover,hdisj,hactive⟩ := exists_disjoint_ball_partition (H := H) (X := X) Γ hΓ hn hK c hR.le
  let C := slicingError n (R-r)/(dividedPower n (R-r)-ballVolumeBound D n R)
  have hC : 0≤C := by
    apply div_nonneg _ (sub_pos.mpr hmargin).le
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hrR) _) (Nat.cast_nonneg _)
  refine ⟨m*C,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
  intro ε hε Q hmin
  have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
      (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
    apply (Q.point x).dimension_bound _ (Nat.zero_le n) ht htp
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
    exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
  have hu : (⋃ i,(A i : Set X))=univ := Set.eq_univ_iff_forall.mpr fun x=>hcover (Set.mem_univ x)
  have he : ballMass (n := n) Γ hΓ (Q.pair 0) μ univ 0 c r=
      ∑ i : Fin m,ballMass (n := n) Γ hΓ (Q.pair 0) μ (A i : Set X) 0 c r := by
    unfold ballMass
    rw [← hu,lintegral_iUnion (fun i=>(A i).isClosed.measurableSet) hdisj,tsum_fintype]
  rw [he,ENNReal.toReal_sum (fun i _=>(ballMass_lt_top Γ hΓ hn hK (Q.pair 0) μ
    (A i : Set X) 0 hdim c r hr).ne)]
  calc
    _ ≤ ∑ _i : Fin m,C*ε := Finset.sum_le_sum fun i _=>
      zero_ball_mass_bound Γ hΓ hΓaut hi hn hK μ hμ hR hε Q hmin c hc
        (A i : Set X) (A i).isClopen (hactive i) r hr hrR D hD hdeg hmargin
    _ = (m*C)*ε := by simp [mul_assoc]
end
lemma ballVolume_strict_margin (D n : ℕ) (hD : 2≤D) (hn : volumeThreshold D≤n) :
    ballVolumeBound D n (4*(D : ℝ)^2)<
      dividedPower n (4*(D : ℝ)^2-2*(D : ℝ)^2) := by
  have he : 4*(D : ℝ)^2-2*(D : ℝ)^2=2*(D : ℝ)^2 := by ring
  simpa [ballVolumeBound,dividedPower,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,he] using
    strict_volume_margin D n hD hn
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_BallMass

section Mod_ZeroStrata
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
section
variable {Y : Type*} [DecidableEq Y]
lemma affineSpan_simplex_constraints (s : Finset Y) {p : Y →₀ ℝ}
    (hp : p∈affineSpan ℝ (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))) :
    coefficientSum p=1 ∧ ∀ y∉s,p y=0 := by
  rw [affineSpan_convexHull] at hp
  refine affineSpan_induction (p := fun p : Y →₀ ℝ=>
    coefficientSum p=1 ∧ ∀ y∉s,p y=0) hp ?_ ?_
  · intro q hq
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    refine ⟨by simp,?_⟩
    intro z hz
    simp [show y≠z from fun he=>hz (he ▸ hy)]
  · intro a u v w hu hv hw
    change coefficientSum (a•(u-v)+w)=1 ∧ ∀ y∉s,(a•(u-v)+w) y=0
    constructor
    · simp [map_add,map_smul,map_sub,hu.1,hv.1,hw.1]
    · intro y hy
      simp [hu.2 y hy,hv.2 y hy,hw.2 y hy]
lemma mem_sourceInterior_of_positive (s : Finset Y) (p : FinProbability Y)
    (hs : p.coeff.support⊆s) (hp : ∀ y∈s,0<p.coeff y) :
    p.coeff∈sourceInterior s := by
  let C := convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))
  have hC : C=probabilitySet s := by
    dsimp [C,simplexVertices]
    rw [Finset.coe_image,convexHull_single_eq_probabilitySet]
  have hpC : p.coeff∈C := hC ▸ ⟨p.nonneg,by simpa using p.total,hs⟩
  let q : affineSpan ℝ C := ⟨p.coeff,(subset_affineSpan ℝ C hpC)⟩
  let U : Set (affineSpan ℝ C) := ⋂ y : s,
    (fun v : affineSpan ℝ C=>v.val y.val) ⁻¹' Ioi 0
  have hU : IsOpen U := isOpen_iInter_of_finite fun y=>isOpen_Ioi.preimage
    ((coordinateCLM y.val).continuous.comp continuous_subtype_val)
  have hq : q∈U := Set.mem_iInter.mpr fun y=>hp y.val y.property
  have hUC : U⊆(Subtype.val ⁻¹' C) := by
    intro v hv
    have ha := affineSpan_simplex_constraints s v.property
    change v.val∈C
    apply (Set.ext_iff.mp hC v.val).mpr
    refine ⟨?_,ha.1,?_⟩
    · intro y
      by_cases hy : y∈s
      · exact (Set.mem_iInter.mp hv ⟨y,hy⟩).le
      · rw [ha.2 y hy]
    · intro y hy
      by_contra h
      exact Finsupp.mem_support_iff.mp hy (ha.2 y h)
  exact ⟨q,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hU.mem_nhds hq) hUC),rfl⟩
lemma probability_mem_own_sourceInterior (p : FinProbability Y) :
    p.coeff∈sourceInterior p.coeff.support :=
  mem_sourceInterior_of_positive _ p subset_rfl fun y hy=>
    lt_of_le_of_ne (p.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy))
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
open GraphGeometry
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
variable (hK : ∀ s∈K.faces,s.card≤n+1)
include hK in
lemma zero_mem_sourceTop_interior (x : X) {v : Y →₀ ℝ}
    (hv : v∈(Q.pair 0).P.val x) : ∃ σ : SourceTop K n,v∈sourceInterior σ.val := by
  have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
    ((Q.pair 0).T.val x).space_eq ▸ ((Q.pair 0).P.marked x).subset_space hv
  let p := pointProbability K ⟨v,hvK⟩
  have hp : p.coeff=v := pointProbability_coeff K _
  have hs := pointProbability_face K ⟨v,hvK⟩
  have hf : simplexVertices p.coeff.support∈
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := ⟨_,hs,rfl⟩
  have hmem : v∈convexHull ℝ (simplexVertices p.coeff.support : Set (Y →₀ ℝ)) := by
    rw [← hp,simplexVertices,Finset.coe_image,p.mem_geometric_simplex]
  have hl := (Q.point x).card_lower_of_mem_zero (i := n) le_rfl hv
    (show simplexVertices p.coeff.support∈((Q.point x).T n).faces by
      change _∈((Q.pair n).T.val x).complex.faces
      rw [Q.top]; exact hf)
    (show convexHull ℝ (simplexVertices p.coeff.support : Set (Y →₀ ℝ))⊆(Q.point x).Z n by
      change _⊆(Q.pair n).P.val x
      rw [Q.top_space]
      exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space hf) hmem
  have hlow : n+1≤p.coeff.support.card := hl.trans Finset.card_image_le
  have hcard : p.coeff.support.card=n+1 := le_antisymm (hK _ hs) hlow
  exact ⟨⟨p.coeff.support,hs,hcard⟩,hp ▸ probability_mem_own_sourceInterior p⟩
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
omit [Group H] [MulAction H Y] [TopologicalSpace X] [MulAction H X] in
lemma count_chart_image {n : ℕ} (s : Finset Y) (hs : s.card=n+1)
    (E : Set (Y →₀ ℝ)) (hE : ∀ p∈E,p.support⊆s) :
    Measure.count (simplexCoordinates s hs '' E)=Measure.count E := by
  have he : simplexEmbed s hs '' (simplexCoordinates s hs '' E)=E := by
    ext p
    constructor
    · rintro ⟨q,⟨v,hv,rfl⟩,rfl⟩
      rwa [simplexEmbed_coordinates s hs (hE v hv)]
    · intro hp
      exact ⟨simplexCoordinates s hs p,⟨p,hp,rfl⟩,simplexEmbed_coordinates s hs (hE p hp)⟩
  rw [← Measure.count_injective_image (simplexEmbed_injective s hs),he]
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
section
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
include hK in
lemma zero_count_ball_le (x : X) (c : FinProbability Y) (b : ℝ) :
    Measure.count ((Q.pair 0).P.val x∩{v | centerDistance Γ hΓ K n c v≤b})≤
      ballIntegrand (n := n) Γ hΓ (Q.pair 0) 0 c b x := by
  have hd : ∀ s∈K.faces,s.card≤n+1 := by
    intro s hs
    obtain ⟨τ,_,hst,hc,_⟩ := hK s hs
    exact (Finset.card_le_card hst).trans_eq hc
  have hh : (Q.pair 0).P.val x∩{v | centerDistance Γ hΓ K n c v≤b}⊆
      ⋃ σ : SourceTop K n,(Q.pair 0).P.val x∩
        (sourceInterior σ.val∩{v | centerDistance Γ hΓ K n c v≤b}) := by
    rintro v ⟨hv,hb⟩
    obtain ⟨σ,hσ⟩ := zero_mem_sourceTop_interior Q hd x hv
    exact Set.mem_iUnion.mpr ⟨σ,hv,hσ,hb⟩
  calc
    _ ≤ _ := measure_mono hh
    _ ≤ ∑' σ : SourceTop K n,Measure.count ((Q.pair 0).P.val x∩
        (sourceInterior σ.val∩{v | centerDistance Γ hΓ K n c v≤b})) := measure_iUnion_le _
    _ = _ := by
      unfold ballIntegrand
      apply tsum_congr
      intro σ
      rw [localOriginalArea_zero_eq_count Γ hK,count_chart_image]
      exact fun p hp=>support_of_mem_sourceInterior _ hp.2.1
end
section
variable {Y : Type*} [DecidableEq Y]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable (Γ : SimpleGraph Y) (hΓ : Γ.Connected) (hn : 0<n)
include hn in
lemma exists_finite_simplex_ball_cover (σ : SourceTop K n) {r : ℝ} (hr : 0<r) :
    ∃ C : Finset (FinProbability Y),
      (∀ c∈C,c.coeff.support⊆σ.val) ∧
      ∀ v∈convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)),
        ∃ c∈C,centerDistance Γ hΓ K n c v≤r := by
  let := graphMetric Γ hΓ
  let := FinProbability.rhoMetric n hn (graphMetric_discrete Γ hΓ)
  let S : Set (FinProbability Y) := {p | p.coeff.support⊆σ.val}
  have hSc : IsCompact S := isCompact_probability_simplex σ.val n hn (graphMetric_discrete Γ hΓ)
  have hcover : S⊆⋃ p∈S,Metric.ball p r := by
    intro p hp
    exact Set.mem_iUnion₂.mpr ⟨p,hp,Metric.mem_ball_self hr⟩
  obtain ⟨T,hTS,hT,hcoverT⟩ := hSc.elim_finite_subcover_image
    (fun _ _=>Metric.isOpen_ball) hcover
  refine ⟨hT.toFinset,fun c hc=>hTS (hT.mem_toFinset.mp hc),?_⟩
  intro v hv
  have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space
      ⟨σ.val,σ.property.1,rfl⟩ hv
  let p := pointProbability K ⟨v,hvK⟩
  have hp : p.coeff=v := pointProbability_coeff K _
  have hps : p.coeff.support⊆σ.val := by
    have hh := hv
    rw [simplexVertices,Finset.coe_image,convexHull_single_eq_probabilitySet,← hp] at hh
    exact hh.2.2
  obtain ⟨c,hc,hpc⟩ := Set.mem_iUnion₂.mp (hcoverT hps)
  refine ⟨c,hT.mem_toFinset.mpr hc,?_⟩
  rw [← hp,centerDistance_apply Γ hΓ K n c p (pointProbability_face K ⟨v,hvK⟩)]
  exact (FinProbability.rho_comm n p c) ▸ hpc.le
end
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
include hi hn hK hΓaut in
lemma expected_zero_count_bound (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
    (hlarge : volumeThreshold D≤n) (σ : SourceTop K n) :
    ∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
      ∀ Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
        (realizationDistance Γ hΓ K n) (4*(D : ℝ)^2) n,
      Q.NearMinimal (realizationDistance Γ hΓ K n) (4*(D : ℝ)^2)
        (fun d P=>(normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) P d).toReal) ε →
      (∫⁻ x,Measure.count ((Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ))) ∂μ).toReal≤C*ε := by
  have hDp : 0<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
  have hRp : 0<4*(D : ℝ)^2 := by positivity
  have hrp : 0<2*(D : ℝ)^2 := by positivity
  have hrR : 2*(D : ℝ)^2≤4*(D : ℝ)^2 := by nlinarith [sq_nonneg (D : ℝ)]
  obtain ⟨T,hT,hcover⟩ := exists_finite_simplex_ball_cover Γ hΓ hn σ hrp
  have hc : ∀ c∈T,c.coeff.support.card≤n+1 := fun c hc=>
    (Finset.card_le_card (hT c hc)).trans_eq σ.property.2
  have hh : ∀ c : T,∃ C : ℝ,0≤C ∧ ∀ (ε : ℝ),0≤ε →
      ∀ Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
        (realizationDistance Γ hΓ K n) (4*(D : ℝ)^2) n,
      Q.NearMinimal (realizationDistance Γ hΓ K n) (4*(D : ℝ)^2)
        (fun d P=>(normalizedArea Γ μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) P d).toReal) ε →
      (ballMass (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal≤C*ε :=
    fun c=>global_zero_ball_mass_bound Γ hΓ hΓaut hi hn hK μ hμ hRp c.val
      (hc c.val c.property) _ hrp.le hrR D hD hdeg (ballVolume_strict_margin D n hD hlarge)
  choose C hC hbound using hh
  refine ⟨∑ c : T,C c,Finset.sum_nonneg (fun c _=>hC c),?_⟩
  intro ε hε Q hmin
  have hdim x t (ht : t∈((Q.pair 0).T.val x).complex.faces)
      (htp : convexHull ℝ (t : Set (Y →₀ ℝ))⊆(Q.pair 0).P.val x) : t.card≤0+1 := by
    apply (Q.point x).dimension_bound _ (Nat.zero_le n) ht htp
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨τ,_,hst,hcard,_⟩ := hK s hs
    exact Finset.card_image_le.trans ((Finset.card_le_card hst).trans_eq hcard)
  have hf c : ballMass (n := n) Γ hΓ (Q.pair 0) μ univ 0 c (2*(D : ℝ)^2)<⊤ :=
    ballMass_lt_top Γ hΓ hn hK (Q.pair 0) μ univ 0 hdim c _ hrp.le
  have hp x : Measure.count ((Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))≤
      ∑ c : T,ballIntegrand (n := n) Γ hΓ (Q.pair 0) 0 c.val (2*(D : ℝ)^2) x := by
    have hsub : (Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ))⊆
        ⋃ c : T,(Q.pair 0).P.val x∩{v | centerDistance Γ hΓ K n c.val v≤2*(D : ℝ)^2} := by
      rintro v ⟨hv,hs⟩
      obtain ⟨c,hc,hcv⟩ := hcover v hs
      exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩,hv,hcv⟩
    exact (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun c _=>zero_count_ball_le Γ hΓ hK Q x c.val _))
  have hint : (∫⁻ x,Measure.count ((Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ))) ∂μ)≤
      ∑ c : T,ballMass (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2) := by
    apply (lintegral_mono hp).trans_eq
    rw [lintegral_finsetSum _ (fun c _=>(ballIntegrand_locallyConstant Γ hΓ hn hK
      (Q.pair 0) 0 c.val _ hrp.le).continuous.measurable)]
    apply Finset.sum_congr rfl
    intro c _
    simp only [ballMass,Measure.restrict_univ,ballIntegrand]
  calc
    _ ≤ (∑ c : T,ballMass (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal :=
      ENNReal.toReal_mono (by simp [ne_of_lt (hf _)]) hint
    _ = ∑ c : T,(ballMass (n := n) Γ hΓ (Q.pair 0) μ univ 0 c.val (2*(D : ℝ)^2)).toReal :=
      ENNReal.toReal_sum (fun c _=>(hf c.val).ne)
    _ ≤ ∑ c : T,C c*ε := Finset.sum_le_sum fun c _=>hbound c ε hε Q hmin
    _ = (∑ c : T,C c)*ε := (Finset.sum_mul ..).symm
end Sparse.GraphGeometry
namespace Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
variable (hK : ∀ s∈K.faces,s.card≤n+1)
include hK in
lemma zero_inter_simplex_finite (σ : SourceTop K n) (x : X) :
    ((Q.pair 0).P.val x∩convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ))).Finite := by
  let L := Cuts.restrictComplex (Cuts.geometricRestriction ((Q.pair 0).T.val x).complex
    ((Q.pair 0).P.val x)) (convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))
  have hs : simplexVertices σ.val∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces :=
    ⟨σ.val,σ.property.1,rfl⟩
  have hfin : L.faces.Finite := (((Q.pair 0).T.val x).finite _ hs).subset
    (fun t ht=>⟨ht.1.1,ht.2⟩)
  have hf : (⋃ t∈L.faces,(t : Set (Y →₀ ℝ))).Finite :=
    hfin.biUnion (fun t _=>t.finite_toSet)
  apply hf.subset
  intro v hv
  have hvL : v∈L.space := by
    change v∈(Cuts.restrictComplex (Cuts.geometricRestriction ((Q.pair 0).T.val x).complex
      ((Q.pair 0).P.val x)) (convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))).space
    rw [(Q.pair 0).P.trace_space _ hs]
    exact hv
  obtain ⟨t,ht,hvt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hvL
  have hc : t.card≤0+1 := (Q.point x).dimension_bound
    (by rintro _ ⟨s,hs,rfl⟩; exact Finset.card_image_le.trans (hK s hs))
    (Nat.zero_le n) ht.1.1 ht.1.2
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (by
    exact Nat.le_antisymm hc (L.nonempty_of_mem_faces ht).card_pos)
  have he : v=w := by simpa using hvt
  exact Set.mem_iUnion₂.mpr ⟨{w},ht,by simp [he]⟩
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
include hi hn hK hΓaut in
theorem exists_sparse_zero_strata (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
    (hlarge : volumeThreshold D≤n)
    (F : Finset (Finset Y)) (hF : ∀ s∈F,s∈K.faces)
    (hrep : ∀ s∈K.faces,∃ h : H,∃ τ∈F,s=τ.map (MulAction.toPerm h).toEmbedding) :
    ∃ C : SourceTop K n → ℝ,(∀ σ,0≤C σ) ∧ ∀ ε : ℝ,0<ε →
      ∃ Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
        (realizationDistance Γ hΓ K n) (4*(D : ℝ)^2) n,
      ∀ σ : SourceTop K n,
        (∫ x,(Measure.count ((Q.pair 0).P.val x∩
          convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε := by
  have hall := expected_zero_count_bound Γ hΓ hΓaut hi hn hK μ hμ D hD hdeg hlarge
  choose C hC hbound using hall
  refine ⟨C,hC,?_⟩
  intro ε hε
  let := graphMetric Γ hΓ
  have hDp : 0<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
  have hRp : 0<4*(D : ℝ)^2 := by positivity
  obtain ⟨Q,hQ⟩ := exists_normalized_nearMinimal Γ hΓ rfl hn K hK hact.out hi
    F hF hrep μ (OrbitAreas.orbitReps (H := H) (T := SourceTop K n)) hRp hε
  refine ⟨Q,?_⟩
  intro σ
  have hmeas : Measurable (fun x=>Measure.count ((Q.pair 0).P.val x∩
      convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))) :=
    (((Q.pair 0).P.localConstancy_inter (simplexVertices σ.val) ⟨_,σ.property.1,rfl⟩
      _ subset_rfl).comp (fun A=>Measure.count A)).continuous.measurable
  have hd : ∀ s∈K.faces,s.card≤n+1 := by
    intro s hs
    obtain ⟨τ,_,hst,hc,_⟩ := hK s hs
    exact (Finset.card_le_card hst).trans_eq hc
  have hfinite' x : Measure.count ((Q.pair 0).P.val x∩
      convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))<⊤ :=
    Measure.count_apply_lt_top.mpr (zero_inter_simplex_finite Q hd σ x)
  rw [integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall hfinite')]
  exact hbound σ ε hε.le Q hQ
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end Mod_ZeroStrata

section Mod_FaceFiltration
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse.Cuts
open Set Finset
open scoped Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma vertexMean_weight_sum {F : Finset E} (hF : F.Nonempty) :
    ∑ _x ∈ F, (F.card : ℝ)⁻¹ = 1 := by
  simp [ne_of_gt (Nat.cast_pos.mpr hF.card_pos : (0:ℝ)<F.card)]
lemma vertexMean_eq_sum (F : Finset E) :
    vertexMean F = ∑ x ∈ F, (F.card : ℝ)⁻¹ • x := by
  simp only [vertexMean,Finset.smul_sum]
lemma vertexMean_mem_marked_iff (K : Geometry.SimplicialComplex ℝ E)
    {Z : Set E} (hZ : IsMarked K Z) {F : Finset E} (hF : F ∈ K.faces) :
    vertexMean F ∈ Z ↔ convexHull ℝ (F : Set E) ⊆ Z := by
  constructor
  · intro hm
    obtain ⟨T,hT,hmt,hTZ⟩ := hZ _ hm
    rw [vertexMean_eq_sum] at hmt
    have hFT := simplex_contains_positivePoint K hF hT (fun _ => (F.card : ℝ)⁻¹)
      (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr (K.nonempty_of_mem_faces hF).card_pos))
      (vertexMean_weight_sum (K.nonempty_of_mem_faces hF)) hmt
    exact (convexHull_mono hFT).trans hTZ
  · exact fun hh => hh (vertexMean_mem_convexHull (K.nonempty_of_mem_faces hF))
lemma segment_vertexMean_avoids (K : Geometry.SimplicialComplex ℝ E)
    {Z : Set E} (hZ : IsMarked K Z) {F G : Finset E}
    (hF : F ∈ K.faces) (hG : G ∈ K.faces) (hFG : F ⊆ G)
    (hmF : vertexMean F ∉ Z) (hmG : vertexMean G ∉ Z) :
    Disjoint (segment ℝ (vertexMean F) (vertexMean G)) Z := by
  apply Set.disjoint_left.mpr
  rintro q ⟨a,b,ha,hb,hab,rfl⟩ hq
  by_cases hb0 : b=0
  · have ha1 : a=1 := by linarith
    simp only [ha1,hb0,one_smul,zero_smul,add_zero] at hq
    exact hmF hq
  have hbpos : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  let u : E → ℝ := fun x => if x ∈ F then (F.card : ℝ)⁻¹ else 0
  let w : E → ℝ := fun x => a*u x + b*(G.card : ℝ)⁻¹
  have hu : ∑ x ∈ G, u x = 1 := by
    calc
      _ = ∑ x ∈ F, u x := (Finset.sum_subset hFG (fun x _ hx => by simp [u,hx])).symm
      _ = ∑ _x ∈ F, (F.card : ℝ)⁻¹ := Finset.sum_congr rfl (fun x hx => by simp [u,hx])
      _ = 1 := vertexMean_weight_sum (K.nonempty_of_mem_faces hF)
  have hvec : ∑ x ∈ G, u x • x = vertexMean F := by
    calc
      _ = ∑ x ∈ F, u x • x :=
        (Finset.sum_subset hFG (fun x _ hx => by simp [u,hx])).symm
      _ = ∑ x ∈ F, (F.card : ℝ)⁻¹ • x :=
        Finset.sum_congr rfl (fun x hx => by simp [u,hx])
      _ = _ := (vertexMean_eq_sum F).symm
  have hw : ∀ x ∈ G, 0 < w x := by
    intro x _
    have hux : 0 ≤ u x := by dsimp [u]; split_ifs <;> positivity
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hux)
      (mul_pos hbpos (inv_pos.mpr (Nat.cast_pos.mpr (K.nonempty_of_mem_faces hG).card_pos)))
  have hws : ∑ x ∈ G, w x = 1 := by
    simp only [w,Finset.sum_add_distrib,← Finset.mul_sum,hu,
      vertexMean_weight_sum (K.nonempty_of_mem_faces hG),mul_one]
    exact hab
  have heq : ∑ x ∈ G, w x • x = a • vertexMean F + b • vertexMean G := by
    simp only [w,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hvec,
      ← vertexMean_eq_sum]
  obtain ⟨T,hT,hqT,hTZ⟩ := hZ _ hq
  rw [← heq] at hqT
  have hGT := simplex_contains_positivePoint K hG hT w hw hws hqT
  exact hmG (hTZ (convexHull_mono hGT (vertexMean_mem_convexHull (K.nonempty_of_mem_faces hG))))
lemma vertexMean_components_eq (K : Geometry.SimplicialComplex ℝ E)
    {P Z : Set E} (hZ : IsMarked K Z) {F G : Finset E}
    (hF : F ∈ K.faces) (hG : G ∈ K.faces) (hFG : F ⊆ G)
    (hGP : convexHull ℝ (G : Set E) ⊆ P)
    (hmF : vertexMean F ∉ Z) (hmG : vertexMean G ∉ Z) :
    connectedComponentIn (P \ Z) (vertexMean F) =
      connectedComponentIn (P \ Z) (vertexMean G) := by
  have hsub : segment ℝ (vertexMean F) (vertexMean G) ⊆ P \ Z := by
    intro q hq
    refine ⟨?_,fun hqZ => Set.disjoint_left.mp (segment_vertexMean_avoids K hZ hF hG hFG hmF hmG) hq hqZ⟩
    exact hGP ((convex_convexHull ℝ (G : Set E)).segment_subset
      (convexHull_mono hFG (vertexMean_mem_convexHull (K.nonempty_of_mem_faces hF)))
      (vertexMean_mem_convexHull (K.nonempty_of_mem_faces hG)) hq)
  have hh := (convex_segment (vertexMean F) (vertexMean G)).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ _ _) hsub (right_mem_segment ℝ _ _)
  exact connectedComponentIn_eq hh
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace PointFiltration
variable (Q : PointFiltration K n)
def FinalFace := {F : Finset V // F∈(Q.T 0).faces}
lemma final_marked (i : ℕ) (hi : i≤n) : IsMarked (Q.T 0) (Q.Z i) :=
  (Q.refines (Nat.zero_le i) hi).preserves_marked (Q.marked i hi)
lemma final_mean_in_top (F : Q.FinalFace) : vertexMean F.val∈Q.Z n := by
  rw [Q.top_space]
  obtain ⟨S,hS⟩ := Q.refines (Nat.zero_le n) le_rfl
  have hF : F.val∈S.complex.faces := hS.symm ▸ F.property
  have hh := S.complex.convexHull_subset_space hF
    (vertexMean_mem_convexHull (S.complex.nonempty_of_mem_faces hF))
  rw [S.space_eq,Q.top] at hh
  exact hh
lemma exists_face_level (F : Q.FinalFace) : ∃ i,i≤n ∧ vertexMean F.val∈Q.Z i :=
  ⟨n,le_rfl,Q.final_mean_in_top F⟩
def faceLevel (F : Q.FinalFace) : ℕ := Nat.find (Q.exists_face_level F)
lemma faceLevel_le (F : Q.FinalFace) : Q.faceLevel F≤n :=
  (Nat.find_spec (Q.exists_face_level F)).1
lemma mean_mem_faceLevel (F : Q.FinalFace) : vertexMean F.val∈Q.Z (Q.faceLevel F) :=
  (Nat.find_spec (Q.exists_face_level F)).2
lemma mean_notMem_below_level (F : Q.FinalFace) {i : ℕ} (hi : i<Q.faceLevel F) :
    vertexMean F.val∉Q.Z i := by
  intro h
  exact Nat.not_lt_of_ge (Nat.find_min' (Q.exists_face_level F)
    ⟨hi.le.trans (Q.faceLevel_le F),h⟩) hi
lemma mean_mem_iff_level_le (F : Q.FinalFace) {i : ℕ} (hi : i≤n) :
    vertexMean F.val∈Q.Z i ↔ Q.faceLevel F ≤ i := by
  constructor
  · exact fun h=>Nat.find_min' (Q.exists_face_level F) ⟨hi,h⟩
  · exact fun h=>Q.subset h hi (Q.mean_mem_faceLevel F)
lemma hull_mem_iff_level_le (F : Q.FinalFace) {i : ℕ} (hi : i≤n) :
    convexHull ℝ (F.val : Set V)⊆Q.Z i ↔ Q.faceLevel F ≤ i := by
  rw [← vertexMean_mem_marked_iff (Q.T 0) (Q.final_marked i hi) F.property]
  exact Q.mean_mem_iff_level_le F hi
lemma faceLevel_mono (F G : Q.FinalFace) (hFG : F.val⊆G.val) :
    Q.faceLevel F≤Q.faceLevel G := by
  apply (Q.hull_mem_iff_level_le F (Q.faceLevel_le G)).mp
  exact (convexHull_mono hFG).trans
    ((Q.hull_mem_iff_level_le G (Q.faceLevel_le G)).mpr le_rfl)
def below (i : ℕ) : Set V := if i=0 then ∅ else Q.Z (i-1)
def stratum (i : ℕ) : Set V := Q.Z i \ Q.below i
def faceComponent (F : Q.FinalFace) : Set V :=
  connectedComponentIn (Q.stratum (Q.faceLevel F)) (vertexMean F.val)
lemma mean_mem_stratum (F : Q.FinalFace) :
    vertexMean F.val∈Q.stratum (Q.faceLevel F) := by
  refine ⟨Q.mean_mem_faceLevel F,?_⟩
  unfold below
  split_ifs with h
  · simp
  · exact Q.mean_notMem_below_level F (by omega)
lemma mean_mem_component (F : Q.FinalFace) : vertexMean F.val∈Q.faceComponent F :=
  mem_connectedComponentIn (Q.mean_mem_stratum F)
lemma faceComponent_subset (F : Q.FinalFace) : Q.faceComponent F⊆Q.stratum (Q.faceLevel F) :=
  connectedComponentIn_subset _ _
lemma faceComponent_eq_of_level_eq (F G : Q.FinalFace) (hFG : F.val⊆G.val)
    (hlevel : Q.faceLevel F=Q.faceLevel G) : Q.faceComponent F=Q.faceComponent G := by
  have hi := Q.faceLevel_le G
  have hz : IsMarked (Q.T 0) (Q.below (Q.faceLevel G)) := by
    unfold below
    split_ifs
    · exact isMarked_empty _
    · exact Q.final_marked _ (by omega)
  have hP : convexHull ℝ (G.val : Set V)⊆Q.Z (Q.faceLevel G) :=
    (Q.hull_mem_iff_level_le G hi).mpr le_rfl
  have hFZ : vertexMean F.val∉Q.below (Q.faceLevel G) :=
    hlevel ▸ (Q.mean_mem_stratum F).2
  exact (by
    unfold faceComponent
    rw [hlevel]
    exact vertexMean_components_eq (Q.T 0) hz F.property G.property hFG hP hFZ
      (Q.mean_mem_stratum G).2)
lemma final_face_card_le_level (hK : ∀ F∈K.faces,F.card≤n+1) (F : Q.FinalFace) :
    F.val.card≤Q.faceLevel F+1 := by
  obtain ⟨S,hS⟩ := Q.refines (Nat.zero_le (Q.faceLevel F)) (Q.faceLevel_le F)
  obtain ⟨T,hT,hTZ,hFT⟩ := S.carrier_marked (Q.marked _ (Q.faceLevel_le F))
    (hS.symm ▸ F.property)
    ((Q.hull_mem_iff_level_le F (Q.faceLevel_le F)).mpr le_rfl)
  have hc := (Q.T 0).indep F.property |>.card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hFT.trans (convexHull_subset_affineSpan _)))
  exact hc.trans (Q.dimension_bound hK (Q.faceLevel_le F) hT hTZ)
end PointFiltration
end Sparse.Cuts
namespace Sparse
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ}
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) ρ R n)
variable (hK : ∀ s∈K.faces,s.card≤n+1)
include hK in
lemma zero_support_top (x : X) {v : Y →₀ ℝ}
    (hv : v∈(Q.pair 0).P.val x) : v.support∈K.faces ∧ v.support.card=n+1 := by
  have hvK : v∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
    ((Q.pair 0).T.val x).space_eq ▸ ((Q.pair 0).P.marked x).subset_space hv
  let p := GraphGeometry.pointProbability K ⟨v,hvK⟩
  have hp : p.coeff=v := GraphGeometry.pointProbability_coeff K _
  have hs : v.support∈K.faces := hp ▸ GraphGeometry.pointProbability_face K ⟨v,hvK⟩
  have hf : simplexVertices v.support∈
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces := ⟨_,hs,rfl⟩
  have hmem : v∈convexHull ℝ (simplexVertices v.support : Set (Y →₀ ℝ)) := by
    rw [← hp,simplexVertices,Finset.coe_image,p.mem_geometric_simplex]
  have hl := (Q.point x).card_lower_of_mem_zero (i := n) le_rfl hv
    (show simplexVertices v.support∈((Q.point x).T n).faces by
      change _∈((Q.pair n).T.val x).complex.faces
      rw [Q.top]; exact hf)
    (show convexHull ℝ (simplexVertices v.support : Set (Y →₀ ℝ))⊆(Q.point x).Z n by
      change _⊆(Q.pair n).P.val x
      rw [Q.top_space]
      exact (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space hf) hmem
  exact ⟨hs,le_antisymm (hK _ hs) (hl.trans Finset.card_image_le)⟩
include hK in
lemma zero_isDiscrete (x : X) : IsDiscrete ((Q.pair 0).P.val x) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  let σ : SourceTop K n := ⟨p.support,zero_support_top Q hK x hp⟩
  let U : Set (Y →₀ ℝ) := ⋂ y : p.support,{q | q y.val≠0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun y=>isOpen_ne.preimage
    (coordinateCLM y.val).continuous
  have hpU : p∈U := Set.mem_iInter.mpr fun y=>Finsupp.mem_support_iff.mp y.property
  let A := (Q.pair 0).P.val x∩convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ))
  have hA : A.Finite := zero_inter_simplex_finite Q hK σ x
  have hsub : U∩(Q.pair 0).P.val x⊆A := by
    rintro q ⟨hqU,hq⟩
    have hs : p.support⊆q.support := fun y hy=>Finsupp.mem_support_iff.mpr
      (Set.mem_iInter.mp hqU ⟨y,hy⟩)
    have he : p.support=q.support := Finset.eq_of_subset_of_card_le hs (by
      rw [(zero_support_top Q hK x hp).2,(zero_support_top Q hK x hq).2])
    have hqK : q∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
      ((Q.pair 0).T.val x).space_eq ▸ ((Q.pair 0).P.marked x).subset_space hq
    let r := GraphGeometry.pointProbability K ⟨q,hqK⟩
    refine ⟨hq,?_⟩
    change q∈convexHull ℝ (simplexVertices p.support : Set (Y →₀ ℝ))
    rw [show q=r.coeff from (GraphGeometry.pointProbability_coeff K ⟨q,hqK⟩).symm,
      simplexVertices,Finset.coe_image,r.mem_geometric_simplex]
    rw [GraphGeometry.pointProbability_coeff K ⟨q,hqK⟩]
    exact he.symm.subset
  refine ⟨U\(A\{p}),hU.sdiff (hA.sdiff.isClosed),?_⟩
  ext q
  constructor
  · rintro ⟨⟨hqu,hqa⟩,hq⟩
    by_contra hne
    exact hqa ⟨hsub ⟨hqu,hq⟩,hne⟩
  · intro hq
    have he : q=p := hq
    subst q
    exact ⟨⟨hpU,fun h=>h.2 rfl⟩,hp⟩
include hK in
lemma zero_component_subsingleton (x : X) (p : Y →₀ ℝ) :
    (connectedComponentIn ((Q.pair 0).P.val x) p).Subsingleton :=
  (isPreconnected_connectedComponentIn).isDiscrete_iff_subsingleton.mp
    ((zero_isDiscrete Q hK x).mono (connectedComponentIn_subset _ _))
end Sparse
namespace Sparse.GraphGeometry
open Set Finset
open Cuts.PointFiltration
open scoped BassTrace.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) (realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
omit [DecidableEq Y] [Γ.LocallyFinite] in
include hK in
lemma original_card_bound : ∀ s∈K.faces,s.card≤n+1 := by
  intro s hs
  obtain ⟨σ,_,hst,hc,_⟩ := hK s hs
  exact (Finset.card_le_card hst).trans_eq hc
omit [Γ.LocallyFinite] in
lemma faceComponent_mem_space (x : X) (F : (Q.point x).FinalFace)
    {p : Y →₀ ℝ} (hp : p∈(Q.point x).faceComponent F) :
    p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
  have hh := ((Q.point x).faceComponent_subset F hp).1
  have htop := (Q.point x).subset ((Q.point x).faceLevel_le F) le_rfl hh
  exact (Q.top_space x) ▸ htop
omit [Γ.LocallyFinite] in
include hK in
lemma faceComponent_distance (hR : 0≤R) (x : X) (F : (Q.point x).FinalFace)
    {p q : Y →₀ ℝ} (hp : p∈(Q.point x).faceComponent F)
    (hq : q∈(Q.point x).faceComponent F) :
    realizationDistance Γ hΓ K n p q≤2*R := by
  by_cases hz : (Q.point x).faceLevel F=0
  · have he : (Q.point x).faceComponent F=
        connectedComponentIn ((Q.pair 0).P.val x) (Cuts.vertexMean F.val) := by
      simp only [faceComponent,hz,stratum,below,ite_true,Set.sdiff_empty]
      rfl
    have heq : p=q := (zero_component_subsingleton Q (original_card_bound Γ hK) x _) (he ▸ hp) (he ▸ hq)
    subst q
    have hr : realizationDistance Γ hΓ K n p p=0 := by
      simp [realizationDistance,FinProbability.rho,FinProbability.transport_self]
    rw [hr]
    positivity
  · have hi : (Q.point x).faceLevel F-1<n := by
      have := (Q.point x).faceLevel_le F
      omega
    apply Q.diameter _ hi x ((Q.point x).faceComponent F)
      (isPreconnected_connectedComponentIn) ?_ p hp q hq
    have he : (Q.point x).stratum ((Q.point x).faceLevel F)=
        (Q.pair ((Q.point x).faceLevel F-1+1)).P.val x\
          (Q.pair ((Q.point x).faceLevel F-1)).P.val x := by
      have hi' : (Q.point x).faceLevel F-1+1=(Q.point x).faceLevel F := by omega
      rw [hi']
      simp only [stratum,below,if_neg hz]
      rfl
    exact he ▸ (Q.point x).faceComponent_subset F
def labelWindow (n : ℕ) (R : ℝ) (s : Finset Y) : Finset Y :=
  s.biUnion (neighborhood Γ (⌊(2*R)*Real.sqrt (n : ℝ)⌋₊+n))
include hK in
lemma component_support_subset (hn : 0<n) (hR : 0≤R) (x : X)
    (F : (Q.point x).FinalFace) (s : Finset Y)
    (hFs : Cuts.vertexMean F.val∈convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))
    {v : Y →₀ ℝ} (hv : v∈(Q.point x).faceComponent F) :
    v.support⊆labelWindow Γ n R s := by
  let p := pointProbability K ⟨Cuts.vertexMean F.val,
    faceComponent_mem_space Γ hΓ Q x F ((Q.point x).mean_mem_component F)⟩
  let q := pointProbability K ⟨v,faceComponent_mem_space Γ hΓ Q x F hv⟩
  have hp : p.coeff=Cuts.vertexMean F.val := pointProbability_coeff K _
  have hq : q.coeff=v := pointProbability_coeff K _
  obtain ⟨τ,hτ,hqτ,hcard,hconn⟩ := hK q.coeff.support (pointProbability_face K _)
  have hdist : @FinProbability.rho Y (graphMetric Γ hΓ).toPseudoMetricSpace n p q≤2*R := by
    rw [← realizationDistance_apply Γ hΓ K n p q (pointProbability_face K _) (pointProbability_face K _),hp,hq]
    exact faceComponent_distance Γ hΓ Q hK hR x F ((Q.point x).mean_mem_component F) hv
  have hmem := meeting_simplex_vertices Γ hΓ hn p q τ hcard hconn hqτ (2*R)
    (by positivity) hdist
  have hps : p.coeff.support⊆s := by
    rw [← hp,simplexVertices,Finset.coe_image,p.mem_geometric_simplex] at hFs
    exact hFs
  rw [← hq]
  exact hqτ.trans (hmem.trans (Finset.biUnion_subset_biUnion_of_subset_left _ hps))
end Sparse.GraphGeometry
namespace Sparse
open Set Finset
open scoped BassTrace.Sparse Classical
variable {Y : Type*}
def supportVertices (U : Set (Y →₀ ℝ)) : Set Y :=
  {y | ∃p∈U,y∈p.support}
lemma supportVertices_mono {U V : Set (Y →₀ ℝ)} (h : U⊆V) :
    supportVertices U⊆supportVertices V := by
  rintro y ⟨p,hp,hy⟩
  exact ⟨p,h hp,hy⟩
variable {H X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hK in
lemma componentSupport_subset (hn : 0<n) (hR : 0≤R) (x : X)
    (F : (Q.point x).FinalFace) (s : Finset Y)
    (hFs : Cuts.vertexMean F.val∈convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) :
    supportVertices ((Q.point x).faceComponent F)⊆
      (GraphGeometry.labelWindow Γ n R s : Set Y) := by
  rintro y ⟨p,hp,hy⟩
  exact GraphGeometry.component_support_subset Γ hΓ Q hK hn hR x F s hFs hp hy
include hK in
lemma componentSupport_finite (hn : 0<n) (hR : 0≤R) (x : X)
    (F : (Q.point x).FinalFace) :
    (supportVertices ((Q.point x).faceComponent F)).Finite := by
  have hmK := GraphGeometry.faceComponent_mem_space Γ hΓ Q x F ((Q.point x).mean_mem_component F)
  let p := GraphGeometry.pointProbability K ⟨Cuts.vertexMean F.val,hmK⟩
  have hp : p.coeff=Cuts.vertexMean F.val := GraphGeometry.pointProbability_coeff K _
  have hms : Cuts.vertexMean F.val∈convexHull ℝ
      (simplexVertices p.coeff.support : Set (Y →₀ ℝ)) := by
    rw [← hp,simplexVertices,Finset.coe_image,p.mem_geometric_simplex]
  exact (Finset.finite_toSet (GraphGeometry.labelWindow Γ n R p.coeff.support)).subset
    (componentSupport_subset Γ hΓ Q hK hn hR x F p.coeff.support hms)
omit [Γ.LocallyFinite] in
lemma componentSupport_nonempty (x : X) (F : (Q.point x).FinalFace) :
    (supportVertices ((Q.point x).faceComponent F)).Nonempty := by
  let p := GraphGeometry.pointProbability K ⟨Cuts.vertexMean F.val,
    GraphGeometry.faceComponent_mem_space Γ hΓ Q x F ((Q.point x).mean_mem_component F)⟩
  have hp := p.coeff_support_nonempty
  obtain ⟨y,hy⟩ := hp
  refine ⟨y,Cuts.vertexMean F.val,(Q.point x).mean_mem_component F,?_⟩
  have he : p.coeff=Cuts.vertexMean F.val := GraphGeometry.pointProbability_coeff K _
  exact he ▸ hy
end Sparse
end BassTrace
end
end OAI
end Mod_FaceFiltration

section Mod_SupportGeometry
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse
open Set Finset
open scoped BassTrace.Sparse Classical
variable {Y X : Type*} [DecidableEq Y] [TopologicalSpace X]
variable {K : PreAbstractSimplicialComplex Y}
variable {T : Cuts.SubdivisionFamily X (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)}
variable (P : Cuts.MarkedFamily T)
lemma marked_localConstancy_window (W : Finset Y) :
    IsLocallyConstant (fun x=>P.val x ∩ probabilitySet W) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let A := W.powerset.filter (fun s=>s∈K.faces)
  have hA : ∀ s∈A, ∀ᶠ y in nhds x,
      P.val y ∩ probabilitySet s=P.val x ∩ probabilitySet s := by
    intro s hs
    have hsK := (Finset.mem_filter.mp hs).2
    have hh := (P.localConstancy_inter (simplexVertices s) ⟨s,hsK,rfl⟩
      (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) subset_rfl).eventually_eq x
    simpa only [simplexVertices,Finset.coe_image,convexHull_single_eq_probabilitySet] using hh
  filter_upwards [(Filter.eventually_all_finite (Finset.finite_toSet A)).mpr hA] with y hy
  have he (z z' : X) (hz : ∀ s∈A,P.val z ∩ probabilitySet s=P.val z' ∩ probabilitySet s) :
      P.val z∩probabilitySet W⊆P.val z'∩probabilitySet W := by
    rintro p ⟨hp,hpW⟩
    have hpK : p∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
      (T.val z).space_eq ▸ (P.marked z).subset_space hp
    let q := GraphGeometry.pointProbability K ⟨p,hpK⟩
    have hq : q.coeff=p := GraphGeometry.pointProbability_coeff K _
    have hsK : p.support∈K.faces := hq ▸ GraphGeometry.pointProbability_face K ⟨p,hpK⟩
    have hs : p.support∈A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hpW.2.2,hsK⟩
    have hpp : p∈probabilitySet p.support := ⟨hpW.1,hpW.2.1,subset_rfl⟩
    exact ⟨((hz _ hs) ▸ (show p∈P.val z∩probabilitySet p.support from ⟨hp,hpp⟩)).1,hpW⟩
  exact Set.Subset.antisymm (he y x hy) (he x y (fun s hs=>(hy s hs).symm))
omit [DecidableEq Y] [TopologicalSpace X] in
lemma connectedComponentIn_inter_of_subset {V : Type*} [TopologicalSpace V]
    (S W : Set V) (p : V) (hp : p∈S)
    (hW : connectedComponentIn S p⊆W) :
    connectedComponentIn (S∩W) p=connectedComponentIn S p := by
  apply Set.Subset.antisymm (connectedComponentIn_mono p Set.inter_subset_left)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hp) (fun _ h=>⟨connectedComponentIn_subset S p h,hW h⟩)
end Sparse
namespace Sparse.Cuts.PointFiltration
open Set Finset
open scoped Classical
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
variable (Q Q' : PointFiltration K n)
lemma faceLevel_eq_of_window (F : Finset V)
    (hF : F∈(Q.T 0).faces) (hF' : F∈(Q'.T 0).faces)
    (W : Set V) (hm : vertexMean F∈W)
    (hZ : ∀ i,i≤n → Q.Z i∩W=Q'.Z i∩W) :
    Q.faceLevel ⟨F,hF⟩=Q'.faceLevel ⟨F,hF'⟩ := by
  apply Nat.le_antisymm
  · apply (Q.mean_mem_iff_level_le ⟨F,hF⟩ (Q'.faceLevel_le ⟨F,hF'⟩)).mp
    exact ((hZ _ (Q'.faceLevel_le ⟨F,hF'⟩)).symm ▸
      (show vertexMean F∈Q'.Z (Q'.faceLevel ⟨F,hF'⟩)∩W from
        ⟨Q'.mean_mem_faceLevel ⟨F,hF'⟩,hm⟩)).1
  · apply (Q'.mean_mem_iff_level_le ⟨F,hF'⟩ (Q.faceLevel_le ⟨F,hF⟩)).mp
    exact ((hZ _ (Q.faceLevel_le ⟨F,hF⟩)) ▸
      (show vertexMean F∈Q.Z (Q.faceLevel ⟨F,hF⟩)∩W from
        ⟨Q.mean_mem_faceLevel ⟨F,hF⟩,hm⟩)).1
lemma stratum_inter_eq_of_window (W : Set V)
    (hZ : ∀ i,i≤n → Q.Z i∩W=Q'.Z i∩W) (i : ℕ) (hi : i≤n) :
    Q.stratum i∩W=Q'.stratum i∩W := by
  have he (A B : Set V) : (A\B)∩W=(A∩W)\(B∩W) := by ext p; simp; tauto
  unfold stratum
  rw [he,he,hZ i hi]
  congr 1
  unfold below
  split_ifs with hz
  · rfl
  · exact hZ (i-1) (by omega)
lemma faceComponent_eq_of_window (F : Finset V)
    (hF : F∈(Q.T 0).faces) (hF' : F∈(Q'.T 0).faces)
    (W : Set V)
    (hW : Q.faceComponent ⟨F,hF⟩⊆W) (hW' : Q'.faceComponent ⟨F,hF'⟩⊆W)
    (hZ : ∀ i,i≤n → Q.Z i∩W=Q'.Z i∩W) :
    Q.faceComponent ⟨F,hF⟩=Q'.faceComponent ⟨F,hF'⟩ := by
  have hlev := Q.faceLevel_eq_of_window Q' F hF hF' W
    (hW (Q.mean_mem_component ⟨F,hF⟩)) hZ
  change connectedComponentIn (Q.stratum (Q.faceLevel ⟨F,hF⟩)) (vertexMean F)=
    connectedComponentIn (Q'.stratum (Q'.faceLevel ⟨F,hF'⟩)) (vertexMean F)
  rw [← BassTrace.Sparse.connectedComponentIn_inter_of_subset
    (Q.stratum (Q.faceLevel ⟨F,hF⟩)) W (vertexMean F)
    (Q.mean_mem_stratum ⟨F,hF⟩) hW]
  rw [Q.stratum_inter_eq_of_window Q' W hZ _ (Q.faceLevel_le ⟨F,hF⟩),hlev]
  exact BassTrace.Sparse.connectedComponentIn_inter_of_subset
    (Q'.stratum (Q'.faceLevel ⟨F,hF'⟩)) W (vertexMean F)
    (Q'.mean_mem_stratum ⟨F,hF'⟩) hW'
end Sparse.Cuts.PointFiltration
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K) (realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
include hK in
lemma component_subset_window (hn : 0<n) (hR : 0≤R) (x : X)
    (F : (Q.point x).FinalFace) (s : Finset Y)
    (hFs : Cuts.vertexMean F.val∈convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) :
    (Q.point x).faceComponent F⊆probabilitySet (labelWindow Γ n R s) := by
  intro v hv
  let p := pointProbability K ⟨v,faceComponent_mem_space Γ hΓ Q x F hv⟩
  have hp : p.coeff=v := pointProbability_coeff K _
  have hh : v∈probabilitySet v.support := by
    rw [←hp]
    exact ⟨p.nonneg,by simpa only [coefficientSum_apply] using p.total,subset_rfl⟩
  exact ⟨hh.1,hh.2.1,component_support_subset Γ hΓ Q hK hn hR x F s hFs hv⟩
include hK in
lemma faceComponents_eq_local (hn : 0<n) (hR : 0≤R) (s : Finset Y) (hs : s∈K.faces)
    (x : X) : ∀ᶠ y in nhds x,
    (Cuts.restrictComplex ((Q.pair 0).T.val y).complex
      (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))).faces=
    (Cuts.restrictComplex ((Q.pair 0).T.val x).complex
      (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))).faces ∧
    ∀ (F : Finset (Y →₀ ℝ))
      (hFx : F∈((Q.pair 0).T.val x).complex.faces)
      (hFy : F∈((Q.pair 0).T.val y).complex.faces),
      convexHull ℝ (F : Set (Y →₀ ℝ))⊆
        convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)) →
      (Q.point y).faceComponent ⟨F,hFy⟩=(Q.point x).faceComponent ⟨F,hFx⟩ := by
  let W := probabilitySet (labelWindow Γ n R s)
  have hZ : ∀ i∈Finset.range (n+1), ∀ᶠ y in nhds x,
      (Q.point y).Z i∩W=(Q.point x).Z i∩W := by
    intro i _
    exact (marked_localConstancy_window (Q.pair i).P (labelWindow Γ n R s)).eventually_eq x
  filter_upwards [((Q.pair 0).T.localConstancy (simplexVertices s) ⟨s,hs,rfl⟩).eventually_eq x,
    (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (n+1)))).mpr hZ] with y hT hy
  refine ⟨hT,?_⟩
  intro F hFx hFy hFs
  have hm := hFs (Cuts.vertexMean_mem_convexHull
    (((Q.pair 0).T.val x).complex.nonempty_of_mem_faces hFx))
  apply (Q.point y).faceComponent_eq_of_window (Q.point x) F hFy hFx W
    (component_subset_window Γ hΓ Q hK hn hR y ⟨F,hFy⟩ s hm)
    (component_subset_window Γ hΓ Q hK hn hR x ⟨F,hFx⟩ s hm)
  intro i hi
  exact hy i (Finset.mem_range.mpr (by omega))
end Sparse.GraphGeometry
namespace Sparse.OrbitForms
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y : Type*} [Group H] [MulAction H Y]
private def componentVectorEmbedding : (Y →₀ ℝ) →ₗ[ℝ] lp (fun _ : Y => ℝ) 2 :=
  Finsupp.linearCombination ℝ (fun y => lp.single 2 y 1)
private lemma componentVectorEmbedding_apply (v : Y →₀ ℝ) (y : Y) :
    componentVectorEmbedding v y = v y := by
  simp only [componentVectorEmbedding,Finsupp.linearCombination_apply, Finsupp.sum,
    lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,lp.single_apply]
  simp [Pi.single_apply,eq_comm]
lemma push_norm (h : H) (p : Y →₀ ℝ) : ‖push h p‖=‖p‖ := by
  change ‖componentVectorEmbedding (push h p)‖=‖componentVectorEmbedding p‖
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal)]
  congr 1
  simp only [componentVectorEmbedding_apply,push_apply]
  exact (Equiv.tsum_eq (MulAction.toPerm h⁻¹ : Y ≃ Y) (fun i=>‖p i‖ ^ (2:ENNReal).toReal))
def pushIsometry (h : H) : (Y →₀ ℝ) ≃ₗᵢ[ℝ] (Y →₀ ℝ) where
  __ := push h
  norm_map' := push_norm h
def pushHomeomorph (h : H) : (Y →₀ ℝ) ≃ₜ (Y →₀ ℝ) :=
  (pushIsometry h).toHomeomorph
variable {X : Type*} [TopologicalSpace X] [MulAction H X]
variable {K : Geometry.SimplicialComplex ℝ (Y →₀ ℝ)}
variable {ρ : (Y →₀ ℝ) → (Y →₀ ℝ) → ℝ} {R : ℝ} {n : ℕ}
variable (Q : SeparatingFiltration (H := H) (X := X) K ρ R n)
namespace SeparatingFiltration
def translateFace (h : H) (x : X) (F : (Q.point x).FinalFace) :
    (Q.point (h • x)).FinalFace :=
  ⟨F.val.map (push h).toEmbedding,(Q.pair 0).equivariant h x F.val F.property⟩
lemma translateFace_mean (h : H) (x : X) (F : (Q.point x).FinalFace) :
    Cuts.vertexMean (Q.translateFace h x F).val=push h (Cuts.vertexMean F.val) :=
  Cuts.vertexMean_map (push h).toAffineEquiv
    (((Q.pair 0).T.val x).complex.nonempty_of_mem_faces F.property)
lemma push_mem_marked_iff (h : H) (x : X) (i : ℕ) (p : Y →₀ ℝ) :
    push h p∈(Q.point (h • x)).Z i ↔ p∈(Q.point x).Z i := by
  constructor
  · intro hp
    have hh := (Q.pair i).markedEquivariant h⁻¹ (h • x) (push h p) hp
    change p∈(Q.pair i).P.val x
    simpa only [push_inv_push,inv_smul_smul] using hh
  · exact (Q.pair i).markedEquivariant h x p
lemma translateFace_level (h : H) (x : X) (F : (Q.point x).FinalFace) :
    (Q.point (h • x)).faceLevel (Q.translateFace h x F)=(Q.point x).faceLevel F := by
  apply Nat.le_antisymm
  · apply ((Q.point (h • x)).mean_mem_iff_level_le _ ((Q.point x).faceLevel_le F)).mp
    rw [Q.translateFace_mean,Q.push_mem_marked_iff]
    exact (Q.point x).mean_mem_faceLevel F
  · apply ((Q.point x).mean_mem_iff_level_le F ((Q.point (h • x)).faceLevel_le _)).mp
    have hh := (Q.point (h • x)).mean_mem_faceLevel (Q.translateFace h x F)
    rwa [Q.translateFace_mean,Q.push_mem_marked_iff] at hh
lemma push_mem_stratum_iff (h : H) (x : X) (i : ℕ) (p : Y →₀ ℝ) :
    push h p∈(Q.point (h • x)).stratum i ↔ p∈(Q.point x).stratum i := by
  simp only [Cuts.PointFiltration.stratum,Cuts.PointFiltration.below,Set.mem_sdiff,
    Q.push_mem_marked_iff]
  split_ifs <;> simp only [Set.mem_empty_iff_false,Q.push_mem_marked_iff]
lemma stratum_image (h : H) (x : X) (i : ℕ) :
    push h '' (Q.point x).stratum i=(Q.point (h • x)).stratum i := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (Q.push_mem_stratum_iff h x i q).mpr hq
  · intro hp
    refine ⟨push h⁻¹ p,?_,?_⟩
    · have hh := (Q.push_mem_stratum_iff h⁻¹ (h • x) i p).mpr hp
      simpa only [inv_smul_smul] using hh
    · rw [←push_mul,mul_inv_cancel,push_one]
lemma translateFace_component (h : H) (x : X) (F : (Q.point x).FinalFace) :
    (Q.point (h • x)).faceComponent (Q.translateFace h x F)=
      push h '' (Q.point x).faceComponent F := by
  unfold Cuts.PointFiltration.faceComponent
  rw [Q.translateFace_level,Q.translateFace_mean]
  rw [←Q.stratum_image h x ((Q.point x).faceLevel F)]
  exact ((pushHomeomorph h).image_connectedComponentIn
    ((Q.point x).mean_mem_stratum F)).symm
end SeparatingFiltration
end Sparse.OrbitForms
end BassTrace
end
end OAI
end Mod_SupportGeometry

section Mod_ZeroCarriers
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace PointFiltration
variable (Q : PointFiltration K n)
lemma face_in_zero_carrier (hK : ∀ F ∈ K.faces, F.card ≤ n+1)
    {i : ℕ} (hi : i ≤ n) {z : V} (hz : z ∈ Q.Z 0) :
    ∃ S ∈ (Q.T i).faces, S.card = i+1 ∧ ∀ F ∈ (Q.T 0).faces,
      F.card = i+1 → convexHull ℝ (F : Set V) ⊆ Q.Z i → z ∈ F →
      convexHull ℝ (F : Set V) ⊆ convexHull ℝ (S : Set V) := by
  obtain ⟨S,hS,_,_,hc,_,huniq⟩ := Q.zero_carrier hK hi hz
  refine ⟨S,hS,hc,?_⟩
  intro F hF hFc hFZ hzF
  obtain ⟨D,hD⟩ := Q.refines (Nat.zero_le i) hi
  obtain ⟨U,hU,hUZ,hFU⟩ := D.carrier_marked (Q.marked i hi) (hD.symm ▸ hF) hFZ
  have hu := Q.dimension_bound hK hi hU hUZ
  have hlu := (Q.T 0).indep hF |>.card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hFU.trans (convexHull_subset_affineSpan _)))
  have hcU : U.card = i+1 := by omega
  have he : U = S := huniq U hU (hFU (subset_convexHull ℝ _ hzF)) hcU
  exact he ▸ hFU
lemma flagged_cofaces_card_le_two (hK : ∀ F ∈ K.faces, F.card ≤ n+1)
    {i : ℕ} (hi : i < n) {z : V} (hz : z ∈ Q.Z 0) {F : Finset V}
    (hFc : F.card = i+1) (hzF : z ∈ F) (B : Finset (Finset V))
    (hB : ∀ E ∈ B, E ∈ (Q.T 0).faces ∧ E.card = i+2 ∧
      convexHull ℝ (E : Set V) ⊆ Q.Z (i+1) ∧ F ⊆ E) : B.card ≤ 2 := by
  obtain ⟨S,_,hSc,hS⟩ := Q.face_in_zero_carrier hK (show i+1 ≤ n by omega) hz
  apply BassTrace.Sparse.facet_coface_card_le_two (Q.T 0) (S := S) ⟨z,hzF⟩
  · omega
  · exact fun E hE => (hB E hE).1
  · intro E hE
    obtain ⟨_,hc,_,hFE⟩ := hB E hE
    exact ⟨hFE,by omega⟩
  · intro E hE
    obtain ⟨hE,hc,hEZ,hFE⟩ := hB E hE
    exact (subset_convexHull ℝ _).trans (hS E hE (by omega) hEZ (hFE hzF))
def pointedFlags (Q : PointFiltration K n) (Ω : Finset (Finset V)) (z : V) : ℕ → Finset (List (Finset V))
  | 0 => if {z} ∈ Ω ∧ ({z} : Finset V) ∈ (Q.T 0).faces ∧ z ∈ Q.Z 0
      then { [{z}] } else ∅
  | k+1 => (pointedFlags Q Ω z k).biUnion fun L =>
      (Ω.filter fun E => E ∈ (Q.T 0).faces ∧ E.card = k+2 ∧
        convexHull ℝ (E : Set V) ⊆ Q.Z (k+1) ∧ L.headD ∅ ⊆ E).image
        (fun E => E :: L)
lemma pointedFlags_head {Ω : Finset (Finset V)} {z : V} {k : ℕ}
    {L : List (Finset V)} (hL : L ∈ Q.pointedFlags Ω z k) :
    (L.headD ∅).card = k+1 ∧ z ∈ L.headD ∅ := by
  induction k generalizing L with
  | zero =>
    simp only [pointedFlags] at hL
    split_ifs at hL with h
    · simp only [Finset.mem_singleton] at hL
      subst L
      simp
    · simp at hL
  | succ k ih =>
    rw [pointedFlags] at hL
    obtain ⟨M,hM,hL⟩ := Finset.mem_biUnion.mp hL
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨_,_,hc,_,hME⟩ := Finset.mem_filter.mp hE
    exact ⟨hc,hME (ih hM).2⟩
lemma pointedFlags_card (hK : ∀ F ∈ K.faces, F.card ≤ n+1)
    (Ω : Finset (Finset V)) {z : V} (hz : z ∈ Q.Z 0) {k : ℕ} (hk : k ≤ n) :
    (Q.pointedFlags Ω z k).card ≤ 2^k := by
  induction k with
  | zero =>
    simp only [pointedFlags]
    split_ifs <;> simp
  | succ k ih =>
    rw [pointedFlags]
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _L ∈ Q.pointedFlags Ω z k, 2 := by
        apply Finset.sum_le_sum
        intro L hL
        apply Finset.card_image_le.trans
        apply Q.flagged_cofaces_card_le_two hK (by omega) hz
          (Q.pointedFlags_head hL).1 (Q.pointedFlags_head hL).2
        intro E hE
        exact (Finset.mem_filter.mp hE).2
      _ = (Q.pointedFlags Ω z k).card * 2 := by simp [Nat.mul_comm]
      _ ≤ 2^k * 2 := Nat.mul_le_mul_right 2 (ih (by omega))
      _ = 2^(k+1) := (pow_succ 2 k).symm
end PointFiltration
end
end BassTrace.Sparse.Cuts
end OAI
end Mod_ZeroCarriers

section Mod_FiniteAverages
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.FiniteAverage
open Set Finset MeasureTheory
open scoped Classical
noncomputable section
section AlgebraicNorm
variable (V : Type*) [AddCommGroup V] [Module ℝ V]
private abbrev BIndex := Module.Free.ChooseBasisIndex ℝ V
private def embedding : V →ₗ[ℝ] lp (fun _ : BIndex V=>ℝ) 2 :=
  (Finsupp.linearCombination ℝ (fun i=>lp.single 2 i 1)).comp
    (Module.Free.chooseBasis ℝ V).repr.toLinearMap
private lemma embedding_apply (v : V) (i : BIndex V) :
    embedding V v i=(Module.Free.chooseBasis ℝ V).repr v i := by
  simp only [embedding,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    Finsupp.linearCombination_apply,Finsupp.sum,lp.coeFn_sum,lp.coeFn_smul,
    Finset.sum_apply,Pi.smul_apply,lp.single_apply]
  simp [Pi.single_apply,eq_comm]
private lemma embedding_injective : Function.Injective (embedding V) := by
  intro v w h
  apply (Module.Free.chooseBasis ℝ V).repr.injective
  ext i
  simpa only [embedding_apply] using congrArg (fun f : lp (fun _ : BIndex V=>ℝ) 2=>f i) h
private abbrev algebraicNormedGroup : NormedAddCommGroup V :=
  NormedAddCommGroup.induced _ _ (embedding V) (embedding_injective V)
private abbrev algebraicNormedSpace : letI := algebraicNormedGroup V; NormedSpace ℝ V :=
  NormedSpace.induced ℝ _ _ (embedding V)
end AlgebraicNorm
variable {X V W : Type*} [MeasurableSpace X]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable (μ : Measure X)
def average (f : SimpleFunc X V) : V :=
  ∑v∈f.range, μ.real (f⁻¹' {v}) • v
lemma average_add [IsFiniteMeasure μ] (f g : SimpleFunc X V) :
    average μ (f+g)=average μ f+average μ g := by
  let :=  algebraicNormedGroup V
  let :=  algebraicNormedSpace V
  simpa only [average,SimpleFunc.integral_eq] using
    SimpleFunc.integral_add (f.integrable_of_isFiniteMeasure) (g.integrable_of_isFiniteMeasure)
lemma average_map [IsFiniteMeasure μ] (L : V →ₗ[ℝ] W) (f : SimpleFunc X V) :
    average μ (f.map L)=L (average μ f) := by
  let :=  algebraicNormedGroup V
  let :=  algebraicNormedSpace V
  let :=  algebraicNormedGroup W
  let :=  algebraicNormedSpace W
  rw [average,← SimpleFunc.integral_eq,
    SimpleFunc.map_integral f L f.integrable_of_isFiniteMeasure L.map_zero]
  simp only [average,map_sum,map_smul]
lemma average_const [IsProbabilityMeasure μ] (v : V) :
    average μ (SimpleFunc.const X v)=v := by
  let :=  algebraicNormedGroup V
  let :=  algebraicNormedSpace V
  rw [average,← SimpleFunc.integral_eq,SimpleFunc.integral_const]
  simp
lemma average_precomp {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (h : Z → X) (hh : MeasurePreserving h ν μ) (hs : Function.Surjective h)
    (f : SimpleFunc X V) :
    average ν (f.comp h hh.measurable)=average μ f := by
  have he : (f.comp h hh.measurable).range=f.range := by
    ext v
    simp only [SimpleFunc.mem_range,Set.mem_range]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨h z,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := hs x
      exact ⟨z,rfl⟩
  unfold average
  rw [he]
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  exact hh.measureReal_preimage (f.measurableSet_fiber v).nullMeasurableSet
section LocallyConstant
variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
variable {A : Type*}
def ofLocallyConstant (f : X → A) (hf : IsLocallyConstant f) : SimpleFunc X A where
  toFun := f
  measurableSet_fiber' v := (hf.isClopen_fiber v).isOpen.measurableSet
  finite_range' := hf.range_finite
@[simp] lemma ofLocallyConstant_apply (f : X → A) (hf : IsLocallyConstant f) (x : X) :
    ofLocallyConstant f hf x=f x := rfl
end LocallyConstant
variable [IsFiniteMeasure μ]
lemma average_complex_eq_integral (f : SimpleFunc X ℂ) :
    average μ f=∫x,f x∂μ := by
  rw [average,← SimpleFunc.integral_eq]
  exact f.integral_eq_integral f.integrable_of_isFiniteMeasure
lemma norm_average_le_integral_norm (f : SimpleFunc X ℂ) :
    ‖average μ f‖≤∫x,‖f x‖∂μ := by
  rw [average_complex_eq_integral]
  exact norm_integral_le_integral_norm _
end
end BassTrace.FiniteAverage
end OAI
end Mod_FiniteAverages

section Mod_ClosedPaths
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Paths
open scoped BigOperators
section
variable {G ι : Type*} [Group G] [Fintype ι]
abbrev GroupMatrix := Matrix ι ι (MonoidAlgebra ℂ G)
abbrev ScalarMatrix := Matrix ι ι ℂ
def coefficient (e : GroupMatrix (G := G) (ι := ι)) (s : G) : ScalarMatrix (ι := ι) :=
  fun i j => (e i j).coeff s
def support (e : GroupMatrix (G := G) (ι := ι)) : Finset G := by
  classical
  exact Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (e i j).coeff.support
omit [Group G] in
lemma mem_support (e : GroupMatrix (G := G) (ι := ι)) (s : G) :
    s ∈ support e ↔ coefficient e s ≠ 0 := by
  classical
  simp only [support, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finsupp.mem_support_iff]
  constructor
  · rintro ⟨i,j,h⟩ he
    exact h (congrFun (congrFun he i) j)
  · intro h
    by_contra he
    apply h
    ext i j
    by_contra hij
    exact he ⟨i,j,hij⟩
omit [Group G] in
lemma entry_support_subset (e : GroupMatrix (G := G) (ι := ι)) (i j : ι) :
    (e i j).coeff.support ⊆ support e := by
  classical
  intro s hs
  simp only [support, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨i,j,hs⟩
lemma coefficient_mul (e f : GroupMatrix (G := G) (ι := ι)) (t : G) :
    coefficient (e*f) t = ∑ s ∈ support e, coefficient e s * coefficient f (s⁻¹*t) := by
  classical
  ext i j
  simp only [coefficient, Matrix.mul_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.sum_apply, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_subset (entry_support_subset e i k)
  intro s _ hs
  rw [Finsupp.notMem_support_iff.mp hs, zero_mul]
def kernel (e : GroupMatrix (G := G) (ι := ι)) (h k : G) : ScalarMatrix (ι := ι) :=
  coefficient e (h⁻¹*k)
omit [Fintype ι] in
lemma kernel_left_invariant (e : GroupMatrix (G := G) (ι := ι)) (c h k : G) :
    kernel e (c*h) (c*k) = kernel e h k := by
  simp [kernel, mul_assoc]
lemma kernel_row_finite (e : GroupMatrix (G := G) (ι := ι)) (h : G) :
    Function.HasFiniteSupport (kernel e h) := by
  classical
  apply (support e).finite_toSet.image (fun s => h*s) |>.subset
  intro k hk
  refine ⟨h⁻¹*k, (mem_support e _).mpr hk, ?_⟩
  simp
lemma kernel_column_finite (e : GroupMatrix (G := G) (ι := ι)) (k : G) :
    Function.HasFiniteSupport (fun h => kernel e h k) := by
  classical
  apply (support e).finite_toSet.image (fun s => k*s⁻¹) |>.subset
  intro h hh
  refine ⟨h⁻¹*k, (mem_support e _).mpr hh, ?_⟩
  simp
lemma kernel_idempotent (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e) (h k : G) :
    (∑ s ∈ support e, kernel e h (h*s) * kernel e (h*s) k) = kernel e h k := by
  have hh := coefficient_mul e e (h⁻¹*k)
  rw [he] at hh
  simpa only [kernel, mul_inv_rev, inv_mul_cancel_left, mul_assoc] using hh.symm
lemma kernel_idempotent_finsum (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (h k : G) :
    (∑ᶠ u, kernel e h u * kernel e u k) = kernel e h k := by
  classical
  have hs : Function.support (fun u => kernel e h u * kernel e u k) ⊆
      (fun s => h*s) '' (support e : Set G) := by
    intro u hu
    refine ⟨h⁻¹*u, (mem_support e _).mpr ?_, by simp⟩
    intro hz
    exact hu (by change coefficient e (h⁻¹*u) * _ = 0; rw [hz, zero_mul])
  rw [finsum_eq_finsetSum_of_support_subset (f := fun u : G => kernel e h u * kernel e u k) (s := (support e).image (fun s => h*s))
    (by simpa only [Finset.coe_image] using hs)]
  rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel hab)]
  exact kernel_idempotent e he h k
end
section
variable {G : Type*} [Group G]
def pathSetoid (g : G) (n : ℕ) : Setoid (Fin (n+1) → G) where
  r h k := ∃ c : Subgroup.centralizer ({g} : Set G), ∀ i, (c : G)*h i = k i
  iseqv := ⟨fun h => ⟨1, by simp⟩, by
    rintro h k ⟨c,hc⟩
    refine ⟨c⁻¹, fun i => ?_⟩
    rw [← hc i]
    simp,
    by
    rintro h k l ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨d*c, fun i => ?_⟩
    change ((d:G)*(c:G))*h i = l i
    rw [mul_assoc,hc,hd]⟩
abbrev Orbit (g : G) (n : ℕ) := Quotient (pathSetoid g n)
def increment (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin (n+1)) : G :=
  (h i)⁻¹ * (if i = Fin.last n then g*h 0 else h (finRotate (n+1) i))
lemma increment_castSucc (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin n) :
    increment g n h i.castSucc = (h i.castSucc)⁻¹*h i.succ := by
  simp [increment,Fin.castSucc_ne_last]
lemma increment_last (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    increment g n h (Fin.last n) = (h (Fin.last n))⁻¹*g*h 0 := by
  simp [increment,mul_assoc]
lemma increment_invariant (g : G) (n : ℕ)
    (c : Subgroup.centralizer ({g} : Set G)) (h : Fin (n+1) → G) :
    increment g n (fun i => c*h i) = increment g n h := by
  funext i
  have hc := Subgroup.mem_centralizer_singleton_iff.mp c.property
  simp only [increment]
  split_ifs
  · rw [← mul_assoc g, ← hc, mul_assoc (c:G)]
    simp [mul_assoc]
  · simp [mul_assoc]
lemma increment_eq_imp_related (g : G) (n : ℕ) (h k : Fin (n+1) → G)
    (he : increment g n h = increment g n k) : pathSetoid g n h k := by
  let c : G := k 0*(h 0)⁻¹
  have hk (i : Fin (n+1)) : k i = c*h i := by
    induction i using Fin.induction with
    | zero => simp [c]
    | succ i hi =>
      have hi' := congrFun he i.castSucc
      rw [increment_castSucc,increment_castSucc,hi] at hi'
      have hm := congrArg (fun z => (c*h i.castSucc)*z) hi'
      simpa [mul_assoc] using hm.symm
  have ht := congrFun he (Fin.last n)
  rw [increment_last,increment_last,hk (Fin.last n),hk 0] at ht
  have hcg := congrArg (fun z => h (Fin.last n)*z*(h 0)⁻¹) ht
  have hc' : g = c⁻¹*g*c := by simpa [mul_inv_rev,mul_assoc] using hcg
  have hc : c*g = g*c := by
    calc c*g = c*(c⁻¹*g*c) := congrArg (c*·) hc'
         _ = g*c := by group
  exact ⟨⟨c,Subgroup.mem_centralizer_singleton_iff.mpr hc⟩,fun i => (hk i).symm⟩
def orbitIncrement (g : G) (n : ℕ) : Orbit g n → (Fin (n+1) → G) :=
  Quotient.lift (increment g n) (by
    rintro h k ⟨c,hc⟩
    have hk : k = fun i => c*h i := funext fun i => (hc i).symm
    rw [hk,increment_invariant])
lemma orbitIncrement_injective (g : G) (n : ℕ) :
    Function.Injective (orbitIncrement g n) := by
  intro q r
  induction q using Quotient.inductionOn with | _ h =>
    induction r using Quotient.inductionOn with | _ k =>
      exact fun he => Quotient.sound (increment_eq_imp_related g n h k he)
variable {ι : Type*} [Fintype ι]
def weight (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) : ℂ := by
  classical
  exact Matrix.trace (List.ofFn (fun i => coefficient e (increment g n h i))).prod
lemma weight_invariant (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (c : Subgroup.centralizer ({g} : Set G)) (h : Fin (n+1) → G) :
    weight e g n (fun i => c*h i) = weight e g n h := by
  classical
  simp only [weight,increment_invariant]
lemma weight_ne_zero_support (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) (hw : weight e g n h ≠ 0) (i : Fin (n+1)) :
    increment g n h i ∈ support e := by
  classical
  apply (mem_support e _).mpr
  intro hi
  apply hw
  have hz : (0 : ScalarMatrix (ι := ι)) ∈
      List.ofFn (fun j => coefficient e (increment g n h j)) := by
    exact List.mem_ofFn.mpr ⟨i,hi⟩
  simp only [weight,List.prod_eq_zero hz,Matrix.trace_zero]
def orbitWeight (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Orbit g n → ℂ := Quotient.lift (weight e g n) (by
  rintro h k ⟨c,hc⟩
  have hk : k = fun i => c*h i := funext fun i => (hc i).symm
  rw [hk,weight_invariant])
lemma orbitWeight_finite (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Function.HasFiniteSupport (orbitWeight e g n) := by
  classical
  have hfinite : {f : Fin (n+1) → G | ∀ i, f i ∈ support e}.Finite := by
    exact Set.Finite.pi' (fun _ => (support e).finite_toSet)
  apply (hfinite.preimage (orbitIncrement_injective g n).injOn).subset
  intro q hq
  induction q using Quotient.inductionOn with | _ h =>
    exact weight_ne_zero_support e g n h hq
def pathVector (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Orbit g n →₀ ℂ := Finsupp.ofSupportFinite (orbitWeight e g n) (orbitWeight_finite e g n)
end
section
variable {G : Type*} [Group G]
def twist (g : G) (n : ℕ) (h : Fin (n+1) → G) : Fin (n+1) → G :=
  Fin.snoc (fun i : Fin n => h i.succ) (g*h 0)
@[simp] lemma twist_castSucc (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin n) :
    twist g n h i.castSucc = h i.succ := by simp [twist]
@[simp] lemma twist_last (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    twist g n h (Fin.last n) = g*h 0 := by simp [twist]
lemma rotate_castSucc (n : ℕ) (i : Fin n) :
    finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
lemma increment_twist (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    increment g n (twist g n h) = increment g n h ∘ finRotate (n+1) := by
  funext i
  cases n with
  | zero =>
    have hi : i = Fin.last 0 := Fin.ext (by omega)
    subst i
    simp only [Function.comp_apply,finRotate_last,increment_last,twist_last]
    have hz : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hz,increment_last]
    simp [mul_assoc]
    exact twist_last g 0 h
  | succ n =>
    induction i using Fin.lastCases with
    | last =>
      simp only [increment_last,twist_last,Function.comp_apply,finRotate_last]
      have hz : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
      rw [hz,twist_castSucc,increment_castSucc]
      simp [mul_assoc]
    | cast i =>
      rw [increment_castSucc]
      simp only [Function.comp_apply,rotate_castSucc,twist_castSucc]
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.succ_last,twist_last,increment_last,mul_assoc]
      | cast i =>
        rw [← Fin.castSucc_succ,twist_castSucc,increment_castSucc]
variable {ι : Type*} [Fintype ι]
lemma weight_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) : weight e g n (twist g n h) = weight e g n h := by
  classical
  simp only [weight,increment_twist,Function.comp_apply]
  rw [List.ofFn_succ',List.ofFn_succ]
  simp only [rotate_castSucc,finRotate_last,List.prod_concat,List.prod_cons]
  exact Matrix.trace_mul_comm _ _
end
variable {G ι : Type*} [Group G] [Fintype ι]
def prefixProduct (e : GroupMatrix (G := G) (ι := ι)) {n : ℕ}
    (h : Fin (n+1) → G) : ScalarMatrix (ι := ι) := by
  classical
  exact (List.ofFn (fun i : Fin n => kernel e (h i.castSucc) (h i.succ))).prod
lemma weight_eq_prefix (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) : weight e g n h =
      Matrix.trace (prefixProduct e h * kernel e (h (Fin.last n)) (g*h 0)) := by
  classical
  rw [weight,List.ofFn_succ',List.prod_concat]
  simp only [increment_castSucc,increment_last,prefixProduct,kernel,mul_assoc]
lemma prefixProduct_snoc (e : GroupMatrix (G := G) (ι := ι)) (n : ℕ)
    (h : Fin (n+1) → G) (u : G) :
    prefixProduct e (Fin.snoc h u) = prefixProduct e h * kernel e (h (Fin.last n)) u := by
  classical
  unfold prefixProduct
  rw [List.ofFn_succ',List.prod_concat]
  congr 1
  · congr 2
    funext i
    simp [← Fin.castSucc_succ]
  · simp
lemma weight_snoc (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) (u : G) : weight e g (n+1) (Fin.snoc h u) =
    Matrix.trace (prefixProduct e h *
      (kernel e (h (Fin.last n)) u * kernel e u (g*h 0))) := by
  classical
  rw [weight_eq_prefix,prefixProduct_snoc]
  have hz : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
  simp only [Fin.snoc_last,mul_assoc,hz,Fin.snoc_castSucc]
lemma weight_snoc_finite (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) : Function.HasFiniteSupport (fun u => weight e g (n+1) (Fin.snoc h u)) := by
  apply (kernel_row_finite e (h (Fin.last n))).subset
  intro u hu hz
  apply hu
  dsimp only
  rw [weight_snoc,hz,zero_mul,mul_zero,Matrix.trace_zero]
lemma weight_snoc_finsum (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    (∑ᶠ u : G, weight e g (n+1) (Fin.snoc h u)) = weight e g n h := by
  classical
  let f : ScalarMatrix (ι := ι) →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ (prefixProduct e h))
  have hs : Function.HasFiniteSupport (fun u =>
      kernel e (h (Fin.last n)) u * kernel e u (g*h 0)) := by
    apply (kernel_row_finite e (h (Fin.last n))).subset
    intro u hu hz
    apply hu
    dsimp only
    rw [hz,zero_mul]
  simp only [weight_snoc]
  rw [weight_eq_prefix]
  change (∑ᶠ u : G, f (kernel e (h (Fin.last n)) u * kernel e u (g*h 0))) = _
  rw [← map_finsum f hs,kernel_idempotent_finsum e he]
  rfl
end BassTrace.Paths
end
end OAI
end Mod_ClosedPaths

section Mod_PathWeights
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Paths
open scoped BigOperators
section
lemma mapDomain_apply_of_fibre {A B C M : Type*} [AddCommMonoid M]
    (v : A →₀ M) (d : A → B) (b : B) (j : C → A)
    (hj : Function.Injective j) (hf : ∀ a, d a = b ↔ a ∈ Set.range j) :
    (v.mapDomain d) b = ∑ᶠ c : C, v (j c) := by
  classical
  have hs : Function.support (fun a => if d a = b then v a else 0) ⊆ (v.support : Set A) := by
    intro a ha
    by_contra hnot
    apply ha
    simp [Finsupp.notMem_support_iff.mp hnot]
  calc
    (v.mapDomain d) b = ∑ a ∈ v.support, if d a = b then v a else 0 := by
      simp [Finsupp.mapDomain,Finsupp.sum,Finsupp.single_apply,eq_comm]
    _ = ∑ᶠ a : A, if d a = b then v a else 0 :=
      (finsum_eq_finsetSum_of_support_subset _ hs).symm
    _ = ∑ᶠ a ∈ Set.range j, v a := by simp only [finsum_eq_if,← hf]
    _ = ∑ᶠ c : C, v (j c) := finsum_mem_range hj
variable {G : Type*} [Group G]
def deleteLast (g : G) (n : ℕ) : Orbit g (n+1) → Orbit g n :=
  Quotient.map (fun h i => h i.castSucc) (by
    rintro h k ⟨c,hc⟩
    exact ⟨c,fun i => hc i.castSucc⟩)
def insertOrbit (g : G) (n : ℕ) (h : Fin (n+1) → G) (u : G) : Orbit g (n+1) :=
  Quotient.mk _ (Fin.snoc h u)
@[simp] lemma deleteLast_insertOrbit (g : G) (n : ℕ) (h : Fin (n+1) → G) (u : G) :
    deleteLast g n (insertOrbit g n h u) = Quotient.mk _ h := by
  change Quotient.mk (pathSetoid g n) (fun i : Fin (n+1) => Fin.snoc (α := fun _ => G) h u i.castSucc) = Quotient.mk (pathSetoid g n) h
  congr 1
  funext i
  exact Fin.snoc_castSucc (α := fun _ => G) u h i
lemma insertOrbit_injective (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    Function.Injective (insertOrbit g n h) := by
  intro u v huv
  obtain ⟨c,hc⟩ := Quotient.exact huv
  have h0 := hc ((0 : Fin (n+1)).castSucc)
  simp only [Fin.snoc_castSucc] at h0
  have hc1 : (c:G) = 1 := mul_right_cancel (h0.trans (one_mul _).symm)
  have hl := hc (Fin.last (n+1))
  simpa only [Fin.snoc_last,hc1,one_mul] using hl
lemma deleteLast_fibre (g : G) (n : ℕ) (h : Fin (n+1) → G) (q : Orbit g (n+1)) :
    deleteLast g n q = Quotient.mk _ h ↔ q ∈ Set.range (insertOrbit g n h) := by
  constructor
  · induction q using Quotient.inductionOn with | _ k =>
      intro hq
      obtain ⟨c,hc⟩ := Quotient.exact hq
      refine ⟨c*k (Fin.last (n+1)), ?_⟩
      apply Eq.symm
      apply Quotient.sound
      refine ⟨c,fun i => ?_⟩
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simpa only [Fin.snoc_castSucc] using hc i
  · rintro ⟨u,rfl⟩
    exact deleteLast_insertOrbit g n h u
variable {ι : Type*} [Fintype ι]
lemma pathVector_deleteLast (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) :
    (pathVector e g (n+1)).mapDomain (deleteLast g n) = pathVector e g n := by
  classical
  ext q
  induction q using Quotient.inductionOn with | _ h =>
    rw [mapDomain_apply_of_fibre _ _ _ (insertOrbit g n h)
      (insertOrbit_injective g n h) (deleteLast_fibre g n h)]
    change (∑ᶠ u, weight e g (n+1) (Fin.snoc h u)) = weight e g n h
    exact weight_snoc_finsum e he g n h
end
section
variable {G ι : Type*} [Group G] [Fintype ι]
def totalWeight (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) : ℂ :=
  (pathVector e g n).sum fun _ z => z
lemma totalWeight_succ (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : totalWeight e g (n+1) = totalWeight e g n := by
  unfold totalWeight
  rw [← pathVector_deleteLast e he g n]
  exact (Finsupp.sum_mapDomain_index (h := fun (_ : Orbit g n) (z : ℂ) => z)
    (fun _ => rfl) (fun _ _ _ => rfl)).symm
lemma totalWeight_eq_zeroDegree (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : totalWeight e g n = totalWeight e g 0 := by
  induction n with
  | zero => rfl
  | succ n hn => rw [totalWeight_succ e he,hn]
def zeroConjugate (g : G) (q : Orbit g 0) : G := orbitIncrement g 0 q 0
lemma zeroConjugate_mk (g h : G) :
    zeroConjugate g (Quotient.mk _ (fun _ => h)) = h⁻¹*g*h := by
  change increment g 0 (fun _ => h) (Fin.last 0) = _
  exact increment_last g 0 _
lemma zeroConjugate_injective (g : G) : Function.Injective (zeroConjugate g) := by
  intro a b hab
  apply orbitIncrement_injective g 0
  funext i
  have hi : i = (0 : Fin 1) := Fin.ext (by omega)
  subst i
  exact hab
lemma range_zeroConjugate (g : G) : Set.range (zeroConjugate g) = {s | IsConj s g} := by
  ext s
  constructor
  · rintro ⟨q,rfl⟩
    induction q using Quotient.inductionOn with | _ h =>
      change IsConj (increment g 0 h (Fin.last 0)) g
      rw [increment_last]
      apply isConj_iff.mpr
      refine ⟨h 0, ?_⟩
      have hl : Fin.last 0 = (0 : Fin 1) := rfl
      rw [hl]
      group
  · intro hs
    obtain ⟨h,hh⟩ := isConj_iff.mp hs
    refine ⟨Quotient.mk _ (fun _ => h), ?_⟩
    rw [zeroConjugate_mk,← hh]
    group
lemma orbitWeight_zeroDegree (e : GroupMatrix (G := G) (ι := ι)) (g : G)
    (q : Orbit g 0) : orbitWeight e g 0 q = Matrix.trace (coefficient e (zeroConjugate g q)) := by
  classical
  induction q using Quotient.inductionOn with | _ h =>
    change weight e g 0 h = _
    simp only [weight,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
    rfl
lemma totalWeight_finsum (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    totalWeight e g n = ∑ᶠ q, orbitWeight e g n q := by
  classical
  exact (finsum_eq_finsetSum_of_support_subset _ (by
    intro q hq
    exact (Finsupp.mem_support_iff.mpr hq : q ∈ (pathVector e g n).support))).symm
lemma totalWeight_conjugacy (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : totalWeight e g n =
    ∑ᶠ s ∈ {s : G | IsConj s g}, Matrix.trace (coefficient e s) := by
  rw [totalWeight_eq_zeroDegree e he,totalWeight_finsum]
  simp only [orbitWeight_zeroDegree]
  rw [← finsum_mem_range (f := fun s => Matrix.trace (coefficient e s)) (zeroConjugate_injective g),range_zeroConjugate]
end
variable {G : Type*} [Group G]
lemma twist_equivariant (g : G) (n : ℕ) (c : Subgroup.centralizer ({g} : Set G))
    (h : Fin (n+1) → G) : twist g n (fun i => c*h i) = fun i => c*twist g n h i := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [twist_last]
    rw [← mul_assoc,← Subgroup.mem_centralizer_singleton_iff.mp c.property,mul_assoc]
  | cast i => simp only [twist_castSucc]
def orbitTwist (g : G) (n : ℕ) : Orbit g n → Orbit g n :=
  Quotient.map (twist g n) (by
    rintro h k ⟨c,hc⟩
    have hk : k = fun i => c*h i := funext fun i => (hc i).symm
    rw [hk,twist_equivariant]
    exact ⟨c,fun _ => rfl⟩)
lemma orbitIncrement_twist (g : G) (n : ℕ) (q : Orbit g n) :
    orbitIncrement g n (orbitTwist g n q) = orbitIncrement g n q ∘ finRotate (n+1) := by
  induction q using Quotient.inductionOn with | _ h => exact increment_twist g n h
lemma orbitTwist_injective (g : G) (n : ℕ) : Function.Injective (orbitTwist g n) := by
  intro a b hab
  apply orbitIncrement_injective g n
  have he := congrArg (orbitIncrement g n) hab
  rw [orbitIncrement_twist,orbitIncrement_twist] at he
  funext i
  obtain ⟨j,rfl⟩ := (finRotate (n+1)).surjective i
  exact congrFun he j
lemma twist_surjective (g : G) (n : ℕ) : Function.Surjective (twist g n) := by
  intro h
  refine ⟨Fin.cons (α := fun _ => G) (g⁻¹*h (Fin.last n)) (fun i => h i.castSucc), ?_⟩
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp
lemma orbitTwist_surjective (g : G) (n : ℕ) : Function.Surjective (orbitTwist g n) := by
  intro q
  induction q using Quotient.inductionOn with | _ h =>
    obtain ⟨k,rfl⟩ := twist_surjective g n h
    exact ⟨Quotient.mk _ k,rfl⟩
variable {ι : Type*} [Fintype ι]
lemma orbitWeight_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (q : Orbit g n) : orbitWeight e g n (orbitTwist g n q) = orbitWeight e g n q := by
  induction q using Quotient.inductionOn with | _ h => exact weight_twist e g n h
lemma pathVector_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    (pathVector e g n).mapDomain (orbitTwist g n) = pathVector e g n := by
  ext q
  obtain ⟨p,rfl⟩ := orbitTwist_surjective g n q
  rw [Finsupp.mapDomain_apply (orbitTwist_injective g n)]
  exact (orbitWeight_twist e g n p).symm
omit [Fintype ι] in
lemma delete_twist_tuple (g : G) (n : ℕ) (h : Fin (n+2) → G) (i : Fin (n+1)) :
    (fun j => twist g (n+1) h (i.castSucc.succAbove j)) =
      twist g n (fun j => h (i.succ.succAbove j)) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i),twist_last,
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
  | cast j =>
    rw [Fin.castSucc_succAbove_castSucc]
    simp only [twist_castSucc,Fin.succ_succAbove_succ]
def deleteEntry (g : G) (n : ℕ) (i : Fin (n+2)) : Orbit g (n+1) → Orbit g n :=
  Quotient.map (fun h j => h (i.succAbove j)) (by
    rintro h k ⟨c,hc⟩
    exact ⟨c,fun j => hc (i.succAbove j)⟩)
omit [Fintype ι] in
lemma deleteEntry_zero (g : G) (n : ℕ) :
    deleteEntry g n 0 = deleteLast g n ∘ orbitTwist g (n+1) := by
  funext q
  induction q using Quotient.inductionOn with | _ h =>
    change Quotient.mk (pathSetoid g n) (fun j => h j.succ) =
      Quotient.mk (pathSetoid g n) (fun j => twist g (n+1) h j.castSucc)
    simp only [twist_castSucc]
omit [Fintype ι] in
lemma deleteEntry_castSucc_twist (g : G) (n : ℕ) (i : Fin (n+1)) :
    deleteEntry g n i.castSucc ∘ orbitTwist g (n+1) =
      orbitTwist g n ∘ deleteEntry g n i.succ := by
  funext q
  induction q using Quotient.inductionOn with | _ h =>
    change Quotient.mk (pathSetoid g n) (fun j => twist g (n+1) h (i.castSucc.succAbove j)) =
      Quotient.mk (pathSetoid g n) (twist g n (fun j => h (i.succ.succAbove j)))
    rw [delete_twist_tuple]
lemma pathVector_deleteEntry (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) (i : Fin (n+2)) :
    (pathVector e g (n+1)).mapDomain (deleteEntry g n i) = pathVector e g n := by
  induction i using Fin.induction with
  | zero =>
    rw [deleteEntry_zero,Finsupp.mapDomain_comp,pathVector_twist,pathVector_deleteLast e he]
  | succ i hi =>
    apply Finsupp.mapDomain_injective (orbitTwist_injective g n)
    rw [← Finsupp.mapDomain_comp,← deleteEntry_castSucc_twist,Finsupp.mapDomain_comp,
      pathVector_twist,hi,pathVector_twist]
end BassTrace.Paths
end
end OAI
end Mod_PathWeights

section Mod_ExteriorDetector
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Detector
section
open scoped BigOperators
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
lemma ι_mul_ι_neg (u v : M) :
    ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
lemma ι_commute_two (u v w : M) :
    Commute (ExteriorAlgebra.ι R u)
      (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) := by
  change _ * _ = _ * _
  calc
    _ = (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) * ExteriorAlgebra.ι R w :=
      (mul_assoc _ _ _).symm
    _ = -(ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w)) := by
      rw [ι_mul_ι_neg u v, neg_mul, mul_assoc]
    _ = ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R u) := by
      rw [ι_mul_ι_neg u w, mul_neg, neg_neg]
    _ = _ := (mul_assoc _ _ _).symm
lemma ι_commute_degree_two (u : M) {b : ExteriorAlgebra R M} (hb : b ∈ ⋀[R]^2 M) :
    Commute (ExteriorAlgebra.ι R u) b := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R 2] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨v, rfl⟩ := hb
    simpa [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      Matrix.vecTail] using ι_commute_two u (v 0) (v 1)
  | zero => exact Commute.zero_right _
  | add b c _ _ hb hc => exact hb.add_right hc
  | smul a b _ hb =>
    show ExteriorAlgebra.ι R u * (a • b) = (a • b) * ExteriorAlgebra.ι R u
    rw [mul_smul_comm, smul_mul_assoc, hb.eq]
lemma gauge_invariance (u v : M) {b : ExteriorAlgebra R M}
    (hb : b ∈ ⋀[R]^2 M) (m : ℕ) :
    ExteriorAlgebra.ι R u *
        (b + ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v)^m =
      ExteriorAlgebra.ι R u * b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ, ← mul_assoc]
    have hcomm := (ι_commute_degree_two u hb).pow_right m
    have hz : ExteriorAlgebra.ι R u * b^m *
        (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
      rw [hcomm.eq, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R u),
        ExteriorAlgebra.ι_sq_zero, zero_mul, mul_zero]
    simp only [mul_assoc] at hz ⊢
    rw [hz, add_zero]
end
open scoped BigOperators
section
variable {I : Type*} [Fintype I]
abbrev CoordinateSpace (I : Type*) := I →₀ ℂ
abbrev CoordinateAlgebra (I : Type*) := ExteriorAlgebra ℂ (CoordinateSpace I)
def coordinate (i : I) : CoordinateSpace I := Finsupp.single i 1
def coordinateVector (a : I → ℂ) : CoordinateSpace I := ∑ i, a i • coordinate i
def rawTwoForm (B : I → I → ℂ) : CoordinateAlgebra I :=
  ∑ i, ∑ j, B i j • (ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinate j))
def twoForm (B : I → I → ℂ) : CoordinateAlgebra I := (2 : ℂ)⁻¹ • rawTwoForm B
lemma rawTwoForm_add (A B : I → I → ℂ) :
    rawTwoForm (fun i j => A i j + B i j) = rawTwoForm A + rawTwoForm B := by
  simp only [rawTwoForm, add_smul, Finset.sum_add_distrib]
lemma rawTwoForm_sub (A B : I → I → ℂ) :
    rawTwoForm (fun i j => A i j - B i j) = rawTwoForm A - rawTwoForm B := by
  simp only [rawTwoForm, sub_smul, Finset.sum_sub_distrib]
lemma rawTwoForm_rank_one (a b : I → ℂ) :
    rawTwoForm (fun i j => a i * b j) =
      ExteriorAlgebra.ι ℂ (coordinateVector a) * ExteriorAlgebra.ι ℂ (coordinateVector b) := by
  simp only [rawTwoForm, coordinateVector, map_sum, map_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
lemma twoForm_add (A B : I → I → ℂ) :
    twoForm (fun i j => A i j + B i j) = twoForm A + twoForm B := by
  simp only [twoForm, rawTwoForm_add, smul_add]
lemma twoForm_decomposable (a b : I → ℂ) :
    twoForm (fun i j => a i * b j - b i * a j) =
      ExteriorAlgebra.ι ℂ (coordinateVector a) * ExteriorAlgebra.ι ℂ (coordinateVector b) := by
  rw [twoForm, rawTwoForm_sub, rawTwoForm_rank_one, rawTwoForm_rank_one,
    ι_mul_ι_neg (coordinateVector b) (coordinateVector a), sub_neg_eq_add]
  module
lemma twoForm_mem (B : I → I → ℂ) : twoForm B ∈ ⋀[ℂ]^2 (CoordinateSpace I) := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  change _ ∈ (ExteriorAlgebra.ι ℂ).range^2
  rw [pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
lemma twoForm_lift_change (B : I → I → ℂ) (r : I → ℂ) :
    twoForm (fun i j => B i j + r j - r i) = twoForm B +
      ExteriorAlgebra.ι ℂ (coordinateVector (fun _ : I => 1)) *
        ExteriorAlgebra.ι ℂ (coordinateVector r) := by
  have he : (fun i j => B i j + r j - r i) =
      (fun i j => B i j + ((1 : ℂ)*r j-r i*1)) := by funext i j; ring
  rw [he, twoForm_add, twoForm_decomposable]
lemma detector_form_lift_independent (B : I → I → ℂ) (r : I → ℂ) (m : ℕ) :
    ExteriorAlgebra.ι ℂ (coordinateVector (fun _ : I => 1)) *
        ((m.factorial : ℂ)⁻¹ • (twoForm (fun i j => B i j + r j - r i))^m) =
      ExteriorAlgebra.ι ℂ (coordinateVector (fun _ : I => 1)) *
        ((m.factorial : ℂ)⁻¹ • (twoForm B)^m) := by
  rw [twoForm_lift_change, mul_smul_comm, mul_smul_comm,
    gauge_invariance _ _ (twoForm_mem B)]
def coordinateMap {J : Type*} (f : I → J) : CoordinateSpace I →ₗ[ℂ] CoordinateSpace J :=
  Finsupp.lmapDomain ℂ ℂ f
omit [Fintype I] in
@[simp] lemma coordinateMap_coordinate {J : Type*} (f : I → J) (i : I) :
    coordinateMap f (coordinate i) = coordinate (f i) := Finsupp.mapDomain_single
lemma coordinateMap_vector {J : Type*} [Fintype J] (f : I ≃ J) (a : I → ℂ) :
    coordinateMap f (coordinateVector a) = coordinateVector (a ∘ f.symm) := by
  simp only [coordinateVector, map_sum, map_smul, coordinateMap_coordinate]
  simpa only [Equiv.symm_apply_apply, Function.comp_def] using
    Equiv.sum_comp f (fun j => a (f.symm j) • coordinate j)
lemma twoForm_map {J : Type*} [Fintype J] (f : I ≃ J) (B : J → J → ℂ) :
    ExteriorAlgebra.map (coordinateMap f) (twoForm (fun i j => B (f i) (f j))) =
      twoForm B := by
  simp only [twoForm, rawTwoForm, map_smul, map_sum, map_mul,
    ExteriorAlgebra.map_apply_ι, coordinateMap_coordinate]
  apply congrArg (fun x : CoordinateAlgebra J => (2 : ℂ)⁻¹ • x)
  calc
    _ = ∑ i : I, ∑ j : J, B (f i) j •
        (ExteriorAlgebra.ι ℂ (coordinate (f i)) * ExteriorAlgebra.ι ℂ (coordinate j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp f (fun j : J => B (f i) j •
        (ExteriorAlgebra.ι ℂ (coordinate (f i)) * ExteriorAlgebra.ι ℂ (coordinate j)))
    _ = _ := Equiv.sum_comp f (fun i : J => ∑ j : J, B i j •
        (ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinate j)))
end
section
abbrev coordinateBasis (n : ℕ) : Module.Basis (Fin n) ℂ (CoordinateSpace (Fin n)) :=
  Finsupp.basisSingleOne
def topIndex (n : ℕ) : Set.powersetCard (Fin n) n :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
lemma topIndex_val (n : ℕ) : (topIndex n).val = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  change i ∈ Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨i, rfl⟩
lemma topIndex_unique (n : ℕ) (s : Set.powersetCard (Fin n) n) : s = topIndex n := by
  apply Subtype.ext
  rw [topIndex_val]
  apply Finset.eq_univ_of_card
  simp only [Fintype.card_fin]
  exact s.property
abbrev topBasis (n : ℕ) := (coordinateBasis n).exteriorPower n
def topVolume (n : ℕ) : ⋀[ℂ]^n (CoordinateSpace (Fin n)) :=
  exteriorPower.ιMulti ℂ n coordinate
lemma topBasis_topIndex (n : ℕ) : topBasis n (topIndex n) = topVolume n := by
  rw [exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, topIndex, Equiv.symm_apply_apply]
  rfl
def topCoefficient (n : ℕ) : (⋀[ℂ]^n (CoordinateSpace (Fin n))) →ₗ[ℂ] ℂ :=
  (topBasis n).coord (topIndex n)
lemma topCoefficient_topVolume (n : ℕ) : topCoefficient n (topVolume n) = 1 := by
  rw [← topBasis_topIndex]
  change (topBasis n).repr (topBasis n (topIndex n)) (topIndex n) = 1
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]
lemma top_scalar (n : ℕ) (x : ⋀[ℂ]^n (CoordinateSpace (Fin n))) :
    x = topCoefficient n x • topVolume n := by
  classical
  have hsum : (∑ s : Set.powersetCard (Fin n) n,
      (topBasis n).repr x s • topBasis n s) =
      (topBasis n).repr x (topIndex n) • topBasis n (topIndex n) := by
    apply Finset.sum_eq_single (topIndex n)
    · intro s _ hs; exact (hs (topIndex_unique n s)).elim
    · simp
  calc
    x = ∑ s, (topBasis n).repr x s • topBasis n s := ((topBasis n).sum_repr x).symm
    _ = _ := hsum
    _ = _ := by rw [topBasis_topIndex]; rfl
lemma homogeneous_mul {I : Type*} {n m : ℕ} {x y : CoordinateAlgebra I}
    (hx : x ∈ ⋀[ℂ]^n (CoordinateSpace I)) (hy : y ∈ ⋀[ℂ]^m (CoordinateSpace I)) :
    x*y ∈ ⋀[ℂ]^(n+m) (CoordinateSpace I) := by
  change _ ∈ (ExteriorAlgebra.ι ℂ).range^(n+m)
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy
lemma homogeneous_pow {I : Type*} {n : ℕ} {x : CoordinateAlgebra I}
    (hx : x ∈ ⋀[ℂ]^n (CoordinateSpace I)) (m : ℕ) :
    x^m ∈ ⋀[ℂ]^(n*m) (CoordinateSpace I) := by
  induction m with
  | zero => simp [ExteriorAlgebra.exteriorPower]
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact homogeneous_mul ih hx
def pfaffian (m : ℕ) (B : Fin (2*m) → Fin (2*m) → ℂ) : ℂ :=
  topCoefficient (2*m) ⟨(m.factorial : ℂ)⁻¹ • (twoForm B)^m,
    Submodule.smul_mem _ _ (homogeneous_pow (twoForm_mem B) m)⟩
lemma topVolume_map_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    exteriorPower.map n (coordinateMap σ) (topVolume n) =
      σ.sign • topVolume n := by
  simp only [topVolume, exteriorPower.map_apply_ιMulti]
  have he : (coordinateMap σ) ∘ coordinate = coordinate ∘ σ := by
    funext i
    exact coordinateMap_coordinate _ _
  rw [he]
  exact (exteriorPower.ιMulti ℂ n).map_perm coordinate σ
lemma topCoefficient_map_perm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ⋀[ℂ]^n (CoordinateSpace (Fin n))) :
    topCoefficient n (exteriorPower.map n (coordinateMap σ) x) =
      σ.sign • topCoefficient n x := by
  conv_lhs => rw [top_scalar n x]
  rw [map_smul, topVolume_map_perm]
  simp only [Units.smul_def, map_zsmul, map_smul, topCoefficient_topVolume, smul_eq_mul]
  ring
end
lemma exteriorMap_coe {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (n : ℕ) (f : M →ₗ[ℂ] N) (x : ⋀[ℂ]^n M) :
    (exteriorPower.map n f x : ExteriorAlgebra ℂ N) =
      ExteriorAlgebra.map f (x : ExteriorAlgebra ℂ M) := by
  have he : (⋀[ℂ]^n N).subtype.comp (exteriorPower.map n f) =
      (ExteriorAlgebra.map f).toLinearMap.comp (⋀[ℂ]^n M).subtype := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, AlgHom.toLinearMap_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun he x
def multiplyVector {I : Type*} (n : ℕ) (v : CoordinateSpace I) :
    (⋀[ℂ]^n (CoordinateSpace I)) →ₗ[ℂ] ⋀[ℂ]^(n+1) (CoordinateSpace I) where
  toFun x := ⟨ExteriorAlgebra.ι ℂ v * x, by
    change _ ∈ (ExteriorAlgebra.ι ℂ).range ^ (n+1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v, rfl⟩) x.property⟩
  map_add' x y := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' a x := by apply Subtype.ext; exact mul_smul_comm _ _ _
@[simp] lemma multiplyVector_coe {I : Type*} (n : ℕ) (v : CoordinateSpace I)
    (x : ⋀[ℂ]^n (CoordinateSpace I)) :
    (multiplyVector n v x : CoordinateAlgebra I) = ExteriorAlgebra.ι ℂ v * x := rfl
def insertCoordinate {n : ℕ} (i : Fin (n+1)) :
    (⋀[ℂ]^n (CoordinateSpace (Fin n))) →ₗ[ℂ] ⋀[ℂ]^(n+1) (CoordinateSpace (Fin (n+1))) :=
  (multiplyVector n (coordinate i)).comp (exteriorPower.map n (coordinateMap i.succAbove))
lemma insertCoordinate_topVolume {n : ℕ} (i : Fin (n+1)) :
    insertCoordinate i (topVolume n) = (-1 : ℂ)^i.val • topVolume (n+1) := by
  apply Subtype.ext
  simp only [insertCoordinate, LinearMap.comp_apply, multiplyVector_coe,
    exteriorMap_coe, topVolume, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti, Submodule.coe_smul]
  have he : (coordinateMap i.succAbove) ∘ coordinate = fun j => coordinate (i.succAbove j) := by
    funext j
    exact coordinateMap_coordinate _ _
  rw [he]
  have hi : i.insertNth (coordinate i) (fun j => coordinate (i.succAbove j)) = coordinate := by
    exact Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  have hh := (ExteriorAlgebra.ιMulti ℂ (n+1)).neg_one_pow_smul_map_insertNth i
    (coordinate i) (fun j => coordinate (i.succAbove j))
  rw [hi, ← Int.cast_smul_eq_zsmul ℂ] at hh
  simpa only [ExteriorAlgebra.ιMulti_succ_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.vecTail, Function.comp_def, Int.cast_pow, Int.cast_neg, Int.cast_one] using hh.symm
lemma topCoefficient_insertCoordinate {n : ℕ} (i : Fin (n+1))
    (x : ⋀[ℂ]^n (CoordinateSpace (Fin n))) :
    topCoefficient (n+1) (insertCoordinate i x) = (-1 : ℂ)^i.val * topCoefficient n x := by
  conv_lhs => rw [top_scalar n x]
  rw [map_smul, insertCoordinate_topVolume, map_smul, map_smul, topCoefficient_topVolume]
  simp only [smul_eq_mul, one_mul, mul_comm]
def pfaffianForm {I : Type*} [Fintype I] (m : ℕ) (B : I → I → ℂ) :
    ⋀[ℂ]^(2*m) (CoordinateSpace I) :=
  ⟨(m.factorial : ℂ)⁻¹ • (twoForm B)^m,
    Submodule.smul_mem _ _ (homogeneous_pow (twoForm_mem B) m)⟩
def detectorForm {I : Type*} [Fintype I] (m : ℕ) (B : I → I → ℂ) :
    ⋀[ℂ]^(2*m+1) (CoordinateSpace I) :=
  multiplyVector (2*m) (coordinateVector (fun _ => 1)) (pfaffianForm m B)
def detector (m : ℕ) (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) : ℂ :=
  topCoefficient (2*m+1) (detectorForm m B)
lemma detector_lift_independent (m : ℕ)
    (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) (r : Fin (2*m+1) → ℂ) :
    detector m (fun i j => B i j + r j - r i) = detector m B := by
  apply congrArg (topCoefficient (2*m+1))
  apply Subtype.ext
  exact detector_form_lift_independent B r m
lemma pfaffianForm_map {I J : Type*} [Fintype I] [Fintype J] (f : I ≃ J)
    (m : ℕ) (B : J → J → ℂ) :
    exteriorPower.map (2*m) (coordinateMap f) (pfaffianForm m (fun i j => B (f i) (f j))) =
      pfaffianForm m B := by
  apply Subtype.ext
  simp only [exteriorMap_coe, pfaffianForm, map_smul, map_pow, twoForm_map]
lemma detectorForm_map {I J : Type*} [Fintype I] [Fintype J] (f : I ≃ J)
    (m : ℕ) (B : J → J → ℂ) :
    exteriorPower.map (2*m+1) (coordinateMap f) (detectorForm m (fun i j => B (f i) (f j))) =
      detectorForm m B := by
  apply Subtype.ext
  simp only [exteriorMap_coe, detectorForm, multiplyVector_coe, map_mul,
    ExteriorAlgebra.map_apply_ι, coordinateMap_vector, pfaffianForm, map_smul, map_pow, twoForm_map]
  rfl
lemma pfaffian_perm (m : ℕ) (B : Fin (2*m) → Fin (2*m) → ℂ) (σ : Equiv.Perm (Fin (2*m))) :
    pfaffian m (fun i j => B (σ i) (σ j)) = σ.sign • pfaffian m B := by
  have he := congrArg (topCoefficient (2*m)) (pfaffianForm_map σ m B)
  rw [topCoefficient_map_perm] at he
  change σ.sign • pfaffian m (fun i j => B (σ i) (σ j)) = pfaffian m B at he
  rw [← he, smul_smul, Int.units_mul_self, one_smul]
lemma detector_perm (m : ℕ) (B : Fin (2*m+1) → Fin (2*m+1) → ℂ)
    (σ : Equiv.Perm (Fin (2*m+1))) :
    detector m (fun i j => B (σ i) (σ j)) = σ.sign • detector m B := by
  have he := congrArg (topCoefficient (2*m+1)) (detectorForm_map σ m B)
  rw [topCoefficient_map_perm] at he
  change σ.sign • detector m (fun i j => B (σ i) (σ j)) = detector m B at he
  rw [← he, smul_smul, Int.units_mul_self, one_smul]
end BassTrace.Detector
end
end OAI
end Mod_ExteriorDetector

section Mod_PfaffianDetector
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Detector
open scoped BigOperators
lemma rawTwoForm_map {I J : Type*} [Fintype I] (f : I → J) (B : I → I → ℂ) :
    ExteriorAlgebra.map (coordinateMap f) (rawTwoForm B) =
      ∑ i, ∑ j, B i j • (ExteriorAlgebra.ι ℂ (coordinate (f i)) *
        ExteriorAlgebra.ι ℂ (coordinate (f j))) := by
  simp only [rawTwoForm, map_sum, map_smul, map_mul,
    ExteriorAlgebra.map_apply_ι, coordinateMap_coordinate]
lemma twoForm_row {n : ℕ} (B : Fin (n+1) → Fin (n+1) → ℂ)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (n+1)) :
    twoForm B =
      ExteriorAlgebra.map (coordinateMap i.succAbove)
        (twoForm (fun k l => B (i.succAbove k) (i.succAbove l))) +
      ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinateVector (B i)) := by
  let a (k l : Fin (n+1)) : CoordinateAlgebra (Fin (n+1)) :=
    B k l • (ExteriorAlgebra.ι ℂ (coordinate k) * ExteriorAlgebra.ι ℂ (coordinate l))
  have ha (k l) : a k l = a l k := by
    dsimp only [a]
    rw [hB k l, ι_mul_ι_neg (coordinate k) (coordinate l), neg_smul, smul_neg, neg_neg]
  have hai : a i i = 0 := by simp only [a, ExteriorAlgebra.ι_sq_zero, smul_zero]
  have hsum : (∑ k, ∑ l, a k l) =
      (∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l)) +
        (∑ l, a i l) + (∑ l, a i l) := by
    rw [Fin.sum_univ_succAbove (fun k => ∑ l, a k l) i]
    have he : (∑ k : Fin n, ∑ l, a (i.succAbove k) l) =
        (∑ k : Fin n, a (i.succAbove k) i) +
          ∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l) := by
      simp_rw [Fin.sum_univ_succAbove (fun l => a (i.succAbove _) l) i]
      rw [Finset.sum_add_distrib]
    rw [he]
    have hr : (∑ k : Fin n, a (i.succAbove k) i) = ∑ l, a i l := by
      conv_rhs => rw [Fin.sum_univ_succAbove (a i) i, hai, zero_add]
      exact Finset.sum_congr rfl fun k _ => ha _ _
    rw [hr]
    abel
  have hrow : (∑ l, a i l) =
      ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinateVector (B i)) := by
    simp only [coordinateVector, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, a]
  simp only [twoForm, map_smul, rawTwoForm_map]
  change (2 : ℂ)⁻¹ • (∑ k, ∑ l, a k l) = _
  rw [hsum, hrow]
  change (2 : ℂ)⁻¹ • (_ + _ + _) = (2 : ℂ)⁻¹ •
    (∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l)) + _
  module
lemma multiplyVector_pfaffian_minor (m : ℕ)
    (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) (hB : ∀ i j, B i j = -B j i)
    (i : Fin (2*m+1)) :
    multiplyVector (2*m) (coordinate i) (pfaffianForm m B) =
      insertCoordinate i (pfaffianForm m (fun k l => B (i.succAbove k) (i.succAbove l))) := by
  apply Subtype.ext
  simp only [multiplyVector_coe, insertCoordinate, LinearMap.comp_apply, exteriorMap_coe,
    pfaffianForm, map_smul, map_pow]
  rw [twoForm_row B hB i, mul_smul_comm, mul_smul_comm]
  congr 1
  apply gauge_invariance
  have h := (exteriorPower.map 2 (coordinateMap i.succAbove)
    (⟨twoForm (fun k l => B (i.succAbove k) (i.succAbove l)), twoForm_mem _⟩ :
      ⋀[ℂ]^2 (CoordinateSpace (Fin (2*m))))).property
  simpa only [exteriorMap_coe] using h
lemma detector_pfaffian_sum (m : ℕ)
    (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) (hB : ∀ i j, B i j = -B j i) :
    detector m B = ∑ i : Fin (2*m+1), (-1 : ℂ)^i.val *
      pfaffian m (fun k l => B (i.succAbove k) (i.succAbove l)) := by
  have he : detectorForm m B = ∑ i : Fin (2*m+1),
      multiplyVector (2*m) (coordinate i) (pfaffianForm m B) := by
    apply Subtype.ext
    simp only [detectorForm, multiplyVector_coe, Submodule.coe_sum, coordinateVector,
      one_smul, map_sum, Finset.sum_mul]
  unfold detector
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [multiplyVector_pfaffian_minor m B hB i, topCoefficient_insertCoordinate]
  rfl
lemma twoForm_eq_upper {I : Type*} [Fintype I] [LinearOrder I]
    (B : I → I → ℂ) (hB : ∀ i j, B i j = -B j i) :
    twoForm B = ∑ i, ∑ j, if i < j then
      B i j • (ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinate j))
      else 0 := by
  classical
  let a (i j : I) : CoordinateAlgebra I :=
    B i j • (ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinate j))
  have ha (i j) : a i j = a j i := by
    dsimp only [a]
    rw [hB i j, ι_mul_ι_neg (coordinate i) (coordinate j), neg_smul, smul_neg, neg_neg]
  have hd (i) : a i i = 0 := by simp only [a, ExteriorAlgebra.ι_sq_zero, smul_zero]
  have he (i j) : a i j = (if i < j then a i j else 0) +
      (if j < i then a i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, not_lt_of_gt h, ite_true, ite_false, add_zero]
    · simp only [lt_self_iff_false, ite_false, zero_add, hd]
    · simp only [h, not_lt_of_gt h, ite_true, ite_false, zero_add]
  have hs : (∑ i, ∑ j, a i j) =
      (∑ i, ∑ j, if i < j then a i j else 0) +
      (∑ i, ∑ j, if i < j then a i j else 0) := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then a i j else 0) +
          (if j < i then a i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact he i j
      _ = _ := ?_
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ha j i]
  change (2 : ℂ)⁻¹ • (∑ i, ∑ j, a i j) = _
  rw [hs]
  change (2 : ℂ)⁻¹ • (_ + _) = ∑ i, ∑ j, if i < j then a i j else 0
  module
end Detector
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
instance {n : ℕ} : CoeFun (AltFunction Y n A) (fun _ => (Fin n → Y) → A) :=
  ⟨AltFunction.toFun⟩
variable [LinearOrder Y]
end Oriented
namespace Detector
open scoped BigOperators
lemma scalar_alt_zero {Y : Type*} {n : ℕ} (f : (Fin n → Y) → ℂ)
    (hf : ∀ v (σ : Equiv.Perm (Fin n)), f (v ∘ σ) = σ.sign • f v)
    (v : Fin n → Y) (hv : ¬ Function.Injective v) : f v = 0 := by
  classical
  obtain ⟨i, j, hvij, hij⟩ := Function.not_injective_iff.mp hv
  have he : v ∘ Equiv.swap i j = v := by
    funext k
    by_cases hki : k = i
    · subst k; simp [hvij]
    by_cases hkj : k = j
    · subst k; simp [hvij]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hh := hf v (Equiv.swap i j)
  rw [he, Equiv.Perm.sign_swap hij] at hh
  change f v = (-1 : ℤ) • f v at hh
  have hn : f v = - f v := by simpa only [neg_one_zsmul] using hh
  linear_combination (1 / 2 : ℂ) * hn
def pfaffianAlt {Y : Type*} (m : ℕ) (β : Y → Y → ℂ) :
    Oriented.AltFunction Y (2*m) ℂ where
  toFun v := pfaffian m (fun i j => β (v i) (v j))
  perm v σ := pfaffian_perm m (fun i j => β (v i) (v j)) σ
  zero v hv := scalar_alt_zero (fun w => pfaffian m (fun i j => β (w i) (w j)))
    (fun w σ => pfaffian_perm m (fun i j => β (w i) (w j)) σ) v hv
def detectorAlt {Y : Type*} (m : ℕ) (β : Y → Y → ℂ) :
    Oriented.AltFunction Y (2*m+1) ℂ where
  toFun v := detector m (fun i j => β (v i) (v j))
  perm v σ := detector_perm m (fun i j => β (v i) (v j)) σ
  zero v hv := scalar_alt_zero (fun w => detector m (fun i j => β (w i) (w j)))
    (fun w σ => detector_perm m (fun i j => β (w i) (w j)) σ) v hv
open scoped BigOperators
open Oriented ChainHomotopy
variable {Y : Type*} [LinearOrder Y]
def cocycle (m : ℕ) (β : Y → Y → ℂ) : Degree Y (2*m+1) →ₗ[ℂ] ℂ :=
  (detectorAlt m β).lift
lemma cocycle_wedge (m : ℕ) (β : Y → Y → ℂ) (v : Fin (2*m+1) → Y) :
    cocycle m β (wedge (2*m+1) v) = detector m (fun i j => β (v i) (v j)) :=
  (detectorAlt m β).lift_wedge v
lemma cocycle_eq_coboundary (m : ℕ) (β : Y → Y → ℂ)
    (hβ : ∀ y z, β y z = -β z y) :
    cocycle m β = (pfaffianAlt m β).lift.comp (d (2*m)) := by
  apply linearMap_ext_wedge
  intro v
  rw [cocycle_wedge, detector_pfaffian_sum m _ (fun i j => hβ (v i) (v j))]
  simp only [LinearMap.comp_apply, d_wedge, map_sum, map_smul,
    AltFunction.lift_wedge, smul_eq_mul]
  rfl
lemma cocycle_closed (m : ℕ) (β : Y → Y → ℂ)
    (hβ : ∀ y z, β y z = -β z y) (x : Degree Y (2*m+2)) :
    cocycle m β (d (2*m+1) x) = 0 := by
  rw [cocycle_eq_coboundary m β hβ, LinearMap.comp_apply, d_square, map_zero]
lemma cocycle_lift_independent (m : ℕ) (β : Y → Y → ℂ) (r : Y → ℂ) :
    cocycle m (fun y z => β y z + r z - r y) = cocycle m β := by
  apply linearMap_ext_wedge
  intro v
  rw [cocycle_wedge, cocycle_wedge]
  exact detector_lift_independent m (fun i j => β (v i) (v j)) (fun i => r (v i))
end Detector
end BassTrace
end
end OAI
end Mod_PfaffianDetector

section Mod_RelativeExponents
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace RelativeExponents
lemma exists_affine_function {L P : Type*} [Group L] [MulAction L P]
    (χ : L → ℝ) (hχ : ∀ a b, χ (a*b) = χ a + χ b)
    (hstab : ∀ (a : L) (p : P), a • p = p → χ a = 0) :
    ∃ B : P → ℝ, ∀ (a : L) (p : P), B (a • p) = B p + χ a := by
  classical
  let q (p : P) : MulAction.orbitRel.Quotient L P := Quotient.mk _ p
  have ht (p : P) : ∃ a : L, a • (q p).out = p := by
    exact Quotient.exact (Quotient.out_eq (q p)).symm
  let t (p : P) : L := (ht p).choose
  have htp (p : P) : t p • (q p).out = p := (ht p).choose_spec
  have hq (a : L) (p : P) : q (a • p) = q p := Quotient.sound ⟨a, rfl⟩
  have h1 : χ 1 = 0 := by have hh := hχ 1 1; simpa using hh
  have hinv (a : L) : χ a⁻¹ = -χ a := by
    have hh := hχ a⁻¹ a
    rw [inv_mul_cancel, h1] at hh
    linarith
  refine ⟨fun p => χ (t p), ?_⟩
  intro a p
  have he : ((t (a • p))⁻¹ * (a * t p)) • (q p).out = (q p).out := by
    rw [mul_smul, mul_smul, htp]
    have hr := htp (a • p)
    rw [hq] at hr
    calc
      _ = (t (a • p))⁻¹ • (t (a • p) • (q p).out) := congrArg _ hr.symm
      _ = _ := inv_smul_smul _ _
  have hz := hstab _ _ he
  rw [hχ, hχ, hinv] at hz
  linarith
variable {G : Type*} [Group G]
abbrev Positions (g : G) :=
  (Multiplicative ℤ × Multiplicative ℤ) × Subgroup.centralizer ({g} : Set G)
lemma centralizer_commutes (g : G) (c : Subgroup.centralizer ({g} : Set G)) :
    Commute g (c : G) :=
  (Subgroup.mem_centralizer_singleton_iff.mp c.property).symm
def positionHom (g : G) : Positions g →* G × G where
  toFun a := (g ^ Multiplicative.toAdd a.1.1 * a.2,
    g ^ Multiplicative.toAdd a.1.2 * a.2)
  map_one' := by simp
  map_mul' a b := by
    apply Prod.ext
    · change g ^ (Multiplicative.toAdd a.1.1 + Multiplicative.toAdd b.1.1) *
          ((a.2 : G) * b.2) = (g ^ Multiplicative.toAdd a.1.1 * a.2) *
          (g ^ Multiplicative.toAdd b.1.1 * b.2)
      rw [zpow_add]
      have hc := (centralizer_commutes g a.2).symm.zpow_right
        (Multiplicative.toAdd b.1.1)
      simp only [mul_assoc]
      rw [← mul_assoc (a.2 : G), hc.eq, mul_assoc]
    · change g ^ (Multiplicative.toAdd a.1.2 + Multiplicative.toAdd b.1.2) *
          ((a.2 : G) * b.2) = (g ^ Multiplicative.toAdd a.1.2 * a.2) *
          (g ^ Multiplicative.toAdd b.1.2 * b.2)
      rw [zpow_add]
      have hc := (centralizer_commutes g a.2).symm.zpow_right
        (Multiplicative.toAdd b.1.2)
      simp only [mul_assoc]
      rw [← mul_assoc (a.2 : G), hc.eq, mul_assoc]
def character (g : G) (a : Positions g) : ℝ :=
  ((Multiplicative.toAdd a.1.2 : ℤ) : ℝ) - ((Multiplicative.toAdd a.1.1 : ℤ) : ℝ)
lemma character_mul (g : G) (a b : Positions g) :
    character g (a*b) = character g a + character g b := by
  change (((Multiplicative.toAdd a.1.2 + Multiplicative.toAdd b.1.2 : ℤ) : ℝ) -
    ((Multiplicative.toAdd a.1.1 + Multiplicative.toAdd b.1.1 : ℤ) : ℝ)) = _
  simp only [character, Int.cast_add]
  ring
theorem exists_beta (g : G) (hg : ¬ IsOfFinOrder g) :
    ∃ β : G → G → ℝ,
      (∀ h k, β k h = -β h k) ∧
      (∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
        β (c*h) (c*k) = β h k) ∧
      (∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r) := by
  let : MulAction (Positions g) (G × G) := MulAction.compHom (G × G) (positionHom g)
  have hstab (a : Positions g) (p : G × G) (h : a • p = p) : character g a = 0 := by
    have hleft := congrArg Prod.fst h
    have hright := congrArg Prod.snd h
    change (g ^ Multiplicative.toAdd a.1.1 * a.2) * p.1 = p.1 at hleft
    change (g ^ Multiplicative.toAdd a.1.2 * a.2) * p.2 = p.2 at hright
    have hl : g ^ Multiplicative.toAdd a.1.1 * a.2 = 1 := by simpa only [mul_eq_right] using hleft
    have hr : g ^ Multiplicative.toAdd a.1.2 * a.2 = 1 := by simpa only [mul_eq_right] using hright
    have he : Multiplicative.toAdd a.1.1 = Multiplicative.toAdd a.1.2 :=
      injective_zpow_iff_not_isOfFinOrder.mpr hg (mul_right_cancel (hl.trans hr.symm))
    simp [character, he]
  obtain ⟨B, hB⟩ := exists_affine_function (character g) (character_mul g) hstab
  have hBc (c : Subgroup.centralizer ({g} : Set G)) (h k : G) :
      B (c*h,c*k) = B (h,k) := by
    have he := hB ((1,1),c) (h,k)
    simpa [positionHom, MulAction.compHom_smul_def, character] using he
  have hBp (r s : ℤ) (h k : G) : B (g^r*h,g^s*k) = B (h,k) + s - r := by
    have he := hB ((Multiplicative.ofAdd r,Multiplicative.ofAdd s),1) (h,k)
    simpa [positionHom, MulAction.compHom_smul_def, character, sub_eq_add_neg, add_assoc] using he
  refine ⟨fun h k => (B (h,k) - B (k,h))/2, ?_, ?_, ?_⟩
  · intro h k; ring
  · intro c h k; dsimp only; rw [hBc, hBc]
  · intro r s h k; dsimp only; rw [hBp, hBp]; ring
end RelativeExponents
namespace Detector
section
open scoped BigOperators
open Oriented ChainHomotopy
variable {G : Type*} [Group G]
def Vertex (g : G) := Quotient (QuotientGroup.rightRel (Subgroup.zpowers g))
def project (g : G) (h : G) : Vertex g := Quotient.mk _ h
def sectionLift (g : G) (y : Vertex g) : G := y.out
lemma project_sectionLift (g : G) (y : Vertex g) :
    project g (sectionLift g y) = y := Quotient.out_eq y
lemma project_eq_iff (g h k : G) :
    project g h = project g k ↔ ∃ r : ℤ, g^r*h = k := by
  constructor
  · intro he
    have hr := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hr
    exact ⟨r, (eq_mul_inv_iff_mul_eq.mp hr)⟩
  · rintro ⟨r, rfl⟩
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp only [mul_inv_cancel_right]
    exact (Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) r
lemma exists_section_power (g h : G) :
    ∃ r : ℤ, g^r*h = sectionLift g (project g h) := by
  apply (project_eq_iff g _ _).mp
  exact (project_sectionLift g _).symm
def centralizerAct (g : G) (c : Subgroup.centralizer ({g} : Set G)) :
    Vertex g → Vertex g := Quotient.lift (fun h => project g (c*h)) (by
  intro h k hhk
  obtain ⟨r, hr⟩ := (project_eq_iff g h k).mp (Quotient.sound hhk)
  apply (project_eq_iff g _ _).mpr
  refine ⟨r, ?_⟩
  have hc := (RelativeExponents.centralizer_commutes g c).zpow_left r
  rw [← mul_assoc, hc.eq, mul_assoc, hr])
@[simp] lemma centralizerAct_project (g : G)
    (c : Subgroup.centralizer ({g} : Set G)) (h : G) :
    centralizerAct g c (project g h) = project g (c*h) := rfl
lemma centralizerAct_one (g : G) (y : Vertex g) :
    centralizerAct g 1 y = y := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g ((1:G)*h) = project g h
    rw [one_mul]
lemma centralizerAct_mul (g : G) (c d : Subgroup.centralizer ({g} : Set G))
    (y : Vertex g) : centralizerAct g (c*d) y =
      centralizerAct g c (centralizerAct g d y) := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g (((c:G)*d)*h) = project g (c*(d*h))
    rw [mul_assoc]
lemma centralizerAct_power (g : G) (r : ℤ) (y : Vertex g) :
    project g (g^r*sectionLift g y) = y := by
  exact (((project_eq_iff g _ _).mpr ⟨r, rfl⟩).symm).trans
    (project_sectionLift g y)
lemma exists_complex_beta (g : G) (hg : ¬ IsOfFinOrder g) :
    ∃ β : G → G → ℂ,
      (∀ h k, β h k = -β k h) ∧
      (∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
        β (c*h) (c*k) = β h k) ∧
      (∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r) := by
  obtain ⟨β, hβ, hc, hl⟩ := RelativeExponents.exists_beta g hg
  refine ⟨fun h k => (β h k : ℂ), ?_, ?_, ?_⟩
  · intro h k
    simpa only [Complex.ofReal_neg] using congrArg Complex.ofReal (hβ k h)
  · intro c h k
    exact congrArg Complex.ofReal (hc c h k)
  · intro r s h k
    simp only [hl, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_intCast]
lemma detector_section (g : G) (β : G → G → ℂ)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (m : ℕ) (h : Fin (2*m+1) → G) :
    detector m (fun i j => β (sectionLift g (project g (h i)))
      (sectionLift g (project g (h j)))) =
      detector m (fun i j => β (h i) (h j)) := by
  choose r hr using fun i => exists_section_power g (h i)
  have hb : (fun i j => β (sectionLift g (project g (h i)))
      (sectionLift g (project g (h j)))) =
      (fun i j => β (h i) (h j) + (r j : ℂ) - (r i : ℂ)) := by
    funext i j
    rw [← hr i, ← hr j, hl]
  rw [hb]
  exact detector_lift_independent m (fun i j => β (h i) (h j)) (fun i => (r i : ℂ))
lemma detector_section_invariant (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
      β (c*h) (c*k) = β h k)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (m : ℕ) (c : Subgroup.centralizer ({g} : Set G)) (v : Fin (2*m+1) → Vertex g) :
    detector m (fun i j => β (sectionLift g (centralizerAct g c (v i)))
      (sectionLift g (centralizerAct g c (v j)))) =
      detector m (fun i j => β (sectionLift g (v i)) (sectionLift g (v j))) := by
  have hp (i) : centralizerAct g c (v i) =
      project g (c*sectionLift g (v i)) := by
    rw [← centralizerAct_project, project_sectionLift]
  simp only [hp]
  rw [detector_section g β hl m (fun i => c*sectionLift g (v i))]
  simp only [hc]
end
section
open Oriented ChainHomotopy
variable {G : Type*} [Group G]
def cosetCocycle (g : G) (m : ℕ) (β : G → G → ℂ) :
    Degree (Vertex g) (2*m+1) →ₗ[ℂ] ℂ := by
  classical
  letI : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  exact cocycle m (fun y z => β (sectionLift g y) (sectionLift g z))
lemma cosetCocycle_wedge (g : G) (m : ℕ) (β : G → G → ℂ)
    (v : Fin (2*m+1) → Vertex g) :
    cosetCocycle g m β (wedge (2*m+1) v) =
      detector m (fun i j => β (sectionLift g (v i)) (sectionLift g (v j))) := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  unfold cosetCocycle
  exact cocycle_wedge _ _ _
lemma cosetCocycle_lifts (g : G) (m : ℕ) (β : G → G → ℂ)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (h : Fin (2*m+1) → G) :
    cosetCocycle g m β (wedge (2*m+1) (project g ∘ h)) =
      detector m (fun i j => β (h i) (h j)) := by
  rw [cosetCocycle_wedge]
  exact detector_section g β hl m h
lemma cosetCocycle_closed (g : G) (m : ℕ) (β : G → G → ℂ)
    (hβ : ∀ y z, β y z = -β z y)
    (x : Degree (Vertex g) (2*m+2)) :
    cosetCocycle g m β (d (2*m+1) x) = 0 := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  unfold cosetCocycle
  exact cocycle_closed m _ (fun y z => hβ _ _) x
lemma cosetCocycle_invariant (g : G) (m : ℕ) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
      β (c*h) (c*k) = β h k)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (c : Subgroup.centralizer ({g} : Set G))
    (x : Degree (Vertex g) (2*m+1)) :
    cosetCocycle g m β (relabel (2*m+1) (centralizerAct g c) x) =
      cosetCocycle g m β x := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  have he : (cosetCocycle g m β).comp (relabel (2*m+1) (centralizerAct g c)) =
      cosetCocycle g m β := by
    apply linearMap_ext_wedge
    intro v
    simp only [LinearMap.comp_apply, relabel_wedge, cosetCocycle_wedge,
      Function.comp_apply]
    exact detector_section_invariant g β hc hl m c v
  exact LinearMap.congr_fun he x
theorem exists_coset_detector (g : G) (hg : ¬ IsOfFinOrder g) (m : ℕ) :
    ∃ β : G → G → ℂ, ∃ ψ : Degree (Vertex g) (2*m+1) →ₗ[ℂ] ℂ,
      (∀ h k, β h k = -β k h) ∧
      (∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k+s-r) ∧
      (∀ x, ψ (d (2*m+1) x) = 0) ∧
      (∀ c x, ψ (relabel (2*m+1) (centralizerAct g c) x) = ψ x) ∧
      (∀ h : Fin (2*m+1) → G, ψ (wedge (2*m+1) (project g ∘ h)) =
        detector m (fun i j => β (h i) (h j))) := by
  obtain ⟨β,hβ,hc,hl⟩ := exists_complex_beta g hg
  exact ⟨β,cosetCocycle g m β,hβ,hl,cosetCocycle_closed g m β hβ,
    cosetCocycle_invariant g m β hc hl,cosetCocycle_lifts g m β hl⟩
end
open scoped BigOperators
lemma square_decomposable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u v : M) :
    (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) *
      (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R v), ι_mul_ι_neg v u,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul, zero_mul, neg_zero]
lemma nilpotent_binomial {A : Type*} [Ring A] (b c : A) (hc : Commute c b)
    (hz : c*c = 0) (m : ℕ) :
    (b+c)^(m+1) = b^(m+1) + (m+1) • (c*b^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlast : c*b^m*c = 0 := by
      rw [(hc.pow_right m).eq, mul_assoc, hz, mul_zero]
    calc
      (b+c)^(m+1+1) = (b^(m+1)+(m+1) • (c*b^m)) * (b+c) := by
        rw [pow_succ, ih]
      _ = b^(m+1+1) + c*b^(m+1) + (m+1) • (c*b^(m+1)) := by
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, hlast,
          nsmul_zero, add_zero, ← pow_succ, (hc.pow_right (m+1)).eq.symm]
        simp only [mul_assoc, ← pow_succ]
      _ = b^(m+1+1) + (m+1+1) • (c*b^(m+1)) := by
        simp only [add_nsmul, one_nsmul]
        abel
lemma factorial_cancel (m : ℕ) :
    ((m+1).factorial : ℂ)⁻¹ * (m+1 : ℂ) = (m.factorial : ℂ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
  field_simp
lemma normalized_decomposable_update {I : Type*} (b : CoordinateAlgebra I)
    (hb : b ∈ ⋀[ℂ]^2 (CoordinateSpace I)) (u v : CoordinateSpace I) (m : ℕ) :
    ((m+1).factorial : ℂ)⁻¹ • (b+ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v)^(m+1) =
      ((m+1).factorial : ℂ)⁻¹ • b^(m+1) +
        (m.factorial : ℂ)⁻¹ • (ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v*b^m) := by
  have hc : Commute (ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v) b :=
    (ι_commute_degree_two u hb).mul_left (ι_commute_degree_two v hb)
  rw [nilpotent_binomial _ _ hc (square_decomposable u v), smul_add,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [factorial_cancel]
lemma coordinateVector_minor {n : ℕ} (i : Fin (n+1)) :
    coordinateVector (fun _ : Fin (n+1) => (1 : ℂ)) = coordinate i +
      coordinateMap i.succAbove (coordinateVector (fun _ : Fin n => (1 : ℂ))) := by
  simp only [coordinateVector, one_smul, map_sum, coordinateMap_coordinate]
  exact Fin.sum_univ_succAbove coordinate i
lemma coordinateVector_indicator {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    coordinateVector (fun j => if j = i then (1 : ℂ) else 0) = coordinate i := by
  simp [coordinateVector, ite_smul]
lemma pfaffianForm_lift_basis (m : ℕ)
    (B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ)
    (hB : ∀ k l, B k l = -B l k) (i : Fin (2*m+1+1)) :
    pfaffianForm (m+1) (fun k l => B k l + (if l = i then 1 else 0) -
      (if k = i then 1 else 0)) =
      pfaffianForm (m+1) B - insertCoordinate i
        (detectorForm m (fun k l => B (i.succAbove k) (i.succAbove l))) := by
  classical
  apply Subtype.ext
  let b := twoForm (fun k l => B (i.succAbove k) (i.succAbove l))
  let u := coordinateVector (fun _ : Fin (2*m+1+1) => (1 : ℂ))
  let u' := coordinateVector (fun _ : Fin (2*m+1) => (1 : ℂ))
  have hm : ExteriorAlgebra.map (coordinateMap i.succAbove) b ∈
      ⋀[ℂ]^2 (CoordinateSpace (Fin (2*m+1+1))) := by
    have h := (exteriorPower.map 2 (coordinateMap i.succAbove)
      (⟨b, twoForm_mem _⟩ : ⋀[ℂ]^2 (CoordinateSpace (Fin (2*m+1))))).property
    simpa only [exteriorMap_coe] using h
  have hc : ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ (coordinate i) =
      -(ExteriorAlgebra.ι ℂ (coordinate i) *
        ExteriorAlgebra.ι ℂ (coordinateMap i.succAbove u')) := by
    rw [ι_mul_ι_neg, show u = coordinate i + coordinateMap i.succAbove u' from
      coordinateVector_minor i, map_add, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add]
  have hcorr : ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ (coordinate i) * (twoForm B)^m =
      -(ExteriorAlgebra.ι ℂ (coordinate i) *
        (ExteriorAlgebra.ι ℂ (coordinateMap i.succAbove u') *
          (ExteriorAlgebra.map (coordinateMap i.succAbove) b)^m)) := by
    rw [mul_assoc, twoForm_row B hB i, gauge_invariance _ _ hm,
      ← mul_assoc, hc, neg_mul, mul_assoc]
  simp only [pfaffianForm, Submodule.coe_sub, insertCoordinate, LinearMap.comp_apply,
    multiplyVector_coe, exteriorMap_coe, detectorForm, map_mul, map_smul, map_pow,
    ExteriorAlgebra.map_apply_ι]
  rw [twoForm_lift_change B (fun k => if k = i then 1 else 0), coordinateVector_indicator,
    normalized_decomposable_update _ (twoForm_mem B)]
  change _ + (m.factorial : ℂ)⁻¹ •
      (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ (coordinate i) * (twoForm B)^m) = _
  rw [hcorr, smul_neg, sub_eq_add_neg]
  congr 1
  rw [mul_smul_comm, mul_smul_comm]
lemma pfaffian_lift_basis (m : ℕ)
    (B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ)
    (hB : ∀ k l, B k l = -B l k) (i : Fin (2*m+1+1)) :
    pfaffian (m+1) (fun k l => B k l + (if l = i then 1 else 0) -
      (if k = i then 1 else 0)) =
      pfaffian (m+1) B - (-1 : ℂ)^i.val *
        detector m (fun k l => B (i.succAbove k) (i.succAbove l)) := by
  have he := congrArg (topCoefficient (2*(m+1))) (pfaffianForm_lift_basis m B hB i)
  rw [map_sub] at he
  change pfaffian (m+1) _ = pfaffian (m+1) B -
    topCoefficient (2*m+1+1) (insertCoordinate i
      (detectorForm m (fun k l => B (i.succAbove k) (i.succAbove l)))) at he
  rw [topCoefficient_insertCoordinate] at he
  exact he
end Detector
end BassTrace
end
end OAI
end Mod_RelativeExponents

section Mod_TwistedPaths
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Detector
open scoped BigOperators
variable {G : Type*} [Group G]
def twistedRotation (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin (n+1)) : G :=
  g ^ (if i = Fin.last n then (1 : ℤ) else 0) * h (finRotate (n+1) i)
lemma finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n+1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt
lemma twistedRotation_castSucc (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin n) :
    twistedRotation g n h i.castSucc = h i.succ := by
  simp [twistedRotation, Fin.castSucc_ne_last]
lemma twistedRotation_last (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    twistedRotation g n h (Fin.last n) = g*h 0 := by
  simp [twistedRotation]
lemma complex_sign_odd (m : ℕ) : (-1 : ℂ)^(2*m+1) = -1 := by
  rw [pow_add, pow_mul]
  norm_num
lemma rotation_pfaffian (m : ℕ) (B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ) :
    pfaffian (m+1) (fun i j => B (finRotate _ i) (finRotate _ j)) =
      -pfaffian (m+1) B := by
  refine (pfaffian_perm (m+1) B (finRotate (2*m+1+1))).trans ?_
  change Equiv.Perm.sign (finRotate (2*m+1+1)) • pfaffian (m+1) B = _
  rw [sign_finRotate]
  have he : 2*m+1+1-1 = 2*m+1 := by omega
  rw [he, pow_add, pow_mul]
  norm_num [Units.smul_def]
lemma twisted_pfaffian (g : G) (β : G → G → ℂ)
    (hβ : ∀ x y, β x y = -β y x)
    (hlift : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y + s - r)
    (m : ℕ) (h : Fin (2*m+1+1) → G) :
    pfaffian (m+1) (fun i j => β (twistedRotation g (2*m+1) h i)
        (twistedRotation g (2*m+1) h j)) =
      -pfaffian (m+1) (fun i j => β (h i) (h j)) +
        detector m (fun i j => β (h i.succ) (h j.succ)) := by
  classical
  let B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ :=
    fun i j => β (h (finRotate _ i)) (h (finRotate _ j))
  have he : (fun i j => β (twistedRotation g (2*m+1) h i)
      (twistedRotation g (2*m+1) h j)) =
      (fun i j => B i j + (if j = Fin.last (2*m+1) then 1 else 0) -
        (if i = Fin.last (2*m+1) then 1 else 0)) := by
    funext i j
    simp only [twistedRotation, hlift, B, Int.cast_ite, Int.cast_one, Int.cast_zero]
  change pfaffian (m+1) ((fun i j => β (twistedRotation g (2*m+1) h i)
    (twistedRotation g (2*m+1) h j)) : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ) = _
  rw [he]
  refine (pfaffian_lift_basis m B (fun i j => hβ _ _) (Fin.last (2*m+1))).trans ?_
  have hm : (fun i j => B ((Fin.last (2*m+1)).succAbove i)
      ((Fin.last (2*m+1)).succAbove j)) = (fun i j => β (h i.succ) (h j.succ)) := by
    simp only [B, Fin.succAbove_last, finRotate_castSucc]
  rw [hm, Fin.val_last, complex_sign_odd, neg_one_mul, sub_neg_eq_add]
  exact congrArg (fun z => z + _) (rotation_pfaffian m (fun i j => β (h i) (h j)))
end Detector
namespace Paths
open scoped BigOperators
def weightedSum {A : Type*} (v : A →₀ ℂ) (f : A → ℂ) : ℂ :=
  v.sum fun a z => z*f a
lemma weightedSum_congr {A : Type*} (v : A →₀ ℂ) {f g : A → ℂ}
    (h : ∀ a, f a = g a) : weightedSum v f = weightedSum v g := by
  exact congrArg (weightedSum v) (funext h)
lemma weightedSum_add {A : Type*} (v : A →₀ ℂ) (f g : A → ℂ) :
    weightedSum v (fun a => f a+g a) = weightedSum v f+weightedSum v g := by
  simp only [weightedSum,Finsupp.sum,mul_add,Finset.sum_add_distrib]
lemma weightedSum_neg {A : Type*} (v : A →₀ ℂ) (f : A → ℂ) :
    weightedSum v (fun a => -f a) = -weightedSum v f := by
  simp only [weightedSum,Finsupp.sum,mul_neg,Finset.sum_neg_distrib]
lemma weightedSum_sum {A I : Type*} (v : A →₀ ℂ) (s : Finset I) (f : I → A → ℂ) :
    weightedSum v (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, weightedSum v (f i) := by
  simp only [weightedSum,Finsupp.sum,Finset.mul_sum]
  rw [Finset.sum_comm]
lemma weightedSum_const_mul {A : Type*} (v : A →₀ ℂ) (c : ℂ) (f : A → ℂ) :
    weightedSum v (fun a => c*f a) = c*weightedSum v f := by
  simp only [weightedSum,Finsupp.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring
lemma weightedSum_mapDomain {A B : Type*} (v : A →₀ ℂ) (f : A → B) (p : B → ℂ) :
    weightedSum (v.mapDomain f) p = weightedSum v (p ∘ f) := by
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
variable {G ι : Type*} [Group G] [Fintype ι]
lemma weightedSum_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (p : Orbit g n → ℂ) :
    weightedSum (pathVector e g n) (p ∘ orbitTwist g n) = weightedSum (pathVector e g n) p := by
  rw [← weightedSum_mapDomain,pathVector_twist]
lemma weightedSum_deleteEntry (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) (i : Fin (n+2)) (p : Orbit g n → ℂ) :
    weightedSum (pathVector e g (n+1)) (p ∘ deleteEntry g n i) =
      weightedSum (pathVector e g n) p := by
  rw [← weightedSum_mapDomain,pathVector_deleteEntry e he]
end Paths
namespace Detector
open scoped BigOperators
open BassTrace.Paths
section
variable {G : Type*} [Group G]
lemma twist_eq_twistedRotation (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    twist g n h = twistedRotation g n h := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [twist_last,twistedRotation_last]
  | cast i => simp only [twist_castSucc,twistedRotation_castSucc]
variable (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k, β (c*h) (c*k) = β h k)
def orbitPfaffian (m : ℕ) : Orbit g (2*m+1) → ℂ :=
  Quotient.lift (fun h => pfaffian (m+1) (fun i j => β (h i) (h j))) (by
    rintro h k ⟨c,hh⟩
    have hk : k = fun i => c*h i := funext fun i => (hh i).symm
    rw [hk]
    simp only [hc])
def orbitDetector (m : ℕ) : Orbit g (2*m) → ℂ :=
  Quotient.lift (fun h => detector m (fun i j => β (h i) (h j))) (by
    rintro h k ⟨c,hh⟩
    have hk : k = fun i => c*h i := funext fun i => (hh i).symm
    rw [hk]
    simp only [hc])
lemma orbitPfaffian_twist (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r)
    (m : ℕ) (q : Orbit g (2*m+1)) :
    orbitPfaffian g β hc m (orbitTwist g (2*m+1) q) =
      -orbitPfaffian g β hc m q +
        orbitDetector g β hc m (deleteEntry g (2*m) 0 q) := by
  induction q using Quotient.inductionOn with | _ h =>
    change pfaffian (m+1) (fun i j => β (twist g (2*m+1) h i) (twist g (2*m+1) h j)) = _
    rw [twist_eq_twistedRotation,twisted_pfaffian g β hβ hl]
    rfl
variable {ι : Type*} [Fintype ι]
def pfaffianSum (e : GroupMatrix (G := G) (ι := ι)) : ℕ → ℂ
  | 0 => totalWeight e g 0
  | m+1 => weightedSum (pathVector e g (2*m+1)) (orbitPfaffian g β hc m)
def detectorSum (e : GroupMatrix (G := G) (ι := ι)) (m : ℕ) : ℂ :=
  weightedSum (pathVector e g (2*m)) (orbitDetector g β hc m)
lemma pfaffianSum_twist (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    2*pfaffianSum g β hc e (m+1) = detectorSum g β hc e m := by
  have ht := weightedSum_twist e g (2*m+1) (orbitPfaffian g β hc m)
  have hv : weightedSum (pathVector e g (2*m+1))
      ((orbitPfaffian g β hc m) ∘ orbitTwist g (2*m+1)) =
      -pfaffianSum g β hc e (m+1) + detectorSum g β hc e m := by
    simp only [Function.comp_def]
    rw [weightedSum_congr _ (fun q => orbitPfaffian_twist g β hc hβ hl m q),
      weightedSum_add,weightedSum_neg]
    change -pfaffianSum g β hc e (m+1) + weightedSum _
      (orbitDetector g β hc m ∘ deleteEntry g (2*m) 0) = _
    rw [weightedSum_deleteEntry e he]
    rfl
  change _ = pfaffianSum g β hc e (m+1) at ht
  rw [ht] at hv
  linear_combination hv
end
lemma pfaffian_zero (B : Fin (2*0) → Fin (2*0) → ℂ) : pfaffian 0 B = 1 := by
  have ht : (⟨((0 : ℕ).factorial : ℂ)⁻¹ • (twoForm B)^0,
      Submodule.smul_mem _ _ (homogeneous_pow (twoForm_mem B) 0)⟩ :
      ⋀[ℂ]^(2*0) (CoordinateSpace (Fin (2*0)))) = topVolume 0 := by
    apply Subtype.ext
    simp [topVolume]
  exact (congrArg (topCoefficient 0) ht).trans (topCoefficient_topVolume 0)
lemma detector_zero (B : Fin (2*0+1) → Fin (2*0+1) → ℂ)
    (hB : ∀ i j, B i j = -B j i) : detector 0 B = 1 := by
  rw [detector_pfaffian_sum 0 B hB]
  simp [pfaffian_zero]
lemma alternating_sum_odd (m : ℕ) : ∑ i : Fin (2*m+1), (-1:ℂ)^i.val = 1 := by
  induction m with
  | zero => simp
  | succ m hm =>
    change (∑ i : Fin (2*m+1+1+1), (-1:ℂ)^i.val) = 1
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,hm,pow_succ]
    ring
variable {G : Type*} [Group G] (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k, β (c*h) (c*k) = β h k)
lemma orbitDetector_zero (hβ : ∀ x y, β x y = -β y x) (q : Orbit g 0) :
    orbitDetector g β hc 0 q = 1 := by
  induction q using Quotient.inductionOn with | _ h =>
    exact detector_zero _ (fun i j => hβ _ _)
lemma orbitDetector_succ (hβ : ∀ x y, β x y = -β y x) (m : ℕ)
    (q : Orbit g (2*(m+1))) : orbitDetector g β hc (m+1) q =
      ∑ i : Fin (2*(m+1)+1), (-1:ℂ)^i.val *
        orbitPfaffian g β hc m (deleteEntry g (2*m+1) i q) := by
  induction q using Quotient.inductionOn with | _ h =>
    exact detector_pfaffian_sum (m+1) _ (fun i j => hβ _ _)
variable {ι : Type*} [Fintype ι]
lemma detectorSum_eq_pfaffianSum (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x) (m : ℕ) :
    detectorSum g β hc e m = pfaffianSum g β hc e m := by
  cases m with
  | zero =>
    unfold detectorSum
    rw [weightedSum_congr _ (orbitDetector_zero g β hc hβ)]
    simp only [weightedSum,mul_one,pfaffianSum,totalWeight]
  | succ m =>
    unfold detectorSum
    rw [weightedSum_congr _ (orbitDetector_succ g β hc hβ m),weightedSum_sum]
    simp only [weightedSum_const_mul]
    have hv (i : Fin (2*(m+1)+1)) : weightedSum (pathVector e g (2*(m+1)))
        (fun q => orbitPfaffian g β hc m (deleteEntry g (2*m+1) i q)) =
        pfaffianSum g β hc e (m+1) := by
      exact weightedSum_deleteEntry e he g (2*m+1) i (orbitPfaffian g β hc m)
    simp_rw [hv]
    rw [← Finset.sum_mul,alternating_sum_odd,one_mul]
lemma pfaffianSum_recurrence (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    2*pfaffianSum g β hc e (m+1) = pfaffianSum g β hc e m := by
  rw [pfaffianSum_twist g β hc e he hβ hl,detectorSum_eq_pfaffianSum g β hc e he hβ]
lemma pfaffianSum_value (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    pfaffianSum g β hc e m = (2:ℂ)⁻¹^m*totalWeight e g 0 := by
  induction m with
  | zero => simp [pfaffianSum]
  | succ m hm =>
    have hr := pfaffianSum_recurrence g β hc e he hβ hl m
    rw [hm] at hr
    rw [pow_succ]
    linear_combination (1/2:ℂ)*hr
lemma detectorSum_value (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    detectorSum g β hc e m = (2:ℂ)⁻¹^m*totalWeight e g 0 := by
  rw [detectorSum_eq_pfaffianSum g β hc e he hβ,pfaffianSum_value g β hc e he hβ hl]
end Detector
end BassTrace
end
end OAI
end Mod_TwistedPaths

section Mod_PathComplex
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.PathChains
section
open scoped BigOperators
open Oriented ChainHomotopy Paths Detector
variable {G : Type*} [Group G]
def relations (g : G) (n : ℕ) : Submodule ℂ (Degree (Vertex g) n) :=
  Submodule.span ℂ (Set.range fun p : Subgroup.centralizer ({g} : Set G) ×
    Degree (Vertex g) n => relabel n (centralizerAct g p.1) p.2-p.2)
abbrev Coinvariant (g : G) (n : ℕ) := Degree (Vertex g) n ⧸ relations g n
def quotientMap (g : G) (n : ℕ) : Degree (Vertex g) n →ₗ[ℂ] Coinvariant g n :=
  (relations g n).mkQ
lemma quotientMap_invariant (g : G) (n : ℕ)
    (c : Subgroup.centralizer ({g} : Set G)) (x : Degree (Vertex g) n) :
    quotientMap g n (relabel n (centralizerAct g c) x) = quotientMap g n x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨(c,x),rfl⟩)
lemma d_relations (g : G) (n : ℕ) {x : Degree (Vertex g) (n+1)}
    (hx : x ∈ relations g (n+1)) : d n x ∈ relations g n := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨c,y⟩,rfl⟩ := hx
    rw [map_sub,d_relabel]
    exact Submodule.subset_span ⟨(c,d n y),rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
def quotientD (g : G) (n : ℕ) : Coinvariant g (n+1) →ₗ[ℂ] Coinvariant g n :=
  (relations g (n+1)).liftQ ((quotientMap g n).comp (d n)) (by
    intro x hx
    change quotientMap g n (d n x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (d_relations g n hx))
@[simp] lemma quotientD_mk (g : G) (n : ℕ) (x : Degree (Vertex g) (n+1)) :
    quotientD g n (quotientMap g (n+1) x) = quotientMap g n (d n x) := rfl
def pathProjection (g : G) (n : ℕ) : Orbit g n → Coinvariant g (n+1) :=
  Quotient.lift (fun h => quotientMap g (n+1) (wedge (n+1) (project g ∘ h))) (by
    intro h k hhk
    obtain ⟨c,hc⟩ := hhk
    have he : k = fun i => (c:G)*h i := funext fun i => (hc i).symm
    rw [he]
    simpa only [relabel_wedge, Function.comp_def, centralizerAct_project] using
      (quotientMap_invariant g (n+1) c (wedge (n+1) (project g ∘ h))).symm)
@[simp] lemma pathProjection_mk (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    pathProjection g n (Quotient.mk _ h) =
      quotientMap g (n+1) (wedge (n+1) (project g ∘ h)) := rfl
lemma projected_twist (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    project g ∘ twist g n h = (project g ∘ h) ∘ finRotate (n+1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply,twist_last,finRotate_last]
    apply (project_eq_iff g _ _).mpr
    exact ⟨-1,by simp [← mul_assoc]⟩
  · simp only [Function.comp_apply,twist_castSucc,rotate_castSucc]
lemma pathProjection_twist (g : G) (n : ℕ) (q : Orbit g n) :
    pathProjection g n (orbitTwist g n q) = (-1:ℂ)^n • pathProjection g n q := by
  induction q using Quotient.inductionOn with | _ h =>
    change quotientMap g (n+1) (wedge (n+1) (project g ∘ twist g n h)) = _
    rw [projected_twist,wedge_perm]
    simp [sign_finRotate,Units.smul_def,← Int.cast_smul_eq_zsmul ℂ]
variable {ι : Type*} [Fintype ι]
def pathChain (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Coinvariant g (n+1) :=
  Finsupp.linearCombination ℂ (pathProjection g n) (pathVector e g n)
lemma pathChain_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    pathChain e g n = (-1:ℂ)^n • pathChain e g n := by
  have hv := congrArg (Finsupp.linearCombination ℂ (pathProjection g n))
    (pathVector_twist e g n)
  rw [Finsupp.linearCombination_apply,Finsupp.sum_mapDomain_index] at hv
  swap
  · intro q; simp
  swap
  · intro q a b; exact add_smul a b _
  simp only [pathProjection_twist] at hv
  simp_rw [smul_comm _ ((-1:ℂ)^n)] at hv
  have hh : (pathVector e g n).sum (fun a b =>
      (-1:ℂ)^n • (b • pathProjection g n a)) = (-1:ℂ)^n • pathChain e g n := by
    simp only [pathChain,Finsupp.linearCombination_apply,Finsupp.sum,Finset.smul_sum]
  rw [hh] at hv
  exact hv.symm
lemma pathChain_odd (e : GroupMatrix (G := G) (ι := ι)) (g : G) (m : ℕ) :
    pathChain e g (2*m+1) = 0 := by
  have ht := pathChain_twist e g (2*m+1)
  rw [complex_sign_odd m,neg_one_smul] at ht
  have hz : (2:ℂ) • pathChain e g (2*m+1) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp ht
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
end
open scoped BigOperators
open Oriented ChainHomotopy Paths Detector
variable {G : Type*} [Group G]
lemma pathProjection_boundary (g : G) (n : ℕ) (q : Orbit g (n+1)) :
    quotientD g (n+1) (pathProjection g (n+1) q) =
      ∑ i : Fin (n+2), (-1:ℂ)^i.val • pathProjection g n (deleteEntry g n i q) := by
  induction q using Quotient.inductionOn with | _ h =>
    change quotientMap g (n+1) (d (n+1) (wedge (n+2) (project g ∘ h))) = _
    rw [d_wedge,map_sum]
    simp only [map_smul]
    rfl
variable {ι : Type*} [Fintype ι]
lemma pathChain_boundary (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : quotientD g (n+1) (pathChain e g (n+1)) =
      ∑ i : Fin (n+2), (-1:ℂ)^i.val • pathChain e g n := by
  classical
  unfold pathChain
  rw [LinearMap.map_finsupp_linearCombination]
  simp only [Function.comp_apply,pathProjection_boundary,Finsupp.linearCombination_apply,Finsupp.sum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [smul_comm _ ((-1:ℂ)^i.val)]
  have heq : (Finsupp.linearCombination ℂ ((pathProjection g n) ∘ deleteEntry g n i))
      (pathVector e g (n+1)) = (Finsupp.linearCombination ℂ (pathProjection g n))
      (pathVector e g n) := by
    rw [← Finsupp.linearCombination_mapDomain, pathVector_deleteEntry e he]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply] at heq
  simpa only [Finset.smul_sum] using congrArg (fun x => (-1:ℂ)^i.val • x) heq
theorem pathChain_even_cycle (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (m : ℕ) : quotientD g (2*m+2) (pathChain e g (2*(m+1))) = 0 := by
  change quotientD g ((2*m+1)+1) (pathChain e g ((2*m+1)+1)) = 0
  rw [pathChain_boundary e he]
  simp only [pathChain_odd,smul_zero,Finset.sum_const_zero]
variable (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k, β (c*h) (c*k) = β h k)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k+s-r)
def quotientCocycle (m : ℕ) : Coinvariant g (2*m+1) →ₗ[ℂ] ℂ :=
  (relations g (2*m+1)).liftQ (cosetCocycle g m β) (by
    intro x hx
    change cosetCocycle g m β x = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨c,y⟩,rfl⟩ := hx
      rw [map_sub,cosetCocycle_invariant g m β hc hl,sub_self]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | smul a x _ hx => rw [map_smul,hx,smul_zero])
lemma quotientCocycle_pathProjection (m : ℕ) (q : Orbit g (2*m)) :
    quotientCocycle g β hc hl m (pathProjection g (2*m) q) = orbitDetector g β hc m q := by
  induction q using Quotient.inductionOn with | _ h =>
    exact cosetCocycle_lifts g m β hl h
lemma quotientCocycle_pairing (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ h k, β h k = -β k h) (m : ℕ) :
    quotientCocycle g β hc hl m (pathChain e g (2*m)) =
      (2:ℂ)⁻¹^m*totalWeight e g 0 := by
  unfold pathChain
  rw [LinearMap.map_finsupp_linearCombination]
  simp only [Function.comp_apply,quotientCocycle_pathProjection,Finsupp.linearCombination_apply,smul_eq_mul]
  exact detectorSum_value g β hc e he hβ hl m
lemma quotientCocycle_closed (hβ : ∀ h k, β h k = -β k h) (m : ℕ)
    (x : Coinvariant g (2*m+2)) :
    quotientCocycle g β hc hl m (quotientD g (2*m+1) x) = 0 := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
    exact cosetCocycle_closed g m β hβ x
end BassTrace.PathChains
end
end OAI
end Mod_PathComplex

section Mod_CentralizerGeometry
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Detector
section
variable {G : Type*} [Group G]
lemma SubtypeCentralizer_commutes (g : G) (c : Subgroup.centralizer ({g} : Set G)) :
    Commute g (c : G) := (Subgroup.mem_centralizer_singleton_iff.mp c.property).symm
abbrev Centralizer (g : G) := Subgroup.centralizer ({g} : Set G)
def generator (g : G) : Centralizer g :=
  ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
@[simp] lemma generator_coe (g : G) : (generator g : G) = g := rfl
lemma generator_commutes (g : G) (c : Centralizer g) : Commute (generator g) c := by
  apply Subtype.ext
  exact (SubtypeCentralizer_commutes g c).eq
def cyclic (g : G) : Subgroup (Centralizer g) := Subgroup.zpowers (generator g)
instance cyclic_normal (g : G) : (cyclic g).Normal where
  conj_mem a ha c := by
    obtain ⟨r,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hc := (generator_commutes g c).zpow_left r
    rw [← hc.eq,mul_inv_cancel_right]
    exact (Subgroup.zpowers (generator g)).zpow_mem (Subgroup.mem_zpowers _) r
abbrev ActingGroup (g : G) := Centralizer g ⧸ cyclic g
def centralizerPerm (g : G) : Centralizer g →* Equiv.Perm (Vertex g) where
  toFun c := {
    toFun := centralizerAct g c
    invFun := centralizerAct g c⁻¹
    left_inv y := by rw [← centralizerAct_mul,inv_mul_cancel,centralizerAct_one]
    right_inv y := by rw [← centralizerAct_mul,mul_inv_cancel,centralizerAct_one] }
  map_one' := Equiv.ext (centralizerAct_one g)
  map_mul' c d := Equiv.ext (centralizerAct_mul g c d)
lemma cyclic_le_ker (g : G) : cyclic g ≤ (centralizerPerm g).ker := by
  rintro c hc
  obtain ⟨r,rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  apply Equiv.ext
  intro y
  induction y using Quotient.inductionOn with | _ h =>
    change project g (g^r*h) = project g h
    apply (project_eq_iff g _ _).mpr
    refine ⟨-r, ?_⟩
    simp [← mul_assoc]
def quotientPerm (g : G) : ActingGroup g →* Equiv.Perm (Vertex g) :=
  QuotientGroup.lift (cyclic g) (centralizerPerm g) (cyclic_le_ker g)
instance vertexAction (g : G) : MulAction (ActingGroup g) (Vertex g) :=
  MulAction.compHom (Vertex g) (quotientPerm g)
@[simp] lemma quotient_smul_project (g : G) (c : Centralizer g) (h : G) :
    (QuotientGroup.mk c : ActingGroup g) • project g h = project g (c*h) := rfl
lemma vertex_action_free (g : G) (a : ActingGroup g) (y : Vertex g)
    (ha : a • y = y) : a = 1 := by
  induction a using Quotient.inductionOn with | _ c =>
    induction y using Quotient.inductionOn with | _ h =>
      apply (QuotientGroup.eq_one_iff c).mpr
      change project g ((c:G)*h) = project g h at ha
      obtain ⟨r,hr⟩ := (project_eq_iff g _ _).mp ha
      have he : g^r*(c:G) = 1 := by
        apply mul_right_cancel (b := h)
        simpa only [mul_assoc,one_mul] using hr
      have hc : c = (generator g)^(-r) := by
        apply Subtype.ext
        change (c:G) = g^(-r)
        rw [zpow_neg]
        exact eq_inv_of_mul_eq_one_right he
      rw [hc]
      exact (cyclic g).zpow_mem (Subgroup.mem_zpowers _) _
lemma actingGroup_injective_orbit (g : G) (y : Vertex g) :
    Function.Injective (fun a : ActingGroup g => a • y) := by
  intro a b hab
  change a • y = b • y at hab
  have hh : (b⁻¹*a) • y = y := by rw [mul_smul,hab,inv_smul_smul]
  exact (inv_mul_eq_one.mp (vertex_action_free g _ y hh)).symm
end
open Set Finset
variable {G : Type*} [Group G]
def rightMul (g s : G) : Vertex g → Vertex g :=
  Quotient.map' (fun h => h*s) (by
    intro h k hk
    obtain ⟨r,hr⟩ := (project_eq_iff g h k).mp (Quotient.sound hk)
    apply Quotient.exact
    apply (project_eq_iff g _ _).mpr
    exact ⟨r,by rw [← mul_assoc,hr]⟩)
@[simp] lemma rightMul_project (g s h : G) : rightMul g s (project g h) = project g (h*s) := rfl
@[simp] lemma rightMul_one (g : G) (y : Vertex g) : rightMul g 1 y = y := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g (h*1) = project g h
    rw [mul_one]
lemma rightMul_mul (g s t : G) (y : Vertex g) :
    rightMul g (s*t) y = rightMul g t (rightMul g s y) := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g (h*(s*t)) = project g ((h*s)*t)
    rw [mul_assoc]
lemma smul_rightMul (g : G) (a : ActingGroup g) (s : G) (y : Vertex g) :
    a • rightMul g s y = rightMul g s (a • y) := by
  induction a using Quotient.inductionOn with | _ c =>
    induction y using Quotient.inductionOn with | _ h =>
      change project g ((c:G)*(h*s)) = project g (((c:G)*h)*s)
      rw [mul_assoc]
def supportGraph (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph (Vertex g) where
  Adj y z := y ≠ z ∧ ∃ s ∈ S, rightMul g s y = z
  symm := ⟨by
    rintro y z ⟨hne,s,hs,rfl⟩
    refine ⟨hne.symm,s⁻¹,hS s hs,?_⟩
    rw [← rightMul_mul,mul_inv_cancel,rightMul_one]⟩
  loopless := ⟨by rintro y ⟨h,_⟩; exact h rfl⟩
lemma supportGraph_adj (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S) (y z : Vertex g) :
    (supportGraph g S hS).Adj y z ↔ y ≠ z ∧ ∃ s ∈ S, rightMul g s y = z := Iff.rfl
lemma supportGraph_smul (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (a : ActingGroup g) (y z : Vertex g) :
    (supportGraph g S hS).Adj (a • y) (a • z) ↔ (supportGraph g S hS).Adj y z := by
  simp only [supportGraph_adj,Ne,smul_left_cancel_iff]
  constructor
  · rintro ⟨hne,s,hs,he⟩
    exact ⟨hne,s,hs,(MulAction.injective a) (by change a • rightMul g s y = a • z; rw [smul_rightMul]; exact he)⟩
  · rintro ⟨hne,s,hs,he⟩
    exact ⟨hne,s,hs,by rw [← smul_rightMul,he]⟩
lemma supportGraph_finite_neighbors (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (y : Vertex g) : ((supportGraph g S hS).neighborSet y).Finite := by
  classical
  apply (S.image (fun s => rightMul g s y)).finite_toSet.subset
  rintro z ⟨_,s,hs,rfl⟩
  exact Finset.mem_image_of_mem _ hs
scoped instance supportGraphLocallyFinite (g : G) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) : (supportGraph g S hS).LocallyFinite :=
  fun y => (supportGraph_finite_neighbors g S hS y).fintype
open scoped BassTrace.Detector
lemma supportGraph_degree_le (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (y : Vertex g) : (supportGraph g S hS).degree y ≤ S.card := by
  classical
  calc (supportGraph g S hS).degree y = ((supportGraph g S hS).neighborFinset y).card := rfl
    _ ≤ (S.image (fun s => rightMul g s y)).card := Finset.card_le_card (by
      intro z hz
      obtain ⟨_,s,hs,rfl⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      exact Finset.mem_image_of_mem _ hs)
    _ ≤ S.card := Finset.card_image_le
lemma supportGraph_reachable_rightMul (g : G) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (s : G) (hs : s ∈ Subgroup.closure (S : Set G)) :
    ∀ y, (supportGraph g S hS).Reachable y (rightMul g s y) := by
  induction hs using Subgroup.closure_induction with
  | mem s hs =>
    intro y
    by_cases he : y = rightMul g s y
    · rw [← he]
    · exact (show (supportGraph g S hS).Adj y (rightMul g s y) from ⟨he,s,hs,rfl⟩).reachable
  | one => intro y; rw [rightMul_one]
  | mul a b ha hb ia ib =>
    intro y
    rw [rightMul_mul]
    exact (ia y).trans (ib (rightMul g a y))
  | inv a ha ia =>
    intro y
    have h := (ia (rightMul g a⁻¹ y)).symm
    simpa [← rightMul_mul] using h
lemma supportGraph_connected (g : G) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    (supportGraph g S hS).Connected := by
  have : Nonempty (Vertex g) := ⟨project g 1⟩
  refine ⟨?_⟩
  intro y z
  induction y using Quotient.inductionOn with | _ a =>
    induction z using Quotient.inductionOn with | _ b =>
      have h := supportGraph_reachable_rightMul g S hS (a⁻¹*b) (by rw [hgen]; trivial) (project g a)
      change (supportGraph g S hS).Reachable (project g a) (project g b)
      simpa [mul_assoc] using h
scoped instance vertexIsCancelSMul (g : G) : IsCancelSMul (ActingGroup g) (Vertex g) where
  left_cancel' a _ _ he := (MulAction.injective a) he
  right_cancel' _ _ x he := (actingGroup_injective_orbit g x) he
end BassTrace.Detector
end
end OAI
end Mod_CentralizerGeometry

section Mod_FreeParameters
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.FreeParameter
open Set MeasureTheory
open scoped Pointwise
universe u v
variable {H : Type u} [Group H] (S : Subgroup H)
noncomputable def residue (t : H) : S :=
  ⟨(Quotient.out (QuotientGroup.mk t : H ⧸ S))⁻¹ * t,
    QuotientGroup.leftRel_apply.mp
      (@Quotient.exact' _ (QuotientGroup.leftRel S) _ _ (Quotient.out_eq' _))⟩
lemma residue_out (q : H ⧸ S) : residue S q.out = 1 := by
  apply Subtype.ext
  simp [residue]
lemma residue_mul (t : H) (s : S) : residue S (t * s) = residue S t * s := by
  apply Subtype.ext
  simp [residue, QuotientGroup.mk_mul_of_mem _ s.property, mul_assoc]
lemma out_mul_residue (t : H) :
    (Quotient.out (QuotientGroup.mk t : H ⧸ S)) * residue S t = t := by
  simp [residue]
variable {C : Type v} [Group C] (χ : S →* C)
abbrev Offsets := (H ⧸ S) → C
noncomputable def encode (ω : Offsets S (C := C)) (t : H) : C :=
  ω (QuotientGroup.mk t) * χ (residue S t)
lemma encode_out (ω : Offsets S (C := C)) (q : H ⧸ S) :
    encode S χ ω q.out = ω q := by
  simp [encode, residue_out]
lemma encode_mul (ω : Offsets S (C := C)) (t : H) (s : S) :
    encode S χ ω (t * s) = encode S χ ω t * χ s := by
  simp [encode, QuotientGroup.mk_mul_of_mem _ s.property, residue_mul, mul_assoc]
lemma encode_injective : Function.Injective (encode S χ) := by
  intro ω η h
  funext q
  simpa only [encode_out] using congrFun h q.out
noncomputable def shift (h : H) (ω : Offsets S (C := C)) : Offsets S (C := C) :=
  fun q => encode S χ ω (h⁻¹ * q.out)
lemma encode_shift (h : H) (ω : Offsets S (C := C)) (t : H) :
    encode S χ (shift S χ h ω) t = encode S χ ω (h⁻¹ * t) := by
  change encode S χ ω (h⁻¹ * (QuotientGroup.mk t : H ⧸ S).out) *
    χ (residue S t) = _
  rw [← encode_mul, mul_assoc, out_mul_residue]
lemma shift_one (ω : Offsets S (C := C)) : shift S χ 1 ω = ω := by
  apply encode_injective S χ
  funext t
  simp [encode_shift]
lemma shift_mul (h k : H) (ω : Offsets S (C := C)) :
    shift S χ (h * k) ω = shift S χ h (shift S χ k ω) := by
  apply encode_injective S χ
  funext t
  simp [encode_shift, mul_assoc]
lemma shift_not_fixed (a : S) (ha : χ a ≠ 1) (ω : Offsets S (C := C)) :
    shift S χ (a : H) ω ≠ ω := by
  intro h
  have he := congrArg (fun η => encode S χ η (a : H)) h
  rw [encode_shift, inv_mul_cancel] at he
  have hm := encode_mul S χ ω 1 a
  simp only [one_mul] at hm
  rw [hm] at he
  exact ha ((mul_left_cancel (a := encode S χ ω 1)) (by simpa using he.symm))
lemma continuous_shift [TopologicalSpace C] [ContinuousMul C] (h : H) :
    Continuous (shift S χ h) := by
  apply continuous_pi
  intro q
  exact (continuous_apply _).mul continuous_const
lemma measurable_shift [MeasurableSpace C] [MeasurableMul₂ C] (h : H) :
    Measurable (shift S χ h) := by
  apply measurable_pi_lambda _
  intro q
  exact (measurable_pi_apply _).mul measurable_const
section Probability
variable [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
noncomputable def uniform : Measure C := (PMF.uniformOfFintype C).toMeasure
instance uniform_probability : IsProbabilityMeasure (uniform (C := C)) := by
  unfold uniform
  infer_instance
lemma uniform_map_equiv (e : C ≃ C) :
    (uniform (C := C)).map e = uniform := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton c)]
  have he : e ⁻¹' {c} = {e.symm c} := by
    ext x
    exact e.eq_symm_apply.symm
  rw [he]
  change (PMF.uniformOfFintype C).toMeasure {e.symm c} =
    (PMF.uniformOfFintype C).toMeasure {c}
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp
noncomputable def offsetMeasure : Measure (Offsets S (C := C)) :=
  Measure.infinitePi (fun _ : H ⧸ S => uniform (C := C))
instance offsetMeasure_probability : IsProbabilityMeasure (offsetMeasure S (C := C)) := by
  unfold offsetMeasure
  infer_instance
omit [MeasurableSingletonClass C] in
lemma reindex_measure (h : H) :
    (offsetMeasure S (C := C)).map (fun ω q => ω (h⁻¹ • q)) = offsetMeasure S := by
  have hr := Measure.infinitePi_map_piCongrLeft
    (fun _ : H ⧸ S => uniform (C := C)) (MulAction.toPerm (β := H ⧸ S) h)
  unfold offsetMeasure
  rw [← hr]
  congr 1
  funext ω q
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
lemma offsetMeasure_shift (h : H) :
    (offsetMeasure S (C := C)).map (shift S χ h) = offsetMeasure S := by
  let m : (H ⧸ S) → C := fun q => χ (residue S (h⁻¹ * q.out))
  have hm : ∀ q, Measurable (fun c : C => c * m q) :=
    fun _ => measurable_of_finite _
  have hp : (offsetMeasure S (C := C)).map (fun ω q => ω q * m q) =
      offsetMeasure S := by
    rw [offsetMeasure, Measure.infinitePi_map_pi _ hm]
    congr 1
    funext q
    exact uniform_map_equiv (Equiv.mulRight (m q))
  have hf : shift S χ h = (fun ω q => ω q * m q) ∘
      (fun ω q => ω (h⁻¹ • q)) := by
    funext ω q
    change ω (QuotientGroup.mk (h⁻¹ * q.out)) * _ = ω (h⁻¹ • q) * _
    rw [show (QuotientGroup.mk (h⁻¹ * q.out) : H ⧸ S) = h⁻¹ • q from
      MulAction.Quotient.mk_smul_out S h⁻¹ q]
  have hm' : Measurable (fun ω : Offsets S (C := C) => fun q => ω q * m q) :=
    measurable_pi_lambda _ (fun q => (hm q).comp (measurable_pi_apply q))
  have hr' : Measurable (fun ω : Offsets S (C := C) => fun q => ω (h⁻¹ • q)) :=
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  rw [hf, ← Measure.map_map hm' hr', reindex_measure, hp]
end Probability
structure Character (a : H) where
  Color : Type u
  [group : Group Color]
  [finite : Finite Color]
  value : Subgroup.zpowers a →* Color
  detects : value ⟨a, Subgroup.mem_zpowers a⟩ ≠ 1
instance instCharGroup {a : H} (c : Character a) : Group c.Color := c.group
instance instCharFinite {a : H} (c : Character a) : Finite c.Color := c.finite
lemma zpowers_subtype_generator (a : H) :
    Subgroup.zpowers (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) = ⊤ := by
  apply top_unique
  intro s _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp s.property
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨j, ?_⟩
  apply Subtype.ext
  exact hj
noncomputable def character (a : H) (ha : a ≠ 1) : Character a := by
  classical
  by_cases hf : IsOfFinOrder a
  · letI : Finite (Subgroup.zpowers a) := hf.finite_zpowers
    exact { Color := Subgroup.zpowers a
            group := inferInstance
            finite := inferInstance
            value := MonoidHom.id _
            detects := fun h => ha (congrArg Subtype.val h) }
  · letI : Infinite (Subgroup.zpowers a) := (infinite_zpowers.mpr hf).to_subtype
    let e := intEquivOfZPowersEqTop
      (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) (zpowers_subtype_generator a)
    let f : Subgroup.zpowers a →* ULift.{u} (Multiplicative (ZMod 2)) :=
      MulEquiv.ulift.symm.toMonoidHom.comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp e.symm.toMonoidHom)
    refine { Color := ULift.{u} (Multiplicative (ZMod 2))
             group := inferInstance
             finite := inferInstance
             value := f
             detects := ?_ }
    intro he
    have he' := congrArg (fun z : ULift (Multiplicative (ZMod 2)) => z.down.toAdd) he
    have hx : e.symm ⟨a, Subgroup.mem_zpowers a⟩ = Multiplicative.ofAdd 1 :=
      intEquivOfZPowersEqTop_symm_self (zpowers_subtype_generator a)
    norm_num [f, hx] at he'
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) he'
namespace Character
variable {a : H} (F : Character a)
instance colorTopology : TopologicalSpace F.Color := ⊥
instance colorDiscrete : DiscreteTopology F.Color := ⟨rfl⟩
instance colorMeasurable : MeasurableSpace F.Color := ⊤
instance colorSingleton : MeasurableSingletonClass F.Color := ⟨fun _ => trivial⟩
instance colorBorel : BorelSpace F.Color := ⟨borel_eq_top_of_discrete.symm⟩
noncomputable instance colorFintype : Fintype F.Color := Fintype.ofFinite _
end Character
variable (H)
abbrev Space := (a : {a : H // a ≠ 1}) →
  Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)
instance spaceTopology : TopologicalSpace (Space H) :=
  inferInstanceAs (TopologicalSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceMeasurable : MeasurableSpace (Space H) :=
  inferInstanceAs (MeasurableSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceCompact : CompactSpace (Space H) :=
  inferInstanceAs (CompactSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceT2 : T2Space (Space H) :=
  inferInstanceAs (T2Space ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceTotallyDisconnected : TotallyDisconnectedSpace (Space H) :=
  inferInstanceAs (TotallyDisconnectedSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance quotientCountable [Countable H] (S : Subgroup H) : Countable (H ⧸ S) :=
  (QuotientGroup.mk_surjective (s := S)).countable
instance spaceMetrizable [Countable H] : TopologicalSpace.MetrizableSpace (Space H) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceBorel [Countable H] : BorelSpace (Space H) :=
  inferInstanceAs (BorelSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
noncomputable instance spaceAction : MulAction H (Space H) where
  smul h ω a := shift _ (character a.val a.property).value h (ω a)
  one_smul ω := funext fun a => shift_one _ _ (ω a)
  mul_smul h k ω := funext fun a => shift_mul _ _ h k (ω a)
instance spaceContinuous : ContinuousConstSMul H (Space H) where
  continuous_const_smul h := by
    apply continuous_pi
    intro a
    exact (continuous_shift _ _ h).comp (continuous_apply a)
instance spaceFree : IsCancelSMul H (Space H) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro h ω he
  by_contra hn
  let a : {a : H // a ≠ 1} := ⟨h, hn⟩
  exact shift_not_fixed _ (character h hn).value
    ⟨h, Subgroup.mem_zpowers h⟩ (character h hn).detects (ω a) (congrFun he a)
noncomputable def probability : Measure (Space H) :=
  Measure.infinitePi (fun a : {a : H // a ≠ 1} =>
    offsetMeasure (Subgroup.zpowers a.val) (C := (character a.val a.property).Color))
instance probability_isProbability : IsProbabilityMeasure (probability H) := by
  have : ∀ a : {a : H // a ≠ 1}, IsProbabilityMeasure
      (offsetMeasure (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)) :=
    fun a => offsetMeasure_probability _
  unfold probability
  infer_instance
lemma probability_preserving (h : H) :
    MeasurePreserving (fun ω : Space H => h • ω) (probability H) (probability H) := by
  have hm : ∀ a : {a : H // a ≠ 1},
      Measurable (shift (Subgroup.zpowers a.val) (character a.val a.property).value h) :=
    fun a => measurable_shift _ _ h
  refine ⟨measurable_pi_lambda _ (fun a => (hm a).comp (measurable_pi_apply a)), ?_⟩
  change Measure.map (fun (ω : Space H) (a : {a : H // a ≠ 1}) =>
    shift _ (character a.val a.property).value h (ω a)) _ = _
  rw [probability, Measure.infinitePi_map_pi _ hm]
  congr 1
  funext a
  exact offsetMeasure_shift _ _ h
end BassTrace.FreeParameter
end
end OAI
end Mod_FreeParameters

section Mod_FiniteGenerators
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace
section
open scoped Classical BigOperators
variable {G : Type*} [Group G]
omit [Group G] in
lemma trace_coeff {ι : Type*} [Fintype ι] (e : Paths.GroupMatrix (G := G) (ι := ι)) (s : G) :
    (Matrix.trace e).coeff s=Matrix.trace (Paths.coefficient e s) := by
  simp only [Matrix.trace,Matrix.diag,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Paths.coefficient]
lemma classCoefficient_eq_finsum (g : G) (a : MonoidAlgebra ℂ G) :
    classCoefficient g a=∑ᶠ s∈{s : G|IsConj s g},a.coeff s := by
  unfold classCoefficient
  simp only [Set.mem_ofPred_eq,finsum_eq_if]
  symm
  apply finsum_eq_sum_of_support_subset
  intro s hs
  by_contra h
  have hz := Finsupp.notMem_support_iff.mp h
  simp [hz] at hs
lemma totalWeight_eq_classCoefficient {ι : Type*} [Fintype ι]
    (e : Paths.GroupMatrix (G := G) (ι := ι)) (he : e*e=e) (g : G) :
    Paths.totalWeight e g 0=classCoefficient g (Matrix.trace e) := by
  rw [Paths.totalWeight_conjugacy e he g 0,classCoefficient_eq_finsum]
  simp only [trace_coeff]
lemma sum_conjugacy_invariant_zero (a : MonoidAlgebra ℂ G) (P : G→Prop)
    (hinv : ∀h k,IsConj h k→(P h↔P k))
    (hz : ∀h,P h→classCoefficient h a=0) :
    a.coeff.sum (fun h z=>if P h then z else 0)=0 := by
  rw [Finsupp.sum]
  rw [←Finset.sum_fiberwise_of_maps_to (s := a.coeff.support)
      (t := a.coeff.support.image ConjClasses.mk)
      (fun i hi=>Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hq
  by_cases hp : P h
  · have he : (∑i∈a.coeff.support with ConjClasses.mk i=ConjClasses.mk h,
        if P i then a.coeff i else 0)=classCoefficient h a := by
      rw [classCoefficient,Finsupp.sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ConjClasses.mk_eq_mk_iff_isConj]
      by_cases hc : IsConj i h
      · simp only [hc,if_pos,(hinv i h hc).mpr hp]
      · simp only [hc,ite_false]
    rw [he,hz h hp]
  · apply Finset.sum_eq_zero
    intro i hi
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hi).2
    simp only [(hinv i h hc).not.mpr hp,ite_false]
end
open scoped Classical BigOperators
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
lemma exists_symmetric_generators [Group.FG G] (e : Paths.GroupMatrix (G := G) (ι := ι)) :
    ∃S : Finset G,(∀s∈S,s⁻¹∈S) ∧ Subgroup.closure (S : Set G)=⊤ ∧ Paths.support e⊆S := by
  obtain ⟨T,hT,hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let U := hfin.toFinset ∪ Paths.support e
  let S := U ∪ U.image Inv.inv
  refine ⟨S,?_,?_,?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with hs|hs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_union_left _ (by simpa only [inv_inv] using hu)
  · apply top_unique
    rw [←hT]
    apply Subgroup.closure_mono
    intro s hs
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hs))
  · intro s hs
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
def restrictMatrix (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι)) :
    Paths.GroupMatrix (G := K) (ι := ι) :=
  fun i j=>MonoidAlgebra.comapDomain Subtype.val Subtype.val_injective (e i j)
lemma restrictMatrix_map (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι))
    (hs : ∀s∈Paths.support e,s∈K) :
    (restrictMatrix K e).map (MonoidAlgebra.mapDomainRingHom ℂ K.subtype)=e := by
  apply Matrix.ext
  intro i j
  apply MonoidAlgebra.mapDomain_comapDomain
  intro s hs'
  exact ⟨⟨s,hs s (Paths.entry_support_subset e i j hs')⟩,rfl⟩
lemma restrictMatrix_idempotent (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι))
    (he : e*e=e) (hs : ∀s∈Paths.support e,s∈K) :
    restrictMatrix K e * restrictMatrix K e=restrictMatrix K e := by
  have hi := MonoidAlgebra.mapDomain_injective (R := ℂ) (f := (K.subtype : K→G)) Subtype.val_injective
  have hh : (restrictMatrix K e * restrictMatrix K e).map (MonoidAlgebra.mapDomainRingHom ℂ K.subtype)=
      (restrictMatrix K e).map (MonoidAlgebra.mapDomainRingHom ℂ K.subtype) := by
    rw [Matrix.map_mul,restrictMatrix_map K e hs,he]
  apply Matrix.ext
  intro i j
  apply hi
  exact congrFun (congrFun hh i) j
lemma map_trace_restrict (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι))
    (hs : ∀s∈Paths.support e,s∈K) :
    MonoidAlgebra.mapDomainRingHom ℂ K.subtype (Matrix.trace (restrictMatrix K e))=Matrix.trace e := by
  simp only [Matrix.trace,Matrix.diag,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun (restrictMatrix_map K e hs) i) i
lemma classCoefficient_map_subgroup (K : Subgroup G) (a : MonoidAlgebra ℂ K) (g : G) :
    classCoefficient g (MonoidAlgebra.mapDomainRingHom ℂ K.subtype a)=
      a.coeff.sum (fun h z=>if IsConj (h : G) g then z else 0) := by
  unfold classCoefficient
  rw [MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.coeff_mapDomain]
  apply Finsupp.sum_mapDomain_index
  · intro h; simp
  · intro h z w; split_ifs <;> simp
end BassTrace
end
end OAI
end Mod_FiniteGenerators

section Mod_SubdivisionWeights
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.Sparse
section
open Set Finset
open scoped Classical Pointwise
variable {H Y : Type*} [Group H] [MulAction H Y]
def generatedComplex (T : Finset (Finset Y)) : PreAbstractSimplicialComplex Y where
  faces := {s | s.Nonempty ∧ ∃h : H,∃t∈T,s⊆h • t}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro t hts ht
    obtain ⟨h,u,hu,hsu⟩ := hs.2
    exact ⟨ht,h,u,hu,hts.trans hsu⟩
lemma generatedComplex_invariant (T : Finset (Finset Y)) (h : H) s
    (hs : s∈(generatedComplex (H := H) T).faces) :
    s.map (MulAction.toPerm h).toEmbedding∈(generatedComplex (H := H) T).faces := by
  rw [←smul_finset_eq_map]
  obtain ⟨hne,k,t,ht,hst⟩ := hs
  refine ⟨Finset.smul_finset_nonempty.mpr hne,h*k,t,ht,?_⟩
  rw [mul_smul]
  exact Finset.smul_finset_subset_smul_finset hst
lemma generatedComplex_top_mem (T : Finset (Finset Y)) {t : Finset Y}
    (ht : t∈T) (hne : t.Nonempty) : t∈(generatedComplex (H := H) T).faces :=
  ⟨hne,1,t,ht,by simp only [one_smul,Finset.Subset.refl]⟩
lemma connected_smul (Γ : SimpleGraph Y)
    (ha : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
    (h : H) (t : Finset Y) (hc : (Γ.induce (t : Set Y)).Connected) :
    (Γ.induce (↑(h • t) : Set Y)).Connected := by
  let f : Γ.induce (t : Set Y) →g Γ.induce (↑(h • t) : Set Y) := {
    toFun := fun y=>⟨h•y.val,Finset.smul_mem_smul_finset (a := h) y.property⟩
    map_rel' := fun hy=>(ha h _ _).mpr hy }
  apply hc.map f
  intro y
  obtain ⟨z,hz,he⟩ := Finset.mem_smul_finset.mp y.property
  exact ⟨⟨z,hz⟩,Subtype.ext he⟩
lemma generatedComplex_pure (T : Finset (Finset Y)) (n : ℕ) (Γ : SimpleGraph Y)
    (ha : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
    (hT : ∀t∈T,t.card=n+1 ∧ (Γ.induce (t : Set Y)).Connected) :
    ∀s∈(generatedComplex (H := H) T).faces,∃σ∈(generatedComplex (H := H) T).faces,
      s⊆σ ∧ σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected := by
  intro s hs
  obtain ⟨hne,h,t,ht,hst⟩ := hs
  refine ⟨h•t,⟨hne.mono hst,h,t,ht,subset_rfl⟩,hst,?_,connected_smul Γ ha h t (hT t ht).2⟩
  simpa only [Finset.card_smul_finset] using (hT t ht).1
def generatedReps (T : Finset (Finset Y)) : Finset (Finset Y) :=
  (T.biUnion Finset.powerset).filter (·.Nonempty)
lemma generatedReps_mem (T : Finset (Finset Y)) {s : Finset Y}
    (hs : s∈generatedReps T) : s∈(generatedComplex (H := H) T).faces := by
  obtain ⟨hs,hne⟩ := Finset.mem_filter.mp hs
  obtain ⟨t,ht,hst⟩ := Finset.mem_biUnion.mp hs
  exact ⟨hne,1,t,ht,by simpa only [one_smul] using Finset.mem_powerset.mp hst⟩
lemma generatedReps_complete (T : Finset (Finset Y)) {s : Finset Y}
    (hs : s∈(generatedComplex (H := H) T).faces) :
    ∃h : H,∃t∈generatedReps T,s=t.map (MulAction.toPerm h).toEmbedding := by
  obtain ⟨hne,h,t,ht,hst⟩ := hs
  refine ⟨h,h⁻¹•s,?_,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_powerset.mpr ?_⟩,
      Finset.smul_finset_nonempty.mpr hne⟩
    have hh := Finset.smul_finset_subset_smul_finset (a := h⁻¹) hst
    simpa only [inv_smul_smul] using hh
  · rw [←smul_finset_eq_map,smul_inv_smul]
lemma generatedTop_finite (T : Finset (Finset Y)) (n : ℕ)
    (hT : ∀t∈T,t.card=n+1) :
    letI := sourceTopAction (generatedComplex (H := H) T) n (generatedComplex_invariant T)
    Finite (MulAction.orbitRel.Quotient H (SourceTop (generatedComplex (H := H) T) n)) := by
  let := sourceTopAction (generatedComplex (H := H) T) n (generatedComplex_invariant T)
  let f : T → MulAction.orbitRel.Quotient H (SourceTop (generatedComplex (H := H) T) n) :=
    fun t=>Quotient.mk _ ⟨t.val,generatedComplex_top_mem T t.property
      (Finset.card_pos.mp (by rw [hT t t.property]; omega)),hT t t.property⟩
  apply Finite.of_surjective f
  intro q
  induction q using Quotient.inductionOn with | _ σ =>
    obtain ⟨hne,h,t,ht,hst⟩ := σ.property.1
    have he : σ.val=h•t := Finset.eq_of_subset_of_card_le hst (by
      rw [Finset.card_smul_finset,hT t ht,σ.property.2])
    refine ⟨⟨t,ht⟩,Quotient.sound ?_⟩
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨h⁻¹,Subtype.ext ?_⟩
    change h⁻¹ • σ.val=t
    rw [he,inv_smul_smul]
end
section
open Set Finset
open scoped BassTrace.Sparse Classical
variable {Y : Type*}
def uniformVector (s : Finset Y) : Y →₀ ℂ :=
  ∑y∈s,Finsupp.single y (s.card : ℂ)⁻¹
lemma uniformVector_apply (s : Finset Y) (y : Y) :
    uniformVector s y=if y∈s then (s.card : ℂ)⁻¹ else 0 := by
  classical
  simp [uniformVector,Finsupp.finsetSum_apply,Finsupp.single_apply,eq_comm]
lemma uniformVector_sum (s : Finset Y) (hs : s.Nonempty) :
    (uniformVector s).sum (fun _ c=>c)=1 := by
  have hh : (Finsupp.linearCombination ℂ (fun _ : Y=>(1:ℂ))) (uniformVector s)=1 := by
    simp [uniformVector,Nat.ne_of_gt hs.card_pos]
  simpa only [Finsupp.linearCombination_apply,smul_eq_mul,mul_one] using hh
lemma uniformVector_nat (s : Finset Y) {Z : Type*} (e : Y ≃ Z) :
    uniformVector (s.map e.toEmbedding)=Finsupp.domLCongr (R := ℂ) e (uniformVector s) := by
  simp only [uniformVector,Finset.sum_map,Finset.card_map,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact (Finsupp.domLCongr_single (R := ℂ) e y _).symm
lemma supportVertices_push {H : Type*} [Group H] [MulAction H Y]
    (h : H) (U : Set (Y →₀ ℝ)) :
    supportVertices (OrbitForms.push h '' U)= (fun y=>h • y) '' supportVertices U := by
  ext y
  constructor
  · rintro ⟨p,⟨q,hq,rfl⟩,hy⟩
    refine ⟨h⁻¹ • y,⟨q,hq,?_⟩,smul_inv_smul h y⟩
    simpa only [Finsupp.mem_support_iff,OrbitForms.push_apply] using hy
  · rintro ⟨z,⟨p,hp,hz⟩,rfl⟩
    refine ⟨OrbitForms.push h p,⟨p,hp,rfl⟩,?_⟩
    simpa only [Finsupp.mem_support_iff,OrbitForms.push_apply,inv_smul_smul] using hz
variable {H X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R)
def componentVertices (x : X) (F : (Q.point x).FinalFace) : Finset Y :=
  (componentSupport_finite Γ hΓ Q hK hn hR x F).toFinset
@[simp] lemma mem_componentVertices (x : X) (F : (Q.point x).FinalFace) (y : Y) :
    y∈componentVertices Γ hΓ Q hK hn hR x F ↔
      y∈supportVertices ((Q.point x).faceComponent F) := Set.Finite.mem_toFinset _
lemma componentVertices_nonempty (x : X) (F : (Q.point x).FinalFace) :
    (componentVertices Γ hΓ Q hK hn hR x F).Nonempty := by
  obtain ⟨y,hy⟩ := componentSupport_nonempty Γ hΓ Q x F
  exact ⟨y,(mem_componentVertices Γ hΓ Q hK hn hR x F y).mpr hy⟩
lemma componentVertices_nat (h : H) (x : X) (F : (Q.point x).FinalFace) :
    componentVertices Γ hΓ Q hK hn hR (h • x) (Q.translateFace h x F)=
      (componentVertices Γ hΓ Q hK hn hR x F).map (MulAction.toPerm h).toEmbedding := by
  ext y
  simp only [mem_componentVertices,Finset.mem_map,Equiv.coe_toEmbedding,MulAction.toPerm_apply]
  rw [Q.translateFace_component,supportVertices_push]
  rfl
def componentWeight (x : X) (F : (Q.point x).FinalFace) : Y →₀ ℂ :=
  uniformVector (componentVertices Γ hΓ Q hK hn hR x F)
lemma componentWeight_sum (x : X) (F : (Q.point x).FinalFace) :
    (componentWeight Γ hΓ Q hK hn hR x F).sum (fun _ c=>c)=1 :=
  uniformVector_sum _ (componentVertices_nonempty Γ hΓ Q hK hn hR x F)
lemma componentWeight_nat (h : H) (x : X) (F : (Q.point x).FinalFace) :
    componentWeight Γ hΓ Q hK hn hR (h • x) (Q.translateFace h x F)=
      Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h) (componentWeight Γ hΓ Q hK hn hR x F) := by
  unfold componentWeight
  rw [componentVertices_nat,uniformVector_nat]
lemma componentWeight_eq_of_component (x y : X)
    (F : (Q.point x).FinalFace) (G : (Q.point y).FinalFace)
    (h : (Q.point x).faceComponent F=(Q.point y).faceComponent G) :
    componentWeight Γ hΓ Q hK hn hR x F=componentWeight Γ hΓ Q hK hn hR y G := by
  unfold componentWeight
  congr 1
  ext z
  simp only [mem_componentVertices,h]
lemma componentWeight_support (x : X) (F : (Q.point x).FinalFace) (s : Finset Y)
    (hFs : Cuts.vertexMean F.val∈convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ))) :
    (componentWeight Γ hΓ Q hK hn hR x F).support ⊆ GraphGeometry.labelWindow Γ n R s := by
  intro y hy
  rw [Finsupp.mem_support_iff,componentWeight,uniformVector_apply] at hy
  have hy' : y∈componentVertices Γ hΓ Q hK hn hR x F := by
    by_contra hh
    simp [hh] at hy
  exact componentSupport_subset Γ hΓ Q hK hn hR x F s hFs
    ((mem_componentVertices Γ hΓ Q hK hn hR x F y).mp hy')
end
open Set Finset
open scoped BassTrace.Sparse Classical
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
  [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
def faceWeight (x : X) (F : Finset (Y →₀ ℝ)) : Y →₀ ℂ :=
  if hF : F∈((Q.pair 0).T.val x).complex.faces then
    componentWeight Γ hΓ Q hK hn hR x ⟨F,hF⟩
  else Finsupp.single y₀ 1
lemma faceWeight_sum (x : X) (F : Finset (Y →₀ ℝ)) :
    (faceWeight Γ hΓ Q hK hn hR y₀ x F).sum (fun _ c=>c)=1 := by
  unfold faceWeight
  split_ifs
  · exact componentWeight_sum Γ hΓ Q hK hn hR x _
  · simp
lemma faceWeight_face (x : X) (F : (Q.point x).FinalFace) :
    faceWeight Γ hΓ Q hK hn hR y₀ x F.val=componentWeight Γ hΓ Q hK hn hR x F := by
  unfold faceWeight
  have hf : F.val∈((Q.pair 0).T.val x).complex.faces := F.property
  rw [dif_pos hf]
  rfl
lemma faceWeight_nat (h : H) (x : X) (F : (Q.point x).FinalFace) :
    faceWeight Γ hΓ Q hK hn hR y₀ (h • x) (F.val.map (OrbitForms.push h).toEmbedding)=
      Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h)
        (faceWeight Γ hΓ Q hK hn hR y₀ x F.val) := by
  change faceWeight Γ hΓ Q hK hn hR y₀ (h • x) (Q.translateFace h x F).val=_
  rw [faceWeight_face,faceWeight_face,componentWeight_nat]
lemma faceWeight_nested_equal_level (x : X) (F G : (Q.point x).FinalFace)
    (hFG : F.val⊆G.val) (hlevel : (Q.point x).faceLevel F=(Q.point x).faceLevel G) :
    faceWeight Γ hΓ Q hK hn hR y₀ x F.val=faceWeight Γ hΓ Q hK hn hR y₀ x G.val := by
  rw [faceWeight_face,faceWeight_face]
  exact componentWeight_eq_of_component Γ hΓ Q hK hn hR x x F G
    ((Q.point x).faceComponent_eq_of_level_eq F G hFG hlevel)
lemma faceWeight_local (s : Finset Y) (hs : s∈K.faces) (x : X) : ∀ᶠ y in nhds x,
    (Cuts.restrictComplex ((Q.pair 0).T.val y).complex
      (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))).faces=
    (Cuts.restrictComplex ((Q.pair 0).T.val x).complex
      (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))).faces ∧
    ∀ F∈(Cuts.restrictComplex ((Q.pair 0).T.val x).complex
      (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))).faces,
      faceWeight Γ hΓ Q hK hn hR y₀ y F=faceWeight Γ hΓ Q hK hn hR y₀ x F := by
  filter_upwards [GraphGeometry.faceComponents_eq_local Γ hΓ Q hK hn hR s hs x] with y hy
  refine ⟨hy.1,?_⟩
  intro F hF
  have hF' : F∈(Cuts.restrictComplex ((Q.pair 0).T.val y).complex
      (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))).faces := hy.1.symm ▸ hF
  change F∈((Q.pair 0).T.val x).complex.faces ∧ _ at hF
  change F∈((Q.pair 0).T.val y).complex.faces ∧ _ at hF'
  rw [faceWeight,faceWeight,dif_pos hF.1,dif_pos hF'.1]
  exact componentWeight_eq_of_component Γ hΓ Q hK hn hR y x ⟨F,hF'.1⟩ ⟨F,hF.1⟩
    (hy.2 F hF.1 hF'.1 (convexHull_min hF.2 (convex_convexHull ℝ _)))
end BassTrace.Sparse
namespace BassTrace.SubdivisionChains
section
open Set Finset
open scoped BassTrace.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental OrientedIncidence
variable {Y : Type*} [LinearOrder Y] [LinearOrder (Y →₀ ℝ)]
variable {K : PreAbstractSimplicialComplex Y}
variable (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
def chart {k : ℕ} (v : Fin k → Y) : (Y →₀ ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi (fun i=>Finsupp.lapply (v i))
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
@[simp] lemma chart_apply {k : ℕ} (v : Fin k → Y) (p : Y →₀ ℝ) (i : Fin k) :
    chart v p i=p (v i) := rfl
omit [LinearOrder (Y →₀ ℝ)] in
lemma chart_vertex {k : ℕ} (v : Fin k → Y) (hv : Function.Injective v) (j : Fin k) :
    chart v (Finsupp.single (v j) 1)=Pi.single j 1 := by
  ext i
  simp [chart_apply,Finsupp.single_apply,Pi.single_apply,hv.eq_iff,eq_comm]
def localTriangulation (s : Finset Y) :=
  Cuts.restrictComplex T.complex (convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)))
omit [LinearOrder (Y →₀ ℝ)] in
lemma localTriangulation_finite (s : Finset Y) (hs : s∈K.faces) :
    (localTriangulation T s).faces.Finite := T.finite (simplexVertices s) ⟨s,hs,rfl⟩
omit [LinearOrder (Y →₀ ℝ)] in
lemma localTriangulation_space (s : Finset Y) (hs : s∈K.faces) :
    (localTriangulation T s).space=convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)) := by
  rw [localTriangulation,Cuts.restrictComplex_space_of_respects _ _
    (T.respects (simplexVertices s) ⟨s,hs,rfl⟩),T.space_eq]
  exact Set.inter_eq_right.mpr
    ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).convexHull_subset_space ⟨s,hs,rfl⟩)
def tupleSubdivision (k : ℕ) (v : Fin (k+1) → Y) : Degree (Y →₀ ℝ) (k+1) :=
  if hs : Finset.univ.image v∈K.faces then
    chain (faces (localTriangulation T (Finset.univ.image v))
      (localTriangulation_finite T _ hs) (k+1)) (chart v)
  else 0
omit [LinearOrder Y] in
lemma chain_chart_perm {k : ℕ} (A : Finset (Set.powersetCard (Y →₀ ℝ) (k+1)))
    (v : Fin (k+1) → Y) (σ : Equiv.Perm (Fin (k+1))) :
    chain A (chart (v ∘ σ))=(Equiv.Perm.sign σ) • chain A (chart v) := by
  unfold chain
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have he : Matrix.det (fun i=>chart (v ∘ σ) (vertices s i))=
      (Equiv.Perm.sign σ : ℝ)*Matrix.det (fun i=>chart v (vertices s i)) :=
    by exact Matrix.det_permute' σ (fun i j=>vertices s i (v j))
  rw [he]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp only [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,
      Real.sign_neg,Complex.ofReal_neg,Units.neg_smul,one_smul]
    exact _root_.neg_smul (Real.sign (Matrix.det (fun i=>chart v (vertices s i))) : ℂ)
      (basis (k+1) s)
lemma tupleSubdivision_perm (k : ℕ) (v : Fin (k+1) → Y)
    (σ : Equiv.Perm (Fin (k+1))) :
    tupleSubdivision T k (v ∘ σ)=(Equiv.Perm.sign σ) • tupleSubdivision T k v := by
  unfold tupleSubdivision
  simp only [tuple_image_perm]
  split_ifs with hs
  · exact chain_chart_perm _ v σ
  · simp
lemma tupleSubdivision_zero (k : ℕ) (v : Fin (k+1) → Y)
    (hv : ¬Function.Injective v) : tupleSubdivision T k v=0 := by
  unfold tupleSubdivision
  split_ifs with hs
  · unfold chain
    apply Finset.sum_eq_zero
    intro s _
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hv
    have hd : Matrix.det (fun a=>chart v (vertices s a))=0 :=
      Matrix.det_zero_of_column_eq hne (fun a=>congrArg (vertices s a) hij)
    rw [hd,Real.sign_zero,Complex.ofReal_zero,zero_smul]
  · rfl
def subdivisionValues (k : ℕ) : AltFunction Y (k+1) (Degree (Y →₀ ℝ) (k+1)) where
  toFun := tupleSubdivision T k
  perm := tupleSubdivision_perm T k
  zero := tupleSubdivision_zero T k
def subdivision : ∀ k, Degree Y k →ₗ[ℂ] Degree (Y →₀ ℝ) k
  | 0 => relabel 0 (fun y=>Finsupp.single y (1:ℝ))
  | k+1 => (subdivisionValues T k).lift
@[simp] lemma subdivision_wedge_succ (k : ℕ) (v : Fin (k+1) → Y) :
    subdivision T (k+1) (wedge (k+1) v)=tupleSubdivision T k v :=
  (subdivisionValues T k).lift_wedge v
lemma subdivision_wedge_face (k : ℕ) (v : Fin (k+1) → Y)
    (hs : Finset.univ.image v∈K.faces) :
    subdivision T (k+1) (wedge (k+1) v)=
      chain (faces (localTriangulation T (Finset.univ.image v))
        (localTriangulation_finite T _ hs) (k+1)) (chart v) := by
  rw [subdivision_wedge_succ,tupleSubdivision,dif_pos hs]
end
open Set Finset
open scoped BassTrace.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental OrientedIncidence
variable {Y : Type*} [LinearOrder Y] [LinearOrder (Y →₀ ℝ)]
variable {K : PreAbstractSimplicialComplex Y}
variable (T : Cuts.Subdivision (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
omit [LinearOrder (Y →₀ ℝ)] in
lemma simplexVertices_image {k : ℕ} (v : Fin k → Y) :
    (simplexVertices (Finset.univ.image v) : Set (Y →₀ ℝ))=
      Set.range (fun i=>Finsupp.single (v i) (1:ℝ)) := by
  ext p
  simp only [simplexVertices,Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.mem_image,
    Set.mem_range]
  constructor
  · rintro ⟨y,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨v i,⟨i,rfl⟩,rfl⟩
omit [LinearOrder (Y →₀ ℝ)] in
lemma localTriangulation_face {k : ℕ} (v : Fin (k+1) → Y)
    (hv : Function.Injective v) (i : Fin (k+1)) :
    Sparse.restrictComplex (localTriangulation T (Finset.univ.image v))
      {p | chart v p i=0}=
    localTriangulation T (Finset.univ.image (fun j=>v (i.succAbove j))) := by
  apply Geometry.SimplicialComplex.ext
  ext s
  change (s∈T.complex.faces ∧ (s : Set (Y →₀ ℝ))⊆
      convexHull ℝ (simplexVertices (Finset.univ.image v) : Set (Y →₀ ℝ))) ∧
      (s : Set (Y →₀ ℝ))⊆{p | chart v p i=0} ↔ s∈T.complex.faces ∧
      (s : Set (Y →₀ ℝ))⊆convexHull ℝ
        (simplexVertices (Finset.univ.image (fun j=>v (i.succAbove j))) : Set (Y →₀ ℝ))
  rw [simplexVertices_image,simplexVertices_image]
  rw [← parent_face_chart (fun j=>Finsupp.single (v j) (1:ℝ)) (chart v)
    (chart_vertex v hv) i,Set.subset_inter_iff]
  tauto
lemma subdivision_chain_wedge (k : ℕ) (v : Fin (k+1) → Y)
    (hs : Finset.univ.image v∈K.faces) :
    d k (subdivision T (k+1) (wedge (k+1) v))=
      subdivision T k (d k (wedge (k+1) v)) := by
  by_cases hv : Function.Injective v
  swap
  · rw [wedge_eq_zero_of_not_injective _ hv,map_zero,map_zero,map_zero,map_zero]
  cases k with
  | zero =>
    rw [subdivision_wedge_face T 0 v hs]
    have hsp : (localTriangulation T (Finset.univ.image v)).space=
        {Finsupp.single (v 0) (1:ℝ)} := by
      rw [localTriangulation_space T _ hs,simplexVertices_image]
      have he : Set.range (fun i : Fin 1=>Finsupp.single (v i) (1:ℝ))=
          {Finsupp.single (v 0) (1:ℝ)} := by simp
      rw [he,convexHull_singleton]
    rw [augmentation_chain _ _ _ hsp _ (by
      simpa only [Pi.single_eq_same] using congrFun (chart_vertex v hv 0) 0)]
    change wedge 0 (Fin.elim0 : Fin 0 → (Y →₀ ℝ))=
      relabel 0 (fun y : Y=>Finsupp.single y (1:ℝ)) (d 0 (wedge 1 v))
    rw [d_wedge]
    change _=relabel 0 _ (∑i : Fin 1,(-1:ℂ)^i.val •
      wedge 0 (fun j=>v (i.succAbove j)))
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero,pow_zero,one_smul,relabel_wedge]
    congr 1
    exact Subsingleton.elim _ _
  | succ k =>
    rw [subdivision_wedge_face T (k+1) v hs]
    let w : Fin (k+2) ↪ (Y →₀ ℝ) := ⟨fun i=>Finsupp.single (v i) 1,
      (Finsupp.single_left_injective (by norm_num : (1:ℝ)≠0)).comp hv⟩
    have hw : Set.range w=(simplexVertices (Finset.univ.image v) : Set (Y →₀ ℝ)) :=
      (simplexVertices_image v).symm
    rw [boundary_chain_restrictions _ _ _ w hw (localTriangulation_space T _ hs)
      (chart v) (chart_vertex v hv),d_wedge,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    congr 1
    have hsub : Finset.univ.image (fun j=>v (i.succAbove j))⊆Finset.univ.image v := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨i.succAbove j,Finset.mem_univ _,rfl⟩
    have hface := (K.isRelLowerSet_faces hs).2 hsub
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rw [subdivision_wedge_face T k _ hface]
    congr 2
    exact localTriangulation_face T v hv i
end BassTrace.SubdivisionChains
end
end OAI
end Mod_SubdivisionWeights

section Mod_SparseChains
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.BarycentricChains
open scoped BigOperators
open Oriented ChainHomotopy
variable {V W Y Z : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder Y]
lemma labelMap_natural_local (b : Finset V → Y →₀ ℂ) (c : Finset W → Z →₀ ℂ)
    (f : V → W) (g : Y → Z) (s : Finset V)
    (hbc : ∀ t : Finset V,t⊆s → t.Nonempty → c (t.image f)=vertexMap g (b t))
    (n : ℕ) (v : Fin n → V) (hv : ∀i,v i∈s) :
    relabel n g (labelMap b n (wedge n v))=
      labelMap c n (wedge n (f ∘ v)) := by
  induction n with
  | zero =>
    simp only [labelMap_wedge_zero,relabel_wedge]
    congr 1
    exact funext fun i=>Fin.elim0 i
  | succ n ih =>
    rw [labelMap_wedge_recursion,labelMap_wedge_recursion,map_sum]
    have him : Finset.univ.image v⊆s := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hv i
    have hh := hbc _ him (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rw [← Finset.image_image,hh]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,relabel_cone,ih (fun j=>v (i.succAbove j)) (fun j=>hv (i.succAbove j))]
    rfl
end BassTrace.BarycentricChains
namespace BassTrace.Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
open Oriented ChainHomotopy Fundamental BarycentricChains SubdivisionChains
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
def sparseChainFamily (x : X) (k : ℕ) : Degree Y k →ₗ[ℂ] Degree Y k :=
  (labelMap (faceWeight Γ hΓ Q hK hn hR y₀ x) k).comp
    (subdivision ((Q.pair 0).T.val x) k)
lemma sparseChainFamily_zero (x : X) :
    sparseChainFamily Γ hΓ Q hK hn hR y₀ x 0=LinearMap.id := by
  apply linearMap_ext_wedge
  intro v
  change labelMap (faceWeight Γ hΓ Q hK hn hR y₀ x) 0
    (relabel 0 (fun y : Y=>Finsupp.single y (1:ℝ)) (wedge 0 v))=wedge 0 v
  rw [relabel_wedge,labelMap_wedge_zero]
  congr 1
  exact Subsingleton.elim _ _
lemma sparseChainFamily_chain_face (x : X) (k : ℕ) (v : Fin (k+1) → Y)
    (hs : Finset.univ.image v∈K.faces) :
    d k (sparseChainFamily Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v))=
      sparseChainFamily Γ hΓ Q hK hn hR y₀ x k (d k (wedge (k+1) v)) := by
  unfold sparseChainFamily
  simp only [LinearMap.comp_apply]
  rw [labelMap_chain _ (fun s _=>by
    simpa only [Chains.augmentation,Finsupp.linearCombination_apply,smul_eq_mul,mul_one]
      using faceWeight_sum Γ hΓ Q hK hn hR y₀ x s),
    subdivision_chain_wedge _ k v hs]
def augmentedComplex (K : PreAbstractSimplicialComplex Y) : ChainHomotopy.Complex Y where
  faces := insert ∅ K.faces
  empty_mem := Set.mem_insert _ _
  down_closed := by
    intro s t hs hts
    by_cases ht : t.Nonempty
    · rcases hs with rfl | hs
      · exact False.elim (ht.ne_empty (Finset.subset_empty.mp hts))
      · exact Set.mem_insert_of_mem _ ((K.isRelLowerSet_faces hs).2 hts ht)
    · exact Set.mem_insert_iff.mpr (Or.inl (Finset.not_nonempty_iff_eq_empty.mp ht))
lemma sparseChainFamily_chain (x : X) (k : ℕ) (c : Degree Y (k+1))
    (hc : c∈(augmentedComplex K).chains (k+1)) :
    d k (sparseChainFamily Γ hΓ Q hK hn hR y₀ x (k+1) c)=
      sparseChainFamily Γ hΓ Q hK hn hR y₀ x k (d k c) := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨v,hv,rfl⟩ := hc
    have hv' : Finset.univ.image v∈K.faces := by
      rcases hv with hv | hv
      · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
      · exact hv
    exact sparseChainFamily_chain_face Γ hΓ Q hK hn hR y₀ x k v hv'
  | zero => simp
  | add c e _ _ hc he => simp only [map_add,hc,he]
  | smul a c _ hc => simp only [map_smul,hc]
lemma sparseChainFamily_local_face (k : ℕ) (v : Fin (k+1) → Y)
    (hs : Finset.univ.image v∈K.faces) : IsLocallyConstant
      (fun x=>sparseChainFamily Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [faceWeight_local Γ hΓ Q hK hn hR y₀ _ hs x] with y hy
  unfold sparseChainFamily
  simp only [LinearMap.comp_apply,subdivision_wedge_face _ _ _ hs]
  have he : faces (localTriangulation ((Q.pair 0).T.val y) (Finset.univ.image v))
      (localTriangulation_finite _ _ hs) (k+1)=
    faces (localTriangulation ((Q.pair 0).T.val x) (Finset.univ.image v))
      (localTriangulation_finite _ _ hs) (k+1) := by
    ext s
    simp only [mem_faces]
    exact Set.ext_iff.mp hy.1 s.val
  rw [he]
  simp only [chain,map_sum]
  apply Finset.sum_congr rfl
  intro s hss
  simp only [map_smul,basis_eq_wedge]
  congr 1
  apply labelMap_local _ _ s.val
  · intro t hts ht
    apply hy.2 t
    exact (localTriangulation ((Q.pair 0).T.val x) (Finset.univ.image v)).down_closed
      ((mem_faces _ _ _ s).mp hss) hts ht
  · exact fun i=>OrientedIncidence.vertices_mem s i
lemma sparseChainFamily_local (k : ℕ) (c : Degree Y k) : IsLocallyConstant
    (fun x=>sparseChainFamily Γ hΓ Q hK hn hR y₀ x k c) := by
  have hc : c∈Submodule.span ℂ (Set.range (wedge (Y := Y) k)) := by
    rw [span_wedges]
    trivial
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨v,rfl⟩ := hc
    cases k with
    | zero =>
      have he : (fun x => sparseChainFamily Γ hΓ Q hK hn hR y₀ x 0 (wedge 0 v)) =
          Function.const X (wedge 0 v) := by funext x; rw [sparseChainFamily_zero]; rfl
      rw [he]
      exact IsLocallyConstant.const _
    | succ k =>
      by_cases hs : Finset.univ.image v∈K.faces
      · exact sparseChainFamily_local_face Γ hΓ Q hK hn hR y₀ k v hs
      · have hz : ∀x,sparseChainFamily Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)=0 := by
          intro x
          simp only [sparseChainFamily,LinearMap.comp_apply,subdivision_wedge_succ,
            tupleSubdivision,dif_neg hs,map_zero]
        have he : (fun x => sparseChainFamily Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v)) =
            Function.const X (0 : Degree Y (k+1)) := funext hz
        rw [he]
        exact IsLocallyConstant.const _
  | zero =>
    have he : (fun x => sparseChainFamily Γ hΓ Q hK hn hR y₀ x k 0) =
        Function.const X (0 : Degree Y k) := funext (fun _ => map_zero _)
    rw [he]
    exact IsLocallyConstant.const _
  | add a b _ _ ha hb => simpa only [map_add] using ha.comp₂ hb (· + ·)
  | smul r a _ ha => simpa only [map_smul,Function.comp_def] using ha.comp (r • ·)
end BassTrace.Sparse
namespace BassTrace.PathChains
section
open Set Finset Oriented ChainHomotopy Paths Detector Sparse BarycentricChains
open scoped Classical Pointwise BassTrace.Detector
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
lemma tuple_connected {Y : Type*} (Γ : SimpleGraph Y) (n : ℕ) (v : Fin (n+1) → Y)
    (hstep : ∀i : Fin n,v i.castSucc=v i.succ ∨ Γ.Adj (v i.castSucc) (v i.succ)) :
    (Γ.induce (↑(Finset.univ.image v) : Set Y)).Connected := by
  let u (i : Fin (n+1)) : (↑(Finset.univ.image v) : Set Y) :=
    ⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  have hr (i : Fin (n+1)) : (Γ.induce (↑(Finset.univ.image v) : Set Y)).Reachable (u 0) (u i) := by
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i hi =>
      apply hi.trans
      rcases hstep i with he|ha
      · have he' : u i.castSucc=u i.succ := Subtype.ext he
        rw [he']
      · exact (show (Γ.induce (↑(Finset.univ.image v) : Set Y)).Adj (u i.castSucc) (u i.succ) from ha).reachable
  have : Nonempty (↑(Finset.univ.image v) : Set Y) := ⟨u 0⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp y.property
  have hx : u i=x := Subtype.ext hi
  have hy : u j=y := Subtype.ext hj
  rw [←hx,←hy]
  exact (hr i).symm.trans (hr j)
lemma path_tuple_connected (e : GroupMatrix (G := G) (ι := ι)) (g : G)
    (S : Finset G) (hS : ∀s∈S,s⁻¹∈S) (heS : support e⊆S) (n : ℕ)
    (q : Orbit g n) (hq : q∈(pathVector e g n).support) :
    ((supportGraph g S hS).induce (↑(Finset.univ.image (project g ∘ q.out)) : Set (Vertex g))).Connected := by
  apply tuple_connected
  intro i
  by_cases he : project g (q.out i.castSucc)=project g (q.out i.succ)
  · exact Or.inl he
  · apply Or.inr
    refine ⟨he,increment g n q.out i.castSucc,heS ?_,?_⟩
    · apply weight_ne_zero_support e g n q.out
      have hw : orbitWeight e g n q ≠ 0 := Finsupp.mem_support_iff.mp hq
      rw [←Quotient.out_eq q] at hw
      exact hw
    · rw [increment_castSucc]
      change project g (q.out i.castSucc * ((q.out i.castSucc)⁻¹*q.out i.succ))=project g (q.out i.succ)
      rw [mul_inv_cancel_left]
def topPaths (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) : Finset (Finset (Vertex g)) :=
  (((pathVector e g n).support).filter (fun q=>Function.Injective (project g ∘ q.out))).image
    (fun q=>Finset.univ.image (project g ∘ q.out))
lemma topPaths_mem (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (q : Orbit g n) (hq : q∈(pathVector e g n).support)
    (hi : Function.Injective (project g ∘ q.out)) :
    Finset.univ.image (project g ∘ q.out) ∈ topPaths e g n := by
  exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hi⟩,rfl⟩
def pathSupport (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    PreAbstractSimplicialComplex (Vertex g) := generatedComplex (H := ActingGroup g) (topPaths e g n)
lemma topPaths_card (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    {t : Finset (Vertex g)} (ht : t∈topPaths e g n) : t.card=n+1 := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hq).2,Finset.card_univ,Fintype.card_fin]
lemma pathSupport_pure (e : GroupMatrix (G := G) (ι := ι)) (g : G)
    (S : Finset G) (hS : ∀s∈S,s⁻¹∈S) (heS : support e⊆S) (n : ℕ) :
    ∀s∈(pathSupport e g n).faces,∃σ∈(pathSupport e g n).faces,s⊆σ ∧ σ.card=n+1 ∧
      ((supportGraph g S hS).induce (σ : Set (Vertex g))).Connected := by
  apply generatedComplex_pure
  · exact supportGraph_smul g S hS
  · intro t ht
    refine ⟨topPaths_card e g n ht,?_⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact path_tuple_connected e g S hS heS n q (Finset.mem_filter.mp hq).1
def liftPath (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) : Degree (Vertex g) (n+1) :=
  Finsupp.linearCombination ℂ (fun q : Orbit g n=>wedge (n+1) (project g ∘ q.out)) (pathVector e g n)
lemma liftPath_quotient (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    quotientMap g (n+1) (liftPath e g n)=pathChain e g n := by
  unfold liftPath pathChain
  rw [LinearMap.map_finsupp_linearCombination]
  congr 2
  funext q
  change quotientMap g (n+1) (wedge (n+1) (project g ∘ q.out))=pathProjection g n q
  rw [←pathProjection_mk,Quotient.out_eq]
lemma liftPath_mem (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) [LinearOrder (Vertex g)] :
    liftPath e g n∈(augmentedComplex (pathSupport e g n)).chains (n+1) := by
  classical
  unfold liftPath Finsupp.linearCombination
  simp only [Finsupp.lsum_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro q hq
  change (pathVector e g n) q • wedge (n+1) (project g ∘ q.out) ∈ _
  by_cases hi : Function.Injective (project g ∘ q.out)
  · apply Submodule.smul_mem
    apply Complex.wedge_mem
    apply Set.mem_insert_of_mem
    apply generatedComplex_top_mem (topPaths e g n)
    · convert topPaths_mem e g n q hq hi using 1
      congr 1
      exact Subsingleton.elim _ _
    · exact Finset.image_nonempty.mpr Finset.univ_nonempty
  · simp only [wedge_eq_zero_of_not_injective _ hi,smul_zero]
    exact Submodule.zero_mem _
end
open Oriented ChainHomotopy Paths Detector Sparse BarycentricChains
open scoped Classical BassTrace.Detector
variable {G : Type*} [Group G]
lemma projection_path_relations (g : G) [LinearOrder (Vertex g)]
    (K : Complex (Vertex g)) (hK : K.IsInvariant (H := ActingGroup g)) (n : ℕ)
    (x : Degree (Vertex g) n) (hx : x∈relations g n) :
    K.projection n x∈K.relations hK n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨c,z⟩,rfl⟩ := hx
    let h : ActingGroup g := QuotientGroup.mk c
    change K.projection n (relabel n (fun y=>h•y) z-z)∈K.relations hK n
    have hh : K.projection n (relabel n (fun y=>h•y) z-z)=
        (⟨relabel n (fun y=>h•y) (K.projection n z),K.relabel_mem hK n h (K.projection n z).property⟩ : K.chains n)-K.projection n z := by
      apply Subtype.ext
      simp only [map_sub,Submodule.coe_sub,K.projection_relabel hK]
    rw [hh]
    exact Submodule.subset_span ⟨(h,K.projection n z),rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
lemma internal_path_cycle {ι : Type*} [Fintype ι]
    (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e) (g : G) (m : ℕ)
    [LinearOrder (Vertex g)]
    (hInv : (augmentedComplex (pathSupport e g (2*(m+1)))).IsInvariant (H := ActingGroup g)) :
    (⟨d (2*(m+1)) (liftPath e g (2*(m+1))),
      (augmentedComplex (pathSupport e g (2*(m+1)))).d_mem _ (liftPath_mem e g _)⟩ :
      (augmentedComplex (pathSupport e g (2*(m+1)))).chains (2*(m+1)))∈
      (augmentedComplex (pathSupport e g (2*(m+1)))).relations hInv (2*(m+1)) := by
  let K := augmentedComplex (pathSupport e g (2*(m+1)))
  have hcycle : quotientD g (2*(m+1)) (pathChain e g (2*(m+1)))=0 := by
    have h0 : ∀ k, k = 2*m+2 → quotientD g k (pathChain e g k) = 0 := by rintro _ rfl; exact pathChain_even_cycle e he g m
    exact h0 _ (by ring)
  have hz : quotientMap g (2*(m+1)) (d (2*(m+1)) (liftPath e g (2*(m+1))))=0 := by
    rw [←quotientD_mk,liftPath_quotient]
    exact hcycle
  have hx := (Submodule.Quotient.mk_eq_zero _).mp hz
  have hp := projection_path_relations g K hInv (2*(m+1)) _ hx
  have hm := K.d_mem (2*(m+1)) (liftPath_mem e g _)
  convert hp using 1
  apply Subtype.ext
  exact (K.projection_self _ hm).symm
end BassTrace.PathChains
end
end OAI
end Mod_SparseChains

section Mod_AveragedChains
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.SubdivisionChains
open Set Finset
open scoped BassTrace.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental OrientedIncidence Sparse.OrbitForms
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y}
variable (P : MarkedPair (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K))
omit [LinearOrder (Y →₀ ℝ)] in
lemma originalHull_push (h : H) (s : Finset Y) :
    convexHull ℝ (simplexVertices (s.map (MulAction.toPerm h).toEmbedding) : Set (Y →₀ ℝ))=
      push h '' convexHull ℝ (simplexVertices s : Set (Y →₀ ℝ)) := by
  rw [simplexVertices_relabel]
  exact ((push h).toLinearMap.image_convexHull _).symm
omit [LinearOrder (Y →₀ ℝ)] in
lemma localFace_push (h : H) (x : X) (s : Finset Y) (F : Finset (Y →₀ ℝ))
    (hF : F∈(localTriangulation (P.T.val x) s).faces) :
    F.map (push h).toEmbedding∈
      (localTriangulation (P.T.val (h • x)) (s.map (MulAction.toPerm h).toEmbedding)).faces := by
  refine ⟨P.equivariant h x F hF.1,?_⟩
  rw [originalHull_push]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  exact ⟨q,hF.2 hq,rfl⟩
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
lemma map_push_inverse (h : H) (F : Finset (Y →₀ ℝ)) :
    (F.map (push h).toEmbedding).map (push h⁻¹).toEmbedding=F := by
  rw [Finset.map_map]
  have he : (push h).toEmbedding.trans (push h⁻¹).toEmbedding=Function.Embedding.refl (Y →₀ ℝ) :=
    Function.Embedding.ext (push_inv_push (Y := Y) h)
  rw [he,Finset.map_refl]
omit [LinearOrder Y] [LinearOrder (Y →₀ ℝ)] in
lemma map_action_inverse (h : H) (s : Finset Y) :
    (s.map (MulAction.toPerm h).toEmbedding).map (MulAction.toPerm h⁻¹).toEmbedding=s := by
  rw [Finset.map_map]
  have he : (MulAction.toPerm h).toEmbedding.trans (MulAction.toPerm h⁻¹).toEmbedding=
      Function.Embedding.refl Y := Function.Embedding.ext (fun y : Y => inv_smul_smul h y)
  rw [he,Finset.map_refl]
omit [LinearOrder (Y →₀ ℝ)] in
lemma local_faces_natural (h : H) (x : X) (s : Finset Y) (hs : s∈K.faces)
    (ht : s.map (MulAction.toPerm h).toEmbedding∈K.faces) (k : ℕ) :
    (faces (localTriangulation (P.T.val x) s) (localTriangulation_finite _ _ hs) k).map
      (simplexMap (push h).toEmbedding k)=
    faces (localTriangulation (P.T.val (h • x)) (s.map (MulAction.toPerm h).toEmbedding))
      (localTriangulation_finite _ _ ht) k := by
  ext F
  rw [Finset.mem_map,mem_faces]
  constructor
  · rintro ⟨E,hE,rfl⟩
    exact localFace_push P h x s E.val ((mem_faces _ _ _ E).mp hE)
  · intro hF
    refine ⟨⟨F.val.map (push h⁻¹).toEmbedding,by simp⟩,?_,?_⟩
    · rw [mem_faces]
      have hh := localFace_push P h⁻¹ (h • x) (s.map (MulAction.toPerm h).toEmbedding)
        F.val hF
      simpa only [map_action_inverse,inv_smul_smul] using hh
    · apply Subtype.ext
      change (F.val.map (push h⁻¹).toEmbedding).map (push h).toEmbedding=F.val
      simpa only [inv_inv] using map_push_inverse (Y := Y) h⁻¹ F.val
lemma subdivision_natural_face (h : H) (x : X) (k : ℕ) (v : Fin (k+1) → Y)
    (hs : Finset.univ.image v∈K.faces)
    (ht : (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding∈K.faces) :
    relabel (k+1) (push h) (subdivision (P.T.val x) (k+1) (wedge (k+1) v))=
      subdivision (P.T.val (h • x)) (k+1) (wedge (k+1) (fun i=>h • v i)) := by
  have himage : Finset.univ.image (fun i=>h • v i)=
      (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding := by
    simp only [Finset.map_eq_image,Finset.image_image,Function.comp_def,
      Equiv.coe_toEmbedding,MulAction.toPerm_apply]
  have htv : Finset.univ.image (fun i=>h • v i)∈K.faces := himage.symm ▸ ht
  rw [subdivision_wedge_face _ _ _ hs,subdivision_wedge_face _ _ _ htv]
  calc
    _ = chain ((faces (localTriangulation (P.T.val x) (Finset.univ.image v))
        (localTriangulation_finite _ _ hs) (k+1)).map (simplexMap (push h).toEmbedding (k+1)))
        (chart (fun i=>h • v i)) := by
      exact chain_relabel _ _ (chart (fun i=>h • v i)) (push h).toEmbedding (by
        intro p
        ext i
        change (push h p) (h • v i) = p (v i)
        rw [push_apply,inv_smul_smul])
    _ = _ := by
      congr 1
      simpa only [himage] using local_faces_natural P h x (Finset.univ.image v) hs ht (k+1)
end BassTrace.SubdivisionChains
namespace BassTrace.Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
open Oriented ChainHomotopy Fundamental BarycentricChains SubdivisionChains
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
omit [LinearOrder (Y →₀ ℝ)] [LinearOrder Y] in
lemma vertexMap_perm (h : H) (b : Y →₀ ℂ) :
    vertexMap (fun y=>h • y) b=Finsupp.domLCongr (R := ℂ) (MulAction.toPerm h) b := by
  ext y
  change Finsupp.mapDomain (MulAction.toPerm h) b y = _
  rw [Finsupp.mapDomain_equiv_apply]
  rfl
lemma sparseChainFamily_natural_face (h : H) (x : X) (k : ℕ) (v : Fin (k+1) → Y)
    (hs : Finset.univ.image v∈K.faces)
    (ht : (Finset.univ.image v).map (MulAction.toPerm h).toEmbedding∈K.faces) :
    relabel (k+1) (fun y=>h • y)
        (sparseChainFamily Γ hΓ Q hK hn hR y₀ x (k+1) (wedge (k+1) v))=
      sparseChainFamily Γ hΓ Q hK hn hR y₀ (h • x) (k+1)
        (wedge (k+1) (fun i=>h • v i)) := by
  unfold sparseChainFamily
  simp only [LinearMap.comp_apply]
  rw [←subdivision_natural_face (Q.pair 0) h x k v hs ht,subdivision_wedge_face _ _ _ hs]
  simp only [chain,map_sum]
  apply Finset.sum_congr rfl
  intro F hF
  simp only [map_smul,basis_eq_wedge,relabel_wedge]
  congr 1
  apply labelMap_natural_local _ _ _ _ F.val
  · intro t htF htn
    have htf : t∈((Q.pair 0).T.val x).complex.faces :=
      ((Q.pair 0).T.val x).complex.down_closed
        ((mem_faces _ _ _ F).mp hF).1 htF htn
    rw [vertexMap_perm]
    calc
      _ = faceWeight Γ hΓ Q hK hn hR y₀ (h • x)
          (t.map (OrbitForms.push h).toEmbedding) := by
        apply congrArg (faceWeight Γ hΓ Q hK hn hR y₀ (h • x))
        ext p
        simp only [Finset.mem_image,Finset.mem_map]
        rfl
      _ = _ := faceWeight_nat Γ hΓ Q hK hn hR y₀ h x ⟨t,htf⟩
  · exact fun i=>OrientedIncidence.vertices_mem F i
lemma sparseChainFamily_natural
    (hInv : (augmentedComplex K).IsInvariant (H := H))
    (h : H) (x : X) (k : ℕ) (c : Degree Y k)
    (hc : c∈(augmentedComplex K).chains k) :
    relabel k (fun y=>h • y) (sparseChainFamily Γ hΓ Q hK hn hR y₀ x k c)=
      sparseChainFamily Γ hΓ Q hK hn hR y₀ (h • x) k (relabel k (fun y=>h • y) c) := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨v,hv,rfl⟩:=hc
    cases k with
    | zero => rw [sparseChainFamily_zero,sparseChainFamily_zero]; rfl
    | succ k =>
      have hs : Finset.univ.image v∈K.faces := by
        rcases hv with hv | hv
        · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
        · exact hv
      rw [relabel_wedge]
      apply sparseChainFamily_natural_face Γ hΓ Q hK hn hR y₀ h x k v hs
      have ht := hInv h (Finset.univ.image v) (Set.mem_insert_of_mem ∅ hs)
      rcases ht with ht | ht
      · exact False.elim ((Finset.image_nonempty.mpr (Finset.image_nonempty.mpr
          Finset.univ_nonempty)).ne_empty ht)
      · convert ht using 1
        ext y
        simp only [Finset.mem_image,Finset.mem_map]
        rfl
  | zero => simp
  | add c d _ _ hc hd => simp only [map_add,hc,hd]
  | smul a c _ hc => simp only [map_smul,hc]
end BassTrace.Sparse
namespace BassTrace.FiniteAverage
open Set Finset MeasureTheory
open scoped Classical
variable {X V W Z : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
variable (μ : Measure X) [IsFiniteMeasure μ]
def locallyConstantLinearMap (F : X → V →ₗ[ℂ] W)
    (hF : ∀v,IsLocallyConstant (fun x=>F x v)) : V →ₗ[ℂ] W where
  toFun v := average μ (ofLocallyConstant _ (hF v))
  map_add' a b := by
    have he : ofLocallyConstant (fun x=>F x (a+b)) (hF (a+b)) =
        ofLocallyConstant (fun x=>F x a) (hF a)+ofLocallyConstant (fun x=>F x b) (hF b) := by
      ext x
      exact map_add (F x) a b
    rw [he,average_add]
  map_smul' r v := by
    let L : W →ₗ[ℝ] W := (r • (LinearMap.id : W →ₗ[ℂ] W)).restrictScalars ℝ
    have he : ofLocallyConstant (fun x=>F x (r • v)) (hF (r • v)) =
        (ofLocallyConstant (fun x=>F x v) (hF v)).map L := by
      ext x
      exact map_smul (F x) r v
    rw [he,average_map]
    rfl
lemma locallyConstantLinearMap_post (F : X → V →ₗ[ℂ] W)
    (hF : ∀v,IsLocallyConstant (fun x=>F x v)) (L : W →ₗ[ℂ] Z) (v : V) :
    L (locallyConstantLinearMap μ F hF v)=
      average μ ((ofLocallyConstant (fun x=>F x v) (hF v)).map L) :=
  (average_map μ (L.restrictScalars ℝ) _).symm
lemma locallyConstantLinearMap_const [IsProbabilityMeasure μ] (F : V →ₗ[ℂ] W) (v : V) :
    locallyConstantLinearMap μ (fun _=>F) (fun v=>IsLocallyConstant.const (F v)) v=F v := by
  change average μ (ofLocallyConstant _ _)=F v
  have he : ofLocallyConstant (fun _ : X=>F v) (IsLocallyConstant.const (F v)) =
      SimpleFunc.const X (F v) := by ext; rfl
  rw [he,average_const]
end BassTrace.FiniteAverage
namespace BassTrace.Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
open Oriented ChainHomotopy Fundamental BarycentricChains SubdivisionChains FiniteAverage
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
  [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
variable (μ : Measure X) [IsProbabilityMeasure μ]
def averagedSparseChain (k : ℕ) : Degree Y k →ₗ[ℂ] Degree Y k :=
  locallyConstantLinearMap μ (fun x=>sparseChainFamily Γ hΓ Q hK hn hR y₀ x k)
    (sparseChainFamily_local Γ hΓ Q hK hn hR y₀ k)
lemma averagedSparseChain_zero (c : Degree Y 0) :
    averagedSparseChain Γ hΓ Q hK hn hR y₀ μ 0 c=c := by
  unfold averagedSparseChain
  simp_rw [sparseChainFamily_zero]
  exact locallyConstantLinearMap_const μ LinearMap.id c
lemma averagedSparseChain_chain (k : ℕ) (c : Degree Y (k+1))
    (hc : c∈(augmentedComplex K).chains (k+1)) :
    d k (averagedSparseChain Γ hΓ Q hK hn hR y₀ μ (k+1) c)=
      averagedSparseChain Γ hΓ Q hK hn hR y₀ μ k (d k c) := by
  unfold averagedSparseChain
  rw [locallyConstantLinearMap_post]
  apply congrArg (FiniteAverage.average μ)
  apply SimpleFunc.ext
  intro x
  exact sparseChainFamily_chain Γ hΓ Q hK hn hR y₀ x k c hc
lemma averagedSparseChain_natural
    (hInv : (augmentedComplex K).IsInvariant (H := H))
    (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
    (h : H) (k : ℕ) (c : Degree Y k) (hc : c∈(augmentedComplex K).chains k) :
    relabel k (fun y=>h • y) (averagedSparseChain Γ hΓ Q hK hn hR y₀ μ k c)=
      averagedSparseChain Γ hΓ Q hK hn hR y₀ μ k (relabel k (fun y=>h • y) c) := by
  unfold averagedSparseChain
  rw [locallyConstantLinearMap_post]
  let f := ofLocallyConstant
    (fun x=>sparseChainFamily Γ hΓ Q hK hn hR y₀ x k (relabel k (fun y=>h • y) c))
    (sparseChainFamily_local Γ hΓ Q hK hn hR y₀ k _)
  change FiniteAverage.average μ _=FiniteAverage.average μ f
  rw [←average_precomp μ μ (fun x : X=>h • x) (hμ h)
    (MulAction.bijective h).surjective f]
  apply congrArg (FiniteAverage.average μ)
  apply SimpleFunc.ext
  intro x
  exact sparseChainFamily_natural Γ hΓ Q hK hn hR y₀ hInv h x k c hc
lemma averagedSparseChain_comparison
    (hInv : (augmentedComplex K).IsInvariant (H := H))
    (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
    (k : ℕ) (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ)
    (hψ : ∀(h : H) c,ψ (relabel (k+1) (fun y=>h • y) c)=ψ c)
    (hψd : ∀c,ψ (d (k+1) c)=0)
    (c : (augmentedComplex K).chains (k+1))
    (hc : (⟨d k c,(augmentedComplex K).d_mem k c.property⟩ :
      (augmentedComplex K).chains k)∈(augmentedComplex K).relations hInv k) :
    ψ (averagedSparseChain Γ hΓ Q hK hn hR y₀ μ (k+1) c)=ψ c := by
  refine source_coinvariant_comparison (augmentedComplex K) hInv
    (fun k=>(averagedSparseChain Γ hΓ Q hK hn hR y₀ μ k).comp
      ((augmentedComplex K).chains k).subtype)
    (fun c=>averagedSparseChain_zero Γ hΓ Q hK hn hR y₀ μ c)
    (fun k c=>averagedSparseChain_chain Γ hΓ Q hK hn hR y₀ μ k c c.property)
    (fun k h c=>averagedSparseChain_natural Γ hΓ Q hK hn hR y₀ μ hInv hμ h k c c.property)
    k ψ hψ hψd c hc
end BassTrace.Sparse
end
end OAI
end Mod_AveragedChains

section Mod_BarycentricBounds
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.BarycentricChains
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy OrientedIncidence
variable {V Y : Type*} [LinearOrder V]
lemma cone_square (k : ℕ) (b : Y →₀ ℂ) (c : Degree Y k) :
    cone (k+1) b (cone k b c)=0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ι ℂ b * (ExteriorAlgebra.ι ℂ b * (c : Chains.Algebra Y))=0
  rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
lemma vertices_image {k : ℕ} (s : Set.powersetCard V k) :
    Finset.univ.image (vertices s)=s.val := by
  apply Finset.coe_injective
  simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using vertices_range s
lemma labelMap_basis_recursion (b : Finset V → Y →₀ ℂ) (k : ℕ)
    (s : Set.powersetCard V (k+1)) :
    labelMap b (k+1) (basis (k+1) s)=
      cone k (b s.val) (∑i : Fin (k+1),(-1:ℂ)^i.val • labelMap b k (basis k (eraseFace s i))) := by
  rw [basis_eq_wedge,labelMap_wedge_succ,vertices_image,←basis_eq_wedge,
    boundary_basis,map_sum]
  simp only [map_smul]
def filteredLabel (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ) :
    ∀k,Set.powersetCard V (k+1) → Degree Y (k+1)
  | 0,s => if ℓ s.val=0 then labelMap b 1 (basis 1 s) else 0
  | k+1,s => if ℓ s.val=k+1 then cone (k+1) (b s.val)
      (∑i : Fin (k+2),(-1:ℂ)^i.val • filteredLabel b ℓ k (eraseFace s i)) else 0
def filteredCount (ℓ : Finset V → ℕ) : ∀k,Set.powersetCard V (k+1) → ℕ
  | 0,s => if ℓ s.val=0 then 1 else 0
  | k+1,s => if ℓ s.val=k+1 then ∑i : Fin (k+2),filteredCount ℓ k (eraseFace s i) else 0
lemma labelMap_eq_filtered (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ)
    (P : Set (Finset V))
    (hP : ∀s∈P,∀t⊆s,t.Nonempty→t∈P)
    (hcard : ∀s∈P,s.card≤ℓ s+1)
    (hmono : ∀s∈P,∀t∈P,t⊆s→ℓ t≤ℓ s)
    (heq : ∀s∈P,∀t∈P,t⊆s→ℓ t=ℓ s→b t=b s)
    (k : ℕ) (s : Set.powersetCard V (k+1)) (hs : s.val∈P) (hℓ : ℓ s.val=k) :
    labelMap b (k+1) (basis (k+1) s)=filteredLabel b ℓ k s := by
  induction k with
  | zero => simp only [filteredLabel,hℓ,ite_true]
  | succ k ih =>
    rw [filteredLabel,if_pos hℓ,labelMap_basis_recursion,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    congr 1
    have hsub : (eraseFace s i).val⊆s.val := Finset.erase_subset _ _
    have hE : (eraseFace s i).val∈P := hP s.val hs _ hsub
      (Finset.card_pos.mp (by rw [(eraseFace s i).property]; omega))
    have hlow := hcard _ hE
    rw [(eraseFace s i).property] at hlow
    have hhigh := hmono s.val hs _ hE hsub
    rw [hℓ] at hhigh
    by_cases he : ℓ (eraseFace s i).val=k
    · rw [ih (eraseFace s i) hE he]
    · have he' : ℓ (eraseFace s i).val=k+1 := by omega
      have hb := heq s.val hs _ hE hsub (he'.trans hℓ.symm)
      rw [labelMap_basis_recursion,hb,cone_square]
      cases k <;> simp only [filteredLabel,if_neg he,map_zero]
end
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy OrientedIncidence
variable {V : Type*} [LinearOrder V]
lemma eraseFace_injective {k : ℕ} (s : Set.powersetCard V (k+1)) :
    Function.Injective (eraseFace s) := by
  intro i j he
  apply (vertices s).injective
  exact (Finset.erase_inj s.val (vertices_mem s i)).mp (congrArg Subtype.val he)
lemma filteredCount_eq_zero (ℓ : Finset V → ℕ) (k : ℕ)
    (s : Set.powersetCard V (k+1)) (hs : ℓ s.val≠k) : filteredCount ℓ k s=0 := by
  cases k <;> simp only [filteredCount,if_neg hs]
lemma filteredCount_pos_level (ℓ : Finset V → ℕ) (k : ℕ)
    (s : Set.powersetCard V (k+1)) (hs : 0<filteredCount ℓ k s) : ℓ s.val=k := by
  by_contra h
  rw [filteredCount_eq_zero ℓ k s h] at hs
  exact Nat.lt_irrefl 0 hs
lemma sum_facets_fiberwise (k : ℕ) (A : Finset (Set.powersetCard V (k+2)))
    (B : Finset (Set.powersetCard V (k+1)))
    (hAB : ∀s∈A,∀i,eraseFace s i∈B) (w : Set.powersetCard V (k+1) → ℕ) :
    ∑s∈A,∑i : Fin (k+2),w (eraseFace s i)=
      ∑t∈B,(incidencePairs A t).card*w t := by
  rw [←Finset.sum_product A Finset.univ (fun p=>w (eraseFace p.1 p.2))]
  symm
  calc
    _ = ∑t∈B,∑p∈incidencePairs A t,w (eraseFace p.1 p.2) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [←Finset.sum_const_nat (s := incidencePairs A t)
        (f := fun p=>w (eraseFace p.1 p.2)) (fun p hp=>congrArg w (Finset.mem_filter.mp hp).2)]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun p hp=>hAB p.1 (Finset.mem_product.mp hp).1 p.2) _
lemma incidencePairs_card_le (k : ℕ) (A : Finset (Set.powersetCard V (k+2)))
    (t : Set.powersetCard V (k+1)) :
    (incidencePairs A t).card≤(A.filter (fun s=>t.val⊆s.val)).card := by
  apply Finset.card_le_card_of_injOn (fun p=>p.1)
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1,?_⟩
    rw [←he]
    exact Finset.erase_subset _ _
  · intro p hp q hq he
    apply Prod.ext he
    obtain ⟨_,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hq⟩ := Finset.mem_filter.mp hq
    apply eraseFace_injective q.1
    simpa only [he] using hp.trans hq.symm
lemma filteredCount_sum_step (ℓ : Finset V → ℕ) (k : ℕ)
    (A : Finset (Set.powersetCard V (k+2))) (B : Finset (Set.powersetCard V (k+1)))
    (hAB : ∀s∈A,∀i,eraseFace s i∈B)
    (hbranch : ∀t∈B,0<filteredCount ℓ k t →
      ((A.filter (fun s=>ℓ s.val=k+1)).filter (fun s=>t.val⊆s.val)).card≤2) :
    ∑s∈A,filteredCount ℓ (k+1) s≤2*∑t∈B,filteredCount ℓ k t := by
  have he : (∑s∈A,filteredCount ℓ (k+1) s)=
      ∑s∈A.filter (fun s=>ℓ s.val=k+1),∑i : Fin (k+2),filteredCount ℓ k (eraseFace s i) := by
    simp only [filteredCount,Finset.sum_filter]
  rw [he,sum_facets_fiberwise k _ B (fun s hs=>hAB s (Finset.mem_filter.mp hs).1),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  by_cases hw : 0<filteredCount ℓ k t
  · exact Nat.mul_le_mul_right _ ((incidencePairs_card_le k _ t).trans (hbranch t ht hw))
  · have hz : filteredCount ℓ k t=0 := by omega
    simp only [hz,mul_zero,le_refl]
end
section
open Set Finset
open scoped Classical
open OrientedIncidence Fundamental Sparse
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
namespace ActualFlags
variable (Q : Cuts.PointFiltration K n)
def level (s : Finset V) : ℕ := if hs : s∈(Q.T 0).faces then Q.faceLevel ⟨s,hs⟩ else 0
omit [LinearOrder V] in
lemma level_face (s : Finset V) (hs : s∈(Q.T 0).faces) :
    level Q s=Q.faceLevel ⟨s,hs⟩ := dif_pos hs
lemma count_pos_zero (k : ℕ) (s : Set.powersetCard V (k+1))
    (hs : s.val∈(Q.T 0).faces) (hp : 0<filteredCount (level Q) k s) :
    ∃z∈s.val,z∈Q.Z 0 := by
  induction k with
  | zero =>
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp s.property
    have hl := filteredCount_pos_level (level Q) 0 s hp
    rw [level_face Q s.val hs] at hl
    have hm := Q.mean_mem_faceLevel ⟨s.val,hs⟩
    rw [hl,hz] at hm
    simp only [Cuts.vertexMean,Finset.card_singleton,Nat.cast_one,inv_one,Finset.sum_singleton,one_smul] at hm
    exact ⟨z,hz.symm ▸ Finset.mem_singleton_self z,hm⟩
  | succ k ih =>
    rw [filteredCount] at hp
    split_ifs at hp with hl
    · obtain ⟨i,_,hi⟩ := Finset.sum_pos_iff.mp hp
      have hE : (eraseFace s i).val∈(Q.T 0).faces :=
        (Q.T 0).down_closed hs (Finset.erase_subset _ _)
          (Finset.card_pos.mp (by rw [(eraseFace s i).property]; omega))
      obtain ⟨z,hz,hZ⟩ := ih (eraseFace s i) hE hi
      exact ⟨z,Finset.erase_subset _ _ hz,hZ⟩
    · omega
lemma localFaces_erase (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
    (k : ℕ) (s : Set.powersetCard V (k+2)) (hs : s∈faces L hL (k+2)) (i : Fin (k+2)) :
    eraseFace s i∈faces L hL (k+1) := by
  rw [mem_faces] at hs ⊢
  exact L.down_closed hs (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by rw [(eraseFace s i).property]; omega))
lemma count_sum_step (hK : ∀s∈K.faces,s.card≤n+1)
    (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
    (hLT : L.faces⊆(Q.T 0).faces) (k : ℕ) (hk : k<n) :
    ∑s∈faces L hL (k+2),filteredCount (level Q) (k+1) s≤
      2*∑t∈faces L hL (k+1),filteredCount (level Q) k t := by
  apply filteredCount_sum_step (level Q) k _ _ (localFaces_erase L hL k)
  intro t ht hp
  obtain ⟨z,hzt,hz⟩ := count_pos_zero Q k t (hLT ((mem_faces L hL _ t).mp ht)) hp
  let B := ((faces L hL (k+2)).filter (fun s=>level Q s.val=k+1)).filter (fun s=>t.val⊆s.val)
  have hh : (B.image Subtype.val).card≤2 := by
    apply Q.flagged_cofaces_card_le_two hK hk hz t.property hzt
    intro E hE
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hs,hsub⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hs
    have hsf := hLT ((mem_faces L hL _ s).mp hs)
    refine ⟨hsf,s.property,?_,hsub⟩
    rw [level_face Q s.val hsf] at hl
    exact (Q.hull_mem_iff_level_le ⟨s.val,hsf⟩ (show k+1≤n by omega)).mpr hl.le
  simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using hh
lemma count_sum_bound (hK : ∀s∈K.faces,s.card≤n+1)
    (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
    (hLT : L.faces⊆(Q.T 0).faces) (k : ℕ) (hk : k≤n) :
    ∑s∈faces L hL (k+1),filteredCount (level Q) k s≤
      2^k * ((faces L hL 1).filter (fun s=>level Q s.val=0)).card := by
  induction k with
  | zero => simp [filteredCount]
  | succ k ih =>
    calc
      _ ≤ 2*∑s∈faces L hL (k+1),filteredCount (level Q) k s :=
        count_sum_step Q hK L hL hLT k (by omega)
      _ ≤ 2*(2^k * _) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = _ := by rw [pow_succ]; ac_rfl
end ActualFlags
end
section
open Set Finset
open scoped Classical
open Oriented ChainHomotopy OrientedIncidence Sparse
variable {V Y : Type*} [LinearOrder V]
def coneLeft (k : ℕ) (c : Degree Y k) : (Y →₀ ℂ) →ₗ[ℂ] Degree Y (k+1) where
  toFun b:=cone k b c
  map_add' a b:=by ext; simp only [cone_coe,map_add,add_mul,Submodule.coe_add]
  map_smul' r b:=by ext; simp only [cone_coe,map_smul,smul_mul_assoc,Submodule.coe_smul,RingHom.id_apply]
lemma cone_single_wedge (k : ℕ) (y : Y) (v : Fin k → Y) :
    cone k (Finsupp.single y 1) (wedge k v)=wedge (k+1) (Fin.cons y v) := by
  apply Subtype.ext
  simp only [cone_coe,wedge,exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_succ_apply,
    Fin.cons_zero,Matrix.vecTail,Function.comp_def,Fin.cons_succ]
lemma cone_uniform_wedge (k : ℕ) (s : Finset Y) (v : Fin k → Y) :
    cone k (uniformVector s) (wedge k v)=
      ∑y∈s,(s.card : ℂ)⁻¹ • wedge (k+1) (Fin.cons y v) := by
  change coneLeft k (wedge k v) (uniformVector s)=_
  rw [uniformVector,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  have he : Finsupp.single y (s.card : ℂ)⁻¹=(s.card : ℂ)⁻¹ • Finsupp.single y 1 := by simp
  rw [he,map_smul]
  exact congrArg ((s.card : ℂ)⁻¹ • ·) (cone_single_wedge k y v)
lemma norm_uniform_cone_wedge (k : ℕ) (W s : Finset Y) (hs : s.Nonempty) (hsW : s⊆W)
    (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ) (M : ℝ)
    (hM : ∀v : Fin (k+1) → Y,(∀i,v i∈W)→‖ψ (wedge (k+1) v)‖≤M)
    (v : Fin k → Y) (hv : ∀i,v i∈W) :
    ‖ψ (cone k (uniformVector s) (wedge k v))‖≤M := by
  rw [cone_uniform_wedge,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑_y∈s,(s.card : ℝ)⁻¹*M := by
      apply Finset.sum_le_sum
      intro y hy
      rw [map_smul,norm_smul,norm_inv,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left (hM (Fin.cons y v) ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
      intro i
      exact Fin.cases (hsW hy) hv i
    _ = M := by
      rw [Finset.sum_const, nsmul_eq_mul, ←mul_assoc, mul_inv_cancel₀,one_mul]
      exact_mod_cast hs.card_pos.ne'
lemma filteredLabel_norm (b : Finset V → Y →₀ ℂ) (ℓ : Finset V → ℕ)
    (P : Set (Finset V)) (hP : ∀s∈P,∀t⊆s,t.Nonempty→t∈P)
    (W : Finset Y)
    (hb : ∀s∈P,∃t : Finset Y,t.Nonempty ∧ t⊆W ∧ b s=uniformVector t)
    (M : ℝ) (_hM0 : 0≤M)
    (k : ℕ) (s : Set.powersetCard V (k+1)) (hs : s.val∈P)
    (ψ : Degree Y (k+1) →ₗ[ℂ] ℂ)
    (hM : ∀v : Fin (k+1) → Y,(∀i,v i∈W)→‖ψ (wedge (k+1) v)‖≤M) :
    ‖ψ (filteredLabel b ℓ k s)‖≤M*(filteredCount ℓ k s : ℝ) := by
  induction k with
  | zero =>
    rw [filteredLabel,filteredCount]
    split_ifs with he
    · obtain ⟨t,ht,htW,hsb⟩:=hb s.val hs
      rw [labelMap_basis_recursion,Fin.sum_univ_one]
      simp only [Fin.val_zero,pow_zero,one_smul]
      rw [basis_eq_wedge,
        labelMap_wedge_zero,hsb,Nat.cast_one,mul_one]
      exact norm_uniform_cone_wedge 0 W t ht htW ψ M hM _ (fun i=>Fin.elim0 i)
    · simp only [map_zero,norm_zero,Nat.cast_zero,mul_zero,le_refl]
  | succ k ih =>
    rw [filteredLabel,filteredCount]
    split_ifs with he
    · obtain ⟨t,ht,htW,hsb⟩:=hb s.val hs
      rw [map_sum,map_sum,Nat.cast_sum,Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,map_smul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      apply ih (eraseFace s i)
        (hP s.val hs _ (Finset.erase_subset _ _)
          (Finset.card_pos.mp (by rw [(eraseFace s i).property]; omega)))
        (ψ.comp (cone (k+1) (b s.val)))
      intro v hv
      change ‖ψ (cone (k+1) (b s.val) (wedge (k+1) v))‖≤M
      rw [hsb]
      exact norm_uniform_cone_wedge (k+1) W t ht htW ψ M hM v hv
    · simpa only [map_zero,norm_zero,Nat.cast_zero,mul_zero] using (le_refl (0:ℝ))
end
open Set Finset
open scoped Classical
open Oriented ChainHomotopy OrientedIncidence Sparse Fundamental
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
lemma norm_sign_complex_le (r : ℝ) : ‖(Real.sign r : ℂ)‖≤1 := by
  rcases Real.sign_apply_eq r with h|h|h <;> simp [h]
lemma labeled_chain_bound (Q : Cuts.PointFiltration K n)
    (hK : ∀s∈K.faces,s.card≤n+1)
    (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
    (hLT : L.faces⊆(Q.T 0).faces)
    (b : Finset V → Y →₀ ℂ)
    (heq : ∀s∈L.faces,∀t∈L.faces,t⊆s→
      ActualFlags.level Q t=ActualFlags.level Q s→b t=b s)
    (W : Finset Y) (hb : ∀s∈L.faces,∃t : Finset Y,t.Nonempty ∧ t⊆W ∧ b s=uniformVector t)
    (p : V → (Fin (n+1) → ℝ))
    (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
    (hM : ∀v : Fin (n+1) → Y,(∀i,v i∈W)→‖ψ (wedge (n+1) v)‖≤M) :
    ‖ψ (labelMap b (n+1) (chain (faces L hL (n+1)) p))‖≤
      M*(2^n * ((faces L hL 1).filter (fun s=>ActualFlags.level Q s.val=0)).card : ℕ) := by
  have hcard s (hs : s∈L.faces) : s.card≤ActualFlags.level Q s+1 := by
    rw [ActualFlags.level_face Q s (hLT hs)]
    exact Q.final_face_card_le_level hK ⟨s,hLT hs⟩
  have hmono s (hs : s∈L.faces) t (ht : t∈L.faces) (hts : t⊆s) :
      ActualFlags.level Q t≤ActualFlags.level Q s := by
    rw [ActualFlags.level_face Q t (hLT ht),ActualFlags.level_face Q s (hLT hs)]
    exact Q.faceLevel_mono ⟨t,hLT ht⟩ ⟨s,hLT hs⟩ hts
  calc
    _ ≤ ∑s∈faces L hL (n+1),‖ψ ((labelMap b (n+1))
        ((Real.sign (Matrix.det (fun i=>p (vertices s i))) : ℂ) • basis (n+1) s))‖ := by
      rw [chain,map_sum,map_sum]
      exact norm_sum_le _ _
    _ ≤ ∑s∈faces L hL (n+1),M*(filteredCount (ActualFlags.level Q) n s : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      have hsf := (mem_faces L hL _ s).mp hs
      have hl : ActualFlags.level Q s.val=n := by
        have hlow := hcard s.val hsf
        rw [s.property] at hlow
        have hhigh := Q.faceLevel_le ⟨s.val,hLT hsf⟩
        rw [←ActualFlags.level_face Q s.val (hLT hsf)] at hhigh
        omega
      rw [map_smul,map_smul,norm_smul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (norm_sign_complex_le _)).trans
      rw [labelMap_eq_filtered b (ActualFlags.level Q) L.faces
        (fun s hs t hts ht=>L.down_closed hs hts ht) hcard hmono heq n s hsf hl]
      exact filteredLabel_norm b (ActualFlags.level Q) L.faces
        (fun s hs t hts ht=>L.down_closed hs hts ht) W hb M hM0 n s hsf ψ hM
    _ = M*((∑s∈faces L hL (n+1),filteredCount (ActualFlags.level Q) n s : ℕ):ℝ) := by
      rw [Nat.cast_sum,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast ActualFlags.count_sum_bound Q hK L hL hLT n le_rfl) hM0
end BassTrace.BarycentricChains
namespace BassTrace.BarycentricChains.ActualFlags
open Set Finset MeasureTheory
open scoped Classical
open Sparse Fundamental
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ}
lemma singleton_mean (s : Set.powersetCard V 1) : s.val={Cuts.vertexMean s.val} := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp s.property
  simp only [hz,Cuts.vertexMean,Finset.card_singleton,Nat.cast_one,inv_one,Finset.sum_singleton,one_smul]
lemma zeroFaces_card_le (Q : Cuts.PointFiltration K n)
    (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
    (hLT : L.faces⊆(Q.T 0).faces) (S : Set V) (hLS : L.space⊆S)
    (hfin : (Q.Z 0∩S).Finite) :
    ((faces L hL 1).filter (fun s=>level Q s.val=0)).card≤hfin.toFinset.card := by
  apply Finset.card_le_card_of_injOn (fun s=>Cuts.vertexMean s.val)
  · intro s hs
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hs
    have hsf := (mem_faces L hL _ s).mp hs
    change Cuts.vertexMean s.val∈hfin.toFinset
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_,hLS (L.convexHull_subset_space hsf
      (Cuts.vertexMean_mem_convexHull (L.nonempty_of_mem_faces hsf)))⟩
    rw [level_face Q s.val (hLT hsf)] at hl
    exact hl ▸ Q.mean_mem_faceLevel ⟨s.val,hLT hsf⟩
  · intro s _ t _ he
    apply Subtype.ext
    dsimp only at he
    rw [singleton_mean s,singleton_mean t,he]
lemma zeroFaces_real_le_count [MeasurableSpace V] [MeasurableSingletonClass V]
    (Q : Cuts.PointFiltration K n)
    (L : Geometry.SimplicialComplex ℝ V) (hL : L.faces.Finite)
    (hLT : L.faces⊆(Q.T 0).faces) (S : Set V) (hLS : L.space⊆S)
    (hfin : (Q.Z 0∩S).Finite) :
    (((faces L hL 1).filter (fun s=>level Q s.val=0)).card : ℝ)≤
      (Measure.count (Q.Z 0∩S)).toReal := by
  rw [Measure.count_apply_finite _ hfin,ENNReal.toReal_natCast]
  exact_mod_cast zeroFaces_card_le Q L hL hLT S hLS hfin
end BassTrace.BarycentricChains.ActualFlags
end
end OAI
end Mod_BarycentricBounds

section Mod_SparseBounds
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.Sparse
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
open Oriented ChainHomotopy Fundamental BarycentricChains SubdivisionChains
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
lemma sparseChainFamily_bound (x : X) (v : Fin (n+1) → Y)
    (hs : Finset.univ.image v∈K.faces) (hv : Function.Injective v)
    (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
    (hM : ∀w : Fin (n+1) → Y,(∀i,w i∈GraphGeometry.labelWindow Γ n R (Finset.univ.image v))→
      ‖ψ (wedge (n+1) w)‖≤M) :
    ‖ψ (sparseChainFamily Γ hΓ Q hK hn hR y₀ x (n+1) (wedge (n+1) v))‖≤
      M*(2^n : ℕ)*(Measure.count ((Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal := by
  let s := Finset.univ.image v
  let L := localTriangulation ((Q.pair 0).T.val x) s
  have hfin : L.faces.Finite := localTriangulation_finite ((Q.pair 0).T.val x) s hs
  have hLT : L.faces⊆((Q.point x).T 0).faces := fun _ h=>h.1
  have hd : ∀s∈K.faces,s.card≤n+1 := by
    intro s hs
    obtain ⟨t,_,hst,hc,_⟩ := hK s hs
    exact (Finset.card_le_card hst).trans_eq hc
  have hdim : ∀s∈(Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces,s.card≤n+1 := by
    rintro _ ⟨s,hs,rfl⟩
    exact Finset.card_image_le.trans (hd s hs)
  have hLspace := localTriangulation_space ((Q.pair 0).T.val x) s hs
  have hsc : s.card=n+1 := by rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  have hzero := zero_inter_simplex_finite Q hd ⟨s,hs,hsc⟩ x
  have hbound := labeled_chain_bound (Q.point x) hdim L hfin hLT
    (faceWeight Γ hΓ Q hK hn hR y₀ x) (fun s hs t ht hts he=>by
      rw [ActualFlags.level_face (Q.point x) t (hLT ht),
        ActualFlags.level_face (Q.point x) s (hLT hs)] at he
      exact faceWeight_nested_equal_level Γ hΓ Q hK hn hR y₀ x
        ⟨t,hLT ht⟩ ⟨s,hLT hs⟩ hts he)
    (GraphGeometry.labelWindow Γ n R s) (fun F hF=>by
      refine ⟨componentVertices Γ hΓ Q hK hn hR x ⟨F,hLT hF⟩,
        componentVertices_nonempty Γ hΓ Q hK hn hR x _,?_,?_⟩
      · intro y hy
        exact componentSupport_subset Γ hΓ Q hK hn hR x ⟨F,hLT hF⟩ s
          ((convexHull_min hF.2 (convex_convexHull ℝ _))
            (Cuts.vertexMean_mem_convexHull (L.nonempty_of_mem_faces hF)))
          ((mem_componentVertices Γ hΓ Q hK hn hR x _ y).mp hy)
      · exact faceWeight_face Γ hΓ Q hK hn hR y₀ x ⟨F,hLT hF⟩)
    (chart v) ψ M hM0 hM
  change ‖ψ (labelMap _ (n+1) (subdivision _ (n+1) (wedge (n+1) v)))‖≤_
  rw [subdivision_wedge_succ,tupleSubdivision,dif_pos hs]
  apply hbound.trans
  rw [Nat.cast_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_left
    (ActualFlags.zeroFaces_real_le_count (Q.point x) L hfin hLT _ hLspace.subset hzero)
    (mul_nonneg hM0 (Nat.cast_nonneg _))
end
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
open Oriented ChainHomotopy Fundamental BarycentricChains SubdivisionChains
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
  [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
  (GraphGeometry.realizationDistance Γ hΓ K n) R n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
variable (μ : Measure X) [IsProbabilityMeasure μ]
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
lemma averagedSparseChain_bound (v : Fin (n+1) → Y)
    (hs : Finset.univ.image v∈K.faces) (hv : Function.Injective v)
    (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (M : ℝ) (hM0 : 0≤M)
    (hM : ∀w : Fin (n+1) → Y,(∀i,w i∈GraphGeometry.labelWindow Γ n R (Finset.univ.image v))→
      ‖ψ (wedge (n+1) w)‖≤M) :
    ‖ψ (averagedSparseChain Γ hΓ Q hK hn hR y₀ μ (n+1) (wedge (n+1) v))‖≤
      M*(2^n : ℕ)*(∫x,(Measure.count ((Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal ∂μ) := by
  unfold averagedSparseChain
  rw [FiniteAverage.locallyConstantLinearMap_post]
  apply (FiniteAverage.norm_average_le_integral_norm μ _).trans
  have hZ : IsLocallyConstant (fun x=>(Measure.count ((Q.pair 0).P.val x∩
      convexHull ℝ (simplexVertices (Finset.univ.image v) : Set (Y →₀ ℝ)))).toReal) :=
    ((Q.pair 0).P.localConstancy_inter (simplexVertices (Finset.univ.image v))
      ⟨_,hs,rfl⟩ _ subset_rfl).comp (fun A=>(Measure.count A).toReal)
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono
  · exact SimpleFunc.integrable_of_isFiniteMeasure _ |>.norm
  · exact (FiniteAverage.ofLocallyConstant _ hZ).integrable_of_isFiniteMeasure.const_mul _
  · intro x
    exact sparseChainFamily_bound Γ hΓ Q hK hn hR y₀ x v hs hv ψ M hM0 hM
end BassTrace.Sparse
namespace BassTrace.BarycentricChains
open Set Finset
open scoped Classical
open Oriented ChainHomotopy
lemma finite_norm_bound {I : Type*} [Finite I] (f : I → ℂ) :
    ∃M : ℝ,0≤M ∧ ∀i,‖f i‖≤M := by
  let _ := Fintype.ofFinite I
  refine ⟨∑i,‖f i‖,Finset.sum_nonneg (fun _ _=>norm_nonneg _),?_⟩
  intro i
  exact Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ i)
lemma exists_finite_wedge_bound {Y : Type*} (k : ℕ) (W : Finset Y)
    (ψ : Degree Y k →ₗ[ℂ] ℂ) :
    ∃M : ℝ,0≤M ∧ ∀v : Fin k → Y,(∀i,v i∈W)→‖ψ (wedge k v)‖≤M := by
  let f : (Fin k → {y // y∈W}) → ℂ := fun v=>ψ (wedge k (fun i=>(v i).val))
  obtain ⟨M,hM,h⟩ := finite_norm_bound f
  refine ⟨M,hM,?_⟩
  intro v hv
  exact h (fun i=>⟨v i,hv i⟩)
end BassTrace.BarycentricChains
namespace BassTrace.Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
open Oriented ChainHomotopy Fundamental BarycentricChains SubdivisionChains GraphGeometry
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
  [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
variable (hn : 0<n) (hR : 0≤R) (y₀ : Y)
variable (μ : Measure X) [IsProbabilityMeasure μ]
local instance : MeasurableSpace (Y →₀ ℝ) := borel (Y →₀ ℝ)
local instance : BorelSpace (Y →₀ ℝ) := ⟨rfl⟩
lemma exists_chain_bound (C : SourceTop K n → ℝ) (hC : ∀σ,0≤C σ)
    (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ) (c : Degree Y (n+1))
    (hc : c∈(augmentedComplex K).chains (n+1)) :
    ∃B : ℝ,0≤B ∧ ∀ε : ℝ,0<ε →
      ∀Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
        (realizationDistance Γ hΓ K n) R n,
      (∀σ : SourceTop K n,(∫x,(Measure.count ((Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε) →
      ‖ψ (averagedSparseChain Γ hΓ Q hK hn hR y₀ μ (n+1) c)‖≤B*ε := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨v,hv,rfl⟩ := hc
    by_cases hinj : Function.Injective v
    · have hs : Finset.univ.image v∈K.faces := by
        rcases hv with hv|hv
        · exact False.elim ((Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty hv)
        · exact hv
      have hsc : (Finset.univ.image v).card=n+1 := by
        rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
      let σ : SourceTop K n := ⟨Finset.univ.image v,hs,hsc⟩
      obtain ⟨M,hM0,hM⟩ := exists_finite_wedge_bound (n+1) (labelWindow Γ n R σ.val) ψ
      refine ⟨M*(2^n : ℕ)*C σ,mul_nonneg (mul_nonneg hM0 (Nat.cast_nonneg _)) (hC σ),?_⟩
      intro ε _ Q hQ
      apply (averagedSparseChain_bound Γ hΓ Q hK hn hR y₀ μ v hs hinj ψ M hM0 hM).trans
      calc
        _ ≤ M*(2^n : ℕ)*(C σ*ε) := mul_le_mul_of_nonneg_left (hQ σ)
          (mul_nonneg hM0 (Nat.cast_nonneg _))
        _ = _ := by ring
    · refine ⟨0,le_rfl,?_⟩
      intro ε _ Q _
      rw [wedge_eq_zero_of_not_injective _ hinj,map_zero,map_zero,norm_zero,zero_mul]
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro ε _ Q _
    simp only [map_zero,norm_zero,zero_mul,le_refl]
  | add a b _ _ ha hb =>
    obtain ⟨A,hA,hA'⟩ := ha
    obtain ⟨B,hB,hB'⟩ := hb
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    intro ε hε Q hQ
    rw [map_add,map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA' ε hε Q hQ) (hB' ε hε Q hQ))
  | smul r a _ ha =>
    obtain ⟨A,hA,hA'⟩ := ha
    refine ⟨‖r‖*A,mul_nonneg (norm_nonneg _) hA,?_⟩
    intro ε hε Q hQ
    rw [map_smul,map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA' ε hε Q hQ) (norm_nonneg _)
include hK hn hR y₀ in
lemma vanishing_of_zero_strata
    (hInv : (augmentedComplex K).IsInvariant (H := H))
    (hμ : ∀h : H,MeasurePreserving (fun x : X=>h • x) μ μ)
    (C : SourceTop K n → ℝ) (hC : ∀σ,0≤C σ)
    (hzero : ∀ε : ℝ,0<ε → ∃Q : OrbitForms.SeparatingFiltration (H := H) (X := X)
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K)
      (realizationDistance Γ hΓ K n) R n,
      ∀σ : SourceTop K n,(∫x,(Measure.count ((Q.pair 0).P.val x∩
        convexHull ℝ (simplexVertices σ.val : Set (Y →₀ ℝ)))).toReal ∂μ)≤C σ*ε)
    (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
    (hψ : ∀(h : H) c,ψ (relabel (n+1) (fun y=>h • y) c)=ψ c)
    (hψd : ∀c,ψ (d (n+1) c)=0)
    (c : (augmentedComplex K).chains (n+1))
    (hc : (⟨d n c,(augmentedComplex K).d_mem n c.property⟩ :
      (augmentedComplex K).chains n)∈(augmentedComplex K).relations hInv n) : ψ c=0 := by
  obtain ⟨B,hB,hbound⟩ := exists_chain_bound (H := H) Γ hΓ hK hn hR y₀ μ C hC ψ c c.property
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  by_contra hh
  have hp : 0<‖ψ c‖ := lt_of_not_ge hh
  let ε := ‖ψ c‖/(2*(B+1))
  have hε : 0<ε := div_pos hp (by positivity)
  obtain ⟨Q,hQ⟩ := hzero ε hε
  have hb := hbound ε hε Q hQ
  rw [averagedSparseChain_comparison Γ hΓ Q hK hn hR y₀ μ hInv hμ n ψ hψ hψd c hc] at hb
  have he : ε*(2*(B+1))=‖ψ c‖ := div_mul_cancel₀ _ (by positivity)
  nlinarith
end BassTrace.Sparse
namespace BassTrace.Sparse.GraphGeometry
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
open Oriented ChainHomotopy
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [Countable Y] [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
omit [LinearOrder (Y →₀ ℝ)] [Countable Y] [Countable H] [IsCancelSMul H Y] in
lemma augmentedComplex_invariant : (augmentedComplex K).IsInvariant (H := H) := by
  intro h s hs
  rcases hs with rfl|hs
  · exact Set.mem_insert_iff.mpr (Or.inl (by simp))
  · apply Set.mem_insert_of_mem
    have hh := hact.out h s hs
    rw [Finset.map_eq_image] at hh
    exact hh
include hi hn hK hΓaut in
theorem sparse_vanishing (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
    (hlarge : volumeThreshold D≤n)
    (F : Finset (Finset Y)) (hF : ∀ s∈F,s∈K.faces)
    (hrep : ∀ s∈K.faces,∃ h : H,∃ τ∈F,s=τ.map (MulAction.toPerm h).toEmbedding)
    (y₀ : Y) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
    (hψ : ∀(h : H) c,ψ (relabel (n+1) (fun y=>h • y) c)=ψ c)
    (hψd : ∀c,ψ (d (n+1) c)=0)
    (c : (augmentedComplex K).chains (n+1))
    (hc : (⟨d n c,(augmentedComplex K).d_mem n c.property⟩ :
      (augmentedComplex K).chains n)∈(augmentedComplex K).relations (augmentedComplex_invariant (H := H)) n) :
    ψ c=0 := by
  obtain ⟨C,hC,hzero⟩ := exists_sparse_zero_strata Γ hΓ hΓaut hi hn hK μ hμ D hD hdeg hlarge F hF hrep
  exact vanishing_of_zero_strata Γ hΓ hK hn (by positivity) y₀ μ
    (augmentedComplex_invariant (H := H)) hμ C hC hzero ψ hψ hψd c hc
end
open scoped Classical
lemma graphMetric_action_isometry {H Y : Type*} [Group H] [MulAction H Y]
    (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
    (hAut : ∀(h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v) (h : H) :
    @Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
      (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y) := by
  let _ := graphMetric Γ hΓ
  have hle (h : H) (u v : Y) : Γ.dist (h•u) (h•v)≤Γ.dist u v := by
    let f : Γ →g Γ := ⟨fun y=>h•y,fun ha=>(hAut h _ _).mpr ha⟩
    obtain ⟨p,hp⟩ := hΓ.exists_walk_length_eq_dist u v
    calc _ ≤ (p.map f).length := SimpleGraph.dist_le _
         _ = _ := by rw [SimpleGraph.Walk.length_map,hp]
  apply Isometry.of_dist_eq
  intro u v
  change (Γ.dist (h•u) (h•v) : ℝ)=(Γ.dist u v : ℝ)
  congr 1
  apply le_antisymm (hle h u v)
  simpa only [inv_smul_smul] using hle h⁻¹ (h•u) (h•v)
end BassTrace.Sparse.GraphGeometry
end
end OAI
end Mod_SparseBounds


section SparseVanishingBridge
open MeasureTheory Finsupp exteriorPower
open scoped Classical Pointwise

private lemma ιMulti_mem_span_wedge {Y : Type} (k : ℕ) (f : Fin k → Y →₀ ℂ) :
    ιMulti ℂ k f ∈ Submodule.span ℂ (Set.range (OAI.BassTrace.Oriented.wedge (Y := Y) k)) := by
  let S := Submodule.span ℂ (Set.range (OAI.BassTrace.Oriented.wedge (Y := Y) k))
  have step : ∀ (m : ℕ) (g : Fin k → Y →₀ ℂ),
      (∀ j : Fin k, m ≤ j.val → ∃ y : Y, g j = single y 1) →
      ιMulti ℂ k g ∈ S := by
    intro m
    induction m with
    | zero =>
      intro g hg
      have hch : ∀ j : Fin k, ∃ y : Y, g j = single y 1 := fun j => hg j (Nat.zero_le _)
      choose w hw using hch
      have hfg : g = fun j => single (w j) 1 := funext hw
      rw [hfg]
      exact Submodule.subset_span ⟨w, rfl⟩
    | succ m ih =>
      intro g hg
      by_cases hmk : m < k
      · let i : Fin k := ⟨m, hmk⟩
        have hupd : ∀ v : Y →₀ ℂ, ιMulti ℂ k (Function.update g i v) ∈ S := by
          intro v
          induction v using Finsupp.induction_linear with
          | zero =>
            rw [(ιMulti ℂ k).map_update_zero]
            exact Submodule.zero_mem _
          | add u w hu hw =>
            rw [(ιMulti ℂ k).map_update_add]
            exact Submodule.add_mem _ hu hw
          | single y c =>
            have hsmul : single y c = c • single y (1 : ℂ) := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hsmul, (ιMulti ℂ k).map_update_smul]
            apply Submodule.smul_mem
            apply ih
            intro j hj
            by_cases hji : j = i
            · subst hji; exact ⟨y, by simp⟩
            · have hgt : m + 1 ≤ j.val := by
                have hne : j.val ≠ m := fun h => hji (Fin.ext h)
                omega
              simpa [Function.update_of_ne hji] using hg j hgt
        simpa [Function.update_eq_self] using hupd (g i)
      · apply ih
        intro j _
        exact hg j (by omega)
  exact step k f (fun j hj => by omega)

private lemma map_d_vanish {Y : Type} {m : ℕ} (ψ : ⋀[ℂ]^m (Y →₀ ℂ) →ₗ[ℂ] ℂ)
    (hψd : ∀ w : Fin (m + 1) → Y, ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) *
      ψ (ιMulti ℂ m fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0)
    (x : OAI.BassTrace.Oriented.Degree Y (m + 1)) :
    ψ (OAI.BassTrace.ChainHomotopy.d m x) = 0 := by
  have hmem : ∀ w : Fin (m + 1) → Y,
      ψ (OAI.BassTrace.ChainHomotopy.d m (OAI.BassTrace.Oriented.wedge (m + 1) w)) = 0 := by
    intro w
    rw [OAI.BassTrace.ChainHomotopy.d_wedge, map_sum]
    simpa [smul_eq_mul, OAI.BassTrace.Oriented.wedge] using hψd w
  have htop : Submodule.span ℂ (Set.range (ιMulti ℂ (m + 1) : (Fin (m + 1) → Y →₀ ℂ) → _)) = ⊤ :=
    exteriorPower.ιMulti_span ℂ (m + 1) (Y →₀ ℂ)
  have hsp : x ∈ Submodule.span ℂ (Set.range (OAI.BassTrace.Oriented.wedge (Y := Y) (m + 1))) := by
    have hx' : x ∈ Submodule.span ℂ (Set.range (ιMulti ℂ (m + 1) : (Fin (m + 1) → Y →₀ ℂ) → _)) := by
      rw [htop]; trivial
    exact Submodule.span_induction (fun y hy => by
      obtain ⟨f, rfl⟩ := hy
      exact ιMulti_mem_span_wedge (m + 1) f) (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun a _ _ => Submodule.smul_mem _ a) hx'
  exact Submodule.span_induction (fun y hy => by
    obtain ⟨w, rfl⟩ := hy; exact hmem w) (by simp) (fun a b _ _ ha hb => by
    rw [map_add, map_add, ha, hb, add_zero]) (fun a b _ hb => by
    rw [map_smul, map_smul, hb, smul_zero]) hsp

private theorem bridge_sparse_vanishing :
    ∀ (D n : ℕ), 2 ≤ D → (4 * D ^ 3 + D + 3) ^ 2 ≤ n →
    ∀ (H Y X : Type) [Group H] [MulAction H Y] [Countable H] [Countable Y] [IsCancelSMul H Y]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X]
      [ContinuousConstSMul H X] [IsCancelSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), IsProbabilityMeasure μ → (∀ h : H, MeasurePreserving (h • · : X → X) μ μ) →
    ∀ Γ : SimpleGraph Y, Γ.Connected → (∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D) →
      (∀ (h : H) (u v : Y), Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v) →
    ∀ K : PreAbstractSimplicialComplex Y, (∀ (h : H), ∀ s ∈ K.faces, s.image (h • ·) ∈ K.faces) →
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧ (Γ.induce (σ : Set Y)).Connected) →
      (∃ F : Finset (Finset Y), ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, τ ∈ K.faces ∧ s = τ.image (h • ·)) →
    ∀ ψ : ⋀[ℂ]^(n + 1) (Y →₀ ℂ) →ₗ[ℂ] ℂ,
      (∀ (h : H) c, ψ (exteriorPower.map (n + 1) (Finsupp.lmapDomain ℂ ℂ (h • · : Y → Y)) c) = ψ c) →
      (∀ w : Fin (n + 2) → Y, ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        ψ (ιMulti ℂ (n + 1) fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0) →
    ∀ (c : (Fin (n + 1) → Y) →₀ ℂ) (r : H × (Fin n → Y) →₀ ℂ),
      (∀ v ∈ c.support, Finset.univ.image v ∈ K.faces) →
      (∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces) →
      (c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
        ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ)) =
      (r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
        ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ))) →
      ψ (c.sum fun v a => a • ιMulti ℂ (n + 1) fun j => single (v j) (1 : ℂ)) = 0 := by
  intro D n hD hn H Y X _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ hμprob hμ Γ hΓ hdeg hΓaut
    K hKact hKpure hKcocomp ψ hψinv hψd c r hc hr hbd
  classical
  haveI : IsProbabilityMeasure μ := hμprob
  haveI : Nonempty Y := hΓ.nonempty
  obtain ⟨y₀⟩ := hΓ.nonempty
  letI : LinearOrder Y := linearOrderOfSTO WellOrderingRel
  letI : LinearOrder (Y →₀ ℝ) := linearOrderOfSTO WellOrderingRel
  haveI : Γ.LocallyFinite := fun y => (hdeg y).1.fintype
  have hdeg' : ∀ v, Fintype.card (Γ.neighborSet v) ≤ D := fun v => by
    have := (hdeg v).2
    rwa [Set.ncard_eq_toFinset_card' _, Set.toFinset_card] at this
  have hKact' : ∀ (h : H) (s : Finset Y), s ∈ K.faces →
      s.map (MulAction.toPerm h).toEmbedding ∈ K.faces := by
    intro h s hs
    convert hKact h s hs using 1; ext y; simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply, MulAction.toPerm_apply]
  haveI : Fact (∀ (h : H) (s : Finset Y), s ∈ K.faces →
      s.map (MulAction.toPerm h).toEmbedding ∈ K.faces) := ⟨hKact'⟩
  obtain ⟨F, hFrep⟩ := hKcocomp
  let F' : Finset (Finset Y) := F.filter (fun τ => τ ∈ K.faces)
  have hF' : ∀ s ∈ F', s ∈ K.faces := fun s hs => (Finset.mem_filter.mp hs).2
  have hrep' : ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F',
      s = τ.map (MulAction.toPerm h).toEmbedding := by
    intro s hs
    obtain ⟨h, τ, hτF, hτK, hsEq⟩ := hFrep s hs
    refine ⟨h, τ, Finset.mem_filter.mpr ⟨hτF, hτK⟩, ?_⟩
    convert hsEq using 1; ext y; simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply, MulAction.toPerm_apply]
  have hψinv' : ∀ (h : H) x,
      ψ (OAI.BassTrace.ChainHomotopy.relabel (n + 1) (fun y => h • y) x) = ψ x := hψinv
  have hψd' : ∀ x, ψ (OAI.BassTrace.ChainHomotopy.d (n + 1) x) = 0 := map_d_vanish ψ hψd
  have hc' : ∀ v ∈ c.support, Finset.univ.image v ∈ K.faces := fun v hv => by convert hc v hv
  have hr' : ∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces := fun p hp => by convert hr p hp
  have hKpure' : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧
      (Γ.induce (σ : Set Y)).Connected := fun s hs => by
    obtain ⟨σ, hσ, hsσ, hcard, hconn⟩ := hKpure s hs
    exact ⟨σ, hσ, hsσ, hcard, hconn⟩
  let cVal : OAI.BassTrace.Oriented.Degree Y (n + 1) :=
    c.sum fun v a => a • OAI.BassTrace.Oriented.wedge (n + 1) v
  have hcMem : cVal ∈ (OAI.BassTrace.Sparse.augmentedComplex K).chains (n + 1) := by
    dsimp only [cVal]; rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    exact OAI.BassTrace.ChainHomotopy.Complex.wedge_mem (OAI.BassTrace.Sparse.augmentedComplex K) v (Set.mem_insert_of_mem _ (hc' v hv))
  have hdc : OAI.BassTrace.ChainHomotopy.d n cVal =
      r.sum fun p a => a • (OAI.BassTrace.ChainHomotopy.relabel n (fun y => p.1 • y)
        (OAI.BassTrace.Oriented.wedge n p.2) - OAI.BassTrace.Oriented.wedge n p.2) := by
    calc OAI.BassTrace.ChainHomotopy.d n cVal
        = c.sum fun v a => a • OAI.BassTrace.ChainHomotopy.d n (OAI.BassTrace.Oriented.wedge (n + 1) v) := by
          simp [cVal, Finsupp.sum, map_sum, map_smul]
      _ = c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
            ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp only; rw [OAI.BassTrace.ChainHomotopy.d_wedge]; rfl
      _ = r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
            ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ)) := hbd
      _ = r.sum fun p a => a • (OAI.BassTrace.ChainHomotopy.relabel n (fun y => p.1 • y)
            (OAI.BassTrace.Oriented.wedge n p.2) - OAI.BassTrace.Oriented.wedge n p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only; rw [OAI.BassTrace.ChainHomotopy.relabel_wedge]; rfl
  let hInv := OAI.BassTrace.Sparse.GraphGeometry.augmentedComplex_invariant (H := H) (K := K)
  have hrRel : (⟨OAI.BassTrace.ChainHomotopy.d n cVal,
      (OAI.BassTrace.Sparse.augmentedComplex K).d_mem n hcMem⟩ :
      (OAI.BassTrace.Sparse.augmentedComplex K).chains n) ∈
      (OAI.BassTrace.Sparse.augmentedComplex K).relations hInv n := by
    have hsum_eq : (⟨OAI.BassTrace.ChainHomotopy.d n cVal,
        (OAI.BassTrace.Sparse.augmentedComplex K).d_mem n hcMem⟩ :
        (OAI.BassTrace.Sparse.augmentedComplex K).chains n) =
        ∑ p ∈ r.support.attach, (r p.val) •
          ((⟨OAI.BassTrace.ChainHomotopy.relabel n (fun y => p.val.1 • y) (OAI.BassTrace.Oriented.wedge n p.val.2),
              (OAI.BassTrace.Sparse.augmentedComplex K).relabel_mem hInv n p.val.1
                (Submodule.subset_span ⟨p.val.2, hr' p.val p.property, rfl⟩)⟩ :
            (OAI.BassTrace.Sparse.augmentedComplex K).chains n) -
            ⟨OAI.BassTrace.Oriented.wedge n p.val.2,
              Submodule.subset_span ⟨p.val.2, hr' p.val p.property, rfl⟩⟩) := by
      apply Subtype.ext
      simpa [Finsupp.sum] using hdc.trans (Finset.sum_attach r.support (fun x => r x • (OAI.BassTrace.ChainHomotopy.relabel n (fun y => x.1 • y) (OAI.BassTrace.Oriented.wedge n x.2) - OAI.BassTrace.Oriented.wedge n x.2))).symm
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨p.val.1, ⟨OAI.BassTrace.Oriented.wedge n p.val.2,
      Submodule.subset_span ⟨p.val.2, hr' p.val p.property, rfl⟩⟩⟩, rfl⟩
  letI : MulAction H (OAI.BassTrace.Sparse.SourceTop K n) := OAI.BassTrace.Sparse.sourceTopAction K n hKact'
  letI : Finite (MulAction.orbitRel.Quotient H (OAI.BassTrace.Sparse.SourceTop K n)) := by
    let T := {τ : Finset Y // τ ∈ F' ∧ τ.card = n + 1}
    haveI : Finite T := Finite.of_injective (fun τ : T => (⟨τ.val, τ.property.1⟩ : {x // x ∈ F'})) (fun _ _ h => Subtype.ext (congrArg (fun x : {x // x ∈ F'} => x.1) h))
    let f : T → MulAction.orbitRel.Quotient H (OAI.BassTrace.Sparse.SourceTop K n) :=
      fun τ => ⟦⟨τ.val, hF' τ.val τ.property.1, τ.property.2⟩⟧
    refine Finite.of_surjective f ?_
    intro q
    induction q using Quotient.inductionOn with
    | h σ =>
      obtain ⟨h, τ, hτF, hσeq⟩ := hrep' σ.val σ.property.1
      have hcard : τ.card = n + 1 := by
        have := congrArg Finset.card hσeq
        simpa [σ.property.2] using this.symm
      refine ⟨⟨τ, hτF, hcard⟩, Quotient.sound ⟨h⁻¹, ?_⟩⟩
      refine Subtype.ext ?_
      show h⁻¹ • σ.val = τ
      rw [hσeq, OAI.BassTrace.Sparse.smul_finset_eq_map]
      ext y; simp [MulAction.toPerm_apply]
  have hi := OAI.BassTrace.Sparse.GraphGeometry.graphMetric_action_isometry Γ hΓ hΓaut
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity : 0 < (4 * D ^ 3 + D + 3) ^ 2) hn
  exact OAI.BassTrace.Sparse.GraphGeometry.sparse_vanishing Γ hΓ hΓaut hi hn_pos hKpure'
    μ hμ D hD hdeg' hn F' hF' hrep' y₀ ψ hψinv' hψd' ⟨cVal, hcMem⟩ hrRel
end SparseVanishingBridge

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R2.H2 :=
  fun _ => bridge_sparse_vanishing

