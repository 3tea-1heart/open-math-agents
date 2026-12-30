import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R2
import Mathlib

-- Composed from the merged reduction and its child proofs.

/-!
Split H1 at n = 300.
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H1_R1

open Set Topology TopologicalSpace

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X],
    HasLebesgueCoveringDimensionEq X n → BaireSpace X

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X],
    HasLebesgueCoveringDimensionEq X n → BaireSpace X

theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H1_R1


namespace Child0

/-!
Every metrizable absolute neighborhood retract for normal ambient spaces is
completely metrizable, hence a Baire space.
Reuses BingBorsukCompleteANR.completelyMetrizable_of_anr from the merged proof
proofs/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H1.lean.
-/

section

open Set Topology TopologicalSpace Metric

namespace BingBorsukCompleteANR

universe u

/-- The topology coincides with the old one along `A` and makes every other point isolated. -/
structure IsolateComplement {Y : Type*} (A : Set Y) where
  val : Y

namespace IsolateComplement

variable {Y : Type*} {A : Set Y}

instance [TopologicalSpace Y] : TopologicalSpace (IsolateComplement A) where
  IsOpen U := ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    rw [preimage_inter, interior_inter]
    rintro x ⟨⟨hxU, hxV⟩, hxA⟩
    exact ⟨hU ⟨hxU, hxA⟩, hV ⟨hxV, hxA⟩⟩
  isOpen_sUnion S hS := by
    rintro x ⟨hx, hxA⟩
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact interior_mono (preimage_mono (subset_sUnion_of_mem hU)) (hS U hU ⟨hxU, hxA⟩)

theorem isOpen_iff [TopologicalSpace Y] (U : Set (IsolateComplement A)) :
    IsOpen U ↔ ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U) :=
  Iff.rfl

theorem continuous_val [TopologicalSpace Y] : Continuous (val : IsolateComplement A → Y) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  change U ∩ A ⊆ interior U
  rw [hU.interior_eq]
  exact inter_subset_left

theorem open_union_isolated [TopologicalSpace Y] {U V : Set Y} (hU : IsOpen U)
    (hV : Disjoint V A) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' (U ∪ V)) := by
  apply (isOpen_iff _).mpr
  rintro x ⟨hxU | hxV, hxA⟩
  · have hxU' : x ∈ interior U := by rwa [hU.interior_eq]
    exact interior_mono (subset_union_left (s := U) (t := V)) hxU'
  · exact (disjoint_left.mp hV hxV hxA).elim

private theorem notMem_closure_of_isClosed [TopologicalSpace Y] {G : Set (IsolateComplement A)}
    (hG : IsClosed G) {x : Y} (hxA : x ∈ A) (hxG : IsolateComplement.mk x ∉ G) :
    x ∉ closure (IsolateComplement.mk ⁻¹' G) := by
  have h := (isOpen_iff _).mp hG.isOpen_compl ⟨hxG, hxA⟩
  rwa [preimage_compl, interior_compl] at h

instance [MetricSpace Y] : NormalSpace (IsolateComplement A) where
  normal F G hF hG hFG := by
    rcases F.eq_empty_or_nonempty with rfl | hFn
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, by simp⟩
    rcases G.eq_empty_or_nonempty with rfl | hGn
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, by simp⟩
    let f : Set Y := IsolateComplement.mk ⁻¹' F
    let g : Set Y := IsolateComplement.mk ⁻¹' G
    have hfn : f.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hFn; exact ⟨x, hx⟩
    have hgn : g.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hGn; exact ⟨x, hx⟩
    have hfg : Disjoint f g := hFG.preimage IsolateComplement.mk
    let V (a b : Set Y) : Set Y := {y | infDist y a < infDist y b}
    have hV (a b : Set Y) : IsOpen (V a b) :=
      isOpen_lt (continuous_infDist_pt a) (continuous_infDist_pt b)
    let W (a b : Set Y) : Set Y := V a b ∪ (a \ A)
    have hW (a b : Set Y) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' W a b) :=
      open_union_isolated (hV a b) disjoint_sdiff_left
    have hsub (B C : Set (IsolateComplement A)) (hC : IsClosed C) (hBC : Disjoint B C)
        (hCn : (IsolateComplement.mk ⁻¹' C : Set Y).Nonempty) :
        B ⊆ val ⁻¹' W (IsolateComplement.mk ⁻¹' B) (IsolateComplement.mk ⁻¹' C) := by
      rintro ⟨x⟩ hx
      by_cases hxA : x ∈ A
      · left
        change infDist x (IsolateComplement.mk ⁻¹' B) < infDist x (IsolateComplement.mk ⁻¹' C)
        rw [infDist_zero_of_mem (show x ∈ IsolateComplement.mk ⁻¹' B from hx)]
        exact (infDist_pos_iff_notMem_closure hCn).mp
          (notMem_closure_of_isClosed hC hxA (disjoint_left.mp hBC hx))
      · exact Or.inr ⟨hx, hxA⟩
    refine ⟨val ⁻¹' W f g, val ⁻¹' W g f, hW f g, hW g f,
      hsub F G hG hFG hgn, hsub G F hF hFG.symm hfn, ?_⟩
    apply Disjoint.preimage
    apply disjoint_left.mpr
    rintro x (h₁ | ⟨h₁, -⟩) (h₂ | ⟨h₂, -⟩)
    · exact (lt_asymm (show infDist x f < infDist x g from h₁)) h₂
    · change infDist x f < infDist x g at h₁
      rw [infDist_zero_of_mem h₂] at h₁
      exact (not_lt_of_ge infDist_nonneg) h₁
    · change infDist x g < infDist x f at h₂
      rw [infDist_zero_of_mem h₁] at h₂
      exact (not_lt_of_ge infDist_nonneg) h₂
    · exact disjoint_left.mp hfg h₁ h₂

theorem closedEmbedding_into_modified {X : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsEmbedding e) :
    IsClosedEmbedding (fun x => (⟨e x⟩ : IsolateComplement (range e))) := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  have hj : Continuous j := by
    rw [continuous_def]
    intro U hU
    have hpre : j ⁻¹' U = e ⁻¹' interior (IsolateComplement.mk ⁻¹' U) := by
      ext x
      exact ⟨fun hx => (isOpen_iff _).mp hU ⟨hx, mem_range_self x⟩,
        fun hx => interior_subset (s := IsolateComplement.mk ⁻¹' U) hx⟩
    rw [hpre]
    exact isOpen_interior.preimage he.continuous
  refine ⟨⟨IsInducing.of_comp hj continuous_val he.isInducing,
      fun x y h => he.injective (congrArg val h)⟩, ?_⟩
  refine ⟨?_⟩
  change IsOpen (range j)ᶜ
  apply (isOpen_iff _).mpr
  rintro x ⟨hx, ⟨a, rfl⟩⟩
  exact (hx (mem_range_self a)).elim

/-- Isolating the complement of a subset produces a normal space when every subset of the
retained part is cut out by an ambient clopen set. -/
theorem normal_of_clopen_traces [TopologicalSpace Y]
    (htrace : ∀ S : Set Y, S ⊆ A → ∃ U : Set Y, IsClopen U ∧ U ∩ A = S) :
    NormalSpace (IsolateComplement A) := by
  constructor
  intro F G hF hG hd
  let f : Set Y := IsolateComplement.mk ⁻¹' F
  let g : Set Y := IsolateComplement.mk ⁻¹' G
  obtain ⟨C, hC, hCA⟩ := htrace (f ∩ A) inter_subset_right
  let U := (C \ closure g) ∪ (f \ A)
  let V := (Cᶜ \ closure f) ∪ (g \ A)
  have hUf : f ⊆ U := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      have hxC : x ∈ C ∩ A := hCA ▸ (show x ∈ f ∩ A from ⟨hx, hxA⟩)
      exact ⟨hxC.1, notMem_closure_of_isClosed hG hxA (disjoint_left.mp hd hx)⟩
    · exact Or.inr ⟨hx, hxA⟩
  have hVg : g ⊆ V := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      refine ⟨?_, notMem_closure_of_isClosed hF hxA (disjoint_left.mp hd.symm hx)⟩
      intro hxC
      have hxf : x ∈ f ∩ A := hCA ▸ (show x ∈ C ∩ A from ⟨hxC, hxA⟩)
      exact disjoint_left.mp hd hxf.1 hx
    · exact Or.inr ⟨hx, hxA⟩
  refine ⟨val ⁻¹' U, val ⁻¹' V,
    open_union_isolated (hC.2.sdiff isClosed_closure) disjoint_sdiff_left,
    open_union_isolated (hC.1.isOpen_compl.sdiff isClosed_closure) disjoint_sdiff_left,
    fun ⟨_⟩ hx => hUf hx, fun ⟨_⟩ hx => hVg hx, ?_⟩
  apply Disjoint.preimage
  apply disjoint_left.mpr
  rintro x (⟨hxC, hxg⟩ | ⟨hxf, -⟩) (⟨hxC', hxf'⟩ | ⟨hxg', -⟩)
  · exact hxC' hxC
  · exact hxg (subset_closure hxg')
  · exact hxf' (subset_closure hxf)
  · exact disjoint_left.mp hd hxf hxg'

end IsolateComplement

open IsolateComplement

/-- The image of any topological embedding of a normal-ambient ANR into a metric space is a
countable intersection of open sets. This is the necessity argument of Hanner's theorem. -/
theorem open_inter_eq_range {X Y : Type u} [TopologicalSpace X]
    [IsAbsoluteNeighborhoodRetract X] [MetricSpace Y] {e : X → Y} (he : IsEmbedding e) :
    ∃ V : ℕ → Set Y, (∀ n, IsOpen (V n)) ∧ (⋂ n, V n) = range e := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  obtain ⟨U, r, hU, hjU, hr, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract _ j (closedEmbedding_into_modified he)
  let d (y : IsolateComplement (range e)) := dist (e (r y)) y.val
  have hd : ContinuousOn d U := continuous_dist.comp_continuousOn
    ((he.continuous.comp_continuousOn hr).prodMk continuous_val.continuousOn)
  let W (n : ℕ) : Set (IsolateComplement (range e)) := U ∩ {y | d y < 1 / (n + 1 : ℝ)}
  have hW (n : ℕ) : IsOpen (W n) := (continuousOn_open_iff hU).mp hd _ isOpen_Iio
  let V (n : ℕ) : Set Y := interior (IsolateComplement.mk ⁻¹' W n)
  refine ⟨V, fun _ => isOpen_interior, ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hlt (n : ℕ) : d ⟨x⟩ < 1 / (n + 1 : ℝ) :=
      (show IsolateComplement.mk x ∈ W n from
        interior_subset (s := IsolateComplement.mk ⁻¹' W n) (mem_iInter.mp hx n)).2
    have hz : d ⟨x⟩ = 0 := by
      by_contra! hne
      have hpos := lt_of_le_of_ne dist_nonneg hne.symm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact (not_lt_of_ge hn.le) (hlt n)
    exact ⟨r ⟨x⟩, dist_eq_zero.mp hz⟩
  · rintro x ⟨a, rfl⟩
    refine mem_iInter.mpr fun n => (isOpen_iff _).mp (hW n) ⟨?_, mem_range_self a⟩
    change j a ∈ W n
    refine ⟨hjU (mem_range_self a), ?_⟩
    change d (j a) < 1 / (n + 1 : ℝ)
    simp only [d, hret, j, dist_self]
    positivity


section OpenIntersection

variable {Y : Type*} [MetricSpace Y]

private noncomputable def distanceFromComplement (V : Set Y) (x : Y) : ℝ := by
  classical
  exact if Vᶜ.Nonempty then infDist x Vᶜ else 1

private theorem continuous_distanceFromComplement (V : Set Y) :
    Continuous (distanceFromComplement V) := by
  classical
  unfold distanceFromComplement
  split
  · exact continuous_infDist_pt _
  · exact continuous_const

private theorem distanceFromComplement_ne_zero {V : Set Y} (hV : IsOpen V) (x : Y) :
    distanceFromComplement V x ≠ 0 ↔ x ∈ V := by
  classical
  unfold distanceFromComplement
  split_ifs with h
  · change (¬ infDist x Vᶜ = 0) ↔ x ∈ V
    rw [← mem_closure_iff_infDist_zero h, hV.isClosed_compl.closure_eq]
    simp
  · have heq : V = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    simp [heq]

/-- Realize an intersection of open sets as a closed reciprocal-distance graph in a product. -/
theorem completelyMetrizable_open_inter [CompleteSpace Y] (V : ℕ → Set Y)
    (hV : ∀ n, IsOpen (V n)) : IsCompletelyMetrizableSpace (⋂ n, V n : Set Y) := by
  let S : Set Y := ⋂ n, V n
  let d := distanceFromComplement ∘ V
  have hd (n : ℕ) (x : Y) : d n x ≠ 0 ↔ x ∈ V n :=
    distanceFromComplement_ne_zero (hV n) x
  have hnonzero (n : ℕ) (x : S) : d n x ≠ 0 := (hd n x).mpr (mem_iInter.mp x.property n)
  let f (x : S) : Y × (ℕ → ℝ) := (x, fun n => (d n x)⁻¹)
  have hf : Continuous f := continuous_subtype_val.prodMk (continuous_pi fun n =>
    ((continuous_distanceFromComplement (V n)).comp continuous_subtype_val).inv₀ (hnonzero n))
  refine IsClosedEmbedding.IsCompletelyMetrizableSpace (f := f) ⟨⟨?_, ?_⟩, ?_⟩
  · exact IsInducing.of_comp hf continuous_fst IsInducing.subtypeVal
  · exact fun x y h => Subtype.ext (congrArg Prod.fst h)
  · have hEq : range f = ⋂ n, {p : Y × (ℕ → ℝ) | d n p.1 * p.2 n = 1} := by
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        exact mem_iInter.mpr (fun n => mul_inv_cancel₀ (hnonzero n x))
      · intro p hp
        have hmul (n : ℕ) : d n p.1 * p.2 n = 1 := mem_iInter.mp hp n
        have hmem : p.1 ∈ S := mem_iInter.mpr fun n => (hd n p.1).mp (by
          intro hz
          simpa [hz] using hmul n)
        refine ⟨⟨p.1, hmem⟩, Prod.ext rfl (funext fun n => ?_)⟩
        change (d n p.1)⁻¹ = p.2 n
        calc
          _ = (d n p.1)⁻¹ * (d n p.1 * p.2 n) := by rw [hmul, mul_one]
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ ((hd n p.1).mpr (mem_iInter.mp hmem n)), one_mul]
    rw [hEq]
    exact isClosed_iInter fun n => isClosed_eq
      (((continuous_distanceFromComplement (V n)).comp continuous_fst).mul
        ((continuous_apply n).comp continuous_snd)) continuous_const

end OpenIntersection

/-- Complete metrizability follows from the normal-ambient ANR hypothesis. -/
theorem completelyMetrizable_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : IsCompletelyMetrizableSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  let e : X → UniformSpace.Completion X := fun x => x
  have he : IsEmbedding e := (UniformSpace.Completion.isUniformEmbedding_coe X).isEmbedding
  obtain ⟨V, hV, hEq⟩ := open_inter_eq_range he
  let : IsCompletelyMetrizableSpace (range e) := hEq ▸ completelyMetrizable_open_inter V hV
  exact he.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace


end BingBorsukCompleteANR

end

theorem result : OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H1_R1.H1 := by
  intro _ _ X _ _ _ _ _
  let _ : TopologicalSpace.IsCompletelyMetrizableSpace X :=
    BingBorsukCompleteANR.completelyMetrizable_of_anr X
  infer_instance

end Child0

namespace Child1

/-!
Every metrizable absolute neighborhood retract for normal ambient spaces is
completely metrizable, hence a Baire space.
Reuses BingBorsukCompleteANR.completelyMetrizable_of_anr from the merged proof
proofs/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H1.lean.
-/

section

open Set Topology TopologicalSpace Metric

namespace BingBorsukCompleteANR

universe u

/-- The topology coincides with the old one along `A` and makes every other point isolated. -/
structure IsolateComplement {Y : Type*} (A : Set Y) where
  val : Y

namespace IsolateComplement

variable {Y : Type*} {A : Set Y}

instance [TopologicalSpace Y] : TopologicalSpace (IsolateComplement A) where
  IsOpen U := ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    rw [preimage_inter, interior_inter]
    rintro x ⟨⟨hxU, hxV⟩, hxA⟩
    exact ⟨hU ⟨hxU, hxA⟩, hV ⟨hxV, hxA⟩⟩
  isOpen_sUnion S hS := by
    rintro x ⟨hx, hxA⟩
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact interior_mono (preimage_mono (subset_sUnion_of_mem hU)) (hS U hU ⟨hxU, hxA⟩)

theorem isOpen_iff [TopologicalSpace Y] (U : Set (IsolateComplement A)) :
    IsOpen U ↔ ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U) :=
  Iff.rfl

theorem continuous_val [TopologicalSpace Y] : Continuous (val : IsolateComplement A → Y) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  change U ∩ A ⊆ interior U
  rw [hU.interior_eq]
  exact inter_subset_left

theorem open_union_isolated [TopologicalSpace Y] {U V : Set Y} (hU : IsOpen U)
    (hV : Disjoint V A) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' (U ∪ V)) := by
  apply (isOpen_iff _).mpr
  rintro x ⟨hxU | hxV, hxA⟩
  · have hxU' : x ∈ interior U := by rwa [hU.interior_eq]
    exact interior_mono (subset_union_left (s := U) (t := V)) hxU'
  · exact (disjoint_left.mp hV hxV hxA).elim

private theorem notMem_closure_of_isClosed [TopologicalSpace Y] {G : Set (IsolateComplement A)}
    (hG : IsClosed G) {x : Y} (hxA : x ∈ A) (hxG : IsolateComplement.mk x ∉ G) :
    x ∉ closure (IsolateComplement.mk ⁻¹' G) := by
  have h := (isOpen_iff _).mp hG.isOpen_compl ⟨hxG, hxA⟩
  rwa [preimage_compl, interior_compl] at h

instance [MetricSpace Y] : NormalSpace (IsolateComplement A) where
  normal F G hF hG hFG := by
    rcases F.eq_empty_or_nonempty with rfl | hFn
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, by simp⟩
    rcases G.eq_empty_or_nonempty with rfl | hGn
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, by simp⟩
    let f : Set Y := IsolateComplement.mk ⁻¹' F
    let g : Set Y := IsolateComplement.mk ⁻¹' G
    have hfn : f.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hFn; exact ⟨x, hx⟩
    have hgn : g.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hGn; exact ⟨x, hx⟩
    have hfg : Disjoint f g := hFG.preimage IsolateComplement.mk
    let V (a b : Set Y) : Set Y := {y | infDist y a < infDist y b}
    have hV (a b : Set Y) : IsOpen (V a b) :=
      isOpen_lt (continuous_infDist_pt a) (continuous_infDist_pt b)
    let W (a b : Set Y) : Set Y := V a b ∪ (a \ A)
    have hW (a b : Set Y) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' W a b) :=
      open_union_isolated (hV a b) disjoint_sdiff_left
    have hsub (B C : Set (IsolateComplement A)) (hC : IsClosed C) (hBC : Disjoint B C)
        (hCn : (IsolateComplement.mk ⁻¹' C : Set Y).Nonempty) :
        B ⊆ val ⁻¹' W (IsolateComplement.mk ⁻¹' B) (IsolateComplement.mk ⁻¹' C) := by
      rintro ⟨x⟩ hx
      by_cases hxA : x ∈ A
      · left
        change infDist x (IsolateComplement.mk ⁻¹' B) < infDist x (IsolateComplement.mk ⁻¹' C)
        rw [infDist_zero_of_mem (show x ∈ IsolateComplement.mk ⁻¹' B from hx)]
        exact (infDist_pos_iff_notMem_closure hCn).mp
          (notMem_closure_of_isClosed hC hxA (disjoint_left.mp hBC hx))
      · exact Or.inr ⟨hx, hxA⟩
    refine ⟨val ⁻¹' W f g, val ⁻¹' W g f, hW f g, hW g f,
      hsub F G hG hFG hgn, hsub G F hF hFG.symm hfn, ?_⟩
    apply Disjoint.preimage
    apply disjoint_left.mpr
    rintro x (h₁ | ⟨h₁, -⟩) (h₂ | ⟨h₂, -⟩)
    · exact (lt_asymm (show infDist x f < infDist x g from h₁)) h₂
    · change infDist x f < infDist x g at h₁
      rw [infDist_zero_of_mem h₂] at h₁
      exact (not_lt_of_ge infDist_nonneg) h₁
    · change infDist x g < infDist x f at h₂
      rw [infDist_zero_of_mem h₁] at h₂
      exact (not_lt_of_ge infDist_nonneg) h₂
    · exact disjoint_left.mp hfg h₁ h₂

theorem closedEmbedding_into_modified {X : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsEmbedding e) :
    IsClosedEmbedding (fun x => (⟨e x⟩ : IsolateComplement (range e))) := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  have hj : Continuous j := by
    rw [continuous_def]
    intro U hU
    have hpre : j ⁻¹' U = e ⁻¹' interior (IsolateComplement.mk ⁻¹' U) := by
      ext x
      exact ⟨fun hx => (isOpen_iff _).mp hU ⟨hx, mem_range_self x⟩,
        fun hx => interior_subset (s := IsolateComplement.mk ⁻¹' U) hx⟩
    rw [hpre]
    exact isOpen_interior.preimage he.continuous
  refine ⟨⟨IsInducing.of_comp hj continuous_val he.isInducing,
      fun x y h => he.injective (congrArg val h)⟩, ?_⟩
  refine ⟨?_⟩
  change IsOpen (range j)ᶜ
  apply (isOpen_iff _).mpr
  rintro x ⟨hx, ⟨a, rfl⟩⟩
  exact (hx (mem_range_self a)).elim

/-- Isolating the complement of a subset produces a normal space when every subset of the
retained part is cut out by an ambient clopen set. -/
theorem normal_of_clopen_traces [TopologicalSpace Y]
    (htrace : ∀ S : Set Y, S ⊆ A → ∃ U : Set Y, IsClopen U ∧ U ∩ A = S) :
    NormalSpace (IsolateComplement A) := by
  constructor
  intro F G hF hG hd
  let f : Set Y := IsolateComplement.mk ⁻¹' F
  let g : Set Y := IsolateComplement.mk ⁻¹' G
  obtain ⟨C, hC, hCA⟩ := htrace (f ∩ A) inter_subset_right
  let U := (C \ closure g) ∪ (f \ A)
  let V := (Cᶜ \ closure f) ∪ (g \ A)
  have hUf : f ⊆ U := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      have hxC : x ∈ C ∩ A := hCA ▸ (show x ∈ f ∩ A from ⟨hx, hxA⟩)
      exact ⟨hxC.1, notMem_closure_of_isClosed hG hxA (disjoint_left.mp hd hx)⟩
    · exact Or.inr ⟨hx, hxA⟩
  have hVg : g ⊆ V := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      refine ⟨?_, notMem_closure_of_isClosed hF hxA (disjoint_left.mp hd.symm hx)⟩
      intro hxC
      have hxf : x ∈ f ∩ A := hCA ▸ (show x ∈ C ∩ A from ⟨hxC, hxA⟩)
      exact disjoint_left.mp hd hxf.1 hx
    · exact Or.inr ⟨hx, hxA⟩
  refine ⟨val ⁻¹' U, val ⁻¹' V,
    open_union_isolated (hC.2.sdiff isClosed_closure) disjoint_sdiff_left,
    open_union_isolated (hC.1.isOpen_compl.sdiff isClosed_closure) disjoint_sdiff_left,
    fun ⟨_⟩ hx => hUf hx, fun ⟨_⟩ hx => hVg hx, ?_⟩
  apply Disjoint.preimage
  apply disjoint_left.mpr
  rintro x (⟨hxC, hxg⟩ | ⟨hxf, -⟩) (⟨hxC', hxf'⟩ | ⟨hxg', -⟩)
  · exact hxC' hxC
  · exact hxg (subset_closure hxg')
  · exact hxf' (subset_closure hxf)
  · exact disjoint_left.mp hd hxf hxg'

end IsolateComplement

open IsolateComplement

/-- The image of any topological embedding of a normal-ambient ANR into a metric space is a
countable intersection of open sets. This is the necessity argument of Hanner's theorem. -/
theorem open_inter_eq_range {X Y : Type u} [TopologicalSpace X]
    [IsAbsoluteNeighborhoodRetract X] [MetricSpace Y] {e : X → Y} (he : IsEmbedding e) :
    ∃ V : ℕ → Set Y, (∀ n, IsOpen (V n)) ∧ (⋂ n, V n) = range e := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  obtain ⟨U, r, hU, hjU, hr, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract _ j (closedEmbedding_into_modified he)
  let d (y : IsolateComplement (range e)) := dist (e (r y)) y.val
  have hd : ContinuousOn d U := continuous_dist.comp_continuousOn
    ((he.continuous.comp_continuousOn hr).prodMk continuous_val.continuousOn)
  let W (n : ℕ) : Set (IsolateComplement (range e)) := U ∩ {y | d y < 1 / (n + 1 : ℝ)}
  have hW (n : ℕ) : IsOpen (W n) := (continuousOn_open_iff hU).mp hd _ isOpen_Iio
  let V (n : ℕ) : Set Y := interior (IsolateComplement.mk ⁻¹' W n)
  refine ⟨V, fun _ => isOpen_interior, ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hlt (n : ℕ) : d ⟨x⟩ < 1 / (n + 1 : ℝ) :=
      (show IsolateComplement.mk x ∈ W n from
        interior_subset (s := IsolateComplement.mk ⁻¹' W n) (mem_iInter.mp hx n)).2
    have hz : d ⟨x⟩ = 0 := by
      by_contra! hne
      have hpos := lt_of_le_of_ne dist_nonneg hne.symm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact (not_lt_of_ge hn.le) (hlt n)
    exact ⟨r ⟨x⟩, dist_eq_zero.mp hz⟩
  · rintro x ⟨a, rfl⟩
    refine mem_iInter.mpr fun n => (isOpen_iff _).mp (hW n) ⟨?_, mem_range_self a⟩
    change j a ∈ W n
    refine ⟨hjU (mem_range_self a), ?_⟩
    change d (j a) < 1 / (n + 1 : ℝ)
    simp only [d, hret, j, dist_self]
    positivity


section OpenIntersection

variable {Y : Type*} [MetricSpace Y]

private noncomputable def distanceFromComplement (V : Set Y) (x : Y) : ℝ := by
  classical
  exact if Vᶜ.Nonempty then infDist x Vᶜ else 1

private theorem continuous_distanceFromComplement (V : Set Y) :
    Continuous (distanceFromComplement V) := by
  classical
  unfold distanceFromComplement
  split
  · exact continuous_infDist_pt _
  · exact continuous_const

private theorem distanceFromComplement_ne_zero {V : Set Y} (hV : IsOpen V) (x : Y) :
    distanceFromComplement V x ≠ 0 ↔ x ∈ V := by
  classical
  unfold distanceFromComplement
  split_ifs with h
  · change (¬ infDist x Vᶜ = 0) ↔ x ∈ V
    rw [← mem_closure_iff_infDist_zero h, hV.isClosed_compl.closure_eq]
    simp
  · have heq : V = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    simp [heq]

/-- Realize an intersection of open sets as a closed reciprocal-distance graph in a product. -/
theorem completelyMetrizable_open_inter [CompleteSpace Y] (V : ℕ → Set Y)
    (hV : ∀ n, IsOpen (V n)) : IsCompletelyMetrizableSpace (⋂ n, V n : Set Y) := by
  let S : Set Y := ⋂ n, V n
  let d := distanceFromComplement ∘ V
  have hd (n : ℕ) (x : Y) : d n x ≠ 0 ↔ x ∈ V n :=
    distanceFromComplement_ne_zero (hV n) x
  have hnonzero (n : ℕ) (x : S) : d n x ≠ 0 := (hd n x).mpr (mem_iInter.mp x.property n)
  let f (x : S) : Y × (ℕ → ℝ) := (x, fun n => (d n x)⁻¹)
  have hf : Continuous f := continuous_subtype_val.prodMk (continuous_pi fun n =>
    ((continuous_distanceFromComplement (V n)).comp continuous_subtype_val).inv₀ (hnonzero n))
  refine IsClosedEmbedding.IsCompletelyMetrizableSpace (f := f) ⟨⟨?_, ?_⟩, ?_⟩
  · exact IsInducing.of_comp hf continuous_fst IsInducing.subtypeVal
  · exact fun x y h => Subtype.ext (congrArg Prod.fst h)
  · have hEq : range f = ⋂ n, {p : Y × (ℕ → ℝ) | d n p.1 * p.2 n = 1} := by
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        exact mem_iInter.mpr (fun n => mul_inv_cancel₀ (hnonzero n x))
      · intro p hp
        have hmul (n : ℕ) : d n p.1 * p.2 n = 1 := mem_iInter.mp hp n
        have hmem : p.1 ∈ S := mem_iInter.mpr fun n => (hd n p.1).mp (by
          intro hz
          simpa [hz] using hmul n)
        refine ⟨⟨p.1, hmem⟩, Prod.ext rfl (funext fun n => ?_)⟩
        change (d n p.1)⁻¹ = p.2 n
        calc
          _ = (d n p.1)⁻¹ * (d n p.1 * p.2 n) := by rw [hmul, mul_one]
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ ((hd n p.1).mpr (mem_iInter.mp hmem n)), one_mul]
    rw [hEq]
    exact isClosed_iInter fun n => isClosed_eq
      (((continuous_distanceFromComplement (V n)).comp continuous_fst).mul
        ((continuous_apply n).comp continuous_snd)) continuous_const

end OpenIntersection

/-- Complete metrizability follows from the normal-ambient ANR hypothesis. -/
theorem completelyMetrizable_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : IsCompletelyMetrizableSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  let e : X → UniformSpace.Completion X := fun x => x
  have he : IsEmbedding e := (UniformSpace.Completion.isUniformEmbedding_coe X).isEmbedding
  obtain ⟨V, hV, hEq⟩ := open_inter_eq_range he
  let : IsCompletelyMetrizableSpace (range e) := hEq ▸ completelyMetrizable_open_inter V hV
  exact he.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace


end BingBorsukCompleteANR

end

theorem result : OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H1_R1.H2 := by
  intro _ _ X _ _ _ _ _
  let _ : TopologicalSpace.IsCompletelyMetrizableSpace X :=
    BingBorsukCompleteANR.completelyMetrizable_of_anr X
  infer_instance

end Child1

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R2.H1 :=
  OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H1_R1.main Child0.result Child1.result
