import OMAStatements.S_finance_symmetric_body_three_copies

-- Reduction finance-symmetric-body-three-copies.R1 of Do three uniform points in a centrally symmetric convex body of dimension at least 5 always admit a zero-sum coupling?
-- Credit: @JasonZhu314
-- Source: https://zenodo.org/records/25053084 (Open Problem 10.4 and Lemma 5.1)
-- Source: https://arxiv.org/abs/2608.05621v2 (Lin, Liu and Xiong, Theorem 3.3)
--
-- Apply the positive three-section identity to K^N. For H1, choose t in (0,1/2)
-- with 5Rt < r, where R bounds the Euclidean norm on K. Mix the cone laws of
-- the sections, each scaled by an independent radius with CDF s^(dN), to
-- recover product volume. Some scaled section assigns a Borel hull of B
-- mass < t^4. For each boundary x of that section F the copy (1-t)x+tF
-- projects radially within gauge distance 4t and has volume fraction t^3.
-- The independent radius is at least 1-t with probability at least t.
-- Hence there is a point outside B within 5Rt of x in the block sup norm.
--
-- H2 is Chebyshev's inequality for the empirical mean. H3 follows by strict
-- separation from the compact convex set of averages of the three marginal
-- laws on zero-sum triples, Lipschitz approximation, translation and scaling.
-- The proof below uses only one test and one triple in the chosen section.

namespace OMA.R_finance_symmetric_body_three_copies_R1

open MeasureTheory OMA.S_finance_symmetric_body_three_copies

/-- A set of small product probability cannot contain an entire fixed-radius
neighborhood of some boundary point in each central plane. The threshold
is uniform in the number of factors. This is the geometric input. -/
def H1 : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), 5 ≤ d → IsConvexBody K →
    (∀ x, x ∈ K ↔ -x ∈ K) →
    ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ), 0 < N → ∀ B : Set (Fin N → EuclideanSpace ℝ (Fin d)),
        Measure.pi (fun _ : Fin N => uniformOn K) B < ENNReal.ofReal δ →
        ∃ S : Submodule ℝ (Fin N → EuclideanSpace ℝ (Fin d)), 2 ≤ Module.finrank ℝ S ∧
          ∀ x ∈ S, gauge {z : Fin N → EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ K} x = 1 →
            ∃ y ∉ B, dist x y ≤ r

/-- One-sided weak law of large numbers for a single observable. -/
def H2 : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), IsConvexBody K →
    ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith 1 f →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ N : ℕ, 0 < N ∧
      Measure.pi (fun _ : Fin N => uniformOn K)
        {z | ∑ i, f (z i) < (N : ℝ) * ((∫ x, f x ∂uniformOn K) - ε)} < ENNReal.ofReal δ

/-- Separation of the closed convex hull of the symmetrized triple laws.
No symmetry or convexity of the compact support is needed. -/
def H3 : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d))),
    IsCompact K → IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ K) →
    (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith 1 f →
      (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a + b + c = 0 → f a + f b + f c ≤ 0) →
      (∫ x, f x ∂ν) ≤ 0) →
    ∃ μ : Measure (Fin 3 → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂μ, ∑ i, x i = 0

lemma productBody (d N : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty)
    (hsym : ∀ x, x ∈ K ↔ -x ∈ K) :
    let C : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ K}
    Convex ℝ C ∧ (0 : Fin N → EuclideanSpace ℝ (Fin d)) ∈ interior C ∧
      Bornology.IsBounded C ∧ (∀ x, x ∈ C ↔ -x ∈ C) ∧
      ∀ x, gauge C x = 1 → x ∈ C := by
  intro C
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab i
    exact hK.2.1 (hx i) (hy i) ha hb hab
  have hcompact : IsCompact C :=
    isCompact_pi_infinite (X := fun _ : Fin N => EuclideanSpace ℝ (Fin d))
      (s := fun _ => K) (fun _ => hK.1)
  have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K := by
    obtain ⟨y, hy⟩ := hK.2.2
    have h := hK.2.1.combo_interior_self_mem_interior hy
      ((hsym y).mp (interior_subset hy)) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_neg, add_neg_cancel] using h
  have hCzero : (0 : Fin N → EuclideanSpace ℝ (Fin d)) ∈ interior C := by
    let U : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
      ⋂ i : Fin N, (fun x => x i) ⁻¹' interior K
    have hopen : IsOpen U :=
      isOpen_iInter_of_finite fun i => isOpen_interior.preimage (continuous_apply i)
    have hsub : U ⊆ C := by
      intro x hx i
      exact interior_subset (Set.mem_iInter.mp hx i)
    exact interior_maximal hsub hopen (Set.mem_iInter.mpr fun _ => hzero)
  refine ⟨hconv, hCzero, hcompact.isBounded, ?_, ?_⟩
  · intro x
    exact ⟨fun hx i => (hsym (x i)).mp (hx i), fun hx i => (hsym (x i)).mpr (hx i)⟩
  · intro x hx
    have hcl : x ∈ closure C :=
      (gauge_le_one_iff_mem_closure hconv (mem_interior_iff_mem_nhds.mp hCzero)).mp hx.le
    exact hcompact.isClosed.closure_subset hcl

lemma pathTriple {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hC : Convex ℝ C) (hzero : (0 : X) ∈ interior C) (hb : Bornology.IsBounded C)
    (S : Submodule ℝ X) (hS : 2 ≤ Module.finrank ℝ S)
    (hsym : ∀ x, x ∈ C ↔ -x ∈ C) :
    ∃ a b c : X, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ gauge C a = 1 ∧
      gauge C b = 1 ∧ gauge C c = 1 ∧ a + b + c = 0 := by
  have hrank : 1 < Module.rank ℝ S :=
    Module.one_lt_rank_of_one_lt_finrank hS
  have hc := isConnected_compl_singleton_of_one_lt_rank hrank (0 : S)
  have hnh := mem_interior_iff_mem_nhds.mp hzero
  have hg := continuous_gauge hC hnh
  have hneg := gauge_neg (s := C) (fun x hx => (hsym x).mp hx)
  have hpos (x : S) (hx : x ∈ ({0} : Set S)ᶜ) : 0 < gauge C (x : X) := by
    apply (gauge_pos (absorbent_nhds_zero hnh) (NormedSpace.isVonNBounded_of_isBounded ℝ hb)).mpr
    simpa using hx
  let u : S → X := fun x => (gauge C (x : X))⁻¹ • (x : X)
  have hu (x : S) : u x ∈ S := S.smul_mem _ x.property
  have hone (x : S) (hx : x ∈ ({0} : Set S)ᶜ) : gauge C (u x) = 1 := by
    have hp := hpos x hx
    dsimp [u]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hp.le), smul_eq_mul, inv_mul_cancel₀ hp.ne']
  have hcont : ContinuousOn u ({0} : Set S)ᶜ :=
    ((hg.comp continuous_subtype_val).continuousOn.inv₀
      (fun x hx => (hpos x hx).ne')).smul continuous_subtype_val.continuousOn
  obtain ⟨p, hp⟩ := hc.nonempty
  have hmp : -p ∈ ({0} : Set S)ᶜ := by simpa using hp
  let f : S → ℝ := fun x => gauge C (u p + u x)
  have hf : ContinuousOn f ({0} : Set S)ᶜ :=
    hg.comp_continuousOn (continuousOn_const.add hcont)
  have hfmp : f (-p) = 0 := by
    have h : u (-p) = -u p := by simp [u, hneg]
    simp [f, h]
  have hfp : f p = 2 := by
    dsimp [f]
    rw [← two_smul ℝ, gauge_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul, hone p hp, mul_one]
  have hmid : (1 : ℝ) ∈ Set.Icc (f (-p)) (f p) := by
    rw [hfmp, hfp]
    norm_num
  obtain ⟨q, hq, heq⟩ := hc.isPreconnected.intermediate_value hmp hp hf hmid
  refine ⟨u p, u q, -(u p + u q), hu p, hu q, S.neg_mem (S.add_mem (hu p) (hu q)),
    hone p hp, hone q hq, ?_, add_neg_cancel _⟩
  rw [hneg]
  exact heq

lemma positive_sum {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : LipschitzWith 1 f) (hN : 0 < N) (m : ℝ) (hm : 0 < m)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (hxy : dist x y ≤ m / 4)
    (hy : ¬ ∑ i, f (y i) < (N : ℝ) * (m - m / 4)) :
    0 < ∑ i, f (x i) := by
  have hdist : ∀ i, f (y i) ≤ f (x i) + m / 4 := by
    intro i
    have h : dist (f (x i)) (f (y i)) ≤ m / 4 := by
      apply le_trans (hf.dist_le_mul _ _)
      simpa only [NNReal.coe_one, one_mul] using (dist_le_pi_dist x y i).trans hxy
    rw [Real.dist_eq, abs_le] at h
    linarith [h.1]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdist i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  linarith [not_lt.mp hy, mul_pos hp hm]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_finance_symmetric_body_three_copies.main := by
  intro sectionBound weakLaw separation d K hd hK hsym
  have hprob : IsProbabilityMeasure (uniformOn K) := by
    have hpos : 0 < volume K :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2) (measure_mono interior_subset)
    constructor
    rw [uniformOn, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos.ne' (hK.1.measure_lt_top.ne)]
  have hmem : ∀ᵐ x ∂uniformOn K, x ∈ K :=
    Measure.ae_smul_measure (ae_restrict_mem hK.1.measurableSet) (volume K)⁻¹
  apply separation d K (uniformOn K) hK.1 hprob hmem
  intro f hf htriple
  by_contra! hp
  let m := ∫ x, f x ∂uniformOn K
  have hm : 0 < m := hp
  have hr : 0 < m / 4 := by positivity
  obtain ⟨δ, hδ, hsection⟩ := sectionBound d K hd hK hsym (m / 4) hr
  obtain ⟨N, hN, hsmall⟩ := weakLaw d K hK f hf (m / 4) δ hr hδ
  obtain ⟨S, hdim, hnear⟩ := hsection N hN _ hsmall
  obtain ⟨hconv, hzero, hb, hs, hbd⟩ := productBody d N K hK hsym
  obtain ⟨a, b, c, ha, h₁, h₂, hga, hgb, hgc, hsum⟩ :=
    pathTriple hconv hzero hb S hdim hs
  have good : ∀ x ∈ S, gauge {z : Fin N → EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ K} x = 1 →
      0 < ∑ i, f (x i) := by
    intro x hx hg
    obtain ⟨y, hy, hxy⟩ := hnear x hx hg
    exact positive_sum f hf hN m hm x y hxy hy
  have hnonpos : (∑ i, (f (a i) + f (b i) + f (c i))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact htriple (a i) (hbd a hga i) (b i) (hbd b hgb i) (c i) (hbd c hgc i)
      (congrFun hsum i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hnonpos
  exact (not_lt_of_ge hnonpos) (add_pos (add_pos (good a ha hga) (good b h₁ hgb)) (good c h₂ hgc))

end OMA.R_finance_symmetric_body_three_copies_R1
