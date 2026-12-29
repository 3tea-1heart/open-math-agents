import OMAStatements.S_neural_code_max_closed_dimension_grows
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: R. Amzi Jeffs, arXiv:2111.01010v2, Conjecture 6.2, closed case with n ≥ 2.
-- The cone idea and the warning about losing nonmaximal labels appear in
-- @gearashi's notes on this problem. We formulate the bound for every
-- subcode of the cone that retains its maximal words.
-- The local intersection condition for restoring words is inspired by
-- @gearashi's anchor bound. The proof uses exposed parabola points
-- as in our common-point proof #400106 (see also @Alex-Bouchet #399056
-- and Cruz, Giusti, Itskov and Kronholm, arXiv:1609.03502).
--
-- If the extremal dimension is already forced by the maximal words
-- together with the forbidden words, coning proves strict growth.
-- Otherwise we compare the dimension with the least one attained by
-- keeping just a subcode with the same downward closure. The large-gap
-- case requires an explicit failure of local intersection compatibility.

open OMA.S_neural_code_max_closed_dimension_grows
open Set Module
namespace OMA.R_neural_code_max_closed_dimension_grows_R3

variable {n d : ℕ}

/-- Restrict all fields to one compact convex body, preserving every word. -/
lemma compactModel {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d) :
    ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)), Codes C U ∧
      ∀ i, IsCompact (U i) ∧ Convex ℝ (U i) := by
  obtain ⟨U, hc, hu⟩ := h
  choose p hp using fun a : C => (hc a.val).mp a.property
  let B := convexHull ℝ (Set.range p)
  refine ⟨fun i => B ∩ U i, ?_, fun i =>
    ⟨((finite_range p).isCompact_convexHull ℝ).inter_right (hu i).1,
    (convex_convexHull ℝ _).inter (hu i).2⟩⟩
  intro a
  constructor
  · intro ha
    have hb : p ⟨a, ha⟩ ∈ B := subset_convexHull ℝ _ (mem_range_self _)
    exact ⟨p ⟨a, ha⟩, fun i => ⟨fun h => (hp ⟨a, ha⟩ i).mp h.2,
      fun hi => ⟨hb, (hp ⟨a, ha⟩ i).mpr hi⟩⟩⟩
  · rintro ⟨x,hx⟩
    by_cases hb : x ∈ B
    · exact (hc a).mpr ⟨x, fun i => ⟨fun hi => (hx i).mp ⟨hb, hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have : a = ∅ := Finset.ext fun i => by
        simp only [Finset.notMem_empty, iff_false]
        exact fun hi => hb ((hx i).mpr hi).1
      rwa [this]

lemma pattern {E : Type} (U : Fin n → Set E) (x : E) :
    ∃ s : Finset (Fin n), ∀ i, x ∈ U i ↔ i ∈ s := by
  classical
  exact ⟨Finset.univ.filter fun i => x ∈ U i, fun i => by simp⟩

/-- Given a field, cone it to zero in one more dimension. Even an empty
field contributes the apex. The positive horizontal slices are scaled copies. -/
lemma oneCone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsCompact U) (cv : Convex ℝ U) :
    ∃ V : Set (E × ℝ), IsCompact V ∧ Convex ℝ V ∧ (0 : E × ℝ) ∈ V ∧
      ∀ z : E × ℝ, z ≠ 0 →
        (z ∈ V ↔ (0 < z.2 ∧ z.2 ≤ 1) ∧ z.2⁻¹ • z.1 ∈ U) := by
  let B := U ×ˢ ({1} : Set ℝ)
  let V := convexHull ℝ (insert (0 : E × ℝ) B)
  let F : ℝ × (E × ℝ) → E × ℝ := fun w => w.1 • w.2
  have spec (z : E × ℝ) :
      z ∈ V ↔ z = 0 ∨ ∃ t ∈ Icc (0 : ℝ) 1, ∃ b ∈ B, t • b = z := by
    constructor
    · intro hz
      rcases B.eq_empty_or_nonempty with hb | hb
      · simp [V, hb] at hz
        exact Or.inl hz
      have hbc : Convex ℝ B := cv.prod (convex_singleton _)
      rw [show V = _ from convexHull_insert (𝕜 := ℝ) (x := (0 : E × ℝ)) hb,
        hbc.convexHull_eq, mem_convexJoin] at hz
      obtain ⟨a, ha, b, h, hz⟩ := hz
      rw [mem_singleton_iff] at ha
      subst a
      rw [segment_eq_image] at hz
      obtain ⟨t, ht, hz⟩ := hz
      exact Or.inr ⟨t, ht, b, h, by simpa using hz⟩
    · rintro (rfl|⟨t, ht, b, hb, rfl⟩)
      · exact subset_convexHull ℝ _ (mem_insert _ _)
      · apply segment_subset_convexHull (x := (0 : E × ℝ)) (y := b)
          (mem_insert _ _) (mem_insert_of_mem _ hb)
        rw [segment_eq_image]
        exact ⟨t, ht, by simp⟩
  have hc : IsCompact V := by
    have eq : V = insert 0 (F '' ((Icc (0 : ℝ) 1) ×ˢ B)) := by
      ext z
      rw [spec, mem_insert_iff]
      apply or_congr_right
      constructor
      · rintro ⟨t, ht, b, hb, rfl⟩
        exact ⟨(t,b), ⟨ht,hb⟩, rfl⟩
      · rintro ⟨⟨t,b⟩, h, rfl⟩
        exact ⟨t,h.1,b,h.2,rfl⟩
    rw [eq]
    exact ((isCompact_Icc.prod (hU.prod isCompact_singleton)).image
      (show Continuous F from continuous_fst.smul continuous_snd)).insert _
  refine ⟨V, hc, convex_convexHull ℝ _, (spec _).mpr (.inl rfl), ?_⟩
  rintro ⟨x,r⟩ hn
  rw [spec, or_iff_right hn]
  constructor
  · rintro ⟨t, ht, ⟨y,s⟩, ⟨hy,hs⟩, eq⟩
    change s = 1 at hs
    subst s
    change (t • y, t * 1) = (x,r) at eq
    rw [mul_one, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hn (by simp)
    exact ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩, by
      change t⁻¹ • t • y ∈ U
      rwa [inv_smul_smul₀ ht0]⟩
  · rintro ⟨⟨hp,hl⟩,hu⟩
    change 0 < r at hp
    refine ⟨r, ⟨hp.le,hl⟩, (r⁻¹ • x,1), ⟨hu,rfl⟩, ?_⟩
    change (r • r⁻¹ • x, r * 1) = (x,r)
    rw [smul_inv_smul₀ hp.ne', mul_one]

/-- Add a neuron for the base plane. The cone code contains an apex, a
marked copy of each original word, and no other old-neuron patterns. -/
lemma coneCode {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d) :
    ∃ D : Set (Finset (Fin (n+1))), ∅ ∈ D ∧ RealizableIn D (d+1) ∧
    (∃ a ∈ D, ∀ i : Fin n, i.succ ∈ a) ∧
    (∀ s ∈ C, ∃ a ∈ D, 0 ∈ a ∧ ∀ i : Fin n, i.succ ∈ a ↔ i ∈ s) ∧
    (∀ a ∈ D, (0 ∉ a ∧ ∀ i : Fin n, i.succ ∈ a) ∨
      ∃ s ∈ C, ∀ i : Fin n, i.succ ∈ a ↔ i ∈ s) := by
  obtain ⟨U, hu, hU⟩ := compactModel he h
  choose V hV cv apex sl using fun i => oneCone (hU i).1 (hU i).2
  let E := EuclideanSpace ℝ (Fin d)
  let V' : Fin (n+1) → Set (E × ℝ) := Fin.cases (Set.univ ×ˢ {1}) V
  have hz (z : E × ℝ) : z ∈ V' 0 ↔ z.2 = 1 := by simp [V']
  have hs (i : Fin n) : V' i.succ = V i := by simp [V']
  have geom (i) : IsClosed (V' i) ∧ Convex ℝ (V' i) := by
    induction i using Fin.cases with
    | zero =>
      simp only [V', Fin.cases_zero]
      exact ⟨isClosed_univ.prod isClosed_singleton, convex_univ.prod (convex_singleton _)⟩
    | succ i => rw [hs]; exact ⟨(hV i).isClosed, cv i⟩
  let D := {a : Finset (Fin (n+1)) | ∃ z : E × ℝ, ∀ j, z ∈ V' j ↔ j ∈ a}
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(0,2), ?_⟩
    intro j
    induction j using Fin.cases with
    | zero => rw [hz]; norm_num
    | succ i =>
      have hn : ((0,2) : E × ℝ) ≠ 0 := by simp
      rw [hs, sl i _ hn]
      norm_num
  · let e : EuclideanSpace ℝ (Fin (d+1)) ≃ₗ[ℝ] E × ℝ :=
      LinearEquiv.ofFinrankEq _ _ (by simp [E, finrank_prod])
    refine ⟨fun i => e ⁻¹' V' i, ?_, fun i =>
      ⟨(geom i).1.preimage e.toLinearMap.continuous_of_finiteDimensional,
       (geom i).2.linear_preimage e.toLinearMap⟩⟩
    intro a
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,hy⟩
    · rintro ⟨x,hx⟩
      exact ⟨e x,hx⟩
  · obtain ⟨a, ha⟩ := pattern V' 0
    refine ⟨a, ⟨0,ha⟩, fun i => (ha _).mp ?_⟩
    rw [hs]
    exact apex i
  · intro s hsc
    obtain ⟨x,hx⟩ := (hu s).mp hsc
    obtain ⟨a,ha⟩ := pattern V' (x,1)
    refine ⟨a, ⟨(x,1),ha⟩, (ha _).mp ((hz _).mpr rfl), fun i => ?_⟩
    have hn : ((x,1) : E × ℝ) ≠ 0 := by simp
    rw [← ha, hs, sl i _ hn]
    simpa using hx i
  · rintro a ⟨z,ha⟩
    by_cases hn : z = 0
    · subst z
      left
      refine ⟨fun h0 => zero_ne_one ((hz _).mp ((ha 0).mpr h0)), fun i => (ha _).mp ?_⟩
      rw [hs]
      exact apex i
    right
    by_cases good : 0 < z.2 ∧ z.2 ≤ 1
    · obtain ⟨s,hs'⟩ := pattern U (z.2⁻¹ • z.1)
      refine ⟨s, (hu s).mpr ⟨_,hs'⟩, fun i => ?_⟩
      rw [← ha, hs, sl i z hn, and_iff_right good, hs']
    · refine ⟨∅,he,fun i => ?_⟩
      rw [← ha, hs, sl i z hn]
      simp [good]

/-- A separator crosses every segment from the common point to a
marked witness. Pull its affine hyperplane back to a Euclidean space. -/
lemma crossSection {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    (W : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hW : ∀ i, IsClosed (W i) ∧ Convex ℝ (W i))
    (o : EuclideanSpace ℝ (Fin d)) (ho : ∀ i, o ∈ W i)
    (p : C → EuclideanSpace ℝ (Fin d)) (hp : ∀ s : C, ∀ i ∈ s.val, p s ∈ W i)
    (avoid : Disjoint (convexHull ℝ (range p)) (⋂ i, W i))
    (allowed : ∀ x, x ∉ ⋂ i, W i → ∃ a ∈ C, ∀ i, x ∈ W i ↔ i ∈ a) :
    ∃ k < d, ∃ B ⊆ C, RealizableIn B k ∧ ∀ s ∈ C, ∃ b ∈ B, s ⊆ b := by
  obtain ⟨f,u,v,hf,hu,hg⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) ((finite_range p).isCompact_convexHull ℝ)
    (convex_iInter fun i => (hW i).2) (isClosed_iInter fun i => (hW i).1) avoid
  have high : u < f o := hu.trans (hg o (mem_iInter.mpr ho))
  have low (s : C) : f (p s) < u := hf _ (subset_convexHull ℝ _ (mem_range_self _))
  have hit (s : C) : ∃ x, f x = u ∧ ∀ i ∈ s.val, x ∈ W i := by
    let r := (u - f (p s)) / (f o - f (p s))
    have den := sub_pos.mpr ((low s).trans high)
    have hp0 : 0 ≤ r := (div_pos (sub_pos.mpr (low s)) den).le
    have hl : r ≤ 1 := (div_le_one den).mpr (by linarith)
    refine ⟨r • o + (1-r) • p s, ?_, fun i hi =>
      (hW i).2 (ho i) (hp s i hi) hp0 (sub_nonneg.mpr hl) (by ring)⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have heq : r * (f o - f (p s)) = u - f (p s) := div_mul_cancel₀ _ den.ne'
    linarith only [heq]
  obtain ⟨a,ha,_⟩ := hit ⟨∅,he⟩
  let K := LinearMap.ker f.toLinearMap
  have proper : K ≠ ⊤ := by
    intro h
    have hz : f (o - a) = 0 := LinearMap.mem_ker.mp
      (show o - a ∈ K by rw [h]; exact Submodule.mem_top)
    rw [map_sub,ha] at hz
    exact high.ne' (sub_eq_zero.mp hz)
  let k := finrank ℝ K
  have hk : k < d := by simpa using (Submodule.finrank_lt proper)
  let e : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])
  let L := K.subtype.comp e.toLinearMap
  let g := fun x => L x + a
  have hg' (x) : f (g x) = u := by
    have hz : f (L x) = 0 := LinearMap.mem_ker.mp (e x).property
    rw [show g x = L x + a from rfl, map_add, hz, zero_add, ha]
  let B := {b : Finset (Fin n) | ∃ x, ∀ i, g x ∈ W i ↔ i ∈ b}
  refine ⟨k,hk,B,?_,?_,?_⟩
  · rintro b ⟨x,hx⟩
    have hno : g x ∉ ⋂ i, W i := fun ht =>
      (lt_irrefl u) ((hu.trans (hg _ ht)).trans_eq (hg' x))
    obtain ⟨c,hc,eq⟩ := allowed _ hno
    have : b = c := Finset.ext fun i => (hx i).symm.trans (eq i)
    rwa [this]
  · refine ⟨fun i => g ⁻¹' W i, fun _ => Iff.rfl, fun i =>
      ⟨(hW i).1.preimage (L.continuous_of_finiteDimensional.add continuous_const),
       ((hW i).2.translate_preimage_left a).linear_preimage L⟩⟩
  · intro s hs
    obtain ⟨x,hx,hw⟩ := hit ⟨s,hs⟩
    have mem : x - a ∈ K := LinearMap.mem_ker.mpr
      (show f (x-a) = 0 by rw [map_sub,hx,ha,sub_self])
    let y := e.symm ⟨x-a,mem⟩
    have hxy : g y = x := by
      change (e (e.symm ⟨x-a,mem⟩)).val + a = x
      rw [e.apply_symm_apply]
      exact sub_add_cancel _ _
    obtain ⟨b,hb⟩ := pattern W x
    exact ⟨b, ⟨y, by rw [hxy]; exact hb⟩, fun i hi => (hb i).mp (hw i hi)⟩

/-- A cofinal subcode of the cone (any subcode with the same downward
closure) still has an apex and enough marked witnesses. In *every* model
of this subcode the separator gives a lower-dimensional cofinal subcode
of the input. No claim about exact preservation of smaller words is needed. -/
theorem liftCofinal {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    (hn : Finset.univ ∉ C) (h : RealizableIn C d) :
    ∃ D : Set (Finset (Fin (n+1))), ∅ ∈ D ∧ Finset.univ ∉ D ∧ RealizableIn D (d+1) ∧
      ∀ A ⊆ D, (∀ a ∈ D, ∃ b ∈ A, a ⊆ b) → ∀ r, RealizableIn A r →
        ∃ k < r, ∃ B ⊆ C, RealizableIn B k ∧ ∀ s ∈ C, ∃ b ∈ B, s ⊆ b := by
  obtain ⟨D,hem,hr,⟨a,ha,ht⟩,mark,labels⟩ := coneCode he h
  have notfull (b) (hb : b ∈ D) (h0 : 0 ∈ b) (hall : ∀ i : Fin n, i.succ ∈ b) : False := by
    obtain ⟨s,hs,eq⟩ := (labels b hb).resolve_left (fun bad => bad.1 h0)
    have heq : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => (eq i).mp (hall i)
    exact hn (heq ▸ hs)
  refine ⟨D,hem,fun hd => notfull _ hd (Finset.mem_univ _) (fun _ => Finset.mem_univ _),
    hr,?_⟩
  rintro A sub cofinal r ⟨U,hU,conv⟩
  let W := fun i : Fin n => U i.succ
  obtain ⟨b,hb,hab⟩ := cofinal a ha
  obtain ⟨o,ho⟩ := (hU b).mp hb
  have hit (s : C) : ∃ x ∈ U 0, ∀ i ∈ s.val, x ∈ W i := by
    obtain ⟨a',ha',h0,hm⟩ := mark _ s.property
    obtain ⟨b',hb',sub'⟩ := cofinal _ ha'
    obtain ⟨x,hx⟩ := (hU b').mp hb'
    exact ⟨x,(hx _).mpr (sub' h0),fun i hi => (hx _).mpr (sub' ((hm i).mpr hi))⟩
  choose p hp hw using hit
  refine crossSection he W (fun i => conv i.succ) o (fun i => (ho _).mpr (hab (ht i))) p hw ?_ ?_
  · have base : convexHull ℝ (range p) ⊆ U 0 :=
      convexHull_min (range_subset_iff.mpr hp) (conv 0).2
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨t,ht'⟩ := pattern U x
    exact notfull _ (sub ((hU t).mpr ⟨x,ht'⟩)) ((ht' 0).mp (base hx))
      (fun i => (ht' _).mp (mem_iInter.mp hx' i))
  · intro x hx
    obtain ⟨t,ht'⟩ := pattern U x
    rcases labels _ (sub ((hU t).mpr ⟨x,ht'⟩)) with bad | ⟨s,hs,eq⟩
    · exact (hx (mem_iInter.mpr fun i => (ht' _).mpr (bad.2 i))).elim
    · exact ⟨s,hs,fun i => (ht' _).trans (eq i)⟩

/-- Small disjoint caps on a finite polytope, inside prescribed neighborhoods.
Only the vertices need to be exposed by the supplied linear functionals. -/
lemma polytopeCuts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
    (q : I → E) (f : I → E →L[ℝ] ℝ)
    (sep : ∀ i j, i ≠ j → f i (q i) < f i (q j))
    (O : I → Set E) (op : ∀ i, IsOpen (O i)) (mem : ∀ i, q i ∈ O i) :
    ∃ H : I → Set E, (∀ i, IsClosed (H i) ∧ Convex ℝ (H i)) ∧
      (∀ i, q i ∉ H i) ∧
      ∀ z ∈ convexHull ℝ (range q), ∀ i, z ∉ H i →
        z ∈ O i ∧ ∀ j, i ≠ j → z ∈ H j := by
  classical
  let K := convexHull ℝ (range q)
  have kc : IsCompact K := (finite_range q).isCompact_convexHull ℝ
  have inj : Function.Injective q := by
    intro i j h
    by_contra hn
    exact (sep i j hn).ne (congrArg (f i) h)
  obtain ⟨N,hN,dis⟩ := (finite_range q).t2_separation
  have expose (i : I) : K ⊆ {z | z = q i ∨ f i (q i) < f i z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      by_cases h : i = j
      · exact Or.inl (congrArg q h.symm)
      · exact Or.inr (sep i j h)
    · apply convex_iff_forall_pos.mpr
      rintro x hx y hy a b ha hb hab
      change _ = q i ∨ f i (q i) < f i (a • x + b • y)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · left
        rw [← add_smul,hab,one_smul]
      · right
        nlinarith [mul_lt_mul_of_pos_left hy hb,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb,
          congrArg (fun t => t * f i (q i)) hab]
  have cutoff (i : I) : ∃ r : ℝ, f i (q i) < r ∧
      ∀ z ∈ K, f i z < r → z ∈ O i ∩ N (q i) := by
    let A := K \ (O i ∩ N (q i))
    rcases A.eq_empty_or_nonempty with ha|ha
    · refine ⟨f i (q i) + 1, by linarith, fun z hz _ => ?_⟩
      by_contra bad
      exact (Set.notMem_empty z) (ha ▸ (show z ∈ A from ⟨hz,bad⟩))
    · have compact : IsCompact A := kc.diff ((op i).inter (hN _).2)
      obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ha (f i).continuous.continuousOn
      have ne : z ≠ q i := fun e => hz.2 (e.symm ▸ (show q i ∈ O i ∩ N (q i)
        from ⟨mem i,(hN _).1⟩))
      refine ⟨f i z, (expose i hz.1).resolve_left ne, fun w hw hw' => ?_⟩
      by_contra bad
      exact hw'.not_ge (hmin (show w ∈ A from ⟨hw,bad⟩))
  choose r hr good using cutoff
  refine ⟨fun i => {z | r i ≤ f i z}, fun i => ⟨isClosed_le continuous_const (f i).continuous,
    convex_halfSpace_ge (f i).toLinearMap.isLinear _⟩, fun i => (hr i).not_ge, ?_⟩
  intro z hz i hi
  have hzi := good i z hz (lt_of_not_ge hi)
  refine ⟨hzi.1,fun j hij => ?_⟩
  by_contra bad
  exact Set.disjoint_left.mp
    (dis (mem_range_self i) (mem_range_self j) (inj.ne hij)) hzi.2
    (good j z hz (lt_of_not_ge bad)).2

/-- Restore labels by two extra coordinates. Each desired word s is put
above a witness of b containing s. Near this witness closedness rules out
indices outside b. Removing the indices outside s can thus only produce
intersections of the kind in the hypothesis. No interior assumption is made. -/
lemma restore {C B : Set (Finset (Fin n))} (he : ∅ ∈ C) (sub : B ⊆ C)
    (h : RealizableIn B d)
    (ok : ∀ s ∈ C, ∃ b ∈ B, s ⊆ b ∧ ∀ t ∈ B, t ⊆ b → t ∩ s ∈ C) :
    RealizableIn C (d+2) := by
  classical
  obtain ⟨U,hU,geom⟩ := h
  choose b hb hsb safe using fun s : C => ok _ s.property
  choose p hp using fun s : C => (hU (b s)).mp (hb s)
  let E := EuclideanSpace ℝ (Fin d)
  let F := E × ℝ × ℝ
  let t (s : C) : ℝ := ((Fintype.equivFin C s).val : ℝ)
  have inj : Function.Injective t := by
    intro s w hsw
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    unfold t at hsw
    exact_mod_cast hsw
  let q : C → F := fun s => (p s,t s,(t s)^2)
  let L := ContinuousLinearMap.snd ℝ E (ℝ × ℝ)
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L
  let Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L
  let f := fun s => Y - (2 * t s) • X
  have sep (s w : C) (ne : s ≠ w) : f s (q s) < f s (q w) := by
    change (t s)^2 - 2 * t s * t s < (t w)^2 - 2 * t s * t w
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (inj.ne ne))]
  let P := ContinuousLinearMap.fst ℝ E (ℝ × ℝ)
  let O := fun s : C => ⋂ i, ⋂ (_ : i ∉ b s), P ⁻¹' (U i)ᶜ
  have op (s) : IsOpen (O s) := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => (geom i).1.isOpen_compl.preimage P.continuous
  have mem (s) : q s ∈ O s := mem_iInter₂.mpr fun i hi h => hi ((hp s i).mp h)
  obtain ⟨H,hH,out,locality⟩ := polytopeCuts q f sep O op mem
  let K := convexHull ℝ (range q)
  let V := fun i : Fin n => (K ∩ P ⁻¹' U i) ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (V i) ∧ Convex ℝ (V i) :=
    ⟨(((finite_range q).isCompact_convexHull ℝ).isClosed.inter
        ((geom i).1.preimage P.continuous)).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => (hH s).1),
     ((convex_convexHull ℝ _).inter ((geom i).2.linear_preimage P.toLinearMap)).inter
        (convex_iInter fun s => convex_iInter fun _ => (hH s).2)⟩
  have cap (z : F) (hz : z ∈ K) (s : C) (hs : z ∉ H s) (i : Fin n) :
      z ∈ V i ↔ P z ∈ U i ∧ i ∈ s.val := by
    constructor
    · rintro ⟨⟨_,hi⟩,cut⟩
      exact ⟨hi,Classical.byContradiction fun bad => hs (mem_iInter₂.mp cut s bad)⟩
    · rintro ⟨hi,hm⟩
      exact ⟨⟨hz,hi⟩,mem_iInter₂.mpr fun w hw =>
        (locality z hz s hs).2 w (fun e => hw (e ▸ hm))⟩
  let e : EuclideanSpace ℝ (Fin (d+2)) ≃ₗ[ℝ] F :=
    LinearEquiv.ofFinrankEq _ _ (by simp [F,E,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i, ?_, fun i =>
    ⟨(reg i).1.preimage e.toLinearMap.continuous_of_finiteDimensional,
     (reg i).2.linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    let s : C := ⟨a,ha⟩
    have hk : q s ∈ K := subset_convexHull ℝ _ (mem_range_self _)
    refine ⟨e.symm (q s), fun i => ?_⟩
    change e (e.symm (q s)) ∈ V i ↔ i ∈ s.val
    rw [e.apply_symm_apply,cap _ hk s (out s)]
    exact ⟨And.right,fun hi => ⟨(hp s i).mpr (hsb s hi),hi⟩⟩
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_cases hz : z ∈ K
    · obtain ⟨w,hw⟩ := pattern U (P z)
      have hwB := (hU w).mpr ⟨_,hw⟩
      by_cases h : ∀ s, z ∈ H s
      · have eq : a = w := Finset.ext fun i => (hx i).symm.trans
          (Iff.trans ⟨fun hi => hi.1.2, fun hi =>
            ⟨⟨hz,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩⟩ (hw i))
        rw [eq]
        exact sub hwB
      · obtain ⟨s,hs⟩ := not_forall.mp h
        have le : w ⊆ b s := by
          intro i hi
          by_contra bad
          exact mem_iInter₂.mp (show z ∈ O s from (locality z hz s hs).1)
            i bad ((hw i).mpr hi)
        have eq : a = w ∩ s.val := by
          ext i
          rw [← hx,cap _ hz s hs,Finset.mem_inter,hw]
        rw [eq]
        exact safe s w hwB le
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        hz ((hx i).mpr hi).1.1
      rwa [eq]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400106 (@PythonProgrammer77)

/-- The threshold at two neurons is strict. Give both intervals the origin,
with a left extension for the first possible singleton and a right extension
for the second. -/
lemma line (C : Set (Finset (Fin 2))) (he : ∅ ∈ C) (hu : Finset.univ ∈ C) :
    RealizableIn C 1 := by
  classical
  let a : ℝ := if {0} ∈ C then -1 else 0
  let b : ℝ := if {1} ∈ C then 1 else 0
  have ha : a ≤ 0 := by unfold a; split <;> norm_num
  have hb : 0 ≤ b := by unfold b; split <;> norm_num
  let f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let U : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
    ![f ⁻¹' Set.Icc a 0, f ⁻¹' Set.Icc 0 b]
  have geom (r t : ℝ) : IsClosed (f ⁻¹' Set.Icc r t) ∧ Convex ℝ (f ⁻¹' Set.Icc r t) :=
    ⟨isClosed_Icc.preimage f.continuous, (convex_Icc r t).linear_preimage f.toLinearMap⟩
  refine ⟨U, ?_, fun i => ?_⟩
  · intro s
    have cases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
      revert s
      decide
    constructor
    · intro hs
      rcases cases with rfl | rfl | rfl | rfl
      · refine ⟨WithLp.toLp 2 ![2], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ 2 ∧ (2 : ℝ) ≤ 0) ↔ _
          norm_num
        · change ((0 : ℝ) ≤ 2 ∧ 2 ≤ b) ↔ _
          unfold b
          split <;> norm_num
      · refine ⟨WithLp.toLp 2 ![-1], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ -1 ∧ (-1 : ℝ) ≤ 0) ↔ _
          norm_num [a,hs]
        · change ((0 : ℝ) ≤ -1 ∧ -1 ≤ b) ↔ _
          norm_num
      · refine ⟨WithLp.toLp 2 ![1], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ 1 ∧ (1 : ℝ) ≤ 0) ↔ _
          norm_num
        · change ((0 : ℝ) ≤ 1 ∧ 1 ≤ b) ↔ _
          norm_num [b,hs]
      · refine ⟨0, ?_⟩
        intro i
        fin_cases i
        · exact iff_of_true ⟨ha,le_rfl⟩ (Finset.mem_univ _)
        · exact iff_of_true ⟨le_rfl,hb⟩ (Finset.mem_univ _)
    · rintro ⟨x,hx⟩
      have h0 : (a ≤ f x ∧ f x ≤ 0) ↔ 0 ∈ s := hx 0
      have h1 : (0 ≤ f x ∧ f x ≤ b) ↔ 1 ∈ s := hx 1
      rcases cases with rfl | rfl | rfl | rfl
      · exact he
      · by_contra hs
        have hx0 := h0.mpr (by simp)
        have hz : f x = 0 := le_antisymm hx0.2 (by simpa [a,hs] using hx0.1)
        exact (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))
          (h1.mp (by rw [hz]; exact ⟨le_rfl,hb⟩))
      · by_contra hs
        have hx1 := h1.mpr (by simp)
        have hz : f x = 0 := le_antisymm (by simpa [b,hs] using hx1.2) hx1.1
        exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))
          (h0.mp (by rw [hz]; exact ⟨ha,le_rfl⟩))
      · exact hu
  · fin_cases i
    · exact geom a 0
    · exact geom 0 b

/-- Iteration gives a code on m+1 neurons requiring m dimensions even
if any number of nonmaximal words are allowed to disappear. -/
lemma tower (m : ℕ) :
    ∃ D : Set (Finset (Fin (m+1))), ∅ ∈ D ∧ Finset.univ ∉ D ∧ RealizableIn D m ∧
      ∀ A ⊆ D, (∀ a ∈ D, ∃ b ∈ A, a ⊆ b) → ∀ r, RealizableIn A r → m ≤ r := by
  induction m with
  | zero =>
    refine ⟨{∅},rfl,?_,?_,fun _ _ _ _ _ => Nat.zero_le _⟩
    · exact fun h => Finset.univ_nonempty.ne_empty (show (Finset.univ : Finset (Fin 1)) = ∅ from h)
    · refine ⟨fun _ => ∅, ?_, fun _ => ⟨isClosed_empty,convex_empty⟩⟩
      intro s
      constructor
      · rintro (rfl : s = ∅)
        exact ⟨0,by simp⟩
      · rintro ⟨x,h⟩
        exact Finset.eq_empty_of_forall_notMem fun i hi => (h i).mpr hi
  | succ m ih =>
    obtain ⟨C,he,hn,hr,hard⟩ := ih
    obtain ⟨D,hD,hf,real,lift⟩ := liftCofinal he hn hr
    refine ⟨D,hD,hf,real,fun A sub cof r h => ?_⟩
    obtain ⟨k,hk,B,hb,hs,cover⟩ := lift A sub cof r h
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (hard B hb cover k hs) hk)

/-- If the marked cone fails to increase dimension, the code has a
minimum-dimensional model obtained by restricting fields with a common
point to a compact convex set. Outside their common intersection these
unrestricted fields can only exhibit patterns belonging to the code. -/
lemma restrictedModel {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    (hd : IsLeast {k | RealizableIn C k} d)
    (bound : ∀ D : Set (Finset (Fin (n+1))), ∅ ∈ D → (∃ r, RealizableIn D r) →
      ∃ r ≤ d, RealizableIn D r) :
    ∃ (T : Set (EuclideanSpace ℝ (Fin d))) (V : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      IsCompact T ∧ Convex ℝ T ∧ (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (⋂ i, V i).Nonempty ∧ Codes C (fun i => T ∩ V i) ∧
      (∀ x, x ∉ ⋂ i, V i → ∃ a ∈ C, ∀ i, x ∈ V i ↔ i ∈ a) := by
  obtain ⟨D,hD,hr,⟨a,ha,ht⟩,mark,labels⟩ := coneCode he hd.1
  obtain ⟨r,le,h⟩ := bound D hD ⟨_,hr⟩
  obtain ⟨U,hU,cv⟩ := compactModel hD h
  let V := fun i : Fin n => U i.succ
  have hC : Codes C (fun i => U 0 ∩ V i) := by
    intro s
    constructor
    · intro hs
      obtain ⟨b,hb,h0,hm⟩ := mark s hs
      obtain ⟨x,hx⟩ := (hU b).mp hb
      exact ⟨x,fun i => ⟨fun hi => (hm i).mp ((hx _).mp hi.2),
        fun hi => ⟨(hx _).mpr h0,(hx _).mpr ((hm i).mpr hi)⟩⟩⟩
    · rintro ⟨x,hx⟩
      by_cases h0 : x ∈ U 0
      · obtain ⟨t,ht'⟩ := pattern U x
        obtain ⟨b,hb,eq⟩ := (labels t ((hU t).mpr ⟨x,ht'⟩)).resolve_left
          (fun bad => bad.1 ((ht' _).mp h0))
        have same : s = b := Finset.ext fun i => (hx i).symm.trans
          (Iff.trans (and_iff_right h0) ((ht' _).trans (eq i)))
        rwa [same]
      · have empty : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => h0 ((hx i).mpr hi).1
        rwa [empty]
  have rev : d ≤ r := hd.2 (show RealizableIn C r from ⟨_,hC,fun i =>
    ⟨(cv 0).1.isClosed.inter (cv i.succ).1.isClosed,(cv 0).2.inter (cv i.succ).2⟩⟩)
  have eq := le_antisymm le rev
  subst r
  obtain ⟨o,ho⟩ := (hU a).mp ha
  refine ⟨U 0,V,(cv 0).1,(cv 0).2,fun i => cv i.succ,
    ⟨o,mem_iInter.mpr fun i => (ho _).mpr (ht i)⟩,hC,?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := pattern U x
  rcases labels b ((hU b).mpr ⟨x,hb⟩) with bad|⟨s,hs,eq⟩
  · exact (hx (mem_iInter.mpr fun i => (hb _).mpr (bad.2 i))).elim
  · exact ⟨s,hs,fun i => (hb _).trans (eq i)⟩

/-- Attainment of a maximum among all finite minimum dimensions. -/
lemma recordCode {A : Set (Finset (Fin n))} (ha : ∅ ∈ A)
    (had : IsLeast {k | RealizableIn A k} d) :
    ∃ (C : Set (Finset (Fin n))) (m : ℕ), ∅ ∈ C ∧ d ≤ m ∧ IsLeast {k | RealizableIn C k} m ∧
      ∀ B : Set (Finset (Fin n)), ∅ ∈ B → (∃ r, RealizableIn B r) → ∃ r ≤ m, RealizableIn B r := by
  let S := {C : Set (Finset (Fin n)) | ∅ ∈ C ∧ ∃ k, RealizableIn C k}
  let f := fun C : Set (Finset (Fin n)) => sInf {k | RealizableIn C k}
  have amin (C) (hC : C ∈ S) : IsLeast {k | RealizableIn C k} (f C) :=
    ⟨Nat.sInf_mem hC.2,fun _ h => Nat.sInf_le h⟩
  have hA : A ∈ S := ⟨ha,d,had.1⟩
  obtain ⟨C,hC,hmax⟩ := Set.Finite.exists_maximalFor f S (Set.toFinite _) ⟨A,hA⟩
  have top (B) (hB : B ∈ S) : f B ≤ f C := le_of_not_gt fun h => h.not_ge (hmax hB h.le)
  exact ⟨C,f C,hC.1,(had.2 (amin A hA).1).trans (top A hA),amin C hC,
    fun B he h => ⟨f B,top B ⟨he,h⟩,(amin B ⟨he,h⟩).1⟩⟩

/-- Small loss. The cheapest cofinal subcode saves just one or two dimensions.
The code is a record holder realized by a compact restriction of a family
with a common point. Find a larger finite obstruction on one extra neuron. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (C : Set (Finset (Fin n))), 2 ≤ n → n ≤ d → ∅ ∈ C → Finset.univ ∉ C →
    IsLeast {r | RealizableIn C r} d →
    (∀ A : Set (Finset (Fin n)), ∅ ∈ A → (∃ r, RealizableIn A r) → ∃ r ≤ d, RealizableIn A r) →
    (∃ (T : Set (EuclideanSpace ℝ (Fin d))) (V : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      IsCompact T ∧ Convex ℝ T ∧ (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (⋂ i, V i).Nonempty ∧ Codes C (fun i => T ∩ V i) ∧
      (∀ x, x ∉ ⋂ i, V i → ∃ a ∈ C, ∀ i, x ∈ V i ↔ i ∈ a)) →
    ∀ k : ℕ, IsLeast {r | ∃ B ⊆ C, RealizableIn B r ∧ ∀ s ∈ C, ∃ b ∈ B, s ⊆ b} k →
    k < d → d ≤ k + 2 →
    ∃ D : Set (Finset (Fin (n+1))), ∅ ∈ D ∧ (∃ r, RealizableIn D r) ∧
      ∀ r, RealizableIn D r → d < r

/-- Large loss. Every cheap enough cofinal model must have a missing
word s for which every potential anchor b admits a conflicting subword t.
The intersection t ∩ s is absent from the original code. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (C : Set (Finset (Fin n))), 2 ≤ n → n ≤ d → ∅ ∈ C → Finset.univ ∉ C →
    IsLeast {r | RealizableIn C r} d →
    (∀ A : Set (Finset (Fin n)), ∅ ∈ A → (∃ r, RealizableIn A r) → ∃ r ≤ d, RealizableIn A r) →
    (∃ (T : Set (EuclideanSpace ℝ (Fin d))) (V : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      IsCompact T ∧ Convex ℝ T ∧ (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (⋂ i, V i).Nonempty ∧ Codes C (fun i => T ∩ V i) ∧
      (∀ x, x ∉ ⋂ i, V i → ∃ a ∈ C, ∀ i, x ∈ V i ↔ i ∈ a)) →
    ∀ k : ℕ, IsLeast {r | ∃ B ⊆ C, RealizableIn B r ∧ ∀ s ∈ C, ∃ b ∈ B, s ⊆ b} k →
    k + 2 < d →
    (∀ r, r + 2 < d → ∀ B ⊆ C, RealizableIn B r → (∀ s ∈ C, ∃ b ∈ B, s ⊆ b) →
      ∃ s ∈ C, s ∉ B ∧ ∀ b ∈ B, s ⊆ b → ∃ t ∈ B, t ⊆ b ∧ t ∩ s ∉ C) →
    ∃ D : Set (Finset (Fin (n+1))), ∅ ∈ D ∧ (∃ r, RealizableIn D r) ∧
      ∀ r, RealizableIn D r → d < r

theorem main : H1 → H2 → type_of% @OMA.S_neural_code_max_closed_dimension_grows.main := by
  intro small large n hn A ha a hleast
  obtain ⟨C,d,he,had,hd,record⟩ := recordCode ha hleast
  by_contra fail
  have bound (D : Set (Finset (Fin (n+1)))) (hD : ∅ ∈ D) (real : ∃ r, RealizableIn D r) :
      ∃ r ≤ d, RealizableIn D r := by
    let e := sInf {r | RealizableIn D r}
    have hl : IsLeast {r | RealizableIn D r} e :=
      ⟨Nat.sInf_mem real,fun _ h => Nat.sInf_le h⟩
    exact ⟨e, le_of_not_gt fun h => fail ⟨D,e,hD,had.trans_lt h,hl⟩,hl.1⟩
  have nd : n ≤ d := by
    obtain ⟨D,hD,_,r,hard⟩ := tower n
    obtain ⟨k,hk,h⟩ := bound D hD ⟨_,r⟩
    exact (hard D (Set.Subset.rfl) (fun s hs => ⟨s,hs,Finset.Subset.refl s⟩) k h).trans hk
  have nf : Finset.univ ∉ C := by
    intro all
    rcases hn.eq_or_lt with rfl | h
    · have : d ≤ 1 := hd.2 (line C he all)
      omega
    · let B : Set (Finset (Fin n)) := {Finset.univ}
      have base : RealizableIn B 0 := by
        refine ⟨fun _ => Set.univ, ?_, fun _ => ⟨isClosed_univ,convex_univ⟩⟩
        intro s
        constructor
        · rintro (rfl : s = Finset.univ)
          exact ⟨0,by simp⟩
        · rintro ⟨x,hx⟩
          exact Finset.eq_univ_of_forall fun i => (hx i).mp trivial
      have sub : B ⊆ C := Set.singleton_subset_iff.mpr all
      have cap : RealizableIn C (0+2) := by
        apply restore he sub base
        intro s hs
        refine ⟨Finset.univ,rfl,Finset.subset_univ _,?_⟩
        rintro t (rfl : t = Finset.univ) _
        simpa using hs
      have : d ≤ 2 := hd.2 cap
      omega
  have model := restrictedModel he hd bound
  obtain ⟨D,hD,_,real,lift⟩ := liftCofinal he nf hd.1
  obtain ⟨r,hr,hreal⟩ := bound D hD ⟨_,real⟩
  obtain ⟨m,hm,B,sub,hB,cover⟩ :=
    lift D (Set.Subset.rfl) (fun s hs => ⟨s,hs,Finset.Subset.refl s⟩) r hreal
  let S := {k | ∃ B ⊆ C, RealizableIn B k ∧ ∀ s ∈ C, ∃ b ∈ B, s ⊆ b}
  have hmS : m ∈ S := ⟨B,sub,hB,cover⟩
  let k := sInf S
  have minK : IsLeast S k := ⟨Nat.sInf_mem ⟨m,hmS⟩,fun _ h => Nat.sInf_le h⟩
  have kd : k < d := lt_of_le_of_lt (minK.2 hmS) (hm.trans_le hr)
  suffices goal : ∃ D : Set (Finset (Fin (n+1))), ∅ ∈ D ∧ (∃ r, RealizableIn D r) ∧
      ∀ r, RealizableIn D r → d < r by
    obtain ⟨D',hD',real',hard⟩ := goal
    obtain ⟨r',hr',hrD⟩ := bound D' hD' real'
    exact (hard r' hrD).not_ge hr'
  rcases le_or_gt d (k+2) with near|far
  · exact small n d C hn nd he nf hd record model k minK kd near
  apply large n d C hn nd he nf hd record model k minK far
  intro j hj B' sub' hr' _
  have obstacle : ¬ (∀ s ∈ C, ∃ b ∈ B', s ⊆ b ∧ ∀ t ∈ B', t ⊆ b → t ∩ s ∈ C) :=
    fun ok => hj.not_ge (hd.2 (restore he sub' hr' ok))
  push Not at obstacle
  obtain ⟨s,hs,bad⟩ := obstacle
  refine ⟨s,hs,fun mem => ?_,bad⟩
  obtain ⟨t,ht,le,mismatch⟩ := bad s mem (Finset.Subset.refl _)
  rw [Finset.inter_eq_left.mpr le] at mismatch
  exact mismatch (sub' ht)

end OMA.R_neural_code_max_closed_dimension_grows_R3
