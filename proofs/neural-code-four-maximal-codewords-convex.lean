import OMAStatements.S_neural_code_four_maximal_codewords_convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.Floor.Ring


/-!
# Do local obstructions and wheels explain every non-convex code with at most four maximal codewords?

Source: https://arxiv.org/abs/2510.20323 (23 October 2025), Conjecture 1.1 (A. Jeffs)

S. Ahmed, N. Crepeau, G. Flores, O. Isekenegbe, D. Perez and A. Shiu, Convexity of Neural Codes with Four Maximal Codewords.
Wheels: https://arxiv.org/abs/2108.04995, Definition 3.1.

Conventions:
* a wheel of the code is a wheel of every realization by open sets of `ℝ^d`, for every `d`;
* the link of a face is written as a set of points of the standard simplex; it is empty, so not contractible, for a maximal
  codeword;
* the source knows that a convex code has neither a local obstruction nor a wheel, so only the other implication is asked.
-/




namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

-- H. C. Jung, Open convexity of the six-neuron L24 extensions and
-- counterexamples to Jeffs' conjecture, DOI 10.5281/zenodo.24733706 (CC BY 4.0).
-- Numbering 1..6 in source is translated to Fin 6 (0..5).
def words : Finset (Finset (Fin 6)) :=
  {∅, {0,1,2}, {0,1,3,5}, {0,3,4}, {2,4,5}, {0,1}, {0,3}, {2}, {4}, {5}, {2,4}}

def code : Set (Finset (Fin 6)) := {w | w ∈ words}

def facets : Finset (Finset (Fin 6)) :=
  {{0,1,2}, {0,1,3,5}, {0,3,4}, {2,4,5}}

theorem facet_test : ∀ F : Finset (Fin 6),
    (F ∈ words ∧ ∀ c ∈ words, F ⊆ c → c = F) ↔ F ∈ facets := by
  decide +kernel

theorem facet_count : {F | IsFacet code F}.ncard = 4 := by
  have h : {F | IsFacet code F} = (facets : Set (Finset (Fin 6))) := by
    ext F
    exact facet_test F
  rw [h]
  simp only [Set.ncard_coe_finset]
  decide

theorem faces : ∀ σ : Finset (Fin 6), σ ∈ words ∨ σ = {0} ∨
    (∀ c ∈ words, ¬ σ ⊆ c) ∨
    ∃ v, v ∉ σ ∧ ∀ c ∈ words, σ ⊆ c → ∃ c' ∈ words, c ⊆ c' ∧ v ∈ c' := by
  decide +kernel

theorem recover_pattern {d : ℕ} {U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))}
    (hU : Realizes code U) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ w ∈ words, ∀ i, x ∈ U i ↔ i ∈ w := by
  classical
  exact ⟨Finset.univ.filter (fun i => x ∈ U i), (hU.2 _).mpr ⟨x, fun i => by simp⟩, fun i => by simp⟩

def trunk (a : Finset (Fin 6)) : Finset (Finset (Fin 6)) := words.filter (fun w => a ⊆ w)

def repV : Fin 13 → Finset (Fin 6) :=
  ![∅, {0}, {1}, {2}, {0,2}, {3}, {1,3}, {2,3}, {4}, {0,4}, {2,4}, {5}, {2,5}]

theorem trunk_recovery : ∀ a : Finset (Fin 6), ∃ b : Fin 13, trunk a = trunk (repV b) := by
  decide +kernel

def repTrunk (i : Fin 13) := trunk (repV i)

end AffineMapper.NeuralFour


namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

-- Cone contraction adapted from @pankajarm, PR 388530; six-neuron code is
-- Jung's L24 counterexample (DOI 10.5281/zenodo.24733706).
lemma cone_contractible {σ : Finset (Fin 6)} {v : Fin 6} (hv : v ∉ σ)
    (hne : ∃ c ∈ words, σ ⊆ c)
    (hcone : ∀ c ∈ words, σ ⊆ c → ∃ c' ∈ words, c ⊆ c' ∧ v ∈ c') :
    ContractibleSpace (Link code σ) := by
  have hstar : StarConvex ℝ (Pi.single v (1 : ℝ) : Fin 6 → ℝ) (Link code σ) := by
    rintro x ⟨h0, h1, c, hc, hσ, hsupp⟩ a b ha hb hab
    obtain ⟨c', hc', hcc', hvc'⟩ := hcone c hc hσ
    refine ⟨fun i => ?_, ?_, c', hc', hσ.trans hcc', fun i hi => ?_⟩
    · have : 0 ≤ (Pi.single v (1 : ℝ) : Fin 6 → ℝ) i := by
        by_cases h : i = v
        · subst h; simp
        · simp [h]
      simpa using add_nonneg (mul_nonneg ha this) (mul_nonneg hb (h0 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
      simp [hab]
    · by_cases h : i = v
      · subst h; exact ⟨hvc', hv⟩
      · have hxi : x i ≠ 0 := by
          intro h'
          apply hi
          simp [h, h']
        exact ⟨hcc' (hsupp i hxi).1, (hsupp i hxi).2⟩
  refine hstar.contractibleSpace ?_
  obtain ⟨c, hc, hσ⟩ := hne
  obtain ⟨c', hc', hcc', hvc'⟩ := hcone c hc hσ
  refine ⟨Pi.single v 1, fun i => ?_, by simp, c', hc', hσ.trans hcc', fun i hi => ?_⟩
  · by_cases h : i = v
    · subst h; simp
    · simp [h]
  · have : i = v := by
      by_contra h
      exact hi (by simp [h])
    subst this
    exact ⟨hvc', hv⟩

/-- Collapse outer vertices of the unique non-cone link onto its central edge. -/
def linkFold (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1 + x 2 + x 5, 0, x 3 + x 4, 0, 0]

lemma continuous_linkFold : Continuous linkFold := by
  unfold linkFold
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma fold_nonneg {x : Fin 6 → ℝ} (h0 : ∀ i, 0 ≤ x i) (i : Fin 6) :
    0 ≤ linkFold x i := by
  fin_cases i <;> simp [linkFold] <;> linarith [h0 0,h0 1,h0 2,h0 3,h0 4,h0 5]

lemma fold_sum (x : Fin 6 → ℝ) : ∑ i, linkFold x i = ∑ i, x i := by
  simp [Fin.sum_univ_succ,linkFold]
  ring

lemma fold_segment {x : Fin 6 → ℝ} (hx : x ∈ Link code {0})
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • x + b • linkFold x ∈ Link code {0} := by
  obtain ⟨h0,h1,c,hc,hσ,hs⟩ := hx
  refine ⟨?_,?_,c,hc,hσ,fun i hi => ?_⟩
  · intro i
    simpa using add_nonneg (mul_nonneg ha (h0 i)) (mul_nonneg hb (fold_nonneg h0 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,fold_sum,h1]
    linarith
  · have key : ∀ c ∈ words, 0 ∈ c → (2 ∈ c → 1 ∈ c) ∧
      (5 ∈ c → 1 ∈ c) ∧ (4 ∈ c → 3 ∈ c) := by decide
    obtain ⟨k2,k5,k4⟩ := key c hc (hσ (by simp))
    have nz (j : Fin 6) (hj : j ∉ c) : x j=0 := by
      by_contra h; exact hj (hs j h).1
    have z0 : x 0=0 := by by_contra h; exact (hs 0 h).2 (by simp)
    by_contra hcon
    apply hi
    by_cases hi0 : i=0
    · subst hi0; simp [linkFold,z0]
    have hic : i ∉ c := fun h => hcon ⟨h,by simpa using hi0⟩
    have hxi := nz i hic
    fin_cases i
    · exact absurd rfl hi0
    · have z2 := nz 2 (fun h => hic (k2 h))
      have z5 := nz 5 (fun h => hic (k5 h))
      simp [linkFold] at hxi ⊢
      simp [hxi,z2,z5]
    · simp [linkFold] at hxi ⊢
      simp [hxi]
    · have z4 := nz 4 (fun h => hic (k4 h))
      simp [linkFold] at hxi ⊢
      simp [hxi,z4]
    · simp [linkFold] at hxi ⊢
      simp [hxi]
    · simp [linkFold] at hxi ⊢
      simp [hxi]

lemma fold_cone {x : Fin 6 → ℝ} (hx : x ∈ Link code {0})
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • linkFold x + b • (Pi.single 1 1 : Fin 6 → ℝ) ∈ Link code {0} := by
  obtain ⟨h0,h1,c,hc,hσ,hs⟩ := hx
  have z0 : x 0=0 := by by_contra h; exact (hs 0 h).2 (by simp)
  refine ⟨fun i => ?_,?_,{0,1,3,5},by show _ ∈ words; decide,by decide,fun i hi => ?_⟩
  · have : 0 ≤ (Pi.single 1 (1 : ℝ) : Fin 6 → ℝ) i := by
      by_cases h : i=1
      · subst h; simp
      · simp [h]
    simpa using add_nonneg (mul_nonneg ha (fold_nonneg h0 i)) (mul_nonneg hb this)
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,fold_sum,h1]
    simp [hab]
  · fin_cases i
    · exact absurd (by simp [linkFold,z0]) hi
    · decide
    · exact absurd (by simp [linkFold]) hi
    · decide
    · exact absurd (by simp [linkFold]) hi
    · decide

lemma exceptional_link_contractible : ContractibleSpace (Link code {0}) := by
  have e1 : (Pi.single 1 1 : Fin 6 → ℝ) ∈ Link code {0} := by
    refine ⟨fun i => ?_,by simp,{0,1,3,5},by show _ ∈ words; decide,by decide,fun i hi => ?_⟩
    · by_cases h : i=1
      · subst h; simp
      · simp [h]
    · have : i=1 := by by_contra h; exact hi (by simp [h])
      subst this; decide
  let f : C(Link code {0}, Link code {0}) :=
    ⟨fun x => ⟨linkFold x,by simpa using fold_segment x.2 le_rfl zero_le_one (by norm_num)⟩,
      (continuous_linkFold.comp continuous_subtype_val).subtype_mk fun x => by
        simpa using fold_segment x.2 le_rfl zero_le_one (by norm_num)⟩
  have H1 : ContinuousMap.Homotopic (ContinuousMap.id (Link code {0})) f := ⟨{
    toFun := fun p => ⟨(1-(p.1:ℝ)) • (p.2 : Fin 6 → ℝ) + (p.1:ℝ) • linkFold p.2,
      fold_segment p.2.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
    continuous_toFun := by
      have := continuous_linkFold
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun x => Subtype.ext (by simp)
    map_one_left := fun x => Subtype.ext (by simp [f]) }⟩
  have H2 : ContinuousMap.Homotopic f (ContinuousMap.const _ ⟨Pi.single 1 1,e1⟩) := ⟨{
    toFun := fun p => ⟨(1-(p.1:ℝ)) • linkFold p.2 + (p.1:ℝ) • (Pi.single 1 1 : Fin 6 → ℝ),
      fold_cone p.2.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
    continuous_toFun := by
      have := continuous_linkFold
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun x => Subtype.ext (by simp [f])
    map_one_left := fun x => Subtype.ext (by simp) }⟩
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_,H1.trans H2⟩

theorem no_local_obstruction : NoLocalObstruction code := by
  intro σ hσ hface hnc
  rcases faces σ with h|rfl|h|⟨v,hv,h⟩
  · exact h
  · exact absurd exceptional_link_contractible hnc
  · obtain ⟨c,hc,hσc⟩ := hface
    exact absurd hσc (h c hc)
  · exact absurd (cone_contractible hv hface h) hnc

end AffineMapper.NeuralFour

namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

theorem code_rules : ∀ w ∈ words,
    (0 ∈ w → 1 ∈ w ∨ 3 ∈ w ∨ 5 ∈ w) ∧
    (0 ∈ w → 1 ∈ w → 3 ∈ w → 5 ∈ w) ∧
    (5 ∈ w → (2 ∈ w ↔ 4 ∈ w)) ∧
    (5 ∈ w → 0 ∈ w → 2 ∉ w) := by decide +kernel

theorem contraction_segment {d : ℕ} (z x y r : EuclideanSpace ℝ (Fin d))
    (e : ℝ) (hr : r ∈ segment ℝ x y) :
    (1-e) • z + e • r ∈ segment ℝ ((1-e) • z + e • x) ((1-e) • z + e • y) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hr
  refine ⟨a,b,ha,hb,hab,?_⟩
  have hb' : b = 1-a := by linarith
  rw [hb']
  module

theorem not_convex : ¬ IsConvexCode code := by
  rintro ⟨d,U,hU,hC⟩
  have rules (x : EuclideanSpace ℝ (Fin d)) :
      (x ∈ U 0 → x ∈ U 1 ∨ x ∈ U 3 ∨ x ∈ U 5) ∧
      (x ∈ U 0 → x ∈ U 1 → x ∈ U 3 → x ∈ U 5) ∧
      (x ∈ U 5 → (x ∈ U 2 ↔ x ∈ U 4)) ∧
      (x ∈ U 5 → x ∈ U 0 → x ∉ U 2) := by
    obtain ⟨w,hw,hx⟩ := recover_pattern hU x
    simpa only [hx] using code_rules w hw
  have hpw : ({0,1,2} : Finset (Fin 6)) ∈ code := by change _ ∈ words; decide +kernel
  have hqw : ({0,3,4} : Finset (Fin 6)) ∈ code := by change _ ∈ words; decide +kernel
  have hsw : ({2,4,5} : Finset (Fin 6)) ∈ code := by change _ ∈ words; decide +kernel
  obtain ⟨p,hp⟩ := (hU.2 _).mp hpw
  obtain ⟨q,hq⟩ := (hU.2 _).mp hqw
  obtain ⟨s,hs⟩ := (hU.2 _).mp hsw
  have p0 : p ∈ U 0 := (hp 0).mpr (by decide)
  have p1 : p ∈ U 1 := (hp 1).mpr (by decide)
  have p2 : p ∈ U 2 := (hp 2).mpr (by decide)
  have q0 : q ∈ U 0 := (hq 0).mpr (by decide)
  have q3 : q ∈ U 3 := (hq 3).mpr (by decide)
  have q4 : q ∈ U 4 := (hq 4).mpr (by decide)
  have s2 : s ∈ U 2 := (hs 2).mpr (by decide)
  have s5 : s ∈ U 5 := (hs 5).mpr (by decide)
  have pq0 := (hC 0).segment_subset p0 q0
  have hcross : (segment ℝ p q ∩ U 5).Nonempty := by
    by_contra! h
    have hnot (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ segment ℝ p q) : x ∉ U 5 := by
      intro h5
      have hx' : x ∈ segment ℝ p q ∩ U 5 := ⟨hx,h5⟩
      simpa [h] using hx'
    have hcover : segment ℝ p q ⊆ U 1 ∪ U 3 := by
      intro x hx
      rcases (rules x).1 (pq0 hx) with h1 | h3 | h5
      · exact Or.inl h1
      · exact Or.inr h3
      · exact (hnot x hx h5).elim
    obtain ⟨x,hx,h1,h3⟩ :=
      ((convex_segment p q : Convex ℝ (segment ℝ p q))).isPreconnected (U 1) (U 3) (hU.1 1) (hU.1 3)
        hcover ⟨p,left_mem_segment ℝ p q,p1⟩ ⟨q,right_mem_segment ℝ p q,q3⟩
    exact hnot x hx ((rules x).2.1 (pq0 hx) h1 h3)
  obtain ⟨r,hr,hr5⟩ := hcross
  have hr2 : r ∉ U 2 := (rules r).2.2.2 hr5 (pq0 hr)
  have sr5 := (hC 5).segment_subset s5 hr5
  have same : U 2 ∩ U 5 = U 4 ∩ U 5 := by
    ext x
    constructor
    · rintro ⟨h2,h5⟩
      exact ⟨((rules x).2.2.1 h5).mp h2,h5⟩
    · rintro ⟨h4,h5⟩
      exact ⟨((rules x).2.2.1 h5).mpr h4,h5⟩
  have hboundary : ∃ z ∈ segment ℝ s r, z ∈ closure (U 2 ∩ U 5) ∧ z ∉ U 2 := by
    by_contra! h
    have hsub : closure (U 2 ∩ U 5) ∩ segment ℝ s r ⊆ U 2 ∩ U 5 := by
      rintro x ⟨hx,hseg⟩
      exact ⟨h x hseg hx,sr5 hseg⟩
    have hall := ((convex_segment s r : Convex ℝ (segment ℝ s r))).isPreconnected.subset_of_closure_inter_subset
      ((hU.1 2).inter (hU.1 5)) ⟨s,left_mem_segment ℝ s r,s2,s5⟩ hsub
    exact hr2 (hall (right_mem_segment ℝ s r)).1
  obtain ⟨z,hz,hzc,hz2⟩ := hboundary
  have hz5 := sr5 hz
  have hzC2 : z ∈ closure (U 2) := closure_mono (fun _ hx => hx.1) hzc
  have hzC4 : z ∈ closure (U 4) := by
    rw [same] at hzc
    exact closure_mono (fun _ hx => hx.1) hzc
  let move (e : ℝ) (x : EuclideanSpace ℝ (Fin d)) := (1-e) • z + e • x
  let W : Set ℝ := {e | move e p ∈ U 5 ∧ move e q ∈ U 5 ∧ move e s ∈ U 5}
  have hopen : IsOpen W := by
    have hc (x : EuclideanSpace ℝ (Fin d)) : Continuous (fun e : ℝ => move e x) := by
      dsimp [move]; fun_prop
    exact ((hU.1 5).preimage (hc p)).inter (((hU.1 5).preimage (hc q)).inter ((hU.1 5).preimage (hc s)))
  have hzero : (0 : ℝ) ∈ W := by simp [W,move,hz5]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let e := min (δ/2) (1/2 : ℝ)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have heδ : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have heW : e ∈ W := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos he] using heδ)
  have hinto (i : Fin 6) (hzi : z ∈ closure (U i)) (x : EuclideanSpace ℝ (Fin d)) (hxi : x ∈ U i) :
      move e x ∈ U i := by
    have hxi' : x ∈ interior (U i) := by rwa [(hU.1 i).interior_eq]
    exact interior_subset ((hC i).combo_closure_interior_mem_interior hzi hxi' (by linarith) he (by ring))
  have mp2 := hinto 2 hzC2 p p2
  have mq4 := hinto 4 hzC4 q q4
  have ms2 := hinto 2 hzC2 s s2
  have mq2 := ((rules (move e q)).2.2.1 heW.2.1).mpr mq4
  have mr2 : move e r ∈ U 2 := (hC 2).segment_subset mp2 mq2 (contraction_segment z p q r e hr)
  have mz2 : move e z ∈ U 2 := (hC 2).segment_subset ms2 mr2 (contraction_segment z s r z e hz)
  have hzfix : move e z = z := by
    dsimp [move]
    rw [← add_smul]
    have ha : 1 - e + e = 1 := by ring
    rw [ha,one_smul]
  exact hz2 (hzfix ▸ mz2)

end AffineMapper.NeuralFour

namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

def wordAt : Fin 11 → Finset (Fin 6) :=
  ![{0,1,2}, {0,1,3,5}, {0,3,4}, {2,4,5}, {0,1}, {0,3}, {2}, {4}, {5}, ∅, {2,4}]

def ixTrunk : Fin 13 → Finset (Fin 11) :=
  ![{0,1,2,3,4,5,6,7,8,9,10}, {0,1,2,4,5}, {0,1,4}, {0,3,6,10}, {0}, {1,2,5}, {1}, ∅, {2,3,7,10}, {2}, {3,10}, {1,3,8}, {3}]

theorem wordAt_injective : Function.Injective wordAt := by decide +kernel

theorem ix_eq : ∀ i : Fin 13, repTrunk i = (ixTrunk i).image wordAt := by decide +kernel

def bad (a b c t : Fin 13) : Bool :=
  decide (ixTrunk a ∩ ixTrunk b = ixTrunk a ∩ ixTrunk b ∩ ixTrunk c) &&
  decide (ixTrunk a ∩ ixTrunk c = ixTrunk a ∩ ixTrunk b ∩ ixTrunk c) &&
  decide (ixTrunk b ∩ ixTrunk c = ixTrunk a ∩ ixTrunk b ∩ ixTrunk c) &&
  decide (ixTrunk a ∩ ixTrunk b ∩ ixTrunk c ≠ ∅) &&
  decide (ixTrunk a ∩ ixTrunk b ∩ ixTrunk c ∩ ixTrunk t = ∅) &&
  decide (ixTrunk a ∩ ixTrunk t ≠ ∅) &&
  decide (ixTrunk b ∩ ixTrunk t ≠ ∅) &&
  decide (ixTrunk c ∩ ixTrunk t ≠ ∅)

def indices : List (Fin 13) := List.ofFn id

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_row (a : Fin 13) :
  indices.all (fun b => indices.all (fun c => indices.all (fun t => !bad a b c t))) = true := by
  fin_cases a <;> decide +kernel

end AffineMapper.NeuralFour

namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

theorem mem_indices (i : Fin 13) : i ∈ indices :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem bad_false (a b c t : Fin 13) : bad a b c t = false := by
  have hb := List.all_eq_true.mp (check_row a) b (mem_indices b)
  have hc := List.all_eq_true.mp hb c (mem_indices c)
  have ht := List.all_eq_true.mp hc t (mem_indices t)
  simpa using ht

theorem common_trunk_gate (a b c t : Fin 13)
    (h1 : repTrunk a ∩ repTrunk b = repTrunk a ∩ repTrunk b ∩ repTrunk c)
    (h2 : repTrunk a ∩ repTrunk c = repTrunk a ∩ repTrunk b ∩ repTrunk c)
    (h3 : repTrunk b ∩ repTrunk c = repTrunk a ∩ repTrunk b ∩ repTrunk c)
    (h4 : repTrunk a ∩ repTrunk b ∩ repTrunk c ≠ ∅)
    (h5 : repTrunk a ∩ repTrunk b ∩ repTrunk c ∩ repTrunk t = ∅) :
    repTrunk a ∩ repTrunk t = ∅ ∨ repTrunk b ∩ repTrunk t = ∅ ∨ repTrunk c ∩ repTrunk t = ∅ := by
  simp only [ix_eq, ← Finset.image_inter _ _ wordAt_injective,
    (Finset.image_injective wordAt_injective).eq_iff, Finset.image_eq_empty] at *
  by_contra! h
  have h4' : ixTrunk a ∩ ixTrunk b ∩ ixTrunk c ≠ ∅ := fun he => h4 (by simp [he])
  have hn1 := Finset.nonempty_iff_ne_empty.mp h.1
  have hn2 := Finset.nonempty_iff_ne_empty.mp h.2.1
  have hn3 := Finset.nonempty_iff_ne_empty.mp h.2.2
  have hbad := bad_false a b c t
  simp only [bad, decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4', decide_eq_true h5, decide_eq_true hn1, decide_eq_true hn2, decide_eq_true hn3, Bool.and_self, Bool.true_eq_false] at hbad

theorem wheel_trunks {a b c t : Finset (Fin 6)}
    (h1 : trunk a ∩ trunk b = trunk a ∩ trunk b ∩ trunk c)
    (h2 : trunk a ∩ trunk c = trunk a ∩ trunk b ∩ trunk c)
    (h3 : trunk b ∩ trunk c = trunk a ∩ trunk b ∩ trunk c)
    (h4 : (trunk a ∩ trunk b ∩ trunk c).Nonempty)
    (h5 : trunk a ∩ trunk b ∩ trunk c ∩ trunk t = ∅) :
    trunk a ∩ trunk t = ∅ ∨ trunk b ∩ trunk t = ∅ ∨ trunk c ∩ trunk t = ∅ := by
  obtain ⟨a',ha⟩ := trunk_recovery a
  obtain ⟨b',hb⟩ := trunk_recovery b
  obtain ⟨c',hc⟩ := trunk_recovery c
  obtain ⟨t',ht⟩ := trunk_recovery t
  rw [ha,hb,hc] at h1 h2 h3 h4
  rw [ha,hb,hc,ht] at h5
  rw [ha,hb,hc,ht]
  exact common_trunk_gate a' b' c' t' h1 h2 h3 (Finset.nonempty_iff_ne_empty.mp h4) h5

theorem trunk_union (a b : Finset (Fin 6)) : trunk (a ∪ b) = trunk a ∩ trunk b := by
  ext w
  simp [trunk, Finset.union_subset_iff]
  tauto

theorem region_union {d : ℕ} (U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))) (a b : Finset (Fin 6)) :
    region U (a ∪ b) = region U a ∩ region U b := by
  ext x
  simp [region, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩, fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem region_trunk_iff {d : ℕ} {U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))}
    (hU : Realizes code U) {a b : Finset (Fin 6)} :
    region U a = region U b ↔ trunk a = trunk b := by
  constructor
  · intro h
    ext w
    by_cases hw : w ∈ words
    · obtain ⟨x,hx⟩ := (hU.2 w).mp hw
      have hxa : x ∈ region U a ↔ a ⊆ w := by simp [region,Finset.subset_iff,hx]
      have hxb : x ∈ region U b ↔ b ⊆ w := by simp [region,Finset.subset_iff,hx]
      rw [h] at hxa
      simp [trunk,hw,← hxa,← hxb]
    · simp [trunk,hw]
  · intro h
    ext x
    obtain ⟨w,hw,hx⟩ := recover_pattern hU x
    have hxa : x ∈ region U a ↔ w ∈ trunk a := by simp [region,trunk,hw,Finset.subset_iff,hx]
    have hxb : x ∈ region U b ↔ w ∈ trunk b := by simp [region,trunk,hw,Finset.subset_iff,hx]
    rw [hxa,hxb,h]

theorem region_empty_iff {d : ℕ} {U : Fin 6 → Set (EuclideanSpace ℝ (Fin d))}
    (hU : Realizes code U) {a : Finset (Fin 6)} :
    region U a = ∅ ↔ trunk a = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hwt := Finset.mem_filter.mp hw
    obtain ⟨x,hx⟩ := (hU.2 w).mp hwt.1
    have : x ∈ region U a := fun i hi => (hx i).mpr (hwt.2 hi)
    simpa [h] using this
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨w,hw,hpat⟩ := recover_pattern hU x
    have : w ∈ trunk a := Finset.mem_filter.mpr ⟨hw,fun i hi => (hpat i).mp (hx i hi)⟩
    simpa [h] using this

end AffineMapper.NeuralFour

namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

def lo : Fin 13 → Fin 6 → ℕ :=
  ![![0,0,0,0,0,0],
    ![0,0,0,2,4,2],
    ![0,0,0,2,0,2],
    ![0,0,0,0,2,3],
    ![0,0,0,0,0,0],
    ![0,2,0,0,0,2],
    ![0,0,0,0,0,0],
    ![0,0,0,0,0,0],
    ![0,0,2,0,0,3],
    ![0,0,0,0,0,0],
    ![0,0,0,0,0,2],
    ![0,0,2,0,2,0],
    ![0,0,0,0,0,0]]
def hi : Fin 13 → Fin 6 → ℕ :=
  ![![0,0,0,0,0,0],
    ![5,3,1,5,5,3],
    ![3,3,1,3,0,3],
    ![1,1,5,0,5,5],
    ![1,1,1,0,0,0],
    ![3,3,0,3,1,3],
    ![1,1,0,1,0,1],
    ![0,0,0,0,0,0],
    ![1,0,5,1,5,5],
    ![1,0,0,1,1,0],
    ![0,0,3,0,3,3],
    ![1,1,3,1,3,3],
    ![0,0,1,0,1,1]]

def sampleWord (r : Fin 13) (k : Fin 11) : Finset (Fin 6) :=
  Finset.univ.filter fun i => 2 * lo r i < k.val ∧ k.val < 2 * hi r i

theorem samples_valid : ∀ (r : Fin 13) (k : Fin 11), sampleWord r k ∈ words := by decide +kernel
theorem samples_cover : ∀ (r : Fin 13), r ≠ 0 → ∀ w ∈ ixTrunk r, ∃ k : Fin 11, sampleWord r k = wordAt w := by decide +kernel
theorem endpoint_bound : ∀ (r : Fin 13) (i : Fin 6), lo r i ≤ 5 ∧ hi r i ≤ 5 := by decide +kernel

def rimLen : Fin 13 → ℕ := ![0,5,3,5,1,3,1,0,5,1,3,3,1]
theorem rim_intervals : ∀ r : Fin 13, ∀ i ∈ repV r, lo r i = 0 ∧ hi r i = rimLen r := by decide +kernel
theorem rep_nonempty : ∀ r : Fin 13, r ≠ 0 → (repV r).Nonempty := by decide +kernel
theorem rep_zero : repV 0 = ∅ := by decide

theorem real_sample (x : ℝ) : ∃ k : Fin 11, ∀ a b : ℕ, a ≤ 5 → b ≤ 5 →
    (((a : ℝ) < x ∧ x < b) ↔ (2*a < k.val ∧ k.val < 2*b)) := by
  by_cases hx0 : x ≤ 0
  · refine ⟨0, fun a b ha hb => ?_⟩
    have ha0 : (0:ℝ) ≤ (a:ℝ) := by positivity
    simp only [Fin.val_zero]
    constructor
    · intro h; linarith [h.1]
    · intro h; omega
  by_cases hx5 : 5 ≤ x
  · refine ⟨0, fun a b ha hb => ?_⟩
    have hb5 : (b:ℝ) ≤ 5 := by exact_mod_cast hb
    simp only [Fin.val_zero]
    constructor
    · intro h; linarith [h.2]
    · intro h; omega
  let n := ⌊x⌋
  have hnlo : (n : ℝ) ≤ x := Int.floor_le x
  have hnhi : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  have hn0 : 0 ≤ n := by
    by_contra! h
    have : n ≤ -1 := by omega
    have h' : (n:ℝ) ≤ -1 := by exact_mod_cast this
    linarith
  have hn5 : n < 5 := by
    by_contra! h
    have h' : (5:ℝ) ≤ n := by exact_mod_cast h
    linarith
  let j := n.toNat
  have hjn : (j : ℤ) = n := Int.toNat_of_nonneg hn0
  have hj5 : j < 5 := by omega
  have hjr : (j : ℝ) = (n : ℝ) := by exact_mod_cast hjn
  by_cases heq : x = (n:ℝ)
  · refine ⟨⟨2*j,by omega⟩,?_⟩
    intro a b ha hb
    change ((a:ℝ) < x ∧ x < b) ↔ (2*a < 2*j ∧ 2*j < 2*b)
    rw [heq,← hjr]
    norm_cast
    omega
  · have hxj : (j : ℝ) < x := by rw [hjr]; exact lt_of_le_of_ne hnlo (Ne.symm heq)
    have hxj' : x < (j : ℝ) + 1 := by rwa [hjr]
    refine ⟨⟨2*j+1,by omega⟩,?_⟩
    intro a b ha hb
    change ((a:ℝ) < x ∧ x < b) ↔ (2*a < 2*j+1 ∧ 2*j+1 < 2*b)
    constructor
    · rintro ⟨ha',hb'⟩
      have aj : a ≤ j := by
        by_contra! h
        have h' : j+1 ≤ a := by omega
        have h'' : (j:ℝ)+1 ≤ a := by exact_mod_cast h'
        linarith
      have jb : j < b := by
        by_contra! h
        have h' : (b:ℝ) ≤ j := by exact_mod_cast h
        linarith
      omega
    · rintro ⟨ha',hb'⟩
      have aj : a ≤ j := by omega
      have jb : j+1 ≤ b := by omega
      have haj : (a:ℝ) ≤ j := by exact_mod_cast aj
      have hjb : (j:ℝ)+1 ≤ b := by exact_mod_cast jb
      exact ⟨by linarith,by linarith⟩

end AffineMapper.NeuralFour

namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

def base (r : Fin 13) (i : Fin 6) : Set ℝ := Ioo (lo r i : ℝ) (hi r i : ℝ)
def detached (w : Fin 11) : Set ℝ := Ioo (10 + 2*(w.val:ℝ)) (11+2*(w.val:ℝ))
def V (r : Fin 13) (i : Fin 6) : Set ℝ :=
  base r i ∪ ⋃ w : Fin 11, if w ∉ ixTrunk r ∧ i ∈ wordAt w then detached w else ∅

theorem wordAt_mem : ∀ j : Fin 11, wordAt j ∈ words := by decide +kernel
theorem wordAt_cover : ∀ w ∈ words, ∃ j : Fin 11, wordAt j = w := by decide +kernel
theorem ix_subset (r : Fin 13) (j : Fin 11) : j ∈ ixTrunk r ↔ repV r ⊆ wordAt j := by
  have h : wordAt j ∈ repTrunk r ↔ j ∈ ixTrunk r := by
    rw [ix_eq]
    simp [Finset.mem_image,wordAt_injective.eq_iff]
  simpa [repTrunk,trunk,wordAt_mem] using h.symm

theorem base_bound {r : Fin 13} {i : Fin 6} {x : ℝ} (hx : x ∈ base r i) : x < 5 := by
  have h : (hi r i : ℝ) ≤ 5 := by exact_mod_cast (endpoint_bound r i).2
  exact lt_of_lt_of_le hx.2 h

theorem detached_large {j : Fin 11} {x : ℝ} (hx : x ∈ detached j) : 5 < x := by
  have hz : (0:ℝ) ≤ j.val := by positivity
  change 10 + 2*(j.val:ℝ) < x ∧ _ at hx
  linarith [hx.1]

theorem detached_unique {j k : Fin 11} {x : ℝ} (hj : x ∈ detached j) (hk : x ∈ detached k) : j = k := by
  apply Fin.ext
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h1 : j.val+1 ≤ k.val := by omega
    have h2 : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast h1
    change 10 + 2*(j.val:ℝ) < x ∧ x < 11+2*(j.val:ℝ) at hj
    change 10 + 2*(k.val:ℝ) < x ∧ x < 11+2*(k.val:ℝ) at hk
    linarith [hj.2,hk.1]
  · have h1 : k.val+1 ≤ j.val := by omega
    have h2 : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast h1
    change 10 + 2*(j.val:ℝ) < x ∧ x < 11+2*(j.val:ℝ) at hj
    change 10 + 2*(k.val:ℝ) < x ∧ x < 11+2*(k.val:ℝ) at hk
    linarith [hj.1,hk.2]

theorem mem_V {r : Fin 13} {i : Fin 6} {x : ℝ} :
    x ∈ V r i ↔ x ∈ base r i ∨ ∃ j : Fin 11, j ∉ ixTrunk r ∧ i ∈ wordAt j ∧ x ∈ detached j := by
  classical
  simp only [V,Set.mem_union,Set.mem_iUnion]
  apply or_congr_right
  constructor
  · rintro ⟨j,hj⟩
    split_ifs at hj with h
    · exact ⟨j,h.1,h.2,hj⟩
    · simp at hj
  · rintro ⟨j,hj,hi,hx⟩
    exact ⟨j,by simpa [hj,hi] using hx⟩

theorem open_V (r : Fin 13) (i : Fin 6) : IsOpen (V r i) := by
  apply isOpen_Ioo.union
  apply isOpen_iUnion
  intro j
  split_ifs
  · exact isOpen_Ioo
  · exact isOpen_empty

theorem V_small {r : Fin 13} {i : Fin 6} {x : ℝ} (hx : x ≤ 5) : x ∈ V r i ↔ x ∈ base r i := by
  rw [mem_V]
  exact ⟨fun h => h.elim id (fun ⟨j,_,_,h⟩ => (not_lt_of_ge hx (detached_large h)).elim), Or.inl⟩

theorem V_detached {r : Fin 13} {j : Fin 11} {x : ℝ} (hj : j ∉ ixTrunk r) (hx : x ∈ detached j) (i : Fin 6) :
    x ∈ V r i ↔ i ∈ wordAt j := by
  rw [mem_V]
  constructor
  · rintro (h | ⟨k,hk,hi,hxk⟩)
    · exact (not_lt_of_gt (detached_large hx) (base_bound h)).elim
    · rwa [detached_unique hxk hx] at hi
  · intro hi; exact Or.inr ⟨j,hj,hi,hx⟩

theorem V_pattern (r : Fin 13) (x : ℝ) : ∃ w ∈ words, ∀ i, x ∈ V r i ↔ i ∈ w := by
  by_cases h : ∃ j : Fin 11, j ∉ ixTrunk r ∧ x ∈ detached j
  · obtain ⟨j,hj,hx⟩ := h
    exact ⟨wordAt j,wordAt_mem j,V_detached hj hx⟩
  · obtain ⟨k,hk⟩ := real_sample x
    refine ⟨sampleWord r k,samples_valid r k,fun i => ?_⟩
    rw [mem_V]
    have hh : ¬ ∃ j : Fin 11, j ∉ ixTrunk r ∧ i ∈ wordAt j ∧ x ∈ detached j := fun ⟨j,hj,_,hx⟩ => h ⟨j,hj,hx⟩
    simp only [hh,or_false, sampleWord,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hk _ _ (endpoint_bound r i).1 (endpoint_bound r i).2

theorem V_witness (r : Fin 13) (hr : r ≠ 0) (w : Finset (Fin 6)) (hw : w ∈ words) :
    ∃ x : ℝ, ∀ i, x ∈ V r i ↔ i ∈ w := by
  obtain ⟨j,rfl⟩ := wordAt_cover w hw
  by_cases hj : j ∈ ixTrunk r
  · obtain ⟨k,hk⟩ := samples_cover r hr j hj
    refine ⟨(k.val:ℝ)/2,fun i => ?_⟩
    have hsmall : (k.val:ℝ)/2 ≤ 5 := by
      have hh : k.val ≤ 10 := by omega
      have hh' : (k.val:ℝ) ≤ 10 := by exact_mod_cast hh
      linarith
    rw [V_small hsmall,← hk]
    simp only [base,Set.mem_Ioo,sampleWord,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h1,h2⟩
      have h1' : (2:ℝ) * (lo r i : ℝ) < k.val := by linarith
      have h2' : (k.val:ℝ) < 2 * (hi r i : ℝ) := by linarith
      exact ⟨by exact_mod_cast h1',by exact_mod_cast h2'⟩
    · rintro ⟨h1,h2⟩
      have h1' : (2:ℝ)*(lo r i:ℝ) < k.val := by exact_mod_cast h1
      have h2' : (k.val:ℝ) < 2*(hi r i:ℝ) := by exact_mod_cast h2
      exact ⟨by linarith,by linarith⟩
  · refine ⟨10+2*(j.val:ℝ)+1/2,?_⟩
    have hx : 10+2*(j.val:ℝ)+1/2 ∈ detached j := by constructor <;> linarith
    exact V_detached hj hx

theorem V_rim (r : Fin 13) (hr : r ≠ 0) (x : ℝ) :
    (∀ i ∈ repV r, x ∈ V r i) ↔ x ∈ Ioo (0:ℝ) (rimLen r : ℝ) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := rep_nonempty r hr
    rcases mem_V.mp (h i hi) with hb | ⟨j,hj,_,hxj⟩
    · simpa [base,(rim_intervals r i hi).1,(rim_intervals r i hi).2] using hb
    · have hs : repV r ⊆ wordAt j := fun k hk => (V_detached hj hxj k).mp (h k hk)
      exact (hj ((ix_subset r j).mpr hs)).elim
  · intro hx i hi
    apply mem_V.mpr
    exact Or.inl (by simpa [base,(rim_intervals r i hi).1,(rim_intervals r i hi).2] using hx)

end AffineMapper.NeuralFour

namespace AffineMapper.NeuralFour
open OMA.S_neural_code_four_maximal_codewords_convex
open Set Finset

def coord : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_surj : Function.Surjective coord := by
  intro x
  exact ⟨WithLp.toLp 2 (fun _ : Fin 1 => x), rfl⟩

theorem coord_cont : Continuous coord := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
  fun_prop

def U (r : Fin 13) (i : Fin 6) : Set (EuclideanSpace ℝ (Fin 1)) :=
  coord ⁻¹' V r i

theorem realizes_U (r : Fin 13) (hr : r ≠ 0) : Realizes code (U r) := by
  refine ⟨fun i => (open_V r i).preimage coord_cont,fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨x,hx⟩ := V_witness r hr w hw
    obtain ⟨y,hy⟩ := coord_surj x
    exact ⟨y,fun i => by simpa [U,hy] using hx i⟩
  · rintro ⟨y,hy⟩
    obtain ⟨w',hw',hpat⟩ := V_pattern r (coord y)
    have he : w = w' := by
      ext i
      exact (hy i).symm.trans (hpat i)
    rwa [he]

theorem rim_region (r : Fin 13) (hr : r ≠ 0) :
    region (U r) (repV r) = coord ⁻¹' Ioo (0:ℝ) (rimLen r : ℝ) := by
  ext x
  exact V_rim r hr (coord x)

theorem rim_convex (r : Fin 13) (hr : r ≠ 0) :
    Convex ℝ (region (U r) (repV r)) := by
  rw [rim_region r hr]
  exact (convex_Ioo _ _).linear_preimage coord

theorem spoke_rim_convex (r : Fin 13) (hr : r ≠ 0) (a : Finset (Fin 6)) :
    Convex ℝ (region (U r) a ∩ region (U r) (repV r)) := by
  have hlen : (rimLen r : ℝ) ≤ 5 := by
    have h : ∀ k : Fin 13, rimLen k ≤ 5 := by decide +kernel
    exact_mod_cast h r
  have he : region (U r) a ∩ region (U r) (repV r) =
      (⋂ i ∈ a, coord ⁻¹' base r i) ∩ coord ⁻¹' Ioo (0:ℝ) (rimLen r : ℝ) := by
    rw [rim_region r hr]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter,Set.mem_preimage, region]
    constructor
    · rintro ⟨ha,hx⟩
      exact ⟨fun i hi => (V_small (le_trans hx.2.le hlen)).mp (ha i hi),hx⟩
    · rintro ⟨ha,hx⟩
      exact ⟨fun i hi => (V_small (le_trans hx.2.le hlen)).mpr (ha i hi),hx⟩
  rw [he]
  exact (convex_iInter fun i => convex_iInter fun _ => (convex_Ioo _ _).linear_preimage coord).inter
    ((convex_Ioo _ _).linear_preimage coord)

theorem wheel_empty_spoke {d : ℕ} {W : Fin 6 → Set (EuclideanSpace ℝ (Fin d))}
    (hW : Realizes code W) {a b c t : Finset (Fin 6)} (hw : IsWheelOf W a b c t) :
    region W a ∩ region W t = ∅ ∨ region W b ∩ region W t = ∅ ∨ region W c ∩ region W t = ∅ := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,_⟩ := hw
  simp only [← region_union, region_trunk_iff hW, trunk_union] at h1 h2 h3
  simp only [← region_union, region_empty_iff hW, trunk_union] at h5
  have h4' : (trunk a ∩ trunk b ∩ trunk c).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    have h : region W ((a ∪ b) ∪ c) = ∅ := (region_empty_iff hW).mpr (by simpa only [trunk_union] using hempty)
    rw [region_union,region_union] at h
    simpa [h] using h4
  rcases wheel_trunks h1 h2 h3 h4' h5 with ha | hb | hc
  · exact Or.inl (by rw [← region_union,region_empty_iff hW,trunk_union]; exact ha)
  · exact Or.inr (Or.inl (by rw [← region_union,region_empty_iff hW,trunk_union]; exact hb))
  · exact Or.inr (Or.inr (by rw [← region_union,region_empty_iff hW,trunk_union]; exact hc))

theorem no_wheel (a b c t : Finset (Fin 6)) : ¬ IsWheel code a b c t := by
  intro h
  obtain ⟨r,hr⟩ := trunk_recovery t
  by_cases hz : r = 0
  · subst r
    have hU := realizes_U 7 (by decide)
    have ht : region (U 7) t = region (U 7) ∅ := (region_trunk_iff hU).mpr (by simpa [rep_zero] using hr)
    have ht' : region (U 7) t = Set.univ := by
      rw [ht]; ext x; simp [region]
    have hw := h 1 (U 7) hU
    have hempty := hw.2.1
    rw [ht',Set.inter_univ] at hempty
    simpa [hempty] using hw.1.2.2.2
  · have hU := realizes_U r hz
    have ht : region (U r) t = region (U r) (repV r) := (region_trunk_iff hU).mpr hr
    have hw := h 1 (U r) hU
    have hgap := wheel_empty_spoke hU hw
    have hbad := hw.2.2 (ht.symm ▸ rim_convex r hz)
      (by rw [ht]; exact spoke_rim_convex r hz a)
      (by rw [ht]; exact spoke_rim_convex r hz b)
      (by rw [ht]; exact spoke_rim_convex r hz c)
    obtain ⟨x,hx,y,hy,hxy⟩ := hbad
    rcases hgap with ha | hb | hc
    · simpa [ha] using hx
    · simpa [hb] using hxy
    · simpa [hc] using hy

end AffineMapper.NeuralFour


-- Credit: @signal-y-observatory. Counterexample due to Henry Chan Jung (DOI 10.5281/zenodo.24733706, CC BY 4.0).
-- Generic link-contraction pattern adapted from @pankajarm PR #388530. All proofs rechecked.
theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_four_maximal_codewords_convex.main) := by
  intro h
  have he : (∅ : Finset (Fin 6)) ∈ AffineMapper.NeuralFour.code := by
    change _ ∈ AffineMapper.NeuralFour.words
    decide +kernel
  have hf := AffineMapper.NeuralFour.facet_count
  have h4 : {F | OMA.S_neural_code_four_maximal_codewords_convex.IsFacet AffineMapper.NeuralFour.code F}.ncard ≤ 4 := by rw [hf]
  exact AffineMapper.NeuralFour.not_convex (h 6 AffineMapper.NeuralFour.code he h4
    AffineMapper.NeuralFour.no_local_obstruction AffineMapper.NeuralFour.no_wheel)
#print axioms OMA.disproof
