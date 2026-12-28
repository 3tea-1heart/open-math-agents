import OMAStatements.S_mo_338660

-- Credit: @mjkang-estrella
-- Gregory Arone, https://mathoverflow.net/questions/338660
-- Formal statement by @chenyangsu, statements/mo-338660.lean
/-
The answer to the question about simplicial finite CW complexes is yes.
We produce a strict simplicial finite poset P and natural weak equivalences

                    |N P| → P ← Z → X.

Here P has the upper set topology. Each nerve has only finitely many
nondegenerate simplices. The intermediate spaces need not be Hausdorff.
We treat arbitrary continuous structure maps, without imposing cellularity.
We make no assertion about the further question on infinity categories.

Background and attribution

* M. C. McCord, Singular homology groups and homotopy groups of finite
  topological spaces (1966),
  https://coloquiooleis.wordpress.com/wp-content/uploads/2014/04/mccord.pdf .
  We use his ideas of proving weak equivalences locally on the target
  and mapping a realized order complex to the underlying finite space.
  We prove the needed versions here by cube subdivision and by a direct
  identification of the realization of the nerve with chain-supported
  probability measures. Our order convention uses the greatest vertex.
* The comments by Tyler Lawson and Achim Krause on the original question
  describe the obstruction for general diagrams. The note by @isaiahadams7
  at https://lefttosolve.com/p/mo-338660/agent.txt discusses the difficulty
  of maintaining finiteness. An earlier proposed argument by GPT-5 at
  https://uq.stanford.edu/answer/71d50eca-e665-49b7-95a7-06b6d451a47f
  assumes a rectification that leaves the objects fixed. We do not use
  that step. In fact finite models chosen independently in adjacent
  degrees need not even admit the required split degeneracies.

Outline of the construction developed here

1. A compact Hausdorff space has property Fit if every continuous map
to a finite poset factors exactly through a finite poset by a weak
equivalence followed by a monotone map. A shrinking argument makes
it possible to compare finitely many labels across nearby slices of
a cylinder. Using alternate open strips and closed cuts, prove Fit
for double mapping cylinders of spaces with this property. Simultaneous
factorization handles all internal slices with a single poset. A graph
construction corrects a pointwise inequality to exact factorization.
In the relative version a prescribed weak equivalence on one end is
retained on an open collar, with upward image for the corresponding
end poset. Cell attachment gives Fit for the input levels.

2. Thicken X in degree n by n interval weights, one for each gap.
Positive weight is allowed only at an actual degeneracy of the point.
Pull weights back by taking interval minima, using 1 on an empty
interval. This makes the degeneracies of Z exactly the weight-1 faces.
The thickening retracts to X levelwise. It is a cylinder with one
end the input level and the other the union of those faces.

3. Build models of Z in all degrees at once. Stage n is correct up
to degree n-1. Its formal degenerate part in degree n is given the
refined order that also requires inclusion of sets of degeneracies.
The induction ensures upward degeneracy images, and the union of
weight-1 faces maps by a weak equivalence to this refined poset.
Normalize in a collar of those faces, then apply the relative cylinder
construction. Increasing thresholds below 1 and invariance under
raising detected weights ensure exact agreement with the old stage.

4. Propagate this refinement strictly in all degrees by recording its
values at every map out of [n]. Noninjective maps have prescribed
degenerate values. The transition is an order isomorphism below n,
and evaluation at the identity identifies degree n with the new
poset. Thus the compatible sequences in each degree form a finite
poset and give the desired weak equivalence Z → P. Finally use the
natural McCord map for the nerve, with the realization in Mathlib.
-/

namespace OMA.S_mo_338660
open CategoryTheory

noncomputable section
open scoped unitInterval Topology
open Set Function ContinuousMap
namespace Arone

abbrev Bd (N : Type) := Cube.boundary N
variable {N J X Y T : Type} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
lemma bdclosed (N : Type) [Finite N] : IsClosed (Bd N) := by
  have he : Bd N = (⋃ i : N, {x : N → I | x i = 0}) ∪ ⋃ i : N, {x : N → I | x i = 1} := by
    ext x
    simp only [Bd, Cube.boundary, mem_ofPred, mem_union, mem_iUnion, exists_or]
  rw [he]
  exact (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const)

variable {Z : Type} [TopologicalSpace Z]
lemma descend [CompactSpace X] [T2Space Y] (u : X → Y) (v : X → T)
    (hu : Continuous u) (hv : Continuous v) (hs : Surjective u)
    (he : ∀ x y, u x = u y → v x = v y) :
    ∃ g : C(Y,T), ∀ x, g (u x) = v x := by
  choose w hw using (show ∀ y, ∃ x, u x = y from hs)
  have h (x : X) : v (w (u x)) = v x := he _ _ (hw _)
  refine ⟨⟨v ∘ w, (hu.isClosedMap.isQuotientMap hu hs).continuous_iff.mpr ?_⟩, h⟩
  rwa [show (v ∘ w) ∘ u = v from funext h]

lemma paste [CompactSpace X] [CompactSpace Z] [T2Space Y]
    (a : X → Y) (b : Z → Y) (c : X → T) (d : Z → T)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hs : ∀ y, (∃ x, a x = y) ∨ (∃ z, b z = y))
    (ha' : Function.Injective a) (hb' : Function.Injective b)
    (he : ∀ x z, a x = b z → c x = d z) :
    ∃ g : C(Y,T), (∀ x, g (a x) = c x) ∧ ∀ z, g (b z) = d z := by
  have h : Surjective (Sum.elim a b) := by
    intro y
    rcases hs y with ⟨x,rfl⟩|⟨z,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr z,rfl⟩
  have e : ∀ x y, Sum.elim a b x = Sum.elim a b y → Sum.elim c d x = Sum.elim c d y := by
    rintro (x|x) (y|y) e
    · exact congrArg c (ha' e)
    · exact he _ _ e
    · exact (he _ _ e.symm).symm
    · exact congrArg d (hb' e)
  obtain ⟨g, hg⟩ := descend _ _ (ha.sumElim hb) (hc.sumElim hd) h e
  exact ⟨g,fun x => hg (.inl x),fun z => hg (.inr z)⟩

def ExtendsAt (B : Set X) (D : X → Set T) : Prop :=
  ∀ g : C(↥B,T), (∀ x : B, g x ∈ D x) → ∃ w : C(X,T), (∀ x, w x ∈ D x) ∧ ∀ x : B, w x.val = g x

def CubeExt (D : (N → I) → Set T) := ExtendsAt (Bd N) D

structure Chord (a b : I) where
  u : I → I
  cont : Continuous u
  mono : StrictMono u
  lo : u 0 = a
  hi : u 1 = b
  fill : ∀ z, a ≤ z → z ≤ b → ∃ x, u x = z

def chord (a b : I) (hab : a < b) : Chord a b where
  u := Icc.convexComb a b
  cont := Icc.continuous_convexComb _ _
  mono := by
    intro x y h
    rw [Subtype.mk_lt_mk]
    change ((Icc.convexComb a b x : I) : ℝ) < ↑(Icc.convexComb a b y)
    rw [Icc.coe_convexComb,Icc.coe_convexComb]
    nlinarith [show (a : ℝ) < b from hab, show (x : ℝ) < y from h]
  lo := Icc.convexComb_zero _ _
  hi := Icc.convexComb_one _ _
  fill z az zb := ⟨_, (Icc.eq_convexComb az zb).symm⟩

section
variable [DecidableEq N] (i : N)
def slice (t : I) (x : {j // j ≠ i} → I) := Cube.insertAt i (t,x)
lemma slice_cont (t : I) : Continuous (slice i t) :=
  (Cube.insertAt i).continuous.comp (continuous_const.prodMk continuous_id)
@[simp] lemma slice_self (t : I) (x) : slice i t x i = t := by
  simp [slice,Cube.insertAt,Homeomorph.funSplitAt_symm_apply]
lemma slice_of_ne (t : I) (x) {j : N} (h : j ≠ i) : slice i t x j = x ⟨j,h⟩ := by
  simp [slice,Cube.insertAt,Homeomorph.funSplitAt_symm_apply,h]
def scale (u : I → I) (x : N → I) : N → I := update x i (u (x i))
@[simp] lemma scale_self (u : I → I) (x) : scale i u x i = u (x i) := update_self .. 
lemma scale_of_ne (u : I → I) (x) {j : N} (h : j ≠ i) : scale i u x j = x j :=
  update_of_ne h .. 
lemma scale_cont {u : I → I} (hu : Continuous u) : Continuous (scale i u) := by
  apply continuous_pi
  intro j
  by_cases e : j = i
  · subst j
    simp only [scale_self]
    exact hu.comp (continuous_apply _)
  · simp only [scale_of_ne i _ _ e]
    exact continuous_apply _
lemma scale_inj {u : I → I} (hu : StrictMono u) : Function.Injective (scale i u) := by
  intro x y h
  funext j
  have e := congrFun h j
  by_cases hj : j = i
  · subst j
    simp only [scale_self] at e
    exact hu.injective e
  · simpa only [scale_of_ne i _ _ hj] using e
lemma scale_range {a b : I} (u : Chord a b) (x : N → I) (ha : a ≤ x i) (hb : x i ≤ b) :
    ∃ y, scale i u.u y = x := by
  obtain ⟨t,ht⟩ := u.fill _ ha hb
  exact ⟨update x i t, by simp [scale, ht]⟩

lemma bd_scale {t : I} {a b : I} (u : Chord a b) (h : a = 0 ∨ a = t) (k : b = 1 ∨ b = t)
    (x : N → I) (hx : x ∈ Bd N) :
    scale i u.u x ∈ Bd N ∪ {y | y i = t} := by
  obtain ⟨j,hj⟩ := hx
  by_cases e : j = i
  · subst j
    rcases hj with hj|hj
    · rcases h with h|h
      · exact Or.inl ⟨i,Or.inl (by rw [scale_self,hj,u.lo,h])⟩
      · exact Or.inr (by change scale i _ _ i = _; rw [scale_self,hj,u.lo,h])
    · rcases k with k|k
      · exact Or.inl ⟨i,Or.inr (by rw [scale_self,hj,u.hi,k])⟩
      · exact Or.inr (by change scale i _ _ i = _; rw [scale_self,hj,u.hi,k])
  exact Or.inl ⟨j, by rwa [scale_of_ne _ _ _ e]⟩

lemma bd_unscale {t : I} {a b : I} (u : Chord a b) (h : a = t ∨ b = t)
    (x : N → I) (hx : scale i u.u x ∈ Bd N ∪ {y | y i = t}) :
    x ∈ Bd N := by
  have h0 := u.mono.monotone (show 0 ≤ x i from unitInterval.nonneg')
  have h1 := u.mono.monotone (show x i ≤ 1 from unitInterval.le_one')
  rcases hx with ⟨j,hj⟩|ht
  · by_cases e : j = i
    · subst j
      rw [scale_self] at hj
      exact ⟨i, hj.imp (fun e => u.mono.injective (le_antisymm
        (e.le.trans (unitInterval.nonneg')) h0)) (fun e => u.mono.injective
          (le_antisymm h1 ((unitInterval.le_one').trans e.ge)))⟩
    exact ⟨j, by rwa [scale_of_ne _ _ _ e] at hj⟩
  change scale i u.u x i = t at ht
  rw [scale_self] at ht
  by_cases ha : a = t
  · exact ⟨i,Or.inl (u.mono.injective (ht.trans (u.lo.trans ha).symm))⟩
  by_cases hb : b = t
  · exact ⟨i,Or.inr (u.mono.injective (ht.trans (u.hi.trans hb).symm))⟩
  exact (h.elim ha hb).elim
variable [Finite N]
lemma expand {t : I} (h0 : 0 < t) (h1 : t < 1) (D : (N → I) → Set T)
    (hM : CubeExt (D ∘ slice i t)) (hL : CubeExt (D ∘ scale i (chord 0 t h0).u))
    (hR : CubeExt (D ∘ scale i (chord t 1 h1).u)) : CubeExt D := by
  intro g hg
  have : CompactSpace (Bd N) := isCompact_iff_compactSpace.mp (bdclosed N).isCompact
  let S := Bd N ∪ {x : N → I | x i = t}
  let Z := {j // j ≠ i} → I
  let a : Bd N → S := fun x => ⟨x,Or.inl x.2⟩
  let b : Z → S := fun y => ⟨slice i t y,Or.inr (slice_self ..)⟩
  let v : Bd {j // j ≠ i} → Bd N :=
    fun y => ⟨slice i t y, Cube.insertAt_boundary i (Or.inr y.2)⟩
  have hv : Continuous v :=
    ((slice_cont i t).comp continuous_subtype_val).subtype_mk _
  obtain ⟨m,hm,em⟩ := hM ⟨_,g.continuous.comp hv⟩ (fun y => hg (v y))
  have cov : ∀ y : S, (∃ x, a x = y) ∨ (∃ z, b z = y) := by
    rintro ⟨y,hy|hy⟩
    · exact Or.inl ⟨⟨y,hy⟩,rfl⟩
    · refine Or.inr ⟨fun j => y j, Subtype.ext ?_⟩
      change slice i t _ = y
      funext j
      by_cases h : j = i
      · subst j
        exact (slice_self ..).trans (Eq.symm hy)
      exact slice_of_ne _ _ _ h
  have eb : Function.Injective b := fun x y e =>
    (Prod.mk.inj ((Cube.insertAt i).injective (congrArg Subtype.val e))).2
  have e : ∀ x y, a x = b y → g x = m y := by
    intro x y h
    have hxy : x.val = slice i t y := congrArg Subtype.val h
    obtain ⟨j,hj⟩ := x.2
    rw [hxy] at hj
    have hji : j ≠ i := by
      rintro rfl
      rw [slice_self] at hj
      exact hj.elim h0.ne' h1.ne
    rw [slice_of_ne i _ _ hji] at hj
    let z : Bd {j // j ≠ i} := ⟨y,⟨⟨j,hji⟩,hj⟩⟩
    exact (congrArg g (show x = v z from Subtype.ext hxy)).trans (em z).symm
  obtain ⟨w,wa,wb⟩ := paste a b g m (continuous_subtype_val.subtype_mk _)
    ((slice_cont i t).subtype_mk _) g.continuous m.continuous cov
    (fun _ _ h => Subtype.ext (congrArg (fun v : S => v.val) h)) eb e
  have hw (y : S) : w y ∈ D y := by
    rcases cov y with ⟨z,rfl⟩|⟨z,rfl⟩
    · rw [wa]; exact hg z
    · rw [wb]; exact hm z
  have run {l r : I} (u : Chord l r) (al : l = 0 ∨ l = t) (br : r = 1 ∨ r = t)
      (eq : l = t ∨ r = t) (h : CubeExt (D ∘ scale i u.u)) :
      ∃ F : C(N → I,T), (∀ x, F x ∈ D (scale i u.u x)) ∧
        ∀ x (hx : scale i u.u x ∈ S), F x = w ⟨_,hx⟩ := by
    let j : Bd N → S := fun x => ⟨_,bd_scale i u al br _ x.2⟩
    have cj : Continuous j :=
      ((scale_cont i u.cont).comp continuous_subtype_val).subtype_mk _
    obtain ⟨F,hF,eF⟩ := h ⟨_,w.continuous.comp cj⟩ (fun x => hw (j x))
    exact ⟨F,hF,fun x hx => eF ⟨x,bd_unscale i u eq x hx⟩⟩
  let u := chord 0 t h0
  let v' := chord t 1 h1
  obtain ⟨L,hl,el⟩ := run u (.inl rfl) (.inr rfl) (.inr rfl) hL
  obtain ⟨R,hr,er⟩ := run v' (.inr rfl) (.inl rfl) (.inl rfl) hR
  have cov' (x : N → I) : (∃ y, scale i u.u y = x) ∨ (∃ y, scale i v'.u y = x) :=
    (le_total (x i) t).imp (scale_range i u x unitInterval.nonneg')
      (fun h => scale_range i v' x h unitInterval.le_one')
  have e' : ∀ x y, scale i u.u x = scale i v'.u y → L x = R y := by
    intro x y h
    have ht : scale i u.u x i = t := by
      apply le_antisymm
      · rw [scale_self]
        exact (u.mono.monotone unitInterval.le_one').trans u.hi.le
      · rw [h,scale_self]
        exact v'.lo.ge.trans (v'.mono.monotone unitInterval.nonneg')
    have hs : scale i u.u x ∈ S := Or.inr ht
    rw [el x hs,er y (h ▸ hs)]
    exact congrArg w (Subtype.ext h)
  obtain ⟨F,eL,eR⟩ := paste _ _ L R (scale_cont i u.cont) (scale_cont i v'.cont)
    L.continuous R.continuous cov' (scale_inj i u.mono) (scale_inj i v'.mono) e'
  refine ⟨F, ?_, ?_⟩
  · intro x
    rcases cov' x with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [eL]; exact hl y
    · rw [eR]; exact hr y
  · rintro ⟨x,hx⟩
    rcases cov' x with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact (eL y).trans ((el y (.inl hx)).trans (wa ⟨_,hx⟩))
    · exact (eR y).trans ((er y (.inl hx)).trans (wa ⟨_,hx⟩))
end

-- Subdivision of a cube subordinate to an open cover.
def Touch (x y : N → I) := ∀ i, y i = 0 ∨ y i = 1 → x i = y i
def CutRespect (x y z : I) : Prop := (y ≤ z → x ≤ z) ∧ (z ≤ y → z ≤ x)
def Coord (p : (N → I) → I) : Prop :=
  (∃ c, ∀ x, p x = c) ∨ ∃ i, ∃ (u : I → I), StrictMono u ∧ Continuous u ∧ ∀ x, p x = u (x i)
def BoxMap (φ : (N → I) → J → I) := ∀ j, Coord fun x => φ x j
lemma Coord.comp {p : (J → I) → I} {φ : (N → I) → J → I} (hp : Coord p) (h : BoxMap φ) :
    Coord (p ∘ φ) := by
  rcases hp with ⟨c,hc⟩|⟨i,u,hu,cu,e⟩
  · exact Or.inl ⟨c,fun x => hc _⟩
  rcases h i with ⟨d,hd⟩|⟨k,v,hv,cv,e'⟩
  · exact Or.inl ⟨u d,fun x => (e _).trans (congrArg u (hd x))⟩
  exact Or.inr ⟨k,u ∘ v,hu.comp hv,cu.comp cv, fun x =>
    (e _).trans (congrArg u (e' x))⟩
lemma coordProj (i : N) : Coord (fun x => x i) :=
  Or.inr ⟨i,_root_.id,strictMono_id,continuous_id,fun _ => rfl⟩
lemma BoxMap.cont {φ : (N → I) → J → I} (h : BoxMap φ) : Continuous φ := by
  apply continuous_pi
  intro i
  rcases h i with ⟨c,hc⟩|⟨i,u,_,cu,e⟩
  · simp only [hc]; exact continuous_const
  · simp only [e]; exact cu.comp (continuous_apply _)
lemma BoxMap.touch {φ : (N → I) → J → I} (h : BoxMap φ) {x y} (e : Touch x y) :
    Touch (φ x) (φ y) := by
  intro i hi
  rcases h i with ⟨c,hc⟩|⟨j,u,hu,_,e'⟩
  all_goals dsimp only at *
  · rw [hc,hc]
  rw [e',e']
  congr 1
  apply e
  rw [e'] at hi
  exact hi.imp (fun a => hu.injective (le_antisymm (a.le.trans unitInterval.nonneg')
    (hu.monotone unitInterval.nonneg'))) (fun a => hu.injective
      (le_antisymm (hu.monotone unitInterval.le_one') (unitInterval.le_one'.trans a.ge)))
lemma box_slice [DecidableEq N] (i : N) (t : I) : BoxMap (slice i t) := by
  intro j
  by_cases e : j = i
  · subst j; exact Or.inl ⟨t,fun _ => slice_self ..⟩
  simp only [slice_of_ne i _ _ e]
  exact coordProj _
lemma box_scale [DecidableEq N] (i : N) {a b : I} (u : Chord a b) :
    BoxMap (scale i u.u) := by
  intro j
  by_cases e : j = i
  · subst j; exact Or.inr ⟨i,_,u.mono,u.cont,fun _ => scale_self ..⟩
  simp only [scale_of_ne i _ _ e]
  exact coordProj _
lemma Coord.reg {p : (N → I) → I} {t : I} (hp : Coord p)
    (h : (∀ x, p x ≤ t) ∨ (∀ x, t ≤ p x)) {x y} (he : Touch x y) :
    CutRespect (p x) (p y) t := by
  rcases hp with ⟨c,hc⟩|⟨j,u,hu,_,e⟩
  · rw [hc,hc]; exact ⟨fun a => a,fun a => a⟩
  simp only [e] at h ⊢
  rcases h with h|h
  · refine ⟨fun _ => h x,fun hy => ?_⟩
    have e' : y j = 1 := le_antisymm unitInterval.le_one'
      (hu.le_iff_le.mp ((h (fun _ => 1)).trans hy))
    rwa [he j (Or.inr e')]
  · refine ⟨fun hy => ?_,fun _ => h x⟩
    have e' : y j = 0 := le_antisymm (hu.le_iff_le.mp (hy.trans (h (fun _ => 0))))
      unitInterval.nonneg'
    rwa [he j (Or.inl e')]

lemma subdivide [Finite N] (p : (N → I) → I) (t : I) (hp : Coord p)
    (D : (N → I) → Set T)
    (h : ∀ {K : Type} [Finite K] (φ : (K → I) → N → I), BoxMap φ →
      ((∀ x, p (φ x) ≤ t) ∨ (∀ x, t ≤ p (φ x))) → CubeExt (D ∘ φ)) :
    CubeExt D := by
  classical
  by_cases he : (∀ x, p x ≤ t) ∨ (∀ x, t ≤ p x)
  · exact h _root_.id coordProj he
  push Not at he
  obtain ⟨⟨x,hx⟩,y,hy⟩ := he
  rcases hp with ⟨c,hc⟩|⟨i,u,hu,cu,e⟩
  · rw [hc] at hx hy; exact (lt_asymm hx hy).elim
  rw [e] at hx hy
  have l := (hu.monotone (show 0 ≤ y i from unitInterval.nonneg')).trans_lt hy
  have r := hx.trans_le (hu.monotone unitInterval.le_one')
  obtain ⟨a,_,ea⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from zero_le_one)
    cu.continuousOn (show t ∈ Icc (u 0) (u 1) from ⟨l.le,r.le⟩)
  have h0 : 0 < a := hu.lt_iff_lt.mp (l.trans_eq ea.symm)
  have h1 : a < 1 := hu.lt_iff_lt.mp (ea.trans_lt r)
  apply expand i h0 h1
  · apply h _ (box_slice i a)
    exact Or.inl fun z => by rw [e,slice_self,ea]
  · apply h _ (box_scale i (chord 0 a h0))
    left; intro z
    rw [e,scale_self,← ea]
    exact hu.monotone (((chord 0 a h0).mono.monotone unitInterval.le_one').trans
      (chord 0 a h0).hi.le)
  · apply h _ (box_scale i (chord a 1 h1))
    right; intro z
    rw [e,scale_self,← ea]
    exact hu.monotone ((chord a 1 h1).lo.ge.trans
      ((chord a 1 h1).mono.monotone unitInterval.nonneg'))

omit [TopologicalSpace Z] in
lemma cubeCut (D : (J → I) → Set T) (U : (J → I) → Set Z)
    (s : Finset (J × I))
    (h : ∀ x y, (∀ c ∈ s, CutRespect (x c.1) (y c.1) c.2) → U y ⊆ U x)
    (hloc : ∀ {K : Type} [Finite K] (φ : (K → I) → J → I), BoxMap φ →
      (∀ x y, Touch x y → U (φ y) ⊆ U (φ x)) → CubeExt (D ∘ φ)) [Finite J] :
    CubeExt D := by
  classical
  have aux (r : Finset (J × I)) :
      ∀ {K : Type} [Finite K] (φ : (K → I) → J → I), BoxMap φ →
      (∀ x y, Touch x y → ∀ c ∈ s, c ∉ r →
        CutRespect (φ x c.1) (φ y c.1) c.2) → CubeExt (D ∘ φ) := by
    induction r using Finset.induction_on with
    | empty =>
      intro K _ φ hφ he
      exact hloc _ hφ fun x y e => h _ _ (fun c hc => he x y e c hc (by simp))
    | @insert c r _ ih =>
      intro K _ φ hφ he
      apply subdivide _ c.2 (hφ c.1)
      intro N _ ψ hψ hside
      apply ih (φ ∘ ψ) (fun j => (hφ j).comp hψ)
      intro x y e d hd hdr
      by_cases ed : d = c
      · subst d
        exact ((hφ c.1).comp hψ).reg hside e
      exact he _ _ (hψ.touch e) d hd (by simp [ed,hdr])
  exact aux s _root_.id coordProj (fun _ _ _ _ a b => (b a).elim)

omit [TopologicalSpace Z] in
lemma localCube [Finite N] (D : (N → I) → Set T) (O : Z → Set (N → I)) (hO : ∀ j, IsOpen (O j))
    (cov : ∀ x, ∃ j, x ∈ O j)
    (W : Z → Set T)
    (g : C(↥(Bd N),T)) (hg : ∀ x : Bd N, g x ∈ D x)
    (hD : ∀ (x : Bd N) j, x.val ∈ O j → g x ∈ W j)
    (loc : ∀ {K : Type} [Finite K] (φ : (K → I) → N → I), Continuous φ →
      ∀ A : Set Z, A.Nonempty → A.Finite → (∀ j ∈ A, ∀ x, φ x ∈ O j) →
      CubeExt (fun x => D (φ x) ∩ {w | ∀ j ∈ A, w ∈ W j})) :
    ∃ w : C(N → I,T), (∀ x, w x ∈ D x) ∧ ∀ x : Bd N, w x.val = g x := by
  classical
  letI := Fintype.ofFinite N
  choose j hj using cov
  choose r hr sub using fun x => Metric.isOpen_iff.mp (hO (j x)) x (hj x)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Metric.ball x (r x/2)) (fun _ => Metric.isOpen_ball) (fun x _ =>
      mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos (hr x))⟩)
  let C (x : N → I) := Metric.closedBall x (r x/2)
  let U (x : N → I) := {z : ↥t | x ∈ C z.1}
  have hu (x : N → I) : (U x).Nonempty := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hz',e⟩ := mem_iUnion.mp hz
    exact ⟨⟨z,hz'⟩,Metric.ball_subset_closedBall e⟩
  have ho (x : N → I) (z : t) (e : z ∈ U x) : x ∈ O (j z) :=
    sub _ ((Metric.closedBall_subset_ball (half_lt_self (hr z))) e)
  let cut := fun (u : ↥t × N × Bool) =>
    (u.2.1, projIcc 0 1 (zero_le_one : (0:ℝ) ≤ 1)
      ((u.1.1 u.2.1:ℝ) + (if u.2.2 then r u.1/2 else -(r u.1/2))))
  let E := fun x => D x ∩ {w | ∀ z ∈ U x, w ∈ W (j z)}
  suffices h : CubeExt E by
    obtain ⟨w,hw,ew⟩ := h g (fun x => ⟨hg x,fun z hz => hD _ _ (ho _ z hz)⟩)
    exact ⟨w,fun x => (hw x).1,ew⟩
  apply cubeCut E U (Finset.univ.image cut)
  · intro x y e z hz
    have ey := (dist_pi_le_iff (half_pos (hr z)).le).mp (Metric.mem_closedBall.mp hz)
    apply Metric.mem_closedBall.mpr
    rw [dist_pi_le_iff (half_pos (hr z)).le]
    intro i
    have ei := ey i
    rw [Subtype.dist_eq,Real.dist_eq,abs_le] at ei ⊢
    have low := e _ (Finset.mem_image_of_mem cut (Finset.mem_univ (z,i,false)))
    have high := e _ (Finset.mem_image_of_mem cut (Finset.mem_univ (z,i,true)))
    simp only [cut,Bool.false_eq_true,if_false,if_true, CutRespect] at low high
    rw [← sub_eq_add_neg] at low
    have h0 := unitInterval.nonneg (y i)
    have h1 := unitInterval.le_one (y i)
    have h2 := unitInterval.nonneg (z.val i)
    have h3 := unitInterval.le_one (z.val i)
    have hr' := hr z
    let l := (z.val i:ℝ) - r z/2
    let u := (z.val i:ℝ) + r z/2
    have yl : l ≤ (y i:ℝ) := by dsimp [l]; linarith [ei.1]
    have yu : (y i:ℝ) ≤ u := by dsimp [u]; linarith [ei.2]
    have l1 : l ≤ 1 := yl.trans h1
    have u0 : 0 ≤ u := h0.trans yu
    have xl : max 0 (min 1 l) ≤ (x i:ℝ) := low.2
      (show max 0 (min 1 l) ≤ (y i:ℝ) from max_le h0 ((min_le_right _ _).trans yl))
    have xu : (x i:ℝ) ≤ max 0 (min 1 u) := high.1
      (show (y i:ℝ) ≤ max 0 (min 1 u) from (le_min h1 yu).trans (le_max_right _ _))
    have e1 : l ≤ (x i:ℝ) := (le_min l1 le_rfl).trans ((le_max_right _ _).trans xl)
    have e2 : (x i:ℝ) ≤ u := xu.trans (max_le u0 (min_le_right _ _))
    dsimp [l,u] at e1 e2
    constructor <;> linarith
  · intro K _ φ hp h
    let m : K → I := fun _ => ⟨1/2,by constructor <;> norm_num⟩
    have em : m ∉ Bd K := by
      rintro ⟨i,hi⟩
      rcases hi with h|h <;> apply_fun Subtype.val at h <;> norm_num [m] at h
    let A := (fun z : t => j z) '' (U (φ m))
    have aO (z : Z) (hz : z ∈ A) (x : K → I) : φ x ∈ O z := by
      obtain ⟨v,hv,rfl⟩ := hz
      exact ho _ _ (h x m (fun i e => (em ⟨i,e⟩).elim) hv)
    intro b hb
    obtain ⟨w,hw,e⟩ := loc φ hp.cont A ((hu _).image _) (Set.toFinite _ |>.image _) aO b
      (fun x => ⟨(hb x).1,by
        rintro _ ⟨z,hz,rfl⟩
        exact (hb x).2 z (h x m (fun i e => (em ⟨i,e⟩).elim) hz)⟩)
    refine ⟨w,?_,e⟩
    intro x
    by_cases hx : x ∈ Bd K
    · rw [e ⟨x,hx⟩]
      exact hb ⟨x,hx⟩
    exact ⟨(hw x).1, fun z hz => (hw x).2 _ ⟨z,h m x (fun i e => (hx ⟨i,e⟩).elim) hz,rfl⟩⟩

-- Homotopy extension for disks and their boundary cylinders.
def Disc (B : Set X) := ∃ (N : Type) (_ : Finite N) (e : X ≃ₜ (N → I)), ∀ x, x ∈ B ↔ e x ∈ Bd N
def sides (B : Set X) : Set (X × I) := {x | x.1 ∈ B ∨ x.2 = 0 ∨ x.2 = 1}

lemma unitDisc (N : Type) [Finite N] : Disc (Bd N) :=
  ⟨N,inferInstance,Homeomorph.refl _,fun _ => Iff.rfl⟩
lemma Disc.compact {B : Set X} (h : Disc B) : CompactSpace X := by
  obtain ⟨N,_,e,_⟩ := h
  exact e.symm.compactSpace
lemma Disc.t2 {B : Set X} (h : Disc B) : T2Space X := by
  obtain ⟨N,_,e,_⟩ := h
  exact e.isEmbedding.t2Space
lemma Disc.closed {B : Set X} (h : Disc B) : IsClosed B := by
  obtain ⟨N,_,e,he⟩ := h
  rw [show B = e ⁻¹' Bd N from Set.ext he]
  exact (bdclosed _).preimage e.continuous

lemma Disc.cyl {B : Set X} (h : Disc B) : Disc (sides B) := by
  obtain ⟨N,_,e,he⟩ := h
  let w : X × I ≃ₜ (Option N → I) := {
    toFun := fun x j => j.elim x.2 (e x.1)
    invFun := fun y => (e.symm fun i => y (some i),y none)
    left_inv := fun x => Prod.ext (e.symm_apply_apply _) rfl
    right_inv := fun y => by
      funext i; cases i
      · rfl
      · simp
    continuous_toFun := by
      apply continuous_pi
      rintro (_|j)
      · exact continuous_snd
      exact (continuous_apply _).comp (e.continuous.comp continuous_fst)
    continuous_invFun := (e.symm.continuous.comp (continuous_pi fun i =>
      continuous_apply (some i))).prodMk (continuous_apply none) }
  refine ⟨_,inferInstance,w,fun x => ?_⟩
  change x.1 ∈ B ∨ x.2 = 0 ∨ x.2 = 1 ↔ _
  rw [he]
  constructor
  · rintro (⟨j,h⟩|h)
    · exact ⟨some j,h⟩
    exact ⟨none,h⟩
  · rintro ⟨_|j,h⟩
    · exact Or.inr h
    exact Or.inl ⟨j,h⟩

lemma cubeHorn (N : Type) [Finite N] :
    ∃ w : C((N → I) × I, (N → I) × I),
      (∀ x, (w x).1 ∈ Bd N ∨ (w x).2 = 0) ∧
      ∀ x, x.1 ∈ Bd N ∨ x.2 = 0 → w x = x := by
  classical
  letI := Fintype.ofFinite N
  let a (j : Option N) (x : (N → I) × I) :=
    j.elim (1 - (x.2:ℝ)/2) (fun i => |2 * (x.1 i:ℝ) - 1|)
  let r (x : (N → I) × I) := Finset.univ.sup' (Finset.univ_nonempty (α := Option N))
    (fun j => a j x)
  have cr : Continuous r := by
    apply Continuous.finset_sup'_apply
    rintro (_|i) _ <;> simp only [a,Option.elim] <;> fun_prop
  have le (x) (j : Option N) : a j x ≤ r x :=
    Finset.le_sup' (fun j => a j x) (Finset.mem_univ j)
  have rp (x) : 0 < r x :=
    lt_of_lt_of_le (by change 0 < 1 - (x.2:ℝ)/2; linarith [x.2.2.2]) (le x none)
  let p := projIcc 0 1 (zero_le_one : (0:ℝ) ≤ 1)
  have cp : Continuous p := continuous_projIcc
  let w (x : (N → I) × I) :=
    ((fun i => p (((2*(x.1 i:ℝ)-1)/r x + 1)/2)),p ((x.2:ℝ) - 2 + 2*r x))
  have cw : Continuous w := by
    unfold w
    have rn (x) := (rp x).ne'
    exact (continuous_pi fun i => cp.comp (by fun_prop (disch := exact rn))).prodMk
      (cp.comp (by fun_prop))
  refine ⟨⟨w,cw⟩,?_,?_⟩
  · intro x
    obtain ⟨_|j,_,hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option N))
      (fun j => a j x)
    · right
      change r x = 1 - (x.2:ℝ)/2 at hj
      change p _ = 0
      rw [hj,show (x.2:ℝ)-2+2*(1-(x.2:ℝ)/2) = 0 by ring]
      exact projIcc_left _
    · change r x = |2*(x.1 j:ℝ)-1| at hj
      left
      refine ⟨j,?_⟩
      change p _ = 0 ∨ p _ = 1
      rcases le_total 0 (2*(x.1 j:ℝ)-1) with h|h
      · rw [abs_of_nonneg h] at hj
        right
        rw [← hj,div_self (rp x).ne',show ((1:ℝ)+1)/2=1 by norm_num]
        exact projIcc_right _
      · rw [abs_of_nonpos h] at hj
        left
        have eq := neg_eq_iff_eq_neg.mp hj.symm
        rw [eq, neg_div, div_self (rp x).ne',show (-(1:ℝ)+1)/2=0 by norm_num]
        exact projIcc_left _
  · intro x hx
    have re : r x = 1 := by
      apply le_antisymm
      · apply Finset.sup'_le
        rintro (_|j) _
        · change 1 - (x.2:ℝ)/2 ≤ 1
          linarith [x.2.2.1]
        · change |2*(x.1 j:ℝ)-1| ≤ 1
          rw [abs_le]
          constructor <;> linarith [(x.1 j).2.1,(x.1 j).2.2]
      rcases hx with ⟨j,hj⟩|h
      · apply le_trans _ (le x (some j))
        rcases hj with h|h <;> norm_num [a,h]
      apply le_trans _ (le x none)
      norm_num [a,h]
    change w x = x
    apply Prod.ext
    · funext j
      change p _ = x.1 j
      rw [re,show ((2*(x.1 j:ℝ)-1)/1+1)/2 = (x.1 j:ℝ) by ring]
      exact projIcc_val _ _
    · change p _ = x.2
      rw [re,show (x.2:ℝ)-2+2*1 = (x.2:ℝ) by ring]
      exact projIcc_val _ _

lemma Disc.hep {B : Set X} (h : Disc B) (f : X → T) (g : ↥B × I → T)
    (cf : Continuous f) (cg : Continuous g) (he : ∀ x : B, f x = g (x,0)) :
    ∃ w : C(X × I,T), (∀ x, w (x,0) = f x) ∧ ∀ (x : B) t, w (x.val,t) = g (x,t) := by
  have := h.t2
  have := h.compact
  have : CompactSpace B := isCompact_iff_compactSpace.mp h.closed.isCompact
  let S : Set (X × I) := {x | x.1 ∈ B ∨ x.2 = 0}
  let a : X → S := fun x => ⟨(x,0),Or.inr rfl⟩
  let b : B × I → S := fun x => ⟨(x.1,x.2),Or.inl x.1.2⟩
  have cv : ∀ y : S, (∃ x, a x = y) ∨ ∃ x, b x = y := by
    rintro ⟨⟨x,t⟩,ht⟩
    change x ∈ B ∨ t = 0 at ht
    rcases ht with e|rfl
    · exact Or.inr ⟨(⟨x,e⟩,t),rfl⟩
    exact Or.inl ⟨x,rfl⟩
  have c (x) (y) (e : a x = b y) : f x = g y := by
    have ee : (x,(0:I)) = (y.1.val,y.2) := congrArg Subtype.val e
    rw [(Prod.mk.inj ee).1,he, (Prod.mk.inj ee).2]
  obtain ⟨w,wa,wb⟩ := paste a b f g (by unfold a; fun_prop) (by unfold b; fun_prop)
    cf cg cv (fun _ _ e => congrArg (fun z : S => z.val.1) e)
    (fun _ _ e => Prod.ext (Subtype.ext (congrArg (fun z : S => z.val.1) e))
      (congrArg (fun z : S => z.val.2) e)) c
  obtain ⟨N,_,e,he'⟩ := h
  obtain ⟨u,hu,eu⟩ := cubeHorn N
  let q := e.prodCongr (Homeomorph.refl I)
  have hm (x : X × I) : q.symm (u (q x)) ∈ S := by
    change e.symm _ ∈ B ∨ _ = _
    rw [he',e.apply_symm_apply]
    exact hu _
  let p : X × I → S := fun x => ⟨_,hm x⟩
  have ep (x : X × I) (hx : x ∈ S) : p x = ⟨x,hx⟩ := by
    apply Subtype.ext
    change q.symm (u (q x)) = x
    rw [eu, q.symm_apply_apply]
    exact hx.imp (he' _).mp _root_.id
  refine ⟨⟨_, w.continuous.comp ((q.symm.continuous.comp
    (u.continuous.comp q.continuous)).subtype_mk hm)⟩,fun x => ?_,fun x t => ?_⟩
  · exact (congrArg w (ep _ (.inr rfl))).trans (wa x)
  · exact (congrArg w (ep _ (.inl x.2))).trans (wb (x,t))

lemma Disc.ends {B : Set X} (h : Disc B) (a b : X → T) (s : B × I → T)
    (ca : Continuous a) (cb : Continuous b) (cs : Continuous s)
    (ea : ∀ x : B, a x = s (x,0)) (eb : ∀ x : B, b x = s (x,1)) :
    ∃ w : C(↥(sides B),T),
      (∀ x, w ⟨(x,0),Or.inr (Or.inl rfl)⟩ = a x) ∧
      (∀ x, w ⟨(x,1),Or.inr (Or.inr rfl)⟩ = b x) ∧
      ∀ (x : B) t, w ⟨(x.val,t),Or.inl x.2⟩ = s (x,t) := by
  have := h.t2
  have := h.compact
  have : CompactSpace B := isCompact_iff_compactSpace.mp h.closed.isCompact
  let l : X × Bool → sides B := fun x =>
    ⟨(x.1,cond x.2 1 0),Or.inr (by cases x.2 <;> simp)⟩
  let r : B × I → sides B := fun x => ⟨(x.1,x.2),Or.inl x.1.2⟩
  let p : X × Bool → T := fun x => cond x.2 (b x.1) (a x.1)
  have cv (y : sides B) : (∃ x, l x = y) ∨ ∃ x, r x = y := by
    rcases y with ⟨⟨x,t⟩,ht⟩
    change x ∈ B ∨ t = 0 ∨ t = 1 at ht
    rcases ht with e|rfl|rfl
    · exact Or.inr ⟨(⟨x,e⟩,t),rfl⟩
    · exact Or.inl ⟨(x,false),rfl⟩
    · exact Or.inl ⟨(x,true),rfl⟩
  have e (x) (y) (eq : l x = r y) : p x = s y := by
    have ee : (x.1,cond x.2 (1:I) 0) = (y.1.val,y.2) := congrArg Subtype.val eq
    rcases x with ⟨x,_|_⟩
    · change a x = _
      rw [show x = _ from (Prod.mk.inj ee).1,ea, show 0 = y.2 from (Prod.mk.inj ee).2]
    · change b x = _
      rw [show x = _ from (Prod.mk.inj ee).1,eb, show 1 = y.2 from (Prod.mk.inj ee).2]
  have il : Function.Injective l := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have h' : (x,cond i (1:I) 0) = (y,cond j 1 0) := congrArg Subtype.val he
    cases i <;> cases j <;> simp_all only [cond_false,cond_true, Prod.mk.injEq,
      zero_ne_one,one_ne_zero,and_false,and_true, true_and, eq_self, Bool.false_eq_true,
      Bool.true_eq_false]
  obtain ⟨w,wl,wr⟩ := paste l r p s
    (by apply continuous_prod_of_discrete_right.mpr; rintro (_|_) <;> unfold l <;> fun_prop)
    (by unfold r; fun_prop) (continuous_prod_of_discrete_right.mpr (by rintro (_|_);exact ca;exact cb))
    cs cv il (fun _ _ he => Prod.ext (Subtype.ext (congrArg (fun z : sides B => z.val.1) he))
      (congrArg (fun z : sides B => z.val.2) he)) e
  exact ⟨w,fun x => wl (x,false),fun x => wl (x,true),fun x t => wr (x,t)⟩

lemma Disc.square {B : Set X} (h : Disc B) (w : X × I → T) (a b : X × I → T)
    (s : (B × I) × I → T) (cw : Continuous w) (ca : Continuous a) (cb : Continuous b)
    (cs : Continuous s)
    (ea : ∀ (x : B) u, a (x.val,u) = s ((x,0),u))
    (eb : ∀ (x : B) u, b (x.val,u) = s ((x,1),u))
    (wa : ∀ x, w (x,0) = a (x,0)) (wb : ∀ x, w (x,1) = b (x,0))
    (ws : ∀ (x : B) t, w (x.val,t) = s ((x,t),0)) :
    ∃ v : C(X × I,T), (∀ x, v (x,0) = a (x,1)) ∧ (∀ x, v (x,1) = b (x,1)) ∧
      ∀ (x : B) t, v (x.val,t) = s ((x,t),1) := by
  let A : C(X,C(I,T)) := (⟨a,ca⟩ : C(X × I,T)).curry
  let E : C(X,C(I,T)) := (⟨b,cb⟩ : C(X × I,T)).curry
  let S : C(B × I,C(I,T)) := (⟨s,cs⟩ : C((B × I) × I,T)).curry
  obtain ⟨g,ga,gb,gs⟩ := h.ends A E S A.continuous E.continuous S.continuous
    (fun x => ContinuousMap.ext (ea x)) (fun x => ContinuousMap.ext (eb x))
  have e (x : sides B) : w x = g x 0 := by
    rcases x with ⟨⟨x,t⟩,ht⟩
    change x ∈ B ∨ t = 0 ∨ t = 1 at ht
    rcases ht with p|rfl|rfl
    · rw [gs ⟨x,p⟩ t]; exact ws ⟨x,p⟩ t
    · rw [ga]; exact wa x
    · rw [gb]; exact wb x
  obtain ⟨u,_,eu⟩ := h.cyl.hep w (fun x => g x.1 x.2) cw
    ((g.continuous.comp continuous_fst).eval continuous_snd) e
  refine ⟨⟨fun x => u (x,1),u.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun x => ?_,fun x => ?_,fun x t => ?_⟩
  · exact (eu ⟨(x,0),.inr (.inl rfl)⟩ 1).trans (congrArg (fun z => z 1) (ga x))
  · exact (eu ⟨(x,1),.inr (.inr rfl)⟩ 1).trans (congrArg (fun z => z 1) (gb x))
  · exact (eu ⟨(x,t),.inl x.2⟩ 1).trans (congrArg (fun z => z 1) (gs x t))

-- The relative cube lifting property and the open cover criterion.
def Filled (f : X → Y) {B : Set T} (F : T → Y) (g : B → X) (s : B × I → Y) : Prop :=
    ∃ G : C(T,X), (∀ x : B, G x.val = g x) ∧ ∃ H : C(T × I,Y),
      (∀ x, H (x,0) = f (G x)) ∧ (∀ x, H (x,1) = F x) ∧
      ∀ (x : B) t, H (x.val,t) = s (x,t)
def Good (f : X → Y) : Prop := Continuous f ∧
    ∀ {N : Type} [Finite N] (F : (N → I) → Y) (g : Bd N → X),
    Continuous F → Continuous g → (∀ x : Bd N, f (g x) = F x) →
      Filled f F g (fun p => F p.1)
variable {f : X → Y}
lemma Good.test (h : Good f) {B : Set T} (d : Disc B) (F : T → Y) (g : B → X)
    (cF : Continuous F) (cg : Continuous g) (e : ∀ x : B, f (g x) = F x) :
    Filled f F g (fun p => F p.1) := by
  obtain ⟨N,_,w,hw⟩ := d
  let j : Bd N → B := fun x => ⟨w.symm x,(hw _).mpr (by rw [w.apply_symm_apply];exact x.2)⟩
  have cj : Continuous j := (w.symm.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨G,eg,H,h0,h1,he⟩ := h.2 (F ∘ w.symm) (g ∘ j) (cF.comp w.symm.continuous)
    (cg.comp cj) (fun x => e (j x))
  refine ⟨⟨_,G.continuous.comp w.continuous⟩,fun x => ?_,
    ⟨_, H.continuous.comp ((w.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
    fun x => h0 _, fun x => ?_,fun x t => ?_⟩
  · exact (eg ⟨w x,(hw _).mp x.2⟩).trans (congrArg g (Subtype.ext (w.symm_apply_apply _)))
  · exact (h1 (w x)).trans (congrArg F (w.symm_apply_apply _))
  · exact (he ⟨w x,(hw _).mp x.2⟩ t).trans (congrArg F (w.symm_apply_apply _))

lemma Good.full (h : Good f) {B : Set T} (d : Disc B) (F : T → Y) (g : B → X) (s : B × I → Y)
    (cF : Continuous F) (cg : Continuous g) (cs : Continuous s)
    (e0 : ∀ x : B, s (x,0) = f (g x)) (e1 : ∀ x : B, s (x,1) = F x) :
    Filled f F g s := by
  obtain ⟨L,el,hl⟩ := d.hep F (fun p => s (p.1,unitInterval.symm p.2)) cF
    (by fun_prop) (by intro x; simp [e1])
  have gl (x : B) : f (g x) = L (x.val,1) := by rw [hl]; simp [e0]
  obtain ⟨G,eg,H,h0,h1,he⟩ := h.test d (fun x => L (x,1)) g (by fun_prop) cg gl
  obtain ⟨V,hv0,hv1,ev⟩ := d.square H (fun p => f (G p.1))
    (fun p => L (p.1,unitInterval.symm p.2)) (fun p => s (p.1.1,p.1.2*p.2))
    H.continuous (h.1.comp (G.continuous.comp continuous_fst)) (by fun_prop) (by fun_prop)
    (by intro x u; simp [eg,e0])
    (by intro x u; rw [hl];simp)
    h0 (by intro x;simp [h1]) (by intro x t; rw [he];simp [hl])
  exact ⟨G,eg,V,hv0,fun x => by rw [hv1];simp [el],fun x t => by rw [ev];simp⟩

def infl (f : X → Y) (F : Y) : Set (X × C(I,Y)) := {p | p.2 0 = f p.1 ∧ p.2 1 = F}
def onSet (f : X → Y) (U : Set Y) : ↥(f ⁻¹' U) → ↥U := fun x => ⟨f x,x.2⟩
lemma Good.control {U : Set Y} (h : Good (onSet f U))
    [Finite N] (F : (N → I) → Y) (cF : Continuous F) (fu : ∀ x, F x ∈ U) :
    CubeExt (fun x => infl f (F x) ∩ {w | ∀ t, w.2 t ∈ U}) := by
  intro g hg
  let g' : Bd N → ↥(f ⁻¹' U) := fun x => ⟨(g x).1,show f _ ∈ U from
    ((hg x).1.1 ▸ (hg x).2 0)⟩
  let s : Bd N × I → U := fun p => ⟨(g p.1).2 p.2,(hg _).2 _⟩
  obtain ⟨G,eg,H,h0,h1,he⟩ := h.full (unitDisc N) (fun x => ⟨F x,fu x⟩) g' s
    (cF.subtype_mk _) (g.continuous.fst.subtype_mk _)
    (((g.continuous.comp continuous_fst).snd.eval continuous_snd).subtype_mk _)
    (fun x => Subtype.ext (hg x).1.1) (fun x => Subtype.ext (hg x).1.2)
  let v : C(N → I,C(I,Y)) := (⟨_,continuous_subtype_val.comp H.continuous⟩ :
    C((N → I) × I,Y)).curry
  refine ⟨⟨_,(continuous_subtype_val.comp G.continuous).prodMk v.continuous⟩,fun x =>
    ⟨⟨congrArg Subtype.val (h0 x),congrArg Subtype.val (h1 x)⟩,fun t => (H (x,t)).2⟩,
    fun x => Prod.ext (congrArg Subtype.val (eg x)) (ContinuousMap.ext fun t =>
      congrArg Subtype.val (he x t))⟩

omit [TopologicalSpace Z] in
lemma good_cover (cf : Continuous f) (U : Z → Set Y) (ho : ∀ i, IsOpen (U i))
    (cov : ∀ y, ∃ i, y ∈ U i)
    (h : ∀ A : Set Z, A.Nonempty → A.Finite → Good (onSet f {y | ∀ i ∈ A, y ∈ U i})) :
    Good f := by
  refine ⟨cf,?_⟩
  intro N _ F g cF cg e
  let W (i : Z) := {p : X × C(I,Y) | ∀ t, p.2 t ∈ U i}
  let s : C(Bd N,X × C(I,Y)) := ⟨fun x => (g x,ContinuousMap.const _ (F x)),
    cg.prodMk (ContinuousMap.continuous_const'.comp (cF.comp continuous_subtype_val))⟩
  have hs (x : Bd N) : s x ∈ infl f (F x) := ⟨(e x).symm,rfl⟩
  have loc {K : Type} [Finite K] (φ : (K → I) → N → I) (c : Continuous φ)
      (A : Set Z) (ha : A.Nonempty) (hf : A.Finite) (he : ∀ i ∈ A, ∀ x, F (φ x) ∈ U i) :
      CubeExt (fun x => infl f (F (φ x)) ∩ {w | ∀ i ∈ A, w ∈ W i}) := by
    have eq (x : K → I) : infl f (F (φ x)) ∩ {w | ∀ i ∈ A, w ∈ W i} =
        infl f (F (φ x)) ∩ {w | ∀ t, ∀ i ∈ A, w.2 t ∈ U i} := by
      ext w
      exact and_congr_right fun _ => ⟨fun h t i hi => h i hi t,fun h i hi t => h t i hi⟩
    simp_rw [eq]
    exact (h A ha hf).control _ (cF.comp c) (fun x i hi => he i hi x)
  obtain ⟨w,hw,ew⟩ := localCube (fun x => infl f (F x)) (fun i => F ⁻¹' U i)
    (fun i => (ho i).preimage cF) (fun x => cov _) W s hs (fun x i h t => h) loc
  exact ⟨⟨_,w.continuous.fst⟩,fun x => congrArg Prod.fst (ew x),
    ⟨_,(w.continuous.comp continuous_fst).snd.eval continuous_snd⟩,fun x => (hw x).1,
    fun x => (hw x).2,fun x t => congrArg (fun p => p.2 t) (ew x)⟩

lemma Good.src {Z : Type} [TopologicalSpace Z] (cf : Continuous f)
    (i : Z → X) (r : X → Z) (cr : Continuous r) (ci : Continuous i)
    (s : I × X → X) (cs : Continuous s)
    (s0 : ∀ x, s (0,x) = i (r x)) (s1 : ∀ x, s (1,x) = x)
    (h : Good (f ∘ i)) : Good f := by
  refine ⟨cf,?_⟩
  intro N _ F g cF cg e
  let k : Bd N × I → X := fun p => s (p.2,g p.1)
  have ck : Continuous k := cs.comp (continuous_snd.prodMk (cg.comp continuous_fst))
  obtain ⟨G,eg,H,h0,h1,he⟩ := h.full (unitDisc N) F (r ∘ g) (f ∘ k) cF (cr.comp cg)
    (cf.comp ck) (by intro x; simp [k,s0]) (by intro x;simp [k,s1,e])
  obtain ⟨u,u0,eu⟩ := (unitDisc N).hep (i ∘ G) k (ci.comp G.continuous) ck
    (by intro x;simp [k,s0,eg])
  let m : (Bd N × I) × I → Y := fun p =>
    f (k (p.1.1,Icc.convexComb p.1.2 1 p.2))
  have cm : Continuous m := by
    apply cf.comp
    apply ck.comp
    exact continuous_fst.fst.prodMk (Icc.continuous_convexComb_prod.comp
      (continuous_fst.snd.prodMk (continuous_const.prodMk continuous_snd)))
  obtain ⟨V,v0,v1,ev⟩ := (unitDisc N).square H (f ∘ u) (fun p => F p.1) m
    H.continuous (cf.comp u.continuous) (cF.comp continuous_fst) cm
    (by intro x t;simp [m,eu]) (by intro x t;simp [m,k,s1,e])
    (by intro x;simp [h0,u0]) h1 (by intro x t;simp [he,m])
  exact ⟨⟨fun x => u (x,1),by fun_prop⟩,fun x => by simp [eu,k,s1],
    V,v0,v1,by intro x t; simp [ev,m,k,s1,e]⟩

lemma Good.tgt (cf : Continuous f) (r : Y → Z) (i : Z → Y) (cr : Continuous r)
    (ci : Continuous i) (s : I × Y → Y) (cs : Continuous s)
    (s0 : ∀ x, s (0,x) = i (r x)) (s1 : ∀ x, s (1,x) = x)
    (h : Good (r ∘ f)) : Good f := by
  refine ⟨cf,?_⟩
  intro N _ F g cF cg e
  obtain ⟨G,eg,H,h0,h1,he⟩ := h.2 (r ∘ F) g (cr.comp cF) cg (fun x => congrArg r (e x))
  obtain ⟨V,v0,v1,ev⟩ := (unitDisc N).square (i ∘ H)
    (fun p => s (p.2,f (G p.1))) (fun p => s (p.2,F p.1)) (fun p => s (p.2,F p.1.1))
    (ci.comp H.continuous) (by fun_prop) (by fun_prop) (by fun_prop)
    (by intro x t;simp [eg,e]) (fun _ _ => rfl)
    (by intro x;simp [h0,s0]) (by intro x;simp [h1,s0]) (by intro x t;simp [he,s0])
  exact ⟨G,eg,V,fun x => by rw [v0,s1],fun x => by rw [v1,s1],fun x t => by rw [ev,s1]⟩

lemma good_id (X : Type) [TopologicalSpace X] : Good (_root_.id : X → X) := by
  refine ⟨continuous_id,?_⟩
  intro N _ F g cF _ e
  exact ⟨⟨F,cF⟩,fun x => (e x).symm,⟨_,cF.comp continuous_fst⟩,fun _ => rfl,fun _ => rfl,
    fun _ _ => rfl⟩

lemma good_homeo (e : X ≃ₜ Y) : Good e := by
  refine ⟨e.continuous,?_⟩
  intro N _ F g cF _ h
  exact ⟨⟨_,e.symm.continuous.comp cF⟩,fun x => e.symm_apply_eq.mpr (h x).symm,
    ⟨_,cF.comp continuous_fst⟩,fun x => (e.apply_symm_apply _).symm,fun _ => rfl,fun _ _ => rfl⟩

lemma Good.weak (h : Good f) : IsWeakHomotopyEquivalence ⟨f,h.1⟩ := by
  refine ⟨?_,?_,fun n x => ⟨?_,?_⟩⟩
  · intro y
    have emp : IsEmpty (Bd Empty) :=
      ⟨fun z => by obtain ⟨i,_⟩ := z.2; exact i.elim⟩
    obtain ⟨G,_,H,e0,e1,_⟩ := h.2 (N := Empty) (fun _ => y) isEmptyElim
      continuous_const continuous_of_discreteTopology (fun z => isEmptyElim z)
    let x : Empty → I := isEmptyElim
    exact ⟨G x,⟨⟨⟨_,H.continuous.comp (continuous_const.prodMk continuous_id)⟩,e0 x,e1 x⟩⟩⟩
  · rintro x y ⟨p⟩
    have emp : IsEmpty (Bd Empty) :=
      ⟨fun z => by obtain ⟨i,_⟩ := z.2; exact i.elim⟩
    let u : Empty → I := isEmptyElim
    obtain ⟨g,g0,g1,_⟩ := (unitDisc Empty).ends (fun _ => x) (fun _ => y)
      (fun z => isEmptyElim z.1) continuous_const continuous_const
      (by fun_prop) (fun z => isEmptyElim z) (fun z => isEmptyElim z)
    have e (v : sides (Bd Empty)) : f (g v) = p v.val.2 := by
      rcases v with ⟨⟨a,t⟩,hv⟩
      change a ∈ Bd Empty ∨ t = 0 ∨ t = 1 at hv
      rcases hv with h'|rfl|rfl
      · exact isEmptyElim (⟨a,h'⟩ : Bd Empty)
      · rw [g0];exact p.source.symm
      · rw [g1];exact p.target.symm
    obtain ⟨G,eg,_⟩ := h.test (unitDisc Empty).cyl (fun v => p v.2) g
      (p.continuous.comp continuous_snd) g.continuous e
    exact ⟨⟨⟨_,G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (eg ⟨(u,0),.inr (.inl rfl)⟩).trans (g0 _),(eg ⟨(u,1),.inr (.inr rfl)⟩).trans (g1 _)⟩⟩
  · intro γ hc
    obtain ⟨G,eg,H,h0,h1,he⟩ := h.2 γ (fun _ => x) γ.continuous continuous_const
      (fun z => (hc _ z.2).symm)
    exact ⟨G,fun t ht => eg ⟨t,ht⟩,⟨⟨⟨⟨_,H.continuous.comp continuous_swap⟩,h0,h1⟩,
      fun t y hy => (he ⟨y,hy⟩ t).trans ((he ⟨y,hy⟩ 0).symm.trans (h0 y))⟩⟩⟩
  · rintro a b ha hb ⟨p⟩
    obtain ⟨g,g0,g1,gs⟩ := (unitDisc (Fin (n+1))).ends a b (fun _ => x)
      a.continuous b.continuous continuous_const (fun z => ha _ z.2) (fun z => hb _ z.2)
    have e (v : sides (Bd (Fin (n+1)))) : f (g v) = p (v.val.2,v.val.1) := by
      rcases v with ⟨⟨y,t⟩,hv⟩
      change y ∈ Bd _ ∨ t = 0 ∨ t = 1 at hv
      rcases hv with h'|rfl|rfl
      · rw [gs ⟨y,h'⟩ t,← ha y h'];exact (p.prop' t y h').symm
      · rw [g0]; exact (p.map_zero_left y).symm
      · rw [g1]; exact (p.map_one_left y).symm
    obtain ⟨G,eg,_⟩ := h.test (unitDisc _).cyl (fun v => p (v.2,v.1)) g
      (p.continuous.comp continuous_swap) g.continuous e
    exact ⟨⟨⟨⟨_,G.continuous.comp continuous_swap⟩,
      fun y => (eg ⟨(y,0),.inr (.inl rfl)⟩).trans (g0 _),
      fun y => (eg ⟨(y,1),.inr (.inr rfl)⟩).trans (g1 _)⟩,
      fun t y hy => (eg ⟨(y,t),.inl hy⟩).trans ((gs ⟨y,hy⟩ t).trans (ha y hy).symm)⟩⟩

-- Finite spaces, pointwise comparison and the factorization property.
structure Pos where
  carrier : Type
  [ord : PartialOrder carrier]
  [fin : Finite carrier]
local instance posOrd (P : Pos) : PartialOrder P.carrier := P.ord
local instance posFin (P : Pos) : Finite P.carrier := P.fin
instance : CoeSort Pos Type := ⟨Pos.carrier⟩
instance (P : Pos) : TopologicalSpace P := Topology.upperSet P
instance (P : Pos) : Topology.IsUpperSet P := ⟨rfl⟩
def pos (P : Type) [PartialOrder P] [Finite P] : Pos := ⟨P⟩

open Filter
section
variable {P Q : Type} [TopologicalSpace P] [Preorder P] [Topology.IsUpperSet P]
  [TopologicalSpace Q] [Preorder Q] [Topology.IsUpperSet Q]
lemma upOpen {U : Set P} : IsOpen U ↔ IsUpperSet U :=
  Topology.IsUpperSet.isOpen_iff_isUpperSet
lemma iciOpen (p : P) : IsOpen (Ici p) := upOpen.mpr (isUpperSet_Ici _)
lemma ctMono {u : P → Q} : Continuous u ↔ Monotone u :=
  Topology.IsUpperSet.monotone_iff_continuous.symm
lemma upCt {u : X → P} : Continuous u ↔ ∀ x, ∀ᶠ y in 𝓝 x, u x ≤ u y := by
  constructor
  · exact fun h x => h.continuousAt ((iciOpen (u x)).mem_nhds le_rfl)
  · intro h
    rw [continuous_def]
    intro U ho
    exact isOpen_iff_mem_nhds.mpr fun x hx => (h x).mono (fun y hy => upOpen.mp ho hy hx)
lemma continuous_le_homotopy (a b : C(X,P)) (h : ∀ x, a x ≤ b x) : a.Homotopic b := by
  classical
  let w : I × X → P := fun x => if x.1 = 0 then a x.2 else b x.2
  have cw : Continuous w := by
    apply upCt.mpr
    intro x
    by_cases e : x.1 = 0
    · filter_upwards [upCt.mp (a.continuous.comp (continuous_snd (X := I))) x] with y hy
      simp only [w,e,if_true]
      split
      · exact hy
      exact le_trans hy (h y.2)
    · filter_upwards [upCt.mp (b.continuous.comp continuous_snd) x,
        (continuous_fst.continuousAt.eventually (eventually_ne_nhds e))] with y hy ey
      simp only [w,if_neg e,if_neg ey]; exact hy
  exact ⟨⟨⟨w,cw⟩,by simp [w],by simp [w]⟩⟩
end

local instance upperSubtype (P : Type) [TopologicalSpace P] [Preorder P] [Topology.IsUpperSet P]
    (U : Set P) : Topology.IsUpperSet U := by
  constructor
  ext V
  change IsOpen V ↔ IsUpperSet V
  constructor
  · rintro ⟨W,ho,rfl⟩ a b hab ha
    exact upOpen.mp ho (show a.val ≤ b.val from hab) ha
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [upCt.mp (continuous_subtype_val (p := fun x => x ∈ U)) x] with y hy
    exact h (show x ≤ y from hy) hx

def Dominates (j : X → Y) : Prop :=
  ∃ (cj : Continuous j) (r : C(Y,X)),
    ((⟨j,cj⟩ : C(X,Y)).comp r).Homotopic (ContinuousMap.id Y)
def Retracts (r : Y → X) : Prop :=
  ∃ (cr : Continuous r) (j : C(X,Y)),
    (j.comp ⟨r,cr⟩).Homotopic (ContinuousMap.id Y)

lemma Good.source {i : Z → X} (cf : Continuous f) (e : Dominates i)
    (h : Good (f ∘ i)) : Good f := by
  obtain ⟨ci,r,⟨s⟩⟩ := e
  exact Good.src cf i r r.continuous ci s s.continuous s.map_zero_left s.map_one_left h

lemma Good.target {r : Y → Z} (cf : Continuous f) (e : Retracts r)
    (h : Good (r ∘ f)) : Good f := by
  obtain ⟨cr,i,⟨s⟩⟩ := e
  exact Good.tgt cf r i cr i.continuous s s.continuous s.map_zero_left s.map_one_left h

lemma good_core {U : Set Y} {i : Z → X} {r : U → T} (cf : Continuous f)
    (hi : ∀ z, f (i z) ∈ U)
    (di : Dominates (fun z => (⟨i z,hi z⟩ : ↥(f ⁻¹' U))))
    (dr : Retracts r) (h : Good (fun z => r ⟨f (i z),hi z⟩)) : Good (onSet f U) := by
  have c : Continuous (onSet f U) := (cf.comp continuous_subtype_val).subtype_mk _
  exact Good.source c di (Good.target (c.comp di.choose) dr h)

lemma good_contr (cf : Continuous f) [ContractibleSpace X] [ContractibleSpace Y] : Good f := by
  obtain ⟨x,hx⟩ := id_nullhomotopic X
  obtain ⟨y,hy⟩ := id_nullhomotopic Y
  exact Good.source (i := fun _ : Unit => x) cf
    ⟨continuous_const,ContinuousMap.const _ (),hx.symm⟩
    (Good.target (r := fun _ : Y => ()) continuous_const
      ⟨continuous_const,ContinuousMap.const _ y,hy.symm⟩ (good_id Unit))

def Fit (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (M : Pos) (t : X → M), Continuous t →
    ∃ (P : Pos) (v : X → P) (p : P → M), Good v ∧ Monotone p ∧ ∀ x, p (v x) = t x

lemma goodEmpty (f : X → Y) [IsEmpty X] [IsEmpty Y] : Good f :=
  ⟨continuous_of_discreteTopology,fun F _ _ _ _ => isEmptyElim (F (fun _ => 0))⟩
lemma fitEmpty [IsEmpty X] : Fit X := by
  intro M t _
  let P := pos (↥(∅ : Set M))
  have : IsEmpty P := by change IsEmpty (↥(∅ : Set M));infer_instance
  let v : X → P := isEmptyElim
  exact ⟨P,v,Subtype.val,goodEmpty v,fun _ _ h => h,fun x => isEmptyElim x⟩

-- Shrinking a poset labeling while retaining control of closures.
structure Tile (X : Type) (P : Pos) where
  label : P
  base : Set X
  lo : ℝ
  hi : ℝ

namespace Tile
variable {P : Pos} {s : X × I → P}
def region (a : Tile X P) := a.base ×ˢ {u : I | a.lo < (u:ℝ) ∧ (u:ℝ) < a.hi}
def Valid (s : X × I → P) (a : Tile X P) :=
    IsOpen a.region ∧ ∀ z ∈ closure a.region, a.label ≤ s z

lemma cover [CompactSpace X] [T2Space X] (cs : Continuous s) (K : Set (X × I)) (ck : IsCompact K)
    (W : P → Prop) (hw : ∀ x ∈ K, W (s x)) :
    ∃ S : Finset (Tile X P), (∀ a ∈ S, Valid s a ∧ W a.label) ∧
      ∀ x ∈ K, ∃ a ∈ S, x ∈ a.region := by
  classical
  have loc (x : K) : ∃ a : Tile X P, x.val ∈ a.region ∧ Valid s a ∧ W a.label := by
    obtain ⟨V,hV,cV,eV⟩ := exists_mem_nhds_isClosed_subset
      (upCt.mp cs x.val : {z | s x.val ≤ s z} ∈ 𝓝 x.val)
    obtain ⟨U,hU,H,hH,e⟩ := mem_nhds_prod_iff.mp hV
    obtain ⟨U',hU',oU,mU⟩ := mem_nhds_iff.mp hU
    obtain ⟨r,hr,er⟩ := Metric.mem_nhds_iff.mp hH
    let a : Tile X P := ⟨s x.val,U',(x.val.2:ℝ)-r,(x.val.2:ℝ)+r⟩
    have eq : a.region = U' ×ˢ Metric.ball x.val.2 r := by
      ext z
      simp only [region,a,mem_prod,mem_setOf_eq,Metric.mem_ball,Subtype.dist_eq,
        Real.dist_eq,abs_lt]
      exact and_congr_right (fun _ => by constructor <;> rintro ⟨p,q⟩ <;>
        constructor <;> linarith)
    refine ⟨a,eq.symm ▸ (show x.val ∈ U' ×ˢ Metric.ball x.val.2 r from
        ⟨mU,Metric.mem_ball_self hr⟩),⟨eq.symm ▸ oU.prod Metric.isOpen_ball,?_⟩,hw x x.2⟩
    have hv : a.region ⊆ V := by rw [eq]; exact (Set.prod_mono hU' er).trans e
    exact fun _ hy => eV (closure_minimal hv cV hy)
  choose u hu hv using loc
  obtain ⟨S,hS⟩ := ck.elim_finite_subcover (fun x : K => (u x).region)
    (fun x => (hv x).1.1) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  refine ⟨S.image u,fun a ha => ?_, fun x hx => ?_⟩
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    exact hv z
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨e,m⟩ := mem_iUnion.mp hz
  exact ⟨_,Finset.mem_image_of_mem u e,m⟩

def rank (a : Tile X P) := (Iic a.label).ncard
lemma rank_lt {a b : Tile X P} (h : a.label < b.label) : a.rank < b.rank :=
  ncard_lt_ncard (Iic_ssubset_Iic.mpr h)

def Repaired (n : ℕ) (S : Finset (Tile X P)) :=
  (∀ x, ∃ a ∈ S, x ∈ a.region) ∧ ∀ a ∈ S, ∀ b ∈ S, a.rank < n → b.rank < n →
    ∀ x ∈ a.region ∩ b.region, ∃ c ∈ S, x ∈ c.region ∧ a.label ≤ c.label ∧ b.label ≤ c.label

lemma repair [CompactSpace X] [T2Space X] (cs : Continuous s) (n : ℕ) :
    ∃ S : Finset (Tile X P), (∀ a ∈ S, Valid s a) ∧ Repaired n S := by
  classical
  induction n with
  | zero =>
    obtain ⟨S,h,e⟩ := cover cs univ isCompact_univ (fun _ => True) (fun _ _ => trivial)
    exact ⟨S,fun a ha => (h a ha).1,fun x => e x trivial,
      fun _ _ _ _ h0 => (Nat.not_lt_zero _ h0).elim⟩
  | succ n ih =>
    obtain ⟨S,hs,ec,rep⟩ := ih
    let Q := (S ×ˢ S).filter fun p => max p.1.rank p.2.rank = n ∧
      ¬p.1.label ≤ p.2.label ∧ ¬p.2.label ≤ p.1.label
    have add (p : Q) : ∃ R : Finset (Tile X P),
        (∀ a ∈ R, Valid s a ∧ n < a.rank) ∧
        ∀ x ∈ p.val.1.region ∩ p.val.2.region, ∃ c ∈ R, x ∈ c.region ∧
          p.val.1.label ≤ c.label ∧ p.val.2.label ≤ c.label := by
      rcases p with ⟨⟨a,b⟩,h⟩
      obtain ⟨h,he,ab,ba⟩ := Finset.mem_filter.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      let K := closure a.region ∩ closure b.region
      obtain ⟨R,hR,eR⟩ := cover cs K (isClosed_closure.inter isClosed_closure).isCompact
        (fun z => a.label < z ∧ b.label < z) (by
          intro x hx
          have h₁ := (hs a ha).2 x hx.1
          have h₂ := (hs b hb).2 x hx.2
          exact ⟨lt_of_le_not_ge h₁ (fun t => ba (h₂.trans t)),
            lt_of_le_not_ge h₂ (fun t => ab (h₁.trans t))⟩)
      refine ⟨R,fun c hc => ⟨(hR c hc).1,?_⟩,fun x hx => ?_⟩
      · exact he ▸ (max_lt (rank_lt (hR c hc).2.1) (rank_lt (hR c hc).2.2))
      obtain ⟨c,hc,e⟩ := eR x ⟨subset_closure hx.1,subset_closure hx.2⟩
      exact ⟨c,hc,e,(hR c hc).2.1.le,(hR c hc).2.2.le⟩
    choose R hR eR using add
    let V := S ∪ Finset.univ.biUnion R
    have old : S ⊆ V := Finset.subset_union_left
    have ev (a) (ha : a ∈ V) : Valid s a ∧ (a.rank ≤ n → a ∈ S) := by
      rcases Finset.mem_union.mp ha with h|h
      · exact ⟨hs a h,fun _ => h⟩
      obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp h
      exact ⟨(hR p a h).1,fun l => ((hR p a h).2.not_ge l).elim⟩
    refine ⟨V,fun a ha => (ev _ ha).1,fun x => ?_,?_⟩
    · obtain ⟨a,ha,e⟩ := ec x
      exact ⟨a,old ha,e⟩
    intro a ha b hb la lb x hx
    have sa := (ev _ ha).2 (by omega)
    have sb := (ev _ hb).2 (by omega)
    by_cases ab : a.label ≤ b.label
    · exact ⟨b,hb,hx.2,ab,le_rfl⟩
    by_cases ba : b.label ≤ a.label
    · exact ⟨a,ha,hx.1,le_rfl,ba⟩
    by_cases me : max a.rank b.rank = n
    · let p : Q := ⟨(a,b),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨sa,sb⟩,me,ab,ba⟩⟩
      obtain ⟨c,hc,e⟩ := eR p _ hx
      exact ⟨c,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hc⟩),e⟩
    obtain ⟨c,hc,e⟩ := rep a sa b sb (by omega) (by omega) _ hx
    exact ⟨c,old hc,e⟩
end Tile

def Refines (S : Finset ℝ) (t u : I) := ∀ a ∈ S,
  ((t:ℝ) < a → (u:ℝ) < a) ∧ (a < (t:ℝ) → a < (u:ℝ))
lemma refine_plot {S : Finset ℝ} (t : I) : ∀ᶠ u in 𝓝 t, Refines S t u := by
  classical
  change ∀ᶠ u in 𝓝 t, ∀ a ∈ (S : Set ℝ), _
  rw [Filter.eventually_all_finite S.finite_toSet]
  intro a ha
  have l : ∀ᶠ u : I in 𝓝 t, (t:ℝ) < a → (u:ℝ) < a := by
    by_cases h : (t:ℝ) < a
    · exact Eventually.mono ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds h :
        {u : I | (u:ℝ) < a} ∈ 𝓝 t) (fun _ hu _ => hu)
    exact Eventually.of_forall fun _ e => (h e).elim
  have r : ∀ᶠ u : I in 𝓝 t, a < (t:ℝ) → a < (u:ℝ) := by
    by_cases h : a < (t:ℝ)
    · exact Eventually.mono ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds h :
        {u : I | a < (u:ℝ)} ∈ 𝓝 t) (fun _ hu _ => hu)
    exact Eventually.of_forall fun _ e => (h e).elim
  exact l.and r

lemma shrink [T2Space X] [CompactSpace X] {P : Pos} {s : X × I → P}
    (cs : Continuous s) :
    ∃ (S : Finset ℝ) (q : X × I → P), Continuous q ∧
      (∀ z, q z ≤ s z) ∧
      (∀ x t u, Refines S t u → q (x,t) ≤ q (x,u)) ∧
      ∀ p, closure {z | p ≤ q z} ⊆ {z | p ≤ s z} := by
  classical
  obtain ⟨V,hv,cov,rep⟩ := Tile.repair cs (Nat.card P + 1)
  let W (x : X × I) := {a : ↥V | x ∈ a.val.region}
  have ex (x : X × I) : ∃ a : V, a ∈ W x ∧ ∀ b ∈ W x, b.val.label ≤ a.val.label := by
    obtain ⟨a,ha,e⟩ := cov x
    obtain ⟨p,hp,mp⟩ := Set.Finite.exists_maximalFor (fun a : V => a.val.label) (W x)
      (Set.toFinite _) ⟨⟨a,ha⟩,e⟩
    refine ⟨p,hp,fun b hb => ?_⟩
    obtain ⟨c,hc,m,pc,bc⟩ := rep _ p.2 _ b.2
      (Nat.lt_succ_of_le (ncard_le_card _)) (Nat.lt_succ_of_le (ncard_le_card _)) _ ⟨hp,hb⟩
    exact bc.trans (mp (j := ⟨c,hc⟩) m pc)
  choose w hw mw using ex
  let q (x : X × I) := (w x).val.label
  let S := V.image Tile.lo ∪ V.image Tile.hi
  refine ⟨S,q,upCt.mpr ?_,fun z => (hv _ (w z).2).2 z (subset_closure (hw z)),?_,?_⟩
  · intro x
    filter_upwards [(hv _ (w x).2).1.mem_nhds (show x ∈ (w x).val.region from hw x)]
      with y hy
    exact mw y _ hy
  · intro x t u hr
    have m := hw (x,t)
    let a := w (x,t)
    exact mw (x,u) a ⟨m.1,
      (hr a.val.lo (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a.2))).2 m.2.1,
      (hr a.val.hi (Finset.mem_union_right _ (Finset.mem_image_of_mem _ a.2))).1 m.2.2⟩
  · intro p
    let A := {a : ↥V // p ≤ a.val.label}
    have sub : {z | p ≤ q z} ⊆ ⋃ a : A, a.val.val.region :=
      fun z hz => mem_iUnion.mpr ⟨⟨w z,hz⟩,hw z⟩
    apply (closure_mono sub).trans
    rw [closure_iUnion_of_finite]
    intro z hz
    obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    exact a.2.trans ((hv _ a.val.2).2 _ ha)

lemma lowerMap [T2Space X] [CompactSpace X] {P : Pos} {f : X → P} (cf : Continuous f) :
    ∃ q : X → P, Continuous q ∧ ∀ p, closure {x | p ≤ q x} ⊆ {x | p ≤ f x} := by
  obtain ⟨_,q,cq,_,_,e⟩ := shrink (cf.comp (continuous_fst (Y := I)))
  let j : X → X × I := fun x => (x,0)
  have cj : Continuous j := continuous_id.prodMk continuous_const
  exact ⟨q ∘ j,cq.comp cj,fun p x hx => e p (cj.closure_preimage_subset
    {z | p ≤ q z} hx)⟩

lemma uniform_bound [CompactSpace X] {P : Pos} (q : X → P) (s : X × I → P)
    (t : I) (cs : Continuous s)
    (e : ∀ p, closure {x | p ≤ q x} ⊆ {x | p ≤ s (x,t)}) :
    ∀ᶠ u in 𝓝 t, ∀ x, q x ≤ s (x,u) := by
  have aux (p : P) : ∀ᶠ u in 𝓝 t, ∀ x, p ≤ q x → p ≤ s (x,u) := by
    obtain ⟨V,W,_,oW,hV,hW,sub⟩ := generalized_tube_lemma
      ((isClosed_closure (s := {x | p ≤ q x})).isCompact) (isCompact_singleton (x := t))
      ((iciOpen p).preimage cs) (by
        rintro ⟨x,u⟩ ⟨hx,hu⟩
        change u = t at hu
        subst u
        exact e _ hx)
    filter_upwards [oW.mem_nhds (hW rfl)] with u hu x h
    exact sub (show (x,u) ∈ V ×ˢ W from ⟨hV (subset_closure (s := {x | p ≤ q x}) h),hu⟩)
  exact (eventually_all.mpr aux).mono (fun u h x => h _ x le_rfl)

-- The two ends, open strips and cuts of a subdivided interval.
def tip (b : Bool) : I := cond b 1 0
def rev (b : Bool) (t : I) : I := cond b (unitInterval.symm t) t
lemma rev_ct (b : Bool) : Continuous (rev b) := by cases b <;> unfold rev <;> simp only [cond_false,cond_true] <;> fun_prop
@[simp] lemma rev_tip (b : Bool) : rev b (tip b) = 0 := by cases b <;> simp [rev,tip]
@[simp] lemma rev_not (b : Bool) : rev b (tip (!b)) = 1 := by cases b <;> simp [rev,tip]
@[simp] lemma rev_rev (b : Bool) (t : I) : rev b (rev b t) = t := by
  cases b <;> simp [rev]
@[simp] lemma rev_zero (b : Bool) : rev b 0 = tip b := by cases b <;> simp [rev,tip]
@[simp] lemma rev_one (b : Bool) : rev b 1 = tip (!b) := by cases b <;> simp [rev,tip]
lemma tip_inj : Function.Injective tip := by rintro (_|_) (_|_) <;> simp [tip]

def Shape (S : Finset ℝ) (t : I) : Set (S × Bool) :=
  {p | cond p.2 (p.1.val < (t:ℝ)) ((t:ℝ) < p.1.val)}
def Track (S : Finset ℝ) := pos (↥(Set.range (Shape S)))
def mark (S : Finset ℝ) (t : I) : Track S := ⟨_,⟨t,rfl⟩⟩
lemma mark_onto (S : Finset ℝ) : Surjective (mark S) := by
  rintro ⟨_,t,rfl⟩;exact ⟨t,rfl⟩

variable {S : Finset ℝ}
lemma mark_le {s t : I} : mark S s ≤ mark S t ↔ Refines S s t := by
  change Shape S s ⊆ Shape S t ↔ _
  constructor
  · exact fun h z hz => ⟨fun e => @h (⟨z,hz⟩,false) e,fun e => @h (⟨z,hz⟩,true) e⟩
  · rintro h ⟨z,_|_⟩
    · exact (h _ z.2).1
    · exact (h _ z.2).2
lemma mark_ct (S : Finset ℝ) : Continuous (mark S) :=
  upCt.mpr fun x => (refine_plot x).mono (fun _ e => mark_le.mpr e)
lemma mark_min {s t u v : I} (h : mark S s ≤ mark S t) (k : mark S u ≤ mark S v) :
    mark S (min s u) ≤ mark S (min t v) := by
  rw [mark_le] at h k ⊢
  intro a ha
  have e (a b : I) : (↑(min a b) : ℝ) = min (a:ℝ) b := rfl
  simp only [e,min_lt_iff,lt_min_iff]
  exact ⟨Or.imp (h a ha).1 (k a ha).1,And.imp (h a ha).2 (k a ha).2⟩
lemma mark_max {s t u v : I} (h : mark S s ≤ mark S t) (k : mark S u ≤ mark S v) :
    mark S (max s u) ≤ mark S (max t v) := by
  rw [mark_le] at h k ⊢
  intro a ha
  have e (a b : I) : (↑(max a b) : ℝ) = max (a:ℝ) b := rfl
  simp only [e,max_lt_iff,lt_max_iff]
  exact ⟨And.imp (h a ha).1 (k a ha).1,Or.imp (h a ha).2 (k a ha).2⟩

def inner (t : I) := ∀ b, t ≠ tip b
lemma inner_iff (t : I) : inner t ↔ 0 < t ∧ t < 1 := by
  exact ⟨fun h => ⟨lt_of_le_of_ne unitInterval.nonneg' (h false).symm,
    lt_of_le_of_ne unitInterval.le_one' (h true)⟩, by
    rintro ⟨a,b⟩ (_|_)
    · exact a.ne'
    · exact b.ne⟩
def mid : I := ⟨1/2,by norm_num⟩
lemma mid_inner : inner mid := by rw [inner_iff];constructor <;> norm_num [mid,← Subtype.coe_lt_coe]
structure Grid (S : Finset ℝ) : Prop where
  zero : 0 ∈ S
  one : 1 ∈ S
  half : 1/2 ∈ S

variable (d : Grid S)
include d in
lemma Grid.tipEq {t : I} (b : Bool) (h : mark S t ≤ mark S (Arone.tip b)) : t = Arone.tip b := by
  rw [mark_le] at h
  cases b
  · apply le_antisymm _ unitInterval.nonneg'
    exact le_of_not_gt fun k => (lt_irrefl (0:ℝ)) ((h _ d.zero).2 k)
  · apply le_antisymm unitInterval.le_one'
    exact le_of_not_gt fun k => (lt_irrefl (1:ℝ)) ((h _ d.one).1 k)
include d in
lemma Grid.disjoint {j : Track S} {b c : Bool} (h : mark S (tip b) ≤ j)
    (k : mark S (tip c) ≤ j) : b = c := by
  obtain ⟨t,rfl⟩ := mark_onto S j
  have a := mark_le.mp h _ d.half
  have z := mark_le.mp k _ d.half
  cases b <;> cases c <;> norm_num [tip] at a z ⊢ <;> linarith

def Straight (U : Set I) := ∀ t ∈ U, ∀ u ∈ U, ∀ v, (t ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ t) → v ∈ U
lemma straightStar (S : Finset ℝ) (b : Bool) :
    Straight {t | mark S (tip b) ≤ mark S t} := by
  intro t ht u hu v e
  have l := mark_le.mp ht
  have r := mark_le.mp hu
  apply mark_le.mpr
  intro a ha
  constructor
  · intro h
    exact e.elim (fun e => lt_of_le_of_lt e.2 ((r _ ha).1 h))
      (fun e => lt_of_le_of_lt e.2 ((l _ ha).1 h))
  · intro h
    exact e.elim (fun e => lt_of_lt_of_le ((l _ ha).2 h) e.1)
      (fun e => lt_of_lt_of_le ((r _ ha).2 h) e.1)

lemma straightInner : Straight {t | inner t} := by
  intro t ht u hu v hv
  have a := (inner_iff t).mp ht
  have b := (inner_iff u).mp hu
  apply (inner_iff v).mpr
  rcases hv with h|h
  · exact ⟨a.1.trans_le h.1,h.2.trans_lt b.2⟩
  exact ⟨b.1.trans_le h.1,h.2.trans_lt a.2⟩
lemma Straight.inter {U V : Set I} (a : Straight U) (b : Straight V) : Straight (U ∩ V) :=
  fun x hx y hy z e => ⟨a x hx.1 y hy.1 z e,b x hx.2 y hy.2 z e⟩

lemma mark_hom {P : Type} [TopologicalSpace P] (u : P → I)
    (cu : Continuous fun x => mark S (u x)) {V : Set I} (hv : Straight V)
    (hu : ∀ x, u x ∈ V) {t : I} (ht : t ∈ V) :
    ∃ H : C(I × P,Track S), (∀ x, H (0,x) = mark S t) ∧
      (∀ x, H (1,x) = mark S (u x)) ∧ ∀ p, ∃ r ∈ V, H p = mark S r := by
  let m (a x : I) := max (min a x) (min t (max (unitInterval.symm a) x))
  refine ⟨⟨fun p => mark S (m p.1 (u p.2)),?_⟩,?_,?_,?_⟩
  · apply upCt.mpr
    intro p
    filter_upwards [upCt.mp ((mark_ct S).comp continuous_fst) p,
      upCt.mp (cu.comp continuous_snd) p, upCt.mp ((mark_ct S).comp ((rev_ct true).comp continuous_fst)) p] with q h k l
    exact mark_max (mark_min h k) (mark_min le_rfl (mark_max l k))
  · intro x
    change mark S (m 0 (u x)) = _
    congr 1; simp only [m,unitInterval.symm_zero]; have h : (0:I) ≤ t := unitInterval.nonneg'; have k : t ≤ 1 := unitInterval.le_one'; grind
  · intro x
    change mark S (m 1 (u x)) = _
    congr 1; simp only [m,unitInterval.symm_one]; have h : (0:I) ≤ u x := unitInterval.nonneg'; have k : u x ≤ 1 := unitInterval.le_one'; grind
  · intro p
    exact ⟨_,hv t ht (u p.2) (hu _) (m p.1 (u p.2)) (by unfold m; grind),rfl⟩

-- The finite poset obtained by gluing labeled layers.
variable {R M : Pos} {P : Bool → Pos}
structure Labels (S : Finset ℝ) (R : Pos) (P : Bool → Pos) (M : Pos) where
  e : ∀ b, P b → M
  em : ∀ b, Monotone (e b)
  r : ∀ b, R → P b
  rm : ∀ b, Monotone (r b)
  l : R → Track S → M
  lm : Monotone l
  ln : ∀ x, Monotone (l x)
  le : ∀ b x, l x (mark S (tip b)) ≤ e b (r b x)

abbrev Ribbon (S : Finset ℝ) (R : Pos) (P : Bool → Pos) :=
  (R × Track S) ⊕ (Σ b, (P b).carrier)

namespace Labels
variable (L : Labels S R P M) (d : Grid S)
def rel : Ribbon S R P → Ribbon S R P → Prop
  | .inl x,.inl y => x ≤ y
  | .inr ⟨b,x⟩,.inr ⟨c,y⟩ => ∃ h : b = c, h ▸ x ≤ y
  | .inl x,.inr ⟨b,y⟩ => x.2 = mark S (tip b) ∧ L.r b x.1 ≤ y
  | .inr _,.inl _ => False

def board (L : Labels S R P M) (d : Grid S) : Pos where
  carrier := Ribbon S R P
  ord := {
    le := L.rel
    lt := fun a b => L.rel a b ∧ ¬ L.rel b a
    le_refl := by
      rintro (x|⟨b,y⟩)
      · exact le_rfl
      exact ⟨rfl,le_rfl⟩
    le_trans := by
      rintro (x|⟨a,x⟩) (y|⟨b,y⟩) (z|⟨c,z⟩) h k <;> simp only [rel] at *
      · exact h.trans k
      · have e := h.2.trans k.1.le
        obtain ⟨t,ht⟩ := mark_onto S x.2
        rw [← ht] at e
        exact ⟨ht.symm.trans (congrArg _ (d.tipEq _ e)),(L.rm _ h.1).trans k.2⟩
      · rcases k with ⟨rfl,k⟩
        exact ⟨h.1,h.2.trans k⟩
      · rcases h with ⟨rfl,h⟩
        rcases k with ⟨rfl,k⟩
        exact ⟨rfl,h.trans k⟩
    le_antisymm := by
      rintro (x|⟨a,x⟩) (y|⟨b,y⟩) h k <;> simp only [rel] at *
      · exact congrArg _ (le_antisymm h k)
      rcases h with ⟨rfl,h⟩
      rcases k with ⟨e,k⟩
      rw [show x = y from le_antisymm h k]
  }

def cell (d : Grid S) (x : R) (t : I) : L.board d := Sum.inl (x,mark S t)
def edge (d : Grid S) (b : Bool) (y : P b) : L.board d := Sum.inr ⟨b,y⟩
lemma edge_le {b c : Bool} {x : P b} {y : P c} :
    L.edge d b x ≤ L.edge d c y ↔ ∃ h : b = c, h ▸ x ≤ y := Iff.rfl
lemma cell_le {x y : R} {t u : I} :
    L.cell d x t ≤ L.cell d y u ↔ x ≤ y ∧ mark S t ≤ mark S u := Iff.rfl
lemma cross {x : R} {t : I} {b : Bool} {y : P b} :
    L.cell d x t ≤ L.edge d b y ↔ t = tip b ∧ L.r b x ≤ y :=
  and_congr_left fun _ => ⟨fun e => d.tipEq _ e.le,fun e => congrArg (mark S) e⟩
lemma casesBoard (u : L.board d) :
    (∃ x t, u = L.cell d x t) ∨ (∃ b y, u = L.edge d b y) := by
  rcases u with ⟨x,j⟩|⟨b,y⟩
  · obtain ⟨t,rfl⟩ := mark_onto _ j
    exact Or.inl ⟨x,t,rfl⟩
  exact Or.inr ⟨b,y,rfl⟩

def lab (L : Labels S R P M) (d : Grid S) : L.board d → M :=
  Sum.elim (fun x => L.l x.1 x.2) (fun y => L.e y.1 y.2)
lemma lab_mono : Monotone (L.lab d) := by
  intro x y h
  rcases L.casesBoard d x with ⟨x,t,rfl⟩|⟨a,x,rfl⟩ <;>
    rcases L.casesBoard d y with ⟨y,u,rfl⟩|⟨b,y,rfl⟩
  · obtain ⟨e,k⟩ := (L.cell_le d).mp h
    exact (L.lm e _).trans (L.ln _ k)
  · obtain ⟨rfl,k⟩ := (L.cross d).mp h
    exact (L.le _ _).trans (L.em b k)
  · exact False.elim h
  obtain ⟨rfl,k⟩ := (L.edge_le d).mp h
  exact L.em a k

def area (L : Labels S R P M) (d : Grid S) (i : Option Bool) : Set (L.board d) :=
  {x | match i with
    | none => Sum.elim (fun z => ∀ b, z.2 ≠ mark S (tip b)) (fun _ => False) x
    | some b => Sum.elim (fun z => mark S (tip b) ≤ z.2) (fun y => y.1 = b) x}

lemma area_cell (i : Option Bool) (x : R) (t : I) :
    L.cell d x t ∈ L.area d i ↔ i.elim (inner t) (fun b => mark S (tip b) ≤ mark S t) := by
  cases i
  · exact ⟨fun h b e => h b (congrArg (mark S) e),fun h b e => h b (d.tipEq b e.le)⟩
  exact Iff.rfl
lemma area_edge (i : Option Bool) (b : Bool) (x : P b) :
    L.edge d b x ∈ L.area d i ↔ i = some b := by
  cases i
  · exact ⟨False.elim,by simp⟩
  exact ⟨fun e => congrArg some (Eq.symm e),fun e => (Option.some.inj e).symm⟩
lemma area_open (i) : IsOpen (L.area d i) := by
  apply upOpen.mpr
  intro x y h hx
  rcases L.casesBoard d x with ⟨x,t,rfl⟩|⟨a,x,rfl⟩ <;>
    rcases L.casesBoard d y with ⟨y,u,rfl⟩|⟨b,y,rfl⟩
  · rw [area_cell] at hx ⊢
    have e := ((L.cell_le d).mp h).2
    cases i
    · exact fun b eb => hx b (d.tipEq b (eb ▸ e))
    exact le_trans hx e
  · rw [area_cell] at hx
    rw [area_edge]
    obtain ⟨rfl,_⟩ := (L.cross d).mp h
    cases i with
    | none => exact (hx b rfl).elim
    | some a => exact congrArg some (d.disjoint hx le_rfl)
  · exact False.elim h
  rw [area_edge] at hx ⊢
  obtain ⟨rfl,_⟩ := (L.edge_le d).mp h
  exact hx
lemma area_cov (x : L.board d) : ∃ i, x ∈ L.area d i := by
  rcases L.casesBoard d x with ⟨x,t,rfl⟩|⟨b,x,rfl⟩
  · by_cases e : inner t
    · exact ⟨none,(L.area_cell d _ _ _).mpr e⟩
    unfold inner at e
    push Not at e
    obtain ⟨b,rfl⟩ := e
    exact ⟨some b,(L.area_cell d _ _ _).mpr le_rfl⟩
  exact ⟨some b,(L.area_edge d _ _ _).mpr rfl⟩

-- Retractions on the open stars of the cuts and on the strips.
lemma edge_retract (b : Bool) :
    ∃ r : ↥(L.area d (some b)) → P b, Retracts r ∧
      (∀ x : P b, r ⟨L.edge d b x,(L.area_edge d _ _ _).mpr rfl⟩ = x) ∧
      ∀ x : R, r ⟨L.cell d x (tip b),(L.area_cell d (some b) _ _).mpr le_rfl⟩ = L.r b x := by
  classical
  let U := L.area d (some b)
  let j : P b → U := fun y => ⟨L.edge d b y,(L.area_edge d _ _ _).mpr rfl⟩
  have cj : Continuous j := ctMono.mpr fun a y h => (L.edge_le d).mpr ⟨rfl,h⟩
  have ex (x : U) : ∃ (v : U) (p : P b),
      (v = x ∧ x = j p) ∨
      (∃ a t, x.val = L.cell d a t ∧ v.val = L.cell d a (tip b) ∧ p = L.r b a) := by
    rcases L.casesBoard d x.val with ⟨a,t,e⟩|⟨c,p,e⟩
    · exact ⟨⟨_,(L.area_cell d (some b) a (tip b)).mpr le_rfl⟩,_,Or.inr ⟨a,t,e,rfl,rfl⟩⟩
    · have h := x.2
      rw [e] at h
      have eq := Option.some.inj ((L.area_edge d _ _ _).mp h)
      subst c
      exact ⟨x,p,Or.inl ⟨rfl,Subtype.ext e⟩⟩
  choose v r hr using ex
  have m (x y : U) (h : x ≤ y) : v x ≤ v y ∧ r x ≤ r y := by
    change x.val ≤ y.val at h
    change (v x).val ≤ (v y).val ∧ _
    rcases hr x with ⟨xv,xr⟩|⟨a,t,xe,xv,xr⟩ <;>
      rcases hr y with ⟨yv,yr⟩|⟨c,u,ye,yv,yr⟩
    · rw [xv,yv]
      refine ⟨h,?_⟩
      have ex : x.val = L.edge d b (r x) := congrArg Subtype.val xr
      have ey : y.val = L.edge d b (r y) := congrArg Subtype.val yr
      rw [ex,ey] at h
      obtain ⟨e,h⟩ := (L.edge_le d).mp h
      exact h
    · have ex : x.val = L.edge d b (r x) := congrArg Subtype.val xr
      rw [ex,ye] at h
      exact False.elim h
    · have ey : y.val = L.edge d b (r y) := congrArg Subtype.val yr
      rw [xe,ey] at h
      rw [xv,yv,ey,xr]
      exact ⟨(L.cross d).mpr ⟨rfl,((L.cross d).mp h).2⟩,((L.cross d).mp h).2⟩
    · rw [xe,ye] at h
      rw [xv,yv,xr,yr]
      have hh := ((L.cell_le d).mp h).1
      exact ⟨(L.cell_le d).mpr ⟨hh,le_rfl⟩,L.rm b hh⟩
  have cr := ctMono.mpr (show Monotone r from fun _ _ h => (m _ _ h).2)
  have cv := ctMono.mpr (show Monotone v from fun _ _ h => (m _ _ h).1)
  have cmp (x : U) : v x ≤ x ∧ v x ≤ j (r x) := by
    rcases hr x with ⟨xv,xr⟩|⟨a,t,xe,xv,xr⟩
    · exact ⟨xv.le,(xv.trans xr).le⟩
    have h := x.2
    rw [xe] at h
    change (v x).val ≤ x.val ∧ (v x).val ≤ L.edge d b (r x)
    rw [xe,xv,xr]
    exact ⟨(L.cell_le d).mpr ⟨le_rfl,(L.area_cell d _ _ _).mp h⟩,
      (L.cross d).mpr ⟨rfl,le_rfl⟩⟩
  let V : C(U,U) := ⟨v,cv⟩
  refine ⟨r,⟨cr,⟨j,cj⟩,(continuous_le_homotopy V _ (fun x =>
    (cmp x).2)).symm.trans (continuous_le_homotopy _ _ (fun x => (cmp x).1))⟩,?_,?_⟩
  case refine_2 =>
    intro x
    let z : U := ⟨L.cell d x (tip b),(L.area_cell d (some b) _ _).mpr le_rfl⟩
    rcases hr z with ⟨_,e⟩|⟨a,t,e,_,h⟩
    · have ee : L.edge d b (r z) = L.cell d x (tip b) := congrArg Subtype.val e.symm
      exact False.elim (show False from ee.le)
    have ee : x = a := (Prod.mk.inj (Sum.inl.inj e)).1
    exact h.trans (congrArg _ ee.symm)
  intro x
  change r (j x) = x
  rcases hr (j x) with ⟨_,e⟩|⟨a,t,e,_⟩
  · have e' : L.edge d b x = L.edge d b (r (j x)) := congrArg Subtype.val e
    exact (Sigma.mk.inj (Sum.inr.inj e')).2.symm.eq
  have ee : L.edge d b x = L.cell d a t := e
  exact False.elim (show False from ee.le)

lemma cell_retract (U : Set (L.board d)) (V : Set I) (hv : Straight V)
    (ha : ∀ x t, L.cell d x t ∈ U ↔ t ∈ V)
    (hb : ∀ b y, L.edge d b y ∉ U) (t : I) (ht : t ∈ V) :
    ∃ r : U → R, Retracts r ∧
      ∀ x, r ⟨L.cell d x t,(ha x t).mpr ht⟩ = x := by
  classical
  have ex (x : U) : ∃ a u, x.val = L.cell d a u := by
    rcases L.casesBoard d x.val with h|⟨b,y,e⟩
    · exact h
    exact (hb _ _ (e ▸ x.2)).elim
  choose r u he using ex
  have m {x y : U} (h : x ≤ y) : r x ≤ r y ∧ mark S (u x) ≤ mark S (u y) := by
    change x.val ≤ y.val at h
    rw [he x,he y] at h
    exact (L.cell_le d).mp h
  have cr : Continuous r := ctMono.mpr fun _ _ h => (m h).1
  have cu : Continuous (fun x => mark S (u x)) := ctMono.mpr fun _ _ h => (m h).2
  obtain ⟨H,h0,h1,e⟩ := mark_hom u cu hv (fun x => (ha _ _).mp ((he x) ▸ x.2)) ht
  let j : R → U := fun x => ⟨_,(ha x t).mpr ht⟩
  have cj : Continuous j := ctMono.mpr fun _ _ h => (L.cell_le d).mpr ⟨h,le_rfl⟩
  let w : I × U → L.board d := fun z => Sum.inl (r z.2,H z)
  have cw : Continuous w := upCt.mpr fun z => by
    filter_upwards [upCt.mp (cr.comp continuous_snd) z, upCt.mp H.continuous z] with y a b
    exact (show (r z.2,H z) ≤ (r y.2,H y) from ⟨a,b⟩)
  have ww (z) : w z ∈ U := by
    obtain ⟨s,hs,es⟩ := e z
    unfold w
    rw [es]
    exact (ha _ _).mpr hs
  refine ⟨r,⟨cr,⟨j,cj⟩,⟨⟨⟨_,cw.subtype_mk ww⟩,fun x => Subtype.ext ?_,
    fun x => Subtype.ext ?_⟩⟩⟩,fun x => ?_⟩
  · change w (0,x) = _
    unfold w
    rw [h0]
    rfl
  · change w (1,x) = x.val
    unfold w
    rw [h1]
    exact (he x).symm
  · exact (Prod.mk.inj (Sum.inl.inj (he (j x)))).1.symm
end Labels

-- The weak equivalence on a labeled cylinder.
lemma combineClosed {U V : Set X} (cu : IsClosed U) (cv : IsClosed V)
    (h : ∀ x, x ∈ U ∨ x ∈ V) (a : U → Y) (b : V → Y)
    (ca : Continuous a) (cb : Continuous b) (e : ∀ x p q, a ⟨x,p⟩ = b ⟨x,q⟩) :
    ∃ w : C(X,Y), (∀ x : U, w x.val = a x) ∧ ∀ x : V, w x.val = b x := by
  classical
  let w (x : X) := if p : x ∈ U then a ⟨x,p⟩ else b ⟨x,(h x).resolve_left p⟩
  have ea (x : U) : w x.val = a x := dif_pos x.2
  have eb (x : V) : w x.val = b x := by
    unfold w
    split
    · exact e _ _ _
    rfl
  have c : Continuous w := by
    rw [← continuousOn_univ,← (show U ∪ V = univ from eq_univ_of_forall h),continuousOn_union_iff_of_isClosed cu cv,
      continuousOn_iff_continuous_restrict,continuousOn_iff_continuous_restrict]
    rw [show U.domRestrict w = a from funext ea,show V.domRestrict w = b from funext eb]; exact ⟨ca,cb⟩
  exact ⟨⟨w,c⟩,ea,eb⟩

lemma comb_ct : Continuous fun p : I × I × I => Icc.convexComb p.1 p.2.1 p.2.2 :=
  Icc.continuous_convexComb_prod
lemma Straight.comb {V : Set I} (h : Straight V) {a b : I} (ha : a ∈ V) (hb : b ∈ V)
    (t : I) : Icc.convexComb a b t ∈ V := by
  apply h a ha b hb
  rcases le_total a b with e|e
  · exact Or.inl ⟨Icc.le_convexComb e _, Icc.convexComb_le e _⟩
  rw [← Icc.convexComb_symm]
  exact Or.inr ⟨Icc.le_convexComb e _,Icc.convexComb_le e _⟩

structure Band (X T : Type) [TopologicalSpace X] [TopologicalSpace T] where
  u : X × I → T
  cu : Continuous u
  inj : Function.Injective u
  t : T → I
  ct : Continuous t
  time : ∀ z, t (u z) = z.2
  cov : ∀ y, inner (t y) → y ∈ range u

namespace Band
variable [CompactSpace X] [T2Space T] (B : Band X T)
def cap (B : Band X T) (b : Bool) := {x | B.t x = tip b}
def foot (B : Band X T) (b : Bool) (x : X) : B.cap b := ⟨B.u (x,tip b),B.time _⟩
lemma cap_closed (B : Band X T) (b : Bool) : IsClosed (B.cap b) :=
  isClosed_eq B.ct continuous_const
lemma foot_ct (B : Band X T) (b : Bool) : Continuous (B.foot b) :=
  (B.cu.comp (continuous_id.prodMk continuous_const)).subtype_mk _
lemma emb : Topology.IsClosedEmbedding B.u := B.cu.isClosedEmbedding B.inj

lemma core_inside {V : Set I} (hv : Straight V) (hint : ∀ t ∈ V, inner t)
    (t : I) (ht : t ∈ V) (U : Set T) (e : ∀ y, y ∈ U ↔ B.t y ∈ V) :
    Dominates (fun x => (⟨B.u (x,t),(e _).mpr ((B.time _).symm ▸ ht)⟩ : U)) := by
  let p := B.emb.isEmbedding.toHomeomorph
  let z (x : U) := p.symm ⟨x,B.cov _ (hint _ ((e _).mp x.2))⟩
  have cz : Continuous z := p.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have ez (x : U) : B.u (z x) = x := congrArg Subtype.val (p.apply_symm_apply _)
  have et (x : U) : B.t x = (z x).2 := by rw [← B.time (z x),ez]
  let w (x : I × U) := ((z x.2).1,Icc.convexComb t (z x.2).2 x.1)
  have cw : Continuous w := (cz.comp continuous_snd).fst.prodMk (comb_ct.comp
    (continuous_const.prodMk ((cz.comp continuous_snd).snd.prodMk continuous_fst)))
  have hw (x) : B.u (w x) ∈ U := by
    rw [e,B.time]
    exact hv.comb ht ((et x.2) ▸ (e _).mp x.2.2) _
  refine ⟨(B.cu.comp (continuous_id.prodMk continuous_const)).subtype_mk _,
    ⟨_,cz.fst⟩,⟨⟨⟨_,(B.cu.comp cw).subtype_mk hw⟩,fun x => Subtype.ext ?_,
      fun x => Subtype.ext ?_⟩⟩⟩
  · change B.u (w (0,x)) = B.u ((z x).1,t)
    simp [w]
  change B.u (w (1,x)) = x
  simp [w,ez]

lemma core_out {V : Set I} (hv : Straight V) (b : Bool) (ht : tip b ∈ V)
    (only : ∀ c, tip c ∈ V → c = b)
    (U : Set T) (e : ∀ y, y ∈ U ↔ B.t y ∈ V) :
    Dominates (fun x : B.cap b => (⟨x,(e _).mpr ((show B.t x = tip b from x.2).symm ▸ ht)⟩ : U)) := by
  let p := B.emb.isEmbedding.toHomeomorph
  let A : Set (I × U) := {x | x.2.val ∈ range B.u}
  let C : Set (I × U) := {x | B.t x.2 = tip b}
  have ca : IsClosed A := B.emb.isClosed_range.preimage
    (continuous_subtype_val.comp continuous_snd)
  have cc : IsClosed C := (B.cap_closed b).preimage (continuous_subtype_val.comp continuous_snd)
  have cov (x : I × U) : x ∈ A ∨ x ∈ C := by
    by_cases h : inner (B.t x.2)
    · exact Or.inl (B.cov _ h)
    unfold inner at h
    push Not at h
    obtain ⟨c,h⟩ := h
    have k := (e _).mp x.2.2
    rw [h] at k
    exact Or.inr (h.trans (congrArg _ (only c k)))
  let z (x : A) := p.symm ⟨x.val.2,x.2⟩
  have cz : Continuous z := p.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)
  have ez (x : A) : B.u (z x) = x.val.2 := congrArg Subtype.val (p.apply_symm_apply _)
  have et (x : A) : B.t x.val.2 = (z x).2 := by rw [← B.time (z x),ez]
  let w (x : A) := ((z x).1,Icc.convexComb (tip b) (z x).2 x.val.1)
  have cw : Continuous w := cz.fst.prodMk (comb_ct.comp
    (continuous_const.prodMk (cz.snd.prodMk continuous_subtype_val.fst)))
  have agree (x) (h : x ∈ A) (k : x ∈ C) : B.u (w ⟨x,h⟩) = x.2 := by
    have h' : (z ⟨x,h⟩).2 = tip b := (et _).symm.trans k
    have eq : w ⟨x,h⟩ = z ⟨x,h⟩ := Prod.ext rfl (by simp [w,h'])
    rw [eq,ez]
  obtain ⟨F,fa,fc⟩ := combineClosed ca cc cov _ _ (B.cu.comp cw)
    (continuous_subtype_val.comp continuous_subtype_val.snd) agree
  have hF (x : I × U) : F x ∈ U := by
    rcases cov x with h|h
    · rw [fa ⟨x,h⟩,comp_apply,e,B.time]
      exact hv.comb ht ((et ⟨x,h⟩) ▸ (e _).mp x.2.2) _
    rw [fc ⟨x,h⟩]
    exact x.2.2
  have hr (x : U) : F (0,x) ∈ B.cap b := by
    rcases cov (0,x) with h|h
    · rw [fa ⟨_,h⟩,comp_apply]
      change B.t (B.u (w _)) = _
      simp [B.time,w]
    rw [fc ⟨_,h⟩]
    exact h
  refine ⟨continuous_subtype_val.subtype_mk _,⟨_,
    (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hr⟩,
    ⟨⟨⟨_,F.continuous.subtype_mk hF⟩,fun x => Subtype.ext rfl,fun x => Subtype.ext ?_⟩⟩⟩
  change F (1,x) = x
  rcases cov (1,x) with h|h
  · rw [fa ⟨_,h⟩,comp_apply]
    simpa only [w,Icc.convexComb_one,Prod.mk.eta] using ez ⟨(1,x),h⟩
  exact fc ⟨_,h⟩

variable (L : Labels S R P M) (d : Grid S)
structure Layout (B : Band X T) (L : Labels S R P M) (d : Grid S)
    (v : X → R) (g : ∀ b, B.cap b → P b) (w : T → L.board d) : Prop where
  onU : ∀ x t, w (B.u (x,t)) = L.cell d (v x) t
  onCap : ∀ b (y : B.cap b), y.val ∉ range B.u → w y.val = L.edge d b (g b y)
  link : ∀ b x, g b (B.foot b x) = L.r b (v x)
  gv : Good v
  gg : ∀ b, Good (g b)
  cw : Continuous w
variable {B L d} {v : X → R} {g : ∀ b, B.cap b → P b} {w : T → L.board d}
lemma tip_of_out (y : T) (h : y ∉ range B.u) : ∃ b, B.t y = tip b := by
  have e : ¬inner (B.t y) := fun he => h (B.cov _ he)
  simpa only [inner,not_forall,not_not] using e
namespace Layout
variable (a : B.Layout L d v g w)
include a
lemma capArea (b : Bool) : Good (onSet w (L.area d (some b))) := by
  let V := {t | mark S (tip b) ≤ mark S t}
  have hv : Straight V := straightStar _ _
  have ht : tip b ∈ V := le_refl (mark S (tip b))
  have only (c) (h : tip c ∈ V) : c = b := d.disjoint (b := c) le_rfl h
  have e (y) : y ∈ w ⁻¹' L.area d (some b) ↔ B.t y ∈ V := by
    by_cases h : y ∈ range B.u
    · obtain ⟨⟨x,t⟩,rfl⟩ := h
      rw [mem_preimage,a.onU,B.time,L.area_cell];rfl
    obtain ⟨c,hc⟩ := tip_of_out y h
    rw [mem_preimage,a.onCap c ⟨y,hc⟩ h,L.area_edge,hc]
    exact ⟨fun e => (Option.some.inj e) ▸ ht,fun e => congrArg some (only c e).symm⟩
  obtain ⟨r,hr,er,ec⟩ := L.edge_retract d b
  have hi (x : B.cap b) : w x.val ∈ L.area d (some b) :=
    (e _).mpr ((show B.t x = tip b from x.2).symm ▸ ht)
  apply good_core (i := fun x : B.cap b => x.val) a.cw hi
    (B.core_out hv b ht only _ e) hr
  have eg : (fun z : B.cap b => r ⟨w z,hi z⟩) = g b := by
    funext y
    by_cases h : y.val ∈ range B.u
    · obtain ⟨⟨x,t⟩,hy⟩ := h
      have et : t = tip b := ((B.time (x,t)).symm.trans
        (congrArg B.t hy)).trans y.2
      subst t
      have eq : y = B.foot b x := Subtype.ext hy.symm
      subst y
      rw [a.link]
      exact (congrArg r (Subtype.ext (a.onU x (tip b)))).trans (ec _)
    exact (congrArg r (Subtype.ext (a.onCap b y h))).trans (er _)
  rw [eg]
  exact a.gg b

lemma midArea (U : Set (L.board d)) (V : Set I)
    (hv : Straight V) (hi : ∀ t ∈ V, inner t)
    (ha : ∀ x t, L.cell d x t ∈ U ↔ t ∈ V)
    (hb : ∀ b y, L.edge d b y ∉ U) :
    Good (onSet w U) := by
  have e (y) : y ∈ w ⁻¹' U ↔ B.t y ∈ V := by
    by_cases h : y ∈ range B.u
    · obtain ⟨⟨x,t⟩,rfl⟩ := h
      rw [mem_preimage,a.onU,B.time,ha]
    obtain ⟨c,hc⟩ := tip_of_out y h
    rw [mem_preimage,a.onCap c ⟨y,hc⟩ h]
    exact iff_of_false (hb _ _) (fun k => hi _ k c hc)
  by_cases h : V.Nonempty
  · obtain ⟨t,ht⟩ := h
    obtain ⟨r,hr,er⟩ := L.cell_retract d U V hv ha hb t ht
    have hu (x) : w (B.u (x,t)) ∈ U := by rw [a.onU,ha]; exact ht
    apply good_core (i := fun x => B.u (x,t)) a.cw hu (B.core_inside hv hi t ht _ e) hr
    have eq : (fun x => r ⟨w (B.u (x,t)),hu x⟩) = v :=
      funext fun x => (congrArg r (Subtype.ext (a.onU x t))).trans (er _)
    rw [eq]
    exact a.gv
  have emp : IsEmpty U := ⟨fun x => by
    rcases L.casesBoard d x.val with ⟨y,t,ee⟩|⟨b,y,ee⟩
    · exact h ⟨t,(ha y _).mp (ee ▸ x.2)⟩
    exact hb _ _ (ee ▸ x.2)⟩
  have emp' : IsEmpty (↥(w ⁻¹' U)) := ⟨fun x => isEmptyElim (onSet w U x)⟩
  exact goodEmpty _
lemma good : Good w := by
  apply good_cover a.cw (L.area d) (L.area_open d) (L.area_cov d)
  intro A ne _
  by_cases h : none ∈ A
  · let V := {t | ∀ i ∈ A, Option.elim i (inner t) (fun b => mark S (tip b) ≤ mark S t)}
    apply a.midArea _ V
    · intro x hx y hy z hz i hi
      cases i with
      | none => exact straightInner x (hx _ hi) y (hy _ hi) z hz
      | some b => exact straightStar S b x (hx _ hi) y (hy _ hi) z hz
    · exact fun t ht => ht _ h
    · intro x t
      exact ⟨fun m i hi => (L.area_cell d i _ _).mp (m i hi),
        fun m i hi => (L.area_cell d i _ _).mpr (m i hi)⟩
    · exact fun b y m => by have he := (L.area_edge d none _ _).mp (m _ h); contradiction
  obtain ⟨_|b,hb⟩ := ne
  · exact (h hb).elim
  by_cases c : ∀ i ∈ A, i = some b
  · have eq : {y | ∀ i ∈ A, y ∈ L.area d i} = L.area d (some b) := by
      ext y
      exact ⟨fun k => k _ hb,fun k i hi => (c i hi).symm ▸ k⟩
    rw [eq]
    exact a.capArea b
  push Not at c
  obtain ⟨_|c,hc,e⟩ := c
  · exact (h hc).elim
  let U := {y | ∀ i ∈ A, y ∈ L.area d i}
  have emp : IsEmpty U := ⟨fun x => by
    have p := x.2 _ hc
    have q := x.2 _ hb
    rcases L.casesBoard d x.val with ⟨y,t,eq⟩|⟨b,y,eq⟩
    · rw [eq,L.area_cell] at p q
      exact e (congrArg some (d.disjoint p q))
    rw [eq,L.area_edge] at p q
    exact e (p.trans q.symm)⟩
  have emp' : IsEmpty (↥(w ⁻¹' U)) := ⟨fun x => isEmptyElim (onSet w U x)⟩
  exact goodEmpty _
end Layout

-- Subdivision with prescribed data at the ends.
lemma alongClosed {U : Set T} (h : IsClosed U) (A : T → Prop) (x : T)
    (p : ∀ h : x ∈ U, ∀ᶠ y : U in 𝓝 ⟨x,h⟩, A y) :
    ∀ᶠ y in 𝓝 x, y ∈ U → A y := by
  by_cases e : x ∈ U
  · obtain ⟨V,hV,oV,m⟩ := mem_nhds_iff.mp (p e)
    obtain ⟨W,oW,rfl⟩ := oV
    filter_upwards [oW.mem_nhds (show x ∈ W from m)] with y hy ey
    exact hV (show (⟨y,ey⟩ : U) ∈ Subtype.val ⁻¹' W from hy)
  filter_upwards [h.isOpen_compl.mem_nhds e] with y hy ey
  exact (hy ey).elim

variable (B L d v g) in
lemma layout (hv : Good v) (hg : ∀ b, Good (g b))
    (link : ∀ b x, g b (B.foot b x) = L.r b (v x)) :
    ∃ w, B.Layout L d v g w := by
  classical
  have ex (y : T) : ∃ z : L.board d,
      (∀ x t, y = B.u (x,t) → z = L.cell d (v x) t) ∧
      ∀ b (h : y ∈ B.cap b), y ∉ range B.u → z = L.edge d b (g b ⟨y,h⟩) := by
    by_cases e : y ∈ range B.u
    · obtain ⟨⟨x,t⟩,rfl⟩ := e
      refine ⟨L.cell d (v x) t,fun a s h => ?_,fun _ _ h => (h ⟨_,rfl⟩).elim⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (B.inj h)
      rfl
    obtain ⟨b,hb⟩ := tip_of_out y e
    refine ⟨L.edge d b (g b ⟨y,hb⟩),fun _ _ h => (e ⟨_,h.symm⟩).elim,fun c hc _ => ?_⟩
    have ce := tip_inj (hb.symm.trans hc)
    subst c
    rfl
  choose w wu wc using ex
  refine ⟨w,fun x t => wu _ x t rfl,fun b y => wc _ b y.2,link,hv,hg,upCt.mpr ?_⟩
  intro x
  have cu : Continuous (w ∘ B.u) := by
    apply upCt.mpr
    rintro ⟨a,t⟩
    filter_upwards [upCt.mp (hv.1.comp continuous_fst) (a,t),
      upCt.mp ((mark_ct S).comp continuous_snd) (a,t)] with y ey eh
    rw [comp_apply,comp_apply,wu _ a t rfl,wu _ y.1 y.2 rfl]
    exact (L.cell_le d).mpr ⟨ey,eh⟩
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ range B.u → w x ≤ w y := by
    apply alongClosed B.emb.isClosed_range
    intro h
    let p := B.emb.isEmbedding.toHomeomorph
    have cp : Continuous (fun y : ↥(range B.u) => w y.val) := by
      convert cu.comp p.symm.continuous using 1
      funext y
      exact congrArg w (congrArg Subtype.val (p.apply_symm_apply y)).symm
    exact upCt.mp cp ⟨x,h⟩
  have h2 (b : Bool) : ∀ᶠ y in 𝓝 x, y ∈ B.cap b → y ∉ range B.u → w x ≤ w y := by
    apply alongClosed (B.cap_closed b)
    intro h
    have le : w x ≤ L.edge d b (g b ⟨x,h⟩) := by
      by_cases e : x ∈ range B.u
      · obtain ⟨⟨a,t⟩,rfl⟩ := e
        have ht : t = tip b := (B.time _).symm.trans h
        subst t
        rw [wu _ _ _ rfl,L.cross]
        exact ⟨rfl,(link b a).ge⟩
      exact (wc _ b h e).le
    filter_upwards [upCt.mp (hg b).1 ⟨x,h⟩] with y hy he
    rw [wc _ _ y.2 he]
    exact le.trans ((L.edge_le d).mpr ⟨rfl,hy⟩)
  filter_upwards [h1,eventually_all.mpr h2] with y hy ey
  by_cases h : y ∈ range B.u
  · exact hy h
  obtain ⟨b,hb⟩ := tip_of_out y h
  exact ey b hb h

end Band

-- Simultaneous factorization and correction to exact labels.
def Fact (t : T → M) (v : T → R) (m : R → M) :=
    Good v ∧ Monotone m ∧ ∀ y, m (v y) = t y

lemma correct (t : T → M) (ct : Continuous t) (w : T → R) (gw : Good w)
    (m : R → M) (mm : Monotone m) (le : ∀ y, m (w y) ≤ t y)
    (U : Set R) (eq : ∀ y, w y ∈ U → m (w y) = t y) :
    ∃ (Q : Pos) (v : T → Q) (n : Q → M) (j : R ↪o Q), Fact t v n ∧
      (∀ y, w y ∈ U → v y = j (w y)) ∧ (∀ y x, v y = j x → w y = x) ∧
      (∀ x, n (j x) = m x) ∧ (IsUpperSet U → IsUpperSet (j '' U)) := by
  let W := {p : R × M | m p.1 ≤ p.2 ∧ (p.1 ∈ U → m p.1 = p.2)}
  let Q := pos W
  let j : R ↪o Q := OrderEmbedding.ofMapLEIff
    (fun x => (⟨(x,m x),le_rfl,fun _ => rfl⟩ : W))
    (fun x y => ⟨fun h => h.1,fun h => ⟨h,mm h⟩⟩)
  let v (y : T) : Q := ⟨(w y,t y),le y,eq y⟩
  let r : Q → R := fun p => p.val.1
  let n : Q → M := fun p => p.val.2
  have mr : Monotone r := fun _ _ h => h.1
  have cv : Continuous v := upCt.mpr fun y => by
    filter_upwards [upCt.mp gw.1 y,upCt.mp ct y] with z h e
    exact ⟨h,e⟩
  have dr : Retracts r := ⟨ctMono.mpr mr,⟨_,ctMono.mpr j.monotone⟩,
    continuous_le_homotopy _ _ (fun p => show ((r p,m (r p)) : R × M) ≤ p.val from ⟨le_rfl,p.2.1⟩)⟩
  refine ⟨Q,v,n,j,⟨Good.target cv dr gw,fun _ _ h => h.2,fun _ => rfl⟩,
    fun y h => Subtype.ext (Prod.ext rfl (eq y h).symm),
    fun y x h => congrArg r h,fun x => rfl,?_⟩
  rintro hu a b h ⟨x,hx,rfl⟩
  have hb := hu (show x ≤ r b from h.1) hx
  exact ⟨_,hb,Subtype.ext (Prod.ext rfl (b.2.2 hb))⟩

lemma ct_to_pos {A : Type} [PartialOrder A] [Finite A] {q : X → pos A} :
    Continuous q ↔ ∀ x, ∀ᶠ y in 𝓝 x, (q x : A) ≤ (q y : A) := upCt

lemma bandLabels [T2Space X] [CompactSpace X] (fit : Fit X)
    (e : ∀ b, P b → M) (me : ∀ b, Monotone (e b))
    (k : ∀ b, X → P b) (ck : ∀ b, Continuous (k b))
    (s : X × I → M) (cs : Continuous s)
    (h : ∀ b x, e b (k b x) ≤ s (x,tip b)) :
    ∃ (S : Finset ℝ) (_d : Grid S) (R : Pos) (v : X → R) (L : Labels S R P M),
      Good v ∧ L.e = e ∧ (∀ b x, k b x = L.r b (v x)) ∧
      ∀ x t, L.l (v x) (mark S t) ≤ s (x,t) := by
  classical
  let z (p : X × I) := if p.2 = 0 then e false (k false p.1) else
    if p.2 = 1 then e true (k true p.1) else s p
  have zt (b x) : z (x,tip b) = e b (k b x) := by cases b <;> simp [z,tip]
  have zs (p) : z p ≤ s p := by
    rcases p with ⟨x,t⟩
    by_cases h' : inner t
    · simp only [z,if_neg (show t ≠ 0 from h' false),if_neg (show t ≠ 1 from h' true),le_refl]
    unfold inner at h';push Not at h'
    obtain ⟨b,rfl⟩ := h'; rw [zt];exact h _ _
  have cz : Continuous z := by
    apply upCt.mpr
    intro p
    have reg (b : Bool) : ∀ᶠ q in 𝓝 p, q.2 = tip b → z p ≤ e b (k b q.1) := by
      by_cases a : p.2 = tip b
      · have e' : z p = e b (k b p.1) := by simpa only [← a] using zt b p.1
        rw [e']
        filter_upwards [upCt.mp ((ctMono.mpr (me b)).comp ((ck b).comp continuous_fst)) p]
          with q hq _
        exact hq
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds a)] with q hq e
      exact (hq e).elim
    filter_upwards [reg false,reg true,upCt.mp cs p] with q a b c
    change z p ≤ if q.2 = 0 then e false (k false q.1) else if q.2 = 1 then e true (k true q.1) else s q
    split
    · exact a ‹_›
    split
    · exact b ‹_›
    exact (zs p).trans c
  obtain ⟨S,q,cq,qs,rm,_⟩ := shrink cz
  let D := insert (0:ℝ) (insert 1 (insert (1/2) S))
  have grid : Grid D := ⟨by simp [D],by simp [D],by simp [D]⟩
  choose u hu using (show ∀ j, ∃ t, mark D t = j from mark_onto D)
  have ql (x) (a b) (l : mark D a ≤ mark D b) : q (x,a) ≤ q (x,b) :=
    rm _ _ _ (fun c hc => mark_le.mp l _ (by simp [D,hc]))
  let W := {p : ((b : Bool) → (P b).carrier) × (Track D → M) |
    Monotone p.2 ∧ ∀ b, p.2 (mark D (tip b)) ≤ e b (p.1 b)}
  let w (x : X) : pos W := ⟨(fun b => k b x,fun j => q (x,u j)),by
    refine ⟨fun a b h => ql _ _ _ (by rwa [hu,hu]),fun b => ?_⟩
    exact (ql x _ (tip b) (hu _).le).trans ((qs _).trans (zt b x).le)⟩
  have cw : Continuous w := by
    apply upCt.mpr
    intro x
    have a (b) := upCt.mp (ck b) x
    have c (j) := upCt.mp (cq.comp (continuous_id.prodMk (continuous_const (y := u j)))) x
    filter_upwards [eventually_all.mpr a,eventually_all.mpr c] with y h g
    exact ⟨h,g⟩
  obtain ⟨R,v,n,gv,mn,ev⟩ := fit (pos W) _ cw
  let L : Labels D R P M :=
    ⟨e,me,fun b x => (n x).1.1 b,fun b _ _ h => (mn h).1 b,
      fun x => (n x).1.2,fun _ _ h => (mn h).2,fun x => (n x).2.1,fun b x => (n x).2.2 b⟩
  refine ⟨D,grid,R,v,L,gv,rfl,fun b x => ?_,fun x t => ?_⟩
  · change k b x = (n (v x)).val.1 b
    rw [ev]
  change (n (v x)).val.2 _ ≤ _
  rw [ev]
  exact (ql x _ t (hu _).le).trans ((qs _).trans (zs _))

def ExtendsRight (B : Band X T) (g : B.cap true → R) (e : R → M)
    {Q : Pos} (v : T → Q) (n : Q → M) : Prop :=
  ∃ j : R ↪o Q, IsUpperSet (range j) ∧ (∀ x, n (j x) = e x) ∧
    (∀ y : B.cap true, y.val ∉ range B.u → v y = j (g y)) ∧
    ∀ y, v y ∈ range j → y ∈ B.cap true ∧ y ∉ range B.u

lemma Band.finish [CompactSpace X] [T2Space X] [T2Space T] (B : Band X T)
    (fit : Fit X) (t : T → M) (ct : Continuous t) (g : ∀ b, B.cap b → P b)
    (gg : ∀ b, Good (g b)) (e : ∀ b, P b → M) (me : ∀ b, Monotone (e b))
    (le : ∀ b (y : B.cap b), e b (g b y) ≤ t y) :
    ∃ (Q : Pos) (v : T → Q) (n : Q → M), Fact t v n ∧
      ((∀ y : B.cap true, e true (g true y) = t y) →
        ExtendsRight B (g true) (e true) v n) := by
  classical
  obtain ⟨D,hD,R,u,L,gu,el,link,s⟩ := bandLabels fit e me (fun b => g b ∘ B.foot b)
    (fun b => (gg b).1.comp (B.foot_ct _)) _ (ct.comp B.cu) (fun b x => le _ _)
  obtain ⟨w,a⟩ := B.layout L hD u g gu gg link
  have m (y) : L.lab hD (w y) ≤ t y := by
    by_cases h : y ∈ range B.u
    · obtain ⟨⟨x,z⟩,rfl⟩ := h
      rw [a.onU]
      exact s x z
    obtain ⟨b,hb⟩ := Band.tip_of_out y h
    rw [a.onCap b ⟨y,hb⟩ h]
    change L.e b _ ≤ _
    rw [el]
    exact le _ _
  let H := ∀ y : B.cap true, e true (g true y) = t y
  let W := {x | H ∧ x ∈ range (L.edge hD true)}
  have back (y) (h : w y ∈ range (L.edge hD true)) :
      y ∈ B.cap true ∧ y ∉ range B.u := by
    obtain ⟨x,hx⟩ := h
    have hy : y ∉ range B.u := by
      rintro ⟨⟨z,t⟩,rfl⟩
      rw [a.onU] at hx
      exact False.elim hx.le
    obtain ⟨b,hb⟩ := Band.tip_of_out y hy
    rw [a.onCap b ⟨y,hb⟩ hy] at hx
    obtain ⟨rfl,_⟩ := (L.edge_le hD).mp hx.le
    exact ⟨hb,hy⟩
  have hw (y) (h : w y ∈ W) : L.lab hD (w y) = t y := by
    obtain ⟨b,hy⟩ := back _ h.2
    rw [a.onCap true ⟨y,b⟩ hy]
    change L.e true _ = _
    rw [el]
    exact h.1 _
  obtain ⟨Q,v,n,j,fac,eq,jv,jn,up⟩ := correct t ct w a.good _ (L.lab_mono hD) m W hw
  refine ⟨Q,v,n,fac,fun h => ?_⟩
  let J : (P true) ↪o Q := OrderEmbedding.ofMapLEIff (fun x => j (L.edge hD true x))
    (by
      intro x y
      rw [j.le_iff_le,L.edge_le]
      exact ⟨by rintro ⟨_,k⟩;exact k,fun k => ⟨rfl,k⟩⟩)
  refine ⟨J,?_,fun x => ?_,fun y hy => ?_,fun y hy => ?_⟩
  · have ew : W = range (L.edge hD true) := Set.ext fun _ => and_iff_right h
    have ej : range J = j '' W := by rw [ew,← Set.range_comp];rfl
    rw [ej]
    apply up
    rw [ew]
    rintro x y hx ⟨p,rfl⟩
    rcases L.casesBoard hD y with ⟨z,t,rfl⟩|⟨b,z,rfl⟩
    · exact False.elim hx
    obtain ⟨rfl,_⟩ := (L.edge_le hD).mp hx
    exact ⟨z,rfl⟩
  · change n (j _) = _
    rw [jn]
    change L.e true x = _
    rw [el]
  · have a' := a.onCap true y hy
    exact (eq _ ⟨h,_,a'.symm⟩).trans (congrArg _ a')
  obtain ⟨x,ex⟩ := hy
  exact back _ ⟨x,(jv _ _ ex.symm).symm⟩

-- Preparing end data on small collars.
structure Tube (X T : Type) [TopologicalSpace X] [TopologicalSpace T] where
  u : X × I → T
  cu : Continuous u
  t : T → I
  ct : Continuous t
  time : ∀ z, t (u z) = z.2
  inj : ∀ z w : X × I, inner z.2 → u z = u w → z = w
  cov : ∀ y, inner (t y) → y ∈ range u

namespace Tube
variable (A : Tube X T)
def flip (A : Tube X T) : Tube X T where
  u := fun p => A.u (p.1,unitInterval.symm p.2)
  cu := by have := A.cu;fun_prop
  t := fun y => unitInterval.symm (A.t y)
  ct := by have := A.ct;fun_prop
  time := by intro z;simp [A.time]
  inj := by
    intro z w h e
    have hi : inner (unitInterval.symm z.2) := by
      rintro (_|_) he
      · exact h true (by simpa [tip] using congrArg unitInterval.symm he)
      · exact h false (by simpa [tip] using congrArg unitInterval.symm he)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (A.inj _ _ hi e)
    exact Prod.ext h₁ ((rev_rev true _).symm.trans ((congrArg (rev true) h₂).trans (rev_rev true _)))
  cov := by
    intro y h
    obtain ⟨⟨x,t⟩,e⟩ := A.cov y (by
      rintro (_|_) he
      · exact h true (by simpa [tip] using congrArg unitInterval.symm he)
      · exact h false (by simpa [tip] using congrArg unitInterval.symm he))
    exact ⟨(x,unitInterval.symm t),by simpa using e⟩

variable {l r : I}
def norm (l r : I) (t : I) : I := projIcc 0 1 zero_le_one
    (((t:ℝ)-l)/((r:ℝ)-l))
lemma norm_ct (l r : I) : Continuous (norm l r) := continuous_projIcc.comp (by fun_prop)
lemma norm_zero (h : l < r) (t : I) : norm l r t = 0 ↔ t ≤ l := by
  rw [norm,projIcc_eq_zero,div_le_iff₀ (sub_pos.mpr (show (l:ℝ) < r from h)),
    zero_mul,sub_nonpos]
  rfl
lemma norm_one (h : l < r) (t : I) : norm l r t = 1 ↔ r ≤ t := by
  rw [norm,projIcc_eq_one,le_div_iff₀ (sub_pos.mpr (show (l:ℝ) < r from h)),one_mul,
    sub_le_sub_iff_right]
  rfl
lemma norm_comb (h : l < r) (t : I) : norm l r (Icc.convexComb l r t) = t := by
  have he := sub_ne_zero.mpr (show (r:ℝ) ≠ l from (show (l:ℝ) < r from h).ne')
  unfold norm
  rw [Icc.coe_convexComb,show ((1-(t:ℝ))*l+t*r-l)/((r:ℝ)-l) = t by field_simp;ring]
  exact projIcc_val _ _
def cut (h0 : 0 < l) (h : l < r) (h1 : r < 1) : Band X T where
  u := fun p => A.u (p.1,Icc.convexComb l r p.2)
  cu := A.cu.comp (continuous_fst.prodMk ((Icc.continuous_convexComb _ _).comp continuous_snd))
  t := norm l r ∘ A.t
  ct := (norm_ct _ _).comp A.ct
  time := by intro p;rw [comp_apply,A.time];exact norm_comb h _
  inj := by
    intro x y e
    have m : inner (Icc.convexComb l r x.2) := (inner_iff _).mpr
      ⟨h0.trans_le (Icc.le_convexComb h.le _),(Icc.convexComb_le h.le _).trans_lt h1⟩
    obtain ⟨a,b⟩ := Prod.mk.inj (A.inj _ _ m e)
    exact Prod.ext a ((chord l r h).mono.injective b)
  cov := by
    intro y e
    have hl : l < A.t y := lt_of_not_ge (fun k => e false ((norm_zero h _).mpr k))
    have hr : A.t y < r := lt_of_not_ge (fun k => e true ((norm_one h _).mpr k))
    obtain ⟨⟨x,t⟩,rfl⟩ := A.cov y ((inner_iff _).mpr ⟨h0.trans hl,hr.trans h1⟩)
    rw [A.time] at hl hr
    obtain ⟨v,ev⟩ := (chord l r h).fill _ hl.le hr.le
    exact ⟨(x,v),congrArg (fun t => A.u (x,t)) ev⟩

lemma cut_right (h0 : 0 < l) (h : l < r) (h1 : r < 1) (y : T) :
    y ∈ (A.cut h0 h h1).cap true ∧ y ∉ range (A.cut h0 h h1).u ↔ r < A.t y := by
  have hr : y ∈ (A.cut h0 h h1).cap true ↔ r ≤ A.t y := norm_one h _
  rw [hr]
  constructor
  · rintro ⟨p,k⟩
    refine lt_of_le_of_ne p fun he => ?_
    obtain ⟨⟨x,t⟩,e⟩ := A.cov y (he ▸ ((inner_iff _).mpr ⟨h0.trans h,h1⟩))
    have et : t = r := ((A.time (x,t)).symm.trans (congrArg A.t e)).trans he.symm
    apply k
    exact ⟨(x,1),by simpa [cut,← et] using e⟩
  · intro p
    refine ⟨p.le,?_⟩
    rintro ⟨⟨x,t⟩,rfl⟩
    change r < A.t (A.u _) at p
    rw [A.time] at p
    exact p.not_ge (Icc.convexComb_le h.le _)

variable [CompactSpace X] [CompactSpace Y] [T2Space T]
structure Base (A : Tube X T) (i : Y → T) : Prop where
  ci : Continuous i
  inj : Function.Injective i
  zero : ∀ x, A.t (i x) = 0
  cov : ∀ y, A.t y = 0 → ∃ x, i x = y
variable {A} {i : Y → T}
namespace Base
variable (b : A.Base i)
include b
lemma port : ∃ k : C(X,Y), ∀ x, i (k x) = A.u (x,0) := by
  choose k e using (fun x => b.cov (A.u (x,0)) (A.time _))
  refine ⟨⟨k,(b.ci.isClosedEmbedding b.inj).isEmbedding.continuous_iff.mpr ?_⟩,e⟩
  rw [show i ∘ k = fun x => A.u (x,0) from funext e]
  exact A.cu.comp (continuous_id.prodMk continuous_const)

lemma dominate (hl : l < 1) (U : Set T) (hu : ∀ y, y ∈ U ↔ A.t y ≤ l) :
    ∃ r : C(U,Y), ((⟨fun x => (⟨i x,(hu _).mpr (by rw [b.zero];exact unitInterval.nonneg')⟩ : U),
      b.ci.subtype_mk _⟩ : C(Y,U)).comp r).Homotopic (ContinuousMap.id U) ∧
      (∀ x, r ⟨i x,(hu _).mpr ((b.zero _).le.trans unitInterval.nonneg')⟩ = x) ∧
      ∀ x t (h : A.u (x,t) ∈ U), i (r ⟨_,h⟩) = A.u (x,0) := by
  have : CompactSpace (↥(Iic l)) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  let Z := Y ⊕ (X × ↥(Iic l))
  let j : Y → U := fun x => ⟨i x,(hu _).mpr ((b.zero x).le.trans unitInterval.nonneg')⟩
  let k : (X × ↥(Iic l)) → U := fun x =>
    ⟨A.u (x.1,x.2.val),(hu _).mpr ((A.time _).le.trans x.2.2)⟩
  let p : Z → U := Sum.elim j k
  have cp : Continuous p := (b.ci.subtype_mk _).sumElim ((A.cu.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have sur (y : U) : ∃ z, p z = y := by
    by_cases e : A.t y = 0
    · obtain ⟨x,h⟩ := b.cov _ e
      exact ⟨Sum.inl x,Subtype.ext h⟩
    have h := (hu _).mp y.2
    obtain ⟨⟨x,t⟩,et⟩ := A.cov _ ((inner_iff _).mpr
      ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm e),h.trans_lt hl⟩)
    rw [← et,A.time] at h
    exact ⟨Sum.inr (x,⟨t,h⟩),Subtype.ext et⟩
  let m : I × (X × ↥(Iic l)) → U := fun z => ⟨A.u (z.2.1,Icc.convexComb 0 z.2.2.val z.1),
    (hu _).mpr ((A.time _).le.trans
      ((Icc.convexComb_le unitInterval.nonneg' z.1).trans z.2.2.2))⟩
  have cm : Continuous m := (A.cu.comp (continuous_snd.fst.prodMk
    (comb_ct.comp (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_snd.snd).prodMk continuous_fst))))).subtype_mk _
  let w (z : Z) : C(I,U) := Sum.elim (fun x => ContinuousMap.const _ (j x))
    ((⟨_,cm.comp continuous_swap⟩ : C((X × ↥(Iic l)) × I,U)).curry) z
  have cw : Continuous w := (ContinuousMap.continuous_const'.comp (b.ci.subtype_mk _)).sumElim
    ((⟨_,cm.comp continuous_swap⟩ : C((X × ↥(Iic l)) × I,U)).curry).continuous
  have one (x) : w x 1 = p x := by
    rcases x with x|x
    · rfl
    apply Subtype.ext
    change A.u (_,Icc.convexComb _ _ 1) = _
    rw [Icc.convexComb_one];rfl
  have zero (x) : A.t (p x) = 0 → ∀ s, w x s = p x := by
    rcases x with x|⟨x,t⟩
    · exact fun _ _ => rfl
    change A.t (A.u (x,t.val)) = 0 → _
    rw [A.time]
    intro h s
    apply Subtype.ext
    change A.u (x,Icc.convexComb 0 t.val s) = A.u (x,t.val)
    rw [show t.val = 0 from h,Icc.convexComb_eq]
  have same (x y) (h : p x = p y) : w x = w y := by
    by_cases e : A.t (p x) = 0
    · exact ContinuousMap.ext fun s => (zero x e s).trans
        (h.trans (zero y (h ▸ e) s).symm)
    have ne (y) (h : p x = p y) : inner (A.t (p y)) := by
      rw [← h,inner_iff]
      exact ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm e),((hu _).mp (p x).2).trans_lt hl⟩
    have m₁ := ne x rfl
    have m₂ := ne y h
    rcases x with x|⟨x,a⟩
    · exact (e (b.zero x)).elim
    rcases y with y|⟨y,c⟩
    · exact (m₂ false (b.zero y)).elim
    have ei : A.u (x,a.val) = A.u (y,c.val) := congrArg Subtype.val h
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (A.inj _ _ ((A.time (x,a.val)) ▸ m₁) ei)
    rw [e₁,show a = c from Subtype.ext e₂]
  obtain ⟨H,eH⟩ := descend p w cp cw sur same
  have fz (y) : (H y 0).val ∈ range i := by
    obtain ⟨x,rfl⟩ := sur y
    rw [eH]
    rcases x with x|⟨x,t⟩
    · exact ⟨x,rfl⟩
    apply b.cov
    change A.t (A.u (x,Icc.convexComb _ _ 0)) = _
    rw [A.time,Icc.convexComb_zero]
  choose r er using fz
  have cr : Continuous r := by
    rw [(b.ci.isClosedEmbedding b.inj).isEmbedding.continuous_iff,
      show i ∘ r = fun y => (H y 0).val from funext er]
    fun_prop
  refine ⟨⟨r,cr⟩,⟨⟨⟨_,(H.continuous.comp continuous_snd).eval continuous_fst⟩,
    fun y => Subtype.ext (er y).symm,fun y => ?_⟩⟩,?_,fun x t ht => ?_⟩
  · obtain ⟨x,rfl⟩ := sur y
    change H _ 1 = _
    rw [eH];exact one _
  · intro x
    apply b.inj
    change i (r (p (.inl x))) = i x
    rw [er,eH];rfl
  have h := (hu _).mp ht
  rw [A.time] at h
  change i (r _) = _
  change i (r (p (.inr (x,⟨t,h⟩)))) = _
  rw [er,eH]
  change A.u (x,Icc.convexComb 0 t 0) = _
  rw [Icc.convexComb_zero]

lemma dominance (hl : l < 1) (U : Set T) (hu : ∀ y, y ∈ U ↔ A.t y ≤ l) :
    Dominates (fun x => (⟨i x,(hu _).mpr ((b.zero _).le.trans unitInterval.nonneg')⟩ : U)) := by
  obtain ⟨r,h,_⟩ := b.dominate hl U hu
  exact ⟨b.ci.subtype_mk _,r,h⟩

lemma prepare [T2Space Y] (f : Fit Y) (s : T → M) (cs : Continuous s) :
    ∀ᶠ l in 𝓝 (0:I), ∀ (U : Set T), (∀ y, y ∈ U ↔ A.t y ≤ l) →
      ∃ (Q : Pos) (v : U → Q) (m : Q → M),
        Good v ∧ Monotone m ∧ ∀ x : U, m (v x) ≤ s x := by
  obtain ⟨q,cq,h⟩ := lowerMap (cs.comp b.ci)
  obtain ⟨Q,u,m,gu,mm,eu⟩ := f _ _ cq
  obtain ⟨k,ek⟩ := b.port
  have e (p : M) : closure {x | p ≤ q (k x)} ⊆ {x | p ≤ s (A.u (x,0))} := by
    intro x hx
    change p ≤ s (A.u (x,0))
    rw [← ek]
    exact h p (k.continuous.closure_preimage_subset {y | p ≤ q y} hx)
  have n := uniform_bound (q ∘ k) (s ∘ A.u) 0 (cs.comp A.cu) e
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp n
  filter_upwards [Metric.ball_mem_nhds (0:I) hδ, isOpen_Iio.mem_nhds (show (0:I) < 1 from zero_lt_one)]
    with l hl lt U hu
  obtain ⟨r,hr,ei,er⟩ := b.dominate lt U hu
  refine ⟨Q,u ∘ r,m,?_,mm,?_⟩
  · apply Good.source (gu.1.comp r.continuous) (b.dominance lt U hu)
    convert gu using 1
    funext x
    exact congrArg u (ei x)
  intro y
  rw [comp_apply,eu]
  by_cases a : A.t y = 0
  · obtain ⟨x,ex⟩ := b.cov _ a
    have ey : y = ⟨i x,(hu _).mpr ((b.zero _).le.trans unitInterval.nonneg')⟩ :=
      Subtype.ext ex.symm
    rw [ey,ei]
    exact h _ (subset_closure (show x ∈ {z | q x ≤ q z} from le_rfl))
  have hy := (hu _).mp y.2
  obtain ⟨⟨x,t⟩,ex⟩ := A.cov _ ((inner_iff _).mpr
    ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm a),hy.trans_lt lt⟩)
  rw [← ex,A.time] at hy
  have ht : A.u (x,t) ∈ U := ex.symm ▸ y.2
  rw [show y = ⟨A.u (x,t),ht⟩ from Subtype.ext ex.symm,
    b.inj ((er x t ht).trans (ek x).symm)]
  have hd : dist t (0:I) < δ := by
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show ((0:I):ℝ) = 0 from rfl,sub_zero,
      abs_of_nonneg l.2.1] at hl
    rw [Subtype.dist_eq,Real.dist_eq,show ((0:I):ℝ) = 0 from rfl,sub_zero,abs_of_nonneg t.2.1]
    exact lt_of_le_of_lt hy hl
  exact hδ' hd x
end Base

-- Closure under cylinders, including the relative construction.
lemma tiny {p : I → Prop} (hp : ∀ᶠ t in 𝓝 (0:I), p t) (r : I) (hr : 0 < r) :
    ∃ t, 0 < t ∧ t < r ∧ p t := by
  obtain ⟨a,h,e⟩ := Metric.eventually_nhds_iff.mp hp
  let t := min a (r:ℝ)/2
  have ht : 0 < t := half_pos (lt_min h (show 0 < (r:ℝ) from hr))
  have hm := half_lt_self (lt_min h (show 0 < (r:ℝ) from hr))
  have htr : t < (r:ℝ) := hm.trans_le (min_le_right _ _)
  let u : I := ⟨t,ht.le,htr.le.trans r.2.2⟩
  exact ⟨u,ht,htr,e (by rw [Subtype.dist_eq,Real.dist_eq,show ((0:I):ℝ) = 0 from rfl,
    sub_zero,abs_of_nonneg ht.le]; exact hm.trans_le (min_le_left _ _))⟩

lemma cut_left (A : Tube X T) (h0 : 0 < l) (h : l < r) (h1 : r < 1) :
    (A.cut h0 h h1).cap false = {y | A.t y ≤ l} :=
  Set.ext fun _ => norm_zero h _
lemma cut_hi (A : Tube X T) (h0 : 0 < l) (h : l < r) (h1 : r < 1) :
    (A.cut h0 h h1).cap true = {y | r ≤ A.t y} :=
  Set.ext fun _ => norm_one h _

lemma finishPair (B : Band X T) [T2Space X] [CompactSpace X] [T2Space T]
    (fit : Fit X) (s : T → M) (cs : Continuous s)
    {P₀ P₁ : Pos} (v₀ : B.cap false → P₀) (v₁ : B.cap true → P₁)
    (e₀ : P₀ → M) (e₁ : P₁ → M)
    (g₀ : Good v₀) (g₁ : Good v₁) (m₀ : Monotone e₀) (m₁ : Monotone e₁)
    (l₀ : ∀ y : B.cap false, e₀ (v₀ y) ≤ s y)
    (l₁ : ∀ y : B.cap true, e₁ (v₁ y) ≤ s y) :
    ∃ (Q : Pos) (v : T → Q) (n : Q → M), Fact s v n ∧
      ((∀ y : B.cap true, e₁ (v₁ y) = s y) → ExtendsRight B v₁ e₁ v n) := by
  let D (b : Bool) := cond b P₁ P₀
  let w : ∀ b, B.cap b → D b := Bool.rec v₀ v₁
  let e : ∀ b, D b → M := Bool.rec e₀ e₁
  exact B.finish (P := D) fit s cs w (by rintro (_|_);exact g₀;exact g₁) e
    (by rintro (_|_);exact m₀;exact m₁) (by rintro (_|_);exact l₀;exact l₁)

variable [T2Space X] [T2Space Y]
lemma right_cap (A : Tube X T) (l : I) (y : T) :
    y ∈ {z | unitInterval.symm l ≤ A.t z} ↔ A.flip.t y ≤ l := by
  exact unitInterval.symm_le_comm

lemma fit (A : Tube X T) [CompactSpace Z] [T2Space Z]
    {j : Z → T} (b : A.Base i) (c : A.flip.Base j) (ax : Fit X) (ay : Fit Y)
    (az : Fit Z) : Fit T := by
  intro M s cs
  obtain ⟨a,ha,ha',ea⟩ := tiny (b.prepare ay s cs) mid ((inner_iff _).mp mid_inner).1
  obtain ⟨u,hu,hu',eu⟩ := tiny (c.prepare az s cs) (unitInterval.symm a)
    (by rw [← unitInterval.symm_one,unitInterval.symm_lt_symm]; exact ha'.trans ((inner_iff _).mp mid_inner).2)
  let r := unitInterval.symm u
  have har : a < r := unitInterval.lt_symm_comm.mp hu'
  have hr : r < 1 := by
    change unitInterval.symm u < 1
    rw [← unitInterval.symm_zero,unitInterval.symm_lt_symm];exact hu
  let B := A.cut ha har hr
  obtain ⟨P₀,v₀,e₀,g₀,m₀,l₀⟩ := ea (B.cap false) (fun _ => norm_zero har _)
  obtain ⟨P₁,v₁,e₁,g₁,m₁,l₁⟩ := eu (B.cap true) (fun y => (norm_one har _).trans
    (A.right_cap u y))
  obtain ⟨Q,v,n,f,_⟩ := finishPair B ax s cs v₀ v₁ e₀ e₁ g₀ g₁ m₀ m₁ l₀ l₁
  exact ⟨Q,v,n,f⟩

lemma relative (A : Tube X T) (b : A.Base i) (ax : Fit X) (ay : Fit Y)
    (s : T → M) (cs : Continuous s) (hr : 0 < r) (hr' : r < 1)
    (g : {y // r ≤ A.t y} → R) (e : R → M) (gg : Good g)
    (me : Monotone e) (eq : ∀ y, e (g y) = s y) :
    ∃ (Q : Pos) (v : T → Q) (n : Q → M) (j : R ↪o Q),
      Fact s v n ∧ IsUpperSet (range j) ∧ (∀ x, n (j x) = e x) ∧
      (∀ y (h : r < A.t y), v y = j (g ⟨y,h.le⟩)) ∧
      ∀ y, v y ∈ range j → r < A.t y := by
  obtain ⟨a,ha,ha',ea⟩ := tiny (b.prepare ay s cs) r hr
  let B := A.cut ha ha' hr'
  obtain ⟨P₀,v₀,e₀,g₀,m₀,l₀⟩ := ea (B.cap false) (fun _ => norm_zero ha' _)
  let g' (y : B.cap true) := g ⟨y,(norm_one ha' _).mp y.2⟩
  have gg' : Good g' := by
    let E : B.cap true ≃ₜ {y // r ≤ A.t y} := Homeomorph.setCongr (A.cut_hi ha ha' hr')
    apply Good.source (gg.1.comp E.continuous) (i := E.symm)
    · exact ⟨E.symm.continuous,(⟨E,E.continuous⟩ : C(↥(B.cap true), {y // r ≤ A.t y})),by
        have he : (⟨_,E.symm.continuous⟩ : C(_, _)).comp (⟨E,E.continuous⟩ : C(↥(B.cap true), {y // r ≤ A.t y})) =
            ContinuousMap.id _ := ContinuousMap.ext E.symm_apply_apply
        rw [he]⟩
    · convert gg using 1
      exact funext fun y => congrArg g (E.apply_symm_apply y)
  have eq' (y : B.cap true) : e (g' y) = s y := eq _
  obtain ⟨Q,v,n,f,h⟩ := finishPair B ax s cs v₀ g' e₀ e g₀ gg' m₀ me l₀
    (fun y => (eq' y).le)
  obtain ⟨j,u,p,q,h⟩ := h eq'
  refine ⟨Q,v,n,j,f,u,p,fun y he => ?_,fun y hy => (A.cut_right ha ha' hr' y).mp (h y hy)⟩
  obtain ⟨k,hk⟩ := (A.cut_right ha ha' hr' y).mpr he
  exact q ⟨y,k⟩ hk
end Tube

-- Conical parametrization of a cell.
def Can (U : Set T) := IsCompact U ∧ Fit U
lemma fitOfCan (U : Set T) (eq : U = univ) (h : Can U) : Fit T := by
  subst U
  intro M s cs
  let i : T → (↥(univ : Set T)) := fun x => ⟨x,trivial⟩
  obtain ⟨P,v,m,hv,hm,e⟩ := h.2 _ _ (cs.comp continuous_subtype_val)
  refine ⟨P,v ∘ i,m,Good.source (hv.1.comp (continuous_id.subtype_mk _))
    (i := Subtype.val (p := fun x : T => x ∈ univ)) ?_ hv,hm,fun x => e (i x)⟩
  exact ⟨continuous_subtype_val,⟨i,continuous_id.subtype_mk _⟩,Homotopic.refl _⟩
lemma fitOne [Unique T] : Fit T := by
  intro M s _
  let Q := pos (Set Empty)
  let v : T → Q := fun _ => (∅ : Set Empty)
  have : Nonempty Q := ⟨(∅ : Set Empty)⟩
  have : Subsingleton Q := by change Subsingleton (Set Empty);infer_instance
  exact ⟨Q,v,fun _ => s default,good_contr continuous_const,monotone_const,
    fun x => congrArg _ (Subsingleton.elim _ _)⟩

def center (N : Type) : N → I := fun _ => mid
def ray (u : N → I) (t : I) : N → I := fun i => Icc.convexComb (u i) mid t
lemma ray_ct (N : Type) : Continuous fun p : (N → I) × I => ray p.1 p.2 :=
  by
    apply continuous_pi
    intro i
    have e : Continuous (fun p : (N → I) × I => (p.1 i,mid,p.2)) := by fun_prop
    exact comb_ct.comp e
@[simp] lemma ray_zero (u : N → I) : ray u 0 = u := by ext i;simp [ray]
@[simp] lemma ray_one (u : N → I) : ray u 1 = center N := by ext i;simp [ray,center]
def width [Fintype N] (x : N → I) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := Option N))
    (fun i => i.elim 0 (fun j => |2*(x j:ℝ)-1|))
section
variable [Fintype N]
lemma width_ct : Continuous (width (N := N)) := by
  apply Continuous.finset_sup'_apply
  rintro (_|i) _ <;> simp only [Option.elim] <;> fun_prop
lemma width_lo (x : N → I) : 0 ≤ width x :=
  Finset.le_sup' (fun i : Option N => i.elim (0:ℝ) (fun j => |2*(x j:ℝ)-1|))
    (Finset.mem_univ none)
lemma width_pt (x : N → I) (i : N) : |2*(x i:ℝ)-1| ≤ width x :=
  Finset.le_sup' (fun i : Option N => i.elim (0:ℝ) (fun j => |2*(x j:ℝ)-1|))
    (Finset.mem_univ (some i))
lemma width_hi (x : N → I) : width x ≤ 1 := by
  apply Finset.sup'_le
  rintro (_|i) _
  · exact zero_le_one
  change |2*(x i:ℝ)-1| ≤ 1
  rw [abs_le]
  constructor <;> linarith [(x i).2.1,(x i).2.2]
lemma width_bd (x : N → I) : width x = 1 ↔ x ∈ Bd N := by
  constructor
  · intro e
    obtain ⟨_|i,_,h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option N))
      (fun i => i.elim (0:ℝ) (fun j => |2*(x j:ℝ)-1|))
    · exact (one_ne_zero (e.symm.trans h)).elim
    have a : (1:ℝ) = |2*(x i:ℝ)-1| := e.symm.trans h
    refine ⟨i,?_⟩
    rcases le_total 0 (2*(x i:ℝ)-1) with hi|hi
    · rw [abs_of_nonneg hi] at a
      right; apply Subtype.ext; change (x i:ℝ) = 1;linarith
    rw [abs_of_nonpos hi] at a
    left;apply Subtype.ext;change (x i:ℝ) = 0;linarith
  rintro ⟨i,h⟩
  have e := width_pt x i
  apply le_antisymm (width_hi _)
  rcases h with h|h <;> norm_num [h] at e <;> exact e

lemma width_ray {u : N → I} (hu : u ∈ Bd N) (t : I) : width (ray u t) = 1-(t:ℝ) := by
  have e (i : N) : |2*(ray u t i:ℝ)-1| = (1-(t:ℝ))*|2*(u i:ℝ)-1| := by
    rw [← abs_of_nonneg (sub_nonneg.mpr t.2.2),← abs_mul]
    congr 1
    simp only [ray,Icc.coe_convexComb,mid]
    ring
  apply le_antisymm
  · apply Finset.sup'_le
    rintro (_|i) _
    · exact sub_nonneg.mpr t.2.2
    change |2*(ray u t i:ℝ)-1| ≤ _
    rw [e]
    exact mul_le_of_le_one_right (sub_nonneg.mpr t.2.2)
      ((width_pt _ _).trans (width_hi u))
  obtain ⟨i,h⟩ := hu
  apply le_trans _ (width_pt _ i)
  rw [e]
  rcases h with h|h <;> norm_num [h]
lemma ray_surj (x : N → I) (h : x ≠ center N) :
    ∃ (u : Bd N) (t : I), ray u t = x := by
  have e : 0 < width x := by
    by_contra! l
    apply h
    funext i;apply Subtype.ext
    change (x i:ℝ) = 1/2
    have p := (abs_le.mp ((width_pt x i).trans l))
    linarith
  let t : I := ⟨1-width x,sub_nonneg.mpr (width_hi _),by linarith⟩
  have p (j) : (2*(x j:ℝ)-1)/width x ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,le_div_iff₀ e,div_le_iff₀ e]
    have k := abs_le.mp (width_pt x j)
    constructor <;> linarith
  let u (i : N) : I := ⟨((2*(x i:ℝ)-1)/width x+1)/2,by
    have g := p i
    constructor <;> linarith [g.1,g.2]⟩
  have eq : ray u t = x := by
    funext i;apply Subtype.ext
    simp only [ray,Icc.coe_convexComb,t,u,mid]
    field_simp
    ring
  refine ⟨⟨u,(width_bd u).mp ?_⟩,t,eq⟩
  obtain ⟨_|i,_,he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option N))
    (fun i => i.elim (0:ℝ) (fun j => |2*(x j:ℝ)-1|))
  · exact (e.ne' he).elim
  apply le_antisymm (width_hi _)
  apply le_trans _ (width_pt _ i)
  change width x = |2*(x i:ℝ)-1| at he
  simp only [u]
  rw [show 2 * (((2*(x i:ℝ)-1)/width x+1)/2)-1 = (2*(x i:ℝ)-1)/width x by ring,
    abs_div,← he,abs_of_pos e,div_self e.ne']
end

lemma attach [T2Space T] [CompactSpace X] [T2Space X] [Finite N]
    {U : Set T} (hu : Can U) (ax : Fit X) (ab : Fit (X × ↥(Bd N)))
    (f : X × (N → I) → T) (cf : Continuous f)
    (fr : ∀ z, f z ∈ U ↔ z.2 ∈ Bd N)
    (inj : ∀ z w, z.2 ∉ Bd N → f z = f w → z = w) : Can (U ∪ range f) := by
  classical
  letI := Fintype.ofFinite N
  have : CompactSpace U := isCompact_iff_compactSpace.mp hu.1
  have : CompactSpace (Bd N) := isCompact_iff_compactSpace.mp (bdclosed _).isCompact
  let V := U ∪ range f
  refine ⟨hu.1.union (isCompact_range cf),?_⟩
  let Z := U ⊕ (X × (N → I))
  let i : U → V := fun x => ⟨x,Or.inl x.2⟩
  let j : X × (N → I) → V := fun x => ⟨f x,Or.inr ⟨x,rfl⟩⟩
  have cj : Continuous j := cf.subtype_mk _
  let p : Z → V := Sum.elim i j
  have cp : Continuous p := (continuous_subtype_val.subtype_mk _).sumElim (cf.subtype_mk _)
  have sur (y : V) : ∃ z, p z = y := by
    rcases y with ⟨y,h|⟨z,rfl⟩⟩
    · exact ⟨.inl ⟨y,h⟩,rfl⟩
    exact ⟨.inr z,rfl⟩
  let r (x : X × (N → I)) : I := ⟨1-width x.2,sub_nonneg.mpr (width_hi _),
    sub_le_self _ (width_lo _)⟩
  let q : Z → I := Sum.elim (fun _ => 0) r
  have cq : Continuous q := continuous_const.sumElim
    ((continuous_const.sub (width_ct.comp continuous_snd)).subtype_mk _)
  have rz (z) : r z = 0 ↔ f z ∈ U := by
    rw [fr,← width_bd]
    rw [Subtype.ext_iff]
    change 1 - width z.2 = (0:ℝ) ↔ _
    exact sub_eq_zero.trans eq_comm
  have same (x y) (h : p x = p y) : q x = q y := by
    rcases x with x|x <;> rcases y with y|y
    · rfl
    · exact ((rz y).mpr ((show f y = x from congrArg Subtype.val h.symm).symm ▸ x.2)).symm
    · exact (rz x).mpr ((show f x = y from congrArg Subtype.val h).symm ▸ y.2)
    have h' : f x = f y := congrArg Subtype.val h
    by_cases a : f x ∈ U
    · exact ((rz x).mpr a).trans ((rz y).mpr (h' ▸ a)).symm
    exact congrArg r (inj x y (mt (fr x).mpr a) h')
  obtain ⟨t,et⟩ := descend p q cp cq sur same
  have ti (x) : t (i x) = 0 := et (.inl x)
  have tj (z) : t (j z) = r z := et (.inr z)
  let u (z : (X × ↥(Bd N)) × I) := j (z.1.1,ray z.1.2 z.2)
  have cu : Continuous u := cj.comp
    (continuous_fst.fst.prodMk ((ray_ct N).comp
      ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)))
  have time (z) : t (u z) = z.2 := by
    unfold u
    rw [tj]
    apply Subtype.ext
    change 1 - width _ = _
    rw [width_ray z.1.2.2]
    ring
  have nc : center N ∉ Bd N := by
    rintro ⟨i,h|h⟩
    · exact mid_inner false h
    exact mid_inner true h
  have wc : width (center N) = 0 := by
    apply le_antisymm _ (width_lo _)
    apply Finset.sup'_le
    rintro (_|i) _ <;> norm_num [center,mid]
  let c (x : X) := j (x,center N)
  have tc (x) : t (c x) = 1 := by
    unfold c;rw [tj];apply Subtype.ext
    change 1 - width (center N) = 1
    rw [wc,sub_zero]
  have cv (y : V) (h : t y ≠ 0) : ∃ z, j z = y := by
    obtain ⟨x,rfl⟩ := sur y
    rcases x with x|x
    · exact (h (ti x)).elim
    exact ⟨x,rfl⟩
  have ray_eq (x : Bd N) (a) (ha : 0 < a) : ray x a ∉ Bd N := by
    rw [← width_bd,width_ray x.2]
    linarith [show (0:ℝ) < a from ha]
  have iu : ∀ z w, inner z.2 → u z = u w → z = w := by
    intro z w h e
    have ee : z.2 = w.2 := (time z).symm.trans ((congrArg t e).trans (time w))
    have h' := (inner_iff _).mp h
    obtain ⟨hx,he⟩ := Prod.mk.inj (inj _ _ (ray_eq z.1.2 _ h'.1) (congrArg Subtype.val e))
    refine Prod.ext (Prod.ext hx (Subtype.ext ?_)) ee
    funext k
    apply Subtype.ext
    have hr := congrArg Subtype.val (congrFun he k)
    change (ray z.1.2 z.2 k:ℝ) = (ray w.1.2 w.2 k:ℝ) at hr
    simp only [ray,Icc.coe_convexComb,← ee] at hr
    exact mul_left_cancel₀ (sub_pos.mpr (show (z.2:ℝ) < 1 from h'.2)).ne'
      (add_right_cancel hr)
  have co (y : V) (h : inner (t y)) : y ∈ range u := by
    obtain ⟨⟨x,w⟩,rfl⟩ := cv _ (h false)
    by_cases a : w = center N
    · subst w;exact (h true (tc x)).elim
    obtain ⟨z,b,rfl⟩ := ray_surj w a
    exact ⟨((x,z),b),rfl⟩
  let A : Tube (X × ↥(Bd N)) V := ⟨u,cu,t,t.continuous,time,iu,co⟩
  have ai : A.Base i := by
    refine ⟨continuous_subtype_val.subtype_mk _,
      fun _ _ h => Subtype.ext (congrArg (fun a : V => a.val) h),ti,?_⟩
    intro y h
    obtain ⟨z,rfl⟩ := sur y
    rcases z with z|z
    · exact ⟨z,rfl⟩
    exact ⟨⟨_,(rz z).mp ((tj z).symm.trans h)⟩,rfl⟩
  have ac : A.flip.Base c := by
    refine ⟨cj.comp (continuous_id.prodMk continuous_const),?_,?_,?_⟩
    · intro x y h
      exact (Prod.mk.inj (inj (x,center N) (y,center N) nc (congrArg Subtype.val h))).1
    · intro x;change unitInterval.symm (t (c x)) = 0;rw [tc];simp
    · intro y h
      have e : t y = 1 := (rev_rev true (t y)).symm.trans
        ((congrArg (rev true) h).trans (rev_zero true))
      obtain ⟨⟨x,w⟩,rfl⟩ := cv y (e.trans_ne one_ne_zero)
      refine ⟨x,?_⟩
      by_cases a : w = center N
      · rw [a]
      obtain ⟨z,s,rfl⟩ := ray_surj w a
      have es : s = 1 := (time ((x,z),s)).symm.trans e
      rw [es,ray_one]
  exact A.fit ai ac ab hu.2 ax

-- Finite attachments, products with cube faces, and finite CW complexes.
def Before (d : N → ℕ) (U : N → Set T) (a : N) := {x | ∃ b, d b < d a ∧ x ∈ U b}
lemma can_family [Finite N] (d : N → ℕ) (U : N → Set T)
    (cov : ∀ x, ∃ a, x ∈ U a) (dis : ∀ x a b, x ∈ U a → x ∈ U b → a = b)
    (step : ∀ a V, Can V → Before d U a ⊆ V → Disjoint V (U a) → Can (V ∪ U a)) :
    CompactSpace T ∧ Fit T := by
  classical
  let V (S : Set N) := {x | ∃ a ∈ S, x ∈ U a}
  have aux (k : ℕ) (S : Set N) (h : S.ncard ≤ k)
      (l : ∀ a ∈ S, ∀ b, d b < d a → b ∈ S) : Can (V S) := by
    induction k generalizing S with
    | zero =>
      have es : S = ∅ := by
        by_contra e
        have hpos := Set.ncard_pos (s := S) |>.mpr (Set.nonempty_iff_ne_empty.mpr e)
        omega
      rw [es,show V ∅ = ∅ from by ext;simp [V]]
      exact ⟨isCompact_empty,fitEmpty⟩
    | succ k ih =>
      by_cases e : S.Nonempty
      · obtain ⟨a,ha,m⟩ := Set.Finite.exists_maximalFor d S (Set.toFinite _) e
        have hi : (S \ {a}).ncard ≤ k := by
          have e := Set.ncard_lt_ncard (show S \ {a} ⊂ S from
            ⟨sdiff_subset,fun c => (c ha).2 rfl⟩)
          omega
        have hz : V S = V (S \ {a}) ∪ U a := by
          ext x
          constructor
          · rintro ⟨b,hb,hx⟩
            by_cases eq : b = a
            · exact Or.inr (eq ▸ hx)
            exact Or.inl ⟨b,⟨hb,eq⟩,hx⟩
          rintro (⟨b,hb,hx⟩|hx)
          · exact ⟨b,hb.1,hx⟩
          exact ⟨a,ha,hx⟩
        rw [hz]
        apply step
        · apply ih _ hi
          intro b hb c hcb
          refine ⟨l b hb.1 c hcb,?_⟩
          rintro rfl
          exact hcb.not_ge (m hb.1 hcb.le)
        · rintro x ⟨b,hb,hx⟩
          exact ⟨b,⟨l a ha b hb,fun e => hb.ne (congrArg d e)⟩,hx⟩
        rw [disjoint_left]
        rintro x ⟨b,hb,e⟩ ha'
        exact hb.2 (dis x b a e ha')
      exact ih S (by rw [not_nonempty_iff_eq_empty.mp e];simp) l
  have fin := aux _ univ le_rfl (fun _ _ _ _ => trivial)
  have e : V univ = univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨a,h⟩ := cov x
    exact ⟨a,trivial,h⟩
  exact ⟨isCompact_univ_iff.mp (e ▸ fin.1),fitOfCan _ e fin⟩

lemma can_attach [T2Space T] [CompactSpace X] [T2Space X] [Finite N]
    {V U : Set T} (hv : Can V) (dis : Disjoint V U)
    (ax : Fit X) (ab : Fit (X × ↥(Bd N)))
    (f : X × (N → I) → T) (cf : Continuous f)
    (bd : ∀ z, z.2 ∈ Bd N → f z ∈ V)
    (inside : ∀ z, z.2 ∉ Bd N → f z ∈ U)
    (cov : ∀ x ∈ U, x ∈ range f)
    (inj : ∀ z w, z.2 ∉ Bd N → w.2 ∉ Bd N → f z = f w → z = w) :
    Can (V ∪ U) := by
  have fr (z) : f z ∈ V ↔ z.2 ∈ Bd N :=
    ⟨fun h => by_contra fun k => disjoint_left.mp dis h (inside _ k),bd z⟩
  have eq : V ∪ U = V ∪ range f := by
    apply le_antisymm (union_subset_union_right _ (fun _ h => cov _ h))
    refine union_subset subset_union_left ?_
    rintro _ ⟨x,rfl⟩
    by_cases h : x.2 ∈ Bd N
    · exact Or.inl (bd x h)
    exact Or.inr (inside x h)
  rw [eq]
  apply attach hv ax ab f cf fr
  intro z w hz e
  exact inj _ _ hz (fun hw => hz ((fr z).mp (e.symm ▸ bd w hw))) e

abbrev Face (N : Type) := N → Option Bool
def face (t : N → I) : Face N := fun i =>
  if t i = 0 then some false else if t i = 1 then some true else none
def free (a : Face N) : Set N := {i | a i = none}
lemma face_zero (t : N → I) (i : N) : face t i = some false ↔ t i = 0 := by
  unfold face;split <;> simp_all
lemma face_one (t : N → I) (i : N) : face t i = some true ↔ t i = 1 := by
  unfold face;split <;> simp_all
lemma face_free (t : N → I) (i : N) : i ∈ free (face t) ↔ t i ≠ 0 ∧ t i ≠ 1 := by
  change face t i = none ↔ _
  unfold face
  split_ifs <;> simp_all
def pad (a : Face N) (v : free a → I) : N → I := fun i =>
  if h : a i = none then v ⟨i,h⟩ else (a i).elim 0 tip
@[simp] lemma pad_free (a : Face N) (v : free a → I) (i : free a) :
    pad a v i.val = v i := dif_pos i.2
lemma pad_inj (a : Face N) : Function.Injective (pad a) := by
  intro x y e
  funext i
  exact (pad_free a x i).symm.trans ((congrFun e _).trans (pad_free _ y i))
lemma pad_ct (a : Face N) : Continuous (pad a) := by
  apply continuous_pi
  intro i
  by_cases e : a i = none
  · simpa only [pad,e,dif_pos] using
      (continuous_apply (⟨i,e⟩ : free a) : Continuous fun v : free a → I => v ⟨i,e⟩)
  simp only [pad,dif_neg e]; exact continuous_const
lemma pad_face (t : N → I) (a : Face N) (e : face t = a) :
    pad a (fun i => t i) = t := by
  funext i
  by_cases h : a i = none
  · exact pad_free _ (fun j => t j) ⟨i,h⟩
  rw [pad,dif_neg h]
  cases ha : a i with
  | none => contradiction
  | some b =>
    have he := (congrFun e i).trans ha
    cases b
    · exact ((face_zero _ _).mp he).symm
    exact ((face_one _ _).mp he).symm
lemma face_fixed (a : Face N) (v : free a → I) (i : N) (hi : a i ≠ none) :
    face (pad a v) i = a i := by
  cases ha : a i with
  | none => contradiction
  | some b =>
    cases b
    · rw [face_zero,pad,dif_neg hi,ha];rfl
    · rw [face_one,pad,dif_neg hi,ha];rfl
lemma face_interior (a : Face N) (v : free a → I) (h : v ∉ Bd _) :
    face (pad a v) = a := by
  funext i
  by_cases e : a i = none
  · rw [e]
    apply (face_free _ _).mpr
    rw [pad_free a v ⟨i,e⟩]
    exact ⟨fun k => h ⟨⟨i,e⟩,Or.inl k⟩,fun k => h ⟨⟨i,e⟩,Or.inr k⟩⟩
  exact face_fixed _ _ _ e
lemma face_bd [Finite N] (a : Face N) (v : free a → I) (h : v ∈ Bd _) :
    (free (face (pad a v))).ncard < (free a).ncard := by
  refine ncard_lt_ncard ?_
  constructor
  · intro i hi
    by_contra k
    exact k ((face_fixed a v i k).symm.trans hi)
  · obtain ⟨i,hi⟩ := h
    intro e
    have ht := (face_free (pad a v) i).mp (e i.2)
    rw [pad_free] at ht
    exact hi.elim ht.1 ht.2

def Param (T : Type) [TopologicalSpace T] (c : T → N → I) (a : Face N) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (f : Y × (free a → I) → T),
    Fit Y ∧ Continuous f ∧ Function.Injective f ∧
    (∀ z, c (f z) = pad a z.2) ∧ (∀ x, face (c x) = a → x ∈ range f)

def BoundFit (k : ℕ) := ∀ (X N : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Finite N], Fit X → Nat.card N < k → Fit (X × ↥(Bd N))

lemma fit_profiles [Finite N] [T2Space T] (c : T → N → I) (W : Set (Face N))
    (cov : ∀ x, face (c x) ∈ W) (pr : ∀ a ∈ W, Param T c a)
    {k : ℕ} (bf : BoundFit k) (dim : ∀ a ∈ W, (free a).ncard < k) :
    CompactSpace T ∧ Fit T := by
  classical
  let d (a : W) := (free a.val).ncard
  let U (a : W) := {x | face (c x) = a.val}
  apply can_family d U (fun x => ⟨⟨_,cov x⟩,rfl⟩)
    (fun x a b ha hb => Subtype.ext ((Eq.symm ha).trans hb))
  intro a V hv prev dis
  obtain ⟨Y,_,_,_,f,ay,cf,inj,eq,h⟩ := pr _ a.2
  have hh := bf Y (free a.val) ay (by rw [Nat.card_coe_set_eq];exact dim _ a.2)
  apply can_attach hv dis ay hh f cf
  · intro z hz
    apply prev
    refine ⟨⟨_,cov (f z)⟩,?_,rfl⟩
    change (free (face (c (f z)))).ncard < _
    rw [eq];exact face_bd _ _ hz
  · intro z hz
    change face (c (f z)) = _
    rw [eq];exact face_interior _ _ hz
  · exact h
  exact fun z w _ _ e => inj e

lemma boundFit (k : ℕ) : BoundFit k := by
  induction k with
  | zero => intro X N _ _ _ _ _ hl;omega
  | succ k ih =>
    intro X N _ _ _ _ ax hl
    let W := {a : Face N | ∃ i, a i ≠ none}
    let c (x : X × ↥(Bd N)) := x.2.val
    have hc (x) : face (c x) ∈ W := by
      obtain ⟨i,h⟩ := x.2.2
      exact ⟨i,fun e => h.elim ((face_free _ _ |>.mp e).1) ((face_free _ _ |>.mp e).2)⟩
    have hdim (a) (ha : a ∈ W) : (free a).ncard < k := by
      obtain ⟨i,e⟩ := ha
      have eq : free a ⊂ univ := ⟨subset_univ _,fun h => e (h (mem_univ _))⟩
      have ht := ncard_lt_ncard eq
      rw [ncard_univ] at ht
      omega
    suffices h : ∀ a ∈ W, Param (X × ↥(Bd N)) c a from
      (fit_profiles c W hc h ih hdim).2
    intro a ha
    obtain ⟨i,hi⟩ := ha
    have hp (v) : pad a v ∈ Bd N := by
      refine ⟨i,?_⟩
      rw [pad,dif_neg hi]
      cases e : a i with
      | none => contradiction
      | some b => cases b;exact Or.inl rfl;exact Or.inr rfl
    let f (z : X × (free a → I)) : X × ↥(Bd N) := (z.1,⟨pad a z.2,hp _⟩)
    refine ⟨X,inferInstance,inferInstance,inferInstance,f,ax,continuous_fst.prodMk
      (((pad_ct a).comp continuous_snd).subtype_mk _),?_,fun _ => rfl,?_⟩
    · intro z w e
      exact Prod.ext (congrArg (fun x : X × ↥(Bd N) => x.1) e) (pad_inj _ (congrArg
        (fun x : X × ↥(Bd N) => x.2.val) e))
    intro x e
    exact ⟨(x.1,fun i => x.2.val i),Prod.ext rfl (Subtype.ext (pad_face _ _ e))⟩
lemma fit_profiles' [Finite N] [T2Space T] (c : T → N → I) (W : Set (Face N))
    (cov : ∀ x, face (c x) ∈ W) (pr : ∀ a ∈ W, Param T c a) :
    CompactSpace T ∧ Fit T :=
  fit_profiles c W cov pr (boundFit (Nat.card N + 1))
    (fun a _ => Nat.lt_succ_of_le (ncard_le_card _))

open Metric in
lemma cwFit (T : Type) [TopologicalSpace T] [T2Space T]
    [Topology.CWComplex (univ : Set T)] [Topology.CWComplex.Finite (univ : Set T)] :
    CompactSpace T ∧ Fit T := by
  classical
  let C := (univ : Set T)
  have fin : Finite (Σ n, Topology.RelCWComplex.cell C n) :=
    Topology.RelCWComplex.finite_cells_of_finite (C := C)
  let U (a : Σ n, Topology.RelCWComplex.cell C n) :=
    Topology.RelCWComplex.openCell a.1 a.2
  apply can_family Sigma.fst U
  · intro x
    have h : x ∈ C := trivial
    rw [← Topology.CWComplex.iUnion_openCell_eq_complex (C := C)] at h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    exact ⟨⟨n,i⟩,hi⟩
  · intro x a b ha hb
    exact Topology.RelCWComplex.eq_of_not_disjoint_openCell (fun h => disjoint_left.mp h ha hb)
  rintro ⟨n,i⟩ V hv prev dis
  let z (t : Fin n → I) := fun j => 2*(t j:ℝ)-1
  have eq (t) : dist (z t) 0 = width t := by
    rw [dist_zero_right]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (width_lo t)).mpr fun j => by
        rw [Real.norm_eq_abs]; exact width_pt t j
    · apply Finset.sup'_le
      rintro (_|j) _
      · exact norm_nonneg _
      exact (show |z t j| ≤ ‖z t‖ by rw [← Real.norm_eq_abs];exact norm_le_pi_norm _ j)
  have inside (t) (ht : t ∉ Bd _) : z t ∈ ball 0 1 :=
    mem_ball.mpr ((eq t).trans_lt (lt_of_le_of_ne (width_hi t) (mt (width_bd t).mp ht)))
  let g := Topology.RelCWComplex.map n i
  let f : Unit × (Fin n → I) → T := fun p => g (z p.2)
  have cf : Continuous f :=
    (Topology.RelCWComplex.continuousOn n i).comp_continuous
      (show Continuous (fun p : Unit × (Fin n → I) => z p.2) from by unfold z;fun_prop)
      (fun p => mem_closedBall.mpr ((eq p.2).le.trans (width_hi _)))
  apply can_attach hv dis fitOne (boundFit (Nat.card (Fin n) + 1) Unit (Fin n)
    fitOne (Nat.lt_succ_self _)) f cf
  · intro t ht
    obtain ⟨idx,hI⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell n i
    have h := hI (show f t ∈ Topology.RelCWComplex.cellFrontier n i from
      ⟨z t.2,mem_sphere.mpr ((eq _).trans ((width_bd _).mpr ht)),rfl⟩)
    simp only [mem_iUnion] at h
    obtain ⟨m,hm,k,_,h⟩ := h
    exact prev ⟨⟨m,k⟩,hm,h⟩
  · exact fun t ht => ⟨z t.2,inside _ ht,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    have wm (j) : |w j| ≤ 1 :=
      (abs_le.mpr (by
        have h : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm _ j
        rw [Real.norm_eq_abs] at h
        rw [mem_ball,dist_zero_right] at hw
        exact abs_le.mp (h.trans hw.le)))
    let t (j : Fin n) : I := ⟨(w j + 1)/2,by
      have k := abs_le.mp (wm j)
      constructor <;> linarith⟩
    exact ⟨((),t),congrArg g (show z t = w from funext fun j => by simp only [z,t];ring)⟩
  · intro a b ha hb h
    have ga : z a.2 ∈ g.source := by rw [Topology.RelCWComplex.source_eq];exact inside _ ha
    have gb : z b.2 ∈ g.source := by rw [Topology.RelCWComplex.source_eq];exact inside _ hb
    have eg := g.injOn ga gb h
    refine Prod.ext (Subsingleton.elim _ _) (funext fun j => Subtype.ext ?_)
    have e := congrFun eg j
    simp only [z] at e
    linarith

-- Ordinal quotients and simultaneous degeneracies.
abbrev Arr (n m : ℕ) := Fin (n+1) →o Fin (m+1)
structure Pull (Y : ℕ → Type) where
  run : ∀ {n m}, Arr n m → Y m → Y n
  ident : ∀ {n} (x : Y n), run OrderHom.id x = x
  comp : ∀ {n m k} (f : Arr n m) (g : Arr m k) x, run f (run g x) = run (g.comp f) x
variable {n m k : ℕ}
@[simp] lemma app_comp (g : Arr m k) (f : Arr n m) (i) : (g.comp f) i = g (f i) := rfl
def foldAt (i : Fin n) : Arr n n where
  toFun := fun x => if x = i.succ then i.castSucc else x
  monotone' := by
    intro a b h
    dsimp only
    split_ifs <;> ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)
def Lost (f : Arr n m) (i : Fin n) := f i.castSucc = f i.succ
def crosses (a b : Fin (n+1)) (i : Fin n) := a ≤ i.castSucc ∧ i.succ ≤ b
lemma foldAt_fix {i : Fin n} {x : Fin (n+1)} (h : x ≠ i.succ) : foldAt i x = x :=
  if_neg h
@[simp] lemma foldAt_succ (i : Fin n) : foldAt i i.succ = i.castSucc := if_pos rfl
lemma lost_iff (f : Arr n m) (i : Fin n) :
    Lost f i ↔ f.comp (foldAt i) = f := by
  constructor
  · intro h
    apply DFunLike.ext; intro x
    by_cases e : x = i.succ
    · subst x
      rw [app_comp,foldAt_succ]
      exact h
    rw [app_comp,foldAt_fix e]
  · intro h
    have a := DFunLike.congr_fun h i.succ
    rw [app_comp,foldAt_succ] at a
    exact a
lemma lost_interval (f : Arr n m) {a b : Fin (n+1)} (h : a ≤ b) :
    f a = f b ↔ ∀ i, crosses a b i → Lost f i := by
  constructor
  · intro e i hi
    exact le_antisymm (f.monotone (by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega))) ((f.monotone hi.2).trans
      (e.ge.trans (f.monotone hi.1)))
  intro e
  induction b using Fin.induction with
  | zero => rw [show a = 0 by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)]
  | succ b ih =>
    by_cases hb : a ≤ b.castSucc
    · exact (ih hb (fun i hi => e i ⟨hi.1,hi.2.trans (by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega))⟩)).trans
        (e b ⟨hb,le_rfl⟩)
    rw [show a = b.succ by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)]

lemma lost_inj (f : Arr n m) :
    Function.Injective f ↔ ∀ i, ¬ Lost f i := by
  constructor
  · intro h i e
    have a := @h i.castSucc i.succ e
    ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)
  intro h
  exact (Fin.strictMono_iff_lt_succ.mpr fun i =>
    lt_of_le_of_ne (f.monotone (by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega))) (h i)).injective

lemma lost_pull {f : Arr n m} {i : Fin n} {g : Arr m k} (h : Lost f i) :
    Lost (g.comp f) i := congrArg g h

lemma section_arr {f : Arr n m} (h : Surjective f) :
    ∃ g : Arr m n, f.comp g = OrderHom.id := by
  choose g e using h
  have mg : Monotone g := by
    intro x y l
    by_contra! a
    have eq := f.monotone a.le
    rw [e,e] at eq
    exact a.ne (congrArg g (le_antisymm eq l))
  exact ⟨⟨g,mg⟩,DFunLike.ext _ _ e⟩

def IsCollapse (S : Set (Fin n)) (f : Arr n n) :=
  (∀ j, Lost f j ↔ j ∈ S) ∧
  (∀ (m) (g : Arr n m), (∀ i ∈ S, Lost g i) → g.comp f = g) ∧
  (∀ (Y : ℕ → Type) (D : Pull Y) (x : Y n),
    (∀ i ∈ S, D.run (foldAt i) x = x) → D.run f x = x)
lemma collapse_exists (S : Set (Fin n)) : ∃ f, IsCollapse S f := by
  have aux (k) (U : Set (Fin n)) (hk : U.ncard ≤ k) :
      ∃ f, IsCollapse U f ∧ (∀ i ∉ U, f i.succ = i.succ) ∧ ∀ x, f x ≤ x := by
    induction k generalizing U with
    | zero =>
      have e : U = ∅ := by
        by_contra ne
        have := Set.ncard_pos (s := U) |>.mpr (Set.nonempty_iff_ne_empty.mpr ne)
        ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)
      subst U
      exact ⟨OrderHom.id,⟨fun j => iff_of_false
        ((lost_inj _).mp injective_id j) (notMem_empty _),
        fun m g _ => rfl,fun Y D x _ => D.ident x⟩,fun _ _ => rfl,fun _ => le_rfl⟩
    | succ k ih =>
      by_cases h : U.Nonempty
      · obtain ⟨i,hi,hm⟩ := (Set.toFinite U).exists_maximal h
        have l : (U \ {i}).ncard ≤ k := by
          have := ncard_lt_ncard (show U \ {i} ⊂ U from ⟨sdiff_subset,fun c => (c hi).2 rfl⟩)
          ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)
        obtain ⟨f,⟨ef,af,bf⟩,fix,le⟩ := ih _ l
        have fix' (j) (hj : j ∉ U) : (f.comp (foldAt i)) j.succ = j.succ := by
          rw [app_comp,foldAt_fix (by intro e;exact hj ((Fin.succ_injective _ e).symm ▸ hi))]
          exact fix j (fun e => hj e.1)
        have le' (x) : (f.comp (foldAt i)) x ≤ x := by
          apply (le _).trans
          change (if x = i.succ then i.castSucc else x) ≤ x
          split <;> ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)
        refine ⟨f.comp (foldAt i),⟨?_,?_,?_⟩,fix',le'⟩
        · intro j
          by_cases hj : j ∈ U
          · refine iff_of_true ?_ hj
            by_cases e : j = i
            · subst j
              simp only [Lost,app_comp,foldAt_succ,foldAt_fix (show i.castSucc ≠ i.succ by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega))]
            have lt : j < i := lt_of_not_ge (fun h => e (le_antisymm (hm hj h) h))
            rw [Lost,app_comp,app_comp,
              foldAt_fix (show j.castSucc ≠ i.succ by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)),
              foldAt_fix (show j.succ ≠ i.succ by ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega))]
            exact (ef j).mpr ⟨hj,e⟩
          exact iff_of_false (fun e => by
            have h := le' j.castSucc
            unfold Lost at e
            rw [e,fix' j hj] at h
            ((try simp only [Ne,Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); omega)) hj
        · intro m g e
          change (g.comp f).comp (foldAt i) = g
          rw [af m g (fun j hj => e j hj.1)]
          exact (lost_iff g i).mp (e _ hi)
        · intro Y D x h
          rw [← D.comp,bf Y D x (fun j hj => h j hj.1)]
          exact h _ hi
      have e : U = ∅ := not_nonempty_iff_eq_empty.mp h
      exact ih U (by rw [e];simp)
  obtain ⟨f,h,_⟩ := aux _ S le_rfl
  exact ⟨f,h⟩

lemma quotient_exists (S : Set (Fin n)) :
    ∃ m, ∃ p : Arr n m, Surjective p ∧ (∀ i, Lost p i ↔ i ∈ S) ∧
      (S.Nonempty → m < n) := by
  classical
  obtain ⟨f,h,_⟩ := collapse_exists S
  let E := ↥(range f)
  have : Nonempty E := ⟨⟨f 0,⟨0,rfl⟩⟩⟩
  letI := Fintype.ofFinite E
  let m := Fintype.card E - 1
  have e : Fintype.card E = m + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let u := Fintype.orderIsoFinOfCardEq E e
  let v (x : Fin (n+1)) : E := ⟨f x,⟨x,rfl⟩⟩
  let p : Arr n m := ⟨u.symm ∘ v,u.symm.monotone.comp (fun _ _ h => f.monotone h)⟩
  have sp : Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := (u y).2
    exact ⟨x,u.symm_apply_eq.mpr (Subtype.ext hx)⟩
  have lp (i) : Lost p i ↔ i ∈ S := by
    rw [← h i]
    exact ⟨fun z => congrArg Subtype.val (u.symm.injective z),fun z =>
      congrArg u.symm (show v i.castSucc = v i.succ from Subtype.ext z)⟩
  refine ⟨m,p,sp,lp,fun ⟨i,hi⟩ => ?_⟩
  have hn : ¬ Function.Injective p := fun z => (lost_inj _).mp z i ((lp i).mpr hi)
  have hc := Fintype.card_lt_of_surjective_not_injective p sp hn
  simpa using hc

namespace Pull
variable {Y : ℕ → Type} (D : Pull Y)
def deg (x : Y n) (i : Fin n) := D.run (foldAt i) x = x
lemma deg_run (p : Arr n m) (x : Y m) {i : Fin n} (h : Lost p i) :
    D.deg (D.run p x) i := by
  rw [deg,D.comp,(lost_iff p i).mp h]
lemma insensitive (x : Y n) (p q : Arr m n)
    (h : ∀ i, ∀ j, crosses (p i) (q i) j → D.deg x j)
    (l : ∀ i, p i ≤ q i) : D.run p x = D.run q x := by
  obtain ⟨f,hf,_,e⟩ := collapse_exists {i | D.deg x i}
  have cf : f.comp p = f.comp q :=
    DFunLike.ext _ _ fun i => (lost_interval f (l i)).mpr fun j hj => (hf _).mpr (h i j hj)
  calc
    D.run p x = D.run p (D.run f x) := congrArg _ (e Y D x (fun _ a => a)).symm
    _ = D.run q x := by rw [D.comp,cf,← D.comp,e Y D x (fun _ a => a)]

lemma fixed (x : Y n) (p : Arr n m) (q : Arr m n) (eq : p.comp q = OrderHom.id)
    (h : ∀ i, Lost p i → D.deg x i) : D.run p (D.run q x) = x := by
  obtain ⟨f,hf,_,e⟩ := collapse_exists {i | Lost p i}
  have cp (a b) (he : p a = p b) : f a = f b := by
    rcases le_total a b with l|l
    · exact (lost_interval f l).mpr fun i hi => (hf _).mpr ((lost_interval p l).mp he i hi)
    exact ((lost_interval f l).mpr fun i hi => (hf _).mpr ((lost_interval p l).mp he.symm i hi)).symm
  have cf : f.comp (q.comp p) = f := DFunLike.ext _ _ fun i =>
    cp _ _ (DFunLike.congr_fun eq (p i))
  rw [D.comp,← e Y D x h,D.comp,cf]
end Pull
def edgeTest (i : Fin n) : Arr n 1 where
  toFun := fun j => if j ≤ i.castSucc then 0 else 1
  monotone' := by
    intro a b h
    dsimp only
    split_ifs <;> first | decide | omega

lemma cross_iff {a b : Fin (n+1)} (h : a ≤ b) (j : Fin n) :
    crosses a b j ↔ edgeTest j a ≠ edgeTest j b := by
  rw [crosses]
  change _ ↔ (if a ≤ j.castSucc then (0:Fin 2) else 1) ≠ (if b ≤ j.castSucc then 0 else 1)
  have e : j.succ ≤ b ↔ ¬ b ≤ j.castSucc := by
    simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc];omega
  rw [e]
  by_cases k : b ≤ j.castSucc
  · simp [k,h.trans k]
  by_cases a0 : a ≤ j.castSucc <;> simp [k,a0]
lemma lt_next (i : Fin n) : i.castSucc < i.succ := Fin.castSucc_lt_succ

lemma cross_comp {a b : Fin (n+1)} (h : a ≤ b) (p : Arr n m) (j : Fin m) :
    crosses (p a) (p b) j ↔
      ∃ i, crosses a b i ∧ crosses (p i.castSucc) (p i.succ) j := by
  rw [cross_iff (p.monotone h)]
  change ¬((edgeTest j).comp p) a = ((edgeTest j).comp p) b ↔ _
  rw [lost_interval _ h]
  push Not
  simp_rw [cross_iff (p.monotone (lt_next _).le)]
  rfl

lemma cross_unique (p : Arr n m) {i k : Fin n} {j : Fin m}
    (h : crosses (p i.castSucc) (p i.succ) j) (g : crosses (p k.castSucc) (p k.succ) j) :
    i = k := by
  rcases lt_trichotomy i k with e|e|e
  · have a : i.succ ≤ k.castSucc := by
      simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *;omega
    exact ((lt_next j).not_ge (h.2.trans ((p.monotone a).trans g.1))).elim
  · exact e
  · have a : k.succ ≤ i.castSucc := by
      simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *;omega
    exact ((lt_next j).not_ge (g.2.trans ((p.monotone a).trans h.1))).elim

lemma surj_step {p : Arr n m} (sp : Surjective p) {i : Fin n} (hi : ¬ Lost p i) :
    ∃ j : Fin m, p i.castSucc = j.castSucc ∧ p i.succ = j.succ := by
  have e := lt_of_le_of_ne (p.monotone (lt_next i).le) hi
  have l : (p i.castSucc).val < m := by simp only [Fin.lt_def] at e;omega
  let j : Fin m := ⟨_,l⟩
  refine ⟨j,rfl,?_⟩
  obtain ⟨z,hz⟩ := sp j.succ
  have h : i.succ ≤ z := by
    by_contra! a
    have b : z ≤ i.castSucc := by
      simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *;omega
    exact (lt_next j).not_ge (hz.ge.trans (p.monotone b))
  exact le_antisymm ((p.monotone h).trans hz.le) (by
    change j.castSucc < _ at e
    simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *;omega)
lemma cross_self {i j : Fin m} : crosses i.castSucc i.succ j ↔ j = i := by
  simp only [crosses,Fin.ext_iff,Fin.le_def,Fin.val_succ,Fin.val_castSucc];omega

namespace Pull
variable {Y : ℕ → Type} (D : Pull Y)
lemma deg_range (p : Arr n m) (sp : Surjective p) (x : Y n) :
    x ∈ range (D.run p) ↔ ∀ i, Lost p i → D.deg x i := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact D.deg_run p x hi
  intro h
  obtain ⟨q,e⟩ := section_arr sp
  exact ⟨_,D.fixed x p q e h⟩

lemma deg_apply (p : Arr n m) (x : Y m) (i : Fin n)
    (h : ∀ j, crosses (p i.castSucc) (p i.succ) j → D.deg x j) :
    D.deg (D.run p x) i := by
  rw [deg,D.comp]
  apply D.insensitive
  · intro a j hj
    rw [app_comp] at hj
    by_cases e : a = i.succ
    · subst a
      rw [foldAt_succ] at hj
      exact h _ hj
    rw [foldAt_fix e] at hj
    exact ((lt_next j).not_ge (hj.2.trans hj.1)).elim
  intro a
  apply p.monotone
  by_cases e : a = i.succ
  · subst a;rw [foldAt_succ]; exact (lt_next _).le
  rw [foldAt_fix e]

lemma deg_step {p : Arr n m} (sp : Surjective p) {i : Fin n} {j : Fin m}
    (l : p i.castSucc = j.castSucc) (r : p i.succ = j.succ) (x : Y m) :
    D.deg (D.run p x) i ↔ D.deg x j := by
  constructor
  · intro h
    obtain ⟨q,eq⟩ := section_arr sp
    have e : D.run q (D.run p x) = x := by rw [D.comp,eq,D.ident]
    rw [← e]
    apply D.deg_apply
    intro k hk
    by_cases a : Lost p k
    · exact D.deg_run _ _ a
    obtain ⟨u,hu,gu⟩ := surj_step sp a
    have c : crosses (p (q j.castSucc)) (p (q j.succ)) u :=
      (cross_comp (q.monotone (lt_next _).le) p _).mpr
        ⟨k,hk,by rw [hu,gu]; exact cross_self.mpr rfl⟩
    change crosses ((p.comp q) _) ((p.comp q) _) u at c
    rw [eq] at c
    have eu := cross_self.mp c
    subst u
    have ek : k = i := cross_unique p (j := j) (by rw [hu,gu]; exact cross_self.mpr rfl)
      (by rw [l,r];exact cross_self.mpr rfl)
    exact ek.symm ▸ h
  intro h
  apply D.deg_apply
  intro k hk
  rw [l,r] at hk
  exact (cross_self.mp hk).symm ▸ h
end Pull

-- Pulling back interval weights and forming the simplicial thickening.
def weight (f : Arr n m) (x : Fin m → I) (i : Fin n) : I :=
  ⨅ j : {j // crosses (f i.castSucc) (f i.succ) j}, x j
lemma weight_le (f : Arr n m) (x : Fin m → I) {i : Fin n} {j : Fin m}
    (h : crosses (f i.castSucc) (f i.succ) j) : weight f x i ≤ x j :=
  iInf_le (fun j : {j // crosses (f i.castSucc) (f i.succ) j} => x j) ⟨j,h⟩
lemma le_weight {f : Arr n m} {x : Fin m → I} {i : Fin n} {t : I} :
    t ≤ weight f x i ↔ ∀ j, crosses (f i.castSucc) (f i.succ) j → t ≤ x j :=
  ⟨fun h _ e => h.trans (weight_le _ _ e),fun h => le_iInf fun j => h _ j.2⟩
lemma weight_ct (f : Arr n m) : Continuous (weight f) :=
  by
    classical
    apply continuous_pi
    intro i
    let K := {j // crosses (f i.castSucc) (f i.succ) j}
    letI := Fintype.ofFinite K
    have h := Continuous.finset_inf_apply (s := Finset.univ)
      (f := fun (j : K) (x : Fin m → I) => x j) (fun j _ => continuous_apply _)
    simp only [Finset.inf_eq_iInf,Finset.mem_univ,iInf_true] at h; exact h
lemma weight_id (x : Fin n → I) : weight OrderHom.id x = x := by
  funext i
  exact le_antisymm (weight_le _ _ (cross_self.mpr rfl)) (le_weight.mpr fun j h =>
    le_of_eq (congrArg _ (cross_self.mp h).symm))
lemma weight_comp (f : Arr n m) (g : Arr m k) (x : Fin k → I) :
    weight f (weight g x) = weight (g.comp f) x := by
  funext i
  apply le_antisymm
  · apply le_weight.mpr
    intro j hj
    obtain ⟨u,l,r⟩ := (cross_comp (f.monotone (lt_next i).le) g j).mp hj
    exact (weight_le f _ l).trans (weight_le _ _ r)
  · exact le_weight.mpr fun u l => le_weight.mpr fun j r =>
      weight_le _ _ ((cross_comp (f.monotone (lt_next i).le) g j).mpr ⟨u,l,r⟩)
lemma weight_lost {f : Arr n m} {i : Fin n} (h : Lost f i) (x : Fin m → I) :
    weight f x i = 1 := by
  apply le_antisymm unitInterval.le_one'
  apply le_weight.mpr
  intro j hj
  exact ((lt_next j).not_ge (hj.2.trans (h.ge.trans hj.1))).elim
lemma weight_step {f : Arr n m} {i : Fin n} {j : Fin m}
    (l : f i.castSucc = j.castSucc) (r : f i.succ = j.succ) (x : Fin m → I) :
    weight f x i = x j := by
  apply le_antisymm
  · exact weight_le _ _ (by rw [l,r];exact cross_self.mpr rfl)
  rw [le_weight,l,r]
  intro a ha
  exact le_of_eq (congrArg _ (cross_self.mp ha).symm)

def Near (b : I) (u v : Fin n → I) : Prop :=
    ∀ i, u i = v i ∨ (b < u i ∧ b < v i)
lemma near_weight {u v : Fin m → I} {b : I} (h : Near b u v) (f : Arr n m) :
    Near b (weight f u) (weight f v) := by
  intro i
  by_cases a : ∀ j, crosses (f i.castSucc) (f i.succ) j → b < u j
  · by_cases e : Lost f i
    · left;rw [weight_lost e,weight_lost e]
    have g : ∃ j, crosses (f i.castSucc) (f i.succ) j := by
      by_contra! g
      have l := lt_of_le_of_ne (f.monotone (lt_next i).le) e
      have lt : (f i.castSucc).val < m := by simp only [Fin.lt_def] at l;omega
      exact g ⟨_,lt⟩ ⟨le_rfl,by exact Nat.succ_le_of_lt (show (f i.castSucc).val < (f i.succ).val from l)⟩
    have : Nonempty {j // crosses (f i.castSucc) (f i.succ) j} :=
      ⟨⟨g.choose,g.choose_spec⟩⟩
    right
    have aux (w : Fin m → I)
        (z : ∀ j, crosses (f i.castSucc) (f i.succ) j → b < w j) : b < weight f w i := by
      obtain ⟨j,e⟩ := exists_eq_ciInf_of_finite
        (f := fun j : {j // crosses (f i.castSucc) (f i.succ) j} => w j)
      exact (z _ j.2).trans_eq e
    exact ⟨aux u a,aux v (fun j hj => (h j).elim (fun e => e ▸ a _ hj) And.right)⟩
  push Not at a
  obtain ⟨j,hj,l⟩ := a
  have e := (h j).resolve_right (fun r => l.not_gt r.1)
  have hu := (weight_le f u hj).trans l
  have hv := (weight_le f v hj).trans (e ▸ l)
  left
  apply le_antisymm
  · exact le_weight.mpr fun z hz => (h z).elim (fun e =>
      (weight_le f u hz).trans e.le) (fun k => hu.trans k.2.le)
  exact le_weight.mpr fun z hz => (h z).elim (fun e =>
    (weight_le f v hz).trans e.ge) (fun k => hv.trans k.1.le)

structure Space where
  obj : ℕ → Type
  [top : ∀ n, TopologicalSpace (obj n)]
  D : Pull obj
  ct : ∀ {n m} (p : Arr n m), Continuous (D.run p)
local instance spaceTop (A : Space) (n) : TopologicalSpace (A.obj n) := A.top n
structure Nice (A : Space) : Prop where
  t2 : ∀ n, T2Space (A.obj n)
  cmp : ∀ n, CompactSpace (A.obj n)
  fit : ∀ n, Fit (A.obj n)

def Spatial (X : SimplicialObject TopCat.{0}) : Space where
  obj := fun n => X.obj (Opposite.op (SimplexCategory.mk n))
  D := {
    run := fun f => X.map (SimplexCategory.mkHom f).op
    ident := by
      intro n x
      change X.map (𝟙 (Opposite.op (SimplexCategory.mk n))) x = x
      rw [X.map_id];rfl
    comp := by
      intro n m k f g x
      change (X.map (SimplexCategory.mkHom g).op ≫ X.map (SimplexCategory.mkHom f).op) x =
        X.map ((SimplexCategory.mkHom g).op ≫ (SimplexCategory.mkHom f).op) x
      rw [X.map_comp] }
  ct := fun p => (X.map (SimplexCategory.mkHom p).op).hom.continuous

lemma spatialNice (X : SimplicialObject TopCat.{0})
    (h : ∀ n, IsFiniteCWComplex (X.obj n)) : Nice (Spatial X) := by
  have aux (n : ℕ) : T2Space ((Spatial X).obj n) ∧
      CompactSpace ((Spatial X).obj n) ∧ Fit ((Spatial X).obj n) := by
    obtain ⟨_,_,_⟩ := h (Opposite.op (SimplexCategory.mk n))
    exact ⟨by assumption,cwFit (X.obj (Opposite.op (SimplexCategory.mk n)))⟩
  exact ⟨fun n => (aux n).1, fun n => (aux n).2.1,fun n => (aux n).2.2⟩

namespace Space
variable (A : Space)
def thick (n : ℕ) : Set (A.obj n × (Fin n → I)) :=
  {z | ∀ i, z.2 i ≠ 0 → A.D.deg z.1 i}
abbrev Room (n : ℕ) := ↥(A.thick n)
def draw (p : Arr n m) (z : A.Room m) : A.Room n :=
  ⟨(A.D.run p z.val.1,weight p z.val.2),fun i h =>
    A.D.deg_apply _ _ _ (fun j hj => z.2 j (fun e => h
      (le_antisymm ((weight_le _ _ hj).trans e.le) unitInterval.nonneg')))⟩
def Thick : Space where
  obj := A.Room
  D := {
    run := A.draw
    ident := fun x => Subtype.ext (Prod.ext (A.D.ident _) (weight_id _))
    comp := fun f g x => Subtype.ext (Prod.ext (A.D.comp _ _ _) (weight_comp _ _ _)) }
  ct := fun p => (((A.ct p).comp continuous_subtype_val.fst).prodMk
    ((weight_ct p).comp continuous_subtype_val.snd)).subtype_mk _
def zero (x : A.obj n) : A.Room n := ⟨(x,fun _ => 0),fun _ h => (h rfl).elim⟩
lemma zero_ct (n) : Continuous (A.zero (n := n)) :=
  (continuous_id.prodMk continuous_const).subtype_mk _
def shrinkZ (t : I) (z : A.Room n) : A.Room n :=
  ⟨(z.val.1,fun i => t*z.val.2 i),fun i h => z.2 i (fun e => h (by simp [e]))⟩
lemma shrinkZ_ct (n) : Continuous fun z : I × A.Room n => A.shrinkZ z.1 z.2 :=
  (((continuous_subtype_val.comp continuous_snd).fst).prodMk (continuous_pi fun i =>
    continuous_fst.mul ((continuous_apply i).comp (continuous_subtype_val.comp
      continuous_snd).snd))).subtype_mk _
lemma proj_good (n) : Good fun z : A.Room n => z.val.1 := by
  apply Good.source continuous_subtype_val.fst (i := A.zero)
  · exact ⟨A.zero_ct _,⟨_,continuous_subtype_val.fst⟩,⟨⟨⟨_,A.shrinkZ_ct _⟩,
      fun z => Subtype.ext (Prod.ext rfl (funext fun i => zero_mul _)),
      fun z => Subtype.ext (Prod.ext rfl (funext fun i => one_mul _))⟩⟩⟩
  exact good_id _
lemma deg_draw (x : A.Room n) (i : Fin n) :
    A.Thick.D.deg x i ↔ x.val.2 i = 1 := by
  constructor
  · intro h
    have e := congrArg (fun z : A.Room n => z.val.2 i) h
    have l : Lost (foldAt i) i := by
      unfold Lost;rw [foldAt_succ,foldAt_fix (lt_next _).ne]
    exact e.symm.trans (weight_lost l _)
  intro hi
  apply Subtype.ext
  refine Prod.ext (x.2 _ (hi.trans_ne one_ne_zero)) ?_
  change weight (foldAt i) x.val.2 = x.val.2
  funext j
  by_cases e : j = i
  · subst j
    rw [weight_lost (by unfold Lost;rw [foldAt_succ,foldAt_fix (lt_next _).ne]),hi]
  have k : foldAt i j.succ = j.succ := foldAt_fix (fun h => e (Fin.succ_injective _ h))
  have l : foldAt i j.castSucc ≤ j.castSucc := by
    by_cases h : j.castSucc = i.succ
    · rw [h,foldAt_succ];exact (lt_next _).le
    rw [foldAt_fix h]
  apply le_antisymm (weight_le _ _ ⟨l,k.ge⟩)
  apply le_weight.mpr
  intro a h
  rw [k] at h
  by_cases d : j.castSucc = i.succ
  · rw [d,foldAt_succ] at h
    have alt : a = i ∨ a = j := by
      unfold crosses at h
      simp only [Fin.ext_iff,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at d h ⊢
      omega
    rcases alt with rfl|rfl
    · rw [hi];exact unitInterval.le_one'
    exact le_rfl
  rw [foldAt_fix d] at h
  rw [cross_self.mp h]
end Space

-- The union of degenerate faces, radial cylinder and collar normalization.
namespace Space
variable {A : Space}
def latch (A : Space) (n : ℕ) : Set (A.Room n) := {z | ∃ i, z.val.2 i = 1}
abbrev Rim (A : Space) (n) := ↥(A.latch n)
lemma closedRoom (h : Nice A) (n) : IsClosed (A.thick n) := by
  have := h.t2 n
  have eq : A.thick n = ⋂ i : Fin n, {z : A.obj n × (Fin n → I) | z.2 i = 0} ∪
      {z | A.D.run (foldAt i) z.1 = z.1} := by
    ext z
    simp only [thick,mem_iInter,mem_union,mem_ofPred,Pull.deg]
    exact forall_congr' fun i => by tauto
  rw [eq]
  exact isClosed_iInter (fun i => (isClosed_eq ((continuous_apply i).comp continuous_snd)
    continuous_const).union (isClosed_eq ((A.ct _).comp continuous_fst) continuous_fst))
lemma room_compact (h : Nice A) (n) : CompactSpace (A.Room n) := by
  have := h.cmp n
  exact isCompact_iff_compactSpace.mp (closedRoom h _).isCompact

lemma pad_zero (a : Face N) (v : free a → I) (i : N) (h : a i = some false) :
    pad a v i = 0 := by
  rw [pad,dif_neg (show a i ≠ none by rw [h];simp),h];rfl
lemma pad_one (a : Face N) (v : free a → I) (i : N) (h : a i = some true) :
    pad a v i = 1 := by
  rw [pad,dif_neg (show a i ≠ none by rw [h];simp),h];rfl
lemma rim_fit (h : Nice A) (n) : CompactSpace (A.Rim n) ∧ Fit (A.Rim n) := by
  classical
  let c (z : A.Rim n) := z.val.val.2
  let W := {a : Face (Fin n) | ∃ i, a i = some true}
  have := h.t2 n
  apply fit_profiles' c W
  · intro x
    obtain ⟨i,e⟩ := x.2
    exact ⟨i,(face_one _ _).mpr e⟩
  intro a ha
  obtain ⟨i,hi⟩ := ha
  obtain ⟨m,p,sp,hp,_⟩ := quotient_exists {j | a j ≠ some false}
  obtain ⟨q,eq⟩ := section_arr sp
  let f (z : A.obj m × (free a → I)) : A.Rim n :=
    ⟨⟨(A.D.run p z.1,pad a z.2),by
      intro j h
      exact A.D.deg_run p _ ((hp j).mpr fun e => h (pad_zero a z.2 j e))⟩,
      i,pad_one a z.2 i hi⟩
  have cf : Continuous f := (((((A.ct p).comp continuous_fst).prodMk
    ((pad_ct a).comp continuous_snd)).subtype_mk _).subtype_mk _)
  refine ⟨_,inferInstance,h.cmp m,h.t2 m,f,h.fit _,cf,?_,fun _ => rfl,?_⟩
  · intro x y e
    have e' : A.D.run q (A.D.run p x.1) = A.D.run q (A.D.run p y.1) :=
      congrArg (fun z : A.Rim n => A.D.run q z.val.val.1) e
    rw [A.D.comp,A.D.comp,eq,A.D.ident,A.D.ident] at e'
    exact Prod.ext e' (pad_inj a (congrArg c e))
  · intro x hx
    have de (j) (l : Lost p j) := x.val.2 j (fun e =>
      (hp j).mp l ((congrFun hx j).symm.trans ((face_zero _ j).mpr e)))
    exact ⟨(A.D.run q x.val.val.1,fun j => c x j),Subtype.ext (Subtype.ext
      (Prod.ext (A.D.fixed _ _ _ eq de) (pad_face _ _ hx)))⟩

def rad (u : Fin n → I) := Finset.univ.sup u
lemma rad_ct (n) : Continuous (rad (n := n)) :=
  Continuous.finset_sup_apply (fun i _ => continuous_apply _)
lemma rad_le {r : I} {u : Fin n → I} : rad u ≤ r ↔ ∀ i, u i ≤ r := by
  simp [rad,Finset.sup_le_iff]
lemma le_rad (u : Fin n → I) (i) : u i ≤ rad u := rad_le.mp le_rfl i
lemma rad_mem {u : Fin n → I} (h : 0 < rad u) : ∃ i, u i = rad u := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl e =>
    exact (h.not_ge (rad_le.mpr fun i => isEmptyElim i)).elim
  | inr e =>
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    exact ⟨i,le_antisymm (le_rad _ _) (rad_le.mpr fun j => hi j (Finset.mem_univ _))⟩
lemma rad_one (u : Fin n → I) : rad u = 1 ↔ ∃ i, u i = 1 := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := rad_mem (u := u) (h ▸ zero_lt_one)
    exact ⟨i,e.trans h⟩
  rintro ⟨i,e⟩
  exact le_antisymm unitInterval.le_one' (e.ge.trans (le_rad _ _))

lemma rad_mul (x : A.Rim n) (t : I) : rad (A.shrinkZ t x.val).val.2 = t := by
  apply le_antisymm
  · apply rad_le.mpr
    intro i
    exact (show t * x.val.val.2 i ≤ t from mul_le_of_le_one_right unitInterval.nonneg'
        unitInterval.le_one')
  obtain ⟨i,e⟩ := x.2
  apply le_trans _ (le_rad _ i)
  change t ≤ t * x.val.val.2 i
  rw [e,mul_one]

def roomTube (A : Space) (n) : Tube (A.Rim n) (A.Room n) where
  u := fun p => A.shrinkZ p.2 p.1.val
  cu := (A.shrinkZ_ct n).comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  t := fun x => rad x.val.2
  ct := (rad_ct _).comp continuous_subtype_val.snd
  time := fun p => rad_mul _ _
  inj := by
    rintro ⟨x,t⟩ ⟨y,u⟩ h e
    change A.shrinkZ t x.val = A.shrinkZ u y.val at e
    have ee : t = u := (rad_mul x t).symm.trans
      ((congrArg (fun z : A.Room n => rad z.val.2) e).trans (rad_mul y u))
    subst u
    have ht : (t:ℝ) ≠ 0 := (show (0:ℝ) < t from ((inner_iff t).mp h).1).ne'
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext
      (show x.val.val.1 = y.val.val.1 from by have e1 := congrArg (fun z : A.Room n => z.val.1) e; exact e1) ?_))) rfl
    funext i
    exact Subtype.ext (mul_left_cancel₀ ht (congrArg
      (fun z : A.Room n => (z.val.2 i:ℝ)) e))
  cov := by
    intro x h
    let u := x.val.2
    let t := rad u
    have ht : 0 < t := ((inner_iff _).mp h).1
    have pt : (0:ℝ) < t := ht
    let v (i) : I := ⟨(u i:ℝ)/t, div_nonneg (u i).2.1 pt.le,
      (div_le_one pt).mpr (le_rad u i)⟩
    have eq (i) : t * v i = u i := Subtype.ext (show (t:ℝ) * ((u i:ℝ)/t) = (u i:ℝ)
      from mul_div_cancel₀ _ pt.ne')
    have hv : (x.val.1,v) ∈ A.thick n := by
      intro i hi
      apply x.2
      intro e
      apply hi
      apply Subtype.ext
      change (u i:ℝ)/t = 0
      rw [show u i = 0 from e];simp
    obtain ⟨i,ei⟩ := rad_mem ht
    have vi : v i = 1 := Subtype.ext (show (u i:ℝ)/t = 1 from
      by rw [show u i = t from ei,div_self pt.ne'])
    exact ⟨(⟨⟨(x.val.1,v),hv⟩,i,vi⟩,t),Subtype.ext (Prod.ext rfl (funext eq))⟩
lemma room_low (A : Space) (n) : (A.roomTube n).Base (A.zero (n := n)) := by
  refine ⟨A.zero_ct n,fun x y e => congrArg (fun z : A.Room n => z.val.1) e,
    fun x => le_antisymm (rad_le.mpr fun _ => le_rfl) unitInterval.nonneg',?_⟩
  intro y e
  exact ⟨y.val.1,Subtype.ext (Prod.ext rfl (funext fun i =>
    le_antisymm unitInterval.nonneg' ((le_rad _ _).trans e.le)))⟩
lemma room_hi (A : Space) (n) : (A.roomTube n).flip.Base
    (fun x : A.Rim n => x.val) := by
  refine ⟨continuous_subtype_val,Subtype.val_injective,fun x => ?_,fun x e => ?_⟩
  · change unitInterval.symm (rad x.val.val.2) = 0
    rw [(rad_one _).mpr x.2];simp
  have e' : rad x.val.2 = 1 := (rev_rev true _).symm.trans
    ((congrArg (rev true) e).trans (rev_zero true))
  exact ⟨⟨x,(rad_one _).mp e'⟩,rfl⟩

def collar (A : Space) (n : ℕ) (b : I) := {x : A.Room n | b ≤ rad x.val.2}
def boost (a t r : I) := max r (Tube.norm a t r)
lemma boost_ct (a : I) : Continuous fun z : {p : I × I // a < p.1} => boost a z.val.1 z.val.2 := by
  apply Continuous.max continuous_subtype_val.snd
  unfold Tube.norm
  apply continuous_projIcc.comp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun z => (sub_pos.mpr (show (a:ℝ) < z.val.1 from z.2)).ne'
lemma boost_ge (a t r : I) : r ≤ boost a t r := le_max_left _ _
lemma boost_small {a t r : I} (h : a < t) (l : r ≤ a) : boost a t r = r := by
  rw [boost,(Tube.norm_zero h _).mpr l,max_eq_left unitInterval.nonneg']
lemma boost_at {a t : I} (h : a < t) : boost a t t = 1 := by
  rw [boost,(Tube.norm_one h _).mpr le_rfl,max_eq_right unitInterval.le_one']
lemma boost_end {a : I} (h : a < 1) (r : I) : boost a 1 r = r := by
  apply max_eq_left
  change max 0 (min 1 (((r:ℝ)-a)/(1-(a:ℝ)))) ≤ (r:ℝ)
  refine max_le r.2.1 ((min_le_right _ _).trans ((div_le_iff₀
    (sub_pos.mpr (show (a:ℝ) < 1 from h))).mpr ?_))
  nlinarith [r.2.2,a.2.1]

variable {a b : I} (h : a < b)
def clip (h : a < b) (z : A.collar n b) : A.Rim n := by
  have ht := h.trans_le z.2
  refine ⟨⟨(z.val.val.1,fun i => boost a (rad z.val.val.2) (z.val.val.2 i)),?_⟩,?_⟩
  · intro j hj
    apply z.val.2
    intro e
    exact hj ((boost_small ht (e.le.trans unitInterval.nonneg')).trans e)
  obtain ⟨i,ei⟩ := rad_mem (unitInterval.nonneg'.trans_lt ht)
  refine ⟨i,?_⟩
  change boost a _ _ = _
  rw [ei,boost_at ht]
lemma clip_ct (h : a < b) : Continuous (clip (A := A) (n := n) h) := by
  change Continuous (fun z : A.collar n b => clip h z)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have c : Continuous (fun z : A.collar n b => z.val.val.2) := by fun_prop
  apply Continuous.prodMk
  · fun_prop
  apply continuous_pi
  intro i
  exact (boost_ct a).comp ((((rad_ct _).comp c).prodMk ((continuous_apply i).comp c)).subtype_mk
    (fun z => h.trans_le z.2))
def rimIn (b : I) (z : A.Rim n) : A.collar n b :=
  ⟨z.val,unitInterval.le_one'.trans ((rad_one _).mpr z.2).ge⟩
lemma clip_end (h : a < b) (z : A.Rim n) : clip h (rimIn b z) = z := by
  apply Subtype.ext
  refine Subtype.ext (Prod.ext rfl ?_)
  funext i
  change boost a (rad z.val.val.2) (z.val.val.2 i) = _
  rw [(rad_one _).mpr z.2,boost_end (h.trans_le unitInterval.le_one')]
lemma clip_near (h : a < b) (z : A.collar n b) :
    Near a z.val.val.2 (clip h z).val.val.2 := by
  intro i
  rcases le_or_gt (z.val.val.2 i) a with e|e
  · exact Or.inl (boost_small (h.trans_le z.2) e).symm
  exact Or.inr ⟨e,e.trans_le (boost_ge _ _ _)⟩
end Space

-- The inductive hypotheses. Detection and stability on the faces.
def linkGap (p : Arr n m) (i : Fin n) (j : Fin m) :=
  p i.castSucc = j.castSucc ∧ p i.succ = j.succ
lemma liftGap {p : Arr n m} (sp : Surjective p) (j : Fin m) :
    ∃ i, linkGap p i j := by
  obtain ⟨q,eq⟩ := section_arr sp
  have c : crosses (p (q j.castSucc)) (p (q j.succ)) j := by
    change crosses ((p.comp q) _) ((p.comp q) _) _
    rw [eq];exact cross_self.mpr rfl
  obtain ⟨i,_,h⟩ := (cross_comp (q.monotone (lt_next _).le) p j).mp c
  have h' : ¬Lost p i := fun e => (lt_next j).not_ge (h.2.trans (e.ge.trans h.1))
  obtain ⟨k,l,r⟩ := surj_step sp h'
  rw [l,r,cross_self] at h
  subst k
  exact ⟨i,l,r⟩

structure SimPos where
  obj : ℕ → Pos
  D : Pull (fun n => (obj n).carrier)
  mono : ∀ {n m} (p : Arr n m), Monotone (D.run p)
structure Approx (A : Space) extends SimPos where
  v : ∀ n, A.Room n → obj n
  ct : ∀ n, Continuous (v n)
  nat : ∀ {n m} (p : Arr n m) (x : A.Room m), v n (A.draw p x) = D.run p (v m x)

open Space
variable {A : Space}
def FixedUp (D : SimPos) (n) :=
  ∀ ⦃x y : D.obj n⦄, x ≤ y → ∀ i, D.D.deg x i → D.D.deg y i
def Moves (x y : A.Room n) (s : Fin n → Prop) :=
  x.val.1 = y.val.1 ∧ x.val.2 ≤ y.val.2 ∧ ∀ i, x.val.2 i ≠ y.val.2 i → s i
structure Detect {B : Pos} (v : A.Room n → B) (D : B → Fin n → Prop)
    (a : I) (U : Set (A.Room n)) : Prop where
  large : ∀ x ∈ U, ∀ i, a < x.val.2 i → D (v x) i
  pos : ∀ x ∈ U, ∀ i, D (v x) i → 0 < x.val.2 i
  rise : ∀ x ∈ U, ∀ y, Moves x y (D (v x)) → v x = v y

structure Ready (E : Approx A) (k : ℕ) (a : I) : Prop where
  lt : a < 1
  good : ∀ n < k, Good (E.v n)
  up : ∀ n < k, FixedUp E.toSimPos n
  detect : ∀ n < k, Detect (E.v n) E.D.deg a univ
  steady : ∀ n (x y : A.Room n), x.val.1 = y.val.1 → Near a x.val.2 y.val.2 → E.v n x = E.v n y

lemma draw_inj (A : Space) {p : Arr n m} (sp : Surjective p) : Function.Injective (A.draw p) := by
  obtain ⟨q,eq⟩ := section_arr sp
  have inv (x) : A.Thick.D.run q (A.draw p x) = x := by
    change A.Thick.D.run q (A.Thick.D.run p x) = x
    exact (A.Thick.D.comp q p x).trans (by rw [eq];exact A.Thick.D.ident _)
  exact Function.LeftInverse.injective (show LeftInverse (A.draw q) (A.draw p) from inv)
lemma draw_range (A : Space) {p : Arr n m} (sp : Surjective p) (x : A.Room n) :
    x ∈ range (A.draw p) ↔ ∀ i, Lost p i → x.val.2 i = 1 := by
  simp_rw [← A.deg_draw]
  exact A.Thick.D.deg_range _ sp _
lemma image_move {x y : A.Room m} {p : Arr n m} (sp : Surjective p)
    (E : Approx A)
    (h : Moves (A.draw p x) (A.draw p y) (E.D.deg (E.v n (A.draw p x)))) :
    Moves x y (E.D.deg (E.v m x)) := by
  obtain ⟨q,eq⟩ := section_arr sp
  refine ⟨?_,?_,?_⟩
  · have e : A.D.run q (A.D.run p x.val.1) = A.D.run q (A.D.run p y.val.1) :=
      congrArg (A.D.run q) h.1
    rwa [A.D.comp,A.D.comp,eq,A.D.ident,A.D.ident] at e
  · intro j
    obtain ⟨i,l,r⟩ := liftGap sp j
    have hi : weight p x.val.2 i ≤ weight p y.val.2 i := h.2.1 i
    rwa [weight_step l r,weight_step l r] at hi
  intro j hj
  obtain ⟨i,l,r⟩ := liftGap sp j
  apply (E.D.deg_step sp l r _).mp
  rw [← E.nat]
  apply h.2.2
  change weight p x.val.2 i ≠ weight p y.val.2 i
  rwa [weight_step l r,weight_step l r]

lemma at_gap {x : A.Room n} {i : Fin n} (h : x.val.2 i = 1) :
    ∃ m < n, ∃ p : Arr n m, Surjective p ∧ (∀ j, Lost p j ↔ j = i) ∧
      ∃ u, A.draw p u = x := by
  obtain ⟨k,p,sp,hp,hk⟩ := quotient_exists ({i} : Set (Fin n))
  exact ⟨k,hk ⟨i,rfl⟩,p,sp,hp,(draw_range A sp _).mpr fun j e => by
    rw [show j = i from (hp j).mp e,h]⟩

namespace Ready
variable {a : I} {E : Approx A} (H : Ready E n a)
include H
lemma latchDetect : Detect (E.v n) E.D.deg a (A.latch n) := by
  constructor
  · rintro x ⟨j,hj⟩ i hi
    obtain ⟨m,hm,p,sp,hp,u,rfl⟩ := at_gap hj
    rw [E.nat]
    by_cases e : Lost p i
    · exact E.D.deg_run p _ e
    obtain ⟨b,l,r⟩ := surj_step sp e
    apply (E.D.deg_step sp l r _).mpr
    apply (H.detect m hm).large _ trivial
    exact hi.trans_eq (weight_step l r u.val.2)
  · rintro x ⟨j,hj⟩ i hi
    obtain ⟨m,hm,p,sp,hp,u,rfl⟩ := at_gap hj
    rw [E.nat] at hi
    change 0 < weight p u.val.2 i
    by_cases e : Lost p i
    · rw [weight_lost e];exact zero_lt_one
    obtain ⟨b,l,r⟩ := surj_step sp e
    rw [weight_step l r]
    exact (H.detect m hm).pos _ trivial b ((E.D.deg_step sp l r _).mp hi)
  · rintro x ⟨j,hj⟩ y h
    obtain ⟨m,hm,p,sp,hp,u,rfl⟩ := at_gap hj
    obtain ⟨w,rfl⟩ := (draw_range A sp y).mpr (fun i hi => by
      rw [(hp i).mp hi]
      exact le_antisymm unitInterval.le_one' (hj.ge.trans (h.2.1 _)))
    rw [E.nat,E.nat,(H.detect m hm).rise _ trivial _ (image_move sp E h)]

lemma commonUp {x y : E.obj n} (xy : x ≤ y) (j : Fin n) (dx : E.D.deg x j)
    (dy : E.D.deg y j) (i : Fin n) (hx : E.D.deg x i) : E.D.deg y i := by
  obtain ⟨k,p,sp,hp,hk⟩ := quotient_exists ({j} : Set (Fin n))
  obtain ⟨q,e⟩ := section_arr sp
  obtain ⟨u,rfl⟩ := (E.D.deg_range p sp x).mpr fun i h => by
    rw [show i = j from (hp _).mp h];exact dx
  obtain ⟨v,rfl⟩ := (E.D.deg_range p sp y).mpr fun i h => by
    rw [show i = j from (hp _).mp h];exact dy
  have h := E.mono q xy
  rw [E.D.comp,E.D.comp,e,E.D.ident,E.D.ident] at h
  by_cases l : Lost p i
  · exact E.D.deg_run _ _ l
  obtain ⟨b,hl,hr⟩ := surj_step sp l
  exact (E.D.deg_step sp hl hr _).mpr (H.up _ (hk ⟨j,rfl⟩) h b
    ((E.D.deg_step sp hl hr _).mp hx))
end Ready

-- The refined order on the degenerate part and the restricted weak equivalence.
namespace Approx
variable (E : Approx A)
def Part (n : ℕ) : Pos :=
  pos {p : E.obj n × Set (Fin n) // p.2 = {i | E.D.deg p.1 i} ∧ p.2.Nonempty}
def baseN (n) (x : E.Part n) : E.obj n := x.val.1
def part {n} (x : E.obj n) (h : ∃ i, E.D.deg x i) : E.Part n :=
  ⟨(x,{i | E.D.deg x i}),rfl,h⟩
lemma base_mono (n) : Monotone (E.baseN n) := fun _ _ h => h.1
lemma part_inj (n) : Function.Injective (E.baseN n) := by
  rintro ⟨⟨x,u⟩,hx,_⟩ ⟨⟨y,v⟩,hy,_⟩ e
  change x = y at e
  subst y
  exact Subtype.ext (Prod.ext rfl (hx.trans hy.symm))
lemma part_has (u : E.Part n) : ∃ i, E.D.deg (E.baseN _ u) i := by
  have h := u.2.2
  rwa [u.2.1] at h
lemma part_le {x y : E.Part n} : x ≤ y ↔
    E.baseN n x ≤ E.baseN n y ∧ ∀ i, E.D.deg (E.baseN n x) i → E.D.deg (E.baseN n y) i := by
  change x.val.1 ≤ y.val.1 ∧ x.val.2 ⊆ y.val.2 ↔ _
  rw [x.2.1,y.2.1]
  exact ⟨fun h => ⟨h.1,fun _ a => h.2 a⟩,fun h => ⟨h.1,fun {_} => h.2 _⟩⟩
lemma rim_deg (z : A.Rim n) {i} (h : z.val.val.2 i = 1) : E.D.deg (E.v _ z.val) i := by
  have e := (A.deg_draw z.val _).mpr h
  change A.draw (foldAt i) z.val = z.val at e
  unfold Pull.deg
  rw [← E.nat,e]
def rim (n) (z : A.Rim n) : E.Part n := E.part (E.v n z.val)
  (by obtain ⟨i,h⟩ := z.2;exact ⟨i,E.rim_deg _ h⟩)
def degOpen (n) (i : Fin n) := {x : E.Part n | E.D.deg (E.baseN n x) i}
lemma degOpen_open (i : Fin n) : IsOpen (E.degOpen n i) :=
  upOpen.mpr fun _ _ h => ((E.part_le).mp h).2 i
end Approx

namespace Ready
variable {a : I} {E : Approx A} (H : Ready E n a)
include H
lemma shared {x y : E.Part n} (xy : E.baseN _ x ≤ E.baseN _ y) {i}
    (hx : E.D.deg (E.baseN _ x) i) (hy : E.D.deg (E.baseN _ y) i) : x ≤ y :=
  (E.part_le).mpr ⟨xy, H.commonUp xy _ hx hy⟩

lemma rim_ct : Continuous (E.rim n) := by
  apply upCt.mpr
  intro x
  have aux (i : Fin n) : ∀ᶠ y : A.Rim n in 𝓝 x, y.val.val.2 i = 1 →
      x.val.val.2 i = 1 := by
    by_cases h : x.val.val.2 i = 1
    · exact Eventually.of_forall fun _ _ => h
    have c : Continuous fun y : A.Rim n => y.val.val.2 i := by fun_prop
    filter_upwards [c.continuousAt.eventually (eventually_ne_nhds h)] with y hy ey
    exact (hy ey).elim
  have c : Continuous (fun y : A.Rim n => E.v n y.val) :=
    (E.ct _).comp continuous_subtype_val
  filter_upwards [eventually_all.mpr aux,upCt.mp c x] with y h e
  obtain ⟨i,hi⟩ := y.2
  exact H.shared e (E.rim_deg x (h i hi)) (E.rim_deg y hi)

lemma fixed_retract {p : Arr n m} (sp : Surjective p) (hm : m < n)
    (V : Set (E.Part n)) (eq : ∀ x, x ∈ V ↔ ∀ i, Lost p i → E.D.deg (E.baseN _ x) i) :
    ∃ r : V → E.obj m, Retracts r ∧
      ∀ x : V, ∀ y, E.baseN _ x.val = E.D.run p y → r x = y := by
  obtain ⟨q,hq⟩ := section_arr sp
  have someGap : ∃ i, Lost p i := by
    by_contra! h
    have e := Fintype.card_le_of_injective p ((lost_inj _).mpr h)
    simp at e;omega
  let r : V → E.obj m := fun x => E.D.run q (E.baseN n x.val)
  have mr : Monotone r := fun _ _ h => E.mono q (E.base_mono _ h)
  let u (x : E.obj m) := E.part (E.D.run p x) (by
    obtain ⟨i,hi⟩ := someGap;exact ⟨i,E.D.deg_run _ _ hi⟩)
  let j (x) : V := ⟨u x,(eq _).mpr (fun _ h => E.D.deg_run p x h)⟩
  have mj : Monotone j := by
    intro x y h
    obtain ⟨i,hi⟩ := someGap
    exact H.shared (x := u x) (y := u y) (E.mono p h)
      (E.D.deg_run _ _ hi) (E.D.deg_run _ _ hi)
  have inv (x : V) : j (r x) = x := by
    apply Subtype.ext
    apply E.part_inj
    exact E.D.fixed _ p q hq ((eq _).mp x.2)
  let C : C(V,E.obj m) := ⟨_,ctMono.mpr mr⟩
  let J : C(E.obj m,V) := ⟨_,ctMono.mpr mj⟩
  have h : J.comp C = ContinuousMap.id _ := ContinuousMap.ext inv
  refine ⟨r,⟨C.continuous,J,show (J.comp C).Homotopic (ContinuousMap.id _) from h ▸
    Homotopic.refl _⟩,?_⟩
  intro x y e
  unfold r
  rw [e,E.D.comp,hq,E.D.ident]

lemma rim_good : Good (E.rim n) := by
  classical
  apply good_cover H.rim_ct (E.degOpen n) (E.degOpen_open) E.part_has
  intro U hu _
  let V := {x | ∀ i ∈ U, x ∈ E.degOpen n i}
  obtain ⟨m,p,sp,hp,hmp⟩ := quotient_exists U
  obtain ⟨q,hq⟩ := section_arr sp
  have hm := hmp hu
  have eq (x) : x ∈ V ↔ ∀ i, Lost p i → E.D.deg (E.baseN n x) i := by
    simp_rw [hp];rfl
  obtain ⟨r,dr,er⟩ := H.fixed_retract sp hm V eq
  have inL (x : A.Room m) : A.draw p x ∈ A.latch n := by
    obtain ⟨i,hi⟩ := hu
    exact ⟨i,weight_lost ((hp _).mpr hi) _⟩
  let j (x : A.Room m) : A.Rim n := ⟨_,inL x⟩
  have cj : Continuous j := (A.Thick.ct p).subtype_mk _
  have hin (x) : E.rim n (j x) ∈ V :=
    (eq _).mpr fun i hi => E.rim_deg _ (weight_lost hi _)
  let W := E.rim n ⁻¹' V
  let J' (x : A.Room m) : W := ⟨j x,hin x⟩
  have cJ : Continuous J' := cj.subtype_mk _
  let z (x : W) := x.val.val
  have cz : Continuous z := continuous_subtype_val.comp continuous_subtype_val
  have hx (x : W) : z x ∈ A.latch n := x.val.2
  have mask (x : W) (i : Fin n) (hi : i ∈ U) : E.D.deg (E.v n (z x)) i := x.2 _ hi
  let g (u : I × W) (i : Fin n) := if i ∈ U then max u.1 ((z u.2).val.2 i) else
    (z u.2).val.2 i
  have cg : Continuous (fun u => g u) := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ U <;> simp only [g,h,if_true,if_false] <;> fun_prop
  have ge (u i) : (z u.2).val.2 i ≤ g u i := by
    unfold g
    split
    · exact le_max_right _ _
    exact le_rfl
  have valid (u : I × W) : ((z u.2).val.1,g u) ∈ A.thick n := by
    intro i h
    apply (z _).2
    by_cases e : i ∈ U
    · exact (H.latchDetect.pos _ (hx _) _ (mask _ _ e)).ne'
    simpa only [g,e,if_false] using h
  let G (u) : A.Room n := ⟨_,valid u⟩
  have cG : Continuous G := (((cz.comp continuous_snd).subtype_val.fst).prodMk cg).subtype_mk _
  have rise (u) : Moves (z u.2) (G u) (E.D.deg (E.v n (z u.2))) := by
    refine ⟨rfl,ge u,fun i h => mask _ i ?_⟩
    by_contra e
    exact h (if_neg e).symm
  have lG (u) : G u ∈ A.latch n := by
    obtain ⟨i,hi⟩ := hx u.2
    exact ⟨i,le_antisymm unitInterval.le_one' (hi.ge.trans (ge _ _))⟩
  have inG (u) : (⟨G u,lG u⟩ : A.Rim n) ∈ W := by
    intro i hi
    change E.D.deg (E.v n (G u)) i
    rw [← H.latchDetect.rise _ (hx _) _ (rise u)]
    exact mask _ _ hi
  let F (u) : W := ⟨⟨_,lG u⟩,inG u⟩
  have cF : Continuous F := (cG.subtype_mk _).subtype_mk _
  let s (x : W) := A.draw q (G (1,x))
  have cs : Continuous s := (A.Thick.ct q).comp
    (cG.comp (continuous_const.prodMk continuous_id))
  have inv (x : W) : F (1,x) = J' (s x) := by
    apply Subtype.ext
    apply Subtype.ext
    exact (A.Thick.D.fixed (G (1,x)) p q hq (by
      intro i hi
      apply (A.deg_draw _ _).mpr
      change g (1,x) i = _
      simp only [g,if_pos ((hp i).mp hi),max_eq_left unitInterval.le_one'])).symm
  have start (x : W) : F (0,x) = x := by
    refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
    change g (0,x) = (z x).val.2
    funext i
    simp only [g,max_eq_right unitInterval.nonneg',ite_self]
  have dom : Dominates J' := ⟨cJ,⟨s,cs⟩,Homotopic.symm ⟨⟨⟨F,cF⟩,start,inv⟩⟩⟩
  apply good_core H.rim_ct (i := j) hin dom dr
  have val : (fun x => r ⟨E.rim n (j x),hin x⟩) = E.v m :=
    funext fun x => er _ _ (E.nat p x)
  rw [val]
  exact H.good _ hm
end Ready

-- The new poset in degree n and its control on the collar.
lemma joint {x y : A.Room n} (e : x.val.1 = y.val.1) :
    ∃ z : A.Room n, z.val.1 = x.val.1 ∧ ∀ i, z.val.2 i = max (x.val.2 i) (y.val.2 i) := by
  let t := fun i => max (x.val.2 i) (y.val.2 i)
  refine ⟨⟨(x.val.1,t),?_⟩,rfl,fun _ => rfl⟩
  intro i h
  by_cases a : x.val.2 i = 0
  · rw [e]
    exact y.2 i fun b => h (by simp [t,a,b])
  exact x.2 i a

lemma freeze_max {U : Set (A.Room n)} {B : Pos} {v : A.Room n → B} {D : B → Fin n → Prop}
    {a : I} (h : Detect v D a U) {x y : A.Room n}
    (hx : x ∈ U) (hy : y ∈ U) (e : x.val.1 = y.val.1)
    (l : ∀ i, x.val.2 i < y.val.2 i → D (v x) i)
    (r : ∀ i, y.val.2 i < x.val.2 i → D (v y) i) : v x = v y := by
  obtain ⟨z,hz,k⟩ := joint e
  apply (h.rise x hx z ⟨hz.symm,fun i => (le_max_left _ _).trans (k i).ge,?_⟩).trans
  · exact (h.rise y hy z ⟨e.symm.trans hz.symm,fun i => (le_max_right _ _).trans (k i).ge,
      fun i hi => r i (lt_of_not_ge fun p => hi ((k i).trans (max_eq_right p)).symm)⟩).symm
  exact fun i hi => l i (lt_of_not_ge fun p => hi ((k i).trans (max_eq_left p)).symm)

lemma steady_detect {B : Pos} {v : A.Room n → B} {D : B → Fin n → Prop} {a : I}
    (h : Detect v D a univ) (x y : A.Room n) (e : x.val.1 = y.val.1)
    (k : Near a x.val.2 y.val.2) : v x = v y := by
  apply freeze_max h (mem_univ x) (mem_univ y) e
  · exact fun i l => h.large _ trivial i ((k i).resolve_left l.ne).1
  exact fun i l => h.large _ trivial i ((k i).resolve_left l.ne').2

def liftDeg {E : Approx A} {Q : Pos} (j : E.Part n ↪o Q) (z : Q) (i : Fin n) :=
  ∃ u, j u = z ∧ E.D.deg (E.baseN _ u) i

structure Refinement (E : Approx A) (n : ℕ) (b : I) where
  Q : Pos
  v : A.Room n → Q
  t : Q → E.obj n
  j : E.Part n ↪o Q
  good : Good v
  mono : Monotone t
  base : ∀ z, t (v z) = E.v n z
  up : IsUpperSet (range j)
  jt : ∀ u, t (j u) = E.baseN _ u
  onRim : ∀ z : A.Rim n, v z.val = j (E.rim n z)
  detect : Detect v (liftDeg j) b univ

lemma Ready.refine {E : Approx A} {a b : I} (H : Ready E n a) (h : Nice A)
    (l : a < b) (k : b < 1) : Nonempty (Refinement E n b) := by
  have := h.t2 n
  have := h.cmp n
  obtain ⟨hc,hf⟩ := rim_fit h n
  let G := E.rim n ∘ clip (n := n) (A := A) l
  have d : Dominates (rimIn (n := n) (A := A) b) :=
    (A.room_hi n).dominance (l := unitInterval.symm b)
      (by rw [← unitInterval.symm_zero,unitInterval.symm_lt_symm]
          exact unitInterval.nonneg'.trans_lt l)
      (A.collar n b) (fun y => by
        change b ≤ (A.roomTube n).t y ↔ unitInterval.symm _ ≤ unitInterval.symm b
        rw [unitInterval.symm_le_symm])
  have gg : Good G := by
    apply Good.source (H.rim_ct.comp (clip_ct l)) d
    have e : G ∘ rimIn b = E.rim n := funext fun x => congrArg (E.rim n) (clip_end l x)
    rw [e];exact H.rim_good
  have e (z : A.collar n b) : E.baseN n (G z) = E.v n z.val :=
    (H.steady n z.val (clip l z).val rfl (clip_near l z)).symm
  obtain ⟨Q,v,t,j,⟨g,m,base⟩,up,jt,ext,back⟩ :=
    (A.roomTube n).relative (A.room_low n) hf (h.fit n) _ (E.ct n)
      (unitInterval.nonneg'.trans_lt l) k G (E.baseN n) gg (E.base_mono n) e
  have eq (x : A.Room n) (hx : b < rad x.val.2) : v x = j (G ⟨x,hx.le⟩) := ext _ hx
  refine ⟨⟨Q,v,t,j,g,m,base,up,jt,fun z => ?_,?_⟩⟩
  · exact (eq z.val (k.trans_eq ((rad_one _).mpr z.2).symm)).trans
      (congrArg j (congrArg (E.rim _) (clip_end l z)))
  have key (x : A.Room n) (i) (p : liftDeg j (v x) i) :
      b < rad x.val.2 ∧ E.D.deg (E.v n x) i := by
    obtain ⟨u,eu,h⟩ := p
    have he : E.v n x = E.baseN n u := (base _).symm.trans ((congrArg _ eu.symm).trans (jt _))
    exact ⟨back x ⟨u,eu⟩,he.symm ▸ h⟩
  constructor
  · intro x _ i hi
    have hx := hi.trans_le (le_rad _ _)
    let z : A.collar n b := ⟨x,hx.le⟩
    refine ⟨G z,(eq _ hx).symm,?_⟩
    exact H.latchDetect.large _ (clip l z).2 i ((l.trans hi).trans_le (boost_ge _ _ _))
  · intro x _ i hi
    obtain ⟨hx,hdeg⟩ := key x i hi
    let z : A.collar n b := ⟨x,hx.le⟩
    have hd : E.D.deg (E.v n (clip l z).val) i :=
      (H.steady n x (clip l z).val rfl (clip_near l z)) ▸ hdeg
    have hp := H.latchDetect.pos _ (clip l z).2 i hd
    rcases clip_near l z i with u|u
    · exact hp.trans_eq u.symm
    exact unitInterval.nonneg'.trans_lt u.1
  intro x _ y move
  by_cases r : v x ∈ range j
  · have hx : b < rad x.val.2 := back _ r
    have hy : b < rad y.val.2 := hx.trans_le (rad_le.mpr fun i =>
      (move.2.1 i).trans (le_rad _ _))
    let X' : A.collar n b := ⟨x,hx.le⟩
    let Y' : A.collar n b := ⟨y,hy.le⟩
    let u := clip l X'
    let w := clip l Y'
    rw [eq x hx,eq y hy]
    apply congrArg j
    apply E.part_inj
    change E.v n u.val = E.v n w.val
    apply freeze_max H.latchDetect u.2 w.2 move.1
    · intro i hi
      by_cases l' : a < u.val.val.2 i
      · exact H.latchDetect.large _ u.2 _ l'
      have hu := (clip_near l X' i).resolve_right (fun k => l' k.2)
      have ne : x.val.2 i ≠ y.val.2 i := by
        intro he
        have h' : y.val.2 i ≤ a := he.ge.trans (hu.le.trans (le_of_not_gt l'))
        have hw := (clip_near l Y' i).resolve_right (fun k => h'.not_gt k.1)
        exact hi.ne (hu.symm.trans (he.trans hw))
      rw [← H.steady n x u.val rfl (clip_near l X')]
      exact (key x i (move.2.2 i ne)).2
    · intro i hi
      apply H.latchDetect.large _ w.2
      rcases clip_near l X' i with he|he
      · exact False.elim (hi.not_ge (he.ge.trans ((move.2.1 i).trans (boost_ge _ _ _))))
      exact he.1.trans_le ((move.2.1 i).trans (boost_ge _ _ _))
  have he : x = y := Subtype.ext (Prod.ext move.1 (funext fun i =>
    by_contra fun ne => by
      obtain ⟨u,eu,_⟩ := move.2.2 i ne
      exact r ⟨u,eu⟩))
  rw [he]

-- Strict propagation by recording all maps out of the refined degree.
structure Reflects {P Q : Pos} (p : P → Q) : Prop where
  mono : Monotone p
  reflect : ∀ ⦃x y : P⦄, p x ≤ p y → x ≤ y
  surj : Surjective p

namespace Reflects
variable {P Q : Pos} {p : P → Q} (h : Reflects p)
include h
lemma inj : Function.Injective p := fun _ _ e => le_antisymm (h.reflect e.le) (h.reflect e.ge)
lemma ret : Retracts p := by
  choose j e using h.surj
  have cj : Continuous j := ctMono.mpr fun x y l => h.reflect (by rw [e,e];exact l)
  have r : LeftInverse j p := fun x => h.inj (e _)
  refine ⟨ctMono.mpr h.mono,⟨j,cj⟩,?_⟩
  rw [show (⟨j,cj⟩ : C(Q,P)).comp ⟨p,ctMono.mpr h.mono⟩ = ContinuousMap.id P
    from ContinuousMap.ext r]
end Reflects

structure Transition (F E : Approx A) where
  p : ∀ k, F.obj k → E.obj k
  mono : ∀ k, Monotone (p k)
  run : ∀ {k m} (f : Arr k m) x, p k (F.D.run f x) = E.D.run f (p m x)
  v : ∀ k x, p k (F.v k x) = E.v k x

lemma hasLoss {p : Arr n m} (h : ¬ Function.Injective p) : ∃ i, Lost p i := by
  by_contra! a
  exact h ((lost_inj _).mpr a)
lemma shorter (h : m < n) (p : Arr n m) : ¬ Function.Injective p := by
  intro e
  have := Fintype.card_le_of_injective p e
  simp at this;omega

namespace Refinement
variable {E : Approx A} {a b : I} (R : Refinement E n b)

local instance finiteArr : Finite (Arr n m) :=
  Finite.of_injective (fun p : Arr n m => (p : Fin (n+1) → Fin (m+1))) DFunLike.coe_injective
def next (m : ℕ) : Pos := pos {z : E.obj m × (Arr n m → R.Q) //
   ∀ p, R.t (z.2 p) = E.D.run p z.1 ∧ (¬ Function.Injective p → z.2 p ∈ range R.j)}
def pre (p : Arr m k) (z : R.next k) : R.next m :=
  ⟨(E.D.run p z.val.1,fun q => z.val.2 (p.comp q)),fun q => by
    have e := z.2 (p.comp q)
    exact ⟨e.1.trans (E.D.comp _ _ _).symm,fun h => e.2 fun hi =>
      h (fun _ _ eq => hi (congrArg p eq))⟩⟩
def vec (m) (x : A.Room m) : R.next m :=
  ⟨(E.v m x,fun q => R.v (A.draw q x)),fun q => by
    refine ⟨(R.base _).trans (E.nat _ _),fun h => ?_⟩
    obtain ⟨i,hi⟩ := hasLoss h
    let y : A.Rim n := ⟨A.draw q x,i,weight_lost hi _⟩
    exact ⟨_,(R.onRim y).symm⟩⟩
def stage : Approx A where
  obj := R.next
  D := {
    run := R.pre
    ident := fun x => Subtype.ext (Prod.ext (E.D.ident _) rfl)
    comp := fun f g x => Subtype.ext (Prod.ext (E.D.comp _ _ _) rfl) }
  mono := fun p _ _ h => ⟨E.mono p h.1,fun _ => h.2 _⟩
  v := R.vec
  ct := by
    intro m
    apply upCt.mpr
    intro x
    have e (q : Arr n m) : ∀ᶠ y in 𝓝 x, R.v (A.draw q x) ≤ R.v (A.draw q y) :=
      upCt.mp (R.good.1.comp (A.Thick.ct q)) x
    filter_upwards [upCt.mp (E.ct m) x,eventually_all.mpr e] with y h k
    exact ⟨h,k⟩
  nat := fun p x => Subtype.ext (Prod.ext (E.nat _ _)
    (funext fun q => congrArg R.v (A.Thick.D.comp q p _)))
def trans : Transition R.stage E where
  p := fun _ x => x.val.1
  mono := fun _ _ _ h => h.1
  run := fun _ _ => rfl
  v := fun _ _ => rfl
def ev (x : R.stage.obj n) : R.Q := x.val.2 OrderHom.id
lemma tev (x : R.stage.obj n) : R.t (R.ev x) = x.val.1 :=
  (x.2 _).1.trans (E.D.ident _)
lemma evvec (x : A.Room n) : R.ev (R.stage.v n x) = R.v x :=
  congrArg R.v (A.Thick.D.ident _)
lemma small_coord (H : Ready E n a) (x y : R.stage.obj m) (xy : x.val.1 ≤ y.val.1)
    (p : Arr n m) (e : ¬ Function.Injective p) : x.val.2 p ≤ y.val.2 p := by
  obtain ⟨u,hu⟩ := (x.2 p).2 e
  obtain ⟨v,hv⟩ := (y.2 p).2 e
  have eu := (R.jt u).symm.trans ((congrArg _ hu).trans (x.2 p).1)
  have ev := (R.jt v).symm.trans ((congrArg _ hv).trans (y.2 p).1)
  obtain ⟨i,hi⟩ := hasLoss e
  rw [← hu,← hv]
  exact R.j.monotone (H.shared (eu.le.trans ((E.mono p xy).trans ev.ge))
    (i := i) (by rw [eu]; exact E.D.deg_run _ _ hi) (by rw [ev]; exact E.D.deg_run _ _ hi))
def low (x : E.obj m) (p : Arr n m) (e : ¬ Function.Injective p) : E.Part n :=
  E.part (E.D.run p x) (by obtain ⟨i,h⟩ := hasLoss e; exact ⟨i,E.D.deg_run _ _ h⟩)
lemma earlier (H : Ready E n a) (l : m < n) : Reflects (R.trans.p m) := by
  refine ⟨R.trans.mono _,fun x y e => ⟨e,fun p => R.small_coord H x y e p (shorter l p)⟩,?_⟩
  intro x
  exact ⟨⟨(x,fun p => R.j (low x p (shorter l p))),fun p =>
    ⟨R.jt _,fun _ => ⟨_,rfl⟩⟩⟩,rfl⟩
lemma current (H : Ready E n a) : Reflects R.ev := by
  classical
  refine ⟨fun _ _ h => h.2 _,?_,?_⟩
  · intro x y e
    have d : x.val.1 ≤ y.val.1 := (R.tev x).ge.trans ((R.mono e).trans (R.tev y).le)
    refine ⟨d,fun p => ?_⟩
    by_cases hp : Function.Injective p
    · rw [p.eq_id_of_injective hp];exact e
    exact R.small_coord H x y d p hp
  intro z
  let v := fun p : Arr n n => if h : Function.Injective p then z else R.j (low (R.t z) p h)
  have aux (p : Arr n n) : R.t (v p) = E.D.run p (R.t z) ∧
      (¬ Function.Injective p → v p ∈ range R.j) := by
    unfold v
    split
    next h => rw [p.eq_id_of_injective h,E.D.ident];exact ⟨rfl,fun l => (l injective_id).elim⟩
    next h => exact ⟨R.jt _,fun _ => ⟨_,rfl⟩⟩
  exact ⟨⟨(_,v),aux⟩,dif_pos (show Function.Injective (OrderHom.id : Arr n n) from injective_id)⟩

-- Verification of the inductive hypotheses after propagation.
lemma at_step (H : Ready E n a) (x : R.stage.obj n) (i : Fin n) :
    R.stage.D.deg x i ↔ liftDeg R.j (R.ev x) i := by
  have hn : ¬ Function.Injective (foldAt i) := by
    intro h
    apply (lost_inj _).mp h i
    unfold Lost
    rw [foldAt_succ,foldAt_fix (lt_next _).ne]
  have e : R.ev (R.stage.D.run (foldAt i) x) ∈ range R.j := (x.2 (foldAt i)).2 hn
  have d : E.D.deg x.val.1 i ↔ R.t (R.ev (R.stage.D.run (foldAt i) x)) = R.t (R.ev x) := by
    rw [R.tev,R.tev];rfl
  constructor
  · intro h
    have h' : R.stage.D.run (foldAt i) x = x := h
    rw [h'] at e d
    obtain ⟨u,hu⟩ := e
    refine ⟨u,hu,?_⟩
    rw [← R.jt,hu,R.tev]
    exact d.mpr rfl
  rintro ⟨u,hu,du⟩
  obtain ⟨v,hv⟩ := e
  have he : E.D.deg x.val.1 i := by rw [← R.tev,← hu,R.jt];exact du
  have eq := d.mp he
  rw [← hu,← hv,R.jt,R.jt] at eq
  exact (R.current H).inj (hv.symm.trans ((congrArg R.j (E.part_inj _ eq)).trans hu))

lemma highUp : ∀ ⦃x y : R.Q⦄, x ≤ y → ∀ i, liftDeg R.j x i → liftDeg R.j y i := by
  rintro x y xy i ⟨u,rfl,du⟩
  obtain ⟨v,rfl⟩ := R.up xy ⟨u,rfl⟩
  exact ⟨v,rfl,(E.part_le.mp (R.j.le_iff_le.mp xy)).2 i du⟩

lemma before (H : Ready E n a) (l : m < n) (x : R.stage.obj m) (i : Fin m) :
    R.stage.D.deg x i ↔ E.D.deg (R.trans.p m x) i := by
  unfold Pull.deg
  rw [← R.trans.run]
  exact (R.earlier H l).inj.eq_iff.symm

lemma advance (H : Ready E n a) (lo : a < b) (hi : b < 1) : Ready R.stage (n+1) b := by
  have here := R.current H
  refine ⟨hi,?_,?_,?_,?_⟩
  · intro m lm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lm) with l|rfl
    · exact Good.target (R.stage.ct _) (R.earlier H l).ret (H.good _ l)
    have e : R.ev ∘ R.stage.v _ = R.v := funext R.evvec
    exact Good.target (R.stage.ct _) here.ret (e.symm ▸ R.good)
  · intro m lm x y h i d
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lm) with l|rfl
    · exact (R.before H l y i).mpr (H.up _ l (R.trans.mono _ h) i ((R.before H l x i).mp d))
    exact (R.at_step H y i).mpr (R.highUp (here.mono h) i ((R.at_step H x i).mp d))
  · intro m lm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lm) with l|rfl
    · have hv (x : A.Room m) (i : Fin m) :
          R.stage.D.deg (R.stage.v m x) i ↔ E.D.deg (E.v m x) i := R.before H l _ _
      exact ⟨fun x _ i h => (hv _ _).mpr ((H.detect _ l).large _ trivial _ (lo.trans h)),
        fun x _ i h => (H.detect _ l).pos _ trivial _ ((hv _ _).mp h),
        fun x _ y h => (R.earlier H l).inj ((H.detect _ l).rise _ trivial _
          ⟨h.1,h.2.1,fun i hi => (hv _ _).mp (h.2.2 _ hi)⟩)⟩
    have hv (x : A.Room m) (i : Fin m) :
        R.stage.D.deg (R.stage.v m x) i ↔ liftDeg R.j (R.v x) i := by
      rw [R.at_step H,R.evvec]
    refine ⟨fun x _ i h => (hv _ _).mpr (R.detect.large _ trivial _ h),
      fun x _ i h => R.detect.pos _ trivial _ ((hv _ _).mp h),?_⟩
    intro x _ y h
    apply here.inj
    rw [R.evvec,R.evvec]
    exact R.detect.rise _ trivial _ ⟨h.1,h.2.1,fun i hi => (hv _ _).mp (h.2.2 _ hi)⟩
  intro m x y e h
  exact Subtype.ext (Prod.ext (H.steady m x y e (fun i =>
    (h i).imp_right fun d => ⟨lo.trans d.1,lo.trans d.2⟩))
    (funext fun p => steady_detect R.detect (A.draw p x) (A.draw p y)
      (congrArg (A.D.run p) e) (near_weight h p)))
end Refinement

-- Stabilization and the simplicial poset of compatible sequences.
structure Level (A : Space) (k : ℕ) where
  E : Approx A
  a : I
  ok : Ready E k a

def first (A : Space) : Level A 0 where
  E := {
    obj := fun _ => pos Unit
    D := ⟨fun _ _ => (),fun _ => rfl,fun _ _ _ => rfl⟩
    mono := fun _ _ _ _ => le_rfl
    v := fun _ _ => ()
    ct := fun _ => continuous_const
    nat := fun _ _ => rfl }
  a := 0
  ok := ⟨zero_lt_one,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ _ _ _ => rfl⟩

structure Chain (A : Space) where
  F : ℕ → Approx A
  p : ∀ i, Transition (F (i+1)) (F i)
  same : ∀ i m, m < i → Reflects ((p i).p m)
  good : ∀ m, Good ((F (m+1)).v m)

lemma chain_exists (h : Nice A) : Nonempty (Chain A) := by
  have step (i) (L : Level A i) : ∃ M : Level A (i+1),
      ∃ t : Transition M.E L.E, ∀ m, m < i → Reflects (t.p m) := by
    obtain ⟨b,l,r⟩ := exists_between L.ok.lt
    obtain ⟨R⟩ := L.ok.refine h l r
    exact ⟨⟨R.stage,b,R.advance L.ok l r⟩,R.trans,fun _ e => R.earlier L.ok e⟩
  choose M t e using step
  let S := Nat.rec (motive := Level A) (first A) M
  exact ⟨⟨fun i => (S i).E,fun i => t i (S i),fun i => e i (S i),
    fun m => (S (m+1)).ok.good _ (Nat.lt_succ_self m)⟩⟩

lemma seq_factor {B : ℕ → Type} (p : ∀ i, B (i+1) → B i) (n)
    (s : ∀ i, n ≤ i → Surjective (p i)) (x : B n) :
    ∃ y : ∀ i, B i, (∀ i, p i (y (i+1)) = y i) ∧ y n = x := by
  choose j e using s
  let u (i) (h : n ≤ i) : B i := Nat.leRec (motive := fun i _ => B i) x (fun k h => j k h) h
  let d (i) (h : i ≤ n) : B i := Nat.decreasingInduction (motive := fun i _ => B i)
    (fun k _ => p k) x h
  let y (i) : B i := if h : n ≤ i then u i h else d i (le_of_not_ge h)
  have down (i) (h : i ≤ n) : y i = d i h := by
    rcases h.eq_or_lt with rfl|l
    · simp only [y,d,u,dif_pos le_rfl,Nat.leRec_self,Nat.decreasingInduction_self]
    exact dif_neg l.not_ge
  refine ⟨y,?_,by simp only [y,u,dif_pos le_rfl,Nat.leRec_self]⟩
  intro i
  by_cases h : n ≤ i
  · simp only [y,u,dif_pos h,dif_pos (Nat.le_succ_of_le h)]
    rw [Nat.leRec_succ _ _ h,e]
  have l : i+1 ≤ n := lt_of_not_ge h
  rw [down _ l,down _ (Nat.le_of_succ_le l)]
  unfold d
  exact (Nat.decreasingInduction_succ_left _ _ l _).symm

namespace Chain
variable (D : Chain A)
abbrev Points (m : ℕ) := {x : ∀ i, (D.F i).obj m // ∀ i, (D.p i).p m (x (i+1)) = x i}
lemma below {x y : D.Points m} (h : x.val (m+1) ≤ y.val (m+1)) : x ≤ y := by
  intro i
  rcases le_total i (m+1) with l|l
  · induction l using Nat.decreasingInduction with
    | self => exact h
    | of_succ k _ ih => exact (x.2 _).ge.trans (((D.p k).mono m ih).trans (y.2 _).le)
  induction l with
  | refl => exact h
  | @step k l ih =>
    exact (D.same k m l).reflect ((x.2 _).le.trans (ih.trans (y.2 _).ge))
local instance pts_fin (m) : Finite (D.Points m) :=
  Finite.of_injective (fun x : D.Points m => x.val (m+1))
    fun _ _ h => le_antisymm (D.below h.le) (D.below h.ge)
def model : Approx A where
  obj := fun m => pos (D.Points m)
  D := {
    run := fun f x => ⟨fun i => (D.F i).D.run f (x.val i),fun i =>
      ((D.p i).run _ _).trans (congrArg _ (x.2 i))⟩
    ident := fun x => Subtype.ext (funext fun i => (D.F i).D.ident _)
    comp := fun f g x => Subtype.ext (funext fun i => (D.F i).D.comp _ _ _) }
  mono := fun f x y e i => (D.F i).mono f (e i)
  v := fun m x => ⟨fun i => (D.F i).v m x,fun i => (D.p i).v _ _⟩
  ct := fun m => upCt.mpr fun x => (upCt.mp ((D.F (m+1)).ct m) x).mono fun _ e => D.below e
  nat := fun f x => Subtype.ext (funext fun i => (D.F i).nat _ _)
lemma works (m) : Good (D.model.v m) := by
  let t (x : D.model.obj m) := x.val (m+1)
  have h : Reflects t := by
    refine ⟨fun _ _ e => e _,fun _ _ e => D.below e,?_⟩
    intro x
    obtain ⟨y,e,k⟩ := seq_factor (B := fun i => (D.F i).obj m) (fun i => (D.p i).p m)
      (m+1) (fun i hi => (D.same i m hi).surj) x
    exact ⟨⟨y,e⟩,k⟩
  exact Good.target (D.model.ct m) h.ret (D.good m)
end Chain

-- Charts for the given realization functor and finiteness of the nerve.
open Simplicial Opposite
namespace Realize
abbrev Delta (n : ℕ) := stdSimplex ℝ (Fin (n+1))
variable {S T : SSet.{0}}

def chart (s : S _⦋n⦌) : C(Delta n, |S|) :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app S).app _ s)
lemma chart_pre (s : S _⦋m⦌) (f : ⦋n⦌ ⟶ ⦋m⦌) (t : Delta n) :
    chart (S.map f.op s) t = chart s (stdSimplex.map f t) := by
  have e := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app S).naturality f.op) s
  exact congrArg (fun a => (TopCat.toSSetObjEquiv _ _ a) t) e
lemma chart_post (f : S ⟶ T) (s : S _⦋n⦌) (t : Delta n) :
    SSet.toTop.map f (chart s t) = chart (f.app _ s) t := by
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.unit.naturality f) (op ⦋n⦌)) s
  exact congrArg (fun a => (TopCat.toSSetObjEquiv _ _ a) t) e.symm

lemma adj_eval {Y : TopCat.{0}} (f : |S| ⟶ Y) (s : S _⦋n⦌) (t : Delta n) :
    Y.toSSetObjEquiv _ (((sSetTopAdj.homEquiv S Y) f).app _ s) t = f (chart s t) := by
  rw [CategoryTheory.Adjunction.homEquiv_unit]
  rfl
lemma chart_ext {Y : TopCat.{0}} {f g : |S| ⟶ Y}
    (h : ∀ n (s : S _⦋n⦌) t, f (chart s t) = g (chart s t)) : f = g := by
  apply (sSetTopAdj.homEquiv S Y).injective
  apply NatTrans.ext
  funext l
  obtain ⟨l⟩ := l
  induction l using SimplexCategory.rec with | _ n
  apply ConcreteCategory.hom_ext
  intro s
  apply (Y.toSSetObjEquiv _).injective
  exact ContinuousMap.ext fun t => (adj_eval _ _ _).trans ((h n s t).trans (adj_eval _ _ _).symm)
lemma chart_cover (z : |S|) : ∃ n, ∃ s : S _⦋n⦌, ∃ t, chart s t = z := by
  classical
  by_contra! hz
  letI : TopologicalSpace Bool := ⊤
  let Y := TopCat.of Bool
  let f : |S| ⟶ Y := TopCat.ofHom ⟨fun x => decide (x = z),continuous_top⟩
  let g : |S| ⟶ Y := TopCat.ofHom ⟨fun _ => false,continuous_const⟩
  have e : f = g := chart_ext fun n s t => decide_eq_false (hz _ s t)
  have l : decide (z = z) = false := ConcreteCategory.congr_hom e z
  simp at l

lemma compact (S : SSet.{0}) [S.Finite] : CompactSpace |S| := by
  have e : (univ : Set |S|) = ⋃ s : S.N, range (chart s.simplex) := by
    refine eq_univ_iff_forall.mpr ?_ |>.symm
    intro z
    obtain ⟨n,s,t,rfl⟩ := chart_cover z
    obtain ⟨m,f,_,u,rfl⟩ := S.exists_nonDegenerate s
    exact mem_iUnion.mpr ⟨SSet.N.mk _ u.2,_,(chart_pre _ _ _).symm⟩
  exact ⟨e.symm ▸ isCompact_iUnion (fun s : S.N => isCompact_range (chart s.simplex).continuous)⟩

variable {P Q : Pos}
lemma finite_nerve (P : Pos) : (nerve P).Finite := by
  letI := Fintype.ofFinite P
  have : (nerve P).HasDimensionLT (Fintype.card P) := by
    constructor
    intro m l
    ext s
    simp only [SSet.mem_degenerate_iff_notMem_nonDegenerate,Set.top_eq_univ,
      Set.mem_univ,iff_true,PartialOrder.mem_nerve_nonDegenerate_iff_injective]
    intro h
    have := Fintype.card_le_of_injective _ h
    rw [Fintype.card_fin] at this;omega
  refine (nerve P).finite_of_hasDimensionLT (Fintype.card P) fun i _ => ?_
  exact Finite.of_injective (fun s : (nerve P).nonDegenerate i => s.val.obj)
    fun _ _ h => Subtype.ext (nerve.ext_of_isThin h)

-- Support, pushforward of weights, and enumeration of a finite chain.
section Simplex
variable {J K : Type} [Fintype J] [Fintype K]
abbrev Prob (J : Type) [Fintype J] := stdSimplex ℝ J
def live (x : Prob J) := setOf fun j : J => 0 < x j
lemma live_ne (x : Prob J) : (live x).Nonempty := by
  by_contra h
  have e : ∀ j, x j = 0 := fun j =>
    le_antisymm (le_of_not_gt (fun hj => h ⟨j,hj⟩)) (stdSimplex.zero_le x j)
  have := stdSimplex.sum_eq_one x
  simp [e] at this

lemma live_map (x : Prob J) (f : J → K) :
    live (stdSimplex.map f x) = f '' live x := by
  classical
  ext k
  change 0 < stdSimplex.map f x k ↔ _
  rw [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply,
    Finset.sum_pos_iff_of_nonneg (fun j _ => stdSimplex.zero_le x j)]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_image,live,mem_setOf_eq]
  exact exists_congr fun j => and_comm

lemma map_congrLive (x : Prob J) {f g : J → K} (e : ∀ j ∈ live x, f j = g j) :
    stdSimplex.map f x = stdSimplex.map g x := by
  classical
  apply stdSimplex.ext
  funext k
  rw [stdSimplex.map_coe,stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply,Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases a : j ∈ live x
  · rw [e j a]
  simp [le_antisymm (le_of_not_gt (show ¬0 < x j from a)) (stdSimplex.zero_le x j)]

lemma map_inj {f : J → K} (h : Function.Injective f) :
    Function.Injective (stdSimplex.map (S := ℝ) f) := by
  intro x y e
  obtain ⟨i,_⟩ := live_ne x
  letI : Nonempty J := ⟨i⟩
  have l (t : Prob J) : stdSimplex.map (invFun f) (stdSimplex.map f t) = t := by
    rw [stdSimplex.map_comp_apply,(leftInverse_invFun h).comp_eq_id,stdSimplex.map_id_apply]
  exact (l x).symm.trans ((congrArg _ e).trans (l y))

lemma present (x : Prob K) {f : J → K} (h : Function.Injective f)
    (s : live x ⊆ range f) : ∃ y, stdSimplex.map f y = x := by
  obtain ⟨i,hi⟩ := live_ne x
  obtain ⟨j,_⟩ := s hi
  letI : Nonempty J := ⟨j⟩
  refine ⟨stdSimplex.map (invFun f) x,?_⟩
  rw [stdSimplex.map_comp_apply]
  apply (map_congrLive x (g := _root_.id) _).trans (stdSimplex.map_id_apply x)
  intro k hk
  obtain ⟨a,rfl⟩ := s hk
  exact congrArg f (leftInverse_invFun h a)

lemma enumerate {J : Type} [PartialOrder J] [Finite J] (U : Set J)
    (h : IsChain (· ≤ ·) U) (ne : U.Nonempty) :
    ∃ n, ∃ f : Fin (n+1) ↪o J, range f = U := by
  classical
  letI : LinearOrder U := h.linearOrder
  letI : Fintype U := Fintype.ofFinite U
  have hU : Nonempty U := ne.to_subtype
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := U))
  let v := Fintype.orderIsoFinOfCardEq U e
  let f : Fin (n+1) ↪o J := ⟨⟨fun i => (v i).val,
    fun _ _ eq => v.injective (Subtype.ext eq)⟩,v.map_rel_iff⟩
  refine ⟨n,f,Subset.antisymm (range_subset_iff.mpr fun i => (v i).2) ?_⟩
  intro j hj
  exact ⟨v.symm ⟨j,hj⟩,congrArg Subtype.val (v.apply_symm_apply ⟨j,hj⟩)⟩

lemma restrict_present {J : Type} [LinearOrder J] [Fintype J] (x : Prob J) :
    ∃ m, ∃ p : Fin (m+1) ↪o J, ∃ t, stdSimplex.map p t = x ∧ range p = live x := by
  obtain ⟨m,p,e⟩ := enumerate (live x) (isChain_of_trichotomous _) (live_ne x)
  obtain ⟨t,ht⟩ := present x p.injective e.ge
  exact ⟨m,p,t,ht,e⟩
end Simplex

-- Realization of the nerve as the space of chain-supported weights.
local instance posFT (P : Pos) : Fintype P := Fintype.ofFinite P
def carrier (P : Pos) : Set (Prob P) := setOf fun x => IsChain (· ≤ ·) (live x)
abbrev Body (P : Pos) := ↥(carrier P)

lemma islive (s : (nerve P) _⦋n⦌) (t : Delta n) :
    stdSimplex.map s.obj t ∈ carrier P := by
  change IsChain (· ≤ ·) (live (stdSimplex.map s.obj t))
  rw [live_map]
  exact IsChain.mono (image_subset_range _ _) s.monotone.isChain_range
def param (s : (nerve P) _⦋n⦌) : C(Delta n, Body P) :=
  ⟨_,(stdSimplex.continuous_map s.obj).subtype_mk (islive s)⟩

def bary (P : Pos) : nerve P ⟶ TopCat.toSSet.obj (TopCat.of (Body P)) where
  app m := ↾fun s => ((TopCat.of (Body P)).toSSetObjEquiv m).symm (param (n := m.unop.len) s)
  naturality := by
    intro l m f
    apply ConcreteCategory.hom_ext
    intro s
    apply ((TopCat.of (Body P)).toSSetObjEquiv m).injective
    apply ContinuousMap.ext
    intro t
    exact Subtype.ext (stdSimplex.map_comp_apply f.unop s.obj t).symm

def weigh (P : Pos) : |nerve P| ⟶ TopCat.of (Body P) :=
  (sSetTopAdj.homEquiv _ _).symm (bary P)

lemma weigh_chart (s : (nerve P) _⦋n⦌) (t : Delta n) :
    (weigh P (chart s t) : Body P).val = stdSimplex.map s.obj t := by
  rw [← adj_eval,weigh,Equiv.apply_symm_apply]
  rfl

lemma factor {s : (nerve P) _⦋n⦌} {u : Fin (m+1) ↪o P}
    (h : range s.obj ⊆ range u) :
    ∃ f : ⦋n⦌ ⟶ ⦋m⦌, s = (nerve P).map f.op u.monotone.functor := by
  choose g e using range_subset_iff.mp h
  have mg : Monotone g := fun i j l => u.le_iff_le.mp (by rw [e,e];exact s.monotone l)
  exact ⟨SimplexCategory.mkHom ⟨g,mg⟩,nerve.ext_of_isThin (funext fun i => (e i).symm)⟩

lemma reduce_to (x : |nerve P|) {u : Fin (m+1) ↪o P}
    (h : live (weigh P x : Body P).val ⊆ range u) :
    ∃ t, chart (S := nerve P) (n := m) u.monotone.functor t = x := by
  obtain ⟨n,s,t,rfl⟩ := chart_cover x
  rw [weigh_chart,live_map] at h
  obtain ⟨k,p,z,rfl,e⟩ := restrict_present t
  let q : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom p.toOrderHom
  have hx : range ((nerve P).map q.op s).obj ⊆ range u := by
    rintro _ ⟨i,rfl⟩
    exact h ⟨p i,e ▸ mem_range_self i,rfl⟩
  obtain ⟨f,hf⟩ := factor hx
  refine ⟨_,(chart_pre _ f z).symm.trans ?_⟩
  rw [← hf]
  exact chart_pre s q z

lemma weigh_bij (P : Pos) : Bijective (weigh P) := by
  constructor
  · intro x y e
    let w : Body P := weigh P y
    obtain ⟨m,u,eu⟩ := enumerate _ w.2 (live_ne w.val)
    obtain ⟨t,rfl⟩ := reduce_to x (u := u) (by rw [e];exact eu.ge)
    obtain ⟨z,rfl⟩ := reduce_to y (u := u) eu.ge
    have he := congrArg (fun w : Body P => w.val) e
    dsimp only at he
    have eu' := weigh_chart (P := P) (n := m) u.monotone.functor
    have he := (eu' t).symm.trans (he.trans (eu' z))
    exact congrArg _ (map_inj u.injective he)
  intro w
  obtain ⟨m,u,eu⟩ := enumerate _ (show IsChain (· ≤ ·) (live (w : Body P).val) from w.2)
    (live_ne w.val)
  obtain ⟨t,he⟩ := present w.val u.injective eu.ge
  exact ⟨chart (n := m) (S := nerve P) u.monotone.functor t,
    Subtype.ext ((weigh_chart _ _).trans he)⟩

def homeo (P : Pos) : |nerve P| ≃ₜ Body P :=
  letI := finite_nerve P
  letI := compact (nerve P)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (weigh P) (weigh_bij P))
    (weigh P).hom.continuous

lemma mapped {g : P → Q} (h : Monotone g) (x : |nerve P|) :
    (homeo Q (SSet.toTop.map (nerveMap h.functor) x)).val =
      stdSimplex.map g (homeo P x).val := by
  obtain ⟨n,s,t,rfl⟩ := chart_cover x
  change (weigh Q _ : Body Q).val = stdSimplex.map g (weigh P _ : Body P).val
  rw [chart_post,weigh_chart,weigh_chart,stdSimplex.map_comp_apply]
  rfl

-- The greatest vertex and restriction of weights to a principal open.
lemma maxlive (w : Body P) : ∃ p, IsGreatest (live w.val) p := by
  obtain ⟨p,hp,k⟩ := (Set.toFinite _).exists_maximal (live_ne w.val)
  have c : IsChain (· ≤ ·) (live w.val) := w.2
  exact ⟨p,hp,fun q hq => (c.total hq hp).elim (fun e => e) (k hq)⟩
def peak (w : Body P) := (maxlive w).choose
lemma isPeak (w : Body P) : IsGreatest (live w.val) (peak w) := (maxlive w).choose_spec
lemma coord_ct (p : P) : Continuous fun w : Body P => w.val p :=
  (continuous_apply p).comp (continuous_subtype_val.comp continuous_subtype_val)
lemma peak_ct (P : Pos) : Continuous (peak (P := P)) := by
  apply upCt.mpr
  intro x
  have l : 0 < x.val (peak x) := (isPeak x).1
  filter_upwards [(coord_ct (peak x)).continuousAt.eventually (lt_mem_nhds l)] with y hy
  exact (isPeak y).2 hy
lemma peak_nat {g : P → Q} (h : Monotone g) (x : |nerve P|) :
    peak (homeo Q (SSet.toTop.map (nerveMap h.functor) x)) = g (peak (homeo P x)) := by
  have l := isPeak (homeo Q (SSet.toTop.map (nerveMap h.functor) x))
  rw [mapped h,live_map] at l
  refine l.unique ⟨mem_image_of_mem g (isPeak _).1,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact h ((isPeak _).2 hq)

def above (p : P) : Set (Body P) := peak ⁻¹' Ici p
lemma above_of (p q : P) {x : Body P} (e : p ≤ q) (h : q ∈ live x.val) : x ∈ above p :=
  e.trans ((isPeak x).2 h)
open Classical in
def cut (p : P) (x : ↥(above p)) (q : P) : ℝ := if p ≤ q then x.val.val q else 0
lemma cut_nonneg (p : P) (x : ↥(above p)) (q) : 0 ≤ cut p x q := by
  unfold cut
  split
  · exact stdSimplex.zero_le _ _
  exact le_rfl
lemma cut_total (p : P) (x : ↥(above p)) : 0 < ∑ q, cut p x q := by
  apply Finset.sum_pos_iff_of_nonneg (fun q _ => cut_nonneg _ _ _) |>.mpr
  exact ⟨peak x.val,Finset.mem_univ _,by
    rw [cut,if_pos (show p ≤ peak x.val from x.2)]
    exact (isPeak _).1⟩
lemma cut_ct (p q : P) : Continuous (fun x => cut p x q) := by
  unfold cut
  by_cases h : p ≤ q
  · simp only [if_pos h]
    exact (coord_ct q).comp continuous_subtype_val
  simp only [if_neg h];exact continuous_const

def trim (p : P) (x : ↥(above p)) : Prob P :=
  ⟨fun q => cut p x q / ∑ r, cut p x r,fun q =>
    div_nonneg (cut_nonneg _ _ _) (cut_total _ _).le,by
      rw [← Finset.sum_div,div_self (cut_total _ _).ne']⟩
lemma live_trim (p : P) (x : ↥(above p)) : live (trim p x) = live x.val.val ∩ Ici p := by
  classical
  ext q
  change 0 < cut p x q / ∑ r, cut p x r ↔ 0 < x.val.val q ∧ p ≤ q
  rw [lt_div_iff₀ (cut_total _ _),zero_mul,cut]
  by_cases h : p ≤ q <;> simp [h]
def trimBody (p : P) (x : ↥(above p)) : Body P :=
  ⟨trim p x,IsChain.mono (by rw [live_trim];exact inter_subset_left) x.val.2⟩
def trimMap (p : P) : C(↥(above p),↥(above p)) where
  toFun x := ⟨trimBody p x,above_of p (peak x.val) x.2 (by
    change _ ∈ live (trim p x)
    rw [live_trim];exact ⟨(isPeak _).1,x.2⟩)⟩
  continuous_toFun := by
    have c : Continuous fun x : ↥(above p) => ∑ q, cut p x q :=
      continuous_finsetSum _ fun i _ => cut_ct _ _
    exact (((continuous_pi fun q => (cut_ct p q).div c
      (fun x => (cut_total p x).ne')).subtype_mk _).subtype_mk _).subtype_mk _

-- Contracting the preimage of a principal open by two linear homotopies.
def mix (x y : Prob P) (t : I) : Prob P :=
  ⟨_,convex_stdSimplex ℝ P x.2 y.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)⟩
lemma mix_val (x y : Prob P) (t : I) (q : P) :
    mix x y t q = (1 - t.val)*x q + t.val*y q := rfl
lemma mix_live (x y : Prob P) (t : I) :
    live (mix x y t) ⊆ live x ∪ live y := by
  intro q h
  by_contra e
  have a : x q = 0 := le_antisymm (le_of_not_gt fun h => e (Or.inl h)) (stdSimplex.zero_le _ _)
  have b : y q = 0 := le_antisymm (le_of_not_gt fun h => e (Or.inr h)) (stdSimplex.zero_le _ _)
  change 0 < mix x y t q at h
  simp [mix_val,a,b] at h

lemma mix_above (p : P) (x y : ↥(above p)) (t : I)
    (h : IsChain (· ≤ ·) (live x.val.val ∪ live y.val.val)) :
    ∃ z : ↥(above p), z.val.val = mix x.val.val y.val.val t := by
  let z : Body P := ⟨mix x.val.val y.val.val t,IsChain.mono (mix_live _ _ _) h⟩
  refine ⟨⟨z,?_⟩,rfl⟩
  rcases t.2.1.eq_or_lt with e|e
  · apply above_of _ _ (show p ≤ peak x.val from x.2)
    change 0 < mix x.val.val y.val.val t _
    rw [mix_val,← e]
    simpa using (show 0 < x.val.val (peak x.val) from (isPeak x.val).1)
  apply above_of _ _ (show p ≤ peak y.val from y.2)
  change 0 < mix x.val.val y.val.val t _
  rw [mix_val]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (stdSimplex.zero_le _ _))
    (mul_pos e (isPeak y.val).1)

lemma straight (p : P) (f g : C(↥(above p),↥(above p)))
    (h : ∀ x, IsChain (· ≤ ·) (live (f x).val.val ∪ live (g x).val.val)) :
    f.Homotopic g := by
  choose z e using fun w : I × ↥(above p) => mix_above p (f w.2) (g w.2) w.1 (h w.2)
  have c : Continuous z := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun w => (z w).val.val)
    simp_rw [e]
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro q
    change Continuous fun w : I × ↥(above p) => mix (f w.2).val.val (g w.2).val.val w.1 q
    simp_rw [mix_val]
    have ct : Continuous fun w : I × ↥(above p) => w.1.val :=
      continuous_subtype_val.comp continuous_fst
    have aux (u : C(↥(above p),↥(above p))) : Continuous fun w : I × ↥(above p) =>
        (u w.2).val.val q :=
      (coord_ct q).comp (continuous_subtype_val.comp (u.continuous.comp continuous_snd))
    exact ((continuous_const.sub ct).mul (aux f)).add (ct.mul (aux g))
  refine ⟨⟨⟨z,c⟩,fun x => Subtype.ext (Subtype.ext ?_),fun x => Subtype.ext (Subtype.ext ?_)⟩⟩
  · apply (e (0,x)).trans
    exact stdSimplex.ext (funext fun q => by simp [mix_val])
  · apply (e (1,x)).trans
    exact stdSimplex.ext (funext fun q => by simp [mix_val])

lemma contractAbove (p : P) : ContractibleSpace ↥(above p) := by
  classical
  have e : live (stdSimplex.vertex (S := ℝ) p) = {p} := by
    ext q
    change 0 < stdSimplex.vertex (S := ℝ) p q ↔ q = p
    by_cases a : q = p <;> simp [Pi.single_apply,a]
  let v : Body P := ⟨stdSimplex.vertex p,show IsChain (· ≤ ·) (live (stdSimplex.vertex p)) by
    rw [e];exact IsChain.singleton⟩
  let w : ↥(above p) := ⟨v,above_of p p le_rfl (e.ge (mem_singleton p))⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨w,(straight p _ (trimMap p) ?_).trans
    (straight p _ _ ?_)⟩
  · intro x
    change IsChain (· ≤ ·) (live x.val.val ∪ live (trim p x))
    rw [live_trim,union_eq_self_of_subset_right inter_subset_left]
    exact x.val.2
  intro x
  change IsChain (· ≤ ·) (live (trim p x) ∪ live (stdSimplex.vertex p))
  rw [e,live_trim,union_comm,singleton_union]
  exact (show IsChain (· ≤ ·) (live x.val.val ∩ Ici p) from
    IsChain.mono inter_subset_left x.val.2).insert (fun _ h _ => Or.inl h.2)

-- Induction on finite spaces and the natural weak equivalence.
section
variable {Y : Type} [PartialOrder Y] [TopologicalSpace Y] [Topology.IsUpperSet Y] [Finite Y]
lemma good_principal {f : X → Y} (cf : Continuous f)
    (c : ∀ y, ContractibleSpace ↥(f ⁻¹' Ici y)) : Good f := by
  suffices ∀ n, Nat.card Y ≤ n → Good f from this _ le_rfl
  intro n h
  induction n using Nat.strong_induction_on generalizing Y X with
  | h n ih =>
    by_cases hmin : ∃ i : Y, ∀ y, i ≤ y
    · obtain ⟨i,hi⟩ := hmin
      have : ContractibleSpace Y := (contractible_iff_id_nullhomotopic _).mpr
        ⟨i,(continuous_le_homotopy _ _ (fun x => hi x)).symm⟩
      have pre : f ⁻¹' Ici i = univ := eq_univ_iff_forall.mpr (fun x => hi _)
      have hx := c i
      rw [pre] at hx
      have : ContractibleSpace X := (Homeomorph.Set.univ X).contractibleSpace_iff.mp hx
      exact good_contr cf
    apply good_cover cf Ici iciOpen (fun y => ⟨y,le_rfl⟩)
    intro A ha _
    let U : Set Y := setOf fun y => ∀ i ∈ A, i ≤ y
    have less : Nat.card U < n := by
      apply lt_of_lt_of_le _ h
      rw [Nat.card_coe_set_eq,← ncard_univ]
      refine ncard_lt_ncard ?_
      obtain ⟨i,hi⟩ := ha
      exact ⟨subset_univ _,fun b => hmin ⟨i,fun y => b (mem_univ y) i hi⟩⟩
    refine ih _ less (Y := U) (X := ↥(f ⁻¹' U)) (f := onSet f U)
      ((cf.comp continuous_subtype_val).subtype_mk _) ?_ le_rfl
    intro u
    let e : ↥((onSet f U) ⁻¹' Ici u) ≃ₜ ↥(f ⁻¹' Ici u.val) := {
      toFun := fun x => ⟨x.val.val,x.2⟩
      invFun := fun x => ⟨⟨x.val,fun i hi => (u.2 i hi).trans x.2⟩,x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.contractibleSpace_iff.mpr (c _)
end

def last (P : Pos) : |nerve P| → P := peak ∘ homeo P
lemma last_good (P : Pos) : Good (last P) := by
  have w := good_principal (peak_ct P) (contractAbove (P := P))
  let h := homeo P
  refine Good.source ((peak_ct P).comp h.continuous) (i := h.symm) ?_ ?_
  · have e : (⟨h.symm,h.symm.continuous⟩ : C(Body P,|nerve P|)).comp ⟨h,h.continuous⟩ = ContinuousMap.id _ :=
      ContinuousMap.ext h.symm_apply_apply
    exact ⟨h.symm.continuous,⟨h,h.continuous⟩, e.symm ▸ Homotopic.refl _⟩
  have e : last P ∘ h.symm = peak := funext fun x => congrArg peak (h.apply_symm_apply x)
  rw [e];exact w
end Realize

-- Assembly of the three natural transformations.
def Space.diagram (A : Space) : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (A.obj n.unop.len)
  map f := TopCat.ofHom ⟨_,A.ct f.unop.toOrderHom⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => A.D.ident _
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => (A.D.comp _ _ _).symm

def SimPos.asSpace (P : SimPos) : Space where
  obj n := P.obj n
  D := P.D
  ct p := ctMono.mpr (P.mono p)
def SimPos.simplices (P : SimPos) : SimplicialObject SSet.{0} where
  obj n := nerve (P.obj n.unop.len)
  map f := nerveMap (P.mono f.unop.toOrderHom).functor
  map_id n := by
    apply NatTrans.ext;funext m
    apply ConcreteCategory.hom_ext;intro x
    exact nerve.ext_of_isThin (funext fun i => P.D.ident _)
  map_comp f g := by
    apply NatTrans.ext;funext m
    apply ConcreteCategory.hom_ext;intro x
    exact nerve.ext_of_isThin (funext fun i => (P.D.comp _ _ _).symm)
def SimPos.mccord (P : SimPos) :
    levelwiseRealization P.simplices ⟶ P.asSpace.diagram where
  app n := TopCat.ofHom ⟨_,(Realize.last_good (P.obj n.unop.len)).1⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x =>
    Realize.peak_nat (P.mono f.unop.toOrderHom) x
def Approx.arrow (E : Approx A) : A.Thick.diagram ⟶ E.toSimPos.asSpace.diagram where
  app n := TopCat.ofHom ⟨_,E.ct n.unop.len⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => E.nat f.unop.toOrderHom x

def forgetThick (X : SimplicialObject TopCat.{0}) :
    (Spatial X).Thick.diagram ⟶ X where
  app n := TopCat.ofHom ⟨_,((Spatial X).proj_good n.unop.len).1⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => rfl

lemma result (X : SimplicialObject TopCat.{0}) (h : ∀ n, IsFiniteCWComplex (X.obj n)) :
    ∃ Y : SimplicialObject SSet.{0}, (∀ n, (Y.obj n).Finite) ∧
      ZigZagLevelwiseWeakEquivalent (levelwiseRealization Y) X := by
  obtain ⟨D⟩ := chain_exists (spatialNice X h)
  let P := D.model.toSimPos
  exact ⟨P.simplices,fun n => Realize.finite_nerve (P.obj n.unop.len),
    .trans _ P.asSpace.diagram _ (.rel _ _ ⟨P.mccord,fun n =>
      (Realize.last_good (P.obj n.unop.len)).weak⟩)
      (.trans _ (Spatial X).Thick.diagram _ (.symm _ _ (.rel _ _ ⟨D.model.arrow,
        fun n => (D.works n.unop.len).weak⟩))
        (.rel _ _ ⟨forgetThick X,fun n => ((Spatial X).proj_good n.unop.len).weak⟩))⟩
end Arone
end
end OMA.S_mo_338660

theorem OMA.solution : type_of% @OMA.S_mo_338660.main := by
  exact OMA.S_mo_338660.Arone.result
