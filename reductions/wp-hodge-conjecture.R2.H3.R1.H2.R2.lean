import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Zorn

/-!
# Intermediate Hodge support via countable closed covers and finite samples

Reduction wp-hodge-conjecture.R2.H3.R1.H2.R2. Credit: @William7743.
This file uses the statement and the parent step in PR 172811.
Reused proof fragments are credited by source links below.

H1 is the unsolved Hodge input. Each closed cochain detecting the
input must see cycles arbitrarily near a compact K, which can depend
on the cochain. K has a countable closed cover. The base need not be
closed. Outside it the double points have zero (2k-1)-measure.
For each patch with the base adjoined, and each linear projection,
there must be a degree at which every test on at most the dimension
of that homogeneous space fails to determine the polynomial. There
is no bound on the number of patches or a common degree. The cycles
can vary and need not represent the original class.

H2, H3 and H4 are separate topology inputs. They concern two-open
subdivision with the boundary correction, relative chains near an
algebraic set, and moving cycles near a null set enlarged by an
algebraic set. None of them asks for any Hodge class or any support
drop. They are left explicit here. The proof below passes from
sample tests to algebraic envelopes by eliminating rows, and from
a countable cover to one supported representative by a minimal
compact carrier argument. In particular the pieces split off with
boundaries on the base, so it is important to separate the original
class by a cochain vanishing on all small chains modulo boundaries.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal MeasureTheory

/-- The degree is chosen before the finite sample. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ K ⊆ X, IsCompact K ∧
    (∃ B ⊆ X, ∃ F : ℕ → Set (HSpace n),
      (∀ i, IsClosed (F i) ∧ F i ⊆ X) ∧ (∀ x ∈ K, ∃ i, x ∈ F i) ∧
      (∀ i l, i ≠ l → μH[((2*k-1 : ℕ) : ℝ)] ((K ∩ F i ∩ F l) \ B) = 0) ∧
      ∀ i (L : Fin (j+2) → Fin (n+1) → ℂ), ∃ e : ℕ,
      ∀ A : Finset (Fin (n+1) → ℂ),
        (∀ z ∈ A, z ≠ 0 ∧ projPt z ∈ B ∪ F i) →
        A.card ≤ Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (j+2)) ℂ e) →
        ∃ p : MvPolynomial (Fin (j+2)) ℂ, p ≠ 0 ∧ p.IsHomogeneous e ∧
          ∀ z ∈ A, MvPolynomial.eval (fun q => ∑ r, L q r * z r) p = 0) ∧
    ∀ W, IsOpen W → K ⊆ W →
      ∃ a : Chain (2*k) (HSpace n), ChainIn (X ∩ W) a ∧ IsCycle a ∧ φ a ≠ 0

/-- Subdivide a relative chain into two open sets. The chain on T
accounts for the subdivision homotopy applied to its boundary. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X T U V : Set (HSpace n)), IsOpen U → IsOpen V →
    ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ (U ∪ V)) a → ChainIn T (boundary m a) →
      ∃ c d : Chain (m+1) (HSpace n), ChainIn (X ∩ U) c ∧ ChainIn (X ∩ V) d ∧
        ChainIn T (boundary m (c+d)) ∧
        ∃ e, ChainIn T e ∧ ∃ b, ChainIn X b ∧ boundary (m+1) b = a - (c+d) - e

/-- Relative movement inside an ambient projective set, with no
smoothness assumption on either algebraic set. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (X T : Set (HSpace n)), ProjAlg n X → T ⊆ X → ProjAlg n T →
    ∃ V, IsOpen V ∧ T ⊆ V ∧
      ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ V) a → ChainIn T (boundary m a) →
        ∃ c, ChainIn T c ∧ ∃ b, ChainIn X b ∧ boundary (m+1) b = a - c

/-- One neighborhood for all cycles, with the filling constrained to
the prescribed open set. R can be nonclosed and dense in D. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (X T D U R : Set (HSpace n)), ProjAlg n X → T ⊆ X → ProjAlg n T →
    IsCompact D → D ⊆ X → R ⊆ D → IsOpen U → T ⊆ U → D ⊆ U →
    μH[((m+1 : ℕ) : ℝ)] (R \ T) = 0 →
    ∃ O, IsOpen O ∧ T ⊆ O ∧ R ⊆ O ∧
      ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ O) a → IsCycle a →
        ∃ c, ChainIn T c ∧ ∃ b, ChainIn (X ∩ U) b ∧ boundary (m+1) b = a - c

section Separation
variable {E : Type} [TopologicalSpace E] [T2Space E] {K A B : Set E}

/-- If no continuum meets both closed sets, the compact space splits
    into two compact pieces separating them. -/
lemma compact_split (hk : IsCompact K) (ha : IsClosed A) (hb : IsClosed B)
    (no : ∀ C : Set E, C ⊆ K → IsCompact C → IsPreconnected C →
      (C ∩ A).Nonempty → (C ∩ B).Nonempty → False) :
    ∃ P Q : Set E, IsCompact P ∧ IsCompact Q ∧ P ∪ Q = K ∧ Disjoint P Q ∧
      Disjoint P B ∧ Disjoint Q A := by
  classical
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let π : ↥K → ConnectedComponents ↥K := ConnectedComponents.mk
  let v : ↥K → E := Subtype.val
  have cp : Continuous π := ConnectedComponents.continuous_coe
  have cv : Continuous v := continuous_subtype_val
  have ah := ((ha.preimage cv).isCompact.image cp).isClosed
  have bh := ((hb.preimage cv).isCompact.image cp).isClosed
  have sub : π '' (v ⁻¹' A) ⊆ (π '' (v ⁻¹' B))ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    apply no (v '' connectedComponent x)
    · rintro _ ⟨p,_,rfl⟩
      exact p.property
    · exact isClosed_connectedComponent.isCompact.image cv
    · exact isPreconnected_connectedComponent.image _ cv.continuousOn
    · exact ⟨v x,⟨x,mem_connectedComponent,rfl⟩,hx⟩
    exact ⟨v y,⟨y,ConnectedComponents.coe_eq_coe'.mp eq,rfl⟩,hy⟩
  obtain ⟨U,hU,h1,h2⟩ := exists_clopen_of_closed_subset_open ah bh.isOpen_compl sub
  have cl := hU.preimage cp
  refine ⟨v '' (π ⁻¹' U),v '' (π ⁻¹' U)ᶜ,cl.isClosed.isCompact.image cv,
    cl.compl.isClosed.isCompact.image cv,?_,?_,?_,?_⟩
  · rw [← Set.image_union,union_compl_self,image_univ]
    exact Subtype.range_val
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have h : y = x := Subtype.ext eq
    exact hy (h.symm ▸ hx)
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact h2 hx ⟨x,h,rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact hx (h1 ⟨x,h,rfl⟩)

variable [NormalSpace E]

/-- A closed set containing x and another closed set disjoint from
    it in the same continuum admit a smaller continuum meeting the
    first, escaping it, and missing the second. -/
lemma bump (hk : IsCompact K) (conn : IsPreconnected K)
    (ha : IsClosed A) (hb : IsClosed B) (dis : Disjoint A B)
    (hitA : (K ∩ A).Nonempty) (hitB : (K ∩ B).Nonempty) :
    ∃ C : Set E, C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧
      (C ∩ A).Nonempty ∧ ¬ C ⊆ A ∧ Disjoint C B := by
  obtain ⟨U,V,hu,hv,au,bv,uv⟩ := normal_separation ha hb dis
  by_contra h
  have no (C : Set E) (sub : C ⊆ K \ V) (comp : IsCompact C)
      (conn : IsPreconnected C) (ca : (C ∩ A).Nonempty) (co : (C ∩ Uᶜ).Nonempty) :
      False := by
    obtain ⟨z,hz,nz⟩ := co
    exact h ⟨C,fun _ hx => (sub hx).1,comp,conn,ca,fun e => nz (au (e hz)),
      Set.disjoint_left.mpr fun _ hx y => (sub hx).2 (bv y)⟩
  obtain ⟨P,Q,hp,hq,eq,pq,po,qa⟩ := compact_split (hk.diff hv) ha hu.isClosed_compl no
  have pu : P ⊆ U := fun _ hx =>
    not_not.mp (fun hn => Set.disjoint_left.mp po hx hn)
  have cov : K ⊆ P ∪ (Q ∪ Uᶜ) := by
    intro x hx
    by_cases hxu : x ∈ U
    · have e : x ∈ K \ V := ⟨hx,Set.disjoint_left.mp uv hxu⟩
      rw [← eq] at e
      exact e.imp_right Or.inl
    exact .inr (.inr hxu)
  have sp := (isPreconnected_iff_subset_of_fully_disjoint_closed hk.isClosed).mp conn
    P (Q ∪ Uᶜ) hp.isClosed (hq.isClosed.union hu.isClosed_compl) cov
    (disjoint_union_right.mpr ⟨pq,po⟩)
  rcases sp with hp'|hq'
  · obtain ⟨x,hx,b⟩ := hitB
    exact Set.disjoint_left.mp uv (pu (hp' hx)) (bv b)
  obtain ⟨x,hx,a⟩ := hitA
  exact (hq' hx).elim (fun q => Set.disjoint_left.mp qa q a) (fun u => u (au a))


/-- Sierpiński's countable closed partition theorem, in the compact case.
    The index sets can be empty. -/
theorem one_piece (hk : IsCompact K) (conn : IsPreconnected K)
    (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i)) (cov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (dis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    ∃ i, K ⊆ F i := by
  classical
  by_contra hn
  let H := {C : Set E // C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧ ∀ i, ¬ C ⊆ F i}
  have initial : H := ⟨K,Subset.rfl,hk,conn,fun i sub => hn ⟨i,sub⟩⟩
  have step (n : ℕ) (C : H) : ∃ D : H, D.val ⊆ C.val ∧ Disjoint D.val (F n) := by
    by_cases meet : (C.val ∩ F n).Nonempty
    · obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (C.property.2.2.2 n)
      obtain ⟨i,hi⟩ := cov x (C.property.1 hx)
      have ne : i ≠ n := fun h => nx (h ▸ hi)
      obtain ⟨D,sub,dcomp,dconn,hit,esc,avoid⟩ := bump C.property.2.1 C.property.2.2.1
        (cl i) (cl n) (dis i n ne) ⟨x,hx,hi⟩ meet
      have bad (l : ℕ) (e : D ⊆ F l) : False := by
        by_cases eq : i = l
        · exact esc (eq.symm ▸ e)
        obtain ⟨y,hy,iy⟩ := hit
        exact Set.disjoint_left.mp (dis i l eq) iy (e hy)
      exact ⟨⟨D,sub.trans C.property.1,dcomp,dconn,bad⟩,sub,avoid⟩
    exact ⟨C,Subset.rfl,not_not.mp (mt not_disjoint_iff_nonempty_inter.mp meet)⟩
  choose next hstep using step
  let c : ℕ → H := Nat.rec initial next
  have hsub (i : ℕ) : (c (i+1)).val ⊆ (c i).val := (hstep i (c i)).1
  have ne (i : ℕ) : (c i).val.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.not_subset.mp ((c i).property.2.2.2 0)
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (c i).val) hsub ne (c 0).property.2.1 (fun i => (c i).property.2.1.isClosed)
  obtain ⟨n,hnx⟩ := cov x ((c 0).property.1 (mem_iInter.mp hx 0))
  exact Set.disjoint_left.mp (hstep n (c n)).2 (mem_iInter.mp hx (n+1)) hnx


lemma two_patches (hk : IsCompact K) (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ F i) (none : ∀ i, ¬ K ⊆ F i) :
    ∃ (i : ℕ) (U V : Set E), IsOpen U ∧ IsOpen V ∧ (K ∩ U).Nonempty ∧
      (K ∩ V).Nonempty ∧ K ∩ closure U ⊆ F i ∧ Disjoint (closure V) (F i) := by
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  obtain ⟨x,hx,_⟩ := Set.not_subset.mp (none 0)
  let _ : Nonempty ↥K := ⟨⟨x,hx⟩⟩
  let Y (i : ℕ) := (Subtype.val : ↥K → E) ⁻¹' F i
  have union : ⋃ i, Y i = univ := Set.eq_univ_of_forall fun p =>
    mem_iUnion.mpr (cov p.val p.property)
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => (cl i).preimage continuous_subtype_val) union
  obtain ⟨W,hW,e⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Y i))
  have aw : a.val ∈ W := show a ∈ Subtype.val ⁻¹' W from e.symm ▸ ha
  obtain ⟨U,hu,au,uw⟩ := (isCompact_singleton (x := a.val)).exists_isOpen_closure_subset
    (hW.mem_nhdsSet.mpr (singleton_subset_iff.mpr aw))
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp (none i)
  obtain ⟨V,hv,bv,vf⟩ := (isCompact_singleton (x := b)).exists_isOpen_closure_subset
    ((cl i).isOpen_compl.mem_nhdsSet.mpr (singleton_subset_iff.mpr nb))
  refine ⟨i,U,V,hu,hv,⟨a.val,a.property,au (mem_singleton _)⟩,⟨b,hb,bv (mem_singleton _)⟩,
    ?_,Set.disjoint_left.mpr fun _ h => vf h⟩
  rintro z ⟨hz,zu⟩
  have hz' : (⟨z,hz⟩ : ↥K) ∈ (Subtype.val : ↥K → E) ⁻¹' W := uw zu
  rw [e] at hz'
  exact (show (⟨z,hz⟩ : ↥K) ∈ Y i from interior_subset hz')

/-- Every neighborhood of the pairwise intersections on the middle
    strip contains the overlap of a closed cut between the patches. -/
theorem shrink_overlap (hk : IsCompact K) (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ F i) (i : ℕ) (U V : Set E)
    (hu : IsOpen U) (hv : IsOpen V) (left : K ∩ closure U ⊆ F i)
    (right : Disjoint (closure V) (F i)) (O : Set E) (ho : IsOpen O)
    (all : ∀ a b, a ≠ b → K \ (U ∪ V) ∩ F a ∩ F b ⊆ O) :
    ∃ P Q : Set E, IsCompact P ∧ IsCompact Q ∧ P ⊆ K \ V ∧ Q ⊆ K \ U ∧
      P ∪ Q = K ∧ P ∩ Q ⊆ O := by
  let D := K \ (U ∪ V)
  have hd : IsCompact D := hk.diff (hu.union hv)
  let T := D \ O
  let G (a : ℕ) := T ∩ F a
  have ht : IsCompact T := hd.diff ho
  have dis (a b : ℕ) (ne : a ≠ b) : Disjoint (G a) (G b) := by
    rw [Set.disjoint_left]
    rintro x ⟨h,ha⟩ ⟨_,hb⟩
    exact h.2 (all a b ne ⟨⟨h.1,ha⟩,hb⟩)
  have inhib (C : Set E) (ct : C ⊆ T) (hc : IsCompact C) (con : IsPreconnected C)
      (cu : (C ∩ closure U).Nonempty) (cv : (C ∩ closure V).Nonempty) : False := by
    have hits (x : E) (hx : x ∈ C) : ∃ a, x ∈ G a := by
      obtain ⟨a,ha⟩ := cov x (ct hx).1.1
      exact ⟨a,ct hx,ha⟩
    obtain ⟨l,sub⟩ := one_piece hc con G (fun a => ht.isClosed.inter (cl a)) hits dis
    obtain ⟨x,hx,h⟩ := cu
    have eq : i = l := by
      by_contra ne
      exact Set.disjoint_left.mp (dis i l ne) ⟨ct hx,left ⟨(ct hx).1.1,h⟩⟩ (sub hx)
    subst l
    obtain ⟨y,hy,hv'⟩ := cv
    exact Set.disjoint_left.mp right hv' (sub hy).2
  obtain ⟨A,B,ha,hb,eq,ab,av,bu⟩ := compact_split ht isClosed_closure isClosed_closure inhib
  have ca := (hk.isClosed.inter (isClosed_closure (s := U))).union ha.isClosed
  have cb := (hk.isClosed.inter (isClosed_closure (s := V))).union hb.isClosed
  have sep : Disjoint ((K ∩ closure U) ∪ A) ((K ∩ closure V) ∪ B) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨right.symm.mono left inter_subset_right,
        bu.symm.mono_left inter_subset_right⟩,
       disjoint_union_right.mpr ⟨av.mono_right inter_subset_right,ab⟩⟩
  obtain ⟨L,R,hl,hr,al,br,lr⟩ := normal_separation ca cb sep
  have ul {x} (hx : x ∈ K) (h : x ∈ U) : x ∈ L := al (.inl ⟨hx,subset_closure h⟩)
  have vr {x} (hx : x ∈ K) (h : x ∈ V) : x ∈ R := br (.inl ⟨hx,subset_closure h⟩)
  refine ⟨K \ R,K \ L,hk.diff hr,hk.diff hl,
    fun _ h => ⟨h.1,fun hv => h.2 (vr h.1 hv)⟩,
    fun _ h => ⟨h.1,fun hu => h.2 (ul h.1 hu)⟩,?_,?_⟩
  · apply Subset.antisymm (union_subset sdiff_subset sdiff_subset)
    intro x hx
    by_cases h : x ∈ L
    · exact .inl ⟨hx,Set.disjoint_left.mp lr h⟩
    exact .inr ⟨hx,h⟩
  · rintro x ⟨⟨hx,nr⟩,_,nl⟩
    by_contra hno
    have mid : x ∈ T := ⟨⟨hx,fun h =>
      h.elim (fun h => nl (ul hx h)) (fun h => nr (vr hx h))⟩,hno⟩
    rw [← eq] at mid
    exact mid.elim (fun a => nl (al (.inr a))) (fun b => nr (br (.inr b)))


omit [NormalSpace E] in
lemma min_persistent (P : Set E → Prop) (hk : IsCompact K)
    (hp : (∀ U : Set E, IsOpen U → K ⊆ U → P U)) :
    ∃ T ⊆ K, IsCompact T ∧ (∀ U : Set E, IsOpen U → T ⊆ U → P U) ∧
      ∀ L, L ⊆ T → IsCompact L → ¬ T ⊆ L → ¬ (∀ U : Set E, IsOpen U → L ⊆ U → P U) := by
  classical
  let S : Set (Set E) := {C | IsCompact C ∧ (∀ U : Set E, IsOpen U → C ⊆ U → P U)}
  have chain (s : Set (Set E)) (hs : s ⊆ S) (h : IsChain (· ⊆ ·) s)
      (ne : s.Nonempty) : ∃ L ∈ S, ∀ C ∈ s, L ⊆ C := by
    let _ : Nonempty ↥s := ne.to_subtype
    let u : ↥s → Set E := Subtype.val
    have cu (a : ↥s) : IsCompact (u a) := (hs a.property).1
    refine ⟨⋂ a, u a,⟨?_,?_⟩,fun C hc => iInter_subset u ⟨C,hc⟩⟩
    · exact (cu (Classical.arbitrary ↥s)).of_isClosed_subset
        (isClosed_iInter fun a => (cu a).isClosed) (iInter_subset u _)
    intro U op sub
    by_contra bad
    have meets (a : ↥s) : (u a \ U).Nonempty := by
      obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (fun hl => bad ((hs a.property).2 _ op hl))
      exact ⟨x,hx,nx⟩
    have down : Directed (· ⊇ ·) (fun a : ↥s => u a \ U) := by
      intro a b
      rcases h.total a.property b.property with le|le
      · exact ⟨a,Subset.rfl,fun _ hx => ⟨le hx.1,hx.2⟩⟩
      exact ⟨b,fun _ hx => ⟨le hx.1,hx.2⟩,Subset.rfl⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ down meets (fun a => (cu a).diff op) (fun a => ((cu a).diff op).isClosed)
    exact (mem_iInter.mp hx (Classical.arbitrary ↥s)).2
      (sub (mem_iInter.mpr fun a => (mem_iInter.mp hx a).1))
  obtain ⟨T,sub,min⟩ := zorn_superset_nonempty S chain K ⟨hk,hp⟩
  exact ⟨T,sub,min.1.1,min.1.2,fun L le hc no per => no (min.2 ⟨hc,per⟩ le)⟩

/-- Shrink neighborhoods of a compact closed cut while retaining the
    assigned parent neighborhoods and forcing the overlap into O. -/
lemma refine_open {P Q U V O : Set E} (p : IsCompact P) (q : IsCompact Q)
    (u : IsOpen U) (v : IsOpen V) (op : IsOpen O)
    (pu : P ⊆ U) (qv : Q ⊆ V) (overlap : P ∩ Q ⊆ O) :
    ∃ L R : Set E, IsOpen L ∧ IsOpen R ∧ P ⊆ L ∧ Q ⊆ R ∧ L ⊆ U ∧ R ⊆ V ∧
      L ∩ R ⊆ O := by
  have dis : Disjoint (P \ O) (Q \ O) := Set.disjoint_left.mpr
    fun _ hp hq => hp.2 (overlap ⟨hp.1,hq.1⟩)
  obtain ⟨A,B,ha,hb,pa,qb,ab⟩ := normal_separation (p.diff op).isClosed (q.diff op).isClosed dis
  refine ⟨U ∩ (A ∪ O),V ∩ (B ∪ O),u.inter (ha.union op),v.inter (hb.union op),
    ?_,?_,inter_subset_left,inter_subset_left,?_⟩
  · intro x hx
    exact ⟨pu hx,or_iff_not_imp_right.mpr fun h => pa ⟨hx,h⟩⟩
  · intro x hx
    exact ⟨qv hx,or_iff_not_imp_right.mpr fun h => qb ⟨hx,h⟩⟩
  rintro x ⟨⟨_,a⟩,_,b⟩
  by_contra h
  exact Set.disjoint_left.mp ab (a.resolve_right h) (b.resolve_right h)

end Separation

section Sampling
open Module MvPolynomial

/-- At most dim V tests suffice to cut out the common kernel in V. -/
lemma samples {I M : Type} [AddCommGroup M] [Module ℂ M]
    (S : Set I) (f : I → M →ₗ[ℂ] ℂ)
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] :
    ∃ A : Finset I, (∀ i ∈ A, i ∈ S) ∧ A.card ≤ finrank ℂ V ∧
      ∀ x ∈ V, (∀ i ∈ A, f i x = 0) → ∀ i ∈ S, f i x = 0 := by
  classical
  suffices h : ∀ t : ℕ, ∀ W : Submodule ℂ M, W ≤ V → finrank ℂ W ≤ t →
      ∃ A : Finset I, (∀ i ∈ A, i ∈ S) ∧ A.card ≤ t ∧
        ∀ x ∈ W, (∀ i ∈ A, f i x = 0) → ∀ i ∈ S, f i x = 0 from
    h _ _ le_rfl le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro W wv le
    by_cases zero : ∀ x ∈ W, ∀ i ∈ S, f i x = 0
    · exact ⟨∅,by simp,by simp,fun x hx _ => zero x hx⟩
    push Not at zero
    obtain ⟨x,hx,i,hi,nz⟩ := zero
    let Z := W ⊓ LinearMap.ker (f i)
    have lt : Z < W := lt_of_le_not_ge inf_le_left (fun h => nz ((h hx).2))
    let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le wv
    have less := (Submodule.finrank_lt_finrank_of_lt lt).trans_le le
    obtain ⟨A,ins,card,kill⟩ := ih _ less Z (lt.le.trans wv) le_rfl
    refine ⟨insert i A,?_,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact hi
      exact ins u hu
    · exact (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ card).trans (Nat.succ_le_iff.mpr less))
    intro y hy vanish
    exact kill y ⟨hy,vanish i (Finset.mem_insert_self _ _)⟩
      (fun u hu => vanish u (Finset.mem_insert_of_mem hu))

variable {n j : ℕ}

/-- Sample-dependent equations of one degree give a single nonzero
equation of that degree, including when the patch is empty. -/
theorem interpolate (S : Set (HSpace n)) (L : Fin (j+2) → Fin (n+1) → ℂ) (e : ℕ)
    (test : ∀ A : Finset (Fin (n+1) → ℂ),
      (∀ z ∈ A, z ≠ 0 ∧ projPt z ∈ S) →
      A.card ≤ finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e) →
      ∃ p : MvPolynomial (Fin (j+2)) ℂ, p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z ∈ A, eval (fun q => ∑ r, L q r * z r) p = 0) :
    ∃ p : MvPolynomial (Fin (j+2)) ℂ, p ≠ 0 ∧ p.IsHomogeneous e ∧
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ S →
        eval (fun q => ∑ r, L q r * z r) p = 0 := by
  let V := homogeneousSubmodule (Fin (j+2)) ℂ e
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let f (z : Fin (n+1) → ℂ) :=
    (aeval (R:=ℂ) (fun q => ∑ r, L q r * z r)).toLinearMap
  have ev (z) (p) : f z p = eval (fun q => ∑ r, L q r * z r) p :=
    congrFun (aeval_eq_eval _) p
  obtain ⟨A,ins,card,all⟩ := samples {z | z ≠ 0 ∧ projPt z ∈ S} f V
  obtain ⟨p,np,hp,van⟩ := test A ins card
  refine ⟨p,np,hp,fun z nz hz => ?_⟩
  rw [← ev]
  exact all p hp (fun y hy => (ev y p).trans (van y hy)) z ⟨nz,hz⟩

end Sampling

section Projection
open MvPolynomial
variable {n j : ℕ}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

variable {e : ℕ} {Y : Set (HSpace n)} {P Q : MvPolynomial (Fin (n + 1)) ℂ}

lemma column (z : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (fun l => projPt z (l,i)) = (star (z i) / ∑ a, z a * star (z a)) • z := by
  funext l
  simp only [projPt, Pi.smul_apply, smul_eq_mul]
  ring

lemma vanishes (hp : P.IsHomogeneous e) {z w : Fin (n + 1) → ℂ}
    (nz : z ≠ 0) (eq : projPt z = projPt w) (van : eval w P = 0) : eval z P = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! fail
    exact nz (funext fail)
  have nc := div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' nz)
  have ez : eval (fun l => projPt z (l,i)) P = 0 := by
    rw [eq, column, eval_smul hp, van, mul_zero]
  rw [column, eval_smul hp] at ez
  exact (mul_eq_zero.mp ez).resolve_left (pow_ne_zero e nc)

/-- Choose a direction on which the projected equation is nonzero.
A pivot in that direction lets us discard one row without introducing
a common zero on the original variety. -/
lemma discard_row {r : ℕ} (jr : j+1 ≤ r)
    (rel : ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          eval (fun q => ∑ r, L q r * z r) p = 0)
    (G : Fin (r+1) → Fin (n+1) → ℂ)
    (ok : ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ i, (∑ a, G i a * z a) ≠ 0) :
    ∃ H : Fin r → Fin (n+1) → ℂ,
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∃ i, (∑ a, H i a * z a) ≠ 0 := by
  classical
  let f : Fin (j+2) ↪ Fin (r+1) := Fin.castLEEmb (Nat.succ_le_succ jr)
  obtain ⟨d,p,np,hp,van⟩ := rel (G ∘ f)
  obtain ⟨v,hv⟩ : ∃ v : Fin (j+2) → ℂ, eval v (p * MvPolynomial.X 0) ≠ 0 := by
    by_contra! kill
    exact (mul_ne_zero np (MvPolynomial.X_ne_zero 0))
      (MvPolynomial.funext fun v => (kill v).trans (map_zero _).symm)
  rw [map_mul,eval_X] at hv
  let w := Function.extend f v (fun _ => (0 : ℂ))
  let b := f 0
  have wf (i) : w (f i) = v i := f.injective.extend_apply _ _ _
  have wb : w b ≠ 0 := (wf 0).symm ▸ right_ne_zero_of_mul hv
  let H (i : Fin r) (a : Fin (n+1)) :=
    w b * G (b.succAbove i) a - w (b.succAbove i) * G b a
  refine ⟨H,?_⟩
  intro z nz hz
  by_contra! zero
  let u (i) := ∑ a, G i a * z a
  let t := u b / w b
  have same (i) : u i = t * w i := by
    by_cases hi : i = b
    · subst i
      exact (div_mul_cancel₀ _ wb).symm
    obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq hi
    have h := zero q
    simp only [H,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at h
    change w b * u (b.succAbove q) - w (b.succAbove q) * u b = 0 at h
    unfold t
    field_simp
    linear_combination h
  obtain ⟨a,ha⟩ := ok z nz hz
  have nt : t ≠ 0 := by
    intro et
    change u a ≠ 0 at ha
    rw [same,et,zero_mul] at ha
    exact ha rfl
  have bad := van z nz hz
  change eval (fun i => u (f i)) p = 0 at bad
  rw [show (fun i => u (f i)) = t • v by
    funext i
    rw [same,wf]
    rfl,eval_smul hp] at bad
  exact (mul_ne_zero (pow_ne_zero _ nt) (left_ne_zero_of_mul hv)) bad

theorem small_of_all_projections (h : ProjAlg n Y) (jn : j+1 ≤ n)
    (rel : ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          eval (fun q => ∑ r, L q r * z r) p = 0) : SmallSupport n j Y := by
  have reduce (r : ℕ) (le : j+1 ≤ r) (G : Fin r → Fin (n+1) → ℂ)
      (ok : ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∃ i, (∑ a, G i a * z a) ≠ 0) : SmallSupport n j Y := by
    induction r, le using Nat.le_induction with
    | base => exact ⟨h,G,ok⟩
    | succ r le ih =>
      obtain ⟨H,hh⟩ := discard_row le rel G ok
      exact ih H hh
  apply reduce (n+1) (jn.trans (Nat.le_succ _)) (fun i a => if a = i then 1 else 0)
  intro z nz _
  by_contra! e
  apply nz
  funext i
  simpa using e i

end Projection

section Envelopes
open MvPolynomial
variable {n j : ℕ}

/-- Pull an equation back to the source cone. -/
lemma pull (L : Fin (j+2) → Fin (n+1) → ℂ)
    {d : ℕ} {p : MvPolynomial (Fin (j+2)) ℂ} (hp : p.IsHomogeneous d) :
    ∃ q : MvPolynomial (Fin (n+1)) ℂ, q.IsHomogeneous d ∧
      ∀ z : Fin (n+1) → ℂ, eval z q = eval (fun i => ∑ r, L i r * z r) p := by
  let g (i) : MvPolynomial (Fin (n+1)) ℂ :=
    ∑ r, MvPolynomial.C (L i r) * MvPolynomial.X r
  have hg (i) : (g i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro r _
    simpa using (isHomogeneous_C (Fin (n+1)) (L i r)).mul (isHomogeneous_X ℂ r)
  refine ⟨aeval g p,by simpa using hp.aeval g hg,?_⟩
  intro z
  rw [← aeval_eq_eval,← AlgHom.comp_apply,comp_aeval]
  simp [g,aeval_eq_eval]

/-- The relations persist on the projective closure in X. -/
lemma envelope {X A : Set (HSpace n)} (px : ProjAlg n X) (sub : A ⊆ X)
    (input : ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ A →
          eval (fun q => ∑ r, L q r * z r) p = 0) :
    ∃ Y ⊆ X, A ⊆ Y ∧ ProjAlg n Y ∧
      ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          eval (fun q => ∑ r, L q r * z r) p = 0 := by
  obtain ⟨D,hom,pts⟩ := px
  let T := {p : MvPolynomial (Fin (n+1)) ℂ | (∃ e, p.IsHomogeneous e) ∧
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ A → eval z p = 0}
  let Y := {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
    ∀ p ∈ D ∪ T, eval z p = 0}
  have yx : Y ⊆ X := by
    rintro x ⟨z,nz,ez,van⟩
    exact (pts x).mpr ⟨z,nz,ez,fun p h => van p (Or.inl h)⟩
  have py : ProjAlg n Y := by
    refine ⟨D ∪ T,?_,fun _ => Iff.rfl⟩
    rintro p (h|h)
    · exact hom p h
    exact h.1
  refine ⟨Y,yx,?_,py,?_⟩
  · intro x hx
    obtain ⟨z,nz,ez,van⟩ := (pts _).mp (sub hx)
    refine ⟨z,nz,ez,?_⟩
    rintro p (h|h)
    · exact van p h
    exact h.2 _ nz (ez.symm ▸ hx)
  intro L
  obtain ⟨e,p,np,hp,all⟩ := input L
  obtain ⟨q,hq,eq⟩ := pull L hp
  have qt : q ∈ T := ⟨⟨e,hq⟩,fun z nz hz => (eq z).trans (all z nz hz)⟩
  refine ⟨e,p,np,hp,?_⟩
  rintro z nz ⟨w,_,ew,van⟩
  rw [← eq]
  exact vanishes hq nz ew.symm (van q (Or.inr qt))

lemma product_relation {A B : Set (HSpace n)}
    (ha : ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ A →
          eval (fun q => ∑ r, L q r * z r) p = 0)
    (hb : ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ B →
          eval (fun q => ∑ r, L q r * z r) p = 0) :
    ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ A ∪ B →
          eval (fun q => ∑ r, L q r * z r) p = 0 := by
  intro L
  obtain ⟨a,p,np,hp,va⟩ := ha L
  obtain ⟨b,q,nq,hq,vb⟩ := hb L
  refine ⟨a+b,p*q,mul_ne_zero np nq,hp.mul hq,?_⟩
  rintro z nz (h|h)
  · rw [map_mul,va z nz h,zero_mul]
  rw [map_mul,vb z nz h,mul_zero]

end Envelopes

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

section Chains
variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {j t : ℕ}

-- Chain identities from my proof in PR 326797. The two face terms
-- cancel by an involution, including in the bottom nontrivial degree.
theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,_root_.map_sum,_root_.map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem sign_pair (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc,Fin.val_pred]; omega
    rw [← he,pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ,Fin.coe_castPred]; omega
    rw [he,pow_succ]; ring

theorem boundary_boundary (c : Chain (j+2) E) :
    boundary j (boundary (j+1) c) = 0 := by
  suffices h : (boundary (E:=E) j).comp (boundary (j+1)) = 0 from
    DFunLike.congr_fun h c
  apply map_ext
  intro σ
  simp only [LinearMap.comp_apply, boundary_atom, _root_.map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  let f := fun p : Fin (j+3) × Fin (j+2) =>
    ((-1:ℚ)^p.1.val * (-1:ℚ)^p.2.val) • (Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ))
  suffices h : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at h; exact h
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,k⟩ _
    simp only [f,face_pair,sign_pair,neg_smul, add_neg_cancel]
  · rintro ⟨i,k⟩ _ _ he
    exact Fin.succAbove_ne i k (congrArg Prod.fst he)
  · rintro ⟨i,k⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; exact Finset.mem_univ _


lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,_root_.map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma boundary_in {A : Set E} {c : Chain (j+1) E} (ic : ChainIn A c) :
    ChainIn A (boundary j c) := by
  apply linear_in
  intro s hs
  rw [boundary_atom]
  intro f hf x
  by_contra bad
  apply hf
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finsupp.smul_apply]
  have he : (Finsupp.single (simplexFace s i) (1:ℚ)) f = 0 := by
    by_contra nz
    exact bad (single_in (simplexFace s i) (fun _ => ic s hs _) f nz x)
  rw [he,smul_zero]

lemma difference {A : Set E} {a b : Chain j E} (ia : ChainIn A a)
    (ib : ChainIn A b) : ChainIn A (a-b) := by
  intro s hs x
  by_cases h : a s = 0
  · exact ib s (fun e => hs (by rw [Finsupp.sub_apply,h,e,sub_zero])) x
  exact ia s h x

end Chains

section Cutting
variable {n m : ℕ} {X T U V P Q O K : Set (HSpace n)}
  {L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ}

/-- The two chains carry a common boundary modulo T. Move the new
boundary onto T inside the larger overlap, then subtract the filling
on one side and add it on the other. -/
lemma relative_glue (split : H2)
    (cl : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (base : ∀ a, ChainIn T a → L a = 0)
    (left : ∀ a, ChainIn (X ∩ U) a → ChainIn T (boundary (m+1) a) → L a = 0)
    (right : ∀ a, ChainIn (X ∩ V) a → ChainIn T (boundary (m+1) a) → L a = 0)
    (op : IsOpen P) (oq : IsOpen Q) (pu : P ⊆ U) (qv : Q ⊆ V) (tq : T ⊆ Q)
    (cut : P ∩ Q ⊆ O)
    (shift : ∀ z : Chain (m+1) (HSpace n), ChainIn (X ∩ O) z → IsCycle z →
      ∃ u, ChainIn T u ∧ ∃ b, ChainIn (X ∩ (U ∩ V)) b ∧ boundary (m+1) b = z-u)
    (a : Chain (m+2) (HSpace n)) (ia : ChainIn (X ∩ (P ∪ Q)) a)
    (ra : ChainIn T (boundary (m+1) a)) : L a = 0 := by
  obtain ⟨c,d,ic,id',total,e,ie,b,ib,eb⟩ := split n (m+1) X T P Q op oq a ia ra
  rw [map_add] at total
  have rr : ChainIn Q (boundary (m+1) c) := by
    have h := difference (chainIn_mono tq total)
      (chainIn_mono inter_subset_right (boundary_in id'))
    rwa [add_sub_cancel_right] at h
  have both : ChainIn (X ∩ O) (boundary (m+1) c) := by
    intro s hs x
    have h := boundary_in ic s hs x
    exact ⟨h.1,cut ⟨h.2,rr s hs x⟩⟩
  have z : IsCycle (boundary (m+1) c) := boundary_boundary c
  obtain ⟨u,iu,t,it,et⟩ := shift _ both z
  have first : L (c-t) = 0 := by
    apply left _ (difference (chainIn_mono (fun _ h => ⟨h.1,pu h.2⟩) ic)
      (chainIn_mono (fun _ h => ⟨h.1,h.2.1⟩) it))
    rwa [map_sub,et,sub_sub_cancel]
  have second : L (d+t) = 0 := by
    apply right _ (chainIn_add (chainIn_mono (fun _ h => ⟨h.1,qv h.2⟩) id')
      (chainIn_mono (fun _ h => ⟨h.1,h.2.2⟩) it))
    rw [map_add,et,← add_sub_assoc,add_comm (boundary (m+1) d)]
    exact difference total iu
  have h := cl b ib
  rw [eb,show c+d = (c-t)+(d+t) by abel,map_sub,map_sub,map_add,
    first,second,base e ie,add_zero,sub_zero,sub_zero] at h
  exact h

/-- A closed cochain cannot see arbitrarily near K if it vanishes on
every chain on the indicated algebraic patches. -/
theorem countable (split : H2) (move : H3) (shift_null : H4)
    (px : ProjAlg n X) (tx : T ⊆ X) (pt : ProjAlg n T)
    (cl : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (ck : IsCompact K) (kx : K ⊆ X)
    (F Y : ℕ → Set (HSpace n)) (closed : ∀ i, IsClosed (F i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (thin : ∀ i l, i ≠ l → μH[((m+1 : ℕ) : ℝ)] ((K ∩ F i ∩ F l) \ T) = 0)
    (inc : ∀ i, F i ⊆ Y i) (ty : ∀ i, T ⊆ Y i)
    (yx : ∀ i, Y i ⊆ X) (py : ∀ i, ProjAlg n (Y i))
    (invis : ∀ i a, ChainIn (Y i) a → L a = 0)
    (det : ∀ W, IsOpen W → K ⊆ W →
      ∃ a : Chain (m+2) (HSpace n), ChainIn (X ∩ W) a ∧ IsCycle a ∧ L a ≠ 0) :
    False := by
  let obs := fun U : Set (HSpace n) => T ⊆ U →
    ∃ a : Chain (m+2) (HSpace n), ChainIn (X ∩ U) a ∧
      ChainIn T (boundary (m+1) a) ∧ L a ≠ 0
  have p : ∀ U, IsOpen U → K ⊆ U → obs U := by
    intro U ou ku _
    obtain ⟨a,ia,za,nz⟩ := det U ou ku
    change boundary (m+1) a = 0 at za
    exact ⟨a,ia,by rw [za]; exact chainIn_zero' _,nz⟩
  obtain ⟨A,ak,ca,pa,ma⟩ := min_persistent obs ck p
  have not_one (i : ℕ) : ¬ A ⊆ F i := by
    intro af
    obtain ⟨W,ow,yw,ok⟩ := move n (m+1) X _ px (yx i) (py i)
    obtain ⟨a,ia,ta,nz⟩ := pa W ow (af.trans ((inc i).trans yw)) ((ty i).trans yw)
    obtain ⟨c,ic,b,ib,eb⟩ := ok a ia (chainIn_mono (ty i) ta)
    have h := cl b ib
    rw [eb,map_sub,invis i c ic,sub_zero] at h
    exact nz h
  have found (S) (bad : ¬ ∀ U, IsOpen U → S ⊆ U → obs U) :
      ∃ U, IsOpen U ∧ S ⊆ U ∧ T ⊆ U ∧
        ∀ a, ChainIn (X ∩ U) a → ChainIn T (boundary (m+1) a) → L a = 0 := by
    unfold obs at bad
    push Not at bad
    exact bad
  have cover (x) (hx : x ∈ A) := cov x (ak hx)
  obtain ⟨i,H,J,oh,oj,⟨a,aa,ah⟩,⟨b,ba,bj⟩,left,right⟩ :=
    two_patches ca F closed cover not_one
  obtain ⟨U,ou,au,tu,goodU⟩ := found _ (ma (A \ J) sdiff_subset (ca.diff oj)
    (fun sub => (sub ba).2 bj))
  obtain ⟨V,ov,av,tv,goodV⟩ := found _ (ma (A \ H) sdiff_subset (ca.diff oh)
    (fun sub => (sub aa).2 ah))
  let D := A \ (H ∪ J)
  have du : D ⊆ U ∩ V := fun _ h =>
    ⟨au ⟨h.1,fun g => h.2 (.inr g)⟩,av ⟨h.1,fun g => h.2 (.inl g)⟩⟩
  let I := {p : ℕ × ℕ // p.1 ≠ p.2}
  let C (p : I) := D ∩ F p.val.1 ∩ F p.val.2
  let R := ⋃ p, C p
  have rd : R ⊆ D := iUnion_subset fun _ _ h => h.1.1
  have nil : μH[((m+1 : ℕ) : ℝ)] (R \ T) = 0 := by
    unfold R
    rw [iUnion_sdiff]
    refine measure_iUnion_null fun p => measure_mono_null ?_ (thin _ _ p.property)
    exact fun _ h => ⟨⟨⟨ak h.1.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩
  obtain ⟨O,oo,to',ro,shift⟩ := shift_null n m X T D (U ∩ V) R px tx pt
    (ca.diff (oh.union oj)) (sdiff_subset.trans (ak.trans kx)) rd
    (ou.inter ov) (subset_inter tu tv) du nil
  have all (r l : ℕ) (ne : r ≠ l) : D ∩ F r ∩ F l ⊆ O :=
    (subset_iUnion C ⟨(r,l),ne⟩).trans ro
  obtain ⟨P,Q,cp,cq,pu,qv,eq,pq⟩ :=
    shrink_overlap ca F closed cover i H J oh oj left right O oo all
  have middle : (P ∪ T) ∩ (Q ∪ T) ⊆ O := by
    rintro x ⟨(px|bx),(qx|cx)⟩
    · exact pq ⟨px,qx⟩
    · exact to' cx
    · exact to' bx
    · exact to' bx
  have ct := projective_compact pt
  obtain ⟨G,N,og,on',pg,qn,gu,nv,cut⟩ := refine_open (cp.union ct) (cq.union ct)
    ou ov oo (union_subset (pu.trans au) tu) (union_subset (qv.trans av) tv) middle
  have cover' : A ⊆ G ∪ N := by
    rw [← eq]
    exact union_subset_union (subset_union_left.trans pg) (subset_union_left.trans qn)
  have tn : T ⊆ N := subset_union_right.trans qn
  obtain ⟨c,ic,tc,nz⟩ := pa (G ∪ N) (og.union on') cover' (tn.trans subset_union_right)
  exact nz (relative_glue split cl (fun a h => invis 0 a (chainIn_mono (ty 0) h))
    goodU goodV og on' gu nv tn cut shift c ic tc)

end Cutting

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

open MvPolynomial in
/-- The degree, the dimension bound, and the cochain are independent.
The compact carrier and patches may depend on the detector. -/
theorem support {n j t : ℕ} {X : Set (HSpace n)} (px : ProjAlg n X)
    (jn : j+1 ≤ n) (two : 2 ≤ t) (c : Chain t (HSpace n)) (zc : IsCycle c)
    (split : H2) (move : H3) (shift : H4)
    (test : ∀ φ : Chain (t) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (t) b) = 0) → φ c ≠ 0 →
  ∃ K ⊆ X, IsCompact K ∧
    (∃ B ⊆ X, ∃ F : ℕ → Set (HSpace n),
      (∀ i, IsClosed (F i) ∧ F i ⊆ X) ∧ (∀ x ∈ K, ∃ i, x ∈ F i) ∧
      (∀ i l, i ≠ l → μH[((t-1 : ℕ) : ℝ)] ((K ∩ F i ∩ F l) \ B) = 0) ∧
      ∀ i (L : Fin (j+2) → Fin (n+1) → ℂ), ∃ e : ℕ,
      ∀ A : Finset (Fin (n+1) → ℂ),
        (∀ z ∈ A, z ≠ 0 ∧ projPt z ∈ B ∪ F i) →
        A.card ≤ Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (j+2)) ℂ e) →
        ∃ p : MvPolynomial (Fin (j+2)) ℂ, p ≠ 0 ∧ p.IsHomogeneous e ∧
          ∀ z ∈ A, MvPolynomial.eval (fun q => ∑ r, L q r * z r) p = 0) ∧
    ∀ W, IsOpen W → K ⊆ W →
      ∃ a : Chain (t) (HSpace n), ChainIn (X ∩ W) a ∧ IsCycle a ∧ φ a ≠ 0) :
    ∃ Y ⊆ X, SmallSupport n j Y ∧ ∃ a : Chain t (HSpace n),
      ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary t b = c - a := by
  obtain ⟨m,rfl⟩ : ∃ m, t = m+2 := ⟨t-2,by omega⟩
  let good (Y : Set (HSpace n)) := ProjAlg n Y ∧
    ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          eval (fun q => ∑ r, L q r * z r) p = 0
  have emp : good ∅ :=
    ⟨projAlg_empty' n, fun _ => ⟨0,1,one_ne_zero,isHomogeneous_one _ _,
      fun _ _ h => (Set.notMem_empty _ h).elim⟩⟩
  have join {A B} (a : good A) (b : good B) : good (A ∪ B) :=
    ⟨projAlg_union a.1 b.1,product_relation a.2 b.2⟩
  let W : Submodule ℚ (Chain (m+2) (HSpace n)) :=
    { carrier := {w | ∃ A ⊆ X, good A ∧
        ∃ a : Chain (m+2) (HSpace n), ChainIn A a ∧
        ∃ b, ChainIn X b ∧ boundary (m+2) b = w - a}
      zero_mem' := ⟨∅,empty_subset _,emp,0,chainIn_zero' _,0,chainIn_zero' _,
        by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨A,ax,sa,a,ia,b,ib,eb⟩ ⟨B,bx,sb,u,iu,g,ig,eg⟩
        refine ⟨A ∪ B,union_subset ax bx,join sa sb,a+u,
          chainIn_add (chainIn_mono' subset_union_left ia) (chainIn_mono' subset_union_right iu),
          b+g,chainIn_add ib ig,?_⟩
        rw [map_add,eb,eg]
        abel
      smul_mem' := by
        rintro q v ⟨A,ax,sa,a,ia,b,ib,eb⟩
        refine ⟨A,ax,sa,q • a,scale_in q ia,q • b,scale_in q ib,?_⟩
        rw [map_smul,eb,smul_sub] }
  suffices mem : c ∈ W by
    obtain ⟨Y,yx,sy,a,ia,b,ib,eb⟩ := mem
    refine ⟨Y,yx,small_of_all_projections sy.1 jn sy.2,a,ia,?_,b,ib,eb⟩
    have h := boundary_boundary b
    change boundary (m+1) c = 0 at zc
    rw [eb,map_sub,zc,zero_sub,neg_eq_zero] at h
    exact h
  by_contra out
  obtain ⟨φ,nz,kill⟩ := Submodule.exists_le_ker_of_notMem out
  have cl : ∀ b, ChainIn X b → φ (boundary (m+2) b) = 0 :=
    fun b ib => kill ⟨∅,empty_subset _,emp,0,chainIn_zero' _,b,ib,(sub_zero _).symm⟩
  obtain ⟨K,kx,ck,⟨B,bx,F,cf,cov,thin,laws⟩,near⟩ := test φ cl nz
  have carriers (i : ℕ) : ∃ Y ⊆ X, B ∪ F i ⊆ Y ∧ good Y := by
    apply envelope px (union_subset bx (cf i).2) (j:=j)
    intro L
    obtain ⟨e,checks⟩ := laws i L
    exact ⟨e,interpolate _ L e checks⟩
  choose Y yx inc sy using carriers
  have ty : B ⊆ Y 0 := subset_union_left.trans (inc 0)
  refine countable split move shift px (yx 0) (sy 0).1 cl ck kx F (fun i => Y 0 ∪ Y i)
    (fun i => (cf i).1) cov ?_
    (fun i => (subset_union_right.trans (inc i)).trans subset_union_right)
    (fun _ => subset_union_left) (fun i => union_subset (yx 0) (yx i))
    (fun i => (join (sy 0) (sy i)).1) ?_ near
  · intro i l ne
    exact measure_mono_null (sdiff_subset_sdiff_right ty) (thin i l ne)
  intro i a ia
  exact kill ⟨_,union_subset (yx 0) (yx i),join (sy 0) (sy i),a,ia,
    0,chainIn_zero' _,by rw [map_zero,sub_self]⟩

/-- The exclusion of a homogeneous section in the parent is unnecessary. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H3_R1.H2 := by
  intro test split move shift n d X hx k j hk kj jd jk jn c ic sc zc hc _ orig
  exact support hx.1 jn (by omega) c zc split move shift
    (test n d X hx k j hk kj jd jk jn c ic sc zc hc orig)

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2
