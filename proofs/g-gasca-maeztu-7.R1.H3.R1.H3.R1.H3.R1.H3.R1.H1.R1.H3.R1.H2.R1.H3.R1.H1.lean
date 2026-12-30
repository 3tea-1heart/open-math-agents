import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# A pencil bound for the five-node rows

Choose a point a where one row C meets a seven. For every grid
node choose a factor through a. At most seven distinct factors can
occur, as each must meet the opposite seven. By the common-factor
test, the five nodes on C give distinct factors, and so do the five
on the six-node row E besides x. Neither set can overlap the factors
from the other five-node row D. If those last factors include one
different from C, D gives two factors and the first two sets coincide.
Each of the five shared factors then meets D, leaving no further
line through a meeting D. A repeated factor from D other than C
would have to meet D, so at most one node of D can fail to use C.

The degree-seven statement was adapted by @thatoneguy006. Interpolation
and missing-intersection arguments adapt @drdedge's proof in
lefttosolve2/open-math-agents PR #354602 (Apache-2.0), drawing on
Qiyue Tang, The Gasca–Maeztu conjecture in degree six, Lemmas 2.2 and 2.7.
-/
section
namespace OMA.S_g_gasca_maeztu_7

open scoped Classical

open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0

noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)

end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7

noncomputable section
open Finset MvPolynomial
open scoped Classical

abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2

theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]

theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}

private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7

noncomputable section
open Finset MvPolynomial
open scoped Classical

def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _

theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]

theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp

theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]

theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z

theorem small_vanishing (d : ℕ) (A : Finset Point) (h : A.card < (d+2)*(d+1)/2) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
  by_contra hh
  have hinj : Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
      f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0

def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u

def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k

lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _

lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g

private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd

theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b

theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩

end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

abbrev Carrier := Finset Point
abbrev Family := Finset Carrier

def At (X : Carrier) (x : Point) (S : Family) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine X l) ∧ S.biUnion id = X.erase x

variable {X : Carrier} {x y : Point} {S R T : Family} {r t v : Carrier}

theorem At.avoid (h : At X x S) (hv : v ∈ S) : x ∉ v := by
  intro e
  have hmem : x ∈ S.biUnion id := mem_biUnion.mpr ⟨v,hv,e⟩
  rw [h.2.2] at hmem
  exact notMem_erase _ _ hmem
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
theorem cover_eq {X : Finset Point} {x : Point} {L : Fin 7 → Equation}
    (cover : ∀ p ∈ X, (∃ i, through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, lineSet, mem_filter, mem_erase]
  constructor
  · rintro ⟨i, hp, hi⟩
    exact ⟨(cover p hp).mp ⟨i, hi⟩, hp⟩
  · rintro ⟨hne, hp⟩
    obtain ⟨i, hi⟩ := (cover p hp).mpr hne
    exact ⟨i, hp, hi⟩

theorem off_curve {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card := by
  by_contra! small
  obtain ⟨g, ng, dg, zeros⟩ := small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z : valAt p f = 0
  · rw [z, zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩), mul_zero]

theorem curve_capacity {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2 := by
  rw [← h.1, ← card_filter_add_card_filter_not (s := A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _

theorem union_capacity {n : ℕ} {A : Finset Point} (h : IsGC n A)
    {ι : Type} (s : Finset ι) (L : ι → Equation)
    (good : ∀ i ∈ s, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e : s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2 := by
  let f := ∏ i ∈ s, form (L i)
  have nn : f ≠ 0 := prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree : f.totalDegree ≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  obtain ⟨ha, z⟩ := mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha, ?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)

theorem exclusive_nodes {A : Finset Point} (h : IsGC 7 A)
    {x : Point} (hx : x ∈ A) {L : Fin 7 → Equation}
    (good : ∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov : ∀ y ∈ A, (∃ i, through (L i) y) ↔ y ≠ x)
    (i : Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card := by
  let B := (univ.erase i).biUnion fun j => lineSet A (L j)
  have en : (univ.erase i).card = 6 := by simp
  have p := union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b : B.card ≤ 33 := by unfold B; omega
  have ss : B ⊆ A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q : (A.erase x) \ B ⊆ lineSet A (L i) \ B := by
    intro y hy
    obtain ⟨he, no⟩ := mem_sdiff.mp hy
    obtain ⟨ne, ha⟩ := mem_erase.mp he
    obtain ⟨j,z⟩ := (cov y ha).mpr ne
    have ji : j = i := by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨a, mem_univ _⟩, mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩, no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss, card_erase_of_mem hx, h.1]
  omega

namespace Paired
theorem coversExist {X : Carrier} (g : IsGC 7 X) {y : Point} (hy : y ∈ X) :
    ∃ T, At X y T := by
  obtain ⟨L,good,cov⟩ := g.2 y hy
  let f := fun i => lineSet X (L i)
  refine ⟨univ.image f,?_,?_,?_⟩
  · suffices Set.InjOn f (univ : Finset (Fin 7)) by
      simp [card_image_of_injOn this]
    intro i _ j _ eq
    by_contra ne
    have h := exclusive_nodes g hy good cov i
    obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h)
    obtain ⟨pi,po⟩ := mem_sdiff.mp hp
    have pj : p ∈ f j := eq ▸ (show p ∈ f i from pi)
    exact po (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,pj⟩)
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  rw [← cover_eq cov]
  ext p
  simp [f]
end Paired
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X N A B C D E P c d e l m : Carrier} {I J : Family} {x a y z : Point}

theorem rowsMeet (hr : IsLine X l) (sub : P ⊆ l)
    (lines : ∀ u ∈ J, IsLine X u) (out : l ∉ J) :
    (P ∩ J.biUnion id).card ≤ J.card := by
  have inc : P ∩ J.biUnion id ⊆ J.biUnion (fun u => l ∩ u) := by
    intro p hp
    obtain ⟨pp,hu⟩ := mem_inter.mp hp
    obtain ⟨u,h,pu⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨u,h,mem_inter.mpr ⟨sub pp,pu⟩⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul J (fun u => (l ∩ u).card) 1
    (fun u hu => hr.overlap (lines u hu) (fun e => out (e.symm ▸ hu)))

structure Closed (X N : Carrier) (y z : Point) (J : Family) : Prop where
  absent : y ∉ J.biUnion id
  absent' : z ∉ J.biUnion id
  lines : ∀ u ∈ J, IsLine X u
  bound : ∀ u, IsLine X u → (u ∩ ((N \ {y,z}) \ J.biUnion id)).card + J.card ≤ 5

theorem Closed.off (h : Closed X N y z J) (hy : y ∈ l) : l ∉ J :=
  fun e => h.absent (mem_biUnion.mpr ⟨l,e,hy⟩)

theorem Closed.off' (h : Closed X N y z J) (hz : z ∈ l) : l ∉ J :=
  fun e => h.absent' (mem_biUnion.mpr ⟨l,e,hz⟩)

theorem Closed.force (h : Closed X N y z J) (hl : IsLine X l)
    (ps : P ⊆ l) (pn : P ⊆ N)
    (inc : I ⊆ J) (miss : ∀ t ∈ I, Disjoint t P)
    (big : 5 < (P \ {y,z}).card + I.card) : l ∈ J := by
  by_contra no
  have b := h.bound _ hl
  have c := rowsMeet hl (show P \ {y,z} ⊆ l from sdiff_subset.trans ps)
    (show ∀ u ∈ J \ I, IsLine X u from fun _ hu => h.lines _ (mem_sdiff.mp hu).1)
    (fun e => no (mem_sdiff.mp e).1)
  have sub : (P \ {y,z}) \ (J \ I).biUnion id ⊆ l ∩ ((N \ {y,z}) \ J.biUnion id) := by
    intro p hp
    obtain ⟨pm,q⟩ := mem_sdiff.mp hp
    obtain ⟨pp,po⟩ := mem_sdiff.mp pm
    refine mem_inter.mpr ⟨ps pp, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pn pp,po⟩,?_⟩⟩
    intro e
    obtain ⟨u,uj,pu⟩ := mem_biUnion.mp e
    exact q (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨uj,fun ui => disjoint_left.mp (miss u ui) pu pp⟩,pu⟩)
  have sz := card_le_card sub
  have eq := card_sdiff_add_card_inter (P \ {y,z}) ((J \ I).biUnion id)
  rw [card_sdiff_of_subset inc] at c
  have := card_le_card inc
  omega

theorem Closed.zero (h : Closed X N y z J) (hl : IsLine X l)
    (ps : P ⊆ l) (pn : P ⊆ N) (big : 6 ≤ (P \ {y,z}).card) : l ∈ J :=
  h.force hl ps pn (empty_subset _) (by simp) (by simp; omega)

theorem Closed.one (h : Closed X N y z J) (hl : IsLine X l)
    (ps : P ⊆ l) (pn : P ⊆ N) (a : A ∈ J) (am : Disjoint A P)
    (big : 5 ≤ (P \ {y,z}).card) : l ∈ J :=
  h.force hl ps pn (singleton_subset_iff.mpr a) (by simpa using am) (by simp; omega)

theorem Closed.two (h : Closed X N y z J) (hl : IsLine X l)
    (ps : P ⊆ l) (pn : P ⊆ N) (a : A ∈ J) (am : Disjoint A P)
    (b : B ∈ J) (bm : Disjoint B P) (ab : A ≠ B)
    (big : 4 ≤ (P \ {y,z}).card) : l ∈ J :=
  h.force (I:={A,B}) hl ps pn (insert_subset a (singleton_subset_iff.mpr b)) (by simp [am,bm]) (by rw [card_pair ab]; omega)

theorem Closed.three (h : Closed X N y z J) (hl : IsLine X l)
    (ps : P ⊆ l) (pn : P ⊆ N) (a : A ∈ J) (am : Disjoint A P)
    (b : B ∈ J) (bm : Disjoint B P) (t : m ∈ J) (tm : Disjoint m P)
    (ab : A ≠ B) (at' : A ≠ m) (bt : B ≠ m)
    (big : 3 ≤ (P \ {y,z}).card) : l ∈ J :=
  h.force (I:={A,B,m}) hl ps pn (insert_subset a (insert_subset b (singleton_subset_iff.mpr t))) (by simp [am,bm,tm])
    (by rw [card_insert_of_notMem (by simp [ab,at']),card_pair bt]; omega)

theorem lost0 (py : y ∉ P) (pz : z ∉ P) : (P \ {y,z}).card = P.card := by
  rw [sdiff_eq_self_of_disjoint (by simp [disjoint_insert_right,py,pz])]

theorem lost1 (py : y ∉ P ∨ z ∉ P) : P.card ≤ (P \ {y,z}).card + 1 := by
  have b := card_sdiff_add_card_inter P {y,z}
  have one : (P ∩ {y,z}).card ≤ 1 := by
    rcases py with n|n
    · exact (card_le_card (show P ∩ {y,z} ⊆ {z} by
        intro u h
        rcases mem_insert.mp (mem_inter.mp h).2 with rfl|v
        · exact (n (mem_inter.mp h).1).elim
        exact v)).trans (by simp)
    · exact (card_le_card (show P ∩ {y,z} ⊆ {y} by
        intro u h
        rcases mem_insert.mp (mem_inter.mp h).2 with rfl|v
        · simp
        rw [mem_singleton.mp v] at h
        exact (n (mem_inter.mp h).1).elim)).trans (by simp)
  omega

theorem lost2 (P : Carrier) (y z : Point) : P.card ≤ (P \ {y,z}).card + 2 := by
  have b := card_sdiff_add_card_inter P {y,z}
  have one : (P ∩ {y,z}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (card_le_two ..)
  omega

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X N A B C D E c d e m : Carrier} {J : Family} {x a y z : Point}

structure Chart (X N C D E c d : Carrier) (a : Point) : Prop where
  cl : IsLine X C
  dl : IsLine X D
  el : IsLine X E
  cc : c ⊆ C
  dd : d ⊆ D
  cn : c ⊆ N
  dn : d ⊆ N
  en : E ⊆ N
  cn5 : c.card = 5
  dn5 : d.card = 5
  en6 : E.card = 6
  ac : a ∈ C
  an : a ∉ N
  ad : a ∉ D
  cd : Disjoint C d
  dc : Disjoint D c
  ce : Disjoint C E
  de : Disjoint D E

namespace Chart
variable (h : Chart X N C D E c d a)
include h

theorem ne : D ≠ E := by
  intro e
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < E.card by rw [h.en6]; decide)
  exact disjoint_left.mp h.de (e ▸ hp) hp

theorem ne' : C ≠ D := fun eq => h.ad (eq ▸ h.ac)

theorem mc (lm : IsLine X m) (am : a ∈ m) (n : m ≠ C) : Disjoint m c := by
  apply disjoint_left.mpr
  intro p pm pc
  have eq := card_le_one.mp (lm.overlap h.cl n)
    p (mem_inter.mpr ⟨pm,h.cc pc⟩) a (mem_inter.mpr ⟨am,h.ac⟩)
  exact h.an (eq ▸ h.cn pc)

theorem ceMiss : Disjoint E c := h.ce.symm.mono_right h.cc
theorem deMiss : Disjoint E d := h.de.symm.mono_right h.dd
theorem ae : a ∉ E := disjoint_left.mp h.ce h.ac

theorem forcedC (j : Closed X N y z J) (t : m ∈ J) (am : a ∈ m)
    (yc : y ∉ c) (zc : z ∉ c) : C ∈ J := by
  by_cases k : m = C
  · exact k ▸ t
  exact j.one h.cl h.cc h.cn t (h.mc (j.lines _ t) am k) (by rw [lost0 yc zc,h.cn5])

theorem forcedE (j : Closed X N y z J) (ye : y ∉ E) (ze : z ∉ E) : E ∈ J :=
  j.zero h.el Subset.rfl h.en (by rw [lost0 ye ze,h.en6])

theorem sameC (j : Closed X N y z J) (t : m ∈ J) (am : a ∈ m)
    (yc : y ∈ c) (zc : z ∈ c) : False := by
  have v := j.off (h.cc yc)
  have u := h.forcedE j (disjoint_left.mp h.ce (h.cc yc)) (disjoint_left.mp h.ce (h.cc zc))
  have r := j.one h.dl h.dd h.dn u h.deMiss
    (by rw [lost0 (disjoint_left.mp h.cd (h.cc yc)) (disjoint_left.mp h.cd (h.cc zc)),h.dn5])
  have nm : m ≠ C := fun e => v (e ▸ t)
  exact v (j.three h.cl h.cc h.cn r h.dc u h.ceMiss t (h.mc (j.lines _ t) am nm)
    h.ne (fun e => h.ad (e ▸ am)) (fun e => h.ae (e ▸ am))
    (by have := lost2 c y z; rw [h.cn5] at this; omega))

theorem sameE (j : Closed X N y z J) (t : m ∈ J) (am : a ∈ m)
    (ye : y ∈ E) (ze : z ∈ E) : False := by
  have r := h.forcedC j t am (disjoint_left.mp h.ceMiss ye) (disjoint_left.mp h.ceMiss ze)
  have s := j.one h.dl h.dd h.dn r h.cd
    (by rw [lost0 (disjoint_left.mp h.deMiss ye) (disjoint_left.mp h.deMiss ze),h.dn5])
  exact j.off ye (j.two h.el Subset.rfl h.en r h.ce s h.de h.ne'
    (by have := lost2 E y z; rw [h.en6] at this; omega))

theorem pairCD (j : Closed X N y z J) (t : m ∈ J) (am : a ∈ m)
    (yc : y ∈ c) (zd : z ∈ d) : False := by
  have r := h.forcedE j (disjoint_left.mp h.ce (h.cc yc)) (disjoint_left.mp h.de (h.dd zd))
  have v := j.off (h.cc yc)
  have nm : m ≠ C := fun e => v (e ▸ t)
  exact v (j.two h.cl h.cc h.cn r h.ceMiss t (h.mc (j.lines _ t) am nm) (fun e => h.ae (e ▸ am))
    (by have := lost1 (y:=y) (Or.inr (disjoint_left.mp h.dc (h.dd zd))); rw [h.cn5] at this; omega))

theorem pairED (j : Closed X N y z J) (t : m ∈ J) (am : a ∈ m)
    (ye : y ∈ E) (zd : z ∈ d) : False := by
  have r := h.forcedC j t am (disjoint_left.mp h.ceMiss ye) (disjoint_left.mp h.dc (h.dd zd))
  exact j.off ye (j.one h.el Subset.rfl h.en r h.ce
    (by have := lost1 (y:=y) (Or.inr (disjoint_left.mp h.de (h.dd zd))); rw [h.en6] at this; omega))

theorem pairCE (j : Closed X N y z J) (t : m ∈ J)
    (yc : y ∈ c) (ze : z ∈ E) : ¬ Disjoint m d := by
  intro miss
  have s := j.one h.dl h.dd h.dn t miss
    (by rw [lost0 (disjoint_left.mp h.cd (h.cc yc)) (disjoint_left.mp h.deMiss ze),h.dn5])
  exact j.off' ze (j.one h.el Subset.rfl h.en s h.de
    (by have := lost1 (z:=z) (Or.inl (disjoint_left.mp h.ce (h.cc yc))); rw [h.en6] at this; omega))

theorem sameD (j : Closed X N y z J) (t : m ∈ J) (am : a ∈ m)
    (yd : y ∈ d) (zd : z ∈ d) (nm : m ≠ C) : ¬ Disjoint m d := by
  intro miss
  have r := h.forcedC j t am (disjoint_left.mp h.dc (h.dd yd)) (disjoint_left.mp h.dc (h.dd zd))
  have u := h.forcedE j (disjoint_left.mp h.de (h.dd yd)) (disjoint_left.mp h.de (h.dd zd))
  exact j.off (h.dd yd) (j.three h.dl h.dd h.dn r h.cd u h.deMiss t miss
    (fun e => h.ae (e ▸ h.ac)) nm.symm (fun e => h.ae (e ▸ am))
    (by have := lost2 d y z; rw [h.dn5] at this; omega))

end Chart
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X N B C D E P c d e W m : Carrier} {J : Family} {x a y z : Point}
  {f : Point → Carrier}

theorem throughCount (miss : a ∉ P) (ls : ∀ m ∈ J, IsLine X m)
    (hit : ∀ m ∈ J, a ∈ m ∧ ¬ Disjoint m P) : J.card ≤ P.card := by
  choose! b bm bp using fun m hm => not_disjoint_iff.mp (hit m hm).2
  apply card_le_card_of_injOn b (fun m hm => bp m hm)
  intro m hm l hl e
  by_contra ne
  have eq := card_le_one.mp ((ls _ hm).overlap (ls _ hl) ne)
    a (mem_inter.mpr ⟨(hit _ hm).1,(hit _ hl).1⟩)
    (b m) (mem_inter.mpr ⟨bm _ hm,by rw [e]; exact bm _ hl⟩)
  exact miss (eq ▸ bp _ hm)

structure PencilData (X N B C D E c d e W : Carrier) (a : Point) (f : Point → Carrier)
    : Prop extends Chart X N C D E c d a where
  ew : e ⊆ W
  cw : c ⊆ W
  dw : d ⊆ W
  ee : e ⊆ E
  en5 : e.card = 5
  bn7 : B.card = 7
  ab : a ∉ B
  atA : ∀ y ∈ W, a ∈ f y
  atB : ∀ y ∈ W, ¬ Disjoint (f y) B
  lines : ∀ y ∈ W, IsLine X (f y)
  own : ∀ y ∈ W, y ∉ f y
  cert : ∀ y ∈ W, ∀ z ∈ W, y ≠ z → f y = f z →
    ∃ J, Closed X N y z J ∧ f y ∈ J

namespace PencilData
variable (h : PencilData X N B C D E c d e W a f)
include h

theorem fiveC : (c.image f).card = 5 := by
  rw [← h.cn5]
  apply card_image_of_injOn
  intro y yc z zc eq
  by_contra ne
  obtain ⟨J,j,t⟩ := h.cert y (h.cw yc) z (h.cw zc) ne eq
  exact h.sameC j t (h.atA _ (h.cw yc)) yc zc

theorem fiveE : (e.image f).card = 5 := by
  rw [← h.en5]
  apply card_image_of_injOn
  intro y ye z ze eq
  by_contra ne
  obtain ⟨J,j,t⟩ := h.cert y (h.ew ye) z (h.ew ze) ne eq
  exact h.sameE j t (h.atA _ (h.ew ye)) (h.ee ye) (h.ee ze)

theorem colorsDisjoint : Disjoint (c.image f ∪ e.image f) (d.image f) := by
  apply disjoint_left.mpr
  intro m u v
  obtain ⟨z,zd,rfl⟩ := mem_image.mp v
  rcases mem_union.mp u with u|u
  · obtain ⟨y,yc,eq⟩ := mem_image.mp u
    have ne : y ≠ z := fun p => disjoint_left.mp h.cd (h.cc yc) (p ▸ zd)
    obtain ⟨J,j,t⟩ := h.cert y (h.cw yc) z (h.dw zd) ne eq
    exact h.pairCD j t (h.atA _ (h.cw yc)) yc zd
  obtain ⟨y,ye,eq⟩ := mem_image.mp u
  have ne : y ≠ z := fun p => disjoint_left.mp h.deMiss (h.ee ye) (p ▸ zd)
  obtain ⟨J,j,t⟩ := h.cert y (h.ew ye) z (h.dw zd) ne eq
  exact h.pairED j t (h.atA _ (h.ew ye)) (h.ee ye) zd

theorem sharedHit (hm : m ∈ c.image f ∩ e.image f) : ¬ Disjoint m d := by
  obtain ⟨mc,me⟩ := mem_inter.mp hm
  obtain ⟨y,yc,rfl⟩ := mem_image.mp mc
  obtain ⟨z,ze,eq⟩ := mem_image.mp me
  have ne : y ≠ z := fun p => disjoint_left.mp h.ce (h.cc yc) (p ▸ h.ee ze)
  obtain ⟨J,j,t⟩ := h.cert y (h.cw yc) z (h.ew ze) ne eq.symm
  exact h.pairCE j t yc (h.ee ze)

theorem pencilThrough (J : Family) (sub : J ⊆ W.image f) (n : a ∉ P)
    (hit : ∀ m ∈ J, ¬ Disjoint m P) : J.card ≤ P.card := by
  apply throughCount n
  · intro m hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hm)
    exact h.lines y hy
  intro m hm
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hm)
  exact ⟨h.atA y hy,hit _ hm⟩

theorem seven : (c.image f ∪ e.image f).card + (d.image f).card ≤ 7 := by
  rw [←card_union_of_disjoint h.colorsDisjoint,←h.bn7]
  have sub : (c.image f ∪ e.image f) ∪ d.image f ⊆ W.image f :=
    union_subset (union_subset (image_subset_image h.cw) (image_subset_image h.ew))
      (image_subset_image h.dw)
  apply h.pencilThrough _ sub h.ab
  intro m hm
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hm)
  exact h.atB y hy

theorem twoColors (yd : y ∈ d) (nc : f y ≠ C) : (d.image f).card = 2 := by
  have s := h.seven
  have b := card_le_card (show c.image f ⊆ c.image f ∪ e.image f from subset_union_left)
  rw [h.fiveC] at b
  by_contra ne
  have one : (d.image f).card ≤ 1 := by omega
  have eq (t) (ht : t ∈ d) : f y = f t :=
    card_le_one.mp one _ (mem_image_of_mem f yd) _ (mem_image_of_mem f ht)
  have miss : Disjoint (f y) d := by
    apply disjoint_left.mpr
    intro p py pd
    rw [eq _ pd] at py
    exact h.own p (h.dw pd) py
  obtain ⟨z,zd⟩ := card_pos.mp (show 0 < (d.erase y).card by rw [card_erase_of_mem yd,h.dn5]; decide)
  obtain ⟨zy,zd⟩ := mem_erase.mp zd
  obtain ⟨J,j,t⟩ := h.cert y (h.dw yd) z (h.dw zd) zy.symm (eq z zd)
  exact h.sameD j t (h.atA _ (h.dw yd)) yd zd nc miss

theorem uniqueColor (yd : y ∈ d) (nc : f y ≠ C) (zd : z ∈ d) (eq : f y = f z) :
    y = z := by
  by_contra ne
  obtain ⟨J,j,t⟩ := h.cert y (h.dw yd) z (h.dw zd) ne eq
  have n := h.sameD j t (h.atA _ (h.dw yd)) yd zd nc
  have colors := h.twoColors yd nc
  have sub : insert (f y) (c.image f ∩ e.image f) ⊆ W.image f :=
    insert_subset (mem_image_of_mem f (h.dw yd)) (inter_subset_left.trans (image_subset_image h.cw))
  have ct := h.pencilThrough _ sub (show a ∉ d from fun ha => h.ad (h.dd ha)) (by
    intro m hm
    rcases mem_insert.mp hm with rfl|m
    · exact n
    exact h.sharedHit m)
  have miss : f y ∉ c.image f ∩ e.image f := by
    intro p
    exact disjoint_left.mp h.colorsDisjoint (mem_union_left _ (mem_inter.mp p).1) (mem_image_of_mem f yd)
  rw [card_insert_of_notMem miss,h.dn5] at ct
  have s := h.seven
  have q := card_union_add_card_inter (c.image f) (e.image f)
  rw [h.fiveC,h.fiveE] at q
  omega

theorem majority : (d.filter fun y => f y ≠ C).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨yd,ny⟩ := mem_filter.mp hy
  obtain ⟨zd,nz⟩ := mem_filter.mp hz
  have two := h.twoColors yd ny
  by_contra ne
  have dif : f y ≠ f z := fun eq => ne (h.uniqueColor yd ny zd eq)
  have sub : {f y,f z} ⊆ d.image f :=
    insert_subset (mem_image_of_mem f yd) (singleton_subset_iff.mpr (mem_image_of_mem f zd))
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair dif,two])
  have dd : d ⊆ {y,z} := by
    intro p hp
    have m : f p ∈ d.image f := mem_image_of_mem f hp
    rw [← eq] at m
    rcases mem_insert.mp m with a|b
    · exact mem_insert.mpr (Or.inl (h.uniqueColor yd ny hp a.symm).symm)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (h.uniqueColor zd nz hp (mem_singleton.mp b).symm).symm))
  have := card_le_card dd
  rw [h.dn5,card_pair ne] at this
  omega

end PencilData
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

variable {X C D E F A B : Carrier} {R K : Family} {x a : Point}
noncomputable abbrev band (R : Family) := R.biUnion id

theorem noThird {C D A : Carrier} (n : (R.filter fun l => a∈l).card ≤ 2)
    (ca : C∈R) (da : D∈R) (aa : A∈R) (u : C ≠ D) (v : C ≠ A) (w : D ≠ A)
    (c : a∈C) (d : a∈D) (b : a∈A) : False := by
  have inc : {C,D,A} ⊆ R.filter fun l => a∈l :=
    insert_subset (mem_filter.mpr ⟨ca,c⟩)
      (insert_subset (mem_filter.mpr ⟨da,d⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨aa,b⟩)))
  have := (card_le_card inc).trans n
  simp [u,v,w] at this

theorem rowSizes (kr : K ⊆ R) (r5 : R.card = 5) (k2 : K.card = 2)
    (r30 : (band R).card = 30) (k14 : (band K).card = 14)
    (cr : C ∈ R \ K) (dr : D ∈ R \ K) (er : E ∈ R \ K)
    (u : C ≠ D) (v : C ≠ E) (w : D ≠ E)
    (hc : (C \ band K).card = 5) (hd : (D \ band K).card = 5)
    (he : E.card = 6) (em : Disjoint E (band K)) :
    Disjoint C (D \ band K) ∧ Disjoint D (C \ band K) ∧
    Disjoint C E ∧ Disjoint D E := by
  have rr : R \ K = {C,D,E} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset cr (insert_subset dr (singleton_subset_iff.mpr er)))
    rw [card_sdiff_of_subset kr,r5,k2]
    simp [u,v,w]
  have sub : band K ⊆ band R := biUnion_subset_biUnion_of_subset_left _ kr
  have inc : band R \ band K ⊆ (C \ band K) ∪ (D \ band K) ∪ E := by
    intro p hp
    obtain ⟨h,o⟩ := mem_sdiff.mp hp
    obtain ⟨l,lR,pl⟩ := mem_biUnion.mp h
    have m : l∈R \ K := mem_sdiff.mpr ⟨lR,fun k => o (mem_biUnion.mpr ⟨l,k,pl⟩)⟩
    rw [rr] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨pl,o⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨pl,o⟩))
    exact mem_union_right _ pl
  have b := card_le_card inc
  rw [card_sdiff_of_subset sub,r30,k14] at b
  have s := card_union_add_card_inter (C \ band K) (D \ band K)
  have t := card_union_add_card_inter ((C \ band K) ∪ (D \ band K)) E
  have cd : Disjoint (C \ band K) (D \ band K) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have ce : Disjoint ((C \ band K) ∪ (D \ band K)) E :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · exact fun _ c d => disjoint_left.mp cd (mem_sdiff.mpr ⟨c,(mem_sdiff.mp d).2⟩) d
  · exact fun _ d c => disjoint_left.mp cd c (mem_sdiff.mpr ⟨d,(mem_sdiff.mp c).2⟩)
  · exact fun _ c e => disjoint_left.mp ce
      (mem_union_left _ (mem_sdiff.mpr ⟨c,disjoint_left.mp em e⟩)) e
  exact fun _ d e => disjoint_left.mp ce
    (mem_union_right _ (mem_sdiff.mpr ⟨d,disjoint_left.mp em e⟩)) e

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

variable {X C D E F A B : Carrier} {R K : Family} {x a : Point}

theorem major (gc : IsGC 7 X) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (lines : ∀ l ∈ R, IsLine X l)
    (kr : K ⊆ R) (r5 : R.card = 5) (k2 : K.card = 2)
    (r30 : (band R).card = 30) (k14 : (band K).card = 14)
    (xr : x ∈ band R)
    (mult : ∀ a ∈ band K, (R.filter fun l => a∈l).card ≤ 2)
    (row : ∀ v ∈ R, x ∈ v → v.card = 6 ∧ Disjoint v (band K))
    (size : ∀ v ∈ R \ K, x ∉ v → (v \ band K).card = 5)
    (matchAll : ∀ y ∈ band R \ (band K ∪ {x}), ∀ T, At X y T →
      ∀ m∈T, ∀ k∈K, (k∩m).card=1)
    (cert : ∀ y ∈ band R \ (band K ∪ {x}), ∀ z ∈ band R \ (band K ∪ {x}),
      y≠z → ∀ T V, At X y T → At X z V →
      ∃ J, T∩V ⊆ J ∧ Closed X (X \ band K) y z J)
    (cr : C ∈ R \ K) (hit : ¬ Disjoint C (band K))
    (dr : D ∈ R \ K) (ne : D ≠ C) (xd : x ∉ D) :
    ((D \ band K).filter fun y => ∀ T, At X y T → C ∉ T).card ≤ 1 := by
  obtain ⟨cR,ck⟩ := mem_sdiff.mp cr
  obtain ⟨dR,dk⟩ := mem_sdiff.mp dr
  have xc : x ∉ C := fun h => hit (row _ cR h).2
  obtain ⟨E,eR,xe⟩ := mem_biUnion.mp xr
  change x ∈ E at xe
  obtain ⟨e6,em⟩ := row _ eR xe
  have ek : E ∉ K := fun h => disjoint_left.mp em xe (mem_biUnion.mpr ⟨E,h,xe⟩)
  have ce : C ≠ E := fun h => xc (h.symm ▸ xe)
  have de : D ≠ E := fun h => xd (h.symm ▸ xe)
  have cn := size C cr xc
  have dn := size D dr xd
  obtain ⟨cd,dc,ce',de'⟩ := rowSizes kr r5 k2 r30 k14 cr dr
    (mem_sdiff.mpr ⟨eR,ek⟩) ne.symm ce de cn dn e6 em
  obtain ⟨a,ac,ak⟩ := not_disjoint_iff.mp hit
  obtain ⟨A,hA,aa⟩ := mem_biUnion.mp ak
  change a ∈ A at aa
  have ad : a ∉ D := fun h => noThird (mult _ ak) cR dR (kr hA) ne.symm
    (fun e => ck (e.symm ▸ hA)) (fun e => dk (e.symm ▸ hA)) ac h aa
  obtain ⟨B,hB⟩ := card_eq_one.mp (show (K.erase A).card = 1 by
    rw [card_erase_of_mem hA,k2])
  have eq : K = {A,B} := by rw [←hB,insert_erase hA]
  have bk : B ∈ K := by rw [eq]; simp
  have split : band K = A ∪ B := by rw [eq]; simp [band]
  rw [split] at k14
  have b7 := cap B (lines _ (kr bk))
  have a7 := cap A (lines _ (kr hA))
  have q := card_union_add_card_inter A B
  have ab : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have ax : a ∈ X := (lines C cR).sub ac
  let W := band R \ (band K ∪ {x})
  have wx (y) (hy : y ∈ W) : y ∈ X := by
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    exact (lines l hl).sub yl
  choose! T ht using fun y (hy : y∈W) => coversExist gc (wx y hy)
  have cov (y) (hy : y ∈ W) : ∃ l∈T y, a∈l := by
    have n : a ≠ y := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ (h ▸ ak))
    have h : a∈(T y).biUnion id := by rw [(ht y hy).2.2]; exact mem_erase.mpr ⟨n,ax⟩
    exact mem_biUnion.mp h
  choose! f ft af using cov
  have nc (v) (vr : v∈R) (miss : x∉v) : v \ band K ⊆ W := by
    intro p hp
    obtain ⟨pv,n⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,vr,pv⟩,fun h => (mem_union.mp h).elim n
      (fun g => miss ((mem_singleton.mp g) ▸ pv))⟩
  have pd : PencilData X (X \ band K) B C D E (C \ band K) (D \ band K)
      (E.erase x) W a f := by
    refine ⟨⟨lines _ cR,lines _ dR,lines _ eR,sdiff_subset,sdiff_subset,
      sdiff_subset_sdiff (lines _ cR).sub Subset.rfl,
      sdiff_subset_sdiff (lines _ dR).sub Subset.rfl,
      fun p hp => mem_sdiff.mpr ⟨(lines _ eR).sub hp,disjoint_left.mp em hp⟩,
      cn,dn,e6,ac,fun h => (mem_sdiff.mp h).2 ak,ad,cd,dc,ce',de'⟩,
      ?_,nc _ cR xc,nc _ dR xd,erase_subset ..,by rw [card_erase_of_mem xe,e6],
      by omega,disjoint_left.mp ab aa,af,?_,
      fun y hy => (ht y hy).2.1 _ (ft y hy),
      fun y hy => (ht y hy).avoid (ft y hy),?_⟩
    · intro p hp
      obtain ⟨ne,pe⟩ := mem_erase.mp hp
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨E,eR,pe⟩,fun h => (mem_union.mp h).elim
        (disjoint_left.mp em pe) (fun g => ne (mem_singleton.mp g))⟩
    · intro y hy no
      have c := matchAll y hy _ (ht y hy) _ (ft y hy) B bk
      rw [disjoint_iff_inter_eq_empty.mp no.symm,card_empty] at c
      contradiction
    intro y hy z hz n e
    obtain ⟨J,sub,hJ⟩ := cert y hy z hz n _ _ (ht y hy) (ht z hz)
    exact ⟨J,hJ,sub (mem_inter.mpr ⟨ft y hy,e.symm ▸ ft z hz⟩)⟩
  refine le_trans (card_le_card ?_) pd.majority
  intro y hy
  obtain ⟨yd,n⟩ := mem_filter.mp hy
  have w := pd.dw yd
  exact mem_filter.mpr ⟨yd,fun eq => n _ (ht y w) (eq ▸ ft y w)⟩

end OMA.S_g_gasca_maeztu_7.Paired

open OMA.S_g_gasca_maeztu_7.Paired Finset
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro X gc L c cap R K ls kr r5 k2 r30 k14 x xr mult row size W matchAll cert C cr hit D dr ne xd
  apply major gc cap ls kr r5 k2 r30 k14 xr mult row size matchAll _ cr hit dr ne xd
  intro y hy z hz yz T V ct cv
  obtain ⟨J,sub,_,yo,zo,lines,bound⟩ := cert y hy z hz yz T V ct cv
  refine ⟨J,sub,yo,zo,lines,?_⟩
  have eq : (X \ band K) \ {y,z} = X \ (band K ∪ {y,z}) := by
    ext; simp; tauto
  rw [eq]
  exact bound
