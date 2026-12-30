import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Three resolutions on four lines

A support with two pairs forces four seven-node sides with five private
points each. Three covers of the twenty private points by five
transversals each arise. Any two covers share at most one line,
and no line belongs to all three. The remaining H2 is purely about
real planar incidences and makes no interpolation assumptions.
The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
  let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  (∀ l, line l → l.card ≤ 7) →
  let cover := fun x (S : Finset (Finset (ℝ × ℝ))) =>
    S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  ∀ x ∈ X, ∀ S, cover x S →
  let full := fun R : Finset (Finset (ℝ × ℝ)) =>
    (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30 ∧ IsGC 2 (X \ R.biUnion id)
  ∀ R Q, full R → full Q → Disjoint R Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id) →
    (S ∩ R).card = 2 → (S ∩ Q).card = 2 → (∀ r ∈ S ∩ R, (r ∩ Q.biUnion id).card = 5) →
    (∀ r ∈ S ∩ Q, (r ∩ R.biUnion id).card = 5) →
  (let D := (S ∩ R).biUnion id ∩ (S ∩ Q).biUnion id
  let n := fun v => (v \ (S.erase v).biUnion id).card
  ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ S \ (R ∪ Q) = {u,v,w} ∧
    n u = 3 ∧ n v = 4 ∧ n w = 4 ∧ (v ∩ D).card = 2 ∧ (w ∩ D).card = 2 ∧
    v.card = 6 ∧ w.card = 6 ∧ Disjoint v w) →
  ∃ K : Finset (Finset (ℝ × ℝ)), K.card = 4 ∧
  (∀ k ∈ K, line k ∧ k.card = 7 ∧ (k \ (K.erase k).biUnion id).card = 5) ∧
  let rays := fun J : Finset (Finset (ℝ × ℝ)) =>
    J.card = 5 ∧ (∀ m ∈ J, line m ∧ m ∉ K) ∧
      (∀ k ∈ K, k \ (K.erase k).biUnion id ⊆ J.biUnion id)
  ∃ A B C, rays A ∧ rays B ∧ rays C ∧ (A ∩ B).card ≤ 1 ∧
    (B ∩ C).card ≤ 1 ∧ (C ∩ A).card ≤ 1 ∧ Disjoint (A ∩ B) C

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ),
  let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  ¬ (∃ K : Finset (Finset (ℝ × ℝ)), K.card = 4 ∧
  (∀ k ∈ K, line k ∧ k.card = 7 ∧ (k \ (K.erase k).biUnion id).card = 5) ∧
  let rays := fun J : Finset (Finset (ℝ × ℝ)) =>
    J.card = 5 ∧ (∀ m ∈ J, line m ∧ m ∉ K) ∧
      (∀ k ∈ K, k \ (K.erase k).biUnion id ⊆ J.biUnion id)
  ∃ A B C, rays A ∧ rays B ∧ rays C ∧ (A ∩ B).card ≤ 1 ∧
    (B ∩ C).card ≤ 1 ∧ (C ∩ A).card ≤ 1 ∧ Disjoint (A ∩ B) C)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro build exclude X gc line cap flat four cover M G ng all sep priv comp Z nz core cross budget per reuse x xz S c R hr k Q hq ne m shape
  obtain ⟨lr,nr,szr⟩ := (all R).mp hr
  obtain ⟨lq,nq,szq⟩ := (all Q).mp hq
  obtain ⟨d,e⟩ := sep R hr Q hq ne.symm
  apply exclude X
  exact build X gc cap x (mem_sdiff.mp xz).1 S c R Q ⟨lr,nr,szr,(comp R hr).1⟩
    ⟨lq,nq,szq,(comp Q hq).1⟩ d e k m
    (fun r rr => (reuse x xz S c R hr r rr).2.2 Q hq ne)
    (fun r rq => (reuse x xz S c Q hq r rq).2.2 R hr ne.symm) shape

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1




/-!
# Extracting three resolutions

Deleting the short line u leaves the target x and three collinear
points p, q, z. The latter are all nonseparable by linear forms.
Transferring tangents at the four corners forces each of the three
supports to contain the two diagonals. Their other five lines cover
all twenty private points.

A line common to the resolutions at p and q divides every septic
supported on those two nodes. Apply this to the six retained factors
times the line xz. The common line is necessarily xz. Thus there is
at most one, and the resolution at z cannot share it.
The degree-seven statement was adapted by @thatoneguy006. Interpolation
and missing-intersection arguments adapt @drdedge's proof in
lefttosolve2/open-math-agents PR #354602 (Apache-2.0), drawing on
Qiyue Tang, The Gasca–Maeztu conjecture in degree six, Lemmas 2.2 and 2.7.
The irreducibility argument follows @nikcron's Green69 revision in
lefttosolve2/open-math-agents PR #286368 (Apache-2.0).
-/

section
namespace OMA.S_g_gasca_maeztu_7

open scoped Classical

open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0

noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)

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

theorem five_through_other {X : Finset Point} (h : IsGC 7 X) {x : Point} (hx : x ∈ X) :
    ∃ u : Equation, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ ¬through u x ∧
      5 ≤ (lineSet X u).card := by
  obtain ⟨L, good, cover⟩ := h.2 x hx
  have e := cover_eq (X := X) (L := L) (x := x) cover
  have c := card_biUnion_le (s := univ) (t := fun i => lineSet X (L i))
  rw [e, card_erase_of_mem hx, h.1] at c
  by_contra! hh
  have g : ∀ i, (lineSet X (L i)).card ≤ 4 := by
    intro i
    have ne : ¬ through (L i) x := fun he => (cover x hx).mp ⟨i, he⟩ rfl
    exact Nat.le_of_lt_succ (hh _ (good i) ne)
  have b := c.trans (sum_le_sum (fun i _ => g i))
  norm_num at b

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

theorem line_upper {A : Finset Point} (h : IsGC 7 A)
    {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : (lineSet A u).card ≤ 8 := by
  have b := curve_capacity h (by decide : 1 ≤ 7) (form_ne_zero hu) (form_degree u)
  have cc : lineSet A u ⊆ A.filter (fun p => valAt p (form u) = 0) := by
    intro p hp
    have z := mem_filter.mp hp
    exact mem_filter.mpr ⟨z.1, (form_through _ _).mpr z.2⟩
  exact (card_le_card cc).trans (by omega)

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

def IsCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x

theorem cover_as_sets {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A)
    {L : Fin 7 → Equation} (good : ∀ i, proper (L i))
    (cov : ∀ p ∈ A, (∃ i, through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))) := by
  have inj : Function.Injective (fun i => lineSet A (L i)) := by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap := exclusive_nodes h hx good cov i
    have sub : lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)) := by
      exact fun a ha => mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩, eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

private theorem irreducible_crossing {u : Equation} {p q : Point}
    (hp : through u p) (hq : ¬ through u q) : Irreducible (form u) := by
  have e : (form u).totalDegree = 1 := by
    have a := (form_through _ _).mpr hp
    have b := mt (form_through _ _).mp hq
    have d := form_degree u
    by_contra hn
    have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt, aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f : form u = 0 := by ext i; simpa [z] using ha i
  simp [f] at e

private theorem cp_factor {F : Curve} (hp : Prime F) {ι : Type} (s : Finset ι)
    (g : ι → Curve) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j, mem_insert_of_mem hj, h⟩

private theorem cp_through {u v : Equation} (d : form u ∣ form v) {p : Point}
    (h : through u p) : through v p := by
  have a := (form_through _ _).mpr h
  have b := map_dvd (valAt p) d
  rw [a, zero_dvd_iff] at b
  exact (form_through _ _).mp b

theorem trace_factor {X : Finset Point} {u : Equation} {x : Point}
    (hu : (lineSet X u).Nonempty) (hx : ¬ through u x)
    {n : ℕ} {L : Fin n → Equation} (hL : ∀ j, ¬ through (L j) x)
    (d : form u ∣ ∏ j, form (L j)) :
    ∃ j, lineSet X (L j) = lineSet X u := by
  obtain ⟨y,hy⟩ := hu
  have hy' := (mem_filter.mp hy).2
  have hu' := irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩ := cp_factor hu'.prime univ (fun j => form (L j)) d
  have hr := hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i, ?_⟩
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨cp_through hr, cp_through hi⟩

end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem gc_separator_multiple {X : Finset Point} {n : ℕ} (h : IsGC n X)
    {x : Point} {P F : Curve} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
    (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
    (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
  have nz : valAt x F ≠ 0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e : y = x
    · subst y; exact hx
    exact zf y hy e
  let c := valAt x P / valAt x F
  refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases e : y = x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e, zf y hy e, zero_mul, sub_self]

end
end OMA.S_g_gasca_maeztu_7

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0

def CanSep (d : ℕ) (Y : Finset Point) (x : Point) : Prop :=
  ∃ G, Separates d Y x G

theorem interpolate_users {Y : Finset Point} {d : ℕ} (g : ↥Y → ℝ)
    (h : ∀ x : ↥Y, g x ≠ 0 → CanSep d Y x.val) :
    ∃ G : DSpace d, samples Y d G = g := by
  have step (x : ↥Y) : ∃ G : DSpace d, ∀ y : ↥Y,
      samples Y d G y = if y = x then g x else 0 := by
    by_cases e : g x = 0
    · exact ⟨0, fun y => by simp [e]⟩
    obtain ⟨P, hp, hx, hz⟩ := h x e
    refine ⟨⟨(g x / valAt x.val P) • P, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩, ?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x, G x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp

theorem exists_nonuser {Y : Finset Point} {d : ℕ}
    (hcard : (d+2)*(d+1)/2 < Y.card) : ∃ x ∈ Y, ¬ CanSep d Y x := by
  by_contra! hh
  have hs : Function.Surjective (samples Y d) :=
    fun g => interpolate_users g (fun x _ => hh _ x.property)
  have : Module.Finite ℝ (DSpace d) := Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide : 0 < 2)
    nlinarith)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at le
  exact hcard.not_ge le

theorem second_nonuser {Y : Finset Point} {d : ℕ} {x : Point}
    (hx : x ∈ Y) (hn : ¬ CanSep d Y x) {G : Curve} (hd : G.totalDegree ≤ d)
    (hxG : valAt x G ≠ 0) :
    ∃ y ∈ Y, y ≠ x ∧ ¬ CanSep d Y y ∧ valAt y G ≠ 0 := by
  by_contra! hc
  let g : ↥Y → ℝ := fun y => if y.val = x then 0 else valAt y.val G
  have hc' (y : ↥Y) (hy : g y ≠ 0) : CanSep d Y y.val := by
    by_cases he : y.val = x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩ := interpolate_users g hc'
  have e (y : Point) (hy : y ∈ Y) : valAt y F.val = if y = x then 0 else valAt y G :=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]

theorem pair_curve {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q : Point} (hp : p ∈ Y) (hq : q ∈ Y) (ne : q ≠ p)
    (hu : ¬ CanSep d Y q) :
    ∃ T : Curve, T.totalDegree ≤ d ∧ valAt p T ≠ 0 ∧
      ∀ z ∈ Y, z ≠ p → z ≠ q → valAt z T = 0 := by
  have hsize : ((Y.erase p).erase q).card < (d+2)*(d+1)/2 := by
    have qq := mem_erase.mpr ⟨ne,hq⟩
    have pos := card_pos.mpr ⟨q,qq⟩
    rw [card_erase_of_mem hp] at pos
    rw [card_erase_of_mem qq, card_erase_of_mem hp]
    omega
  obtain ⟨T, hn, hd, hz⟩ := small_vanishing d _ hsize
  have zT (z : Point) (hzy : z ∈ Y) (np : z ≠ p) (nq : z ≠ q) : valAt z T = 0 :=
    hz z (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨np,hzy⟩⟩)
  refine ⟨T,hd,?_,zT⟩
  intro ep
  have eq : valAt q T = 0 := by
    by_contra eq
    apply hu
    refine ⟨T,hd,eq,?_⟩
    intro z hzy nq
    by_cases np : z = p
    · subst z; exact ep
    exact zT z hzy np nq
  apply mul_ne_zero nf hn
  apply vanishing_zero h
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left hd _).trans df)
  intro z hzx
  rw [map_mul]
  by_cases e : valAt z F = 0
  · rw [e,zero_mul]
  apply mul_eq_zero_of_right
  by_cases np : z = p
  · subst z; exact ep
  by_cases nq : z = q
  · subst z; exact eq
  exact zT z ((hy z).mpr ⟨hzx,e⟩) np nq

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem line_separates_two {p q : Point} (ne : q ≠ p) :
    ∃ L : Curve, L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
  by_cases eq : q.1 = p.1
  · have e : p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)

theorem divisor_of_pair {X : Finset Point} {n : ℕ} {Z A B G : Curve} {p q : Point}
    (h : IsGC n X) (ha : Separates n X p A) (hb : Separates n X q B)
    (da : Z ∣ A) (db : Z ∣ B) (dg : G.totalDegree ≤ n)
    (zg : ∀ y ∈ X, y ≠ p → y ≠ q → valAt y G = 0) :
    Z ∣ G := by
  let c := valAt p G / valAt p A
  have dg' : (G - C c * A).totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le dg ?_)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have nb : B ≠ 0 := fun e => hb.2.1 (by rw [e,map_zero])
  have zz : ∀ y ∈ X, y ≠ q → valAt y (G - C c * A) = 0 := by
    intro y hy nq
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases np : y = p
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [zg y hy np nq, ha.2.2 y hy np, mul_zero, sub_self]
  have dvd := db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
  have plus := dvd_add dvd (dvd_mul_of_dvd_right da (C c))
  rwa [sub_add_cancel] at plus

private theorem lin_prime {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext i; simpa [z] using ha i
  simp [e] at h

theorem common_linear_factor {X Y : Finset Point} {n d : ℕ} {F Z : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1) (dz : Z.totalDegree = 1)
    (common : ∀ x ∈ Y, ¬ CanSep d Y x → ∃ A, Separates n X x A ∧ Z ∣ A) :
    Z ∣ F := by
  by_contra nd
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := d) (by omega)
  obtain ⟨q,hq,ne,nq,_⟩ := second_nonuser hp np (G := 1) (by simp) (by simp)
  obtain ⟨A,hA,dA⟩ := common p hp np
  obtain ⟨B,hB,dB⟩ := common q hq nq
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne nq
  have dft : (F*T).totalDegree ≤ n :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
  have zft (y : Point) (yx : y ∈ X) (np' : y ≠ p) (nq' : y ≠ q) :
      valAt y (F*T) = 0 := by
    rw [map_mul]
    by_cases e : valAt y F = 0
    · rw [e,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,e⟩) np' nq',mul_zero]
  have div := divisor_of_pair h hA hB dA dB dft zft
  obtain ⟨U,rfl⟩ := ((lin_prime dz).dvd_mul.mp div).resolve_left nd
  have nz : Z*U ≠ 0 := fun e => nt (by rw [e,map_zero])
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),dz] at dt
  obtain ⟨L,dl,ql,pl⟩ := line_separates_two ne
  have deg : (L*U).totalDegree ≤ d := (totalDegree_mul ..).trans
    ((Nat.add_le_add_right dl _).trans dt)
  rw [map_mul] at nt
  have pn : valAt p (L*U) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero pl (right_ne_zero_of_mul nt)
  obtain ⟨r,hr,rp,nr,rl⟩ := second_nonuser hp np deg pn
  have rq : r ≠ q := by
    rintro rfl
    exact rl (by rw [map_mul,ql,zero_mul])
  obtain ⟨D,hD,dD⟩ := common r hr nr
  have ez := zt r hr rp rq
  rw [map_mul] at ez rl
  have zr := (mul_eq_zero.mp ez).resolve_right (right_ne_zero_of_mul rl)
  have zD := map_dvd (valAt r) dD
  rw [zr, zero_dvd_iff] at zD
  exact hD.2.1 zD

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

def jet (u : Equation) (z : Point) (P : Curve) : ℝ :=
  u.2.1 * valAt z (pderiv 0 P) - u.1 * valAt z (pderiv 1 P)

theorem jet_mul (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P*Q) = jet u z P * valAt z Q + valAt z P * jet u z Q := by
  unfold jet
  simp only [pderiv_mul,map_add,map_mul]
  ring

theorem jet_sub (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P-Q) = jet u z P - jet u z Q := by
  unfold jet
  simp only [map_sub]
  ring

theorem jet_form (u v : Equation) (z : Point) :
    jet u z (form v) = u.2.1 * v.1 - u.1 * v.2.1 := by
  simp [jet,form,pderiv_X,valAt]

theorem jet_scalar (u : Equation) (z : Point) (c : ℝ) (P : Curve) :
    jet u z (C c * P) = c * jet u z P := by
  simp only [jet,pderiv_C_mul,map_mul,show valAt z (C c) = c by simp [valAt]]
  ring

theorem line_dvd_form {u v : Equation} {z : Point}
    (hg : proper u) (hu : through u z) (hv : through v z)
    (hd : u.2.1 * v.1 - u.1 * v.2.1 = 0) :
    form u ∣ form v := by
  have ex : ∃ c : ℝ, v.1 = c*u.1 ∧ v.2.1 = c*u.2.1 := by
    rcases hg with h|h
    · refine ⟨v.1/u.1,(div_mul_cancel₀ _ h).symm,?_⟩
      field_simp
      nlinarith
    refine ⟨v.2.1/u.2.1,?_,(div_mul_cancel₀ _ h).symm⟩
    field_simp
    nlinarith
  obtain ⟨c,a,b⟩ := ex
  have e : v.2.2 = c*u.2.2 := by
    unfold through at hu hv
    rw [a,b] at hv
    linear_combination hv - c*hu
  refine ⟨C c, ?_⟩
  unfold form
  rw [a,b,e,map_mul,map_mul,map_mul]
  ring

theorem nonuser_jet {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q z : Point} {u : Equation} {A B : Curve}
    (hp : p ∈ Y) (hq : q ∈ Y) (ne : p ≠ q) (np : ¬ CanSep d Y p) (nq : ¬ CanSep d Y q)
    (ha : Separates n X p A) (hb : Separates n X q B)
    (fz : valAt z F = 0) (jf : jet u z F = 0) (ja : jet u z A = 0) :
    jet u z B = 0 := by
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne.symm nq
  let a := valAt p (F*T) / valAt p A
  let G := F*T - C a*A
  have gd : G.totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have gz (y : Point) (yx : y ∈ X) (n : y ≠ q) : valAt y G = 0 := by
    unfold G
    rw [map_sub,map_mul (valAt y) (C a),show valAt y (C a) = a by simp [valAt]]
    by_cases e : y = p
    · subst y; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [ha.2.2 y yx e,mul_zero,sub_zero,map_mul]
    by_cases yy : valAt y F = 0
    · rw [yy,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,yy⟩) e n,mul_zero]
  have ng : valAt q G ≠ 0 := by
    unfold G
    rw [map_sub,map_mul (valAt q) (C a),ha.2.2 _ ((hy q).mp hq).1 ne.symm,mul_zero,
      sub_zero,map_mul]
    apply mul_ne_zero ((hy q).mp hq).2
    intro eq
    apply np
    refine ⟨T,dt,nt,?_⟩
    intro y yy ee
    by_cases e : y = q
    · subst y; exact eq
    exact zt y yy ee e
  let b := valAt q B / valAt q G
  have eq : B = C b * G := by
    refine sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)
    · refine (totalDegree_sub ..).trans (max_le hb.1 ?_)
      exact (totalDegree_mul ..).trans (by simpa using gd)
    intro y yx
    rw [map_sub,map_mul,show valAt y (C b) = b by simp [valAt]]
    by_cases yy : y = q
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ng).symm
    rw [hb.2.2 y yx yy,gz y yx yy,mul_zero,sub_self]
  rw [eq,jet_scalar]
  unfold G
  rw [jet_sub,jet_mul,jet_scalar,jf,fz,ja]
  ring

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem sep_of_cover {Y : Finset Point} {n : ℕ} {p : Point} (hp : p ∈ Y)
    (L : Fin n → Equation) (cov : ∀ y ∈ Y, (∃ i, through (L i) y) ↔ y ≠ p) :
    Separates n Y p (∏ i, form (L i)) := by
  refine ⟨(totalDegree_finsetProd univ (fun i => form (L i))).trans ?_,?_,?_⟩
  · simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => form_degree (L i)))
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact ((cov p hp).mp ⟨i,(form_through ..).mp e⟩) rfl
  intro y hy ne
  obtain ⟨i,hi⟩ := (cov y hy).mpr ne
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)

theorem simple_hits {X : Finset Point} {u : Equation} {p : Point}
    (g : proper u) (hu : (lineSet X u).card = 7) (hp : ¬ through u p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p)
    (nom : ∀ j, lineSet X (L j) ≠ lineSet X u) :
    (∀ j, ∃ y ∈ lineSet X u, through (L j) y) ∧
    ∀ z ∈ lineSet X u, ∃! j, through (L j) z := by
  let S := lineSet X u
  have sel (y : ↥S) : ∃ j, through (L j) y.val := by
    obtain ⟨hy,huy⟩ := mem_filter.mp y.property
    apply (cover y.val hy).mpr
    rintro he
    exact hp (he ▸ huy)
  choose f hf using sel
  have one (j : Fin 7) (x y : ↥S) (a : through (L j) x.val) (b : through (L j) y.val) :
      x = y := by
    have h1 : IsLine X (lineSet X (L j)) := ⟨_,good j,rfl⟩
    have h2 : IsLine X S := ⟨_,g,rfl⟩
    have h := h1.overlap h2 (nom j)
    apply Subtype.ext
    exact card_le_one.mp h x.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp x.property).1,a⟩,x.property⟩) y.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp y.property).1,b⟩,y.property⟩)
  have inj : Function.Injective f := by
    intro x y hxy
    exact one (f x) x y (hf x) (by rw [hxy];exact hf y)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa [S] using hu⟩).2
  constructor
  · intro j
    obtain ⟨x,rfl⟩ := sur j
    exact ⟨x.val,x.property,hf x⟩
  intro z hz
  let t : ↥S := ⟨z,hz⟩
  refine ⟨f t,hf t,?_⟩
  intro j hj
  obtain ⟨x,rfl⟩ := sur j
  exact congrArg f (one (f x) x t (hf x) hj)

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

def SevenTrace (X A : Finset Point) : Prop := IsLine X A ∧ A.card = 7
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem rect_product {A : Finset Point} {F : Finset (Finset Point)}
    (lines : ∀ l ∈ F, IsLine A l) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ F.card ∧
        ∀ p ∈ A, valAt p f = 0 ↔ p ∈ F.biUnion id := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  refine ⟨∏ t ∈ F, form (u t),
    prod_ne_zero_iff.mpr (fun t ht => form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := F) (fun t _ => form_degree (u t)))
  intro p hp
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨t,ht,z⟩
    refine ⟨t,ht,?_⟩
    change p ∈ t
    rw [(hu t (lines t ht)).2]
    exact mem_filter.mpr ⟨hp,(form_through _ _).mp z⟩
  · rintro ⟨t,ht,z⟩
    change p ∈ t at z
    rw [(hu t (lines t ht)).2] at z
    exact ⟨t,ht,(form_through _ _).mpr (mem_filter.mp z).2⟩

def SmallCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card ≤ 2 ∧ (∀ L ∈ S, IsLine A L) ∧ S.biUnion id = A.erase x

theorem small_cover_exists {A : Finset Point} (h : IsGC 2 A) :
    ∃ S : Point → Finset (Finset Point), ∀ x ∈ A, SmallCover A x (S x) := by
  have ex : ∀ x ∈ A, ∃ T, SmallCover A x T := by
    intro x hx
    obtain ⟨L,g,c⟩ := h.2 x hx
    refine ⟨univ.image (fun i => lineSet A (L i)),card_image_le.trans (by simp),?_,?_⟩
    · intro T hT
      obtain ⟨i,_,rfl⟩ := mem_image.mp hT
      exact ⟨L i,g i,rfl⟩
    rw [image_biUnion]
    ext p
    simp only [id_eq,mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
    constructor
    · rintro ⟨i,hp,hi⟩
      exact ⟨(c p hp).mp ⟨i,hi⟩,hp⟩
    · rintro ⟨ne,hp⟩
      obtain ⟨i,hi⟩ := (c p hp).mpr ne
      exact ⟨i,hp,hi⟩
  choose! S hs using ex
  exact ⟨S,hs⟩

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

theorem At.locate (h : At X x S) {p : Point} (hp : p ∈ X) (ne : p ≠ x) :
    ∃ t ∈ S, p ∈ t := by
  have e : p ∈ S.biUnion id := h.2.2.symm ▸ mem_erase.mpr ⟨ne,hp⟩
  exact mem_biUnion.mp e

theorem seats {W : Carrier} (h : IsLine X v) (hl : ∀ m ∈ T, IsLine X m)
    (nv : v ∉ T) (sub : W ⊆ v) (hit : ∀ p ∈ W, ∃ m ∈ T, p ∈ m) : W.card ≤ T.card := by
  have inc : W ⊆ T.biUnion (fun m => v ∩ m) := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := hit p hp
    exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨sub hp,pm⟩⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul T (fun m => (v ∩ m).card) 1
    (fun m hm => h.overlap (hl m hm) (fun e => nv (e.symm ▸ hm)))

theorem At.avoid_shortage (h : At X y T) (hr : IsLine X r) (n : r ∉ T)
    (E : Family) (he : E ⊆ T) (miss : ∀ m ∈ E, Disjoint r m) :
    (r.erase y).card + E.card ≤ 7 := by
  have le : (r.erase y).card ≤ (T \ E).card := by
    apply seats hr (fun m hm => h.2.1 m (mem_sdiff.mp hm).1)
      (fun e => n (mem_sdiff.mp e).1) (erase_subset y r)
    intro p hp
    obtain ⟨ne,pr⟩ := mem_erase.mp hp
    obtain ⟨m,hm,pm⟩ := h.locate (hr.sub pr) ne
    exact ⟨m,mem_sdiff.mpr ⟨hm,fun me => disjoint_left.mp (miss m me) pr pm⟩,pm⟩
  have e := card_le_card he
  have z := h.1
  rw [card_sdiff_of_subset he] at le
  omega

theorem At.force_or_mem (h : At X y T) (hr : SevenTrace X r)
    (hv : v ∈ T) (dv : Disjoint r v) : r ∈ T ∨ y ∈ r := by
  by_cases c : r ∈ T
  · exact .inl c
  right
  by_contra no
  have e := h.avoid_shortage hr.1 c {v} (by simp [hv]) (by simp [dv])
  rw [card_singleton,erase_eq_of_notMem no,hr.2] at e
  omega

structure Block (X : Carrier) (K : Family) : Prop where
  lines : ∀ r ∈ K, IsLine X r
  sep : ∀ r ∈ K, ∀ s ∈ K, r ≠ s → Disjoint r s

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

variable {X A B C Z : Carrier} {x y : Point} {r s : Carrier} {R Q P S K L N : Family}

private theorem upper (A : Carrier) (K : Family)
    (le : ∀ m ∈ K, (A ∩ m).card ≤ 3) :
    (K.biUnion fun m => A ∩ m).card ≤ K.card * 3 := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul K (fun m => (A ∩ m).card) 3 le

private theorem pack (cover : ∀ y ∈ A, ∃ m ∈ K, y ∈ m)
    (le : ∀ m ∈ K, (A ∩ m).card ≤ 3) (five : K.card = 5) :
    A.card ≤ 15 ∧ (15 ≤ A.card → ∀ y ∈ A, ∀ r ∈ K, ∀ s ∈ K, y ∈ r → y ∈ s → r = s) := by
  have inc : A ⊆ K.biUnion (fun m => A ∩ m) := by
    intro y hy
    obtain ⟨m,hm,ym⟩ := cover y hy
    exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨hy,ym⟩⟩
  constructor
  · have e := (card_le_card inc).trans (upper A K le)
    omega
  · intro low y hy r hr s hs yr ys
    by_contra ne
    let U := (K.erase r).biUnion (fun m => A ∩ m)
    have eu : U.card ≤ 12 := by
      have d := upper A (K.erase r) (fun m hm => le _ (mem_of_mem_erase hm))
      rw [card_erase_of_mem hr,five] at d
      exact d
    have yu : y ∈ U := mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨Ne.symm ne,hs⟩,mem_inter.mpr ⟨hy,ys⟩⟩
    have pos := card_pos.mpr (show ((A ∩ r) ∩ U).Nonempty from
      ⟨y,mem_inter.mpr ⟨mem_inter.mpr ⟨hy,yr⟩,yu⟩⟩)
    have un := card_union_add_card_inter (A ∩ r) U
    have eq : K.biUnion (fun m => A ∩ m) = (A ∩ r) ∪ U := by
      unfold U
      rw [← biUnion_insert,insert_erase hr]
    rw [eq] at inc
    have v := card_le_card inc
    have w := le _ hr
    omega

structure Sheet (X : Carrier) (x : Point) (S R : Family) : Prop where
  cap : ∀ l, IsLine X l → l.card ≤ 7
  lines : ∀ m ∈ R, IsLine X m
  five : R.card = 5
  thirty : (R.biUnion id).card = 30
  cov : At X x S
  two : (S ∩ R).card = 2

theorem Sheet.rigid (h : Sheet X x S R) :
    ((S ∩ R).biUnion id).card = 14 ∧
    (∀ y ∈ R.biUnion id, y ∉ (S ∩ R).biUnion id → ∀ r ∈ S, ∀ s ∈ S, y ∈ r → y ∈ s → r = s) := by
  let D := (S ∩ R).biUnion id
  let Y := ((R.biUnion id) \ D).erase x
  have sub : D ⊆ R.biUnion id := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨m,(mem_inter.mp hm).2,pm⟩
  have diff : (R.biUnion id \ D).card = 30 - D.card := by rw [card_sdiff_of_subset sub,h.thirty]
  have big : D.card ≤ 14 := by
    apply card_biUnion_le.trans
    have e := sum_le_card_nsmul (S ∩ R) (fun m => m.card) 7
      (fun m hm => h.cap _ (h.lines _ (mem_inter.mp hm).2))
    rw [h.two] at e
    exact e
  have low : 15 ≤ Y.card ∧ 29 ≤ Y.card + D.card := by
    unfold Y
    by_cases e : x ∈ (R.biUnion id \ D)
    · rw [card_erase_of_mem e]
      omega
    · rw [erase_eq_of_notMem e]
      omega
  have V : (R \ S).card = 3 := by
    have e := card_sdiff_add_card_inter R S
    rw [inter_comm,h.two,h.five] at e
    omega
  have U : (S \ R).card = 5 := by
    have e := card_sdiff_add_card_inter S R
    rw [h.two,h.cov.1] at e
    omega
  have non (y) (yd : y ∉ D) (r) (rs : r ∈ S) (yr : y ∈ r) : r ∈ S \ R :=
    mem_sdiff.mpr ⟨rs,fun e => yd (mem_biUnion.mpr ⟨r,mem_inter.mpr ⟨rs,e⟩,yr⟩)⟩
  have cover : ∀ y ∈ Y, ∃ m ∈ S \ R, y ∈ m := by
    intro y hy
    obtain ⟨ne,yd⟩ := mem_erase.mp hy
    obtain ⟨yr,yn⟩ := mem_sdiff.mp yd
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp yr
    obtain ⟨m,hm,ym⟩ := h.cov.locate ((h.lines _ hl).sub yl) ne
    exact ⟨m,non y yn m hm ym,ym⟩
  have le : ∀ m ∈ S \ R, (Y ∩ m).card ≤ 3 := by
    intro m hm
    obtain ⟨ms,mr⟩ := mem_sdiff.mp hm
    rw [← V]
    apply seats (h.cov.2.1 _ ms) (fun l hl => h.lines _ (mem_sdiff.mp hl).1)
      (fun e => mr (mem_sdiff.mp e).1) inter_subset_right
    intro y hy
    obtain ⟨yr,yn⟩ := mem_sdiff.mp (mem_of_mem_erase (mem_inter.mp hy).1)
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp yr
    exact ⟨l,mem_sdiff.mpr ⟨hl,fun e => yn (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨e,hl⟩,yl⟩)⟩,yl⟩
  obtain ⟨up,uniq⟩ := pack cover le U
  refine ⟨show D.card = 14 by omega,?_⟩
  intro y yr yn r rs s ss pr ps
  have ne : y ≠ x := fun e => h.cov.avoid rs (e ▸ pr)
  exact uniq low.1 y (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨yr,yn⟩⟩)
    _ (non _ yn _ rs pr) _ (non _ yn _ ss ps) pr ps

theorem Sheet.paired (h : Sheet X x S R) : Block X (S ∩ R) ∧ ∀ m ∈ S ∩ R, m.card = 7 := by
  have hl : ∀ m ∈ S ∩ R, IsLine X m := fun _ hm => h.lines _ (mem_inter.mp hm).2
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp h.two
  have ca := h.cap a (hl a (by simp [e]))
  have cb := h.cap b (hl b (by simp [e]))
  have cu := h.rigid.1
  rw [e] at cu
  simp at cu
  have z := card_union_add_card_inter a b
  have d : Disjoint a b := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨⟨hl,?_⟩,?_⟩
  · intro r hr s hs n
    simp only [e,mem_insert,mem_singleton] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
    · exact (n rfl).elim
    · exact d
    · exact d.symm
    · exact (n rfl).elim
  · intro r hr
    simp only [e,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> omega

variable {v w t : Carrier}
theorem Sheet.unique (sh : Sheet X x S R)
    (vr : v ∈ R \ S) (ms : s ∈ S \ R) (yv : y ∈ v) (ys : y ∈ s)
    (wr : w ∈ R \ S) (ts : t ∈ S \ R) (yw : y ∈ w) (yt : y ∈ t) :
    (w,t) = (v,s) := by
  by_contra no
  let I := (R \ S) ×ˢ (S \ R)
  let W := ((R.biUnion id) \ (S ∩ R).biUnion id).erase x
  have sub : (S ∩ R).biUnion id ⊆ R.biUnion id := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨m,(mem_inter.mp hm).2,pm⟩
  have big : 15 ≤ W.card := by
    have size : ((R.biUnion id) \ (S ∩ R).biUnion id).card = 16 := by
      rw [card_sdiff_of_subset sub,sh.thirty,sh.rigid.1]
    unfold W
    by_cases e : x ∈ (R.biUnion id) \ (S ∩ R).biUnion id
    · rw [card_erase_of_mem e,size]
    · rw [erase_eq_of_notMem e,size];omega
  have count : I.card = 15 := by
    have h1 := card_sdiff_add_card_inter R S
    have h2 := card_sdiff_add_card_inter S R
    rw [inter_comm,sh.two,sh.five] at h1
    rw [sh.two,sh.cov.1] at h2
    unfold I
    rw [card_product,show (R \ S).card = 3 by omega,show (S \ R).card = 5 by omega]
  have overlap (i : Carrier × Carrier) (hi : i ∈ I) : (i.1 ∩ i.2).card ≤ 1 := by
    obtain ⟨a,b⟩ := mem_product.mp hi
    exact (sh.lines _ (mem_sdiff.mp a).1).overlap (sh.cov.2.1 _ (mem_sdiff.mp b).1)
      (fun e => (mem_sdiff.mp b).2 (e ▸ (mem_sdiff.mp a).1))
  let J := I.erase (v,s)
  have inc : W ⊆ J.biUnion (fun i => i.1 ∩ i.2) := by
    intro p hp
    obtain ⟨ne,pw⟩ := mem_erase.mp hp
    obtain ⟨pr,pk⟩ := mem_sdiff.mp pw
    obtain ⟨m,mr,pm⟩ := mem_biUnion.mp pr
    obtain ⟨n,ns,pn⟩ := sh.cov.locate ((sh.lines _ mr).sub pm) ne
    have out : (m,n) ∈ I := mem_product.mpr
      ⟨mem_sdiff.mpr ⟨mr,fun e => pk (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨e,mr⟩,pm⟩)⟩,
        mem_sdiff.mpr ⟨ns,fun e => pk (mem_biUnion.mpr ⟨n,mem_inter.mpr ⟨ns,e⟩,pn⟩)⟩⟩
    by_cases eq : (m,n) = (v,s)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have py := card_le_one.mp (overlap _ out) p (mem_inter.mpr ⟨pm,pn⟩)
        y (mem_inter.mpr ⟨yv,ys⟩)
      subst p
      exact mem_biUnion.mpr ⟨(w,t),mem_erase.mpr ⟨no,mem_product.mpr ⟨wr,ts⟩⟩,mem_inter.mpr ⟨yw,yt⟩⟩
    · exact mem_biUnion.mpr ⟨(m,n),mem_erase.mpr ⟨eq,out⟩,mem_inter.mpr ⟨pm,pn⟩⟩
  have up := ((card_le_card inc).trans card_biUnion_le).trans
    (sum_le_card_nsmul J (fun i => (i.1 ∩ i.2).card) 1 (fun i hi => overlap i (mem_of_mem_erase hi)))
  have sz : J.card = 14 := by
    unfold J
    rw [card_erase_of_mem (show (v,s) ∈ I from mem_product.mpr ⟨vr,ms⟩),count]
  rw [sz] at up
  exact (show ¬ 15 ≤ 14 by decide) (big.trans up)

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical

variable {X A B C D Y Z : Carrier} {x y z : Point} {r s u v w : Carrier}
  {K L S R Q P : Family} {G : Finset Family}

structure HardFive (X Y D : Carrier) : Prop where
  sub : Y ⊆ X
  inside : D ⊆ Y
  non : D.Nonempty
  bad : ∀ p ∈ D, ¬ CanSep 5 Y p
  all : ∀ p ∈ Y, ¬ CanSep 5 Y p → p ∈ D

theorem HardFive.rule (b : HardFive X Y D) (hp : x ∈ D) {F : Curve}
    (deg : F.totalDegree ≤ 5) (avoid : valAt x F ≠ 0) :
    ∃ p ∈ D, p ≠ x ∧ valAt p F ≠ 0 := by
  obtain ⟨p,py,ne,no,e⟩ := second_nonuser (b.inside hp) (b.bad _ hp) deg avoid
  exact ⟨p,b.all _ py no,ne,e⟩

theorem HardFive.peel (b : HardFive X Y D) (hl : ∀ l ∈ R, IsLine X l)
    (small : (D \ R.biUnion id).card + R.card ≤ 6) : D ⊆ R.biUnion id := by
  intro x hx
  by_contra no
  let T := (D \ R.biUnion id).erase x
  have sep (p) (hp : p ∈ T) := line_separates_two (mem_erase.mp hp).1
  choose! F deg van nz using sep
  have e := card_erase_add_one (mem_sdiff.mpr ⟨hx,no⟩)
  change T.card + 1 = (D \ R.biUnion id).card at e
  obtain ⟨H,_,dh,eh⟩ := rect_product hl
  have dg : (H * ∏ t ∈ T, F t).totalDegree ≤ 5 := by
    apply (totalDegree_mul ..).trans
    have df : (∏ t ∈ T, F t).totalDegree ≤ T.card := by
      apply (totalDegree_finsetProd T F).trans
      simpa using sum_le_card_nsmul T (fun t => (F t).totalDegree) 1 deg
    omega
  have xh : valAt x H ≠ 0 := fun eq => no ((eh x (b.sub (b.inside hx))).mp eq)
  have n : valAt x (H * ∏ t ∈ T, F t) ≠ 0 := by
    rw [map_mul,map_prod]
    exact mul_ne_zero xh (prod_ne_zero_iff.mpr nz)
  obtain ⟨p,hp,ne,pn⟩ := b.rule hx dg n
  rw [map_mul,map_prod] at pn
  have pm : p ∉ R.biUnion id := fun h => pn (by rw [(eh _ (b.sub (b.inside hp))).mpr h,zero_mul])
  have pt : p ∈ T := mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hp,pm⟩⟩
  exact pn (by rw [prod_eq_zero pt (van p pt),mul_zero])

theorem HardFive.off (b : HardFive X (X \ (S ∩ R).biUnion id) D) (gc : IsGC 2 (X \ R.biUnion id))
    (hl : ∀ l ∈ R, IsLine X l) (n : (R \ S).card = 3) : D ⊆ (R \ S).biUnion id := by
  obtain ⟨T,ht⟩ := small_cover_exists gc
  intro x hx
  by_contra miss
  have no : x ∉ R.biUnion id := by
    intro xr
    obtain ⟨m,mr,xm⟩ := mem_biUnion.mp xr
    by_cases ms : m ∈ S
    · exact (mem_sdiff.mp (b.inside hx)).2 (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨ms,mr⟩,xm⟩)
    exact miss (mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨mr,ms⟩,xm⟩)
  have xa := b.sub (b.inside hx)
  obtain ⟨size,lines,eq⟩ := ht x (mem_sdiff.mpr ⟨xa,no⟩)
  obtain ⟨H,_,dh,eh⟩ := rect_product (A := X) (F := R \ S) (fun _ h => hl _ (mem_sdiff.mp h).1)
  obtain ⟨F,_,df,ef⟩ := rect_product lines
  rw [n] at dh
  have deg : (H*F).totalDegree ≤ 5 := (totalDegree_mul ..).trans (by omega)
  have xh : valAt x H ≠ 0 := by
    intro e
    obtain ⟨m,hm,xm⟩ := mem_biUnion.mp ((eh x xa).mp e)
    exact no (mem_biUnion.mpr ⟨m,(mem_sdiff.mp hm).1,xm⟩)
  have xf : valAt x F ≠ 0 := by
    intro e
    have z := (ef x (mem_sdiff.mpr ⟨xa,no⟩)).mp e
    rw [eq] at z
    exact notMem_erase _ _ z
  obtain ⟨p,hp,ne,nz⟩ := b.rule hx deg (by rw [map_mul];exact mul_ne_zero xh xf)
  obtain ⟨px,pv⟩ := mem_sdiff.mp (b.inside hp)
  rw [map_mul] at nz
  by_cases pr : p ∈ R.biUnion id
  · obtain ⟨m,hm,pm⟩ := mem_biUnion.mp pr
    have pe : p ∈ (R \ S).biUnion id :=
      mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨hm,fun e => pv (mem_biUnion.mpr
        ⟨m,mem_inter.mpr ⟨e,hm⟩,pm⟩)⟩,pm⟩
    exact nz (by rw [(eh p px).mpr pe,zero_mul])
  · have pm : p ∈ (T x).biUnion id := by rw [eq]; exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨px,pr⟩⟩
    exact nz (by rw [(ef _ (mem_sdiff.mpr ⟨px,pr⟩)).mpr pm,mul_zero])

theorem HardFive.cover (b : HardFive X (X \ K.biUnion id) D)
    (cov : At X x S) (ks : K ⊆ S) (two : K.card = 2) : D ⊆ (S \ K).biUnion id := by
  apply b.peel (fun _ h => cov.2.1 _ (mem_sdiff.mp h).1)
  have sub : D \ (S \ K).biUnion id ⊆ {x} := by
    intro p hp
    obtain ⟨pd,pe⟩ := mem_sdiff.mp hp
    obtain ⟨px,pk⟩ := mem_sdiff.mp (b.inside pd)
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨m,hm,pm⟩ := cov.locate px ne
    exact pe (mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨hm,fun e => pk (mem_biUnion.mpr ⟨m,e,pm⟩)⟩,pm⟩)
  have count := card_le_card sub
  rw [card_singleton] at count
  rw [card_sdiff_of_subset ks,cov.1,two]
  omega

theorem Sheet.v3 (h : Sheet X x S R) : (R \ S).card = 3 := by
  have e := card_sdiff_add_card_inter R S
  rw [inter_comm,h.two,h.five] at e
  omega

theorem Sheet.u5 (h : Sheet X x S R) : (S \ R).card = 5 := by
  have e := card_sdiff_add_card_inter S R
  rw [h.two,h.cov.1] at e
  omega

theorem Sheet.hard_exists (h : Sheet X x S R) (gc : IsGC 7 X) :
    ∃ D, HardFive X (X \ (S ∩ R).biUnion id) D := by
  let Y := X \ (S ∩ R).biUnion id
  have sub : (S ∩ R).biUnion id ⊆ X := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp hp
    exact (h.paired.1.lines _ hm).sub pm
  have big : (5+2)*(5+1)/2 < Y.card := by
    unfold Y
    rw [card_sdiff_of_subset sub,gc.1,h.rigid.1]
    decide
  obtain ⟨p,hp,hn⟩ := exists_nonuser (d := 5) big
  exact ⟨Y.filter (fun z => ¬ CanSep 5 Y z),sdiff_subset,
    filter_subset _ _,⟨p,mem_filter.mpr ⟨hp,hn⟩⟩,fun _ h => (mem_filter.mp h).2,
    fun _ h n => mem_filter.mpr ⟨h,n⟩⟩

theorem Sheet.hard (h : Sheet X x S R)
    (b : HardFive X (X \ (S ∩ R).biUnion id) D)
    (comp : IsGC 2 (X \ R.biUnion id)) (vr : v ∈ R \ S) (us : u ∈ S \ R)
    (yv : y ∈ v) (yu : y ∈ u) : y ∈ D := by
  have rows := b.off comp h.lines h.v3
  have cols := b.cover h.cov inter_subset_left h.two
  rw [sdiff_inter_self_left] at cols
  by_contra no
  have lim : (v ∩ (S \ R).biUnion id).card ≤ 5 := by
    rw [← h.u5]
    apply seats (h.lines _ (mem_sdiff.mp vr).1)
      (fun _ hm => h.cov.2.1 _ (mem_sdiff.mp hm).1)
      (fun e => (mem_sdiff.mp vr).2 (mem_sdiff.mp e).1) inter_subset_left
    exact fun _ e => mem_biUnion.mp (mem_inter.mp e).2
  have rows' : D ⊆ ((R \ S).erase v).biUnion id := by
    apply b.peel (fun _ e => h.lines _ (mem_sdiff.mp (mem_of_mem_erase e)).1)
    have sub : D \ ((R \ S).erase v).biUnion id ⊆ (v ∩ (S \ R).biUnion id).erase y := by
      intro p hp
      obtain ⟨pd,pm⟩ := mem_sdiff.mp hp
      obtain ⟨m,hm,mp⟩ := mem_biUnion.mp (rows pd)
      have eq : m = v := by
        by_contra ne
        exact pm (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ne,hm⟩,mp⟩)
      exact mem_erase.mpr ⟨fun e => no (e ▸ pd),mem_inter.mpr ⟨eq ▸ mp,cols pd⟩⟩
    have e := card_le_card sub
    rw [card_erase_of_mem (show y ∈ v ∩ (S \ R).biUnion id from
      mem_inter.mpr ⟨yv,mem_biUnion.mpr ⟨_,us,yu⟩⟩)] at e
    rw [card_erase_of_mem vr,h.v3]
    omega
  obtain ⟨p,pd⟩ := b.non
  obtain ⟨m,hm,pm⟩ := mem_biUnion.mp (cols pd)
  have l : (m ∩ ((R \ S).erase v).biUnion id).card ≤ ((R \ S).erase v).card := by
    apply seats (h.cov.2.1 _ (mem_sdiff.mp hm).1)
      (fun _ e => h.lines _ (mem_sdiff.mp (mem_of_mem_erase e)).1)
      (fun e => (mem_sdiff.mp hm).2 (mem_sdiff.mp (mem_of_mem_erase e)).1) inter_subset_left
    exact fun _ e => mem_biUnion.mp (mem_inter.mp e).2
  have cols' : D ⊆ ((S \ R).erase m).biUnion id := by
    apply b.peel (fun _ e => h.cov.2.1 _ (mem_sdiff.mp (mem_of_mem_erase e)).1)
    have sub : D \ ((S \ R).erase m).biUnion id ⊆ m ∩ ((R \ S).erase v).biUnion id := by
      intro q hq
      obtain ⟨qd,qn⟩ := mem_sdiff.mp hq
      obtain ⟨t,ht,qt⟩ := mem_biUnion.mp (cols qd)
      have eq : t = m := by
        by_contra ne
        exact qn (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,qt⟩)
      exact mem_inter.mpr ⟨eq ▸ qt,rows' qd⟩
    have e := (card_le_card sub).trans l
    rw [card_erase_of_mem vr,h.v3] at e
    rw [card_erase_of_mem hm,h.u5]
    omega
  obtain ⟨n,hn,pn⟩ := mem_biUnion.mp (cols' pd)
  obtain ⟨r,hr,pr⟩ := mem_biUnion.mp (rows pd)
  have eq := h.unique hr hm pr pm hr (mem_of_mem_erase hn) pr pn
  exact (mem_erase.mp hn).1 (Prod.mk.inj eq).2

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical

variable {X Y D : Carrier} {x y p z : Point} {r s u v w : Carrier}
  {K L S R Q P T H : Family}

theorem Sheet.avoid (h : Sheet X x S R) (gc : IsGC 7 X) (comp : IsGC 2 (X \ R.biUnion id))
    (vr : v ∈ R \ S) (us : u ∈ S \ R) (yv : y ∈ v) (yu : y ∈ u)
    (cy : At X y T) : Disjoint T (S ∩ R) := by
  obtain ⟨D,b⟩ := h.hard_exists gc
  have yd := h.hard b comp vr us yv yu
  have miss (k) (hk : k ∈ S ∩ R) : y ∉ k :=
    fun e => (mem_sdiff.mp (b.inside yd)).2 (mem_biUnion.mpr ⟨k,hk,e⟩)
  apply disjoint_left.mpr
  intro m mt mk
  have all : S ∩ R ⊆ T := by
    intro n nk
    by_cases eq : n = m
    · exact eq.symm ▸ mt
    exact (cy.force_or_mem ⟨h.paired.1.lines _ nk,h.paired.2 _ nk⟩ mt
      (h.paired.1.sep _ nk _ mk eq)).resolve_right (miss _ nk)
  obtain ⟨n,hn,yn⟩ := mem_biUnion.mp (b.cover cy all h.two yd)
  exact cy.avoid (mem_sdiff.mp hn).1 yn

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X : Carrier} {x y p z : Point} {r s u v w : Carrier} {S R Q T : Family}

noncomputable def alone (S : Family) (r : Carrier) := r \ (S.erase r).biUnion id

theorem Sheet.private_column (h : Sheet X x S R) (us : u ∈ S \ R) :
    3 ≤ (alone S u).card ∧ ((alone S u).card ≤ 3 →
      ∀ p ∈ alone S u, ∃ v ∈ R \ S, p ∈ v) := by
  let V := (R \ S).biUnion id
  let K := (S ∩ R).biUnion id
  let Y := (R.biUnion id \ K).erase x
  have inside : K ⊆ R.biUnion id := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨m,(mem_inter.mp hm).2,pm⟩
  have big : 15 ≤ Y.card := by
    have e : (R.biUnion id \ K).card = 16 := by
      rw [card_sdiff_of_subset inside,h.thirty,show K.card = 14 from h.rigid.1]
    unfold Y
    by_cases c : x ∈ R.biUnion id \ K
    · rw [card_erase_of_mem c,e]
    · rw [erase_eq_of_notMem c,e];omega
  have rows : Y ⊆ V := by
    intro p hp
    obtain ⟨pr,pk⟩ := mem_sdiff.mp (mem_of_mem_erase hp)
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨m,mem_sdiff.mpr
      ⟨hm,fun e => pk (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨e,hm⟩,pm⟩)⟩,pm⟩
  have le (m) (hm : m ∈ (S \ R).erase u) : (m ∩ Y).card ≤ 3 := by
    obtain ⟨ms,mr⟩ := mem_sdiff.mp (mem_of_mem_erase hm)
    rw [← h.v3]
    apply seats (h.cov.2.1 _ ms) (fun _ e => h.lines _ (mem_sdiff.mp e).1)
      (fun e => mr (mem_sdiff.mp e).1) inter_subset_left
    exact fun _ e => mem_biUnion.mp (rows (mem_inter.mp e).2)
  let A := ((S \ R).erase u).biUnion (fun m => m ∩ Y)
  have sm : A.card ≤ 12 := by
    have bound := card_biUnion_le_card_mul _ _ 3 le
    rw [card_erase_of_mem us,h.u5] at bound
    exact bound
  have sub : Y \ A ⊆ alone S u := by
    intro p hp
    obtain ⟨py,pa⟩ := mem_sdiff.mp hp
    obtain ⟨ne,pd⟩ := mem_erase.mp py
    obtain ⟨pr,pk⟩ := mem_sdiff.mp pd
    have forced (m) (ms : m ∈ S) (pm : p ∈ m) : m = u := by
      by_contra mu
      have mr : m ∉ R := fun e => pk (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨ms,e⟩,pm⟩)
      exact pa (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨mu,mem_sdiff.mpr ⟨ms,mr⟩⟩,mem_inter.mpr ⟨pm,py⟩⟩)
    obtain ⟨v,vr,pv⟩ := mem_biUnion.mp pr
    obtain ⟨m,ms,pm⟩ := h.cov.locate ((h.lines _ vr).sub pv) ne
    apply mem_sdiff.mpr
    refine ⟨(forced _ ms pm) ▸ pm,fun e => ?_⟩
    obtain ⟨n,hn,pn⟩ := mem_biUnion.mp e
    exact (mem_erase.mp hn).1 (forced _ (mem_of_mem_erase hn) pn)
  have sz := card_sdiff_add_card_inter Y A
  have lt := card_le_card (show Y ∩ A ⊆ A from inter_subset_right)
  have cc := card_le_card sub
  refine ⟨by omega,fun small p hp => ?_⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [← eq] at hp
  exact mem_biUnion.mp (rows (mem_sdiff.mp hp).1)

theorem alone_off (hx : x ∈ X) (c : At X x S) (us : u ∈ S) :
    X \ (S.erase u).biUnion id = insert x (alone S u) := by
  ext p
  by_cases e : p = x
  · subst p
    have miss : x ∉ (S.erase u).biUnion id := by
      intro h
      obtain ⟨m,hm,xm⟩ := mem_biUnion.mp h
      exact c.avoid (mem_of_mem_erase hm) xm
    simp [hx,miss]
  rw [mem_insert]
  constructor
  · intro h
    obtain ⟨px,pm⟩ := mem_sdiff.mp h
    obtain ⟨m,hm,mp⟩ := c.locate px e
    have mu : m = u := by
      by_contra no
      exact pm (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨no,hm⟩,mp⟩)
    exact .inr (mem_sdiff.mpr ⟨mu ▸ mp,pm⟩)
  · intro h
    obtain ⟨pu,pm⟩ := mem_sdiff.mp (h.resolve_left e)
    exact mem_sdiff.mpr ⟨(c.2.1 _ us).sub pu,pm⟩

theorem small_avoid (h : Sheet X x S R) (gc : IsGC 7 X)
    (comp : IsGC 2 (X \ R.biUnion id)) (us : u ∈ S \ R)
    (small : (alone S u).card ≤ 3)
    (py : p ∈ X \ (S.erase u).biUnion id) (np : ¬ CanSep 1 (X \ (S.erase u).biUnion id) p)
    (cp : At X p T) : Disjoint T (S ∩ R) := by
  have ix := (mem_sdiff.mp us).1
  have ne : p ≠ x := by
    intro e
    subst p
    obtain ⟨l,_,eq⟩ := h.cov.2.1 u ix
    apply np
    refine ⟨form l,form_degree _,?_,?_⟩
    · intro hz
      apply h.cov.avoid ix
      rw [eq]
      exact mem_filter.mpr ⟨(mem_sdiff.mp py).1,(form_through ..).mp hz⟩
    · intro p hp ne
      obtain ⟨m,hm,pm⟩ := h.cov.locate (mem_sdiff.mp hp).1 ne
      have mu : m = u := by
        by_contra n
        exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨n,hm⟩,pm⟩)
      change p ∈ m at pm
      rw [mu,eq] at pm
      exact (form_through ..).mpr (mem_filter.mp pm).2
  obtain ⟨m,hm,pm⟩ := h.cov.locate (mem_sdiff.mp py).1 ne
  have mu : m = u := by
    by_contra n
    exact (mem_sdiff.mp py).2 (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨n,hm⟩,pm⟩)
  have pu : p ∈ u := mu ▸ pm
  obtain ⟨v,vr,pv⟩ := (h.private_column us).2 small _ (mem_sdiff.mpr ⟨pu,(mem_sdiff.mp py).2⟩)
  exact h.avoid gc comp vr us pv pu cp

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

noncomputable abbrev band (S R : Family) : Carrier := (S ∩ R).biUnion id
noncomputable abbrev corners (S R Q : Family) := band S R ∩ band S Q
noncomputable abbrev rest (S R Q : Family) := S \ (R ∪ Q)

structure Twin (X : Carrier) (x : Point) (S R Q : Family) : Prop where
  gc : IsGC 7 X
  target : x ∈ X
  left : Sheet X x S R
  right : Sheet X x S Q
  cr : IsGC 2 (X \ R.biUnion id)
  cq : IsGC 2 (X \ Q.biUnion id)
  dist : Disjoint R Q
  hit : ∀ r ∈ S ∩ R, (r ∩ Q.biUnion id).card = 5

variable {X : Carrier} {x y p z : Point} {r s u v w : Carrier} {S R Q T : Family}

theorem rest_mem : u ∈ rest S R Q ↔ u ∈ S \ R ∧ u ∈ S \ Q := by
  simp [rest]
  tauto

theorem cutUnion (A : Carrier) (S : Family) : S.biUnion id ∩ A = S.biUnion (fun l => l ∩ A) := by
  ext p
  simp
  aesop

theorem Twin.rest_size (h : Twin X x S R Q) : (rest S R Q).card = 3 := by
  have d : Disjoint (S ∩ R) (S ∩ Q) := disjoint_left.mpr
    fun _ a b => disjoint_left.mp h.dist (mem_inter.mp a).2 (mem_inter.mp b).2
  have e := card_sdiff_add_card_inter S (R ∪ Q)
  rw [inter_union_distrib_left,card_union_of_disjoint d,h.left.two,h.right.two,h.left.cov.1] at e
  unfold rest
  omega

theorem Twin.cross (h : Twin X x S R Q) (rr : r ∈ S ∩ R) (sq : s ∈ Q) :
    ∃ p ∈ r, p ∈ s := by
  by_contra no
  have lr := h.left.cov.2.1 _ (mem_inter.mp rr).1
  have nr : r ∉ Q := disjoint_left.mp h.dist (mem_inter.mp rr).2
  have small : (r ∩ Q.biUnion id).card ≤ (Q.erase s).card := by
    apply seats lr (fun m hm => h.right.lines _ (mem_of_mem_erase hm))
      (fun e => nr (mem_of_mem_erase e)) inter_subset_left
    intro p hp
    obtain ⟨pr,pq⟩ := mem_inter.mp hp
    obtain ⟨m,mq,pm⟩ := mem_biUnion.mp pq
    exact ⟨m,mem_erase.mpr ⟨fun e => no ⟨p,pr,e ▸ pm⟩,mq⟩,pm⟩
  rw [h.hit r rr,card_erase_of_mem sq,h.right.five] at small
  omega

theorem Twin.two (h : Twin X x S R Q) (rr : r ∈ S ∩ R) : (r ∩ band S Q).card = 2 := by
  rw [inter_comm,cutUnion]
  have sep : (↑(S ∩ Q) : Set Carrier).PairwiseDisjoint (fun m => m ∩ r) := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun _ i j => disjoint_left.mp
      (h.right.paired.1.sep a ha b hb ne) (mem_inter.mp i).1 (mem_inter.mp j).1
  rw [card_biUnion sep]
  have one (m) (hm : m ∈ S ∩ Q) : (m ∩ r).card = 1 := by
    obtain ⟨p,pr,pm⟩ := h.cross rr (mem_inter.mp hm).2
    exact le_antisymm ((h.right.paired.1.lines m hm).overlap (h.left.paired.1.lines r rr)
      (fun e => disjoint_left.mp h.dist (mem_inter.mp rr).2 (e ▸ (mem_inter.mp hm).2)))
      (card_pos.mpr ⟨p,mem_inter.mpr ⟨pm,pr⟩⟩)
  rw [sum_congr rfl one]
  simp [h.right.two]

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X : Carrier} {x y p z : Point} {r s u v w : Carrier} {S R Q T : Family}

theorem Sheet.full_band (h : Sheet X x S R) (vs : v ∈ S \ R)
    {D : Carrier} (inc : D ⊆ band S R) (two : (v ∩ D).card = 2) :
    v ∩ D = v ∩ band S R := by
  apply eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) inc)
  rw [two,← h.two]
  apply seats (h.cov.2.1 _ (mem_sdiff.mp vs).1) h.paired.1.lines
    (fun e => (mem_sdiff.mp vs).2 (mem_inter.mp e).2) inter_subset_left
  exact fun _ e => mem_biUnion.mp (mem_inter.mp e).2

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {A : Carrier} {p q a b c d : Point} {r s : Carrier}

theorem line_eq_of_two (hr : IsLine A r) (hs : IsLine A s) (n : p ≠ q)
    (pr : p ∈ r) (ps : p ∈ s) (qr : q ∈ r) (qs : q ∈ s) : r = s := by
  by_contra ne
  exact n (card_le_one.mp (hr.overlap hs ne) p (mem_inter.mpr ⟨pr,ps⟩)
    q (mem_inter.mpr ⟨qr,qs⟩))

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical

variable {X Y D : Carrier} {x y p z : Point} {r s u v w : Carrier}
  {K L S R Q P T H : Family}

private theorem tangentAt (gc : IsGC 7 X) (px : p ∈ X) (rk : r ∈ K)
    (sv : SevenTrace X r) (zr : z ∈ r) (pr : p ∉ r)
    (E : Fin 7 → Equation) (properE : ∀ i, proper (E i))
    (coverE : ∀ q ∈ X, (∃ i, through (E i) q) ↔ q ≠ p)
    (avoid : ∀ T, At X p T → Disjoint T K) :
    ∃ (u : Equation) (A : Curve), proper u ∧ through u z ∧ lineSet X u ∉ K ∧
      lineSet X u ∈ univ.image (fun i => lineSet X (E i)) ∧
      valAt z A ≠ 0 ∧ Separates 7 X p (form u * A) := by
  obtain ⟨⟨k,g,rfl⟩,seven⟩ := sv
  let M := E
  have good := properE
  have cov := coverE
  have cut := avoid _ (cover_as_sets gc px good cov)
  have om (i) : lineSet X (M i) ∉ K :=
    disjoint_left.mp cut (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have nom (j) : lineSet X (M j) ≠ lineSet X k := fun e => om j (e.symm ▸ rk)
  have hp : ¬ through k p := fun e => pr (mem_filter.mpr ⟨px,e⟩)
  obtain ⟨i,hi,hu⟩ := (simple_hits g seven hp good cov nom).2 z zr
  let A := ∏ j ∈ univ.erase i, form (M j)
  refine ⟨M i,A,good i,hi,om i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_,?_⟩
  · unfold A
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj e
    exact (mem_erase.mp hj).1 (hu j ((form_through ..).mp e))
  · unfold A
    rw [mul_prod_erase _ (fun j => form (M j)) (mem_univ i)]
    exact sep_of_cover px M cov

theorem echoAt (gc : IsGC 7 X) (size : H.card = 6) (lines : ∀ m ∈ H, IsLine X m)
    (Yeq : Y = X \ H.biUnion id) (four : Y.card = 4)
    (rk : r ∈ K) (sv : SevenTrace X r) (rh : r ∈ H) (sh : s ∈ H)
    (ne : s ≠ r) (zr : z ∈ r) (zs : z ∈ s)
    (hp : p ∈ Y) (np : ¬ CanSep 1 Y p)
    (E : Fin 7 → Equation) (properE : ∀ i, proper (E i))
    (coverE : ∀ q ∈ X, (∃ i, through (E i) q) ↔ q ≠ p)
    (avoid : ∀ p ∈ Y, ¬ CanSep 1 Y p → ∀ T, At X p T → Disjoint T K) :
    ∃ m ∈ H \ K, z ∈ m ∧ m ∈ univ.image (fun i => lineSet X (E i)) := by
  choose! l good eq using lines
  let F := ∏ m ∈ H, form (l m)
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr (fun m hm => form_ne_zero (good m hm))
  have df : F.totalDegree + 1 ≤ 7 := by
    have deg : F.totalDegree ≤ H.card := by
      apply (totalDegree_finsetProd H (fun m => form (l m))).trans
      simpa using (sum_le_sum (s := H) (fun m _ => form_degree (l m)))
    omega
  have hy (y : Point) : y ∈ Y ↔ y ∈ X ∧ valAt y F ≠ 0 := by
    rw [Yeq,mem_sdiff]
    refine and_congr_right (fun yx => ?_)
    unfold F
    rw [map_prod,prod_ne_zero_iff]
    constructor
    · intro h m hm e
      exact h (mem_biUnion.mpr ⟨m,hm,(eq m hm).symm ▸
        (mem_filter.mpr ⟨yx,(form_through ..).mp e⟩ : y ∈ lineSet X (l m))⟩)
    · intro h e
      obtain ⟨m,hm,ym⟩ := mem_biUnion.mp e
      change y ∈ m at ym
      rw [eq m hm] at ym
      exact h m hm ((form_through ..).mpr (mem_filter.mp ym).2)
  have hc : Y.card = (1+2)*(1+1)/2 + 1 := four
  have non (p) (py : p ∈ Y) : p ∉ r :=
    fun e => (mem_sdiff.mp (Yeq ▸ py : p ∈ X \ H.biUnion id)).2 (mem_biUnion.mpr ⟨r,rh,e⟩)
  obtain ⟨u,A,g,hz,miss,um,nz,sep⟩ := tangentAt gc ((hy p).mp hp).1 rk sv zr (non p hp) E properE coverE (avoid p hp np)
  have u0 := (form_through _ _).mpr hz
  have z0 := (form_through _ _).mpr (mem_filter.mp
    (show z ∈ lineSet X (l r) from (eq r rh) ▸ zr)).2
  have z1 := (form_through _ _).mpr (mem_filter.mp
    (show z ∈ lineSet X (l s) from (eq s sh) ▸ zs)).2
  have fz : valAt z F = 0 := by
    unfold F
    rw [map_prod]
    exact prod_eq_zero rh z0
  have jf : jet u z F = 0 := by
    unfold F
    rw [← mul_prod_erase H (fun m => form (l m)) rh,jet_mul,z0,zero_mul,add_zero,map_prod]
    have e : valAt z (form (l s)) = 0 := z1
    rw [prod_eq_zero (mem_erase.mpr ⟨ne,sh⟩) e,mul_zero]
  have ju : jet u z (form u * A) = 0 := by
    rw [jet_mul,jet_form,u0]
    ring
  have nup : valAt p (form u) ≠ 0 := by
    have hn := sep.2.1
    rw [map_mul] at hn
    exact left_ne_zero_of_mul hn
  have du : (form u).totalDegree = 1 := by
    have d := form_degree u
    by_contra nod
    have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply nup
    rw [e] at u0 ⊢
    simpa only [valAt,aeval_C] using u0
  have dv : form u ∣ F := by
    apply common_linear_factor gc nf df hy hc du
    intro q hq nq
    by_cases e : p = q
    · subst q; exact ⟨_,sep,dvd_mul_right ..⟩
    obtain ⟨W,gW,cW⟩ := gc.2 q ((hy q).mp hq).1
    obtain ⟨v,B,_,vz,_,_,ns,sq⟩ := tangentAt gc ((hy q).mp hq).1 rk sv zr (non _ hq) W gW cW (avoid q hq nq)
    have jv := nonuser_jet gc nf df hy hc hp hq e np nq sep sq fz jf ju
    rw [jet_mul,jet_form,(form_through _ _).mpr vz,zero_mul,add_zero] at jv
    have d := line_dvd_form g hz vz ((mul_eq_zero.mp jv).resolve_right ns)
    exact ⟨_,sq,dvd_mul_of_dvd_left d _⟩
  let f := H.equivFin.symm
  let M : Fin H.card → Equation := fun i => l (f i)
  have prod : (∏ i, form (M i)) = F := by
    unfold F
    rw [← prod_coe_sort H (fun m => form (l m))]
    exact Fintype.prod_equiv f (fun i => form (M i)) (fun i : ↥H => form (l i)) (fun _ => rfl)
  have pp : ∀ i, ¬ through (M i) p := by
    intro i h
    have npf := (hy p).mp hp
    apply npf.2
    rw [← prod,map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through ..).mpr h)
  have zu : z ∈ lineSet X u := mem_filter.mpr ⟨sv.1.sub zr,hz⟩
  obtain ⟨i,e⟩ := trace_factor (X := X) ⟨z,zu⟩ (mt (form_through ..).mpr nup) pp
    (show form u ∣ ∏ i, form (M i) by rw [prod];exact dv)
  have el : (f i).val = lineSet X u := (eq _ (f i).property).trans e
  exact ⟨lineSet X u,mem_sdiff.mpr ⟨el ▸ (f i).property,miss⟩,zu,um⟩

theorem Twin.repeat_at (h : Twin X x S R Q)
    (us : u ∈ rest S R Q) (small : (alone S u).card = 3)
    (hp : p ∈ X \ (S.erase u).biUnion id) (np : ¬ CanSep 1 (X \ (S.erase u).biUnion id) p)
    (E : Fin 7 → Equation) (properE : ∀ i, proper (E i))
    (coverE : ∀ q ∈ X, (∃ i, through (E i) q) ↔ q ≠ p)
    (zc : z ∈ corners S R Q) :
    ∃ m ∈ (rest S R Q).erase u, z ∈ m ∧ m ∈ univ.image (fun i => lineSet X (E i)) := by
  obtain ⟨zr,zq⟩ := mem_inter.mp zc
  obtain ⟨r,rr,pr⟩ := mem_biUnion.mp zr
  obtain ⟨s,sq,ps⟩ := mem_biUnion.mp zq
  obtain ⟨nr,nq⟩ := rest_mem.mp us
  obtain ⟨su,ur⟩ := mem_sdiff.mp nr
  have cap : (S.erase u).card = 6 := by rw [card_erase_of_mem su,h.left.cov.1]
  have four : (X \ (S.erase u).biUnion id).card = 4 := by
    have no : x ∉ alone S u := fun e => h.left.cov.avoid su (mem_sdiff.mp e).1
    rw [alone_off h.target h.left.cov su,card_insert_of_notMem no,small]
  have rs : r ∈ S.erase u := mem_erase.mpr ⟨fun e => ur (e ▸ (mem_inter.mp rr).2),(mem_inter.mp rr).1⟩
  have ss : s ∈ S.erase u := mem_erase.mpr ⟨fun e => (mem_sdiff.mp nq).2
    (e ▸ (mem_inter.mp sq).2),(mem_inter.mp sq).1⟩
  have ne : s ≠ r := fun e => disjoint_left.mp h.dist (mem_inter.mp rr).2 (e ▸ (mem_inter.mp sq).2)
  have sv : SevenTrace X r := ⟨h.left.paired.1.lines _ rr,h.left.paired.2 _ rr⟩
  have avoid (p) (hp : p ∈ X \ (S.erase u).biUnion id)
      (np : ¬ CanSep 1 (X \ (S.erase u).biUnion id) p) (T) (ct : At X p T) :
      Disjoint T ((S ∩ R) ∪ (S ∩ Q)) := disjoint_union_right.mpr
        ⟨small_avoid h.left h.gc h.cr nr small.le hp np ct,
         small_avoid h.right h.gc h.cq nq small.le hp np ct⟩
  obtain ⟨m,hm,zm⟩ := echoAt h.gc cap (fun _ e => h.left.cov.2.1 _ (mem_of_mem_erase e))
    rfl four (mem_union_left _ rr) sv rs ss ne pr ps hp np E properE coverE avoid
  obtain ⟨me,nm⟩ := mem_sdiff.mp hm
  obtain ⟨mu,ms⟩ := mem_erase.mp me
  have out : m ∉ R ∪ Q := by
    intro e
    rcases mem_union.mp e with e|e
    · exact nm (mem_union_left _ (mem_inter.mpr ⟨ms,e⟩))
    · exact nm (mem_union_right _ (mem_inter.mpr ⟨ms,e⟩))
  exact ⟨m,mem_erase.mpr ⟨mu,mem_sdiff.mpr ⟨ms,out⟩⟩,zm⟩

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical

variable {X Y D : Carrier} {x y p z : Point} {r s u v w : Carrier}
  {K L S R Q P T H : Family}

theorem nodal (four : Y.card = 4)
    (hx : x ∈ Y) (sx : CanSep 1 Y x) (hp : p ∈ Y) (ne : p ≠ x) :
    ¬ CanSep 1 Y p := by
  intro sp
  let D := Y.filter fun y => ¬ CanSep 1 Y y
  have sub : D ⊆ (Y.erase x).erase p := by
    intro y hy
    obtain ⟨yy,ns⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun e => ns (e ▸ sp),mem_erase.mpr ⟨fun e => ns (e ▸ sx),yy⟩⟩
  have cap := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hp⟩),card_erase_of_mem hx,four] at cap
  obtain ⟨a,ha,na⟩ := exists_nonuser (Y := Y) (d := 1) (by omega)
  obtain ⟨b,hb,ba,nb,_⟩ := second_nonuser ha na (G := 1) (by simp)
    (by rw [map_one]; exact one_ne_zero)
  obtain ⟨Z,dz,z,nz⟩ := line_separates_two ba
  obtain ⟨c,hc,ca,nc,cn⟩ := second_nonuser ha na dz nz
  have cb : c ≠ b := fun e => cn (e ▸ z)
  have inc : ({c,b,a} : Carrier) ⊆ D := by
    simp [insert_subset_iff,D,ha,hb,hc,na,nb,nc]
  have low := card_le_card inc
  simp [ca,cb,ba] at low
  omega

theorem uncov (hx : x ∈ X) (c : At X x S) (us : u ∈ S)
    (small : (alone S u).card = 3) (hp : p ∈ alone S u) :
    p ∈ X \ (S.erase u).biUnion id ∧ ¬ CanSep 1 (X \ (S.erase u).biUnion id) p := by
  have no : x ∉ u := c.avoid us
  have ne : p ≠ x := fun e => no (e ▸ (mem_sdiff.mp hp).1)
  rw [alone_off hx c us]
  have px : p ∈ insert x (alone S u) := mem_insert.mpr (.inr hp)
  refine ⟨px,nodal ?_ (mem_insert_self ..) ?_ px ne⟩
  · rw [card_insert_of_notMem (show x ∉ alone S u from fun e => no (mem_sdiff.mp e).1),small]
  obtain ⟨k,_,eq⟩ := c.2.1 _ us
  refine ⟨form k,form_degree _,?_,?_⟩
  · intro e
    apply no
    rw [eq]
    exact mem_filter.mpr ⟨hx,(form_through ..).mp e⟩
  intro y hy ny
  have yu := (mem_sdiff.mp ((mem_insert.mp hy).resolve_left ny)).1
  rw [eq] at yu
  exact (form_through ..).mpr (mem_filter.mp yu).2

theorem Twin.select (h : Twin X x S R Q) (us : u ∈ rest S R Q)
    (small : (alone S u).card = 3) (eq : (rest S R Q).erase u = {v,w})
    (d : Disjoint v w) (hit : (v ∩ corners S R Q).card = 2)
    (hp : p ∈ alone S u)
    (E : Fin 7 → Equation) (g : ∀ i, proper (E i))
    (cov : ∀ q ∈ X, (∃ i, through (E i) q) ↔ q ≠ p) :
    v ∈ univ.image (fun i => lineSet X (E i)) := by
  obtain ⟨py,np⟩ := uncov h.target h.left.cov (mem_sdiff.mp us).1 small hp
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (v ∩ corners S R Q).card by omega)
  obtain ⟨zv,zc⟩ := mem_inter.mp hz
  obtain ⟨m,hm,zm,em⟩ := h.repeat_at us small py np E g cov zc
  simp only [eq,mem_insert,mem_singleton] at hm
  have mv := hm.resolve_right (fun e => disjoint_left.mp d zv (e ▸ zm))
  exact mv ▸ em

theorem Twin.select_both (h : Twin X x S R Q) (us : u ∈ rest S R Q)
    (small : (alone S u).card = 3) (eq : (rest S R Q).erase u = {v,w})
    (d : Disjoint v w) (hv : (v ∩ corners S R Q).card = 2)
    (hw : (w ∩ corners S R Q).card = 2) (hp : p ∈ alone S u) :
    ∃ T, At X p T ∧ Disjoint T ((S ∩ R) ∪ (S ∩ Q)) ∧ v ∈ T ∧ w ∈ T := by
  obtain ⟨py,np⟩ := uncov h.target h.left.cov (mem_sdiff.mp us).1 small hp
  have px := (mem_sdiff.mp py).1
  obtain ⟨E,g,cov⟩ := h.gc.2 p px
  have atp : At X p (univ.image fun i => lineSet X (E i)) := cover_as_sets h.gc px g cov
  have eq' : (rest S R Q).erase u = {w,v} := by rw [eq]; ext; simp; tauto
  exact ⟨_,atp,disjoint_union_right.mpr ⟨
    small_avoid h.left h.gc h.cr (rest_mem.mp us).1 small.le py np atp,
    small_avoid h.right h.gc h.cq (rest_mem.mp us).2 small.le py np atp⟩,
    h.select us small eq d hv hp E g cov,h.select us small eq' d.symm hw hp E g cov⟩

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X Y D : Carrier} {x y p q z : Point} {r s u v w m : Carrier}
  {K L S R Q P T H U : Family}

theorem join_nodes (hx : x ∈ X) (hz : z ∈ X) (ne : z ≠ x) :
    ∃ l, IsLine X l ∧ x ∈ l ∧ z ∈ l := by
  let k : Equation := (x.2-z.2,z.1-x.1,x.1*z.2-z.1*x.2)
  have g : proper k := by
    by_contra no
    simp only [proper,k,not_or,not_not,sub_eq_zero] at no
    exact ne (Prod.ext no.2 no.1.symm)
  exact ⟨_,⟨k,g,rfl⟩,mem_filter.mpr ⟨hx,by unfold through;dsimp [k];ring⟩,
    mem_filter.mpr ⟨hz,by unfold through;dsimp [k];ring⟩⟩

theorem At.factor (c : At X p T) (px : p ∈ X) {k : Equation} (mt : lineSet X k ∈ T) :
    ∃ F, Separates 7 X p F ∧ form k ∣ F := by
  obtain ⟨F,_,df,hf⟩ := rect_product (A := X) (F := T.erase (lineSet X k))
    (fun _ h => c.2.1 _ (mem_of_mem_erase h))
  refine ⟨form k * F,⟨?_,?_,?_⟩,dvd_mul_right ..⟩
  · rw [card_erase_of_mem mt,c.1] at df
    exact (totalDegree_mul ..).trans ((Nat.add_le_add (form_degree k) df).trans (by decide))
  · rw [map_mul]
    refine mul_ne_zero (fun e => c.avoid mt (mem_filter.mpr ⟨px,(form_through ..).mp e⟩)) ?_
    intro e
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp ((hf p px).mp e)
    exact c.avoid (mem_of_mem_erase hl) pl
  · intro y hy ne
    obtain ⟨l,hl,yl⟩ := c.locate hy ne
    rw [map_mul]
    by_cases eq : l = lineSet X k
    · rw [eq] at yl
      exact mul_eq_zero_of_left ((form_through ..).mpr (mem_filter.mp yl).2) _
    exact mul_eq_zero_of_right _ ((hf _ hy).mpr (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨eq,hl⟩,yl⟩))

theorem common_in (gc : IsGC 7 X) (px : p ∈ X) (qx : q ∈ X)
    (cp : At X p T) (cq : At X q U)
    (mt : m ∈ T) (mu : m ∈ U) (nn : m.Nonempty)
    (lines : ∀ l ∈ H, IsLine X l) (small : H.card ≤ 7)
    (miss : p ∉ H.biUnion id) (cov : ∀ y ∈ X, y ≠ p → y ≠ q → y ∈ H.biUnion id) :
    m ∈ H := by
  obtain ⟨k,g,rfl⟩ := cp.2.1 _ mt
  choose! l good eq using lines
  let f := H.equivFin.symm
  let M : Fin H.card → Equation := fun i => l (f i)
  have im (i) : lineSet X (M i) ∈ H := (eq _ (f i).property) ▸ (f i).property
  have pm (i) : ¬ through (M i) p := fun e =>
    miss (mem_biUnion.mpr ⟨_,im i,mem_filter.mpr ⟨px,e⟩⟩)
  let F := ∏ i, form (M i)
  have df : F.totalDegree ≤ 7 := by
    apply (totalDegree_finsetProd univ (fun i => form (M i))).trans
    apply le_trans _ small
    simpa using (sum_le_sum (s := (univ : Finset (Fin H.card))) (fun i _ => form_degree (M i)))
  have zz (y) (hy : y ∈ X) (np : y ≠ p) (nq : y ≠ q) : valAt y F = 0 := by
    obtain ⟨v,vh,yv⟩ := mem_biUnion.mp (cov y hy np nq)
    obtain ⟨i,ei⟩ := f.surjective ⟨v,vh⟩
    have e : v = lineSet X (M i) := by unfold M; rw [ei]; exact eq _ vh
    change y ∈ v at yv
    rw [e] at yv
    unfold F
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through ..).mpr (mem_filter.mp yv).2)
  obtain ⟨A,ha,da⟩ := cp.factor px mt
  obtain ⟨B,hb,db⟩ := cq.factor qx mu
  have dv := divisor_of_pair gc ha hb da db df zz
  obtain ⟨i,ei⟩ := trace_factor nn (fun e => cp.avoid mt (mem_filter.mpr ⟨px,e⟩)) pm dv
  exact ei ▸ im i

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X Y D : Carrier} {x y p q z : Point} {r s u v w m : Carrier}
  {K L S R Q P T H U : Family}

theorem shared_pair (gc : IsGC 7 X) (hx : x ∈ X) (c : At X x S) (us : u ∈ S)
    (small : (alone S u).card = 3)
    (hp : p ∈ alone S u) (hq : q ∈ alone S u) (hz : z ∈ alone S u)
    (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z)
    (cp : At X p T) (cq : At X q U)
    (mt : m ∈ T) (mu : m ∈ U) (nn : m.Nonempty) (ms : m ∉ S.erase u) :
    x ∈ m ∧ z ∈ m := by
  have hu := c.2.1 _ us
  have px := hu.sub (mem_sdiff.mp hp).1
  have qx := hu.sub (mem_sdiff.mp hq).1
  have zx := hu.sub (mem_sdiff.mp hz).1
  have ne : z ≠ x := fun e => c.avoid us (e ▸ (mem_sdiff.mp hz).1)
  obtain ⟨l,hl,xl,zl⟩ := join_nodes hx zx ne
  have pl : p ∉ l := by
    intro e
    have eq := line_eq_of_two hl hu pz e (mem_sdiff.mp hp).1 zl (mem_sdiff.mp hz).1
    exact c.avoid us (eq ▸ xl)
  let H := insert l (S.erase u)
  have lines (v) (hv : v ∈ H) : IsLine X v := by
    rcases mem_insert.mp hv with eq|e
    · exact eq ▸ hl
    exact c.2.1 _ (mem_of_mem_erase e)
  have sz : H.card ≤ 7 := by
    apply (card_insert_le ..).trans
    rw [card_erase_of_mem us,c.1]
  have miss : p ∉ H.biUnion id := by
    intro e
    obtain ⟨v,hv,pv⟩ := mem_biUnion.mp e
    rcases mem_insert.mp hv with eq|e
    · exact pl (eq ▸ pv)
    exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨_,e,pv⟩)
  have all : alone S u = {p,q,z} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,hq,hz])
    simp [small,pq,pz,qz]
  have cov (y) (hy : y ∈ X) (np : y ≠ p) (nq : y ≠ q) : y ∈ H.biUnion id := by
    by_cases mem : y ∈ (S.erase u).biUnion id
    · obtain ⟨v,hv,yv⟩ := mem_biUnion.mp mem
      exact mem_biUnion.mpr ⟨v,mem_insert.mpr (.inr hv),yv⟩
    have e := mem_sdiff.mpr ⟨hy,mem⟩
    rw [alone_off hx c us,all] at e
    simp [np,nq] at e
    exact mem_biUnion.mpr ⟨l,mem_insert_self ..,e.elim (fun a => a ▸ xl) (fun a => a ▸ zl)⟩
  have eq := (mem_insert.mp (common_in gc px qx cp cq mt mu nn lines sz miss cov)).resolve_right ms
  exact ⟨eq ▸ xl,eq ▸ zl⟩

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X : Carrier} {x p q z : Point} {r s u v w m : Carrier}
  {K S R Q T U J L : Family}

noncomputable abbrev sides (S R Q : Family) := (S ∩ R) ∪ (S ∩ Q)
def Rays (X : Carrier) (K J : Family) : Prop :=
  J.card = 5 ∧ (∀ m ∈ J, IsLine X m ∧ m ∉ K) ∧ (∀ k ∈ K, alone K k ⊆ J.biUnion id)

theorem Rays.inhabited (h : Rays X K J) (four : K.card = 4)
    (lines : ∀ k ∈ K, IsLine X k) (five : ∀ k ∈ K, (alone K k).card = 5) (mj : m ∈ J) : m.Nonempty := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < K.card by omega)
  have lk : IsLine X k → m.Nonempty := by
    intro lk
    by_contra empty
    have le : (alone K k).card ≤ (J.erase m).card := by
      apply seats lk (fun _ j => (h.2.1 _ (mem_of_mem_erase j)).1)
        (fun e => (h.2.1 k (mem_of_mem_erase e)).2 hk) sdiff_subset
      intro p hp
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (h.2.2 _ hk hp)
      exact ⟨_,mem_erase.mpr ⟨fun eq => empty ⟨p,eq ▸ pa⟩,ha⟩,pa⟩
    rw [five k hk,card_erase_of_mem mj,h.1] at le
    omega
  exact lk (lines _ hk)

theorem Twin.card_sides (h : Twin X x S R Q) : (sides S R Q).card = 4 := by
  have d : Disjoint (S ∩ R) (S ∩ Q) := disjoint_left.mpr fun _ a b =>
    disjoint_left.mp h.dist (mem_inter.mp a).2 (mem_inter.mp b).2
  unfold sides
  rw [card_union_of_disjoint d,h.left.two,h.right.two]

theorem Twin.side_nodes (h : Twin X x S R Q) (rk : r ∈ S ∩ R) :
    alone (sides S R Q) r = r \ band S Q := by
  ext p
  simp only [alone,mem_sdiff]
  refine and_congr_right fun pr => not_congr ?_
  constructor
  · intro e
    obtain ⟨k,hk,pk⟩ := mem_biUnion.mp e
    obtain ⟨ne,ks⟩ := mem_erase.mp hk
    rcases mem_union.mp ks with kr|kq
    · exact (disjoint_left.mp (h.left.paired.1.sep _ kr _ rk ne) pk pr).elim
    exact mem_biUnion.mpr ⟨k,kq,pk⟩
  · intro e
    obtain ⟨k,kq,pk⟩ := mem_biUnion.mp e
    have ne : k ≠ r := fun eq =>
      disjoint_left.mp h.dist (mem_inter.mp rk).2 (eq ▸ (mem_inter.mp kq).2)
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨ne,mem_union_right _ kq⟩,pk⟩

theorem Twin.five_side (h : Twin X x S R Q) (f : Twin X x S Q R)
    (rk : r ∈ sides S R Q) :
    IsLine X r ∧ r.card = 7 ∧ (alone (sides S R Q) r).card = 5 := by
  rcases mem_union.mp rk with rr|rq
  · refine ⟨h.left.paired.1.lines _ rr,h.left.paired.2 _ rr,?_⟩
    rw [h.side_nodes rr]
    have e := card_sdiff_add_card_inter r (band S Q)
    rw [h.two rr,h.left.paired.2 _ rr] at e
    omega
  · refine ⟨f.left.paired.1.lines _ rq,f.left.paired.2 _ rq,?_⟩
    rw [show sides S R Q = sides S Q R from union_comm ..,f.side_nodes rq]
    have e := card_sdiff_add_card_inter r (band S R)
    rw [f.two rq,f.left.paired.2 _ rq] at e
    omega

theorem Twin.outside (h : Twin X x S R Q) (f : Twin X x S Q R)
    (rk : r ∈ sides S R Q) (hp : p ∈ alone (sides S R Q) r)
    (vs : v ∈ rest S R Q) (two : (v ∩ corners S R Q).card = 2) : p ∉ v := by
  intro pv
  rcases mem_union.mp rk with rr|rq
  · rw [h.side_nodes rr] at hp
    have e : p ∈ v ∩ band S R :=
      mem_inter.mpr ⟨pv,mem_biUnion.mpr ⟨r,rr,(mem_sdiff.mp hp).1⟩⟩
    rw [← h.left.full_band (rest_mem.mp vs).1 inter_subset_left two] at e
    exact (mem_sdiff.mp hp).2 (mem_inter.mp (mem_inter.mp e).2).2
  rw [show sides S R Q = sides S Q R from union_comm ..,f.side_nodes rq] at hp
  have e : p ∈ v ∩ band S Q :=
    mem_inter.mpr ⟨pv,mem_biUnion.mpr ⟨r,rq,(mem_sdiff.mp hp).1⟩⟩
  rw [← h.right.full_band (rest_mem.mp vs).2 inter_subset_right two] at e
  exact (mem_sdiff.mp hp).2 (mem_inter.mp (mem_inter.mp e).2).1

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X : Carrier} {x p q z : Point} {r s u v w m : Carrier}
  {K S R Q T U J L : Family}

theorem Twin.pencils (h : Twin X x S R Q) (f : Twin X x S Q R)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (eq : rest S R Q = {u,v,w})
    (small : (alone S u).card = 3) (d : Disjoint v w)
    (hv : (v ∩ corners S R Q).card = 2) (hw : (w ∩ corners S R Q).card = 2)
    (hp : p ∈ alone S u) : ∃ T, At X p T ∧ Rays X (sides S R Q) (T \ S) := by
  have us : u ∈ rest S R Q := by simp [eq]
  have vs : v ∈ rest S R Q := by simp [eq]
  have ws : w ∈ rest S R Q := by simp [eq]
  have ep : (rest S R Q).erase u = {v,w} := by rw [eq,erase_insert (by simp [uv,uw])]
  obtain ⟨T,ct,dt,vt,wt⟩ := h.select_both us small ep d hv hw hp
  have es : T ∩ S = {v,w} := by
    ext m
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨mt,ms⟩
      have j : m ∈ rest S R Q := by
        apply mem_sdiff.mpr
        refine ⟨ms,fun e => disjoint_left.mp dt mt ?_⟩
        rcases mem_union.mp e with mr|mq
        · exact mem_union_left _ (mem_inter.mpr ⟨ms,mr⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨ms,mq⟩)
      have ne : m ≠ u := fun e => ct.avoid mt (e ▸ (mem_sdiff.mp hp).1)
      rw [eq] at j
      simpa [ne] using j
    · rintro (rfl|rfl)
      · exact ⟨vt,(mem_sdiff.mp vs).1⟩
      exact ⟨wt,(mem_sdiff.mp ws).1⟩
  refine ⟨T,ct,?_,?_,?_⟩
  · have b := card_sdiff_add_card_inter T S
    rw [es,ct.1,show ({v,w} : Family).card = 2 by simp [vw]] at b
    omega
  · intro m hm
    obtain ⟨mt,_⟩ := mem_sdiff.mp hm
    exact ⟨ct.2.1 _ mt,disjoint_left.mp dt mt⟩
  intro k hk y hy
  have ky := (mem_sdiff.mp hy).1
  have yx := (h.five_side f hk).1.sub ky
  have ne : y ≠ p := by
    intro e
    have ks : k ∈ S := (mem_union.mp hk).elim (fun g => (mem_inter.mp g).1) (fun g => (mem_inter.mp g).1)
    have ku : k ≠ u := by
      intro ku
      apply (mem_sdiff.mp us).2
      rw [← ku]
      exact (mem_union.mp hk).elim (fun g => mem_union_left _ (mem_inter.mp g).2)
        (fun g => mem_union_right _ (mem_inter.mp g).2)
    exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨ku,ks⟩,e ▸ ky⟩)
  obtain ⟨m,mt,ym⟩ := ct.locate yx ne
  refine mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨mt,?_⟩,ym⟩
  intro ms
  have mi := mem_inter.mpr ⟨mt,ms⟩
  simp only [es,mem_insert,mem_singleton] at mi
  rcases mi with mv|mw
  · exact h.outside f hk hy vs hv (mv ▸ ym)
  exact h.outside f hk hy ws hw (mw ▸ ym)

end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X : Carrier} {x p q z : Point} {r s u v w m : Carrier}
  {K S R Q T U J L : Family}

def Pattern (X : Carrier) : Prop :=
   ∃ K : Family, K.card = 4 ∧
   (∀ k ∈ K, IsLine X k ∧ k.card = 7 ∧ (alone K k).card = 5) ∧
   ∃ A B C, Rays X K A ∧ Rays X K B ∧ Rays X K C ∧
      (A ∩ B).card ≤ 1 ∧ (B ∩ C).card ≤ 1 ∧ (C ∩ A).card ≤ 1 ∧
      Disjoint (A ∩ B) C

theorem Twin.pattern (h : Twin X x S R Q) (f : Twin X x S Q R)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (eq : rest S R Q = {u,v,w})
    (small : (alone S u).card = 3) (d : Disjoint v w)
    (hv : (v ∩ corners S R Q).card = 2) (hw : (w ∩ corners S R Q).card = 2) :
    Pattern X := by
  let K := sides S R Q
  have ss {r : Carrier} (hr : r ∈ K) := h.five_side f hr
  have us : u ∈ S := (mem_sdiff.mp (show u ∈ rest S R Q by simp [eq])).1
  have shared (p q z : Point) (hp : p ∈ alone S u) (hq : q ∈ alone S u)
      (hz : z ∈ alone S u) (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z)
      (T U : Family) (ct : At X p T) (cu : At X q U) (ray : Rays X K (T \ S)) :
      ((T \ S) ∩ (U \ S)).card ≤ 1 ∧ ∀ m ∈ (T \ S) ∩ (U \ S), z ∈ m := by
    have one (m) (hm : m ∈ (T \ S) ∩ (U \ S)) : x ∈ m ∧ z ∈ m := by
      obtain ⟨mt,mu⟩ := mem_inter.mp hm
      have nn := ray.inhabited h.card_sides (fun _ j => (ss j).1) (fun _ j => (ss j).2.2) mt
      exact shared_pair h.gc h.target h.left.cov us small hp hq hz pq pz qz ct cu
        (mem_sdiff.mp mt).1 (mem_sdiff.mp mu).1 nn (fun e => (mem_sdiff.mp mt).2 (mem_of_mem_erase e))
    refine ⟨card_le_one.mpr ?_,fun m hm => (one m hm).2⟩
    intro m hm l hl
    have ne : x ≠ z := fun e => h.left.cov.avoid us (e ▸ (mem_sdiff.mp hz).1)
    exact line_eq_of_two (ray.2.1 _ (mem_inter.mp hm).1).1 (ray.2.1 _ (mem_inter.mp hl).1).1
      ne (one m hm).1 (one l hl).1 (one m hm).2 (one l hl).2
  obtain ⟨p,q,z,pq,pz,qz,all⟩ := card_eq_three.mp small
  have hp : p ∈ alone S u := by simp [all]
  have hq : q ∈ alone S u := by simp [all]
  have hz : z ∈ alone S u := by simp [all]
  obtain ⟨A,ca,ra⟩ := h.pencils f uv uw vw eq small d hv hw hp
  obtain ⟨B,cb,rb⟩ := h.pencils f uv uw vw eq small d hv hw hq
  obtain ⟨C,cc,rc⟩ := h.pencils f uv uw vw eq small d hv hw hz
  obtain ⟨ab,hit⟩ := shared p q z hp hq hz pq pz qz A B ca cb ra
  have bc := (shared q z p hq hz hp qz pq.symm pz.symm B C cb cc rb).1
  have ac := (shared z p q hz hp hq pz.symm qz.symm pq C A cc ca rc).1
  exact ⟨K,h.card_sides,fun _ hk => ss hk,_,_,_,ra,rb,rc,ab,bc,ac,
    disjoint_left.mpr fun _ m c => cc.avoid (mem_sdiff.mp c).1 (hit _ m)⟩

end OMA.S_g_gasca_maeztu_7.Paired

open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical

theorem OMA.resolveSides : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro X gc line cap cover x hx S c full R Q hr hq d e k m hit inv shape
  have t : Twin X x S R Q := ⟨gc,hx,⟨cap,hr.1,hr.2.1,hr.2.2.1,c,k⟩,
    ⟨cap,hq.1,hq.2.1,hq.2.2.1,c,m⟩,hr.2.2.2,hq.2.2.2,d,hit⟩
  have f : Twin X x S Q R := ⟨gc,hx,t.right,t.left,t.cq,t.cr,d.symm,inv⟩
  obtain ⟨u,v,w,uv,uw,vw,eq,small,_,_,hv,hw,_,_,dis⟩ := shape
  exact t.pattern f uv uw vw eq small dis hv hw




/-!
# Three resolutions and finite orders

Label the five points on each side by their transversal in the first
resolution. A projective normalization gives two multiplicative
equalities on each transversal. The remaining two resolutions act by
permutations on the labels. H1 asks for this normalization. H2 converts
the equalities to order constraints on finite sets. H3 asks whether
even these finite constraints are impossible.
The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ),
  let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  (∃ K : Finset (Finset (ℝ × ℝ)), K.card = 4 ∧
  (∀ k ∈ K, line k ∧ k.card = 7 ∧ (k \ (K.erase k).biUnion id).card = 5) ∧
  let rays := fun J : Finset (Finset (ℝ × ℝ)) =>
    J.card = 5 ∧ (∀ m ∈ J, line m ∧ m ∉ K) ∧
      (∀ k ∈ K, k \ (K.erase k).biUnion id ⊆ J.biUnion id)
  ∃ A B C, rays A ∧ rays B ∧ rays C ∧ (A ∩ B).card ≤ 1 ∧
    (B ∩ C).card ≤ 1 ∧ (C ∩ A).card ≤ 1 ∧ Disjoint (A ∩ B) C) →
  ∃ T U F G : Fin 5 → ℝ,
  let ok := fun f : Fin 5 → ℝ => Function.Injective f ∧ ∀ n, f n ≠ 0 ∧ f n ≠ 1
  ok T ∧ ok U ∧ ok F ∧ ok G ∧
  (∀ n, U n = T n * F n ∧ U n - 1 = (T n - 1) * G n) ∧
  ∃ s t a b c d : Equiv.Perm (Fin 5),
  let row := fun (p q r : Equiv.Perm (Fin 5)) =>
    ∀ n, U (p n) = T n * F (q n) ∧ U (p n) - 1 = (T n - 1) * G (r n)
  row s a c ∧ row t b d ∧
  let few := fun p q : Equiv.Perm (Fin 5) => ∀ i j, p i = q i → p j = q j → i = j
  let e := Equiv.refl (Fin 5)
  few e s ∧ few s t ∧ few t e ∧ (∀ n, n = s n → n ≠ t n)

def H2 : Prop :=
  (∃ T U F G : Fin 5 → ℝ,
  let ok := fun f : Fin 5 → ℝ => Function.Injective f ∧ ∀ n, f n ≠ 0 ∧ f n ≠ 1
  ok T ∧ ok U ∧ ok F ∧ ok G ∧
  (∀ n, U n = T n * F n ∧ U n - 1 = (T n - 1) * G n) ∧
  ∃ s t a b c d : Equiv.Perm (Fin 5),
  let row := fun (p q r : Equiv.Perm (Fin 5)) =>
    ∀ n, U (p n) = T n * F (q n) ∧ U (p n) - 1 = (T n - 1) * G (r n)
  row s a c ∧ row t b d ∧
  let few := fun p q : Equiv.Perm (Fin 5) => ∀ i j, p i = q i → p j = q j → i = j
  let e := Equiv.refl (Fin 5)
  few e s ∧ few s t ∧ few t e ∧ (∀ n, n = s n → n ≠ t n)) →
  ∃ T U F G : Fin 5 → Fin 8, ∃ x y z w A B : Fin 8,
  x < y ∧ z < w ∧ Function.Injective T ∧ Function.Injective U ∧
  ∃ s t a b c d : Equiv.Perm (Fin 5),
  let few := fun p q : Equiv.Perm (Fin 5) => ∀ i j, p i = q i → p j = q j → i = j
  let e := Equiv.refl (Fin 5)
  few e s ∧ few s t ∧ few t e ∧ (∀ n, n = s n → n ≠ t n) ∧
  let hit := fun i j k l => (j = i ∧ k = i ∧ l = i) ∨
    (j = s i ∧ k = a i ∧ l = c i) ∨ (j = t i ∧ k = b i ∧ l = d i)
  let sign := fun (x z A : Fin 8) (F : Fin 5 → Fin 8) (i j k I J K : Fin 5) =>
    (U j < z ↔ ¬(T i < x ↔ F k < A)) ∧
    (k = K → i ≠ I → (U j < U J ↔ (T i < T I ↔ ¬ F k < A))) ∧
    (i = I → k ≠ K → (U j < U J ↔ (F k < F K ↔ ¬ T i < x)))
  ∀ i j k l I J K L, hit i j k l → hit I J K L →
   ((i = I ∧ (j = J ∨ k = K ∨ l = L) ∨ j = J ∧ (k = K ∨ l = L) ∨ k = K ∧ l = L) →
      i = I ∧ j = J ∧ k = K ∧ l = L) ∧
   sign x z A F i j k I J K ∧ sign y w B G i j l I J L

def H3 : Prop :=
  ¬ (∃ T U F G : Fin 5 → Fin 8, ∃ x y z w A B : Fin 8,
  x < y ∧ z < w ∧ Function.Injective T ∧ Function.Injective U ∧
  ∃ s t a b c d : Equiv.Perm (Fin 5),
  let few := fun p q : Equiv.Perm (Fin 5) => ∀ i j, p i = q i → p j = q j → i = j
  let e := Equiv.refl (Fin 5)
  few e s ∧ few s t ∧ few t e ∧ (∀ n, n = s n → n ≠ t n) ∧
  let hit := fun i j k l => (j = i ∧ k = i ∧ l = i) ∨
    (j = s i ∧ k = a i ∧ l = c i) ∨ (j = t i ∧ k = b i ∧ l = d i)
  let sign := fun (x z A : Fin 8) (F : Fin 5 → Fin 8) (i j k I J K : Fin 5) =>
    (U j < z ↔ ¬(T i < x ↔ F k < A)) ∧
    (k = K → i ≠ I → (U j < U J ↔ (T i < T I ↔ ¬ F k < A))) ∧
    (i = I → k ≠ K → (U j < U J ↔ (F k < F K ↔ ¬ T i < x)))
  ∀ i j k l I J K L, hit i j k l → hit I J K L →
   ((i = I ∧ (j = J ∨ k = K ∨ l = L) ∨ j = J ∧ (k = K ∨ l = L) ∨ k = K ∧ l = L) →
      i = I ∧ j = J ∧ k = K ∧ l = L) ∧
   sign x z A F i j k I J K ∧ sign y w B G i j l I J L)

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro geometry orders impossible X line pat
  exact impossible (orders (geometry X pat))

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1




/-!
# Normalizing the four sides

Every side has two incident points besides its five private points.
A triple concurrence would force three different incident points on
the fourth side. Hence every three side equations are independent.
Rescale them using their signed minors to obtain I + J = K + L.
Use K/J on I, K/I on J, and −J/I on the remaining two sides.
The determinant identity for three collinear points gives both
multiplicative equations, with the second using K/J − 1 and K/I − 1.
Each resolution selects the five private points on every side bijectively.

The degree-seven statement was adapted by @thatoneguy006.
The line-intersection argument adapts @drdedge's proof in
lefttosolve2/open-math-agents PR #354602 (Apache-2.0).
-/

namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7.ProjectiveSides
open Finset
open scoped Classical

abbrev Carrier := Finset Point
abbrev Family := Finset Carrier

noncomputable def alone (S : Family) (r : Carrier) := r \ (S.erase r).biUnion id
def Rays (X : Carrier) (K J : Family) : Prop :=
  J.card = 5 ∧ (∀ m ∈ J, IsLine X m ∧ m ∉ K) ∧ (∀ k ∈ K, alone K k ⊆ J.biUnion id)

variable {A : Carrier} {p q a b c d : Point} {r s : Carrier}
theorem line_eq_of_two (hr : IsLine A r) (hs : IsLine A s) (n : p ≠ q)
    (pr : p ∈ r) (ps : p ∈ s) (qr : q ∈ r) (qs : q ∈ s) : r = s := by
  by_contra ne
  exact n (card_le_one.mp (hr.overlap hs ne) p (mem_inter.mpr ⟨pr,ps⟩)
    q (mem_inter.mpr ⟨qr,qs⟩))

variable {X : Carrier} {v : Carrier} {T : Family}
theorem seats {W : Carrier} (h : IsLine X v) (hl : ∀ m ∈ T, IsLine X m)
    (nv : v ∉ T) (sub : W ⊆ v) (hit : ∀ p ∈ W, ∃ m ∈ T, p ∈ m) : W.card ≤ T.card := by
  have inc : W ⊆ T.biUnion (fun m => v ∩ m) := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := hit p hp
    exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨sub hp,pm⟩⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul T (fun m => (v ∩ m).card) 1
    (fun m hm => h.overlap (hl m hm) (fun e => nv (e.symm ▸ hm)))

end OMA.S_g_gasca_maeztu_7.ProjectiveSides
namespace OMA.S_g_gasca_maeztu_7.ProjectiveSides
open Finset
open scoped Classical
variable {X : Carrier} {x p q z : Point} {a b c d m : Carrier}
  {K S R Q T U J L : Family}

structure Quad (X : Carrier) (K : Family) : Prop where
  four : K.card = 4
  size : ∀ k ∈ K, IsLine X k ∧ k.card = 7 ∧ (alone K k).card = 5

noncomputable def joints (K : Family) (a : Carrier) := a ∩ (K.erase a).biUnion id

theorem Quad.two (h : Quad X K) (ha : a ∈ K) : (joints K a).card = 2 := by
  have e := card_sdiff_add_card_inter a ((K.erase a).biUnion id)
  obtain ⟨_,n,t⟩ := h.size _ ha
  change (alone K a).card + (joints K a).card = a.card at e
  omega

theorem Quad.joint (h : Quad X K) (ha : a ∈ K)
    (D : Family) (sm : D.card ≤ 1) (da : a ∉ D) (sub : D ⊆ K) :
    ∃ p ∈ a, p ∉ D.biUnion id ∧ ∃ r ∈ K.erase a, p ∈ r := by
  by_contra no
  have le : (joints K a).card ≤ D.card := by
    apply seats (h.size _ ha).1 (fun _ hd => (h.size _ (sub hd)).1) da inter_subset_left
    intro p hp
    obtain ⟨pa,pk⟩ := mem_inter.mp hp
    by_contra nd
    exact no ⟨p,pa,fun e => nd (mem_biUnion.mp e),mem_biUnion.mp pk⟩
  rw [h.two ha] at le
  omega

theorem Quad.touch (h : Quad X K) (ha : a ∈ K) (pa : p ∈ a) (pb : p ∈ b) (pc : p ∈ c)
    (all : K = {a,b,c,d}) : ∃ q ∈ a, q ∈ d ∧ q ≠ p := by
  have live : ∃ q ∈ joints K a, q ≠ p := by
    by_contra! n
    have sub : joints K a ⊆ {p} := fun q hq => mem_singleton.mpr (n _ hq)
    have e := card_le_card sub
    rw [h.two ha,card_singleton] at e
    omega
  obtain ⟨q,hq,ne⟩ := live
  obtain ⟨qa,qk⟩ := mem_inter.mp hq
  obtain ⟨l,hl,ql⟩ := mem_biUnion.mp qk
  obtain ⟨la,lk⟩ := mem_erase.mp hl
  have diff : p ∉ l := fun e => la (line_eq_of_two (h.size _ lk).1 (h.size _ ha).1 ne ql qa e pa)
  simp only [all,mem_insert,mem_singleton] at lk
  rcases lk with e|e|e|e
  · exact (la e).elim
  · exact (diff (e ▸ pb)).elim
  · exact (diff (e ▸ pc)).elim
  exact ⟨q,qa,e ▸ ql,ne⟩

theorem Quad.no_star (h : Quad X K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pa : p ∈ a) (pb : p ∈ b) (pc : p ∈ c) : False := by
  let D : Family := {a,b,c}
  have sub : D ⊆ K := by simp [D,insert_subset_iff,ha,hb,hc]
  have sz : D.card = 3 := by simp [D,ab,ac,bc]
  obtain ⟨d,ed⟩ := card_eq_one.mp (show (K \ D).card = 1 by rw [card_sdiff_of_subset sub,h.four,sz])
  obtain ⟨hd,nd⟩ := mem_sdiff.mp (show d ∈ K \ D by simp [ed])
  have all : K = {a,b,c,d} := by
    have ee := sdiff_union_of_subset sub
    rw [ed] at ee
    rw [← ee]
    ext; simp [D]; tauto
  have data (r : Carrier) (hr : r ∈ D) (pr : p ∈ r) :
      ∃ q ∈ r, q ∈ joints K d ∧ q ≠ p := by
    have step : ∃ q ∈ r, q ∈ d ∧ q ≠ p := by
      simp only [D,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      · exact h.touch ha pa pb pc all
      · exact h.touch hb pb pa pc (by rw [all];ext;simp;tauto)
      · exact h.touch hc pc pa pb (by rw [all];ext;simp;tauto)
    obtain ⟨q,qr,qd,ne⟩ := step
    exact ⟨q,qr,mem_inter.mpr ⟨qd,mem_biUnion.mpr
      ⟨r,mem_erase.mpr ⟨fun e => nd (e ▸ hr),sub hr⟩,qr⟩⟩,ne⟩
  have hit (r : Carrier) (hr : r ∈ D) : p ∈ r := by
    simp only [D,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> assumption
  choose! g hg hg' ne using fun r hr => data r hr (hit _ hr)
  have inj : Set.InjOn g ↑D := by
    intro r hr s hs eq
    exact line_eq_of_two (h.size _ (sub hr)).1 (h.size _ (sub hs)).1 (ne r hr)
      (hg r hr) (eq ▸ hg s hs) (hit _ hr) (hit _ hs)
  have e := card_le_card_of_injOn g hg' inj
  rw [sz,h.two hd] at e
  omega

theorem Quad.triple (h : Quad X K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∃ p ∈ a, p ∈ b ∧ p ∉ c) ∨ (∃ p ∈ a, p ∈ c ∧ p ∉ b) := by
  let D : Family := {a,b,c}
  have sub : D ⊆ K := by simp [D,insert_subset_iff,ha,hb,hc]
  have sz : D.card = 3 := by simp [D,ab,ac,bc]
  obtain ⟨p,pa,nd,r,hr,pr⟩ := h.joint ha (K \ D)
    (by rw [card_sdiff_of_subset sub,h.four,sz]) (by simp [D]) sdiff_subset
  obtain ⟨ra,rk⟩ := mem_erase.mp hr
  have rd : r ∈ D := by
    by_contra no
    exact nd (mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨rk,no⟩,pr⟩)
  simp only [D,mem_insert,mem_singleton] at rd
  rcases rd with e|e|e
  · exact (ra e).elim
  · exact .inl ⟨_,pa,e ▸ pr,h.no_star ha hb hc ab ac bc pa (e ▸ pr)⟩
  exact .inr ⟨_,pa,e ▸ pr,fun pb => h.no_star ha hb hc ab ac bc pa pb (e ▸ pr)⟩

end OMA.S_g_gasca_maeztu_7.ProjectiveSides
namespace OMA.S_g_gasca_maeztu_7.ProjectiveSides
open Finset
open scoped Classical
variable {X : Carrier} {x p q z : Point} {a b c d m : Carrier}
  {K S R Q T U J L : Family} {i j k l : Equation}

noncomputable def atP (i : Equation) (p : Point) : ℝ := i.1*p.1+i.2.1*p.2+i.2.2

noncomputable def wedge (i j : Equation) : ℝ := i.1*j.2.1-i.2.1*j.1

noncomputable def det3 (i j k : Equation) : ℝ :=
  wedge i j * k.2.2 - wedge i k * j.2.2 + wedge j k * i.2.2

theorem det3_at (i j k : Equation) (p : Point) :
    det3 i j k = wedge i j * atP k p - wedge i k * atP j p + wedge j k * atP i p := by
  unfold det3 wedge atP
  ring

theorem wedge_vanish (ne : p ≠ q) (ip : atP i p = 0) (iq : atP i q = 0)
    (jp : atP j p = 0) (jq : atP j q = 0) : wedge i j = 0 := by
  by_contra no
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show wedge i j * (p.1-q.1) = 0 by
      unfold wedge
      unfold atP at *
      linear_combination j.2.1 * ip - j.2.1 * iq - i.2.1 * jp + i.2.1 * jq)).resolve_left no
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show wedge i j * (p.2-q.2) = 0 by
      unfold wedge
      unfold atP at *
      linear_combination -j.1 * ip + j.1 * iq + i.1 * jp - i.1 * jq)).resolve_left no

theorem wedge_live (g : proper i) (ip : atP i p = 0) (jp : atP j p = 0)
    (iq : atP i q = 0) (jq : atP j q ≠ 0) : wedge i j ≠ 0 := by
  intro e
  unfold wedge at e
  unfold atP at *
  rcases g with g|g
  · apply mul_ne_zero g jq
    linear_combination i.1 * jp + j.1 * iq - j.1 * ip + (q.2-p.2)*e
  apply mul_ne_zero g jq
  linear_combination i.2.1 * jp + j.2.1 * iq - j.2.1 * ip - (q.1-p.1)*e

theorem det_live (g : proper i) (ne : lineSet X i ≠ lineSet X j)
    (ni : (lineSet X i).card = 7) (nj : (lineSet X j).card = 7)
    (ip : p ∈ lineSet X i) (jp : p ∈ lineSet X j) (kp : p ∉ lineSet X k) : det3 i j k ≠ 0 := by
  have e : ¬ lineSet X i ⊆ lineSet X j := fun e => ne (eq_of_subset_of_card_le e (by omega))
  obtain ⟨q,iq,jq⟩ := not_subset.mp e
  obtain ⟨px,ai⟩ := mem_filter.mp ip
  have aj : atP j p = 0 := (mem_filter.mp jp).2
  change atP i p = 0 at ai
  have ak : atP k p ≠ 0 := fun e => kp (mem_filter.mpr ⟨px,e⟩)
  obtain ⟨qx,bi⟩ := mem_filter.mp iq
  have bj : atP j q ≠ 0 := fun e => jq (mem_filter.mpr ⟨qx,e⟩)
  rw [det3_at i j k p,ai,aj,mul_zero,mul_zero,sub_zero,add_zero]
  exact mul_ne_zero (wedge_live g ai aj bi bj) ak

theorem Quad.det (h : Quad X K) (gi : proper i) (ha : lineSet X i ∈ K)
    (hb : lineSet X j ∈ K) (hc : lineSet X k ∈ K)
    (ab : lineSet X i ≠ lineSet X j) (ac : lineSet X i ≠ lineSet X k)
    (bc : lineSet X j ≠ lineSet X k) : det3 i j k ≠ 0 := by
  have ia := (h.size _ ha).2.1
  rcases h.triple ha hb hc ab ac bc with ⟨p,pa,pb,pc⟩|⟨p,pa,pc,pb⟩
  · exact det_live gi ab ia (h.size _ hb).2.1 pa pb pc
  have d := det_live gi ac ia (h.size _ hc).2.1 pa pc pb
  rw [show det3 i j k = -det3 i k j by unfold det3 wedge; ring]
  exact neg_ne_zero.mpr d

theorem atP_scale (a : ℝ) (i : Equation) (p : Point) : atP (a • i) p = a * atP i p := by
  simp [atP]
  ring

theorem ratio_inj (nd : det3 i j k ≠ 0) (ip : atP i p = 0) (iq : atP i q = 0)
    (kp : atP k p ≠ 0) (kq : atP k q ≠ 0)
    (e : atP j p / atP k p = atP j q / atP k q) : p = q := by
  let a := atP j p / atP k p
  let l := j - a • k
  have ev (z : Point) : atP l z = atP j z - a * atP k z := by
    simp [l,atP]
    ring
  have lp : atP l p = 0 := by rw [ev,div_mul_cancel₀ _ kp,sub_self]
  have lq : atP l q = 0 := by rw [ev,show a = _ from e,div_mul_cancel₀ _ kq,sub_self]
  by_contra ne
  apply nd
  rw [show det3 i j k = det3 i l k by simp [l,det3,wedge]; ring,det3_at i l k p,
    wedge_vanish ne ip iq lp lq,lp,ip]
  ring

end OMA.S_g_gasca_maeztu_7.ProjectiveSides
namespace OMA.S_g_gasca_maeztu_7.ProjectiveSides
open Finset
open scoped Classical
variable {X : Carrier} {x p q z : Point} {a b c d m : Carrier}
  {K S R Q T U J L : Family} {i j k l : Equation}

theorem scale_set (X : Carrier) (i : Equation) (t : ℝ) (ne : t ≠ 0) :
    lineSet X (t • i) = lineSet X i := by
  ext p
  simp only [lineSet,mem_filter]
  change _ ∧ atP (t • i) p = 0 ↔ _ ∧ atP i p = 0
  simp [atP_scale,ne]

theorem scale_det (a b c : ℝ) (i j k : Equation) :
    det3 (a • i) (b • j) (c • k) = a*b*c*det3 i j k := by
  simp [det3,wedge]
  ring

set_option maxHeartbeats 800000 in
theorem normal_sum (i j k l : Equation) (p : Point) :
    atP ((det3 j k l) • i) p + atP ((-det3 i k l) • j) p =
    atP ((-det3 i j l) • k) p + atP ((det3 i j k) • l) p := by
  simp only [atP_scale]
  unfold det3 wedge atP
  ring

structure Atlas (X : Carrier) (K : Family) (a b c d : Carrier) (i j k l : Equation) : Prop where
  quad : Quad X K
  ha : a ∈ K
  hb : b ∈ K
  hc : c ∈ K
  hd : d ∈ K
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  ea : a = lineSet X i
  eb : b = lineSet X j
  ec : c = lineSet X k
  ed : d = lineSet X l
  first : det3 i j k ≠ 0
  second : det3 i j l ≠ 0
  e : ∀ p : Point, atP i p + atP j p = atP k p + atP l p

theorem Quad.atlas (h : Quad X K) : ∃ a b c d i j k l, Atlas X K a b c d i j k l := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,all⟩ := card_eq_four.mp h.four
  have ha : a ∈ K := by simp [all]
  have hb : b ∈ K := by simp [all]
  have hc : c ∈ K := by simp [all]
  have hd : d ∈ K := by simp [all]
  obtain ⟨i,gi,rfl⟩ := (h.size _ ha).1
  obtain ⟨j,gj,rfl⟩ := (h.size _ hb).1
  obtain ⟨k,gk,rfl⟩ := (h.size _ hc).1
  obtain ⟨l,gl,rfl⟩ := (h.size _ hd).1
  have f := h.det gj hb hc hd bc bd cd
  have g := neg_ne_zero.mpr (h.det gi ha hc hd ac ad cd)
  have s := h.det gi ha hb hd ab ad bd
  have t := h.det gi ha hb hc ab ac bc
  refine ⟨_,_,_,_,_,_,_,_,h,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd,(scale_set X i _ f).symm,
    (scale_set X j _ g).symm,(scale_set X k _ (neg_ne_zero.mpr s)).symm,(scale_set X l _ t).symm,
    ?_,?_,normal_sum i j k l⟩
  · rw [scale_det]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero f g) (neg_ne_zero.mpr s)) t
  · rw [scale_det]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero f g) t) s

noncomputable def area (p q z : Point) : ℝ :=
  p.1*(q.2-z.2) + q.1*(z.2-p.2) + z.1*(p.2-q.2)

theorem aligned (hm : IsLine X m) (pm : p ∈ m) (qm : q ∈ m) (zm : z ∈ m) :
    area p q z = 0 := by
  obtain ⟨u,gu,rfl⟩ := hm
  have ep : atP u p = 0 := (mem_filter.mp pm).2
  have eq : atP u q = 0 := (mem_filter.mp qm).2
  have ez : atP u z = 0 := (mem_filter.mp zm).2
  unfold atP at *
  rcases gu with ng|ng
  · apply (mul_eq_zero.mp (show u.1 * area p q z = 0 by
      unfold area
      linear_combination (q.2-z.2)*ep + (z.2-p.2)*eq + (p.2-q.2)*ez)).resolve_left ng
  · apply (mul_eq_zero.mp (show u.2.1 * area p q z = 0 by
      unfold area
      linear_combination (z.1-q.1)*ep + (p.1-z.1)*eq + (q.1-p.1)*ez)).resolve_left ng

set_option maxHeartbeats 1200000 in
theorem det_product (i j k : Equation) (p q z : Point) :
    det3 i j k * area p q z =
      atP i p * (atP j q * atP k z - atP k q * atP j z) -
      atP j p * (atP i q * atP k z - atP k q * atP i z) +
      atP k p * (atP i q * atP j z - atP j q * atP i z) := by
  unfold det3 wedge area atP
  ring

theorem cross_ratio (col : area p q z = 0) (pi : atP i p = 0)
    (qj : atP j q = 0) (zk : atP k z = 0)
    (pj : atP j p ≠ 0) (qi : atP i q ≠ 0) (zi : atP i z ≠ 0) :
    atP k q / atP i q = (atP k p / atP j p) * -(atP j z / atP i z) := by
  have e := det_product i j k p q z
  rw [col,pi,qj,zk] at e
  field_simp
  linear_combination -e

end OMA.S_g_gasca_maeztu_7.ProjectiveSides
namespace OMA.S_g_gasca_maeztu_7.ProjectiveSides
open Finset
open scoped Classical
variable {X : Carrier} {x p q z y : Point} {a b c d m : Carrier}
  {K S R Q T U J L : Family} {i j k l : Equation}

theorem on_axis (pa : p ∈ alone K a) (ea : a = lineSet X i) :
    atP i p = 0 := (mem_filter.mp (show p ∈ lineSet X i from ea ▸ (mem_sdiff.mp pa).1)).2

theorem off_axis (h : Quad X K) (ha : a ∈ K) (pa : p ∈ alone K a)
    (hb : b ∈ K) (ab : a ≠ b) (eb : b = lineSet X j) : atP j p ≠ 0 := by
  intro jp
  have px := (h.size _ ha).1.sub (mem_sdiff.mp pa).1
  have pb : p ∈ b := by rw [eb]; exact mem_filter.mpr ⟨px,jp⟩
  exact (mem_sdiff.mp pa).2 (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ab.symm,hb⟩,pb⟩)

def Label (K : Family) (r : Carrier) (f : Point → ℝ) : Prop :=
  Set.InjOn f ↑(alone K r) ∧ ∀ p ∈ alone K r, f p ≠ 0 ∧ f p ≠ 1

theorem Atlas.first_label (h : Atlas X K a b c d i j k l) :
    Label K a (fun p => atP k p / atP j p) := by
  have ja {p} (hp : p ∈ alone K a) := off_axis h.quad h.ha hp h.hb h.ab h.eb
  constructor
  · intro p hp q hq e
    have nd : det3 i k j ≠ 0 := by
      rw [show det3 i k j = -det3 i j k by unfold det3 wedge;ring]
      exact neg_ne_zero.mpr h.first
    exact ratio_inj nd (on_axis hp h.ea) (on_axis hq h.ea) (ja hp) (ja hq) e
  intro p hp
  have kp := off_axis h.quad h.ha hp h.hc h.ac h.ec
  have lp := off_axis h.quad h.ha hp h.hd h.ad h.ed
  refine ⟨div_ne_zero kp (ja hp),fun e => lp ?_⟩
  have t := (div_eq_one_iff_eq (ja hp)).mp e
  linear_combination -(h.e p) + (on_axis hp h.ea) - t

theorem Atlas.second_label (h : Atlas X K a b c d i j k l) :
    Label K b (fun p => atP k p / atP i p) := by
  have ia {p} (hp : p ∈ alone K b) := off_axis h.quad h.hb hp h.ha h.ab.symm h.ea
  constructor
  · intro p hp q hq e
    have nd : det3 j k i ≠ 0 := by
      rw [show det3 j k i = det3 i j k by unfold det3 wedge;ring]
      exact h.first
    exact ratio_inj nd (on_axis hp h.eb) (on_axis hq h.eb) (ia hp) (ia hq) e
  intro p hp
  have kp := off_axis h.quad h.hb hp h.hc h.bc h.ec
  have lp := off_axis h.quad h.hb hp h.hd h.bd h.ed
  refine ⟨div_ne_zero kp (ia hp),fun e => lp ?_⟩
  have t := (div_eq_one_iff_eq (ia hp)).mp e
  linear_combination -(h.e p) + (on_axis hp h.eb) - t

theorem Atlas.third_label (h : Atlas X K a b c d i j k l) :
    Label K c (fun p => -(atP j p / atP i p)) := by
  have ia {p} (hp : p ∈ alone K c) := off_axis h.quad h.hc hp h.ha h.ac.symm h.ea
  constructor
  · intro p hp q hq e
    have nd : det3 k j i ≠ 0 := by
      rw [show det3 k j i = -det3 i j k by unfold det3 wedge;ring]
      exact neg_ne_zero.mpr h.first
    exact ratio_inj nd (on_axis hp h.ec) (on_axis hq h.ec) (ia hp) (ia hq) (neg_injective e)
  intro p hp
  have jp := off_axis h.quad h.hc hp h.hb h.bc.symm h.eb
  have lp := off_axis h.quad h.hc hp h.hd h.cd h.ed
  refine ⟨neg_ne_zero.mpr (div_ne_zero jp (ia hp)),fun e => lp ?_⟩
  have t := (div_eq_one_iff_eq (ia hp)).mp ((neg_div ..).trans e)
  linear_combination -(h.e p) - (on_axis hp h.ec) - t

theorem Atlas.fourth_label (h : Atlas X K a b c d i j k l) :
    Label K d (fun p => -(atP j p / atP i p)) := by
  have ia {p} (hp : p ∈ alone K d) := off_axis h.quad h.hd hp h.ha h.ad.symm h.ea
  constructor
  · intro p hp q hq e
    have nd : det3 l j i ≠ 0 := by
      rw [show det3 l j i = -det3 i j l by unfold det3 wedge;ring]
      exact neg_ne_zero.mpr h.second
    exact ratio_inj nd (on_axis hp h.ed) (on_axis hq h.ed) (ia hp) (ia hq) (neg_injective e)
  intro p hp
  have jp := off_axis h.quad h.hd hp h.hb h.bd.symm h.eb
  have kp := off_axis h.quad h.hd hp h.hc h.cd.symm h.ec
  refine ⟨neg_ne_zero.mpr (div_ne_zero jp (ia hp)),fun e => kp ?_⟩
  have t := (div_eq_one_iff_eq (ia hp)).mp ((neg_div ..).trans e)
  linear_combination -(h.e p) - (on_axis hp h.ed) - t

theorem Atlas.equations (h : Atlas X K a b c d i j k l) (hm : IsLine X m)
    (pa : p ∈ alone K a) (qb : q ∈ alone K b) (zc : z ∈ alone K c) (yd : y ∈ alone K d)
    (pm : p ∈ m) (qm : q ∈ m) (zm : z ∈ m) (ym : y ∈ m) :
    atP k q / atP i q = (atP k p / atP j p) * -(atP j z / atP i z) ∧
    atP k q / atP i q - 1 = (atP k p / atP j p - 1) * -(atP j y / atP i y) := by
  have iv := on_axis pa h.ea
  have jv := on_axis qb h.eb
  have aj := off_axis h.quad h.ha pa h.hb h.ab h.eb
  have bi := off_axis h.quad h.hb qb h.ha h.ab.symm h.ea
  have ci := off_axis h.quad h.hc zc h.ha h.ac.symm h.ea
  have di := off_axis h.quad h.hd yd h.ha h.ad.symm h.ea
  refine ⟨cross_ratio (aligned hm pm qm zm) iv jv (on_axis zc h.ec) aj bi ci,?_⟩
  have e := cross_ratio (aligned hm pm qm ym) iv jv (on_axis yd h.ed) aj bi di
  have t : atP k p / atP j p - 1 = -(atP l p / atP j p) := by
    rw [div_sub_one aj,← neg_div]
    congr 1
    linear_combination -(h.e p) + iv
  have u : atP k q / atP i q - 1 = -(atP l q / atP i q) := by
    rw [div_sub_one bi,← neg_div]
    congr 1
    linear_combination -(h.e q) + jv
  rw [t,u,e,neg_mul]

end OMA.S_g_gasca_maeztu_7.ProjectiveSides
namespace OMA.S_g_gasca_maeztu_7.ProjectiveSides
open Finset
open scoped Classical
variable {X : Carrier} {x p q z y : Point} {a b c d m : Carrier}
  {K S R Q T U J L : Family} {i j k l : Equation}

theorem Rays.pick (r : Rays X K J) (h : Quad X K) (ha : a ∈ K) :
    ∃ e : ↥J ≃ ↥(alone K a), ∀ m, (e m).val ∈ m.val := by
  have pickOne (p : ↥(alone K a)) : ∃ m : ↥J, p.val ∈ m.val := by
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp (r.2.2 a ha p.property)
    exact ⟨⟨_,hm⟩,pm⟩
  choose g hg using pickOne
  have inj : Function.Injective g := by
    intro p q e
    have gm := r.2.1 _ (g p).property
    have le := (h.size _ ha).1.overlap gm.1 (fun eq => gm.2 (eq ▸ ha))
    apply Subtype.ext
    exact card_le_one.mp le _ (mem_inter.mpr ⟨(mem_sdiff.mp p.property).1,hg p⟩)
      _ (mem_inter.mpr ⟨(mem_sdiff.mp q.property).1,e ▸ hg q⟩)
  have bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj,by simp [Fintype.card_coe,r.1,(h.size _ ha).2.2]⟩
  let e := Equiv.ofBijective g bij
  refine ⟨e.symm,fun m => ?_⟩
  have ok : (e.symm m).val ∈ (e (e.symm m)).val := hg _
  rwa [e.apply_symm_apply] at ok

abbrev Idx := Fin 5
abbrev Rotation := Equiv.Perm Idx
abbrev Index (K : Family) (a : Carrier) := Idx ≃ ↥(alone K a)

def MatchRow (J : Family) (A : Index K a) (B : Index K b) (s : Rotation) : Prop :=
  ∀ n, ∃ m ∈ J, (A n).val ∈ m ∧ (B (s n)).val ∈ m

theorem MatchRow.same (_h : Quad X K) (_ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b)
    {A : Index K a} {B : Index K b} {s t : Rotation}
    (r : Rays X K J) (g : Rays X K L)
    (mt : MatchRow L A B t) (n : Idx) (eq : s n = t n)
    (mj : m ∈ J) (pm : (A n).val ∈ m) (qm : (B (s n)).val ∈ m) : m ∈ L := by
  obtain ⟨l,ll,pl,ql⟩ := mt n
  have ne : (A n).val ≠ (B (s n)).val := by
    intro p
    exact (mem_sdiff.mp (A n).property).2 (mem_biUnion.mpr
      ⟨_,mem_erase.mpr ⟨ab.symm,hb⟩,p ▸ (mem_sdiff.mp (B (s n)).property).1⟩)
  have e := line_eq_of_two (r.2.1 _ mj).1 (g.2.1 _ ll).1 ne pm pl qm (eq ▸ ql)
  exact e ▸ ll

def Sparse (s t : Rotation) : Prop := ∀ i j, s i = t i → s j = t j → i = j

theorem MatchRow.sparse (h : Quad X K) (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b)
    {A : Index K a} {B : Index K b} {s t : Rotation}
    (r : Rays X K J) (g : Rays X K L)
    (ms : MatchRow J A B s) (mt : MatchRow L A B t)
    (le : (J ∩ L).card ≤ 1) : Sparse s t := by
  intro i j ei ej
  obtain ⟨m,mj,pm,qm⟩ := ms i
  obtain ⟨l,lj,pl,ql⟩ := ms j
  have ml := MatchRow.same h ha hb ab r g mt i ei mj pm qm
  have ll := MatchRow.same h ha hb ab r g mt j ej lj pl ql
  have eq := card_le_one.mp le _ (mem_inter.mpr ⟨mj,ml⟩) _ (mem_inter.mpr ⟨lj,ll⟩)
  have gm := r.2.1 _ mj
  have cap := (h.size _ ha).1.overlap gm.1 (fun e => gm.2 (e ▸ ha))
  apply A.injective
  apply Subtype.ext
  exact card_le_one.mp cap _ (mem_inter.mpr ⟨(mem_sdiff.mp (A i).property).1,pm⟩)
    _ (mem_inter.mpr ⟨(mem_sdiff.mp (A j).property).1,eq ▸ pl⟩)

theorem MatchRow.none (h : Quad X K) (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b)
    {A : Index K a} {B : Index K b} {s t w : Rotation}
    (r : Rays X K J) (g : Rays X K L) (f : Rays X K S)
    (ms : MatchRow J A B s) (mt : MatchRow L A B t) (mw : MatchRow S A B w)
    (sep : Disjoint (J ∩ L) S) : ∀ n, s n = t n → s n ≠ w n := by
  intro n e g'
  obtain ⟨m,mj,pm,qm⟩ := ms n
  have ml := MatchRow.same h ha hb ab r g mt n e mj pm qm
  have mm := MatchRow.same h ha hb ab r f mw n g' mj pm qm
  exact disjoint_left.mp sep (mem_inter.mpr ⟨mj,ml⟩) mm

end OMA.S_g_gasca_maeztu_7.ProjectiveSides
namespace OMA.S_g_gasca_maeztu_7.ProjectiveSides
open Finset
open scoped Classical
variable {X : Carrier} {a b c d : Carrier}
  {K S R Q T U J L : Family} {i j k l : Equation}

def Good (f : Idx → ℝ) := Function.Injective f ∧ ∀ n, f n ≠ 0 ∧ f n ≠ 1

def Pass (T U F G : Idx → ℝ) (s t w : Rotation) :=
   ∀ n, U (s n) = T n * F (t n) ∧ U (s n) - 1 = (T n - 1) * G (w n)

def Scalar : Prop :=
  ∃ T U F G : Idx → ℝ, Good T ∧ Good U ∧ Good F ∧ Good G ∧
    (∀ n, U n = T n * F n ∧ U n - 1 = (T n - 1) * G n) ∧
    ∃ s t a b c d : Rotation, Pass T U F G s a c ∧ Pass T U F G t b d ∧
      Sparse (Equiv.refl _) s ∧ Sparse s t ∧ Sparse t (Equiv.refl _) ∧
      ∀ n, n = s n → n ≠ t n

theorem Label.good {f : Point → ℝ} (lab : Label K a f) (A : Index K a) :
    Good (fun n => f (A n).val) := by
  refine ⟨fun n m e => A.injective (Subtype.ext ?_),fun n => lab.2 _ (A n).property⟩
  exact lab.1 (A n).property (A m).property e

noncomputable def firstVal (k j : Equation) (A : Index K a) : Idx → ℝ :=
  fun n => atP k (A n).val / atP j (A n).val

noncomputable def lastVal (j i : Equation) (A : Index K a) : Idx → ℝ :=
  fun n => -(atP j (A n).val / atP i (A n).val)

theorem Atlas.next (h : Atlas X K a b c d i j k l) (r : Rays X K J)
    (A : Index K a) (B : Index K b) (C : Index K c) (D : Index K d) :
    ∃ s t w : Rotation, MatchRow J A B s ∧
      Pass (firstVal k j A) (firstVal k i B) (lastVal j i C) (lastVal j i D) s t w := by
  obtain ⟨ea,pa⟩ := r.pick h.quad h.ha
  obtain ⟨eb,pb⟩ := r.pick h.quad h.hb
  obtain ⟨ec,pc⟩ := r.pick h.quad h.hc
  obtain ⟨ed,pd⟩ := r.pick h.quad h.hd
  let E := A.trans ea.symm
  let s := (E.trans eb).trans B.symm
  let t := (E.trans ec).trans C.symm
  let w := (E.trans ed).trans D.symm
  have p (n) : (A n).val ∈ (E n).val := by simpa [E] using pa (E n)
  have q (n) : (B (s n)).val ∈ (E n).val := by simpa [s] using pb (E n)
  have u (n) : (C (t n)).val ∈ (E n).val := by simpa [t] using pc (E n)
  have v (n) : (D (w n)).val ∈ (E n).val := by simpa [w] using pd (E n)
  refine ⟨s,t,w,fun n => ⟨_,(E n).property,p n,q n⟩,fun n => ?_⟩
  exact h.equations (r.2.1 _ (E n).property).1 (A n).property (B (s n)).property
    (C (t n)).property (D (w n)).property (p n) (q n) (u n) (v n)

theorem Atlas.scalar (h : Atlas X K a b c d i j k l)
    (r : Rays X K J) (g : Rays X K L) (f : Rays X K S)
    (jl : (J ∩ L).card ≤ 1) (ls : (L ∩ S).card ≤ 1) (sj : (S ∩ J).card ≤ 1)
    (sep : Disjoint (J ∩ L) S) : Scalar := by
  obtain ⟨ea,pa⟩ := r.pick h.quad h.ha
  obtain ⟨eb,pb⟩ := r.pick h.quad h.hb
  obtain ⟨ec,pc⟩ := r.pick h.quad h.hc
  obtain ⟨ed,pd⟩ := r.pick h.quad h.hd
  let E : Idx ≃ ↥J := (J.equivFin.trans (finCongr r.1)).symm
  let A := E.trans ea
  let B := E.trans eb
  let C := E.trans ec
  let D := E.trans ed
  have zero : MatchRow J A B (Equiv.refl _) := fun n => ⟨_,(E n).property,pa _,pb _⟩
  obtain ⟨s,j₁,k₁,m₁,p₁⟩ := h.next g A B C D
  obtain ⟨t,j₂,k₂,m₂,p₂⟩ := h.next f A B C D
  exact ⟨firstVal k j A,firstVal k i B,lastVal j i C,lastVal j i D,
    h.first_label.good A,h.second_label.good B,h.third_label.good C,h.fourth_label.good D,
    fun n => h.equations (r.2.1 _ (E n).property).1 (A n).property (B n).property
      (C n).property (D n).property (pa _) (pb _) (pc _) (pd _),
    s,t,j₁,j₂,k₁,k₂,p₁,p₂,
    MatchRow.sparse h.quad h.ha h.hb h.ab r g zero m₁ jl,
    MatchRow.sparse h.quad h.ha h.hb h.ab g f m₁ m₂ ls,
    MatchRow.sparse h.quad h.ha h.hb h.ab f r m₂ zero sj,
    MatchRow.none h.quad h.ha h.hb h.ab r g f zero m₁ m₂ sep⟩

end OMA.S_g_gasca_maeztu_7.ProjectiveSides

open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.ProjectiveSides
open scoped Classical

theorem OMA.normalizeSides : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro X line pat
  obtain ⟨K,four,size,A,B,C,ra,rb,rc,ab,bc,ca,dis⟩ := pat
  have h : Quad X K := ⟨four,size⟩
  obtain ⟨a,b,c,d,i,j,k,l,g⟩ := h.atlas
  exact g.scalar (J := A) (L := B) (S := C) ra rb rc ab bc ca dis




/-!
# Only relative orders matter

Rank each coordinate tuple together with zero and one. The product
identities force monotonicity or reversed monotonicity according
to the sign of the shared factor. Two agreeing coordinates determine
a transversal. For agreement of the two slope entries, the fact that
they are unequal follows by subtracting the two product identities.

The degree-seven statement was adapted by @thatoneguy006.
-/
namespace PlanarOrders
open Finset
open scoped Classical
abbrev I5 := Fin 5
abbrev Rank := Fin 8
abbrev Good (f : I5 → ℝ) := Function.Injective f ∧ ∀ n, f n ≠ 0 ∧ f n ≠ 1

structure Ranks (f : I5 → ℝ) (t : I5 → Rank) (x y : Rank) : Prop where
  inc : x < y
  inj : Function.Injective t
  zero : ∀ i, t i < x ↔ f i < 0
  one : ∀ i, t i < y ↔ f i < 1
  lt : ∀ i j, t i < t j ↔ f i < f j

theorem ranks (f : I5 → ℝ) (h : Good f) : ∃ t x y, Ranks f t x y := by
  let S := insert (0 : ℝ) (insert 1 (univ.image f))
  have small : S.card ≤ 7 := by
    have e := card_insert_le (0 : ℝ) (insert 1 (univ.image f))
    have b := card_insert_le (1 : ℝ) (univ.image f)
    have c := card_image_le (s := univ) (f := f)
    have n : (univ : Finset I5).card = 5 := by simp [I5]
    unfold S
    omega
  let r (x : ℝ) : Rank := ⟨(S.filter (· < x)).card,
    lt_of_le_of_lt ((card_filter_le ..).trans small) (by decide)⟩
  have strict (x y : ℝ) (hx : x ∈ S) (e : x < y) : r x < r y := by
    change (S.filter (· < x)).card < (S.filter (· < y)).card
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 e⟩,?_⟩
    intro sub
    exact lt_irrefl x (mem_filter.mp (sub (mem_filter.mpr ⟨hx,e⟩))).2
  have iff' (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) : r x < r y ↔ x < y := by
    refine ⟨fun e => ?_,strict x y hx⟩
    rcases lt_trichotomy x y with h|h|h
    · exact h
    · exact (ne_of_lt e (congrArg r h)).elim
    exact (lt_asymm e (strict y x hy h)).elim
  have z : (0 : ℝ) ∈ S := by simp [S]
  have w : (1 : ℝ) ∈ S := by simp [S]
  have mem (i) : f i ∈ S := by simp [S]
  refine ⟨fun n => r (f n),r 0,r 1,strict _ _ z zero_lt_one,?_,
    fun i => iff' _ _ (mem i) z,fun i => iff' _ _ (mem i) w,fun i j => iff' _ _ (mem i) (mem j)⟩
  intro i j e
  apply h.1
  apply le_antisymm
  · exact le_of_not_gt (fun t => (strict _ _ (mem j) t).ne e.symm)
  exact le_of_not_gt (fun t => (strict _ _ (mem i) t).ne e)

theorem comparison {x y t : ℝ} (ne : x ≠ y) (nt : t ≠ 0) :
    (x*t < y*t ↔ (x < y ↔ ¬ t < 0)) := by
  rcases lt_or_gt_of_ne nt with lt|gt
  · rcases lt_or_gt_of_ne ne with a|a
    · simp [lt,a,not_lt.mpr (mul_lt_mul_of_neg_right a lt).le]
    · simp [lt,mul_lt_mul_of_neg_right a lt,not_lt.mpr a.le]
  simp [mul_lt_mul_iff_left₀ gt,not_lt.mpr gt.le]

theorem negative {x y : ℝ} (nx : x ≠ 0) (ny : y ≠ 0) :
    (x*y < 0 ↔ ¬ (x < 0 ↔ y < 0)) := by
  have e := comparison nx ny
  rw [zero_mul] at e
  tauto

variable {T U F G : I5 → ℝ} {t u f : I5 → Rank} {x z a : Rank}

theorem subcancel {a b c : ℝ} (h : a - c = b - c) : a = b := by linarith

theorem signs (ht : Good T) (hf : Good F)
    (ot : ∀ i j, t i < t j ↔ T i < T j) (ou : ∀ i j, u i < u j ↔ U i < U j)
    (of' : ∀ i j, f i < f j ↔ F i < F j)
    (d : ℝ) (nd : d = 0 ∨ d = 1)
    (tx : ∀ i, t i < x ↔ T i < d) (uz : ∀ i, u i < z ↔ U i < d)
    (fa : ∀ i, f i < a ↔ F i < 0)
    {i j k I J K : I5}
    (e : U j - d = (T i - d) * F k) (e' : U J - d = (T I - d) * F K) :
    (u j < z ↔ ¬(t i < x ↔ f k < a)) ∧
    (k = K → i ≠ I → (u j < u J ↔ (t i < t I ↔ ¬ f k < a))) ∧
    (i = I → k ≠ K → (u j < u J ↔ (f k < f K ↔ ¬ t i < x))) := by
  have nv : T i - d ≠ 0 := sub_ne_zero.mpr (by rcases nd with rfl|rfl;exact (ht.2 i).1;exact (ht.2 i).2)
  have nf := (hf.2 k).1
  refine ⟨?_,?_,?_⟩
  · rw [uz,tx,fa,← sub_neg,← sub_neg (a := T i),e]
    exact negative nv nf
  · intro eq ne
    subst K
    rw [ou,ot,fa,← sub_lt_sub_iff_right d,e,e',
      comparison (show T i - d ≠ T I - d from fun q => ne (ht.1 (subcancel q))) nf,
      sub_lt_sub_iff_right]
  intro eq ne
  subst I
  rw [ou,of',tx,← sub_lt_sub_iff_right d,e,e',mul_comm _ (F k),mul_comm _ (F K),
    comparison (show F k ≠ F K from fun q => ne (hf.1 q)) nv,sub_neg]

theorem two_entries (ht : Good T) (hu : Good U) (hf : Good F) (hg : Good G)
    {i j k l I J K L : I5}
    (e : U j = T i * F k) (g : U j - 1 = (T i - 1) * G l)
    (e' : U J = T I * F K) (g' : U J - 1 = (T I - 1) * G L)
    (pair : i = I ∧ (j = J ∨ k = K ∨ l = L) ∨ j = J ∧ (k = K ∨ l = L) ∨ k = K ∧ l = L) :
    i = I ∧ j = J ∧ k = K ∧ l = L := by
  have eq : i = I ∧ j = J := by
    rcases pair with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,hu.1 (e.trans e'.symm)⟩
    · exact ⟨rfl,hu.1 (subcancel (g.trans g'.symm))⟩
    · exact ⟨ht.1 (mul_right_cancel₀ (hf.2 k).1 (e.symm.trans e')),rfl⟩
    · exact ⟨ht.1 (subcancel (mul_right_cancel₀ (hg.2 l).1 (g.symm.trans g'))),rfl⟩
    have ne : F k - G l ≠ 0 := by
      intro h
      have r := sub_eq_zero.mp h
      rw [← r] at g
      apply (hf.2 k).2
      linear_combination g - e
    have t : T i = T I := by
      apply mul_right_cancel₀ ne
      linear_combination g - e - g' + e'
    exact ⟨ht.1 t,hu.1 (by rw [e,e',t])⟩
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨rfl,rfl,hf.1 (mul_left_cancel₀ (ht.2 i).1 (e.symm.trans e')),
    hg.1 (mul_left_cancel₀ (sub_ne_zero.mpr (ht.2 i).2) (g.symm.trans g'))⟩

end PlanarOrders

open PlanarOrders

theorem OMA.rankSides : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨T,U,F,G,gt,gu,gf,gg,base,s,t,a,b,c,d,first,second,es,st,te,no⟩
  obtain ⟨P,x,y,hp⟩ := ranks T gt
  obtain ⟨Q,z,w,hq⟩ := ranks U gu
  obtain ⟨R,A,_,hr⟩ := ranks F gf
  obtain ⟨S,B,_,hs⟩ := ranks G gg
  refine ⟨P,Q,R,S,x,y,z,w,A,B,hp.inc,hq.inc,hp.inj,hq.inj,s,t,a,b,c,d,es,st,te,no,?_⟩
  intro hit sign i j k l I J K L e e'
  have get (i j k l) (g : hit i j k l) :
      U j = T i * F k ∧ U j - 1 = (T i - 1) * G l := by
    rcases g with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact base _
    · exact first _
    exact second _
  obtain ⟨e₁,e₂⟩ := get i j k l e
  obtain ⟨e₃,e₄⟩ := get I J K L e'
  refine ⟨two_entries gt gu gf gg e₁ e₂ e₃ e₄,?_,?_⟩
  · apply signs gt gf hp.lt hq.lt hr.lt 0 (.inl rfl) hp.zero hq.zero hr.zero
    · simpa using e₁
    · simpa using e₃
  exact signs gt gg hp.lt hq.lt hs.lt 1 (.inr rfl) hp.one hq.one hs.zero e₂ e₄




/-!
# An order obstruction to three resolutions

Normalize one nonidentity row of the second resolution to (0,1,2,3)
by simultaneously permuting the five indices. There are 262 normalized
tables satisfying the incidence conditions. The proof enumerates them
by extending a row at a time.

Comparisons are binary variables. An equation between two comparisons
and a sign gives a parity relation. A bit mask represents a formal sum
over the two-element field. Each certificate lists sums of such relations.
If the comparisons i<j and j<k have equal truth values, transitivity
also makes i<k agree with them. This adds a further parity relation.
At most three such steps suffice before a sum gives the constant one
equal to zero. The final computation checks each certificate in the kernel.

The degree-seven statement was adapted by @thatoneguy006.
-/
namespace PlanarOrders
open Finset
open scoped Classical

def valP (f : ℕ → Bool) (x : ℕ) (n : ℕ) : Bool :=
  match n with
  | 0 => false
  | k+1 => (x.testBit k && f k) ^^ valP f x k

theorem val_add (f : ℕ → Bool) (x y : ℕ) (n : ℕ) :
    valP f (x ^^^ y) n = (valP f x n ^^ valP f y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valP,Nat.testBit_xor,ih]
    cases x.testBit n <;> cases y.testBit n <;> cases f n <;> cases valP f x n <;>
      cases valP f y n <;> rfl

theorem val_pow (f : ℕ → Bool) (k n : ℕ) :
    valP f (2^k) n = if k < n then f k else false := by
  induction n with
  | zero => simp [valP]
  | succ n ih =>
    rw [valP,ih]
    by_cases e : k = n
    · subst n; simp
    rw [Nat.testBit_two_pow_of_ne e]
    by_cases b : k < n
    · simp [b,show k < n + 1 by omega]
    simp [b,show ¬ k < n + 1 by omega]

structure Data where
  P : ℕ → ℕ → Bool
  O : ℕ → ℕ → ℕ

def bit (D : Data) (n : ℕ) : Bool :=
  if n = 0 then true else if n < 31 then D.P ((n-1)/5) ((n-1)%5) else
  decide (D.O ((n-31)/25) ((n-31)/5%5) < D.O ((n-31)/25) ((n-31)%5))

def ev (D : Data) (x : ℕ) : Bool := valP (bit D) x 131

def low (a i : ℕ) : ℕ := 2^(1+5*a+i)

def rel (a i j : ℕ) : ℕ :=
  if i < j then 2^(31+25*a+5*i+j) else (2^(31+25*a+5*j+i)) ^^^ 1

theorem ev_add (D : Data) (x y : ℕ) : ev D (x ^^^ y) = (ev D x ^^ ev D y) :=
  val_add .. 

theorem ev_zero (D : Data) : ev D 0 = false := by
  have h := ev_add D 0 0
  simpa using h

theorem ev_one (D : Data) : ev D 1 = true := by
  unfold ev
  simpa [bit] using val_pow (bit D) 0 131

theorem ev_low (D : Data) {a i : ℕ} (ha : a < 6) (hi : i < 5) :
    ev D (low a i) = D.P a i := by
  unfold ev low
  rw [val_pow,if_pos (by omega)]
  unfold bit
  rw [if_neg (by omega),if_pos (by omega)]
  congr 1 <;> omega

theorem ev_cmp (D : Data) {a i j : ℕ} (ha : a < 4) (hi : i < 5) (hj : j < 5) :
    ev D (2^(31+25*a+5*i+j)) = decide (D.O a i < D.O a j) := by
  unfold ev
  rw [val_pow,if_pos (by omega)]
  unfold bit
  rw [if_neg (by omega),if_neg (by omega)]
  congr 4 <;> omega

theorem ev_rel (D : Data) {a i j : ℕ} (ha : a < 4) (hi : i < 5) (hj : j < 5)
    (ne : D.O a i ≠ D.O a j) :
    ev D (rel a i j) = decide (D.O a i < D.O a j) := by
  unfold rel
  split
  · exact ev_cmp D ha hi hj
  rw [ev_add,ev_cmp D ha hj hi,ev_one]
  rcases lt_or_gt_of_ne ne with e|e
  · simp [e,not_lt.mpr e.le]
  simp [e,not_lt.mpr e.le]

end PlanarOrders
namespace PlanarOrders

structure Cell where
  i : Fin 5
  j : Fin 5
  k : Fin 5
  l : Fin 5
  deriving Inhabited, DecidableEq

def Cell.v (r : Cell) (h : ℕ) : Fin 5 := if h = 0 then r.k else r.l

def unitEq (h : ℕ) (r s : Cell) : ℕ :=
  if r.i = s.i then
    if r.v h < s.v h then
      rel 1 r.j s.j ^^^ rel (2+h) (r.v h) (s.v h) ^^^ low (2+h) r.i
    else low (2+h) r.i ^^^ low (4+h) r.j ^^^ low h (r.v h)
  else if r.v h = s.v h then rel 0 r.i s.i ^^^ rel 1 r.j s.j ^^^ low h (r.v h)
  else 0

def Accurate (D : Data) (r s : Cell) (h : ℕ) :=
  (D.P (4+h) r.j = true ↔ ¬(D.P (2+h) r.i = true ↔ D.P h (r.v h) = true)) ∧
  (r.v h = s.v h → r.i ≠ s.i → D.O 0 r.i ≠ D.O 0 s.i ∧ D.O 1 r.j ≠ D.O 1 s.j ∧
    (D.O 1 r.j < D.O 1 s.j ↔ (D.O 0 r.i < D.O 0 s.i ↔ ¬ D.P h (r.v h) = true))) ∧
  (r.i = s.i → r.v h < s.v h → D.O 1 r.j ≠ D.O 1 s.j ∧
    (D.O 1 r.j < D.O 1 s.j ↔
      (D.O (2+h) (r.v h) < D.O (2+h) (s.v h) ↔ ¬ D.P (2+h) r.i = true)))

theorem parity3 (a b c : Bool) (e : a = true ↔ (b = true ↔ ¬ c = true)) :
    (a ^^ b ^^ c) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem unit_ok (D : Data) (h : ℕ) (r s : Cell) (hh : h < 2)
    (acc : Accurate D r s h) : ev D (unitEq h r s) = false := by
  unfold unitEq
  by_cases e : r.i = s.i
  · rw [if_pos e]
    split
    next lt =>
      obtain ⟨ne,b⟩ := acc.2.2 e lt
      rw [ev_add,ev_add,ev_rel D (by decide) r.j.isLt s.j.isLt ne,ev_low D (by omega) r.i.isLt]
      have small : (r.v h).val < (s.v h).val := lt
      rw [rel,if_pos small,ev_cmp D (by omega) (r.v h).isLt (s.v h).isLt]
      apply parity3
      simpa using b
    rw [ev_add,ev_add,ev_low D (by omega) r.i.isLt,ev_low D (by omega) r.j.isLt,
      ev_low D (by omega) (r.v h).isLt]
    apply parity3
    have a := acc.1
    tauto
  rw [if_neg e]
  split
  next eq =>
    obtain ⟨ne,ne',b⟩ := acc.2.1 eq e
    rw [ev_add,ev_add,ev_rel D (by decide) r.i.isLt s.i.isLt ne,ev_rel D (by decide) r.j.isLt s.j.isLt ne',
      ev_low D (by omega) (r.v h).isLt]
    apply parity3
    simp only [decide_eq_true_eq]
    tauto
  exact ev_zero _

def lookupEq (xs : List Cell) (n : ℕ) : ℕ :=
  unitEq (n%2) (xs[n/2%15]?.getD default) (xs[n/30%15]?.getD default)

def Truth (D : Data) (xs : List Cell) : Prop :=
  ∀ r ∈ xs, ∀ s ∈ xs, ∀ h, h < 2 → Accurate D r s h

theorem lookup_ok (D : Data) (xs : List Cell) (n : ℕ) (size : xs.length = 15)
    (good : Truth D xs) : ev D (lookupEq xs n) = false := by
  have mem (i : ℕ) : (xs[i%15]?.getD default) ∈ xs := by
    have lt : i%15 < xs.length := by omega
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_mem ..
  exact unit_ok D (n%2) _ _ (by omega) (good _ (mem (n/2)) _ (mem (n/30)) _ (by omega))

def Clean (D : Data) (xs : List ℕ) : Prop := ∀ a ∈ xs, ev D a = false

def sumEq (xs : List Cell) (prev : List ℕ) : List ℕ → ℕ
  | [] => 0
  | n::ns => (if n < 450 then lookupEq xs n else (prev[n-450]?.getD 0)) ^^^ sumEq xs prev ns

theorem sum_ok (D : Data) (xs : List Cell) (prev ns : List ℕ) (size : xs.length = 15)
    (good : Truth D xs) (hp : Clean D prev) : ev D (sumEq xs prev ns) = false := by
  induction ns with
  | nil => exact ev_zero D
  | cons n ns ih =>
    rw [sumEq,ev_add,ih]
    simp only [Bool.xor_false]
    split
    · exact lookup_ok _ _ _ size good
    by_cases h : n-450 < prev.length
    · rw [List.getElem?_eq_getElem h]
      exact hp _ (List.getElem_mem ..)
    rw [List.getElem?_eq_none (by omega)]
    exact ev_zero _

end PlanarOrders
namespace PlanarOrders
def Distinct (D : Data) := ∀ h, h < 2 → ∀ a, a < 5 → ∀ b, b < 5 → a ≠ b → D.O h a ≠ D.O h b

structure Step where
  h : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  eqs : List ℕ

def Step.valid (s : Step) : Bool :=
  decide (s.h < 2 ∧ s.i < 5 ∧ s.j < 5 ∧ s.k < 5 ∧ s.i ≠ s.j ∧ s.j ≠ s.k ∧ s.i ≠ s.k)

def Step.left (s : Step) := rel s.h s.i s.j ^^^ rel s.h s.j s.k
def Step.right (s : Step) := rel s.h s.i s.j ^^^ rel s.h s.i s.k

theorem xor_match (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem Step.derive (D : Data) (dif : Distinct D) (s : Step)
    (valid : s.valid) (hp : ev D s.left = false) : ev D s.right = false := by
  obtain ⟨h,i,j,k,ij,jk,ik⟩ := of_decide_eq_true valid
  have h4 : s.h < 4 := by omega
  rw [Step.left,ev_add,xor_match,ev_rel D h4 i j (dif _ h _ i _ j ij),
    ev_rel D h4 j k (dif _ h _ j _ k jk)] at hp
  rw [Step.right,ev_add,xor_match,ev_rel D h4 i j (dif _ h _ i _ j ij),
    ev_rel D h4 i k (dif _ h _ i _ k ik)]
  simp only [decide_eq_decide] at hp ⊢
  omega

structure Proof where
  steps : List Step
  last : List ℕ

def check (xs : List Cell) (last : List ℕ) (prev : List ℕ) : List Step → Bool
  | [] => sumEq xs prev last == 1
  | s::rest => s.valid && (sumEq xs prev s.eqs == s.left) &&
      check xs last (s.right :: prev) rest

theorem check_ok (D : Data) (dif : Distinct D) (xs : List Cell) (last : List ℕ)
    (size : xs.length = 15) (good : Truth D xs) (prev : List ℕ) (hp : Clean D prev)
    (ss : List Step) (yes : check xs last prev ss) : False := by
  induction ss generalizing prev with
  | nil =>
    have e := sum_ok D xs prev last size good hp
    rw [eq_of_beq yes,ev_one] at e
    contradiction
  | cons s ss ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at yes
    have e := sum_ok D xs prev s.eqs size good hp
    rw [yes.1.2] at e
    apply ih _ _ yes.2
    intro a ha
    rcases List.mem_cons.mp ha with rfl|inprev
    · exact Step.derive D dif s yes.1.1 e
    exact hp _ inprev

end PlanarOrders
namespace PlanarOrders
abbrev F5 := Fin 5
def diag (i : F5) : Cell := ⟨i,i,i,i⟩
def base : List Cell := [diag 0,diag 1,diag 2,diag 3,diag 4]
def first : Cell := ⟨0,1,2,3⟩

def Disperse (x y : Cell) : Prop :=
  ((x.i = y.i ∧ (x.j = y.j ∨ x.k = y.k ∨ x.l = y.l) ∨
    x.j = y.j ∧ (x.k = y.k ∨ x.l = y.l) ∨ x.k = y.k ∧ x.l = y.l) → x = y)

def compat (x y : Cell) : Bool :=
  let a := x.i == y.i
  let b := x.j == y.j
  let c := x.k == y.k
  let d := x.l == y.l
  !(a && (b || c || d) || b && (c || d) || c && d) || (a && b && c && d)

theorem compat_ok {x y : Cell} (h : Disperse x y) : compat x y := by
  unfold Disperse at h
  cases x; cases y
  simp [compat] at *
  tauto

def separate (r t : Cell) : Bool :=
  r.j != t.j && r.k != t.k && r.l != t.l && !(r.i == r.j && t.i == t.j)

def usable (A : List Cell) (r : Cell) (xs : List Cell) : Bool :=
  xs.all (separate r) && A.all (compat r) &&
   (!A.any (fun t => t.i == r.i && t.j == r.j) ||
     (r.i != r.j && xs.all (fun z => !A.any (fun t => t.i == z.i && t.j == z.j))))

def opts (i : F5) : List Cell :=
  if i = 0 then [⟨0,0,0,0⟩,⟨0,1,2,3⟩,⟨0,1,2,4⟩,⟨0,1,3,2⟩,⟨0,1,3,4⟩,⟨0,1,4,2⟩,⟨0,1,4,3⟩,⟨0,2,1,3⟩,⟨0,2,1,4⟩,⟨0,2,3,1⟩,⟨0,2,3,4⟩,⟨0,2,4,1⟩,⟨0,2,4,3⟩,⟨0,3,1,2⟩,⟨0,3,1,4⟩,⟨0,3,2,1⟩,⟨0,3,2,4⟩,⟨0,3,4,1⟩,⟨0,3,4,2⟩,⟨0,4,1,2⟩,⟨0,4,1,3⟩,⟨0,4,2,1⟩,⟨0,4,2,3⟩,⟨0,4,3,1⟩,⟨0,4,3,2⟩] else
  if i = 1 then [⟨1,1,1,1⟩,⟨1,0,2,3⟩,⟨1,0,2,4⟩,⟨1,0,3,2⟩,⟨1,0,3,4⟩,⟨1,0,4,2⟩,⟨1,0,4,3⟩,⟨1,2,0,3⟩,⟨1,2,0,4⟩,⟨1,2,3,0⟩,⟨1,2,3,4⟩,⟨1,2,4,0⟩,⟨1,2,4,3⟩,⟨1,3,0,2⟩,⟨1,3,0,4⟩,⟨1,3,2,0⟩,⟨1,3,2,4⟩,⟨1,3,4,0⟩,⟨1,3,4,2⟩,⟨1,4,0,2⟩,⟨1,4,0,3⟩,⟨1,4,2,0⟩,⟨1,4,2,3⟩,⟨1,4,3,0⟩,⟨1,4,3,2⟩] else
  if i = 2 then [⟨2,2,2,2⟩,⟨2,0,1,3⟩,⟨2,0,1,4⟩,⟨2,0,3,1⟩,⟨2,0,3,4⟩,⟨2,0,4,1⟩,⟨2,0,4,3⟩,⟨2,1,0,3⟩,⟨2,1,0,4⟩,⟨2,1,3,0⟩,⟨2,1,3,4⟩,⟨2,1,4,0⟩,⟨2,1,4,3⟩,⟨2,3,0,1⟩,⟨2,3,0,4⟩,⟨2,3,1,0⟩,⟨2,3,1,4⟩,⟨2,3,4,0⟩,⟨2,3,4,1⟩,⟨2,4,0,1⟩,⟨2,4,0,3⟩,⟨2,4,1,0⟩,⟨2,4,1,3⟩,⟨2,4,3,0⟩,⟨2,4,3,1⟩] else
  if i = 3 then [⟨3,3,3,3⟩,⟨3,0,1,2⟩,⟨3,0,1,4⟩,⟨3,0,2,1⟩,⟨3,0,2,4⟩,⟨3,0,4,1⟩,⟨3,0,4,2⟩,⟨3,1,0,2⟩,⟨3,1,0,4⟩,⟨3,1,2,0⟩,⟨3,1,2,4⟩,⟨3,1,4,0⟩,⟨3,1,4,2⟩,⟨3,2,0,1⟩,⟨3,2,0,4⟩,⟨3,2,1,0⟩,⟨3,2,1,4⟩,⟨3,2,4,0⟩,⟨3,2,4,1⟩,⟨3,4,0,1⟩,⟨3,4,0,2⟩,⟨3,4,1,0⟩,⟨3,4,1,2⟩,⟨3,4,2,0⟩,⟨3,4,2,1⟩] else
  [⟨4,4,4,4⟩,⟨4,0,1,2⟩,⟨4,0,1,3⟩,⟨4,0,2,1⟩,⟨4,0,2,3⟩,⟨4,0,3,1⟩,⟨4,0,3,2⟩,⟨4,1,0,2⟩,⟨4,1,0,3⟩,⟨4,1,2,0⟩,⟨4,1,2,3⟩,⟨4,1,3,0⟩,⟨4,1,3,2⟩,⟨4,2,0,1⟩,⟨4,2,0,3⟩,⟨4,2,1,0⟩,⟨4,2,1,3⟩,⟨4,2,3,0⟩,⟨4,2,3,1⟩,⟨4,3,0,1⟩,⟨4,3,0,2⟩,⟨4,3,1,0⟩,⟨4,3,1,2⟩,⟨4,3,2,0⟩,⟨4,3,2,1⟩]

set_option maxHeartbeats 4000000 in
theorem opts_full : ∀ i j k l : F5, (∀ n : F5, compat ⟨i,j,k,l⟩ (diag n) = true) →
    (⟨i,j,k,l⟩ : Cell) ∈ opts i := by decide +kernel

def initOpts (A : List Cell) (i : F5) : List Cell :=
  if A.isEmpty && i == 0 then [first] else opts i

def make (A : List Cell) : List F5 → List (List Cell)
  | [] => [[]]
  | i::is => (make A is).flatMap fun xs =>
      ((initOpts A i).filter fun r => usable A r xs).map fun r => r::xs

def grow (A : List Cell) : List (List Cell) :=
  (make A [4,3,2,1,0]).map (fun B => base ++ A.reverse ++ B.reverse)

def allTables : List (List Cell) :=
  (make [] [4,3,2,1,0]).flatMap grow

end PlanarOrders
namespace PlanarOrders

structure Block (X : F5 → Cell) : Prop where
  pos : ∀ i, (X i).i = i
  diag : ∀ i n, Disperse (X i) (PlanarOrders.diag n)
  other : ∀ i j, i ≠ j → separate (X i) (X j)

def Shares (r : Cell) (A : List Cell) := ∃ t ∈ A, t.i = r.i ∧ t.j = r.j

structure Other (X : F5 → Cell) (A : List Cell) : Prop where
  start : A = [] → X 0 = first
  cross : ∀ i r, r ∈ A → Disperse (X i) r
  miss : ∀ i, Shares (X i) A → (X i).i ≠ (X i).j
  distinct : ∀ i j, Shares (X i) A → Shares (X j) A → i = j

theorem make_ok {X : F5 → Cell} {A : List Cell} (h : Block X) (o : Other X A)
    (is : List F5) (nd : is.Nodup) : is.map X ∈ make A is := by
  induction is with
  | nil => simp [make]
  | cons i is ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    refine List.mem_flatMap.mpr ⟨_,ih tail,List.mem_map.mpr ⟨X i,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
    · unfold initOpts
      split
      next e =>
        simp at e
        rw [e.2,o.start e.1]
        simp
      have sub (r : Cell) (pos : r.i = i)
          (one : ∀ n, Disperse r (diag n)) : r ∈ opts i := by
        cases r
        subst i
        exact opts_full _ _ _ _ (fun n => compat_ok (one n))
      exact sub _ (h.pos i) (h.diag i)
    unfold usable
    simp only [Bool.and_eq_true]
    refine ⟨⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr (fun r hr => compat_ok (o.cross i r hr))⟩,?_⟩
    · intro r hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      exact h.other i j (fun e => miss (e ▸ hj))
    have e (r : Cell) : A.any (fun t => t.i == r.i && t.j == r.j) = true ↔ Shares r A := by
      simp [Shares]
    by_cases b : Shares (X i) A
    · have p := o.miss _ b
      have q : (is.map X).all (fun z => !A.any (fun t => t.i == z.i && t.j == z.j)) = true := by
        apply List.all_eq_true.mpr
        intro z hz
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
        have ne : ¬ Shares (X j) A := fun y => miss ((o.distinct i j b y) ▸ hj)
        rw [Bool.eq_false_iff.mpr (mt (e _).mp ne)]; rfl
      simp [q,p]
    have b' : A.any (fun t => t.i == (X i).i && t.j == (X i).j) = false := by
      exact Bool.eq_false_iff.mpr (mt (e _).mp b)
    simp [b']

def idx : List F5 := [0,1,2,3,4]
def build (X Y : F5 → Cell) : List Cell := base ++ idx.map X ++ idx.map Y

theorem tables_ok (X Y : F5 → Cell) (h : Block X) (g : Block Y) (x : X 0 = first)
    (cross : ∀ i j, Disperse (Y i) (X j))
    (miss : ∀ i, (X i).j = (Y i).j → i ≠ (Y i).j)
    (single : ∀ i j, (X i).j = (Y i).j → (X j).j = (Y j).j → i = j) :
    build X Y ∈ allTables := by
  let A := idx.reverse.map X
  have left : Other X [] := by
    exact ⟨fun _ => x,by simp,by simp [Shares],by simp [Shares]⟩
  have same (i) (b : Shares (Y i) A) : (X i).j = (Y i).j := by
    obtain ⟨r,hr,e,er⟩ := b
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    rw [h.pos,g.pos] at e
    exact e ▸ er
  have right : Other Y A := by
    refine ⟨by simp [A,idx],?_,fun i b => by rw [g.pos];exact miss i (same _ b),
      fun i j a b => single i j (same _ a) (same _ b)⟩
    intro i r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact cross i j
  have nd : idx.reverse.Nodup := by decide
  refine List.mem_flatMap.mpr ⟨_,make_ok h left _ nd,List.mem_map.mpr ⟨_,make_ok g right _ nd,?_⟩⟩
  simp [idx,build]

end PlanarOrders
namespace PlanarOrders
open Finset
open scoped Classical

theorem rename (a b c d : F5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ p : Equiv.Perm F5, p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := by
  let S : Finset F5 := {a,b,c,d}
  have n : S.card = 4 := by simp [S,ab,ac,ad,bc,bd,cd]
  have has : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,n];decide)
  obtain ⟨e,he⟩ := has
  simp [S] at he
  obtain ⟨ea,eb,ec,ed⟩ := he
  let f : F5 → F5 := ![a,b,c,d,e]
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [f,F5]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),rfl,rfl,rfl,rfl⟩

theorem norm (s a c : Equiv.Perm F5)
    (few : ∀ i j, i = s i → j = s j → i = j)
    (dg : ∀ i n, Disperse ⟨i,s i,a i,c i⟩ (diag n)) :
    ∃ p : Equiv.Perm F5, p 1 = s (p 0) ∧ p 2 = a (p 0) ∧ p 3 = c (p 0) := by
  have ex : ∃ i, i ≠ s i := by
    by_contra! all
    exact (show (0 : F5) ≠ 1 by decide) (few 0 1 (all _) (all _))
  obtain ⟨i,ne⟩ := ex
  have avoid (n) : ¬ (i = n ∧ (s i = n ∨ a i = n ∨ c i = n) ∨
     s i = n ∧ (a i = n ∨ c i = n) ∨ a i = n ∧ c i = n) := by
    intro e
    have r := dg i n e
    exact ne ((congrArg Cell.i r).trans (congrArg Cell.j r).symm)
  obtain ⟨p,r,u,v,w⟩ := rename i (s i) (a i) (c i) ne
    (fun e => avoid i (.inl ⟨rfl,.inr (.inl e.symm)⟩))
    (fun e => avoid i (.inl ⟨rfl,.inr (.inr e.symm)⟩))
    (fun e => avoid (s i) (.inr (.inl ⟨rfl,.inl e.symm⟩)))
    (fun e => avoid (s i) (.inr (.inl ⟨rfl,.inr e.symm⟩)))
    (fun e => avoid (a i) (.inr (.inr ⟨rfl,e.symm⟩)))
  exact ⟨p,by rw [r,u],by rw [r,v],by rw [r,w]⟩

end PlanarOrders
namespace PlanarOrders


abbrev Pi5 := Equiv.Perm F5

structure Model where
  t : F5 → Rank
  u : F5 → Rank
  f : F5 → Rank
  g : F5 → Rank
  x : Rank
  y : Rank
  z : Rank
  w : Rank
  a : Rank
  b : Rank
  ti : Function.Injective t
  ui : Function.Injective u

def cap (i : ℕ) : F5 := ⟨i%5,by omega⟩
theorem cap_fin (i : F5) : cap i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def Model.data (M : Model) (p : Pi5) : Data where
  P h n :=
    let i := p (cap n)
    match h with
    | 0 => decide (M.f i < M.a)
    | 1 => decide (M.g i < M.b)
    | 2 => decide (M.t i < M.x)
    | 3 => decide (M.t i < M.y)
    | 4 => decide (M.u i < M.z)
    | _ => decide (M.u i < M.w)
  O h n :=
    let i := p (cap n)
    match h with
    | 0 => (M.t i).val
    | 1 => (M.u i).val
    | 2 => (M.f i).val
    | _ => (M.g i).val

theorem Model.dif (M : Model) (p : Pi5) : Distinct (M.data p) := by
  intro h hh i hi j hj ne e
  apply ne
  have d : p (cap i) = p (cap j) := by
    interval_cases h
    · exact M.ti (Fin.ext e)
    exact M.ui (Fin.ext e)
  have eq := congrArg Fin.val (p.injective d)
  simpa [cap,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using eq

def Model.sig (M : Model) (x z a : Rank) (f : F5 → Rank) (i j k I J K : F5) :=
  (M.u j < z ↔ ¬(M.t i < x ↔ f k < a)) ∧
  (k = K → i ≠ I → (M.u j < M.u J ↔ (M.t i < M.t I ↔ ¬ f k < a))) ∧
  (i = I → k ≠ K → (M.u j < M.u J ↔ (f k < f K ↔ ¬ M.t i < x)))

def Model.laws (M : Model) (r s : Cell) :=
  Disperse r s ∧ M.sig M.x M.z M.a M.f r.i r.j r.k s.i s.j s.k ∧
  M.sig M.y M.w M.b M.g r.i r.j r.l s.i s.j s.l

def Cell.move (p : Pi5) (r : Cell) : Cell := ⟨p r.i,p r.j,p r.k,p r.l⟩

theorem Disperse.move {r s : Cell} {p : Pi5} (h : Disperse (r.move p) (s.move p)) :
    Disperse r s := by
  cases r;cases s
  simpa [Disperse,Cell.move] using h

theorem Model.truth (M : Model) (p : Pi5) (r s : Cell) (laws : M.laws (r.move p) (s.move p))
    (h : ℕ) (hh : h < 2) : Accurate (M.data p) r s h := by
  have d := Disperse.move laws.1
  have first : r.v h = s.v h → r.i ≠ s.i → r.j ≠ s.j := by
    intro e i j
    apply i
    apply congrArg Cell.i
    apply d
    right;left
    refine ⟨j,?_⟩
    interval_cases h
    · exact .inl e
    exact .inr e
  have second : r.i = s.i → r.v h < s.v h → r.j ≠ s.j := by
    intro e lt j
    exact lt.ne (congrArg (fun x => Cell.v x h) (d (.inl ⟨e,.inl j⟩)))
  have inj : ∀ i j, i ≠ j → (M.u (p i)).val ≠ (M.u (p j)).val :=
    fun _ _ e n => e (p.injective (M.ui (Fin.ext n)))
  have inj' : ∀ i j, i ≠ j → (M.t (p i)).val ≠ (M.t (p j)).val :=
    fun _ _ e n => e (p.injective (M.ti (Fin.ext n)))
  have cases' := laws.2
  simp only [Cell.move,Model.sig,Ne,Equiv.apply_eq_iff_eq] at cases'
  unfold Accurate
  interval_cases h
  · simp only [Model.data,cap_fin,Cell.v,if_true,decide_eq_true_eq]
    exact ⟨cases'.1.1,fun e n => ⟨inj' _ _ n,inj _ _ (first e n),cases'.1.2.1 e n⟩,
      fun e n => ⟨inj _ _ (second e n),cases'.1.2.2 e n.ne⟩⟩
  simp only [Model.data,cap_fin,Cell.v,if_neg (by decide : ¬ (1 : ℕ) = 0),decide_eq_true_eq]
  exact ⟨cases'.2.1,fun e n => ⟨inj' _ _ n,inj _ _ (first e n),cases'.2.2.1 e n⟩,
    fun e n => ⟨inj _ _ (second e n),cases'.2.2.2 e n.ne⟩⟩

end PlanarOrders
namespace PlanarOrders

def row (s a c : Pi5) (i : F5) : Cell := ⟨i,s i,a i,c i⟩
def rot (p s a c : Pi5) (i : F5) : Cell := ⟨i,p.symm (s (p i)),p.symm (a (p i)),p.symm (c (p i))⟩

theorem moved (p s a c : Pi5) (i : F5) :
    (rot p s a c i).move p = row s a c (p i) := by
  simp [rot,row,Cell.move]

theorem rotated (p s a c : Pi5)
    (few : ∀ i j, i = s i → j = s j → i = j)
    (dg : ∀ i n, Disperse (row s a c i) (diag n)) : Block (rot p s a c) := by
  refine ⟨fun _ => rfl,fun i n => ?_,?_⟩
  · apply Disperse.move (p := p)
    rw [moved]
    exact dg _ _
  intro i j ne
  have cond (k : F5) : k = p.symm (s (p k)) ↔ p k = s (p k) := by
    rw [Equiv.eq_symm_apply]
  have both : ¬ (p i = s (p i) ∧ p j = s (p j)) :=
    fun h => ne (p.injective (few _ _ h.1 h.2))
  simp [separate,rot,ne,cond] <;> tauto

theorem arranged (M : Model) (s t a b c d : Pi5)
    (one : ∀ i j, i = s i → j = s j → i = j)
    (two : ∀ i j, s i = t i → s j = t j → i = j)
    (three : ∀ i j, t i = i → t j = j → i = j)
    (avoid : ∀ i, i = s i → i ≠ t i)
    (R : Cell → Prop) (rd : ∀ i, R (diag i)) (rx : ∀ i, R (row s a c i))
    (ry : ∀ i, R (row t b d i)) (law : ∀ r, R r → ∀ u, R u → M.laws r u) :
    ∃ D xs, Distinct D ∧ xs ∈ allTables ∧ xs.length = 15 ∧ Truth D xs := by
  have gx (i n) := (law _ (rx i) _ (rd n)).1
  have gy (i n) := (law _ (ry i) _ (rd n)).1
  obtain ⟨p,p1,p2,p3⟩ := norm s a c one gx
  let X := rot p s a c
  let Y := rot p t b d
  have hx := rotated p s a c one gx
  have hy := rotated p t b d (fun i j e f => three i j e.symm f.symm) gy
  have x0 : X 0 = first := by
    simp [first,X,rot,← p1,← p2,← p3]
  have cross (i j) : Disperse (Y i) (X j) := by
    apply Disperse.move (p := p)
    unfold X Y
    rw [moved,moved]
    exact (law _ (ry _) _ (rx _)).1
  have eq (i) : (X i).j = (Y i).j → s (p i) = t (p i) := fun e => p.symm.injective e
  have miss (i) (e : (X i).j = (Y i).j) : i ≠ (Y i).j := by
    intro u
    have e' : p i = t (p i) := (Equiv.eq_symm_apply p).mp u
    exact avoid _ (e'.trans (eq _ e).symm) e'
  have single (i j) (e : (X i).j = (Y i).j) (f : (X j).j = (Y j).j) : i = j :=
    p.injective (two _ _ (eq _ e) (eq _ f))
  have yes := tables_ok X Y hx hy x0 cross miss single
  have live (r : Cell) (hr : r ∈ build X Y) : R (r.move p) := by
    simp only [build,List.mem_append,List.mem_map] at hr
    rcases hr with (h|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
    · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> exact rd _
    · rw [show (X i).move p = row s a c (p i) from moved ..]
      exact rx _
    rw [show (Y i).move p = row t b d (p i) from moved ..]
    exact ry _
  exact ⟨_,_,M.dif p,yes,by simp [build,base,idx],fun r hr u hu h hh =>
    M.truth p r u (law _ (live _ hr) _ (live _ hu)) h hh⟩

end PlanarOrders
namespace PlanarOrders

def verify : List (List Cell) → List Proof → Bool
  | [], [] => true
  | xs::more, p::ps => check xs p.last [] p.steps && verify more ps
  | _,_ => false

theorem verified {D : Data} (dif : Distinct D) {xs : List Cell}
    (size : xs.length = 15) (good : Truth D xs) {tabs : List (List Cell)} {ps : List Proof}
    (yes : verify tabs ps) (mem : xs ∈ tabs) : False := by
  induction tabs generalizing ps with
  | nil => simp at mem
  | cons y ys ih =>
    cases ps with
    | nil => simp [verify] at yes
    | cons p ps =>
      simp only [verify,Bool.and_eq_true] at yes
      rcases List.mem_cons.mp mem with e|e
      · subst y
        exact check_ok D dif xs p.last size good [] (by simp [Clean]) _ yes.1
      exact ih yes.2 e

set_option maxHeartbeats 1500000 in
def cert0 : List Proof := [
⟨[],[1,10,11,17,33,43,57,73,74,84,113,150,176,204]⟩,
⟨[],[11,33,46,53,54,59,70,82,87,97,107,115,143,151,175,207]⟩,
⟨[],[0,10,25,32,42,46,53,57,65,70,75,143,183,204,209,232,237,265]⟩,
⟨[],[0,17,26,54,73,74,150,207,234,263]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[1,21,25,43,45,65,75,82,172,183,450]⟩,
⟨[⟨1,0,3,2,[17,23,110,200]⟩],[0,10,11,14,20,21,32,33,42,54,64,65,73,74,75,150,175,183,450]⟩,
⟨[⟨0,1,2,3,[46,54,87,207]⟩],[0,1,10,17,21,22,32,42,46,51,65,73,85,88,110,145,450]⟩,
⟨[⟨0,0,2,3,[17,20,25,64,74,86,110,150]⟩],[1,17,20,21,43,51,64,65,70,74,75,150,183,200,450]⟩,
⟨[⟨1,1,0,2,[20,51,64,70,74,150,200,231]⟩],[1,17,21,43,51,65,75,110,183,200,450]⟩,
⟨[],[0,10,26,32,42,43,46,70,75,85,110,175,183,207]⟩,
⟨[⟨1,0,3,2,[17,23,110,200]⟩],[0,10,17,20,23,32,42,45,46,57,64,73,74,89,110,150,200,238,450]⟩,
⟨[⟨0,0,3,1,[1,14,17,21,28,46,54,65,70,73,85,86,115,141]⟩],[0,10,14,17,20,23,32,42,43,54,64,73,74,75,85,150,175,183,450]⟩,
⟨[⟨1,0,3,2,[17,23,110,200]⟩],[0,10,14,17,20,23,32,42,46,57,64,70,74,86,110,150,200,237,450]⟩,
⟨[⟨1,0,3,2,[17,23,110,200]⟩],[1,11,14,17,20,26,33,43,52,59,64,70,74,87,96,106,115,142,150,182,450]⟩,
⟨[⟨0,0,2,3,[17,20,25,64,74,86,110,150]⟩],[0,20,32,42,46,64,70,73,84,89,110,113,144,173,200,232,450]⟩,
⟨[],[17,20,64,73,74,82,110,150,207,263]⟩,
⟨[],[1,11,17,20,26,33,43,54,64,73,74,140,150,175,178,231,236,264]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[10,11,20,21,33,45,51,64,65,70,75,82,84,87,114,140,179,183,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[0,1,10,11,14,20,29,32,33,42,43,45,52,54,64,74,87,96,106,115,140,150,172,182,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[1,21,25,43,45,65,75,82,172,183,450]⟩]

set_option maxHeartbeats 1500000 in
def cert1 : List Proof := [
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[0,10,11,17,25,26,32,33,42,51,52,53,58,73,87,96,97,106,107,114,143,151,182,204,450]⟩,
⟨[⟨0,0,2,3,[17,25,86,176]⟩],[0,1,14,17,21,32,42,43,45,58,65,73,74,75,84,150,183,209,450]⟩,
⟨[],[1,21,43,46,54,65,70,75,82,183,231,263]⟩,
⟨[⟨0,0,2,1,[14,22,73,201]⟩],[0,1,11,17,20,21,22,33,42,43,46,57,70,96,97,106,107,151,176,182,450]⟩,
⟨[⟨1,1,3,2,[46,50,113,173]⟩],[0,1,11,17,20,26,33,42,43,45,46,73,96,106,113,182,450]⟩,
⟨[⟨1,0,1,3,[0,14,20,42,50,81,96,106,182,201]⟩],[11,14,20,22,32,33,43,74,81,84,96,106,107,117,118,144,147,150,151,173,182,239,450]⟩,
⟨[⟨0,0,3,2,[14,21,26,81,97,107,115,151]⟩],[0,1,11,14,17,20,21,33,42,43,45,50,73,96,97,106,107,151,182,201,450]⟩,
⟨[⟨0,1,3,2,[45,57,114,204]⟩],[1,10,11,20,23,32,33,42,43,45,46,50,70,81,96,116,119,146,450]⟩,
⟨[],[0,10,20,21,25,42,46,57,70,74,84,96,97,106,107,141,144,150,151,179,182,237,238,265]⟩,
⟨[⟨1,1,3,2,[46,50,113,173]⟩],[10,20,21,32,46,50,53,65,75,87,96,97,106,107,113,114,141,151,173,178,182,183,450]⟩,
⟨[⟨0,0,3,1,[17,25,32,45,46,52,59,64,70,73,84,87,114,142]⟩],[1,10,11,17,32,33,43,50,52,53,59,64,65,73,74,75,87,114,142,150,183,204,450]⟩,
⟨[⟨1,1,3,2,[46,50,113,173]⟩],[0,10,21,28,32,42,45,46,53,57,65,73,75,86,97,107,114,141,151,183,450]⟩,
⟨[⟨1,1,3,2,[46,50,113,173]⟩],[0,1,11,17,20,26,33,42,43,45,46,73,96,106,113,182,450]⟩,
⟨[],[0,1,11,17,20,33,42,43,57,73,96,106,113,182,232,260]⟩,
⟨[⟨0,0,3,2,[14,26,115,175]⟩],[1,10,11,17,20,32,33,59,70,75,85,96,106,182,183,208,450]⟩,
⟨[],[0,17,20,25,28,42,73,81,86,96,106,114,140,176,182,204]⟩,
⟨[⟨0,0,1,2,[14,81,201,232]⟩],[22,73,81,232,450]⟩,
⟨[⟨0,0,1,2,[14,81,201,232]⟩],[22,73,81,232,450]⟩,
⟨[⟨0,0,2,1,[14,22,73,201]⟩],[0,1,11,17,21,22,32,33,42,43,46,57,70,74,84,97,107,150,151,176,450]⟩,
⟨[⟨0,0,2,1,[14,22,73,201]⟩],[0,1,11,14,20,21,29,33,42,43,46,54,57,70,73,86,96,97,106,107,115,140,151,175,182,201,450]⟩]

set_option maxHeartbeats 1500000 in
def cert2 : List Proof := [
⟨[],[20,21,32,46,70,74,81,84,96,97,106,107,113,140,150,151,178,182]⟩,
⟨[⟨0,0,1,2,[0,14,54,74,81,150,201,234]⟩],[21,54,73,81,97,107,115,151,201,264,450]⟩,
⟨[⟨1,0,1,2,[22,53,65,73,75,173,183,232]⟩],[0,22,32,42,46,74,84,113,150,173,450]⟩,
⟨[],[10,17,22,25,50,73,74,81,84,88,144,150,232,260]⟩,
⟨[],[46,53,65,70,75,81,113,176,183,260]⟩,
⟨[⟨0,0,3,2,[14,26,115,175]⟩],[0,10,11,14,17,23,32,42,43,50,73,75,82,85,107,117,118,147,151,183,450]⟩,
⟨[⟨0,1,3,2,[10,45,57,74,82,84,114,150]⟩],[0,10,14,32,42,45,46,70,114,237,450]⟩,
⟨[⟨0,1,3,2,[10,45,57,74,82,84,114,150]⟩],[0,10,14,32,42,45,46,70,114,237,450]⟩,
⟨[⟨0,1,3,2,[45,57,114,204]⟩],[0,10,14,32,42,45,46,70,114,237,450]⟩,
⟨[⟨0,1,2,3,[46,53,54,65,75,87,113,183]⟩],[0,1,10,11,17,22,32,33,42,43,53,54,65,70,75,110,113,173,183,231,450]⟩,
⟨[⟨0,0,2,3,[17,25,86,176]⟩],[0,17,22,25,32,42,46,51,53,65,70,74,75,84,89,110,113,144,150,176,183,231,450]⟩,
⟨[⟨0,1,2,3,[46,54,87,207]⟩],[0,10,14,17,29,32,42,45,54,73,110,178,207,231,450]⟩,
⟨[⟨0,1,2,3,[46,53,54,65,75,87,113,183]⟩],[0,10,14,17,29,32,42,45,53,54,65,73,75,110,113,178,183,231,450]⟩,
⟨[⟨0,2,4,3,[0,10,42,45,51,52,82,96,116,146,172,238]⟩],[1,11,14,23,32,33,43,51,54,70,82,87,106,116,119,146,182,238,450]⟩,
⟨[],[1,17,52,53,73,75,82,85,96,97,106,107,110,143,151,182,183,209]⟩,
⟨[],[0,10,11,23,26,32,42,46,51,70,107,110,117,119,147,151,231,263]⟩,
⟨[⟨1,1,3,4,[73,87,114,117,183,204,343,407]⟩,⟨1,0,1,4,[32,73,84,87,96,114,116,117,182,183,204,224,343,407,450]⟩],[0,1,10,11,16,33,42,43,44,52,53,56,59,64,65,73,84,97,101,142,183,207,225,407,450,451]⟩,
⟨[⟨0,0,1,2,[15,44,53,58,70,85,143,172,182,183,202,225,364,374]⟩,⟨0,0,2,4,[44,82,172,238,450]⟩],[32,47,55,70,82,87,96,114,116,119,146,179,182,207,224,374,450]⟩,
⟨[⟨1,0,3,4,[47,53,56,85,183,236,265,375]⟩,⟨1,1,3,4,[44,114,204,236,450]⟩],[0,1,10,11,16,32,33,42,43,52,55,64,75,85,96,101,116,142,182,183,203,209,224,233,450]⟩,
⟨[⟨1,1,0,2,[44,52,73,87,116,182,236,406]⟩,⟨1,1,0,4,[44,47,52,55,87,116,182,207,236,406,450]⟩],[0,10,15,32,42,53,56,70,85,106,116,143,182,183,202,208,225,262,450,451]⟩]

set_option maxHeartbeats 1500000 in
def cert3 : List Proof := [
⟨[⟨1,0,1,3,[16,84,101,115,150,234,264,300]⟩,⟨1,0,3,4,[27,101,115,237,450]⟩],[15,16,20,21,24,44,64,65,73,84,97,101,117,141,150,151,178,225,450]⟩,
⟨[⟨1,1,2,3,[15,23,53,70,75,172,203,375]⟩,⟨1,3,2,4,[20,44,64,74,82,170,450]⟩],[11,15,16,20,21,28,33,50,53,55,64,65,70,73,74,82,101,141,170,172,233,375,450,451]⟩,
⟨[⟨1,0,3,4,[70,86,115,116,150,175,310,406]⟩,⟨1,1,3,4,[1,15,27,85,97,101,117,151,175,225,450]⟩],[1,15,16,20,21,28,44,64,65,73,85,96,141,150,175,176,224,406,450]⟩,
⟨[⟨1,0,2,3,[16,22,101,107,117,173,333,343]⟩,⟨1,3,0,4,[101,107,110,117,173,200,333,343,450]⟩],[11,15,16,21,33,47,65,70,97,107,110,113,141,173,178,200,207,225,262,333,450]⟩,
⟨[⟨1,0,1,2,[15,70,86,117,151,237,267,301]⟩,⟨1,0,1,4,[15,16,24,86,117,151,176,237,267,301,450]⟩],[1,11,20,21,27,33,43,44,73,84,97,101,117,140,150,151,179,224,450,451]⟩,
⟨[⟨1,1,3,2,[16,22,52,101,106,173,202,406]⟩,⟨1,2,3,4,[21,47,97,107,113,171,450]⟩],[0,1,11,20,21,29,33,42,43,44,47,51,52,56,73,96,97,107,113,140,171,173,262,406,450,451]⟩,
⟨[⟨1,0,2,4,[86,101,115,151,171,176,365,375]⟩,⟨0,1,0,3,[15,16,20,24,29,44,73,84,140,150,151,171,201,224,365,375,450]⟩],[0,10,11,15,24,32,33,42,43,44,47,70,73,81,86,97,101,115,117,118,147,151,176,201,225,375,450]⟩,
⟨[⟨1,0,3,2,[15,23,70,74,172,202,332,364]⟩,⟨1,2,3,4,[15,73,81,233,450]⟩],[0,16,20,23,42,44,70,81,82,101,140,179,201,202,204,224,233,364,450,451]⟩,
⟨[⟨1,0,2,3,[44,50,73,74,170,201,234,300]⟩,⟨0,1,3,2,[24,33,47,70,74,75,84,85,88,145,150,170,203,264]⟩],[1,10,11,15,16,24,32,43,44,47,52,59,64,70,74,75,81,85,88,101,142,145,170,203,450,451]⟩,
⟨[⟨1,1,3,2,[44,50,73,75,171,201,301,365]⟩,⟨1,2,3,4,[44,70,82,230,450]⟩],[0,1,10,16,32,42,43,44,50,53,70,81,82,101,143,171,172,175,208,225,230,365,450,451]⟩,
⟨[⟨1,3,0,4,[47,51,106,113,116,173,300,310]⟩,⟨1,3,2,4,[51,106,110,116,200,261,300,310,450]⟩],[1,10,11,15,32,33,43,52,64,70,96,106,142,173,176,200,209,224,261,300,450,451]⟩,
⟨[⟨0,0,2,4,[15,27,32,101,106,107,116,117,119,146,151,171,202,238]⟩,⟨0,0,2,3,[27,101,179,237,450]⟩],[0,10,15,22,27,42,70,106,107,116,119,146,171,179,200,202,267,301,450,451]⟩,
⟨[⟨0,1,0,4,[0,10,22,32,42,133,141,176,208,260]⟩],[1,11,15,33,43,50,53,57,70,102,129,139,176,183,208,260,450]⟩,
⟨[⟨0,0,2,3,[10,20,32,42,49,57,70,96,102,116,208,236]⟩],[0,1,15,20,21,22,43,50,77,96,97,101,116,129,133,139,183,208,236,257,450]⟩,
⟨[⟨0,2,1,3,[0,10,22,32,42,45,50,86,102,237]⟩],[0,1,10,11,16,25,32,33,42,43,45,48,57,70,101,102,133,237,450]⟩,
⟨[⟨0,0,2,4,[19,25,88,178]⟩],[0,10,16,19,25,42,48,50,52,64,84,88,101,133,134,141,173,178,450]⟩,
⟨[⟨0,1,4,3,[10,20,32,48,51,52,70,96,106,136,172,231]⟩],[1,11,14,20,23,26,33,43,64,74,101,102,133,150,172,231,450]⟩,
⟨[⟨1,0,1,2,[0,10,11,14,32,42,48,70,101,107,110,117,133,151]⟩],[0,1,10,17,21,26,32,42,45,48,65,79,82,85,101,110,133,136,144,147,450]⟩,
⟨[⟨1,0,1,3,[1,11,33,43,44,51,58,101,110,133,200,233]⟩],[0,10,15,26,32,42,44,47,51,70,102,110,200,233,450]⟩,
⟨[⟨0,1,4,2,[44,58,145,205]⟩],[1,10,11,15,32,33,43,44,47,52,64,79,81,82,84,96,102,106,119,133,136,145,150,205,450]⟩]

set_option maxHeartbeats 1500000 in
def cert4 : List Proof := [
⟨[⟨0,0,1,2,[10,70,73,74,81,84,86,101,114,150,173,176]⟩],[0,1,11,17,22,32,33,42,43,49,50,74,81,84,86,114,132,150,173,176,450]⟩,
⟨[⟨0,1,4,3,[11,17,21,25,33,43,49,70,97,117,147,176]⟩],[10,17,21,25,74,81,84,97,107,113,132,150,151,176,450]⟩,
⟨[⟨1,2,1,3,[10,44,50,70,74,81,84,132,143,170,201,233]⟩],[1,10,11,16,22,25,33,43,44,50,59,70,73,74,84,101,132,170,450]⟩,
⟨[⟨0,1,4,3,[47,59,146,206]⟩],[0,10,11,16,32,33,42,44,47,53,65,73,75,88,97,108,110,113,117,132,135,146,151,206,450]⟩,
⟨[⟨1,0,4,2,[0,10,26,32,42,49,51,54,70,82,110,132,172,230]⟩],[11,15,21,23,33,65,73,75,82,101,110,172,203,230,450]⟩,
⟨[⟨0,0,3,4,[18,26,119,179]⟩],[0,1,11,15,18,20,33,42,43,49,64,70,74,87,101,104,119,128,137,140,143,148,179,182,450]⟩,
⟨[⟨0,0,3,2,[11,21,33,43,48,54,65,73,85,101,209,265]⟩],[0,1,16,20,21,23,42,51,64,65,70,74,85,104,128,132,138,182,209,265,450]⟩,
⟨[⟨0,3,0,4,[43,48,52,54,75,82,85,101,128,138,140,182,183,209]⟩],[0,1,10,16,21,23,32,42,48,51,65,73,82,85,97,107,132,137,450]⟩,
⟨[⟨0,2,4,3,[77,89,146,236]⟩],[15,49,52,54,57,64,70,74,77,89,96,108,112,146,192,208,233,256,450]⟩,
⟨[⟨0,1,0,4,[28,49,51,208]⟩],[23,28,54,77,89,134,140,208,233,264,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[10,12,20,21,26,32,52,54,64,65,74,79,82,97,107,110,134,151,175,225,450]⟩,
⟨[⟨0,2,4,3,[101,108,110,115,134,236]⟩],[12,32,45,51,54,64,70,74,79,87,96,108,115,116,146,175,192,236,450]⟩,
⟨[],[0,1,10,15,32,47,52,56,70,117,151,204,232,257]⟩,
⟨[⟨0,2,3,4,[1,11,26,33,43,47,48,54,65,85,87,101,136,142,206,233]⟩],[0,10,15,32,47,52,54,59,70,79,87,96,106,118,136,142,206,233,450]⟩,
⟨[⟨0,1,0,3,[26,47,51,206]⟩],[26,70,101,172,175,206,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[12,70,82,133,205,208,450]⟩,
⟨[⟨0,0,4,3,[0,10,19,21,27,32,45,54,64,86,97,106,115,116,117,136,151,176,192,214]⟩],[0,1,11,12,19,20,21,33,43,45,48,51,54,65,77,85,86,96,97,104,106,115,117,133,151,176,450]⟩,
⟨[],[1,19,77,88,107,144,171,178,257,264]⟩,
⟨[⟨0,0,1,4,[45,57,82,102,172,208]⟩,⟨1,0,3,1,[45,52,57,82,96,102,106,182]⟩,⟨1,0,3,4,[46,54,57,70,82,115,175,237,450]⟩],[13,46,52,53,65,75,96,97,102,106,115,118,143,172,182,193,208,264,267,269,450]⟩,
⟨[⟨1,0,3,4,[45,83,102,114,237,263]⟩,⟨0,0,3,4,[32,42,45,57,64,77,83,84,102,114,176,268]⟩],[32,42,45,52,57,58,64,75,84,96,97,102,106,114,142,176,179,182,204,225,237,267,450,451]⟩]

set_option maxHeartbeats 1500000 in
def cert5 : List Proof := [
⟨[⟨0,0,3,4,[26,77,102,118,236,263]⟩,⟨0,0,1,3,[13,43,52,65,96,106,142,182,193,208,235,263]⟩,⟨1,1,0,4,[14,25,53,59,65,77,102,193,208,225,236,263]⟩],[13,26,43,46,52,54,65,77,83,96,106,142,182,193,208,235,236,263,450,451]⟩,
⟨[⟨1,1,2,4,[57,77,83,102,204,237]⟩,⟨0,0,1,4,[0,10,22,32,42,45,58,64,77,84,102,204,237,263]⟩],[0,10,22,29,32,64,65,75,77,83,84,102,106,114,116,146,182,193,204,263,268,333,450,451]⟩,
⟨[⟨1,3,0,4,[13,27,46,113,173,260]⟩,⟨0,0,3,1,[10,13,20,32,42,77,86,101,118,173,207,269]⟩],[0,11,13,14,20,27,33,42,46,52,65,70,77,86,97,117,142,151,193,207,208,225,450,451]⟩,
⟨[⟨0,3,0,4,[13,25,50,70,178,260]⟩,⟨1,0,1,4,[10,13,20,25,50,64,70,84,88,144]⟩,⟨1,3,2,4,[10,20,25,32,42,70,83,102,205,263,450]⟩],[10,11,14,20,21,32,33,42,43,46,65,70,83,88,101,102,141,178,232,235,239,260,450]⟩,
⟨[⟨1,3,2,4,[13,51,70,82,205,231]⟩,⟨0,0,2,1,[0,10,13,25,32,45,51,52,77,89,238,264]⟩],[10,20,28,32,42,43,45,46,51,65,70,89,102,140,193,205,235,238,450,451]⟩,
⟨[⟨0,3,2,4,[45,70,88,114,204,231]⟩,⟨1,0,1,3,[32,42,45,46,64,70,84,102,204,231]⟩,⟨1,0,1,4,[14,51,102,113,173,204,231,232,450]⟩],[11,13,14,21,22,29,32,42,46,51,64,65,70,77,84,85,88,102,114,145,173,178,450]⟩,
⟨[⟨0,1,0,4,[14,28,50,101,175,260]⟩,⟨1,1,3,2,[10,20,32,46,70,96,101,102,106,175,182,260]⟩,⟨1,2,3,4,[10,20,32,57,96,101,102,106,115,176,182,237,450]⟩],[1,10,13,20,21,28,32,46,50,77,85,86,89,96,102,106,115,141,182,225,237,238,450]⟩,
⟨[⟨1,2,1,4,[27,46,50,101,173,207]⟩,⟨0,2,0,4,[11,14,21,27,33,45,46,97,117,141,207,232,260,343,450]⟩],[11,13,14,27,32,33,45,46,59,101,106,113,116,118,146,151,173,182,208,232,239,343,450,451]⟩,
⟨[⟨1,1,0,2,[0,10,14,32,42,46,64,77,81,84,102,114]⟩,⟨1,1,0,4,[21,27,70,81,86,97,101,102,107,114,171,207,450]⟩],[0,11,20,21,28,33,42,64,65,70,77,81,84,86,96,101,102,106,107,117,140,151,171,176,182,193,207,225,450]⟩,
⟨[⟨0,2,3,4,[11,14,107,117,147,171,175,236]⟩,⟨0,1,0,4,[11,13,21,26,33,65,88,101,178,193,225,236,450]⟩],[11,13,14,21,26,33,42,45,46,54,59,64,65,70,77,81,101,102,106,115,175,182,193,225,266,374,450]⟩,
⟨[⟨0,2,3,4,[26,46,101,113,236,268]⟩,⟨0,0,2,3,[1,11,26,33,46,53,58,102,110,209,231,236]⟩,⟨0,1,3,2,[14,101,113,236,450]⟩],[1,11,13,14,45,51,53,58,65,77,97,101,102,110,117,147,193,209,225,231,236,268,450]⟩,
⟨[⟨1,0,1,4,[25,45,51,70,172,205]⟩,⟨0,3,0,4,[13,14,28,45,52,96,106,110,172,182,205,231]⟩],[11,14,32,33,42,43,45,46,51,52,64,82,84,96,102,106,110,119,144,172,182,231,238,301,450,451]⟩,
⟨[⟨1,1,0,4,[14,26,77,115,175,261]⟩,⟨0,1,2,4,[1,14,29,45,85,88,97,107,115,171,175,178,225,236,450]⟩],[1,10,11,13,14,32,33,45,46,65,70,77,81,85,101,102,106,116,175,182,193,200,209,236,261,300,450]⟩,
⟨[⟨0,2,1,4,[13,46,58,82,172,207]⟩,⟨1,2,0,3,[0,10,13,14,32,46,52,70,172,207]⟩,⟨0,1,0,3,[13,32,46,101,106,107,116,117,119,146,151,171,182,207,450]⟩],[11,13,27,33,46,65,70,81,97,101,102,117,119,151,172,193,200,207,225,268,450]⟩,
⟨[⟨0,1,3,2,[77,83,102,204]⟩],[0,1,10,11,19,28,32,33,42,45,53,56,64,74,83,97,102,117,207,232,450]⟩,
⟨[⟨1,0,3,4,[1,19,21,70,81,86,97,102,114,117,179,207]⟩],[0,1,10,16,19,21,32,42,48,64,74,77,97,101,114,117,133,140,450]⟩,
⟨[⟨0,0,3,4,[18,26,119,179]⟩],[0,1,10,11,17,18,32,33,42,43,46,64,65,74,79,102,119,134,147,225,450]⟩,
⟨[⟨0,3,1,4,[46,133,147,268]⟩],[0,10,17,18,23,32,42,64,70,74,79,81,101,102,134,172,179,268,450]⟩,
⟨[⟨0,0,3,1,[47,101,115,146,236,269]⟩,⟨1,0,3,1,[15,85,97,115,146,175,225,236,257,269]⟩,⟨1,0,3,2,[70,87,88,115,134,146,175,297,450]⟩],[15,16,32,42,47,48,59,64,79,85,88,97,101,102,116,128,138,175,225,234,256,257,269,297,450]⟩,
⟨[⟨0,0,2,4,[15,79,83,114,204,237]⟩,⟨1,0,2,4,[43,53,65,83,114,133,204,225,237,293]⟩,⟨1,1,0,4,[0,10,16,27,32,42,48,64,83,84,114,204,237,293]⟩],[1,11,15,33,42,43,47,48,53,56,64,65,70,74,79,96,97,106,129,134,139,202,203,235,257,293,450,451]⟩]

set_option maxHeartbeats 1500000 in
def cert6 : List Proof := [
⟨[],[15,16,22,29,47,48,51,54,70,79,83,86,101,102,115,118,133,134,140,147]⟩,
⟨[⟨0,3,1,4,[47,51,82,133,172,205]⟩,⟨1,0,2,4,[33,43,51,65,79,82,85,145,172,205]⟩,⟨1,0,1,3,[11,16,21,24,51,65,70,79,85,101,145,172,450]⟩],[10,11,15,16,24,32,33,42,43,47,48,51,64,65,70,79,84,97,102,107,133,134,150,171,172,225,230,261,450,451]⟩,
⟨[⟨0,2,0,3,[15,29,50,101,173,290]⟩,⟨1,3,1,4,[1,11,29,33,47,50,53,113,173,290]⟩,⟨1,2,0,4,[1,21,43,48,50,53,65,79,134,142,173,225,450]⟩],[0,1,10,15,16,21,32,43,48,52,53,65,70,79,101,102,113,133,142,173,201,208,225,239,450]⟩,
⟨[],[15,16,23,28,47,48,50,55,70,79,82,87,101,102,114,119,133,134,141,146]⟩,
⟨[⟨0,1,4,2,[28,79,133,147,268,291]⟩,⟨0,0,2,4,[0,20,70,79,102,119,147,179,207,256,266,291]⟩,⟨0,2,4,3,[28,79,81,268,450]⟩],[0,10,32,42,48,64,70,74,86,96,102,110,119,133,134,176,179,207,266,268,450,451]⟩,
⟨[],[1,11,27,33,48,53,56,59,70,79,81,88,101,102,173,200]⟩,
⟨[⟨0,0,1,2,[51,70,82,231]⟩],[45,82,172,231,450]⟩,
⟨[⟨0,0,3,2,[14,19,27,28,115,175]⟩],[1,11,19,28,33,43,45,48,54,65,70,85,86,89,101,115,133,238,450]⟩,
⟨[],[0,10,18,32,42,64,102,106,113,128,141,148,173,201,224,246]⟩,
⟨[⟨0,0,3,4,[18,26,119,179]⟩],[0,10,15,18,23,32,47,51,52,58,70,96,106,110,136,142,147,207,450]⟩,
⟨[⟨0,1,4,2,[10,32,33,42,43,47,58,64,65,79,84,85,102,150]⟩],[0,11,15,21,24,42,52,64,70,81,82,84,85,96,106,119,133,136,150,225,450]⟩,
⟨[⟨0,0,2,1,[44,49,51,58,70,172]⟩],[10,18,23,24,32,33,42,49,58,64,84,85,101,110,129,139,150,179,183,225,450]⟩,
⟨[⟨0,0,3,4,[18,26,119,179]⟩],[23,44,58,110,119,133,147,179,200,233,450]⟩,
⟨[⟨1,1,4,2,[47,59,132,206]⟩],[0,10,16,42,48,52,54,64,74,79,82,87,96,101,115,116,135,143,450]⟩,
⟨[⟨0,0,3,2,[16,25,42,64,70,74,104,116,128,132,138,143,182,205,233,256]⟩],[0,1,10,11,16,25,32,33,42,47,53,54,64,74,87,97,104,206,233,267,450]⟩,
⟨[⟨1,2,0,4,[0,24,70,74,77,84,86,89,150,238]⟩],[0,1,11,20,24,33,46,57,65,74,75,77,96,104,116,135,175,193,214,238,450]⟩,
⟨[⟨0,0,3,1,[46,50,101,173]⟩],[0,1,10,11,18,32,33,42,46,49,64,65,74,75,77,101,104,113,132,141,173,193,450]⟩,
⟨[⟨0,0,2,1,[13,25,82,172]⟩],[10,13,14,25,28,70,74,84,108,119,150,179,450]⟩,
⟨[⟨1,2,3,4,[14,28,70,86,108,114,119,179]⟩],[20,21,28,74,77,86,97,101,107,140,150,171,176,224,450]⟩,
⟨[⟨0,2,4,3,[108,114,135,237]⟩],[1,13,21,70,81,86,97,117,135,140,179,200,450]⟩]

set_option maxHeartbeats 1500000 in
def cert7 : List Proof := [
⟨[⟨0,0,1,2,[25,70,172,205]⟩],[13,70,82,205,450]⟩,
⟨[],[10,20,21,32,42,44,65,75,88,97,101,110,129,135,149,204,257,301]⟩,
⟨[⟨0,0,2,1,[0,1,10,11,16,25,32,33,44,49,52,53,101,143]⟩],[1,21,32,42,51,53,58,64,65,70,75,77,84,114,132,193,450]⟩,
⟨[⟨0,3,2,4,[1,16,25,28,70,86,101,107,117,135,171,179]⟩],[1,11,21,33,49,65,70,75,77,81,101,107,117,119,132,140,171,176,179,193,450]⟩,
⟨[⟨1,0,1,2,[132,139,143,149,206,247,263,267]⟩,⟨1,0,2,4,[46,58,132,206,450]⟩],[0,1,10,11,18,32,33,46,52,65,87,96,104,107,129,137,139,179,193,225,256,263,267,268,450]⟩,
⟨[⟨1,0,3,4,[43,46,57,75,235,237,264,333]⟩,⟨1,1,3,4,[54,104,232,264,450]⟩],[25,42,45,46,52,54,57,64,65,70,75,104,106,132,193,234,256,264,293,333,450]⟩,
⟨[⟨1,1,0,3,[70,86,104,117,151,230,247,311]⟩,⟨1,1,4,3,[86,101,104,175,176,230,450]⟩],[0,1,10,18,32,42,46,64,70,84,101,107,141,175,176,207,247,311,450]⟩,
⟨[⟨1,0,3,4,[11,21,25,33,59,70,113,132,141,178,193,206]⟩,⟨1,0,4,1,[18,22,32,42,46,64,106,113,116,173,178,234]⟩],[10,13,20,25,32,45,54,59,64,70,74,79,87,88,101,104,110,128,132,138,173,202,450,451]⟩,
⟨[⟨0,2,4,3,[1,21,33,65,79,85,97,107,119,193]⟩,⟨0,0,4,2,[0,18,42,46,52,58,64,84,86,112,132,150,450]⟩],[1,10,13,27,32,33,42,51,58,64,65,70,83,84,85,86,101,104,107,117,132,150,151,179,193,232,450]⟩,
⟨[⟨1,0,1,2,[18,43,132,140,151,292,301,343]⟩,⟨1,0,4,2,[13,22,29,132,140,292,450]⟩],[1,11,13,18,21,33,42,43,51,64,70,74,97,107,118,128,132,137,138,140,202,231,292,301,450]⟩,
⟨[⟨1,0,1,2,[18,24,75,81,139,291,299,365]⟩,⟨1,2,0,3,[70,75,81,139,178,291,299,365,450]⟩],[10,20,32,42,59,64,70,74,79,81,88,104,129,132,139,225,265,365,450]⟩,
⟨[⟨0,0,2,3,[1,11,33,65,81,85,193,237]⟩,⟨1,0,3,2,[13,18,26,29,45,46,50,57,70,82,450]⟩],[13,18,26,29,45,46,50,53,57,65,81,85,97,107,132,193,204,209,450,451]⟩,
⟨[⟨1,0,2,4,[46,73,87,112,232,264]⟩,⟨0,0,2,4,[33,43,46,54,73,87,97,104,112,175,239,267]⟩],[0,10,32,33,43,46,53,54,59,65,73,74,75,87,96,97,106,143,175,178,183,192,207,234,264,267,450,451]⟩,
⟨[⟨0,0,1,4,[46,54,73,113,173,209]⟩,⟨1,0,2,1,[46,53,54,65,73,75,113,183]⟩,⟨0,1,3,2,[43,53,65,85,104,106,113,116,145,214,234,238,450]⟩],[12,43,52,64,73,75,85,86,89,96,104,113,116,142,145,173,183,192,209,214,450]⟩,
⟨[⟨0,0,2,4,[25,73,89,104,232,265]⟩,⟨1,0,3,1,[43,73,75,104,183,232,265,385]⟩,⟨1,1,2,4,[43,46,53,58,65,104,112,143,265,385,450]⟩],[0,10,17,25,26,32,57,58,70,74,84,89,104,144,192,206,209,237,450,451]⟩,
⟨[⟨1,1,3,4,[54,73,104,112,207,264]⟩,⟨0,0,1,4,[1,11,23,33,43,46,59,73,97,104,207,232,264,267]⟩],[1,11,23,28,33,73,75,85,87,96,97,104,106,112,145,183,192,207,232,239,267,332,450,451]⟩,
⟨[⟨0,2,1,3,[0,17,20,29,64,74,87,101,115,178,204,207]⟩,⟨0,0,3,1,[73,104,110,207,450]⟩],[0,11,12,17,21,29,33,45,65,73,74,75,84,101,110,141,150,183,450]⟩,
⟨[⟨1,3,2,4,[17,70,86,110,230,265]⟩,⟨0,1,3,4,[33,57,70,75,101,104,119,176,183,230,265,385]⟩],[0,10,11,17,21,25,32,45,57,58,65,70,73,74,86,96,116,141,176,179,192,214,265,385,450,451]⟩,
⟨[⟨0,1,0,4,[17,29,51,70,176,231]⟩,⟨1,1,2,3,[11,21,33,45,65,70,73,75,101,176,183,231]⟩,⟨1,3,0,4,[1,17,21,43,65,70,75,86,97,101,104,117,118,147,183,231,450]⟩],[1,11,33,43,45,73,86,97,101,106,115,116,117,147,176,214,234,269,450,451]⟩,
⟨[⟨1,3,1,4,[24,45,51,70,172,204]⟩,⟨0,3,0,4,[10,17,20,24,32,45,46,64,84,140,204,231,263,342,450]⟩],[10,12,17,24,32,33,45,46,58,70,75,82,85,89,145,150,172,183,209,263,268,342,450,451]⟩]

set_option maxHeartbeats 1500000 in
def cert8 : List Proof := [
⟨[⟨1,2,3,4,[12,50,101,113,206,260]⟩,⟨0,0,3,1,[1,11,12,26,33,46,50,53,104,118,237,269]⟩],[11,21,29,33,42,43,45,46,50,73,96,101,118,141,192,206,266,269,450,451]⟩,
⟨[⟨0,2,3,4,[46,87,101,119,207,260]⟩,⟨1,0,1,2,[33,43,45,46,73,97,101,207,260,267]⟩,⟨1,0,1,4,[17,50,73,82,172,207,260,263,450]⟩],[10,12,17,20,23,28,33,43,45,50,73,87,96,97,101,104,116,119,146,172,179,267,450]⟩,
⟨[⟨1,2,0,4,[12,24,45,82,172,231]⟩,⟨0,0,2,1,[11,12,21,33,43,70,89,104,115,172,204,238]⟩],[0,1,12,17,21,24,43,45,53,74,84,101,104,115,143,150,204,209,450,451]⟩,
⟨[⟨0,2,0,4,[12,26,51,101,179,231]⟩,⟨1,0,1,4,[11,12,21,26,51,97,101,117,119,147]⟩,⟨1,2,3,4,[11,21,26,33,43,73,101,112,206,232,450]⟩],[10,11,17,20,21,32,33,42,43,45,70,73,96,101,112,119,140,179,231,263,266,268,450]⟩,
⟨[⟨0,3,2,4,[25,45,70,82,239,265]⟩,⟨0,0,3,2,[0,10,25,32,45,52,59,73,81,208,260,265]⟩,⟨0,1,2,3,[17,70,82,265,450]⟩],[12,17,32,46,50,52,59,70,73,74,81,84,104,144,208,239,260,265,450]⟩,
⟨[⟨1,0,1,4,[26,46,50,101,173,206]⟩,⟨0,2,0,4,[12,17,29,46,53,65,75,81,173,183,206,260]⟩],[10,17,32,33,42,43,45,46,50,53,65,73,75,81,88,97,113,117,147,173,183,260,269,300,450,451]⟩,
⟨[⟨1,1,0,4,[17,25,86,104,176,230]⟩,⟨0,1,2,4,[0,12,17,73,74,84,86,96,116,144,176,201,265,310,450]⟩],[0,1,11,12,17,28,33,43,45,70,74,86,97,104,110,117,119,147,179,201,208,214,230,310,450,451]⟩,
⟨[⟨0,3,1,4,[12,45,59,113,173,204]⟩,⟨1,2,0,3,[1,11,12,17,33,45,53,101,173,204]⟩,⟨1,2,0,4,[24,73,101,110,173,201,204,230,450]⟩],[1,10,11,17,32,33,45,46,52,53,59,73,74,81,84,88,101,113,142,150,230,239,450]⟩,
⟨[⟨1,0,1,3,[133,138,142,148,205,214,232,234]⟩,⟨1,0,3,4,[45,59,133,205,450]⟩],[0,1,10,11,19,32,33,45,53,65,74,77,96,114,128,134,138,178,192,225,232,234,239,256,450]⟩,
⟨[⟨1,0,2,4,[42,45,54,106,237,264,266,332]⟩,⟨1,1,2,4,[57,77,237,263,450]⟩],[26,43,45,46,53,54,57,75,77,96,97,101,106,133,192,225,237,267,292,332,450]⟩,
⟨[⟨0,2,4,3,[0,20,32,64,74,88,96,108,116,192]⟩,⟨0,1,4,2,[11,21,33,53,65,115,133,225,450]⟩],[0,10,11,12,19,20,21,27,32,33,46,50,52,53,64,65,70,77,83,84,101,112,115,133,150,175,178,225,450]⟩,
⟨[⟨1,0,1,3,[19,42,133,141,150,293,300,342]⟩,⟨1,0,4,3,[12,23,28,133,141,293,450]⟩],[0,10,12,19,20,32,42,43,50,64,74,89,97,101,129,133,134,139,141,203,257,260,293,300,450]⟩,
⟨[⟨1,2,4,3,[84,86,101,115,150,176,214,310]⟩,⟨1,1,3,2,[21,77,97,107,115,171,450]⟩],[0,1,11,19,21,33,43,45,70,74,81,84,86,107,115,117,140,150,171,204,450,451]⟩,
⟨[⟨1,0,2,4,[10,20,26,32,58,82,101,133,140,179,192,205]⟩,⟨1,0,3,4,[1,12,23,26,33,43,85,97,101,107,171,225,450]⟩],[10,11,19,20,23,26,32,33,43,46,57,70,77,81,82,97,101,107,108,114,119,140,171,172,192,205,450]⟩,
⟨[⟨0,2,1,4,[0,10,32,52,54,64,74,208]⟩,⟨1,3,0,4,[1,11,25,33,43,97,117,231]⟩],[0,1,10,11,12,25,32,33,43,46,51,52,64,70,74,77,86,89,97,117,133,142,207,232,450,451]⟩,
⟨[⟨1,0,1,3,[19,27,106,110,138,290,298,396]⟩,⟨1,2,0,3,[101,106,110,138,179,290,298,396,450]⟩],[11,21,33,43,58,77,97,106,108,119,128,133,179,236,256,257,290,298,450,451]⟩,
⟨[⟨0,1,2,4,[58,133,205,238]⟩],[33,44,53,57,65,85,89,113,133,238,450]⟩,
⟨[⟨0,2,3,4,[0,10,12,23,32,52,64,77,84,89,108,133,142,205,233,238]⟩],[0,10,12,15,23,32,44,49,57,70,77,89,96,106,108,133,136,192,205,206,450]⟩,
⟨[⟨0,2,4,3,[79,87,136,264]⟩],[0,1,12,20,21,29,64,65,79,84,85,101,110,178,201,264,450]⟩,
⟨[⟨0,0,1,3,[26,101,173,206]⟩],[12,101,113,206,450]⟩]

set_option maxHeartbeats 1500000 in
def cert9 : List Proof := [
⟨[⟨0,1,0,3,[26,47,48,50,59,206]⟩],[0,1,10,11,15,32,33,50,52,53,59,70,142,206,450]⟩,
⟨[⟨1,2,0,4,[1,12,21,26,29,65,79,85,88,101,178,201]⟩],[0,10,12,15,26,29,32,48,64,79,84,87,88,96,101,104,106,133,175,178,192,201,450]⟩,
⟨[],[11,21,33,43,47,64,70,81,106,116,119,136,207,214]⟩,
⟨[⟨1,0,3,4,[0,12,20,51,64,70,106,116,214,231]⟩],[0,1,11,12,19,20,21,33,43,45,48,51,54,64,65,77,85,97,101,104,106,116,117,118,133,136,140,151,176,214,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[1,10,19,20,21,32,45,48,52,64,65,70,74,77,82,85,104,133,140,172,450]⟩,
⟨[⟨0,0,1,3,[26,101,173,206]⟩],[12,101,113,206,450]⟩,
⟨[⟨1,3,2,4,[17,29,79,87,88,101,115,178]⟩],[1,65,85,87,104,107,151,175,230,257,450]⟩,
⟨[],[0,16,27,44,83,84,150,207,224,263]⟩,
⟨[⟨0,3,2,4,[0,10,13,22,25,32,42,44,49,57,70,96,114,116,132,135,206,233]⟩],[1,11,13,16,22,33,44,53,57,58,65,75,89,101,108,114,132,135,206,233,450]⟩,
⟨[⟨0,0,2,1,[44,50,70,101,173,176]⟩],[10,20,21,32,42,49,57,81,97,101,107,113,132,171,173,176,450]⟩,
⟨[⟨0,0,4,2,[0,1,13,18,20,21,50,64,65,74,75,86,89,104]⟩],[0,1,10,13,18,20,21,32,42,46,49,50,57,64,65,74,75,77,84,96,115,116,132,150,175,214,450]⟩,
⟨[⟨0,0,3,1,[46,50,101,173]⟩],[13,101,113,132,206,209,450]⟩,
⟨[],[10,11,20,32,33,42,43,49,70,96,101,110,132,230,256,301]⟩,
⟨[⟨0,0,3,1,[46,50,101,173]⟩],[10,11,13,21,25,33,53,57,74,81,84,97,107,108,113,137,150,176,450]⟩,
⟨[⟨0,0,3,1,[10,20,28,46,84,86,101,114,179,224]⟩],[10,11,13,21,33,65,74,84,97,107,108,137,150,176,193,225,450]⟩,
⟨[⟨0,2,3,4,[104,137,145,238]⟩],[0,10,13,16,22,32,48,57,64,65,74,79,85,97,101,107,116,118,128,138,146,182,206,209,237,256,450]⟩,
⟨[⟨0,1,0,4,[29,48,50,209]⟩],[11,16,21,22,33,48,50,53,57,65,79,97,101,104,107,113,173,225,237,238,450]⟩,
⟨[],[1,11,19,33,43,73,75,82,97,129,140,149,172,200,215,257]⟩,
⟨[⟨0,0,2,4,[19,25,88,178]⟩],[1,11,16,19,22,33,44,50,53,59,65,75,81,101,135,143,144,204,450]⟩,
⟨[⟨0,1,4,3,[11,32,33,42,43,44,59,73,96,97,108,116,117,151]⟩],[1,10,16,20,27,43,53,65,75,88,97,101,110,113,116,117,132,135,151,256,450]⟩]

set_option maxHeartbeats 1500000 in
def cert10 : List Proof := [
⟨[⟨0,0,3,1,[47,48,50,59,101,173]⟩],[11,19,22,27,32,33,43,48,59,70,81,97,116,117,128,138,151,178,182,256,450]⟩,
⟨[⟨0,0,2,4,[19,25,88,178]⟩],[22,47,59,81,88,132,144,178,201,262,450]⟩,
⟨[⟨0,0,2,3,[17,18,24,29,86,176]⟩],[11,20,21,29,33,43,46,57,64,65,84,85,97,141,150,175,176,257,450]⟩,
⟨[⟨0,0,1,3,[50,101,113,260]⟩],[46,113,173,260,450]⟩,
⟨[⟨0,0,2,4,[19,25,88,178]⟩],[22,45,59,81,88,132,144,178,201,232,450]⟩,
⟨[⟨0,2,1,4,[45,132,144,239]⟩],[1,11,14,19,22,33,43,70,73,97,101,107,108,110,137,173,178,239,450]⟩,
⟨[⟨0,0,2,1,[44,70,86,145,238,265]⟩,⟨1,1,4,3,[32,58,84,114,128,132,145,148,182,224,238,265]⟩,⟨0,2,0,3,[33,43,49,58,65,70,85,86,97,101,107,114,238,294]⟩],[15,44,65,73,86,101,107,119,129,137,139,145,176,225,238,267,450,451]⟩,
⟨[⟨0,0,3,4,[16,87,108,112,207,264]⟩,⟨1,0,3,4,[42,52,87,96,112,132,207,256,264,292]⟩,⟨1,1,3,4,[42,49,52,55,56,73,96,132,207,236,256,264,450]⟩],[15,16,24,43,44,49,55,56,65,73,85,97,101,107,108,137,183,207,233,292,450,451]⟩,
⟨[⟨0,2,0,3,[16,28,51,70,172,291]⟩,⟨1,2,1,4,[0,10,28,32,44,51,52,82,172,291]⟩,⟨1,3,0,4,[0,20,42,49,51,52,96,108,137,143,172,256,450]⟩],[0,1,11,15,16,20,33,42,49,52,53,70,73,82,96,101,108,132,143,172,200,209,256,268,450]⟩,
⟨[],[15,16,22,29,44,49,51,56,70,73,87,88,101,108,113,114,132,137,140,145]⟩,
⟨[],[1,10,15,20,21,32,42,65,70,85,89,97,107,144]⟩,
⟨[⟨0,2,1,4,[44,50,113,132,173,206]⟩,⟨1,0,3,4,[32,42,50,96,108,113,116,146,173,206]⟩,⟨1,0,1,2,[10,15,20,27,50,70,96,101,108,116,146,173,450]⟩],[10,11,15,16,27,32,33,42,43,44,49,50,64,73,74,96,97,101,108,117,132,137,151,170,173,230,256,261,450,451]⟩,
⟨[⟨0,1,4,3,[29,108,132,144,239,290]⟩,⟨0,0,3,4,[1,21,73,85,88,101,108,144,178,204,225,290]⟩,⟨0,2,4,3,[29,108,110,239,450]⟩],[1,11,29,33,43,49,65,73,81,85,88,97,101,107,108,110,115,132,137,175,178,204,450]⟩,
⟨[],[0,10,24,32,49,52,55,58,70,73,101,108,110,119,172,201]⟩,
⟨[⟨0,1,2,3,[73,104,112,207]⟩],[87,104,207,232,450]⟩,
⟨[⟨1,0,2,4,[0,18,20,64,73,84,87,101,110,115,178,204]⟩],[0,11,15,18,20,21,29,33,43,49,64,65,70,84,85,97,104,107,115,132,450]⟩,
⟨[⟨1,0,4,2,[54,73,135,143,209,294]⟩,⟨0,0,1,3,[43,47,48,53,65,70,97,129,135,143,149,172,175,215,257,294,450]⟩],[0,10,12,32,52,64,70,73,74,85,89,96,101,104,106,115,118,129,136,149,175,215,233,294,450,451]⟩,
⟨[⟨1,1,2,4,[47,73,87,112,232,265]⟩,⟨0,0,1,4,[0,10,12,32,48,52,55,64,74,87,112,207,232,265]⟩],[0,10,12,19,32,64,65,73,74,85,87,104,106,112,116,136,183,207,232,296,332,353,450,451]⟩,
⟨[],[1,20,21,27,50,53,64,65,84,85,89,135,150,173,176,183]⟩,
⟨[⟨1,3,0,4,[19,25,88,135,178,231]⟩,⟨0,0,4,2,[10,20,25,48,59,64,84,136,141,231,269,295]⟩],[0,10,12,25,48,50,59,74,75,84,104,135,139,178,235,264,295,299,450,451]⟩]

set_option maxHeartbeats 1500000 in
def cert11 : List Proof := [
⟨[⟨1,0,3,1,[19,101,119,140,260,297]⟩,⟨0,1,0,2,[0,12,20,27,64,70,74,96,106,119,140,179,260,297]⟩],[0,10,12,20,21,27,32,48,64,73,74,96,97,101,106,117,128,136,148,151,192,208,297,300,450,451]⟩,
⟨[],[12,19,23,26,47,48,54,59,70,73,81,88,101,104,112,115,135,136,140,147]⟩,
⟨[⟨1,2,1,3,[26,47,51,101,173,206]⟩,⟨0,0,3,1,[0,20,51,52,104,113,136,147,173,192,237,261]⟩],[0,10,11,32,48,52,70,101,104,107,113,117,142,171,173,206,230,237,450,451]⟩,
⟨[],[12,19,25,28,47,48,51,56,70,73,82,87,101,104,110,119,135,136,143,144]⟩,
⟨[⟨0,2,4,3,[108,114,135,237]⟩],[26,43,44,47,55,58,65,75,85,89,97,101,117,129,149,183,206,209,215,237,450]⟩,
⟨[⟨0,0,1,3,[12,26,47,261]⟩],[26,47,51,206,450]⟩,
⟨[⟨0,0,2,3,[17,25,86,176]⟩],[1,25,101,107,108,114,117,119,151,237,450]⟩,
⟨[⟨1,3,0,4,[12,28,70,81,86,108,114,119,179,201]⟩],[10,12,17,20,25,32,44,64,70,73,84,86,96,101,106,108,114,136,140,179,192,201,450]⟩,
⟨[⟨0,2,1,4,[89,134,209,232]⟩],[32,52,58,64,73,84,86,114,134,209,450]⟩,
⟨[],[0,10,12,32,43,52,73,82,96,108,129,137,139,172,256,333]⟩,
⟨[⟨0,0,1,3,[0,1,10,12,27,32,46,52,107,117,134,145,151,176]⟩],[11,12,24,33,49,53,70,107,117,134,142,145,151,176,450]⟩,
⟨[⟨0,1,2,4,[32,52,58,64,73,84,86,114,134,209]⟩],[15,32,46,52,64,65,70,73,84,89,97,107,108,113,134,137,209,225,450]⟩,
⟨[⟨0,0,3,1,[46,50,101,173]⟩],[24,33,46,49,50,53,65,73,81,85,101,113,134,142,145,173,201,204,450]⟩,
⟨[⟨0,2,1,4,[89,134,209,232]⟩],[32,52,58,64,73,84,86,114,134,209,450]⟩,
⟨[⟨0,0,3,1,[46,50,101,173]⟩],[0,10,24,32,33,46,52,57,75,81,85,134,145,176,183,201,450]⟩,
⟨[⟨0,1,3,4,[102,135,136,143,144,208]⟩],[0,10,13,22,25,32,44,47,56,59,70,84,96,102,116,118,136,143,182,208,224,233,450]⟩,
⟨[⟨0,0,1,2,[13,25,44,230]⟩],[25,44,50,205,450]⟩,
⟨[],[1,11,13,33,42,53,65,79,102,113,128,134,138,173,225,332]⟩,
⟨[⟨0,1,3,4,[102,137,143,208]⟩],[13,32,48,52,53,65,79,85,96,97,102,107,116,118,134,137,143,172,193,208,450]⟩,
⟨[⟨0,0,1,2,[0,1,11,13,24,33,45,53,74,84,137,146,150,175]⟩],[10,13,27,32,48,52,74,84,101,137,143,146,150,175,450]⟩]

set_option maxHeartbeats 1500000 in
def cert12 : List Proof := [
⟨[⟨0,1,3,4,[102,137,143,208]⟩],[32,45,52,54,59,70,96,102,115,116,175,236,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[11,13,21,32,33,45,51,54,65,70,79,85,106,116,134,172,182,193,450]⟩,
⟨[⟨0,0,3,2,[14,26,115,175]⟩],[1,13,14,21,47,48,50,59,64,65,70,85,87,96,101,102,106,115,135,144,175,224,450]⟩,
⟨[⟨1,2,0,4,[13,29,79,87,88,101,110,115,178,200]⟩],[11,13,14,21,33,47,65,70,79,88,102,115,129,139,193,200,215,236,450]⟩,
⟨[⟨1,0,4,3,[57,102,136,142,208,297]⟩,⟨0,0,4,2,[0,10,18,49,77,86,89,106,136,148,208,246,297,298,450]⟩],[0,10,13,18,32,49,52,53,57,64,65,70,89,96,101,102,106,113,118,129,135,136,149,173,176,193,208,215,224,262,450]⟩,
⟨[⟨1,1,3,4,[44,53,75,83,102,114,129,139,193,207,235,236]⟩,⟨0,2,1,3,[1,11,13,22,33,49,53,56,97,114,204,236,257,292]⟩],[49,53,56,75,83,85,96,102,116,135,182,236,292,295,333,352,450,451]⟩,
⟨[⟨1,0,2,1,[18,70,88,141,231,294]⟩,⟨0,1,0,3,[1,13,21,24,65,75,88,97,101,141,178,231,257,294]⟩],[1,11,13,20,24,33,49,64,70,75,77,84,85,97,102,115,135,150,193,209,257,294,450,451]⟩,
⟨[],[13,18,22,25,44,49,57,58,70,77,83,86,101,102,110,119,135,136,141,144]⟩,
⟨[],[0,20,21,24,51,52,96,97,116,117,118,136,151,172,175,182]⟩,
⟨[⟨1,2,0,4,[18,26,119,136,179,260]⟩,⟨0,0,4,3,[11,21,26,49,58,97,117,135,140,238,260,296]⟩],[1,11,13,26,49,51,58,77,106,117,136,138,179,237,257,266,296,298,450,451]⟩,
⟨[⟨1,2,1,3,[25,44,50,70,172,205]⟩,⟨0,0,2,1,[1,21,50,53,77,82,135,144,172,193,230,264]⟩],[1,10,11,25,33,44,49,50,53,74,77,82,84,101,143,170,261,264,450,451]⟩,
⟨[],[13,18,26,29,44,49,50,55,70,77,81,88,101,102,113,114,135,136,142,147]⟩,
⟨[⟨0,1,3,4,[102,137,143,208]⟩],[32,45,52,54,59,70,96,102,115,116,175,236,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[10,13,16,20,21,24,32,45,48,52,53,64,65,74,79,82,85,97,110,117,134,143,151,193,450]⟩,
⟨[⟨0,0,2,3,[17,25,86,176]⟩],[17,70,86,265,450]⟩,
⟨[⟨0,1,3,4,[49,57,118,208]⟩],[0,17,20,22,29,44,49,57,64,73,96,106,118,136,140,176,201,224,450]⟩,
⟨[⟨0,1,3,4,[102,137,143,208]⟩],[32,45,52,54,59,70,96,102,115,116,175,236,450]⟩,
⟨[⟨0,0,2,1,[45,51,70,172]⟩],[10,16,24,32,45,48,51,52,70,74,82,84,101,137,143,146,150,175,450]⟩,
⟨[⟨0,0,2,3,[26,101,175,236]⟩],[1,14,21,23,51,65,85,87,101,236,450]⟩,
⟨[⟨0,0,4,2,[70,73,82,85,89,129,141,149,175,215]⟩],[20,28,64,70,73,74,82,89,150,172,200,238,450]⟩]

set_option maxHeartbeats 1500000 in
def cert13 : List Proof := [
⟨[⟨0,2,1,4,[89,134,209,232]⟩],[32,52,58,64,73,84,86,114,134,209,450]⟩,
⟨[⟨0,0,3,1,[46,50,101,173]⟩],[11,15,27,33,46,49,50,53,70,101,107,113,117,134,142,145,151,176,450]⟩]

def certs : List Proof := cert0 ++ cert1 ++ cert2 ++ cert3 ++ cert4 ++ cert5 ++ cert6 ++ cert7 ++ cert8 ++ cert9 ++ cert10 ++ cert11 ++ cert12 ++ cert13
set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem done : verify allTables certs = true := by decide +kernel

end PlanarOrders

open PlanarOrders

theorem OMA.excludeOrders : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro fail
  obtain ⟨T,U,F,G,x,y,z,w,A,B,_,_,ti,ui,s,t,a,b,c,d,h₁,h₂,h₃,no,rules⟩ := fail
  let M : Model := ⟨T,U,F,G,x,y,z,w,A,B,ti,ui⟩
  let R (r : Cell) : Prop :=
      (r.j = r.i ∧ r.k = r.i ∧ r.l = r.i) ∨
      (r.j = s r.i ∧ r.k = a r.i ∧ r.l = c r.i) ∨
      (r.j = t r.i ∧ r.k = b r.i ∧ r.l = d r.i)
  have step (r) (hr : R r) (q) (hq : R q) : M.laws r q := by
    obtain ⟨u,v,w⟩ := rules r.i r.j r.k r.l q.i q.j q.k q.l hr hq
    refine ⟨?_,v,w⟩
    intro e
    obtain ⟨f,g,h,k⟩ := u e
    cases r;cases q
    simp only at f g h k
    simp [f,g,h,k]
  obtain ⟨D,xs,dif,mem,size,good⟩ := arranged M s t a b c d h₁ h₂ h₃ no R
    (fun _ => .inl ⟨rfl,rfl,rfl⟩) (fun _ => .inr (.inl ⟨rfl,rfl,rfl⟩))
    (fun _ => .inr (.inr ⟨rfl,rfl,rfl⟩)) step
  exact verified dif size good done mem


theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.main OMA.resolveSides
    (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.main OMA.normalizeSides OMA.rankSides OMA.excludeOrders)
