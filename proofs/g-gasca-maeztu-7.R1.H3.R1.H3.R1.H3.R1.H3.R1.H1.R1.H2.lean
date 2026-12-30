import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# A second reused pair forces the diagonals

Four seven-node lines leave eleven points besides the target. Each of
the three remaining lines has at least three private points, by counting
in the three-by-five grid of either pair. Delete a line having three.
The residual four points have a linear interpolation deficiency of one.
At any corner the degree-six product of the retained lines vanishes to
second order. Comparing directional derivatives of separators transfers
a common factor through this corner, outside both pairs. Thus the other
two remaining lines contain all four corners. Repeating the count forces
four private points on each and shows they are disjoint six-node lines.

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

private theorem tangent (gc : IsGC 7 X) (px : p ∈ X) (rk : r ∈ K)
    (sv : SevenTrace X r) (zr : z ∈ r) (pr : p ∉ r)
    (avoid : ∀ T, At X p T → Disjoint T K) :
    ∃ (u : Equation) (A : Curve), proper u ∧ through u z ∧ lineSet X u ∉ K ∧
      valAt z A ≠ 0 ∧ Separates 7 X p (form u * A) := by
  obtain ⟨⟨k,g,rfl⟩,seven⟩ := sv
  obtain ⟨M,good,cov⟩ := gc.2 p px
  have cut := avoid _ (cover_as_sets gc px good cov)
  have om (i) : lineSet X (M i) ∉ K :=
    disjoint_left.mp cut (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have nom (j) : lineSet X (M j) ≠ lineSet X k := fun e => om j (e.symm ▸ rk)
  have hp : ¬ through k p := fun e => pr (mem_filter.mpr ⟨px,e⟩)
  obtain ⟨i,hi,hu⟩ := (simple_hits g seven hp good cov nom).2 z zr
  let A := ∏ j ∈ univ.erase i, form (M j)
  refine ⟨M i,A,good i,hi,om i,?_,?_⟩
  · unfold A
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj e
    exact (mem_erase.mp hj).1 (hu j ((form_through ..).mp e))
  · unfold A
    rw [mul_prod_erase _ (fun j => form (M j)) (mem_univ i)]
    exact sep_of_cover px M cov

theorem echo (gc : IsGC 7 X) (size : H.card = 6) (lines : ∀ m ∈ H, IsLine X m)
    (Yeq : Y = X \ H.biUnion id) (four : Y.card = 4)
    (rk : r ∈ K) (sv : SevenTrace X r) (rh : r ∈ H) (sh : s ∈ H)
    (ne : s ≠ r) (zr : z ∈ r) (zs : z ∈ s)
    (avoid : ∀ p ∈ Y, ¬ CanSep 1 Y p → ∀ T, At X p T → Disjoint T K) :
    ∃ m ∈ H \ K, z ∈ m := by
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
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := 1) (by omega)
  obtain ⟨u,A,g,hz,miss,nz,sep⟩ := tangent gc ((hy p).mp hp).1 rk sv zr (non p hp) (avoid p hp np)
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
    obtain ⟨v,B,_,vz,_,ns,sq⟩ := tangent gc ((hy q).mp hq).1 rk sv zr (non _ hq) (avoid q hq nq)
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
  exact ⟨lineSet X u,mem_sdiff.mpr ⟨el ▸ (f i).property,miss⟩,zu⟩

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

theorem Twin.four (h : Twin X x S R Q) : (corners S R Q).card = 4 := by
  unfold corners
  rw [cutUnion]
  have sep : (↑(S ∩ R) : Set Carrier).PairwiseDisjoint (fun m => m ∩ band S Q) := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun _ i j => disjoint_left.mp
      (h.left.paired.1.sep a ha b hb ne) (mem_inter.mp i).1 (mem_inter.mp j).1
  rw [card_biUnion sep,sum_congr rfl (fun m hm => h.two hm),sum_const,h.left.two]
  rfl

theorem Twin.upper (h : Twin X x S R Q) (us : u ∈ rest S R Q) :
    (u ∩ corners S R Q).card ≤ 2 := by
  obtain ⟨hr,_⟩ := rest_mem.mp us
  rw [← h.left.two]
  apply seats (h.left.cov.2.1 _ (mem_sdiff.mp hr).1) h.left.paired.1.lines
    (fun e => (mem_sdiff.mp hr).2 (mem_inter.mp e).2) inter_subset_left
  exact fun _ e => mem_biUnion.mp (mem_inter.mp (mem_inter.mp e).2).1

theorem Twin.budget (h : Twin X x S R Q) :
    ∑ m ∈ rest S R Q, (alone S m).card ≤ 11 := by
  have dj : (↑(rest S R Q) : Set Carrier).PairwiseDisjoint (alone S) := by
    intro m _ n hn ne
    apply disjoint_left.mpr
    intro p pm pn
    exact (mem_sdiff.mp pm).2 (mem_biUnion.mpr ⟨n,mem_erase.mpr
      ⟨ne.symm,(mem_sdiff.mp hn).1⟩,(mem_sdiff.mp pn).1⟩)
  rw [← card_biUnion dj]
  have inc : (rest S R Q).biUnion (alone S) ⊆
      (X \ (band S R ∪ band S Q)).erase x := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp hp
    obtain ⟨ml,ms⟩ := mem_sdiff.mp hm
    obtain ⟨inm,nm⟩ := mem_sdiff.mp pm
    refine mem_erase.mpr ⟨fun e => h.left.cov.avoid ml (e ▸ inm),mem_sdiff.mpr
      ⟨(h.left.cov.2.1 _ ml).sub inm,?_⟩⟩
    intro pu
    have step (k) (ks : k ∈ S) (kr : k ∈ R ∪ Q) (pk : p ∈ k) : False :=
      nm (mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨fun e => ms (e ▸ kr),ks⟩,pk⟩)
    rcases mem_union.mp pu with e|e
    · obtain ⟨k,hk,pk⟩ := mem_biUnion.mp e
      exact step _ (mem_inter.mp hk).1 (mem_union_left _ (mem_inter.mp hk).2) pk
    · obtain ⟨k,hk,pk⟩ := mem_biUnion.mp e
      exact step _ (mem_inter.mp hk).1 (mem_union_right _ (mem_inter.mp hk).2) pk
  have sub (F : Family) : band S F ⊆ X := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp hp
    exact (h.left.cov.2.1 _ (mem_inter.mp hm).1).sub pm
  have miss (F : Family) : x ∉ band S F := by
    intro e
    obtain ⟨m,hm,xm⟩ := mem_biUnion.mp e
    exact h.left.cov.avoid (mem_inter.mp hm).1 xm
  have xok : x ∈ X \ (band S R ∪ band S Q) :=
    mem_sdiff.mpr ⟨h.target,fun e => (mem_union.mp e).elim (miss _) (miss _)⟩
  have c := card_union_add_card_inter (band S R) (band S Q)
  rw [show (band S R ∩ band S Q).card = 4 from h.four,show (band S R).card = 14 from h.left.rigid.1,
    show (band S Q).card = 14 from h.right.rigid.1] at c
  apply (card_le_card inc).trans
  rw [card_erase_of_mem xok,card_sdiff_of_subset (union_subset (sub R) (sub Q)),h.gc.1]
  omega

theorem Twin.short (h : Twin X x S R Q) : ∃ m ∈ rest S R Q, (alone S m).card = 3 := by
  by_contra! no
  have low : ∑ _m ∈ rest S R Q, (4 : ℕ) ≤ ∑ m ∈ rest S R Q, (alone S m).card := by
    apply sum_le_sum
    intro m hm
    have d := (h.left.private_column (rest_mem.mp hm).1).1
    have n := no m hm
    omega
  rw [sum_const,h.rest_size] at low
  exact (show ¬ 12 ≤ 11 by decide) (low.trans h.budget)

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
variable {X : Carrier} {x y p z : Point} {r s u v w : Carrier} {S R Q T : Family}

theorem Twin.repeat_corner (h : Twin X x S R Q)
    (us : u ∈ rest S R Q) (small : (alone S u).card = 3)
    (zc : z ∈ corners S R Q) :
    ∃ m ∈ (rest S R Q).erase u, z ∈ m := by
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
  obtain ⟨m,hm,zm⟩ := echo h.gc cap (fun _ e => h.left.cov.2.1 _ (mem_of_mem_erase e))
    rfl four (mem_union_left _ rr) sv rs ss ne pr ps avoid
  obtain ⟨me,nm⟩ := mem_sdiff.mp hm
  obtain ⟨mu,ms⟩ := mem_erase.mp me
  have out : m ∉ R ∪ Q := by
    intro e
    rcases mem_union.mp e with e|e
    · exact nm (mem_union_left _ (mem_inter.mpr ⟨ms,e⟩))
    · exact nm (mem_union_right _ (mem_inter.mpr ⟨ms,e⟩))
  exact ⟨m,mem_erase.mpr ⟨mu,mem_sdiff.mpr ⟨ms,out⟩⟩,zm⟩

theorem Twin.diagonals (h : Twin X x S R Q)
    (us : u ∈ rest S R Q) (small : (alone S u).card = 3)
    (ne : v ≠ w) (eq : (rest S R Q).erase u = {v,w}) :
    (v ∩ corners S R Q).card = 2 ∧ (w ∩ corners S R Q).card = 2 ∧
    Disjoint (v ∩ corners S R Q) (w ∩ corners S R Q) := by
  have vs := mem_of_mem_erase (show v ∈ (rest S R Q).erase u by simp [eq])
  have ws := mem_of_mem_erase (show w ∈ (rest S R Q).erase u by simp [eq])
  have capv := h.upper vs
  have capw := h.upper ws
  let C := corners S R Q
  have sub : C ⊆ (v ∩ C) ∪ (w ∩ C) := by
    intro z hz
    obtain ⟨m,hm,zm⟩ := h.repeat_corner us small hz
    simp only [eq,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact mem_union_left _ (mem_inter.mpr ⟨zm,hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm,hz⟩)
  have low := card_le_card sub
  have four : C.card = 4 := h.four
  have add := card_union_add_card_inter (v ∩ C) (w ∩ C)
  change (v ∩ C).card ≤ 2 at capv
  change (w ∩ C).card ≤ 2 at capw
  change (v ∩ C).card = 2 ∧ (w ∩ C).card = 2 ∧ Disjoint (v ∩ C) (w ∩ C)
  exact ⟨by omega,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

theorem Twin.next (h : Twin X x S R Q) (us : u ∈ rest S R Q)
    (small : (alone S u).card = 3) (ne : v ≠ w) (eq : (rest S R Q).erase u = {v,w}) :
    4 ≤ (alone S v).card := by
  have vs := mem_of_mem_erase (show v ∈ (rest S R Q).erase u by simp [eq])
  have low := (h.left.private_column (rest_mem.mp vs).1).1
  by_contra! bound
  have eqv : (alone S v).card = 3 := by omega
  obtain ⟨vc,_,dis⟩ := h.diagonals us small ne eq
  have inc : v ∩ corners S R Q ⊆ v ∩ u := by
    intro z hz
    obtain ⟨zv,zc⟩ := mem_inter.mp hz
    obtain ⟨m,hm,zm⟩ := h.repeat_corner vs eqv zc
    obtain ⟨mv,ms⟩ := mem_erase.mp hm
    by_cases e : m = u
    · exact mem_inter.mpr ⟨zv,e ▸ zm⟩
    have em : m ∈ (rest S R Q).erase u := mem_erase.mpr ⟨e,ms⟩
    simp only [eq,mem_insert,mem_singleton] at em
    have mw := em.resolve_left mv
    exact (disjoint_left.mp dis hz (mem_inter.mpr ⟨mw ▸ zm,zc⟩)).elim
  have vu := (mem_erase.mp (show v ∈ (rest S R Q).erase u by simp [eq])).1
  have lim := (card_le_card inc).trans ((h.left.cov.2.1 _ (mem_sdiff.mp vs).1).overlap
    (h.left.cov.2.1 _ (mem_sdiff.mp us).1) vu)
  omega

theorem Twin.profile (h : Twin X x S R Q) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ rest S R Q = {u,v,w} ∧
      (alone S u).card = 3 ∧ (alone S v).card = 4 ∧ (alone S w).card = 4 ∧
      (v ∩ corners S R Q).card = 2 ∧ (w ∩ corners S R Q).card = 2 ∧
      Disjoint (v ∩ corners S R Q) (w ∩ corners S R Q) := by
  obtain ⟨u,us,small⟩ := h.short
  have two : ((rest S R Q).erase u).card = 2 := by rw [card_erase_of_mem us,h.rest_size]
  obtain ⟨v,w,ne,eq⟩ := card_eq_two.mp two
  have e' : (rest S R Q).erase u = {w,v} := by rw [eq];ext; simp;tauto
  have lv := h.next us small ne eq
  have lw := h.next us small ne.symm e'
  have vu := (mem_erase.mp (show v ∈ (rest S R Q).erase u by simp [eq])).1
  have wu := (mem_erase.mp (show w ∈ (rest S R Q).erase u by simp [eq])).1
  have all : rest S R Q = {u,v,w} := by rw [← eq,insert_erase us]
  have high := h.budget
  rw [all] at high
  simp [vu.symm,wu.symm,ne,small] at high
  exact ⟨u,v,w,vu.symm,wu.symm,ne,all,small,by omega,by omega,h.diagonals us small ne eq⟩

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

theorem Twin.split (h : Twin X x S R Q)
    (off : Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (vs : v ∈ rest S R Q) (two : (v ∩ corners S R Q).card = 2) :
    v \ (v ∩ corners S R Q) = alone S v := by
  obtain ⟨vr,vq⟩ := rest_mem.mp vs
  have ev := h.left.full_band vr inter_subset_left two
  have fv := h.right.full_band vq inter_subset_right two
  obtain ⟨sv,nr⟩ := mem_sdiff.mp vr
  ext p
  constructor
  · intro hp
    obtain ⟨pv,pc⟩ := mem_sdiff.mp hp
    have px := (h.left.cov.2.1 _ sv).sub pv
    refine mem_sdiff.mpr ⟨pv,?_⟩
    intro e
    obtain ⟨m,me,pm⟩ := mem_biUnion.mp e
    obtain ⟨ne,ms⟩ := mem_erase.mp me
    have a : p ∉ R.biUnion id := fun pr =>
      ne (h.left.rigid.2 _ pr (fun pb => pc (ev.symm ▸ mem_inter.mpr ⟨pv,pb⟩)) m ms v sv pm pv)
    have b : p ∉ Q.biUnion id := fun pq =>
      ne (h.right.rigid.2 _ pq (fun pb => pc (fv.symm ▸ mem_inter.mpr ⟨pv,pb⟩)) m ms v sv pm pv)
    exact disjoint_left.mp off (mem_sdiff.mpr ⟨px,a⟩) (mem_sdiff.mpr ⟨px,b⟩)
  intro hp
  obtain ⟨pv,pm⟩ := mem_sdiff.mp hp
  refine mem_sdiff.mpr ⟨pv,?_⟩
  intro e
  obtain ⟨m,hm,im⟩ := mem_biUnion.mp (mem_inter.mp (mem_inter.mp e).2).1
  obtain ⟨ms,mr⟩ := mem_inter.mp hm
  exact pm (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨fun eq => nr (eq ▸ mr),ms⟩,im⟩)

theorem Twin.shape (h : Twin X x S R Q)
    (off : Disjoint (X \ R.biUnion id) (X \ Q.biUnion id)) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ rest S R Q = {u,v,w} ∧
      (alone S u).card = 3 ∧ (alone S v).card = 4 ∧ (alone S w).card = 4 ∧
      (v ∩ corners S R Q).card = 2 ∧ (w ∩ corners S R Q).card = 2 ∧
      v.card = 6 ∧ w.card = 6 ∧ Disjoint v w := by
  obtain ⟨u,v,w,uv,uw,vw,all,au,av,aw,tv,tw,d⟩ := h.profile
  have vs : v ∈ rest S R Q := by simp [all]
  have ws : w ∈ rest S R Q := by simp [all]
  have ev := h.split off vs tv
  have ew := h.split off ws tw
  have cv := card_sdiff_of_subset (show v ∩ corners S R Q ⊆ v from inter_subset_left)
  have cw := card_sdiff_of_subset (show w ∩ corners S R Q ⊆ w from inter_subset_left)
  rw [ev,av,tv] at cv
  rw [ew,aw,tw] at cw
  refine ⟨u,v,w,uv,uw,vw,all,au,av,aw,tv,tw,by omega,by omega,disjoint_left.mpr ?_⟩
  intro p pv pw
  by_cases pc : p ∈ corners S R Q
  · exact disjoint_left.mp d (mem_inter.mpr ⟨pv,pc⟩) (mem_inter.mpr ⟨pw,pc⟩)
  have pa : p ∈ alone S v := by rw [← ev]; exact mem_sdiff.mpr ⟨pv,fun e => pc (mem_inter.mp e).2⟩
  exact (mem_sdiff.mp pa).2 (mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨vw.symm,(mem_sdiff.mp ws).1⟩,pw⟩)

end OMA.S_g_gasca_maeztu_7.Paired


open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro X gc line cap cover x hx S c full R Q hr hq d e k m hit
  have t : Twin X x S R Q := ⟨gc,hx,⟨cap,hr.1,hr.2.1,hr.2.2.1,c,k⟩,
    ⟨cap,hq.1,hq.2.1,hq.2.2.1,c,m⟩,hr.2.2.2,hq.2.2.2,d,hit⟩
  exact t.shape e
