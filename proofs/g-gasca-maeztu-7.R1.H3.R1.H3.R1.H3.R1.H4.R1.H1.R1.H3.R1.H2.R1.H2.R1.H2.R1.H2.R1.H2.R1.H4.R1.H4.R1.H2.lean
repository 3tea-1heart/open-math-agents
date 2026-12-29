import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# At least one seven-node carrier

In the absence of sevens the twenty carriers are sixes. Each carrier
selected in a core cover meets every other family in five nodes and
therefore contains three core points. It is selected by at most one
core point. This gives sixteen carrier uses in total.

A selected carrier meets all other carriers in the cover. Each missed
exterior six is charged to the carrier, giving at most two charges per
exterior six across all twelve covers. Combining the resulting bounds
with the numbers of users leaves only four exterior sixes and two
exterior fives. In this last case the same count requires six covers
using no carriers and exactly four exterior lines. Two such covers
cannot share the same four exterior lines by counting intersections
of the three short lines in each. A meeting pair of exterior sixes
leaves only five possibilities for the four lines.

The degree-seven statement was adapted by @thatoneguy006. Interpolation,
growth, user counts and carrier arguments adapt PR #386468, including
material from g-gasca-maeztu-7.R1.H3.R1.H1 and PR #354602 by @drdedge
in lefttosolve2/open-math-agents (Apache-2.0).
-/

section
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

theorem obtain_cover {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A) :
    ∃ S, IsCover A x S := by
  obtain ⟨L,good,cov⟩ := h.2 x hx
  exact ⟨_,cover_as_sets (L := L) h hx good cov⟩
def users (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :=
  A.filter fun y => l ∈ S y
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def restrictLine (m b : ℝ) : Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
def V (m b : ℝ) (R : Finset Point) (d : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)

theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩

theorem mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ} :
    p ∈ V m b R d ↔ ∃ f : Curve, f.totalDegree ≤ d ∧
      (∀ x ∈ R, valAt x f = 0) ∧ restrictLine m b f = p := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b : ℝ) (R : Finset Point) (d : ℕ) :
    Module.Finite ℝ (V m b R d) := by
  unfold V
  infer_instance
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def residualProduct (S : Point → Finset (Finset Point)) (l : Finset Point)
    (u : Finset Point → Equation) (y : Point) : Curve :=
  ∏ t ∈ (S y).erase l, form (u t)

theorem residual_separator {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point}
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    {y : Point} (hy : y ∈ users A S l) :
    (residualProduct S l u y).totalDegree ≤ 6 ∧ valAt y (residualProduct S l u y) ≠ 0 ∧
      ∀ x ∈ A, x ∉ l → x ≠ y → valAt x (residualProduct S l u y) = 0 := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  have hh := cov y ha
  unfold residualProduct
  refine ⟨?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := (S y).erase l) (fun t _ => form_degree (u t))
    simpa [card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k := (mem_erase.mp ht).2
    have a : y ∈ t := by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a : x ∈ (S y).biUnion id := by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp a
    change x ∈ t at hxt
    have neq : t ≠ l := fun e => hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2

theorem user_product {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (m b : ℝ)
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    {y : Point} (hy : y ∈ users A S l) :
    (∏ t ∈ (S y).erase l, restrictLine m b (form (u t))) ∈ V m b (A \ (l ∪ users A S l)) 6 := by
  obtain ⟨hf,_,z⟩ := residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
    exact z x xa (fun a => xn (mem_union_left _ a))
      (fun e => xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
open Polynomial

theorem linear_coprime_of_sep {P Q : ℝ[X]} (deg : P.natDegree = 1)
    (sep : ∀ r : ℝ, P.eval r = 0 → Q.eval r ≠ 0) : IsCoprime P Q := by
  have nz : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have d : P.degree = 1 := by rw [degree_eq_natDegree nz, deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩ := Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e : P.eval r = 0 := hr
  apply sep r e
  rw [eval_mul,e,zero_mul]

theorem common_dvd_prod_inter {α : Type*} [DecidableEq α]
    {B C : Finset α} {f : α → ℝ[X]}
    (co : ∀ u ∈ B, ∀ v ∈ C, u ≠ v → IsCoprime (f u) (f v))
    {g : ℝ[X]} (hB : g ∣ ∏ u ∈ B, f u) (hC : g ∣ ∏ u ∈ C, f u) :
    g ∣ ∏ u ∈ B ∩ C, f u := by
  have cop : IsCoprime (∏ u ∈ B, f u) (∏ v ∈ C \ (B ∩ C), f v) := by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc, hn⟩ := mem_sdiff.mp hv
    exact co u hu v hvc fun e => hn (mem_inter.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B ∩ C ⊆ C from inter_subset_right)]
  exact hC
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical

theorem transverse_forms {A : Finset Point} (T : Finset (Finset Point))
    (u : Finset Point → Equation) (good : ∀ t ∈ T, proper (u t))
    (trace : ∀ t ∈ T, t = lineSet A (u t)) :
    ∃ m b : ℝ, (∀ p ∈ A, p.2 ≠ m*p.1+b) ∧
      (∀ t ∈ T, (restrictLine m b (form (u t))).natDegree = 1) ∧
      (∀ t ∈ T, ∀ w ∈ T, t ≠ w → ∀ r : ℝ,
        (restrictLine m b (form (u t))).eval r = 0 →
        (restrictLine m b (form (u w))).eval r ≠ 0) := by
  let slopes := T.image fun t => -(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩ := slopes.exists_notMem
  have nz (t) (ht : t ∈ T) : (u t).1 + (u t).2.1*m ≠ 0 := by
    intro e
    by_cases c : (u t).2.1 = 0
    · exact (good t ht).elim (fun h => h (by simpa [c] using e)) (fun h => h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i : ↥(T ×ˢ T)) : Set ℝ :=
    {b | i.val.1 ≠ i.val.2 ∧ ∃ r : ℝ, through (u i.val.1) (r,m*r+b) ∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i : ↥(T ×ˢ T)) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht := (mem_product.mp i.property).1
    have hw := (mem_product.mp i.property).2
    by_contra bc
    have diff : (r,m*r+b) ≠ (s,m*s+c) := by
      simp only [Ne, Prod.mk.injEq]
      rintro ⟨rfl,e⟩
      exact bc (add_left_cancel e)
    apply ne
    refine (trace _ ht).trans (Eq.trans ?_ (trace _ hw).symm)
    unfold lineSet
    apply filter_congr
    intro z _
    exact ⟨through_of_shared (good _ ht) diff hr hs hr' hs',
      through_of_shared (good _ hw) diff hr' hs' hr hs⟩
  let pts := A.image fun p => p.2 - m*p.1
  obtain ⟨b,hb⟩ := (pts.finite_toSet.union (Set.finite_iUnion fin)).exists_notMem
  have val (t) : restrictLine m b (form (u t)) =
      C ((u t).1+(u t).2.1*m) * X + C ((u t).2.1*b+(u t).2.2) := by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r : ℝ) (h : (restrictLine m b (form (u t))).eval r = 0) :
      through (u t) (r,m*r+b) := by
    simp only [val,eval_add,eval_mul,eval_C,eval_X] at h
    unfold through
    dsimp
    linear_combination h
  refine ⟨m,b,?_,?_,?_⟩
  · intro p hp e
    exact hb (.inl (mem_image.mpr ⟨p,hp,by linarith⟩))
  · intro t ht
    rw [val,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (nz t ht), natDegree_X]
    · rw [natDegree_C_mul (nz t ht), natDegree_X,natDegree_C]; decide
  · intro t ht w hw ne r hr hr'
    exact hb (.inr (Set.mem_iUnion.mpr ⟨⟨(t,w),mem_product.mpr ⟨ht,hw⟩⟩,
      ne,r,root t r hr,root w r hr'⟩))
end
end OMA.S_g_gasca_maeztu_7
end

section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
noncomputable def timesX : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K X
abbrev Space (K : Type*) [Field K] := Submodule K K[X]
noncomputable def Up (V : Space K) := V ⊔ V.map timesX
noncomputable def Down (V : Space K) := V ⊓ V.comap timesX

theorem injX : Function.Injective (timesX (K := K)) := by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h

theorem map_dim (V : Space K) :
    finrank K (V.map timesX) = finrank K V :=
  (Submodule.equivMapOfInjective (timesX (K := K)) (injX (K := K)) V).finrank_eq.symm

theorem conservation (V : Space K) [FiniteDimensional K V] :
    finrank K (Up V) + finrank K (Down V) = 2 * finrank K V := by
  have h : (Down V).map timesX = V ⊓ V.map timesX := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq, map_dim, two_mul]

theorem ne_bot (V : Space K) (h : 0 < finrank K V) : V ≠ ⊥ := by
  intro eq
  subst V
  simp at h

theorem strict (V : Space K) (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d) : V < Up V := by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i : ℕ) : ∃ q ∈ V, q ≠ 0 ∧ i ≤ q.natDegree := by
    induction i with
    | zero => exact ⟨p,hp,hn,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨q,hq,nz,deg⟩ := ih
      refine ⟨X*q,incl ((show V.map timesX ≤ Up V from le_sup_right) (show timesX q ∈ V.map timesX from ⟨q,hq,rfl⟩)),
        mul_ne_zero X_ne_zero nz,?_⟩
      rw [natDegree_X_mul nz]
      exact Nat.succ_le_succ deg
  obtain ⟨q,hq,_,deg⟩ := aux (d+1)
  exact Nat.not_succ_le_self d (deg.trans (bound q hq))
instance finiteUp (V : Space K) [FiniteDimensional K V] : FiniteDimensional K (Up V) := by
  unfold Up
  infer_instance

theorem growth (V : Space K) [FiniteDimensional K V] (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d) :
    finrank K V + 1 ≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)

theorem equality (V : Space K) [FiniteDimensional K V] (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d)
    (small : finrank K (Up V) ≤ finrank K V + 1) :
    ∃ g : K[X], g ≠ 0 ∧ ∀ p ∈ V, g ∣ p ∧ p.natDegree + 1 ≤ g.natDegree + finrank K V := by
  by_cases one : finrank K V = 1
  · obtain ⟨g,hg,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
    have e : (K ∙ g) = V := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) ((finrank_span_singleton nz).trans one.symm)
    refine ⟨g,nz,?_⟩
    intro p hp
    rw [← e] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [one]
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_left _ _,Nat.add_le_add_right (natDegree_smul_le a g) _⟩
  have hd : Down V ≤ V := inf_le_left
  let _ : FiniteDimensional K (Down V) := Submodule.finiteDimensional_of_le hd
  have size : finrank K (Down V) + 1 = finrank K V := by
    have := conservation V
    have := growth V h bound
    omega
  have pos : 0 < finrank K (Down V) := by omega
  have bd : ∀ p ∈ Down V, p.natDegree ≤ d := fun p hp => bound p (hd hp)
  have le : Up (Down V) ≤ V := by
    refine sup_le hd ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have eq := Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) (size ▸ growth (Down V) pos bd))
  obtain ⟨g,gn,H⟩ := equality (Down V) pos bd (by rw [eq,size])
  refine ⟨g,gn,?_⟩
  intro p hp
  rw [←eq] at hp
  obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
  change g ∣ a + X*c ∧ (a + X*c).natDegree + 1 ≤ _
  refine ⟨dvd_add (H a ha).1 (dvd_mul_of_dvd_right (H c hc).1 _),?_⟩
  have d1 := (H a ha).2
  have d2 := (H c hc).2
  have := natDegree_add_le a (X*c)
  have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
  rw [natDegree_X] at hm
  omega
termination_by finrank K V
decreasing_by omega
end BinaryGrowth
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
def SliceData : Prop :=
  ∀ (m b : ℝ) (R : Finset Point), (∀ p ∈ R, p.2 ≠ m*p.1+b) →
    (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
    (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧
    (∀ i, finrank ℝ (V m b R (i+1)) + finrank ℝ (I R i) = finrank ℝ (I R (i+1))) ∧
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem mem_V_succ {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,e⟩ := mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩

theorem mul_X_mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : Polynomial.X * p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,rfl⟩ := mem_V.mp hp
  refine mem_V.mpr ⟨X 0 * f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]

theorem natDegree_mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : p.natDegree ≤ d := by
  obtain ⟨f,h,_,rfl⟩ := mem_V.mp hp
  let x : Fin 2 → Polynomial ℝ := ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
  have dx (i : Fin 2) : (x i).natDegree ≤ 1 := by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  change (aeval x f).natDegree ≤ d
  rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_apply,Polynomial.natDegree_C,zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree hi).trans h)
  apply sum_le_sum
  intro j _
  simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
private def axis (m b : ℝ) : Curve := X 1 - (C m * X 0 + C b)
private theorem axis_val (m b : ℝ) (p : Point) :
    valAt p (axis m b) = p.2 - (m*p.1 + b) := by
  simp [valAt,axis]
private theorem axis_ne (m b : ℝ) : axis m b ≠ 0 := by
  intro e
  have a := axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b : ℝ) : (axis m b).totalDegree = 1 := by
  have h : (axis m b).totalDegree ≤ 1 := by
    unfold axis
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e := (totalDegree_eq_zero_iff_eq_C (p := axis m b)).mp (by omega)
  have a := axis_val m b (0,b)
  have c := axis_val m b (0,b+1)
  rw [e] at a c
  simp [valAt] at a c
  linarith
private theorem restrict_axis (m b : ℝ) : restrictLine m b (axis m b) = 0 := by
  simp [restrictLine,axis]
private theorem axis_dvd (m b : ℝ) {f : Curve} (h : restrictLine m b f = 0) :
    axis m b ∣ f := by
  let g : Curve →ₐ[ℝ] Curve :=
    (Polynomial.aeval (R := ℝ) (X 0 : Curve)).comp (restrictLine m b)
  have d (p : Curve) : axis m b ∣ p - g p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq : g (C a) = C a := g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi : axis m b ∣ (X i : Curve) - g (X i) := by
        fin_cases i
        · simp [g,restrictLine]
        · have eg : g (X 1) = C m * X 0 + C b := by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b ∣ X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p * X i - g p * g (X i) = (p-g p)*X i + g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e : g f = 0 := by simp only [g, AlgHom.comp_apply,h,map_zero]
  simpa only [e,sub_zero] using d f
private def axisMul (m b : ℝ) (R : Finset Point) (d : ℕ) :
    ↥(I R d) →ₗ[ℝ] ↥(I R (d+1)) where
  toFun p := ⟨⟨axis m b * p.val.val, by
    rw [mem_restrictTotalDegree]
    have pd := (mem_restrictTotalDegree _ _ _).mp p.val.property
    exact (totalDegree_mul _ _).trans (by rw [axis_degree]; omega)⟩, by
      apply mem_I.mpr
      intro x hx
      change valAt x (axis m b * p.val.val) = 0
      rw [map_mul,mem_I.mp p.property x hx,mul_zero]⟩
  map_add' p q := Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p := Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
private def proj (m b : ℝ) (R : Finset Point) (d : ℕ) :
    ↥(I R d) →ₗ[ℝ] Polynomial ℝ :=
  ((restrictLine m b).toLinearMap.comp (DSpace d).subtype).comp (I R d).subtype
private theorem proj_range (m b : ℝ) (R : Finset Point) (d : ℕ) :
    LinearMap.range (proj m b R d) = V m b R d := by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    LinearMap.ker (proj m b R (d+1)) = LinearMap.range (axisMul m b R d) := by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val = 0 ↔ _
  constructor
  · intro h
    obtain ⟨g,e⟩ := axis_dvd m b h
    have dg : g.totalDegree ≤ d := by
      by_cases z : g = 0
      · simp [z]
      have t := (mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q : DSpace d := ⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz : q ∈ I R d := by
      apply mem_I.mpr
      intro x hx
      have a := mem_I.mp p.property x hx
      rw [e,map_mul,axis_val] at a
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (avoid x hx))
    exact ⟨⟨q,qz⟩,Subtype.ext (Subtype.ext e.symm)⟩
  · rintro ⟨q,rfl⟩
    change restrictLine m b (axis m b * q.val.val) = 0
    rw [map_mul,restrict_axis,zero_mul]
private theorem rank_restriction {E F G : Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module ℝ E] [Module ℝ F] [Module ℝ G] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] F) (g : G →ₗ[ℝ] E) (W : Submodule ℝ F)
    (inj : Function.Injective g) (hr : LinearMap.range f = W)
    (hk : LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E := by
  have t := f.finrank_range_add_finrank_ker
  rw [hr,hk,← (LinearEquiv.ofInjective g inj).finrank_eq] at t
  exact t
private theorem rank_restriction_real {E G : Type} [AddCommGroup E]
    [AddCommGroup G] [Module ℝ E] [Module ℝ G] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] Polynomial ℝ) (g : G →ₗ[ℝ] E) (W : Submodule ℝ (Polynomial ℝ))
    (inj : Function.Injective g) (hr : LinearMap.range f = W)
    (hk : LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E :=
  rank_restriction (F := Polynomial ℝ) f g W inj hr hk

theorem slice_dim (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    finrank ℝ (V m b R (d+1)) + finrank ℝ (I R d) = finrank ℝ (I R (d+1)) := by
  have inj : Function.Injective (axisMul m b R d) := by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x : ↥(I R (d+1)) => x.val.val) e)))
  have q := rank_restriction_real (E := ↥(I R (d+1))) (G := ↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q

theorem slice_zero (m b : ℝ) (R : Finset Point) :
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0) := by
  have inj : Function.Injective (proj m b R 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have d := (mem_restrictTotalDegree _ _ _).mp p.val.property
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    change restrictLine m b p.val.val = 0 at hp
    rw [e] at hp
    simp [restrictLine] at hp
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val = 0
    exact e.trans (by rw [hp,map_zero])
  rw [← proj_range,← (LinearEquiv.ofInjective (proj m b R 0) inj).finrank_eq]

theorem slice_sum (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    (∑ i ∈ range (d+1), finrank ℝ (V m b R i)) = finrank ℝ (I R d) := by
  induction d with
  | zero => simpa using slice_zero m b R
  | succ d ih =>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem all_slices : SliceData := by
  intro m b R avoid
  refine ⟨fun _ _ hp => natDegree_mem_V hp, ?_, fun d => slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp => mem_V_succ hp) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mul_X_mem_V hp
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

section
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
end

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
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem user_away_gen {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} {y : Point}
    (hy : y ∈ users A S l) : y ∉ l := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  intro h
  have a : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A : Finset Point) :
    ∃ u : Finset Point → Equation, ∀ t, IsLine A t → t = lineSet A (u t) := by
  have e : ∀ t, IsLine A t → ∃ v, t = lineSet A v := by
    intro t h
    obtain ⟨v,_,hv⟩ := h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card := by
  intro U R
  let ev := (samples U 6).comp (I R 6).subtype
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩ := hl
    have d : f.val.val.totalDegree ≤ 6 := (mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero : form v * f.val.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl : x ∈ l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul]
      by_cases xu : x ∈ U
      · have z' : valAt x f.val.val = 0 := congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr : x ∈ R := mem_sdiff.mpr ⟨hx,fun a => (mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr, mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur : Function.Surjective ev := by
    obtain ⟨u,line⟩ := equations_for_gen A
    have sep : ∀ y : ↥U, ∃ q : ↥(I R 6), ∀ x : ↥U, ev q x = if x = y then 1 else 0 := by
      intro y
      obtain ⟨d,nz,z⟩ := residual_separator cov line y.property
      let g : DSpace 6 := ⟨residualProduct S l u y.val, (mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem : g ∈ I R 6 := by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
        exact z x xa (fun a => xn (mem_union_left _ a))
          (fun e => xn (mem_union_right _ (e.symm ▸ y.property)))
      let t : ↥(I R 6) := ⟨g, mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t, ?_⟩
      intro x
      rw [map_smul, Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹ * valAt x.val g.val = _
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e : valAt x.val g.val = 0 := z _ (mem_filter.mp x.property).1
          (user_away_gen cov x.property) (fun a => ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y : ↥U, g y • q y, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq,smul_eq_mul]
    simp
  have e := (LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e

theorem user_ranks_general {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card := by
  intro U R
  refine ⟨user_rank_six_gen h cov hl, ?_⟩
  have sur : Function.Surjective (samples R 7) := by
    intro f
    let g : ↥A → ℝ := fun p => if hp : p.val ∈ R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩ := interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax := (mem_sdiff.mp x.property).1
    have z := congrFun hq (⟨x.val,ax⟩ : ↥A)
    change valAt x.val q.val = _
    simpa [g,x.property,samples] using z
  have dim := (samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub : l ∪ U ⊆ A := union_subset hl.sub (filter_subset _ _)
  have dis : Disjoint l U := disjoint_left.mpr (fun _ hl hu => user_away_gen cov hu hl)
  have a := card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c : R.card = (7+2)*(7+1)/2 - (l.card+U.card) := by
    unfold R
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical

theorem common_dvd_subfamily {α β : Type*} [DecidableEq β] (S : α → Finset β) (f : β → ℝ[X])
    {U : Finset α} (co : ∀ a ∈ U.biUnion S, ∀ b ∈ U.biUnion S, a ≠ b →
      IsCoprime (f a) (f b))
    {g : ℝ[X]} (dv : ∀ x ∈ U, g ∣ ∏ u ∈ S x, f u)
    (V : Finset α) (sub : V ⊆ U) (hne : V.Nonempty) :
    ∃ W : Finset β, (∀ x ∈ V, W ⊆ S x) ∧ g ∣ ∏ u ∈ W, f u := by
  induction V using Finset.induction_on with
  | empty => simp at hne
  | @insert x V _ ih =>
    have xu : x ∈ U := sub (mem_insert_self x V)
    have vu : V ⊆ U := (subset_insert x V).trans sub
    by_cases hv : V.Nonempty
    · obtain ⟨W,ws,wd⟩ := ih vu hv
      refine ⟨W ∩ S x, ?_, common_dvd_prod_inter ?_ wd (dv x xu)⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact inter_subset_right
        · exact inter_subset_left.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩ := hv
        exact co a (mem_biUnion.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mem_biUnion.mpr ⟨x,xu,hb⟩) ne
    · refine ⟨S x,?_,dv x xu⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact Subset.rfl
      · exact (hv ⟨y,h⟩).elim

theorem all_users_common {U : Finset Point} (hu : U.Nonempty)
    (S : Point → Finset (Finset Point)) {l : Finset Point} (hl : ∀ x ∈ U, l ∈ S x)
    (f : Finset Point → ℝ[X])
    (deg : ∀ u ∈ U.biUnion S, (f u).natDegree = 1)
    (sep : ∀ u ∈ U.biUnion S, ∀ v ∈ U.biUnion S, u ≠ v →
      ∀ r : ℝ, (f u).eval r = 0 → (f v).eval r ≠ 0)
    {g : ℝ[X]} (dv : ∀ x ∈ U, g ∣ ∏ u ∈ (S x).erase l, f u) :
    ∃ W : Finset (Finset Point), l ∈ W ∧ g.natDegree + 1 ≤ W.card ∧
      ∀ x ∈ U, W ⊆ S x := by
  let T (x : Point) := (S x).erase l
  have sub : U.biUnion T ⊆ U.biUnion S := by
    intro t ht
    obtain ⟨x,hx,tx⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co : ∀ a ∈ U.biUnion T, ∀ b ∈ U.biUnion T, a ≠ b → IsCoprime (f a) (f b) :=
    fun a ha b hb ne => linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩ := common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩ := hu
  have nl : l ∉ W := fun hw => notMem_erase _ _ (ws x hx hw)
  have d : ∀ u ∈ W, (f u).natDegree = 1 :=
    fun u h => deg u (sub (mem_biUnion.mpr ⟨x,hx,ws x hx h⟩))
  have nz : (∏ u ∈ W, f u) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u h
    exact ne_zero_of_natDegree_gt (show 0 < (f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d, sum_const, smul_eq_mul, mul_one]
  · intro y hy
    exact insert_subset (hl y hy) ((ws y hy).trans (erase_subset ..))
end
end OMA.S_g_gasca_maeztu_7
end

section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
def Excess (m u : ℕ) : Prop :=
  (m ≤ 6 ∧ 8 ≤ u) ∨ (m ≤ 5 ∧ 5 ≤ u) ∨ (m ≤ 4 ∧ 3 ≤ u) ∨ (m ≤ 3 ∧ 2 ≤ u)

theorem strong_sextic (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up : ∀ i, Up (V i) ≤ V (i+1))
    (many : Excess (finrank K (V 7)) (∑ i ∈ Finset.range 7, finrank K (V i)))
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    ∃ g : K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  unfold Excess at many
  have h0 : 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1 : 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2 : 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3 : 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4 : 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5 : 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6 : 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos : 0 < finrank K (V 6) := by
    by_contra! hn
    omega
  have last := h6 pos
  have upper : finrank K (V 6) ≤ 5 := by have := h6 pos; omega
  by_cases hi : finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1 := by
    omega
  have s : finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5 (by omega)
  have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
  have eq : Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical

theorem strong_users {A : Finset Point} (h : IsGC 7 A)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l)
    (excess : BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W : Finset (Finset Point), 9 ≤ W.card + l.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
  have non : U.Nonempty := card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩ := non
  have base (y) (hy : y ∈ U) : y ∈ A := (mem_filter.mp hy).1
  have xl (y) (hy : y ∈ U) : l ∈ S y := (mem_filter.mp hy).2
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht : IsLine A t) := (hu t ht).2
  have all (t) (ht : t ∈ U.biUnion S) : IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ (l ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy : y ∈ U) : (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 :=
    user_product cov m b line hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top : finrank ℝ (V m b R 7) = l.card := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many : BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i ∈ range 7, finrank ℝ (V m b R i)) := by
    rw [top,show (∑ i ∈ range 7, finrank ℝ (V m b R i)) = finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht : t ∈ (S x).erase l) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six : (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht : t ∈ (S x).erase l) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩ := BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g) (fun y hy => dvd _ (px y hy))
  exact ⟨W,by omega,lW,co⟩
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem maximal_users_general {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {D : Finset (Finset Point)} (size : D.card ≤ 7)
    (lines : ∀ l ∈ D, IsLine A l ∧ l.Nonempty)
    (rich : (A \ D.biUnion id).card = (7-D.card+2)*(7-D.card+1)/2)
    (x : Point) (hx : x ∈ A \ D.biUnion id) : D ⊆ S x := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have hs := cov x xa
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht : t ∈ D) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq hs.1).symm
  let L : Fin 7 → Equation := fun i => u (e i).val
  have ls (i : Fin 7) : (e i).val = lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht : t ∈ D) : ¬ through (u t) x := by
    intro m
    have hit : x ∈ t := by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i : Fin 7) : ¬ through (L i) x := by
    intro m
    have hit : x ∈ (e i).val := by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small : ((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2 := by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (7-D.card) _ small
  let B := ∏ t ∈ D, form (u t)
  have bn : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd : (B*T).totalDegree ≤ 7 := by
    have b : B.totalDegree ≤ D.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := D) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz : ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit : y ∈ D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd : (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz : ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit : y ∈ (S x).biUnion id := by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m : y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di : form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt : (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
end
end OMA.S_g_gasca_maeztu_7
end

section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
end BinaryGrowth
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem partner_degree {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)

theorem partner_product {D : Finset (Finset Point)} {u : Finset Point → Equation}
    (good : ∀ L ∈ D, proper (u L)) :
    (∏ L ∈ D, form (u L)).totalDegree = D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have g := good a (mem_insert_self ..)
    have gs : ∀ L ∈ s, proper (u L) := fun L hl => good L (mem_insert_of_mem hl)
    have nz : (∏ L ∈ s, form (u L)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun L hl => form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {x : Point}
  {F : Finset (Finset Point)} {l : Finset Point}

theorem six_union_capacity (h : IsGC 7 A) (size : F.card = 6)
    (lines : ∀ k ∈ F, IsLine A k) : (F.biUnion id).card ≤ 33 := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e : F.biUnion id = F.biUnion (fun t => lineSet A (u t)) := by
    ext p
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2 ▸ hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2.symm ▸ hp⟩
  have a := union_capacity h F u (fun t ht => (hu t (lines t ht)).1) (by omega)
  rw [← e,size] at a
  norm_num at a
  omega

theorem IsCover.erase_bound (h : IsGC 7 A) (hx : x ∈ A) (hs : IsCover A x F)
    (hl : l ∈ F) :
    ((F.erase l).biUnion id).card ≤ 33 ∧ 35 ≤ l.card + ((F.erase l).biUnion id).card := by
  have e : F.biUnion id = l ∪ (F.erase l).biUnion id := by
    conv_lhs => rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b := card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,card_erase_of_mem hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [card_erase_of_mem hl,hs.1])
    (fun k hk => hs.2.1 k (mem_erase.mp hk).2),b⟩

theorem IsCover.line_lower (h : IsGC 7 A) (hx : x ∈ A) (hs : IsCover A x F)
    (hl : l ∈ F) : 2 ≤ l.card := by
  obtain ⟨u,v⟩ := IsCover.erase_bound h hx hs hl
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)

theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)

end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)

abbrev lp (u : Finset Point → Equation) (T : Finset (Finset Point)) : Curve := ∏ t ∈ T, form (u t)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}

theorem Eqs.mem (hu : Eqs A u) {t : Finset Point} (ht : IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]

theorem Eqs.zero (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp

theorem Eqs.same (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
    (d : form (u L) ∣ form (u M)) : L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])

theorem Eqs.dvd (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
    (d : form (u L) ∣ lp u T) : L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht

structure Quartic (A : Finset Point) (S : Point → Finset (Finset Point)) (L : Finset Point)
    (F : Curve) : Prop where
  nz : F ≠ 0
  deg : F.totalDegree = 4
  zero : ∀ p ∈ A, p ∉ L → p ∉ users A S L → valAt p F = 0
variable (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u)
include h c cov
omit h c cov in

theorem Quartic.off {F : Curve} (q : Quartic A S L F) (hu : Eqs A u) (hl : IsLine A L) :
    ∀ p ∈ A, p ∉ users A S L → valAt p (form (u L) * F) = 0 := by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a => q.zero p hp a no
include hu
omit h c in
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Aligned (x y z : Point) : Prop :=
  (y.1-x.1)*(z.2-x.2) = (y.2-x.2)*(z.1-x.1)

theorem Aligned.symm {x y z : Point} (h : Aligned x y z) : Aligned x z y := by
  unfold Aligned at *; linarith

theorem Aligned.trans {x y z w : Point} (ne : y ≠ x) (h : Aligned x y z) (g : Aligned x y w) :
    Aligned x z w := by
  unfold Aligned at *
  by_cases a : y.1 - x.1 = 0
  · have b : y.2 - x.2 ≠ 0 := fun b => ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z : Point) : Equation := (y.2-z.2, z.1-y.1, y.1*z.2-z.1*y.2)

theorem join_proper {y z : Point} (ne : y ≠ z) : proper (join y z) := by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))

theorem join_left (y z : Point) : through (join y z) y := by unfold through join; ring

theorem join_right (y z : Point) : through (join y z) z := by unfold through join; ring

theorem join_through {x y z : Point} : through (join y z) x ↔ Aligned x y z := by
  unfold through join Aligned
  constructor <;> intro h <;> linarith

theorem pairing_separator (x : Point) : ∀ (d : ℕ) (E : Finset Point), x ∉ E → E.card ≤ 2*d →
    (∀ y ∈ E, (E.filter (Aligned x y)).card ≤ d) →
    ∃ G : Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
  intro d
  induction d with
  | zero =>
    intro E _ c _
    have : E = ∅ := card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,by simp,by simp,by simp⟩
  | succ d ih =>
    intro E xE c g
    rcases E.eq_empty_or_nonempty with rfl | non
    · exact ⟨1,by simp,by simp,by simp⟩
    have ref (y : Point) : Aligned x y y := by unfold Aligned; ring
    have ext (P : Curve) (E' : Finset Point) (dp : P.totalDegree ≤ 1) (xp : valAt x P ≠ 0)
        (sub : E' ⊆ E) (rest : ∀ y ∈ E, y ∉ E' → valAt y P = 0) (c' : E'.card ≤ 2*d)
        (g' : ∀ y ∈ E', (E'.filter (Aligned x y)).card ≤ d) :
        ∃ G : Curve, G.totalDegree ≤ d+1 ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
      obtain ⟨G,dg,xg,zg⟩ := ih E' (fun h => xE (sub h)) c' g'
      refine ⟨P*G,(totalDegree_mul ..).trans (by omega),by rw [map_mul]; exact mul_ne_zero xp xg,?_⟩
      intro y hy
      rw [map_mul]
      by_cases m : y ∈ E'
      · rw [zg y m,mul_zero]
      · rw [rest y hy m,zero_mul]
    obtain ⟨y,hy,my⟩ := exists_max_image E (fun y => (E.filter (Aligned x y)).card) non
    have yx : y ≠ x := fun e => xE (e ▸ hy)
    by_cases all : ∀ z ∈ E, Aligned x y z
    · have eq : E.filter (Aligned x y) = E := filter_true_of_mem all
      have b := g y hy
      rw [eq] at b
      obtain ⟨P,dp,zp,xp⟩ := line_separates_two yx
      have k : (E.erase y).card ≤ d := by rw [card_erase_of_mem hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _ => (card_le_card (filter_subset ..)).trans k)
      intro w hw nw
      have : w = y := by by_contra q; exact nw (mem_erase.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩ := all
    obtain ⟨z,hz,mz⟩ := exists_max_image (E.filter fun z => ¬ Aligned x y z)
      (fun y => (E.filter (Aligned x y)).card) ⟨z₀,mem_filter.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩ := mem_filter.mp hz
    have yz : y ≠ z := fun e => nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e => nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q : w = y
      · exact q ▸ join_left y z
      · have : w = z := by by_contra r; exact nw (mem_erase.mpr ⟨r,mem_erase.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,zE⟩),card_erase_of_mem hy]; omega
    intro w hw
    have wE : w ∈ E := mem_of_mem_erase (mem_of_mem_erase hw)
    have mono : ((E.erase y).erase z).filter (Aligned x w) ⊆ E.filter (Aligned x w) :=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v : Point) (hv : v ∈ E) (a : Aligned x w v)
        (out : v ∉ (E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card ≤ d := by
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e => by
        have m : v ∈ E.filter (Aligned x w) := mem_filter.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mem_filter.mp m).1⟩)
      have := g w wE
      omega
    by_cases a : Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b : Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q : Point} (n : ¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)) := by
      refine disjoint_left.mpr fun v hv hv' => n ?_
      have a1 := (mem_filter.mp hv).2
      have a2 := (mem_filter.mp hv').2
      exact Aligned.trans (fun e => xE (e ▸ (mem_filter.mp hv).1)) a1.symm a2.symm
    have three := card_le_card (union_subset (union_subset
      (filter_subset (Aligned x w) E) (filter_subset (Aligned x y) E)) (filter_subset (Aligned x z) E))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      card_union_of_disjoint (dis a)] at three
    have h1 := my w wE
    have h2 := mz w (mem_filter.mpr ⟨wE,fun e => a e.symm⟩)
    have h3 := my z zE
    have h4 := card_le_card mono
    have h5 : 0 < (E.filter (Aligned x w)).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega

theorem small_separator {x : Point} {d : ℕ} {E : Finset Point} (xE : x ∉ E) (c : E.card ≤ d) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 :=
  pairing_separator x d E xE (by omega) (fun _ _ => (card_le_card (filter_subset ..)).trans c)

theorem collinear_of_dependent {D : Finset Point} {d : ℕ} (non : D.Nonempty)
    (dep : ∀ y ∈ D, ¬ CanSep d D y)
    (few : ∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card ≤ 2*d) :
    ∃ u : Equation, proper u ∧ (∀ y ∈ D, through u y) ∧ d+2 ≤ D.card := by
  have bad : (D.powerset.filter fun E => ∃ y ∈ E, ¬ CanSep d E y).Nonempty := by
    obtain ⟨y,hy⟩ := non
    exact ⟨D,mem_filter.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩ := exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩ := mem_filter.mp hE
  rw [mem_powerset] at ED
  have sep : ∀ y ∈ E.erase x, CanSep d (E.erase x) y := by
    by_contra! h
    have := least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [card_erase_of_mem hx] at this
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have c := few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩ : ∃ y ∈ E.erase x, d+1 ≤ ((E.erase x).filter (Aligned x y)).card := by
    by_contra! h
    obtain ⟨G,a,b,z⟩ := pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy => by have := h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne => z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have xy : x ≠ y := (ne_of_mem_erase hy).symm
  let u := join x y
  have pu : proper u := join_proper xy
  let P := D.filter (through u)
  have xP : x ∈ P := mem_filter.mpr ⟨ED hx,join_left x y⟩
  have onu {v : Point} (a : Aligned x y v) : through u v :=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP : d+1 ≤ (P.erase x).card := big.trans (card_le_card fun v hv => by
    obtain ⟨m,a⟩ := mem_filter.mp hv
    obtain ⟨n,e⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨ED e,onu a⟩⟩)
  rw [card_erase_of_mem xP] at bigP
  refine ⟨u,pu,?_,(show d+2 ≤ P.card by omega).trans (card_le_card (filter_subset ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩ := h
  let Q := D.filter fun v => ¬ through u v
  have mQ {v : Point} : v ∈ Q ↔ v ∈ D ∧ ¬ through u v := mem_filter
  have off (B : Finset Point) (w : Point) (nw : ¬ through u w) (wB : w ∉ B) (c : B.card+1 ≤ d) :
      ∃ G : Curve, G.totalDegree ≤ d ∧ valAt w G ≠ 0 ∧
        (∀ y ∈ B, valAt y G = 0) ∧ ∀ y, through u y → valAt y G = 0 := by
    obtain ⟨G,dg,wg,zg⟩ := small_separator wB (le_refl B.card)
    refine ⟨form u * G,(totalDegree_mul ..).trans (by have := form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many : d ≤ Q.card
  · obtain ⟨T,TQ,Tc⟩ := exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩ := exists_subset_card_eq (show d+1 ≤ P.card by omega)
    have dis : Disjoint T R := disjoint_left.mpr fun v a b =>
      (mQ.mp (TQ a)).2 (mem_filter.mp (RP b)).2
    have := few (T ∪ R) (union_subset (TQ.trans (filter_subset ..)) (RP.trans (filter_subset ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩ := off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [card_erase_of_mem vT]; have := card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne => ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mem_erase.mpr ⟨ne,yT⟩)
        · exact z' y (mem_filter.mp (RP yR)).2
      · have vu : through u v := (mem_filter.mp (RP vR)).2
        have vT : v ∉ T := fun a => disjoint_left.mp dis a vR
        have dis' : Disjoint T (R.erase v) := dis.mono_right (erase_subset ..)
        have rc : (R.erase v).card = d := by rw [card_erase_of_mem vR]; omega
        have col {p q : Point} (pv : p ≠ v) (hp : through u p) (hq : Aligned v p q) :
            through u q :=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩ := pairing_separator v d (T ∪ R.erase v)
          (fun e => (mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [card_union_of_disjoint dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (card_le_card (fun q hq => ?_)).trans Tc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mem_filter.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (card_le_card (fun q hq => ?_)).trans rc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mem_filter.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne => z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact mem_union_left _ yT
        · exact mem_union_right _ (mem_erase.mpr ⟨ne,yR⟩))
    rw [card_union_of_disjoint dis] at this
    omega
  · have wQ : w ∈ Q := mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩ := off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [card_erase_of_mem wQ]; have := card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne => ?_⟩
    by_cases t : through u y
    · exact z' y t
    · exact z y (mem_erase.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev tri (d : ℕ) : ℕ := (d+2)*(d+1)/2
def MaxUnion (A : Finset Point) (W : Finset (Finset Point)) : Prop :=
  (∀ t ∈ W, IsLine A t) ∧ (W.biUnion id).card + tri (7-W.card) = 36

theorem rest_separates {A : Finset Point} {x : Point} (hx : x ∈ A) {F W : Finset (Finset Point)}
    (cov : IsCover A x F) (sub : W ⊆ F) {u : Finset Point → Equation}
    (line : ∀ t, IsLine A t → t = lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t ∈ F \ W, form (u t)) := by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := F \ W) (fun t _ => form_degree (u t))
    simpa [card_sdiff_of_subset sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e => ?_
    have k := (mem_sdiff.mp ht).1
    have b : x ∈ F.biUnion id := mem_biUnion.mpr ⟨t,k,by
      change x ∈ t
      rw [line t (cov.2.1 t k)]
      exact mem_filter.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩ := mem_sdiff.mp hy
    have a : y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
    change y ∈ t at yt
    rw [map_prod]
    refine prod_eq_zero (mem_sdiff.mpr ⟨ht,fun w => out (mem_biUnion.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mem_filter.mp yt).2

theorem uses_of_separator {A : Finset Point} (h : IsGC 7 A) {x : Point}
    {F W : Finset (Finset Point)} (cov : IsCover A x F) (size : W.card ≤ 7)
    (lines : ∀ t ∈ W, IsLine A t ∧ t.Nonempty) (hx : x ∈ A \ W.biUnion id)
    (sep : CanSep (7-W.card) (A \ W.biUnion id) x) : W ⊆ F := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht : t ∈ W) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq cov.1).symm
  let L : Fin 7 → Equation := fun i => u (e i).val
  have ls (i : Fin 7) : (e i).val = lineSet A (L i) := (hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht : t ∈ W) : ¬ through (u t) x := fun m =>
    avoid (mem_biUnion.mpr ⟨t,ht,by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩⟩)
  have al (i : Fin 7) : ¬ through (L i) x := by
    intro m
    have bad : x ∈ F.biUnion id := mem_biUnion.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩ := sep
  let B := ∏ t ∈ W, form (u t)
  have bn : valAt x B ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he => av t ht ((form_through _ _).mp he)
  have bd : (B*T).totalDegree ≤ 7 := by
    have b : B.totalDegree ≤ W.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := W) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz : ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit : y ∈ W.biUnion id
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mem_sdiff.mpr ⟨hy,hit⟩) ne)
  have pd : (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz : ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit : y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m : y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (fun e => mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di : form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt : (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property

theorem union_lines_capacity {A : Finset Point} (h : IsGC 7 A) {W : Finset (Finset Point)}
    (size : W.card ≤ 7) (lines : ∀ t ∈ W, IsLine A t) :
    (W.biUnion id).card + tri (7-W.card) ≤ 36 := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e : W.biUnion id = W.biUnion (fun t => lineSet A (u t)) :=
    biUnion_congr rfl fun t ht => (hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht => (hu t (lines t ht)).1) size

theorem canSep_of_rest {Y Z : Finset Point} {d : ℕ} {y : Point} (hy : y ∈ Z)
    (rest : ∀ z ∈ Z, z ∉ Y → CanSep d Z z) (sep : CanSep d Y y) : CanSep d Z y := by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩ := sep
  obtain ⟨z,hz,ne,nz,gn⟩ := second_nonuser hy no dg gy
  by_cases m : z ∈ Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)

theorem fixed_dichotomy {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ} (pos : 1 ≤ d)
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : tri d < (A.filter fun x => W ⊆ S x).card + 2*d + 1) :
    (MaxUnion A W ∧ (A.filter fun x => W ⊆ S x).card = tri d) ∨
    ∃ N, N ∉ W ∧ MaxUnion A (insert N W) ∧ (A.filter fun x => W ⊆ S x).card + (d+1) = tri d := by
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  obtain ⟨x₀,hx₀⟩ := non
  have ua {x} (hx : x ∈ U) : x ∈ A := (mem_filter.mp hx).1
  have common (x) (hx : x ∈ U) : W ⊆ S x := (mem_filter.mp hx).2
  have lines (t) (ht : t ∈ W) : IsLine A t := (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht : t ∈ W) : IsLine A t ∧ t.Nonempty := ⟨lines t ht,card_pos.mp (by
    have := IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA : Z ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx : x ∈ U) : x ∉ Z := by
    intro m
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
    have a : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed : 7 - W.card = d := by omega
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx : x ∈ U) : CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY : D ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY : U ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨ua hy,away hy⟩
  have dep : ∀ y ∈ D, ¬ CanSep d D y := by
    intro y hy sep
    have rest (z) (hz : z ∈ A \ Z) (nd : z ∉ D) : CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have indep (E) (ED : E ⊆ D) (sep : ∀ y ∈ E, CanSep d E y) : E.card + U.card ≤ tri d := by
    have dis : Disjoint E U := disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩ := exists_nonuser c
    have mono {z} (s : CanSep d (A \ Z) z) : CanSep d (E ∪ U) z := by
      obtain ⟨G,a,b,c⟩ := s
      exact ⟨G,a,b,fun y hy => c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count : Z.card + U.card + D.card = 36 := by
    have dis : Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    omega
  have up : U.card ≤ tri d := by simpa using indep ∅ (empty_subset _) (by simp)
  have capW := union_lines_capacity h (by omega : W.card ≤ 7) lines
  rw [ed] at capW
  change Z.card + tri d ≤ 36 at capW
  rcases D.eq_empty_or_nonempty with e | nonD
  · left
    rw [e,card_empty] at count
    exact ⟨⟨lines,by rw [ed]; change Z.card + _ = 36; omega⟩,by change U.card = _; omega⟩
  right
  obtain ⟨v,pv,on,long⟩ := collinear_of_dependent nonD dep (fun E ED sep => by
    have := indep E ED sep
    change tri d < U.card + 2*d+1 at big
    omega)
  let N := lineSet A v
  have DN : D ⊆ N := fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,on y hy⟩
  have nW : N ∉ W := by
    intro m
    obtain ⟨y,hy⟩ := nonD
    exact (mem_sdiff.mp (DY hy)).2 (mem_biUnion.mpr ⟨N,m,DN hy⟩)
  have linesN : ∀ t ∈ insert N W, IsLine A t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN : (insert N W).card = W.card + 1 := card_insert_of_notMem nW
  have capN := union_lines_capacity h (by omega : (insert N W).card ≤ 7) linesN
  have cover : Z.card + D.card ≤ ((insert N W).biUnion id).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y a b => (mem_sdiff.mp (DY b)).2 a)]
    refine card_le_card fun y hy => ?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mem_biUnion.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩ := exists_subset_card_eq (show d+1 ≤ D.card by omega)
  have ind := indep E ED (fun y hy => by
    obtain ⟨G,a,b,c⟩ := small_separator (d := d) (notMem_erase y E)
      (by rw [card_erase_of_mem hy]; omega)
    exact ⟨G,a,b,fun z hz ne => c z (mem_erase.mpr ⟨ne,hz⟩)⟩)
  have e : tri (7-(insert N W).card) + (d+1) = tri d := by
    rw [szN,show 7-(W.card+1) = d-1 by omega]
    obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
    have a : (k+1+2)*(k+1+1) = (k+2)*(k+1) + 2*(k+2) := by ring
    simp only [tri,Nat.add_sub_cancel]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  refine ⟨N,nW,⟨linesN,?_⟩,?_⟩
  · change Z.card + U.card + D.card = 36 at count
    omega
  · change U.card + (d+1) = tri d
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K : Type*} [Field K]

end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical

theorem MaxUnion.off_users {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} (m : MaxUnion A W)
    (size : W.card ≤ 7) : (A \ W.biUnion id).card = tri (7-W.card) ∧
      ∀ x ∈ A \ W.biUnion id, W ⊆ S x := by
  have sub : W.biUnion id ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (m.1 t ht).sub yt
  have c : (A \ W.biUnion id).card = tri (7-W.card) := by
    have := m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht => ⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e : W.biUnion id = (W.erase ∅).biUnion id := by
    ext y; simp only [mem_biUnion,id_eq,mem_erase]
    exact ⟨fun ⟨t,a,b⟩ => ⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩ => ⟨t,a.2,b⟩⟩
  have cap := union_lines_capacity h (W := W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht => m.1 t (mem_of_mem_erase ht))
  have p := card_pos.mpr ⟨_,ht⟩
  have q := m.2
  rw [← e,card_erase_of_mem ht] at cap
  have : tri (7-W.card) < tri (7-(W.card-1)) := by
    generalize W.card = k at *
    interval_cases k <;> decide
  omega

theorem fixed_union {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} (size : W.card ≤ 6)
    (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : tri (7-W.card) < (A.filter fun x => W ⊆ S x).card + 2*(7-W.card) + 1) :
    ∃ E, W ⊆ E ∧ E.card ≤ W.card + 1 ∧ MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id ∧
      (A.filter fun x => W ⊆ S x).card = tri (7-E.card) := by
  have finish {E : Finset (Finset Point)} (WE : W ⊆ E) (m : MaxUnion A E) (k : E.card ≤ 7)
      (u : (A.filter fun x => W ⊆ S x).card = tri (7-E.card)) :
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id := by
    obtain ⟨c,use⟩ := m.off_users h cov k
    exact (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d := 7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN := card_insert_of_notMem nW
    have e : (A.filter fun x => W ⊆ S x).card = tri (7-(insert N W).card) := by
      rw [cN]
      generalize W.card = k at *
      interval_cases k <;> simp only [tri] at u ⊢ <;> omega
    exact ⟨insert N W,subset_insert ..,by omega,m,finish (subset_insert ..) m (by omega) e,e⟩

theorem excess_union {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (low : 3 ≤ l.card) (high : l.card ≤ 7)
    {W : Finset (Finset Point)} (lW : l ∈ W) (size : 9 ≤ W.card + l.card)
    (common : ∀ x ∈ users A S l, W ⊆ S x) (two : 2 ≤ (users A S l).card)
    (big : tri (l.card-2) < (users A S l).card + 2*(l.card-2) + 1) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W',lW',W'W,sz⟩ := exists_subsuperset_card_eq (s := {l}) (t := W) (n := 9-l.card)
    (singleton_subset_iff.mpr lW) (by simp; omega) (by omega)
  have lm : l ∈ W' := singleton_subset_iff.mp lW'
  have eq : users A S l = A.filter fun x => W' ⊆ S x := by
    ext x
    exact ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩ := fixed_union h cov (W := W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card) = l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have := card_le_card WE
  by_cases s : E.card + l.card = 9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have : 7-E.card = 0 := by omega
  rw [u,this] at two
  exact absurd two (by decide)

theorem short_caps {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (hl : IsLine A l)
    (low : 3 ≤ l.card) (ex : BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W,sz,lW,co⟩ := strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card = k at *
  have : k ≤ 6 := by omega
  interval_cases k <;> simp only [tri] <;> omega

end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7
end
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def DenseFamily (A : Finset Point) (D : Finset (Finset Point)) : Prop :=
  D.card = 5 ∧ (∀ l ∈ D, IsLine A l) ∧ (D.biUnion id).card = 30

theorem DenseFamily.sub {A : Finset Point} {D : Finset (Finset Point)}
    (d : DenseFamily A D) : D.biUnion id ⊆ A :=
  biUnion_subset.mpr fun l hl => (d.2.1 l hl).sub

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
def RectSep (Z : Finset Point) (x : Point) : Prop :=
  ∃ q : DSpace 6, valAt x q.val = 1 ∧ ∀ y ∈ Z, y ≠ x → valAt y q.val = 0

theorem row_unique {A Z : Finset Point} {R C : Finset (Finset Point)}
    (rl : ∀ a ∈ R, IsLine A a) (cl : ∀ b ∈ C, IsLine A b)
    (se : Disjoint R C) (zr : Z ⊆ R.biUnion id) (zc : Z ⊆ C.biUnion id)
    (size : R.card * C.card ≤ Z.card) {y : Point} (hy : y ∈ Z)
    {r t : Finset Point} (hr : r ∈ R) (ht : t ∈ R) (yr : y ∈ r) (yt : y ∈ t) :
    r = t := by
  by_contra ne
  obtain ⟨b,hb,yb⟩ := mem_biUnion.mp (zc hy)
  let V := (R ×ˢ C).erase (r,b)
  let f := fun z : Finset Point × Finset Point => z.1 ∩ z.2
  have uniq (a) (ha : a ∈ R) (c) (hc : c ∈ C) : (a ∩ c).card ≤ 1 :=
    (rl a ha).overlap (cl c hc) (fun eq => disjoint_left.mp se ha (eq.symm ▸ hc))
  have sub : Z ⊆ V.biUnion f := by
    intro p hp
    by_cases eq : p = y
    · subst p
      exact mem_biUnion.mpr ⟨(t,b),mem_erase.mpr
        ⟨fun e => ne (Prod.mk.inj e).1.symm,mem_product.mpr ⟨ht,hb⟩⟩,mem_inter.mpr ⟨yt,yb⟩⟩
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (zr hp)
    obtain ⟨c,hc,pc⟩ := mem_biUnion.mp (zc hp)
    have diff : (a,c) ≠ (r,b) := by
      intro same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact eq (card_le_one.mp (uniq a ha c hc) p (mem_inter.mpr ⟨pa,pc⟩)
        y (mem_inter.mpr ⟨yr,yb⟩))
    exact mem_biUnion.mpr ⟨(a,c),mem_erase.mpr ⟨diff,mem_product.mpr ⟨ha,hc⟩⟩,
      mem_inter.mpr ⟨pa,pc⟩⟩
  have upper (p) (hp : p ∈ V) : (f p).card ≤ 1 := by
    obtain ⟨a,c⟩ := mem_product.mp (mem_erase.mp hp).2
    exact uniq _ a _ c
  have step := ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s := V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at step
  have pos := card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,b),mem_product.mpr ⟨hr,hb⟩⟩)
  unfold V at step
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,hb⟩),card_product] at step
  rw [card_product] at pos
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private def rect_lin {Z : Finset Point} (F G : Curve)
    (f : F.totalDegree ≤ 4) (g : G.totalDegree ≤ 5)
    (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
    (DSpace 2 × DSpace 1) →ₗ[ℝ] ↥(I Z 6) where
  toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val) = 0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem rect_rank {A Z : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l : Finset Point} (ld : l ∈ D)
    (zd : Z ⊆ (D.erase l).biUnion id) (ze : Z ⊆ E.biUnion id)
    (all : ∀ x ∈ Z, RectSep Z x) : Z.card ≤ 19 := by
  obtain ⟨F,nf,df,ef⟩ := rect_product (A := A) (F := D.erase l)
    (fun t ht => (d.2.1 t (mem_erase.mp ht).2))
  obtain ⟨G,ng,dg,eg⟩ := rect_product (A := A) (F := E) (fun t ht => (e.2.1 t ht))
  rw [card_erase_of_mem ld,d.1] at df
  rw [e.1] at dg
  have fz (p) (hp : p ∈ Z) := (ef p (e.sub (ze hp))).mpr (zd hp)
  have gz (p) (hp : p ∈ Z) := (eg p (e.sub (ze hp))).mpr (ze hp)
  let M := rect_lin F G df dg fz gz
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z : F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z : ↥(I Z 6) => z.val.val) eq
    obtain ⟨T,nt,dt,et⟩ := rect_product (A := A) (F := D) (fun t ht => (d.2.1 t ht))
    rw [d.1] at dt
    have zq : T*q.1.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
          ((mem_restrictTotalDegree _ _ _).mp q.1.property))
      intro p hp
      rw [map_mul]
      by_cases pd : p ∈ D.biUnion id
      · rw [(et p hp).mpr pd,zero_mul]
      have pe : p ∈ E.biUnion id := by
        by_contra pn
        exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hp,pd⟩) (mem_sdiff.mpr ⟨hp,pn⟩)
      have nz : valAt p F ≠ 0 := by
        intro pf
        obtain ⟨t,ht,pt⟩ := mem_biUnion.mp ((ef p hp).mp pf)
        exact pd (mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,pt⟩)
      have zz := congrArg (valAt p) z
      rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
      rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
    have a := (mul_eq_zero.mp zq).resolve_left nt
    rw [a,mul_zero,zero_add] at z
    exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
  have big := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space,dim_space] at big
  have sur : Function.Surjective (samples Z 6) := by
    have sep : ∀ x : ↥Z, ∃ q : DSpace 6, ∀ y : ↥Z,
        samples Z 6 q y = if y = x then 1 else 0 := by
      intro x
      obtain ⟨q,val,zero⟩ := all x.val x.property
      refine ⟨q,?_⟩
      intro y
      split_ifs with eq
      · subst y;exact val
      · exact zero y.val y.property (fun e => eq (Subtype.ext e))
    choose q hq using sep
    intro f
    refine ⟨∑ x : ↥Z, f x • q x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have r := LinearMap.finrank_range_add_finrank_ker (samples Z 6)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem rect_nonempty {A : Finset Point} {D E R : Finset (Finset Point)}
    (d : DenseFamily A D) (e : DenseFamily A E) (se : Disjoint D E)
    (rd : R ⊆ D) (n : R.card = 4)
    (size : 20 ≤ (R.biUnion id ∩ E.biUnion id).card)
    {r t : Finset Point} (hr : r ∈ R) (ht : t ∈ E) : (r ∩ t).Nonempty := by
  by_contra empty
  let V := (R ×ˢ E).erase (r,t)
  let funs := fun z : Finset Point × Finset Point => z.1 ∩ z.2
  have sub : R.biUnion id ∩ E.biUnion id ⊆ V.biUnion funs := by
    intro p hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (mem_inter.mp hp).1
    obtain ⟨b,hb,pb⟩ := mem_biUnion.mp (mem_inter.mp hp).2
    have ne : (a,b) ≠ (r,t) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact empty ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩
    exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨ne,mem_product.mpr ⟨ha,hb⟩⟩,
      mem_inter.mpr ⟨pa,pb⟩⟩
  have upper (p) (hp : p ∈ V) : (funs p).card ≤ 1 := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_erase.mp hp).2
    exact (d.2.1 _ (rd a)).overlap (e.2.1 _ b)
      (fun eq => disjoint_left.mp se (rd a) (eq.symm ▸ b))
  have b := ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s := V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at b
  unfold V at b
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,ht⟩),card_product,n,e.1] at b
  omega
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem rect_transfer {A Z : Finset Point} {D E R C : Finset (Finset Point)}
    (d : DenseFamily A D) (e : DenseFamily A E)
    (se : Disjoint D E) (rd : R ⊆ D) (ce : C ⊆ E)
    (size : R.card * C.card ≤ Z.card) (count : R.card+C.card = 9) (zr : Z ⊆ R.biUnion id) (zc : Z ⊆ C.biUnion id)
    {x y : Point} (hx : x ∈ Z) (hy : y ∈ Z) (sx : RectSep Z x)
    {r : Finset Point} (hr : r ∈ R) (xr : x ∈ r) (yr : y ∈ r) : RectSep Z y := by
  by_cases xy : x = y
  · exact xy ▸ sx
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (zc hx)
  obtain ⟨c,hc,yc⟩ := mem_biUnion.mp (zc hy)
  change x ∈ b at xb
  change y ∈ c at yc
  have uniq (t) (ht : t ∈ C) : (r ∩ t).card ≤ 1 :=
    (d.2.1 r (rd hr)).overlap (e.2.1 t (ce ht))
      (fun eq => disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
  have bc : c ≠ b := by
    intro eq
    subst c
    exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
      y (mem_inter.mpr ⟨yr,yc⟩))
  let T := R.erase r ∪ (C.erase b).erase c
  have bound : T.card ≤ 6 := by
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
      card_erase_of_mem hb]
    have h1 := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have h2 := card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
    rw [card_erase_of_mem hb] at h2
    omega
  have lines (t) (ht : t ∈ T) : IsLine A t := by
    rcases mem_union.mp ht with a | a
    · exact (d.2.1 t (rd (mem_erase.mp a).2))
    · exact (e.2.1 t (ce (mem_erase.mp (mem_erase.mp a).2).2))
  obtain ⟨q,_,dq,eq⟩ := rect_product lines
  have az : Z ⊆ A := by
    intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
    exact (d.2.1 t (rd ht)).sub pt
  have nz : valAt y q ≠ 0 := by
    intro yy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ((eq y (az hy)).mp yy)
    rcases mem_union.mp ht with a | a
    · exact (mem_erase.mp a).1 (row_unique (fun i hi => d.2.1 i (rd hi))
        (fun j hj => e.2.1 j (ce hj)) (se.mono rd ce) zr zc size hy
        (mem_erase.mp a).2 hr yt yr)
    · rw [mul_comm] at size
      exact (mem_erase.mp a).1 (row_unique (fun i hi => e.2.1 i (ce hi))
        (fun j hj => d.2.1 j (rd hj)) (se.symm.mono ce rd) zc zr size hy
        (mem_erase.mp (mem_erase.mp a).2).2 hc yt yc)
  have zeros (p) (hp : p ∈ Z) (px : p ≠ x) (py : p ≠ y) : valAt p q = 0 := by
    apply (eq p (az hp)).mpr
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
    by_cases ne : t ≠ r
    · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
    have eqtr : t = r := not_not.mp ne
    subst t
    obtain ⟨v,hv,pv⟩ := mem_biUnion.mp (zc hp)
    have nb : v ≠ b := by
      intro right
      subst v
      exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
        x (mem_inter.mpr ⟨xr,xb⟩))
    have nc : v ≠ c := by
      intro right
      subst v
      exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
  obtain ⟨p,px,others⟩ := sx
  let z : DSpace 6 := ⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
  refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
  · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 1
    rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
      smul_eq_mul,inv_mul_cancel₀ nz]
  · intro t ht ne
    change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 0
    rw [map_smul,map_sub,map_smul]
    by_cases tx : t = x
    · subst t; simp [px]
    rw [zeros _ ht tx ne,others _ ht tx,smul_zero,sub_zero,smul_zero]
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem grid_forbid {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (se : Disjoint D E) (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l : Finset Point} (ld : l ∈ D)
    {x : Point} (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id)
    {S : Finset (Finset Point)} (cov : IsCover A x S)
    (size : 20 ≤ ((D.erase l).biUnion id ∩ E.biUnion id).card)
    (extra : ∀ p ∈ (D.erase l).biUnion id ∩ E.biUnion id, p ∈ l →
      p ∈ (S.erase l).biUnion id) : l ∉ S := by
  intro use
  let R := D.erase l
  let Z := R.biUnion id ∩ E.biUnion id
  have n : R.card = 4 := by unfold R;rw [card_erase_of_mem ld,d.1]
  have rd : R ⊆ D := erase_subset ..
  have cnt : R.card + E.card = 9 := by rw [n,e.1]
  have union : D.biUnion id = l ∪ R.biUnion id := by
    conv_lhs => rw [← insert_erase ld]
    rw [biUnion_insert]
    rfl
  have xa := d.sub xd
  have xl : x ∉ l := by
    intro px
    have b : x ∈ S.biUnion id := mem_biUnion.mpr ⟨l,use,px⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  have prod : R.card * E.card ≤ Z.card := by rw [n,e.1]; exact size
  rw [union] at xd
  have xr : x ∈ R.biUnion id := (mem_union.mp xd).resolve_left xl
  have xz : x ∈ Z := mem_inter.mpr ⟨xr,xe⟩
  have sx : RectSep Z x := by
    obtain ⟨q,_,dq,eq⟩ := rect_product (A := A) (F := S.erase l)
      (fun t ht => cov.2.1 _ (mem_erase.mp ht).2)
    rw [card_erase_of_mem use,cov.1] at dq
    have nz : valAt x q ≠ 0 := by
      intro z
      obtain ⟨t,ht,tx⟩ := mem_biUnion.mp ((eq _ xa).mp z)
      have xx : x ∈ S.biUnion id := mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,tx⟩
      rw [cov.2.2] at xx
      exact notMem_erase _ _ xx
    refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt x ((valAt x q)⁻¹ • q) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht neq
      have ta := e.sub (mem_inter.mp ht).2
      have z : valAt t q = 0 := by
        apply (eq _ ta).mpr
        by_cases onA : t ∈ l
        · exact extra t ht onA
        have tt : t ∈ S.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨neq,ta⟩
        obtain ⟨v,hv,tv⟩ := mem_biUnion.mp tt
        exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨by rintro rfl; exact onA tv,hv⟩,tv⟩
      change valAt t ((valAt x q)⁻¹ • q) = 0
      rw [map_smul,z,smul_zero]
  have zr : Z ⊆ R.biUnion id := inter_subset_left
  have ze : Z ⊆ E.biUnion id := inter_subset_right
  have all : ∀ y ∈ Z, RectSep Z y := by
    intro y hy
    obtain ⟨r,hr,rx⟩ := mem_biUnion.mp xr
    obtain ⟨t,ht,ty⟩ := mem_biUnion.mp (ze hy)
    obtain ⟨p,hp⟩ := rect_nonempty d e se rd n size hr ht
    obtain ⟨pr,pt⟩ := mem_inter.mp hp
    have pz : p ∈ Z := mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨r,hr,pr⟩,mem_biUnion.mpr ⟨t,ht,pt⟩⟩
    have sp := rect_transfer d e se rd Subset.rfl prod cnt zr ze xz pz sx hr rx pr
    exact rect_transfer e d se.symm Subset.rfl rd (by rw [mul_comm]; exact prod) (by rw [add_comm];exact cnt)
      ze zr pz hy sp ht pt ty
  have bound := rect_rank h d e apart ld zr ze all
  exact (not_le_of_gt (show 19 < Z.card from size)) bound
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem carrier_size {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (se : Disjoint D E) {a : Finset Point} (ad : a ∈ D) :
    let B := a ∩ E.biUnion id
    let Z := (D.erase a).biUnion id ∩ E.biUnion id
    B.card ≤ 5 ∧ Z.card ≤ 20 ∧ 24 + (B ∩ Z).card ≤ B.card + Z.card := by
  intro B Z
  have hit (l) (hl : l ∈ D) : (l ∩ E.biUnion id).card ≤ 5 := by
    have cover : l ∩ E.biUnion id ⊆ E.biUnion (fun t => l ∩ t) := by
      intro p hp
      obtain ⟨pl,pe⟩ := mem_inter.mp hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pe
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ ∑ t ∈ E, (l ∩ t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ E, 1 := sum_le_sum fun t ht =>
        (d.2.1 l hl).overlap (e.2.1 t ht) (fun eq => disjoint_left.mp se hl (eq.symm ▸ ht))
      _ = 5 := by simp [e.1]
  refine ⟨hit a ad,?_,?_⟩
  · have cov : Z ⊆ (D.erase a).biUnion (fun l => l ∩ E.biUnion id) := by
      intro p hp
      obtain ⟨pd,pe⟩ := mem_inter.mp hp
      obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pd
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pe⟩⟩
    calc
      _ ≤ _ := card_le_card cov
      _ ≤ ∑ l ∈ D.erase a, (l ∩ E.biUnion id).card := card_biUnion_le
      _ ≤ ∑ _l ∈ D.erase a, 5 := sum_le_sum fun l hl => hit _ (mem_erase.mp hl).2
      _ = 20 := by rw [sum_const,smul_eq_mul,card_erase_of_mem ad,d.1]
  · have dd : D.biUnion id = a ∪ (D.erase a).biUnion id := by
      conv_lhs => rw [← insert_erase ad]
      rw [biUnion_insert]
      rfl
    have eq : B ∪ Z = D.biUnion id ∩ E.biUnion id := by
      rw [dd,union_inter_distrib_right]
    have q := card_union_add_card_inter (D.biUnion id) (E.biUnion id)
    have n := card_le_card (union_subset d.sub e.sub)
    rw [← eq,d.2.2,e.2.2] at q
    rw [h.1] at n
    have := card_union_add_card_inter B Z
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X : Finset Point} {D E S : Finset (Finset Point)} {l m : Finset Point} {x : Point}

theorem poly_full_row (gc : IsGC 7 X) (d : DenseFamily X D) (e : DenseFamily X E)
    (se : Disjoint D E) (apart : Disjoint (X \ D.biUnion id) (X \ E.biUnion id))
    (ld : l ∈ D) (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id)
    (cov : IsCover X x S) (used : l ∈ S) :
    (l ∩ E.biUnion id).card = 5 ∧ (l ∩ (X \ E.biUnion id)).card + 5 = l.card := by
  obtain ⟨small,z,all⟩ := carrier_size gc d e se ld
  have sz : (l ∩ E.biUnion id).card = 5 := by
    by_contra bad
    refine grid_forbid gc d e se apart ld xd xe cov (by omega) ?_ used
    intro p hp pl
    have pos := card_pos.mpr (show ((l ∩ E.biUnion id) ∩
        ((D.erase l).biUnion id ∩ E.biUnion id)).Nonempty from
        ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pl,(mem_inter.mp hp).2⟩,hp⟩⟩)
    omega
  refine ⟨sz,?_⟩
  have eq : l ∩ (X \ E.biUnion id) = l \ E.biUnion id := by
    ext p
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun hp => ⟨hp.1,hp.2.2⟩,fun hp => ⟨hp.1,(d.2.1 _ ld).sub hp.1,hp.2⟩⟩
  rw [eq,← sz, card_sdiff_add_card_inter]

theorem poly_row_meets (d : DenseFamily X D) (e : DenseFamily X E)
    (se : Disjoint D E) (ld : l ∈ D) (full : (l ∩ E.biUnion id).card = 5)
    (me : m ∈ E) : (l ∩ m).card = 1 := by
  have hit (t) (ht : t ∈ E) : (l ∩ t).card ≤ 1 :=
    (d.2.1 _ ld).overlap (e.2.1 _ ht) fun eq => disjoint_left.mp se ld (eq.symm ▸ ht)
  have sub : l ∩ E.biUnion id ⊆ E.biUnion (fun t => l ∩ t) := by
    intro p hp
    obtain ⟨pl,pe⟩ := mem_inter.mp hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pe
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
  have cnt := (card_le_card sub).trans card_biUnion_le
  rw [← add_sum_erase _ _ me] at cnt
  have rem := sum_le_sum (s := E.erase m) (g := fun _ => 1)
    (fun t ht => hit t (mem_erase.mp ht).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem me,e.1] at rem
  have := hit _ me
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
end

section
open Finset
open scoped Classical
namespace FourGrid
variable {α : Type} [DecidableEq α]

end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {R W : Finset (Finset Point)}

end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X Z : Finset Point} {S : Point → Finset (Finset Point)}
    {D : Finset (Finset Point)}

end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
end

section
namespace FourGrid
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]
end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical
variable {X Z : Finset Point} {S : Point → Finset (Finset Point)} {D : Finset (Finset Point)}

end OMA.S_g_gasca_maeztu_7
end

section
open Finset
open scoped Classical
namespace FourGrid

end FourGrid
end

section
open Finset
open scoped Classical
namespace FourGrid

end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical

end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
namespace Demand
variable {A Z l : Finset Point} {S : Point → Finset (Finset Point)}
    {G : Finset (Finset (Finset Point))} {B C E F L : Finset (Finset Point)}

theorem five (gc : IsGC 7 A)
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (fam : ∀ R, R ∈ G ↔ (∀ t ∈ R, IsLine A t) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (cov : ∀ x ∈ A, IsCover A x (S x)) (hl : IsLine A l) (sz : l.card = 5)
    (out : l ∉ G.biUnion id) : (users A S l).card ≤ 4 := by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩ := short_caps gc cov hl (by omega)
    (Or.inr (Or.inl ⟨sz.le,many⟩))
  have v := full.2
  rcases sizes with w | ⟨w,_⟩
  · have c : W.card = 4 := by omega
    have n := low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega
  · have c : W.card = 5 := by omega
    rw [c] at v
    unfold tri at v
    exact out (mem_biUnion.mpr ⟨W,(fam W).mpr ⟨full.1,c,by omega⟩,lw⟩)

theorem ext_six_cap (gc : IsGC 7 A) (cap : Capped A 7)
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ A, IsCover A x (S x)) (hl : IsLine A l) (sz : l.card = 6) :
    (users A S l).card ≤ 7 := by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,_⟩ := short_caps gc cov hl (by omega) (Or.inl ⟨sz.le,many⟩)
  have v := full.2
  rcases sizes with w | ⟨w,_⟩
  · have c : W.card = 3 := by omega
    have n := sum_le_sum (s := W.erase l) (g := fun _ => 7)
      (fun a ha => (full.1 a (mem_erase.mp ha).2).le cap)
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,c] at n
    have u : (W.biUnion id).card ≤ ∑ t ∈ W, t.card := card_biUnion_le
    rw [← sum_erase_add _ _ lw] at u
    rw [c] at v
    unfold tri at v
    omega
  · have c : W.card = 4 := by omega
    have n := low W full.1 c.le
    rw [c] at v
    unfold tri at v
    omega

theorem count {k : ℕ} (bound : ∀ l ∈ B, (users A S l ∩ Z).card ≤ k)
    (sub : Z ⊆ A) : (∑ x ∈ Z, (S x ∩ B).card) ≤ k * B.card := by
  have eq (x) : (S x ∩ B).card = ∑ t ∈ B, if t ∈ S x then 1 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, smul_eq_mul,mul_one]
  rw [sum_congr rfl (fun x _ => eq x),sum_comm]
  have e (t) : Z.filter (fun x => t ∈ S x) = users A S t ∩ Z := by
    ext x
    simp only [mem_filter,mem_inter,users]
    exact ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have inc (t) (ht : t ∈ B) : (∑ x ∈ Z, if t ∈ S x then 1 else 0) ≤ k := by
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
    exact bound t ht
  exact (sum_le_sum inc).trans (by rw [sum_const,smul_eq_mul,mul_comm])

end Demand
end OMA.S_g_gasca_maeztu_7
end
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
noncomputable def holes (E : Finset (Finset Point)) (a : Finset Point) :=
  (E.filter fun t => Disjoint a t).card
theorem holes_sum_cap {k : ℕ} (pairs : ((C ×ˢ E).filter fun p => Disjoint p.1 p.2).card ≤ k)
    (used : ∀ l ∈ C, 0 < holes E l → (Z.filter fun x => l ∈ S x).card ≤ 1) :
    (∑ x ∈ Z, ∑ l ∈ S x ∩ C, holes E l) ≤ k := by
  have eq (x) : (∑ l ∈ S x ∩ C, holes E l) =
      ∑ l ∈ C, if l ∈ S x then holes E l else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  simp_rw [eq]
  rw [sum_comm]
  have per (l) (hl : l ∈ C) :
      (∑ x ∈ Z, if l ∈ S x then holes E l else 0) ≤ holes E l := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    by_cases pos : 0 < holes E l
    · exact (Nat.mul_le_mul_right _ (used l hl pos)).trans (by rw [one_mul])
    rw [Nat.eq_zero_of_not_pos pos,mul_zero]
  apply (sum_le_sum per).trans
  rw [card_filter,sum_product] at pairs
  unfold holes
  simp_rw [card_filter]
  exact pairs

lemma six_pair (gc : IsGC 7 A)
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G,∀ Q ∈ G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G,x ∈ R.biUnion id)
    (cov : IsCover A x B)
    (six : ∀ l ∈ G.biUnion id,l.card=6)
    (ha : a ∈ B ∩ G.biUnion id) (hb : b ∈ B ∩ G.biUnion id) (n : a ≠ b) :
    ¬ Disjoint a b := by
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp (mem_inter.mp hb).2
  by_cases eq : R=Q
  · subst Q
    have f := fam R hr
    have s (l) (hl : l ∈ R) : l.card=6 := six l (mem_biUnion.mpr ⟨R,hr,hl⟩)
    obtain ⟨up,two⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction
      f.1 f.2.2 (core _ hr) cov.1 cov.2.2 (fun l hl => by rw [s l hl]; decide)
      (fun D hd => low D (fun l hl => f.2.1 l (hd hl)))
      (fun l hl _ _ _ _ sev => by rw [s _ hl] at sev; contradiction)
      (fun l hl t ht => (f.2.1 l hl).overlap (cov.2.1 t ht)) f.sub
    have h : 1 < (B ∩ R).card := one_lt_card.mpr
      ⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩,b,mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩,n⟩
    have r := two (by omega)
    have k : ((B ∩ R).biUnion id).card ≤ ∑ l ∈ B ∩ R,l.card := card_biUnion_le
    rw [sum_congr rfl (g:=fun _ => 6) (fun l hl => s l (mem_inter.mp hl).2),sum_const,smul_eq_mul] at k
    omega
  obtain ⟨dis,off⟩ := sep R hr Q hq eq
  have u := poly_full_row gc (fam _ hr) (fam _ hq) dis off ar (core _ hr) (core _ hq)
      cov (mem_inter.mp ha).1
  have v := poly_row_meets (fam _ hr) (fam _ hq) dis ar u.1 bq
  intro d
  rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at v
  contradiction

lemma three_core (gc : IsGC 7 A) (g : G.card=4)
    (fam : ∀ R ∈ G,DenseFamily A R)
    (sep : ∀ R ∈ G,∀ Q ∈ G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G,x ∈ R.biUnion id)
    (cov : IsCover A x B)
    (ac : a ∈ G.biUnion id) (ab : a ∈ B) (sz : a.card=6)
    (defz : Z=A \ G.biUnion fun R => A \ R.biUnion id) : 3 ≤ (a ∩ Z).card := by
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ac
  have col (Q) (hq : Q ∈ G.erase R) : (a ∩ (A \ Q.biUnion id)).card=1 := by
    obtain ⟨n,h⟩ := mem_erase.mp hq
    obtain ⟨d,p⟩ := sep R hr Q h (Ne.symm n)
    have u := (poly_full_row gc (fam _ hr) (fam _ h) d p ar (core _ hr) (core _ h) cov ab).2
    omega
  have sub : a \ Z ⊆ (G.erase R).biUnion (fun Q => a ∩ (A \ Q.biUnion id)) := by
    intro y hy
    obtain ⟨ya,n⟩ := mem_sdiff.mp hy
    have yA := ((fam _ hr).2.1 a ar).sub ya
    rw [defz] at n
    have inc : y ∈ G.biUnion (fun Q => A \ Q.biUnion id) := by
      by_contra h
      exact n (mem_sdiff.mpr ⟨yA,h⟩)
    obtain ⟨Q,hq,u⟩ := mem_biUnion.mp inc
    have nn : Q ≠ R := by
      rintro rfl
      exact (mem_sdiff.mp u).2 (mem_biUnion.mpr ⟨a,ar,ya⟩)
    exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨nn,hq⟩,mem_inter.mpr ⟨ya,u⟩⟩
  have z := (card_le_card sub).trans card_biUnion_le
  rw [sum_congr rfl col,sum_const,smul_eq_mul,card_erase_of_mem hr,g] at z
  have := card_sdiff_add_card_inter a Z
  omega

lemma row_sixes (f : DenseFamily A R) (bound : ∀ l ∈ R,l.card ≤ 6) :
    (∀ l ∈ R,l.card=6) ∧ (∀ Z ⊆ R.biUnion id,∑ l ∈ R,(l ∩ Z).card ≤ Z.card) := by
  have u : (R.biUnion id).card ≤ ∑ l ∈ R,l.card := card_biUnion_le
  rw [f.2.2] at u
  have v := sum_le_sum bound
  rw [sum_const,smul_eq_mul,f.1] at v
  constructor
  · intro l hl
    by_contra n
    have w := sum_lt_sum bound ⟨l,hl,lt_of_le_of_ne (bound l hl) n⟩
    rw [sum_const,smul_eq_mul,f.1] at w
    omega
  intro K hk
  have sub : R.biUnion id \ K ⊆ R.biUnion (fun l => l \ K) := by
    intro y hy
    obtain ⟨a,ha,ya⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    exact mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨ya,(mem_sdiff.mp hy).2⟩⟩
  have z := (card_le_card sub).trans card_biUnion_le
  rw [card_sdiff_of_subset hk,f.2.2] at z
  have k : ∑ l ∈ R,(l \ K).card + ∑ l ∈ R,(l ∩ K).card = ∑ l ∈ R,l.card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => card_sdiff_add_card_inter l K
  omega

end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

lemma simple_cost (gc : IsGC 7 A) (xa : x ∈ A) (cov : IsCover A x B)
    (small : ∀ l ∈ B,l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (cap : ∀ l ∈ B,l.card ≤ 6)
    (five : ∀ l ∈ F,l.card=5) :
    7 ≤ 2*(B ∩ C).card + 2*(B ∩ E).card + (B ∩ F).card := by
  have v (l) (hl : l ∈ B) :
      l.card ≤ 4 + 2*(if l ∈ C then 1 else 0) + 2*(if l ∈ E then 1 else 0) +
        (if l ∈ F then 1 else 0) := by
    have k := cap _ hl
    by_cases c : l ∈ C
    · rw [if_pos c]; omega
    by_cases e : l ∈ E
    · rw [if_pos e]; omega
    split_ifs with f
    all_goals first | have := five _ (by assumption);omega | have := small _ hl c e (by assumption);omega
  have b := sum_le_sum v
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1] at b
  have z : (B.biUnion id).card ≤ ∑ l ∈ B,l.card := card_biUnion_le
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at z
  omega

lemma anchor_cost (gc : IsGC 7 A) (xa : x ∈ A) (cov : IsCover A x B)
    (small : ∀ l ∈ B,l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (cap : ∀ l ∈ B,l.card ≤ 6)
    (five : ∀ l ∈ F,l.card=5)
    (pair : ∀ a ∈ B ∩ C,∀ b ∈ B ∩ C,a ≠ b → ¬ Disjoint a b)
    (ha : a ∈ B ∩ C) :
    6 ≤ (B ∩ C).card + (B ∩ E).card + (B ∩ F).card + min (B ∩ E).card (∑ l ∈ B ∩ C,holes E l) := by
  have ab := (mem_inter.mp ha).1
  have ac := (mem_inter.mp ha).2
  have v (l) (hl : l ∈ B) :
      (l \ a).card + (if l = a then 5 else 0) ≤
        4 + (if l ∈ C then 1 else 0) + (if l ∈ E then 1 else 0) +
          (if l ∈ F then 1 else 0) + (if l ∈ E ∧ Disjoint a l then 1 else 0) := by
    have k := cap _ hl
    have h := card_sdiff_add_card_inter l a
    by_cases eq : l=a
    · subst l; simp [ac] <;> omega
    rw [if_neg eq]
    have hit (n : ¬ Disjoint a l) : 0 < (l ∩ a).card := by
      by_contra! z
      exact n (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm];exact card_eq_zero.mp (by omega)))
    by_cases c : l ∈ C
    · have := hit (pair a ha l (mem_inter.mpr ⟨hl,c⟩) (Ne.symm eq))
      rw [if_pos c]; omega
    by_cases e : l ∈ E
    · rw [if_pos e]
      by_cases d : Disjoint a l
      · rw [if_pos (And.intro e d)];omega
      have := hit d
      omega
    by_cases f : l ∈ F
    · rw [if_pos f];have := five l f;omega
    have := small _ hl c e f
    omega
  have b := sum_le_sum v
  simp only [sum_add_distrib,sum_ite_eq',← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1,if_pos ab] at b
  have sub : B.biUnion id ⊆ a ∪ B.biUnion (fun l => l \ a) := by
    intro y hy
    by_cases ya : y ∈ a
    · exact mem_union_left _ ya
    obtain ⟨u,hu,yu⟩ := mem_biUnion.mp hy
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨yu,ya⟩⟩)
  have z := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at z
  let T := B.filter fun l => l ∈ E ∧ Disjoint a l
  have e : T.card ≤ (B ∩ E).card :=
    card_le_card fun l hl => mem_inter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.1⟩
  have w : T.card ≤ holes E a :=
    card_le_card fun l hl => mem_filter.mpr (mem_filter.mp hl).2
  have y := w.trans (single_le_sum (f:=holes E) (fun _ _ => Nat.zero_le _) ha)
  have := cap a ab
  have wm := le_min e y
  unfold T at wm
  generalize min (B ∩ E).card (∑ l ∈ B ∩ C,holes E l) = m at wm ⊢
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

lemma shared_four (gc : IsGC 7 A) (xa : x ∈ A) (ya : y ∈ A)
    (cx : IsCover A x B) (cy : IsCover A y C)
    (db : D ⊆ B) (dc : D ⊆ C) (d : D.card=4) (u : (D.biUnion id).card ≤ 24)
    (small : ∀ l ∈ B,l ∉ D → l.card ≤ 4) : x=y := by
  by_cases eq : B=C
  · have same := cx.2.2.symm.trans ((congrArg (fun K : Finset (Finset Point) => K.biUnion id) eq).trans cy.2.2)
    by_contra n
    have : x ∈ A.erase y := mem_erase.mpr ⟨n,xa⟩
    rw [← same] at this
    exact notMem_erase _ _ this
  let I := B ∩ C
  have di : D ⊆ I := subset_inter db dc
  have ib : I ⊆ B := inter_subset_left
  have ic : I ⊆ C := inter_subset_right
  have lo := card_le_card di
  have hi : I.card < 7 := by
    by_contra! n
    exact eq ((eq_of_subset_of_card_le ib (cx.1.le.trans n)).symm.trans
      (eq_of_subset_of_card_le ic (cy.1.le.trans n)))
  rw [d] at lo
  have iunion : I.biUnion id ⊆ D.biUnion id ∪ (I \ D).biUnion id := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    by_cases ld : l ∈ D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,ld,pl⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,ld⟩,pl⟩)
  have isize : ((I \ D).biUnion id).card ≤ (I.card-4)*4 := by
    have v : ((I \ D).biUnion id).card ≤ ∑ l ∈ I \ D,l.card := card_biUnion_le
    have w := v.trans (sum_le_sum (g:=fun _ => 4) (fun l hl =>
      small l (ib (mem_sdiff.mp hl).1) (mem_sdiff.mp hl).2))
    rwa [sum_const,smul_eq_mul,card_sdiff_of_subset di,d] at w
  let J := (B \ I) ×ˢ (C \ I)
  have sub : A \ {x,y} ⊆ I.biUnion id ∪ J.biUnion (fun p => p.1 ∩ p.2) := by
    intro p hp
    obtain ⟨pa,n⟩ := mem_sdiff.mp hp
    simp only [mem_insert,mem_singleton,not_or] at n
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (show p ∈ B.biUnion id from cx.2.2.symm ▸ mem_erase.mpr ⟨n.1,pa⟩)
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (show p ∈ C.biUnion id from cy.2.2.symm ▸ mem_erase.mpr ⟨n.2,pa⟩)
    by_cases li : l ∈ I
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,li,pl⟩)
    by_cases ti : t ∈ I
    · exact mem_union_left _ (mem_biUnion.mpr ⟨t,ti,pt⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨(l,t),mem_product.mpr
      ⟨mem_sdiff.mpr ⟨hl,li⟩,mem_sdiff.mpr ⟨ht,ti⟩⟩,mem_inter.mpr ⟨pl,pt⟩⟩)
  have per (p) (hp : p ∈ J) : (p.1 ∩ p.2).card ≤ 1 := by
    obtain ⟨bl,cl⟩ := mem_product.mp hp
    obtain ⟨h,n⟩ := mem_sdiff.mp bl
    have k := (mem_sdiff.mp cl).1
    exact (cx.2.1 _ h).overlap (cy.2.1 _ k) fun e => n (mem_inter.mpr ⟨h,e.symm ▸ k⟩)
  have z := sum_le_sum per
  rw [sum_const,smul_eq_mul,show J.card=(7-I.card)*(7-I.card) from by
    unfold J;rw [card_product,card_sdiff_of_subset ib,card_sdiff_of_subset ic,cx.1,cy.1]] at z
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_le_card iunion).trans (card_union_le _ _)) (card_biUnion_le.trans z)))
  have r := card_sdiff_add_card_inter A {x,y}
  have f := (card_le_card (show A ∩ {x,y} ⊆ {x,y} from inter_subset_right)).trans (card_insert_le x {y})
  rw [card_singleton] at f
  rw [gc.1] at r
  interval_cases I.card <;> omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
lemma cross_pair (cov : IsCover A x B) (el : ∀ l ∈ E,IsLine A l ∧ l.card=6)
    (n : E.card=4) (three : (B ∩ E).card=3) :
    ∃ a ∈ E,∃ b ∈ E,a ≠ b ∧ ¬ Disjoint a b := by
  obtain ⟨a,ae,ab⟩ := exists_mem_notMem_of_card_lt_card (show (B ∩ E).card < E.card from by omega)
  have na : a ∉ B := fun h => ab (mem_inter.mpr ⟨h,ae⟩)
  obtain ⟨al,sz⟩ := el a ae
  by_contra! all
  have sub : a.erase x ⊆ (B \ (B ∩ E)).biUnion (fun t => a ∩ t) := by
    intro y hy
    obtain ⟨n,ya⟩ := mem_erase.mp hy
    obtain ⟨t,tb,yt⟩ := mem_biUnion.mp
      (show y ∈ B.biUnion id from cov.2.2.symm ▸ mem_erase.mpr ⟨n,al.sub ya⟩)
    have ne : t ∉ B ∩ E := fun h => disjoint_left.mp
      (all a ae t (mem_inter.mp h).2 (fun eq => na (eq.symm ▸ tb))) ya yt
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨tb,ne⟩,mem_inter.mpr ⟨ya,yt⟩⟩
  have cost (t) (ht : t ∈ B \ (B ∩ E)) : (a ∩ t).card ≤ 1 :=
    al.overlap (cov.2.1 t (mem_sdiff.mp ht).1) (fun eq => na (eq.symm ▸ (mem_sdiff.mp ht).1))
  have k := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum cost))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset inter_subset_left,cov.1,three] at k
  by_cases kx : x ∈ a
  · rw [card_erase_of_mem kx] at k;omega
  rw [erase_eq_of_notMem kx] at k;omega

lemma triple_misses (gc : IsGC 7 A) (xa : x ∈ A) (cov : IsCover A x B)
    (cap : ∀ l ∈ B,l.card ≤ 6)
    (db : D ⊆ B) (n : D.card=4) (small : ∀ l ∈ B,l ∉ D → l.card ≤ 4)
    (fa : t ∈ D) (size : t.card=5) (da : a ∈ D) (db' : b ∈ D)
    (ab : a ≠ b) (meet : ¬ Disjoint a b) : False := by
  have upper : (∑ l ∈ B,l.card) ≤ 35 := by
    have rest := sum_le_sum (s:=B \ D) (g:=fun _ => 4)
      (fun l hl => small l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset db,cov.1,n] at rest
    have r := sum_le_sum (s:=D.erase t) (g:=fun _ => 6)
      (fun l hl => cap _ (db (mem_erase.mp hl).2))
    rw [sum_const,smul_eq_mul,card_erase_of_mem fa,n] at r
    rw [← sum_sdiff db,← add_sum_erase _ _ fa,size]
    omega
  have eq : (B.biUnion id).card = ∑ l ∈ B,l.card := by
    refine le_antisymm card_biUnion_le ?_
    rw [cov.2.2,card_erase_of_mem xa,gc.1]
    exact upper
  have h := db da
  have i : B.biUnion id = a ∪ (B.erase a).biUnion id := by
    conv => lhs;rw [← insert_erase h]
    rw [biUnion_insert,id_eq]
  rw [i,← add_sum_erase _ _ h] at eq
  have m : (a ∩ (B.erase a).biUnion id).Nonempty := by
    have p : (a ∩ b).Nonempty := nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr meet)
    obtain ⟨z,hz⟩ := p
    exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_biUnion.mpr
      ⟨b,mem_erase.mpr ⟨Ne.symm ab,db db'⟩,(mem_inter.mp hz).2⟩⟩⟩
  have o := card_pos.mpr m
  have p := card_union_add_card_inter a ((B.erase a).biUnion id)
  have v : ((B.erase a).biUnion id).card ≤ ∑ l ∈ B.erase a,l.card := card_biUnion_le
  omega

lemma codes (gc : IsGC 7 A) (za : Z ⊆ A) (cov : ∀ x ∈ Z,IsCover A x (S x))
    (cap : ∀ x ∈ Z,∀ l ∈ S x,l.card ≤ 6)
    (small : ∀ x ∈ Z,∀ l ∈ S x,l ∉ E → l ∉ F → l.card ≤ 4)
    (el : ∀ l ∈ E,IsLine A l ∧ l.card=6)
    (fs : ∀ l ∈ F,l.card=5)
    (ne : E.card=4) (nf : F.card=2)
    (four : ∀ x ∈ Z,(S x ∩ E).card + (S x ∩ F).card=4)
    (three : ∀ x ∈ Z,3 ≤ (S x ∩ E).card) : Z.card ≤ 5 := by
  let D := fun x => (S x ∩ E) ∪ (S x ∩ F)
  have size (x) (hx : x ∈ Z) : (D x).card=4 := by
    unfold D
    rw [card_union_of_disjoint _]
    · exact four x hx
    apply disjoint_left.mpr
    intro l hl hf
    have := (el l (mem_inter.mp hl).2).2
    have := fs l (mem_inter.mp hf).2
    omega
  have sub (x) : D x ⊆ S x := union_subset inter_subset_left inter_subset_left
  have tiny (x) (hx : x ∈ Z) (l) (hl : l ∈ S x) (n : l ∉ D x) : l.card ≤ 4 :=
    small _ hx l hl (fun h => n (mem_union_left _ (mem_inter.mpr ⟨hl,h⟩)))
      (fun h => n (mem_union_right _ (mem_inter.mpr ⟨hl,h⟩)))
  have uniq : Set.InjOn D ↑Z := by
    intro x hx y hy eq
    have u : ((D x).biUnion id).card ≤ 24 := by
      have b : ((D x).biUnion id).card ≤ ∑ l ∈ D x,l.card := card_biUnion_le
      have v := b.trans (sum_le_sum (g:=fun _ => 6) (fun l hl => cap _ hx l (sub x hl)))
      rw [sum_const,smul_eq_mul,size x hx] at v
      exact v
    exact shared_four gc (za hx) (za hy) (cov _ hx) (cov _ hy) (sub x) (eq.symm ▸ sub y)
      (size _ hx) u (tiny x hx)
  rw [← card_image_of_injOn uniq]
  have all (x) (hx : x ∈ Z) (n : (S x ∩ E).card ≠ 3) : D x=E := by
    have k := three x hx
    have z := four x hx
    have e : S x ∩ E = E := eq_of_subset_of_card_le inter_subset_right (by omega)
    have f : S x ∩ F = ∅ := card_eq_zero.mp (by omega)
    unfold D
    rw [e,f,union_empty]
  by_cases exists3 : ∃ x ∈ Z,(S x ∩ E).card=3
  · obtain ⟨x,hx,u⟩ := exists3
    obtain ⟨a,ae,b,be,ab,meet⟩ := cross_pair (cov _ hx) el ne u
    let W := ({a,b} : Finset (Finset Point)) ×ˢ F
    let J := W.image (fun p => insert p.2 (E.erase p.1))
    have inc : Z.image D ⊆ insert E J := by
      intro K hk
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
      by_cases r : (S y ∩ E).card=3
      · have o := four y hy
        obtain ⟨l,f⟩ := card_eq_one.mp (show (S y ∩ F).card=1 by omega)
        have h : l ∈ S y ∩ F := by rw [f];simp
        have miss : ∃ v ∈ ({a,b} : Finset (Finset Point)),v ∈ E ∧ v ∉ S y ∩ E := by
          by_cases ha : a ∈ S y ∩ E
          · refine ⟨b,by simp,be,?_⟩
            intro hb
            exact triple_misses gc (za hy) (cov y hy) (cap y hy) (sub y) (size _ hy)
              (tiny y hy) (mem_union_right _ h) (fs l (mem_inter.mp h).2)
              (mem_union_left _ ha) (mem_union_left _ hb) ab meet
          exact ⟨a,by simp,ae,ha⟩
        obtain ⟨v,hv,ve,vm⟩ := miss
        have eq : S y ∩ E = E.erase v := by
          apply eq_of_subset_of_card_le
          · exact fun u hu => mem_erase.mpr ⟨fun e => vm (e ▸ hu),(mem_inter.mp hu).2⟩
          rw [card_erase_of_mem ve,ne,r]
        refine mem_insert_of_mem (mem_image.mpr ⟨(v,l),mem_product.mpr ⟨hv,(mem_inter.mp h).2⟩,?_⟩)
        simp [D,f,eq]
      rw [all _ hy r]
      simp
    have v := (card_le_card inc).trans (card_insert_le E J)
    have k : J.card ≤ W.card := card_image_le
    have w : W.card = 4 := by unfold W;rw [card_product,card_pair ab,nf]
    omega
  have inc : Z.image D ⊆ {E} := by
    intro K hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    exact mem_singleton.mpr (all _ hy fun h => exists3 ⟨y,hy,h⟩)
  exact (card_le_card inc).trans (by rw [card_singleton];decide)
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
lemma core_valency (g : G.card = 4)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : Z = A \ G.biUnion fun R => A \ R.biUnion id) :
    ∀ p ∈ A, 3 + (if p ∈ Z then 1 else 0) ≤ ((G.biUnion id).filter fun l => p ∈ l).card := by
  intro p hp
  let H := G.filter fun R => p ∈ R.biUnion id
  have lower : 3 + (if p ∈ Z then 1 else 0) ≤ H.card := by
    by_cases z : p ∈ Z
    · rw [if_pos z]
      have eq : H = G := by
        apply filter_true_of_mem
        intro R hr
        by_contra miss
        rw [core] at z
        exact (mem_sdiff.mp z).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨hp,miss⟩⟩)
      rw [eq,g]
    rw [if_neg z]
    have bound : (G.filter fun R => p ∉ R.biUnion id).card ≤ 1 := by
      apply card_le_one.mpr
      intro R hr Q hq
      obtain ⟨hr,mr⟩ := mem_filter.mp hr
      obtain ⟨hq,mq⟩ := mem_filter.mp hq
      by_contra n
      exact disjoint_left.mp (sep R hr Q hq n).2 (mem_sdiff.mpr ⟨hp,mr⟩) (mem_sdiff.mpr ⟨hp,mq⟩)
    have e : H.card + (G.filter fun R => p ∉ R.biUnion id).card = G.card :=
      card_filter_add_card_filter_not ..
    omega
  have pick (R : Finset (Finset Point)) (h : R ∈ H) : ∃ a ∈ R, p ∈ a :=
    mem_biUnion.mp (mem_filter.mp h).2
  choose! f hf pf using pick
  have inj : Set.InjOn f H := by
    intro R hr Q hq e
    by_contra n
    exact disjoint_left.mp (sep R (mem_filter.mp hr).1 Q (mem_filter.mp hq).1 n).1
      (hf _ hr) (e.symm ▸ hf _ hq)
  have sub : H.image f ⊆ (G.biUnion id).filter fun a => p ∈ a := by
    intro a ha
    obtain ⟨R,hr,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨R,(mem_filter.mp hr).1,hf R hr⟩,pf R hr⟩
  have v := card_le_card sub
  rw [card_image_of_injOn inj] at v
  exact lower.trans v

lemma ext_holes (ms : C.card=20) (carrier : ∀ l ∈ C,IsLine A l)
    (ex : ∀ t ∈ E,IsLine A t ∧ t.card=6 ∧ t ∉ C)
    (base : ∀ p ∈ A,3 ≤ (C.filter fun l => p ∈ l).card) :
    ((C ×ˢ E).filter fun p => Disjoint p.1 p.2).card ≤ 2*E.card := by
  have low (t) (ht : t ∈ E) : 18 ≤ ∑ l ∈ C,(l ∩ t).card := by
    have v := sum_le_sum (s:=t) (fun x hx => base x ((ex _ ht).1.sub hx))
    rw [sum_const,smul_eq_mul,(ex t ht).2.1,FourFam.occ] at v
    exact v
  have h := sum_le_sum low
  rw [sum_const,smul_eq_mul,sum_comm] at h
  have upper : ∑ p ∈ C ×ˢ E, (p.1 ∩ p.2).card + ((C ×ˢ E).filter
      (fun p => Disjoint p.1 p.2)).card ≤ (C ×ˢ E).card := by
    rw [card_filter,← sum_add_distrib,card_eq_sum_ones]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hl,ht⟩ := mem_product.mp hp
    split
    · rename_i d
      rw [disjoint_iff_inter_eq_empty.mp d,card_empty]
    have n : p.1 ≠ p.2 := fun e => (ex p.2 ht).2.2 (e ▸ hl)
    exact (carrier _ hl).overlap (ex p.2 ht).1 n
  rw [sum_product,card_product,ms] at upper
  change (∑ l ∈ C, ∑ t ∈ E, (l ∩ t).card) + ((C ×ˢ E).filter (fun p => Disjoint p.1 p.2)).card ≤ 20*E.card at upper
  omega

lemma six_aggregate (gc : IsGC 7 A) (za : Z ⊆ A) (zs : Z.card=12)
    (cov : ∀ x ∈ Z,IsCover A x (S x))
    (cap : ∀ x ∈ Z,∀ l ∈ S x,l.card ≤ 6)
    (small : ∀ x ∈ Z,∀ l ∈ S x,l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (pair : ∀ x ∈ Z,∀ a ∈ S x ∩ C,∀ b ∈ S x ∩ C,a ≠ b → ¬ Disjoint a b)
    (el : ∀ l ∈ E,IsLine A l ∧ l.card=6)
    (fs : ∀ l ∈ F,l.card=5)
    (cost : (∑ x ∈ Z,(S x ∩ C).card) ≤ 16)
    (ee : (∑ x ∈ Z,(S x ∩ E).card) ≤ 7 * E.card)
    (ff : (∑ x ∈ Z,(S x ∩ F).card) ≤ 4 * F.card)
    (hh : (∑ x ∈ Z,∑ l ∈ S x ∩ C,holes E l) ≤ 2 * E.card)
    (ne : E.card≤4)
    (m0 : E.card+F.card ≤ 13) (m1 : 1≤E.card → E.card+F.card ≤ 12)
    (m2 : 2≤E.card → E.card+F.card ≤ 9) (m3 : 3≤E.card → E.card+F.card ≤ 7)
    (m4 : 4≤E.card → E.card+F.card ≤ 6) : False := by
  have basic (x) (hx : x ∈ Z) :=
    simple_cost gc (za hx) (cov _ hx) (small _ hx) (cap _ hx) fs
  have anchor (x) (hx : x ∈ Z) (n : (S x ∩ C).card ≠ 0) :
      6 ≤ (S x ∩ C).card + (S x ∩ E).card + (S x ∩ F).card + (∑ l ∈ S x ∩ C,holes E l) := by
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    exact (anchor_cost gc (za hx) (cov _ hx) (small _ hx) (cap _ hx) fs (pair _ hx) ha).trans
      (Nat.add_le_add_left (min_le_right ..) _)
  have initial (x) (hx : x ∈ Z) :
      18 ≤ 3*(S x ∩ C).card + 5*(S x ∩ E).card + 3*(S x ∩ F).card + (∑ l ∈ S x ∩ C,holes E l) := by
    have s := basic x hx
    by_cases n : (S x ∩ C).card = 0
    · omega
    have h := anchor x hx n
    have k : 6 ≤ (S x ∩ C).card + 2*(S x ∩ E).card + (S x ∩ F).card := by
      obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
      have v := (anchor_cost gc (za hx) (cov _ hx) (small _ hx) (cap _ hx) fs (pair _ hx) ha).trans
        (Nat.add_le_add_left (min_le_left ..) _)
      omega
    omega
  have z := sum_le_sum initial
  rw [sum_const,smul_eq_mul,zs,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,← mul_sum] at z
  have no_one : E.card ≠ 1 := by
    intro one
    have stronger (x) (hx : x ∈ Z) :
        12 ≤ 2*(S x ∩ C).card + 3*(S x ∩ E).card + 2*(S x ∩ F).card + (∑ l ∈ S x ∩ C,holes E l) := by
      by_cases n : (S x ∩ C).card = 0
      · have := basic x hx
        have : (S x ∩ E).card ≤ E.card := card_le_card inter_subset_right
        omega
      have := initial x hx
      have := anchor x hx n
      omega
    have j := sum_le_sum stronger
    rw [sum_const,smul_eq_mul,zs,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
      ← mul_sum,← mul_sum] at j
    omega
  have edge : E.card=4 ∧ F.card=2 := by omega
  let exc := fun x => (S x ∩ C).card=0 ∧ (S x ∩ E).card + (S x ∩ F).card=4
  have bound : (Z.filter exc).card ≤ 5 := by
    refine codes gc (Subset.trans (filter_subset _ _) za)
      (fun x hx => cov x (mem_filter.mp hx).1) (fun x hx => cap x (mem_filter.mp hx).1)
      ?_ el fs edge.1 edge.2 (fun x hx => (mem_filter.mp hx).2.2) ?_
    · intro x hx l hl
      refine small x (mem_filter.mp hx).1 l hl ?_
      intro c
      have pos := card_pos.mpr (show (S x ∩ C).Nonempty from ⟨l,mem_inter.mpr ⟨hl,c⟩⟩)
      exact Nat.ne_of_gt pos (mem_filter.mp hx).2.1
    intro x hx
    obtain ⟨hx,n,w⟩ := mem_filter.mp hx
    have := basic x hx
    omega
  have final (x) (hx : x ∈ Z) :
      18 ≤ 3*(S x ∩ C).card + 4*(S x ∩ E).card + 3*(S x ∩ F).card +
        2*(∑ l ∈ S x ∩ C,holes E l) + 3*(if exc x then 1 else 0) := by
    have w := initial x hx
    by_cases n : (S x ∩ C).card = 0
    · have := basic x hx
      have f : (S x ∩ F).card ≤ F.card := card_le_card inter_subset_right
      unfold exc
      split <;> omega
    have h := anchor x hx n
    omega
  have v := sum_le_sum final
  simp only [sum_const,smul_eq_mul,zs,sum_add_distrib,← mul_sum] at v
  rw [card_filter] at bound
  unfold exc at v
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
set_option maxHeartbeats 2000000 in
theorem seven_exists : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e m h d nv budget geometry ne known many info
  by_contra no
  let C := G.biUnion id
  have dense (R) (hr : R ∈ G) : DenseFamily X R := by
    obtain ⟨l,f,t⟩ := (fam R).mp hr
    exact ⟨f,l,t⟩
  have cap7 : Capped X 7 := fun u hu => cap _ ⟨u,hu,rfl⟩
  have cap6 (l) (hl : IsLine X l) : l.card ≤ 6 := by
    have z := hl.le cap7
    have w : l.card ≠ 7 := fun n => no ⟨l,all l hl n⟩
    omega
  have bound (R) (hr : R ∈ G) (l) (hl : l ∈ R) := cap6 _ ((dense R hr).2.1 l hl)
  have row (R) (hr : R ∈ G) := row_sixes (dense _ hr) (bound _ hr)
  have six (l) (hl : l ∈ C) : l.card=6 := by
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp hl
    exact (row _ hr).1 l lr
  have carrier (l) (hl : l ∈ C) : IsLine X l := by
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp hl
    exact (dense _ hr).2.1 l lr
  have ds : (G : Set (Finset P)).PairwiseDisjoint id := fun R hr Q hq n => (sep R hr Q hq n).1
  have nc : C.card=20 := by
    unfold C
    rw [card_biUnion ds]
    change ∑ R ∈ G,R.card=20
    rw [sum_congr rfl (g:=fun _ => 5) (fun R hr => (dense R hr).1),sum_const,smul_eq_mul,g]
  have zx : Z ⊆ X := sdiff_subset
  have core (R) (hr : R ∈ G) : Z ⊆ R.biUnion id := by
    intro y hy
    by_contra n
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨zx hy,n⟩⟩)
  have rows : (∑ l ∈ C,(l ∩ Z).card) ≤ 48 := by
    unfold C
    rw [sum_biUnion ds]
    have k := sum_le_sum (s:=G) (g:=fun _ => Z.card)
      (fun R hr => (row _ hr).2 Z (core _ hr))
    rw [sum_const,smul_eq_mul,g,zs] at k
    exact k
  choose! T cov using fun (x : Point) (hx : x ∈ X) => obtain_cover gc hx
  have one (l) (hl : l ∈ C) : (Z.filter fun x => l ∈ T x).card ≤ 1 := by
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp hl
    have mx : M R ⊆ users X T l := by
      intro y hy
      have yy := (mem_sdiff.mp hy).1
      obtain ⟨c,a,b⟩ := cov y yy
      exact mem_filter.mpr ⟨yy,(small R hr).2.2.2 y hy (T y) c a b lr⟩
    have dis : Disjoint (M R) (Z.filter fun x => l ∈ T x) :=
      disjoint_left.mpr fun x hx z => (mem_sdiff.mp hx).2 (core _ hr (mem_filter.mp z).1)
    have u := card_le_card (union_subset mx (show (Z.filter fun x => l ∈ T x) ⊆ users X T l from
      fun x hx => mem_filter.mpr ⟨zx (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
    have sz : (M R).card=6 := by
      unfold M
      rw [card_sdiff_of_subset (dense _ hr).sub,(dense _ hr).2.2,gc.1]
    have n := Demand.ext_six_cap gc cap7 low cov (carrier l hl) (six l hl)
    rw [card_union_of_disjoint dis,sz] at u
    exact Nat.le_of_add_le_add_left (u.trans n)
  have count : (∑ x ∈ Z,(T x ∩ C).card) ≤ 16 := by
    have byLine (l) (hl : l ∈ C) :
        3*(Z.filter fun x => l ∈ T x).card ≤ (l ∩ Z).card := by
      have n := one _ hl
      by_cases k : 0 < (Z.filter fun x => l ∈ T x).card
      · obtain ⟨x,hx⟩ := card_pos.mp k
        obtain ⟨xz,lx⟩ := mem_filter.mp hx
        have w := three_core (Z:=Z) gc g dense sep (fun R hr => core _ hr xz)
          (cov _ (zx xz)) hl lx (six l hl) rfl
        omega
      omega
    have z := (sum_le_sum byLine).trans rows
    rw [← mul_sum] at z
    have eq : ∑ x ∈ Z,(T x ∩ C).card = ∑ l ∈ C,(Z.filter fun x => l ∈ T x).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
    rw [eq]
    omega
  have ext (k) (l) (hl : l ∈ E k) : IsLine X l ∧ l.card=k ∧ l ∉ C := by
    obtain ⟨u,n⟩ := mem_sdiff.mp hl
    obtain ⟨s,d⟩ := mem_filter.mp u
    exact ⟨(mem_filter.mp s).2,d,n⟩
  have sixes : (∑ x ∈ Z,(T x ∩ E 6).card) ≤ 7 * (E 6).card :=
    Demand.count (S:=T) (fun l hl => (card_le_card inter_subset_left).trans
      (Demand.ext_six_cap gc cap7 low cov (ext _ _ hl).1 (ext _ _ hl).2.1)) zx
  have fives : (∑ x ∈ Z,(T x ∩ E 5).card) ≤ 4 * (E 5).card :=
    Demand.count (S:=T) (fun l hl => (card_le_card inter_subset_left).trans
      (Demand.five gc low fam cov (ext _ _ hl).1 (ext _ _ hl).2.1 (ext _ _ hl).2.2)) zx
  have base := core_valency (A:=X) (Z:=Z) g sep rfl
  have k := ext_holes nc carrier (ext 6) (fun p hp => le_trans (Nat.le_add_right ..) (base p hp))
  have hh := holes_sum_cap (Z:=Z) (S:=T) k (fun l hl _ => one l hl)
  have below : e ≤ h := Nat.le_add_left _ _
  refine six_aggregate (S:=T) gc zx zs (fun x hx => cov x (zx hx))
    (fun x hx l hl => cap6 l ((cov x (zx hx)).2.1 l hl)) ?_ ?_
    (fun l hl => ⟨(ext _ _ hl).1,(ext _ _ hl).2.1⟩) (fun l hl => (ext _ _ hl).2.1)
    count sixes fives hh ne info.1 (fun z => info.2.1 (z.trans below))
    (fun z => info.2.2.1 (z.trans below)) (fun z => info.2.2.2.1 (z.trans below))
    (fun z => info.2.2.2.2.1 (z.trans below))
  · intro x hx l hl nc ns nf
    have al := (cov x (zx hx)).2.1 l hl
    have test (k) (s : l.card=k) : l ∈ E k :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr al.sub,al⟩,s⟩,nc⟩
    have n6 : l.card ≠ 6 := fun h => ns (test 6 h)
    have n5 : l.card ≠ 5 := fun h => nf (test 5 h)
    have := cap6 _ al
    omega
  intro x hx a ha b hb n
  exact six_pair gc low dense sep (fun R hr => core _ hr hx) (cov _ (zx hx)) six ha hb n
end FamilyGrid
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := FamilyGrid.seven_exists
