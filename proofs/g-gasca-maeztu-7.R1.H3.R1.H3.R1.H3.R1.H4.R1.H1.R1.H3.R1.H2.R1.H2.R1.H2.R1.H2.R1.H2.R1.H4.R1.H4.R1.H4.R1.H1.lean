import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Two disjoint seven-point carriers

We count carrier usage in the twelve core covers. The disjoint pair
leaves room for at most thirteen uses of six-point carriers. A joint
use of both sevens forces an exterior line with few users. A separate
intersection estimate handles covers with no carrier factors.

Interpolation, growth and user counts are adapted from the public proof
of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Arrangement, face-count and rectangular rank
lemmas are adapted from @drdedge, lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The original degree-seven statement is by @thatoneguy006.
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

theorem common_factor_count {A : Finset Point}
    {x y : Point} (hx : x ∈ A) (ne : x ≠ y) {S T : Finset (Finset Point)}
    (hs : IsCover A x S) (ht : IsCover A y T) : (S ∩ T).card ≤ 6 := by
  have sub : S ∩ T ⊆ S := inter_subset_left
  have sub' : S ∩ T ⊆ T := inter_subset_right
  by_contra! gt
  have es := eq_of_subset_of_card_le sub (by rw [hs.1]; omega)
  have et := eq_of_subset_of_card_le sub' (by rw [ht.1]; omega)
  have eq : A.erase x = A.erase y := by
    rw [← hs.2.2, ← ht.2.2, es.symm.trans et]
  have m : x ∈ A.erase y := mem_erase.mpr ⟨ne,hx⟩
  rw [← eq] at m
  exact notMem_erase _ _ m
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
def cost (l : Finset Point) : ℕ :=
  (if l.card = 3 then 2 else 0) + (if l.card = 4 then 7 else 0) +
  (if l.card = 5 then 13 else 0) + (if l.card = 6 then 20 else 0)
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

theorem split_dvd {F : Finset (Finset Point)} {f : Finset Point → Curve}
    (pr : ∀ t ∈ F, Prime (f t)) {c : Curve} (d : c ∣ ∏ t ∈ F, f t) :
    ∃ G ⊆ F, Associated c (∏ t ∈ G, f t) := by
  induction F using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty] at d
    exact ⟨∅,Subset.rfl,by rw [prod_empty]; exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one d)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha] at d
    obtain ⟨c₁,c₂,h₁,h₂,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨G,sub,as⟩ := ih (fun t ht => pr t (mem_insert_of_mem ht)) h₂
    rcases (pr a (mem_insert_self ..)).irreducible.dvd_iff.mp h₁ with un | eq
    · exact ⟨G,sub.trans (subset_insert ..),((associated_isUnit_mul_left_iff un).mpr (Associated.refl _)).trans as⟩
    refine ⟨insert a G,insert_subset_insert _ sub,?_⟩
    rw [prod_insert (fun m => ha (sub m))]
    exact eq.symm.mul_mul as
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

theorem assoc_facts {F P : Curve} (nz : P ≠ 0) (as : Associated F P) :
    F.totalDegree = P.totalDegree ∧ (∀ p, valAt p F = 0 ↔ valAt p P = 0) := by
  obtain ⟨w,hw⟩ := as.dvd
  obtain ⟨v,hv⟩ := as.symm.dvd
  have nF : F ≠ 0 := fun e => nz (by rw [hw,e,zero_mul])
  have nw : w ≠ 0 := fun e => nz (by rw [hw,e,mul_zero])
  have nv : v ≠ 0 := fun e => nF (by rw [hv,e,mul_zero])
  have a := (congrArg totalDegree hw).trans (totalDegree_mul_of_isDomain nF nw)
  have b := (congrArg totalDegree hv).trans (totalDegree_mul_of_isDomain nz nv)
  exact ⟨by omega,fun p => ⟨fun z => by rw [hw,map_mul,z,zero_mul],
    fun z => by rw [hv,map_mul,z,zero_mul]⟩⟩

theorem Eqs.split (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {F : Curve} (d : F ∣ lp u T) :
    ∃ G ⊆ T, G.card = F.totalDegree ∧ (∀ p ∈ A, valAt p F = 0 ↔ p ∈ G.biUnion id) ∧
      ∀ t ∈ G, form (u t) ∣ F := by
  obtain ⟨G,sub,as⟩ := split_dvd (F := T) (f := fun t => form (u t)) (c := F)
    (fun t ht => form_prime (hu t (lines t ht)).1) d
  have good : ∀ t ∈ G, proper (u t) := fun t ht => (hu t (lines t (sub ht))).1
  have nz : lp u G ≠ 0 := prod_ne_zero_iff.mpr fun t ht => form_ne_zero (good t ht)
  obtain ⟨a,b⟩ := assoc_facts (P := lp u G) nz as
  have n : (lp u G).totalDegree = G.card := partner_product good
  refine ⟨G,sub,n.symm.trans a.symm,?_,?_⟩
  · intro p hp
    exact (b p).trans (hu.zero (fun t ht => lines t (sub ht)) hp)
  intro t ht
  have one : form (u t) ∣ lp u G := dvd_prod_of_mem _ ht
  exact one.trans as.symm.dvd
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

theorem seven_profile (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i) (up : ∀ i, Up (V i) ≤ V (i+1))
    (top : finrank K (V 7) = 7) (many : 10 ≤ ∑ i ∈ Finset.range 7, finrank K (V i))
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    (∃ g : K[X], 1 ≤ g.natDegree ∧ ∀ p ∈ V 6, g ∣ p) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 11 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 3 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 6) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 10 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 2 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 5) := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩ := six
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  have h5 := step 5
  have h6 := step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos : 0 < finrank K (V 6) := by by_contra! hn; omega
  have last := h6 pos
  by_cases hi : finrank K (V 6) = 6
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  by_cases five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1
  · have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
    have eq : Up (V 5) = V 6 := Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩ := equality (V 5) five.1 (bd 5) (by omega)
    have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧ q.natDegree ≤ g.natDegree + finrank K (V 5) := by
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
    exact Or.inl ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical

theorem users_growth {A : Finset Point} (h : IsGC 7 A)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (non : (users A S l).Nonempty) :
    let R := A \ (l ∪ users A S l)
    ∃ m b : ℝ, (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
      (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧ finrank ℝ (V m b R 7) = l.card ∧
      (∀ d, ∑ i ∈ range (d+1), finrank ℝ (V m b R i) = finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6) = (users A S l).card ∧ (∃ p ∈ V m b R 6, p.natDegree = 6) ∧
      ∀ g : ℝ[X], (∀ p ∈ V m b R 6, g ∣ p) → ∃ W : Finset (Finset Point),
        g.natDegree + 1 ≤ W.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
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
  have px (y) (hy : y ∈ U) : (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 := user_product cov m b line hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top : finrank ℝ (V m b R 7) = l.card := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht : t ∈ (S x).erase l) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six : (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht : t ∈ (S x).erase l) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d => slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd => ?_⟩
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g)
    (fun y hy => dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩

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

theorem seven_caps {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) (many : 10 ≤ (users A S l).card) :
    let R := A \ (l ∪ users A S l)
    (∃ W, l ∈ W ∧ W.card = 3 ∧ MaxUnion A W ∧ users A S l = A \ W.biUnion id ∧
      (users A S l).card = 15) ∨
    ((users A S l).card = 11 ∧ finrank ℝ (I R 3) = 1 ∧ finrank ℝ (I R 4) = 3 ∧
      finrank ℝ (I R 5) = 6) ∨
    ((users A S l).card = 10 ∧ (finrank ℝ (I R 3) = 0 ∧ finrank ℝ (I R 4) = 2 ∧
      finrank ℝ (I R 5) = 5 ∨ ∃ N ≠ l, ∀ x ∈ users A S l, N ∈ S x)) := by
  intro R
  have non : (users A S l).Nonempty := card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩ := users_growth h S cov hl non
  have s6 := sum 6
  rcases BinaryGrowth.seven_profile _ bd up (top.trans sz) (by rw [s6,six]; exact many) poly with
    ⟨g,dg,dv⟩ | p | p
  · obtain ⟨W,c,lW,co⟩ := fac g dv
    by_cases ten : (users A S l).card = 10
    · right; right
      obtain ⟨N,hN,ne⟩ := exists_mem_ne (show 1 < W.card by omega) l
      exact ⟨ten,Or.inr ⟨N,ne,fun x hx => co x hx hN⟩⟩
    left
    obtain ⟨E,lE,mE,cE,eq,u⟩ := excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz]; simp [tri]; omega)
    have c3 : E.card = 3 := by
      rcases cE with e | e
      · exfalso
        have k : E.card = 2 := by omega
        have a := mE.2
        have b := (card_biUnion_le (s := E) (t := id)).trans
          (sum_le_sum fun t ht => (mE.1 t ht).le cap)
        rw [sum_const,smul_eq_mul,k] at b
        rw [k] at a
        simp [tri] at a
        omega
      · omega
    exact ⟨E,lE,c3,mE,eq,by rw [u,c3]⟩
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inl p)
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inr ⟨p.1,Or.inl p.2⟩)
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

theorem common_rest {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ}
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty) :
    let U := A.filter fun x => W ⊆ S x
    let D := A \ (W.biUnion id ∪ U)
    (∀ t ∈ W, IsLine A t) ∧ (∀ y ∈ D, ¬ CanSep d D y) ∧
    (∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card + U.card ≤ tri d) ∧
    (W.biUnion id).card + U.card + D.card = 36 := by
  intro U D
  let Z := W.biUnion id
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
  refine ⟨lines,fun y hy sep => ?_,fun E ED sep => ?_,?_⟩
  · have rest (z) (hz : z ∈ A \ Z) (nd : z ∉ D) : CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  · have dis : Disjoint E U := disjoint_left.mpr fun y a b =>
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
  · have dis : Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    change Z.card + U.card + D.card = 36
    omega

theorem peel_dep {D : Finset Point} {d : ℕ} (dep : ∀ y ∈ D, ¬ CanSep (d+1) D y) (v : Equation) :
    ∀ y ∈ D.filter (fun p => ¬ through v p), ¬ CanSep d (D.filter fun p => ¬ through v p) y := by
  rintro y hy ⟨G,dg,yg,zg⟩
  obtain ⟨yD,yv⟩ := mem_filter.mp hy
  refine dep y yD ⟨form v * G,(totalDegree_mul ..).trans (by have := form_degree v; omega),?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero (fun e => yv ((form_through ..).mp e)) yg
  · intro z hz ne
    rw [map_mul]
    by_cases t : through v z
    · rw [(form_through ..).mpr t,zero_mul]
    · rw [zg z (mem_filter.mpr ⟨hz,t⟩) ne,mul_zero]

theorem peel_sep {E T : Finset Point} {d : ℕ} {v : Equation} (off : ∀ y ∈ E, ¬ through v y)
    (on : ∀ y ∈ T, through v y) (sep : ∀ y ∈ E, CanSep d E y) (few : T.card ≤ d+2) :
    ∀ y ∈ E ∪ T, CanSep (d+1) (E ∪ T) y := by
  have a (y) (hy : y ∈ E) : CanSep (d+1) (E ∪ T) y := by
    obtain ⟨G,dg,yg,zg⟩ := sep y hy
    refine ⟨form v * G,(totalDegree_mul ..).trans (by have := form_degree v; omega),?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => off y hy ((form_through ..).mp e)) yg
    · intro z hz ne
      rw [map_mul]
      rcases mem_union.mp hz with t | t
      · rw [zg z t ne,mul_zero]
      · rw [(form_through ..).mpr (on z t),zero_mul]
  intro y hy
  rcases mem_union.mp hy with t | t
  · exact a y t
  refine canSep_of_rest hy (Y := T) (fun z hz nz => a z ((mem_union.mp hz).resolve_right nz)) ?_
  obtain ⟨G,p,q,r⟩ := small_separator (d := d+1) (notMem_erase y T)
    (by rw [card_erase_of_mem t]; omega)
  exact ⟨G,p,q,fun z hz ne => r z (mem_erase.mpr ⟨ne,hz⟩)⟩

theorem fixed_boundary {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ} (two : 2 ≤ d)
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : (A.filter fun x => W ⊆ S x).card + 2*d + 1 = tri d) :
    ∃ E, W ⊆ E ∧ E.card = W.card + 2 ∧ MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id := by
  obtain ⟨lines,dep,indep,count⟩ := common_rest h cov size non
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  change ∀ y ∈ D, ¬ CanSep d D y at dep
  change ∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card + U.card ≤ tri d at indep
  change Z.card + U.card + D.card = 36 at count
  change U.card + 2*d + 1 = tri d at big
  have capW := union_lines_capacity h (by omega : W.card ≤ 7) lines
  rw [show 7-W.card = d by omega] at capW
  change Z.card + tri d ≤ 36 at capW
  obtain ⟨x,hx⟩ := non
  obtain ⟨xa,xW⟩ := mem_filter.mp hx
  obtain ⟨c7,ls,eq⟩ := cov x xa
  obtain ⟨t,ht,three⟩ : ∃ t ∈ S x \ W, 3 ≤ (t ∩ D).card := by
    by_contra! few
    have sub : D ⊆ (S x \ W).biUnion fun t => t ∩ D := by
      intro y hy
      obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
      have : y ∈ (S x).biUnion id := by
        rw [eq]
        exact mem_erase.mpr ⟨fun e => yn (mem_union_right _ (e ▸ hx)),ya⟩
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tW => yn (mem_union_left _
        (mem_biUnion.mpr ⟨t,tW,yt⟩))⟩,mem_inter.mpr ⟨yt,hy⟩⟩
    have a := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht => by
      have := few t ht; omega)
    rw [card_sdiff_of_subset xW,c7,show 7-W.card = d by omega] at a
    omega
  obtain ⟨tS,tW⟩ := mem_sdiff.mp ht
  obtain ⟨v,pv,tv⟩ := ls t tS
  obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
  let D' := D.filter fun p => ¬ through v p
  have onv {p} (hp : p ∈ t) : through v p := by rw [tv] at hp; exact (mem_filter.mp hp).2
  obtain ⟨T,TD,Tc⟩ := exists_subset_card_eq three
  have few (E) (ED : E ⊆ D') (sep : ∀ y ∈ E, CanSep e E y) : E.card ≤ 2*e := by
    have off (y) (hy : y ∈ E) : ¬ through v y := (mem_filter.mp (ED hy)).2
    have on (y) (hy : y ∈ T) : through v y := onv (mem_inter.mp (TD hy)).1
    have s := indep (E ∪ T) (union_subset (ED.trans (filter_subset ..))
      (TD.trans inter_subset_right)) (peel_sep off on sep (by omega))
    rw [card_union_of_disjoint (disjoint_left.mpr fun y a b => off y a (on y b))] at s
    omega
  have tl : IsLine A t := ls t tS
  have step : tri e + (e+2) = tri (e+1) := by
    have a : (e+1+2)*(e+1+1) = (e+2)*(e+1) + 2*(e+2) := by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  have dZ : Disjoint Z D := disjoint_left.mpr fun y a b =>
    (mem_sdiff.mp b).2 (mem_union_left _ a)
  rcases D'.eq_empty_or_nonempty with em | nonD
  · exfalso
    have cap := union_lines_capacity h (W := insert t W)
      (by rw [card_insert_of_notMem tW]; omega) (fun s hs => by
        rcases mem_insert.mp hs with rfl | m
        exacts [tl,lines s m])
    rw [card_insert_of_notMem tW,show 7-(W.card+1) = e by omega] at cap
    have sub : Z ∪ D ⊆ (insert t W).biUnion id := by
      intro y hy
      rw [biUnion_insert]
      rcases mem_union.mp hy with a | a
      · exact mem_union_right _ a
      · refine mem_union_left _ (?_ : y ∈ t)
        rw [tv]
        refine mem_filter.mpr ⟨(mem_sdiff.mp a).1,?_⟩
        by_contra n
        exact notMem_empty y (em ▸ mem_filter.mpr ⟨a,n⟩)
    have := card_le_card sub
    rw [card_union_of_disjoint dZ] at this
    omega
  obtain ⟨w,pw,on,_⟩ := collinear_of_dependent nonD (peel_dep dep v) few
  let N := lineSet A w
  have DA : D ⊆ A := sdiff_subset
  have DN : D' ⊆ N := fun y hy => mem_filter.mpr ⟨DA (mem_filter.mp hy).1,on y hy⟩
  obtain ⟨y,hy⟩ := nonD
  obtain ⟨yD,yv⟩ := mem_filter.mp hy
  have nt : N ∉ insert t W := by
    intro m
    rcases mem_insert.mp m with e | m
    · exact yv (onv (e ▸ DN hy))
    · exact disjoint_left.mp dZ (mem_biUnion.mpr ⟨N,m,DN hy⟩) yD
  have cE : (insert N (insert t W)).card = W.card + 2 := by
    rw [card_insert_of_notMem nt,card_insert_of_notMem tW]
  have lE (s) (hs : s ∈ insert N (insert t W)) : IsLine A s := by
    rcases mem_insert.mp hs with rfl | m
    · exact ⟨w,pw,rfl⟩
    rcases mem_insert.mp m with rfl | m
    exacts [tl,lines s m]
  have cap := union_lines_capacity h (by omega) lE
  have sub : Z ∪ D ⊆ (insert N (insert t W)).biUnion id := by
    intro y hy
    rw [biUnion_insert,biUnion_insert]
    rcases mem_union.mp hy with a | a
    · exact mem_union_right _ (mem_union_right _ a)
    by_cases n : through v y
    · refine mem_union_right _ (mem_union_left _ (?_ : y ∈ t))
      rw [tv]
      exact mem_filter.mpr ⟨DA a,n⟩
    · exact mem_union_left _ (DN (mem_filter.mpr ⟨a,n⟩))
  have low := card_le_card sub
  rw [card_union_of_disjoint dZ] at low
  obtain ⟨f,rfl⟩ : ∃ f, e = f+1 := ⟨e-1,by omega⟩
  have step' : tri f + (f+2) = tri (f+1) := by
    have a : (f+1+2)*(f+1+1) = (f+2)*(f+1) + 2*(f+2) := by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  rw [cE,show 7-(W.card+2) = f by omega] at cap
  have m : MaxUnion A (insert N (insert t W)) :=
    ⟨lE,by rw [cE,show 7-(W.card+2) = f by omega]; omega⟩
  have WE : W ⊆ insert N (insert t W) := (subset_insert ..).trans (subset_insert ..)
  refine ⟨_,WE,cE,m,?_⟩
  obtain ⟨c,use⟩ := m.off_users h cov (by omega)
  refine (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
    ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) ?_).symm
  rw [c,cE,show 7-(W.card+2) = f by omega]
  change U.card ≤ _
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem pairing_rank {D : Finset Point} {a b : ℕ} (dep : ∀ y ∈ D, ¬ CanSep (a+b) D y) :
    tri a + tri b ≤ D.card + finrank ℝ (I D a) + finrank ℝ (I D b) := by
  let M := LinearMap.range (samples D (a+b))
  let e : ↥D → (↥D → ℝ) := fun y => Pi.single y 1
  have ne (y : ↥D) : M.mkQ (e y) ≠ 0 := by
    intro z
    obtain ⟨G,hG⟩ := (Submodule.Quotient.mk_eq_zero M).mp z
    refine dep y.val y.property ⟨G.val,(mem_restrictTotalDegree _ _ _).mp G.property,?_,?_⟩
    · have := congrFun hG y
      change valAt y.val G.val = _ at this
      rw [this]
      simp [e]
    · intro w hw nw
      have := congrFun hG ⟨w,hw⟩
      change valAt w G.val = _ at this
      rw [this]
      exact Pi.single_eq_of_ne (fun q => nw (congrArg Subtype.val q)) _
  obtain ⟨φ,hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun y => M.mkQ (e y)) ne
  let ψ : (↥D → ℝ) →ₗ[ℝ] ℝ := φ.comp M.mkQ
  let B : (↥D → ℝ) →ₗ[ℝ] Module.Dual ℝ (↥D → ℝ) := (LinearMap.mul ℝ (↥D → ℝ)).compr₂ ψ
  have Bv (f g : ↥D → ℝ) : B f g = ψ (f*g) := rfl
  have inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext y
    have z : B f (e y) = 0 := by rw [hf]; rfl
    have s : f * e y = f y • e y := by
      ext w
      by_cases q : w = y
      · subst q; simp [e]
      · simp [e,q]
    rw [Bv,s,map_smul,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_right (hφ y)
  have sub : (LinearMap.range (samples D a)).map B ≤
      (LinearMap.range (samples D b)).dualAnnihilator := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨q,rfl⟩
    rw [Bv]
    have m : samples D a p * samples D b q ∈ M :=
      ⟨⟨p.val*q.val,(mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul ..).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).mp p.property)
        ((mem_restrictTotalDegree _ _ _).mp q.property)))⟩,by
          ext w; exact map_mul (valAt w.val) p.val q.val⟩
    change φ (M.mkQ _) = 0
    rw [show M.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero M).mpr m,map_zero]
  have r := Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective B inj _).finrank_eq] at r
  have s := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (samples D b))
  rw [finrank_pi,Fintype.card_coe] at s
  have na := (samples D a).finrank_range_add_finrank_ker
  have nb := (samples D b).finrank_range_add_finrank_ker
  rw [dim_space] at na nb
  change _ + finrank ℝ (I D a) = tri a at na
  change _ + finrank ℝ (I D b) = tri b at nb
  omega

theorem users_single (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :
    (A.filter fun x => {l} ⊆ S x) = users A S l := by
  ext x; simp [users]

theorem line_rest {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (non : (users A S l).Nonempty) :
    let D := A \ (l ∪ users A S l)
    IsLine A l ∧ (∀ y ∈ D, ¬ CanSep 6 D y) ∧
    (∀ E ⊆ D, (∀ y ∈ E, CanSep 6 E y) → E.card + (users A S l).card ≤ 28) ∧
    l.card + (users A S l).card + D.card = 36 := by
  have k := common_rest h cov (W := {l}) (d := 6) (by simp) (by rwa [users_single])
  rw [users_single,singleton_biUnion] at k
  exact ⟨k.1 l (mem_singleton_self l),k.2⟩

theorem ten_users {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) (ten : (users A S l).card = 10) :
    ∃ E, l ∈ E ∧ E.card = 4 ∧ MaxUnion A E ∧ users A S l = A \ E.biUnion id := by
  rcases seven_caps h cap cov hl sz ten.ge with ⟨_,_,_,_,_,p⟩ | p | ⟨_,p | ⟨N,ne,co⟩⟩
  · omega
  · omega
  · obtain ⟨_,dep,_,count⟩ := line_rest h cov (l := l) (card_pos.mp (by omega))
    have := pairing_rank (a := 3) (b := 3) dep
    rw [p.1] at this
    simp only [tri] at this
    omega
  · have eq : (A.filter fun x => {l,N} ⊆ S x) = users A S l := by
      ext x
      refine ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 (by simp)⟩,
        fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,fun t ht => ?_⟩⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (mem_filter.mp hx).2
      · rw [mem_singleton.mp ht]; exact co x hx
    have two : ({l,N} : Finset (Finset Point)).card = 2 := card_pair ne.symm
    obtain ⟨E,WE,c,m,off⟩ := fixed_boundary h cov (W := {l,N}) (d := 5) (by omega) (by omega)
      (by rw [eq]; exact card_pos.mp (by omega)) (by rw [eq,ten])
    exact ⟨E,WE (by simp),by omega,m,eq ▸ off⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem private_count {A D : Finset Point} {d : ℕ} (sub : D ⊆ A) (dep : ∀ y ∈ D, ¬ CanSep d D y)
    {G : Finset (Finset Point)} (lines : ∀ t ∈ G, IsLine A t) (few : G.card ≤ d)
    (non : (D \ G.biUnion id).Nonempty) : d + 2 ≤ (D \ G.biUnion id).card + G.card := by
  by_contra! small
  obtain ⟨y,hy⟩ := non
  obtain ⟨yD,yn⟩ := mem_sdiff.mp hy
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have on (t) (ht : t ∈ G) {p : Point} (hp : p ∈ A) : p ∈ t ↔ through (u t) p := by
    conv_lhs => rw [(hu t (lines t ht)).2]
    simp [lineSet,hp]
  obtain ⟨T,dT,yT,zT⟩ := small_separator (d := d-G.card) (notMem_erase y (D \ G.biUnion id))
    (by rw [card_erase_of_mem hy]; omega)
  refine dep y yD ⟨(∏ t ∈ G, form (u t)) * T,?_,?_,?_⟩
  · have b : (∏ t ∈ G, form (u t)).totalDegree ≤ G.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := G) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans (by omega)
  · rw [map_mul,map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun t ht e => yn ?_) yT
    exact mem_biUnion.mpr ⟨t,ht,(on t ht (sub yD)).mpr ((form_through ..).mp e)⟩
  · intro z hz ne
    rw [map_mul]
    by_cases m : z ∈ G.biUnion id
    · obtain ⟨t,ht,zt⟩ := mem_biUnion.mp m
      rw [map_prod,prod_eq_zero ht ((form_through ..).mpr ((on t ht (sub hz)).mp zt)),zero_mul]
    · rw [zT z (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hz,m⟩⟩),mul_zero]

theorem private_sum {D : Finset Point} {G : Finset (Finset Point)} {c : ℕ}
    (cover : D ⊆ G.biUnion id) (big : ∀ t ∈ G, c ≤ (D \ (G.erase t).biUnion id).card) :
    G.card*c ≤ D.card ∧ (G.card*c = D.card → ∀ t ∈ G, (t ∩ D).card = c) := by
  let P := fun t => D \ (G.erase t).biUnion id
  have PD (t) : P t ⊆ D := sdiff_subset
  have own {t y} (ht : t ∈ G) (hy : y ∈ P t) {s} (hs : s ∈ G) (ys : y ∈ s) : s = t := by
    by_contra ne
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,hs⟩,ys⟩)
  have Pt {t} (ht : t ∈ G) : P t ⊆ t := fun y hy => by
    obtain ⟨s,hs,ys⟩ := mem_biUnion.mp (cover (PD t hy))
    exact own ht hy hs ys ▸ ys
  have dis : (G : Set (Finset Point)).PairwiseDisjoint P := fun s hs t ht ne =>
    disjoint_left.mpr fun y a b => ne (own ht b hs (Pt hs a))
  have sum := card_biUnion dis
  have sub : G.biUnion P ⊆ D := biUnion_subset.mpr fun t _ => PD t
  have le := card_le_card sub
  have low := sum_le_sum big
  rw [sum_const,smul_eq_mul] at low
  change _ ≤ ∑ t ∈ G, (P t).card at low
  refine ⟨by omega,fun eq t ht => ?_⟩
  have all := eq_of_subset_of_card_le sub (by omega)
  have e : t ∩ D = P t := by
    ext y
    refine ⟨fun hy => ?_,fun hy => mem_inter.mpr ⟨Pt ht hy,PD t hy⟩⟩
    obtain ⟨yt,yD⟩ := mem_inter.mp hy
    rw [← all] at yD
    obtain ⟨s,hs,ys⟩ := mem_biUnion.mp yD
    exact own hs ys ht yt ▸ ys
  rw [e]
  refine le_antisymm ?_ (big t ht)
  by_contra! gt
  have := sum_lt_sum big ⟨t,ht,gt⟩
  rw [sum_const,smul_eq_mul] at this
  change _ < ∑ t ∈ G, (P t).card at this
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_many {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) (used : 10 ≤ (users A S l).card) :
    (users A S l).card = 11 := by
  rcases seven_caps h cap cov hl sz used with ⟨W,_,cW,m,_,_⟩ | p | ⟨ten,_⟩
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp cW
    have la := m.1 a (by simp)
    have lb := m.1 b (by simp)
    have lc := m.1 c (by simp)
    have ca := la.le cap
    have cb := lb.le cap
    have cc := lc.le cap
    have total := m.2
    rw [cW] at total
    have eq : (a ∪ (b ∪ c)).card + 15 = 36 := by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x := card_union_add_card_inter a (b ∪ c)
    have y := card_union_add_card_inter b c
    have dis : Disjoint a (b ∪ c) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩ := disjoint_union_right.mp dis
    exact (three a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))).elim
  · exact p.1
  · obtain ⟨E,_,size,m,_⟩ := ten_users h cap cov hl sz ten
    have low := m.2
    rw [size] at low
    have bad := four E m.1 size.le
    change _ + 10 = 36 at low
    omega

theorem pencil_cross_bound {A : Finset Point} {R Q : Finset (Finset Point)}
    (lines : ∀ t ∈ R, IsLine A t) (lines' : ∀ t ∈ Q, IsLine A t)
    (apart : Disjoint R Q) :
    (R.biUnion id ∩ Q.biUnion id).card ≤ R.card * Q.card := by
  let f := fun p : Finset Point × Finset Point => p.1 ∩ p.2
  have sub : R.biUnion id ∩ Q.biUnion id ⊆ (R ×ˢ Q).biUnion f := by
    intro x hx
    obtain ⟨xr,xq⟩ := mem_inter.mp hx
    obtain ⟨r,hr,xr⟩ := mem_biUnion.mp xr
    obtain ⟨q,hq,xq⟩ := mem_biUnion.mp xq
    exact mem_biUnion.mpr ⟨(r,q),mem_product.mpr ⟨hr,hq⟩,mem_inter.mpr ⟨xr,xq⟩⟩
  have one : ∀ p ∈ R ×ˢ Q, (f p).card ≤ 1 := by
    rintro ⟨r,q⟩ hp
    obtain ⟨hr,hq⟩ := mem_product.mp hp
    exact (lines _ hr).overlap (lines' _ hq)
      (fun e => disjoint_left.mp apart hr (e.symm ▸ hq))
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum one).trans (by simp)))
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

theorem seven (gc : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ x ∈ A, IsCover A x (S x))
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (flat : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (line : IsLine A l) (sz : l.card = 7) {M : Finset Point} (m : M.card = 6)
    (miss : M ⊆ users A S l) (off : Disjoint M Z) : (users A S l ∩ Z).card ≤ 5 := by
  have hi : (users A S l).card ≤ 11 := by
    by_contra! many
    have := pencil_many gc cap cov low flat line sz (by omega)
    omega
  have inc : M ∪ (users A S l ∩ Z) ⊆ users A S l := union_subset miss inter_subset_left
  have h := card_le_card inc
  rw [card_union_of_disjoint (off.mono_right inter_subset_right),m] at h
  omega
end Demand
end OMA.S_g_gasca_maeztu_7
end

section
open Finset
open scoped Classical
namespace FourGrid
variable {α : Type} [DecidableEq α]

theorem bound_on_lines {C : Finset α} {D : Finset (Finset α)}
    (sub : C ⊆ D.biUnion id) (one : ∀ a ∈ D, (C ∩ a).card ≤ 1) :
    C.card ≤ D.card := by
  have sb : C ⊆ D.biUnion (fun a => C ∩ a) := by
    intro x hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp (sub hx)
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hx,xa⟩⟩
  calc
    _ ≤ _ := card_le_card sb
    _ ≤ ∑ a ∈ D, (C ∩ a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ D, 1 := sum_le_sum one
    _ = D.card := by simp

theorem forced {D : Finset (Finset α)} {Z : Finset α}
    (size : D.card = 5) (cover : Z ⊆ D.biUnion id)
    {K : Finset (Finset α)} (kd : K ⊆ D)
    (small : ∀ a ∈ K, (Z ∩ a).card ≤ 1) :
    let P := Z ∩ K.biUnion id
    P.card ≤ K.card ∧
    ∀ C : Finset α, (∀ a ∈ D, (C ∩ a).card ≤ 1) →
      (C ∩ Z).card + K.card ≤ 5 + (C ∩ P).card := by
  intro P
  constructor
  · apply bound_on_lines (show P ⊆ K.biUnion id from inter_subset_right)
    intro a ha
    exact (card_le_card (inter_subset_inter_right (show P ⊆ Z from inter_subset_left))).trans
      (small a ha)
  intro C hc
  let B := (C ∩ Z) \ (C ∩ P)
  have sub : B ⊆ (D \ K).biUnion id := by
    intro x hx
    obtain ⟨xz,np⟩ := mem_sdiff.mp hx
    obtain ⟨xc,xz⟩ := mem_inter.mp xz
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp (cover xz)
    refine mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun ak => np ?_⟩,xa⟩
    exact mem_inter.mpr ⟨xc,mem_inter.mpr ⟨xz,mem_biUnion.mpr ⟨a,ak,xa⟩⟩⟩
  have bd := bound_on_lines sub (by
    intro a ha
    have bs : B ⊆ C := sdiff_subset.trans inter_subset_left
    exact (card_le_card (inter_subset_inter_right bs)).trans (hc a (mem_sdiff.mp ha).1))
  have sz : B.card + (C ∩ P).card = (C ∩ Z).card :=
    card_sdiff_add_card_eq_card (inter_subset_inter_left (show P ⊆ Z from inter_subset_left))
  have := card_sdiff_add_card_eq_card kd
  omega

theorem pair {D : Finset (Finset α)} {Z : Finset α}
    (size : D.card = 5) (cover : Z ⊆ D.biUnion id)
    {K : Finset (Finset α)} (kd : K ⊆ D)
    (small : ∀ a ∈ K, (Z ∩ a).card ≤ 1)
    {C E : Finset α}
    (hc : ∀ a ∈ D, (C ∩ a).card ≤ 1)
    (he : ∀ a ∈ D, (E ∩ a).card ≤ 1)
    (one : (C ∩ E).card ≤ 1) :
    (C ∩ Z).card + (E ∩ Z).card + K.card ≤ 11 := by
  let P := Z ∩ K.biUnion id
  obtain ⟨p,h⟩ := forced size cover kd small
  have c := h C hc
  have e := h E he
  have u : ((C ∩ P) ∪ (E ∩ P)).card ≤ K.card :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans p
  have v : ((C ∩ P) ∩ (E ∩ P)).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans one
  have := card_union_add_card_inter (C ∩ P) (E ∩ P)
  change (C ∩ Z).card + K.card ≤ 5 + (C ∩ P).card at c
  change (E ∩ Z).card + K.card ≤ 5 + (E ∩ P).card at e
  omega

theorem charges {D A : Finset (Finset α)} (ad : A ⊆ D)
    (meet : ∀ a ∈ A, ∃ b ∈ D, b ∉ A ∧ ¬ Disjoint a b) :
    (D.biUnion id).card + A.card ≤ ∑ l ∈ D, l.card := by
  let B := D \ A
  let Y := B.biUnion id
  have occ : ∀ a ∈ A, (a \ Y).card + 1 ≤ a.card := by
    intro a ha
    obtain ⟨b,hb,bn,ne⟩ := meet a ha
    obtain ⟨p,pa,pb⟩ := not_disjoint_iff.mp ne
    have py : p ∈ Y := mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,bn⟩,pb⟩
    have pos : 0 < (a ∩ Y).card := card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,py⟩⟩
    have := card_sdiff_add_card_inter a Y
    omega
  have sub : D.biUnion id ⊆ Y ∪ A.biUnion (fun a => a \ Y) := by
    intro p hp
    by_cases py : p ∈ Y
    · exact mem_union_left _ py
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
    have aa : a ∈ A := by
      by_contra no
      exact py (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,pa⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,aa,mem_sdiff.mpr ⟨pa,py⟩⟩)
  have size : (D.biUnion id).card ≤ (∑ l ∈ B, l.card) + ∑ l ∈ A, (l \ Y).card :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have sum := sum_le_sum occ
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sum
  rw [← sum_sdiff ad]
  unfold B at size
  omega

theorem avoid_seven {X a b : Finset α} {S : Finset (Finset α)} {x : α}
    (sub : b ⊆ X) (seven : b.card = 7) (s : S.card = 7)
    (cov : S.biUnion id = X.erase x) (used : a ∈ S)
    (meet : ∀ l ∈ S, (b ∩ l).card ≤ 1) (dj : Disjoint a b) : x ∈ b := by
  by_contra n
  have sb : b ⊆ (S.erase a).biUnion id := by
    intro p pb
    have px : p ∈ S.biUnion id := by
      rw [cov]
      exact mem_erase.mpr ⟨by rintro rfl; exact n pb,sub pb⟩
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp px
    refine mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨?_,hl⟩,pl⟩
    rintro rfl
    exact disjoint_left.mp dj pl pb
  have u := bound_on_lines sb (fun l hl => meet l (mem_erase.mp hl).2)
  rw [seven,card_erase_of_mem used,s] at u
  omega

theorem six_alone {D S : Finset (Finset α)}
    (cap : ∀ l ∈ D, l.card ≤ 7)
    (thin : (S ∩ D).card ≤ 2 ∧ ((S ∩ D).card = 2 → ((S ∩ D).biUnion id).card = 14))
    {a : Finset α} (ad : a ∈ D) (used : a ∈ S) (six : a.card = 6) :
    ∀ b ∈ D, b ≠ a → b ∉ S := by
  intro b bd ba bs
  have sub : ({b,a} : Finset (Finset α)) ⊆ S ∩ D := by
    exact insert_subset (mem_inter.mpr ⟨bs,bd⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨used,ad⟩))
  have eq := eq_of_subset_of_card_le sub ((show (S ∩ D).card ≤ 2 from thin.1).trans
    (by simp [ba]))
  have h := thin.2 (by rw [← eq]; simp [ba])
  rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at h
  have := card_union_le b a
  have := cap b bd
  omega

theorem six_cost {D U K : Finset (Finset α)} {Z : Finset α}
    (ud : U ⊆ D) (kd : K ⊆ D) (uk : Disjoint U K)
    (choice : ∀ a ∈ U, ∃ x ∈ Z, ∀ b ∈ K, Disjoint a b → x ∈ b)
    (distinct : ∀ b ∈ K, (U.filter fun a => Disjoint a b).card ≤ 1)
    (price : ℕ) (total : (∑ l ∈ D, l.card) ≤ (D.biUnion id).card + price) :
    (K.Nonempty → U.card ≤ 1 + price) ∧
    (U.Nonempty → K.card ≤ 1 + price) ∧
    (2 ≤ U.card → K.card ≤ price) := by
  have charge (A : Finset (Finset α)) (ad : A ⊆ D)
      (meet : ∀ a ∈ A, ∃ b ∈ D, b ∉ A ∧ ¬ Disjoint a b) : A.card ≤ price := by
    have h := charges ad meet
    omega
  have many (h : 2 ≤ U.card) (b : Finset α) (hb : b ∈ K) : ∃ a ∈ U, ¬ Disjoint a b := by
    by_contra! all
    have e := distinct b hb
    rw [filter_true_of_mem all] at e
    omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,hb⟩
    let A := U.filter fun a => ¬ Disjoint a b
    have t : A.card ≤ price := by
      apply charge _ ((filter_subset _ _).trans ud)
      intro a ha
      exact ⟨b,kd hb,fun h => disjoint_left.mp uk (mem_filter.mp h).1 hb,(mem_filter.mp ha).2⟩
    have h := distinct b hb
    have e := card_filter_add_card_filter_not (s := U) (fun a => Disjoint a b)
    unfold A at t
    omega
  · rintro ⟨a,ha⟩
    obtain ⟨x,_,hx⟩ := choice a ha
    have na : a ∉ K := disjoint_left.mp uk ha
    by_cases has : ∃ t ∈ K, x ∈ t
    · obtain ⟨t,ht,xt⟩ := has
      have e : (K.erase t).card ≤ price := by
        apply charge _ ((erase_subset ..).trans kd)
        intro b hb
        obtain ⟨_,bk⟩ := mem_erase.mp hb
        by_cases ab : Disjoint a b
        · exact ⟨t,kd ht,notMem_erase _ _,fun dj => disjoint_left.mp dj (hx b bk ab) xt⟩
        exact ⟨a,ud ha,fun e => na (mem_erase.mp e).2,fun dj => ab dj.symm⟩
      rw [card_erase_of_mem ht] at e
      omega
    · have e : K.card ≤ price := by
        apply charge K kd
        intro b hb
        exact ⟨a,ud ha,na,fun dj => has ⟨b,hb,hx b hb dj.symm⟩⟩
      omega
  · intro h
    apply charge K kd
    intro b hb
    obtain ⟨a,ha,ab⟩ := many h b hb
    exact ⟨a,ud ha,disjoint_left.mp uk ha,fun dj => ab dj.symm⟩

theorem used_sixes {D : Finset (Finset α)} {X Z : Finset α} {S : α → Finset (Finset α)}
    (sub : ∀ l ∈ D, l ⊆ X)
    (cap : ∀ l ∈ D, l.card ≤ 7)
    (small : ∀ b ∈ D, b.card = 7 → (Z ∩ b).card ≤ 1)
    (cov : ∀ x ∈ Z, (S x).card = 7 ∧ (S x).biUnion id = X.erase x)
    (meet : ∀ x ∈ Z, ∀ b ∈ D, ∀ l ∈ S x, b ≠ l → (b ∩ l).card ≤ 1)
    (thin : ∀ x ∈ Z, ((S x) ∩ D).card ≤ 2 ∧
      (((S x) ∩ D).card = 2 → (((S x) ∩ D).biUnion id).card = 14))
    (price : ℕ) (low : price ≤ 1)
    (total : (∑ l ∈ D, l.card) ≤ (D.biUnion id).card + price) :
    let U := D.filter fun a => a.card = 6 ∧ ∃ x ∈ Z, a ∈ S x
    let K := D.filter fun b => b.card = 7
    (1 ≤ K.card → U.card ≤ 1 + price) ∧
    (2 ≤ K.card → U.card ≤ price) ∧
    (3 ≤ K.card → U.card = 0) := by
  intro U K
  have uk : Disjoint U K := by
    refine disjoint_left.mpr fun a u k => ?_
    have six := (mem_filter.mp u).2.1
    have seven := (mem_filter.mp k).2
    omega
  have disj (a) (au : a ∈ U) (x) (xz : x ∈ Z) (used : a ∈ S x)
      (b) (bk : b ∈ K) (dj : Disjoint a b) : x ∈ b := by
    obtain ⟨bd,seven⟩ := mem_filter.mp bk
    obtain ⟨ad,six,_⟩ := mem_filter.mp au
    have ba : b ≠ a := by rintro rfl; omega
    have n := six_alone cap (thin x xz) ad used six b bd ba
    exact avoid_seven (sub b bd) seven (cov x xz).1 (cov x xz).2 used
      (fun l hl => meet x xz b bd l hl (fun e => n (e.symm ▸ hl))) dj
  have choose (a) (au : a ∈ U) : ∃ x ∈ Z, ∀ b ∈ K, Disjoint a b → x ∈ b := by
    obtain ⟨x,hx,u⟩ := (mem_filter.mp au).2.2
    exact ⟨x,hx,disj a au x hx u⟩
  have distinct (b) (bk : b ∈ K) : (U.filter fun a => Disjoint a b).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨au,ab⟩ := mem_filter.mp ha
    obtain ⟨cu,cb⟩ := mem_filter.mp hc
    obtain ⟨ad,six,x,hx,u⟩ := mem_filter.mp au
    obtain ⟨cd,_,y,hy,v⟩ := mem_filter.mp cu
    have xy := card_le_one.mp (small b (mem_filter.mp bk).1 (mem_filter.mp bk).2)
      x (mem_inter.mpr ⟨hx,disj a au x hx u b bk ab⟩)
      y (mem_inter.mpr ⟨hy,disj c cu y hy v b bk cb⟩)
    subst y
    by_contra ne
    exact six_alone cap (thin x hx) ad u six c cd (Ne.symm ne) v
  obtain ⟨h₁,h₂,h₃⟩ := six_cost (U := U) (K := K) (filter_subset _ _) (filter_subset _ _) uk choose distinct price total
  refine ⟨fun h => h₁ (card_pos.mp h),?_,?_⟩
  · intro h
    by_contra! large
    have := h₂ (card_pos.mp (by omega : 0 < U.card))
    have := h₃ (by omega : 2 ≤ U.card)
    omega
  · intro h
    by_contra! large
    have := h₂ (card_pos.mp (by omega : 0 < U.card))
    omega
end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {R W : Finset (Finset Point)}

theorem poly_ten (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (pair : W.card = 2) : (A.filter fun x => W ⊆ S x).card ≤ 10 := by
  by_contra! big
  obtain ⟨E,sub,sz,m,_⟩ := fixed_union h cov (W := W) (by omega)
    (card_pos.mp (by omega)) (by rw [pair]; norm_num [tri]; omega)
  have lo := card_le_card sub
  have total := m.2
  by_cases eq : E.card = 2
  · rw [eq] at total
    have le := calc
      (E.biUnion id).card ≤ ∑ t ∈ E, t.card := card_biUnion_le
      _ ≤ ∑ _t ∈ E, 7 := sum_le_sum fun t ht => (m.1 t ht).le cap
      _ = 14 := by rw [sum_const,smul_eq_mul,eq]
    change _ + 21 = 36 at total
    omega
  have cW : E.card = 3 := by omega
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp cW
  have la := m.1 a (by simp)
  have lb := m.1 b (by simp)
  have lc := m.1 c (by simp)
  have ca := la.le cap
  have cb := lb.le cap
  have cc := lc.le cap
  rw [cW] at total
  have exactSize : (a ∪ (b ∪ c)).card + 15 = 36 := by
    simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
  have x := card_union_add_card_inter a (b ∪ c)
  have y := card_union_add_card_inter b c
  have dis : Disjoint a (b ∪ c) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨u,v⟩ := disjoint_union_right.mp dis
  exact three a b c la lb lc (by omega) (by omega) (by omega) u v
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))

theorem poly_pair_unique (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (priv : ∀ t ∈ R, 5 ≤ (t \ (R.erase t).biUnion id).card)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (inside : W ⊆ R) (pair : W.card = 2) (large : (W.biUnion id).card = 14) :
    ((A.filter fun x => W ⊆ S x) ∩ R.biUnion id).card ≤ 1 := by
  let U := A.filter fun x => W ⊆ S x
  let D := A \ (W.biUnion id ∪ U)
  let F := R \ W
  have mu : A \ R.biUnion id ⊆ U :=
    fun p hp => mem_filter.mpr ⟨(mem_sdiff.mp hp).1,inside.trans (force p hp)⟩
  have low := card_le_card mu
  have non : U.Nonempty := card_pos.mp (by omega)
  have high : U.card ≤ 10 := poly_ten h cap cov three pair
  obtain ⟨_,dep,_,size⟩ := common_rest h cov (W := W) (d := 5) (by omega) non
  change (W.biUnion id).card + U.card + D.card = 36 at size
  have f : F.card = 3 := by unfold F; rw [card_sdiff_of_subset inside,count,pair]
  have dr : D ⊆ F.biUnion id := by
    intro p hp
    obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
    have pr : p ∈ R.biUnion id := by
      by_contra no
      exact pn (mem_union_right _ (mu (mem_sdiff.mpr ⟨pa,no⟩)))
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tw =>
      pn (mem_union_left _ (mem_biUnion.mpr ⟨t,tw,pt⟩))⟩,pt⟩
  have big (t) (ht : t ∈ F) : 5 ≤ (D \ (F.erase t).biUnion id).card := by
    obtain ⟨tr,tw⟩ := mem_sdiff.mp ht
    have pnon : (D \ (F.erase t).biUnion id).Nonempty := by
      by_contra no
      have psub : t \ (R.erase t).biUnion id ⊆ U \ (A \ R.biUnion id) := by
        intro p hp
        obtain ⟨pt,other⟩ := mem_sdiff.mp hp
        refine mem_sdiff.mpr ⟨?_,fun q => (mem_sdiff.mp q).2 (mem_biUnion.mpr ⟨t,tr,pt⟩)⟩
        by_contra pu
        apply no
        refine ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(lines _ tr).sub pt,?_⟩,?_⟩⟩
        · intro q
          obtain ⟨v,hv,pv⟩ := mem_biUnion.mp ((mem_union.mp q).resolve_right pu)
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨fun eq => tw (eq ▸ hv),inside hv⟩,pv⟩)
        · intro q
          obtain ⟨v,hv,pv⟩ := mem_biUnion.mp q
          obtain ⟨ne,vf⟩ := mem_erase.mp hv
          exact other (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,(mem_sdiff.mp vf).1⟩,pv⟩)
      have v := (priv _ tr).trans (card_le_card psub)
      rw [card_sdiff_of_subset mu,miss] at v
      omega
    have sz : (F.erase t).card = 2 := by rw [card_erase_of_mem ht,f]
    have v := private_count (A := A) (D := D) sdiff_subset dep (G := F.erase t)
      (fun v hv => lines _ (mem_sdiff.mp (mem_erase.mp hv).2).1) (by omega) pnon
    omega
  have v := (private_sum dr big).1
  have rest : U \ R.biUnion id = A \ R.biUnion id := by
    apply Subset.antisymm
    · exact sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
    · exact fun p hp => mem_sdiff.mpr ⟨mu hp,(mem_sdiff.mp hp).2⟩
  have cc := card_sdiff_add_card_inter U (R.biUnion id)
  rw [rest,miss] at cc
  change (U ∩ R.biUnion id).card ≤ 1
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {X Z : Finset Point} {S : Point → Finset (Finset Point)}
    {D : Finset (Finset Point)}

theorem grid_short (gc : IsGC 7 X) (cap : Capped X 7)
    (low : ∀ W : Finset (Finset Point), (∀ t ∈ W, IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ X, IsCover X x (S x))
    {l : Finset Point} (hl : IsLine X l) (len : l.card = 5 ∨ l.card = 6) :
    (users X S l).card ≤ l.card + 1 := by
  by_contra! big
  obtain ⟨W,lw,m,sz,_,u⟩ := short_caps gc cov hl (by omega) (by
    unfold BinaryGrowth.Excess
    omega)
  have count := m.2
  by_cases k : W.card = 3
  · have all := calc
      (W.biUnion id).card ≤ ∑ t ∈ W, t.card := card_biUnion_le
      _ = l.card + ∑ t ∈ W.erase l, t.card := (add_sum_erase W (fun t => t.card) lw).symm
      _ ≤ l.card + ∑ _t ∈ W.erase l, 7 := Nat.add_le_add_left
        (sum_le_sum fun t ht => (m.1 t (mem_erase.mp ht).2).le cap) _
      _ = l.card + 14 := by rw [sum_const,smul_eq_mul,card_erase_of_mem lw,k]
    rw [k] at count
    change (W.biUnion id).card + 15 = 36 at count
    omega
  by_cases k' : W.card = 4
  · have t := low W m.1 k'.le
    rw [k'] at count
    change (W.biUnion id).card + 10 = 36 at count
    omega
  rw [show W.card = 5 by omega] at u
  change (users X S l).card = 6 at u
  omega

theorem grid_seven (gc : IsGC 7 X) (cap : Capped X 7)
    (flat : ∀ a b c, IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (cov : ∀ x ∈ X, IsCover X x (S x))
    {l : Finset Point} (hl : IsLine X l) (len : l.card = 7) :
    (users X S l).card ≤ 11 := by
  by_contra! big
  rcases seven_caps gc cap cov hl len (by omega) with ⟨W,_,s,m,_⟩|⟨h,_⟩|⟨h,_⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp s
    have la := m.1 a (by simp)
    have lb := m.1 b (by simp)
    have lc := m.1 c (by simp)
    have ca := la.le cap
    have cb := lb.le cap
    have cc := lc.le cap
    have total := m.2
    rw [s] at total
    have exactSize : (a ∪ (b ∪ c)).card + 15 = 36 := by
      simpa only [biUnion_insert,singleton_biUnion,id_eq] using total
    have x := card_union_add_card_inter a (b ∪ c)
    have y := card_union_add_card_inter b c
    have dis : Disjoint a (b ∪ c) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u,v⟩ := disjoint_union_right.mp dis
    exact flat a b c la lb lc (by omega) (by omega) (by omega) u v
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  · omega
  · omega

theorem grid_cap (gc : IsGC 7 X) (cap : Capped X 7)
    (flat : ∀ a b c, IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low : ∀ W : Finset (Finset Point), (∀ t ∈ W, IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (zx : Z ⊆ X) (zd : Z ⊆ D.biUnion id)
    (miss : (X \ D.biUnion id).card = 6) (force : ∀ y ∈ X \ D.biUnion id, D ⊆ S y)
    {l : Finset Point} (hl : IsLine X l) (ld : l ∈ D) (min : 5 ≤ l.card) :
    let f := (Z.filter fun x => l ∈ S x).card
    (l.card = 5 → f = 0) ∧ (l.card = 6 → f ≤ 1) ∧ (l.card = 7 → f ≤ 5) := by
  intro f
  have sub : (X \ D.biUnion id) ∪ (Z.filter fun x => l ∈ S x) ⊆ users X S l := by
    refine union_subset ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩
    · exact fun y hy => mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have n := card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr
    (fun x hx hz => (mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
  change 6 + f ≤ (users X S l).card at n
  by_cases seven : l.card = 7
  · have := grid_seven gc cap flat cov hl seven
    omega
  have lim := hl.le cap
  have := grid_short gc cap low cov hl (by omega)
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7.H1Cap
open Finset
open scoped Classical

section
variable {A : Finset Point} {R : Finset (Finset Point)}

theorem reuse (cap : Capped A 7)
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (big : (R.biUnion id).card = 30)
    {x : Point} (hx : x ∈ R.biUnion id)
    {F : Finset (Finset Point)} (cover : IsCover A x F) :
    (F ∩ R).card ≤ 2 ∧ ((F ∩ R).card = 2 → ((F ∩ R).biUnion id).card = 14) := by
  let I := F ∩ R
  have iR : I ⊆ R := inter_subset_right
  have iF : I ⊆ F := inter_subset_left
  have lt : I.card < 5 := by
    rw [← count]
    refine card_lt_card ⟨iR,?_⟩
    intro hi
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp hx
    have : x ∈ F.biUnion id := mem_biUnion.mpr ⟨l,iF (hi hl),xl⟩
    rw [cover.2.2] at this
    exact notMem_erase _ _ this
  have dis : Disjoint (F \ I) (R \ I) := by
    apply disjoint_left.mpr
    intro t ht hr
    exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp hr).1⟩)
  have cross := pencil_cross_bound (fun t ht => cover.2.1 t (mem_sdiff.mp ht).1)
    (fun t ht => lines t (mem_sdiff.mp ht).1) dis
  rw [card_sdiff_of_subset iF,card_sdiff_of_subset iR,cover.1,count] at cross
  have inc : (R.biUnion id).erase x ⊆ I.biUnion id ∪
      ((F \ I).biUnion id ∩ (R \ I).biUnion id) := by
    intro p hp
    obtain ⟨ne,pr⟩ := mem_erase.mp hp
    by_cases pi : p ∈ I.biUnion id
    · exact mem_union_left _ pi
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pr
    have pf : p ∈ F.biUnion id := by
      rw [cover.2.2]
      exact mem_erase.mpr ⟨ne,(lines l hl).sub pl⟩
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pf
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun z => pi (mem_biUnion.mpr ⟨t,z,pt⟩)⟩,pt⟩,
       mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,fun z => pi (mem_biUnion.mpr ⟨l,z,pl⟩)⟩,pl⟩⟩)
  have low := (card_le_card inc).trans (card_union_le ..)
  rw [card_erase_of_mem hx,big] at low
  have il : ∀ t ∈ I, IsLine A t := fun t ht => lines t (iR ht)
  have max := four I il (by omega)
  have upper : (I.biUnion id).card ≤ I.card * 7 := by
    apply card_biUnion_le.trans
    simpa using (sum_le_sum (s := I) (f := fun t => t.card) (g := fun _ => 7)
      (fun t ht => (il t ht).le cap))
  change I.card ≤ 2 ∧ (I.card = 2 → (I.biUnion id).card = 14)
  have not3 : I.card ≠ 3 := by
    intro n
    have u : (I.biUnion id).card = 21 := by rw [n] at cross upper; omega
    obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp n
    rw [e] at u il
    simp only [biUnion_insert,singleton_biUnion,id_eq] at u
    have la := il a (by simp)
    have lb := il b (by simp)
    have lc := il c (by simp)
    have ca := la.le cap
    have cb := lb.le cap
    have cc := lc.le cap
    have h1 := card_union_add_card_inter a (b ∪ c)
    have h2 := card_union_add_card_inter b c
    have split : Disjoint a (b ∪ c) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨u1,u2⟩ := disjoint_union_right.mp split
    exact three a b c la lb lc (by omega) (by omega) (by omega) u1 u2
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have not4 : I.card ≠ 4 := by intro n; rw [n] at cross; omega
  refine ⟨by omega,?_⟩
  intro n
  rw [n] at cross upper
  omega
end

section
variable {A Z : Finset Point} {G : Finset (Finset (Finset Point))}

theorem count_other (g : G.card = 4) (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
    Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    {l : Finset Point} (own : l ∈ G.biUnion id) :
    (G.filter fun R => l ∉ R).card = 3 := by
  obtain ⟨Q,qg,lq⟩ := mem_biUnion.mp own
  have eq : (G.filter fun R => l ∉ R) = G.erase Q := by
    ext R
    rw [mem_filter,mem_erase]
    constructor
    · rintro ⟨rg,no⟩
      exact ⟨fun e => no (e.symm ▸ lq),rg⟩
    · rintro ⟨ne,rg⟩
      exact ⟨rg,fun lr => disjoint_left.mp (apart R rg Q qg ne).1 lr lq⟩
  rw [eq,card_erase_of_mem qg,g]
end
end OMA.S_g_gasca_maeztu_7.H1Cap
end

section
namespace OMA.S_g_gasca_maeztu_7.Demand
open Finset
open scoped Classical
variable {A Z a : Finset Point} {S : Point → Finset (Finset Point)}
    {G : Finset (Finset (Finset Point))} {B C E F L R : Finset (Finset Point)}

theorem overlap (ab : a ∈ B) (ar : a ∈ R)
    (hit : ∀ t ∈ B, t ∈ C → t ∉ R → (t ∩ a).Nonempty) :
    (B.biUnion id).card + (B ∩ C).card ≤ (∑ t ∈ B, t.card) + (B ∩ R).card := by
  have sub : B.biUnion id ⊆ a ∪ B.biUnion (fun t => t \ a) := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    by_cases ya : y ∈ a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨yt,ya⟩⟩)
  have size := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have one (t) (ht : t ∈ B) :
      (t \ a).card + (if t ∈ C then 1 else 0) + (if t = a then a.card else 0) ≤
        t.card + (if t ∈ R then 1 else 0) := by
    by_cases ta : t = a
    · subst t
      simp [ar]
      split <;> omega
    have eq := card_sdiff_add_card_inter t a
    have pos (c : t ∈ C) (r : t ∉ R) := card_pos.mpr (hit t ht c r)
    split_ifs <;> grind
  have agg := sum_le_sum one
  simp only [sum_add_distrib,sum_ite_eq',if_pos ab,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one] at agg
  omega

theorem paid (gc : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ x ∈ A, IsCover A x (S x))
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (flat : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (d : DenseFamily A R)
    (priv : ∀ t ∈ R, 5 ≤ (t \ (R.erase t).biUnion id).card)
    (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (zx : Z ⊆ A) (zr : Z ⊆ R.biUnion id)
    (two : (R.filter fun l => l.card = 7).card ≤ 2) :
    (Z.filter fun x => (S x ∩ R).card = 2).card ≤ 1 := by
  let W := R.filter fun l => l.card = 7
  let P := Z.filter fun x => (S x ∩ R).card = 2
  have eq (x) (hx : x ∈ P) : S x ∩ R = W ∧ (W.biUnion id).card = 14 := by
    obtain ⟨xz,n⟩ := mem_filter.mp hx
    have big := (H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (zr xz) (cov x (zx xz))).2 n
    obtain ⟨a,b,_,ab⟩ := card_eq_two.mp n
    have sub : S x ∩ R ⊆ W := by
      have ar : a ∈ R := (mem_inter.mp (show a ∈ S x ∩ R by rw [ab]; simp)).2
      have br : b ∈ R := (mem_inter.mp (show b ∈ S x ∩ R by rw [ab]; simp)).2
      have al := (d.2.1 a ar).le cap
      have bl := (d.2.1 b br).le cap
      have u := card_union_le a b
      rw [ab,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
      rw [ab]
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact mem_filter.mpr ⟨ar,by omega⟩
      · exact mem_filter.mpr ⟨br,by omega⟩
    have e := eq_of_subset_of_card_le sub (two.trans n.ge)
    exact ⟨e,e ▸ big⟩
  by_cases q : P.Nonempty
  · obtain ⟨x,hx⟩ := q
    have ww := eq x hx
    have sz : W.card = 2 := ww.1 ▸ (mem_filter.mp hx).2
    have miss : (A \ R.biUnion id).card = 6 := by
      rw [card_sdiff_of_subset d.sub,d.2.2,gc.1]
    have bound := poly_pair_unique gc cap cov flat d.2.1 d.1 priv miss force
      (show W ⊆ R from filter_subset _ _) sz ww.2
    refine le_trans (card_le_card ?_) bound
    intro y hy
    have yz := (mem_filter.mp hy).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨zx yz,by rw [← (eq y hy).1]; exact inter_subset_left⟩,zr yz⟩
  · change P.card ≤ 1
    rw [not_nonempty_iff_eq_empty.mp q,card_empty]
    decide
end OMA.S_g_gasca_maeztu_7.Demand
end

section
namespace FourGrid
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]

theorem no_sevens {D U : Finset (Finset α)} {Z : Finset α}
    (size : D.card = 5) (full : (D.biUnion id).card = 30)
    (cover : Z ⊆ D.biUnion id) (zs : Z.card = 12)
    (cap : ∀ l ∈ D, l.card ≤ 6)
    (ud : U ⊆ D) (active : ∀ l ∈ U, (l ∩ Z).card = 3) :
    U.card ≤ 4 ∧
    (∀ c : Finset α, (∀ a ∈ D, (c ∩ a).card ≤ 1) → (c ∩ Z).card = 5 → U.card ≤ 3) := by
  have tot : (∑ l ∈ D, l.card) ≤ 30 := by
    have s := sum_le_sum cap
    rw [sum_const,smul_eq_mul,size] at s
    exact s
  have dis : (D : Set (Finset α)).PairwiseDisjoint id := by
    intro a ha b hb ne
    by_contra n
    have h := charges (singleton_subset_iff.mpr ha) (by
      intro t ht
      obtain rfl := mem_singleton.mp ht
      exact ⟨b,hb,by simp [Ne.symm ne],n⟩)
    rw [card_singleton] at h
    omega
  have sum : (∑ l ∈ D, (l ∩ Z).card) = 12 := by
    have eq : D.biUnion (fun l => l ∩ Z) = Z := by
      ext x
      constructor
      · intro hx
        obtain ⟨l,_,h⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp h).2
      intro hx
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨xl,hx⟩⟩
    rw [← card_biUnion (show (D : Set (Finset α)).PairwiseDisjoint
      (fun l => l ∩ Z) from fun a ha b hb ne =>
        (dis ha hb ne).mono inter_subset_left inter_subset_left),eq,zs]
  have val : (∑ l ∈ U, (l ∩ Z).card) = U.card * 3 := by
    rw [sum_congr rfl active,sum_const,smul_eq_mul]
  have le := sum_le_sum_of_subset (f := fun l => (l ∩ Z).card) ud
  refine ⟨by omega,?_⟩
  intro c meet five
  have single (a) (ha : a ∈ D) : 1 ≤ (a ∩ Z).card := by
    by_contra! bad
    have alt : c ∩ Z ⊆ (D.erase a).biUnion id := by
      intro p hp
      obtain ⟨_,pz⟩ := mem_inter.mp hp
      obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (cover pz)
      have n : l ≠ a := by
        rintro rfl
        have pos : 0 < (l ∩ Z).card := card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pz⟩⟩
        omega
      exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨n,hl⟩,pl⟩
    have w := bound_on_lines alt (by
      intro l hl
      exact (card_le_card (inter_subset_inter_right (show c ∩ Z ⊆ c from inter_subset_left))).trans
        (meet _ (mem_erase.mp hl).2))
    rw [card_erase_of_mem ha,size,five] at w
    omega
  have rem := sum_le_sum (s := D \ U) (fun l hl => single l (mem_sdiff.mp hl).1)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset ud,size] at rem
  rw [← sum_sdiff ud,val] at sum
  omega
end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical
variable {X Z : Finset Point} {S : Point → Finset (Finset Point)} {D : Finset (Finset Point)}

theorem pair_debit (gc : IsGC 7 X) (cap : Capped X 7)
    (flat : ∀ a b c, IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low : ∀ W : Finset (Finset Point), (∀ t ∈ W, IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (zx : Z ⊆ X) (zd : Z ⊆ D.biUnion id)
    (lines : ∀ l ∈ D, IsLine X l) (size : D.card = 5) (full : (D.biUnion id).card = 30)
    (priv : ∀ t ∈ D, 5 ≤ (t \ (D.erase t).biUnion id).card)
    (force : ∀ y ∈ X \ D.biUnion id, D ⊆ S y)
    (small : ∀ l ∈ D, l.card = 7 → (l ∩ Z).card ≤ 1)
    (_sixZ : ∀ l ∈ D, l.card = 6 → (l ∩ Z).card ≤ 3)
    (active : ∀ l ∈ D, l.card = 6 → ∀ x ∈ Z, l ∈ S x → (l ∩ Z).card = 3)
    (zs : Z.card = 12)
    (per : (∑ l ∈ D, l.card) ≤ 31) :
    let k := (D.filter fun l => l.card = 7).card
    let f := fun l : Finset Point => (Z.filter fun x => l ∈ S x).card
    let t := ∑ l ∈ D, f l
    k ≤ 2 →
    2*t + 3*k ≤ 8 + 2*(∑ l ∈ D.filter (fun l => l.card = 7), f l) := by
  intro k f t k2
  let e := (∑ l ∈ D, l.card) - 30
  have ds : D.biUnion id ⊆ X := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    exact (lines l hl).sub pl
  have miss : (X \ D.biUnion id).card = 6 := by
    rw [card_sdiff_of_subset ds,gc.1,full]
  have thinAll (x) (hx : x ∈ D.biUnion id) := by
    obtain ⟨s,sl,sc⟩ := cov x (ds hx)
    exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction size full hx
      s sc (fun l hl => (lines l hl).le cap)
      (fun W wd => low W (fun l hl => lines l (wd hl)))
      (fun a ha b hb c hc => flat a b c (lines a ha) (lines b hb) (lines c hc))
      (fun l hl u hu => (lines l hl).overlap (sl u hu)) ds
  have thin (x) (hx : x ∈ Z) := thinAll x (zd hx)
  have small' (l) (hl : l ∈ D) (n : l.card = 7) : (Z ∩ l).card ≤ 1 := by
    rw [inter_comm]
    exact small l hl n
  have sc (x) (hx : x ∈ Z) := And.intro (cov x (zx hx)).1 (cov x (zx hx)).2.2
  have meet (x) (hx : x ∈ Z) (l) (hl : l ∈ D) (u) (hu : u ∈ S x) :=
    (lines l hl).overlap ((cov x (zx hx)).2.1 u hu)
  have sb (l) (hl : l ∈ D) := (lines l hl).sub
  have ne : e ≤ 1 := by unfold e; omega
  have total : (∑ l ∈ D, l.card) ≤ (D.biUnion id).card + e := by
    rw [full]; unfold e; omega
  let U := D.filter fun a => a.card = 6 ∧ ∃ x ∈ Z, a ∈ S x
  let K := D.filter fun b => b.card = 7
  have cost : (1 ≤ k → U.card ≤ 1 + e) ∧ (2 ≤ k → U.card ≤ e) ∧
      (3 ≤ k → U.card = 0) :=
    FourGrid.used_sixes sb (fun l hl => (lines l hl).le cap) small' sc meet thin e ne total
  have min (l) (hl : l ∈ D) : 5 ≤ l.card := (priv l hl).trans (card_le_card sdiff_subset)
  have fs (l) (hl : l ∈ D) : (l.card = 5 → f l = 0) ∧ (l.card = 6 → f l ≤ 1) ∧
      (l.card = 7 → f l ≤ 5) :=
    grid_cap gc cap flat low cov zx zd miss force (lines l hl) hl (min l hl)
  have kd : K ⊆ D := filter_subset _ _
  have ud : U ⊆ D := filter_subset _ _
  have kc : K.card = k := rfl
  have short (l) (hl : l ∈ D) :
      f l ≤ (if l ∈ U then 1 else 0) + (if l ∈ K then f l else 0) := by
    by_cases seven : l ∈ K
    · simp [seven]
    rw [if_neg seven,add_zero]
    have c := (lines l hl).le cap
    have n := min l hl
    have six : l.card ≠ 7 := fun eq => seven (mem_filter.mpr ⟨hl,eq⟩)
    by_cases five : l.card = 5
    · rw [(fs l hl).1 five]
      exact Nat.zero_le _
    have s : l.card = 6 := by omega
    split_ifs with h
    · exact (fs l hl).2.1 s
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
      h (mem_filter.mpr ⟨hl,s,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  have totalUses : t ≤ U.card + ∑ l ∈ K, f l := by
    have s := sum_le_sum short
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ud,
      sum_const,smul_eq_mul,mul_one,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr kd] at s
    exact s
  have bound : (∑ l ∈ K, f l) ≤ k * 5 := by
    have s := sum_le_sum (s := K) (g := fun _ => 5)
      (fun l hl => (fs l (mem_filter.mp hl).1).2.2 (mem_filter.mp hl).2)
    rwa [sum_const,smul_eq_mul,kc] at s
  change 2*t + 3*k ≤ 8 + 2*(∑ l ∈ K, f l)
  by_cases zero : k = 0
  · have upper (a) (ad : a ∈ D) : a.card ≤ 6 := by
      have hi := (lines a ad).le cap
      by_contra! n
      have pos : 0 < K.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
      omega
    have use (l) (hl : l ∈ U) : (l ∩ Z).card = 3 := by
      obtain ⟨ld,six,x,xz,u⟩ := mem_filter.mp hl
      exact active l ld six x xz u
    have := (no_sevens size full zd zs upper ud use).1
    omega
  have := cost.1 (by omega)
  have := cost.2.1
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical

theorem pair_pressure (X : Finset Point) (gc : IsGC 7 X)
    (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (flat : ∀ a b c, IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low : ∀ W : Finset (Finset Point), (∀ t ∈ W, IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (G : Finset (Finset (Finset Point))) (g : G.card = 4)
    (fam : ∀ R ∈ G, (∀ l ∈ R, IsLine X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (priv : ∀ R ∈ G, ∀ t ∈ R, 5 ≤ (t \ (R.erase t).biUnion id).card)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (S : Point → Finset (Finset Point)) (cov : ∀ x ∈ X, IsCover X x (S x))
    (force : ∀ R ∈ G, ∀ y ∈ X \ R.biUnion id, R ⊆ S y)
    (per : ∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 31) :
    let Z := X \ G.biUnion fun R => X \ R.biUnion id
    let F := G.biUnion id
    let L := F.filter fun l => l.card = 7
    let _N := ∑ D ∈ G, ∑ l ∈ D, l.card
    let U := ∑ x ∈ Z, (S x ∩ L).card
    Z.card = 12 →
    (∀ l, IsLine X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
    L.card ≤ 5 → (∀ D ∈ G, (L ∩ D).card ≤ 2) →
    L.card = 2 →
    (∑ x ∈ Z, (S x ∩ F).card) ≤ 13 + U := by
  intro Z F L N U zs lim _lm upper two
  let f := fun l : Finset Point => (Z.filter fun x => l ∈ S x).card
  let k := fun D : Finset (Finset Point) => (D.filter fun l => l.card = 7).card
  let t := fun D : Finset (Finset Point) => ∑ l ∈ D, f l
  have zx : Z ⊆ X := sdiff_subset
  have zd (D) (hd : D ∈ G) : Z ⊆ D.biUnion id := by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨D,hd,mem_sdiff.mpr ⟨zx hx,no⟩⟩)
  have small (D) (hd : D ∈ G) (l) (hl : l ∈ D) (s : l.card = 7) : (l ∩ Z).card ≤ 1 := by
    have sub : G.erase D ⊆ G.filter fun Q => l ∉ Q := by
      intro Q hq
      obtain ⟨ne,m⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h => disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r := card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b := lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l ∩ Z).card + (G.filter fun R => l ∉ R).card * 2 ≤ 7 at b
    omega
  have capped : Capped X 7 := fun u hu => cap _ ⟨u,hu,rfl⟩
  have sixZ (D) (hd : D ∈ G) (l) (hl : l ∈ D) (s : l.card = 6) : (l ∩ Z).card ≤ 3 := by
    have sub : G.erase D ⊆ G.filter fun Q => l ∉ Q := by
      intro Q hq
      obtain ⟨ne,m⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨m,fun h => disjoint_left.mp (sep Q m D hd ne) h hl⟩
    have r := card_le_card sub
    rw [card_erase_of_mem hd,g] at r
    have b := lim l ((fam D hd).1 l hl)
    rw [s] at b
    change (l ∩ Z).card + (G.filter fun R => l ∉ R).card * 1 ≤ 6 at b
    omega
  have active (D) (hd : D ∈ G) (l) (hl : l ∈ D) (six : l.card = 6)
      (x) (hx : x ∈ Z) (used : l ∈ S x) : (l ∩ Z).card = 3 := by
    have dense (Q) (hq : Q ∈ G) : DenseFamily X Q :=
      ⟨(fam Q hq).2.1,(fam Q hq).1,(fam Q hq).2.2⟩
    let M := fun Q : Finset (Finset Point) => X \ Q.biUnion id
    have each (Q) (hq : Q ∈ G.erase D) : (l ∩ M Q).card ≤ 1 := by
      obtain ⟨ne,qg⟩ := mem_erase.mp hq
      have pay := (poly_full_row gc (dense D hd) (dense Q qg)
        (sep D hd Q qg ne.symm) (apart D hd Q qg ne.symm)
        hl (zd D hd hx) (zd Q qg hx) (cov x (zx hx)) used).2
      change (l ∩ M Q).card + 5 = l.card at pay
      omega
    have sub : l \ Z ⊆ (G.erase D).biUnion fun Q => l ∩ M Q := by
      intro y hy
      obtain ⟨yl,no⟩ := mem_sdiff.mp hy
      have mx : y ∈ G.biUnion M := by
        by_contra n
        exact no (mem_sdiff.mpr ⟨((fam D hd).1 l hl).sub yl,n⟩)
      obtain ⟨Q,qg,yq⟩ := mem_biUnion.mp mx
      have ne : Q ≠ D := by
        rintro rfl
        exact (mem_sdiff.mp yq).2 (mem_biUnion.mpr ⟨l,hl,yl⟩)
      exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨ne,qg⟩,mem_inter.mpr ⟨yl,yq⟩⟩
    have h := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hd,g] at h
    have := card_sdiff_add_card_inter l Z
    have := sixZ D hd l hl six
    omega
  have dis : (G : Set (Finset (Finset Point))).PairwiseDisjoint id := sep
  have kl : (∑ D ∈ G, k D) = L.card := by
    unfold L F
    rw [card_filter,sum_biUnion dis]
    exact sum_congr rfl fun D _ => card_filter ..
  have smallK (D) (hd : D ∈ G) : k D ≤ 2 := by
    have sub : D.filter (fun l => l.card = 7) ⊆ L ∩ D := by
      intro l h
      obtain ⟨hl,s⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hl⟩,s⟩,hl⟩
    exact (card_le_card sub).trans (upper D hd)
  let u := fun D : Finset (Finset Point) =>
    ∑ l ∈ D.filter (fun l => l.card = 7), f l
  have weight (D) (hd : D ∈ G) : 2*t D + 3*k D ≤ 8 + 2*u D := by
    obtain ⟨lines,size,full⟩ := fam D hd
    exact pair_debit gc capped flat low cov zx (zd D hd) lines size full
      (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
      (per D hd) (smallK D hd)
  have eqU : (∑ D ∈ G, u D) = U := by
    let seven := fun D : Finset (Finset Point) => D.filter (fun l => l.card = 7)
    have dsp : (G : Set (Finset (Finset Point))).PairwiseDisjoint seven := by
      intro D hd E he ne
      exact (sep D hd E he ne).mono (filter_subset _ _) (filter_subset _ _)
    have cover : G.biUnion seven = L := by
      ext l
      constructor
      · intro h
        obtain ⟨D,hd,hl⟩ := mem_biUnion.mp h
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,(mem_filter.mp hl).1⟩,(mem_filter.mp hl).2⟩
      intro h
      obtain ⟨inside,len⟩ := mem_filter.mp h
      obtain ⟨D,hd,hl⟩ := mem_biUnion.mp inside
      exact mem_biUnion.mpr ⟨D,hd,mem_filter.mpr ⟨hl,len⟩⟩
    change (∑ D ∈ G, ∑ l ∈ seven D, f l) = _
    rw [← sum_biUnion dsp,cover]
    unfold f U
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  let J := ∑ x ∈ Z, (S x ∩ F).card
  have total : (∑ D ∈ G, t D) = J := by
    have eq : (∑ D ∈ G, t D) = ∑ x ∈ Z, (S x ∩ F).card := by
      change (∑ D ∈ G, ∑ l ∈ id D, f l) = _
      rw [← sum_biUnion dis]
      change (∑ l ∈ F, f l) = _
      unfold f
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
    exact eq
  have := sum_le_sum weight
  rw [sum_add_distrib,← mul_sum,total,← mul_sum,kl,two,sum_add_distrib,
    sum_const,smul_eq_mul,g,← mul_sum,eqU] at this
  change J ≤ 13 + U
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7.H3Cap
open Finset H1Cap
open scoped Classical
abbrev Row := Finset Point
abbrev Family := Finset Row
structure Frame (A Z : Row) (G : Finset Family) (T : Family) (S : Point → Family) : Prop where
  gc : IsGC 7 A
  cap : Capped A 7
  cov : ∀ x ∈ A, IsCover A x (S x)
  four : ∀ D : Family, (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25
  three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c
  g : G.card = 4
  fam : ∀ R ∈ G, DenseFamily A R
  apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id)
  force : ∀ R ∈ G, ∀ x ∈ A \ R.biUnion id, R ⊆ S x
  priv : ∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card
  budget : ∀ R ∈ G, (∑ t ∈ R, t.card) ≤ 31
  core : ∀ R ∈ G, Z ⊆ R.biUnion id
  lim : ∀ l, IsLine A l → (l ∩ Z).card +
      (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card
  seven : ∀ l ∈ T, IsLine A l ∧ l.card = 7 ∧ l ∈ G.biUnion id
  complete : ∀ x ∈ A, (∀ R ∈ G, x ∈ R.biUnion id) → x ∈ Z
  sides : ∀ R ∈ G, 3 ≤ ((A \ R.biUnion id).powerset.filter
      fun s => IsLine (A \ R.biUnion id) s ∧ s.card = 3).card
  short : ∀ R ∈ G, ∀ t, IsLine A t → (t ∩ (A \ R.biUnion id)).card ≤ 3
noncomputable def cost (A Z : Row) (S : Point → Family) (l : Row) : ℕ :=
  (users A S l ∩ Z).card
variable {A Z : Row} {G : Finset Family} {T : Family} {S : Point → Family}
    {l t u : Row} {R Q : Family}
namespace Frame
variable (d : Frame A Z G T S)
include d

theorem thin (lt' : l ∈ T) : (l ∩ Z).card ≤ 1 := by
  obtain ⟨ll,ls,lg⟩ := d.seven l lt'
  have := d.lim l ll
  rw [count_other d.g d.apart lg,ls] at this
  omega
end Frame
end OMA.S_g_gasca_maeztu_7.H3Cap
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem few_plain (gc : IsGC 7 A) (cap : Capped A 7)
    (sz : ∀ l ∈ E, l.card = 6) (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa : x ∈ A) (cov : IsCover A x B)
    (no : ¬ ∃ a ∈ B ∩ C, a.card = 7) :
    7 ≤ 2 * (B ∩ C).card + 2 * (B ∩ E).card + (B ∩ F).card := by
  have each (l) (hl : l ∈ B) :
      l.card ≤ 4 + 2 * (if l ∈ C then 1 else 0) + 2 * (if l ∈ E then 1 else 0)
        + (if l ∈ F then 1 else 0) := by
    have h := (cov.2.1 l hl).le cap
    by_cases c : l ∈ C
    · have v : l.card ≠ 7 := fun z => no ⟨l,mem_inter.mpr ⟨hl,c⟩,z⟩
      rw [if_pos c]; omega
    by_cases e : l ∈ E
    · rw [if_pos e,sz l e]; omega
    by_cases w : l ∈ F
    · rw [if_pos w,nf l w]; omega
    exact le_trans (short l (cov.2.1 l hl) c e w) (by omega)
  have agg := sum_le_sum each
  have z : (B.biUnion id).card ≤ ∑ l ∈ B, l.card := card_biUnion_le
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at z
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1] at agg
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
def few_free (C : Finset (Finset Point)) (t : Finset Point) : Prop :=
  ¬ ∃ a ∈ C, a.card = 7 ∧ Disjoint a t
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem sparse_inter_bound (t : Finset Point) (B : Finset (Finset Point)) :
    (t ∩ B.biUnion id).card ≤ ∑ l ∈ B, (l ∩ t).card := by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s := B) (t := fun l => l ∩ t))
  intro p hp
  obtain ⟨pt,pb⟩ := mem_inter.mp hp
  obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pb
  exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pt⟩⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem union_miss (g : G.card = 4)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (ht : IsLine A t) (sz : t.card = 6) (out : t ∉ G.biUnion id) :
    ((G.biUnion id).filter fun l => Disjoint t l).card + (t ∩ Z).card ≤ 2 := by
  let W := fun R : Finset (Finset Point) => t \ R.biUnion id
  have bound (R) (hr : R ∈ G) :
      1 + (R.filter fun l => Disjoint t l).card ≤ (W R).card := by
    have per (l) (hl : l ∈ R) : (l ∩ t).card + (if Disjoint t l then 1 else 0) ≤ 1 := by
      split
      · rename_i d
        rw [disjoint_iff_inter_eq_empty.mp d.symm,card_empty]
      · exact ((fam R hr).2.1 l hl).overlap ht (fun e => out (mem_biUnion.mpr ⟨R,hr,e ▸ hl⟩))
    have k := sum_le_sum per
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,(fam R hr).1] at k
    have v := sparse_inter_bound t R
    have n := card_sdiff_add_card_inter t (R.biUnion id)
    unfold W
    omega
  have pd : (G : Set _).PairwiseDisjoint W := by
    intro R hr Q hq ne
    exact (sep R hr Q hq ne).2.mono (sdiff_subset_sdiff ht.sub Subset.rfl)
      (sdiff_subset_sdiff ht.sub Subset.rfl)
  have sub : G.biUnion W ⊆ t \ Z := by
    intro y hy
    obtain ⟨Q,hq,yq⟩ := mem_biUnion.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp yq).1,fun yz => (mem_sdiff.mp yq).2 (core Q hq yz)⟩
  have ub : (G.biUnion W).card ≤ (t \ Z).card := card_le_card sub
  have pd' : (G : Set _).PairwiseDisjoint id := fun R hr Q hq ne => (sep R hr Q hq ne).1
  have mask : ((G.biUnion id).filter fun l => Disjoint t l).card =
      ∑ R ∈ G, (R.filter fun l => Disjoint t l).card := by
    simp_rw [card_filter]
    rw [sum_biUnion pd']
    rfl
  have low := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,g,← card_biUnion pd,← mask] at low
  have n := card_sdiff_add_card_inter t Z
  omega
end OMA.S_g_gasca_maeztu_7
end

section

section
namespace OMA.S_g_gasca_maeztu_7.XM
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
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
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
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
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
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

theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg

theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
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
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section

section
namespace XMGascaFaces
open Finset
def indicator (i r : ℕ) : ℕ := if r = i then 1 else 0
def penalty (r : ℕ) : ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
variable {β : Type*} (X : Finset β) (r : β → ℕ)
end XMGascaFaces
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace XMGascaArr
open Finset
open scoped Classical Matrix
abbrev Vec := Fin 3 → ℝ
noncomputable def pencil (L : Finset Vec) (x : Vec) : Finset Vec :=
  L.filter fun l => l ⬝ᵥ x = 0
noncomputable def vertices (L : Finset Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun S => 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x
structure Arrangement (L : Finset Vec) : Prop where
  nonempty : L.Nonempty
  ne_zero : ∀ l ∈ L, l ≠ 0
  distinct : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
  four : ∀ l ∈ L, 4 ≤ ((vertices L).filter fun S => l ∈ S).card
end XMGascaArr
end

section
namespace XMGascaArr
namespace Face
open Finset
open scoped Classical Matrix
def Good (L : Finset Vec) : Prop :=
  (∀ l ∈ L, l ≠ 0) ∧ ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]

lemma Good.mono {L M : Finset Vec} (h : Good M) (s : L ⊆ M) : Good L :=
  ⟨fun l hl => h.1 l (s hl), fun l hl m hm => h.2 l (s hl) m (s hm)⟩
def K (l : Vec) : Submodule ℝ Vec where
  carrier := {x | l ⬝ᵥ x = 0}
  add_mem' := by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [dotProduct_smul]
abbrev cr (l m : Vec) : Vec := crossProduct l m

lemma cr_ne {l m : Vec} (h : LinearIndependent ℝ ![l, m]) : cr l m ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h

lemma sq_pos {w : Vec} (h : w ≠ 0) : w ⬝ᵥ w ≠ 0 := fun e => h (dotProduct_self_eq_zero.1 e)

lemma para {l m x : Vec} (h : LinearIndependent ℝ ![l, m]) (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) :
    ∃ c : ℝ, x = c • cr l m := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m), ?_⟩
  have key : (cr l m ⬝ᵥ cr l m) • x = (cr l m ⬝ᵥ x) • cr l m := by
    simp only [dotProduct, Fin.sum_univ_three] at hl hm
    ext i
    fin_cases i <;> simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination ((l 2*m 0-l 0*m 2)*l 2-(l 0*m 1-l 1*m 0)*l 1)*hm
        -((l 2*m 0-l 0*m 2)*m 2-(l 0*m 1-l 1*m 0)*m 1)*hl
    · linear_combination ((l 0*m 1-l 1*m 0)*l 0-(l 1*m 2-l 2*m 1)*l 2)*hm
        -((l 0*m 1-l 1*m 0)*m 0-(l 1*m 2-l 2*m 1)*m 2)*hl
    · linear_combination ((l 1*m 2-l 2*m 1)*l 1-(l 2*m 0-l 0*m 2)*l 0)*hm
        -((l 1*m 2-l 2*m 1)*m 1-(l 2*m 0-l 0*m 2)*m 0)*hl
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ w, one_smul]

lemma same {l m x y : Vec} (h : LinearIndependent ℝ ![l, m]) (hx : x ≠ 0)
    (lx : l ⬝ᵥ x = 0) (mx : m ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (my : m ⬝ᵥ y = 0) :
    ∃ c : ℝ, y = c • x := by
  obtain ⟨a, rfl⟩ := para h lx mx
  obtain ⟨b, rfl⟩ := para h ly my
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩
noncomputable def sg (C : Finset Vec) (l : Vec) : ℝ := if l ∈ C then 1 else -1
noncomputable def topes (L : Finset Vec) (U : Submodule ℝ Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun C => ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
noncomputable def fl (C : Finset Vec) (l : Vec) : Finset Vec := symmDiff C {l}

lemma mem_fl {C : Finset Vec} {l k : Vec} : k ∈ fl C l ↔ (k ∈ C ∧ k ≠ l) ∨ (k = l ∧ k ∉ C) := by
  simp [fl, mem_symmDiff]
noncomputable abbrev T (L : Finset Vec) : Finset (Finset Vec) := topes L ⊤

lemma _root_.XMGascaArr.Arrangement.good {L : Finset Vec} (h : Arrangement L) : Good L := ⟨h.ne_zero, h.distinct⟩
noncomputable def dbl (L C : Finset Vec) : Finset (Finset Vec) :=
  (vertices L).filter fun S => S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)
noncomputable def deg (L C : Finset Vec) (l : Vec) : ℕ := ((dbl L C).filter (l ∈ ·)).card
end Face
open Finset Face
open scoped Classical Matrix
end XMGascaArr
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def weight (r : ℕ) := penalty r + 74 * indicator 8 r
end XMGascaBudget
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7.XM
end
end

section

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}
end XMGascaArr.Face
end

section
namespace XMGascaArr.Face
open Finset
open scoped Classical Matrix
variable {L C : Finset Vec}

theorem diff (C : Finset Vec) {a b : Vec} (ne : a ≠ b) : fl C a ≠ fl C b := by
  intro eq
  have t := congrArg (a ∈ ·) eq
  simp [mem_fl,ne] at t
end XMGascaArr.Face
end
end

section

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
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
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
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
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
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
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {S : Point → Finset (Finset Point)} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
noncomputable def gap (E : Finset (Finset Point)) (a : Finset Point) : ℕ :=
  (E.filter fun t => Disjoint a t).card

theorem weight (gc : IsGC 7 A) (cap : Capped A 7)
    (sev : ∀ t, IsLine A t → t.card = 7 → t ∈ L)
    (short : ∀ l, IsLine A l → l ∉ C → l ∉ E → l.card ≤ 4)
    (xa : x ∈ A) (cov : IsCover A x B)
    (dis : Disjoint C E)
    (meet : ∀ a ∈ B ∩ C, ∀ b ∈ B ∩ C, a ≠ b → (b ∩ a).Nonempty) :
    let d := (B ∩ C).card + (B ∩ E).card
    let r := (B ∩ L).card
    7 ≤ 2*d+r ∧ ∀ a ∈ B ∩ C, 6 ≤ d+r+gap (B ∩ E) a := by
  intro d r
  have mass (t) (ht : t ∈ B) : t.card ≤ 4 + 2 * (if t ∈ C then 1 else 0) +
      2 * (if t ∈ E then 1 else 0) + (if t ∈ L then 1 else 0) := by
    have h := cov.2.1 t ht
    have := h.le cap
    have := sev t h
    have := short t h
    split_ifs <;> grind
  have agg := sum_le_sum mass
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have n : (B.biUnion id).card = 35 := by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  have total : (B.biUnion id).card ≤ ∑ t ∈ B, t.card := card_biUnion_le
  constructor
  · unfold d r
    omega
  intro a ha
  let D := (B ∩ E).filter fun t => Disjoint a t
  have hit (t) (tb : t ∈ B) (tc : t ∈ C ∪ E) (out : t ∉ insert a D) : (t ∩ a).Nonempty := by
    rcases mem_union.mp tc with c|e
    · exact meet a ha t (mem_inter.mpr ⟨tb,c⟩) (fun eq => out (mem_insert.mpr (Or.inl eq.symm)))
    rw [← not_disjoint_iff_nonempty_inter,disjoint_comm]
    exact fun h => out (mem_insert_of_mem (mem_filter.mpr ⟨mem_inter.mpr ⟨tb,e⟩,h⟩))
  have p := Demand.overlap (mem_inter.mp ha).1 (mem_insert_self _ _) hit
  rw [inter_union_distrib_left,card_union_of_disjoint
    ((dis.mono_left inter_subset_right).mono_right inter_subset_right)] at p
  have le : (B ∩ insert a D).card ≤ gap (B ∩ E) a + 1 :=
    (card_le_card inter_subset_right).trans (card_insert_le ..)
  unfold d r
  omega

theorem pay (sub : Z ⊆ A) (bound : ∀ a ∈ C, (users A S a ∩ Z).card ≤ 1) :
    (∑ x ∈ Z, ∑ a ∈ S x ∩ C, gap E a) ≤ ∑ a ∈ C, gap E a := by
  have eq (x) : (∑ a ∈ S x ∩ C, gap E a) = ∑ a ∈ C, if a ∈ S x then gap E a else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  rw [sum_congr rfl (fun x _ => eq x),sum_comm]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  have inc : Z.filter (fun x => a ∈ S x) ⊆ users A S a ∩ Z := by
    intro x hx
    obtain ⟨xz,xt⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,xt⟩,xz⟩
  exact (Nat.mul_le_mul_right _ ((card_le_card inc).trans (bound a ha))).trans (by rw [one_mul])
end OMA.S_g_gasca_maeztu_7.LowFive
end

section
namespace OMA.S_g_gasca_maeztu_7.LowFive
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {S : Point → Finset (Finset Point)} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem normal {l : Finset Point} (gc : IsGC 7 A) (cap : Capped A 7)
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ A, IsCover A x (S x)) (hl : IsLine A l) (lo : 5 ≤ l.card) (sz : l.card ≤ 6) :
    (users A S l).card ≤ 7 := by
  by_contra! many
  obtain ⟨W,lw,full,sizes,_,n⟩ := short_caps gc cov hl (by omega) (Or.inl ⟨sz,many⟩)
  have v := full.2
  have size : l.card = 6 := by
    by_contra k
    have two : W.card = 4 ∨ W.card = 5 := by omega
    rcases two with c|c
    · have z := low W full.1 c.le
      rw [c] at v
      unfold tri at v
      omega
    · rw [c] at n
      unfold tri at n
      omega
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

theorem normal_core (gc : IsGC 7 A) (cap : Capped A 7)
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ A, IsCover A x (S x))
    (fam : ∀ R ∈ G, DenseFamily A R)
    (priv : ∀ R ∈ G, ∀ t ∈ R, 5 ≤ (t \ (R.erase t).biUnion id).card)
    (force : ∀ R ∈ G, ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (ac : a ∈ G.biUnion id) (size : a.card ≠ 7) : (users A S a ∩ Z).card ≤ 1 := by
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ac
  have line := (fam R hr).2.1 a ar
  have c := line.le cap
  have s := normal gc cap low cov line ((priv R hr a ar).trans (card_le_card sdiff_subset)) (by omega)
  have six : (A \ R.biUnion id).card = 6 := by
    rw [card_sdiff_of_subset (fam R hr).sub,(fam R hr).2.2,gc.1]
  have inc : A \ R.biUnion id ⊆ users A S a :=
    fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force R hr y hy ar⟩
  have dis : Disjoint (A \ R.biUnion id) (users A S a ∩ Z) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (core R hr (mem_inter.mp k).2)
  have := card_le_card (union_subset inc (show users A S a ∩ Z ⊆ users A S a from inter_subset_left))
  rw [card_union_of_disjoint dis,six] at this
  omega

theorem geometry (gc : IsGC 7 A) (cap : Capped A 7)
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (flat : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (sev : ∀ t, IsLine A t → t.card = 7 → t ∈ L)
    (one : L.card ≤ 1) (xz : x ∈ Z) (cov : IsCover A x B) :
    ∀ a ∈ B ∩ G.biUnion id, ∀ b ∈ B ∩ G.biUnion id, a ≠ b → (b ∩ a).Nonempty := by
  intro a ha b hb ab
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp (mem_inter.mp hb).2
  by_cases same : R = Q
  · subst Q
    have d := fam R hr
    have p := H1Cap.reuse cap low flat d.2.1 d.1 d.2.2 (core R hr xz) cov
    have aa := mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩
    have bb := mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩
    have hi : 1 < (B ∩ R).card := one_lt_card.mpr ⟨a,aa,b,bb,ab⟩
    have two := le_antisymm p.1 hi
    have eq : ({a,b} : Finset (Finset Point)) = B ∩ R := eq_of_subset_of_card_le
      (insert_subset aa (singleton_subset_iff.mpr bb)) (by rw [two,card_pair ab])
    have big := p.2 two
    rw [← eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
    have al := (d.2.1 a ar).le cap
    have bl := (d.2.1 b bq).le cap
    have u := card_union_le a b
    exact False.elim (ab (card_le_one.mp one _ (sev _ (d.2.1 a ar) (by omega))
      _ (sev _ (d.2.1 b bq) (by omega))))
  obtain ⟨dis,off⟩ := sep R hr Q hq same
  have full := poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz)
    cov (mem_inter.mp ha).1
  exact card_pos.mp (by rw [inter_comm,poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq]; decide)
end OMA.S_g_gasca_maeztu_7.LowFive
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
def LowMiss (B C : Finset (Finset Point)) (t : Finset Point) : Prop :=
  t ∈ B ∧ ∃ a ∈ B ∩ C, Disjoint a t
noncomputable def low_miss (B C E : Finset (Finset Point)) :=
  (E.filter (LowMiss B C)).card

theorem low_anchor (gc : IsGC 7 A) (cap : Capped A 7)
    (sz : ∀ l ∈ E, l.card = 6) (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa : x ∈ A) (cov : IsCover A x B)
    (ha : a ∈ B ∩ C) (ar : a ∈ R) (sub : R ⊆ C)
    (meet : ∀ b ∈ B ∩ C, b ∉ R → (a ∩ b).Nonempty) :
    7 ≤ (B ∩ C).card + (B ∩ R).card + (B ∩ C.filter (fun l => l.card = 7)).card +
      (B ∩ E).card + low_miss B C E + (B ∩ F).card := by
  let D := E.filter (LowMiss B C)
  have hsub : B.biUnion id ⊆ a ∪ B.biUnion (fun l => l \ a) := by
    intro y hy
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp hy
    by_cases ya : y ∈ a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at size
  have each (l) (hl : l ∈ B) :
      (l \ a).card + (if l = a then a.card else 0) ≤
      4 + (if l ∈ C then 1 else 0) + (if l ∈ R then 1 else 0) +
        (if l ∈ C.filter (fun t => t.card = 7) then 1 else 0) +
        (if l ∈ E then 1 else 0) + (if l ∈ D then 1 else 0) + (if l ∈ F then 1 else 0) := by
    have top := (cov.2.1 l hl).le cap
    have v := card_sdiff_add_card_inter l a
    by_cases c : l ∈ C
    · simp only [mem_filter,c,true_and,if_true]
      have weight : l.card ≤ 6 + (if l.card = 7 then 1 else 0) := by split <;> omega
      by_cases la : l = a
      · subst l
        rw [sdiff_eq_empty_iff_subset.mpr (Subset.refl a),card_empty,if_pos rfl,if_pos ar]
        omega
      rw [if_neg la]
      by_cases lr : l ∈ R
      · rw [if_pos lr]; omega
      rw [if_neg lr]
      have k := card_pos.mpr (meet l (mem_inter.mpr ⟨hl,c⟩) lr)
      rw [inter_comm] at v
      omega
    have la : l ≠ a := fun h => c (h.symm ▸ sub ar)
    rw [if_neg la]
    by_cases e : l ∈ E
    · rw [if_pos e]
      rw [sz l e] at v
      by_cases d : Disjoint a l
      · rw [if_pos (show l ∈ D from mem_filter.mpr ⟨e,hl,a,ha,d⟩)]; omega
      have k := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp d)
      rw [inter_comm] at v
      omega
    by_cases w : l ∈ F
    · rw [if_pos w]; rw [nf l w] at v; omega
    have := short l (cov.2.1 l hl) c e w
    omega
  have agg := sum_le_sum each
  simp only [sum_add_distrib,sum_ite_eq',if_pos (mem_inter.mp ha).1,← sum_filter,
    filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have d : (B ∩ D).card ≤ low_miss B C E := card_le_card inter_subset_right
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {A Z K : Finset Point} {E R Q : Finset (Finset Point)}
    {G : Finset (Finset (Finset Point))} {S : Point → Finset (Finset Point)}
namespace Residual

theorem row_bound {l : Finset Point} (hl : IsLine A l)
    (lines : ∀ t ∈ R, IsLine A t) (outside : l ∉ R) :
    (l ∩ R.biUnion id).card ≤ R.card := by
  have sub : l ∩ R.biUnion id ⊆ R.biUnion (fun t => l ∩ t) := by
    intro p hp
    obtain ⟨pl,pr⟩ := mem_inter.mp hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨pl,pa⟩⟩
  have le (a) (ha : a ∈ R) : (l ∩ a).card ≤ 1 :=
    hl.overlap (lines a ha) (fun e => outside (e.symm ▸ ha))
  simpa using ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum le)

theorem trans_count {Y : Finset Point} {k : ℕ} (sub : Y ⊆ E.biUnion id)
    (lim : ∀ t ∈ E, (t ∩ Y).card ≤ k) :
    Y.card ≤ E.card * k := by
  have hit : Y ⊆ E.biUnion (fun t => t ∩ Y) := by
    intro p hp
    obtain ⟨t,te,pt⟩ := mem_biUnion.mp (sub hp)
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨pt,hp⟩⟩
  simpa [smul_eq_mul] using ((card_le_card hit).trans card_biUnion_le).trans (sum_le_sum lim)
end Residual
namespace Residual

theorem intersection_cost (gc : IsGC 7 A) {x y : Point} (xa : x ∈ A) (ya : y ∈ A)
    (xy : x ≠ y) (cx : IsCover A x R) (cy : IsCover A y Q) :
    34 ≤ ((R ∩ Q).biUnion id).card + (7 - (R ∩ Q).card) * (7 - (R ∩ Q).card) := by
  let T := R ∩ Q
  let L := R \ T
  let D := Q \ T
  have nd : D.card = 7 - T.card := by
    unfold D
    rw [card_sdiff_of_subset (show T ⊆ Q from inter_subset_right),cy.1]
  have nl : L.card = 7 - T.card := by
    unfold L
    rw [card_sdiff_of_subset (show T ⊆ R from inter_subset_left),cx.1]
  have rem : (A.erase x).erase y ⊆ T.biUnion id ∪ (L.biUnion id ∩ D.biUnion id) := by
    intro p hp
    obtain ⟨py,px⟩ := mem_erase.mp hp
    by_cases h : p ∈ T.biUnion id
    · exact mem_union_left _ h
    have p1 : p ∈ R.biUnion id := by rw [cx.2.2]; exact px
    have p2 : p ∈ Q.biUnion id := by rw [cy.2.2]; exact mem_erase.mpr ⟨py,(mem_erase.mp px).2⟩
    obtain ⟨r,hr,pr⟩ := mem_biUnion.mp p1
    obtain ⟨q,hq,pq⟩ := mem_biUnion.mp p2
    have rn : r ∉ T := fun rt => h (mem_biUnion.mpr ⟨r,rt,pr⟩)
    have qn : q ∉ T := fun qt => h (mem_biUnion.mpr ⟨q,qt,pq⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨hr,rn⟩,pr⟩,
      mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,qn⟩,pq⟩⟩)
  have upper : (L.biUnion id ∩ D.biUnion id).card ≤ L.card * D.card := by
    refine trans_count inter_subset_left ?_
    intro t ht
    have q : t ∉ D := by
      intro td
      exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp td).1⟩)
    have u := row_bound (cx.2.1 t (mem_sdiff.mp ht).1)
      (fun l hl => cy.2.1 l (mem_sdiff.mp hl).1) q
    exact (card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans u
  have a := (card_le_card rem).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,ya⟩),card_erase_of_mem xa,gc.1] at a
  rw [nl,nd] at upper
  exact a.trans (Nat.add_le_add_left upper _)
end Residual
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem w16_pair_count {α β : Type} [DecidableEq α] [DecidableEq β]
    {J : Finset α} {F : Finset β} {W : α → Finset β}
    (size : F.card ≤ 9) (large : ∀ x ∈ J, 5 ≤ (W x ∩ F).card)
    (pair : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → (W x ∩ W y).card ≤ 2) :
    J.card ≤ 3 := by
  by_contra! eq
  obtain ⟨D,sub,four⟩ := exists_subset_card_eq (show 4 ≤ J.card by omega)
  let P := fun t => D.filter fun x => t ∈ W x
  have tot : 20 ≤ ∑ t ∈ F, (P t).card := by
    simp only [P,card_filter]
    rw [sum_comm]
    have b := sum_le_sum (s := D) (f := fun _ => 5) (g := fun x => (W x ∩ F).card)
      fun x hx => large x (sub hx)
    rw [sum_const,smul_eq_mul,four] at b
    refine b.trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [← card_filter,filter_mem_eq_inter,inter_comm]
  let Wt := fun t x y => if x ≠ y ∧ t ∈ W x ∧ t ∈ W y then 1 else 0
  have one (t : β) :
      4 * (P t).card ≤ 6 + ∑ x ∈ D, ∑ y ∈ D, Wt t x y := by
    have eq (x : α) (dx : x ∈ D) : ∑ y ∈ D, Wt t x y =
        if t ∈ W x then (P t).card - 1 else 0 := by
      by_cases hx : t ∈ W x
      · rw [if_pos hx]
        simp only [Wt, hx,true_and,← card_filter]
        have a : (D.filter fun y => x ≠ y ∧ t ∈ W y) = (P t).erase x := by
          ext y
          simp only [P,mem_erase,mem_filter,ne_comm (a:=x)]
          tauto
        rw [a]
        exact card_erase_of_mem (mem_filter.mpr ⟨dx,hx⟩)
      simp [Wt,hx]
    rw [sum_congr rfl (fun x hx => eq x hx),← sum_filter,sum_const,smul_eq_mul]
    have k : (P t).card ≤ 4 := (card_le_card (filter_subset _ _)).trans four.le
    change _ ≤ 6 + (P t).card * _
    generalize (P t).card = n at *
    interval_cases n <;> decide
  have two (x) (hx : x ∈ D) : ∑ y ∈ D, ∑ t ∈ F, Wt t x y ≤ 6 := by
    have row (y) (hy : y ∈ D) : ∑ t ∈ F, Wt t x y ≤ if y ≠ x then 2 else 0 := by
      by_cases ne : x ≠ y
      · rw [if_pos ne.symm]
        simp only [Wt,← card_filter]
        exact (card_le_card (show (F.filter fun t => x ≠ y ∧ t ∈ W x ∧ t ∈ W y) ⊆ W x ∩ W y from
          fun t ht => mem_inter.mpr (mem_filter.mp ht).2.2)).trans (pair x (sub hx) y (sub hy) ne)
      simp [Wt,not_not.mp ne]
    have ag := sum_le_sum row
    rw [← sum_filter,filter_ne',sum_const,smul_eq_mul,card_erase_of_mem hx,four] at ag
    exact ag
  have ag := sum_le_sum (s:=F) (fun t _ => one t)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at ag
  conv_rhs at ag => rhs; arg 2; ext; rw [sum_comm]
  have b := sum_le_sum two
  rw [sum_const,smul_eq_mul,four] at b
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset Residual
open scoped Classical
variable {A Z : Finset Point} {C E F : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem pair_common {x y : Point} (gc : IsGC 7 A)
    (xa : x ∈ A) (ya : y ∈ A) (xy : x ≠ y)
    (cx : IsCover A x (S x)) (cy : IsCover A y (S y))
    (sz : ∀ l ∈ E, l.card = 6) (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (zero : (S x ∩ C).card = 0)
    (ne : E.card ≤ 4) (_big : E.card = 4 → F.card ≤ 2) :
    let D := S x ∩ S y
    D.card ≤ 2 ∨ ((D ∩ E).card = 3 ∧ (D ∩ F).card = 0) ∨
      ((D ∩ E).card = 3 ∧ (D ∩ F).card = 3) ∨
      ((D ∩ E).card = 4 ∧ 1 ≤ (D ∩ F).card) := by
  intro D
  have ef : Disjoint E F := disjoint_left.mpr fun {l} h k => by
    have := sz l h
    have := nf l k
    omega
  have tot := card_union_of_disjoint (ef.mono
    (show D ∩ E ⊆ E from inter_subset_right) (show D ∩ F ⊆ F from inter_subset_right))
  have t := card_le_card (show (D ∩ E) ∪ (D ∩ F) ⊆ D from union_subset inter_subset_left inter_subset_left)
  have row (l) (hl : l ∈ D) : l.card ≤ 4 + 2 * (if l ∈ E then 1 else 0) + (if l ∈ F then 1 else 0) := by
    have lx := (mem_inter.mp hl).1
    have no : l ∉ C := fun lc => by
      have := card_pos.mpr ⟨l,mem_inter.mpr ⟨lx,lc⟩⟩
      omega
    by_cases le : l ∈ E
    · rw [if_pos le,sz _ le]; omega
    by_cases lf : l ∈ F
    · rw [if_pos lf,nf _ lf]; omega
    have := short _ (cx.2.1 l lx) no le lf
    omega
  have su := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,filter_mem_eq_inter,
    ← card_filter,filter_mem_eq_inter] at su
  have : (D ∩ E).card ≤ E.card := card_le_card inter_subset_right
  have : (D ∩ F).card ≤ F.card := card_le_card inter_subset_right
  have : (D.biUnion id).card ≤ ∑ l ∈ D, l.card := card_biUnion_le
  have f := intersection_cost gc xa ya xy cx cy
  change 34 ≤ (D.biUnion id).card + (7-D.card)*(7-D.card) at f
  have nd : D.card ≤ 6 := common_factor_count xa xy cx cy
  generalize D.card = d at f su nd t ⊢
  interval_cases d <;> omega

theorem pair_debt (gc : IsGC 7 A) (cap : Capped A 7) (zx : Z ⊆ A)
    (cov : ∀ x ∈ A, IsCover A x (S x))
    (sz : ∀ l ∈ E, l.card = 6) (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (use : ∀ l ∈ F, (Z.filter fun x => l ∈ S x).card ≤ 4)
    (ne : E.card ≤ 4) (two : E.card = 2 → F.card ≤ 7)
    (three : E.card = 3 → F.card ≤ 4) (four : E.card = 4 → F.card ≤ 2) :
    let W := Z.filter fun x => (S x ∩ C).card = 0
    let debt := fun x => 6 - ((S x ∩ E).card + (S x ∩ F).card)
    (∑ x ∈ W, debt x) ≤ if E.card ≤ 1 then 0 else if E.card = 2 then 3 else 8 := by
  intro W debt
  have ef : Disjoint E F := disjoint_left.mpr fun {l} h k => by
    have := sz l h
    have := nf l k
    omega
  have basic (x) (hx : x ∈ W) : 7 ≤ 2*(S x ∩ E).card + (S x ∩ F).card := by
    obtain ⟨xz,z⟩ := mem_filter.mp hx
    have := few_plain gc cap sz nf short (zx xz) (cov x (zx xz))
      (fun ⟨l,hl,_⟩ => by have := card_pos.mpr ⟨l,hl⟩; omega)
    omega
  have common (x) (hx : x ∈ W) (y) (hy : y ∈ W) (xy : x ≠ y) :=
    pair_common gc (zx (mem_filter.mp hx).1) (zx (mem_filter.mp hy).1) xy
      (cov x (zx (mem_filter.mp hx).1)) (cov y (zx (mem_filter.mp hy).1)) sz nf short
      (mem_filter.mp hx).2 ne four
  have le (x) : (S x ∩ E).card ≤ E.card := card_le_card inter_subset_right
  have lf (x) : (S x ∩ F).card ≤ F.card := card_le_card inter_subset_right
  have lo (x) (hx : x ∈ W) : debt x ≤ E.card - 1 := by
    have := basic x hx
    have := le x
    unfold debt
    omega
  have b := sum_le_sum lo
  rw [sum_const,smul_eq_mul] at b
  split_ifs with sm eq
  · rw [show E.card - 1 = 0 by omega,mul_zero] at b
    exact b
  · have n := two eq
    have large (x) (hx : x ∈ W) : 5 ≤ (S x ∩ (E ∪ F)).card := by
      rw [inter_union_distrib_left,card_union_of_disjoint (ef.mono inter_subset_right inter_subset_right)]
      have := basic x hx
      have := le x
      omega
    have p : W.card ≤ 3 := by
      refine w16_pair_count (by rw [card_union_of_disjoint ef];omega) large ?_
      intro x hx y hy xy
      have := common x hx y hy xy
      have : ((S x ∩ S y) ∩ E).card ≤ E.card := card_le_card inter_subset_right
      dsimp only at *
      omega
    rw [eq] at b
    omega
  let R := W.filter fun x => (S x ∩ E).card ≤ 3 ∧ 0 < debt x
  have rx : R ⊆ W := filter_subset _ _
  have inter (x y) (T : Finset (Finset Point)) :
      (S x ∩ T).card + (S y ∩ T).card ≤ T.card + ((S x ∩ S y) ∩ T).card := by
    rw [← card_union_add_card_inter]
    have val : (S x ∩ T) ∩ (S y ∩ T) = (S x ∩ S y) ∩ T := by ext; simp
    rw [val]
    exact Nat.add_le_add_right (card_le_card (union_subset inter_subset_right inter_subset_right)) _
  have dis : (R : Set Point).PairwiseDisjoint (fun x => S x ∩ F) := by
    intro x hx y hy xy
    refine disjoint_left.mpr ?_
    intro t tx ty
    have cx := (mem_filter.mp (show x ∈ R from hx)).2
    have cy := (mem_filter.mp (show y ∈ R from hy)).2
    have : ((S x ∩ S y) ∩ F).card ≤ (S x ∩ F).card := card_le_card (inter_subset_inter inter_subset_left Subset.rfl)
    unfold debt at cx cy
    have ex := basic x (rx hx)
    have ey := basic y (rx hy)
    have ce := inter x y E
    have cf := inter x y F
    let D := S x ∩ S y
    have : (D ∩ E).card ≤ (S x ∩ E).card :=
      card_le_card (inter_subset_inter inter_subset_left Subset.rfl)
    have : 0 < (D ∩ F).card :=
      card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp tx).1,(mem_inter.mp ty).1⟩,
        (mem_inter.mp tx).2⟩⟩
    have : (D ∩ E).card + (D ∩ F).card ≤ D.card := by
      rw [← card_union_of_disjoint (ef.mono inter_subset_right inter_subset_right)]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    have := common x (rx hx) y (rx hy) xy
    have := lf x
    have := lf y
    dsimp only [D] at *
    omega
  have nr : R.card ≤ F.card := by
    have tot := card_le_card (show R.biUnion (fun x => S x ∩ F) ⊆ F from fun l hl => by
      obtain ⟨x,_,h⟩ := mem_biUnion.mp hl
      exact (mem_inter.mp h).2)
    rw [card_biUnion dis] at tot
    have pos (x) (hx : x ∈ R) : 1 ≤ (S x ∩ F).card := by
      have := basic x (rx hx)
      have := (mem_filter.mp hx).2
      omega
    have s := sum_le_sum pos
    rw [sum_const,smul_eq_mul,mul_one] at s
    omega
  have boundR : (∑ x ∈ R, debt x) ≤ F.card * 2 := by
    have p (x) (hx : x ∈ R) : debt x ≤ 2 := by
      have := basic x (rx hx)
      have := (mem_filter.mp hx).2
      unfold debt
      omega
    have s := sum_le_sum p
    rw [sum_const,smul_eq_mul] at s
    omega
  let K := (W \ R).filter fun x => 0 < debt x
  have totK : (∑ x ∈ W, debt x) = (∑ x ∈ K, debt x) + (∑ x ∈ R, debt x) := by
    rw [← sum_sdiff rx]
    congr 1
    exact (sum_subset (show K ⊆ W \ R from filter_subset _ _) (fun x hx no =>
      Nat.eq_zero_of_not_pos (fun p => no (mem_filter.mpr ⟨hx,p⟩)))).symm
  have ks : K ⊆ W \ R := filter_subset _ _
  have full (x) (hx : x ∈ K) : (S x ∩ E).card = 4 := by
    have no : ¬(S x ∩ E).card ≤ 3 := fun h => (mem_sdiff.mp (ks hx)).2
      (mem_filter.mpr ⟨(mem_sdiff.mp (ks hx)).1,h,(mem_filter.mp hx).2⟩)
    have := le x
    omega
  by_cases n : E.card = 3
  · have r : K = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := full x hx
      have := le x
      omega
    rw [r,sum_empty] at totK
    omega
  have n4 : E.card = 4 := by omega
  have share (x) (hx : x ∈ K) (y) (hy : y ∈ K) (xy : x ≠ y) :
      1 ≤ ((S x ∩ S y) ∩ F).card := by
    have := common x (mem_sdiff.mp (ks hx)).1 y (mem_sdiff.mp (ks hy)).1 xy
    have := inter x y E
    have := full x hx
    have := full y hy
    have : ((S x ∩ S y) ∩ E).card ≤ (S x ∩ S y).card := card_le_card inter_subset_left
    dsimp only at *
    omega
  have boundK : (∑ x ∈ K, debt x) ≤ 4 := by
    by_cases k : K.card ≤ 1
    · have s := sum_le_sum (s:=K) (fun x hx => lo x (mem_sdiff.mp (ks hx)).1)
      rw [sum_const,smul_eq_mul,n4] at s
      omega
    by_cases live : ∃ x ∈ K, 0 < debt x
    · obtain ⟨x,hx,dx⟩ := live
      obtain ⟨y,hy,yx⟩ := exists_mem_ne (show 1 < K.card by omega) x
      have := share x hx y hy yx.symm
      have : ((S x ∩ S y) ∩ F).card ≤ (S x ∩ F).card :=
        card_le_card (inter_subset_inter inter_subset_left Subset.rfl)
      obtain ⟨l,hl⟩ := card_eq_one.mp (show (S x ∩ F).card = 1 by
        have := full x hx
        unfold debt at dx
        omega)
      have lx : l ∈ S x ∩ F := by rw [hl];simp
      have sub : K ⊆ Z.filter fun z => l ∈ S z := by
        intro z hz
        refine mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (ks hz)).1).1,?_⟩
        by_cases xz : x = z
        · exact xz ▸ (mem_inter.mp lx).1
        obtain ⟨t,ht⟩ := card_pos.mp (share x hx z hz xz)
        have tx : t ∈ S x ∩ F := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht).1).1,(mem_inter.mp ht).2⟩
        rw [hl] at tx
        rw [← mem_singleton.mp tx]
        exact (mem_inter.mp (mem_inter.mp ht).1).2
      have cnt := (card_le_card sub).trans (use l (mem_inter.mp lx).2)
      have ub (z) (hz : z ∈ K) : debt z ≤ 1 := by
        have h := (mem_filter.mp (sub hz)).2
        have : 0 < (S z ∩ F).card := card_pos.mpr ⟨l,mem_inter.mpr ⟨h,(mem_inter.mp lx).2⟩⟩
        have := full z hz
        unfold debt
        omega
      have s := sum_le_sum ub
      rw [sum_const,smul_eq_mul,mul_one] at s
      omega
    rw [sum_eq_zero (fun x hx => Nat.eq_zero_of_not_pos (fun h => live ⟨x,hx,h⟩))]
    decide
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid Residual
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point} {B E F L : Finset (Finset Point)}
    {G : Finset (Finset (Finset Point))} {S : Point → Finset (Finset Point)}

theorem pair_avoid (cov : IsCover A x B) (la : IsLine A a) (sa : a.card = 7)
    (bt : b ≠ t) (bu : b ∈ B) (tu : t ∈ B) (ab : Disjoint a b) (at' : Disjoint a t) :
    a ∈ B := by
  by_contra n
  let D := (B.erase b).erase t
  have sub : D ⊆ B := (erase_subset ..).trans (erase_subset ..)
  have h := row_bound (R := D) la (fun l hl => cov.2.1 l (sub hl)) (fun m => n (sub m))
  have sz : D.card = 5 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨bt.symm,tu⟩),card_erase_of_mem bu,cov.1]
  have sb : a ⊆ insert x (a ∩ D.biUnion id) := by
    intro p hp
    by_cases px : p = x
    · exact mem_insert.mpr (Or.inl px)
    have mem : p ∈ B.biUnion id := cov.2.2.symm ▸ mem_erase.mpr ⟨px,la.sub hp⟩
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp mem
    refine mem_insert_of_mem (mem_inter.mpr ⟨hp,mem_biUnion.mpr
      ⟨l,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hl⟩⟩,pl⟩⟩)
    · rintro rfl
      exact disjoint_left.mp at' hp pl
    rintro rfl
    exact disjoint_left.mp ab hp pl
  have := (card_le_card sb).trans (card_insert_le ..)
  omega

theorem pair_separate (gc : IsGC 7 A)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (xz : x ∈ Z) (cov : IsCover A x B)
    (_ha : a ∈ G.biUnion id) (hb : b ∈ G.biUnion id) (ha' : a ∈ B) (dab : Disjoint a b)
    (R) (hr : R ∈ G) (ar : a ∈ R) : b ∈ R := by
  obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp hb
  by_contra no
  have ne : R ≠ Q := fun e => no (e.symm ▸ bq)
  obtain ⟨dis,off⟩ := sep R hr Q hq ne
  have full := poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz) cov ha'
  have := poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq
  rw [disjoint_iff_inter_eq_empty.mp dab,card_empty] at this
  omega

theorem pair_used (gc : IsGC 7 A) (cap : Capped A 7)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (_sz : ∀ l ∈ E, l.card = 6) (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa : x ∈ A) (xz : x ∈ Z) (cov : IsCover A x B)
    (thin : ∀ R ∈ G, (B ∩ R).card ≤ 2)
    (ha : a ∈ G.biUnion id) (hb : b ∈ G.biUnion id)
    (sa : a.card = 7) (sb : b.card = 7) (ab : a ≠ b) (dab : Disjoint a b)
    (ha' : a ∈ B) (hb' : b ∈ B)
    (all : ∀ l, IsLine A l → l.card = 7 → l = a ∨ l = b) :
    (∃ t ∈ E, Disjoint a t ∨ Disjoint b t) ∨ (∃ t ∈ F, Disjoint a t ∧ Disjoint b t) := by
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ha
  have br := pair_separate gc fam sep core xz cov (mem_biUnion.mpr ⟨R,hr,ar⟩) hb ha' dab R hr ar
  let D := B \ {a,b}
  have cardD : D.card = 5 := by
    unfold D
    rw [card_sdiff_of_subset (insert_subset ha' (singleton_subset_iff.mpr hb')),cov.1,card_pair ab]
  have big : ∃ t ∈ D, 5 ≤ (t \ (a ∪ b)).card := by
    by_contra! n
    have sub : B.biUnion id ⊆ (a ∪ b) ∪ D.biUnion (fun t => t \ (a ∪ b)) := by
      intro p hp
      by_cases px : p ∈ a ∪ b
      · exact mem_union_left _ px
      obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
      refine mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,?_⟩,mem_sdiff.mpr ⟨pl,px⟩⟩)
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact px (mem_union_left _ pl)
      exact px (mem_union_right _ pl)
    have u := (card_le_card sub).trans (card_union_le ..)
    have v := card_biUnion_le_card_mul D (fun t => t \ (a ∪ b)) 4 (fun t ht => Nat.le_of_lt_succ (n t ht))
    rw [cov.2.2,card_erase_of_mem xa,gc.1,card_union_of_disjoint dab,sa,sb] at u
    omega
  obtain ⟨t,ht,large⟩ := big
  obtain ⟨tb,nt⟩ := mem_sdiff.mp ht
  have tl := cov.2.1 t tb
  have lt : t.card ≤ 6 := by
    have := tl.le cap
    have neq : t.card ≠ 7 := fun n => nt (by simpa only [mem_insert,mem_singleton] using all t tl n)
    omega
  have si : (t ∩ (a ∪ b)).card = (t ∩ a).card + (t ∩ b).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint (dab.mono inter_subset_right inter_subset_right)]
  have tc := card_sdiff_add_card_inter t (a ∪ b)
  have ds : Disjoint a t ∨ Disjoint b t := by
    by_contra! h
    have n (l : Finset Point) (no : ¬Disjoint l t) : (t ∩ l).card ≠ 0 :=
      fun z => no (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)).symm
    have := n a h.1
    have := n b h.2
    omega
  have out : t ∉ G.biUnion id := by
    intro tc'
    have tr : t ∈ R := by
      rcases ds with h|h
      · exact pair_separate gc fam sep core xz cov (mem_biUnion.mpr ⟨R,hr,ar⟩) tc' ha' h R hr ar
      exact pair_separate gc fam sep core xz cov hb tc' hb' h R hr br
    have sub : insert t {a,b} ⊆ B ∩ R :=
      insert_subset (mem_inter.mpr ⟨tb,tr⟩) (insert_subset (mem_inter.mpr ⟨ha',ar⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb',br⟩)))
    have := (card_le_card sub).trans (thin R hr)
    rw [card_insert_of_notMem nt,card_pair ab] at this
    omega
  by_cases te : t ∈ E
  · exact Or.inl ⟨t,te,ds⟩
  have tf : t ∈ F := by
    by_contra no
    have := short t tl out te no
    omega
  have := nf t tf
  exact Or.inr ⟨t,tf,(disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (show (t ∩ a).card = 0 by omega))).symm,
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (show (t ∩ b).card = 0 by omega))).symm⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem pair_miss_count (g : G.card = 4)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (el : ∀ l ∈ E, IsLine A l) (sz : ∀ l ∈ E, l.card = 6)
    (out : ∀ l ∈ E, l ∉ G.biUnion id)
    (use : ∀ t ∈ E, ¬few_free (G.biUnion id) t → (Z.filter fun x => t ∈ S x).card ≤ 3)
    (six : ∀ t ∈ E, (Z.filter fun x => t ∈ S x).card ≤ 7)
    (unique : ∀ l ∈ G.biUnion id, l.card ≠ 7 → (Z.filter fun x => l ∈ S x).card ≤ 1) :
    (∑ x ∈ Z, (S x ∩ E).card) + (∑ x ∈ Z, low_miss (S x) (G.biUnion id) E) +
      (∑ t ∈ E.filter (few_free (G.biUnion id)), (t ∩ Z).card) ≤
      6 * E.card + 3 * (E.filter (few_free (G.biUnion id))).card := by
  let C := G.biUnion id
  have row (t) (te : t ∈ E) :
      (Z.filter fun x => t ∈ S x).card + (Z.filter fun x => LowMiss (S x) C t).card +
        (if few_free C t then (t ∩ Z).card else 0) ≤ 6 + 3 * (if few_free C t then 1 else 0) := by
    by_cases ft : few_free C t
    · rw [if_pos ft,if_pos ft]
      let N := C.filter (fun l => Disjoint t l)
      have n := union_miss g fam sep core (el t te) (sz t te) (out t te)
      change N.card + (t ∩ Z).card ≤ 2 at n
      have sub : (Z.filter fun x => LowMiss (S x) C t) ⊆
          N.biUnion (fun l => Z.filter fun x => l ∈ S x) := by
        intro x hx
        obtain ⟨xz,_,l,hl,dis⟩ := mem_filter.mp hx
        exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨(mem_inter.mp hl).2,dis.symm⟩,
          mem_filter.mpr ⟨xz,(mem_inter.mp hl).1⟩⟩
      have pay (l) (hl : l ∈ N) : (Z.filter fun x => l ∈ S x).card ≤ 1 :=
        unique l (mem_filter.mp hl).1 (fun seven => ft ⟨l,(mem_filter.mp hl).1,seven,(mem_filter.mp hl).2.symm⟩)
      have bound := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum pay))
      rw [sum_const,smul_eq_mul,mul_one] at bound
      have := six t te
      omega
    rw [if_neg ft,if_neg ft]
    have sub : (Z.filter fun x => LowMiss (S x) C t) ⊆ (Z.filter fun x => t ∈ S x) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
    have := card_le_card sub
    have := use t te ft
    omega
  have eq (x) : (S x ∩ E).card = ∑ t ∈ E, if t ∈ S x then 1 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, smul_eq_mul,mul_one]
  have count := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum,← card_filter,sum_const,smul_eq_mul,mul_comm E.card] at count
  rw [sum_congr rfl (fun x _ => eq x),sum_comm]
  unfold low_miss
  simp only [card_filter] at count ⊢
  rw [sum_comm (s := Z) (t := E)]
  exact count

theorem pair_point (gc : IsGC 7 A) (cap : Capped A 7)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (sz : ∀ l ∈ E, l.card = 6) (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa : x ∈ A) (xz : x ∈ Z) (cov : IsCover A x B)
    (thin : ∀ R ∈ G, (B ∩ R).card ≤ 2) :
    let C := G.biUnion id
    6 ≤ (B ∩ C).card + (if ∃ R ∈ G, (B ∩ R).card = 2 then 1 else 0) +
      (B ∩ C.filter (fun l => l.card = 7)).card +
      (B ∩ E).card + low_miss B C E + (B ∩ F).card +
      (if (B ∩ C).card = 0 then 6 - ((B ∩ E).card + (B ∩ F).card) else 0) := by
  intro C
  by_cases some : (B ∩ C).Nonempty
  · obtain ⟨a,ha⟩ := some
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (mem_inter.mp ha).2
    have sub : R ⊆ C := fun l hl => mem_biUnion.mpr ⟨R,hr,hl⟩
    have meet (b) (hb : b ∈ B ∩ C) (br : b ∉ R) : (a ∩ b).Nonempty := by
      obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp (mem_inter.mp hb).2
      have ne : R ≠ Q := fun h => br (h.symm ▸ bq)
      obtain ⟨dis,off⟩ := sep R hr Q hq ne
      have full := poly_full_row gc (fam R hr) (fam Q hq) dis off ar (core R hr xz) (core Q hq xz)
        cov (mem_inter.mp ha).1
      exact card_pos.mp (by rw [poly_row_meets (fam R hr) (fam Q hq) dis ar full.1 bq]; decide)
    have price := low_anchor (R := R) (C := C) gc cap sz nf short xa cov ha ar sub meet
    have := thin R hr
    split_ifs with p <;> try omega
    all_goals
      have no : (B ∩ R).card ≠ 2 := fun h => p ⟨R,hr,h⟩
      omega
  have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp some)
  rw [if_pos z]
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical
set_option maxHeartbeats 6000000 in

theorem pair_final :
 let P:=Finset (ℝ×ℝ)
 ∀X:P,IsGC 7 X→
 let ln:=fun Y l:P=>∃u:ℝ×ℝ×ℝ,
 (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,ln X l→l.card≤7)→
 (∀a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
 Disjoint a b→Disjoint a c→¬Disjoint b c)→
 (∀D:Finset P,(∀l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25)→
 let M:=fun R:Finset P=>X \ R.biUnion id
 ∀G:Finset (Finset P),G.card=4→
 (∀R,R∈G↔(∀l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
 (∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)→
 (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
 (∀R∈G,IsGC 2 (M R)∧(∀l,ln X l→(l∩M R).card≤3)∧
 (let T:=(M R).powerset.filter fun l=>ln (M R) l∧l.card=3
 3≤T.card∧T.card≤4)∧
 ∀x∈M R,∀S:Finset P,S.card=7→
 (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
 let Z:=X \ G.biUnion M
 Z.card=12→
 (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤l.card)→
 (∀R∈G,∀Q∈G,R≠Q→
 (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1))+
 (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1))+
 ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
 (∑ R∈G,∑ l∈R,l.card)≤123→
 (∀R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
 (∀l,ln X l→l.card=7→l∈L)→
 L.card≤5→
 let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
 let E:=fun k=>S k \ G.biUnion id
 let e:=(E 6).card
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 let v:=(X.filter fun p=>d p<4∨5<d p).card
 h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e≤4→
 (e=4→1≤(E 5).card)→4 ≤ m→
 ( m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6)∧
 (h=1→m=12→(X.filter fun p=>d p<5∨6<d p).card=0)∧
 (h=2→m=9→v=0)∧
 (h=3→m=7→v≤2)∧
 (h=4→m=6→v≤1)∧
 (h=1→m=12→L.Nonempty→e=0∧L.card≤2∧∃ R∈ G,L⊆ R∧(∑ l∈ R,l.card)=31))→L.card=2→∀a∈L,∀b∈L,¬Disjoint a b := by
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair _total per L all few
    S E e m h d v _budget geometry ne _known _many info two a ha b hb dab
  let B := E 6
  have gg : ∀ R ∈ G, (∀ l ∈ R, IsLine X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30 :=
    fun R hr => (fam R).mp hr
  have dis := fun R hr Q hq hne => (sep R hr Q hq hne).1
  have apart := fun R hr Q hq hne => (sep R hr Q hq hne).2
  have el (t) (ht : t ∈ B) : IsLine X t := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
  have sz (t) (ht : t ∈ B) : t.card = 6 := (mem_filter.mp (mem_sdiff.mp ht).1).2
  have rare (l) (hl : l ∈ G.biUnion id) (sev : l.card = 7) : (l ∩ Z).card ≤ 1 := by
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp hl
    have geq : G.filter (fun Q => l ∉ Q) = G.erase R := by
      ext Q
      rw [mem_filter,mem_erase]
      exact ⟨fun ⟨hq,n⟩ => ⟨fun e => n (e.symm ▸ lr),hq⟩,
        fun ⟨n,hq⟩ => ⟨hq,fun lq => disjoint_left.mp (dis Q hq R hr n) lq lr⟩⟩
    have ub := lim l ((gg R hr).1 l lr)
    rw [geq,card_erase_of_mem hr,g,sev] at ub
    omega
  have cc : Capped X 7 := fun u p => cap _ ⟨u,p,rfl⟩
  have nf (f) (fe : f ∈ E 5) : f.card = 5 := (mem_filter.mp (mem_sdiff.mp fe).1).2
  have fl (f) (fe : f ∈ E 5) : IsLine X f := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp fe).1).1).2
  have short (l) (hl : IsLine X l) (hg : l ∉ G.biUnion id) (he : l ∉ B) (no : l ∉ E 5) : l.card ≤ 4 := by
    have mem (k) (eq : l.card = k) : l ∈ E k :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hl.sub,hl⟩,eq⟩,hg⟩
    have n7 : l.card ≠ 7 := fun eq => hg (mem_filter.mp (all l hl eq)).1
    have n6 : l.card ≠ 6 := fun eq => he (mem 6 eq)
    have n5 : l.card ≠ 5 := fun eq => no (mem 5 eq)
    have := cap l hl
    omega
  have covers (x) : ∃ V, x ∈ X → IsCover X x V := by
    by_cases hx : x ∈ X
    · obtain ⟨V,hv⟩ := obtain_cover gc hx
      exact ⟨V,fun _ => hv⟩
    exact ⟨∅,fun k => absurd k hx⟩
  choose V cov using covers
  have force (R) (hr : R ∈ G) (x) (hx : x ∈ M R) : R ⊆ V x := by
    obtain ⟨s,l,c⟩ := cov x (mem_sdiff.mp hx).1
    exact (small R hr).2.2.2 x hx (V x) s l c
  have sub : Z ⊆ X := sdiff_subset
  have core (R) (hr : R ∈ G) : Z ⊆ R.biUnion id := by
    intro x hx
    by_contra n
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨sub hx,n⟩⟩)
  have dense (R) (hr : R ∈ G) : DenseFamily X R :=
    ⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩
  have transfer (t) : (Z.filter fun x => t ∈ V x) ⊆ users X V t := by
    intro x hx
    obtain ⟨xz,xt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub xz,xt⟩
  have six (t) (te : t ∈ B) := (card_le_card (transfer t)).trans
    (Demand.ext_six_cap gc cc low cov (el t te) (sz t te))
  have unique (l) (hl : l ∈ G.biUnion id) (ns : l.card ≠ 7) :
      (Z.filter fun x => l ∈ V x).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (LowFive.normal_core gc cc low cov dense priv force core hl ns)
    exact fun x hx => mem_inter.mpr ⟨transfer l hx,(mem_filter.mp hx).1⟩
  let C := G.biUnion id
  let Y := G.biUnion fun R => Z.filter fun x => (V x ∩ R).card = 2
  have capF (t) (ht : t ∈ E 5) : (users X V t ∩ Z).card ≤ 4 :=
    (card_le_card inter_subset_left).trans (Demand.five gc low fam cov (fl t ht) (nf t ht) (mem_sdiff.mp ht).2)
  have thin (x) (hx : x ∈ Z) (R) (hr : R ∈ G) :=
    (H1Cap.reuse cc low flat (dense R hr).2.1 (dense R hr).1 (dense R hr).2.2
      (core R hr hx) (cov x (sub hx))).1
  have iffP (x) (hx : x ∈ Z) : (∃ R ∈ G, (V x ∩ R).card = 2) ↔ x ∈ Y := by
    simp only [Y,mem_biUnion,mem_filter,hx,true_and]
  have sa : a.card = 7 := (mem_filter.mp ha).2
  have sb : b.card = 7 := (mem_filter.mp hb).2
  have ac : a ∈ C := (mem_filter.mp ha).1
  have bc : b ∈ C := (mem_filter.mp hb).1
  have ab : a ≠ b := by
    rintro rfl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < a.card by omega)
    exact disjoint_left.mp dab hx hx
  have eqL : L = {a,b} :=
    (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [two,card_pair ab])).symm
  have line (l) (hl : l ∈ C) : IsLine X l := by
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp hl
    exact (gg R hr).1 l lr
  have splitL (l) (hl : IsLine X l) (n : l.card = 7) : l = a ∨ l = b := by
    have := all l hl n
    rwa [eqL,mem_insert,mem_singleton] at this
  let Q := Z.filter fun x => L ⊆ V x
  have paid : Y ⊆ Q := by
    intro x hx
    obtain ⟨R,hr,w⟩ := mem_biUnion.mp hx
    obtain ⟨xz,n⟩ := mem_filter.mp w
    have big := (H1Cap.reuse cc low flat (gg R hr).1 (gg R hr).2.1 (gg R hr).2.2
      (core R hr xz) (cov x (sub xz))).2 n
    obtain ⟨l,t,lt,eq⟩ := card_eq_two.mp n
    have lr := (mem_inter.mp (show l ∈ V x ∩ R by rw [eq];simp)).2
    have tr := (mem_inter.mp (show t ∈ V x ∩ R by rw [eq];simp)).2
    have cl := (gg R hr).1 l lr
    have ct := (gg R hr).1 t tr
    have := cl.le cc
    have := ct.le cc
    rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at big
    have := card_union_le l t
    have sl : l ∈ L := all l cl (by omega)
    have st : t ∈ L := all t ct (by omega)
    have val : V x ∩ R = L := eq_of_subset_of_card_le
      (by rw [eq];exact insert_subset sl (singleton_subset_iff.mpr st)) (by omega)
    exact mem_filter.mpr ⟨xz,val ▸ (show V x ∩ R ⊆ V x from inter_subset_left)⟩
  have q : Q.card ≤ 1 := by
    by_cases mq : Q.Nonempty
    · obtain ⟨x,hx⟩ := mq
      obtain ⟨xz,used⟩ := mem_filter.mp hx
      obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ac
      have br := pair_separate gc dense sep core xz (cov x (sub xz)) ac bc (used ha) dab R hr ar
      have w : L ⊆ R := by rw [eqL];exact insert_subset ar (singleton_subset_iff.mpr br)
      have cost : (L.biUnion id).card = 14 := by
        rw [eqL,biUnion_insert,singleton_biUnion,id_eq,id_eq,card_union_of_disjoint dab,sa,sb]
      have u := poly_pair_unique gc cc cov flat (gg R hr).1 (gg R hr).2.1 (priv R hr)
        (small R hr).1.1 (force R hr) w two cost
      refine (card_le_card ?_).trans u
      intro y hy
      obtain ⟨yz,p⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub yz,p⟩,core R hr yz⟩
    rw [not_nonempty_iff_eq_empty.mp mq,card_empty]
    decide
  have avoid (l) (hl : l ∈ L) (x) (hx : x ∈ Z) (t) (tx : t ∈ V x) (dj : Disjoint l t)
      (no : l ∉ V x) : x ∈ l := by
    have ll := line l (mem_filter.mp hl).1
    have c := cov x (sub hx)
    exact avoid_seven ll.sub (mem_filter.mp hl).2 c.1 c.2.2 tx
      (fun u hu => ll.overlap (c.2.1 u hu) (fun e => no (e.symm ▸ hu))) dj.symm
  have limuse (l) (hl : l ∈ L) : (Z.filter fun x => l ∈ V x).card ≤ 1 + Q.card := by
    obtain ⟨t,ht,lt⟩ := exists_mem_ne (show 1 < L.card by omega) l
    have dj : Disjoint t l := by
      rw [eqL,mem_insert,mem_singleton] at hl ht
      rcases hl with rfl|rfl <;> rcases ht with rfl|rfl <;> first | exact dab | exact dab.symm | contradiction
    have eq : L = {l,t} := (eq_of_subset_of_card_le
      (insert_subset hl (singleton_subset_iff.mpr ht)) (by rw [card_pair lt.symm,two])).symm
    have inc : (Z.filter fun x => l ∈ V x) ⊆ (t ∩ Z) ∪ Q := by
      intro x hx
      obtain ⟨xz,used⟩ := mem_filter.mp hx
      by_cases v : t ∈ V x
      · exact mem_union_right _ (mem_filter.mpr ⟨xz,by rw [eq];exact insert_subset used (singleton_subset_iff.mpr v)⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨avoid t ht x xz l used dj v,xz⟩)
    exact (card_le_card inc).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (rare t (mem_filter.mp ht).1 (mem_filter.mp ht).2) _))
  have count (T : Finset (Finset Point)) :
      (∑ t ∈ T, (Z.filter fun x => t ∈ V x).card) = ∑ x ∈ Z, (V x ∩ T).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
  have ub := sum_le_sum limuse
  rw [count,sum_const,smul_eq_mul,two] at ub
  have pressure := pair_pressure X gc cap flat low G g gg priv dis apart V cov force per zs lim few geometry.2 two
  change (∑ x ∈ Z, (V x ∩ C).card) ≤ 13 + ∑ x ∈ Z, (V x ∩ L).card at pressure
  have bound (t) (_te : t ∈ B) (tm : ¬few_free C t) :
      (Z.filter fun x => t ∈ V x).card ≤ 3 := by
    obtain ⟨l,lc,n,dj⟩ := not_not.mp tm
    have hl : l ∈ L := mem_filter.mpr ⟨lc,n⟩
    have inc : (Z.filter fun x => t ∈ V x) ⊆ (l ∩ Z) ∪ Z.filter fun x => l ∈ V x := by
      intro x hx
      obtain ⟨xz,tx⟩ := mem_filter.mp hx
      by_cases lx : l ∈ V x
      · exact mem_union_right _ (mem_filter.mpr ⟨xz,lx⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨avoid l hl x xz t tx dj lx,xz⟩)
    have := (card_le_card inc).trans (card_union_le ..)
    have := limuse l hl
    have := rare l lc n
    omega
  have mb := pair_miss_count g dense sep core el sz (fun t ht => (mem_sdiff.mp ht).2) bound six unique
  let D := B.filter (few_free C)
  have ds : D.card ≤ e := card_le_card (filter_subset _ _)
  have costE : (∑ x ∈ Z, (V x ∩ B).card) + (∑ x ∈ Z, low_miss (V x) C B) ≤ 6*e + 3*D.card :=
    Nat.le_trans (Nat.le_add_right ..) mb
  let f := (E 5).card
  have bf (t) (ht : t ∈ E 5) : (Z.filter fun x => t ∈ V x).card ≤ 4 :=
    (card_le_card (show (Z.filter fun x => t ∈ V x) ⊆ users X V t ∩ Z from
      fun x hx => mem_inter.mpr ⟨transfer t hx,(mem_filter.mp hx).1⟩)).trans (capF t ht)
  let F := ∑ x ∈ Z, (V x ∩ E 5).card
  have costF : F ≤ 4*f := by
    have s := sum_le_sum bf
    rwa [count,sum_const,smul_eq_mul,mul_comm] at s
  have discount : 3*D.card + F + 3*Q.card ≤ 3*e + 4*f := by
    by_cases live : Q.Nonempty
    · obtain ⟨x,hx⟩ := live
      obtain ⟨xz,lx⟩ := mem_filter.mp hx
      have loss := pair_used gc cc dense sep core sz nf short (sub xz) xz (cov x (sub xz))
        (thin x xz) ac bc sa sb ab dab (lx ha) (lx hb) splitL
      rcases loss with ⟨t,te,dj⟩|⟨t,tf,da,db⟩
      · have lt : D.card < e := by
          refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
          have no := (mem_filter.mp (show t ∈ D from h te)).2
          rcases dj with da|db
          · exact no ⟨a,ac,sa,da⟩
          exact no ⟨b,bc,sb,db⟩
        omega
      have smallT : (Z.filter fun y => t ∈ V y) ⊆ Q := by
        intro y hy
        obtain ⟨yz,ty⟩ := mem_filter.mp hy
        have u : a ∈ V y ∨ b ∈ V y := by
          by_contra! n
          exact disjoint_left.mp dab (avoid a ha y yz t ty da n.1) (avoid b hb y yz t ty db n.2)
        have at' : a ≠ t := by have := nf t tf; rintro rfl; omega
        have bt : b ≠ t := by have := nf t tf; rintro rfl; omega
        refine mem_filter.mpr ⟨yz,?_⟩
        rw [eqL]
        rcases u with ay|by'
        · exact insert_subset ay (singleton_subset_iff.mpr
            (pair_avoid (cov y (sub yz)) (line b bc) sb at' ay ty dab.symm db))
        exact insert_subset (pair_avoid (cov y (sub yz)) (line a ac) sa bt by' ty dab da)
          (singleton_subset_iff.mpr by')
      have s := sum_le_sum (s := (E 5).erase t) (fun l hl => bf l (mem_erase.mp hl).2)
      rw [sum_const,smul_eq_mul,card_erase_of_mem tf] at s
      have ft := add_sum_erase (E 5) (fun l => (Z.filter fun x => l ∈ V x).card) tf
      rw [count (E 5)] at ft
      have := card_le_card smallT
      have : 0 < (E 5).card := card_pos.mpr ⟨t,tf⟩
      unfold F f at *
      omega
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp live)
    omega
  obtain ⟨m13,m12,m9,m7,m6,_,_,_,_,mm⟩ := info
  have m1 : e = 1 → f ≤ 10 := by
    intro n
    have h1 : 1 ≤ h := by unfold h;omega
    have := m12 h1
    have cut : h ≠ 1 ∨ m ≠ 12 := by
      by_contra! z
      exact (show 1 ≠ 0 by decide) (n.symm.trans (mm z.1 z.2 ⟨a,ha⟩).1)
    unfold f; unfold m at *
    omega
  have m2 : e = 2 → f ≤ 7 := by
    intro n
    have := m9 (by unfold h;omega)
    unfold f; unfold m at *
    omega
  have m3 : e = 3 → f ≤ 4 := by
    intro n
    have := m7 (by unfold h;omega)
    unfold f; unfold m at *
    omega
  have m4 : e = 4 → f ≤ 2 := by
    intro n
    have := m6 (by unfold h;omega)
    unfold f; unfold m at *
    omega
  have m0 : f ≤ 13 := by unfold f;unfold m at m13;omega
  have zero := pair_debt gc cc sub cov sz nf short bf ne m2 m3 m4
  let W := Z.filter fun x => (V x ∩ C).card = 0
  let debt := fun x => 6 - ((V x ∩ B).card + (V x ∩ E 5).card)
  change (∑ x ∈ W, debt x) ≤ if e ≤ 1 then 0 else if e = 2 then 3 else 8 at zero
  have basic (x) (hx : x ∈ Z) :
      6 ≤ (V x ∩ C).card + (if x ∈ Y then 1 else 0) + (V x ∩ L).card +
        (V x ∩ B).card + low_miss (V x) C B + (V x ∩ E 5).card +
        (if (V x ∩ C).card = 0 then debt x else 0) := by
    have z := pair_point gc cc dense sep core sz nf short (sub hx) hx (cov x (sub hx)) (thin x hx)
    dsimp only at z
    by_cases hh : x ∈ Y
    · rw [if_pos ((iffP x hx).mpr hh)] at z
      rw [if_pos hh]
      exact z
    rw [if_neg (mt (iffP x hx).mp hh)] at z
    rw [if_neg hh]
    exact z
  have agg := sum_le_sum basic
  rw [sum_const,smul_eq_mul,zs,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter,← sum_filter] at agg
  have py : (Z ∩ Y).card ≤ Q.card := (card_le_card inter_subset_right).trans (card_le_card paid)
  have total : 72 ≤ 19 + 9*e + 4*f + (∑ x ∈ W, debt x) := by
    unfold W F at *
    omega
  clear * - total zero m0 m1 m2 m3 m4 ne
  interval_cases e <;> split_ifs at zero <;> omega
end OMA.S_g_gasca_maeztu_7
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := OMA.S_g_gasca_maeztu_7.pair_final
