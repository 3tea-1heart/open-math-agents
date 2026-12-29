import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Five six-node carriers and exceptional triples

An exceptional six-line union leaves three points whose covers contain
those six lines. All three points lie on the family. Two different such
unions cannot miss a common family point, by the five-line bound.
Combining line-use estimates with the projective arrangement inequality
gives the weighted count.
-/

/-!
# Carrier usage estimates

Interpolation, growth and bounds for the number of users are adapted from the
public proof of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents,
Apache-2.0), including lemmas by @drdedge. Original statement by @thatoneguy006.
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
noncomputable def offCarriers {s : ℕ} (X : Finset Point) (Q : Fin s → Equation) :=
  X \ univ.biUnion (fun i => lineSet X (Q i))
theorem mem_offCarriers {s : ℕ} {X : Finset Point} {Q : Fin s → Equation} {x : Point} :
    x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
  simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
    not_exists]
  apply and_congr_right
  intro h
  simp [h]
theorem remove_trace_factors {s n : ℕ} {X : Finset Point} {Q : Fin s → Equation}
    (hdis : Function.Injective fun i => lineSet X (Q i))
    {x : Point} {L : Fin n → Equation} (good : ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
    (cover : ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
    (hh : ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
    ∃ R : Fin (n-s) → Equation, (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
      ∀ y ∈ offCarriers X Q, (∃ i, through (R i) y) ↔ y ≠ x := by
  choose f hf using hh
  have inj : Function.Injective f := by
    intro i j eq
    exact hdis (show lineSet X (Q i) = lineSet X (Q j) by rw [← hf, ← hf, eq])
  let U := (univ.image f)ᶜ
  have cardU : U.card = n-s := by
    simp only [U, card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq cardU).symm
  refine ⟨fun i => L (e i), fun _ => good _, ?_⟩
  intro y hy
  have h := (mem_offCarriers.mp hy)
  constructor
  · rintro ⟨i,hi⟩
    exact (cover y h.1).mp ⟨_,hi⟩
  intro ne
  obtain ⟨j,hj⟩ := (cover y h.1).mpr ne
  have mem : j ∈ U := by
    apply mem_compl.mpr
    intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hh' : y ∈ lineSet X (L (f i)) := mem_filter.mpr ⟨h.1,hj⟩
    rw [hf i] at hh'
    exact h.2 i (mem_filter.mp hh').2
  obtain ⟨i,hi⟩ := e.surjective ⟨j,mem⟩
  exact ⟨i, by change through (L (e i)) y; rw [hi]; exact hj⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem cp_degree {n : ℕ} (L : Fin n → Equation) :
    (∏ i, form (L i)).totalDegree ≤ n := by
  refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
  simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => form_degree (L i)))
private theorem cp_zero {n : ℕ} {L : Fin n → Equation} {y : Point}
    (h : ∃ i, through (L i) y) : valAt y (∏ i, form (L i)) = 0 := by
  obtain ⟨i,hi⟩ := h
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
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
theorem gc_complement {X : Finset Point} {n s : ℕ} (h : IsGC n X) (hs : s ≤ n)
    (Q : Fin s → Equation) (hne : ∀ i, (lineSet X (Q i)).Nonempty)
    (hdis : Function.Injective fun i => lineSet X (Q i))
    (hcard : (offCarriers X Q).card = (n-s+2)*(n-s+1)/2) :
    IsGC (n-s) (offCarriers X Q) := by
  refine ⟨hcard, ?_⟩
  intro x hx
  obtain ⟨hxX,havoid⟩ := mem_offCarriers.mp hx
  obtain ⟨L,good,cov⟩ := h.2 x hxX
  have cover : ∀ y ∈ X, (∃ i, through (L i) y) ↔ y ≠ x := cov
  have non : ∀ i, ¬ through (L i) x :=
    fun i hi => (cover x hxX).mp ⟨i,hi⟩ rfl
  have small : ((offCarriers X Q).erase x).card < (n-s+2)*(n-s+1)/2 := by
    rw [← hcard]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (n-s) _ small
  let B := ∏ i, form (Q i)
  have bn : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact havoid i ((form_through _ _).mp (by rw [e,map_zero]))
  have bd : (B*T).totalDegree ≤ n := by
    refine (totalDegree_mul ..).trans ?_
    exact (Nat.add_le_add (cp_degree Q) td).trans (by omega)
  have bz : ∀ y ∈ X, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hl : ∃ i, through (Q i) y
    · exact mul_eq_zero_of_left (cp_zero hl) _
    · apply mul_eq_zero_of_right
      exact tz _ (mem_erase.mpr ⟨ne, mem_offCarriers.mpr ⟨hy,not_exists.mp hl⟩⟩)
  have pz : ∀ y ∈ X, y ≠ x → valAt y (∏ i, form (L i)) = 0 :=
    fun y hy ne => cp_zero ((cover y hy).mpr ne)
  have dv := gc_separator_multiple h (cp_degree L) bd (mul_ne_zero bn tn) pz bz
  apply remove_trace_factors hdis good cover
  intro i
  apply trace_factor (hne i) (havoid i) non
  have di : form (Q i) ∣ B :=
    dvd_prod_of_mem (fun j => form (Q j)) (mem_univ i)
  exact (dvd_mul_of_dvd_left di T).trans dv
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
theorem boundary_sextic (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up : ∀ i, Up (V i) ≤ V (i+1))
    (top : finrank K (V 7) = 6)
    (many : (∑ i ∈ Finset.range 7, finrank K (V i)) = 7)
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    ((∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 6, finrank K (V i)) = 3) ∨
    ∃ g : K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  by_cases caseA : finrank K (V 6) = 4 ∧ finrank K (V 5) = 2 ∧ finrank K (V 4) = 1
  · left
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  right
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
def traces (A : Finset Point) := A.powerset.filter (IsLine A)
def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
def cost (l : Finset Point) : ℕ :=
  (if l.card = 3 then 2 else 0) + (if l.card = 4 then 7 else 0) +
  (if l.card = 5 then 13 else 0) + (if l.card = 6 then 20 else 0)
theorem cost_eq (A : Finset Point) :
    ∑ l ∈ traces A, cost l = 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card := by
  simp only [cost, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, linesOf]
  ring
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
theorem family_range {n : ℕ} {A Y : Finset Point} (h : IsGC n A) {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] Curve)
    (deg : ∀ v, (f v).totalDegree ≤ n) (van : ∀ v, ∀ p ∈ A, p ∉ Y → valAt p (f v) = 0) :
    (Y.card < finrank ℝ V → ∃ v ≠ 0, f v = 0) ∧
    (Function.Injective f → finrank ℝ V = Y.card → ∀ P : Curve, P.totalDegree ≤ n →
      (∀ p ∈ A, p ∉ Y → valAt p P = 0) → ∃ v, f v = P) := by
  let g : V →ₗ[ℝ] (↥Y → ℝ) := LinearMap.pi fun y => (valAt y.val).toLinearMap.comp f
  have ker (v : V) (w : Curve) (dw : w.totalDegree ≤ n) (zw : ∀ p ∈ A, p ∉ Y → valAt p w = 0)
      (e : ∀ y : ↥Y, valAt y.val (f v) = valAt y.val w) : f v = w := by
    rw [← sub_eq_zero]
    apply vanishing_zero h
    · exact (totalDegree_sub _ _).trans (max_le (deg v) dw)
    intro p hp
    rw [map_sub,sub_eq_zero]
    by_cases py : p ∈ Y
    · exact e ⟨p,py⟩
    rw [van v p hp py,zw p hp py]
  have dimY : finrank ℝ (↥Y → ℝ) = Y.card := by rw [finrank_fintype_fun_eq_card,Fintype.card_coe]
  constructor
  · intro lt
    have ni : ¬ Function.Injective g := fun i => by
      have := LinearMap.finrank_le_finrank_of_injective i
      omega
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff] at ni
    push Not at ni
    obtain ⟨v,hv,nz⟩ := ni
    refine ⟨v,nz,ker v 0 (by simp) (by simp) fun y => ?_⟩
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  intro inj e P dP zP
  have gi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro v hv
    refine (map_eq_zero_iff f inj).mp (ker v 0 (by simp) (by simp) fun y => ?_)
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans dimY.symm)).mp gi
    (fun y => valAt y.val P)
  exact ⟨v,ker v P dP zP fun y => congrFun hv y⟩
def mulBy (G : Curve) (d : ℕ) : DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G : Curve} (nz : G ≠ 0) (d : ℕ) : Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d : ℕ} (w : DSpace d) : w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2
theorem tight_dvd {n d e : ℕ} {A Y : Finset Point} (h : IsGC n A) {G : Curve} (nz : G ≠ 0)
    (dg : G.totalDegree ≤ e) (le : e + d ≤ n) (zero : ∀ p ∈ A, p ∉ Y → valAt p G = 0)
    (size : Y.card = (d+2)*(d+1)/2) {P : Curve} (dP : P.totalDegree ≤ n)
    (zP : ∀ p ∈ A, p ∉ Y → valAt p P = 0) : G ∣ P := by
  obtain ⟨v,hv⟩ := (family_range h (mulBy G d)
    (fun v => (totalDegree_mul _ _).trans ((Nat.add_le_add dg (deg_mem v)).trans le))
    (fun v p hp py => by
      change valAt p (G * v.val) = 0
      rw [map_mul,zero p hp py,zero_mul])).2 (mulBy_inj nz d)
      ((dim_space d).trans size.symm) P dP zP
  exact ⟨v.val,hv.symm⟩
theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
theorem linear_form {p : Curve} (hp : p.totalDegree ≤ 1) : ∃ u, p = form u := by
  let g : Equation →ₗ[ℝ] DSpace 1 :=
    { toFun := fun u => ⟨form u,(mem_restrictTotalDegree _ _ _).mpr (form_degree u)⟩
      map_add' := fun u v => Subtype.ext (by simp [form]; ring)
      map_smul' := fun a v => Subtype.ext (by simp [form,smul_eq_C_mul]; ring) }
  have inj : Function.Injective g := by
    intro u v e
    have q (z : Point) : valAt z (form u) = valAt z (form v) :=
      congrArg (fun w : DSpace 1 => valAt z w.val) e
    have a := q (0,0)
    have b := q (1,0)
    have d := q (0,1)
    simp [form,valAt] at a b d
    ext <;> linarith
  have dim : finrank ℝ Equation = finrank ℝ (DSpace 1) := by rw [dim_space]; simp
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  exact ⟨u,(congrArg Subtype.val hu).symm⟩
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
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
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
theorem cover_product (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u) {y : Point} (hy : y ∈ A) :
    (lp u (S y)).totalDegree ≤ 7 ∧ ∀ p ∈ A, valAt p (lp u (S y)) = 0 ↔ p ≠ y := by
  obtain ⟨n,lines,eq⟩ := cov y hy
  refine ⟨(partner_product fun t ht => (hu t (lines t ht)).1).le.trans n.le,fun p hp => ?_⟩
  rw [hu.zero lines hp,eq,mem_erase]
  exact ⟨And.left,fun e => ⟨e,hp⟩⟩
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
theorem two_cap {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (hl : IsLine A l)
    (small : l.card ≤ 2) : (users A S l).card ≤ 1 := by
  by_contra! two
  obtain ⟨W,sz,_,co⟩ := strong_users h S cov hl (by unfold BinaryGrowth.Excess; omega)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  have xa := (mem_filter.mp hx).1
  have ya := (mem_filter.mp hy).1
  have := common_factor_count xa ne (cov x xa) (cov y ya)
  have := card_le_card (subset_inter (co x hx) (co y hy))
  omega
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


/-!
# Projective bounds for exterior lines

Interpolation, growth and user counts are adapted from the public proof
of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Arrangement, face-count and rectangular rank
lemmas are adapted from @drdedge, lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The original degree-seven statement is by @thatoneguy006.
-/

section
/-!
# Bounds on additional rich lines in the four-family case

The face inequality and line arrangement lemmas are adapted from the
public proof by @drdedge in lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The degree-seven statement is by @thatoneguy006.
-/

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
noncomputable def traces (A : Finset Point) := A.powerset.filter (IsLine A)
noncomputable def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
end OMA.S_g_gasca_maeztu_7.XM
end

/-!
# Covers in a nearly complete pair of five-line families

Interpolation and rectangular rank arguments adapted from @drdedge,
lefttosolve2/open-math-agents PR #354602, Apache-2.0. This allows
different line sizes and coincident nodes in the original families.
-/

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
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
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
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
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
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

private def fives_lin {Z : Finset Point} (F G : Curve)
    (f : F.totalDegree ≤ 5) (g : G.totalDegree ≤ 5)
    (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
    (DSpace 2 × DSpace 2) →ₗ[ℝ] ↥(I Z 7) where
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

/-- The common nodes of two sets of five distinct lines cannot fill a whole
rectangle. The evaluation kernel would contain independent summands of
dimensions six and six. -/
theorem fives_bound {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : D.card = 5) (e : E.card = 5)
    (dl : ∀ l ∈ D, IsLine A l) (el : ∀ l ∈ E, IsLine A l)
    (se : Disjoint D E) : (D.biUnion id ∩ E.biUnion id).card ≤ 24 := by
  let Z := D.biUnion id ∩ E.biUnion id
  have za : Z ⊆ A := by
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    exact (dl l hl).sub xl
  obtain ⟨u,hu⟩ := eqs_exist A
  let F := lp u D
  let G := lp u E
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr fun l hl => form_ne_zero (hu l (dl l hl)).1
  have df : F.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := D) (fun t _ => form_degree (u t))).trans (by simp [d])
  have dg : G.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := E) (fun t _ => form_degree (u t))).trans (by simp [e])
  have fz (p) (hp : p ∈ Z) := (hu.zero dl (za hp)).mpr (mem_inter.mp hp).1
  have gz (p) (hp : p ∈ Z) := (hu.zero el (za hp)).mpr (mem_inter.mp hp).2
  let M := fives_lin F G df dg fz gz
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z : F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z : ↥(I Z 7) => z.val.val) eq
    have dv (l) (hl : l ∈ D) : form (u l) ∣ q.2.val := by
      have m : form (u l) ∣ F := dvd_prod_of_mem _ hl
      have n : form (u l) ∣ G*q.2.val := by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left m _)
      exact ((form_prime (hu l (dl l hl)).1).dvd_mul.mp n).resolve_left
        (fun g => disjoint_left.mp se hl (hu.dvd el (dl l hl) g))
    have a : q.2.val = 0 := by
      by_contra nz
      obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      obtain ⟨w,hw⟩ := dv l hl
      have p := (hu l (dl l hl)).1
      have r := (hu m (dl m hm)).1
      have nw : w ≠ 0 := fun n => nz (by rw [hw,n,mul_zero])
      have mg := dv m hm
      rw [hw] at mg
      obtain ⟨t,ht⟩ := ((form_prime r).dvd_mul.mp mg).resolve_left
        (fun ml => ne (hu.same (dl m hm) (dl l hl) ml).symm)
      have nt : t ≠ 0 := fun n => nw (by rw [ht,n,mul_zero])
      have rem : (D \ {l,m}).Nonempty := by
        apply card_pos.mp
        have := card_sdiff_add_card_inter D {l,m}
        have b0 := card_le_card (inter_subset_right (s₁ := D) (s₂ := {l,m}))
        rw [card_pair ne] at b0
        omega
      obtain ⟨k,hk⟩ := rem
      obtain ⟨kd,notin⟩ := mem_sdiff.mp hk
      simp only [mem_insert,mem_singleton,not_or] at notin
      have qk := dv k kd
      rw [hw,ht] at qk
      have pk := (hu k (dl k kd)).1
      have kt := ((form_prime pk).dvd_mul.mp qk).resolve_left
        (fun kl => notin.1 (hu.same (dl k kd) (dl l hl) kl))
      obtain ⟨z,hz⟩ := ((form_prime pk).dvd_mul.mp kt).resolve_left
        (fun km => notin.2 (hu.same (dl k kd) (dl m hm) km))
      have nz' : z ≠ 0 := fun n => nt (by rw [hz,n,mul_zero])
      have bd := (mem_restrictTotalDegree _ _ _).mp q.2.property
      rw [hw,totalDegree_mul_of_isDomain (form_ne_zero p) nw,form_deg p,ht,
        totalDegree_mul_of_isDomain (form_ne_zero r) nt,form_deg r,hz,
        totalDegree_mul_of_isDomain (form_ne_zero pk) nz',form_deg pk] at bd
      omega
    rw [a,mul_zero,add_zero] at z
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nf)) (Subtype.ext a)
  have big := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space] at big
  have sur : Function.Surjective (samples Z 7) := by
    intro g
    obtain ⟨q,hq⟩ := interpolation_onto h (fun p => if hp : p.val ∈ Z then g ⟨p.val,hp⟩ else 0)
    refine ⟨q,?_⟩
    ext p
    have m := congrFun hq ⟨p.val,za p.property⟩
    simpa only [samples,LinearMap.coe_mk,AddHom.coe_mk,dif_pos p.property] using m
  have r := LinearMap.finrank_range_add_finrank_ker (samples Z 7)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  change Z.card ≤ 24
  omega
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
lemma penalty_bound (r : ℕ) (le : r ≤ 7) : r*r + 3*r ≤ 14 + penalty r := by
  interval_cases r <;> decide
variable {β : Type*} (X : Finset β) (r : β → ℕ)
def number (i : ℕ) := (X.filter (fun x => r x = i)).card
lemma sum_indicator (i : ℕ) :
    (∑ x ∈ X, indicator i (r x)) = number X r i := by
  simp [indicator,number]
lemma sum_penalty :
    (∑ x ∈ X, penalty (r x)) = 4*number X r 3 + 14*number X r 4 + 26*number X r 5 +
       40*number X r 6 + 56*number X r 7 := by
  simp only [penalty,sum_add_distrib,← mul_sum,sum_indicator]
lemma second_moment {t : ℕ} (size : X.card = 36) (total : ∑ x ∈ X, r x = 6*t) :
    t*t ≤ ∑ x ∈ X, r x*r x := by
  have h : ∀ x ∈ X, 12*t*r x ≤ 36*(r x*r x) + t*t := by
    intro x _
    have hx : (12:ℤ)*t*r x ≤ 36*((r x : ℤ)*r x) + (t : ℤ)*t := by
      nlinarith only [sq_nonneg ((6:ℤ)*(r x)-t)]
    exact_mod_cast hx
  have le := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,total] at le
  nlinarith only [le]
end XMGascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
def valency (L : Finset (Finset Point)) (x : Point) : ℕ :=
  (L.filter fun l => x ∈ l).card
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
def FaceInequality : Prop :=
  ∀ L : Finset Vec, Arrangement L →
    (7 : ℤ) ≤ ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ))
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
lemma mem_K {l x : Vec} : x ∈ K l ↔ l ⬝ᵥ x = 0 := Iff.rfl
abbrev cr (l m : Vec) : Vec := crossProduct l m
lemma cr_ne {l m : Vec} (h : LinearIndependent ℝ ![l, m]) : cr l m ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m : Vec) : l ⬝ᵥ cr l m = 0 := by
  simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]; ring
lemma right_cr (l m : Vec) : m ⬝ᵥ cr l m = 0 := dot_cross_self l m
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
lemma solve {l m : Vec} (h : LinearIndependent ℝ ![l, m]) (a b : ℝ) :
    ∃ v : Vec, l ⬝ᵥ v = a ∧ m ⬝ᵥ v = b := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m) + b • cr (cr l m) l), ?_, ?_⟩ <;>
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ w]
    simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
lemma same {l m x y : Vec} (h : LinearIndependent ℝ ![l, m]) (hx : x ≠ 0)
    (lx : l ⬝ᵥ x = 0) (mx : m ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (my : m ⬝ᵥ y = 0) :
    ∃ c : ℝ, y = c • x := by
  obtain ⟨a, rfl⟩ := para h lx mx
  obtain ⟨b, rfl⟩ := para h ly my
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩
lemma nudge (L : Finset Vec) (p v : Vec) :
    ∃ e : ℝ, 0 < e ∧ ∀ l ∈ L, ∀ s : ℝ, 0 < s * (l ⬝ᵥ p) → 0 < s * (l ⬝ᵥ (p + e • v)) := by
  have h : ∀ l ∈ L, ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p ≠ 0 → 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by
    intro l _
    by_cases z : l ⬝ᵥ p = 0
    · simp [z]
    have c : Continuous fun e : ℝ => (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by fun_prop
    have t := (c.tendsto 0).eventually (lt_mem_nhds (a := (0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _ => q
  obtain ⟨e, he, pos⟩ := (((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e, pos, fun l hl s hs => ?_⟩
  have z : l ⬝ᵥ p ≠ 0 := by rintro z; simp [z] at hs
  have q := mul_pos hs (he l hl z)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have sq : 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p) := mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C : Finset Vec) (l : Vec) : ℝ := if l ∈ C then 1 else -1
lemma sg_congr {C D : Finset Vec} {l : Vec} (h : l ∈ C ↔ l ∈ D) : sg C l = sg D l := by
  simp [sg, h]
lemma sg_mem {C : Finset Vec} {l : Vec} (h : l ∈ C) : sg C l = 1 := if_pos h
lemma sg_not {C : Finset Vec} {l : Vec} (h : l ∉ C) : sg C l = -1 := if_neg h
lemma sg_or (C : Finset Vec) (l : Vec) : sg C l = 1 ∨ sg C l = -1 := by
  unfold sg; split <;> simp
noncomputable def topes (L : Finset Vec) (U : Submodule ℝ Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun C => ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
lemma mem_topes {L : Finset Vec} {U : Submodule ℝ Vec} {C : Finset Vec} :
    C ∈ topes L U ↔ C ⊆ L ∧ ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [topes]
theorem topes_insert {L : Finset Vec} {U : Submodule ℝ Vec} {m : Vec} (hm : m ∉ L)
    (hU : ∃ v ∈ U, m ⬝ᵥ v ≠ 0) :
    (topes (insert m L) U).card = (topes L U).card + (topes L (U ⊓ K m)).card := by
  let A : ℝ → Finset (Finset Vec) := fun s => L.powerset.filter fun C =>
    ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
  have memA (s C) : C ∈ A s ↔ C ⊆ L ∧ ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧
      ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by simp [A]
  have ne {l} (hl : l ∈ L) : l ≠ m := fun e => hm (e ▸ hl)
  have h1 : topes (insert m L) U = (A 1).image (insert m) ∪ A (-1) := by
    ext C
    simp only [mem_topes, mem_union, mem_image, memA, forall_mem_insert]
    constructor
    · rintro ⟨sub, x, hx, h0, h⟩
      by_cases c : m ∈ C
      · refine Or.inl ⟨C.erase m, ⟨by rwa [← subset_insert_iff], x, hx, ?_, fun l hl => ?_⟩,
          insert_erase c⟩
        · rwa [sg_mem c] at h0
        · rw [sg_congr (D := C) (by simp [ne hl])]; exact h l hl
      · exact Or.inr ⟨(subset_insert_iff_of_notMem c).1 sub, x, hx, by rwa [sg_not c] at h0, h⟩
    · rintro (⟨D, ⟨sub, x, hx, h0, h⟩, rfl⟩ | ⟨sub, x, hx, h0, h⟩)
      · refine ⟨insert_subset_insert _ sub, x, hx, by rwa [sg_mem (mem_insert_self _ _)],
          fun l hl => ?_⟩
        rw [sg_congr (D := D) (by simp [ne hl])]; exact h l hl
      · exact ⟨sub.trans (subset_insert _ _), x, hx, by rwa [sg_not fun c => hm (sub c)], h⟩
  have dis : Disjoint ((A 1).image (insert m)) (A (-1)) := by
    rw [disjoint_left]
    rintro _ h c
    obtain ⟨D, _, rfl⟩ := mem_image.1 h
    exact hm (((memA _ _).1 c).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert m) (A 1 : Set (Finset Vec)) := by
    intro C hC D hD e
    have c : m ∉ C := fun h => hm (((memA _ _).1 hC).1 h)
    have d : m ∉ D := fun h => hm (((memA _ _).1 hD).1 h)
    rw [← erase_insert c, ← erase_insert d]
    exact congrArg (fun S => S.erase m) e
  have h2 : A 1 ∪ A (-1) = topes L U := by
    ext C
    simp only [mem_topes, mem_union, memA]
    constructor
    · rintro (⟨s, x, hx, _, h⟩ | ⟨s, x, hx, _, h⟩) <;> exact ⟨s, x, hx, h⟩
    · rintro ⟨s, x, hx, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      obtain ⟨e, pos, he⟩ := nudge (insert m L) x v
      have z : m ⬝ᵥ (x + e • v) ≠ 0 ∨ m ⬝ᵥ x ≠ 0 := by
        by_contra n
        push Not at n
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, n.2, zero_add] at n
        exact mul_ne_zero pos.ne' mv n.1
      obtain ⟨y, hy, my, k⟩ : ∃ y ∈ U, m ⬝ᵥ y ≠ 0 ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        rcases z with z | z
        · exact ⟨_, U.add_mem hx (U.smul_mem e hv), z,
            fun l hl => he l (mem_insert_of_mem hl) _ (h l hl)⟩
        · exact ⟨x, hx, z, h⟩
      rcases lt_or_gt_of_ne my with q | q
      · exact Or.inr ⟨s, y, hy, by linarith, k⟩
      · exact Or.inl ⟨s, y, hy, by linarith, k⟩
  have h3 : A 1 ∩ A (-1) = topes L (U ⊓ K m) := by
    ext C
    simp only [mem_topes, mem_inter, memA, Submodule.mem_inf, mem_K]
    constructor
    · rintro ⟨⟨s, x, hx, mx, h⟩, _, y, hy, my, k⟩
      refine ⟨s, (-(m ⬝ᵥ y)) • x + (m ⬝ᵥ x) • y,
        ⟨U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy), ?_⟩, fun l hl => ?_⟩
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have := h l hl; have := k l hl
        have a := mul_pos (by linarith : 0 < -(m ⬝ᵥ y)) (h l hl)
        have b := mul_pos (by linarith : 0 < m ⬝ᵥ x) (k l hl)
        linarith
    · rintro ⟨s, x, ⟨hx, mx⟩, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      have go (t : ℝ) (ht : t ≠ 0) : ∃ y ∈ U, 0 < t * (m ⬝ᵥ y) ∧
          ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        obtain ⟨e, pos, he⟩ := nudge L x ((t * (m ⬝ᵥ v)) • v)
        refine ⟨_, U.add_mem hx (U.smul_mem e (U.smul_mem _ hv)), ?_, fun l hl => he l hl _ (h l hl)⟩
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, mx, zero_add]
        have : 0 < e * ((t * (m ⬝ᵥ v)) * (t * (m ⬝ᵥ v))) :=
          mul_pos pos (mul_self_pos.2 (mul_ne_zero ht mv))
        linarith
      exact ⟨⟨s, go 1 (by norm_num)⟩, s, go (-1) (by norm_num)⟩
  rw [h1, card_union_of_disjoint dis, card_image_of_injOn inj, ← h2, ← h3,
    card_union_add_card_inter]
lemma mem_pencil {L : Finset Vec} {x k : Vec} : k ∈ pencil L x ↔ k ∈ L ∧ k ⬝ᵥ x = 0 := by
  simp [pencil]
noncomputable def pts (L : Finset Vec) (U : Submodule ℝ Vec) (c : ℕ) : Finset (Finset Vec) :=
  L.powerset.filter fun S => c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x
lemma mem_pts {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {S : Finset Vec} :
    S ∈ pts L U c ↔ c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x := by
  simp only [pts, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, x, _, _, rfl⟩
  exact filter_subset _ _
lemma vertices_eq (L : Finset Vec) : vertices L = pts L ⊤ 2 := by
  ext S; simp [vertices, pts]
lemma mem_vertices {L S : Finset Vec} :
    S ∈ vertices L ↔ 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x := by
  simp [vertices_eq, mem_pts]
lemma pencil_erase {L : Finset Vec} {m : Vec} (hm : m ∉ L) (x : Vec) :
    (pencil (insert m L) x).erase m = pencil L x := by
  ext k
  simp only [mem_erase, mem_pencil, mem_insert]
  constructor
  · rintro ⟨n, h | h, z⟩
    · exact absurd h n
    · exact ⟨h, z⟩
  · rintro ⟨h, z⟩
    exact ⟨fun e => hm (e ▸ h), Or.inr h, z⟩
lemma pencil_eq {l k x y : Vec} (h : LinearIndependent ℝ ![l, k]) (hx : x ≠ 0) (hy : y ≠ 0)
    (lx : l ⬝ᵥ x = 0) (kx : k ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (ky : k ⬝ᵥ y = 0) (M : Finset Vec) :
    pencil M x = pencil M y := by
  obtain ⟨c, rfl⟩ := same h hx lx kx ly ky
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  ext j; simp [mem_pencil, hc]
theorem pts_insert {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {m : Vec} (hm : m ∉ L)
    (rigid : ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → pencil L x = pencil L y →
      c ≤ (pencil L x).card → pencil (insert m L) x = pencil (insert m L) y)
    (f : Finset Vec → ℕ) :
    ∑ S ∈ (pts (insert m L) U c).filter (fun S => c ≤ (S.erase m).card), f (S.erase m) =
      ∑ S ∈ pts L U c, f S := by
  refine sum_nbij (fun S => S.erase m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S h
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    exact mem_pts.2 ⟨n, x, hx, z, pencil_erase hm x⟩
  · intro S h T k e
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨k, _⟩ := mem_filter.1 k
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    obtain ⟨_, y, hy, w, rfl⟩ := mem_pts.1 k
    simp only [pencil_erase hm] at e n
    exact rigid x hx y hy z w e n
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    refine ⟨pencil (insert m L) x, ?_, pencil_erase hm x⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pts, pencil_erase hm]
    exact ⟨⟨n.trans ((pencil_erase hm x) ▸ card_erase_le), x, hx, z, rfl⟩, n⟩
lemma topes_empty (U : Submodule ℝ Vec) : (topes ∅ U).card = 1 := by
  have : topes ∅ U = {∅} := by
    ext C; simp only [mem_topes, subset_empty, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, 0, U.zero_mem, by simp⟩⟩
  rw [this, card_singleton]
lemma topes_single {U : Submodule ℝ Vec} {k : Vec} (h : ∃ v ∈ U, k ⬝ᵥ v ≠ 0) :
    (topes {k} U).card = 2 := by
  have := topes_insert (notMem_empty k) h
  rwa [topes_empty, topes_empty] at this
lemma topes_point {L : Finset Vec} (ne : L.Nonempty) {l m : Vec}
    (h : LinearIndependent ℝ ![l, m]) (off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0) :
    (topes L (K l ⊓ K m)).card = 2 := by
  have e : topes L (K l ⊓ K m) =
      {L.filter fun k => 0 < k ⬝ᵥ cr l m, L.filter fun k => k ⬝ᵥ cr l m < 0} := by
    ext C
    simp only [mem_topes, Submodule.mem_inf, mem_K, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, x, ⟨hl, hm⟩, hx⟩
      obtain ⟨c, rfl⟩ := para h hl hm
      simp only [dotProduct_smul, smul_eq_mul] at hx
      have c0 : c ≠ 0 := by
        obtain ⟨k, hk⟩ := ne
        rintro rfl; simpa using hx k hk
      rcases lt_or_gt_of_ne c0 with q | q
      · right
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
      · left
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
    · rintro (rfl | rfl)
      · refine ⟨filter_subset _ _, cr l m, ⟨left_cr l m, right_cr l m⟩, fun k hk => ?_⟩
        by_cases p : 0 < k ⬝ᵥ cr l m
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk); linarith
      · refine ⟨filter_subset _ _, -cr l m, ⟨by simp, by simp⟩, fun k hk => ?_⟩
        rw [dotProduct_neg]
        by_cases p : k ⬝ᵥ cr l m < 0
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk).symm; linarith
  rw [e, card_pair]
  obtain ⟨k, hk⟩ := ne
  intro q
  have := congrArg (k ∈ ·) q
  simp only [mem_filter, hk, true_and, eq_iff_iff] at this
  rcases lt_or_gt_of_ne (off k hk) with r | r
  · linarith [this.2 r]
  · linarith [this.1 r]
theorem line_topes {l : Vec} {L : Finset Vec} (ne : L.Nonempty) (hl : l ∉ L)
    (good : Good (insert l L)) : (topes L (K l)).card = 2 * (pts L (K l) 1).card := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have ind : LinearIndependent ℝ ![l, k] := good.2 l (by simp) k (by simp) (by simpa using hl)
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_single ⟨v, a, by rw [b]; norm_num⟩]
    have : pts {k} (K l) 1 = {{k}} := by
      ext S
      rw [mem_pts, mem_singleton]
      constructor
      · rintro ⟨n, x, _, _, rfl⟩
        exact (subset_singleton_iff.1 (filter_subset _ _)).resolve_left
          (card_pos.1 n).ne_empty
      · rintro rfl
        refine ⟨by simp, cr l k, left_cr l k, cr_ne ind, ?_⟩
        ext j; simp only [mem_pencil, mem_singleton]
        exact ⟨fun h => ⟨h, h ▸ right_cr l j⟩, fun h => h.1⟩
    rw [this]; rfl
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have lm : l ≠ m := fun e => hl (by simp [e])
    have hl' : l ∉ L := fun e => hl (mem_insert_of_mem e)
    have ind : LinearIndependent ℝ ![l, m] := good.2 l (by simp) m (by simp) lm
    have good' : Good (insert l L) := good.mono (insert_subset_insert _ (subset_insert _ _))
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_insert hm ⟨v, a, by rw [b]; norm_num⟩, ih hl' good']
    have E := pts_insert (U := K l) (c := 1) hm (by
      intro x hx y hy x0 y0 e n
      obtain ⟨k, hk⟩ := card_pos.1 n
      have hk' := e ▸ hk
      rw [mem_pencil] at hk hk'
      exact pencil_eq (good'.2 l (by simp) k (by simp [hk.1]) (fun e => hl' (e ▸ hk.1)))
        x0 y0 hx hk.2 hy hk'.2 _) (fun _ => 1)
    rw [← card_eq_sum_ones, ← card_eq_sum_ones] at E
    rw [← E, ← card_filter_add_card_filter_not (s := pts (insert m L) (K l) 1)
      (fun S => 1 ≤ (S.erase m).card), mul_add]
    congr 1
    by_cases off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0
    · rw [topes_point ne ind off]
      have : (pts (insert m L) (K l) 1).filter (fun S => ¬ 1 ≤ (S.erase m).card) = {{m}} := by
        ext S
        rw [mem_filter, mem_singleton, mem_pts]
        constructor
        · rintro ⟨⟨n, _⟩, q⟩
          have : S.erase m = ∅ := by rw [← card_eq_zero]; omega
          exact ((erase_eq_empty_iff _ _).1 this).resolve_left (card_pos.1 n).ne_empty
        · rintro rfl
          refine ⟨⟨by simp, cr l m, left_cr l m, cr_ne ind, ?_⟩, by simp⟩
          ext j
          simp only [mem_pencil, mem_singleton, mem_insert]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, right_cr l j⟩
          · rintro ⟨h | h, z⟩
            · exact h
            · exact absurd z (off j h)
      rw [this]; rfl
    · push Not at off
      obtain ⟨k, hk, z⟩ := off
      rw [card_eq_zero.2, card_eq_zero.2]
      · rw [filter_eq_empty_iff]
        intro S hS q
        obtain ⟨n, x, hx, x0, rfl⟩ := mem_pts.1 hS
        rw [pencil_erase hm] at q
        have none : pencil L x = ∅ := by rw [← card_eq_zero]; omega
        obtain ⟨j, hj⟩ := card_pos.1 n
        rw [mem_pencil, mem_insert] at hj
        rcases hj with ⟨rfl | hj, jx⟩
        · obtain ⟨c, rfl⟩ := para ind hx jx
          have : k ∈ pencil L (c • cr l j) := mem_pencil.2 ⟨hk, by rw [dotProduct_smul, z, smul_zero]⟩
          rw [none] at this; exact notMem_empty _ this
        · have := mem_pencil.2 ⟨hj, jx⟩
          rw [none] at this; exact notMem_empty _ this
      · rw [eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨_, x, ⟨hx, mx⟩, h⟩ := mem_topes.1 hC
        obtain ⟨c, rfl⟩ := para ind hx mx
        have := h k hk
        rw [dotProduct_smul, z] at this
        simp at this
lemma line_pts {l : Vec} {L : Finset Vec} (hl : l ∉ L) :
    ((vertices (insert l L)).filter (l ∈ ·)).card = (pts L (K l) 1).card := by
  refine card_nbij (fun S => S.erase l) ?_ ?_ ?_
  · intro S h
    obtain ⟨h, m⟩ := mem_filter.1 h
    obtain ⟨n, x, z, rfl⟩ := mem_vertices.1 h
    refine mem_pts.2 ⟨?_, x, (mem_pencil.1 m).2, z, pencil_erase hl x⟩
    rw [card_erase_of_mem m]; omega
  · intro S h T k e
    rw [← insert_erase (mem_filter.1 h).2, ← insert_erase (mem_filter.1 k).2]
    exact congrArg (insert l) e
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    have m : l ∈ pencil (insert l L) x := mem_pencil.2 ⟨mem_insert_self _ _, hx⟩
    refine ⟨pencil (insert l L) x, mem_filter.2 ⟨mem_vertices.2 ⟨?_, x, z, rfl⟩, m⟩,
      pencil_erase hl x⟩
    rw [← pencil_erase hl, card_erase_of_mem m] at n; omega
theorem euler {L : Finset Vec} (ne : L.Nonempty) (good : Good L) :
    (topes L ⊤).card = 2 + 2 * ∑ S ∈ vertices L, (S.card - 1) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have k0 := good.1 k (by simp)
    rw [topes_single ⟨k, Submodule.mem_top, sq_pos k0⟩, sum_eq_zero]
    · rfl
    intro S hS
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 hS
    have := card_le_card (filter_subset (fun l : Vec => l ⬝ᵥ x = 0) {k})
    rw [card_singleton] at this
    change 2 ≤ (filter (fun l : Vec => l ⬝ᵥ x = 0) {k}).card at n
    omega
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have good' := good.mono (subset_insert m L)
    rw [topes_insert hm ⟨m, Submodule.mem_top, sq_pos (good.1 m (by simp))⟩, ih good', top_inf_eq,
      line_topes ne hm good, ← line_pts hm]
    have E := pts_insert (U := ⊤) (c := 2) hm (by
      intro x _ y _ x0 y0 e n
      obtain ⟨j, hj, k, hk, jk⟩ := one_lt_card.1 n
      have hj' := e ▸ hj
      have hk' := e ▸ hk
      rw [mem_pencil] at hj hk hj' hk'
      exact pencil_eq (good'.2 j hj.1 k hk.1 jk) x0 y0 hj.2 hk.2 hj'.2 hk'.2 _)
      (fun S => S.card - 1)
    rw [← vertices_eq, ← vertices_eq, sum_filter] at E
    rw [← E, card_filter, add_assoc, ← mul_add, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun S hS => ?_
    have n := (mem_vertices.1 hS).1
    by_cases h : m ∈ S
    · rw [card_erase_of_mem h, if_pos h]; split <;> omega
    · rw [erase_eq_of_notMem h, if_neg h, if_pos n]; rfl
noncomputable def fl (C : Finset Vec) (l : Vec) : Finset Vec := symmDiff C {l}
lemma mem_fl {C : Finset Vec} {l k : Vec} : k ∈ fl C l ↔ (k ∈ C ∧ k ≠ l) ∨ (k = l ∧ k ∉ C) := by
  simp [fl, mem_symmDiff]
lemma fl_fl (C : Finset Vec) (l : Vec) : fl (fl C l) l = C := by
  simp [fl]
lemma sg_fl (C : Finset Vec) (l : Vec) : sg (fl C l) l = -sg C l := by
  by_cases h : l ∈ C <;> simp [sg, mem_fl, h]
lemma sg_fl_ne (C : Finset Vec) {l k : Vec} (h : k ≠ l) : sg (fl C l) k = sg C k :=
  sg_congr (by simp [mem_fl, h])
lemma sg_sq (C : Finset Vec) (l : Vec) : sg C l * sg C l = 1 := by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C : Finset Vec} {l : Vec} (h : C ⊆ L) (hl : l ∈ L) : fl C l ⊆ L := by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L : Finset Vec) : Finset (Finset Vec) := topes L ⊤
lemma mem_T {L C : Finset Vec} : C ∈ T L ↔ C ⊆ L ∧ ∃ x : Vec, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [T, mem_topes]
noncomputable def walls (L C : Finset Vec) : Finset Vec := L.filter fun l => fl C l ∈ T L
lemma mem_walls {L C : Finset Vec} {l : Vec} : l ∈ walls L C ↔ l ∈ L ∧ fl C l ∈ T L := by
  simp [walls]
theorem walls_suffice {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {z : Vec}
    (hz : ∀ l ∈ walls L C, 0 < sg C l * (l ⬝ᵥ z)) : ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ z) := by
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  let P : Finset (Finset Vec) := L.powerset.filter fun W =>
    ∀ y : Vec, (∀ l ∈ W, 0 < sg C l * (l ⬝ᵥ y)) → ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y)
  obtain ⟨W, hW, min⟩ := P.exists_min_image card ⟨L, by simp [P]⟩
  obtain ⟨WL, suff⟩ := mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn => hz n (mem_walls.2 ⟨WL hn, ?_⟩)
  have bad : W.erase n ∉ P := fun h => by
    have := min _ h
    rw [card_erase_of_mem hn] at this
    have := card_pos.2 ⟨n, hn⟩
    omega
  simp only [P, mem_filter, mem_powerset, (erase_subset n W).trans WL, true_and, not_forall] at bad
  obtain ⟨y, hy, k, hk, nk⟩ := bad
  have ny : sg C n * (n ⬝ᵥ y) ≤ 0 := by
    by_contra q
    refine nk (suff y (fun l hl => ?_) k hk)
    by_cases e : l = n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e, hl⟩)
  have nx := hx n (WL hn)
  have ns := sg_sq C n
  set p : Vec := (-(sg C n * (n ⬝ᵥ y))) • x + (sg C n * (n ⬝ᵥ x)) • y with hp
  have np : n ⬝ᵥ p = 0 := by
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have wp : ∀ l ∈ W, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have a := mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b := mul_pos nx (hy l (mem_erase.2 ⟨e, hl⟩))
    linarith
  have lp : ∀ l ∈ L, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    by_contra q
    obtain ⟨v, v1, v2⟩ := solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t, pos, ht⟩ := nudge W p v
    have := suff (p + t • v) (fun j hj => ?_) l hl
    · rw [dotProduct_add, dotProduct_smul, v2, smul_eq_mul] at this
      have := sg_sq C l
      nlinarith
    · by_cases e : j = n
      · subst e
        rw [dotProduct_add, dotProduct_smul, v1, np, smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t, pos, ht⟩ := nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn), p + t • (-x), fun l hl => ?_⟩
  by_cases e : l = n
  · subst e
    rw [sg_fl, dotProduct_add, dotProduct_smul, dotProduct_neg, np, smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)
lemma common_zero {B : Finset Vec} (h : B.card ≤ 2) : ∃ u : Vec, u ≠ 0 ∧ ∀ b ∈ B, b ⬝ᵥ u = 0 := by
  let f : Vec →ₗ[ℝ] (B → ℝ) := (Matrix.of fun b : B => (b : Vec)).mulVecLin
  have : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨u, u0, fun b hb => congrFun (LinearMap.mem_ker.1 hu) ⟨b, hb⟩⟩
lemma _root_.XMGascaArr.Arrangement.good {L : Finset Vec} (h : Arrangement L) : Good L := ⟨h.ne_zero, h.distinct⟩
theorem blocked {L C A B : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L)
    (cA : A.card ≤ 2) (cB : B.card ≤ 2) (hW : ∀ l ∈ walls L C, l ∈ A ∨ l ∈ B)
    (hA : ∀ a ∈ A, a ∈ walls L C ∧ ∀ l ∈ walls L (fl C a), l = a ∨ l ∈ B) : False := by
  have good := arr.good
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  obtain ⟨u, u0, hu⟩ := common_zero cB
  have conc : ∀ k ∈ L, k ∉ A → k ⬝ᵥ u = 0 := by
    intro k hk kA
    by_contra ku
    obtain ⟨t, pos, ht⟩ := nudge L ((-(sg C k * (k ⬝ᵥ u))) • u) x
    set z := (-(sg C k * (k ⬝ᵥ u))) • u + t • x with hz
    have kz : 0 < -sg C k * (k ⬝ᵥ z) := by
      refine ht k hk _ ?_
      rw [dotProduct_smul, smul_eq_mul]
      nlinarith [sg_sq C k, mul_self_pos.2 ku]
    have van : ∀ l ∈ L, l ⬝ᵥ u = 0 → 0 < sg C l * (l ⬝ᵥ z) := by
      intro l hl e
      rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, e, smul_zero, zero_add, smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz : ∀ l ∈ L, l ⬝ᵥ z ≠ 0 := by
      intro l hl e
      by_cases q : l ⬝ᵥ u = 0
      · have := van l hl q; simp [e] at this
      · have := ht l hl (l ⬝ᵥ ((-(sg C k * (k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul, smul_eq_mul]
          have : sg C k ≠ 0 := fun h => by have := sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all : ∀ a ∈ A, 0 < sg C a * (a ⬝ᵥ z)
    · have := walls_suffice good hC (z := z) (fun l hl => (hW l hl).elim (all l)
        fun b => van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a, ha, na⟩ := all
      obtain ⟨wa, h⟩ := hA a ha
      obtain ⟨aL, aT⟩ := mem_walls.1 wa
      have na' : 0 < sg (fl C a) a * (a ⬝ᵥ z) := by
        rw [sg_fl]
        have : sg C a * (a ⬝ᵥ z) ≠ 0 := mul_ne_zero
          (fun h => by have := sg_sq C a; simp [h] at this) (nz a aL)
        have := lt_of_le_of_ne na this
        linarith
      have := walls_suffice good aT (z := z) (fun l hl => ?_) k hk
      · rw [sg_fl_ne C (fun e : k = a => kA (e.symm ▸ ha))] at this; linarith
      · by_cases e : l = a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m, hm, mA⟩ : ∃ m ∈ L, m ∈ A → L ⊆ A := by
    by_cases h : L ⊆ A
    · obtain ⟨m, hm⟩ := arr.nonempty; exact ⟨m, hm, fun _ => h⟩
    · obtain ⟨m, hm, n⟩ := not_subset.1 h; exact ⟨m, hm, fun q => absurd q n⟩
  have cover : (vertices L).filter (m ∈ ·) ⊆
      insert (pencil L u) (A.image fun k => pencil L (cr m k)) := by
    intro S hS
    obtain ⟨hS, mS⟩ := mem_filter.1 hS
    obtain ⟨n, y, y0, rfl⟩ := mem_vertices.1 hS
    obtain ⟨k, kS, km⟩ := exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind := good.2 m hm k kS.1 km.symm
    by_cases kA : k ∈ A
    · exact mem_insert_of_mem (mem_image.2 ⟨k, kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h => kA (mA h kS.1)) (conc k kS.1 kA) _
  have := arr.four m hm
  have := card_le_card cover
  have := card_insert_le (pencil L u) (A.image fun k => pencil L (cr m k))
  have := card_image_le (s := A) (f := fun k => pencil L (cr m k))
  omega
noncomputable def dbl (L C : Finset Vec) : Finset (Finset Vec) :=
  (vertices L).filter fun S => S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)
lemma mem_dbl {L C S : Finset Vec} : S ∈ dbl L C ↔ S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x) := by
  simp only [dbl, mem_filter, mem_vertices, and_iff_right_iff_imp]
  rintro ⟨h, x, x0, e, _⟩
  exact ⟨h.ge, x, x0, e⟩
lemma dbl_tope {L C S : Finset Vec} (good : Good L) (sub : C ⊆ L) (h : S ∈ dbl L C) : C ∈ T L := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  obtain ⟨l, m, lm, e⟩ := card_eq_two.1 c
  have hl : l ∈ pencil L x := by simp [e]
  have hm : m ∈ pencil L x := by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v, v1, v2⟩ := solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t, pos, ht⟩ := nudge L x v
  refine mem_T.2 ⟨sub, x + t • v, fun k hk => ?_⟩
  by_cases z : k ⬝ᵥ x = 0
  · have : k ∈ ({l, m} : Finset Vec) := e ▸ mem_pencil.2 ⟨hk, z⟩
    rw [mem_insert, mem_singleton] at this
    rw [dotProduct_add, dotProduct_smul, z, smul_eq_mul]
    have := sg_sq C k
    rcases this with _
    rcases ‹k = l ∨ k = m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have := sg_sq C k; simp [h] at this
lemma dbl_fl {L C S : Finset Vec} {l : Vec} (h : S ∈ dbl L C) (hl : l ∈ S) : S ∈ dbl L (fl C l) := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  refine mem_dbl.2 ⟨c, x, x0, rfl, fun k hk => ?_⟩
  by_cases e : k = l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S : Finset Vec} (h : S ∈ dbl L C) : S ⊆ L := by
  obtain ⟨_, x, _, rfl, _⟩ := mem_dbl.1 h
  exact filter_subset _ _
lemma dbl_walls {L C S : Finset Vec} (good : Good L) (hC : C ∈ T L) (h : S ∈ dbl L C) :
    S ⊆ walls L C := fun _ hl => mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C : Finset Vec) (l : Vec) : ℕ := ((dbl L C).filter (l ∈ ·)).card
lemma deg_fl (L C : Finset Vec) (l : Vec) : deg L (fl C l) l = deg L C l := by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter, and_congr_left_iff]
  exact fun hl => ⟨fun h => fl_fl C l ▸ dbl_fl h hl, fun h => dbl_fl h hl⟩
lemma dep {l x y z : Vec} (l0 : l ≠ 0) (hx : l ⬝ᵥ x = 0) (hy : l ⬝ᵥ y = 0) (hz : l ⬝ᵥ z = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ m : Vec,
      a * (m ⬝ᵥ x) + b * (m ⬝ᵥ y) + c * (m ⬝ᵥ z) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x, y, z]
  have d : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨l, l0, by
    ext i; fin_cases i <;> simpa [M, Matrix.mulVec, dotProduct_comm] using by assumption⟩
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0, v 1, v 2, ?_, fun m => ?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i := congrFun hv i
    simp only [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2
lemma deg_le {L : Finset Vec} (good : Good L) (C : Finset Vec) {l : Vec} (hl : l ∈ L) :
    deg L C l ≤ 2 := by
  by_contra n
  obtain ⟨S₁, h₁, S₂, h₂, S₃, h₃, n₁₂, n₁₃, n₂₃⟩ := two_lt_card.1 (not_le.1 n)
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ (m x : Vec), m ∈ L ∧ l ⬝ᵥ x = 0 ∧ m ⬝ᵥ x = 0 ∧
      (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)) ∧ S = pencil L x ∧ S = {l, m} := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1 (by rw [card_erase_of_mem lS, c] : ((pencil L x).erase l).card = 1)
    have mS := mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m, x, mS.1, (mem_pencil.1 lS).2, mS.2, w, rfl, by rw [← hm, insert_erase lS]⟩
  obtain ⟨a, x, aL, lx, ax, wx, ex, e₁⟩ := get _ h₁
  obtain ⟨b, y, bL, ly, hby, wy, ey, e₂⟩ := get _ h₂
  obtain ⟨c, z, cL, lz, cz, wz, ez, e₃⟩ := get _ h₃
  have str : ∀ {S R : Finset Vec} {m w : Vec}, S ≠ R → S = {l, m} → R.card = 2 → S.card = 2 →
      l ∈ R → R = pencil L w → m ∈ L → (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ w)) →
      0 < sg C m * (m ⬝ᵥ w) := by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q => ne ?_))
    · intro h; have := sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e, insert_subset_iff, singleton_subset_iff]
      exact ⟨lR, eR ▸ mem_pencil.2 ⟨mL, q⟩⟩
  have c₁ := (mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂ := (mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃ := (mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁ := (mem_filter.1 h₁).2
  have l₂ := (mem_filter.1 h₂).2
  have l₃ := (mem_filter.1 h₃).2
  have ay := str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az := str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx := str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz := str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx := str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy := str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p, q, r, nz, rel⟩ := dep (good.1 l hl) lx ly lz
  have ra : q * (sg C a * (a ⬝ᵥ y)) + r * (sg C a * (a ⬝ᵥ z)) = 0 := by
    linear_combination sg C a * rel a - sg C a * p * ax
  have rb : p * (sg C b * (b ⬝ᵥ x)) + r * (sg C b * (b ⬝ᵥ z)) = 0 := by
    linear_combination sg C b * rel b - sg C b * q * hby
  have rc : p * (sg C c * (c ⬝ᵥ x)) + q * (sg C c * (c ⬝ᵥ y)) = 0 := by
    linear_combination sg C c * rel c - sg C c * r * cz
  have two : ∀ {s t u v : ℝ}, 0 < u → 0 < v → s * u + t * v = 0 →
      (0 < s → t < 0) ∧ (s < 0 → 0 < t) ∧ (s = 0 → t = 0) := by
    intro s t u v hu hv h
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · by_contra n; nlinarith [mul_pos hs hu, mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu, mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A := two ay az ra
  have B := two bx bz rb
  have D := two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h, A.1 (D.2.1 h)]
  · simp [h, D.2.2 h, B.2.2 h] at nz
  · linarith [B.1 h, A.2.1 (D.1 h)]
lemma eight {L S : Finset Vec} (arr : Arrangement L) (hS : S ∈ vertices L) (c : S.card = 2) :
    8 ≤ ((T L).filter (S ∈ dbl L ·)).card := by
  have good := arr.good
  obtain ⟨_, x, x0, e⟩ := mem_vertices.1 hS
  obtain ⟨k, kL, kx⟩ : ∃ k ∈ L, k ⬝ᵥ x ≠ 0 := by
    by_contra n
    push Not at n
    have eq : S = L := by rw [e]; exact filter_true_of_mem n
    obtain ⟨l, hl⟩ := arr.nonempty
    have h : (vertices L).filter (l ∈ ·) ⊆ {S} := by
      intro R hR
      obtain ⟨n, y, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hR).1
      rw [mem_singleton]
      exact eq_of_subset_of_card_le (eq ▸ filter_subset _ _) (by omega)
    have := card_le_card h
    have := arr.four l hl
    simp at *; omega
  let F : Vec → Finset (Finset Vec) := fun y =>
    S.powerset.image fun R => (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
  have hF : ∀ y : Vec, y ≠ 0 → S = pencil L y →
      (F y).card = 4 ∧ F y ⊆ (T L).filter (S ∈ dbl L ·) := by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn, card_powerset, c]
      · rfl
      intro R hR Q hQ eq
      have key : ∀ R ∈ S.powerset, ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) ∩ S = R := by
        intro R hR
        ext j
        simp only [mem_inter, mem_union, mem_filter]
        constructor
        · rintro ⟨h | h, jS⟩
          · rw [ey, mem_pencil] at jS; linarith [h.2, jS.2]
          · exact h
        · exact fun h => ⟨Or.inr h, mem_powerset.1 hR h⟩
      rw [← key R hR, ← key Q hQ]
      exact congrArg (· ∩ S) eq
    · intro C hC
      obtain ⟨R, hR, rfl⟩ := mem_image.1 hC
      rw [mem_powerset] at hR
      have sub : (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R ⊆ L :=
        union_subset (filter_subset _ _) (hR.trans (ey ▸ filter_subset _ _))
      have d : S ∈ dbl L ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) := by
        refine mem_dbl.2 ⟨c, y, y0, ey, fun j hj => ?_⟩
        by_cases h : j ∈ (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mem_filter.1 h).2]
          · have := hR h; rw [ey, mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have : ¬ 0 < j ⬝ᵥ y := fun q => h (mem_union_left _ (mem_filter.2 ⟨hj, q⟩))
          linarith
      exact mem_filter.2 ⟨dbl_tope good sub d, d⟩
  obtain ⟨a₁, b₁⟩ := hF x x0 e
  obtain ⟨a₂, b₂⟩ := hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis : Disjoint (F x) (F (-x)) := by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨R, hR, rfl⟩ := mem_image.1 h
    obtain ⟨Q, hQ, eq⟩ := mem_image.1 h'
    have kS : ∀ R ∈ S.powerset, k ∉ R := fun R hR h => by
      have := mem_powerset.1 hR h; rw [e, mem_pencil] at this; exact kx this.2
    have := congrArg (k ∈ ·) eq
    simp only [mem_union, mem_filter, kL, true_and, kS R hR, kS Q hQ, or_false, dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have := card_le_card (union_subset b₁ b₂)
  rw [card_union_of_disjoint dis, a₁, a₂] at this
  exact this
lemma sides {L : Finset Vec} (arr : Arrangement L) {l : Vec} (hl : l ∈ L) :
    ((T L).filter (fl · l ∈ T L)).card ≤ 4 * ((vertices L).filter (l ∈ ·)).card := by
  have ne : (L.erase l).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at n
    have e : L = {l} := n.resolve_left (ne_empty_of_mem hl)
    have h := arr.four l hl
    obtain ⟨S, hS⟩ := card_pos.1 (by omega : 0 < ((vertices L).filter (l ∈ ·)).card)
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hS).1
    have := card_le_card (filter_subset (fun k : Vec => k ⬝ᵥ x = 0) L)
    have c : L.card = 1 := by rw [e, card_singleton]
    change 2 ≤ (L.filter fun k : Vec => k ⬝ᵥ x = 0).card at n
    omega
  have h := line_topes ne (notMem_erase l L) (by rw [insert_erase hl]; exact arr.good)
  rw [← line_pts (notMem_erase l L), insert_erase hl] at h
  have sub : (T L).filter (fl · l ∈ T L) ⊆
      topes (L.erase l) (K l) ∪ (topes (L.erase l) (K l)).image (insert l) := by
    intro C hC
    obtain ⟨hC, hD⟩ := mem_filter.1 hC
    obtain ⟨s, x, hx⟩ := mem_T.1 hC
    obtain ⟨_, y, hy⟩ := mem_T.1 hD
    have Z : C.erase l ∈ topes (L.erase l) (K l) := by
      refine mem_topes.2 ⟨erase_subset_erase _ s,
        (sg (fl C l) l * (l ⬝ᵥ y)) • x + (sg C l * (l ⬝ᵥ x)) • y, ?_, fun k hk => ?_⟩
      · rw [mem_K, sg_fl]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · obtain ⟨kl, kL⟩ := mem_erase.1 hk
        rw [sg_congr (D := C) (by simp [kl])]
        have a := mul_pos (hy l hl) (hx k kL)
        have b := hy k kL
        rw [sg_fl_ne C kl] at b
        have b := mul_pos (hx l hl) b
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    by_cases c : l ∈ C
    · exact mem_union_right _ (mem_image.2 ⟨_, Z, insert_erase c⟩)
    · rw [erase_eq_of_notMem c] at Z; exact mem_union_left _ Z
  have a := card_le_card sub
  have b := card_union_le (topes (L.erase l) (K l)) ((topes (L.erase l) (K l)).image (insert l))
  have c := card_image_le (s := topes (L.erase l) (K l)) (f := insert l)
  omega
noncomputable def send (L C : Finset Vec) (l : Vec) : ℕ :=
  if (walls L C).card = 3 ∧ deg L C l = 2 then 1 else 0
lemma handshake {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) :
    ∑ l ∈ walls L C, deg L C l = 2 * (dbl L C).card := by
  simp only [deg, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C : Finset Vec} {l : Vec} (h : deg L C l = 2) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C := by
  obtain ⟨S, R, ne, e⟩ := card_eq_two.1 h
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ m, l ≠ m ∧ S = {l, m} ∧ {l, m} ∈ dbl L C := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1
      (by rw [card_erase_of_mem lS, (mem_dbl.1 h).1] : (S.erase l).card = 1)
    have eS : S = {l, m} := by rw [← hm, insert_erase lS]
    exact ⟨m, (mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm, eS, eS ▸ h⟩
  obtain ⟨m, lm, eS, hm⟩ := get S (by rw [e]; simp)
  obtain ⟨n, ln, eR, hn⟩ := get R (by rw [e]; simp)
  exact ⟨m, n, lm, ln, fun q => ne (by rw [eS, eR, q]), hm, hn⟩
lemma across {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {l : Vec} (hl : l ∈ walls L C)
    (h : send L (fl C l) l = 1) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C ∧
      m ∈ walls L C ∧ n ∈ walls L C ∧ walls L (fl C l) = {l, m, n} := by
  have q : (walls L (fl C l)).card = 3 ∧ deg L (fl C l) l = 2 := by
    by_contra n; simp [send, n] at h
  obtain ⟨m, n, lm, ln, mn, hm, hn⟩ := nbrs (deg_fl L C l ▸ q.2)
  have hD := (mem_walls.1 hl).2
  refine ⟨m, n, lm, ln, mn, hm, hn, dbl_walls good hC hm (by simp), dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a := dbl_walls good hD (dbl_fl hm (by simp : l ∈ ({l, m} : Finset Vec)))
    have b := dbl_walls good hD (dbl_fl hn (by simp : l ∈ ({l, n} : Finset Vec)))
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1, card_eq_three.2 ⟨l, m, n, lm, ln, mn, rfl⟩]
lemma adjacent {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) (four : (walls L C).card = 4)
    {a c : Vec} (ha : a ∈ walls L C) (hc : c ∈ walls L C) (ac : a ≠ c)
    (sa : send L (fl C a) a = 1) (sc : send L (fl C c) c = 1) : {a, c} ∈ dbl L C := by
  by_contra no
  have cB : (((walls L C).erase a).erase c).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm, hc⟩), card_erase_of_mem ha, four]
  refine blocked (A := {a, c}) (B := ((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl => ?_) fun b hb => ?_
  · simp only [mem_insert, mem_singleton, mem_erase]; tauto
  · have go : ∀ {a c : Vec}, a ∈ walls L C → send L (fl C a) a = 1 → {a, c} ∉ dbl L C →
        ∀ l ∈ walls L (fl C a), l = a ∨ (l ≠ a ∧ l ≠ c ∧ l ∈ walls L C) := by
      intro a c ha sa no l hl
      obtain ⟨m, n, am, an, _, hm, hn, wm, wn, e⟩ := across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm, fun q => no (q ▸ hm), wm⟩
      · exact Or.inr ⟨an.symm, fun q => no (q ▸ hn), wn⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha, fun l hl => (go ha sa no l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc, fun l hl => (go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
theorem cell {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) :
    (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14 ≤
      5 * (walls L C).card + ∑ l ∈ walls L C, send L C l := by
  have good := arr.good
  have three : 3 ≤ (walls L C).card := by
    by_contra n
    exact blocked (A := ∅) (B := walls L C) arr hC (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  have H := handshake good hC
  have dl : ∀ l ∈ walls L C, deg L C l ≤ 2 := fun l hl => deg_le good C (mem_walls.1 hl).1
  have recv : ∀ l, send L (fl C l) l ≤ if deg L C l = 2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R := sum_le_sum (s := walls L C) fun l _ => recv l
  have E₁ : ∑ l ∈ walls L C, deg L C l ≤
      ∑ l ∈ walls L C, (1 + if deg L C l = 2 then 1 else 0) :=
    sum_le_sum fun l hl => by have := dl l hl; split_ifs <;> omega
  have E₂ : ∑ l ∈ walls L C, 2 * (if deg L C l = 2 then 1 else 0) ≤ ∑ l ∈ walls L C, deg L C l :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  have E₃ : ∑ l ∈ walls L C, (if deg L C l = 2 then 1 else 0) ≤ ∑ _l ∈ walls L C, 1 :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  rw [sum_add_distrib, ← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄ := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri : (walls L C).card = 3
  · have s : ∑ l ∈ walls L C, send L C l = ∑ l ∈ walls L C, if deg L C l = 2 then 1 else 0 :=
      sum_congr rfl fun l _ => by simp [send, tri]
    have r : ∑ l ∈ walls L C, send L (fl C l) l = 0 := by
      refine sum_eq_zero fun l hl => ?_
      by_contra n
      have one : send L (fl C l) l = 1 := by
        have := recv l; split_ifs at this <;> omega
      obtain ⟨m, k, lm, lk, mk, _, _, wm, wk, e⟩ := across good hC hl one
      refine blocked (A := {l}) (B := (walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl, tri]) (fun j hj => ?_) fun a ha => ?_
      · simp only [mem_singleton, mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl, fun j hj => ?_⟩
        rw [e] at hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm, wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm, wk⟩)
    omega
  by_cases quad : (walls L C).card = 4
  · suffices (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l ≤ 6 by omega
    by_contra big
    have d4 : (dbl L C).card = 4 := by omega
    have card : ∑ l ∈ walls L C, send L (fl C l) l =
        ((walls L C).filter fun l => send L (fl C l) l = 1).card := by
      rw [card_filter]
      refine sum_congr rfl fun l _ => ?_
      have := recv l; split_ifs at * <;> omega
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.1
      (by omega : 2 < ((walls L C).filter fun l => send L (fl C l) l = 1).card)
    rw [mem_filter] at ha hb hc
    have hab := adjacent arr hC quad ha.1 hb.1 ab ha.2 hb.2
    have hac := adjacent arr hC quad ha.1 hc.1 ac ha.2 hc.2
    have hbc := adjacent arr hC quad hb.1 hc.1 bc hb.2 hc.2
    obtain ⟨S, hS, nS⟩ := exists_mem_notMem_of_card_lt_card
      (s := {{a, b}, {a, c}, {b, c}}) (t := dbl L C) (by
        have := card_le_three (a := ({a, b} : Finset Vec)) (b := {a, c}) (c := {b, c}); omega)
    simp only [mem_insert, mem_singleton, not_or] at nS
    have c2 := (mem_dbl.1 hS).1
    have full : ∀ {p q r : Vec}, p ∈ walls L C → q ≠ r → p ≠ q → p ≠ r → {p, q} ∈ dbl L C →
        {p, r} ∈ dbl L C → S ≠ {p, q} → S ≠ {p, r} → p ∉ S := by
      intro p q r hp qr pq pr h₁ h₂ n₁ n₂ pS
      have := dl p hp
      have : ({{p, q}, {p, r}, S} : Finset (Finset Vec)) ⊆ (dbl L C).filter (p ∈ ·) := by
        intro R hR
        simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> simp [*]
      have := card_le_card this
      rw [card_eq_three.2 ⟨_, _, _, fun h => ?_, n₁.symm, n₂.symm, rfl⟩] at this
      · unfold deg at *; omega
      · have : q ∈ ({p, r} : Finset Vec) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.elim pq.symm qr
    have na := full ha.1 bc ab ac hab hac nS.1 nS.2.1
    have nb := full hb.1 ac ab.symm bc (pair_comm a b ▸ hab) hbc (pair_comm a b ▸ nS.1) nS.2.2
    have nc := full hc.1 ab ac.symm bc.symm (pair_comm a c ▸ hac) (pair_comm b c ▸ hbc)
      (pair_comm a c ▸ nS.2.1) (pair_comm b c ▸ nS.2.2)
    have sub : S ⊆ (((walls L C).erase a).erase b).erase c := by
      intro k hk
      simp only [mem_erase]
      exact ⟨fun e => nc (e ▸ hk), fun e => nb (e ▸ hk), fun e => na (e ▸ hk),
        dbl_walls good hC hS hk⟩
    have := card_le_card sub
    rw [card_erase_of_mem (by simp [mem_erase, ac.symm, bc.symm, hc.1]),
      card_erase_of_mem (by simp [mem_erase, ab.symm, hb.1]), card_erase_of_mem ha.1] at this
    omega
  omega
end Face
open Finset Face
open scoped Classical Matrix
theorem faceInequality : FaceInequality := by
  intro L arr
  have good := arr.good
  have loc := sum_le_sum fun C (hC : C ∈ T L) => cell arr hC
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at loc
  have swap : ∑ C ∈ T L, ∑ l ∈ walls L C, send L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, send L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  have E : (T L).card = _ := euler arr.nonempty good
  have W : ∑ C ∈ T L, (walls L C).card ≤ 4 * ∑ S ∈ vertices L, S.card := by
    calc _ = ∑ l ∈ L, ((T L).filter (fl · l ∈ T L)).card := by
          simp only [walls, card_filter]; exact sum_comm
      _ ≤ ∑ l ∈ L, 4 * ((vertices L).filter (l ∈ ·)).card := sum_le_sum fun l hl => sides arr hl
      _ = _ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨_, x, _, rfl⟩ := mem_vertices.1 hS
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x ⊆ L from filter_subset _ _)]
  have D : 8 * ((vertices L).filter (·.card = 2)).card ≤ ∑ C ∈ T L, (dbl L C).card := by
    calc _ = ∑ S ∈ (vertices L).filter (·.card = 2), 8 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (vertices L).filter (·.card = 2), ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum fun S hS => eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _ ≤ ∑ S ∈ vertices L, ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C ⊆ vertices L from filter_subset _ _)]
  have V : ∑ S ∈ vertices L, (S.card - 1) + (vertices L).card = ∑ S ∈ vertices L, S.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun S hS => Nat.sub_add_cancel (by have := (mem_vertices.1 hS).1; omega)
  have key : ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) =
      7 * (vertices L).card - 2 * ((∑ S ∈ vertices L, S.card : ℕ) : ℤ)
        - 2 * (((vertices L).filter (·.card = 2)).card : ℤ) := by
    rw [card_filter, card_eq_sum_ones]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have := (mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key]
  omega
end XMGascaArr
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def Distinct (L : Finset Vec) : Prop :=
  ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
theorem zero_iff_cross {l m x : Vec} (ind : LinearIndependent ℝ ![l, m]) (nx : x ≠ 0)
    (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) (k : Vec) : k ⬝ᵥ x = 0 ↔ k ⬝ᵥ (l ⨯₃ m) = 0 := by
  have nc := crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z : x ⨯₃ (l ⨯₃ m) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm x m, hl, hm, zero_smul, zero_smul,
      sub_zero]
  have e := cross_cross_eq_smul_sub_smul' k x (l ⨯₃ m)
  rw [z, map_zero, dotProduct_comm x k] at e
  have e := (sub_eq_zero.mp e.symm)
  constructor <;> intro h <;> rw [h, zero_smul] at e
  · exact (smul_eq_zero.mp e).resolve_right nx
  · exact (smul_eq_zero.mp e.symm).resolve_right nc
theorem pencil_unique {L : Finset Vec} (dis : Distinct L) {x y l m : Vec} (nx : x ≠ 0)
    (ny : y ≠ 0) (ne : l ≠ m) (lx : l ∈ pencil L x) (mx : m ∈ pencil L x)
    (ly : l ∈ pencil L y) (my : m ∈ pencil L y) : pencil L x = pencil L y := by
  simp only [pencil, mem_filter] at lx mx ly my
  have ind := dis l lx.1 m mx.1 ne
  exact filter_congr fun k _ => (zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm
theorem pencil_vertex {L : Finset Vec} {x : Vec} (nx : x ≠ 0) (two : 2 ≤ (pencil L x).card) :
    pencil L x ∈ vertices L :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), two, x, nx, rfl⟩
theorem joined {L : Finset Vec} (dis : Distinct L) {l m : Vec} (hl : l ∈ L) (hm : m ∈ L)
    (ne : l ≠ m) : ∃ S ∈ vertices L, l ∈ S ∧ m ∈ S := by
  have a : l ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hl, dot_self_cross l m⟩
  have b : m ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hm, dot_cross_self l m⟩
  exact ⟨_, pencil_vertex (crossProduct_ne_zero_iff_linearIndependent.mpr (dis l hl m hm ne))
    (one_lt_card.mpr ⟨l, a, m, b, ne⟩), a, b⟩
theorem pair_count {L : Finset Vec} (dis : Distinct L) :
    ∑ S ∈ vertices L, S.card * S.card ≤ L.card * L.card - L.card + ∑ S ∈ vertices L, S.card := by
  have d : (vertices L : Set (Finset Vec)).PairwiseDisjoint offDiag := by
    intro S hS T hT ne
    refine disjoint_left.mpr fun p ps pt => ne ?_
    obtain ⟨_, _, x, nx, rfl⟩ := mem_filter.mp hS
    obtain ⟨_, _, y, ny, rfl⟩ := mem_filter.mp hT
    rw [mem_offDiag] at ps pt
    exact XMGascaBudget.pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
  have sub : (vertices L).biUnion offDiag ⊆ L.offDiag := by
    intro p hp
    obtain ⟨S, hS, hp⟩ := mem_biUnion.mp hp
    have s := mem_powerset.mp (mem_filter.mp hS).1
    rw [mem_offDiag] at hp ⊢
    exact ⟨s hp.1, s hp.2.1, hp.2.2⟩
  have c := card_le_card sub
  rw [card_biUnion d, offDiag_card] at c
  have e : ∑ S ∈ vertices L, S.card * S.card =
      ∑ S ∈ vertices L, S.offDiag.card + ∑ S ∈ vertices L, S.card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S _ => by
      rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  omega
theorem weighted (face : FaceInequality) {L : Finset Vec} (dis : Distinct L)
    (big : 20 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 7) :
    ∑ S ∈ vertices L, penalty S.card + 14 + L.card ≤ L.card * L.card := by
  have size : ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 7 := by
    intro S hS
    obtain ⟨_, two, x, nx, rfl⟩ := mem_filter.mp hS
    exact ⟨two, cap x nx⟩
  have arr : Arrangement L := by
    refine ⟨card_pos.mp (by omega), fun l hl => ?_, dis, fun l hl => ?_⟩
    · obtain ⟨m, hm, ne⟩ := exists_mem_ne (by omega : 1 < L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub : L.erase l ⊆ ((vertices L).filter fun S => l ∈ S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne, hm⟩ := mem_erase.mp hm
        obtain ⟨S, hS, ls, ms⟩ := joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS, ls⟩, mem_erase.mpr ⟨ne, ms⟩⟩
      have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 6 fun S hS => by
        have := size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f := face L arr
  have e : 2 * ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) +
      ∑ S ∈ vertices L, (penalty S.card : ℤ) + ∑ S ∈ vertices L, (S.card : ℤ) =
      ∑ S ∈ vertices L, (S.card : ℤ) * S.card := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨lo, hi⟩ := size S hS
    generalize S.card = j at lo hi
    interval_cases j <;> norm_num [penalty, indicator]
  have p := pair_count dis
  have q := Nat.le_mul_self L.card
  zify [q] at p ⊢
  linarith only [p, e, f]
theorem indexed {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j) :
    ∑ i ∈ I, penalty (f i).card ≤ ∑ S ∈ V, penalty S.card := by
  have e : ∑ i ∈ I, penalty (f i).card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card := by
    refine (sum_filter_of_ne fun i _ ne => ?_).symm
    by_contra lt
    have : (f i).card < 2 := not_le.mp lt
    generalize (f i).card = j at this ne
    interval_cases j <;> exact ne (by decide)
  have im : ∑ S ∈ (I.filter fun i => 2 ≤ (f i).card).image f, penalty S.card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq
  rw [e, ← im]
  refine sum_le_sum_of_subset fun S hS => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
  exact mem i (mem_filter.mp hi).1 (mem_filter.mp hi).2
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
def nodeForm (p : Point) : Vec := ![p.1, p.2, 1]
def lineForm (u : Equation) : Vec := ![u.1, u.2.1, u.2.2]
theorem nodeForm_ne (p : Point) : nodeForm p ≠ 0 := fun h => one_ne_zero (congrFun h 2)
theorem nodeForm_inj : Function.Injective nodeForm := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)
theorem lineForm_node (u : Equation) (p : Point) : lineForm u ⬝ᵥ nodeForm p = 0 ↔ through u p := by
  simp [lineForm, nodeForm, through, add_assoc]
theorem nodes_distinct (A : Finset Point) : Distinct (A.image nodeForm) := by
  intro l hl m hm ne
  obtain ⟨p, _, rfl⟩ := mem_image.mp hl
  obtain ⟨q, _, rfl⟩ := mem_image.mp hm
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 : a * p.1 + b * q.1 = 0 := by simpa [nodeForm] using congrFun h 0
  have h1 : a * p.2 + b * q.2 = 0 := by simpa [nodeForm] using congrFun h 1
  have h2 : a + b = 0 := by simpa [nodeForm] using congrFun h 2
  have hb : b = -a := by linarith only [h2]
  subst hb
  have a0 : a = 0 := by
    by_contra na
    refine ne (congrArg nodeForm (Prod.ext ?_ ?_))
    · exact mul_left_cancel₀ na (by linarith only [h0])
    · exact mul_left_cancel₀ na (by linarith only [h1])
  simp [a0]
theorem node_pencil (A : Finset Point) (u : Equation) :
    pencil (A.image nodeForm) (lineForm u) = (lineSet A u).image nodeForm := by
  unfold pencil lineSet
  rw [filter_image]
  congr 1
  exact filter_congr fun p _ => by rw [dotProduct_comm, lineForm_node]
theorem incidence_budget_seven (face : FaceInequality) {A : Finset Point} (h : IsGC 7 A)
    (cap : Capped A 7) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card + 28*(linesOf A 7).card ≤ 623 := by
  have size : (A.image nodeForm).card = 36 := by
    rw [card_image_of_injective _ nodeForm_inj, h.1]
  have w := weighted face (nodes_distinct A) (by omega) (by
    intro x nx
    have ex : x = lineForm (x 0, x 1, x 2) := by
      ext i; fin_cases i <;> rfl
    rw [ex, node_pencil, card_image_of_injective _ nodeForm_inj]
    by_cases g : proper (x 0, x 1, x 2)
    · exact cap _ g
    · obtain ⟨a, b⟩ := not_or.mp g
      have a : x 0 = 0 := not_not.mp a
      have b : x 1 = 0 := not_not.mp b
      have c : x 2 ≠ 0 := fun c => nx (by ext i; fin_cases i <;> assumption)
      have em : lineSet A (x 0, x 1, x 2) = ∅ :=
        filter_eq_empty_iff.mpr fun p _ t => c (by simpa [through, a, b] using t)
      rw [em]; decide)
  have i := indexed (I := traces A) (f := fun l => l.image nodeForm) (V := vertices (A.image nodeForm))
    (fun l hl two => by
      obtain ⟨u, g, rfl⟩ := trace_mem.mp hl
      rw [← node_pencil] at two ⊢
      refine pencil_vertex (fun z => ?_) two
      rcases g with g | g
      · exact g (congrFun z 0)
      · exact g (congrFun z 1))
    (fun l _ m _ _ e => image_injective nodeForm_inj e)
  simp only [card_image_of_injective _ nodeForm_inj] at i
  rw [sum_penalty] at i
  change 4*(linesOf A 3).card + 14*(linesOf A 4).card + 26*(linesOf A 5).card +
    40*(linesOf A 6).card + 56*(linesOf A 7).card ≤ _ at i
  rw [size] at w
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
namespace OneFamily

abbrev F := Finset Point
abbrev D := Finset F
variable {X : F} {R : D} {S : Point → D} {x : Point} {l : F}

structure Data (X : F) (R : D) (S : Point → D) : Prop where
  gc : IsGC 7 X
  cap : ∀ l, IsLine X l → l.card ≤ 7
  three : ∀ W : D, (∀ l ∈ W, IsLine X l) → W.card = 3 → (W.biUnion id).card ≤ 20
  four : ∀ W : D, (∀ l ∈ W, IsLine X l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25
  lines : ∀ l ∈ R, IsLine X l
  five : R.card = 5
  thirty : (R.biUnion id).card = 30
  unq : ∀ W : D, (∀ l ∈ W, IsLine X l) → W.card = 5 → (W.biUnion id).card = 30 → W = R
  priv : ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card
  cov : ∀ x ∈ X, IsCover X x (S x)
  lim : ∀ l, IsLine X l → (users X S l).card ≤
        if l.card = 7 then 11 else if l.card = 6 then 7 else if l ∈ R then 6
        else if l.card = 5 then 4 else if l.card = 4 then 3 else if l.card = 3 then 3 else 1
  car : ∀ l ∈ R, (users (R.biUnion id) S l).card ≤
        if l.card = 7 then 5 else if l.card = 6 then 1 else 0

variable (h : Data X R S)
include h

theorem sub : R.biUnion id ⊆ X :=
  biUnion_subset.mpr fun l hl => (h.lines l hl).sub

theorem fiveBound (hx : x ∈ R.biUnion id) {W : D} (ws : W ⊆ S x) (sz : W.card = 5) :
    (W.biUnion id).card ≤ 29 := by
  have cov := h.cov x (sub h hx)
  have ls : ∀ l ∈ W, IsLine X l := fun l hl => cov.2.1 l (ws hl)
  have b := union_lines_capacity h.gc (by omega : W.card ≤ 7) ls
  rw [sz] at b
  simp only [tri] at b
  by_contra! big
  have eq := h.unq W ls sz (by omega)
  have no : x ∉ (S x).biUnion id := by rw [cov.2.2]; simp
  rw [← eq] at hx
  obtain ⟨l,hl,hxl⟩ := mem_biUnion.mp hx
  exact no (mem_biUnion.mpr ⟨l,ws hl,hxl⟩)

omit h in
theorem remBound {T W : D} (sw : W ⊆ T) {k : ℕ} (sm : ∀ l ∈ W, l.card ≤ k) :
    (T.biUnion id).card ≤ W.card * k + ((T \ W).biUnion id).card := by
  have c := (card_biUnion_le (s := W) (t := id)).trans (sum_le_sum sm)
  rw [sum_const, smul_eq_mul] at c
  calc
    _ = (W.biUnion id ∪ (T \ W).biUnion id).card := by
      rw [← union_biUnion, union_sdiff_of_subset sw]
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right c _)

def Special (T : D) : Prop := ∃ W ⊆ T, W.card = 6 ∧ (W.biUnion id).card = 33

theorem sixBound (hx : x ∈ R.biUnion id) {W : D} (ws : W ⊆ S x)
    (sz : W.card = 6) (big : (W.biUnion id).card = 33) :
    (∀ l ∈ W, 4 ≤ l.card) ∧ (W.filter fun l => l.card = 4).card ≤ 2 := by
  constructor
  · intro l hl
    have m := fiveBound h hx ((erase_subset l W).trans ws) (by rw [card_erase_of_mem hl,sz])
    have b := card_union_le l ((W.erase l).biUnion id)
    have e : (W.biUnion id).card = (l ∪ (W.erase l).biUnion id).card := by
      change _ = (id l ∪ (W.erase l).biUnion id).card
      rw [← biUnion_insert,insert_erase hl]
    omega
  · by_contra! many
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
    have st := ts.trans (filter_subset _ W)
    have a := remBound st (k := 4) (fun l hl => le_of_eq (mem_filter.mp (ts hl)).2)
    have b := h.three (W \ T) (fun l hl => (h.cov x (sub h hx)).2.1 l (ws (mem_sdiff.mp hl).1))
      (by rw [card_sdiff_of_subset st,sz,tc])
    omega

theorem smallThree (hl : IsLine X l) (sz : l.card = 3) :
    (users (R.biUnion id) S l).card ≤ 1 := by
  by_contra! many
  have su : users (R.biUnion id) S l ⊆ users X S l :=
    fun _ hy => mem_filter.mpr ⟨sub h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have b := card_le_card su
  obtain ⟨W,lw,m,n,e,_⟩ := short_caps h.gc h.cov hl (by omega) (by unfold BinaryGrowth.Excess; omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (users (R.biUnion id) S l).card by omega)
  have yy := su hy
  rw [e] at yy
  have w6 : W.card = 6 := by omega
  have sw := (m.off_users h.gc h.cov (by omega)).2 y yy
  have big := m.2
  rw [w6] at big
  simp only [tri] at big
  have lo := (sixBound h (mem_filter.mp hy).1 sw w6 (by omega)).1 l lw
  omega

theorem regular (hx : x ∈ R.biUnion id) (reg : ¬ Special (S x)) (hl : l ∈ S x) :
    3 ≤ l.card ∧ (l.card = 4 → (users (R.biUnion id) S l).card ≤ 2) := by
  obtain ⟨c,line,co⟩ := h.cov x (sub h hx)
  constructor
  · have w := card_erase_of_mem hl
    have cap := union_lines_capacity h.gc (W := (S x).erase l) (by omega)
      (fun m hm => line m (mem_erase.mp hm).2)
    rw [w,c] at cap
    simp only [tri] at cap
    have e : l ∪ ((S x).erase l).biUnion id = X.erase x := by
      change id l ∪ ((S x).erase l).biUnion id = _
      rw [← biUnion_insert,insert_erase hl,co]
    have b := card_union_le l (((S x).erase l).biUnion id)
    rw [e,card_erase_of_mem (sub h hx),h.gc.1] at b
    by_contra! low
    exact reg ⟨_,erase_subset l (S x),by omega,by omega⟩
  · intro sz
    by_contra! many
    have su : users (R.biUnion id) S l ⊆ users X S l :=
      fun _ hy => mem_filter.mpr ⟨sub h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    have b := card_le_card su
    obtain ⟨W,_,m,n,e,_⟩ := short_caps h.gc h.cov (line l hl) (by omega) (by unfold BinaryGrowth.Excess; omega)
    have xx : x ∈ users X S l := mem_filter.mpr ⟨sub h hx,hl⟩
    rw [e] at xx
    have sw := (m.off_users h.gc h.cov (by omega)).2 x xx
    have big := m.2
    by_cases w : W.card = 5
    · have := fiveBound h hx sw w
      rw [w] at big
      simp only [tri] at big
      omega
    have w6 : W.card = 6 := by omega
    rw [w6] at big
    simp only [tri] at big
    exact reg ⟨_,sw,w6,by omega⟩

end OneFamily
end OMA.S_g_gasca_maeztu_7



namespace OMA.S_g_gasca_maeztu_7.OneFamily
open Finset
open scoped Classical
variable {X : F} {R : D} {S : Point → D} {x : Point} {l : F}

noncomputable def price (R : D) (S : Point → D) (l : F) : ℕ :=
  if l.card ≤ 2 then 0 else if l.card = 3 then 154 else
    if l.card = 4 then (if (users (R.biUnion id) S l).card ≤ 2 then 220 else 179)
    else if l.card = 5 then 250 else if l.card = 6 then 220 else 196

def hit (k : ℕ) (l : F) := if l.card = k then 1 else 0
theorem hits (T : D) (k : ℕ) :
    ∑ l ∈ T, hit k l = (T.filter fun l => l.card = k).card := by
  simp only [hit,card_filter]

variable (h : Data X R S)
include h

theorem row (hx : x ∈ R.biUnion id) :
    1408 + 30 * ((S x).filter fun l => l.card = 5).card ≤
    (∑ l ∈ S x, price R S l) + 24 * ((S x).filter fun l => l.card = 7).card +
    (if Special (S x) then 170 else 0) := by
  obtain ⟨sz,ls,co⟩ := h.cov x (sub h hx)
  by_cases t : Special (S x)
  · rw [if_pos t]
    obtain ⟨W,ws,s,big⟩ := t
    obtain ⟨lo,few⟩ := sixBound h hx ws s big
    have pc (l) (hl : l ∈ S x) :
        220 + 30 * hit 5 l ≤ price R S l + 24 * hit 7 l +
          41 * (if l ∈ W ∧ l.card = 4 then 1 else 0) + 220 * (if l ∉ W then 1 else 0) := by
      have cap := h.cap l (ls l hl)
      by_cases m : l ∈ W
      · have := lo l m
        simp only [hit, price,m, true_and, not_true_eq_false, if_false]
        split_ifs <;> omega
      · simp only [hit, price,m, false_and, not_false_eq_true, if_false, if_true]
        split_ifs <;> omega
    have eq : ((S x).filter fun l => l ∈ W ∧ l.card = 4) = W.filter fun l => l.card = 4 := by
      ext l; simp only [mem_filter]; exact and_iff_right_of_imp fun a => ws a.1
    have out : ((S x).filter fun l => l ∉ W) = S x \ W := by ext; simp
    have c := sum_le_sum pc
    simp only [sum_add_distrib, ← mul_sum, hits, sum_const,smul_eq_mul, ← card_filter,
      eq,out,card_sdiff_of_subset ws,sz,s] at c
    omega
  · rw [if_neg t]
    have few : ((S x).filter fun l => l.card ≤ 3).card ≤ 2 := by
      by_contra! many
      obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
      have st := ts.trans (filter_subset _ (S x))
      have a := remBound st (k := 3) (fun l hl => (mem_filter.mp (ts hl)).2)
      have b := h.four (S x \ T) (fun l hl => ls l (mem_sdiff.mp hl).1)
        (by rw [card_sdiff_of_subset st,sz,tc])
      rw [co,card_erase_of_mem (sub h hx),h.gc.1] at a
      omega
    have pc (l) (hl : l ∈ S x) :
        220 + 30 * hit 5 l ≤ price R S l + 24 * hit 7 l +
          66 * (if l.card ≤ 3 then 1 else 0) := by
      have cap := h.cap l (ls l hl)
      obtain ⟨low,good⟩ := regular h hx t hl
      unfold hit price
      split_ifs <;> omega
    have c := sum_le_sum pc
    simp only [sum_add_distrib, ← mul_sum, hits, sum_const,smul_eq_mul, ← card_filter,sz] at c
    omega

end OMA.S_g_gasca_maeztu_7.OneFamily

namespace OMA.S_g_gasca_maeztu_7.OneFamily
open Finset
open scoped Classical
variable {X : F} {R : D} {S : Point → D} {l : F}

def weight (l : F) := 2 * hit 3 l + 7 * hit 4 l + 13 * hit 5 l + 20 * hit 6 l + 28 * hit 7 l

variable (h : Data X R S)
include h

set_option maxHeartbeats 600000 in
theorem column (hl : IsLine X l) :
    (users (R.biUnion id) S l).card * price R S l + (if l ∈ R then 1320 else 0) ≤
    77 * weight l + (if l ∈ R then 319 * hit 5 l + 144 * hit 7 l else 0) := by
  have cap := h.cap l hl
  by_cases m : l ∈ R
  · have u := h.car l m
    have lo := (h.priv l m).trans (card_le_card sdiff_subset)
    simp only [weight, hit, price, m, if_true]
    split_ifs at * <;> omega
  · have u := h.lim l hl
    have su : users (R.biUnion id) S l ⊆ users X S l :=
      fun _ hy => mem_filter.mpr ⟨sub h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    have b := card_le_card su
    have good := smallThree h hl
    simp only [weight, hit, price, m, if_false] at u ⊢
    split_ifs at * <;> omega

theorem total :
    (∑ x ∈ R.biUnion id, ∑ l ∈ S x, price R S l) + 6600 ≤
    47971 + 319 * (R.filter fun l => l.card = 5).card + 144 * (R.filter fun l => l.card = 7).card := by
  have cap : XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget : (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have rsub : R ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (h.lines l hl)
  have equality : (∑ l ∈ XM.traces X, (users (R.biUnion id) S l).card * price R S l) =
      ∑ x ∈ R.biUnion id, ∑ l ∈ S x, price R S l := by
    simp only [users, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    have ss : S x ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr ((h.cov x (sub h hx)).2.1 l hl)
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ss]
  have bound := sum_le_sum (s := XM.traces X) (fun l hl => column h (l := l) (XM.trace_mem.mp hl))
  simp only [sum_add_distrib, equality, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr rsub,
    ← mul_sum, sum_const, smul_eq_mul, h.five, hits] at bound
  omega

theorem bound :
    869 + 30 * (∑ x ∈ R.biUnion id, ((S x).filter fun l => l.card = 5).card) ≤
      170 * ((R.biUnion id).filter fun x => Special (S x)).card +
      24 * (∑ x ∈ R.biUnion id, ((S x).filter fun l => l.card = 7).card) +
      319 * (R.filter fun l => l.card = 5).card + 144 * (R.filter fun l => l.card = 7).card := by
  have a := sum_le_sum (s := R.biUnion id) (fun x hx => row h hx)
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, h.thirty] at a
  have b := total h
  omega

end OMA.S_g_gasca_maeztu_7.OneFamily
namespace OMA.S_g_gasca_maeztu_7.OneFamily
open Finset
open scoped Classical
variable {X : F} {R : D} {S : Point → D} {x : Point} {W V : D}
variable (h : Data X R S)
include h

theorem uniqueSix (hx : x ∈ R.biUnion id)
    (ws : W ⊆ S x) (w : W.card = 6) (a : (W.biUnion id).card = 33)
    (vs : V ⊆ S x) (v : V.card = 6) (b : (V.biUnion id).card = 33) : W = V := by
  by_contra ne
  obtain ⟨sz,ls,co⟩ := h.cov x (sub h hx)
  have le := card_le_card (union_subset ws vs)
  have eq := card_union_add_card_inter W V
  have lt : (W ∩ V).card < W.card := by
    by_contra! ge
    have ss : W ⊆ V := by
      have e := eq_of_subset_of_card_le inter_subset_left ge
      exact e ▸ (inter_subset_right (s₁ := W) (s₂ := V))
    exact ne (eq_of_subset_of_card_le ss (by omega))
  have five : (W ∩ V).card = 5 := by omega
  have lim := fiveBound h hx (inter_subset_left.trans ws) five
  obtain ⟨l,el⟩ := card_eq_one.mp (show (W \ V).card = 1 by rw [card_sdiff,inter_comm,w,five])
  obtain ⟨m,em⟩ := card_eq_one.mp (show (V \ W).card = 1 by rw [card_sdiff,v,five])
  have hl := mem_sdiff.mp (show l ∈ W \ V by rw [el]; simp)
  have hm := mem_sdiff.mp (show m ∈ V \ W by rw [em]; simp)
  have cross := (ls l (ws hl.1)).overlap (ls m (vs hm.1)) (fun e => hl.2 (e.symm ▸ hm.1))
  have inc : W.biUnion id ∩ V.biUnion id ⊆ (W ∩ V).biUnion id ∪ l ∩ m := by
    intro y hy
    obtain ⟨p,hp,yp⟩ := mem_biUnion.mp (mem_inter.mp hy).1
    obtain ⟨q,hq,yq⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    by_cases pv : p ∈ V
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨hp,pv⟩,yp⟩)
    by_cases qw : q ∈ W
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨qw,hq⟩,yq⟩)
    have ep : p = l := mem_singleton.mp (el ▸ (mem_sdiff.mpr ⟨hp,pv⟩ : p ∈ W \ V))
    have eq' : q = m := mem_singleton.mp (em ▸ (mem_sdiff.mpr ⟨hq,qw⟩ : q ∈ V \ W))
    exact mem_union_right _ (mem_inter.mpr ⟨ep ▸ yp,eq' ▸ yq⟩)
  have cut := (card_le_card inc).trans (card_union_le _ _)
  have cov : W.biUnion id ∪ V.biUnion id ⊆ (S x).biUnion id := by
    rw [← union_biUnion]
    exact biUnion_subset_biUnion_of_subset_left id (union_subset ws vs)
  have count := card_le_card cov
  rw [co,card_erase_of_mem (sub h hx),h.gc.1] at count
  have := card_union_add_card_inter (W.biUnion id) (V.biUnion id)
  omega

theorem partition (cover : ∀ x ∈ X \ R.biUnion id, R ⊆ S x)
    (share : ∀ x ∈ R.biUnion id, (S x ∩ R).card ≤ 2) :
    3 ∣ ((R.biUnion id).filter fun x => Special (S x)).card := by
  let A := R.biUnion id
  let K := A.filter fun x => Special (S x)
  let G := A.biUnion fun x => ((S x).powersetCard 6).filter fun W => (W.biUnion id).card = 33
  let Y := fun W : D => X \ W.biUnion id
  have key (W) (hw : W ∈ G) :
      W.card = 6 ∧ (W.biUnion id).card = 33 ∧ (Y W).card = 3 ∧
      ∀ y ∈ Y W, y ∈ A ∧ W ⊆ S y := by
    obtain ⟨x,hx,hw⟩ := mem_biUnion.mp hw
    obtain ⟨wm,wc⟩ := mem_filter.mp hw
    obtain ⟨ws,w⟩ := mem_powersetCard.mp wm
    have ma : MaxUnion X W :=
      ⟨fun l hl => (h.cov x (sub h hx)).2.1 l (ws hl),by rw [wc,w]; decide⟩
    obtain ⟨c,use⟩ := ma.off_users h.gc h.cov (by omega)
    refine ⟨w,wc,by rw [w] at c; exact c,?_⟩
    intro y hy
    refine ⟨?_,use y hy⟩
    by_contra no
    have r := cover y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,no⟩)
    have u := card_le_card (union_subset (use y hy) r)
    have i := card_le_card (inter_subset_inter ws (Subset.rfl : R ⊆ R))
    have := card_union_add_card_inter W R
    have := share x hx
    have := (h.cov y (mem_sdiff.mp hy).1).1
    have := h.five
    omega
  have eq : K = G.biUnion Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨xa,W,ws,w,wc⟩ := mem_filter.mp hx
      refine mem_biUnion.mpr ⟨W,mem_biUnion.mpr ⟨x,xa,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨ws,w⟩,wc⟩⟩,mem_sdiff.mpr ⟨sub h xa,?_⟩⟩
      intro z
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp z
      have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,ws hl,xl⟩
      rw [(h.cov x (sub h xa)).2.2] at bad
      exact notMem_erase _ _ bad
    · intro hx
      obtain ⟨W,hw,xw⟩ := mem_biUnion.mp hx
      obtain ⟨w,wc,_,use⟩ := key W hw
      exact mem_filter.mpr ⟨(use x xw).1,W,(use x xw).2,w,wc⟩
  have dis : (G : Set D).PairwiseDisjoint Y := by
    intro W hw V hv ne
    apply disjoint_left.mpr
    intro x xw xv
    obtain ⟨w,wc,_,uw⟩ := key W hw
    obtain ⟨v,vc,_,uv⟩ := key V hv
    exact ne (uniqueSix h (uw x xw).1 (uw x xw).2 w wc (uv x xv).2 v vc)
  change 3 ∣ K.card
  rw [eq,card_biUnion dis,sum_congr rfl fun W hw => (key W hw).2.2.1,sum_const,smul_eq_mul]
  exact dvd_mul_left _ _

end OMA.S_g_gasca_maeztu_7.OneFamily


open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.OneFamily
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro X gc L cap three four R lines five A thirty unq priv rem S cov lim car cover share sec kind K u
  have h : Data X R S := ⟨gc,cap,three,four,lines,five,thirty,unq,priv,cov,lim,car⟩
  have eq : K = ((R.biUnion id).filter fun x => Special (S x)) := by
    ext x
    constructor <;> intro hx <;> exact mem_filter.mpr (mem_filter.mp hx)
  rw [eq]
  refine ⟨OneFamily.partition h cover share, fun l hl => smallThree h hl, ?_, ?_⟩
  · intro x hx no l hl
    exact regular h hx (fun t => no (mem_filter.mpr ⟨hx,t⟩)) hl
  have e5 : (R.filter fun l => l.card = 5) = ∅ :=
    filter_eq_empty_iff.mpr fun l hl => by rw [kind l hl]; decide
  have e7 : (R.filter fun l => l.card = 7) = ∅ :=
    filter_eq_empty_iff.mpr fun l hl => by rw [kind l hl]; decide
  have b := bound h
  simp only [e5,e7,card_empty,mul_zero,add_zero] at b
  exact b
