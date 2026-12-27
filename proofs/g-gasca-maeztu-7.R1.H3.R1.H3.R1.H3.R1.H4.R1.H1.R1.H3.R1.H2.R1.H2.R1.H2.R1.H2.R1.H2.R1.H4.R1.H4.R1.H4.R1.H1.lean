import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Two disjoint seven-node carriers

Let P be the core points using at least one seven in their cover,
and J those using both. A cover using only one of the sevens must
be centered on the other. Thus P contains at most three points and
J at most one. A factor missing one seven can serve at most three
core covers, including at most two centered in P.

The four rows have at most twelve nonseven carrier uses plus the
excess of their total cardinality over 120. Combining this with
the cover constraints at points in P and the missed intersections
away from P rules out the case of exactly two disjoint sevens.
The edge with four exterior sixes and two exterior fives also uses
a count of covers with just four or five long exterior factors.

The degree-seven statement was adapted by @thatoneguy006.
Interpolation, growth and carrier arguments adapt PR #386468,
including material from g-gasca-maeztu-7.R1.H3.R1.H1 and PR #354602
by @drdedge in lefttosolve2/open-math-agents (Apache-2.0).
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

theorem deg_mem {d : ℕ} (w : DSpace d) : w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2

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

theorem least_cover {D : Finset Point} {F : Finset (Finset Point)} (cover : D ⊆ F.biUnion id) :
    ∃ G ⊆ F, D ⊆ G.biUnion id ∧ ∀ t ∈ G, (D \ (G.erase t).biUnion id).Nonempty := by
  obtain ⟨G,hG,least⟩ := exists_min_image (F.powerset.filter fun G => D ⊆ G.biUnion id) card
    ⟨F,mem_filter.mpr ⟨mem_powerset_self F,cover⟩⟩
  obtain ⟨GF,GD⟩ := mem_filter.mp hG
  rw [mem_powerset] at GF
  refine ⟨G,GF,GD,fun t ht => ?_⟩
  by_contra em
  rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at em
  have := least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset t G).trans GF),em⟩)
  rw [card_erase_of_mem ht] at this
  have := card_pos.mpr ⟨t,ht⟩
  omega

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

theorem cover_rest {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} {x : Point} (hx : x ∈ users A S l) :
    (∀ t ∈ (S x).erase l, IsLine A t) ∧ ((S x).erase l).card = 6 ∧
      A \ (l ∪ users A S l) ⊆ ((S x).erase l).biUnion id := by
  obtain ⟨xa,xl⟩ := mem_filter.mp hx
  obtain ⟨c,lines,eq⟩ := cov x xa
  refine ⟨fun t ht => lines t (mem_of_mem_erase ht),by rw [card_erase_of_mem xl,c],fun y hy => ?_⟩
  obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
  have : y ∈ (S x).biUnion id := by
    rw [eq]; exact mem_erase.mpr ⟨fun e => yn (mem_union_right _ (e ▸ hx)),ya⟩
  obtain ⟨t,ht,yt⟩ := mem_biUnion.mp this
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yn (mem_union_left _ (e ▸ yt)),ht⟩,yt⟩

theorem eleven_cover {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (sz : l.card = 7) (used : (users A S l).card = 11) {x : Point}
    (hx : x ∈ users A S l) :
    let D := A \ (l ∪ users A S l)
    (∀ t ∈ S x, t ≠ l → (t ∩ D).card = 3) ∨
    ∃ F ⊆ (S x).erase l, F.card = 3 ∧ D ⊆ F.biUnion id ∧ ∀ t ∈ F, (t ∩ D).card = 6 := by
  intro D
  obtain ⟨_,dep,_,count⟩ := line_rest h cov (l := l) ⟨x,hx⟩
  have cD : D.card = 18 := by change _ + _ + D.card = 36 at count; omega
  obtain ⟨lines,six,cover⟩ := cover_rest cov hx
  obtain ⟨G,sub,GD,non⟩ := least_cover cover
  have le := card_le_card sub
  have lG (t) (ht : t ∈ G) := lines t (sub ht)
  have big (t) (ht : t ∈ G) : 9 - G.card ≤ (D \ (G.erase t).biUnion id).card := by
    have p := card_pos.mpr ⟨t,ht⟩
    have := private_count (A := A) sdiff_subset dep (G := G.erase t)
      (fun s hs => lG s (mem_of_mem_erase hs)) (by rw [card_erase_of_mem ht]; omega) (non t ht)
    rw [card_erase_of_mem ht] at this
    change _ ≤ (D \ _).card + _ at this
    omega
  obtain ⟨a,b⟩ := private_sum GD big
  have up := (card_le_card GD).trans (card_biUnion_le.trans
    (sum_le_sum fun t ht => (lG t ht).le cap))
  rw [sum_const,smul_eq_mul] at up
  rw [six] at le
  rw [cD] at a b up
  have : G.card = 3 ∨ G.card = 6 := by
    generalize G.card = g at *
    interval_cases g <;> omega
  rcases this with g | g
  · rw [g] at b
    exact Or.inr ⟨G,sub,g,GD,b rfl⟩
  · rw [g] at b
    have e := eq_of_subset_of_card_le sub (by omega)
    exact Or.inl fun t ht ne => b rfl t (e ▸ mem_erase.mpr ⟨ne,ht⟩)
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_rows {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    {R : Finset (Finset Point)} (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    {l : Finset Point} (hl : l ∈ R) (sz : l.card = 7) (used : (users A S l).card = 11) :
    ∃ F ⊆ R.erase l, F.card = 3 ∧ (insert l F).biUnion id = A \ users A S l ∧
      ∀ t ∈ F, (t \ l).card = 6 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ R.biUnion id).card by omega)
  have hxA := (mem_sdiff.mp hx).1
  have hxU : x ∈ users A S l := mem_filter.mpr ⟨hxA,force x hx hl⟩
  let Z := A \ (l ∪ users A S l)
  obtain ⟨_,_,_,tot⟩ := line_rest h cov (l := l) ⟨x,hxU⟩
  have z : Z.card = 18 := by change _ + _ + Z.card = 36 at tot; omega
  have allZ : Z ⊆ (R.erase l).biUnion id := by
    intro y hy
    obtain ⟨ya,off⟩ := mem_sdiff.mp hy
    have yr : y ∈ R.biUnion id := by
      by_contra no
      exact off (mem_union_right _ (show y ∈ users A S l from
        mem_filter.mpr ⟨ya,force y (mem_sdiff.mpr ⟨ya,no⟩) hl⟩))
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp yr
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨by
      rintro rfl
      exact off (mem_union_left _ yt),ht⟩,yt⟩
  have re : (R.erase l).card = 4 := by rw [card_erase_of_mem hl,count]
  have bound (B : Finset Point) (inc : B ⊆ Z) (n : ℕ)
      (small : ∀ t ∈ R.erase l, (t ∩ B).card ≤ n) : B.card ≤ 4*n := by
    have sub : B ⊆ (R.erase l).biUnion (fun t => t ∩ B) := by
      intro y hy
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp (allZ (inc hy))
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yt,hy⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum small).trans (by simp [re])))
  rcases eleven_cover h cap cov sz used hxU with ordinary | ⟨F,sub,cF,cover,hits⟩
  · have bad := bound Z (Subset.refl _) 3 (fun t ht =>
      (ordinary t (force x hx (mem_erase.mp ht).2) (mem_erase.mp ht).1).le)
    omega
  have subR : F ⊆ R.erase l := by
    intro t ht
    by_contra no
    have tl := (cov x hxA).2.1 t (mem_erase.mp (sub ht)).2
    have small := bound (t ∩ Z) inter_subset_right 1 (fun r hr =>
      (card_le_card (inter_subset_inter (Subset.refl r) inter_subset_left)).trans
        ((lines r (mem_erase.mp hr).2).overlap tl (by rintro rfl; contradiction)))
    have six : (t ∩ Z).card = 6 := hits t ht
    omega
  have nF : l ∉ F := fun a => notMem_erase _ _ (subR a)
  have top := four (insert l F) (by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact lines t hl
    · exact lines t (mem_erase.mp (subR ht)).2) (by rw [card_insert_of_notMem nF,cF])
  have inc : l ∪ Z ⊆ (insert l F).biUnion id := by
    rw [biUnion_insert]
    exact union_subset_union (Subset.refl _) cover
  have eq : l ∪ Z = (insert l F).biUnion id := by
    apply eq_of_subset_of_card_le inc
    have dis : Disjoint l Z := disjoint_left.mpr fun _ yl yz =>
      (mem_sdiff.mp yz).2 (mem_union_left _ yl)
    rw [card_union_of_disjoint dis,z,sz]
    exact top
  refine ⟨F,subR,cF,?_,?_⟩
  · rw [← eq]
    ext y
    simp only [mem_union,Z,mem_sdiff]
    have aux (yl : y ∈ l) : y ∈ A ∧ y ∉ users A S l := by
      refine ⟨(lines l hl).sub yl,fun hy => ?_⟩
      have a : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,(mem_filter.mp hy).2,yl⟩
      rw [(cov y (mem_filter.mp hy).1).2.2] at a
      exact notMem_erase _ _ a
    tauto
  · intro t ht
    have et : t \ l = t ∩ Z := by
      ext y
      constructor
      · intro hy
        obtain ⟨yt,yn⟩ := mem_sdiff.mp hy
        have p : y ∈ (insert l F).biUnion id := mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
        rw [← eq] at p
        exact mem_inter.mpr ⟨yt,(mem_union.mp p).resolve_left yn⟩
      · intro hy
        obtain ⟨yt,yz⟩ := mem_inter.mp hy
        exact mem_sdiff.mpr ⟨yt,fun a => (mem_sdiff.mp yz).2 (mem_union_left _ a)⟩
    rw [et]
    exact hits t ht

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

theorem pencil_exception {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R : Finset (Finset Point)} (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (sz : l.card = 7) (used : 10 ≤ (users A S l).card) :
    ∃ r ∈ R.erase l, r.card ≤ 6 ∧ users A S l = A \ (R.erase r).biUnion id ∧
      ∀ t ∈ R.erase l, t ≠ r → (t \ l).card = 6 := by
  have eleven := pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨F,sub,cF,eq,six⟩ := pencil_rows h cap cov four lines count miss force hl sz eleven
  have diff : (R.erase l \ F).card = 1 := by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,count,cF]
  obtain ⟨r,er⟩ := card_eq_one.mp diff
  have hr : r ∈ R.erase l \ F := by rw [er]; exact mem_singleton_self _
  obtain ⟨hr',rn⟩ := mem_sdiff.mp hr
  obtain ⟨ne,hrR⟩ := mem_erase.mp hr'
  have rest (t) (ht : t ∈ R.erase l) (tr : t ≠ r) : t ∈ F := by
    by_contra no
    have p := mem_sdiff.mpr ⟨ht,no⟩
    rw [er] at p
    exact tr (mem_singleton.mp p)
  have shape : R.erase r = insert l F := by
    ext t
    constructor
    · intro ht
      obtain ⟨tr,tR⟩ := mem_erase.mp ht
      by_cases tl : t = l
      · exact mem_insert.mpr (.inl tl)
      exact mem_insert_of_mem (rest t (mem_erase.mpr ⟨tl,tR⟩) tr)
    · intro ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_erase.mpr ⟨ne.symm,hl⟩
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,(mem_erase.mp (sub ht)).2⟩
  have br : r.card ≤ 6 := by
    have low : (A \ users A S l).card = 25 := by
      rw [card_sdiff_of_subset (show users A S l ⊆ A from filter_subset _ _),eleven]
      have size : A.card = 36 := h.1
      omega
    rw [← eq,← shape] at low
    have b : 25 ≤ ∑ t ∈ R.erase r, t.card := by
      rw [← low]
      exact card_biUnion_le (s := R.erase r) (t := id)
    have a := sum_erase_add _ (fun t : Finset Point => t.card) hrR
    omega
  refine ⟨r,hr',br,?_,fun t ht tr => six t (rest t ht tr)⟩
  rw [shape,eq]
  ext x
  have subU : users A S l ⊆ A := filter_subset _ _
  simp only [mem_sdiff]
  have sx : x ∈ users A S l → x ∈ A := fun hx => subU hx
  tauto

theorem pencil_pair_bound {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R : Finset (Finset Point)} (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (sz : l.card = 7)
    {k : Finset Point} (hk : k ∈ R) (sk : k.card = 7) (dis : Disjoint k l) :
    (users A S l).card ≤ 9 := by
  by_contra! many
  obtain ⟨r,_,br,_,six⟩ := pencil_exception h cap cov four three lines count miss force budget hl sz many
  have ne : k ≠ l := by
    intro eq
    rw [eq] at dis
    have a := card_union_of_disjoint dis
    rw [union_idempotent] at a
    omega
  have kr : k ≠ r := by intro eq; rw [eq] at sk; omega
  have sixk := six k (mem_erase.mpr ⟨ne,hk⟩) kr
  rw [sdiff_eq_self_of_disjoint dis] at sixk
  omega

theorem pencil_unique {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R : Finset (Finset Point)} (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (sz : l.card = 7)
    {k : Finset Point} (hk : k ∈ R) (sk : k.card = 7)
    (reuse : ∀ x ∈ R.biUnion id, (S x ∩ R).card ≤ 2 ∧
      ((S x ∩ R).card = 2 → ((S x ∩ R).biUnion id).card = 14))
    (ul : 10 ≤ (users A S l).card) (uk : 10 ≤ (users A S k).card) : k = l := by
  by_contra ne
  obtain ⟨r,_,_,eq,six⟩ := pencil_exception h cap cov four three lines count miss force budget hl sz ul
  obtain ⟨s,_,_,eq',six'⟩ := pencil_exception h cap cov four three lines count miss force budget hk sk uk
  have small : ∃ t ∈ R, t.card < 6 := by
    by_contra! large
    have kr := mem_erase.mpr ⟨ne,hk⟩
    have low : 18 ≤ ∑ t ∈ (R.erase l).erase k, t.card := by
      have a := sum_le_sum (s := (R.erase l).erase k) (f := fun _ => 6)
        (g := fun t => t.card) fun t ht => large t (mem_erase.mp (mem_erase.mp ht).2).2
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem kr,card_erase_of_mem hl,count] at a
      exact a
    have a := sum_erase_add _ (fun t : Finset Point => t.card) kr
    have b := sum_erase_add _ (fun t : Finset Point => t.card) hl
    omega
  obtain ⟨t,ht,st⟩ := small
  have tr : t = r := by
    by_contra no
    have tl : t ≠ l := by intro eq; rw [eq] at st; omega
    have e := six t (mem_erase.mpr ⟨tl,ht⟩) no
    have bnd : (t \ l).card ≤ t.card := card_le_card sdiff_subset
    omega
  have ts : t = s := by
    by_contra no
    have tk : t ≠ k := by intro eq; rw [eq] at st; omega
    have e := six' t (mem_erase.mpr ⟨tk,ht⟩) no
    have bnd : (t \ k).card ≤ t.card := card_le_card sdiff_subset
    omega
  have same : users A S l = users A S k := by rw [eq,eq',← tr,← ts]
  obtain ⟨x,hx,xR⟩ : ∃ x ∈ users A S l, x ∈ R.biUnion id := by
    by_contra! off
    have b := card_le_card (show users A S l ⊆ A \ R.biUnion id from
      fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,off x hx⟩)
    omega
  have xl := (mem_filter.mp hx).2
  rw [same] at hx
  have xk := (mem_filter.mp hx).2
  have sub : ({k,l} : Finset (Finset Point)) ⊆ S x ∩ R := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_inter.mpr ⟨xk,hk⟩
    · rw [mem_singleton.mp hy]
      exact mem_inter.mpr ⟨xl,hl⟩
  have shape := eq_of_subset_of_card_le sub ((reuse x xR).1.trans_eq (card_pair ne).symm)
  have big := (reuse x xR).2 (by rw [← shape,card_pair ne])
  rw [← shape,biUnion_insert,singleton_biUnion] at big
  change (k ∪ l).card = 14 at big
  have d := card_union_add_card_inter k l
  have dis : Disjoint k l := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have bad := pencil_pair_bound h cap cov four three lines count miss force budget hl sz hk sk dis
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

theorem pencil_core {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R : Finset (Finset Point)} (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (sz : l.card = 7)
    {G : Finset (Finset (Finset Point))} (g : G.card = 4) (rg : R ∈ G)
    (families : ∀ Q ∈ G, (∀ t ∈ Q, IsLine A t) ∧ Q.card = 5 ∧ (Q.biUnion id).card = 30)
    (apart : ∀ Q ∈ G, Q ≠ R → Disjoint R Q) (used : 10 ≤ (users A S l).card) :
    let M := fun Q : Finset (Finset Point) => A \ Q.biUnion id
    2 ≤ (users A S l \ G.biUnion M).card ∧
      ∀ Q ∈ G.erase R, (users A S l ∩ M Q).card ≤ 1 := by
  intro M
  have eleven := pencil_many h cap cov four three (lines l hl) sz used
  obtain ⟨r,hr,_,eq,_⟩ := pencil_exception h cap cov four three lines count miss force budget hl sz used
  let U := users A S l
  have size : U.card = 11 := eleven
  have bound (Q) (hq : Q ∈ G.erase R) : (U ∩ M Q).card ≤ 1 := by
    obtain ⟨ne,q⟩ := mem_erase.mp hq
    obtain ⟨lq,cq,nq⟩ := families Q q
    have c := pencil_cross_bound (R := R.erase r) (fun t ht => lines t (mem_erase.mp ht).2)
      lq (Disjoint.mono_left (erase_subset ..) (apart Q q ne))
    rw [card_erase_of_mem (mem_erase.mp hr).2,count,cq] at c
    have lo : Q.biUnion id ⊆ (R.erase r).biUnion id ∩ Q.biUnion id ∪ (U ∩ Q.biUnion id) := by
      intro x hx
      by_cases yes : x ∈ (R.erase r).biUnion id
      · exact mem_union_left _ (mem_inter.mpr ⟨yes,hx⟩)
      obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
      have xu : x ∈ U := by
        unfold U
        rw [eq]
        exact mem_sdiff.mpr ⟨(lq t ht).sub xt,yes⟩
      exact mem_union_right _ (mem_inter.mpr ⟨xu,hx⟩)
    have big := (card_le_card lo).trans (card_union_le _ _)
    have e : U ∩ M Q ⊆ U \ Q.biUnion id := fun _ hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    have a := card_le_card e
    have b := card_sdiff_add_card_inter U (Q.biUnion id)
    omega
  refine ⟨?_,bound⟩
  have ub : (U ∩ G.biUnion M).card ≤ 9 := by
    have sub : U ∩ G.biUnion M ⊆ M R ∪ (G.erase R).biUnion (fun Q => U ∩ M Q) := by
      intro x hx
      obtain ⟨xu,xg⟩ := mem_inter.mp hx
      obtain ⟨q,hq,xq⟩ := mem_biUnion.mp xg
      by_cases e : q = R
      · subst q; exact mem_union_left _ xq
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨e,hq⟩,mem_inter.mpr ⟨xu,xq⟩⟩)
    have a := (card_le_card sub).trans (card_union_le _ _)
    have b : ((G.erase R).biUnion (fun Q => U ∩ M Q)).card ≤ 3 := by
      exact card_biUnion_le.trans ((sum_le_sum bound).trans (by simp [card_erase_of_mem rg,g]))
    change (M R).card = 6 at miss
    omega
  change 2 ≤ (U \ G.biUnion M).card
  have e := card_sdiff_add_card_inter U (G.biUnion M)
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_triple {A : Finset Point}
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {Q : Finset (Finset Point)} (count : Q.card = 5)
    (force : ∀ y ∈ A \ Q.biUnion id, Q ⊆ S y)
    {l : Finset Point} (line : IsLine A l) (hits : 3 ≤ (l ∩ (A \ Q.biUnion id)).card) :
    (A \ Q.biUnion id) \ l ⊆ users A S l := by
  intro y hy
  obtain ⟨ym,yl⟩ := mem_sdiff.mp hy
  have ya := (mem_sdiff.mp ym).1
  have cy := cov y ya
  refine mem_filter.mpr ⟨ya,?_⟩
  by_contra no
  have sub : l ∩ (A \ Q.biUnion id) ⊆ (S y \ Q).biUnion (fun t => t ∩ l) := by
    intro x hx
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    obtain ⟨xa,xq⟩ := mem_sdiff.mp xm
    have xs : x ∈ (S y).biUnion id := by
      rw [cy.2.2]
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,xa⟩
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xs
    have off : t ∉ Q := fun tq => xq (mem_biUnion.mpr ⟨t,tq,xt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,off⟩,mem_inter.mpr ⟨xt,xl⟩⟩
  have small (t) (ht : t ∈ S y \ Q) : (t ∩ l).card ≤ 1 :=
    (cy.2.1 t (mem_sdiff.mp ht).1).overlap line (by
      intro e
      exact no (e ▸ (mem_sdiff.mp ht).1))
  have bad := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum small))
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (force y ym),count,cy.1] at bad
  omega
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

theorem pencil_nine {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R : Finset (Finset Point)} (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (sz : l.card = 7)
    {G : Finset (Finset (Finset Point))} (g : G.card = 4) (rg : R ∈ G)
    (families : ∀ Q ∈ G, (∀ t ∈ Q, IsLine A t) ∧ Q.card = 5 ∧ (Q.biUnion id).card = 30)
    (apart : ∀ Q ∈ G, Q ≠ R → Disjoint R Q)
    (force' : ∀ Q ∈ G, ∀ y ∈ A \ Q.biUnion id, Q ⊆ S y)
    (short : ∀ Q ∈ G, (l ∩ (A \ Q.biUnion id)).card ≤ 3)
    {Q : Finset (Finset Point)} (q : Q ∈ G) (ne : Q ≠ R) (sep : Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (hits : 3 ≤ (l ∩ (A \ Q.biUnion id)).card) :
    (users A S l).card = 9 ∧ users A S l = (A \ R.biUnion id) ∪ ((A \ Q.biUnion id) \ l) := by
  let M := A \ Q.biUnion id
  let B := A \ R.biUnion id
  obtain ⟨lq,cq,uq⟩ := families Q q
  have n : M.card = 6 := by
    have sub : Q.biUnion id ⊆ A := by
      intro x hx
      obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
      exact (lq t ht).sub xt
    unfold M
    rw [card_sdiff_of_subset sub,uq]
    have szA : A.card = 36 := h.1
    omega
  have e : (M \ l).card = 3 := by
    have d := card_sdiff_add_card_inter M l
    rw [inter_comm M l] at d
    have a := short Q q
    change 3 ≤ (l ∩ M).card at hits
    change (l ∩ M).card ≤ 3 at a
    omega
  have inc := pencil_triple cov cq (force' Q q) (lines l hl) hits
  have good : B ∪ (M \ l) ⊆ users A S l := by
    refine union_subset (fun y hy => ?_) inc
    exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1, force y hy hl⟩
  have total : (B ∪ (M \ l)).card = 9 := by
    have d : Disjoint B (M \ l) := Disjoint.mono_right sdiff_subset sep
    rw [card_union_of_disjoint d,e]
    change B.card = 6 at miss
    omega
  have upper : (users A S l).card ≤ 9 := by
    by_contra! many
    have few := (pencil_core h cap cov four three lines count miss force budget hl sz g rg families
      apart many).2 Q (mem_erase.mpr ⟨ne,q⟩)
    have sub : M \ l ⊆ users A S l ∩ M := fun _ hx =>
      mem_inter.mpr ⟨inc hx,(mem_sdiff.mp hx).1⟩
    have a := (card_le_card sub).trans few
    omega
  have eq := eq_of_subset_of_card_le good (upper.trans_eq total.symm)
  exact ⟨eq ▸ total,eq.symm⟩

theorem pencil_disjoint {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {R : Finset (Finset Point)} (lines : ∀ t ∈ R, IsLine A t) (count : R.card = 5)
    (miss : (A \ R.biUnion id).card = 6) (force : ∀ y ∈ A \ R.biUnion id, R ⊆ S y)
    (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (sz : l.card = 7)
    {G : Finset (Finset (Finset Point))} (g : G.card = 4) (rg : R ∈ G)
    (families : ∀ Q ∈ G, (∀ t ∈ Q, IsLine A t) ∧ Q.card = 5 ∧ (Q.biUnion id).card = 30)
    (apart : ∀ Q ∈ G, Q ≠ R → Disjoint R Q)
    (force' : ∀ Q ∈ G, ∀ y ∈ A \ Q.biUnion id, Q ⊆ S y)
    (short : ∀ Q ∈ G, (l ∩ (A \ Q.biUnion id)).card ≤ 3)
    {Q : Finset (Finset Point)} (q : Q ∈ G) (ne : Q ≠ R) (sep : Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    {k : Finset Point} (hk : k ∈ Q) (dis : Disjoint k l) :
    (users A S l).card = 9 ∧ users A S l = (A \ R.biUnion id) ∪ ((A \ Q.biUnion id) \ l) := by
  apply pencil_nine h cap cov four three lines count miss force budget hl sz g rg families apart force' short q ne sep
  obtain ⟨lq,cq,_⟩ := families Q q
  have out : l ∉ Q := fun a => disjoint_left.mp (apart Q q ne) hl a
  have sub : l ∩ Q.biUnion id ⊆ l ∩ (Q.erase k).biUnion id := by
    intro x hx
    obtain ⟨xl,xq⟩ := mem_inter.mp hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xq
    have tk : t ≠ k := by
      intro e
      subst t
      exact disjoint_left.mp dis xt xl
    exact mem_inter.mpr ⟨xl,mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tk,ht⟩,xt⟩⟩
  have n := pencil_cross_bound (R := {l}) (fun t ht => by rw [mem_singleton.mp ht]; exact lines l hl)
    (Q := Q.erase k) (fun t ht => lq _ (mem_erase.mp ht).2)
    (disjoint_singleton_left.mpr (fun h => out (mem_erase.mp h).2))
  rw [singleton_biUnion,card_singleton,card_erase_of_mem hk,cq] at n
  have low := (card_le_card sub).trans n
  have eq : l ∩ (A \ Q.biUnion id) = l \ Q.biUnion id := by
    ext x
    simp only [mem_inter,mem_sdiff]
    have inc : x ∈ l → x ∈ A := fun a => (lines l hl).sub a
    tauto
  rw [eq]
  have z := card_sdiff_add_card_inter l (Q.biUnion id)
  omega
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

theorem seven_pair {D : Finset (Finset α)} {X Z : Finset α} {S : α → Finset (Finset α)}
    (zx : Z ⊆ X) (zd : Z ⊆ D.biUnion id)
    (sub : ∀ l ∈ D, l ⊆ X)
    (small : ∀ b ∈ D, b.card = 7 → (Z ∩ b).card ≤ 1)
    (cov : ∀ x ∈ Z, (S x).card = 7 ∧ (S x).biUnion id = X.erase x)
    (meet : ∀ x ∈ Z, ∀ b ∈ D, ∀ l ∈ S x, b ≠ l → (b ∩ l).card ≤ 1)
    (unique : ∀ W ⊆ D, W.card = 2 → (W.biUnion id).card = 14 →
      ((X.filter fun x => W ⊆ S x) ∩ D.biUnion id).card ≤ 1)
    {a b : Finset α} (ad : a ∈ D) (bd : b ∈ D)
    (sa : a.card = 7) (sb : b.card = 7) (ab : Disjoint a b) :
    let J := (X.filter fun x => ({a,b} : Finset (Finset α)) ⊆ S x) ∩ D.biUnion id
    J.card ≤ 1 ∧ (Z.filter fun x => a ∈ S x) ⊆ J ∪ (Z ∩ b) ∧
    (Z.filter fun x => a ∈ S x).card ≤ 2 := by
  intro J
  have ne : a ≠ b := by
    rintro rfl
    have := disjoint_self.mp ab
    simp [this] at sa
  have cj : J.card ≤ 1 := by
    apply unique _ (insert_subset ad (singleton_subset_iff.mpr bd)) (by simp [ne])
    rw [biUnion_insert,singleton_biUnion,id_eq,id_eq,card_union_of_disjoint ab,sa,sb]
  have incl : (Z.filter fun x => a ∈ S x) ⊆ J ∪ (Z ∩ b) := by
    intro x hx
    obtain ⟨xz,u⟩ := mem_filter.mp hx
    by_cases v : b ∈ S x
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨zx xz,
        insert_subset u (singleton_subset_iff.mpr v)⟩,zd xz⟩)
    have xb := avoid_seven (sub b bd) sb (cov x xz).1 (cov x xz).2 u
      (fun l hl => meet x xz b bd l hl (fun e => v (e.symm ▸ hl))) ab
    exact mem_union_right _ (mem_inter.mpr ⟨xz,xb⟩)
  exact ⟨cj,incl,(card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add cj (small b bd sb)))⟩

theorem isolated {D : Finset (Finset α)}
    (total : (∑ l ∈ D, l.card) ≤ (D.biUnion id).card + 1)
    {a b c : Finset α} (ad : a ∈ D) (bd : b ∈ D) (cd : c ∈ D)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hit : ¬ Disjoint a b) :
    Disjoint a c := by
  by_contra bad
  have s : ({b,c} : Finset (Finset α)) ⊆ D := insert_subset bd (singleton_subset_iff.mpr cd)
  have n : a ∉ ({b,c} : Finset (Finset α)) := by simp [ab,ac]
  have h := charges s (by
    intro t ht
    refine ⟨a,ad,n,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact fun dj => hit dj.symm
    · exact fun dj => bad dj.symm)
  rw [card_insert_of_notMem (by simp [bc]),card_singleton] at h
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
namespace FourGrid
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]
def FullRow (Z : Finset α) (D : Finset (Finset α)) : Prop :=
  ∃ l ∈ D, (l ∩ Z).card = 5
def Fork (Z : Finset α) (D : Finset (Finset α)) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ a.card = 7 ∧ b.card = 7 ∧
    ∃ p ∈ Z, p ∈ a ∧ p ∈ b

theorem fork_forbids {D : Finset (Finset α)} {Z c : Finset α}
    (size : D.card = 5) (cover : Z ⊆ D.biUnion id)
    (small : ∀ a ∈ D, a.card = 7 → (Z ∩ a).card ≤ 1)
    (double : Fork Z D)
    (meet : ∀ a ∈ D, (c ∩ a).card ≤ 1) (five : (c ∩ Z).card = 5) : False := by
  obtain ⟨a,ad,b,bd,ne,sa,sb,p,pz,pa,pb⟩ := double
  let J : Finset (Finset α) := {a,b}
  have jd : J ⊆ D := insert_subset ad (singleton_subset_iff.mpr bd)
  have two : J.card = 2 := by simp [J,ne]
  have sm (l) (hl : l ∈ J) : (Z ∩ l).card ≤ 1 := by
    rcases mem_insert.mp hl with rfl|h
    · exact small _ ad sa
    obtain rfl := mem_singleton.mp h
    exact small _ bd sb
  have one : Z ∩ J.biUnion id ⊆ ({p} : Finset α) := by
    intro x hx
    obtain ⟨xz,xj⟩ := mem_inter.mp hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp xj
    have pl : p ∈ l := by
      rcases mem_insert.mp hl with rfl|h
      · exact pa
      exact (mem_singleton.mp h).symm ▸ pb
    exact mem_singleton.mpr (card_le_one.mp (sm l hl) x (mem_inter.mpr ⟨xz,xl⟩)
      p (mem_inter.mpr ⟨pz,pl⟩))
  have lo := (forced size cover jd sm).2 c meet
  have hi := card_le_card (show c ∩ (Z ∩ J.biUnion id) ⊆ {p} from inter_subset_right.trans one)
  rw [card_singleton] at hi
  omega

theorem fork_charge {D E : Finset (Finset α)} {Z : Finset α}
    (zd : Z ⊆ D.biUnion id) (hd : Fork Z E) :
    1 ≤ ∑ x ∈ D.biUnion id, ((E.filter fun l => x ∈ l).card - 1) := by
  obtain ⟨a,ae,b,be,ne,_,_,p,pz,pa,pb⟩ := hd
  have two : 1 < (E.filter fun l => p ∈ l).card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ae,pa⟩,b,mem_filter.mpr ⟨be,pb⟩,ne⟩
  exact le_trans (show 1 ≤ (E.filter fun l => p ∈ l).card - 1 by omega)
    (single_le_sum (f := fun x => (E.filter fun l => x ∈ l).card - 1)
      (fun _ _ => Nat.zero_le _) (zd pz))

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

theorem grid_cost_plus (gc : IsGC 7 X) (cap : Capped X 7)
    (flat : ∀ a b c, IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (low : ∀ W : Finset (Finset Point), (∀ t ∈ W, IsLine X t) → W.card ≤ 4 →
      (W.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (zx : Z ⊆ X) (zd : Z ⊆ D.biUnion id)
    (lines : ∀ l ∈ D, IsLine X l) (size : D.card = 5) (full : (D.biUnion id).card = 30)
    (priv : ∀ t ∈ D, 5 ≤ (t \ (D.erase t).biUnion id).card)
    (force : ∀ y ∈ X \ D.biUnion id, D ⊆ S y)
    (small : ∀ l ∈ D, l.card = 7 → (l ∩ Z).card ≤ 1)
    (sixZ : ∀ l ∈ D, l.card = 6 → (l ∩ Z).card ≤ 3)
    (active : ∀ l ∈ D, l.card = 6 → ∀ x ∈ Z, l ∈ S x → (l ∩ Z).card = 3)
    (zs : Z.card = 12) (B : Prop) [Decidable B]
    (external : B → (D.filter fun l => l.card = 7).card = 0 →
      ∃ c : Finset Point, (∀ a ∈ D, (c ∩ a).card ≤ 1) ∧ (c ∩ Z).card = 5)
    (per : (∑ l ∈ D, l.card) ≤ 31) :
    let k := (D.filter fun l => l.card = 7).card
    let f := fun l : Finset Point => (Z.filter fun x => l ∈ S x).card
    let t := ∑ l ∈ D, f l
    k ≤ 2 →
    t + (if B ∧ k = 0 then 1 else 0) ≤ 4 + k + (if k = 2 then 1 else 0) +
      (if FullRow Z D then 1 else 0) + (if Fork Z D then 1 else 0) ∧
    (∑ l ∈ D.filter (fun l => l.card = 7), f l) + 2 * (∑ l ∈ D, l.card) ≤ 5 * k + 60 ∧
    (∑ l ∈ D.filter (fun l => l.card = 7), f l) + (∑ l ∈ D, l.card) ≤
      4 * k + (if FullRow Z D then 1 else 0) + 30 := by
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
  have qsmall : (if FullRow Z D then 1 else 0) ≤ 1 := by split_ifs <;> omega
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
  have usersLower (l) (ld : l ∈ D) : 6 + f l ≤ (users X S l).card := by
    have sub : (X \ D.biUnion id) ∪ (Z.filter fun x => l ∈ S x) ⊆ users X S l :=
      union_subset (fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,force y hy ld⟩)
        (fun y hy => mem_filter.mpr ⟨zx (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have n := card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr
      (fun x hx hz => (mem_sdiff.mp hx).2 (zd (mem_filter.mp hz).1))),miss] at n
    exact n
  have row (l) (ld : l ∈ D) (seven : l.card = 7) (many : 4 ≤ f l) :
      ∃ b ∈ D, b.card = 5 ∧ f l ≤ (b ∩ Z).card := by
    have ll := usersLower l ld
    obtain ⟨b,hb,sb,eq,_⟩ := pencil_exception gc cap cov low flat lines size miss force per
      ld seven (by omega)
    have incl : (Z.filter fun x => l ∈ S x) ⊆ b ∩ Z := by
      intro x hx
      obtain ⟨xz,u⟩ := mem_filter.mp hx
      have xu : x ∈ users X S l := mem_filter.mpr ⟨zx xz,u⟩
      rw [eq] at xu
      obtain ⟨c,hc,xc⟩ := mem_biUnion.mp (zd xz)
      have same : c = b := by
        by_contra n
        exact (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨n,hc⟩,xc⟩)
      subst c
      exact mem_inter.mpr ⟨xc,xz⟩
    have sz : f l ≤ (b ∩ Z).card := card_le_card incl
    have bd := (mem_erase.mp hb).2
    have lo := min b bd
    have no : b.card ≠ 6 := fun h => (show ¬ 4 ≤ 3 by decide)
      (many.trans (sz.trans (sixZ b bd h)))
    exact ⟨b,bd,by omega,sz⟩
  have top (l) (ld : l ∈ D) (seven : l.card = 7) :
      f l ≤ 4 + (if FullRow Z D then 1 else 0) := by
    have hi := (fs l ld).2.2 seven
    by_cases h : FullRow Z D
    · rw [if_pos h]; exact hi
    rw [if_neg h]
    by_contra! big
    obtain ⟨b,bd,five,n⟩ := row l ld seven (by omega)
    have := card_le_card (show b ∩ Z ⊆ b from inter_subset_left)
    exact h ⟨b,bd,by omega⟩
  by_cases zero : k = 0
  · have upper (a) (ad : a ∈ D) : a.card ≤ 6 := by
      have hi := (lines a ad).le cap
      by_contra! n
      have pos : 0 < K.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ad,by omega⟩⟩
      omega
    have sm := sum_le_sum upper
    rw [sum_const,smul_eq_mul,size] at sm
    have z : (∑ l ∈ D.filter (fun l => l.card = 7), f l) ≤ 0 := by
      change (∑ l ∈ K, f l) ≤ 0
      omega
    have use (l) (hl : l ∈ U) : (l ∩ Z).card = 3 := by
      obtain ⟨ld,six,x,xz,u⟩ := mem_filter.mp hl
      exact active l ld six x xz u
    obtain ⟨a,b⟩ := no_sevens size full zd zs upper ud use
    by_cases v : B
    · obtain ⟨c,hc,sc⟩ := external v zero
      have := b c hc sc
      split_ifs <;> omega
    rw [if_neg (show ¬ (B ∧ k = 0) from fun h => v h.1)]
    omega
  rw [if_neg (show ¬ (B ∧ k = 0) from fun h => zero h.2),add_zero]
  by_cases one : k = 1
  · obtain ⟨a,eq⟩ := card_eq_one.mp (kc.trans one)
    obtain ⟨ad,sa⟩ := mem_filter.mp (show a ∈ K by rw [eq];simp)
    have fa := top a ad sa
    have u := cost.1 one.ge
    have ka : (∑ l ∈ D.filter (fun l => l.card = 7), f l) = f a := by
      change (∑ l ∈ K, f l) = _
      rw [eq,sum_singleton]
    rw [ka]
    rw [eq,sum_singleton] at totalUses
    by_cases many : 4 ≤ f a
    · obtain ⟨b,bd,five,_⟩ := row a ad sa many
      have ba : b ≠ a := by rintro rfl; omega
      have be := mem_erase.mpr ⟨ba,bd⟩
      have rest (l) (hl : l ∈ (D.erase a).erase b) : l.card ≤ 6 := by
        obtain ⟨la,ld⟩ := mem_erase.mp (mem_erase.mp hl).2
        have c := (lines l ld).le cap
        by_contra! high
        have lk : l ∈ K := mem_filter.mpr ⟨ld,by omega⟩
        rw [eq] at lk
        exact la (mem_singleton.mp lk)
      have sz := sum_le_sum rest
      rw [sum_const,smul_eq_mul,card_erase_of_mem be,card_erase_of_mem ad,size] at sz
      have p := add_sum_erase D (fun l => l.card) ad
      have q := add_sum_erase (D.erase a) (fun l => l.card) be
      unfold e at *
      omega
    omega
  have two : k = 2 := by omega
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (kc.trans two)
  obtain ⟨ad,sa⟩ := mem_filter.mp (show a ∈ K by rw [eq];simp)
  obtain ⟨bd,sb'⟩ := mem_filter.mp (show b ∈ K by rw [eq];simp)
  have aa := usersLower a ad
  have bb := usersLower b bd
  have fa := top a ad sa
  have fb := top b bd sb'
  have oneSmall : f a ≤ 3 ∨ f b ≤ 3 := by
    by_contra! n
    exact ab (pencil_unique gc cap cov low flat lines size miss force per bd sb' ad sa
      thinAll (by omega) (by omega))
  have u := cost.2.1 two.ge
  have kab : (∑ l ∈ D.filter (fun l => l.card = 7), f l) = f a + f b := by
    change (∑ l ∈ K, f l) = _
    rw [eq,sum_insert (by simp [ab]),sum_singleton]
  rw [kab]
  rw [eq,sum_insert (by simp [ab]),sum_singleton] at totalUses
  by_cases dj : Disjoint a b
  · have fa' : f a ≤ 2 := (seven_pair zx zd sb small' sc meet
      (fun _ => poly_pair_unique gc cap cov flat lines size priv miss force) ad bd sa sb' dj).2.2
    have fb' : f b ≤ 2 := (seven_pair zx zd sb small' sc meet
      (fun _ => poly_pair_unique gc cap cov flat lines size priv miss force) bd ad sb' sa dj.symm).2.2
    omega
  have fork : U.Nonempty → Fork Z D := by
    rintro ⟨l,hl⟩
    obtain ⟨ld,six,x,xz,used⟩ := mem_filter.mp hl
    have al : a ≠ l := by rintro rfl; omega
    have bl : b ≠ l := by rintro rfl; omega
    have sub := six_alone (fun l hl => (lines l hl).le cap) (thin x xz) ld used six
    have upper : (∑ l ∈ D, l.card) ≤ (D.biUnion id).card + 1 := by omega
    have ap := isolated upper ad bd ld ab al bl dj
    have bp := isolated upper bd ad ld ab.symm bl al (fun h => dj h.symm)
    have xa := avoid_seven (sb a ad) sa (sc x xz).1 (sc x xz).2 used
      (fun l' hl' => meet x xz a ad l' hl' (fun h => sub a ad al (h.symm ▸ hl'))) ap.symm
    have xb := avoid_seven (sb b bd) sb' (sc x xz).1 (sc x xz).2 used
      (fun l' hl' => meet x xz b bd l' hl' (fun h => sub b bd bl (h.symm ▸ hl'))) bp.symm
    exact ⟨a,ad,b,bd,ab,sa,sb',x,xz,xa,xb⟩
  rw [if_pos two]
  by_cases p : U.Nonempty
  · rw [if_pos (fork p)]
    omega
  have zz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp p)
  omega
end OMA.S_g_gasca_maeztu_7
end

section
open Finset
open scoped Classical
namespace FourGrid

theorem card_indicator {α : Type} [DecidableEq α] {G A : Finset α} (sub : A ⊆ G) :
    (∑ i ∈ G, if i ∈ A then 1 else 0) = A.card := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_one]

theorem global_budget {α : Type} [DecidableEq α] {G C R : Finset α} {k t : α → ℕ}
    (g : G.card = 4) (few : (∑ D ∈ G, k D) ≤ 5)
    (upper : ∀ D ∈ G, k D ≤ 2) (cs : C ⊆ G) (rs : R ⊆ G) (rc : R.card ≤ 1)
    (r2 : ∀ D ∈ R, k D = 2)
    (no : ∀ D ∈ R, ∀ E ∈ C, D = E)
    (one : ∀ D ∈ G, k D = 2 → (C.erase D).card ≤ 1)
    (weight : ∀ D ∈ G, t D + (if C.Nonempty ∧ k D = 0 then 1 else 0) ≤
      4 + k D + (if k D = 2 then 1 else 0) +
      (if D ∈ C then 1 else 0) + (if D ∈ R then 1 else 0)) :
    (∑ D ∈ G, t D) ≤ 24 := by
  let B := G.filter fun D => k D = 2
  let A := G.filter fun D => C.Nonempty ∧ k D = 0
  have f := sum_le_sum weight
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    card_indicator cs,card_indicator rs,sum_const,smul_eq_mul,g,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at f
  change (∑ D ∈ G, t D) + A.card ≤ 4 * 4 + (∑ D ∈ G, k D) + B.card + C.card + R.card at f
  have two : 2 * B.card ≤ ∑ D ∈ G, k D := by
    have lo : (∑ _D ∈ B, 2) ≤ ∑ D ∈ B, k D :=
      sum_le_sum fun _ hd => (mem_filter.mp hd).2.ge
    rw [sum_const,smul_eq_mul,mul_comm] at lo
    exact lo.trans (sum_le_sum_of_subset (filter_subset _ _))
  by_cases has : B.Nonempty
  · obtain ⟨d,hd⟩ := has
    have bound : C.card + R.card ≤ 2 := by
      by_cases r : R.Nonempty
      · obtain ⟨x,hx⟩ := r
        have c : C.card ≤ 1 := card_le_one.mpr (fun e he j hj =>
          (no x hx e he).symm.trans (no x hx j hj))
        omega
      have z := not_nonempty_iff_eq_empty.mp r
      have e := one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
      have := card_le_card (show C ⊆ insert d (C.erase d) from
        fun y hy => by by_cases h : y = d
                       · exact mem_insert.mpr (Or.inl h)
                       · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hy⟩)))
      have := card_insert_le d (C.erase d)
      rw [z,card_empty]
      omega
    by_cases nz : C.Nonempty
    · have step (D) (_ : D ∈ G) :
          1 + (if k D = 2 then 1 else 0) ≤ k D + (if C.Nonempty ∧ k D = 0 then 1 else 0) := by
        simp only [nz,true_and]
        split_ifs <;> omega
      have more := sum_le_sum step
      rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,g,← sum_filter,
        ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at more
      change 4 + B.card ≤ (∑ D ∈ G, k D) + A.card at more
      omega
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
    omega
  have z := not_nonempty_iff_eq_empty.mp has
  have r : R = ∅ := eq_empty_of_forall_notMem fun D hd =>
    has ⟨D,mem_filter.mpr ⟨rs hd,r2 D hd⟩⟩
  rw [z,r,card_empty] at f
  have small : (∑ D ∈ G, k D) ≤ G.card := by
    have le (D) (hd : D ∈ G) : k D ≤ 1 := by
      have low : k D ≠ 2 := fun e => has ⟨D,mem_filter.mpr ⟨hd,e⟩⟩
      have := upper D hd
      omega
    simpa using sum_le_sum le
  have := card_le_card cs
  omega
end FourGrid
end

section
open Finset
open scoped Classical
namespace FourGrid

theorem at_most_three {α : Type} [DecidableEq α] {Z : Finset α}
    (zs : Z.card = 12) {C : Finset (Finset (Finset α))} (four : C.card ≤ 4)
    (own : ∀ D ∈ C, FullRow Z D)
    (meet : ∀ D ∈ C, ∀ E ∈ C, D ≠ E → ∀ a ∈ D, ∀ b ∈ E, (a ∩ b).card ≤ 1) :
    C.card ≤ 3 := by
  by_contra! bad
  obtain ⟨D,d⟩ := card_pos.mp (show 0 < C.card by omega)
  have sz : (C.erase D).card = 3 := by rw [card_erase_of_mem d];omega
  obtain ⟨A,B,E,ab,ae,be,eq⟩ := card_eq_three.mp sz
  obtain ⟨ad,ac⟩ := mem_erase.mp (show A ∈ C.erase D by rw [eq];simp)
  obtain ⟨bd,bc⟩ := mem_erase.mp (show B ∈ C.erase D by rw [eq];simp)
  obtain ⟨ed,ec⟩ := mem_erase.mp (show E ∈ C.erase D by rw [eq];simp)
  have pick (R) (hr : R ∈ C) : ∃ s : Finset α, s ⊆ Z ∧ s.card = 5 ∧ ∃ l ∈ R, s ⊆ l := by
    obtain ⟨l,hl,h⟩ := own R hr
    exact ⟨l ∩ Z,inter_subset_right,h,l,hl,inter_subset_left⟩
  choose! c hc using pick
  have single (R) (hr : R ∈ C) (S) (hs : S ∈ C) (ne : R ≠ S) : (c R ∩ c S).card ≤ 1 := by
    obtain ⟨l,hl,a⟩ := (hc R hr).2.2
    obtain ⟨m,hm,b⟩ := (hc S hs).2.2
    exact (card_le_card (inter_subset_inter a b)).trans (meet R hr S hs ne l hl m hm)
  have top := card_le_card (union_subset (hc D d).1
    (union_subset (hc E ec).1 (union_subset (hc A ac).1 (hc B bc).1)))
  have two : (c E ∩ (c A ∪ c B)).card ≤ 2 := by
    rw [inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (single E ec A ac ae.symm) (single E ec B bc be.symm))
  have three : (c D ∩ (c E ∪ (c A ∪ c B))).card ≤ 3 := by
    rw [inter_union_distrib_left,inter_union_distrib_left]
    exact (card_union_le ..).trans (Nat.add_le_add (single D d E ec ed.symm) ((card_union_le ..).trans
      (Nat.add_le_add (single D d A ac ad.symm) (single D d B bc bd.symm))))
  have sa := (hc A ac).2.1
  have sb := (hc B bc).2.1
  have se := (hc E ec).2.1
  have sd := (hc D d).2.1
  have := single A ac B bc ab
  have := card_union_add_card_inter (c A) (c B)
  have := card_union_add_card_inter (c E) (c A ∪ c B)
  have := card_union_add_card_inter (c D) (c E ∪ (c A ∪ c B))
  omega

theorem global_refined {α : Type} [DecidableEq α] {G C R : Finset α} {k t : α → ℕ}
    (g : G.card = 4) (few : (∑ D ∈ G, k D) ≤ 5)
    (upper : ∀ D ∈ G, k D ≤ 2) (cs : C ⊆ G) (tiny : C.card ≤ 3) (rs : R ⊆ G) (rc : R.card ≤ 1)
    (r2 : ∀ D ∈ R, k D = 2)
    (no : ∀ D ∈ R, ∀ E ∈ C, D = E)
    (one : ∀ D ∈ G, k D = 2 → (C.erase D).card ≤ 1)
    (weight : ∀ D ∈ G, t D + (if C.Nonempty ∧ k D = 0 then 1 else 0) ≤
      4 + k D + (if k D = 2 then 1 else 0) +
      (if D ∈ C then 1 else 0) + (if D ∈ R then 1 else 0)) :
    (∑ D ∈ G, t D) ≤ 16 + 2 * (∑ D ∈ G, k D) ∧
    2 * (∑ D ∈ G, t D) ≤ 34 + 3 * (∑ D ∈ G, k D) ∧
    ((∑ D ∈ G, k D) = 1 → (∑ D ∈ G, t D) ≤ 17) := by
  let B := G.filter fun D => k D = 2
  let A := G.filter fun D => C.Nonempty ∧ k D = 0
  have f := sum_le_sum weight
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    card_indicator cs,card_indicator rs,sum_const,smul_eq_mul,g,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at f
  change (∑ D ∈ G, t D) + A.card ≤ 4 * 4 + (∑ D ∈ G, k D) + B.card + C.card + R.card at f
  have two : 2 * B.card ≤ ∑ D ∈ G, k D := by
    have lo : (∑ _D ∈ B, 2) ≤ ∑ D ∈ B, k D :=
      sum_le_sum fun _ hd => (mem_filter.mp hd).2.ge
    rw [sum_const,smul_eq_mul,mul_comm] at lo
    exact lo.trans (sum_le_sum_of_subset (filter_subset _ _))
  have two_plus (h : B.Nonempty) : 2 ≤ ∑ D ∈ G, k D := by
    have pos := card_pos.mpr h
    omega
  by_cases has : B.Nonempty
  · have large := two_plus has
    obtain ⟨d,hd⟩ := has
    have bound : C.card + R.card ≤ 2 := by
      by_cases r : R.Nonempty
      · obtain ⟨x,hx⟩ := r
        have c : C.card ≤ 1 := card_le_one.mpr (fun e he j hj =>
          (no x hx e he).symm.trans (no x hx j hj))
        omega
      have z := not_nonempty_iff_eq_empty.mp r
      have e := one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
      have := card_le_card (show C ⊆ insert d (C.erase d) from
        fun y hy => by by_cases h : y = d
                       · exact mem_insert.mpr (Or.inl h)
                       · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hy⟩)))
      have := card_insert_le d (C.erase d)
      rw [z,card_empty]
      omega
    by_cases nz : C.Nonempty
    · have step (D) (_ : D ∈ G) :
          1 + (if k D = 2 then 1 else 0) ≤ k D + (if C.Nonempty ∧ k D = 0 then 1 else 0) := by
        simp only [nz,true_and]
        split_ifs <;> omega
      have more := sum_le_sum step
      rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,g,← sum_filter,
        ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at more
      change 4 + B.card ≤ (∑ D ∈ G, k D) + A.card at more
      omega
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
    omega
  have z := not_nonempty_iff_eq_empty.mp has
  have r : R = ∅ := eq_empty_of_forall_notMem fun D hd =>
    has ⟨D,mem_filter.mpr ⟨rs hd,r2 D hd⟩⟩
  rw [z,r,card_empty] at f
  have small : (∑ D ∈ G, k D) ≤ G.card := by
    have le (D) (hd : D ∈ G) : k D ≤ 1 := by
      have low : k D ≠ 2 := fun e => has ⟨D,mem_filter.mpr ⟨hd,e⟩⟩
      have := upper D hd
      omega
    simpa using sum_le_sum le
  by_cases nz : C.Nonempty
  · have step (D) (_ : D ∈ G) : 1 ≤ k D + (if C.Nonempty ∧ k D = 0 then 1 else 0) := by
      simp only [nz,true_and]
      split_ifs <;> omega
    have more := sum_le_sum step
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,g,← sum_filter,sum_const,
      smul_eq_mul,mul_one] at more
    change 4 ≤ (∑ D ∈ G, k D) + A.card at more
    omega
  rw [not_nonempty_iff_eq_empty.mp nz,card_empty] at f
  omega
end FourGrid
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset FourGrid
open scoped Classical

theorem grid_pressure_plus (X : Finset Point) (gc : IsGC 7 X)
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
    (pair : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card-1)) +
      (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card-1)) +
      ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1)
    (S : Point → Finset (Finset Point)) (cov : ∀ x ∈ X, IsCover X x (S x))
    (force : ∀ R ∈ G, ∀ y ∈ X \ R.biUnion id, R ⊆ S y)
    (per : ∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 31) :
    let Z := X \ G.biUnion fun R => X \ R.biUnion id
    let F := G.biUnion id
    let L := F.filter fun l => l.card = 7
    let T := ∑ x ∈ Z, (S x \ F).card
    let N := ∑ D ∈ G, ∑ l ∈ D, l.card
    let U := ∑ x ∈ Z, (S x ∩ L).card
    Z.card = 12 →
    (∀ l, IsLine X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
    L.card ≤ 5 → (∀ D ∈ G, (L ∩ D).card ≤ 2) →
    60 ≤ T ∧ 68 ≤ T + 2 * L.card ∧ 134 ≤ 2 * T + 3 * L.card ∧
      (L.card = 1 → 67 ≤ T) ∧ 65 ≤ T + L.card ∧
    U + 2 * N ≤ 5 * L.card + 240 ∧ U + N ≤ 4 * L.card + 123 := by
  intro Z F L T N U zs lim lm upper
  let f := fun l : Finset Point => (Z.filter fun x => l ∈ S x).card
  let k := fun D : Finset (Finset Point) => (D.filter fun l => l.card = 7).card
  let t := fun D : Finset (Finset Point) => ∑ l ∈ D, f l
  let C := G.filter (FullRow Z)
  let R := G.filter (Fork Z)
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
  have other (E) (he : E ∈ C) (D) (hd : D ∈ G) (ne : E ≠ D) :
      ∃ c ∈ E, (∀ a ∈ D, (c ∩ a).card ≤ 1) ∧ (c ∩ Z).card = 5 := by
    obtain ⟨eg,c,ce,five⟩ := mem_filter.mp he
    exact ⟨c,ce,fun a ad => ((fam E eg).1 c ce).overlap ((fam D hd).1 a ad)
      (fun e => disjoint_left.mp (sep E eg D hd ne) ce (e.symm ▸ ad)),five⟩
  have no (D) (hd : D ∈ R) (E) (he : E ∈ C) : D = E := by
    by_contra ne
    obtain ⟨dg,fork⟩ := mem_filter.mp hd
    obtain ⟨c,_,meet,five⟩ := other E he D dg (Ne.symm ne)
    exact fork_forbids (fam D dg).2.1 (zd D dg)
      (fun a ha sa => by rw [inter_comm];exact small D dg a ha sa) fork meet five
  have unique : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro D hd E he
    obtain ⟨dg,fd⟩ := mem_filter.mp hd
    obtain ⟨eg,fe⟩ := mem_filter.mp he
    by_contra ne
    have p := pair D dg E eg ne
    have := fork_charge (zd D dg) fe
    have := fork_charge (zd E eg) fd
    omega
  have r2 (D) (hd : D ∈ R) : k D = 2 := by
    obtain ⟨dg,a,ad,b,bd,ab,sa,sb,_⟩ := mem_filter.mp hd
    have two : 1 < k D := one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨ad,sa⟩,b,mem_filter.mpr ⟨bd,sb⟩,ab⟩
    have := smallK D dg
    omega
  have one (D) (hd : D ∈ G) (two : k D = 2) : (C.erase D).card ≤ 1 := by
    apply card_le_one.mpr
    intro E he Q hq
    obtain ⟨ed,ec⟩ := mem_erase.mp he
    obtain ⟨qd,qc⟩ := mem_erase.mp hq
    obtain ⟨a,ae,ma,sa⟩ := other E ec D hd ed
    obtain ⟨b,bq,mb,sb⟩ := other Q qc D hd qd
    have eg := (mem_filter.mp ec).1
    have qg := (mem_filter.mp qc).1
    by_contra ne
    have ab := ((fam E eg).1 a ae).overlap ((fam Q qg).1 b bq)
      (fun e => disjoint_left.mp (sep E eg Q qg ne) ae (e.symm ▸ bq))
    have h := FourGrid.pair (fam D hd).2.1 (zd D hd)
      (filter_subset (fun l : Finset Point => l.card = 7) D)
      (fun l hl => by rw [inter_comm];exact small D hd l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
      ma mb ab
    change (a ∩ Z).card + (b ∩ Z).card + k D ≤ 11 at h
    omega
  let u := fun D : Finset (Finset Point) =>
    ∑ l ∈ D.filter (fun l => l.card = 7), f l
  let n := fun D : Finset (Finset Point) => ∑ l ∈ D, l.card
  have weight (D) (hd : D ∈ G) :
      t D + (if C.Nonempty ∧ k D = 0 then 1 else 0) ≤
      4 + k D + (if k D = 2 then 1 else 0) +
      (if D ∈ C then 1 else 0) + (if D ∈ R then 1 else 0) ∧
      u D + 2 * n D ≤ 5 * k D + 60 ∧
      u D + n D ≤ 4 * k D + (if D ∈ C then 1 else 0) + 30 := by
    obtain ⟨lines,size,full⟩ := fam D hd
    have ext (yes : C.Nonempty) (zero : k D = 0) :
        ∃ c : Finset Point, (∀ a ∈ D, (c ∩ a).card ≤ 1) ∧ (c ∩ Z).card = 5 := by
      obtain ⟨E,he⟩ := yes
      have ne : E ≠ D := by
        rintro rfl
        obtain ⟨_,a,ad,five⟩ := mem_filter.mp he
        have cap6 (b) (bd : b ∈ E) : b.card ≤ 6 := by
          have := cap b (lines b bd)
          by_contra! n
          have pos : 0 < k E := card_pos.mpr ⟨b,mem_filter.mpr ⟨bd,by omega⟩⟩
          omega
        have siz : a.card = 5 := by
          have hi := cap6 a ad
          have lo := card_le_card (show a ∩ Z ⊆ a from inter_subset_left)
          have no6 := sixZ E hd a ad
          omega
        have rest := sum_le_sum (s := E.erase a) (fun b hb => cap6 b (mem_erase.mp hb).2)
        rw [sum_const,smul_eq_mul,card_erase_of_mem ad,size] at rest
        have w := add_sum_erase E (fun b => b.card) ad
        have le : (E.biUnion id).card ≤ ∑ l ∈ E, l.card := card_biUnion_le
        omega
      obtain ⟨c,_,m,n⟩ := other E he D hd ne
      exact ⟨c,m,n⟩
    have h := grid_cost_plus gc capped flat low cov zx (zd D hd) lines size full
      (priv D hd) (force D hd) (small D hd) (sixZ D hd) (active D hd) zs
      C.Nonempty ext (per D hd) (smallK D hd)
    simp only [C,R,mem_filter,hd,true_and] at h ⊢
    exact h
  have budget := global_budget g (kl.le.trans lm) smallK
    (show C ⊆ G from filter_subset _ _) (show R ⊆ G from filter_subset _ _)
    unique r2 no one (fun D hd => (weight D hd).1)
  have limit : C.card ≤ 3 := by
    apply at_most_three zs ((card_le_card (show C ⊆ G from filter_subset _ _)).trans g.le)
      (fun _ h => (mem_filter.mp h).2)
    intro D hd E he ne a ha b hb
    have dg := (mem_filter.mp hd).1
    have eg := (mem_filter.mp he).1
    exact ((fam D dg).1 a ha).overlap ((fam E eg).1 b hb)
      (fun h => disjoint_left.mp (sep D dg E eg ne) ha (h.symm ▸ hb))
  have better := global_refined g (kl.le.trans lm) smallK
    (show C ⊆ G from filter_subset _ _) limit (show R ⊆ G from filter_subset _ _)
    unique r2 no one (fun D hd => (weight D hd).1)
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
  have first := sum_le_sum (fun D hd => (weight D hd).2.1)
  have second := sum_le_sum (fun D hd => (weight D hd).2.2)
  have eqN : (∑ D ∈ G, n D) = N := rfl
  rw [sum_add_distrib,eqU,← mul_sum,eqN,sum_add_distrib,← mul_sum,kl,sum_const,smul_eq_mul,g] at first
  rw [sum_add_distrib,eqU,eqN,sum_add_distrib,sum_add_distrib,← mul_sum,kl,
    card_indicator (show C ⊆ G from filter_subset _ _),sum_const,smul_eq_mul,g] at second
  have total : T + (∑ D ∈ G, t D) = 84 := by
    have eq : (∑ D ∈ G, t D) = ∑ x ∈ Z, (S x ∩ F).card := by
      change (∑ D ∈ G, ∑ l ∈ id D, f l) = _
      rw [← sum_biUnion dis]
      change (∑ l ∈ F, f l) = _
      unfold f
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
    unfold T
    rw [eq,← sum_add_distrib]
    have val (x) (hx : x ∈ Z) : (S x \ F).card + (S x ∩ F).card = 7 :=
      (card_sdiff_add_card_inter ..).trans (cov x (zx hx)).1
    rw [sum_congr rfl val,sum_const,smul_eq_mul,zs]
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

end OMA.S_g_gasca_maeztu_7.Demand
end

section
namespace OMA.S_g_gasca_maeztu_7.Demand
open Finset
open scoped Classical

end OMA.S_g_gasca_maeztu_7.Demand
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
open Finset MvPolynomial
open scoped Classical
variable {A B D M Y K l m t : Finset Point} {F : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem poly_add_row {d k : ℕ} (line : IsLine A t) (sub : B ⊆ A)
    (off : Disjoint B t) (sep : ∀ x ∈ B, CanSep d B x)
    (on : Y ⊆ t) (few : Y.card ≤ d + 2) (n : Y.card = k) :
    (B ∪ Y).card = B.card + k ∧ ∀ x ∈ B ∪ Y, CanSep (d + 1) (B ∪ Y) x := by
  refine ⟨by rw [card_union_of_disjoint (off.mono_right on),n],?_⟩
  obtain ⟨v,_,rfl⟩ := line
  exact peel_sep (v := v) (fun p hp h => disjoint_left.mp off hp (mem_filter.mpr ⟨sub hp,h⟩))
    (fun p hp => (mem_filter.mp (on hp)).2) sep few

theorem poly_miss_three (gc : IsGC 2 M) (ma : M ⊆ A) (tl : IsLine A t) (small : (M ∩ t).card ≤ 3) :
    ∃ B ⊆ M \ t, B.card = 3 ∧ ∀ p ∈ B, CanSep 1 B p := by
  have cnt : M.card = 6 := gc.1
  have n := card_sdiff_add_card_inter M t
  obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show 2 ≤ (M \ t).card by omega)
  obtain ⟨y,z,ne,rfl⟩ := card_eq_two.mp sz
  let v := join y z
  have pv : proper v := join_proper ne
  have extra : ∃ x ∈ M \ t, ¬through v x := by
    by_contra! no
    obtain ⟨w,pw,rfl⟩ := tl
    apply mul_ne_zero (form_ne_zero pv) (form_ne_zero pw)
    apply vanishing_zero gc
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _))
    intro p hp
    rw [map_mul]
    by_cases on : through w p
    · rw [(form_through ..).mpr on,mul_zero]
    · have off := no p (mem_sdiff.mpr ⟨hp,fun q => on (mem_filter.mp q).2⟩)
      rw [(form_through ..).mpr off,zero_mul]
  obtain ⟨x,hx,off⟩ := extra
  let T := lineSet A v
  have on : ({y,z} : Finset Point) ⊆ T := by
    intro p hp
    refine mem_filter.mpr ⟨ma (mem_sdiff.mp (sub hp)).1,?_⟩
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact join_left _ _
    · exact join_right _ _
  have one : ∀ p ∈ ({x} : Finset Point), CanSep 0 {x} p := by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact ⟨1,by simp,by simp,by simp⟩
  obtain ⟨st,sp⟩ := poly_add_row (t := T) (B := {x}) ⟨v,pv,rfl⟩
    (singleton_subset_iff.mpr (ma (mem_sdiff.mp hx).1))
    (disjoint_singleton_left.mpr fun h => off (mem_filter.mp h).2) one on sz.le sz
  exact ⟨_,union_subset (singleton_subset_iff.mpr hx) sub,by rw [st,card_singleton],sp⟩

theorem poly_rank_users (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (ne : l ≠ t) (sub : Y ⊆ A \ (l ∪ t)) (sep : ∀ p ∈ Y, CanSep 5 Y p)
    (usersK : K ⊆ users A S l ∩ users A S t) (dis : Disjoint Y K) (non : K.Nonempty) :
    Y.card + K.card ≤ 21 := by
  let W : Finset (Finset Point) := {l,t}
  let U := A.filter fun x => W ⊆ S x
  have k : K ⊆ U := by
    intro p hp
    obtain ⟨p1,p2⟩ := mem_inter.mp (usersK hp)
    exact mem_filter.mpr ⟨(mem_filter.mp p1).1,insert_subset (mem_filter.mp p1).2
      (singleton_subset_iff.mpr (mem_filter.mp p2).2)⟩
  obtain ⟨_,_,ind,_⟩ := common_rest h cov (W := W) (d := 5)
    (by simp [W,ne]) (non.mono k)
  have q : Y \ U ⊆ A \ (W.biUnion id ∪ U) := by
    intro p hp
    obtain ⟨py,pu⟩ := mem_sdiff.mp hp
    obtain ⟨pa,pl⟩ := mem_sdiff.mp (sub py)
    exact mem_sdiff.mpr ⟨pa,fun e => pl (by
      simpa only [W,biUnion_insert,singleton_biUnion,id_eq] using (mem_union.mp e).resolve_right pu)⟩
  have b := ind _ q fun p hp => by
    obtain ⟨G,d,n,z⟩ := sep p (mem_sdiff.mp hp).1
    exact ⟨G,d,n,fun w hw => z w (mem_sdiff.mp hw).1⟩
  change (Y \ U).card + U.card ≤ 21 at b
  have v : (Y ∩ U) ∪ K ⊆ U := union_subset inter_subset_right k
  have w := card_le_card v
  rw [card_union_of_disjoint (dis.mono_left inter_subset_left)] at w
  have := card_sdiff_add_card_inter Y U
  omega

theorem poly_budget (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (ne : l ≠ t) (lines : ∀ r ∈ F, IsLine A r) (sz : F.card = 3)
    (large : ∀ r ∈ F, 5 ≤ (r \ (l ∪ t)).card)
    (dis : ∀ r ∈ F, ∀ s ∈ F, r ≠ s → Disjoint (r \ (l ∪ t)) s)
    (sub : B ⊆ A \ (l ∪ t)) (sep : ∀ p ∈ B, CanSep 2 B p)
    (off : Disjoint (B ∪ K) (F.biUnion id))
    (usersK : K ⊆ users A S l ∩ users A S t) (bk : Disjoint B K) (non : K.Nonempty) :
    B.card + K.card ≤ 7 := by
  have ex (r) (hr : r ∈ F) (k : ℕ) (hk : k ≤ 5) :
      ∃ T ⊆ r \ (l ∪ t), T.card = k := exists_subset_card_eq (hk.trans (large r hr))
  have ofr (r) (hr : r ∈ F) : Disjoint B r ∧ Disjoint K r := by
    apply disjoint_union_left.mp
    exact off.mono_right (fun p hp => mem_biUnion.mpr ⟨r,hr,hp⟩)
  have su (r) (hr : r ∈ F) : r \ (l ∪ t) ⊆ A \ (l ∪ t) :=
    sdiff_subset_sdiff (lines _ hr).sub (Subset.refl _)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
  have ha : a ∈ ({a,b,c} : Finset (Finset Point)) := by simp
  have hb : b ∈ ({a,b,c} : Finset (Finset Point)) := by simp
  have hc : c ∈ ({a,b,c} : Finset (Finset Point)) := by simp
  obtain ⟨P,pa,np⟩ := ex a ha 4 (by decide)
  obtain ⟨Q,qb,nq⟩ := ex b hb 5 (by decide)
  obtain ⟨R,rc,nr⟩ := ex c hc 5 (by decide)
  have ps : P ⊆ a := pa.trans sdiff_subset
  have qs : Q ⊆ b := qb.trans sdiff_subset
  have rs : R ⊆ c := rc.trans sdiff_subset
  obtain ⟨n1,s1⟩ := poly_add_row (lines a ha) (sub.trans sdiff_subset) (ofr a ha).1 sep ps np.le np
  have sub1 := union_subset sub (pa.trans (su a ha))
  obtain ⟨n2,s2⟩ := poly_add_row (lines b hb) (sub1.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨(ofr b hb).1,(dis a ha b hb ab).mono_left pa⟩) s1 qs nq.le nq
  have sub2 := union_subset sub1 (qb.trans (su b hb))
  obtain ⟨n3,s3⟩ := poly_add_row (lines c hc) (sub2.trans sdiff_subset)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨(ofr c hc).1,(dis a ha c hc ac).mono_left pa⟩,
      (dis b hb c hc bc).mono_left qb⟩) s2 rs (by omega) nr
  have d := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨bk,(ofr a ha).2.symm.mono_left ps⟩,(ofr b hb).2.symm.mono_left qs⟩,
    (ofr c hc).2.symm.mono_left rs⟩
  have v := poly_rank_users h cov ne (union_subset sub2 (rc.trans (su c hc))) s3 usersK d non
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A P M K l m t : Finset Point} {F : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem poly_gc_sep (gc : IsGC 2 M) (B : Finset Point) (sub : B ⊆ M) :
    ∀ p ∈ B, CanSep 2 B p := by
  intro p hp
  obtain ⟨Q,eq⟩ := interpolation_sep gc ⟨p,sub hp⟩
  refine ⟨Q.val,deg_mem _,?_,?_⟩
  · have e := eq ⟨p,sub hp⟩
    change valAt p Q.val = _ at e
    simp only [if_true] at e
    rw [e]
    exact one_ne_zero
  intro q hq ne
  have e := eq ⟨q,sub hq⟩
  change valAt q Q.val = _ at e
  exact e.trans (if_neg (fun h => ne (congrArg Subtype.val h)))

theorem poly_transversal (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (ne : l ≠ t) (lines : ∀ r ∈ F, IsLine A r) (sz : F.card = 3)
    (large : ∀ r ∈ F, 5 ≤ (r \ (l ∪ t)).card)
    (dis : ∀ r ∈ F, ∀ s ∈ F, r ≠ s → Disjoint (r \ (l ∪ t)) s)
    (gc : IsGC 2 M) (sub : M ∪ P ⊆ A \ l) (off : Disjoint (M ∪ P) (F.biUnion id))
    (miss : Disjoint M m) (ml : IsLine A m) (pm : P ⊆ m) (five : P.card = 5)
    (tl : IsLine A t) (small : (M ∩ t).card ≤ 3)
    (usersK : K ⊆ users A S l ∩ users A S t) (kp : K ⊆ P) (many : 2 ≤ K.card) :
    K.card ≤ (M ∩ t).card + 1 ∧ (P ∩ t).Nonempty := by
  have ma : M ⊆ A := (subset_union_left.trans sub).trans sdiff_subset
  have ms : M \ t ⊆ A \ (l ∪ t) := by
    intro p hp
    obtain ⟨q,r⟩ := mem_sdiff.mp hp
    obtain ⟨a,b⟩ := mem_sdiff.mp (sub (mem_union_left _ q))
    exact mem_sdiff.mpr ⟨a,fun e => (mem_union.mp e).elim b r⟩
  have bk : Disjoint (M \ t) K := (miss.mono_right (kp.trans pm)).mono_left sdiff_subset
  have boff : Disjoint ((M \ t) ∪ K) (F.biUnion id) :=
    off.mono_left (union_subset_union sdiff_subset kp)
  constructor
  · have v := poly_budget h cov ne lines sz large dis ms (poly_gc_sep gc _ sdiff_subset)
      boff usersK bk (card_pos.mp (by omega))
    have cnt : M.card = 6 := gc.1
    have := card_sdiff_add_card_inter M t
    omega
  by_contra no
  obtain ⟨J,jk,nj⟩ := exists_subset_card_eq many
  obtain ⟨B,bm,nb,sp⟩ := poly_miss_three gc ma tl small
  have jp := jk.trans kp
  have nn : (P \ J).card = 3 := by rw [card_sdiff_of_subset jp,five,nj]
  have ba := bm.trans sdiff_subset
  obtain ⟨sum,sep⟩ := poly_add_row ml (ba.trans ma) (miss.mono_left ba) sp
    (sdiff_subset.trans pm : P \ J ⊆ m) nn.le nn
  have ss : P \ J ⊆ A \ (l ∪ t) := by
    intro p hp
    obtain ⟨q,_⟩ := mem_sdiff.mp hp
    obtain ⟨a,b⟩ := mem_sdiff.mp (sub (mem_union_right _ q))
    exact mem_sdiff.mpr ⟨a,fun e => (mem_union.mp e).elim b
      (fun g => no ⟨p,mem_inter.mpr ⟨q,g⟩⟩)⟩
  have os : Disjoint (B ∪ (P \ J) ∪ J) (F.biUnion id) :=
    off.mono_left (union_subset (union_subset_union ba sdiff_subset) (jp.trans subset_union_right))
  have bj : Disjoint (B ∪ (P \ J)) J :=
    disjoint_union_left.mpr ⟨(bk.mono_left bm).mono_right jk,
      disjoint_left.mpr fun p hp q => (mem_sdiff.mp hp).2 q⟩
  have v := poly_budget h cov ne lines sz large dis (union_subset (bm.trans ms) ss)
    sep os (jk.trans usersK) bj (card_pos.mp (by omega))
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A l t : Finset Point} {R F : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem poly_rich_transversal (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (lines : ∀ r ∈ R, IsLine A r) (sz : R.card = 5)
    (gc : IsGC 2 (A \ R.biUnion id)) (force : ∀ p ∈ A \ R.biUnion id, R ⊆ S p)
    (reuse : ∀ x ∈ R.biUnion id, (S x ∩ R).card ≤ 2 ∧
      ((S x ∩ R).card = 2 → ((S x ∩ R).biUnion id).card = 14))
    (hl : l ∈ R) (seven : l.card = 7) (eleven : (users A S l).card = 11)
    (sub : F ⊆ R.erase l) (szF : F.card = 3)
    (eq : (insert l F).biUnion id = A \ users A S l)
    (rows : ∀ r ∈ F, (r \ l).card = 6)
    (out : t ∉ R) (small : (t ∩ (A \ R.biUnion id)).card ≤ 3) :
    let P := users A S l \ (A \ R.biUnion id)
    let K := P ∩ users A S t
    2 ≤ K.card → K.card + 3 + (l ∩ t).card ≤ t.card ∧
      K.card ≤ (t ∩ (A \ R.biUnion id)).card + 1 ∧ (P ∩ t).Nonempty := by
  intro P K many
  let M := A \ R.biUnion id
  let U := users A S l
  let D := A \ (l ∪ U)
  have mu : M ⊆ U := fun p hp => mem_filter.mpr ⟨(mem_sdiff.mp hp).1,force p hp hl⟩
  have mm : M.card = 6 := gc.1
  have uu : U.card = 11 := eleven
  have five : P.card = 5 := by change (U \ M).card = 5; rw [card_sdiff_of_subset mu,uu,mm]
  have kp : K ⊆ P := inter_subset_left
  have ku : K ⊆ users A S l ∩ users A S t :=
    inter_subset_inter sdiff_subset (Subset.refl _)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨xl,xt⟩ := mem_inter.mp (ku hx)
  obtain ⟨xa,lx⟩ := mem_filter.mp xl
  have tx := (mem_filter.mp xt).2
  have tl := (cov x xa).2.1 _ tx
  have ne : l ≠ t := fun e => out (e ▸ hl)
  have linesF (r) (hr : r ∈ F) := lines _ (mem_erase.mp (sub hr)).2
  have large (r) (hr : r ∈ F) : 5 ≤ (r \ (l ∪ t)).card := by
    have cross := (linesF _ hr).overlap tl (fun e => out (e ▸ (mem_erase.mp (sub hr)).2))
    have v := card_sdiff_add_card_inter (r \ l) t
    have same : (r \ l) \ t = r \ (l ∪ t) := by
      ext p
      simp only [mem_sdiff,mem_union]
      tauto
    rw [same,rows _ hr] at v
    have q := card_le_card (inter_subset_inter (sdiff_subset : r \ l ⊆ r) (Subset.refl t))
    omega
  have dcard : D.card = 18 := by
    obtain ⟨_,_,_,e⟩ := line_rest h cov (l := l) ⟨x,xl⟩
    change l.card + U.card + D.card = 36 at e
    omega
  rw [biUnion_insert,id_eq] at eq
  have ds : D ⊆ F.biUnion id := by
    intro p hp
    obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
    have q : p ∈ l ∪ F.biUnion id := by
      rw [eq]
      exact mem_sdiff.mpr ⟨pa,fun k => pn (mem_union_right _ k)⟩
    exact (mem_union.mp q).resolve_left fun k => pn (mem_union_left _ k)
  have dis (r) (hr : r ∈ F) (s) (hs : s ∈ F) (dif : r ≠ s) :
      Disjoint (r \ (l ∪ t)) s := by
    let Q := (F.erase r).biUnion fun v => v \ l
    have smallQ : Q.card ≤ 12 := calc
      Q.card ≤ ∑ v ∈ F.erase r, (v \ l).card := card_biUnion_le
      _ ≤ ∑ _v ∈ F.erase r, 6 := sum_le_sum fun v hv => (rows _ (mem_erase.mp hv).2).le
      _ = 12 := by rw [sum_const,smul_eq_mul,card_erase_of_mem hr,szF]
    have all : D ⊆ (r \ l) ∪ Q := by
      intro p hp
      obtain ⟨v,hv,pv⟩ := mem_biUnion.mp (ds hp)
      have pl : p ∉ l := fun q => (mem_sdiff.mp hp).2 (mem_union_left _ q)
      by_cases vr : v = r
      · exact mem_union_left _ (mem_sdiff.mpr ⟨vr ▸ pv,pl⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨vr,hv⟩,mem_sdiff.mpr ⟨pv,pl⟩⟩)
    have v := card_le_card all
    have q := card_union_add_card_inter (r \ l) Q
    rw [rows _ hr] at q
    refine disjoint_left.mpr fun p hp ps => ?_
    obtain ⟨pr,pn⟩ := mem_sdiff.mp hp
    have pl : p ∉ l := fun e => pn (mem_union_left _ e)
    have positive : 0 < ((r \ l) ∩ Q).card := card_pos.mpr ⟨p,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨pr,pl⟩,mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨dif.symm,hs⟩,
      mem_sdiff.mpr ⟨ps,pl⟩⟩⟩⟩
    omega
  have rem : (R.erase l \ F).card = 1 := by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hl,sz,szF]
  obtain ⟨m,me⟩ := card_eq_one.mp rem
  have mr : m ∈ R := (mem_erase.mp (mem_sdiff.mp (show m ∈ R.erase l \ F by
    rw [me]; exact mem_singleton_self _)).1).2
  have miss : Disjoint M m := disjoint_left.mpr fun p hp pm =>
    (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨m,mr,pm⟩)
  have ua : U ⊆ A := filter_subset _ _
  have avoid (p) (hp : p ∈ U) : p ∉ l ∪ F.biUnion id := by
    rw [eq]
    exact fun q => (mem_sdiff.mp q).2 hp
  have prg (p) (hp : p ∈ P) : p ∈ R.biUnion id := by
    obtain ⟨pu,pn⟩ := mem_sdiff.mp hp
    by_contra q
    exact pn (mem_sdiff.mpr ⟨ua pu,q⟩)
  have pm : P ⊆ m := by
    intro p hp
    obtain ⟨s,hs,ps⟩ := mem_biUnion.mp (prg p hp)
    have no := avoid _ (mem_sdiff.mp hp).1
    have q : s ∈ R.erase l \ F := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨fun e => no (mem_union_left _ (e ▸ ps)),hs⟩,
      fun e => no (mem_union_right _ (mem_biUnion.mpr ⟨s,e,ps⟩))⟩
    rw [me,mem_singleton] at q
    exact q ▸ ps
  have up : M ∪ P ⊆ U := union_subset mu sdiff_subset
  have sb : M ∪ P ⊆ A \ l := fun p hp =>
    mem_sdiff.mpr ⟨ua (up hp),fun q => avoid _ (up hp) (mem_union_left _ q)⟩
  have ofr : Disjoint (M ∪ P) (F.biUnion id) := disjoint_left.mpr
    fun p hp q => avoid _ (up hp) (mem_union_right _ q)
  have sm : (M ∩ t).card ≤ 3 := by rw [inter_comm]; exact small
  obtain ⟨num,hit⟩ := poly_transversal h cov ne linesF szF large dis gc sb ofr miss
    (lines _ mr) pm five tl sm ku kp many
  refine ⟨?_,by rw [inter_comm]; exact num,hit⟩
  have nf : ∀ r ∈ S x, r ∉ F := by
    intro r rs rf
    obtain ⟨rl,rr⟩ := mem_erase.mp (sub rf)
    have si : ({r,l} : Finset (Finset Point)) ⊆ S x ∩ R :=
      insert_subset (mem_inter.mpr ⟨rs,rr⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨lx,hl⟩))
    have e := reuse x (prg _ (kp hx))
    have same := eq_of_subset_of_card_le si (by rw [card_pair rl]; exact e.1)
    have cnt := e.2 (by rw [← same,card_pair rl])
    rw [← same,biUnion_insert,id_eq,singleton_biUnion,id_eq] at cnt
    have q := card_union_add_card_inter r l
    have v := card_sdiff_add_card_inter r l
    rw [rows _ rf] at v
    omega
  have dt : (t ∩ D).card = 3 := by
    rcases eleven_cover h cap cov seven eleven xl with a|⟨G,g,z,_,hits⟩
    · exact a _ tx ne.symm
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < G.card by omega)
    have rs := (mem_erase.mp (g hr)).2
    have b : r ∩ D ⊆ F.biUnion (fun v => r ∩ v) := by
      intro p hp
      obtain ⟨pr,pd⟩ := mem_inter.mp hp
      obtain ⟨v,hv,pv⟩ := mem_biUnion.mp (ds pd)
      exact mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨pr,pv⟩⟩
    have v := (card_le_card b).trans (card_biUnion_le.trans
      (sum_le_sum (g := fun _ => 1) (fun v hv =>
        ((cov x xa).2.1 r rs).overlap (linesF v hv) (fun q => nf r rs (q.symm ▸ hv)))))
    rw [sum_const,smul_eq_mul,szF] at v
    have bad : (r ∩ D).card = 6 := hits r hr
    omega
  have cv : ((M ∩ t) ∪ (P ∩ t)) ∪ (l ∩ t) ∪ (t ∩ D) ⊆ t :=
    union_subset (union_subset (union_subset inter_subset_right inter_subset_right)
      inter_subset_right) inter_subset_left
  have dj1 : Disjoint (M ∩ t) (P ∩ t) := ((miss.mono_right pm).mono_left inter_subset_left).mono_right inter_subset_left
  have sp : (M ∩ t) ∪ (P ∩ t) ⊆ M ∪ P := union_subset_union inter_subset_left inter_subset_left
  have dj2 : Disjoint ((M ∩ t) ∪ (P ∩ t)) (l ∩ t) :=
    disjoint_left.mpr fun p hp q => (mem_sdiff.mp (sb (sp hp))).2 (mem_inter.mp q).1
  have dj3 : Disjoint ((M ∩ t) ∪ (P ∩ t) ∪ (l ∩ t)) (t ∩ D) := by
    refine disjoint_left.mpr fun p hp q => (mem_sdiff.mp (mem_inter.mp q).2).2 ?_
    exact (mem_union.mp hp).elim (fun a => mem_union_right _ (up (sp a)))
      (fun a => mem_union_left _ (mem_inter.mp a).1)
  have v := card_le_card cv
  rw [card_union_of_disjoint dj3,card_union_of_disjoint dj2,card_union_of_disjoint dj1] at v
  change K.card ≤ (M ∩ t).card + 1 at num
  have := card_pos.mpr hit
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem poly_joint_bound {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G : Finset (Finset (Finset Point))} (g : G.card = 4)
    (families : ∀ Q ∈ G, (∀ t ∈ Q, IsLine A t) ∧ Q.card = 5 ∧ (Q.biUnion id).card = 30)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force : ∀ Q ∈ G, ∀ y ∈ A \ Q.biUnion id, Q ⊆ S y)
    (short : ∀ Q ∈ G, ∀ v, IsLine A v → (v ∩ (A \ Q.biUnion id)).card ≤ 3)
    (all : ∀ v, IsLine A v → v.card = 7 → v ∈ G.biUnion id)
    {R : Finset (Finset Point)} (rg : R ∈ G)
    (gc : IsGC 2 (A \ R.biUnion id)) (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (seven : l.card = 7) (eleven : (users A S l).card = 11)
    {t : Finset Point} (out : t ∉ R) (tl : IsLine A t) :
    let P := users A S l \ (A \ R.biUnion id)
    let K := P ∩ users A S t
    K.card ≤ 3 ∧ (2 ≤ K.card →
      K.card + 3 + (l ∩ t).card ≤ t.card ∧
      K.card ≤ (t ∩ (A \ R.biUnion id)).card + 1 ∧ (P ∩ t).Nonempty ∧
      (t ∈ G.biUnion id → K.card + 4 ≤ t.card)) := by
  intro P K
  by_cases many : 2 ≤ K.card
  · obtain ⟨lines,count,big⟩ := families _ rg
    have miss : (A \ R.biUnion id).card = 6 := gc.1
    obtain ⟨F,sub,szF,eq,rows⟩ := pencil_rows h cap cov four lines count miss
      (force _ rg) hl seven eleven
    have reuse (x) (hx : x ∈ R.biUnion id) := H1Cap.reuse cap four three lines count big hx
      (cov x (by
        obtain ⟨v,hv,xv⟩ := mem_biUnion.mp hx
        exact (lines _ hv).sub xv))
    obtain ⟨limit,hits,meet⟩ := poly_rich_transversal h cap cov lines count gc
      (force _ rg) reuse hl seven eleven sub szF eq rows out (short _ rg _ tl) many
    change K.card + 3 + (l ∩ t).card ≤ t.card at limit
    have other (own : t ∈ G.biUnion id) : K.card + 4 ≤ t.card := by
      obtain ⟨Q,qg,tq⟩ := mem_biUnion.mp own
      have qr : Q ≠ R := fun e => out (e ▸ tq)
      by_contra! bad
      have dis : Disjoint t l := (disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (show (l ∩ t).card = 0 by omega))).symm
      have v := pencil_disjoint h cap cov four three lines count miss (force _ rg) budget hl
        seven g rg families (fun E eg er => (apart _ rg _ eg er.symm).1)
        force (fun E eg => short _ eg _ (lines _ hl)) qg qr (apart _ rg _ qg qr.symm).2 tq dis
      omega
    refine ⟨?_,fun _ => ⟨limit,hits,meet,other⟩⟩
    by_cases top : t.card = 7
    · have := other (all t tl top)
      omega
    have := tl.le cap
    omega
  · exact ⟨by omega,fun hm => (many hm).elim⟩
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A l : Finset Point} {S : Point → Finset (Finset Point)}

theorem ext_share_except {t : Finset Point} (tl : IsLine A t) (ts : t.card = 7)
    (cov : ∀ x ∈ A, IsCover A x (S x))
    (dis : Disjoint t l) : users A S l \ t ⊆ users A S t := by
  intro x hx
  obtain ⟨xu,xt⟩ := mem_sdiff.mp hx
  obtain ⟨xa,xl⟩ := mem_filter.mp xu
  obtain ⟨size,ls,all⟩ := cov x xa
  refine mem_filter.mpr ⟨xa,?_⟩
  by_contra miss
  have bound : t ⊆ ((S x).erase l).biUnion fun r => t ∩ r := by
    intro p hp
    have z : p ∈ (S x).biUnion id := by
      rw [all]
      exact mem_erase.mpr ⟨fun e => xt (e ▸ hp),tl.sub hp⟩
    obtain ⟨r,hr,pr⟩ := mem_biUnion.mp z
    have rl : r ≠ l := by rintro rfl; exact disjoint_left.mp dis hp pr
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rl,hr⟩,mem_inter.mpr ⟨hp,pr⟩⟩
  have lim : ∀ r ∈ (S x).erase l, (t ∩ r).card ≤ 1 := by
    intro r hr
    have h := mem_of_mem_erase hr
    exact tl.overlap (ls r h) (fun e => miss (e ▸ h))
  have u := ((card_le_card bound).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,card_erase_of_mem xl,size] at u
  omega
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem disjoint_external {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (four : ∀ D : Finset (Finset Point), (∀ l ∈ D, IsLine A l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (three : ∀ a b c, IsLine A a → IsLine A b → IsLine A c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    {G : Finset (Finset (Finset Point))} (g : G.card = 4)
    (families : ∀ Q ∈ G, (∀ t ∈ Q, IsLine A t) ∧ Q.card = 5 ∧ (Q.biUnion id).card = 30)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (force : ∀ Q ∈ G, ∀ y ∈ A \ Q.biUnion id, Q ⊆ S y)
    (short : ∀ Q ∈ G, ∀ v, IsLine A v → (v ∩ (A \ Q.biUnion id)).card ≤ 3)
    (all : ∀ v, IsLine A v → v.card = 7 → v ∈ G.biUnion id)
    {R : Finset (Finset Point)} (rg : R ∈ G)
    (gc : IsGC 2 (A \ R.biUnion id)) (budget : ∑ t ∈ R, t.card ≤ 31)
    {l : Finset Point} (hl : l ∈ R) (seven : l.card = 7)
    {Z : Finset Point} (core : Z ⊆ R.biUnion id) (rare : (l ∩ Z).card ≤ 1)
    {t : Finset Point} (out : t ∉ R) (tl : IsLine A t) (dis : Disjoint l t) :
    let V := users A S t ∩ Z
    V.card ≤ 4 ∧ (4 ≤ V.card →
      (V ∩ l).card = 1 ∧ (V \ l).card = 3 ∧
      (V \ l) ⊆ users A S l ∧
      ((users A S l).card = 9 ∨ (users A S l).card = 11 ∧ 6 ≤ t.card)) := by
  intro V
  let K := (users A S l \ (A \ R.biUnion id)) ∩ users A S t
  let M := A \ R.biUnion id
  obtain ⟨lines,count,_⟩ := families _ rg
  have miss : M.card = 6 := gc.1
  have sub : V \ l ⊆ K := by
    intro x hx
    obtain ⟨xv,xl⟩ := mem_sdiff.mp hx
    obtain ⟨xt,xz⟩ := mem_inter.mp xv
    have sh := ext_share_except (lines _ hl) seven cov dis (mem_sdiff.mpr ⟨xt,xl⟩)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨sh,fun q => (mem_sdiff.mp q).2 (core xz)⟩,xt⟩
  have su : K ⊆ users A S l \ M := inter_subset_left
  have u : M ⊆ users A S l := fun x hx =>
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,force _ rg x hx hl⟩
  have high := card_le_card su
  rw [card_sdiff_of_subset u,miss] at high
  have info : K.card ≤ 3 ∧ (3 ≤ K.card →
      (users A S l).card = 9 ∨ (users A S l).card = 11 ∧ 6 ≤ t.card) := by
    by_cases big : 10 ≤ (users A S l).card
    · have eleven := pencil_many h cap cov four three (lines _ hl) seven big
      obtain ⟨q,r⟩ := poly_joint_bound h cap cov four three g families apart force short all
        rg gc budget hl seven eleven out tl
      change K.card ≤ 3 at q
      refine ⟨q,fun n => Or.inr ⟨eleven,?_⟩⟩
      have two : 2 ≤ K.card := by omega
      have v := (r two).1
      change K.card + 3 + (l ∩ t).card ≤ t.card at v
      omega
    exact ⟨by omega,fun _ => Or.inl (by omega)⟩
  have v := card_le_card sub
  have c := card_sdiff_add_card_inter V l
  have b : (V ∩ l).card ≤ 1 := by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)).trans rare
  refine ⟨by omega,fun highV => ⟨by omega,by omega,sub.trans (su.trans sdiff_subset),?_⟩⟩
  exact info.2 (by omega)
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
    (flat : ∀ a b c, IsLine A a → IsLine A b → IsLine A c → a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (six : ∀ l ∈ B,l.card ≤ 6) (cap : Capped A 7)
    (ha : a ∈ B ∩ G.biUnion id) (hb : b ∈ B ∩ G.biUnion id) (n : a ≠ b) :
    ¬ Disjoint a b := by
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp (mem_inter.mp hb).2
  by_cases eq : R=Q
  · subst Q
    have f := fam R hr

    obtain ⟨up,two⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction
      f.1 f.2.2 (core _ hr) cov.1 cov.2.2 (fun l hl => (f.2.1 l hl).le cap)
      (fun D hd => low D (fun l hl => f.2.1 l (hd hl)))
      (fun l hl t ht a ha => flat _ _ _ (f.2.1 l hl) (f.2.1 t ht) (f.2.1 a ha))
      (fun l hl t ht => (f.2.1 l hl).overlap (cov.2.1 t ht)) f.sub
    have h : 1 < (B ∩ R).card := one_lt_card.mpr
      ⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩,b,mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩,n⟩
    have r := two (by omega)
    have k : ((B ∩ R).biUnion id).card ≤ ∑ l ∈ B ∩ R,l.card := card_biUnion_le
    have v := k.trans (sum_le_sum (g:=fun _ => 6) (fun l hl => six l (mem_inter.mp hl).1))
    rw [sum_const,smul_eq_mul] at v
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
    (ne : E.card=4)
    (four : ∀ x ∈ Z,(S x ∩ E).card + (S x ∩ F).card=4)
    (three : ∀ x ∈ Z,3 ≤ (S x ∩ E).card) : Z.card ≤ 2*F.card+1 := by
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
    have w : W.card = 2*F.card := by unfold W;rw [card_product,card_pair ab]
    omega
  have inc : Z.image D ⊆ {E} := by
    intro K hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    exact mem_singleton.mpr (all _ hy fun h => exists3 ⟨y,hy,h⟩)
  exact (card_le_card inc).trans (by rw [card_singleton];omega)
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

end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

lemma trio (gc : IsGC 7 A) (za : Z ⊆ A) (cov : ∀ x ∈ Z,IsCover A x (S x))
    (cap : ∀ x ∈ Z,∀ l ∈ S x,l.card ≤ 6)
    (small : ∀ x ∈ Z,∀ l ∈ S x,l ∉ E → l ∉ F → l.card ≤ 4)
    (el : ∀ l ∈ E,IsLine A l ∧ l.card=6)
    (fs : ∀ l ∈ F,l.card=5)
    (ne : E.card=3)
    (four : ∀ x ∈ Z,(S x ∩ E).card + (S x ∩ F).card=4)
    (three : ∀ x ∈ Z,3 ≤ (S x ∩ E).card) : Z.card ≤ 3 := by
  have full (x) (hx : x ∈ Z) : E ⊆ S x := by
    have v : S x ∩ E = E := eq_of_subset_of_card_le inter_subset_right (ne.le.trans (three _ hx))
    exact inter_eq_right.mp v
  have pick (x) (hx : x ∈ Z) : ∃ t,S x ∩ F={t} := by
    apply card_eq_one.mp
    have := three x hx
    have := four x hx
    have k := card_le_card (show S x ∩ E ⊆ E from inter_subset_right)
    omega
  choose! t ht using pick
  have tx (x) (hx : x ∈ Z) : t x ∈ S x ∩ F := by rw [ht _ hx];simp
  have fsx (x) (hx : x ∈ Z) := fs (t x) (mem_inter.mp (tx _ hx)).2
  have out (x) (hx : x ∈ Z) : t x ∉ E := by
    intro h
    have := fsx _ hx
    have := (el _ h).2
    omega
  let K := fun x => insert (t x) E
  have k (x) (hx : x ∈ Z) : (K x).card=4 := by unfold K;rw [card_insert_of_notMem (out _ hx),ne]
  have sub (x) (hx : x ∈ Z) : K x ⊆ S x :=
    insert_subset (mem_inter.mp (tx _ hx)).1 (full _ hx)
  have tiny (x) (hx : x ∈ Z) (l) (hl : l ∈ S x) (n : l ∉ K x) : l.card ≤ 4 := by
    refine small _ hx l hl (fun h => n (mem_insert_of_mem h)) ?_
    intro lf
    have r : l ∈ S x ∩ F := mem_inter.mpr ⟨hl,lf⟩
    rw [ht _ hx] at r
    exact n (mem_insert.mpr (Or.inl (mem_singleton.mp r)))
  have inj : Set.InjOn t ↑Z := by
    intro x hx y hy eq
    have u : ((K x).biUnion id).card ≤ 24 := by
      have b : ((K x).biUnion id).card ≤ ∑ l ∈ K x,l.card := card_biUnion_le
      have v := b.trans (sum_le_sum (g:=fun _ => 6) (fun l hl => cap _ hx l (sub x hx hl)))
      rw [sum_const,smul_eq_mul,k x hx] at v
      exact v
    exact shared_four gc (za hx) (za hy) (cov _ hx) (cov _ hy) (sub x hx)
      (by unfold K;rw [eq];exact sub y hy) (k _ hx) u (tiny x hx)
  have line (x) (hx : x ∈ Z) : IsLine A (t x) := (cov x hx).2.1 _ (mem_inter.mp (tx x hx)).1
  have through (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (diff : y ≠ x) : y ∈ t x := by
    have unused : t x ∉ S y := by
      intro h
      have r : t x ∈ S y ∩ F := mem_inter.mpr ⟨h,(mem_inter.mp (tx _ hx)).2⟩
      rw [ht _ hy] at r
      exact diff (inj hy hx (mem_singleton.mp r).symm)
    have ds (l) (hl : l ∈ E) : Disjoint (t x) l := by
      by_contra n
      exact triple_misses gc (za hx) (cov _ hx) (cap _ hx) (sub _ hx) (k _ hx) (tiny _ hx)
        (mem_insert_self _ _) (fsx _ hx) (mem_insert_self _ _) (mem_insert_of_mem hl)
        (fun e => out _ hx (e.symm ▸ hl)) n
    by_contra n
    have inc : t x ⊆ (S y \ E).biUnion (fun l => t x ∩ l) := by
      intro p hp
      obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (show p ∈ (S y).biUnion id from
        (cov y hy).2.2.symm ▸ mem_erase.mpr ⟨fun eq => n (eq ▸ hp),(line x hx).sub hp⟩)
      have le : l ∉ E := fun h => disjoint_left.mp (ds l h) hp pl
      exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,le⟩,mem_inter.mpr ⟨hp,pl⟩⟩
    have unit (l) (hl : l ∈ S y \ E) : (t x ∩ l).card ≤ 1 :=
      (line _ hx).overlap ((cov y hy).2.1 _ (mem_sdiff.mp hl).1)
        fun e => unused (e.symm ▸ (mem_sdiff.mp hl).1)
    have z := (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum unit))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (full _ hy),ne,(cov y hy).1,fsx _ hx] at z
    omega
  by_contra! n
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp (show 1 < Z.card by omega)
  have inc : Z \ {x,y} ⊆ t x ∩ t y := by
    intro z hz
    obtain ⟨h,k⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton,not_or] at k
    exact mem_inter.mpr ⟨through _ hx _ h k.1,through _ hy _ h k.2⟩
  have v := (card_le_card inc).trans ((line _ hx).overlap (line _ hy) (fun e => d (inj hx hy e)))
  have b := card_sdiff_add_card_inter Z {x,y}
  have r := card_le_card (show Z ∩ {x,y} ⊆ {x,y} from inter_subset_right)
  rw [card_pair d] at r
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

lemma one_pair (gc : IsGC 7 A)
    (low : ∀ D : Finset (Finset Point), (∀ t ∈ D, IsLine A t) → D.card ≤ 4 →
      (D.biUnion id).card ≤ 25)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G,∀ Q ∈ G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G,x ∈ R.biUnion id)
    (cov : IsCover A x B)
    (flat : ∀ a b c, IsLine A a → IsLine A b → IsLine A c → a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (unique : ∀ l ∈ B,∀ t ∈ B,l.card=7 → t.card=7 → l=t) (cap : Capped A 7)
    (ha : a ∈ B ∩ G.biUnion id) (hb : b ∈ B ∩ G.biUnion id) (n : a ≠ b) :
    ¬ Disjoint a b := by
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp (mem_inter.mp hb).2
  by_cases eq : R=Q
  · subst Q
    have f := fam R hr

    obtain ⟨up,two⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction
      f.1 f.2.2 (core _ hr) cov.1 cov.2.2 (fun l hl => (f.2.1 l hl).le cap)
      (fun D hd => low D (fun l hl => f.2.1 l (hd hl)))
      (fun l hl t ht a ha => flat _ _ _ (f.2.1 l hl) (f.2.1 t ht) (f.2.1 a ha))
      (fun l hl t ht => (f.2.1 l hl).overlap (cov.2.1 t ht)) f.sub
    have h : 1 < (B ∩ R).card := one_lt_card.mpr
      ⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩,b,mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩,n⟩
    have r := two (by omega)
    have eqp : B ∩ R = {a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩))
      rwa [card_pair n]
    rw [eqp,biUnion_insert,singleton_biUnion,id_eq,id_eq] at r
    have sa := (f.2.1 a ar).le cap
    have sb := (f.2.1 b bq).le cap
    have := card_union_le a b
    exact (n (unique a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 (by omega) (by omega))).elim
  obtain ⟨dis,off⟩ := sep R hr Q hq eq
  have u := poly_full_row gc (fam _ hr) (fam _ hq) dis off ar (core _ hr) (core _ hq)
      cov (mem_inter.mp ha).1
  have v := poly_row_meets (fam _ hr) (fam _ hq) dis ar u.1 bq
  intro d
  rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at v
  contradiction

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
lemma seven_anchor (gc : IsGC 7 A) (xa : x ∈ A) (cov : IsCover A x B)
    (small : ∀ l ∈ B,l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (cap : ∀ l ∈ B,l ≠ a → l.card ≤ 6) (seven : a.card=7)
    (five : ∀ l ∈ F,l.card=5)
    (pair : ∀ a ∈ B ∩ C,∀ b ∈ B ∩ C,a ≠ b → ¬ Disjoint a b)
    (ha : a ∈ B ∩ C) :
    5 ≤ (B ∩ C).card + (B ∩ E).card + (B ∩ (F.filter fun l => Disjoint a l)).card +
      (B ∩ (E.filter fun l => Disjoint a l)).card := by
  have ab := (mem_inter.mp ha).1
  have ac := (mem_inter.mp ha).2
  have v (l) (hl : l ∈ B) :
      (l \ a).card + (if l = a then 5 else 0) ≤
        4 + (if l ∈ C then 1 else 0) + (if l ∈ E then 1 else 0) +
          (if l ∈ F.filter (fun l => Disjoint a l) then 1 else 0) +
          (if l ∈ E.filter (fun l => Disjoint a l) then 1 else 0) := by
    have h := card_sdiff_add_card_inter l a
    by_cases eq : l=a
    · subst l; simp [ac] <;> omega
    have k := cap _ hl eq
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
      · rw [if_pos (mem_filter.mpr ⟨e,d⟩)];omega
      have := hit d
      omega
    by_cases f : l ∈ F
    · have := five l f
      by_cases d : Disjoint a l
      · rw [if_pos (mem_filter.mpr ⟨f,d⟩)];omega
      have := hit d
      omega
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
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

lemma sum_inter (T : Finset (Finset Point)) (Z : Finset Point) (S : Point → Finset (Finset Point)) :
    ∑ x ∈ Z,(S x ∩ T).card = ∑ l ∈ T,(Z.filter fun x => l ∈ S x).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]

lemma sum_split {k m : ℕ} (sub : D ⊆ E)
    (per : ∀ t ∈ E,(Z.filter fun x => t ∈ S x).card ≤ k)
    (less : ∀ t ∈ D,(Z.filter fun x => t ∈ S x).card + m ≤ k) :
    (∑ x ∈ Z,(S x ∩ E).card) + m * D.card ≤ k * E.card := by
  have v (t) (ht : t ∈ E) : (Z.filter fun x => t ∈ S x).card + m*(if t ∈ D then 1 else 0) ≤ k := by
    split
    · rw [mul_one];exact less t ‹_›
    rw [mul_zero,add_zero]; exact per t ht
  have z := sum_le_sum v
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm E.card] at z
  rwa [sum_inter]

end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

lemma shared_five (gc : IsGC 7 A) (xa : x ∈ A) (ya : y ∈ A)
    (cx : IsCover A x B) (cy : IsCover A y C)
    (db : D ⊆ B) (dc : D ⊆ C) (d : D.card=5) (u : (D.biUnion id).card ≤ 28)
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
  have isize : ((I \ D).biUnion id).card ≤ (I.card-5)*4 := by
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

lemma hit_weight (t : Finset Point) (B : Finset (Finset Point)) :
    (B.biUnion id).card ≤ (B.biUnion id ∩ t).card + ∑ l ∈ B,(l \ t).card := by
  have sub : B.biUnion id \ t ⊆ B.biUnion (fun l => l \ t) := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (mem_sdiff.mp hp).1
    exact mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨pl,(mem_sdiff.mp hp).2⟩⟩
  have v := (card_le_card sub).trans card_biUnion_le
  have := card_sdiff_add_card_inter (B.biUnion id) t
  omega

lemma overlap_tax (tb : t ∈ B) :
    (B.biUnion id).card + ((B.erase t).filter fun l => ¬ Disjoint t l).card ≤ ∑ l ∈ B,l.card := by
  have per (l) (hl : l ∈ B) :
      (l \ t).card + (if l=t then t.card else 0) + (if l ≠ t ∧ ¬ Disjoint t l then 1 else 0)
        ≤ l.card := by
    by_cases v : l=t
    · subst l; simp
    rw [if_neg v]
    have := card_sdiff_add_card_inter l t
    split
    · rename_i n
      have h : 0 < (l ∩ t).card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
        rw [inter_comm];exact mt disjoint_iff_inter_eq_empty.mpr n.2))
      omega
    omega
  have k := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos tb,← card_filter] at k
  have eq : (B.erase t).filter (fun l => ¬ Disjoint t l) =
      B.filter (fun l => l ≠ t ∧ ¬ Disjoint t l) := by
    ext l
    simp only [mem_filter,mem_erase]
    tauto
  rw [eq]
  have v := hit_weight t B
  have y : (B.biUnion id ∩ t).card ≤ t.card := card_le_card inter_subset_right
  omega

lemma hit_need (cov : IsCover A x B) (al : IsLine A a)
    (out : a ∉ B) (U : Finset (Finset Point)) (sub : U ⊆ B) :
    (a.erase x).card + U.card ≤ 7 + (U.filter fun l => ¬ Disjoint a l).card := by
  have inc : a.erase x ⊆ (B.filter (fun l => ¬ Disjoint a l)).biUnion (fun l => a ∩ l) := by
    intro p hp
    obtain ⟨n,h⟩ := mem_erase.mp hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (show p ∈ B.biUnion id from
      cov.2.2.symm ▸ mem_erase.mpr ⟨n,al.sub h⟩)
    exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hl,fun d => disjoint_left.mp d h pl⟩,mem_inter.mpr ⟨h,pl⟩⟩
  have cap (l) (hl : l ∈ B.filter fun l => ¬ Disjoint a l) : (a ∩ l).card ≤ 1 :=
    al.overlap (cov.2.1 _ (mem_filter.mp hl).1) (fun e => out (e.symm ▸ (mem_filter.mp hl).1))
  have v := (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum cap))
  rw [sum_const,smul_eq_mul,mul_one] at v
  have n := card_le_card (filter_subset_filter (fun l => ¬ ¬ Disjoint a l) sub)
  have z : (B.filter fun l => ¬ Disjoint a l).card + (B.filter fun l => ¬ ¬ Disjoint a l).card = B.card := card_filter_add_card_filter_not ..
  have w : (U.filter fun l => ¬ Disjoint a l).card + (U.filter fun l => ¬ ¬ Disjoint a l).card = U.card := card_filter_add_card_filter_not ..
  have := cov.1
  omega

lemma erase_cost (a : Finset Point) (x : Point) : a.card ≤ (a.erase x).card+1 := by
  by_cases n : x ∈ a
  · rw [card_erase_of_mem n];omega
  rw [erase_eq_of_notMem n];omega

noncomputable def long (E F B : Finset (Finset Point)) := (B ∩ E) ∪ (B ∩ F)
lemma long_sub : long E F B ⊆ B := union_subset inter_subset_left inter_subset_left
lemma long_card (six : ∀ t ∈ E,t.card=6) (five : ∀ t ∈ F,t.card=5) :
    (long E F B).card = (B ∩ E).card+(B ∩ F).card := by
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro t he hf
  have := six _ (mem_inter.mp he).2
  have := five _ (mem_inter.mp hf).2
  omega

lemma long_upper (six : ∀ t ∈ E,t.card=6) (five : ∀ t ∈ F,t.card=5) :
    (∑ l ∈ long E F B,l.card) ≤ 6*(B ∩ E).card+5*(B ∩ F).card := by
  have v : (∑ l ∈ (B ∩ E) ∪ (B ∩ F),l.card) + (∑ l ∈ (B ∩ E) ∩ (B ∩ F),l.card) = (∑ l ∈ B ∩ E,l.card)+(∑ l ∈ B ∩ F,l.card) := sum_union_inter
  rw [sum_congr (show B ∩ E=B ∩ E from rfl) (g:=fun _ => 6) (fun l hl => six _ (mem_inter.mp hl).2),
    sum_congr (show B ∩ F=B ∩ F from rfl) (g:=fun _ => 5) (fun l hl => five _ (mem_inter.mp hl).2),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at v
  unfold long
  omega

lemma long_small (small : ∀ l ∈ B,l ∉ E → l ∉ F → l.card ≤ 4)
    (l) (hl : l ∈ B) (n : l ∉ long E F B) : l.card ≤ 4 :=
  small l hl (fun h => n (mem_union_left _ (mem_inter.mpr ⟨hl,h⟩)))
    (fun h => n (mem_union_right _ (mem_inter.mpr ⟨hl,h⟩)))

lemma weak_cost (cov : IsCover A x B) (six : ∀ t ∈ E,t.card=6) (five : ∀ t ∈ F,t.card=5)
    (small : ∀ l ∈ B,l ∉ E → l ∉ F → l.card ≤ 4) :
    (∑ l ∈ B,l.card) ≤ 28+2*(B ∩ E).card+(B ∩ F).card := by
  have h (l) (hl : l ∈ B) :
      l.card ≤ 4 + 2*(if l ∈ E then 1 else 0) + (if l ∈ F then 1 else 0) := by
    by_cases a : l ∈ E
    · rw [six l a,if_pos a];omega
    by_cases b : l ∈ F
    · rw [five _ b,if_pos b];omega
    have := small l hl a b;omega
  have z := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1] at z
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
abbrev Sheet := Finset (Finset Point)
abbrev Picks := Point → Sheet
noncomputable def kind (Z : Finset Point) (S : Picks) (E F : Sheet) (m n : ℕ) :=
  Z.filter fun x => (S x ∩ E).card=m ∧ (S x ∩ F).card=n
noncomputable def fee (Z : Finset Point) (E : Sheet) := Z ∩ E.biUnion id
noncomputable def choice (K : Sheet) (S : Picks) (x : Point) := S x ∩ K
structure EdgeData (A Z : Finset Point) (S : Picks) (E F : Sheet) : Prop where
  gc : IsGC 7 A
  za : Z ⊆ A
  cov : ∀ x ∈ Z,IsCover A x (S x)
  el : ∀ l ∈ E,IsLine A l ∧ l.card=6
  fl : ∀ l ∈ F,IsLine A l ∧ l.card=5
  ne : E.card=4
  nf : F.card=2
  cap : ∀ x ∈ Z,∀ l ∈ S x,l.card ≤ 6
  small : ∀ x ∈ Z,∀ l ∈ S x,l ∉ E → l ∉ F → l.card ≤ 4
  use : ∀ l ∈ F,(Z.filter fun x => l ∈ S x).card ≤ 4

namespace EdgeData
variable (h : EdgeData A Z S E F) {i j : ℕ}
include h
lemma six (t) (ht : t ∈ E) : t.card=6 := (h.el _ ht).2
lemma five (t) (ht : t ∈ F) : t.card=5 := (h.fl _ ht).2
lemma fullE (hy : y ∈ kind Z S E F 4 j) : S y ∩ E = E :=
  eq_of_subset_of_card_le inter_subset_right (h.ne.le.trans (mem_filter.mp hy).2.1.ge)
lemma fullF (hy : y ∈ kind Z S E F i 2) : S y ∩ F = F :=
  eq_of_subset_of_card_le inter_subset_right (h.nf.le.trans (mem_filter.mp hy).2.2.ge)
lemma missing_line (hy : y ∈ kind Z S E F 3 j) : ∃ t ∈ E,t ∉ S y ∧ S y ∩ E=E.erase t := by
  have k := (mem_filter.mp hy).2.1
  obtain ⟨t,et,ns⟩ := exists_mem_notMem_of_card_lt_card (k.le.trans_lt (by rw [h.ne];decide))
  refine ⟨t,et,fun m => ns (mem_inter.mpr ⟨m,et⟩),eq_of_subset_of_card_le ?_ ?_⟩
  · exact fun l hl => mem_erase.mpr ⟨fun v => ns (v ▸ hl),(mem_inter.mp hl).2⟩
  rw [card_erase_of_mem et,h.ne,k]

lemma kind_tax (hy : y ∈ kind Z S E F i j) (ht : t ∈ S y) :
    7 + (((S y).erase t).filter fun l => ¬ Disjoint t l).card ≤ 2*i+j := by
  obtain ⟨hy,c,f⟩ := mem_filter.mp hy
  have v := (overlap_tax ht).trans (weak_cost (h.cov _ hy) h.six h.five (h.small _ hy))
  rw [(h.cov _ hy).2.2,card_erase_of_mem (h.za hy),h.gc.1,c,f] at v
  omega

lemma uncharged (hy : y ∈ kind Z S E F 3 j) (out : y ∉ fee Z E)
    (t) (te : t ∈ E) (ts : t ∉ S y) :
    2 ≤ ((E.erase t).filter fun l => ¬ Disjoint t l).card := by
  obtain ⟨hy,k,_⟩ := mem_filter.mp hy
  have ty : y ∉ t := fun m => out (mem_inter.mpr ⟨hy,mem_biUnion.mpr ⟨t,te,m⟩⟩)
  have v := hit_need (h.cov _ hy) (h.el _ te).1 ts (S y ∩ E) inter_subset_left
  rw [erase_eq_of_notMem ty,h.six _ te,k] at v
  have inc : S y ∩ E ⊆ E.erase t :=
    fun l hl => mem_erase.mpr ⟨fun eq => ts (eq ▸ (mem_inter.mp hl).1),(mem_inter.mp hl).2⟩
  have w := card_le_card (filter_subset_filter (fun l => ¬ Disjoint t l) inc)
  omega

lemma unique4 (hx : x ∈ kind Z S E F i j) (hy : y ∈ Z)
    (size : i+j=4) (sub : S x ∩ E ⊆ S y ∩ E) (sb : S x ∩ F ⊆ S y ∩ F) :
    x=y := by
  obtain ⟨hx,u,v⟩ := mem_filter.mp hx
  have eq : (long E F (S x)).card=4 := by rw [long_card h.six h.five,u,v,size]
  have z : ((long E F (S x)).biUnion id).card ≤ 24 := by
    have b : ((long E F (S x)).biUnion id).card ≤ ∑ l ∈ long E F (S x),l.card := card_biUnion_le
    have r := b.trans (sum_le_sum (g:=fun _ => 6) (fun l hl => h.cap _ hx l (long_sub hl)))
    rw [sum_const,smul_eq_mul,eq] at r
    exact r
  exact shared_four h.gc (h.za hx) (h.za hy) (h.cov _ hx) (h.cov _ hy) long_sub
    (Subset.trans (union_subset_union sub sb) long_sub) eq z (long_small (h.small _ hx))

lemma unique5 (hx : x ∈ kind Z S E F i j) (hy : y ∈ Z)
    (size : i+j=5) (sub : S x ∩ E ⊆ S y ∩ E) (sb : S x ∩ F ⊆ S y ∩ F)
    (mass : ((long E F (S x)).biUnion id).card ≤ 28) :
    x=y := by
  obtain ⟨hx,u,v⟩ := mem_filter.mp hx
  have eq : (long E F (S x)).card=5 := by rw [long_card h.six h.five,u,v,size]
  exact shared_five h.gc (h.za hx) (h.za hy) (h.cov _ hx) (h.cov _ hy) long_sub
    (Subset.trans (union_subset_union sub sb) long_sub) eq mass (long_small (h.small _ hx))

lemma same32 (hx : x ∈ kind Z S E F 3 2) (hy : y ∈ kind Z S E F 3 2)
    (eq : S x ∩ E = S y ∩ E) : x=y := by
  refine h.unique5 hx (mem_filter.mp hy).1 rfl eq.subset (by rw [h.fullF hx,h.fullF hy]) ?_
  have z := long_upper (B:=S x) h.six h.five
  rw [(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2] at z
  exact card_biUnion_le.trans z

lemma pair_code (hx : x ∈ kind Z S E F 3 j) :
    ∃ a ∈ E,∃ b ∈ E,a ≠ b ∧ ¬ Disjoint a b := by
  exact cross_pair (h.cov _ (mem_filter.mp hx).1) h.el h.ne (mem_filter.mp hx).2.1

lemma bound41 (meet : ∃ a ∈ E,∃ b ∈ E,a ≠ b ∧ ¬ Disjoint a b) :
    Set.InjOn (choice F S) ↑(kind Z S E F 4 1) := by
  intro x hx y hy eq
  change S x ∩ F=S y ∩ F at eq
  refine h.unique5 hx (mem_filter.mp hy).1 rfl (by rw [h.fullE hx,h.fullE hy]) eq.subset ?_
  obtain ⟨a,ae,b,be,ne,nd⟩ := meet
  have inc : E ⊆ long E F (S x) := by unfold long;rw [h.fullE hx];exact subset_union_left
  have k := overlap_tax (inc ae)
  have v := long_upper (B:=S x) h.six h.five
  rw [(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2] at v
  have pos : 0 < (((long E F (S x)).erase a).filter fun l => ¬ Disjoint a l).card :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,inc be⟩,nd⟩⟩
  omega

lemma cap41 : (kind Z S E F 4 1).card ≤ 4 := by
  by_cases m : ∃ l ∈ F,∀ t ∈ E,Disjoint l t
  · obtain ⟨l,lf,dis⟩ := m
    refine (card_le_card ?_).trans (h.use l lf)
    intro x hx
    have zx := (mem_filter.mp hx).1
    refine mem_filter.mpr ⟨zx,?_⟩
    by_contra n
    have v := hit_need (h.cov x zx) (h.fl _ lf).1 n E (inter_eq_right.mp (h.fullE hx))
    have z : E.filter (fun t => ¬ Disjoint l t) = ∅ :=
      eq_empty_of_forall_notMem fun t ht => (mem_filter.mp ht).2 (dis t (mem_filter.mp ht).1)
    rw [z,card_empty,h.ne] at v
    have k := erase_cost l x
    rw [h.five l lf] at k
    omega
  have inj : Set.InjOn (choice F S) ↑(kind Z S E F 4 1) := by
    intro x hx y hy eq
    change S x ∩ F=S y ∩ F at eq
    refine h.unique5 hx (mem_filter.mp hy).1 rfl (by rw [h.fullE hx,h.fullE hy]) eq.subset ?_
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (S x ∩ F).card by rw [(mem_filter.mp hx).2.2];decide)
    obtain ⟨t,te,nd⟩ : ∃ t ∈ E,¬ Disjoint l t := by
      by_contra! n
      exact m ⟨l,(mem_inter.mp hl).2,n⟩
    have inc : E ⊆ long E F (S x) := by unfold long;rw [h.fullE hx];exact subset_union_left
    have k := overlap_tax (show l ∈ long E F (S x) from mem_union_right _ hl)
    have v := long_upper (B:=S x) h.six h.five
    rw [(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2] at v
    have ne : t ≠ l := by
      have := h.six _ te
      have := h.five _ (mem_inter.mp hl).2
      rintro rfl
      omega
    have pos : 0 < (((long E F (S x)).erase l).filter fun r => ¬ Disjoint l r).card :=
      card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,inc te⟩,nd⟩⟩
    omega
  rw [← card_image_of_injOn inj]
  have sub : (kind Z S E F 4 1).image (choice F S) ⊆ F.powerset := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr inter_subset_right
  exact (card_le_card sub).trans (by rw [card_powerset,h.nf];decide)
end EdgeData
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
namespace EdgeData
variable (h : EdgeData A Z S E F) {i j : ℕ}

lemma image_one (Z : Finset Point) (S : Picks) (E F : Sheet) (i : ℕ) :
    (kind Z S E F i 1).image (choice F S) ⊆ F.powersetCard 1 := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp hx).2.2⟩

lemma outside (Z : Finset Point) (S : Picks) (E F : Sheet) (i j : ℕ) :
    kind Z S E F i j ⊆ Z := filter_subset _ _

include h
lemma force_omit (hx : x ∈ kind Z S E F 3 j) (out : x ∉ fee Z E)
    (te : t ∈ E) (tn : t ∉ S x) (hy : y ∈ kind Z S E F 3 1) :
    S y ∩ E = E.erase t := by
  have v := h.uncharged hx out t te tn
  obtain ⟨w,we,wy,eq⟩ := h.missing_line hy
  by_cases u : w=t
  · rwa [u] at eq
  have ts : t ∈ S y :=
    (mem_inter.mp (show t ∈ S y ∩ E by rw [eq]; exact mem_erase.mpr ⟨Ne.symm u,te⟩)).1
  have k := h.kind_tax hy ts
  let D := (E.erase t).filter fun l => ¬ Disjoint t l
  have sub : D.erase w ⊆ ((S y).erase t).filter fun l => ¬ Disjoint t l := by
    intro b hb
    obtain ⟨bw,hb⟩ := mem_erase.mp hb
    obtain ⟨bt,nd⟩ := mem_filter.mp hb
    obtain ⟨bt,be⟩ := mem_erase.mp bt
    have bs : b ∈ S y ∩ E := by rw [eq];exact mem_erase.mpr ⟨bw,be⟩
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨bt,(mem_inter.mp bs).1⟩,nd⟩
  have a := card_le_card sub
  have n : 2 ≤ D.card := v
  by_cases i : w ∈ D
  · rw [card_erase_of_mem i] at a;omega
  rw [erase_eq_of_notMem i] at a
  omega

lemma no40 (hx : x ∈ kind Z S E F 3 j) (out : x ∉ fee Z E)
    (hy : y ∈ kind Z S E F 4 0) : False := by
  obtain ⟨t,te,tn,_⟩ := h.missing_line hx
  have v := h.uncharged hx out t te tn
  have ey := inter_eq_right.mp (h.fullE hy)
  have k := h.kind_tax hy (ey te)
  have sub : E.erase t ⊆ (S y).erase t := erase_subset_erase t ey
  have := v.trans (card_le_card (filter_subset_filter _ sub))
  omega

lemma pay32 (hx : x ∈ kind Z S E F 3 1) :
    kind Z S E F 3 2 ⊆ fee Z E := by
  intro y hy
  by_contra out
  obtain ⟨t,te,tn,r⟩ := h.missing_line hy
  have eq := h.force_omit hy out te tn hx
  have xy := h.unique4 hx (mem_filter.mp hy).1 rfl
    (by rw [eq,r]) (by rw [h.fullF hy];exact inter_subset_right)
  subst y
  have := (mem_filter.mp hy).2.2
  have := (mem_filter.mp hx).2.2
  omega

lemma pay31 (hx : x ∈ kind Z S E F 3 1) (out : x ∉ fee Z E) :
    Set.InjOn (choice F S) ↑(kind Z S E F 3 1) := by
  obtain ⟨t,te,tn,_⟩ := h.missing_line hx
  intro y hy z hz e
  change S y ∩ F = S z ∩ F at e
  exact h.unique4 hy (mem_filter.mp hz).1 rfl
    (by rw [h.force_omit hx out te tn hy,h.force_omit hx out te tn hz]) e.subset

lemma no40pair (hy : y ∈ kind Z S E F 4 0) :
    Set.InjOn (choice F S) ↑(kind Z S E F 3 1) := by
  intro x hx z hz eq
  change S x ∩ F = S z ∩ F at eq
  by_cases e : S x ∩ E=S z ∩ E
  · exact h.unique4 hx (mem_filter.mp hz).1 rfl e.subset eq.subset
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (S x ∩ F).card by rw [(mem_filter.mp hx).2.2];decide)
  have fl := h.fl f (mem_inter.mp hf).2
  have ny : f ∉ S y := by
    intro i
    have pos : 0 < (S y ∩ F).card := card_pos.mpr ⟨f,mem_inter.mpr ⟨i,(mem_inter.mp hf).2⟩⟩
    exact Nat.ne_of_gt pos (mem_filter.mp hy).2.2
  have v := hit_need (h.cov _ (mem_filter.mp hy).1) fl.1 ny E (inter_eq_right.mp (h.fullE hy))
  have k := erase_cost f y
  rw [h.ne] at v
  rw [fl.2] at k
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (E.filter fun l => ¬ Disjoint f l).card by omega)
  obtain ⟨be,nd⟩ := mem_filter.mp hb
  have n : b ≠ f := by
    have u := h.six _ be
    have w := fl.2
    rintro rfl
    omega
  have missing (p) (hp : p ∈ kind Z S E F 3 1) (fp : f ∈ S p ∩ F) :
      S p ∩ E=E.erase b := by
    apply eq_of_subset_of_card_le
    · intro t ht
      refine mem_erase.mpr ⟨?_,(mem_inter.mp ht).2⟩
      rintro rfl
      have d := h.kind_tax hp (mem_inter.mp fp).1
      have pos : 0 < (((S p).erase f).filter fun l => ¬ Disjoint f l).card :=
        card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_erase.mpr ⟨n,(mem_inter.mp ht).1⟩,nd⟩⟩
      omega
    rw [card_erase_of_mem be,h.ne,(mem_filter.mp hp).2.1]
  exact (e ((missing _ hx hf).trans (missing _ hz (eq ▸ hf)).symm)).elim

lemma bound40 (hx : x ∈ kind Z S E F 4 0) (hy : y ∈ kind Z S E F 4 j) :
    x=y := by
  apply h.unique4 hx (mem_filter.mp hy).1 rfl
  · rw [h.fullE hx,h.fullE hy]
  rw [card_eq_zero.mp (mem_filter.mp hx).2.2]
  exact empty_subset _
end EdgeData
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
namespace EdgeData
variable (h : EdgeData A Z S E F) {i j : ℕ}
include h

lemma few31 (hx : x ∈ kind Z S E F 3 1) :
    (kind Z S E F 3 1).card ≤ 2 * ((kind Z S E F 3 1).image (choice F S)).card := by
  obtain ⟨a,ae,b,be,ab,nd⟩ := h.pair_code hx
  let A := kind Z S E F 3 1
  have pick (y) (hy : y ∈ A) := h.missing_line hy
  choose! t ht hn hs using pick
  have p (y) (hy : y ∈ A) : t y ∈ ({a,b} : Sheet) := by
    by_contra n
    simp only [mem_insert,mem_singleton,not_or] at n
    have aa : a ∈ S y ∩ E := by rw [hs y hy];exact mem_erase.mpr ⟨Ne.symm n.1,ae⟩
    have bb : b ∈ S y ∩ E := by rw [hs y hy];exact mem_erase.mpr ⟨Ne.symm n.2,be⟩
    have v := h.kind_tax hy (mem_inter.mp aa).1
    have k : 0 < (((S y).erase a).filter fun l => ¬ Disjoint a l).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨ab.symm,(mem_inter.mp bb).1⟩,nd⟩⟩
    omega
  let J := ({a,b} : Sheet) ×ˢ A.image (choice F S)
  have bound : A.card ≤ J.card := by
    refine card_le_card_of_injOn (fun y => (t y,choice F S y)) ?_ ?_
    · exact fun y hy => mem_product.mpr ⟨p y hy,mem_image_of_mem _ hy⟩
    intro y hy z hz eq
    have e : t y=t z := congrArg Prod.fst eq
    have f : S y ∩ F = S z ∩ F := congrArg Prod.snd eq
    exact h.unique4 hy (mem_filter.mp hz).1 rfl (by rw [hs _ hy,hs _ hz,e]) f.subset
  unfold J at bound
  rwa [card_product,card_pair ab] at bound

lemma three32 : (kind Z S E F 3 2 \ fee Z E).card ≤ 3 := by
  let V := kind Z S E F 3 2 \ fee Z E
  have pick (y) (hy : y ∈ V) := h.missing_line (mem_sdiff.mp hy).1
  choose! t ht hn hs using pick
  by_cases n : V.Nonempty
  · obtain ⟨x,hx⟩ := n
    have u := h.uncharged (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 (t x) (ht _ hx) (hn _ hx)
    obtain ⟨D,sub,k⟩ := exists_subset_card_eq u
    have de : D ⊆ E := sub.trans ((filter_subset _ _).trans (erase_subset _ _))
    have nd : t x ∉ D := fun hx' => (mem_erase.mp (mem_filter.mp (sub hx')).1).1 rfl
    have extra : (insert (t x) D).card < E.card := by rw [card_insert_of_notMem nd,k,h.ne];decide
    obtain ⟨b,be,nb⟩ := exists_mem_notMem_of_card_lt_card extra
    simp only [mem_insert,not_or] at nb
    have bound : V.card ≤ (E.erase b).card := by
      refine card_le_card_of_injOn t ?_ ?_
      · intro y hy
        refine mem_erase.mpr ⟨?_,ht _ hy⟩
        intro eq
        have ty : t x ∈ S y := by
          have z : t x ∈ S y ∩ E := by rw [hs _ hy,eq];exact mem_erase.mpr ⟨Ne.symm nb.1,ht _ hx⟩
          exact (mem_inter.mp z).1
        have cost := h.kind_tax (mem_sdiff.mp hy).1 ty
        have incl : D ⊆ ((S y).erase (t x)).filter fun l => ¬ Disjoint (t x) l := by
          intro l hl
          obtain ⟨ne,dis⟩ := mem_filter.mp (sub hl)
          have ls : l ∈ S y ∩ E := by
            rw [hs _ hy,eq]
            exact mem_erase.mpr ⟨fun e => nb.2 (e ▸ hl),de hl⟩
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp ne).1,(mem_inter.mp ls).1⟩,dis⟩
        have := card_le_card incl
        omega
      intro y hy z hz e
      exact h.same32 (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1 (by rw [hs _ hy,hs _ hz,e])
    rw [card_erase_of_mem be,h.ne] at bound
    exact bound
  change V.card ≤ 3
  rw [not_nonempty_iff_eq_empty.mp n,card_empty]
  decide

lemma distinct41 (hx : x ∈ kind Z S E F 3 1) :
    ((kind Z S E F 3 1).image (choice F S)).card + (kind Z S E F 4 1).card ≤ 2 := by
  have di : Disjoint ((kind Z S E F 3 1).image (choice F S))
      ((kind Z S E F 4 1).image (choice F S)) := by
    apply disjoint_left.mpr
    intro t ht kt
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨z,hz,e⟩ := mem_image.mp kt
    have eq : S z ∩ F=S y ∩ F := e
    have yz := h.unique4 hy (mem_filter.mp hz).1 rfl
      (by rw [h.fullE hz];exact inter_subset_right) eq.symm.subset
    subst y
    have := (mem_filter.mp hy).2.1
    have := (mem_filter.mp hz).2.1
    omega
  have v := card_le_card (union_subset (image_one Z S E F 3) (image_one Z S E F 4))
  rw [card_union_of_disjoint di,card_image_of_injOn (h.bound41 (h.pair_code hx)),
    card_powersetCard,h.nf] at v
  exact v
end EdgeData
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
namespace EdgeData
variable (h : EdgeData A Z S E F) {i j : ℕ}
include h
lemma charge_bound :
    2*(kind Z S E F 3 1).card + 2*(kind Z S E F 4 0).card +
      (kind Z S E F 3 2).card + (kind Z S E F 4 1).card ≤ 5+(fee Z E).card := by
  have b : (kind Z S E F 4 0).card ≤ 1 := card_le_one.mpr fun _ u _ v => h.bound40 u v
  have d (x) (hx : x ∈ kind Z S E F 4 0) : (kind Z S E F 4 1).card=0 := by
    by_contra! n
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    have e := h.bound40 hx hy
    subst y
    have := (mem_filter.mp hx).2.2
    have := (mem_filter.mp hy).2.2
    omega
  have c : (kind Z S E F 3 2).card ≤ 3+(fee Z E).card := by
    have z := h.three32
    have r := card_sdiff_add_card_inter (kind Z S E F 3 2) (fee Z E)
    have k : ((kind Z S E F 3 2) ∩ fee Z E).card ≤ (fee Z E).card := card_le_card inter_subset_right
    omega
  by_cases n : (kind Z S E F 3 1).Nonempty
  · obtain ⟨x,hx⟩ := n
    have cd := h.distinct41 hx
    have cnt := h.few31 hx
    have val := card_le_card (h.pay32 hx)
    have join (pay : kind Z S E F 3 1 ⊆ fee Z E) :
        (kind Z S E F 3 1).card+(kind Z S E F 3 2).card ≤ (fee Z E).card := by
      have di : Disjoint (kind Z S E F 3 1) (kind Z S E F 3 2) := by
        apply disjoint_left.mpr
        intro p hp hq
        have := (mem_filter.mp hp).2.2
        have := (mem_filter.mp hq).2.2
        omega
      rw [← card_union_of_disjoint di]
      exact card_le_card (union_subset pay (h.pay32 hx))
    by_cases non : (kind Z S E F 4 0).Nonempty
    · obtain ⟨y,hy⟩ := non
      have v := d _ hy
      have w := join (fun p hp => by by_contra no;exact h.no40 hp no hy)
      rw [card_image_of_injOn (h.no40pair hy)] at cd
      omega
    have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
    have p := card_pos.mpr (show ((kind Z S E F 3 1).image (choice F S)).Nonempty from
      ⟨_,mem_image_of_mem _ hx⟩)
    by_cases inF : kind Z S E F 3 1 ⊆ fee Z E
    · have := join inF
      omega
    obtain ⟨y,hy,no⟩ := not_subset.mp inF
    rw [card_image_of_injOn (h.pay31 hy no)] at cd
    omega
  have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp n)
  by_cases non : (kind Z S E F 4 0).Nonempty
  · obtain ⟨y,hy⟩ := non
    have := d _ hy
    omega
  have q := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
  by_cases v : (kind Z S E F 3 2).Nonempty
  · obtain ⟨y,hy⟩ := v
    have m := card_le_card (image_one Z S E F 4)
    rw [card_image_of_injOn (h.bound41 (h.pair_code hy)),card_powersetCard,h.nf] at m
    change (kind Z S E F 4 1).card ≤ 2 at m
    omega
  have r := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp v)
  have := h.cap41
  omega
end EdgeData
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
lemma ext_fees (ms : C.card=20) (carrier : ∀ l ∈ C,IsLine A l)
    (ex : ∀ t ∈ E,IsLine A t ∧ t.card=6 ∧ t ∉ C)
    (base : ∀ p ∈ A,3 + (if p ∈ Z then 1 else 0) ≤ (C.filter fun l => p ∈ l).card) :
    ((C ×ˢ E).filter fun p => Disjoint p.1 p.2).card + (fee Z E).card ≤ 2*E.card := by
  have low (t) (ht : t ∈ E) : 18 + (t ∩ Z).card ≤ ∑ l ∈ C,(l ∩ t).card := by
    have v := sum_le_sum (s:=t) (fun x hx => base x ((ex _ ht).1.sub hx))
    rw [sum_add_distrib,sum_const,smul_eq_mul,(ex t ht).2.1,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,FourFam.occ] at v
    exact v
  have h := sum_le_sum low
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at h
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
  have sub : fee Z E ⊆ E.biUnion (fun t => t ∩ Z) := by
    intro x hx
    obtain ⟨z,u⟩ := mem_inter.mp hx
    obtain ⟨t,he,xt⟩ := mem_biUnion.mp u
    exact mem_biUnion.mpr ⟨t,he,mem_inter.mpr ⟨xt,z⟩⟩
  have v := (card_le_card sub).trans card_biUnion_le
  omega

end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

lemma pair_anchor (gc : IsGC 7 A) (xa : x ∈ A) (cov : IsCover A x B)
    (small : ∀ l ∈ B,l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (cap : ∀ l ∈ B,l ≠ a → l ≠ b → l.card ≤ 6) (seven : a.card=7)
    (five : ∀ l ∈ F,l.card=5)
    (pair : ∀ l ∈ B ∩ C,l ≠ a → l ≠ b → ¬ Disjoint a l) (sb : b.card=7) (bc : b ∈ C)
    (ha : a ∈ B ∩ C) :
    5 ≤ (B ∩ C).card + (B ∩ E).card + (B ∩ (F.filter fun l => Disjoint a l)).card +
      (B ∩ (E.filter fun l => Disjoint a l)).card + 2*(if b ∈ B then 1 else 0) := by
  have ab := (mem_inter.mp ha).1
  have ac := (mem_inter.mp ha).2
  have v (l) (hl : l ∈ B) :
      (l \ a).card + (if l = a then 5 else 0) ≤
        4 + (if l ∈ C then 1 else 0) + (if l ∈ E then 1 else 0) +
          (if l ∈ F.filter (fun l => Disjoint a l) then 1 else 0) +
          (if l ∈ E.filter (fun l => Disjoint a l) then 1 else 0) + 2*(if l=b then 1 else 0) := by
    have h := card_sdiff_add_card_inter l a
    by_cases eq : l=a
    · subst l; simp [ac] <;> omega
    by_cases v : l=b
    · subst l; rw [if_neg eq,if_pos bc,if_pos rfl];omega
    have k := cap _ hl eq v
    rw [if_neg eq]
    have hit (n : ¬ Disjoint a l) : 0 < (l ∩ a).card := by
      by_contra! z
      exact n (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm];exact card_eq_zero.mp (by omega)))
    by_cases c : l ∈ C
    · have := hit (pair l (mem_inter.mpr ⟨hl,c⟩) eq v)
      rw [if_pos c]; omega
    by_cases e : l ∈ E
    · rw [if_pos e]
      by_cases d : Disjoint a l
      · rw [if_pos (mem_filter.mpr ⟨e,d⟩)];omega
      have := hit d
      omega
    by_cases f : l ∈ F
    · have := five l f
      by_cases d : Disjoint a l
      · rw [if_pos (mem_filter.mpr ⟨f,d⟩)];omega
      have := hit d
      omega
    have := small _ hl c e f
    omega
  have vb := sum_le_sum v
  simp only [sum_add_distrib,sum_ite_eq',← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,cov.1,if_pos ab] at vb
  have sub : B.biUnion id ⊆ a ∪ B.biUnion (fun l => l \ a) := by
    intro y hy
    by_cases ya : y ∈ a
    · exact mem_union_left _ ya
    obtain ⟨u,hu,yu⟩ := mem_biUnion.mp hy
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨yu,ya⟩⟩)
  have z := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at z
  omega

lemma three_tax (gc : IsGC 7 A) (xa : x ∈ A) (cov : IsCover A x B)
    (small : ∀ l ∈ B,l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (cap : ∀ l ∈ B,l ≠ a → l ≠ b → l.card ≤ 6)
    (five : ∀ l ∈ F,l.card=5)
    (sa : a.card=7) (sb : b.card=7)
    (ha : a ∈ B ∩ C) (hb : b ∈ B ∩ C) (ab : a ≠ b)
    (pair : ∀ t ∈ B ∩ C,t ≠ a → t ≠ b → ¬ Disjoint a t ∧ ¬ Disjoint b t)
    (count : (B ∩ C).card=3) : 1 ≤ (B ∩ E).card+(B ∩ F).card := by
  have n : ({a,b} : Finset (Finset Point)).card < (B ∩ C).card := by rw [card_pair ab,count];decide
  obtain ⟨t,ht,no⟩ := exists_mem_notMem_of_card_lt_card n
  simp only [mem_insert,mem_singleton,not_or] at no
  obtain ⟨u,v⟩ := pair t ht no.1 no.2
  have w := overlap_tax (mem_inter.mp ht).1
  have big : 1 < ((B.erase t).filter fun l => ¬ Disjoint t l).card := by
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm no.1,(mem_inter.mp ha).1⟩,
      fun d => u d.symm⟩,b,mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm no.2,(mem_inter.mp hb).1⟩,
      fun d => v d.symm⟩,ab⟩
  rw [cov.2.2,card_erase_of_mem xa,gc.1] at w
  have per (l) (hl : l ∈ B) :
      l.card ≤ 4 + 2*(if l ∈ C then 1 else 0) + 2*(if l ∈ E then 1 else 0) +
        (if l ∈ F then 1 else 0) + (if l=a then 1 else 0) + (if l=b then 1 else 0) := by
    by_cases h : l=a
    · subst l;rw [if_pos (mem_inter.mp ha).2,if_pos rfl];omega
    by_cases k : l=b
    · subst l;rw [if_pos (mem_inter.mp hb).2,if_pos rfl];omega
    have b := cap l hl h k
    by_cases c : l ∈ C
    · rw [if_pos c];omega
    by_cases e : l ∈ E
    · rw [if_pos e];omega
    by_cases f : l ∈ F
    · rw [if_pos f,five _ f];omega
    have := small _ hl c e f;omega
  have z := sum_le_sum per
  simp only [sum_add_distrib,sum_ite_eq',← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,mul_one,cov.1,if_pos (mem_inter.mp ha).1,if_pos (mem_inter.mp hb).1] at z
  omega

lemma missed_force (cov : IsCover A x B) (al : IsLine A a) (sa : a.card=7)
    (db : Disjoint a b) (dt : Disjoint a t) (bt : b ≠ t)
    (hb : b ∈ B) (ht : t ∈ B) : a ∈ B := by
  by_contra n
  have v := hit_need cov al n {b,t} (insert_subset hb (singleton_subset_iff.mpr ht))
  have k := erase_cost a x
  have z : ({b,t} : Finset (Finset Point)).filter (fun r => ¬ Disjoint a r) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨h,d⟩ := mem_filter.mp hl
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> contradiction
  rw [card_pair bt,z,card_empty] at v
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
set_option maxHeartbeats 1500000 in
lemma pair_budget (gc : IsGC 7 A) (g : G.card=4)
    (fam : ∀ R ∈ G,DenseFamily A R)
    (sep : ∀ R ∈ G,∀ Q ∈ G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G,Z ⊆ R.biUnion id)
    (za : Z ⊆ A) (zs : Z.card=12)
    (defz : Z=A \ G.biUnion fun R => A \ R.biUnion id)
    (cov : ∀ x ∈ A,IsCover A x (S x))
    (thin : ∀ R ∈ G,∀ x ∈ Z,(S x ∩ R).card ≤ 2 ∧ ((S x ∩ R).card=2 → ((S x ∩ R).biUnion id).card=14))
    (rare : ∀ l ∈ G.biUnion id,l.card=7 → (Z ∩ l).card ≤ 1)
    (sizes : ∀ l ∈ G.biUnion id,5 ≤ l.card ∧ l.card ≤ 7)
    (usage : ∀ l ∈ G.biUnion id,
      (l.card=5 → (Z.filter fun x => l ∈ S x).card=0) ∧ (l.card=6 → (Z.filter fun x => l ∈ S x).card ≤ 1))
    (per : ∀ R ∈ G,(∑ l ∈ R,l.card) ≤ 31)
    (two : ((G.biUnion id).filter fun l => l.card=7) = {a,b}) (ab : a≠b) :
    (∑ x ∈ Z,(S x ∩ G.biUnion id).card) ≤ 12+((∑ R ∈ G,∑ l ∈ R,l.card)-120)+
       (Z.filter fun x => a ∈ S x).card+(Z.filter fun x => b ∈ S x).card := by
  let f := fun l : Finset Point => (Z.filter fun x => l ∈ S x).card
  let K := fun Q : Finset (Finset Point) => Q.filter fun l => l.card=7
  have inc (Q) (hq : Q ∈ G) : Q ⊆ G.biUnion id :=
    fun l hl => mem_biUnion.mpr ⟨Q,hq,hl⟩
  have row (Q) (hq : Q ∈ G) :
      (∑ l ∈ Q,f l) + 2*(K Q).card + 30 ≤ 4+(∑ l ∈ Q,l.card) + ∑ l ∈ K Q,f l := by
    let U := Q.filter fun l => l.card=6 ∧ ∃ x ∈ Z,l ∈ S x
    have kl : (K Q).card ≤ 2 := by
      have z := card_le_card (filter_subset_filter (fun l => l.card=7) (inc Q hq))
      rw [two,card_pair ab] at z
      exact z
    have n : 30 ≤ ∑ l ∈ Q,l.card := (fam _ hq).2.2.ge.trans card_biUnion_le
    have b := per _ hq
    by_cases zero : (K Q).card=0
    · have small (l) (hl : l ∈ Q) : l.card ≤ 6 := by
        have := (sizes _ (inc Q hq hl)).2
        have v : l.card ≠ 7 := fun s => Nat.ne_of_gt
          (card_pos.mpr (show (K Q).Nonempty from ⟨l,mem_filter.mpr ⟨hl,s⟩⟩)) zero
        omega
      obtain ⟨six,sum⟩ := row_sixes (fam Q hq) small
      have cost (l) (hl : l ∈ Q) : 3*f l ≤ (l ∩ Z).card := by
        have u : f l ≤ 1 := (usage _ (inc Q hq hl)).2 (six l hl)
        by_cases v : 0 < f l
        · obtain ⟨x,k⟩ := card_pos.mp v
          obtain ⟨xz,lx⟩ := mem_filter.mp k
          have w := three_core gc g fam sep (fun D hd => core _ hd xz) (cov _ (za xz))
            (inc Q hq hl) lx (six l hl) defz
          omega
        omega
      have v := (sum_le_sum cost).trans (sum Z (core _ hq))
      rw [← mul_sum,zs] at v
      omega
    let price := (∑ l ∈ Q,l.card)-30
    have z := FourGrid.used_sixes
      (fun l hl => ((fam _ hq).2.1 l hl).sub) (fun l hl => (sizes _ (inc _ hq hl)).2)
      (fun l hl => rare l (inc Q hq hl)) (fun x hx => And.intro (cov x (za hx)).1 (cov x (za hx)).2.2)
      (fun x hx l hl t ht => ((fam _ hq).2.1 l hl).overlap ((cov x (za hx)).2.1 t ht)) (thin Q hq)
      price (by unfold price;omega) (by rw [(fam Q hq).2.2];unfold price;omega)
    have w : U.card + 2*(K Q).card ≤ 4+price := by
      have p : 1 ≤ (K Q).card → U.card ≤ 1+price := z.1
      have q : 2 ≤ (K Q).card → U.card ≤ price := z.2.1
      omega
    have v (l) (hl : l ∈ Q \ K Q) : f l ≤ if l ∈ U then 1 else 0 := by
      obtain ⟨lq,nk⟩ := mem_sdiff.mp hl
      have m := inc _ hq lq
      have s := sizes _ m
      have n7 : l.card ≠ 7 := fun t => nk (mem_filter.mpr ⟨lq,t⟩)
      by_cases eq : l.card=5
      · have : f l=0 := (usage l m).1 eq
        omega
      have t : l.card=6 := by omega
      split
      · exact (usage l m).2 t
      rename_i no
      exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
        no (mem_filter.mpr ⟨lq,t,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
    have h := sum_le_sum v
    rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one] at h
    have m : (∑ l ∈ Q \ K Q,f l) ≤ U.card := h.trans (card_le_card inter_subset_right)
    rw [← sum_sdiff (show K Q ⊆ Q from filter_subset _ _)]
    unfold price at w
    omega
  have ds : (G : Set (Finset (Finset Point))).PairwiseDisjoint id := fun _ h _ k n => (sep _ h _ k n).1
  have eq : G.biUnion K = {a,b} := by
    rw [← two]
    ext l
    simp [K]
    exact ⟨fun ⟨q,hq,lq,z⟩ => ⟨⟨q,hq,lq⟩,z⟩,fun ⟨⟨q,hq,lq⟩,z⟩ => ⟨q,hq,lq,z⟩⟩
  have dk : (G : Set (Finset (Finset Point))).PairwiseDisjoint K := by
    intro R hr Q hq n
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (sep R hr Q hq n).1
  have w := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_biUnion dk,sum_const,smul_eq_mul,g,
    sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,g,← sum_biUnion dk,eq,card_pair ab,
    sum_insert (by simp [ab]),sum_singleton] at w
  rw [sum_inter,sum_biUnion ds]
  change (∑ Q ∈ G,∑ l ∈ Q,f l) ≤ 12+((∑ Q ∈ G,∑ l ∈ Q,l.card)-120)+f a+f b
  omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
lemma strict_codes (gc : IsGC 7 A) (za : Z ⊆ A) (cov : ∀ x ∈ Z,IsCover A x (S x))
    (cap : ∀ x ∈ Z,∀ l ∈ S x,l.card ≤ 6)
    (small : ∀ x ∈ Z,∀ l ∈ S x,l ∉ E → l ∉ F → l.card ≤ 4)
    (el : ∀ l ∈ E,IsLine A l ∧ l.card=6)
    (fs : ∀ l ∈ F,l.card=5)
    (ne : E.card=4)
    (four : ∀ x ∈ Z,(S x ∩ E).card + (S x ∩ F).card=4)
    (three : ∀ x ∈ Z,(S x ∩ E).card=3) : Z.card ≤ 2*F.card := by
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
  by_cases exists3 : ∃ x ∈ Z,(S x ∩ E).card=3
  · obtain ⟨x,hx,u⟩ := exists3
    obtain ⟨a,ae,b,be,ab,meet⟩ := cross_pair (cov _ hx) el ne u
    let W := ({a,b} : Finset (Finset Point)) ×ˢ F
    let J := W.image (fun p => insert p.2 (E.erase p.1))
    have inc : Z.image D ⊆ J := by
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
        refine mem_image.mpr ⟨(v,l),mem_product.mpr ⟨hv,(mem_inter.mp h).2⟩,?_⟩
        simp [D,f,eq]
      exact (r (three _ hy)).elim
    have v := card_le_card inc
    have k : J.card ≤ W.card := card_image_le
    have w : W.card = 2*F.card := by unfold W;rw [card_product,card_pair ab]
    omega
  have z := eq_empty_of_forall_notMem (s:=Z) fun x hx => exists3 ⟨x,hx,three _ hx⟩
  rw [z,image_empty,card_empty]
  exact Nat.zero_le _

lemma both_seven (cov : IsCover A x B) (cap : Capped A 7)
    (thin : (B ∩ R).card ≤ 2 ∧ ((B ∩ R).card=2 → ((B ∩ R).biUnion id).card=14))
    (ha : a ∈ B ∩ R) (hb : b ∈ B ∩ R) (n : a ≠ b) : a.card=7 ∧ b.card=7 := by
  have eq : B ∩ R={a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [card_pair n]
    exact thin.1
  have size := thin.2 (by rw [eq,card_pair n])
  rw [eq,biUnion_insert,singleton_biUnion,id_eq,id_eq] at size
  have := (cov.2.1 a (mem_inter.mp ha).1).le cap
  have := (cov.2.1 b (mem_inter.mp hb).1).le cap
  have := card_union_le a b
  omega

lemma cross_rows (gc : IsGC 7 A) (d : DenseFamily A R) (e : DenseFamily A Q)
    (apart : Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ar : a ∈ R) (bq : b ∈ Q) (xr : x ∈ R.biUnion id) (xq : x ∈ Q.biUnion id)
    (cov : IsCover A x B) (ab : a ∈ B) : ¬ Disjoint a b := by
  have v := poly_full_row gc d e apart.1 apart.2 ar xr xq cov ab
  have k := poly_row_meets d e apart.1 ar v.1 bq
  intro h
  rw [disjoint_iff_inter_eq_empty.mp h,card_empty] at k
  contradiction

lemma pair_contact (gc : IsGC 7 A) (cap : Capped A 7)
    (fam : ∀ R ∈ G,DenseFamily A R)
    (sep : ∀ R ∈ G,∀ Q ∈ G,R ≠ Q → Disjoint R Q ∧
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G,x ∈ R.biUnion id) (cov : IsCover A x B)
    (thin : ∀ R ∈ G,(B ∩ R).card ≤ 2 ∧ ((B ∩ R).card=2 → ((B ∩ R).biUnion id).card=14))
    (ha : a ∈ B ∩ G.biUnion id) (hb : b ∈ B ∩ G.biUnion id) (n : a ≠ b)
    (small : b.card ≤ 6) : ¬ Disjoint a b := by
  obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (mem_inter.mp ha).2
  obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp (mem_inter.mp hb).2
  by_cases eq : R=Q
  · subst Q
    have z := both_seven cov cap (thin _ hr) (mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩)
      (mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩) n
    omega
  exact cross_rows gc (fam _ hr) (fam _ hq) (sep _ hr _ hq eq) ar bq (core _ hr) (core _ hq)
    cov (mem_inter.mp ha).1

lemma one_solo (g : G.card=4) (cov : IsCover A x B) (cap : Capped A 7)
    (thin : ∀ R ∈ G,(B ∩ R).card ≤ 2 ∧ ((B ∩ R).card=2 → ((B ∩ R).biUnion id).card=14))
    (single : ∀ l ∈ B,∀ t ∈ B,l.card=7 → t.card=7 → l=t) : (B ∩ G.biUnion id).card ≤ 4 := by
  have unit (R) (hr : R ∈ G) : (B ∩ R).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    by_contra n
    have z := both_seven cov cap (thin _ hr) ha hb n
    exact n (single _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1 z.1 z.2)
  have inc : B ∩ G.biUnion id ⊆ G.biUnion (fun R => B ∩ R) := by
    intro l hl
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp (mem_inter.mp hl).2
    exact mem_biUnion.mpr ⟨R,hr,mem_inter.mpr ⟨(mem_inter.mp hl).1,lr⟩⟩
  have k := (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum unit))
  rw [sum_const,smul_eq_mul,g] at k
  exact k
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

noncomputable def acts (a b : Finset Point) (S : Picks) (Z : Finset Point) :=
  Z.filter fun x => a ∈ S x ∨ b ∈ S x
noncomputable def jointSet (a b : Finset Point) (S : Picks) (Z : Finset Point) :=
  Z.filter fun x => a ∈ S x ∧ b ∈ S x
noncomputable def misses (a b : Finset Point) (E : Sheet) := E.filter fun t => Disjoint a t ∨ Disjoint b t
structure PairData (A Z : Finset Point) (S : Picks) (C E F : Sheet) (a b : Finset Point) : Prop where
  gc : IsGC 7 A
  za : Z ⊆ A
  zs : Z.card=12
  cov : ∀ x ∈ Z,IsCover A x (S x)
  el : ∀ l ∈ E,IsLine A l ∧ l.card=6
  fl : ∀ l ∈ F,IsLine A l ∧ l.card=5
  al : IsLine A a
  bl : IsLine A b
  ac : a ∈ C
  bc : b ∈ C
  sa : a.card=7
  sb : b.card=7
  ab : a ≠ b
  dis : Disjoint a b
  ra : (Z ∩ a).card ≤ 1
  rb : (Z ∩ b).card ≤ 1
  cc : ∀ x ∈ Z,∀ l ∈ S x,l ≠ a → l ≠ b → l.card ≤ 6
  pair : ∀ x ∈ Z,∀ t ∈ S x ∩ C,∀ l ∈ S x ∩ C,t ≠ l → l.card ≤ 6 → ¬ Disjoint t l
  solo : ∀ x ∈ Z,x ∉ jointSet a b S Z → (S x ∩ C).card ≤ 4
  jj : (jointSet a b S Z).card ≤ 1
  small : ∀ x ∈ Z,∀ l ∈ S x,l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4
  ee : ∀ l ∈ E,(Z.filter fun x => l ∈ S x).card ≤ 7
  ff : ∀ l ∈ F,(Z.filter fun x => l ∈ S x).card ≤ 4
  user : ∀ x ∈ A,IsCover A x (S x)
namespace PairData
variable (h : PairData A Z S C E F a b)
include h
lemma flip : PairData A Z S C E F b a := by
  have eq : jointSet b a S Z = jointSet a b S Z := by ext x;simp [jointSet,and_comm]
  exact ⟨h.gc,h.za,h.zs,h.cov,h.el,h.fl,h.bl,h.al,h.bc,h.ac,h.sb,h.sa,h.ab.symm,h.dis.symm,
    h.rb,h.ra,(fun x hx l hl n m => h.cc x hx l hl m n),h.pair,by rw [eq];exact h.solo,
    by rw [eq];exact h.jj,h.small,h.ee,h.ff,h.user⟩

lemma few : (Z.filter fun x => a ∈ S x).card ≤ 2 := by
  have inc : Z.filter (fun x => a ∈ S x) ⊆ jointSet a b S Z ∪ (Z ∩ b) := by
    intro x hx
    obtain ⟨xz,ax⟩ := mem_filter.mp hx
    by_cases m : x ∈ b
    · exact mem_union_right _ (mem_inter.mpr ⟨xz,m⟩)
    have u := ext_share_except h.bl h.sb h.user h.dis.symm
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.za xz,ax⟩,m⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨xz,ax,(mem_filter.mp u).2⟩)
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add h.jj h.rb))

lemma sum_counts :
    (Z.filter fun x => a ∈ S x).card + (Z.filter fun x => b ∈ S x).card =
    (acts a b S Z).card+(jointSet a b S Z).card := by
  have u : (Z.filter fun x => a ∈ S x) ∪ (Z.filter fun x => b ∈ S x) = acts a b S Z := by
    ext x;simp only [mem_union,mem_filter,acts];tauto
  have v : (Z.filter fun x => a ∈ S x) ∩ (Z.filter fun x => b ∈ S x) = jointSet a b S Z := by
    ext x;simp only [mem_inter,mem_filter,jointSet];tauto
  rw [← u,← v,card_union_add_card_inter]

lemma few_act : (acts a b S Z).card ≤ 3 := by
  have w : (acts a b S Z) ⊆ jointSet a b S Z ∪ (Z ∩ a) ∪ (Z ∩ b) := by
    intro x hx
    obtain ⟨xz,o⟩ := mem_filter.mp hx
    by_cases m : x ∈ b
    · exact mem_union_right _ (mem_inter.mpr ⟨xz,m⟩)
    refine mem_union_left _ ?_
    by_cases n : x ∈ a
    · exact mem_union_right _ (mem_inter.mpr ⟨xz,n⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨xz,?_⟩)
    rcases o with ax|bx
    · exact ⟨ax,(mem_filter.mp (ext_share_except h.bl h.sb h.user h.dis.symm
        (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.za xz,ax⟩,m⟩))).2⟩
    exact ⟨(mem_filter.mp (ext_share_except h.al h.sa h.user h.dis
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.za xz,bx⟩,n⟩))).2,bx⟩
  exact (card_le_card w).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add h.jj h.ra)) h.rb))

lemma miss_count (td : Disjoint a t) (size : t.card ≤ 6) :
    (Z.filter fun x => t ∈ S x).card ≤ 3 ∧
    ((acts a b S Z).filter fun x => t ∈ S x).card ≤ 2 := by
  have sub : Z.filter (fun x => t ∈ S x) ⊆ (Z.filter fun x => a ∈ S x) ∪ (Z ∩ a) := by
    intro x hx
    obtain ⟨xz,tx⟩ := mem_filter.mp hx
    by_cases m : x ∈ a
    · exact mem_union_right _ (mem_inter.mpr ⟨xz,m⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨xz,(mem_filter.mp (ext_share_except h.al h.sa h.user td
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.za xz,tx⟩,m⟩))).2⟩)
  refine ⟨(card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add h.few h.ra)),
    (card_le_card ?_).trans h.few⟩
  intro x hx
  obtain ⟨xp,tx⟩ := mem_filter.mp hx
  obtain ⟨xz,ax|bx⟩ := mem_filter.mp xp
  · exact mem_filter.mpr ⟨xz,ax⟩
  have n : b ≠ t := fun eq => by have := h.sb;rw [eq] at this;omega
  exact mem_filter.mpr ⟨xz,missed_force (h.cov _ xz) h.al h.sa h.dis td n bx tx⟩

lemma miss_both (td : Disjoint a t ∨ Disjoint b t) (size : t.card ≤ 6) :
    (Z.filter fun x => t ∈ S x).card ≤ 3 ∧
    ((acts a b S Z).filter fun x => t ∈ S x).card ≤ 2 := by
  rcases td with d|d
  · exact h.miss_count d size
  rw [show acts a b S Z=acts b a S Z by ext x;simp [acts,or_comm]]
  exact h.flip.miss_count d size
end PairData
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

namespace PairData
variable (h : PairData A Z S C E F a b)
include h

lemma anchor (hx : x ∈ Z) (ax : a ∈ S x) :
    5 ≤ (S x ∩ C).card+(S x ∩ E).card+(S x ∩ misses a b F).card+
      (S x ∩ misses a b E).card+2*(if x ∈ jointSet a b S Z then 1 else 0) := by
  have aC := mem_inter.mpr ⟨ax,h.ac⟩
  have v := pair_anchor h.gc (h.za hx) (h.cov _ hx) (h.small _ hx) (h.cc _ hx) h.sa
    (fun l hl => (h.fl l hl).2) (fun l hl n k => h.pair x hx a aC l hl (Ne.symm n)
      (h.cc _ hx l (mem_inter.mp hl).1 n k)) h.sb h.bc aC
  have more (D : Sheet) : (S x ∩ D.filter (fun l => Disjoint a l)).card ≤
      (S x ∩ misses a b D).card := by
    exact card_le_card (inter_subset_inter Subset.rfl fun t ht =>
      mem_filter.mpr ⟨(mem_filter.mp ht).1,Or.inl (mem_filter.mp ht).2⟩)
  have eq : x ∈ jointSet a b S Z ↔ b ∈ S x := by simp [jointSet,hx,ax]
  simp only [eq] at *
  have := more F
  have := more E
  omega

lemma active (hx : x ∈ acts a b S Z) :
    let c := (S x ∩ C).card
    let e := (S x ∩ E).card
    let f := (S x ∩ F).card
    let q := (S x ∩ misses a b F).card
    let w := (S x ∩ misses a b E).card
    let j := if x ∈ jointSet a b S Z then 1 else 0
    5 ≤ c+e+f+w+2*j ∧ 13 ≤ 2*c+2+4*j+3*e+2*f+2*w+q := by
  intro c e f q w j
  obtain ⟨xz,o⟩ := mem_filter.mp hx
  have base : 5 ≤ c+e+q+w+2*j := by
    rcases o with ax|bx
    · exact h.anchor xz ax
    have v := h.flip.anchor xz bx
    have mm (D : Sheet) : misses b a D=misses a b D := by ext l;simp [misses,or_comm]
    rw [mm F,mm E,show jointSet b a S Z=jointSet a b S Z by ext l;simp [jointSet,and_comm]] at v
    exact v
  have qf : q ≤ f := card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
  have we : w ≤ e := card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
  refine ⟨by omega,?_⟩
  by_cases n : x ∈ jointSet a b S Z
  · have u : j=1 := if_pos n
    obtain ⟨_,ax,bx⟩ := mem_filter.mp n
    by_cases k : c=3
    · have z := three_tax h.gc (h.za xz) (h.cov _ xz) (h.small _ xz) (h.cc _ xz)
        (fun t ht => (h.fl _ ht).2) h.sa h.sb (mem_inter.mpr ⟨ax,h.ac⟩) (mem_inter.mpr ⟨bx,h.bc⟩)
        h.ab (fun t ht na nb =>
          ⟨h.pair x xz a (mem_inter.mpr ⟨ax,h.ac⟩) t ht (Ne.symm na)
            (h.cc x xz t (mem_inter.mp ht).1 na nb),
           h.pair x xz b (mem_inter.mpr ⟨bx,h.bc⟩) t ht (Ne.symm nb)
            (h.cc x xz t (mem_inter.mp ht).1 na nb)⟩) k
      change 1 ≤ e+f at z
      omega
    omega
  have := h.solo _ xz n
  have u : j=0 := if_neg n
  change c ≤ 4 at this
  omega

lemma away (hx : x ∈ Z) (n : x ∉ acts a b S Z) (l) (hl : l ∈ S x) : l.card ≤ 6 :=
  h.cc x hx l hl (fun e => n (mem_filter.mpr ⟨hx,Or.inl (e ▸ hl)⟩))
    (fun e => n (mem_filter.mpr ⟨hx,Or.inr (e ▸ hl)⟩))

lemma idle (hx : x ∈ Z) (n : x ∉ acts a b S Z) (v : (S x ∩ C).card ≠ 0) :
    let c := (S x ∩ C).card
    let e := (S x ∩ E).card
    let f := (S x ∩ F).card
    let k := ∑ l ∈ S x ∩ C,holes E l
    6 ≤ c+e+f+k ∧ 12 ≤ 2*c+3*e+2*f+k := by
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero v)
  have z := anchor_cost h.gc (h.za hx) (h.cov _ hx) (h.small _ hx) (h.away hx n)
    (fun t ht => (h.fl _ ht).2)
    (fun l hl t ht ne => h.pair _ hx l hl t ht ne (h.away hx n _ (mem_inter.mp ht).1)) ht
  have a := z.trans (Nat.add_le_add_left (min_le_left ..) _)
  have b := z.trans (Nat.add_le_add_left (min_le_right ..) _)
  dsimp only
  omega
end PairData
lemma pair_arith {e f h p j c i : ℕ}
    (ne : e≤4) (he : e ≤ h) (hh : h ≤ 6)
    (m0 : e+f≤13) (m1 : 1 ≤ h → e+f≤12) (m2 : 2 ≤ h → e+f≤9)
    (m3 : 3 ≤ h → e+f≤7) (m4 : 4 ≤ h → e+f≤6) (m5 : 5 ≤ h → e+f≤5)
    (m6 : 6 ≤ h → e+f≤4) (dense : h=1 → e+f=12 → e=0)
    (pos : e=4 → 1 ≤ f) (ap : p≤3) (aj : j≤1)
    (cc : c+e ≤ 12+h+p+j)
    (ic : (e≤2 → i=0) ∧ (e=3 → i≤3) ∧ (e=4 → i≤2*f))
    (val : 144+p ≤ 2*c+2*p+4*j+23*e+8*f+i)
    (aux : e=4 → f=2 → 72 ≤ c+p+2*j+9*e+4*f+5) : False := by
  interval_cases e <;> omega
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
variable {A Z a b t : Finset Point} {x y : Point}
    {G : Finset (Finset (Finset Point))} {B C D E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

namespace PairData
variable (h : PairData A Z S C E F a b)
include h

lemma marked (D : Sheet) (size : ∀ l ∈ D,l.card ≤ 6) :
    (∑ x ∈ acts a b S Z,(S x ∩ misses a b D).card) ≤ 2*(misses a b D).card := by
  rw [sum_inter]
  have v (l) (hl : l ∈ misses a b D) :=
    (h.miss_both (mem_filter.mp hl).2 (size l (mem_filter.mp hl).1)).2
  exact (sum_le_sum v).trans (by rw [sum_const,smul_eq_mul,mul_comm])

set_option maxHeartbeats 3000000 in
lemma global {d : ℕ} (ne : E.card ≤ 4) (he : E.card ≤ d) (hh : d ≤ 6)
    (m0 : E.card+F.card ≤ 13) (m1 : 1 ≤ d → E.card+F.card ≤ 12)
    (m2 : 2 ≤ d → E.card+F.card ≤ 9) (m3 : 3 ≤ d → E.card+F.card ≤ 7)
    (m4 : 4 ≤ d → E.card+F.card ≤ 6) (m5 : 5 ≤ d → E.card+F.card ≤ 5)
    (m6 : 6 ≤ d → E.card+F.card ≤ 4) (dense : d=1 → E.card+F.card=12 → E.card=0)
    (pos : E.card=4 → 1 ≤ F.card)
    (cc : (∑ x ∈ Z,(S x ∩ C).card)+E.card ≤ 12+d+(acts a b S Z).card+(jointSet a b S Z).card)
    (holes_cap : (∑ x ∈ Z.filter (fun x => x ∉ acts a b S Z),∑ l ∈ S x ∩ C,holes E l)+
      (fee Z E).card ≤ 2*E.card) : False := by
  let P := acts a b S Z
  let J := jointSet a b S Z
  let V := Z.filter fun x => (S x ∩ C).card=0
  let U := kind V S E F
  let c := fun x => (S x ∩ C).card
  let e := fun x => (S x ∩ E).card
  let f := fun x => (S x ∩ F).card
  let w := fun x => (S x ∩ misses a b E).card
  let q := fun x => (S x ∩ misses a b F).card
  let k := fun x => if x ∉ P then ∑ l ∈ S x ∩ C,holes E l else 0
  have zP : P ⊆ Z := filter_subset _ _
  have zJ : J ⊆ Z := filter_subset _ _
  have zV : V ⊆ Z := filter_subset _ _
  have inc (i j : ℕ) : U i j ⊆ Z := (EdgeData.outside V S E F i j).trans zV
  have kl : (∑ x ∈ Z,k x)+(fee V E).card ≤ 2*E.card := by
    unfold k
    rw [← sum_filter]
    exact (Nat.add_le_add_left (card_le_card
      (show fee V E ⊆ fee Z E from inter_subset_inter zV Subset.rfl)) _).trans holes_cap
  have eu : (∑ x ∈ Z,e x)+4*(misses a b E).card ≤ 7*E.card :=
    sum_split (filter_subset _ _) h.ee (fun t ht => Nat.add_le_add_right
      (h.miss_both (mem_filter.mp ht).2 (h.el t (mem_filter.mp ht).1).2.le).1 4)
  have fu : (∑ x ∈ Z,f x)+1*(misses a b F).card ≤ 4*F.card :=
    sum_split (filter_subset _ _) h.ff (fun t ht => Nat.add_le_add_right
      (h.miss_both (mem_filter.mp ht).2 ((h.fl t (mem_filter.mp ht).1).2.le.trans (by decide))).1 1)
  have we : (∑ x ∈ P,w x) ≤ 2*(misses a b E).card := h.marked E (fun l hl => (h.el l hl).2.le)
  have qf : (∑ x ∈ P,q x) ≤ 2*(misses a b F).card := h.marked F
    (fun l hl => (h.fl l hl).2.le.trans (by decide))
  have out (x) (hx : x ∈ V) (l) (hl : l ∈ S x) : l ∉ C := by
    intro lc
    have u := card_pos.mpr (show (S x ∩ C).Nonempty from ⟨l,mem_inter.mpr ⟨hl,lc⟩⟩)
    exact Nat.ne_of_gt u (mem_filter.mp hx).2
  have lim (x) (hx : x ∈ V) (l) (hl : l ∈ S x) : l.card ≤ 6 :=
    h.cc _ (zV hx) _ hl (fun r => out x hx l hl (r.symm ▸ h.ac))
      (fun r => out x hx l hl (r.symm ▸ h.bc))
  have short (x) (hx : x ∈ V) (l) (hl : l ∈ S x) :=
    h.small _ (zV hx) _ hl (out x hx l hl)
  have fs (l) (hl : l ∈ F) : l.card=5 := (h.fl l hl).2
  have cost (x) (hx : x ∈ V) : 7 ≤ 2*e x + f x := by
    have z := simple_cost h.gc (h.za (zV hx)) (h.cov _ (zV hx)) (h.small _ (zV hx)) (lim _ hx) fs
    rw [(mem_filter.mp hx).2] at z
    unfold e f
    omega
  have ict : (E.card ≤ 2 → (U 3 1).card=0) ∧ (E.card=3 → (U 3 1).card ≤ 3) ∧
      (E.card=4 → (U 3 1).card ≤ 2*F.card) := by
    have s : U 3 1 ⊆ V := filter_subset _ _
    have cv (x) (hx : x ∈ U 3 1) := h.cov x (inc 3 1 hx)
    have l (x) (hx : x ∈ U 3 1) := lim _ (s hx)
    have r (x) (hx : x ∈ U 3 1) := short _ (s hx)
    have n4 (x) (hx : x ∈ U 3 1) : (S x ∩ E).card+(S x ∩ F).card=4 := by
      rw [(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2]
    have n3 (x) (hx : x ∈ U 3 1) : (S x ∩ E).card=3 := (mem_filter.mp hx).2.1
    refine ⟨?_,fun n => trio h.gc ((inc 3 1).trans h.za) cv l r h.el fs n n4 (fun x hx => (n3 x hx).ge),
      fun n => strict_codes h.gc ((inc 3 1).trans h.za) cv l r h.el fs n n4 n3⟩
    intro low
    by_contra! v
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero v)
    have k := (n3 _ hx).ge.trans (card_le_card inter_subset_right)
    omega
  have second (x) (hx : x ∈ Z) :
      12+(if x ∈ P then 1 else 0) ≤ 2*c x+2*(if x ∈ P then 1 else 0)+4*(if x ∈ J then 1 else 0)+
        3*e x+2*f x+k x+2*(if x ∈ P then w x else 0)+(if x ∈ P then q x else 0)+
        (if x ∈ U 3 1 then 1 else 0) := by
    by_cases xp : x ∈ P
    · rw [if_pos xp,if_pos xp,if_pos xp]
      have v := (h.active xp).2
      change 13 ≤ 2*c x+2+4*(if x ∈ J then 1 else 0)+3*e x+2*f x+2*w x+q x at v
      omega
    rw [if_neg xp,if_neg xp,if_neg xp]
    by_cases a : c x=0
    · have xv : x ∈ V := mem_filter.mpr ⟨hx,a⟩
      have v := cost x xv
      by_cases r : x ∈ U 3 1
      · rw [if_pos r]; omega
      have ex : ¬ (e x=3 ∧ f x=1) := fun n => r (mem_filter.mpr ⟨xv,n⟩)
      omega
    have v := (h.idle hx xp a).2
    have key : k x=∑ l ∈ S x ∩ C,holes E l := if_pos xp
    change 12 ≤ 2*c x+3*e x+2*f x+∑ l ∈ S x ∩ C,holes E l at v
    omega
  have v := sum_le_sum second
  have zs := h.zs
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr zP,
    inter_eq_right.mpr zJ,inter_eq_right.mpr (inc 3 1),sum_const,smul_eq_mul,zs,mul_one] at v
  refine pair_arith ne he hh m0 m1 m2 m3 m4 m5 m6 dense pos h.few_act h.jj cc ict ?_ ?_
  · change 144+P.card ≤ 2*(∑ x ∈ Z,c x)+2*P.card+4*J.card+23*E.card+8*F.card+(U 3 1).card
    omega
  intro e4 f2
  have data : EdgeData A V S E F := ⟨h.gc,zV.trans h.za,(fun x hx => h.cov _ (zV hx)),
    h.el,h.fl,e4,f2,lim,short,(fun l hl => (card_le_card (filter_subset_filter _ zV)).trans (h.ff _ hl))⟩
  have bounds := data.charge_bound
  have first (x) (hx : x ∈ Z) :
      6 ≤ c x+(if x ∈ P then 1 else 0)+2*(if x ∈ J then 1 else 0)+e x+f x+k x+
        (if x ∈ P then w x else 0)+2*(if x ∈ U 3 1 then 1 else 0)+2*(if x ∈ U 4 0 then 1 else 0)+
        (if x ∈ U 3 2 then 1 else 0)+(if x ∈ U 4 1 then 1 else 0) := by
    by_cases xp : x ∈ P
    · rw [if_pos xp,if_pos xp]
      have u := (h.active xp).1
      change 5 ≤ c x+e x+f x+w x+2*(if x ∈ J then 1 else 0) at u
      omega
    rw [if_neg xp,if_neg xp]
    by_cases n : c x=0
    · have xv : x ∈ V := mem_filter.mpr ⟨hx,n⟩
      have y := cost x xv
      have r : e x ≤ E.card := card_le_card inter_subset_right
      have s : f x ≤ F.card := card_le_card inter_subset_right
      have mem (i j) (ei : e x=i) (fj : f x=j) : x ∈ U i j :=
        mem_filter.mpr ⟨xv,ei,fj⟩
      rcases (show e x=3 ∧ f x=1 ∨ e x=4 ∧ f x=0 ∨ e x=3 ∧ f x=2 ∨
          e x=4 ∧ f x=1 ∨ 6 ≤ e x+f x by omega) with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|m
      all_goals first | rw [if_pos (mem _ _ r s)];omega | omega
    have u := (h.idle hx xp n).1
    have key : k x=∑ l ∈ S x ∩ C,holes E l := if_pos xp
    change 6 ≤ c x+e x+f x+∑ l ∈ S x ∩ C,holes E l at u
    omega
  have u := sum_le_sum first
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr zP,
    inter_eq_right.mpr zJ,inter_eq_right.mpr (inc 3 1),inter_eq_right.mpr (inc 4 0),
    inter_eq_right.mpr (inc 3 2),inter_eq_right.mpr (inc 4 1),sum_const,smul_eq_mul,zs,mul_one] at u
  change 72 ≤ (∑ x ∈ Z,c x)+P.card+2*J.card+9*E.card+4*F.card+5
  unfold U at u
  omega
end PairData
end FamilyGrid
namespace FamilyGrid
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
set_option maxHeartbeats 2000000 in
theorem two_meet : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e m h d v budget geometry ne known many info two a al b bl dis
  let C := G.biUnion id
  have dense (R) (hr : R ∈ G) : DenseFamily X R := by
    obtain ⟨l,f,t⟩ := (fam R).mp hr
    exact ⟨f,l,t⟩
  have cap7 : Capped X 7 := fun u hu => cap _ ⟨u,hu,rfl⟩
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
  choose! T cov using fun (x : Point) (hx : x ∈ X) => obtain_cover gc hx
  have ext (k) (l) (hl : l ∈ E k) : IsLine X l ∧ l.card=k ∧ l ∉ C := by
    obtain ⟨u,n⟩ := mem_sdiff.mp hl
    obtain ⟨s,d⟩ := mem_filter.mp u
    exact ⟨(mem_filter.mp s).2,d,n⟩
  have force (Q) (hq : Q ∈ G) (x) (hx : x ∈ M Q) : Q ⊆ T x :=
    (small Q hq).2.2.2 x hx (T x) (cov x (mem_sdiff.mp hx).1).1
      (cov x (mem_sdiff.mp hx).1).2.1 (cov x (mem_sdiff.mp hx).1).2.2
  have sizes (l) (hl : l ∈ C) : 5 ≤ l.card ∧ l.card ≤ 7 := by
    obtain ⟨Q,hq,lq⟩ := mem_biUnion.mp hl
    exact ⟨(priv _ hq _ lq).trans (card_le_card sdiff_subset),((dense _ hq).2.1 _ lq).le cap7⟩
  have usage (l) (hl : l ∈ C) :
      (l.card=5 → (Z.filter fun x => l ∈ T x).card=0) ∧
      (l.card=6 → (Z.filter fun x => l ∈ T x).card ≤ 1) ∧
      (l.card=7 → (Z.filter fun x => l ∈ T x).card ≤ 5) := by
    have k := (sizes _ hl).1
    obtain ⟨Q,hq,lq⟩ := mem_biUnion.mp hl
    obtain ⟨count,lines,full⟩ := dense Q hq
    exact grid_cap gc cap7 flat low cov zx (core _ hq) (small _ hq).1.1
      (force _ hq) (lines _ lq) lq k
  have user_eq (l) : Z.filter (fun x => l ∈ T x) = users X T l ∩ Z := by
    ext x
    simp only [mem_filter,mem_inter,users]
    exact ⟨fun h => ⟨⟨zx h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have sixes (t) (ht : t ∈ E 6) : (Z.filter fun x => t ∈ T x).card ≤ 7 := by
    rw [user_eq]
    exact (card_le_card inter_subset_left).trans
      (Demand.ext_six_cap gc cap7 low cov (ext _ _ ht).1 (ext _ _ ht).2.1)
  have fives (t) (ht : t ∈ E 5) : (Z.filter fun x => t ∈ T x).card ≤ 4 := by
    rw [user_eq]
    exact (card_le_card inter_subset_left).trans
      (Demand.five gc low fam cov (ext _ _ ht).1 (ext _ _ ht).2.1 (ext _ _ ht).2.2)
  obtain ⟨ac,sa⟩ := mem_filter.mp al
  obtain ⟨bc,sb⟩ := mem_filter.mp bl
  have ab : a ≠ b := by
    rintro rfl
    have z : a = ∅ := disjoint_self.mp dis
    rw [z,card_empty] at sa
    contradiction
  have shape : L={a,b} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset al (singleton_subset_iff.mpr bl))
      (by rw [two,card_pair ab])
  have rare (t) (tc : t ∈ C) (sz : t.card=7) : (Z ∩ t).card ≤ 1 := by
    have u := lim _ (carrier _ tc)
    obtain ⟨R,hr,tr⟩ := mem_biUnion.mp tc
    have sub : G.erase R ⊆ G.filter fun Q => t ∉ Q := by
      intro Q hq
      obtain ⟨n,k⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨k,fun h => disjoint_left.mp (sep Q k R hr n).1 h tr⟩
    have z := card_le_card sub
    rw [card_erase_of_mem hr,g] at z
    rw [sz] at u
    change (t ∩ Z).card + (G.filter fun Q => t ∉ Q).card * 2 ≤ 7 at u
    rw [inter_comm]
    omega
  have u7 (l) (hl : IsLine X l) (s : l.card=7) : l=a ∨ l=b := by
    have z := all l hl s
    rw [shape] at z
    simpa using z
  have cap6 (l) (hl : IsLine X l) (na : l ≠ a) (nb : l ≠ b) : l.card ≤ 6 := by
    have u := hl.le cap7
    have n : l.card ≠ 7 := fun k => (u7 _ hl k).elim na nb
    omega
  have thin (R) (hr : R ∈ G) (x) (hx : x ∈ Z) :=
    H1Cap.reuse cap7 low flat (dense _ hr).2.1 (dense _ hr).1 (dense _ hr).2.2
      (core _ hr hx) (cov x (zx hx))
  have joint : (jointSet a b T Z).card ≤ 1 := by
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ac
    obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp bc
    by_cases n : R=Q
    · subst Q
      have z := poly_pair_unique gc cap7 cov flat (dense _ hr).2.1 (dense _ hr).1 (priv _ hr)
        (small _ hr).1.1 (force _ hr) (W:={a,b})
        (insert_subset ar (singleton_subset_iff.mpr bq)) (card_pair ab)
        (by rw [biUnion_insert,singleton_biUnion,id_eq,id_eq,card_union_of_disjoint dis,sa,sb])
      apply (card_le_card ?_).trans z
      intro x hx
      obtain ⟨xz,ax,bx⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨zx xz,insert_subset ax (singleton_subset_iff.mpr bx)⟩,core _ hr xz⟩
    exact card_le_one.mpr fun x hx _ _ => by
      obtain ⟨xz,ax,_⟩ := mem_filter.mp hx
      exact (cross_rows gc (dense _ hr) (dense _ hq) (sep R hr Q hq n) ar bq
        (core _ hr xz) (core _ hq xz) (cov _ (zx xz)) ax dis).elim
  have solo (x) (hx : x ∈ Z) (nj : x ∉ jointSet a b T Z) : (T x ∩ C).card ≤ 4 := by
    refine one_solo g (cov _ (zx hx)) cap7 (fun R hr => thin R hr x hx) ?_
    intro l hl t ht sl st
    rcases u7 _ ((cov _ (zx hx)).2.1 _ hl) sl with rfl|rfl <;>
      rcases u7 _ ((cov _ (zx hx)).2.1 _ ht) st with rfl|rfl
    · rfl
    · exact (nj (mem_filter.mpr ⟨hx,hl,ht⟩)).elim
    · exact (nj (mem_filter.mpr ⟨hx,ht,hl⟩)).elim
    · rfl
  have short (x) (hx : x ∈ Z) (l) (hl : l ∈ T x) (nc : l ∉ C)
      (ns : l ∉ E 6) (nf : l ∉ E 5) : l.card ≤ 4 := by
    have ll := (cov x (zx hx)).2.1 l hl
    have test (k) (s : l.card=k) : l ∈ E k :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ll.sub,ll⟩,s⟩,nc⟩
    have n6 : l.card ≠ 6 := fun h => ns (test 6 h)
    have n5 : l.card ≠ 5 := fun h => nf (test 5 h)
    have := cap6 _ ll (fun v => nc (v.symm ▸ ac)) (fun v => nc (v.symm ▸ bc))
    omega
  have data : PairData X Z T C (E 6) (E 5) a b :=
    ⟨gc,zx,zs,(fun x hx => cov _ (zx hx)),(fun l hl => ⟨(ext _ _ hl).1,(ext _ _ hl).2.1⟩),
      (fun l hl => ⟨(ext _ _ hl).1,(ext _ _ hl).2.1⟩),carrier _ ac,carrier _ bc,ac,bc,sa,sb,ab,dis,
      rare _ ac sa,rare _ bc sb,(fun x hx l hl => cap6 _ ((cov _ (zx hx)).2.1 _ hl)),
      (fun x hx t ht l hl => pair_contact gc cap7 dense sep (fun R hr => core _ hr hx)
        (cov _ (zx hx)) (fun R hr => thin _ hr x hx) ht hl),
      solo,joint,short,sixes,fives,cov⟩
  have budgetC := pair_budget gc g dense sep core zx zs rfl cov thin rare sizes
    (fun l hl => ⟨(usage _ hl).1,(usage _ hl).2.1⟩) per shape ab
  have bill : (∑ x ∈ Z,(T x ∩ C).card)+e ≤ 12+h+(acts a b T Z).card+(jointSet a b T Z).card := by
    rw [add_assoc,data.sum_counts] at budgetC
    apply (Nat.add_le_add_right budgetC e).trans
    unfold h
    exact (show ∀ r e p j : ℕ,12+r+(p+j)+e ≤ 12+(r+e)+p+j from by intros;omega) _ _ _ _
  have base := core_valency (A:=X) (Z:=Z) g sep rfl
  have bx := ext_fees nc carrier (ext 6) base
  let V := Z.filter fun x => x ∉ acts a b T Z
  have one (l) (hl : l ∈ C) : (V.filter fun x => l ∈ T x).card ≤ 1 := by
    by_cases n : l.card=7
    · have eq : (V.filter fun x => l ∈ T x) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨xv,lx⟩ := mem_filter.mp hx
        obtain ⟨xz,no⟩ := mem_filter.mp xv
        apply no
        apply mem_filter.mpr
        refine ⟨xz,?_⟩
        rcases u7 _ (carrier _ hl) n with r|r
        · exact Or.inl (r ▸ lx)
        exact Or.inr (r ▸ lx)
      rw [eq,card_empty];decide
    refine (card_le_card (filter_subset_filter _ (show V ⊆ Z from filter_subset _ _))).trans ?_
    have m := sizes _ hl
    by_cases s : l.card = 5
    · exact ((usage _ hl).1 s).le.trans (by decide)
    exact (usage _ hl).2.1 (by omega)
  have charge := holes_sum_cap (Z:=V) (S:=T)
    (show ((C ×ˢ E 6).filter fun p => Disjoint p.1 p.2).card ≤ _ from le_rfl) (fun l hl _ => one _ hl)
  have heavy := (Nat.add_le_add_right charge (fee Z (E 6)).card).trans bx
  exact data.global (d:=h) ne (Nat.le_add_left _ _) budget.1 info.1 info.2.1 info.2.2.1
    info.2.2.2.1 info.2.2.2.2.1 budget.2.2 budget.2.1
    (fun v r => (info.2.2.2.2.2.2.2.2.2 v r ⟨a,al⟩).1) known bill heavy
end FamilyGrid
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := FamilyGrid.two_meet
