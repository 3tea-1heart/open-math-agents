import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-!
# Four exterior sixes with two exterior fives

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
def traces (A : Finset Point) := A.powerset.filter (IsLine A)
def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)

theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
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
end FourGrid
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
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem use_avoider {A a t : Finset Point} {B : Finset (Finset Point)} {x : Point}
    (al : IsLine A a) (sz : a.card = 7) (dis : Disjoint a t)
    (tb : t ∈ B) (cov : IsCover A x B) (xa : x ∉ a) : a ∈ B := by
  by_contra no
  have sub : a ⊆ (B.erase t).biUnion (fun b => a ∩ b) := by
    intro p hp
    have pb : p ∈ B.biUnion id := by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨fun e => xa (e ▸ hp),al.sub hp⟩
    obtain ⟨b,bb,pb⟩ := mem_biUnion.mp pb
    have bt : b ≠ t := fun e => disjoint_left.mp dis hp (e ▸ pb)
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨bt,bb⟩,mem_inter.mpr ⟨hp,pb⟩⟩
  have lim (b) (hb : b ∈ B.erase t) : (a ∩ b).card ≤ 1 :=
    al.overlap (cov.2.1 b (mem_of_mem_erase hb)) (fun e => no (e.symm ▸ mem_of_mem_erase hb))
  have h := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum lim)
  rw [sz,sum_const,smul_eq_mul,card_erase_of_mem tb,cov.1] at h
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
def TwiceMiss (C : Finset (Finset Point)) (t : Finset Point) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a.card = 7 ∧ b.card = 7 ∧ Disjoint a t ∧ Disjoint b t

theorem missing_same {s : Finset Point} (te : t ∈ E) (se : s ∈ E)
    (cost : ((C ×ˢ E).filter fun p => Disjoint p.1 p.2).card ≤ 3)
    (t2 : TwiceMiss C t) (s2 : TwiceMiss C s) : t = s := by
  by_contra n
  obtain ⟨a,ac,b,bc,ab,_,_,at',bt⟩ := t2
  obtain ⟨c,cc,d,dc,cd,_,_,cs,ds⟩ := s2
  have small : ({(a,t),(b,t),(c,s),(d,s)} : Finset _).card ≤ 3 := by
    refine (card_le_card ?_).trans cost
    simp only [insert_subset_iff,singleton_subset_iff,mem_filter,mem_product]
    exact ⟨⟨⟨ac,te⟩,at'⟩,⟨⟨bc,te⟩,bt⟩,⟨⟨cc,se⟩,cs⟩,⟨⟨dc,se⟩,ds⟩⟩
  simp [ab,cd,n] at small

theorem avoider_cost (al : IsLine A a) (bl : IsLine A b) (ab : a ≠ b)
    (ac : a ∈ C) (bc : b ∈ C) (sa : a.card = 7) (sb : b.card = 7)
    (da : Disjoint a t) (db : Disjoint b t) (tb : t ∈ B) (cov : IsCover A x B) :
    2 ≤ (B ∩ C).card + (if x ∈ a then 1 else 0) + (if x ∈ b then 1 else 0) := by
  by_cases xa : x ∈ a
  · rw [if_pos xa]
    by_cases xb : x ∈ b
    · rw [if_pos xb]; omega
    have h := card_pos.mpr (show (B ∩ C).Nonempty from ⟨b,mem_inter.mpr
      ⟨use_avoider bl sb db tb cov xb,bc⟩⟩)
    omega
  have ha : a ∈ B ∩ C := mem_inter.mpr ⟨use_avoider al sa da tb cov xa,ac⟩
  by_cases xb : x ∈ b
  · rw [if_pos xb]
    have h := card_pos.mpr (show (B ∩ C).Nonempty from ⟨a,ha⟩)
    omega
  have hb : b ∈ B ∩ C := mem_inter.mpr ⟨use_avoider bl sb db tb cov xb,bc⟩
  have h := one_lt_card.mpr (show ∃ a ∈ B ∩ C, ∃ b ∈ B ∩ C, a ≠ b from ⟨a,ha,b,hb,ab⟩)
  omega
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

section
namespace BinaryGrowth
open Polynomial Module
variable {K : Type*} [Field K]
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
variable {A t U Y : Finset Point} {T : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

section
variable {A l : Finset Point} {S : Point → Finset (Finset Point)}
    {G : Finset (Finset (Finset Point))}

theorem poly_ext_five_cap (gc : IsGC 7 A)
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
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem few_bound (cov : IsCover A x B)
    (ne : E.card = 4) (el : ∀ l ∈ E, IsLine A l) (sz : ∀ l ∈ E, l.card = 6) :
    let u := (B ∩ E).card
    (E.biUnion id).card ≤ 6 * u + 1 + (7 - u) * (4 - u) := by
  intro u
  let rem := (B \ E).biUnion fun l => (E \ B).biUnion fun t => l ∩ t
  have cover : E.biUnion id ⊆ ((B ∩ E).biUnion id ∪ {x}) ∪ rem := by
    intro p hp
    obtain ⟨t,te,pt⟩ := mem_biUnion.mp hp
    by_cases tb : t ∈ B
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨tb,te⟩,pt⟩))
    by_cases px : p = x
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr px))
    have inB : p ∈ B.biUnion id := by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨px,(el t te).sub pt⟩
    obtain ⟨l,lb,pl⟩ := mem_biUnion.mp inB
    by_cases le : l ∈ E
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨lb,le⟩,pl⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,le⟩,
      mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨te,tb⟩,mem_inter.mpr ⟨pl,pt⟩⟩⟩)
  have left : ((B ∩ E).biUnion id).card ≤ 6 * u := by
    have h : ((B ∩ E).biUnion id).card ≤ ∑ l ∈ B ∩ E, l.card := card_biUnion_le
    have e (l) (hl : l ∈ B ∩ E) : l.card = 6 := sz l (mem_inter.mp hl).2
    rw [sum_congr rfl e,sum_const,smul_eq_mul,mul_comm] at h
    exact h
  have row (l) (hl : l ∈ B \ E) :
      ((E \ B).biUnion fun t => l ∩ t).card ≤ 4 - u := by
    have hit (t) (ht : t ∈ E \ B) : (l ∩ t).card ≤ 1 :=
      (cov.2.1 l (mem_sdiff.mp hl).1).overlap (el t (mem_sdiff.mp ht).1)
        fun e => (mem_sdiff.mp hl).2 (e.symm ▸ (mem_sdiff.mp ht).1)
    have h := card_biUnion_le.trans (sum_le_sum hit)
    have n := card_sdiff_add_card_inter E B
    rw [inter_comm,ne] at n
    rw [sum_const,smul_eq_mul,mul_one] at h
    exact h.trans (by unfold u; omega)
  have right : rem.card ≤ (7 - u) * (4 - u) := by
    have h := card_biUnion_le.trans (sum_le_sum row)
    have n := card_sdiff_add_card_inter B E
    rw [cov.1] at n
    have eq : (B \ E).card = 7 - u := by unfold u; omega
    rw [sum_const,smul_eq_mul,eq] at h
    exact h
  have L := card_union_le ((B ∩ E).biUnion id) ({x} : Finset Point)
  rw [card_singleton] at L
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add (L.trans (Nat.add_le_add_right left _)) right)

theorem few_split (cov : IsCover A x B)
    (ne : E.card = 4) (el : ∀ l ∈ E, IsLine A l) (sz : ∀ l ∈ E, l.card = 6)
    (nu : (E.biUnion id).card = 24) :
    (B ∩ E).card ≤ 1 ∨ E ⊆ B := by
  by_cases sub : E ⊆ B
  · exact Or.inr sub
  left
  have h : (B ∩ E).card < 4 := by
    have ss : B ∩ E ⊆ E := inter_subset_right
    by_contra! ge
    have eq := eq_of_subset_of_card_le ss (ne.trans_le ge)
    exact sub (eq ▸ (show B ∩ E ⊆ B from inter_subset_left))
  have b := few_bound cov ne el sz
  dsimp only at b
  rw [nu] at b
  generalize (B ∩ E).card = k at *
  interval_cases k <;> norm_num at *
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
variable {f : Finset Point}
def FewCharge (B C : Finset (Finset Point)) (f : Finset Point) : Prop :=
  f ∈ B ∧ ∃ a ∈ B ∩ C, a.card = 7 ∧ Disjoint a f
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
noncomputable def traces (A : Finset Point) := A.powerset.filter (IsLine A)
noncomputable def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)

theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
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
variable {β : Type*} (X : Finset β) (r : β → ℕ)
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

theorem inc_family_bound {A U : Finset Point}
    {G : Finset (Finset (Finset Point))} (g : G.card = 4)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (ua : U ⊆ A) (grid : ∀ R ∈ G, (R.biUnion id ∩ U).card ≤ 24) :
    let Z := A \ G.biUnion fun R => A \ R.biUnion id
    (∀ p ∈ A, 3 ≤ valency (G.biUnion id) p) ∧
    (∀ p ∈ Z, 4 ≤ valency (G.biUnion id) p) ∧
    3*U.card + (U ∩ Z).card ≤ 96 := by
  intro Z
  let v (p : Point) := (G.filter fun R => p ∈ R.biUnion id).card
  have car (p : Point) : v p ≤ valency (G.biUnion id) p := by
    unfold v valency
    rw [filter_biUnion,card_biUnion]
    · rw [card_filter]
      refine sum_le_sum fun R _ => ?_
      split
      · rename_i mem
        obtain ⟨l,hl,pl⟩ := mem_biUnion.mp mem
        exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,pl⟩⟩
      · exact Nat.zero_le _
    · intro R hr Q hq ne
      exact (sep R hr Q hq ne).mono (filter_subset ..) (filter_subset ..)
  have low (p) (hp : p ∈ A) : 3 + (if p ∈ Z then 1 else 0) ≤ v p := by
    let W := G.filter fun R => p ∉ R.biUnion id
    have cnt : v p + W.card = 4 := (card_filter_add_card_filter_not ..).trans g
    have miss (R) (hr : R ∈ W) : p ∈ A \ R.biUnion id := mem_sdiff.mpr ⟨hp,(mem_filter.mp hr).2⟩
    split
    · rename_i pz
      have e : W = ∅ := eq_empty_of_forall_notMem fun R hr =>
        (mem_sdiff.mp pz).2 (mem_biUnion.mpr ⟨R,(mem_filter.mp hr).1,miss R hr⟩)
      rw [e,card_empty] at cnt
      omega
    have s : W.card ≤ 1 := by
      refine card_le_one.mpr fun R hr Q hq => ?_
      by_contra ne
      exact disjoint_left.mp (apart R (mem_filter.mp hr).1 Q (mem_filter.mp hq).1 ne)
        (miss R hr) (miss Q hq)
    omega
  refine ⟨fun p hp => le_trans (by have := low p hp; omega : 3 ≤ v p) (car p),?_,?_⟩
  · intro p hp
    have := low p (mem_sdiff.mp hp).1
    rw [if_pos hp] at this
    exact this.trans (car p)
  · have bound := sum_le_sum fun p hp => low p (ua hp)
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter] at bound
    have all : ∑ p ∈ U, v p = ∑ R ∈ G, (R.biUnion id ∩ U).card := by
      unfold v
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      rw [← sum_filter]
      rw [filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,inter_comm]
    simp only [sum_const,smul_eq_mul,mul_one,all] at bound
    have total := sum_le_sum grid
    rw [sum_const,smul_eq_mul,g] at total
    omega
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
namespace OMA.S_g_gasca_maeztu_7.XM
open Finset
open scoped Classical
variable {A Z : Finset Point} {G : Finset (Finset (Finset Point))}
    {E : Finset (Finset Point)}

theorem four_pairs_def (g : G.card = 4)
    (good : ∀ R ∈ G, (∀ l ∈ R, IsLine A l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : Z = A \ G.biUnion (fun R => A \ R.biUnion id))
    (ee : E = linesOf A 6 \ G.biUnion id) (ne : E.card = 4) :
    ((G.biUnion id ×ˢ E).filter (fun p => Disjoint p.1 p.2)).card + (∑ t ∈ E, (t ∩ Z).card) ≤ 8 := by
  have pd : (G : Set (Finset (Finset Point))).PairwiseDisjoint id := sep
  let C := G.biUnion id
  have many : C.card = 20 := by
    unfold C
    rw [card_biUnion pd]
    simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => 5) fun R hR => (good R hR).2.1,
      sum_const, smul_eq_mul, g]
  have extL (t) (ht : t ∈ E) : IsLine A t ∧ t.card = 6 ∧ t ∉ C := by
    rw [ee] at ht
    obtain ⟨mem,no⟩ := mem_sdiff.mp ht
    exact ⟨trace_mem.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,no⟩
  obtain ⟨base,zbase,_⟩ := inc_family_bound (A := A) (U := ∅) g sep apart
    (empty_subset _) (by simp)
  rw [← core] at zbase
  have low (t) (ht : t ∈ E) : 18 + (t ∩ Z).card ≤ ∑ l ∈ C, (l ∩ t).card := by
    have vals (x) (hx : x ∈ t) : 3 + (if x ∈ Z then 1 else 0) ≤ valency C x := by
      split
      · exact zbase x ‹x ∈ Z›
      · exact base x ((extL t ht).1.sub hx)
    have v := sum_le_sum vals
    unfold valency at v
    rw [sum_add_distrib,sum_const,smul_eq_mul,(extL t ht).2.1,← sum_filter,
      filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,FourFam.occ] at v
    exact v
  have h := sum_le_sum low
  rw [sum_add_distrib,sum_const,smul_eq_mul,ne,sum_comm] at h
  have upper : ∑ p ∈ C ×ˢ E, (p.1 ∩ p.2).card + ((C ×ˢ E).filter
      (fun p => Disjoint p.1 p.2)).card ≤ (C ×ˢ E).card := by
    rw [card_filter,← sum_add_distrib,card_eq_sum_ones]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hl,ht⟩ := mem_product.mp hp
    split
    · rename_i d
      rw [disjoint_iff_inter_eq_empty.mp d,card_empty]
    · obtain ⟨R,hr,r⟩ := mem_biUnion.mp hl
      have n : p.1 ≠ p.2 := fun e => (extL p.2 ht).2.2 (e ▸ hl)
      exact ((good R hr).1 p.1 r).overlap (extL p.2 ht).1 n
  rw [sum_product,card_product,many,ne] at upper
  change (∑ l ∈ C, ∑ t ∈ E, (l ∩ t).card) + ((C ×ˢ E).filter (fun p => Disjoint p.1 p.2)).card ≤ 20*4 at upper
  change ((C ×ˢ E).filter (fun p => Disjoint p.1 p.2)).card + (∑ t ∈ E, (t ∩ Z).card) ≤ 8
  omega
end OMA.S_g_gasca_maeztu_7.XM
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

theorem misses_six (gc : IsGC 7 A) (lines : ∀ t ∈ R, IsLine A t)
    (nr : (R.biUnion id).card = 30) : (A \ R.biUnion id).card = 6 := by
  have sub : R.biUnion id ⊆ A := biUnion_subset.mpr fun t ht => (lines t ht).sub
  rw [card_sdiff_of_subset sub,nr,gc.1]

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
end Residual
end
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem few_unique (gc : IsGC 7 A)
    (el : ∀ l ∈ E, IsLine A l) (ne : E.card = 4) (sz : ∀ t ∈ E, t.card = 6)
    (nu : (E.biUnion id).card = 24)
    (cl : ∀ l ∈ C, IsLine A l)
    (rare : ∀ l ∈ C, l.card = 7 → (l ∩ Z).card ≤ 1)
    (zx : Z ⊆ A) (zs : Z.card = 12)
    (deficit : ((C ×ˢ E).filter fun p => Disjoint p.1 p.2).card +
      (∑ t ∈ E, (t ∩ Z).card) ≤ 8)
    (te : t ∈ E) (tm : TwiceMiss C t) :
    ∀ r ∈ E, TwiceMiss C r → t = r := by
  intro r re rm
  refine missing_same te re ?_ tm rm
  obtain ⟨a,ac,b,bc,ab,sa,sb,da,db⟩ := tm
  have hit (a : Finset Point) (ac : a ∈ C) (sa : a.card = 7) (da : Disjoint a t) : (a ∩ E.biUnion id).card ≤ 3 := by
    have sub : a ∩ E.biUnion id ⊆ a ∩ (E.erase t).biUnion id := by
      intro p hp
      obtain ⟨pa,h⟩ := mem_inter.mp hp
      obtain ⟨r,re,pr⟩ := mem_biUnion.mp h
      have rt : r ≠ t := fun e => disjoint_left.mp da pa (e ▸ pr)
      exact mem_inter.mpr ⟨pa,mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rt,re⟩,pr⟩⟩
    have no : a ∉ E.erase t := by
      intro ae
      have : a.card = 6 := sz _ (mem_of_mem_erase ae)
      omega
    have m := Residual.row_bound (cl a ac) (R := E.erase t)
      (fun l hl => el _ (mem_of_mem_erase hl)) no
    rw [card_erase_of_mem te,ne] at m
    exact (card_le_card sub).trans m
  have q : (E.biUnion id ∩ Z).card ≤ ∑ t ∈ E, (t ∩ Z).card := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro x hx
    obtain ⟨m,n⟩ := mem_inter.mp hx
    obtain ⟨l,le,xl⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨l,le,mem_inter.mpr ⟨xl,n⟩⟩
  have limit (a : Finset Point) (ac : a ∈ C) (sa : a.card = 7) (da : Disjoint a t) :
      (a ∩ (E.biUnion id ∪ Z)).card ≤ 4 := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add (hit a ac sa da) (rare a ac sa))
  have both : ((a ∪ b) ∩ (E.biUnion id ∪ Z)).card ≤ 8 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add (limit a ac sa da) (limit b bc sb db))
  have sub : (a ∪ b) ∪ (E.biUnion id ∪ Z) ⊆ A :=
    union_subset (union_subset (cl a ac).sub (cl b bc).sub)
      (union_subset (biUnion_subset.mpr fun l le => (el l le).sub) zx)
  have z := card_le_card sub
  rw [gc.1] at z
  have v := card_union_add_card_inter (a ∪ b) (E.biUnion id ∪ Z)
  have w := card_union_add_card_inter (E.biUnion id) Z
  have m := card_union_add_card_inter a b
  have n := (cl a ac).overlap (cl b bc) ab
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t : Finset Point} {x : Point}
    {B C E : Finset (Finset Point)}

theorem tight_cubic {V : Finset Point}
    (nb : B.card = 3) (nc : C.card = 3)
    (lb : ∀ a ∈ B, IsLine A a) (lc : ∀ a ∈ C, IsLine A a)
    (vb : V ⊆ B.biUnion id) (vc : V ⊆ C.biUnion id)
    (small : ∀ a ∈ B, a ∈ C → (a ∩ V).card ≤ 4) (big : 10 ≤ V.card) :
    B = C := by
  let J := B ∩ C
  let P := (B \ C) ×ˢ (C \ B)
  let h (p : Finset Point × Finset Point) := p.1 ∩ p.2
  have sub : V ⊆ (J.biUnion fun a => a ∩ V) ∪ P.biUnion h := by
    intro p hp
    obtain ⟨a,ab,pa⟩ := mem_biUnion.mp (vb hp)
    obtain ⟨b,bc,pb⟩ := mem_biUnion.mp (vc hp)
    by_cases ac : a ∈ C
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨a,mem_inter.mpr ⟨ab,ac⟩,mem_inter.mpr ⟨pa,hp⟩⟩)
    by_cases bb : b ∈ B
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨b,mem_inter.mpr ⟨bb,bc⟩,mem_inter.mpr ⟨pb,hp⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_sdiff.mpr ⟨ab,ac⟩,mem_sdiff.mpr ⟨bc,bb⟩⟩,mem_inter.mpr ⟨pa,pb⟩⟩)
  have left : (J.biUnion fun a => a ∩ V).card ≤ J.card * 4 := by
    have s := sum_le_sum (s := J) fun a ha => small a (mem_inter.mp ha).1 (mem_inter.mp ha).2
    rw [sum_const,smul_eq_mul] at s
    exact card_biUnion_le.trans s
  have one (p) (hp : p ∈ P) : (h p).card ≤ 1 := by
    obtain ⟨a,b⟩ := p
    obtain ⟨m,n⟩ := mem_product.mp hp
    obtain ⟨ab,ac⟩ := mem_sdiff.mp m
    obtain ⟨bc,_⟩ := mem_sdiff.mp n
    exact (lb a ab).overlap (lc b bc) (fun e => ac (e.symm ▸ bc))
  have right := card_biUnion_le.trans (sum_le_sum one)
  rw [sum_const,smul_eq_mul,mul_one] at right
  have bc := card_sdiff_add_card_inter B C
  have cb := card_sdiff_add_card_inter C B
  rw [inter_comm] at cb
  have n : P.card = (3-J.card)*(3-J.card) := by
    unfold P J
    rw [card_product,show (B \ C).card = 3-(B ∩ C).card by omega,
      show (C \ B).card = 3-(B ∩ C).card by omega]
  have le : 10 ≤ J.card * 4 + (3-J.card)*(3-J.card) :=
    ((big.trans (card_le_card sub)).trans (card_union_le _ _)).trans
      (Nat.add_le_add left (right.trans n.le))
  have size : J.card ≤ 3 := (card_le_card inter_subset_left).trans nb.le
  have eq : J.card = 3 := by
    generalize J.card = k at le size ⊢
    interval_cases k <;> first | rfl | contradiction
  have jb : J = B := eq_of_subset_of_card_le inter_subset_left (by omega)
  have jc : J = C := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact jb.symm.trans jc

theorem tight_shared {D : Finset (Finset Point)} {y : Point}
    (na : A.card = 36) (nd : D.card = 4) (sz : ∀ l ∈ D, l.card = 6)
    (cov : IsCover A x B) (cov' : IsCover A y C) (xa : x ∈ A)
    (db : D ⊆ B) (dc : D ⊆ C)
    (bound : ∀ a ∈ B \ D, a ∈ C \ D → (a \ D.biUnion id).card ≤ 4) :
    x = y := by
  let V := A \ (D.biUnion id ∪ {x,y})
  have big : 10 ≤ V.card := by
    have le := card_biUnion_le.trans (sum_le_sum fun l hl => (sz l hl).le)
    rw [sum_const,smul_eq_mul,nd] at le
    change (D.biUnion id).card ≤ 4 * 6 at le
    have sub := card_union_le (D.biUnion id) ({x,y} : Finset Point)
    have lim := card_le_two (a := x) (b := y)
    have rest := card_sdiff_add_card_inter A (D.biUnion id ∪ {x,y})
    have u : (A ∩ (D.biUnion id ∪ {x,y})).card ≤ (D.biUnion id ∪ {x,y}).card :=
      card_le_card inter_subset_right
    unfold V
    omega
  have sub (T : Finset (Finset Point)) (p : Point) (h : IsCover A p T)
      (m : p ∈ ({x,y} : Finset Point)) : V ⊆ (T \ D).biUnion id := by
    intro z hz
    obtain ⟨za,n⟩ := mem_sdiff.mp hz
    have c : z ∈ T.biUnion id := by
      rw [h.2.2]
      exact mem_erase.mpr ⟨fun e => n (mem_union_right _ (e.symm ▸ m)),za⟩
    obtain ⟨l,lt,zl⟩ := mem_biUnion.mp c
    exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr
      ⟨lt,fun ld => n (mem_union_left _ (mem_biUnion.mpr ⟨l,ld,zl⟩))⟩,zl⟩
  have small (a) (ha : a ∈ B \ D) (hc : a ∈ C \ D) : (a ∩ V).card ≤ 4 := by
    refine (card_le_card ?_).trans (bound a ha hc)
    intro p hp
    obtain ⟨pa,pv⟩ := mem_inter.mp hp
    exact mem_sdiff.mpr ⟨pa,fun d => (mem_sdiff.mp pv).2 (mem_union_left _ d)⟩
  have nb : (B \ D).card = 3 := by rw [card_sdiff_of_subset db,cov.1,nd]
  have nc : (C \ D).card = 3 := by rw [card_sdiff_of_subset dc,cov'.1,nd]
  have eq := tight_cubic nb nc (fun a ha => cov.2.1 a (mem_sdiff.mp ha).1)
    (fun a ha => cov'.2.1 a (mem_sdiff.mp ha).1) (sub B x cov (by simp))
    (sub C y cov' (by simp)) small big
  have same : B = C := by
    rw [← sdiff_union_of_subset db,eq,sdiff_union_of_subset dc]
  by_contra d
  have xx : x ∈ C.biUnion id := cov'.2.2.symm ▸ mem_erase.mpr ⟨d,xa⟩
  rw [← same,cov.2.2] at xx
  exact (mem_erase.mp xx).1 rfl
end OMA.S_g_gasca_maeztu_7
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
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Residual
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

theorem four_nonusers {Y : Finset Point} (size : 7 ≤ Y.card) :
    4 ≤ (Y.filter fun x => ¬ CanSep 2 Y x).card := by
  obtain ⟨x,hx,nx⟩ := exists_nonuser (Y := Y) (d := 2) size
  obtain ⟨a,ha,ax,na,_⟩ := second_nonuser hx nx (G := 1) (by simp) (by simp)
  obtain ⟨L,ld,la,lx⟩ := line_separates_two ax
  obtain ⟨b,hb,bx,nb,lb⟩ := second_nonuser hx nx (G := L) (ld.trans (by decide)) lx
  have ba : b ≠ a := by rintro rfl; exact lb la
  obtain ⟨M,md,mb,mx⟩ := line_separates_two bx
  obtain ⟨c,hc,cx,nc,pc⟩ := second_nonuser hx nx (G := L*M)
    ((totalDegree_mul ..).trans (Nat.add_le_add ld md)) (by rw [map_mul]; exact mul_ne_zero lx mx)
  have ca : c ≠ a := by rintro rfl; exact pc (by rw [map_mul,la,zero_mul])
  have cb : c ≠ b := by rintro rfl; exact pc (by rw [map_mul,mb,mul_zero])
  have sub : ({c,b,a,x} : Finset Point) ⊆ Y.filter fun p => ¬ CanSep 2 Y p := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hc,nc⟩
    · exact mem_filter.mpr ⟨hb,nb⟩
    · exact mem_filter.mpr ⟨ha,na⟩
    · exact mem_filter.mpr ⟨hx,nx⟩
  exact le_trans (by simp [ca,cb,cx,ba,bx,ax]) (card_le_card sub)

theorem quadratic_cap {V K : Finset Point} (size : 7 ≤ V.card) (sub : K ⊆ V)
    (sep : ∀ x ∈ K, CanSep 2 V x) : K.card ≤ 3 := by
  by_contra! big
  obtain ⟨U,uk,nu⟩ := exists_subset_card_eq (show 4 ≤ K.card by omega)
  have uv := uk.trans sub
  have room : 3 ≤ (V \ U).card := by rw [card_sdiff_of_subset uv,nu]; omega
  obtain ⟨R,rv,nr⟩ := exists_subset_card_eq room
  have dis : Disjoint U R := disjoint_left.mpr fun _ hu hr => (mem_sdiff.mp (rv hr)).2 hu
  have many := four_nonusers (Y := U ∪ R) (by rw [card_union_of_disjoint dis,nu,nr])
  have few : ((U ∪ R).filter fun x => ¬ CanSep 2 (U ∪ R) x) ⊆ R := by
    intro x hx
    obtain ⟨m,n⟩ := mem_filter.mp hx
    rcases mem_union.mp m with hx|hx
    · obtain ⟨P,d,v,z⟩ := sep x (uk hx)
      exact (n ⟨P,d,v,fun y hy => z y ((union_subset uv (rv.trans sdiff_subset)) hy)⟩).elim
    exact hx
  have h := many.trans (card_le_card few)
  omega
end Residual

theorem residual_three_le {A Z : Finset Point} {E : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
    (gc : IsGC 7 A) (el : ∀ l ∈ E, IsLine A l) (ne : E.card = 5)
    (nu : (E.biUnion id).card ≤ 29) (sub : Z ⊆ A) (cov : ∀ x ∈ Z, IsCover A x (S x)) :
    (Z.filter fun x => E ⊆ S x).card ≤ 3 := by
  let V := A \ E.biUnion id
  let K := Z.filter fun x => E ⊆ S x
  have uv : E.biUnion id ⊆ A := biUnion_subset.mpr fun t ht => (el t ht).sub
  have size : 7 ≤ V.card := by
    unfold V
    rw [card_sdiff_of_subset uv,gc.1]
    omega
  have subK : K ⊆ V := by
    intro x hx
    obtain ⟨xz,ex⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨sub xz,?_⟩
    intro xu
    obtain ⟨l,le,xl⟩ := mem_biUnion.mp xu
    have h : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,ex le,xl⟩
    rw [(cov x xz).2.2] at h
    exact notMem_erase _ _ h
  refine Residual.quadratic_cap size subK ?_
  obtain ⟨u,hu⟩ := eqs_exist A
  intro x hx
  obtain ⟨xz,ex⟩ := mem_filter.mp hx
  obtain ⟨sz,ls,full⟩ := cov x xz
  let D := S x \ E
  have dl : ∀ t ∈ D, IsLine A t := fun t ht => ls t (mem_sdiff.mp ht).1
  refine ⟨lp u D,?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have bound := sum_le_sum (s := D) fun t _ => form_degree (u t)
    simpa [D,card_sdiff_of_subset ex,sz,ne] using bound
  · intro z
    obtain ⟨t,td,xt⟩ := mem_biUnion.mp ((hu.zero dl (sub xz)).mp z)
    have h : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,(mem_sdiff.mp td).1,xt⟩
    rw [full] at h
    exact notMem_erase _ _ h
  · intro y hy yx
    obtain ⟨ya,notE⟩ := mem_sdiff.mp hy
    have hy' : y ∈ (S x).biUnion id := full.symm ▸ mem_erase.mpr ⟨yx,ya⟩
    obtain ⟨t,ts,yt⟩ := mem_biUnion.mp hy'
    exact (hu.zero dl ya).mpr (mem_biUnion.mpr
      ⟨t,mem_sdiff.mpr ⟨ts,fun te => notE (mem_biUnion.mpr ⟨t,te,yt⟩)⟩,yt⟩)
end
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}

theorem few_hits (gc : IsGC 7 A)
    (fam : DenseFamily A R) (kr : K ∈ R)
    (ne : E.card = 4) (nu : (E.biUnion id).card = 24)
    (el : ∀ t ∈ E, IsLine A t) (out : ∀ t ∈ E, t ∉ R) :
    2 ≤ (E.biUnion id ∩ K).card := by
  let U := E.biUnion id
  let Y := (U \ K) ∩ R.biUnion id
  have ua : U ⊆ A := biUnion_subset.mpr fun t ht => (el t ht).sub
  have yu : Y ⊆ U := inter_subset_left.trans sdiff_subset
  have budget (t) (te : t ∈ E) : (t ∩ Y).card ≤ 4 := by
    have h : t ∩ Y ⊆ t ∩ (R.erase K).biUnion id := by
      intro p hp
      obtain ⟨pt,py⟩ := mem_inter.mp hp
      obtain ⟨a,ar,pa⟩ := mem_biUnion.mp (mem_inter.mp py).2
      have ak : a ≠ K := fun eq => (mem_sdiff.mp (mem_inter.mp py).1).2 (eq ▸ pa)
      exact mem_inter.mpr ⟨pt,mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨ak,ar⟩,pa⟩⟩
    have b := Residual.row_bound (el t te) (R := R.erase K)
      (fun a ha => fam.2.1 a (mem_of_mem_erase ha)) (fun e => out t te (mem_of_mem_erase e))
    rw [card_erase_of_mem kr,fam.1] at b
    exact (card_le_card h).trans b
  have yl := Residual.trans_count yu budget
  rw [ne] at yl
  have mx := Residual.misses_six gc fam.2.1 fam.2.2
  have lim := card_le_card (show (U \ K) \ R.biUnion id ⊆ A \ R.biUnion id from
    sdiff_subset_sdiff (sdiff_subset.trans ua) Subset.rfl)
  have v := card_sdiff_add_card_inter (U \ K) (R.biUnion id)
  have w := card_sdiff_add_card_inter U K
  change U.card = 24 at nu
  change 2 ≤ (U ∩ K).card
  unfold Y at yl
  omega

theorem few_force (cov : IsCover A x B) (eb : E ⊆ B)
    (ne : E.card = 4) (kl : IsLine A K)
    (off : 5 ≤ (K \ E.biUnion id).card) : K ∈ B := by
  by_contra bad
  have bound := Residual.row_bound kl (R := B \ E)
    (fun t ht => cov.2.1 t (mem_sdiff.mp ht).1) (fun e => bad (mem_sdiff.mp e).1)
  rw [card_sdiff_of_subset eb,cov.1,ne] at bound
  have sub : (K \ E.biUnion id).erase x ⊆ K ∩ (B \ E).biUnion id := by
    intro p hp
    obtain ⟨px,m⟩ := mem_erase.mp hp
    obtain ⟨pk,no⟩ := mem_sdiff.mp m
    have pb : p ∈ B.biUnion id := by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨px,kl.sub pk⟩
    obtain ⟨l,lb,pl⟩ := mem_biUnion.mp pb
    exact mem_inter.mpr ⟨pk,mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨lb,
      fun le => no (mem_biUnion.mpr ⟨l,le,pl⟩)⟩,pl⟩⟩
  have c := (card_le_card sub).trans bound
  by_cases hx : x ∈ K \ E.biUnion id
  · rw [card_erase_of_mem hx] at c; omega
  · rw [erase_eq_of_notMem hx] at c; omega

theorem few_users (gc : IsGC 7 A) (cap : Capped A 7)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (ne : E.card = 4) (nu : (E.biUnion id).card = 24)
    (el : ∀ t ∈ E, IsLine A t) (sz : ∀ t ∈ E, t.card = 6)
    (out : ∀ t ∈ E, t ∉ G.biUnion id)
    (short : ∀ l, IsLine A l → l ∉ G.biUnion id → l ∉ E → l.card ≤ 5)
    (sub : Z ⊆ A) (cov : ∀ x ∈ Z, IsCover A x (S x)) :
    (Z.filter fun x => E ⊆ S x).card ≤ 3 := by
  by_cases big : ∃ a : Finset Point, IsLine A a ∧ a ∉ E ∧ 5 ≤ (a \ E.biUnion id).card
  · obtain ⟨a,la,ae,off⟩ := big
    have bd : (a \ E.biUnion id).card ≤ 5 := by
      by_cases c : a ∈ G.biUnion id
      · obtain ⟨R,hr,ar⟩ := mem_biUnion.mp c
        have two := few_hits gc (fam R hr) ar ne nu el (fun t ht tr => out t ht
          (mem_biUnion.mpr ⟨R,hr,tr⟩))
        rw [inter_comm] at two
        have k := card_sdiff_add_card_inter a (E.biUnion id)
        have m := la.le cap
        omega
      · exact (card_le_card sdiff_subset).trans (short a la c ae)
    let F := insert a E
    have nf : F.card = 5 := by unfold F; rw [card_insert_of_notMem ae,ne]
    have lf (t) (ht : t ∈ F) : IsLine A t := by
      rcases mem_insert.mp ht with rfl | h
      · exact la
      exact el _ h
    have uf : (F.biUnion id).card ≤ 29 := by
      unfold F
      rw [biUnion_insert, id_eq]
      have n := card_union_add_card_inter a (E.biUnion id)
      have v := card_sdiff_add_card_inter a (E.biUnion id)
      omega
    have m := XM.residual_three_le (S := S) gc lf nf uf sub cov
    refine (card_le_card ?_).trans m
    intro x hx
    obtain ⟨xz,ex⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xz,insert_subset (few_force (cov x xz) ex ne la off) ex⟩
  · apply le_trans _ (show 1 ≤ 3 from by decide)
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨xz,ex⟩ := mem_filter.mp hx
    obtain ⟨yz,ey⟩ := mem_filter.mp hy
    apply tight_shared gc.1 ne sz (cov x xz) (cov y yz) (sub xz) ex ey
    intro a ha _
    obtain ⟨m,n⟩ := mem_sdiff.mp ha
    by_contra! b
    exact big ⟨a,(cov x xz).2.1 _ m,n,b⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z K a b t : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
noncomputable def few_ch (B C F : Finset (Finset Point)) := (F.filter fun t => FewCharge B C t).card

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

theorem few_anchor (gc : IsGC 7 A) (cap : Capped A 7)
    (sz : ∀ l ∈ E, l.card = 6) (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ C → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa : x ∈ A) (cov : IsCover A x B)
    (ha : a ∈ B ∩ C) (sa : a.card = 7) (meet : ∀ b ∈ B ∩ C, (a ∩ b).Nonempty) :
    6 ≤ 2 * (B ∩ C).card + (B ∩ E).card + few_ch B C E + few_ch B C F := by
  let D := E.filter fun t => FewCharge B C t
  let H := F.filter fun t => FewCharge B C t
  have sub : B.biUnion id ⊆ a ∪ B.biUnion (fun l => l \ a) := by
    intro y hy
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp hy
    by_cases ya : y ∈ a
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [cov.2.2,card_erase_of_mem xa,gc.1,sa] at size
  have each (l) (hl : l ∈ B) :
      (l \ a).card + (if l = a then 6 else 0) ≤ 4 + 2 * (if l ∈ C then 1 else 0)
        + (if l ∈ E then 1 else 0) + (if l ∈ D then 1 else 0) + (if l ∈ H then 1 else 0) := by
    by_cases la : l = a
    · subst l
      rw [sdiff_eq_empty_iff_subset.mpr (Subset.refl a),card_empty,if_pos rfl,if_pos (mem_inter.mp ha).2]; omega
    rw [if_neg la]
    have v := card_sdiff_add_card_inter l a
    rw [inter_comm] at v
    have drop (h : ¬ Disjoint a l) : 0 < (a ∩ l).card :=
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
    by_cases c : l ∈ C
    · have k := card_pos.mpr (meet l (mem_inter.mpr ⟨hl,c⟩))
      have m := (cov.2.1 l hl).le cap
      rw [if_pos c]; omega
    have ch (d : Disjoint a l) : FewCharge B C l := ⟨hl,a,ha,sa,d⟩
    by_cases e : l ∈ E
    · rw [if_pos e]
      rw [sz l e] at v
      by_cases d : Disjoint a l
      · rw [if_pos (show l ∈ D from mem_filter.mpr ⟨e,ch d⟩)]; omega
      have := drop d
      omega
    by_cases w : l ∈ F
    · rw [nf l w] at v
      by_cases d : Disjoint a l
      · rw [if_pos (show l ∈ H from mem_filter.mpr ⟨w,ch d⟩)]; omega
      have := drop d
      omega
    have := short l (cov.2.1 l hl) c e w
    omega
  have agg := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_inter.mp ha).1,← sum_filter,
    filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,cov.1] at agg
  have d : (B ∩ D).card ≤ few_ch B C E := card_le_card inter_subset_right
  have h : (B ∩ H).card ≤ few_ch B C F := card_le_card inter_subset_right
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t f r : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem w15_twocost (gc : IsGC 7 A) (cap : Capped A 7)
    (sz : ∀ l ∈ E, l.card = 6) (nf : f.card = 5)
    (short : ∀ l ∈ B, IsLine A l → l ∉ C → l ∉ E → l ≠ f → l.card ≤ 4)
    (xa : x ∈ A) (cov : IsCover A x B) (small : (B ∩ E).card ≤ 1)
    (ab : a ≠ b) (eq : B ∩ C = {a,b}) (ha : a ∈ B ∩ C) (hb : b ∈ B ∩ C)
    (two : (B ∩ C).card = 2) (meet : (a ∩ b).Nonempty)
    (unit : ∀ l ∈ C, l.card = 7 → ∀ t ∈ E ∪ F, ∀ r ∈ E ∪ F, Disjoint l t → Disjoint l r → t = r)
    (ff : f ∈ F) (nt : ¬ TwiceMiss C f) :
    ∃ t ∈ B ∩ E, TwiceMiss C t := by
  let K := a ∪ b
  have sub : B.biUnion id ⊆ K ∪ B.biUnion (fun l => l \ K) := by
    intro y hy
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp hy
    by_cases ya : y ∈ K
    · exact mem_union_left _ ya
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨yl,ya⟩⟩)
  have size := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have full : (B.biUnion id).card = 35 := by rw [cov.2.2,card_erase_of_mem xa,gc.1]
  rw [full] at size
  have one := card_pos.mpr meet
  have m : K.card + (a ∩ b).card = a.card + b.card := card_union_add_card_inter a b
  have sa := (cov.2.1 a (mem_inter.mp ha).1).le cap
  have sb := (cov.2.1 b (mem_inter.mp hb).1).le cap
  let D := E.filter fun l => Disjoint l K
  have dd : (B ∩ D).card ≤ 1 := (card_le_card (inter_subset_inter (Subset.refl B)
    (filter_subset _ E))).trans small
  have each (l) (hl : l ∈ B) :
      (l \ K).card + 4 * (if l ∈ C then 1 else 0) ≤ 4 + (if l ∈ E then 1 else 0)
        + (if l ∈ D then 1 else 0) + (if l = f then
          (if Disjoint f K then 1 else 0) else 0) := by
    have v := card_sdiff_add_card_inter l K
    have drop (h : ¬ Disjoint l K) : 0 < (l ∩ K).card :=
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
    by_cases c : l ∈ C
    · have h : l ⊆ K := by
        have z := mem_inter.mpr ⟨hl,c⟩
        rw [eq] at z
        rcases mem_insert.mp z with rfl | q
        · exact subset_union_left
        rw [mem_singleton.mp q]
        exact subset_union_right
      rw [sdiff_eq_empty_iff_subset.mpr h,card_empty,if_pos c]
      omega
    rw [if_neg c]
    by_cases e : l ∈ E
    · rw [if_pos e]
      rw [sz l e] at v
      by_cases d : Disjoint l K
      · rw [if_pos (show l ∈ D from mem_filter.mpr ⟨e,d⟩)]
        omega
      have := drop d
      omega
    by_cases w : l = f
    · subst l
      rw [if_pos rfl]
      by_cases d : Disjoint f K
      · rw [if_pos d]; omega
      have := drop d
      omega
    have := short l hl (cov.2.1 l hl) c e w
    omega
  have agg := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',← sum_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul,mul_one,cov.1,two] at agg
  have ac := (mem_inter.mp ha).2
  have bc := (mem_inter.mp hb).2
  have ht : 0 < (B ∩ D).card := by
    by_contra! bad
    by_cases d : Disjoint f K
    · have ns : ¬ (a.card = 7 ∧ b.card = 7) := fun h =>
        nt ⟨a,ac,b,bc,ab,h.1,h.2,d.symm.mono_left subset_union_left,d.symm.mono_left subset_union_right⟩
      split_ifs at agg <;> omega
    split_ifs at agg <;> omega
  obtain ⟨t,ht⟩ := card_pos.mp ht
  obtain ⟨tb,td⟩ := mem_inter.mp ht
  obtain ⟨te,d⟩ := mem_filter.mp td
  have same {l : Finset Point} (lc : l ∈ C) (sub : l ⊆ K) (s : l.card = 7)
      (df : Disjoint f K) : False := by
    have eq := unit l lc s t (mem_union_left _ te) f (mem_union_right _ ff)
      (d.symm.mono_left sub) (df.symm.mono_left sub)
    have := sz t te
    rw [eq] at this
    omega
  have hi : a.card = 7 ∧ b.card = 7 := by
    by_cases df : Disjoint f K
    · have na : a.card ≠ 7 := fun s => same ac subset_union_left s df
      have nb : b.card ≠ 7 := fun s => same bc subset_union_right s df
      split_ifs at agg <;> omega
    split_ifs at agg <;> omega
  exact ⟨t,mem_inter.mpr ⟨tb,te⟩,a,ac,b,bc,ab,hi.1,hi.2,d.symm.mono_left subset_union_left,
    d.symm.mono_left subset_union_right⟩
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t f r : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem w15_more (gc : IsGC 7 A) (cap : Capped A 7)
    (fam : ∀ R ∈ G, DenseFamily A R)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (core : ∀ R ∈ G, Z ⊆ R.biUnion id)
    (ne : E.card = 4) (nu : (E.biUnion id).card = 24)
    (el : ∀ l ∈ E, IsLine A l) (sz : ∀ l ∈ E, l.card = 6)
    (nf : ∀ l ∈ F, l.card = 5)
    (short : ∀ l, IsLine A l → l ∉ G.biUnion id → l ∉ E → l ∉ F → l.card ≤ 4)
    (xa : x ∈ A) (xz : x ∈ Z) (cov : IsCover A x B)
    (unit : ∀ l ∈ G.biUnion id, l.card = 7 → ∀ t ∈ E ∪ F, ∀ r ∈ E ∪ F, Disjoint l t → Disjoint l r → t = r)
    (eqf : F = {f,r}) (rr : r ∈ F) (nt : ¬ TwiceMiss (G.biUnion id) r) :
    3 ≤ (B ∩ G.biUnion id).card ∨
      (2 ≤ (B ∩ G.biUnion id).card ∧ ∃ R ∈ G, (B ∩ R).card = 2) ∨ E ⊆ B ∨
      (2 ≤ (B ∩ G.biUnion id).card ∧ (f ∈ B ∨ ∃ t ∈ B ∩ E, TwiceMiss (G.biUnion id) t)) := by
  rcases few_split cov ne el sz nu with small|all
  · by_cases large : 3 ≤ (B ∩ G.biUnion id).card
    · exact Or.inl large
    have low : 2 ≤ (B ∩ G.biUnion id).card := by
      by_contra! lt
      by_cases sev : ∃ a ∈ B ∩ G.biUnion id, a.card = 7
      · obtain ⟨a,ha,sa⟩ := sev
        have eq : B ∩ G.biUnion id = {a} := eq_singleton_iff_unique_mem.mpr
          ⟨ha,fun l hl => card_le_one.mp (by omega) _ hl _ ha⟩
        have meet : ∀ b ∈ B ∩ G.biUnion id, (a ∩ b).Nonempty := by
          rw [eq]
          simpa using (card_pos.mp (show 0 < a.card by omega))
        have k := few_anchor gc cap sz nf short xa cov ha sa meet
        have bound (D) (sub : D ⊆ E ∪ F) : few_ch B (G.biUnion id) D ≤ 1 := by
          apply card_le_one.mpr
          intro t ht u hu
          obtain ⟨te,_,l,hl,_,dl⟩ := mem_filter.mp ht
          obtain ⟨ue,_,j,hj,_,dj⟩ := mem_filter.mp hu
          rw [eq,mem_singleton] at hl hj
          subst l j
          exact unit a (mem_inter.mp ha).2 sa t (sub te) u (sub ue) dl dj
        have := bound E subset_union_left
        have := bound F subset_union_right
        omega
      have w := few_plain gc cap sz nf short xa cov sev
      have le : (B ∩ F).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [eqf];exact card_le_two)
      omega
    have two : (B ∩ G.biUnion id).card = 2 := by omega
    right
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
    have ha : a ∈ B ∩ G.biUnion id := by rw [eq]; simp
    have hb : b ∈ B ∩ G.biUnion id := by rw [eq]; simp
    obtain ⟨R,rg,ar⟩ := mem_biUnion.mp (mem_inter.mp ha).2
    obtain ⟨Q,qg,bq⟩ := mem_biUnion.mp (mem_inter.mp hb).2
    by_cases same : R = Q
    · left
      refine ⟨two.ge,?_⟩
      subst Q
      have sub : B ∩ R ⊆ B ∩ G.biUnion id := by
        intro z hz
        obtain ⟨zb,zr⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨zb,mem_biUnion.mpr ⟨R,rg,zr⟩⟩
      have sup : B ∩ G.biUnion id ⊆ B ∩ R := by
        rw [eq]
        exact insert_subset (mem_inter.mpr ⟨(mem_inter.mp ha).1,ar⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hb).1,bq⟩))
      exact ⟨R,rg,by rw [Subset.antisymm sub sup,two]⟩
    obtain ⟨dis,off⟩ := sep R rg Q qg same
    have full := poly_full_row gc (fam R rg) (fam Q qg) dis off ar (core R rg xz) (core Q qg xz)
      cov (mem_inter.mp ha).1
    have meet : (a ∩ b).Nonempty :=
      card_pos.mp (by rw [poly_row_meets (fam R rg) (fam Q qg) dis ar full.1 bq]; decide)
    refine Or.inr (Or.inr ⟨two.ge,?_⟩)
    by_cases ch : f ∈ B
    · exact Or.inl ch
    right
    have short' (l) (lb : l ∈ B) (ll : IsLine A l) (lc : l ∉ G.biUnion id) (le : l ∉ E) (lr : l ≠ r) :
        l.card ≤ 4 := by
      refine short l ll lc le ?_
      rw [eqf,mem_insert,mem_singleton]
      exact fun h => ch ((h.resolve_right lr) ▸ lb)
    exact w15_twocost gc cap sz (nf _ rr) short' xa cov small ab eq ha hb two meet unit rr nt
  · exact Or.inr (Or.inr (Or.inl all))
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t f r : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem w15_agg {S : Point → Finset (Finset Point)} {P : Finset Point}
    (line : ∀ l ∈ C, IsLine A l)
    (zx : Z ⊆ A) (zs : Z.card = 12)
    (cov : ∀ x ∈ A, IsCover A x (S x))
    (cost : ∀ t ∈ E, TwiceMiss C t → ∀ r ∈ E, TwiceMiss C r → t = r)
    (ch : (Z.filter fun x => f ∈ S x).card ≤ 4)
    (rare : ∀ l ∈ C, l.card = 7 → (l ∩ Z).card ≤ 1)
    (use : ∀ t ∈ E, TwiceMiss C t → (Z.filter fun x => t ∈ S x).card ≤ 4)
    (lim : (Z.filter fun x => E ⊆ S x).card ≤ 3)
    (cash : (∑ x ∈ Z, (S x ∩ C).card) + P.card ≤ 22)
    (cases : ∀ x ∈ Z, 3 ≤ (S x ∩ C).card ∨
      (2 ≤ (S x ∩ C).card ∧ x ∈ P) ∨ E ⊆ S x ∨
      (2 ≤ (S x ∩ C).card ∧ (f ∈ S x ∨ ∃ t ∈ S x ∩ E, TwiceMiss C t))) : False := by
  have lt : (Z ∩ P).card ≤ P.card := card_le_card inter_subset_right
  by_cases yes : ∃ t ∈ E, TwiceMiss (C) t
  · obtain ⟨t,te,tm⟩ := yes
    have uniq := cost t te tm
    have ut := use t te tm
    obtain ⟨a,ac,b,bc,ab,sa,sb,da,db⟩ := tm
    have one (x) (hx : x ∈ Z) :
        3 ≤ (S x ∩ C).card + (if x ∈ P then 1 else 0) +
          (if t ∈ S x then 1 else 0) + (if x ∈ a then 1 else 0) + (if x ∈ b then 1 else 0) +
          (if f ∈ S x then 1 else 0) := by
      have c := cov x (zx hx)
      have k := card_sdiff_add_card_inter (S x) (C)
      rw [c.1] at k
      rcases cases x hx with j|⟨j,p⟩|u|⟨j,v|⟨s,hs,ms⟩⟩
      · omega
      · rw [if_pos p]; omega
      · rw [if_pos (u te)]
        have h := avoider_cost (line a ac) (line b bc) ab ac bc sa sb da db (u te) c
        omega
      · rw [if_pos v]; omega
      · have eq := uniq s (mem_inter.mp hs).2 ms
        subst s
        rw [if_pos (mem_inter.mp hs).1]
        omega
    have h := sum_le_sum one
    simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const,
      smul_eq_mul,mul_one,zs] at h
    have la := rare a ac sa
    have lb := rare b bc sb
    rw [inter_comm] at la lb
    omega
  have one (x) (hx : x ∈ Z) :
      3 ≤ (S x ∩ C).card + (if x ∈ P then 1 else 0) +
        3 * (if E ⊆ S x then 1 else 0) + (if f ∈ S x then 1 else 0) := by
    rcases cases x hx with j|⟨j,p⟩|u|⟨j,v|⟨s,hs,ms⟩⟩
    · omega
    · rw [if_pos p]; omega
    · rw [if_pos u]; omega
    · rw [if_pos v]; omega
    · exact (yes ⟨s,(mem_inter.mp hs).2,ms⟩).elim
  have h := sum_le_sum one
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, sum_const,
    smul_eq_mul,mul_one,zs] at h
  omega
end OMA.S_g_gasca_maeztu_7
end

section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A Z a b t f r : Finset Point} {x : Point}
    {G : Finset (Finset (Finset Point))} {B C E F L R Q : Finset (Finset Point)}

theorem w15_pick
    (fe : F.card = 2)
    (rare : (A.filter fun x => XM.valency B x < 4 ∨ 5 < XM.valency B x).card ≤ 1)
    (inside : C ⊆ B)
    (cash : ∀ l ∈ C, l.card = 7 → l ⊆ A ∧
      ((E ∪ F).filter fun t => Disjoint l t).card ≤
      (l.filter fun x => XM.valency B x = 3).card) :
    (∀ l ∈ C, l.card = 7 → ∀ t ∈ E ∪ F, ∀ r ∈ E ∪ F, Disjoint l t → Disjoint l r → t = r) ∧
    (∃ f ∈ F, ∀ r ∈ F, TwiceMiss C r → r = f) := by
  let Y := A.filter fun x => XM.valency B x < 4 ∨ 5 < XM.valency B x
  let K := fun l : Finset Point => (E ∪ F).filter fun t => Disjoint l t
  have bill (l) (lc : l ∈ C) (sz : l.card = 7) :
      (K l).card ≤ (Y ∩ l).card := by
    refine (cash l lc sz).2.trans (card_le_card ?_)
    intro x hx
    obtain ⟨xl,v⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(cash l lc sz).1 xl,Or.inl (by omega)⟩,xl⟩
  have one (l) (lc : l ∈ C) (s : l.card = 7) : (K l).card ≤ 1 :=
    (bill l lc s).trans ((card_le_card inter_subset_left).trans rare)
  refine ⟨fun l lc s t te r re d h => card_le_one.mp (one l lc s)
    t (mem_filter.mpr ⟨te,d⟩) r (mem_filter.mpr ⟨re,h⟩),?_⟩
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp fe
  have uf : u ∈ F := by rw [eq]; simp
  have vf : v ∈ F := by rw [eq]; simp
  by_cases twin : TwiceMiss C u
  · refine ⟨u,uf,?_⟩
    intro z zf dz
    by_contra zu
    obtain ⟨a,ac,b,bc,ab,sa,sb,da,db⟩ := twin
    obtain ⟨p,pc,q,qc,pq,sp,sq,dp,dq⟩ := dz
    have hit (l) (lc : l ∈ C) (s : l.card = 7) (t) (tf : t ∈ F) (d : Disjoint l t) :
        1 ≤ (Y ∩ l).card := (card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_union_right _ tf,d⟩⟩).trans_le (bill l lc s)
    obtain ⟨w,hw⟩ := card_pos.mp (hit a ac sa u uf da)
    have wy := (mem_inter.mp hw).1
    have all (l) (lc : l ∈ C) (s : l.card = 7) (t) (tf : t ∈ F) (d : Disjoint l t) :
        l ∈ B.filter fun j => w ∈ j := by
      obtain ⟨i,hi⟩ := card_pos.mp (hit l lc s t tf d)
      obtain ⟨iy,il⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨inside lc,(card_le_one.mp rare i iy w wy) ▸ il⟩
    have cross (l) (lc : l ∈ C) (s : l.card = 7) (d : Disjoint l u) (j)
        (e : Disjoint j z) : l ≠ j := by
      rintro rfl
      exact zu (card_le_one.mp (one l lc s) z (mem_filter.mpr ⟨mem_union_right _ zf,e⟩)
        u (mem_filter.mpr ⟨mem_union_right _ uf,d⟩))
    have sub : ({a,b,p,q} : Finset (Finset Point)) ⊆ B.filter fun j => w ∈ j := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨all a ac sa u uf da,all b bc sb u uf db,all p pc sp z zf dp,all q qc sq z zf dq⟩
    have four := card_le_card sub
    rw [card_insert_of_notMem (by simp [ab,cross a ac sa da p dp,cross a ac sa da q dq] :
        a ∉ ({b,p,q} : Finset (Finset Point))),
      card_eq_three.mpr ⟨b,p,q,cross b bc sb db p dp,cross b bc sb db q dq,pq,rfl⟩] at four
    have at3 : XM.valency B w = 3 := by
      have cost := (cash a ac sa).2
      have pos : 0 < (K a).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_union_right _ uf,da⟩⟩
      obtain ⟨i,hi⟩ := card_pos.mp (pos.trans_le cost)
      obtain ⟨ia,v3⟩ := mem_filter.mp hi
      have iy : i ∈ Y := mem_filter.mpr ⟨(cash a ac sa).1 ia,Or.inl (by omega)⟩
      exact (card_le_one.mp rare i iy w wy) ▸ v3
    change 4 ≤ XM.valency B w at four
    rw [at3] at four
    contradiction
  refine ⟨v,vf,?_⟩
  intro z zf dz
  rw [eq,mem_insert,mem_singleton] at zf
  exact zf.resolve_left (fun e => twin (e ▸ dz))
end OMA.S_g_gasca_maeztu_7
end

open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
set_option maxHeartbeats 5000000 in

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S E e d ne empty pay count
  let B := E 6
  have be : B = XM.linesOf X 6 \ G.biUnion id := rfl
  have gg : ∀ R ∈ G, (∀ l ∈ R, IsLine X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30 :=
    fun R hr => (fam R).mp hr
  have dis := fun R hr Q hq hne => (sep R hr Q hq hne).1
  have apart := fun R hr Q hq hne => (sep R hr Q hq hne).2
  have el (t) (ht : t ∈ B) : IsLine X t := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
  have sz (t) (ht : t ∈ B) : t.card = 6 := (mem_filter.mp (mem_sdiff.mp ht).1).2
  have nb : B.card = 4 := ne
  by_contra! wide
  change 23 < (B.biUnion id).card at wide
  have nu : (B.biUnion id).card = 24 := by
    have u : (B.biUnion id).card ≤ ∑ t ∈ B, t.card := card_biUnion_le
    rw [sum_congr rfl (g := fun _ => 6) sz, sum_const, smul_eq_mul, nb] at u
    omega
  have raw := XM.four_pairs_def g gg dis apart (show Z = _ from rfl) be nb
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
  let T := G.biUnion id ∪ B ∪ E 5
  have subC : G.biUnion id ⊆ T := Subset.trans subset_union_left subset_union_left
  have line (l) (lc : l ∈ G.biUnion id) : IsLine X l := by
    obtain ⟨R,hr,lr⟩ := mem_biUnion.mp lc
    exact (gg R hr).1 l lr
  obtain ⟨thin,price⟩ := pay
  have money (l) (lc : l ∈ G.biUnion id) (sl : l.card = 7) :
      l ⊆ X ∧ ((B ∪ E 5).filter fun t => Disjoint l t).card ≤
        (l.filter fun p => XM.valency T p = 3).card := ⟨(line l lc).sub,price l lc sl⟩
  obtain ⟨unit,f,fe,pick⟩ := w15_pick empty thin subC money
  obtain ⟨r,hr⟩ := card_eq_one.mp (show ((E 5).erase f).card = 1 by rw [card_erase_of_mem fe,empty])
  have rf := mem_erase.mp (show r ∈ (E 5).erase f by rw [hr]; simp)
  have eqf : E 5 = {f,r} := by rw [←hr,insert_erase fe]
  have nt : ¬TwiceMiss (G.biUnion id) r := fun h => rf.1 (pick r rf.2 h)
  have nf (v) (ve : v ∈ E 5) : v.card = 5 := (mem_filter.mp (mem_sdiff.mp ve).1).2
  have fl : IsLine X f := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp fe).1).1).2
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
  have cash := count V cov
  have dense (R) (hr : R ∈ G) : DenseFamily X R :=
    ⟨(gg R hr).2.1,(gg R hr).1,(gg R hr).2.2⟩
  have cost := fun t => few_unique (t := t) gc el nb sz nu line rare sub zs raw
  have res := few_users (S := V) gc cc dense nb nu el sz
    (fun t te => (mem_sdiff.mp te).2)
    (fun l hl hg he => by
      by_cases lf : l ∈ E 5
      · exact (nf l lf).le
      exact le_trans (short l hl hg he lf) (by decide)) sub (fun x hx => cov x (sub hx))
  have use (t) (te : t ∈ B) (tm : TwiceMiss (G.biUnion id) t) :
      (Z.filter fun x => t ∈ V x).card ≤ 4 := by
    obtain ⟨a,ac,_,_,_,sa,_,da,_⟩ := tm
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ac
    have out : t ∉ R := fun tr => (mem_sdiff.mp te).2 (mem_biUnion.mpr ⟨R,hr,tr⟩)
    have k := (disjoint_external gc cc cov low flat g gg sep force (fun Q hq => (small Q hq).2.1)
      (fun l hl c => (mem_filter.mp (all l hl c)).1) hr (small R hr).1 (per R hr)
      ar sa (core R hr) (rare a (mem_biUnion.mpr ⟨R,hr,ar⟩) sa) out (el t te) da).1
    refine (card_le_card ?_).trans k
    intro x hx
    obtain ⟨xz,xt⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub xz,xt⟩,xz⟩
  have ch : (Z.filter fun x => f ∈ V x).card ≤ 4 := by
    refine (card_le_card (filter_subset_filter _ sub)).trans ?_
    exact poly_ext_five_cap gc low fam cov fl (nf f fe) (mem_sdiff.mp fe).2
  refine w15_agg line sub zs cov cost ch rare use res cash ?_
  intro x xz
  rcases w15_more gc cc dense sep core nb nu el sz nf short (sub xz) xz (cov x (sub xz)) unit eqf rf.2 nt with
    k|⟨k,R,rg,q⟩|k|k
  · exact .inl k
  · exact .inr (.inl ⟨k,mem_biUnion.mpr ⟨R,rg,mem_filter.mpr ⟨xz,q⟩⟩⟩)
  · exact .inr (.inr (.inl k))
  · exact .inr (.inr (.inr k))
